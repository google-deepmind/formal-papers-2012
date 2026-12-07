module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisong Yang, Ruifeng Zhang, "Existence of
   Optical Vortices", arXiv:1209.1449 (v2), https://arxiv.org/abs/1209.1449. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_1209_1449.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Radial Vortex Hilbert Space `H`

Concrete realization of the radial vortex Hilbert space $H$ on $[0, R]$ equipped with the inner
product $\langle u, v \rangle_H = \int_0^R (r u_r v_r + \frac{1}{r} u v) \, dr$.

## Main declarations

- `vortexMeasure`, `VortexAmbient`, `vortexSubmodule`, `isClosed_vortexSubmodule`: ambient product
  Hilbert space $L^2((0, R)) \times L^2((0, R))$ and its closed graph subspace realizing $H$.
- `VortexSpace`: the Hilbert space $H$ with `NormedAddCommGroup`, `InnerProductSpace ℝ`,
  `CompleteSpace`, and pointwise function coercion `CoeFun`.
- `VortexSpace.inner_eq_integral`, `VortexSpace.norm_sq_eq_integral`: inner product and norm
  identities.
- `VortexSpace.abs_sq_sub_sq_le`, `VortexSpace.sq_le_two_mul_sqrt_mul_sqrt`,
  `VortexSpace.abs_apply_le_norm`: Cauchy--Schwarz pointwise bounds `(2.12)` and `(19)`--`(20)`.
- `VortexSpace.continuousOn_Icc`, `VortexSpace.hasFiniteEnergy`, `VortexSpace.ext_fun`: boundary
  continuity at $0$ and $R$, automatic finite energy, and function extensionality.
- `VortexSpace.ofLocalAC`, `VortexSpace.ofAdmissible`: canonical constructors embedding locally
  absolutely continuous finite-energy profiles and admissible functions $\mathcal{A}$ into $H$.

## Source correspondence

Formalizes the Hilbert space $H$ and basic pointwise/energy estimates of `arXiv:1209.1449v2`
(`main.tex`), Section 2 (equations `(2.12)`, `(2.21)`--`(2.22)`,
boundary attainment $u(0) = 0$) and Section 3 (definition of $H$).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Interval

namespace Papers.arxiv_1209_1449

/-! ### Measure, ambient space, and radial recovery -/

/-- Lebesgue measure restricted to the open radial interval $(0, R)$. -/
abbrev vortexMeasure (R : ℝ) : Measure ℝ := volume.restrict (Ioo 0 R)

/-- Ambient product Hilbert space $L^2((0, R)) \times L^2((0, R))$ encoding
$u \mapsto (\sqrt{r} u'(r), u(r)/\sqrt{r})$. -/
abbrev VortexAmbient (R : ℝ) : Type :=
  WithLp 2 (Lp ℝ 2 (vortexMeasure R) × Lp ℝ 2 (vortexMeasure R))

/-- Pointwise radial profile recovered from $d = \sqrt{r} u' \in L^2((0, R))$ by integration from
the outer boundary $R$: $u(r) = -\int_r^R \frac{d(s)}{\sqrt{s}} \, ds$ for $r \in (0, R]$ and $0$
elsewhere. -/
def radialRecover (R : ℝ) (d : Lp ℝ 2 (vortexMeasure R)) (r : ℝ) : ℝ :=
  if r ∈ Ioc 0 R then -(∫ s in r..R, (d s) / Real.sqrt s) else 0

/-- Definitional unfolding of `radialRecover`. -/
theorem radialRecover_def (R : ℝ) (d : Lp ℝ 2 (vortexMeasure R)) (r : ℝ) :
    radialRecover R d r = if r ∈ Ioc 0 R then -(∫ s in r..R, (d s) / Real.sqrt s) else 0 := by
  unfold radialRecover; rfl

private lemma memLp_inv_sqrt_Ioc {a b : ℝ} (ha : 0 < a) :
    MemLp (fun s : ℝ ↦ (Real.sqrt s)⁻¹) 2 (volume.restrict (Ioc a b)) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (Icc a b) :=
    ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn fun s hs ↦
      (Real.sqrt_pos.mpr (ha.trans_le hs.1)).ne'
  have hbdd : ∀ s ∈ Icc a b, ‖(Real.sqrt s)⁻¹‖ ≤ (Real.sqrt a)⁻¹ := by
    intro s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s))]
    exact inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt hs.1)
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (volume.restrict (Ioc a b)) :=
    (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound hmeas (Real.sqrt a)⁻¹ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hbdd s (Ioc_subset_Icc_self hs)

private lemma memLp_restrict_Ioc_of_lp {R a b : ℝ} (ha : 0 < a) (hb : b ≤ R)
    (d : Lp ℝ 2 (vortexMeasure R)) :
    MemLp (d : ℝ → ℝ) 2 (volume.restrict (Ioc a b)) := by
  have hd : MemLp (d : ℝ → ℝ) 2 (volume.restrict (Ioo 0 R)) := Lp.memLp d
  have hsub : Ioo a b ⊆ Ioo 0 R := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans_le hb⟩
  have h1 : MemLp (d : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) :=
    hd.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hmeas_eq : volume.restrict (Ioc a b) = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rwa [hmeas_eq]

private lemma intervalIntegrable_div_sqrt {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (d : Lp ℝ 2 (vortexMeasure R)) :
    IntervalIntegrable (fun s : ℝ ↦ (d s) / Real.sqrt s) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hd := memLp_restrict_Ioc_of_lp ha hb d
  have hinv := memLp_inv_sqrt_Ioc (b := b) ha
  have hmul : Integrable (fun s : ℝ ↦ (Real.sqrt s)⁻¹ * d s) (volume.restrict (Ioc a b)) :=
    hinv.integrable_mul hd
  exact hmul.congr (Eventually.of_forall fun s ↦ by ring)

private lemma integral_abs_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ s, |f s * g s| ∂μ ≤
      Real.sqrt (∫ s, (f s) ^ 2 ∂μ) * Real.sqrt (∫ s, (g s) ^ 2 ∂μ) := by
  have hf' : MemLp (fun s ↦ |f s|) (ENNReal.ofReal 2) μ := by simpa using hf.norm
  have hg' : MemLp (fun s ↦ |g s|) (ENNReal.ofReal 2) μ := by simpa using hg.norm
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun s ↦ abs_nonneg (f s))
    (Eventually.of_forall fun s ↦ abs_nonneg (g s)) hf' hg'
  have hrew : (fun s ↦ |f s * g s|) = fun s ↦ |f s| * |g s| := by ext s; exact abs_mul _ _
  have hf_sq : (∫ s, |f s| ^ (2 : ℝ) ∂μ) = ∫ s, (f s) ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [Real.rpow_two, sq_abs]
  have hg_sq : (∫ s, |g s| ^ (2 : ℝ) ∂μ) = ∫ s, (g s) ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [Real.rpow_two, sq_abs]
  rw [hrew, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← hf_sq, ← hg_sq]
  exact h

private lemma norm_integral_div_sqrt_le {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (d : Lp ℝ 2 (vortexMeasure R)) :
    |∫ s in a..b, (d s) / Real.sqrt s| ≤ Real.sqrt ((b - a) / a) * ‖d‖ := by
  rw [intervalIntegral.integral_of_le hab]
  have hle : |∫ s in Ioc a b, (d s) / Real.sqrt s| ≤
      ∫ s in Ioc a b, |(d s) / Real.sqrt s| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun s ↦ (d s) / Real.sqrt s)
  have hsub : Ioo a b ⊆ Ioo 0 R := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans_le hb⟩
  have hmeas_eq : volume.restrict (Ioc a b) = volume.restrict (Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hd := memLp_restrict_Ioc_of_lp ha hb d
  have hinv := memLp_inv_sqrt_Ioc (b := b) ha
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hinv hd
  have hinv_le : ∫ s in Ioc a b, ((Real.sqrt s)⁻¹) ^ 2 ≤ (b - a) / a := by
    have hint_const : IntegrableOn (fun _ : ℝ ↦ a⁻¹) (Ioc a b) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono : ∫ s in Ioc a b, ((Real.sqrt s)⁻¹) ^ 2 ≤ ∫ _ in Ioc a b, a⁻¹ := by
      refine setIntegral_mono_on hinv.integrable_sq hint_const measurableSet_Ioc fun s hs ↦ ?_
      rw [inv_pow, Real.sq_sqrt (ha.le.trans hs.1.le)]
      exact inv_anti₀ ha hs.1.le
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hmono
    simpa [div_eq_mul_inv] using hmono
  have hd_le : Real.sqrt (∫ s in Ioc a b, (d s) ^ 2) ≤ ‖d‖ := by
    have hnorm : ‖d‖ ^ 2 = ∫ s in Ioo 0 R, (d s) ^ 2 := by
      have hi : ⟪d, d⟫_ℝ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
      rw [← hi, MeasureTheory.L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp [sq]
    have hsub_int : ∫ s in Ioc a b, (d s) ^ 2 ≤ ∫ s in Ioo 0 R, (d s) ^ 2 := by
      rw [hmeas_eq]
      exact setIntegral_mono_set (Lp.memLp d).integrable_sq
        (Eventually.of_forall fun s ↦ sq_nonneg _) hsub.eventuallySubset
    calc Real.sqrt (∫ s in Ioc a b, (d s) ^ 2)
        ≤ Real.sqrt (‖d‖ ^ 2) := Real.sqrt_le_sqrt (hsub_int.trans_eq hnorm.symm)
      _ = ‖d‖ := Real.sqrt_sq (norm_nonneg d)
  have hrew : (fun s : ℝ ↦ |(d s) / Real.sqrt s|) = fun s : ℝ ↦ |(Real.sqrt s)⁻¹ * d s| := by
    ext s; rw [div_eq_inv_mul]
  calc |∫ s in Ioc a b, (d s) / Real.sqrt s|
      ≤ ∫ s in Ioc a b, |(Real.sqrt s)⁻¹ * d s| := by rwa [← hrew]
    _ ≤ Real.sqrt (∫ s in Ioc a b, ((Real.sqrt s)⁻¹) ^ 2) *
          Real.sqrt (∫ s in Ioc a b, (d s) ^ 2) := hcs
    _ ≤ Real.sqrt ((b - a) / a) * ‖d‖ :=
        mul_le_mul (Real.sqrt_le_sqrt hinv_le) hd_le (by positivity) (by positivity)

private lemma radialRecover_zero (R r : ℝ) : radialRecover R 0 r = 0 := by
  rw [radialRecover_def]
  split_ifs with hr
  · have h0 : ∀ᵐ s ∂vortexMeasure R, (0 : Lp ℝ 2 (vortexMeasure R)) s = 0 :=
      Lp.coeFn_zero ℝ 2 (vortexMeasure R)
    have hmeas_eq : volume.restrict (Ioc r R) = volume.restrict (Ioo r R) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have hsub : Ioo r R ⊆ Ioo 0 R := fun s hs ↦ ⟨hr.1.trans hs.1, hs.2⟩
    have h0' : ∀ᵐ s ∂volume.restrict (Ioc r R), (0 : Lp ℝ 2 (vortexMeasure R)) s = 0 := by
      rw [hmeas_eq]
      exact ae_restrict_of_ae_restrict_of_subset hsub h0
    have hint : ∫ s in r..R, ((0 : Lp ℝ 2 (vortexMeasure R)) s) / Real.sqrt s = 0 := by
      rw [intervalIntegral.integral_of_le hr.2]
      calc ∫ s in Ioc r R, ((0 : Lp ℝ 2 (vortexMeasure R)) s) / Real.sqrt s
          = ∫ _ in Ioc r R, (0 : ℝ) := by
              refine integral_congr_ae ?_
              filter_upwards [h0'] with s hs
              rw [hs, zero_div]
        _ = 0 := by simp
    rw [hint, neg_zero]
  · rfl

private lemma radialRecover_add (R : ℝ) (d₁ d₂ : Lp ℝ 2 (vortexMeasure R)) (r : ℝ) :
    radialRecover R (d₁ + d₂) r = radialRecover R d₁ r + radialRecover R d₂ r := by
  rw [radialRecover_def, radialRecover_def, radialRecover_def]
  split_ifs with hr
  · have hadd : ∀ᵐ s ∂vortexMeasure R, (d₁ + d₂ : Lp ℝ 2 (vortexMeasure R)) s = d₁ s + d₂ s :=
      Lp.coeFn_add d₁ d₂
    have hmeas_eq : volume.restrict (Ioc r R) = volume.restrict (Ioo r R) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have hsub : Ioo r R ⊆ Ioo 0 R := fun s hs ↦ ⟨hr.1.trans hs.1, hs.2⟩
    have hadd' : ∀ᵐ s ∂volume.restrict (Ioc r R),
        ((d₁ + d₂ : Lp ℝ 2 (vortexMeasure R)) s) / Real.sqrt s =
          (d₁ s) / Real.sqrt s + (d₂ s) / Real.sqrt s := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hadd] with s hs
      rw [hs, add_div]
    rw [intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_of_le hr.2,
      intervalIntegral.integral_of_le hr.2, integral_congr_ae hadd']
    have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mp
      (intervalIntegrable_div_sqrt hr.1 hr.2 le_rfl d₁)
    have hi2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mp
      (intervalIntegrable_div_sqrt hr.1 hr.2 le_rfl d₂)
    rw [integral_add hi1 hi2]
    ring
  · simp

private lemma radialRecover_smul (R c : ℝ) (d : Lp ℝ 2 (vortexMeasure R)) (r : ℝ) :
    radialRecover R (c • d) r = c * radialRecover R d r := by
  rw [radialRecover_def, radialRecover_def]
  split_ifs with hr
  · have hsmul : ∀ᵐ s ∂vortexMeasure R, (c • d : Lp ℝ 2 (vortexMeasure R)) s = c * d s :=
      Lp.coeFn_smul c d
    have hmeas_eq : volume.restrict (Ioc r R) = volume.restrict (Ioo r R) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have hsub : Ioo r R ⊆ Ioo 0 R := fun s hs ↦ ⟨hr.1.trans hs.1, hs.2⟩
    have hsmul' : ∀ᵐ s ∂volume.restrict (Ioc r R),
        ((c • d : Lp ℝ 2 (vortexMeasure R)) s) / Real.sqrt s = c * ((d s) / Real.sqrt s) := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hsmul] with s hs
      rw [hs, mul_div_assoc]
    rw [intervalIntegral.integral_of_le hr.2, intervalIntegral.integral_of_le hr.2,
      integral_congr_ae hsmul', integral_const_mul]
    ring
  · simp

private lemma radialRecover_sub (R : ℝ) (d₁ d₂ : Lp ℝ 2 (vortexMeasure R)) (r : ℝ) :
    radialRecover R (d₁ - d₂) r = radialRecover R d₁ r - radialRecover R d₂ r := by
  rw [sub_eq_add_neg, radialRecover_add, ← neg_one_smul ℝ d₂, radialRecover_smul]
  ring

private lemma abs_radialRecover_le {R r : ℝ} (hr : r ∈ Ioc 0 R)
    (d : Lp ℝ 2 (vortexMeasure R)) :
    |radialRecover R d r| ≤ Real.sqrt ((R - r) / r) * ‖d‖ := by
  rw [radialRecover_def]
  simp only [hr, ↓reduceIte, abs_neg]
  exact norm_integral_div_sqrt_le hr.1 hr.2 le_rfl d

private lemma radialRecover_sub_eq_integral {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (d : Lp ℝ 2 (vortexMeasure R)) :
    radialRecover R d b - radialRecover R d a = ∫ s in a..b, (d s) / Real.sqrt s := by
  have ha' : a ∈ Ioc 0 R := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Ioc 0 R := ⟨ha.trans_le hab, hb⟩
  rw [radialRecover_def, radialRecover_def]
  simp only [ha', hb', ↓reduceIte]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_sqrt ha hab hb d)
    (intervalIntegrable_div_sqrt (ha.trans_le hab) hb le_rfl d)
  linarith

/-! ### Closed graph subspace and `VortexSpace R` -/

/-- Closed subspace of `VortexAmbient R` consisting of pairs $(d, w)$ satisfying
$u_d(r) / \sqrt{r} = w(r)$ a.e. on $(0, R)$. -/
def vortexSubmodule (R : ℝ) : Submodule ℝ (VortexAmbient R) where
  carrier := { p | (fun r ↦ radialRecover R (WithLp.ofLp p).1 r / Real.sqrt r) =ᵐ[vortexMeasure R]
    (WithLp.ofLp p).2 }
  zero_mem' := by
    have h0 : ∀ᵐ r ∂vortexMeasure R, (0 : Lp ℝ 2 (vortexMeasure R)) r = 0 :=
      Lp.coeFn_zero ℝ 2 (vortexMeasure R)
    change ∀ᵐ r ∂vortexMeasure R,
      radialRecover R 0 r / Real.sqrt r = (0 : Lp ℝ 2 (vortexMeasure R)) r
    filter_upwards [h0] with r hr
    rw [radialRecover_zero, zero_div, hr]
  add_mem' {p q} hp hq := by
    change ∀ᵐ r ∂vortexMeasure R,
      radialRecover R ((WithLp.ofLp p).1 + (WithLp.ofLp q).1) r / Real.sqrt r =
        ((WithLp.ofLp p).2 + (WithLp.ofLp q).2 : Lp ℝ 2 (vortexMeasure R)) r
    filter_upwards [hp, hq, Lp.coeFn_add (WithLp.ofLp p).2 (WithLp.ofLp q).2] with r hpr hqr hadd
    simp only [Pi.add_apply] at hadd
    rw [radialRecover_add, add_div, hpr, hqr, hadd]
  smul_mem' c {p} hp := by
    change ∀ᵐ r ∂vortexMeasure R,
      radialRecover R (c • (WithLp.ofLp p).1) r / Real.sqrt r =
        (c • (WithLp.ofLp p).2 : Lp ℝ 2 (vortexMeasure R)) r
    filter_upwards [hp, Lp.coeFn_smul c (WithLp.ofLp p).2] with r hpr hsmul
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [radialRecover_smul, mul_div_assoc, hpr, hsmul]

/-- Characterization of membership in `vortexSubmodule R`. -/
@[simp]
theorem mem_vortexSubmodule_iff {R : ℝ} {p : VortexAmbient R} :
    p ∈ vortexSubmodule R ↔
      (fun r ↦ radialRecover R (WithLp.ofLp p).1 r / Real.sqrt r) =ᵐ[vortexMeasure R]
        (WithLp.ofLp p).2 := Iff.rfl

/-- `vortexSubmodule R` is norm-closed in `VortexAmbient R`. -/
theorem isClosed_vortexSubmodule (R : ℝ) :
    IsClosed (vortexSubmodule R : Set (VortexAmbient R)) := by
  refine isSeqClosed_iff_isClosed.mp fun u p hu hlim ↦ ?_
  have hd_lim : Tendsto (fun k ↦ (WithLp.ofLp (u k)).1) atTop (𝓝 (WithLp.ofLp p).1) :=
    (continuous_fst.comp (WithLp.homeomorphProd (p := 2) (α := Lp ℝ 2 (vortexMeasure R))
      (β := Lp ℝ 2 (vortexMeasure R))).continuous).tendsto p |>.comp hlim
  have hw_lim : Tendsto (fun k ↦ (WithLp.ofLp (u k)).2) atTop (𝓝 (WithLp.ofLp p).2) :=
    (continuous_snd.comp (WithLp.homeomorphProd (p := 2) (α := Lp ℝ 2 (vortexMeasure R))
      (β := Lp ℝ 2 (vortexMeasure R))).continuous).tendsto p |>.comp hlim
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hw_lim).exists_seq_tendsto_ae
  have hnorm_lim : Tendsto (fun k ↦ ‖(WithLp.ofLp (u (φ k))).1 - (WithLp.ofLp p).1‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hd_lim.comp hφ_mono.tendsto_atTop)
  have hu_ae : ∀ᵐ r ∂vortexMeasure R, ∀ k,
      radialRecover R (WithLp.ofLp (u (φ k))).1 r / Real.sqrt r =
        (WithLp.ofLp (u (φ k))).2 r :=
    ae_all_iff.mpr fun k ↦ hu (φ k)
  change (fun r ↦ radialRecover R (WithLp.ofLp p).1 r / Real.sqrt r) =ᵐ[vortexMeasure R]
    (WithLp.ofLp p).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_ae, hφ_ae] with r hr hur hwr
  have hrec_lim : Tendsto (fun k ↦ radialRecover R (WithLp.ofLp (u (φ k))).1 r)
      atTop (𝓝 (radialRecover R (WithLp.ofLp p).1 r)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using hnorm_lim.const_mul (Real.sqrt ((R - r) / r)))
    rw [Real.norm_eq_abs, ← radialRecover_sub]
    exact abs_radialRecover_le ⟨hr.1, hr.2.le⟩ _
  have hdiv_lim : Tendsto (fun k ↦ radialRecover R (WithLp.ofLp (u (φ k))).1 r / Real.sqrt r)
      atTop (𝓝 (radialRecover R (WithLp.ofLp p).1 r / Real.sqrt r)) :=
    hrec_lim.div_const (Real.sqrt r)
  have hdiv_lim' : Tendsto (fun k ↦ (WithLp.ofLp (u (φ k))).2 r)
      atTop (𝓝 (radialRecover R (WithLp.ofLp p).1 r / Real.sqrt r)) :=
    hdiv_lim.congr fun k ↦ hur k
  exact tendsto_nhds_unique hdiv_lim' hwr

/-- The radial vortex Hilbert space $H$ on $[0, R]$, realized as the closed subspace
`vortexSubmodule R` of $L^2((0, R)) \times L^2((0, R))$. -/
def VortexSpace (R : ℝ) : Type := vortexSubmodule R

/-- Normed additive commutative group structure on `VortexSpace R`. -/
instance instNormedAddCommGroupVortexSpace (R : ℝ) : NormedAddCommGroup (VortexSpace R) :=
  inferInstanceAs (NormedAddCommGroup (vortexSubmodule R))

/-- Real inner product space structure on `VortexSpace R`. -/
instance instInnerProductSpaceVortexSpace (R : ℝ) : InnerProductSpace ℝ (VortexSpace R) :=
  inferInstanceAs (InnerProductSpace ℝ (vortexSubmodule R))

/-- Completeness of `VortexSpace R`. -/
instance instCompleteSpaceVortexSpace (R : ℝ) : CompleteSpace (VortexSpace R) :=
  (isClosed_vortexSubmodule R).completeSpace_coe

namespace VortexSpace

/-- Weighted radial derivative component $\sqrt{r} u' \in L^2((0, R))$ of `u : VortexSpace R`. -/
def weightedDeriv {R : ℝ} (u : VortexSpace R) : Lp ℝ 2 (vortexMeasure R) :=
  (WithLp.ofLp (u : vortexSubmodule R).1).1

/-- Weighted value component $u / \sqrt{r} \in L^2((0, R))$ of `u : VortexSpace R`. -/
def weightedVal {R : ℝ} (u : VortexSpace R) : Lp ℝ 2 (vortexMeasure R) :=
  (WithLp.ofLp (u : vortexSubmodule R).1).2

/-- Pointwise radial profile function `u : ℝ → ℝ` associated with `u : VortexSpace R`. -/
def toFun {R : ℝ} (u : VortexSpace R) (r : ℝ) : ℝ :=
  radialRecover R u.weightedDeriv r

/-- Function coercion from `VortexSpace R` to `ℝ → ℝ`. -/
instance instCoeFun (R : ℝ) : CoeFun (VortexSpace R) (fun _ ↦ ℝ → ℝ) := ⟨toFun⟩

/-- Definitional unfolding of `toFun`. -/
theorem toFun_def {R : ℝ} (u : VortexSpace R) (r : ℝ) :
    u r = radialRecover R u.weightedDeriv r := by
  unfold toFun; rfl

/-- `weightedDeriv` preserves zero. -/
@[simp]
theorem weightedDeriv_zero (R : ℝ) : weightedDeriv (0 : VortexSpace R) = 0 := by
  unfold weightedDeriv; rfl

/-- `weightedVal` preserves zero. -/
@[simp]
theorem weightedVal_zero (R : ℝ) : weightedVal (0 : VortexSpace R) = 0 := by
  unfold weightedVal; rfl

/-- `weightedDeriv` preserves addition. -/
@[simp]
theorem weightedDeriv_add {R : ℝ} (u v : VortexSpace R) :
    weightedDeriv (u + v) = weightedDeriv u + weightedDeriv v := by
  unfold weightedDeriv; rfl

/-- `weightedVal` preserves addition. -/
@[simp]
theorem weightedVal_add {R : ℝ} (u v : VortexSpace R) :
    weightedVal (u + v) = weightedVal u + weightedVal v := by
  unfold weightedVal; rfl

/-- `weightedDeriv` preserves scalar multiplication. -/
@[simp]
theorem weightedDeriv_smul {R : ℝ} (c : ℝ) (u : VortexSpace R) :
    weightedDeriv (c • u) = c • weightedDeriv u := by
  unfold weightedDeriv; rfl

/-- `weightedVal` preserves scalar multiplication. -/
@[simp]
theorem weightedVal_smul {R : ℝ} (c : ℝ) (u : VortexSpace R) :
    weightedVal (c • u) = c • weightedVal u := by
  unfold weightedVal; rfl

/-- `weightedDeriv` preserves subtraction. -/
@[simp]
theorem weightedDeriv_sub {R : ℝ} (u v : VortexSpace R) :
    weightedDeriv (u - v) = weightedDeriv u - weightedDeriv v := by
  unfold weightedDeriv; rfl

/-- `weightedVal` preserves subtraction. -/
@[simp]
theorem weightedVal_sub {R : ℝ} (u v : VortexSpace R) :
    weightedVal (u - v) = weightedVal u - weightedVal v := by
  unfold weightedVal; rfl

/-- `weightedDeriv` preserves negation. -/
@[simp]
theorem weightedDeriv_neg {R : ℝ} (u : VortexSpace R) :
    weightedDeriv (-u) = -weightedDeriv u := by
  unfold weightedDeriv; rfl

/-- `weightedVal` preserves negation. -/
@[simp]
theorem weightedVal_neg {R : ℝ} (u : VortexSpace R) :
    weightedVal (-u) = -weightedVal u := by
  unfold weightedVal; rfl

/-- Zero element evaluates to `0` everywhere. -/
@[simp]
theorem zero_apply (R r : ℝ) : (0 : VortexSpace R) r = 0 := by
  rw [toFun_def, weightedDeriv_zero, radialRecover_zero]

/-- Pointwise addition of `VortexSpace R` elements. -/
@[simp]
theorem add_apply {R : ℝ} (u v : VortexSpace R) (r : ℝ) : (u + v) r = u r + v r := by
  rw [toFun_def, weightedDeriv_add, radialRecover_add, ← toFun_def, ← toFun_def]

/-- Pointwise scalar multiplication of `VortexSpace R` elements. -/
@[simp]
theorem smul_apply {R : ℝ} (c : ℝ) (u : VortexSpace R) (r : ℝ) : (c • u) r = c * u r := by
  rw [toFun_def, weightedDeriv_smul, radialRecover_smul, ← toFun_def]

/-- Pointwise negation of `VortexSpace R` elements. -/
@[simp]
theorem neg_apply {R : ℝ} (u : VortexSpace R) (r : ℝ) : (-u) r = -(u r) := by
  rw [← neg_one_smul ℝ u, smul_apply]; ring

/-- Pointwise subtraction of `VortexSpace R` elements. -/
@[simp]
theorem sub_apply {R : ℝ} (u v : VortexSpace R) (r : ℝ) : (u - v) r = u r - v r := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

/-- Boundary condition $u(0) = 0$. -/
@[simp]
theorem apply_zero {R : ℝ} (u : VortexSpace R) : u 0 = 0 := by
  rw [toFun_def, radialRecover_def]
  simp

/-- Boundary condition $u(R) = 0$. -/
@[simp]
theorem apply_R {R : ℝ} (u : VortexSpace R) : u R = 0 := by
  rw [toFun_def, radialRecover_def]
  split_ifs <;> simp

/-- Every `u : VortexSpace R` vanishes outside `(0, R]`. -/
theorem apply_of_notMem {R r : ℝ} (u : VortexSpace R) (hr : r ∉ Ioc 0 R) : u r = 0 := by
  rw [toFun_def, radialRecover_def]
  simp [hr]

/-- Almost-everywhere identification $u(r)/\sqrt{r} = \mathrm{weightedVal}(u)(r)$ on $(0, R)$. -/
theorem ae_weightedVal_eq {R : ℝ} (u : VortexSpace R) :
    (fun r ↦ u r / Real.sqrt r) =ᵐ[vortexMeasure R] u.weightedVal := by
  have h : (u : vortexSubmodule R).1 ∈ vortexSubmodule R := (u : vortexSubmodule R).2
  rw [mem_vortexSubmodule_iff] at h
  exact h.mono fun r hr ↦ by simpa only [toFun_def, weightedDeriv, weightedVal] using hr

/-- Fundamental theorem representation on any closed subinterval $[a, b] \subset (0, R]$. -/
theorem sub_eq_integral_weightedDeriv {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (u : VortexSpace R) :
    u b - u a = ∫ s in a..b, (u.weightedDeriv s) / Real.sqrt s := by
  rw [toFun_def, toFun_def]
  exact radialRecover_sub_eq_integral ha hab hb u.weightedDeriv

/-- Absolute continuity of `u : VortexSpace R` on $[a, b]$ whenever $0 < a \le b \le R$. -/
theorem absolutelyContinuousOnInterval_of_pos {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (u : VortexSpace R) : AbsolutelyContinuousOnInterval u a b := by
  have hint := intervalIntegrable_div_sqrt ha hab hb u.weightedDeriv
  have hac := hint.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ u a) a b :=
    (contDiffOn_const (c := u a)).absolutelyContinuousOnInterval
  refine (hconst.add hac).congr fun r hr ↦ ?_
  rw [uIcc_of_le hab] at hr
  simp only [Pi.add_apply]
  linarith [u.sub_eq_integral_weightedDeriv ha hr.1 (hr.2.trans hb)]

/-- Almost-everywhere derivative identity $u'(r) = \mathrm{weightedDeriv}(u)(r) / \sqrt{r}$ on
$(0, R)$. -/
theorem ae_deriv_eq_weightedDeriv_div_sqrt {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ∀ᵐ r ∂vortexMeasure R, deriv u r = u.weightedDeriv r / Real.sqrt r := by
  have hcover : Ioo 0 R = ⋃ n : ℕ, Ioo (R / ((n : ℝ) + 2)) R := by
    ext r
    simp only [mem_Ioo, mem_iUnion]
    constructor
    · rintro ⟨hr0, hrR⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (R / r)
      refine ⟨n, ?_, hrR⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have h1 : R < (n : ℝ) * r := (div_lt_iff₀ hr0).mp hn
      nlinarith
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (by positivity) h1, h2⟩
  have hcover_ae :
      ∀ᵐ r ∂volume.restrict (⋃ n : ℕ, Ioo (R / ((n : ℝ) + 2)) R),
        deriv u r = u.weightedDeriv r / Real.sqrt r := by
    rw [ae_restrict_iUnion_iff]
    intro n
    set a : ℝ := R / ((n : ℝ) + 2)
    have ha : 0 < a := by positivity
    have haR : a < R := by
      have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith
      exact div_lt_self hR hgt
    have hint := intervalIntegrable_div_sqrt ha haR.le le_rfl u.weightedDeriv
    have hae := hint.ae_hasDerivAt_integral
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with r hr hmem
    have hmem_uIcc : r ∈ uIcc a R := by
      rw [uIcc_of_le haR.le]; exact ⟨hmem.1.le, hmem.2.le⟩
    have hderiv : HasDerivAt (fun x ↦ u a + ∫ s in a..x, u.weightedDeriv s / Real.sqrt s)
        (u.weightedDeriv r / Real.sqrt r) r :=
      (hr hmem_uIcc a left_mem_uIcc).const_add (u a)
    have heq : (fun x ↦ u a + ∫ s in a..x, u.weightedDeriv s / Real.sqrt s) =ᶠ[𝓝 r] u := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
      linarith [u.sub_eq_integral_weightedDeriv ha hx.1.le hx.2.le]
    exact (hderiv.congr_of_eventuallyEq heq.symm).deriv
  simpa only [vortexMeasure, hcover] using hcover_ae

/-- Inner product identity
$\langle u, v \rangle_H = \int_0^R (r u'(r) v'(r) + \frac{1}{r} u(r) v(r)) \, dr$. -/
theorem inner_eq_integral {R : ℝ} (hR : 0 < R) (u v : VortexSpace R) :
    ⟪u, v⟫_ℝ = ∫ r in (0 : ℝ)..R, (r * deriv u r * deriv v r + u r * v r / r) := by
  have hinner : ⟪u, v⟫_ℝ =
      ⟪u.weightedDeriv, v.weightedDeriv⟫_ℝ + ⟪u.weightedVal, v.weightedVal⟫_ℝ := by
    change ⟪(u : vortexSubmodule R).1, (v : vortexSubmodule R).1⟫_ℝ = _
    exact WithLp.prod_inner_apply (u : vortexSubmodule R).1 (v : vortexSubmodule R).1
  rw [hinner, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hd_int : Integrable (fun r ↦ u.weightedDeriv r * v.weightedDeriv r) (vortexMeasure R) :=
    (Lp.memLp u.weightedDeriv).integrable_mul (Lp.memLp v.weightedDeriv)
  have hw_int : Integrable (fun r ↦ u.weightedVal r * v.weightedVal r) (vortexMeasure R) :=
    (Lp.memLp u.weightedVal).integrable_mul (Lp.memLp v.weightedVal)
  have h1 : (∫ r, ⟪u.weightedDeriv r, v.weightedDeriv r⟫_ℝ ∂vortexMeasure R) =
      ∫ r, u.weightedDeriv r * v.weightedDeriv r ∂vortexMeasure R := by
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp [mul_comm]
  have h2 : (∫ r, ⟪u.weightedVal r, v.weightedVal r⟫_ℝ ∂vortexMeasure R) =
      ∫ r, u.weightedVal r * v.weightedVal r ∂vortexMeasure R := by
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp [mul_comm]
  rw [h1, h2, ← integral_add hd_int hw_int, intervalIntegral.integral_of_le hR.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_deriv_eq_weightedDeriv_div_sqrt hR,
    v.ae_deriv_eq_weightedDeriv_div_sqrt hR, u.ae_weightedVal_eq, v.ae_weightedVal_eq] with
    r hr hdu hdv hwu hwv
  have hrpos : 0 < r := hr.1
  rw [hdu, hdv, ← hwu, ← hwv]
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hrpos.le
  field_simp [hrpos.ne', (Real.sqrt_pos.mpr hrpos).ne']
  rw [hsq]
  ring

/-- Squared norm identity $\|u\|_H^2 = \int_0^R (r (u'(r))^2 + \frac{u(r)^2}{r}) \, dr$. -/
theorem norm_sq_eq_integral {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ‖u‖ ^ 2 = ∫ r in (0 : ℝ)..R, (r * (deriv u r) ^ 2 + (u r) ^ 2 / r) := by
  rw [← real_inner_self_eq_norm_sq, u.inner_eq_integral hR]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  ring

/-- Integrability of $r (u'(r))^2$ on $(0, R]$. -/
theorem integrableOn_mul_deriv_sq {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    IntegrableOn (fun r ↦ r * (deriv u r) ^ 2) (Ioc 0 R) := by
  have hint : Integrable (fun r ↦ (u.weightedDeriv r) ^ 2) (vortexMeasure R) :=
    (Lp.memLp u.weightedDeriv).integrable_sq
  have hmeas_eq : volume.restrict (Ioc 0 R) = vortexMeasure R :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [IntegrableOn, hmeas_eq]
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_deriv_eq_weightedDeriv_div_sqrt hR] with
    r hr hdu
  rw [hdu, div_pow, Real.sq_sqrt hr.1.le]
  field_simp [hr.1.ne']

/-- Integrability of $u(r)^2 / r$ on $(0, R]$. -/
theorem integrableOn_sq_div {R : ℝ} (u : VortexSpace R) :
    IntegrableOn (fun r ↦ (u r) ^ 2 / r) (Ioc 0 R) := by
  have hint : Integrable (fun r ↦ (u.weightedVal r) ^ 2) (vortexMeasure R) :=
    (Lp.memLp u.weightedVal).integrable_sq
  have hmeas_eq : volume.restrict (Ioc 0 R) = vortexMeasure R :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [IntegrableOn, hmeas_eq]
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_weightedVal_eq] with r hr hwu
  rw [← hwu, div_pow, Real.sq_sqrt hr.1.le]

/-- Squared $L^2$ norm of `weightedDeriv` equals $\int_0^R r (u')^2 \, dr$. -/
theorem norm_weightedDeriv_sq {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ‖u.weightedDeriv‖ ^ 2 = ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_deriv_eq_weightedDeriv_div_sqrt hR] with
    r hr hdu
  rw [hdu, div_pow, Real.sq_sqrt hr.1.le, RCLike.inner_apply, conj_trivial]
  field_simp [hr.1.ne']

/-- Squared $L^2$ norm of `weightedVal` equals $\int_0^R \frac{u^2}{r} \, dr$. -/
theorem norm_weightedVal_sq {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ‖u.weightedVal‖ ^ 2 = ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_weightedVal_eq] with r hr hwu
  simp only [← hwu, RCLike.inner_apply, conj_trivial, div_mul_div_comm,
    Real.mul_self_sqrt hr.1.le, sq]

/-- Norm squared splits as the sum of the two weighted $L^2$ integrals. -/
theorem norm_sq_eq_add_integrals {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ‖u‖ ^ 2 = (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) + ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := by
  have hi1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
    (u.integrableOn_mul_deriv_sq hR)
  have hi2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr u.integrableOn_sq_div
  rw [u.norm_sq_eq_integral hR, intervalIntegral.integral_add hi1 hi2]

/-! ### Pointwise Cauchy--Schwarz bounds `(2.12)` and `(19)`--`(20)`,
    continuity at `0`, and energy -/

private lemma integrableOn_mul_deriv {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    IntegrableOn (fun r ↦ 2 * (u r * deriv u r)) (Ioc 0 R) := by
  have hint : Integrable (fun r ↦ 2 * (u.weightedVal r * u.weightedDeriv r)) (vortexMeasure R) :=
    ((Lp.memLp u.weightedVal).integrable_mul (Lp.memLp u.weightedDeriv)).const_mul 2
  have hmeas_eq : volume.restrict (Ioc 0 R) = vortexMeasure R :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  rw [IntegrableOn, hmeas_eq]
  refine hint.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_deriv_eq_weightedDeriv_div_sqrt hR,
    u.ae_weightedVal_eq] with r hr hdu hwu
  rw [hdu, ← hwu]
  field_simp [(Real.sqrt_pos.mpr hr.1).ne']

private lemma sq_sub_sq_eq_integral_pos {R a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R)
    (u : VortexSpace R) :
    (u b) ^ 2 - (u a) ^ 2 = ∫ s in a..b, 2 * (u s * deriv u s) := by
  have hac := u.absolutelyContinuousOnInterval_of_pos ha hab hb
  have hmul := hac.integral_deriv_mul_eq_sub hac
  have heq : ∫ s in a..b, (deriv u s * u s + u s * deriv u s) =
      ∫ s in a..b, 2 * (u s * deriv u s) :=
    intervalIntegral.integral_congr fun s _ ↦ by ring
  linarith [hmul, heq]

/-- Integral representation $u(r)^2 = 2 \int_0^r u(s) u'(s) \, ds$ for all $r \in [0, R]$. -/
theorem sq_eq_integral {R : ℝ} (hR : 0 < R) (u : VortexSpace R) {r : ℝ} (hr : r ∈ Icc 0 R) :
    (u r) ^ 2 = ∫ s in (0 : ℝ)..r, 2 * (u s * deriv u s) := by
  have hf_on : IntegrableOn (fun s ↦ 2 * (u s * deriv u s)) (Ioc 0 R) volume :=
    u.integrableOn_mul_deriv hR
  have hf_int : IntervalIntegrable (fun s ↦ 2 * (u s * deriv u s)) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hf_on
  have hsq_eq : ∀ x ∈ Ioc 0 R,
      (u x) ^ 2 = (∫ s in (0 : ℝ)..x, 2 * (u s * deriv u s)) -
        ∫ s in (0 : ℝ)..R, 2 * (u s * deriv u s) := by
    intro x hx
    have h1 := u.sq_sub_sq_eq_integral_pos hx.1 hx.2 le_rfl
    rw [u.apply_R] at h1
    have hsub1 : uIcc 0 x ⊆ uIcc 0 R := by
      rw [uIcc_of_le hx.1.le, uIcc_of_le hR.le]; exact Icc_subset_Icc_right hx.2
    have hsub2 : uIcc x R ⊆ uIcc 0 R := by
      rw [uIcc_of_le hx.2, uIcc_of_le hR.le]; exact Icc_subset_Icc_left hx.1.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf_int.mono_set hsub1) (hf_int.mono_set hsub2)
    linarith
  have hf_uIcc : IntegrableOn (fun s ↦ 2 * (u s * deriv u s)) (uIcc 0 R) volume := by
    rw [uIcc_of_le hR.le]
    exact hf_on.congr_set_ae Ioc_ae_eq_Icc.symm
  have hprim_cont :
      ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, 2 * (u s * deriv u s)) (Icc 0 R) := by
    simpa [uIcc_of_le hR.le] using intervalIntegral.continuousOn_primitive_interval hf_uIcc
  set C : ℝ := ∫ s in (0 : ℝ)..R, 2 * (u s * deriv u s)
  set η₀ : ℝ := -C
  have hsq_tendsto : Tendsto (fun x ↦ (u x) ^ 2) (𝓝[>] 0) (𝓝 η₀) := by
    have hprim0 : Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, 2 * (u s * deriv u s))
        (𝓝[Icc 0 R] 0) (𝓝 0) := by
      have ht := (hprim_cont 0 (left_mem_Icc.mpr hR.le)).tendsto
      simpa only [intervalIntegral.integral_same] using ht
    have h0 : Tendsto (fun x ↦ (∫ s in (0 : ℝ)..x, 2 * (u s * deriv u s)) - C)
        (𝓝[Icc 0 R] 0) (𝓝 η₀) := by
      simpa [η₀] using hprim0.sub (tendsto_const_nhds (x := C))
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 R] 0 := by
      rw [nhdsWithin_le_iff]
      exact mem_nhdsWithin.mpr ⟨Iio R, isOpen_Iio, hR, fun x hx ↦ ⟨hx.2.le, hx.1.le⟩⟩
    refine (h0.mono_left hsub).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with x hx
    exact (hsq_eq x ⟨hx.1, hx.2.le⟩).symm
  have hη_zero : η₀ = 0 := by
    have hη_nonneg : 0 ≤ η₀ :=
      ge_of_tendsto hsq_tendsto (Eventually.of_forall fun x ↦ sq_nonneg (u x))
    by_contra hne
    have hη_pos : 0 < η₀ := lt_of_le_of_ne hη_nonneg (Ne.symm hne)
    have hev : ∀ᶠ x in 𝓝[>] 0, η₀ / 2 < (u x) ^ 2 :=
      hsq_tendsto.eventually (Ioi_mem_nhds (half_lt_self hη_pos))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
    set δ' : ℝ := min (δ / 2) R
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) hR
    have hδ'_le : δ' ≤ R := min_le_right _ _
    have hint_inv : IntegrableOn (fun x : ℝ ↦ (η₀ / 2) / x) (Ioc 0 δ') volume := by
      have hint_u := u.integrableOn_sq_div.mono_set (Ioc_subset_Ioc_right hδ'_le)
      refine hint_u.mono' (((continuousOn_const (s := Ioc 0 δ')).div continuousOn_id
        (fun x hx ↦ hx.1.ne')).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hxδ : x ∈ ball (0 : ℝ) δ ∩ Ioi 0 := by
        refine ⟨?_, hx.1⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
        exact lt_of_le_of_lt (hx.2.trans (min_le_left _ _)) (half_lt_self hδ_pos)
      have hlt : η₀ / 2 < (u x) ^ 2 := hδ hxδ
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (half_pos hη_pos).le hx.1.le)]
      exact div_le_div_of_nonneg_right hlt.le hx.1.le
    have hint_inv' : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 δ' := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ'_pos.le]
      have hscaled := hint_inv.const_mul (η₀ / 2)⁻¹
      refine hscaled.congr (Eventually.of_forall fun x ↦ ?_)
      have hne' : η₀ / 2 ≠ 0 := (half_pos hη_pos).ne'
      field_simp [hne']
    rw [intervalIntegrable_inv_iff] at hint_inv'
    rcases hint_inv' with h0eq | hnotmem
    · exact hδ'_pos.ne h0eq
    · exact hnotmem (by rw [uIcc_of_le hδ'_pos.le]; exact left_mem_Icc.mpr hδ'_pos.le)
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · simp [u.apply_zero]
  · have htot : C = 0 := by linarith [hη_zero]
    rw [hsq_eq r ⟨hrpos, hr.2⟩, htot, sub_zero]

/-- Integral representation of $u(r_2)^2 - u(r_1)^2$ on any subinterval
$[r_1, r_2] \subseteq [0, R]$. -/
theorem sq_sub_sq_eq_integral {R : ℝ} (hR : 0 < R) (u : VortexSpace R) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc 0 R) (hr₂ : r₂ ∈ Icc 0 R) :
    (u r₂) ^ 2 - (u r₁) ^ 2 = ∫ s in r₁..r₂, 2 * (u s * deriv u s) := by
  have hf_int : IntervalIntegrable (fun s ↦ 2 * (u s * deriv u s)) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (u.integrableOn_mul_deriv hR)
  have hsub1 : uIcc 0 r₁ ⊆ uIcc 0 R := by
    rw [uIcc_of_le hr₁.1, uIcc_of_le hR.le]; exact Icc_subset_Icc_right hr₁.2
  have hsub12 : uIcc r₁ r₂ ⊆ uIcc 0 R := by
    rw [uIcc_of_le hR.le]; exact uIcc_subset_Icc hr₁ hr₂
  rw [u.sq_eq_integral hR hr₂, u.sq_eq_integral hR hr₁]
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hf_int.mono_set hsub1) (hf_int.mono_set hsub12)
  linarith

/-- Continuity of `u : VortexSpace R` on the entire closed interval $[0, R]$, including
$\lim_{r \to 0^+} u(r) = 0$. -/
theorem continuousOn_Icc {R : ℝ} (hR : 0 < R) (u : VortexSpace R) :
    ContinuousOn u (Icc 0 R) := by
  have hf_on : IntegrableOn (fun s ↦ 2 * (u s * deriv u s)) (Ioc 0 R) volume :=
    u.integrableOn_mul_deriv hR
  have hf_uIcc : IntegrableOn (fun s ↦ 2 * (u s * deriv u s)) (uIcc 0 R) volume := by
    rw [uIcc_of_le hR.le]
    exact hf_on.congr_set_ae Ioc_ae_eq_Icc.symm
  have hprim_cont :
      ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, 2 * (u s * deriv u s)) (Icc 0 R) := by
    simpa [uIcc_of_le hR.le] using intervalIntegral.continuousOn_primitive_interval hf_uIcc
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · have hlim0 : Tendsto (fun x ↦ (u x) ^ 2) (𝓝[Icc 0 R] 0) (𝓝 0) := by
      have hc : Tendsto (fun x ↦ ∫ s in (0 : ℝ)..x, 2 * (u s * deriv u s))
          (𝓝[Icc 0 R] 0) (𝓝 0) := by
        have ht := (hprim_cont 0 (left_mem_Icc.mpr hR.le)).tendsto
        simpa only [intervalIntegral.integral_same] using ht
      exact hc.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (u.sq_eq_integral hR hx).symm)
    have habs0 : Tendsto (fun x ↦ |u x|) (𝓝[Icc 0 R] 0) (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hlim0
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
    rw [ContinuousWithinAt, u.apply_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs0
  · have hac := u.absolutelyContinuousOnInterval_of_pos (half_pos hrpos)
      ((half_lt_self hrpos).le.trans hr.2) le_rfl
    have hc := hac.continuousOn
    rw [uIcc_of_le ((half_lt_self hrpos).le.trans hr.2)] at hc
    have hnhds : Icc (r / 2) R ∈ 𝓝[Icc 0 R] r :=
      mem_nhdsWithin.mpr ⟨Ioi (r / 2), isOpen_Ioi, half_lt_self hrpos,
        fun x hx ↦ ⟨hx.1.le, hx.2.2⟩⟩
    exact (hc r ⟨(half_lt_self hrpos).le, hr.2⟩).mono_left (nhdsWithin_le_iff.mpr hnhds)

/-- Cauchy--Schwarz difference bound `(19)`--`(20)`:
$|u(r_2)^2 - u(r_1)^2| \le 2 (\int_{r_1}^{r_2} r (u')^2)^{1/2} (\int_{r_1}^{r_2} u^2 / r)^{1/2}$.
-/
theorem abs_sq_sub_sq_le {R : ℝ} (hR : 0 < R) (u : VortexSpace R) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) :
    |(u r₂) ^ 2 - (u r₁) ^ 2| ≤
      2 * Real.sqrt (∫ s in r₁..r₂, s * (deriv u s) ^ 2) *
        Real.sqrt (∫ s in r₁..r₂, (u s) ^ 2 / s) := by
  rw [u.sq_sub_sq_eq_integral hR ⟨hr₁, hr₁₂.trans hr₂⟩ ⟨hr₁.trans hr₁₂, hr₂⟩,
    intervalIntegral.integral_of_le hr₁₂, intervalIntegral.integral_of_le hr₁₂,
    intervalIntegral.integral_of_le hr₁₂]
  have hsub : Ioo r₁ r₂ ⊆ Ioo 0 R := fun s hs ↦ ⟨hr₁.trans_lt hs.1, hs.2.trans_le hr₂⟩
  have hmeas_eq : volume.restrict (Ioc r₁ r₂) = volume.restrict (Ioo r₁ r₂) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hd : MemLp (u.weightedDeriv : ℝ → ℝ) 2 (volume.restrict (Ioc r₁ r₂)) := by
    rw [hmeas_eq]
    exact (Lp.memLp u.weightedDeriv).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hw : MemLp (u.weightedVal : ℝ → ℝ) 2 (volume.restrict (Ioc r₁ r₂)) := by
    rw [hmeas_eq]
    exact (Lp.memLp u.weightedVal).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hae_du : ∀ᵐ s ∂volume.restrict (Ioc r₁ r₂),
      deriv u s = u.weightedDeriv s / Real.sqrt s := by
    rw [hmeas_eq]
    exact ae_restrict_of_ae_restrict_of_subset hsub (u.ae_deriv_eq_weightedDeriv_div_sqrt hR)
  have hae_wu : ∀ᵐ s ∂volume.restrict (Ioc r₁ r₂), u s / Real.sqrt s = u.weightedVal s := by
    rw [hmeas_eq]
    exact ae_restrict_of_ae_restrict_of_subset hsub u.ae_weightedVal_eq
  have hprod_ae : (fun s ↦ 2 * (u s * deriv u s)) =ᵐ[volume.restrict (Ioc r₁ r₂)]
      fun s ↦ 2 * (u.weightedDeriv s * u.weightedVal s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_du, hae_wu] with s hs hdu hwu
    have hspos : 0 < s := hr₁.trans_lt hs.1
    rw [hdu, ← hwu]
    field_simp [(Real.sqrt_pos.mpr hspos).ne']
  have hsq1 : ∫ s in Ioc r₁ r₂, (u.weightedDeriv s) ^ 2 =
      ∫ s in Ioc r₁ r₂, s * (deriv u s) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_du] with s hs hdu
    have hspos : 0 < s := hr₁.trans_lt hs.1
    rw [hdu, div_pow, Real.sq_sqrt hspos.le]
    field_simp [hspos.ne']
  have hsq2 : ∫ s in Ioc r₁ r₂, (u.weightedVal s) ^ 2 = ∫ s in Ioc r₁ r₂, (u s) ^ 2 / s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_wu] with s hs hwu
    have hspos : 0 < s := hr₁.trans_lt hs.1
    rw [← hwu, div_pow, Real.sq_sqrt hspos.le]
  rw [integral_congr_ae hprod_ae, integral_const_mul, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hle : |∫ s in Ioc r₁ r₂, u.weightedDeriv s * u.weightedVal s| ≤
      ∫ s in Ioc r₁ r₂, |u.weightedDeriv s * u.weightedVal s| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun s ↦ u.weightedDeriv s * u.weightedVal s)
  have hcs := integral_abs_mul_le_sqrt_mul_sqrt hd hw
  rw [hsq1, hsq2] at hcs
  linarith [mul_le_mul_of_nonneg_left (hle.trans hcs) (by norm_num : (0 : ℝ) ≤ 2)]

/-- Pointwise Cauchy--Schwarz inequality `(2.12)`:
$u(r)^2 \le 2 (\int_0^r \rho u_\rho^2 \, d\rho)^{1/2} (\int_0^r \frac{u^2}{\rho} \, d\rho)^{1/2}$
for all $r \in [0, R]$. -/
theorem sq_le_two_mul_sqrt_mul_sqrt {R : ℝ} (hR : 0 < R) (u : VortexSpace R) {r : ℝ}
    (hr : r ∈ Icc 0 R) :
    (u r) ^ 2 ≤
      2 * Real.sqrt (∫ s in (0 : ℝ)..r, s * (deriv u s) ^ 2) *
        Real.sqrt (∫ s in (0 : ℝ)..r, (u s) ^ 2 / s) := by
  have h := u.abs_sq_sub_sq_le hR le_rfl hr.1 hr.2
  rw [u.apply_zero, zero_pow two_ne_zero, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
  exact h

/-- Uniform $L^\infty$ bound $|u(r)| \le \|u\|_H$ for all $r \in [0, R]$. -/
theorem abs_apply_le_norm {R : ℝ} (hR : 0 < R) (u : VortexSpace R) {r : ℝ} (hr : r ∈ Icc 0 R) :
    |u r| ≤ ‖u‖ := by
  have h1 := u.sq_le_two_mul_sqrt_mul_sqrt hR hr
  have hmono1 : ∫ s in (0 : ℝ)..r, s * (deriv u s) ^ 2 ≤
      ∫ s in (0 : ℝ)..R, s * (deriv u s) ^ 2 := by
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hR.le]
    refine setIntegral_mono_set (u.integrableOn_mul_deriv_sq hR) ?_
      (Ioc_subset_Ioc_right hr.2).eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg hs.1.le (sq_nonneg _)
  have hmono2 : ∫ s in (0 : ℝ)..r, (u s) ^ 2 / s ≤ ∫ s in (0 : ℝ)..R, (u s) ^ 2 / s := by
    rw [intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hR.le]
    refine setIntegral_mono_set u.integrableOn_sq_div ?_
      (Ioc_subset_Ioc_right hr.2).eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact div_nonneg (sq_nonneg _) hs.1.le
  set A : ℝ := ∫ s in (0 : ℝ)..R, s * (deriv u s) ^ 2
  set B : ℝ := ∫ s in (0 : ℝ)..R, (u s) ^ 2 / s
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hR.le fun s hs ↦
    mul_nonneg hs.1 (sq_nonneg _)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hR.le fun s hs ↦
    div_nonneg (sq_nonneg _) hs.1
  have hsq_le : (u r) ^ 2 ≤ ‖u‖ ^ 2 := by
    calc (u r) ^ 2
        ≤ 2 * Real.sqrt (∫ s in (0 : ℝ)..r, s * (deriv u s) ^ 2) *
            Real.sqrt (∫ s in (0 : ℝ)..r, (u s) ^ 2 / s) := h1
      _ ≤ 2 * Real.sqrt A * Real.sqrt B := by
            have hmul := mul_le_mul (Real.sqrt_le_sqrt hmono1) (Real.sqrt_le_sqrt hmono2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            linarith
      _ ≤ A + B := by
            have hsq0 : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
            nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
      _ = ‖u‖ ^ 2 := (u.norm_sq_eq_add_integrals hR).symm
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg u)] at hsqrt

/-- Every `u : VortexSpace R` has finite energy $E(u) < \infty$. -/
theorem hasFiniteEnergy {R : ℝ} (hR : 0 < R) (u : VortexSpace R) : HasFiniteEnergy R u := by
  refine hasFiniteEnergy_iff.mpr ⟨u.integrableOn_mul_deriv_sq hR, u.integrableOn_sq_div, ?_⟩
  have hcont : ContinuousOn (fun r ↦ r * (u r) ^ 4) (Icc 0 R) :=
    continuousOn_id.mul ((u.continuousOn_Icc hR).pow 4)
  exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- Function extensionality on `VortexSpace R`: equality on $(0, R)$ determines the Hilbert space
element uniquely. -/
theorem ext_fun {R : ℝ} (hR : 0 < R) {u v : VortexSpace R} (h : ∀ r ∈ Ioo 0 R, u r = v r) :
    u = v := by
  have hw : u.weightedVal = v.weightedVal := by
    refine Lp.ext ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_weightedVal_eq,
      v.ae_weightedVal_eq] with r hr hwu hwv
    rw [← hwu, ← hwv, h r hr]
  have hd : u.weightedDeriv = v.weightedDeriv := by
    refine Lp.ext ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, u.ae_deriv_eq_weightedDeriv_div_sqrt hR,
      v.ae_deriv_eq_weightedDeriv_div_sqrt hR] with r hr hdu hdv
    have heq : u =ᶠ[𝓝 r] v := Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) h
    have hder : deriv u r = deriv v r := heq.deriv_eq
    rw [hdu, hdv] at hder
    exact (div_left_inj₀ (Real.sqrt_pos.mpr hr.1).ne').mp hder
  change (u : vortexSubmodule R) = (v : vortexSubmodule R)
  apply Subtype.ext
  apply (WithLp.ofLp_injective 2)
  exact Prod.ext hd hw

/-! ### Constructors from locally absolutely continuous and admissible profiles -/

private lemma continuousOn_ofLocalAC {R : ℝ} (f : ℝ → ℝ)
    (hfac : ∀ a ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f a R) :
    ContinuousOn f (Ioo 0 R) := by
  intro r hr
  have hac := (hfac (r / 2) ⟨half_pos hr.1, (half_lt_self hr.1).trans hr.2⟩).continuousOn
  rw [uIcc_of_le ((half_lt_self hr.1).le.trans hr.2.le)] at hac
  have hnhds : Icc (r / 2) R ∈ 𝓝 r := Icc_mem_nhds (half_lt_self hr.1) hr.2
  exact (hac r ⟨(half_lt_self hr.1).le, hr.2.le⟩).continuousAt hnhds |>.continuousWithinAt

private lemma memLp_weightedDeriv_ofLocalAC {R : ℝ} (f : ℝ → ℝ)
    (hfd : IntegrableOn (fun r ↦ r * (deriv f r) ^ 2) (Ioc 0 R)) :
    MemLp (fun r ↦ Real.sqrt r * deriv f r) 2 (vortexMeasure R) := by
  have hmeas_eq : volume.restrict (Ioc 0 R) = vortexMeasure R :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hd_meas : AEStronglyMeasurable (fun r ↦ Real.sqrt r * deriv f r) (vortexMeasure R) :=
    Real.continuous_sqrt.aestronglyMeasurable.mul (aestronglyMeasurable_deriv f (vortexMeasure R))
  rw [memLp_two_iff_integrable_sq hd_meas]
  rw [IntegrableOn, hmeas_eq] at hfd
  refine hfd.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [mul_pow, Real.sq_sqrt hr.1.le]

private lemma memLp_weightedVal_ofLocalAC {R : ℝ} (f : ℝ → ℝ)
    (hfac : ∀ a ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f a R)
    (hfw : IntegrableOn (fun r ↦ (f r) ^ 2 / r) (Ioc 0 R)) :
    MemLp (fun r ↦ f r / Real.sqrt r) 2 (vortexMeasure R) := by
  have hmeas_eq : volume.restrict (Ioc 0 R) = vortexMeasure R :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hw_cont : ContinuousOn (fun r ↦ f r / Real.sqrt r) (Ioo 0 R) :=
    (continuousOn_ofLocalAC f hfac).div Real.continuous_sqrt.continuousOn
      fun r hr ↦ (Real.sqrt_pos.mpr hr.1).ne'
  have hw_meas : AEStronglyMeasurable (fun r ↦ f r / Real.sqrt r) (vortexMeasure R) :=
    hw_cont.aestronglyMeasurable measurableSet_Ioo
  rw [memLp_two_iff_integrable_sq hw_meas]
  rw [IntegrableOn, hmeas_eq] at hfw
  refine hfw.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [div_pow, Real.sq_sqrt hr.1.le]

/-- Construct an element of `VortexSpace R` from any function `f : ℝ → ℝ` vanishing at $R$,
absolutely continuous on $[a, R]$ for every $a \in (0, R)$, with finite weighted $L^2$ norms
$\int_0^R r (f')^2 \, dr < \infty$ and $\int_0^R \frac{f^2}{r} \, dr < \infty$. -/
def ofLocalAC {R : ℝ} (f : ℝ → ℝ) (hfR : f R = 0)
    (hfac : ∀ a ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f a R)
    (hfd : IntegrableOn (fun r ↦ r * (deriv f r) ^ 2) (Ioc 0 R))
    (hfw : IntegrableOn (fun r ↦ (f r) ^ 2 / r) (Ioc 0 R)) : VortexSpace R := by
  have hd_memLp := memLp_weightedDeriv_ofLocalAC f hfd
  have hw_memLp := memLp_weightedVal_ofLocalAC f hfac hfw
  let d : Lp ℝ 2 (vortexMeasure R) := hd_memLp.toLp (fun r ↦ Real.sqrt r * deriv f r)
  let w : Lp ℝ 2 (vortexMeasure R) := hw_memLp.toLp (fun r ↦ f r / Real.sqrt r)
  have hmem : WithLp.toLp 2 (d, w) ∈ vortexSubmodule R := by
    rw [mem_vortexSubmodule_iff]
    have hd_ae : (d : ℝ → ℝ) =ᵐ[vortexMeasure R] fun r ↦ Real.sqrt r * deriv f r :=
      hd_memLp.coeFn_toLp
    have hw_ae : (w : ℝ → ℝ) =ᵐ[vortexMeasure R] fun r ↦ f r / Real.sqrt r :=
      hw_memLp.coeFn_toLp
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_ae] with r hr hwr
    rw [hwr, radialRecover_def]
    have hr' : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le⟩
    simp only [hr', ↓reduceIte]
    have hmeas_r : volume.restrict (Ioc r R) = volume.restrict (Ioo r R) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    have hsub_r : Ioo r R ⊆ Ioo 0 R := fun s hs ↦ ⟨hr.1.trans hs.1, hs.2⟩
    have hd_r : ∀ᵐ s ∂volume.restrict (Ioc r R), d s / Real.sqrt s = deriv f s := by
      rw [hmeas_r]
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hsub_r hd_ae] with s hs hds
      have hspos : 0 < s := hr.1.trans hs.1
      rw [hds]
      exact mul_div_cancel_left₀ (deriv f s) (Real.sqrt_pos.mpr hspos).ne'
    have hint_eq : ∫ s in r..R, d s / Real.sqrt s = ∫ s in r..R, deriv f s := by
      rw [intervalIntegral.integral_of_le hr.2.le, intervalIntegral.integral_of_le hr.2.le]
      exact integral_congr_ae hd_r
    rw [hint_eq, (hfac r hr).integral_deriv_eq_sub, hfR]
    ring
  exact (⟨WithLp.toLp 2 (d, w), hmem⟩ : vortexSubmodule R)

/-- Pointwise agreement of `ofLocalAC` with `f` on `(0, R]`. -/
theorem ofLocalAC_apply {R : ℝ} (f : ℝ → ℝ) (hfR : f R = 0)
    (hfac : ∀ a ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f a R)
    (hfd : IntegrableOn (fun r ↦ r * (deriv f r) ^ 2) (Ioc 0 R))
    (hfw : IntegrableOn (fun r ↦ (f r) ^ 2 / r) (Ioc 0 R))
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    ofLocalAC f hfR hfac hfd hfw r = f r := by
  have hR : 0 < R := hr.1.trans_le hr.2
  rcases eq_or_lt_of_le hr.2 with rfl | hrlt
  · rw [apply_R, hfR]
  · have hmem : (ofLocalAC f hfR hfac hfd hfw).weightedVal =ᵐ[vortexMeasure R]
        fun s ↦ f s / Real.sqrt s := by
      unfold ofLocalAC weightedVal
      exact (memLp_weightedVal_ofLocalAC f hfac hfw).coeFn_toLp
    have hae := (ofLocalAC f hfR hfac hfd hfw).ae_weightedVal_eq.trans hmem
    have hcont_l : ContinuousOn (ofLocalAC f hfR hfac hfd hfw) (Ioo 0 R) :=
      ((ofLocalAC f hfR hfac hfd hfw).continuousOn_Icc hR).mono Ioo_subset_Icc_self
    have hcont_f : ContinuousOn f (Ioo 0 R) := continuousOn_ofLocalAC f hfac
    have heq_ae : (ofLocalAC f hfR hfac hfd hfw : ℝ → ℝ) =ᵐ[vortexMeasure R] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hae] with s hs hs_eq
      exact (div_left_inj₀ (Real.sqrt_pos.mpr hs.1).ne').mp hs_eq
    by_contra hne
    have hdiff_cont : ContinuousAt (fun x ↦ ofLocalAC f hfR hfac hfd hfw x - f x) r :=
      (hcont_l.continuousAt (isOpen_Ioo.mem_nhds ⟨hr.1, hrlt⟩)).sub
        (hcont_f.continuousAt (isOpen_Ioo.mem_nhds ⟨hr.1, hrlt⟩))
    have hne_nhds : ∀ᶠ x in 𝓝 r, ofLocalAC f hfR hfac hfd hfw x ≠ f x :=
      (hdiff_cont.eventually_ne (sub_ne_zero.mpr hne)).mono fun _ hx ↦ sub_ne_zero.mp hx
    obtain ⟨U, hUsub, hUopen, hrU⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem hne_nhds (isOpen_Ioo.mem_nhds ⟨hr.1, hrlt⟩))
    have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨r, hrU⟩
    have hUzero : volume U = 0 := by
      have hsub_null : U ⊆ {x ∈ Ioo 0 R | ofLocalAC f hfR hfac hfd hfw x ≠ f x} :=
        fun x hx ↦ ⟨(hUsub hx).2, (hUsub hx).1⟩
      have hnull : volume {x ∈ Ioo 0 R | ofLocalAC f hfR hfac hfd hfw x ≠ f x} = 0 := by
        have h1 : (vortexMeasure R) {x | ofLocalAC f hfR hfac hfd hfw x ≠ f x} = 0 :=
          ae_iff.mp heq_ae
        rw [vortexMeasure, Measure.restrict_apply' measurableSet_Ioo, inter_comm] at h1
        exact h1
      exact measure_mono_null hsub_null hnull
    exact hUpos.ne' hUzero

/-- Pointwise agreement of `ofLocalAC` with `f` on `[0, R]` when $f(0) = 0$. -/
theorem ofLocalAC_apply_Icc {R : ℝ} (f : ℝ → ℝ) (hf0 : f 0 = 0) (hfR : f R = 0)
    (hfac : ∀ a ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f a R)
    (hfd : IntegrableOn (fun r ↦ r * (deriv f r) ^ 2) (Ioc 0 R))
    (hfw : IntegrableOn (fun r ↦ (f r) ^ 2 / r) (Ioc 0 R))
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    ofLocalAC f hfR hfac hfd hfw r = f r := by
  rcases eq_or_lt_of_le hr.1 with rfl | hrpos
  · rw [apply_zero, hf0]
  · exact ofLocalAC_apply f hfR hfac hfd hfw ⟨hrpos, hr.2⟩

/-- Pointwise derivative agreement of `ofLocalAC` with `f` on `(0, R)`. -/
theorem deriv_ofLocalAC {R : ℝ} (f : ℝ → ℝ) (hfR : f R = 0)
    (hfac : ∀ a ∈ Ioo 0 R, AbsolutelyContinuousOnInterval f a R)
    (hfd : IntegrableOn (fun r ↦ r * (deriv f r) ^ 2) (Ioc 0 R))
    (hfw : IntegrableOn (fun r ↦ (f r) ^ 2 / r) (Ioc 0 R))
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    deriv (ofLocalAC f hfR hfac hfd hfw) r = deriv f r := by
  have heq : (ofLocalAC f hfR hfac hfd hfw : ℝ → ℝ) =ᶠ[𝓝 r] f :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun x hx ↦
      ofLocalAC_apply f hfR hfac hfd hfw ⟨hx.1, hx.2.le⟩
  exact heq.deriv_eq

/-- Embed an admissible function `f` (`IsAdmissible R f`) into the Hilbert space `VortexSpace R`.
-/
def ofAdmissible {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : IsAdmissible R f) : VortexSpace R :=
  let hf' := isAdmissible_iff.mp hf
  let hfe := hasFiniteEnergy_iff.mp hf'.2.2.2
  ofLocalAC f hf'.2.2.1
    (fun a ha ↦ hf'.1.mono (by
      rw [uIcc_of_le ha.2.le, uIcc_of_le hR.le]; exact Icc_subset_Icc_left ha.1.le))
    hfe.1 hfe.2.1

/-- `ofAdmissible` agrees pointwise with `f` on `[0, R]`. -/
theorem ofAdmissible_apply {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : IsAdmissible R f)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    ofAdmissible hR hf r = f r := by
  have hf' := isAdmissible_iff.mp hf
  have hfe := hasFiniteEnergy_iff.mp hf'.2.2.2
  exact ofLocalAC_apply_Icc f hf'.2.1 hf'.2.2.1
    (fun a ha ↦ hf'.1.mono (by
      rw [uIcc_of_le ha.2.le, uIcc_of_le hR.le]; exact Icc_subset_Icc_left ha.1.le))
    hfe.1 hfe.2.1 hr

/-- `ofAdmissible` preserves `deriv` at every point of `(0, R)`. -/
theorem deriv_ofAdmissible {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : IsAdmissible R f)
    {r : ℝ} (hr : r ∈ Ioo 0 R) :
    deriv (ofAdmissible hR hf) r = deriv f r := by
  have hf' := isAdmissible_iff.mp hf
  have hfe := hasFiniteEnergy_iff.mp hf'.2.2.2
  exact deriv_ofLocalAC f hf'.2.2.1
    (fun a ha ↦ hf'.1.mono (by
      rw [uIcc_of_le ha.2.le, uIcc_of_le hR.le]; exact Icc_subset_Icc_left ha.1.le))
    hfe.1 hfe.2.1 hr

/-- `ofAdmissible` preserves `beamPower`. -/
theorem beamPower_ofAdmissible {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : IsAdmissible R f) :
    beamPower R (ofAdmissible hR hf) = beamPower R f := by
  rw [beamPower_def, beamPower_def]
  congr 1
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [ofAdmissible_apply hR hf (Ioo_subset_Icc_self hr)]

/-- `ofAdmissible` preserves `actionFunctional`. -/
theorem actionFunctional_ofAdmissible {R : ℝ} (hR : 0 < R) (n : ℤ) (V : ℝ → ℝ) (s : ℝ)
    {f : ℝ → ℝ} (hf : IsAdmissible R f) :
    actionFunctional R n V s (ofAdmissible hR hf) = actionFunctional R n V s f := by
  rw [actionFunctional_def, actionFunctional_def]
  congr 1
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [ofAdmissible_apply hR hf (Ioo_subset_Icc_self hr), deriv_ofAdmissible hR hf hr]

/-- `ofAdmissible` preserves `saddleAction`. -/
theorem saddleAction_ofAdmissible {R : ℝ} (hR : 0 < R) (n : ℤ) (V : ℝ → ℝ) (β : ℝ)
    {f : ℝ → ℝ} (hf : IsAdmissible R f) :
    saddleAction R n V β (ofAdmissible hR hf) = saddleAction R n V β f := by
  rw [saddleAction_def, saddleAction_def]
  congr 1
  rw [intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_of_le hR.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  rw [ofAdmissible_apply hR hf (Ioo_subset_Icc_self hr), deriv_ofAdmissible hR hf hr]

end VortexSpace

end Papers.arxiv_1209_1449

end
