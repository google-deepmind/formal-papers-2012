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
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_1210_1912.CartesianMethod

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Compact

/-!
# Near-Second-Order Convergence of the Cartesian Thin-Disk Method

This module establishes the analytical near-second-order convergence theory for the uniform
Cartesian thin-disk self-gravity method (`manuscriptR2T2.tex`,
Section 5.1 `\label{secAccurcy}`, lines 718–744) under standard Lean axioms:

* Logarithmic off-diagonal singular integral bound $4\pi \ln(2N)$ on
  `g.domain \ g.cellBox i j`: `integrableOn_inv_sq_domain_diff_cellBox`,
  `integral_inv_sq_domain_diff_cellBox_le`, `integral_abs_forceXKernel_domain_diff_le`,
  `integral_abs_forceYKernel_domain_diff_le`.
* Quadratic 2D Taylor remainder bound and exact Cauchy principal-value existence:
  `abs_sub_linearDensityApprox_le`, `hasThinDiskForceXPV_of_contDiff`,
  `hasThinDiskForceYPV_of_contDiff`.
* Pointwise and discrete $L^1$/$L^2$/$L^\infty$ $O((\Delta x)^2 |\ln \Delta x|)$ error bounds:
  `cartesianMethodForceX_error_le`, `cartesianMethodForceY_error_le`, `gridL1Norm`,
  `gridL2Norm`, `gridLinfNorm`, `cartesianMethodForceX_gridLinf_le`,
  `cartesianMethodForceX_gridL1_le`, `cartesianMethodForceX_gridL2_le`,
  `cartesianMethodForceY_gridLinf_le`, `cartesianMethodForceY_gridL1_le`,
  `cartesianMethodForceY_gridL2_le`, `cartesianMethodForceX_example1_gridLinf_le`,
  `cartesianMethodForceY_example1_gridLinf_le`.
* Dyadic $O((k+1)/4^k)$ convergence to zero and compactly supported $C^2$ non-vacuity witness:
  `dyadicCartesianGrid`, `cartesianMethodForceX_dyadic_gridLinf_le`,
  `tendsto_cartesianMethodForceX_dyadic_gridLinf`,
  `tendsto_cartesianMethodForceX_dyadic_gridL1`,
  `tendsto_cartesianMethodForceX_dyadic_gridL2`,
  `tendsto_cartesianMethodForceY_dyadic_gridLinf`, `smoothBumpDensity`,
  `smoothBumpDensity_witness`.

## Source correspondence

* `manuscriptR2T2.tex` (`arXiv:1210.1912v1`, Section 5.1
  `\label{secAccurcy}`, lines 718–744): `integral_inv_sq_domain_diff_cellBox_le`,
  `integral_abs_forceXKernel_domain_diff_le`, `cartesianMethodForceX_error_le`,
  `cartesianMethodForceY_error_le`, `gridL1Norm`, `gridL2Norm`, `gridLinfNorm`,
  `cartesianMethodForceX_example1_gridLinf_le`, `tendsto_cartesianMethodForceX_dyadic_gridLinf`.

-/

public section

open scoped BigOperators
open MeasureTheory Set Filter

namespace Papers.arxiv_1210_1912

/-! ### Near-Second-Order $O((\Delta x)^2 |\ln \Delta x|)$ Convergence of the Cartesian Method -/

private lemma setIntegral_union_le_of_nonneg {s t : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) {f : ℝ × ℝ → ℝ}
    (hfs : IntegrableOn f s volume) (hft : IntegrableOn f t volume) (hnn : ∀ p, 0 ≤ f p) :
    ∫ p in s ∪ t, f p ≤ (∫ p in s, f p) + ∫ p in t, f p := by
  have hunion : s ∪ t = s ∪ (t \ s) := Set.union_sdiff_self.symm
  have hle : ∫ p in t \ s, f p ≤ ∫ p in t, f p :=
    setIntegral_mono_set hft (Eventually.of_forall hnn)
      (Eventually.of_forall fun _ hp ↦ Set.sdiff_subset hp)
  rw [hunion,
    setIntegral_union disjoint_sdiff_right (ht.diff hs) hfs (hft.mono_set Set.sdiff_subset)]
  linarith

private lemma integral_inv_sq_strip_right {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ p : ℝ × ℝ in Icc a b ×ˢ Icc (-b) b, (p.1 ^ 2 + p.2 ^ 2)⁻¹ ≤ Real.pi * Real.log (b / a) := by
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹) (Icc a b ×ˢ Icc (-b) b) :=
    ContinuousOn.inv₀ (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn)
      fun p hp ↦ by have : 0 < p.1 := ha.trans_le hp.1.1; positivity
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹)
      (Icc a b ×ˢ Icc (-b) b) volume :=
    hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹)
      (Icc a b ×ˢ Icc (-b) b) (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  have hinner : ∀ u ∈ Icc a b, ∫ v in Icc (-b) b, (u ^ 2 + v ^ 2)⁻¹ ≤ Real.pi * u⁻¹ := by
    rintro u ⟨hau, _⟩
    have hu : 0 < u := ha.trans_le hau
    have hb0 : 0 ≤ b := ha.le.trans hab
    rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (a := -b) (b := b)),
      ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
    have hd : ∀ v : ℝ, HasDerivAt (fun t : ℝ ↦ u⁻¹ * Real.arctan (t / u))
        ((u ^ 2 + v ^ 2)⁻¹) v := fun v ↦ by
      convert ((Real.hasDerivAt_arctan (v / u)).comp v ((hasDerivAt_id' v).div_const u)).const_mul
        u⁻¹ using 1
      · ext t; rfl
      · have hune : u ≠ 0 := hu.ne'; field_simp
    have hci : ContinuousOn (fun v : ℝ ↦ (u ^ 2 + v ^ 2)⁻¹) (uIcc (-b) b) :=
      ContinuousOn.inv₀ ((continuous_const.add (continuous_pow 2)).continuousOn)
        fun _ _ ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v) hci.intervalIntegrable,
      neg_div, Real.arctan_neg]
    have harctan_lt : Real.arctan (b / u) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    have hu_inv : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.le
    nlinarith
  have hpi_int : IntegrableOn (fun u : ℝ ↦ Real.pi * u⁻¹) (Icc a b) volume :=
    (continuousOn_const.mul (continuousOn_inv₀.mono
      fun u (hu : u ∈ Icc a b) ↦ (ha.trans_le hu.1).ne')).integrableOn_compact isCompact_Icc
  have houter_int : IntegrableOn (fun u : ℝ ↦ ∫ v in Icc (-b) b, (u ^ 2 + v ^ 2)⁻¹)
      (Icc a b) volume := by
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹)
        ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (-b) b))) := by
      rwa [Measure.prod_restrict]
    exact hprod_int.integral_prod_left
  calc ∫ u in Icc a b, ∫ v in Icc (-b) b, (u ^ 2 + v ^ 2)⁻¹
      ≤ ∫ u in Icc a b, Real.pi * u⁻¹ :=
        setIntegral_mono_on houter_int hpi_int measurableSet_Icc hinner
    _ = Real.pi * ∫ u in a..b, u⁻¹ := by
        rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (a := a) (b := b)),
          ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul]
    _ = Real.pi * Real.log (b / a) := by rw [integral_inv_of_pos ha (ha.trans_le hab)]

private lemma integral_inv_sq_annulus_box_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹)
      ((Icc (-b) b ×ˢ Icc (-b) b) \ (Ioo (-a) a ×ˢ Ioo (-a) a)) volume ∧
    ∫ p : ℝ × ℝ in (Icc (-b) b ×ˢ Icc (-b) b) \ (Ioo (-a) a ×ˢ Ioo (-a) a),
      (p.1 ^ 2 + p.2 ^ 2)⁻¹ ≤ 4 * Real.pi * Real.log (b / a) := by
  let f : ℝ × ℝ → ℝ := fun p ↦ (p.1 ^ 2 + p.2 ^ 2)⁻¹
  let S₁ : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-b) b
  let S₂ : Set (ℝ × ℝ) := Icc (-b) (-a) ×ˢ Icc (-b) b
  let S₃ : Set (ℝ × ℝ) := Icc (-b) b ×ˢ Icc a b
  let S₄ : Set (ℝ × ℝ) := Icc (-b) b ×ˢ Icc (-b) (-a)
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ by simp only [f]; positivity
  have hmBox : ∀ {x₁ x₂ y₁ y₂ : ℝ}, MeasurableSet (Icc x₁ x₂ ×ˢ Icc y₁ y₂) :=
    fun {_ _ _ _} ↦ measurableSet_Icc.prod measurableSet_Icc
  have hS₁_int : IntegrableOn f S₁ volume :=
    (ContinuousOn.inv₀ (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn)
      fun p (hp : p ∈ Icc a b ×ˢ Icc (-b) b) ↦
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (ha.trans_le hp.1.1)) (sq_nonneg p.2)).ne'
      ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hS₁_le : ∫ p in S₁, f p ≤ Real.pi * Real.log (b / a) := integral_inv_sq_strip_right ha hab
  have hsym : ∀ (e : ℝ × ℝ ≃ᵐ ℝ × ℝ) {T₁ T₂ : Set (ℝ × ℝ)},
      MeasurePreserving e volume volume → (∀ p, f (e p) = f p) → MeasurableSet T₂ →
      e ⁻¹' T₁ = T₂ → IntegrableOn f T₁ volume →
      IntegrableOn f T₂ volume ∧ ∫ p in T₂, f p = ∫ p in T₁, f p := by
    intro e T₁ T₂ hmp hfe hmT₂ hpre hT₁
    have hcomp : f ∘ e = f := funext hfe
    refine ⟨by rw [← hpre, ← hcomp]; exact
      (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hT₁, ?_⟩
    have hchg := hmp.setIntegral_preimage_emb e.measurableEmbedding f T₁
    rw [hpre] at hchg; rw [← hchg]
    exact setIntegral_congr_fun hmT₂ fun p _ ↦ (hfe p).symm
  let e₂ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.neg ℝ) (MeasurableEquiv.addRight 0)
  obtain ⟨hS₂_int, hS₂_eq⟩ := hsym e₂
    ((Measure.measurePreserving_neg volume).prod (measurePreserving_add_right volume 0))
    (fun ⟨u, v⟩ ↦ by change ((-u) ^ 2 + (v + 0) ^ 2)⁻¹ = (u ^ 2 + v ^ 2)⁻¹; ring_nf) hmBox
    (by
      ext ⟨u, v⟩
      change (-u ∈ Icc a b ∧ v + 0 ∈ Icc (-b) b) ↔ (u ∈ Icc (-b) (-a) ∧ v ∈ Icc (-b) b)
      simp only [add_zero, mem_Icc]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩) hS₁_int
  have hmp₃ : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hfe₃ : ∀ p : ℝ × ℝ, f (MeasurableEquiv.prodComm p) = f p := fun ⟨u, v⟩ ↦ by
    change (v ^ 2 + u ^ 2)⁻¹ = (u ^ 2 + v ^ 2)⁻¹; ring_nf
  obtain ⟨hS₃_int, hS₃_eq⟩ := hsym MeasurableEquiv.prodComm hmp₃ hfe₃ hmBox
    (by ext ⟨u, v⟩; exact and_comm) hS₁_int
  obtain ⟨hS₄_int, hS₄_eq⟩ := hsym MeasurableEquiv.prodComm hmp₃ hfe₃ hmBox
    (by ext ⟨u, v⟩; exact and_comm) hS₂_int
  have hcover : (Icc (-b) b ×ˢ Icc (-b) b) \ (Ioo (-a) a ×ˢ Ioo (-a) a) ⊆
      (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) := by
    rintro ⟨u, v⟩ ⟨⟨hu, hv⟩, hnot⟩
    simp only [mem_prod, mem_Ioo, not_and_or, not_lt] at hnot
    rcases hnot with (h1 | h2) | (h3 | h4)
    · exact Or.inl (Or.inr ⟨⟨hu.1, h1⟩, hv⟩)
    · exact Or.inl (Or.inl ⟨⟨h2, hu.2⟩, hv⟩)
    · exact Or.inr (Or.inr ⟨hu, ⟨hv.1, h3⟩⟩)
    · exact Or.inr (Or.inl ⟨hu, ⟨h4, hv.2⟩⟩)
  have hunion_int : IntegrableOn f ((S₁ ∪ S₂) ∪ (S₃ ∪ S₄)) volume :=
    (hS₁_int.union hS₂_int).union (hS₃_int.union hS₄_int)
  refine ⟨hunion_int.mono_set hcover, ?_⟩
  have hle_cov := setIntegral_mono_set hunion_int (Eventually.of_forall hf_nn)
    (Eventually.of_forall fun _ hp ↦ hcover hp)
  have hle_u1 := setIntegral_union_le_of_nonneg (hmBox.union hmBox) (hmBox.union hmBox)
    (hS₁_int.union hS₂_int) (hS₃_int.union hS₄_int) hf_nn
  have hle_u2 := setIntegral_union_le_of_nonneg hmBox hmBox hS₁_int hS₂_int hf_nn
  have hle_u3 := setIntegral_union_le_of_nonneg hmBox hmBox hS₃_int hS₄_int hf_nn
  linarith [hS₁_le, hS₂_eq, hS₃_eq, hS₄_eq]

private lemma domain_diff_cellBox_subset_preimage_annulus (g : CartesianGrid)
    (i j : Fin g.numZones) :
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      MeasurableEquiv.prodCongr (MeasurableEquiv.subRight (g.centerX i))
        (MeasurableEquiv.subRight (g.centerY j))
    g.domain \ g.cellBox i j ⊆
      e ⁻¹' ((Icc (-(2 * g.halfWidth)) (2 * g.halfWidth) ×ˢ
        Icc (-(2 * g.halfWidth)) (2 * g.halfWidth)) \
        (Ioo (-(g.dx / 2)) (g.dx / 2) ×ˢ Ioo (-(g.dx / 2)) (g.dx / 2))) := by
  intro e ⟨u, v⟩ ⟨hpD, hpnot⟩
  have hc := g.cellBox_subset_domain i j (g.center_mem_cellBox i j)
  simp only [CartesianGrid.domain_apply, mem_prod, mem_Icc] at hpD hc
  change (u - g.centerX i ∈ Icc (-(2 * g.halfWidth)) (2 * g.halfWidth) ∧
      v - g.centerY j ∈ Icc (-(2 * g.halfWidth)) (2 * g.halfWidth)) ∧
    (u - g.centerX i, v - g.centerY j) ∉
      Ioo (-(g.dx / 2)) (g.dx / 2) ×ˢ Ioo (-(g.dx / 2)) (g.dx / 2)
  refine ⟨⟨⟨by linarith [hpD.1.1, hc.1.2], by linarith [hpD.1.2, hc.1.1]⟩,
    ⟨by linarith [hpD.2.1, hc.2.2], by linarith [hpD.2.2, hc.2.1]⟩⟩, fun hin ↦ hpnot ?_⟩
  simp only [mem_prod, mem_Ioo] at hin
  rw [CartesianGrid.cellBox_apply, CartesianGrid.edgeY_apply, CartesianGrid.edgeY_apply]
  have hcy := g.centerY_apply j
  exact ⟨⟨by linarith [hin.1.1, g.centerX_sub_edgeX i],
    by linarith [hin.1.2, g.edgeX_succ_sub_centerX i]⟩,
    ⟨by linarith [hin.2.1, hcy, g.centerX_sub_edgeX j],
      by linarith [hin.2.2, hcy, g.edgeX_succ_sub_centerX j]⟩⟩

private lemma half_dx_le_two_halfWidth (g : CartesianGrid) : g.dx / 2 ≤ 2 * g.halfWidth := by
  rw [CartesianGrid.dx_apply]
  have hN : (1 : ℝ) ≤ g.numZones := Nat.one_le_cast.mpr g.numZones_pos
  have hM : 0 < g.halfWidth := g.halfWidth_pos
  linarith [div_le_self (by positivity : 0 ≤ 2 * g.halfWidth) hN]

/-- Integrability of the inverse-square singular weight $((x' - x_i)^2 + (y' - y_j)^2)^{-1}$ on
the off-diagonal domain `g.domain \ g.cellBox i j`. -/
theorem integrableOn_inv_sq_domain_diff_cellBox (g : CartesianGrid) (i j : Fin g.numZones) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)⁻¹)
      (g.domain \ g.cellBox i j) volume := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.subRight (g.centerX i))
      (MeasurableEquiv.subRight (g.centerY j))
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_sub_right volume (g.centerX i)).prod
      (measurePreserving_sub_right volume (g.centerY j))
  exact ((hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr
    (integral_inv_sq_annulus_box_le (half_pos g.dx_pos) (half_dx_le_two_halfWidth g)).1).mono_set
    (domain_diff_cellBox_subset_preimage_annulus g i j)

/-- Logarithmic upper bound on the off-diagonal inverse-square integral:
$\iint_{[-M, M]^2 \setminus D_{i,j}} ((x' - x_i)^2 + (y' - y_j)^2)^{-1} \le 4\pi \ln(2N)$. -/
theorem integral_inv_sq_domain_diff_cellBox_le (g : CartesianGrid) (i j : Fin g.numZones) :
    ∫ p : ℝ × ℝ in g.domain \ g.cellBox i j,
      ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)⁻¹ ≤
      4 * Real.pi * Real.log (2 * (g.numZones : ℝ)) := by
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.subRight (g.centerX i))
      (MeasurableEquiv.subRight (g.centerY j))
  have hmp : MeasurePreserving e volume volume :=
    (measurePreserving_sub_right volume (g.centerX i)).prod
      (measurePreserving_sub_right volume (g.centerY j))
  let A : Set (ℝ × ℝ) := (Icc (-(2 * g.halfWidth)) (2 * g.halfWidth) ×ˢ
    Icc (-(2 * g.halfWidth)) (2 * g.halfWidth)) \
    (Ioo (-(g.dx / 2)) (g.dx / 2) ×ˢ Ioo (-(g.dx / 2)) (g.dx / 2))
  obtain ⟨hann_int, hann_le⟩ :=
    integral_inv_sq_annulus_box_le (half_pos g.dx_pos) (half_dx_le_two_halfWidth g)
  have hpre_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)⁻¹) (e ⁻¹' A) volume :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr hann_int
  have hmono := setIntegral_mono_set hpre_int (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun _ hp ↦ domain_diff_cellBox_subset_preimage_annulus g i j hp)
  have hchg : ∫ p in e ⁻¹' A, ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)⁻¹ =
      ∫ q in A, (q.1 ^ 2 + q.2 ^ 2)⁻¹ :=
    hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q : ℝ × ℝ ↦ (q.1 ^ 2 + q.2 ^ 2)⁻¹) A
  have hratio : 2 * g.halfWidth / (g.dx / 2) = 2 * (g.numZones : ℝ) := by
    rw [CartesianGrid.dx_apply]
    have hM : g.halfWidth ≠ 0 := g.halfWidth_pos.ne'
    have hN : (g.numZones : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.numZones_pos.ne'
    field_simp
  linarith [hmono, hchg, hann_le, show 4 * Real.pi * Real.log (2 * g.halfWidth / (g.dx / 2)) =
    4 * Real.pi * Real.log (2 * (g.numZones : ℝ)) by rw [hratio]]

private lemma integral_abs_kernel_domain_diff_le (g : CartesianGrid) (i j : Fin g.numZones)
    (K : ℝ × ℝ → ℝ) (hK_meas : Measurable K)
    (hK_bound : ∀ p : ℝ × ℝ, |K p| ≤ ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)⁻¹) :
    ∫ p : ℝ × ℝ in g.domain \ g.cellBox i j, |K p| ≤
      4 * Real.pi * Real.log (2 * (g.numZones : ℝ)) := by
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ |K p|) (g.domain \ g.cellBox i j) volume :=
    (integrableOn_inv_sq_domain_diff_cellBox g i j).mono'
      (continuous_abs.measurable.comp hK_meas).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hK_bound p)
  have hdom_meas : MeasurableSet (g.domain \ g.cellBox i j) := by
    rw [CartesianGrid.domain_apply]
    exact (measurableSet_Icc.prod measurableSet_Icc).diff (g.measurableSet_cellBox i j)
  exact (setIntegral_mono_on hint (integrableOn_inv_sq_domain_diff_cellBox g i j) hdom_meas
    fun p _ ↦ hK_bound p).trans (integral_inv_sq_domain_diff_cellBox_le g i j)

private lemma measurable_forceXKernel_at (x y : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ forceXKernel x y p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ forceXKernel x y p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.1 - x) / ((p.1 - x) ^ 2 + (p.2 - y) ^ 2) ^ ((3 : ℝ) / 2) := by
    ext p; rw [forceXKernel_apply]
  rw [h]; exact (measurable_fst.sub_const _).div
    ((((measurable_fst.sub_const _).pow_const 2).add
      ((measurable_snd.sub_const _).pow_const 2)).pow_const _)

private lemma measurable_forceYKernel_at (x y : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ forceYKernel x y p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ forceYKernel x y p.1 p.2) =
      fun p : ℝ × ℝ ↦ (p.2 - y) / ((p.1 - x) ^ 2 + (p.2 - y) ^ 2) ^ ((3 : ℝ) / 2) := by
    ext p; rw [forceYKernel_apply]
  rw [h]; exact (measurable_snd.sub_const _).div
    ((((measurable_fst.sub_const _).pow_const 2).add
      ((measurable_snd.sub_const _).pow_const 2)).pow_const _)

/-- Off-diagonal $L^1$ bound on `forceXKernel`:
$\iint_{[-M, M]^2 \setminus D_{i,j}} |K^x(x_i, y_j; x', y')| \le 4\pi \ln(2N)$. -/
theorem integral_abs_forceXKernel_domain_diff_le (g : CartesianGrid) (i j : Fin g.numZones) :
    ∫ p : ℝ × ℝ in g.domain \ g.cellBox i j, |forceXKernel (g.centerX i) (g.centerY j) p.1 p.2| ≤
      4 * Real.pi * Real.log (2 * (g.numZones : ℝ)) :=
  integral_abs_kernel_domain_diff_le g i j _ (measurable_forceXKernel_at _ _)
    fun p ↦ abs_forceXKernel_le_inv_sq _ _ p.1 p.2

/-- Off-diagonal $L^1$ bound on `forceYKernel`:
$\iint_{[-M, M]^2 \setminus D_{i,j}} |K^y(x_i, y_j; x', y')| \le 4\pi \ln(2N)$. -/
theorem integral_abs_forceYKernel_domain_diff_le (g : CartesianGrid) (i j : Fin g.numZones) :
    ∫ p : ℝ × ℝ in g.domain \ g.cellBox i j, |forceYKernel (g.centerX i) (g.centerY j) p.1 p.2| ≤
      4 * Real.pi * Real.log (2 * (g.numZones : ℝ)) :=
  integral_abs_kernel_domain_diff_le g i j _ (measurable_forceYKernel_at _ _)
    fun p ↦ abs_forceYKernel_le_inv_sq _ _ p.1 p.2

private lemma fderiv_apply_eq_partials {σ : ℝ × ℝ → ℝ} {c : ℝ × ℝ}
    (hd : DifferentiableAt ℝ σ c) (v : ℝ × ℝ) :
    fderiv ℝ σ c v =
      deriv (fun s : ℝ ↦ σ (s, c.2)) c.1 * v.1 + deriv (fun s : ℝ ↦ σ (c.1, s)) c.2 * v.2 := by
  have hx : HasDerivAt (fun s : ℝ ↦ σ (s, c.2)) (fderiv ℝ σ c (1, 0)) c.1 := by
    simpa [Function.comp_def] using
      (hd.hasFDerivAt.comp c.1 (hasFDerivAt_prodMk_left c.1 c.2)).hasDerivAt
  have hy : HasDerivAt (fun s : ℝ ↦ σ (c.1, s)) (fderiv ℝ σ c (0, 1)) c.2 := by
    simpa [Function.comp_def] using
      (hd.hasFDerivAt.comp c.2 (hasFDerivAt_prodMk_right c.1 c.2)).hasDerivAt
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hx.deriv, hy.deriv]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

private lemma abs_sub_linearDensityApprox_le_on_convex {σ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hU : Convex ℝ U) (hB0 : 0 ≤ B)
    (hB : ∀ q ∈ U, ‖iteratedFDeriv ℝ 2 σ q‖ ≤ B) {c p : ℝ × ℝ} (hc : c ∈ U) (hp : p ∈ U) :
    |σ p - linearDensityApprox (σ c)
        (deriv (fun s ↦ σ (s, c.2)) c.1) (deriv (fun s ↦ σ (c.1, s)) c.2) c.1 c.2 p.1 p.2| ≤
      B * ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) := by
  have hd1 : Differentiable ℝ σ := hσ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ σ) := by
    have h1 : ContDiff ℝ ((1 : ℕ) + 1) σ := hσ
    rw [contDiff_succ_iff_fderiv] at h1
    exact h1.2.2.differentiable (by norm_num)
  have hnorm_d2 : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ σ) z‖ ≤ B := fun z hz ↦
    ContinuousLinearMap.opNorm_le_bound _ hB0 fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB0 (norm_nonneg u)) fun v ↦ by
        have h2 := (iteratedFDeriv ℝ 2 σ z).le_opNorm ![u, v]
        rw [iteratedFDeriv_two_apply] at h2
        calc ‖fderiv ℝ (fderiv ℝ σ) z u v‖
            ≤ ‖iteratedFDeriv ℝ 2 σ z‖ * (‖u‖ * ‖v‖) := by
              simpa [Fin.prod_univ_two, mul_assoc] using h2
          _ ≤ B * ‖u‖ * ‖v‖ := by
              have hmul : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
              nlinarith [hB z hz]
  let S : Set (ℝ × ℝ) := segment ℝ c p
  have hSU : S ⊆ U := hU.segment_subset hc hp
  have hdf_diff : ∀ z ∈ S, ‖fderiv ℝ σ z - fderiv ℝ σ c‖ ≤ B * ‖p - c‖ := by
    intro z hz
    have hstep := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ hd2 w) (fun w hw ↦ hnorm_d2 w (hSU hw)) (convex_segment c p)
      (left_mem_segment ℝ c p) hz
    have hz_le : ‖z - c‖ ≤ ‖p - c‖ := by
      rcases hz with ⟨a, b, _, hb, hab, rfl⟩
      have hzc : a • c + b • p - c = b • (p - c) := by
        calc a • c + b • p - c = a • c + b • p - (a + b) • c := by rw [hab, one_smul]
          _ = b • (p - c) := by rw [add_smul, smul_sub]; abel
      rw [hzc, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    exact hstep.trans (mul_le_mul_of_nonneg_left hz_le hB0)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hd1 z) hdf_diff (convex_segment c p) (left_mem_segment ℝ c p)
    (right_mem_segment ℝ c p)
  have hnorm_sq : ‖p - c‖ ^ 2 ≤ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by
    have hdef : ‖p - c‖ = max |p.1 - c.1| |p.2 - c.2| := rfl
    rw [hdef]
    rcases max_choice |p.1 - c.1| |p.2 - c.2| with hm | hm <;> rw [hm, sq_abs]
    · linarith [sq_nonneg (p.2 - c.2)]
    · linarith [sq_nonneg (p.1 - c.1)]
  rw [fderiv_apply_eq_partials (hd1 c) (p - c), Real.norm_eq_abs] at hmvt
  have hlin : σ p - σ c - (deriv (fun s ↦ σ (s, c.2)) c.1 * (p - c).1 +
      deriv (fun s ↦ σ (c.1, s)) c.2 * (p - c).2) =
      σ p - linearDensityApprox (σ c)
        (deriv (fun s ↦ σ (s, c.2)) c.1) (deriv (fun s ↦ σ (c.1, s)) c.2) c.1 c.2 p.1 p.2 := by
    rw [linearDensityApprox_apply]
    change σ p - σ c - (deriv (fun s ↦ σ (s, c.2)) c.1 * (p.1 - c.1) +
      deriv (fun s ↦ σ (c.1, s)) c.2 * (p.2 - c.2)) = _; ring
  rw [hlin] at hmvt
  calc |σ p - linearDensityApprox (σ c)
          (deriv (fun s ↦ σ (s, c.2)) c.1) (deriv (fun s ↦ σ (c.1, s)) c.2) c.1 c.2 p.1 p.2|
      ≤ B * ‖p - c‖ * ‖p - c‖ := hmvt
    _ = B * ‖p - c‖ ^ 2 := by ring
    _ ≤ B * ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) := mul_le_mul_of_nonneg_left hnorm_sq hB0

/-- Quadratic 2D Taylor remainder bound on $\mathbb{R}^2$: if $\sigma$ is $C^2$ with
$\|D^2\sigma(p)\| \le B$ everywhere, then its error relative to `linearDensityApprox` around any
center $c = (c_1, c_2)$ is at most $B ((p_1 - c_1)^2 + (p_2 - c_2)^2)$. -/
theorem abs_sub_linearDensityApprox_le {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) (c p : ℝ × ℝ) :
    |σ p - linearDensityApprox (σ c)
        (deriv (fun s ↦ σ (s, c.2)) c.1) (deriv (fun s ↦ σ (c.1, s)) c.2) c.1 c.2 p.1 p.2| ≤
      B * ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) :=
  abs_sub_linearDensityApprox_le_on_convex hσ convex_univ ((norm_nonneg _).trans (hB c))
    (fun q _ ↦ hB q) (mem_univ c) (mem_univ p)

private lemma pv_and_error_bound_aux (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0) (hB0 : 0 ≤ B)
    (hB : ∀ p ∈ g.domain, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) (i j : Fin g.numZones)
    (K : ℝ × ℝ → ℝ) (hK_meas : Measurable K)
    (hK_bound : ∀ p : ℝ × ℝ, |K p| ≤ ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)⁻¹)
    {approxVal : ℝ}
    (happrox : Tendsto
      (fun ε : ℝ ↦ ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2},
        K p * piecewiseLinearDensity g
          (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
          (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
          (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) p)
      (nhdsWithin 0 (Ioi 0)) (nhds approxVal)) :
    ∃ exactVal : ℝ,
      Tendsto
        (fun ε : ℝ ↦
          ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2},
            K p * σ p)
        (nhdsWithin 0 (Ioi 0)) (nhds exactVal) ∧
      |exactVal - approxVal| ≤
        B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ))) := by
  let σGrid := fun i' j' : Fin g.numZones ↦ σ (g.centerX i', g.centerY j')
  let δxGrid := fun i' j' : Fin g.numZones ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i')
  let δyGrid := fun i' j' : Fin g.numZones ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')
  let σL := piecewiseLinearDensity g σGrid δxGrid δyGrid
  have hdom_comp : IsCompact g.domain := by
    rw [CartesianGrid.domain_apply]; exact isCompact_Icc.prod isCompact_Icc
  have hdom_meas : MeasurableSet g.domain := by
    rw [CartesianGrid.domain_apply]; exact measurableSet_Icc.prod measurableSet_Icc
  have hdom_conv : Convex ℝ g.domain := by
    rw [CartesianGrid.domain_apply]; exact (convex_Icc _ _).prod (convex_Icc _ _)
  have hσ_meas : Measurable σ := hσ.continuous.measurable
  have hσL_meas : Measurable σL := by
    rw [show σL = piecewiseLinearDensity g σGrid δxGrid δyGrid from rfl, piecewiseLinearDensity_def]
    refine Finset.measurable_sum _ fun i' _ ↦ Finset.measurable_sum _ fun j' _ ↦ ?_
    have hm_ho : MeasurableSet (g.cellBoxHalfOpen i' j') := by
      rw [CartesianGrid.cellBoxHalfOpen_apply]; exact measurableSet_Ico.prod measurableSet_Ico
    have hm_lin : Measurable (fun q : ℝ × ℝ ↦
        linearDensityApprox (σGrid i' j') (δxGrid i' j') (δyGrid i' j')
          (g.centerX i') (g.centerY j') q.1 q.2) := by
      have h : (fun q : ℝ × ℝ ↦ linearDensityApprox (σGrid i' j') (δxGrid i' j') (δyGrid i' j')
          (g.centerX i') (g.centerY j') q.1 q.2) =
          fun q : ℝ × ℝ ↦ σGrid i' j' + δxGrid i' j' * (q.1 - g.centerX i') +
            δyGrid i' j' * (q.2 - g.centerY j') := by ext q; rw [linearDensityApprox_apply]
      rw [h]
      exact (measurable_const.add (measurable_const.mul (measurable_fst.sub_const _))).add
        (measurable_const.mul (measurable_snd.sub_const _))
    exact hm_lin.indicator hm_ho
  have hrem_meas : Measurable (fun p ↦ K p * (σ p - σL p)) :=
    hK_meas.mul (hσ_meas.sub hσL_meas)
  have hrem_cell : ∀ i' j' : Fin g.numZones,
      ∀ᵐ p ∂(volume.restrict (g.cellBox i' j')),
        |σ p - σL p| ≤ B * ((p.1 - g.centerX i') ^ 2 + (p.2 - g.centerY j') ^ 2) := by
    intro i' j'
    filter_upwards [piecewiseLinearDensity_ae_eq_on_cellBox g σGrid δxGrid δyGrid i' j',
      ae_restrict_mem (g.measurableSet_cellBox i' j')] with p hp hp_mem
    change |σ p - piecewiseLinearDensity g σGrid δxGrid δyGrid p| ≤ _
    rw [hp]
    exact abs_sub_linearDensityApprox_le_on_convex hσ hdom_conv hB0 hB
      (g.cellBox_subset_domain i' j' (g.center_mem_cellBox i' j'))
      (g.cellBox_subset_domain i' j' hp_mem)
  have hself_ae : ∀ᵐ p ∂(volume.restrict (g.cellBox i j)), |K p * (σ p - σL p)| ≤ B := by
    filter_upwards [hrem_cell i j] with p hp_rem
    rw [abs_mul]
    by_cases hr0 : (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2 = 0
    · rw [hr0, mul_zero] at hp_rem
      rw [le_antisymm hp_rem (abs_nonneg _), mul_zero]; exact hB0
    · have hrpos : 0 < (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hr0)
      calc |K p| * |σ p - σL p|
          ≤ ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)⁻¹ *
              (B * ((p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2)) :=
            mul_le_mul (hK_bound p) hp_rem (abs_nonneg _) (by positivity)
        _ = B := by have hne := hrpos.ne'; field_simp
  have hcb_fin : ∀ i' j' : Fin g.numZones, volume (g.cellBox i' j') < ⊤ := fun i' j' ↦ by
    rw [CartesianGrid.cellBox_apply]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hself_int : IntegrableOn (fun p ↦ K p * (σ p - σL p)) (g.cellBox i j) volume := by
    refine (integrableOn_const (C := B) (hcb_fin i j).ne).mono' hrem_meas.aestronglyMeasurable ?_
    filter_upwards [hself_ae] with p hp; rwa [Real.norm_eq_abs]
  have hself_le : ∫ p in g.cellBox i j, |K p * (σ p - σL p)| ≤ B * g.dx ^ 2 := by
    have hvol : volume.real (g.cellBox i j) = g.dx ^ 2 := by
      rw [CartesianGrid.cellBox_apply, Measure.volume_eq_prod, measureReal_def,
        Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul]
      have hx : g.edgeX (i.val + 1) - g.edgeX i.val = g.dx := by rw [g.edgeX_succ]; ring
      have hy : g.edgeY (j.val + 1) - g.edgeY j.val = g.dx := by
        rw [g.edgeY_apply, g.edgeY_apply, g.edgeX_succ]; ring
      rw [hx, hy, ENNReal.toReal_ofReal g.dx_pos.le]; ring
    calc ∫ p in g.cellBox i j, |K p * (σ p - σL p)|
        ≤ ∫ _ in g.cellBox i j, B :=
          integral_mono_ae hself_int.abs (integrableOn_const (hcb_fin i j).ne) hself_ae
      _ = B * g.dx ^ 2 := by rw [setIntegral_const, smul_eq_mul, hvol, mul_comm]
  have hoff_ae_cell : ∀ i' j' : Fin g.numZones,
      ∀ᵐ p ∂(volume.restrict (g.cellBox i' j')),
        |K p * (σ p - σL p)| ≤ (B * g.dx ^ 2 / 2) * |K p| := by
    intro i' j'
    filter_upwards [hrem_cell i' j', ae_restrict_mem (g.measurableSet_cellBox i' j')]
      with p hp_rem hp_mem
    rw [abs_mul, mul_comm |K p|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hsq := g.sq_dist_le_of_mem_cellBox hp_mem; nlinarith
  have hK_cell_int : ∀ {i' j' : Fin g.numZones}, (i', j') ≠ (i, j) →
      IntegrableOn (fun p ↦ |K p|) (g.cellBox i' j') volume := by
    intro i' j' hne
    refine (integrableOn_const (C := ((g.dx / 2) ^ 2)⁻¹) (hcb_fin i' j').ne).mono'
      (continuous_abs.measurable.comp hK_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (g.measurableSet_cellBox i' j')] with p hp
    rw [Real.norm_eq_abs, abs_abs]
    exact (hK_bound p).trans
      (inv_anti₀ (sq_pos_of_pos (half_pos g.dx_pos)) (g.dist_ge_half_dx_of_mem_cellBox_ne hne hp))
  have hcell_off_int : ∀ {i' j' : Fin g.numZones}, (i', j') ≠ (i, j) →
      IntegrableOn (fun p ↦ K p * (σ p - σL p)) (g.cellBox i' j') volume := by
    intro i' j' hne
    refine ((hK_cell_int hne).const_mul (B * g.dx ^ 2 / 2)).mono' hrem_meas.aestronglyMeasurable ?_
    filter_upwards [hoff_ae_cell i' j'] with p hp; rwa [Real.norm_eq_abs]
  have hoff_int : IntegrableOn (fun p ↦ K p * (σ p - σL p))
      (g.domain \ g.cellBox i j) volume := by
    let S : Finset (Fin g.numZones × Fin g.numZones) := Finset.univ.erase (i, j)
    have hbiUnion : ∀ T : Finset (Fin g.numZones × Fin g.numZones),
        (∀ q ∈ T, q ≠ (i, j)) →
        IntegrableOn (fun p ↦ K p * (σ p - σL p)) (⋃ q ∈ T, g.cellBox q.1 q.2) volume := by
      intro T; classical
      induction T using Finset.induction with
      | empty => intro _; simp
      | insert a s _ ih =>
        intro hT; rw [Finset.set_biUnion_insert]
        exact (hcell_off_int (hT a (Finset.mem_insert_self a s))).union
          (ih fun b hb ↦ hT b (Finset.mem_insert_of_mem hb))
    refine (hbiUnion S fun q hq ↦ (Finset.mem_erase.mp hq).1).mono_set fun p ⟨hpD, hnot⟩ ↦ ?_
    rw [← g.iUnion_cellBox_eq_domain] at hpD
    obtain ⟨i', hi'⟩ := mem_iUnion.mp hpD; obtain ⟨j', hj'⟩ := mem_iUnion.mp hi'
    have hne : (i', j') ≠ (i, j) := fun heq ↦ by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hnot hj'
    exact mem_iUnion₂.mpr ⟨(i', j'), Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hj'⟩
  have hoff_le : ∫ p in g.domain \ g.cellBox i j, |K p * (σ p - σL p)| ≤
      (B * g.dx ^ 2 / 2) * (4 * Real.pi * Real.log (2 * (g.numZones : ℝ))) := by
    have hK_abs_off : IntegrableOn (fun p ↦ |K p|) (g.domain \ g.cellBox i j) volume :=
      (integrableOn_inv_sq_domain_diff_cellBox g i j).mono'
        (continuous_abs.measurable.comp hK_meas).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hK_bound p)
    have hmaj_int := hK_abs_off.const_mul (B * g.dx ^ 2 / 2)
    rw [g.integral_domain_diff_self_eq_sum i j hoff_int.abs]
    have hsum_le : (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
          if (i', j') = (i, j) then 0 else ∫ p in g.cellBox i' j', |K p * (σ p - σL p)|) ≤
        ∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
          if (i', j') = (i, j) then 0 else
            ∫ p in g.cellBox i' j', (B * g.dx ^ 2 / 2) * |K p| := by
      refine Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
      split_ifs with h
      · exact le_rfl
      · exact integral_mono_ae (hcell_off_int h).abs ((hK_cell_int h).const_mul _)
          (hoff_ae_cell i' j')
    refine hsum_le.trans ?_
    rw [← g.integral_domain_diff_self_eq_sum i j hmaj_int, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_abs_kernel_domain_diff_le g i j K hK_meas hK_bound) (by positivity)
  have hfull_int : IntegrableOn (fun p ↦ K p * (σ p - σL p)) g.domain volume := by
    have hunion : g.domain = (g.domain \ g.cellBox i j) ∪ g.cellBox i j :=
      (sdiff_union_of_subset (g.cellBox_subset_domain i j)).symm
    rw [hunion]; exact hoff_int.union hself_int
  have hrem_lim : Tendsto
      (fun ε : ℝ ↦ ∫ p in {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2},
        K p * (σ p - σL p))
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ p in g.domain, K p * (σ p - σL p))) := by
    refine (tendsto_setIntegral_excised_of_integrableOn hdom_meas (g.centerX i) (g.centerY j)
      hfull_int).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    exact (setIntegral_excised_eq_inter_domain g (fun p hp ↦ by
      have h0L : σL p = 0 := piecewiseLinearDensity_eq_zero_of_notMem_domain g _ _ _ hp
      rw [hsupp p hp, h0L, sub_self, mul_zero])
      (hfull_int.mono_set inter_subset_right)).symm
  obtain ⟨Cσ, hCσ⟩ := hdom_comp.exists_bound_of_continuousOn hσ.continuous.continuousOn
  refine ⟨approxVal + ∫ p in g.domain, K p * (σ p - σL p), ?_, ?_⟩
  · refine (happrox.add hrem_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε0 : 0 < ε)
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | ε ^ 2 ≤ (p.1 - g.centerX i) ^ 2 + (p.2 - g.centerY j) ^ 2}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const
      (((measurable_fst.sub_const _).pow_const 2).add ((measurable_snd.sub_const _).pow_const 2))
    have hKσ_ED : IntegrableOn (fun p ↦ K p * σ p) (E ∩ g.domain) volume := by
      have hfin : volume (E ∩ g.domain) < ⊤ :=
        lt_of_le_of_lt (measure_mono inter_subset_right) hdom_comp.measure_lt_top
      refine (integrableOn_const (C := (ε ^ 2)⁻¹ * max Cσ 0) hfin.ne).mono'
        (hK_meas.mul hσ_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hE_meas.inter hdom_meas)] with p ⟨hpE, hpD⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hK_bound p).trans (inv_anti₀ (sq_pos_of_pos hε0) hpE))
        ((Real.norm_eq_abs (σ p) ▸ hCσ p hpD).trans (le_max_left _ _))
        (abs_nonneg _) (by positivity)
    have hrem_ED : IntegrableOn (fun p ↦ K p * (σ p - σL p)) (E ∩ g.domain) volume :=
      hfull_int.mono_set inter_subset_right
    have hKσL_ED : IntegrableOn (fun p ↦ K p * σL p) (E ∩ g.domain) volume :=
      (hKσ_ED.sub hrem_ED).congr_fun (fun p _ ↦ by dsimp only [Pi.sub_apply]; ring)
        (hE_meas.inter hdom_meas)
    rw [setIntegral_excised_eq_inter_domain g (fun p hp ↦ by
        have h0L : σL p = 0 := piecewiseLinearDensity_eq_zero_of_notMem_domain g _ _ _ hp
        rw [h0L, mul_zero]) hKσL_ED,
      setIntegral_excised_eq_inter_domain g (fun p hp ↦ by
        have h0L : σL p = 0 := piecewiseLinearDensity_eq_zero_of_notMem_domain g _ _ _ hp
        rw [hsupp p hp, h0L, sub_self, mul_zero]) hrem_ED,
      setIntegral_excised_eq_inter_domain g (fun p hp ↦ by rw [hsupp p hp, mul_zero]) hKσ_ED,
      ← integral_add hKσL_ED hrem_ED]
    exact setIntegral_congr_fun (hE_meas.inter hdom_meas) fun p _ ↦ by ring
  · rw [add_sub_cancel_left]
    have hnorm_le : |∫ p in g.domain, K p * (σ p - σL p)| ≤
        ∫ p in g.domain, |K p * (σ p - σL p)| := by
      have h := norm_integral_le_integral_norm (μ := volume.restrict g.domain)
        (fun p ↦ K p * (σ p - σL p))
      simpa only [Real.norm_eq_abs] using h
    have hfull_eq : ∫ p in g.domain, |K p * (σ p - σL p)| =
        (∫ p in g.domain \ g.cellBox i j, |K p * (σ p - σL p)|) +
          ∫ p in g.cellBox i j, |K p * (σ p - σL p)| := by
      have hunion : g.domain = (g.domain \ g.cellBox i j) ∪ g.cellBox i j :=
        (sdiff_union_of_subset (g.cellBox_subset_domain i j)).symm
      conv_lhs => rw [hunion]
      exact setIntegral_union disjoint_sdiff_left (g.measurableSet_cellBox i j)
        hoff_int.abs hself_int.abs
    linarith

private lemma exists_bound_iteratedFDeriv_two_domain (g : CartesianGrid) {σ : ℝ × ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ g.domain, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B := by
  have hcomp : IsCompact g.domain := by
    rw [CartesianGrid.domain_apply]; exact isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ 2 σ p‖) :=
    continuous_norm.comp (hσ.continuous_iteratedFDeriv le_rfl)
  obtain ⟨i⟩ : Nonempty (Fin g.numZones) := ⟨⟨0, g.numZones_pos⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hcomp.exists_isMaxOn
    ⟨(g.centerX i, g.centerY i), g.cellBox_subset_domain i i (g.center_mem_cellBox i i)⟩
    hcont.continuousOn
  exact ⟨‖iteratedFDeriv ℝ 2 σ p₀‖, norm_nonneg _, fun p hp ↦ hp₀ hp⟩

/-- Existence of the Cauchy principal-value $x$-force for any $C^2$ surface density vanishing
outside `g.domain`. -/
theorem hasThinDiskForceXPV_of_contDiff (g : CartesianGrid) {σ : ℝ × ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0) (i j : Fin g.numZones) :
    HasThinDiskForceXPV σ (g.centerX i) (g.centerY j)
      (thinDiskForceXPV σ (g.centerX i) (g.centerY j)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedFDeriv_two_domain g hσ
  have happrox := hasThinDiskForceXPV_piecewiseLinearDensity g
    (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
    (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
    (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) i j
  rw [hasThinDiskForceXPV_iff, thinDiskForceXExcised_def] at happrox
  obtain ⟨val, hval, _⟩ := pv_and_error_bound_aux g hσ hsupp hB0 hB i j _
    (measurable_forceXKernel_at _ _) (fun p ↦ abs_forceXKernel_le_inv_sq _ _ p.1 p.2) happrox
  have hpv : HasThinDiskForceXPV σ (g.centerX i) (g.centerY j) val := by
    rwa [hasThinDiskForceXPV_iff, thinDiskForceXExcised_def]
  rwa [hpv.eq_thinDiskForceXPV]

/-- Existence of the Cauchy principal-value $y$-force for any $C^2$ surface density vanishing
outside `g.domain`. -/
theorem hasThinDiskForceYPV_of_contDiff (g : CartesianGrid) {σ : ℝ × ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0) (i j : Fin g.numZones) :
    HasThinDiskForceYPV σ (g.centerX i) (g.centerY j)
      (thinDiskForceYPV σ (g.centerX i) (g.centerY j)) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedFDeriv_two_domain g hσ
  have happrox := hasThinDiskForceYPV_piecewiseLinearDensity g
    (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
    (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
    (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) i j
  rw [hasThinDiskForceYPV_iff, thinDiskForceYExcised_def] at happrox
  obtain ⟨val, hval, _⟩ := pv_and_error_bound_aux g hσ hsupp hB0 hB i j _
    (measurable_forceYKernel_at _ _) (fun p ↦ abs_forceYKernel_le_inv_sq _ _ p.1 p.2) happrox
  have hpv : HasThinDiskForceYPV σ (g.centerX i) (g.centerY j) val := by
    rwa [hasThinDiskForceYPV_iff, thinDiskForceYExcised_def]
  rwa [hpv.eq_thinDiskForceYPV]

/-- **Near-Second-Order Pointwise Error Bound ($x$-component)**: for any $C^2$ surface density
$\sigma$ vanishing outside `g.domain` with $\|D^2\sigma\| \le B$ everywhere, the error between
the exact Cauchy principal-value $x$-force and `cartesianMethodForceX` at cell $(i, j)$ satisfies
$|F^x(x_i, y_j) - F^x_{\mathrm{num}}(i, j)| \le B (\Delta x)^2 (1 + 2\pi \ln(2N))$. -/
theorem cartesianMethodForceX_error_le (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) (i j : Fin g.numZones) :
    |thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j| ≤
      B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ))) := by
  have happrox := hasThinDiskForceXPV_piecewiseLinearDensity g
    (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
    (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
    (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) i j
  rw [hasThinDiskForceXPV_iff, thinDiskForceXExcised_def, ← cartesianMethodForceX_apply] at happrox
  obtain ⟨val, hval, herr⟩ := pv_and_error_bound_aux g hσ hsupp ((norm_nonneg _).trans (hB (0, 0)))
    (fun p _ ↦ hB p) i j _ (measurable_forceXKernel_at _ _)
    (fun p ↦ abs_forceXKernel_le_inv_sq _ _ p.1 p.2) happrox
  have hpv : HasThinDiskForceXPV σ (g.centerX i) (g.centerY j) val := by
    rwa [hasThinDiskForceXPV_iff, thinDiskForceXExcised_def]
  rwa [hpv.eq_thinDiskForceXPV]

/-- **Near-Second-Order Pointwise Error Bound ($y$-component)**: for any $C^2$ surface density
$\sigma$ vanishing outside `g.domain` with $\|D^2\sigma\| \le B$ everywhere, the error between
the exact Cauchy principal-value $y$-force and `cartesianMethodForceY` at cell $(i, j)$ satisfies
$|F^y(x_i, y_j) - F^y_{\mathrm{num}}(i, j)| \le B (\Delta x)^2 (1 + 2\pi \ln(2N))$. -/
theorem cartesianMethodForceY_error_le (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) (i j : Fin g.numZones) :
    |thinDiskForceYPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceY g σ i j| ≤
      B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ))) := by
  have happrox := hasThinDiskForceYPV_piecewiseLinearDensity g
    (fun i' j' ↦ σ (g.centerX i', g.centerY j'))
    (fun i' j' ↦ deriv (fun s ↦ σ (s, g.centerY j')) (g.centerX i'))
    (fun i' j' ↦ deriv (fun s ↦ σ (g.centerX i', s)) (g.centerY j')) i j
  rw [hasThinDiskForceYPV_iff, thinDiskForceYExcised_def, ← cartesianMethodForceY_apply] at happrox
  obtain ⟨val, hval, herr⟩ := pv_and_error_bound_aux g hσ hsupp ((norm_nonneg _).trans (hB (0, 0)))
    (fun p _ ↦ hB p) i j _ (measurable_forceYKernel_at _ _)
    (fun p ↦ abs_forceYKernel_le_inv_sq _ _ p.1 p.2) happrox
  have hpv : HasThinDiskForceYPV σ (g.centerX i) (g.centerY j) val := by
    rwa [hasThinDiskForceYPV_iff, thinDiskForceYExcised_def]
  rwa [hpv.eq_thinDiskForceYPV]

/-- Discrete $L^1$ norm $(\Delta x)^2 \sum_{i,j} |E_{i,j}|$ of a grid array on `g`. -/
noncomputable def gridL1Norm (g : CartesianGrid)
    (E : Fin g.numZones → Fin g.numZones → ℝ) : ℝ :=
  g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, |E i j|
theorem gridL1Norm_def (g : CartesianGrid) : gridL1Norm g =
    fun E ↦ g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, |E i j| := by rfl
@[simp, grind =] theorem gridL1Norm_apply (g : CartesianGrid)
    (E : Fin g.numZones → Fin g.numZones → ℝ) :
    gridL1Norm g E = g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, |E i j| := by rfl

/-- Discrete $L^2$ norm $\bigl((\Delta x)^2 \sum_{i,j} E_{i,j}^2\bigr)^{1/2}$ on `g`. -/
noncomputable def gridL2Norm (g : CartesianGrid)
    (E : Fin g.numZones → Fin g.numZones → ℝ) : ℝ :=
  Real.sqrt (g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, (E i j) ^ 2)
theorem gridL2Norm_def (g : CartesianGrid) : gridL2Norm g =
    fun E ↦ Real.sqrt (g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, (E i j) ^ 2) := by
  rfl
@[simp, grind =] theorem gridL2Norm_apply (g : CartesianGrid)
    (E : Fin g.numZones → Fin g.numZones → ℝ) :
    gridL2Norm g E =
      Real.sqrt (g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, (E i j) ^ 2) := by rfl

/-- Discrete $L^\infty$ (maximum) norm $\max_{i,j} |E_{i,j}|$ of a grid array on `g`. -/
noncomputable def gridLinfNorm (g : CartesianGrid)
    (E : Fin g.numZones → Fin g.numZones → ℝ) : ℝ :=
  Finset.univ.sup'
    ⟨(⟨0, g.numZones_pos⟩, ⟨0, g.numZones_pos⟩), Finset.mem_univ _⟩
    (fun q : Fin g.numZones × Fin g.numZones ↦ |E q.1 q.2|)
theorem gridLinfNorm_def (g : CartesianGrid) : gridLinfNorm g = fun E ↦
    Finset.univ.sup'
      ⟨(⟨0, g.numZones_pos⟩, ⟨0, g.numZones_pos⟩), Finset.mem_univ _⟩
      (fun q : Fin g.numZones × Fin g.numZones ↦ |E q.1 q.2|) := by rfl
@[simp, grind =] theorem gridLinfNorm_apply (g : CartesianGrid)
    (E : Fin g.numZones → Fin g.numZones → ℝ) :
    gridLinfNorm g E =
      Finset.univ.sup'
        ⟨(⟨0, g.numZones_pos⟩, ⟨0, g.numZones_pos⟩), Finset.mem_univ _⟩
        (fun q : Fin g.numZones × Fin g.numZones ↦ |E q.1 q.2|) := by rfl

private lemma gridNorms_le_of_pointwise (g : CartesianGrid)
    {E : Fin g.numZones → Fin g.numZones → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ i j : Fin g.numZones, |E i j| ≤ C) :
    gridLinfNorm g E ≤ C ∧
      gridL1Norm g E ≤ 4 * g.halfWidth ^ 2 * C ∧
      gridL2Norm g E ≤ 2 * g.halfWidth * C := by
  have hdx_area : g.dx ^ 2 * (g.numZones : ℝ) ^ 2 = 4 * g.halfWidth ^ 2 := by
    rw [CartesianGrid.dx_apply]
    have hN : (g.numZones : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.numZones_pos.ne'
    field_simp; ring
  refine ⟨by rw [gridLinfNorm_apply]; exact Finset.sup'_le _ _ fun q _ ↦ hpt q.1 q.2, ?_, ?_⟩
  · rw [gridL1Norm_apply]
    have hsum : (∑ i : Fin g.numZones, ∑ j : Fin g.numZones, |E i j|) ≤
        (g.numZones : ℝ) ^ 2 * C := by
      calc (∑ i : Fin g.numZones, ∑ j : Fin g.numZones, |E i j|)
          ≤ ∑ _i : Fin g.numZones, ∑ _j : Fin g.numZones, C :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
        _ = (g.numZones : ℝ) ^ 2 * C := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, |E i j|
        ≤ g.dx ^ 2 * ((g.numZones : ℝ) ^ 2 * C) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = 4 * g.halfWidth ^ 2 * C := by rw [← mul_assoc, hdx_area]
  · rw [gridL2Norm_apply]
    have hsum2 : (∑ i : Fin g.numZones, ∑ j : Fin g.numZones, (E i j) ^ 2) ≤
        (g.numZones : ℝ) ^ 2 * C ^ 2 := by
      calc (∑ i : Fin g.numZones, ∑ j : Fin g.numZones, (E i j) ^ 2)
          ≤ ∑ _i : Fin g.numZones, ∑ _j : Fin g.numZones, C ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs (E i j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt i j) 2
        _ = (g.numZones : ℝ) ^ 2 * C ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hprod_le : g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, (E i j) ^ 2 ≤
        (2 * g.halfWidth * C) ^ 2 := by
      calc g.dx ^ 2 * ∑ i : Fin g.numZones, ∑ j : Fin g.numZones, (E i j) ^ 2
          ≤ g.dx ^ 2 * ((g.numZones : ℝ) ^ 2 * C ^ 2) :=
            mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
        _ = (2 * g.halfWidth * C) ^ 2 := by
            calc g.dx ^ 2 * ((g.numZones : ℝ) ^ 2 * C ^ 2)
                = (g.dx ^ 2 * (g.numZones : ℝ) ^ 2) * C ^ 2 := by ring
              _ = 4 * g.halfWidth ^ 2 * C ^ 2 := by rw [hdx_area]
              _ = (2 * g.halfWidth * C) ^ 2 := by ring
    have hM0 : 0 ≤ 2 * g.halfWidth * C := by have := g.halfWidth_pos; positivity
    exact (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq hM0)

private lemma error_bound_nonneg (g : CartesianGrid) {B : ℝ} (hB0 : 0 ≤ B) :
    0 ≤ B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ))) := by
  have hlog : 0 ≤ Real.log (2 * (g.numZones : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ g.numZones := Nat.one_le_cast.mpr g.numZones_pos; linarith)
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  positivity

/-- Discrete $L^\infty$ error bound for `cartesianMethodForceX`. -/
theorem cartesianMethodForceX_gridLinf_le (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    gridLinfNorm g (fun i j ↦
      thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j) ≤
      B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ))) :=
  (gridNorms_le_of_pointwise g (error_bound_nonneg g ((norm_nonneg _).trans (hB (0, 0))))
    (cartesianMethodForceX_error_le g hσ hsupp hB)).1

/-- Discrete $L^1$ error bound for `cartesianMethodForceX`. -/
theorem cartesianMethodForceX_gridL1_le (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    gridL1Norm g (fun i j ↦
      thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j) ≤
      4 * g.halfWidth ^ 2 *
        (B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ)))) :=
  (gridNorms_le_of_pointwise g (error_bound_nonneg g ((norm_nonneg _).trans (hB (0, 0))))
    (cartesianMethodForceX_error_le g hσ hsupp hB)).2.1

/-- Discrete $L^2$ error bound for `cartesianMethodForceX`. -/
theorem cartesianMethodForceX_gridL2_le (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    gridL2Norm g (fun i j ↦
      thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j) ≤
      2 * g.halfWidth *
        (B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ)))) :=
  (gridNorms_le_of_pointwise g (error_bound_nonneg g ((norm_nonneg _).trans (hB (0, 0))))
    (cartesianMethodForceX_error_le g hσ hsupp hB)).2.2

/-- Discrete $L^\infty$ error bound for `cartesianMethodForceY`. -/
theorem cartesianMethodForceY_gridLinf_le (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    gridLinfNorm g (fun i j ↦
      thinDiskForceYPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceY g σ i j) ≤
      B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ))) :=
  (gridNorms_le_of_pointwise g (error_bound_nonneg g ((norm_nonneg _).trans (hB (0, 0))))
    (cartesianMethodForceY_error_le g hσ hsupp hB)).1

/-- Discrete $L^1$ error bound for `cartesianMethodForceY`. -/
theorem cartesianMethodForceY_gridL1_le (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    gridL1Norm g (fun i j ↦
      thinDiskForceYPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceY g σ i j) ≤
      4 * g.halfWidth ^ 2 *
        (B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ)))) :=
  (gridNorms_le_of_pointwise g (error_bound_nonneg g ((norm_nonneg _).trans (hB (0, 0))))
    (cartesianMethodForceY_error_le g hσ hsupp hB)).2.1

/-- Discrete $L^2$ error bound for `cartesianMethodForceY`. -/
theorem cartesianMethodForceY_gridL2_le (g : CartesianGrid) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ g.domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    gridL2Norm g (fun i j ↦
      thinDiskForceYPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceY g σ i j) ≤
      2 * g.halfWidth *
        (B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ)))) :=
  (gridNorms_le_of_pointwise g (error_bound_nonneg g ((norm_nonneg _).trans (hB (0, 0))))
    (cartesianMethodForceY_error_le g hσ hsupp hB)).2.2

private lemma example1_error_rhs_eq (k : ℕ) (B : ℝ) :
    let g := CartesianGrid.example1 k
    B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ))) =
      4 * B * (1 + 2 * Real.pi * (Real.log (2 * g.halfWidth) + (k : ℝ) * Real.log 2)) /
        (4 : ℝ) ^ k := by
  intro g
  have hdx : g.dx = 2 / (2 : ℝ) ^ k := CartesianGrid.example1_dx k
  have hdx2 : g.dx ^ 2 = 4 / (4 : ℝ) ^ k := by
    rw [hdx, div_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have hN_eq : (g.numZones : ℝ) = g.halfWidth * (2 : ℝ) ^ k := by
    have h1 : 2 * g.halfWidth / (g.numZones : ℝ) = 2 / (2 : ℝ) ^ k := by
      rw [← CartesianGrid.dx_apply]; exact hdx
    have hN0 : (g.numZones : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr g.numZones_pos.ne'
    have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp at h1; linarith
  have hlog : Real.log (2 * (g.numZones : ℝ)) =
      Real.log (2 * g.halfWidth) + (k : ℝ) * Real.log 2 := by
    have hM : 0 < 2 * g.halfWidth := by linarith [g.halfWidth_pos]
    rw [show 2 * (g.numZones : ℝ) = (2 * g.halfWidth) * (2 : ℝ) ^ k by linarith,
      Real.log_mul hM.ne' (by positivity), Real.log_pow]
  rw [hdx2, hlog]; ring

/-- Discrete $L^\infty$ error bound on `CartesianGrid.example1 k` ($x$-component). -/
theorem cartesianMethodForceX_example1_gridLinf_le (k : ℕ) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ (CartesianGrid.example1 k).domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    let g := CartesianGrid.example1 k
    gridLinfNorm g (fun i j ↦
      thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j) ≤
      4 * B * (1 + 2 * Real.pi * (Real.log (2 * g.halfWidth) + (k : ℝ) * Real.log 2)) /
        (4 : ℝ) ^ k := by
  intro g
  exact (cartesianMethodForceX_gridLinf_le g hσ hsupp hB).trans_eq (example1_error_rhs_eq k B)

/-- Discrete $L^\infty$ error bound on `CartesianGrid.example1 k` ($y$-component). -/
theorem cartesianMethodForceY_example1_gridLinf_le (k : ℕ) {σ : ℝ × ℝ → ℝ} {B : ℝ}
    (hσ : ContDiff ℝ 2 σ) (hsupp : ∀ p ∉ (CartesianGrid.example1 k).domain, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    let g := CartesianGrid.example1 k
    gridLinfNorm g (fun i j ↦
      thinDiskForceYPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceY g σ i j) ≤
      4 * B * (1 + 2 * Real.pi * (Real.log (2 * g.halfWidth) + (k : ℝ) * Real.log 2)) /
        (4 : ℝ) ^ k := by
  intro g
  exact (cartesianMethodForceY_gridLinf_le g hσ hsupp hB).trans_eq (example1_error_rhs_eq k B)

/-- Dyadic uniform $2^k \times 2^k$ Cartesian grid on $[-M, M] \times [-M, M]$ ($M > 0$). -/
def dyadicCartesianGrid (M : ℝ) (hM : 0 < M) (k : ℕ) : CartesianGrid :=
  ⟨M, 2 ^ k, hM, Nat.two_pow_pos k⟩
theorem dyadicCartesianGrid_def (M : ℝ) (hM : 0 < M) :
    dyadicCartesianGrid M hM = fun k ↦ ⟨M, 2 ^ k, hM, Nat.two_pow_pos k⟩ := by rfl
@[simp, grind =] theorem dyadicCartesianGrid_apply (M : ℝ) (hM : 0 < M) (k : ℕ) :
    dyadicCartesianGrid M hM k = ⟨M, 2 ^ k, hM, Nat.two_pow_pos k⟩ := by rfl

private lemma dyadic_error_rhs_eq (M : ℝ) (hM : 0 < M) (k : ℕ) (B : ℝ) :
    let g := dyadicCartesianGrid M hM k
    B * g.dx ^ 2 * (1 + 2 * Real.pi * Real.log (2 * (g.numZones : ℝ))) =
      4 * M ^ 2 * B * (1 + 2 * Real.pi * Real.log 2 * ((k : ℝ) + 1)) / (4 : ℝ) ^ k := by
  intro g
  have hgM : g.halfWidth = M := rfl
  have hgN : g.numZones = 2 ^ k := rfl
  have hdx2 : g.dx ^ 2 = 4 * M ^ 2 / (4 : ℝ) ^ k := by
    rw [CartesianGrid.dx_apply, hgM, hgN, Nat.cast_pow, Nat.cast_ofNat, div_pow, mul_pow,
      ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hlog : Real.log (2 * (g.numZones : ℝ)) = ((k : ℝ) + 1) * Real.log 2 := by
    rw [hgN, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) by ring,
      Real.log_pow, Nat.cast_add, Nat.cast_one]
  rw [hdx2, hlog]; ring

/-- Explicit $O((k+1)/4^k)$ discrete $L^\infty$ error bound on `dyadicCartesianGrid M hM k`. -/
theorem cartesianMethodForceX_dyadic_gridLinf_le {M : ℝ} (hM : 0 < M) (k : ℕ)
    {σ : ℝ × ℝ → ℝ} {B : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hsupp : ∀ p ∉ Icc (-M) M ×ˢ Icc (-M) M, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    let g := dyadicCartesianGrid M hM k
    gridLinfNorm g (fun i j ↦
      thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j) ≤
      4 * M ^ 2 * B * (1 + 2 * Real.pi * Real.log 2 * ((k : ℝ) + 1)) / (4 : ℝ) ^ k := by
  intro g
  have hdom : g.domain = Icc (-M) M ×ˢ Icc (-M) M := by
    rw [CartesianGrid.domain_apply]; rfl
  exact (cartesianMethodForceX_gridLinf_le g hσ (hdom ▸ hsupp) hB).trans_eq
    (dyadic_error_rhs_eq M hM k B)

private lemma tendsto_const_mul_dyadic_zero (C : ℝ) :
    Tendsto (fun k : ℕ ↦ C * (1 + 2 * Real.pi * Real.log 2 * ((k : ℝ) + 1)) / (4 : ℝ) ^ k)
      atTop (nhds 0) := by
  have h0 := (tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 4)).const_mul
    (C * (1 + 2 * Real.pi * Real.log 2))
  have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 4)).const_mul
    (C * (2 * Real.pi * Real.log 2))
  have hsum := h0.add h1
  rw [mul_zero, mul_zero, add_zero] at hsum
  exact hsum.congr fun k ↦ by simp only [pow_zero, pow_one]; ring

private lemma gridLinfNorm_nonneg (g : CartesianGrid) (E : Fin g.numZones → Fin g.numZones → ℝ) :
    0 ≤ gridLinfNorm g E := by
  rw [gridLinfNorm_apply]
  exact (abs_nonneg (E ⟨0, g.numZones_pos⟩ ⟨0, g.numZones_pos⟩)).trans <|
    Finset.le_sup' (fun q : Fin g.numZones × Fin g.numZones ↦ |E q.1 q.2|)
      (Finset.mem_univ (⟨0, g.numZones_pos⟩, ⟨0, g.numZones_pos⟩))

private lemma gridL1Norm_nonneg (g : CartesianGrid) (E : Fin g.numZones → Fin g.numZones → ℝ) :
    0 ≤ gridL1Norm g E := by
  rw [gridL1Norm_apply]
  exact mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Dyadic discrete $L^\infty$ convergence to $0$ of `cartesianMethodForceX` on $[-M, M]^2$. -/
theorem tendsto_cartesianMethodForceX_dyadic_gridLinf {M : ℝ} (hM : 0 < M)
    {σ : ℝ × ℝ → ℝ} {B : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hsupp : ∀ p ∉ Icc (-M) M ×ˢ Icc (-M) M, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    Tendsto (fun k : ℕ ↦
      let g := dyadicCartesianGrid M hM k
      gridLinfNorm g (fun i j ↦
        thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j))
      atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ gridLinfNorm_nonneg _ _)
    (fun k ↦ cartesianMethodForceX_dyadic_gridLinf_le hM k hσ hsupp hB)
    (tendsto_const_mul_dyadic_zero (4 * M ^ 2 * B))

/-- Dyadic discrete $L^1$ convergence to $0$ of `cartesianMethodForceX` on $[-M, M]^2$. -/
theorem tendsto_cartesianMethodForceX_dyadic_gridL1 {M : ℝ} (hM : 0 < M)
    {σ : ℝ × ℝ → ℝ} {B : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hsupp : ∀ p ∉ Icc (-M) M ×ˢ Icc (-M) M, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    Tendsto (fun k : ℕ ↦
      let g := dyadicCartesianGrid M hM k
      gridL1Norm g (fun i j ↦
        thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j))
      atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ gridL1Norm_nonneg _ _)
    (fun k ↦ by
      have hdom : (dyadicCartesianGrid M hM k).domain = Icc (-M) M ×ˢ Icc (-M) M := by
        rw [CartesianGrid.domain_apply]; rfl
      have h := cartesianMethodForceX_gridL1_le (dyadicCartesianGrid M hM k) hσ
        (hdom ▸ hsupp) hB
      rw [dyadic_error_rhs_eq M hM k B] at h
      exact h.trans_eq (by
        have hh : (dyadicCartesianGrid M hM k).halfWidth = M := rfl
        rw [hh]; ring))
    (tendsto_const_mul_dyadic_zero (16 * M ^ 4 * B))

/-- Dyadic discrete $L^2$ convergence to $0$ of `cartesianMethodForceX` on $[-M, M]^2$. -/
theorem tendsto_cartesianMethodForceX_dyadic_gridL2 {M : ℝ} (hM : 0 < M)
    {σ : ℝ × ℝ → ℝ} {B : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hsupp : ∀ p ∉ Icc (-M) M ×ˢ Icc (-M) M, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    Tendsto (fun k : ℕ ↦
      let g := dyadicCartesianGrid M hM k
      gridL2Norm g (fun i j ↦
        thinDiskForceXPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceX g σ i j))
      atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ by rw [gridL2Norm_apply]; exact Real.sqrt_nonneg _)
    (fun k ↦ by
      have hdom : (dyadicCartesianGrid M hM k).domain = Icc (-M) M ×ˢ Icc (-M) M := by
        rw [CartesianGrid.domain_apply]; rfl
      have h := cartesianMethodForceX_gridL2_le (dyadicCartesianGrid M hM k) hσ
        (hdom ▸ hsupp) hB
      rw [dyadic_error_rhs_eq M hM k B] at h
      exact h.trans_eq (by
        have hh : (dyadicCartesianGrid M hM k).halfWidth = M := rfl
        rw [hh]; ring))
    (tendsto_const_mul_dyadic_zero (8 * M ^ 3 * B))

/-- Dyadic discrete $L^\infty$ convergence to $0$ of `cartesianMethodForceY` on $[-M, M]^2$. -/
theorem tendsto_cartesianMethodForceY_dyadic_gridLinf {M : ℝ} (hM : 0 < M)
    {σ : ℝ × ℝ → ℝ} {B : ℝ} (hσ : ContDiff ℝ 2 σ)
    (hsupp : ∀ p ∉ Icc (-M) M ×ˢ Icc (-M) M, σ p = 0)
    (hB : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 σ p‖ ≤ B) :
    Tendsto (fun k : ℕ ↦
      let g := dyadicCartesianGrid M hM k
      gridLinfNorm g (fun i j ↦
        thinDiskForceYPV σ (g.centerX i) (g.centerY j) - cartesianMethodForceY g σ i j))
      atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ gridLinfNorm_nonneg _ _)
    (fun k ↦ by
      have hdom : (dyadicCartesianGrid M hM k).domain = Icc (-M) M ×ˢ Icc (-M) M := by
        rw [CartesianGrid.domain_apply]; rfl
      exact (cartesianMethodForceY_gridLinf_le (dyadicCartesianGrid M hM k) hσ
        (hdom ▸ hsupp) hB).trans_eq (dyadic_error_rhs_eq M hM k B))
    (tendsto_const_mul_dyadic_zero (4 * M ^ 2 * B))

/-- Smooth compactly supported radial bump surface density on $[-1, 1]^2$:
$\sigma(x, y) = \mathrm{smoothTransition}(1 - (x^2 + y^2))$. -/
noncomputable def smoothBumpDensity (p : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (1 - (p.1 ^ 2 + p.2 ^ 2))
theorem smoothBumpDensity_def :
    smoothBumpDensity = fun p : ℝ × ℝ ↦ Real.smoothTransition (1 - (p.1 ^ 2 + p.2 ^ 2)) := by rfl
@[simp, grind =] theorem smoothBumpDensity_apply (p : ℝ × ℝ) :
    smoothBumpDensity p = Real.smoothTransition (1 - (p.1 ^ 2 + p.2 ^ 2)) := by rfl

/-- Non-vacuity witness showing that `smoothBumpDensity` jointly satisfies all hypotheses of
`cartesianMethodForceX_error_le` and `tendsto_cartesianMethodForceX_dyadic_gridLinf` on
$[-1, 1]^2$ while taking positive value $1$ at the origin. -/
theorem smoothBumpDensity_witness :
    smoothBumpDensity (0, 0) = 1 ∧
      ContDiff ℝ 2 smoothBumpDensity ∧
      (∀ p ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, smoothBumpDensity p = 0) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 2 smoothBumpDensity p‖ ≤ B := by
  have hcd : ContDiff ℝ 2 smoothBumpDensity := by
    rw [smoothBumpDensity_def]
    exact (@Real.smoothTransition.contDiff 2).comp
      (contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
  have hzero_ball : ∀ q : ℝ × ℝ, 1 ≤ q.1 ^ 2 + q.2 ^ 2 → smoothBumpDensity q = 0 := fun q hq ↦ by
    rw [smoothBumpDensity_apply]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hsupp : ∀ p ∉ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, smoothBumpDensity p = 0 := by
    intro ⟨u, v⟩ hp
    refine hzero_ball (u, v) ?_
    by_contra hlt
    apply hp
    have hu : |u| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]
      simpa using Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v] : u ^ 2 ≤ 1)
    have hv : |v| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]
      simpa using Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u] : v ^ 2 ≤ 1)
    exact ⟨abs_le.mp hu, abs_le.mp hv⟩
  refine ⟨by simp [smoothBumpDensity_apply], hcd, hsupp, ?_⟩
  let K : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ 2 smoothBumpDensity p‖) :=
    continuous_norm.comp (hcd.continuous_iteratedFDeriv le_rfl)
  obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn ⟨(0, 0), by norm_num [K]⟩ hcont.continuousOn
  refine ⟨‖iteratedFDeriv ℝ 2 smoothBumpDensity p₀‖, norm_nonneg _, fun p ↦ ?_⟩
  by_cases hpK : p ∈ K
  · exact hp₀ hpK
  · have hopen : IsOpen {q : ℝ × ℝ | 1 < q.1 ^ 2 + q.2 ^ 2} :=
      isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hp_gt : 1 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle
      apply hpK
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hx : |p.1| ≤ 2 := by
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2] : p.1 ^ 2 ≤ 4)).trans_eq hsq4
      have hy : |p.2| ≤ 2 := by
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1] : p.2 ^ 2 ≤ 4)).trans_eq hsq4
      exact ⟨abs_le.mp hx, abs_le.mp hy⟩
    have hev : smoothBumpDensity =ᶠ[nhds p] (0 : ℝ × ℝ → ℝ) := by
      filter_upwards [hopen.mem_nhds hp_gt] with q hq using hzero_ball q hq.le
    rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

end Papers.arxiv_1210_1912
