module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyan Yang, "A New Fixed Point Theorem
   for Non-expansive Mappings and Its Application", arXiv:1208.0979,
   https://arxiv.org/abs/1208.0979v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import Papers.arxiv_1208_0979.ContractionAndContinuousFredholm
public import Papers.arxiv_1208_0979.NonexpansiveFixedPoint

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Fredholm Integral Equations in $L^2([a, b])$ via Non-expansive Fixed Points

Formalization of Section 5 and Theorem 1.4 of Chunyan Yang's *A New Fixed Point Theorem for
Non-expansive Mappings and Its Application* (`arXiv:1208.0979`), applying the Hilbert-space
non-expansive fixed-point theorem (`hilbert_nonexpansive_fixed_point_mapsTo`) to the affine
Hilbert–Schmidt integral operator $u \mapsto \lambda \int_a^b K(\cdot, y) u(y)\,dy + f$ on
$L^2([a, b], \mathbb{R})$ under standard Lean axioms.

## Main declarations

- **Subinterval & product $L^2$ norms**: `iccProdMeasure`, `norm_sq_lp_two_iccSubMeasure`,
  `norm_sq_lp_two_iccProdMeasure`, `norm_sq_lp_two_iccProdMeasure_intervalIntegral`.
- **Affine $L^2$ Fredholm operator & ball invariance (Section 5)**: `fredholmAffineL2`,
  `norm_fredholmAffineL2_sub_le`, `fredholmAffineL2_nonexpansive`, `norm_fredholmAffineL2_le`,
  `mapsTo_closedBall_fredholmAffineL2_of_eq_zero`,
  `mapsTo_closedBall_fredholmAffineL2_of_ne_zero`.
- **Theorem 1.4 ($L^2[a, b]$ Fredholm existence)**: `l2_fredholm_integral_eq_exists_lp`,
  `l2_fredholm_integral_eq_exists`, `l2_fredholm_integral_eq_exists_pointwise`,
  `l2_fredholm_witness_noncontractive`.

## Axioms

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1208_0979

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-! ### Subinterval Product Measure and $L^2$ Norm Identities -/

section SubintervalProductMeasure

/-- Product Lebesgue measure on `Set.Icc a b × Set.Icc a b`. -/
@[expose] noncomputable def iccProdMeasure (a b : ℝ) : Measure (Set.Icc a b × Set.Icc a b) :=
  (iccSubMeasure a b).prod (iccSubMeasure a b)

/-- Definitional formula for `iccProdMeasure`. -/
theorem iccProdMeasure_def (a b : ℝ) :
    iccProdMeasure a b = (iccSubMeasure a b).prod (iccSubMeasure a b) :=
  rfl

/-- `iccProdMeasure a b` is a finite measure on `Set.Icc a b × Set.Icc a b`. -/
theorem isFiniteMeasure_iccProdMeasure (a b : ℝ) :
    IsFiniteMeasure (iccProdMeasure a b) := by
  rw [iccProdMeasure_def]
  infer_instance

scoped instance instIsFiniteMeasureIccProdMeasure (a b : ℝ) :
    IsFiniteMeasure (iccProdMeasure a b) :=
  isFiniteMeasure_iccProdMeasure a b

/-- `Subtype.val : Set.Icc a b → ℝ` is measure-preserving from `iccSubMeasure a b` to
`volume.restrict (Set.Icc a b)`. -/
theorem measurePreserving_subtype_val_iccSubMeasure (a b : ℝ) :
    MeasurePreserving (Subtype.val : Set.Icc a b → ℝ) (iccSubMeasure a b)
      (volume.restrict (Set.Icc a b)) where
  measurable := measurable_subtype_coe
  map_eq := by
    rw [iccSubMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_comap,
      Subtype.range_coe_subtype, Set.ofPred_mem_eq]

/-- Squared $L^2$ norm on `iccSubMeasure a b` expressed as the Bochner integral of `|u x| ^ 2`. -/
theorem norm_sq_lp_two_iccSubMeasure {a b : ℝ} (u : Lp ℝ 2 (iccSubMeasure a b)) :
    ‖u‖ ^ 2 = ∫ x : Set.Icc a b, |u x| ^ 2 ∂iccSubMeasure a b := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [sq]

/-- Squared $L^2$ norm on `iccProdMeasure a b` expressed as an iterated Bochner integral over
`Set.Icc a b`. -/
theorem norm_sq_lp_two_iccProdMeasure {a b : ℝ} (K : Lp ℝ 2 (iccProdMeasure a b)) :
    ‖K‖ ^ 2 =
      ∫ x : Set.Icc a b, ∫ y : Set.Icc a b, |K (x, y)| ^ 2
        ∂iccSubMeasure a b ∂iccSubMeasure a b := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hint : Integrable (fun p : Set.Icc a b × Set.Icc a b ↦ ⟪K p, K p⟫_ℝ)
      (iccProdMeasure a b) := by
    have hmem : MemLp (fun p : Set.Icc a b × Set.Icc a b ↦ K p) 2 (iccProdMeasure a b) :=
      Lp.memLp K
    have hmul : MemLp (fun p ↦ K p * K p) 1 (iccProdMeasure a b) :=
      hmem.mul hmem
    exact (memLp_one_iff_integrable.mp hmul).congr (.of_forall fun p ↦ by simp [sq])
  change ∫ p : Set.Icc a b × Set.Icc a b, ⟪K p, K p⟫_ℝ
      ∂((iccSubMeasure a b).prod (iccSubMeasure a b)) = _
  rw [integral_prod _ hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [sq]

/-- When `a ≤ b`, the squared $L^2$ norm of `K : Lp ℝ 2 (iccProdMeasure a b)` equals the iterated
interval integral of `|K| ^ 2` over `a..b`. -/
theorem norm_sq_lp_two_iccProdMeasure_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (K : Lp ℝ 2 (iccProdMeasure a b)) :
    ‖K‖ ^ 2 =
      ∫ x in a..b, ∫ y in a..b,
        |K (Set.projIcc a b hab x, Set.projIcc a b hab y)| ^ 2 := by
  rw [norm_sq_lp_two_iccProdMeasure,
    integral_iccSubMeasure_eq_intervalIntegral_fun hab
      (fun x ↦ ∫ y : Set.Icc a b, |K (x, y)| ^ 2 ∂iccSubMeasure a b)]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [integral_iccSubMeasure_eq_intervalIntegral_fun hab
    (fun y ↦ |K (Set.projIcc a b hab x, y)| ^ 2)]

end SubintervalProductMeasure

/-! ### Section 5: Affine Hilbert–Schmidt Fredholm Operator and Closed-Ball Invariance -/

section AffineFredholmL2

/-- Affine Fredholm integral operator `u ↦ λ • T_K u + f` on `Lp ℝ 2 (iccSubMeasure a b)`, where
`T_K = MeasureTheory.hilbertSchmidtIntegralCLM K`. -/
@[expose] noncomputable def fredholmAffineL2 {a b : ℝ} (lam : ℝ)
    (K : Lp ℝ 2 (iccProdMeasure a b)) (f u : Lp ℝ 2 (iccSubMeasure a b)) :
    Lp ℝ 2 (iccSubMeasure a b) :=
  lam • hilbertSchmidtIntegralCLM K u + f

/-- Definitional formula for `fredholmAffineL2`. -/
theorem fredholmAffineL2_def {a b : ℝ} (lam : ℝ)
    (K : Lp ℝ 2 (iccProdMeasure a b)) (f u : Lp ℝ 2 (iccSubMeasure a b)) :
    fredholmAffineL2 lam K f u =
      lam • hilbertSchmidtIntegralCLM K u + f :=
  rfl

/-- Almost-everywhere pointwise representation of `fredholmAffineL2 lam K f u`. -/
theorem fredholmAffineL2_ae_eq {a b : ℝ} (lam : ℝ)
    (K : Lp ℝ 2 (iccProdMeasure a b)) (f u : Lp ℝ 2 (iccSubMeasure a b)) :
    fredholmAffineL2 lam K f u =ᵐ[iccSubMeasure a b]
      fun x : Set.Icc a b ↦
        lam * (∫ y : Set.Icc a b, K (x, y) * u y ∂iccSubMeasure a b) + f x := by
  have hadd := Lp.coeFn_add (lam • hilbertSchmidtIntegralCLM K u) f
  have hsmul := Lp.coeFn_smul lam (hilbertSchmidtIntegralCLM K u)
  have hhs := coeFn_hilbertSchmidtIntegralCLM K u
  filter_upwards [hadd, hsmul, hhs] with x hx_add hx_smul hx_hs
  simp only [fredholmAffineL2_def, hx_add, hx_smul, hx_hs, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rfl

/-- Difference of two outputs of `fredholmAffineL2` cancels the forcing term `f`. -/
theorem fredholmAffineL2_sub {a b : ℝ} (lam : ℝ)
    (K : Lp ℝ 2 (iccProdMeasure a b)) (f u v : Lp ℝ 2 (iccSubMeasure a b)) :
    fredholmAffineL2 lam K f u - fredholmAffineL2 lam K f v =
      lam • hilbertSchmidtIntegralCLM K (u - v) := by
  rw [fredholmAffineL2_def, fredholmAffineL2_def, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]

/-- Lipschitz norm estimate `‖A u - A v‖ ≤ |λ| * ‖K‖ * ‖u - v‖` in $L^2([a, b])$. -/
theorem norm_fredholmAffineL2_sub_le {a b : ℝ} (lam : ℝ)
    (K : Lp ℝ 2 (iccProdMeasure a b)) (f u v : Lp ℝ 2 (iccSubMeasure a b)) :
    ‖fredholmAffineL2 lam K f u - fredholmAffineL2 lam K f v‖ ≤
      |lam| * ‖K‖ * ‖u - v‖ := by
  rw [fredholmAffineL2_sub, norm_smul, Real.norm_eq_abs]
  have hhs := norm_hilbertSchmidtIntegralCLM_apply_apply_le K (u - v)
  calc
    |lam| * ‖hilbertSchmidtIntegralCLM K (u - v)‖
        ≤ |lam| * (‖K‖ * ‖u - v‖) := mul_le_mul_of_nonneg_left hhs (abs_nonneg lam)
    _ = |lam| * ‖K‖ * ‖u - v‖ := by ring

/-- When `|λ| * ‖K‖ ≤ 1`, `fredholmAffineL2 lam K f` is non-expansive on
`Lp ℝ 2 (iccSubMeasure a b)`. -/
theorem fredholmAffineL2_nonexpansive {a b : ℝ} {lam : ℝ}
    {K : Lp ℝ 2 (iccProdMeasure a b)} (hcond : |lam| * ‖K‖ ≤ 1)
    (f u v : Lp ℝ 2 (iccSubMeasure a b)) :
    ‖fredholmAffineL2 lam K f u - fredholmAffineL2 lam K f v‖ ≤ ‖u - v‖ := by
  calc
    ‖fredholmAffineL2 lam K f u - fredholmAffineL2 lam K f v‖
        ≤ |lam| * ‖K‖ * ‖u - v‖ := norm_fredholmAffineL2_sub_le lam K f u v
    _ ≤ 1 * ‖u - v‖ := mul_le_mul_of_nonneg_right hcond (norm_nonneg _)
    _ = ‖u - v‖ := one_mul _

/-- Norm bound `‖A u‖ ≤ |λ| * ‖K‖ * ‖u‖ + ‖f‖` in $L^2([a, b])$. -/
theorem norm_fredholmAffineL2_le {a b : ℝ} (lam : ℝ)
    (K : Lp ℝ 2 (iccProdMeasure a b)) (f u : Lp ℝ 2 (iccSubMeasure a b)) :
    ‖fredholmAffineL2 lam K f u‖ ≤ |lam| * ‖K‖ * ‖u‖ + ‖f‖ := by
  rw [fredholmAffineL2_def]
  calc
    ‖lam • hilbertSchmidtIntegralCLM K u + f‖
        ≤ ‖lam • hilbertSchmidtIntegralCLM K u‖ + ‖f‖ := norm_add_le _ _
    _ = |lam| * ‖hilbertSchmidtIntegralCLM K u‖ + ‖f‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |lam| * (‖K‖ * ‖u‖) + ‖f‖ := by
        gcongr
        exact norm_hilbertSchmidtIntegralCLM_apply_apply_le K u
    _ = |lam| * ‖K‖ * ‖u‖ + ‖f‖ := by ring

/-- Closed-ball invariance in Case (1) (`f = 0` and `|λ| * ‖K‖ ≤ 1`): for every `r ≥ 0` (in
particular every `r > 0`), `fredholmAffineL2 lam K 0` maps `Metric.closedBall 0 r` into itself.
-/
theorem mapsTo_closedBall_fredholmAffineL2_of_eq_zero {a b : ℝ} {lam : ℝ}
    {K : Lp ℝ 2 (iccProdMeasure a b)} (hcond : |lam| * ‖K‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    Set.MapsTo (fredholmAffineL2 lam K 0)
      (Metric.closedBall (0 : Lp ℝ 2 (iccSubMeasure a b)) r)
      (Metric.closedBall (0 : Lp ℝ 2 (iccSubMeasure a b)) r) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
  calc
    ‖fredholmAffineL2 lam K 0 u‖
        ≤ |lam| * ‖K‖ * ‖u‖ + ‖(0 : Lp ℝ 2 (iccSubMeasure a b))‖ :=
          norm_fredholmAffineL2_le lam K 0 u
    _ = |lam| * ‖K‖ * ‖u‖ := by simp
    _ ≤ |lam| * ‖K‖ * r :=
          mul_le_mul_of_nonneg_left hu (mul_nonneg (abs_nonneg lam) (norm_nonneg K))
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right hcond hr
    _ = r := one_mul r

/-- Closed-ball invariance in Case (2) (`|λ| * ‖K‖ < 1`): for every
`r ≥ ‖f‖ / (1 - |λ| * ‖K‖)`, `fredholmAffineL2 lam K f` maps `Metric.closedBall 0 r` into itself.
-/
theorem mapsTo_closedBall_fredholmAffineL2_of_ne_zero {a b : ℝ} {lam : ℝ}
    {K : Lp ℝ 2 (iccProdMeasure a b)} (hcond : |lam| * ‖K‖ < 1)
    (f : Lp ℝ 2 (iccSubMeasure a b))
    {r : ℝ} (hr : ‖f‖ / (1 - |lam| * ‖K‖) ≤ r) :
    Set.MapsTo (fredholmAffineL2 lam K f)
      (Metric.closedBall (0 : Lp ℝ 2 (iccSubMeasure a b)) r)
      (Metric.closedBall (0 : Lp ℝ 2 (iccSubMeasure a b)) r) := by
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
  have h1m_pos : 0 < 1 - |lam| * ‖K‖ := sub_pos.mpr hcond
  have hnonneg : 0 ≤ |lam| * ‖K‖ := mul_nonneg (abs_nonneg lam) (norm_nonneg K)
  have hf_le : ‖f‖ ≤ r * (1 - |lam| * ‖K‖) := (div_le_iff₀ h1m_pos).mp hr
  calc
    ‖fredholmAffineL2 lam K f u‖
        ≤ |lam| * ‖K‖ * ‖u‖ + ‖f‖ := norm_fredholmAffineL2_le lam K f u
    _ ≤ |lam| * ‖K‖ * r + r * (1 - |lam| * ‖K‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hu hnonneg) hf_le
    _ = r := by ring

end AffineFredholmL2

/-! ### Theorem 1.4: Existence of $L^2([a, b])$ Solutions to the Fredholm Integral Equation -/

section Theorem1_4

/-- **Theorem 1.4** ($L^2$-space form): for `f ∈ Lp ℝ 2 (iccSubMeasure a b)` and
`K ∈ Lp ℝ 2 (iccProdMeasure a b)`, if either `f = 0` and `|λ| * ‖K‖ ≤ 1`, or `f ≠ 0` and
`|λ| * ‖K‖ < 1`, then there exists `u ∈ Lp ℝ 2 (iccSubMeasure a b)` solving
`fredholmAffineL2 lam K f u = u` (equivalently, `u(x) = λ ∫_a^b K(x, y) u(y) dy + f(x)` for a.e.
`x ∈ [a, b]`). -/
theorem l2_fredholm_integral_eq_exists_lp {a b : ℝ}
    (f : Lp ℝ 2 (iccSubMeasure a b)) (K : Lp ℝ 2 (iccProdMeasure a b)) (lam : ℝ)
    (hcond : (f = 0 ∧ |lam| * ‖K‖ ≤ 1) ∨ (f ≠ 0 ∧ |lam| * ‖K‖ < 1)) :
    ∃ u : Lp ℝ 2 (iccSubMeasure a b),
      fredholmAffineL2 lam K f u = u ∧
        (∀ᵐ x ∂iccSubMeasure a b,
          u x = lam * (∫ y : Set.Icc a b, K (x, y) * u y ∂iccSubMeasure a b) + f x) := by
  have hnonexp : ∀ u v : Lp ℝ 2 (iccSubMeasure a b),
      ‖fredholmAffineL2 lam K f u - fredholmAffineL2 lam K f v‖ ≤ ‖u - v‖ := by
    rcases hcond with ⟨_, hle⟩ | ⟨_, hlt⟩
    · exact fredholmAffineL2_nonexpansive hle f
    · exact fredholmAffineL2_nonexpansive hlt.le f
  obtain ⟨r, hr_pos, hmaps⟩ :
      ∃ r : ℝ, 0 < r ∧
        Set.MapsTo (fredholmAffineL2 lam K f)
          (Metric.closedBall (0 : Lp ℝ 2 (iccSubMeasure a b)) r)
          (Metric.closedBall (0 : Lp ℝ 2 (iccSubMeasure a b)) r) := by
    rcases hcond with ⟨rfl, hle⟩ | ⟨hf_ne, hlt⟩
    · exact ⟨1, zero_lt_one,
        mapsTo_closedBall_fredholmAffineL2_of_eq_zero hle zero_le_one⟩
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
      have h1m_pos : 0 < 1 - |lam| * ‖K‖ := sub_pos.mpr hlt
      refine ⟨‖f‖ / (1 - |lam| * ‖K‖), div_pos hf_pos h1m_pos, ?_⟩
      exact mapsTo_closedBall_fredholmAffineL2_of_ne_zero hlt f le_rfl
  obtain ⟨u, _, hu⟩ := hilbert_nonexpansive_fixed_point_mapsTo
    ⟨0, Metric.mem_closedBall_self hr_pos.le⟩
    Metric.isBounded_closedBall
    Metric.isClosed_closedBall
    (convex_closedBall (0 : Lp ℝ 2 (iccSubMeasure a b)) r)
    hmaps
    (fun u _ v _ ↦ hnonexp u v)
  refine ⟨u, hu, ?_⟩
  have hae := fredholmAffineL2_ae_eq lam K f u
  rw [hu] at hae
  exact hae

private noncomputable def extendIccByZero (a b : ℝ) (g : Set.Icc a b → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ Set.Icc a b then g ⟨x, hx⟩ else 0

private theorem memLp_extendIccByZero {a b : ℝ} {g : Set.Icc a b → ℝ}
    (hg : MemLp g 2 (iccSubMeasure a b)) :
    MemLp (extendIccByZero a b g) 2 (volume.restrict (Set.Icc a b)) := by
  classical
  let mp := measurePreserving_subtype_val_iccSubMeasure a b
  let emb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := a) (b := b))
  have hcomp : MemLp (extendIccByZero a b g ∘ (Subtype.val : Set.Icc a b → ℝ)) 2
      (iccSubMeasure a b) := by
    refine hg.ae_eq (.of_forall fun x ↦ ?_)
    simp [extendIccByZero, x.2]
  have hmap : MemLp (extendIccByZero a b g) 2
      (Measure.map (Subtype.val : Set.Icc a b → ℝ) (iccSubMeasure a b)) :=
    emb.memLp_map_measure_iff.mpr hcomp
  rwa [mp.map_eq] at hmap

/-- **Theorem 1.4** (concrete interval-integral form on `[a, b]`): let `a ≤ b`,
`f₀ ∈ L²([a, b])`, and `K₀ ∈ L²([a, b] × [a, b])`. Suppose either `f₀ = 0` a.e. on `[a, b]` and
`|λ| * √(∫_a^b ∫_a^b |K₀(x, y)|² dy dx) ≤ 1`, or `f₀` is not a.e. zero on `[a, b]` and
`|λ| * √(∫_a^b ∫_a^b |K₀(x, y)|² dy dx) < 1`. Then there exists `u ∈ L²([a, b])` such that for
a.e. `x ∈ [a, b]`,
`u(x) = λ * ∫ y in a..b, K₀(x, y) * u(y) + f₀(x)`. -/
theorem l2_fredholm_integral_eq_exists {a b : ℝ} (hab : a ≤ b)
    {f₀ : ℝ → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict (Set.Icc a b)))
    {K₀ : ℝ × ℝ → ℝ}
    (hK₀ : MemLp K₀ 2 ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))))
    (lam : ℝ)
    (hcond :
      ((∀ᵐ x ∂volume.restrict (Set.Icc a b), f₀ x = 0) ∧
        |lam| * Real.sqrt (∫ x in a..b, ∫ y in a..b, |K₀ (x, y)| ^ 2) ≤ 1) ∨
      (¬ (∀ᵐ x ∂volume.restrict (Set.Icc a b), f₀ x = 0) ∧
        |lam| * Real.sqrt (∫ x in a..b, ∫ y in a..b, |K₀ (x, y)| ^ 2) < 1)) :
    ∃ u : ℝ → ℝ, MemLp u 2 (volume.restrict (Set.Icc a b)) ∧
      (∀ᵐ x ∂volume.restrict (Set.Icc a b),
        u x = lam * (∫ y in a..b, K₀ (x, y) * u y) + f₀ x) := by
  let mp := measurePreserving_subtype_val_iccSubMeasure a b
  let emb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := a) (b := b))
  have hf_sub : MemLp (fun x : Set.Icc a b ↦ f₀ x) 2 (iccSubMeasure a b) :=
    hf₀.comp_measurePreserving mp
  have hK_sub : MemLp (fun p : Set.Icc a b × Set.Icc a b ↦ K₀ (p.1, p.2)) 2
      (iccProdMeasure a b) :=
    hK₀.comp_measurePreserving (mp.prod mp)
  set f : Lp ℝ 2 (iccSubMeasure a b) := hf_sub.toLp (fun x : Set.Icc a b ↦ f₀ x)
  set K : Lp ℝ 2 (iccProdMeasure a b) :=
    hK_sub.toLp (fun p : Set.Icc a b × Set.Icc a b ↦ K₀ (p.1, p.2))
  have hf_zero_iff : f = 0 ↔ ∀ᵐ x ∂volume.restrict (Set.Icc a b), f₀ x = 0 := by
    rw [← mp.map_eq, emb.ae_map_iff]
    constructor
    · intro hf0
      have hfeq : hf_sub.toLp (fun x : Set.Icc a b ↦ f₀ x) = 0 := hf0
      filter_upwards [hf_sub.coeFn_toLp, Lp.coeFn_zero ℝ 2 (iccSubMeasure a b)] with x hx hx0
      rw [← hx, hfeq, hx0]
      rfl
    · intro hae0
      refine Lp.ext ?_
      filter_upwards [hf_sub.coeFn_toLp, hae0, Lp.coeFn_zero ℝ 2 (iccSubMeasure a b)]
        with x hx hx0 hz0
      rw [hx, hx0, hz0]
      rfl
  have hK_norm_eq :
      ‖K‖ = Real.sqrt (∫ x in a..b, ∫ y in a..b, |K₀ (x, y)| ^ 2) := by
    have hsq : ‖K‖ ^ 2 = ∫ x in a..b, ∫ y in a..b, |K₀ (x, y)| ^ 2 := by
      have haeK : K =ᵐ[iccProdMeasure a b] fun p ↦ K₀ (p.1, p.2) := hK_sub.coeFn_toLp
      have hae_prod := Measure.ae_ae_of_ae_prod haeK
      have hsub_eq :
          (∫ x : Set.Icc a b, ∫ y : Set.Icc a b, |K (x, y)| ^ 2
            ∂iccSubMeasure a b ∂iccSubMeasure a b) =
          ∫ x : Set.Icc a b, ∫ y : Set.Icc a b, |K₀ (x, y)| ^ 2
            ∂iccSubMeasure a b ∂iccSubMeasure a b := by
        refine integral_congr_ae (hae_prod.mono fun x hx ↦ ?_)
        refine integral_congr_ae (hx.mono fun y hy ↦ ?_)
        dsimp only
        rw [hy]
      rw [norm_sq_lp_two_iccProdMeasure, hsub_eq,
        integral_iccSubMeasure_eq_intervalIntegral_fun hab
          (fun x ↦ ∫ y : Set.Icc a b, |K₀ (x, y)| ^ 2 ∂iccSubMeasure a b)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hab] at hx
      rw [integral_iccSubMeasure_eq_intervalIntegral_fun hab
        (fun y ↦ |K₀ (Set.projIcc a b hab x, y)| ^ 2)]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hab] at hy
      rw [Set.projIcc_of_mem hab hx, Set.projIcc_of_mem hab hy]
    rw [← hsq, Real.sqrt_sq (norm_nonneg K)]
  have hcond_lp : (f = 0 ∧ |lam| * ‖K‖ ≤ 1) ∨ (f ≠ 0 ∧ |lam| * ‖K‖ < 1) := by
    rcases hcond with ⟨hf0, hle⟩ | ⟨hfne, hlt⟩
    · exact Or.inl ⟨hf_zero_iff.mpr hf0, by rwa [hK_norm_eq]⟩
    · exact Or.inr ⟨fun h ↦ hfne (hf_zero_iff.mp h), by rwa [hK_norm_eq]⟩
  obtain ⟨u_lp, _, hu_lp⟩ := l2_fredholm_integral_eq_exists_lp f K lam hcond_lp
  let u : ℝ → ℝ := extendIccByZero a b (fun x : Set.Icc a b ↦ u_lp x)
  refine ⟨u, memLp_extendIccByZero (Lp.memLp u_lp), ?_⟩
  rw [← mp.map_eq, emb.ae_map_iff]
  have haeK_slice : ∀ᵐ x ∂iccSubMeasure a b, ∀ᵐ y ∂iccSubMeasure a b,
      K (x, y) = K₀ (x, y) :=
    Measure.ae_ae_of_ae_prod hK_sub.coeFn_toLp
  filter_upwards [hu_lp, hf_sub.coeFn_toLp, haeK_slice] with x hux hfx hKx
  have hu_val : u x = u_lp x := by simp [u, extendIccByZero, x.2]
  have hint_eq :
      (∫ y in a..b, K₀ (x, y) * u y) =
        ∫ y : Set.Icc a b, K (x, y) * u_lp y ∂iccSubMeasure a b := by
    rw [integral_iccSubMeasure_eq_intervalIntegral_fun hab (fun y ↦ K (x, y) * u_lp y)]
    have hae_int :
        (fun y : ℝ ↦ K₀ (x, y) * u y) =ᵐ[volume.restrict (Set.Ioc a b)]
          fun y : ℝ ↦ K (x, Set.projIcc a b hab y) * u_lp (Set.projIcc a b hab y) := by
      have hae_icc :
          (fun y : ℝ ↦ K₀ (x, y) * u y) =ᵐ[volume.restrict (Set.Icc a b)]
            fun y : ℝ ↦ K (x, Set.projIcc a b hab y) * u_lp (Set.projIcc a b hab y) := by
        rw [← mp.map_eq]
        refine emb.ae_map_iff.mpr ?_
        filter_upwards [hKx] with y hKy
        simp only [Set.projIcc_val]
        rw [hKy]
        simp [u, extendIccByZero, y.2]
      exact ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hae_icc
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hae_int
  rw [hu_val, hux, hint_eq, hfx]

/-- **Theorem 1.4** (everywhere-on-`[a, b]` pointwise representative under slice regularity
`K₀(x, ·) ∈ L²([a, b])` for all `x ∈ [a, b]`): modifying the $L^2$ solution on a Lebesgue-null
set yields `u ∈ L²([a, b])` such that for **every** `x ∈ Set.Icc a b`,
`y ↦ K₀(x, y) * u(y)` is interval-integrable on `[a, b]` and
`u(x) = λ ∫_a^b K₀(x, y) u(y) dy + f₀(x)`. -/
theorem l2_fredholm_integral_eq_exists_pointwise {a b : ℝ} (hab : a ≤ b)
    {f₀ : ℝ → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict (Set.Icc a b)))
    {K₀ : ℝ × ℝ → ℝ}
    (hK₀ : MemLp K₀ 2 ((volume.restrict (Set.Icc a b)).prod (volume.restrict (Set.Icc a b))))
    (hK₀_slice :
      ∀ x ∈ Set.Icc a b, MemLp (fun y ↦ K₀ (x, y)) 2 (volume.restrict (Set.Icc a b)))
    (lam : ℝ)
    (hcond :
      ((∀ᵐ x ∂volume.restrict (Set.Icc a b), f₀ x = 0) ∧
        |lam| * Real.sqrt (∫ x in a..b, ∫ y in a..b, |K₀ (x, y)| ^ 2) ≤ 1) ∨
      (¬ (∀ᵐ x ∂volume.restrict (Set.Icc a b), f₀ x = 0) ∧
        |lam| * Real.sqrt (∫ x in a..b, ∫ y in a..b, |K₀ (x, y)| ^ 2) < 1)) :
    ∃ u : ℝ → ℝ, MemLp u 2 (volume.restrict (Set.Icc a b)) ∧
      (∀ x ∈ Set.Icc a b,
        IntervalIntegrable (fun y ↦ K₀ (x, y) * u y) volume a b ∧
        u x = lam * (∫ y in a..b, K₀ (x, y) * u y) + f₀ x) := by
  obtain ⟨u₀, hu₀_mem, hu₀_ae⟩ := l2_fredholm_integral_eq_exists hab hf₀ hK₀ lam hcond
  let u : ℝ → ℝ := fun x ↦ lam * (∫ y in a..b, K₀ (x, y) * u₀ y) + f₀ x
  have hu_ae_u₀ : u =ᵐ[volume.restrict (Set.Icc a b)] u₀ := by
    filter_upwards [hu₀_ae] with x hx
    exact hx.symm
  have hu_mem : MemLp u 2 (volume.restrict (Set.Icc a b)) := hu₀_mem.ae_eq hu_ae_u₀.symm
  refine ⟨u, hu_mem, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hint_icc : Integrable (fun y ↦ K₀ (x, y) * u y) (volume.restrict (Set.Icc a b)) :=
      memLp_one_iff_integrable.mp ((hK₀_slice x hx).mul hu_mem)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact IntegrableOn.mono_set hint_icc Set.Ioc_subset_Icc_self
  · have hint_congr :
        (∫ y in a..b, K₀ (x, y) * u y) = ∫ y in a..b, K₀ (x, y) * u₀ y := by
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      refine integral_congr_ae ?_
      have hae_ioc := ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hu_ae_u₀
      filter_upwards [hae_ioc] with y hy
      rw [hy]
    dsimp [u]
    rw [hint_congr]

end Theorem1_4

/-! ### Non-contractive Positive Witness -/

section Witness

/-- Positive non-vacuity witness for Theorem 1.4 on `[0, 1]` with `K ≡ 1`, `λ = 1`, `f ≡ 0`:
here `(1 - 0) * |1| * ‖K‖_{C} = 1 ≮ 1`, so Theorem 1.2's strict contraction hypothesis fails
(indeed every constant function `u ≡ c` is a solution, violating uniqueness), while
`|λ| * √(∫_0^1 ∫_0^1 |K|^2) = 1 ≤ 1`, so Theorem 1.4 applies and produces a solution. -/
theorem l2_fredholm_witness_noncontractive :
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
    ¬ ((1 - 0 : ℝ) * |(1 : ℝ)| * ‖K‖ < 1) ∧
      ∃ u : ℝ → ℝ, MemLp u 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          IntervalIntegrable (fun y ↦ (1 : ℝ) * u y) volume 0 1 ∧
          u x = (1 : ℝ) * (∫ y in (0 : ℝ)..1, (1 : ℝ) * u y) + 0 := by
  intro K
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hK_norm : ‖K‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ zero_le_one]
      intro p
      simp [K]
    · have hpt := ContinuousMap.norm_coe_le_norm K
        (⟨0, Set.left_mem_Icc.mpr h01⟩, ⟨0, Set.left_mem_Icc.mpr h01⟩)
      simp [K]
  refine ⟨by rw [hK_norm]; norm_num, ?_⟩
  have hf₀ : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    memLp_const 0
  have hK₀ : MemLp (fun _ : ℝ × ℝ ↦ (1 : ℝ)) 2
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
    memLp_const 1
  have hK₀_slice :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun _ _ ↦ memLp_const 1
  have hcond :
      ((∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), (0 : ℝ) = 0) ∧
        |(1 : ℝ)| * Real.sqrt (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, |(1 : ℝ)| ^ 2) ≤ 1) ∨
      (¬ (∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1), (0 : ℝ) = 0) ∧
        |(1 : ℝ)| * Real.sqrt (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, |(1 : ℝ)| ^ 2) < 1) := by
    left
    refine ⟨.of_forall fun _ ↦ rfl, ?_⟩
    simp
  exact l2_fredholm_integral_eq_exists_pointwise h01 hf₀ hK₀ hK₀_slice 1 hcond

end Witness

end Papers.arxiv_1208_0979
