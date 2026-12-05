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

public import PaperLib.Analysis.IntegralEquation.HammersteinCollocation.Operators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contraction Mapping Principle and Continuous Linear Fredholm Equations

Formalization of the contraction mapping background from Chunyan Yang's
*A New Fixed Point Theorem for Non-expansive Mappings and Its Application* (`arXiv:1208.0979`),
using canonical `Mathlib` and `IntegralEquation` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1208_0979.contractingWith_of_dist_le`: builds a `ContractingWith` structure
  from a uniform Lipschitz estimate with constant `0 ≤ k < 1`.
* `Papers.arxiv_1208_0979.banach_fixed_point`: Banach fixed-point theorem on a nonempty
  complete metric space.
* `Papers.arxiv_1208_0979.iccSubMeasure`, `Papers.arxiv_1208_0979.iccSubMeasure_real_univ`,
  `Papers.arxiv_1208_0979.integral_iccSubMeasure_eq_intervalIntegral`: Lebesgue measure
  restricted to `Set.Icc a b` and its equivalence with `intervalIntegral`.
* `Papers.arxiv_1208_0979.norm_continuousMap_eq_sSup_abs`,
  `Papers.arxiv_1208_0979.exists_max_abs_kernel`: supremum norm and attained maximum for a
  continuous kernel on `[a, b] × [a, b]`.
* `Papers.arxiv_1208_0979.fredholmAffineC`,
  `Papers.arxiv_1208_0979.dist_fredholmAffineC_le`,
  `Papers.arxiv_1208_0979.continuous_fredholm_integral_eq_existsUnique`,
  `Papers.arxiv_1208_0979.continuous_fredholm_intervalIntegral_existsUnique`,
  `Papers.arxiv_1208_0979.continuous_fredholm_intervalIntegral_ambient_existsUnique`:
  existence and uniqueness of continuous solutions to the linear Fredholm integral equation on
  `C([a, b], ℝ)` under `(b - a) * |λ| * ‖K‖ < 1`.
* `Papers.arxiv_1208_0979.banach_fixed_point_witness_affine`,
  `Papers.arxiv_1208_0979.continuous_fredholm_witness_unitIcc`: concrete nontrivial positive
  witnesses.

## Axioms

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1208_0979

open MeasureTheory

/-! ### Banach Fixed Point Theorem -/

section BanachFixedPoint

/-- A self-map on a metric space satisfying `dist (A x) (A y) ≤ k * dist x y` with
`0 ≤ k < 1` is `ContractingWith ⟨k, hk0⟩`. -/
theorem contractingWith_of_dist_le {X : Type*} [MetricSpace X] {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) {A : X → X}
    (hA : ∀ x y : X, dist (A x) (A y) ≤ k * dist x y) :
    ContractingWith ⟨k, hk0⟩ A :=
  ⟨by exact_mod_cast hk1, LipschitzWith.of_dist_le_mul hA⟩

/-- Banach fixed-point theorem: every contraction mapping on a nonempty complete metric space has
a unique fixed point. -/
theorem banach_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) {A : X → X}
    (hA : ∀ x y : X, dist (A x) (A y) ≤ k * dist x y) :
    ∃! x : X, A x = x := by
  have hC : ContractingWith ⟨k, hk0⟩ A := contractingWith_of_dist_le hk0 hk1 hA
  exact ⟨hC.fixedPoint A, hC.fixedPoint_isFixedPt, fun y hy ↦ hC.fixedPoint_unique hy⟩

end BanachFixedPoint

/-! ### Subinterval Lebesgue Measure and Interval Integral Bridge -/

section SubintervalMeasure

/-- Lebesgue measure on `ℝ` pulled back to the closed interval subtype `Set.Icc a b` along
`Subtype.val`. -/
noncomputable def iccSubMeasure (a b : ℝ) : Measure (Set.Icc a b) :=
  volume.comap Subtype.val

/-- Definitional formula for `iccSubMeasure`. -/
theorem iccSubMeasure_def (a b : ℝ) :
    iccSubMeasure a b = volume.comap Subtype.val := by
  rfl

/-- Measure of a subset `s : Set (Set.Icc a b)` under `iccSubMeasure a b`. -/
theorem iccSubMeasure_apply (a b : ℝ) (s : Set (Set.Icc a b)) :
    iccSubMeasure a b s = volume (Subtype.val '' s) := by
  rw [iccSubMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]

/-- Total measure of `Set.Icc a b` under `iccSubMeasure a b`. -/
@[simp, grind =]
theorem iccSubMeasure_univ (a b : ℝ) :
    iccSubMeasure a b Set.univ = ENNReal.ofReal (b - a) := by
  rw [iccSubMeasure_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
    Real.volume_Icc]

/-- `iccSubMeasure a b` is a finite measure on `Set.Icc a b` for all `a b : ℝ`. -/
theorem isFiniteMeasure_iccSubMeasure (a b : ℝ) :
    IsFiniteMeasure (iccSubMeasure a b) :=
  ⟨by rw [iccSubMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

scoped instance instIsFiniteMeasureIccSubMeasure (a b : ℝ) :
    IsFiniteMeasure (iccSubMeasure a b) :=
  isFiniteMeasure_iccSubMeasure a b

/-- When `a ≤ b`, the real-valued total measure of `Set.Icc a b` under `iccSubMeasure a b`
equals `b - a`. -/
theorem iccSubMeasure_real_univ {a b : ℝ} (hab : a ≤ b) :
    (iccSubMeasure a b).real Set.univ = b - a := by
  rw [Measure.real, iccSubMeasure_univ, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Bochner integration of an arbitrary real-valued function on `Set.Icc a b` against
`iccSubMeasure a b` coincides with interval integration over `a..b` via `Set.projIcc`. -/
theorem integral_iccSubMeasure_eq_intervalIntegral_fun {a b : ℝ} (hab : a ≤ b)
    (g : Set.Icc a b → ℝ) :
    (∫ y : Set.Icc a b, g y ∂iccSubMeasure a b) =
      ∫ y in a..b, g (Set.projIcc a b hab y) := by
  have hfun : (fun y : Set.Icc a b ↦ g y) =
      fun y : Set.Icc a b ↦ g (Set.projIcc a b hab (y : ℝ)) := by
    funext y
    rw [Set.projIcc_val]
  rw [hfun, iccSubMeasure_def,
    integral_subtype_comap measurableSet_Icc (fun y : ℝ ↦ g (Set.projIcc a b hab y)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- Bochner integration of a continuous function `g : C(Set.Icc a b, ℝ)` against
`iccSubMeasure a b` coincides with interval integration over `a..b` via `Set.projIcc`. -/
theorem integral_iccSubMeasure_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (g : C(Set.Icc a b, ℝ)) :
    (∫ y : Set.Icc a b, g y ∂iccSubMeasure a b) =
      ∫ y in a..b, g (Set.projIcc a b hab y) :=
  integral_iccSubMeasure_eq_intervalIntegral_fun hab g

end SubintervalMeasure

/-! ### Supremum Norm and Attained Maximum of Continuous Kernels -/

section KernelNorm

/-- The supremum norm of a continuous real-valued function on a compact space equals the
supremum of its pointwise absolute values. -/
theorem norm_continuousMap_eq_sSup_abs {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (K : C(D, ℝ)) :
    ‖K‖ = sSup (Set.range fun p ↦ |K p|) := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  simp_rw [Real.norm_eq_abs, iSup]

/-- Every continuous real-valued function on a nonempty compact space attains its supremum
norm at some point. -/
theorem exists_abs_eq_norm_of_nonempty {D : Type*} [TopologicalSpace D] [CompactSpace D]
    [Nonempty D] (K : C(D, ℝ)) :
    ∃ p₀ : D, (∀ p : D, |K p| ≤ |K p₀|) ∧ |K p₀| = ‖K‖ := by
  obtain ⟨p₀, -, hp₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty K.continuous.abs.continuousOn
  have hmax : ∀ p : D, |K p| ≤ |K p₀| := fun p ↦ hp₀ (Set.mem_univ p)
  refine ⟨p₀, hmax, le_antisymm ?_ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact ContinuousMap.norm_coe_le_norm K p₀
  · rw [ContinuousMap.norm_le _ (abs_nonneg _)]
    intro p
    rw [Real.norm_eq_abs]
    exact hmax p

/-- When `a ≤ b`, a continuous kernel `K : C(Set.Icc a b × Set.Icc a b, ℝ)` attains its
supremum norm at some point `p₀` in `Set.Icc a b × Set.Icc a b`. -/
theorem exists_max_abs_kernel {a b : ℝ} (hab : a ≤ b)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) :
    ∃ p₀ : Set.Icc a b × Set.Icc a b, (∀ p, |K p| ≤ |K p₀|) ∧ |K p₀| = ‖K‖ := by
  have : Nonempty (Set.Icc a b × Set.Icc a b) :=
    ⟨(⟨a, Set.left_mem_Icc.mpr hab⟩, ⟨a, Set.left_mem_Icc.mpr hab⟩)⟩
  exact exists_abs_eq_norm_of_nonempty K

end KernelNorm

/-! ### Continuous Linear Fredholm Integral Equation on `C([a, b], ℝ)` -/

section ContinuousFredholm

/-- Affine Fredholm integral operator `u ↦ λ ∫ y, K (·, y) * u y ∂(iccSubMeasure a b) + f`
on `C(Set.Icc a b, ℝ)`. -/
noncomputable def fredholmAffineC {a b : ℝ} (lam : ℝ)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (f u : C(Set.Icc a b, ℝ)) :
    C(Set.Icc a b, ℝ) :=
  lam • IntegralEquation.fredholmIntegralCLM (iccSubMeasure a b) K u + f

/-- Definitional formula for `fredholmAffineC`. -/
theorem fredholmAffineC_def {a b : ℝ} (lam : ℝ)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (f u : C(Set.Icc a b, ℝ)) :
    fredholmAffineC lam K f u =
      lam • IntegralEquation.fredholmIntegralCLM (iccSubMeasure a b) K u + f := by
  rfl

/-- Pointwise evaluation of `fredholmAffineC`. -/
@[simp, grind =]
theorem fredholmAffineC_apply {a b : ℝ} (lam : ℝ)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (f u : C(Set.Icc a b, ℝ))
    (x : Set.Icc a b) :
    fredholmAffineC lam K f u x =
      lam * (∫ y : Set.Icc a b, K (x, y) * u y ∂iccSubMeasure a b) + f x := by
  rw [fredholmAffineC_def, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    IntegralEquation.fredholmIntegralCLM_apply]

/-- Difference of two values of `fredholmAffineC` eliminates the forcing term `f`. -/
theorem fredholmAffineC_sub {a b : ℝ} (lam : ℝ)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (f u v : C(Set.Icc a b, ℝ)) :
    fredholmAffineC lam K f u - fredholmAffineC lam K f v =
      lam • IntegralEquation.fredholmIntegralCLM (iccSubMeasure a b) K (u - v) := by
  rw [fredholmAffineC_def, fredholmAffineC_def, add_sub_add_right_eq_sub, ← smul_sub,
    ← map_sub]

/-- Lipschitz contraction estimate for `fredholmAffineC` on `C(Set.Icc a b, ℝ)` when `a ≤ b`.
-/
theorem dist_fredholmAffineC_le {a b : ℝ} (hab : a ≤ b) (lam : ℝ)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (f u v : C(Set.Icc a b, ℝ)) :
    dist (fredholmAffineC lam K f u) (fredholmAffineC lam K f v) ≤
      (b - a) * |lam| * ‖K‖ * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, fredholmAffineC_sub, norm_smul, Real.norm_eq_abs]
  have hnorm :=
    IntegralEquation.norm_fredholmIntegralCLM_apply_le (iccSubMeasure a b) K (u - v)
  rw [iccSubMeasure_real_univ hab] at hnorm
  calc
    |lam| * ‖IntegralEquation.fredholmIntegralCLM (iccSubMeasure a b) K (u - v)‖
        ≤ |lam| * (‖K‖ * (b - a) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hnorm (abs_nonneg lam)
    _ = (b - a) * |lam| * ‖K‖ * ‖u - v‖ := by ring

/-- When `(b - a) * |lam| * ‖K‖ < 1` with `a ≤ b`, `fredholmAffineC lam K f` is a
contraction mapping on `C(Set.Icc a b, ℝ)`. -/
theorem contractingWith_fredholmAffineC {a b : ℝ} (hab : a ≤ b) (lam : ℝ)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (f : C(Set.Icc a b, ℝ))
    (hcond : (b - a) * |lam| * ‖K‖ < 1) :
    ContractingWith
      ⟨(b - a) * |lam| * ‖K‖,
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg lam)) (norm_nonneg K)⟩
      (fredholmAffineC lam K f) :=
  contractingWith_of_dist_le
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg lam)) (norm_nonneg K))
    hcond (dist_fredholmAffineC_le hab lam K f)

/-- Fixed points of `fredholmAffineC lam K f` are precisely continuous solutions to the
Fredholm integral equation on `Set.Icc a b`. -/
theorem fredholmAffineC_eq_self_iff {a b : ℝ} (lam : ℝ)
    (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (f u : C(Set.Icc a b, ℝ)) :
    fredholmAffineC lam K f u = u ↔
      ∀ x : Set.Icc a b,
        u x = lam * (∫ y : Set.Icc a b, K (x, y) * u y ∂iccSubMeasure a b) + f x := by
  rw [ContinuousMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [fredholmAffineC_apply, eq_comm]

/-- Existence and uniqueness of a continuous solution on `Set.Icc a b` to the linear Fredholm
integral equation under the contraction condition `(b - a) * |lam| * ‖K‖ < 1`. -/
theorem continuous_fredholm_integral_eq_existsUnique {a b : ℝ} (hab : a ≤ b)
    (f : C(Set.Icc a b, ℝ)) (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (lam : ℝ)
    (hcond : (b - a) * |lam| * ‖K‖ < 1) :
    ∃! u : C(Set.Icc a b, ℝ),
      ∀ x : Set.Icc a b,
        u x = lam * (∫ y : Set.Icc a b, K (x, y) * u y ∂iccSubMeasure a b) + f x := by
  have hk0 : 0 ≤ (b - a) * |lam| * ‖K‖ :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg lam)) (norm_nonneg K)
  obtain ⟨u, hu, hu_uniq⟩ :=
    banach_fixed_point hk0 hcond (dist_fredholmAffineC_le hab lam K f)
  refine ⟨u, (fredholmAffineC_eq_self_iff lam K f u).mp hu, fun v hv ↦ ?_⟩
  exact hu_uniq v ((fredholmAffineC_eq_self_iff lam K f v).mpr hv)

/-- Equivalence between the `iccSubMeasure a b` Bochner integral formulation and the
`intervalIntegral` formulation of the continuous linear Fredholm equation. -/
theorem continuous_fredholm_intervalIntegral_iff {a b : ℝ} (hab : a ≤ b)
    (f : C(Set.Icc a b, ℝ)) (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (lam : ℝ)
    (u : C(Set.Icc a b, ℝ)) :
    (∀ x : Set.Icc a b,
        u x = lam * (∫ y : Set.Icc a b, K (x, y) * u y ∂iccSubMeasure a b) + f x) ↔
      (∀ x (hx : x ∈ Set.Icc a b),
        u ⟨x, hx⟩ =
          lam * (∫ y in a..b,
            K (⟨x, hx⟩, Set.projIcc a b hab y) * u (Set.projIcc a b hab y)) + f ⟨x, hx⟩) := by
  constructor
  · intro h x hx
    rw [← integral_iccSubMeasure_eq_intervalIntegral_fun hab
      (fun y ↦ K (⟨x, hx⟩, y) * u y)]
    exact h ⟨x, hx⟩
  · intro h x
    rw [integral_iccSubMeasure_eq_intervalIntegral_fun hab (fun y ↦ K (x, y) * u y)]
    exact h x.1 x.2

/-- Existence and uniqueness for the continuous linear Fredholm equation written directly as an
interval integral over `a..b`. -/
theorem continuous_fredholm_intervalIntegral_existsUnique {a b : ℝ} (hab : a ≤ b)
    (f : C(Set.Icc a b, ℝ)) (K : C(Set.Icc a b × Set.Icc a b, ℝ)) (lam : ℝ)
    (hcond : (b - a) * |lam| * ‖K‖ < 1) :
    ∃! u : C(Set.Icc a b, ℝ),
      ∀ x (hx : x ∈ Set.Icc a b),
        u ⟨x, hx⟩ =
          lam * (∫ y in a..b,
            K (⟨x, hx⟩, Set.projIcc a b hab y) * u (Set.projIcc a b hab y)) + f ⟨x, hx⟩ := by
  obtain ⟨u, hu, hu_uniq⟩ :=
    continuous_fredholm_integral_eq_existsUnique hab f K lam hcond
  refine ⟨u, (continuous_fredholm_intervalIntegral_iff hab f K lam u).mp hu, fun v hv ↦ ?_⟩
  exact hu_uniq v ((continuous_fredholm_intervalIntegral_iff hab f K lam v).mpr hv)

/-- Restriction of a function `f₀ : ℝ → ℝ` continuous on `Set.Icc a b` to a continuous map
`C(Set.Icc a b, ℝ)`. -/
def restrictIccMap {a b : ℝ} {f₀ : ℝ → ℝ} (hf₀ : ContinuousOn f₀ (Set.Icc a b)) :
    C(Set.Icc a b, ℝ) :=
  ⟨fun x ↦ f₀ x, hf₀.comp_continuous continuous_subtype_val fun x ↦ x.2⟩

/-- Definitional formula for `restrictIccMap`. -/
theorem restrictIccMap_def {a b : ℝ} {f₀ : ℝ → ℝ}
    (hf₀ : ContinuousOn f₀ (Set.Icc a b)) :
    restrictIccMap hf₀ =
      ⟨fun x ↦ f₀ x, hf₀.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ := by
  rfl

/-- Pointwise evaluation of `restrictIccMap`. -/
@[simp, grind =]
theorem restrictIccMap_apply {a b : ℝ} {f₀ : ℝ → ℝ}
    (hf₀ : ContinuousOn f₀ (Set.Icc a b)) (x : Set.Icc a b) :
    restrictIccMap hf₀ x = f₀ x := by
  rfl

/-- Restriction of a kernel `K₀ : ℝ × ℝ → ℝ` continuous on `Set.Icc a b ×ˢ Set.Icc a b` to a
continuous map `C(Set.Icc a b × Set.Icc a b, ℝ)`. -/
def restrictIccKernel {a b : ℝ} {K₀ : ℝ × ℝ → ℝ}
    (hK₀ : ContinuousOn K₀ (Set.Icc a b ×ˢ Set.Icc a b)) :
    C(Set.Icc a b × Set.Icc a b, ℝ) :=
  ⟨fun p ↦ K₀ (p.1, p.2),
    hK₀.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      fun p ↦ ⟨p.1.2, p.2.2⟩⟩

/-- Definitional formula for `restrictIccKernel`. -/
theorem restrictIccKernel_def {a b : ℝ} {K₀ : ℝ × ℝ → ℝ}
    (hK₀ : ContinuousOn K₀ (Set.Icc a b ×ˢ Set.Icc a b)) :
    restrictIccKernel hK₀ =
      ⟨fun p ↦ K₀ (p.1, p.2),
        hK₀.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
          fun p ↦ ⟨p.1.2, p.2.2⟩⟩ := by
  rfl

/-- Pointwise evaluation of `restrictIccKernel`. -/
@[simp, grind =]
theorem restrictIccKernel_apply {a b : ℝ} {K₀ : ℝ × ℝ → ℝ}
    (hK₀ : ContinuousOn K₀ (Set.Icc a b ×ˢ Set.Icc a b))
    (p : Set.Icc a b × Set.Icc a b) :
    restrictIccKernel hK₀ p = K₀ (p.1, p.2) := by
  rfl

/-- Supremum norm of `restrictIccKernel hK₀` expressed as the supremum of `|K₀|` over
`Set.Icc a b ×ˢ Set.Icc a b`. -/
theorem norm_restrictIccKernel_eq_sSup {a b : ℝ} {K₀ : ℝ × ℝ → ℝ}
    (hK₀ : ContinuousOn K₀ (Set.Icc a b ×ˢ Set.Icc a b)) :
    ‖restrictIccKernel hK₀‖ =
      sSup ((fun p : ℝ × ℝ ↦ |K₀ p|) '' (Set.Icc a b ×ˢ Set.Icc a b)) := by
  rw [norm_continuousMap_eq_sSup_abs]
  congr 1
  ext r
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(x.1, y.1), ⟨x.2, y.2⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

/-- When `a ≤ b`, the supremum `‖restrictIccKernel hK₀‖` is attained at some pair
`(x₀, y₀)` in `Set.Icc a b × Set.Icc a b`. -/
theorem exists_max_abs_restrictIccKernel {a b : ℝ} (hab : a ≤ b) {K₀ : ℝ × ℝ → ℝ}
    (hK₀ : ContinuousOn K₀ (Set.Icc a b ×ˢ Set.Icc a b)) :
    ∃ x₀ ∈ Set.Icc a b, ∃ y₀ ∈ Set.Icc a b,
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |K₀ (x, y)| ≤ |K₀ (x₀, y₀)|) ∧
        |K₀ (x₀, y₀)| = ‖restrictIccKernel hK₀‖ := by
  obtain ⟨⟨x₀, y₀⟩, hmax, heq⟩ := exists_max_abs_kernel hab (restrictIccKernel hK₀)
  refine ⟨x₀.1, x₀.2, y₀.1, y₀.2, fun x hx y hy ↦ ?_, ?_⟩
  · simpa using hmax (⟨x, hx⟩, ⟨y, hy⟩)
  · simpa using heq

/-- Existence and uniqueness of a continuous solution on `Set.Icc a b` for ambient functions
`f₀ : ℝ → ℝ` and `K₀ : ℝ × ℝ → ℝ` continuous on `[a, b]` and `[a, b] × [a, b]`, under
`(b - a) * |λ| * sup_{[a, b] × [a, b]} |K₀| < 1`. -/
theorem continuous_fredholm_intervalIntegral_ambient_existsUnique
    {a b : ℝ} (hab : a ≤ b) {f₀ : ℝ → ℝ} {K₀ : ℝ × ℝ → ℝ}
    (hf₀ : ContinuousOn f₀ (Set.Icc a b))
    (hK₀ : ContinuousOn K₀ (Set.Icc a b ×ˢ Set.Icc a b))
    {lam : ℝ}
    (hcond : (b - a) * |lam| *
      sSup ((fun p : ℝ × ℝ ↦ |K₀ p|) '' (Set.Icc a b ×ˢ Set.Icc a b)) < 1) :
    ∃! u : C(Set.Icc a b, ℝ),
      ∀ x (hx : x ∈ Set.Icc a b),
        u ⟨x, hx⟩ =
          lam * (∫ y in a..b, K₀ (x, y) * u (Set.projIcc a b hab y)) + f₀ x := by
  let f := restrictIccMap hf₀
  let K := restrictIccKernel hK₀
  have hcond' : (b - a) * |lam| * ‖K‖ < 1 := by
    rwa [norm_restrictIccKernel_eq_sSup hK₀]
  have hint_congr : ∀ (x : ℝ) (hx : x ∈ Set.Icc a b) (u : C(Set.Icc a b, ℝ)),
      (∫ y in a..b, K (⟨x, hx⟩, Set.projIcc a b hab y) * u (Set.projIcc a b hab y)) =
        ∫ y in a..b, K₀ (x, y) * u (Set.projIcc a b hab y) := by
    intro x hx u
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hab] at hy
    rw [restrictIccKernel_apply, Set.projIcc_of_mem hab hy]
  obtain ⟨u, hu, hu_uniq⟩ :=
    continuous_fredholm_intervalIntegral_existsUnique hab f K lam hcond'
  refine ⟨u, fun x hx ↦ ?_, fun v hv ↦ hu_uniq v fun x hx ↦ ?_⟩
  · simpa [f, hint_congr x hx u] using hu x hx
  · simpa [f, hint_congr x hx v] using hv x hx

end ContinuousFredholm

/-! ### Concrete Nontrivial Positive Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for the Banach fixed-point theorem: the affine contraction
`x ↦ (1 / 2) * x + 1` on `ℝ` has unique fixed point `2`. -/
theorem banach_fixed_point_witness_affine :
    ∃! x : ℝ, (1 / 2 : ℝ) * x + 1 = x := by
  refine banach_fixed_point (k := 1 / 2) (by norm_num) (by norm_num) fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hsub : ((1 / 2 : ℝ) * x + 1) - ((1 / 2 : ℝ) * y + 1) = (1 / 2 : ℝ) * (x - y) := by
    ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Positive non-vacuity witness for the continuous linear Fredholm integral equation on
`[0, 1]` with `K ≡ 1 / 2`, `λ = 1`, `f ≡ 1`, and unique continuous solution `u ≡ 2`. -/
theorem continuous_fredholm_witness_unitIcc :
    let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) :=
      ContinuousMap.const _ (1 / 2 : ℝ)
    let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (1 : ℝ)
    let u₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (2 : ℝ)
    ((1 - 0 : ℝ) * |(1 : ℝ)| * ‖K‖ < 1) ∧
      (∀ x : Set.Icc (0 : ℝ) 1,
        u₀ x = 1 * (∫ y : Set.Icc (0 : ℝ) 1, K (x, y) * u₀ y ∂iccSubMeasure 0 1) + f x) ∧
      (∀ v : C(Set.Icc (0 : ℝ) 1, ℝ),
        (∀ x : Set.Icc (0 : ℝ) 1,
          v x = 1 * (∫ y : Set.Icc (0 : ℝ) 1, K (x, y) * v y ∂iccSubMeasure 0 1) + f x) →
          v = u₀) := by
  intro K f u₀
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hK_norm : ‖K‖ = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (by norm_num)]
      intro p
      simp [K]
    · have hpt := ContinuousMap.norm_coe_le_norm K
        (⟨0, Set.left_mem_Icc.mpr h01⟩, ⟨0, Set.left_mem_Icc.mpr h01⟩)
      simpa [K] using hpt
  have hcond : (1 - 0 : ℝ) * |(1 : ℝ)| * ‖K‖ < 1 := by
    rw [hK_norm]
    norm_num
  have hu₀ : ∀ x : Set.Icc (0 : ℝ) 1,
      u₀ x = 1 * (∫ y : Set.Icc (0 : ℝ) 1, K (x, y) * u₀ y ∂iccSubMeasure 0 1) + f x := by
    intro x
    have hint : (∫ y : Set.Icc (0 : ℝ) 1, K (x, y) * u₀ y ∂iccSubMeasure 0 1) = 1 := by
      have hconst : (fun y : Set.Icc (0 : ℝ) 1 ↦ K (x, y) * u₀ y) = fun _ ↦ (1 : ℝ) := by
        funext y
        simp [K, u₀]
      rw [hconst, integral_const, smul_eq_mul, iccSubMeasure_real_univ h01]
      norm_num
    rw [one_mul, hint]
    simp only [u₀, f, ContinuousMap.const_apply]
    norm_num
  obtain ⟨u, hu, hu_uniq⟩ :=
    continuous_fredholm_integral_eq_existsUnique h01 f K 1 hcond
  have hu_eq : u = u₀ := (hu_uniq u₀ hu₀).symm
  refine ⟨hcond, hu₀, fun v hv ↦ ?_⟩
  rw [← hu_eq]
  exact hu_uniq v hv

end Witnesses

end Papers.arxiv_1208_0979

end
