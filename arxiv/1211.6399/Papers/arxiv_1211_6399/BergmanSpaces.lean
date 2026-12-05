module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mostafa Hassanlou, Hamid Vaezi, "Weighted composition operators on weak vector-valued weighted
Bergman spaces and Hardy spaces", arXiv:1211.6399 (v1, 2012-11-27),
https://arxiv.org/abs/1211.6399. Original paper copyright (c) 2012 Mostafa Hassanlou and
Hamid Vaezi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_1211_6399.Weights

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Vector-Valued Weighted Bergman Spaces $A_v^p(X)$ and Weak Counterparts $wA_v^p(X)$

Formalizes the strong vector-valued weighted Bergman spaces
`Papers.arxiv_1211_6399.WeightedBergmanSpace v p X` ($A_v^p(X)$) and their weak counterparts
`Papers.arxiv_1211_6399.WeakWeightedBergmanSpace v p X` ($wA_v^p(X)$) for a continuous strictly
positive bounded disc weight `v : Papers.arxiv_1211_6399.DiskWeight`, exponent `1 ≤ p < ∞`, and
complex normed (or Banach) space `X`.

## Main declarations

* `Papers.arxiv_1211_6399.WeightedBergmanSpace`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.mkOfDifferentiableOn`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.toLpLinearMap`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.toLpLinearMap_injective`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.toLp`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.norm_eq_eLpNorm`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.integrable_norm_rpow`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.norm_rpow_eq_integral`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.monomialSMul`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.instNontrivial`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.exists_norm_eval_le_on_compact`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.instCompleteSpace`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.toDiskBergmanSpace`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.norm_toDiskBergmanSpace`,
  `Papers.arxiv_1211_6399.WeightedBergmanSpace.norm_eval_le_of_hasAnalyticModulus`.
* `Papers.arxiv_1211_6399.IsWeakWeightedBergman`,
  `Papers.arxiv_1211_6399.isWeakWeightedBergman_iff`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.mkOfDifferentiableOn`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.scalarComp`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.norm_scalarComp_le_of_norm_le_one`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.norm_scalarComp_le`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.norm_le_of_forall_scalarComp_le`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.monomialSMul`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.instNontrivial`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.norm_eval_le_of_hasAnalyticModulus`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.analyticRootSmul`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.norm_analyticRootSmul_le`,
  `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.norm_analyticRootSmul`.

## Source correspondence

In `main.tex` (arXiv:1211.6399v1): Section 1
(`Papers.arxiv_1211_6399.WeightedBergmanSpace`,
`Papers.arxiv_1211_6399.IsWeakWeightedBergman`,
`Papers.arxiv_1211_6399.WeakWeightedBergmanSpace`); Section 2 (`\label{g1}`,
point-evaluation bounds and
`Papers.arxiv_1211_6399.WeakWeightedBergmanSpace.analyticRootSmul`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_1211_6399

open Complex

private lemma aestronglyMeasurable_areaMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {v : DiskWeight} {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) 1)) :
    AEStronglyMeasurable g v.areaMeasure := by
  rw [DiskWeight.areaMeasure_def]
  exact (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hg).mono_ac
    (withDensity_absolutelyContinuous _ _)

private lemma p_pos_of_fact {p : ℝ} [Fact (1 ≤ p)] : 0 < p :=
  lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma ofReal_p_ne_zero_of_fact {p : ℝ} [Fact (1 ≤ p)] : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (p_pos_of_fact (p := p))).ne'

/-! ### Strong Vector-Valued Weighted Bergman Space $A_v^p(X)$ -/

/-- The vector-valued weighted Bergman space $A_v^p(X)$ of holomorphic functions on
`Metric.ball (0 : ℂ) 1` (normalized to `0` outside the disc) belonging to
$L^p(\mathbb{D}, v\,\mathrm{d}A; X)$. -/
structure WeightedBergmanSpace (v : DiskWeight) (p : ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The underlying function `ℂ → X`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → X
  /-- Holomorphicity on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  differentiableOn' : DifferentiableOn ℂ toFun (ball (0 : ℂ) 1)
  /-- `L^p` integrability with respect to `v.areaMeasure`. -/
  memLp' : MemLp toFun (ENNReal.ofReal p) v.areaMeasure
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace WeightedBergmanSpace

section BasicAPI

variable {v : DiskWeight} {p : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `FunLike` viewing `WeightedBergmanSpace v p X` as a function `ℂ → X`. -/
instance instFunLike : FunLike (WeightedBergmanSpace v p X) ℂ X where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =] theorem coe_mk (f : ℂ → X) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) v.areaMeasure)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hf, hm, h0⟩ : WeightedBergmanSpace v p X) z = f z := rfl
/-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeightedBergmanSpace v p X) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.differentiableOn'
/-- Continuity on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeightedBergmanSpace v p X) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn
/-- Membership in `MemLp _ (ENNReal.ofReal p) v.areaMeasure`. -/
theorem memLp (f : WeightedBergmanSpace v p X) : MemLp f (ENNReal.ofReal p) v.areaMeasure :=
  f.memLp'
@[simp, grind =] theorem apply_of_notMem (f : WeightedBergmanSpace v p X) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz
@[ext] theorem ext {f g : WeightedBergmanSpace v p X}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]
/-- Construct an element of `WeightedBergmanSpace v p X` from a holomorphic `L^p(v dA)` function
on `Metric.ball (0 : ℂ) 1`, extending it by `0` outside. -/
def mkOfDifferentiableOn (v : DiskWeight) (p : ℝ) (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) v.areaMeasure) : WeightedBergmanSpace v p X where
  toFun := (ball (0 : ℂ) 1).indicator f
  differentiableOn' := hf.congr fun _ hz ↦ indicator_of_mem hz f
  memLp' := hm.ae_eq <| v.ae_mem_ball_areaMeasure.mono fun _ hz ↦ (indicator_of_mem hz f).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f
/-- Definitional expansion of `WeightedBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (v : DiskWeight) (p : ℝ) (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : MemLp f (ENNReal.ofReal p) v.areaMeasure) (z : ℂ) :
    mkOfDifferentiableOn v p f hf hm z = (ball (0 : ℂ) 1).indicator f z := rfl
@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_mem (v : DiskWeight) (p : ℝ) (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f (ENNReal.ofReal p) v.areaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : mkOfDifferentiableOn v p f hf hm z = f z :=
  indicator_of_mem hz f
@[grind =] theorem mkOfDifferentiableOn_apply_of_notMem (v : DiskWeight) (p : ℝ) (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MemLp f (ENNReal.ofReal p) v.areaMeasure)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : mkOfDifferentiableOn v p f hf hm z = 0 :=
  indicator_of_notMem hz f

/-- Zero element of `WeightedBergmanSpace v p X`. -/
instance instZero : Zero (WeightedBergmanSpace v p X) where
  zero := ⟨0, differentiableOn_const 0, MemLp.zero, fun _ _ ↦ rfl⟩
/-- Pointwise addition on `WeightedBergmanSpace v p X`. -/
instance instAdd : Add (WeightedBergmanSpace v p X) where
  add f g := ⟨f + g, f.differentiableOn.add g.differentiableOn, f.memLp.add g.memLp,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩
/-- Pointwise negation on `WeightedBergmanSpace v p X`. -/
instance instNeg : Neg (WeightedBergmanSpace v p X) where
  neg f := ⟨-f, f.differentiableOn.neg, f.memLp.neg, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩
/-- Pointwise subtraction on `WeightedBergmanSpace v p X`. -/
instance instSub : Sub (WeightedBergmanSpace v p X) where
  sub f g := ⟨f - g, f.differentiableOn.sub g.differentiableOn, f.memLp.sub g.memLp,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩
/-- Complex scalar multiplication on `WeightedBergmanSpace v p X`. -/
instance instSMulComplex : SMul ℂ (WeightedBergmanSpace v p X) where
  smul c f := ⟨c • (f : ℂ → X), f.differentiableOn.const_smul c, f.memLp.const_smul c,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩
/-- Real scalar multiplication on `WeightedBergmanSpace v p X`. -/
instance instSMulReal : SMul ℝ (WeightedBergmanSpace v p X) where smul r f := (r : ℂ) • f
@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeightedBergmanSpace v p X) z = 0 := rfl
@[simp, grind =] theorem add_apply (f g : WeightedBergmanSpace v p X) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : WeightedBergmanSpace v p X) (z : ℂ) : (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : WeightedBergmanSpace v p X) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeightedBergmanSpace v p X) (z : ℂ) :
    (c • f) z = c • f z := rfl
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : WeightedBergmanSpace v p X) (z : ℂ) :
    (r • f) z = r • f z := rfl
/-- `AddCommGroup` structure on `WeightedBergmanSpace v p X`. -/
instance instAddCommGroup : AddCommGroup (WeightedBergmanSpace v p X) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec; zsmul := zsmulRec
/-- Complex `Module` structure on `WeightedBergmanSpace v p X`. -/
instance instModuleComplex : Module ℂ (WeightedBergmanSpace v p X) :=
  DFunLike.coe_injective.module ℂ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
/-- Real `Module` structure on `WeightedBergmanSpace v p X`. -/
instance instModuleReal : Module ℝ (WeightedBergmanSpace v p X) :=
  DFunLike.coe_injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
/-- Scalar tower `ℝ → ℂ → WeightedBergmanSpace v p X`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeightedBergmanSpace v p X) where
  smul_assoc r c f := by
    ext z _; simp only [smul_apply, real_smul_apply]; exact smul_assoc r c (f z)
/-- The monomial scalar product `z ↦ (z ^ n) • x` in `WeightedBergmanSpace v p X`. -/
def monomialSMul (v : DiskWeight) (p : ℝ) (n : ℕ) (x : X) : WeightedBergmanSpace v p X :=
  mkOfDifferentiableOn v p (fun z ↦ (z ^ n) • x) ((differentiableOn_pow n).smul_const x) <|
    MemLp.of_bound ((continuous_pow n).smul continuous_const).aestronglyMeasurable ‖x‖ <|
      v.ae_mem_ball_areaMeasure.mono fun z hz ↦ by
        rw [norm_smul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg x)
          (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
/-- Definitional expansion of `WeightedBergmanSpace.monomialSMul`. -/
theorem monomialSMul_def (v : DiskWeight) (p : ℝ) (n : ℕ) (x : X) (z : ℂ) :
    monomialSMul v p n x z = (ball (0 : ℂ) 1).indicator (fun w ↦ (w ^ n) • x) z := rfl
@[simp, grind =] theorem monomialSMul_apply_of_mem (v : DiskWeight) (p : ℝ) (n : ℕ) (x : X)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : monomialSMul v p n x z = (z ^ n) • x :=
  mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz
@[grind =] theorem monomialSMul_apply_of_notMem (v : DiskWeight) (p : ℝ) (n : ℕ) (x : X)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : monomialSMul v p n x z = 0 :=
  mkOfDifferentiableOn_apply_of_notMem _ _ _ _ _ hz
/-- When `X` is nontrivial, `WeightedBergmanSpace v p X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (WeightedBergmanSpace v p X) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨⟨monomialSMul v p 0 x, 0, fun h ↦ hx
    (by simpa [mem_ball_self zero_lt_one] using DFunLike.congr_fun h 0)⟩⟩
end BasicAPI

section LpEmbedding

variable (v : DiskWeight) (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Canonical `ℂ`-linear embedding `WeightedBergmanSpace v p X →ₗ[ℂ] Lp X (ofReal p) v.areaMeasure`.
-/
def toLpLinearMap : WeightedBergmanSpace v p X →ₗ[ℂ] Lp X (ENNReal.ofReal p) v.areaMeasure where
  toFun f := f.memLp.toLp f
  map_add' f g := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (f + g).memLp, Lp.coeFn_add (f.memLp.toLp f)
      (g.memLp.toLp g), MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  map_smul' c f := Lp.ext <| by
    filter_upwards [MemLp.coeFn_toLp (c • f).memLp, Lp.coeFn_smul c (f.memLp.toLp f),
      MemLp.coeFn_toLp f.memLp] with z h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; rfl
/-- The canonical embedding `toLpLinearMap v p X` is injective. -/
theorem toLpLinearMap_injective : Function.Injective (toLpLinearMap v p X) := fun f g hfg ↦ by
  refine ext (v.eqOn_open_of_ae_eq_areaMeasure isOpen_ball Subset.rfl ?_ f.continuousOn
    g.continuousOn)
  filter_upwards [MemLp.coeFn_toLp f.memLp, MemLp.coeFn_toLp g.memLp] with z hf hg
  rw [← hf, ← hg]
  exact congrFun (congrArg (fun u : Lp X (ENNReal.ofReal p) v.areaMeasure ↦ (u : ℂ → X)) hfg) z
end LpEmbedding

section NormedStructure
variable {v : DiskWeight} {p : ℝ} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℂ X]
/-- `NormedAddCommGroup` on `WeightedBergmanSpace v p X` induced by `Lp`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeightedBergmanSpace v p X) :=
  NormedAddCommGroup.induced (WeightedBergmanSpace v p X) (Lp X (ENNReal.ofReal p) v.areaMeasure)
    (toLpLinearMap v p X).toAddMonoidHom (toLpLinearMap_injective v p X)
/-- Complex `NormedSpace` structure on `WeightedBergmanSpace v p X`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (WeightedBergmanSpace v p X) :=
  NormedSpace.induced ℂ (WeightedBergmanSpace v p X) (Lp X (ENNReal.ofReal p) v.areaMeasure)
    (toLpLinearMap v p X)
/-- Real `NormedSpace` structure on `WeightedBergmanSpace v p X`. -/
instance instNormedSpaceReal : NormedSpace ℝ (WeightedBergmanSpace v p X) :=
  NormedSpace.restrictScalars ℝ ℂ (WeightedBergmanSpace v p X)
end NormedStructure

section ToLp
variable (v : DiskWeight) (p : ℝ) [Fact (1 ≤ p)] (X : Type*) [NormedAddCommGroup X]
  [NormedSpace ℂ X]
/-- Canonical linear isometry
`WeightedBergmanSpace v p X →ₗᵢ[ℂ] Lp X (ENNReal.ofReal p) v.areaMeasure`. -/
def toLp : WeightedBergmanSpace v p X →ₗᵢ[ℂ] Lp X (ENNReal.ofReal p) v.areaMeasure where
  toLinearMap := toLpLinearMap v p X
  norm_map' _ := rfl
end ToLp

section NormedLemmas
variable {v : DiskWeight} {p : ℝ} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℂ X]
/-- Definitional expansion of `WeightedBergmanSpace.toLp`. -/
theorem toLp_def (f : WeightedBergmanSpace v p X) : toLp v p X f = f.memLp.toLp f := rfl
/-- `toLp v p X f` agrees almost everywhere with `f` under `v.areaMeasure`. -/
theorem toLp_coeFn_ae (f : WeightedBergmanSpace v p X) :
    (toLp v p X f : ℂ → X) =ᵐ[v.areaMeasure] f := f.memLp.coeFn_toLp
/-- The norm of `f : WeightedBergmanSpace v p X` equals the `eLpNorm` of `f`. -/
theorem norm_eq_eLpNorm (f : WeightedBergmanSpace v p X) :
    ‖f‖ = (eLpNorm (f : ℂ → X) (ENNReal.ofReal p) v.areaMeasure).toReal := by
  change ‖f.memLp.toLp f‖ = _; exact Lp.norm_toLp f f.memLp
/-- For `f : WeightedBergmanSpace v p X`, `z ↦ ‖f z‖ ^ p` is integrable against `v.areaMeasure`.
-/
theorem integrable_norm_rpow (f : WeightedBergmanSpace v p X) :
    Integrable (fun z ↦ ‖f z‖ ^ p) v.areaMeasure := by
  simpa [ENNReal.toReal_ofReal (p_pos_of_fact (p := p)).le] using
    f.memLp.integrable_norm_rpow (ofReal_p_ne_zero_of_fact (p := p)) ENNReal.ofReal_ne_top
/-- The `p`-th power of the weighted Bergman norm equals `∫ z, ‖f z‖ ^ p ∂v.areaMeasure`. -/
theorem norm_rpow_eq_integral (f : WeightedBergmanSpace v p X) :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p ∂v.areaMeasure := by
  have hp : 0 < p := p_pos_of_fact (p := p)
  rw [norm_eq_eLpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ofReal_p_ne_zero_of_fact (p := p))
      ENNReal.ofReal_ne_top f.memLp.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _) f.integrable_norm_rpow.aestronglyMeasurable]
  congr 1; refine lintegral_congr fun z ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
/-- Explicit `diskAreaMeasure` integral formula for `‖f‖ ^ p`. -/
theorem norm_rpow_eq_integral_diskAreaMeasure (f : WeightedBergmanSpace v p X) :
    ‖f‖ ^ p = ∫ z, ‖f z‖ ^ p * v z ∂diskAreaMeasure := by
  rw [norm_rpow_eq_integral, v.integral_areaMeasure_real_eq]

private lemma norm_eval_rpow_le_ball {f : WeightedBergmanSpace v p X} {z : ℂ} {δ m : ℝ}
    (hδ : 0 < δ) (hm_pos : 0 < m) (hball_sub : ball z δ ⊆ ball (0 : ℂ) 1)
    (hmaps : MapsTo (fun u : ℂ ↦ z + u) (closedBall (0 : ℂ) δ) (ball (0 : ℂ) 1))
    (hm : ∀ u ∈ ball (0 : ℂ) δ, m ≤ v (z + u)) : ‖f z‖ ^ p ≤ (δ ^ 2 * m)⁻¹ * ‖f‖ ^ p := by
  have hp0 : 0 < p := p_pos_of_fact (p := p)
  obtain ⟨xstar, hxstar_norm, hxstar_val⟩ := exists_dual_vector'' ℂ (f z)
  let g : ℂ → ℂ := fun u ↦ xstar (f (z + u))
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) δ) :=
    xstar.differentiable.comp_differentiableOn (f.differentiableOn.comp
      ((differentiable_const z).add differentiable_id).differentiableOn hmaps)
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) δ) := hg_diff.continuousOn
  have hvol : volume.real (ball (0 : ℂ) δ) = Real.pi * δ ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hδ.le, ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  let μδ : Measure ℂ := (volume (ball (0 : ℂ) δ))⁻¹ • volume.restrict (ball (0 : ℂ) δ)
  have hinv_ne : (volume (ball (0 : ℂ) δ))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hδ).ne'
  have hμδ : IsProbabilityMeasure μδ := ⟨by
    change ((volume (ball (0 : ℂ) δ))⁻¹ • volume.restrict (ball (0 : ℂ) δ)) univ = 1
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel (measure_ball_pos (volume : Measure ℂ) (0 : ℂ) hδ).ne'
      measure_ball_lt_top.ne⟩
  have hmvp : g 0 = ∫ u, g u ∂μδ := by
    have hball_mvp : ∫ u in ball (0 : ℂ) δ, g u = (Real.pi * δ ^ 2) • g 0 := by
      rw [setIntegral_ball_eq_integral_circleAverage ((hg_cont.integrableOn_compact
        (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall)]
      have havg : ∀ ρ ∈ Ioo (0 : ℝ) δ,
          (2 * Real.pi * ρ) • Real.circleAverage g 0 ρ = (2 * Real.pi * ρ) • g 0 := fun ρ hρ ↦ by
        rw [← abs_of_pos hρ.1] at hρ
        exact congrArg ((2 * Real.pi * ρ) • ·) (DiffContOnCl.circleAverage ⟨hg_diff.mono
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le)),
          hg_cont.mono (closure_ball_subset_closedBall.trans
            (closedBall_subset_closedBall hρ.2.le))⟩)
      rw [setIntegral_congr_fun measurableSet_Ioo havg,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_id]
      congr 1; ring
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol, hball_mvp, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hfv_u : IntegrableOn (fun u ↦ ‖f (z + u)‖ ^ p * v (z + u)) (ball (0 : ℂ) δ) volume :=
    (((f.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps).norm.rpow_const
      fun _ _ ↦ Or.inr hp0.le).mul (v.continuousOn.comp
      (continuous_const.add continuous_id).continuousOn hmaps)).integrableOn_compact
      (isCompact_closedBall 0 δ) |>.mono_set ball_subset_closedBall
  have htrans : ∫ u in ball (0 : ℂ) δ, ‖f (z + u)‖ ^ p * v (z + u) =
      ∫ w in ball z δ, ‖f w‖ ^ p * v w := by
    rw [← integral_indicator isOpen_ball.measurableSet,
      ← integral_indicator isOpen_ball.measurableSet, show
      (fun u ↦ (ball (0 : ℂ) δ).indicator (fun u ↦ ‖f (z + u)‖ ^ p * v (z + u)) u) =
        fun u ↦ (ball z δ).indicator (fun w ↦ ‖f w‖ ^ p * v w) (z + u) from funext fun u ↦ by
      by_cases hu : u ∈ ball (0 : ℂ) δ
      · rw [indicator_of_mem hu, indicator_of_mem (by simpa [mem_ball, dist_eq_norm] using hu)]
      · rw [indicator_of_notMem hu,
          indicator_of_notMem (by simpa [mem_ball, dist_eq_norm] using hu)]]
    exact integral_add_left_eq_self (fun w ↦ (ball z δ).indicator (fun w ↦ ‖f w‖ ^ p * v w) w) z
  calc ‖f z‖ ^ p = ‖g 0‖ ^ p := by
        dsimp only [g]; rw [add_zero, hxstar_val, norm_algebraMap', norm_norm]
    _ ≤ (∫ u, ‖g u‖ ∂μδ) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (hmvp ▸ norm_integral_le_integral_norm _) hp0.le
    _ ≤ ∫ u, ‖g u‖ ^ p ∂μδ := DiskBergmanSpace.rpow_integral_norm_le_integral_norm_rpow (p := p)
      (((hg_cont.norm.integrableOn_compact (isCompact_closedBall 0 δ)).mono_set
        ball_subset_closedBall).smul_measure hinv_ne)
      ((((hg_cont.norm.rpow_const fun _ _ ↦ Or.inr hp0.le).integrableOn_compact
        (isCompact_closedBall 0 δ)).mono_set ball_subset_closedBall).smul_measure hinv_ne)
    _ = (Real.pi * δ ^ 2)⁻¹ * ∫ u in ball (0 : ℂ) δ, ‖g u‖ ^ p := by
      rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real, hvol, smul_eq_mul]
    _ ≤ (Real.pi * δ ^ 2)⁻¹ * ∫ u in ball (0 : ℂ) δ, m⁻¹ * (‖f (z + u)‖ ^ p * v (z + u)) := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((hg_cont.norm.rpow_const fun _ _ ↦
        Or.inr hp0.le).integrableOn_compact (isCompact_closedBall 0 δ) |>.mono_set
        ball_subset_closedBall) (hfv_u.const_mul m⁻¹) isOpen_ball.measurableSet fun u hu ↦ ?_)
        (by positivity)
      have hgu : ‖g u‖ ≤ ‖f (z + u)‖ := (xstar.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right hxstar_norm (norm_nonneg _)).trans_eq (one_mul _))
      calc ‖g u‖ ^ p ≤ ‖f (z + u)‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) hgu hp0.le
        _ = m⁻¹ * (‖f (z + u)‖ ^ p * m) := by
          rw [mul_left_comm, inv_mul_cancel₀ hm_pos.ne', mul_one]
        _ ≤ m⁻¹ * (‖f (z + u)‖ ^ p * v (z + u)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hm u hu) (Real.rpow_nonneg (norm_nonneg _) _))
          (inv_nonneg.mpr hm_pos.le)
    _ ≤ (Real.pi * δ ^ 2)⁻¹ * (m⁻¹ * ∫ w in ball (0 : ℂ) 1, ‖f w‖ ^ p * v w) := by
      rw [integral_const_mul, htrans]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (setIntegral_mono_set
        (integrable_diskAreaMeasure_iff.mp (v.integrable_areaMeasure_real_iff.mp
          f.integrable_norm_rpow))
        (Eventually.of_forall fun w ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (v.nonneg w))
        (Eventually.of_forall hball_sub)) (inv_nonneg.mpr hm_pos.le)) (by positivity)
    _ = (δ ^ 2 * m)⁻¹ * ‖f‖ ^ p := by
      rw [norm_rpow_eq_integral_diskAreaMeasure, integral_diskAreaMeasure_eq, smul_eq_mul]
      field_simp [Real.pi_pos.ne']

/-- Uniform pointwise norm bound on any compact subset `K ⊆ Metric.ball (0 : ℂ) 1` for
`WeightedBergmanSpace v p X`, proved via Hahn-Banach duality and the scalar ball mean-value
property without requiring `CompleteSpace X`. -/
theorem exists_norm_eval_le_on_compact {K : Set ℂ} (hK : IsCompact K)
    (hKsub : K ⊆ ball (0 : ℂ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : WeightedBergmanSpace v p X, ∀ z ∈ K, ‖f z‖ ≤ C * ‖f‖ := by
  have hp0 : 0 < p := p_pos_of_fact (p := p)
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ _ hz ↦ hz.elim⟩
  · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
    have hz₀_lt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hKsub hz₀)
    let δ : ℝ := (1 - ‖z₀‖) / 2; have hδ : 0 < δ := by dsimp only [δ]; linarith
    let R : ℝ := (1 + ‖z₀‖) / 2
    have hL_sub : closedBall (0 : ℂ) R ⊆ ball (0 : ℂ) 1 :=
      closedBall_subset_ball (by dsimp only [R]; linarith)
    obtain ⟨m, hm_pos, hm⟩ := v.exists_pos_min_on_compact (isCompact_closedBall 0 R) hL_sub
    let C : ℝ := ((δ ^ 2 * m)⁻¹) ^ (1 / p)
    have hC0 : 0 ≤ C := Real.rpow_nonneg (inv_nonneg.mpr (by positivity)) _
    refine ⟨C, hC0, fun f z hz ↦ ?_⟩
    have hz_le : ‖z‖ ≤ ‖z₀‖ := hmax hz
    have hmaps : MapsTo (fun u : ℂ ↦ z + u) (closedBall (0 : ℂ) δ) (ball (0 : ℂ) 1) :=
      fun u hu ↦ hL_sub <| mem_closedBall_zero_iff.mpr <| (norm_add_le z u).trans
        ((add_le_add hz_le (by simpa [mem_closedBall, dist_eq_norm] using hu)).trans_eq
          (by dsimp only [δ, R]; ring))
    have hball_sub : ball z δ ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      have hwu : w - z ∈ closedBall (0 : ℂ) δ := by
        rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]; exact (mem_ball.mp hw).le
      simpa only [add_sub_cancel] using hmaps hwu
    have hrpow := norm_eval_rpow_le_ball (f := f) hδ hm_pos hball_sub hmaps fun u hu ↦
      hm (z + u) <| mem_closedBall_zero_iff.mpr <| (norm_add_le z u).trans
        ((add_le_add hz_le (mem_ball_zero_iff.mp hu).le).trans_eq (by dsimp only [δ, R]; ring))
    refine (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg f)) hp0).mp ?_
    rw [Real.mul_rpow hC0 (norm_nonneg f)]; dsimp only [C]
    rw [← Real.rpow_mul (inv_nonneg.mpr (by positivity)), one_div_mul_cancel hp0.ne',
      Real.rpow_one]; exact hrpow

/-- `WeightedBergmanSpace v p X` ($1 \le p < \infty$) is a Banach space when `X` is complete. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (WeightedBergmanSpace v p X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun f hf ↦ ?_
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((toLp v p X).isometry.uniformContinuous.comp_cauchySeq hf)
  have hunif : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      UniformCauchySeqOn (fun n z ↦ f n z) atTop K := fun K hKsub hK ↦ by
    obtain ⟨C, _, hC⟩ := exists_norm_eval_le_on_compact (v := v) (p := p) (X := X) hK hKsub
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    have hbound := hC (f m - f n) z hz; rw [sub_apply, ← dist_eq_norm] at hbound
    calc dist (f m z) (f n z) ≤ C * ‖f m - f n‖ := hbound
      _ ≤ (C + 1) * dist (f m) (f n) := by
        rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  let g : ℂ → X := fun z ↦ limUnder atTop (fun n ↦ f n z)
  have hpoint : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n ↦ f n z) atTop (𝓝 (g z)) := fun z hz ↦
    ((hunif {z} (singleton_subset_iff.mpr hz) isCompact_singleton).cauchySeq
      (mem_singleton z)).tendsto_limUnder
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ f n z) g atTop (ball (0 : ℂ) 1) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr fun K hKsub hK ↦
      (hunif K hKsub hK).tendstoUniformlyOn_of_tendsto fun z hz ↦ hpoint z (hKsub hz)
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hu_ae : (u : ℂ → X) =ᵐ[v.areaMeasure] g := by
    filter_upwards [hns_lim, ae_all_iff.mpr fun n ↦ (f n).toLp_coeFn_ae,
      v.ae_mem_ball_areaMeasure] with z hz hzf hzB
    exact tendsto_nhds_unique hz
      (((hpoint z hzB).comp hns.tendsto_atTop).congr fun n ↦ (hzf (ns n)).symm)
  let F : WeightedBergmanSpace v p X := mkOfDifferentiableOn v p g
    (hloc.differentiableOn (Eventually.of_forall fun n ↦ (f n).differentiableOn) isOpen_ball)
    ((Lp.memLp u).ae_eq hu_ae)
  refine ⟨F, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hF_toLp : toLp v p X F = u := Lp.ext <| by
    filter_upwards [F.toLp_coeFn_ae, hu_ae, v.ae_mem_ball_areaMeasure] with z h1 h2 hzB
    rw [h1, mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hzB, ← h2]
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  rw [← (toLp v p X).isometry.dist_eq, hF_toLp]; exact hn

end NormedLemmas

section ScalarAnalyticModulus
variable {v : DiskWeight} {p : ℝ} [Fact (1 ≤ p)] {μ : ℂ → ℂ}
/-- When `v` satisfies `HasAnalyticModulus v μ`, multiplication by `μ^(1/p)` maps
`WeightedBergmanSpace v p ℂ` into `DiskBergmanSpace p`. -/
def toDiskBergmanSpace (f : WeightedBergmanSpace v p ℂ) (hv : HasAnalyticModulus v μ) :
    DiskBergmanSpace p :=
  let g : ℂ → ℂ := fun z ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (differentiableOn_analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ)).mul f.differentiableOn
  have hg_int : Integrable (fun z ↦ ‖g z‖ ^ (ENNReal.ofReal p).toReal) diskAreaMeasure := by
    rw [ENNReal.toReal_ofReal hp0.le]
    refine (v.integrable_areaMeasure_real_iff.mp f.integrable_norm_rpow).congr
      (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
    dsimp only [g]; rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      hv.norm_analyticPowerRoot_one_div_rpow hp0 hz, mul_comm]
  DiskBergmanSpace.mkOfDifferentiableOn p g hg_diff <| (integrable_norm_rpow_iff
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hg_diff.continuousOn)
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp hg_int
/-- Definitional expansion of `WeightedBergmanSpace.toDiskBergmanSpace`. -/
theorem toDiskBergmanSpace_def (f : WeightedBergmanSpace v p ℂ) (hv : HasAnalyticModulus v μ)
    (z : ℂ) : f.toDiskBergmanSpace hv z = (ball (0 : ℂ) 1).indicator
      (fun w ↦ analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) w * f w) z := rfl
@[simp, grind =] theorem toDiskBergmanSpace_apply_of_mem (f : WeightedBergmanSpace v p ℂ)
    (hv : HasAnalyticModulus v μ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f.toDiskBergmanSpace hv z = analyticPowerRoot hv.1 hv.2.1 ((1 / p : ℝ) : ℂ) z * f z := by
  rw [toDiskBergmanSpace_def, indicator_of_mem hz]
@[grind =] theorem toDiskBergmanSpace_apply_of_notMem (f : WeightedBergmanSpace v p ℂ)
    (hv : HasAnalyticModulus v μ) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    f.toDiskBergmanSpace hv z = 0 := by rw [toDiskBergmanSpace_def, indicator_of_notMem hz]
/-- `toDiskBergmanSpace` preserves norms: `‖f.toDiskBergmanSpace hv‖ = ‖f‖`. -/
theorem norm_toDiskBergmanSpace (f : WeightedBergmanSpace v p ℂ) (hv : HasAnalyticModulus v μ) :
    ‖f.toDiskBergmanSpace hv‖ = ‖f‖ := by
  have hp0 : 0 < p := p_pos_of_fact (p := p)
  refine Real.rpow_left_injOn hp0.ne' (norm_nonneg _) (norm_nonneg _) ?_
  dsimp only; rw [DiskBergmanSpace.norm_rpow_eq_integral, norm_rpow_eq_integral_diskAreaMeasure]
  refine integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  dsimp only; rw [toDiskBergmanSpace_apply_of_mem f hv hz, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    hv.norm_analyticPowerRoot_one_div_rpow hp0 hz, mul_comm]
/-- **Sharp interior point-evaluation bound for scalar $A_v^p$ when $v = |\mu|$**:
`‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * v z ^ (-(1 / p)) * ‖f‖`. -/
theorem norm_eval_le_of_hasAnalyticModulus (f : WeightedBergmanSpace v p ℂ)
    (hv : HasAnalyticModulus v μ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 - ‖z‖ ^ 2) ^ (-(2 / p)) * v z ^ (-(1 / p)) * ‖f‖ := by
  have hv_pos : 0 < v z := v.pos hz
  have hev := DiskBergmanSpace.norm_eval_le (f.toDiskBergmanSpace hv) hz
  rw [toDiskBergmanSpace_apply_of_mem f hv hz, norm_mul, norm_toDiskBergmanSpace,
    norm_analyticPowerRoot_ofReal hv.1 hv.2.1 (1 / p) hz, ← hv.2.2 z hz] at hev
  have hmul := mul_le_mul_of_nonneg_left hev (Real.rpow_nonneg hv_pos.le (-(1 / p)))
  rw [← mul_assoc, ← Real.rpow_add hv_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul.trans_eq (by ring)
end ScalarAnalyticModulus
end WeightedBergmanSpace

/-! ### Weak Vector-Valued Weighted Bergman Space $wA_v^p(X)$ -/

/-- Predicate characterizing weak vector-valued weighted Bergman functions on
`Metric.ball (0 : ℂ) 1`: `f : ℂ → X` is holomorphic on the disc, `xstar ∘ f` belongs to
$L^p(\mathbb{D}, v\,\mathrm{d}A)$ for every `xstar : StrongDual ℂ X`, and the $L^p$ norms of
`xstar ∘ f` are uniformly bounded over the dual unit ball `‖xstar‖ ≤ 1`. -/
def IsWeakWeightedBergman (v : DiskWeight) (p : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (f : ℂ → X) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
    (∀ xstar : StrongDual ℂ X, MemLp (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 →
      (eLpNorm (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure).toReal ≤ M
/-- Definitional characterization of `Papers.arxiv_1211_6399.IsWeakWeightedBergman`. -/
theorem isWeakWeightedBergman_iff (v : DiskWeight) (p : ℝ) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (f : ℂ → X) :
    IsWeakWeightedBergman v p f ↔ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧
      (∀ xstar : StrongDual ℂ X, MemLp (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 →
        (eLpNorm (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure).toReal ≤ M := Iff.rfl

namespace IsWeakWeightedBergman
/-- The zero function satisfies `IsWeakWeightedBergman`. -/
theorem zero (v : DiskWeight) (p : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsWeakWeightedBergman v p (0 : ℂ → X) :=
  ⟨differentiableOn_const 0, fun xstar ↦ by
    rw [show (fun z : ℂ ↦ xstar ((0 : ℂ → X) z)) = 0 from funext fun _ ↦ map_zero xstar]
    exact MemLp.zero, ⟨0, le_rfl, fun xstar _ ↦ by
      rw [show (fun z : ℂ ↦ xstar ((0 : ℂ → X) z)) = 0 from funext fun _ ↦ map_zero xstar,
        eLpNorm_zero, ENNReal.toReal_zero]⟩⟩
variable {v : DiskWeight} {p : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
/-- Congruence of `IsWeakWeightedBergman` on `Metric.ball (0 : ℂ) 1`. -/
theorem congr {f g : ℂ → X} (hf : IsWeakWeightedBergman v p f) (heq : EqOn f g (ball (0 : ℂ) 1)) :
    IsWeakWeightedBergman v p g := by
  refine ⟨hf.1.congr heq.symm, fun xstar ↦ (hf.2.1 xstar).ae_eq
    (v.ae_mem_ball_areaMeasure.mono fun z hz ↦ congrArg xstar (heq hz)), ?_⟩
  obtain ⟨M, hM0, hM⟩ := hf.2.2; refine ⟨M, hM0, fun xstar hxstar ↦ ?_⟩
  rw [eLpNorm_congr_ae (v.ae_mem_ball_areaMeasure.mono fun z hz ↦ congrArg xstar (heq hz).symm)]
  exact hM xstar hxstar
/-- Closure of `IsWeakWeightedBergman` under addition. -/
theorem add {f g : ℂ → X} (hf : IsWeakWeightedBergman v p f) (hg : IsWeakWeightedBergman v p g) :
    IsWeakWeightedBergman v p (f + g) := by
  have hfun : ∀ xstar : StrongDual ℂ X,
      (fun z ↦ xstar ((f + g) z)) = (fun z ↦ xstar (f z)) + (fun z ↦ xstar (g z)) :=
    fun xstar ↦ funext fun z ↦ map_add xstar _ _
  refine ⟨hf.1.add hg.1, fun xstar ↦ hfun xstar ▸ (hf.2.1 xstar).add (hg.2.1 xstar), ?_⟩
  obtain ⟨M₁, hM₁, hb₁⟩ := hf.2.2; obtain ⟨M₂, hM₂, hb₂⟩ := hg.2.2
  let q : ℝ≥0∞ := ENNReal.ofReal p
  refine ⟨(ENNReal.LpAddConst q).toReal * (M₁ + M₂),
    mul_nonneg ENNReal.toReal_nonneg (add_nonneg hM₁ hM₂), fun xstar hxstar ↦ ?_⟩
  have h1 := (hf.2.1 xstar).eLpNorm_ne_top; have h2 := (hg.2.1 xstar).eLpNorm_ne_top
  rw [hfun xstar]
  calc (eLpNorm ((fun z ↦ xstar (f z)) + (fun z ↦ xstar (g z))) q v.areaMeasure).toReal
      ≤ (ENNReal.LpAddConst q * (eLpNorm (fun z ↦ xstar (f z)) q v.areaMeasure +
          eLpNorm (fun z ↦ xstar (g z)) q v.areaMeasure)).toReal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top q).ne (ENNReal.add_ne_top.mpr ⟨h1, h2⟩))
        (eLpNorm_add_le' q)
    _ = (ENNReal.LpAddConst q).toReal * ((eLpNorm (fun z ↦ xstar (f z)) q v.areaMeasure).toReal +
          (eLpNorm (fun z ↦ xstar (g z)) q v.areaMeasure).toReal) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_add h1 h2]
    _ ≤ (ENNReal.LpAddConst q).toReal * (M₁ + M₂) := mul_le_mul_of_nonneg_left
        (add_le_add (hb₁ xstar hxstar) (hb₂ xstar hxstar)) ENNReal.toReal_nonneg
/-- Closure of `IsWeakWeightedBergman` under negation. -/
theorem neg {f : ℂ → X} (hf : IsWeakWeightedBergman v p f) : IsWeakWeightedBergman v p (-f) := by
  have hfun : ∀ xstar : StrongDual ℂ X, (fun z ↦ xstar ((-f) z)) = -(fun z ↦ xstar (f z)) :=
    fun xstar ↦ funext fun z ↦ map_neg xstar _
  obtain ⟨M, hM0, hM⟩ := hf.2.2
  exact ⟨hf.1.neg, fun xstar ↦ hfun xstar ▸ (hf.2.1 xstar).neg,
    ⟨M, hM0, fun xstar hxstar ↦ by rw [hfun xstar, eLpNorm_neg]; exact hM xstar hxstar⟩⟩
/-- Closure of `IsWeakWeightedBergman` under complex scalar multiplication. -/
theorem smul (c : ℂ) {f : ℂ → X} (hf : IsWeakWeightedBergman v p f) :
    IsWeakWeightedBergman v p (c • f) := by
  have hfun : ∀ xstar : StrongDual ℂ X,
      (fun z ↦ xstar ((c • f) z)) = c • (fun z ↦ xstar (f z)) :=
    fun xstar ↦ funext fun z ↦ map_smul xstar c _
  obtain ⟨M, hM0, hM⟩ := hf.2.2
  refine ⟨hf.1.const_smul c, fun xstar ↦ hfun xstar ▸ (hf.2.1 xstar).const_smul c,
    ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM0, fun xstar hxstar ↦ ?_⟩⟩
  rw [hfun xstar, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
  exact mul_le_mul_of_nonneg_left (hM xstar hxstar) (norm_nonneg c)
end IsWeakWeightedBergman

/-- The weak vector-valued weighted Bergman space $wA_v^p(X)$ of holomorphic functions
$f : \mathbb{D} \to X$ (normalized to `0` outside the disc) such that $x^* \circ f \in A_v^p$
for all $x^* \in X^*$ with $\sup_{\|x^*\| \le 1} \|x^* \circ f\|_{A_v^p} < \infty$. -/
structure WeakWeightedBergmanSpace (v : DiskWeight) (p : ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The underlying function `ℂ → X`, normalized to vanish outside `Metric.ball (0 : ℂ) 1`. -/
  toFun : ℂ → X
  /-- Weak weighted Bergman condition on `Metric.ball (0 : ℂ) 1`. -/
  isWeakWeightedBergman' : IsWeakWeightedBergman v p toFun
  /-- Normalization to `0` outside `Metric.ball (0 : ℂ) 1`. -/
  eq_zero_of_notMem' : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → toFun z = 0

namespace WeakWeightedBergmanSpace

section BasicAPI

variable {v : DiskWeight} {p : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- `FunLike` viewing `WeakWeightedBergmanSpace v p X` as a function `ℂ → X`. -/
instance instFunLike : FunLike (WeakWeightedBergmanSpace v p X) ℂ X where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

@[simp, grind =] theorem coe_mk (f : ℂ → X) (hw : IsWeakWeightedBergman v p f)
    (h0 : ∀ ⦃z : ℂ⦄, z ∉ ball (0 : ℂ) 1 → f z = 0) (z : ℂ) :
    (⟨f, hw, h0⟩ : WeakWeightedBergmanSpace v p X) z = f z := rfl
/-- Every element of `WeakWeightedBergmanSpace v p X` satisfies
`Papers.arxiv_1211_6399.IsWeakWeightedBergman`. -/
theorem isWeakWeightedBergman (f : WeakWeightedBergmanSpace v p X) :
    IsWeakWeightedBergman v p f := f.isWeakWeightedBergman'
/-- Holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn (f : WeakWeightedBergmanSpace v p X) :
    DifferentiableOn ℂ f (ball (0 : ℂ) 1) := f.isWeakWeightedBergman.1
/-- Continuity on `Metric.ball (0 : ℂ) 1`. -/
theorem continuousOn (f : WeakWeightedBergmanSpace v p X) : ContinuousOn f (ball (0 : ℂ) 1) :=
  f.differentiableOn.continuousOn
/-- Membership of `z ↦ xstar (f z)` in `MemLp _ (ENNReal.ofReal p) v.areaMeasure`. -/
theorem memLp_dual (f : WeakWeightedBergmanSpace v p X) (xstar : StrongDual ℂ X) :
    MemLp (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure :=
  f.isWeakWeightedBergman.2.1 xstar
@[simp, grind =] theorem apply_of_notMem (f : WeakWeightedBergmanSpace v p X) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : f z = 0 := f.eq_zero_of_notMem' hz
@[ext] theorem ext {f g : WeakWeightedBergmanSpace v p X}
    (h : ∀ z ∈ ball (0 : ℂ) 1, f z = g z) : f = g := by
  refine DFunLike.ext f g fun z ↦ ?_
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact h z hz
  · rw [f.apply_of_notMem hz, g.apply_of_notMem hz]
/-- Construct an element of `WeakWeightedBergmanSpace v p X` from a holomorphic function on
`Metric.ball (0 : ℂ) 1` whose dual compositions are uniformly `L^p(v dA)`-bounded on the dual
unit ball, extending it by `0` outside. -/
def mkOfDifferentiableOn (v : DiskWeight) (p : ℝ) (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : ∀ xstar : StrongDual ℂ X, MemLp (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 →
      (eLpNorm (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure).toReal ≤ M) :
    WeakWeightedBergmanSpace v p X where
  toFun := (ball (0 : ℂ) 1).indicator f
  isWeakWeightedBergman' :=
    IsWeakWeightedBergman.congr ⟨hf, hm, hbdd⟩ fun _ hz ↦ (indicator_of_mem hz f).symm
  eq_zero_of_notMem' _ hz := indicator_of_notMem hz f
/-- Definitional expansion of `WeakWeightedBergmanSpace.mkOfDifferentiableOn`. -/
theorem mkOfDifferentiableOn_def (v : DiskWeight) (p : ℝ) (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : ∀ xstar : StrongDual ℂ X, MemLp (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 →
      (eLpNorm (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure).toReal ≤ M) (z : ℂ) :
    mkOfDifferentiableOn v p f hf hm hbdd z = (ball (0 : ℂ) 1).indicator f z := rfl
@[simp, grind =] theorem mkOfDifferentiableOn_apply_of_mem (v : DiskWeight) (p : ℝ) (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : ∀ xstar : StrongDual ℂ X, MemLp (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 →
      (eLpNorm (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure).toReal ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn v p f hf hm hbdd z = f z := indicator_of_mem hz f
@[grind =] theorem mkOfDifferentiableOn_apply_of_notMem (v : DiskWeight) (p : ℝ) (f : ℂ → X)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hm : ∀ xstar : StrongDual ℂ X, MemLp (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 →
      (eLpNorm (fun z ↦ xstar (f z)) (ENNReal.ofReal p) v.areaMeasure).toReal ≤ M)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    mkOfDifferentiableOn v p f hf hm hbdd z = 0 := indicator_of_notMem hz f

/-- Zero element of `WeakWeightedBergmanSpace v p X`. -/
instance instZero : Zero (WeakWeightedBergmanSpace v p X) where
  zero := ⟨0, IsWeakWeightedBergman.zero v p X, fun _ _ ↦ rfl⟩
/-- Pointwise addition on `WeakWeightedBergmanSpace v p X`. -/
instance instAdd : Add (WeakWeightedBergmanSpace v p X) where
  add f g := ⟨f + g, f.isWeakWeightedBergman.add g.isWeakWeightedBergman,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩
/-- Pointwise negation on `WeakWeightedBergmanSpace v p X`. -/
instance instNeg : Neg (WeakWeightedBergmanSpace v p X) where
  neg f := ⟨-f, f.isWeakWeightedBergman.neg, fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩
/-- Pointwise subtraction on `WeakWeightedBergmanSpace v p X`. -/
instance instSub : Sub (WeakWeightedBergmanSpace v p X) where
  sub f g := ⟨f - g, by
    simpa [sub_eq_add_neg] using f.isWeakWeightedBergman.add g.isWeakWeightedBergman.neg,
    fun _ hz ↦ by simp [f.apply_of_notMem hz, g.apply_of_notMem hz]⟩
/-- Complex scalar multiplication on `WeakWeightedBergmanSpace v p X`. -/
instance instSMulComplex : SMul ℂ (WeakWeightedBergmanSpace v p X) where
  smul c f := ⟨c • (f : ℂ → X), f.isWeakWeightedBergman.smul c,
    fun _ hz ↦ by simp [f.apply_of_notMem hz]⟩
/-- Real scalar multiplication on `WeakWeightedBergmanSpace v p X`. -/
instance instSMulReal : SMul ℝ (WeakWeightedBergmanSpace v p X) where smul r f := (r : ℂ) • f
@[simp, grind =] theorem zero_apply (z : ℂ) : (0 : WeakWeightedBergmanSpace v p X) z = 0 := rfl
@[simp, grind =] theorem add_apply (f g : WeakWeightedBergmanSpace v p X) (z : ℂ) :
    (f + g) z = f z + g z := rfl
@[simp, grind =] theorem neg_apply (f : WeakWeightedBergmanSpace v p X) (z : ℂ) :
    (-f) z = -f z := rfl
@[simp, grind =] theorem sub_apply (f g : WeakWeightedBergmanSpace v p X) (z : ℂ) :
    (f - g) z = f z - g z := rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : WeakWeightedBergmanSpace v p X) (z : ℂ) :
    (c • f) z = c • f z := rfl
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : WeakWeightedBergmanSpace v p X) (z : ℂ) :
    (r • f) z = r • f z := rfl
/-- `AddCommGroup` structure on `WeakWeightedBergmanSpace v p X`. -/
instance instAddCommGroup : AddCommGroup (WeakWeightedBergmanSpace v p X) where
  add_assoc _ _ _ := by ext z _; simp [add_assoc]
  zero_add _ := by ext z _; simp
  add_zero _ := by ext z _; simp
  add_comm _ _ := by ext z _; simp [add_comm]
  neg_add_cancel _ := by ext z _; simp
  sub_eq_add_neg _ _ := by ext z _; simp [sub_eq_add_neg]
  nsmul := nsmulRec; zsmul := zsmulRec
/-- Complex `Module` structure on `WeakWeightedBergmanSpace v p X`. -/
instance instModuleComplex : Module ℂ (WeakWeightedBergmanSpace v p X) :=
  DFunLike.coe_injective.module ℂ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
/-- Real `Module` structure on `WeakWeightedBergmanSpace v p X`. -/
instance instModuleReal : Module ℝ (WeakWeightedBergmanSpace v p X) :=
  DFunLike.coe_injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
/-- Scalar tower `ℝ → ℂ → WeakWeightedBergmanSpace v p X`. -/
instance instIsScalarTowerRealComplex :
    IsScalarTower ℝ ℂ (WeakWeightedBergmanSpace v p X) where
  smul_assoc r c f := by
    ext z _; simp only [smul_apply, real_smul_apply]; exact smul_assoc r c (f z)
/-- Composition of `f : WeakWeightedBergmanSpace v p X` with `xstar : StrongDual ℂ X`,
landing in `WeightedBergmanSpace v p ℂ`. -/
def scalarComp (f : WeakWeightedBergmanSpace v p X) (xstar : StrongDual ℂ X) :
    WeightedBergmanSpace v p ℂ where
  toFun z := xstar (f z)
  differentiableOn' := xstar.differentiable.comp_differentiableOn f.differentiableOn
  memLp' := f.memLp_dual xstar
  eq_zero_of_notMem' z hz := by rw [f.apply_of_notMem hz, map_zero]
@[simp, grind =] theorem scalarComp_apply (f : WeakWeightedBergmanSpace v p X)
    (xstar : StrongDual ℂ X) (z : ℂ) : f.scalarComp xstar z = xstar (f z) := rfl
/-- Evaluation of `f.scalarComp xstar` on `Metric.ball (0 : ℂ) 1`. -/
theorem scalarComp_apply_of_mem (f : WeakWeightedBergmanSpace v p X) (xstar : StrongDual ℂ X)
    {z : ℂ} (_hz : z ∈ ball (0 : ℂ) 1) : f.scalarComp xstar z = xstar (f z) := rfl
/-- Additivity of `scalarComp` in the Bergman function. -/
theorem scalarComp_add (f g : WeakWeightedBergmanSpace v p X) (xstar : StrongDual ℂ X) :
    (f + g).scalarComp xstar = f.scalarComp xstar + g.scalarComp xstar := by ext z _; simp
/-- `ℂ`-homogeneity of `scalarComp` in the Bergman function. -/
theorem scalarComp_smul (c : ℂ) (f : WeakWeightedBergmanSpace v p X) (xstar : StrongDual ℂ X) :
    (c • f).scalarComp xstar = c • f.scalarComp xstar := by ext z _; simp
/-- The monomial scalar product `z ↦ (z ^ n) • x` in `WeakWeightedBergmanSpace v p X`. -/
def monomialSMul (v : DiskWeight) (p : ℝ) (n : ℕ) (x : X) : WeakWeightedBergmanSpace v p X :=
  let hmeas : ∀ xstar : StrongDual ℂ X,
      AEStronglyMeasurable (fun z ↦ xstar ((z ^ n) • x)) v.areaMeasure := fun xstar ↦
    (xstar.continuous.comp ((continuous_pow n).smul continuous_const)).aestronglyMeasurable
  mkOfDifferentiableOn v p (fun z ↦ (z ^ n) • x) ((differentiableOn_pow n).smul_const x)
    (fun xstar ↦ MemLp.of_bound (hmeas xstar) ‖xstar x‖
      (v.ae_mem_ball_areaMeasure.mono fun z hz ↦ by
        rw [map_smul, smul_eq_mul, norm_mul, norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)))
    (by
      rcases le_or_gt p 0 with hp | hp
      · exact ⟨0, le_rfl, fun xstar _ ↦ by
          rw [ENNReal.ofReal_eq_zero.mpr hp, eLpNorm_exponent_zero (hmeas xstar),
            ENNReal.toReal_zero]⟩
      · refine ⟨‖x‖ * (v.areaMeasure.real Set.univ) ^ (1 / p),
          mul_nonneg (norm_nonneg x) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
          fun xstar hxstar ↦ ?_⟩
        have hbd := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) (hmeas xstar) (C := ‖x‖)
          (v.ae_mem_ball_areaMeasure.mono fun z hz ↦ by
            rw [map_smul, smul_eq_mul, norm_mul, norm_pow]
            exact (mul_le_mul (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
              (xstar.le_opNorm x) (norm_nonneg _) zero_le_one).trans
              ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxstar (norm_nonneg x))
                zero_le_one).trans_eq ((one_mul _).trans (one_mul _))))
        refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (by positivity) (measure_ne_top _ _)) ENNReal.ofReal_ne_top) hbd).trans_eq ?_
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hp.le,
          ENNReal.toReal_ofReal (norm_nonneg x), Measure.real, one_div, mul_comm])
/-- Definitional expansion of `WeakWeightedBergmanSpace.monomialSMul`. -/
theorem monomialSMul_def (v : DiskWeight) (p : ℝ) (n : ℕ) (x : X) (z : ℂ) :
    monomialSMul v p n x z = (ball (0 : ℂ) 1).indicator (fun w ↦ (w ^ n) • x) z := rfl
@[simp, grind =] theorem monomialSMul_apply_of_mem (v : DiskWeight) (p : ℝ) (n : ℕ) (x : X)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : monomialSMul v p n x z = (z ^ n) • x := by
  rw [monomialSMul_def, indicator_of_mem hz]
@[grind =] theorem monomialSMul_apply_of_notMem (v : DiskWeight) (p : ℝ) (n : ℕ) (x : X)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) : monomialSMul v p n x z = 0 := by
  rw [monomialSMul_def, indicator_of_notMem hz]
/-- When `X` is nontrivial, `WeakWeightedBergmanSpace v p X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (WeakWeightedBergmanSpace v p X) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨⟨monomialSMul v p 0 x, 0, fun h ↦ hx
    (by simpa [mem_ball_self zero_lt_one] using DFunLike.congr_fun h 0)⟩⟩
end BasicAPI

section NormedStructure
variable {v : DiskWeight} {p : ℝ} [Fact (1 ≤ p)] {X : Type*} [NormedAddCommGroup X]
  [NormedSpace ℂ X]
/-- The weak weighted Bergman norm
`‖f‖ = ⨆ xstar : {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1}, ‖f.scalarComp xstar.1‖`. -/
instance instNorm : Norm (WeakWeightedBergmanSpace v p X) where
  norm f := ⨆ xstar : {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1}, ‖f.scalarComp xstar.1‖
/-- Definitional expansion of the norm on `WeakWeightedBergmanSpace v p X`. -/
theorem norm_def (f : WeakWeightedBergmanSpace v p X) :
    ‖f‖ = ⨆ xstar : {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1}, ‖f.scalarComp xstar.1‖ := rfl
private lemma bddAbove_norm_scalarComp (f : WeakWeightedBergmanSpace v p X) :
    BddAbove (Set.range fun xstar : {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1} ↦
      ‖f.scalarComp xstar.1‖) := by
  obtain ⟨M, _, hM⟩ := f.isWeakWeightedBergman.2.2; refine ⟨M, ?_⟩
  rintro _ ⟨⟨xstar, hxstar⟩, rfl⟩
  dsimp only; rw [WeightedBergmanSpace.norm_eq_eLpNorm]; exact hM xstar hxstar
/-- Bound `‖f.scalarComp xstar‖ ≤ ‖f‖` for every dual functional `xstar` with `‖xstar‖ ≤ 1`. -/
theorem norm_scalarComp_le_of_norm_le_one (f : WeakWeightedBergmanSpace v p X)
    {xstar : StrongDual ℂ X} (hxstar : ‖xstar‖ ≤ 1) : ‖f.scalarComp xstar‖ ≤ ‖f‖ :=
  le_ciSup (bddAbove_norm_scalarComp f) ⟨xstar, hxstar⟩
/-- Upper bound `‖f‖ ≤ C` from `‖f.scalarComp xstar‖ ≤ C` for all `‖xstar‖ ≤ 1`. -/
theorem norm_le_of_forall_scalarComp_le (f : WeakWeightedBergmanSpace v p X) {C : ℝ}
    (h : ∀ xstar : StrongDual ℂ X, ‖xstar‖ ≤ 1 → ‖f.scalarComp xstar‖ ≤ C) : ‖f‖ ≤ C := by
  have : Nonempty {xstar : StrongDual ℂ X // ‖xstar‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  exact ciSup_le fun xstar ↦ h xstar.1 xstar.2

/-- The `NormedSpace.Core` witness on `WeakWeightedBergmanSpace v p X` for `1 ≤ p`. -/
theorem normedCore : NormedSpace.Core ℂ (WeakWeightedBergmanSpace v p X) where
  norm_nonneg f := (norm_nonneg (f.scalarComp (0 : StrongDual ℂ X))).trans
    (norm_scalarComp_le_of_norm_le_one f (by simp))
  norm_eq_zero_iff f := ⟨fun hf ↦ ext fun z hz ↦ by
    obtain ⟨xstar, hxstar_norm, hxstar_val⟩ := exists_dual_vector'' ℂ (f z)
    have hsc_zero : f.scalarComp xstar = 0 := norm_eq_zero.mp (le_antisymm
      ((norm_scalarComp_le_of_norm_le_one f hxstar_norm).trans_eq hf) (norm_nonneg _))
    exact norm_eq_zero.mp (by simpa [hxstar_val] using DFunLike.congr_fun hsc_zero z),
    fun hf ↦ hf ▸ le_antisymm (norm_le_of_forall_scalarComp_le 0 fun xstar _ ↦ by
      rw [show (0 : WeakWeightedBergmanSpace v p X).scalarComp xstar = 0 by ext z _; simp,
        norm_zero]) ((norm_nonneg ((0 : WeakWeightedBergmanSpace v p X).scalarComp 0)).trans
      (norm_scalarComp_le_of_norm_le_one 0 (by simp)))⟩
  norm_smul c f := by
    have hle : ∀ (a : ℂ) (g : WeakWeightedBergmanSpace v p X), ‖a • g‖ ≤ ‖a‖ * ‖g‖ :=
      fun a g ↦ norm_le_of_forall_scalarComp_le (a • g) fun xstar hxstar ↦ by
        rw [scalarComp_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (g.norm_scalarComp_le_of_norm_le_one hxstar) (norm_nonneg a)
    refine le_antisymm (hle c f) ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp only [norm_zero, zero_mul]
      exact (norm_nonneg ((0 • f).scalarComp 0)).trans
        (norm_scalarComp_le_of_norm_le_one (0 • f) (xstar := 0) (by simp))
    · have hinv := mul_le_mul_of_nonneg_left (hle c⁻¹ (c • f)) (norm_nonneg c)
      rwa [inv_smul_smul₀ hc, norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc),
        one_mul] at hinv
  norm_triangle f g := norm_le_of_forall_scalarComp_le (f + g) fun xstar hxstar ↦ by
    rw [scalarComp_add]
    exact (norm_add_le _ _).trans (add_le_add (f.norm_scalarComp_le_of_norm_le_one hxstar)
      (g.norm_scalarComp_le_of_norm_le_one hxstar))
/-- `NormedAddCommGroup` structure on `WeakWeightedBergmanSpace v p X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (WeakWeightedBergmanSpace v p X) :=
  NormedAddCommGroup.ofCore normedCore
/-- Complex `NormedSpace` structure on `WeakWeightedBergmanSpace v p X`. -/
instance instNormedSpaceComplex : NormedSpace ℂ (WeakWeightedBergmanSpace v p X) :=
  NormedSpace.ofCore normedCore
/-- Real `NormedSpace` structure on `WeakWeightedBergmanSpace v p X`. -/
instance instNormedSpaceReal : NormedSpace ℝ (WeakWeightedBergmanSpace v p X) :=
  NormedSpace.restrictScalars ℝ ℂ (WeakWeightedBergmanSpace v p X)
/-- General dual-composition bound `‖f.scalarComp xstar‖ ≤ ‖xstar‖ * ‖f‖`. -/
theorem norm_scalarComp_le (f : WeakWeightedBergmanSpace v p X) (xstar : StrongDual ℂ X) :
    ‖f.scalarComp xstar‖ ≤ ‖xstar‖ * ‖f‖ := by
  by_cases hx : xstar = 0
  · subst hx
    rw [show f.scalarComp 0 = 0 by ext z _; simp, norm_zero, norm_zero, zero_mul]
  · have hx_pos : 0 < ‖xstar‖ := norm_pos_iff.mpr hx
    let ystar : StrongDual ℂ X := (‖xstar‖⁻¹ : ℝ) • xstar
    have hystar : ‖ystar‖ ≤ 1 := by
      dsimp only [ystar]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have hcomp : f.scalarComp xstar = ‖xstar‖ • f.scalarComp ystar := by
      ext z _; change xstar (f z) = ‖xstar‖ • (‖xstar‖⁻¹ • xstar) (f z)
      rw [_root_.smul_apply, smul_inv_smul₀ hx_pos.ne']
    rw [hcomp, norm_smul, Real.norm_of_nonneg hx_pos.le]
    exact mul_le_mul_of_nonneg_left (f.norm_scalarComp_le_of_norm_le_one hystar) hx_pos.le
/-- **Sharp weak interior point-evaluation bound when $v = |\mu|$**:
`‖f z‖ ^ p ≤ ((1 - ‖z‖ ^ 2) ^ 2 * v z)⁻¹ * ‖f‖ ^ p`. -/
theorem norm_eval_le_of_hasAnalyticModulus (f : WeakWeightedBergmanSpace v p X)
    {μ : ℂ → ℂ} (hv : HasAnalyticModulus v μ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ^ p ≤ ((1 - ‖z‖ ^ 2) ^ 2 * v z)⁻¹ * ‖f‖ ^ p := by
  have hp0 : 0 < p := p_pos_of_fact (p := p); have hv_pos : 0 < v z := v.pos hz
  have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  obtain ⟨xstar, hxstar_norm, hxstar_val⟩ := exists_dual_vector'' ℂ (f z)
  have hsc := (f.scalarComp xstar).norm_eval_le_of_hasAnalyticModulus hv hz
  rw [scalarComp_apply, hxstar_val, norm_algebraMap', norm_norm] at hsc
  have hpow := Real.rpow_le_rpow (norm_nonneg (f z)) (hsc.trans (mul_le_mul_of_nonneg_left
    (f.norm_scalarComp_le_of_norm_le_one hxstar_norm) (mul_nonneg
      (Real.rpow_nonneg h1z_pos.le (-(2 / p))) (Real.rpow_nonneg hv_pos.le (-(1 / p)))))) hp0.le
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg h1z_pos.le (-(2 / p)))
      (Real.rpow_nonneg hv_pos.le (-(1 / p)))) (norm_nonneg f),
    Real.mul_rpow (Real.rpow_nonneg h1z_pos.le (-(2 / p))) (Real.rpow_nonneg hv_pos.le (-(1 / p))),
    ← Real.rpow_mul h1z_pos.le, ← Real.rpow_mul hv_pos.le,
    show (-(2 / p)) * p = (-2 : ℝ) by field_simp [hp0.ne'],
    show (-(1 / p)) * p = (-1 : ℝ) by field_simp [hp0.ne'], Real.rpow_neg h1z_pos.le,
    Real.rpow_neg_one, show (1 - ‖z‖ ^ 2) ^ (2 : ℝ) = (1 - ‖z‖ ^ 2) ^ (2 : ℕ) by norm_cast,
    ← mul_inv] at hpow
  exact hpow
end NormedStructure

section ConstantAnalyticRoot
variable {v : DiskWeight} {μ : ℂ → ℂ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
/-- Membership in `MemLp` for `z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 (-(1/p)) z • x)`. -/
theorem memLp_analyticPowerRoot_smul_dual (hv : HasAnalyticModulus v μ) (p : ℝ) [Fact (1 ≤ p)]
    (x : X) (xstar : StrongDual ℂ X) :
    MemLp (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x))
      (ENNReal.ofReal p) v.areaMeasure := by
  have hp0 : 0 < p := p_pos_of_fact (p := p)
  have hcont : ContinuousOn (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1
      ((-(1 / p) : ℝ) : ℂ) z • x)) (ball (0 : ℂ) 1) := xstar.continuous.comp_continuousOn
    ((differentiableOn_analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ)).smul_const
      x).continuousOn
  refine (integrable_norm_rpow_iff (aestronglyMeasurable_areaMeasure_of_continuousOn hcont)
    (ofReal_p_ne_zero_of_fact (p := p)) ENNReal.ofReal_ne_top).mp ?_
  rw [ENNReal.toReal_ofReal hp0.le]; apply v.integrable_areaMeasure_real_iff.mpr
  refine (integrable_const (‖xstar x‖ ^ p)).congr (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  dsimp only; rw [xstar.map_smul, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg _)
    (norm_nonneg _), hv.norm_analyticPowerRoot_neg_one_div_rpow hp0 hz, mul_assoc,
    mul_comm (‖xstar x‖ ^ p), ← mul_assoc, inv_mul_cancel₀ (v.pos hz).ne', one_mul]
/-- Exact $L^p(v\,\mathrm{d}A)$ norm of `z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 (-(1/p)) z • x)`.
-/
theorem eLpNorm_analyticPowerRoot_smul_dual (hv : HasAnalyticModulus v μ) (p : ℝ) [Fact (1 ≤ p)]
    (x : X) (xstar : StrongDual ℂ X) :
    (eLpNorm (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x))
      (ENNReal.ofReal p) v.areaMeasure).toReal = ‖xstar x‖ := by
  have hp0 : 0 < p := p_pos_of_fact (p := p)
  let sc : WeightedBergmanSpace v p ℂ := WeightedBergmanSpace.mkOfDifferentiableOn v p
    (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x))
    (xstar.differentiable.comp_differentiableOn
      ((differentiableOn_analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ)).smul_const x))
    (memLp_analyticPowerRoot_smul_dual hv p x xstar)
  rw [show (eLpNorm (fun z ↦ xstar (analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x))
      (ENNReal.ofReal p) v.areaMeasure).toReal = ‖sc‖ by
    rw [WeightedBergmanSpace.norm_eq_eLpNorm]; congr 1
    refine eLpNorm_congr_ae (v.ae_mem_ball_areaMeasure.mono fun z hz ↦ ?_)
    dsimp only [sc]; rw [WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz]]
  refine Real.rpow_left_injOn hp0.ne' (norm_nonneg _) (norm_nonneg _) ?_
  dsimp only; rw [sc.norm_rpow_eq_integral_diskAreaMeasure, show ∫ z, ‖sc z‖ ^ p * v z
      ∂diskAreaMeasure = ∫ _z, ‖xstar x‖ ^ p ∂diskAreaMeasure from
    integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      dsimp only [sc]; rw [WeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hz,
        xstar.map_smul, smul_eq_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        hv.norm_analyticPowerRoot_neg_one_div_rpow hp0 hz, mul_assoc, mul_comm (‖xstar x‖ ^ p),
        ← mul_assoc, inv_mul_cancel₀ (v.pos hz).ne', one_mul])]
  simp
/-- The weighted constant-vector test function $z \mapsto \mu(z)^{-1/p} \cdot x$ in
`WeakWeightedBergmanSpace v p X`, normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
def analyticRootSmul (hv : HasAnalyticModulus v μ) (p : ℝ) [Fact (1 ≤ p)] (x : X) :
    WeakWeightedBergmanSpace v p X :=
  mkOfDifferentiableOn v p (fun z ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x)
    ((differentiableOn_analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ)).smul_const x)
    (memLp_analyticPowerRoot_smul_dual hv p x) ⟨‖x‖, norm_nonneg x, fun xstar hxstar ↦ by
      rw [eLpNorm_analyticPowerRoot_smul_dual hv p x xstar]
      exact (xstar.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hxstar (norm_nonneg x)).trans_eq
        (one_mul _))⟩
/-- Definitional expansion of `WeakWeightedBergmanSpace.analyticRootSmul`. -/
theorem analyticRootSmul_def (hv : HasAnalyticModulus v μ) (p : ℝ) [Fact (1 ≤ p)] (x : X)
    (z : ℂ) : analyticRootSmul hv p x z = (ball (0 : ℂ) 1).indicator
      (fun w ↦ analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) w • x) z := rfl
@[simp, grind =] theorem analyticRootSmul_apply_of_mem (hv : HasAnalyticModulus v μ) (p : ℝ)
    [Fact (1 ≤ p)] (x : X) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticRootSmul hv p x z = analyticPowerRoot hv.1 hv.2.1 ((-(1 / p) : ℝ) : ℂ) z • x := by
  rw [analyticRootSmul_def, indicator_of_mem hz]
@[grind =] theorem analyticRootSmul_apply_of_notMem (hv : HasAnalyticModulus v μ) (p : ℝ)
    [Fact (1 ≤ p)] (x : X) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    analyticRootSmul hv p x z = 0 := by rw [analyticRootSmul_def, indicator_of_notMem hz]
private lemma norm_scalarComp_analyticRootSmul (hv : HasAnalyticModulus v μ) (p : ℝ) [Fact (1 ≤ p)]
    (x : X) (xstar : StrongDual ℂ X) :
    ‖(analyticRootSmul hv p x).scalarComp xstar‖ = ‖xstar x‖ := by
  rw [WeightedBergmanSpace.norm_eq_eLpNorm, ← eLpNorm_analyticPowerRoot_smul_dual hv p x xstar]
  congr 1; refine eLpNorm_congr_ae (v.ae_mem_ball_areaMeasure.mono fun z hz ↦ ?_)
  dsimp only; rw [scalarComp_apply, analyticRootSmul_apply_of_mem hv p x hz]
/-- Upper norm bound `‖analyticRootSmul hv p x‖ ≤ ‖x‖`. -/
theorem norm_analyticRootSmul_le (hv : HasAnalyticModulus v μ) (p : ℝ) [Fact (1 ≤ p)] (x : X) :
    ‖analyticRootSmul hv p x‖ ≤ ‖x‖ :=
  norm_le_of_forall_scalarComp_le _ fun xstar hxstar ↦ by
    rw [norm_scalarComp_analyticRootSmul]
    exact (xstar.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hxstar (norm_nonneg x)).trans_eq
      (one_mul _))
/-- Exact weak weighted Bergman norm of `analyticRootSmul hv p x`:
`‖analyticRootSmul hv p x‖ = ‖x‖`. -/
theorem norm_analyticRootSmul (hv : HasAnalyticModulus v μ) (p : ℝ) [Fact (1 ≤ p)] (x : X) :
    ‖analyticRootSmul hv p x‖ = ‖x‖ := by
  refine le_antisymm (norm_analyticRootSmul_le hv p x) ?_
  obtain ⟨xstar, hxstar_norm, hxstar_val⟩ := exists_dual_vector'' ℂ x
  calc ‖x‖ = ‖xstar x‖ := by rw [hxstar_val, norm_algebraMap', norm_norm]
    _ = ‖(analyticRootSmul hv p x).scalarComp xstar‖ :=
      (norm_scalarComp_analyticRootSmul hv p x xstar).symm
    _ ≤ ‖analyticRootSmul hv p x‖ := norm_scalarComp_le_of_norm_le_one _ hxstar_norm
end ConstantAnalyticRoot
end WeakWeightedBergmanSpace
end Papers.arxiv_1211_6399
end
