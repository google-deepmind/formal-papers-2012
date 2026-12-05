module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The `ax + b` Group and Left Haar Measure `(da db) / a²`

Structural and measure-theoretic foundation for the affine `ax + b` group used in Section 2.3
(`\label{sec:inverse-covar-transf}`, lines 287–301) and Section 3 (`\label{ex:ax+b-appear}`) of
Vladimir V. Kisil, *Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`):
the multiplicative group `PosReal` of positive dilations `(0, ∞)`, the affine group `AxPlusB`,
its semidirect product isomorphism `Multiplicative ℝ ⋊[axAct] PosReal`, and the left Haar
measure `(da db) / a²`.

## Main declarations

* `Papers.«arxiv-1201.1749».CovariantTransform.PosReal`: multiplicative group `(0, ∞)` as a
  locally compact second-countable Borel topological group, with pulled-back Lebesgue measure
  `PosReal.posRealVolume`.
* `Papers.«arxiv-1201.1749».CovariantTransform.axAct`,
  `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB`,
  `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.semidirectMulEquiv`: the `ax + b` group
  and its semidirect product isomorphism `Multiplicative ℝ ⋊[axAct] PosReal`.
* `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.axPlusBBaseMeasure`,
  `Papers.«arxiv-1201.1749».CovariantTransform.AxPlusB.axPlusBHaarMeasure`: product Lebesgue
  measure and left Haar measure `(da db) / a²` on `AxPlusB`.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:inverse-covar-transf}`,
  `arXiv:1201.1749v1`): left Haar measure `(da db) / a²` (Eq. `\label{eq:haar-pairing}`, lines
  291–301) and Section 3 `\label{ex:ax+b-appear}`.

## Formalization notes

None (see `Papers/arxiv-1201.1749/AxPlusBPairing.lean` for Eq. `\label{eq:hardy-pairing}`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1201_1749.CovariantTransform

/-! ### 1. Positive real numbers `(0, ∞)` as a locally compact Borel group -/

/-- Strictly positive real numbers `(0, ∞)` under multiplication. -/
@[ext] structure PosReal where
  /-- The underlying real number. -/
  val : ℝ
  /-- Proof of strict positivity. -/
  pos : 0 < val

namespace PosReal

/-- Coercion from `PosReal` to `ℝ`. -/
instance instCoeOutReal : CoeOut PosReal ℝ := ⟨PosReal.val⟩

/-- Equivalence `PosReal ≃ {a : ℝ // 0 < a}`. -/
def equivSubtype : PosReal ≃ {a : ℝ // 0 < a} where
  toFun a := ⟨a.val, a.pos⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivSubtype_apply_val (a : PosReal) : (equivSubtype a).1 = a.val := rfl

@[simp, grind =]
theorem equivSubtype_symm_apply_val (a : {a : ℝ // 0 < a}) : (equivSubtype.symm a).val = a.1 := rfl

noncomputable instance instOne : One PosReal := ⟨⟨1, one_pos⟩⟩
noncomputable instance instMul : Mul PosReal :=
  ⟨fun a b ↦ ⟨a.val * b.val, mul_pos a.pos b.pos⟩⟩
noncomputable instance instInv : Inv PosReal := ⟨fun a ↦ ⟨a.val⁻¹, inv_pos.mpr a.pos⟩⟩
noncomputable instance instDiv : Div PosReal :=
  ⟨fun a b ↦ ⟨a.val / b.val, div_pos a.pos b.pos⟩⟩
noncomputable instance instInhabited : Inhabited PosReal := ⟨1⟩

@[simp, grind =] theorem val_one : (1 : PosReal).val = 1 := rfl
@[simp, grind =] theorem val_mul (a b : PosReal) : (a * b).val = a.val * b.val := rfl
@[simp, grind =] theorem val_inv (a : PosReal) : (a⁻¹).val = a.val⁻¹ := rfl
@[simp, grind =] theorem val_div (a b : PosReal) : (a / b).val = a.val / b.val := rfl

/-- Multiplicative commutative group structure on `PosReal`. -/
noncomputable instance instCommGroup : CommGroup PosReal where
  mul_assoc a b c := PosReal.ext (mul_assoc a.val b.val c.val)
  one_mul a := PosReal.ext (one_mul a.val)
  mul_one a := PosReal.ext (mul_one a.val)
  inv_mul_cancel a := PosReal.ext (inv_mul_cancel₀ a.pos.ne')
  mul_comm a b := PosReal.ext (mul_comm a.val b.val)
  div_eq_mul_inv a b := PosReal.ext (div_eq_mul_inv a.val b.val)

/-- Subspace topology on `PosReal` induced by `PosReal.val : PosReal → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace PosReal :=
  TopologicalSpace.induced PosReal.val inferInstance

/-- Homeomorphism `PosReal ≃ₜ {a : ℝ // 0 < a}`. -/
def homeomorphSubtype : PosReal ≃ₜ {a : ℝ // 0 < a} where
  toEquiv := equivSubtype
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

/-- Continuity of `PosReal.val : PosReal → ℝ`. -/
@[fun_prop]
theorem continuous_val : Continuous PosReal.val := continuous_induced_dom

/-- `PosReal.val : PosReal → ℝ` is an open embedding onto `(0, ∞)`. -/
theorem isOpenEmbedding_val : Topology.IsOpenEmbedding PosReal.val :=
  (isOpen_Ioi.isOpenEmbedding_subtypeVal).comp homeomorphSubtype.isOpenEmbedding

/-- `PosReal` is locally compact as an open subspace of `ℝ`. -/
instance instLocallyCompactSpace : LocallyCompactSpace PosReal :=
  isOpenEmbedding_val.locallyCompactSpace

/-- `PosReal` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology PosReal :=
  homeomorphSubtype.isEmbedding.secondCountableTopology

/-- `PosReal` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space PosReal := homeomorphSubtype.isEmbedding.t2Space

/-- `PosReal` is a topological group under multiplication and inversion. -/
instance instIsTopologicalGroup : IsTopologicalGroup PosReal where
  continuous_mul := continuous_induced_rng.mpr
    ((continuous_val.comp continuous_fst).mul (continuous_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.mpr (continuous_val.inv₀ fun a ↦ a.pos.ne')

/-- Borel measurable space structure on `PosReal`. -/
instance instMeasurableSpace : MeasurableSpace PosReal := borel PosReal
instance instBorelSpace : BorelSpace PosReal := ⟨rfl⟩

/-- Measurability of `PosReal.val : PosReal → ℝ`. -/
@[fun_prop]
theorem measurable_val : Measurable PosReal.val := continuous_val.measurable

/-- `PosReal.val` is a measurable embedding onto `Set.Ioi (0 : ℝ)`. -/
theorem measurableEmbedding_val : MeasurableEmbedding PosReal.val := by
  have he : (PosReal.val : PosReal → ℝ) = Subtype.val ∘ homeomorphSubtype.toMeasurableEquiv :=
    rfl
  rw [he]
  exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).comp
    homeomorphSubtype.toMeasurableEquiv.measurableEmbedding

/-- Standard Lebesgue measure pulled back to `PosReal = (0, ∞)`. -/
noncomputable def posRealVolume : Measure PosReal := Measure.comap PosReal.val volume

theorem posRealVolume_def : posRealVolume = Measure.comap PosReal.val (volume : Measure ℝ) := rfl

private theorem posRealVolume_apply (s : Set PosReal) :
    posRealVolume s = volume (PosReal.val '' s) := measurableEmbedding_val.comap_apply volume s

private theorem map_posRealVolume_eq_restrict :
    Measure.map PosReal.val posRealVolume = (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext s hs
  have hrange : Set.range PosReal.val = Set.Ioi (0 : ℝ) :=
    Set.ext fun x ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.pos, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [Measure.map_apply measurable_val hs, posRealVolume_apply, Measure.restrict_apply hs,
    Set.image_preimage_eq_inter_range, hrange]

/-- Integrating a function of `a.val` against `posRealVolume` equals integrating over `(0, ∞)`. -/
theorem integral_posRealVolume_eq_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ a : PosReal, f a.val ∂posRealVolume = ∫ a in Set.Ioi (0 : ℝ), f a := by
  rw [← map_posRealVolume_eq_restrict, (measurableEmbedding_val.integral_map f).symm]

/-- `posRealVolume` is `σ`-finite. -/
instance instSigmaFinitePosRealVolume : SigmaFinite posRealVolume := by
  refine ⟨⟨{
    set n := PosReal.val ⁻¹' Set.Icc (-(n : ℝ)) n
    set_mem _ := Set.mem_univ _
    finite n := by
      rw [posRealVolume_apply]
      exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt measure_Icc_lt_top
    spanning := by
      ext a; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Icc, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge a.val; exact ⟨n, by linarith [a.pos], hn⟩ }⟩⟩

private theorem map_mul_left_posRealVolume (a₀ : PosReal) :
    Measure.map (a₀ * ·) posRealVolume = ENNReal.ofReal a₀.val⁻¹ • posRealVolume := by
  ext s hs
  rw [Measure.map_apply (measurable_const_mul a₀) hs, smul_apply, smul_eq_mul,
    posRealVolume_apply, posRealVolume_apply]
  have him : PosReal.val '' ((a₀ * ·) ⁻¹' s) = (a₀.val * ·) ⁻¹' (PosReal.val '' s) := by
    ext x
    refine ⟨fun ⟨y, hy, h⟩ ↦ ⟨a₀ * y, hy, by rw [← h]; rfl⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    have hxy' : a₀.val * x = y.val := hxy.symm
    have hx : 0 < x := (mul_pos_iff_of_pos_left a₀.pos).mp (hxy' ▸ y.pos)
    have heq : a₀ * ⟨x, hx⟩ = y := PosReal.ext hxy'
    refine ⟨⟨x, hx⟩, ?_, rfl⟩; rw [Set.mem_preimage, heq]; exact hy
  rw [him, Real.volume_preimage_mul_left a₀.pos.ne', abs_of_pos (inv_pos.mpr a₀.pos)]

end PosReal

/-! ### 2. The `ax + b` group and its semidirect product structure -/

/-- Scaling action of `PosReal` on `Multiplicative ℝ` by `(a, b) ↦ a.val * b`. -/
noncomputable def axAct : PosReal →* MulAut (Multiplicative ℝ) where
  toFun a :=
    { toFun u := Multiplicative.ofAdd (a.val * Multiplicative.toAdd u)
      invFun u := Multiplicative.ofAdd (a.val⁻¹ * Multiplicative.toAdd u)
      left_inv u := by simp [a.pos.ne']
      right_inv u := by simp [a.pos.ne']
      map_mul' u v := by simp [mul_add] }
  map_one' := by ext u; simp
  map_mul' a₁ a₂ := by ext u; simp [mul_assoc]

@[simp, grind =]
theorem axAct_ofAdd (a : PosReal) (b : ℝ) :
    axAct a (Multiplicative.ofAdd b) = Multiplicative.ofAdd (a.val * b) := rfl

/-- The `ax + b` group `PosReal × ℝ` with `(a, b) * (a', b') = (a * a', a.val * b' + b)`. -/
@[ext] structure AxPlusB where
  /-- Positive scaling coordinate `a > 0`. -/
  fst : PosReal
  /-- Additive translation coordinate `b ∈ ℝ`. -/
  snd : ℝ

namespace AxPlusB

/-- Extensionality on `AxPlusB` using the underlying real coordinate `p.fst.val`. -/
theorem ext_val {p q : AxPlusB} (h₁ : p.fst.val = q.fst.val) (h₂ : p.snd = q.snd) : p = q :=
  AxPlusB.ext (PosReal.ext h₁) h₂

/-- Canonical bijection `AxPlusB ≃ PosReal × ℝ`. -/
def equivProd : AxPlusB ≃ PosReal × ℝ where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instTopologicalSpace : TopologicalSpace AxPlusB :=
  TopologicalSpace.induced equivProd inferInstance

/-- Canonical homeomorphism `AxPlusB ≃ₜ PosReal × ℝ`. -/
def homeomorphProd : AxPlusB ≃ₜ PosReal × ℝ where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem homeomorphProd_def :
    (homeomorphProd : AxPlusB → PosReal × ℝ) = fun p ↦ (p.fst, p.snd) := rfl

@[simp, grind =]
theorem homeomorphProd_apply (p : AxPlusB) : homeomorphProd p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem homeomorphProd_symm_apply (p : PosReal × ℝ) : homeomorphProd.symm p = ⟨p.1, p.2⟩ := rfl

instance instSecondCountableTopology : SecondCountableTopology AxPlusB :=
  homeomorphProd.isEmbedding.secondCountableTopology
instance instLocallyCompactSpace : LocallyCompactSpace AxPlusB :=
  homeomorphProd.isOpenEmbedding.locallyCompactSpace
instance instT2Space : T2Space AxPlusB := homeomorphProd.isEmbedding.t2Space
instance instMeasurableSpace : MeasurableSpace AxPlusB := borel AxPlusB
instance instBorelSpace : BorelSpace AxPlusB := ⟨rfl⟩

/-- Canonical measurable equivalence `AxPlusB ≃ᵐ PosReal × ℝ`. -/
noncomputable def measurableEquivProd : AxPlusB ≃ᵐ PosReal × ℝ :=
  homeomorphProd.toMeasurableEquiv

@[simp, grind =]
theorem measurableEquivProd_apply (p : AxPlusB) : measurableEquivProd p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem measurableEquivProd_symm_apply (p : PosReal × ℝ) :
    measurableEquivProd.symm p = ⟨p.1, p.2⟩ := rfl

noncomputable instance instOne : One AxPlusB := ⟨⟨1, 0⟩⟩
noncomputable instance instMul : Mul AxPlusB :=
  ⟨fun p q ↦ ⟨p.fst * q.fst, p.fst.val * q.snd + p.snd⟩⟩
noncomputable instance instInv : Inv AxPlusB := ⟨fun p ↦ ⟨p.fst⁻¹, -p.fst.val⁻¹ * p.snd⟩⟩
noncomputable instance instInhabited : Inhabited AxPlusB := ⟨1⟩

@[simp, grind =] theorem one_fst : (1 : AxPlusB).fst = 1 := rfl
@[simp, grind =] theorem one_fst_val : (1 : AxPlusB).fst.val = 1 := rfl
@[simp, grind =] theorem one_snd : (1 : AxPlusB).snd = 0 := rfl
@[simp, grind =] theorem mul_fst (p q : AxPlusB) : (p * q).fst = p.fst * q.fst := rfl
@[simp, grind =]
theorem mul_fst_val (p q : AxPlusB) : (p * q).fst.val = p.fst.val * q.fst.val := rfl
@[simp, grind =]
theorem mul_snd (p q : AxPlusB) : (p * q).snd = p.fst.val * q.snd + p.snd := rfl
@[simp, grind =] theorem inv_fst (p : AxPlusB) : (p⁻¹).fst = p.fst⁻¹ := rfl
@[simp, grind =] theorem inv_fst_val (p : AxPlusB) : (p⁻¹).fst.val = p.fst.val⁻¹ := rfl
@[simp, grind =] theorem inv_snd (p : AxPlusB) : (p⁻¹).snd = -p.fst.val⁻¹ * p.snd := rfl

/-- Group structure on `AxPlusB`. -/
noncomputable instance instGroup : Group AxPlusB where
  mul_assoc p q r := by
    apply ext_val
    · simp [mul_assoc]
    · change (p.fst.val * q.fst.val) * r.snd + (p.fst.val * q.snd + p.snd) =
        p.fst.val * (q.fst.val * r.snd + q.snd) + p.snd
      ring
  one_mul p := by apply ext_val <;> simp
  mul_one p := by apply ext_val <;> simp
  inv_mul_cancel p := by
    apply ext_val
    · simp
    · change p.fst.val⁻¹ * p.snd + -p.fst.val⁻¹ * p.snd = 0
      ring

/-- Topological-group structure on `AxPlusB`. -/
instance instIsTopologicalGroup : IsTopologicalGroup AxPlusB where
  continuous_mul := by
    rw [homeomorphProd.isInducing.continuous_iff]
    have hc1 : Continuous (fun pq : AxPlusB × AxPlusB ↦ pq.1.fst) :=
      continuous_fst.comp (homeomorphProd.continuous.comp continuous_fst)
    have hc2 : Continuous (fun pq : AxPlusB × AxPlusB ↦ pq.2.fst) :=
      continuous_fst.comp (homeomorphProd.continuous.comp continuous_snd)
    have hfst : Continuous (fun pq : AxPlusB × AxPlusB ↦ pq.1.fst * pq.2.fst) := hc1.mul hc2
    have hsnd : Continuous (fun pq : AxPlusB × AxPlusB ↦
        pq.1.fst.val * pq.2.snd + pq.1.snd) :=
      ((PosReal.continuous_val.comp hc1).mul
        (continuous_snd.comp (homeomorphProd.continuous.comp continuous_snd))).add
        (continuous_snd.comp (homeomorphProd.continuous.comp continuous_fst))
    exact Continuous.prodMk hfst hsnd
  continuous_inv := by
    rw [homeomorphProd.isInducing.continuous_iff]
    have hfst : Continuous (fun p : AxPlusB ↦ p.fst⁻¹) :=
      (continuous_fst.comp homeomorphProd.continuous).inv
    have ha : Continuous (fun p : AxPlusB ↦ p.fst.val⁻¹) :=
      (PosReal.continuous_val.comp (continuous_fst.comp homeomorphProd.continuous)).inv₀
        fun p ↦ p.fst.pos.ne'
    exact hfst.prodMk (ha.neg.mul (continuous_snd.comp homeomorphProd.continuous))

/-- Group isomorphism `AxPlusB ≃* (Multiplicative ℝ ⋊[axAct] PosReal)`. -/
noncomputable def semidirectMulEquiv : AxPlusB ≃* (Multiplicative ℝ ⋊[axAct] PosReal) where
  toFun p := ⟨Multiplicative.ofAdd p.snd, p.fst⟩
  invFun q := ⟨q.right, Multiplicative.toAdd q.left⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl
  map_mul' p q := SemidirectProduct.ext (by simp [add_comm]) rfl

theorem semidirectMulEquiv_def (p : AxPlusB) :
    semidirectMulEquiv p = ⟨Multiplicative.ofAdd p.snd, p.fst⟩ := rfl

@[simp, grind =]
theorem semidirectMulEquiv_apply (p : AxPlusB) :
    semidirectMulEquiv p = ⟨Multiplicative.ofAdd p.snd, p.fst⟩ := rfl

@[simp, grind =]
theorem semidirectMulEquiv_symm_apply (q : Multiplicative ℝ ⋊[axAct] PosReal) :
    semidirectMulEquiv.symm q = ⟨q.right, Multiplicative.toAdd q.left⟩ := rfl

/-- Explicit coordinates for `(mk a₀ b₀)⁻¹ * mk a b` on `AxPlusB`. -/
theorem inv_mul_mk (a₀ : PosReal) (b₀ : ℝ) (a : PosReal) (b : ℝ) :
    (mk a₀ b₀)⁻¹ * mk a b = mk (a₀⁻¹ * a) (a₀.val⁻¹ * (b + (-b₀))) := by
  apply ext_val
  · simp
  · change a₀.val⁻¹ * b + -a₀.val⁻¹ * b₀ = a₀.val⁻¹ * (b + (-b₀)); ring

/-! ### 3. Left Haar measure `(da db) / a²` on `AxPlusB` -/

/-- Product Lebesgue reference measure `posRealVolume × volume` pushed forward to `AxPlusB`. -/
noncomputable def axPlusBBaseMeasure : Measure AxPlusB :=
  Measure.map measurableEquivProd.symm (PosReal.posRealVolume.prod volume)

theorem axPlusBBaseMeasure_def :
    axPlusBBaseMeasure =
      Measure.map measurableEquivProd.symm (PosReal.posRealVolume.prod volume) := rfl

/-- The left Haar measure `(da db) / a²` on `AxPlusB`. -/
noncomputable def axPlusBHaarMeasure : Measure AxPlusB :=
  axPlusBBaseMeasure.withDensity (fun p : AxPlusB ↦ ENNReal.ofReal (p.fst.val ^ 2)⁻¹)

theorem axPlusBHaarMeasure_def :
    axPlusBHaarMeasure =
      axPlusBBaseMeasure.withDensity (fun p : AxPlusB ↦ ENNReal.ofReal (p.fst.val ^ 2)⁻¹) := rfl

/-- `axPlusBHaarMeasure` is `σ`-finite. -/
instance instSigmaFiniteAxPlusBHaarMeasure : SigmaFinite axPlusBHaarMeasure := by
  have : SigmaFinite axPlusBBaseMeasure :=
    measurableEquivProd.symm.measurableEmbedding.sigmaFinite_map
  exact SigmaFinite.withDensity_ofReal (μ := axPlusBBaseMeasure)
    (fun p : AxPlusB ↦ (p.fst.val ^ 2)⁻¹)

private theorem measurable_posReal_inv_sq : Measurable (fun a : PosReal ↦ (a.val ^ 2)⁻¹) :=
  ((PosReal.continuous_val.pow 2).inv₀ fun a ↦ pow_ne_zero 2 a.pos.ne').measurable

private theorem lintegral_axPlusBHaarMeasure (φ : AxPlusB → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ p, φ p ∂axPlusBHaarMeasure = ∫⁻ a : PosReal, ENNReal.ofReal (a.val ^ 2)⁻¹ *
      ∫⁻ b : ℝ, φ (mk a b) ∂volume ∂PosReal.posRealVolume := by
  have hw : Measurable (fun p : AxPlusB ↦ ENNReal.ofReal (p.fst.val ^ 2)⁻¹) :=
    (measurable_posReal_inv_sq.comp
      (measurable_fst.comp measurableEquivProd.measurable)).ennreal_ofReal
  have hmp : Measurable (fun z : PosReal × ℝ ↦ ENNReal.ofReal (z.1.val ^ 2)⁻¹ * φ (mk z.1 z.2)) :=
    (measurable_posReal_inv_sq.comp measurable_fst).ennreal_ofReal.mul
      (hφ.comp measurableEquivProd.symm.measurable)
  rw [axPlusBHaarMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hw hφ,
    axPlusBBaseMeasure, lintegral_map (hw.mul hφ) measurableEquivProd.symm.measurable]
  change ∫⁻ z : PosReal × ℝ, ENNReal.ofReal (z.1.val ^ 2)⁻¹ * φ (mk z.1 z.2)
      ∂PosReal.posRealVolume.prod volume = _
  rw [lintegral_prod _ hmp.aemeasurable]; refine lintegral_congr fun a ↦ ?_; dsimp only
  exact lintegral_const_mul _ (hφ.comp
    (measurableEquivProd.symm.measurable.comp measurable_prodMk_left))

private theorem lintegral_real_mul_left (c : ℝ) (hc : 0 < c) (ψ : ℝ → ℝ≥0∞) :
    ∫⁻ b : ℝ, ψ (c * b) ∂volume = ENNReal.ofReal c⁻¹ * ∫⁻ b : ℝ, ψ b ∂volume := by
  have h1 := lintegral_map_equiv (μ := volume) ψ (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv
  have hmap : Measure.map (⇑(Homeomorph.mulLeft₀ c hc.ne')) volume =
      ENNReal.ofReal c⁻¹ • volume := by
    simpa [abs_of_pos (inv_pos.mpr hc)] using Real.map_volume_mul_left hc.ne'
  change ∫⁻ b : ℝ, ψ ((Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv b) ∂volume = _
  rw [← h1]; change ∫⁻ b : ℝ, ψ b ∂Measure.map (⇑(Homeomorph.mulLeft₀ c hc.ne')) volume = _
  rw [hmap, lintegral_smul_measure, smul_eq_mul]

private theorem lintegral_posReal_mul_left (a₀ : PosReal) (ψ : PosReal → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ a : PosReal, ψ (a₀ * a) ∂PosReal.posRealVolume =
      ENNReal.ofReal a₀.val⁻¹ * ∫⁻ a : PosReal, ψ a ∂PosReal.posRealVolume := by
  rw [← lintegral_map hψ (measurable_const_mul a₀), PosReal.map_mul_left_posRealVolume a₀,
    lintegral_smul_measure, smul_eq_mul]

/-- `axPlusBHaarMeasure` is left-invariant under multiplication on `AxPlusB`. -/
instance instIsMulLeftInvariantAxPlusBHaarMeasure : axPlusBHaarMeasure.IsMulLeftInvariant where
  map_mul_left_eq_self g := by
    obtain ⟨a₀, b₀, rfl⟩ : ∃ a₀ b₀, g = mk a₀ b₀ := ⟨g.fst, g.snd, rfl⟩
    refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
    rw [lintegral_map hφ (measurable_const_mul (mk a₀ b₀))]
    change ∫⁻ x : AxPlusB, φ (mk a₀ b₀ * x) ∂axPlusBHaarMeasure = _
    rw [lintegral_axPlusBHaarMeasure (fun x ↦ φ (mk a₀ b₀ * x))
        (hφ.comp (measurable_const_mul (mk a₀ b₀))), lintegral_axPlusBHaarMeasure φ hφ]
    have hinner (a : PosReal) : ∫⁻ b : ℝ, φ (mk a₀ b₀ * mk a b) ∂volume =
        ENNReal.ofReal a₀.val⁻¹ * ∫⁻ b : ℝ, φ (mk (a₀ * a) b) ∂volume := by
      have hcomp : (fun b : ℝ ↦ φ (mk a₀ b₀ * mk a b)) =
          fun b : ℝ ↦ φ (mk (a₀ * a) (a₀.val * (b + a₀.val⁻¹ * b₀))) := by
        ext b; have hg0 : a₀.val ≠ 0 := a₀.pos.ne'
        change φ (mk (a₀ * a) (a₀.val * b + b₀)) = _
        rw [show a₀.val * (b + a₀.val⁻¹ * b₀) = a₀.val * b + b₀ by field_simp]
      rw [hcomp, lintegral_add_right_eq_self (fun b : ℝ ↦ φ (mk (a₀ * a) (a₀.val * b))) _,
        lintegral_real_mul_left a₀.val a₀.pos (fun b : ℝ ↦ φ (mk (a₀ * a) b))]
    simp_rw [hinner]
    have hdensity (a : PosReal) : ENNReal.ofReal (a.val ^ 2)⁻¹ * (ENNReal.ofReal a₀.val⁻¹ *
        ∫⁻ b : ℝ, φ (mk (a₀ * a) b) ∂volume) = ENNReal.ofReal a₀.val * (ENNReal.ofReal
          ((a₀ * a).val ^ 2)⁻¹ * ∫⁻ b : ℝ, φ (mk (a₀ * a) b) ∂volume) := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul a₀.pos.le]; congr 2
      have hg0 : a₀.val ≠ 0 := a₀.pos.ne'; have ha0 : a.val ≠ 0 := a.pos.ne'
      change (a.val ^ 2)⁻¹ * a₀.val⁻¹ = a₀.val * ((a₀.val * a.val) ^ 2)⁻¹; field_simp
    simp_rw [hdensity]
    have hmeas : Measurable (fun a : PosReal ↦ ENNReal.ofReal (a.val ^ 2)⁻¹ *
        ∫⁻ b : ℝ, φ (mk a b) ∂volume) := measurable_posReal_inv_sq.ennreal_ofReal.mul
      ((hφ.comp measurableEquivProd.symm.measurable).lintegral_prod_right')
    have hmeas' : Measurable (fun a : PosReal ↦ ENNReal.ofReal ((a₀ * a).val ^ 2)⁻¹ *
        ∫⁻ b : ℝ, φ (mk (a₀ * a) b) ∂volume) := hmeas.comp (measurable_const_mul a₀)
    rw [lintegral_const_mul _ hmeas', lintegral_posReal_mul_left a₀ _ hmeas, ← mul_assoc,
      ← ENNReal.ofReal_mul a₀.pos.le, mul_inv_cancel₀ a₀.pos.ne', ENNReal.ofReal_one, one_mul]

end AxPlusB

end Papers.arxiv_1201_1749.CovariantTransform
