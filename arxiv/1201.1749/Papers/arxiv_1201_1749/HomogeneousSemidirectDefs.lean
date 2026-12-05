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

public import PaperLib.Analysis.HomogeneousGroup.Defs
public import Papers.arxiv_1201_1749.AxPlusBGroup
public import Papers.arxiv_1201_1749.CovariantTransform
public import Papers.arxiv_1201_1749.LocalOperators
public import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Homogeneous Semidirect Products, `Lᵖ` Representations, and Double Operator Actions

Foundational group, action, representation, and double-representation constructions for Section 3
(`\label{sec:affine-group-local}`, lines 381–442) of Vladimir V. Kisil, *Operator Covariant
Transform and Local Principle* (`arXiv:1201.1749v1`): the semidirect product `Ḡ = G ⋊ ℝ₊`, its
left action on `G` with Haar Jacobian `t ^ (-Q)`, the isometric `Lᵖ(G)` representation `ρ`, and
the left double representation `Π(h₁, h₂) A = ρ(h₁) ∘L A ∘L ρ(h₂⁻¹)` on bounded operators.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.HomogeneousSemidirect`: semidirect product
  `Ḡ = G ⋊ PosReal` with group, topological-group, Borel, and Haar-scaling action API.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.semidirectLpRep`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.semidirectLpRepHom`: the isometric
  representation `ρ` of `HomogeneousSemidirect G` on `Lp E p (HomogeneousGroup.haarMeasure G)`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.doubleOpRep`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.doubleOpRepPerm`: left double representation
  `Π` preserving operator norm, essential norm, compactness, local type, and projections.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:affine-group-local}`,
  `arXiv:1201.1749v1`): semidirect product `Ḡ = G ⋊ ℝ₊` (lines 382–390), Eq.
  `\label{eq:Gbar-represent}` (lines 415–421), Eq. `\label{eq:uir-double-op}` (lines 422–428),
  and Eq. `\label{eq:shift-dilat-proj}` (lines 436–440).

## Formalization notes

See `Papers/arxiv-1201.1749/HomogeneousSemidirectErrata.lean` for the `+k/p` dilation exponent in
`\label{eq:Gbar-represent}` and the inverted order in `\label{eq:uir-double-op}`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### 1. Semidirect product `Ḡ = G ⋊ ℝ₊` -/

/-- The semidirect product `Ḡ = G ⋊ ℝ₊` of a homogeneous group `G` with the multiplicative
group `PosReal` of positive dilations. -/
@[ext] structure HomogeneousSemidirect (G : Type*) where
  /-- The positive dilation parameter `t ∈ ℝ₊`. -/
  fst : PosReal
  /-- The group translation component `g ∈ G`. -/
  snd : G

namespace HomogeneousSemidirect

section TopologyMeasurable

variable {G : Type*}

/-- Canonical bijection `HomogeneousSemidirect G ≃ PosReal × G`. -/
def equivProd : HomogeneousSemidirect G ≃ PosReal × G where
  toFun h := (h.fst, h.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem equivProd_def :
    (equivProd : HomogeneousSemidirect G → PosReal × G) = fun h ↦ (h.fst, h.snd) := rfl

@[simp, grind =] theorem equivProd_apply (h : HomogeneousSemidirect G) :
    equivProd h = (h.fst, h.snd) := rfl

@[simp, grind =] theorem equivProd_symm_apply (p : PosReal × G) :
    equivProd.symm p = ⟨p.1, p.2⟩ := rfl

instance instTopologicalSpace [TopologicalSpace G] :
    TopologicalSpace (HomogeneousSemidirect G) :=
  TopologicalSpace.induced equivProd inferInstance

/-- Canonical homeomorphism `HomogeneousSemidirect G ≃ₜ PosReal × G`. -/
def homeomorphProd [TopologicalSpace G] : HomogeneousSemidirect G ≃ₜ PosReal × G where
  toEquiv := equivProd
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem homeomorphProd_def [TopologicalSpace G] :
    (homeomorphProd : HomogeneousSemidirect G → PosReal × G) = equivProd := rfl

@[simp, grind =] theorem homeomorphProd_apply [TopologicalSpace G]
    (h : HomogeneousSemidirect G) : homeomorphProd h = (h.fst, h.snd) := rfl

@[simp, grind =] theorem homeomorphProd_symm_apply [TopologicalSpace G] (p : PosReal × G) :
    homeomorphProd.symm p = ⟨p.1, p.2⟩ := rfl

instance instLocallyCompactSpace [TopologicalSpace G] [LocallyCompactSpace G] :
    LocallyCompactSpace (HomogeneousSemidirect G) :=
  homeomorphProd.isOpenEmbedding.locallyCompactSpace

instance instSecondCountableTopology [TopologicalSpace G] [SecondCountableTopology G] :
    SecondCountableTopology (HomogeneousSemidirect G) :=
  homeomorphProd.isEmbedding.secondCountableTopology

instance instT2Space [TopologicalSpace G] [T2Space G] :
    T2Space (HomogeneousSemidirect G) :=
  homeomorphProd.isEmbedding.t2Space

instance instMeasurableSpace [TopologicalSpace G] :
    MeasurableSpace (HomogeneousSemidirect G) :=
  borel (HomogeneousSemidirect G)

instance instBorelSpace [TopologicalSpace G] :
    BorelSpace (HomogeneousSemidirect G) := ⟨rfl⟩

/-- Canonical measurable equivalence `HomogeneousSemidirect G ≃ᵐ PosReal × G`. -/
noncomputable def measurableEquivProd [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] :
    HomogeneousSemidirect G ≃ᵐ PosReal × G :=
  homeomorphProd.toMeasurableEquiv

@[simp, grind =] theorem measurableEquivProd_apply [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] (h : HomogeneousSemidirect G) : measurableEquivProd h = (h.fst, h.snd) := rfl

@[simp, grind =] theorem measurableEquivProd_symm_apply [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] (p : PosReal × G) : measurableEquivProd.symm p = ⟨p.1, p.2⟩ := rfl

end TopologyMeasurable

section OneSection

variable {G : Type*} [One G]

noncomputable instance instOne : One (HomogeneousSemidirect G) := ⟨⟨1, 1⟩⟩

@[simp, grind =] theorem one_fst : (1 : HomogeneousSemidirect G).fst = 1 := rfl
@[simp, grind =] theorem one_fst_val : (1 : HomogeneousSemidirect G).fst.val = 1 := rfl
@[simp, grind =] theorem one_snd : (1 : HomogeneousSemidirect G).snd = 1 := rfl

end OneSection

section GroupAndAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

noncomputable instance instMul : Mul (HomogeneousSemidirect G) :=
  ⟨fun h₁ h₂ ↦ ⟨h₁.fst * h₂.fst, h₁.snd * HomogeneousGroup.dilation h₁.fst.val h₂.snd⟩⟩

noncomputable instance instInv : Inv (HomogeneousSemidirect G) :=
  ⟨fun h ↦ ⟨h.fst⁻¹, HomogeneousGroup.dilation h.fst.val⁻¹ h.snd⁻¹⟩⟩

@[simp, grind =] theorem mul_fst (h₁ h₂ : HomogeneousSemidirect G) :
    (h₁ * h₂).fst = h₁.fst * h₂.fst := rfl

@[simp, grind =] theorem mul_fst_val (h₁ h₂ : HomogeneousSemidirect G) :
    (h₁ * h₂).fst.val = h₁.fst.val * h₂.fst.val := rfl

@[simp, grind =] theorem mul_snd (h₁ h₂ : HomogeneousSemidirect G) :
    (h₁ * h₂).snd = h₁.snd * HomogeneousGroup.dilation h₁.fst.val h₂.snd := rfl

@[simp, grind =] theorem inv_fst (h : HomogeneousSemidirect G) : h⁻¹.fst = h.fst⁻¹ := rfl

@[simp, grind =] theorem inv_fst_val (h : HomogeneousSemidirect G) :
    h⁻¹.fst.val = h.fst.val⁻¹ := rfl

@[simp, grind =] theorem inv_snd (h : HomogeneousSemidirect G) :
    h⁻¹.snd = HomogeneousGroup.dilation h.fst.val⁻¹ h.snd⁻¹ := rfl

/-- Group structure on `HomogeneousSemidirect G`. -/
noncomputable instance instGroup : Group (HomogeneousSemidirect G) where
  mul_assoc h₁ h₂ h₃ := HomogeneousSemidirect.ext (mul_assoc h₁.fst h₂.fst h₃.fst) <| by
    simp only [mul_snd, mul_fst_val, HomogeneousGroup.dilation_mul h₁.fst.pos,
      HomogeneousGroup.dilation_dilation h₁.fst.pos h₂.fst.pos, mul_assoc]
  one_mul h := HomogeneousSemidirect.ext (one_mul h.fst) (by simp)
  mul_one h := HomogeneousSemidirect.ext (mul_one h.fst) (by simp)
  inv_mul_cancel h := HomogeneousSemidirect.ext (inv_mul_cancel h.fst) <| by
    simp only [mul_snd, inv_fst_val, inv_snd, one_snd,
      ← HomogeneousGroup.dilation_mul (inv_pos.mpr h.fst.pos), inv_mul_cancel h.snd,
      HomogeneousGroup.dilation_apply_one]

private theorem continuous_dilation_pair :
    Continuous (fun p : PosReal × G ↦ HomogeneousGroup.dilation p.1.val p.2) := by
  simp_rw [HomogeneousGroup.dilation_def]
  refine HomogeneousGroup.coords.symm.continuous.comp (continuous_pi fun i ↦ ?_)
  exact ((PosReal.continuous_val.comp continuous_fst).rpow continuous_const
    fun p ↦ Or.inl p.1.pos.ne').mul
    ((continuous_apply i).comp (HomogeneousGroup.coords.continuous.comp continuous_snd))

/-- `HomogeneousSemidirect G` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (HomogeneousSemidirect G) where
  continuous_mul := by
    rw [← homeomorphProd.comp_continuous_iff]
    have hp1 : Continuous fun q : HomogeneousSemidirect G × HomogeneousSemidirect G ↦
        homeomorphProd q.1 := homeomorphProd.continuous.comp continuous_fst
    have hp2 : Continuous fun q : HomogeneousSemidirect G × HomogeneousSemidirect G ↦
        homeomorphProd q.2 := homeomorphProd.continuous.comp continuous_snd
    exact ((continuous_fst.comp hp1).mul (continuous_fst.comp hp2)).prodMk
      ((continuous_snd.comp hp1).mul (continuous_dilation_pair.comp
        ((continuous_fst.comp hp1).prodMk (continuous_snd.comp hp2))))
  continuous_inv := by
    rw [← homeomorphProd.comp_continuous_iff]
    have hc : Continuous fun h : HomogeneousSemidirect G ↦ (homeomorphProd h).1⁻¹ :=
      continuous_inv.comp (continuous_fst.comp homeomorphProd.continuous)
    have hs : Continuous fun h : HomogeneousSemidirect G ↦ (homeomorphProd h).2⁻¹ :=
      continuous_inv.comp (continuous_snd.comp homeomorphProd.continuous)
    exact hc.prodMk (continuous_dilation_pair.comp (hc.prodMk hs))

variable (G) in
/-- Dilation action `PosReal →* MulAut G` sending `t` to `dilationMulAut t.val t.pos`. -/
noncomputable def dilationMulAutHom : PosReal →* MulAut G where
  toFun t := HomogeneousGroup.dilationMulAut t.val t.pos
  map_one' := by ext x; simp
  map_mul' t₁ t₂ := by ext x; simp [HomogeneousGroup.dilation_dilation t₁.pos t₂.pos]

theorem dilationMulAutHom_def (t : PosReal) :
    dilationMulAutHom G t = HomogeneousGroup.dilationMulAut t.val t.pos := rfl

@[simp, grind =] theorem dilationMulAutHom_apply (t : PosReal) (x : G) :
    dilationMulAutHom G t x = HomogeneousGroup.dilation t.val x := rfl

/-- Explicit group isomorphism `HomogeneousSemidirect G ≃* (G ⋊[dilationMulAutHom G] PosReal)`. -/
noncomputable def semidirectMulEquiv :
    HomogeneousSemidirect G ≃* (G ⋊[dilationMulAutHom G] PosReal) where
  toFun h := ⟨h.snd, h.fst⟩
  invFun q := ⟨q.right, q.left⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := SemidirectProduct.ext rfl rfl

theorem semidirectMulEquiv_def (h : HomogeneousSemidirect G) :
    semidirectMulEquiv h = ⟨h.snd, h.fst⟩ := rfl

@[simp, grind =] theorem semidirectMulEquiv_apply (h : HomogeneousSemidirect G) :
    semidirectMulEquiv h = ⟨h.snd, h.fst⟩ := rfl

@[simp, grind =] theorem semidirectMulEquiv_symm_apply
    (q : G ⋊[dilationMulAutHom G] PosReal) : semidirectMulEquiv.symm q = ⟨q.right, q.left⟩ := rfl

/-- Left action `(t, g) • x = g * dilation t.val x` of `HomogeneousSemidirect G` on `G`. -/
noncomputable instance instMulAction : MulAction (HomogeneousSemidirect G) G where
  smul h x := h.snd * HomogeneousGroup.dilation h.fst.val x
  one_smul x := by change (1 : G) * HomogeneousGroup.dilation (1 : ℝ) x = x; simp
  mul_smul h₁ h₂ x := by
    change (h₁.snd * HomogeneousGroup.dilation h₁.fst.val h₂.snd) *
        HomogeneousGroup.dilation (h₁.fst.val * h₂.fst.val) x =
      h₁.snd * HomogeneousGroup.dilation h₁.fst.val
        (h₂.snd * HomogeneousGroup.dilation h₂.fst.val x)
    rw [HomogeneousGroup.dilation_mul h₁.fst.pos,
      HomogeneousGroup.dilation_dilation h₁.fst.pos h₂.fst.pos, mul_assoc]

theorem smul_def (h : HomogeneousSemidirect G) (x : G) :
    h • x = h.snd * HomogeneousGroup.dilation h.fst.val x := rfl

theorem inv_smul_eq (h : HomogeneousSemidirect G) (x : G) :
    h⁻¹ • x = HomogeneousGroup.dilation h.fst.val⁻¹ (h.snd⁻¹ * x) := by
  rw [smul_def, inv_fst_val, inv_snd, ← HomogeneousGroup.dilation_mul (inv_pos.mpr h.fst.pos)]

theorem continuous_smul_right (h : HomogeneousSemidirect G) : Continuous (fun x : G ↦ h • x) := by
  simp_rw [smul_def]; exact continuous_const.mul (HomogeneousGroup.continuous_dilation h.fst.val)

/-- Left action of `h : HomogeneousSemidirect G` on `G` as a self-homeomorphism. -/
noncomputable def actHomeomorph (h : HomogeneousSemidirect G) : G ≃ₜ G where
  toFun x := h • x
  invFun x := h⁻¹ • x
  left_inv x := inv_smul_smul h x
  right_inv x := smul_inv_smul h x
  continuous_toFun := continuous_smul_right h
  continuous_invFun := continuous_smul_right h⁻¹

@[simp, grind =] theorem actHomeomorph_apply (h : HomogeneousSemidirect G) (x : G) :
    actHomeomorph h x = h • x := rfl

@[simp, grind =] theorem actHomeomorph_symm_apply (h : HomogeneousSemidirect G) (x : G) :
    (actHomeomorph h).symm x = h⁻¹ • x := rfl

/-- Left action of `h : HomogeneousSemidirect G` on `G` as a measurable automorphism. -/
noncomputable def actMeasurableEquiv (h : HomogeneousSemidirect G) : G ≃ᵐ G :=
  (actHomeomorph h).toMeasurableEquiv

@[simp, grind =] theorem actMeasurableEquiv_apply (h : HomogeneousSemidirect G) (x : G) :
    actMeasurableEquiv h x = h • x := rfl

@[simp, grind =] theorem actMeasurableEquiv_symm_apply (h : HomogeneousSemidirect G) (x : G) :
    (actMeasurableEquiv h).symm x = h⁻¹ • x := rfl

theorem isClosed_smul_set (h : HomogeneousSemidirect G) {s : Set G} (hs : IsClosed s) :
    IsClosed (h • s) := (actHomeomorph h).isClosed_image.mpr hs

theorem isCompact_smul_set (h : HomogeneousSemidirect G) {s : Set G} (hs : IsCompact s) :
    IsCompact (h • s) := hs.image (actHomeomorph h).continuous

theorem measurableSet_smul_set (h : HomogeneousSemidirect G) {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet (h • s) := by
  have him : h • s = (actHomeomorph h⁻¹) ⁻¹' s := by
    ext x; simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [him]; exact hs.preimage (actHomeomorph h⁻¹).continuous.measurable

theorem smul_set_mem_nhds (h : HomogeneousSemidirect G) {s : Set G} {x : G} (hs : s ∈ 𝓝 x) :
    h • s ∈ 𝓝 (h • x) := by
  have him : h • s = (actHomeomorph h⁻¹) ⁻¹' s := by
    ext y; simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [him]; exact (actHomeomorph h⁻¹).continuous.continuousAt.preimage_mem_nhds
    (by simpa [actHomeomorph_apply, inv_smul_smul] using hs)

theorem act_one_fst_set (g : G) (s : Set G) :
    (⟨1, g⟩ : HomogeneousSemidirect G) • s = (fun x ↦ g * x) '' s := by
  ext y; simp [Set.mem_smul_set_iff_inv_smul_mem, smul_def]

/-- Pushforward of `HomogeneousGroup.haarMeasure G` under `x ↦ h • x` scales by
`h.fst.val ^ (-HomogeneousGroup.homDim G)`. -/
theorem map_act_haarMeasure (h : HomogeneousSemidirect G) :
    Measure.map (fun x : G ↦ h • x) (HomogeneousGroup.haarMeasure G) =
      ENNReal.ofReal (h.fst.val ^ (-HomogeneousGroup.homDim G)) •
        HomogeneousGroup.haarMeasure G := by
  rw [show (fun x : G ↦ h • x) = (fun y : G ↦ h.snd * y) ∘ HomogeneousGroup.dilation h.fst.val
      by ext x; simp [smul_def],
    ← Measure.map_map (continuous_const_mul h.snd).measurable
      (HomogeneousGroup.continuous_dilation h.fst.val).measurable,
    HomogeneousGroup.map_dilation_haarMeasure h.fst.pos,
    Measure.map_smul _ (continuous_const_mul h.snd).aemeasurable,
    Measure.IsMulLeftInvariant.map_mul_left_eq_self h.snd]

/-- Pushforward of `HomogeneousGroup.haarMeasure G` under `x ↦ h⁻¹ • x`. -/
theorem map_act_inv_haarMeasure (h : HomogeneousSemidirect G) :
    Measure.map (fun x : G ↦ h⁻¹ • x) (HomogeneousGroup.haarMeasure G) =
      ENNReal.ofReal (h.fst.val ^ HomogeneousGroup.homDim G) •
        HomogeneousGroup.haarMeasure G := by
  rw [map_act_haarMeasure h⁻¹, inv_fst_val, Real.inv_rpow h.fst.pos.le,
    Real.rpow_neg h.fst.pos.le, inv_inv]

/-- The action map `x ↦ h • x` is quasi-measure-preserving for
`HomogeneousGroup.haarMeasure G`. -/
theorem quasiMeasurePreserving_act (h : HomogeneousSemidirect G) :
    QuasiMeasurePreserving (fun x : G ↦ h • x) (HomogeneousGroup.haarMeasure G)
      (HomogeneousGroup.haarMeasure G) :=
  QuasiMeasurePreserving.of_map_le_smul (continuous_smul_right h).measurable
    (map_act_haarMeasure h).le

end GroupAndAction

end HomogeneousSemidirect

/-! ### 2. Isometric representation `ρ` on `Lᵖ(G)` (Eq. `eq:Gbar-represent`) -/

section SemidirectLpRep

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- Norm scaling of precomposition by the inverse semidirect action `x ↦ h⁻¹ • x` on `Lᵖ(G)`. -/
theorem norm_compEquiv_act (h : HomogeneousSemidirect G) (f : LpG) :
    ‖(Lp.compEquivOfMapLeSmul 𝕜
        (HomogeneousSemidirect.continuous_smul_right h⁻¹).measurable ENNReal.ofReal_ne_top
        (HomogeneousSemidirect.map_act_inv_haarMeasure h).le
        (HomogeneousSemidirect.continuous_smul_right h).measurable ENNReal.ofReal_ne_top
        (HomogeneousSemidirect.map_act_haarMeasure h).le
        (fun x ↦ smul_inv_smul h x) (fun x ↦ inv_smul_smul h x)) f‖ =
      h.fst.val ^ (HomogeneousGroup.homDim G / p.toReal) * ‖f‖ := by
  let P : LpG ≃L[𝕜] LpG := Lp.compEquivOfMapLeSmul 𝕜
    (HomogeneousSemidirect.continuous_smul_right h⁻¹).measurable ENNReal.ofReal_ne_top
    (HomogeneousSemidirect.map_act_inv_haarMeasure h).le
    (HomogeneousSemidirect.continuous_smul_right h).measurable ENNReal.ofReal_ne_top
    (HomogeneousSemidirect.map_act_haarMeasure h).le
    (fun x ↦ smul_inv_smul h x) (fun x ↦ inv_smul_smul h x)
  have hC : ∀ a : ℝ, (ENNReal.ofReal (h.fst.val ^ a) ^ (1 / p).toReal).toReal =
      h.fst.val ^ (a / p.toReal) := fun a ↦ by
    rw [ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos h.fst.pos _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (Real.rpow_pos_of_pos h.fst.pos _).le _),
      ← Real.rpow_mul h.fst.pos.le, mul_one_div]
  have hle : ‖P f‖ ≤ h.fst.val ^ (HomogeneousGroup.homDim G / p.toReal) * ‖f‖ := by
    dsimp only [P]; rw [Lp.compEquivOfMapLeSmul_apply]
    exact (Lp.norm_compOfMapLeSmul_le _ _ _ f).trans_eq (by rw [hC])
  have hge_symm : ‖f‖ ≤ h.fst.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) * ‖P f‖ := by
    calc ‖f‖ = ‖P.symm (P f)‖ := by rw [P.symm_apply_apply]
      _ ≤ _ := by
        dsimp only [P]; rw [Lp.compEquivOfMapLeSmul_symm_apply]
        exact (Lp.norm_compOfMapLeSmul_le _ _ _ _).trans_eq (by rw [hC, neg_div])
  refine le_antisymm hle ?_
  calc h.fst.val ^ (HomogeneousGroup.homDim G / p.toReal) * ‖f‖
    _ ≤ h.fst.val ^ (HomogeneousGroup.homDim G / p.toReal) *
          (h.fst.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) * ‖P f‖) :=
        mul_le_mul_of_nonneg_left hge_symm (Real.rpow_nonneg h.fst.pos.le _)
    _ = ‖P f‖ := by
        rw [← mul_assoc, ← Real.rpow_add h.fst.pos, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Isometric representation `ρ(t, g)` of `HomogeneousSemidirect G` on
`Lp E p (HomogeneousGroup.haarMeasure G)`, acting almost everywhere by
`x ↦ ((t.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : 𝕜) • f ((t, g)⁻¹ • x)`. -/
noncomputable def semidirectLpRep (h : HomogeneousSemidirect G) : LpG ≃ₗᵢ[𝕜] LpG :=
  let P : LpG ≃L[𝕜] LpG := Lp.compEquivOfMapLeSmul 𝕜
    (HomogeneousSemidirect.continuous_smul_right h⁻¹).measurable ENNReal.ofReal_ne_top
    (HomogeneousSemidirect.map_act_inv_haarMeasure h).le
    (HomogeneousSemidirect.continuous_smul_right h).measurable ENNReal.ofReal_ne_top
    (HomogeneousSemidirect.map_act_haarMeasure h).le
    (fun x ↦ smul_inv_smul h x) (fun x ↦ inv_smul_smul h x)
  { toLinearEquiv := P.toLinearEquiv.trans (LinearEquiv.smulOfNeZero 𝕜 LpG
      ((h.fst.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : 𝕜)
      (RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h.fst.pos _).ne'))
    norm_map' f := by
      simp only [LinearEquiv.trans_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
        LinearEquiv.smulOfNeZero_apply, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (Real.rpow_pos_of_pos h.fst.pos _)]
      rw [norm_compEquiv_act (𝕜 := 𝕜) h f, ← mul_assoc, ← Real.rpow_add h.fst.pos,
        neg_add_cancel, Real.rpow_zero, one_mul] }

theorem semidirectLpRep_def (h : HomogeneousSemidirect G) (f : LpG) :
    semidirectLpRep (𝕜 := 𝕜) h f =
      ((h.fst.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : 𝕜) •
        Lp.compOfMapLeSmul 𝕜
          (HomogeneousSemidirect.continuous_smul_right h⁻¹).measurable ENNReal.ofReal_ne_top
          (HomogeneousSemidirect.map_act_inv_haarMeasure h).le f := by
  simp only [semidirectLpRep, LinearIsometryEquiv.coe_mk, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, Lp.compEquivOfMapLeSmul_apply,
    LinearEquiv.smulOfNeZero_apply]

/-- Almost-everywhere pointwise formula for `semidirectLpRep`. -/
theorem coeFn_semidirectLpRep (h : HomogeneousSemidirect G) (f : LpG) :
    ⇑(semidirectLpRep (𝕜 := 𝕜) h f) =ᵐ[HomogeneousGroup.haarMeasure G]
      fun x ↦ ((h.fst.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : 𝕜) •
        f (h⁻¹ • x) := by
  rw [semidirectLpRep_def]
  filter_upwards [Lp.coeFn_smul
      ((h.fst.val ^ (-(HomogeneousGroup.homDim G / p.toReal)) : ℝ) : 𝕜)
      (Lp.compOfMapLeSmul 𝕜 (HomogeneousSemidirect.continuous_smul_right h⁻¹).measurable
        ENNReal.ofReal_ne_top (HomogeneousSemidirect.map_act_inv_haarMeasure h).le f),
    Lp.coeFn_compOfMapLeSmul (𝕜 := 𝕜)
      (HomogeneousSemidirect.continuous_smul_right h⁻¹).measurable ENNReal.ofReal_ne_top
      (HomogeneousSemidirect.map_act_inv_haarMeasure h).le f] with x hx hy
  rw [hx, Pi.smul_apply]; exact congrArg (_ • ·) hy

/-- `semidirectLpRep h` preserves the `Lᵖ` norm. -/
theorem norm_semidirectLpRep (h : HomogeneousSemidirect G) (f : LpG) :
    ‖semidirectLpRep (𝕜 := 𝕜) h f‖ = ‖f‖ := (semidirectLpRep (𝕜 := 𝕜) h).norm_map f

/-- `semidirectLpRep (1 : HomogeneousSemidirect G)` is the identity. -/
@[simp] theorem semidirectLpRep_one :
    semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) (1 : HomogeneousSemidirect G) =
      LinearIsometryEquiv.refl 𝕜 _ := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_semidirectLpRep (𝕜 := 𝕜) (1 : HomogeneousSemidirect G) f] with x hx
  rw [hx, HomogeneousSemidirect.one_fst_val, Real.one_rpow]
  change ((1 : ℝ) : 𝕜) • f ((1 : HomogeneousSemidirect G)⁻¹ • x) = f x
  simp only [inv_one, one_smul, RCLike.ofReal_one]

/-- Multiplicativity of `semidirectLpRep`: `ρ(h₁ * h₂) = ρ(h₁) ∘ ρ(h₂)`. -/
theorem semidirectLpRep_mul (h₁ h₂ : HomogeneousSemidirect G) :
    semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) (h₁ * h₂) =
      (semidirectLpRep (𝕜 := 𝕜) h₂).trans (semidirectLpRep (𝕜 := 𝕜) h₁) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_semidirectLpRep (𝕜 := 𝕜) (h₁ * h₂) f,
    coeFn_semidirectLpRep (𝕜 := 𝕜) h₁ (semidirectLpRep (𝕜 := 𝕜) h₂ f),
    (HomogeneousSemidirect.quasiMeasurePreserving_act h₁⁻¹).ae_eq_comp
      (coeFn_semidirectLpRep (𝕜 := 𝕜) h₂ f)] with x hx12 hx1 hx2
  rw [hx12, LinearIsometryEquiv.trans_apply, hx1]; dsimp only [Function.comp_apply] at hx2
  rw [hx2, smul_smul, mul_inv_rev, mul_smul]; congr 1
  rw [HomogeneousSemidirect.mul_fst_val, Real.mul_rpow h₁.fst.pos.le h₂.fst.pos.le]
  push_cast; rfl

theorem semidirectLpRep_mul_apply (h₁ h₂ : HomogeneousSemidirect G) (f : LpG) :
    semidirectLpRep (𝕜 := 𝕜) (h₁ * h₂) f =
      semidirectLpRep (𝕜 := 𝕜) h₁ (semidirectLpRep (𝕜 := 𝕜) h₂ f) := by
  rw [semidirectLpRep_mul]; rfl

/-- Inversion law for `semidirectLpRep`: `ρ(h⁻¹) = ρ(h).symm`. -/
@[simp] theorem semidirectLpRep_inv (h : HomogeneousSemidirect G) :
    semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) h⁻¹ = (semidirectLpRep (𝕜 := 𝕜) h).symm := by
  refine LinearIsometryEquiv.ext fun f ↦ (semidirectLpRep (𝕜 := 𝕜) h).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply, ← semidirectLpRep_mul_apply, mul_inv_cancel,
    semidirectLpRep_one]; rfl

variable (G 𝕜 E p) in
/-- Bundled group homomorphism `HomogeneousSemidirect G →* (Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ)`. -/
noncomputable def semidirectLpRepHom : HomogeneousSemidirect G →* (LpG ≃ₗᵢ[𝕜] LpG) where
  toFun := semidirectLpRep
  map_one' := semidirectLpRep_one
  map_mul' := semidirectLpRep_mul

theorem semidirectLpRepHom_def (h : HomogeneousSemidirect G) :
    semidirectLpRepHom G 𝕜 E p h = semidirectLpRep h := rfl

@[simp, grind =] theorem semidirectLpRepHom_apply (h : HomogeneousSemidirect G) :
    semidirectLpRepHom G 𝕜 E p h = semidirectLpRep h := rfl

end SemidirectLpRep

/-! ### 3. Left double representation `Π` on `B(Lᵖ(G))` -/

section DoubleOpRep

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- The left double representation `Π(h₁, h₂) A = ρ(h₁) ∘L A ∘L ρ(h₂⁻¹)` on `B(Lᵖ(G))`. -/
noncomputable def doubleOpRep (h₁ h₂ : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    LpG →L[𝕜] LpG :=
  (semidirectLpRep (𝕜 := 𝕜) h₁).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp (semidirectLpRep (𝕜 := 𝕜) h₂⁻¹).toContinuousLinearEquiv.toContinuousLinearMap)

theorem doubleOpRep_def (h₁ h₂ : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    doubleOpRep h₁ h₂ A =
      (semidirectLpRep (𝕜 := 𝕜) h₁).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp (semidirectLpRep (𝕜 := 𝕜) h₂⁻¹).toContinuousLinearEquiv.toContinuousLinearMap) :=
  rfl

theorem doubleOpRep_apply (h₁ h₂ : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) (f : LpG) :
    doubleOpRep h₁ h₂ A f =
      semidirectLpRep (𝕜 := 𝕜) h₁ (A (semidirectLpRep (𝕜 := 𝕜) h₂⁻¹ f)) :=
  rfl

@[simp] theorem doubleOpRep_one_one (A : LpG →L[𝕜] LpG) :
    doubleOpRep (1 : HomogeneousSemidirect G) (1 : HomogeneousSemidirect G) A = A := by
  ext1 f; simp [doubleOpRep_apply]

theorem doubleOpRep_mul (h₁ h₂ k₁ k₂ : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    doubleOpRep (h₁ * k₁) (h₂ * k₂) A = doubleOpRep h₁ h₂ (doubleOpRep k₁ k₂ A) := by
  ext1 f; simp only [doubleOpRep_apply, mul_inv_rev, semidirectLpRep_mul_apply]

variable (G 𝕜 E p) in
/-- Left action `doubleOpRep` bundled as a group homomorphism
`(HomogeneousSemidirect G × HomogeneousSemidirect G) →* Equiv.Perm B(Lᵖ(G))`. -/
noncomputable def doubleOpRepPerm :
    (HomogeneousSemidirect G × HomogeneousSemidirect G) →* Equiv.Perm (LpG →L[𝕜] LpG) where
  toFun g := { toFun := doubleOpRep g.1 g.2
               invFun := doubleOpRep g.1⁻¹ g.2⁻¹
               left_inv A := by
                 rw [← doubleOpRep_mul, inv_mul_cancel, inv_mul_cancel, doubleOpRep_one_one]
               right_inv A := by
                 rw [← doubleOpRep_mul, mul_inv_cancel, mul_inv_cancel, doubleOpRep_one_one] }
  map_one' := by ext1 A; exact doubleOpRep_one_one A
  map_mul' g k := by ext1 A; exact doubleOpRep_mul g.1 g.2 k.1 k.2 A

theorem doubleOpRepPerm_def (g : HomogeneousSemidirect G × HomogeneousSemidirect G) :
    (doubleOpRepPerm G 𝕜 E p g : _ → _) = doubleOpRep g.1 g.2 := rfl

@[simp, grind =] theorem doubleOpRepPerm_apply
    (g : HomogeneousSemidirect G × HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    doubleOpRepPerm G 𝕜 E p g A = doubleOpRep g.1 g.2 A := rfl

@[simp, grind =] theorem doubleOpRepPerm_symm_apply
    (g : HomogeneousSemidirect G × HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    (doubleOpRepPerm G 𝕜 E p g).symm A = doubleOpRep g.1⁻¹ g.2⁻¹ A := rfl

private theorem conj_lie_eq_self (U₁ U₂ : LpG ≃ₗᵢ[𝕜] LpG) (A : LpG →L[𝕜] LpG) :
    U₁.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((U₁.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (A.comp U₂.toContinuousLinearEquiv.toContinuousLinearMap)).comp
          U₂.symm.toContinuousLinearEquiv.toContinuousLinearMap) = A := by
  ext1 x; change U₁.symm (U₁ (A (U₂ (U₂.symm x)))) = A x
  rw [U₂.apply_symm_apply, U₁.symm_apply_apply]

/-- `doubleOpRep` preserves the operator norm. -/
@[simp] theorem opNorm_doubleOpRep (h₁ h₂ : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    ‖doubleOpRep h₁ h₂ A‖ = ‖A‖ := by
  have hle (V₁ V₂ : LpG ≃ₗᵢ[𝕜] LpG) (B : LpG →L[𝕜] LpG) :
      ‖V₁.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B.comp V₂.toContinuousLinearEquiv.toContinuousLinearMap)‖ ≤ ‖B‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ by
      change ‖V₁ (B (V₂ x))‖ ≤ ‖B‖ * ‖x‖; rw [V₁.norm_map, ← V₂.norm_map x]; exact B.le_opNorm _
  rw [doubleOpRep_def]; refine le_antisymm (hle _ _ A) ?_
  conv_lhs => rw [← conj_lie_eq_self (semidirectLpRep (𝕜 := 𝕜) h₁)
    (semidirectLpRep (𝕜 := 𝕜) h₂⁻¹) A]
  exact hle _ _ _

/-- `doubleOpRep` preserves the essential norm. -/
@[simp] theorem essentialNorm_doubleOpRep (h₁ h₂ : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    (doubleOpRep h₁ h₂ A).essentialNorm = A.essentialNorm := by
  have hle (V₁ V₂ : LpG ≃ₗᵢ[𝕜] LpG) (B : LpG →L[𝕜] LpG) :
      (V₁.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B.comp V₂.toContinuousLinearEquiv.toContinuousLinearMap)).essentialNorm ≤
        B.essentialNorm := by
    have hnorm (V₀ : LpG ≃ₗᵢ[𝕜] LpG) :
        ‖V₀.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        change ‖V₀ x‖ ≤ 1 * ‖x‖; rw [V₀.norm_map, one_mul]
    calc _ ≤ ‖V₁.toContinuousLinearEquiv.toContinuousLinearMap‖ *
              (B.comp V₂.toContinuousLinearEquiv.toContinuousLinearMap).essentialNorm :=
            ContinuousLinearMap.essentialNorm_comp_le_left _ _
      _ ≤ 1 * (B.essentialNorm * ‖V₂.toContinuousLinearEquiv.toContinuousLinearMap‖) :=
            mul_le_mul (hnorm V₁) (ContinuousLinearMap.essentialNorm_comp_le_right _ _)
              (ContinuousLinearMap.essentialNorm_nonneg _) zero_le_one
      _ ≤ 1 * (B.essentialNorm * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hnorm V₂) (ContinuousLinearMap.essentialNorm_nonneg _))
            zero_le_one
      _ = B.essentialNorm := by ring
  rw [doubleOpRep_def]; refine le_antisymm (hle _ _ A) ?_
  conv_lhs => rw [← conj_lie_eq_self (semidirectLpRep (𝕜 := 𝕜) h₁)
    (semidirectLpRep (𝕜 := 𝕜) h₂⁻¹) A]
  exact hle _ _ _

private theorem isCompactOperator_conj_clm {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module 𝕜 V] {A B C : V →L[𝕜] V} (hA : IsCompactOperator A) :
    IsCompactOperator (B.comp (A.comp C)) := by
  have h1 : IsCompactOperator (A.comp C) := by convert hA.comp_clm C; rfl
  convert h1.clm_comp B; rfl

/-- `doubleOpRep` preserves compactness of operators. -/
@[simp] theorem isCompactOperator_doubleOpRep_iff (h₁ h₂ : HomogeneousSemidirect G)
    (A : LpG →L[𝕜] LpG) : IsCompactOperator (doubleOpRep h₁ h₂ A) ↔ IsCompactOperator A := by
  refine ⟨fun hA ↦ ?_, fun hA ↦ by rw [doubleOpRep_def]; exact isCompactOperator_conj_clm hA⟩
  have hinv : A = doubleOpRep h₁⁻¹ h₂⁻¹ (doubleOpRep h₁ h₂ A) := by
    rw [← doubleOpRep_mul, inv_mul_cancel, inv_mul_cancel, doubleOpRep_one_one]
  rw [hinv, doubleOpRep_def]; exact isCompactOperator_conj_clm hA

/-- Commutation of indicator projection and `semidirectLpRep` (projection on the left). -/
theorem indicatorProjLp_comp_semidirectLpRep (h : HomogeneousSemidirect G) {F : Set G}
    (hF : MeasurableSet F) :
    (indicatorProjLp (E := E) (HomogeneousGroup.haarMeasure G) p 𝕜 F hF).comp
        ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) h).toContinuousLinearEquiv
          |>.toContinuousLinearMap) =
      ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) h).toContinuousLinearEquiv
          |>.toContinuousLinearMap).comp
        (indicatorProjLp (E := E) (HomogeneousGroup.haarMeasure G) p 𝕜 (h⁻¹ • F)
          (HomogeneousSemidirect.measurableSet_smul_set h⁻¹ hF)) := by
  classical
  ext1 f; refine Lp.ext ?_
  have hF' := HomogeneousSemidirect.measurableSet_smul_set h⁻¹ hF
  filter_upwards [coeFn_indicatorProjLp (𝕜 := 𝕜) hF (semidirectLpRep (𝕜 := 𝕜) h f),
    coeFn_semidirectLpRep (𝕜 := 𝕜) h f,
    coeFn_semidirectLpRep (𝕜 := 𝕜) h
      (indicatorProjLp (E := E) (HomogeneousGroup.haarMeasure G) p 𝕜 (h⁻¹ • F) hF' f),
    (HomogeneousSemidirect.quasiMeasurePreserving_act h⁻¹).ae_eq_comp
      (coeFn_indicatorProjLp (𝕜 := 𝕜) hF' f)] with x h1 h2 h3 h4
  change (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F hF
      (semidirectLpRep (𝕜 := 𝕜) h f)) x =
    (semidirectLpRep (𝕜 := 𝕜) h
      (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 (h⁻¹ • F) hF' f)) x
  rw [h1, h3]; dsimp only [Function.comp_apply] at h4
  rw [h4, Set.indicator_apply, Set.indicator_apply, h2]
  have hmem : h⁻¹ • x ∈ h⁻¹ • F ↔ x ∈ F := by
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_inv_smul]
  by_cases hx : x ∈ F
  · simp only [hx, hmem.mpr hx, ↓reduceIte]
  · simp only [hx, show h⁻¹ • x ∉ h⁻¹ • F from fun hm ↦ hx (hmem.mp hm), ↓reduceIte, smul_zero]

/-- Commutation of `semidirectLpRep` and indicator projection (`semidirectLpRep` on the left). -/
theorem semidirectLpRep_comp_indicatorProjLp (h : HomogeneousSemidirect G) {F : Set G}
    (hF : MeasurableSet F) :
    ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) h).toContinuousLinearEquiv
        |>.toContinuousLinearMap).comp
        (indicatorProjLp (E := E) (HomogeneousGroup.haarMeasure G) p 𝕜 F hF) =
      (indicatorProjLp (E := E) (HomogeneousGroup.haarMeasure G) p 𝕜 (h • F)
          (HomogeneousSemidirect.measurableSet_smul_set h hF)).comp
        ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) h).toContinuousLinearEquiv
          |>.toContinuousLinearMap) := by
  have heq := indicatorProjLp_comp_semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) h
    (HomogeneousSemidirect.measurableSet_smul_set h hF)
  rw [indicatorProjLp_congr (inv_smul_smul h F) _ hF] at heq; exact heq.symm

/-- Eq. `eq:shift-dilat-proj` (line 438): diagonal double action on `P_F` yields `P_{h • F}`. -/
theorem doubleOpRep_diag_indicatorProjLp (h : HomogeneousSemidirect G) (F : Set G)
    (hF : MeasurableSet F) :
    doubleOpRep h h (indicatorProjLp (E := E) (HomogeneousGroup.haarMeasure G) p 𝕜 F hF) =
      indicatorProjLp (E := E) (HomogeneousGroup.haarMeasure G) p 𝕜 (h • F)
        (HomogeneousSemidirect.measurableSet_smul_set h hF) := by
  rw [doubleOpRep_def, ← ContinuousLinearMap.comp_assoc, semidirectLpRep_comp_indicatorProjLp,
    ContinuousLinearMap.comp_assoc]
  have hid : ((semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) h).toContinuousLinearEquiv
        |>.toContinuousLinearMap).comp
      (semidirectLpRep (𝕜 := 𝕜) h⁻¹).toContinuousLinearEquiv.toContinuousLinearMap = 1 := by
    ext1 f; simp
  rw [hid, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- Diagonal conjugation `doubleOpRep h h` preserves Simonenko's local-type property. -/
theorem isLocalType_doubleOpRep_iff (h : HomogeneousSemidirect G) (A : LpG →L[𝕜] LpG) :
    IsLocalType (doubleOpRep h h A) ↔ IsLocalType A := by
  have hfwd (k : HomogeneousSemidirect G) (B : LpG →L[𝕜] LpG) (hB : IsLocalType B) :
      IsLocalType (doubleOpRep k k B) := by
    intro F₁ F₂ hF₁c hF₂c hdisj hF₁ hF₂
    have hkdisj : Disjoint (k⁻¹ • F₁) (k⁻¹ • F₂) := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hx₁ hx₂
      exact Set.disjoint_left.mp hdisj hx₁ hx₂
    have hk1 := HomogeneousSemidirect.measurableSet_smul_set k⁻¹ hF₁
    have hk2 := HomogeneousSemidirect.measurableSet_smul_set k⁻¹ hF₂
    have hcomp : (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F₁ hF₁).comp
        ((doubleOpRep k k B).comp
          (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 F₂ hF₂)) =
        doubleOpRep k k ((indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 (k⁻¹ • F₁) hk1).comp
          (B.comp (indicatorProjLp (HomogeneousGroup.haarMeasure G) p 𝕜 (k⁻¹ • F₂) hk2))) := by
      rw [doubleOpRep_def, doubleOpRep_def]; simp only [← ContinuousLinearMap.comp_assoc]
      rw [indicatorProjLp_comp_semidirectLpRep (𝕜 := 𝕜) (E := E) (p := p) k hF₁]
      simp only [ContinuousLinearMap.comp_assoc]; congr 2
      rw [semidirectLpRep_comp_indicatorProjLp (𝕜 := 𝕜) (E := E) (p := p) k⁻¹ hF₂]
    rw [hcomp, isCompactOperator_doubleOpRep_iff]
    exact hB (k⁻¹ • F₁) (k⁻¹ • F₂) (HomogeneousSemidirect.isClosed_smul_set k⁻¹ hF₁c)
      (HomogeneousSemidirect.isClosed_smul_set k⁻¹ hF₂c) hkdisj hk1 hk2
  refine ⟨fun hA ↦ ?_, hfwd h A⟩
  have hinv : A = doubleOpRep h⁻¹ h⁻¹ (doubleOpRep h h A) := by
    rw [← doubleOpRep_mul, inv_mul_cancel, doubleOpRep_one_one]
  rw [hinv]; exact hfwd h⁻¹ _ hA

end DoubleOpRep

end Papers.arxiv_1201_1749.HomogeneousLocalization
