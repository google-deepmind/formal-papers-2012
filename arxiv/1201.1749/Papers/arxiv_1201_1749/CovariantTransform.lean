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

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.RepresentationTheory.Basic

/-!
# Operator Covariant Transform, Left-Invariant Pairings, and Inverse Transform

Formalization of Sections 2.2–2.3 (`\label{sec:covariant-transform}` and
`\label{sec:inverse-covar-transf}`, lines 203–337) of Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`): the left regular
representation `Λ`, general/linear/continuous covariant transforms `W`, intertwining
(`W (ρ g v) = Λ g (W v)`), image invariance, left-invariant pairings (including Remark item (3)
for left-invariant functionals), the Haar pairing, and strong/weak inverse covariant transforms.

## Main declarations

* `Papers.«arxiv-1201.1749».CovariantTransform.leftRegularAction`,
  `Papers.«arxiv-1201.1749».CovariantTransform.leftRegularLinear`,
  `Papers.«arxiv-1201.1749».CovariantTransform.leftRegularRepresentation`,
  `Papers.«arxiv-1201.1749».CovariantTransform.leftRegularMulAction`: the left regular action
  `Λ(g) f h = f (g⁻¹ * h)` and its bundled representations.
* `Papers.«arxiv-1201.1749».CovariantTransform.covariantTransformFun`,
  `Papers.«arxiv-1201.1749».CovariantTransform.covariantTransform`,
  `Papers.«arxiv-1201.1749».CovariantTransform.covariantTransformLinear`,
  `Papers.«arxiv-1201.1749».CovariantTransform.covariantTransformCLM`: covariant transforms,
  positive homogeneity, intertwining (`pr:inter1`), and left-shift invariance of the image
  (`co:pi`).
* `Papers.«arxiv-1201.1749».CovariantTransform.IsLeftInvariantPairing`,
  `Papers.«arxiv-1201.1749».CovariantTransform.isLeftInvariantPairing_of_leftInvariantFunctional`,
  `Papers.«arxiv-1201.1749».CovariantTransform.haarPairing`,
  `Papers.«arxiv-1201.1749».CovariantTransform.isLeftInvariantPairing_haar`: left-invariant
  pairings, Remark 2.3 item (3), and Haar pairings on `Lᵖ × Lᑫ`.
* `Papers.«arxiv-1201.1749».CovariantTransform.haarInverseCovariantTransform`,
  `Papers.«arxiv-1201.1749».CovariantTransform.IsWeakInverseCovariantTransform`,
  `Papers.«arxiv-1201.1749».CovariantTransform.IsWeakBilinearInverseCovariantTransform`:
  Bochner and weak inverse covariant transforms (`de:admissible`) and intertwining.

## Source correspondence

* `localisation-covariant.tex` (`arXiv:1201.1749v1`):
  - Section 2.2 (`\label{sec:covariant-transform}`, lines 203–264):
    Eq. `\label{eq:coheret-transf-gen}`, positive homogeneity, Theorem `\label{pr:inter1}` &
    Eq. `\label{eq:left-reg-repr}`, Corollary `\label{co:pi}`.
  - Section 2.3 (`\label{sec:inverse-covar-transf}`, lines 265–337): left-invariant pairings,
    Remark items (1)–(3) (lines 278–289), Definition `\label{de:admissible}` & Eq.
    `\label{eq:inv-cov-trans}`, and Proposition (lines 333–336).

## Formalization notes

See `Papers/arxiv-1201.1749/AxPlusBPairing.lean` for the unweighted Hardy-type pairing on
`AxPlusB` (`\label{eq:hardy-pairing}`, lines 303–308).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1201_1749.CovariantTransform

/-! ### 1. Left regular representation `Λ` -/

section LeftRegular

variable {G U : Type*} [Group G]

/-- Left regular action `Λ(g) f h = f (g⁻¹ * h)` of `G` on functions `G → U`. -/
def leftRegularAction (g : G) (f : G → U) (h : G) : U := f (g⁻¹ * h)

theorem leftRegularAction_def (g : G) (f : G → U) :
    leftRegularAction g f = fun h ↦ f (g⁻¹ * h) := rfl

@[simp, grind =]
theorem leftRegularAction_apply (g : G) (f : G → U) (h : G) :
    leftRegularAction g f h = f (g⁻¹ * h) := rfl

@[simp, grind =]
theorem leftRegularAction_one (f : G → U) :
    leftRegularAction (1 : G) f = f := by ext h; simp

@[simp, grind =]
theorem leftRegularAction_mul (g₁ g₂ : G) (f : G → U) :
    leftRegularAction (g₁ * g₂) f = leftRegularAction g₁ (leftRegularAction g₂ f) := by
  ext h; simp [mul_assoc]

@[simp, grind =]
theorem leftRegularAction_inv (g : G) (f : G → U) :
    leftRegularAction g⁻¹ (leftRegularAction g f) = f := by
  rw [← leftRegularAction_mul, inv_mul_cancel, leftRegularAction_one]

@[simp, grind =]
theorem leftRegularAction_inv_self (g : G) (f : G → U) :
    leftRegularAction g (leftRegularAction g⁻¹ f) = f := by
  rw [← leftRegularAction_mul, mul_inv_cancel, leftRegularAction_one]

@[simp, grind =]
theorem leftRegularAction_add [Add U] (g : G) (f₁ f₂ : G → U) :
    leftRegularAction g (f₁ + f₂) = leftRegularAction g f₁ + leftRegularAction g f₂ := rfl

@[simp, grind =]
theorem leftRegularAction_smul {𝕜 : Type*} [SMul 𝕜 U] (g : G) (c : 𝕜) (f : G → U) :
    leftRegularAction g (c • f) = c • leftRegularAction g f := rfl

variable (𝕜 : Type*) [Semiring 𝕜] [AddCommMonoid U] [Module 𝕜 U]

/-- The `𝕜`-linear map `Λ(g)` on `G → U` induced by `leftRegularAction g`. -/
def leftRegularLinear (g : G) : (G → U) →ₗ[𝕜] (G → U) where
  toFun := leftRegularAction g
  map_add' := leftRegularAction_add g
  map_smul' := leftRegularAction_smul g

theorem leftRegularLinear_def (g : G) :
    (leftRegularLinear (U := U) 𝕜 g : (G → U) → (G → U)) = leftRegularAction g := rfl

@[simp, grind =]
theorem leftRegularLinear_apply (g : G) (f : G → U) :
    leftRegularLinear 𝕜 g f = leftRegularAction g f := rfl

end LeftRegular

section LeftRegularBundled

/-- Explicit `MulAction G (G → U)` given by `leftRegularAction`. -/
@[instance_reducible]
def leftRegularMulAction (G U : Type*) [Group G] : MulAction G (G → U) where
  smul := leftRegularAction
  one_smul := leftRegularAction_one
  mul_smul := leftRegularAction_mul

theorem leftRegularMulAction_smul_def {G U : Type*} [Group G] (g : G) (f : G → U) :
    (leftRegularMulAction G U).smul g f = leftRegularAction g f := rfl

/-- The left regular representation `Λ : Representation 𝕜 G (G → U)`. -/
def leftRegularRepresentation (𝕜 G U : Type*) [Semiring 𝕜] [Group G] [AddCommMonoid U]
    [Module 𝕜 U] : Representation 𝕜 G (G → U) where
  toFun := leftRegularLinear 𝕜
  map_one' := by ext f h; simp
  map_mul' _ _ := by ext f h; simp [mul_assoc]

theorem leftRegularRepresentation_def {𝕜 G U : Type*} [Semiring 𝕜] [Group G] [AddCommMonoid U]
    [Module 𝕜 U] (g : G) : leftRegularRepresentation 𝕜 G U g = leftRegularLinear 𝕜 g := rfl

@[simp, grind =]
theorem leftRegularRepresentation_apply {𝕜 G U : Type*} [Semiring 𝕜] [Group G]
    [AddCommMonoid U] [Module 𝕜 U] (g : G) (f : G → U) :
    leftRegularRepresentation 𝕜 G U g f = leftRegularAction g f := rfl

end LeftRegularBundled

/-! ### 2. Covariant transform, intertwining, and image invariance -/

section CovariantTransformGen

variable {G V U : Type*} [Group G]

/-- General covariant transform `(W v) g = F (act g⁻¹ v)` for `act : G → V → V`, `F : V → U`. -/
def covariantTransformFun (act : G → V → V) (F : V → U) (v : V) (g : G) : U := F (act g⁻¹ v)

theorem covariantTransformFun_def (act : G → V → V) (F : V → U) (v : V) :
    covariantTransformFun act F v = fun g ↦ F (act g⁻¹ v) := rfl

@[simp, grind =]
theorem covariantTransformFun_apply (act : G → V → V) (F : V → U) (v : V) (g : G) :
    covariantTransformFun act F v g = F (act g⁻¹ v) := rfl

/-- Intertwining property for `covariantTransformFun` when `act` is a left group action. -/
theorem covariantTransformFun_intertwine {act : G → V → V}
    (hact : ∀ a b v, act a (act b v) = act (a * b) v) (F : V → U) (g : G) (v : V) :
    covariantTransformFun act F (act g v) = leftRegularAction g (covariantTransformFun act F v) :=
  by ext h; simp [hact, mul_inv_rev]

/-- Positive homogeneity of `covariantTransformFun` for positively `ℝ`-homogeneous `act`, `F`. -/
theorem covariantTransformFun_pos_smul [SMul ℝ V] [SMul ℝ U] {act : G → V → V}
    (hact : ∀ g, ∀ t : ℝ, 0 < t → ∀ v : V, act g (t • v) = t • act g v)
    {F : V → U} (hF : ∀ t : ℝ, 0 < t → ∀ v : V, F (t • v) = t • F v) {t : ℝ} (ht : 0 < t)
    (v : V) : covariantTransformFun act F (t • v) = t • covariantTransformFun act F v := by
  ext g; simp [hact g⁻¹ t ht v, hF t ht _]

/-- Covariant transform `W v g = F (ρ g⁻¹ v)` for `ρ : G →* Equiv.Perm V` and `F : V → U`. -/
def covariantTransform (ρ : G →* Equiv.Perm V) (F : V → U) (v : V) (g : G) : U := F (ρ g⁻¹ v)

theorem covariantTransform_def (ρ : G →* Equiv.Perm V) (F : V → U) (v : V) :
    covariantTransform ρ F v = fun g ↦ F (ρ g⁻¹ v) := rfl

@[simp, grind =]
theorem covariantTransform_apply (ρ : G →* Equiv.Perm V) (F : V → U) (v : V) (g : G) :
    covariantTransform ρ F v g = F (ρ g⁻¹ v) := rfl

/-- Positive homogeneity of `covariantTransform` for positively `ℝ`-homogeneous `ρ` and `F`. -/
theorem covariantTransform_pos_smul [SMul ℝ V] [SMul ℝ U] (ρ : G →* Equiv.Perm V)
    (hρ : ∀ g, ∀ t : ℝ, 0 < t → ∀ v : V, ρ g (t • v) = t • ρ g v)
    {F : V → U} (hF : ∀ t : ℝ, 0 < t → ∀ v : V, F (t • v) = t • F v) {t : ℝ} (ht : 0 < t)
    (v : V) : covariantTransform ρ F (t • v) = t • covariantTransform ρ F v := by
  ext g; rw [covariantTransform_apply, hρ g⁻¹ t ht v, hF t ht]; rfl

/-- Intertwining property (`\label{pr:inter1}`): `W (ρ g v) = Λ(g) (W v)`. -/
theorem covariantTransform_intertwine (ρ : G →* Equiv.Perm V) (F : V → U) (g : G) (v : V) :
    covariantTransform ρ F (ρ g v) = leftRegularAction g (covariantTransform ρ F v) := by
  ext h; simp only [covariantTransform_apply, leftRegularAction_apply]
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_rev, inv_inv]

/-- A subset `L` of `G → U` is left-invariant if closed under `leftRegularAction g`. -/
def IsLeftInvariantSet (L : Set (G → U)) : Prop := ∀ g : G, ∀ f ∈ L, leftRegularAction g f ∈ L

theorem isLeftInvariantSet_def (L : Set (G → U)) :
    IsLeftInvariantSet L ↔ ∀ g : G, ∀ f ∈ L, leftRegularAction g f ∈ L := Iff.rfl

theorem IsLeftInvariantSet.mem_leftRegularAction {L : Set (G → U)} (hL : IsLeftInvariantSet L)
    (g : G) {f : G → U} (hf : f ∈ L) : leftRegularAction g f ∈ L := hL g f hf

theorem mem_range_leftRegularAction (ρ : G →* Equiv.Perm V) (F : V → U) (g : G) (f : G → U) :
    leftRegularAction g f ∈ Set.range (covariantTransform ρ F) ↔
      f ∈ Set.range (covariantTransform ρ F) := by
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨ρ g⁻¹ v, ?_⟩, fun ⟨v, hv⟩ ↦ ⟨ρ g v, ?_⟩⟩
  · rw [covariantTransform_intertwine, hv, leftRegularAction_inv]
  · rw [covariantTransform_intertwine, hv]

/-- Image invariance (`\label{co:pi}`): `Λ(g) '' range W = range W` for every `g : G`. -/
theorem range_covariantTransform_invariant (ρ : G →* Equiv.Perm V) (F : V → U) (g : G) :
    leftRegularAction g '' Set.range (covariantTransform ρ F) =
      Set.range (covariantTransform ρ F) := by
  ext f; refine ⟨fun ⟨f', hf', h⟩ ↦ h ▸ (mem_range_leftRegularAction ..).2 hf', fun hf ↦ ?_⟩
  exact ⟨leftRegularAction g⁻¹ f, (mem_range_leftRegularAction ..).2 hf, by simp⟩

/-- The range of `covariantTransform ρ F` is a left-invariant subset of `G → U`. -/
theorem isLeftInvariantSet_range_covariantTransform (ρ : G →* Equiv.Perm V) (F : V → U) :
    IsLeftInvariantSet (Set.range (covariantTransform ρ F)) :=
  fun g _ hf ↦ (mem_range_leftRegularAction ρ F g _).2 hf

end CovariantTransformGen

section CovariantTransformLinear

variable {𝕜 G V U : Type*} [Semiring 𝕜] [Group G] [AddCommMonoid V] [Module 𝕜 V]
  [AddCommMonoid U] [Module 𝕜 U]

/-- Linear covariant transform `W : V →ₗ[𝕜] (G → U)` for `ρ : Representation 𝕜 G V`,
`F : V →ₗ[𝕜] U`. -/
def covariantTransformLinear (ρ : Representation 𝕜 G V) (F : V →ₗ[𝕜] U) : V →ₗ[𝕜] (G → U) where
  toFun v g := F (ρ g⁻¹ v)
  map_add' _ _ := by ext g; simp
  map_smul' _ _ := by ext g; simp

theorem covariantTransformLinear_def (ρ : Representation 𝕜 G V) (F : V →ₗ[𝕜] U) (v : V) :
    covariantTransformLinear ρ F v = fun g ↦ F (ρ g⁻¹ v) := rfl

@[simp, grind =]
theorem covariantTransformLinear_apply (ρ : Representation 𝕜 G V) (F : V →ₗ[𝕜] U) (v : V) (g : G) :
    covariantTransformLinear ρ F v g = F (ρ g⁻¹ v) := rfl

/-- Intertwining property for `covariantTransformLinear`: `W (ρ g v) = Λ(g) (W v)`. -/
theorem covariantTransformLinear_intertwine (ρ : Representation 𝕜 G V) (F : V →ₗ[𝕜] U)
    (g : G) (v : V) : covariantTransformLinear ρ F (ρ g v) =
      leftRegularAction g (covariantTransformLinear ρ F v) := by
  ext h; simp only [covariantTransformLinear_apply, leftRegularAction_apply]
  change F ((ρ h⁻¹ * ρ g) v) = F ((ρ (g⁻¹ * h)⁻¹) v); rw [← map_mul, mul_inv_rev, inv_inv]

/-- Bundled linear-map intertwining identity `W ∘ₗ ρ g = Λ(g) ∘ₗ W`. -/
theorem covariantTransformLinear_comp_intertwine (ρ : Representation 𝕜 G V) (F : V →ₗ[𝕜] U)
    (g : G) : (covariantTransformLinear ρ F).comp (ρ g) =
      (leftRegularLinear 𝕜 g).comp (covariantTransformLinear ρ F) := by
  ext v h; exact congrFun (covariantTransformLinear_intertwine ρ F g v) h

/-- Image invariance as `𝕜`-submodules: `Λ(g) (range W) = range W`. -/
theorem submodule_map_range_covariantTransformLinear (ρ : Representation 𝕜 G V)
    (F : V →ₗ[𝕜] U) (g : G) :
    Submodule.map (leftRegularLinear 𝕜 g) (LinearMap.range (covariantTransformLinear ρ F)) =
      LinearMap.range (covariantTransformLinear ρ F) := by
  ext f; simp only [Submodule.mem_map, LinearMap.mem_range, leftRegularLinear_apply]
  refine ⟨?_, fun ⟨v, h⟩ ↦ ⟨covariantTransformLinear ρ F (ρ g⁻¹ v), ⟨ρ g⁻¹ v, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨ρ g v, covariantTransformLinear_intertwine ρ F g v⟩
  · rw [covariantTransformLinear_intertwine, leftRegularAction_inv_self, h]

end CovariantTransformLinear

/-- Positive homogeneity of the covariant transform for an `ℝ`-linear representation
`ρ : Representation ℝ G V` and positively homogeneous `F : V → U`. -/
theorem covariantTransformRep_pos_smul {G V U : Type*} [Group G] [AddCommMonoid V] [Module ℝ V]
    [SMul ℝ U] (ρ : Representation ℝ G V) {F : V → U}
    (hF : ∀ t : ℝ, 0 < t → ∀ v : V, F (t • v) = t • F v) {t : ℝ} (ht : 0 < t) (v : V) :
    covariantTransformFun (fun g x ↦ ρ g x) F (t • v) =
      t • covariantTransformFun (fun g x ↦ ρ g x) F v := by ext g; simp [map_smul, hF t ht _]

section CovariantTransformCLM

variable {𝕜 G V U : Type*} [Semiring 𝕜] [Group G] [TopologicalSpace V] [AddCommMonoid V]
  [Module 𝕜 V] [TopologicalSpace U] [AddCommMonoid U] [Module 𝕜 U]

/-- Covariant transform `W v g = F (ρ g⁻¹ v)` for `ρ : G →* (V ≃L[𝕜] V)` and `F : V →L[𝕜] U`. -/
def covariantTransformCLM (ρ : G →* (V ≃L[𝕜] V)) (F : V →L[𝕜] U) (v : V) (g : G) : U := F (ρ g⁻¹ v)

theorem covariantTransformCLM_def (ρ : G →* (V ≃L[𝕜] V)) (F : V →L[𝕜] U) (v : V) :
    covariantTransformCLM ρ F v = fun g ↦ F (ρ g⁻¹ v) := rfl

@[simp, grind =]
theorem covariantTransformCLM_apply (ρ : G →* (V ≃L[𝕜] V)) (F : V →L[𝕜] U) (v : V) (g : G) :
    covariantTransformCLM ρ F v g = F (ρ g⁻¹ v) := rfl

@[simp, grind =]
theorem covariantTransformCLM_add (ρ : G →* (V ≃L[𝕜] V)) (F : V →L[𝕜] U) (v₁ v₂ : V) :
    covariantTransformCLM ρ F (v₁ + v₂) =
      covariantTransformCLM ρ F v₁ + covariantTransformCLM ρ F v₂ := by ext g; simp

@[simp, grind =]
theorem covariantTransformCLM_smul (ρ : G →* (V ≃L[𝕜] V)) (F : V →L[𝕜] U) (c : 𝕜) (v : V) :
    covariantTransformCLM ρ F (c • v) = c • covariantTransformCLM ρ F v := by ext g; simp

@[fun_prop]
theorem continuous_covariantTransformCLM_eval (ρ : G →* (V ≃L[𝕜] V)) (F : V →L[𝕜] U) (g : G) :
    Continuous (fun v ↦ covariantTransformCLM ρ F v g) :=
  F.continuous.comp (ρ g⁻¹).continuous

/-- Intertwining property for `covariantTransformCLM`: `W (ρ g v) = Λ(g) (W v)`. -/
theorem covariantTransformCLM_intertwine (ρ : G →* (V ≃L[𝕜] V)) (F : V →L[𝕜] U) (g : G) (v : V) :
    covariantTransformCLM ρ F (ρ g v) = leftRegularAction g (covariantTransformCLM ρ F v) := by
  ext h; simp only [covariantTransformCLM_apply, leftRegularAction_apply]
  change F ((ρ h⁻¹ * ρ g) v) = F ((ρ (g⁻¹ * h)⁻¹) v); rw [← map_mul, mul_inv_rev, inv_inv]

/-- Image invariance for `covariantTransformCLM`: `Λ(g) '' range W = range W`. -/
theorem range_covariantTransformCLM_invariant (ρ : G →* (V ≃L[𝕜] V)) (F : V →L[𝕜] U) (g : G) :
    leftRegularAction g '' Set.range (covariantTransformCLM ρ F) =
      Set.range (covariantTransformCLM ρ F) := by
  ext f; refine ⟨?_, fun ⟨v, h⟩ ↦ ⟨covariantTransformCLM ρ F (ρ g⁻¹ v), ⟨ρ g⁻¹ v, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨ρ g v, covariantTransformCLM_intertwine ρ F g v⟩
  · rw [covariantTransformCLM_intertwine, leftRegularAction_inv_self, h]

end CovariantTransformCLM

/-! ### 3. Left-invariant pairings, Remark 2.3(3), and Haar pairings -/

section InvariantPairing

variable {G U₁ U₂ R : Type*} [Group G]

/-- A pairing `pairing : (G → U₁) → (G → U₂) → R` is left-invariant on `L × L'` if
`pairing (Λ(g) f) (Λ(g) f') = pairing f f'` for all `g : G`, `f ∈ L`, and `f' ∈ L'`. -/
def IsLeftInvariantPairing (pairing : (G → U₁) → (G → U₂) → R)
    (L : Set (G → U₁)) (L' : Set (G → U₂)) : Prop :=
  ∀ g : G, ∀ f ∈ L, ∀ f' ∈ L',
    pairing (leftRegularAction g f) (leftRegularAction g f') = pairing f f'

theorem isLeftInvariantPairing_def (pairing : (G → U₁) → (G → U₂) → R)
    (L : Set (G → U₁)) (L' : Set (G → U₂)) :
    IsLeftInvariantPairing pairing L L' ↔
      ∀ g : G, ∀ f ∈ L, ∀ f' ∈ L',
        pairing (leftRegularAction g f) (leftRegularAction g f') = pairing f f' := Iff.rfl

theorem IsLeftInvariantPairing.apply {pairing : (G → U₁) → (G → U₂) → R}
    {L : Set (G → U₁)} {L' : Set (G → U₂)} (hpair : IsLeftInvariantPairing pairing L L')
    (g : G) {f : G → U₁} (hf : f ∈ L) {f' : G → U₂} (hf' : f' ∈ L') :
    pairing (leftRegularAction g f) (leftRegularAction g f') = pairing f f' := hpair g f hf f' hf'

/-- **Remark 2.3(3)** (lines 284–287): any left-invariant functional `l` on a set `S ⊆ (G → U)`
induces a left-invariant pairing `fun f₁ f₂ ↦ l (fun x ↦ f₁ x * star (f₂ x))` on `L × L'`
whenever pointwise products `f₁ * star f₂` stay in `S`. -/
theorem isLeftInvariantPairing_of_leftInvariantFunctional {U : Type*} [Mul U] [Star U]
    {l : (G → U) → R} {S L L' : Set (G → U)}
    (hl : ∀ g : G, ∀ φ ∈ S, l (leftRegularAction g φ) = l φ)
    (hprod : ∀ f₁ ∈ L, ∀ f₂ ∈ L', (fun x ↦ f₁ x * star (f₂ x)) ∈ S) :
    IsLeftInvariantPairing (fun f₁ f₂ : G → U ↦ l (fun x ↦ f₁ x * star (f₂ x))) L L' := by
  intro g f₁ hf₁ f₂ hf₂
  exact hl g (fun x ↦ f₁ x * star (f₂ x)) (hprod f₁ hf₁ f₂ hf₂)

/-- Bilinear variant of **Remark 2.3(3)** (`fun f₁ f₂ ↦ l (fun x ↦ f₁ x * f₂ x)`). -/
theorem isLeftInvariantPairing_mul_of_leftInvariantFunctional {U : Type*} [Mul U]
    {l : (G → U) → R} {S L L' : Set (G → U)}
    (hl : ∀ g : G, ∀ φ ∈ S, l (leftRegularAction g φ) = l φ)
    (hprod : ∀ f₁ ∈ L, ∀ f₂ ∈ L', (fun x ↦ f₁ x * f₂ x) ∈ S) :
    IsLeftInvariantPairing (fun f₁ f₂ : G → U ↦ l (fun x ↦ f₁ x * f₂ x)) L L' := by
  intro g f₁ hf₁ f₂ hf₂
  exact hl g (fun x ↦ f₁ x * f₂ x) (hprod f₁ hf₁ f₂ hf₂)

end InvariantPairing

section HaarPairingBase

variable {G 𝕜 : Type*} [MeasurableSpace G] [RCLike 𝕜]

/-- The sesquilinear Haar pairing `∫ g, f₁ g * star (f₂ g) ∂μ` with respect to `μ`. -/
noncomputable def haarPairing (μ : Measure G) (f₁ f₂ : G → 𝕜) : 𝕜 := ∫ g : G, f₁ g * star (f₂ g) ∂μ

theorem haarPairing_def (μ : Measure G) (f₁ f₂ : G → 𝕜) :
    haarPairing μ f₁ f₂ = ∫ g : G, f₁ g * star (f₂ g) ∂μ := rfl

/-- The `Lᵖ(G, μ)` domain `{f : G → 𝕜 | MemLp f p μ}`. -/
def lpPairingDomain (μ : Measure G) (p : ℝ≥0∞) : Set (G → 𝕜) := {f | MemLp f p μ}

@[simp, grind =]
theorem mem_lpPairingDomain_iff (μ : Measure G) (p : ℝ≥0∞) (f : G → 𝕜) :
    f ∈ lpPairingDomain μ p ↔ MemLp f p μ := Iff.rfl

/-- Product integrability `f₁ * star f₂ ∈ L¹(μ)` on Hölder-conjugate `Lᵖ`/`Lᑫ` domains. -/
theorem integrable_mul_star_of_mem_lpPairingDomain {μ : Measure G} {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 1] {f₁ f₂ : G → 𝕜}
    (hf₁ : f₁ ∈ lpPairingDomain μ p) (hf₂ : f₂ ∈ lpPairingDomain μ q) :
    Integrable (fun g ↦ f₁ g * star (f₂ g)) μ := hf₁.integrable_mul hf₂.star

end HaarPairingBase

section HaarPairingInvariant

variable {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [RCLike 𝕜]

/-- `lpPairingDomain μ p` is left-invariant under `leftRegularAction` for left-invariant `μ`. -/
theorem isLeftInvariantSet_lpPairingDomain (μ : Measure G) [μ.IsMulLeftInvariant] (p : ℝ≥0∞) :
    IsLeftInvariantSet (lpPairingDomain (𝕜 := 𝕜) μ p) :=
  fun g _ hf ↦ hf.comp_measurePreserving (measurePreserving_mul_left μ g⁻¹)

/-- Left translation invariance of `haarPairing μ` for any left-invariant measure `μ`. -/
theorem haarPairing_leftRegularAction (μ : Measure G) [μ.IsMulLeftInvariant]
    (g : G) (f₁ f₂ : G → 𝕜) :
    haarPairing μ (leftRegularAction g f₁) (leftRegularAction g f₂) = haarPairing μ f₁ f₂ := by
  simpa [haarPairing_def, leftRegularAction_apply] using
    integral_mul_left_eq_self (μ := μ) (fun x ↦ f₁ x * star (f₂ x)) g⁻¹

/-- The Haar pairing `haarPairing μ` is left-invariant on `Lᵖ`/`Lᑫ` pairing domains. -/
theorem isLeftInvariantPairing_haar (μ : Measure G) [μ.IsMulLeftInvariant] (p q : ℝ≥0∞) :
    IsLeftInvariantPairing (haarPairing (𝕜 := 𝕜) μ) (lpPairingDomain μ p) (lpPairingDomain μ q) :=
  fun g f₁ _ f₂ _ ↦ haarPairing_leftRegularAction μ g f₁ f₂

end HaarPairingInvariant

/-! ### 4. Inverse covariant transform and weak-pairing intertwining -/

section ConcreteHaarInverse

variable {G V : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Concrete inverse covariant transform `M f = ∫ g, f g • ρ g v₀ ∂μ` with respect to `μ`. -/
noncomputable def haarInverseCovariantTransform (μ : Measure G) (ρ : G →* (V ≃L[ℂ] V))
    (v₀ : V) (f : G → ℂ) : V := ∫ g : G, f g • ρ g v₀ ∂μ

theorem haarInverseCovariantTransform_def (μ : Measure G) (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V)
    (f : G → ℂ) : haarInverseCovariantTransform μ ρ v₀ f = ∫ g : G, f g • ρ g v₀ ∂μ := rfl

/-- Integrability of `g ↦ f g • ρ g v₀` is preserved by `leftRegularAction`. -/
theorem integrable_haarInverseCovariantTransform_leftRegularAction [MeasurableMul G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V) {f : G → ℂ}
    (hf : Integrable (fun h : G ↦ f h • ρ h v₀) μ) (g : G) :
    Integrable (fun h : G ↦ (leftRegularAction g f) h • ρ h v₀) μ := by
  have hcomp : (fun h : G ↦ (leftRegularAction g f) h • ρ h v₀) =
      fun h : G ↦ ρ g (f (g⁻¹ * h) • ρ (g⁻¹ * h) v₀) := by
    ext h; simp only [leftRegularAction_apply, map_smul]; congr 1
    change _ = (ρ g * ρ (g⁻¹ * h)) v₀; rw [← map_mul, mul_inv_cancel_left]
  rw [hcomp]; exact (ρ g).toContinuousLinearMap.integrable_comp (hf.comp_mul_left g⁻¹)

/-- Intertwining property for `haarInverseCovariantTransform`: `M (Λ(g) f) = ρ g (M f)`. -/
theorem haarInverseCovariantTransform_intertwine [MeasurableMul G] (μ : Measure G)
    [μ.IsMulLeftInvariant] (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V) (g : G) (f : G → ℂ) :
    haarInverseCovariantTransform μ ρ v₀ (leftRegularAction g f) =
      ρ g (haarInverseCovariantTransform μ ρ v₀ f) := by
  rw [haarInverseCovariantTransform_def, haarInverseCovariantTransform_def,
    ← integral_mul_left_eq_self (μ := μ) (fun h ↦ (leftRegularAction g f) h • ρ h v₀) g]
  have hrew : (fun h : G ↦ (leftRegularAction g f) (g * h) • ρ (g * h) v₀) =
      fun h : G ↦ ρ g (f h • ρ h v₀) := by
    ext h; simp only [leftRegularAction_apply, inv_mul_cancel_left, map_mul, (ρ g).map_smul]; rfl
  rw [hrew]; exact ContinuousLinearEquiv.integral_comp_comm (ρ g) (fun h ↦ f h • ρ h v₀)

/-- Additivity of `haarInverseCovariantTransform` on integrable inputs. -/
theorem haarInverseCovariantTransform_add (μ : Measure G) (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V)
    {f₁ f₂ : G → ℂ} (hf₁ : Integrable (fun h ↦ f₁ h • ρ h v₀) μ)
    (hf₂ : Integrable (fun h ↦ f₂ h • ρ h v₀) μ) :
    haarInverseCovariantTransform μ ρ v₀ (f₁ + f₂) =
      haarInverseCovariantTransform μ ρ v₀ f₁ + haarInverseCovariantTransform μ ρ v₀ f₂ := by
  simp only [haarInverseCovariantTransform_def, Pi.add_apply, add_smul]; exact integral_add hf₁ hf₂

/-- Complex scalar linearity of `haarInverseCovariantTransform`. -/
theorem haarInverseCovariantTransform_smul (μ : Measure G) (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V)
    (c : ℂ) (f : G → ℂ) : haarInverseCovariantTransform μ ρ v₀ (c • f) =
      c • haarInverseCovariantTransform μ ρ v₀ f := by
  simp only [haarInverseCovariantTransform_def, Pi.smul_apply, smul_eq_mul, mul_smul]
  exact integral_smul c (fun h ↦ f h • ρ h v₀)

end ConcreteHaarInverse

section WeakInverse

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Weak sesquilinear realization of the inverse covariant transform (`M : (G → ℂ) → V`) on `L`:
`ℓ (M f) = pairing f (fun g ↦ star (ℓ (ρ g v₀)))` for all `f ∈ L` and `ℓ : StrongDual ℂ V`. -/
def IsWeakInverseCovariantTransform (pairing : (G → ℂ) → (G → ℂ) → ℂ) (L : Set (G → ℂ))
    (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V) (M : (G → ℂ) → V) : Prop :=
  ∀ f ∈ L, ∀ ℓ : StrongDual ℂ V, ℓ (M f) = pairing f (fun g ↦ star (ℓ (ρ g v₀)))

theorem isWeakInverseCovariantTransform_def (pairing : (G → ℂ) → (G → ℂ) → ℂ) (L : Set (G → ℂ))
    (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V) (M : (G → ℂ) → V) :
    IsWeakInverseCovariantTransform pairing L ρ v₀ M ↔
      ∀ f ∈ L, ∀ ℓ : StrongDual ℂ V, ℓ (M f) = pairing f (fun g ↦ star (ℓ (ρ g v₀))) := Iff.rfl

/-- Weak bilinear realization of the inverse covariant transform (`M : (G → ℂ) → V`) on `L`:
`ℓ (M f) = pairing f (fun g ↦ ℓ (ρ g v₀))` for all `f ∈ L` and `ℓ : StrongDual ℂ V`. -/
def IsWeakBilinearInverseCovariantTransform (pairing : (G → ℂ) → (G → ℂ) → ℂ) (L : Set (G → ℂ))
    (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V) (M : (G → ℂ) → V) : Prop :=
  ∀ f ∈ L, ∀ ℓ : StrongDual ℂ V, ℓ (M f) = pairing f (fun g ↦ ℓ (ρ g v₀))

theorem isWeakBilinearInverseCovariantTransform_def (pairing : (G → ℂ) → (G → ℂ) → ℂ)
    (L : Set (G → ℂ)) (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V) (M : (G → ℂ) → V) :
    IsWeakBilinearInverseCovariantTransform pairing L ρ v₀ M ↔
      ∀ f ∈ L, ∀ ℓ : StrongDual ℂ V, ℓ (M f) = pairing f (fun g ↦ ℓ (ρ g v₀)) := Iff.rfl

private theorem weakInverse_intertwine_aux {pairing : (G → ℂ) → (G → ℂ) → ℂ} {L L' : Set (G → ℂ)}
    (hpair : IsLeftInvariantPairing pairing L L') (hL : IsLeftInvariantSet L)
    {ρ : G →* (V ≃L[ℂ] V)} {v₀ : V} {M : (G → ℂ) → V} (φ : ℂ → ℂ)
    (hM : ∀ f ∈ L, ∀ ℓ : StrongDual ℂ V, ℓ (M f) = pairing f (fun g ↦ φ (ℓ (ρ g v₀))))
    (hw' : ∀ ℓ : StrongDual ℂ V, (fun g ↦ φ (ℓ (ρ g v₀))) ∈ L')
    {f : G → ℂ} (hf : f ∈ L) (g : G) : M (leftRegularAction g f) = ρ g (M f) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ ↦ ?_
  let ℓ' : StrongDual ℂ V := ℓ.comp (ρ g).toContinuousLinearMap
  have hstep : leftRegularAction g (fun h ↦ φ (ℓ' (ρ h v₀))) = fun h ↦ φ (ℓ (ρ h v₀)) := by
    ext h; simp only [leftRegularAction_apply, ℓ', ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]; change φ (ℓ ((ρ g * ρ (g⁻¹ * h)) v₀)) = φ (ℓ (ρ h v₀))
    rw [← map_mul, mul_inv_cancel_left]
  calc ℓ (M (leftRegularAction g f)) = pairing (leftRegularAction g f) (fun h ↦ φ (ℓ (ρ h v₀))) :=
          hM _ (hL g f hf) ℓ
    _ = pairing (leftRegularAction g f) (leftRegularAction g (fun h ↦ φ (ℓ' (ρ h v₀)))) :=
          by rw [hstep]
    _ = pairing f (fun h ↦ φ (ℓ' (ρ h v₀))) := hpair g f hf _ (hw' ℓ')
    _ = ℓ (ρ g (M f)) := (hM f hf ℓ').symm

/-- Intertwining property for a weak inverse covariant transform (sesquilinear weak pairing):
`M (Λ(g) f) = ρ g (M f)` for all `f ∈ L` and `g : G`. -/
theorem weakInverseCovariantTransform_intertwine {pairing : (G → ℂ) → (G → ℂ) → ℂ}
    {L L' : Set (G → ℂ)} (hpair : IsLeftInvariantPairing pairing L L') (hL : IsLeftInvariantSet L)
    {ρ : G →* (V ≃L[ℂ] V)} {v₀ : V} {M : (G → ℂ) → V}
    (hM : IsWeakInverseCovariantTransform pairing L ρ v₀ M)
    (hw' : ∀ ℓ : StrongDual ℂ V, (fun g ↦ star (ℓ (ρ g v₀))) ∈ L')
    {f : G → ℂ} (hf : f ∈ L) (g : G) : M (leftRegularAction g f) = ρ g (M f) :=
  weakInverse_intertwine_aux hpair hL star hM hw' hf g

/-- Intertwining property for a weak inverse covariant transform (bilinear weak pairing):
`M (Λ(g) f) = ρ g (M f)` for all `f ∈ L` and `g : G`. -/
theorem weakBilinearInverseCovariantTransform_intertwine {pairing : (G → ℂ) → (G → ℂ) → ℂ}
    {L L' : Set (G → ℂ)} (hpair : IsLeftInvariantPairing pairing L L') (hL : IsLeftInvariantSet L)
    {ρ : G →* (V ≃L[ℂ] V)} {v₀ : V} {M : (G → ℂ) → V}
    (hM : IsWeakBilinearInverseCovariantTransform pairing L ρ v₀ M)
    (hw' : ∀ ℓ : StrongDual ℂ V, (fun g ↦ ℓ (ρ g v₀)) ∈ L')
    {f : G → ℂ} (hf : f ∈ L) (g : G) : M (leftRegularAction g f) = ρ g (M f) :=
  weakInverse_intertwine_aux hpair hL id hM hw' hf g

/-- The Bochner-integral `haarInverseCovariantTransform` realizes a weak inverse covariant
transform relative to `haarPairing μ` on `{f | Integrable (fun h ↦ f h • ρ h v₀) μ}`. -/
theorem isWeakInverseCovariantTransform_haar [MeasurableSpace G] [CompleteSpace V]
    (μ : Measure G) (ρ : G →* (V ≃L[ℂ] V)) (v₀ : V) :
    IsWeakInverseCovariantTransform (haarPairing μ)
      {f : G → ℂ | Integrable (fun h : G ↦ f h • ρ h v₀) μ} ρ v₀
      (haarInverseCovariantTransform μ ρ v₀) := by
  intro f hf ℓ; rw [haarInverseCovariantTransform_def, haarPairing_def,
    ← ContinuousLinearMap.integral_comp_comm ℓ hf]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); simp [smul_eq_mul]

/-- General `haarPairing` bridge for `weakInverseCovariantTransform_intertwine`: for any unitary
(norm-preserving) strongly continuous representation `ρ : G →* (V ≃L[ℂ] V)` on a complete
normed space `V` with left Haar measure `μ`, `L := {φ | Integrable (fun h ↦ φ h • ρ h v₀) μ}`
and `L' := {ψ | MemLp ψ ∞ μ}` satisfy every hypothesis of
`weakInverseCovariantTransform_intertwine`. -/
theorem haar_weakInverseCovariantTransform_intertwine
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [CompleteSpace V]
    (ρ : G →* (V ≃L[ℂ] V)) (hρ_unit : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hρ_cont : ∀ v : V, Continuous fun g : G ↦ ρ g v)
    (v₀ : V) {f : G → ℂ} (hf_int : Integrable (fun h ↦ f h • ρ h v₀) μ) :
    let L : Set (G → ℂ) := {φ : G → ℂ | Integrable (fun h : G ↦ φ h • ρ h v₀) μ}
    let L' : Set (G → ℂ) := {ψ : G → ℂ | MemLp ψ ∞ μ}
    IsLeftInvariantPairing (haarPairing μ) L L' ∧
      IsLeftInvariantSet L ∧
      IsWeakInverseCovariantTransform (haarPairing μ) L ρ v₀
        (haarInverseCovariantTransform μ ρ v₀) ∧
      (∀ ℓ : StrongDual ℂ V, (fun g ↦ star (ℓ (ρ g v₀))) ∈ L') ∧
      f ∈ L ∧
      ∀ g : G, haarInverseCovariantTransform μ ρ v₀ (leftRegularAction g f) =
        ρ g (haarInverseCovariantTransform μ ρ v₀ f) := by
  intro L L'
  have hL_inv : IsLeftInvariantSet L := fun g φ hφ ↦ by
    change Integrable (fun h ↦ φ (g⁻¹ * h) • ρ h v₀) μ
    have hshift : (fun h ↦ φ (g⁻¹ * h) • ρ h v₀) =
        fun h ↦ (ρ g).toContinuousLinearMap (φ (g⁻¹ * h) • ρ (g⁻¹ * h) v₀) := by
      ext h
      simp only [ContinuousLinearEquiv.coe_coe, map_smul]
      congr 1
      change ρ h v₀ = (ρ g * ρ (g⁻¹ * h)) v₀
      rw [← map_mul, mul_inv_cancel_left]
    rw [hshift]
    exact (ρ g).toContinuousLinearMap.integrable_comp
      ((measurePreserving_mul_left μ g⁻¹).integrable_comp_emb
        (Homeomorph.mulLeft g⁻¹).measurableEmbedding |>.mpr hφ)
  have hpair : IsLeftInvariantPairing (haarPairing μ) L L' := by
    intro g φ₁ _ φ₂ _
    rw [haarPairing_def, haarPairing_def]
    exact (measurePreserving_mul_left μ g⁻¹).integral_comp
      (Homeomorph.mulLeft g⁻¹).measurableEmbedding (fun x : G ↦ φ₁ x * star (φ₂ x))
  have hM : IsWeakInverseCovariantTransform (haarPairing μ) L ρ v₀
      (haarInverseCovariantTransform μ ρ v₀) := isWeakInverseCovariantTransform_haar μ ρ v₀
  have hw' : ∀ ℓ : StrongDual ℂ V, (fun g ↦ star (ℓ (ρ g v₀))) ∈ L' := fun ℓ ↦ by
    refine memLp_top_of_bound ?_ (‖ℓ‖ * ‖v₀‖) (ae_of_all _ fun g ↦ ?_)
    · exact (continuous_star.comp (ℓ.continuous.comp (hρ_cont v₀))).aestronglyMeasurable
    · rw [norm_star]
      exact (ℓ.le_opNorm _).trans (by rw [hρ_unit g v₀])
  exact ⟨hpair, hL_inv, hM, hw', hf_int, fun g ↦
    weakInverseCovariantTransform_intertwine hpair hL_inv hM hw' hf_int g⟩

end WeakInverse

end Papers.arxiv_1201_1749.CovariantTransform
