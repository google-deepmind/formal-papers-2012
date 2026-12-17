/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Papers.arxiv_1210_6437.BraidingDotCat

/-!
# The Monoidal Structure on $\dot{U}^n(\mathfrak{gl}_\bullet)$

The monoidal structure on $\dot{U}^n(\mathfrak{gl}_\bullet)$ from §6.1 of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`).

- The tensor product of objects is concatenation of weights (`DotUqGlBullet.tensorObj`).
- The whiskerings `X ◁ -` and `- ▷ Y` are the functors `DotUqGlBullet.whiskerLeftFunctor X` and
  `DotUqGlBullet.whiskerRightFunctor Y` determined by their values on the generators,
  $X \lhd E_i^{(r)} \mathbf{1}_Y = E_{|X| + i}^{(r)} \mathbf{1}_{X \otimes Y}$ and
  $E_i^{(r)} \mathbf{1}_X \rhd Y = E_i^{(r)} \mathbf{1}_{X \otimes Y}$
  (`DotUqGlBullet.whiskerLeft_divE`, `DotUqGlBullet.divE_whiskerRight`, and likewise for $F$).
- Concatenation of weights is associative and unital as an operation on objects
  (`DotUqGlBullet.tensorObj_assoc`, `DotUqGlBullet.tensorUnit_tensorObj`,
  `DotUqGlBullet.tensorObj_tensorUnit`), so the associator and the unitors are the identifications
  `DotUqGlBullet.isoOfEq` of equal objects. Their naturality is checked on the generators.

This is the monoidal structure with respect to which $\Phi_\bullet^n$ is monoidal
(`BraidingDotPhiTensor`) and braided (`BraidingDot`) in Theorem 6.2.1.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

variable {K : Type u} [Field K]

namespace DotUqGlBullet

variable {q : K} {n : ℕ}

/-! ### Functors induced by shifts -/

/-- The action on morphisms of `DotUqGlBullet.shiftFunctor`. -/
@[expose] def shiftMap (len' : ℕ → ℕ) (S : ∀ m, DotShiftSpec m (len' m) n)
    (hS : ∀ {m : ℕ} {k : GlWeight m}, IsNBounded n k → IsNBounded n ((S m).embed k)) :
    ∀ {X Y : DotUqGlBullet K q n}, (X ⟶ Y) →
      ((⟨len' X.len, (S X.len).embed X.weight, hS X.isNBounded⟩ : DotUqGlBullet K q n) ⟶
        ⟨len' Y.len, (S Y.len).embed Y.weight, hS Y.isNBounded⟩)
  | _, _, .of hk hl f => homOf (hS hk) (hS hl) ((dotShiftFunctor q (S _)).map f)
  | _, _, .zero _ => 0

/-- The action on morphisms of `DotUqGlBullet.shiftFunctor` sends zero to zero. -/
theorem shiftMap_zero (len' : ℕ → ℕ) (S : ∀ m, DotShiftSpec m (len' m) n)
    (hS : ∀ {m : ℕ} {k : GlWeight m}, IsNBounded n k → IsNBounded n ((S m).embed k))
    (X Y : DotUqGlBullet K q n) : shiftMap (q := q) len' S hS (0 : X ⟶ Y) = 0 := by
  by_cases h : X.len = Y.len
  · obtain ⟨m, k, hk⟩ := X
    obtain ⟨m', l, hl⟩ := Y
    obtain rfl : m = m' := h
    rw [← homOf_zero hk hl]
    exact (congrArg (homOf (hS hk) (hS hl))
      (Functor.map_zero (dotShiftFunctor q (S m)) _ _)).trans (homOf_zero _ _)
  · rw [← Hom.zero_eq h]
    rfl

/-- The $K$-linear endofunctor of $\dot{U}^n(\mathfrak{gl}_\bullet)$ assembled from contiguous
shift embeddings $\dot{U}^n(\mathfrak{gl}_m) \to \dot{U}^n(\mathfrak{gl}_{\ell(m)})$, one for each
length $m$. -/
@[expose] def shiftFunctor (len' : ℕ → ℕ) (S : ∀ m, DotShiftSpec m (len' m) n)
    (hS : ∀ {m : ℕ} {k : GlWeight m}, IsNBounded n k → IsNBounded n ((S m).embed k)) :
    DotUqGlBullet K q n ⥤ DotUqGlBullet K q n where
  obj X := ⟨len' X.len, (S X.len).embed X.weight, hS X.isNBounded⟩
  map f := shiftMap len' S hS f
  map_id X := congrArg (homOf (hS X.isNBounded) (hS X.isNBounded))
    ((dotShiftFunctor q (S X.len)).map_id _)
  map_comp f g := by
    cases f with
    | zero h => exact (shiftMap_zero len' S hS _ _).trans Limits.zero_comp.symm
    | of hk hl f =>
      cases g with
      | zero h => exact (shiftMap_zero len' S hS _ _).trans Limits.comp_zero.symm
      | of _ hp g =>
        exact congrArg (homOf (hS hk) (hS hp)) ((dotShiftFunctor q (S _)).map_comp f g)

variable (len' : ℕ → ℕ) (S : ∀ m, DotShiftSpec m (len' m) n)
  (hS : ∀ {m : ℕ} {k : GlWeight m}, IsNBounded n k → IsNBounded n ((S m).embed k))

/-- On a morphism of $\dot{U}^n(\mathfrak{gl}_m)$, a functor induced by shifts is the shift
embedding `dotShiftFunctor` of $\dot{U}^n(\mathfrak{gl}_m)$. -/
theorem shiftFunctor_map_homOf {m : ℕ} {k l : GlWeight m} (hk : IsNBounded n k)
    (hl : IsNBounded n l) (f : dotTruncObj (K := K) (q := q) m n k ⟶ dotTruncObj m n l) :
    (shiftFunctor len' S hS).map (homOf hk hl f) =
      homOf (hS hk) (hS hl) ((dotShiftFunctor q (S m)).map f) :=
  rfl

/-- A functor induced by shifts is additive. -/
instance shiftFunctor_additive : (shiftFunctor (q := q) len' S hS).Additive where
  map_add {X Y f g} := by
    cases f with
    | zero h =>
      obtain rfl := eq_zero_of_len_ne h g
      rw [Hom.zero_eq h, add_zero]
      exact ((shiftMap_zero len' S hS X Y).trans (add_zero 0).symm).trans
        (congrArg₂ (· + ·) (shiftMap_zero len' S hS X Y).symm (shiftMap_zero len' S hS X Y).symm)
    | of hk hl f =>
      obtain ⟨g, rfl⟩ := Hom.exists_of g
      exact congrArg (homOf (hS hk) (hS hl)) ((dotShiftFunctor q (S _)).map_add)

/-- A functor induced by shifts is $K$-linear. -/
instance shiftFunctor_linear : (shiftFunctor (q := q) len' S hS).Linear K where
  map_smul {X Y} f c := by
    cases f with
    | zero h =>
      rw [Hom.zero_eq h, smul_zero]
      exact (shiftMap_zero len' S hS X Y).trans
        ((smul_zero c).symm.trans (congrArg (c • ·) (shiftMap_zero len' S hS X Y).symm))
    | of hk hl f =>
      exact congrArg (homOf (hS hk) (hS hl)) ((dotShiftFunctor q (S _)).map_smul c f)

/-- A functor induced by shifts sends the generator $E_i^{(r)} \mathbf{1}_X : X \to Y$ to the
generator with shifted index between the images of $X$ and $Y$. -/
theorem shiftFunctor_map_divE (hlen : Function.Injective len') {i : ℕ} (r : ℕ)
    {X : DotUqGlBullet K q n} (Y : DotUqGlBullet K q n) (hi : i + 1 < X.len) :
    (shiftFunctor len' S hS).map (divE i r X Y) =
      divE ((S X.len).shift + i) r ((shiftFunctor len' S hS).obj X)
        ((shiftFunctor len' S hS).obj Y) := by
  by_cases h : X.len = Y.len
  · obtain ⟨m, k, hk⟩ := X
    obtain ⟨m', l, hl⟩ := Y
    obtain rfl : m = m' := h
    have hi₀ : i + 1 < m := hi
    have hi' : (S m).shift + i + 1 < len' m := by have := (S m).hshift; omega
    rw [divE_of hi, shiftFunctor_map_homOf, dotShiftFunctor_map_divE]
    exact (divE_of hi' (hS hk) (hS hl)).symm
  · rw [eq_zero_of_len_ne h (divE i r X Y), Functor.map_zero]
    exact (eq_zero_of_len_ne (fun h' ↦ h (hlen h')) _).symm

/-- A functor induced by shifts sends the generator $F_i^{(r)} \mathbf{1}_X : X \to Y$ to the
generator with shifted index between the images of $X$ and $Y$. -/
theorem shiftFunctor_map_divF (hlen : Function.Injective len') {i : ℕ} (r : ℕ)
    {X : DotUqGlBullet K q n} (Y : DotUqGlBullet K q n) (hi : i + 1 < X.len) :
    (shiftFunctor len' S hS).map (divF i r X Y) =
      divF ((S X.len).shift + i) r ((shiftFunctor len' S hS).obj X)
        ((shiftFunctor len' S hS).obj Y) := by
  by_cases h : X.len = Y.len
  · obtain ⟨m, k, hk⟩ := X
    obtain ⟨m', l, hl⟩ := Y
    obtain rfl : m = m' := h
    have hi₀ : i + 1 < m := hi
    have hi' : (S m).shift + i + 1 < len' m := by have := (S m).hshift; omega
    rw [divF_of hi, shiftFunctor_map_homOf, dotShiftFunctor_map_divF]
    exact (divF_of hi' (hS hk) (hS hl)).symm
  · rw [eq_zero_of_len_ne h (divF i r X Y), Functor.map_zero]
    exact (eq_zero_of_len_ne (fun h' ↦ h (hlen h')) _).symm

/-! ### Tensor product and whiskering -/

/-- The tensor product of objects of $\dot{U}^n(\mathfrak{gl}_\bullet)$: concatenation of
weights (`arXiv:1210.6437v4`, §6.1). -/
@[expose] def tensorObj (X Y : DotUqGlBullet K q n) : DotUqGlBullet K q n :=
  ⟨Y.len + X.len, glPrepend X.weight Y.weight, isNBounded_glPrepend X.isNBounded Y.isNBounded⟩

/-- The unit object of $\dot{U}^n(\mathfrak{gl}_\bullet)$: the empty weight. -/
@[expose] def tensorUnit (K : Type u) [Field K] (q : K) (n : ℕ) : DotUqGlBullet K q n :=
  ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Left whiskering $X \otimes -$ on $\dot{U}^n(\mathfrak{gl}_\bullet)$: on
$\dot{U}^n(\mathfrak{gl}_m)$ it is the embedding into $\dot{U}^n(\mathfrak{gl}_{|X| + m})$
shifting the index of each generator by the length $|X|$ of $X$. -/
@[expose] def whiskerLeftFunctor (X : DotUqGlBullet K q n) :
    DotUqGlBullet K q n ⥤ DotUqGlBullet K q n :=
  shiftFunctor (· + X.len) (fun _ ↦ dotWhiskerLeftSpec n X.weight)
    (fun hk ↦ isNBounded_glPrepend X.isNBounded hk)

/-- Right whiskering $- \otimes Y$ on $\dot{U}^n(\mathfrak{gl}_\bullet)$: on
$\dot{U}^n(\mathfrak{gl}_m)$ it is the embedding into $\dot{U}^n(\mathfrak{gl}_{m + |Y|})$
keeping the index of each generator. -/
@[expose] def whiskerRightFunctor (Y : DotUqGlBullet K q n) :
    DotUqGlBullet K q n ⥤ DotUqGlBullet K q n :=
  shiftFunctor (Y.len + ·) (fun _ ↦ dotWhiskerRightSpec n Y.weight)
    (fun hk ↦ isNBounded_glPrepend hk Y.isNBounded)

/-- Left whiskering $X \otimes -$ is additive. -/
instance whiskerLeftFunctor_additive (X : DotUqGlBullet K q n) :
    (whiskerLeftFunctor X).Additive :=
  shiftFunctor_additive _ _ (fun hk ↦ isNBounded_glPrepend X.isNBounded hk)

/-- Left whiskering $X \otimes -$ is $K$-linear. -/
instance whiskerLeftFunctor_linear (X : DotUqGlBullet K q n) : (whiskerLeftFunctor X).Linear K :=
  shiftFunctor_linear _ _ (fun hk ↦ isNBounded_glPrepend X.isNBounded hk)

/-- Right whiskering $- \otimes Y$ is additive. -/
instance whiskerRightFunctor_additive (Y : DotUqGlBullet K q n) :
    (whiskerRightFunctor Y).Additive :=
  shiftFunctor_additive _ _ (fun hk ↦ isNBounded_glPrepend hk Y.isNBounded)

/-- Right whiskering $- \otimes Y$ is $K$-linear. -/
instance whiskerRightFunctor_linear (Y : DotUqGlBullet K q n) :
    (whiskerRightFunctor Y).Linear K :=
  shiftFunctor_linear _ _ (fun hk ↦ isNBounded_glPrepend hk Y.isNBounded)

/-! ### Associativity and unitality of concatenation -/

/-- Concatenation of weights is associative. -/
theorem tensorObj_assoc (X Y Z : DotUqGlBullet K q n) :
    tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z) :=
  ext_of_apply (Nat.add_assoc Z.len Y.len X.len).symm
    (congrFun (glPrepend_assoc_cast X.weight Y.weight Z.weight))

/-- The empty weight is a left unit for concatenation. -/
theorem tensorUnit_tensorObj (X : DotUqGlBullet K q n) : tensorObj (tensorUnit K q n) X = X :=
  rfl

/-- The empty weight is a right unit for concatenation. -/
theorem tensorObj_tensorUnit (X : DotUqGlBullet K q n) : tensorObj X (tensorUnit K q n) = X :=
  ext_of_apply (Nat.zero_add X.len) fun i ↦
    glPrepend_apply_lt _ _ i (lt_of_lt_of_eq i.isLt (Nat.zero_add _))

/-- The tensor product, the unit and the whiskerings of $\dot{U}^n(\mathfrak{gl}_\bullet)$
(`arXiv:1210.6437v4`, §6.1). The associator and the unitors are the identifications of
`DotUqGlBullet.tensorObj_assoc`, `DotUqGlBullet.tensorUnit_tensorObj` and
`DotUqGlBullet.tensorObj_tensorUnit`. -/
instance instMonoidalCategoryStruct (q : K) (n : ℕ) :
    MonoidalCategoryStruct (DotUqGlBullet K q n) where
  tensorObj := tensorObj
  whiskerLeft X _ _ g := (whiskerLeftFunctor X).map g
  whiskerRight f Y := (whiskerRightFunctor Y).map f
  tensorUnit := tensorUnit K q n
  associator X Y Z := isoOfEq (tensorObj_assoc X Y Z)
  leftUnitor X := isoOfEq (tensorUnit_tensorObj X)
  rightUnitor X := isoOfEq (tensorObj_tensorUnit X)

/-- The length of a tensor product is the sum of the lengths. -/
@[simp]
theorem tensor_len (X Y : DotUqGlBullet K q n) : (X ⊗ Y).len = Y.len + X.len :=
  rfl

/-- The unit object has length zero. -/
@[simp]
theorem unit_len : (𝟙_ (DotUqGlBullet K q n)).len = 0 :=
  rfl

/-- The tensor product of morphisms is horizontal juxtaposition (`arXiv:1210.6437v4`, §6.1). -/
theorem tensorHom_eq {X X' Y Y' : DotUqGlBullet K q n} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = f ▷ Y ≫ X' ◁ g :=
  rfl

/-- The associator of $\dot{U}^n(\mathfrak{gl}_\bullet)$ is trivial (`arXiv:1210.6437v4`, §6.1):
it is the identification of the equal objects $(X \otimes Y) \otimes Z$ and
$X \otimes (Y \otimes Z)$. -/
theorem associator_def (X Y Z : DotUqGlBullet K q n) :
    α_ X Y Z = isoOfEq (tensorObj_assoc X Y Z) :=
  rfl

/-- The left unitor of $\dot{U}^n(\mathfrak{gl}_\bullet)$ is the identity. -/
theorem leftUnitor_def (X : DotUqGlBullet K q n) : λ_ X = Iso.refl X :=
  isoOfEq_refl X (tensorUnit_tensorObj X)

/-- The right unitor of $\dot{U}^n(\mathfrak{gl}_\bullet)$ is the identification of the equal
objects $X \otimes \emptyset$ and $X$. -/
theorem rightUnitor_def (X : DotUqGlBullet K q n) : ρ_ X = isoOfEq (tensorObj_tensorUnit X) :=
  rfl

/-- $X \lhd E_i^{(r)} \mathbf{1}_Y = E_{|X| + i}^{(r)} \mathbf{1}_{X \otimes Y}$. -/
theorem whiskerLeft_divE (X : DotUqGlBullet K q n) {i : ℕ} (r : ℕ) {Y : DotUqGlBullet K q n}
    (Y' : DotUqGlBullet K q n) (hi : i + 1 < Y.len) :
    X ◁ divE i r Y Y' = divE (X.len + i) r (X ⊗ Y) (X ⊗ Y') :=
  shiftFunctor_map_divE _ _ (fun hk ↦ isNBounded_glPrepend X.isNBounded hk)
    (add_left_injective X.len) r Y' hi

/-- $X \lhd F_i^{(r)} \mathbf{1}_Y = F_{|X| + i}^{(r)} \mathbf{1}_{X \otimes Y}$. -/
theorem whiskerLeft_divF (X : DotUqGlBullet K q n) {i : ℕ} (r : ℕ) {Y : DotUqGlBullet K q n}
    (Y' : DotUqGlBullet K q n) (hi : i + 1 < Y.len) :
    X ◁ divF i r Y Y' = divF (X.len + i) r (X ⊗ Y) (X ⊗ Y') :=
  shiftFunctor_map_divF _ _ (fun hk ↦ isNBounded_glPrepend X.isNBounded hk)
    (add_left_injective X.len) r Y' hi

/-- $E_i^{(r)} \mathbf{1}_X \rhd Y = E_i^{(r)} \mathbf{1}_{X \otimes Y}$. -/
theorem divE_whiskerRight {i : ℕ} (r : ℕ) {X : DotUqGlBullet K q n} (X' : DotUqGlBullet K q n)
    (Y : DotUqGlBullet K q n) (hi : i + 1 < X.len) :
    divE i r X X' ▷ Y = divE i r (X ⊗ Y) (X' ⊗ Y) :=
  (shiftFunctor_map_divE _ _ (fun hk ↦ isNBounded_glPrepend hk Y.isNBounded)
    (add_right_injective Y.len) r X' hi).trans
    (congrArg (divE · r (X ⊗ Y) (X' ⊗ Y)) (Nat.zero_add i))

/-- $F_i^{(r)} \mathbf{1}_X \rhd Y = F_i^{(r)} \mathbf{1}_{X \otimes Y}$. -/
theorem divF_whiskerRight {i : ℕ} (r : ℕ) {X : DotUqGlBullet K q n} (X' : DotUqGlBullet K q n)
    (Y : DotUqGlBullet K q n) (hi : i + 1 < X.len) :
    divF i r X X' ▷ Y = divF i r (X ⊗ Y) (X' ⊗ Y) :=
  (shiftFunctor_map_divF _ _ (fun hk ↦ isNBounded_glPrepend hk Y.isNBounded)
    (add_right_injective Y.len) r X' hi).trans
    (congrArg (divF · r (X ⊗ Y) (X' ⊗ Y)) (Nat.zero_add i))

/-- Left whiskering sends the identification of two equal objects to the identification of
their tensor products with $X$. -/
@[simp]
theorem whiskerLeft_isoOfEq_hom (X : DotUqGlBullet K q n) {Y Y' : DotUqGlBullet K q n}
    (h : Y = Y') : X ◁ (isoOfEq h).hom = (isoOfEq (congrArg (X ⊗ ·) h)).hom := by
  subst h
  rw [isoOfEq_refl, isoOfEq_refl]
  exact (whiskerLeftFunctor X).map_id Y

/-- Right whiskering sends the identification of two equal objects to the identification of
their tensor products with $Y$. -/
@[simp]
theorem isoOfEq_hom_whiskerRight {X X' : DotUqGlBullet K q n} (h : X = X')
    (Y : DotUqGlBullet K q n) : (isoOfEq h).hom ▷ Y = (isoOfEq (congrArg (· ⊗ Y) h)).hom := by
  subst h
  rw [isoOfEq_refl, isoOfEq_refl]
  exact (whiskerRightFunctor Y).map_id X

/-- The interchange law: whiskering on the left and on the right commute. -/
theorem whiskerLeft_comp_whiskerRight {X₁ X₂ Y₁ Y₂ : DotUqGlBullet K q n} (f : X₁ ⟶ X₂)
    (g : Y₁ ⟶ Y₂) : X₁ ◁ g ≫ f ▷ Y₂ = f ▷ Y₁ ≫ X₂ ◁ g := by
  cases f with
  | zero h => exact Limits.comp_zero.trans Limits.zero_comp.symm
  | of hk hl f =>
    cases g with
    | zero h => exact Limits.zero_comp.trans Limits.comp_zero.symm
    | of hk' hl' g =>
      exact congrArg (homOf (isNBounded_glPrepend hk hk') (isNBounded_glPrepend hl hl'))
        (dotTruncWhisker_interchange f g).symm

/-- A morphism equal to a generator $E_i^{(r)}$, composed with an identification of its target,
is the generator out of the identified source. -/
private theorem comp_isoOfEq_of_eq_divE {A B A' B' : DotUqGlBullet K q n} {f : A ⟶ B}
    {g : A' ⟶ B'} {i j r : ℕ} (hf : f = divE i r A B) (hg : g = divE j r A' B') (hij : i = j)
    (hA : A = A') (hB : B = B') : f ≫ (isoOfEq hB).hom = (isoOfEq hA).hom ≫ g := by
  subst hf hg hij
  exact divE_comp_isoOfEq_hom i r hA hB

/-- A morphism equal to a generator $F_i^{(r)}$, composed with an identification of its target,
is the generator out of the identified source. -/
private theorem comp_isoOfEq_of_eq_divF {A B A' B' : DotUqGlBullet K q n} {f : A ⟶ B}
    {g : A' ⟶ B'} {i j r : ℕ} (hf : f = divF i r A B) (hg : g = divF j r A' B') (hij : i = j)
    (hA : A = A') (hB : B = B') : f ≫ (isoOfEq hB).hom = (isoOfEq hA).hom ≫ g := by
  subst hf hg hij
  exact divF_comp_isoOfEq_hom i r hA hB

/-- Naturality of the associator in its first argument. -/
@[reassoc]
theorem whiskerRight_whiskerRight_comp_associator {X X' : DotUqGlBullet K q n} (f : X ⟶ X')
    (Y Z : DotUqGlBullet K q n) :
    f ▷ Y ▷ Z ≫ (α_ X' Y Z).hom = (α_ X Y Z).hom ≫ f ▷ (Y ⊗ Z) :=
  naturality_of_generators (whiskerRightFunctor Y ⋙ whiskerRightFunctor Z)
    (whiskerRightFunctor (Y ⊗ Z)) (fun X ↦ (isoOfEq (tensorObj_assoc X Y Z)).hom)
    (fun _ r _ X' hi ↦ comp_isoOfEq_of_eq_divE
      ((congrArg (· ▷ Z) (divE_whiskerRight r X' Y hi)).trans
        (divE_whiskerRight r _ Z (Nat.lt_add_left Y.len hi)))
      (divE_whiskerRight r X' (Y ⊗ Z) hi) rfl _ _)
    (fun _ r _ X' hi ↦ comp_isoOfEq_of_eq_divF
      ((congrArg (· ▷ Z) (divF_whiskerRight r X' Y hi)).trans
        (divF_whiskerRight r _ Z (Nat.lt_add_left Y.len hi)))
      (divF_whiskerRight r X' (Y ⊗ Z) hi) rfl _ _) f

/-- Naturality of the associator in its second argument. -/
@[reassoc]
theorem whiskerLeft_whiskerRight_comp_associator (X : DotUqGlBullet K q n)
    {Y Y' : DotUqGlBullet K q n} (g : Y ⟶ Y') (Z : DotUqGlBullet K q n) :
    (X ◁ g) ▷ Z ≫ (α_ X Y' Z).hom = (α_ X Y Z).hom ≫ X ◁ g ▷ Z :=
  naturality_of_generators (whiskerLeftFunctor X ⋙ whiskerRightFunctor Z)
    (whiskerRightFunctor Z ⋙ whiskerLeftFunctor X) (fun Y ↦ (isoOfEq (tensorObj_assoc X Y Z)).hom)
    (fun i r Y Y' hi ↦ comp_isoOfEq_of_eq_divE
      ((congrArg (· ▷ Z) (whiskerLeft_divE X r Y' hi)).trans
        (divE_whiskerRight r _ Z (Nat.add_lt_add_left hi X.len |>.trans_le (by
          rw [tensor_len]; omega))))
      ((congrArg (X ◁ ·) (divE_whiskerRight r Y' Z hi)).trans
        (whiskerLeft_divE X r _ (Nat.lt_add_left Z.len hi))) rfl _ _)
    (fun i r Y Y' hi ↦ comp_isoOfEq_of_eq_divF
      ((congrArg (· ▷ Z) (whiskerLeft_divF X r Y' hi)).trans
        (divF_whiskerRight r _ Z (Nat.add_lt_add_left hi X.len |>.trans_le (by
          rw [tensor_len]; omega))))
      ((congrArg (X ◁ ·) (divF_whiskerRight r Y' Z hi)).trans
        (whiskerLeft_divF X r _ (Nat.lt_add_left Z.len hi))) rfl _ _) g

/-- Naturality of the associator in its third argument. -/
theorem whiskerLeft_comp_associator (X Y : DotUqGlBullet K q n) {Z Z' : DotUqGlBullet K q n}
    (h : Z ⟶ Z') : (X ⊗ Y) ◁ h ≫ (α_ X Y Z').hom = (α_ X Y Z).hom ≫ X ◁ Y ◁ h :=
  naturality_of_generators (whiskerLeftFunctor (X ⊗ Y))
    (whiskerLeftFunctor Y ⋙ whiskerLeftFunctor X) (fun Z ↦ (isoOfEq (tensorObj_assoc X Y Z)).hom)
    (fun i r Z Z' hi ↦ comp_isoOfEq_of_eq_divE (whiskerLeft_divE (X ⊗ Y) r Z' hi)
      ((congrArg (X ◁ ·) (whiskerLeft_divE Y r Z' hi)).trans
        (whiskerLeft_divE X r _ (Nat.add_lt_add_left hi Y.len |>.trans_le (by
          rw [tensor_len]; omega))))
      (by rw [tensor_len]; omega) _ _)
    (fun i r Z Z' hi ↦ comp_isoOfEq_of_eq_divF (whiskerLeft_divF (X ⊗ Y) r Z' hi)
      ((congrArg (X ◁ ·) (whiskerLeft_divF Y r Z' hi)).trans
        (whiskerLeft_divF X r _ (Nat.add_lt_add_left hi Y.len |>.trans_le (by
          rw [tensor_len]; omega))))
      (by rw [tensor_len]; omega) _ _) h

/-- Naturality of the left unitor. -/
theorem whiskerLeft_comp_leftUnitor {X X' : DotUqGlBullet K q n} (f : X ⟶ X') :
    𝟙_ (DotUqGlBullet K q n) ◁ f ≫ (λ_ X').hom = (λ_ X).hom ≫ f :=
  naturality_of_generators (whiskerLeftFunctor (𝟙_ (DotUqGlBullet K q n))) (𝟭 _)
    (fun X ↦ (isoOfEq (tensorUnit_tensorObj X)).hom)
    (fun _ r _ X' hi ↦ comp_isoOfEq_of_eq_divE (whiskerLeft_divE _ r X' hi) rfl
      (by rw [unit_len, Nat.zero_add]) _ _)
    (fun _ r _ X' hi ↦ comp_isoOfEq_of_eq_divF (whiskerLeft_divF _ r X' hi) rfl
      (by rw [unit_len, Nat.zero_add]) _ _) f

/-- Naturality of the right unitor. -/
theorem whiskerRight_comp_rightUnitor {X X' : DotUqGlBullet K q n} (f : X ⟶ X') :
    f ▷ 𝟙_ (DotUqGlBullet K q n) ≫ (ρ_ X').hom = (ρ_ X).hom ≫ f :=
  naturality_of_generators (whiskerRightFunctor (𝟙_ (DotUqGlBullet K q n))) (𝟭 _)
    (fun X ↦ (isoOfEq (tensorObj_tensorUnit X)).hom)
    (fun _ r _ X' hi ↦ comp_isoOfEq_of_eq_divE (divE_whiskerRight r X' _ hi) rfl rfl _ _)
    (fun _ r _ X' hi ↦ comp_isoOfEq_of_eq_divF (divF_whiskerRight r X' _ hi) rfl rfl _ _) f

private theorem whiskerRight_map_comp {X X' X'' : DotUqGlBullet K q n} (f : X ⟶ X')
    (g : X' ⟶ X'') (Y : DotUqGlBullet K q n) : (f ≫ g) ▷ Y = f ▷ Y ≫ g ▷ Y :=
  (whiskerRightFunctor Y).map_comp f g

private theorem whiskerLeft_map_comp (X : DotUqGlBullet K q n) {Y Y' Y'' : DotUqGlBullet K q n}
    (f : Y ⟶ Y') (g : Y' ⟶ Y'') : X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g :=
  (whiskerLeftFunctor X).map_comp f g

/-! ### The monoidal category -/

/-- The monoidal category $\dot{U}^n(\mathfrak{gl}_\bullet)$ (`arXiv:1210.6437v4`, §6.1):
concatenation of weights on objects and horizontal juxtaposition on morphisms. -/
instance instMonoidalCategory (q : K) (n : ℕ) : MonoidalCategory (DotUqGlBullet K q n) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y :=
    (congrArg₂ (· ≫ ·) ((whiskerRightFunctor Y).map_id X) ((whiskerLeftFunctor X).map_id Y)).trans
      (Category.id_comp _)
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    rw [tensorHom_eq, tensorHom_eq, tensorHom_eq, whiskerRight_map_comp, whiskerLeft_map_comp,
      Category.assoc, Category.assoc, ← Category.assoc (Y₁ ◁ f₂),
      whiskerLeft_comp_whiskerRight g₁ f₂, Category.assoc]
  whiskerLeft_id X Y := (whiskerLeftFunctor X).map_id Y
  id_whiskerRight X Y := (whiskerRightFunctor Y).map_id X
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    rw [tensorHom_eq, tensorHom_eq, tensorHom_eq, tensorHom_eq, whiskerRight_map_comp,
      whiskerLeft_map_comp, Category.assoc, Category.assoc,
      whiskerLeft_comp_associator, whiskerLeft_whiskerRight_comp_associator_assoc,
      whiskerRight_whiskerRight_comp_associator_assoc]
  leftUnitor_naturality f := whiskerLeft_comp_leftUnitor f
  rightUnitor_naturality f := whiskerRight_comp_rightUnitor f
  pentagon W X Y Z := by
    simp only [associator_def, whiskerLeft_isoOfEq_hom, isoOfEq_hom_whiskerRight,
      isoOfEq_hom_comp_isoOfEq_hom]
  triangle X Y := by
    rw [associator_def, rightUnitor_def, leftUnitor_def, isoOfEq_hom_whiskerRight, Iso.refl_hom]
    exact (congrArg (_ ≫ ·) ((whiskerLeftFunctor X).map_id Y)).trans (Category.comp_id _)

end DotUqGlBullet

end Papers.arxiv_1210_6437
