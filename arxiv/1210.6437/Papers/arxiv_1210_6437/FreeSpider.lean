/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.MonoidalIdealSpan
public import Papers.arxiv_1210_6437.StrictSpider

/-!
# The free spider category $\mathcal{FS}p(\mathrm{SL}_n)$

Defines the free $K$-linear pivotal category $\mathcal{FS}p(\mathrm{SL}_n)$
(`arXiv:1210.6437v4`, §2.1) as the quotient of `StrictSpider K n` by the tensor ideal that makes
the strict double-dual identity natural, and proves its universal property.

## Main definitions

* `FreeSpiderData K n D`: images in a $K$-linear pivotal category `D` of the generating objects
  $k^+$ and of the merge, split and tag vertices.
* `FreeSpiderData.toStrictFunctor`: the induced monoidal functor `StrictSpider K n ⥤ D`.
* `pivotalIdeal K n`, `FreeSpider K n`, `toFreeSpider K n`: the pivotal ideal, the quotient and
  the quotient functor.
* `FreeSpider.mergeGen`, `FreeSpider.splitGen`, `FreeSpider.tagUpLGen`, `FreeSpider.tagDownLGen`:
  the generating vertices.
* `FreeSpider.lift d`: the functor `FreeSpider K n ⥤ D` induced by `d : FreeSpiderData K n D`.

## Main results

* `FreeSpiderData.toStrictFunctor_mapDoubleRightDualIso`: `toStrictFunctor` carries the strict
  double-dual identity to the pivotal isomorphism of `D`.
* `FreeSpider.pivotalIsoApp_hom_eq`: the pivotal isomorphism of `FreeSpider K n` is the strict
  double-dual identity.
* `FreeSpider.liftMonoidal`, `FreeSpider.lift_isPivotal`: `FreeSpider.lift d` is monoidal and
  pivotal.

## Implementation notes

The universal property is proved by hand, since the pinned libraries have no free rigid or
pivotal category (see the implementation notes of `StrictSpider.lean`).
`FreeSpiderData.evalExpr` interprets the syntax `WebExpr` in a pivotal category `D`, sending a
list of strands to an iterated tensor product, and `FreeSpiderData.evalExpr_sound` checks the
relations `RigidWebRel`. Concatenation of lists is strictly associative and the tensor product
of `D` is not, so the comparison `FreeSpiderData.appendIso` and transports along equalities of
lists appear; they are confined to the private lemmas about `appendIso`, to `evalExpr_sound` and
to the monoidal structure of `FreeSpiderData.toStrictFunctor`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

section StrictSpiderEval

variable {K : Type u} [Field K] {n : ℕ}

/-! ### 1. Universal property of `StrictSpider K n` into a pivotal category -/

section StrictEval

variable {D : Type*} [Category* D] [Preadditive D] [Linear K D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [RigidCategory D] [PivotalCategory D]

/-- Data needed to interpret $\mathcal{FS}p(\mathrm{SL}_n)$ in a $K$-linear rigid pivotal
category `D`: images of the fundamental objects $1^+, \ldots, (n-1)^+$ and the four web
generators. -/
structure FreeSpiderData (K : Type u) (n : ℕ) (D : Type*)
    [Category* D] [MonoidalCategory D] [RigidCategory D] where
  /-- Target object assigned to each upward fundamental strand $k^+$. -/
  obj : StrandLabel n → D
  /-- Target morphism assigned to each merge generator $k^+ \otimes l^+ \to m^+$, where
  $k + l = m$. -/
  merge : ∀ k l m : StrandLabel n, k.val + l.val = m.val → (obj k ⊗ obj l ⟶ obj m)
  /-- Target morphism assigned to each split generator $m^+ \to k^+ \otimes l^+$, where
  $k + l = m$. -/
  split : ∀ m k l : StrandLabel n, k.val + l.val = m.val → (obj m ⟶ obj k ⊗ obj l)
  /-- Target morphism assigned to each upward tag generator $k^+ \to (l^+)^\vee$, where
  $k + l = n$. -/
  tagUpL : ∀ k l : StrandLabel n, k.val + l.val = n → (obj k ⟶ (obj l)ᘁ)
  /-- Target morphism assigned to each downward tag generator $(k^+)^\vee \to l^+$, where
  $k + l = n$. -/
  tagDownL : ∀ k l : StrandLabel n, k.val + l.val = n → ((obj k)ᘁ ⟶ obj l)

/-- Object assigned to a single oriented strand. -/
@[expose]
def FreeSpiderData.evalStrand (d : FreeSpiderData K n D) (s : Strand n) : D :=
  match s.dir with
  | .up => d.obj s.label
  | .down => (d.obj s.label)ᘁ

/-- Object assigned to a list of oriented strands (right-associated tensor product). -/
@[expose]
def FreeSpiderData.evalList (d : FreeSpiderData K n D) : List (Strand n) → D
  | [] => 𝟙_ D
  | s :: xs => d.evalStrand s ⊗ d.evalList xs

/-- Canonical isomorphism `evalList (xs ++ ys) ≅ evalList xs ⊗ evalList ys`. -/
@[expose]
def FreeSpiderData.appendIso (d : FreeSpiderData K n D) :
    ∀ (xs ys : List (Strand n)), d.evalList (xs ++ ys) ≅ d.evalList xs ⊗ d.evalList ys
  | [], ys => (λ_ (d.evalList ys)).symm
  | s :: xs, ys =>
    (Iso.refl (d.evalStrand s) ⊗ᵢ d.appendIso xs ys) ≪≫
      (α_ (d.evalStrand s) (d.evalList xs) (d.evalList ys)).symm

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_nil_hom (d : FreeSpiderData K n D) (ys : List (Strand n)) :
    (d.appendIso [] ys).hom = (λ_ (d.evalList ys)).inv := rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_nil_inv (d : FreeSpiderData K n D) (ys : List (Strand n)) :
    (d.appendIso [] ys).inv = (λ_ (d.evalList ys)).hom := rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_singleton (d : FreeSpiderData K n D) (s : Strand n)
    (ys : List (Strand n)) :
    (d.appendIso [s] ys).hom =
      d.evalStrand s ◁ (λ_ (d.evalList ys)).inv ≫
        (α_ (d.evalStrand s) (𝟙_ D) (d.evalList ys)).inv := by
  -- Unfold `appendIso [s] ys` from its inductive definition.
  change (Iso.refl (d.evalStrand s) ⊗ᵢ (λ_ (d.evalList ys)).symm).hom ≫
    (α_ (d.evalStrand s) (𝟙_ D) (d.evalList ys)).inv = _
  simp

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_singleton_inv (d : FreeSpiderData K n D) (s : Strand n)
    (ys : List (Strand n)) :
    (d.appendIso [s] ys).inv =
      (α_ (d.evalStrand s) (𝟙_ D) (d.evalList ys)).hom ≫
        d.evalStrand s ◁ (λ_ (d.evalList ys)).hom := by
  -- Unfold `(appendIso [s] ys).inv` from its inductive definition.
  change (α_ (d.evalStrand s) (𝟙_ D) (d.evalList ys)).hom ≫
    (Iso.refl (d.evalStrand s) ⊗ᵢ (λ_ (d.evalList ys)).symm).inv = _
  simp

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_pair_hom (d : FreeSpiderData K n D) (a b : Strand n)
    (ys : List (Strand n)) :
    (d.appendIso [a, b] ys).hom =
      d.evalStrand a ◁ (d.evalStrand b ◁ (λ_ (d.evalList ys)).inv ≫
        (α_ (d.evalStrand b) (𝟙_ D) (d.evalList ys)).inv) ≫
        (α_ (d.evalStrand a) (d.evalStrand b ⊗ 𝟙_ D) (d.evalList ys)).inv := by
  -- Unfold `appendIso [a, b] ys` by one cons step.
  change (Iso.refl (d.evalStrand a) ⊗ᵢ d.appendIso [b] ys).hom ≫
    (α_ (d.evalStrand a) (d.evalList [b]) (d.evalList ys)).inv = _
  rw [tensorIso_hom, Iso.refl_hom, id_tensorHom, appendIso_singleton]
  rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_pair_inv (d : FreeSpiderData K n D) (a b : Strand n)
    (ys : List (Strand n)) :
    (d.appendIso [a, b] ys).inv =
      (α_ (d.evalStrand a) (d.evalStrand b ⊗ 𝟙_ D) (d.evalList ys)).hom ≫
        d.evalStrand a ◁ ((α_ (d.evalStrand b) (𝟙_ D) (d.evalList ys)).hom ≫
          d.evalStrand b ◁ (λ_ (d.evalList ys)).hom) := by
  -- Unfold `(appendIso [a, b] ys).inv` by one cons step.
  change (α_ (d.evalStrand a) (d.evalList [b]) (d.evalList ys)).hom ≫
    (Iso.refl (d.evalStrand a) ⊗ᵢ d.appendIso [b] ys).inv = _
  rw [tensorIso_inv, Iso.refl_inv, id_tensorHom, appendIso_singleton_inv]
  rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem eqToIso_evalList_cons (d : FreeSpiderData K n D) (s : Strand n)
    {xs ys : List (Strand n)} (h : xs = ys) :
    (eqToIso (congrArg d.evalList (congrArg (List.cons s) h))).hom =
      d.evalStrand s ◁ (eqToIso (congrArg d.evalList h)).hom := by
  subst h
  simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id]
  rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_nil_right (d : FreeSpiderData K n D) :
    ∀ xs : List (Strand n),
      (eqToIso (congrArg d.evalList (List.append_nil xs))).hom ≫ (ρ_ (d.evalList xs)).inv =
        (d.appendIso xs []).hom
  | [] => by
    -- Unfold `appendIso [] []` to `(λ_ (𝟙_ D)).symm` and `d.evalList []` to `𝟙_ D`.
    change (eqToIso rfl).hom ≫ (ρ_ (𝟙_ D)).inv = (λ_ (𝟙_ D)).inv
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
    monoidal
  | s :: xs => by
    have ih := appendIso_nil_right d xs
    have hcast : (eqToIso (congrArg d.evalList (List.append_nil (s :: xs)))).hom =
        d.evalStrand s ◁ (eqToIso (congrArg d.evalList (List.append_nil xs))).hom :=
      eqToIso_evalList_cons d s (List.append_nil xs)
    rw [hcast]
    -- Unfold `d.evalList (s :: xs)` and `d.appendIso (s :: xs) []` by one cons step.
    change d.evalStrand s ◁ (eqToIso (congrArg d.evalList (List.append_nil xs))).hom ≫
        (ρ_ (d.evalStrand s ⊗ d.evalList xs)).inv =
      (Iso.refl (d.evalStrand s) ⊗ᵢ d.appendIso xs []).hom ≫
        (α_ (d.evalStrand s) (d.evalList xs) (𝟙_ D)).inv
    have hru : (ρ_ (d.evalStrand s ⊗ d.evalList xs)).inv =
        d.evalStrand s ◁ (ρ_ (d.evalList xs)).inv ≫
          (α_ (d.evalStrand s) (d.evalList xs) (𝟙_ D)).inv := by
      monoidal
    rw [hru, ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    simp only [tensorIso_hom, Iso.refl_hom, id_tensorHom]
    rfl

omit [Field K] [Preadditive D] [Linear K D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [PivotalCategory D] in
private theorem appendIso_assoc (d : FreeSpiderData K n D) :
    ∀ (xs ys zs : List (Strand n)),
      (eqToIso (congrArg d.evalList (List.append_assoc xs ys zs))).hom ≫
        (d.appendIso xs (ys ++ zs)).hom ≫
        (d.evalList xs ◁ (d.appendIso ys zs).hom) ≫
        (α_ (d.evalList xs) (d.evalList ys) (d.evalList zs)).inv =
      (d.appendIso (xs ++ ys) zs).hom ≫
        ((d.appendIso xs ys).hom ▷ d.evalList zs)
  | [], ys, zs => by
    simp only [List.nil_append, eqToIso_refl, Iso.refl_hom, Category.id_comp,
      FreeSpiderData.appendIso, FreeSpiderData.evalList, Iso.symm_hom]
    rw [← leftUnitor_inv_naturality_assoc, leftUnitor_tensor_inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  | s :: xs, ys, zs => by
    have ih := appendIso_assoc d xs ys zs
    have hcast : (eqToIso (congrArg d.evalList (List.append_assoc (s :: xs) ys zs))).hom =
        d.evalStrand s ◁ (eqToIso (congrArg d.evalList (List.append_assoc xs ys zs))).hom :=
      eqToIso_evalList_cons d s (List.append_assoc xs ys zs)
    rw [hcast]
    simp only [List.cons_append, FreeSpiderData.appendIso, FreeSpiderData.evalList,
      Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, id_tensorHom]
    have hih := congrArg (d.evalStrand s ◁ ·) ih
    simp only [MonoidalCategory.whiskerLeft_comp] at hih
    calc
      _ = (d.evalStrand s ◁ (eqToIso _).hom ≫
            d.evalStrand s ◁ (d.appendIso xs (ys ++ zs)).hom ≫
            d.evalStrand s ◁ (d.evalList xs ◁ (d.appendIso ys zs).hom) ≫
            d.evalStrand s ◁ (α_ (d.evalList xs) (d.evalList ys) (d.evalList zs)).inv) ≫
            (α_ (d.evalStrand s) (d.evalList xs ⊗ d.evalList ys) (d.evalList zs)).inv ≫
            ((α_ (d.evalStrand s) (d.evalList xs) (d.evalList ys)).inv ▷ d.evalList zs) := by
          simp only [Category.assoc, pentagon_inv, associator_inv_naturality_right_assoc]
      _ = (d.evalStrand s ◁ (d.appendIso (xs ++ ys) zs).hom ≫
            d.evalStrand s ◁ ((d.appendIso xs ys).hom ▷ d.evalList zs)) ≫
            (α_ (d.evalStrand s) (d.evalList xs ⊗ d.evalList ys) (d.evalList zs)).inv ≫
            ((α_ (d.evalStrand s) (d.evalList xs) (d.evalList ys)).inv ▷ d.evalList zs) := by
          rw [hih]
      _ = _ := by
          simp only [Category.assoc, associator_inv_naturality_middle_assoc,
            MonoidalCategory.comp_whiskerRight]

/-- Exact pairing in `D` between `d.evalStrand s` and `d.evalStrand s.dual`. -/
@[expose, instance_reducible]
def FreeSpiderData.strandPairing (d : FreeSpiderData K n D) (s : Strand n) :
    ExactPairing (d.evalStrand s) (d.evalStrand s.dual) :=
  match s with
  | ⟨k, .up⟩ => HasRightDual.exact (X := d.obj k)
  | ⟨k, .down⟩ => pivotalExactPairing (d.obj k)

/-- Evaluation of a single generator in `D`. -/
@[expose]
def FreeSpiderData.evalGen (d : FreeSpiderData K n D) :
    ∀ {xs ys}, WebGen n xs ys → (d.evalList xs ⟶ d.evalList ys)
  | _, _, .merge k l m h => (d.obj k ◁ (ρ_ (d.obj l)).hom) ≫ d.merge k l m h ≫ (ρ_ (d.obj m)).inv
  | _, _, .split m k l h => (ρ_ (d.obj m)).hom ≫ d.split m k l h ≫ (d.obj k ◁ (ρ_ (d.obj l)).inv)
  | _, _, .tagUpL k l h => (ρ_ (d.obj k)).hom ≫ d.tagUpL k l h ≫ (ρ_ (d.obj l)ᘁ).inv
  | _, _, .tagDownL k l h => (ρ_ (d.obj k)ᘁ).hom ≫ d.tagDownL k l h ≫ (ρ_ (d.obj l)).inv
  | _, _, .ev s =>
    letI := d.strandPairing s
    (d.evalStrand s.dual ◁ (ρ_ (d.evalStrand s)).hom) ≫ ε_ (d.evalStrand s) (d.evalStrand s.dual)
  | _, _, .coev s =>
    letI := d.strandPairing s
    η_ (d.evalStrand s) (d.evalStrand s.dual) ≫ (d.evalStrand s ◁ (ρ_ (d.evalStrand s.dual)).inv)

/-- Evaluation of a formal `WebExpr` in `D`. -/
@[expose]
def FreeSpiderData.evalExpr (d : FreeSpiderData K n D) :
    ∀ {xs ys}, WebExpr K n xs ys → (d.evalList xs ⟶ d.evalList ys)
  | _, _, .gen g => d.evalGen g
  | xs, _, .id _ => 𝟙 (d.evalList xs)
  | _, _, .comp f g => d.evalExpr f ≫ d.evalExpr g
  | _, _, .tensor f g =>
    (d.appendIso _ _).hom ≫ (d.evalExpr f ⊗ₘ d.evalExpr g) ≫ (d.appendIso _ _).inv
  | _, _, .zero _ _ => 0
  | _, _, .add f g => d.evalExpr f + d.evalExpr g
  | _, _, .neg f => -d.evalExpr f
  | _, _, .smul c f => c • d.evalExpr f

omit [MonoidalPreadditive D] [MonoidalLinear K D] in
private theorem evalExpr_cast (d : FreeSpiderData K n D)
    {xs xs' ys ys' : List (Strand n)} (hx : xs = xs') (hy : ys = ys')
    (e : WebExpr K n xs ys) :
    d.evalExpr (e.cast hx hy) =
      (eqToIso (congrArg d.evalList hx)).inv ≫ d.evalExpr e ≫
        (eqToIso (congrArg d.evalList hy)).hom := by
  subst hx; subst hy; simp

/-- Evaluation of web expressions respects the relations of a rigid monoidal category. -/
theorem FreeSpiderData.evalExpr_sound (d : FreeSpiderData K n D)
    {xs ys : List (Strand n)} {e₁ e₂ : WebExpr K n xs ys}
    (h : RigidWebRel K n e₁ e₂) : d.evalExpr e₁ = d.evalExpr e₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp_congr _ _ ih1 ih2 => simp [evalExpr, ih1, ih2]
  | tensor_congr _ _ ih1 ih2 => simp [evalExpr, ih1, ih2]
  | add_congr _ _ ih1 ih2 => simp [evalExpr, ih1, ih2]
  | neg_congr _ ih => simp [evalExpr, ih]
  | smul_congr c _ ih => simp [evalExpr, ih]
  | comp_assoc => simp [evalExpr, Category.assoc]
  | id_comp => simp [evalExpr]
  | comp_id => simp [evalExpr]
  | add_assoc => simp [evalExpr, add_assoc]
  | add_comm => simp [evalExpr, add_comm]
  | zero_add => simp [evalExpr]
  | neg_add_cancel => simp [evalExpr]
  | one_smul => simp [evalExpr]
  | mul_smul => simp [evalExpr, mul_smul]
  | smul_add => simp [evalExpr]
  | add_smul => simp [evalExpr, add_smul]
  | zero_smul => simp [evalExpr]
  | smul_zero => simp [evalExpr]
  | comp_add => simp [evalExpr]
  | add_comp => simp [evalExpr]
  | comp_zero => simp [evalExpr]
  | zero_comp => simp [evalExpr]
  | comp_smul => simp [evalExpr]
  | smul_comp => simp [evalExpr]
  | tensor_add => simp [evalExpr, MonoidalPreadditive.tensor_add]
  | add_tensor => simp [evalExpr, MonoidalPreadditive.add_tensor]
  | tensor_zero => simp [evalExpr]
  | zero_tensor => simp [evalExpr]
  | tensor_smul => simp [evalExpr, tensorHom_def]
  | smul_tensor => simp [evalExpr, tensorHom_def]
  | tensor_id => simp [evalExpr]
  | interchange =>
    simp [evalExpr, Category.assoc, ← tensorHom_comp_tensorHom_assoc]
  | @tensor_assoc xs₁ ys₁ xs₂ ys₂ xs₃ ys₃ f g h =>
    rw [evalExpr_cast, evalExpr, evalExpr, evalExpr, evalExpr]
    have hL := appendIso_assoc d xs₁ xs₂ xs₃
    have hR := appendIso_assoc d ys₁ ys₂ ys₃
    have hL' : (eqToIso (congrArg d.evalList (List.append_assoc xs₁ xs₂ xs₃))).inv ≫
        (d.appendIso (xs₁ ++ xs₂) xs₃).hom ≫ ((d.appendIso xs₁ xs₂).hom ▷ d.evalList xs₃) =
        (d.appendIso xs₁ (xs₂ ++ xs₃)).hom ≫ (d.evalList xs₁ ◁ (d.appendIso xs₂ xs₃).hom) ≫
          (α_ _ _ _).inv := by
      rw [Iso.inv_comp_eq]; exact hL.symm
    have hR' : ((d.appendIso ys₁ ys₂).inv ▷ d.evalList ys₃) ≫ (d.appendIso (ys₁ ++ ys₂) ys₃).inv ≫
        (eqToIso (congrArg d.evalList (List.append_assoc ys₁ ys₂ ys₃))).hom =
        (α_ _ _ _).hom ≫ (d.evalList ys₁ ◁ (d.appendIso ys₂ ys₃).inv) ≫
          (d.appendIso ys₁ (ys₂ ++ ys₃)).inv := by
      rw [← cancel_epi ((d.appendIso (ys₁ ++ ys₂) ys₃).hom ≫
          ((d.appendIso ys₁ ys₂).hom ▷ d.evalList ys₃))]
      simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.hom_inv_id_assoc]
      rw [← Category.assoc _ ((d.appendIso ys₁ ys₂).hom ▷ _), ← hR]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
    calc
      _ = ((eqToIso (congrArg d.evalList (List.append_assoc xs₁ xs₂ xs₃))).inv ≫
            (d.appendIso (xs₁ ++ xs₂) xs₃).hom ≫ ((d.appendIso xs₁ xs₂).hom ▷ d.evalList xs₃)) ≫
            ((d.evalExpr f ⊗ₘ d.evalExpr g) ⊗ₘ d.evalExpr h) ≫
            (((d.appendIso ys₁ ys₂).inv ▷ d.evalList ys₃) ≫
              (d.appendIso (ys₁ ++ ys₂) ys₃).inv ≫
              (eqToIso (congrArg d.evalList (List.append_assoc ys₁ ys₂ ys₃))).hom) := by
          simp only [Category.assoc, tensorHom_def, MonoidalCategory.comp_whiskerRight]
          rw [whisker_exchange_assoc (d.appendIso ys₁ ys₂).inv (d.evalExpr h)]
      _ = (d.appendIso xs₁ (xs₂ ++ xs₃)).hom ≫ (d.evalList xs₁ ◁ (d.appendIso xs₂ xs₃).hom) ≫
            ((α_ _ _ _).inv ≫ ((d.evalExpr f ⊗ₘ d.evalExpr g) ⊗ₘ d.evalExpr h) ≫
              (α_ _ _ _).hom) ≫
            (d.evalList ys₁ ◁ (d.appendIso ys₂ ys₃).inv) ≫
            (d.appendIso ys₁ (ys₂ ++ ys₃)).inv := by
          rw [hL', hR']; simp only [Category.assoc]
      _ = _ := by
          rw [associator_naturality, Iso.inv_hom_id_assoc]
          simp only [Category.assoc, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
          rw [← whisker_exchange_assoc (d.evalExpr f) (d.appendIso xs₂ xs₃).hom]
  | tensor_unit_left f =>
    simp [evalExpr, appendIso, evalList]
  | @tensor_unit_right xs₁ ys₁ f =>
    rw [evalExpr_cast, evalExpr, evalExpr]
    have h1 := appendIso_nil_right d xs₁
    have h2 := appendIso_nil_right d ys₁
    have h3 : (d.appendIso ys₁ []).inv ≫
        (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom =
        (ρ_ (d.evalList ys₁)).hom := by
      apply (cancel_epi (d.appendIso ys₁ []).hom).mp
      rw [Iso.hom_inv_id_assoc]
      have hcomp : ((eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom ≫
          (ρ_ (d.evalList ys₁)).inv) ≫ (ρ_ (d.evalList ys₁)).hom =
          (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom := by
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (congrArg (· ≫ (ρ_ (d.evalList ys₁)).hom) h2.symm).trans hcomp |>.symm
    have h4 : (eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
        (d.appendIso xs₁ []).hom = (ρ_ (d.evalList xs₁)).inv := by
      have hcomp : (eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
          ((eqToIso (congrArg d.evalList (List.append_nil xs₁))).hom ≫
            (ρ_ (d.evalList xs₁)).inv) = (ρ_ (d.evalList xs₁)).inv := by
        rw [Iso.inv_hom_id_assoc]
      exact (congrArg ((eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫ ·)
        h1.symm).trans hcomp
    have hstep1 : (eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
        ((d.appendIso xs₁ []).hom ≫ (d.evalExpr f ⊗ₘ 𝟙 (d.evalList [])) ≫
          (d.appendIso ys₁ []).inv) ≫
        (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom =
        ((eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
          (d.appendIso xs₁ []).hom) ≫ (d.evalExpr f ⊗ₘ 𝟙 (d.evalList [])) ≫
          ((d.appendIso ys₁ []).inv ≫
            (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom) := by
      simp only [Category.assoc]
    have hstep2 : ((eqToIso (congrArg d.evalList (List.append_nil xs₁))).inv ≫
          (d.appendIso xs₁ []).hom) ≫ (d.evalExpr f ⊗ₘ 𝟙 (d.evalList [])) ≫
          ((d.appendIso ys₁ []).inv ≫
            (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom) =
        (ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (𝟙_ D)) ≫
          (ρ_ (d.evalList ys₁)).hom := by
      calc
        _ = (ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (d.evalList [])) ≫
              ((d.appendIso ys₁ []).inv ≫
                (eqToIso (congrArg d.evalList (List.append_nil ys₁))).hom) :=
            congrArg (· ≫ _) h4
        _ = (ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (𝟙_ D)) ≫
              (ρ_ (d.evalList ys₁)).hom :=
            congrArg ((ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (𝟙_ D)) ≫ ·) h3
    calc
      _ = (ρ_ (d.evalList xs₁)).inv ≫ (d.evalExpr f ⊗ₘ 𝟙 (𝟙_ D)) ≫
            (ρ_ (d.evalList ys₁)).hom := hstep1.trans hstep2
      _ = d.evalExpr f := by
          rw [tensorHom_id, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  | snake_left s =>
    let := d.strandPairing s
    have hsn := ExactPairing.evaluation_coevaluation (X := d.evalStrand s)
      (Y := d.evalStrand s.dual)
    simp only [evalExpr, evalExpr_cast, appendIso_nil_hom, appendIso_singleton,
      appendIso_singleton_inv, appendIso_pair_inv, eqToIso_refl, Iso.refl_inv,
      Category.id_comp]
    dsimp only [evalGen, evalList]
    calc
      _ = (ρ_ (d.evalStrand s)).hom ≫
            ((λ_ (d.evalStrand s)).inv ≫
              (η_ (d.evalStrand s) (d.evalStrand s.dual) ▷ d.evalStrand s ≫
                (α_ (d.evalStrand s) (d.evalStrand s.dual) (d.evalStrand s)).hom ≫
                d.evalStrand s ◁ ε_ (d.evalStrand s) (d.evalStrand s.dual)) ≫
              (ρ_ (d.evalStrand s)).hom) ≫ (ρ_ (d.evalStrand s)).inv := by
          simp only [tensorHom_def]; monoidal
      _ = 𝟙 _ := by rw [hsn]; simp
  | snake_right s =>
    let := d.strandPairing s
    have hsn := ExactPairing.coevaluation_evaluation (X := d.evalStrand s)
      (Y := d.evalStrand s.dual)
    simp only [evalExpr, evalExpr_cast, appendIso_nil_inv, appendIso_singleton,
      appendIso_singleton_inv, appendIso_pair_hom, eqToIso_refl, Iso.refl_hom,
      Category.comp_id]
    dsimp only [evalGen, evalList]
    calc
      _ = (ρ_ (d.evalStrand s.dual)).hom ≫
            ((ρ_ (d.evalStrand s.dual)).inv ≫
              (d.evalStrand s.dual ◁ η_ (d.evalStrand s) (d.evalStrand s.dual) ≫
                (α_ (d.evalStrand s.dual) (d.evalStrand s) (d.evalStrand s.dual)).inv ≫
                ε_ (d.evalStrand s) (d.evalStrand s.dual) ▷ d.evalStrand s.dual) ≫
              (λ_ (d.evalStrand s.dual)).hom) ≫ (ρ_ (d.evalStrand s.dual)).inv := by
          simp only [tensorHom_def]; monoidal
      _ = 𝟙 _ := by rw [hsn]; simp

/-- The $K$-linear strong monoidal functor `StrictSpider K n ⥤ D` induced by `FreeSpiderData`. -/
@[expose, simps obj]
def FreeSpiderData.toStrictFunctor (d : FreeSpiderData K n D) : StrictSpider K n ⥤ D where
  obj X := d.evalList X.strands
  map f := Quotient.liftOn f d.evalExpr (fun _ _ h ↦ d.evalExpr_sound h)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ ↦ rfl

private theorem toStrictFunctor_map_eqToIso (d : FreeSpiderData K n D)
    {X Y : StrictSpider K n} (h : X = Y) :
    d.toStrictFunctor.map (eqToIso h).hom =
      (eqToIso (congrArg d.toStrictFunctor.obj h)).hom := by
  subst h; simp

instance (d : FreeSpiderData K n D) : d.toStrictFunctor.Additive where
  map_add {X Y} {f g} := Quotient.inductionOn₂ f g fun a b ↦ by
    rfl

instance (d : FreeSpiderData K n D) : d.toStrictFunctor.Linear K where
  map_smul f c := Quotient.inductionOn f fun a ↦ by
    rfl

instance (d : FreeSpiderData K n D) : d.toStrictFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ D)
      μIso X Y := (d.appendIso X.strands Y.strands).symm
      μIso_hom_natural_left f Z := Quotient.inductionOn f fun a ↦ by
        -- Unfold `μIso` (`(d.appendIso _ _).symm`) and `toStrictFunctor.map` on `whiskerRight`.
        change (d.evalExpr a ▷ d.evalList Z.strands) ≫ (d.appendIso _ _).inv =
          (d.appendIso _ _).inv ≫
            ((d.appendIso _ _).hom ≫ (d.evalExpr a ⊗ₘ 𝟙 _) ≫ (d.appendIso _ _).inv)
        simp
      μIso_hom_natural_right Z f := Quotient.inductionOn f fun a ↦ by
        -- Unfold `μIso` (`(d.appendIso _ _).symm`) and `toStrictFunctor.map` on `whiskerLeft`.
        change (d.evalList Z.strands ◁ d.evalExpr a) ≫ (d.appendIso _ _).inv =
          (d.appendIso _ _).inv ≫
            ((d.appendIso _ _).hom ≫ (𝟙 _ ⊗ₘ d.evalExpr a) ≫ (d.appendIso _ _).inv)
        simp
      associativity X Y Z := by
        have h := appendIso_assoc d X.strands Y.strands Z.strands
        have h' : d.toStrictFunctor.map (α_ X Y Z).hom =
            (eqToIso (congrArg d.evalList (List.append_assoc X.strands Y.strands Z.strands))).hom :=
          toStrictFunctor_map_eqToIso d (congrArg StrictSpider.mk (List.append_assoc _ _ _))
        have hgoal : (d.appendIso X.strands Y.strands).inv ▷ d.evalList Z.strands ≫
            (d.appendIso (X.strands ++ Y.strands) Z.strands).inv ≫
            (eqToIso (congrArg d.evalList (List.append_assoc X.strands Y.strands Z.strands))).hom =
          (α_ (d.evalList X.strands) (d.evalList Y.strands) (d.evalList Z.strands)).hom ≫
            d.evalList X.strands ◁ (d.appendIso Y.strands Z.strands).inv ≫
            (d.appendIso X.strands (Y.strands ++ Z.strands)).inv := by
          apply (cancel_epi ((d.appendIso (X.strands ++ Y.strands) Z.strands).hom ≫
              ((d.appendIso X.strands Y.strands).hom ▷ d.evalList Z.strands))).mp
          simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
          rw [Iso.hom_inv_id_assoc, ← Category.assoc _ ((d.appendIso X.strands Y.strands).hom ▷ _),
            ← h]
          simp only [Category.assoc, Iso.inv_hom_id_assoc,
            ← MonoidalCategory.whiskerLeft_comp_assoc,
            Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
        rw [h']
        exact hgoal
      left_unitality X := by
        -- Unfold `εIso` (`Iso.refl`), `μIso` (`λ_`), and `toStrictFunctor.map (λ_ X).hom`.
        change (λ_ (d.evalList X.strands)).hom =
          (𝟙 (𝟙_ D) ▷ d.evalList X.strands) ≫ (λ_ (d.evalList X.strands)).hom ≫
            𝟙 (d.evalList X.strands)
        simp
      right_unitality X := by
        have h := appendIso_nil_right d X.strands
        have h' : d.toStrictFunctor.map (ρ_ X).hom =
            (eqToIso (congrArg d.evalList (List.append_nil X.strands))).hom :=
          toStrictFunctor_map_eqToIso d (congrArg StrictSpider.mk (List.append_nil _))
        have hgoal : (ρ_ (d.evalList X.strands)).hom =
            (d.appendIso X.strands []).inv ≫
              (eqToIso (congrArg d.evalList (List.append_nil X.strands))).hom := by
          apply (cancel_epi (d.appendIso X.strands []).hom).mp
          rw [Iso.hom_inv_id_assoc]
          have hcomp : ((eqToIso (congrArg d.evalList (List.append_nil X.strands))).hom ≫
              (ρ_ (d.evalList X.strands)).inv) ≫ (ρ_ (d.evalList X.strands)).hom =
              (eqToIso (congrArg d.evalList (List.append_nil X.strands))).hom := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact (congrArg (· ≫ (ρ_ (d.evalList X.strands)).hom) h.symm).trans hcomp
        -- Unfold `εIso` (`Iso.refl`) and `μIso` (`(d.appendIso X.strands []).inv`).
        change (ρ_ (d.evalList X.strands)).hom =
          (d.evalList X.strands ◁ 𝟙 (𝟙_ D)) ≫ (d.appendIso X.strands []).inv ≫
            d.toStrictFunctor.map (ρ_ X).hom
        rw [h', MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact hgoal }

private theorem toStrictFunctor_mapDoubleRightDualIso_nil (d : FreeSpiderData K n D) :
    (eqToIso (congrArg d.toStrictFunctor.obj
        (StrictSpider.doubleRightDual_eq (⟨[]⟩ : StrictSpider K n)).symm)).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso (⟨[]⟩ : StrictSpider K n)).hom =
      (pivotalIsoApp (d.toStrictFunctor.obj (⟨[]⟩ : StrictSpider K n))).hom := by
  -- Unfold `eqToIso rfl` to `𝟙 _` and `d.toStrictFunctor.obj ⟨[]⟩` to `𝟙_ D`.
  change 𝟙 _ ≫ (d.toStrictFunctor.mapDoubleRightDualIso (⟨[]⟩ : StrictSpider K n)).hom =
    (pivotalIsoApp (𝟙_ D)).hom
  rw [Category.id_comp, pivotalIsoApp_unit_hom, doubleRightDualFunctor_ε_eq_rightAdjointMate,
    Functor.mapDoubleRightDualIso_hom]
  set uD := rightDualIso (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit
  have hδ0 : (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).hom = uD.inv := by
    apply @ExactPairing.rightHom_ext _ _ _ (d.toStrictFunctor.obj ⟨[]⟩)
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩)).rightDual
      (d.toStrictFunctor.obj ⟨[]⟩ᘁ)
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩)).exact _ _
    rw [@Functor.mapRightDualIso_hom_whiskerRight_evaluation _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))]
    have hu := ExactPairing.rightDualIso_hom_whiskerRight_evaluation
      (RightRigidCategory.rightDual (𝟙_ D)).exact exactPairingUnit
    have hu' : uD.inv ▷ (𝟙_ D) ≫
        @ExactPairing.evaluation _ _ _ (𝟙_ D) (RightRigidCategory.rightDual (𝟙_ D)).rightDual
          (RightRigidCategory.rightDual (𝟙_ D)).exact = (λ_ (𝟙_ D)).hom := by
      rw [← hu, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
      exact (unitors_equal (C := D)).symm
    have hid : d.toStrictFunctor.map (𝟙 (𝟙_ (StrictSpider K n))) = 𝟙 (𝟙_ D) :=
      CategoryTheory.Functor.map_id d.toStrictFunctor (𝟙_ (StrictSpider K n))
    -- Unfold `μ`, `ε`, and `StrictSpider` unit evaluation on `⟨[]⟩` to `λ_ (𝟙_ D)`.
    change (λ_ (𝟙_ D)).hom ≫ d.toStrictFunctor.map (𝟙 (𝟙_ (StrictSpider K n))) ≫
      𝟙 (𝟙_ D) = uD.inv ▷ (𝟙_ D) ≫
        @ExactPairing.evaluation _ _ _ (𝟙_ D) (RightRigidCategory.rightDual (𝟙_ D)).rightDual
          (RightRigidCategory.rightDual (𝟙_ D)).exact
    rw [hu', hid]
    -- Identify `d.toStrictFunctor.obj ⟨[]⟩` with `𝟙_ D` after rewriting `hu'` and `hid`.
    change (λ_ (𝟙_ D)).hom ≫ 𝟙 (𝟙_ D) ≫ 𝟙 (𝟙_ D) = (λ_ (𝟙_ D)).hom
    simp
  have hδ0inv : (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).inv = uD.hom := by
    apply (cancel_epi (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).hom).mp
    rw [Iso.hom_inv_id, hδ0]
    exact uD.inv_hom_id.symm
  -- Unfold `mapRightDualIso` and `rightAdjointMate` on `⟨[]⟩` to rewrite with `hδ0, hδ0inv`.
  change (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
      (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
      (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).hom ≫
      (@rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))
        (@Functor.mapRightDualIso _ _ _ _ _ _ d.toStrictFunctor _
          (⟨[]⟩ : StrictSpider K n) (RightRigidCategory.rightDual (⟨[]⟩ : StrictSpider K n))
          (RightRigidCategory.rightDual (d.toStrictFunctor.obj ⟨[]⟩))).inv) =
    uD.inv ≫ (@rightAdjointMate _ _ _ _ _ (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual (𝟙_ D)) uD.hom)
  rw [hδ0, hδ0inv]
  rfl

private theorem toStrictFunctor_mapRightDualIso_up (d : FreeSpiderData K n D)
    (k : StrandLabel n) :
    (d.toStrictFunctor.mapRightDualIso ⟨[.up k]⟩).hom =
      (ρ_ (d.obj k)ᘁ).hom ≫ ((ρ_ (d.obj k)).hom)ᘁ := by
  apply ExactPairing.rightHom_ext (X := d.toStrictFunctor.obj ⟨[.up k]⟩)
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    StrictSpider.eval_singleton (K := K) (.up k)]
  -- Unfold `μ d.toStrictFunctor`, `d.evalExpr (.gen (.ev _))`, and `ε d.toStrictFunctor`.
  change (d.appendIso [.down k] [.up k]).inv ≫
    ((d.obj k)ᘁ ◁ (ρ_ (d.obj k)).hom ≫ ε_ (d.obj k)
      (d.obj k)ᘁ) ≫ 𝟙 (𝟙_ D) =
    ((ρ_ (d.obj k)ᘁ).hom ≫ ((ρ_ (d.obj k)).hom)ᘁ) ▷
      (d.obj k ⊗ 𝟙_ D) ≫ ε_ _ _
  rw [appendIso_singleton_inv]
  dsimp only [FreeSpiderData.evalList, FreeSpiderData.evalStrand]
  simp only [Category.comp_id, MonoidalCategory.comp_whiskerRight,
    Category.assoc, rightAdjointMate_comp_evaluation]
  monoidal

private theorem toStrictFunctor_mapRightDualIso_down (d : FreeSpiderData K n D)
    (k : StrandLabel n) :
    (d.toStrictFunctor.mapRightDualIso ⟨[.down k]⟩).hom =
      (ρ_ (d.obj k)).hom ≫ (pivotalIsoApp (d.obj k)).hom ≫
        ((ρ_ (d.obj k)ᘁ).hom)ᘁ := by
  apply ExactPairing.rightHom_ext (X := d.toStrictFunctor.obj ⟨[.down k]⟩)
  rw [Functor.mapRightDualIso_hom_whiskerRight_evaluation,
    StrictSpider.eval_singleton (K := K) (.down k)]
  -- Unfold `μ d.toStrictFunctor`, `d.evalExpr (.gen (.ev _))`, and `ε d.toStrictFunctor`.
  change (d.appendIso [.up k] [.down k]).inv ≫
    ((d.obj k ◁ (ρ_ (d.obj k)ᘁ).hom) ≫
      @ExactPairing.evaluation _ _ _ (d.obj k)ᘁ (d.obj k)
        (pivotalExactPairing (d.obj k))) ≫ 𝟙 (𝟙_ D) =
    ((ρ_ (d.obj k)).hom ≫ (pivotalIsoApp (d.obj k)).hom ≫
      ((ρ_ (d.obj k)ᘁ).hom)ᘁ) ▷ ((d.obj k)ᘁ ⊗ 𝟙_ D) ≫ ε_ _ _
  rw [appendIso_singleton_inv, pivotalExactPairing_evaluation]
  dsimp only [FreeSpiderData.evalList, FreeSpiderData.evalStrand]
  simp only [Category.comp_id, MonoidalCategory.comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc]
  monoidal

private theorem toStrictFunctor_mapDoubleRightDualIso_single (d : FreeSpiderData K n D)
    (t : Strand n) :
    (eqToIso (congrArg d.toStrictFunctor.obj
        (StrictSpider.doubleRightDual_eq ⟨[t]⟩).symm)).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso ⟨[t]⟩).hom =
      (pivotalIsoApp (d.toStrictFunctor.obj ⟨[t]⟩)).hom := by
  rw [Functor.mapDoubleRightDualIso_hom]
  rcases t with ⟨k, dir⟩
  cases dir with
  | up =>
    have h1 := toStrictFunctor_mapRightDualIso_up d k
    have h2 := toStrictFunctor_mapRightDualIso_down d k
    have h1inv : (d.toStrictFunctor.mapRightDualIso ⟨[.up k]⟩).inv =
        ((ρ_ (d.obj k)).inv)ᘁ ≫ (ρ_ (d.obj k)ᘁ).inv := by
      apply (cancel_epi (d.toStrictFunctor.mapRightDualIso ⟨[.up k]⟩).hom).mp
      rw [Iso.hom_inv_id, h1]
      -- Expose explicit `rightAdjointMate` notation after rewriting `h1`.
      change 𝟙 _ = ((ρ_ (d.obj k)ᘁ).hom ≫
          rightAdjointMate (ρ_ (d.obj k)).hom) ≫
        rightAdjointMate (ρ_ (d.obj k)).inv ≫ (ρ_ (d.obj k)ᘁ).inv
      simp [Category.assoc, ← comp_rightAdjointMate_assoc, rightAdjointMate_id]
    -- Unfold `eqToIso rfl` to `𝟙 _` and `d.toStrictFunctor.obj ⟨[k⁺]⟩` to `d.obj _ ⊗ 𝟙_ D`.
    change 𝟙 _ ≫ (d.toStrictFunctor.mapRightDualIso ⟨[.down k]⟩).hom ≫
        ((d.toStrictFunctor.mapRightDualIso ⟨[.up k]⟩).inv)ᘁ =
      (pivotalIsoApp (d.obj k ⊗ 𝟙_ D)).hom
    rw [Category.id_comp, h2, h1inv]
    -- Align the `rightAdjointMate` target after substituting `h2` and `h1inv`.
    change ((ρ_ (d.obj k)).hom ≫ (pivotalIsoApp (d.obj k)).hom ≫
        ((ρ_ (d.obj k)ᘁ).hom)ᘁ) ≫
        (((ρ_ (d.obj k)).inv)ᘁ ≫ (ρ_ (d.obj k)ᘁ).inv)ᘁ =
      (pivotalIsoApp (d.obj k ⊗ 𝟙_ D)).hom
    simp only [comp_rightAdjointMate, Category.assoc]
    have hρ := pivotalIsoApp_hom_naturality (ρ_ (d.obj k)).hom
    have hcancel1 : ((ρ_ (d.obj k)ᘁ).hom)ᘁ ≫ ((ρ_ (d.obj k)ᘁ).inv)ᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
    rw [← Category.assoc (((ρ_ (d.obj k)ᘁ).hom)ᘁ), hcancel1, Category.id_comp,
      ← Category.assoc ((ρ_ (d.obj k)).hom), hρ, Category.assoc,
      ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id, Category.comp_id]
  | down =>
    have h1 := toStrictFunctor_mapRightDualIso_down d k
    have h2 := toStrictFunctor_mapRightDualIso_up d k
    have h1inv : (d.toStrictFunctor.mapRightDualIso ⟨[.down k]⟩).inv =
        ((ρ_ (d.obj k)ᘁ).inv)ᘁ ≫ (pivotalIsoApp (d.obj k)).inv ≫
          (ρ_ (d.obj k)).inv := by
      apply (cancel_epi (d.toStrictFunctor.mapRightDualIso ⟨[.down k]⟩).hom).mp
      rw [Iso.hom_inv_id, h1]
      -- Expose explicit `rightAdjointMate` notation after rewriting `h1`.
      change 𝟙 _ = ((ρ_ (d.obj k)).hom ≫ (pivotalIsoApp (d.obj k)).hom ≫
          rightAdjointMate (ρ_ (d.obj k)ᘁ).hom) ≫
        rightAdjointMate (ρ_ (d.obj k)ᘁ).inv ≫ (pivotalIsoApp (d.obj k)).inv ≫
          (ρ_ (d.obj k)).inv
      simp [Category.assoc, ← comp_rightAdjointMate_assoc, rightAdjointMate_id]
    -- Unfold `eqToIso rfl` to `𝟙 _` and `toStrictFunctor.obj ⟨[k⁻]⟩` to `(d.obj _)ᘁ ⊗ 𝟙_ D`.
    change 𝟙 _ ≫ (d.toStrictFunctor.mapRightDualIso ⟨[.up k]⟩).hom ≫
        ((d.toStrictFunctor.mapRightDualIso ⟨[.down k]⟩).inv)ᘁ =
      (pivotalIsoApp ((d.obj k)ᘁ ⊗ 𝟙_ D)).hom
    rw [Category.id_comp, h2, h1inv]
    -- Expose explicit `rightAdjointMate` notation after substituting `h2` and `h1inv`.
    change ((ρ_ (d.obj k)ᘁ).hom ≫ rightAdjointMate (ρ_ (d.obj k)).hom) ≫
        (rightAdjointMate (ρ_ (d.obj k)ᘁ).inv ≫
          (pivotalIsoApp (d.obj k)).inv ≫ (ρ_ (d.obj k)).inv)ᘁ =
      (pivotalIsoApp ((d.obj k)ᘁ ⊗ 𝟙_ D)).hom
    simp only [comp_rightAdjointMate, Category.assoc]
    have hφd : ((pivotalIsoApp (d.obj k)).inv)ᘁ =
        (pivotalIsoApp (d.obj k)ᘁ).hom := (pivotalIsoApp_rightDual _).symm
    have hρ := pivotalIsoApp_hom_naturality (ρ_ (d.obj k)ᘁ).hom
    have hcancel1 : rightAdjointMate (ρ_ (d.obj k)).hom ≫
        rightAdjointMate (ρ_ (d.obj k)).inv = 𝟙 _ := by
      rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
    rw [← Category.assoc (rightAdjointMate (ρ_ (d.obj k)).hom), hcancel1,
      Category.id_comp, hφd, ← Category.assoc ((ρ_ (d.obj k)ᘁ).hom), hρ,
      Category.assoc, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, rightAdjointMate_id, Category.comp_id]

/-- Key coherence: `d.toStrictFunctor` carries the strict double-dual identity of
`StrictSpider K n` to the pivotal isomorphism of `D`. -/
theorem FreeSpiderData.toStrictFunctor_mapDoubleRightDualIso
    (d : FreeSpiderData K n D) (X : StrictSpider K n) :
    d.toStrictFunctor.map (StrictSpider.doubleRightDualIso X).hom ≫
      (d.toStrictFunctor.mapDoubleRightDualIso X).hom =
      (pivotalIsoApp (d.toStrictFunctor.obj X)).hom := by
  rcases X with ⟨xs⟩
  induction xs with
  | nil =>
    exact (congrArg (· ≫ _) (toStrictFunctor_map_eqToIso d _)).trans
      (toStrictFunctor_mapDoubleRightDualIso_nil d)
  | cons s xs ih =>
    exact map_iso_tensor_comp_mapDoubleRightDualIso d.toStrictFunctor
      StrictSpider.doubleRightDualIso (X := ⟨[s]⟩) (Y := ⟨xs⟩)
      (StrictSpider.doubleRightDualIso_tensor _ _)
      ((congrArg (· ≫ _) (toStrictFunctor_map_eqToIso d _)).trans
        (toStrictFunctor_mapDoubleRightDualIso_single d s)) ih

end StrictEval


end StrictSpiderEval

/-! ### 2. The Free Spider Category $\mathcal{FS}p(\mathrm{SL}_n)$ (`arXiv:1210.6437v4`, §2.1) -/

section FreeSpiderDef

variable (K : Type u) [Field K] (n : ℕ)

/-- Generators of the pivotal tensor ideal of `StrictSpider K n`: for every morphism `f`, the
difference of the two sides of the naturality square of the strict double-dual identity, which
identifies `f` with its 360° rotation `fᘁᘁ`. -/
inductive PivotalRel : ∀ {X Y : StrictSpider K n}, (X ⟶ Y) → Prop
  | mk {X Y : StrictSpider K n} (f : X ⟶ Y) :
      PivotalRel (f ≫ (StrictSpider.doubleRightDualIso Y).hom -
        (StrictSpider.doubleRightDualIso X).hom ≫ fᘁᘁ)

/-- The pivotal tensor ideal of `StrictSpider K n`. -/
@[expose]
def pivotalIdeal : TauCeti.MonoidalIdeal (StrictSpider K n) :=
  monoidalIdealSpan (PivotalRel K n)

/-- Modulo the pivotal ideal, the strict double-dual identity is natural. -/
theorem pivotalIdeal_rel_naturality {X Y : StrictSpider K n} (f : X ⟶ Y) :
    (pivotalIdeal K n).rel (f ≫ (StrictSpider.doubleRightDualIso Y).hom)
      ((StrictSpider.doubleRightDualIso X).hom ≫ fᘁᘁ) :=
  (pivotalIdeal K n).rel_iff.mpr (mem_monoidalIdealSpan_of (PivotalRel K n) (.mk f))

/-- **The Free Spider Category $\mathcal{FS}p(\mathrm{SL}_n)$** (`arXiv:1210.6437v4`, §2.1): the
free $K$-linear strict rigid pivotal category on oriented strands
$\{1^\pm, \ldots, (n - 1)^\pm\}$ and the four elementary web vertices (`merge`, `split`,
`tagUpL`, `tagDownL`). -/
abbrev FreeSpider : Type := MonoidalQuotient (pivotalIdeal K n)

/-- Canonical quotient functor `StrictSpider K n ⥤ FreeSpider K n`. -/
abbrev toFreeSpider : StrictSpider K n ⥤ FreeSpider K n :=
  toMonoidalQuotient (pivotalIdeal K n)

/-- Object of `FreeSpider K n` from a list of strands. -/
@[expose] def FreeSpider.ofList (xs : List (Strand n)) : FreeSpider K n :=
  (toFreeSpider K n).obj ⟨xs⟩

/-- Single upward strand $k^+$ in `FreeSpider K n`. -/
@[expose] def FreeSpider.up (k : StrandLabel n) : FreeSpider K n :=
  FreeSpider.ofList K n [Strand.up k]

/-- Single downward strand $k^-$ in `FreeSpider K n`. -/
@[expose] def FreeSpider.down (k : StrandLabel n) : FreeSpider K n :=
  FreeSpider.ofList K n [Strand.down k]

/-- The convention of `arXiv:1210.6437v4`, §2.1 that strands labelled `0` or `n` are deleted:
the strand object is the unit object `𝟙_` for these labels. -/
@[expose] def FreeSpider.strandObj (k : ℕ) : FreeSpider K n :=
  if h : 0 < k ∧ k < n then
    FreeSpider.up K n ⟨k, h⟩
  else 𝟙_ (FreeSpider K n)

/-- Strict double-dual identity in `FreeSpider K n`. -/
theorem FreeSpider.doubleRightDual_eq (X : FreeSpider K n) :
    ((Xᘁ : FreeSpider K n)ᘁ : FreeSpider K n) = X := by
  rcases X with ⟨X⟩
  exact congrArg (toFreeSpider K n).obj (StrictSpider.doubleRightDual_eq X)

/-- The pivotal structure on `FreeSpider K n`, whose pivotal isomorphism is the strict
double-dual identity. -/
instance : PivotalCategory (FreeSpider K n) :=
  monoidalQuotientPivotalCategoryOfIso (pivotalIdeal K n) StrictSpider.doubleRightDualIso
    (pivotalIdeal_rel_naturality K n) StrictSpider.doubleRightDualIso_unit
    StrictSpider.doubleRightDualIso_tensor

/-- The pivotal isomorphism of `FreeSpider K n` is the strict double-dual identity. -/
theorem FreeSpider.pivotalIsoApp_hom_eq (X : FreeSpider K n) :
    (pivotalIsoApp X).hom = eqToHom (FreeSpider.doubleRightDual_eq K n X).symm := by
  rcases X with ⟨X⟩
  refine (monoidalQuotientPivotalCategoryOfIso_pivotalIsoApp (pivotalIdeal K n) _
    (pivotalIdeal_rel_naturality K n) StrictSpider.doubleRightDualIso_unit
    StrictSpider.doubleRightDualIso_tensor X).trans ?_
  exact eqToHom_map (toFreeSpider K n) (StrictSpider.doubleRightDual_eq X).symm

/-- The inverse pivotal isomorphism of `FreeSpider K n` is the strict double-dual identity. -/
theorem FreeSpider.pivotalIsoApp_inv_eq (X : FreeSpider K n) :
    (pivotalIsoApp X).inv = eqToHom (FreeSpider.doubleRightDual_eq K n X) := by
  rw [← cancel_epi (pivotalIsoApp X).hom, Iso.hom_inv_id, FreeSpider.pivotalIsoApp_hom_eq,
    eqToHom_trans, eqToHom_refl]

/-! ### 3. Generators and universal property of `FreeSpider K n` -/

/-- Merge vertex $k^+ \otimes l^+ \to m^+$ in `FreeSpider K n`, where $k + l = m$. -/
@[expose]
def FreeSpider.mergeGen {K : Type u} [Field K] {n : ℕ} (k l m : StrandLabel n)
    (h : k.val + l.val = m.val) : FreeSpider.up K n k ⊗ FreeSpider.up K n l ⟶ FreeSpider.up K n m :=
  (toFreeSpider K n).map (StrictSpider.mkHom (.gen (.merge k l m h)))

/-- Split vertex $m^+ \to k^+ \otimes l^+$ in `FreeSpider K n`, where $k + l = m$. -/
@[expose]
def FreeSpider.splitGen {K : Type u} [Field K] {n : ℕ} (m k l : StrandLabel n)
    (h : k.val + l.val = m.val) : FreeSpider.up K n m ⟶ FreeSpider.up K n k ⊗ FreeSpider.up K n l :=
  (toFreeSpider K n).map (StrictSpider.mkHom (.gen (.split m k l h)))

/-- Upward-to-downward left tag $k^+ \to l^-$ in `FreeSpider K n`, where $k + l = n$. -/
@[expose]
def FreeSpider.tagUpLGen {K : Type u} [Field K] {n : ℕ} (k l : StrandLabel n)
    (h : k.val + l.val = n) : FreeSpider.up K n k ⟶ FreeSpider.down K n l :=
  (toFreeSpider K n).map (StrictSpider.mkHom (.gen (.tagUpL k l h)))

/-- Downward-to-upward left tag $k^- \to l^+$ in `FreeSpider K n`, where $k + l = n$. -/
@[expose]
def FreeSpider.tagDownLGen {K : Type u} [Field K] {n : ℕ} (k l : StrandLabel n)
    (h : k.val + l.val = n) : FreeSpider.down K n k ⟶ FreeSpider.up K n l :=
  (toFreeSpider K n).map (StrictSpider.mkHom (.gen (.tagDownL k l h)))

section FreeSpiderLift

variable {K : Type u} [Field K] {n : ℕ}
  {D : Type*} [Category* D] [Preadditive D] [Linear K D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear K D]
  [RigidCategory D] [PivotalCategory D]

/-- `d.toStrictFunctor` respects the pivotal congruence relation. -/
theorem pivotalIdeal_rel_map_eq (d : FreeSpiderData K n D)
    (X Y : StrictSpider K n) (f₁ f₂ : X ⟶ Y) (h : (pivotalIdeal K n).rel f₁ f₂) :
    d.toStrictFunctor.map f₁ = d.toStrictFunctor.map f₂ := by
  refine map_eq_of_rel_monoidalIdealSpan (PivotalRel K n) d.toStrictFunctor ?_ X Y f₁ f₂ h
  rintro _ _ _ ⟨f⟩
  rw [Functor.map_sub, sub_eq_zero]
  exact map_comp_iso_eq_map_iso_comp_of_pivotal d.toStrictFunctor
    StrictSpider.doubleRightDualIso f (d.toStrictFunctor_mapDoubleRightDualIso _)
    (d.toStrictFunctor_mapDoubleRightDualIso _)

/-- **Universal property of $\mathcal{FS}p(\mathrm{SL}_n)$**: any `FreeSpiderData K n D` into a
$K$-linear rigid pivotal category `D` extends to a $K$-linear strong monoidal pivotal functor
`FreeSpider K n ⥤ D`. -/
@[expose]
def FreeSpider.lift (d : FreeSpiderData K n D) : FreeSpider K n ⥤ D :=
  CategoryTheory.Quotient.lift (pivotalIdeal K n).rel d.toStrictFunctor
    (pivotalIdeal_rel_map_eq d)

instance FreeSpider.lift_additive (d : FreeSpiderData K n D) : (FreeSpider.lift d).Additive where
  map_add {X Y} {f g} := by
    obtain ⟨f, rfl⟩ := (toFreeSpider K n).map_surjective f
    obtain ⟨g, rfl⟩ := (toFreeSpider K n).map_surjective g
    rw [← (toFreeSpider K n).map_add]
    exact d.toStrictFunctor.map_add

instance FreeSpider.lift_linear (d : FreeSpiderData K n D) : (FreeSpider.lift d).Linear K where
  map_smul {X Y} f c := by
    obtain ⟨f, rfl⟩ := (toFreeSpider K n).map_surjective f
    rw [← (toFreeSpider K n).map_smul]
    exact d.toStrictFunctor.map_smul c f

instance FreeSpider.liftMonoidal (d : FreeSpiderData K n D) : (FreeSpider.lift d).Monoidal :=
  inferInstanceAs
    (CategoryTheory.Quotient.lift (pivotalIdeal K n).rel d.toStrictFunctor
      (pivotalIdeal_rel_map_eq d)).Monoidal

/-- `FreeSpider.lift d` is a pivotal functor. -/
instance FreeSpider.lift_isPivotal (d : FreeSpiderData K n D) : (FreeSpider.lift d).IsPivotal :=
  monoidalQuotient_lift_isPivotal_of_iso (pivotalIdeal K n) StrictSpider.doubleRightDualIso
    (pivotalIdeal_rel_naturality K n) StrictSpider.doubleRightDualIso_unit
    StrictSpider.doubleRightDualIso_tensor d.toStrictFunctor (pivotalIdeal_rel_map_eq d)
    d.toStrictFunctor_mapDoubleRightDualIso

end FreeSpiderLift

end FreeSpiderDef

end Papers.arxiv_1210_6437
