/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Extending a braiding from generating objects to tensor products

Let `X : ι → C` be a family of objects of a monoidal category and
`c i j : X i ⊗ X j ≅ X j ⊗ X i` a family of isomorphisms. This file extends `c` to iterated
tensor products `X k₀ ⊗ (X k₁ ⊗ ⋯)` by recursion through the two hexagon identities, and proves
the properties of the result that do not depend on what the objects are. Section 6 of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`) uses this
construction three times: for tensor powers of the vector representation, with `c` the
$R$-matrix; for tensor products of the fundamental representations, with `c` the braidings of
two of them; and for the objects of $\dot{U}^n(\mathfrak{gl}_\bullet)$, with `c` the
generators $T_1 \mathbf{1}_{(a, b)}$.

The tensor products are indexed by tuples `k : Fin m → ι`. The three uses encode them
differently (`TauCeti.tensorPow`, a recursively defined tensor product, the objects of a strict
monoidal category), so the construction takes the tensor products as a parameter: an
`IteratedTensor X` is a choice of an object `obj k` for each tuple `k`, with isomorphisms
`obj k ≅ 𝟙_ C` for the empty tuple and `obj k ≅ X (k 0) ⊗ obj (fun j ↦ k j.succ)` otherwise.
Tuples are used, and not lists, because all three encodings recurse on `k 0` and
`fun j ↦ k j.succ`, so that each is an `IteratedTensor` whose isomorphisms are identities or
`eqToIso`.

## Main definitions

* `IteratedTensor X`: a choice of iterated tensor products of the objects `X i`.
* `IteratedTensor.braidOne S c i l : X i ⊗ S.obj l ≅ S.obj l ⊗ X i`: one factor moves past a
  tensor product, by `c` once for each of its factors.
* `IteratedTensor.braid S c k l : S.obj k ⊗ S.obj l ≅ S.obj l ⊗ S.obj k`: a tensor product moves
  past another one, one factor at a time, the last factor first.
* `IteratedTensor.braidRight S c k j : S.obj k ⊗ X j ≅ X j ⊗ S.obj k`: a tensor product moves
  past one factor.
* `tuplePrepend k l` and `IteratedTensor.prependIso S k l : S.obj k ⊗ S.obj l ≅
  S.obj (tuplePrepend k l)`: concatenation of tuples and of tensor products.
* `IteratedTensor.map S F` and `mapCrossing F c`: the images of `S` and of `c` under a monoidal
  functor `F`.

## Main results

* `IteratedTensor.braid_cons_hom`, `IteratedTensor.braid_cons_right_hom`: the recursions for
  `braid` in its first and in its second variable.
* `IteratedTensor.braid_symm`: the braiding built from the inverses of the `c i j` is the inverse
  of the braiding built from `c`, with the two blocks exchanged.
* `IteratedTensor.braid_tuplePrepend_left`, `IteratedTensor.braid_tuplePrepend_right`: the two
  hexagon identities, with respect to concatenation of tuples.
* `IteratedTensor.braid_naturality_left`, `IteratedTensor.braid_naturality_right`: a morphism
  between two tensor products that commutes with one factor moving past it commutes with every
  tensor product moving past it.
* `IteratedTensor.braidRight_naturality_cons`: the morphisms that commute with one factor moving
  past them are closed under tensoring on the left with a morphism of generating objects that
  does.
* `IteratedTensor.braidOne_comp_braidOne_comm`: if `c` satisfies the Yang–Baxter equation for
  triples, then two factors moving past a tensor product commute with `c` on these two factors.
* `IteratedTensor.map_braid`: a monoidal functor `F` sends the braiding built from `c` to the
  braiding built from the images of the `c i j`.
* `IteratedTensor.braid_eq_braiding`: in a braided category, the braiding built from the
  braidings of the generating objects is the braiding.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace Papers.arxiv_1210_6437

/-! ### Coherence lemmas -/

section UnitSwap

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- For two objects `A` and `B` isomorphic to the unit, the two unitor swaps `A ⊗ B ≅ B ⊗ A`,
through the trivialization of `B` and through that of `A`, agree. -/
theorem unitor_swap_of_unit_iso {A B : C} (f : A ≅ 𝟙_ C) (g : B ≅ 𝟙_ C) :
    (A ◁ g.hom) ≫ (ρ_ A).hom ≫ (λ_ A).inv ≫ (g.inv ▷ A) =
      (f.hom ▷ B) ≫ (λ_ B).hom ≫ (ρ_ B).inv ≫ (B ◁ f.inv) := by
  have hL : (ρ_ A).hom ≫ (λ_ A).inv = (f.hom ▷ 𝟙_ _) ≫ (𝟙_ _ ◁ f.inv) := by
    calc (ρ_ A).hom ≫ (λ_ A).inv
        = (ρ_ A).hom ≫ (f.hom ≫ f.inv) ≫ (λ_ A).inv := by rw [Iso.hom_inv_id, Category.id_comp]
      _ = ((ρ_ A).hom ≫ f.hom) ≫ (f.inv ≫ (λ_ A).inv) := by simp only [Category.assoc]
      _ = ((f.hom ▷ 𝟙_ _) ≫ (ρ_ (𝟙_ _)).hom) ≫ ((λ_ (𝟙_ _)).inv ≫ (𝟙_ _ ◁ f.inv)) := by
            rw [rightUnitor_naturality, leftUnitor_inv_naturality]
      _ = (f.hom ▷ 𝟙_ _) ≫ (𝟙_ _ ◁ f.inv) := by monoidal
  have hR : (λ_ B).hom ≫ (ρ_ B).inv = (𝟙_ _ ◁ g.hom) ≫ (g.inv ▷ 𝟙_ _) := by
    calc (λ_ B).hom ≫ (ρ_ B).inv
        = (λ_ B).hom ≫ (g.hom ≫ g.inv) ≫ (ρ_ B).inv := by rw [Iso.hom_inv_id, Category.id_comp]
      _ = ((λ_ B).hom ≫ g.hom) ≫ (g.inv ≫ (ρ_ B).inv) := by simp only [Category.assoc]
      _ = ((𝟙_ _ ◁ g.hom) ≫ (λ_ (𝟙_ _)).hom) ≫ ((ρ_ (𝟙_ _)).inv ≫ (g.inv ▷ 𝟙_ _)) := by
            rw [leftUnitor_naturality, rightUnitor_inv_naturality]
      _ = (𝟙_ _ ◁ g.hom) ≫ (g.inv ▷ 𝟙_ _) := by monoidal
  rw [← Category.assoc (ρ_ A).hom, hL, ← Category.assoc (λ_ B).hom, hR]
  have hw1 := MonoidalCategory.whisker_exchange f.hom g.hom
  have hw2 := MonoidalCategory.whisker_exchange g.inv f.inv
  calc (A ◁ g.hom) ≫ ((f.hom ▷ 𝟙_ _) ≫ (𝟙_ _ ◁ f.inv)) ≫ (g.inv ▷ A)
      = ((A ◁ g.hom) ≫ (f.hom ▷ 𝟙_ _)) ≫ ((𝟙_ _ ◁ f.inv) ≫ (g.inv ▷ A)) := by
          simp only [Category.assoc]
    _ = ((f.hom ▷ B) ≫ (𝟙_ _ ◁ g.hom)) ≫ ((g.inv ▷ 𝟙_ _) ≫ (B ◁ f.inv)) := by
          rw [← hw1, hw2]
    _ = (f.hom ▷ B) ≫ ((𝟙_ _ ◁ g.hom) ≫ (g.inv ▷ 𝟙_ _)) ≫ (B ◁ f.inv) := by
          simp only [Category.assoc]

/-- For an object `T` isomorphic to the unit, the unitor swap `Z ⊗ T ≅ T ⊗ Z` is natural and
compatible with tensor products: applying `g : X ⊗ Y ⟶ Z` and then swapping agrees with swapping
`T` past the source of `g` one factor at a time. -/
theorem whiskerRight_comp_unitSwap {T : C} (f : T ≅ 𝟙_ C) {X Y Z : C} (g : X ⊗ Y ⟶ Z) :
    g ▷ T ≫ Z ◁ f.hom ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ f.inv ▷ Z =
      (α_ X Y T).hom ≫ X ◁ (Y ◁ f.hom ≫ (ρ_ Y).hom ≫ (λ_ Y).inv ≫ f.inv ▷ Y) ≫
        (α_ X T Y).inv ≫ (X ◁ f.hom ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫ f.inv ▷ X) ▷ Y ≫
        (α_ T X Y).hom ≫ T ◁ g := by
  have hmid : X ◁ (f.inv ▷ Y) ≫ (α_ X T Y).inv ≫ (X ◁ f.hom) ▷ Y = (α_ X (𝟙_ C) Y).inv := by
    rw [← associator_inv_naturality_middle, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  symm
  calc _ = (α_ X Y T).hom ≫ X ◁ (Y ◁ f.hom) ≫ X ◁ (ρ_ Y).hom ≫ X ◁ (λ_ Y).inv ≫
          (X ◁ (f.inv ▷ Y) ≫ (α_ X T Y).inv ≫ (X ◁ f.hom) ▷ Y) ≫
          (ρ_ X).hom ▷ Y ≫ (λ_ X).inv ▷ Y ≫ (f.inv ▷ X) ▷ Y ≫ (α_ T X Y).hom ≫ T ◁ g := by
        monoidal
    _ = (α_ X Y T).hom ≫ X ◁ (Y ◁ f.hom) ≫ X ◁ (ρ_ Y).hom ≫ X ◁ (λ_ Y).inv ≫
          (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y ≫ (λ_ X).inv ▷ Y ≫ (α_ (𝟙_ C) X Y).hom ≫
          f.inv ▷ (X ⊗ Y) ≫ T ◁ g := by
        rw [hmid]; monoidal
    _ = (α_ X Y T).hom ≫ X ◁ (Y ◁ f.hom) ≫ X ◁ (ρ_ Y).hom ≫ X ◁ (λ_ Y).inv ≫
          (α_ X (𝟙_ C) Y).inv ≫ (ρ_ X).hom ▷ Y ≫ (λ_ X).inv ▷ Y ≫ (α_ (𝟙_ C) X Y).hom ≫
          𝟙_ C ◁ g ≫ f.inv ▷ Z := by
        rw [← whisker_exchange]
    _ = ((X ⊗ Y) ◁ f.hom ≫ g ▷ 𝟙_ C) ≫ (ρ_ Z).hom ≫ (λ_ Z).inv ≫ f.inv ▷ Z := by monoidal
    _ = _ := by rw [whisker_exchange, Category.assoc]

/-- For an object `T` isomorphic to the unit, the unitor swap `T ⊗ Z ≅ Z ⊗ T` of `T` with an object
`Z ≅ X ⊗ Y` is the composite of the unitor swaps of `T` with `X` and with `Y`. -/
theorem unitSwap_eq_of_iso_tensor {T : C} (f : T ≅ 𝟙_ C) {X Y Z : C} (e : Z ≅ X ⊗ Y) :
    f.hom ▷ Z ≫ (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ f.inv =
      T ◁ e.hom ≫ (α_ T X Y).inv ≫ (f.hom ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ f.inv) ▷ Y ≫
        (α_ X T Y).hom ≫ X ◁ (f.hom ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ f.inv) ≫
        (α_ X Y T).inv ≫ e.inv ▷ T := by
  let u (W : C) : W ⊗ T ≅ T ⊗ W :=
    whiskerLeftIso W f ≪≫ ρ_ W ≪≫ (λ_ W).symm ≪≫ whiskerRightIso f.symm W
  have h : whiskerRightIso e.symm T ≪≫ u Z = α_ X Y T ≪≫ whiskerLeftIso X (u Y) ≪≫
      (α_ X T Y).symm ≪≫ whiskerRightIso (u X) Y ≪≫ α_ T X Y ≪≫ whiskerLeftIso T e.symm :=
    Iso.ext (by simpa [u] using whiskerRight_comp_unitSwap f e.inv)
  simpa [u] using congrArg (fun i ↦ i.inv ≫ e.inv ▷ T) h

/-- Naturality of the composite `(X₁ ◁ c₂) ≫ (c₁ ▷ X₂)` that moves two objects one after the other
past a third: if `f₁ ⊗ₘ f₃` and `f₂ ⊗ₘ f₃` intertwine `b₁` with `c₁` and `b₂` with `c₂`, then
`(f₁ ⊗ₘ f₂) ⊗ₘ f₃` intertwines the two composites. -/
theorem tensorHom_comp_whiskerLeft_comp_whiskerRight {A₁ A₂ A₃ B₁ B₂ B₃ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    {b₁ : A₁ ⊗ A₃ ⟶ A₃ ⊗ A₁} {c₁ : B₁ ⊗ B₃ ⟶ B₃ ⊗ B₁}
    {b₂ : A₂ ⊗ A₃ ⟶ A₃ ⊗ A₂} {c₂ : B₂ ⊗ B₃ ⟶ B₃ ⊗ B₂}
    (h₁ : (f₁ ⊗ₘ f₃) ≫ c₁ = b₁ ≫ (f₃ ⊗ₘ f₁)) (h₂ : (f₂ ⊗ₘ f₃) ≫ c₂ = b₂ ≫ (f₃ ⊗ₘ f₂)) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ B₁ B₂ B₃).hom ≫ (B₁ ◁ c₂) ≫ (α_ B₁ B₃ B₂).inv ≫ (c₁ ▷ B₂) ≫
        (α_ B₃ B₁ B₂).hom =
      (α_ A₁ A₂ A₃).hom ≫ (A₁ ◁ b₂) ≫ (α_ A₁ A₃ A₂).inv ≫ (b₁ ▷ A₂) ≫ (α_ A₃ A₁ A₂).hom ≫
        (f₃ ⊗ₘ (f₁ ⊗ₘ f₂)) := by
  have e₂ : (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ (B₁ ◁ c₂) = (A₁ ◁ b₂) ≫ (f₁ ⊗ₘ (f₃ ⊗ₘ f₂)) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₂,
      Category.id_comp, Category.comp_id]
  have e₁ : ((f₁ ⊗ₘ f₃) ⊗ₘ f₂) ≫ (c₁ ▷ B₂) = (b₁ ▷ A₂) ≫ ((f₃ ⊗ₘ f₁) ⊗ₘ f₂) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁,
      Category.id_comp, Category.comp_id]
  rw [associator_naturality_assoc, reassoc_of% e₂, associator_inv_naturality_assoc,
    reassoc_of% e₁, associator_naturality]

/-- An isomorphism `e` on the middle factor and its inverse cancel across an associator. -/
theorem whiskerLeft_inv_whiskerRight_comp_associator_inv {Y Y' : C} (e : Y ≅ Y') (A B : C) :
    A ◁ (e.inv ▷ B) ≫ (α_ A Y B).inv ≫ (A ◁ e.hom) ▷ B = (α_ A Y' B).inv := by
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, ← whiskerLeft_comp,
    Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.comp_id]

/-- An isomorphism `e` on the middle factor and its inverse cancel across an associator. -/
theorem whiskerLeft_inv_whiskerRight_comp_associator_hom {Y Y' : C} (e : Y ≅ Y') (A B : C) :
    (A ◁ e.inv) ▷ B ≫ (α_ A Y B).hom ≫ A ◁ (e.hom ▷ B) = (α_ A Y' B).hom := by
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← comp_whiskerRight,
    Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]

end UnitSwap

/-! ### Iterated tensor products -/

variable {C : Type*} [Category* C] [MonoidalCategory C] {ι : Type*} {X : ι → C}

/-- A choice of iterated tensor products of the objects `X i` of a monoidal category: an object
`obj k` for every tuple `k : Fin m → ι`, isomorphic to the unit for the empty tuple and to
`X (k 0) ⊗ obj (fun j ↦ k j.succ)` for a tuple of positive length. -/
structure IteratedTensor (X : ι → C) where
  /-- The tensor product $X_{k_0} \otimes \cdots \otimes X_{k_{m-1}}$. -/
  obj : ∀ {m : ℕ}, (Fin m → ι) → C
  /-- The empty tensor product is the unit. -/
  nilIso : ∀ k : Fin 0 → ι, obj k ≅ 𝟙_ C
  /-- A tensor product with at least one factor is the tensor product of its first factor with
  the tensor product of the remaining ones. -/
  consIso : ∀ {m : ℕ} (k : Fin (m + 1) → ι), obj k ≅ X (k 0) ⊗ obj fun j ↦ k j.succ

/-- The concatenation of a tuple `k` of length `m₁` with a tuple `l` of length `m₂`, as a tuple of
length `m₂ + m₁`, by recursion on `m₁`: its first entry is `k 0` and its remaining entries are the
concatenation of the remaining entries of `k` with `l`, definitionally. -/
@[expose] def tuplePrepend : ∀ {m₁ m₂ : ℕ}, (Fin m₁ → ι) → (Fin m₂ → ι) → Fin (m₂ + m₁) → ι
  | 0, _, _, l => l
  | _ + 1, _, k, l => Fin.cons (k 0) (tuplePrepend (fun j ↦ k j.succ) l)

/-- Concatenation with the empty tuple on the left. -/
@[simp]
theorem tuplePrepend_zero_left {m : ℕ} (k : Fin 0 → ι) (l : Fin m → ι) : tuplePrepend k l = l :=
  rfl

/-- The first entry of a concatenation. -/
@[simp]
theorem tuplePrepend_succ_zero {m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ι) (l : Fin m₂ → ι) :
    tuplePrepend k l 0 = k 0 :=
  rfl

/-- The entries of a concatenation after the first. -/
@[simp]
theorem tuplePrepend_succ_succ {m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ι) (l : Fin m₂ → ι)
    (j : Fin (m₂ + m₁)) : tuplePrepend k l j.succ = tuplePrepend (fun j ↦ k j.succ) l j :=
  rfl

/-- A property of the entries of two tuples holds for the entries of their concatenation. -/
theorem forall_tuplePrepend {P : ι → Prop} :
    ∀ {m₁ m₂ : ℕ} {k : Fin m₁ → ι} {l : Fin m₂ → ι}, (∀ i, P (k i)) → (∀ j, P (l j)) →
      ∀ i, P (tuplePrepend k l i)
  | 0, _, _, _, _, hl => hl
  | _ + 1, _, _, _, hk, hl =>
    Fin.cases (hk 0) (forall_tuplePrepend (fun j ↦ hk j.succ) hl)

namespace IteratedTensor

variable (S : IteratedTensor X) (c : ∀ i j, X i ⊗ X j ≅ X j ⊗ X i)

/-! ### The braidings -/

/-- The isomorphism `X i ⊗ S.obj l ≅ S.obj l ⊗ X i` moving one factor past a tensor product:
`c i (l 0)` moves it past the first factor, and then it moves past the remaining ones. -/
def braidOne (i : ι) : ∀ {m : ℕ} (l : Fin m → ι), X i ⊗ S.obj l ≅ S.obj l ⊗ X i
  | 0, l => whiskerLeftIso (X i) (S.nilIso l) ≪≫ ρ_ (X i) ≪≫ (λ_ (X i)).symm ≪≫
      whiskerRightIso (S.nilIso l).symm (X i)
  | _ + 1, l => whiskerLeftIso (X i) (S.consIso l) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (c i (l 0)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (braidOne i fun j ↦ l j.succ) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (S.consIso l).symm (X i)

/-- The isomorphism `S.obj k ⊗ S.obj l ≅ S.obj l ⊗ S.obj k` moving a tensor product past another
one: the factors of `S.obj k` after the first move past `S.obj l`, and then the first factor
does, by `braidOne`. -/
def braid : ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ι) (l : Fin m₂ → ι),
    S.obj k ⊗ S.obj l ≅ S.obj l ⊗ S.obj k
  | 0, _, k, l => whiskerRightIso (S.nilIso k) (S.obj l) ≪≫ λ_ (S.obj l) ≪≫
      (ρ_ (S.obj l)).symm ≪≫ whiskerLeftIso (S.obj l) (S.nilIso k).symm
  | _ + 1, _, k, l => whiskerRightIso (S.consIso k) (S.obj l) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (braid (fun j ↦ k j.succ) l) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (S.braidOne c (k 0) l) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso (S.obj l) (S.consIso k).symm

/-- The isomorphism `S.obj k ⊗ X j ≅ X j ⊗ S.obj k` moving a tensor product past one factor: the
inverse of moving that factor past the tensor product by the inverses of the `c i j`. Its
recursion is `braidRight_cons_hom`. -/
def braidRight {m : ℕ} (k : Fin m → ι) (j : ι) : S.obj k ⊗ X j ≅ X j ⊗ S.obj k :=
  (S.braidOne (fun i j ↦ (c j i).symm) j k).symm

/-- One factor moves past the empty tensor product by the unitors. -/
theorem braidOne_nil_hom (i : ι) (l : Fin 0 → ι) :
    (S.braidOne c i l).hom = X i ◁ (S.nilIso l).hom ≫ (ρ_ (X i)).hom ≫ (λ_ (X i)).inv ≫
      (S.nilIso l).inv ▷ X i := by rfl

/-- The recursive step of `braidOne`: the factor moves past the first factor of the tensor
product by `c`, then past the remaining ones. -/
theorem braidOne_cons_hom (i : ι) {m : ℕ} (l : Fin (m + 1) → ι) :
    (S.braidOne c i l).hom = X i ◁ (S.consIso l).hom ≫ (α_ _ _ _).inv ≫
      (c i (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ≫ (α_ _ _ _).hom ≫
      X (l 0) ◁ (S.braidOne c i fun j ↦ l j.succ).hom ≫ (α_ _ _ _).inv ≫
      (S.consIso l).inv ▷ X i := by rfl

/-- The inverse of `braidOne` for the empty tensor product. -/
theorem braidOne_nil_inv (i : ι) (l : Fin 0 → ι) :
    (S.braidOne c i l).inv = (S.nilIso l).hom ▷ X i ≫ (λ_ (X i)).hom ≫ (ρ_ (X i)).inv ≫
      X i ◁ (S.nilIso l).inv := by
  simp [braidOne]

/-- The recursive step of the inverse of `braidOne`. -/
theorem braidOne_cons_inv (i : ι) {m : ℕ} (l : Fin (m + 1) → ι) :
    (S.braidOne c i l).inv = (S.consIso l).hom ▷ X i ≫ (α_ _ _ _).hom ≫
      X (l 0) ◁ (S.braidOne c i fun j ↦ l j.succ).inv ≫ (α_ _ _ _).inv ≫
      (c i (l 0)).inv ▷ S.obj (fun j ↦ l j.succ) ≫ (α_ _ _ _).hom ≫
      X i ◁ (S.consIso l).inv := by
  simp [braidOne]

/-- The empty tensor product moves past a tensor product by the unitors. -/
theorem braid_nil_hom {m : ℕ} (k : Fin 0 → ι) (l : Fin m → ι) :
    (S.braid c k l).hom = (S.nilIso k).hom ▷ S.obj l ≫ (λ_ (S.obj l)).hom ≫
      (ρ_ (S.obj l)).inv ≫ S.obj l ◁ (S.nilIso k).inv := by rfl

/-- The recursive step of `braid` in its first variable: the factors after the first move past
the second tensor product, then the first factor does. -/
theorem braid_cons_hom {m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ι) (l : Fin m₂ → ι) :
    (S.braid c k l).hom = (S.consIso k).hom ▷ S.obj l ≫ (α_ _ _ _).hom ≫
      X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) l).hom ≫ (α_ _ _ _).inv ≫
      (S.braidOne c (k 0) l).hom ▷ S.obj (fun j ↦ k j.succ) ≫ (α_ _ _ _).hom ≫
      S.obj l ◁ (S.consIso k).inv := by rfl

/-- The empty tensor product moves past one factor by the unitors. -/
theorem braidRight_nil_hom (k : Fin 0 → ι) (j : ι) :
    (S.braidRight c k j).hom = (S.nilIso k).hom ▷ X j ≫ (λ_ (X j)).hom ≫ (ρ_ (X j)).inv ≫
      X j ◁ (S.nilIso k).inv :=
  S.braidOne_nil_inv (fun i j ↦ (c j i).symm) j k

/-- The recursive step of `braidRight`: the factors after the first move past `X j`, then the
first factor does, by `c`. -/
theorem braidRight_cons_hom {m : ℕ} (k : Fin (m + 1) → ι) (j : ι) :
    (S.braidRight c k j).hom = (S.consIso k).hom ▷ X j ≫ (α_ _ _ _).hom ≫
      X (k 0) ◁ (S.braidRight c (fun i ↦ k i.succ) j).hom ≫ (α_ _ _ _).inv ≫
      (c (k 0) j).hom ▷ S.obj (fun i ↦ k i.succ) ≫ (α_ _ _ _).hom ≫
      X j ◁ (S.consIso k).inv :=
  S.braidOne_cons_inv (fun i j ↦ (c j i).symm) j k

/-- Moving one factor past a tensor product by `c` is the inverse of moving the tensor product
past that factor by the inverses of the `c i j`. -/
theorem braidOne_eq_braidRight_symm (i : ι) {m : ℕ} (l : Fin m → ι) :
    S.braidOne c i l = (S.braidRight (fun i j ↦ (c j i).symm) l i).symm := by rfl

/-! ### The recursion in the second variable and the inverse braiding -/

/-- A tensor product moves past the empty tensor product by the unitors. -/
theorem braid_nil_right_hom : ∀ {m : ℕ} (k : Fin m → ι) (l : Fin 0 → ι),
    (S.braid c k l).hom = S.obj k ◁ (S.nilIso l).hom ≫ (ρ_ (S.obj k)).hom ≫
      (λ_ (S.obj k)).inv ≫ (S.nilIso l).inv ▷ S.obj k
  | 0, k, l => (unitor_swap_of_unit_iso (S.nilIso k) (S.nilIso l)).symm
  | m + 1, k, l => by
    rw [braid_cons_hom, braid_nil_right_hom (fun j ↦ k j.succ) l, braidOne_nil_hom,
      ← whiskerRight_comp_unitSwap (S.nilIso l) (S.consIso k).inv, hom_inv_whiskerRight_assoc]

/-- The recursion for `braid` in its second variable: move the first block past the first factor
of the second block, then past the remaining ones. -/
theorem braid_cons_right_hom : ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ι) (l : Fin (m₂ + 1) → ι),
    (S.braid c k l).hom = S.obj k ◁ (S.consIso l).hom ≫ (α_ _ _ _).inv ≫
      (S.braidRight c k (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ≫ (α_ _ _ _).hom ≫
      X (l 0) ◁ (S.braid c k fun j ↦ l j.succ).hom ≫ (α_ _ _ _).inv ≫
      (S.consIso l).inv ▷ S.obj k
  | 0, _, k, l => by
    rw [braid_nil_hom, braid_nil_hom, braidRight_nil_hom]
    exact unitSwap_eq_of_iso_tensor (S.nilIso k) (S.consIso l)
  | m₁ + 1, m₂, k, l => by
    rw [braid_cons_hom, braid_cons_right_hom (fun j ↦ k j.succ) l, braidOne_cons_hom,
      braidRight_cons_hom, braid_cons_hom]
    have h₁ := whiskerLeft_inv_whiskerRight_comp_associator_inv (S.consIso l) (X (k 0))
      (S.obj fun j ↦ k j.succ)
    have h₂ := whiskerLeft_inv_whiskerRight_comp_associator_hom (S.consIso k) (X (l 0))
      (S.obj fun j ↦ l j.succ)
    calc _ = (S.consIso k).hom ▷ S.obj l ⊗≫
          X (k 0) ◁ S.obj (fun j ↦ k j.succ) ◁ (S.consIso l).hom ⊗≫
          X (k 0) ◁ (S.braidRight c (fun j ↦ k j.succ) (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          X (k 0) ◁ X (l 0) ◁ (S.braid c (fun j ↦ k j.succ) fun j ↦ l j.succ).hom ⊗≫
          (X (k 0) ◁ ((S.consIso l).inv ▷ S.obj fun j ↦ k j.succ) ≫ (α_ _ _ _).inv ≫
            (X (k 0) ◁ (S.consIso l).hom) ▷ S.obj (fun j ↦ k j.succ)) ⊗≫
          (c (k 0) (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ▷ S.obj (fun j ↦ k j.succ) ⊗≫
          X (l 0) ◁ (S.braidOne c (k 0) fun j ↦ l j.succ).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
          (S.consIso l).inv ▷ X (k 0) ▷ S.obj (fun j ↦ k j.succ) ⊗≫
          S.obj l ◁ (S.consIso k).inv := by monoidal
      _ = (S.consIso k).hom ▷ S.obj l ⊗≫
          X (k 0) ◁ S.obj (fun j ↦ k j.succ) ◁ (S.consIso l).hom ⊗≫
          X (k 0) ◁ (S.braidRight c (fun j ↦ k j.succ) (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          ((X (k 0) ⊗ X (l 0)) ◁ (S.braid c (fun j ↦ k j.succ) fun j ↦ l j.succ).hom ≫
            (c (k 0) (l 0)).hom ▷ (S.obj (fun j ↦ l j.succ) ⊗ S.obj fun j ↦ k j.succ)) ⊗≫
          X (l 0) ◁ (S.braidOne c (k 0) fun j ↦ l j.succ).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
          ((S.consIso l).inv ▷ (X (k 0) ⊗ S.obj fun j ↦ k j.succ) ≫
            S.obj l ◁ (S.consIso k).inv) := by
        rw [h₁]
        monoidal
      _ = ((S.consIso k).hom ▷ S.obj l ≫ (X (k 0) ⊗ S.obj fun j ↦ k j.succ) ◁ (S.consIso l).hom) ⊗≫
          X (k 0) ◁ (S.braidRight c (fun j ↦ k j.succ) (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          (c (k 0) (l 0)).hom ▷ S.obj (fun j ↦ k j.succ) ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          X (l 0) ◁ X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) fun j ↦ l j.succ).hom ⊗≫
          X (l 0) ◁ (S.braidOne c (k 0) fun j ↦ l j.succ).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
          ((X (l 0) ⊗ S.obj fun j ↦ l j.succ) ◁ (S.consIso k).inv ≫
            (S.consIso l).inv ▷ S.obj k) := by
        rw [whisker_exchange, ← whisker_exchange (S.consIso l).inv]
        monoidal
      _ = S.obj k ◁ (S.consIso l).hom ⊗≫
          (S.consIso k).hom ▷ X (l 0) ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          X (k 0) ◁ (S.braidRight c (fun j ↦ k j.succ) (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          (c (k 0) (l 0)).hom ▷ S.obj (fun j ↦ k j.succ) ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          ((X (l 0) ◁ (S.consIso k).inv) ▷ S.obj (fun j ↦ l j.succ) ≫ (α_ _ _ _).hom ≫
            X (l 0) ◁ ((S.consIso k).hom ▷ S.obj fun j ↦ l j.succ)) ⊗≫
          X (l 0) ◁ X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) fun j ↦ l j.succ).hom ⊗≫
          X (l 0) ◁ (S.braidOne c (k 0) fun j ↦ l j.succ).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
          X (l 0) ◁ S.obj (fun j ↦ l j.succ) ◁ (S.consIso k).inv ⊗≫
          (S.consIso l).inv ▷ S.obj k := by
        rw [h₂, ← whisker_exchange]
        monoidal
      _ = _ := by monoidal

/-- The braiding built from the inverses of the `c i j` is the inverse of the braiding built from
`c`, with the two blocks exchanged. A statement about `braid c k l` for all `c` therefore yields
its mirror image, in which the roles of the two blocks are exchanged. -/
theorem braid_symm {m₁ m₂ : ℕ} (k : Fin m₁ → ι) (l : Fin m₂ → ι) :
    S.braid (fun i j ↦ (c j i).symm) l k = (S.braid c k l).symm := by
  ext
  rw [Iso.symm_hom, eq_comm]
  apply Iso.inv_ext
  induction m₂ with
  | zero =>
    rw [braid_nil_right_hom, braid_nil_hom]
    simp
  | succ m₂ ih =>
    rw [braid_cons_right_hom, braid_cons_hom, braidRight]
    simp only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ih,
      whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
      whiskerLeft_hom_inv]

/-! ### Concatenation and the hexagon identities -/

/-- The concatenation isomorphism `S.obj k ⊗ S.obj l ≅ S.obj (tuplePrepend k l)`, built from
associators and the left unitor by recursion on the length of `k`. -/
def prependIso : ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ι) (l : Fin m₂ → ι),
    S.obj k ⊗ S.obj l ≅ S.obj (tuplePrepend k l)
  | 0, _, k, l => whiskerRightIso (S.nilIso k) (S.obj l) ≪≫ λ_ (S.obj l)
  | m₁ + 1, _, k, l => whiskerRightIso (S.consIso k) (S.obj l) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (prependIso (fun j ↦ k j.succ) l) ≪≫
      (S.consIso (tuplePrepend (m₁ := m₁ + 1) k l)).symm

/-- Concatenation with the empty tensor product on the left is the left unitor. -/
theorem prependIso_nil_hom {m : ℕ} (k : Fin 0 → ι) (l : Fin m → ι) :
    (S.prependIso k l).hom = (S.nilIso k).hom ▷ S.obj l ≫ (λ_ (S.obj l)).hom := by rfl

/-- The recursive step of the concatenation isomorphism. -/
theorem prependIso_cons_hom {m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ι) (l : Fin m₂ → ι) :
    (S.prependIso k l).hom = (S.consIso k).hom ▷ S.obj l ≫ (α_ _ _ _).hom ≫
      X (k 0) ◁ (S.prependIso (fun j ↦ k j.succ) l).hom ≫
      (S.consIso (tuplePrepend (m₁ := m₁ + 1) k l)).inv := by rfl

/-- `S.consIso (tuplePrepend k l)`, with its target written through the first entry of `k` and
the concatenation of the remaining entries of `k` with `l`. -/
private def consPrependIso {m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ι) (l : Fin m₂ → ι) :
    S.obj (tuplePrepend k l) ≅ X (k 0) ⊗ S.obj (tuplePrepend (fun j ↦ k j.succ) l) :=
  S.consIso (tuplePrepend (m₁ := m₁ + 1) k l)

private theorem prependIso_cons_hom_aux {m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ι) (l : Fin m₂ → ι) :
    (S.prependIso k l).hom = (S.consIso k).hom ▷ S.obj l ≫ (α_ _ _ _).hom ≫
      X (k 0) ◁ (S.prependIso (fun j ↦ k j.succ) l).hom ≫ (S.consPrependIso k l).inv := by rfl

private theorem braidOne_tuplePrepend_cons_hom (i : ι) {m₁ m₂ : ℕ} (k : Fin (m₁ + 1) → ι)
    (l : Fin m₂ → ι) :
    (S.braidOne c i (tuplePrepend k l)).hom = X i ◁ (S.consPrependIso k l).hom ≫ (α_ _ _ _).inv ≫
      (c i (k 0)).hom ▷ S.obj (tuplePrepend (fun j ↦ k j.succ) l) ≫ (α_ _ _ _).hom ≫
      X (k 0) ◁ (S.braidOne c i (tuplePrepend (fun j ↦ k j.succ) l)).hom ≫ (α_ _ _ _).inv ≫
      (S.consPrependIso k l).inv ▷ X i := by rfl

private theorem braid_tuplePrepend_cons_hom {m₁ m₂ m₃ : ℕ} (k : Fin (m₁ + 1) → ι)
    (k' : Fin m₂ → ι) (l : Fin m₃ → ι) :
    (S.braid c (tuplePrepend k k') l).hom = (S.consPrependIso k k').hom ▷ S.obj l ≫
      (α_ _ _ _).hom ≫ X (k 0) ◁ (S.braid c (tuplePrepend (fun j ↦ k j.succ) k') l).hom ≫
      (α_ _ _ _).inv ≫ (S.braidOne c (k 0) l).hom ▷ S.obj (tuplePrepend (fun j ↦ k j.succ) k') ≫
      (α_ _ _ _).hom ≫ S.obj l ◁ (S.consPrependIso k k').inv := by rfl

/-- The hexagon identity for `braidOne`: moving one factor past a concatenation is moving it past
the first block and then past the second. -/
theorem braidOne_tuplePrepend (i : ι) : ∀ {m₁ m₂ : ℕ} (l₁ : Fin m₁ → ι) (l₂ : Fin m₂ → ι),
    X i ◁ (S.prependIso l₁ l₂).hom ≫ (S.braidOne c i (tuplePrepend l₁ l₂)).hom =
      (α_ _ _ _).inv ≫ (S.braidOne c i l₁).hom ▷ S.obj l₂ ≫ (α_ _ _ _).hom ≫
        S.obj l₁ ◁ (S.braidOne c i l₂).hom ≫ (α_ _ _ _).inv ≫ (S.prependIso l₁ l₂).hom ▷ X i
  | 0, _, l₁, l₂ => by
    rw [prependIso_nil_hom, braidOne_nil_hom]
    dsimp only [tuplePrepend_zero_left]
    symm
    calc _ = X i ◁ (S.nilIso l₁).hom ▷ S.obj l₂ ⊗≫
          ((S.nilIso l₁).inv ▷ (X i ⊗ S.obj l₂) ≫ S.obj l₁ ◁ (S.braidOne c i l₂).hom) ⊗≫
          (S.nilIso l₁).hom ▷ (S.obj l₂ ⊗ X i) ⊗≫ 𝟙 _ := by monoidal
      _ = X i ◁ (S.nilIso l₁).hom ▷ S.obj l₂ ⊗≫ 𝟙_ C ◁ (S.braidOne c i l₂).hom ⊗≫
          ((S.nilIso l₁).inv ▷ (S.obj l₂ ⊗ X i) ≫ (S.nilIso l₁).hom ▷ (S.obj l₂ ⊗ X i)) ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        rw [inv_hom_whiskerRight]
        monoidal
  | m₁ + 1, m₂, l₁, l₂ => by
    rw [prependIso_cons_hom_aux, braidOne_tuplePrepend_cons_hom, S.braidOne_cons_hom c i l₁]
    simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
    trans X i ◁ (S.consIso l₁).hom ▷ S.obj l₂ ⊗≫
      (c i (l₁ 0)).hom ▷ S.obj (fun j ↦ l₁ j.succ) ▷ S.obj l₂ ⊗≫
      X (l₁ 0) ◁ (S.braidOne c i fun j ↦ l₁ j.succ).hom ▷ S.obj l₂ ⊗≫
      X (l₁ 0) ◁ S.obj (fun j ↦ l₁ j.succ) ◁ (S.braidOne c i l₂).hom ⊗≫
      X (l₁ 0) ◁ (S.prependIso (fun j ↦ l₁ j.succ) l₂).hom ▷ X i ⊗≫
      (S.consPrependIso l₁ l₂).inv ▷ X i
    · calc _ = X i ◁ (S.consIso l₁).hom ▷ S.obj l₂ ⊗≫
            ((X i ⊗ X (l₁ 0)) ◁ (S.prependIso (fun j ↦ l₁ j.succ) l₂).hom ≫
              (c i (l₁ 0)).hom ▷ S.obj (tuplePrepend (fun j ↦ l₁ j.succ) l₂)) ⊗≫
            X (l₁ 0) ◁ (S.braidOne c i (tuplePrepend (fun j ↦ l₁ j.succ) l₂)).hom ⊗≫
            (S.consPrependIso l₁ l₂).inv ▷ X i := by monoidal
        _ = X i ◁ (S.consIso l₁).hom ▷ S.obj l₂ ⊗≫
            (c i (l₁ 0)).hom ▷ (S.obj (fun j ↦ l₁ j.succ) ⊗ S.obj l₂) ⊗≫
            X (l₁ 0) ◁ (X i ◁ (S.prependIso (fun j ↦ l₁ j.succ) l₂).hom ≫
              (S.braidOne c i (tuplePrepend (fun j ↦ l₁ j.succ) l₂)).hom) ⊗≫
            (S.consPrependIso l₁ l₂).inv ▷ X i := by
          rw [whisker_exchange]
          monoidal
        _ = _ := by
          rw [braidOne_tuplePrepend i (fun j ↦ l₁ j.succ) l₂]
          monoidal
    · symm
      calc _ = X i ◁ (S.consIso l₁).hom ▷ S.obj l₂ ⊗≫
            (c i (l₁ 0)).hom ▷ S.obj (fun j ↦ l₁ j.succ) ▷ S.obj l₂ ⊗≫
            X (l₁ 0) ◁ (S.braidOne c i fun j ↦ l₁ j.succ).hom ▷ S.obj l₂ ⊗≫
            (S.consIso l₁).inv ▷ (X i ⊗ S.obj l₂) ⊗≫
            (S.obj l₁ ◁ (S.braidOne c i l₂).hom ≫ (S.consIso l₁).hom ▷ (S.obj l₂ ⊗ X i)) ⊗≫
            X (l₁ 0) ◁ (S.prependIso (fun j ↦ l₁ j.succ) l₂).hom ▷ X i ⊗≫
            (S.consPrependIso l₁ l₂).inv ▷ X i := by monoidal
        _ = X i ◁ (S.consIso l₁).hom ▷ S.obj l₂ ⊗≫
            (c i (l₁ 0)).hom ▷ S.obj (fun j ↦ l₁ j.succ) ▷ S.obj l₂ ⊗≫
            X (l₁ 0) ◁ (S.braidOne c i fun j ↦ l₁ j.succ).hom ▷ S.obj l₂ ⊗≫
            ((S.consIso l₁).inv ▷ (X i ⊗ S.obj l₂) ≫ (S.consIso l₁).hom ▷ (X i ⊗ S.obj l₂)) ⊗≫
            X (l₁ 0) ◁ S.obj (fun j ↦ l₁ j.succ) ◁ (S.braidOne c i l₂).hom ⊗≫
            X (l₁ 0) ◁ (S.prependIso (fun j ↦ l₁ j.succ) l₂).hom ▷ X i ⊗≫
            (S.consPrependIso l₁ l₂).inv ▷ X i := by
          rw [whisker_exchange]
          monoidal
        _ = _ := by
          rw [inv_hom_whiskerRight]
          monoidal

/-- The hexagon identity for `braid` in its first variable: moving a concatenation past a tensor
product is moving the second block past it and then the first. -/
theorem braid_tuplePrepend_left : ∀ {m₁ m₂ m₃ : ℕ} (k₁ : Fin m₁ → ι) (k₂ : Fin m₂ → ι)
    (l : Fin m₃ → ι),
    (S.prependIso k₁ k₂).hom ▷ S.obj l ≫ (S.braid c (tuplePrepend k₁ k₂) l).hom =
      (α_ _ _ _).hom ≫ S.obj k₁ ◁ (S.braid c k₂ l).hom ≫ (α_ _ _ _).inv ≫
        (S.braid c k₁ l).hom ▷ S.obj k₂ ≫ (α_ _ _ _).hom ≫ S.obj l ◁ (S.prependIso k₁ k₂).hom
  | 0, _, _, k₁, k₂, l => by
    rw [prependIso_nil_hom, braid_nil_hom]
    dsimp only [tuplePrepend_zero_left]
    symm
    calc _ = 𝟙 _ ⊗≫
          (S.obj k₁ ◁ (S.braid c k₂ l).hom ≫ (S.nilIso k₁).hom ▷ (S.obj l ⊗ S.obj k₂)) ⊗≫
          S.obj l ◁ ((S.nilIso k₁).inv ▷ S.obj k₂ ≫ (S.nilIso k₁).hom ▷ S.obj k₂) ⊗≫
          𝟙 _ := by monoidal
      _ = _ := by
        rw [whisker_exchange, inv_hom_whiskerRight]
        monoidal
  | m₁ + 1, m₂, _, k₁, k₂, l => by
    rw [prependIso_cons_hom_aux, braid_tuplePrepend_cons_hom, S.braid_cons_hom c k₁]
    simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    trans (S.consIso k₁).hom ▷ S.obj k₂ ▷ S.obj l ⊗≫
      X (k₁ 0) ◁ S.obj (fun j ↦ k₁ j.succ) ◁ (S.braid c k₂ l).hom ⊗≫
      X (k₁ 0) ◁ (S.braid c (fun j ↦ k₁ j.succ) l).hom ▷ S.obj k₂ ⊗≫
      (S.braidOne c (k₁ 0) l).hom ▷ S.obj (fun j ↦ k₁ j.succ) ▷ S.obj k₂ ⊗≫
      S.obj l ◁ X (k₁ 0) ◁ (S.prependIso (fun j ↦ k₁ j.succ) k₂).hom ⊗≫
      S.obj l ◁ (S.consPrependIso k₁ k₂).inv
    · calc _ = (S.consIso k₁).hom ▷ S.obj k₂ ▷ S.obj l ⊗≫
            X (k₁ 0) ◁ ((S.prependIso (fun j ↦ k₁ j.succ) k₂).hom ▷ S.obj l ≫
              (S.braid c (tuplePrepend (fun j ↦ k₁ j.succ) k₂) l).hom) ⊗≫
            (S.braidOne c (k₁ 0) l).hom ▷ S.obj (tuplePrepend (fun j ↦ k₁ j.succ) k₂) ⊗≫
            S.obj l ◁ (S.consPrependIso k₁ k₂).inv := by monoidal
        _ = (S.consIso k₁).hom ▷ S.obj k₂ ▷ S.obj l ⊗≫
            X (k₁ 0) ◁ S.obj (fun j ↦ k₁ j.succ) ◁ (S.braid c k₂ l).hom ⊗≫
            X (k₁ 0) ◁ (S.braid c (fun j ↦ k₁ j.succ) l).hom ▷ S.obj k₂ ⊗≫
            ((X (k₁ 0) ⊗ S.obj l) ◁ (S.prependIso (fun j ↦ k₁ j.succ) k₂).hom ≫
              (S.braidOne c (k₁ 0) l).hom ▷ S.obj (tuplePrepend (fun j ↦ k₁ j.succ) k₂)) ⊗≫
            S.obj l ◁ (S.consPrependIso k₁ k₂).inv := by
          rw [braid_tuplePrepend_left (fun j ↦ k₁ j.succ) k₂ l]
          monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal
    · symm
      calc _ = 𝟙 _ ⊗≫
            (S.obj k₁ ◁ (S.braid c k₂ l).hom ≫ (S.consIso k₁).hom ▷ (S.obj l ⊗ S.obj k₂)) ⊗≫
            X (k₁ 0) ◁ (S.braid c (fun j ↦ k₁ j.succ) l).hom ▷ S.obj k₂ ⊗≫
            (S.braidOne c (k₁ 0) l).hom ▷ S.obj (fun j ↦ k₁ j.succ) ▷ S.obj k₂ ⊗≫
            S.obj l ◁ ((S.consIso k₁).inv ▷ S.obj k₂ ≫ (S.consIso k₁).hom ▷ S.obj k₂) ⊗≫
            S.obj l ◁ X (k₁ 0) ◁ (S.prependIso (fun j ↦ k₁ j.succ) k₂).hom ⊗≫
            S.obj l ◁ (S.consPrependIso k₁ k₂).inv := by monoidal
        _ = _ := by
          rw [whisker_exchange, inv_hom_whiskerRight]
          monoidal

/-- The hexagon identity for `braid` in its second variable, the mirror image of
`braid_tuplePrepend_left` under `braid_symm`: moving a tensor product past a concatenation is
moving it past the first block and then past the second. -/
theorem braid_tuplePrepend_right {m₁ m₂ m₃ : ℕ} (k : Fin m₁ → ι) (l₁ : Fin m₂ → ι)
    (l₂ : Fin m₃ → ι) :
    S.obj k ◁ (S.prependIso l₁ l₂).hom ≫ (S.braid c k (tuplePrepend l₁ l₂)).hom =
      (α_ _ _ _).inv ≫ (S.braid c k l₁).hom ▷ S.obj l₂ ≫ (α_ _ _ _).hom ≫
        S.obj l₁ ◁ (S.braid c k l₂).hom ≫ (α_ _ _ _).inv ≫ (S.prependIso l₁ l₂).hom ▷ S.obj k := by
  have h := S.braid_tuplePrepend_left (fun i j ↦ (c j i).symm) l₁ l₂ k
  simp only [braid_symm, Iso.symm_hom] at h
  rw [← cancel_mono (S.braid c k (tuplePrepend l₁ l₂)).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  simp only [Category.assoc]
  rw [h]
  simp

/-! ### Naturality -/

/-- A morphism `f` between two tensor products that commutes with moving the tensor products past
one factor commutes with moving them past any tensor product. -/
theorem braid_naturality_left {m₁ m₁' : ℕ} {k : Fin m₁ → ι} {k' : Fin m₁' → ι}
    (f : S.obj k ⟶ S.obj k')
    (hf : ∀ j, f ▷ X j ≫ (S.braidRight c k' j).hom = (S.braidRight c k j).hom ≫ X j ◁ f) :
    ∀ {m₂ : ℕ} (l : Fin m₂ → ι),
      f ▷ S.obj l ≫ (S.braid c k' l).hom = (S.braid c k l).hom ≫ S.obj l ◁ f
  | 0, l => by
    rw [braid_nil_right_hom, braid_nil_right_hom, ← whisker_exchange_assoc,
      rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange]
    simp only [Category.assoc]
  | m₂ + 1, l => by
    rw [braid_cons_right_hom, braid_cons_right_hom]
    calc _ = (f ▷ S.obj l ≫ S.obj k' ◁ (S.consIso l).hom) ⊗≫
          (S.braidRight c k' (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          X (l 0) ◁ (S.braid c k' fun j ↦ l j.succ).hom ⊗≫ (S.consIso l).inv ▷ S.obj k' := by
          monoidal
      _ = S.obj k ◁ (S.consIso l).hom ⊗≫
          (f ▷ X (l 0) ≫ (S.braidRight c k' (l 0)).hom) ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          X (l 0) ◁ (S.braid c k' fun j ↦ l j.succ).hom ⊗≫ (S.consIso l).inv ▷ S.obj k' := by
        rw [← whisker_exchange]
        monoidal
      _ = S.obj k ◁ (S.consIso l).hom ⊗≫
          (S.braidRight c k (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          X (l 0) ◁ (f ▷ S.obj (fun j ↦ l j.succ) ≫ (S.braid c k' fun j ↦ l j.succ).hom) ⊗≫
          (S.consIso l).inv ▷ S.obj k' := by
        rw [hf]
        monoidal
      _ = S.obj k ◁ (S.consIso l).hom ⊗≫
          (S.braidRight c k (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
          X (l 0) ◁ (S.braid c k fun j ↦ l j.succ).hom ⊗≫
          ((X (l 0) ⊗ S.obj fun j ↦ l j.succ) ◁ f ≫ (S.consIso l).inv ▷ S.obj k') := by
        rw [braid_naturality_left f hf fun j ↦ l j.succ]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- A morphism `g` between two tensor products that commutes with one factor moving past them
commutes with any tensor product moving past them: the mirror image of `braid_naturality_left`
under `braid_symm`. -/
theorem braid_naturality_right {m₂ m₂' : ℕ} {l : Fin m₂ → ι} {l' : Fin m₂' → ι}
    (g : S.obj l ⟶ S.obj l')
    (hg : ∀ i, X i ◁ g ≫ (S.braidOne c i l').hom = (S.braidOne c i l).hom ≫ g ▷ X i)
    {m₁ : ℕ} (k : Fin m₁ → ι) :
    S.obj k ◁ g ≫ (S.braid c k l').hom = (S.braid c k l).hom ≫ g ▷ S.obj k := by
  have h := S.braid_naturality_left (fun i j ↦ (c j i).symm) g (fun i ↦ by
    have hi := hg i
    rw [braidOne_eq_braidRight_symm, braidOne_eq_braidRight_symm, Iso.symm_hom, Iso.symm_hom,
      Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at hi
    exact hi.symm) k
  rw [braid_symm, braid_symm, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
    Iso.eq_inv_comp] at h
  exact h.symm


/-- The morphisms that commute with moving a tensor product past `X j` are closed under tensoring
on the left with a morphism `g` of generating objects that commutes with `c · j`. -/
theorem braidRight_naturality_cons {m m' : ℕ} {k : Fin (m + 1) → ι} {k' : Fin (m' + 1) → ι}
    (j : ι) (g : X (k 0) ⟶ X (k' 0)) (f : S.obj (fun i ↦ k i.succ) ⟶ S.obj fun i ↦ k' i.succ)
    (hg : g ▷ X j ≫ (c (k' 0) j).hom = (c (k 0) j).hom ≫ X j ◁ g)
    (hf : f ▷ X j ≫ (S.braidRight c (fun i ↦ k' i.succ) j).hom =
      (S.braidRight c (fun i ↦ k i.succ) j).hom ≫ X j ◁ f) :
    ((S.consIso k).hom ≫ (g ⊗ₘ f) ≫ (S.consIso k').inv) ▷ X j ≫ (S.braidRight c k' j).hom =
      (S.braidRight c k j).hom ≫ X j ◁ ((S.consIso k).hom ≫ (g ⊗ₘ f) ≫ (S.consIso k').inv) := by
  have h := tensorHom_comp_whiskerLeft_comp_whiskerRight (f₁ := g) (f₂ := f) (f₃ := 𝟙 (X j))
    (by simpa using hg) (by simpa using hf)
  rw [tensorHom_id, id_tensorHom] at h
  rw [braidRight_cons_hom, braidRight_cons_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% h]

/-- The morphisms that commute with moving a tensor product past `S.obj l` are closed under
tensoring on the left with a morphism `g` of generating objects that commutes with moving one
factor past `S.obj l`. -/
theorem braid_naturality_cons {m m' m₂ : ℕ} {k : Fin (m + 1) → ι} {k' : Fin (m' + 1) → ι}
    (l : Fin m₂ → ι) (g : X (k 0) ⟶ X (k' 0))
    (f : S.obj (fun i ↦ k i.succ) ⟶ S.obj fun i ↦ k' i.succ)
    (hg : g ▷ S.obj l ≫ (S.braidOne c (k' 0) l).hom = (S.braidOne c (k 0) l).hom ≫ S.obj l ◁ g)
    (hf : f ▷ S.obj l ≫ (S.braid c (fun i ↦ k' i.succ) l).hom =
      (S.braid c (fun i ↦ k i.succ) l).hom ≫ S.obj l ◁ f) :
    ((S.consIso k).hom ≫ (g ⊗ₘ f) ≫ (S.consIso k').inv) ▷ S.obj l ≫ (S.braid c k' l).hom =
      (S.braid c k l).hom ≫ S.obj l ◁ ((S.consIso k).hom ≫ (g ⊗ₘ f) ≫ (S.consIso k').inv) := by
  have h := tensorHom_comp_whiskerLeft_comp_whiskerRight (f₁ := g) (f₂ := f) (f₃ := 𝟙 (S.obj l))
    (by simpa using hg) (by simpa using hf)
  rw [tensorHom_id, id_tensorHom] at h
  rw [braid_cons_hom, braid_cons_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, inv_hom_whiskerRight_assoc,
    whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% h]

/-! ### The Yang–Baxter equation -/

end IteratedTensor

/-- The Yang–Baxter equation for a family `c i j : X i ⊗ X j ≅ X j ⊗ X i`: on
`X i ⊗ (X j ⊗ X l)`, exchanging the first two factors, then the last two, then the first two is
exchanging the last two, then the first two, then the last two. -/
@[expose] def IsYangBaxterFamily (c : ∀ i j, X i ⊗ X j ≅ X j ⊗ X i) : Prop :=
  ∀ i j l, ((α_ (X i) (X j) (X l)).inv ≫ (c i j).hom ▷ X l ≫ (α_ (X j) (X i) (X l)).hom) ≫
      X j ◁ (c i l).hom ≫ ((α_ (X j) (X l) (X i)).inv ≫ (c j l).hom ▷ X i ≫
        (α_ (X l) (X j) (X i)).hom) =
    X i ◁ (c j l).hom ≫ ((α_ (X i) (X l) (X j)).inv ≫ (c i l).hom ▷ X j ≫
      (α_ (X l) (X i) (X j)).hom) ≫ X l ◁ (c i j).hom

namespace IteratedTensor

variable (S : IteratedTensor X) {c : ∀ i j, X i ⊗ X j ≅ X j ⊗ X i}

/-- If `c` satisfies the Yang–Baxter equation, then moving two factors one after the other past a
tensor product commutes with applying `c` to these two factors. -/
theorem braidOne_comp_braidOne_comm (hYB : IsYangBaxterFamily c) (i j : ι) :
    ∀ {m : ℕ} (l : Fin m → ι),
      (c i j).hom ▷ S.obj l ≫ (α_ _ _ _).hom ≫ X j ◁ (S.braidOne c i l).hom ≫ (α_ _ _ _).inv ≫
          (S.braidOne c j l).hom ▷ X i ≫ (α_ _ _ _).hom =
        (α_ _ _ _).hom ≫ X i ◁ (S.braidOne c j l).hom ≫ (α_ _ _ _).inv ≫
          (S.braidOne c i l).hom ▷ X j ≫ (α_ _ _ _).hom ≫ S.obj l ◁ (c i j).hom
  | 0, l => by
    have h₁ := whiskerRight_comp_unitSwap (S.nilIso l) (c i j).hom
    have h₂ := whiskerRight_comp_unitSwap (S.nilIso l) (𝟙 (X j ⊗ X i))
    rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id] at h₂
    rw [braidOne_nil_hom, braidOne_nil_hom, ← h₂, h₁]
  | m + 1, l => by
    have h₁ := whiskerLeft_inv_whiskerRight_comp_associator_inv (S.consIso l) (X j) (X i)
    have h₂ := whiskerLeft_inv_whiskerRight_comp_associator_inv (S.consIso l) (X i) (X j)
    have ih := braidOne_comp_braidOne_comm hYB i j fun j ↦ l j.succ
    rw [braidOne_cons_hom, braidOne_cons_hom]
    trans (X i ⊗ X j) ◁ (S.consIso l).hom ⊗≫
      X i ◁ (c j (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
      X i ◁ X (l 0) ◁ (S.braidOne c j fun j ↦ l j.succ).hom ⊗≫
      (c i (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ▷ X j ⊗≫
      X (l 0) ◁ (S.braidOne c i fun j ↦ l j.succ).hom ▷ X j ⊗≫
      (S.consIso l).inv ▷ X i ▷ X j ⊗≫ S.obj l ◁ (c i j).hom
    · calc _ = ((c i j).hom ▷ S.obj l ≫ (X j ⊗ X i) ◁ (S.consIso l).hom) ⊗≫
            X j ◁ (c i (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
            X j ◁ X (l 0) ◁ (S.braidOne c i fun j ↦ l j.succ).hom ⊗≫
            (X j ◁ ((S.consIso l).inv ▷ X i) ≫ (α_ _ _ _).inv ≫
              (X j ◁ (S.consIso l).hom) ▷ X i) ⊗≫
            (c j (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ▷ X i ⊗≫
            X (l 0) ◁ (S.braidOne c j fun j ↦ l j.succ).hom ▷ X i ⊗≫
            (S.consIso l).inv ▷ X j ▷ X i ⊗≫ 𝟙 _ := by monoidal
        _ = (X i ⊗ X j) ◁ (S.consIso l).hom ⊗≫
            (c i j).hom ▷ (X (l 0) ⊗ S.obj fun j ↦ l j.succ) ⊗≫
            X j ◁ (c i (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
            ((X j ⊗ X (l 0)) ◁ (S.braidOne c i fun j ↦ l j.succ).hom ≫
              (c j (l 0)).hom ▷ (S.obj (fun j ↦ l j.succ) ⊗ X i)) ⊗≫
            X (l 0) ◁ (S.braidOne c j fun j ↦ l j.succ).hom ▷ X i ⊗≫
            (S.consIso l).inv ▷ X j ▷ X i ⊗≫ 𝟙 _ := by
          rw [h₁, ← whisker_exchange]
          monoidal
        _ = (X i ⊗ X j) ◁ (S.consIso l).hom ⊗≫
            (((α_ (X i) (X j) (X (l 0))).inv ≫ (c i j).hom ▷ X (l 0) ≫
                (α_ (X j) (X i) (X (l 0))).hom) ≫
              X j ◁ (c i (l 0)).hom ≫ ((α_ (X j) (X (l 0)) (X i)).inv ≫ (c j (l 0)).hom ▷ X i ≫
                (α_ (X (l 0)) (X j) (X i)).hom)) ▷ S.obj (fun j ↦ l j.succ) ⊗≫
            X (l 0) ◁ X j ◁ (S.braidOne c i fun j ↦ l j.succ).hom ⊗≫
            X (l 0) ◁ (S.braidOne c j fun j ↦ l j.succ).hom ▷ X i ⊗≫
            (S.consIso l).inv ▷ X j ▷ X i ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
        _ = (X i ⊗ X j) ◁ (S.consIso l).hom ⊗≫
            X i ◁ (c j (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
            (c i (l 0)).hom ▷ X j ▷ S.obj (fun j ↦ l j.succ) ⊗≫
            X (l 0) ◁ ((c i j).hom ▷ S.obj (fun j ↦ l j.succ) ≫ (α_ _ _ _).hom ≫
              X j ◁ (S.braidOne c i fun j ↦ l j.succ).hom ≫ (α_ _ _ _).inv ≫
              (S.braidOne c j fun j ↦ l j.succ).hom ▷ X i ≫ (α_ _ _ _).hom) ⊗≫
            (S.consIso l).inv ▷ X j ▷ X i ⊗≫ 𝟙 _ := by
          rw [hYB i j (l 0)]
          monoidal
        _ = (X i ⊗ X j) ◁ (S.consIso l).hom ⊗≫
            X i ◁ (c j (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
            ((c i (l 0)).hom ▷ (X j ⊗ S.obj fun j ↦ l j.succ) ≫
              (X (l 0) ⊗ X i) ◁ (S.braidOne c j fun j ↦ l j.succ).hom) ⊗≫
            X (l 0) ◁ (S.braidOne c i fun j ↦ l j.succ).hom ▷ X j ⊗≫
            ((X (l 0) ⊗ S.obj fun j ↦ l j.succ) ◁ (c i j).hom ≫
              (S.consIso l).inv ▷ (X j ⊗ X i)) ⊗≫ 𝟙 _ := by
          rw [ih]
          monoidal
        _ = _ := by
          rw [← whisker_exchange (c i (l 0)).hom, whisker_exchange (S.consIso l).inv]
          monoidal
    · symm
      calc _ = (X i ⊗ X j) ◁ (S.consIso l).hom ⊗≫
            X i ◁ (c j (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ⊗≫
            X i ◁ X (l 0) ◁ (S.braidOne c j fun j ↦ l j.succ).hom ⊗≫
            (X i ◁ ((S.consIso l).inv ▷ X j) ≫ (α_ _ _ _).inv ≫
              (X i ◁ (S.consIso l).hom) ▷ X j) ⊗≫
            (c i (l 0)).hom ▷ S.obj (fun j ↦ l j.succ) ▷ X j ⊗≫
            X (l 0) ◁ (S.braidOne c i fun j ↦ l j.succ).hom ▷ X j ⊗≫
            (S.consIso l).inv ▷ X i ▷ X j ⊗≫ S.obj l ◁ (c i j).hom := by monoidal
        _ = _ := by
          rw [h₂]
          monoidal

/-! ### Monoidal functors -/

end IteratedTensor

section Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The image `F(X i) ⊗ F(X j) ≅ F(X j) ⊗ F(X i)` of `c i j` under a monoidal functor `F`. -/
def mapCrossing (c : ∀ i j, X i ⊗ X j ≅ X j ⊗ X i) (i j : ι) :
    F.obj (X i) ⊗ F.obj (X j) ≅ F.obj (X j) ⊗ F.obj (X i) :=
  Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (c i j) ≪≫ (Functor.Monoidal.μIso F _ _).symm

/-- The tensorator of `F` intertwines the image of `c i j` with `F(c i j)`. -/
theorem μ_comp_map_crossing (c : ∀ i j, X i ⊗ X j ≅ X j ⊗ X i) (i j : ι) :
    μ F (X i) (X j) ≫ F.map (c i j).hom = (mapCrossing F c i j).hom ≫ μ F (X j) (X i) := by
  simp [mapCrossing]

/-- A monoidal functor sends the unitor swap of `A` with an object `Y ≅ 𝟙_ C` to the unitor swap
of `F(A)` with `F(Y)`. -/
private theorem map_unitSwap_right {A Y : C} (e : Y ≅ 𝟙_ C) :
    μ F A Y ≫ F.map (A ◁ e.hom ≫ (ρ_ A).hom ≫ (λ_ A).inv ≫ e.inv ▷ A) =
      (F.obj A ◁ (F.map e.hom ≫ η F) ≫ (ρ_ (F.obj A)).hom ≫ (λ_ (F.obj A)).inv ≫
        (ε F ≫ F.map e.inv) ▷ F.obj A) ≫ μ F Y A := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
    ← μ_natural_right_assoc F A e.hom, Functor.Monoidal.map_rightUnitor_assoc F A,
    Functor.Monoidal.map_leftUnitor_inv_assoc F A, ← μ_natural_left F e.inv A]
  simp only [Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc]

/-- A monoidal functor sends the unitor swap of an object `X ≅ 𝟙_ C` with `Y` to the unitor swap
of `F(X)` with `F(Y)`. -/
private theorem map_unitSwap_left {A Y : C} (e : A ≅ 𝟙_ C) :
    μ F A Y ≫ F.map (e.hom ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ e.inv) =
      ((F.map e.hom ≫ η F) ▷ F.obj Y ≫ (λ_ (F.obj Y)).hom ≫ (ρ_ (F.obj Y)).inv ≫
        F.obj Y ◁ (ε F ≫ F.map e.inv)) ≫ μ F Y A := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp,
    ← μ_natural_left_assoc F e.hom Y, Functor.Monoidal.map_leftUnitor_assoc F Y,
    Functor.Monoidal.map_rightUnitor_inv_assoc F Y, ← μ_natural_right F Y e.inv]
  simp only [Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc]

/-- A monoidal functor that sends `s` to `s'` and `t` to `t'` sends the composite of `s` and `t`
moving `A` past `Y ≅ B ⊗ T` to the composite of `s'` and `t'`. -/
private theorem map_hexagon_right {A B T Y : C} (e : Y ≅ B ⊗ T) {s : A ⊗ B ⟶ B ⊗ A}
    {t : A ⊗ T ⟶ T ⊗ A} {s' : F.obj A ⊗ F.obj B ⟶ F.obj B ⊗ F.obj A}
    {t' : F.obj A ⊗ F.obj T ⟶ F.obj T ⊗ F.obj A}
    (hs : μ F A B ≫ F.map s = s' ≫ μ F B A) (ht : μ F A T ≫ F.map t = t' ≫ μ F T A) :
    μ F A Y ≫ F.map (A ◁ e.hom ≫ (α_ A B T).inv ≫ s ▷ T ≫ (α_ B A T).hom ≫ B ◁ t ≫
        (α_ B T A).inv ≫ e.inv ▷ A) =
      (F.obj A ◁ (F.map e.hom ≫ δ F B T) ≫ (α_ _ _ _).inv ≫ s' ▷ F.obj T ≫ (α_ _ _ _).hom ≫
        F.obj B ◁ t' ≫ (α_ _ _ _).inv ≫ (μ F B T ≫ F.map e.inv) ▷ F.obj A) ≫ μ F Y A := by
  simp only [Functor.map_comp]
  rw [← μ_natural_right_assoc F A e.hom, Functor.Monoidal.map_associator_inv_assoc F A B T,
    ← μ_natural_left_assoc F s T, ← comp_whiskerRight_assoc, hs, comp_whiskerRight_assoc,
    Functor.Monoidal.map_associator_assoc F B A T]
  simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
  rw [← μ_natural_right_assoc F B t, ← whiskerLeft_comp_assoc (F.obj B), ht,
    whiskerLeft_comp_assoc, Functor.Monoidal.map_associator_inv_assoc F B T A]
  simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  rw [← μ_natural_left F e.inv A]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

/-- A monoidal functor that sends `t` to `t'` and `s` to `s'` sends the composite of `t` and `s`
moving `X ≅ A ⊗ B` past `Y` to the composite of `t'` and `s'`. -/
private theorem map_hexagon_left {A B Z Y : C} (e : Z ≅ A ⊗ B) {t : B ⊗ Y ⟶ Y ⊗ B}
    {s : A ⊗ Y ⟶ Y ⊗ A} {t' : F.obj B ⊗ F.obj Y ⟶ F.obj Y ⊗ F.obj B}
    {s' : F.obj A ⊗ F.obj Y ⟶ F.obj Y ⊗ F.obj A}
    (ht : μ F B Y ≫ F.map t = t' ≫ μ F Y B) (hs : μ F A Y ≫ F.map s = s' ≫ μ F Y A) :
    μ F Z Y ≫ F.map (e.hom ▷ Y ≫ (α_ A B Y).hom ≫ A ◁ t ≫ (α_ A Y B).inv ≫ s ▷ B ≫
        (α_ Y A B).hom ≫ Y ◁ e.inv) =
      ((F.map e.hom ≫ δ F A B) ▷ F.obj Y ≫ (α_ _ _ _).hom ≫ F.obj A ◁ t' ≫ (α_ _ _ _).inv ≫
        s' ▷ F.obj B ≫ (α_ _ _ _).hom ≫ F.obj Y ◁ (μ F A B ≫ F.map e.inv)) ≫ μ F Y Z := by
  simp only [Functor.map_comp]
  rw [← μ_natural_left_assoc F e.hom Y, Functor.Monoidal.map_associator_assoc F A B Y]
  simp only [Functor.Monoidal.μ_δ_assoc]
  rw [← μ_natural_right_assoc F A t, ← whiskerLeft_comp_assoc, ht, whiskerLeft_comp_assoc,
    Functor.Monoidal.map_associator_inv_assoc F A Y B]
  simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  rw [← μ_natural_left_assoc F s B, ← comp_whiskerRight_assoc (μ F A Y), hs,
    comp_whiskerRight_assoc, Functor.Monoidal.map_associator_assoc F Y A B]
  simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
  rw [← μ_natural_right F Y e.inv]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]

namespace IteratedTensor

variable (S : IteratedTensor X) (c : ∀ i j, X i ⊗ X j ≅ X j ⊗ X i)

/-- The image of a choice of iterated tensor products under a monoidal functor `F`: the objects
`F(S.obj k)`, which are iterated tensor products of the objects `F(X i)` through the unit and
tensor constraints of `F`. -/
@[expose] def map : IteratedTensor fun i ↦ F.obj (X i) where
  obj k := F.obj (S.obj k)
  nilIso k := F.mapIso (S.nilIso k) ≪≫ (Functor.Monoidal.εIso F).symm
  consIso k := F.mapIso (S.consIso k) ≪≫ (Functor.Monoidal.μIso F _ _).symm

/-- A monoidal functor `F` sends `braidOne` built from `c` to `braidOne` built from the images of
the `c i j`. -/
theorem map_braidOne (i : ι) : ∀ {m : ℕ} (l : Fin m → ι),
    μ F (X i) (S.obj l) ≫ F.map (S.braidOne c i l).hom =
      ((S.map F).braidOne (mapCrossing F c) i l).hom ≫ μ F (S.obj l) (X i)
  | 0, l => by
    rw [braidOne_nil_hom, braidOne_nil_hom]
    exact map_unitSwap_right F (S.nilIso l)
  | m + 1, l => by
    rw [braidOne_cons_hom, braidOne_cons_hom]
    exact map_hexagon_right F (S.consIso l) (μ_comp_map_crossing F c i (l 0))
      (map_braidOne i fun j ↦ l j.succ)

/-- A monoidal functor `F` sends the braiding built from `c` to the braiding built from the images
of the `c i j`. -/
theorem map_braid : ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ι) (l : Fin m₂ → ι),
    μ F (S.obj k) (S.obj l) ≫ F.map (S.braid c k l).hom =
      ((S.map F).braid (mapCrossing F c) k l).hom ≫ μ F (S.obj l) (S.obj k)
  | 0, _, k, l => by
    rw [braid_nil_hom, braid_nil_hom]
    exact map_unitSwap_left F (S.nilIso k)
  | m₁ + 1, _, k, l => by
    rw [braid_cons_hom, braid_cons_hom]
    exact map_hexagon_left F (S.consIso k) (map_braid (fun j ↦ k j.succ) l)
      (S.map_braidOne F c (k 0) l)

end IteratedTensor

end Functor

/-! ### Braided categories -/

namespace IteratedTensor

variable (S : IteratedTensor X)

section Braided

variable [BraidedCategory C]

/-- In a braided category, moving one factor past a tensor product by the braidings of the
generating objects is the braiding. -/
theorem braidOne_eq_braiding (i : ι) : ∀ {m : ℕ} (l : Fin m → ι),
    S.braidOne (fun i j ↦ β_ (X i) (X j)) i l = β_ (X i) (S.obj l)
  | 0, l => by
    ext
    rw [braidOne_nil_hom, ← Category.assoc (ρ_ (X i)).hom, ← braiding_tensorUnit_right,
      BraidedCategory.braiding_naturality_right_assoc, hom_inv_whiskerRight, Category.comp_id]
  | m + 1, l => by
    ext
    rw [braidOne_cons_hom, braidOne_eq_braiding i fun j ↦ l j.succ,
      ← cancel_mono ((S.consIso l).hom ▷ X i)]
    simp only [Category.assoc, inv_hom_whiskerRight, Category.comp_id]
    rw [← BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]

/-- In a braided category, the braiding of two tensor products built from the braidings of the
generating objects is the braiding. -/
theorem braid_eq_braiding : ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ι) (l : Fin m₂ → ι),
    S.braid (fun i j ↦ β_ (X i) (X j)) k l = β_ (S.obj k) (S.obj l)
  | 0, _, k, l => by
    ext
    rw [braid_nil_hom, ← Category.assoc (λ_ (S.obj l)).hom, ← braiding_tensorUnit_left,
      BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_hom_inv, Category.comp_id]
  | m₁ + 1, _, k, l => by
    ext
    rw [braid_cons_hom, braid_eq_braiding (fun j ↦ k j.succ) l, braidOne_eq_braiding,
      ← cancel_mono (S.obj l ◁ (S.consIso k).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id]
    rw [← BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]

end Braided

variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D)
  [F.Monoidal]

open Functor.LaxMonoidal in
/-- A monoidal functor to a braided category that sends the isomorphisms `c i j` to the braidings
sends the braiding built from `c` to the braiding. -/
theorem map_braid_eq_braiding {c : ∀ i j, X i ⊗ X j ≅ X j ⊗ X i}
    (hc : ∀ i j, μ F (X i) (X j) ≫ F.map (c i j).hom =
      (β_ (F.obj (X i)) (F.obj (X j))).hom ≫ μ F (X j) (X i))
    {m₁ m₂ : ℕ} (k : Fin m₁ → ι) (l : Fin m₂ → ι) :
    μ F (S.obj k) (S.obj l) ≫ F.map (S.braid c k l).hom =
      (β_ (F.obj (S.obj k)) (F.obj (S.obj l))).hom ≫ μ F (S.obj l) (S.obj k) := by
  have h : mapCrossing F c = fun i j ↦ β_ (F.obj (X i)) (F.obj (X j)) := by
    funext i j
    ext
    simp [mapCrossing, reassoc_of% hc i j]
  rw [map_braid, h, braid_eq_braiding]
  rfl


end IteratedTensor

end Papers.arxiv_1210_6437
