/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Papers.arxiv_1210_6437.HexagonRecursionWord
public import Papers.arxiv_1210_6437.HexagonRecursionYangBaxter
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Braiding tensor powers by a Yang–Baxter operator

Let `V` be an object of a monoidal category and `R : V ⊗ V ≅ V ⊗ V` an isomorphism. The
isomorphism `ybBraid R m p : V^{⊗m} ⊗ V^{⊗p} ≅ V^{⊗p} ⊗ V^{⊗m}` moves `m` tensor factors past `p`
tensor factors, using one copy of `R` for each pair of factors. It is the construction of
`HexagonRecursion` for a single generating object: the tensor powers `TauCeti.tensorPow V m`,
associated to the right, are the iterated tensor products `tensorPowIterated V`, and the block
decompositions `TauCeti.tensorPowAddIso V m p : V^{⊗m} ⊗ V^{⊗p} ≅ V^{⊗(p + m)}` are its
concatenation isomorphisms (`prependIso_tensorPowIterated`).

When `R` satisfies the Yang–Baxter equation, the braidings are natural with respect to `R` acting
on two adjacent factors, and hence with respect to every endomorphism of a tensor power that is
built from such copies of `R`.

## Main definitions

* `tensorPowIterated V`: the tensor powers of `V` as iterated tensor products.
* `ybBraidOne R m`: the isomorphism `V ⊗ V^{⊗m} ≅ V^{⊗m} ⊗ V` moving one factor past `m` factors.
* `ybBraid R m p`: the isomorphism `V^{⊗m} ⊗ V^{⊗p} ≅ V^{⊗p} ⊗ V^{⊗m}`.
* `IsYangBaxter f`: the Yang–Baxter equation for `f : V ⊗ V ⟶ V ⊗ V`.
* `CommutesWithBraidLeft R f`, `CommutesWithBraidRight R f`: naturality of `ybBraid R m p` in its
  first and in its second variable with respect to an endomorphism `f` of `V^{⊗m}`.

## Main results

* `ybBraid_add_left`: the hexagon identity expressing `ybBraid` at a sum of exponents in its first
  variable through `TauCeti.tensorPowAddIso`.
* `ybBraid_symm`: the braiding built from `R⁻¹` is the inverse of the braiding built from `R`,
  with the two blocks exchanged.
* `commutesWithBraidLeft_R`, `commutesWithBraidLeft_R_symm`: if `R` satisfies the Yang–Baxter
  equation, then `R` acting on the first two factors of `V^{⊗(m + 2)}` commutes with the braidings
  built from `R` and from `R⁻¹`.
* `commutesWithBraidLeft_comp`, `commutesWithBraidLeft_whiskerLeft`: the endomorphisms commuting
  with the braidings are closed under composition and under `V ◁ ·`.
* `commutesWithBraidRight_iff`: naturality in the second variable for `R` is naturality in the
  first variable for `R⁻¹`.
* `isSplitEpi_tensorHom`, `isSplitMono_tensorHom`, `zeroStrand_conj`: general facts about tensor
  products of split morphisms and about tensoring with an object isomorphic to the unit.
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace Papers.arxiv_1210_6437

section YangBaxter

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-! ### Tensor powers and their braidings -/

/-- The tensor powers `TauCeti.tensorPow V m` of an object `V`, as iterated tensor products of the
one-member family `V`. -/
@[expose, reducible] def tensorPowIterated (V : C) : IteratedTensor fun _ : Unit ↦ V where
  obj {m} _ := tensorPow V m
  nilIso _ := Iso.refl _
  consIso _ := Iso.refl _

/-- The concatenation isomorphisms of the tensor powers are the block decompositions
`TauCeti.tensorPowAddIso`. -/
theorem prependIso_tensorPowIterated (V : C) (m p : ℕ) :
    (tensorPowIterated V).prependIso (fun _ : Fin m ↦ ()) (fun _ : Fin p ↦ ()) =
      tensorPowAddIso V m p := by
  ext
  induction m with
  | zero => simp [IteratedTensor.prependIso_nil_hom]
  | succ m ih =>
    rw [IteratedTensor.prependIso_cons_hom, ih, tensorPowAddIso_succ_hom]
    simp

/-- The isomorphism $V \otimes V^{\otimes m} \cong V^{\otimes m} \otimes V$ moving one factor past
`m` factors, applying $R : V \otimes V \cong V \otimes V$ once for each of them. -/
def ybBraidOne {V : C} (R : V ⊗ V ≅ V ⊗ V) (m : ℕ) : V ⊗ tensorPow V m ≅ tensorPow V m ⊗ V :=
  (tensorPowIterated V).braidOne (fun _ _ ↦ R) () fun _ : Fin m ↦ ()

/-- `ybBraidOne R 0` is the composite of the unitors. -/
theorem ybBraidOne_zero {V : C} (R : V ⊗ V ≅ V ⊗ V) :
    ybBraidOne R 0 = (ρ_ V).trans (λ_ V).symm := by
  ext
  simp [ybBraidOne, IteratedTensor.braidOne_nil_hom]

/-- The recursive step of `ybBraidOne`: apply `R` to the first two factors, then move the second
factor past the remaining `m` factors. -/
theorem ybBraidOne_succ {V : C} (R : V ⊗ V ≅ V ⊗ V) (m : ℕ) :
    ybBraidOne R (m + 1) =
      (α_ V V (tensorPow V m)).symm ≪≫
        (R ⊗ᵢ Iso.refl (tensorPow V m)) ≪≫
        (α_ V V (tensorPow V m)) ≪≫
        (Iso.refl V ⊗ᵢ ybBraidOne R m) ≪≫
        (α_ V (tensorPow V m) V).symm := by
  ext
  rw [ybBraidOne, IteratedTensor.braidOne_cons_hom]
  simp [ybBraidOne]

/-- The isomorphism $V^{\otimes m} \otimes V^{\otimes p} \cong V^{\otimes p} \otimes V^{\otimes m}$
moving `m` factors past `p` factors, one factor at a time by `ybBraidOne R p`. -/
def ybBraid {V : C} (R : V ⊗ V ≅ V ⊗ V) (m p : ℕ) :
    tensorPow V m ⊗ tensorPow V p ≅ tensorPow V p ⊗ tensorPow V m :=
  (tensorPowIterated V).braid (fun _ _ ↦ R) (fun _ : Fin m ↦ ()) fun _ : Fin p ↦ ()

/-- `ybBraid R 0 p` is the composite of the unitors. -/
theorem ybBraid_zero {V : C} (R : V ⊗ V ≅ V ⊗ V) (p : ℕ) :
    ybBraid R 0 p = (λ_ (tensorPow V p)).trans (ρ_ (tensorPow V p)).symm := by
  ext
  simp [ybBraid, IteratedTensor.braid_nil_hom]

/-- The recursive step of `ybBraid`: move the last `m` factors of $V^{\otimes (m + 1)}$ past
$V^{\otimes p}$, then the remaining factor. -/
theorem ybBraid_succ {V : C} (R : V ⊗ V ≅ V ⊗ V) (m p : ℕ) :
    ybBraid R (m + 1) p =
      (α_ V (tensorPow V m) (tensorPow V p)) ≪≫
        (Iso.refl V ⊗ᵢ ybBraid R m p) ≪≫
        (α_ V (tensorPow V p) (tensorPow V m)).symm ≪≫
        (ybBraidOne R p ⊗ᵢ Iso.refl (tensorPow V m)) ≪≫
        (α_ (tensorPow V p) V (tensorPow V m)) := by
  ext
  rw [ybBraid, IteratedTensor.braid_cons_hom]
  simp [ybBraid, ybBraidOne]

/-- The Yang–Baxter equation `f₁₂ ≫ f₂₃ ≫ f₁₂ = f₂₃ ≫ f₁₂ ≫ f₂₃` for `f : V ⊗ V ⟶ V ⊗ V`, where
`f₁₂` and `f₂₃` are `f` acting on the first two and on the last two factors of `V ⊗ (V ⊗ V)`.
This is the predicate `CategoryTheory.MonoidalCategory.IsYangBaxterEnd` of `PaperLib`, unfolded. -/
@[expose] def IsYangBaxter {V : C} (f : V ⊗ V ⟶ V ⊗ V) : Prop :=
  ((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ≫ (V ◁ f) ≫
      ((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) =
    (V ◁ f) ≫ ((α_ V V V).inv ≫ (f ▷ V) ≫ (α_ V V V).hom) ≫ (V ◁ f)

/-- The inverse of an isomorphism satisfying the Yang–Baxter equation satisfies it. -/
theorem IsYangBaxter.inv {V : C} {R : V ⊗ V ≅ V ⊗ V} (hYB : IsYangBaxter R.hom) :
    IsYangBaxter R.inv := by
  let a : V ⊗ V ⊗ V ≅ V ⊗ V ⊗ V := (α_ V V V).symm ≪≫ whiskerRightIso R V ≪≫ α_ V V V
  let b : V ⊗ V ⊗ V ≅ V ⊗ V ⊗ V := whiskerLeftIso V R
  have h : a ≪≫ b ≪≫ a = b ≪≫ a ≪≫ b := Iso.ext hYB
  simpa only [IsYangBaxter, a, b, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
    whiskerLeftIso_inv, Category.assoc] using congrArg Iso.inv h

/-- The hexagon identity for `ybBraid` in its first variable: moving $V^{\otimes (m₂ + m₁)}$ past
$V^{\otimes p}$ is moving $V^{\otimes m₂}$ and then $V^{\otimes m₁}$ past it. -/
theorem ybBraid_add_left {V : C} (R : V ⊗ V ≅ V ⊗ V) (m₁ m₂ p : ℕ) :
    ((tensorPowAddIso V m₁ m₂).hom ▷ tensorPow V p) ≫ (ybBraid R (m₂ + m₁) p).hom =
      (α_ (tensorPow V m₁) (tensorPow V m₂) (tensorPow V p)).hom ≫
        (tensorPow V m₁ ◁ (ybBraid R m₂ p).hom) ≫
        (α_ (tensorPow V m₁) (tensorPow V p) (tensorPow V m₂)).inv ≫
        ((ybBraid R m₁ p).hom ▷ tensorPow V m₂) ≫
        (α_ (tensorPow V p) (tensorPow V m₁) (tensorPow V m₂)).hom ≫
        (tensorPow V p ◁ (tensorPowAddIso V m₁ m₂).hom) := by
  have h := (tensorPowIterated V).braid_tuplePrepend_left (fun _ _ ↦ R) (fun _ : Fin m₁ ↦ ())
    (fun _ : Fin m₂ ↦ ()) (fun _ : Fin p ↦ ())
  rw [prependIso_tensorPowIterated] at h
  exact h

/-- The braiding built from `R⁻¹` is the inverse of the braiding built from `R`, with the two
blocks exchanged. -/
theorem ybBraid_symm {V : C} (R : V ⊗ V ≅ V ⊗ V) (m p : ℕ) :
    ybBraid R.symm p m = (ybBraid R m p).symm :=
  (tensorPowIterated V).braid_symm (fun _ _ ↦ R) _ _

/-- The braiding `ybBraid R m p` is the product of copies of `R` along the standard reduced word
`DotUqGlBullet.blockWord m p` of the permutation moving a block of `m` strands past a block of `p`
strands. -/
theorem isWordProduct_ybBraid {V : C} (R : V ⊗ V ≅ V ⊗ V) (m p : ℕ) :
    (tensorPowIterated V).IsWordProduct (fun _ _ ↦ R) (DotUqGlBullet.blockWord m p)
      (ybBraid R m p).hom :=
  (tensorPowIterated V).isWordProduct_braid (fun _ _ ↦ R) _ _

/-- Moving one factor past one factor is `R`, up to unitors. -/
theorem ybBraidOne_one_hom {V : C} (R : V ⊗ V ≅ V ⊗ V) :
    (ybBraidOne R 1).hom = (V ◁ (ρ_ V).hom) ≫ R.hom ≫ ((ρ_ V).inv ▷ V) := by
  rw [ybBraidOne_succ, ybBraidOne_zero]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    id_tensorHom]
  monoidal

/-- Moving one factor past `m` factors by `ybBraid` is `ybBraidOne`, up to unitors. -/
theorem ybBraid_one_left_hom {V : C} (R : V ⊗ V ≅ V ⊗ V) (m : ℕ) :
    (ybBraid R 1 m).hom =
      ((ρ_ V).hom ▷ tensorPow V m) ≫ (ybBraidOne R m).hom ≫ (tensorPow V m ◁ (ρ_ V).inv) := by
  rw [ybBraid_succ, ybBraid_zero]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id,
    id_tensorHom]
  monoidal

/-! ### Endomorphisms commuting with the braidings -/

/-- An endomorphism `f` of $V^{\otimes m}$ commutes with `ybBraid R m p` for every `p`, where `f`
acts on the factors being moved. -/
@[expose] def CommutesWithBraidLeft {V : C} (R : V ⊗ V ≅ V ⊗ V) {m : ℕ}
    (f : tensorPow V m ⟶ tensorPow V m) : Prop :=
  ∀ p : ℕ, (f ▷ tensorPow V p) ≫ (ybBraid R m p).hom =
    (ybBraid R m p).hom ≫ (tensorPow V p ◁ f)

/-- An endomorphism `f` of $V^{\otimes m}$ commutes with `ybBraid R p m` for every `p`, where `f`
acts on the factors being passed. -/
@[expose] def CommutesWithBraidRight {V : C} (R : V ⊗ V ≅ V ⊗ V) {m : ℕ}
    (f : tensorPow V m ⟶ tensorPow V m) : Prop :=
  ∀ p : ℕ, (tensorPow V p ◁ f) ≫ (ybBraid R p m).hom =
    (ybBraid R p m).hom ≫ (f ▷ tensorPow V p)

/-- The identity commutes with `ybBraid R m p`. -/
theorem commutesWithBraidLeft_id {V : C} (R : V ⊗ V ≅ V ⊗ V) (m : ℕ) :
    CommutesWithBraidLeft R (𝟙 (tensorPow V m)) := by
  intro p; simp

/-- A composite of endomorphisms commuting with `ybBraid R m p` for every `p` commutes with it. -/
theorem commutesWithBraidLeft_comp {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f g : tensorPow V m ⟶ tensorPow V m}
    (hf : CommutesWithBraidLeft R f) (hg : CommutesWithBraidLeft R g) :
    CommutesWithBraidLeft R (f ≫ g) := by
  intro p
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hg p, ← Category.assoc, hf p,
    Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- If `f` commutes with `ybBraid R m p` for every `p`, then `V ◁ f` commutes with
`ybBraid R (m + 1) p` for every `p`. -/
theorem commutesWithBraidLeft_whiskerLeft {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f : tensorPow V m ⟶ tensorPow V m} (hf : CommutesWithBraidLeft R f) :
    CommutesWithBraidLeft R (m := m + 1) (V ◁ f) := fun p ↦ by
  simpa [ybBraid, ybBraidOne] using (tensorPowIterated V).braid_naturality_cons (fun _ _ ↦ R)
    (k := fun _ : Fin (m + 1) ↦ ()) (k' := fun _ : Fin (m + 1) ↦ ()) (fun _ : Fin p ↦ ()) (𝟙 V) f
    (by simp) (hf p)

/-- If `R` satisfies the Yang–Baxter equation, then moving two factors one after the other past
$V^{\otimes m}$ by `ybBraidOne R m` commutes with applying `R` to these two factors. -/
theorem ybBraidOne_comm_R {V : C} (R : V ⊗ V ≅ V ⊗ V) (hYB : IsYangBaxter R.hom) (m : ℕ) :
    (R.hom ▷ tensorPow V m) ≫ (α_ V V (tensorPow V m)).hom ≫
      (V ◁ (ybBraidOne R m).hom) ≫ (α_ V (tensorPow V m) V).inv ≫
      ((ybBraidOne R m).hom ▷ V) ≫ (α_ (tensorPow V m) V V).hom =
    (α_ V V (tensorPow V m)).hom ≫
      (V ◁ (ybBraidOne R m).hom) ≫ (α_ V (tensorPow V m) V).inv ≫
      ((ybBraidOne R m).hom ▷ V) ≫ (α_ (tensorPow V m) V V).hom ≫
      (tensorPow V m ◁ R.hom) :=
  (tensorPowIterated V).braidOne_comp_braidOne_comm (c := fun _ _ ↦ R) (fun _ _ _ ↦ hYB) () ()
    fun _ : Fin m ↦ ()

/-- If `R` satisfies the Yang–Baxter equation, then so do the braidings `ybBraid R` of tensor
powers: on $V^{\otimes m} \otimes V^{\otimes p} \otimes V^{\otimes r}$, exchanging the first two
blocks, then the last two, then the first two is exchanging the last two, then the first two,
then the last two. -/
theorem ybBraid_comp_ybBraid_comm {V : C} (R : V ⊗ V ≅ V ⊗ V) (hYB : IsYangBaxter R.hom)
    (m p r : ℕ) :
    (ybBraid R m p).hom ▷ tensorPow V r ≫ (α_ _ _ _).hom ≫ tensorPow V p ◁ (ybBraid R m r).hom ≫
        (α_ _ _ _).inv ≫ (ybBraid R p r).hom ▷ tensorPow V m ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ tensorPow V m ◁ (ybBraid R p r).hom ≫ (α_ _ _ _).inv ≫
        (ybBraid R m r).hom ▷ tensorPow V p ≫ (α_ _ _ _).hom ≫
        tensorPow V r ◁ (ybBraid R m p).hom :=
  (tensorPowIterated V).braid_comp_braid_comm (c := fun _ _ ↦ R) (fun _ _ _ ↦ hYB) _ _ _

/-- If `R` satisfies the Yang–Baxter equation, then `R` acting on the first two factors of
$V^{\otimes (m + 2)}$ commutes with `ybBraid R (m + 2) p` for every `p`. -/
theorem commutesWithBraidLeft_R {V : C} (R : V ⊗ V ≅ V ⊗ V) (hYB : IsYangBaxter R.hom) (m : ℕ) :
    CommutesWithBraidLeft R (m := m + 2)
      ((α_ V V (tensorPow V m)).inv ≫ (R.hom ▷ tensorPow V m) ≫
        (α_ V V (tensorPow V m)).hom) := by
  intro p
  rw [ybBraid_succ, ybBraid_succ]
  simp only [tensorPow, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
    tensorHom_id, id_tensorHom]
  -- `R` commutes with the braiding of the remaining factors, and then with the two factors it
  -- acts on moving past `V^{⊗p}` (`ybBraidOne_comm_R`).
  calc _ = 𝟙 _ ⊗≫ (R.hom ▷ (tensorPow V m ⊗ tensorPow V p) ≫ (V ⊗ V) ◁ (ybBraid R m p).hom) ⊗≫
        V ◁ ((ybBraidOne R p).hom ▷ tensorPow V m) ⊗≫
        (ybBraidOne R p).hom ▷ (V ⊗ tensorPow V m) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (V ⊗ V) ◁ (ybBraid R m p).hom ⊗≫
        ((R.hom ▷ tensorPow V p) ≫ (α_ V V (tensorPow V p)).hom ≫
          (V ◁ (ybBraidOne R p).hom) ≫ (α_ V (tensorPow V p) V).inv ≫
          ((ybBraidOne R p).hom ▷ V) ≫ (α_ (tensorPow V p) V V).hom) ▷ tensorPow V m ⊗≫
        𝟙 _ := by
      rw [← MonoidalCategory.whisker_exchange]
      monoidal
    _ = _ := by
      rw [ybBraidOne_comm_R R hYB p]
      monoidal

/-! ### Linear combinations of endomorphisms commuting with the braidings -/

section Linear

variable {K : Type*} [Semiring K] [Preadditive C] [Linear K C] [MonoidalPreadditive C]
  [MonoidalLinear K C]

/-- A sum of endomorphisms commuting with `ybBraid R m p` for every `p` commutes with it. -/
theorem commutesWithBraidLeft_add {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f g : tensorPow V m ⟶ tensorPow V m}
    (hf : CommutesWithBraidLeft R f) (hg : CommutesWithBraidLeft R g) :
    CommutesWithBraidLeft R (f + g) := fun p ↦ by
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, hf p, hg p,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]

/-- A scalar multiple of an endomorphism commuting with `ybBraid R m p` for every `p` commutes
with it. -/
theorem commutesWithBraidLeft_smul {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ} (c : K)
    {f : tensorPow V m ⟶ tensorPow V m} (hf : CommutesWithBraidLeft R f) :
    CommutesWithBraidLeft R (c • f) := fun p ↦ by
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hf p, ← Linear.comp_smul,
    MonoidalLinear.whiskerLeft_smul]

end Linear

/-- An endomorphism commutes with the braiding built from `R` in the second variable exactly when
it commutes with the braiding built from `R⁻¹` in the first variable. -/
theorem commutesWithBraidRight_iff {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {f : tensorPow V m ⟶ tensorPow V m} :
    CommutesWithBraidRight R f ↔ CommutesWithBraidLeft R.symm f := by
  refine forall_congr' fun p ↦ ?_
  rw [ybBraid_symm, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, eq_comm]

/-- If the inverse of an automorphism of $V^{\otimes m}$ commutes with `ybBraid R m p` for every
`p`, then so does the automorphism. -/
theorem commutesWithBraidLeft_hom_of_inv {V : C} {R : V ⊗ V ≅ V ⊗ V} {m : ℕ}
    {e : tensorPow V m ≅ tensorPow V m} (h : CommutesWithBraidLeft R e.inv) :
    CommutesWithBraidLeft R e.hom := fun p ↦ by
  rw [← cancel_epi (e.inv ▷ tensorPow V p), inv_hom_whiskerRight_assoc, reassoc_of% h p,
    whiskerLeft_inv_hom, Category.comp_id]

/-- If `R` satisfies the Yang–Baxter equation, then `R` acting on the first two factors of
$V^{\otimes (m + 2)}$ commutes with the braiding `ybBraid R⁻¹ (m + 2) p` built from `R⁻¹`, for
every `p`. -/
theorem commutesWithBraidLeft_R_symm {V : C} (R : V ⊗ V ≅ V ⊗ V) (hYB : IsYangBaxter R.hom)
    (m : ℕ) :
    CommutesWithBraidLeft R.symm (m := m + 2)
      ((α_ V V (tensorPow V m)).inv ≫ (R.hom ▷ tensorPow V m) ≫
        (α_ V V (tensorPow V m)).hom) :=
  commutesWithBraidLeft_hom_of_inv (m := m + 2)
    (e := show V ⊗ V ⊗ tensorPow V m ≅ V ⊗ V ⊗ tensorPow V m from
      (α_ V V (tensorPow V m)).symm ≪≫ whiskerRightIso R (tensorPow V m) ≪≫
        α_ V V (tensorPow V m))
    (by simpa using commutesWithBraidLeft_R R.symm hYB.inv m)

/-! ### Tensor products of split morphisms and objects isomorphic to the unit -/

/-- A tensor product of split epimorphisms is a split epimorphism. -/
theorem isSplitEpi_tensorHom {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B')
    [IsSplitEpi f] [IsSplitEpi g] :
    IsSplitEpi (f ⊗ₘ g) :=
  ⟨⟨⟨section_ f ⊗ₘ section_ g, by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, IsSplitEpi.id, IsSplitEpi.id,
      MonoidalCategory.id_tensorHom_id]⟩⟩⟩

/-- A tensor product of split monomorphisms is a split monomorphism. -/
theorem isSplitMono_tensorHom {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B')
    [IsSplitMono f] [IsSplitMono g] :
    IsSplitMono (f ⊗ₘ g) :=
  ⟨⟨⟨retraction f ⊗ₘ retraction g, by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, IsSplitMono.id, IsSplitMono.id,
      MonoidalCategory.id_tensorHom_id]⟩⟩⟩

/-- Tensoring an endomorphism `f` of `V ⊗ M` on the left with an object `Z` isomorphic to the
unit and removing `Z` again by the unitor gives back `f`. -/
theorem zeroStrand_conj {Z V M : C}
    (z : Z ≅ 𝟙_ C) (f : V ⊗ M ⟶ V ⊗ M) :
    ((λ_ V).inv ≫ z.inv ▷ V) ▷ M ≫ (α_ Z V M).hom ≫ Z ◁ f ≫ (α_ Z V M).inv ≫
        (z.hom ▷ V ≫ (λ_ V).hom) ▷ M = f := by
  calc ((λ_ V).inv ≫ z.inv ▷ V) ▷ M ≫ (α_ Z V M).hom ≫ Z ◁ f ≫ (α_ Z V M).inv ≫
        (z.hom ▷ V ≫ (λ_ V).hom) ▷ M
      = (λ_ V).inv ▷ M ≫ (α_ (𝟙_ C) V M).hom ≫ (z.inv ▷ (V ⊗ M) ≫ Z ◁ f) ≫
          z.hom ▷ (V ⊗ M) ≫ (α_ (𝟙_ C) V M).inv ≫ (λ_ V).hom ▷ M := by monoidal
    _ = (λ_ V).inv ▷ M ≫ (α_ (𝟙_ C) V M).hom ≫ (𝟙_ C ◁ f ≫ z.inv ▷ (V ⊗ M)) ≫
          z.hom ▷ (V ⊗ M) ≫ (α_ (𝟙_ C) V M).inv ≫ (λ_ V).hom ▷ M := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = (λ_ V).inv ▷ M ≫ (α_ (𝟙_ C) V M).hom ≫ 𝟙_ C ◁ f ≫ (α_ (𝟙_ C) V M).inv ≫
          (λ_ V).hom ▷ M := by
        simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
          Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
    _ = f := by monoidal

end YangBaxter

end Papers.arxiv_1210_6437
