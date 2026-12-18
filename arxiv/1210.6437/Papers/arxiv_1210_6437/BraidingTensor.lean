/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingTop
public import Papers.arxiv_1210_6437.SpiderPrepend
public import Papers.arxiv_1210_6437.HexagonRecursionWord

/-!
# Tensor-Product Braiding on `fundTensorObj`

Extends `fundBraid` from `BraidingFund` to arbitrary tensor products `fundTensorObj` of
fundamental representations. The tensor products are the iterated tensor products `fundTensor` of
the family `fundObj K q n`, and the braidings are those of `HexagonRecursion` for the family
`fundBraid`:

- `fundTensorBraidOne`: one fundamental representation moves past a tensor product;
- `fundTensorBraidRight`: a tensor product moves past one fundamental representation;
- `fundTensorBraid`: a tensor product moves past another one.

The hexagon identities are `IteratedTensor.braid_tuplePrepend_left` and
`IteratedTensor.braid_tuplePrepend_right`.

`fundTensorBraidRightOf` is `fundTensorBraidRight` for an arbitrary `IsHeckeYangBaxter` operator;
at the inverse $R$-matrix it is the inverse of `fundTensorBraidOne`
(`fundTensorBraidOne_eq_symm`).

In the proof of Theorem 6.2.1 this file defines the braiding on the objects of
$\mathcal{R}ep(\mathrm{SL}_n)$; naturality is proved in `BraidingLadderNat` and
`BraidingRepCat`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section FundTensorBraiding

variable {K : Type u} [Field K] {q : K}

/-! ### Prepend and cast isomorphisms for `fundTensorObj` -/

/-- Cast-free associativity isomorphism
`fundTensorObj K q n (finPrepend k l) ≅ fundTensorObj K q n k ⊗ fundTensorObj K q n l`. -/
def fundTensorPrependIso (q : K) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ),
      fundTensorObj K q n (finPrepend k l) ≅
        fundTensorObj K q n k ⊗ fundTensorObj K q n l
  | 0, _, _, l => (λ_ (fundTensorObj K q n l)).symm
  | m₁ + 1, _, k, l =>
    (Iso.refl (fundObj K q n (k 0)) ⊗ᵢ
      fundTensorPrependIso q n (fun j : Fin m₁ ↦ k j.succ) l) ≪≫
    (α_ (fundObj K q n (k 0))
      (fundTensorObj K q n (fun j : Fin m₁ ↦ k j.succ))
      (fundTensorObj K q n l)).symm

/-- For an empty first sequence `fundTensorPrependIso` is the inverse left unitor. -/
theorem fundTensorPrependIso_zero_hom {n m₂ : ℕ}
    (k : Fin 0 → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorPrependIso q n k l).hom = (λ_ (fundTensorObj K q n l)).inv := by rfl

/-- For an empty first sequence the inverse of `fundTensorPrependIso` is the left unitor. -/
theorem fundTensorPrependIso_zero_inv {n m₂ : ℕ}
    (k : Fin 0 → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorPrependIso q n k l).inv = (λ_ (fundTensorObj K q n l)).hom := by rfl

/-- The recursive step of `fundTensorPrependIso`: prepend the tail, then reassociate. -/
theorem fundTensorPrependIso_succ_hom {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorPrependIso q n k l).hom =
      (fundObj K q n (k 0) ◁
        (fundTensorPrependIso q n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫
      (α_ (fundObj K q n (k 0))
        (fundTensorObj K q n (fun j : Fin m₁ ↦ k j.succ))
        (fundTensorObj K q n l)).inv := by
  -- Unfold `fundTensorPrependIso` at `m₁ + 1` (`Iso.trans`, `tensorIso`, `Iso.refl`)
  change (𝟙 (fundObj K q n (k 0)) ⊗ₘ
      (fundTensorPrependIso q n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫ _ = _
  rw [id_tensorHom]; rfl

/-- The recursive step of the inverse of `fundTensorPrependIso`: reassociate, then split the
tail. -/
theorem fundTensorPrependIso_succ_inv {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorPrependIso q n k l).inv =
      (α_ (fundObj K q n (k 0))
        (fundTensorObj K q n (fun j : Fin m₁ ↦ k j.succ))
        (fundTensorObj K q n l)).hom ≫
      (fundObj K q n (k 0) ◁
        (fundTensorPrependIso q n (fun j : Fin m₁ ↦ k j.succ) l).inv) := by
  -- Unfold `(fundTensorPrependIso ...).inv` at `m₁ + 1` (`Iso.trans`, `tensorIso`, `Iso.refl`)
  change _ ≫ (𝟙 (fundObj K q n (k 0)) ⊗ₘ
      (fundTensorPrependIso q n (fun j : Fin m₁ ↦ k j.succ) l).inv) = _
  rw [id_tensorHom]; rfl

/-- Equality of `fundTensorObj` under reindexing equal lengths. -/
theorem fundTensorObj_cast {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (hkl : ∀ i : Fin m₁, k i = l ⟨i.val, h ▸ i.isLt⟩) :
    fundTensorObj K q n k = fundTensorObj K q n l := by
  subst h
  congr 1
  funext i
  exact hkl i

/-! ### The braidings of tensor products of fundamental representations -/

/-- The tensor products `fundTensorObj K q n k` of fundamental representations, as iterated
tensor products of the family $\bigwedge_q^k \mathbb{C}_q^n$. -/
@[expose, reducible] def fundTensor (K : Type u) [Field K] (q : K) (n : ℕ) :
    IteratedTensor (fundObj K q n) where
  obj k := fundTensorObj K q n k
  nilIso _ := Iso.refl _
  consIso _ := Iso.refl _

/-- Braiding a single fundamental representation $\bigwedge_q^a \mathbb{C}_q^n$ on the left
past a tensor product `fundTensorObj K q n l`. -/
def fundTensorBraidOne (hq : IsGenericQuantumParameter q) (v : Kˣ) (n a : ℕ) {m : ℕ}
    (l : Fin m → ℕ) :
    fundObj K q n a ⊗ fundTensorObj K q n l ≅ fundTensorObj K q n l ⊗ fundObj K q n a :=
  (fundTensor K q n).braidOne (fundBraid hq v n) a l

/-- Moving a tensor product `fundTensorObj K q n k` of fundamental representations past a single
one, $\bigwedge_q^b \mathbb{C}_q^n$, by the isomorphisms `fundBraidOf` induced by a Hecke
Yang–Baxter operator `R`. For `R` the normalized $R$-matrix this is the braiding
`fundTensorBraidRight`; for its inverse it is the inverse of `fundTensorBraidOne`
(`fundTensorBraidOne_eq_symm`). -/
def fundTensorBraidRightOf (hq : IsGenericQuantumParameter q) {n : ℕ}
    {R : fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1}
    (hR : IsHeckeYangBaxter n R) {m : ℕ} (k : Fin m → ℕ) (b : ℕ) :
    fundTensorObj K q n k ⊗ fundObj K q n b ≅ fundObj K q n b ⊗ fundTensorObj K q n k :=
  (fundTensor K q n).braidRight (fundBraidOf hq hR) k b

/-- Braiding a tensor product `fundTensorObj K q n k` past a single fundamental representation
$\bigwedge_q^b \mathbb{C}_q^n$ on the right. -/
def fundTensorBraidRight (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) {m : ℕ}
    (k : Fin m → ℕ) (b : ℕ) :
    fundTensorObj K q n k ⊗ fundObj K q n b ≅
      fundObj K q n b ⊗ fundTensorObj K q n k :=
  (fundTensor K q n).braidRight (fundBraid hq v n) k b

/-- The braiding `fundTensorBraidRight` is `fundTensorBraidRightOf` for the normalized
$R$-matrix. -/
theorem fundTensorBraidRight_eq (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) {m : ℕ}
    (k : Fin m → ℕ) (b : ℕ) :
    fundTensorBraidRight hq v n k b =
      fundTensorBraidRightOf hq (isHeckeYangBaxter_jimboRIso hq.ne_zero v n) k b :=
  congrArg (fun c ↦ (fundTensor K q n).braidRight c k b)
    (funext₂ fun k l ↦ fundBraid_eq_fundBraidOf hq v n k l)

/-- Braiding between arbitrary tensor products of fundamental representations
`fundTensorObj K q n k` and `fundTensorObj K q n l`. -/
def fundTensorBraid (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) :
    fundTensorObj K q n k ⊗ fundTensorObj K q n l ≅
      fundTensorObj K q n l ⊗ fundTensorObj K q n k :=
  (fundTensor K q n).braid (fundBraid hq v n) k l

/-- `fundTensorBraidOne` is the braiding `IteratedTensor.braidOne` of the family `fundBraid`. -/
theorem fundTensorBraidOne_eq_braidOne (hq : IsGenericQuantumParameter q) (v : Kˣ) (n a : ℕ)
    {m : ℕ} (l : Fin m → ℕ) :
    fundTensorBraidOne hq v n a l = (fundTensor K q n).braidOne (fundBraid hq v n) a l := by
  rfl

/-- `fundTensorBraidRightOf` is the braiding `IteratedTensor.braidRight` of the family
`fundBraidOf`. -/
theorem fundTensorBraidRightOf_eq_braidRight (hq : IsGenericQuantumParameter q) {n : ℕ}
    {R : fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1}
    (hR : IsHeckeYangBaxter n R) {m : ℕ} (k : Fin m → ℕ) (b : ℕ) :
    fundTensorBraidRightOf hq hR k b = (fundTensor K q n).braidRight (fundBraidOf hq hR) k b := by
  rfl

/-- `fundTensorBraidRight` is the braiding `IteratedTensor.braidRight` of the family
`fundBraid`. -/
theorem fundTensorBraidRight_eq_braidRight (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    {m : ℕ} (k : Fin m → ℕ) (b : ℕ) :
    fundTensorBraidRight hq v n k b = (fundTensor K q n).braidRight (fundBraid hq v n) k b := by
  rfl

/-- `fundTensorBraid` is the braiding `IteratedTensor.braid` of the family `fundBraid`. -/
theorem fundTensorBraid_eq_braid (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) :
    fundTensorBraid hq v n k l = (fundTensor K q n).braid (fundBraid hq v n) k l := by
  rfl

/-- The braiding `fundTensorBraid` of a tensor product of `m₁` fundamental representations with
one of `m₂` is the product of the braidings `fundBraid` of two fundamental representations along
the standard reduced word `DotUqGlBullet.blockWord m₁ m₂` of the permutation moving a block of
`m₁` strands past a block of `m₂` strands. -/
theorem isWordProduct_fundTensorBraid (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensor K q n).IsWordProduct (fundBraid hq v n) (DotUqGlBullet.blockWord m₁ m₂)
      (fundTensorBraid hq v n k l).hom :=
  (fundTensor K q n).isWordProduct_braid (fundBraid hq v n) k l

/-- The braiding of a single strand with the empty tensor product is the composite of unitors. -/
theorem fundTensorBraidOne_zero_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) (n a : ℕ)
    (l : Fin 0 → ℕ) :
    (fundTensorBraidOne hq v n a l).hom =
      (ρ_ (fundObj K q n a)).hom ≫
        (λ_ (fundObj K q n a)).inv := by
  rw [fundTensorBraidOne, IteratedTensor.braidOne_nil_hom]
  dsimp only [fundTensorObj, Iso.refl_hom, Iso.refl_inv]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The recursive step of `fundTensorBraidOne`: braid the strand past the first factor, then past
the remaining ones. -/
theorem fundTensorBraidOne_succ_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m : ℕ}
    (a : ℕ) (l : Fin (m + 1) → ℕ) :
    (fundTensorBraidOne hq v n a l).hom =
      (α_ (fundObj K q n a) (fundObj K q n (l 0))
        (fundTensorObj K q n (fun j : Fin m ↦ l j.succ))).inv ≫
      ((fundBraid hq v n a (l 0)).hom ▷
        fundTensorObj K q n (fun j : Fin m ↦ l j.succ)) ≫
      (α_ (fundObj K q n (l 0)) (fundObj K q n a)
        (fundTensorObj K q n (fun j : Fin m ↦ l j.succ))).hom ≫
      (fundObj K q n (l 0) ◁
        (fundTensorBraidOne hq v n a (fun j : Fin m ↦ l j.succ)).hom) ≫
      (α_ (fundObj K q n (l 0))
        (fundTensorObj K q n (fun j : Fin m ↦ l j.succ))
        (fundObj K q n a)).inv := by
  rw [fundTensorBraidOne, IteratedTensor.braidOne_cons_hom]
  dsimp only [fundTensorObj, Iso.refl_hom, Iso.refl_inv]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

/-- The recursive step of `fundTensorBraidRightOf`: move the tail past the strand, then the first
factor. -/
theorem fundTensorBraidRightOf_succ_hom (hq : IsGenericQuantumParameter q) {n : ℕ}
    {R : fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1}
    (hR : IsHeckeYangBaxter n R) {m : ℕ} (k : Fin (m + 1) → ℕ) (b : ℕ) :
    (fundTensorBraidRightOf hq hR k b).hom =
      (α_ (fundObj K q n (k 0)) (fundTensorObj K q n (fun j : Fin m ↦ k j.succ))
        (fundObj K q n b)).hom ≫
      (fundObj K q n (k 0) ◁ (fundTensorBraidRightOf hq hR (fun j : Fin m ↦ k j.succ) b).hom) ≫
      (α_ (fundObj K q n (k 0)) (fundObj K q n b)
        (fundTensorObj K q n (fun j : Fin m ↦ k j.succ))).inv ≫
      ((fundBraidOf hq hR (k 0) b).hom ▷ fundTensorObj K q n (fun j : Fin m ↦ k j.succ)) ≫
      (α_ (fundObj K q n b) (fundObj K q n (k 0))
        (fundTensorObj K q n (fun j : Fin m ↦ k j.succ))).hom := by
  rw [fundTensorBraidRightOf, IteratedTensor.braidRight_cons_hom]
  dsimp only [fundTensorObj, Iso.refl_hom, Iso.refl_inv]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

/-- Moving a single strand past a tensor product by the braiding is the inverse of moving the
tensor product past the strand by the inverse braiding. -/
theorem fundTensorBraidOne_eq_symm (hq : IsGenericQuantumParameter q) (v : Kˣ) (n a : ℕ) {m : ℕ}
    (l : Fin m → ℕ) :
    fundTensorBraidOne hq v n a l =
      (fundTensorBraidRightOf hq (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n) l a).symm :=
  ((fundTensor K q n).braidOne_eq_braidRight_symm (fundBraid hq v n) a l).trans
    (congrArg (fun c ↦ ((fundTensor K q n).braidRight c l a).symm)
      (funext₂ fun i j ↦ (fundBraidOf_jimboRIso_symm hq v n j i).symm))

/-- The braiding of the empty tensor product with a tensor product is the composite of
unitors. -/
theorem fundTensorBraid_zero_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m₂ : ℕ}
    (k : Fin 0 → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorBraid hq v n k l).hom =
      (λ_ (fundTensorObj K q n l)).hom ≫
        (ρ_ (fundTensorObj K q n l)).inv := by
  rw [fundTensorBraid, IteratedTensor.braid_nil_hom]
  dsimp only [fundTensorObj, Iso.refl_hom, Iso.refl_inv]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- The recursive step of `fundTensorBraid` in its first argument: braid the tail past the second
tensor product, then the first factor. -/
theorem fundTensorBraid_succ_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) {n m₁ m₂ : ℕ}
    (k : Fin (m₁ + 1) → ℕ) (l : Fin m₂ → ℕ) :
    (fundTensorBraid hq v n k l).hom =
      (α_ (fundObj K q n (k 0))
        (fundTensorObj K q n (fun j : Fin m₁ ↦ k j.succ))
        (fundTensorObj K q n l)).hom ≫
      (fundObj K q n (k 0) ◁
        (fundTensorBraid hq v n (fun j : Fin m₁ ↦ k j.succ) l).hom) ≫
      (α_ (fundObj K q n (k 0)) (fundTensorObj K q n l)
        (fundTensorObj K q n (fun j : Fin m₁ ↦ k j.succ))).inv ≫
      ((fundTensorBraidOne hq v n (k 0) l).hom ▷
        fundTensorObj K q n (fun j : Fin m₁ ↦ k j.succ)) ≫
      (α_ (fundTensorObj K q n l) (fundObj K q n (k 0))
        (fundTensorObj K q n (fun j : Fin m₁ ↦ k j.succ))).hom := by
  rw [fundTensorBraid, IteratedTensor.braid_cons_hom]
  dsimp only [fundTensorObj, Iso.refl_hom, Iso.refl_inv]
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  rfl

private theorem monoidal_braid_single {C : Type*} [Category* C] [MonoidalCategory C] {A B : C}
    (b : A ⊗ B ⟶ B ⊗ A) :
    ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫
      ((α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
        (A ◁ ((λ_ (B ⊗ 𝟙_ C)).hom ≫ (ρ_ (B ⊗ 𝟙_ C)).inv)) ≫
        (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).inv ≫
        (((α_ A B (𝟙_ C)).inv ≫ (b ▷ 𝟙_ C) ≫ (α_ B A (𝟙_ C)).hom ≫
          (B ◁ ((ρ_ A).hom ≫ (λ_ A).inv)) ≫ (α_ B (𝟙_ C) A).inv) ▷ 𝟙_ C) ≫
        (α_ (B ⊗ 𝟙_ C) A (𝟙_ C)).hom) ≫
      ((ρ_ B).hom ⊗ₘ (ρ_ A).hom) = b := by
  monoidal

/-- The braiding `fundTensorBraid` of two tensor products with one factor each is the braiding
`fundBraid` of these factors, up to unitors. -/
theorem fundTensorBraid_single_hom (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) :
    ((ρ_ (fundObj K q n k)).inv ⊗ₘ (ρ_ (fundObj K q n l)).inv) ≫
        (fundTensorBraid hq v n ![k] ![l]).hom ≫
        ((ρ_ (fundObj K q n l)).hom ⊗ₘ (ρ_ (fundObj K q n k)).hom) =
      (fundBraid hq v n k l).hom := by
  rw [fundTensorBraid_succ_hom, fundTensorBraid_zero_hom, fundTensorBraidOne_succ_hom,
    fundTensorBraidOne_zero_hom]
  exact monoidal_braid_single (fundBraid hq v n k l).hom

end FundTensorBraiding

end Papers.arxiv_1210_6437
