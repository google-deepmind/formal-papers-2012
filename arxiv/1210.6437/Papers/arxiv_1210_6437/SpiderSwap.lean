/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderLemmas

/-!
# Swapping $0$- and $n$-Strands Past Other Strands

In the spider category of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`, §2.1), strands labelled $0$ and $n$ are deleted, so they are isomorphic to
the unit object. This file records the resulting swap isomorphisms and identifies them with
ladder rungs (`arXiv:1210.6437v4`, §5.3): the rungs `Spider.rungF K q n x 0 x x 0`,
`Spider.rungE K q n x x 0 0 x`, `Spider.rungF K q n (n - x) x n n x` and
`Spider.rungE K q n (n - x) n x x n` equal `±` the swap isomorphisms.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-- An object `A` isomorphic to the unit commutes with every object: the composite
`A ⊗ X ≅ 𝟙 ⊗ X ≅ X ≅ X ⊗ 𝟙 ≅ X ⊗ A`. -/
@[expose]
def unitSwapIso {C : Type*} [Category* C] [MonoidalCategory C] {A : C} (e : A ≅ 𝟙_ C) (X : C) :
    A ⊗ X ≅ X ⊗ A :=
  whiskerRightIso e X ≪≫ λ_ X ≪≫ (ρ_ X).symm ≪≫ whiskerLeftIso X e.symm

/-- The swap past an object isomorphic to the unit, as a split of `X` followed by a merge. -/
theorem unitSwapIso_hom_eq {C : Type*} [Category* C] [MonoidalCategory C] {A : C} (e : A ≅ 𝟙_ C)
    (X : C) :
    (unitSwapIso e X).hom =
      A ◁ ((ρ_ X).inv ≫ X ◁ e.inv) ≫ (α_ A X A).inv ≫ (e.hom ▷ X ≫ (λ_ X).hom) ▷ A := by
  simp only [unitSwapIso, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange]
  simp

/-- The inverse swap past an object isomorphic to the unit, as a split of `X` followed by a
merge. -/
theorem unitSwapIso_inv_eq {C : Type*} [Category* C] [MonoidalCategory C] {A : C} (e : A ≅ 𝟙_ C)
    (X : C) :
    (unitSwapIso e X).inv =
      ((λ_ X).inv ≫ e.inv ▷ X) ▷ A ≫ (α_ A X A).hom ≫ A ◁ (X ◁ e.hom ≫ (ρ_ X).hom) := by
  simp only [unitSwapIso, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, whiskerLeftIso_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange]
  monoidal

/-- Swapping an object isomorphic to the unit past itself is the identity. -/
theorem unitSwapIso_self {C : Type*} [Category* C] [MonoidalCategory C] {A : C} (e : A ≅ 𝟙_ C) :
    unitSwapIso e A = Iso.refl (A ⊗ A) := by
  have h : e.hom ▷ A ≫ (λ_ A).hom = A ◁ e.hom ≫ (ρ_ A).hom := by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, ← leftUnitor_naturality,
      ← rightUnitor_naturality, unitors_equal, ← whisker_exchange_assoc]
  ext
  simp only [unitSwapIso, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Iso.refl_hom]
  rw [reassoc_of% h, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id]

/-- The two swaps of a pair of objects isomorphic to the unit past each other are inverse. -/
theorem unitSwapIso_hom_eq_inv {C : Type*} [Category* C] [MonoidalCategory C] {A B : C}
    (e : A ≅ 𝟙_ C) (f : B ≅ 𝟙_ C) : (unitSwapIso e B).hom = (unitSwapIso f A).inv := by
  have hl : (unitSwapIso e B).hom ≫ f.hom ▷ A ≫ (λ_ A).hom ≫ e.hom =
      e.hom ▷ B ≫ (λ_ B).hom ≫ f.hom := by
    simp only [unitSwapIso, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
      whiskerLeftIso_hom, Category.assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id,
      ← rightUnitor_inv_naturality_assoc, unitors_equal, Iso.inv_hom_id, Category.comp_id]
  have hr : (unitSwapIso f A).inv ≫ f.hom ▷ A ≫ (λ_ A).hom ≫ e.hom =
      e.hom ▷ B ≫ (λ_ B).hom ≫ f.hom := by
    simp only [unitSwapIso, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv,
      whiskerLeftIso_inv, Category.assoc]
    rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
      ← unitors_equal, leftUnitor_naturality]
  have hmono : Mono (f.hom ▷ A ≫ (λ_ A).hom ≫ e.hom) := by
    have : IsIso (f.hom ▷ A ≫ (λ_ A).hom ≫ e.hom) := inferInstance
    infer_instance
  exact (cancel_mono (f.hom ▷ A ≫ (λ_ A).hom ≫ e.hom)).mp (hl.trans hr.symm)

private theorem rigid_zigzag_left {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {X Y : C} (f : X ⟶ Yᘁ) (g : Yᘁ ⟶ X) :
    (ρ_ X).inv ≫ (X ◁ (η_ Y Yᘁ ≫ (Y ◁ g))) ≫ (α_ X Y X).inv ≫
      (((f ▷ Y) ≫ ε_ Y Yᘁ) ▷ X) ≫ (λ_ X).hom = f ≫ g := by
  have h1 : (X ◁ (η_ Y Yᘁ ≫ (Y ◁ g))) ≫ (α_ X Y X).inv ≫ (((f ▷ Y) ≫ ε_ Y Yᘁ) ▷ X) ≫
      (λ_ X).hom =
      (f ▷ 𝟙_ C) ≫ (Yᘁ ◁ (η_ Y Yᘁ ≫ (Y ◁ g))) ≫ (α_ Yᘁ Y X).inv ≫ (ε_ Y Yᘁ ▷ X) ≫
      (λ_ X).hom := by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← Category.assoc (α_ X Y X).inv, ← associator_inv_naturality_left, Category.assoc,
      ← Category.assoc (X ◁ _), MonoidalCategory.whisker_exchange, Category.assoc]
  rw [h1, ← Category.assoc (ρ_ X).inv, ← rightUnitor_inv_naturality, Category.assoc]
  have h2 : (ρ_ Yᘁ).inv ≫ (Yᘁ ◁ (η_ Y Yᘁ ≫ (Y ◁ g))) ≫ (α_ Yᘁ Y X).inv ≫
      (ε_ Y Yᘁ ▷ X) ≫ (λ_ X).hom = g := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      MonoidalCategory.whisker_exchange_assoc, leftUnitor_naturality]
    have h3 : (ρ_ Yᘁ).inv ≫ (Yᘁ ◁ η_ Y Yᘁ) ≫ (α_ Yᘁ Y Yᘁ).inv ≫ (ε_ Y Yᘁ ▷ Yᘁ) ≫
        (λ_ Yᘁ).hom = 𝟙 Yᘁ := by
      have hev := congrArg (fun m ↦ (ρ_ Yᘁ).inv ≫ m ≫ (λ_ Yᘁ).hom)
        (ExactPairing.coevaluation_evaluation Y Yᘁ)
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hev
    simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ g) h3
  rw [h2]

/-- A cup on `Y` with a tag `g`, followed by a tag `f` and a cap, where the closed-off object
`N` is isomorphic to the unit: if `f ≫ g` is a scalar, the composite is that scalar times the
swap of `N` past `X`. -/
theorem whiskerLeft_cup_comp_cap_whiskerRight {K : Type*} [Semiring K] {C : Type*} [Category* C]
    [Preadditive C] [Linear K C] [MonoidalCategory C] [RigidCategory C] {N X Y : C}
    (t : N ≅ 𝟙_ C) (f : X ⟶ Yᘁ) (g : Yᘁ ⟶ X) (s : K) (hfg : f ≫ g = s • 𝟙 X) :
    X ◁ (t.hom ≫ η_ Y Yᘁ ≫ Y ◁ g) ≫ (α_ X Y X).inv ≫ (f ▷ Y ≫ ε_ Y Yᘁ ≫ t.inv) ▷ X =
      s • (unitSwapIso t X).inv := by
  have z : X ◁ (η_ Y Yᘁ ≫ Y ◁ g) ≫ (α_ X Y X).inv ≫ ((f ▷ Y) ≫ ε_ Y Yᘁ) ▷ X =
      (ρ_ X).hom ≫ (f ≫ g) ≫ (λ_ X).inv := by
    rw [← rigid_zigzag_left f g]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have z' := congrArg (fun m ↦ X ◁ t.hom ≫ m ≫ t.inv ▷ X) z
  simp only [unitSwapIso, Iso.trans_inv, whiskerRightIso_inv, Iso.symm_inv, whiskerLeftIso_inv,
    Category.assoc]
  rw [hfg] at z'
  simpa only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp] using z'

/-- A cup on `Y` with a tag `f`, followed by a tag `g` and a cap, where the closed-off object
`N` is isomorphic to the unit: if `f ≫ g` is a scalar, the composite is that scalar times the
swap of `N` past `Y`. -/
theorem cup_whiskerRight_comp_whiskerLeft_cap {K : Type*} [Semiring K] {C : Type*} [Category* C]
    [Preadditive C] [Linear K C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear K C] [RigidCategory C] {N X Y : C}
    (t : N ≅ 𝟙_ C) (f : Yᘁ ⟶ X) (g : X ⟶ Yᘁ) (s : K) (hfg : f ≫ g = s • 𝟙 Yᘁ) :
    (t.hom ≫ η_ Y Yᘁ ≫ Y ◁ f) ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ (g ▷ Y ≫ ε_ Y Yᘁ ≫ t.inv) =
      s • (unitSwapIso t Y).hom := by
  have z : (η_ Y Yᘁ ≫ Y ◁ f) ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ (g ▷ Y ≫ ε_ Y Yᘁ) =
      s • ((λ_ Y).hom ≫ (ρ_ Y).inv) := by
    rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, hfg, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      MonoidalCategory.whiskerLeft_id, Category.comp_id,
      ExactPairing.evaluation_coevaluation]
  have z' := congrArg (fun m ↦ t.hom ▷ Y ≫ m ≫ Y ◁ t.inv) z
  simp only [unitSwapIso, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
  simpa only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Linear.smul_comp, Linear.comp_smul] using z'

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-- The swap isomorphism $0^+ \otimes x^+ \cong x^+ \otimes 0^+$ in `Spider K q n`
(`arXiv:1210.6437v4`, §2.1: strands labelled $0$ are deleted). -/
@[expose]
def swapZeroRightIso (x : ℕ) :
    Spider.strandObj K q n 0 ⊗ Spider.strandObj K q n x ≅
      Spider.strandObj K q n x ⊗ Spider.strandObj K q n 0 :=
  unitSwapIso (Spider.strandZeroIso K q n) (Spider.strandObj K q n x)

/-- The swap isomorphism $x^+ \otimes n^+ \cong n^+ \otimes x^+$ in `Spider K q n`
(`arXiv:1210.6437v4`, §2.1: strands labelled $n$ are deleted). -/
@[expose]
def swapTopLeftIso (x : ℕ) :
    Spider.strandObj K q n x ⊗ Spider.strandObj K q n n ≅
      Spider.strandObj K q n n ⊗ Spider.strandObj K q n x :=
  (unitSwapIso (Spider.strandTopIso K q n) (Spider.strandObj K q n x)).symm

/-- The rung $F^{(x)} : 0^+ \otimes x^+ \to x^+ \otimes 0^+$ is the swap isomorphism
(`arXiv:1210.6437v4`, §5.3). -/
theorem Spider.rungF_zero_left (x : ℕ) (hx : x ≤ n) :
    Spider.rungF K q n x 0 x x 0 = (swapZeroRightIso (K := K) (q := q) (n := n) x).hom := by
  rw [Spider.rungF_eq, Spider.split_zero_right hx, Spider.merge_zero_left hx]
  exact (unitSwapIso_hom_eq _ _).symm

/-- The rung $E^{(x)} : x^+ \otimes 0^+ \to 0^+ \otimes x^+$ is the inverse of the swap
isomorphism (`arXiv:1210.6437v4`, §5.3). -/
theorem Spider.rungE_zero_right (x : ℕ) (hx : x ≤ n) :
    Spider.rungE K q n x x 0 0 x = (swapZeroRightIso (K := K) (q := q) (n := n) x).inv := by
  rw [Spider.rungE_eq, Spider.split_zero_left hx, Spider.merge_zero_right hx]
  exact (unitSwapIso_inv_eq _ _).symm

/-- The rung $F^{(n-x)} : x^+ \otimes n^+ \to n^+ \otimes x^+$ is $(-1)^{x(n-x)}$ times the
swap isomorphism (`arXiv:1210.6437v4`, §5.3). -/
theorem Spider.rungF_top_right (x : ℕ) (hx : x ≤ n) :
    Spider.rungF K q n (n - x) x n n x =
      ((-1 : K) ^ (x * (n - x))) • (swapTopLeftIso (K := K) (q := q) (n := n) x).hom := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · rw [Nat.sub_zero, Nat.zero_mul, pow_zero, one_smul, Spider.rungF_eq,
      Spider.split_zero_right le_rfl, Spider.merge_zero_left le_rfl]
    exact (unitSwapIso_hom_eq _ _).symm.trans (unitSwapIso_hom_eq_inv _ _)
  rcases hx.eq_or_lt with rfl | hxn
  · rw [Nat.sub_self, Nat.mul_zero, pow_zero, one_smul, Spider.rungF_zero le_rfl le_rfl]
    exact (congrArg Iso.inv (unitSwapIso_self (Spider.strandTopIso K q _))).symm
  · have hfg : Spider.tagUpL K q n x (n - x) ≫ Spider.tagDownL K q n (n - x) x =
        ((-1 : K) ^ (x * (n - x))) • 𝟙 _ := by
      rw [Spider.tagDownL_eq_smul_tagDownR (n - x) x, Linear.comp_smul,
        Spider.tagUpL_comp_tagDownR (by omega), Nat.mul_comm]
    rw [Spider.rungF_eq, Spider.split_top (by omega), Spider.merge_top (by omega)]
    exact whiskerLeft_cup_comp_cap_whiskerRight _ _ _ _ hfg

/-- The rung $E^{(n-x)} : n^+ \otimes x^+ \to x^+ \otimes n^+$ is $(-1)^{x(n-x)}$ times the
inverse of the swap isomorphism (`arXiv:1210.6437v4`, §5.3). -/
theorem Spider.rungE_top_left (x : ℕ) (hx : x ≤ n) :
    Spider.rungE K q n (n - x) n x x n =
      ((-1 : K) ^ (x * (n - x))) • (swapTopLeftIso (K := K) (q := q) (n := n) x).inv := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · rw [Nat.sub_zero, Nat.zero_mul, pow_zero, one_smul, Spider.rungE_eq,
      Spider.split_zero_left le_rfl, Spider.merge_zero_right le_rfl]
    exact (unitSwapIso_inv_eq _ _).symm.trans (unitSwapIso_hom_eq_inv _ _).symm
  rcases hx.eq_or_lt with rfl | hxn
  · rw [Nat.sub_self, Nat.mul_zero, pow_zero, one_smul, Spider.rungE_zero le_rfl le_rfl]
    exact (congrArg Iso.hom (unitSwapIso_self (Spider.strandTopIso K q _))).symm
  · have hfg : Spider.tagDownL K q n x (n - x) ≫ Spider.tagUpL K q n (n - x) x =
        ((-1 : K) ^ (x * (n - x))) • 𝟙 _ := by
      rw [Spider.tagDownL_eq_smul_tagDownR x (n - x), Linear.smul_comp,
        Spider.tagDownR_comp_tagUpL (by omega)]
    rw [Spider.rungE_eq, Spider.split_top (by omega), Spider.merge_top (by omega)]
    exact cup_whiskerRight_comp_whiskerLeft_cap _ _ _ _ hfg

end Papers.arxiv_1210_6437
