/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaTags
public import Papers.arxiv_1210_6437.SpiderLemmas

/-!
# The functor $\Gamma_n$ on the generating webs

For labels $k \le n$ the functor $\Gamma_n^{\mathrm{free}} : \mathcal{FS}p(\mathrm{SL}_n) \to
\mathcal{R}ep(\mathrm{SL}_n)$ sends the strand $k^+$ to an object identified with
$\bigwedge_q^k \mathbb{C}_q^n$ by `strandIso`. Under these identifications
(`arXiv:1210.6437v4`, §3.2):
- `gammaFree_map_merge`: the merge $k^+ \otimes l^+ \to m^+$ goes to the multiplication
  `qExtMerge`;
- `gammaFree_map_split`: the split $m^+ \to k^+ \otimes l^+$ goes to the comultiplication
  `qExtSplit`;
- `gammaFree_map_rungE`, `gammaFree_map_rungF`: the ladder rungs go to `qExtRungE` and
  `qExtRungF`.

All labels are free: both sides vanish off the support of the web. The file also checks
Relation (2.6) in this form (`gammaFree_map_merge_assoc`, `gammaFree_map_split_coassoc`).
-/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### Rungs and monoidal functors -/

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Conjugating the two vertices of a rung $E$ by isomorphisms of its five strands conjugates
the rung by the isomorphisms of its four outer strands. -/
theorem rungE_conj {A A' B B' X X' Y Y' S S' : C}
    (a : A ≅ A') (b : B ≅ B') (x : X ≅ X') (y : Y ≅ Y') (s : S ≅ S')
    (f : A' ⟶ X' ⊗ S') (g : S' ⊗ B' ⟶ Y') :
    (a.hom ≫ f ≫ (x.inv ⊗ₘ s.inv)) ▷ B ≫ (α_ X S B).hom ≫
        X ◁ ((s.hom ⊗ₘ b.hom) ≫ g ≫ y.inv) =
      (a.hom ⊗ₘ b.hom) ≫ (f ▷ B' ≫ (α_ X' S' B').hom ≫ X' ◁ g) ≫ (x.inv ⊗ₘ y.inv) := by
  have h : ((x.inv ⊗ₘ s.inv) ⊗ₘ 𝟙 B) ≫ (α_ X S B).hom ≫ (𝟙 X ⊗ₘ (s.hom ⊗ₘ b.hom)) =
      (𝟙 (X' ⊗ S') ⊗ₘ b.hom) ≫ (α_ X' S' B').hom ≫ (x.inv ⊗ₘ 𝟙 (S' ⊗ B')) := by
    rw [associator_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← id_tensorHom_id X' S', associator_naturality_assoc, tensorHom_comp_tensorHom]
    simp only [Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  simp only [← tensorHom_id, ← id_tensorHom] at h ⊢
  calc _ = (a.hom ⊗ₘ 𝟙 B) ≫ (f ⊗ₘ 𝟙 B) ≫ (((x.inv ⊗ₘ s.inv) ⊗ₘ 𝟙 B) ≫ (α_ X S B).hom ≫
        (𝟙 X ⊗ₘ (s.hom ⊗ₘ b.hom))) ≫ (𝟙 X ⊗ₘ g) ≫ (𝟙 X ⊗ₘ y.inv) := by
        simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
          tensorHom_comp_tensorHom_assoc]
    _ = _ := by
        rw [h]
        simp only [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.assoc, Category.id_comp]

/-- Conjugating the two vertices of a rung $F$ by isomorphisms of its five strands conjugates
the rung by the isomorphisms of its four outer strands. -/
theorem rungF_conj {A A' B B' X X' Y Y' S S' : C}
    (a : A ≅ A') (b : B ≅ B') (x : X ≅ X') (y : Y ≅ Y') (s : S ≅ S')
    (f : B' ⟶ S' ⊗ Y') (g : A' ⊗ S' ⟶ X') :
    A ◁ (b.hom ≫ f ≫ (s.inv ⊗ₘ y.inv)) ≫ (α_ A S Y).inv ≫
        ((a.hom ⊗ₘ s.hom) ≫ g ≫ x.inv) ▷ Y =
      (a.hom ⊗ₘ b.hom) ≫ (A' ◁ f ≫ (α_ A' S' Y').inv ≫ g ▷ Y') ≫ (x.inv ⊗ₘ y.inv) := by
  have h : (𝟙 A ⊗ₘ (s.inv ⊗ₘ y.inv)) ≫ (α_ A S Y).inv ≫ ((a.hom ⊗ₘ s.hom) ⊗ₘ 𝟙 Y) =
      (a.hom ⊗ₘ 𝟙 (S' ⊗ Y')) ≫ (α_ A' S' Y').inv ≫ (𝟙 (A' ⊗ S') ⊗ₘ y.inv) := by
    rw [associator_inv_naturality_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ← id_tensorHom_id S' Y', associator_inv_naturality_assoc, tensorHom_comp_tensorHom]
    simp only [Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  simp only [← tensorHom_id, ← id_tensorHom] at h ⊢
  calc _ = (𝟙 A ⊗ₘ b.hom) ≫ (𝟙 A ⊗ₘ f) ≫ ((𝟙 A ⊗ₘ (s.inv ⊗ₘ y.inv)) ≫ (α_ A S Y).inv ≫
        ((a.hom ⊗ₘ s.hom) ⊗ₘ 𝟙 Y)) ≫ (g ⊗ₘ 𝟙 Y) ≫ (x.inv ⊗ₘ 𝟙 Y) := by
        simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
          tensorHom_comp_tensorHom_assoc]
    _ = _ := by
        rw [h]
        simp only [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.assoc, Category.id_comp]

/-- An associativity identity `f ▷ Z' ≫ g = α ≫ X' ◁ f₂ ≫ g₂` between vertices conjugated by
isomorphisms of the inner strands. -/
theorem assoc_conj {X Y Z A B X' Y' Z' A' B' P W : C} (x : X ⟶ X') (y : Y ⟶ Y') (z : Z ⟶ Z')
    (a : A ≅ A') (b : B ≅ B') (d : P ⟶ X ⊗ Y) (f : X' ⊗ Y' ⟶ A') (g : A' ⊗ Z' ⟶ W)
    (f₂ : Y' ⊗ Z' ⟶ B') (g₂ : X' ⊗ B' ⟶ W)
    (h : f ▷ Z' ≫ g = (α_ X' Y' Z').hom ≫ X' ◁ f₂ ≫ g₂) :
    (d ≫ (x ⊗ₘ y) ≫ f ≫ a.inv) ▷ Z ≫ (a.hom ⊗ₘ z) ≫ g =
      d ▷ Z ≫ (α_ X Y Z).hom ≫ X ◁ ((y ⊗ₘ z) ≫ f₂ ≫ b.inv) ≫ (x ⊗ₘ b.hom) ≫ g₂ := by
  simp only [← tensorHom_id, ← id_tensorHom] at h ⊢
  calc _ = (d ⊗ₘ 𝟙 Z) ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ (f ⊗ₘ 𝟙 Z') ≫ g := by
        simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp]
    _ = _ := by
        rw [h, associator_naturality_assoc]
        simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp]

/-- A coassociativity identity `g ≫ f ▷ Z' = g₂ ≫ X' ◁ f₂ ≫ α⁻¹` between vertices conjugated by
isomorphisms of the inner strands. -/
theorem coassoc_conj {X Y Z A B X' Y' Z' A' B' P W : C} (x : X' ⟶ X) (y : Y' ⟶ Y)
    (z : Z' ⟶ Z) (a : A ≅ A') (b : B ≅ B') (d : X ⊗ Y ⟶ P) (f : A' ⟶ X' ⊗ Y')
    (g : W ⟶ A' ⊗ Z') (f₂ : B' ⟶ Y' ⊗ Z') (g₂ : W ⟶ X' ⊗ B')
    (h : g ≫ f ▷ Z' = g₂ ≫ X' ◁ f₂ ≫ (α_ X' Y' Z').inv) :
    g ≫ (a.inv ⊗ₘ z) ≫ (a.hom ≫ f ≫ (x ⊗ₘ y) ≫ d) ▷ Z =
      g₂ ≫ (x ⊗ₘ b.inv) ≫ X ◁ (b.hom ≫ f₂ ≫ (y ⊗ₘ z)) ≫ (α_ X Y Z).inv ≫ d ▷ Z := by
  simp only [← tensorHom_id, ← id_tensorHom] at h ⊢
  calc _ = (g ≫ (f ⊗ₘ 𝟙 Z')) ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ (d ⊗ₘ 𝟙 Z) := by
        simp only [tensorHom_comp_tensorHom, Category.assoc, Iso.inv_hom_id_assoc,
          Category.comp_id, Category.id_comp]
    _ = _ := by
        rw [h, Category.assoc, Category.assoc, ← associator_inv_naturality_assoc]
        simp only [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc, Category.id_comp,
          Category.comp_id]

variable {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- A monoidal functor applied to a rung $E$ built from `f` and `g`. -/
theorem map_rungE {A B X Y S : C} (f : A ⟶ X ⊗ S) (g : S ⊗ B ⟶ Y) :
    F.map (f ▷ B ≫ (α_ X S B).hom ≫ X ◁ g) =
      δ F A B ≫ (F.map f ≫ δ F X S) ▷ F.obj B ≫ (α_ _ _ _).hom ≫
        F.obj X ◁ (μ F S B ≫ F.map g) ≫ μ F X Y := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator, Category.assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ_assoc]

/-- A monoidal functor applied to a rung $F$ built from `f` and `g`. -/
theorem map_rungF {A B X Y S : C} (f : B ⟶ S ⊗ Y) (g : A ⊗ S ⟶ X) :
    F.map (A ◁ f ≫ (α_ A S Y).inv ≫ g ▷ Y) =
      δ F A B ≫ F.obj A ◁ (F.map f ≫ δ F S Y) ≫ (α_ _ _ _).inv ≫
        (μ F A S ≫ F.map g) ▷ F.obj Y ≫ μ F X Y := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv, Category.assoc,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ_assoc]

/-- A monoidal functor applied to the left side `f ▷ Z ≫ g` of an associativity identity. -/
theorem map_whiskerRight_comp {X Y Z A W : C} (f : X ⊗ Y ⟶ A) (g : A ⊗ Z ⟶ W) :
    F.map (f ▷ Z ≫ g) = δ F (X ⊗ Y) Z ≫ F.map f ▷ F.obj Z ≫ μ F A Z ≫ F.map g := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Category.assoc]

/-- A monoidal functor applied to the right side `α ≫ X ◁ f ≫ g` of an associativity
identity. -/
theorem map_associator_comp_whiskerLeft_comp {X Y Z B W : C} (f : Y ⊗ Z ⟶ B) (g : X ⊗ B ⟶ W) :
    F.map ((α_ X Y Z).hom ≫ X ◁ f ≫ g) =
      δ F (X ⊗ Y) Z ≫ δ F X Y ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj X ◁ (μ F Y Z ≫ F.map f) ≫ μ F X B ≫ F.map g := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.μ_δ_assoc]

/-- A monoidal functor applied to the left side `g ≫ f ▷ Z` of a coassociativity identity. -/
theorem map_comp_whiskerRight {X Y Z A W : C} (g : W ⟶ A ⊗ Z) (f : A ⟶ X ⊗ Y) :
    F.map (g ≫ f ▷ Z) = F.map g ≫ δ F A Z ≫ F.map f ▷ F.obj Z ≫ μ F (X ⊗ Y) Z := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight]

/-- A monoidal functor applied to the right side `g ≫ X ◁ f ≫ α⁻¹` of a coassociativity
identity. -/
theorem map_comp_whiskerLeft_comp_associator_inv {X Y Z B W : C} (g : W ⟶ X ⊗ B)
    (f : B ⟶ Y ⊗ Z) :
    F.map (g ≫ X ◁ f ≫ (α_ X Y Z).inv) =
      F.map g ≫ δ F X B ≫ F.obj X ◁ (F.map f ≫ δ F Y Z) ≫ (α_ _ _ _).inv ≫
        μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z := by
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_associator_inv, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    Functor.Monoidal.μ_δ_assoc]

end Monoidal

section Generators

variable {K : Type u} [Field K] {q : K}

/-- The underlying morphism of a finite sum of morphisms of `RepSLn`. -/
theorem repSLn_sum_hom {n : ℕ} {ι : Type*} {X Y : RepSLn K q n}
    (S : Finset ι) (f : ι → (X ⟶ Y)) : (∑ i ∈ S, f i).hom = ∑ i ∈ S, (f i).hom :=
  map_sum (N := X.obj ⟶ Y.obj)
    ({ toFun := fun g ↦ g.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      (X ⟶ Y) →+ (X.obj ⟶ Y.obj)) f S

/-- The underlying morphism of a scalar multiple of a morphism of `RepSLn`. -/
theorem repSLn_smul_hom {n : ℕ} {X Y : RepSLn K q n} (c : K) (f : X ⟶ Y) :
    (c • f).hom = c • f.hom := rfl

/-- The identification of $\Gamma_n(k^+ \otimes l^+)$ with
$\bigwedge_q^k \mathbb{C}_q^n \otimes \bigwedge_q^l \mathbb{C}_q^n$ for $k, l \le n$. -/
@[expose]
def strandTensorIso (q : K) (n k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) :
    ((gammaFree K q n).obj (FreeSpider.strandObj K n k ⊗ FreeSpider.strandObj K n l)).obj ≅
      fundObj K q n k ⊗ fundObj K q n l where
  hom := (δ (gammaFree K q n) _ _).hom ≫
    ((strandIso q n k hk).hom ⊗ₘ (strandIso q n l hl).hom)
  inv := ((strandIso q n k hk).inv ⊗ₘ (strandIso q n l hl).inv) ≫
    (μ (gammaFree K q n) _ _).hom
  hom_inv_id := (gammaTensorIso q (strandIso q n k hk) (strandIso q n l hl)).hom_inv_id
  inv_hom_id := (gammaTensorIso q (strandIso q n k hk) (strandIso q n l hl)).inv_hom_id

/-- `strandTensorIso` is the identification `gammaTensorIso` induced by `strandIso`. -/
theorem gammaTensorIso_strandIso (n k l : ℕ) (hk : k ≤ n) (hl : l ≤ n) :
    gammaTensorIso q (strandIso q n k hk) (strandIso q n l hl) =
      strandTensorIso q n k l hk hl :=
  rfl

/-- $\Gamma_n$ sends the merge vertex $k^+ \otimes l^+ \to m^+$ to the multiplication of the
quantum exterior algebra (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_merge (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hm : m ≤ n) :
    ((gammaFree K q n).map (FreeSpider.merge K n k l m)).hom =
      (strandTensorIso q n k l hk hl).hom ≫ qExtMerge q n k l m ≫
        (strandIso q n m hm).inv := by
  rw [← gammaTensorIso_strandIso]
  by_cases h : k + l = m
  swap
  · rw [FreeSpider.merge_eq_zero (by omega), qExtMerge_eq_zero h]
    simp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- An edge labelled `0` on the left: the vertex is a left unitor.
    obtain rfl : l = m := by omega
    rw [FreeSpider.merge_zero_left hl, Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_whiskerRight_hom (strandIso q n 0 hk) (gammaUnitIso q n)
        (strandIso q n l hl) (gammaFree_map_strandObjIsoUnit_zero_hom n),
      gammaFree_map_leftUnitor_hom (strandIso q n l hl), qExtMerge_zero_left]
    simp
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · -- An edge labelled `0` on the right: the vertex is a right unitor.
    obtain rfl : k = m := by omega
    rw [FreeSpider.merge_zero_right hk, Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_whiskerLeft_hom (strandIso q n k hk) (strandIso q n 0 hl)
        (gammaUnitIso q n) (gammaFree_map_strandObjIsoUnit_zero_hom n),
      gammaFree_map_rightUnitor_hom (strandIso q n k hk), qExtMerge_zero_right]
    simp
  by_cases hmn : m < n
  · -- All labels strictly between `0` and `n`: the vertex is a generator.
    rw [FreeSpider.merge_eq_gen hk0 hl0 hmn h]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
    rw [gammaFree_map_tensorHom_hom (strandIso q n k hk) (gammaUpIso q n k hk0 (by omega))
        (strandIso q n l hl) (gammaUpIso q n l hl0 (by omega)) (f' := 𝟙 _) (g' := 𝟙 _)
        (by rw [gammaFree_map_strandObjIsoUp_hom, Category.id_comp])
        (by rw [gammaFree_map_strandObjIsoUp_hom, Category.id_comp]),
      gammaFree_map_mergeGen hk0 hl0 hmn h, gammaFree_map_strandObjIsoUp_inv (by omega) hmn]
    simp
  · -- Output labelled `n`: the vertex is a tag followed by a cap.
    obtain rfl : m = n := by omega
    rw [FreeSpider.merge_top h]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
    rw [gammaFree_map_whiskerRight_hom (strandIso q m k hk)
        (gammaDualIso q (strandIso q m l hl)) (strandIso q m l hl)
        (gammaFree_map_tagUpL hk0 hl0 hk hl),
      gammaFree_map_evaluation_hom (strandIso q m l hl),
      gammaFree_map_strandObjIsoUnit_top_inv _, ← gammaUnitIso_inv,
      ← qExtTagUp_whiskerRight_comp_evaluation hq h]
    simp

/-- $\Gamma_n$ sends the split vertex $m^+ \to k^+ \otimes l^+$ to the comultiplication of the
quantum exterior algebra (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_split (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hm : m ≤ n) :
    ((gammaFree K q n).map (FreeSpider.split K n m k l)).hom =
      (strandIso q n m hm).hom ≫ qExtSplit q n m k l ≫
        (strandTensorIso q n k l hk hl).inv := by
  rw [← gammaTensorIso_strandIso]
  by_cases h : k + l = m
  swap
  · rw [FreeSpider.split_eq_zero (by omega), qExtSplit_eq_zero h]
    simp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- An edge labelled `0` on the left: the vertex is an inverse left unitor.
    obtain rfl : l = m := by omega
    rw [FreeSpider.split_zero_left hl, Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_whiskerRight_hom (gammaUnitIso q n) (strandIso q n 0 hk)
        (strandIso q n l hl) (gammaFree_map_strandObjIsoUnit_zero_inv n),
      gammaFree_map_leftUnitor_inv (strandIso q n l hl), qExtSplit_zero_left]
    simp
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · -- An edge labelled `0` on the right: the vertex is an inverse right unitor.
    obtain rfl : k = m := by omega
    rw [FreeSpider.split_zero_right hk, Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom,
      gammaFree_map_whiskerLeft_hom (strandIso q n k hk) (gammaUnitIso q n)
        (strandIso q n 0 hl) (gammaFree_map_strandObjIsoUnit_zero_inv n),
      gammaFree_map_rightUnitor_inv (strandIso q n k hk), qExtSplit_zero_right]
    simp
  by_cases hmn : m < n
  · -- All labels strictly between `0` and `n`: the vertex is a generator.
    rw [FreeSpider.split_eq_gen hk0 hl0 hmn h]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
    rw [gammaFree_map_tensorHom_hom (gammaUpIso q n k hk0 (by omega)) (strandIso q n k hk)
        (gammaUpIso q n l hl0 (by omega)) (strandIso q n l hl) (f' := 𝟙 _) (g' := 𝟙 _)
        (by rw [gammaFree_map_strandObjIsoUp_inv, Category.id_comp])
        (by rw [gammaFree_map_strandObjIsoUp_inv, Category.id_comp]),
      gammaFree_map_splitGen hk0 hl0 hmn h, gammaFree_map_strandObjIsoUp_hom (by omega) hmn]
    simp
  · -- Input labelled `n`: the vertex is a cup followed by a tag.
    obtain rfl : m = n := by omega
    rw [FreeSpider.split_top h]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
    rw [gammaFree_map_coevaluation_hom (strandIso q m k hk),
      gammaFree_map_whiskerLeft_hom (strandIso q m k hk)
        (gammaDualIso q (strandIso q m k hk)) (strandIso q m l hl)
        (gammaFree_map_tagDownL hk0 hl0 hk hl),
      gammaFree_map_strandObjIsoUnit_top_hom _, ← gammaUnitIso_hom,
      ← coevaluation_comp_whiskerLeft_qExtTagDown hq h]
    simp

/-- $\Gamma_n$ sends the ladder rung $E^{(s)}$ to the rung `qExtRungE` of the quantum exterior
algebra. -/
theorem gammaFree_map_rungE (hq : q - q⁻¹ ≠ 0) {n s k l k' l' : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hk' : k' ≤ n) (hl' : l' ≤ n) :
    ((gammaFree K q n).map (FreeSpider.rungE K n s k l k' l')).hom =
      (strandTensorIso q n k l hk hl).hom ≫ qExtRungE q n s k l k' l' ≫
        (strandTensorIso q n k' l' hk' hl').inv := by
  by_cases h : k' + s = k ∧ l + s = l'
  · have hs : s ≤ n := by omega
    refine (congrArg (·.hom) (map_rungE (gammaFree K q n) (FreeSpider.split K n k k' s)
      (FreeSpider.merge K n s l l'))).trans ?_
    -- The underlying morphism of a composite of whiskerings in `RepSLn`.
    change (δ (gammaFree K q n) _ _).hom ≫
      (((gammaFree K q n).map (FreeSpider.split K n k k' s)).hom ≫
        (δ (gammaFree K q n) _ _).hom) ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ ((μ (gammaFree K q n) _ _).hom ≫
        ((gammaFree K q n).map (FreeSpider.merge K n s l l')).hom) ≫
      (μ (gammaFree K q n) _ _).hom = _
    rw [gammaFree_map_split hq hk' hs hk, gammaFree_map_merge hq hs hl hl']
    have key := rungE_conj (strandIso q n k hk) (strandIso q n l hl) (strandIso q n k' hk')
      (strandIso q n l' hl') (strandIso q n s hs) (qExtSplit q n k k' s)
      (qExtMerge q n s l l')
    simp only [strandTensorIso, qExtRungE, Category.assoc, gammaFree_μ_hom_comp_δ_hom,
      gammaFree_μ_hom_comp_δ_hom_assoc, Category.comp_id] at key ⊢
    congr 1
    exact (reassoc_of% key) _
  · rw [FreeSpider.rungE_eq_zero (by omega), qExtRungE_eq_zero h]
    simp

/-- $\Gamma_n$ sends the ladder rung $F^{(r)}$ to the rung `qExtRungF` of the quantum exterior
algebra. -/
theorem gammaFree_map_rungF (hq : q - q⁻¹ ≠ 0) {n r k l k' l' : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hk' : k' ≤ n) (hl' : l' ≤ n) :
    ((gammaFree K q n).map (FreeSpider.rungF K n r k l k' l')).hom =
      (strandTensorIso q n k l hk hl).hom ≫ qExtRungF q n r k l k' l' ≫
        (strandTensorIso q n k' l' hk' hl').inv := by
  by_cases h : k + r = k' ∧ l' + r = l
  · have hr : r ≤ n := by omega
    refine (congrArg (·.hom) (map_rungF (gammaFree K q n) (FreeSpider.split K n l r l')
      (FreeSpider.merge K n k r k'))).trans ?_
    -- The underlying morphism of a composite of whiskerings in `RepSLn`.
    change (δ (gammaFree K q n) _ _).hom ≫
      _ ◁ (((gammaFree K q n).map (FreeSpider.split K n l r l')).hom ≫
        (δ (gammaFree K q n) _ _).hom) ≫ (α_ _ _ _).inv ≫
      ((μ (gammaFree K q n) _ _).hom ≫
        ((gammaFree K q n).map (FreeSpider.merge K n k r k')).hom) ▷ _ ≫
      (μ (gammaFree K q n) _ _).hom = _
    rw [gammaFree_map_split hq hr hl' hl, gammaFree_map_merge hq hk hr hk']
    have key := rungF_conj (strandIso q n k hk) (strandIso q n l hl) (strandIso q n k' hk')
      (strandIso q n l' hl') (strandIso q n r hr) (qExtSplit q n l r l')
      (qExtMerge q n k r k')
    simp only [strandTensorIso, qExtRungF, Category.assoc, gammaFree_μ_hom_comp_δ_hom,
      gammaFree_μ_hom_comp_δ_hom_assoc, Category.comp_id] at key ⊢
    congr 1
    exact (reassoc_of% key) _
  · rw [FreeSpider.rungF_eq_zero (by omega), qExtRungF_eq_zero h]
    simp

/-! ### Relation (2.6): associativity and coassociativity -/

/-- $\Gamma_n$ respects **Relation (2.6) (`eq:IH`)**: merging is associative. -/
theorem gammaFree_map_merge_assoc (hq : q - q⁻¹ ≠ 0) {n k l m a b c : ℕ} (ha : k + l = a)
    (hb : l + m = b) (hc : a + m = c) :
    (gammaFree K q n).map
        (FreeSpider.merge K n k l a ▷ FreeSpider.strandObj K n m ≫
          FreeSpider.merge K n a m c) =
      (gammaFree K q n).map
        ((α_ _ _ _).hom ≫ FreeSpider.strandObj K n k ◁ FreeSpider.merge K n l m b ≫
          FreeSpider.merge K n k b c) := by
  by_cases hcn : c ≤ n
  swap
  · rw [FreeSpider.merge_eq_zero (k := a) (m := c) (by omega),
      FreeSpider.merge_eq_zero (k := k) (l := b) (by omega)]
    simp only [Limits.comp_zero]
  have hk : k ≤ n := by omega
  have hl : l ≤ n := by omega
  have hm : m ≤ n := by omega
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  apply ObjectProperty.hom_ext
  have hL := congrArg (fun t ↦ t.hom) (map_whiskerRight_comp (gammaFree K q n)
    (Z := FreeSpider.strandObj K n m) (FreeSpider.merge K n k l a) (FreeSpider.merge K n a m c))
  have hR := congrArg (fun t ↦ t.hom) (map_associator_comp_whiskerLeft_comp (gammaFree K q n)
    (X := FreeSpider.strandObj K n k) (FreeSpider.merge K n l m b) (FreeSpider.merge K n k b c))
  refine hL.trans (Eq.trans ?_ hR.symm)
  -- The underlying morphisms of composites of whiskerings in `RepSLn`.
  change (δ (gammaFree K q n) _ _).hom ≫
      ((gammaFree K q n).map (FreeSpider.merge K n k l a)).hom ▷ _ ≫
      (μ (gammaFree K q n) _ _).hom ≫ ((gammaFree K q n).map (FreeSpider.merge K n a m c)).hom =
    (δ (gammaFree K q n) _ _).hom ≫ (δ (gammaFree K q n) _ _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ ((μ (gammaFree K q n) _ _).hom ≫
        ((gammaFree K q n).map (FreeSpider.merge K n l m b)).hom) ≫
      (μ (gammaFree K q n) _ _).hom ≫ ((gammaFree K q n).map (FreeSpider.merge K n k b c)).hom
  rw [gammaFree_map_merge hq hk hl han, gammaFree_map_merge hq han hm hcn,
    gammaFree_map_merge hq hl hm hbn, gammaFree_map_merge hq hk hbn hcn]
  simp only [strandTensorIso, Category.assoc, gammaFree_μ_hom_comp_δ_hom_assoc]
  congr 1
  exact assoc_conj (strandIso q n k hk).hom (strandIso q n l hl).hom (strandIso q n m hm).hom
    (strandIso q n a han) (strandIso q n b hbn)
    (δ (gammaFree K q n) (FreeSpider.strandObj K n k) (FreeSpider.strandObj K n l)).hom
    (qExtMerge q n k l a) (qExtMerge q n a m c ≫ (strandIso q n c hcn).inv)
    (qExtMerge q n l m b) (qExtMerge q n k b c ≫ (strandIso q n c hcn).inv)
    (by rw [reassoc_of% qExtMerge_assoc ha hb])

/-- $\Gamma_n$ respects the arrow reversal of **Relation (2.6) (`eq:IH`)**: splitting is
coassociative. -/
theorem gammaFree_map_split_coassoc (hq : q - q⁻¹ ≠ 0) {n k l m a b c : ℕ} (ha : k + l = a)
    (hb : l + m = b) (hc : a + m = c) :
    (gammaFree K q n).map
        (FreeSpider.split K n c a m ≫
          FreeSpider.split K n a k l ▷ FreeSpider.strandObj K n m) =
      (gammaFree K q n).map
        (FreeSpider.split K n c k b ≫ FreeSpider.strandObj K n k ◁ FreeSpider.split K n b l m ≫
          (α_ _ _ _).inv) := by
  by_cases hcn : c ≤ n
  swap
  · rw [FreeSpider.split_eq_zero (k := a) (m := c) (by omega),
      FreeSpider.split_eq_zero (k := k) (l := b) (by omega)]
    simp only [Limits.zero_comp]
  have hk : k ≤ n := by omega
  have hl : l ≤ n := by omega
  have hm : m ≤ n := by omega
  have han : a ≤ n := by omega
  have hbn : b ≤ n := by omega
  apply ObjectProperty.hom_ext
  have hL := congrArg (fun t ↦ t.hom) (map_comp_whiskerRight (gammaFree K q n)
    (Z := FreeSpider.strandObj K n m) (FreeSpider.split K n c a m) (FreeSpider.split K n a k l))
  have hR := congrArg (fun t ↦ t.hom) (map_comp_whiskerLeft_comp_associator_inv
    (gammaFree K q n) (X := FreeSpider.strandObj K n k) (FreeSpider.split K n c k b)
    (FreeSpider.split K n b l m))
  refine hL.trans (Eq.trans ?_ hR.symm)
  -- The underlying morphisms of composites of whiskerings in `RepSLn`.
  change ((gammaFree K q n).map (FreeSpider.split K n c a m)).hom ≫
      (δ (gammaFree K q n) _ _).hom ≫
      ((gammaFree K q n).map (FreeSpider.split K n a k l)).hom ▷ _ ≫
      (μ (gammaFree K q n) _ _).hom =
    ((gammaFree K q n).map (FreeSpider.split K n c k b)).hom ≫ (δ (gammaFree K q n) _ _).hom ≫
      _ ◁ (((gammaFree K q n).map (FreeSpider.split K n b l m)).hom ≫
        (δ (gammaFree K q n) _ _).hom) ≫
      (α_ _ _ _).inv ≫ (μ (gammaFree K q n) _ _).hom ▷ _ ≫ (μ (gammaFree K q n) _ _).hom
  rw [gammaFree_map_split hq han hm hcn, gammaFree_map_split hq hk hl han,
    gammaFree_map_split hq hk hbn hcn, gammaFree_map_split hq hl hm hbn]
  simp only [strandTensorIso, Category.assoc, gammaFree_μ_hom_comp_δ_hom,
    gammaFree_μ_hom_comp_δ_hom_assoc, Category.comp_id]
  have key := coassoc_conj (strandIso q n k hk).inv (strandIso q n l hl).inv
    (strandIso q n m hm).inv (strandIso q n a han) (strandIso q n b hbn)
    (μ (gammaFree K q n) (FreeSpider.strandObj K n k) (FreeSpider.strandObj K n l)).hom
    (qExtSplit q n a k l) ((strandIso q n c hcn).hom ≫ qExtSplit q n c a m)
    (qExtSplit q n b l m) ((strandIso q n c hcn).hom ≫ qExtSplit q n c k b)
    (by rw [Category.assoc, qExtSplit_coassoc ha hb, Category.assoc])
  simp only [Category.assoc] at key
  exact (reassoc_of% key) _

end Generators

end Papers.arxiv_1210_6437
