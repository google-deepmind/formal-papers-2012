/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaRotations

/-!
# The functor $\Gamma_n$ on webs with strands pulled down

The functor $\Gamma_n^{\mathrm{free}}$ is pivotal, so it commutes with pulling an output strand
of a web down to an input by a cap, and with taking mates. This file records these facts in
the form used for the tag relation (`arXiv:1210.6437v4`, (2.8)): if $\Gamma_n(f)$ is identified
with a morphism $f'$ of $U_q(\mathfrak{sl}_n)$-modules, then $\Gamma_n$ of the pulled-down web
is identified with the pulled-down $f'$.

- `pullRightDown`, `pullLeftDown`, with `gammaFree_map_pullRightDown_hom` and
  `gammaFree_map_pullLeftDown_hom`.
- `gammaFree_map_rightAdjointMate_hom`, `gammaFree_map_rightDualTensorIso_inv_hom`: mates and
  the comparison $Y^* \otimes X^* \cong (X \otimes Y)^*$.
- `qExtMergeDown`, the mate of the comultiplication of the quantum exterior algebra, with
  `gammaFree_map_mergeDown`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

/-- The comparison `Yᘁ ⊗ Xᘁ ≅ (X ⊗ Y)ᘁ` is natural in `X` and `Y`. -/
theorem rightDualTensorIso_inv_naturality {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (gᘁ ⊗ₘ fᘁ) ≫ (rightDualTensorIso X₁ X₂).inv =
      (rightDualTensorIso Y₁ Y₂).inv ≫ (f ⊗ₘ g)ᘁ := by
  apply ExactPairing.rightHom_ext (X := X₁ ⊗ X₂)
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  unfold rightDualTensorIso
  rw [rightAdjointMate_comp_evaluation,
    ExactPairing.rightDualIso_inv_whiskerRight_evaluation,
    ← whisker_exchange_assoc,
    ExactPairing.rightDualIso_inv_whiskerRight_evaluation]
  simp only [ExactPairing.tensor_evaluation, monoidalComp, Category.id_comp]
  have hE : ∀ (A B : C),
      ((⊗𝟙 : (Bᘁ ⊗ Aᘁ) ⊗ (A ⊗ B) ≅ Bᘁ ⊗ ((Aᘁ ⊗ A) ⊗ B)).hom ≫
        ((Bᘁ : C) ◁ (ε_ A Aᘁ ▷ B)) ≫
        (⊗𝟙 : Bᘁ ⊗ (𝟙_ C ⊗ B) ≅ Bᘁ ⊗ B).hom) =
      (α_ Bᘁ Aᘁ (A ⊗ B)).hom ≫ ((Bᘁ : C) ◁ (α_ Aᘁ A B).inv) ≫
        ((Bᘁ : C) ◁ (ε_ A Aᘁ ▷ B)) ≫ ((Bᘁ : C) ◁ (λ_ B).hom) := fun _ _ ↦ by monoidal
  rw [reassoc_of% (hE X₁ X₂), reassoc_of% (hE Y₁ Y₂)]
  rw [← MonoidalCategory.tensorHom_id, associator_naturality_assoc,
    MonoidalCategory.tensorHom_def_assoc, MonoidalCategory.tensorHom_id,
    ← whisker_exchange_assoc (gᘁ) (fᘁ ▷ (X₁ ⊗ X₂)),
    ← whisker_exchange_assoc (gᘁ) ((α_ X₁ᘁ X₁ X₂).inv),
    ← whisker_exchange_assoc (gᘁ) (ε_ X₁ X₁ᘁ ▷ X₂),
    ← whisker_exchange_assoc (gᘁ) ((λ_ X₂).hom),
    rightAdjointMate_comp_evaluation g]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C)]
  have h1 : (fᘁ ▷ (X₁ ⊗ X₂)) ≫ (α_ X₁ᘁ X₁ X₂).inv ≫ (ε_ X₁ X₁ᘁ ▷ X₂) ≫ (λ_ X₂).hom ≫ g =
      (α_ Y₁ᘁ X₁ X₂).inv ≫ (((Y₁ᘁ : C) ◁ f) ▷ X₂) ≫ (ε_ Y₁ Y₁ᘁ ▷ X₂) ≫ (λ_ X₂).hom ≫ g := by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom_id,
      associator_inv_naturality_assoc, MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_id, ← MonoidalCategory.comp_whiskerRight_assoc,
      rightAdjointMate_comp_evaluation f, MonoidalCategory.comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [h1]
  have hR1 : ((Y₂ᘁ ⊗ Y₁ᘁ) ◁ (f ⊗ₘ g)) ≫ (α_ Y₂ᘁ Y₁ᘁ (Y₁ ⊗ Y₂)).hom =
      (α_ Y₂ᘁ Y₁ᘁ (X₁ ⊗ X₂)).hom ≫ (Y₂ᘁ : C) ◁ ((Y₁ᘁ : C) ◁ (f ⊗ₘ g)) := by
    monoidal
  have hR2 : (Y₁ᘁ : C) ◁ (f ⊗ₘ g) ≫ (α_ Y₁ᘁ Y₁ Y₂).inv ≫ (ε_ Y₁ Y₁ᘁ ▷ Y₂) ≫ (λ_ Y₂).hom =
      (α_ Y₁ᘁ X₁ X₂).inv ≫ (((Y₁ᘁ : C) ◁ f) ▷ X₂) ≫ (ε_ Y₁ Y₁ᘁ ▷ X₂) ≫ (λ_ X₂).hom ≫ g := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp_assoc]
    have ha : (Y₁ᘁ : C) ◁ (f ▷ X₂) ≫ (α_ Y₁ᘁ Y₁ X₂).inv =
        (α_ Y₁ᘁ X₁ X₂).inv ≫ (((Y₁ᘁ : C) ◁ f) ▷ X₂) := by monoidal
    have hb : (Y₁ᘁ : C) ◁ (Y₁ ◁ g) ≫ (α_ Y₁ᘁ Y₁ Y₂).inv =
        (α_ Y₁ᘁ Y₁ X₂).inv ≫ ((Y₁ᘁ ⊗ Y₁) ◁ g) := by monoidal
    rw [reassoc_of% hb, reassoc_of% ha, whisker_exchange_assoc (ε_ Y₁ Y₁ᘁ) g,
      leftUnitor_naturality]
  rw [reassoc_of% hR1, ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C),
    ← MonoidalCategory.whiskerLeft_comp_assoc (Y₂ᘁ : C)]
  simp only [Category.assoc]
  rw [hR2]

section Gamma

variable {K : Type u} [Field K] {q : K}

/-- $\Gamma_n$ commutes with pulling the rightmost output down: if $\Gamma_n(f)$ is identified
with $f'$, then $\Gamma_n$ of `pullRightDown f` is identified with `pullRightDown f'`. -/
theorem gammaFree_map_pullRightDown_hom {n : ℕ} {A B X : FreeSpider K n}
    {L N M : FiniteHopfModuleCat K (UqSl K q n)} (eA : ((gammaFree K q n).obj A).obj ≅ L)
    (eB : ((gammaFree K q n).obj B).obj ≅ N) (eX : ((gammaFree K q n).obj X).obj ≅ M)
    {f : A ⟶ B ⊗ X} {f' : L ⟶ N ⊗ M}
    (hf : ((gammaFree K q n).map f).hom = eA.hom ≫ f' ≫ (gammaTensorIso q eB eX).inv) :
    ((gammaFree K q n).map (pullRightDown f)).hom =
      (gammaTensorIso q eA (gammaDualIso q eX)).hom ≫ pullRightDown f' ≫ eB.inv := by
  unfold pullRightDown
  simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
  rw [gammaFree_map_whiskerRight_hom eA (gammaTensorIso q eB eX) (gammaDualIso q eX) hf,
    gammaFree_map_associator_hom_hom eB eX (gammaDualIso q eX),
    gammaFree_map_whiskerLeft_hom eB (gammaTensorIso q eX (gammaDualIso q eX))
      (gammaUnitIso q n) (gammaFree_map_rightCap_hom eX),
    gammaFree_map_rightUnitor_hom eB]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- $\Gamma_n$ commutes with pulling the leftmost output down: if $\Gamma_n(f)$ is identified
with $f'$, then $\Gamma_n$ of `pullLeftDown f` is identified with `pullLeftDown f'`. -/
theorem gammaFree_map_pullLeftDown_hom {n : ℕ} {A B X : FreeSpider K n}
    {L N M : FiniteHopfModuleCat K (UqSl K q n)} (eA : ((gammaFree K q n).obj A).obj ≅ L)
    (eB : ((gammaFree K q n).obj B).obj ≅ N) (eX : ((gammaFree K q n).obj X).obj ≅ M)
    {f : A ⟶ X ⊗ B} {f' : L ⟶ M ⊗ N}
    (hf : ((gammaFree K q n).map f).hom = eA.hom ≫ f' ≫ (gammaTensorIso q eX eB).inv) :
    ((gammaFree K q n).map (pullLeftDown f)).hom =
      (gammaTensorIso q (gammaDualIso q eX) eA).hom ≫ pullLeftDown f' ≫ eB.inv := by
  unfold pullLeftDown
  simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom]
  rw [gammaFree_map_whiskerLeft_hom (gammaDualIso q eX) eA (gammaTensorIso q eX eB) hf,
    gammaFree_map_associator_inv_hom (gammaDualIso q eX) eX eB,
    gammaFree_map_whiskerRight_hom (gammaTensorIso q (gammaDualIso q eX) eX)
      (gammaUnitIso q n) eB (gammaFree_map_evaluation_hom eX),
    gammaFree_map_leftUnitor_hom eB]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- $\Gamma_n$ commutes with mates: if $\Gamma_n(f)$ is identified with $f'$, then
$\Gamma_n(f^*)$ is identified with $f'^*$. -/
theorem gammaFree_map_rightAdjointMate_hom {n : ℕ} {X Y : FreeSpider K n}
    {M N : FiniteHopfModuleCat K (UqSl K q n)} (eX : ((gammaFree K q n).obj X).obj ≅ M)
    (eY : ((gammaFree K q n).obj Y).obj ≅ N) {f : X ⟶ Y} {f' : M ⟶ N}
    (hf : ((gammaFree K q n).map f).hom = eX.hom ≫ f' ≫ eY.inv) :
    ((gammaFree K q n).map (fᘁ)).hom =
      (gammaDualIso q eY).hom ≫ f'ᘁ ≫ (gammaDualIso q eX).inv := by
  have h := congrArg (·.hom) (Functor.mapRightDualIso_hom_naturality (F := gammaFree K q n) f)
  have hd : ((gammaFree K q n).mapRightDualIso X).hom.hom ≫
      ((gammaFree K q n).mapRightDualIso X).inv.hom = 𝟙 _ :=
    congrArg (·.hom) ((gammaFree K q n).mapRightDualIso X).hom_inv_id
  have h' := congrArg (fun g ↦ g ≫ ((gammaFree K q n).mapRightDualIso X).inv.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hd, Category.comp_id,
    repSLn_rightAdjointMate_hom, hf, comp_rightAdjointMate] at h'
  rw [gammaDualIso_hom, gammaDualIso_inv, Category.assoc]
  exact h'

/-- $\Gamma_n$ on the comparison $Y^* \otimes X^* \cong (X \otimes Y)^*$, under the
identifications `gammaTensorIso` and `gammaDualIso`. -/
theorem gammaFree_map_rightDualTensorIso_inv_hom {n : ℕ}
    {X Y : FreeSpider K n} {M N : FiniteHopfModuleCat K (UqSl K q n)}
    (eX : ((gammaFree K q n).obj X).obj ≅ M) (eY : ((gammaFree K q n).obj Y).obj ≅ N) :
    ((gammaFree K q n).map (rightDualTensorIso X Y).inv).hom =
      (gammaTensorIso q (gammaDualIso q eY) (gammaDualIso q eX)).hom ≫
        (rightDualTensorIso M N).inv ≫ (gammaDualIso q (gammaTensorIso q eX eY)).inv := by
  have h := congrArg (·.hom) (functor_map_rightDualTensorIso_inv (gammaFree K q n) X Y)
  have hd : ((gammaFree K q n).mapRightDualIso (X ⊗ Y)).hom.hom ≫
      ((gammaFree K q n).mapRightDualIso (X ⊗ Y)).inv.hom = 𝟙 _ :=
    congrArg (·.hom) ((gammaFree K q n).mapRightDualIso (X ⊗ Y)).hom_inv_id
  have h' := congrArg (fun g ↦ (δ (gammaFree K q n) Yᘁ Xᘁ).hom ≫ g ≫
    ((gammaFree K q n).mapRightDualIso (X ⊗ Y)).inv.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc, hd, Category.comp_id,
    gammaFree_δ_hom_comp_μ_hom_assoc, repSLn_rightAdjointMate_hom] at h'
  have hn : (((gammaFree K q n).mapRightDualIso Y).hom.hom ≫ (eY.inv)ᘁ ⊗ₘ
      ((gammaFree K q n).mapRightDualIso X).hom.hom ≫ (eX.inv)ᘁ) ≫
      (rightDualTensorIso M N).inv ≫ ((δ (gammaFree K q n) X Y).hom ≫ (eX.hom ⊗ₘ eY.hom))ᘁ =
      (((gammaFree K q n).mapRightDualIso Y).hom.hom ⊗ₘ
        ((gammaFree K q n).mapRightDualIso X).hom.hom) ≫
      (rightDualTensorIso _ _).inv ≫ ((δ (gammaFree K q n) X Y).hom)ᘁ := by
    have hid : (eX.inv ⊗ₘ eY.inv)ᘁ ≫ (eX.hom ⊗ₘ eY.hom)ᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
        id_tensorHom_id, rightAdjointMate_id]
    rw [← tensorHom_comp_tensorHom, Category.assoc,
      reassoc_of% (rightDualTensorIso_inv_naturality eX.inv eY.inv), comp_rightAdjointMate,
      reassoc_of% hid]
  rw [h', gammaTensorIso_hom, gammaDualIso_hom, gammaDualIso_hom, gammaDualIso_inv,
    gammaTensorIso_hom, Category.assoc, reassoc_of% hn]
  rfl

/-- The mate of the comultiplication of the quantum exterior algebra, a map
$(\bigwedge_q^k)^* \otimes (\bigwedge_q^l)^* \to (\bigwedge_q^m)^*$ which is zero unless
$k + l = m$. It is the image under $\Gamma_n$ of the merge vertex with all strands downward
(`arXiv:1210.6437v4`, §3.2). -/
@[expose]
def qExtMergeDown (q : K) (n k l m : ℕ) :
    ((fundObj K q n k)ᘁ : FiniteHopfModuleCat K (UqSl K q n)) ⊗ (fundObj K q n l)ᘁ ⟶
      (fundObj K q n m)ᘁ :=
  (rightDualTensorIso (fundObj K q n l) (fundObj K q n k)).inv ≫ (qExtSplit q n m l k)ᘁ

/-- $\Gamma_n$ sends the merge vertex $k^- \otimes l^- \to m^-$ with all strands downward to
the mate `qExtMergeDown` of the comultiplication (`arXiv:1210.6437v4`, §3.2). -/
theorem gammaFree_map_mergeDown (hq : q - q⁻¹ ≠ 0) {n k l m : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hm : m ≤ n) :
    ((gammaFree K q n).map (FreeSpider.mergeDown K n k l m)).hom =
      (gammaTensorIso q (strandDualIso q n k hk) (strandDualIso q n l hl)).hom ≫
        qExtMergeDown q n k l m ≫ (strandDualIso q n m hm).inv := by
  unfold FreeSpider.mergeDown qExtMergeDown
  rw [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
    gammaFree_map_rightDualTensorIso_inv_hom (strandIso q n l hl) (strandIso q n k hk),
    gammaFree_map_rightAdjointMate_hom (strandIso q n m hm)
      (gammaTensorIso q (strandIso q n l hl) (strandIso q n k hk))
      (gammaFree_map_split hq hl hk hm)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rfl

end Gamma

end Papers.arxiv_1210_6437
