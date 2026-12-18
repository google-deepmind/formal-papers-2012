/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderLemmas

/-!
# Arrow reversals of the relations of $\mathcal{S}p(\mathrm{SL}_n)$

The relations of `arXiv:1210.6437v4`, §2.2 are imposed "together with their mirror reflections
and arrow reversals". Reversing all arrows of a web is the half-turn rotation: it sends a
morphism `f : X ⊗ Y ⟶ X' ⊗ Y'` to its mate `Y'ᘁ ⊗ X'ᘁ ⟶ Yᘁ ⊗ Xᘁ` (`halfTurn`), which is
contravariant and linear. Applied to an identity between webs on upward strands it gives the
identity between the webs on downward strands.

## Main definitions

* `halfTurn`: the half-turn rotation of a morphism between tensor products of two objects.
* `Spider.splitDown`: the split vertex $m^- \to k^- \otimes l^-$ on downward strands, the
  half-turn rotation of the merge vertex $l^+ \otimes k^+ \to m^+$. The merge vertex on downward
  strands is `Spider.mergeDown`.
* `Spider.rungEDown`, `Spider.rungFDown`: the ladder rungs on two downward strands, built from
  `Spider.splitDown` and `Spider.mergeDown` as `Spider.rungE` and `Spider.rungF` are built from
  `Spider.split` and `Spider.merge`.

## Main results

* `Spider.halfTurn_rungE`, `Spider.halfTurn_rungF`: the half-turn rotation of a rung on upward
  strands is the rung with the same letter on downward strands.
* `Spider.splitDown_comp_mergeDown`: the arrow reversal of Eq. (2.4).
* `Spider.partialTraceLeft_mergeDown_comp_splitDown`,
  `Spider.partialTraceRight_mergeDown_comp_splitDown`: the arrow reversals of Eq. (2.5) and of
  its mirror image.
* `Spider.rungEDown_comp_rungEDown`, `Spider.rungFDown_comp_rungFDown`: the arrow reversals of
  Eq. (2.9) and of its mirror image.
* `Spider.rungEDown_comp_rungFDown`, `Spider.rungFDown_comp_rungEDown`: the arrow reversals of
  Eq. (2.10) and of its mirror image, for all labels.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### The half-turn rotation -/

section HalfTurn

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The half-turn rotation of a morphism `f : X ⊗ Y ⟶ X' ⊗ Y'`: its mate, read as a morphism
`Y'ᘁ ⊗ X'ᘁ ⟶ Yᘁ ⊗ Xᘁ` through the comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`. -/
@[expose]
def halfTurn {X Y X' Y' : C} (f : X ⊗ Y ⟶ X' ⊗ Y') : Y'ᘁ ⊗ X'ᘁ ⟶ Yᘁ ⊗ Xᘁ :=
  (rightDualTensorIso X' Y').inv ≫ fᘁ ≫ (rightDualTensorIso X Y).hom

/-- The half-turn rotation is contravariant. -/
theorem halfTurn_comp {X Y X' Y' X'' Y'' : C} (f : X ⊗ Y ⟶ X' ⊗ Y')
    (g : X' ⊗ Y' ⟶ X'' ⊗ Y'') : halfTurn (f ≫ g) = halfTurn g ≫ halfTurn f := by
  simp [halfTurn, comp_rightAdjointMate]

/-- The half-turn rotation of a zero morphism is zero. -/
@[simp]
theorem halfTurn_zero [Preadditive C] [MonoidalPreadditive C] {X Y X' Y' : C} :
    halfTurn (0 : X ⊗ Y ⟶ X' ⊗ Y') = 0 := by
  simp [halfTurn, rightAdjointMate_zero]

/-- The half-turn rotation commutes with finite sums. -/
theorem halfTurn_sum [Preadditive C] [MonoidalPreadditive C] {X Y X' Y' : C} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⊗ Y ⟶ X' ⊗ Y')) :
    halfTurn (∑ i ∈ s, f i) = ∑ i ∈ s, halfTurn (f i) := by
  simp [halfTurn, rightAdjointMate_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- The half-turn rotation commutes with scalar multiplication. -/
theorem halfTurn_smul {R : Type*} [Semiring R] [Preadditive C] [MonoidalPreadditive C]
    [Linear R C] [MonoidalLinear R C] {X Y X' Y' : C} (r : R) (f : X ⊗ Y ⟶ X' ⊗ Y') :
    halfTurn (r • f) = r • halfTurn f := by
  simp [halfTurn, rightAdjointMate_smul]

/-- The mate of a right whiskering, read through the comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, is a left
whiskering of the mate. -/
@[reassoc]
theorem rightAdjointMate_whiskerRight_comp_rightDualTensorIso_hom {X X' : C} (f : X ⟶ X')
    (Y : C) :
    (f ▷ Y)ᘁ ≫ (rightDualTensorIso X Y).hom = (rightDualTensorIso X' Y).hom ≫ Yᘁ ◁ fᘁ := by
  simpa using rightDualTensorIso_hom_naturality f (𝟙 Y)

/-- The mate of a left whiskering, read through the comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, is a right
whiskering of the mate. -/
@[reassoc]
theorem rightAdjointMate_whiskerLeft_comp_rightDualTensorIso_hom (X : C) {Y Y' : C}
    (g : Y ⟶ Y') :
    (X ◁ g)ᘁ ≫ (rightDualTensorIso X Y).hom = (rightDualTensorIso X Y').hom ≫ gᘁ ▷ Xᘁ := by
  simpa using rightDualTensorIso_hom_naturality (𝟙 X) g

/-- The comparison `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` is compatible with the inverse associators. -/
@[reassoc]
theorem rightDualTensorIso_associativity_inv (X Y Z : C) :
    (rightDualTensorIso (X ⊗ Y) Z).hom ≫ Zᘁ ◁ (rightDualTensorIso X Y).hom ≫
        (α_ Zᘁ Yᘁ Xᘁ).inv ≫ (rightDualTensorIso Y Z).inv ▷ Xᘁ =
      ((α_ X Y Z).inv)ᘁ ≫ (rightDualTensorIso X (Y ⊗ Z)).hom := by
  rw [← cancel_epi (α_ X Y Z).rightAdjointMate.hom, Iso.rightAdjointMate_hom,
    rightDualTensorIso_associativity_assoc,
    ← Category.assoc (rightAdjointMate (α_ X Y Z).hom), ← comp_rightAdjointMate, Iso.inv_hom_id,
    rightAdjointMate_id, Category.id_comp, Iso.hom_inv_id_assoc, hom_inv_whiskerRight,
    Category.comp_id]

/-- The half-turn rotation of a web with a rung from the left strand to the right strand, a split
`f : X ⟶ X' ⊗ S` followed by a merge `g : S ⊗ Y ⟶ Y'`, is the web with a rung from the left
strand to the right strand built from the mates of `g` and `f`. -/
theorem halfTurn_whiskerRight_comp_whiskerLeft {X Y X' Y' S : C} (f : X ⟶ X' ⊗ S)
    (g : S ⊗ Y ⟶ Y') :
    halfTurn (f ▷ Y ≫ (α_ X' S Y).hom ≫ X' ◁ g) =
      (gᘁ ≫ (rightDualTensorIso S Y).hom) ▷ X'ᘁ ≫ (α_ Yᘁ Sᘁ X'ᘁ).hom ≫
        Yᘁ ◁ ((rightDualTensorIso X' S).inv ≫ fᘁ) := by
  rw [halfTurn, ← cancel_epi (rightDualTensorIso X' Y').hom, Iso.hom_inv_id_assoc]
  simp only [comp_rightAdjointMate, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← rightAdjointMate_whiskerLeft_comp_rightDualTensorIso_hom_assoc,
    ← rightDualTensorIso_associativity_assoc, whiskerLeft_hom_inv_assoc,
    rightAdjointMate_whiskerRight_comp_rightDualTensorIso_hom]

/-- The half-turn rotation of a web with a rung from the right strand to the left strand, a split
`f : Y ⟶ S ⊗ Y'` followed by a merge `g : X ⊗ S ⟶ X'`, is the web with a rung from the right
strand to the left strand built from the mates of `g` and `f`. -/
theorem halfTurn_whiskerLeft_comp_whiskerRight {X Y X' Y' S : C} (f : Y ⟶ S ⊗ Y')
    (g : X ⊗ S ⟶ X') :
    halfTurn (X ◁ f ≫ (α_ X S Y').inv ≫ g ▷ Y') =
      Y'ᘁ ◁ (gᘁ ≫ (rightDualTensorIso X S).hom) ≫ (α_ Y'ᘁ Sᘁ Xᘁ).inv ≫
        ((rightDualTensorIso S Y').inv ≫ fᘁ) ▷ Xᘁ := by
  rw [halfTurn, ← cancel_epi (rightDualTensorIso X' Y').hom, Iso.hom_inv_id_assoc]
  simp only [comp_rightAdjointMate, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← rightAdjointMate_whiskerRight_comp_rightDualTensorIso_hom_assoc,
    rightDualTensorIso_associativity_inv_assoc,
    rightAdjointMate_whiskerLeft_comp_rightDualTensorIso_hom]

/-- The half-turn rotation of `f`, paired with the cup of the tensor product, is `f` paired
with the cup of the tensor product. -/
@[reassoc]
theorem tensor_coevaluation_comp_whiskerLeft_halfTurn {X Y X' Y' : C} (f : X ⊗ Y ⟶ X' ⊗ Y') :
    η_ (X' ⊗ Y') (Y'ᘁ ⊗ X'ᘁ) ≫ (X' ⊗ Y') ◁ halfTurn f =
      η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ≫ f ▷ (Yᘁ ⊗ Xᘁ) := by
  rw [halfTurn, ← coevaluation_comp_whiskerLeft_rightDualTensorIso_hom X' Y', Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc,
    MonoidalCategory.whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc,
    ← whisker_exchange, coevaluation_comp_whiskerLeft_rightDualTensorIso_hom_assoc]

/-- The half-turn rotation of `f`, paired with the cap of the tensor product, is `f` paired
with the cap of the tensor product. -/
@[reassoc]
theorem halfTurn_whiskerRight_comp_tensor_evaluation {X Y X' Y' : C} (f : X ⊗ Y ⟶ X' ⊗ Y') :
    halfTurn f ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      (Y'ᘁ ⊗ X'ᘁ) ◁ f ≫ ε_ (X' ⊗ Y') (Y'ᘁ ⊗ X'ᘁ) := by
  rw [← rightDualTensorIso_inv_whiskerRight_evaluation X Y, ← comp_whiskerRight_assoc, halfTurn,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, comp_whiskerRight_assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation]

/-- The mate of the web closing the right strand `A` of `f : X ⊗ A ⟶ Y ⊗ A` with the right cup
and a cap `c` is the web closing the left strand `Aᘁ` of the half-turn rotation of `f` with the
same cup and cap. -/
theorem rightAdjointMate_closeRight {X Y A : C} (f : X ⊗ A ⟶ Y ⊗ A) (c : A ⊗ Aᘁ ⟶ 𝟙_ C) :
    ((ρ_ X).inv ≫ X ◁ η_ A Aᘁ ≫ (α_ X A Aᘁ).inv ≫ f ▷ Aᘁ ≫ (α_ Y A Aᘁ).hom ≫ Y ◁ c ≫
        (ρ_ Y).hom)ᘁ =
      (λ_ Yᘁ).inv ≫ η_ A Aᘁ ▷ Yᘁ ≫ (α_ A Aᘁ Yᘁ).hom ≫ A ◁ halfTurn f ≫ (α_ A Aᘁ Xᘁ).inv ≫
        c ▷ Xᘁ ≫ (λ_ Xᘁ).hom := by
  refine eq_of_coevaluation_comp_whiskerLeft_eq (X := Y) ?_
  rw [coevaluation_comp_rightAdjointMate]
  symm
  calc
    _ = (η_ (Y ⊗ A) (Aᘁ ⊗ Yᘁ) ≫ (Y ⊗ A) ◁ halfTurn f) ⊗≫ Y ◁ c ▷ Xᘁ ⊗≫ 𝟙 (Y ⊗ Xᘁ) := by
      rw [ExactPairing.tensor_coevaluation]
      monoidal
    _ = (η_ (X ⊗ A) (Aᘁ ⊗ Xᘁ) ≫ f ▷ (Aᘁ ⊗ Xᘁ)) ⊗≫ Y ◁ c ▷ Xᘁ ⊗≫ 𝟙 (Y ⊗ Xᘁ) := by
      rw [tensor_coevaluation_comp_whiskerLeft_halfTurn]
    _ = _ := by
      rw [ExactPairing.tensor_coevaluation]
      monoidal

/-- The mate of the web closing the left strand `A` of `f : A ⊗ X ⟶ A ⊗ Y` with a cup `d` and
the left cap is the web closing the right strand `Aᘁ` of the half-turn rotation of `f` with the
same cup and cap. -/
theorem rightAdjointMate_closeLeft {X Y A : C} (f : A ⊗ X ⟶ A ⊗ Y) (d : 𝟙_ C ⟶ Aᘁ ⊗ A) :
    ((λ_ X).inv ≫ d ▷ X ≫ (α_ Aᘁ A X).hom ≫ Aᘁ ◁ f ≫ (α_ Aᘁ A Y).inv ≫ ε_ A Aᘁ ▷ Y ≫
        (λ_ Y).hom)ᘁ =
      (ρ_ Yᘁ).inv ≫ Yᘁ ◁ d ≫ (α_ Yᘁ Aᘁ A).inv ≫ halfTurn f ▷ A ≫ (α_ Xᘁ Aᘁ A).hom ≫
        Xᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Xᘁ).hom := by
  refine eq_of_whiskerRight_comp_evaluation_eq (X := X) ?_
  rw [rightAdjointMate_comp_evaluation]
  symm
  calc
    _ = 𝟙 (Yᘁ ⊗ X) ⊗≫ Yᘁ ◁ d ▷ X ⊗≫
          (halfTurn f ▷ (A ⊗ X) ≫ ε_ (A ⊗ X) (Xᘁ ⊗ Aᘁ)) := by
      rw [ExactPairing.tensor_evaluation]
      monoidal
    _ = 𝟙 (Yᘁ ⊗ X) ⊗≫ Yᘁ ◁ d ▷ X ⊗≫ ((Yᘁ ⊗ Aᘁ) ◁ f ≫ ε_ (A ⊗ Y) (Yᘁ ⊗ Aᘁ)) := by
      rw [halfTurn_whiskerRight_comp_tensor_evaluation]
    _ = _ := by
      rw [ExactPairing.tensor_evaluation]
      monoidal

end HalfTurn

section PivotalHalfTurn

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The left partial trace over a dual object `Aᘁ` closes the strand with the right cup and the
right cap of `A`. -/
theorem partialTraceLeft_rightDual {A W Z : C} (g : Aᘁ ⊗ W ⟶ Aᘁ ⊗ Z) :
    partialTraceLeft g =
      (λ_ W).inv ≫ η_ A Aᘁ ▷ W ≫ (α_ A Aᘁ W).hom ≫ A ◁ g ≫ (α_ A Aᘁ Z).inv ≫
        rightCap A ▷ Z ≫ (λ_ Z).hom := by
  have hcup : leftCup Aᘁ = η_ A Aᘁ ≫ (pivotalIsoApp A).hom ▷ Aᘁ := by
    rw [← leftCup_rightDual_comp_whiskerRight A, Category.assoc, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
  rw [partialTraceLeft, hcup, rightCap, pivotalExactPairing_evaluation]
  calc
    _ = (λ_ W).inv ≫ η_ A Aᘁ ▷ W ⊗≫
          ((pivotalIsoApp A).hom ▷ (Aᘁ ⊗ W) ≫ ((Aᘁ : C)ᘁ : C) ◁ g) ⊗≫
          ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ Z ≫ (λ_ Z).hom := by monoidal
    _ = (λ_ W).inv ≫ η_ A Aᘁ ▷ W ⊗≫ (A ◁ g ≫ (pivotalIsoApp A).hom ▷ (Aᘁ ⊗ Z)) ⊗≫
          ε_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ▷ Z ≫ (λ_ Z).hom := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- The right partial trace over a dual object `Aᘁ` closes the strand with the left cup and the
left cap of `A`. -/
theorem partialTraceRight_rightDual {A W Z : C} (g : W ⊗ Aᘁ ⟶ Z ⊗ Aᘁ) :
    partialTraceRight g =
      (ρ_ W).inv ≫ W ◁ leftCup A ≫ (α_ W Aᘁ A).inv ≫ g ▷ A ≫ (α_ Z Aᘁ A).hom ≫
        Z ◁ ε_ A Aᘁ ≫ (ρ_ Z).hom := by
  have hcap : ε_ A Aᘁ = Aᘁ ◁ (pivotalIsoApp A).hom ≫ rightCap (Aᘁ : C) := by
    simpa using (whiskerLeft_comp_rightCap (𝟙 Aᘁ)).symm
  rw [partialTraceRight, hcap, leftCup, pivotalExactPairing_coevaluation]
  symm
  calc
    _ = (ρ_ W).inv ≫ W ◁ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ⊗≫
          ((W ⊗ Aᘁ) ◁ (pivotalIsoApp A).inv ≫ g ▷ A) ⊗≫
          Z ◁ ((Aᘁ : C) ◁ (pivotalIsoApp A).hom ≫ rightCap (Aᘁ : C)) ≫ (ρ_ Z).hom := by monoidal
    _ = (ρ_ W).inv ≫ W ◁ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ⊗≫
          (g ▷ ((Aᘁ : C)ᘁ : C) ≫ (Z ⊗ Aᘁ) ◁ (pivotalIsoApp A).inv) ⊗≫
          Z ◁ ((Aᘁ : C) ◁ (pivotalIsoApp A).hom ≫ rightCap (Aᘁ : C)) ≫ (ρ_ Z).hom := by
      rw [whisker_exchange]
    _ = (ρ_ W).inv ≫ W ◁ η_ (Aᘁ : C) ((Aᘁ : C)ᘁ : C) ⊗≫ g ▷ ((Aᘁ : C)ᘁ : C) ⊗≫
          Z ◁ ((Aᘁ : C) ◁ ((pivotalIsoApp A).inv ≫ (pivotalIsoApp A).hom) ≫ rightCap (Aᘁ : C)) ≫
            (ρ_ Z).hom := by monoidal
    _ = _ := by
      rw [Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      monoidal

/-- The mate of a right partial trace is the left partial trace of the half-turn rotation. -/
theorem rightAdjointMate_partialTraceRight {X Y A : C} (f : X ⊗ A ⟶ Y ⊗ A) :
    (partialTraceRight f)ᘁ = partialTraceLeft (halfTurn f) := by
  rw [partialTraceLeft_rightDual, partialTraceRight, rightAdjointMate_closeRight]

/-- The mate of a left partial trace is the right partial trace of the half-turn rotation. -/
theorem rightAdjointMate_partialTraceLeft {X Y A : C} (f : A ⊗ X ⟶ A ⊗ Y) :
    (partialTraceLeft f)ᘁ = partialTraceRight (halfTurn f) := by
  rw [partialTraceRight_rightDual, partialTraceLeft, rightAdjointMate_closeLeft]

end PivotalHalfTurn

/-! ### Vertices and rungs on downward strands -/

section Down

variable (K : Type u) [Field K] (q : K) (n : ℕ)

/-- The split vertex $m^- \to k^- \otimes l^-$ on downward strands in `Spider K q n`, the
half-turn rotation of the merge vertex $l^+ \otimes k^+ \to m^+$. It is zero unless
$k + l = m \le n$. -/
@[expose]
def Spider.splitDown (m k l : ℕ) :
    (Spider.strandObj K q n m)ᘁ ⟶ (Spider.strandObj K q n k)ᘁ ⊗ (Spider.strandObj K q n l)ᘁ :=
  (Spider.merge K q n l k m)ᘁ ≫
    (rightDualTensorIso (Spider.strandObj K q n l) (Spider.strandObj K q n k)).hom

/-- The ladder rung $E^{(s)} : k^- \otimes l^- \to k'^- \otimes l'^-$ on downward strands in
`Spider K q n`, moving $s$ from the left strand to the right strand: the arrow reversal of the
rung of Eq. (2.9) of `arXiv:1210.6437v4`. It is zero unless $k' + s = k \le n$ and
$l + s = l' \le n$. -/
@[expose]
def Spider.rungEDown (s k l k' l' : ℕ) :
    (Spider.strandObj K q n k)ᘁ ⊗ (Spider.strandObj K q n l)ᘁ ⟶
      (Spider.strandObj K q n k')ᘁ ⊗ (Spider.strandObj K q n l')ᘁ :=
  Spider.splitDown K q n k k' s ▷ (Spider.strandObj K q n l)ᘁ ≫ (α_ _ _ _).hom ≫
    (Spider.strandObj K q n k')ᘁ ◁ Spider.mergeDown K q n s l l'

/-- The ladder rung $F^{(r)} : k^- \otimes l^- \to k'^- \otimes l'^-$ on downward strands in
`Spider K q n`, moving $r$ from the right strand to the left strand: the arrow reversal of the
rung of Eq. (2.10) of `arXiv:1210.6437v4`. It is zero unless $k + r = k' \le n$ and
$l' + r = l \le n$. -/
@[expose]
def Spider.rungFDown (r k l k' l' : ℕ) :
    (Spider.strandObj K q n k)ᘁ ⊗ (Spider.strandObj K q n l)ᘁ ⟶
      (Spider.strandObj K q n k')ᘁ ⊗ (Spider.strandObj K q n l')ᘁ :=
  (Spider.strandObj K q n k)ᘁ ◁ Spider.splitDown K q n l r l' ≫ (α_ _ _ _).inv ≫
    Spider.mergeDown K q n k r k' ▷ (Spider.strandObj K q n l')ᘁ

end Down

/-! ### Arrow reversals of the relations (2.4), (2.9) and (2.10) -/

section Relations

variable {K : Type u} [Field K] {q : K} {n : ℕ}

namespace Spider

/-- The half-turn rotation of the rung $E^{(s)} : k^+ \otimes l^+ \to k'^+ \otimes l'^+$ is the
rung $E^{(s)} : l'^- \otimes k'^- \to l^- \otimes k^-$ on downward strands. -/
theorem halfTurn_rungE (s k l k' l' : ℕ) :
    halfTurn (rungE K q n s k l k' l') = rungEDown K q n s l' k' l k := by
  rw [rungE_eq, halfTurn_whiskerRight_comp_whiskerLeft, rungEDown, splitDown, mergeDown_eq]

/-- The half-turn rotation of the rung $F^{(r)} : k^+ \otimes l^+ \to k'^+ \otimes l'^+$ is the
rung $F^{(r)} : l'^- \otimes k'^- \to l^- \otimes k^-$ on downward strands. -/
theorem halfTurn_rungF (r k l k' l' : ℕ) :
    halfTurn (rungF K q n r k l k' l') = rungFDown K q n r l' k' l k := by
  rw [rungF_eq, halfTurn_whiskerLeft_comp_whiskerRight, rungFDown, splitDown, mergeDown_eq]

/-- The rung $E^{(s)}$ on downward strands vanishes unless it moves $s$ from the left strand to
the right strand and all labels are at most $n$. -/
theorem rungEDown_eq_zero {s k l k' l' : ℕ} (h : ¬(k' + s = k ∧ l + s = l' ∧ k ≤ n ∧ l' ≤ n)) :
    rungEDown K q n s k l k' l' = 0 := by
  rw [← halfTurn_rungE, rungE_eq_zero (by omega), halfTurn_zero]

/-- The rung $F^{(r)}$ on downward strands vanishes unless it moves $r$ from the right strand to
the left strand and all labels are at most $n$. -/
theorem rungFDown_eq_zero {r k l k' l' : ℕ} (h : ¬(k + r = k' ∧ l' + r = l ∧ k' ≤ n ∧ l ≤ n)) :
    rungFDown K q n r k l k' l' = 0 := by
  rw [← halfTurn_rungF, rungF_eq_zero (by omega), halfTurn_zero]

/-- Arrow reversal of Eq. (2.4) of `arXiv:1210.6437v4`: a parallel bigon on the downward strand
$m^-$ with sides $k^-$ and $l^-$ is a quantum binomial coefficient. -/
theorem splitDown_comp_mergeDown {k l m : ℕ} (h : k + l = m) (hm : m ≤ n) :
    splitDown K q n m k l ≫ mergeDown K q n k l m = qBinom q (m : ℤ) l • 𝟙 _ := by
  obtain rfl := h
  rw [splitDown, mergeDown_eq, Category.assoc, Iso.hom_inv_id_assoc,
    rightAdjointMate_merge_comp_rightAdjointMate_split (add_comm l k) hm,
    ← qBinom_natCast_symm q (Nat.le_add_left l k), Nat.add_sub_cancel]

/-- A split followed by a merge on downward strands is the half-turn rotation of a merge
followed by a split on upward strands. -/
theorem halfTurn_merge_comp_split (k l m : ℕ) :
    halfTurn (merge K q n k l m ≫ split K q n m k l) =
      mergeDown K q n l k m ≫ splitDown K q n m l k := by
  rw [halfTurn, comp_rightAdjointMate, mergeDown_eq, splitDown, Category.assoc, Category.assoc]

/-- Arrow reversal of Eq. (2.5) of `arXiv:1210.6437v4`: the antiparallel bigon on $k^-$ with
sides $l^+$ on the left and $(k + l)^-$ on the right is
$\begin{bmatrix} n - k \\ l \end{bmatrix}_q$ times the identity. -/
theorem partialTraceLeft_mergeDown_comp_splitDown {k l m : ℕ} (h : l + k = m) (hm : m ≤ n) :
    partialTraceLeft (mergeDown K q n l k m ≫ splitDown K q n m l k) =
      qBinom q ((n : ℤ) - k) l • 𝟙 (strandObj K q n k)ᘁ := by
  rw [← halfTurn_merge_comp_split, ← rightAdjointMate_partialTraceRight,
    partialTraceRight_merge_comp_split (by omega) hm, rightAdjointMate_smul, rightAdjointMate_id]

/-- Arrow reversal of the mirror image of Eq. (2.5) of `arXiv:1210.6437v4`: the antiparallel
bigon on $k^-$ with sides $(k + l)^-$ on the left and $l^+$ on the right is
$\begin{bmatrix} n - k \\ l \end{bmatrix}_q$ times the identity. -/
theorem partialTraceRight_mergeDown_comp_splitDown {k l m : ℕ} (h : k + l = m) (hm : m ≤ n) :
    partialTraceRight (mergeDown K q n k l m ≫ splitDown K q n m k l) =
      qBinom q ((n : ℤ) - k) l • 𝟙 (strandObj K q n k)ᘁ := by
  rw [← halfTurn_merge_comp_split, ← rightAdjointMate_partialTraceLeft,
    partialTraceLeft_merge_comp_split (by omega) hm, rightAdjointMate_smul, rightAdjointMate_id]

/-- Arrow reversal of Eq. (2.9) of `arXiv:1210.6437v4`: $E^{(r)} E^{(s)} = \begin{bmatrix} r + s
\\ r \end{bmatrix}_q E^{(r + s)}$ on downward strands. -/
theorem rungEDown_comp_rungEDown {r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k₂ + r = k₁) (hl : l + s = l₁) :
    rungEDown K q n s k l k₁ l₁ ≫ rungEDown K q n r k₁ l₁ k₂ l₂ =
      qBinom q ((r + s : ℕ) : ℤ) r • rungEDown K q n (r + s) k l k₂ l₂ := by
  rw [← halfTurn_rungE, ← halfTurn_rungE, ← halfTurn_comp, rungE_comp_rungE hl hk, halfTurn_smul,
    halfTurn_rungE, add_comm s r, ← qBinom_natCast_symm q (Nat.le_add_right r s),
    Nat.add_sub_cancel_left]

/-- Arrow reversal of the mirror image of Eq. (2.9) of `arXiv:1210.6437v4`:
$F^{(r)} F^{(s)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q F^{(r + s)}$ on downward
strands. -/
theorem rungFDown_comp_rungFDown {r s k l k₁ l₁ k₂ l₂ : ℕ} (hk : k + s = k₁) (hl : l₂ + r = l₁) :
    rungFDown K q n s k l k₁ l₁ ≫ rungFDown K q n r k₁ l₁ k₂ l₂ =
      qBinom q ((r + s : ℕ) : ℤ) r • rungFDown K q n (r + s) k l k₂ l₂ := by
  rw [← halfTurn_rungF, ← halfTurn_rungF, ← halfTurn_comp, rungF_comp_rungF hl hk, halfTurn_smul,
    halfTurn_rungF, add_comm s r, ← qBinom_natCast_symm q (Nat.le_add_right r s),
    Nat.add_sub_cancel_left]

/-- Arrow reversal of Eq. (2.10) of `arXiv:1210.6437v4`, the square switch
$F^{(r)} E^{(s)} = \sum_t \begin{bmatrix} k - l + r - s \\ t \end{bmatrix}_q
E^{(s - t)} F^{(r - t)}$ on $k^- \otimes l^-$, for all labels and all $q$. The target labels are
$k_2 = k - s + r$ and $l_2 = l + s - r$. -/
theorem rungEDown_comp_rungFDown {k l k₂ l₂ r s : ℕ} (hk₂ : k₂ + s = k + r)
    (hl₂ : l₂ + r = l + s) :
    rungEDown K q n s k l (k - s) (l + s) ≫ rungFDown K q n r (k - s) (l + s) k₂ l₂ =
      ∑ t ∈ Finset.range (min r s + 1), qBinom q ((k : ℤ) - l + r - s) t •
        (rungFDown K q n (r - t) k l (k + (r - t)) (l - (r - t)) ≫
          rungEDown K q n (s - t) (k + (r - t)) (l - (r - t)) k₂ l₂) := by
  have hup := congr(halfTurn $(rungF_comp_rungE (K := K) (q := q) (n := n) (k := l₂) (l := k₂)
    (k₂ := l) (l₂ := k) (r := r) (s := s) (by omega) (by omega)))
  rw [halfTurn_comp, halfTurn_rungE, halfTurn_rungF, halfTurn_sum] at hup
  have hk : k₂ - r = k - s := by omega
  have hl : l₂ + r = l + s := hl₂
  have hcoeff : ((k₂ : ℤ) - l₂ + s - r) = (k : ℤ) - l + r - s := by omega
  rw [hk, hl, hcoeff] at hup
  rw [hup]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have h₁ : l₂ - (s - t) = l - (r - t) := by omega
  have h₂ : k₂ + (s - t) = k + (r - t) := by omega
  rw [halfTurn_smul, halfTurn_comp, halfTurn_rungE, halfTurn_rungF, h₁, h₂]

/-- Arrow reversal of the mirror image of Eq. (2.10) of `arXiv:1210.6437v4`, the square switch
$E^{(s)} F^{(r)} = \sum_t \begin{bmatrix} l - k + s - r \\ t \end{bmatrix}_q
F^{(r - t)} E^{(s - t)}$ on $k^- \otimes l^-$, for all labels and all $q$. The target labels are
$k_2 = k + r - s$ and $l_2 = l - r + s$. -/
theorem rungFDown_comp_rungEDown {k l k₂ l₂ r s : ℕ} (hk₂ : k₂ + s = k + r)
    (hl₂ : l₂ + r = l + s) :
    rungFDown K q n r k l (k + r) (l - r) ≫ rungEDown K q n s (k + r) (l - r) k₂ l₂ =
      ∑ t ∈ Finset.range (min r s + 1), qBinom q ((l : ℤ) - k + s - r) t •
        (rungEDown K q n (s - t) k l (k - (s - t)) (l + (s - t)) ≫
          rungFDown K q n (r - t) (k - (s - t)) (l + (s - t)) k₂ l₂) := by
  have hup := congr(halfTurn $(rungE_comp_rungF (K := K) (q := q) (n := n) (k := l₂) (l := k₂)
    (k₂ := l) (l₂ := k) (r := r) (s := s) (by omega) (by omega)))
  rw [halfTurn_comp, halfTurn_rungE, halfTurn_rungF, halfTurn_sum] at hup
  have hk : k₂ + s = k + r := hk₂
  have hl : l₂ - s = l - r := by omega
  have hcoeff : ((l₂ : ℤ) - k₂ + r - s) = (l : ℤ) - k + s - r := by omega
  rw [hk, hl, hcoeff] at hup
  rw [hup]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have h₁ : l₂ + (r - t) = l + (s - t) := by omega
  have h₂ : k₂ - (r - t) = k - (s - t) := by omega
  rw [halfTurn_smul, halfTurn_comp, halfTurn_rungE, halfTurn_rungF, h₁, h₂]

end Spider

end Relations

end Papers.arxiv_1210_6437
