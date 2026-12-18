/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotMonoidal
public import Papers.arxiv_1210_6437.BraidingRepCat

/-!
# Compatibility of $\Phi_m^n$ with Concatenation of Weights

For weights $\underline{k}$ of length $m_1$ and $\underline{l}$ of length $m_2$, the object
$\Phi_{m_1}^n(\underline{k}) \otimes \Phi_{m_2}^n(\underline{l})$ is a reassociation of
$\Phi_{m_1 + m_2}^n(\underline{k}\,\underline{l})$ (`arXiv:1210.6437v4`, §6.1). This file
constructs the reassociation `phiTensorIso` and proves:

- it intertwines a rung on one of the two blocks with the rung at the corresponding position of
  the concatenation (`repTensorRungF_whiskerRight_comp_phiTensorIso`,
  `whiskerLeft_repTensorRungF_comp_phiTensorIso`, and likewise for $E$);
- it is associative and unital (`phiTensorIso_assoc`, `phiTensorIso_zero_right`);
- it is natural with respect to the whiskering functors of $\dot{U}^n(\mathfrak{gl}_m)$
  (`phiTruncFunctor_map_whiskerRight`, `phiTruncFunctor_map_whiskerLeft`).

`phiTensorIso` is the tensorator of the monoidal functor $\Phi_\bullet^n$ of Theorem 6.2.1, and
the results of this file are the coherence conditions that `BraidingDot` assembles into the
monoidal structure of that functor.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open DotUqGlTrunc

universe u

/-! ### Reassociation in a monoidal category -/

section MonoidalHelpers

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A morphism `u ⊗ₘ g'` on `A ⊗ T` commutes with merging `T` and a third factor `L`. -/
private theorem tensorHom_whiskerRight_comp_reassoc {A A' P P' T T' L : C} (u : A ⟶ A')
    (g : P ⟶ P') (g' : T ⟶ T') (e : T ⊗ L ⟶ P) (e' : T' ⊗ L ⟶ P')
    (h : g' ▷ L ≫ e' = e ≫ g) :
    (u ⊗ₘ g') ▷ L ≫ (α_ A' T' L).hom ≫ A' ◁ e' = ((α_ A T L).hom ≫ A ◁ e) ≫ (u ⊗ₘ g) := by
  rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, ← id_tensorHom A' e',
    tensorHom_comp_tensorHom, Category.comp_id, h, Category.assoc, ← id_tensorHom A e,
    tensorHom_comp_tensorHom, Category.id_comp]

/-- A morphism on the first two of three factors commutes with merging the third factor and a
fourth factor `L`. -/
private theorem head_whiskerRight_comp_reassoc {S₀ S₁ S₀' S₁' P P' T T' L : C}
    (f : S₀ ⊗ S₁ ⟶ S₀' ⊗ S₁') (g : P ⟶ P') (g' : T ⟶ T') (e : T ⊗ L ⟶ P) (e' : T' ⊗ L ⟶ P')
    (h : g' ▷ L ≫ e' = e ≫ g) :
    ((α_ S₀ S₁ T).inv ≫ (f ⊗ₘ g') ≫ (α_ S₀' S₁' T').hom) ▷ L ≫
        (α_ S₀' (S₁' ⊗ T') L).hom ≫ S₀' ◁ ((α_ S₁' T' L).hom ≫ S₁' ◁ e') =
      ((α_ S₀ (S₁ ⊗ T) L).hom ≫ S₀ ◁ ((α_ S₁ T L).hom ≫ S₁ ◁ e)) ≫
        (α_ S₀ S₁ P).inv ≫ (f ⊗ₘ g) ≫ (α_ S₀' S₁' P').hom := by
  have c' : (α_ S₀' S₁' T').hom ▷ L ≫ (α_ S₀' (S₁' ⊗ T') L).hom ≫
        S₀' ◁ ((α_ S₁' T' L).hom ≫ S₁' ◁ e') =
      ((α_ (S₀' ⊗ S₁') T' L).hom ≫ (S₀' ⊗ S₁') ◁ e') ≫ (α_ S₀' S₁' P').hom := by
    monoidal
  have c : ((α_ S₀ (S₁ ⊗ T) L).hom ≫ S₀ ◁ ((α_ S₁ T L).hom ≫ S₁ ◁ e)) ≫ (α_ S₀ S₁ P).inv =
      (α_ S₀ S₁ T).inv ▷ L ≫ (α_ (S₀ ⊗ S₁) T L).hom ≫ (S₀ ⊗ S₁) ◁ e := by
    monoidal
  calc _ = (α_ S₀ S₁ T).inv ▷ L ≫ ((f ⊗ₘ g') ▷ L ≫ (α_ (S₀' ⊗ S₁') T' L).hom ≫
        (S₀' ⊗ S₁') ◁ e') ≫ (α_ S₀' S₁' P').hom := by
        simp only [comp_whiskerRight, Category.assoc, c']
    _ = _ := by
        rw [tensorHom_whiskerRight_comp_reassoc f g g' e e' h]
        simpa only [Category.assoc] using
          (congrArg (· ≫ (f ⊗ₘ g) ≫ (α_ S₀' S₁' P').hom) c).symm

/-- A morphism on the last of three factors commutes with merging it with the middle factor. -/
private theorem whiskerLeft_comp_reassoc {A B L L' P P' : C} (g : L ⟶ L') (g' : P ⟶ P')
    (e : B ⊗ L ⟶ P) (e' : B ⊗ L' ⟶ P') (h : B ◁ g ≫ e' = e ≫ g') :
    (A ⊗ B) ◁ g ≫ (α_ A B L').hom ≫ A ◁ e' = ((α_ A B L).hom ≫ A ◁ e) ≫ A ◁ g' := by
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp, h, whiskerLeft_comp, Category.assoc]

/-- The inductive step of the associativity of an iterated reassociation. -/
private theorem reassoc_assoc_step {A K' L R K'L K'LR LR K'LR' : C}
    (pK'L : K' ⊗ L ⟶ K'L) (pK'LR : K'L ⊗ R ⟶ K'LR)
    (pLR : L ⊗ R ⟶ LR) (pK'LR' : K' ⊗ LR ⟶ K'LR') (c : K'LR ⟶ K'LR')
    (ih : (pK'L ▷ R) ≫ pK'LR ≫ c = (α_ K' L R).hom ≫ (K' ◁ pLR) ≫ pK'LR') :
    (((α_ A K' L).hom ≫ (A ◁ pK'L)) ▷ R) ≫
        ((α_ A K'L R).hom ≫ (A ◁ pK'LR)) ≫ (A ◁ c) =
      (α_ (A ⊗ K') L R).hom ≫ ((A ⊗ K') ◁ pLR) ≫
        (α_ A K' LR).hom ≫ (A ◁ pK'LR') := by
  rw [Category.assoc, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp, Category.assoc, ih]
  rw [associator_naturality_right_assoc, whiskerLeft_comp, whiskerLeft_comp]
  rw [← Category.assoc ((α_ A K' L).hom ▷ R), ← pentagon_assoc]
  simp only [Category.assoc]

/-- The base case of the associativity of an iterated reassociation. -/
private theorem leftUnitor_whiskerRight_comp_reassoc {X Y Z : C} (e : X ⊗ Y ⟶ Z) :
    (λ_ X).hom ▷ Y ≫ e ≫ 𝟙 Z = (α_ (𝟙_ C) X Y).hom ≫ 𝟙_ C ◁ e ≫ (λ_ Z).hom := by
  simp

end MonoidalHelpers

/-! ### The reassociation `phiTensorIso` and rungs -/

section PhiTensor

variable {K : Type u} [Field K] {q : K}

/-- The reassociation $\Phi_{m_1}^n(\underline{k}) \otimes \Phi_{m_2}^n(\underline{l}) \cong
\Phi_{m_1 + m_2}^n(\underline{k}\,\underline{l})$ of tensor products of fundamental
representations (`arXiv:1210.6437v4`, §6.1), by recursion on $m_1$. It is the inverse of the
reassociation `fundTensorPrependIso` of tensor products indexed by natural-number labels
(`phiTensorIso_hom_eq_fundTensorPrependIso_inv`); this form, indexed by weights, has the
concatenation `glPrepend` in its target, as the tensorator of $\Phi_\bullet^n$ requires. -/
@[expose] def phiTensorIso (q : K) (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂),
      phiObj K q m₁ n k ⊗ phiObj K q m₂ n l ≅ phiObj K q (m₂ + m₁) n (glPrepend k l)
  | 0, m₂, _, l => λ_ (phiObj K q m₂ n l)
  | m₁ + 1, m₂, k, l =>
    α_ (fundObj K q n (strandLabel n (k 0))) (phiObj K q m₁ n fun j ↦ k j.succ)
        (phiObj K q m₂ n l) ≪≫
      whiskerLeftIso (fundObj K q n (strandLabel n (k 0)))
        (phiTensorIso q n (fun j : Fin m₁ ↦ k j.succ) l)

/-- The reassociation `phiTensorIso` for a first weight of positive length: move the first
factor out and reassociate the rest. -/
theorem phiTensorIso_succ_hom (n : ℕ) {m₁ m₂ : ℕ} (k : GlWeight (m₁ + 1))
    (l : GlWeight m₂) :
    (phiTensorIso q n k l).hom =
      (α_ (fundObj K q n (strandLabel n (k 0))) (phiObj K q m₁ n fun j ↦ k j.succ)
          (phiObj K q m₂ n l)).hom ≫
        fundObj K q n (strandLabel n (k 0)) ◁ (phiTensorIso q n (fun j ↦ k j.succ) l).hom := rfl

/-- The reassociation `phiTensorIso` for a first weight of length at least two: move the first
two factors out and reassociate the rest. -/
theorem phiTensorIso_succ_succ_hom (n : ℕ) {m₁ m₂ : ℕ}
    (k : GlWeight (m₁ + 2)) (l : GlWeight m₂) :
    (phiTensorIso q n k l).hom =
      (α_ (fundObj K q n (strandLabel n (k 0)))
          (fundObj K q n (strandLabel n (k 1)) ⊗ phiObj K q m₁ n fun j ↦ k j.succ.succ)
          (phiObj K q m₂ n l)).hom ≫
        fundObj K q n (strandLabel n (k 0)) ◁
          ((α_ (fundObj K q n (strandLabel n (k 1))) (phiObj K q m₁ n fun j ↦ k j.succ.succ)
              (phiObj K q m₂ n l)).hom ≫
            fundObj K q n (strandLabel n (k 1)) ◁
              (phiTensorIso q n (fun j ↦ k j.succ.succ) l).hom) := rfl

/-- The labels of a concatenation of weights are the concatenation of the labels. -/
theorem weightLabel_glPrepend (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂),
      weightLabel n (glPrepend k l) = finPrepend (weightLabel n k) (weightLabel n l)
  | 0, _, _, _ => rfl
  | m₁ + 1, _, k, l => by
    funext ⟨j, hj⟩
    cases j with
    | zero => rfl
    | succ j =>
      exact congrFun (weightLabel_glPrepend n (fun j ↦ k j.succ) l)
        ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- The reassociation `phiTensorIso` indexed by weights is the inverse of the reassociation
`fundTensorPrependIso` indexed by natural-number labels, followed by the identification of
$\Phi(\underline{k}\,\underline{l})$ with the tensor product labelled by the concatenation of the
labels of $\underline{k}$ and $\underline{l}$ (`weightLabel_glPrepend`). -/
theorem phiTensorIso_hom_eq_fundTensorPrependIso_inv (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂),
      (phiTensorIso q n k l).hom =
        (fundTensorPrependIso q n (weightLabel n k) (weightLabel n l)).inv ≫
          (fundTensorCastIso q n rfl (finPrepend (weightLabel n k) (weightLabel n l))
            (weightLabel n (glPrepend k l))
            fun j ↦ (congrFun (weightLabel_glPrepend n k l) j).symm).hom
  | 0, _, k, l => by
    have e : (fundTensorCastIso q n rfl (finPrepend (weightLabel n k) (weightLabel n l))
        (weightLabel n (glPrepend k l))
        fun j ↦ (congrFun (weightLabel_glPrepend n k l) j).symm).hom = 𝟙 _ :=
      congrArg Iso.hom (fundTensorCastIso_refl n (weightLabel n l) fun _ ↦ rfl)
    rw [e]
    exact ((Category.comp_id _).trans
      (fundTensorPrependIso_zero_inv (weightLabel n k) (weightLabel n l))).symm
  | m₁ + 1, _, k, l => by
    have h : (fundTensorCastIso q n rfl (finPrepend (weightLabel n k) (weightLabel n l))
        (weightLabel n (glPrepend k l))
        fun j ↦ (congrFun (weightLabel_glPrepend n k l) j).symm).hom =
        fundObj K q n (strandLabel n (k 0)) ◁
          (fundTensorCastIso q n rfl
            (finPrepend (weightLabel n fun j ↦ k j.succ) (weightLabel n l))
            (weightLabel n (glPrepend (fun j ↦ k j.succ) l))
            fun j ↦ (congrFun (weightLabel_glPrepend n (fun j ↦ k j.succ) l) j).symm).hom :=
      (fundTensorCastIso_succ_hom n _ _ _ _).trans <|
        (congrArg (· ⊗ₘ _) (fundStrandId_self n (strandLabel n (k 0)))).trans
          (id_tensorHom _ _)
    rw [h, phiTensorIso_succ_hom,
      phiTensorIso_hom_eq_fundTensorPrependIso_inv n (fun j ↦ k j.succ) l, whiskerLeft_comp,
      ← Category.assoc]
    exact congrArg (· ≫ _)
      (fundTensorPrependIso_succ_inv (weightLabel n k) (weightLabel n l)).symm

/-- The identity-or-zero morphism between two tuples of labels is the tensor product of the
identity-or-zero morphisms of the first labels and of the remaining ones. -/
private theorem fundTensorId_succ (n : ℕ) {m : ℕ} (k l : Fin (m + 1) → ℕ) :
    fundTensorId q n k l =
      fundStrandId q n (k 0) (l 0) ⊗ₘ
        fundTensorId q n (fun j ↦ k j.succ) (fun j ↦ l j.succ) := by
  by_cases h : k = l
  · subst h
    rw [fundTensorId_self, fundStrandId_self, fundTensorId_self, id_tensorHom_id]
    rfl
  · rw [fundTensorId_eq_zero n h]
    by_cases h0 : k 0 = l 0
    · have ht : (fun j : Fin m ↦ k j.succ) ≠ fun j ↦ l j.succ := fun ht ↦
        h <| funext fun j : Fin (m + 1) ↦ by
          cases j using Fin.cases with
          | zero => exact h0
          | succ j => exact congrFun ht j
      rw [fundTensorId_eq_zero n ht, MonoidalPreadditive.tensor_zero]
      rfl
    · rw [fundStrandId_eq_zero h0, MonoidalPreadditive.zero_tensor]
      rfl

/-- A rung $F^{(r)}$ at a position after the first strand is the rung on the remaining strands,
with the position as a free variable. -/
private theorem repTensorRungF_cons (n : ℕ) {m : ℕ} (i : Fin (m + 1 - 1))
    (p : Fin (m - 1)) (hi : i.val = p.val + 1) (r : ℕ) (k l : Fin (m + 1) → ℕ) :
    repTensorRungF q n i r k l =
      fundStrandId q n (k 0) (l 0) ⊗ₘ
        repTensorRungF q n p r (fun j ↦ k j.succ) (fun j ↦ l j.succ) := by
  cases m with
  | zero => exact p.elim0
  | succ m =>
    obtain ⟨i, hi'⟩ := i
    obtain rfl : i = p.val + 1 := hi
    exact repTensorRungF_tail n hi' r k l

/-- A rung $E^{(r)}$ at a position after the first strand is the rung on the remaining strands,
with the position as a free variable. -/
private theorem repTensorRungE_cons (n : ℕ) {m : ℕ} (i : Fin (m + 1 - 1))
    (p : Fin (m - 1)) (hi : i.val = p.val + 1) (r : ℕ) (k l : Fin (m + 1) → ℕ) :
    repTensorRungE q n i r k l =
      fundStrandId q n (k 0) (l 0) ⊗ₘ
        repTensorRungE q n p r (fun j ↦ k j.succ) (fun j ↦ l j.succ) := by
  cases m with
  | zero => exact p.elim0
  | succ m =>
    obtain ⟨i, hi'⟩ := i
    obtain rfl : i = p.val + 1 := hi
    exact repTensorRungE_tail n hi' r k l

/-- The reassociation `phiTensorIso` intertwines the identity-or-zero morphism on the first block
with the identity-or-zero morphism on the concatenation. -/
theorem fundTensorId_whiskerRight_comp_phiTensorIso (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k k' : GlWeight m₁) (c : GlWeight m₂),
      fundTensorId q n (weightLabel n k) (weightLabel n k') ▷ phiObj K q m₂ n c ≫
          (phiTensorIso q n k' c).hom =
        (phiTensorIso q n k c).hom ≫
          fundTensorId q n (weightLabel n (glPrepend k c)) (weightLabel n (glPrepend k' c))
  | 0, _, k, k', c => by
    obtain rfl : k = k' := Subsingleton.elim _ _
    rw [fundTensorId_self, fundTensorId_self, id_whiskerRight, Category.id_comp,
      Category.comp_id]
  | m₁ + 1, m₂, k, k', c =>
    (congrArg (· ▷ phiObj K q m₂ n c ≫ (phiTensorIso q n k' c).hom)
      (fundTensorId_succ n (weightLabel n k) (weightLabel n k'))).trans <|
    (tensorHom_whiskerRight_comp_reassoc _ _ _ _ _
      (fundTensorId_whiskerRight_comp_phiTensorIso n (fun j ↦ k j.succ)
        (fun j ↦ k' j.succ) c)).trans <|
    congrArg ((phiTensorIso q n k c).hom ≫ ·)
      (fundTensorId_succ n (weightLabel n (glPrepend (m₁ := m₁ + 1) k c))
        (weightLabel n (glPrepend (m₁ := m₁ + 1) k' c))).symm

/-- The case of `repTensorRungF_whiskerRight_comp_phiTensorIso` of a rung between the first two
strands. -/
private theorem repTensorRungF_head_whiskerRight_comp_phiTensorIso (n : ℕ)
    {m m₂ : ℕ} (hi : 0 < m + 2 - 1) (hi' : 0 < m₂ + (m + 2) - 1) (r : ℕ)
    (k k' : GlWeight (m + 2)) (c : GlWeight m₂) :
    repTensorRungF q n ⟨0, hi⟩ r (weightLabel n k) (weightLabel n k') ▷ phiObj K q m₂ n c ≫
        (phiTensorIso q n k' c).hom =
      (phiTensorIso q n k c).hom ≫
        repTensorRungF q n ⟨0, hi'⟩ r (weightLabel n (glPrepend k c))
          (weightLabel n (glPrepend k' c)) := by
  rw [repTensorRungF_head n _ r (weightLabel n k) (weightLabel n k'),
    phiTensorIso_succ_succ_hom n k' c, phiTensorIso_succ_succ_hom n k c]
  have hR : repTensorRungF q n ⟨0, hi'⟩ r (weightLabel n (glPrepend k c))
        (weightLabel n (glPrepend k' c)) =
      (α_ _ _ _).inv ≫
        (qExtRungF q n r (weightLabel n k 0) (weightLabel n k 1) (weightLabel n k' 0)
            (weightLabel n k' 1) ⊗ₘ
          fundTensorId q n (weightLabel n (glPrepend (fun j ↦ k j.succ.succ) c))
            (weightLabel n (glPrepend (fun j ↦ k' j.succ.succ) c))) ≫ (α_ _ _ _).hom :=
    repTensorRungF_head n hi' r (weightLabel n (glPrepend (m₁ := m + 2) k c))
      (weightLabel n (glPrepend (m₁ := m + 2) k' c))
  rw [hR]
  exact head_whiskerRight_comp_reassoc
    (qExtRungF q n r (weightLabel n k 0) (weightLabel n k 1) (weightLabel n k' 0)
      (weightLabel n k' 1)) _ _ _ _
    (fundTensorId_whiskerRight_comp_phiTensorIso n (fun j ↦ k j.succ.succ)
      (fun j ↦ k' j.succ.succ) c)

/-- A rung $F^{(r)}$ on the first block of a concatenation of weights: the reassociation
`phiTensorIso` intertwines the rung at position $p$ on $\Phi(\underline{k})$, tensored with the
identity of $\Phi(\underline{c})$, with the rung at position $p$ on
$\Phi(\underline{k}\,\underline{c})$. -/
theorem repTensorRungF_whiskerRight_comp_phiTensorIso (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (p : Fin (m₁ - 1)) (i : Fin (m₂ + m₁ - 1)) (_ : i.val = p.val) (r : ℕ)
      (k k' : GlWeight m₁) (c : GlWeight m₂),
      repTensorRungF q n p r (weightLabel n k) (weightLabel n k') ▷ phiObj K q m₂ n c ≫
          (phiTensorIso q n k' c).hom =
        (phiTensorIso q n k c).hom ≫
          repTensorRungF q n i r (weightLabel n (glPrepend k c))
            (weightLabel n (glPrepend k' c))
  | 0, _, p, _, _, _, _, _, _ => p.elim0
  | 1, _, p, _, _, _, _, _, _ => p.elim0
  | m + 2, m₂, ⟨0, h0⟩, i, hi, r, k, k', c => by
    obtain ⟨i, hi'⟩ := i
    obtain rfl : i = 0 := hi
    exact repTensorRungF_head_whiskerRight_comp_phiTensorIso n h0 hi' r k k' c
  | m + 2, m₂, ⟨p + 1, hp⟩, i, hi, r, k, k', c => by
    rw [repTensorRungF_tail n hp r (weightLabel n k) (weightLabel n k'),
      phiTensorIso_succ_hom n k' c, phiTensorIso_succ_hom n k c]
    exact (tensorHom_whiskerRight_comp_reassoc _ _ _ _ _
      (repTensorRungF_whiskerRight_comp_phiTensorIso n (⟨p, by omega⟩ : Fin (m + 1 - 1))
        ⟨p, by omega⟩ rfl r (fun j ↦ k j.succ) (fun j ↦ k' j.succ) c)).trans <|
    congrArg (_ ≫ ·)
      (repTensorRungF_cons n i (⟨p, by omega⟩ : Fin (m₂ + (m + 1) - 1)) hi r
        (weightLabel n (glPrepend (m₁ := m + 2) k c))
        (weightLabel n (glPrepend (m₁ := m + 2) k' c))).symm

/-- The case of `repTensorRungE_whiskerRight_comp_phiTensorIso` of a rung between the first two
strands. -/
private theorem repTensorRungE_head_whiskerRight_comp_phiTensorIso (n : ℕ)
    {m m₂ : ℕ} (hi : 0 < m + 2 - 1) (hi' : 0 < m₂ + (m + 2) - 1) (r : ℕ)
    (k k' : GlWeight (m + 2)) (c : GlWeight m₂) :
    repTensorRungE q n ⟨0, hi⟩ r (weightLabel n k) (weightLabel n k') ▷ phiObj K q m₂ n c ≫
        (phiTensorIso q n k' c).hom =
      (phiTensorIso q n k c).hom ≫
        repTensorRungE q n ⟨0, hi'⟩ r (weightLabel n (glPrepend k c))
          (weightLabel n (glPrepend k' c)) := by
  rw [repTensorRungE_head n _ r (weightLabel n k) (weightLabel n k'),
    phiTensorIso_succ_succ_hom n k' c, phiTensorIso_succ_succ_hom n k c]
  have hR : repTensorRungE q n ⟨0, hi'⟩ r (weightLabel n (glPrepend k c))
        (weightLabel n (glPrepend k' c)) =
      (α_ _ _ _).inv ≫
        (qExtRungE q n r (weightLabel n k 0) (weightLabel n k 1) (weightLabel n k' 0)
            (weightLabel n k' 1) ⊗ₘ
          fundTensorId q n (weightLabel n (glPrepend (fun j ↦ k j.succ.succ) c))
            (weightLabel n (glPrepend (fun j ↦ k' j.succ.succ) c))) ≫ (α_ _ _ _).hom :=
    repTensorRungE_head n hi' r (weightLabel n (glPrepend (m₁ := m + 2) k c))
      (weightLabel n (glPrepend (m₁ := m + 2) k' c))
  rw [hR]
  exact head_whiskerRight_comp_reassoc
    (qExtRungE q n r (weightLabel n k 0) (weightLabel n k 1) (weightLabel n k' 0)
      (weightLabel n k' 1)) _ _ _ _
    (fundTensorId_whiskerRight_comp_phiTensorIso n (fun j ↦ k j.succ.succ)
      (fun j ↦ k' j.succ.succ) c)

/-- A rung $E^{(r)}$ on the first block of a concatenation of weights: the reassociation
`phiTensorIso` intertwines the rung at position $p$ on $\Phi(\underline{k})$, tensored with the
identity of $\Phi(\underline{c})$, with the rung at position $p$ on
$\Phi(\underline{k}\,\underline{c})$. -/
theorem repTensorRungE_whiskerRight_comp_phiTensorIso (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (p : Fin (m₁ - 1)) (i : Fin (m₂ + m₁ - 1)) (_ : i.val = p.val) (r : ℕ)
      (k k' : GlWeight m₁) (c : GlWeight m₂),
      repTensorRungE q n p r (weightLabel n k) (weightLabel n k') ▷ phiObj K q m₂ n c ≫
          (phiTensorIso q n k' c).hom =
        (phiTensorIso q n k c).hom ≫
          repTensorRungE q n i r (weightLabel n (glPrepend k c))
            (weightLabel n (glPrepend k' c))
  | 0, _, p, _, _, _, _, _, _ => p.elim0
  | 1, _, p, _, _, _, _, _, _ => p.elim0
  | m + 2, m₂, ⟨0, h0⟩, i, hi, r, k, k', c => by
    obtain ⟨i, hi'⟩ := i
    obtain rfl : i = 0 := hi
    exact repTensorRungE_head_whiskerRight_comp_phiTensorIso n h0 hi' r k k' c
  | m + 2, m₂, ⟨p + 1, hp⟩, i, hi, r, k, k', c => by
    rw [repTensorRungE_tail n hp r (weightLabel n k) (weightLabel n k'),
      phiTensorIso_succ_hom n k' c, phiTensorIso_succ_hom n k c]
    exact (tensorHom_whiskerRight_comp_reassoc _ _ _ _ _
      (repTensorRungE_whiskerRight_comp_phiTensorIso n (⟨p, by omega⟩ : Fin (m + 1 - 1))
        ⟨p, by omega⟩ rfl r (fun j ↦ k j.succ) (fun j ↦ k' j.succ) c)).trans <|
    congrArg (_ ≫ ·)
      (repTensorRungE_cons n i (⟨p, by omega⟩ : Fin (m₂ + (m + 1) - 1)) hi r
        (weightLabel n (glPrepend (m₁ := m + 2) k c))
        (weightLabel n (glPrepend (m₁ := m + 2) k' c))).symm

/-- A rung $F^{(r)}$ on the second block of a concatenation of weights: the reassociation
`phiTensorIso` intertwines the identity of $\Phi(\underline{k})$ tensored with the rung at
position $p$ on $\Phi(\underline{l})$ with the rung at position $m_1 + p$ on
$\Phi(\underline{k}\,\underline{l})$. -/
theorem whiskerLeft_repTensorRungF_comp_phiTensorIso (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (p : Fin (m₂ - 1)) (i : Fin (m₂ + m₁ - 1))
      (_ : i.val = m₁ + p.val) (r : ℕ) (l l' : GlWeight m₂),
      phiObj K q m₁ n k ◁ repTensorRungF q n p r (weightLabel n l) (weightLabel n l') ≫
          (phiTensorIso q n k l').hom =
        (phiTensorIso q n k l).hom ≫
          repTensorRungF q n i r (weightLabel n (glPrepend k l))
            (weightLabel n (glPrepend k l'))
  | 0, _, _, p, i, hi, r, l, l' => by
    obtain rfl : i = p := Fin.ext (hi.trans (Nat.zero_add _))
    exact leftUnitor_naturality _
  | m₁ + 1, m₂, k, p, i, hi, r, l, l' => by
    have hR : repTensorRungF q n i r (weightLabel n (glPrepend k l))
          (weightLabel n (glPrepend k l')) =
        fundObj K q n (strandLabel n (k 0)) ◁
          repTensorRungF q n (⟨m₁ + p.val, by omega⟩ : Fin (m₂ + m₁ - 1)) r
            (weightLabel n (glPrepend (fun j ↦ k j.succ) l))
            (weightLabel n (glPrepend (fun j ↦ k j.succ) l')) :=
      (repTensorRungF_cons n i (⟨m₁ + p.val, by omega⟩ : Fin (m₂ + m₁ - 1))
        (hi.trans (by omega : m₁ + 1 + p.val = m₁ + p.val + 1)) r
        (weightLabel n (glPrepend (m₁ := m₁ + 1) k l))
        (weightLabel n (glPrepend (m₁ := m₁ + 1) k l'))).trans <|
      (congrArg (· ⊗ₘ _) (fundStrandId_self n (strandLabel n (k 0)))).trans
        (id_tensorHom _ _)
    rw [hR, phiTensorIso_succ_hom n k l', phiTensorIso_succ_hom n k l]
    exact whiskerLeft_comp_reassoc _ _ _ _
      (whiskerLeft_repTensorRungF_comp_phiTensorIso n (fun j ↦ k j.succ) p
        ⟨m₁ + p.val, by omega⟩ rfl r l l')

/-- A rung $E^{(r)}$ on the second block of a concatenation of weights: the reassociation
`phiTensorIso` intertwines the identity of $\Phi(\underline{k})$ tensored with the rung at
position $p$ on $\Phi(\underline{l})$ with the rung at position $m_1 + p$ on
$\Phi(\underline{k}\,\underline{l})$. -/
theorem whiskerLeft_repTensorRungE_comp_phiTensorIso (n : ℕ) :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (p : Fin (m₂ - 1)) (i : Fin (m₂ + m₁ - 1))
      (_ : i.val = m₁ + p.val) (r : ℕ) (l l' : GlWeight m₂),
      phiObj K q m₁ n k ◁ repTensorRungE q n p r (weightLabel n l) (weightLabel n l') ≫
          (phiTensorIso q n k l').hom =
        (phiTensorIso q n k l).hom ≫
          repTensorRungE q n i r (weightLabel n (glPrepend k l))
            (weightLabel n (glPrepend k l'))
  | 0, _, _, p, i, hi, r, l, l' => by
    obtain rfl : i = p := Fin.ext (hi.trans (Nat.zero_add _))
    exact leftUnitor_naturality _
  | m₁ + 1, m₂, k, p, i, hi, r, l, l' => by
    have hR : repTensorRungE q n i r (weightLabel n (glPrepend k l))
          (weightLabel n (glPrepend k l')) =
        fundObj K q n (strandLabel n (k 0)) ◁
          repTensorRungE q n (⟨m₁ + p.val, by omega⟩ : Fin (m₂ + m₁ - 1)) r
            (weightLabel n (glPrepend (fun j ↦ k j.succ) l))
            (weightLabel n (glPrepend (fun j ↦ k j.succ) l')) :=
      (repTensorRungE_cons n i (⟨m₁ + p.val, by omega⟩ : Fin (m₂ + m₁ - 1))
        (hi.trans (by omega : m₁ + 1 + p.val = m₁ + p.val + 1)) r
        (weightLabel n (glPrepend (m₁ := m₁ + 1) k l))
        (weightLabel n (glPrepend (m₁ := m₁ + 1) k l'))).trans <|
      (congrArg (· ⊗ₘ _) (fundStrandId_self n (strandLabel n (k 0)))).trans
        (id_tensorHom _ _)
    rw [hR, phiTensorIso_succ_hom n k l', phiTensorIso_succ_hom n k l]
    exact whiskerLeft_comp_reassoc _ _ _ _
      (whiskerLeft_repTensorRungE_comp_phiTensorIso n (fun j ↦ k j.succ) p
        ⟨m₁ + p.val, by omega⟩ rfl r l l')

/-! ### Associativity and unitality of `phiTensorIso` -/

/-- The identification $\Phi((\underline{k}\,\underline{l})\,\underline{r}) \cong
\Phi(\underline{k}\,(\underline{l}\,\underline{r}))$ of the tensor products of fundamental
representations labelled by the two bracketings of a concatenation of three weights, which have
the same entries. -/
abbrev phiObjAssocIso (q : K) (n : ℕ) {m₁ m₂ m₃ : ℕ} (k : GlWeight m₁)
    (l : GlWeight m₂) (r : GlWeight m₃) :
    phiObj K q (m₃ + (m₂ + m₁)) n (glPrepend (glPrepend k l) r) ≅
      phiObj K q (m₃ + m₂ + m₁) n (glPrepend k (glPrepend l r)) :=
  fundTensorCastIso q n (Nat.add_assoc m₃ m₂ m₁).symm _ _ fun j ↦
    congrArg (strandLabel n) (congrFun (glPrepend_assoc_cast k l r) j)

/-- The identification $\Phi(\underline{k}\,\emptyset) \cong \Phi(\underline{k})$ of the tensor
products of fundamental representations labelled by a weight and by its concatenation with the
empty weight, which have the same entries. -/
abbrev phiObjZeroRightIso (q : K) (n : ℕ) {m : ℕ} (k : GlWeight m) (c : GlWeight 0) :
    phiObj K q (0 + m) n (glPrepend k c) ≅ phiObj K q m n k :=
  fundTensorCastIso q n (Nat.zero_add m) _ _ fun j ↦
    congrArg (strandLabel n) (glPrepend_apply_lt k c j (by omega))

/-- Associativity of the reassociation `phiTensorIso`: the two ways of merging
$\Phi(\underline{k}) \otimes \Phi(\underline{l}) \otimes \Phi(\underline{r})$ into
$\Phi(\underline{k}\,\underline{l}\,\underline{r})$ agree. -/
theorem phiTensorIso_assoc (n : ℕ) :
    ∀ {m₁ m₂ m₃ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂) (r : GlWeight m₃),
      (phiTensorIso q n k l).hom ▷ phiObj K q m₃ n r ≫
          (phiTensorIso q n (glPrepend k l) r).hom ≫ (phiObjAssocIso q n k l r).hom =
        (α_ (phiObj K q m₁ n k) (phiObj K q m₂ n l) (phiObj K q m₃ n r)).hom ≫
          phiObj K q m₁ n k ◁ (phiTensorIso q n l r).hom ≫
          (phiTensorIso q n k (glPrepend l r)).hom
  | 0, _, _, k, l, r => by
    have e : (phiObjAssocIso q n k l r).hom = 𝟙 _ :=
      congrArg Iso.hom (fundTensorCastIso_refl n _ _)
    rw [e]
    exact leftUnitor_whiskerRight_comp_reassoc (phiTensorIso q n l r).hom
  | m₁ + 1, _, _, k, l, r => by
    have h : (phiObjAssocIso q n k l r).hom =
        fundObj K q n (strandLabel n (k 0)) ◁
          (phiObjAssocIso q n (fun j ↦ k j.succ) l r).hom :=
      (fundTensorCastIso_succ_hom n _ _ _ _).trans <|
        (congrArg (· ⊗ₘ _) (fundStrandId_self n (strandLabel n (k 0)))).trans
          (id_tensorHom _ _)
    rw [h]
    exact reassoc_assoc_step _ _ _ _ _ (phiTensorIso_assoc n (fun j ↦ k j.succ) l r)

/-- Right unitality of the reassociation `phiTensorIso`: merging $\Phi(\underline{k})$ with
$\Phi(\emptyset)$ is the right unitor. -/
theorem phiTensorIso_zero_right (n : ℕ) :
    ∀ {m : ℕ} (k : GlWeight m) (c : GlWeight 0),
      (phiTensorIso q n k c).hom ≫ (phiObjZeroRightIso q n k c).hom =
        (ρ_ (phiObj K q m n k)).hom
  | 0, k, c => by
    obtain rfl : c = k := Subsingleton.elim _ _
    have e : (phiObjZeroRightIso q n c c).hom = 𝟙 _ :=
      congrArg Iso.hom (fundTensorCastIso_refl n _ _)
    rw [e]
    exact (Category.comp_id _).trans unitors_equal
  | m + 1, k, c => by
    have h : (phiObjZeroRightIso q n k c).hom =
        fundObj K q n (strandLabel n (k 0)) ◁
          (phiObjZeroRightIso q n (fun j ↦ k j.succ) c).hom :=
      (fundTensorCastIso_succ_hom n _ _ _ _).trans <|
        (congrArg (· ⊗ₘ _) (fundStrandId_self n (strandLabel n (k 0)))).trans
          (id_tensorHom _ _)
    rw [h]
    exact (Category.assoc _ _ _).trans <|
      (congrArg ((α_ _ _ _).hom ≫ ·) <|
        (whiskerLeft_comp _ _ _).symm.trans <|
          congrArg (fundObj K q n (strandLabel n (k 0)) ◁ ·)
            (phiTensorIso_zero_right n (fun j ↦ k j.succ) c)).trans
      (rightUnitor_tensor_hom _ _).symm

end PhiTensor

/-! ### Naturality of `phiTensorIso` with respect to whiskering

The four lemmas on generators below are the only place where this file uses the formulas
`phiTruncFunctor_map_divE` and `phiTruncFunctor_map_divF` for $\Phi_m^n$ on generators. -/

section PhiTruncWhisker

variable {K : Type u} [Field K]

private theorem phiTruncFunctor_map_whiskerRight_divE {q : K}
    (hq : IsGenericQuantumParameter q) {m₁ m₂ n : ℕ} (l : GlWeight m₂) (p : Fin (m₁ - 1))
    (k k' : GlWeight m₁) :
    (phiTruncFunctor hq m₁ n).map (divE p 1 k k') ▷ phiObj K q m₂ n l ≫
        (phiTensorIso q n k' l).hom =
      (phiTensorIso q n k l).hom ≫
        (phiTruncFunctor hq (m₂ + m₁) n).map
          ((dotTruncWhiskerRight q n l).map (divE p 1 k k')) := by
  rw [dotTruncWhiskerRight_map_divE]
  exact (congrArg (· ▷ phiObj K q m₂ n l ≫ _)
      (phiTruncFunctor_map_divE hq p 1 k k')).trans <|
    (repTensorRungF_whiskerRight_comp_phiTensorIso n p _ rfl 1 k k' l).trans
      (congrArg (_ ≫ ·)
        (phiTruncFunctor_map_divE hq ⟨p.val, by omega⟩ 1 (glPrepend k l) (glPrepend k' l)).symm)

private theorem phiTruncFunctor_map_whiskerRight_divF {q : K}
    (hq : IsGenericQuantumParameter q) {m₁ m₂ n : ℕ} (l : GlWeight m₂) (p : Fin (m₁ - 1))
    (k k' : GlWeight m₁) :
    (phiTruncFunctor hq m₁ n).map (divF p 1 k k') ▷ phiObj K q m₂ n l ≫
        (phiTensorIso q n k' l).hom =
      (phiTensorIso q n k l).hom ≫
        (phiTruncFunctor hq (m₂ + m₁) n).map
          ((dotTruncWhiskerRight q n l).map (divF p 1 k k')) := by
  rw [dotTruncWhiskerRight_map_divF]
  exact (congrArg (· ▷ phiObj K q m₂ n l ≫ _)
      (phiTruncFunctor_map_divF hq p 1 k k')).trans <|
    (repTensorRungE_whiskerRight_comp_phiTensorIso n p _ rfl 1 k k' l).trans
      (congrArg (_ ≫ ·)
        (phiTruncFunctor_map_divF hq ⟨p.val, by omega⟩ 1 (glPrepend k l) (glPrepend k' l)).symm)

private theorem phiTruncFunctor_map_whiskerLeft_divE {q : K}
    (hq : IsGenericQuantumParameter q) {m₁ m₂ n : ℕ} (k : GlWeight m₁) (p : Fin (m₂ - 1))
    (l l' : GlWeight m₂) :
    phiObj K q m₁ n k ◁ (phiTruncFunctor hq m₂ n).map (divE p 1 l l') ≫
        (phiTensorIso q n k l').hom =
      (phiTensorIso q n k l).hom ≫
        (phiTruncFunctor hq (m₂ + m₁) n).map
          ((dotTruncWhiskerLeft q n k).map (divE p 1 l l')) := by
  rw [dotTruncWhiskerLeft_map_divE]
  exact (congrArg (phiObj K q m₁ n k ◁ · ≫ _)
      (phiTruncFunctor_map_divE hq p 1 l l')).trans <|
    (whiskerLeft_repTensorRungF_comp_phiTensorIso n k p _ rfl 1 l l').trans
      (congrArg (_ ≫ ·)
        (phiTruncFunctor_map_divE hq ⟨m₁ + p.val, by omega⟩ 1
          (glPrepend k l) (glPrepend k l')).symm)

private theorem phiTruncFunctor_map_whiskerLeft_divF {q : K}
    (hq : IsGenericQuantumParameter q) {m₁ m₂ n : ℕ} (k : GlWeight m₁) (p : Fin (m₂ - 1))
    (l l' : GlWeight m₂) :
    phiObj K q m₁ n k ◁ (phiTruncFunctor hq m₂ n).map (divF p 1 l l') ≫
        (phiTensorIso q n k l').hom =
      (phiTensorIso q n k l).hom ≫
        (phiTruncFunctor hq (m₂ + m₁) n).map
          ((dotTruncWhiskerLeft q n k).map (divF p 1 l l')) := by
  rw [dotTruncWhiskerLeft_map_divF]
  exact (congrArg (phiObj K q m₁ n k ◁ · ≫ _)
      (phiTruncFunctor_map_divF hq p 1 l l')).trans <|
    (whiskerLeft_repTensorRungE_comp_phiTensorIso n k p _ rfl 1 l l').trans
      (congrArg (_ ≫ ·)
        (phiTruncFunctor_map_divF hq ⟨m₁ + p.val, by omega⟩ 1
          (glPrepend k l) (glPrepend k l')).symm)

/-- The reassociation `phiTensorIso` is natural in its first argument: $\Phi$ intertwines right
whiskering by $\underline{l}$ in $\dot{U}^n(\mathfrak{gl}_\bullet)$ with tensoring on the right
by $\Phi(\underline{l})$. -/
theorem phiTruncFunctor_map_whiskerRight {q : K} (hq : IsGenericQuantumParameter q)
    {m₁ m₂ n : ℕ} (l : GlWeight m₂) {X Y : DotUqGlTrunc K q m₁ n} (f : X ⟶ Y) :
    (phiTruncFunctor hq m₁ n).map f ▷ phiObj K q m₂ n l ≫
        (phiTensorIso q n (dotTruncWeight Y) l).hom =
      (phiTensorIso q n (dotTruncWeight X) l).hom ≫
        (phiTruncFunctor hq (m₂ + m₁) n).map ((dotTruncWhiskerRight q n l).map f) :=
  dotTrunc_naturality_of_generators hq
    (phiTruncFunctor hq m₁ n ⋙ tensorRight (phiObj K q m₂ n l))
    (dotTruncWhiskerRight q n l ⋙ phiTruncFunctor hq (m₂ + m₁) n)
    (fun X ↦ (phiTensorIso q n (dotTruncWeight X) l).hom)
    (phiTruncFunctor_map_whiskerRight_divE hq l) (phiTruncFunctor_map_whiskerRight_divF hq l) f

/-- The reassociation `phiTensorIso` is natural in its second argument: $\Phi$ intertwines left
whiskering by $\underline{k}$ in $\dot{U}^n(\mathfrak{gl}_\bullet)$ with tensoring on the left
by $\Phi(\underline{k})$. -/
theorem phiTruncFunctor_map_whiskerLeft {q : K} (hq : IsGenericQuantumParameter q)
    {m₁ m₂ n : ℕ} (k : GlWeight m₁) {X Y : DotUqGlTrunc K q m₂ n} (g : X ⟶ Y) :
    phiObj K q m₁ n k ◁ (phiTruncFunctor hq m₂ n).map g ≫
        (phiTensorIso q n k (dotTruncWeight Y)).hom =
      (phiTensorIso q n k (dotTruncWeight X)).hom ≫
        (phiTruncFunctor hq (m₂ + m₁) n).map ((dotTruncWhiskerLeft q n k).map g) :=
  dotTrunc_naturality_of_generators hq
    (phiTruncFunctor hq m₂ n ⋙ tensorLeft (phiObj K q m₁ n k))
    (dotTruncWhiskerLeft q n k ⋙ phiTruncFunctor hq (m₂ + m₁) n)
    (fun X ↦ (phiTensorIso q n k (dotTruncWeight X)).hom)
    (phiTruncFunctor_map_whiskerLeft_divE hq k) (phiTruncFunctor_map_whiskerLeft_divF hq k) g

end PhiTruncWhisker

end Papers.arxiv_1210_6437
