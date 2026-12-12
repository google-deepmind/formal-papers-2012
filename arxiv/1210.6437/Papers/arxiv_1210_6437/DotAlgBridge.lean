/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgForward
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Equivalence Between Ring and Categorical Finite-Weight Algebras

Constructs the backward functor `DotUqGlSubQuot K q m P ⥤ BlockCat K u S` and proves the universal
$K$-algebra isomorphism
`dotAlgRingEquivDotAlgOfFinset : DotAlgRing K u S ≃ₐ[K] DotAlgOfFinset K (u : K) P S`,
deducing:

1. `dotAlgTruncEquivDotAlgQuot`:
   $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K \cong \dot{\mathcal{A}}(\mathfrak{gl}_m)/I_{\lambda(K)}$
   for $0 \le K \le m n$ (`arXiv:1210.6437v4`, §4.4).
2. `finiteDimensional_dotAlgQuot` and `finiteDimensional_dotAlgTrunc`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section BlockBridge

/-- Helper category whose morphisms `k ⟶ l` are elements of `DotAlgRing K u S` supported in
`1_l * A * 1_k` (and `0` outside `S`), used to lift `DotUqGlSubQuot K q m P` to `DotAlgRing`. -/
private structure BlockCat (K : Type u) [Field K] (u : Kˣ) {m : ℕ}
    (S : Finset (GlWeight m)) where
  weight : GlWeight m

private structure BlockHom {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (X Y : BlockCat K u S) where
  val : DotAlgRing K u S
  prop : (if h : X.weight ∈ S ∧ Y.weight ∈ S then
    DotAlgRing.idemp u ⟨Y.weight, h.right⟩ * val * DotAlgRing.idemp u ⟨X.weight, h.left⟩
    else 0) = val

private theorem blockHom_ext {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} {f g : BlockHom X Y}
    (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

private theorem blockHom_eq_of_mem {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (f : BlockHom X Y)
    (h : X.weight ∈ S ∧ Y.weight ∈ S) :
    DotAlgRing.idemp u ⟨Y.weight, h.right⟩ * f.val *
      DotAlgRing.idemp u ⟨X.weight, h.left⟩ = f.val := by
  have hp := f.prop
  rw [dite_eq_left_of_eq_true (eq_true h)] at hp
  exact hp

private theorem blockHom_left_idemp {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (f : BlockHom X Y)
    (h : X.weight ∈ S ∧ Y.weight ∈ S) :
    DotAlgRing.idemp u ⟨Y.weight, h.right⟩ * f.val = f.val := by
  conv_lhs => rw [← blockHom_eq_of_mem f h]
  rw [← mul_assoc, ← mul_assoc, DotAlgRing.idemp_mul]; simp only [↓reduceIte]
  exact blockHom_eq_of_mem f h

private theorem blockHom_right_idemp {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (f : BlockHom X Y)
    (h : X.weight ∈ S ∧ Y.weight ∈ S) :
    f.val * DotAlgRing.idemp u ⟨X.weight, h.left⟩ = f.val := by
  conv_lhs => rw [← blockHom_eq_of_mem f h]
  rw [mul_assoc, DotAlgRing.idemp_mul]; simp only [↓reduceIte]
  exact blockHom_eq_of_mem f h

private theorem blockHom_eq_zero_of_not_mem {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (f : BlockHom X Y)
    (h : ¬ (X.weight ∈ S ∧ Y.weight ∈ S)) : f.val = 0 := by
  have hp := f.prop
  rw [dite_eq_right_of_eq_false (eq_false h)] at hp
  exact hp.symm

private def blockHomMk {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (a : DotAlgRing K u S) :
    BlockHom X Y where
  val := if h : X.weight ∈ S ∧ Y.weight ∈ S then
    DotAlgRing.idemp u ⟨Y.weight, h.right⟩ * a * DotAlgRing.idemp u ⟨X.weight, h.left⟩ else 0
  prop := by
    split_ifs with h
    · rw [← mul_assoc, ← mul_assoc, DotAlgRing.idemp_mul]; simp only [↓reduceIte]
      rw [mul_assoc, mul_assoc, mul_assoc, DotAlgRing.idemp_mul]
      simp only [↓reduceIte, ← mul_assoc]
    · rfl

private instance instCategoryBlockCat (K : Type u) [Field K] (u : Kˣ) {m : ℕ}
    (S : Finset (GlWeight m)) : Category.{u} (BlockCat K u S) where
  Hom X Y := BlockHom X Y
  id X :=
    { val := if h : X.weight ∈ S then DotAlgRing.idemp u ⟨X.weight, h⟩ else 0
      prop := by
        by_cases hx : X.weight ∈ S
        · simp only [hx, and_self, ↓reduceDIte, DotAlgRing.idemp_mul, ↓reduceIte]
        · simp only [hx, and_self, ↓reduceDIte] }
  comp {X Y Z} f g :=
    { val := g.val * f.val
      prop := by
        by_cases hxz : X.weight ∈ S ∧ Z.weight ∈ S
        · rw [dite_eq_left_of_eq_true (eq_true hxz)]
          by_cases hy : Y.weight ∈ S
          · rw [← mul_assoc, blockHom_left_idemp g ⟨hy, hxz.right⟩,
              mul_assoc, blockHom_right_idemp f ⟨hxz.left, hy⟩]
          · rw [blockHom_eq_zero_of_not_mem f (fun h ↦ hy h.right), mul_zero, mul_zero, zero_mul]
        · rw [dite_eq_right_of_eq_false (eq_false hxz)]
          symm
          by_cases hx : X.weight ∈ S
          · exact mul_eq_zero_of_left
              (blockHom_eq_zero_of_not_mem g (fun h ↦ hxz ⟨hx, h.right⟩)) _
          · exact mul_eq_zero_of_right _
              (blockHom_eq_zero_of_not_mem f (fun h ↦ hx h.left)) }
  id_comp {X Y} f := blockHom_ext <| by
    dsimp only
    by_cases hxy : X.weight ∈ S ∧ Y.weight ∈ S
    · simp only [hxy.left, ↓reduceDIte, blockHom_right_idemp f hxy]
    · rw [blockHom_eq_zero_of_not_mem f hxy, zero_mul]
  comp_id {X Y} f := blockHom_ext <| by
    dsimp only
    by_cases hxy : X.weight ∈ S ∧ Y.weight ∈ S
    · simp only [hxy.right, ↓reduceDIte, blockHom_left_idemp f hxy]
    · rw [blockHom_eq_zero_of_not_mem f hxy, mul_zero]
  assoc f g h := blockHom_ext <| by
    dsimp only
    rw [mul_assoc]

private instance instPreadditiveBlockCat (K : Type u) [Field K] (u : Kˣ) {m : ℕ}
    (S : Finset (GlWeight m)) : Preadditive (BlockCat K u S) where
  homGroup X Y :=
    { zero := ⟨0, by split_ifs <;> simp⟩
      add f g := ⟨f.val + g.val, by
        split_ifs with h
        · rw [mul_add, add_mul, blockHom_eq_of_mem f h, blockHom_eq_of_mem g h]
        · rw [blockHom_eq_zero_of_not_mem f h, blockHom_eq_zero_of_not_mem g h, add_zero]⟩
      neg f := ⟨-f.val, by
        split_ifs with h
        · rw [mul_neg, neg_mul, blockHom_eq_of_mem f h]
        · rw [blockHom_eq_zero_of_not_mem f h, neg_zero]⟩
      sub f g := ⟨f.val - g.val, by
        split_ifs with h
        · rw [mul_sub, sub_mul, blockHom_eq_of_mem f h, blockHom_eq_of_mem g h]
        · rw [blockHom_eq_zero_of_not_mem f h, blockHom_eq_zero_of_not_mem g h, sub_self]⟩
      nsmul n f := ⟨n • f.val, by
        split_ifs with h
        · rw [mul_smul_comm, smul_mul_assoc, blockHom_eq_of_mem f h]
        · rw [blockHom_eq_zero_of_not_mem f h, nsmul_zero]⟩
      zsmul n f := ⟨n • f.val, by
        split_ifs with h
        · rw [mul_smul_comm, smul_mul_assoc, blockHom_eq_of_mem f h]
        · rw [blockHom_eq_zero_of_not_mem f h, zsmul_zero]⟩
      add_assoc f g h := blockHom_ext (add_assoc _ _ _)
      zero_add f := blockHom_ext (zero_add _)
      add_zero f := blockHom_ext (add_zero _)
      nsmul_zero f := blockHom_ext (zero_nsmul _)
      nsmul_succ n f := blockHom_ext (succ_nsmul _ _)
      zsmul_zero' f := blockHom_ext (zero_zsmul _)
      zsmul_succ' n f := blockHom_ext (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' n f := blockHom_ext (SubNegMonoid.zsmul_neg' _ _)
      neg_add_cancel f := blockHom_ext (neg_add_cancel _)
      add_comm f g := blockHom_ext (add_comm _ _)
      sub_eq_add_neg f g := blockHom_ext (sub_eq_add_neg _ _) }
  add_comp _ _ _ f₁ f₂ g := blockHom_ext (mul_add g.val f₁.val f₂.val)
  comp_add _ _ _ f g₁ g₂ := blockHom_ext (add_mul g₁.val g₂.val f.val)

private instance instLinearBlockCat (K : Type u) [Field K] (u : Kˣ) {m : ℕ}
    (S : Finset (GlWeight m)) : Linear K (BlockCat K u S) where
  homModule X Y :=
    { smul c f := ⟨c • f.val, by
        split_ifs with h
        · rw [mul_smul_comm, smul_mul_assoc, blockHom_eq_of_mem f h]
        · rw [blockHom_eq_zero_of_not_mem f h, smul_zero]⟩
      one_smul f := blockHom_ext (one_smul K _)
      mul_smul c₁ c₂ f := blockHom_ext (mul_smul c₁ c₂ _)
      smul_zero c := blockHom_ext (smul_zero c)
      smul_add c f g := blockHom_ext (smul_add c _ _)
      add_smul c₁ c₂ f := blockHom_ext (add_smul c₁ c₂ _)
      zero_smul f := blockHom_ext (zero_smul K _) }
  smul_comp _ _ _ c f g := blockHom_ext (mul_smul_comm c g.val f.val)
  comp_smul _ _ _ f c g := blockHom_ext (smul_mul_assoc c g.val f.val)

private theorem blockHom_comp_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y Z : BlockCat K u S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    BlockHom.val (f ≫ g) = g.val * f.val := rfl

private theorem blockHom_zero_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} :
    BlockHom.val (0 : X ⟶ Y) = 0 := rfl

private theorem blockHom_add_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (f g : X ⟶ Y) :
    BlockHom.val (f + g) = f.val + g.val := rfl

private theorem blockHom_sub_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (f g : X ⟶ Y) :
    BlockHom.val (f - g) = f.val - g.val := rfl

private theorem blockHom_smul_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (c : K) (f : X ⟶ Y) :
    BlockHom.val (c • f) = c • f.val := rfl

private theorem blockHom_id_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (X : BlockCat K u S) :
    BlockHom.val (𝟙 X) = if hm : X.weight ∈ S then DotAlgRing.idemp u ⟨X.weight, hm⟩ else 0 := rfl

private theorem blockHom_sum_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⟶ Y)) :
    (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).val + ·) ih

private theorem blockHom_eqToHom_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {X Y : BlockCat K u S} (h : X = Y) :
    BlockHom.val (eqToHom h) =
      if hm : X.weight ∈ S then DotAlgRing.idemp u ⟨X.weight, hm⟩ else 0 := by
  subst h; rfl

private theorem mul_idemp_shiftE {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (x : DotAlgRing K u S) (i : Fin (m - 1)) (r : ℕ) (ν : S) :
    (if h : ν.val + r • simpleRoot i ∈ S then
        x * DotAlgRing.idemp u ⟨ν.val + r • simpleRoot i, h⟩ else 0) *
      (dotAlgEDiv i r * DotAlgRing.idemp u ν) =
    x * dotAlgEDiv i r * DotAlgRing.idemp u ν := by
  by_cases h : ν.val + r • simpleRoot i ∈ S
  · have hE : dotAlgEDiv (u := u) (S := S) i r * DotAlgRing.idemp u ν =
        DotAlgRing.idemp u ⟨ν.val + r • simpleRoot i, h⟩ * dotAlgEDiv i r := by
      rw [dotAlgEDiv_mul_idemp, dite_eq_left_of_eq_true (eq_true h)]
    rw [dite_eq_left_of_eq_true (eq_true h), hE, mul_assoc x,
      ← mul_assoc (DotAlgRing.idemp u _), DotAlgRing.idemp_mul]
    simp only [↓reduceIte, ← hE, mul_assoc]
  · have hE : dotAlgEDiv (u := u) (S := S) i r * DotAlgRing.idemp u ν = 0 := by
      rw [dotAlgEDiv_mul_idemp, dite_eq_right_of_eq_false (eq_false h)]
    rw [dite_eq_right_of_eq_false (eq_false h), zero_mul, mul_assoc, hE, mul_zero]

private theorem mul_idemp_shiftF {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (x : DotAlgRing K u S) (i : Fin (m - 1)) (r : ℕ) (ν : S) :
    (if h : ν.val - r • simpleRoot i ∈ S then
        x * DotAlgRing.idemp u ⟨ν.val - r • simpleRoot i, h⟩ else 0) *
      (dotAlgFDiv i r * DotAlgRing.idemp u ν) =
    x * dotAlgFDiv i r * DotAlgRing.idemp u ν := by
  by_cases h : ν.val - r • simpleRoot i ∈ S
  · have hF : dotAlgFDiv (u := u) (S := S) i r * DotAlgRing.idemp u ν =
        DotAlgRing.idemp u ⟨ν.val - r • simpleRoot i, h⟩ * dotAlgFDiv i r := by
      rw [dotAlgFDiv_mul_idemp, dite_eq_left_of_eq_true (eq_true h)]
    rw [dite_eq_left_of_eq_true (eq_true h), hF, mul_assoc x,
      ← mul_assoc (DotAlgRing.idemp u _), DotAlgRing.idemp_mul]
    simp only [↓reduceIte, ← hF, mul_assoc]
  · have hF : dotAlgFDiv (u := u) (S := S) i r * DotAlgRing.idemp u ν = 0 := by
      rw [dotAlgFDiv_mul_idemp, dite_eq_right_of_eq_false (eq_false h)]
    rw [dite_eq_right_of_eq_false (eq_false h), zero_mul, mul_assoc, hF, mul_zero]

private theorem idemp_shiftE {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (ν : S) :
    (if h : ν.val + r • simpleRoot i ∈ S then
        DotAlgRing.idemp u ⟨ν.val + r • simpleRoot i, h⟩ else 0) *
      (dotAlgEDiv i r * DotAlgRing.idemp u ν) =
    dotAlgEDiv i r * DotAlgRing.idemp u ν := by
  simpa only [one_mul] using mul_idemp_shiftE (1 : DotAlgRing K u S) i r ν

private theorem idemp_shiftF {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (ν : S) :
    (if h : ν.val - r • simpleRoot i ∈ S then
        DotAlgRing.idemp u ⟨ν.val - r • simpleRoot i, h⟩ else 0) *
      (dotAlgFDiv i r * DotAlgRing.idemp u ν) =
    dotAlgFDiv i r * DotAlgRing.idemp u ν := by
  simpa only [one_mul] using mul_idemp_shiftF (1 : DotAlgRing K u S) i r ν

private theorem mul_idemp_shiftE_shiftE {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (x : DotAlgRing K u S)
    (a b : Fin (m - 1)) (ra rb : ℕ) (ν : S) :
    (if h : ν.val + rb • simpleRoot b + ra • simpleRoot a ∈ S then
        x * DotAlgRing.idemp u ⟨ν.val + rb • simpleRoot b + ra • simpleRoot a, h⟩ else 0) *
      ((if h : ν.val + rb • simpleRoot b ∈ S then
          dotAlgEDiv (u := u) (S := S) a ra * DotAlgRing.idemp u ⟨ν.val + rb • simpleRoot b, h⟩
        else 0) * (dotAlgEDiv b rb * DotAlgRing.idemp u ν)) =
    x * dotAlgEDiv a ra * dotAlgEDiv b rb * DotAlgRing.idemp u ν := by
  by_cases h1 : ν.val + rb • simpleRoot b ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true h1), ← mul_assoc,
      mul_idemp_shiftE x a ra ⟨ν.val + rb • simpleRoot b, h1⟩]
    have := mul_idemp_shiftE (x * dotAlgEDiv a ra) b rb ν
    rw [dite_eq_left_of_eq_true (eq_true h1)] at this
    exact this
  · rw [dite_eq_right_of_eq_false (eq_false h1), zero_mul, mul_zero]
    have hE : dotAlgEDiv (u := u) (S := S) b rb * DotAlgRing.idemp u ν = 0 := by
      rw [dotAlgEDiv_mul_idemp, dite_eq_right_of_eq_false (eq_false h1)]
    rw [mul_assoc, hE, mul_zero]

private theorem mul_idemp_shiftF_shiftF {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (x : DotAlgRing K u S)
    (a b : Fin (m - 1)) (ra rb : ℕ) (ν : S) :
    (if h : ν.val - rb • simpleRoot b - ra • simpleRoot a ∈ S then
        x * DotAlgRing.idemp u ⟨ν.val - rb • simpleRoot b - ra • simpleRoot a, h⟩ else 0) *
      ((if h : ν.val - rb • simpleRoot b ∈ S then
          dotAlgFDiv (u := u) (S := S) a ra * DotAlgRing.idemp u ⟨ν.val - rb • simpleRoot b, h⟩
        else 0) * (dotAlgFDiv b rb * DotAlgRing.idemp u ν)) =
    x * dotAlgFDiv a ra * dotAlgFDiv b rb * DotAlgRing.idemp u ν := by
  by_cases h1 : ν.val - rb • simpleRoot b ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true h1), ← mul_assoc,
      mul_idemp_shiftF x a ra ⟨ν.val - rb • simpleRoot b, h1⟩]
    have := mul_idemp_shiftF (x * dotAlgFDiv a ra) b rb ν
    rw [dite_eq_left_of_eq_true (eq_true h1)] at this
    exact this
  · rw [dite_eq_right_of_eq_false (eq_false h1), zero_mul, mul_zero]
    have hF : dotAlgFDiv (u := u) (S := S) b rb * DotAlgRing.idemp u ν = 0 := by
      rw [dotAlgFDiv_mul_idemp, dite_eq_right_of_eq_false (eq_false h1)]
    rw [mul_assoc, hF, mul_zero]

private theorem mul_idemp_shiftF_shiftE {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (x : DotAlgRing K u S)
    (a b : Fin (m - 1)) (ra rb : ℕ) (ν : S) :
    (if h : ν.val + rb • simpleRoot b - ra • simpleRoot a ∈ S then
        x * DotAlgRing.idemp u ⟨ν.val + rb • simpleRoot b - ra • simpleRoot a, h⟩ else 0) *
      ((if h : ν.val + rb • simpleRoot b ∈ S then
          dotAlgFDiv (u := u) (S := S) a ra * DotAlgRing.idemp u ⟨ν.val + rb • simpleRoot b, h⟩
        else 0) * (dotAlgEDiv b rb * DotAlgRing.idemp u ν)) =
    x * dotAlgFDiv a ra * dotAlgEDiv b rb * DotAlgRing.idemp u ν := by
  by_cases h1 : ν.val + rb • simpleRoot b ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true h1), ← mul_assoc,
      mul_idemp_shiftF x a ra ⟨ν.val + rb • simpleRoot b, h1⟩]
    have := mul_idemp_shiftE (x * dotAlgFDiv a ra) b rb ν
    rw [dite_eq_left_of_eq_true (eq_true h1)] at this
    exact this
  · rw [dite_eq_right_of_eq_false (eq_false h1), zero_mul, mul_zero]
    have hE : dotAlgEDiv (u := u) (S := S) b rb * DotAlgRing.idemp u ν = 0 := by
      rw [dotAlgEDiv_mul_idemp, dite_eq_right_of_eq_false (eq_false h1)]
    rw [mul_assoc, hE, mul_zero]

private def blockLiftData {K : Type u} [Field K] (u : Kˣ) {m : ℕ}
    (S : Finset (GlWeight m)) : FreeDotUqGl.LiftData K m (BlockCat K u S) where
  obj := BlockCat.mk
  mapE := fun i r _ ↦ blockHomMk (dotAlgEDiv (u := u) (S := S) i r)
  mapF := fun i r _ ↦ blockHomMk (dotAlgFDiv (u := u) (S := S) i r)

private theorem blockLift_eqToHom_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {k l : GlWeight m}
    (h : (FreeDotUqGl.lift (blockLiftData (K := K) u S)).obj (FreeDotUqGl.ofWeight k) =
      (FreeDotUqGl.lift (blockLiftData (K := K) u S)).obj (FreeDotUqGl.ofWeight l)) :
    BlockHom.val (eqToHom h) = if hm : k ∈ S then DotAlgRing.idemp u ⟨k, hm⟩ else 0 :=
  blockHom_eqToHom_val h

private theorem blockLift_mapE_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    ((FreeDotUqGl.lift (blockLiftData (K := K) u S)).map (FreeDotUqGl.eDiv i r k)).val =
      if hk : k ∈ S then dotAlgEDiv (u := u) (S := S) i r * DotAlgRing.idemp u ⟨k, hk⟩
      else 0 := by
  rw [FreeDotUqGl.lift_map_eDiv]
  dsimp only [blockLiftData, blockHomMk]
  by_cases hk : k ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true hk)]
    by_cases hk' : k + r • simpleRoot i ∈ S
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hk, hk'⟩), dotAlgEDiv_mul_idemp_both]
    · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hk' h.right), dotAlgEDiv_mul_idemp,
        dite_eq_right_of_eq_false (eq_false hk')]
  · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hk h.left),
      dite_eq_right_of_eq_false (eq_false hk)]

private theorem blockLift_mapF_val {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    ((FreeDotUqGl.lift (blockLiftData (K := K) u S)).map (FreeDotUqGl.fDiv i r k)).val =
      if hk : k ∈ S then dotAlgFDiv (u := u) (S := S) i r * DotAlgRing.idemp u ⟨k, hk⟩
      else 0 := by
  rw [FreeDotUqGl.lift_map_fDiv]
  dsimp only [blockLiftData, blockHomMk]
  by_cases hk : k ∈ S
  · rw [dite_eq_left_of_eq_true (eq_true hk)]
    by_cases hk' : k - r • simpleRoot i ∈ S
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hk, hk'⟩), dotAlgFDiv_mul_idemp_both]
    · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hk' h.right), dotAlgFDiv_mul_idemp,
        dite_eq_right_of_eq_false (eq_false hk')]
  · rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hk h.left),
      dite_eq_right_of_eq_false (eq_false hk)]

private theorem blockCat_rel_zero {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} (S : Finset (GlWeight m))
    {X Y : FreeDotUqGl K m} {f : X ⟶ Y} (hrel : DotRelPred K (u : K) m f) :
    (FreeDotUqGl.lift (blockLiftData (K := K) u S)).map f = 0 := by
  apply blockHom_ext
  rw [blockHom_zero_val (K := K)]
  cases hrel with
  | eDiv_zero i k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_comp, blockHom_comp_val,
      CategoryTheory.Functor.map_id, blockHom_id_val, eqToHom_map, blockLift_eqToHom_val,
      blockLift_mapE_val]
    dsimp only [FreeDotUqGl.lift, FreeDotUqGl.ofWeight, blockLiftData]
    by_cases hk : k ∈ S
    · simp only [hk, zero_smul, add_zero, ↓reduceDIte, dotAlgEDiv_zero, one_mul,
        DotAlgRing.idemp_mul, ↓reduceIte, sub_self]
    · simp [hk]
  | fDiv_zero i k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_comp, blockHom_comp_val,
      CategoryTheory.Functor.map_id, blockHom_id_val, eqToHom_map, blockLift_eqToHom_val,
      blockLift_mapF_val]
    dsimp only [FreeDotUqGl.lift, FreeDotUqGl.ofWeight, blockLiftData]
    by_cases hk : k ∈ S
    · simp only [hk, zero_smul, sub_zero, ↓reduceDIte, dotAlgFDiv_zero, one_mul,
        DotAlgRing.idemp_mul, ↓reduceIte, sub_self]
    · simp [hk]
  | rel_switch i r s k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_comp, blockHom_comp_val,
      blockLift_mapE_val, blockLift_mapF_val, Functor.map_sum, blockHom_sum_val]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]
      rw [mul_idemp_shiftF (dotAlgEDiv i r) i s ⟨k, hk⟩, dotAlgEDiv_mul_dotAlgFDiv hq i r s ⟨k, hk⟩]
      apply sub_eq_zero.mpr
      apply Finset.sum_congr rfl; intro t ht
      have htr : t ≤ r ∧ t ≤ s := by have := Finset.mem_range.mp ht; omega
      rw [dite_eq_left_of_eq_true (eq_true htr)]
      simp only [Functor.map_smul, blockHom_smul_val, Functor.map_comp,
        blockHom_comp_val, eqToHom_map, blockLift_eqToHom_val, blockLift_mapF_val,
        blockLift_mapE_val, hk, ↓reduceDIte]
      congr 1
      have hterm := mul_idemp_shiftF_shiftE (1 : DotAlgRing K u S) i i (s - t) (r - t) ⟨k, hk⟩
      simp only [one_mul] at hterm
      rw [mul_assoc _ _ (dotAlgEDiv i (r - t) * _), hterm]
    · simp only [hk, ↓reduceDIte, mul_zero, zero_sub, neg_eq_zero]
      apply Finset.sum_eq_zero; intro t ht
      have htr : t ≤ r ∧ t ≤ s := by have := Finset.mem_range.mp ht; omega
      rw [dite_eq_left_of_eq_true (eq_true htr)]
      simp only [Functor.map_smul, blockHom_smul_val, Functor.map_comp,
        blockHom_comp_val, blockLift_mapE_val, hk, ↓reduceDIte, mul_zero, smul_zero]
  | @rel_comm_EF i j hij r s k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_comp, blockHom_comp_val,
      Functor.map_comp, Functor.map_comp, blockHom_comp_val, blockHom_comp_val, eqToHom_map,
      blockLift_eqToHom_val, blockLift_mapE_val, blockLift_mapF_val, blockLift_mapF_val,
      blockLift_mapE_val]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]
      have h2 := mul_idemp_shiftF_shiftE (1 : DotAlgRing K u S) j i s r ⟨k, hk⟩
      simp only [one_mul] at h2
      rw [mul_idemp_shiftF (dotAlgEDiv i r) j s ⟨k, hk⟩, mul_assoc (if h : _ ∈ S then _ else 0),
        h2, dotAlgEDiv_comm_dotAlgFDiv hij r s, sub_self]
    · simp [hk]
  | @rel_serre_E i j hadj k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_add, blockHom_add_val]
    simp only [Functor.map_comp, blockHom_comp_val, eqToHom_map, blockLift_eqToHom_val,
      blockLift_mapE_val]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]
      have h1 : dotAlgEDiv (u := u) (S := S) i 1 = DotAlgRing.genE u i :=
        dotAlgEDiv_one hq.sub_inv_ne_zero i
      have h1j : dotAlgEDiv (u := u) (S := S) j 1 = DotAlgRing.genE u j :=
        dotAlgEDiv_one hq.sub_inv_ne_zero j
      have h2eq := qInt_two_eq u hq.sub_inv_ne_zero
      have hq2 : (u : K) + ((u⁻¹ : Kˣ) : K) ≠ 0 := by
        rw [← h2eq]; exact quantumInteger_ne_zero hq (by omega)
      have h2 : ((u : K) + ((u⁻¹ : Kˣ) : K)) • dotAlgEDiv (u := u) (S := S) i 2 =
          DotAlgRing.genE u i * DotAlgRing.genE u i := by
        rw [← h2eq, show (2 : ℤ) = ((1 + 1 : ℕ) : ℤ) by rfl, ← dotAlgEDiv_succ hq i 1, h1]
      have htr := mul_idemp_shiftE_shiftE (dotAlgEDiv (u := u) (S := S) i 1) j i 1 1 ⟨k, hk⟩
      have hp1 := mul_idemp_shiftE_shiftE (1 : DotAlgRing K u S) i j 2 1 ⟨k, hk⟩
      have hp2 := mul_idemp_shiftE_shiftE (1 : DotAlgRing K u S) j i 1 2 ⟨k, hk⟩
      simp only [one_mul] at hp1 hp2
      rw [mul_assoc (if h : k + 1 • simpleRoot i + 1 • simpleRoot j ∈ S then _ else 0), htr,
        mul_assoc _ _ (dotAlgEDiv j 1 * _), hp1,
        mul_assoc _ _ (dotAlgEDiv i 2 * _), hp2]
      apply smul_right_injective _ hq2
      dsimp only
      have hterm1 : ((u : K) + ((u⁻¹ : Kˣ) : K)) •
          (dotAlgEDiv (u := u) (S := S) i 2 * dotAlgEDiv j 1 * DotAlgRing.idemp u ⟨k, hk⟩) =
          DotAlgRing.genE u i * DotAlgRing.genE u i * DotAlgRing.genE u j *
            DotAlgRing.idemp u ⟨k, hk⟩ := by
        rw [← smul_mul_assoc, ← smul_mul_assoc, h2, h1j]
      have hterm2 : ((u : K) + ((u⁻¹ : Kˣ) : K)) •
          (dotAlgEDiv (u := u) (S := S) j 1 * dotAlgEDiv i 2 * DotAlgRing.idemp u ⟨k, hk⟩) =
          DotAlgRing.genE u j * DotAlgRing.genE u i * DotAlgRing.genE u i *
            DotAlgRing.idemp u ⟨k, hk⟩ := by
        rw [← smul_mul_assoc, ← mul_smul_comm, h2, h1j]; simp only [mul_assoc]
      rw [smul_zero, smul_sub, smul_add, hterm1, hterm2, ← add_mul, DotAlgRing.serre_e hadj,
        h1, h1j, smul_mul_assoc, sub_self]
    · simp [hk]
  | @rel_serre_F i j hadj k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_add, blockHom_add_val]
    simp only [Functor.map_comp, blockHom_comp_val, eqToHom_map, blockLift_eqToHom_val,
      blockLift_mapF_val]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]
      have h1 : dotAlgFDiv (u := u) (S := S) i 1 = DotAlgRing.genF u i :=
        dotAlgFDiv_one hq.sub_inv_ne_zero i
      have h1j : dotAlgFDiv (u := u) (S := S) j 1 = DotAlgRing.genF u j :=
        dotAlgFDiv_one hq.sub_inv_ne_zero j
      have h2eq := qInt_two_eq u hq.sub_inv_ne_zero
      have hq2 : (u : K) + ((u⁻¹ : Kˣ) : K) ≠ 0 := by
        rw [← h2eq]; exact quantumInteger_ne_zero hq (by omega)
      have h2 : ((u : K) + ((u⁻¹ : Kˣ) : K)) • dotAlgFDiv (u := u) (S := S) i 2 =
          DotAlgRing.genF u i * DotAlgRing.genF u i := by
        rw [← h2eq, show (2 : ℤ) = ((1 + 1 : ℕ) : ℤ) by rfl, ← dotAlgFDiv_succ_right hq i 1, h1]
      have htr := mul_idemp_shiftF_shiftF (dotAlgFDiv (u := u) (S := S) i 1) j i 1 1 ⟨k, hk⟩
      have hp1 := mul_idemp_shiftF_shiftF (1 : DotAlgRing K u S) i j 2 1 ⟨k, hk⟩
      have hp2 := mul_idemp_shiftF_shiftF (1 : DotAlgRing K u S) j i 1 2 ⟨k, hk⟩
      simp only [one_mul] at hp1 hp2
      rw [mul_assoc (if h : k - 1 • simpleRoot i - 1 • simpleRoot j ∈ S then _ else 0), htr,
        mul_assoc _ _ (dotAlgFDiv j 1 * _), hp1,
        mul_assoc _ _ (dotAlgFDiv i 2 * _), hp2]
      apply smul_right_injective _ hq2
      dsimp only
      have hterm1 : ((u : K) + ((u⁻¹ : Kˣ) : K)) •
          (dotAlgFDiv (u := u) (S := S) i 2 * dotAlgFDiv j 1 * DotAlgRing.idemp u ⟨k, hk⟩) =
          DotAlgRing.genF u i * DotAlgRing.genF u i * DotAlgRing.genF u j *
            DotAlgRing.idemp u ⟨k, hk⟩ := by
        rw [← smul_mul_assoc, ← smul_mul_assoc, h2, h1j]
      have hterm2 : ((u : K) + ((u⁻¹ : Kˣ) : K)) •
          (dotAlgFDiv (u := u) (S := S) j 1 * dotAlgFDiv i 2 * DotAlgRing.idemp u ⟨k, hk⟩) =
          DotAlgRing.genF u j * DotAlgRing.genF u i * DotAlgRing.genF u i *
            DotAlgRing.idemp u ⟨k, hk⟩ := by
        rw [← smul_mul_assoc, ← mul_smul_comm, h2, h1j]; simp only [mul_assoc]
      rw [smul_zero, smul_sub, smul_add, hterm1, hterm2, ← add_mul, DotAlgRing.serre_f hadj,
        h1, h1j, smul_mul_assoc, sub_self]
    · simp [hk]
  | @rel_comm_E i j hfar r s k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_comp, blockHom_comp_val,
      Functor.map_comp, Functor.map_comp, blockHom_comp_val, blockHom_comp_val, eqToHom_map,
      blockLift_eqToHom_val, blockLift_mapE_val, blockLift_mapE_val, blockLift_mapE_val,
      blockLift_mapE_val]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]
      have h2 := mul_idemp_shiftE_shiftE (1 : DotAlgRing K u S) j i s r ⟨k, hk⟩
      simp only [one_mul] at h2
      rw [mul_idemp_shiftE (dotAlgEDiv i r) j s ⟨k, hk⟩, mul_assoc (if h : _ ∈ S then _ else 0),
        h2, dotAlgEDiv_comm hfar r s, sub_self]
    · simp [hk]
  | @rel_comm_F i j hfar r s k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_comp, blockHom_comp_val,
      Functor.map_comp, Functor.map_comp, blockHom_comp_val, blockHom_comp_val, eqToHom_map,
      blockLift_eqToHom_val, blockLift_mapF_val, blockLift_mapF_val, blockLift_mapF_val,
      blockLift_mapF_val]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]
      have h2 := mul_idemp_shiftF_shiftF (1 : DotAlgRing K u S) j i s r ⟨k, hk⟩
      simp only [one_mul] at h2
      rw [mul_idemp_shiftF (dotAlgFDiv i r) j s ⟨k, hk⟩, mul_assoc (if h : _ ∈ S then _ else 0),
        h2, dotAlgFDiv_comm hfar r s, sub_self]
    · simp [hk]
  | rel_div_E i r s k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_comp, blockHom_comp_val,
      Functor.map_smul, blockHom_smul_val, Functor.map_comp, blockHom_comp_val, eqToHom_map,
      blockLift_eqToHom_val, blockLift_mapE_val, blockLift_mapE_val, blockLift_mapE_val]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]
      rw [mul_idemp_shiftE (dotAlgEDiv i s) i r ⟨k, hk⟩, idemp_shiftE i (r + s) ⟨k, hk⟩,
        dotAlgEDiv_pow_mul hq i r s, smul_mul_assoc, sub_self]
    · simp [hk]
  | rel_div_F i r s k =>
    rw [Functor.map_sub, blockHom_sub_val, Functor.map_comp, blockHom_comp_val,
      Functor.map_smul, blockHom_smul_val, Functor.map_comp, blockHom_comp_val, eqToHom_map,
      blockLift_eqToHom_val, blockLift_mapF_val, blockLift_mapF_val, blockLift_mapF_val]
    by_cases hk : k ∈ S
    · simp only [hk, ↓reduceDIte]
      rw [mul_idemp_shiftF (dotAlgFDiv i s) i r ⟨k, hk⟩, idemp_shiftF i (r + s) ⟨k, hk⟩,
        dotAlgFDiv_pow_mul hq i r s, smul_mul_assoc, sub_self]
    · simp [hk]

/-- Universal $K$-algebra isomorphism `DotAlgRing K u S ≃ₐ[K] DotAlgOfFinset K (u : K) P S`
for any generic parameter `u` and finite weight block `S = {ν | P ν ∧ weightSum ν = c}`. -/
def dotAlgRingEquivDotAlgOfFinset {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) :
    DotAlgRing K u S ≃ₐ[K] DotAlgOfFinset K (u : K) P S := by
  let q : K := u
  let toCat := dotAlgToOfFinset hq P S c hS
  let Fdot : DotUqGl K q m ⥤ BlockCat K u S :=
    DotUqGl.lift (q := q) (blockLiftData (K := K) u S) (blockCat_rel_zero hq S)
  let Fsub : DotUqGlSubQuot K q m P ⥤ BlockCat K u S :=
    DotUqGlSubQuot.lift P Fdot fun k hk ↦ blockHom_ext <| by
      rw [CategoryTheory.Functor.map_id, blockHom_id_val, blockHom_zero_val]
      have hnotS : k ∉ S := fun h ↦ hk ((hS k).mp h).left
      -- Unfold `Fdot.obj (DotUqGl.ofWeight k)` to `⟨k⟩ : BlockCat K u S`.
      change (if hm : k ∈ S then DotAlgRing.idemp u ⟨k, hm⟩ else 0) = 0
      simp only [hnotS, ↓reduceDIte]
  let fromCat : DotAlgOfFinset K q P S → DotAlgRing K u S :=
    fun a ↦ ∑ l : S, ∑ k : S, (Fsub.map (a (l, k))).val
  have hleft : ∀ x : DotAlgRing K u S, fromCat (toCat x) = x := by
    have hfrom_add : ∀ a b, fromCat (a + b) = fromCat a + fromCat b := fun a b ↦ by
      simp only [fromCat, DotAlgOfFinset.add_apply, Functor.map_add, blockHom_add_val,
        Finset.sum_add_distrib]
    have hfrom_smul : ∀ (r : K) a, fromCat (r • a) = r • fromCat a := fun r a ↦ by
      simp only [fromCat, DotAlgOfFinset.smul_apply, Functor.map_smul, blockHom_smul_val,
        Finset.smul_sum]
    have hfrom_one : fromCat 1 = 1 := by
      simp only [fromCat, DotAlgOfFinset.one_apply]
      rw [← DotAlgRing.sum_idemp (u := u) (S := S)]
      apply Finset.sum_congr rfl; intro l _
      rw [Finset.sum_eq_single l]
      · simp only [↓reduceDIte, eqToHom_map, blockHom_eqToHom_val]
        -- Unfold `Fsub.obj (DotUqGlSubQuot.ofWeight l.val)` to `⟨l.val⟩ : BlockCat K u S`.
        change (if hm : l.val ∈ S then DotAlgRing.idemp u ⟨l.val, hm⟩ else 0) = _
        simp only [l.property, ↓reduceDIte]
      · intro k _ hne; simp only [hne.symm, ↓reduceDIte, Functor.map_zero, blockHom_zero_val]
      · simp
    have hfrom_mul : ∀ a b, fromCat (a * b) = fromCat a * fromCat b := fun a b ↦ by
      have hlhs : fromCat (a * b) =
          ∑ l : S, ∑ k : S, ∑ μ : S, (Fsub.map (a (l, μ))).val * (Fsub.map (b (μ, k))).val := by
        simp only [fromCat, DotAlgOfFinset.mul_apply, Functor.map_sum]
        apply Finset.sum_congr rfl; intro l _
        apply Finset.sum_congr rfl; intro k _
        rw [blockHom_sum_val]
        apply Finset.sum_congr rfl; intro μ _
        rw [Functor.map_comp, blockHom_comp_val]
      rw [hlhs]
      dsimp only [fromCat]
      rw [Finset.sum_mul]
      conv_rhs =>
        arg 2; ext l; rw [Finset.sum_mul]
        arg 2; ext μ; rw [Finset.mul_sum]
      calc ∑ l : S, ∑ k : S, ∑ μ : S, (Fsub.map (a (l, μ))).val * (Fsub.map (b (μ, k))).val
          = ∑ l : S, ∑ μ : S, ∑ k : S, (Fsub.map (a (l, μ))).val * (Fsub.map (b (μ, k))).val := by
              apply Finset.sum_congr rfl; intro l _; rw [Finset.sum_comm]
        _ = ∑ l : S, ∑ μ : S, ∑ l' : S,
            (Fsub.map (a (l, μ))).val * ∑ k : S, (Fsub.map (b (l', k))).val := by
              apply Finset.sum_congr rfl; intro l _
              apply Finset.sum_congr rfl; intro μ _
              symm
              rw [Finset.sum_eq_single μ]
              · rw [Finset.mul_sum]
              · intro l' _ hl'
                rw [Finset.mul_sum]
                apply Finset.sum_eq_zero; intro k _
                have ha := blockHom_eq_of_mem (Fsub.map (a (l, μ))) ⟨μ.property, l.property⟩
                have hb := blockHom_eq_of_mem (Fsub.map (b (l', k))) ⟨k.property, l'.property⟩
                -- Unfold `Fsub.obj` on `ofWeight` to `BlockCat.weight` in `ha`.
                change DotAlgRing.idemp u l * (Fsub.map (a (l, μ))).val * DotAlgRing.idemp u μ =
                  (Fsub.map (a (l, μ))).val at ha
                -- Unfold `Fsub.obj` on `ofWeight` to `BlockCat.weight` in `hb`.
                change DotAlgRing.idemp u l' * (Fsub.map (b (l', k))).val * DotAlgRing.idemp u k =
                  (Fsub.map (b (l', k))).val at hb
                rw [← ha, ← hb]
                calc DotAlgRing.idemp u l * (Fsub.map (a (l, μ))).val * DotAlgRing.idemp u μ *
                      (DotAlgRing.idemp u l' * (Fsub.map (b (l', k))).val * DotAlgRing.idemp u k)
                    = DotAlgRing.idemp u l * (Fsub.map (a (l, μ))).val *
                      (DotAlgRing.idemp u μ * DotAlgRing.idemp u l') *
                      (Fsub.map (b (l', k))).val * DotAlgRing.idemp u k := by simp only [mul_assoc]
                  _ = 0 := by rw [DotAlgRing.idemp_mul]; simp [hl'.symm]
              · simp
    let fromCatHom : DotAlgOfFinset K q P S →ₐ[K] DotAlgRing K u S :=
      { toFun := fromCat
        map_one' := hfrom_one
        map_mul' := hfrom_mul
        map_zero' := by simp [fromCat, blockHom_zero_val]
        map_add' := hfrom_add
        commutes' := fun r ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            hfrom_smul, hfrom_one] }
    intro x
    suffices h : fromCatHom.comp toCat = AlgHom.id K (DotAlgRing K u S) by
      exact congrArg (fun φ ↦ φ x) h
    have hcomp_mk : (fromCatHom.comp toCat).comp DotAlgRing.mkAlgHom = DotAlgRing.mkAlgHom := by
      apply FreeAlgebra.hom_ext; funext g
      cases g with
      | idemp ν =>
        -- Unfold `(fromCatHom.comp toCat).comp mkAlgHom` on `FreeAlgebra.ι _ (.idemp ν)`.
        change fromCat (toCat (DotAlgRing.idemp u ν)) = DotAlgRing.idemp u ν
        rw [dotAlgToOfFinset_idemp]
        simp only [fromCat, DotAlgOfFinset.idemp]
        rw [Finset.sum_eq_single ν]
        · rw [Finset.sum_eq_single ν]
          · simp only [and_self, ↓reduceDIte, eqToHom_map, blockHom_eqToHom_val]
            -- Unfold `Fsub.obj (DotUqGlSubQuot.ofWeight ν.val)` to `⟨ν.val⟩ : BlockCat K u S`.
            change (if hm : ν.val ∈ S then DotAlgRing.idemp u ⟨ν.val, hm⟩ else 0) = _
            simp only [ν.property, ↓reduceDIte]
          · intro k _ hk
            simp only [hk, and_false, ↓reduceDIte, Functor.map_zero, blockHom_zero_val]
          · simp
        · intro l _ hl; apply Finset.sum_eq_zero; intro k _
          simp only [hl, false_and, ↓reduceDIte, Functor.map_zero, blockHom_zero_val]
        · simp
      | genE i =>
        -- Unfold `(fromCatHom.comp toCat).comp mkAlgHom` on `FreeAlgebra.ι _ (.genE i)`.
        change fromCat (toCat (DotAlgRing.genE u i)) = DotAlgRing.genE u i
        rw [dotAlgToOfFinset_genE]
        simp only [fromCat, DotAlgOfFinset.eDivElem]
        rw [← mul_one (DotAlgRing.genE u i), ← DotAlgRing.sum_idemp (u := u) (S := S),
          Finset.mul_sum, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        by_cases hk' : k.val + 1 • simpleRoot i ∈ S
        · rw [Finset.sum_eq_single ⟨k.val + 1 • simpleRoot i, hk'⟩]
          · simp only [↓reduceDIte, Functor.map_comp, blockHom_comp_val, eqToHom_map,
              blockHom_eqToHom_val]
            -- Unfold `Fsub` on `ofWeight` and `eDiv` via `DotUqGlSubQuot.lift` / `DotUqGl.lift`.
            change (if hm : k.val + 1 • simpleRoot i ∈ S then
                DotAlgRing.idemp u ⟨k.val + 1 • simpleRoot i, hm⟩ else 0) *
              ((FreeDotUqGl.lift (blockLiftData (K := K) u S)).map
                (FreeDotUqGl.eDiv i 1 k.val)).val = _
            rw [blockLift_mapE_val]
            simp only [k.property, hk', ↓reduceDIte, ← mul_assoc]
            rw [dotAlgEDiv_mul_idemp_both (k := k.val) (hk := k.property) (hk' := hk'),
              dotAlgEDiv_one hq.sub_inv_ne_zero]
          · intro l _ hl
            have hne : l.val ≠ k.val + 1 • simpleRoot i := fun h ↦ hl (Subtype.ext h)
            simp only [hne, ↓reduceDIte, Functor.map_zero, blockHom_zero_val]
          · simp
        · rw [Finset.sum_eq_zero, DotAlgRing.e_mul_idemp]
          · have hk'' : k.val + simpleRoot i ∉ S := by simpa using hk'
            simp only [hk'', ↓reduceDIte]
          · intro l _
            have hne : l.val ≠ k.val + 1 • simpleRoot i := fun h ↦ hk' (h ▸ l.property)
            simp only [hne, ↓reduceDIte, Functor.map_zero, blockHom_zero_val]
      | genF i =>
        -- Unfold `(fromCatHom.comp toCat).comp mkAlgHom` on `FreeAlgebra.ι _ (.genF i)`.
        change fromCat (toCat (DotAlgRing.genF u i)) = DotAlgRing.genF u i
        rw [dotAlgToOfFinset_genF]
        simp only [fromCat, DotAlgOfFinset.fDivElem]
        rw [← mul_one (DotAlgRing.genF u i), ← DotAlgRing.sum_idemp (u := u) (S := S),
          Finset.mul_sum, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        by_cases hk' : k.val - 1 • simpleRoot i ∈ S
        · rw [Finset.sum_eq_single ⟨k.val - 1 • simpleRoot i, hk'⟩]
          · simp only [↓reduceDIte, Functor.map_comp, blockHom_comp_val, eqToHom_map,
              blockHom_eqToHom_val]
            -- Unfold `Fsub` on `ofWeight` and `fDiv` via `DotUqGlSubQuot.lift` / `DotUqGl.lift`.
            change (if hm : k.val - 1 • simpleRoot i ∈ S then
                DotAlgRing.idemp u ⟨k.val - 1 • simpleRoot i, hm⟩ else 0) *
              ((FreeDotUqGl.lift (blockLiftData (K := K) u S)).map
                (FreeDotUqGl.fDiv i 1 k.val)).val = _
            rw [blockLift_mapF_val]
            simp only [k.property, hk', ↓reduceDIte, ← mul_assoc]
            rw [dotAlgFDiv_mul_idemp_both (k := k.val) (hk := k.property) (hk' := hk'),
              dotAlgFDiv_one hq.sub_inv_ne_zero]
          · intro l _ hl
            have hne : l.val ≠ k.val - 1 • simpleRoot i := fun h ↦ hl (Subtype.ext h)
            simp only [hne, ↓reduceDIte, Functor.map_zero, blockHom_zero_val]
          · simp
        · rw [Finset.sum_eq_zero, DotAlgRing.f_mul_idemp]
          · have hk'' : k.val - simpleRoot i ∉ S := by simpa using hk'
            simp only [hk'', ↓reduceDIte]
          · intro l _
            have hne : l.val ≠ k.val - 1 • simpleRoot i := fun h ↦ hk' (h ▸ l.property)
            simp only [hne, ↓reduceDIte, Functor.map_zero, blockHom_zero_val]
    apply AlgHom.ext; intro y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (DotAlgRel (R := K) u S) y
    exact congrArg (fun φ ↦ φ z) hcomp_mk
  exact AlgEquiv.ofBijective toCat
    ⟨Function.LeftInverse.injective hleft, dotAlgToOfFinset_surjective hq P S c hS⟩

@[simp] theorem dotAlgRingEquivDotAlgOfFinset_apply {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) (x : DotAlgRing K u S) :
    dotAlgRingEquivDotAlgOfFinset hq P S c hS x = dotAlgToOfFinset hq P S c hS x := by
  rfl

/-- Canonical $K$-algebra isomorphism
$\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K \cong \dot{\mathcal{A}}(\mathfrak{gl}_m)/I_{\lambda(K)}$
for $0 \le K \le m n$ (`arXiv:1210.6437v4`, §4.4). -/
def dotAlgTruncEquivDotAlgQuot {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m n K_deg : ℕ}
    (hK : K_deg ≤ m * n) :
    DotAlgTrunc K (u : K) m n K_deg ≃ₐ[K]
      DotAlgQuot K (u : K) (maxWeight m n K_deg) :=
  let e1 : DotAlgRing K u (nBoundedSumFinset m n K_deg) ≃ₐ[K] DotAlgTrunc K (u : K) m n K_deg :=
    dotAlgRingEquivDotAlgOfFinset hq (IsNBounded n) (nBoundedSumFinset m n K_deg) (K_deg : ℤ)
      (fun _ ↦ mem_nBoundedSumFinset)
  let hS : nBoundedSumFinset m n K_deg = dominatedFinset (maxWeight m n K_deg) :=
    nBoundedSumFinset_eq_dominatedFinset hK
  let e2 : DotAlgRing K u (dominatedFinset (maxWeight m n K_deg)) ≃ₐ[K]
      DotAlgQuot K (u : K) (maxWeight m n K_deg) :=
    dotAlgRingEquivDotAlgOfFinset hq (Dominates (maxWeight m n K_deg))
      (dominatedFinset (maxWeight m n K_deg)) (K_deg : ℤ) (fun ν ↦ by
        rw [mem_dominatedFinset]
        exact ⟨fun h ↦ ⟨h, (weightSum_eq_of_dominates h).trans (weightSum_maxWeight hK)⟩,
          fun h ↦ h.left⟩)
  e1.symm.trans (by rw [hS]; exact e2)

/-- $\dot{\mathcal{A}}(\mathfrak{gl}_m)/I_\lambda$ is finite-dimensional over any field with
generic parameter `q`. -/
theorem finiteDimensional_dotAlgQuot {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} (lam : GlWeight m) :
    FiniteDimensional K (DotAlgQuot K (u : K) lam) := by
  have _ : Module.Finite K (DotAlgRing K u (dominatedFinset lam)) :=
    DotAlgRing.moduleFinite K u (dominatedFinset lam)
  let e := dotAlgRingEquivDotAlgOfFinset hq (Dominates lam) (dominatedFinset lam) (weightSum lam)
    (fun ν ↦ by
      rw [mem_dominatedFinset]
      exact ⟨fun h ↦ ⟨h, weightSum_eq_of_dominates h⟩, fun h ↦ h.left⟩)
  exact Module.Finite.equiv e.toLinearEquiv

/-- $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ is finite-dimensional over any field with
generic parameter `q`. -/
theorem finiteDimensional_dotAlgTrunc {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (m n K_deg : ℕ) :
    FiniteDimensional K (DotAlgTrunc K (u : K) m n K_deg) := by
  have _ : Module.Finite K (DotAlgRing K u (nBoundedSumFinset m n K_deg)) :=
    DotAlgRing.moduleFinite K u (nBoundedSumFinset m n K_deg)
  let e := dotAlgRingEquivDotAlgOfFinset hq (IsNBounded n) (nBoundedSumFinset m n K_deg) (K_deg : ℤ)
    (fun _ ↦ mem_nBoundedSumFinset)
  exact Module.Finite.equiv e.toLinearEquiv

end BlockBridge

end Papers.arxiv_1210_6437
