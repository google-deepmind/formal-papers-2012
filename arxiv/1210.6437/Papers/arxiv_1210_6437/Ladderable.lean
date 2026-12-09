/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderPadding

/-!
# Ladderable Morphisms and Closure Properties

Defines `IsLadderable K q n k l f` for morphisms
`f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l` in `Spider K q n`, meaning `f` is either
`0` or becomes a linear combination of ladders (`(ladderToSpider K q M n).map E`) after padding on
the left by `0`-strands and `n`-strands via `padIso`.

Proves closure of `IsLadderable` under `0`, scalar multiplication, negation, identity,
`IsLadderIso`, padding by `0`- and `n`-strands, addition, composition, and monoidal tensor product
(`whiskerRight` and `whiskerLeft`). Used in `Laddering.lean` to prove Theorem 5.3.1
(`thm:laddering`) of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`, §5.3).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section Laddering

variable {K : Type u} [Field K] {q : K}

/-! ### 1. Private categorical transport helpers -/

private theorem comp_assoc_sand {C : Type*} [Category* C] {A B D E F G : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (d : E ⟶ F) (e : F ⟶ G) :
    a ≫ (b ≫ c ≫ d) ≫ e = (a ≫ b) ≫ c ≫ (d ≫ e) := by
  simp only [Category.assoc]

private theorem comp_assoc_top {C : Type*} [Category* C] {A B D E F G H I : C}
    (s1 : A ⟶ B) (e1 : B ⟶ D) (w : D ⟶ E) (e2 : E ⟶ F) (e3 : F ⟶ G)
    (s2 : G ⟶ H) (e4 : H ⟶ I) {J : C} (e5 : I ⟶ J)
    (s1' : A ⟶ D) (w' : E ⟶ G) (s2' : G ⟶ J)
    (h1 : s1 ≫ e1 = s1') (h2 : e2 ≫ e3 = w') (h3 : s2 ≫ e4 ≫ e5 = s2') :
    (s1 ≫ (e1 ≫ w ≫ e2) ≫ (e3 ≫ s2 ≫ e4)) ≫ e5 = s1' ≫ (w ≫ w') ≫ s2' := by
  subst h1 h2 h3; simp only [Category.assoc]

private theorem eqToIso_hom_comp {C : Type*} [Category* C] {A B D : C}
    (h1 : A = B) (h2 : B = D) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom = (eqToIso (h1.trans h2)).hom := by
  subst h1 h2; simp

private theorem eqToIso_hom_comp_assoc {C : Type*} [Category* C] {A B D E : C}
    (h1 : A = B) (h2 : B = D) (f : D ⟶ E) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom ≫ f = (eqToIso (h1.trans h2)).hom ≫ f := by
  subst h1 h2; simp

private theorem eqToIso_inv_eq {C : Type*} [Category* C] {A B : C} (h : A = B) :
    (eqToIso h).inv = (eqToIso h.symm).hom := by
  subst h; simp

private theorem functor_map_eqToHom {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X Y : C} (h : X = Y) :
    F.map (eqToHom h) = (eqToIso (congrArg F.obj h)).hom := by
  subst h; simp

private theorem whiskerLeft_eqToIso_hom {C : Type*} [Category* C] [MonoidalCategory C]
    (X : C) {Y Z : C} (h : Y = Z) :
    X ◁ (eqToIso h).hom = (eqToIso (congrArg (X ⊗ ·) h)).hom := by
  subst h; simp

private theorem elimZeroIso_natural' {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    (Spider.strandObj K q n 0 .up ◁ f) ≫ (elimZeroIso K q n l).hom =
      (elimZeroIso K q n k).hom ≫ f := by
  have hgen : ∀ {Z A B : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n)) (g : A ⟶ B),
      (Z ◁ g) ≫ (((eqToIso hZ).hom ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) =
      (((eqToIso hZ).hom ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ≫ g := by
    intro Z A B hZ g; subst hZ
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    exact leftUnitor_naturality g
  exact hgen (Spider.strandObj_zero (K := K) (q := q) (n := n)) f

private theorem elimTopIso_natural' {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :
    (Spider.strandObj K q n n .up ◁ f) ≫ (elimTopIso K q n l).hom =
      (elimTopIso K q n k).hom ≫ f := by
  have hgen : ∀ {Z A B : Spider K q n} (hZ : Z = 𝟙_ (Spider K q n)) (g : A ⟶ B),
      (Z ◁ g) ≫ (((eqToIso hZ).hom ⊗ₘ 𝟙 B) ≫ (λ_ B).hom) =
      (((eqToIso hZ).hom ⊗ₘ 𝟙 A) ≫ (λ_ A).hom) ≫ g := by
    intro Z A B hZ g; subst hZ
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    exact leftUnitor_naturality g
  exact hgen (Spider.strandObj_top (K := K) (q := q) (n := n)) f

/-- Transport a ladder morphism along an equality of lengths `M₁ = M₂` and pointwise equalities of
source and target `ℕ`-tuples. -/
private theorem pad0n_eq_of_eq {n m a₁ a₂ b₁ b₂ : ℕ} (k : Fin m → ℕ)
    (ha : a₁ = a₂) (hb : b₁ = b₂) (i : Fin ((m + b₁) + a₁)) :
    pad0n n a₁ b₁ k i = pad0n n a₂ b₂ k ⟨i.1, by omega⟩ := by
  subst ha hb; rfl

theorem ladderToSpider_cast {n M₁ M₂ : ℕ} (hM : M₁ = M₂)
    {k₁ l₁ : Fin M₁ → ℕ} {k₂ l₂ : Fin M₂ → ℕ}
    (hk_eq : ∀ i : Fin M₁, k₁ i = k₂ ⟨i.1, hM ▸ i.2⟩)
    (hl_eq : ∀ i : Fin M₁, l₁ i = l₂ ⟨i.1, hM ▸ i.2⟩)
    {hk₁ : IsNBounded n (natToGlWeight k₁)} {hl₁ : IsNBounded n (natToGlWeight l₁)}
    (E : LadderCat.ofWeight (natToGlWeight k₁) hk₁ ⟶
      (LadderCat.ofWeight (natToGlWeight l₁) hl₁ : LadderCat K M₁ n)) :
    ∃ (hk₂ : IsNBounded n (natToGlWeight k₂)) (hl₂ : IsNBounded n (natToGlWeight l₂))
      (E' : LadderCat.ofWeight (natToGlWeight k₂) hk₂ ⟶
        (LadderCat.ofWeight (natToGlWeight l₂) hl₂ : LadderCat K M₂ n)),
      (ladderToSpider K q M₂ n).map E' =
        (eqToIso (spiderUpTensorCast hM k₁ k₂ hk_eq)).inv ≫
        (ladderToSpider K q M₁ n).map E ≫
        (eqToIso (spiderUpTensorCast hM l₁ l₂ hl_eq)).hom := by
  subst hM
  have hk' : k₁ = k₂ := funext hk_eq
  have hl' : l₁ = l₂ := funext hl_eq
  subst hk' hl'
  refine ⟨hk₁, hl₁, E, ?_⟩
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Transport a ladder morphism with general endpoints `X Y : LadderCat K M₁ n` along `M₁ = M₂`. -/
theorem ladderToSpider_cast_obj {n M₁ M₂ : ℕ} (hM : M₁ = M₂)
    {X Y : LadderCat K M₁ n} {k₂ l₂ : Fin M₂ → ℕ}
    (hk_eq : ∀ i : Fin M₁, (X.vertex.weight i).toNat = k₂ ⟨i.1, hM ▸ i.2⟩)
    (hl_eq : ∀ i : Fin M₁, (Y.vertex.weight i).toNat = l₂ ⟨i.1, hM ▸ i.2⟩)
    (E : X ⟶ Y) :
    ∃ (hk₂ : IsNBounded n (natToGlWeight k₂)) (hl₂ : IsNBounded n (natToGlWeight l₂))
      (E' : LadderCat.ofWeight (natToGlWeight k₂) hk₂ ⟶
        (LadderCat.ofWeight (natToGlWeight l₂) hl₂ : LadderCat K M₂ n)),
      (ladderToSpider K q M₂ n).map E' =
        (eqToIso ((ladderToSpider_obj_eq K (q := q) X).trans
          (spiderUpTensorCast hM (fun i ↦ (X.vertex.weight i).toNat) k₂ hk_eq))).inv ≫
        (ladderToSpider K q M₁ n).map E ≫
        (eqToIso ((ladderToSpider_obj_eq K (q := q) Y).trans
          (spiderUpTensorCast hM (fun i ↦ (Y.vertex.weight i).toNat) l₂ hl_eq))).hom := by
  subst hM
  have hXk : X.vertex.weight = natToGlWeight k₂ := by
    funext i
    have hnn : 0 ≤ X.vertex.weight i := (X.vertex.isNBounded i).1
    have h1 := hk_eq i
    exact (Int.toNat_of_nonneg hnn).symm.trans (congrArg (fun x : ℕ ↦ (x : ℤ)) h1)
  have hYl : Y.vertex.weight = natToGlWeight l₂ := by
    funext i
    have hnn : 0 ≤ Y.vertex.weight i := (Y.vertex.isNBounded i).1
    have h1 := hl_eq i
    exact (Int.toNat_of_nonneg hnn).symm.trans (congrArg (fun x : ℕ ↦ (x : ℤ)) h1)
  have hk₂ : IsNBounded n (natToGlWeight k₂) := hXk ▸ X.vertex.isNBounded
  have hl₂ : IsNBounded n (natToGlWeight l₂) := hYl ▸ Y.vertex.isNBounded
  have hXeq : X = LadderCat.ofWeight (natToGlWeight k₂) hk₂ := by
    cases X with
    | mk v =>
      cases v with
      | mk w hb =>
        dsimp only at hXk
        subst hXk; rfl
  have hYeq : Y = LadderCat.ofWeight (natToGlWeight l₂) hl₂ := by
    cases Y with
    | mk v =>
      cases v with
      | mk w hb =>
        dsimp only at hYl
        subst hYl; rfl
  subst hXeq hYeq
  refine ⟨hk₂, hl₂, E, ?_⟩
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### 2. `IsLadderable` predicate and closure properties -/

/-- A morphism `f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l` in `Spider K q n` is
*ladderable* if either `f = 0` or `f` can be padded on the left with `0`- and `n`-strands to
equal length and equal total weight so that the padded morphism lies in the image of
`ladderToSpider`. -/
@[expose]
def IsLadderable (K : Type u) [Field K] (q : K) (n : ℕ) {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) : Prop :=
  f = 0 ∨
  ∃ (a₁ b₁ a₂ b₂ : ℕ) (hM : (m₁ + b₁) + a₁ = (m₂ + b₂) + a₂),
    b₁ * n + ∑ i : Fin m₁, k i = b₂ * n + ∑ j : Fin m₂, l j ∧
    (n = 0 → b₁ = 0 ∧ b₂ = 0) ∧
    let k' := pad0n n a₁ b₁ k
    let l' : Fin ((m₁ + b₁) + a₁) → ℕ := fun i ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩
    ∃ (hk' : IsNBounded n (natToGlWeight k')) (hl' : IsNBounded n (natToGlWeight l'))
      (E : LadderCat.ofWeight (natToGlWeight k') hk' ⟶
        (LadderCat.ofWeight (natToGlWeight l') hl' : LadderCat K ((m₁ + b₁) + a₁) n)),
      f = (padIso K q n a₁ b₁ k).inv ≫
          (ladderToSpider K q ((m₁ + b₁) + a₁) n).map E ≫
          (eqToIso (spiderUpTensorCast hM l' (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n a₂ b₂ l).hom

theorem IsLadderable.zero {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ} :
    IsLadderable K q n k l (0 : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l) :=
  Or.inl rfl

theorem IsLadderable.smul {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (c : K) (hf : IsLadderable K q n k l f) :
    IsLadderable K q n k l (c • f) := by
  rcases hf with rfl | ⟨a₁, b₁, a₂, b₂, hM, hsum, hn0, hk', hl', E, hf⟩
  · exact Or.inl (smul_zero c)
  · refine Or.inr ⟨a₁, b₁, a₂, b₂, hM, hsum, hn0, hk', hl', c • E, ?_⟩
    have hmap : (ladderToSpider K q ((m₁ + b₁) + a₁) n).map (c • E) =
        c • (ladderToSpider K q ((m₁ + b₁) + a₁) n).map E :=
      (ladderToSpider K q ((m₁ + b₁) + a₁) n).map_smul c E
    have hgen : ∀ (M : spiderUpTensor K q n (pad0n n a₁ b₁ k) ⟶
        spiderUpTensor K q n (fun i : Fin ((m₁ + b₁) + a₁) ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)),
        c • ((padIso K q n a₁ b₁ k).inv ≫ M ≫
          (eqToIso (spiderUpTensorCast hM _ (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n a₂ b₂ l).hom) =
        (padIso K q n a₁ b₁ k).inv ≫ (c • M) ≫
          (eqToIso (spiderUpTensorCast hM _ (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n a₂ b₂ l).hom := fun M ↦ by
      rw [Linear.smul_comp, Linear.comp_smul]
    exact (congrArg (c • ·) hf).trans ((hgen _).trans (congrArg (fun x ↦
      (padIso K q n a₁ b₁ k).inv ≫ x ≫
      (eqToIso (spiderUpTensorCast hM _ (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
      (padIso K q n a₂ b₂ l).hom) hmap.symm))

theorem IsLadderable.neg {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) :
    IsLadderable K q n k l (-f) := by
  simpa using hf.smul (-1 : K)

private theorem padIso_zero_zero_hom {n m : ℕ} (k : Fin m → ℕ) :
    (padIso K q n 0 0 k).hom = 𝟙 (spiderUpTensor K q n k) :=
  Category.id_comp _

private theorem padIso_zero_zero_inv {n m : ℕ} (k : Fin m → ℕ) :
    (padIso K q n 0 0 k).inv = 𝟙 (spiderUpTensor K q n k) :=
  Category.id_comp _

theorem IsLadderable.id {n m : ℕ} {k : Fin m → ℕ} (hk : ∀ i, k i ≤ n) :
    IsLadderable K q n k k (𝟙 (spiderUpTensor K q n k)) := by
  refine Or.inr ⟨0, 0, 0, 0, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩,
    isNBounded_natToGlWeight hk, isNBounded_natToGlWeight hk, 𝟙 _, ?_⟩
  have hmap : (ladderToSpider K q ((m + 0) + 0) n).map
      (𝟙 (LadderCat.ofWeight (natToGlWeight (pad0n n 0 0 k)) (isNBounded_natToGlWeight hk))) =
      𝟙 (spiderUpTensor K q n k) :=
    (ladderToSpider K q ((m + 0) + 0) n).map_id _
  have hgen : ∀ (M : spiderUpTensor K q n k ⟶ spiderUpTensor K q n k),
      M = 𝟙 _ →
      𝟙 (spiderUpTensor K q n k) =
      (padIso K q n 0 0 k).inv ≫ M ≫
        (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) rfl k k (fun _ ↦ rfl))).hom ≫
        (padIso K q n 0 0 k).hom := fun M hM ↦ by
    rw [hM, padIso_zero_zero_inv, padIso_zero_zero_hom]
    exact ((Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _))).symm
  exact hgen _ hmap

/-- An `IsLadderIso` preserving weight sums is `IsLadderable` in the forward direction. -/
theorem IsLadderIso.toLadderable {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    {e : spiderUpTensor K q n k ≅ spiderUpTensor K q n l}
    (he : IsLadderIso K q n k l e)
    (hsum : ∑ i : Fin m₁, k i = ∑ j : Fin m₂, l j) :
    IsLadderable K q n k l e.hom := by
  rcases he with ⟨hm, hk, hl', E₁, _, h1, _⟩
  refine Or.inr ⟨0, 0, 0, 0, hm, by simpa using hsum, fun _ ↦ ⟨rfl, rfl⟩, hk, hl', E₁, ?_⟩
  have hgen : ∀ (M : spiderUpTensor K q n k ⟶
      spiderUpTensor K q n (fun i : Fin m₁ ↦ l ⟨i.1, hm ▸ i.2⟩)),
      M ≫ (eqToIso (spiderUpTensorCast hm _ l (fun _ ↦ rfl))).hom = e.hom →
      e.hom = (padIso K q n 0 0 k).inv ≫ M ≫
        (eqToIso (spiderUpTensorCast hm _ l (fun _ ↦ rfl))).hom ≫
        (padIso K q n 0 0 l).hom := fun M hM ↦ by
    rw [padIso_zero_zero_inv, padIso_zero_zero_hom]
    exact hM.symm.trans ((Category.id_comp _).symm.trans
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm)))
  exact hgen _ h1

/-- Pad an explicit ladder representation by one additional leading `0`-strand on both sides. -/
private theorem padOneZero_aux {n m₁ m₂ a₁ b₁ a₂ b₂ : ℕ}
    {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (hM : (m₁ + b₁) + a₁ = (m₂ + b₂) + a₂)
    {hk' : IsNBounded n (natToGlWeight (pad0n n a₁ b₁ k))}
    {hl' : IsNBounded n (natToGlWeight (fun i : Fin ((m₁ + b₁) + a₁) ↦
      pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))}
    (E : LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk' ⟶
      (LadderCat.ofWeight (natToGlWeight (fun i : Fin ((m₁ + b₁) + a₁) ↦
        pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl' : LadderCat K ((m₁ + b₁) + a₁) n)) :
    let hM' : (m₁ + b₁) + (a₁ + 1) = (m₂ + b₂) + (a₂ + 1) := by omega
    let l'' : Fin ((m₁ + b₁) + (a₁ + 1)) → ℕ :=
      fun i ↦ pad0n n (a₂ + 1) b₂ l ⟨i.1, hM' ▸ i.2⟩
    ∃ (hk'' : IsNBounded n (natToGlWeight (pad0n n (a₁ + 1) b₁ k)))
      (hl'' : IsNBounded n (natToGlWeight l''))
      (E' : LadderCat.ofWeight (natToGlWeight (pad0n n (a₁ + 1) b₁ k)) hk'' ⟶
        (LadderCat.ofWeight (natToGlWeight l'') hl'' : LadderCat K ((m₁ + b₁) + (a₁ + 1)) n)),
      (padIso K q n a₁ b₁ k).inv ≫
        (ladderToSpider K q ((m₁ + b₁) + a₁) n).map E ≫
        (eqToIso (spiderUpTensorCast hM (fun i ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)
          (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n a₂ b₂ l).hom =
      (padIso K q n (a₁ + 1) b₁ k).inv ≫
        (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map E' ≫
        (eqToIso (spiderUpTensorCast hM' l'' (pad0n n (a₂ + 1) b₂ l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n (a₂ + 1) b₂ l).hom := by
  intro hM' l''
  let k0 := pad0n n a₁ b₁ k
  let l0 : Fin ((m₁ + b₁) + a₁) → ℕ := fun i ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩
  have hl''_eq : l'' = finCons 0 l0 := by
    ext ⟨j, hj⟩
    cases j with
    | zero => rfl
    | succ j' => rfl
  have hk'' : IsNBounded n (natToGlWeight (finCons 0 k0)) :=
    natToGlWeight_finCons 0 k0 ▸ isNBounded_glCons ⟨le_rfl, Int.ofNat_le.mpr (Nat.zero_le n)⟩ hk'
  have hl''0 : IsNBounded n (natToGlWeight (finCons 0 l0)) :=
    natToGlWeight_finCons 0 l0 ▸ isNBounded_glCons ⟨le_rfl, Int.ofNat_le.mpr (Nat.zero_le n)⟩ hl'
  have hl'' : IsNBounded n (natToGlWeight l'') := hl''_eq.symm ▸ hl''0
  let E' : LadderCat.ofWeight (natToGlWeight (pad0n n (a₁ + 1) b₁ k)) hk'' ⟶
      (LadderCat.ofWeight (natToGlWeight l'') hl'' : LadderCat K ((m₁ + b₁) + (a₁ + 1)) n) :=
    eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons 0 k0) hk'' _) ≫
      (ladderCons K 0 (Nat.zero_le n)).map E ≫
      eqToHom (ladder_ofWeight_eq
        ((natToGlWeight_finCons 0 l0).symm.trans (congrArg natToGlWeight hl''_eq.symm)) _ hl'')
  refine ⟨hk'', hl'', E', ?_⟩
  have hnat := ladderToSpider_map_cons K (q := q) 0 (Nat.zero_le n) E
  have hm1 : (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map
      (eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons 0 k0) hk'' _)) =
      (eqToIso (ladderToSpider_cons_obj K (q := q) 0 (Nat.zero_le n)
        (LadderCat.ofWeight (natToGlWeight k0) hk')).symm).hom :=
    functor_map_eqToHom (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n) _
  have hl''_tensor : Spider.strandObj K q n 0 .up ⊗ spiderUpTensor K q n l0 =
      spiderUpTensor K q n l'' := by
    rw [hl''_eq]; rfl
  have hm2 : (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map
      (eqToHom (ladder_ofWeight_eq
        ((natToGlWeight_finCons 0 l0).symm.trans (congrArg natToGlWeight hl''_eq.symm)) _ hl'')) =
      (eqToIso ((ladderToSpider_cons_obj K (q := q) 0 (Nat.zero_le n)
        (LadderCat.ofWeight (natToGlWeight l0) hl')).trans hl''_tensor)).hom :=
    functor_map_eqToHom (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n) _
  have hmapE' : (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map E' =
      (Spider.strandObj K q n 0 .up ◁ (ladderToSpider K q ((m₁ + b₁) + a₁) n).map E) ≫
      (eqToIso hl''_tensor).hom := by
    have hgen : ∀ {A B C D : Spider K q n} (hA : B = A) (hC : C = D)
        (g : B ⟶ C) (f : A ⟶ C),
        g = (eqToIso hA).hom ≫ f →
        (eqToIso hA.symm).hom ≫ g ≫ (eqToIso hC).hom = f ≫ (eqToIso hC).hom := by
      intro A B C D hA hC g f hgf; subst hA hC hgf
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
    have hc : (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map E' =
        (eqToIso (ladderToSpider_cons_obj K (q := q) 0 (Nat.zero_le n)
          (LadderCat.ofWeight (natToGlWeight k0) hk')).symm).hom ≫
        (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map
          ((ladderCons K 0 (Nat.zero_le n)).map E) ≫
        (eqToIso ((ladderToSpider_cons_obj K (q := q) 0 (Nat.zero_le n)
          (LadderCat.ofWeight (natToGlWeight l0) hl')).trans hl''_tensor)).hom :=
      ((ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map_comp _ _).trans
        ((congrArg (fun f ↦ f ≫ _) hm1).trans
          (congrArg (_ ≫ ·) (((ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map_comp _ _).trans
            (congrArg (_ ≫ ·) hm2))))
    have hsplit := (eqToIso_hom_comp (ladderToSpider_cons_obj K (q := q) 0 (Nat.zero_le n)
      (LadderCat.ofWeight (natToGlWeight l0) hl')) hl''_tensor).symm
    have hc2 := hc.trans (congrArg (fun x ↦
      (eqToIso (ladderToSpider_cons_obj K (q := q) 0 (Nat.zero_le n)
        (LadderCat.ofWeight (natToGlWeight k0) hk')).symm).hom ≫
      (ladderToSpider K q ((m₁ + b₁) + (a₁ + 1)) n).map
        ((ladderCons K 0 (Nat.zero_le n)).map E) ≫ x) hsplit)
    have hc3 := hc2.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
    exact hc3.trans (hgen _ hl''_tensor _ _ hnat)
  have hcast_eq : (eqToIso hl''_tensor).hom ≫
      (eqToIso (spiderUpTensorCast hM' l'' (pad0n n (a₂ + 1) b₂ l) (fun _ ↦ rfl))).hom =
      Spider.strandObj K q n 0 .up ◁
        (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom :=
    (eqToIso_hom_comp _ _).trans (whiskerLeft_eqToIso_hom _ _).symm
  have hgen_pad : ∀ (M : spiderUpTensor K q n k0 ⟶ spiderUpTensor K q n l0)
      (M' : spiderUpTensor K q n (finCons 0 k0) ⟶ spiderUpTensor K q n l''),
      M' = (Spider.strandObj K q n 0 .up ◁ M) ≫ (eqToIso hl''_tensor).hom →
      (padIso K q n a₁ b₁ k).inv ≫ M ≫
        (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n a₂ b₂ l).hom =
      (padIso K q n (a₁ + 1) b₁ k).inv ≫ M' ≫
        (eqToIso (spiderUpTensorCast hM' l'' (pad0n n (a₂ + 1) b₂ l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n (a₂ + 1) b₂ l).hom := fun M M' hM'eq ↦ by
    have hpad1 : (padIso K q n (a₁ + 1) b₁ k).inv =
        (padIso K q n a₁ b₁ k).inv ≫ (elimZeroIso K q n k0).inv :=
      (Category.assoc _ _ _).symm
    have hpad2 : (padIso K q n (a₂ + 1) b₂ l).hom =
        (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom :=
      Category.assoc _ _ _
    have hnatM := elimZeroIso_natural' (K := K) (q := q) (n := n)
      (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)
    have hstep1 :
        ((Spider.strandObj K q n 0 .up ◁ M) ≫ (eqToIso hl''_tensor).hom) ≫
          (eqToIso (spiderUpTensorCast hM' l'' (pad0n n (a₂ + 1) b₂ l) (fun _ ↦ rfl))).hom ≫
          (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom =
        ((Spider.strandObj K q n 0 .up ◁
          (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
          (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom) ≫ (padIso K q n a₂ b₂ l).hom := by
      have p1 : ((Spider.strandObj K q n 0 .up ◁ M) ≫ (eqToIso hl''_tensor).hom) ≫
          (eqToIso (spiderUpTensorCast hM' l'' (pad0n n (a₂ + 1) b₂ l) (fun _ ↦ rfl))).hom ≫
          (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom =
          (Spider.strandObj K q n 0 .up ◁ M) ≫
          ((eqToIso hl''_tensor).hom ≫
            (eqToIso (spiderUpTensorCast hM' l'' (pad0n n (a₂ + 1) b₂ l) (fun _ ↦ rfl))).hom) ≫
          (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
      have p2 := congrArg (fun x ↦ (Spider.strandObj K q n 0 .up ◁ M) ≫ x ≫
        (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom) hcast_eq
      have p3 : (Spider.strandObj K q n 0 .up ◁ M) ≫
          (Spider.strandObj K q n 0 .up ◁
            (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom) ≫
          (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom =
          (((Spider.strandObj K q n 0 .up ◁ M) ≫
            (Spider.strandObj K q n 0 .up ◁
              (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
            (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom) ≫ (padIso K q n a₂ b₂ l).hom :=
        (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
      have p4 := congrArg (fun x ↦ (x ≫ (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom) ≫
        (padIso K q n a₂ b₂ l).hom)
        (MonoidalCategory.whiskerLeft_comp (Spider.strandObj K q n 0 .up) M
          (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom).symm
      exact p1.trans (p2.trans (p3.trans p4))
    have hstep2 : (elimZeroIso K q n k0).inv ≫
        ((Spider.strandObj K q n 0 .up ◁
          (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
          (elimZeroIso K q n (pad0n n a₂ b₂ l)).hom) ≫ (padIso K q n a₂ b₂ l).hom =
        M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n a₂ b₂ l).hom := by
      have q1 : (elimZeroIso K q n k0).inv ≫
          ((elimZeroIso K q n k0).hom ≫
            (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) =
          M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun x ↦ x ≫ _) (elimZeroIso K q n k0).inv_hom_id).trans (Category.id_comp _))
      exact (congrArg ((elimZeroIso K q n k0).inv ≫ ·)
        (congrArg (fun x ↦ x ≫ (padIso K q n a₂ b₂ l).hom) hnatM)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun x ↦ x ≫ (padIso K q n a₂ b₂ l).hom) q1).trans (Category.assoc _ _ _)))
    rw [hpad1, hpad2, hM'eq]
    exact ((Category.assoc _ _ _).trans (congrArg ((padIso K q n a₁ b₁ k).inv ≫ ·)
      ((congrArg ((elimZeroIso K q n k0).inv ≫ ·) hstep1).trans hstep2))).symm
  exact hgen_pad _ _ hmapE'

/-- Pad an explicit ladder representation by one additional `n`-strand on both sides (without
requiring `hq`, using `slideTopLeftPastZerosIso`). -/
private theorem padOneTop_aux {n m₁ m₂ a₁ b₁ a₂ b₂ : ℕ}
    {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n)
    (hM : (m₁ + b₁) + a₁ = (m₂ + b₂) + a₂)
    {hk' : IsNBounded n (natToGlWeight (pad0n n a₁ b₁ k))}
    {hl' : IsNBounded n (natToGlWeight (fun i : Fin ((m₁ + b₁) + a₁) ↦
      pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))}
    (E : LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk' ⟶
      (LadderCat.ofWeight (natToGlWeight (fun i : Fin ((m₁ + b₁) + a₁) ↦
        pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl' : LadderCat K ((m₁ + b₁) + a₁) n)) :
    let hM' : (m₁ + (b₁ + 1)) + a₁ = (m₂ + (b₂ + 1)) + a₂ := by omega
    let l'' : Fin ((m₁ + (b₁ + 1)) + a₁) → ℕ :=
      fun i ↦ pad0n n a₂ (b₂ + 1) l ⟨i.1, hM' ▸ i.2⟩
    ∃ (hk'' : IsNBounded n (natToGlWeight (pad0n n a₁ (b₁ + 1) k)))
      (hl'' : IsNBounded n (natToGlWeight l''))
      (E' : LadderCat.ofWeight (natToGlWeight (pad0n n a₁ (b₁ + 1) k)) hk'' ⟶
        (LadderCat.ofWeight (natToGlWeight l'') hl'' : LadderCat K ((m₁ + (b₁ + 1)) + a₁) n)),
      (padIso K q n a₁ b₁ k).inv ≫
        (ladderToSpider K q ((m₁ + b₁) + a₁) n).map E ≫
        (eqToIso (spiderUpTensorCast hM (fun i ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)
          (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n a₂ b₂ l).hom =
      (padIso K q n a₁ (b₁ + 1) k).inv ≫
        (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map E' ≫
        (eqToIso (spiderUpTensorCast hM' l'' (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n a₂ (b₂ + 1) l).hom := by
  intro hM' l''
  let k0 := pad0n n a₁ b₁ k
  let l0 : Fin ((m₁ + b₁) + a₁) → ℕ := fun i ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩
  -- 1. Slide the new `n`-strand on the domain past the `a₁` zeros:
  have hS1 := isLadderIso_slideTopLeftPastZeros (K := K) (q := q) (n := n)
    a₁ (padTop n b₁ k) (padTop_le b₁ hk)
  rcases hS1 with ⟨hm1, hkS1, hnkS1, ES1, _, hES1, _⟩
  -- 2. Slide the new `n`-strand on the codomain past the `a₂` zeros (inverse direction):
  have hS2 := (isLadderIso_slideTopLeftPastZeros (K := K) (q := q) (n := n)
    a₂ (padTop n b₂ l) (padTop_le b₂ hl)).symm
  rcases hS2 with ⟨hm2, hnlS2, hlS2, ES2, _, hES2, _⟩
  -- Transport ES2 from `((m₂ + b₂) + a₂) + 1` to `(m₁ + (b₁ + 1)) + a₁`
  have hM2 : ((m₂ + b₂) + a₂) + 1 = (m₁ + (b₁ + 1)) + a₁ := by omega
  have hS2_cast := ladderToSpider_cast (K := K) (q := q) hM2
    (k₂ := fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦
      finCons n l0 ⟨i.1, by omega⟩)
    (l₂ := l'')
    (fun ⟨j, hj⟩ ↦ by cases j <;> rfl)
    (fun ⟨j, hj⟩ ↦ rfl) ES2
  rcases hS2_cast with ⟨hnl2, hl'', ES2', hES2'⟩
  -- 3. Lift `E` via `ladderCons n` and transport to length `(m₁ + (b₁ + 1)) + a₁`:
  have hk_mid : IsNBounded n (natToGlWeight (finCons n k0)) :=
    natToGlWeight_finCons n k0 ▸ isNBounded_glCons ⟨Int.natCast_nonneg n, le_rfl⟩ hk'
  have hl_mid : IsNBounded n (natToGlWeight (finCons n l0)) :=
    natToGlWeight_finCons n l0 ▸ isNBounded_glCons ⟨Int.natCast_nonneg n, le_rfl⟩ hl'
  let EMid : LadderCat.ofWeight (natToGlWeight (finCons n k0)) hk_mid ⟶
      (LadderCat.ofWeight (natToGlWeight (finCons n l0)) hl_mid :
        LadderCat K (((m₁ + b₁) + a₁) + 1) n) :=
    eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons n k0) hk_mid _) ≫
      (ladderCons K n le_rfl).map E ≫
      eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons n l0).symm _ hl_mid)
  have hmapEMid : (ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n).map EMid =
      Spider.strandObj K q n n .up ◁ (ladderToSpider K q ((m₁ + b₁) + a₁) n).map E := by
    have hnat := ladderToSpider_map_cons K (q := q) n le_rfl E
    have hm1' : (ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n).map
        (eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons n k0) hk_mid _)) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) n le_rfl
          (LadderCat.ofWeight (natToGlWeight k0) hk')).symm).hom :=
      functor_map_eqToHom (ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n) _
    have hm2' : (ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n).map
        (eqToHom (ladder_ofWeight_eq (natToGlWeight_finCons n l0).symm _ hl_mid)) =
        (eqToIso (ladderToSpider_cons_obj K (q := q) n le_rfl
          (LadderCat.ofWeight (natToGlWeight l0) hl'))).hom :=
      functor_map_eqToHom (ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n) _
    have hc : (ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n).map EMid =
        (eqToIso (ladderToSpider_cons_obj K (q := q) n le_rfl
          (LadderCat.ofWeight (natToGlWeight k0) hk')).symm).hom ≫
        (ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n).map
          ((ladderCons K n le_rfl).map E) ≫
        (eqToIso (ladderToSpider_cons_obj K (q := q) n le_rfl
          (LadderCat.ofWeight (natToGlWeight l0) hl'))).hom :=
      ((ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n).map_comp _ _).trans
        ((congrArg (fun f ↦ f ≫ _) hm1').trans
          (congrArg (_ ≫ ·) (((ladderToSpider K q (((m₁ + b₁) + a₁) + 1) n).map_comp _ _).trans
            (congrArg (_ ≫ ·) hm2'))))
    have hgen : ∀ {A B C : Spider K q n} (hA : B = A) (g : B ⟶ C) (f : A ⟶ C),
        g = (eqToIso hA).hom ≫ f → (eqToIso hA.symm).hom ≫ g = f := by
      intro A B C hA g f hgf; subst hA hgf
      simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
    exact hc.trans (hgen _ _ _ hnat)
  have hM1 : ((m₁ + b₁) + a₁) + 1 = (m₁ + (b₁ + 1)) + a₁ := by omega
  have hMid_cast := ladderToSpider_cast (K := K) (q := q) hM1
    (k₂ := fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n k0 ⟨i.1, hm1 ▸ i.2⟩)
    (l₂ := fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n l0 ⟨i.1, by omega⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) EMid
  rcases hMid_cast with ⟨hnk1', hnl2', EMid', hEMid'⟩
  -- Compose ES1 ≫ EMid' ≫ ES2'
  let E' : LadderCat.ofWeight (natToGlWeight (pad0n n a₁ (b₁ + 1) k)) hkS1 ⟶
      (LadderCat.ofWeight (natToGlWeight l'') hl'' : LadderCat K ((m₁ + (b₁ + 1)) + a₁) n) :=
    ES1 ≫ eqToHom (by rfl) ≫ EMid' ≫ eqToHom (by rfl) ≫ ES2'
  refine ⟨hkS1, hl'', E', ?_⟩
  have hcomp : (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map E' =
      (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map ES1 ≫
      (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map EMid' ≫
      (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map ES2' := by
    have h1 := (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map_comp ES1
      (eqToHom (by rfl) ≫ EMid' ≫ eqToHom (by rfl) ≫ ES2')
    have h2 := (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map_comp
      (eqToHom (by rfl) : LadderCat.ofWeight _ hnkS1 ⟶ LadderCat.ofWeight _ hnk1')
      (EMid' ≫ eqToHom (by rfl) ≫ ES2')
    have h3 := (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map_comp EMid'
      (eqToHom (by rfl) ≫ ES2')
    have h4 := (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map_comp
      (eqToHom (by rfl) : LadderCat.ofWeight _ hnl2' ⟶ LadderCat.ofWeight _ hnl2) ES2'
    have hid1 : (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map
        (eqToHom (by rfl) : LadderCat.ofWeight _ hnkS1 ⟶ LadderCat.ofWeight _ hnk1') = 𝟙 _ :=
      (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map_id _
    have hid2 : (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map
        (eqToHom (by rfl) : LadderCat.ofWeight _ hnl2' ⟶ LadderCat.ofWeight _ hnl2) = 𝟙 _ :=
      (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map_id _
    exact h1.trans (congrArg (_ ≫ ·) (h2.trans ((congrArg (fun x ↦ x ≫ _) hid1).trans
      ((Category.id_comp _).trans (h3.trans (congrArg (_ ≫ ·) (h4.trans
        ((congrArg (fun x ↦ x ≫ _) hid2).trans (Category.id_comp _)))))))))
  have hgen_top :
      ∀ (M : spiderUpTensor K q n k0 ⟶ spiderUpTensor K q n l0)
        (S1 : spiderUpTensor K q n (pad0n n a₁ (b₁ + 1) k) ⟶
          spiderUpTensor K q n (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n k0 ⟨i.1, hm1 ▸ i.2⟩))
        (S2 : spiderUpTensor K q n (finCons n (pad0n n a₂ b₂ l)) ⟶
          spiderUpTensor K q n (fun i : Fin (((m₂ + b₂) + a₂) + 1) ↦
            pad0n n a₂ (b₂ + 1) l ⟨i.1, hm2 ▸ i.2⟩))
        (M_all : spiderUpTensor K q n (pad0n n a₁ (b₁ + 1) k) ⟶ spiderUpTensor K q n l''),
      S1 ≫ (eqToIso (spiderUpTensorCast hm1 _ (finCons n k0) (fun _ ↦ rfl))).hom =
        (slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom →
      S2 ≫ (eqToIso (spiderUpTensorCast hm2 _ (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom =
        (slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv →
      M_all = S1 ≫
        ((eqToIso (spiderUpTensorCast hM1 (finCons n k0)
            (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n k0 ⟨i.1, hm1 ▸ i.2⟩)
            (fun _ ↦ rfl))).inv ≫
          (Spider.strandObj K q n n .up ◁ M) ≫
          (eqToIso (spiderUpTensorCast hM1 (finCons n l0)
            (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n l0 ⟨i.1, by omega⟩)
            (fun _ ↦ rfl))).hom) ≫
        ((eqToIso (spiderUpTensorCast hM2 (finCons n (pad0n n a₂ b₂ l))
            (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n l0 ⟨i.1, by omega⟩)
            (fun ⟨j, hj⟩ ↦ by cases j <;> rfl))).inv ≫
          S2 ≫ (eqToIso (spiderUpTensorCast hM2
            (fun i : Fin (((m₂ + b₂) + a₂) + 1) ↦ pad0n n a₂ (b₂ + 1) l ⟨i.1, hm2 ▸ i.2⟩)
            l'' (fun _ ↦ rfl))).hom) →
      (padIso K q n a₁ b₁ k).inv ≫ M ≫
        (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n a₂ b₂ l).hom =
      (padIso K q n a₁ (b₁ + 1) k).inv ≫ M_all ≫
        (eqToIso (spiderUpTensorCast hM' l'' (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n a₂ (b₂ + 1) l).hom := fun M S1 S2 M_all hS1' hS2' hMall ↦ by
    have hL : (eqToIso (spiderUpTensorCast hM1 (finCons n l0)
          (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n l0 ⟨i.1, by omega⟩)
          (fun _ ↦ rfl))).hom ≫
        (eqToIso (spiderUpTensorCast hM2 (finCons n (pad0n n a₂ b₂ l))
          (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n l0 ⟨i.1, by omega⟩)
          (fun ⟨j, hj⟩ ↦ by cases j <;> rfl))).inv =
        Spider.strandObj K q n n .up ◁
          (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom := by
      rw [eqToIso_inv_eq, eqToIso_hom_comp]
      exact (whiskerLeft_eqToIso_hom _ _).symm
    have hR : (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) hM2
          (fun i : Fin (((m₂ + b₂) + a₂) + 1) ↦ pad0n n a₂ (b₂ + 1) l ⟨i.1, hm2 ▸ i.2⟩)
          l'' (fun _ ↦ rfl))).hom ≫
        (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) hM' l''
          (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom =
        (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) hm2
          (fun i : Fin (((m₂ + b₂) + a₂) + 1) ↦ pad0n n a₂ (b₂ + 1) l ⟨i.1, hm2 ▸ i.2⟩)
          (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom :=
      eqToIso_hom_comp _ _
    have hS1_eq : S1 ≫ (eqToIso (spiderUpTensorCast hM1 (finCons n k0) _ (fun _ ↦ rfl))).inv =
        (slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom := by
      simpa only [eqToIso_inv_eq] using hS1'
    have hmapE' : M_all ≫
        (eqToIso (spiderUpTensorCast hM' l'' (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom =
        (slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom ≫
        (Spider.strandObj K q n n .up ◁
          (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
        (slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv := by
      have hS2'' : S2 ≫
          (eqToIso (spiderUpTensorCast hM2
            (fun i : Fin (((m₂ + b₂) + a₂) + 1) ↦ pad0n n a₂ (b₂ + 1) l ⟨i.1, hm2 ▸ i.2⟩)
            l'' (fun _ ↦ rfl))).hom ≫
          (eqToIso (spiderUpTensorCast hM' l'' (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom =
          (slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv :=
        (congrArg (S2 ≫ ·) hR).trans hS2'
      exact (congrArg (fun x ↦ x ≫
          (eqToIso (spiderUpTensorCast hM' l'' (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom)
          hMall).trans ((comp_assoc_top S1 _ (Spider.strandObj K q n n .up ◁ M) _ _ S2 _ _
          _ _ _ hS1_eq hL hS2'').trans (congrArg ((slideTopLeftPastZerosIso K q n a₁
          (padTop n b₁ k)).hom ≫ ·) (congrArg (fun x ↦ x ≫
            (slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv)
            (MonoidalCategory.whiskerLeft_comp (Spider.strandObj K q n n .up) M
              (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom).symm)))
    have hcoh1 : (padIso K q n a₁ (b₁ + 1) k).inv ≫
        (slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom =
        (padIso K q n a₁ b₁ k).inv ≫ (elimTopIso K q n (pad0n n a₁ b₁ k)).inv := by
      have helim := slideTopLeftPastZerosIso_elim (K := K) (q := q) (n := n) a₁ (padTop n b₁ k)
      have h1 : (slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom ≫
          (elimTopIso K q n (pad0n n a₁ b₁ k)).hom ≫ (padIso K q n a₁ b₁ k).hom =
          (padIso K q n a₁ (b₁ + 1) k).hom :=
        ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
          (congrArg (fun x ↦ x ≫ (padTopIso K q n b₁ k).hom)
            ((Category.assoc _ _ _).trans helim)))).trans (Category.assoc _ _ _)
      have h2 := congrArg ((padIso K q n a₁ (b₁ + 1) k).inv ≫ · ≫
        (padIso K q n a₁ b₁ k).inv ≫ (elimTopIso K q n (pad0n n a₁ b₁ k)).inv) h1.symm
      have hL2 : (padIso K q n a₁ (b₁ + 1) k).inv ≫ (padIso K q n a₁ (b₁ + 1) k).hom ≫
          (padIso K q n a₁ b₁ k).inv ≫ (elimTopIso K q n (pad0n n a₁ b₁ k)).inv =
          (padIso K q n a₁ b₁ k).inv ≫ (elimTopIso K q n (pad0n n a₁ b₁ k)).inv :=
        (Category.assoc _ _ _).symm.trans ((congrArg (fun x ↦ x ≫ _)
          (padIso K q n a₁ (b₁ + 1) k).inv_hom_id).trans (Category.id_comp _))
      have hR2 : (padIso K q n a₁ (b₁ + 1) k).inv ≫
          ((slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom ≫
            (elimTopIso K q n (pad0n n a₁ b₁ k)).hom ≫ (padIso K q n a₁ b₁ k).hom) ≫
          (padIso K q n a₁ b₁ k).inv ≫ (elimTopIso K q n (pad0n n a₁ b₁ k)).inv =
          (padIso K q n a₁ (b₁ + 1) k).inv ≫
            (slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom := by
        have hc : ((elimTopIso K q n (pad0n n a₁ b₁ k)).hom ≫ (padIso K q n a₁ b₁ k).hom) ≫
            (padIso K q n a₁ b₁ k).inv ≫ (elimTopIso K q n (pad0n n a₁ b₁ k)).inv = 𝟙 _ := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
        exact congrArg ((padIso K q n a₁ (b₁ + 1) k).inv ≫ ·)
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans (Category.comp_id _)))
      exact (hR2.symm.trans (h2.symm.trans hL2))
    have hcoh2 : (slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv ≫
        (padIso K q n a₂ (b₂ + 1) l).hom =
        (elimTopIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom := by
      have helim := slideTopLeftPastZerosIso_elim (K := K) (q := q) (n := n) a₂ (padTop n b₂ l)
      have h1 : (slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).hom ≫
          (elimTopIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom =
          (padIso K q n a₂ (b₂ + 1) l).hom :=
        ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
          (congrArg (fun x ↦ x ≫ (padTopIso K q n b₂ l).hom)
            ((Category.assoc _ _ _).trans helim)))).trans (Category.assoc _ _ _)
      exact (congrArg ((slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv ≫ ·) h1.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun x ↦ x ≫ _)
          (slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv_hom_id).trans
          (Category.id_comp _)))
    have hnatM := elimTopIso_natural' (K := K) (q := q) (n := n)
      (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)
    have hstep1 : (padIso K q n a₁ (b₁ + 1) k).inv ≫ M_all ≫
        (eqToIso (spiderUpTensorCast hM' l'' (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n a₂ (b₂ + 1) l).hom =
        ((padIso K q n a₁ (b₁ + 1) k).inv ≫
          (slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom) ≫
        (Spider.strandObj K q n n .up ◁
          (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
        ((slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv ≫
          (padIso K q n a₂ (b₂ + 1) l).hom) := by
      have p1 : (padIso K q n a₁ (b₁ + 1) k).inv ≫ M_all ≫
          (eqToIso (spiderUpTensorCast hM' l'' (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n a₂ (b₂ + 1) l).hom =
          (padIso K q n a₁ (b₁ + 1) k).inv ≫
          (M_all ≫
            (eqToIso (spiderUpTensorCast hM' l'' (pad0n n a₂ (b₂ + 1) l) (fun _ ↦ rfl))).hom) ≫
          (padIso K q n a₂ (b₂ + 1) l).hom :=
        congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
      have p2 := congrArg (fun x ↦ (padIso K q n a₁ (b₁ + 1) k).inv ≫ x ≫
        (padIso K q n a₂ (b₂ + 1) l).hom) hmapE'
      have p3 : (padIso K q n a₁ (b₁ + 1) k).inv ≫
          ((slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom ≫
            (Spider.strandObj K q n n .up ◁
              (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
            (slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv) ≫
          (padIso K q n a₂ (b₂ + 1) l).hom =
          ((padIso K q n a₁ (b₁ + 1) k).inv ≫
            (slideTopLeftPastZerosIso K q n a₁ (padTop n b₁ k)).hom) ≫
          (Spider.strandObj K q n n .up ◁
            (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
          ((slideTopLeftPastZerosIso K q n a₂ (padTop n b₂ l)).inv ≫
            (padIso K q n a₂ (b₂ + 1) l).hom) :=
        comp_assoc_sand _ _ _ _ _
      exact p1.trans (p2.trans p3)
    have hstep2 := hstep1.trans ((congrArg (fun x ↦ x ≫ _ ≫ _) hcoh1).trans
      (congrArg (fun x ↦ _ ≫ _ ≫ x) hcoh2))
    have hstep3 : ((padIso K q n a₁ b₁ k).inv ≫ (elimTopIso K q n (pad0n n a₁ b₁ k)).inv) ≫
        (Spider.strandObj K q n n .up ◁
          (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
        ((elimTopIso K q n (pad0n n a₂ b₂ l)).hom ≫ (padIso K q n a₂ b₂ l).hom) =
        (padIso K q n a₁ b₁ k).inv ≫ M ≫
        (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n a₂ b₂ l).hom := by
      have q1 : (elimTopIso K q n (pad0n n a₁ b₁ k)).inv ≫
          ((Spider.strandObj K q n n .up ◁
            (M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom)) ≫
            (elimTopIso K q n (pad0n n a₂ b₂ l)).hom) =
          M ≫ (eqToIso (spiderUpTensorCast hM l0 (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom :=
        (congrArg (_ ≫ ·) hnatM).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun x ↦ x ≫ _) (elimTopIso K q n (pad0n n a₁ b₁ k)).inv_hom_id).trans
            (Category.id_comp _)))
      exact (Category.assoc _ _ _).trans (congrArg ((padIso K q n a₁ b₁ k).inv ≫ ·)
        (((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm).trans
          ((congrArg (fun x ↦ x ≫ (padIso K q n a₂ b₂ l).hom) q1).trans (Category.assoc _ _ _))))
    exact (hstep2.trans hstep3).symm
  have hMall : (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map E' =
      (ladderToSpider K q ((m₁ + (b₁ + 1)) + a₁) n).map ES1 ≫
      ((eqToIso (spiderUpTensorCast hM1 (finCons n k0)
          (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n k0 ⟨i.1, hm1 ▸ i.2⟩)
          (fun _ ↦ rfl))).inv ≫
        (Spider.strandObj K q n n .up ◁ (ladderToSpider K q ((m₁ + b₁) + a₁) n).map E) ≫
        (eqToIso (spiderUpTensorCast hM1 (finCons n l0)
          (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n l0 ⟨i.1, by omega⟩)
          (fun _ ↦ rfl))).hom) ≫
      ((eqToIso (spiderUpTensorCast hM2 (finCons n (pad0n n a₂ b₂ l))
          (fun i : Fin ((m₁ + (b₁ + 1)) + a₁) ↦ finCons n l0 ⟨i.1, by omega⟩)
          (fun ⟨j, hj⟩ ↦ by cases j <;> rfl))).inv ≫
        (ladderToSpider K q (((m₂ + b₂) + a₂) + 1) n).map ES2 ≫
        (eqToIso (spiderUpTensorCast hM2
          (fun i : Fin (((m₂ + b₂) + a₂) + 1) ↦ pad0n n a₂ (b₂ + 1) l ⟨i.1, hm2 ▸ i.2⟩)
          l'' (fun _ ↦ rfl))).hom) :=
    hcomp.trans (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·)
      (hEMid'.trans (congrArg (fun x ↦ _ ≫ x ≫ _) hmapEMid)) hES2'))
  exact hgen_top _ _ _ _ hES1 hES2 hMall

/-- Pad an explicit ladder representation by `dA` zeros and `dB` top strands on both sides. -/
private theorem padMore_aux {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n) :
    ∀ (dA dB : ℕ) {a₁ b₁ a₂ b₂ : ℕ} (hM : (m₁ + b₁) + a₁ = (m₂ + b₂) + a₂)
      {hk' : IsNBounded n (natToGlWeight (pad0n n a₁ b₁ k))}
      {hl' : IsNBounded n (natToGlWeight (fun i : Fin ((m₁ + b₁) + a₁) ↦
        pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))}
      (E : LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk' ⟶
        (LadderCat.ofWeight (natToGlWeight (fun i : Fin ((m₁ + b₁) + a₁) ↦
          pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl' : LadderCat K ((m₁ + b₁) + a₁) n)),
      let hM' : (m₁ + (b₁ + dB)) + (a₁ + dA) = (m₂ + (b₂ + dB)) + (a₂ + dA) := by omega
      let l'' : Fin ((m₁ + (b₁ + dB)) + (a₁ + dA)) → ℕ :=
        fun i ↦ pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM' ▸ i.2⟩
      ∃ (hk'' : IsNBounded n (natToGlWeight (pad0n n (a₁ + dA) (b₁ + dB) k)))
        (hl'' : IsNBounded n (natToGlWeight l''))
        (E' : LadderCat.ofWeight (natToGlWeight (pad0n n (a₁ + dA) (b₁ + dB) k)) hk'' ⟶
          (LadderCat.ofWeight (natToGlWeight l'') hl'' :
            LadderCat K ((m₁ + (b₁ + dB)) + (a₁ + dA)) n)),
        (padIso K q n a₁ b₁ k).inv ≫
          (ladderToSpider K q ((m₁ + b₁) + a₁) n).map E ≫
          (eqToIso (spiderUpTensorCast hM (fun i ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)
            (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n a₂ b₂ l).hom =
        (padIso K q n (a₁ + dA) (b₁ + dB) k).inv ≫
          (ladderToSpider K q ((m₁ + (b₁ + dB)) + (a₁ + dA)) n).map E' ≫
          (eqToIso (spiderUpTensorCast hM' l'' (pad0n n (a₂ + dA) (b₂ + dB) l)
            (fun _ ↦ rfl))).hom ≫
          (padIso K q n (a₂ + dA) (b₂ + dB) l).hom
  | 0, 0, _, _, _, _, _, hk', hl', E => ⟨hk', hl', E, rfl⟩
  | dA + 1, dB, a₁, b₁, a₂, b₂, hM, _, _, E => by
    obtain ⟨hk1, hl1, E1, h1⟩ := padMore_aux hk hl dA dB hM E
    obtain ⟨hk2, hl2, E2, h2⟩ := padOneZero_aux (K := K) (q := q) (by omega) E1
    exact ⟨hk2, hl2, E2, h1.trans h2⟩
  | 0, dB + 1, a₁, b₁, a₂, b₂, hM, _, _, E => by
    obtain ⟨hk1, hl1, E1, h1⟩ := padMore_aux hk hl 0 dB hM E
    obtain ⟨hk2, hl2, E2, h2⟩ := padOneTop_aux (K := K) (q := q) hk hl (by omega) E1
    exact ⟨hk2, hl2, E2, h1.trans h2⟩

theorem IsLadderable.add {n m₁ m₂ : ℕ} {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ}
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n)
    {f g : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) (hg : IsLadderable K q n k l g) :
    IsLadderable K q n k l (f + g) := by
  rcases hf with rfl | ⟨a₁, b₁, a₂, b₂, hM1, hsum1, hn01, hk1, hl1, E1, hf⟩
  · simpa using hg
  rcases hg with rfl | ⟨a₁', b₁', a₂', b₂', hM2, hsum2, hn02, hk2, hl2, E2, hg⟩
  · rw [add_zero]
    exact Or.inr ⟨a₁, b₁, a₂, b₂, hM1, hsum1, hn01, hk1, hl1, E1, hf⟩
  -- Deduce `b₁ + b₂' = b₂ + b₁'` and `a₁ + a₂' = a₂ + a₁'`.
  have hb_eq : b₁ + b₂' = b₂ + b₁' := by
    by_cases hn : n = 0
    · obtain ⟨rfl, rfl⟩ := hn01 hn
      obtain ⟨rfl, rfl⟩ := hn02 hn
      rfl
    · have hn' : 0 < n := Nat.pos_of_ne_zero hn
      have hmul : (b₁ + b₂') * n = (b₂ + b₁') * n := by
        have h1 : b₁ * n + b₂' * n + (∑ i : Fin m₁, k i + ∑ j : Fin m₂, l j) =
            b₂ * n + b₁' * n + (∑ i : Fin m₁, k i + ∑ j : Fin m₂, l j) := by omega
        have h2 : b₁ * n + b₂' * n = b₂ * n + b₁' * n := Nat.add_right_cancel h1
        simpa [Nat.add_mul] using h2
      exact Nat.eq_of_mul_eq_mul_right hn' hmul
  have ha_eq : a₁ + a₂' = a₂ + a₁' := by omega
  let A₁ := max a₁ a₁'
  let B₁ := max b₁ b₁'
  let dA := A₁ - a₁
  let dB := B₁ - b₁
  let dA' := A₁ - a₁'
  let dB' := B₁ - b₁'
  have hA1 : a₁ + dA = A₁ := Nat.add_sub_cancel' (le_max_left a₁ a₁')
  have hA1' : a₁' + dA' = A₁ := Nat.add_sub_cancel' (le_max_right a₁ a₁')
  have hB1 : b₁ + dB = B₁ := Nat.add_sub_cancel' (le_max_left b₁ b₁')
  have hB1' : b₁' + dB' = B₁ := Nat.add_sub_cancel' (le_max_right b₁ b₁')
  have hA2 : a₂ + dA = a₂' + dA' := by omega
  have hB2 : b₂ + dB = b₂' + dB' := by omega
  obtain ⟨hk1', hl1', E1', hE1'⟩ := padMore_aux (K := K) (q := q) hk hl dA dB hM1 E1
  obtain ⟨hk2', hl2', E2', hE2'⟩ := padMore_aux (K := K) (q := q) hk hl dA' dB' hM2 E2
  -- Transport `E2'` to the exact same padding `(a₁ + dA, b₁ + dB, a₂ + dA, b₂ + dB)`
  have hM_eq : (m₁ + (b₁' + dB')) + (a₁' + dA') = (m₁ + (b₁ + dB)) + (a₁ + dA) := by omega
  have hM_out : (m₁ + (b₁ + dB)) + (a₁ + dA) = (m₂ + (b₂ + dB)) + (a₂ + dA) := by omega
  have hE2_cast := ladderToSpider_cast (K := K) (q := q) hM_eq
    (k₂ := pad0n n (a₁ + dA) (b₁ + dB) k)
    (l₂ := fun i ↦ pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM_out ▸ i.2⟩)
    (fun i ↦ pad0n_eq_of_eq k (by omega) (by omega) i)
    (fun i ↦ pad0n_eq_of_eq l (by omega) (by omega) ⟨i.1, _⟩) E2'
  rcases hE2_cast with ⟨hk2'', hl2'', E2'', hE2''⟩
  have hE2_final : g = (padIso K q n (a₁ + dA) (b₁ + dB) k).inv ≫
      (ladderToSpider K q ((m₁ + (b₁ + dB)) + (a₁ + dA)) n).map E2'' ≫
      (eqToIso (spiderUpTensorCast hM_out
        (fun i ↦ pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM_out ▸ i.2⟩)
        (pad0n n (a₂ + dA) (b₂ + dB) l) (fun _ ↦ rfl))).hom ≫
      (padIso K q n (a₂ + dA) (b₂ + dB) l).hom := by
    have ha1 : a₁' + dA' = a₁ + dA := by omega
    have hb1 : b₁' + dB' = b₁ + dB := by omega
    have ha2 : a₂' + dA' = a₂ + dA := by omega
    have hb2 : b₂' + dB' = b₂ + dB := by omega
    have hgen : ∀ {x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' : ℕ}
        (hx1 : x₁' = x₁) (hy1 : y₁' = y₁) (hx2 : x₂' = x₂) (hy2 : y₂' = y₂)
        (hM1' : (m₁ + y₁') + x₁' = (m₂ + y₂') + x₂')
        (hM2' : (m₁ + y₁) + x₁ = (m₂ + y₂) + x₂)
        (hMeq' : (m₁ + y₁') + x₁' = (m₁ + y₁) + x₁)
        (E : spiderUpTensor K q n (pad0n n x₁' y₁' k) ⟶
          spiderUpTensor K q n (fun i : Fin ((m₁ + y₁') + x₁') ↦
            pad0n n x₂' y₂' l ⟨i.1, hM1' ▸ i.2⟩)),
        (padIso K q n x₁' y₁' k).inv ≫ E ≫
          (eqToIso (spiderUpTensorCast hM1' _ (pad0n n x₂' y₂' l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n x₂' y₂' l).hom =
        (padIso K q n x₁ y₁ k).inv ≫
          ((eqToIso (spiderUpTensorCast hMeq' (pad0n n x₁' y₁' k) (pad0n n x₁ y₁ k)
            (fun i ↦ pad0n_eq_of_eq k hx1 hy1 i))).inv ≫
            E ≫
            (eqToIso (spiderUpTensorCast hMeq'
              (fun i ↦ pad0n n x₂' y₂' l ⟨i.1, hM1' ▸ i.2⟩)
              (fun i ↦ pad0n n x₂ y₂ l ⟨i.1, hM2' ▸ i.2⟩)
              (fun i ↦ pad0n_eq_of_eq l hx2 hy2 ⟨i.1, _⟩))).hom) ≫
          (eqToIso (spiderUpTensorCast hM2' _ (pad0n n x₂ y₂ l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n x₂ y₂ l).hom := by
      intro x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' hx1 hy1 hx2 hy2
      subst hx1 hy1 hx2 hy2
      intro _ _ _ E
      simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
    have hM2' : (m₁ + (b₁' + dB')) + (a₁' + dA') = (m₂ + (b₂' + dB')) + (a₂' + dA') := by omega
    exact (hg.trans hE2').trans ((hgen ha1 hb1 ha2 hb2 hM2' hM_out hM_eq
      ((ladderToSpider K q _ n).map E2')).trans (congrArg (fun x ↦
        (padIso K q n (a₁ + dA) (b₁ + dB) k).inv ≫ x ≫
        (eqToIso (spiderUpTensorCast hM_out
          (fun i ↦ pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM_out ▸ i.2⟩)
          (pad0n n (a₂ + dA) (b₂ + dB) l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n (a₂ + dA) (b₂ + dB) l).hom) hE2''.symm))
  refine Or.inr ⟨a₁ + dA, b₁ + dB, a₂ + dA, b₂ + dB, hM_out, ?_, ?_, hk1', hl1',
    E1' + E2'', ?_⟩
  · have : (b₁ + dB) * n = b₁ * n + dB * n := Nat.add_mul _ _ _
    have : (b₂ + dB) * n = b₂ * n + dB * n := Nat.add_mul _ _ _
    omega
  · intro hn
    obtain ⟨rfl, rfl⟩ := hn01 hn
    obtain ⟨rfl, rfl⟩ := hn02 hn
    exact ⟨by omega, by omega⟩
  · have hmap : (ladderToSpider K q ((m₁ + (b₁ + dB)) + (a₁ + dA)) n).map (E1' + E2'') =
        (ladderToSpider K q ((m₁ + (b₁ + dB)) + (a₁ + dA)) n).map E1' +
        (ladderToSpider K q ((m₁ + (b₁ + dB)) + (a₁ + dA)) n).map E2'' :=
      (ladderToSpider K q ((m₁ + (b₁ + dB)) + (a₁ + dA)) n).map_add
    have hdist : ∀ (M1 M2 : spiderUpTensor K q n (pad0n n (a₁ + dA) (b₁ + dB) k) ⟶
        spiderUpTensor K q n (fun i : Fin ((m₁ + (b₁ + dB)) + (a₁ + dA)) ↦
          pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM_out ▸ i.2⟩)),
        (padIso K q n (a₁ + dA) (b₁ + dB) k).inv ≫ (M1 + M2) ≫
          (eqToIso (spiderUpTensorCast hM_out
            (fun i ↦ pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM_out ▸ i.2⟩)
            (pad0n n (a₂ + dA) (b₂ + dB) l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n (a₂ + dA) (b₂ + dB) l).hom =
        ((padIso K q n (a₁ + dA) (b₁ + dB) k).inv ≫ M1 ≫
          (eqToIso (spiderUpTensorCast hM_out
            (fun i ↦ pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM_out ▸ i.2⟩)
            (pad0n n (a₂ + dA) (b₂ + dB) l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n (a₂ + dA) (b₂ + dB) l).hom) +
        ((padIso K q n (a₁ + dA) (b₁ + dB) k).inv ≫ M2 ≫
          (eqToIso (spiderUpTensorCast hM_out
            (fun i ↦ pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM_out ▸ i.2⟩)
            (pad0n n (a₂ + dA) (b₂ + dB) l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n (a₂ + dA) (b₂ + dB) l).hom) := fun M1 M2 ↦ by
      rw [Preadditive.add_comp, Preadditive.comp_add]
    exact (congrArg₂ (· + ·) (hf.trans hE1') hE2_final).trans
      ((hdist _ _).symm.trans (congrArg (fun x ↦
        (padIso K q n (a₁ + dA) (b₁ + dB) k).inv ≫ x ≫
        (eqToIso (spiderUpTensorCast hM_out
          (fun i ↦ pad0n n (a₂ + dA) (b₂ + dB) l ⟨i.1, hM_out ▸ i.2⟩)
          (pad0n n (a₂ + dA) (b₂ + dB) l) (fun _ ↦ rfl))).hom ≫
        (padIso K q n (a₂ + dA) (b₂ + dB) l).hom) hmap.symm))

theorem IsLadderable.comp {n m₁ m₂ m₃ : ℕ}
    {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ} {r : Fin m₃ → ℕ}
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n) (hr : ∀ j, r j ≤ n)
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    {g : spiderUpTensor K q n l ⟶ spiderUpTensor K q n r}
    (hf : IsLadderable K q n k l f) (hg : IsLadderable K q n l r g) :
    IsLadderable K q n k r (f ≫ g) := by
  rcases hf with rfl | ⟨a₁, b₁, a₂, b₂, hM1, hsum1, hn01, hk1, hl1, E1, hf⟩
  · exact Or.inl (by simp)
  rcases hg with rfl | ⟨c₁, d₁, c₂, d₂, hM2, hsum2, hn02, hl2, hr2, E2, hg⟩
  · exact Or.inl (by simp)
  let Amid := max a₂ c₁
  let Bmid := max b₂ d₁
  let da1 := Amid - a₂
  let db1 := Bmid - b₂
  let da2 := Amid - c₁
  let db2 := Bmid - d₁
  have hA1 : a₂ + da1 = Amid := Nat.add_sub_cancel' (le_max_left a₂ c₁)
  have hA2 : c₁ + da2 = Amid := Nat.add_sub_cancel' (le_max_right a₂ c₁)
  have hB1 : b₂ + db1 = Bmid := Nat.add_sub_cancel' (le_max_left b₂ d₁)
  have hB2 : d₁ + db2 = Bmid := Nat.add_sub_cancel' (le_max_right b₂ d₁)
  obtain ⟨hk1', hl1', E1', hE1'⟩ := padMore_aux (K := K) (q := q) hk hl da1 db1 hM1 E1
  obtain ⟨hl2', hr2', E2', hE2'⟩ := padMore_aux (K := K) (q := q) hl hr da2 db2 hM2 E2
  have hM_eq : (m₂ + (d₁ + db2)) + (c₁ + da2) = (m₁ + (b₁ + db1)) + (a₁ + da1) := by omega
  have hM_out : (m₁ + (b₁ + db1)) + (a₁ + da1) = (m₃ + (d₂ + db2)) + (c₂ + da2) := by omega
  have hM_mid : (m₁ + (b₁ + db1)) + (a₁ + da1) = (m₂ + (b₂ + db1)) + (a₂ + da1) := by omega
  have hE2_cast := ladderToSpider_cast (K := K) (q := q) hM_eq
    (k₂ := fun i : Fin ((m₁ + (b₁ + db1)) + (a₁ + da1)) ↦
      pad0n n (a₂ + da1) (b₂ + db1) l ⟨i.1, hM_mid ▸ i.2⟩)
    (l₂ := fun i : Fin ((m₁ + (b₁ + db1)) + (a₁ + da1)) ↦
      pad0n n (c₂ + da2) (d₂ + db2) r ⟨i.1, hM_out ▸ i.2⟩)
    (fun i ↦ pad0n_eq_of_eq l (by omega) (by omega) i)
    (fun _ ↦ rfl) E2'
  rcases hE2_cast with ⟨hl2'', hr2'', E2'', hE2''⟩
  refine Or.inr ⟨a₁ + da1, b₁ + db1, c₂ + da2, d₂ + db2, hM_out, ?_, ?_,
    hk1', hr2'', E1' ≫ E2'', ?_⟩
  · have : (b₁ + db1) * n = b₁ * n + db1 * n := Nat.add_mul _ _ _
    have : (b₂ + db1) * n = b₂ * n + db1 * n := Nat.add_mul _ _ _
    have : (d₁ + db2) * n = d₁ * n + db2 * n := Nat.add_mul _ _ _
    have : (d₂ + db2) * n = d₂ * n + db2 * n := Nat.add_mul _ _ _
    have hbn : (b₂ + db1) * n = (d₁ + db2) * n := congrArg (· * n) (by omega)
    omega
  · intro hn
    obtain ⟨rfl, rfl⟩ := hn01 hn
    obtain ⟨rfl, rfl⟩ := hn02 hn
    exact ⟨by omega, by omega⟩
  · have ha : c₁ + da2 = a₂ + da1 := by omega
    have hb : d₁ + db2 = b₂ + db1 := by omega
    have hcomp_map : (ladderToSpider K q ((m₁ + (b₁ + db1)) + (a₁ + da1)) n).map (E1' ≫ E2'') =
        (ladderToSpider K q ((m₁ + (b₁ + db1)) + (a₁ + da1)) n).map E1' ≫
        (ladderToSpider K q ((m₁ + (b₁ + db1)) + (a₁ + da1)) n).map E2'' :=
      (ladderToSpider K q ((m₁ + (b₁ + db1)) + (a₁ + da1)) n).map_comp E1' E2''
    have hgen_comp :
        ∀ (M1 : spiderUpTensor K q n (pad0n n (a₁ + da1) (b₁ + db1) k) ⟶
            spiderUpTensor K q n (fun i : Fin ((m₁ + (b₁ + db1)) + (a₁ + da1)) ↦
              pad0n n (a₂ + da1) (b₂ + db1) l ⟨i.1, hM_mid ▸ i.2⟩))
          (M2' : spiderUpTensor K q n (pad0n n (c₁ + da2) (d₁ + db2) l) ⟶
            spiderUpTensor K q n (fun i : Fin ((m₂ + (d₁ + db2)) + (c₁ + da2)) ↦
              pad0n n (c₂ + da2) (d₂ + db2) r ⟨i.1, (by omega : (m₂ + (d₁ + db2)) + (c₁ + da2) =
                (m₃ + (d₂ + db2)) + (c₂ + da2)) ▸ i.2⟩))
          (M2'' : spiderUpTensor K q n (fun i : Fin ((m₁ + (b₁ + db1)) + (a₁ + da1)) ↦
              pad0n n (a₂ + da1) (b₂ + db1) l ⟨i.1, hM_mid ▸ i.2⟩) ⟶
            spiderUpTensor K q n (fun i : Fin ((m₁ + (b₁ + db1)) + (a₁ + da1)) ↦
              pad0n n (c₂ + da2) (d₂ + db2) r ⟨i.1, hM_out ▸ i.2⟩)),
          f = (padIso K q n (a₁ + da1) (b₁ + db1) k).inv ≫ M1 ≫
            (eqToIso (spiderUpTensorCast hM_mid _ (pad0n n (a₂ + da1) (b₂ + db1) l)
              (fun _ ↦ rfl))).hom ≫
            (padIso K q n (a₂ + da1) (b₂ + db1) l).hom →
          g = (padIso K q n (c₁ + da2) (d₁ + db2) l).inv ≫ M2' ≫
            (eqToIso (spiderUpTensorCast (by omega) _ (pad0n n (c₂ + da2) (d₂ + db2) r)
              (fun _ ↦ rfl))).hom ≫
            (padIso K q n (c₂ + da2) (d₂ + db2) r).hom →
          M2'' = (eqToIso (spiderUpTensorCast hM_eq (pad0n n (c₁ + da2) (d₁ + db2) l)
              (fun i ↦ pad0n n (a₂ + da1) (b₂ + db1) l ⟨i.1, hM_mid ▸ i.2⟩)
              (fun i ↦ pad0n_eq_of_eq l ha hb i))).inv ≫ M2' ≫
            (eqToIso (spiderUpTensorCast hM_eq
              (fun i : Fin ((m₂ + (d₁ + db2)) + (c₁ + da2)) ↦
                pad0n n (c₂ + da2) (d₂ + db2) r ⟨i.1, (by omega : (m₂ + (d₁ + db2)) + (c₁ + da2) =
                  (m₃ + (d₂ + db2)) + (c₂ + da2)) ▸ i.2⟩)
              (fun i : Fin ((m₁ + (b₁ + db1)) + (a₁ + da1)) ↦
                pad0n n (c₂ + da2) (d₂ + db2) r ⟨i.1, hM_out ▸ i.2⟩)
              (fun _ ↦ rfl))).hom →
          f ≫ g = (padIso K q n (a₁ + da1) (b₁ + db1) k).inv ≫ (M1 ≫ M2'') ≫
            (eqToIso (spiderUpTensorCast hM_out _ (pad0n n (c₂ + da2) (d₂ + db2) r)
              (fun _ ↦ rfl))).hom ≫
            (padIso K q n (c₂ + da2) (d₂ + db2) r).hom := by
      intro M1 M2' M2'' hf' hg' hM2''
      have hmid_gen : ∀ {x₁ y₁ x₂ y₂ : ℕ} (hx : x₁ = x₂) (hy : y₁ = y₂)
          (hM_eq' : (m₂ + y₁) + x₁ = (m₁ + (b₁ + db1)) + (a₁ + da1))
          (hM_mid' : (m₁ + (b₁ + db1)) + (a₁ + da1) = (m₂ + y₂) + x₂),
          (eqToIso (spiderUpTensorCast hM_mid'
            (fun i ↦ pad0n n x₂ y₂ l ⟨i.1, hM_mid' ▸ i.2⟩)
            (pad0n n x₂ y₂ l) (fun _ ↦ rfl))).hom ≫
          (padIso K q n x₂ y₂ l).hom ≫
          (padIso K q n x₁ y₁ l).inv ≫
          (eqToIso (spiderUpTensorCast hM_eq' (pad0n n x₁ y₁ l)
            (fun i ↦ pad0n n x₂ y₂ l ⟨i.1, hM_mid' ▸ i.2⟩)
            (fun i ↦ pad0n_eq_of_eq l hx hy i))).hom =
          𝟙 _ := by
        intro x₁ y₁ x₂ y₂ hx hy; subst hx hy; intro hM_eq' hM_mid'
        simp only [Iso.hom_inv_id_assoc, eqToIso_hom_comp, eqToIso_refl, Iso.refl_hom]
      have hmid_cancel := hmid_gen ha hb hM_eq hM_mid
      rw [hf', hg', hM2'']
      simp only [Category.assoc, eqToIso_hom_comp_assoc]
      rw [← Category.assoc (eqToIso (spiderUpTensorCast hM_mid
            (fun i ↦ pad0n n (a₂ + da1) (b₂ + db1) l ⟨i.1, hM_mid ▸ i.2⟩)
            (pad0n n (a₂ + da1) (b₂ + db1) l) (fun _ ↦ rfl))).hom,
        ← Category.assoc _ (padIso K q n (c₁ + da2) (d₁ + db2) l).inv]
      have hmid2 :
          (((eqToIso (spiderUpTensorCast hM_mid
              (fun i ↦ pad0n n (a₂ + da1) (b₂ + db1) l ⟨i.1, hM_mid ▸ i.2⟩)
              (pad0n n (a₂ + da1) (b₂ + db1) l) (fun _ ↦ rfl))).hom ≫
            (padIso K q n (a₂ + da1) (b₂ + db1) l).hom) ≫
            (padIso K q n (c₁ + da2) (d₁ + db2) l).inv) =
          (eqToIso (spiderUpTensorCast hM_eq (pad0n n (c₁ + da2) (d₁ + db2) l)
            (fun i ↦ pad0n n (a₂ + da1) (b₂ + db1) l ⟨i.1, hM_mid ▸ i.2⟩)
            (fun i ↦ pad0n_eq_of_eq l ha hb i))).inv := by
        rw [← Category.id_comp (eqToIso _).inv, Iso.eq_comp_inv]
        simpa only [Category.assoc] using hmid_cancel
      rw [hmid2]
    exact (hgen_comp _ _ _ (hf.trans hE1') (hg.trans hE2') hE2'').trans
      (congrArg (fun x ↦ (padIso K q n (a₁ + da1) (b₁ + db1) k).inv ≫ x ≫
        (eqToIso (spiderUpTensorCast hM_out _ (pad0n n (c₂ + da2) (d₂ + db2) r)
          (fun _ ↦ rfl))).hom ≫
        (padIso K q n (c₂ + da2) (d₂ + db2) r).hom) hcomp_map.symm)

end Laddering

end Papers.arxiv_1210_6437
