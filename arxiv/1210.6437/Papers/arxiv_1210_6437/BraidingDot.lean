/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotPhiTensor
public import Papers.arxiv_1210_6437.BraidingDotWord
public import Papers.arxiv_1210_6437.HexagonRecursionWord

/-!
# The Monoidal Functor $\Phi_\bullet^n$ and Theorem 6.2.1

Formalizes the remaining results of §6.1 and §6.2 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

- `phiBullet`: the faithful $K$-linear strong monoidal functor
  $\Phi_\bullet^n : \dot{U}^n(\mathfrak{gl}_\bullet) \to \mathcal{R}ep(\mathrm{SL}_n)$
  assembling the functors $\Phi_m^n$ (`phiTruncFunctor`) across all lengths $m \ge 0$. Its
  tensorator is the reassociation `phiTensorIso`.
- `dotBulletBraiding`: the braiding isomorphism $\beta_{\underline{k}, \underline{l}}$ on
  $\dot{U}^n(\mathfrak{gl}_\bullet)$ built by the hexagon recursion `IteratedTensor.braid` from
  Lusztig's generators `braidGenT` ($T_i \mathbf{1}_{\underline{k}}$), and its identification
  `dotBulletBraiding_hom_eq_braidTWord_of_isReduced` with the paper's
  $T_w \mathbf{1}_{\underline{k}\,\underline{l}}$, the product of the $T_i$ along any reduced
  word of the block permutation $w$ (`dotBulletBraiding_hom_eq_braidTWord` for the standard one).
- **Lemma 6.1.3 (`le:natural`)** (`dotBulletBraiding_naturality_left`,
  `dotBulletBraiding_naturality_right`), **Theorem 6.1.4** (`dotUqGlBulletBraidedCategory`), and
  **Theorem 6.2.1 (`th:braiding`)** (`phiBulletBraided`).

This file is where the two halves meet: the braided category $\mathcal{R}ep(\mathrm{SL}_n)$
(`BraidingRepCat`) and the comparison $\Phi_m^n(T_i) = \beta$ on generators
(`BraidingDotStandardBraid`) give Theorem 6.2.1, from which `Braiding` deduces Corollary 6.2.3.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory BraidedCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### Coherence in monoidal and braided categories -/

section BraidingDotHelpers

/-- Conjugation by isomorphisms of objects preserves composition. -/
private theorem conj_comp {C : Type*} [Category* C] {A B D T S R : C} (a : A ≅ T) (b : B ≅ S)
    (d : D ≅ R) (f : T ⟶ S) (g : S ⟶ R) :
    a.hom ≫ (f ≫ g) ≫ d.inv = (a.hom ≫ f ≫ b.inv) ≫ b.hom ≫ g ≫ d.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Naturality in the first variable of a tensorator conjugated by isomorphisms of objects. -/
private theorem conj_whiskerRight_comp {A₁ A₂ T₁ T₂ B S P₁ P₂ Q₁ Q₂ : C} (a₁ : A₁ ≅ T₁)
    (a₂ : A₂ ≅ T₂) (b : B ≅ S) (p₁ : Q₁ ≅ P₁) (p₂ : Q₂ ≅ P₂) (g : T₁ ⟶ T₂) (g' : P₁ ⟶ P₂)
    (μ₁ : T₁ ⊗ S ⟶ P₁) (μ₂ : T₂ ⊗ S ⟶ P₂) (h : g ▷ S ≫ μ₂ = μ₁ ≫ g') :
    (a₁.hom ≫ g ≫ a₂.inv) ▷ B ≫ (a₂.hom ⊗ₘ b.hom) ≫ μ₂ ≫ p₂.inv =
      ((a₁.hom ⊗ₘ b.hom) ≫ μ₁ ≫ p₁.inv) ≫ p₁.hom ≫ g' ≫ p₂.inv := by
  rw [tensorHom_def, tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
  rw [← whisker_exchange_assoc, reassoc_of% h]

/-- Naturality in the second variable of a tensorator conjugated by isomorphisms of objects. -/
private theorem conj_whiskerLeft_comp {A T B₁ B₂ S₁ S₂ P₁ P₂ Q₁ Q₂ : C} (a : A ≅ T)
    (b₁ : B₁ ≅ S₁) (b₂ : B₂ ≅ S₂) (p₁ : Q₁ ≅ P₁) (p₂ : Q₂ ≅ P₂) (g : S₁ ⟶ S₂) (g' : P₁ ⟶ P₂)
    (μ₁ : T ⊗ S₁ ⟶ P₁) (μ₂ : T ⊗ S₂ ⟶ P₂) (h : T ◁ g ≫ μ₂ = μ₁ ≫ g') :
    A ◁ (b₁.hom ≫ g ≫ b₂.inv) ≫ (a.hom ⊗ₘ b₂.hom) ≫ μ₂ ≫ p₂.inv =
      ((a.hom ⊗ₘ b₁.hom) ≫ μ₁ ≫ p₁.inv) ≫ p₁.hom ≫ g' ≫ p₂.inv := by
  rw [tensorHom_def', tensorHom_def']
  simp only [whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_inv_hom_assoc]
  rw [whisker_exchange_assoc, reassoc_of% h]

/-- Associativity of a tensorator conjugated by isomorphisms of objects. -/
private theorem conj_associativity {X Y Z XY YZ W₁ W₂ TX TY TZ TXY TYZ P₁ P₂ : C} (x : X ≅ TX)
    (y : Y ≅ TY) (z : Z ≅ TZ) (xy : XY ≅ TXY) (yz : YZ ≅ TYZ) (w₁ : W₁ ≅ P₁) (w₂ : W₂ ≅ P₂)
    (m₁ : TX ⊗ TY ⟶ TXY) (m₂ : TXY ⊗ TZ ⟶ P₁) (m₃ : TY ⊗ TZ ⟶ TYZ) (m₄ : TX ⊗ TYZ ⟶ P₂)
    (c : P₁ ⟶ P₂) (c' : W₁ ⟶ W₂) (hc : w₁.inv ≫ c' = c ≫ w₂.inv)
    (h : m₁ ▷ TZ ≫ m₂ ≫ c = (α_ TX TY TZ).hom ≫ TX ◁ m₃ ≫ m₄) :
    ((x.hom ⊗ₘ y.hom) ≫ m₁ ≫ xy.inv) ▷ Z ≫ ((xy.hom ⊗ₘ z.hom) ≫ m₂ ≫ w₁.inv) ≫ c' =
      (α_ X Y Z).hom ≫ X ◁ ((y.hom ⊗ₘ z.hom) ≫ m₃ ≫ yz.inv) ≫
        (x.hom ⊗ₘ yz.hom) ≫ m₄ ≫ w₂.inv := by
  have hL : ((x.hom ⊗ₘ y.hom) ≫ m₁ ≫ xy.inv) ▷ Z ≫ ((xy.hom ⊗ₘ z.hom) ≫ m₂ ≫ w₁.inv) ≫ c' =
      ((x.hom ⊗ₘ y.hom) ⊗ₘ z.hom) ≫ (m₁ ▷ TZ ≫ m₂ ≫ c) ≫ w₂.inv := by
    rw [tensorHom_def xy.hom, tensorHom_def (x.hom ⊗ₘ y.hom)]
    simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc, hc]
    rw [← whisker_exchange_assoc]
  have hR : X ◁ ((y.hom ⊗ₘ z.hom) ≫ m₃ ≫ yz.inv) ≫ (x.hom ⊗ₘ yz.hom) ≫ m₄ ≫ w₂.inv =
      (x.hom ⊗ₘ (y.hom ⊗ₘ z.hom)) ≫ (TX ◁ m₃ ≫ m₄) ≫ w₂.inv := by
    rw [tensorHom_def' x.hom yz.hom, tensorHom_def' x.hom (y.hom ⊗ₘ z.hom)]
    simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_inv_hom_assoc]
    rw [whisker_exchange_assoc]
  rw [hL, hR, h]
  simp only [Category.assoc]
  rw [associator_naturality_assoc]

/-- Left unitality of a tensorator conjugated by isomorphisms of objects. -/
private theorem conj_left_unitality {U X TX W P : C} (e : U ≅ 𝟙_ C) (x : X ≅ TX) (w : W ≅ P)
    (m : 𝟙_ C ⊗ TX ⟶ P) (c : P ⟶ TX) (c' : W ⟶ X) (hc : w.inv ≫ c' = c ≫ x.inv)
    (h : m ≫ c = (λ_ TX).hom) :
    (λ_ X).hom = e.inv ▷ X ≫ ((e.hom ⊗ₘ x.hom) ≫ m ≫ w.inv) ≫ c' := by
  rw [tensorHom_def]
  simp only [Category.assoc, hc, inv_hom_whiskerRight_assoc]
  rw [reassoc_of% h]
  simp

/-- Right unitality of a tensorator conjugated by isomorphisms of objects. -/
private theorem conj_right_unitality {U X TX W P : C} (e : U ≅ 𝟙_ C) (x : X ≅ TX) (w : W ≅ P)
    (m : TX ⊗ 𝟙_ C ⟶ P) (c : P ⟶ TX) (c' : W ⟶ X) (hc : w.inv ≫ c' = c ≫ x.inv)
    (h : m ≫ c = (ρ_ TX).hom) :
    (ρ_ X).hom = X ◁ e.inv ≫ ((x.hom ⊗ₘ e.hom) ≫ m ≫ w.inv) ≫ c' := by
  rw [tensorHom_def']
  simp only [Category.assoc, hc, whiskerLeft_inv_hom_assoc]
  rw [reassoc_of% h]
  simp

/-- Compatibility of a tensorator conjugated by isomorphisms of objects with a braiding
conjugated by the same isomorphisms. -/
private theorem conj_braid {X Y TX TY W W' P P' : C} (x : X ≅ TX) (y : Y ≅ TY) (w : W ≅ P)
    (w' : W' ≅ P') (m : TX ⊗ TY ⟶ P) (m' : TY ⊗ TX ⟶ P') (g : P ⟶ P') (b : TX ⊗ TY ⟶ TY ⊗ TX)
    (h : m ≫ g = b ≫ m') :
    ((x.hom ⊗ₘ y.hom) ≫ m ≫ w.inv) ≫ w.hom ≫ g ≫ w'.inv =
      ((x.hom ⊗ₘ y.hom) ≫ b ≫ (y.inv ⊗ₘ x.inv)) ≫ (y.hom ⊗ₘ x.hom) ≫ m' ≫ w'.inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, tensorHom_id, id_whiskerRight, Category.id_comp, reassoc_of% h]

/-- The braiding of two objects $A \otimes \mathbb{1}$ and $B \otimes \mathbb{1}$ built from a
morphism $f : A \otimes B \to B \otimes A$ by the recursion of `fundTensorBraid`, compared with
$f \otimes \mathbb{1}$. -/
private theorem braid_single_coherence {A B : C} (f : A ⊗ B ⟶ B ⊗ A) :
    ((α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (B ⊗ 𝟙_ C)).hom) ≫
        (α_ A B (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (α_ B A (𝟙_ C)).hom =
      ((α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
        A ◁ ((λ_ (B ⊗ 𝟙_ C)).hom ≫ (ρ_ (B ⊗ 𝟙_ C)).inv) ≫
        (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).inv ≫
        ((α_ A B (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (α_ B A (𝟙_ C)).hom ≫
          B ◁ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (α_ B (𝟙_ C) A).inv) ▷ 𝟙_ C ≫
        (α_ (B ⊗ 𝟙_ C) A (𝟙_ C)).hom) ≫
      (α_ B (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫ B ◁ (λ_ (A ⊗ 𝟙_ C)).hom := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hL : (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (B ⊗ 𝟙_ C)).hom ≫
      A ◁ (ρ_ (B ⊗ 𝟙_ C)).inv ≫ (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).inv ≫ (α_ A B (𝟙_ C)).inv ▷ 𝟙_ C =
      (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (B ⊗ 𝟙_ C)).hom ≫ (α_ A B (𝟙_ C)).inv ≫
        (ρ_ ((A ⊗ B) ⊗ 𝟙_ C)).inv := by
    monoidal_coherence
  have hR : (α_ B A (𝟙_ C)).hom ▷ 𝟙_ C ≫ (B ◁ (ρ_ A).hom) ▷ 𝟙_ C ≫
      (B ◁ (λ_ A).inv) ▷ 𝟙_ C ≫ (α_ B (𝟙_ C) A).inv ▷ 𝟙_ C ≫
      (α_ (B ⊗ 𝟙_ C) A (𝟙_ C)).hom ≫ (α_ B (𝟙_ C) (A ⊗ 𝟙_ C)).hom ≫
      B ◁ (λ_ (A ⊗ 𝟙_ C)).hom =
      (ρ_ ((B ⊗ A) ⊗ 𝟙_ C)).hom ≫ (α_ B A (𝟙_ C)).hom := by
    monoidal_coherence
  calc (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (B ⊗ 𝟙_ C)).hom ≫
        (α_ A B (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (α_ B A (𝟙_ C)).hom
      = ((α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫ A ◁ (λ_ (B ⊗ 𝟙_ C)).hom ≫
          (α_ A B (𝟙_ C)).inv ≫ (ρ_ ((A ⊗ B) ⊗ 𝟙_ C)).inv) ≫
        (f ▷ 𝟙_ C) ▷ 𝟙_ C ≫ ((ρ_ ((B ⊗ A) ⊗ 𝟙_ C)).hom ≫ (α_ B A (𝟙_ C)).hom) := by
        simp only [Category.assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
    _ = _ := by rw [← hL, ← hR]; simp only [Category.assoc]

end BraidingDotHelpers

/-! ### The functor $\Phi_\bullet^n$ -/

section PhiBulletFunctor

variable {K : Type u} [Field K]

/-- The labels of an $n$-bounded weight are at most $n$. -/
theorem weightLabel_le {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k) (j : Fin m) :
    weightLabel n k j ≤ n :=
  Int.ofNat_le.mp ((natCast_strandLabel (hk j).left).trans_le (hk j).right)

/-- The object $\Phi_\bullet^n(X)$ of $\mathcal{R}ep(\mathrm{SL}_n)$ is, as a module, the tensor
product $\Phi_m^n(\underline{k})$ of fundamental representations labelled by the weight
$\underline{k}$ of $X$. -/
def phiBulletObjIso (q : K) {n : ℕ}
    (X : DotUqGlBullet K q n) :
    (repFundTensor K q n (weightLabel n X.weight)).obj ≅
      phiObj K q X.len n X.weight :=
  repFundTensorIso q n (weightLabel n X.weight) (weightLabel_le X.isNBounded)

/-- The action of $\Phi_\bullet^n$ on morphisms: $\Phi_m^n$ on morphisms between objects of the
same length $m$, and zero between objects of different lengths. -/
@[expose] def phiBulletMap {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ {X Y : DotUqGlBullet K q n}, (X ⟶ Y) →
      (repFundTensor K q n (weightLabel n X.weight) ⟶
        repFundTensor K q n (weightLabel n Y.weight))
  | _, _, .of hk hl f =>
    ObjectProperty.homMk ((phiBulletObjIso q ⟨_, _, hk⟩).hom ≫
      (phiTruncFunctor hq _ n).map f ≫ (phiBulletObjIso q ⟨_, _, hl⟩).inv)
  | _, _, .zero _ => 0

private theorem phiBulletMap_zero {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ)
    (X Y : DotUqGlBullet K q n) : phiBulletMap hq n (0 : X ⟶ Y) = 0 := by
  by_cases h : X.len = Y.len
  · obtain ⟨m, k, hk⟩ := X
    obtain ⟨m', l, hl⟩ := Y
    obtain rfl : m = m' := h
    rw [← DotUqGlBullet.homOf_zero hk hl]
    apply ObjectProperty.hom_ext
    exact (congrArg (fun g ↦ (phiBulletObjIso q ⟨m, k, hk⟩).hom ≫ g ≫
      (phiBulletObjIso q ⟨m, l, hl⟩).inv) (Functor.map_zero _ _ _)).trans
      ((congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero)
  · rw [← DotUqGlBullet.Hom.zero_eq h]
    rfl

/-- The assembled functor $\Phi_\bullet^n : \dot{U}^n(\mathfrak{gl}_\bullet) \to
\mathcal{R}ep(\mathrm{SL}_n)$ (`arXiv:1210.6437v4`, §6). -/
@[expose] def phiBullet {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    DotUqGlBullet K q n ⥤ RepSLn K q n where
  obj X := repFundTensor K q n (weightLabel n X.weight)
  map f := phiBulletMap hq n f
  map_id X := by
    apply ObjectProperty.hom_ext
    exact (congrArg (fun g ↦ (phiBulletObjIso q X).hom ≫ g ≫ (phiBulletObjIso q X).inv)
      ((phiTruncFunctor hq X.len n).map_id _)).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _))
  map_comp f g := by
    cases f with
    | zero h => exact (phiBulletMap_zero hq n _ _).trans Limits.zero_comp.symm
    | of hk hl f =>
      cases g with
      | zero h => exact (phiBulletMap_zero hq n _ _).trans Limits.comp_zero.symm
      | of _ hp g =>
        apply ObjectProperty.hom_ext
        exact (congrArg (fun g ↦ (phiBulletObjIso q ⟨_, _, hk⟩).hom ≫ g ≫
          (phiBulletObjIso q ⟨_, _, hp⟩).inv) ((phiTruncFunctor hq _ n).map_comp f g)).trans
          (conj_comp _ (phiBulletObjIso q ⟨_, _, hl⟩) _ _ _)

/-- The functor $\Phi_\bullet^n$ is additive. -/
instance phiBullet_additive {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (phiBullet hq n).Additive where
  map_add {X Y f g} := by
    cases f with
    | zero h =>
      obtain rfl := DotUqGlBullet.eq_zero_of_len_ne h g
      rw [DotUqGlBullet.Hom.zero_eq h, add_zero]
      exact ((phiBulletMap_zero hq n X Y).trans (add_zero 0).symm).trans
        (congrArg₂ (· + ·) (phiBulletMap_zero hq n X Y).symm (phiBulletMap_zero hq n X Y).symm)
    | of hk hl f =>
      obtain ⟨g, rfl⟩ := DotUqGlBullet.Hom.exists_of g
      apply ObjectProperty.hom_ext
      exact (congrArg (fun g ↦ (phiBulletObjIso q ⟨_, _, hk⟩).hom ≫ g ≫
        (phiBulletObjIso q ⟨_, _, hl⟩).inv) (Functor.map_add _)).trans
        ((congrArg (_ ≫ ·) (Preadditive.add_comp _ _ _ _ _ _)).trans
          (Preadditive.comp_add _ _ _ _ _ _))

/-- The functor $\Phi_\bullet^n$ is $K$-linear. -/
instance phiBullet_linear {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (phiBullet hq n).Linear K where
  map_smul {X Y} f c := by
    cases f with
    | zero h =>
      rw [DotUqGlBullet.Hom.zero_eq h, smul_zero]
      exact (phiBulletMap_zero hq n X Y).trans
        ((smul_zero c).symm.trans (congrArg (c • ·) (phiBulletMap_zero hq n X Y).symm))
    | of hk hl f =>
      apply ObjectProperty.hom_ext
      exact (congrArg (fun g ↦ (phiBulletObjIso q ⟨_, _, hk⟩).hom ≫ g ≫
        (phiBulletObjIso q ⟨_, _, hl⟩).inv) (Functor.map_smul _ c f)).trans
        ((congrArg (_ ≫ ·) (Linear.smul_comp _ _ _ _ _ _)).trans (Linear.comp_smul _ _ _ _ _ _))

/-- Faithfulness of $\Phi_\bullet^n$ for transcendental $q$ (from Theorem 4.4.1). -/
instance phiBullet_faithful [CharZero K] {q : K}
    (hq : Transcendental ℚ q) (n : ℕ) :
    (phiBullet (isGenericQuantumParameter_of_transcendental hq) n).Faithful where
  map_injective {X Y} f g hfg := by
    cases f with
    | zero h =>
      exact (DotUqGlBullet.Hom.zero_eq h).trans (DotUqGlBullet.eq_zero_of_len_ne h g).symm
    | @of m k l hk hl f =>
      obtain ⟨g, rfl⟩ := DotUqGlBullet.Hom.exists_of g
      have hqg := isGenericQuantumParameter_of_transcendental hq
      have h : (phiBulletObjIso q ⟨m, k, hk⟩).hom ≫ (phiTruncFunctor hqg m n).map f ≫
            (phiBulletObjIso q ⟨m, l, hl⟩).inv =
          (phiBulletObjIso q ⟨m, k, hk⟩).hom ≫ (phiTruncFunctor hqg m n).map g ≫
            (phiBulletObjIso q ⟨m, l, hl⟩).inv :=
        congrArg (fun φ ↦ φ.hom) hfg
      have := phiTruncFunctor_faithful hq m n
      exact congrArg (DotUqGlBullet.homOf hk hl) (Functor.map_injective _
        ((cancel_mono (phiBulletObjIso q ⟨m, l, hl⟩).inv).mp
          ((cancel_epi (phiBulletObjIso q ⟨m, k, hk⟩).hom).mp h)))

end PhiBulletFunctor

/-! ### The monoidal structure of $\Phi_\bullet^n$ -/

section PhiBulletMonoidal

variable {K : Type u} [Field K]

open DotUqGlBullet

/-- The tensorator of $\Phi_\bullet^n$: the reassociation `phiTensorIso` of
$\Phi(\underline{k}) \otimes \Phi(\underline{l})$ into $\Phi(\underline{k}\,\underline{l})$. -/
def phiBulletMuIso {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ)
    (X Y : DotUqGlBullet K q n) :
    (phiBullet hq n).obj X ⊗ (phiBullet hq n).obj Y ≅ (phiBullet hq n).obj (X ⊗ Y) :=
  (repSLnProp K q n).isoMk
    ((phiBulletObjIso q X ⊗ᵢ phiBulletObjIso q Y) ≪≫
      phiTensorIso q n X.weight Y.weight ≪≫ (phiBulletObjIso q (X ⊗ Y)).symm)

/-- The functor $\Phi_\bullet^n$ sends the identification `DotUqGlBullet.isoOfEq` of two equal
objects to the identification `fundTensorCastIso` of their images. -/
private theorem phiBulletObjIso_inv_comp_map_isoOfEq {q : K}
    (hq : IsGenericQuantumParameter q) {n : ℕ} {A B : DotUqGlBullet K q n}
    (h : A = B) (hlen : A.len = B.len)
    (hw : ∀ j, weightLabel n A.weight j = weightLabel n B.weight (Fin.cast hlen j)) :
    (phiBulletObjIso q A).inv ≫ ((phiBullet hq n).map (isoOfEq h).hom).hom =
      (fundTensorCastIso q n hlen _ _ hw).hom ≫ (phiBulletObjIso q B).inv := by
  subst h
  have e : ((phiBullet hq n).map (isoOfEq (rfl : A = A)).hom).hom = 𝟙 _ := by
    rw [isoOfEq_refl]
    exact congrArg (fun φ ↦ φ.hom) ((phiBullet hq n).map_id A)
  rw [e, fundTensorCastIso_refl]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem phiBulletMuIso_natural_left {q : K} (hq : IsGenericQuantumParameter q)
    (n : ℕ) {X₁ X₂ : DotUqGlBullet K q n} (f : X₁ ⟶ X₂) (Y : DotUqGlBullet K q n) :
    (phiBullet hq n).map f ▷ (phiBullet hq n).obj Y ≫ (phiBulletMuIso hq n X₂ Y).hom =
      (phiBulletMuIso hq n X₁ Y).hom ≫ (phiBullet hq n).map (f ▷ Y) := by
  cases f with
  | zero h =>
    have h0 : (DotUqGlBullet.Hom.zero h : X₁ ⟶ X₂) ▷ Y = 0 :=
      (congrArg (· ▷ Y) (DotUqGlBullet.Hom.zero_eq h)).trans
        ((whiskerRightFunctor Y).map_zero X₁ X₂)
    rw [h0, DotUqGlBullet.Hom.zero_eq h, Functor.map_zero, Functor.map_zero, Limits.comp_zero]
    apply ObjectProperty.hom_ext
    -- The underlying morphism of a whiskering in the full subcategory is the whiskering.
    change (0 : _ ⟶ _) ▷ _ ≫ _ = 0
    simp
  | of hk hl f =>
    apply ObjectProperty.hom_ext
    exact conj_whiskerRight_comp _ _ _ _ _ _ _ _ _
      (phiTruncFunctor_map_whiskerRight hq Y.weight f)

private theorem phiBulletMuIso_natural_right {q : K} (hq : IsGenericQuantumParameter q)
    (n : ℕ) (X : DotUqGlBullet K q n) {Y₁ Y₂ : DotUqGlBullet K q n} (g : Y₁ ⟶ Y₂) :
    (phiBullet hq n).obj X ◁ (phiBullet hq n).map g ≫ (phiBulletMuIso hq n X Y₂).hom =
      (phiBulletMuIso hq n X Y₁).hom ≫ (phiBullet hq n).map (X ◁ g) := by
  cases g with
  | zero h =>
    have h0 : X ◁ (DotUqGlBullet.Hom.zero h : Y₁ ⟶ Y₂) = 0 :=
      (congrArg (X ◁ ·) (DotUqGlBullet.Hom.zero_eq h)).trans
        ((whiskerLeftFunctor X).map_zero Y₁ Y₂)
    rw [h0, DotUqGlBullet.Hom.zero_eq h, Functor.map_zero, Functor.map_zero, Limits.comp_zero]
    apply ObjectProperty.hom_ext
    -- The underlying morphism of a whiskering in the full subcategory is the whiskering.
    change _ ◁ (0 : _ ⟶ _) ≫ _ = 0
    simp
  | of hk hl g =>
    apply ObjectProperty.hom_ext
    exact conj_whiskerLeft_comp _ _ _ _ _ _ _ _ _
      (phiTruncFunctor_map_whiskerLeft hq X.weight g)

private theorem phiBulletMuIso_associativity {q : K} (hq : IsGenericQuantumParameter q)
    (n : ℕ) (X Y Z : DotUqGlBullet K q n) :
    (phiBulletMuIso hq n X Y).hom ▷ (phiBullet hq n).obj Z ≫ (phiBulletMuIso hq n (X ⊗ Y) Z).hom ≫
        (phiBullet hq n).map (α_ X Y Z).hom =
      (α_ ((phiBullet hq n).obj X) ((phiBullet hq n).obj Y) ((phiBullet hq n).obj Z)).hom ≫
        (phiBullet hq n).obj X ◁ (phiBulletMuIso hq n Y Z).hom ≫
        (phiBulletMuIso hq n X (Y ⊗ Z)).hom := by
  apply ObjectProperty.hom_ext
  exact conj_associativity (phiBulletObjIso q X) (phiBulletObjIso q Y) (phiBulletObjIso q Z)
    (phiBulletObjIso q (X ⊗ Y)) (phiBulletObjIso q (Y ⊗ Z)) (phiBulletObjIso q ((X ⊗ Y) ⊗ Z))
    (phiBulletObjIso q (X ⊗ Y ⊗ Z)) (phiTensorIso q n X.weight Y.weight).hom
    (phiTensorIso q n (glPrepend X.weight Y.weight) Z.weight).hom
    (phiTensorIso q n Y.weight Z.weight).hom
    (phiTensorIso q n X.weight (glPrepend Y.weight Z.weight)).hom
    (phiObjAssocIso q n X.weight Y.weight Z.weight).hom
    ((phiBullet hq n).map (α_ X Y Z).hom).hom
    (phiBulletObjIso_inv_comp_map_isoOfEq hq (tensorObj_assoc X Y Z) _ _)
    (phiTensorIso_assoc n X.weight Y.weight Z.weight)

/-- The unit isomorphism of $\Phi_\bullet^n$. -/
private def phiBulletEpsIso {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    𝟙_ (RepSLn K q n) ≅ (phiBullet hq n).obj (𝟙_ (DotUqGlBullet K q n)) :=
  Iso.refl _

private theorem phiBulletMuIso_left_unitality {q : K} (hq : IsGenericQuantumParameter q)
    (n : ℕ) (X : DotUqGlBullet K q n) :
    (λ_ ((phiBullet hq n).obj X)).hom =
      (phiBulletEpsIso hq n).hom ▷ (phiBullet hq n).obj X ≫ (phiBulletMuIso hq n (𝟙_ _) X).hom ≫
        (phiBullet hq n).map (λ_ X).hom := by
  apply ObjectProperty.hom_ext
  exact conj_left_unitality (phiBulletObjIso q (𝟙_ _)) (phiBulletObjIso q X)
    (phiBulletObjIso q X) (λ_ (phiObj K q X.len n X.weight)).hom (𝟙 _)
    ((phiBullet hq n).map (λ_ X).hom).hom
    ((phiBulletObjIso_inv_comp_map_isoOfEq hq (tensorUnit_tensorObj X) rfl fun _ ↦ rfl).trans
      (congrArg (· ≫ _) (congrArg Iso.hom (fundTensorCastIso_refl n _ _))))
    (Category.comp_id _)

private theorem phiBulletMuIso_right_unitality {q : K} (hq : IsGenericQuantumParameter q)
    (n : ℕ) (X : DotUqGlBullet K q n) :
    (ρ_ ((phiBullet hq n).obj X)).hom =
      (phiBullet hq n).obj X ◁ (phiBulletEpsIso hq n).hom ≫ (phiBulletMuIso hq n X (𝟙_ _)).hom ≫
        (phiBullet hq n).map (ρ_ X).hom := by
  apply ObjectProperty.hom_ext
  exact conj_right_unitality (phiBulletObjIso q (𝟙_ _)) (phiBulletObjIso q X)
    (phiBulletObjIso q (X ⊗ 𝟙_ _))
    (phiTensorIso q n X.weight (𝟙_ (DotUqGlBullet K q n)).weight).hom
    (phiObjZeroRightIso q n X.weight _).hom
    ((phiBullet hq n).map (ρ_ X).hom).hom
    (phiBulletObjIso_inv_comp_map_isoOfEq hq (tensorObj_tensorUnit X) _ _)
    (phiTensorIso_zero_right n X.weight _)

/-- The strong monoidal structure of $\Phi_\bullet^n$, with tensorator `phiBulletMuIso`. -/
def phiBulletCoreMonoidal {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (phiBullet hq n).CoreMonoidal where
  εIso := phiBulletEpsIso hq n
  μIso := phiBulletMuIso hq n
  μIso_hom_natural_left f Y := phiBulletMuIso_natural_left hq n f Y
  μIso_hom_natural_right X g := phiBulletMuIso_natural_right hq n X g
  associativity X Y Z := phiBulletMuIso_associativity hq n X Y Z
  left_unitality X := phiBulletMuIso_left_unitality hq n X
  right_unitality X := phiBulletMuIso_right_unitality hq n X

/-- The functor $\Phi_\bullet^n$ is strong monoidal, with tensorator `phiBulletMuIso`. -/
instance phiBulletMonoidal {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (phiBullet hq n).Monoidal :=
  (phiBulletCoreMonoidal hq n).toMonoidal

end PhiBulletMonoidal

/-! ### The braiding of $\dot{U}^n(\mathfrak{gl}_\bullet)$ -/

section DotBulletBraiding

variable {K : Type u} [Field K]

open DotUqGlBullet

/-- The object $(a)$ of $\dot{U}^n(\mathfrak{gl}_\bullet)$ of length one, for $0 \le a \le n$. -/
@[expose] def dotBulletSingle (q : K) {n : ℕ} (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n) :
    DotUqGlBullet K q n :=
  ⟨1, fun _ ↦ a, fun _ ↦ ha⟩

/-- The object $(k_2, \dots, k_{m+1})$ of $\dot{U}^n(\mathfrak{gl}_\bullet)$ obtained by removing
the first entry of the weight $(k_1, \dots, k_{m+1})$. -/
@[expose] def dotBulletTail (q : K) {m n : ℕ} (w : GlWeight (m + 1)) (hw : IsNBounded n w) :
    DotUqGlBullet K q n :=
  ⟨m, fun j ↦ w j.succ, fun j ↦ hw j.succ⟩

/-- A weight of positive length is the concatenation of its first entry and its tail. -/
theorem dotBulletSingle_tensor_dotBulletTail (q : K) {m n : ℕ} (w : GlWeight (m + 1))
    (hw : IsNBounded n w) :
    (⟨m + 1, w, hw⟩ : DotUqGlBullet K q n) =
      dotBulletSingle q (w 0) (hw 0) ⊗ dotBulletTail q w hw :=
  ext_of_apply rfl fun j ↦ by cases j using Fin.cases <;> rfl

/-- A weight of length zero is the unit object. -/
theorem eq_tensorUnit_of_len_zero (q : K) {n : ℕ} (w : GlWeight 0) (hw : IsNBounded n w) :
    (⟨0, w, hw⟩ : DotUqGlBullet K q n) = 𝟙_ (DotUqGlBullet K q n) :=
  ext_of_apply rfl fun j ↦ j.elim0

/-- The identification of a weight $(k_1, \dots, k_{m+1})$ of positive length with the
concatenation $(k_1) \otimes (k_2, \dots, k_{m+1})$ of its first entry and its tail. -/
def dotBulletConsIso (q : K) {m n : ℕ} (w : GlWeight (m + 1)) (hw : IsNBounded n w) :
    (⟨m + 1, w, hw⟩ : DotUqGlBullet K q n) ≅
      dotBulletSingle q (w 0) (hw 0) ⊗ dotBulletTail q w hw :=
  isoOfEq (dotBulletSingle_tensor_dotBulletTail q w hw)

/-- The identification of a weight of length zero with the unit object. -/
def dotBulletNilIso (q : K) {n : ℕ} (w : GlWeight 0) (hw : IsNBounded n w) :
    (⟨0, w, hw⟩ : DotUqGlBullet K q n) ≅ 𝟙_ (DotUqGlBullet K q n) :=
  isoOfEq (eq_tensorUnit_of_len_zero q w hw)

/-- The simple reflection exchanges the two entries of a weight of length two. -/
private theorem glPrepend_single_eq_swapWeight (a b : ℤ) :
    glPrepend (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ a) =
      swapWeight ⟨0, Nat.zero_lt_one⟩ (glPrepend (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) := by
  funext j
  fin_cases j <;> rfl

/-- The braiding $T_1 \mathbf{1}_{(a, b)} : (a) \otimes (b) \cong (b) \otimes (a)$ of two objects
of length one (`arXiv:1210.6437v4`, §6.1). It is invertible by Lemma 6.1.2. -/
def dotBulletBraidSingle [CharZero K] {q : K} (hq : Transcendental ℚ q) (v : Kˣ) {n : ℕ}
    (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ n) (hb : 0 ≤ b ∧ b ≤ n) :
    dotBulletSingle q a ha ⊗ dotBulletSingle q b hb ≅
      dotBulletSingle q b hb ⊗ dotBulletSingle q a ha :=
  have hab : IsNBounded n (glPrepend (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) :=
    isNBounded_glPrepend (fun _ ↦ ha) (fun _ ↦ hb)
  have hba : IsNBounded n (glPrepend (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ a)) :=
    isNBounded_glPrepend (fun _ ↦ hb) (fun _ ↦ ha)
  haveI : IsIso (braidGenT (q := q) v (n := n) ⟨0, Nat.zero_lt_one⟩
      (glPrepend (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b))
      (glPrepend (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ a))) :=
    isIso_braidGenT hq v ⟨0, Nat.zero_lt_one⟩ (glPrepend_single_eq_swapWeight a b)
  { hom := homOf hab hba (braidGenT v ⟨0, Nat.zero_lt_one⟩ _ _)
    inv := homOf hba hab (inv (braidGenT v ⟨0, Nat.zero_lt_one⟩ _ _))
    hom_inv_id := (homOf_comp hab hba hab _ _).symm.trans
      (congrArg (homOf hab hab) (IsIso.hom_inv_id _))
    inv_hom_id := (homOf_comp hba hab hba _ _).symm.trans
      (congrArg (homOf hba hba) (IsIso.inv_hom_id _)) }

/-- The labels $a$ with $0 \le a \le n$ of the objects $(a)$ of length one of
$\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
abbrev BoundedLabel (n : ℕ) : Type := {a : ℤ // 0 ≤ a ∧ a ≤ (n : ℤ)}

/-- The objects of $\dot{U}^n(\mathfrak{gl}_\bullet)$ as iterated tensor products of the objects
$(a)$ of length one: the tuple $(k_1, \dots, k_m)$ of labels gives the object of weight
$(k_1, \dots, k_m)$. -/
@[expose, reducible] def dotBulletIterated (q : K) (n : ℕ) :
    IteratedTensor fun a : BoundedLabel n ↦ dotBulletSingle (K := K) q a.val a.property where
  obj {m} k := ⟨m, fun j ↦ (k j).val, fun j ↦ (k j).property⟩
  nilIso _ := dotBulletNilIso q _ _
  consIso _ := dotBulletConsIso q _ _

/-- The tuple of labels of an object of $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
@[expose] def DotUqGlBullet.labels {q : K} {n : ℕ} (X : DotUqGlBullet K q n) :
    Fin X.len → BoundedLabel n :=
  fun j ↦ ⟨X.weight j, X.isNBounded j⟩

/-- The family of braidings $T_1 \mathbf{1}_{(a, b)}$ of the objects of length one, indexed by
their labels. -/
def dotBulletCrossing [CharZero K] {q : K} (hq : Transcendental ℚ q) (v : Kˣ) {n : ℕ}
    (a b : BoundedLabel n) :
    dotBulletSingle (K := K) q a.val a.property ⊗ dotBulletSingle q b.val b.property ≅
      dotBulletSingle q b.val b.property ⊗ dotBulletSingle q a.val a.property :=
  dotBulletBraidSingle hq v a.val b.val a.property b.property

/-- The braiding of an object $(a)$ of length one with an object $Y$: the braiding
`IteratedTensor.braidOne` of the family `dotBulletCrossing`, which moves $(a)$ past the entries
of $Y$ one at a time. -/
def dotBulletBraidOne [CharZero K] {q : K} (hq : Transcendental ℚ q) (v : Kˣ) {n : ℕ}
    (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n) {m : ℕ} (w : GlWeight m) (hw : IsNBounded n w) :
    dotBulletSingle q a ha ⊗ ⟨m, w, hw⟩ ≅ ⟨m, w, hw⟩ ⊗ dotBulletSingle q a ha :=
  (dotBulletIterated q n).braidOne (dotBulletCrossing hq v) ⟨a, ha⟩ fun j ↦ ⟨w j, hw j⟩

/-- The braiding $\beta_{\underline{k}, \underline{l}} : \underline{k} \otimes \underline{l}
\cong \underline{l} \otimes \underline{k}$ of $\dot{U}^n(\mathfrak{gl}_\bullet)$
(`arXiv:1210.6437v4`, §6.1). The paper defines it as $T_w \mathbf{1}_{\underline{k}\,
\underline{l}}$ for the permutation $w$ moving the first block of strands past the second. Here
it is the braiding `IteratedTensor.braid` of iterated tensor products, built by recursion on the
lengths of $\underline{k}$ and $\underline{l}$ through the two hexagon identities from the
braidings $T_1 \mathbf{1}_{(a, b)}$ (`braidGenT`) of two objects of length one
(`dotBulletCrossing`, `dotBulletBraidSingle`). The theorem `dotBulletBraiding_hom_eq_braidTWord`
identifies it with the paper's $T_w \mathbf{1}_{\underline{k}\,\underline{l}}$: the product
`DotUqGlBullet.braidTWord` of the generators `braidGenT` of $\dot{U}^n(\mathfrak{gl}_{m+p})$
along the reduced word `DotUqGlBullet.blockWord` of $w$. -/
def dotBulletBraiding [CharZero K] {q : K} (hq : Transcendental ℚ q) (v : Kˣ) {n : ℕ}
    (X Y : DotUqGlBullet K q n) : X ⊗ Y ≅ Y ⊗ X :=
  (dotBulletIterated q n).braid (dotBulletCrossing hq v) X.labels Y.labels

/-- `dotBulletBraiding` is the braiding `IteratedTensor.braid` of the family
`dotBulletCrossing`. -/
theorem dotBulletBraiding_eq_braid [CharZero K] {q : K} (hq : Transcendental ℚ q) (v : Kˣ)
    {n : ℕ} (X Y : DotUqGlBullet K q n) :
    dotBulletBraiding hq v X Y =
      (dotBulletIterated q n).braid (dotBulletCrossing hq v) X.labels Y.labels := by
  rfl

/-! ### Comparison with the braiding of $\mathcal{R}ep(\mathrm{SL}_n)$

The lemma `phiTruncFunctor_map_braidGenT_pair` is the only place where this file uses the formula
`phiTruncFunctor_map_braidGenT` for $\Phi_m^n$ on the generators $T_i \mathbf{1}_{\underline{k}}$.
-/

/-- $\Phi_2^n$ sends the braiding generator $T_1 \mathbf{1}_{(a, b)}$ to the $R$-matrix braiding
of $\Lambda_q^a \otimes \Lambda_q^b$. -/
private theorem phiTruncFunctor_map_braidGenT_pair {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} (a b : ℤ) :
    (phiTruncFunctor hq (1 + 1) n).map (braidGenT v ⟨0, Nat.zero_lt_one⟩
        (glPrepend (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b))
        (glPrepend (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ a))) =
      (α_ (fundObj K q n (strandLabel n a))
          (fundObj K q n (strandLabel n b)) (𝟙_ _)).inv ≫
        (fundBraid hq v n (strandLabel n a) (strandLabel n b)).hom ▷ 𝟙_ _ ≫
        (α_ (fundObj K q n (strandLabel n b))
          (fundObj K q n (strandLabel n a)) (𝟙_ _)).hom := by
  refine (phiTruncFunctor_map_braidGenT hq v _ _ _).trans ?_
  refine (fundTensorAdj_head n (fundBraidHom hq v n) _ _ _).trans ?_
  have e : ∀ k l : Fin 0 → ℕ,
      fundBraidHom hq v n (strandLabel n a) (strandLabel n b) (strandLabel n b) (strandLabel n a) ⊗ₘ
          fundTensorId q n k l =
        (fundBraid hq v n (strandLabel n a) (strandLabel n b)).hom ▷ 𝟙_ _ := fun k l ↦ by
    rw [fundBraidHom_swap, fundTensorId_fin_zero]
    exact tensorHom_id _ _
  exact congrArg (fun g ↦ _ ≫ g ≫ _) (e _ _)

/-- The tensorator of $\Phi$ intertwines $\Phi_2^n(T_1 \mathbf{1}_{(a, b)})$ with the braiding
`fundTensorBraid` of $\Phi((a))$ and $\Phi((b))$. -/
private theorem phiTensorIso_comp_map_braidGenT {q : K}
    (hq : IsGenericQuantumParameter q) (v : Kˣ) {n : ℕ} (a b : ℤ) :
    (phiTensorIso q n (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)).hom ≫
        (phiTruncFunctor hq (1 + 1) n).map (braidGenT v ⟨0, Nat.zero_lt_one⟩
          (glPrepend (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b))
          (glPrepend (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ a))) =
      (fundTensorBraid hq v n (weightLabel n fun _ : Fin 1 ↦ a)
          (weightLabel n fun _ : Fin 1 ↦ b)).hom ≫
        (phiTensorIso q n (fun _ : Fin 1 ↦ b) (fun _ : Fin 1 ↦ a)).hom := by
  rw [phiTruncFunctor_map_braidGenT_pair hq v a b, fundTensorBraid_succ_hom,
    fundTensorBraid_zero_hom, fundTensorBraidOne_succ_hom, fundTensorBraidOne_zero_hom]
  exact braid_single_coherence (fundBraid hq v n (strandLabel n a) (strandLabel n b)).hom

private theorem phiBullet_map_dotBulletBraidSingle [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) (a b : ℤ)
    (ha : 0 ≤ a ∧ a ≤ n) (hb : 0 ≤ b ∧ b ≤ n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    letI := repSLnBraidedCategory hq hv
    Functor.LaxMonoidal.μ (phiBullet hqg n) (dotBulletSingle q a ha)
          (dotBulletSingle q b hb) ≫
        (phiBullet hqg n).map (dotBulletBraidSingle hq v a b ha hb).hom =
      (β_ ((phiBullet hqg n).obj (dotBulletSingle q a ha))
            ((phiBullet hqg n).obj (dotBulletSingle q b hb))).hom ≫
        Functor.LaxMonoidal.μ (phiBullet hqg n) (dotBulletSingle q b hb)
          (dotBulletSingle q a ha) := by
  intro hqg
  let _ := repSLnBraidedCategory hq hv
  have hβ : (β_ ((phiBullet hqg n).obj (dotBulletSingle q a ha))
        ((phiBullet hqg n).obj (dotBulletSingle q b hb))).hom.hom =
      ((phiBulletObjIso q (dotBulletSingle q a ha)).hom ⊗ₘ
          (phiBulletObjIso q (dotBulletSingle q b hb)).hom) ≫
        (fundTensorBraid hqg v n (weightLabel n fun _ : Fin 1 ↦ a)
          (weightLabel n fun _ : Fin 1 ↦ b)).hom ≫
        ((phiBulletObjIso q (dotBulletSingle q b hb)).inv ⊗ₘ
          (phiBulletObjIso q (dotBulletSingle q a ha)).inv) := by
    rw [repSLnBraidedCategory_braiding hq hv]
    exact repSLnBraiding_repFundTensor hq hv _ _ (weightLabel_le fun _ ↦ ha)
      (weightLabel_le fun _ ↦ hb)
  apply ObjectProperty.hom_ext
  exact (conj_braid (phiBulletObjIso q (dotBulletSingle q a ha))
      (phiBulletObjIso q (dotBulletSingle q b hb)) _ _ _ _ _ _
      (phiTensorIso_comp_map_braidGenT hqg v a b)).trans
    (congrArg (· ≫ (phiBulletMuIso hqg n (dotBulletSingle q b hb)
        (dotBulletSingle q a ha)).hom.hom) hβ.symm)

/-- **Theorem 6.2.1 (`th:braiding`, braiding preservation)**: $\Phi_\bullet^n$ sends the braiding
`dotBulletBraiding` of $\dot{U}^n(\mathfrak{gl}_\bullet)$ to the $R$-matrix braiding of
$\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem phiBullet_map_dotBulletBraiding [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X Y : DotUqGlBullet K q n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    letI := repSLnBraidedCategory hq hv
    Functor.LaxMonoidal.μ (phiBullet hqg n) X Y ≫
        (phiBullet hqg n).map (dotBulletBraiding hq v X Y).hom =
      (β_ ((phiBullet hqg n).obj X) ((phiBullet hqg n).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (phiBullet hqg n) Y X :=
  letI := repSLnBraidedCategory hq hv
  (dotBulletIterated q n).map_braid_eq_braiding (c := dotBulletCrossing hq v) (phiBullet _ n)
    (fun a b ↦ phiBullet_map_dotBulletBraidSingle hq hv a.val b.val a.property b.property)
    X.labels Y.labels

/-- **Theorem 6.1.4** (`arXiv:1210.6437v4`, §6.1): the braiding `dotBulletBraiding` makes
$\dot{U}^n(\mathfrak{gl}_\bullet)$ a braided monoidal category, for any choice of $v$ with
$v^n = q$. -/
@[expose, instance_reducible]
def dotUqGlBulletBraidedCategory [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) :
    BraidedCategory (DotUqGlBullet K q n) :=
  letI := repSLnBraidedCategory hq hv
  letI := phiBullet_faithful hq n
  BraidedCategory.ofFaithful (phiBullet (isGenericQuantumParameter_of_transcendental hq) n)
    (dotBulletBraiding hq v) (phiBullet_map_dotBulletBraiding hq hv)

/-- **Lemma 6.1.3 (`le:natural`)**, naturality in the first argument: the braiding
`dotBulletBraiding` of $\dot{U}^n(\mathfrak{gl}_\bullet)$ commutes with every morphism
$f : X_1 \to X_2$. -/
theorem dotBulletBraiding_naturality_left [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    {X₁ X₂ : DotUqGlBullet K q n} (f : X₁ ⟶ X₂) (Y : DotUqGlBullet K q n) :
    (f ▷ Y) ≫ (dotBulletBraiding hq v X₂ Y).hom =
      (dotBulletBraiding hq v X₁ Y).hom ≫ (Y ◁ f) :=
  (dotUqGlBulletBraidedCategory hq hv).braiding_naturality_left f Y

/-- **Lemma 6.1.3 (`le:natural`)**, naturality in the second argument: the braiding
`dotBulletBraiding` of $\dot{U}^n(\mathfrak{gl}_\bullet)$ commutes with every morphism
$g : Y_1 \to Y_2$. -/
theorem dotBulletBraiding_naturality_right [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X : DotUqGlBullet K q n) {Y₁ Y₂ : DotUqGlBullet K q n} (g : Y₁ ⟶ Y₂) :
    (X ◁ g) ≫ (dotBulletBraiding hq v X Y₂).hom =
      (dotBulletBraiding hq v X Y₁).hom ≫ (g ▷ X) :=
  (dotUqGlBulletBraidedCategory hq hv).braiding_naturality_right X g

/-- **Theorem 6.2.1 (`th:braiding`)**: the functor
$\Phi_\bullet^n : \dot{U}^n(\mathfrak{gl}_\bullet) \to \mathcal{R}ep(\mathrm{SL}_n)$
is a braided monoidal functor. -/
@[instance_reducible]
def phiBulletBraided [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q) :
    letI := dotUqGlBulletBraidedCategory hq hv
    letI := repSLnBraidedCategory hq hv
    (phiBullet (isGenericQuantumParameter_of_transcendental hq) n).Braided :=
  letI := dotUqGlBulletBraidedCategory hq hv
  letI := repSLnBraidedCategory hq hv
  { braided := phiBullet_map_dotBulletBraiding hq hv }

/-! ### The braiding as a product of the generators $T_i$

The paper defines $\beta_{\underline{k}, \underline{l}} = T_w \mathbf{1}_{\underline{k}\,
\underline{l}}$ for the permutation $w$ moving the first block of strands past the second. The
theorems of this section identify the recursively defined `dotBulletBraiding` with the product
`DotUqGlBullet.braidTWord` of the generators $T_i$ (`braidGenT`) along the reduced word
`DotUqGlBullet.blockWord` of $w$. -/

/-- The braiding of two objects of length one is the generator $T_1 \mathbf{1}_{(a, b)}$. -/
theorem dotBulletBraidSingle_hom [CharZero K] {q : K} (hq : Transcendental ℚ q) (v : Kˣ) {n : ℕ}
    (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ n) (hb : 0 ≤ b ∧ b ≤ n) :
    (dotBulletBraidSingle hq v a b ha hb).hom =
      braidT v 0 (dotBulletSingle q a ha ⊗ dotBulletSingle q b hb)
        (dotBulletSingle q b hb ⊗ dotBulletSingle q a ha) :=
  (braidT_of v (Nat.lt_add_one 1) _ _).symm

/-- The simple reflection $s_1$ exchanges two objects of length one. -/
private theorem swap_dotBulletSingle_tensor (q : K) {n : ℕ} (a b : ℤ) (ha : 0 ≤ a ∧ a ≤ n)
    (hb : 0 ≤ b ∧ b ≤ n) :
    swap 0 (dotBulletSingle q a ha ⊗ dotBulletSingle q b hb) =
      dotBulletSingle q b hb ⊗ dotBulletSingle q a ha :=
  (swap_of (Nat.lt_add_one 1) _).trans
    (ext_of_apply rfl fun j ↦ (congrFun (glPrepend_single_eq_swapWeight a b) j).symm)

/-- The simple reflection $s_1$ moves an object $(a)$ of length one past the first entry of a
weight of positive length. -/
private theorem swap_dotBulletSingle_tensor_cons (q : K) {m n : ℕ} (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n)
    (w : GlWeight (m + 1)) (hw : IsNBounded n w) :
    swap 0 (dotBulletSingle q a ha ⊗ ⟨m + 1, w, hw⟩) =
      dotBulletSingle q (w 0) (hw 0) ⊗ (dotBulletSingle q a ha ⊗ dotBulletTail q w hw) := by
  rw [dotBulletSingle_tensor_dotBulletTail q w hw]
  exact (congrArg (swap 0) (tensorObj_assoc _ _ _).symm).trans
    ((swap_tensor_left (Nat.lt_add_one 1) _).trans
      ((congrArg (· ⊗ dotBulletTail q w hw) (swap_dotBulletSingle_tensor q a (w 0) ha (hw 0))).trans
        (tensorObj_assoc _ _ _)))

/-- The word $s_1 s_2 \cdots s_m$ moves an object $(a)$ of length one past a weight of length
$m$. -/
theorem swapWord_range_dotBulletSingle_tensor (q : K) {n : ℕ} (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n) :
    ∀ {m : ℕ} (w : GlWeight m) (hw : IsNBounded n w),
      swapWord (List.range m) (dotBulletSingle q a ha ⊗ ⟨m, w, hw⟩) =
        (⟨m, w, hw⟩ : DotUqGlBullet K q n) ⊗ dotBulletSingle q a ha
  | 0, w, hw => by
    rw [List.range_zero, swapWord, eq_tensorUnit_of_len_zero q w hw]
    exact tensorObj_tensorUnit _
  | m + 1, w, hw => by
    rw [List.range_succ_eq_map, swapWord, swap_dotBulletSingle_tensor_cons, map_succ_eq_map_one_add]
    exact (swapWord_tensor_right (dotBulletSingle q (w 0) (hw 0)) _ _).trans
      ((congrArg (dotBulletSingle q (w 0) (hw 0) ⊗ ·)
        (swapWord_range_dotBulletSingle_tensor q a ha (fun j ↦ w j.succ) fun j ↦ hw j.succ)).trans
        ((tensorObj_assoc _ _ _).symm.trans (congrArg (· ⊗ dotBulletSingle q a ha)
          (dotBulletSingle_tensor_dotBulletTail q w hw).symm)))

/-- The structural morphisms of $\dot{U}^n(\mathfrak{gl}_\bullet)$ are identifications of equal
objects. -/
private theorem exists_eq_isoOfEq_of_isStructural {q : K} {n : ℕ} {A B : DotUqGlBullet K q n}
    {f : A ⟶ B} (hf : (dotBulletIterated q n).IsStructural f) :
    ∃ h : A = B, f = (isoOfEq h).hom := by
  induction hf with
  | id A => exact ⟨rfl, (congrArg Iso.hom (isoOfEq_refl A rfl)).symm⟩
  | associator_hom A B D => exact ⟨tensorObj_assoc A B D, rfl⟩
  | associator_inv A B D => exact ⟨(tensorObj_assoc A B D).symm, isoOfEq_inv _⟩
  | leftUnitor_hom A => exact ⟨tensorUnit_tensorObj A, rfl⟩
  | leftUnitor_inv A => exact ⟨(tensorUnit_tensorObj A).symm, isoOfEq_inv _⟩
  | rightUnitor_hom A => exact ⟨tensorObj_tensorUnit A, rfl⟩
  | rightUnitor_inv A => exact ⟨(tensorObj_tensorUnit A).symm, isoOfEq_inv _⟩
  | nilIso_hom k => exact ⟨eq_tensorUnit_of_len_zero q _ _, rfl⟩
  | nilIso_inv k => exact ⟨(eq_tensorUnit_of_len_zero q _ _).symm, isoOfEq_inv _⟩
  | consIso_hom k =>
    exact ⟨dotBulletSingle_tensor_dotBulletTail q (fun j ↦ (k j).val) fun j ↦ (k j).property, rfl⟩
  | consIso_inv k =>
    exact ⟨(dotBulletSingle_tensor_dotBulletTail q (fun j ↦ (k j).val)
      fun j ↦ (k j).property).symm, isoOfEq_inv _⟩
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨h₁, rfl⟩ := ih₁
    obtain ⟨h₂, rfl⟩ := ih₂
    exact ⟨h₁.trans h₂, isoOfEq_hom_comp_isoOfEq_hom h₁ h₂⟩
  | whiskerLeft Z _ ih =>
    obtain ⟨h, rfl⟩ := ih
    exact ⟨congrArg (Z ⊗ ·) h, whiskerLeft_isoOfEq_hom Z h⟩
  | whiskerRight Z _ ih =>
    obtain ⟨h, rfl⟩ := ih
    exact ⟨congrArg (· ⊗ Z) h, isoOfEq_hom_whiskerRight h Z⟩

/-- A product of the crossings $T_1 \mathbf{1}_{(a, b)}$ along a word $w$, in the sense of
`IteratedTensor.IsWordProduct`, is the product `DotUqGlBullet.braidTWord` of the generators $T_i$
along $w$; the letters of $w$ are indices of its source, and $w$ sends its source to its
target. -/
private theorem eq_braidTWord_of_isWordProduct [CharZero K] {q : K} (hq : Transcendental ℚ q)
    (v : Kˣ) {n : ℕ} {w : List ℕ} {A B : DotUqGlBullet K q n} {f : A ⟶ B}
    (hf : (dotBulletIterated q n).IsWordProduct (dotBulletCrossing hq v) w f) :
    (∀ i ∈ w, i + 1 < A.len) ∧ B = swapWord w A ∧ f = braidTWord v w A B := by
  induction hf with
  | structural hf =>
    obtain ⟨h, rfl⟩ := exists_eq_isoOfEq_of_isStructural hf
    exact ⟨fun i hi ↦ absurd hi List.not_mem_nil, h.symm, (braidTWord_nil_of_eq v h).symm⟩
  | crossing a b =>
    refine ⟨fun i hi ↦ ?_,
      (swap_dotBulletSingle_tensor q a.val b.val a.property b.property).symm,
      (dotBulletBraidSingle_hom hq v a.val b.val a.property b.property).trans
        (braidTWord_singleton v 0 _ _).symm⟩
    rw [List.mem_singleton.mp hi]
    exact Nat.lt_add_one 1
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨hb₁, rfl, rfl⟩ := ih₁
    obtain ⟨hb₂, rfl, rfl⟩ := ih₂
    refine ⟨fun i hi ↦ ?_, (swapWord_append _ _ _).symm, (braidTWord_append v _ _ _ rfl).symm⟩
    rcases List.mem_append.mp hi with h | h
    · exact hb₁ i h
    · exact (hb₂ i h).trans_eq (swapWord_len _ _)
  | whiskerLeft a _ ih =>
    obtain ⟨hb, rfl, rfl⟩ := ih
    refine ⟨fun i hi ↦ ?_, (swapWord_tensor_right _ _ _).symm, whiskerLeft_braidTWord v _ hb rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    rw [tensor_len]
    exact (Nat.add_right_comm 1 j 1).trans_lt
      ((Nat.add_comm _ _).trans_lt (Nat.add_lt_add_right (hb j hj) 1))
  | whiskerRight Z _ ih =>
    obtain ⟨hb, rfl, rfl⟩ := ih
    refine ⟨fun i hi ↦ ?_, (swapWord_tensor_left hb Z).symm, braidTWord_whiskerRight v Z hb rfl⟩
    rw [tensor_len]
    exact Nat.lt_add_left _ (hb i hi)

/-- The braiding of an object $(a)$ of length one with a weight of length $m$ is the product
$T_m \cdots T_2 T_1 \mathbf{1}_{(a)\,\underline{k}}$ of the generators `braidGenT` moving the
strand $a$ past the entries of $\underline{k}$ one at a time. -/
theorem dotBulletBraidOne_hom_eq_braidTWord [CharZero K] {q : K} (hq : Transcendental ℚ q)
    (v : Kˣ) {n : ℕ} (a : ℤ) (ha : 0 ≤ a ∧ a ≤ n) {m : ℕ} (w : GlWeight m)
    (hw : IsNBounded n w) :
    (dotBulletBraidOne hq v a ha w hw).hom =
      braidTWord v (List.range m) (dotBulletSingle q a ha ⊗ ⟨m, w, hw⟩)
        (⟨m, w, hw⟩ ⊗ dotBulletSingle q a ha) :=
  (eq_braidTWord_of_isWordProduct hq v ((dotBulletIterated q n).isWordProduct_braidOne
    (dotBulletCrossing hq v) ⟨a, ha⟩ fun j ↦ ⟨w j, hw j⟩)).right.right

/-- The word `DotUqGlBullet.blockWord` moves a weight $\underline{k}$ of length $m$ past an
object $Y$. -/
theorem swapWord_blockWord_of_weight (q : K) {n : ℕ} :
    ∀ {m : ℕ} (w : GlWeight m) (hw : IsNBounded n w) (Y : DotUqGlBullet K q n),
      swapWord (blockWord m Y.len) ((⟨m, w, hw⟩ : DotUqGlBullet K q n) ⊗ Y) = Y ⊗ ⟨m, w, hw⟩
  | 0, w, hw, Y => by
    rw [blockWord, swapWord, eq_tensorUnit_of_len_zero q w hw]
    exact (tensorObj_tensorUnit Y).symm
  | m + 1, w, hw, Y => by
    rw [blockWord, swapWord_append, dotBulletSingle_tensor_dotBulletTail q w hw]
    have h₁ : swapWord ((blockWord m Y.len).map (1 + ·))
          ((dotBulletSingle q (w 0) (hw 0) ⊗ dotBulletTail q w hw) ⊗ Y) =
        (dotBulletSingle q (w 0) (hw 0) ⊗ Y) ⊗ dotBulletTail q w hw :=
      (congrArg (swapWord _) (tensorObj_assoc _ _ _)).trans
        ((swapWord_tensor_right (dotBulletSingle q (w 0) (hw 0)) _ _).trans
          ((congrArg (dotBulletSingle q (w 0) (hw 0) ⊗ ·)
            (swapWord_blockWord_of_weight q (fun j ↦ w j.succ) (fun j ↦ hw j.succ) Y)).trans
            (tensorObj_assoc _ _ _).symm))
    rw [h₁]
    exact (swapWord_tensor_left (fun i hi ↦ Nat.succ_lt_succ (List.mem_range.mp hi)) _).trans
      ((congrArg (· ⊗ dotBulletTail q w hw)
        (swapWord_range_dotBulletSingle_tensor q (w 0) (hw 0) Y.weight Y.isNBounded)).trans
        (tensorObj_assoc _ _ _))

/-- The word `DotUqGlBullet.blockWord` is a word of the block permutation: it sends
$X \otimes Y$ to $Y \otimes X$. -/
theorem swapWord_blockWord {q : K} {n : ℕ} (X Y : DotUqGlBullet K q n) :
    swapWord (blockWord X.len Y.len) (X ⊗ Y) = Y ⊗ X :=
  swapWord_blockWord_of_weight q X.weight X.isNBounded Y

/-- **Theorem 6.1.4** (`arXiv:1210.6437v4`, §6.1), the definition of the braiding:
$\beta_{\underline{k}, \underline{l}} = T_w \mathbf{1}_{\underline{k}\,\underline{l}}$, where
$w$ is the permutation moving the block $\underline{k}$ past the block $\underline{l}$ and $T_w$
is the product `DotUqGlBullet.braidTWord` of the generators $T_i$ (`braidGenT`, through
`DotUqGlBullet.braidT`) along its reduced word `DotUqGlBullet.blockWord`. -/
theorem dotBulletBraiding_hom_eq_braidTWord [CharZero K] {q : K} (hq : Transcendental ℚ q)
    (v : Kˣ) {n : ℕ} (X Y : DotUqGlBullet K q n) :
    (dotBulletBraiding hq v X Y).hom =
      braidTWord v (blockWord X.len Y.len) (X ⊗ Y) (Y ⊗ X) :=
  (eq_braidTWord_of_isWordProduct hq v ((dotBulletIterated q n).isWordProduct_braid
    (dotBulletCrossing hq v) X.labels Y.labels)).right.right

/-- **Theorem 6.1.4** (`arXiv:1210.6437v4`, §6.1), the definition of the braiding, for an
arbitrary reduced word: $\beta_{\underline{k}, \underline{l}} =
T_w \mathbf{1}_{\underline{k}\,\underline{l}}$ is the product of the generators $T_i$ along any
reduced word $\omega$, in the symmetric group `TauCeti.permCoxeterSystem`, of the block
permutation $w$ = `DotUqGlBullet.blockPerm` exchanging the block $\underline{k}$ with the block
$\underline{l}$. -/
theorem dotBulletBraiding_hom_eq_braidTWord_of_isReduced [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = q)
    (X Y : DotUqGlBullet K q n) {ω : List (Fin (Y.len + X.len - 1))}
    (hω : (TauCeti.permCoxeterSystem (Y.len + X.len)).IsReduced ω)
    (h : (TauCeti.permCoxeterSystem (Y.len + X.len)).wordProd ω = blockPerm X.len Y.len) :
    (dotBulletBraiding hq v X Y).hom = braidTWord v (ω.map Fin.val) (X ⊗ Y) (Y ⊗ X) := by
  rw [dotBulletBraiding_hom_eq_braidTWord, ← map_val_blockWordFin]
  exact braidTWord_eq_of_isReduced hq hv _ (isReduced_blockWordFin X.len Y.len) hω
    ((wordProd_blockWordFin X.len Y.len).trans h.symm) rfl _

end DotBulletBraiding

end Papers.arxiv_1210_6437
