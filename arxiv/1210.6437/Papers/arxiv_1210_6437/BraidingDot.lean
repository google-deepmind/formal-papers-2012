/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotMono

import Mathlib.Tactic.Linarith

/-!
# Braided Monoidal Structure on $\dot{U}^n(\mathfrak{gl}_\bullet)$ and Theorem 6.2.1

Formalizes the remaining results of §6.1 and §6.2 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

- `phiBullet`: the faithful $K$-linear strong monoidal functor
  $\Phi_\bullet^n : \dot{U}^n(\mathfrak{gl}_\bullet) \to \mathcal{R}ep(\mathrm{SL}_n)$
  assembling the functors $\Phi_m^n$ (`phiTruncFunctor`) across all lengths $m \ge 0$.
- `dotBulletBraiding`: the braiding isomorphism $\beta_{\underline{k}, \underline{l}}$ on
  $\dot{U}^n(\mathfrak{gl}_\bullet)$ built recursively from Lusztig's generators
  `braidGenT` ($T_i \mathbf{1}_{\underline{k}}$).
- **Lemma 6.1.3 (`le:natural`)** (`dotBulletBraiding_naturality_left`,
  `dotBulletBraiding_naturality_right`), **Theorem 6.1.4** (`dotUqGlBulletBraidedCategory`), and
  **Theorem 6.2.1 (`th:braiding`)** (`phiBulletBraided`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory BraidedCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section BraidingDotHelpers

private theorem monoidal_braid_one_step {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] {A B C' : D} :
    (α_ A B C').inv ≫ ((β_ A B).hom ▷ C') ≫ (α_ B A C').hom ≫
        (B ◁ (β_ A C').hom) ≫ (α_ B C' A).inv =
      (β_ A (B ⊗ C')).hom := by
  have h := BraidedCategory.hexagon_forward A B C'
  have h' := congrArg (fun g ↦ (α_ A B C').inv ≫ g ≫ (α_ B C' A).inv) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h'
  exact h'.symm

private theorem monoidal_braid_block_step {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory D] {A B C' : D} :
    (α_ A B C').hom ≫ (A ◁ (β_ B C').hom) ≫ (α_ A C' B).inv ≫
        ((β_ A C').hom ▷ B) ≫ (α_ C' A B).hom =
      (β_ (A ⊗ B) C').hom := by
  have h := BraidedCategory.hexagon_reverse A B C'
  have h' := congrArg (fun g ↦ (α_ A B C').hom ≫ g ≫ (α_ C' A B).hom) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at h'
  exact h'.symm

end BraidingDotHelpers

section PhiBulletFunctor

variable {K : Type u} [Field K]

/-- Object equality identifying `fundTensorObj hq.sub_inv_ne_zero n w` with
`(phiTruncFunctor hq m n).obj (dotTruncObj m n (natToGlWeight w))` for an $n$-bounded
natural weight `w`. -/
theorem phiTruncFunctor_obj_nat {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (w : Fin m → ℕ) (hw : ∀ j, w j ≤ n) :
    fundTensorObj hq.sub_inv_ne_zero n w =
      (phiTruncFunctor hq m n).obj (dotTruncObj m n (natToGlWeight w)) := by
  have hnb : IsNBounded n (natToGlWeight w) := isNBounded_natToGlWeight hw
  have h1 := phiTruncFunctor_obj_eq hq (m := m) (n := n) (k := natToGlWeight w) hnb
  have h2 : (fun j ↦ (natToGlWeight w j).toNat) = w := funext fun j ↦ Int.toNat_natCast (w j)
  rw [h2] at h1
  exact h1.symm

/-- Morphism action of `phiBullet` on equal-length objects `X.len = Y.len`. -/
def phiBulletMapOfEq {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) {n : ℕ}
    {X Y : DotUqGlBullet K (u : K) n} (f : X ⟶ Y) (h : X.len = Y.len) :
    repFundTensor hq.sub_inv_ne_zero n X.weight ⟶ repFundTensor hq.sub_inv_ne_zero n Y.weight :=
  ObjectProperty.homMk (
    (repFundTensorIso hq.sub_inv_ne_zero n X.weight X.le).hom ≫
    (eqToIso (phiTruncFunctor_obj_nat hq X.weight X.le)).hom ≫
    (phiTruncFunctor hq X.len n).map (f.toTrunc h) ≫
    (eqToIso (phiTruncFunctor_obj_nat hq (fun i ↦ Y.weight (Fin.cast h i))
      (fun _ ↦ Y.le _))).inv ≫
    (eqToIso (fundTensorObj_cast hq.sub_inv_ne_zero h (fun i ↦ Y.weight (Fin.cast h i))
      Y.weight (fun _ ↦ congrArg Y.weight (Fin.ext rfl)))).hom ≫
    (repFundTensorIso hq.sub_inv_ne_zero n Y.weight Y.le).inv)

/-- The assembled functor $\Phi_\bullet^n : \dot{U}^n(\mathfrak{gl}_\bullet) \to
\mathcal{R}ep(\mathrm{SL}_n)$ (`arXiv:1210.6437v4`, §6). -/
@[expose] def phiBullet {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) :
    DotUqGlBullet K (u : K) n ⥤ RepSLn hq.sub_inv_ne_zero n where
  obj X := repFundTensor hq.sub_inv_ne_zero n X.weight
  map {X Y} f := if h : X.len = Y.len then phiBulletMapOfEq hq f h else 0
  map_id X := by
    apply ObjectProperty.hom_ext
    simp only [↓reduceDIte, phiBulletMapOfEq, dotBullet_id_toTrunc,
      CategoryTheory.Functor.map_id, Category.id_comp]
    simp
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    by_cases hXZ : X.len = Z.len
    · by_cases hXY : X.len = Y.len
      · have hYZ : Y.len = Z.len := hXY.symm.trans hXZ
        rcases X with ⟨lx, wx, hwx⟩; rcases Y with ⟨ly, wy, hwy⟩; rcases Z with ⟨lz, wz, hwz⟩
        dsimp only at hXY hYZ hXZ; subst hXY; subst hYZ
        simp only [↓reduceDIte, phiBulletMapOfEq]
        -- Unfold `ObjectProperty.FullSubcategory.comp_hom` and `ObjectProperty.homMk`
        change (repFundTensorIso _ n wx hwx).hom ≫
            (eqToIso _).hom ≫ (phiTruncFunctor hq lx n).map ((f ≫ g).toTrunc rfl) ≫
            (eqToIso _).inv ≫ (eqToIso _).hom ≫ (repFundTensorIso _ n wz hwz).inv =
          ((repFundTensorIso _ n wx hwx).hom ≫
            (eqToIso _).hom ≫ (phiTruncFunctor hq lx n).map (f.toTrunc rfl) ≫
            (eqToIso _).inv ≫ (eqToIso _).hom ≫ (repFundTensorIso _ n wy hwy).inv) ≫
          ((repFundTensorIso _ n wy hwy).hom ≫
            (eqToIso _).hom ≫ (phiTruncFunctor hq lx n).map (g.toTrunc rfl) ≫
            (eqToIso _).inv ≫ (eqToIso _).hom ≫ (repFundTensorIso _ n wz hwz).inv)
        rw [dotBullet_comp_toTrunc_eq (by rfl) (by rfl), dotTruncHomCast_rfl, Functor.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToIso.hom, eqToIso.inv,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · have hYZ : Y.len ≠ Z.len := fun h ↦ hXY (hXZ.trans h.symm)
        have hZY : Z.len ≠ Y.len := fun h ↦ hXY (hXZ.trans h)
        simp only [hXZ, hZY, hYZ, ↓reduceDIte, phiBulletMapOfEq,
          dotBullet_comp_toTrunc_of_ne hXY hXZ, Functor.map_zero,
          Limits.zero_comp, Limits.comp_zero]
        exact (Limits.comp_zero (f := (0 : (repFundTensor hq.sub_inv_ne_zero n X.weight).obj ⟶
          (repFundTensor hq.sub_inv_ne_zero n Y.weight).obj))).symm
    · by_cases hXY : X.len = Y.len
      · have hYZ : Y.len ≠ Z.len := fun h ↦ hXZ (hXY.trans h)
        simp only [hXY, hYZ, ↓reduceDIte]
        -- Unfold `ObjectProperty.FullSubcategory.comp_hom` and zero morphism `.hom`
        change (0 : _ ⟶ _) = _ ≫ (0 : _ ⟶ _)
        simp
      · simp only [hXZ, hXY, ↓reduceDIte]
        -- Unfold `ObjectProperty.FullSubcategory.comp_hom` and zero morphism `.hom`
        change (0 : _ ⟶ _) = (0 : _ ⟶ _) ≫ _
        simp

theorem phiBullet_map_of_eq {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) {n : ℕ}
    {X Y : DotUqGlBullet K (u : K) n} (f : X ⟶ Y) (h : X.len = Y.len) :
    (phiBullet hq n).map f = phiBulletMapOfEq hq f h := by
  dsimp only [phiBullet]
  simp [h]

theorem phiBullet_map_of_ne {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) {n : ℕ}
    {X Y : DotUqGlBullet K (u : K) n} (f : X ⟶ Y) (h : X.len ≠ Y.len) :
    (phiBullet hq n).map f = 0 := by
  dsimp only [phiBullet]
  simp only [h, ↓reduceDIte]; rfl

instance phiBullet_additive {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) :
    (phiBullet hq n).Additive where
  map_add {X Y} f g := by
    apply ObjectProperty.hom_ext
    by_cases h : X.len = Y.len
    · rw [phiBullet_map_of_eq hq _ h, phiBullet_map_of_eq hq _ h, phiBullet_map_of_eq hq _ h]
      -- Unfold `ObjectProperty.FullSubcategory` addition `.hom`
      change (phiBulletMapOfEq hq (f + g) h).hom =
        (phiBulletMapOfEq hq f h).hom + (phiBulletMapOfEq hq g h).hom
      simp only [phiBulletMapOfEq, dotBullet_add_toTrunc h, Functor.map_add,
        Preadditive.add_comp, Preadditive.comp_add]; rfl
    · rw [phiBullet_map_of_ne hq _ h, phiBullet_map_of_ne hq _ h, phiBullet_map_of_ne hq _ h]
      simp

instance phiBullet_linear {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) :
    (phiBullet hq n).Linear K where
  map_smul {X Y} f c := by
    apply ObjectProperty.hom_ext
    by_cases h : X.len = Y.len
    · rw [phiBullet_map_of_eq hq _ h, phiBullet_map_of_eq hq _ h]
      -- Unfold `ObjectProperty.FullSubcategory` scalar multiplication `.hom`
      change (phiBulletMapOfEq hq (c • f) h).hom = c • (phiBulletMapOfEq hq f h).hom
      simp only [phiBulletMapOfEq, dotBullet_smul_toTrunc h, Functor.map_smul,
        Linear.smul_comp, Linear.comp_smul]; rfl
    · rw [phiBullet_map_of_ne hq _ h, phiBullet_map_of_ne hq _ h]
      simp

/-- Faithfulness of $\Phi_\bullet^n$ for transcendental $u$ (from Theorem 4.4.1). -/
instance phiBullet_faithful [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n : ℕ) :
    (phiBullet (isGenericQuantumParameter_of_transcendental hq) n).Faithful where
  map_injective {X Y} f g hfg := by
    let hqg := isGenericQuantumParameter_of_transcendental hq
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      have h1 : ((phiBullet hqg n).map f).hom = ((phiBullet hqg n).map g).hom :=
        congrArg (fun u ↦ u.hom) hfg
      rw [phiBullet_map_of_eq hqg _ h, phiBullet_map_of_eq hqg _ h] at h1
      dsimp only [phiBulletMapOfEq] at h1
      have h2 := ((cancel_epi _).mp ((cancel_epi _).mp h1))
      have h3 := ((cancel_mono _).mp ((cancel_mono _).mp ((cancel_mono _).mp
        (by simpa only [Category.assoc] using h2))))
      exact (phiTruncFunctor_faithful hq X.len n).map_injective h3
    · exact DotBulletHom.ext_of_ne h f g

private theorem fundTensorPrependIso_inv_eq_left {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m₁ m₂ : ℕ}
    {w w' : Fin m₁ → ℕ} (h : w' = w) (v : Fin m₂ → ℕ) :
    (fundTensorPrependIso hq n w' v).inv =
      ((eqToIso (congrArg (fundTensorObj hq n) h)).hom ▷ fundTensorObj hq n v) ≫
        (fundTensorPrependIso hq n w v).inv ≫
        (eqToIso (congrArg (fundTensorObj hq n) (congrArg (finPrepend · v) h))).inv := by
  subst h; simp

private theorem fundTensorPrependIso_inv_eq_right {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m₁ m₂ : ℕ}
    (u0 : Fin m₁ → ℕ) {w w' : Fin m₂ → ℕ} (h : w' = w) :
    (fundTensorPrependIso hq n u0 w').inv =
      (fundTensorObj hq n u0 ◁ (eqToIso (congrArg (fundTensorObj hq n) h)).hom) ≫
        (fundTensorPrependIso hq n u0 w).inv ≫
        (eqToIso (congrArg (fundTensorObj hq n) (congrArg (finPrepend u0) h))).inv := by
  subst h; simp

private theorem eqToHom_whiskerRight_comp {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D E : C} (h1 : A = B) (h2 : B = D) (Z : C) (g : D ⊗ Z ⟶ E) :
    (eqToHom h1 ▷ Z) ≫ (eqToHom h2 ▷ Z) ≫ g = (eqToHom (h1.trans h2) ▷ Z) ≫ g := by
  subst h1 h2; simp

private theorem eqToHom_whiskerLeft_comp {C : Type*} [Category* C] [MonoidalCategory C]
    {A B D E : C} (Z : C) (h1 : A = B) (h2 : B = D) (g : Z ⊗ D ⟶ E) :
    (Z ◁ eqToHom h1) ≫ (Z ◁ eqToHom h2) ≫ g = (Z ◁ eqToHom (h1.trans h2)) ≫ g := by
  subst h1 h2; simp

private theorem eqToIso_repTensorBraidAdj {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {n m : ℕ} {w w' : Fin m → ℕ} (h : w = w') (i : Fin (m - 1)) :
    (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n) h)).hom ≫
        (repTensorBraidAdj hq v n w' i).hom =
      (repTensorBraidAdj hq v n w i).hom ≫
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n)
          (congrArg (swapNatWeight · i) h))).hom := by
  subst h; simp

/-- Tensorator isomorphism `μIso X Y` for `phiBullet`. -/
def phiBulletMuIso {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n : ℕ)
    (X Y : DotUqGlBullet K (u : K) n) :
    (phiBullet hq n).obj X ⊗ (phiBullet hq n).obj Y ≅ (phiBullet hq n).obj (X ⊗ Y) :=
  let hq' := hq.sub_inv_ne_zero
  (repSLnProp hq' n).isoMk
    ((repFundTensorIso hq' n X.weight X.le ⊗ᵢ repFundTensorIso hq' n Y.weight Y.le) ≪≫
      (fundTensorPrependIso hq' n X.weight Y.weight).symm ≪≫
      (repFundTensorIso hq' n (finPrepend X.weight Y.weight) (finPrepend_le X.le Y.le)).symm)

private def phiBulletEpsIso {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) :
    𝟙_ _ ≅ (phiBullet hq n).obj (𝟙_ (DotUqGlBullet K (u : K) n)) :=
  (repSLnProp hq.sub_inv_ne_zero n).isoMk
    (repFundTensorIso hq.sub_inv_ne_zero n Fin.elim0 (fun i ↦ i.elim0)).symm

private theorem phiBulletCoreMonoidal_μ_natural_left {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (n : ℕ)
    {X₁ X₂ : DotUqGlBullet K (u : K) n} (f : X₁ ⟶ X₂) (Y : DotUqGlBullet K (u : K) n) :
    ((phiBullet hq n).map f ▷ (phiBullet hq n).obj Y) ≫ (phiBulletMuIso hq n X₂ Y).hom =
      (phiBulletMuIso hq n X₁ Y).hom ≫ (phiBullet hq n).map (f ▷ Y) := by
  let hq' := hq.sub_inv_ne_zero
  apply ObjectProperty.hom_ext
  by_cases h : X₁.len = X₂.len
  · rcases X₁ with ⟨l1, w1, hw1⟩; rcases X₂ with ⟨l2, w2, hw2⟩
    dsimp only at h; subst h
    rw [phiBullet_map_of_eq hq f rfl, phiBullet_map_of_eq hq (f ▷ Y) rfl]
    -- Unfold `ObjectProperty.FullSubcategory` composition/whiskering `.hom` and fold `hq'`
    change (((phiBulletMapOfEq hq f rfl).hom ▷ (repFundTensor hq' n Y.weight).obj) ≫
      (phiBulletMuIso hq n ⟨l1, w2, hw2⟩ Y).hom.hom) =
      (phiBulletMuIso hq n ⟨l1, w1, hw1⟩ Y).hom.hom ≫ (phiBulletMapOfEq hq (f ▷ Y) rfl).hom
    have htoT := dotBullet_whiskerRight_toTrunc
      (X₁ := ⟨l1, w1, hw1⟩) (X₂ := ⟨l1, w2, hw2⟩) rfl f Y
    dsimp only [phiBulletMapOfEq, phiBulletMuIso, phiBullet, ObjectProperty.isoMk,
      ObjectProperty.homMk]
    rw [htoT]
    dsimp only [MonoidalCategory.tensorObj, dotBulletTensorObj]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, comp_whiskerRight, Category.assoc]
    have hL1 : ((repFundTensorIso hq' n w2 hw2).inv ▷ (repFundTensor hq' n Y.weight).obj) ≫
        ((repFundTensorIso hq' n w2 hw2).hom ⊗ₘ (repFundTensorIso hq' n Y.weight Y.le).hom) =
        fundTensorObj hq' n w2 ◁ (repFundTensorIso hq' n Y.weight Y.le).hom := by
      rw [tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp]
    rw [← Category.assoc ((repFundTensorIso hq' n w2 hw2).inv ▷ _), hL1]
    have hL2 : (repFundTensorIso hq' n w1 hw1).hom ⊗ₘ (repFundTensorIso hq' n Y.weight Y.le).hom =
        ((repFundTensorIso hq' n w1 hw1).hom ▷ (repFundTensor hq' n Y.weight).obj) ≫
          (fundTensorObj hq' n w1 ◁ (repFundTensorIso hq' n Y.weight Y.le).hom) :=
      tensorHom_def _ _
    rw [hL2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    have hL3 : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)} (u0 : A ⟶ B),
        (u0 ▷ (repFundTensor hq' n Y.weight).obj) ≫
          (B ◁ (repFundTensorIso hq' n Y.weight Y.le).hom) =
        (A ◁ (repFundTensorIso hq' n Y.weight Y.le).hom) ≫ (u0 ▷ fundTensorObj hq' n Y.weight) :=
      fun u0 ↦ (whisker_exchange u0 _).symm
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      reassoc_of% (hL3 _)]
    simp only [Category.assoc]
    congr 1
    have hwr := phiTruncFunctor_map_dotTruncWR hq Y.weight Y.le
      (isNBounded_natToGlWeight hw1) (isNBounded_natToGlWeight hw2) (f.toTrunc rfl)
    have h1_eq : (eqToIso (phiTruncFunctor_obj_nat hq w1 hw1)).hom =
        (eqToIso (congrArg (fundTensorObj hq' n)
          (by ext j; exact (Int.toNat_natCast _).symm))).hom ≫
          (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_natToGlWeight hw1))).inv := by
      simp [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    have h2_eq : (eqToIso (phiTruncFunctor_obj_nat hq w2 hw2)).inv =
        (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_natToGlWeight hw2))).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n)
            (by ext j; exact Int.toNat_natCast _))).hom := by
      simp [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    have hwr' : (((eqToIso (phiTruncFunctor_obj_nat hq w1 hw1)).hom ≫
          (phiTruncFunctor hq l1 n).map (f.toTrunc rfl) ≫
          (eqToIso (phiTruncFunctor_obj_nat hq w2 hw2)).inv) ▷ fundTensorObj hq' n Y.weight) ≫
        (fundTensorPrependIso hq' n w2 Y.weight).inv =
      (fundTensorPrependIso hq' n w1 Y.weight).inv ≫
        (eqToIso (phiTruncFunctor_obj_nat hq (finPrepend w1 Y.weight)
          (finPrepend_le hw1 Y.le))).hom ≫
        (phiTruncFunctor hq (Y.len + l1) n).map
          (eqToHom (congrArg (dotTruncObj (Y.len + l1) n)
              (natToGlWeight_finPrepend w1 Y.weight)) ≫
            dotTruncWRMap (natToGlWeight Y.weight) (f.toTrunc rfl) ≫
            eqToHom (congrArg (dotTruncObj (Y.len + l1) n) (by
              ext j
              by_cases hj : j.val < l1
              · rw [glPrepend_apply_lt _ _ _ hj]
                -- Unfold `natToGlWeight` and reduce `Fin.cast` on `w2`
                change (w2 ⟨j.val, hj⟩ : ℤ) = (finPrepend w2 Y.weight j : ℤ)
                rw [finPrepend_apply_lt _ _ _ hj]
              · rw [glPrepend_apply_ge _ _ _ (by omega)]
                -- Unfold `natToGlWeight` and reduce `Fin.cast` on `Y.weight`
                change (Y.weight ⟨j.val - l1, by omega⟩ : ℤ) = (finPrepend w2 Y.weight j : ℤ)
                rw [finPrepend_apply_ge _ _ _ (by omega)]))) ≫
        (eqToIso (phiTruncFunctor_obj_nat hq (finPrepend w2 Y.weight)
          (finPrepend_le hw2 Y.le))).inv := by
      have htoNat : ∀ (w : Fin l1 → ℕ), (fun j ↦ (natToGlWeight w j).toNat) = w :=
        fun w ↦ funext fun j ↦ Int.toNat_natCast (w j)
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rw [h1_eq, h2_eq]
      simp only [comp_whiskerRight, Category.assoc]
      have hpush := fundTensorPrependIso_inv_eq_left hq' n (htoNat w2) Y.weight
      have hpush1 := fundTensorPrependIso_inv_eq_left hq' n (htoNat w1) Y.weight
      have hwr2 := congrArg (fun g ↦
        ((eqToIso (congrArg (fundTensorObj hq' n) (htoNat w1).symm)).hom ▷
          fundTensorObj hq' n Y.weight) ≫ g ≫
        (eqToIso (congrArg (fundTensorObj hq' n)
          (congrArg (finPrepend · Y.weight) (htoNat w2)))).hom) hwr
      rw [hpush, hpush1] at hwr2
      simp only [comp_whiskerRight, Category.assoc, eqToIso.hom, eqToIso.inv,
        eqToHom_whiskerRight_comp, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id] at hwr2 ⊢
      exact hwr2
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.comp_id,
      Category.id_comp] at hwr' ⊢
    rw [← Category.assoc _ (fundTensorPrependIso hq' n w2 Y.weight).inv, hwr']
    simp only [Category.assoc]
  · have hlen : (X₁ ⊗ Y).len ≠ (X₂ ⊗ Y).len := by
      dsimp only [MonoidalCategory.tensorObj, dotBulletTensorObj]; omega
    rw [phiBullet_map_of_ne hq f h, phiBullet_map_of_ne hq (f ▷ Y) hlen]
    -- Unfold `ObjectProperty.FullSubcategory` composition, whiskering, and zero `.hom`
    change ((0 : _ ⟶ _) ▷ _) ≫ _ = _ ≫ (0 : _ ⟶ _)
    simp

private theorem phiBulletCoreMonoidal_μ_natural_right {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (n : ℕ)
    (X : DotUqGlBullet K (u : K) n) {Y₁ Y₂ : DotUqGlBullet K (u : K) n} (g : Y₁ ⟶ Y₂) :
    ((phiBullet hq n).obj X ◁ (phiBullet hq n).map g) ≫ (phiBulletMuIso hq n X Y₂).hom =
      (phiBulletMuIso hq n X Y₁).hom ≫ (phiBullet hq n).map (X ◁ g) := by
  let hq' := hq.sub_inv_ne_zero
  apply ObjectProperty.hom_ext
  by_cases h : Y₁.len = Y₂.len
  · rcases Y₁ with ⟨l1, w1, hw1⟩; rcases Y₂ with ⟨l2, w2, hw2⟩
    dsimp only at h; subst h
    rw [phiBullet_map_of_eq hq g rfl, phiBullet_map_of_eq hq (X ◁ g) rfl]
    -- Unfold `ObjectProperty.FullSubcategory` composition/whiskering `.hom` and fold `hq'`
    change (((repFundTensor hq' n X.weight).obj ◁ (phiBulletMapOfEq hq g rfl).hom) ≫
      (phiBulletMuIso hq n X ⟨l1, w2, hw2⟩).hom.hom) =
      (phiBulletMuIso hq n X ⟨l1, w1, hw1⟩).hom.hom ≫ (phiBulletMapOfEq hq (X ◁ g) rfl).hom
    have htoT := dotBullet_whiskerLeft_toTrunc X
      (Y₁ := ⟨l1, w1, hw1⟩) (Y₂ := ⟨l1, w2, hw2⟩) rfl g
    dsimp only [phiBulletMapOfEq, phiBulletMuIso, phiBullet, ObjectProperty.isoMk,
      ObjectProperty.homMk]
    rw [htoT]
    dsimp only [MonoidalCategory.tensorObj, dotBulletTensorObj]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, whiskerLeft_comp, Category.assoc]
    have hL1 : ((repFundTensor hq' n X.weight).obj ◁ (repFundTensorIso hq' n w2 hw2).inv) ≫
        ((repFundTensorIso hq' n X.weight X.le).hom ⊗ₘ (repFundTensorIso hq' n w2 hw2).hom) =
        (repFundTensorIso hq' n X.weight X.le).hom ▷ fundTensorObj hq' n w2 := by
      rw [tensorHom_def', ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
        Category.id_comp]
    rw [← Category.assoc (_ ◁ (repFundTensorIso hq' n w2 hw2).inv), hL1]
    have hL2 : (repFundTensorIso hq' n X.weight X.le).hom ⊗ₘ (repFundTensorIso hq' n w1 hw1).hom =
        ((repFundTensor hq' n X.weight).obj ◁ (repFundTensorIso hq' n w1 hw1).hom) ≫
          ((repFundTensorIso hq' n X.weight X.le).hom ▷ fundTensorObj hq' n w1) :=
      tensorHom_def' _ _
    rw [hL2]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    have hL3 : ∀ {A B : FiniteHopfModuleCat K (UqSl K (u : K) n)} (u0 : A ⟶ B),
        ((repFundTensor hq' n X.weight).obj ◁ u0) ≫
          ((repFundTensorIso hq' n X.weight X.le).hom ▷ B) =
        ((repFundTensorIso hq' n X.weight X.le).hom ▷ A) ≫ (fundTensorObj hq' n X.weight ◁ u0) :=
      fun u0 ↦ whisker_exchange _ u0
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
      reassoc_of% (hL3 _)]
    simp only [Category.assoc]
    congr 1
    have hwl := phiTruncFunctor_map_dotTruncWL hq X.weight X.le
      (isNBounded_natToGlWeight hw1) (isNBounded_natToGlWeight hw2) (g.toTrunc rfl)
    have h1_eq : (eqToIso (phiTruncFunctor_obj_nat hq w1 hw1)).hom =
        (eqToIso (congrArg (fundTensorObj hq' n)
          (by ext j; exact (Int.toNat_natCast _).symm))).hom ≫
          (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_natToGlWeight hw1))).inv := by
      simp [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    have h2_eq : (eqToIso (phiTruncFunctor_obj_nat hq w2 hw2)).inv =
        (eqToIso (phiTruncFunctor_obj_eq hq (isNBounded_natToGlWeight hw2))).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n)
            (by ext j; exact Int.toNat_natCast _))).hom := by
      simp [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    have hwl' : (fundTensorObj hq' n X.weight ◁
          ((eqToIso (phiTruncFunctor_obj_nat hq w1 hw1)).hom ≫
          (phiTruncFunctor hq l1 n).map (g.toTrunc rfl) ≫
          (eqToIso (phiTruncFunctor_obj_nat hq w2 hw2)).inv)) ≫
        (fundTensorPrependIso hq' n X.weight w2).inv =
      (fundTensorPrependIso hq' n X.weight w1).inv ≫
        (eqToIso (phiTruncFunctor_obj_nat hq (finPrepend X.weight w1)
          (finPrepend_le X.le hw1))).hom ≫
        (phiTruncFunctor hq (l1 + X.len) n).map
          (eqToHom (congrArg (dotTruncObj (l1 + X.len) n)
              (natToGlWeight_finPrepend X.weight w1)) ≫
            dotTruncWLMap (natToGlWeight X.weight) (g.toTrunc rfl) ≫
            eqToHom (congrArg (dotTruncObj (l1 + X.len) n) (by
              ext j
              by_cases hj : j.val < X.len
              · rw [glPrepend_apply_lt _ _ _ hj]
                -- Unfold `natToGlWeight` and reduce `Fin.cast` on `X.weight`
                change (X.weight ⟨j.val, hj⟩ : ℤ) = (finPrepend X.weight w2 j : ℤ)
                rw [finPrepend_apply_lt _ _ _ hj]
              · rw [glPrepend_apply_ge _ _ _ (by omega)]
                -- Unfold `natToGlWeight` and reduce `Fin.cast` on `w2`
                change (w2 ⟨j.val - X.len, by omega⟩ : ℤ) = (finPrepend X.weight w2 j : ℤ)
                rw [finPrepend_apply_ge _ _ _ (by omega)]))) ≫
        (eqToIso (phiTruncFunctor_obj_nat hq (finPrepend X.weight w2)
          (finPrepend_le X.le hw2))).inv := by
      have htoNat : ∀ (w : Fin l1 → ℕ), (fun j ↦ (natToGlWeight w j).toNat) = w :=
        fun w ↦ funext fun j ↦ Int.toNat_natCast (w j)
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
      rw [h1_eq, h2_eq]
      simp only [whiskerLeft_comp, Category.assoc]
      have hpush := fundTensorPrependIso_inv_eq_right hq' n X.weight (htoNat w2)
      have hpush1 := fundTensorPrependIso_inv_eq_right hq' n X.weight (htoNat w1)
      have hwl2 := congrArg (fun u1 ↦
        (fundTensorObj hq' n X.weight ◁
          (eqToIso (congrArg (fundTensorObj hq' n) (htoNat w1).symm)).hom) ≫ u1 ≫
        (eqToIso (congrArg (fundTensorObj hq' n)
          (congrArg (finPrepend X.weight) (htoNat w2)))).hom)
        hwl
      rw [hpush, hpush1] at hwl2
      simp only [whiskerLeft_comp, Category.assoc, eqToIso.hom, eqToIso.inv,
        eqToHom_whiskerLeft_comp, eqToHom_trans_assoc, eqToHom_trans,
        eqToHom_refl, whiskerLeft_id, Category.id_comp, Category.comp_id] at hwl2 ⊢
      exact hwl2
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.comp_id,
      Category.id_comp] at hwl' ⊢
    rw [← Category.assoc _ (fundTensorPrependIso hq' n X.weight w2).inv, hwl']
    simp only [Category.assoc]
  · have hlen : (X ⊗ Y₁).len ≠ (X ⊗ Y₂).len := by
      dsimp only [MonoidalCategory.tensorObj, dotBulletTensorObj]; omega
    rw [phiBullet_map_of_ne hq g h, phiBullet_map_of_ne hq (X ◁ g) hlen]
    -- Unfold `ObjectProperty.FullSubcategory` composition, whiskering, and zero `.hom`
    change (_ ◁ (0 : _ ⟶ _)) ≫ _ = _ ≫ (0 : _ ⟶ _)
    simp

private theorem phiBulletCoreMonoidal_associativity {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (n : ℕ)
    (X Y Z : DotUqGlBullet K (u : K) n) :
    ((phiBulletMuIso hq n X Y).hom ▷ (phiBullet hq n).obj Z) ≫
        (phiBulletMuIso hq n (X ⊗ Y) Z).hom ≫ (phiBullet hq n).map (α_ X Y Z).hom =
      (α_ ((phiBullet hq n).obj X) ((phiBullet hq n).obj Y) ((phiBullet hq n).obj Z)).hom ≫
        ((phiBullet hq n).obj X ◁ (phiBulletMuIso hq n Y Z).hom) ≫
        (phiBulletMuIso hq n X (Y ⊗ Z)).hom := by
  let hq' := hq.sub_inv_ne_zero
  apply ObjectProperty.hom_ext
  rw [phiBullet_map_of_eq hq (α_ X Y Z).hom (Nat.add_assoc Z.len Y.len X.len).symm]
  -- Unfold `ObjectProperty.FullSubcategory` monoidal structure `.hom` and fold `hq'`
  change (((phiBulletMuIso hq n X Y).hom.hom ▷ (repFundTensor hq' n Z.weight).obj) ≫
      (phiBulletMuIso hq n (X ⊗ Y) Z).hom.hom ≫ (phiBulletMapOfEq hq (α_ X Y Z).hom _).hom) =
    (α_ (repFundTensor hq' n X.weight).obj (repFundTensor hq' n Y.weight).obj
        (repFundTensor hq' n Z.weight).obj).hom ≫
      ((repFundTensor hq' n X.weight).obj ◁ (phiBulletMuIso hq n Y Z).hom.hom) ≫
      (phiBulletMuIso hq n X (Y ⊗ Z)).hom.hom
  dsimp only [phiBulletMuIso, phiBulletMapOfEq, phiBullet, ObjectProperty.isoMk,
    ObjectProperty.homMk, MonoidalCategory.tensorObj, dotBulletTensorObj]
  rw [dotBullet_associator_hom_toTrunc, eqToHom_map]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc, Iso.inv_hom_id_assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc]
  have hL1 : (((repFundTensorIso hq' n (finPrepend X.weight Y.weight)
        (finPrepend_le X.le Y.le)).inv ▷ (repFundTensor hq' n Z.weight).obj) ≫
      ((repFundTensorIso hq' n (finPrepend X.weight Y.weight)
        (finPrepend_le X.le Y.le)).hom ⊗ₘ (repFundTensorIso hq' n Z.weight Z.le).hom)) =
      fundTensorObj hq' n (finPrepend X.weight Y.weight) ◁
        (repFundTensorIso hq' n Z.weight Z.le).hom := by
    rw [tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  rw [reassoc_of% hL1]
  have hR1 : (((repFundTensor hq' n X.weight).obj ◁
        (repFundTensorIso hq' n (finPrepend Y.weight Z.weight)
          (finPrepend_le Y.le Z.le)).inv) ≫
      ((repFundTensorIso hq' n X.weight X.le).hom ⊗ₘ
        (repFundTensorIso hq' n (finPrepend Y.weight Z.weight)
          (finPrepend_le Y.le Z.le)).hom)) =
      (repFundTensorIso hq' n X.weight X.le).hom ▷
        fundTensorObj hq' n (finPrepend Y.weight Z.weight) := by
    rw [tensorHom_def', ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp]
  rw [reassoc_of% hR1]
  have hL2 : (((repFundTensorIso hq' n X.weight X.le).hom ⊗ₘ
        (repFundTensorIso hq' n Y.weight Y.le).hom) ▷ (repFundTensor hq' n Z.weight).obj) ≫
      ((fundTensorPrependIso hq' n X.weight Y.weight).inv ▷ (repFundTensor hq' n Z.weight).obj) ≫
      (fundTensorObj hq' n (finPrepend X.weight Y.weight) ◁
        (repFundTensorIso hq' n Z.weight Z.le).hom) =
      (((repFundTensorIso hq' n X.weight X.le).hom ⊗ₘ
        (repFundTensorIso hq' n Y.weight Y.le).hom) ⊗ₘ
        (repFundTensorIso hq' n Z.weight Z.le).hom) ≫
      ((fundTensorPrependIso hq' n X.weight Y.weight).inv ▷ fundTensorObj hq' n Z.weight) := by
    rw [tensorHom_def ((repFundTensorIso hq' n X.weight X.le).hom ⊗ₘ
        (repFundTensorIso hq' n Y.weight Y.le).hom), Category.assoc, ← whisker_exchange]
  rw [reassoc_of% hL2]
  have hR2 : ((repFundTensor hq' n X.weight).obj ◁
        ((repFundTensorIso hq' n Y.weight Y.le).hom ⊗ₘ
          (repFundTensorIso hq' n Z.weight Z.le).hom)) ≫
      ((repFundTensor hq' n X.weight).obj ◁
        (fundTensorPrependIso hq' n Y.weight Z.weight).inv) ≫
      ((repFundTensorIso hq' n X.weight X.le).hom ▷
        fundTensorObj hq' n (finPrepend Y.weight Z.weight)) =
      ((repFundTensorIso hq' n X.weight X.le).hom ⊗ₘ
        ((repFundTensorIso hq' n Y.weight Y.le).hom ⊗ₘ
          (repFundTensorIso hq' n Z.weight Z.le).hom)) ≫
      (fundTensorObj hq' n X.weight ◁ (fundTensorPrependIso hq' n Y.weight Z.weight).inv) := by
    rw [tensorHom_def' (repFundTensorIso hq' n X.weight X.le).hom, Category.assoc,
      whisker_exchange]
  rw [reassoc_of% hR2, ← associator_naturality_assoc]
  congr 1
  have hass : ((fundTensorPrependIso hq' n X.weight Y.weight).inv ▷
        fundTensorObj hq' n Z.weight) ≫
      (fundTensorPrependIso hq' n (finPrepend X.weight Y.weight) Z.weight).inv ≫
      eqToHom (fundTensorObj_cast hq' (Nat.add_assoc Z.len Y.len X.len).symm
        (finPrepend (finPrepend X.weight Y.weight) Z.weight)
        (finPrepend X.weight (finPrepend Y.weight Z.weight))
        (fun i ↦ finPrepend_assoc_val X.weight Y.weight Z.weight i)) =
      (α_ (fundTensorObj hq' n X.weight) (fundTensorObj hq' n Y.weight)
        (fundTensorObj hq' n Z.weight)).hom ≫
      (fundTensorObj hq' n X.weight ◁ (fundTensorPrependIso hq' n Y.weight Z.weight).inv) ≫
      (fundTensorPrependIso hq' n X.weight (finPrepend Y.weight Z.weight)).inv := by
    simpa only [Category.assoc, eqToIso.hom] using
      fundTensorPrependIso_assoc hq' n X.weight Y.weight Z.weight
  rw [reassoc_of% hass]

private theorem phiBulletCoreMonoidal_left_unitality {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) (X : DotUqGlBullet K (u : K) n) :
    (λ_ ((phiBullet hq n).obj X)).hom =
      ((phiBulletEpsIso hq n).hom ▷ (phiBullet hq n).obj X) ≫
        (phiBulletMuIso hq n (𝟙_ _) X).hom ≫ (phiBullet hq n).map (λ_ X).hom := by
  let hq' := hq.sub_inv_ne_zero
  apply ObjectProperty.hom_ext
  -- Unfold `ObjectProperty.FullSubcategory` left unitor, `εIso.hom`, and composition `.hom`
  change (λ_ (repFundTensor hq' n X.weight).obj).hom =
    ((repFundTensorIso hq' n Fin.elim0 (fun i ↦ i.elim0)).inv ▷
        (repFundTensor hq' n X.weight).obj) ≫
      (phiBulletMuIso hq n (𝟙_ _) X).hom.hom ≫ ((phiBullet hq n).map (λ_ X).hom).hom
  rw [phiBullet_map_of_eq hq (λ_ X).hom (Nat.add_zero X.len)]
  have hw : (𝟙_ (DotUqGlBullet K (u : K) n) ⊗ X).weight =
      fun i ↦ X.weight (Fin.cast (Nat.add_zero X.len) i) := funext fun _ ↦ rfl
  have hto : (λ_ X).hom.toTrunc (Nat.add_zero X.len) =
      eqToHom (congrArg (fun w ↦ dotTruncObj (K := K) (q := (u : K))
        (𝟙_ (DotUqGlBullet K (u : K) n) ⊗ X).len n (natToGlWeight w)) hw) :=
    dotBullet_leftUnitor_hom_toTrunc X
  dsimp only [phiBulletMuIso, phiBulletMapOfEq, phiBullet, ObjectProperty.isoMk,
    ObjectProperty.homMk]
  rw [hto, eqToHom_map]
  dsimp only [MonoidalCategory.tensorObj, MonoidalCategory.tensorUnit, dotBulletTensorObj,
    dotBulletTensorUnit]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hL : ((repFundTensorIso hq' n Fin.elim0 (fun i ↦ i.elim0)).inv ▷
        (repFundTensor hq' n X.weight).obj) ≫
      ((repFundTensorIso hq' n Fin.elim0 (fun i ↦ i.elim0)).hom ⊗ₘ
        (repFundTensorIso hq' n X.weight X.le).hom) =
      fundTensorObj hq' n Fin.elim0 ◁ (repFundTensorIso hq' n X.weight X.le).hom := by
    rw [tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  rw [← Category.assoc ((repFundTensorIso hq' n Fin.elim0 _).inv ▷ _), hL,
    fundTensorPrependIso_zero_inv]
  -- Unfold length-0 `fundTensorObj` to `𝟙_ _` and reduce reflexive `eqToHom`
  change (λ_ (repFundTensor hq' n X.weight).obj).hom =
    (𝟙_ _ ◁ (repFundTensorIso hq' n X.weight X.le).hom) ≫
      (λ_ (fundTensorObj hq' n X.weight)).hom ≫ (repFundTensorIso hq' n X.weight X.le).inv
  rw [leftUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem phiBulletCoreMonoidal_right_unitality {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) (X : DotUqGlBullet K (u : K) n) :
    (ρ_ ((phiBullet hq n).obj X)).hom =
      ((phiBullet hq n).obj X ◁ (phiBulletEpsIso hq n).hom) ≫
        (phiBulletMuIso hq n X (𝟙_ _)).hom ≫ (phiBullet hq n).map (ρ_ X).hom := by
  let hq' := hq.sub_inv_ne_zero
  apply ObjectProperty.hom_ext
  -- Unfold `ObjectProperty.FullSubcategory` right unitor, `εIso.hom`, and composition `.hom`
  change (ρ_ (repFundTensor hq' n X.weight).obj).hom =
    ((repFundTensor hq' n X.weight).obj ◁
        (repFundTensorIso hq' n Fin.elim0 (fun i ↦ i.elim0)).inv) ≫
      (phiBulletMuIso hq n X (𝟙_ _)).hom.hom ≫ ((phiBullet hq n).map (ρ_ X).hom).hom
  rw [phiBullet_map_of_eq hq (ρ_ X).hom (Nat.zero_add X.len)]
  dsimp only [phiBulletMuIso, phiBulletMapOfEq, phiBullet, ObjectProperty.isoMk,
    ObjectProperty.homMk]
  rw [dotBullet_rightUnitor_hom_toTrunc, eqToHom_map]
  dsimp only [MonoidalCategory.tensorObj, MonoidalCategory.tensorUnit, dotBulletTensorObj,
    dotBulletTensorUnit]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc, Iso.inv_hom_id_assoc,
    eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc]
  have hR : ((repFundTensor hq' n X.weight).obj ◁
        (repFundTensorIso hq' n Fin.elim0 (fun i ↦ i.elim0)).inv) ≫
      ((repFundTensorIso hq' n X.weight X.le).hom ⊗ₘ
        (repFundTensorIso hq' n Fin.elim0 (fun i ↦ i.elim0)).hom) =
      (repFundTensorIso hq' n X.weight X.le).hom ▷ fundTensorObj hq' n Fin.elim0 := by
    rw [tensorHom_def', ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp]
  rw [← Category.assoc (_ ◁ (repFundTensorIso hq' n Fin.elim0 _).inv), hR]
  have h0 : (fundTensorPrependIso hq' n X.weight Fin.elim0).inv ≫
      eqToHom (fundTensorObj_cast hq' (Nat.zero_add X.len)
        (finPrepend X.weight Fin.elim0) X.weight
        (fun i ↦ finPrepend_zero_right_val X.weight i)) =
      (ρ_ (fundTensorObj hq' n X.weight)).hom :=
    fundTensorPrependIso_zero_right hq' n X.weight
  rw [← Category.assoc (fundTensorPrependIso hq' n X.weight Fin.elim0).inv, h0]
  -- Unfold length-0 `fundTensorObj` to `𝟙_ _` and align tensor instances
  change (ρ_ (repFundTensor hq' n X.weight).obj).hom =
    ((repFundTensorIso hq' n X.weight X.le).hom ▷ 𝟙_ _) ≫
      (ρ_ (fundTensorObj hq' n X.weight)).hom ≫ (repFundTensorIso hq' n X.weight X.le).inv
  rw [rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Strong monoidal structure on `phiBullet` (`Functor.CoreMonoidal`). -/
def phiBulletCoreMonoidal {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) :
    (phiBullet hq n).CoreMonoidal where
  εIso := phiBulletEpsIso hq n
  μIso := phiBulletMuIso hq n
  μIso_hom_natural_left f Y := phiBulletCoreMonoidal_μ_natural_left hq n f Y
  μIso_hom_natural_right X g := phiBulletCoreMonoidal_μ_natural_right hq n X g
  associativity X Y Z := phiBulletCoreMonoidal_associativity hq n X Y Z
  left_unitality X := phiBulletCoreMonoidal_left_unitality hq n X
  right_unitality X := phiBulletCoreMonoidal_right_unitality hq n X

instance phiBulletMonoidal {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) :
    (phiBullet hq n).Monoidal :=
  (phiBulletCoreMonoidal hq n).toMonoidal

/-! ### 3. Braiding on $\dot{U}^n(\mathfrak{gl}_\bullet)$ and Theorems 6.1.3, 6.1.4, 6.2.1 -/

/-- Length-1 object `(k)` of $\dot{U}^n(\mathfrak{gl}_\bullet)$ for $k \le n$. -/
abbrev dotBulletSingle (q : K) {n : ℕ} (k : ℕ) (hk : k ≤ n) : DotUqGlBullet K q n where
  len := 1
  weight := ![k]
  le := fun i ↦ by fin_cases i; exact hk

/-- Tail object `(k_2, \dots, k_m)` of a nonempty object `X` with `X.len = m + 1`. -/
abbrev dotBulletTail {q : K} {m n : ℕ} (w : Fin (m + 1) → ℕ) (hw : ∀ i, w i ≤ n) :
    DotUqGlBullet K q n where
  len := m
  weight := fun j ↦ w j.succ
  le := fun j ↦ hw j.succ

/-- Canonical decomposition isomorphism `⟨m + 1, w, hw⟩ ≅ dotBulletSingle (w 0) ⊗ dotBulletTail w`.
-/
def dotBulletConsIso (q : K) {m n : ℕ} (w : Fin (m + 1) → ℕ) (hw : ∀ i, w i ≤ n) :
    (⟨m + 1, w, hw⟩ : DotUqGlBullet K q n) ≅
      dotBulletSingle q (w 0) (hw 0) ⊗ dotBulletTail w hw :=
  dotBulletCastIso rfl fun ⟨j, hj⟩ ↦ by cases j <;> rfl

/-- Canonical isomorphism `⟨0, w, hw⟩ ≅ 𝟙_` for any length-0 object. -/
def dotBulletZeroIso (q : K) {n : ℕ} (w : Fin 0 → ℕ) (hw : ∀ i, w i ≤ n) :
    (⟨0, w, hw⟩ : DotUqGlBullet K q n) ≅ 𝟙_ (DotUqGlBullet K q n) :=
  dotBulletCastIso rfl fun i ↦ i.elim0

/-- Single-strand braiding isomorphism $T_0 \mathbf{1}_{(a, b)} : (a) \otimes (b) \xrightarrow{\sim}
(b) \otimes (a)$ in $\dot{U}^n(\mathfrak{gl}_\bullet)$. -/
def dotBulletBraidSingle [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K))
    (v : Kˣ) {n : ℕ} (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    dotBulletSingle (u : K) a ha ⊗ dotBulletSingle (u : K) b hb ≅
      dotBulletSingle (u : K) b hb ⊗ dotBulletSingle (u : K) a ha := by
  have hnb : IsNBounded n (natToGlWeight (finPrepend ![a] ![b])) :=
    isNBounded_natToGlWeight (finPrepend_le (fun i ↦ by fin_cases i; exact ha)
      (fun i ↦ by fin_cases i; exact hb))
  have hswap : swapWeight ⟨0, by omega⟩ (natToGlWeight (finPrepend ![a] ![b])) =
      natToGlWeight (finPrepend ![b] ![a]) := by
    ext j; fin_cases j <;> simp [swapWeight, natToGlWeight, finPrepend, finCons]
  haveI : IsIso (braidGenT (u := u) v (n := n) ⟨0, by omega⟩
      (natToGlWeight (finPrepend ![a] ![b]))) :=
    isIso_braidGenT hq v ⟨0, by omega⟩ _ hnb
  let f : dotTruncObj (K := K) (q := (u : K)) 2 n (natToGlWeight (finPrepend ![a] ![b])) ⟶
      dotTruncObj 2 n (natToGlWeight (finPrepend ![b] ![a])) :=
    braidGenT (u := u) v (n := n) ⟨0, by omega⟩ (natToGlWeight (finPrepend ![a] ![b])) ≫
      eqToHom (congrArg (dotTruncObj 2 n) hswap)
  haveI : IsIso f := IsIso.comp_isIso
  let homB : dotBulletSingle (u : K) a ha ⊗ dotBulletSingle (u : K) b hb ⟶
      dotBulletSingle (u : K) b hb ⊗ dotBulletSingle (u : K) a ha :=
    DotBulletHom.ofEq rfl f
  let invB : dotBulletSingle (u : K) b hb ⊗ dotBulletSingle (u : K) a ha ⟶
      dotBulletSingle (u : K) a ha ⊗ dotBulletSingle (u : K) b hb :=
    DotBulletHom.ofEq rfl (CategoryTheory.inv f)
  exact
    { hom := homB
      inv := invB
      hom_inv_id := by
        apply DotBulletHom.ext_of_eq rfl
        rw [dotBullet_comp_toTrunc_eq (by rfl) (by rfl), dotBullet_id_toTrunc, dotTruncHomCast_rfl]
        simp [homB, invB]
      inv_hom_id := by
        apply DotBulletHom.ext_of_eq rfl
        rw [dotBullet_comp_toTrunc_eq (by rfl) (by rfl), dotBullet_id_toTrunc, dotTruncHomCast_rfl]
        simp [homB, invB] }

/-- Braiding a single weight `(a)` past an arbitrary object `Y` in
$\dot{U}^n(\mathfrak{gl}_\bullet)$, built recursively from `dotBulletBraidSingle`. -/
def dotBulletBraidOne [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K)) (v : Kˣ) {n : ℕ}
    (a : ℕ) (ha : a ≤ n) :
    ∀ {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, w i ≤ n),
      dotBulletSingle (u : K) a ha ⊗ ⟨m, w, hw⟩ ≅ ⟨m, w, hw⟩ ⊗ dotBulletSingle (u : K) a ha
  | 0, w, hw =>
    (Iso.refl _ ⊗ᵢ dotBulletZeroIso (u : K) w hw) ≪≫
    ρ_ (dotBulletSingle (u : K) a ha) ≪≫
    (λ_ (dotBulletSingle (u : K) a ha)).symm ≪≫
    ((dotBulletZeroIso (u : K) w hw).symm ⊗ᵢ Iso.refl _)
  | _ + 1, w, hw =>
    (Iso.refl _ ⊗ᵢ dotBulletConsIso (u : K) w hw) ≪≫
    (α_ (dotBulletSingle (u : K) a ha) (dotBulletSingle (u : K) (w 0) (hw 0))
      (dotBulletTail w hw)).symm ≪≫
    (dotBulletBraidSingle hq v a (w 0) ha (hw 0) ⊗ᵢ Iso.refl _) ≪≫
    (α_ (dotBulletSingle (u : K) (w 0) (hw 0)) (dotBulletSingle (u : K) a ha)
      (dotBulletTail w hw)) ≪≫
    (Iso.refl _ ⊗ᵢ dotBulletBraidOne hq v a ha (fun j ↦ w j.succ) (fun j ↦ hw j.succ)) ≪≫
    (α_ (dotBulletSingle (u : K) (w 0) (hw 0)) (dotBulletTail w hw)
      (dotBulletSingle (u : K) a ha)).symm ≪≫
    ((dotBulletConsIso (u : K) w hw).symm ⊗ᵢ Iso.refl _)

/-- Braiding isomorphism $\beta_{X, Y} = T_{w_{m, p}} \mathbf{1}_{(X, Y)} : X \otimes Y
\xrightarrow{\sim} Y \otimes X$ on $\dot{U}^n(\mathfrak{gl}_\bullet)$
(`arXiv:1210.6437v4`, §6.1). -/
def dotBulletBraidingAux [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K)) (v : Kˣ) {n : ℕ} :
    ∀ {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, w i ≤ n) (Y : DotUqGlBullet K (u : K) n),
      (⟨m, w, hw⟩ : DotUqGlBullet K (u : K) n) ⊗ Y ≅ Y ⊗ ⟨m, w, hw⟩
  | 0, w, hw, Y =>
    (dotBulletZeroIso (u : K) w hw ⊗ᵢ Iso.refl Y) ≪≫
    λ_ Y ≪≫ (ρ_ Y).symm ≪≫
    (Iso.refl Y ⊗ᵢ (dotBulletZeroIso (u : K) w hw).symm)
  | _ + 1, w, hw, Y =>
    (dotBulletConsIso (u : K) w hw ⊗ᵢ Iso.refl Y) ≪≫
    (α_ (dotBulletSingle (u : K) (w 0) (hw 0)) (dotBulletTail w hw) Y) ≪≫
    (Iso.refl _ ⊗ᵢ dotBulletBraidingAux hq v (fun j ↦ w j.succ) (fun j ↦ hw j.succ) Y) ≪≫
    (α_ (dotBulletSingle (u : K) (w 0) (hw 0)) Y (dotBulletTail w hw)).symm ≪≫
    (dotBulletBraidOne hq v (w 0) (hw 0) Y.weight Y.le ⊗ᵢ Iso.refl _) ≪≫
    (α_ Y (dotBulletSingle (u : K) (w 0) (hw 0)) (dotBulletTail w hw)) ≪≫
    (Iso.refl Y ⊗ᵢ (dotBulletConsIso (u : K) w hw).symm)

/-- Braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` on `DotUqGlBullet K (u : K) n`. -/
def dotBulletBraiding [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K)) (v : Kˣ) {n : ℕ}
    (X Y : DotUqGlBullet K (u : K) n) : X ⊗ Y ≅ Y ⊗ X :=
  dotBulletBraidingAux hq v X.weight X.le Y

/-- Compatibility of `phiBullet` with the single-strand braiding `dotBulletBraidSingle`. -/
private theorem phiBullet_map_dotBulletBraidSingle [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    letI := repSLnBraidedCategory hq hv
    Functor.LaxMonoidal.μ (phiBullet hqg n)
        (dotBulletSingle (u : K) a ha) (dotBulletSingle (u : K) b hb) ≫
      (phiBullet hqg n).map (dotBulletBraidSingle hq v a b ha hb).hom =
    (β_ ((phiBullet hqg n).obj (dotBulletSingle (u : K) a ha))
        ((phiBullet hqg n).obj (dotBulletSingle (u : K) b hb))).hom ≫
      Functor.LaxMonoidal.μ (phiBullet hqg n)
        (dotBulletSingle (u : K) b hb) (dotBulletSingle (u : K) a ha) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  let _ := repSLnBraidedCategory hq hv
  apply ObjectProperty.hom_ext
  have hL : (Functor.LaxMonoidal.μ (phiBullet hqg n)
      (dotBulletSingle (u : K) a ha) (dotBulletSingle (u : K) b hb) ≫
      (phiBullet hqg n).map (dotBulletBraidSingle hq v a b ha hb).hom).hom =
      (phiBulletMuIso hqg n (dotBulletSingle (u : K) a ha) (dotBulletSingle (u : K) b hb)).hom.hom ≫
        (phiBulletMapOfEq hqg (dotBulletBraidSingle hq v a b ha hb).hom rfl).hom := by
    rw [phiBullet_map_of_eq hqg (dotBulletBraidSingle hq v a b ha hb).hom rfl]; rfl
  have hR : ((β_ ((phiBullet hqg n).obj (dotBulletSingle (u : K) a ha))
        ((phiBullet hqg n).obj (dotBulletSingle (u : K) b hb))).hom ≫
      Functor.LaxMonoidal.μ (phiBullet hqg n)
        (dotBulletSingle (u : K) b hb) (dotBulletSingle (u : K) a ha)).hom =
      (repSLnBraiding hqg v n (repFundTensor hq' n ![a]) (repFundTensor hq' n ![b])).hom.hom ≫
        (phiBulletMuIso hqg n (dotBulletSingle (u : K) b hb)
          (dotBulletSingle (u : K) a ha)).hom.hom := by
    rw [repSLnBraidedCategory_braiding hq hv]; rfl
  rw [hL, hR]
  dsimp only [phiBulletMuIso, phiBulletMapOfEq, phiBullet, ObjectProperty.isoMk,
    ObjectProperty.homMk, MonoidalCategory.tensorObj, dotBulletTensorObj]
  rw [repSLnBraiding_repFundTensor hq hv (k := ![a]) (l := ![b])
    (fun i ↦ by fin_cases i; exact ha) (fun i ↦ by fin_cases i; exact hb)]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc ((repFundTensorIso hq' n ![b] _).inv ⊗ₘ _),
    tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, tensorHom_id, id_whiskerRight,
    Category.id_comp]
  congr 1
  have hswap : swapWeight ⟨0, by omega⟩ (natToGlWeight (finPrepend ![a] ![b])) =
      natToGlWeight (finPrepend ![b] ![a]) := by
    ext j; fin_cases j <;> simp [swapWeight, natToGlWeight, finPrepend, finCons]
  have htoT : (dotBulletBraidSingle hq v a b ha hb).hom.toTrunc rfl =
      braidGenT (u := u) v (n := n) ⟨0, by omega⟩ (natToGlWeight (finPrepend ![a] ![b])) ≫
        eqToHom (congrArg (dotTruncObj 2 n) hswap) := by
    dsimp only [dotBulletBraidSingle]
    rw [DotBulletHom.toTrunc_ofEq]
  rw [htoT, Functor.map_comp, eqToHom_map]
  have hab : ∀ j, finPrepend ![a] ![b] j ≤ n :=
    finPrepend_le (fun i ↦ by fin_cases i; exact ha) (fun i ↦ by fin_cases i; exact hb)
  have hba : ∀ j, finPrepend ![b] ![a] j ≤ n :=
    finPrepend_le (fun i ↦ by fin_cases i; exact hb) (fun i ↦ by fin_cases i; exact ha)
  have hnb : IsNBounded n (natToGlWeight (finPrepend ![a] ![b])) :=
    isNBounded_natToGlWeight hab
  have hT := phiTruncFunctor_map_braidGenT hqg v ⟨0, by omega⟩
    (natToGlWeight (finPrepend ![a] ![b])) hnb
  have hT' : (eqToIso (phiTruncFunctor_obj_nat hqg (finPrepend ![a] ![b]) hab)).hom ≫
      (phiTruncFunctor hqg 2 n).map
        (braidGenT (u := u) v (n := n) ⟨0, by omega⟩ (natToGlWeight (finPrepend ![a] ![b]))) ≫
      eqToHom (congrArg (phiTruncFunctor hqg 2 n).obj (congrArg (dotTruncObj 2 n) hswap)) ≫
      (eqToIso (phiTruncFunctor_obj_nat hqg (finPrepend ![b] ![a]) hba)).inv ≫
      (eqToIso (fundTensorObj_cast hq' rfl (finPrepend ![b] ![a])
        (finPrepend ![b] ![a]) (fun _ ↦ rfl))).hom =
      (repTensorBraidAdj hqg v n (finPrepend ![a] ![b]) ⟨0, by omega⟩).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n)
          (show swapNatWeight (finPrepend ![a] ![b]) ⟨0, by omega⟩ = finPrepend ![b] ![a] by
            ext j; fin_cases j <;> simp [swapNatWeight, finPrepend, finCons]))).hom := by
    have hto : (fun j ↦ (natToGlWeight (finPrepend ![a] ![b]) j).toNat) = finPrepend ![a] ![b] :=
      funext fun j ↦ Int.toNat_natCast _
    have hT2 := congrArg (fun g ↦
      (eqToIso (congrArg (fundTensorObj hq' n) hto.symm)).hom ≫ g ≫
        (eqToIso (congrArg (fundTensorObj hq' n)
          (show swapNatWeight (fun j ↦ (natToGlWeight (finPrepend ![a] ![b]) j).toNat)
              ⟨0, by omega⟩ = finPrepend ![b] ![a] by
            ext j; fin_cases j <;>
              simp [swapNatWeight, natToGlWeight, finPrepend, finCons]))).hom) hT
    have hconj := eqToIso_repTensorBraidAdj hqg v (n := n) hto.symm ⟨0, by omega⟩
    rw [reassoc_of% hconj] at hT2
    simp only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
      eqToHom_trans] at hT2 ⊢
    exact hT2
  simp only [Category.assoc]
  rw [reassoc_of% hT']
  -- Now compare `(fundTensorPrependIso ![a] ![b]).inv ≫ repTensorBraidAdj ≫ eqToIso` with
  -- `(fundTensorBraid ![a] ![b]).hom ≫ (fundTensorPrependIso ![b] ![a]).inv`
  have hprep : ∀ (x y : ℕ),
      (fundTensorPrependIso hq' n ![x] ![y]).inv =
        (α_ (fundObj hq' n x) (𝟙_ _) (fundObj hq' n y ⊗ 𝟙_ _)).hom ≫
          (fundObj hq' n x ◁ (λ_ (fundObj hq' n y ⊗ 𝟙_ _)).hom) := by
    intro x y
    rw [fundTensorPrependIso_succ_inv, fundTensorPrependIso_zero_inv]; rfl
  have hbraid : (fundTensorBraid hqg v n ![a] ![b]).hom =
      (α_ (fundObj hq' n a) (𝟙_ _) (fundObj hq' n b ⊗ 𝟙_ _)).hom ≫
        (fundObj hq' n a ◁ ((λ_ (fundObj hq' n b ⊗ 𝟙_ _)).hom ≫
          (ρ_ (fundObj hq' n b ⊗ 𝟙_ _)).inv)) ≫
        (α_ (fundObj hq' n a) (fundObj hq' n b ⊗ 𝟙_ _) (𝟙_ _)).inv ≫
        (((α_ (fundObj hq' n a) (fundObj hq' n b) (𝟙_ _)).inv ≫
          ((fundBraid hqg v n a b).hom ▷ 𝟙_ _) ≫
          (α_ (fundObj hq' n b) (fundObj hq' n a) (𝟙_ _)).hom ≫
          (fundObj hq' n b ◁ ((ρ_ (fundObj hq' n a)).hom ≫ (λ_ (fundObj hq' n a)).inv)) ≫
          (α_ (fundObj hq' n b) (𝟙_ _) (fundObj hq' n a)).inv) ▷ 𝟙_ _) ≫
        (α_ (fundObj hq' n b ⊗ 𝟙_ _) (fundObj hq' n a) (𝟙_ _)).hom := by
    rw [fundTensorBraid_succ_hom, fundTensorBraid_zero_hom, fundTensorBraidOne_succ_hom,
      fundTensorBraidOne_zero_hom]
    rfl
  have hrep : (repTensorBraidAdj hqg v n (finPrepend ![a] ![b]) ⟨0, by omega⟩).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n)
        (show swapNatWeight (finPrepend ![a] ![b]) ⟨0, by omega⟩ = finPrepend ![b] ![a] by
          ext j; fin_cases j <;> simp [swapNatWeight, finPrepend, finCons]))).hom =
      (α_ (fundObj hq' n a) (fundObj hq' n b) (𝟙_ _)).inv ≫
        ((fundBraid hqg v n a b).hom ▷ 𝟙_ _) ≫
        (α_ (fundObj hq' n b) (fundObj hq' n a) (𝟙_ _)).hom := by
    rw [repTensorBraidAdj_zero_idx]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id, eqToIso.hom]
    rfl
  rw [hprep a b, hprep b a, hbraid, reassoc_of% hrep]
  -- Pure monoidal coherence in `FiniteHopfModuleCat`!
  have hcoh : ∀ (A B : FiniteHopfModuleCat K (UqSl K (u : K) n)) (f : A ⊗ B ⟶ B ⊗ A),
      (α_ A (𝟙_ _) (B ⊗ 𝟙_ _)).hom ≫ (A ◁ (λ_ (B ⊗ 𝟙_ _)).hom) ≫
        (α_ A B (𝟙_ _)).inv ≫ (f ▷ 𝟙_ _) ≫ (α_ B A (𝟙_ _)).hom =
      (α_ A (𝟙_ _) (B ⊗ 𝟙_ _)).hom ≫
        (A ◁ ((λ_ (B ⊗ 𝟙_ _)).hom ≫ (ρ_ (B ⊗ 𝟙_ _)).inv)) ≫
        (α_ A (B ⊗ 𝟙_ _) (𝟙_ _)).inv ≫
        (((α_ A B (𝟙_ _)).inv ≫ (f ▷ 𝟙_ _) ≫ (α_ B A (𝟙_ _)).hom ≫
          (B ◁ ((ρ_ A).hom ≫ (λ_ A).inv)) ≫ (α_ B (𝟙_ _) A).inv) ▷ 𝟙_ _) ≫
        (α_ (B ⊗ 𝟙_ _) A (𝟙_ _)).hom ≫
        (α_ B (𝟙_ _) (A ⊗ 𝟙_ _)).hom ≫ (B ◁ (λ_ (A ⊗ 𝟙_ _)).hom) := by
    intro A B f
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    have hL : (α_ A (𝟙_ _) (B ⊗ 𝟙_ _)).hom ≫ (A ◁ (λ_ (B ⊗ 𝟙_ _)).hom) ≫
        (A ◁ (ρ_ (B ⊗ 𝟙_ _)).inv) ≫ (α_ A (B ⊗ 𝟙_ _) (𝟙_ _)).inv ≫ ((α_ A B (𝟙_ _)).inv ▷ 𝟙_ _) =
        (α_ A (𝟙_ _) (B ⊗ 𝟙_ _)).hom ≫ (A ◁ (λ_ (B ⊗ 𝟙_ _)).hom) ≫ (α_ A B (𝟙_ _)).inv ≫
          (ρ_ ((A ⊗ B) ⊗ 𝟙_ _)).inv := by
      monoidal_coherence
    have hR : ((α_ B A (𝟙_ _)).hom ▷ 𝟙_ _) ≫ ((B ◁ (ρ_ A).hom) ▷ 𝟙_ _) ≫
        ((B ◁ (λ_ A).inv) ▷ 𝟙_ _) ≫ ((α_ B (𝟙_ _) A).inv ▷ 𝟙_ _) ≫
        (α_ (B ⊗ 𝟙_ _) A (𝟙_ _)).hom ≫ (α_ B (𝟙_ _) (A ⊗ 𝟙_ _)).hom ≫
        (B ◁ (λ_ (A ⊗ 𝟙_ _)).hom) =
        (ρ_ ((B ⊗ A) ⊗ 𝟙_ _)).hom ≫ (α_ B A (𝟙_ _)).hom := by
      monoidal_coherence
    calc (α_ A (𝟙_ _) (B ⊗ 𝟙_ _)).hom ≫ (A ◁ (λ_ (B ⊗ 𝟙_ _)).hom) ≫
          (α_ A B (𝟙_ _)).inv ≫ (f ▷ 𝟙_ _) ≫ (α_ B A (𝟙_ _)).hom
        = ((α_ A (𝟙_ _) (B ⊗ 𝟙_ _)).hom ≫ (A ◁ (λ_ (B ⊗ 𝟙_ _)).hom) ≫
            (α_ A B (𝟙_ _)).inv ≫ (ρ_ ((A ⊗ B) ⊗ 𝟙_ _)).inv) ≫
          ((f ▷ 𝟙_ _) ▷ 𝟙_ _) ≫ ((ρ_ ((B ⊗ A) ⊗ 𝟙_ _)).hom ≫ (α_ B A (𝟙_ _)).hom) := by
          simp only [Category.assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
      _ = _ := by rw [← hL, ← hR]; simp only [Category.assoc]
  have hc := hcoh (fundObj hq' n a) (fundObj hq' n b) (fundBraid hqg v n a b).hom
  have hgoal : ((α_ (fundObj hq' n a) (𝟙_ _) (fundObj hq' n b ⊗ 𝟙_ _)).hom ≫
        (fundObj hq' n a ◁ (λ_ (fundObj hq' n b ⊗ 𝟙_ _)).hom)) ≫
      ((α_ (fundObj hq' n a) (fundObj hq' n b) (𝟙_ _)).inv ≫
        ((fundBraid hqg v n a b).hom ▷ 𝟙_ _) ≫
        (α_ (fundObj hq' n b) (fundObj hq' n a) (𝟙_ _)).hom) ≫
      (repFundTensorIso hq' n (finPrepend ![b] ![a]) hba).inv =
    ((α_ (fundObj hq' n a) (𝟙_ _) (fundObj hq' n b ⊗ 𝟙_ _)).hom ≫
      (fundObj hq' n a ◁ ((λ_ (fundObj hq' n b ⊗ 𝟙_ _)).hom ≫
        (ρ_ (fundObj hq' n b ⊗ 𝟙_ _)).inv)) ≫
      (α_ (fundObj hq' n a) (fundObj hq' n b ⊗ 𝟙_ _) (𝟙_ _)).inv ≫
      (((α_ (fundObj hq' n a) (fundObj hq' n b) (𝟙_ _)).inv ≫
        ((fundBraid hqg v n a b).hom ▷ 𝟙_ _) ≫
        (α_ (fundObj hq' n b) (fundObj hq' n a) (𝟙_ _)).hom ≫
        (fundObj hq' n b ◁ ((ρ_ (fundObj hq' n a)).hom ≫ (λ_ (fundObj hq' n a)).inv)) ≫
        (α_ (fundObj hq' n b) (𝟙_ _) (fundObj hq' n a)).inv) ▷ 𝟙_ _) ≫
      (α_ (fundObj hq' n b ⊗ 𝟙_ _) (fundObj hq' n a) (𝟙_ _)).hom) ≫
    ((α_ (fundObj hq' n b) (𝟙_ _) (fundObj hq' n a ⊗ 𝟙_ _)).hom ≫
      (fundObj hq' n b ◁ (λ_ (fundObj hq' n a ⊗ 𝟙_ _)).hom)) ≫
    (repFundTensorIso hq' n (finPrepend ![b] ![a]) hba).inv := by
    simp only [Category.assoc]
    exact (reassoc_of% hc) (repFundTensorIso hq' n (finPrepend ![b] ![a]) hba).inv
  exact hgoal

/-- Compatibility of `phiBullet` with `dotBulletBraidOne` by induction on `m`. -/
private theorem phiBullet_map_dotBulletBraidOne [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (a : ℕ) (ha : a ≤ n) :
    ∀ {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, w i ≤ n),
      let hqg := isGenericQuantumParameter_of_transcendental hq
      letI := repSLnBraidedCategory hq hv
      Functor.LaxMonoidal.μ (phiBullet hqg n)
          (dotBulletSingle (u : K) a ha) ⟨m, w, hw⟩ ≫
        (phiBullet hqg n).map (dotBulletBraidOne hq v a ha w hw).hom =
      (β_ ((phiBullet hqg n).obj (dotBulletSingle (u : K) a ha))
          ((phiBullet hqg n).obj ⟨m, w, hw⟩)).hom ≫
        Functor.LaxMonoidal.μ (phiBullet hqg n)
          ⟨m, w, hw⟩ (dotBulletSingle (u : K) a ha)
  | 0, w, hw => by
    dsimp only
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let _ := repSLnBraidedCategory hq hv
    let F := phiBullet hqg n
    let A := dotBulletSingle (u : K) a ha
    let Y : DotUqGlBullet K (u : K) n := ⟨0, w, hw⟩
    let e : Y ≅ 𝟙_ (DotUqGlBullet K (u : K) n) := dotBulletZeroIso (u : K) w hw
    have hdef : (dotBulletBraidOne hq v a ha w hw).hom =
        (A ◁ e.hom) ≫ (ρ_ A).hom ≫ (λ_ A).inv ≫ (e.inv ▷ A) := by
      simp [dotBulletBraidOne, A, e, id_tensorHom, tensorHom_id]
    rw [hdef, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc F A e.hom]
    rw [Functor.Monoidal.map_rightUnitor_assoc F A, Functor.Monoidal.map_leftUnitor_inv_assoc F A]
    rw [← Functor.LaxMonoidal.μ_natural_left F e.inv A]
    simp only [Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
    have hunit : (F.obj A ◁ (F.map e.hom ≫ Functor.OplaxMonoidal.η F)) ≫
        (ρ_ (F.obj A)).hom ≫ (λ_ (F.obj A)).inv ≫
        ((Functor.LaxMonoidal.ε F ≫ F.map e.inv) ▷ F.obj A) =
        (β_ (F.obj A) (F.obj Y)).hom := by
      have hnat := BraidedCategory.braiding_naturality_right (F.obj A)
        (F.map e.hom ≫ Functor.OplaxMonoidal.η F)
      have hbr : (β_ (F.obj A) (𝟙_ _)).hom = (ρ_ (F.obj A)).hom ≫ (λ_ (F.obj A)).inv :=
        (Iso.eq_comp_inv (λ_ (F.obj A))).mpr (braiding_leftUnitor (F.obj A))
      rw [hbr] at hnat
      have hinv : (F.map e.hom ≫ Functor.OplaxMonoidal.η F) ≫
          (Functor.LaxMonoidal.ε F ≫ F.map e.inv) = 𝟙 (F.obj Y) := by
        rw [Category.assoc, Functor.Monoidal.η_ε_assoc, ← Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id]
      have h1 := congrArg (· ≫ ((Functor.LaxMonoidal.ε F ≫ F.map e.inv) ▷ F.obj A)) hnat
      simpa only [Category.assoc, ← comp_whiskerRight, hinv, id_whiskerRight, Category.comp_id]
        using h1
    slice_lhs 1 4 => rw [hunit]
  | m + 1, w, hw => by
    dsimp only
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let _ := repSLnBraidedCategory hq hv
    let F := phiBullet hqg n
    let A := dotBulletSingle (u : K) a ha
    let B := dotBulletSingle (u : K) (w 0) (hw 0)
    let C' : DotUqGlBullet K (u : K) n := dotBulletTail w hw
    let Y : DotUqGlBullet K (u : K) n := ⟨m + 1, w, hw⟩
    let e : Y ≅ B ⊗ C' := dotBulletConsIso (u : K) w hw
    -- Fold local abbreviations `F`, `A`, `Y` in the goal
    change Functor.LaxMonoidal.μ F A Y ≫ F.map (dotBulletBraidOne hq v a ha w hw).hom =
      (β_ (F.obj A) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y A
    let fSingle : A ⊗ B ⟶ B ⊗ A := (dotBulletBraidSingle hq v a (w 0) ha (hw 0)).hom
    let fTail : A ⊗ C' ⟶ C' ⊗ A :=
      (dotBulletBraidOne hq v a ha (fun j ↦ w j.succ) (fun j ↦ hw j.succ)).hom
    have ih : Functor.LaxMonoidal.μ F A C' ≫ F.map fTail =
        (β_ (F.obj A) (F.obj C')).hom ≫ Functor.LaxMonoidal.μ F C' A :=
      phiBullet_map_dotBulletBraidOne hq hv a ha (fun j ↦ w j.succ) (fun j ↦ hw j.succ)
    have hsingle : Functor.LaxMonoidal.μ F A B ≫ F.map fSingle =
        (β_ (F.obj A) (F.obj B)).hom ≫ Functor.LaxMonoidal.μ F B A :=
      phiBullet_map_dotBulletBraidSingle hq hv a (w 0) ha (hw 0)
    have hdef : (dotBulletBraidOne hq v a ha w hw).hom =
        (A ◁ e.hom) ≫ (α_ A B C').inv ≫ (fSingle ▷ C') ≫ (α_ B A C').hom ≫
        (B ◁ fTail) ≫ (α_ B C' A).inv ≫ (e.inv ▷ A) := by
      simp [dotBulletBraidOne, A, B, C', e, fSingle, fTail, id_tensorHom, tensorHom_id]
    rw [hdef]
    simp only [Functor.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc F A e.hom]
    rw [Functor.Monoidal.map_associator_inv_assoc F A B C']
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc F fSingle C',
      ← comp_whiskerRight_assoc, hsingle, comp_whiskerRight_assoc]
    rw [Functor.Monoidal.map_associator_assoc F B A C']
    simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc F B fTail,
      ← whiskerLeft_comp_assoc (F.obj B), ih, whiskerLeft_comp_assoc]
    rw [Functor.Monoidal.map_associator_inv_assoc F B C' A]
    simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left F e.inv A]
    -- Collapse `F.obj A ◁ δ F B C' ≫ (α_ ...).inv ≫ ... ≫ (μ F B C' ▷ F.obj A)` via hexagon_forward
    have hhex := monoidal_braid_one_step (A := F.obj A) (B := F.obj B) (C' := F.obj C')
    rw [← Category.assoc (α_ (F.obj A) (F.obj B) (F.obj C')).inv,
      ← Category.assoc _ (α_ (F.obj B) (F.obj A) (F.obj C')).hom,
      ← Category.assoc _ (F.obj B ◁ (β_ (F.obj A) (F.obj C')).hom),
      ← Category.assoc _ (α_ (F.obj B) (F.obj C') (F.obj A)).inv]
    simp only [Category.assoc] at hhex ⊢
    slice_lhs 3 7 => rw [hhex]
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc (F.obj A)
        (Functor.OplaxMonoidal.δ F B C'),
      ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight, Category.id_comp]
    rw [BraidedCategory.braiding_naturality_right_assoc (F.obj A) (F.map e.hom),
      ← comp_whiskerRight_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]

/-- **Theorem 6.2.1 (`th:braiding`, braiding preservation)**: $\Phi_\bullet^n$ sends
`dotBulletBraiding X Y` to the $R$-matrix braiding on $\mathcal{R}ep(\mathrm{SL}_n)$. -/
theorem phiBullet_map_dotBulletBraiding [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (X Y : DotUqGlBullet K (u : K) n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    letI := repSLnBraidedCategory hq hv
    Functor.LaxMonoidal.μ (phiBullet hqg n) X Y ≫
      (phiBullet hqg n).map (dotBulletBraiding hq v X Y).hom =
    (β_ ((phiBullet hqg n).obj X) ((phiBullet hqg n).obj Y)).hom ≫
      Functor.LaxMonoidal.μ (phiBullet hqg n) Y X := by
  rcases X with ⟨m, w, hw⟩
  -- Unfold `dotBulletBraiding` to `dotBulletBraidingAux` on `⟨m, w, hw⟩`
  change let hqg := isGenericQuantumParameter_of_transcendental hq
    letI := repSLnBraidedCategory hq hv
    Functor.LaxMonoidal.μ (phiBullet hqg n) ⟨m, w, hw⟩ Y ≫
      (phiBullet hqg n).map (dotBulletBraidingAux hq v w hw Y).hom =
    (β_ ((phiBullet hqg n).obj ⟨m, w, hw⟩) ((phiBullet hqg n).obj Y)).hom ≫
      Functor.LaxMonoidal.μ (phiBullet hqg n) Y ⟨m, w, hw⟩
  induction m with
  | zero =>
    dsimp only
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let _ := repSLnBraidedCategory hq hv
    let F := phiBullet hqg n
    let X0 : DotUqGlBullet K (u : K) n := ⟨0, w, hw⟩
    let e : X0 ≅ 𝟙_ (DotUqGlBullet K (u : K) n) := dotBulletZeroIso (u : K) w hw
    have hdef : (dotBulletBraidingAux hq v w hw Y).hom =
        (e.hom ▷ Y) ≫ (λ_ Y).hom ≫ (ρ_ Y).inv ≫ (Y ◁ e.inv) := by
      simp [dotBulletBraidingAux, e, id_tensorHom, tensorHom_id]
    rw [hdef, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc F e.hom Y]
    rw [Functor.Monoidal.map_leftUnitor_assoc F Y, Functor.Monoidal.map_rightUnitor_inv_assoc F Y]
    rw [← Functor.LaxMonoidal.μ_natural_right F Y e.inv]
    simp only [Functor.Monoidal.μ_δ_assoc]
    have hunit : (Functor.OplaxMonoidal.η F ▷ F.obj Y) ≫ (λ_ (F.obj Y)).hom ≫
        (ρ_ (F.obj Y)).inv ≫ (F.obj Y ◁ Functor.LaxMonoidal.ε F) =
        (β_ (F.obj (𝟙_ _)) (F.obj Y)).hom := by
      have hnat := BraidedCategory.braiding_naturality_left (Functor.OplaxMonoidal.η F) (F.obj Y)
      have hbr : (β_ (𝟙_ _) (F.obj Y)).hom = (λ_ (F.obj Y)).hom ≫ (ρ_ (F.obj Y)).inv :=
        (Iso.eq_comp_inv (ρ_ (F.obj Y))).mpr (braiding_rightUnitor (F.obj Y))
      rw [hbr] at hnat
      have h1 := congrArg (fun g ↦ g ≫ (F.obj Y ◁ Functor.LaxMonoidal.ε F)) hnat
      simp only [Category.assoc, ← whiskerLeft_comp, Functor.Monoidal.η_ε, whiskerLeft_id,
        Category.comp_id] at h1
      exact h1
    slice_lhs 2 5 => rw [hunit]
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_left_assoc (F.map e.hom) (F.obj Y),
      ← whiskerLeft_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp]
  | succ m ih =>
    dsimp only
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let _ := repSLnBraidedCategory hq hv
    let F := phiBullet hqg n
    let A := dotBulletSingle (u : K) (w 0) (hw 0)
    let B : DotUqGlBullet K (u : K) n := dotBulletTail w hw
    let X1 : DotUqGlBullet K (u : K) n := ⟨m + 1, w, hw⟩
    let e : X1 ≅ A ⊗ B := dotBulletConsIso (u : K) w hw
    let fTail : B ⊗ Y ⟶ Y ⊗ B :=
      (dotBulletBraidingAux hq v (fun j ↦ w j.succ) (fun j ↦ hw j.succ) Y).hom
    let fOne : A ⊗ Y ⟶ Y ⊗ A := (dotBulletBraidOne hq v (w 0) (hw 0) Y.weight Y.le).hom
    -- Fold local abbreviations `F`, `X1` in the goal
    change Functor.LaxMonoidal.μ F X1 Y ≫ F.map (dotBulletBraidingAux hq v w hw Y).hom =
      (β_ (F.obj X1) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y X1
    have ih' : Functor.LaxMonoidal.μ F B Y ≫ F.map fTail =
        (β_ (F.obj B) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y B :=
      ih (fun j ↦ w j.succ) (fun j ↦ hw j.succ)
    have hone : Functor.LaxMonoidal.μ F A Y ≫ F.map fOne =
        (β_ (F.obj A) (F.obj Y)).hom ≫ Functor.LaxMonoidal.μ F Y A :=
      phiBullet_map_dotBulletBraidOne hq hv (w 0) (hw 0) Y.weight Y.le
    have hdef : (dotBulletBraidingAux hq v w hw Y).hom =
        (e.hom ▷ Y) ≫ (α_ A B Y).hom ≫ (A ◁ fTail) ≫ (α_ A Y B).inv ≫
        (fOne ▷ B) ≫ (α_ Y A B).hom ≫ (Y ◁ e.inv) := by
      simp [dotBulletBraidingAux, A, B, e, fTail, fOne, id_tensorHom, tensorHom_id]
    rw [hdef]
    simp only [Functor.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc F e.hom Y]
    rw [Functor.Monoidal.map_associator_assoc F A B Y]
    simp only [Functor.Monoidal.μ_δ_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc F A fTail,
      ← whiskerLeft_comp_assoc, ih', whiskerLeft_comp_assoc]
    rw [Functor.Monoidal.map_associator_inv_assoc F A Y B]
    simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc F fOne B,
      ← comp_whiskerRight_assoc (Functor.LaxMonoidal.μ F A Y), hone, comp_whiskerRight_assoc]
    rw [Functor.Monoidal.map_associator_assoc F Y A B]
    simp only [Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right F Y e.inv]
    have hhex := monoidal_braid_block_step (A := F.obj A) (B := F.obj B) (C' := F.obj Y)
    slice_lhs 3 7 => rw [hhex]
    simp only [Category.assoc]
    rw [BraidedCategory.braiding_naturality_left_assoc
        (Functor.OplaxMonoidal.δ F A B) (F.obj Y),
      ← whiskerLeft_comp_assoc, Functor.Monoidal.δ_μ, whiskerLeft_id, Category.id_comp]
    rw [BraidedCategory.braiding_naturality_left_assoc (F.map e.hom) (F.obj Y),
      ← whiskerLeft_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, whiskerLeft_id, Category.id_comp]

/-- **Theorem 6.1.4** (`arXiv:1210.6437v4`, §6.1): braided monoidal category structure on
$\dot{U}^n(\mathfrak{gl}_\bullet)$ induced by `dotBulletBraiding` (with chosen $v^n = u$). -/
@[expose, instance_reducible]
def dotUqGlBulletBraidedCategory [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K)) :
    BraidedCategory (DotUqGlBullet K (u : K) n) :=
  letI := repSLnBraidedCategory hq hv
  letI := phiBullet_faithful hq n
  BraidedCategory.ofFaithful (phiBullet (isGenericQuantumParameter_of_transcendental hq) n)
    (dotBulletBraiding hq v) (phiBullet_map_dotBulletBraiding hq hv)

/-- **Lemma 6.1.3 (`le:natural`, left naturality)**: `dotBulletBraiding` is natural in the left
argument. -/
theorem dotBulletBraiding_naturality_left [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {X₁ X₂ : DotUqGlBullet K (u : K) n} (f : X₁ ⟶ X₂) (Y : DotUqGlBullet K (u : K) n) :
    (f ▷ Y) ≫ (dotBulletBraiding hq v X₂ Y).hom =
      (dotBulletBraiding hq v X₁ Y).hom ≫ (Y ◁ f) :=
  (dotUqGlBulletBraidedCategory hq hv).braiding_naturality_left f Y

/-- **Lemma 6.1.3 (`le:natural`, right naturality)**: `dotBulletBraiding` is natural in the right
argument. -/
theorem dotBulletBraiding_naturality_right [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (X : DotUqGlBullet K (u : K) n) {Y₁ Y₂ : DotUqGlBullet K (u : K) n} (g : Y₁ ⟶ Y₂) :
    (X ◁ g) ≫ (dotBulletBraiding hq v X Y₂).hom =
      (dotBulletBraiding hq v X Y₁).hom ≫ (g ▷ X) :=
  (dotUqGlBulletBraidedCategory hq hv).braiding_naturality_right X g

/-- **Theorem 6.2.1 (`th:braiding`)**: the functor
$\Phi_\bullet^n : \dot{U}^n(\mathfrak{gl}_\bullet) \to \mathcal{R}ep(\mathrm{SL}_n)$
is a braided monoidal functor. -/
@[instance_reducible]
def phiBulletBraided [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K)) :
    letI := dotUqGlBulletBraidedCategory hq hv
    letI := repSLnBraidedCategory hq hv
    (phiBullet (isGenericQuantumParameter_of_transcendental hq) n).Braided :=
  letI := dotUqGlBulletBraidedCategory hq hv
  letI := repSLnBraidedCategory hq hv
  { braided := phiBullet_map_dotBulletBraiding hq hv }

end PhiBulletFunctor

end Papers.arxiv_1210_6437
