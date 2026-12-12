/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderSerre

/-!
# Symmetric Quantum Serre Relations in $\mathcal{S}p(\mathrm{SL}_n)$

Uses opposite (`Cᵒᵖ`) and monoidal-opposite (`Cᴹᵒᵖ`) duality on `UpwardLadderData` from
`SpiderSerre.lean` to derive the remaining three divided-power quantum Serre relations in
`Spider K q n`:
- `Spider.serre_web_divided_F010`: $F_0 F_1 F_0 = F_1 F_0^{(2)} + F_0^{(2)} F_1$;
- `Spider.serre_web_divided_F101`: $F_1 F_0 F_1 = F_1^{(2)} F_0 + F_0 F_1^{(2)}$;
- `Spider.serre_web_divided_E101`: $E_1 E_0 E_1 = E_0 E_1^{(2)} + E_1^{(2)} E_0$.

Together with `Spider.serre_web_divided` ($E_0 E_1 E_0$), these cover all four adjacent-index
Serre relations needed to construct $\Psi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to
\mathcal{S}p(\mathrm{SL}_n)$ (Proposition 5.2.1 `prop:psi` of `arXiv:1210.6437v4`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Opposite MonoidalOpposite TauCeti

namespace Papers.arxiv_1210_6437

universe u

private theorem eqToHom_unop {C : Type*} [Category* C] {A B : Cᵒᵖ} (h : A = B) :
    (eqToHom h).unop = eqToHom (congrArg unop h.symm) := by
  subst h; rfl

private theorem eqToIso_hom_unop_self {C : Type*} [Category* C] {A : Cᵒᵖ} (h : A = A) :
    (eqToIso h).hom.unop = 𝟙 A.unop := rfl

private theorem eqToIso_hom_unmop_self {C : Type*} [Category* C] {A : Cᴹᵒᵖ} (h : A = A) :
    (eqToIso h).hom.unmop = 𝟙 A.unmop := rfl

private theorem eqToIso_hom_unmop_unop_self {C : Type*} [Category* C] {A : (Cᵒᵖ)ᴹᵒᵖ} (h : A = A) :
    (eqToIso h).hom.unmop.unop = 𝟙 A.unmop.unop := rfl

private theorem eqToHom_unmop {C : Type*} [Category* C] {A B : Cᴹᵒᵖ} (h : A = B) :
    (eqToHom h).unmop = eqToHom (congrArg unmop h) := by
  subst h; rfl

private theorem eqToIso_op_hom {C : Type*} [Category* C] {A B : C} (h : A = B) :
    (eqToIso (congrArg op h)).hom = (eqToIso h).inv.op := by
  subst h; rfl

private theorem eqToIso_mop_hom {C : Type*} [Category* C] {A B : C} (h : A = B) :
    (eqToIso (congrArg mop h)).hom = (eqToIso h).hom.mop := by
  subst h; rfl

private theorem eqToIso_tensorHom_comp_family {C : Type*} [Category* C] [MonoidalCategory C]
    {obj : ℕ → C} {φ ψ : ℕ → ℕ → ℕ}
    (f : ∀ a b, obj a ⊗ obj b ⟶ obj (φ a b) ⊗ obj (ψ a b))
    {a a' b b' c d : ℕ} (ha : a = a') (hb : b = b')
    (hc : φ a' b' = c) (hd : ψ a' b' = d) :
    ((eqToIso (congrArg obj ha)).hom ⊗ₘ (eqToIso (congrArg obj hb)).hom) ≫
      f a' b' ≫
      ((eqToIso (congrArg obj hc)).hom ⊗ₘ (eqToIso (congrArg obj hd)).hom) =
    f a b ≫
      ((eqToIso (congrArg obj (by subst ha; subst hb; exact hc))).hom ⊗ₘ
        (eqToIso (congrArg obj (by subst ha; subst hb; exact hd))).hom) := by
  subst ha; subst hb
  simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.id_comp]

private theorem eqToHom_tensorHom_comp_two {C : Type*} [Category* C] [MonoidalCategory C]
    {obj : ℕ → C} {φ₁ ψ₁ φ₂ ψ₂ : ℕ → ℕ → ℕ}
    (f : ∀ a b, obj a ⊗ obj b ⟶ obj (φ₁ a b) ⊗ obj (ψ₁ a b))
    (g : ∀ a b, obj a ⊗ obj b ⟶ obj (φ₂ a b) ⊗ obj (ψ₂ a b))
    {a b a₁ b₁ a₂ b₂ k l : ℕ}
    (ha₂ : a = a₂) (hb₂ : b = b₂)
    (ha₁ : φ₁ a₂ b₂ = a₁) (hb₁ : ψ₁ a₂ b₂ = b₁)
    (hk : φ₂ a₁ b₁ = k) (hl : ψ₂ a₁ b₁ = l) :
    f a b ≫ g (φ₁ a b) (ψ₁ a b) ≫
      (eqToHom (congrArg obj (by subst ha₂; subst hb₂; subst ha₁; subst hb₁; exact hk)) ⊗ₘ
        eqToHom (congrArg obj (by subst ha₂; subst hb₂; subst ha₁; subst hb₁; exact hl))) =
    (eqToHom (congrArg obj ha₂) ⊗ₘ eqToHom (congrArg obj hb₂)) ≫
      f a₂ b₂ ≫
      (eqToHom (congrArg obj ha₁) ⊗ₘ eqToHom (congrArg obj hb₁)) ≫
      g a₁ b₁ ≫
      (eqToHom (congrArg obj hk) ⊗ₘ eqToHom (congrArg obj hl)) := by
  subst ha₂; subst hb₂; subst ha₁; subst hb₁
  simp only [eqToHom_refl, tensorHom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

section SerreSymAll

variable {K : Type u} [Field K]

section OpMopDefs

variable {C : Type*} [Category* C] [Preadditive C] [Linear K C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]

private local instance opMonoidalPreadditive : MonoidalPreadditive Cᵒᵖ where
  whiskerLeft_zero := by
    intro _ _ _; exact Quiver.Hom.unop_inj (by change _ ◁ (0 : _ ⟶ _) = 0; simp)
  zero_whiskerRight := by
    intro _ _ _; exact Quiver.Hom.unop_inj (by change (0 : _ ⟶ _) ▷ _ = 0; simp)
  whiskerLeft_add := by
    intro _ _ _ f g; exact Quiver.Hom.unop_inj (by change _ ◁ (f.unop + g.unop) = _; simp)
  add_whiskerRight := by
    intro _ _ _ f g; exact Quiver.Hom.unop_inj (by change (f.unop + g.unop) ▷ _ = _; simp)

private local instance opMonoidalLinear : MonoidalLinear K Cᵒᵖ where
  whiskerLeft_smul := by
    intro _ _ _ c f; exact Quiver.Hom.unop_inj (by change _ ◁ (c • f.unop) = c • (_ ◁ f.unop); simp)
  smul_whiskerRight := by
    intro c _ _ f _; exact Quiver.Hom.unop_inj (by change (c • f.unop) ▷ _ = c • (f.unop ▷ _); simp)

private local instance mopPreadditive : Preadditive Cᴹᵒᵖ where
  homGroup X Y :=
    { add := fun f g ↦ (f.unmop + g.unmop).mop
      zero := (0 : unmop X ⟶ unmop Y).mop
      neg := fun f ↦ (-f.unmop).mop
      sub := fun f g ↦ (f.unmop - g.unmop).mop
      nsmul := fun n f ↦ (n • f.unmop).mop
      zsmul := fun n f ↦ (n • f.unmop).mop
      add_assoc := fun f g h ↦ Quiver.Hom.unmop_inj (add_assoc f.unmop g.unmop h.unmop)
      zero_add := fun f ↦ Quiver.Hom.unmop_inj (zero_add f.unmop)
      add_zero := fun f ↦ Quiver.Hom.unmop_inj (add_zero f.unmop)
      neg_add_cancel := fun f ↦ Quiver.Hom.unmop_inj (neg_add_cancel f.unmop)
      add_comm := fun f g ↦ Quiver.Hom.unmop_inj (add_comm f.unmop g.unmop)
      sub_eq_add_neg := fun f g ↦ Quiver.Hom.unmop_inj (sub_eq_add_neg f.unmop g.unmop)
      nsmul_zero := fun f ↦ Quiver.Hom.unmop_inj (zero_nsmul f.unmop)
      nsmul_succ := fun n f ↦ Quiver.Hom.unmop_inj (succ_nsmul f.unmop n)
      zsmul_zero' := fun f ↦ Quiver.Hom.unmop_inj (zero_zsmul f.unmop)
      zsmul_succ' := fun n f ↦ Quiver.Hom.unmop_inj (by
        -- Unfold `zsmul` and `+` on `Cᴹᵒᵖ` morphisms via `unmop`.
        change (((n.succ : ℕ) : ℤ) • f.unmop) = ((n : ℤ) • f.unmop) + f.unmop
        rw [Nat.cast_succ, add_zsmul, one_zsmul])
      zsmul_neg' := fun n f ↦ Quiver.Hom.unmop_inj (by
        -- Unfold `zsmul` and `-` on `Cᴹᵒᵖ` morphisms via `unmop`.
        change Int.negSucc n • f.unmop = -(((n.succ : ℕ) : ℤ) • f.unmop)
        rw [negSucc_zsmul, natCast_zsmul]) }
  add_comp _ _ _ f g h := Quiver.Hom.unmop_inj (Preadditive.add_comp _ _ _ f.unmop g.unmop h.unmop)
  comp_add _ _ _ f g h := Quiver.Hom.unmop_inj (Preadditive.comp_add _ _ _ f.unmop g.unmop h.unmop)

private local instance mopLinear : Linear K Cᴹᵒᵖ where
  homModule _ _ :=
    { smul := fun c f ↦ (c • f.unmop).mop
      one_smul := fun f ↦ Quiver.Hom.unmop_inj (one_smul K f.unmop)
      mul_smul := fun a b f ↦ Quiver.Hom.unmop_inj (mul_smul a b f.unmop)
      smul_zero := fun a ↦ Quiver.Hom.unmop_inj (smul_zero a)
      smul_add := fun a f g ↦ Quiver.Hom.unmop_inj (smul_add a f.unmop g.unmop)
      add_smul := fun a b f ↦ Quiver.Hom.unmop_inj (add_smul a b f.unmop)
      zero_smul := fun f ↦ Quiver.Hom.unmop_inj (zero_smul K f.unmop) }
  smul_comp _ _ _ c f g := Quiver.Hom.unmop_inj (Linear.smul_comp _ _ _ c f.unmop g.unmop)
  comp_smul _ _ _ f c g := Quiver.Hom.unmop_inj (Linear.comp_smul _ _ _ f.unmop c g.unmop)

private local instance mopMonoidalPreadditive : MonoidalPreadditive Cᴹᵒᵖ where
  whiskerLeft_zero := by
    intro _ _ _; exact Quiver.Hom.unmop_inj (by change (0 : _ ⟶ _) ▷ _ = 0; simp)
  zero_whiskerRight := by
    intro _ _ _; exact Quiver.Hom.unmop_inj (by change _ ◁ (0 : _ ⟶ _) = 0; simp)
  whiskerLeft_add := by
    intro _ _ _ f g
    exact Quiver.Hom.unmop_inj (by change (f.unmop + g.unmop) ▷ _ = f.unmop ▷ _ + g.unmop ▷ _; simp)
  add_whiskerRight := by
    intro _ _ _ f g
    exact Quiver.Hom.unmop_inj (by change _ ◁ (f.unmop + g.unmop) = _ ◁ f.unmop + _ ◁ g.unmop; simp)

private local instance mopMonoidalLinear : MonoidalLinear K Cᴹᵒᵖ where
  whiskerLeft_smul := by
    intro _ _ _ c f
    exact Quiver.Hom.unmop_inj (by change (c • f.unmop) ▷ _ = c • (f.unmop ▷ _); simp)
  smul_whiskerRight := by
    intro c _ _ f _
    exact Quiver.Hom.unmop_inj (by change _ ◁ (c • f.unmop) = c • (_ ◁ f.unmop); simp)

omit [Field K] [Linear K C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem hom_unop_add {X Y : Cᵒᵖ} (f g : X ⟶ Y) :
    (f + g).unop = f.unop + g.unop := rfl

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem hom_unop_smul {X Y : Cᵒᵖ} (c : K) (f : X ⟶ Y) :
    (c • f).unop = c • f.unop := rfl

omit [Field K] [Linear K C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem hom_unop_zero {X Y : Cᵒᵖ} : (0 : X ⟶ Y).unop = 0 := rfl

omit [Field K] [Linear K C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem hom_unmop_zero {X Y : Cᴹᵒᵖ} : (0 : X ⟶ Y).unmop = 0 := rfl

omit [Field K] [Linear K C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem unop_sum {ι : Type*} {X Y : Cᵒᵖ} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).unop = ∑ i ∈ s, (f i).unop := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).unop + ·) ih

omit [Field K] [Linear K C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C] in
private theorem unmop_sum {ι : Type*} {X Y : Cᴹᵒᵖ} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ i ∈ s, f i).unmop = ∑ i ∈ s, (f i).unmop := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).unmop + ·) ih

/-- Full symmetric upward-ladder package closed under both `op` and `mop`. -/
private structure UpwardLadderSym (K : Type u) [Field K] (q : K) (n : ℕ)
    (C : Type*) [Category* C] [Preadditive C] [Linear K C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear K C]
    extends UpwardLadderData K q n C where
  assoc_merge (k l m : ℕ) (hklm : k + l + m ≤ n) :
    (merge k l (by omega) ▷ obj m) ≫ merge (k + l) m hklm =
      (α_ (obj k) (obj l) (obj m)).hom ≫
        (obj k ◁ merge l m (by omega)) ≫ merge k (l + m) (by omega) ≫
        (eqToIso (by rw [Nat.add_assoc])).hom
  ladderF_eq_zero {k l r : ℕ} (h : ¬ (k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n)) :
    ladderF k l r = 0
  ladderF_zero {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    ladderF k l 0 = ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom)
  ladderE_full {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k + l ≤ n) :
    ladderE k l k =
      merge k l hkl ≫ (eqToIso (by rw [Nat.add_comm])).hom ≫ (λ_ (obj (l + k))).inv ≫
        ((eqToIso (by rw [Nat.sub_self]; exact obj_zero.symm)).hom ▷ obj (l + k))
  ladderF_left_zero {l r : ℕ} (hl : l ≤ n) (hr : r ≤ l) :
    ladderF 0 l r =
      ((eqToIso obj_zero).hom ▷ obj l) ≫ (λ_ (obj l)).hom ≫
        (eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        split r (l - r) (by omega) ≫ ((eqToIso (by rw [Nat.zero_add])).hom ▷ obj (l - r))
  square_switch_EF (k l r s : ℕ) (hk : k ≤ n) (hl : l ≤ n)
      (hr : r ≤ l) (hkr : k + r ≤ n) (hs : s ≤ k + r) (hls : l - r + s ≤ n) :
    ladderF k l r ≫ ladderE (k + r) (l - r) s =
      ∑ t ∈ Finset.range (min r s + 1),
        if ht : t ≤ min r s ∧ s - t ≤ k ∧ l + (s - t) ≤ n then
          qBinom q ((l : ℤ) - k + s - r) t •
            (ladderE k l (s - t) ≫
              ladderF (k - (s - t)) (l + (s - t)) (r - t) ≫
              ((eqToIso (by congr 1; omega)).hom ⊗ₘ (eqToIso (by congr 1; omega)).hom))
        else 0

private def spiderUpwardSym (K : Type u) [Field K] (q : K) (n : ℕ) :
    UpwardLadderSym K q n (Spider K q n) where
  toUpwardLadderData := spiderUpwardData K q n
  assoc_merge := Spider.assoc_merge
  ladderF_eq_zero := Spider.ladderF_eq_zero
  ladderF_zero := Spider.ladderF_zero
  ladderE_full := Spider.ladderE_full
  ladderF_left_zero := Spider.ladderF_left_zero
  square_switch_EF := Spider.square_switch_EF

private def UpwardLadderSym.opLadderE {q : K} {n : ℕ} (D : UpwardLadderSym K q n C)
    (k l s : ℕ) : op (D.obj k) ⊗ op (D.obj l) ⟶ op (D.obj (k - s)) ⊗ op (D.obj (l + s)) :=
  if h : k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n then
    (D.ladderF (k - s) (l + s) s ≫
      ((eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom ⊗ₘ
        (eqToIso (by rw [Nat.add_sub_cancel])).hom)).op
  else 0

private def UpwardLadderSym.opLadderF {q : K} {n : ℕ} (D : UpwardLadderSym K q n C)
    (k l r : ℕ) : op (D.obj k) ⊗ op (D.obj l) ⟶ op (D.obj (k + r)) ⊗ op (D.obj (l - r)) :=
  if h : k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n then
    (D.ladderE (k + r) (l - r) r ≫
      ((eqToIso (by rw [Nat.add_sub_cancel])).hom ⊗ₘ
        (eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom)).op
  else 0

private theorem UpwardLadderSym.opLadderE_unop_valid {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k l s : ℕ}
    (h : k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n) :
    (D.opLadderE k l s).unop =
      D.ladderF (k - s) (l + s) s ≫
        ((eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom ⊗ₘ
          (eqToIso (by rw [Nat.add_sub_cancel])).hom) := by
  rw [opLadderE, dite_eq_left_of_eq_true (eq_true h), Quiver.Hom.unop_op]

private theorem UpwardLadderSym.opLadderF_unop_valid {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k l r : ℕ}
    (h : k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n) :
    (D.opLadderF k l r).unop =
      D.ladderE (k + r) (l - r) r ≫
        ((eqToIso (by rw [Nat.add_sub_cancel])).hom ⊗ₘ
          (eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom) := by
  rw [opLadderF, dite_eq_left_of_eq_true (eq_true h), Quiver.Hom.unop_op]

private theorem UpwardLadderSym.opData_coassoc_split {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) (k l m : ℕ) (hklm : k + l + m ≤ n) :
    (D.merge (k + l) m hklm).op ≫ ((D.merge k l (by omega)).op ▷ op (D.obj m)) =
      (eqToIso (by rw [Nat.add_assoc])).hom ≫
        (D.merge k (l + m) (by omega)).op ≫ (op (D.obj k) ◁ (D.merge l m (by omega)).op) ≫
        (α_ (op (D.obj k)) (op (D.obj l)) (op (D.obj m))).inv :=
  Quiver.Hom.unop_inj (by
    have h := D.assoc_merge k l m hklm
    simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_inv_associator,
      Quiver.Hom.unop_op]
    rw [eqToIso_op_hom (show D.obj (k + l + m) = D.obj (k + (l + m)) by rw [Nat.add_assoc])]
    simp only [Quiver.Hom.unop_op]
    have hinv : (eqToIso (show D.obj (k + l + m) = D.obj (k + (l + m)) by rw [Nat.add_assoc])).inv =
        (eqToIso (show D.obj (k + (l + m)) = D.obj (k + l + m) by rw [Nat.add_assoc])).hom := rfl
    rw [hinv]
    simpa only [Category.assoc] using h)

private theorem UpwardLadderSym.opData_assoc_merge {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) (k l m : ℕ) (hklm : k + l + m ≤ n) :
    ((D.split k l (by omega)).op ▷ op (D.obj m)) ≫ (D.split (k + l) m hklm).op =
      (α_ (op (D.obj k)) (op (D.obj l)) (op (D.obj m))).hom ≫
        (op (D.obj k) ◁ (D.split l m (by omega)).op) ≫ (D.split k (l + m) (by omega)).op ≫
        (eqToIso (by rw [Nat.add_assoc])).hom :=
  Quiver.Hom.unop_inj (by
    have h := D.coassoc_split k l m hklm
    simp only [unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
      Quiver.Hom.unop_op]
    rw [eqToIso_op_hom (show D.obj (k + (l + m)) = D.obj (k + l + m) by rw [Nat.add_assoc])]
    simp only [Quiver.Hom.unop_op]
    have hinv : (eqToIso (show D.obj (k + (l + m)) = D.obj (k + l + m) by rw [Nat.add_assoc])).inv =
        (eqToIso (show D.obj (k + l + m) = D.obj (k + (l + m)) by rw [Nat.add_assoc])).hom := rfl
    rw [hinv]
    simpa only [Category.assoc] using h)

private theorem UpwardLadderSym.opData_ladderE_def_valid {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k l s : ℕ} (h : k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n) :
    D.opLadderE k l s =
      (((eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom ≫
          (D.merge (k - s) s (by omega)).op) ▷ op (D.obj l)) ≫
      (α_ _ _ _).hom ≫
      (op (D.obj (k - s)) ◁
        ((D.split s l (by omega)).op ≫ (eqToIso (by rw [Nat.add_comm])).hom)) :=
  Quiver.Hom.unop_inj (by
    rw [D.opLadderE_unop_valid h]
    simp only [Quiver.Hom.unop_op, unop_comp, unop_whiskerRight, unop_whiskerLeft,
      unop_hom_associator]
    rw [D.ladderF_def_valid ⟨by omega, h.right.right.right, by omega, by omega⟩]
    rw [eqToIso_op_hom
        (show D.obj k = D.obj (k - s + s) by rw [Nat.sub_add_cancel h.right.right.left]),
      eqToIso_op_hom (show D.obj (s + l) = D.obj (l + s) by rw [Nat.add_comm])]
    simp only [Quiver.Hom.unop_op]
    have hgen : ∀ (x : ℕ) (hx : x = l) (hxle : s + x ≤ n),
        (D.obj (k - s) ◁ ((eqToIso (by congr 1; omega : D.obj (l + s) = D.obj (s + x))).hom ≫
            D.split s x hxle)) ≫
          (α_ _ _ _).inv ≫ (D.merge (k - s) s (by omega) ▷ D.obj x) ≫
          ((eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom ⊗ₘ
            (eqToIso (by rw [hx])).hom) =
          (D.obj (k - s) ◁ ((eqToIso (by rw [Nat.add_comm])).inv ≫ D.split s l (by omega))) ≫
          (α_ _ _ _).inv ≫
          ((D.merge (k - s) s (by omega) ≫
            (eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).inv) ▷ D.obj l) := by
      intro x hx hxle; subst hx
      simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, MonoidalCategory.comp_whiskerRight,
        eqToIso.hom, eqToIso.inv]
    simpa only [Category.assoc] using
      hgen (l + s - s) (Nat.add_sub_cancel l s) (by omega))

private theorem UpwardLadderSym.opData_ladderF_def_valid {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k l r : ℕ} (h : k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n) :
    D.opLadderF k l r =
      (op (D.obj k) ◁ ((eqToIso (by rw [Nat.add_sub_of_le h.right.right.left])).hom ≫
          (D.merge r (l - r) (by omega)).op)) ≫
      (α_ _ _ _).inv ≫
      ((D.split k r (by omega)).op ▷ op (D.obj (l - r))) :=
  Quiver.Hom.unop_inj (by
    rw [D.opLadderF_unop_valid h]
    simp only [Quiver.Hom.unop_op, unop_comp, unop_whiskerRight, unop_whiskerLeft,
      unop_inv_associator]
    rw [D.ladderE_def_valid ⟨h.right.right.right, by omega, by omega, by omega⟩]
    rw [eqToIso_op_hom
      (show D.obj l = D.obj (r + (l - r)) by rw [Nat.add_sub_of_le h.right.right.left])]
    simp only [Quiver.Hom.unop_op]
    have hgen : ∀ (x : ℕ) (hx : x = k) (hxle : x + r ≤ n),
        (((eqToIso (by congr 1; omega : D.obj (k + r) = D.obj (x + r))).hom ≫
            D.split x r hxle) ▷ D.obj (l - r)) ≫
          (α_ _ _ _).hom ≫
          (D.obj x ◁ (D.merge r (l - r) (by omega) ≫
            (eqToIso (by congr 1; omega : D.obj (r + (l - r)) = D.obj (l - r + r))).hom)) ≫
          ((eqToIso (by rw [hx])).hom ⊗ₘ
            (eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom) =
          (D.split k r (by omega) ▷ D.obj (l - r)) ≫
          (α_ _ _ _).hom ≫
          (D.obj k ◁ (D.merge r (l - r) (by omega) ≫
            (eqToIso (by rw [Nat.add_sub_of_le h.right.right.left])).inv)) := by
      intro x hx hxle; subst hx
      simp only [eqToIso_refl, Iso.refl_hom, id_tensorHom, Category.id_comp,
        ← MonoidalCategory.whiskerLeft_comp, Category.assoc, eqToIso.hom, eqToIso.inv,
        eqToHom_trans]
    simpa only [Category.assoc] using
      hgen (k + r - r) (Nat.add_sub_cancel k r) (by omega))

private theorem UpwardLadderSym.opData_ladderE_zero {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    D.opLadderE k l 0 = ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom) :=
  Quiver.Hom.unop_inj (by
    rw [D.opLadderE_unop_valid ⟨hk, hl, Nat.zero_le k, by omega⟩]
    simp only [unop_tensorHom, eqToIso.hom, eqToHom_unop, Nat.sub_zero, Nat.add_zero]
    rw [D.ladderF_zero hk hl]
    simp only [tensorHom_comp_tensorHom, eqToIso.hom, eqToHom_trans])

private theorem UpwardLadderSym.opData_ladderF_zero {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    D.opLadderF k l 0 = ((eqToIso (by simp)).hom ⊗ₘ (eqToIso (by simp)).hom) :=
  Quiver.Hom.unop_inj (by
    rw [D.opLadderF_unop_valid ⟨hk, hl, Nat.zero_le l, by omega⟩]
    simp only [unop_tensorHom, eqToIso.hom, eqToHom_unop, Nat.sub_zero, Nat.add_zero]
    rw [D.ladderE_zero hk hl]
    simp only [tensorHom_comp_tensorHom, eqToIso.hom, eqToHom_trans])

private theorem UpwardLadderSym.opData_ladderF_full {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k + l ≤ n) :
    D.opLadderF k l l =
      (D.split k l hkl).op ≫ (ρ_ (op (D.obj (k + l)))).inv ≫
        (op (D.obj (k + l)) ◁
          (eqToIso (by rw [Nat.sub_self]; exact congrArg op D.obj_zero.symm)).hom) :=
  Quiver.Hom.unop_inj (by
    rw [D.opLadderF_unop_valid ⟨hk, hl, le_rfl, hkl⟩]
    simp only [Quiver.Hom.unop_op, unop_comp, unop_inv_rightUnitor, unop_whiskerLeft]
    rw [eqToIso_op_hom (by rw [Nat.sub_self]; exact D.obj_zero.symm)]
    simp only [Quiver.Hom.unop_op]
    have hgen : ∀ (z : ℕ) (hz : z = 0),
        D.ladderE (k + l) z l ≫
          ((eqToIso (by rw [Nat.add_sub_cancel])).hom ⊗ₘ
            (eqToIso (by congr 1; omega : D.obj (z + l) = D.obj l)).hom) =
          (D.obj (k + l) ◁ (eqToIso (by subst hz; exact D.obj_zero.symm)).inv) ≫
            (ρ_ (D.obj (k + l))).hom ≫ D.split k l hkl := by
      intro z hz; subst hz
      rw [D.ladderE_right_zero hkl (by omega)]
      simp only [Category.assoc]
      congr 1; congr 1
      have hgen2 : ∀ (x : ℕ) (hx : x = k) (hle : x + l ≤ n),
          (eqToIso (by congr 1; omega : D.obj (k + l) = D.obj (x + l))).hom ≫
            D.split x l hle ≫
            (D.obj x ◁ (eqToIso (by congr 1; omega : D.obj l = D.obj (0 + l))).hom) ≫
            ((eqToIso (by rw [hx])).hom ⊗ₘ
              (eqToIso (by congr 1; omega : D.obj (0 + l) = D.obj l)).hom) =
            D.split k l hkl := by
        intro x hx hle; subst hx
        simp only [eqToIso_refl, Iso.refl_hom, id_tensorHom, Category.id_comp,
          ← MonoidalCategory.whiskerLeft_comp, eqToIso.hom, eqToHom_trans, eqToHom_refl,
          MonoidalCategory.whiskerLeft_id, Category.comp_id]
      exact hgen2 (k + l - l) (Nat.add_sub_cancel k l) (by omega)
    simpa only [Category.assoc] using hgen (l - l) (Nat.sub_self l))

private theorem UpwardLadderSym.opData_ladderE_right_zero {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k s : ℕ} (hk : k ≤ n) (hs : s ≤ k) :
    D.opLadderE k 0 s =
      (op (D.obj k) ◁ (eqToIso (congrArg op D.obj_zero)).hom) ≫ (ρ_ (op (D.obj k))).hom ≫
        (eqToIso (by rw [Nat.sub_add_cancel hs])).hom ≫
        (D.merge (k - s) s (by omega)).op ≫
        (op (D.obj (k - s)) ◁ (eqToIso (by rw [Nat.zero_add])).hom) :=
  Quiver.Hom.unop_inj (by
    rw [D.opLadderE_unop_valid ⟨hk, Nat.zero_le n, hs, by omega⟩]
    simp only [Quiver.Hom.unop_op, unop_comp, unop_hom_rightUnitor, unop_whiskerLeft]
    rw [eqToIso_op_hom D.obj_zero,
      eqToIso_op_hom (show D.obj k = D.obj (k - s + s) by rw [Nat.sub_add_cancel hs]),
      eqToIso_op_hom (show D.obj s = D.obj (0 + s) by rw [Nat.zero_add])]
    simp only [Quiver.Hom.unop_op]
    have hgen : ∀ (z : ℕ) (hz : z = s),
        D.ladderF (k - s) z s ≫
          ((eqToIso (by rw [Nat.sub_add_cancel hs])).hom ⊗ₘ
            (eqToIso (by subst hz; rw [Nat.sub_self] : D.obj (z - s) = D.obj 0)).hom) =
          (D.obj (k - s) ◁ (eqToIso (by subst hz; rfl : D.obj s = D.obj z)).inv) ≫
            D.merge (k - s) s (by omega) ≫
            (eqToIso (by rw [Nat.sub_add_cancel hs])).inv ≫
            (ρ_ (D.obj k)).inv ≫ (D.obj k ◁ (eqToIso D.obj_zero).inv) := by
      intro z hz; rcases hz.symm with rfl
      rw [D.ladderF_full (by omega) (by omega) (by omega)]
      simp only [Category.assoc, eqToIso_refl, Iso.refl_inv, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]
      have h2 : ∀ (x y : ℕ) (hxy : x = y),
          (ρ_ (D.obj x)).inv ≫
            (D.obj x ◁ (eqToIso (by rw [Nat.sub_self]; exact D.obj_zero.symm :
              𝟙_ C = D.obj (s - s))).hom) ≫
            ((eqToIso (by rw [hxy])).hom ⊗ₘ
              (eqToIso (by rw [Nat.sub_self] : D.obj (s - s) = D.obj 0)).hom) =
          (eqToIso (by rw [hxy])).inv ≫ (ρ_ (D.obj y)).inv ≫
            (D.obj y ◁ (eqToIso D.obj_zero).inv) := by
        intro x y hxy; subst hxy
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, id_tensorHom, Category.id_comp,
          ← MonoidalCategory.whiskerLeft_comp, eqToIso.hom, eqToIso.inv, eqToHom_trans]
      rw [h2 (k - s + s) k (Nat.sub_add_cancel hs)]
    simpa only [Category.assoc] using hgen (0 + s) (Nat.zero_add s))

private theorem UpwardLadderSym.opData_ladderE_full {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) (hkl : k + l ≤ n) :
    D.opLadderE k l k =
      (D.split k l hkl).op ≫ (eqToIso (by rw [Nat.add_comm])).hom ≫
        (λ_ (op (D.obj (l + k)))).inv ≫
        ((eqToIso (by rw [Nat.sub_self]; exact congrArg op D.obj_zero.symm)).hom ▷
          op (D.obj (l + k))) :=
  Quiver.Hom.unop_inj (by
    rw [D.opLadderE_unop_valid ⟨hk, hl, le_rfl, by omega⟩]
    simp only [Quiver.Hom.unop_op, unop_comp, unop_inv_leftUnitor, unop_whiskerRight]
    rw [eqToIso_op_hom (show D.obj (k + l) = D.obj (l + k) by rw [Nat.add_comm]),
      eqToIso_op_hom (by rw [Nat.sub_self]; exact D.obj_zero.symm)]
    simp only [Quiver.Hom.unop_op]
    have hgen : ∀ (z : ℕ) (hz : z = 0),
        D.ladderF z (l + k) k ≫
          ((eqToIso (by congr 1; omega : D.obj (z + k) = D.obj k)).hom ⊗ₘ
            (eqToIso (by rw [Nat.add_sub_cancel])).hom) =
          ((eqToIso (by subst hz; exact D.obj_zero.symm)).inv ▷ D.obj (l + k)) ≫
            (λ_ (D.obj (l + k))).hom ≫
            (eqToIso (by rw [Nat.add_comm])).inv ≫ D.split k l hkl := by
      intro z hz; subst hz
      rw [D.ladderF_left_zero (by omega) (by omega)]
      simp only [Category.assoc]
      congr 1; congr 1
      have hgen2 : ∀ (x : ℕ) (hx : x = l) (hle : k + x ≤ n),
          (eqToIso (by congr 1; omega : D.obj (l + k) = D.obj (k + x))).hom ≫
            D.split k x hle ≫
            ((eqToIso (by congr 1; omega : D.obj k = D.obj (0 + k))).hom ▷ D.obj x) ≫
            ((eqToIso (by congr 1; omega : D.obj (0 + k) = D.obj k)).hom ⊗ₘ
              (eqToIso (by rw [hx])).hom) =
            (eqToIso (by rw [Nat.add_comm])).inv ≫ D.split k l hkl := by
        intro x hx hle; subst hx
        simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id,
          ← MonoidalCategory.comp_whiskerRight, eqToIso.hom, eqToIso.inv, eqToHom_trans,
          eqToHom_refl, MonoidalCategory.id_whiskerRight, Category.comp_id]
      exact hgen2 (l + k - k) (Nat.add_sub_cancel l k) (by omega)
    simpa only [Category.assoc] using hgen (k - k) (Nat.sub_self k))

private theorem UpwardLadderSym.opData_ladderF_left_zero {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) {l r : ℕ} (hl : l ≤ n) (hr : r ≤ l) :
    D.opLadderF 0 l r =
      ((eqToIso (congrArg op D.obj_zero)).hom ▷ op (D.obj l)) ≫ (λ_ (op (D.obj l))).hom ≫
        (eqToIso (by rw [Nat.add_sub_of_le hr])).hom ≫
        (D.merge r (l - r) (by omega)).op ≫
        ((eqToIso (by rw [Nat.zero_add])).hom ▷ op (D.obj (l - r))) :=
  Quiver.Hom.unop_inj (by
    rw [D.opLadderF_unop_valid ⟨Nat.zero_le n, hl, hr, by omega⟩]
    simp only [Quiver.Hom.unop_op, unop_comp, unop_hom_leftUnitor, unop_whiskerRight]
    rw [eqToIso_op_hom D.obj_zero,
      eqToIso_op_hom (show D.obj l = D.obj (r + (l - r)) by rw [Nat.add_sub_of_le hr]),
      eqToIso_op_hom (show D.obj r = D.obj (0 + r) by rw [Nat.zero_add])]
    simp only [Quiver.Hom.unop_op]
    have hgen : ∀ (z : ℕ) (hz : z = r),
        D.ladderE z (l - r) r ≫
          ((eqToIso (by subst hz; rw [Nat.sub_self] : D.obj (z - r) = D.obj 0)).hom ⊗ₘ
            (eqToIso (by rw [Nat.sub_add_cancel hr])).hom) =
          ((eqToIso (by subst hz; rfl : D.obj r = D.obj z)).inv ▷ D.obj (l - r)) ≫
            D.merge r (l - r) (by omega) ≫
            (eqToIso (by rw [Nat.add_sub_of_le hr])).inv ≫
            (λ_ (D.obj l)).inv ≫ ((eqToIso D.obj_zero).inv ▷ D.obj l) := by
      intro z hz; rcases hz.symm with rfl
      rw [D.ladderE_full (by omega) (by omega) (by omega)]
      simp only [Category.assoc, eqToIso_refl, Iso.refl_inv, MonoidalCategory.id_whiskerRight,
        Category.id_comp]
      have h2 : ∀ (x y : ℕ) (hxy : x = y),
          (λ_ (D.obj x)).inv ≫
            ((eqToIso (by rw [Nat.sub_self]; exact D.obj_zero.symm :
              𝟙_ C = D.obj (r - r))).hom ▷ D.obj x) ≫
            ((eqToIso (by rw [Nat.sub_self] : D.obj (r - r) = D.obj 0)).hom ⊗ₘ
              (eqToIso (by rw [hxy])).hom) =
          (eqToIso (by rw [hxy])).inv ≫ (λ_ (D.obj y)).inv ≫
            ((eqToIso D.obj_zero).inv ▷ D.obj y) := by
        intro x y hxy; subst hxy
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, tensorHom_id, Category.id_comp,
          ← MonoidalCategory.comp_whiskerRight, eqToIso.hom, eqToIso.inv, eqToHom_trans]
      rw [h2 (l - r + r) l (Nat.sub_add_cancel hr)]
      simp only [← Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans]
    simpa only [Category.assoc] using hgen (0 + r) (Nat.zero_add r))

private theorem UpwardLadderSym.opData_square_switch_FE {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) (k l r s : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (hs : s ≤ k) (hls : l + s ≤ n) (hr : r ≤ l + s) (hkr : k - s + r ≤ n) :
    D.opLadderE k l s ≫ D.opLadderF (k - s) (l + s) r =
      ∑ t ∈ Finset.range (min r s + 1),
        if ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n then
          qBinom q ((k : ℤ) - l + r - s) t •
            (D.opLadderF k l (r - t) ≫
              D.opLadderE (k + (r - t)) (l - (r - t)) (s - t) ≫
              ((eqToIso (by congr 2; omega)).hom ⊗ₘ (eqToIso (by congr 2; omega)).hom))
        else 0 :=
  Quiver.Hom.unop_inj (by
    rw [unop_comp, D.opLadderE_unop_valid ⟨hk, hl, hs, hls⟩,
      D.opLadderF_unop_valid ⟨by omega, hls, hr, hkr⟩, unop_sum]
    have hsw := D.square_switch_FE (k - s + r) (l + s - r) s r hkr (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have hlhs := congrArg (D.ladderE (k - s + r) (l + s - r) r ≫ ·)
      (eqToIso_tensorHom_comp_family (fun a b ↦ D.ladderF a b s)
        (Nat.add_sub_cancel (k - s) r) (Nat.sub_add_cancel hr)
        (Nat.sub_add_cancel hs) (Nat.add_sub_cancel l s))
    rw [Category.assoc, hlhs, ← Category.assoc, hsw, Preadditive.sum_comp]
    rw [show Finset.range (min s r + 1) = Finset.range (min r s + 1) by rw [Nat.min_comm]]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hiff : (t ≤ min s r ∧ s - t ≤ l + s - r ∧ k - s + r + (s - t) ≤ n) ↔
        (t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n) := by omega
    by_cases ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n
    · have ht' : t ≤ min s r ∧ s - t ≤ l + s - r ∧ k - s + r + (s - t) ≤ n := hiff.mpr ht
      have h3 : k ≤ n ∧ l ≤ n ∧ r - t ≤ l ∧ k + (r - t) ≤ n :=
        ⟨hk, hl, ht.right.left, ht.right.right⟩
      have h4 : k + (r - t) ≤ n ∧ l - (r - t) ≤ n ∧ s - t ≤ k + (r - t) ∧
          l - (r - t) + (s - t) ≤ n := ⟨ht.right.right, by omega, by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true ht'), dite_eq_left_of_eq_true (eq_true ht)]
      have hcoeff : ((k - s + r : ℕ) : ℤ) - ((l + s - r : ℕ) : ℤ) + (s : ℤ) - (r : ℤ) =
          (k : ℤ) - (l : ℤ) + (r : ℤ) - (s : ℤ) := by omega
      rw [hcoeff, Linear.smul_comp, hom_unop_smul]
      congr 1
      rw [unop_comp, unop_comp, D.opLadderF_unop_valid h3, D.opLadderE_unop_valid h4]
      simp only [unop_tensorHom, eqToIso.hom, eqToHom_unop, Category.assoc,
        tensorHom_comp_tensorHom, eqToHom_trans]
      have htr : t ≤ r ∧ t ≤ s := ⟨le_trans ht.left (Nat.min_le_left r s),
        le_trans ht.left (Nat.min_le_right r s)⟩
      exact eqToHom_tensorHom_comp_two (fun a b ↦ D.ladderF a b (s - t))
        (fun a b ↦ D.ladderE a b (r - t))
        (a₂ := k + (r - t) - (s - t)) (b₂ := l - (r - t) + (s - t))
        (a₁ := k + (r - t)) (b₁ := l - (r - t))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have ht' : ¬ (t ≤ min s r ∧ s - t ≤ l + s - r ∧ k - s + r + (s - t) ≤ n) :=
        fun h ↦ ht (hiff.mp h)
      rw [dite_eq_right_of_eq_false (eq_false ht'), dite_eq_right_of_eq_false (eq_false ht),
        Limits.zero_comp]
      rfl)

private theorem UpwardLadderSym.opData_square_switch_EF {q : K} {n : ℕ}
    (D : UpwardLadderSym K q n C) (k l r s : ℕ) (hk : k ≤ n) (hl : l ≤ n)
    (hr : r ≤ l) (hkr : k + r ≤ n) (hs : s ≤ k + r) (hls : l - r + s ≤ n) :
    D.opLadderF k l r ≫ D.opLadderE (k + r) (l - r) s =
      ∑ t ∈ Finset.range (min r s + 1),
        if ht : t ≤ min r s ∧ s - t ≤ k ∧ l + (s - t) ≤ n then
          qBinom q ((l : ℤ) - k + s - r) t •
            (D.opLadderE k l (s - t) ≫
              D.opLadderF (k - (s - t)) (l + (s - t)) (r - t) ≫
              ((eqToIso (by congr 2; omega)).hom ⊗ₘ (eqToIso (by congr 2; omega)).hom))
        else 0 :=
  Quiver.Hom.unop_inj (by
    rw [unop_comp, D.opLadderF_unop_valid ⟨hk, hl, hr, hkr⟩,
      D.opLadderE_unop_valid ⟨hkr, by omega, hs, hls⟩, unop_sum]
    have hsw := D.square_switch_EF (k + r - s) (l - r + s) s r (by omega) hls
      (by omega) (by omega) (by omega) (by omega)
    have hlhs := congrArg (D.ladderF (k + r - s) (l - r + s) s ≫ ·)
      (eqToIso_tensorHom_comp_family (fun a b ↦ D.ladderE a b r)
        (Nat.sub_add_cancel hs) (Nat.add_sub_cancel (l - r) s)
        (Nat.add_sub_cancel k r) (Nat.sub_add_cancel hr))
    rw [Category.assoc, hlhs, ← Category.assoc, hsw, Preadditive.sum_comp]
    rw [show Finset.range (min s r + 1) = Finset.range (min r s + 1) by rw [Nat.min_comm]]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hiff : (t ≤ min s r ∧ r - t ≤ k + r - s ∧ l - r + s + (r - t) ≤ n) ↔
        (t ≤ min r s ∧ s - t ≤ k ∧ l + (s - t) ≤ n) := by omega
    by_cases ht : t ≤ min r s ∧ s - t ≤ k ∧ l + (s - t) ≤ n
    · have ht' : t ≤ min s r ∧ r - t ≤ k + r - s ∧ l - r + s + (r - t) ≤ n := hiff.mpr ht
      have h3 : k ≤ n ∧ l ≤ n ∧ s - t ≤ k ∧ l + (s - t) ≤ n :=
        ⟨hk, hl, ht.right.left, ht.right.right⟩
      have h4 : k - (s - t) ≤ n ∧ l + (s - t) ≤ n ∧ r - t ≤ l + (s - t) ∧
          k - (s - t) + (r - t) ≤ n := ⟨by omega, ht.right.right, by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true ht'), dite_eq_left_of_eq_true (eq_true ht)]
      have hcoeff : ((l - r + s : ℕ) : ℤ) - ((k + r - s : ℕ) : ℤ) + (r : ℤ) - (s : ℤ) =
          (l : ℤ) - (k : ℤ) + (s : ℤ) - (r : ℤ) := by omega
      rw [hcoeff, Linear.smul_comp, hom_unop_smul]
      congr 1
      rw [unop_comp, unop_comp, D.opLadderE_unop_valid h3, D.opLadderF_unop_valid h4]
      simp only [unop_tensorHom, eqToIso.hom, eqToHom_unop, Category.assoc,
        tensorHom_comp_tensorHom, eqToHom_trans]
      have htr : t ≤ r ∧ t ≤ s := ⟨le_trans ht.left (Nat.min_le_left r s),
        le_trans ht.left (Nat.min_le_right r s)⟩
      exact eqToHom_tensorHom_comp_two (fun a b ↦ D.ladderE a b (r - t))
        (fun a b ↦ D.ladderF a b (s - t))
        (a₂ := k - (s - t) + (r - t)) (b₂ := l + (s - t) - (r - t))
        (a₁ := k - (s - t)) (b₁ := l + (s - t))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have ht' : ¬ (t ≤ min s r ∧ r - t ≤ k + r - s ∧ l - r + s + (r - t) ≤ n) :=
        fun h ↦ ht (hiff.mp h)
      rw [dite_eq_right_of_eq_false (eq_false ht'), dite_eq_right_of_eq_false (eq_false ht),
        Limits.zero_comp]
      rfl)

/-- Opposite (`Cᵒᵖ`) duality on `UpwardLadderSym`: swaps `merge`/`split` and reverses `E`/`F`. -/
private def UpwardLadderSym.opData {q : K} {n : ℕ} (D : UpwardLadderSym K q n C) :
    UpwardLadderSym K q n Cᵒᵖ where
  obj k := op (D.obj k)
  obj_zero := congrArg op D.obj_zero
  merge k l hkl := (D.split k l hkl).op
  split k l hkl := (D.merge k l hkl).op
  ladderE := D.opLadderE
  ladderF := D.opLadderF
  coassoc_split := D.opData_coassoc_split
  assoc_merge := D.opData_assoc_merge
  ladderE_def_valid := D.opData_ladderE_def_valid
  ladderF_def_valid := D.opData_ladderF_def_valid
  ladderE_eq_zero h := by simp only [opLadderE, h, ↓reduceDIte]
  ladderF_eq_zero h := by simp only [opLadderF, h, ↓reduceDIte]
  ladderE_zero := D.opData_ladderE_zero
  ladderF_zero := D.opData_ladderF_zero
  ladderF_full := D.opData_ladderF_full
  ladderE_right_zero := D.opData_ladderE_right_zero
  ladderE_full := D.opData_ladderE_full
  ladderF_left_zero := D.opData_ladderF_left_zero
  square_switch_FE := D.opData_square_switch_FE
  square_switch_EF := D.opData_square_switch_EF

/-- Monoidal-opposite (`Cᴹᵒᵖ`) duality on `UpwardLadderSym`: mirrors horizontally, swapping
`E` and `F` while preserving composition direction. -/
private def UpwardLadderSym.mopData {q : K} {n : ℕ} (D : UpwardLadderSym K q n C) :
    UpwardLadderData K q n Cᴹᵒᵖ where
  obj k := mop (D.obj k)
  obj_zero := congrArg mop D.obj_zero
  merge k l hkl := (D.merge l k (by omega) ≫ (eqToIso (by congr 1; omega)).hom).mop
  split k l hkl := ((eqToIso (by congr 1; omega)).hom ≫ D.split l k (by omega)).mop
  ladderE k l s := (D.ladderF l k s).mop
  ladderF k l r := (D.ladderE l k r).mop
  coassoc_split k l m hklm := Quiver.Hom.unmop_inj (by
    have h := D.coassoc_split m l k (by omega)
    simp only [unmop_comp, unmop_whiskerRight, unmop_whiskerLeft, unmop_inv_associator,
      Quiver.Hom.unmop_mop]
    have h' := congrArg (fun f ↦
      (eqToIso (by congr 1; omega : D.obj (k + l + m) = D.obj (m + l + k))).hom ≫ f ≫
      (α_ (D.obj m) (D.obj l) (D.obj k)).hom) h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
    have hsplit : ∀ (x y : ℕ) (hxy : x = y) (hx : m + x ≤ n) (hy : m + y ≤ n),
        (eqToIso (by rw [hxy])).hom ≫ D.split m y hy ≫
          (D.obj m ◁ (eqToIso (by rw [hxy])).inv) = D.split m x hx := by
      intro x y hxy hx hy; subst hxy; simp
    have h1 := hsplit (l + k) (k + l) (Nat.add_comm l k) (by omega) (by omega)
    have hsplit2 : ∀ (x y : ℕ) (hxy : x = y) (hx : x + k ≤ n) (hy : y + k ≤ n),
        (eqToIso (by rw [hxy])).hom ≫ D.split y k hy ≫
          ((eqToIso (by rw [hxy])).inv ▷ D.obj k) = D.split x k hx := by
      intro x y hxy hx hy; subst hxy; simp
    have h2 := hsplit2 (m + l) (l + m) (Nat.add_comm m l) (by omega) (by omega)
    rw [← h1] at h'
    rw [← h2] at h'
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.comp_whiskerRight, eqToIso.hom, eqToIso.inv, eqToHom_unmop,
      eqToHom_trans_assoc] at h' ⊢
    exact h'.symm)
  ladderE_def_valid {k l s} h := Quiver.Hom.unmop_inj (by
    simp only [Quiver.Hom.unmop_mop, unmop_comp, unmop_whiskerRight, unmop_whiskerLeft,
      unmop_hom_associator]
    rw [D.ladderF_def_valid ⟨h.right.left, h.left, h.right.right.left, h.right.right.right⟩]
    simp only [Category.assoc, eqToIso.hom, eqToHom_unmop, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id])
  ladderF_def_valid {k l r} h := Quiver.Hom.unmop_inj (by
    simp only [Quiver.Hom.unmop_mop, unmop_comp, unmop_whiskerRight, unmop_whiskerLeft,
      unmop_inv_associator]
    rw [D.ladderE_def_valid ⟨h.right.left, h.left, h.right.right.left, h.right.right.right⟩]
    simp only [eqToIso.hom, eqToHom_unmop, eqToHom_trans_assoc])
  ladderE_eq_zero {k l s} h := Quiver.Hom.unmop_inj (by
    exact D.ladderF_eq_zero
      (fun hv ↦ h ⟨hv.right.left, hv.left, hv.right.right.left, hv.right.right.right⟩))
  ladderE_zero {k l} hk hl := Quiver.Hom.unmop_inj (by
    simp only [Quiver.Hom.unmop_mop, unmop_tensorHom, eqToIso.hom, eqToHom_unmop]
    exact D.ladderF_zero hl hk)
  ladderF_full {k l} hk hl hkl := Quiver.Hom.unmop_inj (by
    simp only [Quiver.Hom.unmop_mop, unmop_comp, unmop_inv_rightUnitor, unmop_whiskerLeft]
    rw [D.ladderE_full hl hk (by omega)]
    simp only [Category.assoc, eqToIso.hom, eqToHom_unmop])
  ladderE_right_zero {k s} hk hs := Quiver.Hom.unmop_inj (by
    simp only [Quiver.Hom.unmop_mop, unmop_comp, unmop_hom_rightUnitor, unmop_whiskerLeft]
    rw [D.ladderF_left_zero hk hs]
    simp only [Category.assoc, eqToIso.hom, eqToHom_unmop, eqToHom_trans_assoc])
  square_switch_FE k l r s hk hl hs hls hr hkr := Quiver.Hom.unmop_inj (by
    simp only [unmop_comp, Quiver.Hom.unmop_mop, unmop_sum]
    rw [D.square_switch_EF l k s r hl hk hs hls hr hkr]
    rw [show Finset.range (min s r + 1) = Finset.range (min r s + 1) by rw [Nat.min_comm]]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hiff : (t ≤ min s r ∧ r - t ≤ l ∧ k + (r - t) ≤ n) ↔
        (t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n) := by omega
    by_cases ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n
    · have ht' : t ≤ min s r ∧ r - t ≤ l ∧ k + (r - t) ≤ n := hiff.mpr ht
      rw [dite_eq_left_of_eq_true (eq_true ht'), dite_eq_left_of_eq_true (eq_true ht)]
      -- Unfold `unmop` of scalar multiplication on `Cᴹᵒᵖ` morphisms.
      change _ = qBinom q ((k : ℤ) - (l : ℤ) + (r : ℤ) - (s : ℤ)) t • _
      congr 1
      simp only [unmop_comp, unmop_tensorHom, Quiver.Hom.unmop_mop, eqToIso.hom, eqToHom_unmop]
    · have ht' : ¬ (t ≤ min s r ∧ r - t ≤ l ∧ k + (r - t) ≤ n) := fun h ↦ ht (hiff.mp h)
      rw [dite_eq_right_of_eq_false (eq_false ht'), dite_eq_right_of_eq_false (eq_false ht)]
      rfl)

end OpMopDefs

section SymmetricSerre

variable {q : K} {n : ℕ}

attribute [local instance] opMonoidalPreadditive opMonoidalLinear
  mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

private def spiderOpLadderE (K : Type u) [Field K] (q : K) (n k l s : ℕ) :
    Spider.strandObj K q n (k - s) .up ⊗ Spider.strandObj K q n (l + s) .up ⟶
      Spider.strandObj K q n k .up ⊗ Spider.strandObj K q n l .up :=
  ((spiderUpwardSym K q n).opLadderE k l s).unop

private def spiderOpLadderF (K : Type u) [Field K] (q : K) (n k l r : ℕ) :
    Spider.strandObj K q n (k + r) .up ⊗ Spider.strandObj K q n (l - r) .up ⟶
      Spider.strandObj K q n k .up ⊗ Spider.strandObj K q n l .up :=
  ((spiderUpwardSym K q n).opLadderF k l r).unop

private theorem spiderOpLadderE_valid {k l s : ℕ} (h : k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n) :
    spiderOpLadderE K q n k l s =
      Spider.ladderF K q n (k - s) (l + s) s ≫
        ((eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom ⊗ₘ
          (eqToIso (by rw [Nat.add_sub_cancel])).hom) :=
  (spiderUpwardSym K q n).opLadderE_unop_valid h

private theorem spiderOpLadderE_invalid {k l s : ℕ}
    (h : ¬ (k ≤ n ∧ l ≤ n ∧ s ≤ k ∧ l + s ≤ n)) :
    spiderOpLadderE K q n k l s = 0 := by
  rw [spiderOpLadderE, UpwardLadderSym.opLadderE, dite_eq_right_of_eq_false (eq_false h)]
  rfl

private theorem spiderOpLadderF_valid {k l r : ℕ} (h : k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n) :
    spiderOpLadderF K q n k l r =
      Spider.ladderE K q n (k + r) (l - r) r ≫
        ((eqToIso (by rw [Nat.add_sub_cancel])).hom ⊗ₘ
          (eqToIso (by rw [Nat.sub_add_cancel h.right.right.left])).hom) :=
  (spiderUpwardSym K q n).opLadderF_unop_valid h

private theorem spiderOpLadderF_invalid {k l r : ℕ}
    (h : ¬ (k ≤ n ∧ l ≤ n ∧ r ≤ l ∧ k + r ≤ n)) :
    spiderOpLadderF K q n k l r = 0 := by
  rw [spiderOpLadderF, UpwardLadderSym.opLadderF, dite_eq_right_of_eq_false (eq_false h)]
  rfl

private theorem serre_web_divided_F010_unop (hq : IsGenericQuantumParameter q)
    (a b0 c0 : ℕ) (ha2 : a + 2 ≤ n) (hb : b0 + 1 ≤ n) (hc : c0 + 1 ≤ n) :
    (spiderOpLadderE K q n (a + 2 - 1) b0 1 ▷ Spider.strandObj K q n (c0 + 1) .up) ≫
      (α_ _ _ _).hom ≫
      (Spider.strandObj K q n (a + 2 - 1) .up ◁ spiderOpLadderE K q n (b0 + 1) c0 1) ≫
      (α_ _ _ _).inv ≫
      (spiderOpLadderE K q n (a + 2) b0 1 ▷ Spider.strandObj K q n c0 .up) =
    (((α_ _ _ _).hom ≫
        (Spider.strandObj K q n (a + 2 - 2) .up ◁ spiderOpLadderE K q n (b0 + 2) c0 1) ≫
        (α_ _ _ _).inv) ≫
      (spiderOpLadderE K q n (a + 2) b0 2 ▷ Spider.strandObj K q n c0 .up) :
      (Spider.strandObj K q n (a + 2 - 2) .up ⊗ Spider.strandObj K q n (b0 + 1) .up) ⊗
        Spider.strandObj K q n (c0 + 1) .up ⟶
      (Spider.strandObj K q n (a + 2) .up ⊗ Spider.strandObj K q n b0 .up) ⊗
        Spider.strandObj K q n c0 .up) +
    (if hb0 : 1 ≤ b0 then
      ((Spider.strandObj K q n (a + 2 - 2) .up ◁
          (eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b0 + 1) .up =
              Spider.strandObj K q n (b0 - 1 + 2) .up)).hom) ▷
          Spider.strandObj K q n (c0 + 1) .up) ≫
        (spiderOpLadderE K q n (a + 2) (b0 - 1) 2 ▷ Spider.strandObj K q n (c0 + 1) .up) ≫
        (α_ _ _ _).hom ≫
        (Spider.strandObj K q n (a + 2) .up ◁ spiderOpLadderE K q n b0 c0 1) ≫
        (α_ _ _ _).inv
    else 0) := by
  have hser := ((spiderUpwardSym K q n).opData.toUpwardLadderData).serre_divided hq
    (a + 2) b0 c0 ha2 (by omega) (by omega)
  by_cases hb0 : 1 ≤ b0
  · obtain ⟨b1, rfl⟩ : ∃ b1, b0 = b1 + 1 := ⟨b0 - 1, by omega⟩
    have hunop' := congrArg Quiver.Hom.unop hser
    rw [hom_unop_add] at hunop'
    simp only [hb0, ↓reduceDIte] at hunop' ⊢
    simp only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1,
      UpwardLadderSym.opData, spiderUpwardSym, spiderUpwardData,
      unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
      unop_inv_associator, Category.assoc] at hunop' ⊢
    refine hunop'.trans ?_
    congr 1
  · simp only [hb0, ↓reduceDIte, add_zero] at hser ⊢
    have hunop0 := congrArg Quiver.Hom.unop hser
    simp only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1,
      UpwardLadderSym.opData, spiderUpwardSym, spiderUpwardData,
      unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
      unop_inv_associator, spiderOpLadderE, Category.assoc] at hunop0 ⊢
    exact hunop0

private theorem serre_web_divided_F010_lhs (a b0 c0 : ℕ)
    (ha2 : a + 2 ≤ n) (hb : b0 + 1 ≤ n) (hc : c0 + 1 ≤ n) :
    (spiderOpLadderE K q n (a + 2 - 1) b0 1 ▷ Spider.strandObj K q n (c0 + 1) .up) ≫
      (α_ _ _ _).hom ≫
      (Spider.strandObj K q n (a + 2 - 1) .up ◁ spiderOpLadderE K q n (b0 + 1) c0 1) ≫
      (α_ _ _ _).inv ≫
      (spiderOpLadderE K q n (a + 2) b0 1 ▷ Spider.strandObj K q n c0 .up) =
    Spider.ladderF0 K q n a (b0 + 1) (c0 + 1) 1 ≫
      Spider.ladderF1 K q n (a + 1) (b0 + 1 - 1) (c0 + 1) 1 ≫
      Spider.ladderF0 K q n (a + 1) (b0 + 1 - 1 + 1) (c0 + 1 - 1) 1 ≫
      (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
        (eqToIso rfl).hom) := by
  rw [spiderOpLadderE_valid ⟨by omega, by omega, by omega, hb⟩,
    spiderOpLadderE_valid ⟨hb, by omega, by omega, hc⟩,
    spiderOpLadderE_valid ⟨ha2, by omega, by omega, hb⟩]
  simp only [Spider.ladderF0, Spider.ladderF1, eqToIso_refl, Iso.refl_hom, tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.comp_id, Category.assoc]
  rfl

private theorem serre_web_divided_F010_termA (a b0 c0 : ℕ)
    (ha2 : a + 2 ≤ n) (hb : b0 + 1 ≤ n) (hc : c0 + 1 ≤ n) :
    ((α_ _ _ _).hom ≫
        (Spider.strandObj K q n (a + 2 - 2) .up ◁ spiderOpLadderE K q n (b0 + 2) c0 1) ≫
        (α_ _ _ _).inv) ≫
      (spiderOpLadderE K q n (a + 2) b0 2 ▷ Spider.strandObj K q n c0 .up) =
    Spider.ladderF1 K q n a (b0 + 1) (c0 + 1) 1 ≫
      Spider.ladderF0 K q n a (b0 + 1 + 1) (c0 + 1 - 1) 2 ≫
      (((eqToIso rfl).hom ⊗ₘ
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
        (eqToIso rfl).hom) := by
  by_cases hb2n : b0 + 2 ≤ n
  · rw [spiderOpLadderE_valid ⟨hb2n, by omega, by omega, hc⟩,
      spiderOpLadderE_valid ⟨ha2, by omega, by omega, hb2n⟩]
    simp only [Spider.ladderF0, Spider.ladderF1, eqToIso_refl, Iso.refl_hom, tensorHom_id,
      MonoidalCategory.id_whiskerRight, Category.comp_id, Category.assoc]
    rfl
  · rw [spiderOpLadderE_invalid (fun h ↦ hb2n h.left),
      spiderOpLadderE_invalid (fun h ↦ hb2n h.right.right.right)]
    have hz : Spider.ladderF K q n a (b0 + 1 + 1) 2 = 0 :=
      Spider.ladderF_eq_zero (fun hv ↦ hb2n (by omega))
    simp only [MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero, Limits.zero_comp, Spider.ladderF0, hz]

private theorem serre_web_divided_F010_termB (a b0 c0 : ℕ)
    (ha2 : a + 2 ≤ n) (hb : b0 + 1 ≤ n) (hc : c0 + 1 ≤ n) :
    (if hb0 : 1 ≤ b0 then
      ((Spider.strandObj K q n (a + 2 - 2) .up ◁
          (eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b0 + 1) .up =
              Spider.strandObj K q n (b0 - 1 + 2) .up)).hom) ▷
          Spider.strandObj K q n (c0 + 1) .up) ≫
        (spiderOpLadderE K q n (a + 2) (b0 - 1) 2 ▷ Spider.strandObj K q n (c0 + 1) .up) ≫
        (α_ _ _ _).hom ≫
        (Spider.strandObj K q n (a + 2) .up ◁ spiderOpLadderE K q n b0 c0 1) ≫
        (α_ _ _ _).inv
    else 0) =
    (if hb2 : 2 ≤ b0 + 1 then
      Spider.ladderF0 K q n a (b0 + 1) (c0 + 1) 2 ≫
        Spider.ladderF1 K q n (a + 2) (b0 + 1 - 2) (c0 + 1) 1 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom)
    else 0) := by
  by_cases hb0 : 1 ≤ b0
  · have hb2 : 2 ≤ b0 + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hb0), dite_eq_left_of_eq_true (eq_true hb2),
      spiderOpLadderE_valid ⟨ha2, by omega, by omega, by omega⟩,
      spiderOpLadderE_valid ⟨by omega, by omega, hb0, hc⟩]
    simp only [Spider.ladderF0, Spider.ladderF1]
    obtain ⟨b1, rfl⟩ : ∃ b1, b0 = b1 + 1 := ⟨b0 - 1, by omega⟩
    simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    rfl
  · have hb2 : ¬ 2 ≤ b0 + 1 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hb0), dite_eq_right_of_eq_false (eq_false hb2)]

private theorem serre_web_divided_F010_invalid (a b c : ℕ)
    (hvalid : ¬ (a + 2 ≤ n ∧ 1 ≤ b ∧ 1 ≤ c)) :
    (Spider.ladderF0 K q n a b c 1 ≫
        Spider.ladderF1 K q n (a + 1) (b - 1) c 1 ≫
        Spider.ladderF0 K q n (a + 1) (b - 1 + 1) (c - 1) 1 ≫
        (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom) :
        (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
          Spider.strandObj K q n c .up ⟶
        (Spider.strandObj K q n (a + 2) .up ⊗ Spider.strandObj K q n (b - 1) .up) ⊗
          Spider.strandObj K q n (c - 1) .up) =
      (Spider.ladderF1 K q n a b c 1 ≫
        Spider.ladderF0 K q n a (b + 1) (c - 1) 2 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom) :
        _ ⟶ (Spider.strandObj K q n (a + 2) .up ⊗ Spider.strandObj K q n (b - 1) .up) ⊗
          Spider.strandObj K q n (c - 1) .up) +
      (if hb2 : 2 ≤ b then
        Spider.ladderF0 K q n a b c 2 ≫
          Spider.ladderF1 K q n (a + 2) (b - 2) c 1 ≫
          (((eqToIso rfl).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
            (eqToIso rfl).hom)
      else 0) := by
  have hcases : ¬ (a + 2 ≤ n) ∨ ¬ (1 ≤ b) ∨ ¬ (1 ≤ c) := by omega
  rcases hcases with h | h | h
  · have hz1 : Spider.ladderF K q n (a + 1) (b - 1 + 1) 1 = 0 :=
      Spider.ladderF_eq_zero (fun hv ↦ h (by omega))
    have hz2 : Spider.ladderF K q n a (b + 1) 2 = 0 :=
      Spider.ladderF_eq_zero (fun hv ↦ h hv.right.right.right)
    have hz3 : Spider.ladderF K q n a b 2 = 0 :=
      Spider.ladderF_eq_zero (fun hv ↦ h hv.right.right.right)
    simp only [Spider.ladderF0, hz1, hz2, hz3, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero, Limits.zero_comp, dite_eq_ite, ite_self, add_zero]
  · have hb0 : b = 0 := by omega
    subst hb0
    have hz1 : Spider.ladderF K q n a 0 1 = 0 := Spider.ladderF_eq_zero (fun hv ↦ by omega)
    have hz2 : Spider.ladderF K q n a 1 2 = 0 := Spider.ladderF_eq_zero (fun hv ↦ by omega)
    have h2 : ¬ 2 ≤ 0 := by omega
    simp only [Spider.ladderF0, hz1, hz2, h2, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero, Limits.zero_comp, ↓reduceDIte, add_zero]
  · have hc0 : c = 0 := by omega
    subst hc0
    have hz1 : Spider.ladderF K q n (b - 1) 0 1 = 0 := Spider.ladderF_eq_zero (fun hv ↦ by omega)
    have hz2 : Spider.ladderF K q n b 0 1 = 0 := Spider.ladderF_eq_zero (fun hv ↦ by omega)
    have hz3 : Spider.ladderF K q n (b - 2) 0 1 = 0 := Spider.ladderF_eq_zero (fun hv ↦ by omega)
    simp only [Spider.ladderF1, hz1, hz2, hz3, MonoidalPreadditive.whiskerLeft_zero,
      Limits.comp_zero, Limits.zero_comp, dite_eq_ite, ite_self, add_zero]

/-- Divided-power Serre relation $F_0 F_1 F_0 = F_1 F_0^{(2)} + F_0^{(2)} F_1$ on three upward
strands in `Spider K q n`. -/
theorem Spider.serre_web_divided_F010 (hq : IsGenericQuantumParameter q)
    (a b c : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    (Spider.ladderF0 K q n a b c 1 ≫
        Spider.ladderF1 K q n (a + 1) (b - 1) c 1 ≫
        Spider.ladderF0 K q n (a + 1) (b - 1 + 1) (c - 1) 1 ≫
        (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom) :
        (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
          Spider.strandObj K q n c .up ⟶
        (Spider.strandObj K q n (a + 2) .up ⊗ Spider.strandObj K q n (b - 1) .up) ⊗
          Spider.strandObj K q n (c - 1) .up) =
      (Spider.ladderF1 K q n a b c 1 ≫
        Spider.ladderF0 K q n a (b + 1) (c - 1) 2 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom) :
        _ ⟶ (Spider.strandObj K q n (a + 2) .up ⊗ Spider.strandObj K q n (b - 1) .up) ⊗
          Spider.strandObj K q n (c - 1) .up) +
      (if hb2 : 2 ≤ b then
        Spider.ladderF0 K q n a b c 2 ≫
          Spider.ladderF1 K q n (a + 2) (b - 2) c 1 ≫
          (((eqToIso rfl).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
            (eqToIso rfl).hom)
      else 0) := by
  have _ := ha
  by_cases hvalid : a + 2 ≤ n ∧ 1 ≤ b ∧ 1 ≤ c
  · rcases hvalid with ⟨ha2, hb1, hc1⟩
    obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + 1 := ⟨b - 1, by omega⟩
    obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
    rw [← serre_web_divided_F010_lhs a b0 c0 ha2 hb hc,
      ← serre_web_divided_F010_termA a b0 c0 ha2 hb hc,
      ← serre_web_divided_F010_termB a b0 c0 ha2 hb hc]
    exact serre_web_divided_F010_unop hq a b0 c0 ha2 hb hc
  · exact serre_web_divided_F010_invalid a b c hvalid

/-- Divided-power Serre relation $F_1 F_0 F_1 = F_1^{(2)} F_0 + F_0 F_1^{(2)}$ on three upward
strands in `Spider K q n`. -/
theorem Spider.serre_web_divided_F101 (hq : IsGenericQuantumParameter q)
    (a b c : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    (Spider.ladderF1 K q n a b c 1 ≫
        Spider.ladderF0 K q n a (b + 1) (c - 1) 1 ≫
        Spider.ladderF1 K q n (a + 1) b (c - 1) 1 :
        (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
          Spider.strandObj K q n c .up ⟶
        (Spider.strandObj K q n (a + 1) .up ⊗ Spider.strandObj K q n (b + 1) .up) ⊗
          Spider.strandObj K q n (c - 2) .up) =
      (Spider.ladderF1 K q n a b c 2 ≫
        Spider.ladderF0 K q n a (b + 2) (c - 2) 1 :
        _ ⟶ (Spider.strandObj K q n (a + 1) .up ⊗ Spider.strandObj K q n (b + 1) .up) ⊗
          Spider.strandObj K q n (c - 2) .up) +
      (if hb0 : 1 ≤ b then
        Spider.ladderF0 K q n a b c 1 ≫
          Spider.ladderF1 K q n (a + 1) (b - 1) c 2 ≫
          ((Spider.strandObj K q n (a + 1) .up ◁
            (eqToIso (by congr 1; omega :
              Spider.strandObj K q n (b - 1 + 2) .up = Spider.strandObj K q n (b + 1) .up)).hom) ▷
            Spider.strandObj K q n (c - 2) .up)
      else 0) := by
  have hser := ((spiderUpwardSym K q n).mopData).serre_divided hq c b a hc hb ha
  have hunmop' :
      ((Spider.strandObj K q n a .up ◁ Spider.ladderF K q n b c 1) ≫
        (α_ _ _ _).inv ≫ (Spider.ladderF K q n a (b + 1) 1 ▷ Spider.strandObj K q n (c - 1) .up) ≫
        (α_ _ _ _).hom ≫ (Spider.strandObj K q n (a + 1) .up ◁ Spider.ladderF K q n b (c - 1) 1) :
        Spider.strandObj K q n a .up ⊗
          (Spider.strandObj K q n b .up ⊗ Spider.strandObj K q n c .up) ⟶
        Spider.strandObj K q n (a + 1) .up ⊗
          (Spider.strandObj K q n (b + 1) .up ⊗ Spider.strandObj K q n (c - 2) .up)) =
      (((Spider.strandObj K q n a .up ◁ Spider.ladderF K q n b c 2) ≫
        (α_ _ _ _).inv ≫ (Spider.ladderF K q n a (b + 2) 1 ▷ Spider.strandObj K q n (c - 2) .up) ≫
        (α_ _ _ _).hom) :
        Spider.strandObj K q n a .up ⊗
          (Spider.strandObj K q n b .up ⊗ Spider.strandObj K q n c .up) ⟶
        Spider.strandObj K q n (a + 1) .up ⊗
          (Spider.strandObj K q n (b + 1) .up ⊗ Spider.strandObj K q n (c - 2) .up)) +
      (if hb0 : 1 ≤ b then
        (α_ _ _ _).inv ≫ (Spider.ladderF K q n a b 1 ▷ Spider.strandObj K q n c .up) ≫
        (α_ _ _ _).hom ≫ (Spider.strandObj K q n (a + 1) .up ◁ Spider.ladderF K q n (b - 1) c 2) ≫
        (Spider.strandObj K q n (a + 1) .up ◁
          ((eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b - 1 + 2) .up = Spider.strandObj K q n (b + 1) .up)).hom ▷
            Spider.strandObj K q n (c - 2) .up))
      else 0) := by
    by_cases hb0 : 1 ≤ b
    · obtain ⟨b1, rfl⟩ : ∃ b1, b = b1 + 1 := ⟨b - 1, by omega⟩
      have hunmop := congrArg Quiver.Hom.unmop hser
      have hadd : ∀ {X Y : (Spider K q n)ᴹᵒᵖ} (f g : X ⟶ Y),
          (f + g).unmop = f.unmop + g.unmop := fun _ _ ↦ rfl
      rw [hadd] at hunmop
      simp only [hb0, ↓reduceDIte] at hunmop ⊢
      simp only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, UpwardLadderSym.mopData,
        spiderUpwardSym, spiderUpwardData, unmop_comp, unmop_whiskerRight, unmop_whiskerLeft,
        unmop_hom_associator, unmop_inv_associator, Quiver.Hom.unmop_mop, eqToIso.hom,
        eqToHom_refl, Category.assoc] at hunmop ⊢
      exact hunmop
    · have hser0 := hser
      simp only [hb0, ↓reduceDIte, add_zero] at hser0 ⊢
      have hunmop0 := congrArg Quiver.Hom.unmop hser0
      simpa only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, UpwardLadderSym.mopData,
        spiderUpwardSym, spiderUpwardData, unmop_comp, unmop_whiskerRight, unmop_whiskerLeft,
        unmop_hom_associator, unmop_inv_associator, Quiver.Hom.unmop_mop, Category.assoc]
        using hunmop0
  have hconj := congrArg (fun f ↦
    (α_ (Spider.strandObj K q n a .up) (Spider.strandObj K q n b .up)
        (Spider.strandObj K q n c .up)).hom ≫
      f ≫
      (α_ (Spider.strandObj K q n (a + 1) .up) (Spider.strandObj K q n (b + 1) .up)
        (Spider.strandObj K q n (c - 2) .up)).inv) hunmop'
  rw [Preadditive.add_comp, Preadditive.comp_add] at hconj
  simp only [Spider.ladderF0, Spider.ladderF1, Category.assoc] at hconj ⊢
  refine hconj.trans ?_
  congr 1
  · have hα :
        (α_ (Spider.strandObj K q n (a + 1) .up) (Spider.strandObj K q n (b + 2 - 1) .up)
            (Spider.strandObj K q n (c - 2) .up)).hom ≫
          (α_ (Spider.strandObj K q n (a + 1) .up) (Spider.strandObj K q n (b + 1) .up)
            (Spider.strandObj K q n (c - 2) .up)).inv = 𝟙 _ :=
      Iso.hom_inv_id _
    rw [hα, Category.comp_id]
  · by_cases hb0 : 1 ≤ b
    · simp only [hb0, ↓reduceDIte, Category.assoc, Iso.hom_inv_id_assoc]
      rw [associator_inv_naturality_middle]
    · simp only [hb0, ↓reduceDIte, Limits.zero_comp, Limits.comp_zero]

private theorem serre_web_divided_E101_unmop_unop (hq : IsGenericQuantumParameter q)
    (a0 b0 c : ℕ) (ha : a0 + 1 ≤ n) (hb : b0 + 1 ≤ n) (hc2 : c + 2 ≤ n) :
    ((Spider.strandObj K q n (a0 + 1) .up ◁ spiderOpLadderF K q n b0 (c + 2 - 1) 1) ≫
      (α_ _ _ _).inv ≫
      (spiderOpLadderF K q n a0 (b0 + 1) 1 ▷ Spider.strandObj K q n (c + 2 - 1) .up) ≫
      (α_ _ _ _).hom ≫
      (Spider.strandObj K q n a0 .up ◁ spiderOpLadderF K q n b0 (c + 2) 1) :
      Spider.strandObj K q n (a0 + 1) .up ⊗
        (Spider.strandObj K q n (b0 + 1) .up ⊗ Spider.strandObj K q n (c + 2 - 2) .up) ⟶
      Spider.strandObj K q n a0 .up ⊗
        (Spider.strandObj K q n b0 .up ⊗ Spider.strandObj K q n (c + 2) .up)) =
    (((α_ _ _ _).inv ≫
        (spiderOpLadderF K q n a0 (b0 + 2) 1 ▷ Spider.strandObj K q n (c + 2 - 2) .up) ≫
        (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n a0 .up ◁ spiderOpLadderF K q n b0 (c + 2) 2) :
      Spider.strandObj K q n (a0 + 1) .up ⊗
        (Spider.strandObj K q n (b0 + 1) .up ⊗ Spider.strandObj K q n (c + 2 - 2) .up) ⟶
      Spider.strandObj K q n a0 .up ⊗
        (Spider.strandObj K q n b0 .up ⊗ Spider.strandObj K q n (c + 2) .up)) +
    (if hb0 : 1 ≤ b0 then
      (Spider.strandObj K q n (a0 + 1) .up ◁
        ((eqToIso (by congr 1; omega :
          Spider.strandObj K q n (b0 + 1) .up =
            Spider.strandObj K q n (b0 - 1 + 2) .up)).hom ▷
          Spider.strandObj K q n (c + 2 - 2) .up)) ≫
      (Spider.strandObj K q n (a0 + 1) .up ◁ spiderOpLadderF K q n (b0 - 1) (c + 2) 2) ≫
      (α_ _ _ _).inv ≫
      (spiderOpLadderF K q n a0 b0 1 ▷ Spider.strandObj K q n (c + 2) .up) ≫
      (α_ _ _ _).hom
    else 0) := by
  have hser := ((spiderUpwardSym K q n).opData.mopData).serre_divided hq
    (c + 2) b0 a0 hc2 (by omega) (by omega)
  by_cases hb0 : 1 ≤ b0
  · obtain ⟨b1, rfl⟩ : ∃ b1, b0 = b1 + 1 := ⟨b0 - 1, by omega⟩
    have h1 := congrArg (fun f ↦ f.unmop.unop) hser
    have hadd : ∀ {X Y : ((Spider K q n)ᵒᵖ)ᴹᵒᵖ} (f g : X ⟶ Y),
        (f + g).unmop.unop = f.unmop.unop + g.unmop.unop := fun _ _ ↦ rfl
    rw [hadd] at h1
    simp only [hb0, ↓reduceDIte] at h1 ⊢
    simp only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, UpwardLadderSym.mopData,
      UpwardLadderSym.opData, spiderUpwardSym, spiderUpwardData,
      unmop_comp, unmop_whiskerRight, unmop_whiskerLeft, unmop_hom_associator,
      unmop_inv_associator, Quiver.Hom.unmop_mop,
      unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
      unop_inv_associator, Category.assoc] at h1 ⊢
    refine h1.trans ?_
    congr 1
  · simp only [hb0, ↓reduceDIte, add_zero] at hser ⊢
    have h10 := congrArg (fun f ↦ f.unmop.unop) hser
    simp only [UpwardLadderData.ladderE0, UpwardLadderData.ladderE1, UpwardLadderSym.mopData,
      UpwardLadderSym.opData, spiderUpwardSym, spiderUpwardData,
      unmop_comp, unmop_whiskerRight, unmop_whiskerLeft, unmop_hom_associator,
      unmop_inv_associator, Quiver.Hom.unmop_mop,
      unop_comp, unop_whiskerRight, unop_whiskerLeft, unop_hom_associator,
      unop_inv_associator, spiderOpLadderF, Category.assoc] at h10 ⊢
    exact h10

private theorem serre_web_divided_E101_lhs (a0 b0 c : ℕ)
    (ha : a0 + 1 ≤ n) (hb : b0 + 1 ≤ n) (hc2 : c + 2 ≤ n) :
    (α_ _ _ _).hom ≫
      (Spider.strandObj K q n (a0 + 1) .up ◁ spiderOpLadderF K q n b0 (c + 2 - 1) 1) ≫
      (α_ _ _ _).inv ≫
      (spiderOpLadderF K q n a0 (b0 + 1) 1 ▷ Spider.strandObj K q n (c + 2 - 1) .up) ≫
      (α_ _ _ _).hom ≫
      (Spider.strandObj K q n a0 .up ◁ spiderOpLadderF K q n b0 (c + 2) 1) ≫
      (α_ _ _ _).inv =
    Spider.ladderE1 K q n (a0 + 1) (b0 + 1) c 1 ≫
      Spider.ladderE0 K q n (a0 + 1) (b0 + 1 - 1) (c + 1) 1 ≫
      Spider.ladderE1 K q n (a0 + 1 - 1) (b0 + 1 - 1 + 1) (c + 1) 1 ≫
      (((eqToIso rfl).hom ⊗ₘ
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) := by
  rw [spiderOpLadderF_valid ⟨by omega, by omega, by omega, hb⟩,
    spiderOpLadderF_valid ⟨by omega, hb, by omega, ha⟩,
    spiderOpLadderF_valid ⟨by omega, hc2, by omega, hb⟩]
  simp only [Spider.ladderE0, Spider.ladderE1, eqToIso_refl, Iso.refl_hom, tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.comp_id, Category.assoc]
  rfl

private theorem serre_web_divided_E101_termA (a0 b0 c : ℕ)
    (ha : a0 + 1 ≤ n) (hb : b0 + 1 ≤ n) (hc2 : c + 2 ≤ n) :
    (α_ _ _ _).hom ≫
      ((α_ _ _ _).inv ≫
        (spiderOpLadderF K q n a0 (b0 + 2) 1 ▷ Spider.strandObj K q n (c + 2 - 2) .up) ≫
        (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n a0 .up ◁ spiderOpLadderF K q n b0 (c + 2) 2) ≫
      (α_ _ _ _).inv =
    Spider.ladderE0 K q n (a0 + 1) (b0 + 1) c 1 ≫
      Spider.ladderE1 K q n (a0 + 1 - 1) (b0 + 1 + 1) c 2 ≫
      (((eqToIso rfl).hom ⊗ₘ
        (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
        (eqToIso rfl).hom) := by
  by_cases hb2n : b0 + 2 ≤ n
  · rw [spiderOpLadderF_valid ⟨by omega, hb2n, by omega, ha⟩,
      spiderOpLadderF_valid ⟨by omega, hc2, by omega, hb2n⟩]
    simp only [Spider.ladderE0, Spider.ladderE1, eqToIso_refl, Iso.refl_hom, tensorHom_id,
      MonoidalCategory.id_whiskerRight, Category.comp_id, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  · rw [spiderOpLadderF_invalid (fun h ↦ hb2n h.right.left),
      spiderOpLadderF_invalid (fun h ↦ hb2n h.right.right.right)]
    have hz : Spider.ladderE K q n (b0 + 1 + 1) c 2 = 0 :=
      Spider.ladderE_eq_zero (fun hv ↦ hb2n (by omega))
    simp only [MonoidalPreadditive.whiskerLeft_zero, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero, Limits.zero_comp, Spider.ladderE1, hz]

private theorem serre_web_divided_E101_termB (a0 b0 c : ℕ)
    (ha : a0 + 1 ≤ n) (hb : b0 + 1 ≤ n) (hc2 : c + 2 ≤ n) :
    (α_ _ _ _).hom ≫
      (if hb0 : 1 ≤ b0 then
        (Spider.strandObj K q n (a0 + 1) .up ◁
          ((eqToIso (by congr 1; omega :
            Spider.strandObj K q n (b0 + 1) .up =
              Spider.strandObj K q n (b0 - 1 + 2) .up)).hom ▷
            Spider.strandObj K q n (c + 2 - 2) .up)) ≫
        (Spider.strandObj K q n (a0 + 1) .up ◁ spiderOpLadderF K q n (b0 - 1) (c + 2) 2) ≫
        (α_ _ _ _).inv ≫
        (spiderOpLadderF K q n a0 b0 1 ▷ Spider.strandObj K q n (c + 2) .up) ≫
        (α_ _ _ _).hom
      else 0) ≫
      (α_ _ _ _).inv =
    (if hb2 : 2 ≤ b0 + 1 then
      Spider.ladderE1 K q n (a0 + 1) (b0 + 1) c 2 ≫
        Spider.ladderE0 K q n (a0 + 1) (b0 + 1 - 2) (c + 2) 1 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom)
    else 0) := by
  by_cases hb0 : 1 ≤ b0
  · have hb2 : 2 ≤ b0 + 1 := by omega
    rw [dite_eq_left_of_eq_true (eq_true hb0), dite_eq_left_of_eq_true (eq_true hb2),
      spiderOpLadderF_valid ⟨by omega, hc2, by omega, by omega⟩,
      spiderOpLadderF_valid ⟨by omega, by omega, hb0, ha⟩]
    simp only [Spider.ladderE0, Spider.ladderE1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨b1, rfl⟩ : ∃ b1, b0 = b1 + 1 := ⟨b0 - 1, by omega⟩
    simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.id_comp]
    rfl
  · have hb2 : ¬ 2 ≤ b0 + 1 := by omega
    rw [dite_eq_right_of_eq_false (eq_false hb0), dite_eq_right_of_eq_false (eq_false hb2)]
    simp only [Limits.zero_comp, Limits.comp_zero]

private theorem serre_web_divided_E101_invalid (a b c : ℕ)
    (hvalid : ¬ (c + 2 ≤ n ∧ 1 ≤ b ∧ 1 ≤ a)) :
    (Spider.ladderE1 K q n a b c 1 ≫
        Spider.ladderE0 K q n a (b - 1) (c + 1) 1 ≫
        Spider.ladderE1 K q n (a - 1) (b - 1 + 1) (c + 1) 1 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) :
        (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
          Spider.strandObj K q n c .up ⟶
        (Spider.strandObj K q n (a - 1) .up ⊗ Spider.strandObj K q n (b - 1) .up) ⊗
          Spider.strandObj K q n (c + 2) .up) =
      (Spider.ladderE0 K q n a b c 1 ≫
        Spider.ladderE1 K q n (a - 1) (b + 1) c 2 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom) :
        _ ⟶ (Spider.strandObj K q n (a - 1) .up ⊗ Spider.strandObj K q n (b - 1) .up) ⊗
          Spider.strandObj K q n (c + 2) .up) +
      (if hb2 : 2 ≤ b then
        Spider.ladderE1 K q n a b c 2 ≫
          Spider.ladderE0 K q n a (b - 2) (c + 2) 1 ≫
          (((eqToIso rfl).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
            (eqToIso rfl).hom)
      else 0) := by
  have hcases : ¬ (c + 2 ≤ n) ∨ ¬ (1 ≤ b) ∨ ¬ (1 ≤ a) := by omega
  rcases hcases with h | h | h
  · have hz1 : Spider.ladderE K q n (b - 1 + 1) (c + 1) 1 = 0 :=
      Spider.ladderE_eq_zero (fun hv ↦ h (by omega))
    have hz2 : Spider.ladderE K q n (b + 1) c 2 = 0 :=
      Spider.ladderE_eq_zero (fun hv ↦ h hv.right.right.right)
    have hz3 : Spider.ladderE K q n b c 2 = 0 :=
      Spider.ladderE_eq_zero (fun hv ↦ h hv.right.right.right)
    simp only [Spider.ladderE1, hz1, hz2, hz3, MonoidalPreadditive.whiskerLeft_zero,
      Limits.comp_zero, Limits.zero_comp, dite_eq_ite, ite_self, add_zero]
  · have hb0 : b = 0 := by omega
    subst hb0
    have hz1 : Spider.ladderE K q n 0 c 1 = 0 := Spider.ladderE_eq_zero (fun hv ↦ by omega)
    have hz2 : Spider.ladderE K q n 1 c 2 = 0 := Spider.ladderE_eq_zero (fun hv ↦ by omega)
    have h2 : ¬ 2 ≤ 0 := by omega
    simp only [Spider.ladderE1, hz1, hz2, h2, MonoidalPreadditive.whiskerLeft_zero,
      Limits.comp_zero, Limits.zero_comp, ↓reduceDIte, add_zero]
  · have ha0 : a = 0 := by omega
    subst ha0
    have hz1 : Spider.ladderE K q n 0 (b - 1) 1 = 0 := Spider.ladderE_eq_zero (fun hv ↦ by omega)
    have hz2 : Spider.ladderE K q n 0 b 1 = 0 := Spider.ladderE_eq_zero (fun hv ↦ by omega)
    have hz3 : Spider.ladderE K q n 0 (b - 2) 1 = 0 := Spider.ladderE_eq_zero (fun hv ↦ by omega)
    simp only [Spider.ladderE0, hz1, hz2, hz3, MonoidalPreadditive.zero_whiskerRight,
      Limits.comp_zero, Limits.zero_comp, dite_eq_ite, ite_self, add_zero]

/-- Divided-power Serre relation $E_1 E_0 E_1 = E_0 E_1^{(2)} + E_1^{(2)} E_0$ on three upward
strands in `Spider K q n`. -/
theorem Spider.serre_web_divided_E101 (hq : IsGenericQuantumParameter q)
    (a b c : ℕ) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    (Spider.ladderE1 K q n a b c 1 ≫
        Spider.ladderE0 K q n a (b - 1) (c + 1) 1 ≫
        Spider.ladderE1 K q n (a - 1) (b - 1 + 1) (c + 1) 1 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) :
        (Spider.strandObj K q n a .up ⊗ Spider.strandObj K q n b .up) ⊗
          Spider.strandObj K q n c .up ⟶
        (Spider.strandObj K q n (a - 1) .up ⊗ Spider.strandObj K q n (b - 1) .up) ⊗
          Spider.strandObj K q n (c + 2) .up) =
      (Spider.ladderE0 K q n a b c 1 ≫
        Spider.ladderE1 K q n (a - 1) (b + 1) c 2 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom) :
        _ ⟶ (Spider.strandObj K q n (a - 1) .up ⊗ Spider.strandObj K q n (b - 1) .up) ⊗
          Spider.strandObj K q n (c + 2) .up) +
      (if hb2 : 2 ≤ b then
        Spider.ladderE1 K q n a b c 2 ≫
          Spider.ladderE0 K q n a (b - 2) (c + 2) 1 ≫
          (((eqToIso rfl).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
            (eqToIso rfl).hom)
      else 0) := by
  have _ := hc
  by_cases hvalid : c + 2 ≤ n ∧ 1 ≤ b ∧ 1 ≤ a
  · rcases hvalid with ⟨hc2, hb1, ha1⟩
    obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b0, rfl⟩ : ∃ b0, b = b0 + 1 := ⟨b - 1, by omega⟩
    have hconj := congrArg (fun f ↦
      (α_ (Spider.strandObj K q n (a0 + 1) .up) (Spider.strandObj K q n (b0 + 1) .up)
          (Spider.strandObj K q n (c + 2 - 2) .up)).hom ≫
        f ≫
        (α_ (Spider.strandObj K q n a0 .up) (Spider.strandObj K q n b0 .up)
          (Spider.strandObj K q n (c + 2) .up)).inv)
      (serre_web_divided_E101_unmop_unop hq a0 b0 c ha hb hc2)
    rw [Preadditive.add_comp, Preadditive.comp_add] at hconj
    rw [← serre_web_divided_E101_lhs a0 b0 c ha hb hc2,
      ← serre_web_divided_E101_termA a0 b0 c ha hb hc2,
      ← serre_web_divided_E101_termB a0 b0 c ha hb hc2]
    simp only [Category.assoc] at hconj ⊢
    exact hconj
  · exact serre_web_divided_E101_invalid a b c hvalid

end SymmetricSerre

end SerreSymAll

end Papers.arxiv_1210_6437
