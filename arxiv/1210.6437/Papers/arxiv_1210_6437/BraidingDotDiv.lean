/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotComm
public import Papers.arxiv_1210_6437.BraidingRepCat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divided Powers and Braiding Generators under $\Phi_m^n$

Connects the divided-power generators `dotTruncE`/`dotTruncF` and braiding generators `braidGenT`
in $\dot{U}^n(\mathfrak{gl}_m)$ (`BraidingDotGen`, `BraidingDotComm`) with divided-power ladder
operators and the single-sum formula on $\mathcal{R}ep(\mathrm{SL}_n)$:

1. Structurally recursive adjacent swap `swapNatWeight` and divided-power tensor ladder operators
   `repTensorLadderFDiv`, `repTensorLadderEDiv`, and adjacent braiding `repTensorBraidAdj`.
2. Action of $\Phi_m^n$ on arbitrary divided powers (`phiTruncFunctor_map_dotTruncE`,
   `phiTruncFunctor_map_dotTruncF`).
3. Explicit single-sum operator `fundBraidSum` and `repTensorBraidSumAdj`, together with
   `phiTruncFunctor_map_braidGenT_eq_sum`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section DotPhiBridge

variable {K : Type u} [Field K]

/-! ### 1. Structurally recursive adjacent swap and divided-power tensor operators -/

/-- Structurally recursive adjacent swap on `Fin m → ℕ`, using `finCons` so `fundTensorObj`
reduces definitionally at both `i = 0` and `i = i'.succ`. -/
@[expose]
def swapNatWeight : ∀ {m : ℕ}, (Fin m → ℕ) → Fin (m - 1) → (Fin m → ℕ)
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.elim0 i
  | _ + 2, k, i =>
    match i with
    | ⟨0, _⟩ => finCons (k 1) (finCons (k 0) (fun j ↦ k j.succ.succ))
    | ⟨p + 1, hp⟩ => finCons (k 0) (swapNatWeight (fun j ↦ k j.succ) ⟨p, by omega⟩)

theorem swapNatWeight_apply :
    ∀ {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) (j : Fin m),
      swapNatWeight k i j =
        if (j : ℕ) = i.1 then k ⟨i.1 + 1, by omega⟩
        else if (j : ℕ) = i.1 + 1 then k ⟨i.1, by omega⟩
        else k j
  | 0, _, i, _ => Fin.elim0 i
  | 1, _, i, _ => Fin.elim0 i
  | m + 2, k, ⟨0, _⟩, j => by
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
    · simp [swapNatWeight, finCons_zero]
    · simp [swapNatWeight]
    · simp [swapNatWeight, finCons_succ]
  | m + 2, k, ⟨p + 1, hp⟩, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [swapNatWeight, finCons_zero]
    · simp only [swapNatWeight, finCons_succ]
      rw [swapNatWeight_apply (fun l ↦ k l.succ) ⟨p, by omega⟩ j']
      by_cases h1 : (j' : ℕ) = p
      · simp only [h1, Fin.val_succ, ↓reduceIte]; rfl
      · by_cases h2 : (j' : ℕ) = p + 1
        · simp only [h2, Fin.val_succ, show ¬ (p + 1 = p) by omega,
            show ¬ (p + 1 + 1 = p + 1) by omega, ↓reduceIte]; rfl
        · simp only [h1, h2, Fin.val_succ, show ¬ (j'.1 + 1 = p + 1) by omega,
            show ¬ (j'.1 + 1 = p + 1 + 1) by omega, ↓reduceIte]

theorem toNat_swapWeight {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    (fun j : Fin m ↦ (swapWeight i k j).toNat) = swapNatWeight (fun j ↦ (k j).toNat) i := by
  ext j
  rw [swapNatWeight_apply]
  simp only [swapWeight]
  split_ifs <;> rfl

theorem swapNatWeight_involutive {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) :
    swapNatWeight (swapNatWeight k i) i = k := by
  ext j
  rw [swapNatWeight_apply]
  split_ifs with h1 h2
  · rw [swapNatWeight_apply]
    simp only [show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]
    exact congrArg k (Fin.ext h1.symm)
  · rw [swapNatWeight_apply]
    simp only [↓reduceIte]
    exact congrArg k (Fin.ext h2.symm)
  · rw [swapNatWeight_apply]
    simp only [h1, h2, ↓reduceIte]

/-- Divided-power raising ladder operator `id ⊗ repLadderF r ⊗ id` on `fundTensorObj hq n k`
at adjacent slots `(p, p + 1)`. -/
def repTensorLadderFDiv {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ),
      fundTensorObj hq n k ⟶ fundTensorObj hq n (natWeightAddR k p r)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r =>
    (α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
      (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
    (repLadderF hq n (k 0) (k 1) r ▷
      fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ≫
    (α_ (fundObj hq n (k 0 + r)) (fundObj hq n (k 1 - r))
      (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom
  | _ + 2, k, ⟨p + 1, hp⟩, r =>
    fundObj hq n (k 0) ◁ repTensorLadderFDiv hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ r

/-- Divided-power lowering ladder operator `id ⊗ repLadderE s ⊗ id` on `fundTensorObj hq n k`
at adjacent slots `(p, p + 1)`. -/
def repTensorLadderEDiv {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (s : ℕ),
      fundTensorObj hq n k ⟶ fundTensorObj hq n (natWeightSubR k p s)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, s =>
    (α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
      (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
    (repLadderE hq n (k 0) (k 1) s ▷
      fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ≫
    (α_ (fundObj hq n (k 0 - s)) (fundObj hq n (k 1 + s))
      (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom
  | _ + 2, k, ⟨p + 1, hp⟩, s =>
    fundObj hq n (k 0) ◁ repTensorLadderEDiv hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ s

/-- Adjacent-strand braiding isomorphism `id ⊗ fundBraid (k i) (k (i + 1)) ⊗ id` on
`fundTensorObj hq' n k`. -/
def repTensorBraidAdj {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)),
      fundTensorObj hq.sub_inv_ne_zero n k ≅
        fundTensorObj hq.sub_inv_ne_zero n (swapNatWeight k i)
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.elim0 i
  | m + 2, k, ⟨0, _⟩ =>
    (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).symm ≪≫
    (fundBraid hq v n (k 0) (k 1) ⊗ᵢ
      Iso.refl (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))) ≪≫
    (α_ (fundObj hq.sub_inv_ne_zero n (k 1)) (fundObj hq.sub_inv_ne_zero n (k 0))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)))
  | _ + 2, k, ⟨p + 1, hp⟩ =>
    Iso.refl (fundObj hq.sub_inv_ne_zero n (k 0)) ⊗ᵢ
      repTensorBraidAdj hq v n (fun j ↦ k j.succ) ⟨p, by omega⟩

theorem eqToIso_fundTensorObj_succ {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {k₁ k₂ : Fin (m + 1) → ℕ} (h : k₁ = k₂) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom =
      (eqToIso (congrArg (fundObj hq n) (congrFun h 0))).hom ⊗ₘ
        (eqToIso (congrArg (fundTensorObj hq n) (congrArg (fun f j ↦ f j.succ) h))).hom := by
  subst h; simp; rfl

theorem eqToIso_fundTensorObj_succ2 {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {k₁ k₂ : Fin (m + 2) → ℕ} (h : k₁ = k₂) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom =
      (eqToIso (congrArg (fundObj hq n) (congrFun h 0))).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq n) (congrFun h 1))).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq n)
            (congrArg (fun f j ↦ f j.succ.succ) h))).hom) := by
  subst h; simp; rfl

private theorem eqToIso_fundTensorObj_cons {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    {a b : ℕ} {v w : Fin m → ℕ} (ha : a = b) (hv : v = w)
    (h : finCons a v = finCons b w) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom =
      (eqToIso (congrArg (fundObj hq n) ha)).hom ⊗ₘ
        (eqToIso (congrArg (fundTensorObj hq n) hv)).hom := by
  subst ha; subst hv; simp; rfl

private theorem eqToIso_fundTensorObj_cons_left {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    {a : ℕ} {v : Fin m → ℕ} {k₂ : Fin (m + 1) → ℕ}
    (ha : a = k₂ 0) (hv : v = fun j ↦ k₂ j.succ) (h : finCons a v = k₂) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom =
      (eqToIso (congrArg (fundObj hq n) ha)).hom ⊗ₘ
        (eqToIso (congrArg (fundTensorObj hq n) hv)).hom := by
  subst h
  change (eqToIso (rfl : fundTensorObj hq n (finCons a v) = _)).hom =
    (eqToIso (rfl : fundObj hq n a = _)).hom ⊗ₘ
      (eqToIso (rfl : fundTensorObj hq n v = _)).hom
  simp; rfl

private theorem eqToIso_fundTensorObj_cons2_left {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    {a b : ℕ} {v : Fin m → ℕ} {k₂ : Fin (m + 2) → ℕ}
    (ha : a = k₂ 0) (hb : b = k₂ 1) (hv : v = fun j ↦ k₂ j.succ.succ)
    (h : finCons a (finCons b v) = k₂) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom =
      (eqToIso (congrArg (fundObj hq n) ha)).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq n) hb)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq n) hv)).hom) := by
  subst h
  change (eqToIso (rfl : fundTensorObj hq n (finCons a (finCons b v)) = _)).hom =
    (eqToIso (rfl : fundObj hq n a = _)).hom ⊗ₘ
      ((eqToIso (rfl : fundObj hq n b = _)).hom ⊗ₘ
        (eqToIso (rfl : fundTensorObj hq n v = _)).hom)
  simp; rfl

private theorem eqToIso_fundTensorObj_cons2 {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    {a₁ b₁ a₂ b₂ : ℕ} {v₁ v₂ : Fin m → ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hv : v₁ = v₂)
    (h : finCons a₁ (finCons b₁ v₁) = finCons a₂ (finCons b₂ v₂)) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom =
      (eqToIso (congrArg (fundObj hq n) ha)).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq n) hb)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq n) hv)).hom) := by
  subst ha; subst hb; subst hv; simp; rfl

theorem repTensorLadderFDiv_zero {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)),
      repTensorLadderFDiv hq n k p 0 ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightAddR_zero k p))).hom =
        𝟙 (fundTensorObj hq n k)
  | 0, _, p => Fin.elim0 p
  | 1, _, p => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩ => by
    have hcons := eqToIso_fundTensorObj_cons2_left hq n (Nat.add_zero (k 0)) (Nat.sub_zero (k 1))
      rfl (natWeightAddR_zero k ⟨0, Nat.succ_pos _⟩)
    refine (congrArg (repTensorLadderFDiv hq n k ⟨0, Nat.succ_pos _⟩ 0 ≫ ·) hcons).trans ?_
    change ((α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
        (fundTensorObj hq n (fun j ↦ k j.succ.succ))).inv ≫
      (repLadderF hq n (k 0) (k 1) 0 ▷ fundTensorObj hq n (fun j ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq n (k 0 + 0)) (fundObj hq n (k 1 - 0))
        (fundTensorObj hq n (fun j ↦ k j.succ.succ))).hom) ≫ _ =
      𝟙 (fundObj hq n (k 0) ⊗ (fundObj hq n (k 1) ⊗ fundTensorObj hq n (fun j ↦ k j.succ.succ)))
    rw [repLadderF_zero]
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.comp_id,
      id_whiskerRight, Category.id_comp, Nat.add_zero, Nat.sub_zero, Iso.inv_hom_id]
  | m + 2, k, ⟨p + 1, hp⟩ => by
    have hcons := eqToIso_fundTensorObj_cons_left hq n rfl
      (natWeightAddR_zero (fun j ↦ k j.succ) ⟨p, by omega⟩)
      (natWeightAddR_zero k ⟨p + 1, hp⟩)
    refine (congrArg (repTensorLadderFDiv hq n k ⟨p + 1, hp⟩ 0 ≫ ·) hcons).trans ?_
    change (fundObj hq n (k 0) ◁
        repTensorLadderFDiv hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ 0) ≫ _ =
      𝟙 (fundObj hq n (k 0) ⊗ fundTensorObj hq n (fun j ↦ k j.succ))
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      repTensorLadderFDiv_zero hq n (fun j ↦ k j.succ) ⟨p, by omega⟩]
    simp

theorem repTensorLadderEDiv_zero {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)),
      repTensorLadderEDiv hq n k p 0 ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightSubR_zero k p))).hom =
        𝟙 (fundTensorObj hq n k)
  | 0, _, p => Fin.elim0 p
  | 1, _, p => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩ => by
    have hcons := eqToIso_fundTensorObj_cons2_left hq n (Nat.sub_zero (k 0)) (Nat.add_zero (k 1))
      rfl (natWeightSubR_zero k ⟨0, Nat.succ_pos _⟩)
    refine (congrArg (repTensorLadderEDiv hq n k ⟨0, Nat.succ_pos _⟩ 0 ≫ ·) hcons).trans ?_
    change ((α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
        (fundTensorObj hq n (fun j ↦ k j.succ.succ))).inv ≫
      (repLadderE hq n (k 0) (k 1) 0 ▷ fundTensorObj hq n (fun j ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq n (k 0 - 0)) (fundObj hq n (k 1 + 0))
        (fundTensorObj hq n (fun j ↦ k j.succ.succ))).hom) ≫ _ =
      𝟙 (fundObj hq n (k 0) ⊗ (fundObj hq n (k 1) ⊗ fundTensorObj hq n (fun j ↦ k j.succ.succ)))
    rw [repLadderE_zero]
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, Category.comp_id,
      id_whiskerRight, Category.id_comp, Nat.add_zero, Nat.sub_zero, Iso.inv_hom_id]
  | m + 2, k, ⟨p + 1, hp⟩ => by
    have hcons := eqToIso_fundTensorObj_cons_left hq n rfl
      (natWeightSubR_zero (fun j ↦ k j.succ) ⟨p, by omega⟩)
      (natWeightSubR_zero k ⟨p + 1, hp⟩)
    refine (congrArg (repTensorLadderEDiv hq n k ⟨p + 1, hp⟩ 0 ≫ ·) hcons).trans ?_
    change (fundObj hq n (k 0) ◁
        repTensorLadderEDiv hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ 0) ≫ _ =
      𝟙 (fundObj hq n (k 0) ⊗ fundTensorObj hq n (fun j ↦ k j.succ))
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
      repTensorLadderEDiv_zero hq n (fun j ↦ k j.succ) ⟨p, by omega⟩]
    simp

theorem repTensorLadderFDiv_one {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)),
      repTensorLadderFDiv hq n k p 1 ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightAddR_one k p))).hom =
        repTensorLadderF hq n k p
  | 0, _, p => Fin.elim0 p
  | 1, _, p => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩ => by
    rw [repTensorLadderF_zero hq k ⟨0, Nat.succ_pos _⟩ rfl]
    have hcons := eqToIso_fundTensorObj_cons2_left hq n
      (natWeightAdd_zero_0 k ⟨0, Nat.succ_pos _⟩ rfl).symm
      (natWeightAdd_zero_1 k ⟨0, Nat.succ_pos _⟩ rfl).symm
      (natWeightAdd_zero_tail k ⟨0, Nat.succ_pos _⟩ rfl).symm
      (natWeightAddR_one k ⟨0, Nat.succ_pos _⟩)
    refine (congrArg (repTensorLadderFDiv hq n k ⟨0, Nat.succ_pos _⟩ 1 ≫ ·) hcons).trans ?_
    exact Category.assoc _ _ _ |>.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  | m + 2, k, ⟨p + 1, hp⟩ => by
    rw [repTensorLadderF_succ hq k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)]
    have htail : natWeightAddR (fun j ↦ k j.succ) ⟨p, by omega⟩ 1 =
        fun j ↦ natWeightAdd k ⟨p + 1, hp⟩ j.succ := by
      rw [natWeightAddR_one]
      exact (natWeightAdd_tail k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm
    have hcons := eqToIso_fundTensorObj_cons_left hq n
      (natWeightAdd_head_ne k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm
      htail (natWeightAddR_one k ⟨p + 1, hp⟩)
    refine (congrArg (repTensorLadderFDiv hq n k ⟨p + 1, hp⟩ 1 ≫ ·) hcons).trans ?_
    have hcomp :
        (fundObj hq n (k 0) ◁
            repTensorLadderFDiv hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ 1) ≫
          ((eqToIso (congrArg (fundObj hq n)
              (natWeightAdd_head_ne k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm)).hom ⊗ₘ
            (eqToIso (congrArg (fundTensorObj hq n) htail)).hom) =
        (eqToIso (congrArg (fundObj hq n)
            (natWeightAdd_head_ne k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm)).hom ⊗ₘ
          (repTensorLadderF hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ ≫
            (eqToIso (congrArg (fundTensorObj hq n)
              (natWeightAdd_tail k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm)).hom) := by
      rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
      congr 1
      have ih := repTensorLadderFDiv_one hq n (fun j ↦ k j.succ) ⟨p, by omega⟩
      rw [← ih, Category.assoc]
      simp only [eqToIso.hom, eqToHom_trans]
    exact hcomp

theorem repTensorLadderEDiv_one {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)),
      repTensorLadderEDiv hq n k p 1 ≫
        (eqToIso (congrArg (fundTensorObj hq n) (natWeightSubR_one k p))).hom =
        repTensorLadderE hq n k p
  | 0, _, p => Fin.elim0 p
  | 1, _, p => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩ => by
    rw [repTensorLadderE_zero hq k ⟨0, Nat.succ_pos _⟩ rfl]
    have hcons := eqToIso_fundTensorObj_cons2_left hq n
      (natWeightSub_zero_0 k ⟨0, Nat.succ_pos _⟩ rfl).symm
      (natWeightSub_zero_1 k ⟨0, Nat.succ_pos _⟩ rfl).symm
      (natWeightSub_zero_tail k ⟨0, Nat.succ_pos _⟩ rfl).symm
      (natWeightSubR_one k ⟨0, Nat.succ_pos _⟩)
    refine (congrArg (repTensorLadderEDiv hq n k ⟨0, Nat.succ_pos _⟩ 1 ≫ ·) hcons).trans ?_
    exact Category.assoc _ _ _ |>.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  | m + 2, k, ⟨p + 1, hp⟩ => by
    rw [repTensorLadderE_succ hq k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)]
    have htail : natWeightSubR (fun j ↦ k j.succ) ⟨p, by omega⟩ 1 =
        fun j ↦ natWeightSub k ⟨p + 1, hp⟩ j.succ := by
      rw [natWeightSubR_one]
      exact (natWeightSub_tail k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm
    have hcons := eqToIso_fundTensorObj_cons_left hq n
      (natWeightSub_head_ne k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm
      htail (natWeightSubR_one k ⟨p + 1, hp⟩)
    refine (congrArg (repTensorLadderEDiv hq n k ⟨p + 1, hp⟩ 1 ≫ ·) hcons).trans ?_
    have hcomp :
        (fundObj hq n (k 0) ◁
            repTensorLadderEDiv hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ 1) ≫
          ((eqToIso (congrArg (fundObj hq n)
              (natWeightSub_head_ne k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm)).hom ⊗ₘ
            (eqToIso (congrArg (fundTensorObj hq n) htail)).hom) =
        (eqToIso (congrArg (fundObj hq n)
            (natWeightSub_head_ne k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm)).hom ⊗ₘ
          (repTensorLadderE hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ ≫
            (eqToIso (congrArg (fundTensorObj hq n)
              (natWeightSub_tail k ⟨p + 1, hp⟩ (Nat.succ_ne_zero p)).symm)).hom) := by
      rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
      congr 1
      have ih := repTensorLadderEDiv_one hq n (fun j ↦ k j.succ) ⟨p, by omega⟩
      rw [← ih, Category.assoc]
      simp only [eqToIso.hom, eqToHom_trans]
    exact hcomp

theorem repTensorLadderFDiv_comp_one {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ),
      repTensorLadderFDiv hq.sub_inv_ne_zero n k p r ≫
        repTensorLadderFDiv hq.sub_inv_ne_zero n (natWeightAddR k p r) p 1 ≫
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n)
          (natWeightAddR_add k p r 1))).hom =
        quantumInteger q ((r + 1 : ℕ) : ℤ) • repTensorLadderFDiv hq.sub_inv_ne_zero n k p (r + 1)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r => by
    let hq' := hq.sub_inv_ne_zero
    have hcons := eqToIso_fundTensorObj_cons2 hq' n
      (a₁ := k 0 + r + 1) (b₁ := k 1 - r - 1) (a₂ := k 0 + (r + 1)) (b₂ := k 1 - (r + 1))
      (v₁ := fun j ↦ k j.succ.succ) (v₂ := fun j ↦ k j.succ.succ)
      (by omega) (by omega) rfl (natWeightAddR_add k ⟨0, Nat.succ_pos _⟩ r 1)
    refine (congrArg (fun f ↦ repTensorLadderFDiv hq' n k ⟨0, Nat.succ_pos _⟩ r ≫
      repTensorLadderFDiv hq' n (natWeightAddR k ⟨0, Nat.succ_pos _⟩ r) ⟨0, Nat.succ_pos _⟩ 1 ≫ f)
      hcons).trans ?_
    have hmain :
        ((α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).inv ≫
          (repLadderF hq' n (k 0) (k 1) r ▷ fundTensorObj hq' n (fun j ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 + r)) (fundObj hq' n (k 1 - r))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).hom) ≫
        ((α_ (fundObj hq' n (k 0 + r)) (fundObj hq' n (k 1 - r))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).inv ≫
          (repLadderF hq' n (k 0 + r) (k 1 - r) 1 ▷ fundTensorObj hq' n (fun j ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 + r + 1)) (fundObj hq' n (k 1 - r - 1))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).hom) ≫
        ((eqToIso (congrArg (fundObj hq' n) (show k 0 + r + 1 = k 0 + (r + 1) by omega))).hom ⊗ₘ
          ((eqToIso (congrArg (fundObj hq' n) (show k 1 - r - 1 = k 1 - (r + 1) by omega))).hom ⊗ₘ
            (eqToIso (rfl : fundTensorObj hq' n (fun j ↦ k j.succ.succ) = _)).hom)) =
        quantumInteger q ((r + 1 : ℕ) : ℤ) •
          ((α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).inv ≫
          (repLadderF hq' n (k 0) (k 1) (r + 1) ▷ fundTensorObj hq' n (fun j ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 + (r + 1))) (fundObj hq' n (k 1 - (r + 1)))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).hom) := by
      have htail : (eqToIso (rfl : fundTensorObj hq' n (fun j ↦ k j.succ.succ) = _)).hom =
          𝟙 (fundTensorObj hq' n (fun j ↦ k j.succ.succ)) := rfl
      rw [htail]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← associator_naturality, ← Category.assoc (_ ▷ _), ← comp_whiskerRight,
        ← Category.assoc (_ ▷ _), tensorHom_id, ← comp_whiskerRight]
      simp only [Category.assoc]
      rw [repLadderF_comp_one hq n (k 0) (k 1) r, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul]
    exact hmain
  | m + 2, k, ⟨p + 1, hp⟩, r => by
    let hq' := hq.sub_inv_ne_zero
    have hcons := eqToIso_fundTensorObj_cons hq' n (a := k 0) (b := k 0) rfl
      (natWeightAddR_add (fun j ↦ k j.succ) ⟨p, by omega⟩ r 1)
      (natWeightAddR_add k ⟨p + 1, hp⟩ r 1)
    refine (congrArg (fun f ↦ repTensorLadderFDiv hq' n k ⟨p + 1, hp⟩ r ≫
      repTensorLadderFDiv hq' n (natWeightAddR k ⟨p + 1, hp⟩ r) ⟨p + 1, hp⟩ 1 ≫ f)
      hcons).trans ?_
    have hmain :
        (fundObj hq' n (k 0) ◁
            repTensorLadderFDiv hq' n (fun j ↦ k j.succ) ⟨p, by omega⟩ r) ≫
          (fundObj hq' n (k 0) ◁
            repTensorLadderFDiv hq' n (natWeightAddR (fun j ↦ k j.succ) ⟨p, by omega⟩ r)
              ⟨p, by omega⟩ 1) ≫
          ((eqToIso (rfl : fundObj hq' n (k 0) = _)).hom ⊗ₘ
            (eqToIso (congrArg (fundTensorObj hq' n)
              (natWeightAddR_add (fun j ↦ k j.succ) ⟨p, by omega⟩ r 1))).hom) =
        quantumInteger q ((r + 1 : ℕ) : ℤ) •
          (fundObj hq' n (k 0) ◁
            repTensorLadderFDiv hq' n (fun j ↦ k j.succ) ⟨p, by omega⟩ (r + 1)) := by
      rw [← id_tensorHom, ← id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.id_comp]
      simp only [eqToIso_refl, Iso.refl_hom]
      rw [repTensorLadderFDiv_comp_one hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ r,
        id_tensorHom, MonoidalLinear.whiskerLeft_smul]
    exact hmain

theorem repTensorLadderEDiv_comp_one {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (s : ℕ),
      repTensorLadderEDiv hq.sub_inv_ne_zero n k p s ≫
        repTensorLadderEDiv hq.sub_inv_ne_zero n (natWeightSubR k p s) p 1 ≫
        (eqToIso (congrArg (fundTensorObj hq.sub_inv_ne_zero n)
          (natWeightSubR_add k p s 1))).hom =
        quantumInteger q ((s + 1 : ℕ) : ℤ) • repTensorLadderEDiv hq.sub_inv_ne_zero n k p (s + 1)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, s => by
    let hq' := hq.sub_inv_ne_zero
    have hcons := eqToIso_fundTensorObj_cons2 hq' n
      (a₁ := k 0 - s - 1) (b₁ := k 1 + s + 1) (a₂ := k 0 - (s + 1)) (b₂ := k 1 + (s + 1))
      (v₁ := fun j ↦ k j.succ.succ) (v₂ := fun j ↦ k j.succ.succ)
      (by omega) (by omega) rfl (natWeightSubR_add k ⟨0, Nat.succ_pos _⟩ s 1)
    refine (congrArg (fun f ↦ repTensorLadderEDiv hq' n k ⟨0, Nat.succ_pos _⟩ s ≫
      repTensorLadderEDiv hq' n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ s) ⟨0, Nat.succ_pos _⟩ 1 ≫ f)
      hcons).trans ?_
    have hmain :
        ((α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).inv ≫
          (repLadderE hq' n (k 0) (k 1) s ▷ fundTensorObj hq' n (fun j ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 - s)) (fundObj hq' n (k 1 + s))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).hom) ≫
        ((α_ (fundObj hq' n (k 0 - s)) (fundObj hq' n (k 1 + s))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).inv ≫
          (repLadderE hq' n (k 0 - s) (k 1 + s) 1 ▷ fundTensorObj hq' n (fun j ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 - s - 1)) (fundObj hq' n (k 1 + s + 1))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).hom) ≫
        ((eqToIso (congrArg (fundObj hq' n) (show k 0 - s - 1 = k 0 - (s + 1) by omega))).hom ⊗ₘ
          ((eqToIso (congrArg (fundObj hq' n) (show k 1 + s + 1 = k 1 + (s + 1) by omega))).hom ⊗ₘ
            (eqToIso (rfl : fundTensorObj hq' n (fun j ↦ k j.succ.succ) = _)).hom)) =
        quantumInteger q ((s + 1 : ℕ) : ℤ) •
          ((α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).inv ≫
          (repLadderE hq' n (k 0) (k 1) (s + 1) ▷ fundTensorObj hq' n (fun j ↦ k j.succ.succ)) ≫
          (α_ (fundObj hq' n (k 0 - (s + 1))) (fundObj hq' n (k 1 + (s + 1)))
            (fundTensorObj hq' n (fun j ↦ k j.succ.succ))).hom) := by
      have htail : (eqToIso (rfl : fundTensorObj hq' n (fun j ↦ k j.succ.succ) = _)).hom =
          𝟙 (fundTensorObj hq' n (fun j ↦ k j.succ.succ)) := rfl
      rw [htail]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← associator_naturality, ← Category.assoc (_ ▷ _), ← comp_whiskerRight,
        ← Category.assoc (_ ▷ _), tensorHom_id, ← comp_whiskerRight]
      simp only [Category.assoc]
      rw [repLadderE_comp_one hq n (k 0) (k 1) s, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul]
    exact hmain
  | m + 2, k, ⟨p + 1, hp⟩, s => by
    let hq' := hq.sub_inv_ne_zero
    have hcons := eqToIso_fundTensorObj_cons hq' n (a := k 0) (b := k 0) rfl
      (natWeightSubR_add (fun j ↦ k j.succ) ⟨p, by omega⟩ s 1)
      (natWeightSubR_add k ⟨p + 1, hp⟩ s 1)
    refine (congrArg (fun f ↦ repTensorLadderEDiv hq' n k ⟨p + 1, hp⟩ s ≫
      repTensorLadderEDiv hq' n (natWeightSubR k ⟨p + 1, hp⟩ s) ⟨p + 1, hp⟩ 1 ≫ f)
      hcons).trans ?_
    have hmain :
        (fundObj hq' n (k 0) ◁
            repTensorLadderEDiv hq' n (fun j ↦ k j.succ) ⟨p, by omega⟩ s) ≫
          (fundObj hq' n (k 0) ◁
            repTensorLadderEDiv hq' n (natWeightSubR (fun j ↦ k j.succ) ⟨p, by omega⟩ s)
              ⟨p, by omega⟩ 1) ≫
          ((eqToIso (rfl : fundObj hq' n (k 0) = _)).hom ⊗ₘ
            (eqToIso (congrArg (fundTensorObj hq' n)
              (natWeightSubR_add (fun j ↦ k j.succ) ⟨p, by omega⟩ s 1))).hom) =
        quantumInteger q ((s + 1 : ℕ) : ℤ) •
          (fundObj hq' n (k 0) ◁
            repTensorLadderEDiv hq' n (fun j ↦ k j.succ) ⟨p, by omega⟩ (s + 1)) := by
      rw [← id_tensorHom, ← id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.id_comp]
      simp only [eqToIso_refl, Iso.refl_hom]
      rw [repTensorLadderEDiv_comp_one hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ s,
        id_tensorHom, MonoidalLinear.whiskerLeft_smul]
    exact hmain

/-! ### 2. Action of $\Phi_m^n$ on arbitrary divided powers $E_i^{(r)}, F_i^{(r)}$ -/

private theorem isNBounded_add_simpleRoot_of_le {m n : ℕ} {k : GlWeight m} {i : Fin (m - 1)}
    {t r : ℕ} (htr : t ≤ r) (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    IsNBounded n (k + t • simpleRoot i) := by
  intro j
  have h1 := hk j
  have h2 := hl j
  have htr' : (t : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr htr
  simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

private theorem isNBounded_sub_simpleRoot_of_le {m n : ℕ} {k : GlWeight m} {i : Fin (m - 1)}
    {t r : ℕ} (htr : t ≤ r) (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    IsNBounded n (k - t • simpleRoot i) := by
  intro j
  have h1 := hk j
  have h2 := hl j
  have htr' : (t : ℤ) ≤ (r : ℤ) := Int.ofNat_le.mpr htr
  simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot] at h2 ⊢
  split_ifs at h2 ⊢ <;> omega

/-- Object equality for `phiTruncFunctor` on an `n`-bounded weight, phrased directly in terms
of `(phiTruncFunctor hq m n).obj (dotTruncObj m n k)` for clean `eqToIso` rewriting. -/
theorem phiTruncFunctor_obj_eq {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k) :
    (phiTruncFunctor hq m n).obj (dotTruncObj m n k) =
      fundTensorObj hq.sub_inv_ne_zero n (fun j ↦ (k j).toNat) :=
  phiObj_of_isNBounded hq.sub_inv_ne_zero hk

private theorem map_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y : C} (h : X = Y) : F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  subst h; simp

private theorem dotTrunc_div_E_succ_right {q : K} {m n : ℕ} (hq : IsGenericQuantumParameter q)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i r k ≫ dotTruncE i 1 (k + r • simpleRoot i) =
      quantumInteger q ((r + 1 : ℕ) : ℤ) •
        (dotTruncE i (r + 1) k ≫
          eqToHom (congrArg (dotTruncObj m n) (by
            ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
            push_cast; ring))) := by
  have h := dotTrunc_div_E (q := q) (n := n) i r 1 k
  have hqb : qBinom q ((r + 1 : ℕ) : ℤ) r = quantumInteger q ((r + 1 : ℕ) : ℤ) := by
    rw [← qBinom_symm hq (Nat.le_succ r), show r.succ - r = 1 by omega]
    exact qBinom_one_right hq.sub_inv_ne_zero ((r + 1 : ℕ) : ℤ)
  rw [hqb] at h
  exact h

private theorem dotTrunc_div_F_succ_right {q : K} {m n : ℕ} (hq : IsGenericQuantumParameter q)
    (i : Fin (m - 1)) (s : ℕ) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) i s k ≫ dotTruncF i 1 (k - s • simpleRoot i) =
      quantumInteger q ((s + 1 : ℕ) : ℤ) •
        (dotTruncF i (s + 1) k ≫
          eqToHom (congrArg (dotTruncObj m n) (by
            ext x; simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
            push_cast; ring))) := by
  have h := dotTrunc_div_F (q := q) (n := n) i s 1 k
  have hqb : qBinom q ((s + 1 : ℕ) : ℤ) s = quantumInteger q ((s + 1 : ℕ) : ℤ) := by
    rw [← qBinom_symm hq (Nat.le_succ s), show s.succ - s = 1 by omega]
    exact qBinom_one_right hq.sub_inv_ne_zero ((s + 1 : ℕ) : ℤ)
  rw [hqb] at h
  exact h

private theorem phiTruncFunctor_map_dotTruncE_one {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m n : ℕ} (i : Fin (m - 1))
    (k : GlWeight m) (hk : IsNBounded n k) (hl : IsNBounded n (k + 1 • simpleRoot i)) :
    let hq' := hq.sub_inv_ne_zero
    (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncE i 1 k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_nsmul_simpleRoot hk hl))).hom =
      repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) i 1 := by
  dsimp only
  let hq' := hq.sub_inv_ne_zero
  have h1 : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncE i 1 k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_simpleRoot hk hl))).hom =
      repTensorLadderF hq' n (fun j ↦ (k j).toNat) i :=
    phiTruncFunctor_map_eDiv_one hq k i hk hl
  have hrep := repTensorLadderFDiv_one hq' n (fun j ↦ (k j).toNat) i
  have hpost := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n)
    (natWeightAddR_one (fun j ↦ (k j).toNat) i).symm)).hom) hrep
  simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id] at hpost
  have h1' : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncE i 1 k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_nsmul_simpleRoot hk hl))).hom =
      repTensorLadderF hq' n (fun j ↦ (k j).toNat) i ≫
        (eqToIso (congrArg (fundTensorObj hq' n)
          (natWeightAddR_one (fun j ↦ (k j).toNat) i).symm)).hom := by
    have h1eq := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n)
      (natWeightAddR_one (fun j ↦ (k j).toNat) i).symm)).hom) h1
    simpa only [Category.assoc, eqToIso.hom, eqToHom_trans] using h1eq
  exact h1'.trans hpost.symm

private theorem phiTruncFunctor_map_dotTruncF_one {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m n : ℕ} (i : Fin (m - 1))
    (k : GlWeight m) (hk : IsNBounded n k) (hl : IsNBounded n (k - 1 • simpleRoot i)) :
    let hq' := hq.sub_inv_ne_zero
    (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncF i 1 k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_nsmul_simpleRoot hk hl))).hom =
      repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i 1 := by
  dsimp only
  let hq' := hq.sub_inv_ne_zero
  have h1 : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncF i 1 k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_simpleRoot hk hl))).hom =
      repTensorLadderE hq' n (fun j ↦ (k j).toNat) i :=
    phiTruncFunctor_map_fDiv_one hq k i hk hl
  have hrep := repTensorLadderEDiv_one hq' n (fun j ↦ (k j).toNat) i
  have hpost := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n)
    (natWeightSubR_one (fun j ↦ (k j).toNat) i).symm)).hom) hrep
  simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id] at hpost
  have h1' : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncF i 1 k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_nsmul_simpleRoot hk hl))).hom =
      repTensorLadderE hq' n (fun j ↦ (k j).toNat) i ≫
        (eqToIso (congrArg (fundTensorObj hq' n)
          (natWeightSubR_one (fun j ↦ (k j).toNat) i).symm)).hom := by
    have h1eq := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n)
      (natWeightSubR_one (fun j ↦ (k j).toNat) i).symm)).hom) h1
    simpa only [Category.assoc, eqToIso.hom, eqToHom_trans] using h1eq
  exact h1'.trans hpost.symm

/-- Action of `phiTruncFunctor` on an arbitrary divided power `dotTruncE i r k`. -/
theorem phiTruncFunctor_map_dotTruncE {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (i : Fin (m - 1)) :
    ∀ (r : ℕ) (k : GlWeight m) (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)),
      let hq' := hq.sub_inv_ne_zero
      (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
        (phiTruncFunctor hq m n).map (dotTruncE i r k) ≫
        (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_nsmul_simpleRoot hk hl))).hom =
        repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) i r
  | 0, k, hk, hl => by
    let hq' := hq.sub_inv_ne_zero
    change (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncE i 0 k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_nsmul_simpleRoot hk hl))).hom = _
    have h0 : k + 0 • simpleRoot i = k := by simp
    have hE0 := dotTruncE_zero (q := (u : K)) (n := n) i k
    have hmap : (phiTruncFunctor hq m n).map (dotTruncE i 0 k) =
        eqToHom (congrArg (phiTruncFunctor hq m n).obj (congrArg (dotTruncObj m n) h0)).symm := by
      have hm := congrArg (phiTruncFunctor hq m n).map hE0
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, map_eqToHom] at hm
      have hpost := congrArg (· ≫ eqToHom (congrArg (phiTruncFunctor hq m n).obj
        (congrArg (dotTruncObj m n) h0.symm))) hm
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Category.id_comp] using hpost
    have hrep := repTensorLadderFDiv_zero hq' n (fun j ↦ (k j).toNat) i
    have hpost := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n)
      (natWeightAddR_zero (fun j ↦ (k j).toNat) i).symm)).hom) hrep
    simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp] at hpost
    have hL : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
        (phiTruncFunctor hq m n).map (dotTruncE i 0 k) ≫
        (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_nsmul_simpleRoot hk hl))).hom =
        eqToHom (congrArg (fundTensorObj hq' n)
          (natWeightAddR_zero (fun j ↦ (k j).toNat) i).symm) := by
      rw [hmap]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    exact hL.trans hpost.symm
  | r + 1, k, hk, hl => by
    let hq' := hq.sub_inv_ne_zero
    change (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncE i (r + 1) k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_nsmul_simpleRoot hk hl))).hom = _
    have hmid : IsNBounded n (k + r • simpleRoot i) :=
      isNBounded_add_simpleRoot_of_le (Nat.le_succ r) hk hl
    have hstep_wt : k + r • simpleRoot i + 1 • simpleRoot i = k + (r + 1) • simpleRoot i := by
      ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; ring
    have hmid1 : IsNBounded n (k + r • simpleRoot i + 1 • simpleRoot i) := hstep_wt ▸ hl
    have ih : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
        (phiTruncFunctor hq m n).map (dotTruncE i r k) ≫
        (eqToIso (phiTruncFunctor_obj_eq hq hmid)).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_nsmul_simpleRoot hk hmid))).hom =
        repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) i r :=
      phiTruncFunctor_map_dotTruncE hq i r k hk hmid
    have h1 := phiTruncFunctor_map_dotTruncE_one hq i (k + r • simpleRoot i) hmid hmid1
    have hdiv := dotTrunc_div_E_succ_right (q := (u : K)) (n := n) hq i r k
    have hmap := congrArg (phiTruncFunctor hq m n).map hdiv
    rw [Functor.map_comp, Functor.map_smul, Functor.map_comp, map_eqToHom] at hmap
    have htn : (fun j ↦ ((k + r • simpleRoot i + 1 • simpleRoot i) j).toNat) =
        natWeightAddR (fun j ↦ (k j).toNat) i (r + 1) := by
      rw [hstep_wt]; exact toNat_add_nsmul_simpleRoot hk hl
    have hLHS :
        (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
          ((phiTruncFunctor hq m n).map (dotTruncE i r k) ≫
            (phiTruncFunctor hq m n).map (dotTruncE i 1 (k + r • simpleRoot i))) ≫
          (eqToIso (phiTruncFunctor_obj_eq hq hmid1)).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) htn)).hom =
        quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) •
          repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) i (r + 1) := by
      have htr := toNat_add_nsmul_simpleRoot hk hmid
      have htn2 : natWeightAddR (fun j ↦ ((k + r • simpleRoot i) j).toNat) i 1 =
          natWeightAddR (fun j ↦ (k j).toNat) i (r + 1) := by
        rw [htr, natWeightAddR_add]
      have hinsert :
          ((eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
            (phiTruncFunctor hq m n).map (dotTruncE i r k) ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hmid)).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n) htr)).hom) ≫
          ((eqToIso (congrArg (fundTensorObj hq' n) htr)).inv ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hmid)).inv ≫
            (phiTruncFunctor hq m n).map (dotTruncE i 1 (k + r • simpleRoot i)) ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hmid1)).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_add_nsmul_simpleRoot hmid hmid1))).hom) ≫
          (eqToIso (congrArg (fundTensorObj hq' n) htn2)).hom =
          quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) •
            repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) i (r + 1) := by
        rw [ih, Category.assoc, h1]
        have hmove :
            (eqToIso (congrArg (fundTensorObj hq' n) htr)).inv ≫
              repTensorLadderFDiv hq' n (fun j ↦ ((k + r • simpleRoot i) j).toNat) i 1 ≫
              (eqToIso (congrArg (fundTensorObj hq' n) (show
                natWeightAddR (fun j ↦ ((k + r • simpleRoot i) j).toNat) i 1 =
                  natWeightAddR (natWeightAddR (fun j ↦ (k j).toNat) i r) i 1 by
                    rw [htr]))).hom =
            repTensorLadderFDiv hq' n (natWeightAddR (fun j ↦ (k j).toNat) i r) i 1 := by
          generalize htr = hh
          revert hh; generalize (fun j ↦ ((k + r • simpleRoot i) j).toNat) = w; intro hh
          subst hh; simp
        calc repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) i r ≫
              ((eqToIso (congrArg (fundTensorObj hq' n) htr)).inv ≫
                repTensorLadderFDiv hq' n (fun j ↦ ((k + r • simpleRoot i) j).toNat) i 1) ≫
              (eqToIso (congrArg (fundTensorObj hq' n) htn2)).hom
            = repTensorLadderFDiv hq' n (fun j ↦ (k j).toNat) i r ≫
                ((eqToIso (congrArg (fundTensorObj hq' n) htr)).inv ≫
                  repTensorLadderFDiv hq' n (fun j ↦ ((k + r • simpleRoot i) j).toNat) i 1 ≫
                  (eqToIso (congrArg (fundTensorObj hq' n) (show
                    natWeightAddR (fun j ↦ ((k + r • simpleRoot i) j).toNat) i 1 =
                      natWeightAddR (natWeightAddR (fun j ↦ (k j).toNat) i r) i 1 by
                        rw [htr]))).hom) ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (natWeightAddR_add (fun j ↦ (k j).toNat) i r 1))).hom := by
                simp only [Category.assoc, eqToIso.hom, eqToHom_trans]
          _ = _ := by rw [hmove]; exact repTensorLadderFDiv_comp_one hq n (fun j ↦ (k j).toNat) i r
      simpa only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp] using hinsert
    have hRHS_eq :
        (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
          ((phiTruncFunctor hq m n).map (dotTruncE i r k) ≫
            (phiTruncFunctor hq m n).map (dotTruncE i 1 (k + r • simpleRoot i))) ≫
          (eqToIso (phiTruncFunctor_obj_eq hq hmid1)).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) htn)).hom =
        quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) •
          ((eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
            (phiTruncFunctor hq m n).map (dotTruncE i (r + 1) k) ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_add_nsmul_simpleRoot hk hl))).hom) := by
      have hcomp' := congrArg (fun f ↦
        (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫ f ≫
          (eqToIso (phiTruncFunctor_obj_eq hq hmid1)).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) htn)).hom) hmap
      simpa only [Linear.smul_comp, Linear.comp_smul, Category.assoc, eqToIso.hom,
        eqToHom_trans_assoc, eqToHom_trans] using hcomp'
    have hqne : quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) ≠ 0 :=
      quantumInteger_ne_zero hq (by omega)
    have hmul := congrArg ((quantumInteger (u : K) ((r + 1 : ℕ) : ℤ))⁻¹ • ·)
      (hRHS_eq.symm.trans hLHS)
    simpa only [smul_smul, inv_mul_cancel₀ hqne, one_smul] using hmul

/-- Action of `phiTruncFunctor` on an arbitrary divided power `dotTruncF i s k`. -/
theorem phiTruncFunctor_map_dotTruncF {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (i : Fin (m - 1)) :
    ∀ (s : ℕ) (k : GlWeight m) (hk : IsNBounded n k) (hl : IsNBounded n (k - s • simpleRoot i)),
      let hq' := hq.sub_inv_ne_zero
      (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
        (phiTruncFunctor hq m n).map (dotTruncF i s k) ≫
        (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_nsmul_simpleRoot hk hl))).hom =
        repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i s
  | 0, k, hk, hl => by
    let hq' := hq.sub_inv_ne_zero
    change (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncF i 0 k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_nsmul_simpleRoot hk hl))).hom = _
    have h0 : k - 0 • simpleRoot i = k := by simp
    have hF0 := dotTruncF_zero (q := (u : K)) (n := n) i k
    have hmap : (phiTruncFunctor hq m n).map (dotTruncF i 0 k) =
        eqToHom (congrArg (phiTruncFunctor hq m n).obj (congrArg (dotTruncObj m n) h0)).symm := by
      have hm := congrArg (phiTruncFunctor hq m n).map hF0
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, map_eqToHom] at hm
      have hpost := congrArg (· ≫ eqToHom (congrArg (phiTruncFunctor hq m n).obj
        (congrArg (dotTruncObj m n) h0.symm))) hm
      simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Category.id_comp] using hpost
    have hrep := repTensorLadderEDiv_zero hq' n (fun j ↦ (k j).toNat) i
    have hpost := congrArg (· ≫ (eqToIso (congrArg (fundTensorObj hq' n)
      (natWeightSubR_zero (fun j ↦ (k j).toNat) i).symm)).hom) hrep
    simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp] at hpost
    have hL : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
        (phiTruncFunctor hq m n).map (dotTruncF i 0 k) ≫
        (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_nsmul_simpleRoot hk hl))).hom =
        eqToHom (congrArg (fundTensorObj hq' n)
          (natWeightSubR_zero (fun j ↦ (k j).toNat) i).symm) := by
      rw [hmap]
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans]
    exact hL.trans hpost.symm
  | s + 1, k, hk, hl => by
    let hq' := hq.sub_inv_ne_zero
    change (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (dotTruncF i (s + 1) k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_nsmul_simpleRoot hk hl))).hom = _
    have hmid : IsNBounded n (k - s • simpleRoot i) :=
      isNBounded_sub_simpleRoot_of_le (Nat.le_succ s) hk hl
    have hstep_wt : k - s • simpleRoot i - 1 • simpleRoot i = k - (s + 1) • simpleRoot i := by
      ext x; simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; ring
    have hmid1 : IsNBounded n (k - s • simpleRoot i - 1 • simpleRoot i) := hstep_wt ▸ hl
    have ih : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
        (phiTruncFunctor hq m n).map (dotTruncF i s k) ≫
        (eqToIso (phiTruncFunctor_obj_eq hq hmid)).hom ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_nsmul_simpleRoot hk hmid))).hom =
        repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i s :=
      phiTruncFunctor_map_dotTruncF hq i s k hk hmid
    have h1 := phiTruncFunctor_map_dotTruncF_one hq i (k - s • simpleRoot i) hmid hmid1
    have hdiv := dotTrunc_div_F_succ_right (q := (u : K)) (n := n) hq i s k
    have hmap := congrArg (phiTruncFunctor hq m n).map hdiv
    rw [Functor.map_comp, Functor.map_smul, Functor.map_comp, map_eqToHom] at hmap
    have htn : (fun j ↦ ((k - s • simpleRoot i - 1 • simpleRoot i) j).toNat) =
        natWeightSubR (fun j ↦ (k j).toNat) i (s + 1) := by
      rw [hstep_wt]; exact toNat_sub_nsmul_simpleRoot hk hl
    have hLHS :
        (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
          ((phiTruncFunctor hq m n).map (dotTruncF i s k) ≫
            (phiTruncFunctor hq m n).map (dotTruncF i 1 (k - s • simpleRoot i))) ≫
          (eqToIso (phiTruncFunctor_obj_eq hq hmid1)).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) htn)).hom =
        quantumInteger (u : K) ((s + 1 : ℕ) : ℤ) •
          repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i (s + 1) := by
      have htr := toNat_sub_nsmul_simpleRoot hk hmid
      have htn2 : natWeightSubR (fun j ↦ ((k - s • simpleRoot i) j).toNat) i 1 =
          natWeightSubR (fun j ↦ (k j).toNat) i (s + 1) := by
        rw [htr, natWeightSubR_add]
      have hinsert :
          ((eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
            (phiTruncFunctor hq m n).map (dotTruncF i s k) ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hmid)).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n) htr)).hom) ≫
          ((eqToIso (congrArg (fundTensorObj hq' n) htr)).inv ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hmid)).inv ≫
            (phiTruncFunctor hq m n).map (dotTruncF i 1 (k - s • simpleRoot i)) ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hmid1)).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_sub_nsmul_simpleRoot hmid hmid1))).hom) ≫
          (eqToIso (congrArg (fundTensorObj hq' n) htn2)).hom =
          quantumInteger (u : K) ((s + 1 : ℕ) : ℤ) •
            repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i (s + 1) := by
        rw [ih, Category.assoc, h1]
        have hmove :
            (eqToIso (congrArg (fundTensorObj hq' n) htr)).inv ≫
              repTensorLadderEDiv hq' n (fun j ↦ ((k - s • simpleRoot i) j).toNat) i 1 ≫
              (eqToIso (congrArg (fundTensorObj hq' n) (show
                natWeightSubR (fun j ↦ ((k - s • simpleRoot i) j).toNat) i 1 =
                  natWeightSubR (natWeightSubR (fun j ↦ (k j).toNat) i s) i 1 by
                    rw [htr]))).hom =
            repTensorLadderEDiv hq' n (natWeightSubR (fun j ↦ (k j).toNat) i s) i 1 := by
          generalize htr = hh
          revert hh; generalize (fun j ↦ ((k - s • simpleRoot i) j).toNat) = w; intro hh
          subst hh; simp
        calc repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i s ≫
              ((eqToIso (congrArg (fundTensorObj hq' n) htr)).inv ≫
                repTensorLadderEDiv hq' n (fun j ↦ ((k - s • simpleRoot i) j).toNat) i 1) ≫
              (eqToIso (congrArg (fundTensorObj hq' n) htn2)).hom
            = repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i s ≫
                ((eqToIso (congrArg (fundTensorObj hq' n) htr)).inv ≫
                  repTensorLadderEDiv hq' n (fun j ↦ ((k - s • simpleRoot i) j).toNat) i 1 ≫
                  (eqToIso (congrArg (fundTensorObj hq' n) (show
                    natWeightSubR (fun j ↦ ((k - s • simpleRoot i) j).toNat) i 1 =
                      natWeightSubR (natWeightSubR (fun j ↦ (k j).toNat) i s) i 1 by
                        rw [htr]))).hom) ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (natWeightSubR_add (fun j ↦ (k j).toNat) i s 1))).hom := by
                simp only [Category.assoc, eqToIso.hom, eqToHom_trans]
          _ = _ := by rw [hmove]; exact repTensorLadderEDiv_comp_one hq n (fun j ↦ (k j).toNat) i s
      simpa only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
        eqToHom_trans, eqToHom_refl, Category.id_comp] using hinsert
    have hRHS_eq :
        (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
          ((phiTruncFunctor hq m n).map (dotTruncF i s k) ≫
            (phiTruncFunctor hq m n).map (dotTruncF i 1 (k - s • simpleRoot i))) ≫
          (eqToIso (phiTruncFunctor_obj_eq hq hmid1)).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) htn)).hom =
        quantumInteger (u : K) ((s + 1 : ℕ) : ℤ) •
          ((eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
            (phiTruncFunctor hq m n).map (dotTruncF i (s + 1) k) ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hl)).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_sub_nsmul_simpleRoot hk hl))).hom) := by
      have hcomp' := congrArg (fun f ↦
        (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫ f ≫
          (eqToIso (phiTruncFunctor_obj_eq hq hmid1)).hom ≫
          (eqToIso (congrArg (fundTensorObj hq' n) htn)).hom) hmap
      simpa only [Linear.smul_comp, Linear.comp_smul, Category.assoc, eqToIso.hom,
        eqToHom_trans_assoc, eqToHom_trans] using hcomp'
    have hqne : quantumInteger (u : K) ((s + 1 : ℕ) : ℤ) ≠ 0 :=
      quantumInteger_ne_zero hq (by omega)
    have hmul := congrArg ((quantumInteger (u : K) ((s + 1 : ℕ) : ℤ))⁻¹ • ·)
      (hRHS_eq.symm.trans hLHS)
    simpa only [smul_smul, inv_mul_cancel₀ hqne, one_smul] using hmul

/-! ### 3. Single-sum ladder formula on `fundObj k ⊗ fundObj l` and Lemma 6.2.2 -/

/-- Explicit single-sum ladder operator on `fundObj k ⊗ fundObj l ⟶ fundObj l ⊗ fundObj k`
corresponding to $\Phi_2^n(T_0 \mathbf{1}_{(k, l)})$. -/
def fundBraidSum {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) (n k l : ℕ) :
    fundObj hq.sub_inv_ne_zero n k ⊗ fundObj hq.sub_inv_ne_zero n l ⟶
      fundObj hq.sub_inv_ne_zero n l ⊗ fundObj hq.sub_inv_ne_zero n k :=
  ((-1 : K) ^ ((k : ℤ) + (k : ℤ) * (l : ℤ)) *
    (u : K) ^ (k : ℤ) * (v : K) ^ (-((k : ℤ) * (l : ℤ)))) •
    ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
      if h : -(A : ℤ) + (B : ℤ) = (k : ℤ) - (l : ℤ) ∧ B ≤ k then
        (-(u : K)) ^ (-(B : ℤ)) •
          (repLadderE hq.sub_inv_ne_zero n k l B ≫
            repLadderF hq.sub_inv_ne_zero n (k - B) (l + B) A ≫
            ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                (show k - B + A = l by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                (show l + B - A = k by omega))).hom))
      else 0

/-- Embed `fundBraidSum` at adjacent slots `(i, i + 1)` of `fundTensorObj hq' n k`. -/
def repTensorBraidSumAdj {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)),
      fundTensorObj hq.sub_inv_ne_zero n k ⟶
        fundTensorObj hq.sub_inv_ne_zero n (swapNatWeight k i)
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.elim0 i
  | m + 2, k, ⟨0, _⟩ =>
    (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
    (fundBraidSum hq v n (k 0) (k 1) ▷
      fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)) ≫
    (α_ (fundObj hq.sub_inv_ne_zero n (k 1)) (fundObj hq.sub_inv_ne_zero n (k 0))
      (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).hom
  | _ + 2, k, ⟨p + 1, hp⟩ =>
    fundObj hq.sub_inv_ne_zero n (k 0) ◁
      repTensorBraidSumAdj hq v n (fun j ↦ k j.succ) ⟨p, by omega⟩

private theorem sum_whiskerRight' {q : K} {n : ℕ}
    {X Y Z : FiniteHopfModuleCat K (UqSl K q n)} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    (∑ a ∈ s, f a) ▷ Z = ∑ a ∈ s, (f a ▷ Z) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MonoidalPreadditive.zero_whiskerRight]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MonoidalPreadditive.add_whiskerRight, ih, Finset.sum_insert ha]

private theorem whiskerLeft_sum' {q : K} {n : ℕ}
    {X Y Z : FiniteHopfModuleCat K (UqSl K q n)} {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ Z)) :
    X ◁ (∑ a ∈ s, f a) = ∑ a ∈ s, (X ◁ f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MonoidalPreadditive.whiskerLeft_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MonoidalPreadditive.whiskerLeft_add, ih, Finset.sum_insert ha]

private theorem natWeightAddR_subR_eq_swap {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1))
    {A B : ℕ} (h : -(A : ℤ) + (B : ℤ) = (k ⟨i.1, by omega⟩ : ℤ) - (k ⟨i.1 + 1, by omega⟩ : ℤ) ∧
      B ≤ k ⟨i.1, by omega⟩) :
    natWeightAddR (natWeightSubR k i B) i A = swapNatWeight k i := by
  ext j
  simp only [natWeightAddR_apply, natWeightSubR_apply, swapNatWeight_apply]
  split_ifs with h1 h2 h3 h4 <;> simp_all [Fin.ext_iff] <;> omega

private theorem repTensorLadderEF_term_zero {q : K} (hq' : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (k : Fin (m + 2) → ℕ) {A B : ℕ}
    (h : -(A : ℤ) + (B : ℤ) = (k 0 : ℤ) - (k 1 : ℤ) ∧ B ≤ k 0) :
    repTensorLadderEDiv hq' n k ⟨0, Nat.succ_pos _⟩ B ≫
      repTensorLadderFDiv hq' n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ B) ⟨0, Nat.succ_pos _⟩ A ≫
      (eqToIso (congrArg (fundTensorObj hq' n)
        (natWeightAddR_subR_eq_swap k ⟨0, Nat.succ_pos _⟩ h))).hom =
      (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1))
        (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      ((repLadderE hq' n (k 0) (k 1) B ≫
          repLadderF hq' n (k 0 - B) (k 1 + B) A ≫
          ((eqToIso (congrArg (fundObj hq' n) (show k 0 - B + A = k 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (show k 1 + B - A = k 0 by omega))).hom)) ▷
        fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq' n (k 1)) (fundObj hq' n (k 0))
        (fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ))).hom := by
  let tail := fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)
  have hcons := eqToIso_fundTensorObj_cons2 hq' n
    (a₁ := k 0 - B + A) (b₁ := k 1 + B - A) (a₂ := k 1) (b₂ := k 0)
    (v₁ := fun j ↦ k j.succ.succ) (v₂ := fun j ↦ k j.succ.succ)
    (by omega) (by omega) rfl (natWeightAddR_subR_eq_swap k ⟨0, Nat.succ_pos _⟩ h)
  refine (congrArg (fun f ↦ repTensorLadderEDiv hq' n k ⟨0, Nat.succ_pos _⟩ B ≫
    repTensorLadderFDiv hq' n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ B) ⟨0, Nat.succ_pos _⟩ A ≫ f)
    hcons).trans ?_
  have hmain :
      ((α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) tail).inv ≫
        (repLadderE hq' n (k 0) (k 1) B ▷ tail) ≫
        (α_ (fundObj hq' n (k 0 - B)) (fundObj hq' n (k 1 + B)) tail).hom) ≫
      ((α_ (fundObj hq' n (k 0 - B)) (fundObj hq' n (k 1 + B)) tail).inv ≫
        (repLadderF hq' n (k 0 - B) (k 1 + B) A ▷ tail) ≫
        (α_ (fundObj hq' n (k 0 - B + A)) (fundObj hq' n (k 1 + B - A)) tail).hom) ≫
      ((eqToIso (congrArg (fundObj hq' n) (show k 0 - B + A = k 1 by omega))).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq' n) (show k 1 + B - A = k 0 by omega))).hom ⊗ₘ
          (eqToIso (rfl : tail = _)).hom)) =
      (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) tail).inv ≫
      ((repLadderE hq' n (k 0) (k 1) B ≫
          repLadderF hq' n (k 0 - B) (k 1 + B) A ≫
          ((eqToIso (congrArg (fundObj hq' n) (show k 0 - B + A = k 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (show k 1 + B - A = k 0 by omega))).hom)) ▷ tail) ≫
      (α_ (fundObj hq' n (k 1)) (fundObj hq' n (k 0)) tail).hom := by
    have htail : (eqToIso (rfl : tail = _)).hom = 𝟙 tail := rfl
    rw [htail]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← associator_naturality, ← Category.assoc (_ ▷ _), ← comp_whiskerRight,
      tensorHom_id, ← Category.assoc (_ ▷ _), ← comp_whiskerRight, Category.assoc]
  exact hmain

private theorem repTensorLadderEF_term_succ {q : K} (hq' : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (k : Fin (m + 2) → ℕ) {p : ℕ} (hp : p + 1 < m + 2 - 1) {A B : ℕ}
    (h : -(A : ℤ) + (B : ℤ) =
        (k ⟨p + 1, by omega⟩ : ℤ) - (k ⟨p + 1 + 1, by omega⟩ : ℤ) ∧
      B ≤ k ⟨p + 1, by omega⟩) :
    repTensorLadderEDiv hq' n k ⟨p + 1, hp⟩ B ≫
      repTensorLadderFDiv hq' n (natWeightSubR k ⟨p + 1, hp⟩ B) ⟨p + 1, hp⟩ A ≫
      (eqToIso (congrArg (fundTensorObj hq' n)
        (natWeightAddR_subR_eq_swap k ⟨p + 1, hp⟩ h))).hom =
      fundObj hq' n (k 0) ◁
        (repTensorLadderEDiv hq' n (fun j ↦ k j.succ) ⟨p, by omega⟩ B ≫
          repTensorLadderFDiv hq' n
            (natWeightSubR (fun j ↦ k j.succ) ⟨p, by omega⟩ B) ⟨p, by omega⟩ A ≫
          (eqToIso (congrArg (fundTensorObj hq' n)
            (natWeightAddR_subR_eq_swap (fun j ↦ k j.succ) ⟨p, by omega⟩ h))).hom) := by
  have hwt := natWeightAddR_subR_eq_swap k ⟨p + 1, hp⟩ h
  have hwt' := natWeightAddR_subR_eq_swap (fun j ↦ k j.succ) ⟨p, by omega⟩ h
  have hcons := eqToIso_fundTensorObj_cons hq' n (a := k 0) (b := k 0) rfl hwt' hwt
  refine (congrArg (fun f ↦ repTensorLadderEDiv hq' n k ⟨p + 1, hp⟩ B ≫
    repTensorLadderFDiv hq' n (natWeightSubR k ⟨p + 1, hp⟩ B) ⟨p + 1, hp⟩ A ≫ f)
    hcons).trans ?_
  have hmain :
      (fundObj hq' n (k 0) ◁
          repTensorLadderEDiv hq' n (fun j ↦ k j.succ) ⟨p, by omega⟩ B) ≫
        (fundObj hq' n (k 0) ◁
          repTensorLadderFDiv hq' n
            (natWeightSubR (fun j ↦ k j.succ) ⟨p, by omega⟩ B) ⟨p, by omega⟩ A) ≫
        ((eqToIso (rfl : fundObj hq' n (k 0) = _)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq' n) hwt')).hom) =
      fundObj hq' n (k 0) ◁
        (repTensorLadderEDiv hq' n (fun j ↦ k j.succ) ⟨p, by omega⟩ B ≫
          repTensorLadderFDiv hq' n
            (natWeightSubR (fun j ↦ k j.succ) ⟨p, by omega⟩ B) ⟨p, by omega⟩ A ≫
          (eqToIso (congrArg (fundTensorObj hq' n) hwt')).hom) := by
    rw [← id_tensorHom, ← id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.id_comp]
    simp only [eqToIso_refl, Iso.refl_hom, id_tensorHom]
  exact hmain

private def repTensorBraidTerm {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n : ℕ)
    {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)) (A B : ℕ) :
    fundTensorObj hq.sub_inv_ne_zero n k ⟶
      fundTensorObj hq.sub_inv_ne_zero n (swapNatWeight k i) :=
  let hq' := hq.sub_inv_ne_zero
  let a := k ⟨i.1, by omega⟩
  let b := k ⟨i.1 + 1, by omega⟩
  if h : -(A : ℤ) + (B : ℤ) = (a : ℤ) - (b : ℤ) ∧ B ≤ a then
    (-(u : K)) ^ (-(B : ℤ)) •
      (repTensorLadderEDiv hq' n k i B ≫
        repTensorLadderFDiv hq' n (natWeightSubR k i B) i A ≫
        (eqToIso (congrArg (fundTensorObj hq' n) (natWeightAddR_subR_eq_swap k i h))).hom)
  else 0

private def fundBraidTerm {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (n k l A B : ℕ) :
    fundObj hq.sub_inv_ne_zero n k ⊗ fundObj hq.sub_inv_ne_zero n l ⟶
      fundObj hq.sub_inv_ne_zero n l ⊗ fundObj hq.sub_inv_ne_zero n k :=
  if h : -(A : ℤ) + (B : ℤ) = (k : ℤ) - (l : ℤ) ∧ B ≤ k then
    (-(u : K)) ^ (-(B : ℤ)) •
      (repLadderE hq.sub_inv_ne_zero n k l B ≫
        repLadderF hq.sub_inv_ne_zero n (k - B) (l + B) A ≫
        ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n) (show k - B + A = l by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
            (show l + B - A = k by omega))).hom))
  else 0

private theorem repTensorLadderEF_dite_zero {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) {m : ℕ}
    (k : Fin (m + 2) → ℕ) (A B : ℕ) :
    let hq' := hq.sub_inv_ne_zero
    let tail := fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)
    repTensorBraidTerm hq n k ⟨0, Nat.succ_pos _⟩ A B =
    (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) tail).inv ≫
      (fundBraidTerm hq n (k 0) (k 1) A B ▷ tail) ≫
      (α_ (fundObj hq' n (k 1)) (fundObj hq' n (k 0)) tail).hom := by
  dsimp only
  let hq' := hq.sub_inv_ne_zero
  let tail := fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)
  unfold repTensorBraidTerm fundBraidTerm
  dsimp only
  split_ifs with h1 h2 h3
  · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    exact congrArg ((-(u : K)) ^ (-(B : ℤ)) • ·) (repTensorLadderEF_term_zero hq' n k h2)
  · exact absurd h1 h2
  · exact absurd h3 h1
  · rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]; rfl

private theorem repTensorLadderEF_dite_succ {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (n : ℕ) {m : ℕ}
    (k : Fin (m + 2) → ℕ) {p : ℕ} (hp : p + 1 < m + 2 - 1) (A B : ℕ) :
    repTensorBraidTerm hq n k ⟨p + 1, hp⟩ A B =
    fundObj hq.sub_inv_ne_zero n (k 0) ◁
      repTensorBraidTerm hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ A B := by
  let hq' := hq.sub_inv_ne_zero
  unfold repTensorBraidTerm
  dsimp only
  split_ifs with h1 h2 h3
  · rw [MonoidalLinear.whiskerLeft_smul]
    exact congrArg ((-(u : K)) ^ (-(B : ℤ)) • ·) (repTensorLadderEF_term_succ hq' n k hp h1)
  · exact absurd h1 h2
  · exact absurd h3 h1
  · rw [MonoidalPreadditive.whiskerLeft_zero]; rfl

private theorem repTensorLadderEF_sum_eq_braidSumAdj {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (i : Fin (m - 1)),
      let a := k ⟨i.1, by omega⟩
      let b := k ⟨i.1 + 1, by omega⟩
      ((-1 : K) ^ ((a : ℤ) + (a : ℤ) * (b : ℤ)) *
        (u : K) ^ (a : ℤ) * (v : K) ^ (-((a : ℤ) * (b : ℤ)))) •
        (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), repTensorBraidTerm hq n k i A B) =
      repTensorBraidSumAdj hq v n k i
  | 0, _, i => Fin.elim0 i
  | 1, _, i => Fin.elim0 i
  | m + 2, k, ⟨0, _⟩ => by
    dsimp only
    let hq' := hq.sub_inv_ne_zero
    let tail := fundTensorObj hq' n (fun j : Fin m ↦ k j.succ.succ)
    have hsum :
        (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
          repTensorBraidTerm hq n k ⟨0, Nat.succ_pos _⟩ A B) =
        (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) tail).inv ≫
          ((∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), fundBraidTerm hq n (k 0) (k 1) A B) ▷ tail) ≫
          (α_ (fundObj hq' n (k 1)) (fundObj hq' n (k 0)) tail).hom := by
      simp only [sum_whiskerRight', Preadditive.sum_comp, Preadditive.comp_sum]
      exact sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦
        repTensorLadderEF_dite_zero hq n k A B
    have hfin :
        ((-1 : K) ^ ((k 0 : ℤ) + (k 0 : ℤ) * (k 1 : ℤ)) *
          (u : K) ^ (k 0 : ℤ) * (v : K) ^ (-((k 0 : ℤ) * (k 1 : ℤ)))) •
          ((α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) tail).inv ≫
            ((∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
              fundBraidTerm hq n (k 0) (k 1) A B) ▷ tail) ≫
            (α_ (fundObj hq' n (k 1)) (fundObj hq' n (k 0)) tail).hom) =
        (α_ (fundObj hq' n (k 0)) (fundObj hq' n (k 1)) tail).inv ≫
          (fundBraidSum hq v n (k 0) (k 1) ▷ tail) ≫
          (α_ (fundObj hq' n (k 1)) (fundObj hq' n (k 0)) tail).hom := by
      rw [fundBraidSum, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
      rfl
    exact (congrArg _ hsum).trans hfin
  | m + 2, k, ⟨p + 1, hp⟩ => by
    dsimp only
    let hq' := hq.sub_inv_ne_zero
    have ih := repTensorLadderEF_sum_eq_braidSumAdj hq v n (fun j ↦ k j.succ) ⟨p, by omega⟩
    dsimp only at ih
    have hsum :
        (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), repTensorBraidTerm hq n k ⟨p + 1, hp⟩ A B) =
        fundObj hq' n (k 0) ◁
          (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
            repTensorBraidTerm hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ A B) := by
      have h1 :
          fundObj hq' n (k 0) ◁
            (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
              repTensorBraidTerm hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ A B) =
          ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
            fundObj hq' n (k 0) ◁
              repTensorBraidTerm hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ A B :=
        (whiskerLeft_sum' _ _).trans (sum_congr rfl fun A _ ↦ whiskerLeft_sum' _ _)
      refine (sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦
        repTensorLadderEF_dite_succ hq n k hp A B).trans ?_
      exact h1.symm
    have hfin :
        ((-1 : K) ^ ((k ⟨p + 1, by omega⟩ : ℤ) +
            (k ⟨p + 1, by omega⟩ : ℤ) * (k ⟨p + 1 + 1, by omega⟩ : ℤ)) *
          (u : K) ^ (k ⟨p + 1, by omega⟩ : ℤ) *
          (v : K) ^ (-((k ⟨p + 1, by omega⟩ : ℤ) * (k ⟨p + 1 + 1, by omega⟩ : ℤ)))) •
          (fundObj hq' n (k 0) ◁
            (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
              repTensorBraidTerm hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ A B)) =
        fundObj hq' n (k 0) ◁ repTensorBraidSumAdj hq v n (fun j ↦ k j.succ) ⟨p, by omega⟩ :=
      (MonoidalLinear.whiskerLeft_smul _ _ _).symm.trans
        (congrArg (fundObj hq' n (k 0) ◁ ·) ih)
    exact (congrArg _ hsum).trans hfin

private theorem repTensorLadderEDiv_eq_zero_of_gt {q : K} (hq' : q - q⁻¹ ≠ 0) {n B : ℕ} :
    ∀ {m : ℕ} (w : Fin m → ℕ) (i : Fin (m - 1)),
      n < w ⟨i.1 + 1, by omega⟩ + B → repTensorLadderEDiv hq' n w i B = 0
  | 0, _, i, _ => Fin.elim0 i
  | 1, _, i, _ => Fin.elim0 i
  | _ + 2, w, ⟨0, _⟩, hgt => by
    have hgt' : n < w 1 + B := hgt
    have hz : repLadderE hq' n (w 0) (w 1) B = 0 := repLadderE_eq_zero_of_gt hq' hgt'
    have hmain :
        (α_ (fundObj hq' n (w 0)) (fundObj hq' n (w 1))
          (fundTensorObj hq' n (fun j ↦ w j.succ.succ))).inv ≫
        (repLadderE hq' n (w 0) (w 1) B ▷ fundTensorObj hq' n (fun j ↦ w j.succ.succ)) ≫
        (α_ (fundObj hq' n (w 0 - B)) (fundObj hq' n (w 1 + B))
          (fundTensorObj hq' n (fun j ↦ w j.succ.succ))).hom = 0 := by
      rw [hz, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]
    exact hmain
  | _ + 2, w, ⟨p + 1, _⟩, hgt => by
    have ih := repTensorLadderEDiv_eq_zero_of_gt hq' (fun j ↦ w j.succ) ⟨p, by omega⟩ hgt
    exact (congrArg (fundObj hq' n (w 0) ◁ ·) ih).trans MonoidalPreadditive.whiskerLeft_zero

/-- For every `m`, `i : Fin (m - 1)`, and `n`-bounded weight `k`, `phiTruncFunctor hq m n` maps
`braidGenT v i k` to `repTensorBraidSumAdj hq v n (toNat k) i`. -/
theorem phiTruncFunctor_map_braidGenT_eq_sum {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k) :
    let hq' := hq.sub_inv_ne_zero
    let hk' := (isNBounded_swapWeight i k).mpr hk
    (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
      (phiTruncFunctor hq m n).map (braidGenT v i k) ≫
      (eqToIso (phiTruncFunctor_obj_eq hq hk')).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i k))).hom =
      repTensorBraidSumAdj hq v n (fun j ↦ (k j).toNat) i := by
  let hq' := hq.sub_inv_ne_zero
  let hk' := (isNBounded_swapWeight i k).mpr hk
  change (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
    (phiTruncFunctor hq m n).map (braidGenT v i k) ≫
    (eqToIso (phiTruncFunctor_obj_eq hq hk')).hom ≫
    (eqToIso (congrArg (fundTensorObj hq' n) (toNat_swapWeight i k))).hom = _
  rw [← repTensorLadderEF_sum_eq_braidSumAdj hq v n (fun j ↦ (k j).toNat) i]
  rw [braidGenT_def, lusztigT''_eq_single_sum hq, lusztigT''SingleEF_def]
  simp only [Functor.map_smul, Functor.map_sum, Linear.smul_comp, Linear.comp_smul,
    Preadditive.sum_comp, Preadditive.comp_sum]
  have ha_nn : 0 ≤ k ⟨i.1, by omega⟩ := (hk ⟨i.1, by omega⟩).1
  have hb_nn : 0 ≤ k ⟨i.1 + 1, by omega⟩ := (hk ⟨i.1 + 1, by omega⟩).1
  have ha_eq : ((k ⟨i.1, by omega⟩).toNat : ℤ) = k ⟨i.1, by omega⟩ := Int.toNat_of_nonneg ha_nn
  have hb_eq : ((k ⟨i.1 + 1, by omega⟩).toNat : ℤ) = k ⟨i.1 + 1, by omega⟩ :=
    Int.toNat_of_nonneg hb_nn
  have hpair_eq : weightPairing k i =
      ((k ⟨i.1, by omega⟩).toNat : ℤ) - ((k ⟨i.1 + 1, by omega⟩).toNat : ℤ) := by
    simp only [weightPairing, ha_eq, hb_eq]
  have hscal :
      (-1 : K) ^ (k ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩ * k ⟨i.1 + 1, by omega⟩) *
        (u : K) ^ k ⟨i.1, by omega⟩ *
        (v : K) ^ (-(k ⟨i.1, by omega⟩ * k ⟨i.1 + 1, by omega⟩)) =
      (-1 : K) ^ (((k ⟨i.1, by omega⟩).toNat : ℤ) +
          ((k ⟨i.1, by omega⟩).toNat : ℤ) * ((k ⟨i.1 + 1, by omega⟩).toNat : ℤ)) *
        (u : K) ^ ((k ⟨i.1, by omega⟩).toNat : ℤ) *
        (v : K) ^ (-(((k ⟨i.1, by omega⟩).toNat : ℤ) * ((k ⟨i.1 + 1, by omega⟩).toNat : ℤ))) := by
    rw [ha_eq, hb_eq]
  rw [hscal]
  congr 1
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  unfold repTensorBraidTerm; dsimp only
  by_cases hAB : -(A : ℤ) + (B : ℤ) = weightPairing k i
  · have hAB' : -(A : ℤ) + (B : ℤ) =
        ((k ⟨i.1, by omega⟩).toNat : ℤ) - ((k ⟨i.1 + 1, by omega⟩).toNat : ℤ) := by
      rw [← hpair_eq]; exact hAB
    rw [dite_eq_left_of_eq_true (eq_true hAB)]
    by_cases hBk : B ≤ (k ⟨i.1, by omega⟩).toNat
    · have hcond : -(A : ℤ) + (B : ℤ) =
          ((k ⟨i.1, by omega⟩).toNat : ℤ) - ((k ⟨i.1 + 1, by omega⟩).toNat : ℤ) ∧
          B ≤ (k ⟨i.1, by omega⟩).toNat := ⟨hAB', hBk⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
      congr 1
      by_cases hmid : IsNBounded n (k - B • simpleRoot i)
      · have hsw := swapWeight_eq_sub_add i k hAB
        have hmidA : IsNBounded n (k - B • simpleRoot i + A • simpleRoot i) := hsw ▸ hk'
        have hF : (eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
            (phiTruncFunctor hq m n).map (dotTruncF i B k) ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hmid)).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_sub_nsmul_simpleRoot hk hmid))).hom =
            repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i B :=
          phiTruncFunctor_map_dotTruncF hq i B k hk hmid
        have hE : (eqToIso (phiTruncFunctor_obj_eq hq hmid)).inv ≫
            (phiTruncFunctor hq m n).map (dotTruncE i A (k - B • simpleRoot i)) ≫
            (eqToIso (phiTruncFunctor_obj_eq hq hmidA)).hom ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (toNat_add_nsmul_simpleRoot hmid hmidA))).hom =
            repTensorLadderFDiv hq' n (fun j ↦ ((k - B • simpleRoot i) j).toNat) i A :=
          phiTruncFunctor_map_dotTruncE hq i A (k - B • simpleRoot i) hmid hmidA
        have htrF := toNat_sub_nsmul_simpleRoot hk hmid
        have hmoveE :
            (eqToIso (congrArg (fundTensorObj hq' n) htrF)).inv ≫
              repTensorLadderFDiv hq' n (fun j ↦ ((k - B • simpleRoot i) j).toNat) i A ≫
              (eqToIso (congrArg (fundTensorObj hq' n) (show
                natWeightAddR (fun j ↦ ((k - B • simpleRoot i) j).toNat) i A =
                  natWeightAddR (natWeightSubR (fun j ↦ (k j).toNat) i B) i A by
                    rw [htrF]))).hom =
            repTensorLadderFDiv hq' n (natWeightSubR (fun j ↦ (k j).toNat) i B) i A := by
          generalize htrF = hh
          revert hh; generalize (fun j ↦ ((k - B • simpleRoot i) j).toNat) = w; intro hh
          subst hh; simp
        simp only [Functor.map_comp, map_eqToHom]
        have hcalc :
            ((eqToIso (phiTruncFunctor_obj_eq hq hk)).inv ≫
              (phiTruncFunctor hq m n).map (dotTruncF i B k) ≫
              (eqToIso (phiTruncFunctor_obj_eq hq hmid)).hom ≫
              (eqToIso (congrArg (fundTensorObj hq' n) htrF)).hom) ≫
            ((eqToIso (congrArg (fundTensorObj hq' n) htrF)).inv ≫
              ((eqToIso (phiTruncFunctor_obj_eq hq hmid)).inv ≫
                (phiTruncFunctor hq m n).map (dotTruncE i A (k - B • simpleRoot i)) ≫
                (eqToIso (phiTruncFunctor_obj_eq hq hmidA)).hom ≫
                (eqToIso (congrArg (fundTensorObj hq' n)
                  (toNat_add_nsmul_simpleRoot hmid hmidA))).hom) ≫
              (eqToIso (congrArg (fundTensorObj hq' n) (show
                natWeightAddR (fun j ↦ ((k - B • simpleRoot i) j).toNat) i A =
                  natWeightAddR (natWeightSubR (fun j ↦ (k j).toNat) i B) i A by
                    rw [htrF]))).hom) ≫
            (eqToIso (congrArg (fundTensorObj hq' n)
              (natWeightAddR_subR_eq_swap (fun j ↦ (k j).toNat) i hcond))).hom =
            repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i B ≫
              repTensorLadderFDiv hq' n (natWeightSubR (fun j ↦ (k j).toNat) i B) i A ≫
              (eqToIso (congrArg (fundTensorObj hq' n)
                (natWeightAddR_subR_eq_swap (fun j ↦ (k j).toNat) i hcond))).hom := by
          rw [hF, hE, hmoveE]
        simpa only [Category.assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
          eqToHom_trans, eqToHom_refl, Category.id_comp] using hcalc
      · have hzeroL : dotTruncF (q := (u : K)) (n := n) i B k = 0 :=
          dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hmid _
        have hgt : n < (k ⟨i.1 + 1, by omega⟩).toNat + B := by
          by_contra hle; push Not at hle
          apply hmid; intro j
          have hj := hk j
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot]
          split_ifs with h1 h2
          · rw [show j = ⟨i.1, by omega⟩ from Fin.ext h1]; omega
          · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext h2]; omega
          · omega
        have hzeroR : repTensorLadderEDiv hq' n (fun j ↦ (k j).toNat) i B = 0 :=
          repTensorLadderEDiv_eq_zero_of_gt hq' (fun j ↦ (k j).toNat) i hgt
        rw [hzeroL, hzeroR]
        simp
    · have hnot : ¬ (-(A : ℤ) + (B : ℤ) =
          ((k ⟨i.1, by omega⟩).toNat : ℤ) - ((k ⟨i.1 + 1, by omega⟩).toNat : ℤ) ∧
          B ≤ (k ⟨i.1, by omega⟩).toNat) := fun hc ↦ hBk hc.2
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      have hmid : ¬ IsNBounded n (k - B • simpleRoot i) := by
        intro hbd
        have h1 := (hbd ⟨i.1, by omega⟩).1
        simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
          ↓reduceIte] at h1
        omega
      rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hmid (dotTruncF i B k)]
      simp
  · have hnot : ¬ (-(A : ℤ) + (B : ℤ) =
        ((k ⟨i.1, by omega⟩).toNat : ℤ) - ((k ⟨i.1 + 1, by omega⟩).toNat : ℤ) ∧
        B ≤ (k ⟨i.1, by omega⟩).toNat) := fun hc ↦ hAB (hpair_eq.symm ▸ hc.1)
    rw [dite_eq_right_of_eq_false (eq_false hAB), dite_eq_right_of_eq_false (eq_false hnot)]
    simp

theorem repTensorLadderFDiv_zero_idx {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (k : Fin (m + 2) → ℕ) (r : ℕ) :
    repTensorLadderFDiv hq n k ⟨0, Nat.succ_pos _⟩ r =
      (α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (repLadderF hq n (k 0) (k 1) r ▷
        fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq n (k 0 + r)) (fundObj hq n (k 1 - r))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom := by rfl

theorem repTensorLadderFDiv_succ_idx {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (k : Fin (m + 2) → ℕ) {p : ℕ} (hp : p + 1 < m + 2 - 1) (r : ℕ) :
    repTensorLadderFDiv hq n k ⟨p + 1, hp⟩ r =
      fundObj hq n (k 0) ◁
        repTensorLadderFDiv hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ r := by rfl

theorem repTensorLadderEDiv_zero_idx {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (k : Fin (m + 2) → ℕ) (s : ℕ) :
    repTensorLadderEDiv hq n k ⟨0, Nat.succ_pos _⟩ s =
      (α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (repLadderE hq n (k 0) (k 1) s ▷
        fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq n (k 0 - s)) (fundObj hq n (k 1 + s))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom := by rfl

theorem repTensorLadderEDiv_succ_idx {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) {m : ℕ}
    (k : Fin (m + 2) → ℕ) {p : ℕ} (hp : p + 1 < m + 2 - 1) (s : ℕ) :
    repTensorLadderEDiv hq n k ⟨p + 1, hp⟩ s =
      fundObj hq n (k 0) ◁
        repTensorLadderEDiv hq n (fun j ↦ k j.succ) ⟨p, by omega⟩ s := by rfl

theorem repTensorBraidAdj_zero_idx {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    {m : ℕ} (k : Fin (m + 2) → ℕ) :
    repTensorBraidAdj hq v n k ⟨0, Nat.succ_pos _⟩ =
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).symm ≪≫
      (fundBraid hq v n (k 0) (k 1) ⊗ᵢ
        Iso.refl (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))) ≪≫
      (α_ (fundObj hq.sub_inv_ne_zero n (k 1)) (fundObj hq.sub_inv_ne_zero n (k 0))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))) := by rfl

theorem repTensorBraidAdj_succ_idx {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    {m : ℕ} (k : Fin (m + 2) → ℕ) {p : ℕ} (hp : p + 1 < m + 2 - 1) :
    repTensorBraidAdj hq v n k ⟨p + 1, hp⟩ =
      Iso.refl (fundObj hq.sub_inv_ne_zero n (k 0)) ⊗ᵢ
        repTensorBraidAdj hq v n (fun j ↦ k j.succ) ⟨p, by omega⟩ := by rfl

theorem fundBraidSum_def {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    (n k l : ℕ) :
    fundBraidSum hq v n k l =
      ((-1 : K) ^ ((k : ℤ) + (k : ℤ) * (l : ℤ)) *
        (u : K) ^ (k : ℤ) * (v : K) ^ (-((k : ℤ) * (l : ℤ)))) •
      ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
        if h : -(A : ℤ) + (B : ℤ) = (k : ℤ) - (l : ℤ) ∧ B ≤ k then
          (-(u : K)) ^ (-(B : ℤ)) •
            (repLadderE hq.sub_inv_ne_zero n k l B ≫
              repLadderF hq.sub_inv_ne_zero n (k - B) (l + B) A ≫
              ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                  (show k - B + A = l by omega))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                  (show l + B - A = k by omega))).hom))
        else 0 := by rfl

theorem repTensorBraidSumAdj_zero_idx {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    (n : ℕ) {m : ℕ} (k : Fin (m + 2) → ℕ) :
    repTensorBraidSumAdj hq v n k ⟨0, Nat.succ_pos _⟩ =
      (α_ (fundObj hq.sub_inv_ne_zero n (k 0)) (fundObj hq.sub_inv_ne_zero n (k 1))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (fundBraidSum hq v n (k 0) (k 1) ▷
        fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n (k 1)) (fundObj hq.sub_inv_ne_zero n (k 0))
        (fundTensorObj hq.sub_inv_ne_zero n (fun j : Fin m ↦ k j.succ.succ))).hom := by rfl

theorem repTensorBraidSumAdj_succ_idx {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    (n : ℕ) {m : ℕ} (k : Fin (m + 2) → ℕ) {p : ℕ} (hp : p + 1 < m + 2 - 1) :
    repTensorBraidSumAdj hq v n k ⟨p + 1, hp⟩ =
      fundObj hq.sub_inv_ne_zero n (k 0) ◁
        repTensorBraidSumAdj hq v n (fun j ↦ k j.succ) ⟨p, by omega⟩ := by rfl

end DotPhiBridge

end Papers.arxiv_1210_6437
