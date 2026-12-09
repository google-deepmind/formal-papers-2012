/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Papers.arxiv_1210_6437.BraidingLadderNat
public import Papers.arxiv_1210_6437.MainEquivalence

/-!
# Braided Monoidal Structure on $\mathcal{R}ep(\mathrm{SL}_n)$

This module lifts the Jimbo $R$-matrix braiding `fundTensorBraid` on tensor products of
fundamental $U_q(\mathfrak{sl}_n)$-representations (`BraidingTensor`, `BraidingLadderNat`) to a
full braided monoidal category structure `repSLnBraidedCategory` on
`RepSLn` (`arXiv:1210.6437v4`, §6.2).

## Main Results

- `fundTensorBraid_natural_left`, `fundTensorBraid_natural_right`, `fundTensorBraid_natural`:
  full naturality of `fundTensorBraid` with respect to arbitrary $U_q(\mathfrak{sl}_n)$-module
  homomorphisms between $n$-bounded tensor products of fundamental representations, proved via
  the surjectivity of $\Phi_M^n$ on padded equal-length equal-sum weights (`MainEquivalence`).
- `repSLnBraiding`, `repSLnBraiding_eq_of_iso`, `repSLnBraidedCategory`: the braided monoidal
  category structure on $\mathcal{R}ep(\mathrm{SL}_n)$ for a chosen $n$-th root $v^n = u$.
- `repSLnBraiding_repFundTensor`, `repSLnBraiding_repSLnFund`: explicit formulas on tensor
  products of fundamentals and single fundamental objects.
-/

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open TauCeti PaperLib.DrinfeldJimbo.TypeA

public noncomputable section

namespace Papers.arxiv_1210_6437

/-! ### 1. Polymorphic coherence helpers -/

private theorem eqToIso_congrArg_inv {C : Type*} [Category* C] {α : Type*} (f : α → C)
    {x y : α} (h : x = y) :
    (eqToIso (congrArg f h)).inv = (eqToIso (congrArg f h.symm)).hom := by
  subst h; rfl

section MonoidalRepCatHelpers

variable {C : Type*} [Category* C] [MonoidalCategory C]

private theorem monoidal_repSLnFund_braid {A B : C} (b : A ⊗ B ⟶ B ⊗ A) :
    ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫
      ((α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
        (A ◁ ((λ_ (B ⊗ 𝟙_ C)).hom ≫ (ρ_ (B ⊗ 𝟙_ C)).inv)) ≫
        (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).inv ≫
        (((α_ A B (𝟙_ C)).inv ≫ (b ▷ 𝟙_ C) ≫ (α_ B A (𝟙_ C)).hom ≫
          (B ◁ ((ρ_ A).hom ≫ (λ_ A).inv)) ≫ (α_ B (𝟙_ C) A).inv) ▷ 𝟙_ C) ≫
        (α_ (B ⊗ 𝟙_ C) A (𝟙_ C)).hom) ≫
      ((ρ_ B).hom ⊗ₘ (ρ_ A).hom) = b := by
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  have hL : ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫ (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
      (A ◁ (λ_ (B ⊗ 𝟙_ C)).hom) ≫ (A ◁ (ρ_ (B ⊗ 𝟙_ C)).inv) ≫
      (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).inv ≫ ((α_ A B (𝟙_ C)).inv ▷ 𝟙_ C) =
      (ρ_ (A ⊗ B)).inv ≫ (ρ_ ((A ⊗ B) ⊗ 𝟙_ C)).inv := by
    monoidal_coherence
  have hR : ((α_ B A (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((B ◁ (ρ_ A).hom) ▷ 𝟙_ C) ≫
      ((B ◁ (λ_ A).inv) ▷ 𝟙_ C) ≫ ((α_ B (𝟙_ C) A).inv ▷ 𝟙_ C) ≫
      (α_ (B ⊗ 𝟙_ C) A (𝟙_ C)).hom ≫ ((ρ_ B).hom ⊗ₘ (ρ_ A).hom) =
      (ρ_ ((B ⊗ A) ⊗ 𝟙_ C)).hom ≫ (ρ_ (B ⊗ A)).hom := by
    monoidal_coherence
  calc _ = (((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫ (α_ A (𝟙_ C) (B ⊗ 𝟙_ C)).hom ≫
            (A ◁ (λ_ (B ⊗ 𝟙_ C)).hom) ≫ (A ◁ (ρ_ (B ⊗ 𝟙_ C)).inv) ≫
            (α_ A (B ⊗ 𝟙_ C) (𝟙_ C)).inv ≫ ((α_ A B (𝟙_ C)).inv ▷ 𝟙_ C)) ≫
          ((b ▷ 𝟙_ C) ▷ 𝟙_ C) ≫
          (((α_ B A (𝟙_ C)).hom ▷ 𝟙_ C) ≫ ((B ◁ (ρ_ A).hom) ▷ 𝟙_ C) ≫
            ((B ◁ (λ_ A).inv) ▷ 𝟙_ C) ≫ ((α_ B (𝟙_ C) A).inv ▷ 𝟙_ C) ≫
            (α_ (B ⊗ 𝟙_ C) A (𝟙_ C)).hom ≫ ((ρ_ B).hom ⊗ₘ (ρ_ A).hom)) := by
        simp only [Category.assoc]
    _ = (ρ_ (A ⊗ B)).inv ≫ (ρ_ ((A ⊗ B) ⊗ 𝟙_ C)).inv ≫ ((b ▷ 𝟙_ C) ▷ 𝟙_ C) ≫
          (ρ_ ((B ⊗ A) ⊗ 𝟙_ C)).hom ≫ (ρ_ (B ⊗ A)).hom := by
        rw [hL, hR]; simp only [Category.assoc]
    _ = b := by
        rw [rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc,
          rightUnitor_naturality, Iso.inv_hom_id_assoc]

end MonoidalRepCatHelpers

/-! ### 2. Naturality of `fundTensorBraidRight` and `fundTensorBraidOne` with $\Phi_m^n$ -/

section PhiBraidNaturality

variable {K : Type u} [Field K]

private theorem repZeroObj_elem_eq_zero {q : K} {n : ℕ} (a : repZeroObj q n) : a = 0 :=
  congrArg (fun φ : repZeroObj q n ⟶ repZeroObj q n ↦ φ.hom.hom a)
    (repZeroObj_hom_eq_zero_left (𝟙 (repZeroObj q n)))

private theorem repZeroObj_tensor_eq_zero_left {q : K} {n : ℕ}
    {X Y : FiniteHopfModuleCat K (UqSl K q n)} (f : repZeroObj q n ⊗ X ⟶ Y) : f = 0 := by
  apply FiniteHopfModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_
  have hz : z = 0 := by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n) (repZeroObj q n) X
    apply e.injective; rw [map_zero]
    induction e z using TensorProduct.inductionOn with
    | tmul a b => rw [repZeroObj_elem_eq_zero a, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hz, map_zero, map_zero]

private theorem repZeroObj_tensor_eq_zero_right {q : K} {n : ℕ}
    {X Y : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⊗ repZeroObj q n ⟶ Y) : f = 0 := by
  apply FiniteHopfModuleCat.hom_ext; refine LinearMap.ext fun z ↦ ?_
  have hz : z = 0 := by
    let e := BialgebraModule.tensorEquiv K (UqSl K q n) X (repZeroObj q n)
    apply e.injective; rw [map_zero]
    induction e z using TensorProduct.inductionOn with
    | tmul a b => rw [repZeroObj_elem_eq_zero b, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hz, map_zero, map_zero]

private theorem phiTruncObj_of_isNBounded {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} {X : DotUqGlTrunc K (u : K) m n} (hw : IsNBounded n (dotTruncWeight X)) :
    (phiTruncFunctor hq m n).obj X =
      fundTensorObj hq.sub_inv_ne_zero n (fun j ↦ (dotTruncWeight X j).toNat) :=
  phiObj_of_isNBounded hq.sub_inv_ne_zero hw

private theorem phiTruncObj_of_not_isNBounded {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} {X : DotUqGlTrunc K (u : K) m n} (hw : ¬ IsNBounded n (dotTruncWeight X)) :
    (phiTruncFunctor hq m n).obj X = repZeroObj (u : K) n :=
  phiObj_of_not_isNBounded hq.sub_inv_ne_zero hw

private theorem phiTruncObj_of_weight {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} {w : GlWeight m} (hw : IsNBounded n w) :
    (phiTruncFunctor hq m n).obj
      ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w)) =
      fundTensorObj hq.sub_inv_ne_zero n (fun j ↦ (w j).toNat) :=
  phiObj_of_isNBounded hq.sub_inv_ne_zero hw

private theorem phiTruncObj_of_natWeight {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} {k : Fin m → ℕ} (hk : ∀ i, k i ≤ n) :
    (phiTruncFunctor hq m n).obj
      ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight k))) =
      fundTensorObj hq.sub_inv_ne_zero n k :=
  phiObj_of_isNBounded hq.sub_inv_ne_zero (isNBounded_natToGlWeight hk)

private def phiBraidRight {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} (c : ℕ) (X : DotUqGlTrunc K (u : K) m n) :
    (phiTruncFunctor hq m n).obj X ⊗ fundObj hq.sub_inv_ne_zero n c ≅
      fundObj hq.sub_inv_ne_zero n c ⊗ (phiTruncFunctor hq m n).obj X :=
  if hw : IsNBounded n (dotTruncWeight X) then
    ((eqToIso (phiTruncObj_of_isNBounded hq hw)) ⊗ᵢ Iso.refl _) ≪≫
    fundTensorBraidRight hq v n (fun j ↦ (dotTruncWeight X j).toNat) c ≪≫
    (Iso.refl _ ⊗ᵢ (eqToIso (phiTruncObj_of_isNBounded hq hw)).symm)
  else
    let e := eqToIso (phiTruncObj_of_not_isNBounded hq hw)
    { hom := 0
      inv := 0
      hom_inv_id := by
        have h1 : (e.inv ▷ fundObj hq.sub_inv_ne_zero n c) ≫
            (0 : (phiTruncFunctor hq m n).obj X ⊗ fundObj hq.sub_inv_ne_zero n c ⟶ _) =
            (e.inv ▷ fundObj hq.sub_inv_ne_zero n c) ≫ 𝟙 _ :=
          (repZeroObj_tensor_eq_zero_left _).trans (repZeroObj_tensor_eq_zero_left _).symm
        have h2 := congrArg ((e.hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫ ·) h1
        simpa [← comp_whiskerRight_assoc, Iso.hom_inv_id] using h2
      inv_hom_id := by
        have h1 : (fundObj hq.sub_inv_ne_zero n c ◁ e.inv) ≫
            (0 : fundObj hq.sub_inv_ne_zero n c ⊗ (phiTruncFunctor hq m n).obj X ⟶ _) =
            (fundObj hq.sub_inv_ne_zero n c ◁ e.inv) ≫ 𝟙 _ :=
          (repZeroObj_tensor_eq_zero_right _).trans (repZeroObj_tensor_eq_zero_right _).symm
        have h2 := congrArg ((fundObj hq.sub_inv_ne_zero n c ◁ e.hom) ≫ ·) h1
        simpa [← whiskerLeft_comp_assoc, Iso.hom_inv_id] using h2 }

private def phiBraidOne {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} (c : ℕ) (X : DotUqGlTrunc K (u : K) m n) :
    fundObj hq.sub_inv_ne_zero n c ⊗ (phiTruncFunctor hq m n).obj X ≅
      (phiTruncFunctor hq m n).obj X ⊗ fundObj hq.sub_inv_ne_zero n c :=
  if hw : IsNBounded n (dotTruncWeight X) then
    (Iso.refl _ ⊗ᵢ (eqToIso (phiTruncObj_of_isNBounded hq hw))) ≪≫
    fundTensorBraidOne hq v n c (fun j ↦ (dotTruncWeight X j).toNat) ≪≫
    ((eqToIso (phiTruncObj_of_isNBounded hq hw)).symm ⊗ᵢ Iso.refl _)
  else
    let e := eqToIso (phiTruncObj_of_not_isNBounded hq hw)
    { hom := 0
      inv := 0
      hom_inv_id := by
        have h1 : (fundObj hq.sub_inv_ne_zero n c ◁ e.inv) ≫
            (0 : fundObj hq.sub_inv_ne_zero n c ⊗ (phiTruncFunctor hq m n).obj X ⟶ _) =
            (fundObj hq.sub_inv_ne_zero n c ◁ e.inv) ≫ 𝟙 _ :=
          (repZeroObj_tensor_eq_zero_right _).trans (repZeroObj_tensor_eq_zero_right _).symm
        have h2 := congrArg ((fundObj hq.sub_inv_ne_zero n c ◁ e.hom) ≫ ·) h1
        simpa [← whiskerLeft_comp_assoc, Iso.hom_inv_id] using h2
      inv_hom_id := by
        have h1 : (e.inv ▷ fundObj hq.sub_inv_ne_zero n c) ≫
            (0 : (phiTruncFunctor hq m n).obj X ⊗ fundObj hq.sub_inv_ne_zero n c ⟶ _) =
            (e.inv ▷ fundObj hq.sub_inv_ne_zero n c) ≫ 𝟙 _ :=
          (repZeroObj_tensor_eq_zero_left _).trans (repZeroObj_tensor_eq_zero_left _).symm
        have h2 := congrArg ((e.hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫ ·) h1
        simpa [← comp_whiskerRight_assoc, Iso.hom_inv_id] using h2 }

private theorem phiBraidRight_of_weight {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {w : GlWeight m} (hw : IsNBounded n w) :
    (phiBraidRight hq v c
        ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w))).hom =
      ((eqToIso (phiTruncObj_of_weight hq hw)).hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (fundTensorBraidRight hq v n (fun j ↦ (w j).toNat) c).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁ (eqToIso (phiTruncObj_of_weight hq hw)).inv) := by
  have hw' : IsNBounded n (dotTruncWeight
      ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w))) := hw
  dsimp only [phiBraidRight]
  rw [dite_eq_left_of_eq_true (eq_true hw')]
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, tensorHom_id, id_tensorHom]
  rfl

private theorem phiBraidOne_of_weight {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {w : GlWeight m} (hw : IsNBounded n w) :
    (phiBraidOne hq v c
        ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w))).hom =
      (fundObj hq.sub_inv_ne_zero n c ◁ (eqToIso (phiTruncObj_of_weight hq hw)).hom) ≫
      (fundTensorBraidOne hq v n c (fun j ↦ (w j).toNat)).hom ≫
      ((eqToIso (phiTruncObj_of_weight hq hw)).inv ▷ fundObj hq.sub_inv_ne_zero n c) := by
  have hw' : IsNBounded n (dotTruncWeight
      ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w))) := hw
  dsimp only [phiBraidOne]
  rw [dite_eq_left_of_eq_true (eq_true hw')]
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, tensorHom_id, id_tensorHom]
  rfl

private theorem phiBraidRight_of_natWeight {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {k : Fin m → ℕ} (hk : ∀ i, k i ≤ n) :
    (phiBraidRight hq v c
        ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight k)))).hom =
      ((eqToIso (phiTruncObj_of_natWeight hq hk)).hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (fundTensorBraidRight hq v n k c).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁ (eqToIso (phiTruncObj_of_natWeight hq hk)).inv) :=
  phiBraidRight_of_weight hq v (isNBounded_natToGlWeight hk)

private theorem phiBraidOne_of_natWeight {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {k : Fin m → ℕ} (hk : ∀ i, k i ≤ n) :
    (phiBraidOne hq v c
        ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight k)))).hom =
      (fundObj hq.sub_inv_ne_zero n c ◁ (eqToIso (phiTruncObj_of_natWeight hq hk)).hom) ≫
      (fundTensorBraidOne hq v n c k).hom ≫
      ((eqToIso (phiTruncObj_of_natWeight hq hk)).inv ▷ fundObj hq.sub_inv_ne_zero n c) :=
  phiBraidOne_of_weight hq v (isNBounded_natToGlWeight hk)

private theorem qBinom_succ_ne_zero {q : K} (hq : IsGenericQuantumParameter q) (r : ℕ) :
    qBinom q ((r + 1 : ℕ) : ℤ) r ≠ 0 := by
  have hsym : quantumBinomial q (r + 1) r = quantumBinomial q (r + 1) 1 := by
    simpa using (quantumBinomial_symm (q := q) (show 1 ≤ r + 1 by omega))
  rw [qBinom_natCast hq (r + 1) r, hsym, ← qBinom_natCast hq (r + 1) 1,
    qBinom_one_right hq.sub_inv_ne_zero]
  exact quantumInteger_ne_zero hq (by omega)

private theorem dotUqGl_eDiv_zero {q : K} {m : ℕ} (i : Fin (m - 1)) (w : GlWeight m) :
    DotUqGl.eDiv (K := K) (q := q) i 0 w ≫
      eqToHom (congrArg (DotUqGl.obj (K := K) (q := q)) (by simp)) =
      𝟙 (DotUqGl.obj w) := by
  have h := toLinearQuot_map_eq_zero (K := K) (DotRelPred.eDiv_zero (K := K) (q := q) i w)
  rw [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id, sub_eq_zero,
    eqToHom_map] at h
  exact h

private theorem dotUqGl_fDiv_zero {q : K} {m : ℕ} (i : Fin (m - 1)) (w : GlWeight m) :
    DotUqGl.fDiv (K := K) (q := q) i 0 w ≫
      eqToHom (congrArg (DotUqGl.obj (K := K) (q := q)) (by simp)) =
      𝟙 (DotUqGl.obj w) := by
  have h := toLinearQuot_map_eq_zero (K := K) (DotRelPred.fDiv_zero (K := K) (q := q) i w)
  rw [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id, sub_eq_zero,
    eqToHom_map] at h
  exact h

private theorem dotUqGl_eDiv_succ {q : K} {m : ℕ} (i : Fin (m - 1)) (r : ℕ) (w : GlWeight m) :
    DotUqGl.eDiv (K := K) (q := q) i r w ≫
      DotUqGl.eDiv (K := K) (q := q) i 1 (w + r • simpleRoot i) =
      qBinom q ((r + 1 : ℕ) : ℤ) r •
        (DotUqGl.eDiv (K := K) (q := q) i (r + 1) w ≫
          eqToHom (congrArg (DotUqGl.obj (K := K) (q := q)) (by rw [add_nsmul]; abel))) := by
  have h := toLinearQuot_map_eq_zero (K := K) (DotRelPred.rel_div_E (K := K) (q := q) i r 1 w)
  rw [Functor.map_sub, Functor.map_comp, Functor.map_smul, Functor.map_comp, sub_eq_zero,
    eqToHom_map] at h
  exact h

private theorem dotUqGl_fDiv_succ {q : K} {m : ℕ} (i : Fin (m - 1)) (r : ℕ) (w : GlWeight m) :
    DotUqGl.fDiv (K := K) (q := q) i r w ≫
      DotUqGl.fDiv (K := K) (q := q) i 1 (w - r • simpleRoot i) =
      qBinom q ((r + 1 : ℕ) : ℤ) r •
        (DotUqGl.fDiv (K := K) (q := q) i (r + 1) w ≫
          eqToHom (congrArg (DotUqGl.obj (K := K) (q := q)) (by rw [add_nsmul]; abel))) := by
  have h := toLinearQuot_map_eq_zero (K := K) (DotRelPred.rel_div_F (K := K) (q := q) i r 1 w)
  rw [Functor.map_sub, Functor.map_comp, Functor.map_smul, Functor.map_comp, sub_eq_zero,
    eqToHom_map] at h
  exact h

private theorem phiBraidRight_natural_eqToHom {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {X Y : DotUqGlTrunc K (u : K) m n} (h : X = Y) :
    ((phiTruncFunctor hq m n).map (eqToHom h) ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (phiBraidRight hq v c Y).hom =
    (phiBraidRight hq v c X).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map (eqToHom h)) := by
  subst h; simp

private theorem phiBraidOne_natural_eqToHom {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {X Y : DotUqGlTrunc K (u : K) m n} (h : X = Y) :
    (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map (eqToHom h)) ≫
      (phiBraidOne hq v c Y).hom =
    (phiBraidOne hq v c X).hom ≫
      ((phiTruncFunctor hq m n).map (eqToHom h) ▷ fundObj hq.sub_inv_ne_zero n c) := by
  subst h; simp

private theorem one_le_toNat_succ_of_add_simpleRoot {m n : ℕ} {w : GlWeight m} {p : Fin (m - 1)}
    (hw1 : IsNBounded n w) (hw2 : IsNBounded n (w + 1 • simpleRoot p)) :
    1 ≤ (w ⟨p.val + 1, by omega⟩).toNat := by
  have h1 := (hw1 ⟨p.val + 1, by omega⟩).left
  have h2 := (hw2 ⟨p.val + 1, by omega⟩).left
  have hp2 := p.isLt
  simp only [Pi.add_apply, one_smul, simpleRoot] at h2
  split_ifs at h2 <;> omega

private theorem one_le_toNat_of_sub_simpleRoot {m n : ℕ} {w : GlWeight m} {p : Fin (m - 1)}
    (hw1 : IsNBounded n w) (hw2 : IsNBounded n (w - 1 • simpleRoot p)) :
    1 ≤ (w ⟨p.val, by omega⟩).toNat := by
  have h1 := (hw1 ⟨p.val, by omega⟩).left
  have h2 := (hw2 ⟨p.val, by omega⟩).left
  have hp2 := p.isLt
  simp only [Pi.sub_apply, one_smul, simpleRoot] at h2
  split_ifs at h2 <;> omega

private theorem phiTruncMap_eq_zero_of_not_isNBounded {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m n : ℕ}
    {X Y : DotUqGlTrunc K (u : K) m n} (f : X ⟶ Y)
    (h : ¬ (IsNBounded n (dotTruncWeight X) ∧ IsNBounded n (dotTruncWeight Y))) :
    (phiTruncFunctor hq m n).map f = 0 := by
  by_cases hx : IsNBounded n (dotTruncWeight X)
  · have hy : ¬ IsNBounded n (dotTruncWeight Y) := fun h2 ↦ h ⟨hx, h2⟩
    have hobj := phiTruncObj_of_not_isNBounded hq hy
    have hz : (phiTruncFunctor hq m n).map f ≫ (eqToIso hobj).hom = 0 :=
      repZeroObj_hom_eq_zero_right _
    have hz' := congrArg (· ≫ (eqToIso hobj).inv) hz
    simpa [Category.assoc] using hz'
  · have hobj := phiTruncObj_of_not_isNBounded hq hx
    have hz : (eqToIso hobj).inv ≫ (phiTruncFunctor hq m n).map f = 0 :=
      repZeroObj_hom_eq_zero_left _
    have hz' := congrArg ((eqToIso hobj).hom ≫ ·) hz
    simpa [Category.assoc] using hz'

private theorem phiTruncFunctor_map_eDiv_one_eq {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (w : GlWeight m) (p : Fin (m - 1))
    (hw1 : IsNBounded n w) (hw2 : IsNBounded n (w + 1 • simpleRoot p)) :
    let hq' := hq.sub_inv_ne_zero
    (phiTruncFunctor hq m n).map
        ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 w)) =
      (eqToIso (phiTruncObj_of_weight hq hw1)).hom ≫
      repTensorLadderF hq' n (fun j ↦ (w j).toNat) p ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_simpleRoot hw1 hw2))).inv ≫
      (eqToIso (phiTruncObj_of_weight hq hw2)).inv := by
  intro hq'
  have hmap : (eqToIso (phiTruncObj_of_weight hq hw1)).inv ≫
      (phiTruncFunctor hq m n).map
        ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 w)) ≫
      (eqToIso (phiTruncObj_of_weight hq hw2)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_simpleRoot hw1 hw2))).hom =
      repTensorLadderF hq' n (fun j ↦ (w j).toNat) p :=
    phiTruncFunctor_map_eDiv_one hq w p hw1 hw2
  have h' := congrArg (fun g ↦ (eqToIso (phiTruncObj_of_weight hq hw1)).hom ≫ g ≫
    (eqToIso (congrArg (fundTensorObj hq' n) (toNat_add_simpleRoot hw1 hw2))).inv ≫
    (eqToIso (phiTruncObj_of_weight hq hw2)).inv) hmap
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h'

private theorem phiTruncFunctor_map_fDiv_one_eq {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    {m n : ℕ} (w : GlWeight m) (p : Fin (m - 1))
    (hw1 : IsNBounded n w) (hw2 : IsNBounded n (w - 1 • simpleRoot p)) :
    let hq' := hq.sub_inv_ne_zero
    (phiTruncFunctor hq m n).map
        ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 w)) =
      (eqToIso (phiTruncObj_of_weight hq hw1)).hom ≫
      repTensorLadderE hq' n (fun j ↦ (w j).toNat) p ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_simpleRoot hw1 hw2))).inv ≫
      (eqToIso (phiTruncObj_of_weight hq hw2)).inv := by
  intro hq'
  have hmap : (eqToIso (phiTruncObj_of_weight hq hw1)).inv ≫
      (phiTruncFunctor hq m n).map
        ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 w)) ≫
      (eqToIso (phiTruncObj_of_weight hq hw2)).hom ≫
      (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_simpleRoot hw1 hw2))).hom =
      repTensorLadderE hq' n (fun j ↦ (w j).toNat) p :=
    phiTruncFunctor_map_fDiv_one hq w p hw1 hw2
  have h' := congrArg (fun g ↦ (eqToIso (phiTruncObj_of_weight hq hw1)).hom ≫ g ≫
    (eqToIso (congrArg (fundTensorObj hq' n) (toNat_sub_simpleRoot hw1 hw2))).inv ≫
    (eqToIso (phiTruncObj_of_weight hq hw2)).inv) hmap
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h'

private theorem phiBraidRight_natural_eDiv_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} (p : Fin (m - 1)) (w : GlWeight m) :
    let X := (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w)
    let Y := (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (w + 1 • simpleRoot p))
    let f : X ⟶ Y := (toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 w)
    ((phiTruncFunctor hq m n).map f ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (phiBraidRight hq v c Y).hom =
      (phiBraidRight hq v c X).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f) := by
  intro X Y f
  have hq' := hq.sub_inv_ne_zero
  by_cases h1 : IsNBounded n w ∧ IsNBounded n (w + 1 • simpleRoot p)
  · rcases h1 with ⟨hw1, hw2⟩
    rw [phiTruncFunctor_map_eDiv_one_eq hq w p hw1 hw2,
      phiBraidRight_of_weight hq v hw2, phiBraidRight_of_weight hq v hw1]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← comp_whiskerRight_assoc (f := (eqToIso (phiTruncObj_of_weight hq hw2)).inv)
        (g := (eqToIso (phiTruncObj_of_weight hq hw2)).hom),
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    rw [eqToIso_congrArg_inv (fundTensorObj hq' n) (toNat_add_simpleRoot hw1 hw2),
      reassoc_of% (fundTensorBraidRight_natural_eqToIso hq v (toNat_add_simpleRoot hw1 hw2).symm c)]
    rw [← Category.assoc (repTensorLadderF hq' n _ p ▷ _),
      fundTensorBraidRight_natural_repTensorLadderF hq v _ p
        (one_le_toNat_succ_of_add_simpleRoot hw1 hw2) c,
      Category.assoc]
    rw [← whiskerLeft_comp_assoc (f := (eqToIso (phiTruncObj_of_weight hq hw1)).inv),
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  · rw [phiTruncMap_eq_zero_of_not_isNBounded hq f h1]
    simp [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero]

private theorem phiBraidRight_natural_fDiv_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} (p : Fin (m - 1)) (w : GlWeight m) :
    let X := (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w)
    let Y := (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (w - 1 • simpleRoot p))
    let f : X ⟶ Y := (toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 w)
    ((phiTruncFunctor hq m n).map f ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (phiBraidRight hq v c Y).hom =
      (phiBraidRight hq v c X).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f) := by
  intro X Y f
  have hq' := hq.sub_inv_ne_zero
  by_cases h1 : IsNBounded n w ∧ IsNBounded n (w - 1 • simpleRoot p)
  · rcases h1 with ⟨hw1, hw2⟩
    rw [phiTruncFunctor_map_fDiv_one_eq hq w p hw1 hw2,
      phiBraidRight_of_weight hq v hw2, phiBraidRight_of_weight hq v hw1]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← comp_whiskerRight_assoc (f := (eqToIso (phiTruncObj_of_weight hq hw2)).inv)
        (g := (eqToIso (phiTruncObj_of_weight hq hw2)).hom),
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    rw [eqToIso_congrArg_inv (fundTensorObj hq' n) (toNat_sub_simpleRoot hw1 hw2),
      reassoc_of% (fundTensorBraidRight_natural_eqToIso hq v (toNat_sub_simpleRoot hw1 hw2).symm c)]
    rw [← Category.assoc (repTensorLadderE hq' n _ p ▷ _),
      fundTensorBraidRight_natural_repTensorLadderE hq v _ p
        (one_le_toNat_of_sub_simpleRoot hw1 hw2) c,
      Category.assoc]
    rw [← whiskerLeft_comp_assoc (f := (eqToIso (phiTruncObj_of_weight hq hw1)).inv),
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  · rw [phiTruncMap_eq_zero_of_not_isNBounded hq f h1]
    simp [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero]

private theorem phiBraidOne_natural_eDiv_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} (p : Fin (m - 1)) (w : GlWeight m) :
    let X := (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w)
    let Y := (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (w + 1 • simpleRoot p))
    let f : X ⟶ Y := (toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 1 w)
    (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f) ≫
        (phiBraidOne hq v c Y).hom =
      (phiBraidOne hq v c X).hom ≫
        ((phiTruncFunctor hq m n).map f ▷ fundObj hq.sub_inv_ne_zero n c) := by
  intro X Y f
  have hq' := hq.sub_inv_ne_zero
  by_cases h1 : IsNBounded n w ∧ IsNBounded n (w + 1 • simpleRoot p)
  · rcases h1 with ⟨hw1, hw2⟩
    rw [phiTruncFunctor_map_eDiv_one_eq hq w p hw1 hw2,
      phiBraidOne_of_weight hq v hw2, phiBraidOne_of_weight hq v hw1]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc (f := (eqToIso (phiTruncObj_of_weight hq hw2)).inv)
        (g := (eqToIso (phiTruncObj_of_weight hq hw2)).hom),
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    rw [eqToIso_congrArg_inv (fundTensorObj hq' n) (toNat_add_simpleRoot hw1 hw2),
      reassoc_of% (fundTensorBraidOne_natural_eqToIso hq v c (toNat_add_simpleRoot hw1 hw2).symm)]
    rw [← Category.assoc (_ ◁ repTensorLadderF hq' n _ p),
      fundTensorBraidOne_natural_repTensorLadderF hq v c _ p
        (one_le_toNat_succ_of_add_simpleRoot hw1 hw2),
      Category.assoc]
    rw [← comp_whiskerRight_assoc (f := (eqToIso (phiTruncObj_of_weight hq hw1)).inv),
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  · rw [phiTruncMap_eq_zero_of_not_isNBounded hq f h1]
    simp [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero]

private theorem phiBraidOne_natural_fDiv_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} (p : Fin (m - 1)) (w : GlWeight m) :
    let X := (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w)
    let Y := (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (w - 1 • simpleRoot p))
    let f : X ⟶ Y := (toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 1 w)
    (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f) ≫
        (phiBraidOne hq v c Y).hom =
      (phiBraidOne hq v c X).hom ≫
        ((phiTruncFunctor hq m n).map f ▷ fundObj hq.sub_inv_ne_zero n c) := by
  intro X Y f
  have hq' := hq.sub_inv_ne_zero
  by_cases h1 : IsNBounded n w ∧ IsNBounded n (w - 1 • simpleRoot p)
  · rcases h1 with ⟨hw1, hw2⟩
    rw [phiTruncFunctor_map_fDiv_one_eq hq w p hw1 hw2,
      phiBraidOne_of_weight hq v hw2, phiBraidOne_of_weight hq v hw1]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc (f := (eqToIso (phiTruncObj_of_weight hq hw2)).inv)
        (g := (eqToIso (phiTruncObj_of_weight hq hw2)).hom),
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    rw [eqToIso_congrArg_inv (fundTensorObj hq' n) (toNat_sub_simpleRoot hw1 hw2),
      reassoc_of% (fundTensorBraidOne_natural_eqToIso hq v c (toNat_sub_simpleRoot hw1 hw2).symm)]
    rw [← Category.assoc (_ ◁ repTensorLadderE hq' n _ p),
      fundTensorBraidOne_natural_repTensorLadderE hq v c _ p
        (one_le_toNat_of_sub_simpleRoot hw1 hw2),
      Category.assoc]
    rw [← comp_whiskerRight_assoc (f := (eqToIso (phiTruncObj_of_weight hq hw1)).inv),
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  · rw [phiTruncMap_eq_zero_of_not_isNBounded hq f h1]
    simp [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero]

private theorem phiBraidRight_natural_of_step {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {X Y Z W : DotUqGlTrunc K (u : K) m n}
    (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) (f₃ : X ⟶ W) (hZW : Z = W) (s : K) (hs : s ≠ 0)
    (hrel : f₁ ≫ f₂ = s • (f₃ ≫ eqToHom hZW.symm))
    (hf₁ : ((phiTruncFunctor hq m n).map f₁ ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (phiBraidRight hq v c Y).hom =
      (phiBraidRight hq v c X).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f₁))
    (hf₂ : ((phiTruncFunctor hq m n).map f₂ ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (phiBraidRight hq v c Z).hom =
      (phiBraidRight hq v c Y).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f₂)) :
    ((phiTruncFunctor hq m n).map f₃ ▷ fundObj hq.sub_inv_ne_zero n c) ≫
        (phiBraidRight hq v c W).hom =
      (phiBraidRight hq v c X).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f₃) := by
  have hcomp : (((phiTruncFunctor hq m n).map (f₁ ≫ f₂)) ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (phiBraidRight hq v c Z).hom =
    (phiBraidRight hq v c X).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map (f₁ ≫ f₂)) := by
    rw [Functor.map_comp, comp_whiskerRight, Category.assoc, hf₂, ← Category.assoc, hf₁,
      Category.assoc, ← whiskerLeft_comp]
  rw [hrel, Functor.map_smul, Functor.map_comp, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul] at hcomp
  have hcancel := congrArg (s⁻¹ • ·) hcomp
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul] at hcancel
  rw [comp_whiskerRight, Category.assoc, phiBraidRight_natural_eqToHom hq v hZW.symm,
    ← Category.assoc, whiskerLeft_comp, ← Category.assoc] at hcancel
  have hfinal := congrArg (· ≫ (fundObj hq.sub_inv_ne_zero n c ◁
    (phiTruncFunctor hq m n).map (eqToHom hZW))) hcancel
  simpa only [Category.assoc, ← whiskerLeft_comp, ← Functor.map_comp, eqToHom_trans,
    eqToHom_refl, CategoryTheory.Functor.map_id, whiskerLeft_id, Category.comp_id] using hfinal

private theorem phiBraidOne_natural_of_step {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {X Y Z W : DotUqGlTrunc K (u : K) m n}
    (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z) (f₃ : X ⟶ W) (hZW : Z = W) (s : K) (hs : s ≠ 0)
    (hrel : f₁ ≫ f₂ = s • (f₃ ≫ eqToHom hZW.symm))
    (hf₁ : (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f₁) ≫
        (phiBraidOne hq v c Y).hom =
      (phiBraidOne hq v c X).hom ≫
        ((phiTruncFunctor hq m n).map f₁ ▷ fundObj hq.sub_inv_ne_zero n c))
    (hf₂ : (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f₂) ≫
        (phiBraidOne hq v c Z).hom =
      (phiBraidOne hq v c Y).hom ≫
        ((phiTruncFunctor hq m n).map f₂ ▷ fundObj hq.sub_inv_ne_zero n c)) :
    (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map f₃) ≫
        (phiBraidOne hq v c W).hom =
      (phiBraidOne hq v c X).hom ≫
        ((phiTruncFunctor hq m n).map f₃ ▷ fundObj hq.sub_inv_ne_zero n c) := by
  have hcomp : (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map (f₁ ≫ f₂)) ≫
      (phiBraidOne hq v c Z).hom =
    (phiBraidOne hq v c X).hom ≫
      ((phiTruncFunctor hq m n).map (f₁ ≫ f₂) ▷ fundObj hq.sub_inv_ne_zero n c) := by
    rw [Functor.map_comp, whiskerLeft_comp, Category.assoc, hf₂, ← Category.assoc, hf₁,
      Category.assoc, ← comp_whiskerRight]
  rw [hrel, Functor.map_smul, Functor.map_comp, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul] at hcomp
  have hcancel := congrArg (s⁻¹ • ·) hcomp
  simp only [smul_smul, inv_mul_cancel₀ hs, one_smul] at hcancel
  rw [whiskerLeft_comp, Category.assoc, phiBraidOne_natural_eqToHom hq v hZW.symm,
    ← Category.assoc, comp_whiskerRight, ← Category.assoc] at hcancel
  have hfinal := congrArg (· ≫ ((phiTruncFunctor hq m n).map (eqToHom hZW) ▷
    fundObj hq.sub_inv_ne_zero n c)) hcancel
  simpa only [Category.assoc, ← comp_whiskerRight, ← Functor.map_comp, eqToHom_trans,
    eqToHom_refl, CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id] using hfinal

private theorem phiBraidRight_natural_eDiv {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} (p : Fin (m - 1)) :
    ∀ (r : ℕ) (w : GlWeight m),
      ((phiTruncFunctor hq m n).map
          ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p r w)) ▷
          fundObj hq.sub_inv_ne_zero n c) ≫
        (phiBraidRight hq v c ((toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w + r • simpleRoot p)))).hom =
      (phiBraidRight hq v c
          ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w))).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁
          (phiTruncFunctor hq m n).map
            ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p r w)))
  | 0, w => by
    have hX : (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (w + 0 • simpleRoot p)) =
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w) := by simp
    have h0 : (toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 0 w) =
        eqToHom hX.symm := by
      have h := congrArg (toDotSubQuot K (u : K) m (IsNBounded n)).map
        (dotUqGl_eDiv_zero (K := K) (q := (u : K)) p w)
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, eqToHom_map] at h
      simpa [Category.assoc] using congrArg (· ≫ eqToHom hX.symm) h
    rw [h0]; exact phiBraidRight_natural_eqToHom hq v hX.symm
  | r + 1, w => by
    have heq_w : w + r • simpleRoot p + 1 • simpleRoot p = w + (r + 1) • simpleRoot p := by
      rw [add_nsmul]; abel
    have hX : (toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w + r • simpleRoot p + 1 • simpleRoot p)) =
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w + (r + 1) • simpleRoot p)) := congrArg _ (congrArg _ heq_w)
    refine phiBraidRight_natural_of_step hq v _ _ _ hX _ (qBinom_succ_ne_zero hq r) ?_
      (phiBraidRight_natural_eDiv hq v p r w)
      (phiBraidRight_natural_eDiv_one hq v p (w + r • simpleRoot p))
    have h := congrArg (toDotSubQuot K (u : K) m (IsNBounded n)).map
      (dotUqGl_eDiv_succ (K := K) (q := (u : K)) p r w)
    rw [Functor.map_comp, Functor.map_smul, Functor.map_comp, eqToHom_map] at h
    exact h

private theorem phiBraidRight_natural_fDiv {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} (p : Fin (m - 1)) :
    ∀ (r : ℕ) (w : GlWeight m),
      ((phiTruncFunctor hq m n).map
          ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p r w)) ▷
          fundObj hq.sub_inv_ne_zero n c) ≫
        (phiBraidRight hq v c ((toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w - r • simpleRoot p)))).hom =
      (phiBraidRight hq v c
          ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w))).hom ≫
        (fundObj hq.sub_inv_ne_zero n c ◁
          (phiTruncFunctor hq m n).map
            ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p r w)))
  | 0, w => by
    have hX : (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (w - 0 • simpleRoot p)) =
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w) := by simp
    have h0 : (toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 0 w) =
        eqToHom hX.symm := by
      have h := congrArg (toDotSubQuot K (u : K) m (IsNBounded n)).map
        (dotUqGl_fDiv_zero (K := K) (q := (u : K)) p w)
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, eqToHom_map] at h
      simpa [Category.assoc] using congrArg (· ≫ eqToHom hX.symm) h
    rw [h0]; exact phiBraidRight_natural_eqToHom hq v hX.symm
  | r + 1, w => by
    have heq_w : w - r • simpleRoot p - 1 • simpleRoot p = w - (r + 1) • simpleRoot p := by
      rw [add_nsmul]; abel
    have hX : (toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w - r • simpleRoot p - 1 • simpleRoot p)) =
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w - (r + 1) • simpleRoot p)) := congrArg _ (congrArg _ heq_w)
    refine phiBraidRight_natural_of_step hq v _ _ _ hX _ (qBinom_succ_ne_zero hq r) ?_
      (phiBraidRight_natural_fDiv hq v p r w)
      (phiBraidRight_natural_fDiv_one hq v p (w - r • simpleRoot p))
    have h := congrArg (toDotSubQuot K (u : K) m (IsNBounded n)).map
      (dotUqGl_fDiv_succ (K := K) (q := (u : K)) p r w)
    rw [Functor.map_comp, Functor.map_smul, Functor.map_comp, eqToHom_map] at h
    exact h

private theorem phiBraidOne_natural_eDiv {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} (p : Fin (m - 1)) :
    ∀ (r : ℕ) (w : GlWeight m),
      (fundObj hq.sub_inv_ne_zero n c ◁
          (phiTruncFunctor hq m n).map
            ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p r w))) ≫
        (phiBraidOne hq v c ((toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w + r • simpleRoot p)))).hom =
      (phiBraidOne hq v c
          ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w))).hom ≫
        ((phiTruncFunctor hq m n).map
            ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p r w)) ▷
          fundObj hq.sub_inv_ne_zero n c)
  | 0, w => by
    have hX : (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (w + 0 • simpleRoot p)) =
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w) := by simp
    have h0 : (toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.eDiv p 0 w) =
        eqToHom hX.symm := by
      have h := congrArg (toDotSubQuot K (u : K) m (IsNBounded n)).map
        (dotUqGl_eDiv_zero (K := K) (q := (u : K)) p w)
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, eqToHom_map] at h
      simpa [Category.assoc] using congrArg (· ≫ eqToHom hX.symm) h
    rw [h0]; exact phiBraidOne_natural_eqToHom hq v hX.symm
  | r + 1, w => by
    have heq_w : w + r • simpleRoot p + 1 • simpleRoot p = w + (r + 1) • simpleRoot p := by
      rw [add_nsmul]; abel
    have hX : (toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w + r • simpleRoot p + 1 • simpleRoot p)) =
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w + (r + 1) • simpleRoot p)) := congrArg _ (congrArg _ heq_w)
    refine phiBraidOne_natural_of_step hq v _ _ _ hX _ (qBinom_succ_ne_zero hq r) ?_
      (phiBraidOne_natural_eDiv hq v p r w)
      (phiBraidOne_natural_eDiv_one hq v p (w + r • simpleRoot p))
    have h := congrArg (toDotSubQuot K (u : K) m (IsNBounded n)).map
      (dotUqGl_eDiv_succ (K := K) (q := (u : K)) p r w)
    rw [Functor.map_comp, Functor.map_smul, Functor.map_comp, eqToHom_map] at h
    exact h

private theorem phiBraidOne_natural_fDiv {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} (p : Fin (m - 1)) :
    ∀ (r : ℕ) (w : GlWeight m),
      (fundObj hq.sub_inv_ne_zero n c ◁
          (phiTruncFunctor hq m n).map
            ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p r w))) ≫
        (phiBraidOne hq v c ((toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w - r • simpleRoot p)))).hom =
      (phiBraidOne hq v c
          ((toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w))).hom ≫
        ((phiTruncFunctor hq m n).map
            ((toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p r w)) ▷
          fundObj hq.sub_inv_ne_zero n c)
  | 0, w => by
    have hX : (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj (w - 0 • simpleRoot p)) =
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj (DotUqGl.obj w) := by simp
    have h0 : (toDotSubQuot K (u : K) m (IsNBounded n)).map (DotUqGl.fDiv p 0 w) =
        eqToHom hX.symm := by
      have h := congrArg (toDotSubQuot K (u : K) m (IsNBounded n)).map
        (dotUqGl_fDiv_zero (K := K) (q := (u : K)) p w)
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, eqToHom_map] at h
      simpa [Category.assoc] using congrArg (· ≫ eqToHom hX.symm) h
    rw [h0]; exact phiBraidOne_natural_eqToHom hq v hX.symm
  | r + 1, w => by
    have heq_w : w - r • simpleRoot p - 1 • simpleRoot p = w - (r + 1) • simpleRoot p := by
      rw [add_nsmul]; abel
    have hX : (toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w - r • simpleRoot p - 1 • simpleRoot p)) =
        (toDotSubQuot K (u : K) m (IsNBounded n)).obj
          (DotUqGl.obj (w - (r + 1) • simpleRoot p)) := congrArg _ (congrArg _ heq_w)
    refine phiBraidOne_natural_of_step hq v _ _ _ hX _ (qBinom_succ_ne_zero hq r) ?_
      (phiBraidOne_natural_fDiv hq v p r w)
      (phiBraidOne_natural_fDiv_one hq v p (w - r • simpleRoot p))
    have h := congrArg (toDotSubQuot K (u : K) m (IsNBounded n)).map
      (dotUqGl_fDiv_succ (K := K) (q := (u : K)) p r w)
    rw [Functor.map_comp, Functor.map_smul, Functor.map_comp, eqToHom_map] at h
    exact h

private theorem phiBraidRight_natural_ofPath {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {w₁ w₂ : DotVertex m} (path : Quiver.Path w₁ w₂) :
    ((phiTruncFunctor hq m n).map ((toDotSubQuot K (u : K) m (IsNBounded n)).map
          ((toDotUqGl K (u : K) m).map (FreeDotUqGl.ofPath (K := K) path))) ▷
        fundObj hq.sub_inv_ne_zero n c) ≫
      (phiBraidRight hq v c _).hom =
    (phiBraidRight hq v c _).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁
        (phiTruncFunctor hq m n).map ((toDotSubQuot K (u : K) m (IsNBounded n)).map
          ((toDotUqGl K (u : K) m).map (FreeDotUqGl.ofPath (K := K) path)))) := by
  induction path with
  | nil =>
    rw [FreeDotUqGl.ofPath_nil, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    simp
  | cons p arr ihp =>
    have hcomp : FreeDotUqGl.ofPath (K := K) (p.cons arr) =
        FreeDotUqGl.ofPath (K := K) p ≫ FreeDotUqGl.ofPath (Quiver.Hom.toPath arr) := by
      rw [← FreeDotUqGl.ofPath_comp]; rfl
    rw [hcomp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      comp_whiskerRight, Category.assoc]
    have harr : ∀ {u₁ u₂ : DotVertex m} (a : u₁ ⟶ u₂),
        ((phiTruncFunctor hq m n).map ((toDotSubQuot K (u : K) m (IsNBounded n)).map
          ((toDotUqGl K (u : K) m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath a)))) ▷
          fundObj hq.sub_inv_ne_zero n c) ≫ (phiBraidRight hq v c _).hom =
        (phiBraidRight hq v c _).hom ≫ (fundObj hq.sub_inv_ne_zero n c ◁
          (phiTruncFunctor hq m n).map ((toDotSubQuot K (u : K) m (IsNBounded n)).map
            ((toDotUqGl K (u : K) m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath a))))) := by
      intro ⟨w₁⟩ ⟨w₂⟩ a
      cases a with
      | genE i r => exact phiBraidRight_natural_eDiv hq v i r w₁
      | genF i r => exact phiBraidRight_natural_fDiv hq v i r w₁
    rw [harr arr, ← Category.assoc, ihp, Category.assoc, ← whiskerLeft_comp]

private theorem phiBraidOne_natural_ofPath {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {w₁ w₂ : DotVertex m} (path : Quiver.Path w₁ w₂) :
    (fundObj hq.sub_inv_ne_zero n c ◁
        (phiTruncFunctor hq m n).map ((toDotSubQuot K (u : K) m (IsNBounded n)).map
          ((toDotUqGl K (u : K) m).map (FreeDotUqGl.ofPath (K := K) path)))) ≫
      (phiBraidOne hq v c _).hom =
    (phiBraidOne hq v c _).hom ≫
      ((phiTruncFunctor hq m n).map ((toDotSubQuot K (u : K) m (IsNBounded n)).map
          ((toDotUqGl K (u : K) m).map (FreeDotUqGl.ofPath (K := K) path))) ▷
        fundObj hq.sub_inv_ne_zero n c) := by
  induction path with
  | nil =>
    rw [FreeDotUqGl.ofPath_nil, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    simp
  | cons p arr ihp =>
    have hcomp : FreeDotUqGl.ofPath (K := K) (p.cons arr) =
        FreeDotUqGl.ofPath (K := K) p ≫ FreeDotUqGl.ofPath (Quiver.Hom.toPath arr) := by
      rw [← FreeDotUqGl.ofPath_comp]; rfl
    rw [hcomp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      whiskerLeft_comp, Category.assoc]
    have harr : ∀ {u₁ u₂ : DotVertex m} (a : u₁ ⟶ u₂),
        (fundObj hq.sub_inv_ne_zero n c ◁
          (phiTruncFunctor hq m n).map ((toDotSubQuot K (u : K) m (IsNBounded n)).map
            ((toDotUqGl K (u : K) m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath a))))) ≫
          (phiBraidOne hq v c _).hom =
        (phiBraidOne hq v c _).hom ≫
          ((phiTruncFunctor hq m n).map ((toDotSubQuot K (u : K) m (IsNBounded n)).map
            ((toDotUqGl K (u : K) m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath a)))) ▷
            fundObj hq.sub_inv_ne_zero n c) := by
      intro ⟨w₁⟩ ⟨w₂⟩ a
      cases a with
      | genE i r => exact phiBraidOne_natural_eDiv hq v i r w₁
      | genF i r => exact phiBraidOne_natural_fDiv hq v i r w₁
    rw [harr arr, ← Category.assoc, ihp, Category.assoc, ← comp_whiskerRight]

private theorem phiBraidRight_natural_phiTrunc {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {X Y : DotUqGlTrunc K (u : K) m n} (g : X ⟶ Y) :
    ((phiTruncFunctor hq m n).map g ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (phiBraidRight hq v c Y).hom =
    (phiBraidRight hq v c X).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map g) := by
  obtain ⟨g₁, rfl⟩ := (toDotSubQuot K (u : K) m (IsNBounded n)).map_surjective g
  obtain ⟨g₀, rfl⟩ := (toDotUqGl K (u : K) m).map_surjective g₁
  induction g₀ using Finsupp.induction_linear with
  | zero =>
    -- Identify `0 : _ →₀ K` with `0` in `FreeDotUqGl` for `Functor.map_zero`.
    change ((phiTruncFunctor hq m n).map
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map ((toDotUqGl K (u : K) m).map 0)) ▷ _) ≫ _ =
      _ ≫ (_ ◁ (phiTruncFunctor hq m n).map
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map ((toDotUqGl K (u : K) m).map 0)))
    rw [Functor.map_zero, Functor.map_zero, Functor.map_zero]
    simp [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero]
  | add f₁ f₂ ih1 ih2 =>
    -- Identify `f₁ + f₂` in `Finsupp` with morphism addition in `FreeDotUqGl`.
    change ((phiTruncFunctor hq m n).map
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map ((toDotUqGl K (u : K) m).map (f₁ + f₂))) ▷ _) ≫
      _ = _ ≫ (_ ◁ (phiTruncFunctor hq m n).map
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map ((toDotUqGl K (u : K) m).map (f₁ + f₂))))
    rw [Functor.map_add, Functor.map_add, Functor.map_add,
      MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, ih1, ih2]
  | single path a =>
    have hsmul : (Finsupp.single path a : _ ⟶ _) = a • FreeDotUqGl.ofPath path := by
      -- Unfold `FreeDotUqGl.ofPath` and `•` on `FreeDotUqGl` morphisms to `Finsupp`.
      change Finsupp.single path a = a • Finsupp.single path 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, Functor.map_smul, Functor.map_smul, Functor.map_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
    congr 1; exact phiBraidRight_natural_ofPath hq v path

private theorem phiBraidOne_natural_phiTrunc {u : Kˣ} (hq : IsGenericQuantumParameter (u : K))
    (v : Kˣ) {m n c : ℕ} {X Y : DotUqGlTrunc K (u : K) m n} (g : X ⟶ Y) :
    (fundObj hq.sub_inv_ne_zero n c ◁ (phiTruncFunctor hq m n).map g) ≫
      (phiBraidOne hq v c Y).hom =
    (phiBraidOne hq v c X).hom ≫
      ((phiTruncFunctor hq m n).map g ▷ fundObj hq.sub_inv_ne_zero n c) := by
  obtain ⟨g₁, rfl⟩ := (toDotSubQuot K (u : K) m (IsNBounded n)).map_surjective g
  obtain ⟨g₀, rfl⟩ := (toDotUqGl K (u : K) m).map_surjective g₁
  induction g₀ using Finsupp.induction_linear with
  | zero =>
    -- Identify `0 : _ →₀ K` with `0` in `FreeDotUqGl` for `Functor.map_zero`.
    change (_ ◁ (phiTruncFunctor hq m n).map
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map ((toDotUqGl K (u : K) m).map 0))) ≫ _ =
      _ ≫ ((phiTruncFunctor hq m n).map
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map ((toDotUqGl K (u : K) m).map 0)) ▷ _)
    rw [Functor.map_zero, Functor.map_zero, Functor.map_zero]
    simp [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero]
  | add f₁ f₂ ih1 ih2 =>
    -- Identify `f₁ + f₂` in `Finsupp` with morphism addition in `FreeDotUqGl`.
    change (_ ◁ (phiTruncFunctor hq m n).map
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map ((toDotUqGl K (u : K) m).map (f₁ + f₂)))) ≫
      _ = _ ≫ ((phiTruncFunctor hq m n).map
      ((toDotSubQuot K (u : K) m (IsNBounded n)).map ((toDotUqGl K (u : K) m).map (f₁ + f₂))) ▷ _)
    rw [Functor.map_add, Functor.map_add, Functor.map_add,
      MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, ih1, ih2]
  | single path a =>
    have hsmul : (Finsupp.single path a : _ ⟶ _) = a • FreeDotUqGl.ofPath path := by
      -- Unfold `FreeDotUqGl.ofPath` and `•` on `FreeDotUqGl` morphisms to `Finsupp`.
      change Finsupp.single path a = a • Finsupp.single path 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, Functor.map_smul, Functor.map_smul, Functor.map_smul,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
    congr 1; exact phiBraidOne_natural_ofPath hq v path

/-! ### 3. Full naturality of `fundTensorBraid` -/

private theorem exists_pad0n_equal_len_sum {n m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n)
    (hmod : (∑ i : Fin m₁, (k i : ℤ)) ≡ (∑ j : Fin m₂, (l j : ℤ)) [ZMOD (n : ℤ)]) :
    ∃ (a₁ b₁ a₂ b₂ : ℕ) (hM : (m₁ + b₁) + a₁ = (m₂ + b₂) + a₂),
      ∑ i : Fin ((m₁ + b₁) + a₁), (pad0n n a₁ b₁ k i : ℤ) =
        ∑ i : Fin ((m₁ + b₁) + a₁), (pad0n n a₂ b₂ l ⟨i.val, hM ▸ i.isLt⟩ : ℤ) := by
  have hex_b : ∃ b₁ b₂ : ℕ, b₁ * n + ∑ i : Fin m₁, k i = b₂ * n + ∑ j : Fin m₂, l j := by
    by_cases hn0 : n = 0
    · subst hn0
      have hx0 : ∑ i : Fin m₁, k i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (hk i)
      have hy0 : ∑ j : Fin m₂, l j = 0 := Finset.sum_eq_zero fun j _ ↦ Nat.le_zero.mp (hl j)
      exact ⟨0, 0, by simp [hx0, hy0]⟩
    · have hdvd : (n : ℤ) ∣ (∑ j : Fin m₂, (l j : ℤ)) - (∑ i : Fin m₁, (k i : ℤ)) :=
        Int.modEq_iff_dvd.mp hmod
      rcases hdvd with ⟨t, ht⟩
      by_cases ht0 : 0 ≤ t
      · refine ⟨t.toNat, 0, ?_⟩
        have ht' : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
        zify; rw [ht']; linarith
      · refine ⟨0, (-t).toNat, ?_⟩
        have ht' : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
        zify; rw [ht']; linarith
  rcases hex_b with ⟨b₁, b₂, hb_eq⟩
  let a₁ := m₂ + b₂
  let a₂ := m₁ + b₁
  have hM : (m₁ + b₁) + a₁ = (m₂ + b₂) + a₂ := by omega
  refine ⟨a₁, b₁, a₂, b₂, hM, ?_⟩
  have hsum_cast : ∑ i : Fin ((m₁ + b₁) + a₁), (pad0n n a₂ b₂ l ⟨i.val, hM ▸ i.isLt⟩ : ℤ) =
      ∑ i : Fin ((m₂ + b₂) + a₂), (pad0n n a₂ b₂ l i : ℤ) :=
    Finset.sum_equiv (finCongr hM) (by simp) (fun _ _ ↦ rfl)
  rw [hsum_cast]
  have h1 : ∑ i : Fin ((m₁ + b₁) + a₁), (pad0n n a₁ b₁ k i : ℤ) =
      ((∑ i : Fin ((m₁ + b₁) + a₁), pad0n n a₁ b₁ k i : ℕ) : ℤ) := by push_cast; rfl
  have h2 : ∑ i : Fin ((m₂ + b₂) + a₂), (pad0n n a₂ b₂ l i : ℤ) =
      ((∑ i : Fin ((m₂ + b₂) + a₂), pad0n n a₂ b₂ l i : ℕ) : ℤ) := by push_cast; rfl
  rw [h1, h2, sum_pad0n, sum_pad0n]
  exact congrArg Nat.cast hb_eq

private theorem fundTensorBraidRight_natural_cast {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) {n m₁ m₂ : ℕ} (h : m₁ = m₂) (k : Fin m₂ → ℕ) (c : ℕ) :
    ((eqToIso (fundTensorObj_cast hq.sub_inv_ne_zero h (fun i ↦ k ⟨i.val, h ▸ i.isLt⟩) k
        fun _ ↦ rfl)).hom ▷ fundObj hq.sub_inv_ne_zero n c) ≫
      (fundTensorBraidRight hq v n k c).hom =
    (fundTensorBraidRight hq v n (fun i ↦ k ⟨i.val, h ▸ i.isLt⟩) c).hom ≫
      (fundObj hq.sub_inv_ne_zero n c ◁
        (eqToIso (fundTensorObj_cast hq.sub_inv_ne_zero h (fun i ↦ k ⟨i.val, h ▸ i.isLt⟩) k
          fun _ ↦ rfl)).hom) := by
  subst h; simp

private theorem fundTensorBraidOne_natural_cast {q : K} (hq : IsGenericQuantumParameter q)
    (v : Kˣ) {n m₁ m₂ : ℕ} (c : ℕ) (h : m₁ = m₂) (l : Fin m₂ → ℕ) :
    (fundObj hq.sub_inv_ne_zero n c ◁
        (eqToIso (fundTensorObj_cast hq.sub_inv_ne_zero h (fun i ↦ l ⟨i.val, h ▸ i.isLt⟩) l
          fun _ ↦ rfl)).hom) ≫
      (fundTensorBraidOne hq v n c l).hom =
    (fundTensorBraidOne hq v n c (fun i ↦ l ⟨i.val, h ▸ i.isLt⟩)).hom ≫
      ((eqToIso (fundTensorObj_cast hq.sub_inv_ne_zero h (fun i ↦ l ⟨i.val, h ▸ i.isLt⟩) l
        fun _ ↦ rfl)).hom ▷ fundObj hq.sub_inv_ne_zero n c) := by
  subst h; simp

private theorem fundTensorBraidRight_natural_all [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {m₁ m₂ : ℕ} {k₁ : Fin m₁ → ℕ} {k₂ : Fin m₂ → ℕ}
    (hk₁ : ∀ i, k₁ i ≤ n) (hk₂ : ∀ j, k₂ j ≤ n) (c : ℕ)
    (f : fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k₁ ⟶
      fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k₂) :
    (f ▷ fundObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n c) ≫
      (fundTensorBraidRight (isGenericQuantumParameter_of_transcendental hq) v n k₂ c).hom =
    (fundTensorBraidRight (isGenericQuantumParameter_of_transcendental hq) v n k₁ c).hom ≫
      (fundObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n c ◁ f) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  by_cases hmod : (∑ i : Fin m₁, (k₁ i : ℤ)) ≡ (∑ j : Fin m₂, (k₂ j : ℤ)) [ZMOD (n : ℤ)]
  · rcases exists_pad0n_equal_len_sum k₁ k₂ hk₁ hk₂ hmod with ⟨a₁, b₁, a₂, b₂, hM, hsum_eq⟩
    let M := (m₁ + b₁) + a₁
    let p₁ : Fin M → ℕ := pad0n n a₁ b₁ k₁
    let p₂ : Fin M → ℕ := fun i ↦ pad0n n a₂ b₂ k₂ ⟨i.val, hM ▸ i.isLt⟩
    have hp₁ : ∀ i, p₁ i ≤ n := pad0n_le a₁ b₁ hk₁
    have hp₂ : ∀ i, p₂ i ≤ n := fun i ↦ pad0n_le a₂ b₂ hk₂ ⟨i.val, hM ▸ i.isLt⟩
    let X : DotUqGlTrunc K (u : K) M n :=
      (toDotSubQuot K (u : K) M (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight p₁))
    let Y : DotUqGlTrunc K (u : K) M n :=
      (toDotSubQuot K (u : K) M (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight p₂))
    let eCast : fundTensorObj hq' n p₂ ≅ fundTensorObj hq' n (pad0n n a₂ b₂ k₂) :=
      eqToIso (fundTensorObj_cast hq' hM p₂ (pad0n n a₂ b₂ k₂) fun _ ↦ rfl)
    let e1 : (phiTruncFunctor hqg M n).obj X ≅ fundTensorObj hq' n k₁ :=
      eqToIso (phiTruncObj_of_natWeight hqg hp₁) ≪≫ repPad0nIso hq' n a₁ b₁ k₁
    let e2 : (phiTruncFunctor hqg M n).obj Y ≅ fundTensorObj hq' n k₂ :=
      eqToIso (phiTruncObj_of_natWeight hqg hp₂) ≪≫ eCast ≪≫ repPad0nIso hq' n a₂ b₂ k₂
    let f' : (phiTruncFunctor hqg M n).obj X ⟶ (phiTruncFunctor hqg M n).obj Y :=
      e1.hom ≫ f ≫ e2.inv
    have hsum : weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y) := hsum_eq
    obtain ⟨g, hg⟩ := (phiTruncFunctor_map_bijective_of_weightSum_eq hq M n (Or.inl hsum)).right f'
    have hnat_g := phiBraidRight_natural_phiTrunc hqg v (c := c) g
    rw [hg] at hnat_g
    have he1 : (e1.hom ▷ fundObj hq' n c) ≫ (fundTensorBraidRight hqg v n k₁ c).hom =
        (phiBraidRight hqg v c X).hom ≫ (fundObj hq' n c ◁ e1.hom) := by
      rw [phiBraidRight_of_natWeight hqg v hp₁]
      dsimp only [e1, Iso.trans_hom]
      rw [comp_whiskerRight, Category.assoc,
        fundTensorBraidRight_natural_repPad0nIso hqg hv a₁ b₁ k₁ c]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    have he2 : (e2.hom ▷ fundObj hq' n c) ≫ (fundTensorBraidRight hqg v n k₂ c).hom =
        (phiBraidRight hqg v c Y).hom ≫ (fundObj hq' n c ◁ e2.hom) := by
      rw [phiBraidRight_of_natWeight hqg v hp₂]
      dsimp only [e2, Iso.trans_hom]
      rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        fundTensorBraidRight_natural_repPad0nIso hqg hv a₂ b₂ k₂ c,
        ← Category.assoc (eCast.hom ▷ _),
        fundTensorBraidRight_natural_cast hqg v hM (pad0n n a₂ b₂ k₂) c]
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
    have h1 := congrArg (fun φ ↦ (e1.inv ▷ fundObj hq' n c) ≫ φ ≫ (fundObj hq' n c ◁ e2.hom))
      hnat_g
    have hL : (e1.inv ▷ fundObj hq' n c) ≫ (f' ▷ fundObj hq' n c) ≫
        (phiBraidRight hqg v c Y).hom ≫ (fundObj hq' n c ◁ e2.hom) =
        (f ▷ fundObj hq' n c) ≫ (fundTensorBraidRight hqg v n k₂ c).hom := by
      rw [← he2]
      simp only [f', comp_whiskerRight, Category.assoc]
      rw [← comp_whiskerRight_assoc (f := e1.inv), Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp, ← comp_whiskerRight_assoc (f := e2.inv), Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp]
    have hR : (e1.inv ▷ fundObj hq' n c) ≫ (phiBraidRight hqg v c X).hom ≫
        (fundObj hq' n c ◁ f') ≫ (fundObj hq' n c ◁ e2.hom) =
        (fundTensorBraidRight hqg v n k₁ c).hom ≫ (fundObj hq' n c ◁ f) := by
      have he1' : (e1.inv ▷ fundObj hq' n c) ≫ (phiBraidRight hqg v c X).hom =
          (fundTensorBraidRight hqg v n k₁ c).hom ≫ (fundObj hq' n c ◁ e1.inv) := by
        have h := congrArg (fun φ ↦ (e1.inv ▷ fundObj hq' n c) ≫ φ ≫
          (fundObj hq' n c ◁ e1.inv)) he1
        simpa only [Category.assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp,
          Iso.inv_hom_id, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id,
          Category.id_comp, Category.comp_id] using h.symm
      rw [← Category.assoc (e1.inv ▷ _), he1']
      simp only [f', whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
        ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
    rw [← hL, ← hR]
    simpa only [Category.assoc] using h1
  · rw [hom_fundTensorObj_eq_zero_of_sum_mod_ne hqg k₁ k₂ hmod f]
    simp [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero]

private theorem fundTensorBraidOne_natural_all [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (c : ℕ) {m₁ m₂ : ℕ} {l₁ : Fin m₁ → ℕ} {l₂ : Fin m₂ → ℕ}
    (hl₁ : ∀ i, l₁ i ≤ n) (hl₂ : ∀ j, l₂ j ≤ n)
    (g : fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l₁ ⟶
      fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l₂) :
    (fundObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n c ◁ g) ≫
      (fundTensorBraidOne (isGenericQuantumParameter_of_transcendental hq) v n c l₂).hom =
    (fundTensorBraidOne (isGenericQuantumParameter_of_transcendental hq) v n c l₁).hom ≫
      (g ▷ fundObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n c) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  by_cases hmod : (∑ i : Fin m₁, (l₁ i : ℤ)) ≡ (∑ j : Fin m₂, (l₂ j : ℤ)) [ZMOD (n : ℤ)]
  · rcases exists_pad0n_equal_len_sum l₁ l₂ hl₁ hl₂ hmod with ⟨a₁, b₁, a₂, b₂, hM, hsum_eq⟩
    let M := (m₁ + b₁) + a₁
    let p₁ : Fin M → ℕ := pad0n n a₁ b₁ l₁
    let p₂ : Fin M → ℕ := fun i ↦ pad0n n a₂ b₂ l₂ ⟨i.val, hM ▸ i.isLt⟩
    have hp₁ : ∀ i, p₁ i ≤ n := pad0n_le a₁ b₁ hl₁
    have hp₂ : ∀ i, p₂ i ≤ n := fun i ↦ pad0n_le a₂ b₂ hl₂ ⟨i.val, hM ▸ i.isLt⟩
    let X : DotUqGlTrunc K (u : K) M n :=
      (toDotSubQuot K (u : K) M (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight p₁))
    let Y : DotUqGlTrunc K (u : K) M n :=
      (toDotSubQuot K (u : K) M (IsNBounded n)).obj (DotUqGl.obj (natToGlWeight p₂))
    let eCast : fundTensorObj hq' n p₂ ≅ fundTensorObj hq' n (pad0n n a₂ b₂ l₂) :=
      eqToIso (fundTensorObj_cast hq' hM p₂ (pad0n n a₂ b₂ l₂) fun _ ↦ rfl)
    let e1 : (phiTruncFunctor hqg M n).obj X ≅ fundTensorObj hq' n l₁ :=
      eqToIso (phiTruncObj_of_natWeight hqg hp₁) ≪≫ repPad0nIso hq' n a₁ b₁ l₁
    let e2 : (phiTruncFunctor hqg M n).obj Y ≅ fundTensorObj hq' n l₂ :=
      eqToIso (phiTruncObj_of_natWeight hqg hp₂) ≪≫ eCast ≪≫ repPad0nIso hq' n a₂ b₂ l₂
    let g' : (phiTruncFunctor hqg M n).obj X ⟶ (phiTruncFunctor hqg M n).obj Y :=
      e1.hom ≫ g ≫ e2.inv
    have hsum : weightSum (dotTruncWeight X) = weightSum (dotTruncWeight Y) := hsum_eq
    obtain ⟨h, hh⟩ := (phiTruncFunctor_map_bijective_of_weightSum_eq hq M n (Or.inl hsum)).right g'
    have hnat_h := phiBraidOne_natural_phiTrunc hqg v (c := c) h
    rw [hh] at hnat_h
    have he1 : (fundObj hq' n c ◁ e1.hom) ≫ (fundTensorBraidOne hqg v n c l₁).hom =
        (phiBraidOne hqg v c X).hom ≫ (e1.hom ▷ fundObj hq' n c) := by
      rw [phiBraidOne_of_natWeight hqg v hp₁]
      dsimp only [e1, Iso.trans_hom]
      rw [whiskerLeft_comp, Category.assoc,
        fundTensorBraidOne_natural_repPad0nIso hqg hv c a₁ b₁ l₁]
      simp only [comp_whiskerRight, Category.assoc]
      rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    have he2 : (fundObj hq' n c ◁ e2.hom) ≫ (fundTensorBraidOne hqg v n c l₂).hom =
        (phiBraidOne hqg v c Y).hom ≫ (e2.hom ▷ fundObj hq' n c) := by
      rw [phiBraidOne_of_natWeight hqg v hp₂]
      dsimp only [e2, Iso.trans_hom]
      rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        fundTensorBraidOne_natural_repPad0nIso hqg hv c a₂ b₂ l₂,
        ← Category.assoc (_ ◁ eCast.hom),
        fundTensorBraidOne_natural_cast hqg v c hM (pad0n n a₂ b₂ l₂)]
      simp only [comp_whiskerRight, Category.assoc]
      rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    have h1 := congrArg (fun φ ↦ (fundObj hq' n c ◁ e1.inv) ≫ φ ≫ (e2.hom ▷ fundObj hq' n c))
      hnat_h
    have hL : (fundObj hq' n c ◁ e1.inv) ≫ (fundObj hq' n c ◁ g') ≫
        (phiBraidOne hqg v c Y).hom ≫ (e2.hom ▷ fundObj hq' n c) =
        (fundObj hq' n c ◁ g) ≫ (fundTensorBraidOne hqg v n c l₂).hom := by
      rw [← he2]
      simp only [g', whiskerLeft_comp, Category.assoc]
      rw [← whiskerLeft_comp_assoc (f := e1.inv), Iso.inv_hom_id, whiskerLeft_id,
        Category.id_comp, ← whiskerLeft_comp_assoc (f := e2.inv), Iso.inv_hom_id,
        whiskerLeft_id, Category.id_comp]
    have hR : (fundObj hq' n c ◁ e1.inv) ≫ (phiBraidOne hqg v c X).hom ≫
        (g' ▷ fundObj hq' n c) ≫ (e2.hom ▷ fundObj hq' n c) =
        (fundTensorBraidOne hqg v n c l₁).hom ≫ (g ▷ fundObj hq' n c) := by
      have he1' : (fundObj hq' n c ◁ e1.inv) ≫ (phiBraidOne hqg v c X).hom =
          (fundTensorBraidOne hqg v n c l₁).hom ≫ (e1.inv ▷ fundObj hq' n c) := by
        have h := congrArg (fun φ ↦ (fundObj hq' n c ◁ e1.inv) ≫ φ ≫
          (e1.inv ▷ fundObj hq' n c)) he1
        simpa only [Category.assoc, ← whiskerLeft_comp_assoc, ← comp_whiskerRight,
          Iso.inv_hom_id, Iso.hom_inv_id, id_whiskerRight, whiskerLeft_id,
          Category.id_comp, Category.comp_id] using h.symm
      rw [← Category.assoc (_ ◁ e1.inv), he1']
      simp only [g', comp_whiskerRight, Category.assoc]
      rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
        ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
    rw [← hL, ← hR]
    simpa only [Category.assoc] using h1
  · rw [hom_fundTensorObj_eq_zero_of_sum_mod_ne hqg l₁ l₂ hmod g]
    simp [MonoidalPreadditive.zero_whiskerRight, MonoidalPreadditive.whiskerLeft_zero]

/-- Full left naturality of `fundTensorBraid` with respect to arbitrary $U_q(\mathfrak{sl}_n)$-
module homomorphisms between $n$-bounded tensor products of fundamental representations. -/
theorem fundTensorBraid_natural_left [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {m₁ m₂ : ℕ} {k₁ : Fin m₁ → ℕ} {k₂ : Fin m₂ → ℕ}
    (hk₁ : ∀ i, k₁ i ≤ n) (hk₂ : ∀ j, k₂ j ≤ n)
    (f : fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k₁ ⟶
      fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k₂) :
    ∀ {m₃ : ℕ} (l : Fin m₃ → ℕ),
      (f ▷ fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l) ≫
        (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k₂ l).hom =
      (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k₁ l).hom ≫
        (fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l ◁ f)
  | 0, l => by
    rw [fundTensorBraid_nil_right, fundTensorBraid_nil_right]
    dsimp only [fundTensorObj]
    rw [rightUnitor_naturality_assoc, Category.assoc, leftUnitor_inv_naturality]
  | m₃ + 1, l => by
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let hq' := hqg.sub_inv_ne_zero
    rw [fundTensorBraid_cons_right hqg v k₂ l, fundTensorBraid_cons_right hqg v k₁ l]
    have ih := fundTensorBraid_natural_left hq hv hk₁ hk₂ f (fun j : Fin m₃ ↦ l j.succ)
    have hhead := fundTensorBraidRight_natural_all hq hv hk₁ hk₂ (l 0) f
    dsimp only [fundTensorObj]
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hhead,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, ih, whiskerLeft_comp_assoc,
      associator_inv_naturality_right]
    simp only [Category.assoc]

/-- Full right naturality of `fundTensorBraid` with respect to arbitrary $U_q(\mathfrak{sl}_n)$-
module homomorphisms between $n$-bounded tensor products of fundamental representations. -/
theorem fundTensorBraid_natural_right [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {m₂ m₃ : ℕ} {l₁ : Fin m₂ → ℕ} {l₂ : Fin m₃ → ℕ}
    (hl₁ : ∀ i, l₁ i ≤ n) (hl₂ : ∀ j, l₂ j ≤ n)
    (g : fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l₁ ⟶
      fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l₂) :
    ∀ {m₁ : ℕ} (k : Fin m₁ → ℕ),
      (fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k ◁ g) ≫
        (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k l₂).hom =
      (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k l₁).hom ≫
        (g ▷ fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k)
  | 0, k => by
    rw [fundTensorBraid_zero_hom, fundTensorBraid_zero_hom]
    dsimp only [fundTensorObj]
    rw [leftUnitor_naturality_assoc, Category.assoc, rightUnitor_inv_naturality]
  | m₁ + 1, k => by
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let hq' := hqg.sub_inv_ne_zero
    rw [fundTensorBraid_succ_hom hqg v k l₂, fundTensorBraid_succ_hom hqg v k l₁]
    have ih := fundTensorBraid_natural_right hq hv hl₁ hl₂ g (fun j : Fin m₁ ↦ k j.succ)
    have hhead := fundTensorBraidOne_natural_all hq hv (k 0) hl₁ hl₂ g
    dsimp only [fundTensorObj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ih,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, hhead, comp_whiskerRight_assoc,
      associator_naturality_left]
    simp only [Category.assoc]

/-- Full simultaneous naturality of `fundTensorBraid`. -/
theorem fundTensorBraid_natural [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {m₁ m₂ p₁ p₂ : ℕ} {k₁ : Fin m₁ → ℕ} {k₂ : Fin m₂ → ℕ}
    {l₁ : Fin p₁ → ℕ} {l₂ : Fin p₂ → ℕ}
    (hk₁ : ∀ i, k₁ i ≤ n) (hk₂ : ∀ i, k₂ i ≤ n)
    (hl₁ : ∀ j, l₁ j ≤ n) (hl₂ : ∀ j, l₂ j ≤ n)
    (f : fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k₁ ⟶
      fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k₂)
    (g : fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l₁ ⟶
      fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l₂) :
    (f ⊗ₘ g) ≫
      (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k₂ l₂).hom =
    (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n k₁ l₁).hom ≫
      (g ⊗ₘ f) := by
  rw [tensorHom_def, Category.assoc, fundTensorBraid_natural_right hq hv hl₁ hl₂ g k₂,
    ← Category.assoc, fundTensorBraid_natural_left hq hv hk₁ hk₂ f l₁, Category.assoc,
    ← tensorHom_def']

end PhiBraidNaturality

/-! ### 4. Braided Monoidal Category Structure on $\mathcal{R}ep(\mathrm{SL}_n)$ -/

section RepSLnBraided

variable {K : Type u} [Field K]

private def repSLnStrands {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ)
    (X : RepSLn hq.sub_inv_ne_zero n) : List (Strand n) :=
  letI := gammaFunctor_essSurj hq n
  ((gammaFunctor hq n).objPreimage X).as.as.strands

private def repSLnToFundTensorIso {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ)
    (X : RepSLn hq.sub_inv_ne_zero n) :
    X.obj ≅ fundTensorObj hq.sub_inv_ne_zero n (upWeight (repSLnStrands hq n X)) :=
  letI := gammaFunctor_essSurj hq n
  let Y := (gammaFunctor hq n).objPreimage X
  let e1 : (gammaFunctor hq n).obj Y ≅ X := (gammaFunctor hq n).objObjPreimageIso X
  let xs := repSLnStrands hq n X
  let e2 : Y ≅ spiderUpTensor K q n (upWeight xs) := spiderUpIso hq xs
  let e3 : ((gammaFunctor hq n).obj (spiderUpTensor K q n (upWeight xs))).obj ≅
      fundTensorObj hq.sub_inv_ne_zero n (upWeight xs) :=
    gammaSpiderUpTensorIso hq n (upWeight xs) (upWeight_le xs)
  ((repSLnProp hq.sub_inv_ne_zero n).ι.mapIso e1.symm) ≪≫
    ((repSLnProp hq.sub_inv_ne_zero n).ι.mapIso ((gammaFunctor hq n).mapIso e2)) ≪≫ e3

/-- The braiding isomorphism $\beta_{X,Y} : X \otimes Y \xrightarrow{\sim} Y \otimes X$ on
$\mathcal{R}ep(\mathrm{SL}_n)$ induced by the Jimbo $R$-matrix with $v^n = u$. -/
def repSLnBraiding {q : K} (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ)
    (X Y : RepSLn hq.sub_inv_ne_zero n) : X ⊗ Y ≅ Y ⊗ X :=
  let eX := repSLnToFundTensorIso hq n X
  let eY := repSLnToFundTensorIso hq n Y
  let kX := upWeight (repSLnStrands hq n X)
  let kY := upWeight (repSLnStrands hq n Y)
  (repSLnProp hq.sub_inv_ne_zero n).isoMk
    ((eX ⊗ᵢ eY) ≪≫ fundTensorBraid hq v n kX kY ≪≫ (eY.symm ⊗ᵢ eX.symm))

/-- Independence of `repSLnBraiding` from the choice of `fundTensorObj` presentation: for *any*
isomorphisms `eX : X.obj ≅ fundTensorObj kX` and `eY : Y.obj ≅ fundTensorObj kY` with $n$-bounded
weights, `(repSLnBraiding X Y).hom` conjugates `fundTensorBraid kX kY`. -/
theorem repSLnBraiding_eq_of_iso [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {X Y : RepSLn (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n}
    {m₁ m₂ : ℕ} {kX : Fin m₁ → ℕ} {kY : Fin m₂ → ℕ}
    (hkX : ∀ i, kX i ≤ n) (hkY : ∀ j, kY j ≤ n)
    (eX : X.obj ≅
      fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n kX)
    (eY : Y.obj ≅
      fundTensorObj (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n kY) :
    (repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X Y).hom.hom =
      (eX.hom ⊗ₘ eY.hom) ≫
      (fundTensorBraid (isGenericQuantumParameter_of_transcendental hq) v n kX kY).hom ≫
      (eY.inv ⊗ₘ eX.inv) := by
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let eX₀ := repSLnToFundTensorIso hqg n X
  let eY₀ := repSLnToFundTensorIso hqg n Y
  let kX₀ := upWeight (repSLnStrands hqg n X)
  let kY₀ := upWeight (repSLnStrands hqg n Y)
  have hnat := fundTensorBraid_natural hq hv (upWeight_le _) hkX (upWeight_le _) hkY
    (eX₀.inv ≫ eX.hom) (eY₀.inv ≫ eY.hom)
  have h := congrArg (fun φ ↦ (eX₀.hom ⊗ₘ eY₀.hom) ≫ φ ≫ (eY.inv ⊗ₘ eX.inv)) hnat
  have hL : (eX₀.hom ⊗ₘ eY₀.hom) ≫ ((eX₀.inv ≫ eX.hom) ⊗ₘ (eY₀.inv ≫ eY.hom)) ≫
      (fundTensorBraid hqg v n kX kY).hom ≫ (eY.inv ⊗ₘ eX.inv) =
      (eX.hom ⊗ₘ eY.hom) ≫ (fundTensorBraid hqg v n kX kY).hom ≫ (eY.inv ⊗ₘ eX.inv) := by
    rw [← Category.assoc (eX₀.hom ⊗ₘ eY₀.hom), MonoidalCategory.tensorHom_comp_tensorHom,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  have hR : (eX₀.hom ⊗ₘ eY₀.hom) ≫ (fundTensorBraid hqg v n kX₀ kY₀).hom ≫
      ((eY₀.inv ≫ eY.hom) ⊗ₘ (eX₀.inv ≫ eX.hom)) ≫ (eY.inv ⊗ₘ eX.inv) =
      (eX₀.hom ⊗ₘ eY₀.hom) ≫ (fundTensorBraid hqg v n kX₀ kY₀).hom ≫ (eY₀.inv ⊗ₘ eX₀.inv) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id, Category.comp_id]
  -- Unfold `repSLnBraiding` and `ObjectProperty.isoMk` in terms of `eX₀`, `eY₀`, `kX₀`, `kY₀`.
  change (eX₀.hom ⊗ₘ eY₀.hom) ≫ (fundTensorBraid hqg v n kX₀ kY₀).hom ≫ (eY₀.inv ⊗ₘ eX₀.inv) = _
  rw [← hR, ← hL]
  simpa only [Category.assoc] using h.symm

/-- Braided monoidal category structure on $\mathcal{R}ep(\mathrm{SL}_n)$ given by the Jimbo
$R$-matrix with chosen $n$-th root $v^n = u$ (`arXiv:1210.6437v4`, §6.2). -/
@[instance_reducible]
def repSLnBraidedCategory [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K)) :
    BraidedCategory (RepSLn (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n) :=
  let hqg := isGenericQuantumParameter_of_transcendental hq
  let hq' := hqg.sub_inv_ne_zero
  { braiding := repSLnBraiding hqg v n
    braiding_naturality_right := fun X {Y Z} g ↦ by
      apply ObjectProperty.hom_ext
      let eX := repSLnToFundTensorIso hqg n X
      let eY := repSLnToFundTensorIso hqg n Y
      let eZ := repSLnToFundTensorIso hqg n Z
      let kX := upWeight (repSLnStrands hqg n X)
      let kY := upWeight (repSLnStrands hqg n Y)
      let kZ := upWeight (repSLnStrands hqg n Z)
      -- Unfold `repSLnBraiding` and full-subcategory `.hom` on whiskering and composition.
      change (X.obj ◁ g.hom) ≫ (eX.hom ⊗ₘ eZ.hom) ≫ (fundTensorBraid hqg v n kX kZ).hom ≫
          (eZ.inv ⊗ₘ eX.inv) =
        ((eX.hom ⊗ₘ eY.hom) ≫ (fundTensorBraid hqg v n kX kY).hom ≫ (eY.inv ⊗ₘ eX.inv)) ≫
          (g.hom ▷ X.obj)
      have hnat := fundTensorBraid_natural_right hq hv (upWeight_le _) (upWeight_le _)
        (eY.inv ≫ g.hom ≫ eZ.hom) kX
      have h1 : (X.obj ◁ g.hom) ≫ (eX.hom ⊗ₘ eZ.hom) =
          (eX.hom ⊗ₘ eY.hom) ≫ (fundTensorObj hq' n kX ◁ (eY.inv ≫ g.hom ≫ eZ.hom)) := by
        rw [tensorHom_def, tensorHom_def, whisker_exchange_assoc, Category.assoc,
          ← whiskerLeft_comp, ← whiskerLeft_comp, Iso.hom_inv_id_assoc]
      have h2 : ((eY.inv ≫ g.hom ≫ eZ.hom) ▷ fundTensorObj hq' n kX) ≫
          (eZ.inv ⊗ₘ eX.inv) = (eY.inv ⊗ₘ eX.inv) ≫ (g.hom ▷ X.obj) := by
        rw [tensorHom_def', tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
          ← comp_whiskerRight, Category.assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, comp_whiskerRight]
      rw [← Category.assoc (X.obj ◁ g.hom), h1, Category.assoc, Category.assoc,
        ← Category.assoc (_ ◁ (eY.inv ≫ g.hom ≫ eZ.hom)), hnat, Category.assoc, h2]
      simp only [Category.assoc]; rfl
    braiding_naturality_left := fun {X Y} f Z ↦ by
      apply ObjectProperty.hom_ext
      let eX := repSLnToFundTensorIso hqg n X
      let eY := repSLnToFundTensorIso hqg n Y
      let eZ := repSLnToFundTensorIso hqg n Z
      let kX := upWeight (repSLnStrands hqg n X)
      let kY := upWeight (repSLnStrands hqg n Y)
      let kZ := upWeight (repSLnStrands hqg n Z)
      -- Unfold `repSLnBraiding` and full-subcategory `.hom` on whiskering and composition.
      change (f.hom ▷ Z.obj) ≫ (eY.hom ⊗ₘ eZ.hom) ≫ (fundTensorBraid hqg v n kY kZ).hom ≫
          (eZ.inv ⊗ₘ eY.inv) =
        ((eX.hom ⊗ₘ eZ.hom) ≫ (fundTensorBraid hqg v n kX kZ).hom ≫ (eZ.inv ⊗ₘ eX.inv)) ≫
          (Z.obj ◁ f.hom)
      have hnat := fundTensorBraid_natural_left hq hv (upWeight_le _) (upWeight_le _)
        (eX.inv ≫ f.hom ≫ eY.hom) kZ
      have h1 : (f.hom ▷ Z.obj) ≫ (eY.hom ⊗ₘ eZ.hom) =
          (eX.hom ⊗ₘ eZ.hom) ≫ ((eX.inv ≫ f.hom ≫ eY.hom) ▷ fundTensorObj hq' n kZ) := by
        rw [tensorHom_def', tensorHom_def', ← whisker_exchange_assoc, Category.assoc,
          ← comp_whiskerRight, ← comp_whiskerRight, Iso.hom_inv_id_assoc]
      have h2 : (fundTensorObj hq' n kZ ◁ (eX.inv ≫ f.hom ≫ eY.hom)) ≫
          (eZ.inv ⊗ₘ eY.inv) = (eZ.inv ⊗ₘ eX.inv) ≫ (Z.obj ◁ f.hom) := by
        rw [tensorHom_def, tensorHom_def, Category.assoc, whisker_exchange_assoc,
          ← whiskerLeft_comp, Category.assoc, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, whiskerLeft_comp]
      rw [← Category.assoc (f.hom ▷ Z.obj), h1, Category.assoc, Category.assoc,
        ← Category.assoc ((eX.inv ≫ f.hom ≫ eY.hom) ▷ _), hnat, Category.assoc, h2]
      simp only [Category.assoc]; rfl
    hexagon_forward := fun X Y Z ↦ by
      apply ObjectProperty.hom_ext
      let eX := repSLnToFundTensorIso hqg n X
      let eY := repSLnToFundTensorIso hqg n Y
      let eZ := repSLnToFundTensorIso hqg n Z
      let kX := upWeight (repSLnStrands hqg n X)
      let kY := upWeight (repSLnStrands hqg n Y)
      let kZ := upWeight (repSLnStrands hqg n Z)
      let pYZ := fundTensorPrependIso hq' n kY kZ
      let eYZ : (Y ⊗ Z).obj ≅ fundTensorObj hq' n (finPrepend kY kZ) :=
        (eY ⊗ᵢ eZ) ≪≫ pYZ.symm
      have hXYZ := repSLnBraiding_eq_of_iso hq hv (upWeight_le _)
        (finPrepend_le (upWeight_le _) (upWeight_le _)) eX eYZ
      have hXY := repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eX eY
      have hXZ := repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eX eZ
      -- Unfold full-subcategory `.hom` on associators, whiskering, and composition.
      change (α_ X.obj Y.obj Z.obj).hom ≫
          (repSLnBraiding hqg v n X (Y ⊗ Z)).hom.hom ≫ (α_ Y.obj Z.obj X.obj).hom =
        ((repSLnBraiding hqg v n X Y).hom.hom ▷ Z.obj) ≫ (α_ Y.obj X.obj Z.obj).hom ≫
          (Y.obj ◁ (repSLnBraiding hqg v n X Z).hom.hom)
      rw [hXYZ, hXY, hXZ, fundTensorBraid_prepend_right hqg v kX kY kZ]
      simp only [eYZ, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        tensorIso_hom, tensorIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      have h1 : (eX.hom ⊗ₘ ((eY.hom ⊗ₘ eZ.hom) ≫ pYZ.inv)) ≫
          (fundTensorObj hq' n kX ◁ pYZ.hom) = eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom) := by
        rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, ← tensorHom_def]
      have h2 : (pYZ.inv ▷ fundTensorObj hq' n kX) ≫
          ((pYZ.hom ≫ (eY.inv ⊗ₘ eZ.inv)) ⊗ₘ eX.inv) = (eY.inv ⊗ₘ eZ.inv) ⊗ₘ eX.inv := by
        rw [tensorHom_def, ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc, ← tensorHom_def]
      rw [← Category.assoc (eX.hom ⊗ₘ _), h1, ← Category.assoc (pYZ.inv ▷ _), h2]
      have hL : (α_ X.obj Y.obj Z.obj).hom ≫ (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) =
          ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) ≫
            (α_ (fundTensorObj hq' n kX) (fundTensorObj hq' n kY)
              (fundTensorObj hq' n kZ)).hom := by rw [associator_naturality]
      have hR : ((eY.inv ⊗ₘ eZ.inv) ⊗ₘ eX.inv) ≫ (α_ Y.obj Z.obj X.obj).hom =
          (α_ (fundTensorObj hq' n kY) (fundTensorObj hq' n kZ) (fundTensorObj hq' n kX)).hom ≫
            (eY.inv ⊗ₘ (eZ.inv ⊗ₘ eX.inv)) := by rw [associator_naturality]
      rw [← Category.assoc (α_ X.obj Y.obj Z.obj).hom, hL, Category.assoc, hR,
        Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
      have hR_simp : (((eX.hom ⊗ₘ eY.hom) ▷ Z.obj) ≫ ((fundTensorBraid hqg v n kX kY).hom ▷ Z.obj) ≫
            ((eY.inv ⊗ₘ eX.inv) ▷ Z.obj) ≫ (α_ Y.obj X.obj Z.obj).hom ≫
            (Y.obj ◁ (eX.hom ⊗ₘ eZ.hom)) ≫ (Y.obj ◁ (fundTensorBraid hqg v n kX kZ).hom) ≫
            (Y.obj ◁ (eZ.inv ⊗ₘ eX.inv))) =
          ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) ≫
            ((fundTensorBraid hqg v n kX kY).hom ▷ fundTensorObj hq' n kZ) ≫
            (α_ (fundTensorObj hq' n kY) (fundTensorObj hq' n kX) (fundTensorObj hq' n kZ)).hom ≫
            (fundTensorObj hq' n kY ◁ (fundTensorBraid hqg v n kX kZ).hom) ≫
            (eY.inv ⊗ₘ (eZ.inv ⊗ₘ eX.inv)) := by
        have hstep1 : ((eX.hom ⊗ₘ eY.hom) ▷ Z.obj) ≫ ((fundTensorBraid hqg v n kX kY).hom ▷ Z.obj) ≫
            ((eY.inv ⊗ₘ eX.inv) ▷ Z.obj) =
            ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) ≫ ((fundTensorBraid hqg v n kX kY).hom ▷ _) ≫
              ((eY.inv ⊗ₘ eX.inv) ⊗ₘ eZ.inv) := by
          rw [← tensorHom_id, ← tensorHom_id, ← tensorHom_id, ← tensorHom_id,
            MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.comp_id, Category.id_comp, Category.id_comp, Iso.hom_inv_id]
        rw [reassoc_of% hstep1]
        congr 1; congr 1
        rw [associator_naturality_assoc]
        have hstep2 : (eY.inv ⊗ₘ (eX.inv ⊗ₘ eZ.inv)) ≫ (Y.obj ◁ (eX.hom ⊗ₘ eZ.hom)) =
            eY.inv ▷ (fundTensorObj hq' n kX ⊗ fundTensorObj hq' n kZ) := by
          rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp,
            MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
            tensorHom_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]
        rw [reassoc_of% hstep2, ← whisker_exchange_assoc, ← tensorHom_def]
      exact hR_simp.symm
    hexagon_reverse := fun X Y Z ↦ by
      apply ObjectProperty.hom_ext
      let eX := repSLnToFundTensorIso hqg n X
      let eY := repSLnToFundTensorIso hqg n Y
      let eZ := repSLnToFundTensorIso hqg n Z
      let kX := upWeight (repSLnStrands hqg n X)
      let kY := upWeight (repSLnStrands hqg n Y)
      let kZ := upWeight (repSLnStrands hqg n Z)
      let pXY := fundTensorPrependIso hq' n kX kY
      let eXY : (X ⊗ Y).obj ≅ fundTensorObj hq' n (finPrepend kX kY) :=
        (eX ⊗ᵢ eY) ≪≫ pXY.symm
      have hXYZ := repSLnBraiding_eq_of_iso hq hv
        (finPrepend_le (upWeight_le _) (upWeight_le _)) (upWeight_le _) eXY eZ
      have hYZ := repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eY eZ
      have hXZ := repSLnBraiding_eq_of_iso hq hv (upWeight_le _) (upWeight_le _) eX eZ
      -- Unfold full-subcategory `.hom` on associators, whiskering, and composition.
      change (α_ X.obj Y.obj Z.obj).inv ≫
          (repSLnBraiding hqg v n (X ⊗ Y) Z).hom.hom ≫ (α_ Z.obj X.obj Y.obj).inv =
        (X.obj ◁ (repSLnBraiding hqg v n Y Z).hom.hom) ≫ (α_ X.obj Z.obj Y.obj).inv ≫
          ((repSLnBraiding hqg v n X Z).hom.hom ▷ Y.obj)
      rw [hXYZ, hYZ, hXZ, fundTensorBraid_prepend_left hqg v kX kY kZ]
      simp only [eXY, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        tensorIso_hom, tensorIso_inv, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      have h1 : (((eX.hom ⊗ₘ eY.hom) ≫ pXY.inv) ⊗ₘ eZ.hom) ≫
          (pXY.hom ▷ fundTensorObj hq' n kZ) = (eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom := by
        rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, ← tensorHom_def']
      have h2 : (fundTensorObj hq' n kZ ◁ pXY.inv) ≫
          (eZ.inv ⊗ₘ (pXY.hom ≫ (eX.inv ⊗ₘ eY.inv))) = eZ.inv ⊗ₘ (eX.inv ⊗ₘ eY.inv) := by
        rw [tensorHom_def', ← whiskerLeft_comp_assoc, Iso.inv_hom_id_assoc, ← tensorHom_def']
      rw [← Category.assoc (((eX.hom ⊗ₘ eY.hom) ≫ _) ⊗ₘ eZ.hom), h1,
        ← Category.assoc (_ ◁ pXY.inv), h2]
      have hL : (α_ X.obj Y.obj Z.obj).inv ≫ ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) =
          (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) ≫
            (α_ (fundTensorObj hq' n kX) (fundTensorObj hq' n kY)
              (fundTensorObj hq' n kZ)).inv := by rw [associator_inv_naturality]
      have hR : (eZ.inv ⊗ₘ (eX.inv ⊗ₘ eY.inv)) ≫ (α_ Z.obj X.obj Y.obj).inv =
          (α_ (fundTensorObj hq' n kZ) (fundTensorObj hq' n kX) (fundTensorObj hq' n kY)).inv ≫
            ((eZ.inv ⊗ₘ eX.inv) ⊗ₘ eY.inv) := by rw [associator_inv_naturality]
      rw [← Category.assoc (α_ X.obj Y.obj Z.obj).inv, hL, Category.assoc, hR,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      have hR_simp : ((X.obj ◁ (eY.hom ⊗ₘ eZ.hom)) ≫ (X.obj ◁ (fundTensorBraid hqg v n kY kZ).hom) ≫
            (X.obj ◁ (eZ.inv ⊗ₘ eY.inv)) ≫ (α_ X.obj Z.obj Y.obj).inv ≫
            ((eX.hom ⊗ₘ eZ.hom) ▷ Y.obj) ≫ ((fundTensorBraid hqg v n kX kZ).hom ▷ Y.obj) ≫
            ((eZ.inv ⊗ₘ eX.inv) ▷ Y.obj)) =
          (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) ≫
            (fundTensorObj hq' n kX ◁ (fundTensorBraid hqg v n kY kZ).hom) ≫
            (α_ (fundTensorObj hq' n kX) (fundTensorObj hq' n kZ) (fundTensorObj hq' n kY)).inv ≫
            ((fundTensorBraid hqg v n kX kZ).hom ▷ fundTensorObj hq' n kY) ≫
            ((eZ.inv ⊗ₘ eX.inv) ⊗ₘ eY.inv) := by
        have hstep1 : (X.obj ◁ (eY.hom ⊗ₘ eZ.hom)) ≫ (X.obj ◁ (fundTensorBraid hqg v n kY kZ).hom) ≫
            (X.obj ◁ (eZ.inv ⊗ₘ eY.inv)) =
            (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) ≫ (_ ◁ (fundTensorBraid hqg v n kY kZ).hom) ≫
              (eX.inv ⊗ₘ (eZ.inv ⊗ₘ eY.inv)) := by
          rw [← id_tensorHom, ← id_tensorHom, ← id_tensorHom, ← id_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
            Category.comp_id, Category.id_comp, Category.id_comp, Iso.hom_inv_id]
        rw [reassoc_of% hstep1]
        congr 1; congr 1
        rw [associator_inv_naturality_assoc]
        have hstep2 : ((eX.inv ⊗ₘ eZ.inv) ⊗ₘ eY.inv) ≫ ((eX.hom ⊗ₘ eZ.hom) ▷ Y.obj) =
            (fundTensorObj hq' n kX ⊗ fundTensorObj hq' n kZ) ◁ eY.inv := by
          rw [tensorHom_def', Category.assoc, ← comp_whiskerRight,
            MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
            tensorHom_id, id_whiskerRight, id_whiskerRight, Category.comp_id]
        rw [reassoc_of% hstep2, whisker_exchange_assoc, ← tensorHom_def']
      exact hR_simp.symm }

/-- On `repFundTensor`, the braiding `repSLnBraiding` agrees with `fundTensorBraid` via
`repFundTensorIso`. -/
theorem repSLnBraiding_repFundTensor [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let hq' := hqg.sub_inv_ne_zero
    (repSLnBraiding hqg v n (repFundTensor hq' n k) (repFundTensor hq' n l)).hom.hom =
      ((repFundTensorIso hq' n k hk).hom ⊗ₘ (repFundTensorIso hq' n l hl).hom) ≫
      (fundTensorBraid hqg v n k l).hom ≫
      ((repFundTensorIso hq' n l hl).inv ⊗ₘ (repFundTensorIso hq' n k hk).inv) :=
  repSLnBraiding_eq_of_iso hq hv hk hl
    (repFundTensorIso (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n k hk)
    (repFundTensorIso (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n l hl)

/-- On two single fundamental representations `repSLnFund k` and `repSLnFund l`, `repSLnBraiding`
reduces directly to `fundBraid k l`. -/
theorem repSLnBraiding_repSLnFund [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    {k l : ℕ} (hk0 : 0 < k) (hkn : k < n) (hl0 : 0 < l) (hln : l < n) :
    let hqg := isGenericQuantumParameter_of_transcendental hq
    let hq' := hqg.sub_inv_ne_zero
    (repSLnBraiding hqg v n (repSLnFund hq' n k hk0 hkn)
        (repSLnFund hq' n l hl0 hln)).hom.hom =
      (fundBraid hqg v n k l).hom := by
  intro hqg hq'
  let eK : (repSLnFund hq' n k hk0 hkn).obj ≅ fundTensorObj hq' n ![k] :=
    (ρ_ (fundObj hq' n k)).symm
  let eL : (repSLnFund hq' n l hl0 hln).obj ≅ fundTensorObj hq' n ![l] :=
    (ρ_ (fundObj hq' n l)).symm
  have hk : ∀ i : Fin 1, (![k] : Fin 1 → ℕ) i ≤ n := fun i ↦ by fin_cases i; dsimp; omega
  have hl : ∀ j : Fin 1, (![l] : Fin 1 → ℕ) j ≤ n := fun j ↦ by fin_cases j; dsimp; omega
  have h := repSLnBraiding_eq_of_iso hq hv hk hl eK eL
  rw [h, fundTensorBraid_succ_hom, fundTensorBraid_zero_hom, fundTensorBraidOne_succ_hom,
    fundTensorBraidOne_zero_hom]
  exact monoidal_repSLnFund_braid (fundBraid hqg v n k l).hom
theorem repSLnBraidedCategory_braiding [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {v : Kˣ} {n : ℕ} (hv : (v : K) ^ n = (u : K))
    (X Y : RepSLn (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero n) :
    letI := repSLnBraidedCategory hq hv
    (β_ X Y) = repSLnBraiding (isGenericQuantumParameter_of_transcendental hq) v n X Y := by rfl
end RepSLnBraided
end Papers.arxiv_1210_6437
