/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.HexagonRecursion

/-!
# The Yang–Baxter Equation for the Braiding of Iterated Tensor Products

If a family of isomorphisms `c i j : X i ⊗ X j ≅ X j ⊗ X i` satisfies the Yang–Baxter equation
(`IsYangBaxterFamily`), then so does the braiding `IteratedTensor.braid` built from it in
`HexagonRecursion`.

- `IteratedTensor.braidOne_comp_braid_comm`: the Yang–Baxter equation for one factor and two
  tensor products.
- `IteratedTensor.braid_comp_braid_comm`: the Yang–Baxter equation for three tensor products.

The first is proved by induction from `IteratedTensor.braidOne_comp_braidOne_comm`; the second
follows from it by the naturality criterion `IteratedTensor.braid_naturality_right` and the
hexagon identities.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace Papers.arxiv_1210_6437

variable {C : Type*} [Category* C] [MonoidalCategory C] {ι : Type*} {X : ι → C}

namespace IteratedTensor

variable (S : IteratedTensor X) {c : ∀ i j, X i ⊗ X j ≅ X j ⊗ X i}

/-- If `c` satisfies the Yang–Baxter equation, then moving one factor past two tensor products
one after the other commutes with the braiding of these two tensor products. -/
theorem braidOne_comp_braid_comm (hYB : IsYangBaxterFamily c) (i : ι) :
    ∀ {m₁ m₂ : ℕ} (k : Fin m₁ → ι) (l : Fin m₂ → ι),
      (S.braidOne c i k).hom ▷ S.obj l ≫ (α_ _ _ _).hom ≫ S.obj k ◁ (S.braidOne c i l).hom ≫
          (α_ _ _ _).inv ≫ (S.braid c k l).hom ▷ X i ≫ (α_ _ _ _).hom =
        (α_ _ _ _).hom ≫ X i ◁ (S.braid c k l).hom ≫ (α_ _ _ _).inv ≫
          (S.braidOne c i l).hom ▷ S.obj k ≫ (α_ _ _ _).hom ≫ S.obj l ◁ (S.braidOne c i k).hom
  | 0, _, k, l => by
    rw [braidOne_nil_hom, braid_nil_hom]
    trans 𝟙 _ ⊗≫ X i ◁ (S.nilIso k).hom ▷ S.obj l ⊗≫ (S.braidOne c i l).hom ⊗≫
      S.obj l ◁ (S.nilIso k).inv ▷ X i ⊗≫ 𝟙 _
    · calc _ = 𝟙 _ ⊗≫ X i ◁ (S.nilIso k).hom ▷ S.obj l ⊗≫
            ((S.nilIso k).inv ▷ (X i ⊗ S.obj l) ≫ S.obj k ◁ (S.braidOne c i l).hom) ⊗≫
            (S.nilIso k).hom ▷ S.obj l ▷ X i ⊗≫ S.obj l ◁ (S.nilIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ X i ◁ (S.nilIso k).hom ▷ S.obj l ⊗≫ 𝟙_ C ◁ (S.braidOne c i l).hom ⊗≫
            ((S.nilIso k).inv ▷ S.obj l ≫ (S.nilIso k).hom ▷ S.obj l) ▷ X i ⊗≫
            S.obj l ◁ (S.nilIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
        _ = _ := by
          rw [inv_hom_whiskerRight]
          monoidal
    · symm
      calc _ = 𝟙 _ ⊗≫ X i ◁ (S.nilIso k).hom ▷ S.obj l ⊗≫
            ((X i ⊗ S.obj l) ◁ (S.nilIso k).inv ≫ (S.braidOne c i l).hom ▷ S.obj k) ⊗≫
            S.obj l ◁ X i ◁ (S.nilIso k).hom ⊗≫ S.obj l ◁ (S.nilIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
            monoidal
        _ = 𝟙 _ ⊗≫ X i ◁ (S.nilIso k).hom ▷ S.obj l ⊗≫ (S.braidOne c i l).hom ▷ 𝟙_ C ⊗≫
            S.obj l ◁ X i ◁ ((S.nilIso k).inv ≫ (S.nilIso k).hom) ⊗≫
            S.obj l ◁ (S.nilIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
        _ = _ := by
          rw [Iso.inv_hom_id]
          monoidal
  | m₁ + 1, _, k, l => by
    have ih := braidOne_comp_braid_comm hYB i (fun j ↦ k j.succ) l
    have hA := S.braidOne_comp_braidOne_comm hYB i (k 0) l
    rw [braidOne_cons_hom, braid_cons_hom]
    trans 𝟙 _ ⊗≫ X i ◁ (S.consIso k).hom ▷ S.obj l ⊗≫
      X i ◁ X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) l).hom ⊗≫
      X i ◁ (S.braidOne c (k 0) l).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
      (S.braidOne c i l).hom ▷ X (k 0) ▷ S.obj (fun j ↦ k j.succ) ⊗≫
      S.obj l ◁ (c i (k 0)).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
      S.obj l ◁ X (k 0) ◁ (S.braidOne c i fun j ↦ k j.succ).hom ⊗≫
      S.obj l ◁ (S.consIso k).inv ▷ X i ⊗≫ 𝟙 _
    · calc _ = 𝟙 _ ⊗≫ X i ◁ (S.consIso k).hom ▷ S.obj l ⊗≫
            (c i (k 0)).hom ▷ S.obj (fun j ↦ k j.succ) ▷ S.obj l ⊗≫
            X (k 0) ◁ (S.braidOne c i fun j ↦ k j.succ).hom ▷ S.obj l ⊗≫
            ((S.consIso k).inv ▷ (X i ⊗ S.obj l) ≫ S.obj k ◁ (S.braidOne c i l).hom) ⊗≫
            (S.consIso k).hom ▷ S.obj l ▷ X i ⊗≫
            X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) l).hom ▷ X i ⊗≫
            (S.braidOne c (k 0) l).hom ▷ S.obj (fun j ↦ k j.succ) ▷ X i ⊗≫
            S.obj l ◁ (S.consIso k).inv ▷ X i ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ X i ◁ (S.consIso k).hom ▷ S.obj l ⊗≫
            (c i (k 0)).hom ▷ S.obj (fun j ↦ k j.succ) ▷ S.obj l ⊗≫
            X (k 0) ◁ (S.braidOne c i fun j ↦ k j.succ).hom ▷ S.obj l ⊗≫
            (X (k 0) ⊗ S.obj fun j ↦ k j.succ) ◁ (S.braidOne c i l).hom ⊗≫
            ((S.consIso k).inv ▷ S.obj l ≫ (S.consIso k).hom ▷ S.obj l) ▷ X i ⊗≫
            X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) l).hom ▷ X i ⊗≫
            (S.braidOne c (k 0) l).hom ▷ S.obj (fun j ↦ k j.succ) ▷ X i ⊗≫
            S.obj l ◁ (S.consIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          monoidal
        _ = 𝟙 _ ⊗≫ X i ◁ (S.consIso k).hom ▷ S.obj l ⊗≫
            (c i (k 0)).hom ▷ S.obj (fun j ↦ k j.succ) ▷ S.obj l ⊗≫
            X (k 0) ◁ ((S.braidOne c i fun j ↦ k j.succ).hom ▷ S.obj l ≫ (α_ _ _ _).hom ≫
              S.obj (fun j ↦ k j.succ) ◁ (S.braidOne c i l).hom ≫ (α_ _ _ _).inv ≫
              (S.braid c (fun j ↦ k j.succ) l).hom ▷ X i ≫ (α_ _ _ _).hom) ⊗≫
            (S.braidOne c (k 0) l).hom ▷ S.obj (fun j ↦ k j.succ) ▷ X i ⊗≫
            S.obj l ◁ (S.consIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
          rw [inv_hom_whiskerRight]
          monoidal
        _ = 𝟙 _ ⊗≫ X i ◁ (S.consIso k).hom ▷ S.obj l ⊗≫
            ((c i (k 0)).hom ▷ (S.obj (fun j ↦ k j.succ) ⊗ S.obj l) ≫
              (X (k 0) ⊗ X i) ◁ (S.braid c (fun j ↦ k j.succ) l).hom) ⊗≫
            X (k 0) ◁ (S.braidOne c i l).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
            ((X (k 0) ⊗ S.obj l) ◁ (S.braidOne c i fun j ↦ k j.succ).hom ≫
              (S.braidOne c (k 0) l).hom ▷ (S.obj (fun j ↦ k j.succ) ⊗ X i)) ⊗≫
            S.obj l ◁ (S.consIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
          rw [ih]
          monoidal
        _ = 𝟙 _ ⊗≫ X i ◁ (S.consIso k).hom ▷ S.obj l ⊗≫
            X i ◁ X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) l).hom ⊗≫
            ((c i (k 0)).hom ▷ S.obj l ≫ (α_ _ _ _).hom ≫ X (k 0) ◁ (S.braidOne c i l).hom ≫
              (α_ _ _ _).inv ≫ (S.braidOne c (k 0) l).hom ▷ X i ≫ (α_ _ _ _).hom) ▷
              S.obj (fun j ↦ k j.succ) ⊗≫
            S.obj l ◁ X (k 0) ◁ (S.braidOne c i fun j ↦ k j.succ).hom ⊗≫
            S.obj l ◁ (S.consIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange (c i (k 0)).hom, whisker_exchange (S.braidOne c (k 0) l).hom]
          monoidal
        _ = _ := by
          rw [hA]
          monoidal
    · symm
      calc _ = 𝟙 _ ⊗≫ X i ◁ (S.consIso k).hom ▷ S.obj l ⊗≫
            X i ◁ X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) l).hom ⊗≫
            X i ◁ (S.braidOne c (k 0) l).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
            ((X i ⊗ S.obj l) ◁ (S.consIso k).inv ≫ (S.braidOne c i l).hom ▷ S.obj k) ⊗≫
            S.obj l ◁ X i ◁ (S.consIso k).hom ⊗≫
            S.obj l ◁ (c i (k 0)).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
            S.obj l ◁ X (k 0) ◁ (S.braidOne c i fun j ↦ k j.succ).hom ⊗≫
            S.obj l ◁ (S.consIso k).inv ▷ X i ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ X i ◁ (S.consIso k).hom ▷ S.obj l ⊗≫
            X i ◁ X (k 0) ◁ (S.braid c (fun j ↦ k j.succ) l).hom ⊗≫
            X i ◁ (S.braidOne c (k 0) l).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
            (S.braidOne c i l).hom ▷ (X (k 0) ⊗ S.obj fun j ↦ k j.succ) ⊗≫
            S.obj l ◁ X i ◁ ((S.consIso k).inv ≫ (S.consIso k).hom) ⊗≫
            S.obj l ◁ (c i (k 0)).hom ▷ S.obj (fun j ↦ k j.succ) ⊗≫
            S.obj l ◁ X (k 0) ◁ (S.braidOne c i fun j ↦ k j.succ).hom ⊗≫
            S.obj l ◁ (S.consIso k).inv ▷ X i ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
        _ = _ := by
          rw [Iso.inv_hom_id]
          monoidal

/-- If `c` satisfies the Yang–Baxter equation, then so does the braiding of tensor products built
from it: on `S.obj k₁ ⊗ S.obj k₂ ⊗ S.obj k₃`, exchanging the first two blocks, then the last two,
then the first two is exchanging the last two, then the first two, then the last two. -/
theorem braid_comp_braid_comm (hYB : IsYangBaxterFamily c) {m₁ m₂ m₃ : ℕ} (k₁ : Fin m₁ → ι)
    (k₂ : Fin m₂ → ι) (k₃ : Fin m₃ → ι) :
    (S.braid c k₁ k₂).hom ▷ S.obj k₃ ≫ (α_ _ _ _).hom ≫ S.obj k₂ ◁ (S.braid c k₁ k₃).hom ≫
        (α_ _ _ _).inv ≫ (S.braid c k₂ k₃).hom ▷ S.obj k₁ ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ S.obj k₁ ◁ (S.braid c k₂ k₃).hom ≫ (α_ _ _ _).inv ≫
        (S.braid c k₁ k₃).hom ▷ S.obj k₂ ≫ (α_ _ _ _).hom ≫ S.obj k₃ ◁ (S.braid c k₁ k₂).hom := by
  have hg : ∀ i, X i ◁ ((S.prependIso k₂ k₃).inv ≫ (S.braid c k₂ k₃).hom ≫
        (S.prependIso k₃ k₂).hom) ≫ (S.braidOne c i (tuplePrepend k₃ k₂)).hom =
      (S.braidOne c i (tuplePrepend k₂ k₃)).hom ≫ ((S.prependIso k₂ k₃).inv ≫
        (S.braid c k₂ k₃).hom ≫ (S.prependIso k₃ k₂).hom) ▷ X i := fun i ↦ by
    have hB := congrArg (fun g ↦ (α_ (X i) (S.obj k₂) (S.obj k₃)).inv ≫ g)
      (S.braidOne_comp_braid_comm hYB i k₂ k₃)
    simp only [Iso.inv_hom_id_assoc] at hB
    rw [← cancel_epi (X i ◁ (S.prependIso k₂ k₃).hom)]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_hom_inv_assoc]
    rw [S.braidOne_tuplePrepend c i k₃ k₂, reassoc_of% S.braidOne_tuplePrepend c i k₂ k₃,
      hom_inv_whiskerRight_assoc, reassoc_of% hB.symm]
    simp only [Iso.hom_inv_id_assoc]
  have hnat := S.braid_naturality_right c _ hg k₁
  rw [← cancel_epi (S.obj k₁ ◁ (S.prependIso k₂ k₃).hom)] at hnat
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, whiskerLeft_hom_inv_assoc]
    at hnat
  rw [S.braid_tuplePrepend_right c k₁ k₃ k₂, reassoc_of% S.braid_tuplePrepend_right c k₁ k₂ k₃,
    hom_inv_whiskerRight_assoc] at hnat
  rw [← cancel_epi (α_ (S.obj k₁) (S.obj k₂) (S.obj k₃)).inv,
    ← cancel_mono (α_ (S.obj k₃) (S.obj k₂) (S.obj k₁)).inv,
    ← cancel_mono ((S.prependIso k₃ k₂).hom ▷ S.obj k₁)]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc] using hnat.symm

end IteratedTensor

end Papers.arxiv_1210_6437
