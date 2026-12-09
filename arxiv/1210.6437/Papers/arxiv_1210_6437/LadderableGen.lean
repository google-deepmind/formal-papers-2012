/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderableDual

/-!
# Ladderability of Elementary Web Generators

Proves `isLadderable_webGen` showing that all six elementary web generators (`merge`, `split`,
`tagUpL`, `tagDownL`, `ev`, `coev`) conjugated by `spiderUpIso` are `IsLadderable`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section LadderableGen

variable {K : Type u} [Field K] {q : K}

private theorem merge0n_eq_webGen_merge {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    Spider.merge0n K q n k l (by omega) =
      ((eqToIso (Spider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq l hl (by omega))).hom) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
      (eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl).symm).hom := by
  -- Unfold `Spider.merge0n` and align `(Spider.strandObj _).as` with `FreeSpider.strandObj`.
  change (toSpider K q n).map (FreeSpider.merge0n K n k l (by omega)) = _
  have h1 : ¬ k = 0 := by omega
  have h2 : ¬ l = 0 := by omega
  have hfree : FreeSpider.merge0n K n k l (by omega) =
      ((eqToIso (FreeSpider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
        (eqToIso (FreeSpider.strandObj_up_eq l hl (by omega))).hom) ≫
      FreeSpider.merge k l hk hl hkl ≫
      (eqToIso (FreeSpider.strandObj_up_eq (k + l) (by omega) hkl).symm).hom := by
    unfold FreeSpider.merge0n
    simp only [h1, h2, hkl, ↓reduceDIte]
  rw [hfree, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    toSpider_map_tensor_eqToIso]
  simp only [eqToIso.hom, eqToHom_map]
  rfl

private theorem isLadderable_webGen_merge {n k l : ℕ} (hq : IsGenericQuantumParameter q)
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    IsLadderable K q n
      (upWeight [Strand.up (n := n) k hk (by omega), Strand.up (n := n) l hl (by omega)])
      (upWeight [Strand.up (n := n) (k + l) (by omega) hkl])
      ((spiderUpIso hq [Strand.up k hk (by omega), Strand.up l hl (by omega)]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
        (spiderUpIso hq [Strand.up (k + l) (by omega) hkl]).hom) := by
  let u : Fin 2 → ℕ := finCons k (finCons l Fin.elim0)
  let v : Fin 1 → ℕ := finCons (k + l) Fin.elim0
  have hu_eq : upWeight [Strand.up (n := n) k hk (by omega),
      Strand.up (n := n) l hl (by omega)] = u := by
    ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
    cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega
  have hv_eq : upWeight [Strand.up (n := n) (k + l) (by omega) hkl] = v := by
    ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
    cases i with | zero => rfl | succ _ => omega
  have hcast := isLadderable_of_cast (K := K) (q := q) (n := n) rfl rfl
    (fun i ↦ congrFun hu_eq.symm i) (fun i ↦ congrFun hv_eq.symm i)
    (isLadderable_merge_two (K := K) (q := q) (n := n) k l (by omega))
  have hgen_m : ∀ {A B C A' B' C' : Spider K q n}
      (hA : A' = A) (hB : B' = B) (hC : C' = C) (m : A ⊗ B ⟶ C)
      (hm_rhs : (A ⊗ B ⊗ 𝟙_ (Spider K q n)) ⟶ C ⊗ 𝟙_ (Spider K q n)),
      hm_rhs = (α_ A B (𝟙_ (Spider K q n))).inv ≫ (m ▷ 𝟙_ (Spider K q n)) →
      (α_ A' B' (𝟙_ (Spider K q n))).inv ≫
        ((((eqToIso hA).hom ⊗ₘ (eqToIso hB).hom) ≫ m ≫ (eqToIso hC.symm).hom) ▷
          𝟙_ (Spider K q n)) =
      ((eqToIso hA).hom ⊗ₘ ((eqToIso hB).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
        hm_rhs ≫ ((eqToIso hC.symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) := by
    intro A B C A' B' C' hA hB hC m hm_rhs hmr
    subst hA hB hC hmr
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
      Category.id_comp, Category.comp_id]
  have hstrict : (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) =
      (α_ (Spider.up K q n k hk (by omega)) (Spider.up K q n l hl (by omega))
        (𝟙_ (Spider K q n))).inv ≫
      ((toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ▷ 𝟙_ (Spider K q n)) := by
    -- Unfold strict associator and unit whiskering as `(toSpider ∘ toFreeSpider).map`.
    change _ = (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _)) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)) ▷ ⟨[]⟩))
    have htr : StrictSpider.mkHom (.gen (.merge k l hk hl hkl)) ▷ (⟨[]⟩ : StrictSpider K n) =
        StrictSpider.mkHom (.gen (.merge k l hk hl hkl)) := by
      -- Unfold `StrictSpider` whiskering `f ▷ ⟨[]⟩` as `mkHom (.tensor _ (.id []))`.
      change StrictSpider.mkHom (.tensor (.gen (.merge k l hk hl hkl)) (.id [])) = _
      exact StrictSpider.mkHom_eq (RigidWebRel.tensor_unit_right _)
    rw [htr, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hL : (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).inv ≫
      ((α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n))) ≫
      (eqToIso (spiderUpTensorCast rfl v _ (fun i ↦ congrFun hv_eq.symm i))).hom =
      (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up) (𝟙_ (Spider K q n))).inv ≫
        (Spider.merge0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) :=
    (Category.id_comp _).trans (Category.comp_id _)
  have hR : (spiderUpIso hq [Strand.up k hk (by omega), Strand.up l hl (by omega)]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
      (spiderUpIso hq [Strand.up (k + l) (by omega) hkl]).hom =
      ((eqToIso (Spider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq l hl (by omega))).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
      ((eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl).symm).hom ⊗ₘ
        𝟙 (𝟙_ (Spider K q n))) := by
    rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]; rfl
  have hmid : (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
        (𝟙_ (Spider K q n))).inv ≫
      (Spider.merge0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) =
      ((eqToIso (Spider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq l hl (by omega))).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.merge k l hk hl hkl)))) ≫
      ((eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl).symm).hom ⊗ₘ
        𝟙 (𝟙_ (Spider K q n))) := by
    rw [merge0n_eq_webGen_merge hk hl hkl]
    exact hgen_m (Spider.strandObj_up_eq k hk (by omega))
      (Spider.strandObj_up_eq l hl (by omega))
      (Spider.strandObj_up_eq (k + l) (by omega) hkl) _ _ hstrict
  exact (hL.trans (hmid.trans hR.symm)) ▸ hcast

private theorem split0n_eq_webGen_split {n k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    Spider.split0n K q n k l (by omega) =
      (eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl)).hom ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
      ((eqToIso (Spider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq l hl (by omega)).symm).hom) := by
  -- Unfold `Spider.split0n` and align `(Spider.strandObj _).as` with `FreeSpider.strandObj`.
  change (toSpider K q n).map (FreeSpider.split0n K n k l (by omega)) = _
  have h1 : ¬ k = 0 := by omega
  have h2 : ¬ l = 0 := by omega
  have hfree : FreeSpider.split0n K n k l (by omega) =
      (eqToIso (FreeSpider.strandObj_up_eq (k + l) (by omega) hkl)).hom ≫
      FreeSpider.split k l hk hl hkl ≫
      ((eqToIso (FreeSpider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
        (eqToIso (FreeSpider.strandObj_up_eq l hl (by omega)).symm).hom) := by
    unfold FreeSpider.split0n
    simp only [h1, h2, hkl, ↓reduceDIte]
  rw [hfree, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    toSpider_map_tensor_eqToIso]
  simp only [eqToIso.hom, eqToHom_map]
  rfl

private theorem isLadderable_webGen_split {n k l : ℕ} (hq : IsGenericQuantumParameter q)
    (hk : 0 < k) (hl : 0 < l) (hkl : k + l < n) :
    IsLadderable K q n
      (upWeight [Strand.up (n := n) (k + l) (by omega) hkl])
      (upWeight [Strand.up (n := n) k hk (by omega), Strand.up (n := n) l hl (by omega)])
      ((spiderUpIso hq [Strand.up (k + l) (by omega) hkl]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
        (spiderUpIso hq [Strand.up k hk (by omega), Strand.up l hl (by omega)]).hom) := by
  let v : Fin 1 → ℕ := finCons (k + l) Fin.elim0
  let u : Fin 2 → ℕ := finCons k (finCons l Fin.elim0)
  have hv_eq : upWeight [Strand.up (n := n) (k + l) (by omega) hkl] = v := by
    ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
    cases i with | zero => rfl | succ _ => omega
  have hu_eq : upWeight [Strand.up (n := n) k hk (by omega),
      Strand.up (n := n) l hl (by omega)] = u := by
    ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
    cases i with | zero => rfl | succ i' => cases i' with | zero => rfl | succ _ => omega
  have hcast := isLadderable_of_cast (K := K) (q := q) (n := n) rfl rfl
    (fun i ↦ congrFun hv_eq.symm i) (fun i ↦ congrFun hu_eq.symm i)
    (isLadderable_split_two (K := K) (q := q) (n := n) k l (by omega))
  have hgen_s : ∀ {A B C A' B' C' : Spider K q n}
      (hA : A' = A) (hB : B' = B) (hC : C' = C) (s : C ⟶ A ⊗ B)
      (hs_rhs : C ⊗ 𝟙_ (Spider K q n) ⟶ A ⊗ B ⊗ 𝟙_ (Spider K q n)),
      hs_rhs = (s ▷ 𝟙_ (Spider K q n)) ≫ (α_ A B (𝟙_ (Spider K q n))).hom →
      (((eqToIso hC).hom ≫ s ≫ ((eqToIso hA.symm).hom ⊗ₘ (eqToIso hB.symm).hom)) ▷
          𝟙_ (Spider K q n)) ≫ (α_ A' B' (𝟙_ (Spider K q n))).hom =
      ((eqToIso hC).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫ hs_rhs ≫
        ((eqToIso hA.symm).hom ⊗ₘ ((eqToIso hB.symm).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n)))) := by
    intro A B C A' B' C' hA hB hC s hs_rhs hsr
    subst hA hB hC hsr
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
      Category.id_comp, Category.comp_id]
  have hstrict : (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) =
      ((toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ▷ 𝟙_ (Spider K q n)) ≫
      (α_ (Spider.up K q n k hk (by omega)) (Spider.up K q n l hl (by omega))
        (𝟙_ (Spider K q n))).hom := by
    -- Unfold strict associator and unit whiskering as `(toSpider ∘ toFreeSpider).map`.
    change _ = (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split k l hk hl hkl)) ▷ ⟨[]⟩)) ≫
      (toSpider K q n).map ((toFreeSpider K n).map (𝟙 _))
    have htr : StrictSpider.mkHom (.gen (.split k l hk hl hkl)) ▷ (⟨[]⟩ : StrictSpider K n) =
        StrictSpider.mkHom (.gen (.split k l hk hl hkl)) := by
      -- Unfold `StrictSpider` whiskering `f ▷ ⟨[]⟩` as `mkHom (.tensor _ (.id []))`.
      change StrictSpider.mkHom (.tensor (.gen (.split k l hk hl hkl)) (.id [])) = _
      exact StrictSpider.mkHom_eq (RigidWebRel.tensor_unit_right _)
    rw [htr, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hL : (eqToIso (spiderUpTensorCast rfl v _ (fun i ↦ congrFun hv_eq.symm i))).inv ≫
      ((Spider.split0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).hom) ≫
      (eqToIso (spiderUpTensorCast rfl u _ (fun i ↦ congrFun hu_eq.symm i))).hom =
      (Spider.split0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) ≫
        (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up)
          (𝟙_ (Spider K q n))).hom :=
    (Category.id_comp _).trans (Category.comp_id _)
  have hR : (spiderUpIso hq [Strand.up (k + l) (by omega) hkl]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
      (spiderUpIso hq [Strand.up k hk (by omega), Strand.up l hl (by omega)]).hom =
      ((eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl)).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
      ((eqToIso (Spider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq l hl (by omega)).symm).hom ⊗ₘ
          𝟙 (𝟙_ (Spider K q n)))) := by
    rw [spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]; rfl
  have hmid : (Spider.split0n K q n k l (by omega) ▷ 𝟙_ (Spider K q n)) ≫
      (α_ (Spider.strandObj K q n k .up) (Spider.strandObj K q n l .up) (𝟙_ (Spider K q n))).hom =
      ((eqToIso (Spider.strandObj_up_eq (k + l) (by omega) hkl)).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.split k l hk hl hkl)))) ≫
      ((eqToIso (Spider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
        ((eqToIso (Spider.strandObj_up_eq l hl (by omega)).symm).hom ⊗ₘ
          𝟙 (𝟙_ (Spider K q n)))) := by
    rw [split0n_eq_webGen_split hk hl hkl]
    exact hgen_s (Spider.strandObj_up_eq k hk (by omega))
      (Spider.strandObj_up_eq l hl (by omega))
      (Spider.strandObj_up_eq (k + l) (by omega) hkl) _ _ hstrict
  exact (hL.trans (hmid.trans hR.symm)) ▸ hcast

private theorem isLadderable_webGen_tagUpL {n k : ℕ} (hq : IsGenericQuantumParameter q)
    (hk : 0 < k) (hkn : k < n) :
    IsLadderable K q n
      (upWeight [Strand.up k hk hkn])
      (upWeight [Strand.down (n - k) (by omega) (by omega)])
      ((spiderUpIso hq [Strand.up k hk hkn]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.tagUpL k hk hkn)))) ≫
        (spiderUpIso hq [Strand.down (n - k) (by omega) (by omega)]).hom) := by
  have hnk : n - (n - k) = k := Nat.sub_sub_self hkn.le
  have hw_eq : upWeight [Strand.up k hk hkn] =
      upWeight [Strand.down (n - k) (by omega) (by omega)] := by
    ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
    cases i with
    | zero => simp [upWeight, strandUpWeight, Strand.up, Strand.down, hnk]
    | succ _ => omega
  have h1 : (spiderUpIso hq [Strand.up k hk hkn]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.tagUpL k hk hkn)))) ≫
      (spiderUpIso hq [Strand.down (n - k) (by omega) (by omega)]).hom =
      (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := by
    have hstep : (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ≫
        Spider.tagUpL K q n k hk hkn ≫
        Spider.tagDownR K q n (n - k) (by omega) (by omega) ≫
        (eqToIso (Spider.strandObj_up_eq (n - (n - k)) (by omega) (by omega)).symm).hom =
        (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hnk.symm)).hom := by
      have hmid :
          (eqToIso (Spider.strandObj_up_eq (n - (n - k)) (by omega) (by omega)).symm).hom =
          (eqToIso (spider_up_eq_of_eq hnk (by omega) (by omega) hk hkn)).hom ≫
          (eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ≫
          (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hnk.symm)).hom := by
        simp only [eqToIso.hom, eqToHom_trans]
      rw [hmid, ← Category.assoc (Spider.tagDownR _ _ _ _ _ _),
        ← Category.assoc (Spider.tagUpL _ _ _ _ _ _),
        Spider.cancel_tags (K := K) (q := q) (n := n) hq k hk hkn,
        Category.id_comp, eqToIso.hom, eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    have hwh := congrArg (· ▷ 𝟙_ (Spider K q n)) hstep
    simp only [MonoidalCategory.comp_whiskerRight] at hwh
    have hcast_r : (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hnk.symm)).hom ▷
        𝟙_ (Spider K q n) = (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := by
      have hgen : ∀ {a b : ℕ} (hab : a = b),
          (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up) hab)).hom ▷
            𝟙_ (Spider K q n) =
          (eqToIso (congrArg (fun c ↦ Spider.strandObj K q n c .up ⊗ 𝟙_ (Spider K q n))
            hab)).hom := by
        intro a b hab; subst hab; simp
      exact hgen hnk.symm
    have hgen_t : ∀ (f : (toSpider K q n).obj (FreeSpider.ofList K n [Strand.up k hk hkn]) ⟶
          (toSpider K q n).obj (FreeSpider.ofList K n
            [Strand.down (n - k) (by omega) (by omega)])),
        f = Spider.tagUpL K q n k hk hkn ▷ 𝟙_ (Spider K q n) →
        (spiderUpIso hq [Strand.up k hk hkn]).inv ≫ f ≫
          (spiderUpIso hq [Strand.down (n - k) (by omega) (by omega)]).hom =
        (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := fun f hf ↦ by
      rw [hf, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
      -- Unfold `spiderStrandIso` on `.up` / `.down` inside `spiderUpIso_cons`.
      change ((eqToIso (Spider.strandObj_up_eq k hk hkn)).hom ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
        (Spider.tagUpL K q n k hk hkn ▷ 𝟙_ (Spider K q n)) ≫
        ((Spider.tagDownR K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (Spider.strandObj_up_eq (n - (n - k)) (by omega) (by omega)).symm).hom) ⊗ₘ
          𝟙 (𝟙_ (Spider K q n))) = _
      simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight,
        Category.assoc] using hwh.trans hcast_r
    exact hgen_t _ (spider_whiskerRight_unit_11 (K := K) (q := q)
      (Spider.tagUpL K q n k hk hkn)).symm
  rw [h1]
  simpa using isLadderable_of_cast (K := K) (q := q) (n := n) rfl rfl
    (fun _ ↦ rfl) (fun i ↦ congrFun hw_eq i)
    (IsLadderable.id (K := K) (q := q) (n := n) (upWeight_le [Strand.up k hk hkn]))

private theorem isLadderable_webGen_tagDownL {n k : ℕ} (hq : IsGenericQuantumParameter q)
    (hk : 0 < k) (hkn : k < n) :
    IsLadderable K q n
      (upWeight [Strand.down k hk hkn])
      (upWeight [Strand.up (n - k) (by omega) (by omega)])
      ((spiderUpIso hq [Strand.down k hk hkn]).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map
          (StrictSpider.mkHom (.gen (.tagDownL k hk hkn)))) ≫
        (spiderUpIso hq [Strand.up (n - k) (by omega) (by omega)]).hom) := by
  have hw_eq : upWeight [Strand.down k hk hkn] =
      upWeight [Strand.up (n - k) (by omega) (by omega)] := by
    ext ⟨i, hi⟩; dsimp only [List.length_cons, List.length_nil] at hi
    cases i with | zero => rfl | succ _ => omega
  have h1 : (spiderUpIso hq [Strand.down k hk hkn]).inv ≫
      (toSpider K q n).map ((toFreeSpider K n).map
        (StrictSpider.mkHom (.gen (.tagDownL k hk hkn)))) ≫
      (spiderUpIso hq [Strand.up (n - k) (by omega) (by omega)]).hom =
      ((-1 : K) ^ (k * (n - k))) •
        (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := by
    have hstep : (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
        Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
        (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
          hk hkn)).hom ≫
        Spider.tagDownL K q n k hk hkn ≫
        (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom =
        ((-1 : K) ^ (k * (n - k))) • 𝟙 (Spider.strandObj K q n (n - k) .up) := by
      rw [Spider.switch_down (K := K) (q := q) (n := n) k hk hkn]
      simp only [Linear.smul_comp, Linear.comp_smul]
      congr 1
      have htagR : (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
          hk hkn)).hom ≫ Spider.tagDownR K q n k hk hkn =
          Spider.tagDownR K q n (n - (n - k)) (by omega) (by omega) ≫
          (eqToIso (spider_up_eq_of_eq (Nat.sub_sub_self (by omega : n - k ≤ n))
            (by omega) (by omega) (by omega) (by omega))).hom := by
        rw [Spider.tagDownR_eq_of_eq (K := K) (q := q) (n := n)
          (Nat.sub_sub_self hkn.le) (by omega) (by omega) hk hkn]
        simp only [Category.assoc, eqToIso.hom, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← Category.assoc (eqToIso _).hom (Spider.tagDownR _ _ _ _ _ _),
        htagR, ← Category.assoc (Spider.tagUpL _ _ _ _ _ _)
          (Spider.tagDownR _ _ _ _ _ _ ≫ (eqToIso _).hom),
        Spider.cancel_tags (K := K) (q := q) (n := n) hq (n - k) (by omega) (by omega),
        Category.id_comp, eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl]
    have hwh := congrArg (· ▷ 𝟙_ (Spider K q n)) hstep
    simp only [MonoidalCategory.comp_whiskerRight, MonoidalLinear.smul_whiskerRight,
      MonoidalCategory.id_whiskerRight] at hwh
    have hgen_t : ∀ (f : (toSpider K q n).obj (FreeSpider.ofList K n [Strand.down k hk hkn]) ⟶
          (toSpider K q n).obj (FreeSpider.ofList K n
            [Strand.up (n - k) (by omega) (by omega)])),
        f = Spider.tagDownL K q n k hk hkn ▷ 𝟙_ (Spider K q n) →
        (spiderUpIso hq [Strand.down k hk hkn]).inv ≫ f ≫
          (spiderUpIso hq [Strand.up (n - k) (by omega) (by omega)]).hom =
        ((-1 : K) ^ (k * (n - k))) •
          (eqToIso (congrArg (spiderUpTensor K q n) hw_eq)).hom := fun f hf ↦ by
      rw [hf, spiderUpIso_cons, spiderUpIso_cons, spiderUpIso_nil]
      -- Unfold `spiderStrandIso` on `.down` / `.up` inside `spiderUpIso_cons`.
      change (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
          Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
        (Spider.tagDownL K q n k hk hkn ▷ 𝟙_ (Spider K q n)) ≫
        ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
          𝟙 (𝟙_ (Spider K q n))) = _
      have hgoal : (((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ≫
          Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
          (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
            hk hkn)).hom) ⊗ₘ 𝟙 (𝟙_ (Spider K q n))) ≫
        (Spider.tagDownL K q n k hk hkn ▷ 𝟙_ (Spider K q n)) ≫
        ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom ⊗ₘ
          𝟙 (𝟙_ (Spider K q n))) =
        ((-1 : K) ^ (k * (n - k))) •
          𝟙 (Spider.strandObj K q n (n - k) .up ⊗ 𝟙_ (Spider K q n)) := by
        simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.comp_whiskerRight,
          Category.assoc] using hwh
      exact hgoal
    exact hgen_t _ (spider_whiskerRight_unit_11 (K := K) (q := q)
      (Spider.tagDownL K q n k hk hkn)).symm
  rw [h1]
  have hid := (IsLadderable.id (K := K) (q := q) (n := n)
    (upWeight_le [Strand.down k hk hkn])).smul ((-1 : K) ^ (k * (n - k)))
  simpa [Linear.smul_comp] using isLadderable_of_cast (K := K) (q := q) (n := n) rfl rfl
    (fun _ ↦ rfl) (fun i ↦ congrFun hw_eq i) hid

/-- Every elementary web generator `g : WebGen n xs ys`, conjugated by `spiderUpIso`, is
ladderable. -/
theorem isLadderable_webGen {n : ℕ} (hq : IsGenericQuantumParameter q)
    {xs ys : List (Strand n)} (g : WebGen n xs ys) :
    IsLadderable K q n (upWeight xs) (upWeight ys)
      ((spiderUpIso hq xs).inv ≫
        (toSpider K q n).map ((toFreeSpider K n).map (StrictSpider.mkHom (.gen g))) ≫
        (spiderUpIso hq ys).hom) := by
  cases g with
  | merge k l hk hl hkl => exact isLadderable_webGen_merge hq hk hl hkl
  | split k l hk hl hkl => exact isLadderable_webGen_split hq hk hl hkl
  | tagUpL k hk hkn => exact isLadderable_webGen_tagUpL hq hk hkn
  | tagDownL k hk hkn => exact isLadderable_webGen_tagDownL hq hk hkn
  | ev s => exact isLadderable_ev hq s
  | coev s => exact isLadderable_coev hq s

end LadderableGen

end Papers.arxiv_1210_6437
