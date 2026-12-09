/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderLadders

/-!
# Tag Isomorphisms, $0$/$n$-Strand Swaps, and Single-Rung Generator Identities

Helper lemmas for **Theorem 5.3.1 (`thm:laddering`)** of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`, §5.3):

1. **Downward-to-upward tag isomorphism**: proves `Spider.cancel_tags_down` (the rigid mate of
   `Spider.cancel_tags`), constructs `Spider.tagDownIso : k⁻ ≅ (n - k)⁺`, and extends it to
   `strandToUpIso` and `spiderUpIso` converting any object of `Spider K q n` to `spiderUpTensor`.
2. **$0$/$n$-strand swap rungs**: shows that `Spider.ladderF 0 x x`, `Spider.ladderE x 0 x`,
   `Spider.ladderF x n (n - x)`, and `Spider.ladderE n x (n - x)` equal `±` the canonical
   unitor isomorphisms.
3. **Single-rung web generator formulas**: expresses every elementary web generator (`merge`,
   `split`, `tagUpL`, `tagDownL`, `ev`, `coev`) conjugated by `spiderUpIso` in terms of
   `Spider.ladderF`, `Spider.ladderE`, or scalar multiples of `𝟙`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Downward-to-upward tag isomorphism (`tagDownIso`, `strandToUpIso`, `spiderUpIso`) -/

section TagIso

variable {K : Type u} [Field K] {q : K} {n : ℕ}

private theorem eqToIso_hom_comp {C : Type*} [Category* C] {A B D : C}
    (h1 : A = B) (h2 : B = D) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom = (eqToIso (h1.trans h2)).hom := by
  subst h1 h2; simp

private theorem eqToIso_hom_comp_assoc {C : Type*} [Category* C] {A B D E : C}
    (h1 : A = B) (h2 : B = D) (f : D ⟶ E) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom ≫ f = (eqToIso (h1.trans h2)).hom ≫ f := by
  subst h1 h2; simp

private theorem eqToIso_conj_cancel {C : Type*} [Category* C] {A B D E : C}
    (h1 : A = B) (h2 : B = A) (h3 : D = E) (h4 : E = D) (f : A ⟶ D) :
    (eqToIso h1).hom ≫ ((eqToIso h2).hom ≫ f ≫ (eqToIso h3).hom) ≫ (eqToIso h4).hom = f := by
  subst h1 h3; simp

private theorem toSpider_map_eqToIso' {A B : FreeSpider K n} (h : A = B) :
    (toSpider K q n).map (eqToIso h).hom =
      (eqToIso (congrArg (toSpider K q n).obj h)).hom := by
  subst h; simp

private theorem toSpider_map_tensorHom {A₁ B₁ A₂ B₂ : FreeSpider K n}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (toSpider K q n).map (f ⊗ₘ g) = (toSpider K q n).map f ⊗ₘ (toSpider K q n).map g := rfl

private theorem toSpider_map_whiskerLeft (A : FreeSpider K n) {B C : FreeSpider K n} (f : B ⟶ C) :
    (toSpider K q n).map (A ◁ f) = (toSpider K q n).obj A ◁ (toSpider K q n).map f := rfl

private theorem toSpider_map_whiskerRight {A B : FreeSpider K n} (f : A ⟶ B) (C : FreeSpider K n) :
    (toSpider K q n).map (f ▷ C) = (toSpider K q n).map f ▷ (toSpider K q n).obj C := rfl

private theorem toSpider_map_eval (X : FreeSpider K n) :
    (toSpider K q n).map (ε_ X Xᘁ) = ε_ ((toSpider K q n).obj X) ((toSpider K q n).obj X)ᘁ :=
  (MonoidalQuotient.evaluation_rightDual_obj (I := spiderIdeal K q n) X).symm

private theorem toSpider_map_coeval (X : FreeSpider K n) :
    (toSpider K q n).map (η_ X Xᘁ) = η_ ((toSpider K q n).obj X) ((toSpider K q n).obj X)ᘁ :=
  (MonoidalQuotient.coevaluation_rightDual_obj (I := spiderIdeal K q n) X).symm

theorem Spider.strandObj_top (dir : StrandDir := .up) :
    Spider.strandObj K q n n dir = 𝟙_ (Spider K q n) :=
  congrArg (toSpider K q n).obj (FreeSpider.strandObj_top dir)

theorem Spider.strandObj_up_eq (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    Spider.strandObj K q n k .up = Spider.up K q n k hk hkn :=
  congrArg (toSpider K q n).obj (FreeSpider.strandObj_up_eq k hk hkn)

theorem Spider.strandObj_down_eq (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    Spider.strandObj K q n k .down = Spider.down K q n k hk hkn :=
  congrArg (toSpider K q n).obj (FreeSpider.strandObj_down_eq k hk hkn)

theorem Spider.up_rightDual (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (Spider.up K q n k hk hkn)ᘁ = Spider.down K q n k hk hkn := by
  change (toSpider K q n).obj ((FreeSpider.up K n k hk hkn)ᘁ) =
    (toSpider K q n).obj (FreeSpider.down K n k hk hkn)
  exact congrArg (toSpider K q n).obj (FreeSpider.up_rightDual k hk hkn)

theorem Spider.down_rightDual (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (Spider.down K q n k hk hkn)ᘁ = Spider.up K q n k hk hkn := by
  change (toSpider K q n).obj ((FreeSpider.down K n k hk hkn)ᘁ) =
    (toSpider K q n).obj (FreeSpider.up K n k hk hkn)
  exact congrArg (toSpider K q n).obj (FreeSpider.down_rightDual k hk hkn)

theorem Spider.doubleRightDual_eq (X : Spider K q n) :
    ((Xᘁ : Spider K q n)ᘁ : Spider K q n) = X := by
  rcases X with ⟨X⟩
  exact congrArg (toSpider K q n).obj (FreeSpider.doubleRightDual_eq K n X)

theorem Spider.doubleRightDual_map {X Y : Spider K q n} (f : X ⟶ Y) :
    rightAdjointMate (rightAdjointMate f) =
      (eqToIso (Spider.doubleRightDual_eq X)).hom ≫ f ≫
        (eqToIso (Spider.doubleRightDual_eq Y).symm).hom := by
  rcases X with ⟨X⟩; rcases Y with ⟨Y⟩
  obtain ⟨f, rfl⟩ := (toSpider K q n).map_surjective f
  have h1 : rightAdjointMate ((toSpider K q n).map f) =
      (toSpider K q n).map (rightAdjointMate f) :=
    MonoidalQuotient.rightAdjointMate_map (I := spiderIdeal K q n) f
  have h2 : rightAdjointMate (rightAdjointMate ((toSpider K q n).map f)) =
      (toSpider K q n).map (rightAdjointMate (rightAdjointMate f)) := by
    rw [h1]
    exact MonoidalQuotient.rightAdjointMate_map (I := spiderIdeal K q n) (rightAdjointMate f)
  rw [h2]
  have hpiv := (PivotalCategory.pivotalIso (C := FreeSpider K n)).hom.naturality f
  dsimp only [Functor.id_obj, Functor.id_map, doubleRightDualFunctor_obj,
    doubleRightDualFunctor_map] at hpiv
  have hfree : rightAdjointMate (rightAdjointMate f) =
      (eqToIso (FreeSpider.doubleRightDual_eq K n X)).hom ≫ f ≫
        (eqToIso (FreeSpider.doubleRightDual_eq K n Y).symm).hom := by
    have ha : (PivotalCategory.pivotalIso (C := FreeSpider K n)).hom.app X =
        (eqToIso (FreeSpider.doubleRightDual_eq K n X).symm).hom := rfl
    have hb : (PivotalCategory.pivotalIso (C := FreeSpider K n)).hom.app Y =
        (eqToIso (FreeSpider.doubleRightDual_eq K n Y).symm).hom := rfl
    rw [ha, hb] at hpiv
    have h3 : (eqToIso (FreeSpider.doubleRightDual_eq K n X)).hom ≫
        (eqToIso (FreeSpider.doubleRightDual_eq K n X).symm).hom ≫
        rightAdjointMate (rightAdjointMate f) =
        (eqToIso (FreeSpider.doubleRightDual_eq K n X)).hom ≫
        f ≫ (eqToIso (FreeSpider.doubleRightDual_eq K n Y).symm).hom :=
      congrArg ((eqToIso (FreeSpider.doubleRightDual_eq K n X)).hom ≫ ·) hpiv.symm
    rw [eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom, Category.id_comp] at h3
    exact h3
  rw [hfree, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    toSpider_map_eqToIso', toSpider_map_eqToIso']

theorem Spider.rightAdjointMate_eqToIso {A B : Spider K q n} (h : A = B) :
    rightAdjointMate (eqToIso h).hom =
      (eqToIso (congrArg (fun Z : Spider K q n ↦ (Zᘁ : Spider K q n)) h.symm)).hom := by
  subst h; simp

theorem spider_up_eq_of_eq {a b : ℕ} (hab : a = b) (ha : 0 < a) (han : a < n)
    (hb : 0 < b) (hbn : b < n) :
    Spider.up K q n a ha han = Spider.up K q n b hb hbn := by
  subst hab; rfl

theorem spider_down_eq_of_eq {a b : ℕ} (hab : a = b) (ha : 0 < a) (han : a < n)
    (hb : 0 < b) (hbn : b < n) :
    Spider.down K q n a ha han = Spider.down K q n b hb hbn := by
  subst hab; rfl

theorem Spider.tagUpL_eq_of_eq {a b : ℕ} (hab : a = b) (ha : 0 < a) (han : a < n)
    (hb : 0 < b) (hbn : b < n) :
    Spider.tagUpL K q n a ha han =
      (eqToIso (spider_up_eq_of_eq hab ha han hb hbn)).hom ≫
      Spider.tagUpL K q n b hb hbn ≫
      (eqToIso (spider_down_eq_of_eq (by omega)
        (by omega) (by omega) (by omega) (by omega))).hom := by
  subst hab; simp

theorem Spider.tagUpR_eq_of_eq {a b : ℕ} (hab : a = b) (ha : 0 < a) (han : a < n)
    (hb : 0 < b) (hbn : b < n) :
    Spider.tagUpR K q n a ha han =
      (eqToIso (spider_up_eq_of_eq hab ha han hb hbn)).hom ≫
      Spider.tagUpR K q n b hb hbn ≫
      (eqToIso (spider_down_eq_of_eq (by omega)
        (by omega) (by omega) (by omega) (by omega))).hom := by
  subst hab; simp

theorem Spider.tagDownL_eq_of_eq {a b : ℕ} (hab : a = b) (ha : 0 < a) (han : a < n)
    (hb : 0 < b) (hbn : b < n) :
    Spider.tagDownL K q n a ha han =
      (eqToIso (spider_down_eq_of_eq hab ha han hb hbn)).hom ≫
      Spider.tagDownL K q n b hb hbn ≫
      (eqToIso (spider_up_eq_of_eq (by omega)
        (by omega) (by omega) (by omega) (by omega))).hom := by
  subst hab; simp

theorem Spider.tagDownR_eq_of_eq {a b : ℕ} (hab : a = b) (ha : 0 < a) (han : a < n)
    (hb : 0 < b) (hbn : b < n) :
    Spider.tagDownR K q n a ha han =
      (eqToIso (spider_down_eq_of_eq hab ha han hb hbn)).hom ≫
      Spider.tagDownR K q n b hb hbn ≫
      (eqToIso (spider_up_eq_of_eq (by omega)
        (by omega) (by omega) (by omega) (by omega))).hom := by
  subst hab; simp

theorem Spider.tagUpR_eq_mate (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    Spider.tagUpR K q n k hk hkn =
      (eqToIso ((spider_up_eq_of_eq (Nat.sub_sub_self hkn.le).symm hk hkn (by omega)
          (by omega)).trans
        (Spider.down_rightDual (K := K) (q := q) (n := n) (n - (n - k))
          (by omega) (by omega)).symm)).hom ≫
      rightAdjointMate (Spider.tagUpL K q n (n - k) (by omega) (by omega)) ≫
      (eqToIso (Spider.up_rightDual (K := K) (q := q) (n := n) (n - k)
        (by omega) (by omega))).hom := by
  change (toSpider K q n).map (FreeSpider.tagUpR k hk hkn) = _
  have hfree : FreeSpider.tagUpR (K := K) (n := n) k hk hkn =
      (eqToIso ((show FreeSpider.up K n k hk hkn =
          FreeSpider.up K n (n - (n - k)) (by omega) (by omega) by
          simp [FreeSpider.up, FreeSpider.ofList, Strand.up, Nat.sub_sub_self hkn.le]).trans
        (FreeSpider.down_rightDual (K := K) (n := n) (n - (n - k))
          (by omega) (by omega)).symm)).hom ≫
      rightAdjointMate (FreeSpider.tagUpL (K := K) (n := n) (n - k) (by omega) (by omega)) ≫
      (eqToIso (FreeSpider.up_rightDual (K := K) (n := n) (n - k)
        (by omega) (by omega))).hom := by
    unfold FreeSpider.tagUpR
    exact congrArg (_ ≫ ·)
      (Category.comp_id (obj := FreeSpider K n)
        (rightAdjointMate (FreeSpider.tagUpL (K := K) (n := n) (n - k) (by omega) (by omega)))).symm
  rw [hfree, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    toSpider_map_eqToIso', toSpider_map_eqToIso',
    ← MonoidalQuotient.rightAdjointMate_map (I := spiderIdeal K q n)]
  rfl

theorem Spider.tagDownR_eq_mate (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    Spider.tagDownR K q n k hk hkn =
      (eqToIso ((spider_down_eq_of_eq (Nat.sub_sub_self hkn.le).symm hk hkn (by omega)
          (by omega)).trans
        (Spider.up_rightDual (K := K) (q := q) (n := n) (n - (n - k))
          (by omega) (by omega)).symm)).hom ≫
      rightAdjointMate (Spider.tagDownL K q n (n - k) (by omega) (by omega)) ≫
      (eqToIso (Spider.down_rightDual (K := K) (q := q) (n := n) (n - k)
        (by omega) (by omega))).hom := by
  change (toSpider K q n).map (FreeSpider.tagDownR k hk hkn) = _
  have hfree : FreeSpider.tagDownR (K := K) (n := n) k hk hkn =
      (eqToIso ((show FreeSpider.down K n k hk hkn =
          FreeSpider.down K n (n - (n - k)) (by omega) (by omega) by
          simp [FreeSpider.down, FreeSpider.ofList, Strand.down, Nat.sub_sub_self hkn.le]).trans
        (FreeSpider.up_rightDual (K := K) (n := n) (n - (n - k))
          (by omega) (by omega)).symm)).hom ≫
      rightAdjointMate (FreeSpider.tagDownL (K := K) (n := n) (n - k) (by omega) (by omega)) ≫
      (eqToIso (FreeSpider.down_rightDual (K := K) (n := n) (n - k)
        (by omega) (by omega))).hom := by
    unfold FreeSpider.tagDownR
    exact congrArg (_ ≫ ·)
      (Category.comp_id (obj := FreeSpider K n)
        (rightAdjointMate (FreeSpider.tagDownL (K := K) (n := n) (n - k)
          (by omega) (by omega)))).symm
  rw [hfree, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    toSpider_map_eqToIso', toSpider_map_eqToIso',
    ← MonoidalQuotient.rightAdjointMate_map (I := spiderIdeal K q n)]
  rfl

/-- Right adjoint mate of `Spider.tagDownR` is `Spider.tagDownL` (up to `eqToIso`),
by pivotality. -/
theorem Spider.rightAdjointMate_tagDownR (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    rightAdjointMate (Spider.tagDownR K q n k hk hkn) =
      (eqToIso (Spider.up_rightDual (n - k) (by omega) (by omega))).hom ≫
      Spider.tagDownL K q n (n - k) (by omega) (by omega) ≫
      (eqToIso ((spider_up_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega) hk hkn).trans
        (Spider.down_rightDual (K := K) (q := q) (n := n) k hk hkn).symm)).hom := by
  rw [Spider.tagDownR_eq_mate k hk hkn, comp_rightAdjointMate, comp_rightAdjointMate,
    Spider.rightAdjointMate_eqToIso, Spider.rightAdjointMate_eqToIso, Spider.doubleRightDual_map]
  simp only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc]

/-- Right adjoint mate of `Spider.tagUpL` is `Spider.tagUpR` (up to `eqToIso`). -/
theorem Spider.rightAdjointMate_tagUpL (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    rightAdjointMate (Spider.tagUpL K q n k hk hkn) =
      (eqToIso (Spider.down_rightDual (n - k) (by omega) (by omega))).hom ≫
      Spider.tagUpR K q n (n - k) (by omega) (by omega) ≫
      (eqToIso ((spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega) hk hkn).trans
        (Spider.up_rightDual (K := K) (q := q) (n := n) k hk hkn).symm)).hom := by
  have h := Spider.tagUpR_eq_mate (K := K) (q := q) (n := n) (n - k) (by omega) (by omega)
  have hnk : n - (n - k) = k := Nat.sub_sub_self hkn.le
  rw [Spider.tagUpL_eq_of_eq hnk (by omega) (by omega) hk hkn] at h
  have hm1 : rightAdjointMate
      ((eqToIso (spider_up_eq_of_eq hnk (by omega) (by omega) hk hkn)).hom ≫
        Spider.tagUpL K q n k hk hkn ≫
        (eqToIso (spider_down_eq_of_eq (by omega : n - k = n - (n - (n - k)))
          (by omega) (by omega) (by omega) (by omega))).hom) =
      (eqToIso (congrArg (fun Z : Spider K q n ↦ (Zᘁ : Spider K q n))
        (spider_down_eq_of_eq (by omega : n - k = n - (n - (n - k)))
          (by omega) (by omega) (by omega) (by omega)).symm)).hom ≫
      rightAdjointMate (Spider.tagUpL K q n k hk hkn) ≫
      (eqToIso (congrArg (fun Z : Spider K q n ↦ (Zᘁ : Spider K q n))
        (spider_up_eq_of_eq hnk (by omega) (by omega) hk hkn).symm)).hom := by
    rw [comp_rightAdjointMate, comp_rightAdjointMate, Spider.rightAdjointMate_eqToIso,
      Spider.rightAdjointMate_eqToIso, Category.assoc]
  rw [hm1] at h
  have h' := congrArg (fun g ↦
    (eqToIso (Spider.down_rightDual (K := K) (q := q) (n := n) (n - k) (by omega) (by omega))).hom
    ≫ g ≫
    (eqToIso ((spider_down_eq_of_eq hnk (by omega) (by omega) hk hkn).trans
      (Spider.up_rightDual (K := K) (q := q) (n := n) k hk hkn).symm)).hom) h
  simp only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id] at h'
  exact h'.symm

private theorem cancel_tags_down_aux (hq : IsGenericQuantumParameter q)
    (m : ℕ) (hm : 0 < m) (hmn : m < n) :
    Spider.tagDownR K q n (n - m) (by omega) (by omega) ≫
      Spider.tagUpL K q n (n - (n - m)) (by omega) (by omega) ≫
      (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self (by omega : n - m ≤ n))
        (by omega) (by omega) (by omega) (by omega))).hom =
      𝟙 (Spider.down K q n (n - m) (by omega) (by omega)) := by
  have hc := Spider.cancel_tags (K := K) (q := q) (n := n) hq (n - m) (by omega) (by omega)
  have hm' := congrArg rightAdjointMate hc
  rw [comp_rightAdjointMate, comp_rightAdjointMate, rightAdjointMate_id,
    Spider.rightAdjointMate_eqToIso, Spider.rightAdjointMate_tagDownR,
    Spider.rightAdjointMate_tagUpL] at hm'
  have hnm : n - (n - m) = m := Nat.sub_sub_self hmn.le
  rw [Spider.tagDownL_eq_of_eq (by omega : n - (n - (n - m)) = n - m)
      (by omega) (by omega) (by omega) (by omega),
    Spider.tagUpR_eq_of_eq hnm (by omega) (by omega) hm hmn] at hm'
  simp only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc] at hm'
  rw [Spider.switch_down (n - m) (by omega) (by omega)] at hm'
  have hup_sw' : Spider.tagUpR K q n m hm hmn =
      ((-1 : K) ^ (m * (n - m))) • Spider.tagUpL K q n m hm hmn := by
    rw [Spider.switch_up m hm hmn, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
  rw [hup_sw'] at hm'
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at hm'
  have hsign' : (-1 : K) ^ (m * (n - m)) * (-1 : K) ^ ((n - m) * (n - (n - m))) = 1 := by
    rw [hnm, Nat.mul_comm (n - m) m, ← pow_add, ← two_mul, pow_mul]; simp
  rw [hsign', one_smul] at hm'
  have hconj1 := congrArg (fun g ↦
    (eqToIso (Spider.up_rightDual (K := K) (q := q) (n := n) (n - m) (by omega)
      (by omega)).symm).hom ≫ g ≫
    (eqToIso (Spider.up_rightDual (K := K) (q := q) (n := n) (n - m) (by omega)
      (by omega))).hom) hm'
  simp only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id] at hconj1
  rw [Spider.tagUpL_eq_of_eq hnm (by omega) (by omega) hm hmn]
  simpa only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id] using hconj1

/-- Companion to Lemma 2.1(2.12): a right downward tag followed by a left upward tag cancels to
the identity on $k^-$. -/
theorem Spider.cancel_tags_down (hq : IsGenericQuantumParameter q)
    (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    Spider.tagDownR K q n k hk hkn ≫
      Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
      (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega) hk hkn)).hom =
      𝟙 (Spider.down K q n k hk hkn) := by
  have hinst := cancel_tags_down_aux (K := K) (q := q) (n := n) hq (n - k) (by omega) (by omega)
  have hnk : n - (n - k) = k := Nat.sub_sub_self hkn.le
  rw [Spider.tagDownR_eq_of_eq hnk (by omega) (by omega) hk hkn,
    Spider.tagUpL_eq_of_eq (by omega : n - (n - (n - k)) = n - k)
      (by omega) (by omega) (by omega) (by omega)] at hinst
  have hconj := congrArg (fun g ↦
    (eqToIso (spider_down_eq_of_eq hnk.symm hk hkn (by omega) (by omega))).hom ≫ g ≫
    (eqToIso (spider_down_eq_of_eq hnk (by omega) (by omega) hk hkn)).hom) hinst
  simpa only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id] using hconj

/-- Canonical isomorphism $k^- \cong (n - k)^+$ in `Spider K q n` given by `tagDownR` and
`tagUpL`. -/
@[expose]
def Spider.tagDownIso (hq : IsGenericQuantumParameter q) (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    Spider.down K q n k hk hkn ≅ Spider.up K q n (n - k) (by omega) (by omega) where
  hom := Spider.tagDownR K q n k hk hkn
  inv := Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
    (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega) hk hkn)).hom
  hom_inv_id := Spider.cancel_tags_down hq k hk hkn
  inv_hom_id := by
    have h := Spider.cancel_tags (K := K) (q := q) (n := n) hq (n - k) (by omega) (by omega)
    have hnk : n - (n - k) = k := Nat.sub_sub_self hkn.le
    rw [Spider.tagDownR_eq_of_eq hnk (by omega) (by omega) hk hkn] at h
    simpa only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc, eqToIso_refl,
      Iso.refl_hom, Category.comp_id] using h

/-- Upward weight assigned to a single oriented strand: `k⁺ ↦ k`, `k⁻ ↦ n - k`. -/
@[expose] def strandUpWeight {n : ℕ} (s : Strand n) : ℕ :=
  match s.dir with
  | .up => s.label
  | .down => n - s.label

theorem strandUpWeight_pos {n : ℕ} (s : Strand n) : 0 < strandUpWeight s := by
  cases s with | mk l hp hl d => cases d <;> simp [strandUpWeight] <;> omega

theorem strandUpWeight_lt {n : ℕ} (s : Strand n) : strandUpWeight s < n := by
  cases s with | mk l hp hl d => cases d <;> simp [strandUpWeight] <;> omega

theorem strandUpWeight_le {n : ℕ} (s : Strand n) : strandUpWeight s ≤ n :=
  (strandUpWeight_lt s).le

/-- Isomorphism converting any single oriented strand `[s]` to the upward strand
`Spider.strandObj K q n (strandUpWeight s) .up`. -/
@[expose]
def strandToUpIso (hq : IsGenericQuantumParameter q) (s : Strand n) :
    (toSpider K q n).obj (FreeSpider.ofList K n [s]) ≅
      Spider.strandObj K q n (strandUpWeight s) .up :=
  match s with
  | ⟨k, hk, hkn, .up⟩ =>
    eqToIso (Spider.strandObj_up_eq k hk hkn).symm
  | ⟨k, hk, hkn, .down⟩ =>
    Spider.tagDownIso hq k hk hkn ≪≫
      eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm

/-- Upward weight tuple of a list of oriented strands. -/
@[expose] def upWeight {n : ℕ} (xs : List (Strand n)) : Fin xs.length → ℕ :=
  fun i ↦ strandUpWeight (xs.get i)

theorem upWeight_le {n : ℕ} (xs : List (Strand n)) (i : Fin xs.length) :
    upWeight xs i ≤ n :=
  strandUpWeight_le _

/-- Canonical isomorphism converting any object `FreeSpider.ofList K n xs` in `Spider K q n` to
`spiderUpTensor K q n (upWeight xs)`. -/
def spiderUpIso (hq : IsGenericQuantumParameter q) :
    ∀ (xs : List (Strand n)),
      (toSpider K q n).obj (FreeSpider.ofList K n xs) ≅
        spiderUpTensor K q n (upWeight xs)
  | [] => Iso.refl (𝟙_ (Spider K q n))
  | s :: xs =>
    (strandToUpIso hq s ⊗ᵢ spiderUpIso hq xs)

theorem spiderUpIso_nil (hq : IsGenericQuantumParameter q) :
    spiderUpIso (K := K) (n := n) hq [] = Iso.refl (𝟙_ (Spider K q n)) := by
  rw [spiderUpIso]

theorem spiderUpIso_cons (hq : IsGenericQuantumParameter q) (s : Strand n) (xs : List (Strand n)) :
    spiderUpIso hq (s :: xs) = (strandToUpIso hq s ⊗ᵢ spiderUpIso hq xs) := by
  conv_lhs => rw [spiderUpIso]

end TagIso

/-! ### 2. Boundary unfolding helpers and $0$/$n$-strand swap rungs -/

section ZeroTopSwaps

variable {K : Type u} [Field K] {q : K} {n : ℕ}

private theorem split0n_eq_of_eq {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h1 : a₁ + b₁ ≤ n) (h2 : a₂ + b₂ ≤ n) :
    Spider.split0n K q n a₁ b₁ h1 =
      (eqToIso (by rw [ha, hb])).hom ≫
      Spider.split0n K q n a₂ b₂ h2 ≫
      ((eqToIso (by rw [ha])).hom ⊗ₘ (eqToIso (by rw [hb])).hom) := by
  subst ha hb; simp

private theorem merge0n_eq_of_eq {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (h1 : a₁ + b₁ ≤ n) (h2 : a₂ + b₂ ≤ n) :
    Spider.merge0n K q n a₁ b₁ h1 =
      ((eqToIso (by rw [ha])).hom ⊗ₘ (eqToIso (by rw [hb])).hom) ≫
      Spider.merge0n K q n a₂ b₂ h2 ≫
      (eqToIso (by rw [ha, hb])).hom := by
  subst ha hb; simp

theorem Spider.merge0n_top_eq (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l = n) :
    Spider.merge0n K q n k l hkl.le =
      ((eqToIso (Spider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq l hl (by omega))).hom) ≫
      (Spider.tagUpL K q n k hk (by omega) ▷ Spider.up K q n l hl (by omega)) ≫
      ((eqToIso ((spider_down_eq_of_eq (by omega) (by omega) (by omega) hl (by omega)).trans
        (Spider.up_rightDual l hl (by omega)).symm)).hom ▷ Spider.up K q n l hl (by omega)) ≫
      ε_ (Spider.up K q n l hl (by omega)) (Spider.up K q n l hl (by omega))ᘁ ≫
      (eqToIso (by
        rw [hkl]
        exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm)).hom := by
  change (toSpider K q n).map (FreeSpider.merge0n K n k l hkl.le) = _
  have h1 : ¬ k = 0 := by omega
  have h2 : ¬ l = 0 := by omega
  have h3 : ¬ k + l < n := by omega
  let Ul := FreeSpider.up K n l hl (by omega)
  have hfree : FreeSpider.merge0n K n k l hkl.le =
      ((eqToIso (FreeSpider.strandObj_up_eq k hk (by omega))).hom ⊗ₘ
        (eqToIso (FreeSpider.strandObj_up_eq l hl (by omega))).hom) ≫
      (FreeSpider.tagUpL k hk (by omega) ▷ Ul) ≫
      ((eqToIso (by
        have hnk : n - k = l := by omega
        exact (show FreeSpider.down K n (n - k) (by omega) (by omega) =
            FreeSpider.down K n l hl (by omega) by
            simp [FreeSpider.down, FreeSpider.ofList, Strand.down, hnk]).trans
          (FreeSpider.up_rightDual (K := K) (n := n) l hl (by omega)).symm)).hom ▷ Ul) ≫
      ε_ Ul Ulᘁ ≫
      (eqToIso (by rw [hkl]; exact (FreeSpider.strandObj_top (K := K) (n := n) .up).symm)).hom := by
    unfold FreeSpider.merge0n
    simp only [h1, h2, h3, ↓reduceDIte]
    rfl
  rw [hfree]
  simp only [CategoryTheory.Functor.map_comp, toSpider_map_tensorHom, toSpider_map_whiskerRight,
    toSpider_map_eqToIso', toSpider_map_eval]
  rfl

theorem Spider.split0n_top_eq (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (hkl : k + l = n) :
    Spider.split0n K q n k l hkl.le =
      (eqToIso (by rw [hkl]; exact Spider.strandObj_top (K := K) (q := q) (n := n))).hom ≫
      η_ (Spider.up K q n k hk (by omega)) (Spider.up K q n k hk (by omega))ᘁ ≫
      (Spider.up K q n k hk (by omega) ◁
        ((eqToIso (Spider.up_rightDual k hk (by omega))).hom ≫
          Spider.tagDownL K q n k hk (by omega) ≫
          (eqToIso (spider_up_eq_of_eq (by omega) (by omega) (by omega) hl (by omega))).hom)) ≫
      ((eqToIso (Spider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq l hl (by omega)).symm).hom) := by
  change (toSpider K q n).map (FreeSpider.split0n K n k l hkl.le) = _
  have h1 : ¬ k = 0 := by omega
  have h2 : ¬ l = 0 := by omega
  have h3 : ¬ k + l < n := by omega
  let Uk := FreeSpider.up K n k hk (by omega)
  have hfree : FreeSpider.split0n K n k l hkl.le =
      (eqToIso (by rw [hkl]; exact FreeSpider.strandObj_top (K := K) (n := n) .up)).hom ≫
      η_ Uk Ukᘁ ≫
      (Uk ◁
        ((eqToIso (FreeSpider.up_rightDual k hk (by omega))).hom ≫
          FreeSpider.tagDownL k hk (by omega) ≫
          (eqToIso (by
            have hnk : n - k = l := by omega
            simp [FreeSpider.up, FreeSpider.ofList, Strand.up, hnk])).hom)) ≫
      ((eqToIso (FreeSpider.strandObj_up_eq k hk (by omega)).symm).hom ⊗ₘ
        (eqToIso (FreeSpider.strandObj_up_eq l hl (by omega)).symm).hom) := by
    unfold FreeSpider.split0n
    simp only [h1, h2, h3, ↓reduceDIte]
    rfl
  rw [hfree]
  simp only [CategoryTheory.Functor.map_comp, toSpider_map_tensorHom, toSpider_map_whiskerLeft,
    toSpider_map_eqToIso', toSpider_map_coeval]
  have hlast : (toSpider K q n).map (eqToIso (by
      have hnk : n - k = l := by omega
      simp [FreeSpider.up, FreeSpider.ofList, Strand.up, hnk] :
      FreeSpider.up K n (n - k) (by omega) (by omega) = FreeSpider.up K n l hl (by omega))).hom =
      (eqToIso (spider_up_eq_of_eq (by omega) (by omega) (by omega) hl (by omega))).hom :=
    toSpider_map_eqToIso' _
  rw [hlast]
  rfl

/-- Canonical unitor isomorphism $0^+ \otimes x^+ \cong x^+ \otimes 0^+$ in `Spider K q n`. -/
@[expose]
def swapZeroRightIso (x : ℕ) :
    Spider.strandObj K q n 0 .up ⊗ Spider.strandObj K q n x .up ≅
      Spider.strandObj K q n x .up ⊗ Spider.strandObj K q n 0 .up :=
  (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n)) ⊗ᵢ Iso.refl _) ≪≫
    (λ_ (Spider.strandObj K q n x .up)) ≪≫
    (ρ_ (Spider.strandObj K q n x .up)).symm ≪≫
    (Iso.refl _ ⊗ᵢ (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).symm)

/-- Canonical unitor isomorphism $x^+ \otimes n^+ \cong n^+ \otimes x^+$ in `Spider K q n`. -/
@[expose]
def swapTopLeftIso (x : ℕ) :
    Spider.strandObj K q n x .up ⊗ Spider.strandObj K q n n .up ≅
      Spider.strandObj K q n n .up ⊗ Spider.strandObj K q n x .up :=
  (Iso.refl _ ⊗ᵢ eqToIso (Spider.strandObj_top (K := K) (q := q) (n := n))) ≪≫
    (ρ_ (Spider.strandObj K q n x .up)) ≪≫
    (λ_ (Spider.strandObj K q n x .up)).symm ≪≫
    ((eqToIso (Spider.strandObj_top (K := K) (q := q) (n := n))).symm ⊗ᵢ Iso.refl _)

/-- Single rung $F^{(x)} : 0^+ \otimes x^+ \to x^+ \otimes 0^+$ is the canonical unitor swap. -/
theorem Spider.ladderF_zero_left (x : ℕ) (hx : x ≤ n) :
    Spider.ladderF K q n 0 x x =
      (swapZeroRightIso (K := K) (q := q) (n := n) x).hom ≫
      ((eqToIso (by rw [Nat.zero_add])).hom ⊗ₘ (eqToIso (by rw [Nat.sub_self])).hom) := by
  rw [Spider.ladderF_def_valid ⟨Nat.zero_le _, hx, le_rfl, by omega⟩,
    split0n_eq_of_eq rfl (Nat.sub_self x) (by omega) (by omega),
    Spider.split0n_zero_right, Spider.merge0n_zero_left]
  simp only [swapZeroRightIso, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
    Iso.refl_hom, Category.assoc]
  have hgen : ∀ {A B Z₁ Z₂ X X' : Spider K q n}
      (hA : A = 𝟙_ (Spider K q n)) (hB : B = 𝟙_ (Spider K q n))
      (hZ₁ : X = Z₁) (hZ₂ : Z₂ = X) (hX' : X = X'),
      (A ◁ ((eqToIso hZ₁).hom ≫ (eqToIso (hZ₁.symm.trans hZ₂.symm)).hom ≫ (eqToIso hZ₂).hom ≫
          (ρ_ X).inv ≫ (X ◁ (eqToIso hA.symm).hom) ≫
          (𝟙 X ⊗ₘ (eqToIso (hA.trans hB.symm)).hom))) ≫
        (α_ A X B).inv ≫
        ((((eqToIso hA).hom ▷ X) ≫ (λ_ X).hom ≫ (eqToIso hX').hom) ▷ B) =
      ((eqToIso hA).hom ⊗ₘ 𝟙 X) ≫ (λ_ X).hom ≫ (ρ_ X).inv ≫
        (𝟙 X ⊗ₘ (eqToIso hA).inv) ≫
        ((eqToIso hX').hom ⊗ₘ (eqToIso (hA.trans hB.symm)).hom) := by
    intro A B Z₁ Z₂ X X' hA hB hZ₁ hZ₂ hX'
    subst hA hB hZ₁ hZ₂ hX'
    simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.tensorHom_id,
      Category.id_comp, Category.comp_id]
    monoidal
  have hinst := hgen (Spider.strandObj_zero (K := K) (q := q) (n := n))
    (show Spider.strandObj K q n (x - x) .up = 𝟙_ (Spider K q n) by
      rw [Nat.sub_self]; exact Spider.strandObj_zero (K := K) (q := q) (n := n))
    (congrArg (fun k ↦ Spider.strandObj K q n k .up) (Nat.add_sub_of_le (le_refl x)).symm)
    (congrArg (fun k ↦ Spider.strandObj K q n k .up) (Nat.add_zero x))
    (congrArg (fun k ↦ Spider.strandObj K q n k .up) (Nat.zero_add x).symm)
  simpa only [eqToIso_refl, Iso.refl_hom, Category.assoc] using hinst

/-- Single rung $E^{(x)} : x^+ \otimes 0^+ \to 0^+ \otimes x^+$ is the canonical unitor swap. -/
theorem Spider.ladderE_zero_right (x : ℕ) (hx : x ≤ n) :
    Spider.ladderE K q n x 0 x =
      (swapZeroRightIso (K := K) (q := q) (n := n) x).inv ≫
      ((eqToIso (by rw [Nat.sub_self])).hom ⊗ₘ (eqToIso (by rw [Nat.zero_add])).hom) := by
  rw [Spider.ladderE_def_valid ⟨hx, Nat.zero_le _, le_rfl, by omega⟩,
    split0n_eq_of_eq (Nat.sub_self x) rfl (by omega) (by omega),
    Spider.split0n_zero_left, Spider.merge0n_zero_right]
  simp only [swapZeroRightIso, Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv,
    Iso.refl_inv, Category.assoc]
  have hgen : ∀ {A B Z₁ Z₂ Z₃ X X' : Spider K q n}
      (hA : A = 𝟙_ (Spider K q n)) (hB : B = 𝟙_ (Spider K q n))
      (hZ₁ : X = Z₁) (hZ₂ : Z₂ = X) (hZ₃ : X = Z₃) (hX' : X = X'),
      (((eqToIso hZ₁).hom ≫ (eqToIso (hZ₁.symm.trans hZ₂.symm)).hom ≫ (eqToIso hZ₂).hom ≫
          (λ_ X).inv ≫ ((eqToIso hA.symm).hom ▷ X) ≫
          ((eqToIso (hA.trans hB.symm)).hom ⊗ₘ 𝟙 X)) ▷ A) ≫
        (α_ B X A).hom ≫
        (B ◁ ((X ◁ (eqToIso hA).hom) ≫ (ρ_ X).hom ≫ (eqToIso hZ₃).hom ≫
          (eqToIso (hZ₃.symm.trans hX')).hom)) =
      (𝟙 X ⊗ₘ (eqToIso hA).hom) ≫ (ρ_ X).hom ≫ (λ_ X).inv ≫
        ((eqToIso hA).inv ⊗ₘ 𝟙 X) ≫
        ((eqToIso (hA.trans hB.symm)).hom ⊗ₘ (eqToIso hX').hom) := by
    intro A B Z₁ Z₂ Z₃ X X' hA hB hZ₁ hZ₂ hZ₃ hX'
    subst hA hB hZ₁ hZ₂ hZ₃ hX'
    simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.tensorHom_id,
      Category.id_comp, Category.comp_id]
    monoidal
  have hinst := hgen (Spider.strandObj_zero (K := K) (q := q) (n := n))
    (show Spider.strandObj K q n (x - x) .up = 𝟙_ (Spider K q n) by
      rw [Nat.sub_self]; exact Spider.strandObj_zero (K := K) (q := q) (n := n))
    (congrArg (fun k ↦ Spider.strandObj K q n k .up) (Nat.sub_add_cancel (le_refl x)).symm)
    (congrArg (fun k ↦ Spider.strandObj K q n k .up) (Nat.zero_add x))
    (congrArg (fun k ↦ Spider.strandObj K q n k .up) (Nat.add_zero x).symm)
    (congrArg (fun k ↦ Spider.strandObj K q n k .up) (Nat.zero_add x).symm)
  simpa only [eqToIso_refl, Iso.refl_hom, Category.assoc] using hinst

private theorem rigid_zigzag_left {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {X Y : C} (f : X ⟶ Yᘁ) (g : Yᘁ ⟶ X) :
    (ρ_ X).inv ≫ (X ◁ (η_ Y Yᘁ ≫ (Y ◁ g))) ≫ (α_ X Y X).inv ≫
      (((f ▷ Y) ≫ ε_ Y Yᘁ) ▷ X) ≫ (λ_ X).hom = f ≫ g := by
  have h1 : (X ◁ (η_ Y Yᘁ ≫ (Y ◁ g))) ≫ (α_ X Y X).inv ≫ (((f ▷ Y) ≫ ε_ Y Yᘁ) ▷ X) ≫
      (λ_ X).hom =
      (f ▷ 𝟙_ C) ≫ (Yᘁ ◁ (η_ Y Yᘁ ≫ (Y ◁ g))) ≫ (α_ Yᘁ Y X).inv ≫ (ε_ Y Yᘁ ▷ X) ≫
      (λ_ X).hom := by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc,
      ← Category.assoc (α_ X Y X).inv, ← associator_inv_naturality_left, Category.assoc,
      ← Category.assoc (X ◁ _), MonoidalCategory.whisker_exchange, Category.assoc]
  rw [h1, ← Category.assoc (ρ_ X).inv, ← rightUnitor_inv_naturality, Category.assoc]
  have h2 : (ρ_ Yᘁ).inv ≫ (Yᘁ ◁ (η_ Y Yᘁ ≫ (Y ◁ g))) ≫ (α_ Yᘁ Y X).inv ≫
      (ε_ Y Yᘁ ▷ X) ≫ (λ_ X).hom = g := by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
      MonoidalCategory.whisker_exchange_assoc, leftUnitor_naturality]
    have h3 : (ρ_ Yᘁ).inv ≫ (Yᘁ ◁ η_ Y Yᘁ) ≫ (α_ Yᘁ Y Yᘁ).inv ≫ (ε_ Y Yᘁ ▷ Yᘁ) ≫
        (λ_ Yᘁ).hom = 𝟙 Yᘁ := by
      have hev := congrArg (fun m ↦ (ρ_ Yᘁ).inv ≫ m ≫ (λ_ Yᘁ).hom)
        (ExactPairing.coevaluation_evaluation Y Yᘁ)
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using hev
    simpa only [Category.assoc, Category.id_comp] using congrArg (· ≫ g) h3
  rw [h2]

private theorem rigid_zigzag_right {C : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] {X Y : C} (f : Yᘁ ⟶ X) (g : X ⟶ Yᘁ) :
    (λ_ Y).inv ≫ ((η_ Y Yᘁ ≫ (Y ◁ f)) ▷ Y) ≫ (α_ Y X Y).hom ≫
      (Y ◁ ((g ▷ Y) ≫ ε_ Y Yᘁ)) ≫ (ρ_ Y).hom =
      (λ_ Y).inv ≫ ((η_ Y Yᘁ ≫ (Y ◁ (f ≫ g))) ▷ Y) ≫
        (α_ Y Yᘁ Y).hom ≫ (Y ◁ ε_ Y Yᘁ) ≫ (ρ_ Y).hom := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]

/-- Single rung $F^{(n-x)} : x^+ \otimes n^+ \to n^+ \otimes x^+$ equals `(-1)^(x*(n-x))` times
the canonical unitor swap. -/
theorem Spider.ladderF_top_right (hq : IsGenericQuantumParameter q) (x : ℕ) (hx : x ≤ n) :
    Spider.ladderF K q n x n (n - x) =
      ((-1 : K) ^ (x * (n - x))) •
        ((swapTopLeftIso (K := K) (q := q) (n := n) x).hom ≫
          ((eqToIso (by rw [Nat.add_sub_of_le hx])).hom ⊗ₘ
            (eqToIso (by rw [Nat.sub_sub_self hx])).hom)) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [Nat.sub_zero, Nat.zero_mul, pow_zero, one_smul]
    have h0 := Spider.ladderF_zero_left (K := K) (q := q) (n := n) n le_rfl
    rw [h0]
    simp only [swapZeroRightIso, swapTopLeftIso, Iso.trans_hom, Iso.symm_hom,
      MonoidalCategory.tensorIso_hom, Iso.refl_hom, Category.assoc]
    have h01 : Spider.strandObj K q n 0 .up = 𝟙_ (Spider K q n) := Spider.strandObj_zero
    have h02 : Spider.strandObj K q n n .up = 𝟙_ (Spider K q n) := Spider.strandObj_top
    have hgen : ∀ {A B A' B' : Spider K q n}
        (hA : A = 𝟙_ (Spider K q n)) (hB : B = 𝟙_ (Spider K q n))
        (hA' : B = A') (hB' : A = B'),
        ((eqToIso hA).hom ⊗ₘ 𝟙 B) ≫ (λ_ B).hom ≫ (ρ_ B).inv ≫ (𝟙 B ⊗ₘ (eqToIso hA.symm).hom) ≫
          ((eqToIso hA').hom ⊗ₘ (eqToIso hB').hom) =
        (𝟙 A ⊗ₘ (eqToIso hB).hom) ≫ (ρ_ A).hom ≫ (λ_ A).inv ≫ ((eqToIso hB.symm).hom ⊗ₘ 𝟙 A) ≫
          ((eqToIso hA').hom ⊗ₘ (eqToIso hB').hom) := by
      intro A B A' B' hA hB hA' hB'; subst hA hB hA' hB'
      simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.tensorHom_id,
        MonoidalCategory.whiskerRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      monoidal
    exact hgen h01 h02 (by rw [Nat.zero_add]) (by rw [Nat.sub_self])
  · by_cases hxn : x = n
    · subst hxn
      simp only [Nat.sub_self, Nat.mul_zero, pow_zero, one_smul]
      rw [Spider.ladderF_def_valid ⟨le_rfl, le_rfl, by omega, by omega⟩,
        split0n_eq_of_eq (Nat.sub_self x) (by omega : x - (x - x) = x) (by omega) (by omega),
        Spider.split0n_zero_left,
        merge0n_eq_of_eq rfl (Nat.sub_self x) (by omega) (by omega),
        Spider.merge0n_zero_right]
      simp only [swapTopLeftIso, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
        Iso.refl_hom, Category.assoc]
      have hgen : ∀ {A B B' Z₁ Z₂ Z₃ A₁ A₂ : Spider K q x}
          (hA : A = 𝟙_ (Spider K q x)) (hB : B = 𝟙_ (Spider K q x)) (hB' : B' = 𝟙_ (Spider K q x))
          (hZ₁ : A = Z₁) (hZ₂ : Z₂ = A) (hZ₃ : A = Z₃) (hA₁ : A = A₁) (hA₂ : A = A₂),
          (A ◁ ((eqToIso hZ₁).hom ≫ (eqToIso (hZ₁.symm.trans hZ₂.symm)).hom ≫ (eqToIso hZ₂).hom ≫
              (λ_ A).inv ≫ ((eqToIso hB.symm).hom ▷ A) ≫
              ((eqToIso (hB.trans hB'.symm)).hom ⊗ₘ (eqToIso hA₂).hom))) ≫
            (α_ A B' A₂).inv ≫
            (((𝟙 A ⊗ₘ (eqToIso (hB'.trans hB.symm)).hom) ≫
              (A ◁ (eqToIso hB).hom) ≫ (ρ_ A).hom ≫ (eqToIso hZ₃).hom ≫
              (eqToIso (hZ₃.symm.trans hA₁)).hom) ▷ A₂) =
          (𝟙 A ⊗ₘ (eqToIso hA).hom) ≫ (ρ_ A).hom ≫ (λ_ A).inv ≫
            ((eqToIso hA).inv ⊗ₘ 𝟙 A) ≫
            ((eqToIso hA₁).hom ⊗ₘ (eqToIso hA₂).hom) := by
        intro A B B' Z₁ Z₂ Z₃ A₁ A₂ hA hB hB' hZ₁ hZ₂ hZ₃ hA₁ hA₂
        subst hA hB hB' hZ₁ hZ₂ hZ₃ hA₁ hA₂
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, MonoidalCategory.tensorHom_id,
          Category.id_comp, Category.comp_id]
        monoidal
      have hinst := hgen (Spider.strandObj_top (K := K) (q := q) (n := x))
        (Spider.strandObj_zero (K := K) (q := q) (n := x))
        (show Spider.strandObj K q x (x - x) .up = 𝟙_ (Spider K q x) by
          rw [Nat.sub_self]; exact Spider.strandObj_zero (K := K) (q := q) (n := x))
        (congrArg (fun k ↦ Spider.strandObj K q x k .up)
          (Nat.add_sub_of_le (by omega : x - x ≤ x)).symm)
        (congrArg (fun k ↦ Spider.strandObj K q x k .up) (Nat.zero_add x))
        (congrArg (fun k ↦ Spider.strandObj K q x k .up) (Nat.add_zero x).symm)
        (congrArg (fun k ↦ Spider.strandObj K q x k .up) (Nat.add_sub_of_le le_rfl).symm)
        (congrArg (fun k ↦ Spider.strandObj K q x k .up) (Nat.sub_sub_self le_rfl).symm)
      simpa only [eqToIso_refl, Iso.refl_hom, Category.assoc] using hinst
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hxlt : x < n := lt_of_le_of_ne hx hxn
      rw [Spider.ladderF_def_valid ⟨hx, le_rfl, by omega, by omega⟩,
        split0n_eq_of_eq rfl (Nat.sub_sub_self hx) (by omega) (by omega),
        Spider.split0n_top_eq (n - x) x (by omega) hxpos (Nat.sub_add_cancel hx),
        Spider.merge0n_top_eq x (n - x) hxpos (by omega) (Nat.add_sub_of_le hx)]
      let Ux := Spider.up K q n x hxpos hxlt
      let Unx := Spider.up K q n (n - x) (by omega) (by omega)
      let f : Ux ⟶ Unxᘁ := Spider.tagUpL K q n x hxpos hxlt ≫
        (eqToIso ((spider_down_eq_of_eq rfl (by omega) (by omega) (by omega) (by omega)).trans
          (Spider.up_rightDual (n - x) (by omega) (by omega)).symm)).hom
      let g : Unxᘁ ⟶ Ux := (eqToIso (Spider.up_rightDual (n - x) (by omega) (by omega))).hom ≫
        Spider.tagDownL K q n (n - x) (by omega) (by omega) ≫
        (eqToIso (spider_up_eq_of_eq (Nat.sub_sub_self hx) (by omega) (by omega) hxpos hxlt)).hom
      have hfg : f ≫ g = ((-1 : K) ^ (x * (n - x))) • 𝟙 Ux := by
        dsimp only [f, g]
        simp only [Category.assoc, eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
          Category.id_comp]
        rw [Spider.switch_down (n - x) (by omega) (by omega), Linear.smul_comp, Linear.comp_smul]
        have hsign : (-1 : K) ^ ((n - x) * (n - (n - x))) = (-1 : K) ^ (x * (n - x)) := by
          rw [Nat.sub_sub_self hx, Nat.mul_comm]
        rw [hsign]
        congr 1
        exact Spider.cancel_tags hq x hxpos hxlt
      have hzz := (rigid_zigzag_left f g).trans hfg
      have heq_x : Spider.strandObj K q n x .up = Ux := Spider.strandObj_up_eq x hxpos hxlt
      have heq_nx : Spider.strandObj K q n (n - x) .up = Unx :=
        Spider.strandObj_up_eq (n - x) (by omega) (by omega)
      have heq_n : Spider.strandObj K q n n .up = 𝟙_ (Spider K q n) := Spider.strandObj_top
      have heq_n1 : Spider.strandObj K q n (n - x + (n - (n - x))) .up = 𝟙_ (Spider K q n) := by
        rw [Nat.add_sub_of_le (by omega : n - x ≤ n)]; exact heq_n
      have heq_n2 : Spider.strandObj K q n (n - x + x) .up = 𝟙_ (Spider K q n) := by
        rw [Nat.sub_add_cancel hx]; exact heq_n
      have heq_add : Spider.strandObj K q n (x + (n - x)) .up = 𝟙_ (Spider K q n) := by
        rw [Nat.add_sub_of_le hx]; exact heq_n
      have heq_sub : Spider.strandObj K q n (n - (n - x)) .up = Ux := by
        rw [Nat.sub_sub_self hx]; exact heq_x
      have hgen : ∀ {Sx Snx Sn Sn1 Sn2 Sadd Ssub : Spider K q n}
          (hSx : Sx = Ux) (hSnx : Snx = Unx) (hSn : Sn = 𝟙_ (Spider K q n))
          (hSn1 : Sn1 = 𝟙_ (Spider K q n)) (hSn2 : Sn2 = 𝟙_ (Spider K q n))
          (hSadd : Sadd = 𝟙_ (Spider K q n)) (hSsub : Ssub = Ux),
          (Sx ◁ ((eqToIso (hSn.trans hSn1.symm)).hom ≫ (eqToIso (hSn1.trans hSn2.symm)).hom ≫
              (eqToIso hSn2).hom ≫ η_ Unx Unxᘁ ≫ (Unx ◁ g) ≫
              ((eqToIso hSnx.symm).hom ⊗ₘ (eqToIso hSx.symm).hom) ≫
              (𝟙 Snx ⊗ₘ (eqToIso (hSx.trans hSsub.symm)).hom))) ≫
            (α_ Sx Snx Ssub).inv ≫
            ((((eqToIso hSx).hom ⊗ₘ (eqToIso hSnx).hom) ≫ (f ▷ Unx) ≫
              ε_ Unx Unxᘁ ≫ (eqToIso hSadd.symm).hom) ▷ Ssub) =
          ((-1 : K) ^ (x * (n - x))) •
            ((𝟙 Sx ⊗ₘ (eqToIso hSn).hom) ≫ (ρ_ Sx).hom ≫ (λ_ Sx).inv ≫
              ((eqToIso hSn).inv ⊗ₘ 𝟙 Sx) ≫
              ((eqToIso (hSn.trans hSadd.symm)).hom ⊗ₘ (eqToIso (hSx.trans hSsub.symm)).hom)) := by
        intro Sx Snx Sn Sn1 Sn2 Sadd Ssub hSx hSnx hSn hSn1 hSn2 hSadd hSsub
        subst hSx hSnx hSn hSn1 hSn2 hSadd hSsub
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
          MonoidalCategory.tensorHom_id,
          MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
        have hstep := congrArg (fun m ↦ (ρ_ Ux).hom ≫ m ≫ (λ_ Ux).inv) hzz
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
          Linear.comp_smul, Linear.smul_comp, Category.id_comp] at hstep
        exact hstep
      have hinst := hgen heq_x heq_nx heq_n heq_n1 heq_n2 heq_add heq_sub
      simp only [swapTopLeftIso, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom,
        Iso.refl_hom, Category.assoc]
      have hf_wh : (Spider.tagUpL K q n x hxpos hxlt ▷ Unx) ≫
          ((eqToIso ((spider_down_eq_of_eq rfl (by omega) (by omega) (by omega) (by omega)).trans
            (Spider.up_rightDual (n - x) (by omega) (by omega)).symm)).hom ▷ Unx) = f ▷ Unx := by
        simp only [f, MonoidalCategory.comp_whiskerRight]
      rw [← Category.assoc (Spider.tagUpL K q n x hxpos hxlt ▷ Unx), hf_wh]
      exact hinst

/-- Single rung $E^{(n-x)} : n^+ \otimes x^+ \to x^+ \otimes n^+$ equals `(-1)^(x*(n-x))` times
the canonical unitor swap. -/
theorem Spider.ladderE_top_left (hq : IsGenericQuantumParameter q) (x : ℕ) (hx : x ≤ n) :
    Spider.ladderE K q n n x (n - x) =
      ((-1 : K) ^ (x * (n - x))) •
        ((swapTopLeftIso (K := K) (q := q) (n := n) x).inv ≫
          ((eqToIso (by rw [Nat.sub_sub_self hx])).hom ⊗ₘ
            (eqToIso (by rw [Nat.add_sub_of_le hx])).hom)) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [Nat.sub_zero, Nat.zero_mul, pow_zero, one_smul]
    have h0 := Spider.ladderE_zero_right (K := K) (q := q) (n := n) n le_rfl
    rw [h0]
    simp only [swapZeroRightIso, swapTopLeftIso, Iso.trans_inv, Iso.symm_inv,
      MonoidalCategory.tensorIso_inv, Iso.refl_inv, Category.assoc]
    have h01 : Spider.strandObj K q n 0 .up = 𝟙_ (Spider K q n) := Spider.strandObj_zero
    have h02 : Spider.strandObj K q n n .up = 𝟙_ (Spider K q n) := Spider.strandObj_top
    have hgen : ∀ {A B A' B' : Spider K q n}
        (hA : A = 𝟙_ (Spider K q n)) (hB : B = 𝟙_ (Spider K q n))
        (hA' : A = A') (hB' : B = B'),
        (𝟙 B ⊗ₘ (eqToIso hA).hom) ≫ (ρ_ B).hom ≫ (λ_ B).inv ≫ ((eqToIso hA.symm).hom ⊗ₘ 𝟙 B) ≫
          ((eqToIso hA').hom ⊗ₘ (eqToIso hB').hom) =
        ((eqToIso hB).hom ⊗ₘ 𝟙 A) ≫ (λ_ A).hom ≫ (ρ_ A).inv ≫ (𝟙 A ⊗ₘ (eqToIso hB.symm).hom) ≫
          ((eqToIso hA').hom ⊗ₘ (eqToIso hB').hom) := by
      intro A B A' B' hA hB hA' hB'; subst hA hB hA' hB'
      simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.tensorHom_id,
        MonoidalCategory.whiskerRight_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      monoidal
    exact hgen h01 h02 (by rw [Nat.sub_self]) (by rw [Nat.zero_add])
  · by_cases hxn : x = n
    · subst hxn
      simp only [Nat.sub_self, Nat.mul_zero, pow_zero, one_smul]
      rw [Spider.ladderE_def_valid ⟨le_rfl, le_rfl, by omega, by omega⟩,
        split0n_eq_of_eq (by omega : x - (x - x) = x) (Nat.sub_self x) (by omega) (by omega),
        Spider.split0n_zero_right,
        merge0n_eq_of_eq (Nat.sub_self x) rfl (by omega) (by omega),
        Spider.merge0n_zero_left]
      simp only [swapTopLeftIso, Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv,
        Iso.refl_inv, Category.assoc]
      have hgen : ∀ {A B B' Z₁ Z₂ Z₃ Z₄ A₁ A₂ : Spider K q x}
          (hA : A = 𝟙_ (Spider K q x)) (hB : B = 𝟙_ (Spider K q x)) (hB' : B' = 𝟙_ (Spider K q x))
          (hZ₁ : A = Z₁) (hZ₂ : Z₂ = A) (hZ₃ : A = Z₃) (hZ₄ : A = Z₄) (hA₁ : A = A₁) (hA₂ : A = A₂),
          (((eqToIso hZ₁).hom ≫ (eqToIso (hZ₁.symm.trans hZ₂.symm)).hom ≫ (eqToIso hZ₂).hom ≫
              (ρ_ A).inv ≫ (A ◁ (eqToIso hB.symm).hom) ≫
              ((eqToIso hA₁).hom ⊗ₘ (eqToIso (hB.trans hB'.symm)).hom)) ▷ A) ≫
            (α_ A₁ B' A).hom ≫
            (A₁ ◁ (((eqToIso (hB'.trans hB.symm)).hom ⊗ₘ 𝟙 A) ≫
              ((eqToIso hB).hom ▷ A) ≫ (λ_ A).hom ≫ (eqToIso hZ₃).hom ≫
              (eqToIso (hZ₃.symm.trans hZ₄)).hom ≫ (eqToIso (hZ₄.symm.trans hA₂)).hom)) =
          ((eqToIso hA).hom ⊗ₘ 𝟙 A) ≫ (λ_ A).hom ≫ (ρ_ A).inv ≫
            (𝟙 A ⊗ₘ (eqToIso hA).inv) ≫
            ((eqToIso hA₁).hom ⊗ₘ (eqToIso hA₂).hom) := by
        intro A B B' Z₁ Z₂ Z₃ Z₄ A₁ A₂ hA hB hB' hZ₁ hZ₂ hZ₃ hZ₄ hA₁ hA₂
        subst hA hB hB' hZ₁ hZ₂ hZ₃ hZ₄ hA₁ hA₂
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, MonoidalCategory.id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, MonoidalCategory.tensorHom_id,
          Category.id_comp, Category.comp_id]
        monoidal
      have hinst := hgen (Spider.strandObj_top (K := K) (q := q) (n := x))
        (Spider.strandObj_zero (K := K) (q := q) (n := x))
        (show Spider.strandObj K q x (x - x) .up = 𝟙_ (Spider K q x) by
          rw [Nat.sub_self]; exact Spider.strandObj_zero (K := K) (q := q) (n := x))
        (congrArg (fun k ↦ Spider.strandObj K q x k .up)
          (Nat.sub_add_cancel (by omega : x - x ≤ x)).symm)
        (congrArg (fun k ↦ Spider.strandObj K q x k .up) (Nat.add_zero x))
        (congrArg (fun k ↦ Spider.strandObj K q x k .up) (Nat.zero_add x).symm)
        (congrArg (fun k ↦ Spider.strandObj K q x k .up)
          (Nat.sub_add_cancel (le_refl x)).symm)
        (congrArg (fun k ↦ Spider.strandObj K q x k .up) (Nat.sub_sub_self le_rfl).symm)
        (congrArg (fun k ↦ Spider.strandObj K q x k .up) (Nat.add_sub_of_le le_rfl).symm)
      simpa only [eqToIso_refl, Iso.refl_hom, Category.assoc] using hinst
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hxlt : x < n := lt_of_le_of_ne hx hxn
      rw [Spider.ladderE_def_valid ⟨le_rfl, hx, by omega, by omega⟩,
        split0n_eq_of_eq (Nat.sub_sub_self hx) rfl (by omega) (by omega),
        Spider.split0n_top_eq x (n - x) hxpos (by omega) (Nat.add_sub_of_le hx),
        Spider.merge0n_top_eq (n - x) x (by omega) hxpos (Nat.sub_add_cancel hx)]
      let Ux := Spider.up K q n x hxpos hxlt
      let Unx := Spider.up K q n (n - x) (by omega) (by omega)
      let f : Uxᘁ ⟶ Unx := (eqToIso (Spider.up_rightDual x hxpos hxlt)).hom ≫
        Spider.tagDownL K q n x hxpos hxlt ≫
        (eqToIso (spider_up_eq_of_eq rfl (by omega) (by omega) (by omega) (by omega))).hom
      let g : Unx ⟶ Uxᘁ := Spider.tagUpL K q n (n - x) (by omega) (by omega) ≫
        (eqToIso ((spider_down_eq_of_eq (Nat.sub_sub_self hx)
            (by omega) (by omega) hxpos hxlt).trans
          (Spider.up_rightDual (K := K) (q := q) (n := n) x hxpos hxlt).symm)).hom
      have hfg : f ≫ g = ((-1 : K) ^ (x * (n - x))) • 𝟙 Uxᘁ := by
        dsimp only [f, g]
        simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
        rw [Spider.switch_down x hxpos hxlt, Linear.comp_smul, Linear.smul_comp]
        congr 1
        have hc := Spider.cancel_tags_down hq x hxpos hxlt
        have hconj := congrArg (fun m ↦
          (eqToIso (Spider.up_rightDual (K := K) (q := q) (n := n) x hxpos hxlt)).hom ≫ m ≫
          (eqToIso (Spider.up_rightDual (K := K) (q := q) (n := n) x hxpos hxlt).symm).hom) hc
        simpa only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc, eqToIso_refl,
          Iso.refl_hom, Category.id_comp, Category.comp_id] using hconj
      have hzz : (λ_ Ux).inv ≫ ((η_ Ux Uxᘁ ≫ (Ux ◁ f)) ▷ Ux) ≫ (α_ Ux Unx Ux).hom ≫
          (Ux ◁ ((g ▷ Ux) ≫ ε_ Ux Uxᘁ)) ≫ (ρ_ Ux).hom =
          ((-1 : K) ^ (x * (n - x))) • 𝟙 Ux := by
        rw [rigid_zigzag_right, hfg, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
          MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
        congr 1
        rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
        have hev := congrArg (fun m ↦ (λ_ Ux).inv ≫ m ≫ (ρ_ Ux).hom)
          (ExactPairing.evaluation_coevaluation Ux Uxᘁ)
        simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id] using hev
      have heq_x : Spider.strandObj K q n x .up = Ux := Spider.strandObj_up_eq x hxpos hxlt
      have heq_nx : Spider.strandObj K q n (n - x) .up = Unx :=
        Spider.strandObj_up_eq (n - x) (by omega) (by omega)
      have heq_n : Spider.strandObj K q n n .up = 𝟙_ (Spider K q n) := Spider.strandObj_top
      have heq_n1 : Spider.strandObj K q n (n - (n - x) + (n - x)) .up = 𝟙_ (Spider K q n) := by
        rw [Nat.sub_add_cancel (by omega : n - x ≤ n)]; exact heq_n
      have heq_n2 : Spider.strandObj K q n (n - x + x) .up = 𝟙_ (Spider K q n) := by
        rw [Nat.sub_add_cancel hx]; exact heq_n
      have heq_add : Spider.strandObj K q n (x + (n - x)) .up = 𝟙_ (Spider K q n) := by
        rw [Nat.add_sub_of_le hx]; exact heq_n
      have heq_sub : Spider.strandObj K q n (n - (n - x)) .up = Ux := by
        rw [Nat.sub_sub_self hx]; exact heq_x
      have hgen : ∀ {Sx Snx Sn Sn1 Sn2 Sadd Ssub : Spider K q n}
          (hSx : Sx = Ux) (hSnx : Snx = Unx) (hSn : Sn = 𝟙_ (Spider K q n))
          (hSn1 : Sn1 = 𝟙_ (Spider K q n)) (hSn2 : Sn2 = 𝟙_ (Spider K q n))
          (hSadd : Sadd = 𝟙_ (Spider K q n)) (hSsub : Ssub = Ux),
          (((eqToIso (hSn.trans hSn1.symm)).hom ≫ (eqToIso (hSn1.trans hSadd.symm)).hom ≫
              (eqToIso hSadd).hom ≫ η_ Ux Uxᘁ ≫ (Ux ◁ f) ≫
              ((eqToIso hSx.symm).hom ⊗ₘ (eqToIso hSnx.symm).hom) ≫
              ((eqToIso (hSx.trans hSsub.symm)).hom ⊗ₘ 𝟙 Snx)) ▷ Sx) ≫
            (α_ Ssub Snx Sx).hom ≫
            (Ssub ◁ (((eqToIso hSnx).hom ⊗ₘ (eqToIso hSx).hom) ≫ (g ▷ Ux) ≫
              ε_ Ux Uxᘁ ≫ (eqToIso hSn2.symm).hom ≫
              (eqToIso (hSn2.trans hSadd.symm)).hom)) =
          ((-1 : K) ^ (x * (n - x))) •
            (((eqToIso hSn).hom ⊗ₘ 𝟙 Sx) ≫ (λ_ Sx).hom ≫ (ρ_ Sx).inv ≫
              (𝟙 Sx ⊗ₘ (eqToIso hSn).inv) ≫
              ((eqToIso (hSx.trans hSsub.symm)).hom ⊗ₘ (eqToIso (hSn.trans hSadd.symm)).hom)) := by
        intro Sx Snx Sn Sn1 Sn2 Sadd Ssub hSx hSnx hSn hSn1 hSn2 hSadd hSsub
        subst hSx hSnx hSn hSn1 hSn2 hSadd hSsub
        simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
          MonoidalCategory.tensorHom_id,
          MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
        have hstep := congrArg (fun m ↦ (λ_ Ux).hom ≫ m ≫ (ρ_ Ux).inv) hzz
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
          Linear.comp_smul, Linear.smul_comp, Category.id_comp] at hstep
        exact hstep
      have hinst := hgen heq_x heq_nx heq_n heq_n1 heq_n2 heq_add heq_sub
      simp only [swapTopLeftIso, Iso.trans_inv, Iso.symm_inv, MonoidalCategory.tensorIso_inv,
        Iso.refl_inv, Category.assoc]
      have hg_wh : (Spider.tagUpL K q n (n - x) (by omega) (by omega) ▷ Ux) ≫
          ((eqToIso ((spider_down_eq_of_eq (Nat.sub_sub_self hx)
            (by omega) (by omega) hxpos hxlt).trans
            (Spider.up_rightDual (K := K) (q := q) (n := n) x hxpos hxlt).symm)).hom ▷ Ux) =
          g ▷ Ux := by
        simp only [g, MonoidalCategory.comp_whiskerRight]
      rw [← Category.assoc (Spider.tagUpL K q n (n - x) (by omega) (by omega) ▷ Ux), hg_wh]
      exact hinst

end ZeroTopSwaps

/-! ### 3. Single-rung formulas for the 6 `WebGen` generators -/

section WebGenLadders

variable {K : Type u} [Field K] {q : K} {n : ℕ}

/-- `Spider.ladderF k l l` is `Spider.merge0n k l` composed with introducing a `0`-strand on the
right. -/
theorem Spider.ladderF_eq_merge0n (k l : ℕ) (hkl : k + l ≤ n) :
    Spider.ladderF K q n k l l =
      Spider.merge0n K q n k l hkl ≫
      (ρ_ (Spider.strandObj K q n (k + l) .up)).inv ≫
      (Spider.strandObj K q n (k + l) .up ◁
        (eqToIso (by
          rw [Nat.sub_self]
          exact (Spider.strandObj_zero (K := K) (q := q) (n := n)).symm)).hom) := by
  rw [Spider.ladderF_def_valid ⟨by omega, by omega, le_rfl, hkl⟩,
    split0n_eq_of_eq rfl (Nat.sub_self l) (by omega) (by omega),
    Spider.split0n_zero_right]
  have hgen : ∀ {Z Z' A B B₁ B₂ C : Spider K q n}
      (hZ : Z = 𝟙_ (Spider K q n)) (hZ' : Z' = 𝟙_ (Spider K q n))
      (hB₁ : B = B₁) (hB₂ : B₂ = B) (m : A ⊗ B ⟶ C),
      (A ◁ ((eqToIso hB₁).hom ≫ (eqToIso (hB₁.symm.trans hB₂.symm)).hom ≫ (eqToIso hB₂).hom ≫
          (ρ_ B).inv ≫ (B ◁ (eqToIso hZ.symm).hom) ≫
          (𝟙 B ⊗ₘ (eqToIso (hZ.trans hZ'.symm)).hom))) ≫
        (α_ A B Z').inv ≫ (m ▷ Z') =
      m ≫ (ρ_ C).inv ≫ (C ◁ (eqToIso hZ'.symm).hom) := by
    intro Z Z' A B B₁ B₂ C hZ hZ' hB₁ hB₂ m
    subst hZ hZ' hB₁ hB₂
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_tensorHom, Category.id_comp, Category.comp_id]
    have h : A ◁ (ρ_ B₂).inv ≫ (α_ A B₂ (𝟙_ (Spider K q n))).inv = (ρ_ (A ⊗ B₂)).inv := by
      monoidal
    rw [← Category.assoc, h, rightUnitor_inv_naturality]
  have hinst := hgen (Spider.strandObj_zero (K := K) (q := q) (n := n))
    (show Spider.strandObj K q n (l - l) .up = 𝟙_ (Spider K q n) by
      rw [Nat.sub_self]; exact Spider.strandObj_zero (K := K) (q := q) (n := n))
    (congrArg (fun j ↦ Spider.strandObj K q n j .up) (Nat.add_sub_of_le (le_refl l)).symm)
    (congrArg (fun j ↦ Spider.strandObj K q n j .up) (Nat.add_zero l))
    (Spider.merge0n K q n k l hkl)
  simpa only [eqToIso_refl, Iso.refl_hom, Category.assoc] using hinst

/-- `Spider.ladderE (k + l) 0 l` is eliminating a `0`-strand on the right followed by
`Spider.split0n k l`. -/
theorem Spider.ladderE_eq_split0n (k l : ℕ) (hkl : k + l ≤ n) :
    Spider.ladderE K q n (k + l) 0 l =
      (Spider.strandObj K q n (k + l) .up ◁
        (eqToIso (Spider.strandObj_zero (K := K) (q := q) (n := n))).hom) ≫
      (ρ_ (Spider.strandObj K q n (k + l) .up)).hom ≫
      Spider.split0n K q n k l hkl ≫
      ((eqToIso (by rw [Nat.add_sub_cancel])).hom ⊗ₘ (eqToIso (by rw [Nat.zero_add])).hom) := by
  rw [Spider.ladderE_def_valid ⟨hkl, Nat.zero_le _, by omega, by omega⟩,
    split0n_eq_of_eq (Nat.add_sub_cancel k l) rfl (by omega) hkl,
    Spider.merge0n_zero_right]
  have hgen : ∀ {Z A A' B B₁ B' C C₁ : Spider K q n}
      (hZ : Z = 𝟙_ (Spider K q n)) (hA : A = A') (hB₁ : B = B₁) (hB' : B = B')
      (hC₁ : C = C₁) (s : C ⟶ A ⊗ B),
      (((eqToIso hC₁).hom ≫ (eqToIso hC₁.symm).hom ≫ s ≫ ((eqToIso hA).hom ⊗ₘ 𝟙 B)) ▷ Z) ≫
        (α_ A' B Z).hom ≫
        (A' ◁ ((B ◁ (eqToIso hZ).hom) ≫ (ρ_ B).hom ≫ (eqToIso hB₁).hom ≫
          (eqToIso (hB₁.symm.trans hB')).hom)) =
      (C ◁ (eqToIso hZ).hom) ≫ (ρ_ C).hom ≫ s ≫ ((eqToIso hA).hom ⊗ₘ (eqToIso hB').hom) := by
    intro Z A A' B B₁ B' C C₁ hZ hA hB₁ hB' hC₁ s
    subst hZ hA hB₁ hB' hC₁
    simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
    have h : (α_ A B (𝟙_ (Spider K q n))).hom ≫ A ◁ (ρ_ B).hom = (ρ_ (A ⊗ B)).hom := by
      monoidal
    rw [h, rightUnitor_naturality]
  have hinst := hgen (Spider.strandObj_zero (K := K) (q := q) (n := n))
    (congrArg (fun j ↦ Spider.strandObj K q n j .up) (Nat.add_sub_cancel k l).symm)
    (congrArg (fun j ↦ Spider.strandObj K q n j .up) (Nat.add_zero l).symm)
    (congrArg (fun j ↦ Spider.strandObj K q n j .up) (Nat.zero_add l).symm)
    (congrArg (fun j ↦ Spider.strandObj K q n j .up)
      (Nat.sub_add_cancel (by omega : l ≤ k + l)).symm)
    (Spider.split0n K q n k l hkl)
  simpa only [eqToIso_refl, Iso.refl_hom, Category.assoc] using hinst

/-- Evaluation on `k⁻` conjugated by `tagUpL (n - k)` equals `(-1)^(k*(n-k))` times
`Spider.merge0n k (n - k)`. -/
theorem Spider.eval_down_eq_merge0n (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (Spider.up K q n k hk hkn ◁
      (Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
        (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega)
          hk hkn)).hom)) ≫
      ((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ▷ Spider.down K q n k hk hkn) ≫
      ε_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ =
    ((-1 : K) ^ (k * (n - k))) •
      (((eqToIso (Spider.strandObj_up_eq k hk hkn).symm).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega)).symm).hom) ≫
      Spider.merge0n K q n k (n - k) (by omega) ≫
      (eqToIso (by rw [Nat.add_sub_of_le hkn.le]; exact Spider.strandObj_top)).hom) := by
  let Uk := Spider.up K q n k hk hkn
  let Dk := Spider.down K q n k hk hkn
  let Unk := Spider.up K q n (n - k) (by omega) (by omega)
  let f : Unk ⟶ Dk := Spider.tagUpL K q n (n - k) (by omega) (by omega) ≫
    (eqToIso (spider_down_eq_of_eq (Nat.sub_sub_self hkn.le) (by omega) (by omega) hk hkn)).hom
  have hmate := rightAdjointMate_comp_evaluation f
  have hslide : (Uk ◁ f) ≫ ((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ▷ Dk) ≫
      ε_ Dk Dkᘁ =
      ((eqToIso (Spider.down_rightDual k hk hkn).symm).hom ≫ rightAdjointMate f) ▷ Unk ≫
      ε_ Unk Unkᘁ := by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hmate,
      ← Category.assoc (Uk ◁ f), MonoidalCategory.whisker_exchange, Category.assoc]
  rw [hslide]
  have hf_mate : (eqToIso (Spider.down_rightDual k hk hkn).symm).hom ≫ rightAdjointMate f =
      ((-1 : K) ^ (k * (n - k))) •
        (Spider.tagUpL K q n k hk hkn ≫
          (eqToIso (Spider.up_rightDual (n - k) (by omega) (by omega)).symm).hom) := by
    dsimp only [f]
    rw [comp_rightAdjointMate, Spider.rightAdjointMate_eqToIso, Spider.rightAdjointMate_tagUpL]
    have hnk : n - (n - k) = k := Nat.sub_sub_self hkn.le
    rw [Spider.tagUpR_eq_of_eq hnk (by omega) (by omega) hk hkn]
    have hsw : Spider.tagUpR K q n k hk hkn =
        ((-1 : K) ^ (k * (n - k))) • Spider.tagUpL K q n k hk hkn := by
      rw [Spider.switch_up k hk hkn, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
    rw [hsw]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, eqToIso_hom_comp,
      eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom, Category.id_comp]
  rw [hf_mate, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  congr 1
  rw [Spider.merge0n_top_eq k (n - k) hk (by omega) (Nat.add_sub_of_le hkn.le)]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [← Category.assoc ((eqToIso _).hom ⊗ₘ _), MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [eqToIso_hom_comp, eqToIso_refl, Iso.refl_hom,
    MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.comp_id]
  rfl

/-- Coevaluation on `k⁻` conjugated by `tagDownR k` equals `Spider.split0n (n - k) k`. -/
theorem Spider.coeval_down_eq_split0n (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    η_ (Spider.down K q n k hk hkn) (Spider.down K q n k hk hkn)ᘁ ≫
      (Spider.tagDownR K q n k hk hkn ▷ (Spider.down K q n k hk hkn)ᘁ) ≫
      (Spider.up K q n (n - k) (by omega) (by omega) ◁
        (eqToIso (Spider.down_rightDual k hk hkn)).hom) =
    (eqToIso (by
        rw [Nat.sub_add_cancel hkn.le]
        exact (Spider.strandObj_top (K := K) (q := q) (n := n)).symm)).hom ≫
      Spider.split0n K q n (n - k) k (by omega) ≫
      ((eqToIso (Spider.strandObj_up_eq (n - k) (by omega) (by omega))).hom ⊗ₘ
        (eqToIso (Spider.strandObj_up_eq k hk hkn)).hom) := by
  let Dk := Spider.down K q n k hk hkn
  let Unk := Spider.up K q n (n - k) (by omega) (by omega)
  let f : Dk ⟶ Unk := Spider.tagDownR K q n k hk hkn
  have hmate := coevaluation_comp_rightAdjointMate f
  rw [← Category.assoc, ← hmate, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Spider.rightAdjointMate_tagDownR,
    Spider.split0n_top_eq (n - k) k (by omega) hk (Nat.sub_add_cancel hkn.le)]
  simp only [Category.assoc, eqToIso_hom_comp, eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
    Category.id_comp]
  rw [MonoidalCategory.tensorHom_comp_tensorHom]
  simp only [eqToIso_hom_comp, eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id,
    Category.comp_id]
  rfl

end WebGenLadders

end Papers.arxiv_1210_6437
