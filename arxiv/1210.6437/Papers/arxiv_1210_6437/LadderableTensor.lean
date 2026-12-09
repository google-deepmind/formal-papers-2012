/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.Ladderable

/-!
# Tensor Product Closure of `IsLadderable`

Proves that `IsLadderable` is closed under right-whiskering (`IsLadderable.whiskerRight` via
`ladderExtendRight`), left-whiskering (`IsLadderable.whiskerLeft` via `ladderExtendLeft` and
`slidePad0nLeftIso`), and monoidal tensor products (`IsLadderable.tensor`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section LadderableTensor

variable {K : Type u} [Field K] {q : K}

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

/-- Helper for composing `pad0n` padding isomorphisms cleanly under a `Fin` cast. -/
private theorem finPrepend_padZero_apply :
    ∀ (a : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ) (i : Fin (m₂ + (m₁ + a))),
      finPrepend (padZero a k) t i =
        padZero a (finPrepend k t) ⟨i.1, by omega⟩
  | 0, _, _, _, _, _ => rfl
  | a + 1, _, _, k, t, ⟨i, hi⟩ => by
    cases i with
    | zero => rfl
    | succ i' => exact finPrepend_padZero_apply a k t ⟨i', by omega⟩

private theorem finPrepend_padTop_apply (n : ℕ) :
    ∀ (b : ℕ) {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ) (i : Fin (m₂ + (m₁ + b))),
      finPrepend (padTop n b k) t i =
        padTop n b (finPrepend k t) ⟨i.1, by omega⟩
  | 0, _, _, _, _, _ => rfl
  | b + 1, _, _, k, t, ⟨i, hi⟩ => by
    cases i with
    | zero => rfl
    | succ i' => exact finPrepend_padTop_apply n b k t ⟨i', by omega⟩

private theorem finPrepend_pad0n_apply (n a b : ℕ) {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ) (i : Fin (m₂ + ((m₁ + b) + a))) :
    finPrepend (pad0n n a b k) t i =
      pad0n n a b (finPrepend k t) ⟨i.1, by omega⟩ := by
  rw [pad0n, finPrepend_padZero_apply a (padTop n b k) t i]
  have h : ∀ (c : ℕ) {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u : Fin r₁ → ℕ) (v : Fin r₂ → ℕ)
      (_huv : ∀ j : Fin r₁, u j = v ⟨j.1, hr ▸ j.2⟩) (j : Fin (r₁ + c)),
      padZero c u j = padZero c v ⟨j.1, by omega⟩ := by
    intro c
    induction c with
    | zero => intro _ _ _ _ _ huv j; exact huv j
    | succ c ih =>
      intro _ _ hr u v huv ⟨j, hj⟩
      cases j with
      | zero => rfl
      | succ j' => exact ih hr u v huv ⟨j', by omega⟩
  exact h a (by omega : m₂ + (m₁ + b) = (m₂ + m₁) + b)
    (finPrepend (padTop n b k) t) (padTop n b (finPrepend k t))
    (finPrepend_padTop_apply n b k t) ⟨i.1, by omega⟩

private theorem spiderUpTensor_pad0n_finPrepend {n : ℕ} (a b : ℕ) {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ) :
    spiderUpTensor K q n (finPrepend (pad0n n a b k) t) =
      spiderUpTensor K q n (pad0n n a b (finPrepend k t)) :=
  spiderUpTensorCast (by omega) _ _ (finPrepend_pad0n_apply n a b k t)

private theorem spiderUpTensor_padZero_congr {n r₁ r₂ : ℕ} {u : Fin r₁ → ℕ} {v : Fin r₂ → ℕ}
    (huv : spiderUpTensor K q n u = spiderUpTensor K q n v) :
    ∀ (c : ℕ), spiderUpTensor K q n (padZero c u) = spiderUpTensor K q n (padZero c v)
  | 0 => huv
  | c + 1 => congrArg (Spider.strandObj K q n 0 .up ⊗ ·) (spiderUpTensor_padZero_congr huv c)

private theorem padZeroIso_cast_nat {n r₁ r₂ : ℕ} {u : Fin r₁ → ℕ} {v : Fin r₂ → ℕ}
    (huv : spiderUpTensor K q n u = spiderUpTensor K q n v) :
    ∀ (c : ℕ),
      (padZeroIso K q n c u).hom ≫ (eqToIso huv).hom =
        (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q) huv c)).hom ≫
          (padZeroIso K q n c v).hom
  | 0 => ((Category.id_comp _).trans (Category.comp_id _).symm)
  | c + 1 => by
    have h1 := padZeroIso_cast_nat huv c
    have h2 := elimZeroIso_natural' (K := K) (q := q) (n := n)
      (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q) huv c)).hom
    have h3 : (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q) huv (c + 1))).hom =
        Spider.strandObj K q n 0 .up ◁
          (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q) huv c)).hom :=
      (whiskerLeft_eqToIso_hom _ _).symm
    have s1 : (padZeroIso K q n (c + 1) u).hom ≫ (eqToIso huv).hom =
        (elimZeroIso K q n (padZero c u)).hom ≫
          ((padZeroIso K q n c u).hom ≫ (eqToIso huv).hom) :=
      Category.assoc _ _ _
    have s2 := congrArg ((elimZeroIso K q n (padZero c u)).hom ≫ ·) h1
    have s3 : (elimZeroIso K q n (padZero c u)).hom ≫
        (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q) huv c)).hom ≫
        (padZeroIso K q n c v).hom =
        ((elimZeroIso K q n (padZero c u)).hom ≫
          (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q) huv c)).hom) ≫
        (padZeroIso K q n c v).hom :=
      (Category.assoc _ _ _).symm
    have s4 := congrArg (fun f ↦ f ≫ (padZeroIso K q n c v).hom) h2.symm
    have s5 : ((Spider.strandObj K q n 0 .up ◁
        (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q) huv c)).hom) ≫
        (elimZeroIso K q n (padZero c v)).hom) ≫ (padZeroIso K q n c v).hom =
        (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q) huv (c + 1))).hom ≫
        (padZeroIso K q n (c + 1) v).hom :=
      (Category.assoc _ _ _).trans
        (congrArg (fun f ↦ f ≫ (padZeroIso K q n (c + 1) v).hom) h3.symm)
    exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- Naturality of `padIso` with `spiderUpTensorPrependIso`. -/
private theorem padIso_finPrepend {n : ℕ} (a b : ℕ) {m₁ m₂ : ℕ}
    (k : Fin m₁ → ℕ) (t : Fin m₂ → ℕ) :
    (padIso K q n a b (finPrepend k t)).hom ≫ (spiderUpTensorPrependIso K q n k t).hom =
    (eqToIso (spiderUpTensor_pad0n_finPrepend (K := K) (q := q) a b k t).symm).hom ≫
      (spiderUpTensorPrependIso K q n (pad0n n a b k) t).hom ≫
      ((padIso K q n a b k).hom ▷ spiderUpTensor K q n t) := by
  have hz := padZeroIso_finPrepend (K := K) (q := q) (n := n) a (padTop n b k) t
  have ht := padTopIso_finPrepend (K := K) (q := q) (n := n) b k t
  have hc := padZeroIso_cast_nat (K := K) (q := q) (n := n)
    (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm a
  have h1 : (padIso K q n a b (finPrepend k t)).hom ≫ (spiderUpTensorPrependIso K q n k t).hom =
      ((padZeroIso K q n a (padTop n b (finPrepend k t))).hom ≫
        (eqToIso (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm).hom) ≫
      (spiderUpTensorPrependIso K q n (padTop n b k) t).hom ≫
      ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t) :=
    ((Category.assoc _ _ _).trans (congrArg
      ((padZeroIso K q n a (padTop n b (finPrepend k t))).hom ≫ ·) ht)).trans
      (Category.assoc _ _ _).symm
  have h2 := h1.trans (congrArg (fun f ↦ f ≫
    (spiderUpTensorPrependIso K q n (padTop n b k) t).hom ≫
    ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t)) hc)
  have h3 : ((eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q)
        (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm a)).hom ≫
      (padZeroIso K q n a (finPrepend (padTop n b k) t)).hom) ≫
      (spiderUpTensorPrependIso K q n (padTop n b k) t).hom ≫
      ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t) =
      (eqToIso (spiderUpTensor_padZero_congr (K := K) (q := q)
        (spiderUpTensor_padTop_finPrepend (K := K) (q := q) (n := n) b k t).symm a)).hom ≫
      ((padZeroIso K q n a (finPrepend (padTop n b k) t)).hom ≫
        (spiderUpTensorPrependIso K q n (padTop n b k) t).hom) ≫
      ((padTopIso K q n b k).hom ▷ spiderUpTensor K q n t) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
  refine h2.trans (h3.trans ?_)
  rw [hz]
  simp only [Category.assoc, eqToIso_hom_comp_assoc, ← MonoidalCategory.comp_whiskerRight]
  rfl

private def padZeroIsoCongr {n m₁ m₂ : ℕ} {u : Fin m₁ → ℕ} {v : Fin m₂ → ℕ}
    (e : spiderUpTensor K q n u ≅ spiderUpTensor K q n v) :
    ∀ (a : ℕ), spiderUpTensor K q n (padZero a u) ≅ spiderUpTensor K q n (padZero a v)
  | 0 => e
  | a + 1 => Iso.refl (Spider.strandObj K q n 0 .up) ⊗ᵢ padZeroIsoCongr e a

/-- Combined sliding iso moving `a` zeros and `b` top strands left past `t`:
`finPrepend t (pad0n n a b k) ≅ pad0n n a b (finPrepend t k)`. -/
private def slidePad0nLeftIso (n a b : ℕ) {m₁ m₂ : ℕ} (t : Fin m₁ → ℕ) (k : Fin m₂ → ℕ) :
    spiderUpTensor K q n (finPrepend t (pad0n n a b k)) ≅
      spiderUpTensor K q n (pad0n n a b (finPrepend t k)) :=
  slideZerosLeftIso K q n a t (padTop n b k) ≪≫
    padZeroIsoCongr (slideTopsLeftIso K q n b t k) a

private theorem isLadderIso_padZero_congr {n m₁ m₂ : ℕ} (a : ℕ)
    {u : Fin m₁ → ℕ} {v : Fin m₂ → ℕ} {e : spiderUpTensor K q n u ≅ spiderUpTensor K q n v}
    (he : IsLadderIso K q n u v e) :
    IsLadderIso K q n (padZero a u) (padZero a v) (padZeroIsoCongr e a) := by
  induction a with
  | zero => exact he
  | succ a ih => exact ih.cons 0 (Nat.zero_le n)

private theorem isLadderIso_slidePad0nLeft (hq : IsGenericQuantumParameter q)
    {n : ℕ} (a b : ℕ) {m₁ m₂ : ℕ} (t : Fin m₁ → ℕ) (ht : ∀ i, t i ≤ n)
    (k : Fin m₂ → ℕ) (hk : ∀ j, k j ≤ n) :
    IsLadderIso K q n (finPrepend t (pad0n n a b k)) (pad0n n a b (finPrepend t k))
      (slidePad0nLeftIso (K := K) (q := q) n a b t k) :=
  (isLadderIso_slideZerosLeft a t ht (padTop n b k) (padTop_le b hk)).trans
    (isLadderIso_padZero_congr a (isLadderIso_slideTopsLeft hq b t ht k hk))

private theorem padZeroIso_natural {n m₁ m₂ : ℕ} {u : Fin m₁ → ℕ} {v : Fin m₂ → ℕ}
    (e : spiderUpTensor K q n u ≅ spiderUpTensor K q n v) :
    ∀ (a : ℕ),
      (padZeroIsoCongr e a).hom ≫ (padZeroIso K q n a v).hom =
        (padZeroIso K q n a u).hom ≫ e.hom
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | a + 1 => by
    have ih := padZeroIso_natural e a
    have hstep : (padZeroIsoCongr e (a + 1)).hom =
        Spider.strandObj K q n 0 .up ◁ (padZeroIsoCongr e a).hom :=
      MonoidalCategory.id_tensorHom _ _
    have hnat := elimZeroIso_natural' (K := K) (q := q) (n := n) (padZeroIsoCongr e a).hom
    have s1 : (padZeroIsoCongr e (a + 1)).hom ≫ (padZeroIso K q n (a + 1) v).hom =
        ((Spider.strandObj K q n 0 .up ◁ (padZeroIsoCongr e a).hom) ≫
          (elimZeroIso K q n (padZero a v)).hom) ≫ (padZeroIso K q n a v).hom :=
      (congrArg (fun f ↦ f ≫ (elimZeroIso K q n (padZero a v)).hom ≫
        (padZeroIso K q n a v).hom) hstep).trans (Category.assoc _ _ _).symm
    have s2 := congrArg (fun f ↦ f ≫ (padZeroIso K q n a v).hom) hnat
    have s3 : ((elimZeroIso K q n (padZero a u)).hom ≫ (padZeroIsoCongr e a).hom) ≫
        (padZeroIso K q n a v).hom =
        (elimZeroIso K q n (padZero a u)).hom ≫ (padZeroIso K q n a u).hom ≫ e.hom :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ih)
    exact s1.trans (s2.trans (s3.trans (Category.assoc _ _ _).symm))

private theorem slidePad0nLeftIso_elim {n : ℕ} (a b : ℕ) {m₁ m₂ : ℕ}
    (t : Fin m₁ → ℕ) (k : Fin m₂ → ℕ) :
    (slidePad0nLeftIso (K := K) (q := q) n a b t k).hom ≫
      (padIso K q n a b (finPrepend t k)).hom ≫
      (spiderUpTensorPrependIso K q n t k).hom =
    (spiderUpTensorPrependIso K q n t (pad0n n a b k)).hom ≫
      (spiderUpTensor K q n t ◁ (padIso K q n a b k).hom) := by
  have hz := slideZerosLeftIso_elim (K := K) (q := q) (n := n) a t (padTop n b k)
  have ht := slideTopsLeftIso_elim (K := K) (q := q) (n := n) b t k
  have hnat := padZeroIso_natural (K := K) (q := q) (n := n) (slideTopsLeftIso K q n b t k) a
  have s1 : (slidePad0nLeftIso (K := K) (q := q) n a b t k).hom ≫
      (padIso K q n a b (finPrepend t k)).hom ≫
      (spiderUpTensorPrependIso K q n t k).hom =
      (slideZerosLeftIso K q n a t (padTop n b k)).hom ≫
      ((padZeroIsoCongr (slideTopsLeftIso K q n b t k) a).hom ≫
        (padZeroIso K q n a (padTop n b (finPrepend t k))).hom) ≫
      (padTopIso K q n b (finPrepend t k)).hom ≫
      (spiderUpTensorPrependIso K q n t k).hom :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm))
  have s2 := congrArg ((slideZerosLeftIso K q n a t (padTop n b k)).hom ≫ ·)
    (congrArg (fun f ↦ f ≫ (padTopIso K q n b (finPrepend t k)).hom ≫
      (spiderUpTensorPrependIso K q n t k).hom) hnat)
  have s3 : (slideZerosLeftIso K q n a t (padTop n b k)).hom ≫
      ((padZeroIso K q n a (finPrepend t (padTop n b k))).hom ≫
        (slideTopsLeftIso K q n b t k).hom) ≫
      (padTopIso K q n b (finPrepend t k)).hom ≫
      (spiderUpTensorPrependIso K q n t k).hom =
      ((slideZerosLeftIso K q n a t (padTop n b k)).hom ≫
        (padZeroIso K q n a (finPrepend t (padTop n b k))).hom ≫
        (spiderUpTensorPrependIso K q n t (padTop n b k)).hom) ≫
      (spiderUpTensor K q n t ◁ (padTopIso K q n b k).hom) := by
    rw [Category.assoc (padZeroIso _ _ _ _ _).hom, ht]
    simp only [Category.assoc]
  have s4 := congrArg (fun f ↦ f ≫ (spiderUpTensor K q n t ◁ (padTopIso K q n b k).hom)) hz
  have s5 : ((spiderUpTensorPrependIso K q n t (pad0n n a b k)).hom ≫
      (spiderUpTensor K q n t ◁ (padZeroIso K q n a (padTop n b k)).hom)) ≫
      (spiderUpTensor K q n t ◁ (padTopIso K q n b k).hom) =
      (spiderUpTensorPrependIso K q n t (pad0n n a b k)).hom ≫
      (spiderUpTensor K q n t ◁ (padIso K q n a b k).hom) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm)
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))


private theorem whiskerRight_eqToIso_prepend {n r₁ r₂ m₃ : ℕ} (hr : r₁ = r₂)
    (u : Fin r₁ → ℕ) (v : Fin r₂ → ℕ) (huv : ∀ i : Fin r₁, u i = v ⟨i.1, hr ▸ i.2⟩)
    (t : Fin m₃ → ℕ) :
    (eqToIso (spiderUpTensorCast hr u v huv)).hom ▷ spiderUpTensor K q n t =
    (spiderUpTensorPrependIso K q n u t).inv ≫
    (eqToIso (spiderUpTensorCast (by omega : m₃ + r₁ = m₃ + r₂)
      (finPrepend u t) (finPrepend v t) (fun ⟨j, hj⟩ ↦ by
        subst hr; have : u = v := funext huv; subst this; rfl))).hom ≫
    (spiderUpTensorPrependIso K q n v t).hom := by
  subst hr; have : u = v := funext huv; subst this
  simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id]

private theorem whiskerLeft_eqToIso_prepend {n r₁ r₂ m₁ : ℕ} (hr : r₁ = r₂)
    (u : Fin r₁ → ℕ) (v : Fin r₂ → ℕ) (huv : ∀ i : Fin r₁, u i = v ⟨i.1, hr ▸ i.2⟩)
    (t : Fin m₁ → ℕ) :
    spiderUpTensor K q n t ◁ (eqToIso (spiderUpTensorCast hr u v huv)).hom =
    (spiderUpTensorPrependIso K q n t u).inv ≫
    (eqToIso (spiderUpTensorCast (by omega : r₁ + m₁ = r₂ + m₁)
      (finPrepend t u) (finPrepend t v) (fun ⟨j, hj⟩ ↦ by
        subst hr; have : u = v := funext huv; subst this; rfl))).hom ≫
    (spiderUpTensorPrependIso K q n t v).hom := by
  subst hr; have : u = v := funext huv; subst this
  simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id]

private theorem toNat_ladderExtendLeft {n m₁ : ℕ} :
    ∀ (c : Fin m₁ → ℕ) (hc : ∀ i, c i ≤ n) {r : ℕ} (X : LadderCat K r n) (i : Fin (r + m₁)),
      (((ladderExtendLeft K c hc).obj X).vertex.weight i).toNat =
        finPrepend c (fun j ↦ (X.vertex.weight j).toNat) i := by
  induction m₁ with
  | zero => intro _ _ _ _ _; rfl
  | succ m₁ ih =>
    intro c hc r X ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ i' => exact ih (fun j ↦ c j.succ) (fun j ↦ hc j.succ) X ⟨i', by omega⟩

/-- Right-whiskering preserves `IsLadderable` (via `ladderExtendRight`). -/
theorem IsLadderable.whiskerRight {n m₁ m₂ m₃ : ℕ}
    {k : Fin m₁ → ℕ} {l : Fin m₂ → ℕ} (t : Fin m₃ → ℕ)
    (ht : ∀ j, t j ≤ n)
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) :
    IsLadderable K q n (finPrepend k t) (finPrepend l t)
      ((spiderUpTensorPrependIso K q n k t).hom ≫
        (f ▷ spiderUpTensor K q n t) ≫
        (spiderUpTensorPrependIso K q n l t).inv) := by
  rcases hf with rfl | ⟨a₁, b₁, a₂, b₂, hM, hsum, hn0, hk', hl', E, hf⟩
  · exact Or.inl (by simp)
  let M := (m₁ + b₁) + a₁
  have hM' : ((m₃ + m₁) + b₁) + a₁ = ((m₃ + m₂) + b₂) + a₂ := by omega
  have hM_len : m₃ + M = ((m₃ + m₁) + b₁) + a₁ := by omega
  let E_ext := (ladderExtendRight K (natToGlWeight t) (isNBounded_natToGlWeight ht)).map E
  have hE_ext_cast := ladderToSpider_cast_obj (K := K) (q := q) (n := n) hM_len
    (k₂ := pad0n n a₁ b₁ (finPrepend k t))
    (l₂ := fun i ↦ pad0n n a₂ b₂ (finPrepend l t) ⟨i.1, hM' ▸ i.2⟩)
    (fun j ↦ by
      have h1 := congrFun (toNat_glPrepend (natToGlWeight (pad0n n a₁ b₁ k)) (natToGlWeight t)) j
      exact h1.trans (finPrepend_pad0n_apply n a₁ b₁ k t j))
    (fun j ↦ by
      have h1 := congrFun (toNat_glPrepend (natToGlWeight (fun i : Fin M ↦
        pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) (natToGlWeight t)) j
      have h2 : finPrepend (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩) t j =
          finPrepend (pad0n n a₂ b₂ l) t ⟨j.1, by omega⟩ := by
        clear h1
        have hgen : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u : Fin r₁ → ℕ) (v : Fin r₂ → ℕ)
            (_huv : ∀ i : Fin r₁, u i = v ⟨i.1, hr ▸ i.2⟩) (i : Fin (m₃ + r₁)),
            finPrepend u t i = finPrepend v t ⟨i.1, by omega⟩ := by
          intro r₁ r₂ hr; subst hr; intro u v huv i
          have : u = v := funext huv; subst this; rfl
        exact hgen hM _ _ (fun _ ↦ rfl) j
      exact h1.trans (h2.trans (finPrepend_pad0n_apply n a₂ b₂ l t ⟨j.1, by omega⟩)))
    E_ext
  rcases hE_ext_cast with ⟨hk_out, hl_out, E_out, hE_out⟩
  refine Or.inr ⟨a₁, b₁, a₂, b₂, hM', ?_, hn0, hk_out, hl_out, E_out, ?_⟩
  · rw [sum_finPrepend, sum_finPrepend]; omega
  · have hnat := ladderToSpider_map_extendRight K (q := q)
      (natToGlWeight t) (isNBounded_natToGlWeight ht) E
    have hgen_r :
        ∀ (ME : spiderUpTensor K q n (pad0n n a₁ b₁ k) ⟶
            spiderUpTensor K q n (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))
          (Mext : spiderUpTensor K q n (finPrepend (pad0n n a₁ b₁ k) t) ⟶
            spiderUpTensor K q n (finPrepend (fun i : Fin M ↦
              pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩) t))
          (Mout : spiderUpTensor K q n (pad0n n a₁ b₁ (finPrepend k t)) ⟶
            spiderUpTensor K q n (fun i ↦ pad0n n a₂ b₂ (finPrepend l t) ⟨i.1, hM' ▸ i.2⟩)),
          f = (padIso K q n a₁ b₁ k).inv ≫ ME ≫
            (eqToIso (spiderUpTensorCast hM _ (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
            (padIso K q n a₂ b₂ l).hom →
          Mext ≫ (spiderUpTensorPrependIso K q n
              (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩) t).hom =
            (spiderUpTensorPrependIso K q n (pad0n n a₁ b₁ k) t).hom ≫
              (ME ▷ spiderUpTensor K q n t) →
          Mout = (eqToIso (spiderUpTensor_pad0n_finPrepend (K := K) (q := q) a₁ b₁ k t)).inv ≫
            Mext ≫ (eqToIso (spiderUpTensorCast hM_len
              (finPrepend (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩) t)
              (fun i ↦ pad0n n a₂ b₂ (finPrepend l t) ⟨i.1, hM' ▸ i.2⟩) (fun j ↦ by
                have hgen : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u : Fin r₁ → ℕ) (v : Fin r₂ → ℕ)
                    (_huv : ∀ i : Fin r₁, u i = v ⟨i.1, hr ▸ i.2⟩) (i : Fin (m₃ + r₁)),
                    finPrepend u t i = finPrepend v t ⟨i.1, by omega⟩ := by
                  intro r₁ r₂ hr; subst hr; intro u v huv i
                  have : u = v := funext huv; subst this; rfl
                exact (hgen hM _ _ (fun _ ↦ rfl) j).trans
                  (finPrepend_pad0n_apply n a₂ b₂ l t ⟨j.1, by omega⟩)))).hom →
          (spiderUpTensorPrependIso K q n k t).hom ≫
            (f ▷ spiderUpTensor K q n t) ≫
            (spiderUpTensorPrependIso K q n l t).inv =
          (padIso K q n a₁ b₁ (finPrepend k t)).inv ≫ Mout ≫
            (eqToIso (spiderUpTensorCast hM' _ (pad0n n a₂ b₂ (finPrepend l t))
              (fun _ ↦ rfl))).hom ≫
            (padIso K q n a₂ b₂ (finPrepend l t)).hom := by
      intro ME Mext Mout hf' hnat' hMout
      have hpad1 := padIso_finPrepend (K := K) (q := q) (n := n) a₁ b₁ k t
      have hpad2 := padIso_finPrepend (K := K) (q := q) (n := n) a₂ b₂ l t
      have hcast_r := whiskerRight_eqToIso_prepend (K := K) (q := q) (n := n) hM
        (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩) (pad0n n a₂ b₂ l) (fun _ ↦ rfl) t
      have hpad1' : (spiderUpTensorPrependIso K q n k t).hom ≫
          ((padIso K q n a₁ b₁ k).inv ▷ spiderUpTensor K q n t) =
          (padIso K q n a₁ b₁ (finPrepend k t)).inv ≫
          (eqToIso (spiderUpTensor_pad0n_finPrepend (K := K) (q := q) a₁ b₁ k t)).inv ≫
          (spiderUpTensorPrependIso K q n (pad0n n a₁ b₁ k) t).hom := by
        rw [Iso.eq_inv_comp, ← Category.assoc, hpad1, eqToIso_inv_eq]
        simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
          MonoidalCategory.id_whiskerRight, Category.comp_id]
      have hpad2' : ((padIso K q n a₂ b₂ l).hom ▷ spiderUpTensor K q n t) ≫
          (spiderUpTensorPrependIso K q n l t).inv =
          (spiderUpTensorPrependIso K q n (pad0n n a₂ b₂ l) t).inv ≫
          (eqToIso (spiderUpTensor_pad0n_finPrepend (K := K) (q := q) a₂ b₂ l t)).hom ≫
          (padIso K q n a₂ b₂ (finPrepend l t)).hom := by
        rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, hpad2]
        simp only [eqToIso_hom_comp_assoc, eqToIso_refl, Iso.refl_hom,
          Category.id_comp, Iso.inv_hom_id_assoc]
      rw [hf', hMout, MonoidalCategory.comp_whiskerRight, MonoidalCategory.comp_whiskerRight,
        MonoidalCategory.comp_whiskerRight]
      simp only [Category.assoc]
      rw [← Category.assoc (spiderUpTensorPrependIso K q n k t).hom, hpad1']
      simp only [Category.assoc]
      rw [← Category.assoc (spiderUpTensorPrependIso K q n (pad0n n a₁ b₁ k) t).hom, ← hnat']
      simp only [Category.assoc, hcast_r, Iso.hom_inv_id_assoc, hpad2', eqToIso_hom_comp_assoc]
    have hnat_clean :
        ((eqToIso (ladderToSpider_extendRight_obj K (q := q)
            (natToGlWeight t) (isNBounded_natToGlWeight ht)
            (LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk')).symm).hom ≫
          (ladderToSpider K q (m₃ + M) n).map E_ext ≫
          (eqToIso (ladderToSpider_extendRight_obj K (q := q)
            (natToGlWeight t) (isNBounded_natToGlWeight ht)
            (LadderCat.ofWeight (natToGlWeight (fun i : Fin M ↦
              pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl'))).hom) ≫
          (spiderUpTensorPrependIso K q n
            (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩) t).hom =
        (spiderUpTensorPrependIso K q n (pad0n n a₁ b₁ k) t).hom ≫
          ((ladderToSpider K q M n).map E ▷ spiderUpTensor K q n t) := by
      have h0 : ∀ (Z : LadderCat K M n),
          ((eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom ▷
            spiderUpTensor K q n t) = 𝟙 _ := fun Z ↦ by
        change 𝟙 _ ▷ _ = _; exact MonoidalCategory.id_whiskerRight _ _
      have hgen_n : ∀ {A A' B B' C D : Spider K q n}
          (hA : A = A') (hB : B = B') (f : A ⟶ B) (g1 : B' ⟶ D) (g2 : A' ⟶ C) (g3 : C ⟶ D),
          (eqToIso hA).hom ≫ g2 ≫ 𝟙 _ ≫ g3 = f ≫ (eqToIso hB).hom ≫ g1 ≫ 𝟙 _ →
          ((eqToIso hA.symm).hom ≫ f ≫ (eqToIso hB).hom) ≫ g1 = g2 ≫ g3 := by
        intro A A' B B' C D hA hB f g1 g2 g3 h
        subst hA hB
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at h ⊢
        exact h.symm
      have hnat_id := (congrArg (fun x ↦ (eqToIso _).hom ≫ _ ≫ x ≫ _) (h0 _)).symm.trans
        (hnat.symm.trans (congrArg (fun x ↦ _ ≫ (eqToIso _).hom ≫ _ ≫ x) (h0 _)))
      exact hgen_n _ _ _ _ _ _ hnat_id
    have hE_out' : (ladderToSpider K q (((m₃ + m₁) + b₁) + a₁) n).map E_out =
        (eqToIso (spiderUpTensor_pad0n_finPrepend (K := K) (q := q) a₁ b₁ k t)).inv ≫
        ((eqToIso (ladderToSpider_extendRight_obj K (q := q)
            (natToGlWeight t) (isNBounded_natToGlWeight ht)
            (LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk')).symm).hom ≫
          (ladderToSpider K q (m₃ + M) n).map E_ext ≫
          (eqToIso (ladderToSpider_extendRight_obj K (q := q)
            (natToGlWeight t) (isNBounded_natToGlWeight ht)
            (LadderCat.ofWeight (natToGlWeight (fun i : Fin M ↦
              pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl'))).hom) ≫
        (eqToIso (spiderUpTensorCast hM_len
          (finPrepend (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩) t)
          (fun i ↦ pad0n n a₂ b₂ (finPrepend l t) ⟨i.1, hM' ▸ i.2⟩) (fun j ↦ by
            have hgen : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u : Fin r₁ → ℕ) (v : Fin r₂ → ℕ)
                (_huv : ∀ i : Fin r₁, u i = v ⟨i.1, hr ▸ i.2⟩) (i : Fin (m₃ + r₁)),
                finPrepend u t i = finPrepend v t ⟨i.1, by omega⟩ := by
              intro r₁ r₂ hr; subst hr; intro u v huv i
              have : u = v := funext huv; subst this; rfl
            exact (hgen hM _ _ (fun _ ↦ rfl) j).trans
              (finPrepend_pad0n_apply n a₂ b₂ l t ⟨j.1, by omega⟩)))).hom := by
      have hgen_o : ∀ {A A1 A2 B B1 B2 : Spider K q n}
          (hA1 : A = A1) (hA2 : A1 = A2) (hA : A = A2)
          (hB1 : B = B1) (hB2 : B1 = B2) (hB : B = B2)
          (f : A ⟶ B),
          (eqToIso hA).inv ≫ f ≫ (eqToIso hB).hom =
          (eqToIso hA2).inv ≫ ((eqToIso hA1.symm).hom ≫ f ≫ (eqToIso hB1).hom) ≫
            (eqToIso hB2).hom := by
        intro _ _ _ _ _ _ hA1 hA2 _ hB1 hB2 _ f
        subst hA1 hA2 hB1 hB2
        simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact hE_out.trans (hgen_o
        (ladderToSpider_extendRight_obj K (q := q)
          (natToGlWeight t) (isNBounded_natToGlWeight ht)
          (LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk'))
        _ _
        (ladderToSpider_extendRight_obj K (q := q)
          (natToGlWeight t) (isNBounded_natToGlWeight ht)
          (LadderCat.ofWeight (natToGlWeight (fun i : Fin M ↦
            pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl'))
        _ _ _)
    exact hgen_r _ _ _ hf hnat_clean hE_out'

/-- Left-whiskering preserves `IsLadderable` (via `ladderExtendLeft` + `slidePad0nLeftIso`). -/
theorem IsLadderable.whiskerLeft (hq : IsGenericQuantumParameter q) {n m₁ m₂ m₃ : ℕ}
    (t : Fin m₁ → ℕ) (ht : ∀ i, t i ≤ n)
    {k : Fin m₂ → ℕ} {l : Fin m₃ → ℕ}
    (hk : ∀ i, k i ≤ n) (hl : ∀ j, l j ≤ n)
    {f : spiderUpTensor K q n k ⟶ spiderUpTensor K q n l}
    (hf : IsLadderable K q n k l f) :
    IsLadderable K q n (finPrepend t k) (finPrepend t l)
      ((spiderUpTensorPrependIso K q n t k).hom ≫
        (spiderUpTensor K q n t ◁ f) ≫
        (spiderUpTensorPrependIso K q n t l).inv) := by
  rcases hf with rfl | ⟨a₁, b₁, a₂, b₂, hM, hsum, hn0, hk', hl', E, hf⟩
  · exact Or.inl (by simp)
  let M := (m₂ + b₁) + a₁
  have hM' : ((m₁ + m₂) + b₁) + a₁ = ((m₁ + m₃) + b₂) + a₂ := by omega
  let E_ext := (ladderExtendLeft K t ht).map E
  have hS1 := (isLadderIso_slidePad0nLeft hq a₁ b₁ t ht k hk).symm
  rcases hS1 with ⟨hmS1, hkS1, htkS1, ES1, _, hES1, _⟩
  have hS2 := isLadderIso_slidePad0nLeft hq a₂ b₂ t ht l hl
  rcases hS2 with ⟨hmS2, htlS2, hlS2, ES2, _, hES2, _⟩
  have hlen1 : M + m₁ = ((m₂ + m₁) + b₁) + a₁ := by omega
  have hlen2 : ((m₃ + b₂) + a₂) + m₁ = ((m₂ + m₁) + b₁) + a₁ := by omega
  have hM_out : ((m₂ + m₁) + b₁) + a₁ = ((m₃ + m₁) + b₂) + a₂ := by omega
  have hfinPrepend_eq : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u : Fin r₁ → ℕ) (v : Fin r₂ → ℕ)
      (_huv : ∀ i : Fin r₁, u i = v ⟨i.1, hr ▸ i.2⟩) (i : Fin (r₁ + m₁)),
      finPrepend t u i = finPrepend t v ⟨i.1, by omega⟩ := by
    intro r₁ r₂ hr; subst hr; intro u v huv i
    have : u = v := funext huv; subst this; rfl
  have hE_ext_cast := ladderToSpider_cast_obj (K := K) (q := q) (n := n) hlen1
    (k₂ := fun j ↦ finPrepend t (pad0n n a₁ b₁ k) ⟨j.1, hmS1 ▸ j.2⟩)
    (l₂ := fun j ↦ finPrepend t (pad0n n a₂ b₂ l) ⟨j.1, by omega⟩)
    (fun j ↦ toNat_ladderExtendLeft (K := K) t ht _ j)
    (fun j ↦ (toNat_ladderExtendLeft (K := K) t ht _ j).trans
      (hfinPrepend_eq hM _ _ (fun _ ↦ rfl) j))
    E_ext
  rcases hE_ext_cast with ⟨hk_mid, hl_mid, E_mid, hE_mid⟩
  have hS2_cast := ladderToSpider_cast (K := K) (q := q) (n := n) hlen2
    (k₂ := fun j ↦ finPrepend t (pad0n n a₂ b₂ l) ⟨j.1, by omega⟩)
    (l₂ := fun j ↦ pad0n n a₂ b₂ (finPrepend t l) ⟨j.1, hM_out ▸ j.2⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ES2
  rcases hS2_cast with ⟨hl_mid2, hl_out, ES2', hES2'⟩
  let E_all : LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ (finPrepend t k))) hkS1 ⟶
      (LadderCat.ofWeight (natToGlWeight (fun j ↦ pad0n n a₂ b₂ (finPrepend t l)
        ⟨j.1, hM_out ▸ j.2⟩)) hl_out : LadderCat K (((m₂ + m₁) + b₁) + a₁) n) :=
    ES1 ≫ eqToHom (by rfl) ≫ E_mid ≫ eqToHom (by rfl) ≫ ES2'
  refine Or.inr ⟨a₁, b₁, a₂, b₂, hM_out, ?_, hn0, hkS1, hl_out, E_all, ?_⟩
  · rw [sum_finPrepend, sum_finPrepend]; omega
  · have hnat := ladderToSpider_map_extendLeft K (q := q) t ht E
    have hcomp : (ladderToSpider K q (((m₂ + m₁) + b₁) + a₁) n).map E_all =
        (ladderToSpider K q (((m₂ + m₁) + b₁) + a₁) n).map ES1 ≫
        (ladderToSpider K q (((m₂ + m₁) + b₁) + a₁) n).map E_mid ≫
        (ladderToSpider K q (((m₂ + m₁) + b₁) + a₁) n).map ES2' := by
      have h1 := (ladderToSpider K q _ n).map_comp ES1
        (eqToHom (by rfl) ≫ E_mid ≫ eqToHom (by rfl) ≫ ES2')
      have h2 := (ladderToSpider K q _ n).map_comp
        (eqToHom (by rfl) : LadderCat.ofWeight _ htkS1 ⟶ LadderCat.ofWeight _ hk_mid)
        (E_mid ≫ eqToHom (by rfl) ≫ ES2')
      have h3 := (ladderToSpider K q _ n).map_comp E_mid (eqToHom (by rfl) ≫ ES2')
      have h4 := (ladderToSpider K q _ n).map_comp
        (eqToHom (by rfl) : LadderCat.ofWeight _ hl_mid ⟶ LadderCat.ofWeight _ hl_mid2) ES2'
      have hid1 : (ladderToSpider K q _ n).map
          (eqToHom (by rfl) : LadderCat.ofWeight _ htkS1 ⟶ LadderCat.ofWeight _ hk_mid) = 𝟙 _ :=
        (ladderToSpider K q _ n).map_id _
      have hid2 : (ladderToSpider K q _ n).map
          (eqToHom (by rfl) : LadderCat.ofWeight _ hl_mid ⟶ LadderCat.ofWeight _ hl_mid2) = 𝟙 _ :=
        (ladderToSpider K q _ n).map_id _
      exact h1.trans (congrArg (_ ≫ ·) (h2.trans ((congrArg (fun x ↦ x ≫ _) hid1).trans
        ((Category.id_comp _).trans (h3.trans (congrArg (_ ≫ ·) (h4.trans
          ((congrArg (fun x ↦ x ≫ _) hid2).trans (Category.id_comp _)))))))))
    have hnat_clean :
        ((eqToIso (ladderToSpider_extendLeft_obj K (q := q) t ht
            (LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk')).symm).hom ≫
          (ladderToSpider K q (M + m₁) n).map E_ext ≫
          (eqToIso (ladderToSpider_extendLeft_obj K (q := q) t ht
            (LadderCat.ofWeight (natToGlWeight (fun i : Fin M ↦
              pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl'))).hom) ≫
          (spiderUpTensorPrependIso K q n t
            (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)).hom =
        (spiderUpTensorPrependIso K q n t (pad0n n a₁ b₁ k)).hom ≫
          (spiderUpTensor K q n t ◁ (ladderToSpider K q M n).map E) := by
      have h0 : ∀ (Z : LadderCat K M n),
          (spiderUpTensor K q n t ◁ (eqToIso (ladderToSpider_obj_eq K (q := q) Z).symm).hom) =
            𝟙 _ := fun Z ↦ by
        change _ ◁ 𝟙 _ = _; exact MonoidalCategory.whiskerLeft_id _ _
      have hgen_n : ∀ {A A' B B' C D : Spider K q n}
          (hA : A = A') (hB : B = B') (f : A ⟶ B) (g1 : B' ⟶ D) (g2 : A' ⟶ C) (g3 : C ⟶ D),
          (eqToIso hA).hom ≫ g2 ≫ 𝟙 _ ≫ g3 = f ≫ (eqToIso hB).hom ≫ g1 ≫ 𝟙 _ →
          ((eqToIso hA.symm).hom ≫ f ≫ (eqToIso hB).hom) ≫ g1 = g2 ≫ g3 := by
        intro A A' B B' C D hA hB f g1 g2 g3 h
        subst hA hB
        simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id] at h ⊢
        exact h.symm
      have hnat_id := (congrArg (fun x ↦ (eqToIso _).hom ≫ _ ≫ x ≫ _) (h0 _)).symm.trans
        (hnat.symm.trans (congrArg (fun x ↦ _ ≫ (eqToIso _).hom ≫ _ ≫ x) (h0 _)))
      exact hgen_n _ _ _ _ _ _ hnat_id
    have hE_mid_clean :
        (ladderToSpider K q (((m₂ + m₁) + b₁) + a₁) n).map E_mid =
        (eqToIso (spiderUpTensorCast hlen1 (finPrepend t (pad0n n a₁ b₁ k)) _
          (fun _ ↦ rfl))).inv ≫
        ((eqToIso (ladderToSpider_extendLeft_obj K (q := q) t ht
            (LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk')).symm).hom ≫
          (ladderToSpider K q (M + m₁) n).map E_ext ≫
          (eqToIso (ladderToSpider_extendLeft_obj K (q := q) t ht
            (LadderCat.ofWeight (natToGlWeight (fun i : Fin M ↦
              pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl'))).hom) ≫
        (eqToIso (spiderUpTensorCast hlen1
          (finPrepend t (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))
          (fun j ↦ finPrepend t (pad0n n a₂ b₂ l) ⟨j.1, by omega⟩)
          (hfinPrepend_eq hM _ _ (fun _ ↦ rfl)))).hom := by
      have hgen_o : ∀ {A A1 A2 B B1 B2 : Spider K q n}
          (hA1 : A = A1) (hA2 : A1 = A2) (hA : A = A2)
          (hB1 : B = B1) (hB2 : B1 = B2) (hB : B = B2)
          (f : A ⟶ B),
          (eqToIso hA).inv ≫ f ≫ (eqToIso hB).hom =
          (eqToIso hA2).inv ≫ ((eqToIso hA1.symm).hom ≫ f ≫ (eqToIso hB1).hom) ≫
            (eqToIso hB2).hom := by
        intro _ _ _ _ _ _ hA1 hA2 _ hB1 hB2 _ f
        subst hA1 hA2 hB1 hB2
        simp only [eqToIso_refl, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact hE_mid.trans (hgen_o
        (ladderToSpider_extendLeft_obj K (q := q) t ht
          (LadderCat.ofWeight (natToGlWeight (pad0n n a₁ b₁ k)) hk'))
        _ _
        (ladderToSpider_extendLeft_obj K (q := q) t ht
          (LadderCat.ofWeight (natToGlWeight (fun i : Fin M ↦
            pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)) hl'))
        _ _ _)
    have hgen_l :
        ∀ (ME : spiderUpTensor K q n (pad0n n a₁ b₁ k) ⟶
            spiderUpTensor K q n (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))
          (Mext : spiderUpTensor K q n (finPrepend t (pad0n n a₁ b₁ k)) ⟶
            spiderUpTensor K q n (finPrepend t (fun i : Fin M ↦
              pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)))
          (S1 : spiderUpTensor K q n (pad0n n a₁ b₁ (finPrepend t k)) ⟶
            spiderUpTensor K q n (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
              finPrepend t (pad0n n a₁ b₁ k) ⟨j.1, hmS1 ▸ j.2⟩))
          (S2 : spiderUpTensor K q n (finPrepend t (pad0n n a₂ b₂ l)) ⟶
            spiderUpTensor K q n (fun j : Fin (((m₃ + b₂) + a₂) + m₁) ↦
              pad0n n a₂ b₂ (finPrepend t l) ⟨j.1, hmS2 ▸ j.2⟩))
          (Mall : spiderUpTensor K q n (pad0n n a₁ b₁ (finPrepend t k)) ⟶
            spiderUpTensor K q n (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
              pad0n n a₂ b₂ (finPrepend t l) ⟨j.1, hM_out ▸ j.2⟩)),
          f = (padIso K q n a₁ b₁ k).inv ≫ ME ≫
            (eqToIso (spiderUpTensorCast hM _ (pad0n n a₂ b₂ l) (fun _ ↦ rfl))).hom ≫
            (padIso K q n a₂ b₂ l).hom →
          Mext ≫ (spiderUpTensorPrependIso K q n t
              (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩)).hom =
            (spiderUpTensorPrependIso K q n t (pad0n n a₁ b₁ k)).hom ≫
              (spiderUpTensor K q n t ◁ ME) →
          S1 ≫ (eqToIso (spiderUpTensorCast hmS1 _ (finPrepend t (pad0n n a₁ b₁ k))
              (fun _ ↦ rfl))).hom =
            (slidePad0nLeftIso (K := K) (q := q) n a₁ b₁ t k).inv →
          S2 ≫ (eqToIso (spiderUpTensorCast hmS2 _ (pad0n n a₂ b₂ (finPrepend t l))
              (fun _ ↦ rfl))).hom =
            (slidePad0nLeftIso (K := K) (q := q) n a₂ b₂ t l).hom →
          Mall = S1 ≫
            ((eqToIso (spiderUpTensorCast hlen1 (finPrepend t (pad0n n a₁ b₁ k)) _
                (fun _ ↦ rfl))).inv ≫ Mext ≫
              (eqToIso (spiderUpTensorCast hlen1 _ _
                (hfinPrepend_eq hM _ _ (fun _ ↦ rfl)))).hom) ≫
            ((eqToIso (spiderUpTensorCast hlen2 (finPrepend t (pad0n n a₂ b₂ l))
                (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
                  finPrepend t (pad0n n a₂ b₂ l) ⟨j.1, by omega⟩)
                (fun _ ↦ rfl))).inv ≫ S2 ≫
              (eqToIso (spiderUpTensorCast hlen2
                (fun j : Fin (((m₃ + b₂) + a₂) + m₁) ↦
                  pad0n n a₂ b₂ (finPrepend t l) ⟨j.1, hmS2 ▸ j.2⟩)
                (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
                  pad0n n a₂ b₂ (finPrepend t l) ⟨j.1, hM_out ▸ j.2⟩)
                (fun _ ↦ rfl))).hom) →
          (spiderUpTensorPrependIso K q n t k).hom ≫
            (spiderUpTensor K q n t ◁ f) ≫
            (spiderUpTensorPrependIso K q n t l).inv =
          (padIso K q n a₁ b₁ (finPrepend t k)).inv ≫ Mall ≫
            (eqToIso (spiderUpTensorCast hM_out _ (pad0n n a₂ b₂ (finPrepend t l))
              (fun _ ↦ rfl))).hom ≫
            (padIso K q n a₂ b₂ (finPrepend t l)).hom := by
      intro ME Mext S1 S2 Mall hf' hnat' hS1' hS2' hMall
      have hcast_l := whiskerLeft_eqToIso_prepend (K := K) (q := q) (n := n) hM
        (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩) (pad0n n a₂ b₂ l) (fun _ ↦ rfl) t
      have helim1 : (spiderUpTensorPrependIso K q n t k).hom ≫
          (spiderUpTensor K q n t ◁ (padIso K q n a₁ b₁ k).inv) =
          (padIso K q n a₁ b₁ (finPrepend t k)).inv ≫
          (slidePad0nLeftIso (K := K) (q := q) n a₁ b₁ t k).inv ≫
          (spiderUpTensorPrependIso K q n t (pad0n n a₁ b₁ k)).hom := by
        have h := slidePad0nLeftIso_elim (K := K) (q := q) (n := n) a₁ b₁ t k
        rw [Iso.eq_inv_comp, ← Category.assoc]
        have h' := congrArg ((slidePad0nLeftIso (K := K) (q := q) n a₁ b₁ t k).inv ≫ ·) h
        simp only [Iso.inv_hom_id_assoc] at h'
        rw [h']
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      have helim2 : (spiderUpTensor K q n t ◁ (padIso K q n a₂ b₂ l).hom) ≫
          (spiderUpTensorPrependIso K q n t l).inv =
          (spiderUpTensorPrependIso K q n t (pad0n n a₂ b₂ l)).inv ≫
          (slidePad0nLeftIso (K := K) (q := q) n a₂ b₂ t l).hom ≫
          (padIso K q n a₂ b₂ (finPrepend t l)).hom := by
        have h := slidePad0nLeftIso_elim (K := K) (q := q) (n := n) a₂ b₂ t l
        rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, h]
        simp only [Iso.inv_hom_id_assoc]
      have hMall_eq : Mall ≫
          (eqToIso (spiderUpTensorCast hM_out _ (pad0n n a₂ b₂ (finPrepend t l))
            (fun _ ↦ rfl))).hom =
          (slidePad0nLeftIso (K := K) (q := q) n a₁ b₁ t k).inv ≫ Mext ≫
          (eqToIso (spiderUpTensorCast (by omega : M + m₁ = ((m₃ + b₂) + a₂) + m₁)
            (finPrepend t (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))
            (finPrepend t (pad0n n a₂ b₂ l)) (hfinPrepend_eq hM _ _ (fun _ ↦ rfl)))).hom ≫
          (slidePad0nLeftIso (K := K) (q := q) n a₂ b₂ t l).hom := by
        rw [hMall]
        simp only [Category.assoc]
        have h1 : S1 ≫ (eqToIso (spiderUpTensorCast hlen1 (finPrepend t (pad0n n a₁ b₁ k)) _
            (fun _ ↦ rfl))).inv = (slidePad0nLeftIso (K := K) (q := q) n a₁ b₁ t k).inv := by
          simpa only [eqToIso_inv_eq] using hS1'
        have h2 : (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) hlen1
            (finPrepend t (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))
            (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
              finPrepend t (pad0n n a₂ b₂ l) ⟨j.1, by omega⟩)
            (hfinPrepend_eq hM _ _ (fun _ ↦ rfl)))).hom ≫
            (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) hlen2
              (finPrepend t (pad0n n a₂ b₂ l))
              (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
                finPrepend t (pad0n n a₂ b₂ l) ⟨j.1, by omega⟩)
              (fun _ ↦ rfl))).inv =
            (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n)
              (by omega : M + m₁ = ((m₃ + b₂) + a₂) + m₁)
              (finPrepend t (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))
              (finPrepend t (pad0n n a₂ b₂ l)) (hfinPrepend_eq hM _ _ (fun _ ↦ rfl)))).hom := by
          rw [eqToIso_inv_eq, eqToIso_hom_comp]
        have h3 : S2 ≫
            (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) hlen2
              (fun j : Fin (((m₃ + b₂) + a₂) + m₁) ↦
                pad0n n a₂ b₂ (finPrepend t l) ⟨j.1, hmS2 ▸ j.2⟩)
              (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
                pad0n n a₂ b₂ (finPrepend t l) ⟨j.1, hM_out ▸ j.2⟩)
              (fun _ ↦ rfl))).hom ≫
            (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) hM_out
              (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
                pad0n n a₂ b₂ (finPrepend t l) ⟨j.1, hM_out ▸ j.2⟩)
              (pad0n n a₂ b₂ (finPrepend t l)) (fun _ ↦ rfl))).hom =
            (slidePad0nLeftIso (K := K) (q := q) n a₂ b₂ t l).hom := by
          rw [eqToIso_hom_comp]; exact hS2'
        rw [← Category.assoc S1, h1]
        congr 1; congr 1
        rw [← Category.assoc (eqToIso (spiderUpTensorCast (K := K) (q := q) (n := n) hlen1
            (finPrepend t (fun i : Fin M ↦ pad0n n a₂ b₂ l ⟨i.1, hM ▸ i.2⟩))
            (fun j : Fin (((m₂ + m₁) + b₁) + a₁) ↦
              finPrepend t (pad0n n a₂ b₂ l) ⟨j.1, by omega⟩)
            (hfinPrepend_eq hM _ _ (fun _ ↦ rfl)))).hom, h2, h3]
      rw [hf', MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp]
      simp only [Category.assoc]
      rw [← Category.assoc (spiderUpTensorPrependIso K q n t k).hom, helim1]
      simp only [Category.assoc]
      rw [← Category.assoc (spiderUpTensorPrependIso K q n t (pad0n n a₁ b₁ k)).hom, ← hnat']
      simp only [Category.assoc, hcast_l, Iso.hom_inv_id_assoc, helim2]
      simp only [← Category.assoc]
      have hfin := congrArg (fun x ↦ (padIso K q n a₁ b₁ (finPrepend t k)).inv ≫ x ≫
        (padIso K q n a₂ b₂ (finPrepend t l)).hom) hMall_eq.symm
      simpa only [Category.assoc] using hfin
    have hMall_prf := hcomp.trans (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) hE_mid_clean hES2'))
    exact hgen_l _ _ _ _ _ hf hnat_clean hES1 hES2 hMall_prf

/-- Monoidal tensor product preserves `IsLadderable`. -/
theorem IsLadderable.tensor (hq : IsGenericQuantumParameter q) {n m₁ m₂ m₃ m₄ : ℕ}
    {k₁ : Fin m₁ → ℕ} {l₁ : Fin m₂ → ℕ} {k₂ : Fin m₃ → ℕ} {l₂ : Fin m₄ → ℕ}
    (hk₁ : ∀ i, k₁ i ≤ n) (hl₁ : ∀ i, l₁ i ≤ n) (hk₂ : ∀ i, k₂ i ≤ n) (hl₂ : ∀ i, l₂ i ≤ n)
    {f : spiderUpTensor K q n k₁ ⟶ spiderUpTensor K q n l₁}
    {g : spiderUpTensor K q n k₂ ⟶ spiderUpTensor K q n l₂}
    (hf : IsLadderable K q n k₁ l₁ f) (hg : IsLadderable K q n k₂ l₂ g) :
    IsLadderable K q n (finPrepend k₁ k₂) (finPrepend l₁ l₂)
      ((spiderUpTensorPrependIso K q n k₁ k₂).hom ≫
        (f ⊗ₘ g) ≫
        (spiderUpTensorPrependIso K q n l₁ l₂).inv) := by
  have hfg : (spiderUpTensorPrependIso K q n k₁ k₂).hom ≫
      (f ⊗ₘ g) ≫ (spiderUpTensorPrependIso K q n l₁ l₂).inv =
      ((spiderUpTensorPrependIso K q n k₁ k₂).hom ≫
        (f ▷ spiderUpTensor K q n k₂) ≫
        (spiderUpTensorPrependIso K q n l₁ k₂).inv) ≫
      ((spiderUpTensorPrependIso K q n l₁ k₂).hom ≫
        (spiderUpTensor K q n l₁ ◁ g) ≫
        (spiderUpTensorPrependIso K q n l₁ l₂).inv) := by
    rw [MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hfg]
  exact (hf.whiskerRight k₂ hk₂).comp (finPrepend_le hk₁ hk₂) (finPrepend_le hl₁ hk₂)
    (finPrepend_le hl₁ hl₂) (hg.whiskerLeft hq l₁ hl₁ hk₂ hl₂)



end LadderableTensor

end Papers.arxiv_1210_6437
