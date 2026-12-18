/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderCategoryDef

/-!
# Equivalence $\mathrm{Lad}_m^n / \text{(5.1)–(5.5)} \simeq \dot{U}^n(\mathfrak{gl}_m)$

Completes the proof of **Proposition 5.1.2 (`prop:LaddertoU`)** from §5.1 of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):
constructs the inverse functor `dotNBoundedToLadderQuot` via `ZeroAdjoin`, establishes the
equivalence `ladderQuotEquivDotNBounded : LadderQuot K q m n ≌ DotUqGlNBounded K q m n`,
and deduces fullness (`ladderToDotNBounded_full`).

The inverse sends a generator $E_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to
\underline{l}$ to the rung `LadderCat.ladderF i r` between the objects with labels
$\underline{k}$ and $\underline{l}$ when both are $n$-bounded, and to zero otherwise. A composite
of generators through a weight $\underline{w}$ is then sent to the sum over all middle objects
of the composites of rungs, which is the form of the relations `LadderRel`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset

namespace Papers.arxiv_1210_6437

universe u

section LadderCatSection

variable {K : Type u} [Field K] {q : K} {m n : ℕ}

private def dotToZeroObj (K : Type u) [Field K] (q : K) (m n : ℕ) (k : GlWeight m) :
    ZeroAdjoin (LadderQuot K q m n) :=
  if hk : IsNBounded n k then ZeroAdjoin.of ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk))
  else ZeroAdjoin.zeroObj

private theorem dotToZeroObj_of {k : GlWeight m} (hk : IsNBounded n k) :
    dotToZeroObj K q m n k =
      ZeroAdjoin.of ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk)) :=
  dite_eq_left_of_eq_true (eq_true hk)

private theorem dotToZeroObj_none {k : GlWeight m} (hk : ¬ IsNBounded n k) :
    dotToZeroObj K q m n k = ZeroAdjoin.zeroObj :=
  dite_eq_right_of_eq_false (eq_false hk)

/-- The morphism between the images of the weights `k` and `l` whose component between
$n$-bounded weights is the entry of the family `φ` of ladders, and which is zero when `k` or `l`
is not $n$-bounded. -/
private def zeroHom (q : K) (φ : ∀ X Y : LadderCat K m n, X ⟶ Y) (k l : GlWeight m) :
    dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n l :=
  if hk : IsNBounded n k then
    if hl : IsNBounded n l then
      eqToHom (dotToZeroObj_of hk) ≫
        ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
          (φ (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl))) ≫
        eqToHom (dotToZeroObj_of hl).symm
    else 0
  else 0

private theorem conj_zeroHom (φ : ∀ X Y : LadderCat K m n, X ⟶ Y) {k l : GlWeight m}
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    eqToHom (dotToZeroObj_of hk).symm ≫ zeroHom q φ k l ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (φ (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl))) := by
  simp only [zeroHom, hk, hl, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, eqToHom_trans_assoc, Category.id_comp]

private theorem zeroHom_ext {k l : GlWeight m}
    {f g : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n l}
    (h : ∀ (hk : IsNBounded n k) (hl : IsNBounded n l),
      eqToHom (dotToZeroObj_of hk).symm ≫ f ≫ eqToHom (dotToZeroObj_of hl) =
        eqToHom (dotToZeroObj_of hk).symm ≫ g ≫ eqToHom (dotToZeroObj_of hl)) : f = g := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n l
    · exact (cancel_mono (eqToHom (dotToZeroObj_of hl))).mp
        ((cancel_epi (eqToHom (dotToZeroObj_of hk).symm)).mp (h hk hl))
    · exact (ZeroAdjoin.eq_zero_of_tgt (dotToZeroObj_none hl) f).trans
        (ZeroAdjoin.eq_zero_of_tgt (dotToZeroObj_none hl) g).symm
  · exact (ZeroAdjoin.eq_zero_of_src (dotToZeroObj_none hk) f).trans
      (ZeroAdjoin.eq_zero_of_src (dotToZeroObj_none hk) g).symm

private theorem zeroHom_congr (q : K) {φ ψ : ∀ X Y : LadderCat K m n, X ⟶ Y} {k l : GlWeight m}
    (h : ∀ (hk : IsNBounded n k) (hl : IsNBounded n l),
      (toLadderQuot K q m n).map (φ (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl)) =
        (toLadderQuot K q m n).map (ψ (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl))) :
    zeroHom q φ k l = zeroHom q ψ k l :=
  zeroHom_ext fun hk hl ↦ by rw [conj_zeroHom, conj_zeroHom, h hk hl]

private theorem zeroHom_zero (q : K) (k l : GlWeight m) :
    zeroHom q (fun X Y : LadderCat K m n ↦ (0 : X ⟶ Y)) k l = 0 :=
  zeroHom_ext fun hk hl ↦ by
    rw [conj_zeroHom, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    rfl

private theorem zeroHom_eq_zero (q : K) {φ : ∀ X Y : LadderCat K m n, X ⟶ Y} {k l : GlWeight m}
    (h : ∀ (hk : IsNBounded n k) (hl : IsNBounded n l),
      φ (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl) = 0) : zeroHom q φ k l = 0 :=
  (zeroHom_congr q fun hk hl ↦ by rw [h hk hl]).trans (zeroHom_zero q k l)

private theorem zeroHom_add (q : K) (φ ψ : ∀ X Y : LadderCat K m n, X ⟶ Y) (k l : GlWeight m) :
    zeroHom q φ k l + zeroHom q ψ k l = zeroHom q (fun X Y ↦ φ X Y + ψ X Y) k l :=
  zeroHom_ext fun hk hl ↦ by
    rw [Preadditive.add_comp, Preadditive.comp_add, conj_zeroHom, conj_zeroHom, conj_zeroHom,
      Functor.map_add]
    rfl

private theorem zeroHom_smul (q : K) (c : K) (φ : ∀ X Y : LadderCat K m n, X ⟶ Y)
    (k l : GlWeight m) : c • zeroHom q φ k l = zeroHom q (fun X Y ↦ c • φ X Y) k l :=
  zeroHom_ext fun hk hl ↦ by
    rw [Linear.smul_comp, Linear.comp_smul, conj_zeroHom, conj_zeroHom, Functor.map_smul]
    rfl

private theorem zeroHom_sum (q : K) {ι : Type*} (s : Finset ι)
    (φ : ι → ∀ X Y : LadderCat K m n, X ⟶ Y) (k l : GlWeight m) :
    ∑ t ∈ s, zeroHom q (φ t) k l = zeroHom q (fun X Y ↦ ∑ t ∈ s, φ t X Y) k l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (zeroHom_zero q k l).symm
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [ih, zeroHom_add]

private theorem zeroHom_id (q : K) {φ : ∀ X Y : LadderCat K m n, X ⟶ Y} {k : GlWeight m}
    (h : ∀ hk : IsNBounded n k, (toLadderQuot K q m n).map
      (φ (LadderCat.ofWeight k hk) (LadderCat.ofWeight k hk)) = 𝟙 _) :
    zeroHom q φ k k = 𝟙 _ :=
  zeroHom_ext fun hk _ ↦ by
    rw [conj_zeroHom, h hk, ZeroAdjoin.ofHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- A composite through the weight `w` is the family of two-rung ladders through objects at `w`,
provided the first family vanishes unless its target has labels `w`. -/
private theorem zeroHom_comp (q : K) {φ : ∀ X Y : LadderCat K m n, X ⟶ Y}
    {ψ : ∀ X Y : LadderCat K m n, X ⟶ Y} {k l : GlWeight m} (w : GlWeight m)
    (hφ : ∀ (hk : IsNBounded n k) (A : LadderCat K m n), A.weight ≠ w →
      φ (LadderCat.ofWeight k hk) A = 0) :
    zeroHom q φ k w ≫ zeroHom q ψ w l =
      zeroHom q (fun X Y ↦ φ X (X.atWeight w) ≫ ψ (X.atWeight w) Y) k l :=
  zeroHom_ext fun hk hl ↦ by
    rw [conj_zeroHom]
    have hA := (LadderCat.ofWeight k hk : LadderCat K m n).isAt_atWeight w
    generalize (LadderCat.ofWeight k hk : LadderCat K m n).atWeight w = A at hA
    by_cases hw : IsNBounded n w
    · obtain rfl : A = LadderCat.ofWeight w hw := LadderCat.ext_weight (hA.weight_eq hw)
      rw [Functor.map_comp, ZeroAdjoin.ofHom_comp, ← conj_zeroHom φ hk hw, ← conj_zeroHom ψ hw hl]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · rw [ZeroAdjoin.eq_zero_of_tgt (dotToZeroObj_none hw) (zeroHom q φ k w),
        hφ hk A fun h ↦ hw (h ▸ A.isNBounded), Limits.zero_comp (f := ψ A _),
        Functor.map_zero, Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]
      rfl

/-- The images of the generators of $\dot{U}(\mathfrak{gl}_m)$ in the quotient of the ladder
category with a zero object adjoined. -/
private def dotToZeroData (K : Type u) [Field K] (q : K) (m n : ℕ) :
    DotGeneratorData m (ZeroAdjoin (LadderQuot K q m n)) where
  obj := dotToZeroObj K q m n
  mapE i r := zeroHom q (LadderCat.ladderF i r)
  mapF i r := zeroHom q (LadderCat.ladderE i r)

private theorem dotToZero_map_divE (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    ((dotToZeroData K q m n).freeFunctor K).map (FreeDotUqGl.divE i r k l) =
      zeroHom q (LadderCat.ladderF i r) k l := by
  by_cases h : l = k + r • simpleRoot i
  · exact (dotToZeroData K q m n).freeFunctor_map_divE K i r h
  · rw [FreeDotUqGl.divE_eq_zero i r h, Functor.map_zero]
    exact (zeroHom_eq_zero q fun _ _ ↦ LadderCat.ladderF_eq_zero i r h).symm

private theorem dotToZero_map_divF (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    ((dotToZeroData K q m n).freeFunctor K).map (FreeDotUqGl.divF i r k l) =
      zeroHom q (LadderCat.ladderE i r) k l := by
  by_cases h : l = k - r • simpleRoot i
  · exact (dotToZeroData K q m n).freeFunctor_map_divF K i r h
  · rw [FreeDotUqGl.divF_eq_zero i r h, Functor.map_zero]
    exact (zeroHom_eq_zero q fun _ _ ↦ LadderCat.ladderE_eq_zero i r h).symm

section

variable {k l : GlWeight m}

private theorem dotToZero_map_comp {φ ψ : ∀ X Y : LadderCat K m n, X ⟶ Y} (w : GlWeight m)
    {f : (FreeDotUqGl.ofWeight k : FreeDotUqGl K m) ⟶ FreeDotUqGl.ofWeight w}
    {g : (FreeDotUqGl.ofWeight w : FreeDotUqGl K m) ⟶ FreeDotUqGl.ofWeight l}
    (hf : ((dotToZeroData K q m n).freeFunctor K).map f = zeroHom q φ k w)
    (hg : ((dotToZeroData K q m n).freeFunctor K).map g = zeroHom q ψ w l)
    (hφ : ∀ (hk : IsNBounded n k) (A : LadderCat K m n), A.weight ≠ w →
      φ (LadderCat.ofWeight k hk) A = 0) :
    ((dotToZeroData K q m n).freeFunctor K).map (f ≫ g) =
      zeroHom q (fun X Y ↦ φ X (X.atWeight w) ≫ ψ (X.atWeight w) Y) k l := by
  rw [Functor.map_comp, hf, hg]
  exact zeroHom_comp q w hφ

private theorem dotToZero_map_add {φ ψ : ∀ X Y : LadderCat K m n, X ⟶ Y}
    {f g : (FreeDotUqGl.ofWeight k : FreeDotUqGl K m) ⟶ FreeDotUqGl.ofWeight l}
    (hf : ((dotToZeroData K q m n).freeFunctor K).map f = zeroHom q φ k l)
    (hg : ((dotToZeroData K q m n).freeFunctor K).map g = zeroHom q ψ k l) :
    ((dotToZeroData K q m n).freeFunctor K).map (f + g) =
      zeroHom q (fun X Y ↦ φ X Y + ψ X Y) k l := by
  rw [Functor.map_add, hf, hg]
  exact zeroHom_add q φ ψ k l

private theorem dotToZero_map_smul {φ : ∀ X Y : LadderCat K m n, X ⟶ Y} (c : K)
    {f : (FreeDotUqGl.ofWeight k : FreeDotUqGl K m) ⟶ FreeDotUqGl.ofWeight l}
    (hf : ((dotToZeroData K q m n).freeFunctor K).map f = zeroHom q φ k l) :
    ((dotToZeroData K q m n).freeFunctor K).map (c • f) =
      zeroHom q (fun X Y ↦ c • φ X Y) k l := by
  rw [Functor.map_smul, hf]
  exact zeroHom_smul q c φ k l

private theorem dotToZero_map_sum {ι : Type*} (s : Finset ι)
    {φ : ι → ∀ X Y : LadderCat K m n, X ⟶ Y}
    {f : ι → ((FreeDotUqGl.ofWeight k : FreeDotUqGl K m) ⟶ FreeDotUqGl.ofWeight l)}
    (hf : ∀ t ∈ s, ((dotToZeroData K q m n).freeFunctor K).map (f t) = zeroHom q (φ t) k l) :
    ((dotToZeroData K q m n).freeFunctor K).map (∑ t ∈ s, f t) =
      zeroHom q (fun X Y ↦ ∑ t ∈ s, φ t X Y) k l := by
  rw [Functor.map_sum, Finset.sum_congr rfl hf]
  exact zeroHom_sum q s φ k l

end

open LadderCat in
private theorem dotToZero_map_eq {X Y : FreeDotUqGl K m} {f g : X ⟶ Y}
    (h : DotRel K q m f g) :
    ((dotToZeroData K q m n).freeFunctor K).map f =
      ((dotToZeroData K q m n).freeFunctor K).map g := by
  cases h with
  | zero_E i k =>
    rw [dotToZero_map_divE, CategoryTheory.Functor.map_id]
    exact zeroHom_id q fun hk ↦ (toLinearRelQuot_map_eq (LadderRel.zero_F i _)).trans
      (CategoryTheory.Functor.map_id _ _)
  | zero_F i k =>
    rw [dotToZero_map_divF, CategoryTheory.Functor.map_id]
    exact zeroHom_id q fun hk ↦ (toLinearRelQuot_map_eq (LadderRel.zero_E i _)).trans
      (CategoryTheory.Functor.map_id _ _)
  | @switch i r s k l p hl hp =>
    subst hl hp
    exact (dotToZero_map_comp _ (dotToZero_map_divF i s _ _) (dotToZero_map_divE i r _ _)
      fun _ A hA ↦ ladderE_eq_zero i s hA).trans ((zeroHom_congr q fun hk hp ↦
        toLinearRelQuot_map_eq (LadderRel.switch i r s (X := ofWeight k hk) (Y := ofWeight _ hp)
          _ (isAt_atWeight _ _) (fun _ ↦ isAt_atWeight _ _) rfl)).trans
        (dotToZero_map_sum _ fun t _ ↦
          dotToZero_map_smul _ (dotToZero_map_comp _ (dotToZero_map_divE i (r - t) _ _)
            (dotToZero_map_divF i (s - t) _ _)
            fun _ A hA ↦ ladderF_eq_zero i (r - t) hA)).symm)
  | @comm_EF i j hij r s k l l' p hl hl' hp =>
    subst hl hl' hp
    exact (dotToZero_map_comp _ (dotToZero_map_divF j s _ _) (dotToZero_map_divE i r _ _)
      fun _ A hA ↦ ladderE_eq_zero j s hA).trans ((zeroHom_congr q fun hk hp ↦
        toLinearRelQuot_map_eq (LadderRel.comm_EF hij r s (X := ofWeight k hk)
          (Y := ofWeight _ hp) (isAt_atWeight _ _) (isAt_atWeight _ _) rfl)).trans
        (dotToZero_map_comp _ (dotToZero_map_divE i r _ _) (dotToZero_map_divF j s _ _)
          fun _ A hA ↦ ladderF_eq_zero i r hA).symm)
  | @serre_E i j hadj k a b c d p ha hb hp hc hd =>
    subst ha hb hp hc hd
    exact (dotToZero_map_comp _ (dotToZero_map_divE i 1 _ _)
      (dotToZero_map_comp _ (dotToZero_map_divE j 1 _ _) (dotToZero_map_divE i 1 _ _)
        fun _ A hA ↦ ladderF_eq_zero j 1 (by rwa [one_nsmul]))
      fun _ A hA ↦ ladderF_eq_zero i 1 (by rwa [one_nsmul])).trans
      ((zeroHom_congr q fun hk hp ↦ toLinearRelQuot_map_eq
        (LadderRel.serre_F hadj (X := ofWeight k hk) (Y := ofWeight _ hp) (isAt_atWeight _ _)
          (isAt_atWeight _ _) (isAt_atWeight _ _) (isAt_atWeight _ _) rfl)).trans
        (dotToZero_map_add
          (dotToZero_map_comp _ (dotToZero_map_divE j 1 _ _) (dotToZero_map_divE i 2 _ _)
            fun _ A hA ↦ ladderF_eq_zero j 1 (by rwa [one_nsmul]))
          (dotToZero_map_comp _ (dotToZero_map_divE i 2 _ _) (dotToZero_map_divE j 1 _ _)
            fun _ A hA ↦ ladderF_eq_zero i 2 hA)).symm)
  | @serre_F i j hadj k a b c d p ha hb hp hc hd =>
    subst ha hb hp hc hd
    exact (dotToZero_map_comp _ (dotToZero_map_divF i 1 _ _)
      (dotToZero_map_comp _ (dotToZero_map_divF j 1 _ _) (dotToZero_map_divF i 1 _ _)
        fun _ A hA ↦ ladderE_eq_zero j 1 (by rwa [one_nsmul]))
      fun _ A hA ↦ ladderE_eq_zero i 1 (by rwa [one_nsmul])).trans
      ((zeroHom_congr q fun hk hp ↦ toLinearRelQuot_map_eq
        (LadderRel.serre_E hadj (X := ofWeight k hk) (Y := ofWeight _ hp) (isAt_atWeight _ _)
          (isAt_atWeight _ _) (isAt_atWeight _ _) (isAt_atWeight _ _) rfl)).trans
        (dotToZero_map_add
          (dotToZero_map_comp _ (dotToZero_map_divF j 1 _ _) (dotToZero_map_divF i 2 _ _)
            fun _ A hA ↦ ladderE_eq_zero j 1 (by rwa [one_nsmul]))
          (dotToZero_map_comp _ (dotToZero_map_divF i 2 _ _) (dotToZero_map_divF j 1 _ _)
            fun _ A hA ↦ ladderE_eq_zero i 2 hA)).symm)
  | @comm_E i j hfar r s k l l' p hl hl' hp =>
    subst hl hl' hp
    exact (dotToZero_map_comp _ (dotToZero_map_divE j s _ _) (dotToZero_map_divE i r _ _)
      fun _ A hA ↦ ladderF_eq_zero j s hA).trans ((zeroHom_congr q fun hk hp ↦
        toLinearRelQuot_map_eq (LadderRel.comm_F hfar r s (X := ofWeight k hk)
          (Y := ofWeight _ hp) (isAt_atWeight _ _) (isAt_atWeight _ _) rfl)).trans
        (dotToZero_map_comp _ (dotToZero_map_divE i r _ _) (dotToZero_map_divE j s _ _)
          fun _ A hA ↦ ladderF_eq_zero i r hA).symm)
  | @comm_F i j hfar r s k l l' p hl hl' hp =>
    subst hl hl' hp
    exact (dotToZero_map_comp _ (dotToZero_map_divF j s _ _) (dotToZero_map_divF i r _ _)
      fun _ A hA ↦ ladderE_eq_zero j s hA).trans ((zeroHom_congr q fun hk hp ↦
        toLinearRelQuot_map_eq (LadderRel.comm_E hfar r s (X := ofWeight k hk)
          (Y := ofWeight _ hp) (isAt_atWeight _ _) (isAt_atWeight _ _) rfl)).trans
        (dotToZero_map_comp _ (dotToZero_map_divF i r _ _) (dotToZero_map_divF j s _ _)
          fun _ A hA ↦ ladderE_eq_zero i r hA).symm)
  | @div_E i r s k l p hl hp =>
    subst hl hp
    exact (dotToZero_map_comp _ (dotToZero_map_divE i r _ _) (dotToZero_map_divE i s _ _)
      fun _ A hA ↦ ladderF_eq_zero i r hA).trans ((zeroHom_congr q fun hk hp ↦
        toLinearRelQuot_map_eq (LadderRel.div_F i r s (X := ofWeight k hk)
          (Y := ofWeight _ hp) (isAt_atWeight _ _) rfl)).trans
        (dotToZero_map_smul _ (dotToZero_map_divE i (r + s) _ _)).symm)
  | @div_F i r s k l p hl hp =>
    subst hl hp
    exact (dotToZero_map_comp _ (dotToZero_map_divF i r _ _) (dotToZero_map_divF i s _ _)
      fun _ A hA ↦ ladderE_eq_zero i r hA).trans ((zeroHom_congr q fun hk hp ↦
        toLinearRelQuot_map_eq (LadderRel.div_E i r s (X := ofWeight k hk)
          (Y := ofWeight _ hp) (isAt_atWeight _ _) rfl)).trans
        (dotToZero_map_smul _ (dotToZero_map_divF i (r + s) _ _)).symm)

/-- The functor from $\dot{U}(\mathfrak{gl}_m)$ to the quotient of the ladder category with a
zero object adjoined. -/
private abbrev dotToZeroFunctor (K : Type u) [Field K] (q : K) (m n : ℕ) :
    DotUqGl K q m ⥤ ZeroAdjoin (LadderQuot K q m n) :=
  (dotToZeroData K q m n).functor fun _ _ _ _ h ↦ dotToZero_map_eq h

private theorem dotToZeroFunctor_map_divE (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    (dotToZeroFunctor K q m n).map (DotUqGl.divE i r k l) =
      zeroHom q (LadderCat.ladderF i r) k l := by
  rw [← DotUqGl.toDotUqGl_map_divE]
  exact dotToZero_map_divE i r k l

private theorem dotToZeroFunctor_map_divF (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    (dotToZeroFunctor K q m n).map (DotUqGl.divF i r k l) =
      zeroHom q (LadderCat.ladderE i r) k l := by
  rw [← DotUqGl.toDotUqGl_map_divF]
  exact dotToZero_map_divF i r k l

/-- Inverse functor `DotUqGlNBounded K q m n ⥤ LadderQuot K q m n`. -/
def dotNBoundedToLadderQuot (K : Type u) [Field K] (q : K) (m n : ℕ) :
    DotUqGlNBounded K q m n ⥤ LadderQuot K q m n :=
  let Ftrunc : DotUqGlTrunc K q m n ⥤ ZeroAdjoin (LadderQuot K q m n) :=
    DotUqGlSubQuot.lift (IsNBounded n) (dotToZeroFunctor K q m n) fun k hk ↦ by
      rw [(dotToZeroFunctor K q m n).map_id]
      exact ZeroAdjoin.eq_zero_of_src (dotToZeroObj_none hk) _
  ZeroAdjoin.restrictFull Ftrunc (isNBoundedObjProp K q m n)
    (fun X ↦ (toLadderQuot K q m n).obj (LadderCat.ofWeight (dotTruncWeight X.obj) X.property))
    (fun X ↦ dotToZeroObj_of X.property)

instance dotNBoundedToLadderQuot_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (dotNBoundedToLadderQuot K q m n).Additive := ZeroAdjoin.restrictFull_additive _ _ _ _
instance dotNBoundedToLadderQuot_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (dotNBoundedToLadderQuot K q m n).Linear K := ZeroAdjoin.restrictFull_linear (K := K) _ _ _ _
instance ladderQuotToDotNBounded_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotToDotNBounded K q m n).Additive := by
  unfold ladderQuotToDotNBounded
  infer_instance
instance ladderQuotToDotNBounded_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotToDotNBounded K q m n).Linear K := by
  unfold ladderQuotToDotNBounded
  infer_instance

/-- The inverse functor sends $E_i^{(r)} \mathbf{1}_{\underline{k}}$ to a rung to the left. -/
private theorem dotNBoundedToLadderQuot_map_divE (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (dotNBoundedToLadderQuot K q m n).map (DotUqGlNBounded.divE i r k l hk hl) =
      (toLadderQuot K q m n).map
        (LadderCat.ladderF i r (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl)) := by
  -- Unfold `ZeroAdjoin.restrictFull` and the lift from the weight-killing quotient.
  change ZeroAdjoin.unofHom (eqToHom (dotToZeroObj_of hk).symm ≫
    (dotToZeroFunctor K q m n).map (DotUqGl.divE i r k l) ≫ eqToHom (dotToZeroObj_of hl)) = _
  rw [dotToZeroFunctor_map_divE]
  exact congrArg ZeroAdjoin.unofHom (conj_zeroHom _ hk hl)

/-- The inverse functor sends $F_i^{(r)} \mathbf{1}_{\underline{k}}$ to a rung to the right. -/
private theorem dotNBoundedToLadderQuot_map_divF (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (dotNBoundedToLadderQuot K q m n).map (DotUqGlNBounded.divF i r k l hk hl) =
      (toLadderQuot K q m n).map
        (LadderCat.ladderE i r (LadderCat.ofWeight k hk) (LadderCat.ofWeight l hl)) := by
  -- Unfold `ZeroAdjoin.restrictFull` and the lift from the weight-killing quotient.
  change ZeroAdjoin.unofHom (eqToHom (dotToZeroObj_of hk).symm ≫
    (dotToZeroFunctor K q m n).map (DotUqGl.divF i r k l) ≫ eqToHom (dotToZeroObj_of hl)) = _
  rw [dotToZeroFunctor_map_divF]
  exact congrArg ZeroAdjoin.unofHom (conj_zeroHom _ hk hl)

/-- The composite `Lad → U̇ⁿ → Lad / relations` is the quotient functor. -/
private theorem dotNBoundedToLadderQuot_map_ladderToDotNBounded {X Y : LadderCat K m n}
    (f : X ⟶ Y) :
    (dotNBoundedToLadderQuot K q m n).map ((ladderToDotNBounded K q m n).map f) =
      (toLadderQuot K q m n).map f := by
  refine LadderCat.hom_induction (P := fun {X Y} f ↦
    (dotNBoundedToLadderQuot K q m n).map ((ladderToDotNBounded K q m n).map f) =
      (toLadderQuot K q m n).map f) ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro X Y
    rw [Functor.map_zero, Functor.map_zero, Functor.map_zero]
    rfl
  · intro X Y f g hf hg
    rw [Functor.map_add, Functor.map_add, Functor.map_add, hf, hg]
    rfl
  · intro X Y c f hf
    rw [Functor.map_smul, Functor.map_smul, Functor.map_smul, hf]
    rfl
  · intro X
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  · intro X i r A B f hf
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hf,
      ladderToDotNBounded_map_ladderF]
    exact congrArg _ (dotNBoundedToLadderQuot_map_divE i r _ _ _ _)
  · intro X i r A B f hf
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, hf,
      ladderToDotNBounded_map_ladderE]
    exact congrArg _ (dotNBoundedToLadderQuot_map_divF i r _ _ _ _)

private theorem ladderQuotToDotNBounded_map_inverse {X Y : FreeDotUqGl K m} (f : X ⟶ Y) :
    ∀ (hX : IsNBounded n X.weight) (hY : IsNBounded n Y.weight),
      (ladderQuotToDotNBounded K q m n).map ((dotNBoundedToLadderQuot K q m n).map
        (DotUqGlNBounded.ofHom (k := X.weight) (l := Y.weight)
          ((toDotUqGl K q m).map f) hX hY)) =
      DotUqGlNBounded.ofHom ((toDotUqGl K q m).map f) hX hY := by
  refine FreeDotUqGl.hom_induction (P := fun {X Y} f ↦
    ∀ (hX : IsNBounded n X.weight) (hY : IsNBounded n Y.weight),
      (ladderQuotToDotNBounded K q m n).map ((dotNBoundedToLadderQuot K q m n).map
        (DotUqGlNBounded.ofHom (k := X.weight) (l := Y.weight)
          ((toDotUqGl K q m).map f) hX hY)) =
      DotUqGlNBounded.ofHom (k := X.weight) (l := Y.weight)
        ((toDotUqGl K q m).map f) hX hY) ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro X Y hX hY
    rw [Functor.map_zero, DotUqGlNBounded.ofHom_zero, Functor.map_zero, Functor.map_zero]
    rfl
  · intro X Y f g hf hg hX hY
    rw [Functor.map_add, DotUqGlNBounded.ofHom_add, Functor.map_add, Functor.map_add,
      hf hX hY, hg hX hY]
    rfl
  · intro X Y c f hf hX hY
    rw [Functor.map_smul, DotUqGlNBounded.ofHom_smul, Functor.map_smul, Functor.map_smul,
      hf hX hY]
    rfl
  · intro k hX hY
    rw [CategoryTheory.Functor.map_id, DotUqGlNBounded.ofHom_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    rfl
  · intro X i r k l f hf hX hl
    rw [Functor.map_comp, DotUqGl.toDotUqGl_map_divE]
    by_cases hk : IsNBounded n k
    · rw [← DotUqGlNBounded.ofHom_comp hX hl hk, Functor.map_comp, Functor.map_comp, hf hX hk]
      exact congrArg _ ((congrArg (ladderQuotToDotNBounded K q m n).map
        (dotNBoundedToLadderQuot_map_divE i r k l hk hl)).trans
        (ladderToDotNBounded_map_ladderF i r _ _))
    · rw [DotUqGlNBounded.ofHom_comp_eq_zero hX hl hk, Functor.map_zero, Functor.map_zero]
      rfl
  · intro X i r k l f hf hX hl
    rw [Functor.map_comp, DotUqGl.toDotUqGl_map_divF]
    by_cases hk : IsNBounded n k
    · rw [← DotUqGlNBounded.ofHom_comp hX hl hk, Functor.map_comp, Functor.map_comp, hf hX hk]
      exact congrArg _ ((congrArg (ladderQuotToDotNBounded K q m n).map
        (dotNBoundedToLadderQuot_map_divF i r k l hk hl)).trans
        (ladderToDotNBounded_map_ladderE i r _ _))
    · rw [DotUqGlNBounded.ofHom_comp_eq_zero hX hl hk, Functor.map_zero, Functor.map_zero]
      rfl

/-- **Proposition 5.1.2 (`prop:LaddertoU`)**: the quotient of the ladder category $\mathrm{Lad}_m^n$
by relations (5.1)–(5.5) (together with mirrors and distant-rung isotopy) is equivalent to
`DotUqGlNBounded K q m n`. -/
def ladderQuotEquivDotNBounded (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderQuot K q m n ≌ DotUqGlNBounded K q m n where
  functor := ladderQuotToDotNBounded K q m n
  inverse := dotNBoundedToLadderQuot K q m n
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X Y} f ↦ by
    obtain ⟨f0, rfl⟩ := (toLadderQuot K q m n).map_surjective f
    exact (Category.comp_id _).trans
      ((dotNBoundedToLadderQuot_map_ladderToDotNBounded f0).symm.trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X Y} f ↦ by
    induction X using DotUqGlNBounded.ind with | _ kX hkX
    induction Y using DotUqGlNBounded.ind with | _ kY hkY
    obtain ⟨g, rfl⟩ := DotUqGlNBounded.ofHom_surjective hkX hkY f
    obtain ⟨g0, rfl⟩ := (toDotUqGl K q m).map_surjective g
    exact (Category.comp_id _).trans
      ((ladderQuotToDotNBounded_map_inverse g0 hkX hkY).trans (Category.id_comp _).symm)
  functor_unitIso_comp X := by
    -- Both components are identities.
    change (ladderQuotToDotNBounded K q m n).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- The functor of the equivalence of Proposition 5.1.2 is `ladderQuotToDotNBounded`. -/
@[simp]
theorem ladderQuotEquivDotNBounded_functor (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotEquivDotNBounded K q m n).functor = ladderQuotToDotNBounded K q m n := by
  rw [ladderQuotEquivDotNBounded]

/-- The inverse of the equivalence of Proposition 5.1.2 is `dotNBoundedToLadderQuot`. -/
@[simp]
theorem ladderQuotEquivDotNBounded_inverse (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotEquivDotNBounded K q m n).inverse = dotNBoundedToLadderQuot K q m n := by
  rw [ladderQuotEquivDotNBounded]

/-- **Proposition 5.1.2 (`prop:LaddertoU`, fullness)**: the functor
`ladderToDotNBounded : LadderCat K m n ⥤ DotUqGlNBounded K q m n` is full. -/
theorem ladderToDotNBounded_full (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToDotNBounded K q m n).Full where
  map_surjective f := by
    obtain ⟨g, hg⟩ := (ladderQuotEquivDotNBounded K q m n).functor.map_surjective f
    obtain ⟨g0, rfl⟩ := (toLadderQuot K q m n).map_surjective g; exact ⟨g0, hg⟩

/-- Canonical natural isomorphism `ladderToDotNBounded ⋙ dotNBoundedToLadderQuot ≅ toLadderQuot`. -/
def ladderToDotNBoundedCompInverseIso (K : Type u) [Field K] (q : K) (m n : ℕ) :
    ladderToDotNBounded K q m n ⋙ dotNBoundedToLadderQuot K q m n ≅ toLadderQuot K q m n :=
  NatIso.ofComponents (fun _ ↦ (ladderQuotEquivDotNBounded K q m n).unitIso.symm.app _)
    (fun f ↦ (ladderQuotEquivDotNBounded K q m n).unitIso.symm.hom.naturality
      ((toLadderQuot K q m n).map f))

open LadderCat in
/-- Eq. (5.3) (`eq:EE`) in the quotient of the ladder category, for an arbitrary top
object: rungs $r$ and $s$ to the right between the same uprights merge into
$\begin{bmatrix} r + s \\ r \end{bmatrix}_q$ times a rung $r + s$. Both sides are zero when the
labels of `Y` are not those forced by the rungs. -/
theorem toLadderQuot_map_ladderE_comp_ladderE (i : Fin (m - 1)) (r s : ℕ)
    {X A Y : LadderCat K m n} (hA : A.IsAt (X.weight - r • simpleRoot i)) :
    (toLadderQuot K q m n).map (ladderE i r X A ≫ ladderE i s A Y) =
      qBinom q ((r + s : ℕ) : ℤ) r • (toLadderQuot K q m n).map (ladderE i (r + s) X Y) := by
  have hw : X.weight - r • simpleRoot i - s • simpleRoot i =
      X.weight - (r + s) • simpleRoot i := by
    rw [add_smul, sub_sub]
  by_cases hY : Y.weight = X.weight - (r + s) • simpleRoot i
  · rw [← Functor.map_smul]
    exact toLinearRelQuot_map_eq (LadderRel.div_E i r s hA (hY.trans hw.symm))
  · rw [ladderE_eq_zero i (r + s) hY, Functor.map_zero, smul_zero]
    by_cases hA' : A.weight = X.weight - r • simpleRoot i
    · rw [ladderE_eq_zero i s (Y := Y) (by rwa [hA', hw]), Limits.comp_zero, Functor.map_zero]
    · rw [ladderE_eq_zero i r hA', Limits.zero_comp, Functor.map_zero]

open LadderCat in
/-- Eq. (5.5) (`eq:serre1`) of Proposition 5.1.2 in the form printed, with rungs
labelled $1$ only and the coefficient $[2]_q$, here `qBinom q 2 1`: for rungs to the right
between two adjacent pairs $i$, $j$ of uprights, the ladders with rungs $i, i, j$ and $j, i, i$
(read from bottom to top) add up to $[2]_q$ times the ladder with rungs $i, j, i$. It follows
from the divided-power form `LadderRel.serre_E` imposed in `LadderRel` and the relation
`LadderRel.div_E`. A ladder through a middle object whose labels would lie outside
$\{0, \ldots, n\}$ is zero. -/
theorem toLadderQuot_map_serre_E {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) {X A B C C₂ D Y : LadderCat K m n}
    (hA : A.IsAt (X.weight - simpleRoot i))
    (hB : B.IsAt (X.weight - simpleRoot i - simpleRoot j))
    (hC : C.IsAt (X.weight - simpleRoot j))
    (hC₂ : C₂.IsAt (X.weight - simpleRoot j - simpleRoot i))
    (hD : D.IsAt (X.weight - 2 • simpleRoot i))
    (hY : Y.weight = X.weight - simpleRoot i - simpleRoot j - simpleRoot i) :
    (toLadderQuot K q m n).map (ladderE i 1 X A ≫ ladderE i 1 A D ≫ ladderE j 1 D Y) +
        (toLadderQuot K q m n).map (ladderE j 1 X C ≫ ladderE i 1 C C₂ ≫ ladderE i 1 C₂ Y) =
      qBinom q 2 1 •
        (toLadderQuot K q m n).map (ladderE i 1 X A ≫ ladderE j 1 A B ≫ ladderE i 1 B Y) := by
  have h₁ : (toLadderQuot K q m n).map (ladderE i 1 X A ≫ ladderE i 1 A D ≫ ladderE j 1 D Y) =
      qBinom q 2 1 • (toLadderQuot K q m n).map (ladderE i 2 X D ≫ ladderE j 1 D Y) := by
    rw [← Category.assoc, Functor.map_comp,
      toLadderQuot_map_ladderE_comp_ladderE i 1 1 (by rwa [one_smul]), Functor.map_comp,
      Linear.smul_comp]
    rfl
  have h₂ : (toLadderQuot K q m n).map
        (ladderE j 1 X C ≫ ladderE i 1 C C₂ ≫ ladderE i 1 C₂ Y) =
      qBinom q 2 1 • (toLadderQuot K q m n).map (ladderE j 1 X C ≫ ladderE i 2 C Y) := by
    by_cases hC' : C.weight = X.weight - simpleRoot j
    · rw [Functor.map_comp, toLadderQuot_map_ladderE_comp_ladderE i 1 1
        (by rwa [one_smul, hC']), Functor.map_comp, Linear.comp_smul]
      rfl
    · rw [ladderE_eq_zero j 1 (by rwa [one_smul]), Limits.zero_comp, Limits.zero_comp,
        Functor.map_zero, smul_zero]
  rw [h₁, h₂, ← smul_add, ← Functor.map_add, add_comm,
    ← toLinearRelQuot_map_eq (LadderRel.serre_E hadj hA hB hC hD hY)]

open LadderCat in
/-- The mirror reflection of Eq. (5.3) (`eq:EE`) in the quotient of the ladder category, for an
arbitrary top object: rungs $r$ and $s$ to the left between the same uprights merge into
$\begin{bmatrix} r + s \\ r \end{bmatrix}_q$ times a rung $r + s$. Both sides are zero when the
labels of `Y` are not those forced by the rungs. -/
theorem toLadderQuot_map_ladderF_comp_ladderF (i : Fin (m - 1)) (r s : ℕ)
    {X A Y : LadderCat K m n} (hA : A.IsAt (X.weight + r • simpleRoot i)) :
    (toLadderQuot K q m n).map (ladderF i r X A ≫ ladderF i s A Y) =
      qBinom q ((r + s : ℕ) : ℤ) r • (toLadderQuot K q m n).map (ladderF i (r + s) X Y) := by
  have hw : X.weight + r • simpleRoot i + s • simpleRoot i =
      X.weight + (r + s) • simpleRoot i := by
    rw [add_smul, add_assoc]
  by_cases hY : Y.weight = X.weight + (r + s) • simpleRoot i
  · rw [← Functor.map_smul]
    exact toLinearRelQuot_map_eq (LadderRel.div_F i r s hA (hY.trans hw.symm))
  · rw [ladderF_eq_zero i (r + s) hY, Functor.map_zero, smul_zero]
    by_cases hA' : A.weight = X.weight + r • simpleRoot i
    · rw [ladderF_eq_zero i s (Y := Y) (by rwa [hA', hw]), Limits.comp_zero, Functor.map_zero]
    · rw [ladderF_eq_zero i r hA', Limits.zero_comp, Functor.map_zero]

open LadderCat in
/-- The mirror reflection of Eq. (5.5) (`eq:serre1`) of Proposition 5.1.2 in the form printed,
with rungs labelled $1$ only and the coefficient $[2]_q$, here `qBinom q 2 1`: for rungs to the left
between two adjacent pairs $i$, $j$ of uprights, the ladders with rungs $i, i, j$ and $j, i, i$
(read from bottom to top) add up to $[2]_q$ times the ladder with rungs $i, j, i$. It follows
from the divided-power form `LadderRel.serre_F` imposed in `LadderRel` and the relation
`LadderRel.div_F`. A ladder through a middle object whose labels would lie outside
$\{0, \ldots, n\}$ is zero. -/
theorem toLadderQuot_map_serre_F {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) {X A B C C₂ D Y : LadderCat K m n}
    (hA : A.IsAt (X.weight + simpleRoot i))
    (hB : B.IsAt (X.weight + simpleRoot i + simpleRoot j))
    (hC : C.IsAt (X.weight + simpleRoot j))
    (hC₂ : C₂.IsAt (X.weight + simpleRoot j + simpleRoot i))
    (hD : D.IsAt (X.weight + 2 • simpleRoot i))
    (hY : Y.weight = X.weight + simpleRoot i + simpleRoot j + simpleRoot i) :
    (toLadderQuot K q m n).map (ladderF i 1 X A ≫ ladderF i 1 A D ≫ ladderF j 1 D Y) +
        (toLadderQuot K q m n).map (ladderF j 1 X C ≫ ladderF i 1 C C₂ ≫ ladderF i 1 C₂ Y) =
      qBinom q 2 1 •
        (toLadderQuot K q m n).map (ladderF i 1 X A ≫ ladderF j 1 A B ≫ ladderF i 1 B Y) := by
  have h₁ : (toLadderQuot K q m n).map (ladderF i 1 X A ≫ ladderF i 1 A D ≫ ladderF j 1 D Y) =
      qBinom q 2 1 • (toLadderQuot K q m n).map (ladderF i 2 X D ≫ ladderF j 1 D Y) := by
    rw [← Category.assoc, Functor.map_comp,
      toLadderQuot_map_ladderF_comp_ladderF i 1 1 (by rwa [one_smul]), Functor.map_comp,
      Linear.smul_comp]
    rfl
  have h₂ : (toLadderQuot K q m n).map
        (ladderF j 1 X C ≫ ladderF i 1 C C₂ ≫ ladderF i 1 C₂ Y) =
      qBinom q 2 1 • (toLadderQuot K q m n).map (ladderF j 1 X C ≫ ladderF i 2 C Y) := by
    by_cases hC' : C.weight = X.weight + simpleRoot j
    · rw [Functor.map_comp, toLadderQuot_map_ladderF_comp_ladderF i 1 1
        (by rwa [one_smul, hC']), Functor.map_comp, Linear.comp_smul]
      rfl
    · rw [ladderF_eq_zero j 1 (by rwa [one_smul]), Limits.zero_comp, Limits.zero_comp,
        Functor.map_zero, smul_zero]
  rw [h₁, h₂, ← smul_add, ← Functor.map_add, add_comm,
    ← toLinearRelQuot_map_eq (LadderRel.serre_F hadj hA hB hC hD hY)]

end LadderCatSection

end Papers.arxiv_1210_6437
