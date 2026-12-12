/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotShift

import Mathlib.Tactic.Linarith

/-!
# The Monoidal Category $\dot{U}^n(\mathfrak{gl}_\bullet)$

Formalizes the monoidal category $\dot{U}^n(\mathfrak{gl}_\bullet) = \bigoplus_{m \ge 0}
\dot{U}^n(\mathfrak{gl}_m)$ from §6.1 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`), over an arbitrary field $K$ and
parameter $q \in K$:

- Objects are finite $n$-bounded weight tuples $\underline{k} = (k_1, \dots, k_m)$
  (`DotUqGlBullet K q n`).
- Morphisms between equal-length objects come from `DotUqGlTrunc K q m n`, and vanish between
  objects of distinct lengths.
- The tensor product is given by weight concatenation (`finPrepend`) on objects and horizontal
  juxtaposition (`dotTruncWhiskerLeft` / `dotTruncWhiskerRight`) on morphisms.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section DotUqGlBulletCat

variable {K : Type u} [Field K]

/-- Objects of $\dot{U}^n(\mathfrak{gl}_\bullet) = \bigoplus_{m \ge 0} \dot{U}^n(\mathfrak{gl}_m)$:
finite $n$-bounded weight tuples $\underline{k} = (k_1, \dots, k_m)$ (`arXiv:1210.6437v4`, §6). -/
structure DotUqGlBullet (K : Type u) [Field K] (q : K) (n : ℕ) where
  /-- Number of strands (length of the weight tuple). -/
  len : ℕ
  /-- Tuple of $n$-bounded strand weights. -/
  weight : Fin len → ℕ
  le : ∀ i, weight i ≤ n

/-- Raw hom type in $\dot{U}^n(\mathfrak{gl}_\bullet)$: morphisms in `DotUqGlTrunc` when lengths
match, and the zero space `PUnit` otherwise. -/
def DotBulletHomRaw {q : K} {n : ℕ} (X Y : DotUqGlBullet K q n) : Type u :=
  if h : X.len = Y.len then
    dotTruncObj (K := K) (q := q) X.len n (natToGlWeight X.weight) ⟶
      dotTruncObj X.len n (natToGlWeight (fun i ↦ Y.weight (Fin.cast h i)))
  else PUnit.{u + 1}

/-- Wrapped hom type of `DotUqGlBullet K q n`. -/
structure DotBulletHom {q : K} {n : ℕ} (X Y : DotUqGlBullet K q n) : Type u where
  /-- Underlying raw morphism in `DotBulletHomRaw X Y`. -/
  val : DotBulletHomRaw X Y

/-- Construct a morphism in `DotUqGlBullet` between equal-length objects from `DotUqGlTrunc`. -/
private theorem dotBulletHomRaw_eq_of_eq {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n}
    (h : X.len = Y.len) :
    DotBulletHomRaw X Y =
      (dotTruncObj (K := K) (q := q) X.len n (natToGlWeight X.weight) ⟶
        dotTruncObj X.len n (natToGlWeight (fun i ↦ Y.weight (Fin.cast h i)))) := by
  rw [DotBulletHomRaw, dite_eq_left h]

private theorem dotBulletHomRaw_eq_of_ne {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n}
    (h : X.len ≠ Y.len) :
    DotBulletHomRaw X Y = PUnit.{u + 1} := by
  rw [DotBulletHomRaw, dite_eq_right h]

/-- Construct a morphism in `DotUqGlBullet` between equal-length objects from `DotUqGlTrunc`. -/
def DotBulletHom.ofEq {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n} (h : X.len = Y.len)
    (f : dotTruncObj (K := K) (q := q) X.len n (natToGlWeight X.weight) ⟶
      dotTruncObj X.len n (natToGlWeight (fun i ↦ Y.weight (Fin.cast h i)))) :
    DotBulletHom X Y :=
  ⟨cast (dotBulletHomRaw_eq_of_eq h).symm f⟩

/-- Construct the unique zero morphism in `DotUqGlBullet` when lengths differ. -/
def DotBulletHom.ofNe {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n} (h : X.len ≠ Y.len) :
    DotBulletHom X Y :=
  ⟨cast (dotBulletHomRaw_eq_of_ne h).symm PUnit.unit⟩

/-- Extract the underlying `DotUqGlTrunc` morphism when `X.len = Y.len`. -/
def DotBulletHom.toTrunc {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n}
    (f : DotBulletHom X Y) (h : X.len = Y.len) :
    dotTruncObj (K := K) (q := q) X.len n (natToGlWeight X.weight) ⟶
      dotTruncObj X.len n (natToGlWeight (fun i ↦ Y.weight (Fin.cast h i))) :=
  cast (dotBulletHomRaw_eq_of_eq h) f.val

@[simp] theorem DotBulletHom.toTrunc_ofEq {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n}
    (h : X.len = Y.len)
    (f : dotTruncObj (K := K) (q := q) X.len n (natToGlWeight X.weight) ⟶
      dotTruncObj X.len n (natToGlWeight (fun i ↦ Y.weight (Fin.cast h i)))) :
    (DotBulletHom.ofEq h f).toTrunc h = f := by
  simp [DotBulletHom.ofEq, DotBulletHom.toTrunc]

theorem DotBulletHom.ext_of_eq {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n} (h : X.len = Y.len)
    {f g : DotBulletHom X Y} (hfg : f.toTrunc h = g.toTrunc h) : f = g := by
  rcases f with ⟨fv⟩; rcases g with ⟨gv⟩
  congr 1
  exact (cast_inj (dotBulletHomRaw_eq_of_eq h)).mp hfg

theorem DotBulletHom.ext_of_ne {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n} (h : X.len ≠ Y.len)
    (f g : DotBulletHom X Y) : f = g := by
  rcases f with ⟨fv⟩; rcases g with ⟨gv⟩
  congr 1
  apply (cast_inj (dotBulletHomRaw_eq_of_ne h)).mp
  rfl

/-- Composition of morphisms in `DotUqGlBullet`. -/
def dotBulletComp {q : K} {n : ℕ} {X Y Z : DotUqGlBullet K q n}
    (f : DotBulletHom X Y) (g : DotBulletHom Y Z) : DotBulletHom X Z :=
  if hXZ : X.len = Z.len then
    if hXY : X.len = Y.len then
      DotBulletHom.ofEq hXZ
        (f.toTrunc hXY ≫ dotTruncHomCast hXY (g.toTrunc (hXY.symm.trans hXZ)))
    else DotBulletHom.ofEq hXZ 0
  else DotBulletHom.ofNe hXZ

private theorem dotBulletComp_toTrunc_of_eq {q : K} {n : ℕ} {X Y Z : DotUqGlBullet K q n}
    (hXY : X.len = Y.len) (hYZ : Y.len = Z.len)
    (f : DotBulletHom X Y) (g : DotBulletHom Y Z) :
    (dotBulletComp f g).toTrunc (hXY.trans hYZ) =
      f.toTrunc hXY ≫ dotTruncHomCast hXY (g.toTrunc hYZ) := by
  dsimp only [dotBulletComp]
  rw [dite_eq_left (hXY.trans hYZ), dite_eq_left hXY, DotBulletHom.toTrunc_ofEq]

private theorem dotBulletComp_toTrunc_of_ne {q : K} {n : ℕ} {X Y Z : DotUqGlBullet K q n}
    (hXY : X.len ≠ Y.len) (hXZ : X.len = Z.len)
    (f : DotBulletHom X Y) (g : DotBulletHom Y Z) :
    (dotBulletComp f g).toTrunc hXZ = 0 := by
  dsimp only [dotBulletComp]
  rw [dite_eq_left hXZ, dite_eq_right hXY, DotBulletHom.toTrunc_ofEq]

instance instCategoryDotUqGlBullet (q : K) (n : ℕ) : Category.{u} (DotUqGlBullet K q n) where
  Hom X Y := DotBulletHom X Y
  id X := DotBulletHom.ofEq rfl (𝟙 _)
  comp := dotBulletComp
  id_comp {X Y} f := by
    by_cases hXY : X.len = Y.len
    · apply DotBulletHom.ext_of_eq hXY
      rw [dotBulletComp_toTrunc_of_eq rfl hXY, DotBulletHom.toTrunc_ofEq, dotTruncHomCast_rfl,
        Category.id_comp]
    · exact DotBulletHom.ext_of_ne hXY _ _
  comp_id {X Y} f := by
    by_cases hXY : X.len = Y.len
    · apply DotBulletHom.ext_of_eq hXY
      rw [dotBulletComp_toTrunc_of_eq hXY rfl, DotBulletHom.toTrunc_ofEq, dotTruncHomCast_id,
        Category.comp_id]
    · exact DotBulletHom.ext_of_ne hXY _ _
  assoc {W X Y Z} f g h := by
    by_cases hWZ : W.len = Z.len
    · apply DotBulletHom.ext_of_eq hWZ
      by_cases hWX : W.len = X.len <;> by_cases hXY : X.len = Y.len
      · have hYZ : Y.len = Z.len := (hWX.trans hXY).symm.trans hWZ
        rw [dotBulletComp_toTrunc_of_eq (hWX.trans hXY) hYZ,
          dotBulletComp_toTrunc_of_eq hWX hXY,
          dotBulletComp_toTrunc_of_eq hWX (hXY.trans hYZ),
          dotBulletComp_toTrunc_of_eq hXY hYZ,
          dotTruncHomCast_comp, dotTruncHomCast_trans, Category.assoc]
      · have hWY : W.len ≠ Y.len := by omega
        have hXZ : X.len = Z.len := hWX.symm.trans hWZ
        rw [dotBulletComp_toTrunc_of_ne hWY hWZ,
          dotBulletComp_toTrunc_of_eq hWX hXZ,
          dotBulletComp_toTrunc_of_ne hXY hXZ,
          dotTruncHomCast_zero, Limits.comp_zero]
      · have hWY : W.len ≠ Y.len := by omega
        rw [dotBulletComp_toTrunc_of_ne hWY hWZ, dotBulletComp_toTrunc_of_ne hWX hWZ]
      · by_cases hWY : W.len = Y.len
        · have hYZ : Y.len = Z.len := hWY.symm.trans hWZ
          rw [dotBulletComp_toTrunc_of_eq hWY hYZ, dotBulletComp_toTrunc_of_ne hWX hWY,
            Limits.zero_comp, dotBulletComp_toTrunc_of_ne hWX hWZ]
        · rw [dotBulletComp_toTrunc_of_ne hWY hWZ, dotBulletComp_toTrunc_of_ne hWX hWZ]
    · exact DotBulletHom.ext_of_ne hWZ _ _

theorem dotBullet_id_toTrunc {q : K} {n : ℕ} (X : DotUqGlBullet K q n) :
    (𝟙 X : X ⟶ X).toTrunc rfl = 𝟙 _ :=
  DotBulletHom.toTrunc_ofEq rfl _

theorem dotBullet_comp_toTrunc {q : K} {n : ℕ} {X Y Z : DotUqGlBullet K q n}
    (hXY : X.len = Y.len) (hYZ : Y.len = Z.len) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toTrunc (hXY.trans hYZ) = f.toTrunc hXY ≫ dotTruncHomCast hXY (g.toTrunc hYZ) :=
  dotBulletComp_toTrunc_of_eq hXY hYZ f g

theorem dotBullet_comp_toTrunc_eq {q : K} {n : ℕ} {X Y Z : DotUqGlBullet K q n}
    {hXZ : X.len = Z.len} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hXY : X.len = Y.len) (hYZ : Y.len = Z.len) :
    (f ≫ g).toTrunc hXZ = f.toTrunc hXY ≫ dotTruncHomCast hXY (g.toTrunc hYZ) :=
  dotBulletComp_toTrunc_of_eq hXY hYZ f g

theorem dotBullet_comp_toTrunc_of_ne {q : K} {n : ℕ} {X Y Z : DotUqGlBullet K q n}
    (hXY : X.len ≠ Y.len) (hXZ : X.len = Z.len) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toTrunc hXZ = 0 :=
  dotBulletComp_toTrunc_of_ne hXY hXZ f g

/-- Additive abelian group structure on hom-spaces of `DotUqGlBullet`. -/
@[instance_reducible]
def dotBulletAddCommGroup {q : K} {n : ℕ} (X Y : DotUqGlBullet K q n) :
    AddCommGroup (X ⟶ Y) where
  zero := if h : X.len = Y.len then DotBulletHom.ofEq h 0 else DotBulletHom.ofNe h
  add f g := if h : X.len = Y.len then DotBulletHom.ofEq h (f.toTrunc h + g.toTrunc h)
    else DotBulletHom.ofNe h
  neg f := if h : X.len = Y.len then DotBulletHom.ofEq h (-f.toTrunc h)
    else DotBulletHom.ofNe h
  nsmul k f := if h : X.len = Y.len then DotBulletHom.ofEq h (k • f.toTrunc h)
    else DotBulletHom.ofNe h
  zsmul k f := if h : X.len = Y.len then DotBulletHom.ofEq h (k • f.toTrunc h)
    else DotBulletHom.ofNe h
  add_assoc f g h' := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold outer dotBulletAddCommGroup addition on both sides
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
        (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp only [dite_eq_left h, DotBulletHom.toTrunc_ofEq]
      -- Unfold inner dotBulletAddCommGroup additions on both sides
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h + _ =
        _ + (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp [dite_eq_left h, add_assoc]
    · exact DotBulletHom.ext_of_ne h _ _
  zero_add f := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup addition
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h = _
      simp only [dite_eq_left h, DotBulletHom.toTrunc_ofEq]
      -- Unfold dotBulletAddCommGroup zero
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h + _ = _
      simp [dite_eq_left h]
    · exact DotBulletHom.ext_of_ne h _ _
  add_zero f := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup addition
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h = _
      simp only [dite_eq_left h, DotBulletHom.toTrunc_ofEq]
      -- Unfold dotBulletAddCommGroup zero
      change _ + (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h = _
      simp [dite_eq_left h]
    · exact DotBulletHom.ext_of_ne h _ _
  nsmul_zero f := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup nsmul and zero
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
        (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp [dite_eq_left h]
    · exact DotBulletHom.ext_of_ne h _ _
  nsmul_succ k f := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup nsmul and outer addition
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
        (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp only [dite_eq_left h, DotBulletHom.toTrunc_ofEq]
      -- Unfold inner dotBulletAddCommGroup nsmul on RHS
      change _ = (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h + _
      simp [dite_eq_left h, add_nsmul]
    · exact DotBulletHom.ext_of_ne h _ _
  zsmul_zero' f := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup zsmul and zero
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
        (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp [dite_eq_left h]
    · exact DotBulletHom.ext_of_ne h _ _
  zsmul_succ' k f := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup zsmul and outer addition
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
        (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp only [dite_eq_left h, DotBulletHom.toTrunc_ofEq]
      -- Unfold inner dotBulletAddCommGroup zsmul on RHS
      change _ = (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h + _
      simp [dite_eq_left h, add_zsmul]
    · exact DotBulletHom.ext_of_ne h _ _
  zsmul_neg' k f := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup zsmul and neg
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
        (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp only [dite_eq_left h, DotBulletHom.toTrunc_ofEq]
      -- Unfold inner dotBulletAddCommGroup zsmul under negation
      change _ = -(if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp [dite_eq_left h, add_zsmul, Int.negSucc_eq]
    · exact DotBulletHom.ext_of_ne h _ _
  neg_add_cancel f := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup addition, neg, and zero
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
        (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp only [dite_eq_left h, DotBulletHom.toTrunc_ofEq]
      exact neg_add_cancel _
    · exact DotBulletHom.ext_of_ne h _ _
  add_comm f g := by
    by_cases h : X.len = Y.len
    · apply DotBulletHom.ext_of_eq h
      -- Unfold dotBulletAddCommGroup addition on both sides
      change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
        (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
      simp [dite_eq_left h, add_comm]
    · exact DotBulletHom.ext_of_ne h _ _

instance instPreadditiveDotUqGlBullet (q : K) (n : ℕ) :
    Preadditive (DotUqGlBullet K q n) where
  homGroup := dotBulletAddCommGroup
  add_comp P Q R f f' g := by
    by_cases hPR : P.len = R.len
    · apply DotBulletHom.ext_of_eq hPR
      by_cases hPQ : P.len = Q.len
      · have hQR : Q.len = R.len := hPQ.symm.trans hPR
        rw [dotBullet_comp_toTrunc hPQ hQR]
        -- Unfold dotBulletAddCommGroup addition on both sides
        change (if h : P.len = Q.len then DotBulletHom.ofEq h _ else _).toTrunc hPQ ≫ _ =
          (if h : P.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hPR
        simp [dite_eq_left hPQ, dite_eq_left hPR, dotBullet_comp_toTrunc hPQ hQR,
          Preadditive.add_comp]
      · rw [dotBullet_comp_toTrunc_of_ne hPQ hPR]
        -- Unfold dotBulletAddCommGroup addition on RHS
        change (0 : _ ⟶ _) =
          (if h : P.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hPR
        simp [dite_eq_left hPR, dotBullet_comp_toTrunc_of_ne hPQ hPR]
    · exact DotBulletHom.ext_of_ne hPR _ _
  comp_add P Q R f g g' := by
    by_cases hPR : P.len = R.len
    · apply DotBulletHom.ext_of_eq hPR
      by_cases hPQ : P.len = Q.len
      · have hQR : Q.len = R.len := hPQ.symm.trans hPR
        rw [dotBullet_comp_toTrunc hPQ hQR]
        -- Unfold dotBulletAddCommGroup addition on both sides
        change f.toTrunc hPQ ≫ dotTruncHomCast hPQ
            ((if h : Q.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hQR) =
          (if h : P.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hPR
        simp [dite_eq_left hQR, dite_eq_left hPR, dotBullet_comp_toTrunc hPQ hQR,
          dotTruncHomCast_add, Preadditive.comp_add]
      · rw [dotBullet_comp_toTrunc_of_ne hPQ hPR]
        -- Unfold dotBulletAddCommGroup addition on RHS
        change (0 : _ ⟶ _) =
          (if h : P.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hPR
        simp [dite_eq_left hPR, dotBullet_comp_toTrunc_of_ne hPQ hPR]
    · exact DotBulletHom.ext_of_ne hPR _ _

theorem dotBullet_zero_toTrunc {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n} (h : X.len = Y.len) :
    (0 : X ⟶ Y).toTrunc h = 0 := by
  -- Unfold dotBulletAddCommGroup zero
  change (if h' : X.len = Y.len then DotBulletHom.ofEq h' 0 else _).toTrunc h = 0
  rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq]

theorem dotBullet_add_toTrunc {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n}
    (h : X.len = Y.len) (f g : X ⟶ Y) :
    (f + g).toTrunc h = f.toTrunc h + g.toTrunc h := by
  -- Unfold dotBulletAddCommGroup addition
  change (if h' : X.len = Y.len then DotBulletHom.ofEq h' (f.toTrunc h' + g.toTrunc h')
    else _).toTrunc h = _
  rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq]

instance instLinearDotUqGlBullet (q : K) (n : ℕ) : Linear K (DotUqGlBullet K q n) where
  homModule X Y :=
    { smul c f := if h : X.len = Y.len then DotBulletHom.ofEq h (c • f.toTrunc h)
        else DotBulletHom.ofNe h
      one_smul f := by
        by_cases h : X.len = Y.len
        · apply DotBulletHom.ext_of_eq h
          -- Unfold instLinearDotUqGlBullet scalar multiplication
          change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h = _
          simp [dite_eq_left h]
        · exact DotBulletHom.ext_of_ne h _ _
      mul_smul a b f := by
        by_cases h : X.len = Y.len
        · apply DotBulletHom.ext_of_eq h
          -- Unfold outer instLinearDotUqGlBullet scalar multiplications
          change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
            (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
          simp only [dite_eq_left h, DotBulletHom.toTrunc_ofEq]
          -- Unfold inner instLinearDotUqGlBullet scalar multiplication on RHS
          change _ = a • (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
          simp [dite_eq_left h, mul_smul]
        · exact DotBulletHom.ext_of_ne h _ _
      smul_zero c := by
        by_cases h : X.len = Y.len
        · apply DotBulletHom.ext_of_eq h
          -- Unfold instLinearDotUqGlBullet scalar multiplication
          change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
            (0 : X ⟶ Y).toTrunc h
          rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq, dotBullet_zero_toTrunc h, smul_zero]
        · exact DotBulletHom.ext_of_ne h _ _
      smul_add c f g := by
        by_cases h : X.len = Y.len
        · apply DotBulletHom.ext_of_eq h
          -- Unfold outer instLinearDotUqGlBullet scalar multiplication on LHS
          change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h = _
          rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq, dotBullet_add_toTrunc h,
            dotBullet_add_toTrunc h]
          -- Unfold instLinearDotUqGlBullet scalar multiplications on RHS
          change c • (f.toTrunc h + g.toTrunc h) =
            (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h +
            (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
          simp [dite_eq_left h, smul_add]
        · exact DotBulletHom.ext_of_ne h _ _
      add_smul a b f := by
        by_cases h : X.len = Y.len
        · apply DotBulletHom.ext_of_eq h
          -- Unfold instLinearDotUqGlBullet scalar multiplication on LHS
          change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h = _
          rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq, dotBullet_add_toTrunc h]
          -- Unfold instLinearDotUqGlBullet scalar multiplications on RHS
          change (a + b) • f.toTrunc h =
            (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h +
            (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h
          simp [dite_eq_left h, add_smul]
        · exact DotBulletHom.ext_of_ne h _ _
      zero_smul f := by
        by_cases h : X.len = Y.len
        · apply DotBulletHom.ext_of_eq h
          -- Unfold instLinearDotUqGlBullet scalar multiplication
          change (if h' : X.len = Y.len then DotBulletHom.ofEq h' _ else _).toTrunc h =
            (0 : X ⟶ Y).toTrunc h
          rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq, dotBullet_zero_toTrunc h, zero_smul]
        · exact DotBulletHom.ext_of_ne h _ _ }
  smul_comp P Q R c f g := by
    by_cases hPR : P.len = R.len
    · apply DotBulletHom.ext_of_eq hPR
      by_cases hPQ : P.len = Q.len
      · have hQR : Q.len = R.len := hPQ.symm.trans hPR
        rw [dotBullet_comp_toTrunc hPQ hQR]
        -- Unfold instLinearDotUqGlBullet scalar multiplication on both sides
        change (if h : P.len = Q.len then DotBulletHom.ofEq h _ else _).toTrunc hPQ ≫ _ =
          (if h : P.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hPR
        simp [dite_eq_left hPQ, dite_eq_left hPR, dotBullet_comp_toTrunc hPQ hQR,
          Linear.smul_comp]
      · rw [dotBullet_comp_toTrunc_of_ne hPQ hPR]
        -- Unfold instLinearDotUqGlBullet scalar multiplication on RHS
        change (0 : _ ⟶ _) =
          (if h : P.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hPR
        simp [dite_eq_left hPR, dotBullet_comp_toTrunc_of_ne hPQ hPR]
    · exact DotBulletHom.ext_of_ne hPR _ _
  comp_smul P Q R f c g := by
    by_cases hPR : P.len = R.len
    · apply DotBulletHom.ext_of_eq hPR
      by_cases hPQ : P.len = Q.len
      · have hQR : Q.len = R.len := hPQ.symm.trans hPR
        rw [dotBullet_comp_toTrunc hPQ hQR]
        -- Unfold instLinearDotUqGlBullet scalar multiplication on both sides
        change f.toTrunc hPQ ≫ dotTruncHomCast hPQ
            ((if h : Q.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hQR) =
          (if h : P.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hPR
        simp [dite_eq_left hQR, dite_eq_left hPR, dotBullet_comp_toTrunc hPQ hQR,
          dotTruncHomCast_smul, Linear.comp_smul]
      · rw [dotBullet_comp_toTrunc_of_ne hPQ hPR]
        -- Unfold instLinearDotUqGlBullet scalar multiplication on RHS
        change (0 : _ ⟶ _) =
          (if h : P.len = R.len then DotBulletHom.ofEq h _ else _).toTrunc hPR
        simp [dite_eq_left hPR, dotBullet_comp_toTrunc_of_ne hPQ hPR]
    · exact DotBulletHom.ext_of_ne hPR _ _

theorem dotBullet_smul_toTrunc {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n}
    (h : X.len = Y.len) (c : K) (f : X ⟶ Y) :
    (c • f).toTrunc h = c • f.toTrunc h := by
  -- Unfold instLinearDotUqGlBullet scalar multiplication
  change (if h' : X.len = Y.len then DotBulletHom.ofEq h' (c • f.toTrunc h')
    else _).toTrunc h = _
  rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq]

/-- Canonical isomorphism between two objects of `DotUqGlBullet` with equal lengths and equal
weights (up to `Fin.cast`). -/
def dotBulletCastIso {q : K} {n : ℕ} {X Y : DotUqGlBullet K q n}
    (hlen : X.len = Y.len) (hw : ∀ i, X.weight i = Y.weight (Fin.cast hlen i)) :
    X ≅ Y where
  hom := DotBulletHom.ofEq hlen
    (eqToHom (congrArg (fun w ↦ dotTruncObj (K := K) (q := q) X.len n (natToGlWeight w))
      (funext hw)))
  inv := DotBulletHom.ofEq hlen.symm
    (eqToHom (congrArg (fun w ↦ dotTruncObj (K := K) (q := q) Y.len n (natToGlWeight w))
      (funext fun j ↦ by
        have := (hw (Fin.cast hlen.symm j)).symm
        simpa using this)))
  hom_inv_id := by
    apply DotBulletHom.ext_of_eq rfl
    rw [dotBullet_comp_toTrunc hlen hlen.symm, dotBullet_id_toTrunc, DotBulletHom.toTrunc_ofEq,
      DotBulletHom.toTrunc_ofEq]
    rcases X with ⟨lx, wx, _⟩; rcases Y with ⟨ly, wy, _⟩
    dsimp only at hlen hw ⊢
    subst hlen
    have hweq : wx = wy := funext hw
    subst hweq; simp
  inv_hom_id := by
    apply DotBulletHom.ext_of_eq rfl
    rw [dotBullet_comp_toTrunc hlen.symm hlen, dotBullet_id_toTrunc, DotBulletHom.toTrunc_ofEq,
      DotBulletHom.toTrunc_ofEq]
    rcases X with ⟨lx, wx, _⟩; rcases Y with ⟨ly, wy, _⟩
    dsimp only at hlen hw ⊢
    subst hlen
    have hweq : wx = wy := funext hw
    subst hweq; simp

theorem finPrepend_assoc_val {m₁ m₂ m₃ : ℕ}
    (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ) (r : Fin m₃ → ℕ) (i : Fin (m₃ + (m₂ + m₁))) :
    finPrepend (finPrepend k l) r i =
      finPrepend k (finPrepend l r) (Fin.cast (Nat.add_assoc m₃ m₂ m₁).symm i) := by
  have h := congrFun (glPrepend_assoc_cast (natToGlWeight k) (natToGlWeight l) (natToGlWeight r)) i
  rw [← natToGlWeight_finPrepend, ← natToGlWeight_finPrepend, ← natToGlWeight_finPrepend,
    ← natToGlWeight_finPrepend] at h
  exact Int.ofNat.inj h

theorem finPrepend_zero_right_val {m : ℕ} (k : Fin m → ℕ) (i : Fin (0 + m)) :
    finPrepend k Fin.elim0 i = k (Fin.cast (Nat.zero_add m) i) := by
  rw [finPrepend_apply_lt k Fin.elim0 i (by omega)]; rfl

/-- Tensor product of objects in `DotUqGlBullet` by weight-tuple concatenation. -/
abbrev dotBulletTensorObj {q : K} {n : ℕ} (X Y : DotUqGlBullet K q n) :
    DotUqGlBullet K q n where
  len := Y.len + X.len
  weight := finPrepend X.weight Y.weight
  le := finPrepend_le X.le Y.le

/-- Monoidal unit (length-0 empty tuple) in `DotUqGlBullet`. -/
abbrev dotBulletTensorUnit (q : K) (n : ℕ) : DotUqGlBullet K q n where
  len := 0
  weight := Fin.elim0
  le := fun i ↦ i.elim0

/-- Type-clean wrapper for `(dotTruncWhiskerRight q n l).map f` with explicit `dotTruncObj`
endpoints so `implicit`-transparency rewriting works without unfolding `dotTruncWhiskerRight`. -/
def dotTruncWRMap {q : K} {m₁ m₂ n : ℕ} (l : GlWeight m₂) {w₁ w₂ : GlWeight m₁}
    (f : dotTruncObj (K := K) (q := q) m₁ n w₁ ⟶ dotTruncObj m₁ n w₂) :
    dotTruncObj (K := K) (q := q) (m₂ + m₁) n (glPrepend w₁ l) ⟶
      dotTruncObj (m₂ + m₁) n (glPrepend w₂ l) :=
  (dotTruncWhiskerRight q n l).map f

/-- Type-clean wrapper for `(dotTruncWhiskerLeft q n k).map g` with explicit `dotTruncObj`
endpoints so `implicit`-transparency rewriting works without unfolding `dotTruncWhiskerLeft`. -/
def dotTruncWLMap {q : K} {m₁ m₂ n : ℕ} (k : GlWeight m₁) {w₁ w₂ : GlWeight m₂}
    (g : dotTruncObj (K := K) (q := q) m₂ n w₁ ⟶ dotTruncObj m₂ n w₂) :
    dotTruncObj (K := K) (q := q) (m₂ + m₁) n (glPrepend k w₁) ⟶
      dotTruncObj (m₂ + m₁) n (glPrepend k w₂) :=
  (dotTruncWhiskerLeft q n k).map g

theorem dotTruncWRMap_eq {q : K} {m₁ m₂ n : ℕ} (l : GlWeight m₂) {w₁ w₂ : GlWeight m₁}
    (f : dotTruncObj (K := K) (q := q) m₁ n w₁ ⟶ dotTruncObj m₁ n w₂) :
    dotTruncWRMap l f = (dotTruncWhiskerRight q n l).map f := by rfl

theorem dotTruncWLMap_eq {q : K} {m₁ m₂ n : ℕ} (k : GlWeight m₁) {w₁ w₂ : GlWeight m₂}
    (g : dotTruncObj (K := K) (q := q) m₂ n w₁ ⟶ dotTruncObj m₂ n w₂) :
    dotTruncWLMap k g = (dotTruncWhiskerLeft q n k).map g := by rfl

@[simp] theorem dotTruncWRMap_id {q : K} {m₁ m₂ n : ℕ} (l : GlWeight m₂) (w : GlWeight m₁) :
    dotTruncWRMap (K := K) (q := q) (n := n) l (𝟙 (dotTruncObj m₁ n w)) =
      𝟙 (dotTruncObj (m₂ + m₁) n (glPrepend w l)) :=
  (dotTruncWhiskerRight q n l).map_id (dotTruncObj m₁ n w)

@[simp] theorem dotTruncWLMap_id {q : K} {m₁ m₂ n : ℕ} (k : GlWeight m₁) (w : GlWeight m₂) :
    dotTruncWLMap (K := K) (q := q) (n := n) k (𝟙 (dotTruncObj m₂ n w)) =
      𝟙 (dotTruncObj (m₂ + m₁) n (glPrepend k w)) :=
  (dotTruncWhiskerLeft q n k).map_id (dotTruncObj m₂ n w)

@[simp] theorem dotTruncWRMap_zero {q : K} {m₁ m₂ n : ℕ} (l : GlWeight m₂) (w₁ w₂ : GlWeight m₁) :
    dotTruncWRMap (K := K) (q := q) (n := n) l
      (0 : dotTruncObj m₁ n w₁ ⟶ dotTruncObj m₁ n w₂) = 0 :=
  (dotTruncWhiskerRight q n l).map_zero _ _

@[simp] theorem dotTruncWLMap_zero {q : K} {m₁ m₂ n : ℕ} (k : GlWeight m₁) (w₁ w₂ : GlWeight m₂) :
    dotTruncWLMap (K := K) (q := q) (n := n) k
      (0 : dotTruncObj m₂ n w₁ ⟶ dotTruncObj m₂ n w₂) = 0 :=
  (dotTruncWhiskerLeft q n k).map_zero _ _

theorem dotTruncWRMap_comp {q : K} {m₁ m₂ n : ℕ} (l : GlWeight m₂) {w₁ w₂ w₃ : GlWeight m₁}
    (f : dotTruncObj (K := K) (q := q) m₁ n w₁ ⟶ dotTruncObj m₁ n w₂)
    (g : dotTruncObj m₁ n w₂ ⟶ dotTruncObj m₁ n w₃) :
    dotTruncWRMap l (f ≫ g) = dotTruncWRMap l f ≫ dotTruncWRMap l g :=
  (dotTruncWhiskerRight q n l).map_comp f g

theorem dotTruncWLMap_comp {q : K} {m₁ m₂ n : ℕ} (k : GlWeight m₁) {w₁ w₂ w₃ : GlWeight m₂}
    (f : dotTruncObj (K := K) (q := q) m₂ n w₁ ⟶ dotTruncObj m₂ n w₂)
    (g : dotTruncObj m₂ n w₂ ⟶ dotTruncObj m₂ n w₃) :
    dotTruncWLMap k (f ≫ g) = dotTruncWLMap k f ≫ dotTruncWLMap k g :=
  (dotTruncWhiskerLeft q n k).map_comp f g

@[simp] theorem dotTruncWRMap_eqToHom {q : K} {m₁ m₂ n : ℕ} (l : GlWeight m₂)
    {w₁ w₂ : GlWeight m₁} (h : dotTruncObj (K := K) (q := q) m₁ n w₁ = dotTruncObj m₁ n w₂) :
    dotTruncWRMap (K := K) (q := q) (n := n) l (eqToHom h) =
      eqToHom (congrArg (dotTruncObj (m₂ + m₁) n)
        (congrArg (glPrepend · l) (congrArg dotTruncWeight h))) := by
  cases h; exact dotTruncWRMap_id l w₁

@[simp] theorem dotTruncWLMap_eqToHom {q : K} {m₁ m₂ n : ℕ} (k : GlWeight m₁)
    {w₁ w₂ : GlWeight m₂} (h : dotTruncObj (K := K) (q := q) m₂ n w₁ = dotTruncObj m₂ n w₂) :
    dotTruncWLMap (K := K) (q := q) (n := n) k (eqToHom h) =
      eqToHom (congrArg (dotTruncObj (m₂ + m₁) n)
        (congrArg (glPrepend k) (congrArg dotTruncWeight h))) := by
  cases h; exact dotTruncWLMap_id k w₁

@[simp] theorem dotTruncHomCastGl_comp {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    {w₁ w₂ w₃ : GlWeight m₂}
    (f : dotTruncObj (K := K) (q := q) m₂ n w₁ ⟶ dotTruncObj m₂ n w₂)
    (g : dotTruncObj m₂ n w₂ ⟶ dotTruncObj m₂ n w₃) :
    dotTruncHomCastGl h (f ≫ g) = dotTruncHomCastGl h f ≫ dotTruncHomCastGl h g := by
  subst h; rfl

@[simp] theorem dotTruncHomCastGl_eqToHom {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    {w₁ w₂ : GlWeight m₂} (hw : dotTruncObj (K := K) (q := q) m₂ n w₁ = dotTruncObj m₂ n w₂) :
    dotTruncHomCastGl h (eqToHom hw) =
      eqToHom (congrArg (dotTruncObj m₁ n) (by subst h; exact congrArg dotTruncWeight hw)) := by
  subst h; cases hw; rfl

@[simp] theorem dotTruncHomCast_eqToHom_any {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂)
    {w₁ w₂ : Fin m₂ → ℕ}
    (hw : dotTruncObj (K := K) (q := q) m₂ n (natToGlWeight w₁) =
      dotTruncObj m₂ n (natToGlWeight w₂)) :
    dotTruncHomCast h (eqToHom hw) = eqToHom (by subst h; exact hw) := by
  subst h
  have hweq : w₁ = w₂ := funext fun j ↦ Int.ofNat.inj (congrFun (congrArg dotTruncWeight hw) j)
  subst hweq; rfl

theorem dotTruncHomCast_to_gl {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂) {w₁ w₂ : Fin m₂ → ℕ}
    (f : dotTruncObj (K := K) (q := q) m₂ n (natToGlWeight w₁) ⟶
      dotTruncObj m₂ n (natToGlWeight w₂)) :
    dotTruncHomCast h f =
      eqToHom (congrArg (dotTruncObj m₁ n) (by subst h; rfl)) ≫
        dotTruncHomCastGl h f ≫
        eqToHom (congrArg (dotTruncObj m₁ n) (by subst h; rfl)) := by
  subst h; simp [dotTruncHomCast, dotTruncHomCastGl]

private theorem eqToHom_conj_of_comm {C : Type*} [Category* C]
    {A A' B B' X Y : C} {f : A ⟶ B} {g : A' ⟶ B'}
    {p₀ : A = A'} {p₁ : B = B'} (h : f ≫ eqToHom p₁ = eqToHom p₀ ≫ g)
    (q₀ : X = A) (q₁ : B = Y) (r₀ : X = A') (r₁ : B' = Y) :
    eqToHom q₀ ≫ f ≫ eqToHom q₁ = eqToHom r₀ ≫ g ≫ eqToHom r₁ := by
  subst p₀; subst p₁; subst q₀; subst q₁; simp_all

/-- Left whiskering `X ◁ g` in `DotUqGlBullet`. -/
def dotBulletWhiskerLeft {q : K} {n : ℕ} (X : DotUqGlBullet K q n)
    {Y₁ Y₂ : DotUqGlBullet K q n} (g : Y₁ ⟶ Y₂) :
    dotBulletTensorObj X Y₁ ⟶ dotBulletTensorObj X Y₂ :=
  if h : Y₁.len = Y₂.len then
    have hlen : Y₁.len + X.len = Y₂.len + X.len := congrArg (· + X.len) h
    have hw : glPrepend (natToGlWeight X.weight)
        (natToGlWeight (fun i ↦ Y₂.weight (Fin.cast h i))) =
        natToGlWeight (fun i ↦ finPrepend X.weight Y₂.weight (Fin.cast hlen i)) := by
      ext j
      by_cases hj : j.val < X.len
      · rw [glPrepend_apply_lt _ _ _ hj]
        dsimp only [natToGlWeight]
        rw [finPrepend_apply_lt _ _ _ (by dsimp; omega)]; rfl
      · rw [glPrepend_apply_ge _ _ _ (by omega)]
        dsimp only [natToGlWeight]
        rw [finPrepend_apply_ge _ _ _ (by dsimp; omega)]; rfl
    DotBulletHom.ofEq hlen
      (eqToHom (congrArg (dotTruncObj (Y₁.len + X.len) n)
          (natToGlWeight_finPrepend X.weight Y₁.weight)) ≫
        dotTruncWLMap (natToGlWeight X.weight) (g.toTrunc h) ≫
        eqToHom (congrArg (dotTruncObj (Y₁.len + X.len) n) hw))
  else DotBulletHom.ofNe (by dsimp [dotBulletTensorObj]; omega)

/-- Right whiskering `f ▷ Y` in `DotUqGlBullet`. -/
def dotBulletWhiskerRight {q : K} {n : ℕ} {X₁ X₂ : DotUqGlBullet K q n}
    (f : X₁ ⟶ X₂) (Y : DotUqGlBullet K q n) :
    dotBulletTensorObj X₁ Y ⟶ dotBulletTensorObj X₂ Y :=
  if h : X₁.len = X₂.len then
    have hlen : Y.len + X₁.len = Y.len + X₂.len := congrArg (Y.len + ·) h
    have hw : glPrepend (natToGlWeight (fun i ↦ X₂.weight (Fin.cast h i)))
        (natToGlWeight Y.weight) =
        natToGlWeight (fun i ↦ finPrepend X₂.weight Y.weight (Fin.cast hlen i)) := by
      ext j
      by_cases hj : j.val < X₁.len
      · rw [glPrepend_apply_lt _ _ _ hj]
        dsimp only [natToGlWeight]
        rw [finPrepend_apply_lt _ _ _ (by dsimp; omega)]; rfl
      · rw [glPrepend_apply_ge _ _ _ (by omega)]
        dsimp only [natToGlWeight]
        rw [finPrepend_apply_ge _ _ _ (by dsimp; omega)]
        congr 2; ext; dsimp; omega
    DotBulletHom.ofEq hlen
      (eqToHom (congrArg (dotTruncObj (Y.len + X₁.len) n)
          (natToGlWeight_finPrepend X₁.weight Y.weight)) ≫
        dotTruncWRMap (natToGlWeight Y.weight) (f.toTrunc h) ≫
        eqToHom (congrArg (dotTruncObj (Y.len + X₁.len) n) hw))
  else DotBulletHom.ofNe (by dsimp [dotBulletTensorObj]; omega)

/-- Associator isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` in `DotUqGlBullet`. -/
def dotBulletAssociator {q : K} {n : ℕ} (X Y Z : DotUqGlBullet K q n) :
    dotBulletTensorObj (dotBulletTensorObj X Y) Z ≅
      dotBulletTensorObj X (dotBulletTensorObj Y Z) :=
  dotBulletCastIso (Nat.add_assoc Z.len Y.len X.len).symm
    (finPrepend_assoc_val X.weight Y.weight Z.weight)

theorem finPrepend_zero_left_val {m : ℕ} (k : Fin m → ℕ) (i : Fin (m + 0)) :
    finPrepend Fin.elim0 k i = k (Fin.cast rfl i) := rfl

/-- Left unitor isomorphism `𝟙_ ⊗ X ≅ X` in `DotUqGlBullet`. -/
def dotBulletLeftUnitor {q : K} {n : ℕ} (X : DotUqGlBullet K q n) :
    dotBulletTensorObj (dotBulletTensorUnit q n) X ≅ X :=
  dotBulletCastIso rfl (finPrepend_zero_left_val X.weight)

/-- Right unitor isomorphism `X ⊗ 𝟙_ ≅ X` in `DotUqGlBullet`. -/
def dotBulletRightUnitor {q : K} {n : ℕ} (X : DotUqGlBullet K q n) :
    dotBulletTensorObj X (dotBulletTensorUnit q n) ≅ X :=
  dotBulletCastIso (Nat.zero_add X.len) (finPrepend_zero_right_val X.weight)

private theorem dotBulletWhiskerRight_comp {q : K} {n : ℕ}
    {A₁ A₂ A₃ B : DotUqGlBullet K q n} (u : A₁ ⟶ A₂) (v : A₂ ⟶ A₃) :
    dotBulletWhiskerRight (u ≫ v) B =
      dotBulletWhiskerRight u B ≫ dotBulletWhiskerRight v B := by
  by_cases h13 : A₁.len = A₃.len
  · apply DotBulletHom.ext_of_eq (congrArg (B.len + ·) h13)
    by_cases h12 : A₁.len = A₂.len
    · have h23 : A₂.len = A₃.len := h12.symm.trans h13
      rw [dotBullet_comp_toTrunc (congrArg (B.len + ·) h12) (congrArg (B.len + ·) h23)]
      dsimp only [dotBulletWhiskerRight, dotBulletTensorObj]
      rw [dite_eq_left h13, dite_eq_left h12, dite_eq_left h23,
        DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
        dotBullet_comp_toTrunc h12 h23, dotTruncWRMap_comp]
      rcases A₁ with ⟨l1, w1, _⟩; rcases A₂ with ⟨l2, w2, _⟩; rcases A₃ with ⟨l3, w3, _⟩
      dsimp only at h12 h23 h13 ⊢; subst h12; subst h23
      simp only [dotTruncHomCast_rfl, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · rw [dotBullet_comp_toTrunc_of_ne (by dsimp [dotBulletTensorObj]; omega)
        (congrArg (B.len + ·) h13)]
      dsimp only [dotBulletWhiskerRight]
      rw [dite_eq_left h13, DotBulletHom.toTrunc_ofEq, dotBullet_comp_toTrunc_of_ne h12 h13,
        dotTruncWRMap_zero, Limits.zero_comp, Limits.comp_zero]
  · exact DotBulletHom.ext_of_ne (by dsimp [dotBulletTensorObj]; omega) _ _

private theorem dotBulletWhiskerLeft_comp {q : K} {n : ℕ}
    {A B₁ B₂ B₃ : DotUqGlBullet K q n} (u : B₁ ⟶ B₂) (v : B₂ ⟶ B₃) :
    dotBulletWhiskerLeft A (u ≫ v) =
      dotBulletWhiskerLeft A u ≫ dotBulletWhiskerLeft A v := by
  by_cases h13 : B₁.len = B₃.len
  · apply DotBulletHom.ext_of_eq (congrArg (· + A.len) h13)
    by_cases h12 : B₁.len = B₂.len
    · have h23 : B₂.len = B₃.len := h12.symm.trans h13
      rw [dotBullet_comp_toTrunc (congrArg (· + A.len) h12) (congrArg (· + A.len) h23)]
      dsimp only [dotBulletWhiskerLeft, dotBulletTensorObj]
      rw [dite_eq_left h13, dite_eq_left h12, dite_eq_left h23,
        DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
        dotBullet_comp_toTrunc h12 h23, dotTruncWLMap_comp]
      rcases B₁ with ⟨l1, w1, _⟩; rcases B₂ with ⟨l2, w2, _⟩; rcases B₃ with ⟨l3, w3, _⟩
      dsimp only at h12 h23 h13 ⊢; subst h12; subst h23
      simp only [dotTruncHomCast_rfl, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    · rw [dotBullet_comp_toTrunc_of_ne (by dsimp [dotBulletTensorObj]; omega)
        (congrArg (· + A.len) h13)]
      dsimp only [dotBulletWhiskerLeft]
      rw [dite_eq_left h13, DotBulletHom.toTrunc_ofEq, dotBullet_comp_toTrunc_of_ne h12 h13,
        dotTruncWLMap_zero, Limits.zero_comp, Limits.comp_zero]
  · exact DotBulletHom.ext_of_ne (by dsimp [dotBulletTensorObj]; omega) _ _

theorem dotBullet_assoc_natural {q : K} {n : ℕ}
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : DotUqGlBullet K q n}
    (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (h : Z₁ ⟶ Z₂) :
    (dotBulletWhiskerRight (dotBulletWhiskerRight f Y₁ ≫ dotBulletWhiskerLeft X₂ g) Z₁ ≫
        dotBulletWhiskerLeft (dotBulletTensorObj X₂ Y₂) h) ≫
      (dotBulletAssociator X₂ Y₂ Z₂).hom =
    (dotBulletAssociator X₁ Y₁ Z₁).hom ≫
      (dotBulletWhiskerRight f (dotBulletTensorObj Y₁ Z₁) ≫
        dotBulletWhiskerLeft X₂ (dotBulletWhiskerRight g Z₁ ≫ dotBulletWhiskerLeft Y₂ h)) := by
  have hL : ∀ {A₁ A₂ B C : DotUqGlBullet K q n} (u : A₁ ⟶ A₂),
      dotBulletWhiskerRight (dotBulletWhiskerRight u B) C ≫ (dotBulletAssociator A₂ B C).hom =
        (dotBulletAssociator A₁ B C).hom ≫ dotBulletWhiskerRight u (dotBulletTensorObj B C) := by
    intro A₁ A₂ B C u
    by_cases hu : A₁.len = A₂.len
    · rcases A₁ with ⟨la₁, wa₁, _⟩; rcases A₂ with ⟨la₂, wa₂, _⟩
      rcases B with ⟨lb, wb, _⟩; rcases C with ⟨lc, wc, _⟩
      dsimp only at hu; subst hu
      have hlen : lc + (lb + la₁) = lc + lb + la₁ := (Nat.add_assoc lc lb la₁).symm
      apply DotBulletHom.ext_of_eq hlen
      rw [dotBullet_comp_toTrunc_eq (by rfl) hlen, dotBullet_comp_toTrunc_eq hlen (by rfl)]
      dsimp only [dotBulletWhiskerRight, dotBulletAssociator, dotBulletCastIso, dotBulletTensorObj]
      let u0 : dotTruncObj (K := K) (q := q) la₁ n (natToGlWeight wa₁) ⟶
          dotTruncObj la₁ n (natToGlWeight wa₂) := u.toTrunc rfl
      rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl,
        DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
        DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq, dotTruncHomCast_rfl,
        dotTruncHomCast_eq_gl]
      on_goal 2 => exact natToGlWeight_finPrepend _ _
      on_goal 2 => exact (natToGlWeight_finPrepend _ _).symm
      -- Fold u.toTrunc rfl into local abbreviation u0 and normalize eqToHom/dotTruncHomCastGl
      change (eqToHom _ ≫ dotTruncWRMap (natToGlWeight wc)
          (eqToHom _ ≫ dotTruncWRMap (natToGlWeight wb) u0 ≫ eqToHom _) ≫ eqToHom _) ≫
          eqToHom _ =
        eqToHom _ ≫ eqToHom _ ≫ dotTruncHomCastGl hlen
          (dotTruncWRMap (natToGlWeight (finPrepend wb wc)) u0) ≫ eqToHom _
      simp only [dotTruncWRMap_comp, dotTruncWRMap_eqToHom, Category.assoc, eqToHom_trans]
      let idSpec : DotShiftSpec la₁ la₁ n :=
        { shift := 0, hshift := by omega, embed := id,
          embed_add := fun _ _ _ ↦ by simp, embed_sub := fun _ _ _ ↦ by simp,
          embed_pairing := fun _ _ ↦ by simp, embed_not_nBounded := fun _ h ↦ h }
      have h1 := dotShiftFunctor_comp_cast_eq (q := q) hlen
        (dotWhiskerRightSpec n (natToGlWeight wb))
        (dotWhiskerRightSpec n (natToGlWeight wc))
        idSpec
        (dotWhiskerRightSpec n (natToGlWeight (finPrepend wb wc)))
        (by simp [idSpec, dotWhiskerRightSpec])
        (fun k ↦ by
          dsimp only [idSpec, dotWhiskerRightSpec, id_eq]
          rw [natToGlWeight_finPrepend]; exact glPrepend_assoc_cast k _ _)
        u0
      have hid : (dotShiftFunctor (K := K) q idSpec).map u0 = u0 := by
        have h := dotShiftFunctor_id_cast_eq (q := q) rfl idSpec rfl (fun _ ↦ rfl) u0
        -- Reduce eqToHom rfl and dotTruncHomCastGl rfl to 𝟙 _ and u0 in h
        change (dotShiftFunctor (K := K) q idSpec).map u0 ≫ 𝟙 _ = 𝟙 _ ≫ u0 at h
        simpa only [Category.comp_id, Category.id_comp] using h
      rw [hid] at h1
      have h1' : dotTruncWRMap (natToGlWeight wc) (dotTruncWRMap (natToGlWeight wb) u0) ≫
            eqToHom (congrArg (dotTruncObj (lc + (lb + la₁)) n) (by
              rw [natToGlWeight_finPrepend]; exact glPrepend_assoc_cast _ _ _)) =
          eqToHom (congrArg (dotTruncObj (lc + (lb + la₁)) n) (by
              rw [natToGlWeight_finPrepend]; exact glPrepend_assoc_cast _ _ _)) ≫
            dotTruncHomCastGl hlen (dotTruncWRMap (natToGlWeight (finPrepend wb wc)) u0) := h1
      simp only [eqToHom_trans_assoc]
      exact eqToHom_conj_of_comm h1' _ _ _ _
    · exact DotBulletHom.ext_of_ne (by dsimp [dotBulletTensorObj]; omega) _ _
  have hM : ∀ {A B₁ B₂ C : DotUqGlBullet K q n} (v : B₁ ⟶ B₂),
      dotBulletWhiskerRight (dotBulletWhiskerLeft A v) C ≫ (dotBulletAssociator A B₂ C).hom =
        (dotBulletAssociator A B₁ C).hom ≫ dotBulletWhiskerLeft A (dotBulletWhiskerRight v C) := by
    intro A B₁ B₂ C v
    by_cases hv : B₁.len = B₂.len
    · rcases A with ⟨la, wa, _⟩; rcases B₁ with ⟨lb₁, wb₁, _⟩
      rcases B₂ with ⟨lb₂, wb₂, _⟩; rcases C with ⟨lc, wc, _⟩
      dsimp only at hv; subst hv
      have hlen : lc + (lb₁ + la) = lc + lb₁ + la := (Nat.add_assoc lc lb₁ la).symm
      apply DotBulletHom.ext_of_eq hlen
      rw [dotBullet_comp_toTrunc_eq (by rfl) hlen, dotBullet_comp_toTrunc_eq hlen (by rfl)]
      dsimp only [dotBulletWhiskerRight, dotBulletWhiskerLeft, dotBulletAssociator,
        dotBulletCastIso, dotBulletTensorObj]
      let v0 : dotTruncObj (K := K) (q := q) lb₁ n (natToGlWeight wb₁) ⟶
          dotTruncObj lb₁ n (natToGlWeight wb₂) := v.toTrunc rfl
      rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl,
        DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
        DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
        dotTruncHomCast_rfl, dotTruncHomCast_eq_gl]
      on_goal 2 => exact natToGlWeight_finPrepend _ _
      on_goal 2 => exact (natToGlWeight_finPrepend _ _).symm
      -- Fold v.toTrunc rfl into local abbreviation v0 and normalize eqToHom/dotTruncHomCastGl
      change (eqToHom _ ≫ dotTruncWRMap (natToGlWeight wc)
          (eqToHom _ ≫ dotTruncWLMap (natToGlWeight wa) v0 ≫ eqToHom _) ≫ eqToHom _) ≫
          eqToHom _ =
        eqToHom _ ≫ eqToHom _ ≫ dotTruncHomCastGl hlen
          (dotTruncWLMap (natToGlWeight wa)
            (eqToHom _ ≫ dotTruncWRMap (natToGlWeight wc) v0 ≫ eqToHom _)) ≫ eqToHom _
      simp only [dotTruncWRMap_comp, dotTruncWLMap_comp, dotTruncWRMap_eqToHom,
        dotTruncWLMap_eqToHom, dotTruncHomCastGl_comp, dotTruncHomCastGl_eqToHom,
        Category.assoc, eqToHom_trans]
      have h1 : dotTruncWRMap (natToGlWeight wc) (dotTruncWLMap (natToGlWeight wa) v0) ≫
            eqToHom (congrArg (dotTruncObj (lc + (lb₁ + la)) n)
              (glPrepend_assoc_cast (natToGlWeight wa) _ (natToGlWeight wc))) =
          eqToHom (congrArg (dotTruncObj (lc + (lb₁ + la)) n)
              (glPrepend_assoc_cast (natToGlWeight wa) _ (natToGlWeight wc))) ≫
            dotTruncHomCastGl hlen
              (dotTruncWLMap (natToGlWeight wa) (dotTruncWRMap (natToGlWeight wc) v0)) :=
        dotShiftFunctor_comp_cast_eq (q := q) hlen
          (dotWhiskerLeftSpec n (natToGlWeight wa))
          (dotWhiskerRightSpec n (natToGlWeight wc))
          (dotWhiskerRightSpec n (natToGlWeight wc))
          (dotWhiskerLeftSpec n (natToGlWeight wa))
          (by simp [dotWhiskerRightSpec, dotWhiskerLeftSpec])
          (fun k ↦ glPrepend_assoc_cast (natToGlWeight wa) k (natToGlWeight wc))
          v0
      simp only [eqToHom_trans_assoc]
      exact eqToHom_conj_of_comm h1 _ _ _ _
    · exact DotBulletHom.ext_of_ne (by dsimp [dotBulletTensorObj]; omega) _ _
  have hR : ∀ {A B C₁ C₂ : DotUqGlBullet K q n} (w : C₁ ⟶ C₂),
      dotBulletWhiskerLeft (dotBulletTensorObj A B) w ≫ (dotBulletAssociator A B C₂).hom =
        (dotBulletAssociator A B C₁).hom ≫ dotBulletWhiskerLeft A (dotBulletWhiskerLeft B w) := by
    intro A B C₁ C₂ w
    by_cases hw : C₁.len = C₂.len
    · rcases A with ⟨la, wa, _⟩; rcases B with ⟨lb, wb, _⟩
      rcases C₁ with ⟨lc₁, wc₁, _⟩; rcases C₂ with ⟨lc₂, wc₂, _⟩
      dsimp only at hw; subst hw
      have hlen : lc₁ + (lb + la) = lc₁ + lb + la := (Nat.add_assoc lc₁ lb la).symm
      apply DotBulletHom.ext_of_eq hlen
      rw [dotBullet_comp_toTrunc_eq (by rfl) hlen, dotBullet_comp_toTrunc_eq hlen (by rfl)]
      dsimp only [dotBulletWhiskerLeft, dotBulletAssociator, dotBulletCastIso, dotBulletTensorObj]
      let w0 : dotTruncObj (K := K) (q := q) lc₁ n (natToGlWeight wc₁) ⟶
          dotTruncObj lc₁ n (natToGlWeight wc₂) := w.toTrunc rfl
      rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl,
        DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
        DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq, dotTruncHomCast_rfl,
        dotTruncHomCast_eq_gl]
      on_goal 2 => exact natToGlWeight_finPrepend _ _
      on_goal 2 => exact (natToGlWeight_finPrepend _ _).symm
      -- Fold w.toTrunc rfl into local abbreviation w0 and normalize eqToHom/dotTruncHomCastGl
      change (eqToHom _ ≫ dotTruncWLMap (natToGlWeight (finPrepend wa wb)) w0 ≫ eqToHom _) ≫
          eqToHom _ =
        eqToHom _ ≫ eqToHom _ ≫ dotTruncHomCastGl hlen
          (dotTruncWLMap (natToGlWeight wa)
            (eqToHom _ ≫ dotTruncWLMap (natToGlWeight wb) w0 ≫ eqToHom _)) ≫ eqToHom _
      simp only [dotTruncWLMap_comp, dotTruncWLMap_eqToHom, dotTruncHomCastGl_comp,
        dotTruncHomCastGl_eqToHom, Category.assoc, eqToHom_trans]
      let idSpec : DotShiftSpec lc₁ lc₁ n :=
        { shift := 0, hshift := by omega, embed := id,
          embed_add := fun _ _ _ ↦ by simp, embed_sub := fun _ _ _ ↦ by simp,
          embed_pairing := fun _ _ ↦ by simp, embed_not_nBounded := fun _ h ↦ h }
      have h1 := dotShiftFunctor_comp_cast_eq (q := q) hlen
        idSpec
        (dotWhiskerLeftSpec n (natToGlWeight (finPrepend wa wb)))
        (dotWhiskerLeftSpec n (natToGlWeight wb))
        (dotWhiskerLeftSpec n (natToGlWeight wa))
        (by dsimp [idSpec, dotWhiskerLeftSpec]; omega)
        (fun k ↦ by
          dsimp only [idSpec, dotWhiskerLeftSpec, id_eq]
          rw [natToGlWeight_finPrepend]; exact glPrepend_assoc_cast _ _ k)
        w0
      have hid : (dotShiftFunctor (K := K) q idSpec).map w0 = w0 := by
        have h := dotShiftFunctor_id_cast_eq (q := q) rfl idSpec rfl (fun _ ↦ rfl) w0
        -- Reduce eqToHom rfl and dotTruncHomCastGl rfl to 𝟙 _ and w0 in h
        change (dotShiftFunctor (K := K) q idSpec).map w0 ≫ 𝟙 _ = 𝟙 _ ≫ w0 at h
        simpa only [Category.comp_id, Category.id_comp] using h
      rw [hid] at h1
      have h1' : dotTruncWLMap (natToGlWeight (finPrepend wa wb)) w0 ≫
            eqToHom (congrArg (dotTruncObj (lc₁ + (lb + la)) n) (by
              rw [natToGlWeight_finPrepend]; exact glPrepend_assoc_cast _ _ _)) =
          eqToHom (congrArg (dotTruncObj (lc₁ + (lb + la)) n) (by
              rw [natToGlWeight_finPrepend]; exact glPrepend_assoc_cast _ _ _)) ≫
            dotTruncHomCastGl hlen
              (dotTruncWLMap (natToGlWeight wa) (dotTruncWLMap (natToGlWeight wb) w0)) := h1
      simp only [eqToHom_trans_assoc]
      exact eqToHom_conj_of_comm h1' _ _ _ _
    · exact DotBulletHom.ext_of_ne (by dsimp [dotBulletTensorObj]; omega) _ _
  rw [dotBulletWhiskerRight_comp, dotBulletWhiskerLeft_comp, Category.assoc, Category.assoc,
    hR h, ← Category.assoc _ (dotBulletAssociator _ _ _).hom,
    hM g, ← Category.assoc (dotBulletWhiskerRight _ _),
    ← Category.assoc (dotBulletWhiskerRight _ _), hL f]
  simp only [Category.assoc]

private theorem dotBullet_whisker_interchange {q : K} {n : ℕ}
    {A₁ A₂ B₁ B₂ : DotUqGlBullet K q n} (u : A₁ ⟶ A₂) (v : B₁ ⟶ B₂) :
    dotBulletWhiskerRight u B₁ ≫ dotBulletWhiskerLeft A₂ v =
      dotBulletWhiskerLeft A₁ v ≫ dotBulletWhiskerRight u B₂ := by
  by_cases hu : A₁.len = A₂.len <;> by_cases hv : B₁.len = B₂.len
  · rcases A₁ with ⟨la₁, wa₁, _⟩; rcases A₂ with ⟨la₂, wa₂, _⟩
    rcases B₁ with ⟨lb₁, wb₁, _⟩; rcases B₂ with ⟨lb₂, wb₂, _⟩
    dsimp only at hu hv; subst hu; subst hv
    apply DotBulletHom.ext_of_eq (h := (rfl : lb₁ + la₁ = lb₁ + la₁))
    rw [dotBullet_comp_toTrunc_eq (by rfl) (by rfl),
      dotBullet_comp_toTrunc_eq (by rfl) (by rfl)]
    dsimp only [dotBulletWhiskerRight, dotBulletWhiskerLeft, dotBulletTensorObj]
    rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl,
      DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
      DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
      dotTruncHomCast_rfl, dotTruncHomCast_rfl]
    let u0 : dotTruncObj (K := K) (q := q) la₁ n (natToGlWeight wa₁) ⟶
        dotTruncObj la₁ n (natToGlWeight wa₂) := u.toTrunc rfl
    let v0 : dotTruncObj (K := K) (q := q) lb₁ n (natToGlWeight wb₁) ⟶
        dotTruncObj lb₁ n (natToGlWeight wb₂) := v.toTrunc rfl
    -- Fold u.toTrunc rfl, v.toTrunc rfl into local abbreviations u0, v0
    change (eqToHom _ ≫ dotTruncWRMap (natToGlWeight wb₁) u0 ≫ eqToHom _) ≫
        (eqToHom _ ≫ dotTruncWLMap (natToGlWeight wa₂) v0 ≫ eqToHom _) =
      (eqToHom _ ≫ dotTruncWLMap (natToGlWeight wa₁) v0 ≫ eqToHom _) ≫
        (eqToHom _ ≫ dotTruncWRMap (natToGlWeight wb₂) u0 ≫ eqToHom _)
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hi : dotTruncWRMap (natToGlWeight wb₁) u0 ≫ dotTruncWLMap (natToGlWeight wa₂) v0 =
        dotTruncWLMap (natToGlWeight wa₁) v0 ≫ dotTruncWRMap (natToGlWeight wb₂) u0 :=
      dotTruncWhisker_interchange u0 v0
    rw [← Category.assoc _ _ (eqToHom _), hi, Category.assoc]
  · by_cases hlen : B₁.len + A₁.len = B₂.len + A₂.len
    · omega
    · exact DotBulletHom.ext_of_ne hlen _ _
  · by_cases hlen : B₁.len + A₁.len = B₂.len + A₂.len
    · omega
    · exact DotBulletHom.ext_of_ne hlen _ _
  · by_cases hlen : B₁.len + A₁.len = B₂.len + A₂.len
    · apply DotBulletHom.ext_of_eq hlen
      rw [dotBullet_comp_toTrunc_of_ne (by dsimp [dotBulletTensorObj]; omega) hlen,
        dotBullet_comp_toTrunc_of_ne (by dsimp [dotBulletTensorObj]; omega) hlen]
    · exact DotBulletHom.ext_of_ne hlen _ _

/-- The monoidal category structure on $\dot{U}^n(\mathfrak{gl}_\bullet)$ (`arXiv:1210.6437v4`,
§6.1), given by concatenation on objects and horizontal juxtaposition on morphisms. -/
instance instMonoidalCategoryDotUqGlBullet (q : K) (n : ℕ) :
    MonoidalCategory (DotUqGlBullet K q n) where
  tensorObj := dotBulletTensorObj
  whiskerLeft := dotBulletWhiskerLeft
  whiskerRight := dotBulletWhiskerRight
  tensorHom f g := dotBulletWhiskerRight f _ ≫ dotBulletWhiskerLeft _ g
  tensorUnit := dotBulletTensorUnit q n
  associator := dotBulletAssociator
  leftUnitor := dotBulletLeftUnitor
  rightUnitor := dotBulletRightUnitor
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    apply DotBulletHom.ext_of_eq rfl
    rw [dotBullet_comp_toTrunc rfl rfl, dotBullet_id_toTrunc]
    dsimp only [dotBulletWhiskerRight, dotBulletWhiskerLeft, dotBulletTensorObj]
    rw [dite_eq_left rfl, dite_eq_left rfl, DotBulletHom.toTrunc_ofEq,
      DotBulletHom.toTrunc_ofEq, dotBullet_id_toTrunc, dotBullet_id_toTrunc,
      dotTruncWRMap_id, dotTruncWLMap_id]
    simp only [dotTruncHomCast_rfl, Category.id_comp, eqToHom_trans, eqToHom_refl]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    rw [dotBulletWhiskerRight_comp, dotBulletWhiskerLeft_comp, Category.assoc,
      ← Category.assoc (dotBulletWhiskerLeft Y₁ f₂), ← dotBullet_whisker_interchange g₁ f₂]
    simp only [Category.assoc]
  whiskerLeft_id X Y := by
    apply DotBulletHom.ext_of_eq rfl
    dsimp only [dotBulletWhiskerLeft, dotBulletTensorObj]
    rw [dite_eq_left rfl, DotBulletHom.toTrunc_ofEq, dotBullet_id_toTrunc,
      dotBullet_id_toTrunc, dotTruncWLMap_id]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
  id_whiskerRight X Y := by
    apply DotBulletHom.ext_of_eq rfl
    dsimp only [dotBulletWhiskerRight, dotBulletTensorObj]
    rw [dite_eq_left rfl, DotBulletHom.toTrunc_ofEq, dotBullet_id_toTrunc,
      dotBullet_id_toTrunc, dotTruncWRMap_id]
    simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
  associator_naturality f g h := dotBullet_assoc_natural f g h
  leftUnitor_naturality {X Y} f := by
    by_cases h : X.len = Y.len
    · rcases X with ⟨lx, wx, _⟩; rcases Y with ⟨ly, wy, _⟩
      dsimp only at h; subst h
      apply DotBulletHom.ext_of_eq (h := (rfl : lx + 0 = lx))
      rw [dotBullet_comp_toTrunc_eq (by rfl) (by rfl),
        dotBullet_comp_toTrunc_eq (by rfl) (by rfl)]
      dsimp only [dotBulletWhiskerLeft, dotBulletLeftUnitor, dotBulletCastIso,
        dotBulletTensorUnit, dotBulletTensorObj]
      rw [dite_eq_left rfl, DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
        DotBulletHom.toTrunc_ofEq, dotTruncHomCast_rfl, dotTruncHomCast_rfl]
      let f0 : dotTruncObj (K := K) (q := q) lx n (natToGlWeight wx) ⟶
          dotTruncObj lx n (natToGlWeight wy) := f.toTrunc rfl
      -- Fold f.toTrunc rfl into local abbreviation f0 and normalize eqToHom terms
      change (eqToHom _ ≫ dotTruncWLMap (natToGlWeight (Fin.elim0 : Fin 0 → ℕ)) f0 ≫ eqToHom _) ≫
          eqToHom _ = eqToHom _ ≫ f0
      simp only [Category.assoc, eqToHom_trans]
      have h1 : dotTruncWLMap (natToGlWeight (Fin.elim0 : Fin 0 → ℕ)) f0 ≫
            eqToHom (congrArg (dotTruncObj lx n) rfl) =
          eqToHom (congrArg (dotTruncObj lx n) rfl) ≫ f0 :=
        dotShiftFunctor_id_cast_eq (q := q) rfl
          (dotWhiskerLeftSpec n (natToGlWeight (Fin.elim0 : Fin 0 → ℕ))) rfl (fun _ ↦ rfl) f0
      -- Reduce eqToHom rfl to 𝟙 _ in goal and h1
      change 𝟙 _ ≫ dotTruncWLMap (natToGlWeight (Fin.elim0 : Fin 0 → ℕ)) f0 ≫ 𝟙 _ = 𝟙 _ ≫ f0
      -- Reduce eqToHom rfl to 𝟙 _ in h1
      change dotTruncWLMap (natToGlWeight (Fin.elim0 : Fin 0 → ℕ)) f0 ≫ 𝟙 _ = 𝟙 _ ≫ f0 at h1
      simpa only [Category.id_comp, Category.comp_id] using h1
    · exact DotBulletHom.ext_of_ne h _ _
  rightUnitor_naturality {X Y} f := by
    by_cases h : X.len = Y.len
    · rcases X with ⟨lx, wx, _⟩; rcases Y with ⟨ly, wy, _⟩
      dsimp only at h; subst h
      apply DotBulletHom.ext_of_eq (Nat.zero_add lx)
      rw [dotBullet_comp_toTrunc_eq]
      on_goal 2 => rfl
      on_goal 2 => exact Nat.zero_add lx
      rw [dotBullet_comp_toTrunc_eq]
      on_goal 2 => exact Nat.zero_add lx
      on_goal 2 => rfl
      dsimp only [dotBulletWhiskerRight, dotBulletRightUnitor, dotBulletCastIso,
        dotBulletTensorUnit, dotBulletTensorObj]
      rw [dite_eq_left rfl, DotBulletHom.toTrunc_ofEq, DotBulletHom.toTrunc_ofEq,
        DotBulletHom.toTrunc_ofEq, dotTruncHomCast_rfl]
      let f0 : dotTruncObj (K := K) (q := q) lx n (natToGlWeight wx) ⟶
          dotTruncObj lx n (natToGlWeight wy) := f.toTrunc rfl
      -- Fold f.toTrunc rfl into local abbreviation f0 and normalize eqToHom terms
      change (eqToHom _ ≫ dotTruncWRMap (natToGlWeight (Fin.elim0 : Fin 0 → ℕ)) f0 ≫ eqToHom _) ≫
          eqToHom _ = eqToHom _ ≫ dotTruncHomCast (Nat.zero_add lx) f0
      have h1 : dotTruncWRMap (natToGlWeight (Fin.elim0 : Fin 0 → ℕ)) f0 ≫
            eqToHom (congrArg (dotTruncObj (0 + lx) n) (by
              ext j; rw [glPrepend_apply_lt _ _ j (by omega)]; rfl)) =
          eqToHom (congrArg (dotTruncObj (0 + lx) n) (by
              ext j; rw [glPrepend_apply_lt _ _ j (by omega)]; rfl)) ≫
            dotTruncHomCastGl (Nat.zero_add lx) f0 :=
        dotShiftFunctor_id_cast_eq (q := q) (Nat.zero_add lx)
          (dotWhiskerRightSpec n (natToGlWeight (Fin.elim0 : Fin 0 → ℕ))) rfl
          (fun k ↦ by
            ext j; dsimp only [dotWhiskerRightSpec]
            rw [glPrepend_apply_lt _ _ j (by omega)]; rfl) f0
      rw [dotTruncHomCast_to_gl]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      exact eqToHom_conj_of_comm h1 _ _ _ _
    · exact DotBulletHom.ext_of_ne (by dsimp [dotBulletTensorObj]; omega) _ _
  pentagon W X Y Z := by
    have hlen : Z.len + (Y.len + (X.len + W.len)) = Z.len + Y.len + X.len + W.len := by omega
    apply DotBulletHom.ext_of_eq hlen
    rw [dotBullet_comp_toTrunc_eq, dotBullet_comp_toTrunc_eq, dotBullet_comp_toTrunc_eq]
    any_goals (dsimp only [dotBulletTensorObj]; omega)
    dsimp only [dotBulletWhiskerRight, dotBulletWhiskerLeft, dotBulletAssociator, dotBulletCastIso,
      dotBulletTensorObj]
    rw [dite_eq_left (Nat.add_assoc Y.len X.len W.len).symm,
      dite_eq_left (Nat.add_assoc Z.len Y.len X.len).symm]
    simp only [DotBulletHom.toTrunc_ofEq, dotTruncWRMap_eqToHom, dotTruncWLMap_eqToHom,
      dotTruncHomCast_eqToHom_any, eqToHom_trans]
  triangle X Y := by
    have hlen : Y.len + (0 + X.len) = Y.len + X.len := by omega
    apply DotBulletHom.ext_of_eq hlen
    rw [dotBullet_comp_toTrunc_eq]
    any_goals (dsimp only [dotBulletTensorObj, dotBulletTensorUnit]; omega)
    dsimp only [dotBulletWhiskerRight, dotBulletWhiskerLeft, dotBulletAssociator,
      dotBulletLeftUnitor, dotBulletRightUnitor, dotBulletCastIso, dotBulletTensorUnit,
      dotBulletTensorObj]
    rw [dite_eq_left (Nat.zero_add X.len), dite_eq_left (Nat.add_zero Y.len)]
    simp only [DotBulletHom.toTrunc_ofEq, dotTruncWRMap_eqToHom, dotTruncWLMap_eqToHom,
      dotTruncHomCast_eqToHom_any, eqToHom_trans]

theorem dotBullet_tensorObj_len {q : K} {n : ℕ} (X Y : DotUqGlBullet K q n) :
    (X ⊗ Y).len = Y.len + X.len := rfl

theorem dotBullet_tensorObj_weight {q : K} {n : ℕ} (X Y : DotUqGlBullet K q n) :
    (X ⊗ Y).weight = finPrepend X.weight Y.weight := rfl

theorem dotBullet_tensorUnit_len {q : K} {n : ℕ} :
    (𝟙_ (DotUqGlBullet K q n)).len = 0 := rfl

theorem dotBullet_associator_hom_toTrunc {q : K} {n : ℕ} (X Y Z : DotUqGlBullet K q n) :
    (α_ X Y Z).hom.toTrunc (Nat.add_assoc Z.len Y.len X.len).symm =
      eqToHom (congrArg (fun w ↦ dotTruncObj (K := K) (q := q)
          (Z.len + (Y.len + X.len)) n (natToGlWeight w))
        (funext (finPrepend_assoc_val X.weight Y.weight Z.weight))) :=
  DotBulletHom.toTrunc_ofEq _ _

theorem dotBullet_leftUnitor_hom_toTrunc {q : K} {n : ℕ} (X : DotUqGlBullet K q n) :
    (λ_ X).hom.toTrunc (Nat.add_zero X.len) = 𝟙 _ := by
  -- Unfold MonoidalCategory.leftUnitor to dotBulletLeftUnitor
  change (dotBulletLeftUnitor X).hom.toTrunc (Nat.add_zero X.len) = 𝟙 _
  dsimp only [dotBulletLeftUnitor, dotBulletCastIso]
  rw [DotBulletHom.toTrunc_ofEq]
  exact eqToHom_refl _ _

theorem dotBullet_rightUnitor_hom_toTrunc {q : K} {n : ℕ} (X : DotUqGlBullet K q n) :
    (ρ_ X).hom.toTrunc (Nat.zero_add X.len) =
      eqToHom (congrArg (fun w ↦ dotTruncObj (K := K) (q := q) (0 + X.len) n (natToGlWeight w))
        (funext (finPrepend_zero_right_val X.weight))) :=
  DotBulletHom.toTrunc_ofEq _ _

theorem dotBullet_whiskerLeft_toTrunc {q : K} {n : ℕ} (X : DotUqGlBullet K q n)
    {Y₁ Y₂ : DotUqGlBullet K q n} (h : Y₁.len = Y₂.len) (g : Y₁ ⟶ Y₂) :
    (X ◁ g).toTrunc (show (X ⊗ Y₁).len = (X ⊗ Y₂).len from congrArg (· + X.len) h) =
      eqToHom (congrArg (dotTruncObj (Y₁.len + X.len) n)
          (natToGlWeight_finPrepend X.weight Y₁.weight)) ≫
        dotTruncWLMap (natToGlWeight X.weight) (g.toTrunc h) ≫
        eqToHom (congrArg (dotTruncObj (Y₁.len + X.len) n) (by
          ext j
          by_cases hj : j.val < X.len
          · rw [glPrepend_apply_lt _ _ _ hj]
            dsimp only [natToGlWeight]
            rw [dotBullet_tensorObj_weight, finPrepend_apply_lt _ _ _ (by dsimp; omega)]; rfl
          · rw [glPrepend_apply_ge _ _ _ (by omega)]
            dsimp only [natToGlWeight]
            rw [dotBullet_tensorObj_weight, finPrepend_apply_ge _ _ _ (by dsimp; omega)]
            rfl)) := by
  -- Unfold MonoidalCategory.whiskerLeft to dotBulletWhiskerLeft
  change (dotBulletWhiskerLeft X g).toTrunc (congrArg (· + X.len) h) = _
  dsimp only [dotBulletWhiskerLeft]
  rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq]

theorem dotBullet_whiskerRight_toTrunc {q : K} {n : ℕ} {X₁ X₂ : DotUqGlBullet K q n}
    (h : X₁.len = X₂.len) (f : X₁ ⟶ X₂) (Y : DotUqGlBullet K q n) :
    (f ▷ Y).toTrunc (show (X₁ ⊗ Y).len = (X₂ ⊗ Y).len from congrArg (Y.len + ·) h) =
      eqToHom (congrArg (dotTruncObj (Y.len + X₁.len) n)
          (natToGlWeight_finPrepend X₁.weight Y.weight)) ≫
        dotTruncWRMap (natToGlWeight Y.weight) (f.toTrunc h) ≫
        eqToHom (congrArg (dotTruncObj (Y.len + X₁.len) n) (by
          ext j
          by_cases hj : j.val < X₁.len
          · rw [glPrepend_apply_lt _ _ _ hj]
            dsimp only [natToGlWeight]
            rw [dotBullet_tensorObj_weight, finPrepend_apply_lt _ _ _ (by dsimp; omega)]; rfl
          · rw [glPrepend_apply_ge _ _ _ (by omega)]
            dsimp only [natToGlWeight]
            rw [dotBullet_tensorObj_weight, finPrepend_apply_ge _ _ _ (by dsimp; omega)]
            congr 2; ext; dsimp; omega)) := by
  -- Unfold MonoidalCategory.whiskerRight to dotBulletWhiskerRight
  change (dotBulletWhiskerRight f Y).toTrunc (congrArg (Y.len + ·) h) = _
  dsimp only [dotBulletWhiskerRight]
  rw [dite_eq_left h, DotBulletHom.toTrunc_ofEq]

end DotUqGlBulletCat

end Papers.arxiv_1210_6437
