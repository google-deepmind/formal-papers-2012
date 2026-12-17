/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHowe
public import Papers.arxiv_1210_6437.ZeroAdjoin
public import Papers.arxiv_1210_6437.FreeLinearQuiver

import Mathlib.Tactic.Abel

/-!
# The Ladder Category $\mathrm{Lad}_m^n$ and Functor to $\dot{U}^n(\mathfrak{gl}_m)$

Formalizes the definitions and forward functor of §5.1 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

1. **`DotUqGlNBounded K q m n`**: the full subcategory of `DotUqGlTrunc K q m n` on $n$-bounded
   weights (`IsNBounded n`).
2. **`LadderCat K m n` ($\mathrm{Lad}_m^n$)**: Definition 5.1.1, the free $K$-linear category
   `FreeLinear K (Paths (LadderVertex m n))` on the quiver of rungs, with the single-rung ladders
   `LadderCat.ladderF i r X Y` and `LadderCat.ladderE i r X Y : X ⟶ Y`, defined for all pairs of
   objects and zero unless the labels of `X` and `Y` differ by the rung.
3. **`LadderRel K q m n`**: the ladder relations (5.1)–(5.5) as pairs of ladders, the quotient
   `LadderQuot K q m n`, and the induced $K$-linear functor
   `ladderQuotToDotNBounded : LadderQuot K q m n ⥤ DotUqGlNBounded K q m n`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. The full subcategory `DotUqGlNBounded` of $n$-bounded weights -/

section DotNBounded

/-- Composition through a weight that is not $n$-bounded vanishes in `DotUqGlTrunc`. -/
theorem toDotSubQuot_comp_eq_zero_of_not_isNBounded {K : Type u} [Field K] {q : K}
    {m n : ℕ} {k l k' : GlWeight m} (hmid : ¬ IsNBounded n l)
    (f : DotUqGl.obj k ⟶ (DotUqGl.obj l : DotUqGl K q m))
    (g : DotUqGl.obj l ⟶ (DotUqGl.obj k' : DotUqGl K q m)) :
    (toDotSubQuot K q m (IsNBounded n)).map f ≫
      (toDotSubQuot K q m (IsNBounded n)).map g = 0 := by
  rw [dotSubQuot_hom_eq_zero_of_not_right hmid ((toDotSubQuot K q m (IsNBounded n)).map f),
    Limits.zero_comp]

variable (K : Type u) [Field K] (q : K) (m n : ℕ)

/-- Object property selecting $n$-bounded weights in `DotUqGlTrunc K q m n`. -/
@[expose] def isNBoundedObjProp : ObjectProperty (DotUqGlTrunc K q m n) :=
  fun X ↦ IsNBounded n (dotTruncWeight X)

/-- The full subcategory of $\dot{U}^n(\mathfrak{gl}_m)$ on $n$-bounded weights
(`arXiv:1210.6437v4`, §5.1–§5.2). -/
abbrev DotUqGlNBounded : Type := (isNBoundedObjProp K q m n).FullSubcategory

/-- Full and faithful inclusion `DotUqGlNBounded K q m n ⥤ DotUqGlTrunc K q m n`. -/
abbrev dotNBoundedIncl : DotUqGlNBounded K q m n ⥤ DotUqGlTrunc K q m n :=
  (isNBoundedObjProp K q m n).ι

namespace DotUqGlNBounded

variable {K q m n}

/-- Object of `DotUqGlNBounded K q m n` for an $n$-bounded weight `k`. -/
@[expose] def ofWeight (k : GlWeight m) (hk : IsNBounded n k) : DotUqGlNBounded K q m n :=
  ⟨(toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj k), hk⟩

/-- The weight of an object of `DotUqGlNBounded K q m n`. -/
abbrev weight (X : DotUqGlNBounded K q m n) : GlWeight m := dotTruncWeight X.obj

/-- The weight of an object of `DotUqGlNBounded K q m n` is $n$-bounded. -/
theorem isNBounded_weight (X : DotUqGlNBounded K q m n) : IsNBounded n X.weight := X.property

@[simp]
theorem weight_ofWeight (k : GlWeight m) (hk : IsNBounded n k) :
    (ofWeight k hk : DotUqGlNBounded K q m n).weight = k := rfl

/-- Every object of `DotUqGlNBounded K q m n` is the object of its weight. -/
@[simp]
theorem ofWeight_weight (X : DotUqGlNBounded K q m n) :
    ofWeight X.weight X.isNBounded_weight = X := by
  rfl

/-- To prove a property of all objects of `DotUqGlNBounded K q m n` it suffices to prove it for
the objects `ofWeight k hk` of $n$-bounded weights. -/
@[elab_as_elim]
protected theorem ind {motive : DotUqGlNBounded K q m n → Prop}
    (ofWeight : ∀ (k : GlWeight m) (hk : IsNBounded n k), motive (ofWeight k hk))
    (X : DotUqGlNBounded K q m n) : motive X :=
  X.ofWeight_weight ▸ ofWeight X.weight X.isNBounded_weight

/-- The morphism of `DotUqGlNBounded K q m n` between $n$-bounded weights that is the image of a
morphism of $\dot{U}(\mathfrak{gl}_m)$. -/
@[expose] def ofHom {k l : GlWeight m} (f : (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l)
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (ofWeight k hk : DotUqGlNBounded K q m n) ⟶ ofWeight l hl :=
  ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map f)

section

variable {k l : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l)

@[simp]
theorem ofHom_zero : ofHom (0 : (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l) hk hl = 0 :=
  ObjectProperty.hom_ext _ (by exact Functor.map_zero (toDotSubQuot K q m (IsNBounded n)) _ _)

theorem ofHom_add (f g : (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l) :
    ofHom (f + g) hk hl = ofHom f hk hl + ofHom g hk hl :=
  ObjectProperty.hom_ext _ (by exact Functor.map_add (toDotSubQuot K q m (IsNBounded n)))

theorem ofHom_smul (c : K) (f : (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l) :
    ofHom (c • f) hk hl = c • ofHom f hk hl :=
  ObjectProperty.hom_ext _ (by exact Functor.map_smul (toDotSubQuot K q m (IsNBounded n)) _ _)

theorem ofHom_sum {ι : Type*} (s : Finset ι)
    (f : ι → ((DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj l)) :
    ofHom (∑ t ∈ s, f t) hk hl = ∑ t ∈ s, ofHom (f t) hk hl := by
  apply (dotNBoundedIncl K q m n).map_injective
  rw [Functor.map_sum]
  exact Functor.map_sum (toDotSubQuot K q m (IsNBounded n)) f s

theorem ofHom_id : ofHom (𝟙 (DotUqGl.obj k : DotUqGl K q m)) hk hk = 𝟙 _ :=
  ObjectProperty.hom_ext _
    (by exact CategoryTheory.Functor.map_id (toDotSubQuot K q m (IsNBounded n)) _)

theorem ofHom_comp {w : GlWeight m} (hw : IsNBounded n w)
    (f : (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj w) (g : DotUqGl.obj w ⟶ DotUqGl.obj l) :
    ofHom f hk hw ≫ ofHom g hw hl = ofHom (f ≫ g) hk hl :=
  ObjectProperty.hom_ext _
    (by exact (Functor.map_comp (toDotSubQuot K q m (IsNBounded n)) f g).symm)

/-- A morphism of $\dot{U}(\mathfrak{gl}_m)$ factoring through a weight that is not $n$-bounded
vanishes in `DotUqGlNBounded K q m n`. -/
theorem ofHom_comp_eq_zero {w : GlWeight m} (hw : ¬ IsNBounded n w)
    (f : (DotUqGl.obj k : DotUqGl K q m) ⟶ DotUqGl.obj w) (g : DotUqGl.obj w ⟶ DotUqGl.obj l) :
    ofHom (f ≫ g) hk hl = 0 :=
  ObjectProperty.hom_ext _ (by
    exact ((toDotSubQuot K q m (IsNBounded n)).map_comp f g).trans
      (toDotSubQuot_comp_eq_zero_of_not_isNBounded hw f g))

theorem ofHom_surjective (f : (ofWeight k hk : DotUqGlNBounded K q m n) ⟶ ofWeight l hl) :
    ∃ g, ofHom g hk hl = f := by
  obtain ⟨g, hg⟩ := (toDotSubQuot K q m (IsNBounded n)).map_surjective f.hom
  exact ⟨g, ObjectProperty.hom_ext _ hg⟩

end

/-- The divided power $E_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$
between $n$-bounded weights, which is zero unless $\underline{l} = \underline{k} + r\alpha_i$. -/
@[expose] def divE (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (ofWeight k hk : DotUqGlNBounded K q m n) ⟶ ofWeight l hl :=
  ofHom (DotUqGl.divE i r k l) hk hl

/-- The divided power $F_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$
between $n$-bounded weights, which is zero unless $\underline{l} = \underline{k} - r\alpha_i$. -/
@[expose] def divF (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (ofWeight k hk : DotUqGlNBounded K q m n) ⟶ ofWeight l hl :=
  ofHom (DotUqGl.divF i r k l) hk hl

end DotUqGlNBounded

end DotNBounded

/-! ### 3. The Ladder Category $\mathrm{Lad}_m^n$ and Proposition 5.1.2 (`prop:LaddertoU`) -/

section LadderCatSection

/-- Vertex of the $n$-bounded ladder quiver (`arXiv:1210.6437v4`, Def. 5.1.1): an $n$-bounded
weight $\underline{k} \in \{0, \ldots, n\}^m$. -/
@[ext]
structure LadderVertex (m n : ℕ) where
  /-- Underlying $n$-bounded $\mathfrak{gl}_m$-weight. -/ weight : GlWeight m
  isNBounded : IsNBounded n weight

/-- Elementary single-rung ladders in $\mathrm{Lad}_m^n$ (`arXiv:1210.6437v4`, §5.1):
- `rungF` sends $(k_i, k_{i+1}) \mapsto (k_i + r, k_{i+1} - r)$ (corresponding to $E_i^{(r)}$);
- `rungE` sends $(k_i, k_{i+1}) \mapsto (k_i - r, k_{i+1} + r)$ (corresponding to $F_i^{(r)}$). -/
inductive LadderArrow (m n : ℕ) : LadderVertex m n → LadderVertex m n → Type
  | rungF (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
      LadderArrow m n ⟨k, hk⟩ ⟨k + r • simpleRoot i, hl⟩
  | rungE (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
      LadderArrow m n ⟨k, hk⟩ ⟨k - r • simpleRoot i, hl⟩

instance instQuiverLadderVertex (m n : ℕ) : Quiver (LadderVertex m n) where
  Hom X Y := LadderArrow m n X Y

/-- The ladder category $\mathrm{Lad}_m^n$ before imposing relations (`arXiv:1210.6437v4`,
Def. 5.1.1): the free $K$-linear category on the quiver of single-rung ladders. -/
abbrev LadderCat (K : Type u) (m n : ℕ) : Type :=
  FreeLinear K (Paths (LadderVertex m n))

theorem isNBounded_of_eq {m n : ℕ} {k l : GlWeight m} (h : k = l) (hl : IsNBounded n l) :
    IsNBounded n k := h.symm ▸ hl

/-- The images in a category `D` of the generators of `LadderCat K m n`: an object for each
object and morphisms `mapF i r X Y`, `mapE i r X Y : obj X ⟶ obj Y` for all pairs of objects.
Only the values at pairs of objects whose labels differ by the rung are used. -/
structure LadderGeneratorData (K : Type u) [Field K] (m n : ℕ) (D : Type*) [Category* D] where
  /-- Target object assigned to each object. -/
  obj : LadderCat K m n → D
  /-- Target morphism assigned to the rung `ladderF i r X Y`. -/
  mapF : ∀ (_ : Fin (m - 1)) (_ : ℕ) (X Y : LadderCat K m n), obj X ⟶ obj Y
  /-- Target morphism assigned to the rung `ladderE i r X Y`. -/
  mapE : ∀ (_ : Fin (m - 1)) (_ : ℕ) (X Y : LadderCat K m n), obj X ⟶ obj Y

namespace LadderCat

variable {K : Type u} {m n : ℕ}

/-- Object $\underline{k}$ of `LadderCat K m n`. -/
@[expose] def ofWeight (k : GlWeight m) (hk : IsNBounded n k) : LadderCat K m n :=
  FreeLinearQuiver.of K ⟨k, hk⟩

/-- The labels $\underline{k}$ of an object of `LadderCat K m n`. -/
abbrev weight (X : LadderCat K m n) : GlWeight m :=
  (FreeLinearQuiver.vertex X).weight

theorem isNBounded (X : LadderCat K m n) : IsNBounded n X.weight :=
  (FreeLinearQuiver.vertex X).isNBounded

@[simp]
theorem weight_ofWeight (k : GlWeight m) (hk : IsNBounded n k) :
    (ofWeight k hk : LadderCat K m n).weight = k := rfl

/-- Objects of `LadderCat K m n` with the same labels are equal. -/
theorem ext_weight {X Y : LadderCat K m n} (h : X.weight = Y.weight) : X = Y :=
  FreeLinear.ext (LadderVertex.ext h)

/-- `A.IsAt w` says that `A` is the object with labels `w`, if there is one: it is the equation
`A.weight = w` when `w` is $n$-bounded, and no condition otherwise.

This is how the middle of a two-rung ladder is named in the relations `LadderRel`. The labels
`w` of the middle are forced by the bottom labels and the first rung. When `w` has a label
outside $\{0, \ldots, n\}$ there is no such ladder, and the term is zero: the first rung into any
object `A` vanishes, because the labels of `A` are not `w`. -/
def IsAt (A : LadderCat K m n) (w : GlWeight m) : Prop := IsNBounded n w → A.weight = w

theorem IsAt.of_eq {A : LadderCat K m n} {w : GlWeight m} (h : A.weight = w) : A.IsAt w :=
  fun _ ↦ h

theorem isAt_ofWeight (k : GlWeight m) (hk : IsNBounded n k) :
    (ofWeight k hk : LadderCat K m n).IsAt k := fun _ ↦ rfl

theorem IsAt.weight_eq {A : LadderCat K m n} {w : GlWeight m} (hA : A.IsAt w)
    (hw : IsNBounded n w) : A.weight = w := hA hw

theorem IsAt.eq_ofWeight {A : LadderCat K m n} {w : GlWeight m} (hA : A.IsAt w)
    (hw : IsNBounded n w) : A = ofWeight w hw := ext_weight (hA hw)

theorem IsAt.not_isNBounded {A : LadderCat K m n} {w : GlWeight m} (hA : A.IsAt w)
    (h : A.weight ≠ w) : ¬ IsNBounded n w := fun hw ↦ h (hA hw)

/-- An object at the weight `w`: the object with labels `w` when `w` is $n$-bounded, and `X`
otherwise. -/
def atWeight (X : LadderCat K m n) (w : GlWeight m) : LadderCat K m n :=
  if hw : IsNBounded n w then ofWeight w hw else X

theorem isAt_atWeight (X : LadderCat K m n) (w : GlWeight m) : (X.atWeight w).IsAt w := by
  intro hw
  simp only [atWeight, hw, ↓reduceDIte, weight_ofWeight]

variable [Field K]

/-- The single-rung ladder `X ⟶ Y` with a rung labelled $r$ from upright $i+1$ to upright $i$
(`arXiv:1210.6437v4`, §5.1), which is zero unless the labels satisfy
$\underline{l} = \underline{k} + r\alpha_i$. It corresponds to
$E_i^{(r)} \mathbf{1}_{\underline{k}}$. -/
def ladderF (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n) : X ⟶ Y :=
  if h : Y.weight = X.weight + r • simpleRoot i then
    FreeLinearQuiver.ofArrow K (V := LadderVertex m n) (LadderArrow.rungF i r X.weight X.isNBounded
      (isNBounded_of_eq h.symm Y.isNBounded)) ≫ eqToHom (ext_weight h.symm)
  else 0

/-- The single-rung ladder `X ⟶ Y` with a rung labelled $r$ from upright $i$ to upright $i+1$
(`arXiv:1210.6437v4`, §5.1), which is zero unless the labels satisfy
$\underline{l} = \underline{k} - r\alpha_i$. It corresponds to
$F_i^{(r)} \mathbf{1}_{\underline{k}}$. -/
def ladderE (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n) : X ⟶ Y :=
  if h : Y.weight = X.weight - r • simpleRoot i then
    FreeLinearQuiver.ofArrow K (V := LadderVertex m n) (LadderArrow.rungE i r X.weight X.isNBounded
      (isNBounded_of_eq h.symm Y.isNBounded)) ≫ eqToHom (ext_weight h.symm)
  else 0

theorem ladderF_eq_zero (i : Fin (m - 1)) (r : ℕ) {X Y : LadderCat K m n}
    (h : Y.weight ≠ X.weight + r • simpleRoot i) : ladderF i r X Y = 0 := by
  unfold ladderF
  split_ifs with h'
  exacts [absurd h' h, rfl]

theorem ladderE_eq_zero (i : Fin (m - 1)) (r : ℕ) {X Y : LadderCat K m n}
    (h : Y.weight ≠ X.weight - r • simpleRoot i) : ladderE i r X Y = 0 := by
  unfold ladderE
  split_ifs with h'
  exacts [absurd h' h, rfl]

/-- The rung into the object whose labels differ by the rung is the morphism of the corresponding
generating arrow. -/
theorem ladderF_ofWeight (i : Fin (m - 1)) (r : ℕ) (X : LadderCat K m n)
    (hl : IsNBounded n (X.weight + r • simpleRoot i)) :
    ladderF i r X (ofWeight _ hl) =
      FreeLinearQuiver.ofArrow K (V := LadderVertex m n)
        (LadderArrow.rungF i r X.weight X.isNBounded hl) := by
  unfold ladderF
  split_ifs with h'
  · exact Category.comp_id _
  · exact absurd rfl h'

/-- The rung into the object whose labels differ by the rung is the morphism of the corresponding
generating arrow. -/
theorem ladderE_ofWeight (i : Fin (m - 1)) (r : ℕ) (X : LadderCat K m n)
    (hl : IsNBounded n (X.weight - r • simpleRoot i)) :
    ladderE i r X (ofWeight _ hl) =
      FreeLinearQuiver.ofArrow K (V := LadderVertex m n)
        (LadderArrow.rungE i r X.weight X.isNBounded hl) := by
  unfold ladderE
  split_ifs with h'
  · exact Category.comp_id _
  · exact absurd rfl h'

/-- Morphisms of `LadderCat K m n` are generated, under composition and $K$-linear combinations,
by the single-rung ladders `ladderF` and `ladderE`. -/
theorem hom_induction {P : ∀ {X Y : LadderCat K m n}, (X ⟶ Y) → Prop}
    (zero : ∀ {X Y}, P (0 : X ⟶ Y))
    (add : ∀ {X Y} {f g : X ⟶ Y}, P f → P g → P (f + g))
    (smul : ∀ {X Y} (c : K) {f : X ⟶ Y}, P f → P (c • f))
    (id : ∀ X, P (𝟙 X))
    (comp_ladderF : ∀ {X} (i : Fin (m - 1)) (r : ℕ) (A B : LadderCat K m n) (f : X ⟶ A),
      P f → P (f ≫ ladderF i r A B))
    (comp_ladderE : ∀ {X} (i : Fin (m - 1)) (r : ℕ) (A B : LadderCat K m n) (f : X ⟶ A),
      P f → P (f ≫ ladderE i r A B))
    {X Y : LadderCat K m n} (f : X ⟶ Y) : P f := by
  induction f using FreeLinearQuiver.hom_induction with
  | zero => exact zero
  | add hf hg => exact add hf hg
  | smul c hf => exact smul c hf
  | id X => exact id X
  | comp_ofArrow f a hf =>
    cases a with
    | rungF i r k hk hl =>
      exact Eq.subst (motive := fun g ↦ P (f ≫ g)) (ladderF_ofWeight i r (ofWeight k hk) hl)
        (comp_ladderF i r _ _ f hf)
    | rungE i r k hk hl =>
      exact Eq.subst (motive := fun g ↦ P (f ≫ g)) (ladderE_ofWeight i r (ofWeight k hk) hl)
        (comp_ladderE i r _ _ f hf)

/-- A family of morphisms `τ X : F.obj X ⟶ G.obj X` between two $K$-linear functors out of
`LadderCat K m n` is natural as soon as it is natural with respect to the single-rung ladders. -/
theorem naturality_of_generators {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    {F G : LadderCat K m n ⥤ D} [F.Additive] [F.Linear K] [G.Additive] [G.Linear K]
    (τ : ∀ X, F.obj X ⟶ G.obj X)
    (hF : ∀ (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n),
      F.map (ladderF i r X Y) ≫ τ Y = τ X ≫ G.map (ladderF i r X Y))
    (hE : ∀ (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n),
      F.map (ladderE i r X Y) ≫ τ Y = τ X ≫ G.map (ladderE i r X Y))
    {X Y : LadderCat K m n} (f : X ⟶ Y) : F.map f ≫ τ Y = τ X ≫ G.map f := by
  induction f using hom_induction with
  | zero => rw [F.map_zero, G.map_zero, Limits.zero_comp, Limits.comp_zero]
  | add hf hg => rw [F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  | smul c hf => rw [F.map_smul, G.map_smul, Linear.smul_comp, Linear.comp_smul, hf]
  | id X => rw [F.map_id, G.map_id, Category.id_comp, Category.comp_id]
  | comp_ladderF i r A B f hf =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hF, ← Category.assoc, hf,
      Category.assoc]
  | comp_ladderE i r A B f hf =>
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, hE, ← Category.assoc, hf,
      Category.assoc]

end LadderCat

namespace LadderGeneratorData

variable {K : Type u} [Field K] {m n : ℕ} {D : Type*} [Category* D]
  (data : LadderGeneratorData K m n D)

/-- Action of `LadderGeneratorData` on a single generating arrow. -/
def mapArrow {X Y : LadderVertex m n} (a : X ⟶ Y) :
    data.obj (FreeLinearQuiver.of K X) ⟶ data.obj (FreeLinearQuiver.of K Y) :=
  match X, Y, a with
  | _, _, .rungF i r k hk hl => data.mapF i r (.ofWeight k hk) (.ofWeight _ hl)
  | _, _, .rungE i r k hk hl => data.mapE i r (.ofWeight k hk) (.ofWeight _ hl)

variable [Preadditive D] [Linear K D]

/-- The $K$-linear functor `LadderCat K m n ⥤ D` determined by its values on the single-rung
ladders. -/
@[expose] def functor : LadderCat K m n ⥤ D :=
  FreeLinearQuiver.lift K
    { obj := fun X ↦ data.obj (FreeLinearQuiver.of K X), map := data.mapArrow }

@[simp]
theorem functor_obj (X : LadderCat K m n) : data.functor.obj X = data.obj X := rfl

instance functor_additive : data.functor.Additive :=
  inferInstanceAs (FreeLinearQuiver.lift K _).Additive

instance functor_linear : data.functor.Linear K :=
  inferInstanceAs ((FreeLinearQuiver.lift K _).Linear K)

/-- The functor sends a rung between objects whose labels differ by the rung to its assigned
image. -/
theorem functor_map_ladderF (i : Fin (m - 1)) (r : ℕ) {X Y : LadderCat K m n}
    (h : Y.weight = X.weight + r • simpleRoot i) :
    data.functor.map (LadderCat.ladderF i r X Y) = data.mapF i r X Y := by
  have hl : IsNBounded n (X.weight + r • simpleRoot i) := h ▸ Y.isNBounded
  obtain rfl : Y = .ofWeight _ hl := LadderCat.ext_weight h
  rw [LadderCat.ladderF_ofWeight]
  exact FreeLinearQuiver.lift_map_ofArrow _ _

/-- The functor sends a rung between objects whose labels differ by the rung to its assigned
image. -/
theorem functor_map_ladderE (i : Fin (m - 1)) (r : ℕ) {X Y : LadderCat K m n}
    (h : Y.weight = X.weight - r • simpleRoot i) :
    data.functor.map (LadderCat.ladderE i r X Y) = data.mapE i r X Y := by
  have hl : IsNBounded n (X.weight - r • simpleRoot i) := h ▸ Y.isNBounded
  obtain rfl : Y = .ofWeight _ hl := LadderCat.ext_weight h
  rw [LadderCat.ladderE_ofWeight]
  exact FreeLinearQuiver.lift_map_ofArrow _ _

/-- If the assigned images vanish between objects whose labels do not differ by the rung, the
functor sends every rung `ladderF i r X Y` to its assigned image. -/
theorem functor_map_ladderF_of_eq_zero (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n)
    (h0 : Y.weight ≠ X.weight + r • simpleRoot i → data.mapF i r X Y = 0) :
    data.functor.map (LadderCat.ladderF i r X Y) = data.mapF i r X Y := by
  by_cases h : Y.weight = X.weight + r • simpleRoot i
  · exact data.functor_map_ladderF i r h
  · rw [LadderCat.ladderF_eq_zero i r h, Functor.map_zero]
    exact (h0 h).symm

/-- If the assigned images vanish between objects whose labels do not differ by the rung, the
functor sends every rung `ladderE i r X Y` to its assigned image. -/
theorem functor_map_ladderE_of_eq_zero (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n)
    (h0 : Y.weight ≠ X.weight - r • simpleRoot i → data.mapE i r X Y = 0) :
    data.functor.map (LadderCat.ladderE i r X Y) = data.mapE i r X Y := by
  by_cases h : Y.weight = X.weight - r • simpleRoot i
  · exact data.functor_map_ladderE i r h
  · rw [LadderCat.ladderE_eq_zero i r h, Functor.map_zero]
    exact (h0 h).symm

end LadderGeneratorData

open LadderCat in
/-- The ladder relations of Proposition 5.1.2 (`prop:LaddertoU`) of `arXiv:1210.6437v4`:
Eqs. (5.1) to (5.5) with the mirror reflections of (5.3) and (5.5), the isotopy of rungs
between distant pairs of uprights, and the normalisation that a rung labelled $0$ is absent.
Each constructor `LadderRel K q m n f g` is a relation `f = g` between ladders `X ⟶ Y`.

The objects in the middle of a ladder with several rungs are named, with their labels given by a
hypothesis `A.IsAt w`. A ladder one of whose middle labels would lie outside $\{0, \ldots, n\}$ is
zero: see `LadderCat.IsAt`.

In `DotRel` and `SpiderRel` the middle of a composite is a free label `l` with an equation
`l = w`. Here that is not possible: the objects of `LadderCat K m n` are the $n$-bounded weights,
so when `w` is not $n$-bounded no object satisfies `A.weight = w`, while the relation is still
imposed, with the corresponding term zero. The hypothesis `A.IsAt w` is the equation `A.weight = w`
made vacuous in exactly that case. -/
inductive LadderRel (K : Type u) [Field K] (q : K) (m n : ℕ) :
    ∀ ⦃X Y : LadderCat K m n⦄, (X ⟶ Y) → (X ⟶ Y) → Prop
  /-- A rung labelled $0$ pointing left is absent. -/
  | zero_F (i : Fin (m - 1)) (X : LadderCat K m n) : LadderRel K q m n (ladderF i 0 X X) (𝟙 X)
  /-- A rung labelled $0$ pointing right is absent. -/
  | zero_E (i : Fin (m - 1)) (X : LadderCat K m n) : LadderRel K q m n (ladderE i 0 X X) (𝟙 X)
  /-- Eq. (5.4) (`eq:EF=FE`): a rung $s$ to the right followed by a rung $r$ to the left between
  uprights labelled $k$, $l$ is $\sum_t \begin{bmatrix} k - l + r - s \\ t \end{bmatrix}_q$ times
  a rung $r - t$ to the left followed by a rung $s - t$ to the right. -/
  | switch (i : Fin (m - 1)) (r s : ℕ) {X A Y : LadderCat K m n} (B : ℕ → LadderCat K m n)
      (hA : A.IsAt (X.weight - s • simpleRoot i))
      (hB : ∀ t, (B t).IsAt (X.weight + (r - t) • simpleRoot i))
      (hY : Y.weight = X.weight - s • simpleRoot i + r • simpleRoot i) :
      LadderRel K q m n (ladderE i s X A ≫ ladderF i r A Y)
        (∑ t ∈ Finset.range (min r s + 1),
          qBinom q (weightPairing X.weight i + (r : ℤ) - (s : ℤ)) t •
            (ladderF i (r - t) X (B t) ≫ ladderE i (s - t) (B t) Y))
  /-- Eqs. (5.1) and (5.2) (`eq:IHlad`, `eq:IHlad2`) for adjacent pairs of uprights, and isotopy
  for distant pairs: a rung to the right and a rung to the left between different pairs of
  uprights commute. -/
  | comm_EF {i j : Fin (m - 1)} (hij : i ≠ j) (r s : ℕ) {X A B Y : LadderCat K m n}
      (hA : A.IsAt (X.weight - s • simpleRoot j)) (hB : B.IsAt (X.weight + r • simpleRoot i))
      (hY : Y.weight = X.weight - s • simpleRoot j + r • simpleRoot i) :
      LadderRel K q m n (ladderE j s X A ≫ ladderF i r A Y) (ladderF i r X B ≫ ladderE j s B Y)
  /-- The mirror reflection of Eq. (5.5) (`eq:serre1`): the Serre relation for rungs labelled $1$
  to the left between two adjacent pairs of uprights. -/
  | serre_F {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val)
      {X A B C D Y : LadderCat K m n} (hA : A.IsAt (X.weight + simpleRoot i))
      (hB : B.IsAt (X.weight + simpleRoot i + simpleRoot j))
      (hC : C.IsAt (X.weight + simpleRoot j)) (hD : D.IsAt (X.weight + 2 • simpleRoot i))
      (hY : Y.weight = X.weight + simpleRoot i + simpleRoot j + simpleRoot i) :
      LadderRel K q m n (ladderF i 1 X A ≫ ladderF j 1 A B ≫ ladderF i 1 B Y)
        (ladderF j 1 X C ≫ ladderF i 2 C Y + ladderF i 2 X D ≫ ladderF j 1 D Y)
  /-- Eq. (5.5) (`eq:serre1`): the Serre relation for rungs labelled $1$ to the right between two
  adjacent pairs of uprights. -/
  | serre_E {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val)
      {X A B C D Y : LadderCat K m n} (hA : A.IsAt (X.weight - simpleRoot i))
      (hB : B.IsAt (X.weight - simpleRoot i - simpleRoot j))
      (hC : C.IsAt (X.weight - simpleRoot j)) (hD : D.IsAt (X.weight - 2 • simpleRoot i))
      (hY : Y.weight = X.weight - simpleRoot i - simpleRoot j - simpleRoot i) :
      LadderRel K q m n (ladderE i 1 X A ≫ ladderE j 1 A B ≫ ladderE i 1 B Y)
        (ladderE j 1 X C ≫ ladderE i 2 C Y + ladderE i 2 X D ≫ ladderE j 1 D Y)
  /-- Isotopy: rungs to the left between distant pairs of uprights commute. -/
  | comm_F {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ)
      {X A B Y : LadderCat K m n} (hA : A.IsAt (X.weight + s • simpleRoot j))
      (hB : B.IsAt (X.weight + r • simpleRoot i))
      (hY : Y.weight = X.weight + s • simpleRoot j + r • simpleRoot i) :
      LadderRel K q m n (ladderF j s X A ≫ ladderF i r A Y) (ladderF i r X B ≫ ladderF j s B Y)
  /-- Isotopy: rungs to the right between distant pairs of uprights commute. -/
  | comm_E {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ)
      {X A B Y : LadderCat K m n} (hA : A.IsAt (X.weight - s • simpleRoot j))
      (hB : B.IsAt (X.weight - r • simpleRoot i))
      (hY : Y.weight = X.weight - s • simpleRoot j - r • simpleRoot i) :
      LadderRel K q m n (ladderE j s X A ≫ ladderE i r A Y) (ladderE i r X B ≫ ladderE j s B Y)
  /-- The mirror reflection of Eq. (5.3) (`eq:EE`): rungs $r$ and $s$ to the left between the
  same uprights merge into $\begin{bmatrix} r + s \\ r \end{bmatrix}_q$ times a rung $r + s$. -/
  | div_F (i : Fin (m - 1)) (r s : ℕ) {X A Y : LadderCat K m n}
      (hA : A.IsAt (X.weight + r • simpleRoot i))
      (hY : Y.weight = X.weight + r • simpleRoot i + s • simpleRoot i) :
      LadderRel K q m n (ladderF i r X A ≫ ladderF i s A Y)
        (qBinom q ((r + s : ℕ) : ℤ) r • ladderF i (r + s) X Y)
  /-- Eq. (5.3) (`eq:EE`): rungs $r$ and $s$ to the right between the same uprights merge into
  $\begin{bmatrix} r + s \\ r \end{bmatrix}_q$ times a rung $r + s$. -/
  | div_E (i : Fin (m - 1)) (r s : ℕ) {X A Y : LadderCat K m n}
      (hA : A.IsAt (X.weight - r • simpleRoot i))
      (hY : Y.weight = X.weight - r • simpleRoot i - s • simpleRoot i) :
      LadderRel K q m n (ladderE i r X A ≫ ladderE i s A Y)
        (qBinom q ((r + s : ℕ) : ℤ) r • ladderE i (r + s) X Y)

/-- The quotient of $\mathrm{Lad}_m^n$ by the ladder relations `LadderRel K q m n`
(`arXiv:1210.6437v4`, Proposition 5.1.2). -/
abbrev LadderQuot (K : Type u) [Field K] (q : K) (m n : ℕ) : Type :=
  LinearRelQuot (LadderRel K q m n)

/-- The quotient functor from $\mathrm{Lad}_m^n$ to its quotient by the ladder relations. -/
abbrev toLadderQuot (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderCat K m n ⥤ LadderQuot K q m n :=
  toLinearRelQuot (LadderRel K q m n)

/-- The functor $\mathrm{Lad}_m^n \to \dot{U}^n(\mathfrak{gl}_m)$ (`arXiv:1210.6437v4`, §5.1),
sending a rung to the left to $E_i^{(r)} \mathbf{1}_{\underline{k}}$ and a rung to the right to
$F_i^{(r)} \mathbf{1}_{\underline{k}}$. -/
@[expose] def ladderToDotNBounded (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderCat K m n ⥤ DotUqGlNBounded K q m n :=
  LadderGeneratorData.functor
    { obj := fun X ↦ DotUqGlNBounded.ofWeight X.weight X.isNBounded
      mapF := fun i r X Y ↦ DotUqGlNBounded.divE i r X.weight Y.weight X.isNBounded Y.isNBounded
      mapE := fun i r X Y ↦ DotUqGlNBounded.divF i r X.weight Y.weight X.isNBounded Y.isNBounded }

instance ladderToDotNBounded_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToDotNBounded K q m n).Additive := LadderGeneratorData.functor_additive _
instance ladderToDotNBounded_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToDotNBounded K q m n).Linear K := LadderGeneratorData.functor_linear _

section Forward

variable {K : Type u} [Field K] {q : K} {m n : ℕ}

theorem ladderToDotNBounded_map_ladderF (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n) :
    (ladderToDotNBounded K q m n).map (LadderCat.ladderF i r X Y) =
      DotUqGlNBounded.divE i r X.weight Y.weight X.isNBounded Y.isNBounded :=
  LadderGeneratorData.functor_map_ladderF_of_eq_zero _ i r X Y fun h ↦
    (congrArg (DotUqGlNBounded.ofHom · X.isNBounded Y.isNBounded)
      (DotUqGl.divE_eq_zero i r h)).trans (DotUqGlNBounded.ofHom_zero _ _)

theorem ladderToDotNBounded_map_ladderE (i : Fin (m - 1)) (r : ℕ) (X Y : LadderCat K m n) :
    (ladderToDotNBounded K q m n).map (LadderCat.ladderE i r X Y) =
      DotUqGlNBounded.divF i r X.weight Y.weight X.isNBounded Y.isNBounded :=
  LadderGeneratorData.functor_map_ladderE_of_eq_zero _ i r X Y fun h ↦
    (congrArg (DotUqGlNBounded.ofHom · X.isNBounded Y.isNBounded)
      (DotUqGl.divF_eq_zero i r h)).trans (DotUqGlNBounded.ofHom_zero _ _)

open DotUqGlNBounded in
/-- The image of a two-rung ladder through an object at `w` is the image of the composite
through `w` in $\dot{U}(\mathfrak{gl}_m)$. -/
private theorem ladderToDotNBounded_map_comp {X A Y : LadderCat K m n} {w : GlWeight m}
    (hA : A.IsAt w) {f : X ⟶ A} {g : A ⟶ Y}
    (φ : ∀ a : GlWeight m, (DotUqGl.obj X.weight : DotUqGl K q m) ⟶ DotUqGl.obj a)
    (ψ : ∀ a : GlWeight m, (DotUqGl.obj a : DotUqGl K q m) ⟶ DotUqGl.obj Y.weight)
    (hf : (ladderToDotNBounded K q m n).map f = ofHom (φ A.weight) X.isNBounded A.isNBounded)
    (hg : A.weight = w →
      (ladderToDotNBounded K q m n).map g = ofHom (ψ A.weight) A.isNBounded Y.isNBounded)
    (hφ : ∀ a, a ≠ w → φ a = 0) :
    (ladderToDotNBounded K q m n).map (f ≫ g) =
      ofHom (φ w ≫ ψ w) X.isNBounded Y.isNBounded := by
  by_cases hw : A.weight = w
  · subst hw
    rw [Functor.map_comp, hf, hg rfl]
    exact ofHom_comp _ _ _ _ _
  · have hf0 : (ladderToDotNBounded K q m n).map f = 0 :=
      hf.trans ((congrArg (ofHom · X.isNBounded A.isNBounded) (hφ _ hw)).trans (ofHom_zero _ _))
    rw [Functor.map_comp, hf0, Limits.zero_comp]
    exact (ofHom_comp_eq_zero _ _ (hA.not_isNBounded hw) _ _).symm

open DotUqGlNBounded LadderCat in
/-- The functor $\mathrm{Lad}_m^n \to \dot{U}^n(\mathfrak{gl}_m)$ respects the ladder relations
(`arXiv:1210.6437v4`, Proposition 5.1.2). -/
theorem ladderToDotNBounded_map_eq {X Y : LadderCat K m n} {f g : X ⟶ Y}
    (h : LadderRel K q m n f g) :
    (ladderToDotNBounded K q m n).map f = (ladderToDotNBounded K q m n).map g := by
  cases h with
  | zero_F i X =>
    rw [ladderToDotNBounded_map_ladderF, CategoryTheory.Functor.map_id, divE, DotUqGl.divE_zero]
    exact ofHom_id _
  | zero_E i X =>
    rw [ladderToDotNBounded_map_ladderE, CategoryTheory.Functor.map_id, divF, DotUqGl.divF_zero]
    exact ofHom_id _
  | switch i r s B hA hB hY =>
    rw [ladderToDotNBounded_map_comp hA
        (fun a ↦ DotUqGl.divF i s X.weight a) (fun a ↦ DotUqGl.divE i r a Y.weight)
        (ladderToDotNBounded_map_ladderE i s X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderF i r _ Y)
        (fun a ha ↦ DotUqGl.divF_eq_zero i s ha),
      DotUqGl.divF_comp_divE i r s Y.weight rfl, ofHom_sum, Functor.map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [ofHom_smul, Functor.map_smul, ladderToDotNBounded_map_comp (hB t)
        (fun a ↦ DotUqGl.divE i (r - t) X.weight a) (fun a ↦ DotUqGl.divF i (s - t) a Y.weight)
        (ladderToDotNBounded_map_ladderF i (r - t) X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderE i (s - t) _ Y)
        (fun a ha ↦ DotUqGl.divE_eq_zero i (r - t) ha)]
    rfl
  | @comm_EF i j hij r s _ A B _ hA hB hY =>
    rw [ladderToDotNBounded_map_comp hA
        (fun a ↦ DotUqGl.divF j s X.weight a) (fun a ↦ DotUqGl.divE i r a Y.weight)
        (ladderToDotNBounded_map_ladderE j s X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderF i r _ Y)
        (fun a ha ↦ DotUqGl.divF_eq_zero j s ha),
      ladderToDotNBounded_map_comp hB
        (fun a ↦ DotUqGl.divE i r X.weight a) (fun a ↦ DotUqGl.divF j s a Y.weight)
        (ladderToDotNBounded_map_ladderF i r X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderE j s _ Y)
        (fun a ha ↦ DotUqGl.divE_eq_zero i r ha),
      DotUqGl.divF_comp_divE_of_ne hij r s Y.weight rfl rfl]
  | @serre_F i j hadj _ A B C D _ hA hB hC hD hY =>
    rw [ladderToDotNBounded_map_comp hA
        (fun a ↦ DotUqGl.divE i 1 X.weight a)
        (fun a ↦ DotUqGl.divE j 1 a (a + simpleRoot j) ≫
          DotUqGl.divE i 1 (a + simpleRoot j) Y.weight)
        (ladderToDotNBounded_map_ladderF i 1 X _)
        (fun hw ↦ ladderToDotNBounded_map_comp (w := A.weight + simpleRoot j) (hw ▸ hB)
          (fun b ↦ DotUqGl.divE j 1 A.weight b) (fun b ↦ DotUqGl.divE i 1 b Y.weight)
          (ladderToDotNBounded_map_ladderF j 1 A _)
          (fun _ ↦ ladderToDotNBounded_map_ladderF i 1 _ Y)
          (fun b hb ↦ DotUqGl.divE_eq_zero j 1 (by rwa [one_nsmul])))
        (fun a ha ↦ DotUqGl.divE_eq_zero i 1 (by rwa [one_nsmul])),
      Functor.map_add,
      ladderToDotNBounded_map_comp hC
        (fun a ↦ DotUqGl.divE j 1 X.weight a) (fun a ↦ DotUqGl.divE i 2 a Y.weight)
        (ladderToDotNBounded_map_ladderF j 1 X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderF i 2 _ Y)
        (fun a ha ↦ DotUqGl.divE_eq_zero j 1 (by rwa [one_nsmul])),
      ladderToDotNBounded_map_comp hD
        (fun a ↦ DotUqGl.divE i 2 X.weight a) (fun a ↦ DotUqGl.divE j 1 a Y.weight)
        (ladderToDotNBounded_map_ladderF i 2 X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderF j 1 _ Y)
        (fun a ha ↦ DotUqGl.divE_eq_zero i 2 ha),
      DotUqGl.divE_serre hadj Y.weight rfl rfl rfl rfl]
    exact ofHom_add _ _ _ _
  | @serre_E i j hadj _ A B C D _ hA hB hC hD hY =>
    rw [ladderToDotNBounded_map_comp hA
        (fun a ↦ DotUqGl.divF i 1 X.weight a)
        (fun a ↦ DotUqGl.divF j 1 a (a - simpleRoot j) ≫
          DotUqGl.divF i 1 (a - simpleRoot j) Y.weight)
        (ladderToDotNBounded_map_ladderE i 1 X _)
        (fun hw ↦ ladderToDotNBounded_map_comp (w := A.weight - simpleRoot j) (hw ▸ hB)
          (fun b ↦ DotUqGl.divF j 1 A.weight b) (fun b ↦ DotUqGl.divF i 1 b Y.weight)
          (ladderToDotNBounded_map_ladderE j 1 A _)
          (fun _ ↦ ladderToDotNBounded_map_ladderE i 1 _ Y)
          (fun b hb ↦ DotUqGl.divF_eq_zero j 1 (by rwa [one_nsmul])))
        (fun a ha ↦ DotUqGl.divF_eq_zero i 1 (by rwa [one_nsmul])),
      Functor.map_add,
      ladderToDotNBounded_map_comp hC
        (fun a ↦ DotUqGl.divF j 1 X.weight a) (fun a ↦ DotUqGl.divF i 2 a Y.weight)
        (ladderToDotNBounded_map_ladderE j 1 X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderE i 2 _ Y)
        (fun a ha ↦ DotUqGl.divF_eq_zero j 1 (by rwa [one_nsmul])),
      ladderToDotNBounded_map_comp hD
        (fun a ↦ DotUqGl.divF i 2 X.weight a) (fun a ↦ DotUqGl.divF j 1 a Y.weight)
        (ladderToDotNBounded_map_ladderE i 2 X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderE j 1 _ Y)
        (fun a ha ↦ DotUqGl.divF_eq_zero i 2 ha),
      DotUqGl.divF_serre hadj Y.weight rfl rfl rfl rfl]
    exact ofHom_add _ _ _ _
  | @comm_F i j hfar r s _ A B _ hA hB hY =>
    rw [ladderToDotNBounded_map_comp hA
        (fun a ↦ DotUqGl.divE j s X.weight a) (fun a ↦ DotUqGl.divE i r a Y.weight)
        (ladderToDotNBounded_map_ladderF j s X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderF i r _ Y)
        (fun a ha ↦ DotUqGl.divE_eq_zero j s ha),
      ladderToDotNBounded_map_comp hB
        (fun a ↦ DotUqGl.divE i r X.weight a) (fun a ↦ DotUqGl.divE j s a Y.weight)
        (ladderToDotNBounded_map_ladderF i r X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderF j s _ Y)
        (fun a ha ↦ DotUqGl.divE_eq_zero i r ha),
      DotUqGl.divE_comp_divE_comm hfar r s Y.weight rfl rfl]
  | @comm_E i j hfar r s _ A B _ hA hB hY =>
    rw [ladderToDotNBounded_map_comp hA
        (fun a ↦ DotUqGl.divF j s X.weight a) (fun a ↦ DotUqGl.divF i r a Y.weight)
        (ladderToDotNBounded_map_ladderE j s X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderE i r _ Y)
        (fun a ha ↦ DotUqGl.divF_eq_zero j s ha),
      ladderToDotNBounded_map_comp hB
        (fun a ↦ DotUqGl.divF i r X.weight a) (fun a ↦ DotUqGl.divF j s a Y.weight)
        (ladderToDotNBounded_map_ladderE i r X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderE j s _ Y)
        (fun a ha ↦ DotUqGl.divF_eq_zero i r ha),
      DotUqGl.divF_comp_divF_comm hfar r s Y.weight rfl rfl]
  | div_F i r s hA hY =>
    rw [ladderToDotNBounded_map_comp hA
        (fun a ↦ DotUqGl.divE i r X.weight a) (fun a ↦ DotUqGl.divE i s a Y.weight)
        (ladderToDotNBounded_map_ladderF i r X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderF i s _ Y)
        (fun a ha ↦ DotUqGl.divE_eq_zero i r ha),
      DotUqGl.divE_comp_divE i r s Y.weight rfl, Functor.map_smul,
      ladderToDotNBounded_map_ladderF, divE, ofHom_smul]
    rfl
  | div_E i r s hA hY =>
    rw [ladderToDotNBounded_map_comp hA
        (fun a ↦ DotUqGl.divF i r X.weight a) (fun a ↦ DotUqGl.divF i s a Y.weight)
        (ladderToDotNBounded_map_ladderE i r X _)
        (fun _ ↦ ladderToDotNBounded_map_ladderE i s _ Y)
        (fun a ha ↦ DotUqGl.divF_eq_zero i r ha),
      DotUqGl.divF_comp_divF i r s Y.weight rfl, Functor.map_smul,
      ladderToDotNBounded_map_ladderE, divF, ofHom_smul]
    rfl

end Forward

/-- The functor from the quotient of $\mathrm{Lad}_m^n$ by the ladder relations to
$\dot{U}^n(\mathfrak{gl}_m)$ (`arXiv:1210.6437v4`, Proposition 5.1.2). -/
@[expose] def ladderQuotToDotNBounded (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderQuot K q m n ⥤ DotUqGlNBounded K q m n :=
  LinearRelQuot.lift (LadderRel K q m n) (ladderToDotNBounded K q m n)
    fun _ _ _ _ h ↦ ladderToDotNBounded_map_eq h

end LadderCatSection

end Papers.arxiv_1210_6437
