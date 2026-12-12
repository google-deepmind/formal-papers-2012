/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHowe
public import Papers.arxiv_1210_6437.ZeroAdjoin

import Mathlib.Tactic.Abel

/-!
# The Ladder Category $\mathrm{Lad}_m^n$ and Functor to $\dot{U}^n(\mathfrak{gl}_m)$

Formalizes the definitions and forward functor of §5.1 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

1. **`DotUqGlNBounded K q m n`**: the full subcategory of `DotUqGlTrunc K q m n` on $n$-bounded
   weights (`IsNBounded n`).
2. **`LadderCat K m n` ($\mathrm{Lad}_m^n$) & `LadderQuot K q m n`**: Definition 5.1.1, the
   ladder relations (5.1)–(5.5), and the induced $K$-linear functor
   `ladderQuotToDotNBounded : LadderQuot K q m n ⥤ DotUqGlNBounded K q m n`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. The full subcategory `DotUqGlNBounded` of $n$-bounded weights -/

section DotNBounded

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

/-- Raising morphism $E_i^{(r)} \mathbf{1}_{\underline{k}}$ in `DotUqGlNBounded K q m n`. -/
@[expose] def eDiv (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    (ofWeight k hk : DotUqGlNBounded K q m n) ⟶ ofWeight (k + r • simpleRoot i) hl :=
  ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.eDiv i r k))

/-- Lowering morphism $F_i^{(r)} \mathbf{1}_{\underline{k}}$ in `DotUqGlNBounded K q m n`. -/
@[expose] def fDiv (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    (ofWeight k hk : DotUqGlNBounded K q m n) ⟶ ofWeight (k - r • simpleRoot i) hl :=
  ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.fDiv i r k))

end DotUqGlNBounded

end DotNBounded

/-! ### 3. The Ladder Category $\mathrm{Lad}_m^n$ and Proposition 5.1.2 (`prop:LaddertoU`) -/

section LadderCatSection

/-- Vertex of the $n$-bounded ladder quiver (`arXiv:1210.6437v4`, Def. 5.1.1): an $n$-bounded
weight $\underline{k} \in \{0, \ldots, n\}^m$. -/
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

/-- Objects of the ladder category $\mathrm{Lad}_m^n$ (`arXiv:1210.6437v4`, Def. 5.1.1). -/
structure LadderCat (K : Type u) [Field K] (m n : ℕ) where
  /-- Underlying ladder quiver vertex. -/ vertex : LadderVertex m n

/-- Path composition bilinearly extended to `Finsupp` for `LadderCat`. -/
def ladderPathComp {K : Type u} [Field K] {m n : ℕ} {X Y Z : LadderVertex m n}
    (f : Quiver.Path X Y →₀ K) (g : Quiver.Path Y Z →₀ K) : Quiver.Path X Z →₀ K :=
  f.sum fun p a ↦ g.sum fun q b ↦ Finsupp.single (p.comp q) (a * b)

theorem ladderPathComp_single {K : Type u} [Field K] {m n : ℕ} {X Y Z : LadderVertex m n}
    (p : Quiver.Path X Y) (q : Quiver.Path Y Z) (a b : K) :
    ladderPathComp (Finsupp.single p a) (Finsupp.single q b) =
      Finsupp.single (p.comp q) (a * b) := by
  simp [ladderPathComp]

theorem ladderPathComp_add_left {K : Type u} [Field K] {m n : ℕ} {X Y Z : LadderVertex m n}
    (f₁ f₂ : Quiver.Path X Y →₀ K) (g : Quiver.Path Y Z →₀ K) :
    ladderPathComp (f₁ + f₂) g = ladderPathComp f₁ g + ladderPathComp f₂ g := by
  simp only [ladderPathComp]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, Finsupp.single_add])

theorem ladderPathComp_add_right {K : Type u} [Field K] {m n : ℕ} {X Y Z : LadderVertex m n}
    (f : Quiver.Path X Y →₀ K) (g₁ g₂ : Quiver.Path Y Z →₀ K) :
    ladderPathComp f (g₁ + g₂) = ladderPathComp f g₁ + ladderPathComp f g₂ := by
  simp only [ladderPathComp]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])

theorem ladderPathComp_smul_left {K : Type u} [Field K] {m n : ℕ} {X Y Z : LadderVertex m n}
    (c : K) (f : Quiver.Path X Y →₀ K) (g : Quiver.Path Y Z →₀ K) :
    ladderPathComp (c • f) g = c • ladderPathComp f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [ladderPathComp]
  | add _ _ h1 h2 =>
    rw [smul_add, ladderPathComp_add_left, ladderPathComp_add_left, smul_add, h1, h2]
  | single _ _ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [ladderPathComp]
    | add _ _ h1 h2 => rw [ladderPathComp_add_right, ladderPathComp_add_right, smul_add, h1, h2]
    | single _ _ =>
      rw [Finsupp.smul_single, smul_eq_mul, ladderPathComp_single, ladderPathComp_single,
        Finsupp.smul_single, smul_eq_mul, mul_assoc]

theorem ladderPathComp_smul_right {K : Type u} [Field K] {m n : ℕ}
    {X Y Z : LadderVertex m n} (f : Quiver.Path X Y →₀ K) (c : K) (g : Quiver.Path Y Z →₀ K) :
    ladderPathComp f (c • g) = c • ladderPathComp f g := by
  induction f using Finsupp.induction_linear with
  | zero => simp [ladderPathComp]
  | add _ _ h1 h2 => rw [ladderPathComp_add_left, ladderPathComp_add_left, smul_add, h1, h2]
  | single _ _ =>
    induction g using Finsupp.induction_linear with
    | zero => simp [ladderPathComp]
    | add _ _ h1 h2 =>
      rw [smul_add, ladderPathComp_add_right, ladderPathComp_add_right, smul_add, h1, h2]
    | single _ _ =>
      rw [Finsupp.smul_single, smul_eq_mul, ladderPathComp_single, ladderPathComp_single,
        Finsupp.smul_single, smul_eq_mul]; ring_nf

instance instCategoryLadderCat (K : Type u) [Field K] (m n : ℕ) :
    Category.{u} (LadderCat K m n) where
  Hom X Y := Quiver.Path X.vertex Y.vertex →₀ K
  id _ := Finsupp.single Quiver.Path.nil 1
  comp := ladderPathComp
  id_comp f := by
    induction f using Finsupp.induction_linear with
    | zero => simp [ladderPathComp]
    | add _ _ h1 h2 => rw [ladderPathComp_add_right, h1, h2]
    | single _ _ => rw [ladderPathComp_single, Quiver.Path.nil_comp, one_mul]
  comp_id f := by
    induction f using Finsupp.induction_linear with
    | zero => simp [ladderPathComp]
    | add _ _ h1 h2 => rw [ladderPathComp_add_left, h1, h2]
    | single _ _ => rw [ladderPathComp_single, Quiver.Path.comp_nil, mul_one]
  assoc f g h := by
    induction f using Finsupp.induction_linear with
    | zero => simp [ladderPathComp]
    | add _ _ h1 h2 => simp only [ladderPathComp_add_left, h1, h2]
    | single _ _ =>
      induction g using Finsupp.induction_linear with
      | zero => simp [ladderPathComp]
      | add _ _ h1 h2 => simp only [ladderPathComp_add_right, ladderPathComp_add_left, h1, h2]
      | single _ _ =>
        induction h using Finsupp.induction_linear with
        | zero => simp [ladderPathComp]
        | add _ _ h1 h2 => simp only [ladderPathComp_add_right, h1, h2]
        | single _ _ => simp only [ladderPathComp_single, Quiver.Path.comp_assoc, mul_assoc]

instance instPreadditiveLadderCat (K : Type u) [Field K] (m n : ℕ) :
    Preadditive (LadderCat K m n) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Quiver.Path X.vertex Y.vertex →₀ K))
  add_comp _ _ _ := ladderPathComp_add_left
  comp_add _ _ _ := ladderPathComp_add_right

instance instLinearLadderCat (K : Type u) [Field K] (m n : ℕ) :
    Linear K (LadderCat K m n) where
  homModule X Y := inferInstanceAs (Module K (Quiver.Path X.vertex Y.vertex →₀ K))
  smul_comp _ _ _ := ladderPathComp_smul_left
  comp_smul _ _ _ := ladderPathComp_smul_right

namespace LadderCat

variable {K : Type u} [Field K] {m n : ℕ}

/-- Object $\underline{k}$ of `LadderCat K m n`. -/
@[expose] def ofWeight (k : GlWeight m) (hk : IsNBounded n k) : LadderCat K m n := ⟨⟨k, hk⟩⟩

/-- Basis morphism corresponding to a path of ladder rungs. -/
@[expose] def ofPath {X Y : LadderVertex m n} (p : Quiver.Path X Y) :
    (⟨X⟩ : LadderCat K m n) ⟶ ⟨Y⟩ :=
  Finsupp.single p 1

/-- Single-rung ladder moving $r$ strands from upright $i+1$ to upright $i$
(corresponding to $E_i^{(r)} \mathbf{1}_{\underline{k}}$). -/
@[expose] def rungF (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    (ofWeight k hk : LadderCat K m n) ⟶ ofWeight (k + r • simpleRoot i) hl :=
  ofPath (Quiver.Hom.toPath (LadderArrow.rungF i r k hk hl))

/-- Single-rung ladder moving $r$ strands from upright $i$ to upright $i+1$
(corresponding to $F_i^{(r)} \mathbf{1}_{\underline{k}}$). -/
@[expose] def rungE (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    (ofWeight k hk : LadderCat K m n) ⟶ ofWeight (k - r • simpleRoot i) hl :=
  ofPath (Quiver.Hom.toPath (LadderArrow.rungE i r k hk hl))

/-- Data to lift a $K$-linear functor out of `LadderCat K m n`. -/
structure LiftData (K : Type u) [Field K] (m n : ℕ) (D : Type*) [Category* D]
    [Preadditive D] [Linear K D] where
  /-- Target object for each $n$-bounded weight. -/ obj : ∀ (k : GlWeight m), IsNBounded n k → D
  /-- Target morphism for each `rungF` arrow. -/ mapF : ∀ (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)),
    obj k hk ⟶ obj (k + r • simpleRoot i) hl
  /-- Target morphism for each `rungE` arrow. -/ mapE : ∀ (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)),
    obj k hk ⟶ obj (k - r • simpleRoot i) hl

/-- Action of `LiftData` on a single ladder arrow. -/
@[expose] def liftArrow {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m n D) {X Y : LadderVertex m n} (a : X ⟶ Y) :
    data.obj X.weight X.isNBounded ⟶ data.obj Y.weight Y.isNBounded :=
  match X, Y, a with
  | ⟨_, _⟩, ⟨_, _⟩, .rungF i r k hk hl => data.mapF i r k hk hl
  | ⟨_, _⟩, ⟨_, _⟩, .rungE i r k hk hl => data.mapE i r k hk hl
/-- Action of `LiftData` on a path of ladder arrows. -/
@[expose] def liftPath {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m n D) {X Y : LadderVertex m n} :
    Quiver.Path X Y → (data.obj X.weight X.isNBounded ⟶ data.obj Y.weight Y.isNBounded)
  | .nil => 𝟙 (data.obj X.weight X.isNBounded)
  | .cons p a => liftPath data p ≫ liftArrow data a

private theorem liftPath_comp {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m n D) {X Y Z : LadderVertex m n}
    (p : Quiver.Path X Y) (q : Quiver.Path Y Z) :
    liftPath data (p.comp q) = liftPath data p ≫ liftPath data q := by
  induction q with
  | nil => simp [liftPath]
  | cons q a ih => simp [Quiver.Path.comp, liftPath, ih, Category.assoc]

/-- Canonical $K$-linear functor `LadderCat K m n ⥤ D` from `LiftData`. -/
@[expose] def lift {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m n D) : LadderCat K m n ⥤ D where
  obj X := data.obj X.vertex.weight X.vertex.isNBounded
  map {X Y} (f : Quiver.Path X.vertex Y.vertex →₀ K) := f.sum fun p c ↦ c • liftPath data p
  map_id _ := by
    dsimp only [CategoryStruct.id]
    simp [liftPath]
  map_comp {X Y Z} (f : Quiver.Path X.vertex Y.vertex →₀ K)
      (g : Quiver.Path Y.vertex Z.vertex →₀ K) := by
    dsimp only [CategoryStruct.comp]
    have hadd := fun {A B : LadderVertex m n} (u v : Quiver.Path A B →₀ K) ↦
      Finsupp.sum_add_index' (f := u) (g := v) (h := fun p c ↦ c • liftPath data p)
        (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _)
    induction f using Finsupp.induction_linear with
    | zero => simp [ladderPathComp]
    | add _ _ ih1 ih2 => rw [ladderPathComp_add_left, hadd, hadd, ih1, ih2, Preadditive.add_comp]
    | single _ _ =>
      induction g using Finsupp.induction_linear with
      | zero => simp [ladderPathComp]
      | add _ _ ih1 ih2 =>
        rw [ladderPathComp_add_right, hadd, hadd, ih1, ih2, Preadditive.comp_add]
      | single _ _ =>
        rw [ladderPathComp_single]
        simp only [Finsupp.sum_single_index, zero_smul, liftPath_comp, Linear.smul_comp,
          Linear.comp_smul, mul_smul]; rw [smul_comm]

instance lift_additive {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m n D) : (lift data).Additive where
  map_add {X Y} {f g} :=
    Finsupp.sum_add_index' (f := (f : Quiver.Path X.vertex Y.vertex →₀ K))
      (g := g) (h := fun p c ↦ c • liftPath data p)
      (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _)

instance lift_linear {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m n D) : (lift data).Linear K where
  map_smul {X Y} {f} c := by
    -- Unfold `lift.map` and `LadderCat` morphism scalar multiplication as `Finsupp` smul
    change (c • f : Quiver.Path X.vertex Y.vertex →₀ K).sum (fun p a ↦ a • liftPath data p) =
      c • (f : Quiver.Path X.vertex Y.vertex →₀ K).sum (fun p a ↦ a • liftPath data p)
    have hadd := fun (u v : Quiver.Path X.vertex Y.vertex →₀ K) ↦
      Finsupp.sum_add_index' (f := u) (g := v) (h := fun p a ↦ a • liftPath data p)
        (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _)
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih1 ih2 => rw [smul_add, hadd, hadd, smul_add, ih1, ih2]
    | single _ _ =>
      rw [Finsupp.smul_single, smul_eq_mul,
        Finsupp.sum_single_index (h := fun p a ↦ a • liftPath data p) (zero_smul K _),
        Finsupp.sum_single_index (h := fun p a ↦ a • liftPath data p) (zero_smul K _), mul_smul]

@[simp]
theorem lift_map_rungF {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m n D) (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    (lift data).map (rungF i r k hk hl) = data.mapF i r k hk hl := by
  dsimp [lift, rungF, ofPath, ofWeight]
  rw [Finsupp.sum_single_index (h := fun p c ↦ c • liftPath data p) (zero_smul K _), one_smul]
  simp [liftPath, liftArrow, Quiver.Hom.toPath]

@[simp]
theorem lift_map_rungE {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m n D) (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    (lift data).map (rungE i r k hk hl) = data.mapE i r k hk hl := by
  dsimp [lift, rungE, ofPath, ofWeight]
  rw [Finsupp.sum_single_index (h := fun p c ↦ c • liftPath data p) (zero_smul K _), one_smul]
  simp [liftPath, liftArrow, Quiver.Hom.toPath]

end LadderCat

theorem ladder_ofWeight_eq {K : Type u} [Field K] {m n : ℕ}
    {k l : GlWeight m} (h : k = l) (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (LadderCat.ofWeight k hk : LadderCat K m n) = LadderCat.ofWeight l hl := by
  subst h; rfl

theorem isNBounded_of_eq {m n : ℕ} {k l : GlWeight m} (h : k = l) (hl : IsNBounded n l) :
    IsNBounded n k := h.symm ▸ hl

/-- The ladder relations (5.1)–(5.5) (`eq:IHlad`, `eq:IHlad2`, `eq:EE`, `eq:EF=FE`, `eq:serre1`)
together with their mirror reflections, $0$-rung identity, and distant-rung isotopy
(`arXiv:1210.6437v4`, Proposition 5.1.2 `prop:LaddertoU`). -/
inductive LadderRelPred (K : Type u) [Field K] (q : K) (m n : ℕ) :
    ∀ {X Y : LadderCat K m n}, (X ⟶ Y) → Prop
  | rungF_zero (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k) :
      LadderRelPred K q m n
        (LadderCat.rungF i 0 k hk (by simpa using hk) ≫
            eqToHom (ladder_ofWeight_eq (by simp) _ hk) -
          𝟙 (LadderCat.ofWeight k hk))
  | rungE_zero (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k) :
      LadderRelPred K q m n
        (LadderCat.rungE i 0 k hk (by simpa using hk) ≫
            eqToHom (ladder_ofWeight_eq (by simp) _ hk) -
          𝟙 (LadderCat.ofWeight k hk))
  | rel_switch (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k - s • simpleRoot i + r • simpleRoot i)) :
      LadderRelPred K q m n
        ((if hmid : IsNBounded n (k - s • simpleRoot i) then
            LadderCat.rungE i s k hk hmid ≫ LadderCat.rungF i r (k - s • simpleRoot i) hmid hl
          else 0) -
          ∑ t ∈ Finset.range (min r s + 1),
            qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
              (if ht : t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i) then
                LadderCat.rungF i (r - t) k hk ht.right.right ≫
                LadderCat.rungE i (s - t) (k + (r - t) • simpleRoot i) ht.right.right
                  (isNBounded_of_eq (by
                    ext j; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                      Pi.natCast_apply]
                    rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right.left]; ring) hl) ≫
                eqToHom (ladder_ofWeight_eq (by
                  ext j; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                    Pi.natCast_apply]
                  rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right.left]; ring) _ hl)
              else 0))
  | rel_comm_EF {i j : Fin (m - 1)} (hne : i ≠ j) (r s : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k - s • simpleRoot j + r • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k - s • simpleRoot j) then
            LadderCat.rungE j s k hk h1 ≫ LadderCat.rungF i r (k - s • simpleRoot j) h1 hl
          else 0) -
          (if h2 : IsNBounded n (k + r • simpleRoot i) then
            LadderCat.rungF i r k hk h2 ≫
              LadderCat.rungE j s (k + r • simpleRoot i) h2 (isNBounded_of_eq (by abel) hl) ≫
              eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0))
  | rel_serre_F {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
      (hk : IsNBounded n k)
      (hl : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k + 1 • simpleRoot i) ∧
              IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) then
            LadderCat.rungF i 1 k hk h1.left ≫
              LadderCat.rungF j 1 (k + 1 • simpleRoot i) h1.left h1.right ≫
              LadderCat.rungF i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) h1.right hl
          else 0) -
          ((if h2 : IsNBounded n (k + 1 • simpleRoot j) then
              LadderCat.rungF j 1 k hk h2 ≫
                LadderCat.rungF i 2 (k + 1 • simpleRoot j) h2 (isNBounded_of_eq (by abel) hl) ≫
                eqToHom (ladder_ofWeight_eq (by abel) _ hl)
            else 0) +
            (if h3 : IsNBounded n (k + 2 • simpleRoot i) then
              LadderCat.rungF i 2 k hk h3 ≫
                LadderCat.rungF j 1 (k + 2 • simpleRoot i) h3 (isNBounded_of_eq (by abel) hl) ≫
                eqToHom (ladder_ofWeight_eq (by abel) _ hl)
            else 0)))
  | rel_serre_E {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
      (hk : IsNBounded n k)
      (hl : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k - 1 • simpleRoot i) ∧
              IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) then
            LadderCat.rungE i 1 k hk h1.left ≫
              LadderCat.rungE j 1 (k - 1 • simpleRoot i) h1.left h1.right ≫
              LadderCat.rungE i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) h1.right hl
          else 0) -
          ((if h2 : IsNBounded n (k - 1 • simpleRoot j) then
              LadderCat.rungE j 1 k hk h2 ≫
                LadderCat.rungE i 2 (k - 1 • simpleRoot j) h2 (isNBounded_of_eq (by abel) hl) ≫
                eqToHom (ladder_ofWeight_eq (by abel) _ hl)
            else 0) +
            (if h3 : IsNBounded n (k - 2 • simpleRoot i) then
              LadderCat.rungE i 2 k hk h3 ≫
                LadderCat.rungE j 1 (k - 2 • simpleRoot i) h3 (isNBounded_of_eq (by abel) hl) ≫
                eqToHom (ladder_ofWeight_eq (by abel) _ hl)
            else 0)))
  | rel_comm_F {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val)
      (r s : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
      (hl : IsNBounded n (k + s • simpleRoot j + r • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k + s • simpleRoot j) then
            LadderCat.rungF j s k hk h1 ≫ LadderCat.rungF i r (k + s • simpleRoot j) h1 hl
          else 0) -
          (if h2 : IsNBounded n (k + r • simpleRoot i) then
            LadderCat.rungF i r k hk h2 ≫
              LadderCat.rungF j s (k + r • simpleRoot i) h2 (isNBounded_of_eq (by abel) hl) ≫
              eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0))
  | rel_comm_E {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val)
      (r s : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
      (hl : IsNBounded n (k - s • simpleRoot j - r • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k - s • simpleRoot j) then
            LadderCat.rungE j s k hk h1 ≫ LadderCat.rungE i r (k - s • simpleRoot j) h1 hl
          else 0) -
          (if h2 : IsNBounded n (k - r • simpleRoot i) then
            LadderCat.rungE i r k hk h2 ≫
              LadderCat.rungE j s (k - r • simpleRoot i) h2 (isNBounded_of_eq (by abel) hl) ≫
              eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0))
  | rel_div_F (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i + s • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k + r • simpleRoot i) then
            LadderCat.rungF i r k hk h1 ≫ LadderCat.rungF i s (k + r • simpleRoot i) h1 hl
          else 0) -
          qBinom q ((r + s : ℕ) : ℤ) r •
            (LadderCat.rungF i (r + s) k hk
              (isNBounded_of_eq (by rw [add_nsmul, add_assoc]) hl) ≫
              eqToHom (ladder_ofWeight_eq (by rw [add_nsmul, add_assoc]) _ hl)))
  | rel_div_E (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i - s • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k - r • simpleRoot i) then
            LadderCat.rungE i r k hk h1 ≫ LadderCat.rungE i s (k - r • simpleRoot i) h1 hl
          else 0) -
          qBinom q ((r + s : ℕ) : ℤ) r •
            (LadderCat.rungE i (r + s) k hk
              (isNBounded_of_eq (by rw [add_nsmul, sub_add_eq_sub_sub]) hl) ≫
              eqToHom (ladder_ofWeight_eq (by rw [add_nsmul, sub_add_eq_sub_sub]) _ hl)))

/-- Quotient of $\mathrm{Lad}_m^n$ by the ladder relations (5.1)–(5.5). -/
abbrev LadderQuot (K : Type u) [Field K] (q : K) (m n : ℕ) : Type :=
  LinearIdealQuot K (LadderRelPred K q m n)

/-- Canonical quotient functor $\mathrm{Lad}_m^n \to \mathrm{Lad}_m^n / \text{(5.1)–(5.5)}$. -/
abbrev toLadderQuot (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderCat K m n ⥤ LadderQuot K q m n :=
  toLinearQuot K (LadderRelPred K q m n)

/-- The functor $\mathrm{Lad}_m^n \to \dot{U}^n(\mathfrak{gl}_m)$ (`arXiv:1210.6437v4`, §5.1). -/
@[expose] def ladderToDotNBounded (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderCat K m n ⥤ DotUqGlNBounded K q m n :=
  LadderCat.lift
    { obj := fun k hk ↦ DotUqGlNBounded.ofWeight k hk
      mapF := fun i r k hk hl ↦ DotUqGlNBounded.eDiv i r k hk hl
      mapE := fun i r k hk hl ↦ DotUqGlNBounded.fDiv i r k hk hl }

instance ladderToDotNBounded_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToDotNBounded K q m n).Additive := LadderCat.lift_additive _
instance ladderToDotNBounded_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToDotNBounded K q m n).Linear K := LadderCat.lift_linear _

/-- Composition through a weight that is not $n$-bounded vanishes in `DotUqGlTrunc`. -/
theorem toDotSubQuot_comp_eq_zero_of_not_isNBounded {K : Type u} [Field K] {q : K}
    {m n : ℕ} {k l k' : GlWeight m} (hmid : ¬ IsNBounded n l)
    (f : DotUqGl.obj k ⟶ (DotUqGl.obj l : DotUqGl K q m))
    (g : DotUqGl.obj l ⟶ (DotUqGl.obj k' : DotUqGl K q m)) :
    (toDotSubQuot K q m (IsNBounded n)).map f ≫
      (toDotSubQuot K q m (IsNBounded n)).map g = 0 := by
  have h1 : (toDotSubQuot K q m (IsNBounded n)).map f = (toDotSubQuot K q m (IsNBounded n)).map f ≫
      (toDotSubQuot K q m (IsNBounded n)).map (𝟙 (DotUqGl.obj l)) := by
    rw [(toDotSubQuot K q m (IsNBounded n)).map_id, Category.comp_id]
  rw [h1, toDotSubQuot_map_id_eq_zero hmid, Limits.comp_zero, Limits.zero_comp]

private theorem toDotSubQuot_dotRel_zero {K : Type u} [Field K] {q : K} {m n : ℕ}
    {X Y : FreeDotUqGl K m} {f : X ⟶ Y} (h : DotRelPred K q m f) :
    (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map f) = 0 := by
  rw [toLinearQuot_map_eq_zero h, Functor.map_zero]

private theorem ladderToDotNBounded_eqToHom {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k l : GlWeight m} (h : k = l) (hk : IsNBounded n k) (hl : IsNBounded n l) :
    ((ladderToDotNBounded K q m n).map (eqToHom (ladder_ofWeight_eq h hk hl))).hom =
      (toDotSubQuot K q m (IsNBounded n)).map
        ((toDotUqGl K q m).map (eqToHom (congrArg FreeDotUqGl.ofWeight h))) := by
  subst h; simp only [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl

private theorem fullSub_hom_sum {C : Type*} [Category* C] [Preadditive C]
    {P : ObjectProperty C} {X Y : P.FullSubcategory} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⟶ Y)) : (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

private theorem ladderToDot_if_comp {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k mid l : GlWeight m} {hk : IsNBounded n k} {hl : IsNBounded n l}
    (f : FreeDotUqGl.ofWeight k ⟶ (FreeDotUqGl.ofWeight mid : FreeDotUqGl K m))
    (g : FreeDotUqGl.ofWeight mid ⟶ (FreeDotUqGl.ofWeight l : FreeDotUqGl K m))
    (fL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight mid hmid)
    (gL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight mid hmid ⟶ LadderCat.ofWeight l hl)
    (hf : ∀ hmid, ((ladderToDotNBounded K q m n).map (fL hmid)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map f))
    (hg : ∀ hmid, ((ladderToDotNBounded K q m n).map (gL hmid)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map g)) :
    ((ladderToDotNBounded K q m n).map
      (if hmid : IsNBounded n mid then fL hmid ≫ gL hmid else 0)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map (f ≫ g)) := by
  by_cases hmid : IsNBounded n mid
  · rw [dite_eq_left_of_eq_true (eq_true hmid), Functor.map_comp, Functor.map_comp,
      Functor.map_comp]
    exact congrArg₂ (· ≫ ·) (hf hmid) (hg hmid)
  · rw [dite_eq_right_of_eq_false (eq_false hmid), Functor.map_zero, Functor.map_comp,
      Functor.map_comp]
    exact (toDotSubQuot_comp_eq_zero_of_not_isNBounded hmid _ _).symm

private theorem ladderToDot_if_comp_eq {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k mid l l' : GlWeight m} {hk : IsNBounded n k} {hl' : IsNBounded n l'} (heq : l = l')
    (f : FreeDotUqGl.ofWeight k ⟶ (FreeDotUqGl.ofWeight mid : FreeDotUqGl K m))
    (g : FreeDotUqGl.ofWeight mid ⟶ (FreeDotUqGl.ofWeight l : FreeDotUqGl K m))
    (fL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight mid hmid)
    (gL : ∀ hmid : IsNBounded n mid,
      LadderCat.ofWeight mid hmid ⟶ LadderCat.ofWeight l (by rwa [heq]))
    (hf : ∀ hmid, ((ladderToDotNBounded K q m n).map (fL hmid)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map f))
    (hg : ∀ hmid, ((ladderToDotNBounded K q m n).map (gL hmid)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map g)) :
    ((ladderToDotNBounded K q m n).map
      (if hmid : IsNBounded n mid then
        fL hmid ≫ gL hmid ≫ eqToHom (ladder_ofWeight_eq heq (by rwa [heq]) hl')
      else 0)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map
        ((toDotUqGl K q m).map (f ≫ g ≫ eqToHom (congrArg FreeDotUqGl.ofWeight heq))) := by
  by_cases hmid : IsNBounded n mid
  · rw [dite_eq_left_of_eq_true (eq_true hmid), Functor.map_comp, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    simp only [ObjectProperty.FullSubcategory.comp_hom]
    rw [hf hmid, hg hmid, ladderToDotNBounded_eqToHom heq]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false hmid), Functor.map_zero, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc,
      toDotSubQuot_comp_eq_zero_of_not_isNBounded hmid, Limits.zero_comp]
    rfl

/-- Underlying `DotUqGlTrunc` morphism of `ladderToDotNBounded` on a right-leaning rung `rungF`. -/
theorem ladderToDot_rungF_hom {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    ((ladderToDotNBounded K q m n).map (LadderCat.rungF i r k hk hl)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map (FreeDotUqGl.eDiv i r k)) := by
  simp only [ladderToDotNBounded, LadderCat.lift_map_rungF]; rfl

/-- Underlying `DotUqGlTrunc` morphism of `ladderToDotNBounded` on a left-leaning rung `rungE`. -/
theorem ladderToDot_rungE_hom {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    ((ladderToDotNBounded K q m n).map (LadderCat.rungE i r k hk hl)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map (FreeDotUqGl.fDiv i r k)) := by
  simp only [ladderToDotNBounded, LadderCat.lift_map_rungE]; rfl

private theorem ladderToDotNBounded_vanishes_switch {K : Type u} [Field K] (q : K) (m n : ℕ)
    (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - s • simpleRoot i + r • simpleRoot i)) :
    (ladderToDotNBounded K q m n).map
      ((if hmid : IsNBounded n (k - s • simpleRoot i) then
          LadderCat.rungE i s k hk hmid ≫ LadderCat.rungF i r (k - s • simpleRoot i) hmid hl
        else 0) -
        ∑ t ∈ Finset.range (min r s + 1),
          qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
            if ht : t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i) then
              LadderCat.rungF i (r - t) k hk ht.right.right ≫
              LadderCat.rungE i (s - t) (k + (r - t) • simpleRoot i) ht.right.right
                (isNBounded_of_eq (by
                  ext j
                  simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                    Pi.natCast_apply]
                  rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right.left]; ring) hl) ≫
              eqToHom (ladder_ofWeight_eq (by
                ext j
                simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                  Pi.natCast_apply]
                rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right.left]; ring) _ hl)
            else 0) = 0 := by
  rw [Functor.map_sub, sub_eq_zero, Functor.map_sum]
  apply ObjectProperty.hom_ext
  rw [fullSub_hom_sum]
  have hz := sub_eq_zero.mp (by
    simpa only [Functor.map_sub, Functor.map_sum, Functor.map_smul] using
      toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_switch i r s k))
  rw [ladderToDot_if_comp (FreeDotUqGl.fDiv i s k) (FreeDotUqGl.eDiv i r _) _ _
    (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..), hz]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Functor.map_smul]
  refine congrArg (qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t • ·) ?_
  symm
  by_cases ht1 : t ≤ r ∧ t ≤ s
  · rw [dite_eq_left_of_eq_true (eq_true ht1)]
    have heq : k + (r - t) • simpleRoot i - (s - t) • simpleRoot i =
        k - s • simpleRoot i + r • simpleRoot i := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      rw [Nat.cast_sub ht1.left, Nat.cast_sub ht1.right]; ring
    have hterm := ladderToDot_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl) heq
      (FreeDotUqGl.eDiv i (r - t) k) (FreeDotUqGl.fDiv i (s - t) _)
      (fun hmid ↦ LadderCat.rungF i (r - t) k hk hmid)
      (fun hmid ↦ LadderCat.rungE i (s - t) _ hmid (by rwa [heq]))
      (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..)
    rw [← hterm]
    by_cases hmid : IsNBounded n (k + (r - t) • simpleRoot i)
    · have ht : t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i) :=
        ⟨ht1.left, ht1.right, hmid⟩
      rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hmid)]; rfl
    · have ht : ¬ (t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)) :=
        fun h ↦ hmid h.right.right
      rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false hmid)]
      rfl
  · have ht : ¬ (t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)) :=
      fun h ↦ ht1 ⟨h.left, h.right.left⟩
    rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht1),
      Functor.map_zero, Functor.map_zero, Functor.map_zero]; rfl

private theorem ladderToDotNBounded_vanishes_serre_F {K : Type u} [Field K] (q : K) (m n : ℕ)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
    (hk : IsNBounded n k)
    (hl : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i)) :
    (ladderToDotNBounded K q m n).map
      ((if h1 : IsNBounded n (k + 1 • simpleRoot i) ∧
            IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) then
          LadderCat.rungF i 1 k hk h1.left ≫
          LadderCat.rungF j 1 (k + 1 • simpleRoot i) h1.left h1.right ≫
          LadderCat.rungF i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) h1.right hl
        else 0) -
        ((if h2 : IsNBounded n (k + 1 • simpleRoot j) then
            LadderCat.rungF j 1 k hk h2 ≫
            LadderCat.rungF i 2 (k + 1 • simpleRoot j) h2 (isNBounded_of_eq (by abel) hl) ≫
            eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0) +
        (if h3 : IsNBounded n (k + 2 • simpleRoot i) then
            LadderCat.rungF i 2 k hk h3 ≫
            LadderCat.rungF j 1 (k + 2 • simpleRoot i) h3 (isNBounded_of_eq (by abel) hl) ≫
            eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0))) = 0 := by
  rw [Functor.map_sub, sub_eq_zero, Functor.map_add]; apply ObjectProperty.hom_ext
  have hz := sub_eq_zero.mp (by
    simpa only [Functor.map_sub, Functor.map_add, Functor.map_comp, Category.assoc] using
      toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_serre_E hadj k))
  -- Unfold `ObjectProperty.FullSubcategory` morphism addition `.hom`
  change ((ladderToDotNBounded K q m n).map _).hom =
    ((ladderToDotNBounded K q m n).map _).hom + ((ladderToDotNBounded K q m n).map _).hom
  rw [ladderToDot_if_comp_eq (by abel)
      (FreeDotUqGl.eDiv j 1 k) (FreeDotUqGl.eDiv i 2 _) _ _
      (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..),
    ladderToDot_if_comp_eq (by abel)
      (FreeDotUqGl.eDiv i 2 k) (FreeDotUqGl.eDiv j 1 _) _ _
      (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..)]
  simp only [Functor.map_comp]
  refine Eq.trans ?_ hz
  by_cases h1 : IsNBounded n (k + 1 • simpleRoot i) ∧
      IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j)
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, ladderToDot_rungF_hom]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h1), Functor.map_zero]
    by_cases h1a : IsNBounded n (k + 1 • simpleRoot i)
    · have h1b : ¬ IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) :=
        fun h ↦ h1 ⟨h1a, h⟩
      rw [toDotSubQuot_comp_eq_zero_of_not_isNBounded h1b, Limits.comp_zero]; rfl
    · rw [← Category.assoc, toDotSubQuot_comp_eq_zero_of_not_isNBounded h1a,
        Limits.zero_comp]; rfl

private theorem ladderToDotNBounded_vanishes_serre_E {K : Type u} [Field K] (q : K) (m n : ℕ)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
    (hk : IsNBounded n k)
    (hl : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i)) :
    (ladderToDotNBounded K q m n).map
      ((if h1 : IsNBounded n (k - 1 • simpleRoot i) ∧
            IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) then
          LadderCat.rungE i 1 k hk h1.left ≫
          LadderCat.rungE j 1 (k - 1 • simpleRoot i) h1.left h1.right ≫
          LadderCat.rungE i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) h1.right hl
        else 0) -
        ((if h2 : IsNBounded n (k - 1 • simpleRoot j) then
            LadderCat.rungE j 1 k hk h2 ≫
            LadderCat.rungE i 2 (k - 1 • simpleRoot j) h2 (isNBounded_of_eq (by abel) hl) ≫
            eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0) +
        (if h3 : IsNBounded n (k - 2 • simpleRoot i) then
            LadderCat.rungE i 2 k hk h3 ≫
            LadderCat.rungE j 1 (k - 2 • simpleRoot i) h3 (isNBounded_of_eq (by abel) hl) ≫
            eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0))) = 0 := by
  rw [Functor.map_sub, sub_eq_zero, Functor.map_add]; apply ObjectProperty.hom_ext
  have hz := sub_eq_zero.mp (by
    simpa only [Functor.map_sub, Functor.map_add, Functor.map_comp, Category.assoc] using
      toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_serre_F hadj k))
  -- Unfold `ObjectProperty.FullSubcategory` morphism addition `.hom`
  change ((ladderToDotNBounded K q m n).map _).hom =
    ((ladderToDotNBounded K q m n).map _).hom + ((ladderToDotNBounded K q m n).map _).hom
  rw [ladderToDot_if_comp_eq (by abel)
      (FreeDotUqGl.fDiv j 1 k) (FreeDotUqGl.fDiv i 2 _) _ _
      (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..),
    ladderToDot_if_comp_eq (by abel)
      (FreeDotUqGl.fDiv i 2 k) (FreeDotUqGl.fDiv j 1 _) _ _
      (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..)]
  simp only [Functor.map_comp]
  refine Eq.trans ?_ hz
  by_cases h1 : IsNBounded n (k - 1 • simpleRoot i) ∧
      IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j)
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, ladderToDot_rungE_hom]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false h1), Functor.map_zero]
    by_cases h1a : IsNBounded n (k - 1 • simpleRoot i)
    · have h1b : ¬ IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) :=
        fun h ↦ h1 ⟨h1a, h⟩
      rw [toDotSubQuot_comp_eq_zero_of_not_isNBounded h1b, Limits.comp_zero]; rfl
    · rw [← Category.assoc, toDotSubQuot_comp_eq_zero_of_not_isNBounded h1a,
        Limits.zero_comp]; rfl

/-- `ladderToDotNBounded` kills every defining relation of `LadderRelPred K q m n`. -/
theorem ladderToDotNBounded_vanishes {K : Type u} [Field K] (q : K) (m n : ℕ)
    {X Y : LadderCat K m n} {f : X ⟶ Y} (h : LadderRelPred K q m n f) :
    (ladderToDotNBounded K q m n).map f = 0 := by
  cases h with
  | rungF_zero i k hk =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id]
    apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.eDiv_zero i k))
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
    rw [ladderToDot_rungF_hom, ladderToDotNBounded_eqToHom (by simp)]
    exact hz
  | rungE_zero i k hk =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id]
    apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.fDiv_zero i k))
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom]
    rw [ladderToDot_rungE_hom, ladderToDotNBounded_eqToHom (by simp)]
    exact hz
  | rel_switch i r s k hk hl => exact ladderToDotNBounded_vanishes_switch q m n i r s k hk hl
  | rel_comm_EF hne r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_comm_EF hne r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.fDiv _ s k) (FreeDotUqGl.eDiv _ r _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..),
      ladderToDot_if_comp_eq (by abel)
        (FreeDotUqGl.eDiv _ r k) (FreeDotUqGl.fDiv _ s _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..), hz]
  | @rel_serre_F i j hadj k hk hl =>
    exact ladderToDotNBounded_vanishes_serre_F q m n hadj k hk hl
  | @rel_serre_E i j hadj k hk hl =>
    exact ladderToDotNBounded_vanishes_serre_E q m n hadj k hk hl
  | rel_comm_F hfar r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_comm_E hfar r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.eDiv _ s k) (FreeDotUqGl.eDiv _ r _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..),
      ladderToDot_if_comp_eq (by abel)
        (FreeDotUqGl.eDiv _ r k) (FreeDotUqGl.eDiv _ s _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..), hz]
  | rel_comm_E hfar r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_comm_F hfar r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.fDiv _ s k) (FreeDotUqGl.fDiv _ r _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..),
      ladderToDot_if_comp_eq (by abel)
        (FreeDotUqGl.fDiv _ r k) (FreeDotUqGl.fDiv _ s _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..), hz]
  | rel_div_F i r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_smul]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_smul, Functor.map_comp] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_div_E i r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.eDiv i r k) (FreeDotUqGl.eDiv i s _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..)]
    simp only [Functor.map_comp]; rw [hz]; refine congrArg (qBinom q ((r + s : ℕ) : ℤ) r • ·) ?_
    symm
    -- Unfold `ObjectProperty.FullSubcategory` morphism composition `.hom`
    change ((ladderToDotNBounded K q m n).map (LadderCat.rungF _ _ _ _ _)).hom ≫
      ((ladderToDotNBounded K q m n).map (eqToHom _)).hom = _
    rw [ladderToDot_rungF_hom, ladderToDotNBounded_eqToHom (by rw [add_nsmul, add_assoc])]; rfl
  | rel_div_E i r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_smul]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_smul, Functor.map_comp] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_div_F i r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.fDiv i r k) (FreeDotUqGl.fDiv i s _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..)]
    simp only [Functor.map_comp]; rw [hz]; refine congrArg (qBinom q ((r + s : ℕ) : ℤ) r • ·) ?_
    symm
    -- Unfold `ObjectProperty.FullSubcategory` morphism composition `.hom`
    change ((ladderToDotNBounded K q m n).map (LadderCat.rungE _ _ _ _ _)).hom ≫
      ((ladderToDotNBounded K q m n).map (eqToHom _)).hom = _
    rw [ladderToDot_rungE_hom,
      ladderToDotNBounded_eqToHom (by rw [add_nsmul, sub_add_eq_sub_sub])]; rfl

/-- Induced functor `LadderQuot K q m n ⥤ DotUqGlNBounded K q m n`. -/
@[expose] def ladderQuotToDotNBounded (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderQuot K q m n ⥤ DotUqGlNBounded K q m n :=
  LinearIdealQuot.lift (K := K) (LadderRelPred K q m n) (ladderToDotNBounded K q m n)
    (fun h ↦ ladderToDotNBounded_vanishes q m n h)

end LadderCatSection

end Papers.arxiv_1210_6437
