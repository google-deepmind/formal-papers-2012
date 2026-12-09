/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHowe
public import Papers.arxiv_1210_6437.ZeroAdjoin

/-!
# The Ladder Category $\mathrm{Lad}_m^n$ and Proposition 5.1.2 (`prop:LaddertoU`)

Formalizes §5.1 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`):

1. **`DotUqGlNBounded K q m n`**: the full subcategory of `DotUqGlTrunc K q m n` on $n$-bounded
   weights (`IsNBounded n`).
2. **`LadderCat K m n` ($\mathrm{Lad}_m^n$) & `LadderQuot K q m n`**: Definition 5.1.1 and
   **Proposition 5.1.2 (`prop:LaddertoU`)**: the $K$-linear functor
   `ladderToDotNBounded : LadderCat K m n ⥤ DotUqGlNBounded K q m n` is full and bijective on
   objects, and its quotient by the ladder relations (5.1)–(5.5) (together with mirrors and
   distant-rung isotopy) is equivalent to `DotUqGlNBounded K q m n`.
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
    change (Finsupp.single Quiver.Path.nil (1 : K)).sum (fun p c ↦ c • liftPath data p) = _
    simp [liftPath]
  map_comp {X Y Z} (f : Quiver.Path X.vertex Y.vertex →₀ K)
      (g : Quiver.Path Y.vertex Z.vertex →₀ K) := by
    change (ladderPathComp f g).sum (fun p c ↦ c • liftPath data p) =
      f.sum (fun p c ↦ c • liftPath data p) ≫ g.sum (fun p c ↦ c • liftPath data p)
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
                LadderCat.rungF i (r - t) k hk ht.2.2 ≫
                LadderCat.rungE i (s - t) (k + (r - t) • simpleRoot i) ht.2.2
                  (isNBounded_of_eq (by
                    ext j; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                      Pi.natCast_apply]; rw [Nat.cast_sub ht.1, Nat.cast_sub ht.2.1]; ring) hl) ≫
                eqToHom (ladder_ofWeight_eq (by
                  ext j; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                    Pi.natCast_apply]; rw [Nat.cast_sub ht.1, Nat.cast_sub ht.2.1]; ring) _ hl)
              else 0))
  | rel_comm_EF {i j : Fin (m - 1)} (hne : i ≠ j) (r s : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k - s • simpleRoot j + r • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k - s • simpleRoot j) then
            LadderCat.rungE j s k hk h1 ≫ LadderCat.rungF i r (k - s • simpleRoot j) h1 hl
          else 0) -
          (if h2 : IsNBounded n (k + r • simpleRoot i) then
            LadderCat.rungF i r k hk h2 ≫
              LadderCat.rungE j s (k + r • simpleRoot i) h2
                (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
              eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)
          else 0))
  | rel_serre_F {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (k : GlWeight m)
      (hk : IsNBounded n k)
      (hl : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k + 1 • simpleRoot i) ∧
              IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) then
            LadderCat.rungF i 1 k hk h1.1 ≫
              LadderCat.rungF j 1 (k + 1 • simpleRoot i) h1.1 h1.2 ≫
              LadderCat.rungF i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) h1.2 hl
          else 0) -
          ((if h2 : IsNBounded n (k + 1 • simpleRoot j) then
              LadderCat.rungF j 1 k hk h2 ≫
                LadderCat.rungF i 2 (k + 1 • simpleRoot j) h2
                  (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
                eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)
            else 0) +
            (if h3 : IsNBounded n (k + 2 • simpleRoot i) then
              LadderCat.rungF i 2 k hk h3 ≫
                LadderCat.rungF j 1 (k + 2 • simpleRoot i) h3
                  (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
                eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)
            else 0)))
  | rel_serre_E {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (k : GlWeight m)
      (hk : IsNBounded n k)
      (hl : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k - 1 • simpleRoot i) ∧
              IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) then
            LadderCat.rungE i 1 k hk h1.1 ≫
              LadderCat.rungE j 1 (k - 1 • simpleRoot i) h1.1 h1.2 ≫
              LadderCat.rungE i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) h1.2 hl
          else 0) -
          ((if h2 : IsNBounded n (k - 1 • simpleRoot j) then
              LadderCat.rungE j 1 k hk h2 ≫
                LadderCat.rungE i 2 (k - 1 • simpleRoot j) h2
                  (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
                eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)
            else 0) +
            (if h3 : IsNBounded n (k - 2 • simpleRoot i) then
              LadderCat.rungE i 2 k hk h3 ≫
                LadderCat.rungE j 1 (k - 2 • simpleRoot i) h3
                  (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
                eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)
            else 0)))
  | rel_comm_F {i j : Fin (m - 1)} (hfar : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1)
      (r s : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
      (hl : IsNBounded n (k + s • simpleRoot j + r • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k + s • simpleRoot j) then
            LadderCat.rungF j s k hk h1 ≫ LadderCat.rungF i r (k + s • simpleRoot j) h1 hl
          else 0) -
          (if h2 : IsNBounded n (k + r • simpleRoot i) then
            LadderCat.rungF i r k hk h2 ≫
              LadderCat.rungF j s (k + r • simpleRoot i) h2
                (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
              eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)
          else 0))
  | rel_comm_E {i j : Fin (m - 1)} (hfar : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1)
      (r s : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
      (hl : IsNBounded n (k - s • simpleRoot j - r • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k - s • simpleRoot j) then
            LadderCat.rungE j s k hk h1 ≫ LadderCat.rungE i r (k - s • simpleRoot j) h1 hl
          else 0) -
          (if h2 : IsNBounded n (k - r • simpleRoot i) then
            LadderCat.rungE i r k hk h2 ≫
              LadderCat.rungE j s (k - r • simpleRoot i) h2
                (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
              eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)
          else 0))
  | rel_div_F (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i + s • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k + r • simpleRoot i) then
            LadderCat.rungF i r k hk h1 ≫ LadderCat.rungF i s (k + r • simpleRoot i) h1 hl
          else 0) -
          qBinom q ((r + s : ℕ) : ℤ) r •
            (LadderCat.rungF i (r + s) k hk
              (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
              eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)))
  | rel_div_E (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m)
      (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i - s • simpleRoot i)) :
      LadderRelPred K q m n
        ((if h1 : IsNBounded n (k - r • simpleRoot i) then
            LadderCat.rungE i r k hk h1 ≫ LadderCat.rungE i s (k - r • simpleRoot i) h1 hl
          else 0) -
          qBinom q ((r + s : ℕ) : ℤ) r •
            (LadderCat.rungE i (r + s) k hk
              (isNBounded_of_eq (by ext x; simp; ring) hl) ≫
              eqToHom (ladder_ofWeight_eq (by ext x; simp; ring) _ hl)))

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

private theorem toDotSubQuot_comp_eq_zero_of_not_isNBounded {K : Type u} [Field K] {q : K}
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
    change ((ladderToDotNBounded K q m n).map (fL hmid)).hom ≫
      ((ladderToDotNBounded K q m n).map (gL hmid)).hom ≫
      ((ladderToDotNBounded K q m n).map (eqToHom _)).hom = _
    rw [hf hmid, hg hmid, ladderToDotNBounded_eqToHom heq]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false hmid), Functor.map_zero, Functor.map_comp,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc,
      toDotSubQuot_comp_eq_zero_of_not_isNBounded hmid, Limits.zero_comp]
    rfl

private theorem ladderToDot_rungF_hom {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    ((ladderToDotNBounded K q m n).map (LadderCat.rungF i r k hk hl)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map (FreeDotUqGl.eDiv i r k)) := by
  simp only [ladderToDotNBounded, LadderCat.lift_map_rungF]; rfl

private theorem ladderToDot_rungE_hom {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    ((ladderToDotNBounded K q m n).map (LadderCat.rungE i r k hk hl)).hom =
      (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map (FreeDotUqGl.fDiv i r k)) := by
  simp only [ladderToDotNBounded, LadderCat.lift_map_rungE]; rfl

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
    change ((ladderToDotNBounded K q m n).map (LadderCat.rungF i 0 k hk _)).hom ≫
      ((ladderToDotNBounded K q m n).map (eqToHom _)).hom = 𝟙 _
    rw [ladderToDot_rungF_hom, ladderToDotNBounded_eqToHom (by simp)]
    exact hz
  | rungE_zero i k hk =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id]
    apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.fDiv_zero i k))
    change ((ladderToDotNBounded K q m n).map (LadderCat.rungE i 0 k hk _)).hom ≫
      ((ladderToDotNBounded K q m n).map (eqToHom _)).hom = 𝟙 _
    rw [ladderToDot_rungE_hom, ladderToDotNBounded_eqToHom (by simp)]
    exact hz
  | rel_switch i r s k hk hl =>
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
        rw [Nat.cast_sub ht1.1, Nat.cast_sub ht1.2]; ring
      have hterm := ladderToDot_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl) heq
        (FreeDotUqGl.eDiv i (r - t) k) (FreeDotUqGl.fDiv i (s - t) _)
        (fun hmid ↦ LadderCat.rungF i (r - t) k hk hmid)
        (fun hmid ↦ LadderCat.rungE i (s - t) _ hmid (by rwa [heq]))
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..)
      rw [← hterm]
      by_cases hmid : IsNBounded n (k + (r - t) • simpleRoot i)
      · have ht : t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i) :=
          ⟨ht1.1, ht1.2, hmid⟩
        rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hmid)]; rfl
      · have ht : ¬ (t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)) :=
          fun h ↦ hmid h.2.2
        rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false hmid)]
        rfl
    · have ht : ¬ (t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)) :=
        fun h ↦ ht1 ⟨h.1, h.2.1⟩
      rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht1)]
      simp; rfl
  | rel_comm_EF hne r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_comm_EF hne r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.fDiv _ s k) (FreeDotUqGl.eDiv _ r _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..),
      ladderToDot_if_comp_eq (by ext x; simp; ring)
        (FreeDotUqGl.eDiv _ r k) (FreeDotUqGl.fDiv _ s _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..), hz]
  | @rel_serre_F i j hadj k hk hl =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_add]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_add, Functor.map_comp, Category.assoc] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_serre_E hadj k))
    change ((ladderToDotNBounded K q m n).map _).hom =
      ((ladderToDotNBounded K q m n).map _).hom + ((ladderToDotNBounded K q m n).map _).hom
    rw [ladderToDot_if_comp_eq (by ext x; simp; ring)
        (FreeDotUqGl.eDiv j 1 k) (FreeDotUqGl.eDiv i 2 _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..),
      ladderToDot_if_comp_eq (by ext x; simp; ring)
        (FreeDotUqGl.eDiv i 2 k) (FreeDotUqGl.eDiv j 1 _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..)]
    simp only [Functor.map_comp]
    refine Eq.trans ?_ hz
    by_cases h1 : IsNBounded n (k + 1 • simpleRoot i) ∧
        IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j)
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp [ladderToDotNBounded, DotUqGlNBounded.eDiv, DotUqGl.eDiv]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h1), Functor.map_zero]
      by_cases h1a : IsNBounded n (k + 1 • simpleRoot i)
      · have h1b : ¬ IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) :=
          fun h ↦ h1 ⟨h1a, h⟩
        rw [toDotSubQuot_comp_eq_zero_of_not_isNBounded h1b, Limits.comp_zero]; rfl
      · rw [← Category.assoc, toDotSubQuot_comp_eq_zero_of_not_isNBounded h1a,
          Limits.zero_comp]; rfl
  | @rel_serre_E i j hadj k hk hl =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_add]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_add, Functor.map_comp, Category.assoc] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_serre_F hadj k))
    change ((ladderToDotNBounded K q m n).map _).hom =
      ((ladderToDotNBounded K q m n).map _).hom + ((ladderToDotNBounded K q m n).map _).hom
    rw [ladderToDot_if_comp_eq (by ext x; simp; ring)
        (FreeDotUqGl.fDiv j 1 k) (FreeDotUqGl.fDiv i 2 _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..),
      ladderToDot_if_comp_eq (by ext x; simp; ring)
        (FreeDotUqGl.fDiv i 2 k) (FreeDotUqGl.fDiv j 1 _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..)]
    simp only [Functor.map_comp]
    refine Eq.trans ?_ hz
    by_cases h1 : IsNBounded n (k - 1 • simpleRoot i) ∧
        IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j)
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp [ladderToDotNBounded, DotUqGlNBounded.fDiv, DotUqGl.fDiv]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h1), Functor.map_zero]
      by_cases h1a : IsNBounded n (k - 1 • simpleRoot i)
      · have h1b : ¬ IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) :=
          fun h ↦ h1 ⟨h1a, h⟩
        rw [toDotSubQuot_comp_eq_zero_of_not_isNBounded h1b, Limits.comp_zero]; rfl
      · rw [← Category.assoc, toDotSubQuot_comp_eq_zero_of_not_isNBounded h1a,
          Limits.zero_comp]; rfl
  | rel_comm_F hfar r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_comm_E hfar r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.eDiv _ s k) (FreeDotUqGl.eDiv _ r _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..),
      ladderToDot_if_comp_eq (by ext x; simp; ring)
        (FreeDotUqGl.eDiv _ r k) (FreeDotUqGl.eDiv _ s _) _ _
        (fun _ ↦ ladderToDot_rungF_hom ..) (fun _ ↦ ladderToDot_rungF_hom ..), hz]
  | rel_comm_E hfar r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_comm_F hfar r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.fDiv _ s k) (FreeDotUqGl.fDiv _ r _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..),
      ladderToDot_if_comp_eq (by ext x; simp; ring)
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
    symm; change ((ladderToDotNBounded K q m n).map (LadderCat.rungF _ _ _ _ _)).hom ≫
      ((ladderToDotNBounded K q m n).map (eqToHom _)).hom = _
    rw [ladderToDot_rungF_hom, ladderToDotNBounded_eqToHom (by ext x; simp; ring)]; rfl
  | rel_div_E i r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_smul]; apply ObjectProperty.hom_ext
    have hz := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_smul, Functor.map_comp] using
        toDotSubQuot_dotRel_zero (K := K) (q := q) (n := n) (DotRelPred.rel_div_F i r s k))
    rw [ladderToDot_if_comp (FreeDotUqGl.fDiv i r k) (FreeDotUqGl.fDiv i s _) _ _
        (fun _ ↦ ladderToDot_rungE_hom ..) (fun _ ↦ ladderToDot_rungE_hom ..)]
    simp only [Functor.map_comp]; rw [hz]; refine congrArg (qBinom q ((r + s : ℕ) : ℤ) r • ·) ?_
    symm; change ((ladderToDotNBounded K q m n).map (LadderCat.rungE _ _ _ _ _)).hom ≫
      ((ladderToDotNBounded K q m n).map (eqToHom _)).hom = _
    rw [ladderToDot_rungE_hom, ladderToDotNBounded_eqToHom (by ext x; simp; ring)]; rfl

/-- Induced functor `LadderQuot K q m n ⥤ DotUqGlNBounded K q m n`. -/
@[expose] def ladderQuotToDotNBounded (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderQuot K q m n ⥤ DotUqGlNBounded K q m n :=
  LinearIdealQuot.lift (K := K) (LadderRelPred K q m n) (ladderToDotNBounded K q m n)
    (fun h ↦ ladderToDotNBounded_vanishes q m n h)

private def dotToZeroObj (K : Type u) [Field K] (q : K) (m n : ℕ) (k : GlWeight m) :
    ZeroAdjoin (LadderQuot K q m n) :=
  if hk : IsNBounded n k then ZeroAdjoin.of ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk))
  else ZeroAdjoin.zeroObj

private theorem dotToZeroObj_of {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k : GlWeight m} (hk : IsNBounded n k) :
    dotToZeroObj K q m n k =
      ZeroAdjoin.of ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk)) :=
  dite_eq_left_of_eq_true (eq_true hk)

private theorem dotToZeroObj_none {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k : GlWeight m} (hk : ¬ IsNBounded n k) :
    dotToZeroObj K q m n k = ZeroAdjoin.zeroObj :=
  dite_eq_right_of_eq_false (eq_false hk)

private def dotToZeroLadderQuotData (K : Type u) [Field K] (q : K) (m n : ℕ) :
    FreeDotUqGl.LiftData K m (ZeroAdjoin (LadderQuot K q m n)) where
  obj k := dotToZeroObj K q m n k
  mapE i r k :=
    if hk : IsNBounded n k then
      if hl : IsNBounded n (k + r • simpleRoot i) then
        eqToHom (dotToZeroObj_of hk) ≫
        ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (LadderCat.rungF i r k hk hl)) ≫
        eqToHom (dotToZeroObj_of hl).symm
      else 0
    else 0
  mapF i r k :=
    if hk : IsNBounded n k then
      if hl : IsNBounded n (k - r • simpleRoot i) then
        eqToHom (dotToZeroObj_of hk) ≫
        ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (LadderCat.rungE i r k hk hl)) ≫
        eqToHom (dotToZeroObj_of hl).symm
      else 0
    else 0

private theorem dotToZeroLadderQuot_eqToHom {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k l : GlWeight m} (h : k = l) (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
        (eqToHom (congrArg FreeDotUqGl.ofWeight h)) =
      eqToHom (dotToZeroObj_of hk) ≫
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (eqToHom (ladder_ofWeight_eq h hk hl))) ≫
      eqToHom (dotToZeroObj_of hl).symm := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, ZeroAdjoin.ofHom_id, Category.id_comp,
    eqToHom_trans]; rfl

private theorem dotToZero_mapE_conj {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    eqToHom (dotToZeroObj_of hk).symm ≫ (dotToZeroLadderQuotData K q m n).mapE i r k ≫
      eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (LadderCat.rungF i r k hk hl)) := by
  dsimp only [dotToZeroLadderQuotData]
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hl)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem dotToZero_mapF_conj {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    eqToHom (dotToZeroObj_of hk).symm ≫ (dotToZeroLadderQuotData K q m n).mapF i r k ≫
      eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (LadderCat.rungE i r k hk hl)) := by
  dsimp only [dotToZeroLadderQuotData]
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hl)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem dotToZero_mapE_zero {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hl : ¬ IsNBounded n (k + r • simpleRoot i)) :
    (dotToZeroLadderQuotData K q m n).mapE i r k = 0 := by
  dsimp only [dotToZeroLadderQuotData]; by_cases hk : IsNBounded n k
  · rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_right_of_eq_false (eq_false hl)]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hk)]; rfl

private theorem dotToZero_mapF_zero {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hl : ¬ IsNBounded n (k - r • simpleRoot i)) :
    (dotToZeroLadderQuotData K q m n).mapF i r k = 0 := by
  dsimp only [dotToZeroLadderQuotData]; by_cases hk : IsNBounded n k
  · rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_right_of_eq_false (eq_false hl)]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hk)]; rfl

private theorem dotToZero_if_comp {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k mid l : GlWeight m} {hk : IsNBounded n k} {hl : IsNBounded n l}
    (fD : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n mid)
    (gD : dotToZeroObj K q m n mid ⟶ dotToZeroObj K q m n l)
    (fL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight mid hmid)
    (gL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight mid hmid ⟶ LadderCat.ofWeight l hl)
    (hf : ∀ hmid, eqToHom (dotToZeroObj_of hk).symm ≫ fD ≫ eqToHom (dotToZeroObj_of hmid) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (fL hmid)))
    (hg : ∀ hmid, eqToHom (dotToZeroObj_of hmid).symm ≫ gD ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (gL hmid)))
    (hf0 : ¬ IsNBounded n mid → fD = 0) :
    eqToHom (dotToZeroObj_of hk).symm ≫ (fD ≫ gD) ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (if hmid : IsNBounded n mid then fL hmid ≫ gL hmid else 0)) := by
  by_cases hmid : IsNBounded n mid
  · rw [dite_eq_left_of_eq_true (eq_true hmid), Functor.map_comp, ZeroAdjoin.ofHom_comp,
      ← hf hmid, ← hg hmid]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · rw [dite_eq_right_of_eq_false (eq_false hmid), Functor.map_zero, ZeroAdjoin.ofHom_zero,
      hf0 hmid]
    simp only [Limits.zero_comp, Limits.comp_zero]

private theorem dotToZero_if_comp_eq {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k mid l l' : GlWeight m} {hk : IsNBounded n k} {hl' : IsNBounded n l'} (heq : l = l')
    (fD : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n mid)
    (gD : dotToZeroObj K q m n mid ⟶ dotToZeroObj K q m n l)
    (fL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight mid hmid)
    (gL : ∀ hmid : IsNBounded n mid,
      LadderCat.ofWeight mid hmid ⟶ LadderCat.ofWeight l (by rwa [heq]))
    (hf : ∀ hmid, eqToHom (dotToZeroObj_of hk).symm ≫ fD ≫ eqToHom (dotToZeroObj_of hmid) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (fL hmid)))
    (hg : ∀ hmid,
      eqToHom (dotToZeroObj_of hmid).symm ≫ gD ≫ eqToHom (dotToZeroObj_of (by rwa [heq])) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (gL hmid)))
    (hf0 : ¬ IsNBounded n mid → fD = 0) :
    eqToHom (dotToZeroObj_of hk).symm ≫
      (fD ≫ gD ≫ (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
        (eqToHom (congrArg FreeDotUqGl.ofWeight heq))) ≫
      eqToHom (dotToZeroObj_of hl') =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (if hmid : IsNBounded n mid then
          fL hmid ≫ gL hmid ≫ eqToHom (ladder_ofWeight_eq heq (by rwa [heq]) hl')
        else 0)) := by
  have hl : IsNBounded n l := by rwa [heq]
  by_cases hmid : IsNBounded n mid
  · rw [dite_eq_left_of_eq_true (eq_true hmid), Functor.map_comp, Functor.map_comp,
      ZeroAdjoin.ofHom_comp, ZeroAdjoin.ofHom_comp, dotToZeroLadderQuot_eqToHom heq hl hl',
      ← hf hmid, ← hg hmid]
    dsimp only [FreeDotUqGl.lift, FreeDotUqGl.ofWeight, dotToZeroLadderQuotData]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  · rw [dite_eq_right_of_eq_false (eq_false hmid), Functor.map_zero, ZeroAdjoin.ofHom_zero,
      hf0 hmid]
    simp only [Limits.zero_comp, Limits.comp_zero]

private theorem zeroAdjoin_conj_sub {C : Type*} [Category* C] [Preadditive C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = ZeroAdjoin.of X') (hY : Y = ZeroAdjoin.of Y')
    {f g : X ⟶ Y}
    (h : eqToHom hX.symm ≫ f ≫ eqToHom hY = eqToHom hX.symm ≫ g ≫ eqToHom hY) :
    f - g = 0 :=
  ZeroAdjoin.eq_zero_of_conj hX hY (by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, sub_eq_zero]; exact h)

private theorem zeroAdjoin_conj_add {C : Type*} [Category* C] [Preadditive C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = ZeroAdjoin.of X') (hY : Y = ZeroAdjoin.of Y')
    (f g : X ⟶ Y) :
    eqToHom hX.symm ≫ (f + g) ≫ eqToHom hY =
      (eqToHom hX.symm ≫ f ≫ eqToHom hY) + (eqToHom hX.symm ≫ g ≫ eqToHom hY) := by
  rw [Preadditive.add_comp, Preadditive.comp_add]

private theorem dotToZero_if_comp3 {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k m1 m2 l : GlWeight m} {hk : IsNBounded n k} {hl : IsNBounded n l}
    (fD : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n m1)
    (gD : dotToZeroObj K q m n m1 ⟶ dotToZeroObj K q m n m2)
    (hD : dotToZeroObj K q m n m2 ⟶ dotToZeroObj K q m n l)
    (fL : ∀ hm1 : IsNBounded n m1, LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight m1 hm1)
    (gL : ∀ (hm1 : IsNBounded n m1) (hm2 : IsNBounded n m2),
      LadderCat.ofWeight m1 hm1 ⟶ LadderCat.ofWeight m2 hm2)
    (hL : ∀ hm2 : IsNBounded n m2, LadderCat.ofWeight m2 hm2 ⟶ LadderCat.ofWeight l hl)
    (hf : ∀ hm1, eqToHom (dotToZeroObj_of hk).symm ≫ fD ≫ eqToHom (dotToZeroObj_of hm1) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (fL hm1)))
    (hg : ∀ hm1 hm2, eqToHom (dotToZeroObj_of hm1).symm ≫ gD ≫ eqToHom (dotToZeroObj_of hm2) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (gL hm1 hm2)))
    (hh : ∀ hm2, eqToHom (dotToZeroObj_of hm2).symm ≫ hD ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (hL hm2)))
    (hf0 : ¬ IsNBounded n m1 → fD = 0) (hg0 : ¬ IsNBounded n m2 → gD = 0) :
    eqToHom (dotToZeroObj_of hk).symm ≫ (fD ≫ gD ≫ hD) ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (if h1 : IsNBounded n m1 ∧ IsNBounded n m2 then fL h1.1 ≫ gL h1.1 h1.2 ≫ hL h1.2
        else 0)) := by
  by_cases h1 : IsNBounded n m1 ∧ IsNBounded n m2
  · rw [dite_eq_left_of_eq_true (eq_true h1), Functor.map_comp, Functor.map_comp,
      ZeroAdjoin.ofHom_comp, ZeroAdjoin.ofHom_comp, ← hf h1.1, ← hg h1.1 h1.2, ← hh h1.2]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · rw [dite_eq_right_of_eq_false (eq_false h1), Functor.map_zero, ZeroAdjoin.ofHom_zero]
    by_cases h1a : IsNBounded n m1
    · rw [hg0 (fun h ↦ h1 ⟨h1a, h⟩)]; simp only [Limits.zero_comp, Limits.comp_zero]
    · rw [hf0 h1a]; simp only [Limits.zero_comp, Limits.comp_zero]

private theorem zeroAdjoin_conj_sum {C : Type*} [Category* C] [Preadditive C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = ZeroAdjoin.of X') (hY : Y = ZeroAdjoin.of Y')
    {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    eqToHom hX.symm ≫ (∑ t ∈ s, f t) ≫ eqToHom hY =
      ∑ t ∈ s, eqToHom hX.symm ≫ f t ≫ eqToHom hY := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum]

private theorem zeroAdjoin_conj_smul {K : Type*} [Semiring K] {C : Type*} [Category* C]
    [Preadditive C] [Linear K C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = ZeroAdjoin.of X') (hY : Y = ZeroAdjoin.of Y')
    (c : K) (f : X ⟶ Y) :
    eqToHom hX.symm ≫ (c • f) ≫ eqToHom hY = c • (eqToHom hX.symm ≫ f ≫ eqToHom hY) := by
  rw [Linear.smul_comp, Linear.comp_smul]

private theorem dotToZero_comp_eq {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k l l' : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l) (hl' : IsNBounded n l')
    (heq : l = l') (fD : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n l)
    (fL : LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight l hl)
    (hf : eqToHom (dotToZeroObj_of hk).symm ≫ fD ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map fL)) :
    eqToHom (dotToZeroObj_of hk).symm ≫
      (fD ≫ (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
        (eqToHom (congrArg FreeDotUqGl.ofWeight heq))) ≫
      eqToHom (dotToZeroObj_of hl') =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (fL ≫ eqToHom (ladder_ofWeight_eq heq hl hl'))) := by
  rw [Functor.map_comp, ZeroAdjoin.ofHom_comp, dotToZeroLadderQuot_eqToHom heq hl hl', ← hf]
  dsimp only [FreeDotUqGl.lift, FreeDotUqGl.ofWeight, dotToZeroLadderQuotData]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem dotToZeroLadderQuot_vanishes (K : Type u) [Field K] (q : K) (m n : ℕ)
    {X Y : FreeDotUqGl K m} {f : X ⟶ Y} (h : DotRelPred K q m f) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map f = 0 := by
  cases h with
  | eDiv_zero i k =>
    by_cases hk : IsNBounded n k
    · have hl : IsNBounded n (k + 0 • simpleRoot i) := by simpa using hk
      rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hk)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id] using
          toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rungF_zero (q := q) i k hk))
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, FreeDotUqGl.lift_map_eDiv]
      have hL := dotToZero_comp_eq hk hl hk (by simp)
        ((dotToZeroLadderQuotData K q m n).mapE i 0 k) (LadderCat.rungF i 0 k hk hl)
        (dotToZero_mapE_conj i 0 k hk hl)
      have hR : eqToHom (dotToZeroObj_of hk).symm ≫
          𝟙 (dotToZeroObj K q m n k) ≫ eqToHom (dotToZeroObj_of hk) =
          ZeroAdjoin.ofHom (𝟙 ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk))) := by
        simp only [Category.id_comp, eqToHom_trans, eqToHom_refl, ZeroAdjoin.ofHom_id]
      exact hL.trans ((congrArg ZeroAdjoin.ofHom hrel).trans hR.symm)
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | fDiv_zero i k =>
    by_cases hk : IsNBounded n k
    · have hl : IsNBounded n (k - 0 • simpleRoot i) := by simpa using hk
      rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hk)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id] using
          toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rungE_zero (q := q) i k hk))
      rw [Functor.map_comp, CategoryTheory.Functor.map_id, FreeDotUqGl.lift_map_fDiv]
      have hL := dotToZero_comp_eq hk hl hk (by simp)
        ((dotToZeroLadderQuotData K q m n).mapF i 0 k) (LadderCat.rungE i 0 k hk hl)
        (dotToZero_mapF_conj i 0 k hk hl)
      have hR : eqToHom (dotToZeroObj_of hk).symm ≫
          𝟙 (dotToZeroObj K q m n k) ≫ eqToHom (dotToZeroObj_of hk) =
          ZeroAdjoin.ofHom (𝟙 ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk))) := by
        simp only [Category.id_comp, eqToHom_trans, eqToHom_refl, ZeroAdjoin.ofHom_id]
      exact hL.trans ((congrArg ZeroAdjoin.ofHom hrel).trans hR.symm)
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | rel_switch i r s k =>
    by_cases hk : IsNBounded n k
    · by_cases hl : IsNBounded n (k - s • simpleRoot i + r • simpleRoot i)
      · rw [Functor.map_sub]
        apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
        have hrel := sub_eq_zero.mp (by
          simpa only [Functor.map_sub, Functor.map_sum] using
            toLinearQuot_map_eq_zero (K := K)
              (LadderRelPred.rel_switch (q := q) i r s k hk hl))
        rw [Functor.map_comp, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_eDiv]
        refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
          (fun h ↦ dotToZero_mapF_conj i s k hk h) (fun h ↦ dotToZero_mapE_conj i r _ h hl)
          (dotToZero_mapF_zero i s k)) ?_
        rw [hrel, Functor.map_sum]
        refine Eq.trans ?_ (zeroAdjoin_conj_sum (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
        rw [show ZeroAdjoin.ofHom (∑ t ∈ Finset.range (min r s + 1), _) =
            ∑ t ∈ Finset.range (min r s + 1), ZeroAdjoin.ofHom _ from by
              induction (Finset.range (min r s + 1)) using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, Finset.sum_insert ha, ZeroAdjoin.ofHom_add, ih]]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Functor.map_smul, Functor.map_smul, ZeroAdjoin.ofHom_smul]
        refine Eq.trans ?_
          (zeroAdjoin_conj_smul (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
        congr 1; symm
        by_cases ht1 : t ≤ r ∧ t ≤ s
        · rw [dite_eq_left_of_eq_true (eq_true ht1)]
          have heq : k + (r - t) • simpleRoot i - (s - t) • simpleRoot i =
              k - s • simpleRoot i + r • simpleRoot i := by
            ext j
            simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
            rw [Nat.cast_sub ht1.1, Nat.cast_sub ht1.2]; ring
          have hterm := dotToZero_if_comp_eq (hk := hk) (hl' := hl) heq
            ((dotToZeroLadderQuotData K q m n).mapE i (r - t) k)
            ((dotToZeroLadderQuotData K q m n).mapF i (s - t) _)
            (fun hmid ↦ LadderCat.rungF i (r - t) k hk hmid)
            (fun hmid ↦ LadderCat.rungE i (s - t) _ hmid (by rwa [heq]))
            (fun hmid ↦ dotToZero_mapE_conj i (r - t) k hk hmid)
            (fun hmid ↦ dotToZero_mapF_conj i (s - t) _ hmid (by rwa [heq]))
            (dotToZero_mapE_zero i (r - t) k)
          simp only [Functor.map_comp, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_fDiv]
          refine hterm.trans ?_; congr 2
          by_cases hmid : IsNBounded n (k + (r - t) • simpleRoot i)
          · have ht : t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i) :=
              ⟨ht1.1, ht1.2, hmid⟩
            rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hmid)]
          · have ht : ¬ (t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)) :=
              fun h ↦ hmid h.2.2
            rw [dite_eq_right_of_eq_false (eq_false ht),
              dite_eq_right_of_eq_false (eq_false hmid)]
        · have ht : ¬ (t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)) :=
            fun h ↦ ht1 ⟨h.1, h.2.1⟩
          rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht1)]
          simp only [Functor.map_zero, ZeroAdjoin.ofHom_zero]
          change eqToHom _ ≫ (0 : dotToZeroObj K q m n k ⟶ _) ≫ eqToHom _ = 0
          simp only [Limits.zero_comp, Limits.comp_zero]
      · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | @rel_comm_EF i j hne r s k =>
    by_cases hk : IsNBounded n k
    · by_cases hl : IsNBounded n (k - s • simpleRoot j + r • simpleRoot i)
      · rw [Functor.map_sub]
        apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
        have hrel := sub_eq_zero.mp (by
          simpa only [Functor.map_sub] using
            toLinearQuot_map_eq_zero (K := K)
              (LadderRelPred.rel_comm_EF (q := q) hne r s k hk hl))
        rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
          FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv]
        refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
          (fun h ↦ dotToZero_mapF_conj j s k hk h) (fun h ↦ dotToZero_mapE_conj i r _ h hl)
          (dotToZero_mapF_zero j s k)) ?_
        rw [hrel]
        exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
          (by ext x; simp; ring) _ _ _ _ (fun h ↦ dotToZero_mapE_conj i r k hk h)
          (fun h ↦ dotToZero_mapF_conj j s _ h _) (dotToZero_mapE_zero i r k)).symm
      · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | @rel_serre_E i j hadj k =>
    by_cases hk : IsNBounded n k
    · by_cases hl : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i)
      · rw [Functor.map_sub]
        apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
        have hrel := sub_eq_zero.mp (by
          simpa only [Functor.map_sub, Functor.map_add] using
            toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rel_serre_F (q := q) hadj k hk hl))
        rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
          FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv]
        refine Eq.trans (dotToZero_if_comp3 (hk := hk) (hl := hl) _ _ _ _ _ _
          (fun h ↦ dotToZero_mapE_conj i 1 k hk h)
          (fun h1 h2 ↦ dotToZero_mapE_conj j 1 _ h1 h2)
          (fun h ↦ dotToZero_mapE_conj i 1 _ h hl)
          (dotToZero_mapE_zero i 1 k) (dotToZero_mapE_zero j 1 _)) ?_
        rw [hrel, ZeroAdjoin.ofHom_add, Functor.map_add]
        refine Eq.trans ?_
          (zeroAdjoin_conj_add (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
        congr 1 <;>
          (rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
            FreeDotUqGl.lift_map_eDiv])
        · exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
            (by ext x; simp; ring) _ _ _ _ (fun h ↦ dotToZero_mapE_conj j 1 k hk h)
            (fun h ↦ dotToZero_mapE_conj i 2 _ h _) (dotToZero_mapE_zero j 1 k)).symm
        · exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
            (by ext x; simp; ring) _ _ _ _ (fun h ↦ dotToZero_mapE_conj i 2 k hk h)
            (fun h ↦ dotToZero_mapE_conj j 1 _ h _) (dotToZero_mapE_zero i 2 k)).symm
      · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | @rel_serre_F i j hadj k =>
    by_cases hk : IsNBounded n k
    · by_cases hl : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i)
      · rw [Functor.map_sub]
        apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
        have hrel := sub_eq_zero.mp (by
          simpa only [Functor.map_sub, Functor.map_add] using
            toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rel_serre_E (q := q) hadj k hk hl))
        rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_fDiv,
          FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv]
        refine Eq.trans (dotToZero_if_comp3 (hk := hk) (hl := hl) _ _ _ _ _ _
          (fun h ↦ dotToZero_mapF_conj i 1 k hk h)
          (fun h1 h2 ↦ dotToZero_mapF_conj j 1 _ h1 h2)
          (fun h ↦ dotToZero_mapF_conj i 1 _ h hl)
          (dotToZero_mapF_zero i 1 k) (dotToZero_mapF_zero j 1 _)) ?_
        rw [hrel, ZeroAdjoin.ofHom_add, Functor.map_add]
        refine Eq.trans ?_
          (zeroAdjoin_conj_add (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
        congr 1 <;>
          (rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_fDiv,
            FreeDotUqGl.lift_map_fDiv])
        · exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
            (by ext x; simp; ring) _ _ _ _ (fun h ↦ dotToZero_mapF_conj j 1 k hk h)
            (fun h ↦ dotToZero_mapF_conj i 2 _ h _) (dotToZero_mapF_zero j 1 k)).symm
        · exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
            (by ext x; simp; ring) _ _ _ _ (fun h ↦ dotToZero_mapF_conj i 2 k hk h)
            (fun h ↦ dotToZero_mapF_conj j 1 _ h _) (dotToZero_mapF_zero i 2 k)).symm
      · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | @rel_comm_E i j hfar r s k =>
    by_cases hk : IsNBounded n k
    · by_cases hl : IsNBounded n (k + s • simpleRoot j + r • simpleRoot i)
      · rw [Functor.map_sub]
        apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
        have hrel := sub_eq_zero.mp (by
          simpa only [Functor.map_sub] using
            toLinearQuot_map_eq_zero (K := K)
              (LadderRelPred.rel_comm_F (q := q) hfar r s k hk hl))
        rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
          FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv]
        refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
          (fun h ↦ dotToZero_mapE_conj j s k hk h) (fun h ↦ dotToZero_mapE_conj i r _ h hl)
          (dotToZero_mapE_zero j s k)) ?_
        rw [hrel]
        exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
          (by ext x; simp; ring) _ _ _ _ (fun h ↦ dotToZero_mapE_conj i r k hk h)
          (fun h ↦ dotToZero_mapE_conj j s _ h _) (dotToZero_mapE_zero i r k)).symm
      · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | @rel_comm_F i j hfar r s k =>
    by_cases hk : IsNBounded n k
    · by_cases hl : IsNBounded n (k - s • simpleRoot j - r • simpleRoot i)
      · rw [Functor.map_sub]
        apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
        have hrel := sub_eq_zero.mp (by
          simpa only [Functor.map_sub] using
            toLinearQuot_map_eq_zero (K := K)
              (LadderRelPred.rel_comm_E (q := q) hfar r s k hk hl))
        rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_fDiv,
          FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv]
        refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
          (fun h ↦ dotToZero_mapF_conj j s k hk h) (fun h ↦ dotToZero_mapF_conj i r _ h hl)
          (dotToZero_mapF_zero j s k)) ?_
        rw [hrel]
        exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
          (by ext x; simp; ring) _ _ _ _ (fun h ↦ dotToZero_mapF_conj i r k hk h)
          (fun h ↦ dotToZero_mapF_conj j s _ h _) (dotToZero_mapF_zero i r k)).symm
      · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | rel_div_E i r s k =>
    by_cases hk : IsNBounded n k
    · by_cases hl : IsNBounded n (k + r • simpleRoot i + s • simpleRoot i)
      · rw [Functor.map_sub]
        apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
        have hrel := sub_eq_zero.mp (by
          simpa only [Functor.map_sub, Functor.map_smul] using
            toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rel_div_F (q := q) i r s k hk hl))
        rw [Functor.map_comp, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv]
        refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
          (fun h ↦ dotToZero_mapE_conj i r k hk h) (fun h ↦ dotToZero_mapE_conj i s _ h hl)
          (dotToZero_mapE_zero i r k)) ?_
        rw [hrel, ZeroAdjoin.ofHom_smul, Functor.map_smul]
        refine Eq.trans ?_
          (zeroAdjoin_conj_smul (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
        congr 1; symm
        have heq : k + (r + s) • simpleRoot i =
            k + r • simpleRoot i + s • simpleRoot i := by ext x; simp; ring
        have hl' : IsNBounded n (k + (r + s) • simpleRoot i) := by rwa [heq]
        rw [Functor.map_comp, FreeDotUqGl.lift_map_eDiv]
        exact dotToZero_comp_eq hk hl' hl heq
          ((dotToZeroLadderQuotData K q m n).mapE i (r + s) k)
          (LadderCat.rungF i (r + s) k hk hl') (dotToZero_mapE_conj i (r + s) k hk hl')
      · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  | rel_div_F i r s k =>
    by_cases hk : IsNBounded n k
    · by_cases hl : IsNBounded n (k - r • simpleRoot i - s • simpleRoot i)
      · rw [Functor.map_sub]
        apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
        have hrel := sub_eq_zero.mp (by
          simpa only [Functor.map_sub, Functor.map_smul] using
            toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rel_div_E (q := q) i r s k hk hl))
        rw [Functor.map_comp, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv]
        refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
          (fun h ↦ dotToZero_mapF_conj i r k hk h) (fun h ↦ dotToZero_mapF_conj i s _ h hl)
          (dotToZero_mapF_zero i r k)) ?_
        rw [hrel, ZeroAdjoin.ofHom_smul, Functor.map_smul]
        refine Eq.trans ?_
          (zeroAdjoin_conj_smul (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
        congr 1; symm
        have heq : k - (r + s) • simpleRoot i =
            k - r • simpleRoot i - s • simpleRoot i := by ext x; simp; ring
        have hl' : IsNBounded n (k - (r + s) • simpleRoot i) := by rwa [heq]
        rw [Functor.map_comp, FreeDotUqGl.lift_map_fDiv]
        exact dotToZero_comp_eq hk hl' hl heq
          ((dotToZeroLadderQuotData K q m n).mapF i (r + s) k)
          (LadderCat.rungE i (r + s) k hk hl') (dotToZero_mapF_conj i (r + s) k hk hl')
      · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
    · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

/-- Inverse functor `DotUqGlNBounded K q m n ⥤ LadderQuot K q m n`. -/
def dotNBoundedToLadderQuot (K : Type u) [Field K] (q : K) (m n : ℕ) :
    DotUqGlNBounded K q m n ⥤ LadderQuot K q m n :=
  let Fdot : DotUqGl K q m ⥤ ZeroAdjoin (LadderQuot K q m n) :=
    DotUqGl.lift (dotToZeroLadderQuotData K q m n) (dotToZeroLadderQuot_vanishes K q m n)
  let Ftrunc : DotUqGlTrunc K q m n ⥤ ZeroAdjoin (LadderQuot K q m n) :=
    DotUqGlSubQuot.lift (IsNBounded n) Fdot fun k hk ↦ by
      rw [Fdot.map_id]
      exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  ZeroAdjoin.restrictFull Ftrunc (isNBoundedObjProp K q m n)
    (fun X ↦ (toLadderQuot K q m n).obj (LadderCat.ofWeight (dotTruncWeight X.obj) X.property))
    (fun X ↦ dotToZeroObj_of X.property)

instance dotNBoundedToLadderQuot_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (dotNBoundedToLadderQuot K q m n).Additive := ZeroAdjoin.restrictFull_additive _ _ _ _
instance dotNBoundedToLadderQuot_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (dotNBoundedToLadderQuot K q m n).Linear K := ZeroAdjoin.restrictFull_linear (K := K) _ _ _ _
instance ladderQuotToDotNBounded_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotToDotNBounded K q m n).Additive := LinearIdealQuot.lift_additive (K := K) _ _ _
instance ladderQuotToDotNBounded_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotToDotNBounded K q m n).Linear K := LinearIdealQuot.lift_linear (K := K) _ _ _

private theorem dotNBoundedToLadderQuot_map_eDiv {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    (dotNBoundedToLadderQuot K q m n).map
      (ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
        ((toDotUqGl K q m).map (FreeDotUqGl.eDiv i r k))) :
        DotUqGlNBounded.ofWeight k hk ⟶ DotUqGlNBounded.ofWeight (k + r • simpleRoot i) hl) =
      (toLadderQuot K q m n).map (LadderCat.rungF i r k hk hl) := by
  dsimp only [dotNBoundedToLadderQuot, ZeroAdjoin.restrictFull, DotUqGlSubQuot.lift]
  change ZeroAdjoin.unofHom (eqToHom (dotToZeroObj_of hk).symm ≫
    (DotUqGl.lift (dotToZeroLadderQuotData K q m n) (dotToZeroLadderQuot_vanishes K q m n)).map
      (DotUqGl.eDiv i r k) ≫ eqToHom (dotToZeroObj_of hl)) = _
  rw [DotUqGl.lift_map_eDiv]
  exact congrArg ZeroAdjoin.unofHom (dotToZero_mapE_conj i r k hk hl)

private theorem dotNBoundedToLadderQuot_map_fDiv {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    (dotNBoundedToLadderQuot K q m n).map
      (ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
        ((toDotUqGl K q m).map (FreeDotUqGl.fDiv i r k))) :
        DotUqGlNBounded.ofWeight k hk ⟶ DotUqGlNBounded.ofWeight (k - r • simpleRoot i) hl) =
      (toLadderQuot K q m n).map (LadderCat.rungE i r k hk hl) := by
  dsimp only [dotNBoundedToLadderQuot, ZeroAdjoin.restrictFull, DotUqGlSubQuot.lift]
  change ZeroAdjoin.unofHom (eqToHom (dotToZeroObj_of hk).symm ≫
    (DotUqGl.lift (dotToZeroLadderQuotData K q m n) (dotToZeroLadderQuot_vanishes K q m n)).map
      (DotUqGl.fDiv i r k) ≫ eqToHom (dotToZeroObj_of hl)) = _
  rw [DotUqGl.lift_map_fDiv]
  exact congrArg ZeroAdjoin.unofHom (dotToZero_mapF_conj i r k hk hl)

/-- **Proposition 5.1.2 (`prop:LaddertoU`)**: the quotient of the ladder category $\mathrm{Lad}_m^n$
by relations (5.1)–(5.5) (together with mirrors and distant-rung isotopy) is equivalent to
`DotUqGlNBounded K q m n`. -/
def ladderQuotEquivDotNBounded (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderQuot K q m n ≌ DotUqGlNBounded K q m n where
  functor := ladderQuotToDotNBounded K q m n
  inverse := dotNBoundedToLadderQuot K q m n
  unitIso := NatIso.ofComponents
    (fun X ↦ eqToIso (by rcases X with ⟨⟨⟨k, hk⟩⟩⟩; rfl))
    (fun {X Y} f ↦ by
      obtain ⟨f0, rfl⟩ := (toLadderQuot K q m n).map_surjective f
      rcases X with ⟨⟨⟨kX, hkX⟩⟩⟩; rcases Y with ⟨⟨⟨kY, hkY⟩⟩⟩
      let toH : (Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) ⟨kY, hkY⟩ →₀ K) →
          (LadderCat.ofWeight kX hkX ⟶ (LadderCat.ofWeight kY hkY : LadderCat K m n)) := fun g ↦ g
      suffices h : ∀ g, (toLadderQuot K q m n).map (toH g) =
          (dotNBoundedToLadderQuot K q m n).map ((ladderToDotNBounded K q m n).map (toH g)) by
        exact (Category.comp_id _).trans ((h f0).trans (Category.id_comp _).symm)
      intro g
      induction g using Finsupp.induction_linear with
      | zero =>
        have hz : toH 0 = 0 := rfl
        rw [hz, Functor.map_zero, Functor.map_zero, Functor.map_zero]; rfl
      | add f₁ f₂ h1 h2 =>
        have hadd : toH (f₁ + f₂) = toH f₁ + toH f₂ := rfl
        rw [hadd, Functor.map_add, Functor.map_add, Functor.map_add, h1, h2]; rfl
      | single p c =>
        have hsc : toH (Finsupp.single p c) = c • toH (Finsupp.single p 1) := by
          change Finsupp.single p c = c • (Finsupp.single p (1 : K))
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hsc, Functor.map_smul, Functor.map_smul, Functor.map_smul]; congr 1
        change (toLadderQuot K q m n).map (LadderCat.ofPath p) =
          (dotNBoundedToLadderQuot K q m n).map
            ((ladderToDotNBounded K q m n).map (LadderCat.ofPath p))
        clear c hsc toH f0
        have hp_all : ∀ (Z : LadderVertex m n)
            (q' : Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) Z),
            (toLadderQuot K q m n).map (LadderCat.ofPath q') =
              (dotNBoundedToLadderQuot K q m n).map
                ((ladderToDotNBounded K q m n).map (LadderCat.ofPath q')) := by
          intro Z q'
          induction q' with
          | nil =>
            have h1 : LadderCat.ofPath (K := K)
                (Quiver.Path.nil : Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) ⟨kX, hkX⟩) =
                𝟙 (⟨⟨kX, hkX⟩⟩ : LadderCat K m n) := rfl
            rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              CategoryTheory.Functor.map_id]
            rfl
          | cons q' a ih =>
            have hcomp : LadderCat.ofPath (K := K) (q'.cons a) =
                LadderCat.ofPath (K := K) q' ≫ LadderCat.ofPath (K := K) (Quiver.Hom.toPath a) := by
              change Finsupp.single (q'.cons a) 1 = ladderPathComp (Finsupp.single q' 1)
                (Finsupp.single (Quiver.Hom.toPath a) 1)
              rw [ladderPathComp_single, one_mul]; rfl
            rw [hcomp, Functor.map_comp, Functor.map_comp, Functor.map_comp, ih]
            congr 1
            cases a with
            | rungF i r k hk hl =>
              have h2 : (ladderToDotNBounded K q m n).map
                  (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungF i r k hk hl))) =
                  ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                    ((toDotUqGl K q m).map (FreeDotUqGl.eDiv i r k))) :=
                ObjectProperty.hom_ext _ (ladderToDot_rungF_hom i r k hk hl)
              rw [h2]; exact (dotNBoundedToLadderQuot_map_eDiv i r k hk hl).symm
            | rungE i r k hk hl =>
              have h2 : (ladderToDotNBounded K q m n).map
                  (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungE i r k hk hl))) =
                  ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                    ((toDotUqGl K q m).map (FreeDotUqGl.fDiv i r k))) :=
                ObjectProperty.hom_ext _ (ladderToDot_rungE_hom i r k hk hl)
              rw [h2]; exact (dotNBoundedToLadderQuot_map_fDiv i r k hk hl).symm
        exact hp_all ⟨kY, hkY⟩ p)
  counitIso := NatIso.ofComponents
    (fun X ↦ eqToIso (by rcases X with ⟨⟨⟨⟨⟨k⟩⟩⟩⟩, hk⟩; rfl))
    (fun {X Y} f ↦ by
      rcases X with ⟨⟨⟨⟨⟨kX⟩⟩⟩⟩, hkX⟩
      rcases Y with ⟨⟨⟨⟨⟨kY⟩⟩⟩⟩, hkY⟩
      dsimp only [isNBoundedObjProp, dotTruncWeight] at hkX hkY
      obtain ⟨f1, hf1⟩ := (toDotSubQuot K q m (IsNBounded n)).map_surjective f.hom
      obtain ⟨f0, rfl⟩ := (toDotUqGl K q m).map_surjective f1
      have hf : f = ObjectProperty.homMk
          ((toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map f0)) :=
        ObjectProperty.hom_ext _ hf1.symm
      rw [hf]
      let toD : (Quiver.Path (⟨kX⟩ : DotVertex m) ⟨kY⟩ →₀ K) →
          (DotUqGlNBounded.ofWeight kX hkX ⟶
            (DotUqGlNBounded.ofWeight kY hkY : DotUqGlNBounded K q m n)) := fun g ↦
        ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
          ((toDotUqGl K q m).map (g : FreeDotUqGl.ofWeight kX ⟶ FreeDotUqGl.ofWeight kY)))
      suffices h : ∀ g, (ladderQuotToDotNBounded K q m n).map
          ((dotNBoundedToLadderQuot K q m n).map (toD g)) = toD g by
        exact (Category.comp_id _).trans ((h f0).trans (Category.id_comp _).symm)
      clear f hf hf1 f0
      intro g
      induction g using Finsupp.induction_linear with
      | zero =>
        have hz : toD 0 = 0 := ObjectProperty.hom_ext _ (by simp [toD]; rfl)
        rw [hz, Functor.map_zero, Functor.map_zero]; rfl
      | add f₁ f₂ h1 h2 =>
        have hmk : toD (f₁ + f₂) = toD f₁ + toD f₂ := ObjectProperty.hom_ext _ (by
          change (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map
            ((f₁ : FreeDotUqGl.ofWeight kX ⟶ FreeDotUqGl.ofWeight kY) + f₂)) = _
          rw [Functor.map_add, Functor.map_add]; rfl)
        rw [hmk, Functor.map_add, Functor.map_add, h1, h2]; rfl
      | single p c =>
        have hmk : toD (Finsupp.single p c) = c • toD (FreeDotUqGl.ofPath p) :=
          ObjectProperty.hom_ext _ (by
            have hsc : (Finsupp.single p c : FreeDotUqGl.ofWeight kX ⟶ FreeDotUqGl.ofWeight kY) =
                c • FreeDotUqGl.ofPath p := by
              change Finsupp.single p c = c • Finsupp.single p 1; simp
            change (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map
              (Finsupp.single p c : FreeDotUqGl.ofWeight kX ⟶ FreeDotUqGl.ofWeight kY)) = _
            rw [hsc, Functor.map_smul, Functor.map_smul]; rfl)
        rw [hmk, Functor.map_smul, Functor.map_smul]; congr 1
        clear c hmk
        let mkP : ∀ {Z : DotVertex m} (hZ : IsNBounded n Z.weight),
            Quiver.Path (⟨kX⟩ : DotVertex m) Z →
              (DotUqGlNBounded.ofWeight kX hkX ⟶
                (DotUqGlNBounded.ofWeight Z.weight hZ : DotUqGlNBounded K q m n)) :=
          fun hZ q' ↦ ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
            ((toDotUqGl K q m).map (FreeDotUqGl.ofPath q')))
        have hp_all : ∀ (Z : DotVertex m) (hZ : IsNBounded n Z.weight)
            (q' : Quiver.Path (⟨kX⟩ : DotVertex m) Z),
            (ladderQuotToDotNBounded K q m n).map
              ((dotNBoundedToLadderQuot K q m n).map (mkP hZ q')) = mkP hZ q' := by
          intro Z hZ q'
          induction q' with
          | nil =>
            have h1 : mkP hkX Quiver.Path.nil = 𝟙 _ := ObjectProperty.hom_ext _ (by
              change (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map (𝟙 _)) = 𝟙 _
              simp)
            rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; exact h1.symm
          | cons q' a ih =>
            rename_i mid Z'
            have hcomp : FreeDotUqGl.ofPath (K := K) (q'.cons a) =
                FreeDotUqGl.ofPath q' ≫ FreeDotUqGl.ofPath (Quiver.Hom.toPath a) := by
              change Finsupp.single (q'.cons a) 1 = pathCompFinsupp (Finsupp.single q' 1)
                (Finsupp.single (Quiver.Hom.toPath a) 1)
              rw [pathCompFinsupp_single, one_mul]; rfl
            by_cases hmid : IsNBounded n mid.weight
            · have hstep : mkP hZ (q'.cons a) = mkP hmid q' ≫
                  (ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                    ((toDotUqGl K q m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath a)))) :
                    DotUqGlNBounded.ofWeight mid.weight hmid ⟶
                      DotUqGlNBounded.ofWeight Z'.weight hZ) := ObjectProperty.hom_ext _ (by
                change (toDotSubQuot K q m (IsNBounded n)).map
                  ((toDotUqGl K q m).map (FreeDotUqGl.ofPath (q'.cons a))) = _
                rw [hcomp, Functor.map_comp, Functor.map_comp]; rfl)
              rw [hstep, Functor.map_comp, Functor.map_comp, ih hmid]
              congr 1
              have harrow : ∀ {A B : DotVertex m} (e : A ⟶ B)
                  (hA : IsNBounded n A.weight) (hB : IsNBounded n B.weight),
                  (ladderQuotToDotNBounded K q m n).map ((dotNBoundedToLadderQuot K q m n).map
                    (ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                      ((toDotUqGl K q m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath e)))) :
                      DotUqGlNBounded.ofWeight A.weight hA ⟶
                        DotUqGlNBounded.ofWeight B.weight hB)) =
                    ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                      ((toDotUqGl K q m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath e)))) := by
                intro A B e hA hB; rcases A with ⟨kA⟩; rcases B with ⟨kB⟩
                cases e with
                | genE i r =>
                  exact (congrArg (ladderQuotToDotNBounded K q m n).map
                    (dotNBoundedToLadderQuot_map_eDiv i r kA hA hB)).trans
                    (ObjectProperty.hom_ext _ (ladderToDot_rungF_hom i r kA hA hB))
                | genF i r =>
                  exact (congrArg (ladderQuotToDotNBounded K q m n).map
                    (dotNBoundedToLadderQuot_map_fDiv i r kA hA hB)).trans
                    (ObjectProperty.hom_ext _ (ladderToDot_rungE_hom i r kA hA hB))
              exact harrow a hmid hZ
            · have hz : mkP hZ (q'.cons a) = 0 := ObjectProperty.hom_ext _ (by
                change (toDotSubQuot K q m (IsNBounded n)).map
                  ((toDotUqGl K q m).map (FreeDotUqGl.ofPath (q'.cons a))) = 0
                rw [hcomp, Functor.map_comp, Functor.map_comp]
                exact toDotSubQuot_comp_eq_zero_of_not_isNBounded hmid _ _)
              rw [hz, Functor.map_zero, Functor.map_zero]; rfl
        exact hp_all ⟨kY⟩ hkY p)
  functor_unitIso_comp X := by
    rcases X with ⟨⟨⟨k, hk⟩⟩⟩
    change (ladderQuotToDotNBounded K q m n).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp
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
end LadderCatSection
end Papers.arxiv_1210_6437
