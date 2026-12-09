/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Papers.arxiv_1210_6437.GlWeights
public import Papers.arxiv_1210_6437.QuantumBinomial

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lusztig's Idempotent Quantum Group $\dot{U}(\mathfrak{gl}_m)$ and Finite-Weight Algebras

Formalizes §4.1 and the finite-weight algebra setup of §4.4 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

1. Lusztig's idempotent category $\dot{U}(\mathfrak{gl}_m)$ (`DotUqGl K q m`) with relations
   (4.1)–(4.5), its $n$-bounded quotient $\dot{U}^n(\mathfrak{gl}_m)$ (`DotUqGlTrunc K q m n`),
   and its dominance quotient $\dot{U}(\mathfrak{gl}_m)/I_\lambda$ (`DotUqGlQuot K q m lam`).
2. The ring-level finite-weight algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$
   (`DotAlgRing R u S`) over an arbitrary commutative ring `R` and unit `u : Rˣ`, base change
   `DotAlgRing.mapRingHom`, and triangular straightening (`DotAlgRing.moduleFinite`).
3. The categorical matrix algebras `DotAlgOfFinset`, `DotAlgQuot`, and `DotAlgTrunc`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Lusztig's Idempotent Category $\dot{U}(\mathfrak{gl}_m)$ and Quotients -/

section DotUqGlCat

/-- Generating quiver arrows for $\dot{U}(\mathfrak{gl}_m)$: divided-power generators
$E_i^{(r)} \mathbf{1}_{\underline{k}}$ and $F_i^{(r)} \mathbf{1}_{\underline{k}}$. -/
inductive DotArrow (m : ℕ) : GlWeight m → GlWeight m → Type
  | genE (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
      DotArrow m k (k + r • simpleRoot i)
  | genF (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
      DotArrow m k (k - r • simpleRoot i)

/-- Quiver vertex wrapper on `GlWeight m` for `DotArrow m`. -/
structure DotVertex (m : ℕ) where
  /-- Underlying $\mathfrak{gl}_m$-weight. -/
  weight : GlWeight m
  deriving DecidableEq

instance instQuiverDotVertex (m : ℕ) : Quiver (DotVertex m) where
  Hom X Y := DotArrow m X.weight Y.weight

/-- Objects of the free $K$-linear category on the generating quiver of $\dot{U}(\mathfrak{gl}_m)$.
Wrapped distinctly from `DotVertex m` so the `Category` and `Quiver` instances do not collide. -/
structure FreeDotUqGl (K : Type u) [Field K] (m : ℕ) where
  /-- Underlying quiver vertex. -/
  vertex : DotVertex m

instance instDecidableEqFreeDotUqGl (K : Type u) [Field K] (m : ℕ) :
    DecidableEq (FreeDotUqGl K m) := fun a b ↦
  decidable_of_iff (a.vertex = b.vertex)
    ⟨fun h ↦ by cases a; cases b; cases h; rfl, fun h ↦ by cases h; rfl⟩

/-- Path composition bilinearly extended to `Finsupp`. -/
def pathCompFinsupp {K : Type u} [Field K] {m : ℕ} {X Y Z : DotVertex m}
    (f : Quiver.Path X Y →₀ K) (g : Quiver.Path Y Z →₀ K) : Quiver.Path X Z →₀ K :=
  f.sum fun p a ↦ g.sum fun q b ↦ Finsupp.single (p.comp q) (a * b)

theorem pathCompFinsupp_single {K : Type u} [Field K] {m : ℕ} {X Y Z : DotVertex m}
    (p : Quiver.Path X Y) (q : Quiver.Path Y Z) (a b : K) :
    pathCompFinsupp (Finsupp.single p a) (Finsupp.single q b) =
      Finsupp.single (p.comp q) (a * b) := by
  simp [pathCompFinsupp]

theorem pathCompFinsupp_add_left {K : Type u} [Field K] {m : ℕ} {X Y Z : DotVertex m}
    (f₁ f₂ : Quiver.Path X Y →₀ K) (g : Quiver.Path Y Z →₀ K) :
    pathCompFinsupp (f₁ + f₂) g = pathCompFinsupp f₁ g + pathCompFinsupp f₂ g := by
  unfold pathCompFinsupp
  rw [Finsupp.sum_add_index']
  · intro p; simp
  · intro p a b; rw [← Finsupp.sum_add]; congr 1; funext q c; rw [add_mul, Finsupp.single_add]

theorem pathCompFinsupp_add_right {K : Type u} [Field K] {m : ℕ} {X Y Z : DotVertex m}
    (f : Quiver.Path X Y →₀ K) (g₁ g₂ : Quiver.Path Y Z →₀ K) :
    pathCompFinsupp f (g₁ + g₂) = pathCompFinsupp f g₁ + pathCompFinsupp f g₂ := by
  unfold pathCompFinsupp
  rw [← Finsupp.sum_add]
  congr 1; funext p a
  rw [Finsupp.sum_add_index']
  · intro q; simp
  · intro q b c; rw [mul_add, Finsupp.single_add]

theorem pathCompFinsupp_smul_left {K : Type u} [Field K] {m : ℕ} {X Y Z : DotVertex m}
    (c : K) (f : Quiver.Path X Y →₀ K) (g : Quiver.Path Y Z →₀ K) :
    pathCompFinsupp (c • f) g = c • pathCompFinsupp f g := by
  unfold pathCompFinsupp
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  congr 1; funext p a
  rw [Finsupp.smul_sum]
  congr 1; funext q b
  rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem pathCompFinsupp_smul_right {K : Type u} [Field K] {m : ℕ} {X Y Z : DotVertex m}
    (f : Quiver.Path X Y →₀ K) (c : K) (g : Quiver.Path Y Z →₀ K) :
    pathCompFinsupp f (c • g) = c • pathCompFinsupp f g := by
  unfold pathCompFinsupp
  rw [Finsupp.smul_sum]
  congr 1; funext p a
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  congr 1; funext q b
  rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_left_comm]

instance instCategoryFreeDotUqGl (K : Type u) [Field K] (m : ℕ) :
    Category.{u} (FreeDotUqGl K m) where
  Hom X Y := Quiver.Path X.vertex Y.vertex →₀ K
  id X := Finsupp.single Quiver.Path.nil 1
  comp f g := pathCompFinsupp f g
  id_comp {X Y} f := by
    induction f using Finsupp.induction_linear with
    | zero => simp [pathCompFinsupp]
    | add f₁ f₂ h1 h2 => rw [pathCompFinsupp_add_right, h1, h2]
    | single q b => rw [pathCompFinsupp_single, Quiver.Path.nil_comp, one_mul]
  comp_id {X Y} f := by
    induction f using Finsupp.induction_linear with
    | zero => simp [pathCompFinsupp]
    | add f₁ f₂ h1 h2 => rw [pathCompFinsupp_add_left, h1, h2]
    | single p a => rw [pathCompFinsupp_single, Quiver.Path.comp_nil, mul_one]
  assoc {W X Y Z} f g h := by
    induction f using Finsupp.induction_linear with
    | zero => simp [pathCompFinsupp]
    | add f₁ f₂ ih1 ih2 => simp only [pathCompFinsupp_add_left, ih1, ih2]
    | single p a =>
      induction g using Finsupp.induction_linear with
      | zero => simp [pathCompFinsupp]
      | add g₁ g₂ ih1 ih2 =>
        simp only [pathCompFinsupp_add_right, pathCompFinsupp_add_left, ih1, ih2]
      | single q b =>
        induction h using Finsupp.induction_linear with
        | zero => simp [pathCompFinsupp]
        | add h₁ h₂ ih1 ih2 => simp only [pathCompFinsupp_add_right, ih1, ih2]
        | single r c => simp only [pathCompFinsupp_single, Quiver.Path.comp_assoc, mul_assoc]

instance instPreadditiveFreeDotUqGl (K : Type u) [Field K] (m : ℕ) :
    Preadditive (FreeDotUqGl K m) where
  homGroup X Y := inferInstanceAs (AddCommGroup (Quiver.Path X.vertex Y.vertex →₀ K))
  add_comp _ _ _ f₁ f₂ g := pathCompFinsupp_add_left f₁ f₂ g
  comp_add _ _ _ f g₁ g₂ := pathCompFinsupp_add_right f g₁ g₂

instance instLinearFreeDotUqGl (K : Type u) [Field K] (m : ℕ) :
    Linear K (FreeDotUqGl K m) where
  homModule X Y := inferInstanceAs (Module K (Quiver.Path X.vertex Y.vertex →₀ K))
  smul_comp _ _ _ c f g := pathCompFinsupp_smul_left c f g
  comp_smul _ _ _ f c g := pathCompFinsupp_smul_right f c g

namespace FreeDotUqGl

variable {K : Type u} [Field K] {m : ℕ}

/-- Object constructor `ofWeight k : FreeDotUqGl K m`. -/
abbrev ofWeight (k : GlWeight m) : FreeDotUqGl K m := ⟨⟨k⟩⟩

/-- Basis morphism corresponding to a quiver path. -/
@[expose] def ofPath {X Y : FreeDotUqGl K m} (p : Quiver.Path X.vertex Y.vertex) : X ⟶ Y :=
  Finsupp.single p (1 : K)

theorem ofPath_nil (X : FreeDotUqGl K m) : ofPath (X := X) Quiver.Path.nil = 𝟙 X := rfl

theorem ofPath_comp {X Y Z : FreeDotUqGl K m}
    (p : Quiver.Path X.vertex Y.vertex) (q : Quiver.Path Y.vertex Z.vertex) :
    ofPath (p.comp q) = ofPath (K := K) p ≫ ofPath q := by
  change Finsupp.single (p.comp q) (1 : K) =
    pathCompFinsupp (Finsupp.single p (1 : K)) (Finsupp.single q (1 : K))
  rw [pathCompFinsupp_single, mul_one]

/-- Generating morphism $E_i^{(r)} \mathbf{1}_{\underline{k}}$ in `FreeDotUqGl K m`. -/
@[expose] def eDiv (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (ofWeight k : FreeDotUqGl K m) ⟶ ofWeight (k + r • simpleRoot i) :=
  ofPath (Quiver.Hom.toPath (a := (⟨k⟩ : DotVertex m)) (b := ⟨k + r • simpleRoot i⟩)
    (DotArrow.genE i r k))

/-- Generating morphism $F_i^{(r)} \mathbf{1}_{\underline{k}}$ in `FreeDotUqGl K m`. -/
@[expose] def fDiv (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (ofWeight k : FreeDotUqGl K m) ⟶ ofWeight (k - r • simpleRoot i) :=
  ofPath (Quiver.Hom.toPath (a := (⟨k⟩ : DotVertex m)) (b := ⟨k - r • simpleRoot i⟩)
    (DotArrow.genF i r k))

/-- Data to lift a $K$-linear functor out of `FreeDotUqGl K m`. -/
structure LiftData (K : Type u) [Field K] (m : ℕ) (D : Type*) [Category* D]
    [Preadditive D] [Linear K D] where
  /-- Target object assigned to each $\mathfrak{gl}_m$-weight. -/
  obj : GlWeight m → D
  /-- Target morphism assigned to each raising generator $E_i^{(r)} \mathbf{1}_k$. -/
  mapE : ∀ (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m),
    obj k ⟶ obj (k + r • simpleRoot i)
  /-- Target morphism assigned to each lowering generator $F_i^{(r)} \mathbf{1}_k$. -/
  mapF : ∀ (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m),
    obj k ⟶ obj (k - r • simpleRoot i)

/-- Action of `LiftData` on a single generating arrow. -/
@[expose] def liftArrow {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) {X Y : DotVertex m} (a : X ⟶ Y) :
    data.obj X.weight ⟶ data.obj Y.weight :=
  match X, Y, a with
  | ⟨_⟩, ⟨_⟩, .genE i r k => data.mapE i r k
  | ⟨_⟩, ⟨_⟩, .genF i r k => data.mapF i r k

/-- Action of `LiftData` on a quiver path. -/
@[expose] def liftPath {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) {X Y : DotVertex m} :
    Quiver.Path X Y → (data.obj X.weight ⟶ data.obj Y.weight)
  | .nil => 𝟙 (data.obj X.weight)
  | .cons p a => liftPath data p ≫ liftArrow data a

theorem liftPath_comp {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) {X Y Z : DotVertex m} (p : Quiver.Path X Y) (q : Quiver.Path Y Z) :
    liftPath data (p.comp q) = liftPath data p ≫ liftPath data q := by
  induction q with
  | nil => simp [liftPath]
  | cons q a ih => simp [Quiver.Path.comp_cons, liftPath, ih, Category.assoc]

/-- Canonical $K$-linear functor `FreeDotUqGl K m ⥤ D` from `LiftData`. -/
@[expose] def lift {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) : FreeDotUqGl K m ⥤ D where
  obj X := data.obj X.vertex.weight
  map {X Y} (f : Quiver.Path X.vertex Y.vertex →₀ K) := f.sum fun p c ↦ c • liftPath data p
  map_id X := by
    change (Finsupp.single Quiver.Path.nil (1 : K)).sum (fun p c ↦ c • liftPath data p) = _
    simp [liftPath]
  map_comp {X Y Z} (f : Quiver.Path X.vertex Y.vertex →₀ K)
      (g : Quiver.Path Y.vertex Z.vertex →₀ K) := by
    change (pathCompFinsupp f g).sum (fun p c ↦ c • liftPath data p) =
      f.sum (fun p c ↦ c • liftPath data p) ≫ g.sum (fun p c ↦ c • liftPath data p)
    induction f using Finsupp.induction_linear with
    | zero => simp [pathCompFinsupp]
    | add f₁ f₂ ih1 ih2 =>
      rw [pathCompFinsupp_add_left,
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _),
        Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _),
        ih1, ih2, Preadditive.add_comp]
    | single p a =>
      induction g using Finsupp.induction_linear with
      | zero => simp [pathCompFinsupp]
      | add g₁ g₂ ih1 ih2 =>
        rw [pathCompFinsupp_add_right,
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _),
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_smul _ _ _),
          ih1, ih2, Preadditive.comp_add]
      | single q b =>
        rw [pathCompFinsupp_single]
        simp only [Finsupp.sum_single_index, zero_smul, liftPath_comp, Linear.smul_comp,
          Linear.comp_smul, mul_smul]
        rw [smul_comm]

@[simp]
theorem lift_obj {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) (X : FreeDotUqGl K m) :
    (lift data).obj X = data.obj X.vertex.weight := rfl

instance lift_additive {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) : (lift data).Additive where
  map_add {X Y} {f g} := by
    change (f + g : Quiver.Path X.vertex Y.vertex →₀ K).sum (fun p c ↦ c • liftPath data p) =
      (f : Quiver.Path X.vertex Y.vertex →₀ K).sum (fun p c ↦ c • liftPath data p) +
      (g : Quiver.Path X.vertex Y.vertex →₀ K).sum (fun p c ↦ c • liftPath data p)
    exact Finsupp.sum_add_index' (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _)

instance lift_linear {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) : (lift data).Linear K where
  map_smul {X Y} {f} c := by
    change (c • f : Quiver.Path X.vertex Y.vertex →₀ K).sum (fun p a ↦ a • liftPath data p) =
      c • (f : Quiver.Path X.vertex Y.vertex →₀ K).sum (fun p a ↦ a • liftPath data p)
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ ih1 ih2 =>
      rw [smul_add,
        Finsupp.sum_add_index' (f := c • f₁) (g := c • f₂) (h := fun p a ↦ a • liftPath data p)
          (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _),
        Finsupp.sum_add_index' (f := f₁) (g := f₂) (h := fun p a ↦ a • liftPath data p)
          (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _),
        smul_add, ih1, ih2]
    | single p a =>
      rw [Finsupp.smul_single, smul_eq_mul,
        Finsupp.sum_single_index (h := fun p a ↦ a • liftPath data p) (zero_smul K _),
        Finsupp.sum_single_index (h := fun p a ↦ a • liftPath data p) (zero_smul K _),
        mul_smul]

@[simp]
theorem lift_map_eDiv {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (lift data).map (eDiv i r k) = data.mapE i r k := by
  change (Finsupp.single (Quiver.Hom.toPath (a := (⟨k⟩ : DotVertex m))
      (b := ⟨k + r • simpleRoot i⟩) (DotArrow.genE i r k)) (1 : K)).sum
    (fun p c ↦ c • liftPath data p) = data.mapE i r k
  simp [Quiver.Hom.toPath, liftPath, liftArrow]

@[simp]
theorem lift_map_fDiv {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : LiftData K m D) (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (lift data).map (fDiv i r k) = data.mapF i r k := by
  change (Finsupp.single (Quiver.Hom.toPath (a := (⟨k⟩ : DotVertex m))
      (b := ⟨k - r • simpleRoot i⟩) (DotArrow.genF i r k)) (1 : K)).sum
    (fun p c ↦ c • liftPath data p) = data.mapF i r k
  simp [Quiver.Hom.toPath, liftPath, liftArrow]

end FreeDotUqGl

/-- Defining relations (4.1)–(4.5) (plus $E_i^{(0)} = \mathbf{1}, F_i^{(0)} = \mathbf{1}$) of
Lusztig's idempotent quantum group $\dot{U}(\mathfrak{gl}_m)$ (`arXiv:1210.6437v4`, §4.1).
Note that categorical composition `f ≫ g` represents operator composition $g \circ f$. -/
inductive DotRelPred (K : Type u) [Field K] (q : K) (m : ℕ) :
    ∀ {X Y : FreeDotUqGl K m}, (X ⟶ Y) → Prop
  | eDiv_zero (i : Fin (m - 1)) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.eDiv i 0 k ≫ eqToHom (by simp) - 𝟙 (FreeDotUqGl.ofWeight k))
  | fDiv_zero (i : Fin (m - 1)) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.fDiv i 0 k ≫ eqToHom (by simp) - 𝟙 (FreeDotUqGl.ofWeight k))
  /-- Eq. (4.1): $E_i^{(r)} F_i^{(s)} \mathbf{1}_{\underline{k}} =
  \sum_{t=0}^{\min(r,s)} \begin{bmatrix} \langle \underline{k}, \alpha_i \rangle + r - s \\ t
  \end{bmatrix}_q F_i^{(s-t)} E_i^{(r-t)} \mathbf{1}_{\underline{k}}$. -/
  | rel_switch (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.fDiv i s k ≫ FreeDotUqGl.eDiv i r (k - s • simpleRoot i) -
          ∑ t ∈ Finset.range (min r s + 1),
            qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
              (if ht : t ≤ r ∧ t ≤ s then
                FreeDotUqGl.eDiv i (r - t) k ≫
                FreeDotUqGl.fDiv i (s - t) (k + (r - t) • simpleRoot i) ≫
                eqToHom (congrArg FreeDotUqGl.ofWeight (by
                  ext j
                  simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul,
                    Pi.mul_apply, Pi.natCast_apply]
                  have hr : ((r - t : ℕ) : ℤ) = (r : ℤ) - (t : ℤ) := Nat.cast_sub ht.1
                  have hs : ((s - t : ℕ) : ℤ) = (s : ℤ) - (t : ℤ) := Nat.cast_sub ht.2
                  rw [hr, hs]; ring))
              else 0))
  /-- Eq. (4.2): $E_i^{(r)} F_j^{(s)} \mathbf{1}_{\underline{k}} =
  F_j^{(s)} E_i^{(r)} \mathbf{1}_{\underline{k}}$ for $i \ne j$. -/
  | rel_comm_EF {i j : Fin (m - 1)} (hij : i ≠ j) (r s : ℕ) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.fDiv j s k ≫ FreeDotUqGl.eDiv i r (k - s • simpleRoot j) -
          FreeDotUqGl.eDiv i r k ≫ FreeDotUqGl.fDiv j s (k + r • simpleRoot i) ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring)))
  /-- Eq. (4.3) for $E$: $E_i E_j E_i \mathbf{1}_{\underline{k}} =
  (E_i^{(2)} E_j + E_j E_i^{(2)}) \mathbf{1}_{\underline{k}}$ for $|i - j| = 1$. -/
  | rel_serre_E {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.eDiv i 1 k ≫ FreeDotUqGl.eDiv j 1 (k + 1 • simpleRoot i) ≫
            FreeDotUqGl.eDiv i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) -
          (FreeDotUqGl.eDiv j 1 k ≫ FreeDotUqGl.eDiv i 2 (k + 1 • simpleRoot j) ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring)) +
            FreeDotUqGl.eDiv i 2 k ≫ FreeDotUqGl.eDiv j 1 (k + 2 • simpleRoot i) ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring))))
  /-- Eq. (4.3) for $F$: $F_i F_j F_i \mathbf{1}_{\underline{k}} =
  (F_i^{(2)} F_j + F_j F_i^{(2)}) \mathbf{1}_{\underline{k}}$ for $|i - j| = 1$. -/
  | rel_serre_F {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.fDiv i 1 k ≫ FreeDotUqGl.fDiv j 1 (k - 1 • simpleRoot i) ≫
            FreeDotUqGl.fDiv i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) -
          (FreeDotUqGl.fDiv j 1 k ≫ FreeDotUqGl.fDiv i 2 (k - 1 • simpleRoot j) ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring)) +
            FreeDotUqGl.fDiv i 2 k ≫ FreeDotUqGl.fDiv j 1 (k - 2 • simpleRoot i) ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring))))
  /-- Eq. (4.4) for $E$: $E_i^{(r)} E_j^{(s)} \mathbf{1}_{\underline{k}} =
  E_j^{(s)} E_i^{(r)} \mathbf{1}_{\underline{k}}$ for $|i - j| > 1$. -/
  | rel_comm_E {i j : Fin (m - 1)} (hfar : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1)
      (r s : ℕ) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.eDiv j s k ≫ FreeDotUqGl.eDiv i r (k + s • simpleRoot j) -
          FreeDotUqGl.eDiv i r k ≫ FreeDotUqGl.eDiv j s (k + r • simpleRoot i) ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring)))
  /-- Eq. (4.4) for $F$: $F_i^{(r)} F_j^{(s)} \mathbf{1}_{\underline{k}} =
  F_j^{(s)} F_i^{(r)} \mathbf{1}_{\underline{k}}$ for $|i - j| > 1$. -/
  | rel_comm_F {i j : Fin (m - 1)} (hfar : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1)
      (r s : ℕ) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.fDiv j s k ≫ FreeDotUqGl.fDiv i r (k - s • simpleRoot j) -
          FreeDotUqGl.fDiv i r k ≫ FreeDotUqGl.fDiv j s (k - r • simpleRoot i) ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring)))
  /-- Eq. (4.5) for $E$: $E_i^{(s)} E_i^{(r)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q
  E_i^{(r + s)}$. -/
  | rel_div_E (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.eDiv i r k ≫ FreeDotUqGl.eDiv i s (k + r • simpleRoot i) -
          qBinom q ((r + s : ℕ) : ℤ) r •
            (FreeDotUqGl.eDiv i (r + s) k ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring))))
  /-- Eq. (4.5) for $F$: $F_i^{(s)} F_i^{(r)} = \begin{bmatrix} r + s \\ r \end{bmatrix}_q
  F_i^{(r + s)}$. -/
  | rel_div_F (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
      DotRelPred K q m
        (FreeDotUqGl.fDiv i r k ≫ FreeDotUqGl.fDiv i s (k - r • simpleRoot i) -
          qBinom q ((r + s : ℕ) : ℤ) r •
            (FreeDotUqGl.fDiv i (r + s) k ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (by ext x; simp; ring))))

/-- Lusztig's idempotent quantum group category $\dot{U}(\mathfrak{gl}_m)$. -/
abbrev DotUqGl (K : Type u) [Field K] (q : K) (m : ℕ) : Type :=
  LinearIdealQuot K (DotRelPred K q m)

/-- Projection functor `FreeDotUqGl K m ⥤ DotUqGl K q m`. -/
abbrev toDotUqGl (K : Type u) [Field K] (q : K) (m : ℕ) :
    FreeDotUqGl K m ⥤ DotUqGl K q m :=
  toLinearQuot K (DotRelPred K q m)

namespace DotUqGl

variable {K : Type u} [Field K] {q : K} {m : ℕ}

/-- Object $\underline{k}$ in $\dot{U}(\mathfrak{gl}_m)$. -/
abbrev obj (k : GlWeight m) : DotUqGl K q m :=
  (toDotUqGl K q m).obj (FreeDotUqGl.ofWeight k)

/-- Divided power raising morphism $E_i^{(r)} \mathbf{1}_{\underline{k}}$ in
$\dot{U}(\mathfrak{gl}_m)$. -/
@[expose] def eDiv (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (obj k : DotUqGl K q m) ⟶ obj (k + r • simpleRoot i) :=
  (toDotUqGl K q m).map (FreeDotUqGl.eDiv i r k)

/-- Divided power lowering morphism $F_i^{(r)} \mathbf{1}_{\underline{k}}$ in
$\dot{U}(\mathfrak{gl}_m)$. -/
@[expose] def fDiv (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (obj k : DotUqGl K q m) ⟶ obj (k - r • simpleRoot i) :=
  (toDotUqGl K q m).map (FreeDotUqGl.fDiv i r k)

/-- Universal property of $\dot{U}(\mathfrak{gl}_m)$. -/
@[expose] def lift {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : FreeDotUqGl.LiftData K m D)
    (hrel : ∀ {X Y : FreeDotUqGl K m} {f : X ⟶ Y},
      DotRelPred K q m f → (FreeDotUqGl.lift data).map f = 0) :
    DotUqGl K q m ⥤ D :=
  LinearIdealQuot.lift (K := K) (DotRelPred K q m) (FreeDotUqGl.lift data) hrel

instance lift_additive {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : FreeDotUqGl.LiftData K m D)
    (hrel : ∀ {X Y : FreeDotUqGl K m} {f : X ⟶ Y},
      DotRelPred K q m f → (FreeDotUqGl.lift data).map f = 0) :
    (lift (q := q) data hrel).Additive :=
  LinearIdealQuot.lift_additive (K := K) _ _ _

instance lift_linear {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : FreeDotUqGl.LiftData K m D)
    (hrel : ∀ {X Y : FreeDotUqGl K m} {f : X ⟶ Y},
      DotRelPred K q m f → (FreeDotUqGl.lift data).map f = 0) :
    (lift (q := q) data hrel).Linear K :=
  LinearIdealQuot.lift_linear (K := K) _ _ _

@[simp]
theorem lift_map_eDiv {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : FreeDotUqGl.LiftData K m D)
    (hrel : ∀ {X Y : FreeDotUqGl K m} {f : X ⟶ Y},
      DotRelPred K q m f → (FreeDotUqGl.lift data).map f = 0)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (lift (q := q) data hrel).map (eDiv (q := q) i r k) = data.mapE i r k :=
  FreeDotUqGl.lift_map_eDiv data i r k

@[simp]
theorem lift_map_fDiv {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (data : FreeDotUqGl.LiftData K m D)
    (hrel : ∀ {X Y : FreeDotUqGl K m} {f : X ⟶ Y},
      DotRelPred K q m f → (FreeDotUqGl.lift data).map f = 0)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (lift (q := q) data hrel).map (fDiv (q := q) i r k) = data.mapF i r k :=
  FreeDotUqGl.lift_map_fDiv data i r k

end DotUqGl

/-- Predicate killing `𝟙 (DotUqGl.obj k)` for all weights `k` not satisfying `P`. -/
inductive WeightKillPred (K : Type u) [Field K] (q : K) (m : ℕ) (P : GlWeight m → Prop) :
    ∀ {X Y : DotUqGl K q m}, (X ⟶ Y) → Prop
  | kill (k : GlWeight m) (hk : ¬ P k) : WeightKillPred K q m P (𝟙 (DotUqGl.obj k))

/-- Quotient of $\dot{U}(\mathfrak{gl}_m)$ killing all weights not satisfying `P`. -/
abbrev DotUqGlSubQuot (K : Type u) [Field K] (q : K) (m : ℕ)
    (P : GlWeight m → Prop) : Type :=
  LinearIdealQuot K (WeightKillPred K q m P)

/-- Projection functor `DotUqGl K q m ⥤ DotUqGlSubQuot K q m P`. -/
abbrev toDotSubQuot (K : Type u) [Field K] (q : K) (m : ℕ)
    (P : GlWeight m → Prop) : DotUqGl K q m ⥤ DotUqGlSubQuot K q m P :=
  toLinearQuot K (WeightKillPred K q m P)

/-- The truncated idempotent quantum group $\dot{U}^n(\mathfrak{gl}_m)$ (`arXiv:1210.6437v4`,
§4.1), killing all weights that are not $n$-bounded. -/
abbrev DotUqGlTrunc (K : Type u) [Field K] (q : K) (m n : ℕ) : Type :=
  DotUqGlSubQuot K q m (IsNBounded n)

/-- The dominance quotient $\dot{U}(\mathfrak{gl}_m) / I_\lambda$ (`arXiv:1210.6437v4`, §4.4),
killing all weights not dominated by $\lambda$. -/
abbrev DotUqGlQuot (K : Type u) [Field K] (q : K) (m : ℕ) (lam : GlWeight m) : Type :=
  DotUqGlSubQuot K q m (Dominates lam)

/-- Universal property for lifting a $K$-linear functor from `DotUqGl K q m` to
`DotUqGlSubQuot K q m P`. -/
@[expose] def DotUqGlSubQuot.lift {K : Type u} [Field K] {q : K} {m : ℕ}
    (P : GlWeight m → Prop) {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : DotUqGl K q m ⥤ D) [F.Additive] [F.Linear K]
    (hkill : ∀ k : GlWeight m, ¬ P k → F.map (𝟙 (DotUqGl.obj k)) = 0) :
    DotUqGlSubQuot K q m P ⥤ D :=
  LinearIdealQuot.lift (K := K) (WeightKillPred K q m P) F fun {_ _ _} h ↦ by
    cases h with
    | kill k hk => exact hkill k hk

instance DotUqGlSubQuot.lift_additive {K : Type u} [Field K] {q : K} {m : ℕ}
    (P : GlWeight m → Prop) {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : DotUqGl K q m ⥤ D) [F.Additive] [F.Linear K]
    (hkill : ∀ k : GlWeight m, ¬ P k → F.map (𝟙 (DotUqGl.obj k)) = 0) :
    (DotUqGlSubQuot.lift P F hkill).Additive :=
  LinearIdealQuot.lift_additive (K := K) _ _ _

instance DotUqGlSubQuot.lift_linear {K : Type u} [Field K] {q : K} {m : ℕ}
    (P : GlWeight m → Prop) {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : DotUqGl K q m ⥤ D) [F.Additive] [F.Linear K]
    (hkill : ∀ k : GlWeight m, ¬ P k → F.map (𝟙 (DotUqGl.obj k)) = 0) :
    (DotUqGlSubQuot.lift P F hkill).Linear K :=
  LinearIdealQuot.lift_linear (K := K) _ _ _

theorem toDotSubQuot_map_id_eq_zero {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {k : GlWeight m} (hk : ¬ P k) :
    (toDotSubQuot K q m P).map (𝟙 (DotUqGl.obj k)) = 0 :=
  toLinearQuot_map_eq_zero (WeightKillPred.kill k hk)

/-- Any arrow in `DotArrow m` preserves `weightSum`. -/
theorem dotArrow_weightSum_eq {m : ℕ} {X Y : DotVertex m} (a : X ⟶ Y) :
    weightSum Y.weight = weightSum X.weight := by
  rcases X with ⟨k⟩; rcases Y with ⟨l⟩
  cases a with
  | genE i r _ =>
    change weightSum (_ + r • simpleRoot i) = _
    rw [weightSum_add, weightSum_nsmul, weightSum_simpleRoot]; ring
  | genF i r _ =>
    change weightSum (_ - r • simpleRoot i) = _
    rw [weightSum_sub, weightSum_nsmul, weightSum_simpleRoot]; ring

/-- Any path in `DotVertex m` preserves `weightSum`. -/
theorem dotPath_weightSum_eq {m : ℕ} {X Y : DotVertex m} (p : Quiver.Path X Y) :
    weightSum Y.weight = weightSum X.weight := by
  induction p with
  | nil => rfl
  | cons _ a ih => exact (dotArrow_weightSum_eq a).trans ih

/-- Morphisms in `FreeDotUqGl K m` between weights of different coordinate sums vanish. -/
theorem freeDotUqGl_hom_eq_zero_of_weightSum_ne {K : Type u} [Field K] {m : ℕ}
    {X Y : FreeDotUqGl K m} (h : weightSum X.vertex.weight ≠ weightSum Y.vertex.weight)
    (f : X ⟶ Y) : f = 0 :=
  Finsupp.ext fun p ↦ False.elim (h (dotPath_weightSum_eq p).symm)

/-- Morphisms in `DotUqGlSubQuot K q m P` between weights of different coordinate sums vanish. -/
theorem dotSubQuot_hom_eq_zero_of_weightSum_ne {K : Type u} [Field K] {q : K} {m : ℕ}
    (P : GlWeight m → Prop) {k l : GlWeight m} (h : weightSum k ≠ weightSum l)
    (f : (toDotSubQuot K q m P).obj (DotUqGl.obj k) ⟶
         (toDotSubQuot K q m P).obj (DotUqGl.obj l)) : f = 0 := by
  obtain ⟨f₁, rfl⟩ := (toDotSubQuot K q m P).map_surjective f
  obtain ⟨f₀, rfl⟩ := (toDotUqGl K q m).map_surjective f₁
  rw [freeDotUqGl_hom_eq_zero_of_weightSum_ne h f₀, Functor.map_zero, Functor.map_zero]

end DotUqGlCat

/-! ### 2. Ring-Level Finite-Weight Algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$ -/

section DotAlgRingSection

/-- Quantum integer $[a]_u \in R$ for any commutative ring $R$, unit $u \in R^\times$, and
$a \in \mathbb{Z}$, specializing to $a$ at $u = 1$ and to `TauCeti.quantumInteger u a` over a field
with $u - u^{-1} \ne 0$. -/
@[expose] def ringQInt {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) : R :=
  if 0 ≤ a then
    ∑ j ∈ Finset.range a.toNat, ((u ^ ((a.toNat : ℤ) - 1 - 2 * (j : ℤ)) : Rˣ) : R)
  else
    -∑ j ∈ Finset.range (-a).toNat, ((u ^ (((-a).toNat : ℤ) - 1 - 2 * (j : ℤ)) : Rˣ) : R)

@[simp]
theorem ringQInt_zero {R : Type*} [CommRing R] (u : Rˣ) : ringQInt u 0 = 0 := by
  simp [ringQInt]

@[simp]
theorem ringQInt_one_unit {R : Type*} [CommRing R] (a : ℤ) :
    ringQInt (1 : Rˣ) a = (a : R) := by
  unfold ringQInt
  split_ifs with h
  · have hc : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg h
    simp only [one_zpow, Units.val_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← Int.cast_natCast, hc]
  · have hneg : 0 ≤ -a := by omega
    simp only [one_zpow, Units.val_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hc : (((-a).toNat : ℕ) : ℤ) = -a := Int.toNat_of_nonneg hneg
    rw [← Int.cast_natCast, hc, Int.cast_neg, neg_neg]

theorem map_ringQInt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (u : Rˣ) (a : ℤ) :
    φ (ringQInt u a) = ringQInt (Units.map (φ : R →* S) u) a := by
  unfold ringQInt
  split_ifs
  · rw [map_sum]
    apply Finset.sum_congr rfl; intro j _
    change φ ((u ^ _ : Rˣ) : R) = ((Units.map (φ : R →* S) u ^ _ : Sˣ) : S)
    rw [← map_zpow (Units.map (φ : R →* S)) u _]; rfl
  · rw [map_neg, map_sum]; congr 1
    apply Finset.sum_congr rfl; intro j _
    change φ ((u ^ _ : Rˣ) : R) = ((Units.map (φ : R →* S) u ^ _ : Sˣ) : S)
    rw [← map_zpow (Units.map (φ : R →* S)) u _]; rfl

private theorem geom_qInt_mul {K : Type*} [Field K] (u : Kˣ) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((u ^ ((k : ℤ) - 1 - 2 * (j : ℤ)) : Kˣ) : K)) *
      ((u : K) - ((u⁻¹ : Kˣ) : K)) = ((u : K) ^ k - ((u⁻¹ : Kˣ) : K) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul]
    have hshift : ∑ j ∈ Finset.range k,
        ((u ^ (((k + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) : Kˣ) : K) =
        (u : K) * ∑ j ∈ Finset.range k, ((u ^ ((k : ℤ) - 1 - 2 * (j : ℤ)) : Kˣ) : K) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, ← zpow_one_add₀ u.ne_zero]
      congr 1; push_cast; ring
    rw [hshift, mul_assoc, ih]
    have hlast : ((u ^ (((k + 1 : ℕ) : ℤ) - 1 - 2 * (k : ℤ)) : Kˣ) : K) =
        ((u⁻¹ : Kˣ) : K) ^ k := by
      rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, ← zpow_natCast,
        inv_zpow, ← zpow_neg]
      congr 1; push_cast; ring
    rw [hlast]
    ring

theorem ringQInt_eq_quantumInteger {K : Type*} [Field K] (u : Kˣ)
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) (a : ℤ) :
    ringQInt u a = TauCeti.quantumInteger (u : K) a := by
  unfold ringQInt
  split_ifs with ha
  · have hmul := geom_qInt_mul u a.toNat
    have hq' : (u : K) - ((u⁻¹ : Kˣ) : K) ≠ 0 := by simpa using hq
    apply mul_right_cancel₀ hq'
    rw [hmul, TauCeti.quantumInteger_def, Units.val_inv_eq_inv_val, div_mul_cancel₀ _ hq]
    have hz : (u : K) ^ a = (u : K) ^ a.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg ha]
    have hzinv : (u : K) ^ (-a) = ((u : K)⁻¹) ^ a.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg ha, inv_zpow, zpow_neg]
    rw [hz, hzinv]
  · have hneg : 0 ≤ -a := by omega
    have hmul := geom_qInt_mul u (-a).toNat
    have hq' : (u : K) - ((u⁻¹ : Kˣ) : K) ≠ 0 := by simpa using hq
    apply mul_right_cancel₀ hq'
    rw [neg_mul, hmul, TauCeti.quantumInteger_def]
    simp only [Units.val_inv_eq_inv_val]
    rw [div_mul_cancel₀ _ hq]
    have hz : (u : K) ^ (-a) = (u : K) ^ (-a).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hneg]
    have hzinv : (u : K) ^ a = ((u : K)⁻¹) ^ (-a).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hneg, inv_zpow, zpow_neg, inv_inv]
    rw [hz, hzinv]; ring

/-- Generators of the finite-weight algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$. -/
inductive DotAlgGen (m : ℕ) (S : Finset (GlWeight m)) : Type
  | idemp (ν : S)
  | genE (i : Fin (m - 1))
  | genF (i : Fin (m - 1))
  deriving DecidableEq

/-- Defining relations of the finite-weight algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$
over an arbitrary commutative ring `R` and unit `u : Rˣ`. -/
inductive DotAlgRel {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ} (S : Finset (GlWeight m)) :
    FreeAlgebra R (DotAlgGen m S) → FreeAlgebra R (DotAlgGen m S) → Prop
  | idemp_mul (ν ν' : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.idemp ν) * FreeAlgebra.ι R (.idemp ν'))
        (if ν = ν' then FreeAlgebra.ι R (.idemp ν) else 0)
  | sum_idemp :
      DotAlgRel u S (∑ ν : S, FreeAlgebra.ι R (.idemp ν)) 1
  | e_mul_idemp (i : Fin (m - 1)) (ν : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.idemp ν))
        (if h : ν.1 + simpleRoot i ∈ S then
          FreeAlgebra.ι R (.idemp ⟨ν.1 + simpleRoot i, h⟩) * FreeAlgebra.ι R (.genE i)
        else 0)
  | idemp_mul_e (i : Fin (m - 1)) (ν : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.idemp ν) * FreeAlgebra.ι R (.genE i))
        (if h : ν.1 - simpleRoot i ∈ S then
          FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.idemp ⟨ν.1 - simpleRoot i, h⟩)
        else 0)
  | f_mul_idemp (i : Fin (m - 1)) (ν : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.idemp ν))
        (if h : ν.1 - simpleRoot i ∈ S then
          FreeAlgebra.ι R (.idemp ⟨ν.1 - simpleRoot i, h⟩) * FreeAlgebra.ι R (.genF i)
        else 0)
  | idemp_mul_f (i : Fin (m - 1)) (ν : S) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.idemp ν) * FreeAlgebra.ι R (.genF i))
        (if h : ν.1 + simpleRoot i ∈ S then
          FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.idemp ⟨ν.1 + simpleRoot i, h⟩)
        else 0)
  | ef_comm_same (i : Fin (m - 1)) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genF i) -
          FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genE i))
        (∑ ν : S, ringQInt u (weightPairing ν.1 i) • FreeAlgebra.ι R (.idemp ν))
  | ef_comm_ne {i j : Fin (m - 1)} (hij : i ≠ j) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genF j))
        (FreeAlgebra.ι R (.genF j) * FreeAlgebra.ι R (.genE i))
  | serre_e {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE j) +
          FreeAlgebra.ι R (.genE j) * FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE i))
        (((u : R) + ((u⁻¹ : Rˣ) : R)) •
          (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE j) * FreeAlgebra.ι R (.genE i)))
  | serre_f {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF j) +
          FreeAlgebra.ι R (.genF j) * FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF i))
        (((u : R) + ((u⁻¹ : Rˣ) : R)) •
          (FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF j) * FreeAlgebra.ι R (.genF i)))
  | ee_comm {i j : Fin (m - 1)} (hfar : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genE i) * FreeAlgebra.ι R (.genE j))
        (FreeAlgebra.ι R (.genE j) * FreeAlgebra.ι R (.genE i))
  | ff_comm {i j : Fin (m - 1)} (hfar : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
      DotAlgRel u S
        (FreeAlgebra.ι R (.genF i) * FreeAlgebra.ι R (.genF j))
        (FreeAlgebra.ι R (.genF j) * FreeAlgebra.ι R (.genF i))

/-- The finite-weight idempotent algebra $\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$ over an
arbitrary commutative ring `R`. -/
abbrev DotAlgRing (R : Type u) [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) : Type u :=
  RingQuot (DotAlgRel (R := R) u S)

namespace DotAlgRing

variable {R : Type u} [CommRing R] {u : Rˣ} {m : ℕ} {S : Finset (GlWeight m)}

/-- Canonical algebra projection `FreeAlgebra R (DotAlgGen m S) →ₐ[R] DotAlgRing R u S`. -/
abbrev mkAlgHom : FreeAlgebra R (DotAlgGen m S) →ₐ[R] DotAlgRing R u S :=
  RingQuot.mkAlgHom R (DotAlgRel (R := R) u S)

/-- Orthogonal weight idempotent $\mathbf{1}_\nu$ in `DotAlgRing R u S`. -/
@[expose] def idemp (u : Rˣ) (ν : S) : DotAlgRing R u S :=
  mkAlgHom (FreeAlgebra.ι R (.idemp ν))

/-- Raising generator $E_i$ in `DotAlgRing R u S`. -/
@[expose] def genE (u : Rˣ) (i : Fin (m - 1)) : DotAlgRing R u S :=
  mkAlgHom (FreeAlgebra.ι R (.genE i))

/-- Lowering generator $F_i$ in `DotAlgRing R u S`. -/
@[expose] def genF (u : Rˣ) (i : Fin (m - 1)) : DotAlgRing R u S :=
  mkAlgHom (FreeAlgebra.ι R (.genF i))

theorem idemp_mul (ν ν' : S) :
    idemp (R := R) u ν * idemp u ν' = if ν = ν' then idemp u ν else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.idemp_mul (R := R) (u := u) (S := S) ν ν')
  simpa only [idemp, mkAlgHom, map_mul, apply_ite, map_zero] using h

theorem sum_idemp : ∑ ν : S, idemp (R := R) u ν = 1 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.sum_idemp (R := R) (u := u) (S := S))
  simpa only [idemp, mkAlgHom, map_sum, map_one] using h

theorem e_mul_idemp (i : Fin (m - 1)) (ν : S) :
    genE (R := R) u i * idemp u ν =
      if h : ν.1 + simpleRoot i ∈ S then
        idemp u ⟨ν.1 + simpleRoot i, h⟩ * genE u i
      else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.e_mul_idemp (R := R) (u := u) (S := S) i ν)
  simpa only [genE, idemp, mkAlgHom, map_mul, apply_dite, map_zero] using h

theorem idemp_mul_e (i : Fin (m - 1)) (ν : S) :
    idemp (R := R) u ν * genE u i =
      if h : ν.1 - simpleRoot i ∈ S then
        genE u i * idemp u ⟨ν.1 - simpleRoot i, h⟩
      else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.idemp_mul_e (R := R) (u := u) (S := S) i ν)
  simpa only [genE, idemp, mkAlgHom, map_mul, apply_dite, map_zero] using h

theorem f_mul_idemp (i : Fin (m - 1)) (ν : S) :
    genF (R := R) u i * idemp u ν =
      if h : ν.1 - simpleRoot i ∈ S then
        idemp u ⟨ν.1 - simpleRoot i, h⟩ * genF u i
      else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.f_mul_idemp (R := R) (u := u) (S := S) i ν)
  simpa only [genF, idemp, mkAlgHom, map_mul, apply_dite, map_zero] using h

theorem idemp_mul_f (i : Fin (m - 1)) (ν : S) :
    idemp (R := R) u ν * genF u i =
      if h : ν.1 + simpleRoot i ∈ S then
        genF u i * idemp u ⟨ν.1 + simpleRoot i, h⟩
      else 0 := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.idemp_mul_f (R := R) (u := u) (S := S) i ν)
  simpa only [genF, idemp, mkAlgHom, map_mul, apply_dite, map_zero] using h

theorem ef_comm_same (i : Fin (m - 1)) :
    genE (R := R) u i * genF u i - genF u i * genE u i =
      ∑ ν : S, ringQInt u (weightPairing ν.1 i) • idemp u ν := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.ef_comm_same (R := R) (u := u) (S := S) i)
  simpa only [genE, genF, idemp, mkAlgHom, map_sub, map_mul, map_sum, map_smul] using h

theorem ef_comm_ne {i j : Fin (m - 1)} (hij : i ≠ j) :
    genE (R := R) (S := S) u i * genF u j = genF u j * genE u i := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.ef_comm_ne (R := R) (u := u) (S := S) hij)
  simpa only [genE, genF, mkAlgHom, map_mul] using h

theorem serre_e {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    genE (R := R) (S := S) u i * genE u i * genE u j + genE u j * genE u i * genE u i =
      ((u : R) + ((u⁻¹ : Rˣ) : R)) • (genE u i * genE u j * genE u i) := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.serre_e (R := R) (u := u) (S := S) hadj)
  simpa only [genE, mkAlgHom, map_add, map_mul, map_smul] using h

theorem serre_f {i j : Fin (m - 1)} (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    genF (R := R) (S := S) u i * genF u i * genF u j + genF u j * genF u i * genF u i =
      ((u : R) + ((u⁻¹ : Rˣ) : R)) • (genF u i * genF u j * genF u i) := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.serre_f (R := R) (u := u) (S := S) hadj)
  simpa only [genF, mkAlgHom, map_add, map_mul, map_smul] using h

theorem ee_comm {i j : Fin (m - 1)} (hfar : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    genE (R := R) (S := S) u i * genE u j = genE u j * genE u i := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.ee_comm (R := R) (u := u) (S := S) hfar)
  simpa only [genE, mkAlgHom, map_mul] using h

theorem ff_comm {i j : Fin (m - 1)} (hfar : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    genF (R := R) (S := S) u i * genF u j = genF u j * genF u i := by
  have h := RingQuot.mkAlgHom_rel R (DotAlgRel.ff_comm (R := R) (u := u) (S := S) hfar)
  simpa only [genF, mkAlgHom, map_mul] using h

theorem ef_comm_same_idemp (i : Fin (m - 1)) (ν : S) :
    (genE (R := R) u i * genF u i - genF u i * genE u i) * idemp u ν =
      ringQInt u (weightPairing ν.1 i) • idemp u ν := by
  rw [ef_comm_same, Finset.sum_mul, Finset.sum_eq_single ν]
  · simp [idemp_mul]
  · intro ν' _ hne; simp [idemp_mul, hne]
  · simp

/-- Universal property of `DotAlgRing R u S`. -/
@[expose] def lift {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : S → A) (fE : Fin (m - 1) → A) (fF : Fin (m - 1) → A)
    (hidemp_mul : ∀ ν ν', fIdemp ν * fIdemp ν' = if ν = ν' then fIdemp ν else 0)
    (hsum_idemp : ∑ ν : S, fIdemp ν = 1)
    (he_idemp : ∀ i ν, fE i * fIdemp ν =
      if h : ν.1 + simpleRoot i ∈ S then fIdemp ⟨ν.1 + simpleRoot i, h⟩ * fE i else 0)
    (hidemp_e : ∀ i ν, fIdemp ν * fE i =
      if h : ν.1 - simpleRoot i ∈ S then fE i * fIdemp ⟨ν.1 - simpleRoot i, h⟩ else 0)
    (hf_idemp : ∀ i ν, fF i * fIdemp ν =
      if h : ν.1 - simpleRoot i ∈ S then fIdemp ⟨ν.1 - simpleRoot i, h⟩ * fF i else 0)
    (hidemp_f : ∀ i ν, fIdemp ν * fF i =
      if h : ν.1 + simpleRoot i ∈ S then fF i * fIdemp ⟨ν.1 + simpleRoot i, h⟩ else 0)
    (hef_same : ∀ i, fE i * fF i - fF i * fE i =
      ∑ ν : S, ringQInt u (weightPairing ν.1 i) • fIdemp ν)
    (hef_ne : ∀ {i j}, i ≠ j → fE i * fF j = fF j * fE i)
    (hserre_e : ∀ {i j}, i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 →
      fE i * fE i * fE j + fE j * fE i * fE i =
        ((u : R) + ((u⁻¹ : Rˣ) : R)) • (fE i * fE j * fE i))
    (hserre_f : ∀ {i j}, i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 →
      fF i * fF i * fF j + fF j * fF i * fF i =
        ((u : R) + ((u⁻¹ : Rˣ) : R)) • (fF i * fF j * fF i))
    (hee : ∀ {i j}, i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → fE i * fE j = fE j * fE i)
    (hff : ∀ {i j}, i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 → fF i * fF j = fF j * fF i) :
    DotAlgRing R u S →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g : DotAlgGen m S ↦ match g with
        | .idemp ν => fIdemp ν
        | .genE i => fE i
        | .genF i => fF i),
      fun a b hrel ↦ by
        cases hrel with
        | idemp_mul ν ν' =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, hidemp_mul]
          split_ifs <;> simp
        | sum_idemp => simpa [map_sum] using hsum_idemp
        | e_mul_idemp i ν =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, he_idemp]
          split_ifs <;> simp
        | idemp_mul_e i ν =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, hidemp_e]
          split_ifs <;> simp
        | f_mul_idemp i ν =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, hf_idemp]
          split_ifs <;> simp
        | idemp_mul_f i ν =>
          simp only [map_mul, FreeAlgebra.lift_ι_apply, hidemp_f]
          split_ifs <;> simp
        | ef_comm_same i =>
          simp only [map_sub, map_mul, map_sum, map_smul, FreeAlgebra.lift_ι_apply]
          exact hef_same i
        | ef_comm_ne hij => simp [hef_ne hij]
        | serre_e hadj => simp [hserre_e hadj]
        | serre_f hadj => simp [hserre_f hadj]
        | ee_comm hfar => simp [hee hfar]
        | ff_comm hfar => simp [hff hfar]⟩

@[simp]
theorem lift_idemp {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : S → A) (fE fF : Fin (m - 1) → A)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (ν : S) :
    lift (u := u) fIdemp fE fF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (idemp u ν) = fIdemp ν := by
  rw [lift, idemp, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

@[simp]
theorem lift_genE {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : S → A) (fE fF : Fin (m - 1) → A)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (i : Fin (m - 1)) :
    lift (u := u) fIdemp fE fF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (genE u i) = fE i := by
  rw [lift, genE, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

@[simp]
theorem lift_genF {A : Type*} [Ring A] [Algebra R A]
    (fIdemp : S → A) (fE fF : Fin (m - 1) → A)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (i : Fin (m - 1)) :
    lift (u := u) fIdemp fE fF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (genF u i) = fF i := by
  rw [lift, genF, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Base-change ring homomorphism `DotAlgRing R u S →+* DotAlgRing R' (Units.map φ u) S`. -/
def mapRingHom {R' : Type*} [CommRing R'] (φ : R →+* R') :
    DotAlgRing R u S →+* DotAlgRing R' (Units.map (φ : R →* R') u) S := by
  letI : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  have hsmul : ∀ (r : R) (x : DotAlgRing R' (Units.map (φ : R →* R') u) S),
      r • x = φ r • x := fun r x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  let hom : DotAlgRing R u S →ₐ[R] DotAlgRing R' (Units.map (φ : R →* R') u) S :=
    lift (u := u)
      (idemp (R := R') (S := S) (Units.map (φ : R →* R') u))
      (genE (R := R') (S := S) (Units.map (φ : R →* R') u))
      (genF (R := R') (S := S) (Units.map (φ : R →* R') u))
      idemp_mul sum_idemp e_mul_idemp idemp_mul_e f_mul_idemp idemp_mul_f
      (fun i ↦ by
        rw [ef_comm_same]
        apply Finset.sum_congr rfl; intro ν _
        rw [hsmul, map_ringQInt])
      ef_comm_ne
      (fun hadj ↦ by rw [serre_e hadj, hsmul, map_add]; rfl)
      (fun hadj ↦ by rw [serre_f hadj, hsmul, map_add]; rfl)
      ee_comm ff_comm
  exact hom.toRingHom

@[simp]
theorem mapRingHom_idemp {R' : Type*} [CommRing R'] (φ : R →+* R') (ν : S) :
    mapRingHom (u := u) (S := S) φ (idemp u ν) = idemp (Units.map (φ : R →* R') u) ν := by
  let _ : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  exact lift_idemp ..

@[simp]
theorem mapRingHom_genE {R' : Type*} [CommRing R'] (φ : R →+* R') (i : Fin (m - 1)) :
    mapRingHom (u := u) (S := S) φ (genE u i) = genE (Units.map (φ : R →* R') u) i := by
  let _ : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  exact lift_genE ..

@[simp]
theorem mapRingHom_genF {R' : Type*} [CommRing R'] (φ : R →+* R') (i : Fin (m - 1)) :
    mapRingHom (u := u) (S := S) φ (genF u i) = genF (Units.map (φ : R →* R') u) i := by
  let _ : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  exact lift_genF ..

@[simp]
theorem mapRingHom_algebraMap {R' : Type*} [CommRing R'] (φ : R →+* R') (r : R) :
    mapRingHom (u := u) (S := S) φ (algebraMap R (DotAlgRing R u S) r) =
      algebraMap R' (DotAlgRing R' (Units.map (φ : R →* R') u) S) (φ r) := by
  let _ : Algebra R (DotAlgRing R' (Units.map (φ : R →* R') u) S) :=
    Algebra.compHom (DotAlgRing R' (Units.map (φ : R →* R') u) S) φ
  exact AlgHom.commutes _ r

/-- Word of `genF` generators. -/
def wordF (u : Rˣ) (w : List (Fin (m - 1))) : DotAlgRing R u S :=
  (w.map (genF u)).prod

/-- Word of `genE` generators. -/
def wordE (u : Rˣ) (w : List (Fin (m - 1))) : DotAlgRing R u S :=
  (w.map (genE u)).prod

@[simp]
theorem wordF_nil (u : Rˣ) : wordF (R := R) (S := S) u [] = 1 := by simp [wordF]

@[simp]
theorem wordF_cons (u : Rˣ) (i : Fin (m - 1)) (l : List (Fin (m - 1))) :
    wordF (R := R) (S := S) u (i :: l) = genF u i * wordF u l := by simp [wordF]

@[simp]
theorem wordE_nil (u : Rˣ) : wordE (R := R) (S := S) u [] = 1 := by simp [wordE]

@[simp]
theorem wordE_cons (u : Rˣ) (i : Fin (m - 1)) (l : List (Fin (m - 1))) :
    wordE (R := R) (S := S) u (i :: l) = genE u i * wordE u l := by simp [wordE]

theorem wordE_mul_idemp_eq_zero_of_length_gt (u : Rˣ) (B : ℕ)
    (hB : ∀ ν ν' : S, weightHeight ν'.1 - weightHeight ν.1 ≤ B)
    (w : List (Fin (m - 1))) (hw : B < w.length) (ν : S) :
    wordE (R := R) u w * idemp u ν = 0 := by
  have hshift : ∀ (l : List (Fin (m - 1))) (μ : S),
      wordE (R := R) u l * idemp u μ = 0 ∨
      ∃ μ' : S, weightHeight μ'.1 = weightHeight μ.1 + l.length ∧
        wordE (R := R) u l * idemp u μ = idemp u μ' * wordE u l := by
    intro l
    induction l with
    | nil => intro μ; right; exact ⟨μ, by simp, by simp [wordE]⟩
    | cons i l ih =>
      intro μ
      rcases ih μ with h0 | ⟨μ', hht, heq⟩
      · left; simp only [wordE, List.map_cons, List.prod_cons, mul_assoc]
        change genE u i * (wordE u l * idemp u μ) = 0
        rw [h0, mul_zero]
      · by_cases hmem : μ'.1 + simpleRoot i ∈ S
        · right
          refine ⟨⟨μ'.1 + simpleRoot i, hmem⟩, by simp [hht]; omega, ?_⟩
          simp only [wordE, List.map_cons, List.prod_cons, mul_assoc]
          change genE u i * (wordE u l * idemp u μ) =
            idemp u ⟨μ'.1 + simpleRoot i, hmem⟩ * (genE u i * wordE u l)
          rw [heq, ← mul_assoc, e_mul_idemp]
          simp only [hmem, ↓reduceDIte, mul_assoc]
        · left
          simp only [wordE, List.map_cons, List.prod_cons, mul_assoc]
          change genE u i * (wordE u l * idemp u μ) = 0
          rw [heq, ← mul_assoc, e_mul_idemp]
          simp only [hmem, ↓reduceDIte, zero_mul]
  rcases hshift w ν with h0 | ⟨ν', hht, _⟩
  · exact h0
  · exfalso; have := hB ν ν'; omega

theorem wordF_mul_idemp_eq_zero_of_length_gt (u : Rˣ) (B : ℕ)
    (hB : ∀ ν ν' : S, weightHeight ν'.1 - weightHeight ν.1 ≤ B)
    (w : List (Fin (m - 1))) (hw : B < w.length) (ν : S) :
    wordF (R := R) u w * idemp u ν = 0 := by
  have hshift : ∀ (l : List (Fin (m - 1))) (μ : S),
      wordF (R := R) u l * idemp u μ = 0 ∨
      ∃ μ' : S, weightHeight μ.1 = weightHeight μ'.1 + l.length ∧
        wordF (R := R) u l * idemp u μ = idemp u μ' * wordF u l := by
    intro l
    induction l with
    | nil => intro μ; right; exact ⟨μ, by simp, by simp [wordF]⟩
    | cons i l ih =>
      intro μ
      rcases ih μ with h0 | ⟨μ', hht, heq⟩
      · left; simp only [wordF, List.map_cons, List.prod_cons, mul_assoc]
        change genF u i * (wordF u l * idemp u μ) = 0
        rw [h0, mul_zero]
      · by_cases hmem : μ'.1 - simpleRoot i ∈ S
        · right
          refine ⟨⟨μ'.1 - simpleRoot i, hmem⟩, by
            simp only [weightHeight_sub, weightHeight_simpleRoot, List.length_cons]; omega, ?_⟩
          simp only [wordF, List.map_cons, List.prod_cons, mul_assoc]
          change genF u i * (wordF u l * idemp u μ) =
            idemp u ⟨μ'.1 - simpleRoot i, hmem⟩ * (genF u i * wordF u l)
          rw [heq, ← mul_assoc, f_mul_idemp]
          simp only [hmem, ↓reduceDIte, mul_assoc]
        · left
          simp only [wordF, List.map_cons, List.prod_cons, mul_assoc]
          change genF u i * (wordF u l * idemp u μ) = 0
          rw [heq, ← mul_assoc, f_mul_idemp]
          simp only [hmem, ↓reduceDIte, zero_mul]
  rcases hshift w ν with h0 | ⟨ν', hht, _⟩
  · exact h0
  · exfalso; have := hB ν' ν; omega

private theorem triangular_aux (R : Type u) [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) :
    ∃ B : ℕ,
      let T : Submodule R (DotAlgRing R u S) :=
        Submodule.span R {x | ∃ (wf we : List (Fin (m - 1))) (ν : S),
          wf.length ≤ B ∧ we.length ≤ B ∧ x = wordF u wf * wordE u we * idemp u ν}
      T = ⊤ ∧
      ∀ (wf we : List (Fin (m - 1))) (ν : S),
        wordF (R := R) u wf * wordE u we * idemp u ν ∈ T := by
  classical
  let B : ℕ :=
    (S.biUnion fun ν ↦ S.image fun ν' ↦ (weightHeight ν' - weightHeight ν).toNat).sup id
  have hB : ∀ ν ν' : S, weightHeight ν'.1 - weightHeight ν.1 ≤ B := by
    intro ν ν'
    have hmem : (weightHeight ν'.1 - weightHeight ν.1).toNat ∈
        S.biUnion (fun a ↦ S.image fun b ↦ (weightHeight b - weightHeight a).toNat) :=
      Finset.mem_biUnion.mpr ⟨ν.1, ν.2, Finset.mem_image.mpr ⟨ν'.1, ν'.2, rfl⟩⟩
    have hle : (weightHeight ν'.1 - weightHeight ν.1).toNat ≤ B := Finset.le_sup (f := id) hmem
    omega
  let T : Submodule R (DotAlgRing R u S) :=
    Submodule.span R {x | ∃ (wf we : List (Fin (m - 1))) (ν : S),
      wf.length ≤ B ∧ we.length ≤ B ∧ x = wordF u wf * wordE u we * idemp u ν}
  have hmem_T : ∀ (wf we : List (Fin (m - 1))) (ν : S),
      wordF (R := R) u wf * wordE u we * idemp u ν ∈ T := by
    intro wf we ν
    by_cases hwe : B < we.length
    · rw [mul_assoc, wordE_mul_idemp_eq_zero_of_length_gt u B hB we hwe ν, mul_zero]
      exact T.zero_mem
    · by_cases hwf : B < wf.length
      · have hshift : ∀ (l : List (Fin (m - 1))) (μ : S),
            wordE (R := R) u l * idemp u μ = 0 ∨
            ∃ μ' : S, wordE (R := R) u l * idemp u μ = idemp u μ' * wordE u l := by
          intro l; induction l with
          | nil => intro μ; right; exact ⟨μ, by simp [wordE]⟩
          | cons i l ih =>
            intro μ; rcases ih μ with h0 | ⟨μ', heq⟩
            · left; simp only [wordE, List.map_cons, List.prod_cons, mul_assoc]
              change genE u i * (wordE u l * idemp u μ) = 0; rw [h0, mul_zero]
            · by_cases hm : μ'.1 + simpleRoot i ∈ S
              · right
                refine ⟨⟨μ'.1 + simpleRoot i, hm⟩, ?_⟩
                simp only [wordE, List.map_cons, List.prod_cons, mul_assoc]
                change genE u i * (wordE u l * idemp u μ) =
                  idemp u ⟨μ'.1 + simpleRoot i, hm⟩ * (genE u i * wordE u l)
                rw [heq, ← mul_assoc, e_mul_idemp]; simp only [hm, ↓reduceDIte, mul_assoc]
              · left
                simp only [wordE, List.map_cons, List.prod_cons, mul_assoc]
                change genE u i * (wordE u l * idemp u μ) = 0
                rw [heq, ← mul_assoc, e_mul_idemp]; simp only [hm, ↓reduceDIte, zero_mul]
        rcases hshift we ν with h0 | ⟨μ', heq⟩
        · rw [mul_assoc, h0, mul_zero]; exact T.zero_mem
        · rw [mul_assoc, heq, ← mul_assoc,
            wordF_mul_idemp_eq_zero_of_length_gt u B hB wf hwf μ', zero_mul]
          exact T.zero_mem
      · exact Submodule.subset_span ⟨wf, we, ν, not_lt.mp hwf, not_lt.mp hwe, rfl⟩
  have hone : (1 : DotAlgRing R u S) ∈ T := by
    rw [← sum_idemp (u := u)]
    exact T.sum_mem fun ν _ ↦ by simpa [wordF, wordE] using hmem_T [] [] ν
  have hmul_idemp : ∀ (ν : S) {x : DotAlgRing R u S}, x ∈ T → idemp u ν * x ∈ T := by
    intro ν x hx
    refine Submodule.span_induction (p := fun y _ ↦ idemp u ν * y ∈ T)
      ?_ (by simp [T.zero_mem]) (fun a b _ _ ha hb ↦ by rw [mul_add]; exact T.add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact T.smul_mem c ha) hx
    rintro _ ⟨wf, we, ν', _, _, rfl⟩
    have hmoveF : ∀ (l : List (Fin (m - 1))) (μ : S),
        idemp (R := R) u μ * wordF u l = 0 ∨
        ∃ μ' : S, idemp (R := R) u μ * wordF u l = wordF u l * idemp u μ' := by
      intro l; induction l with
      | nil => intro μ; right; exact ⟨μ, by simp [wordF]⟩
      | cons i l ih =>
        intro μ
        have hstep : idemp (R := R) u μ * wordF u (i :: l) =
            (idemp u μ * genF u i) * wordF u l := by
          simp only [wordF, List.map_cons, List.prod_cons, mul_assoc]
        by_cases hm : μ.1 + simpleRoot i ∈ S
        · rcases ih ⟨μ.1 + simpleRoot i, hm⟩ with h0 | ⟨μ', heq⟩
          · left; rw [hstep, idemp_mul_f]; simp only [hm, ↓reduceDIte, mul_assoc, h0, mul_zero]
          · right; refine ⟨μ', ?_⟩
            rw [hstep, idemp_mul_f]; simp only [hm, ↓reduceDIte, mul_assoc, heq]
            simp only [wordF, List.map_cons, List.prod_cons, mul_assoc]
        · left; rw [hstep, idemp_mul_f]; simp only [hm, ↓reduceDIte, zero_mul]
    have hmoveE : ∀ (l : List (Fin (m - 1))) (μ : S),
        idemp (R := R) u μ * wordE u l = 0 ∨
        ∃ μ' : S, idemp (R := R) u μ * wordE u l = wordE u l * idemp u μ' := by
      intro l; induction l with
      | nil => intro μ; right; exact ⟨μ, by simp [wordE]⟩
      | cons i l ih =>
        intro μ
        have hstep : idemp (R := R) u μ * wordE u (i :: l) =
            (idemp u μ * genE u i) * wordE u l := by
          simp only [wordE, List.map_cons, List.prod_cons, mul_assoc]
        by_cases hm : μ.1 - simpleRoot i ∈ S
        · rcases ih ⟨μ.1 - simpleRoot i, hm⟩ with h0 | ⟨μ', heq⟩
          · left; rw [hstep, idemp_mul_e]; simp only [hm, ↓reduceDIte, mul_assoc, h0, mul_zero]
          · right; refine ⟨μ', ?_⟩
            rw [hstep, idemp_mul_e]; simp only [hm, ↓reduceDIte, mul_assoc, heq]
            simp only [wordE, List.map_cons, List.prod_cons, mul_assoc]
        · left; rw [hstep, idemp_mul_e]; simp only [hm, ↓reduceDIte, zero_mul]
    rw [← mul_assoc, ← mul_assoc]
    rcases hmoveF wf ν with h0 | ⟨μ₁, h1⟩
    · rw [h0, zero_mul, zero_mul]; exact T.zero_mem
    · rw [h1, mul_assoc (wordF u wf)]
      rcases hmoveE we μ₁ with h0 | ⟨μ₂, h2⟩
      · rw [h0, mul_zero, zero_mul]; exact T.zero_mem
      · rw [h2, ← mul_assoc (wordF u wf), mul_assoc (wordF u wf * wordE u we), idemp_mul]
        split_ifs
        · exact hmem_T wf we μ₂
        · simp [T.zero_mem]
  have hmul_F : ∀ (i : Fin (m - 1)) {x : DotAlgRing R u S}, x ∈ T → genF u i * x ∈ T := by
    intro i x hx
    refine Submodule.span_induction (p := fun y _ ↦ genF u i * y ∈ T)
      ?_ (by simp [T.zero_mem]) (fun a b _ _ ha hb ↦ by rw [mul_add]; exact T.add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact T.smul_mem c ha) hx
    rintro _ ⟨wf, we, ν, _, _, rfl⟩
    rw [← mul_assoc, ← mul_assoc]
    exact hmem_T (i :: wf) we ν
  have hmul_E : ∀ (i : Fin (m - 1)) {x : DotAlgRing R u S}, x ∈ T → genE u i * x ∈ T := by
    intro i x hx
    refine Submodule.span_induction (p := fun y _ ↦ genE u i * y ∈ T)
      ?_ (by simp [T.zero_mem]) (fun a b _ _ ha hb ↦ by rw [mul_add]; exact T.add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact T.smul_mem c ha) hx
    rintro _ ⟨wf, we, ν, _, _, rfl⟩
    have hcomm : ∀ (l : List (Fin (m - 1))),
        genE (R := R) u i * (wordF u l * wordE u we * idemp u ν) ∈ T := by
      intro l
      induction l with
      | nil =>
        simp only [wordF, List.map_nil, List.prod_nil, one_mul, ← mul_assoc]
        simpa [wordF, wordE] using hmem_T [] (i :: we) ν
      | cons j l ih =>
        have hcons : wordF (R := R) (S := S) u (j :: l) = genF u j * wordF u l := rfl
        rw [hcons, mul_assoc (genF u j), mul_assoc (genF u j), ← mul_assoc (genE u i)]
        by_cases hij : i = j
        · subst hij
          have heq : genE (R := R) u i * genF u i =
              genF u i * genE u i + ∑ μ : S, ringQInt u (weightPairing μ.1 i) • idemp u μ := by
            rw [← ef_comm_same]; abel
          rw [heq, add_mul, Finset.sum_mul]
          refine T.add_mem ?_ (T.sum_mem fun μ _ ↦ ?_)
          · rw [mul_assoc]; exact hmul_F i ih
          · rw [smul_mul_assoc]
            exact T.smul_mem _ (hmul_idemp μ (hmem_T l we ν))
        · rw [ef_comm_ne hij, mul_assoc]
          exact hmul_F j ih
    exact hcomm wf
  have hmul_free : ∀ (a : FreeAlgebra R (DotAlgGen m S)) {x : DotAlgRing R u S},
      x ∈ T → mkAlgHom (u := u) (S := S) a * x ∈ T := by
    intro a
    induction a using FreeAlgebra.induction with
    | grade0 r =>
      intro x hx
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact T.smul_mem r hx
    | grade1 g =>
      intro x hx
      cases g with
      | idemp ν => exact hmul_idemp ν hx
      | genE i => exact hmul_E i hx
      | genF i => exact hmul_F i hx
    | add a₁ a₂ h1 h2 =>
      intro x hx; rw [map_add, add_mul]; exact T.add_mem (h1 hx) (h2 hx)
    | mul a₁ a₂ h1 h2 =>
      intro x hx; rw [map_mul, mul_assoc]; exact h1 (h2 hx)
  have htop : T = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (DotAlgRel (R := R) u S) x
    simpa [mul_one] using hmul_free y hone
  exact ⟨B, htop, hmem_T⟩

/-- Triangular straightening: `DotAlgRing R u S` is spanned over `R` by products
`wordF u wf * wordE u we * idemp u ν`. -/
theorem span_wordF_wordE_idemp_eq_top (R : Type u) [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) :
    Submodule.span R {x : DotAlgRing R u S |
      ∃ (wf we : List (Fin (m - 1))) (ν : S), x = wordF u wf * wordE u we * idemp u ν} = ⊤ := by
  obtain ⟨B, htop, _⟩ := triangular_aux R u S
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span R {y : DotAlgRing R u S |
      ∃ (wf we : List (Fin (m - 1))) (ν : S),
        wf.length ≤ B ∧ we.length ≤ B ∧ y = wordF u wf * wordE u we * idemp u ν} :=
    htop.symm ▸ Submodule.mem_top
  refine Submodule.span_mono ?_ hx
  rintro y ⟨wf, we, ν, _, _, hy⟩
  exact ⟨wf, we, ν, hy⟩

/-- Triangular straightening & finite generation: `DotAlgRing R u S` is spanned over `R` by the
finite family `wordF u wf * wordE u we * idemp u ν` of bounded length, hence `Module.Finite R`. -/
theorem moduleFinite (R : Type u) [CommRing R] (u : Rˣ) {m : ℕ} (S : Finset (GlWeight m)) :
    Module.Finite R (DotAlgRing R u S) := by
  classical
  obtain ⟨B, htop, hmem_T⟩ := triangular_aux R u S
  let T : Submodule R (DotAlgRing R u S) :=
    Submodule.span R {x | ∃ (wf we : List (Fin (m - 1))) (ν : S),
      wf.length ≤ B ∧ we.length ≤ B ∧ x = wordF u wf * wordE u we * idemp u ν}
  refine Module.Finite.of_fg_top ?_
  rw [← htop]
  let finWords : Finset (List (Fin (m - 1))) :=
    (Finset.range (B + 1)).biUnion fun k ↦
      (Finset.univ : Finset (Fin k → Fin (m - 1))).image List.ofFn
  let gens : Finset (DotAlgRing R u S) :=
    (finWords ×ˢ finWords ×ˢ (Finset.univ : Finset S)).image fun p ↦
      wordF u p.1 * wordE u p.2.1 * idemp u p.2.2
  have hmem_finWords : ∀ w : List (Fin (m - 1)), w.length ≤ B → w ∈ finWords := by
    intro w hw
    refine Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩
  have hT_eq : T = Submodule.span R (gens : Set (DotAlgRing R u S)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨wf, we, ν, hwf, hwe, rfl⟩
      apply Submodule.subset_span
      dsimp only [gens]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(wf, we, ν), Finset.mem_product.mpr ⟨hmem_finWords wf hwf,
          Finset.mem_product.mpr ⟨hmem_finWords we hwe, Finset.mem_univ ν⟩⟩, rfl⟩)
    · rw [Submodule.span_le]
      intro x hx
      dsimp only [gens] at hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨⟨wf, we, ν⟩, _, rfl⟩
      exact hmem_T wf we ν
  change T.FG
  rw [hT_eq]
  exact Submodule.fg_span (Finset.finite_toSet gens)

end DotAlgRing

end DotAlgRingSection

/-! ### 3. Categorical Matrix Algebras $\dot{\mathcal{A}}(\mathfrak{gl}_m)/I_\lambda$ and
$\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ -/

section DotAlgCat

variable {K : Type u} [Field K]

/-- Matrix-style $K$-algebra of morphisms in `DotUqGlSubQuot K q m P` supported on a finite weight
set `S`. Multiplication is operator composition `(a * b) (l, k) = ∑ ν, b (ν, k) ≫ a (l, ν)`. -/
@[expose] def DotAlgOfFinset (K : Type u) [Field K] (q : K) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) : Type u :=
  ∀ p : S × S,
    ((toDotSubQuot K q m P).obj (DotUqGl.obj p.2.1) ⟶
      (toDotSubQuot K q m P).obj (DotUqGl.obj p.1.1))

namespace DotAlgOfFinset

variable {q : K} {m : ℕ} {P : GlWeight m → Prop} {S : Finset (GlWeight m)}

instance : AddCommGroup (DotAlgOfFinset K q P S) :=
  Pi.addCommGroup

instance : Module K (DotAlgOfFinset K q P S) :=
  Pi.module _ _ _

instance : Mul (DotAlgOfFinset K q P S) where
  mul a b p := ∑ ν : S, b (ν, p.2) ≫ a (p.1, ν)

instance : One (DotAlgOfFinset K q P S) where
  one p := if h : p.1 = p.2 then eqToHom (by rw [h]) else 0

@[simp]
theorem add_apply (a b : DotAlgOfFinset K q P S) (p : S × S) : (a + b) p = a p + b p := rfl

@[simp]
theorem zero_apply (p : S × S) : (0 : DotAlgOfFinset K q P S) p = 0 := rfl

@[simp]
theorem smul_apply (c : K) (a : DotAlgOfFinset K q P S) (p : S × S) :
    (c • a) p = c • a p := rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → DotAlgOfFinset K q P S) (p : S × S) :
    (∑ x ∈ s, f x) p = ∑ x ∈ s, f x p :=
  Finset.sum_apply p s f

theorem mul_apply (a b : DotAlgOfFinset K q P S) (l k : S) :
    (a * b) (l, k) = ∑ ν : S, b (ν, k) ≫ a (l, ν) := rfl

theorem one_apply (l k : S) :
    (1 : DotAlgOfFinset K q P S) (l, k) = if h : l = k then eqToHom (by rw [h]) else 0 := rfl

instance : Ring (DotAlgOfFinset K q P S) where
  left_distrib a b c := by
    funext ⟨l, k⟩
    simp only [mul_apply, add_apply, Preadditive.add_comp, Finset.sum_add_distrib]
  right_distrib a b c := by
    funext ⟨l, k⟩
    simp only [mul_apply, add_apply, Preadditive.comp_add, Finset.sum_add_distrib]
  zero_mul a := by funext ⟨l, k⟩; simp [mul_apply]
  mul_zero a := by funext ⟨l, k⟩; simp [mul_apply]
  mul_assoc a b c := by
    funext ⟨l, k⟩
    simp only [mul_apply, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [Finset.sum_comm]
  one_mul a := by
    funext ⟨l, k⟩
    rw [mul_apply, Finset.sum_eq_single l]
    · simp [one_apply]
    · intro ν _ hne; simp [one_apply, hne.symm]
    · simp
  mul_one a := by
    funext ⟨l, k⟩
    rw [mul_apply, Finset.sum_eq_single k]
    · simp [one_apply]
    · intro ν _ hne; simp [one_apply, hne]
    · simp

instance : Algebra K (DotAlgOfFinset K q P S) :=
  Algebra.ofModule
    (fun c a b ↦ by
      funext ⟨l, k⟩
      simp only [mul_apply, smul_apply, Linear.comp_smul, Finset.smul_sum])
    (fun c a b ↦ by
      funext ⟨l, k⟩
      simp only [mul_apply, smul_apply, Linear.smul_comp, Finset.smul_sum])

/-- Orthogonal idempotent $\mathbf{1}_\nu \in \mathrm{DotAlgOfFinset}$. -/
@[expose] def idemp (ν : S) : DotAlgOfFinset K q P S :=
  fun p ↦ if h : p.1 = ν ∧ p.2 = ν then eqToHom (by rw [h.1, h.2]) else 0

/-- Raising operator $E_i^{(r)} \in \mathrm{DotAlgOfFinset}$. -/
@[expose] def eDivElem (i : Fin (m - 1)) (r : ℕ) : DotAlgOfFinset K q P S :=
  fun p ↦ if h : p.1.1 = p.2.1 + r • simpleRoot i then
    (toDotSubQuot K q m P).map (DotUqGl.eDiv i r p.2.1) ≫ eqToHom (by rw [h])
  else 0

/-- Lowering operator $F_i^{(r)} \in \mathrm{DotAlgOfFinset}$. -/
@[expose] def fDivElem (i : Fin (m - 1)) (r : ℕ) : DotAlgOfFinset K q P S :=
  fun p ↦ if h : p.1.1 = p.2.1 - r • simpleRoot i then
    (toDotSubQuot K q m P).map (DotUqGl.fDiv i r p.2.1) ≫ eqToHom (by rw [h])
  else 0

theorem idemp_mul_idemp (ν ν' : S) :
    idemp (K := K) (q := q) (P := P) ν * idemp ν' =
      if ν = ν' then idemp ν else 0 := by
  funext ⟨l, k⟩
  rw [mul_apply]
  split_ifs with hν
  · subst hν
    rw [Finset.sum_eq_single ν]
    · simp only [idemp]
      by_cases hlk : l = ν ∧ k = ν
      · simp only [hlk.1, hlk.2, and_self, ↓reduceDIte, eqToHom_trans]
      · simp only [hlk, ↓reduceDIte]
        by_cases hk : k = ν
        · have hl : l ≠ ν := fun h ↦ hlk ⟨h, hk⟩
          simp [hl]
        · simp [hk]
    · intro μ _ hμ; simp [idemp, hμ]
    · simp
  · rw [zero_apply]
    apply Finset.sum_eq_zero; intro μ _
    by_cases h1 : μ = ν'
    · subst h1; simp [idemp, Ne.symm hν]
    · simp [idemp, h1]

theorem sum_idemp : ∑ ν : S, idemp (K := K) (q := q) (P := P) ν = 1 := by
  funext ⟨l, k⟩
  rw [sum_apply, one_apply, Finset.sum_eq_single l]
  · simp only [idemp]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [Ne.symm hlk, hlk]
  · intro ν _ hν; simp [idemp, hν.symm]
  · simp

end DotAlgOfFinset

/-- The finite-dimensional algebra $\dot{\mathcal{A}}(\mathfrak{gl}_m)/I_\lambda$
(`arXiv:1210.6437v4`, §4.4). -/
abbrev DotAlgQuot (K : Type u) [Field K] (q : K) {m : ℕ} (lam : GlWeight m) : Type u :=
  DotAlgOfFinset K q (Dominates lam) (dominatedFinset lam)

/-- The degree-$K$ block $\dot{\mathcal{A}}^n(\mathfrak{gl}_m)_K$ of
$\dot{\mathcal{A}}^n(\mathfrak{gl}_m)$. -/
abbrev DotAlgTrunc (K : Type u) [Field K] (q : K) (m n K_deg : ℕ) : Type u :=
  DotAlgOfFinset K q (IsNBounded n) (nBoundedSumFinset m n K_deg)

end DotAlgCat

end Papers.arxiv_1210_6437
