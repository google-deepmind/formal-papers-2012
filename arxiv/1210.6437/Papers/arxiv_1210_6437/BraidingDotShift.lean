/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotPhi

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induction Principle and Horizontal Whiskering on $\dot{U}^n(\mathfrak{gl}_m)$

Provides the structural induction principle `dotTrunc_hom_ind`, length casts `dotTruncHomCast` /
`dotTruncHomCastGl`, contiguous shift embeddings `dotShiftFunctor`, and horizontal whiskering
functors `dotTruncWhiskerLeft` and `dotTruncWhiskerRight` (with their interchange law
`dotTruncWhisker_interchange`) for the monoidal category $\dot{U}^n(\mathfrak{gl}_\bullet)$.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section DotTruncEmbed

variable {K : Type u} [Field K]

theorem dotTrunc_comm_E {q : K} {m n : ℕ} {i j : Fin (m - 1)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) j s k ≫ dotTruncE i r (k + s • simpleRoot j) =
      dotTruncE i r k ≫ dotTruncE j s (k + r • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          ext x; simp only [Pi.add_apply]; ring)) := by
  have h := toLinearQuot_map_eq_zero (K := K)
    (DotRelPred.rel_comm_E (K := K) (q := q) hfar r s k)
  have h2 := congrArg (toDotSubQuot K q m (IsNBounded n)).map h
  rw [Functor.map_zero, Functor.map_sub, Functor.map_sub, sub_eq_zero] at h2
  simpa only [dotTruncE, DotUqGl.eDiv, Functor.map_comp, eqToHom_map] using h2

theorem dotTrunc_comm_F {q : K} {m n : ℕ} {i j : Fin (m - 1)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) j s k ≫ dotTruncF i r (k - s • simpleRoot j) =
      dotTruncF i r k ≫ dotTruncF j s (k - r • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          ext x; simp only [Pi.sub_apply]; ring)) := by
  have h := toLinearQuot_map_eq_zero (K := K)
    (DotRelPred.rel_comm_F (K := K) (q := q) hfar r s k)
  have h2 := congrArg (toDotSubQuot K q m (IsNBounded n)).map h
  rw [Functor.map_zero, Functor.map_sub, Functor.map_sub, sub_eq_zero] at h2
  simpa only [dotTruncF, DotUqGl.fDiv, Functor.map_comp, eqToHom_map] using h2

theorem dotTrunc_serre_F {q : K} {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) i 1 k ≫
      dotTruncF j 1 (k - 1 • simpleRoot i) ≫
      dotTruncF i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) =
      dotTruncF j 1 k ≫ dotTruncF i 2 (k - 1 • simpleRoot j) ≫
        eqToHom (congrArg (dotTruncObj m n) (by abel)) +
      dotTruncF i 2 k ≫ dotTruncF j 1 (k - 2 • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by abel)) := by
  have h := toLinearQuot_map_eq_zero (K := K)
    (DotRelPred.rel_serre_F (K := K) (q := q) hadj k)
  have h2 := congrArg (toDotSubQuot K q m (IsNBounded n)).map h
  rw [Functor.map_zero, Functor.map_sub, Functor.map_sub, sub_eq_zero,
    Functor.map_add, Functor.map_add] at h2
  simpa only [dotTruncF, DotUqGl.fDiv, Functor.map_comp, eqToHom_map] using h2

/-- Structural induction principle for morphisms in `DotUqGlTrunc K q m n`: any property closed
under `0`, `+`, `•`, `𝟙`, `≫`, and holding on all divided-power generators `dotTruncE` and
`dotTruncF`, holds for every morphism. -/
theorem dotTrunc_hom_ind {q : K} {m n : ℕ}
    (P : ∀ {X Y : DotUqGlTrunc K q m n}, (X ⟶ Y) → Prop)
    (hzero : ∀ {X Y}, P (0 : X ⟶ Y))
    (hadd : ∀ {X Y} {f g : X ⟶ Y}, P f → P g → P (f + g))
    (hsmul : ∀ {X Y} (c : K) {f : X ⟶ Y}, P f → P (c • f))
    (hid : ∀ (k : GlWeight m), P (𝟙 (dotTruncObj (K := K) (q := q) m n k)))
    (hcomp : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, P f → P g → P (f ≫ g))
    (hE : ∀ (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m), P (dotTruncE (q := q) (n := n) i r k))
    (hF : ∀ (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m), P (dotTruncF (q := q) (n := n) i r k))
    {X Y : DotUqGlTrunc K q m n} (f : X ⟶ Y) : P f := by
  have hpath : ∀ {V W : DotVertex m} (p : Quiver.Path V W),
      P ((toDotSubQuot K q m (IsNBounded n)).map
        ((toDotUqGl K q m).map (Finsupp.single p (1 : K) :
          (FreeDotUqGl.mk V : FreeDotUqGl K m) ⟶ FreeDotUqGl.mk W))) := by
    intro V W p
    induction p with
    | nil =>
      have h1 : (Finsupp.single Quiver.Path.nil (1 : K) :
          (FreeDotUqGl.mk V : FreeDotUqGl K m) ⟶ FreeDotUqGl.mk V) = 𝟙 (FreeDotUqGl.mk V) := rfl
      rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact hid V.weight
    | @cons W' Z p' e ih =>
      let fp : (FreeDotUqGl.mk V : FreeDotUqGl K m) ⟶ FreeDotUqGl.mk W' :=
        Finsupp.single p' (1 : K)
      let fe : (FreeDotUqGl.mk W' : FreeDotUqGl K m) ⟶ FreeDotUqGl.mk Z :=
        Finsupp.single (Quiver.Path.nil.cons e) (1 : K)
      have hcomp_free : (Finsupp.single (p'.cons e) (1 : K) :
          (FreeDotUqGl.mk V : FreeDotUqGl K m) ⟶ FreeDotUqGl.mk Z) = fp ≫ fe := by
        -- Unfold composition `fp ≫ fe` in `FreeDotUqGl` to `pathCompFinsupp`.
        change Finsupp.single (p'.cons e) (1 : K) =
          pathCompFinsupp (Finsupp.single p' 1) (Finsupp.single (Quiver.Path.nil.cons e) 1)
        rw [pathCompFinsupp_single, mul_one]; rfl
      rw [hcomp_free, Functor.map_comp, Functor.map_comp]
      refine hcomp ih ?_
      rcases W' with ⟨w'⟩; rcases Z with ⟨z⟩
      cases e with
      | genE i r => exact hE i r w'
      | genF i r => exact hF i r w'
  rcases X with ⟨⟨X0⟩⟩
  rcases Y with ⟨⟨Y0⟩⟩
  obtain ⟨g1, rfl⟩ := (toLinearQuot K (WeightKillPred K q m (IsNBounded n))).map_surjective f
  obtain ⟨g0, rfl⟩ := (toLinearQuot K (DotRelPred K q m)).map_surjective g1
  -- Unfold `toLinearQuot` compositions to `toDotSubQuot` and `toDotUqGl`.
  change P ((toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map g0))
  refine Finsupp.induction_linear g0 ?_ ?_ ?_
  · rw [Functor.map_zero, Functor.map_zero]; exact hzero
  · intro f₁ f₂ h₁ h₂
    rw [Functor.map_add, Functor.map_add]; exact hadd h₁ h₂
  · intro p c
    have hsc : (Finsupp.single p c : X0 ⟶ Y0) = c • (Finsupp.single p (1 : K) : X0 ⟶ Y0) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, Functor.map_smul, Functor.map_smul]
    exact hsmul c (hpath p)

/-- Cast a morphism in `DotUqGlTrunc` along an equality of lengths `m₁ = m₂` on `GlWeight`. -/
@[expose] def dotTruncHomCastGl {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂) {w₁ w₂ : GlWeight m₂}
    (g : dotTruncObj (K := K) (q := q) m₂ n w₁ ⟶ dotTruncObj m₂ n w₂) :
    dotTruncObj (K := K) (q := q) m₁ n (fun i ↦ w₁ (Fin.cast h i)) ⟶
      dotTruncObj m₁ n (fun i ↦ w₂ (Fin.cast h i)) := by
  subst h; exact g

/-- Cast a morphism in `DotUqGlTrunc` along an equality of lengths `m₁ = m₂` on `ℕ`-weights. -/
@[expose] def dotTruncHomCast {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂) {w₁ w₂ : Fin m₂ → ℕ}
    (g : dotTruncObj (K := K) (q := q) m₂ n (natToGlWeight w₁) ⟶
      dotTruncObj m₂ n (natToGlWeight w₂)) :
    dotTruncObj (K := K) (q := q) m₁ n (natToGlWeight (fun i ↦ w₁ (Fin.cast h i))) ⟶
      dotTruncObj m₁ n (natToGlWeight (fun i ↦ w₂ (Fin.cast h i))) := by
  subst h; exact g

@[simp] theorem dotTruncHomCast_rfl {q : K} {n m : ℕ} {w₁ w₂ : Fin m → ℕ}
    (g : dotTruncObj (K := K) (q := q) m n (natToGlWeight w₁) ⟶
      dotTruncObj m n (natToGlWeight w₂)) :
    dotTruncHomCast rfl g = g := rfl

@[simp] theorem dotTruncHomCast_id {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂) (w : Fin m₂ → ℕ) :
    dotTruncHomCast (K := K) (q := q) (n := n) h
      (𝟙 (dotTruncObj m₂ n (natToGlWeight w))) = 𝟙 _ := by
  subst h; rfl

theorem dotTruncHomCast_comp {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂) {w₁ w₂ w₃ : Fin m₂ → ℕ}
    (f : dotTruncObj (K := K) (q := q) m₂ n (natToGlWeight w₁) ⟶
      dotTruncObj m₂ n (natToGlWeight w₂))
    (g : dotTruncObj m₂ n (natToGlWeight w₂) ⟶ dotTruncObj m₂ n (natToGlWeight w₃)) :
    dotTruncHomCast h (f ≫ g) = dotTruncHomCast h f ≫ dotTruncHomCast h g := by
  subst h; rfl

theorem dotTruncHomCast_trans {q : K} {n m₁ m₂ m₃ : ℕ} (h₁ : m₁ = m₂) (h₂ : m₂ = m₃)
    {w₁ w₂ : Fin m₃ → ℕ}
    (g : dotTruncObj (K := K) (q := q) m₃ n (natToGlWeight w₁) ⟶
      dotTruncObj m₃ n (natToGlWeight w₂)) :
    dotTruncHomCast h₁ (dotTruncHomCast h₂ g) = dotTruncHomCast (h₁.trans h₂) g := by
  subst h₁; subst h₂; rfl

@[simp] theorem dotTruncHomCast_zero {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂) {w₁ w₂ : Fin m₂ → ℕ} :
    dotTruncHomCast (K := K) (q := q) (n := n) h
      (0 : dotTruncObj m₂ n (natToGlWeight w₁) ⟶ dotTruncObj m₂ n (natToGlWeight w₂)) = 0 := by
  subst h; rfl

theorem dotTruncHomCast_add {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂) {w₁ w₂ : Fin m₂ → ℕ}
    (f g : dotTruncObj (K := K) (q := q) m₂ n (natToGlWeight w₁) ⟶
      dotTruncObj m₂ n (natToGlWeight w₂)) :
    dotTruncHomCast h (f + g) = dotTruncHomCast h f + dotTruncHomCast h g := by
  subst h; rfl

theorem dotTruncHomCast_smul {q : K} {n m₁ m₂ : ℕ} (h : m₁ = m₂) (c : K) {w₁ w₂ : Fin m₂ → ℕ}
    (f : dotTruncObj (K := K) (q := q) m₂ n (natToGlWeight w₁) ⟶
      dotTruncObj m₂ n (natToGlWeight w₂)) :
    dotTruncHomCast h (c • f) = c • dotTruncHomCast h f := by
  subst h; rfl

theorem dotTruncHomCast_eqToHom {q : K} {n m₁ m₂ : ℕ} (hm : m₁ = m₂) {w₁ w₂ : Fin m₂ → ℕ}
    (hw : natToGlWeight w₁ = natToGlWeight w₂) :
    dotTruncHomCast (K := K) (q := q) (n := n) hm
      (eqToHom (congrArg (dotTruncObj m₂ n) hw)) =
    eqToHom (congrArg (dotTruncObj m₁ n) (by subst hm; exact hw)) := by
  subst hm; rfl

theorem dotTruncHomCast_eq_gl {q : K} {n m₁ m₂ : ℕ} (hm : m₁ = m₂) {w₁ w₂ : Fin m₂ → ℕ}
    {g₁ g₂ : GlWeight m₂} (he₁ : natToGlWeight w₁ = g₁) (he₂ : g₂ = natToGlWeight w₂)
    (mid : dotTruncObj (K := K) (q := q) m₂ n g₁ ⟶ dotTruncObj m₂ n g₂) :
    dotTruncHomCast hm (eqToHom (congrArg (dotTruncObj m₂ n) he₁) ≫ mid ≫
        eqToHom (congrArg (dotTruncObj m₂ n) he₂)) =
      eqToHom (congrArg (dotTruncObj m₁ n) (by subst hm; exact he₁)) ≫
        dotTruncHomCastGl hm mid ≫
        eqToHom (congrArg (dotTruncObj m₁ n) (by subst hm; exact he₂)) := by
  subst hm; rfl

/-- Specification for a contiguous-shift embedding of `DotUqGlTrunc K q m n` into
`DotUqGlTrunc K q M n`. -/
structure DotShiftSpec (m M n : ℕ) where
  /-- Starting index offset of the embedded block inside `Fin M`. -/
  shift : ℕ
  hshift : shift + m ≤ M
  /-- Weight-embedding map from $\mathfrak{gl}_m$-weights to $\mathfrak{gl}_M$-weights. -/
  embed : GlWeight m → GlWeight M
  embed_add : ∀ (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ),
    embed (k + r • simpleRoot i) =
      embed k + r • simpleRoot ⟨shift + i.val, by have := hshift; omega⟩
  embed_sub : ∀ (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ),
    embed (k - r • simpleRoot i) =
      embed k - r • simpleRoot ⟨shift + i.val, by have := hshift; omega⟩
  embed_pairing : ∀ (k : GlWeight m) (i : Fin (m - 1)),
    weightPairing (embed k) ⟨shift + i.val, by have := hshift; omega⟩ = weightPairing k i
  embed_not_nBounded : ∀ (k : GlWeight m), ¬ IsNBounded n k → ¬ IsNBounded n (embed k)

/-- `FreeDotUqGl.LiftData` induced by a contiguous shift specification `S`. -/
@[expose] def dotShiftLiftData (q : K) {m M n : ℕ} (S : DotShiftSpec m M n) :
    FreeDotUqGl.LiftData K m (DotUqGlTrunc K q M n) where
  obj k := dotTruncObj M n (S.embed k)
  mapE i r k :=
    dotTruncE (q := q) (n := n) ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) ≫
      eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i r).symm)
  mapF i r k :=
    dotTruncF (q := q) (n := n) ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) ≫
      eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i r).symm)

private theorem dotShiftLift_map_eqToHom (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    {k₁ k₂ : GlWeight m} (h : FreeDotUqGl.ofWeight k₁ = FreeDotUqGl.ofWeight k₂) :
    (FreeDotUqGl.lift (dotShiftLiftData (K := K) q S)).map (eqToHom h) =
      eqToHom (show dotTruncObj (K := K) (q := q) M n (S.embed k₁) =
        dotTruncObj M n (S.embed k₂) by cases h; rfl) := by
  cases h; simp [dotShiftLiftData]

private theorem dotShift_E_eqToHom {q : K} {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (r : ℕ) {w₁ w₂ : GlWeight M} (h : w₁ = w₂) :
    eqToHom (congrArg (dotTruncObj (K := K) (q := q) M n) h) ≫
      dotTruncE ⟨S.shift + i.val, by have := S.hshift; omega⟩ r w₂ =
    dotTruncE ⟨S.shift + i.val, by have := S.hshift; omega⟩ r w₁ ≫
      eqToHom (congrArg (dotTruncObj M n) (congrArg (· + r • simpleRoot _) h)) := by
  subst h; simp

private theorem dotShift_F_eqToHom {q : K} {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (r : ℕ) {w₁ w₂ : GlWeight M} (h : w₁ = w₂) :
    eqToHom (congrArg (dotTruncObj (K := K) (q := q) M n) h) ≫
      dotTruncF ⟨S.shift + i.val, by have := S.hshift; omega⟩ r w₂ =
    dotTruncF ⟨S.shift + i.val, by have := S.hshift; omega⟩ r w₁ ≫
      eqToHom (congrArg (dotTruncObj M n) (congrArg (· - r • simpleRoot _) h)) := by
  subst h; simp

private theorem dotShiftLift_rel_switch (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotShiftLiftData (K := K) q S)).map
      (FreeDotUqGl.fDiv i s k ≫ FreeDotUqGl.eDiv i r (k - s • simpleRoot i) -
        ∑ t ∈ range (min r s + 1), qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
          if ht : t ≤ r ∧ t ≤ s then
            FreeDotUqGl.eDiv i (r - t) k ≫
              FreeDotUqGl.fDiv i (s - t) (k + (r - t) • simpleRoot i) ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (weight_switch_eq k i ht))
          else 0) = 0 := by
  have hs := S.hshift
  let F := FreeDotUqGl.lift (dotShiftLiftData (K := K) q S)
  -- Fold `FreeDotUqGl.lift (dotShiftLiftData ...)` into the local abbreviation `F`.
  change F.map _ = 0
  rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, FreeDotUqGl.lift_map_fDiv,
    FreeDotUqGl.lift_map_eDiv, Functor.map_sum]
  have hR : ∀ t ∈ range (min r s + 1),
      F.map (qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
        if ht : t ≤ r ∧ t ≤ s then
          FreeDotUqGl.eDiv i (r - t) k ≫
            FreeDotUqGl.fDiv i (s - t) (k + (r - t) • simpleRoot i) ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (weight_switch_eq k i ht))
        else 0) =
      qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
        if ht : t ≤ r ∧ t ≤ s then
          (dotTruncE ⟨S.shift + i.val, by omega⟩ (r - t) (S.embed k) ≫
            eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i (r - t)).symm)) ≫
          (dotTruncF ⟨S.shift + i.val, by omega⟩ (s - t)
              (S.embed (k + (r - t) • simpleRoot i)) ≫
            eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ i (s - t)).symm)) ≫
          eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (weight_switch_eq k i ht)))
        else 0 := by
    intro t _
    rw [Functor.map_smul]; congr 1
    split_ifs with ht
    · rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
        FreeDotUqGl.lift_map_fDiv, dotShiftLift_map_eqToHom]; rfl
    · exact F.map_zero _ _
  rw [Finset.sum_congr rfl hR]
  exact (show (dotTruncF ⟨S.shift + i.val, by omega⟩ s (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i s).symm)) ≫
      (dotTruncE ⟨S.shift + i.val, by omega⟩ r (S.embed (k - s • simpleRoot i)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ i r).symm)) =
    ∑ t ∈ range (min r s + 1), qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
      if ht : t ≤ r ∧ t ≤ s then
        (dotTruncE ⟨S.shift + i.val, by omega⟩ (r - t) (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i (r - t)).symm)) ≫
        (dotTruncF ⟨S.shift + i.val, by omega⟩ (s - t) (S.embed (k + (r - t) • simpleRoot i)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ i (s - t)).symm)) ≫
        eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (weight_switch_eq k i ht)))
      else 0 by
    rw [Category.assoc, ← Category.assoc (eqToHom _),
      dotShift_E_eqToHom S i r (S.embed_sub k i s).symm,
      Category.assoc, eqToHom_trans, ← Category.assoc (dotTruncF _ _ _),
      dotTrunc_switch (K := K) (q := q) (n := n) ⟨S.shift + i.val, by omega⟩ r s (S.embed k),
      Preadditive.sum_comp, S.embed_pairing]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Linear.smul_comp]; congr 1
    split_ifs with ht
    · simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _),
        dotShift_F_eqToHom S i (s - t) (S.embed_add k i (r - t)).symm]
      simp only [Category.assoc, eqToHom_trans]
    · simp)

private theorem dotShiftLift_rel_serre_E (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotShiftLiftData (K := K) q S)).map
      (FreeDotUqGl.eDiv i 1 k ≫ FreeDotUqGl.eDiv j 1 (k + 1 • simpleRoot i) ≫
        FreeDotUqGl.eDiv i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) -
      (FreeDotUqGl.eDiv j 1 k ≫ FreeDotUqGl.eDiv i 2 (k + 1 • simpleRoot j) ≫
          eqToHom (congrArg FreeDotUqGl.ofWeight (by abel)) +
        FreeDotUqGl.eDiv i 2 k ≫ FreeDotUqGl.eDiv j 1 (k + 2 • simpleRoot i) ≫
          eqToHom (congrArg FreeDotUqGl.ofWeight (by abel)))) = 0 := by
  have hs := S.hshift
  have hadj' :
      (S.shift + i.val) + 1 = S.shift + j.val ∨ (S.shift + j.val) + 1 = S.shift + i.val := by
    omega
  rw [Functor.map_sub, sub_eq_zero, Functor.map_add, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv,
    FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv,
    FreeDotUqGl.lift_map_eDiv, dotShiftLift_map_eqToHom, dotShiftLift_map_eqToHom]
  exact (show (dotTruncE ⟨S.shift + i.val, by omega⟩ 1 (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i 1).symm)) ≫
      (dotTruncE ⟨S.shift + j.val, by omega⟩ 1 (S.embed (k + 1 • simpleRoot i)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ j 1).symm)) ≫
      (dotTruncE ⟨S.shift + i.val, by omega⟩ 1
          (S.embed (k + 1 • simpleRoot i + 1 • simpleRoot j)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ i 1).symm)) =
    (dotTruncE ⟨S.shift + j.val, by omega⟩ 1 (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add k j 1).symm)) ≫
      (dotTruncE ⟨S.shift + i.val, by omega⟩ 2 (S.embed (k + 1 • simpleRoot j)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ i 2).symm)) ≫
      eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (by
        simp only [two_nsmul, one_nsmul]; rw [← add_assoc, add_right_comm k]))) +
    (dotTruncE ⟨S.shift + i.val, by omega⟩ 2 (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i 2).symm)) ≫
      (dotTruncE ⟨S.shift + j.val, by omega⟩ 1 (S.embed (k + 2 • simpleRoot i)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ j 1).symm)) ≫
      eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (by
        simp only [two_nsmul, one_nsmul]; rw [← add_assoc, add_right_comm (k + _)]))) by
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom _), dotShift_E_eqToHom S j 1 (S.embed_add k i 1).symm,
      Category.assoc, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans,
      ← Category.assoc (eqToHom _),
      dotShift_E_eqToHom S i 1 ((congrArg (· + 1 • simpleRoot ⟨S.shift + j.val, by omega⟩)
        (S.embed_add k i 1)).symm.trans (S.embed_add (k + 1 • simpleRoot i) j 1).symm),
      ← Category.assoc (eqToHom _), dotShift_E_eqToHom S i 2 (S.embed_add k j 1).symm,
      ← Category.assoc (eqToHom _), dotShift_E_eqToHom S j 1 (S.embed_add k i 2).symm]
    simp only [Category.assoc, eqToHom_trans]
    have hS_eq : S.embed k + 1 • simpleRoot ⟨S.shift + i.val, by omega⟩ +
        1 • simpleRoot ⟨S.shift + j.val, by omega⟩ +
        1 • simpleRoot ⟨S.shift + i.val, by omega⟩ =
        S.embed (k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i) := by
      rw [S.embed_add, S.embed_add, S.embed_add]
    have hS := congrArg (fun g ↦ g ≫ eqToHom (congrArg (dotTruncObj (K := K) (q := q) M n) hS_eq))
      (dotTrunc_serre_E (K := K) (q := q) (n := n) hadj' (S.embed k))
    simp only [Category.assoc, Preadditive.add_comp, eqToHom_trans] at hS
    exact hS)

private theorem dotShiftLift_rel_serre_F (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotShiftLiftData (K := K) q S)).map
      (FreeDotUqGl.fDiv i 1 k ≫ FreeDotUqGl.fDiv j 1 (k - 1 • simpleRoot i) ≫
        FreeDotUqGl.fDiv i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) -
      (FreeDotUqGl.fDiv j 1 k ≫ FreeDotUqGl.fDiv i 2 (k - 1 • simpleRoot j) ≫
          eqToHom (congrArg FreeDotUqGl.ofWeight (by abel)) +
        FreeDotUqGl.fDiv i 2 k ≫ FreeDotUqGl.fDiv j 1 (k - 2 • simpleRoot i) ≫
          eqToHom (congrArg FreeDotUqGl.ofWeight (by abel)))) = 0 := by
  have hs := S.hshift
  have hadj' :
      (S.shift + i.val) + 1 = S.shift + j.val ∨ (S.shift + j.val) + 1 = S.shift + i.val := by
    omega
  rw [Functor.map_sub, sub_eq_zero, Functor.map_add, Functor.map_comp, Functor.map_comp,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv,
    FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv,
    FreeDotUqGl.lift_map_fDiv, dotShiftLift_map_eqToHom, dotShiftLift_map_eqToHom]
  exact (show (dotTruncF ⟨S.shift + i.val, by omega⟩ 1 (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i 1).symm)) ≫
      (dotTruncF ⟨S.shift + j.val, by omega⟩ 1 (S.embed (k - 1 • simpleRoot i)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ j 1).symm)) ≫
      (dotTruncF ⟨S.shift + i.val, by omega⟩ 1
          (S.embed (k - 1 • simpleRoot i - 1 • simpleRoot j)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ i 1).symm)) =
    (dotTruncF ⟨S.shift + j.val, by omega⟩ 1 (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k j 1).symm)) ≫
      (dotTruncF ⟨S.shift + i.val, by omega⟩ 2 (S.embed (k - 1 • simpleRoot j)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ i 2).symm)) ≫
      eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (by
        simp only [two_nsmul, one_nsmul]; rw [sub_add_eq_sub_sub, sub_right_comm k]))) +
    (dotTruncF ⟨S.shift + i.val, by omega⟩ 2 (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i 2).symm)) ≫
      (dotTruncF ⟨S.shift + j.val, by omega⟩ 1 (S.embed (k - 2 • simpleRoot i)) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ j 1).symm)) ≫
      eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (by
        simp only [two_nsmul, one_nsmul]; rw [sub_add_eq_sub_sub, sub_right_comm (k - _)]))) by
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom _), dotShift_F_eqToHom S j 1 (S.embed_sub k i 1).symm,
      Category.assoc, ← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans,
      ← Category.assoc (eqToHom _),
      dotShift_F_eqToHom S i 1 ((congrArg (· - 1 • simpleRoot ⟨S.shift + j.val, by omega⟩)
        (S.embed_sub k i 1)).symm.trans (S.embed_sub (k - 1 • simpleRoot i) j 1).symm),
      ← Category.assoc (eqToHom _), dotShift_F_eqToHom S i 2 (S.embed_sub k j 1).symm,
      ← Category.assoc (eqToHom _), dotShift_F_eqToHom S j 1 (S.embed_sub k i 2).symm]
    simp only [Category.assoc, eqToHom_trans]
    have hS_eq : S.embed k - 1 • simpleRoot ⟨S.shift + i.val, by omega⟩ -
        1 • simpleRoot ⟨S.shift + j.val, by omega⟩ -
        1 • simpleRoot ⟨S.shift + i.val, by omega⟩ =
        S.embed (k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i) := by
      rw [S.embed_sub, S.embed_sub, S.embed_sub]
    have hS := congrArg (fun g ↦ g ≫ eqToHom (congrArg (dotTruncObj (K := K) (q := q) M n) hS_eq))
      (dotTrunc_serre_F (K := K) (q := q) (n := n) hadj' (S.embed k))
    simp only [Category.assoc, Preadditive.add_comp, eqToHom_trans] at hS
    exact hS)

theorem dotShiftLift_rel_zero (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    {X Y : FreeDotUqGl K m} {f : X ⟶ Y} (hf : DotRelPred K q m f) :
    (FreeDotUqGl.lift (dotShiftLiftData (K := K) q S)).map f = 0 := by
  have hs := S.hshift
  let data := dotShiftLiftData (K := K) q S
  let F := FreeDotUqGl.lift data
  have heq_f := @dotShiftLift_map_eqToHom K _ q m M n S
  have hE_shift := @dotShift_E_eqToHom K _ q m M n S
  have hF_shift := @dotShift_F_eqToHom K _ q m M n S
  -- Fold `FreeDotUqGl.lift data` into the local abbreviation `F`.
  change F.map f = 0
  cases hf with
  | eDiv_zero i k =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id,
      FreeDotUqGl.lift_map_eDiv, heq_f]
    exact (show (dotTruncE (K := K) (q := q) (n := n) ⟨S.shift + i.val, by omega⟩ 0 (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i 0).symm)) ≫
        eqToHom (congrArg (dotTruncObj M n)
          (by simp : S.embed (k + 0 • simpleRoot i) = S.embed k)) =
        𝟙 (dotTruncObj M n (S.embed k)) by
      rw [Category.assoc, eqToHom_trans, dotTruncE_zero])
  | fDiv_zero i k =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, CategoryTheory.Functor.map_id,
      FreeDotUqGl.lift_map_fDiv, heq_f]
    exact (show (dotTruncF (K := K) (q := q) (n := n) ⟨S.shift + i.val, by omega⟩ 0 (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i 0).symm)) ≫
        eqToHom (congrArg (dotTruncObj M n)
          (by simp : S.embed (k - 0 • simpleRoot i) = S.embed k)) =
        𝟙 (dotTruncObj M n (S.embed k)) by
      rw [Category.assoc, eqToHom_trans, dotTruncF_zero])
  | rel_switch i r s k =>
    exact dotShiftLift_rel_switch q S i r s k
  | @rel_comm_EF i j hij r s k =>
    have hij' : (⟨S.shift + i.val, by omega⟩ : Fin (M - 1)) ≠ ⟨S.shift + j.val, by omega⟩ := by
      intro heq; apply hij; ext; have := congrArg Fin.val heq; dsimp only at this; omega
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv,
      FreeDotUqGl.lift_map_fDiv, heq_f]
    exact (show (dotTruncF ⟨S.shift + j.val, by omega⟩ s (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k j s).symm)) ≫
        (dotTruncE ⟨S.shift + i.val, by omega⟩ r (S.embed (k - s • simpleRoot j)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ i r).symm)) =
      (dotTruncE ⟨S.shift + i.val, by omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i r).symm)) ≫
        (dotTruncF ⟨S.shift + j.val, by omega⟩ s (S.embed (k + r • simpleRoot i)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ j s).symm)) ≫
        eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (by abel))) by
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _), hE_shift i r (S.embed_sub k j s).symm,
        ← Category.assoc (eqToHom _), hF_shift j s (S.embed_add k i r).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncF _ _ _),
        dotTrunc_comm_EF (K := K) (q := q) (n := n) hij' r s (S.embed k)]
      simp only [Category.assoc, eqToHom_trans])
  | @rel_serre_E i j hadj k =>
    exact dotShiftLift_rel_serre_E q S hadj k
  | @rel_serre_F i j hadj k =>
    exact dotShiftLift_rel_serre_F q S hadj k
  | @rel_comm_E i j hfar r s k =>
    have hfar' :
        (S.shift + i.val) + 1 < S.shift + j.val ∨ (S.shift + j.val) + 1 < S.shift + i.val := by
      omega
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv,
      FreeDotUqGl.lift_map_eDiv, heq_f]
    exact (show (dotTruncE ⟨S.shift + j.val, by omega⟩ s (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add k j s).symm)) ≫
        (dotTruncE ⟨S.shift + i.val, by omega⟩ r (S.embed (k + s • simpleRoot j)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ i r).symm)) =
      (dotTruncE ⟨S.shift + i.val, by omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i r).symm)) ≫
        (dotTruncE ⟨S.shift + j.val, by omega⟩ s (S.embed (k + r • simpleRoot i)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ j s).symm)) ≫
        eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (by abel))) by
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _), hE_shift i r (S.embed_add k j s).symm,
        ← Category.assoc (eqToHom _), hE_shift j s (S.embed_add k i r).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncE _ _ _),
        dotTrunc_comm_E (K := K) (q := q) (n := n) hfar' r s (S.embed k)]
      simp only [Category.assoc, eqToHom_trans])
  | @rel_comm_F i j hfar r s k =>
    have hfar' :
        (S.shift + i.val) + 1 < S.shift + j.val ∨ (S.shift + j.val) + 1 < S.shift + i.val := by
      omega
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv,
      FreeDotUqGl.lift_map_fDiv, heq_f]
    exact (show (dotTruncF ⟨S.shift + j.val, by omega⟩ s (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k j s).symm)) ≫
        (dotTruncF ⟨S.shift + i.val, by omega⟩ r (S.embed (k - s • simpleRoot j)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ i r).symm)) =
      (dotTruncF ⟨S.shift + i.val, by omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i r).symm)) ≫
        (dotTruncF ⟨S.shift + j.val, by omega⟩ s (S.embed (k - r • simpleRoot i)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ j s).symm)) ≫
        eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (by abel))) by
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _), hF_shift i r (S.embed_sub k j s).symm,
        ← Category.assoc (eqToHom _), hF_shift j s (S.embed_sub k i r).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncF _ _ _),
        dotTrunc_comm_F (K := K) (q := q) (n := n) hfar' r s (S.embed k)]
      simp only [Category.assoc, eqToHom_trans])
  | rel_div_E i r s k =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_smul, Functor.map_comp,
      FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv, heq_f]
    exact (show (dotTruncE ⟨S.shift + i.val, by omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i r).symm)) ≫
        (dotTruncE ⟨S.shift + i.val, by omega⟩ s (S.embed (k + r • simpleRoot i)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add _ i s).symm)) =
      qBinom q ((r + s : ℕ) : ℤ) r •
        ((dotTruncE ⟨S.shift + i.val, by omega⟩ (r + s) (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i (r + s)).symm)) ≫
        eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed (by rw [add_nsmul, add_assoc])))) by
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _), hE_shift i s (S.embed_add k i r).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncE _ _ _),
        dotTrunc_div_E (K := K) (q := q) (n := n) ⟨S.shift + i.val, by omega⟩ r s (S.embed k),
        Linear.smul_comp]
      simp only [Category.assoc, eqToHom_trans]
      rfl)
  | rel_div_F i r s k =>
    rw [Functor.map_sub, sub_eq_zero, Functor.map_comp, Functor.map_smul, Functor.map_comp,
      FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv, heq_f]
    exact (show (dotTruncF ⟨S.shift + i.val, by omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i r).symm)) ≫
        (dotTruncF ⟨S.shift + i.val, by omega⟩ s (S.embed (k - r • simpleRoot i)) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub _ i s).symm)) =
      qBinom q ((r + s : ℕ) : ℤ) r •
        ((dotTruncF ⟨S.shift + i.val, by omega⟩ (r + s) (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i (r + s)).symm)) ≫
        eqToHom (congrArg (dotTruncObj M n)
          (congrArg S.embed (by rw [add_nsmul, sub_add_eq_sub_sub])))) by
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _), hF_shift i s (S.embed_sub k i r).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncF _ _ _),
        dotTrunc_div_F (K := K) (q := q) (n := n) ⟨S.shift + i.val, by omega⟩ r s (S.embed k),
        Linear.smul_comp]
      simp only [Category.assoc, eqToHom_trans]
      rfl)

theorem dotShiftLift_kill (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    (k : GlWeight m) (hk : ¬ IsNBounded n k) :
    (DotUqGl.lift (q := q) (dotShiftLiftData q S) (dotShiftLift_rel_zero q S)).map
      (𝟙 (DotUqGl.obj k)) = 0 := by
  rw [CategoryTheory.Functor.map_id]
  exact toDotSubQuot_map_id_eq_zero (K := K) (q := q) (P := IsNBounded n)
    (S.embed_not_nBounded k hk)

/-- Contiguous-shift $K$-linear functor `DotUqGlTrunc K q m n ⥤ DotUqGlTrunc K q M n`,
with `obj X = dotTruncObj M n (S.embed (dotTruncWeight X))` definitionally. -/
@[expose] def dotShiftFunctor (q : K) {m M n : ℕ} (S : DotShiftSpec m M n) :
    DotUqGlTrunc K q m n ⥤ DotUqGlTrunc K q M n where
  obj X := dotTruncObj M n (S.embed (dotTruncWeight X))
  map f := (DotUqGlSubQuot.lift (IsNBounded n)
    (DotUqGl.lift (q := q) (dotShiftLiftData q S) (dotShiftLift_rel_zero q S))
    (dotShiftLift_kill q S)).map f
  map_id X := (DotUqGlSubQuot.lift (IsNBounded n)
    (DotUqGl.lift (q := q) (dotShiftLiftData q S) (dotShiftLift_rel_zero q S))
    (dotShiftLift_kill q S)).map_id X
  map_comp f g := (DotUqGlSubQuot.lift (IsNBounded n)
    (DotUqGl.lift (q := q) (dotShiftLiftData q S) (dotShiftLift_rel_zero q S))
    (dotShiftLift_kill q S)).map_comp f g

instance dotShiftFunctor_additive (q : K) {m M n : ℕ} (S : DotShiftSpec m M n) :
    (dotShiftFunctor (K := K) q S).Additive where
  map_add := (DotUqGlSubQuot.lift_additive (K := K) (q := q) (IsNBounded n)
    (DotUqGl.lift (q := q) (dotShiftLiftData q S) (dotShiftLift_rel_zero q S))
    (dotShiftLift_kill q S)).map_add

instance dotShiftFunctor_linear (q : K) {m M n : ℕ} (S : DotShiftSpec m M n) :
    (dotShiftFunctor (K := K) q S).Linear K where
  map_smul := (DotUqGlSubQuot.lift_linear (K := K) (q := q) (IsNBounded n)
    (DotUqGl.lift (q := q) (dotShiftLiftData q S) (dotShiftLift_rel_zero q S))
    (dotShiftLift_kill q S)).map_smul

theorem dotShiftFunctor_map_eDiv (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (dotShiftFunctor (K := K) q S).map (dotTruncE (q := q) (n := n) i r k) =
      dotTruncE ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_add k i r).symm) :=
  DotUqGl.lift_map_eDiv (dotShiftLiftData q S) (dotShiftLift_rel_zero q S) i r k

theorem dotShiftFunctor_map_fDiv (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    (dotShiftFunctor (K := K) q S).map (dotTruncF (q := q) (n := n) i r k) =
      dotTruncF ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) ≫
        eqToHom (congrArg (dotTruncObj M n) (S.embed_sub k i r).symm) :=
  DotUqGl.lift_map_fDiv (dotShiftLiftData q S) (dotShiftLift_rel_zero q S) i r k

theorem dotShiftFunctor_map_eqToHom (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    {w₁ w₂ : GlWeight m} (h : w₁ = w₂) :
    (dotShiftFunctor (K := K) q S).map (eqToHom (congrArg (dotTruncObj m n) h)) =
      eqToHom (congrArg (dotTruncObj M n) (congrArg S.embed h)) := by
  subst h; simp only [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl

private def dotShiftMap (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    {X Y : DotUqGlTrunc K q m n} (f : X ⟶ Y) :
    dotTruncObj (K := K) (q := q) M n (S.embed (dotTruncWeight X)) ⟶
      dotTruncObj M n (S.embed (dotTruncWeight Y)) :=
  (dotShiftFunctor q S).map f

theorem dotShiftFunctor_comp_cast_eq {q : K} {n m₁ m₂ m₃ m₃' m₄ : ℕ}
    (hm : m₃ = m₄)
    (S₁ : DotShiftSpec m₁ m₂ n) (S₂ : DotShiftSpec m₂ m₃ n)
    (S₃ : DotShiftSpec m₁ m₃' n) (S₄ : DotShiftSpec m₃' m₄ n)
    (hshift : S₂.shift + S₁.shift = S₄.shift + S₃.shift)
    (hembed : ∀ k : GlWeight m₁,
      S₂.embed (S₁.embed k) = fun j : Fin m₃ ↦ S₄.embed (S₃.embed k) (Fin.cast hm j))
    {X Y : DotUqGlTrunc K q m₁ n} (f : X ⟶ Y) :
    (dotShiftFunctor q S₂).map ((dotShiftFunctor q S₁).map f) ≫
      eqToHom (congrArg (dotTruncObj m₃ n) (hembed (dotTruncWeight Y))) =
    eqToHom (congrArg (dotTruncObj m₃ n) (hembed (dotTruncWeight X))) ≫
      dotTruncHomCastGl hm ((dotShiftFunctor q S₄).map ((dotShiftFunctor q S₃).map f)) := by
  subst hm
  have hembed' : ∀ k : GlWeight m₁, S₂.embed (S₁.embed k) = S₄.embed (S₃.embed k) :=
    fun k ↦ by simpa using hembed k
  have hs1 := S₁.hshift; have hs2 := S₂.hshift; have hs3 := S₃.hshift; have hs4 := S₄.hshift
  -- Unfold `dotTruncHomCastGl rfl` and fold `(dotShiftFunctor q _).map` into `dotShiftMap`.
  change dotShiftMap q S₂ (dotShiftMap q S₁ f) ≫
      eqToHom (congrArg (dotTruncObj m₃ n) (hembed' (dotTruncWeight Y))) =
    eqToHom (congrArg (dotTruncObj m₃ n) (hembed' (dotTruncWeight X))) ≫
      dotShiftMap q S₄ (dotShiftMap q S₃ f)
  have h0 : ∀ {a b : ℕ} (S : DotShiftSpec a b n) {A B : DotUqGlTrunc K q a n},
      dotShiftMap q S (0 : A ⟶ B) = 0 := fun {_ _} S {_ _} ↦ (dotShiftFunctor q S).map_zero _ _
  have hadd : ∀ {a b : ℕ} (S : DotShiftSpec a b n) {A B : DotUqGlTrunc K q a n} (u v : A ⟶ B),
      dotShiftMap q S (u + v) = dotShiftMap q S u + dotShiftMap q S v :=
    fun {_ _} S {_ _} u v ↦ (dotShiftFunctor q S).map_add (f := u) (g := v)
  have hsmul : ∀ {a b : ℕ} (S : DotShiftSpec a b n) {A B : DotUqGlTrunc K q a n}
      (c : K) (u : A ⟶ B),
      dotShiftMap q S (c • u) = c • dotShiftMap q S u :=
    fun {_ _} S {_ _} c u ↦ (dotShiftFunctor q S).map_smul c u
  have hid : ∀ {a b : ℕ} (S : DotShiftSpec a b n) (k : GlWeight a),
      dotShiftMap q S (𝟙 (dotTruncObj a n k)) = 𝟙 (dotTruncObj b n (S.embed k)) :=
    fun {a _} S k ↦ (dotShiftFunctor q S).map_id (dotTruncObj a n k)
  have hcomp : ∀ {a b : ℕ} (S : DotShiftSpec a b n) {A B C : DotUqGlTrunc K q a n}
      (u : A ⟶ B) (v : B ⟶ C),
      dotShiftMap q S (u ≫ v) = dotShiftMap q S u ≫ dotShiftMap q S v :=
    fun {_ _} S {_ _ _} u v ↦ (dotShiftFunctor q S).map_comp u v
  have hE : ∀ {a b : ℕ} (S : DotShiftSpec a b n) (i : Fin (a - 1)) (r : ℕ) (k : GlWeight a),
      dotShiftMap q S (dotTruncE (n := n) i r k) =
        dotTruncE ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj b n) (S.embed_add k i r).symm) :=
    fun {_ _} S i r k ↦ dotShiftFunctor_map_eDiv q S i r k
  have hF : ∀ {a b : ℕ} (S : DotShiftSpec a b n) (i : Fin (a - 1)) (r : ℕ) (k : GlWeight a),
      dotShiftMap q S (dotTruncF (n := n) i r k) =
        dotTruncF ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj b n) (S.embed_sub k i r).symm) :=
    fun {_ _} S i r k ↦ dotShiftFunctor_map_fDiv q S i r k
  have heq : ∀ {a b : ℕ} (S : DotShiftSpec a b n) {w₁ w₂ : GlWeight a} (h : w₁ = w₂),
      dotShiftMap q S (eqToHom (congrArg (dotTruncObj a n) h)) =
        eqToHom (congrArg (dotTruncObj b n) (congrArg S.embed h)) :=
    fun {_ _} S {_ _} h ↦ dotShiftFunctor_map_eqToHom q S h
  refine dotTrunc_hom_ind
    (fun {X Y} f ↦
      dotShiftMap q S₂ (dotShiftMap q S₁ f) ≫
        eqToHom (congrArg (dotTruncObj m₃ n) (hembed' (dotTruncWeight Y))) =
      eqToHom (congrArg (dotTruncObj m₃ n) (hembed' (dotTruncWeight X))) ≫
        dotShiftMap q S₄ (dotShiftMap q S₃ f))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro _ _; rw [h0, h0, h0, h0, Limits.zero_comp, Limits.comp_zero]
  · intro _ _ a b ha hb
    rw [hadd, hadd, hadd, hadd, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  · intro _ _ c a ha
    rw [hsmul, hsmul, hsmul, hsmul, Linear.smul_comp, Linear.comp_smul, ha]
  · intro k
    -- Reduce `dotTruncWeight (dotTruncObj m₁ n k)` definitionally to `k`.
    change dotShiftMap q S₂ (dotShiftMap q S₁ (𝟙 (dotTruncObj m₁ n k))) ≫
        eqToHom (congrArg (dotTruncObj m₃ n) (hembed' k)) =
      eqToHom (congrArg (dotTruncObj m₃ n) (hembed' k)) ≫
        dotShiftMap q S₄ (dotShiftMap q S₃ (𝟙 (dotTruncObj m₁ n k)))
    rw [hid, hid, hid, hid]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro _ _ _ a b ha hb
    rw [hcomp, hcomp, hcomp, hcomp, Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
  · intro i r k
    have hi := i.isLt
    -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
    change dotShiftMap q S₂ (dotShiftMap q S₁ (dotTruncE i r k)) ≫
        eqToHom (congrArg (dotTruncObj m₃ n) (hembed' (k + r • simpleRoot i))) =
      eqToHom (congrArg (dotTruncObj m₃ n) (hembed' k)) ≫
        dotShiftMap q S₄ (dotShiftMap q S₃ (dotTruncE i r k))
    rw [hE, hE, hcomp, hcomp, hE, hE,
      heq S₂ (S₁.embed_add k i r).symm, heq S₄ (S₃.embed_add k i r).symm]
    simp only [Category.assoc, eqToHom_trans]
    have hidx : (⟨S₂.shift + (S₁.shift + i.val), by omega⟩ : Fin (m₃ - 1)) =
        ⟨S₄.shift + (S₃.shift + i.val), by omega⟩ := by ext; dsimp only; omega
    have hsh : ∀ {w₁ w₂ : GlWeight m₃} (hw : w₁ = w₂) {j₁ j₂ : Fin (m₃ - 1)} (hj : j₁ = j₂),
        dotTruncE (K := K) (q := q) (n := n) j₁ r w₁ ≫
          eqToHom (congrArg (dotTruncObj m₃ n) (by subst hw; subst hj; rfl)) =
        eqToHom (congrArg (dotTruncObj m₃ n) hw) ≫ dotTruncE j₂ r w₂ := by
      intro w₁ w₂ hw j₁ j₂ hj; subst hw; subst hj; simp
    rw [← Category.assoc (eqToHom _), (hsh (hembed' k) hidx).symm, Category.assoc, eqToHom_trans]
  · intro i r k
    have hi := i.isLt
    -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
    change dotShiftMap q S₂ (dotShiftMap q S₁ (dotTruncF i r k)) ≫
        eqToHom (congrArg (dotTruncObj m₃ n) (hembed' (k - r • simpleRoot i))) =
      eqToHom (congrArg (dotTruncObj m₃ n) (hembed' k)) ≫
        dotShiftMap q S₄ (dotShiftMap q S₃ (dotTruncF i r k))
    rw [hF, hF, hcomp, hcomp, hF, hF,
      heq S₂ (S₁.embed_sub k i r).symm, heq S₄ (S₃.embed_sub k i r).symm]
    simp only [Category.assoc, eqToHom_trans]
    have hidx : (⟨S₂.shift + (S₁.shift + i.val), by omega⟩ : Fin (m₃ - 1)) =
        ⟨S₄.shift + (S₃.shift + i.val), by omega⟩ := by ext; dsimp only; omega
    have hsh : ∀ {w₁ w₂ : GlWeight m₃} (hw : w₁ = w₂) {j₁ j₂ : Fin (m₃ - 1)} (hj : j₁ = j₂),
        dotTruncF (K := K) (q := q) (n := n) j₁ r w₁ ≫
          eqToHom (congrArg (dotTruncObj m₃ n) (by subst hw; subst hj; rfl)) =
        eqToHom (congrArg (dotTruncObj m₃ n) hw) ≫ dotTruncF j₂ r w₂ := by
      intro w₁ w₂ hw j₁ j₂ hj; subst hw; subst hj; simp
    rw [← Category.assoc (eqToHom _), (hsh (hembed' k) hidx).symm, Category.assoc, eqToHom_trans]

theorem dotShiftFunctor_id_cast_eq {q : K} {n m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (S : DotShiftSpec m₂ m₁ n) (hshift : S.shift = 0)
    (hembed : ∀ k : GlWeight m₂, S.embed k = fun j : Fin m₁ ↦ k (Fin.cast hm j))
    {X Y : DotUqGlTrunc K q m₂ n} (f : X ⟶ Y) :
    (dotShiftFunctor q S).map f ≫
      eqToHom (congrArg (dotTruncObj m₁ n) (hembed (dotTruncWeight Y))) =
    eqToHom (congrArg (dotTruncObj m₁ n) (hembed (dotTruncWeight X))) ≫
      dotTruncHomCastGl hm f := by
  subst hm
  have hembed' : ∀ k : GlWeight m₁, S.embed k = k := fun k ↦ by simpa using hembed k
  have hs := S.hshift
  -- Unfold `dotTruncHomCastGl rfl` and fold `(dotShiftFunctor q S).map` into `dotShiftMap`.
  change dotShiftMap q S f ≫
      eqToHom (congrArg (dotTruncObj m₁ n) (hembed' (dotTruncWeight Y))) =
    eqToHom (congrArg (dotTruncObj m₁ n) (hembed' (dotTruncWeight X))) ≫ f
  have h0 : ∀ {A B : DotUqGlTrunc K q m₁ n},
      dotShiftMap q S (0 : A ⟶ B) = 0 := fun {_ _} ↦ (dotShiftFunctor q S).map_zero _ _
  have hadd : ∀ {A B : DotUqGlTrunc K q m₁ n} (u v : A ⟶ B),
      dotShiftMap q S (u + v) = dotShiftMap q S u + dotShiftMap q S v :=
    fun {_ _} u v ↦ (dotShiftFunctor q S).map_add (f := u) (g := v)
  have hsmul : ∀ {A B : DotUqGlTrunc K q m₁ n} (c : K) (u : A ⟶ B),
      dotShiftMap q S (c • u) = c • dotShiftMap q S u :=
    fun {_ _} c u ↦ (dotShiftFunctor q S).map_smul c u
  have hid : ∀ (k : GlWeight m₁),
      dotShiftMap q S (𝟙 (dotTruncObj m₁ n k)) = 𝟙 (dotTruncObj m₁ n (S.embed k)) :=
    fun k ↦ (dotShiftFunctor q S).map_id (dotTruncObj m₁ n k)
  have hcomp : ∀ {A B C : DotUqGlTrunc K q m₁ n} (u : A ⟶ B) (v : B ⟶ C),
      dotShiftMap q S (u ≫ v) = dotShiftMap q S u ≫ dotShiftMap q S v :=
    fun {_ _ _} u v ↦ (dotShiftFunctor q S).map_comp u v
  have hE : ∀ (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁),
      dotShiftMap q S (dotTruncE (n := n) i r k) =
        dotTruncE ⟨S.shift + i.val, by omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj m₁ n) (S.embed_add k i r).symm) :=
    fun i r k ↦ dotShiftFunctor_map_eDiv q S i r k
  have hF : ∀ (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁),
      dotShiftMap q S (dotTruncF (n := n) i r k) =
        dotTruncF ⟨S.shift + i.val, by omega⟩ r (S.embed k) ≫
          eqToHom (congrArg (dotTruncObj m₁ n) (S.embed_sub k i r).symm) :=
    fun i r k ↦ dotShiftFunctor_map_fDiv q S i r k
  refine dotTrunc_hom_ind
    (fun {X Y} f ↦
      dotShiftMap q S f ≫
        eqToHom (congrArg (dotTruncObj m₁ n) (hembed' (dotTruncWeight Y))) =
      eqToHom (congrArg (dotTruncObj m₁ n) (hembed' (dotTruncWeight X))) ≫ f)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro _ _; rw [h0, Limits.zero_comp, Limits.comp_zero]
  · intro _ _ a b ha hb
    rw [hadd, Preadditive.add_comp, Preadditive.comp_add, ha, hb]
  · intro _ _ c a ha
    rw [hsmul, Linear.smul_comp, Linear.comp_smul, ha]
  · intro k
    -- Reduce `dotTruncWeight (dotTruncObj m₁ n k)` definitionally to `k`.
    change dotShiftMap q S (𝟙 (dotTruncObj m₁ n k)) ≫
        eqToHom (congrArg (dotTruncObj m₁ n) (hembed' k)) =
      eqToHom (congrArg (dotTruncObj m₁ n) (hembed' k)) ≫ 𝟙 (dotTruncObj m₁ n k)
    rw [hid]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · intro _ _ _ a b ha hb
    rw [hcomp, Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
  · intro i r k
    have hi := i.isLt
    -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
    change dotShiftMap q S (dotTruncE i r k) ≫
        eqToHom (congrArg (dotTruncObj m₁ n) (hembed' (k + r • simpleRoot i))) =
      eqToHom (congrArg (dotTruncObj m₁ n) (hembed' k)) ≫ dotTruncE i r k
    rw [hE, Category.assoc, eqToHom_trans]
    have hidx : (⟨S.shift + i.val, by omega⟩ : Fin (m₁ - 1)) = i := by ext; dsimp only; omega
    have hsh : ∀ {w₁ w₂ : GlWeight m₁} (hw : w₁ = w₂) {j₁ j₂ : Fin (m₁ - 1)} (hj : j₁ = j₂),
        dotTruncE (K := K) (q := q) (n := n) j₁ r w₁ ≫
          eqToHom (congrArg (dotTruncObj m₁ n) (by subst hw; subst hj; rfl)) =
        eqToHom (congrArg (dotTruncObj m₁ n) hw) ≫ dotTruncE j₂ r w₂ := by
      intro w₁ w₂ hw j₁ j₂ hj; subst hw; subst hj; simp
    exact hsh (hembed' k) hidx
  · intro i r k
    have hi := i.isLt
    -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
    change dotShiftMap q S (dotTruncF i r k) ≫
        eqToHom (congrArg (dotTruncObj m₁ n) (hembed' (k - r • simpleRoot i))) =
      eqToHom (congrArg (dotTruncObj m₁ n) (hembed' k)) ≫ dotTruncF i r k
    rw [hF, Category.assoc, eqToHom_trans]
    have hidx : (⟨S.shift + i.val, by omega⟩ : Fin (m₁ - 1)) = i := by ext; dsimp only; omega
    have hsh : ∀ {w₁ w₂ : GlWeight m₁} (hw : w₁ = w₂) {j₁ j₂ : Fin (m₁ - 1)} (hj : j₁ = j₂),
        dotTruncF (K := K) (q := q) (n := n) j₁ r w₁ ≫
          eqToHom (congrArg (dotTruncObj m₁ n) (by subst hw; subst hj; rfl)) =
        eqToHom (congrArg (dotTruncObj m₁ n) hw) ≫ dotTruncF j₂ r w₂ := by
      intro w₁ w₂ hw j₁ j₂ hj; subst hw; subst hj; simp
    exact hsh (hembed' k) hidx

/-! ### 2. `glPrepend` / `finPrepend` Arithmetic and Whiskering Functors -/

theorem glPrepend_apply_lt :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂) (j : Fin (m₂ + m₁)) (hj : j.val < m₁),
      glPrepend k l j = k ⟨j.val, hj⟩
  | 0, _, _, _, _, hj => by omega
  | m₁ + 1, m₂, k, l, ⟨0, _⟩, _ => rfl
  | m₁ + 1, m₂, k, l, ⟨j + 1, hj⟩, hj' =>
    glPrepend_apply_lt (fun x ↦ k x.succ) l ⟨j, by omega⟩ (Nat.lt_of_succ_lt_succ hj')

theorem glPrepend_apply_ge :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂) (j : Fin (m₂ + m₁)) (hj : m₁ ≤ j.val),
      glPrepend k l j = l ⟨j.val - m₁, by omega⟩
  | 0, _, _, l, ⟨j, hj⟩, _ => by simp [glPrepend]
  | m₁ + 1, m₂, k, l, ⟨0, _⟩, hj => by dsimp only at hj; omega
  | m₁ + 1, m₂, k, l, ⟨j + 1, hj⟩, hj' => by
    -- Unfold `glPrepend` on the successor index `⟨j + 1, hj⟩`.
    change glPrepend (fun x ↦ k x.succ) l ⟨j, by omega⟩ = _
    rw [glPrepend_apply_ge (fun x ↦ k x.succ) l ⟨j, by omega⟩ (Nat.le_of_succ_le_succ hj')]
    congr 1; ext; dsimp only; omega

theorem finPrepend_apply_lt {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (j : Fin (m₂ + m₁)) (hj : j.val < m₁) :
    finPrepend k l j = k ⟨j.val, hj⟩ := by
  have h := glPrepend_apply_lt (natToGlWeight k) (natToGlWeight l) j hj
  rw [← natToGlWeight_finPrepend] at h
  exact Int.ofNat.inj h

theorem finPrepend_apply_ge {m₁ m₂ : ℕ} (k : Fin m₁ → ℕ) (l : Fin m₂ → ℕ)
    (j : Fin (m₂ + m₁)) (hj : m₁ ≤ j.val) :
    finPrepend k l j = l ⟨j.val - m₁, by omega⟩ := by
  have h := glPrepend_apply_ge (natToGlWeight k) (natToGlWeight l) j hj
  rw [← natToGlWeight_finPrepend] at h
  exact Int.ofNat.inj h

theorem glPrepend_add_left {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂)
    (i : Fin (m₁ - 1)) (r : ℕ) :
    glPrepend (k + r • simpleRoot i) l =
      glPrepend k l + r • simpleRoot ⟨i.val, by omega⟩ := by
  ext j
  by_cases hj : j.val < m₁
  · simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [glPrepend_apply_lt _ _ _ hj, glPrepend_apply_lt _ _ _ hj]
    simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, simpleRoot_apply_eq]
    have h1 : (⟨j.val, hj⟩ : Fin m₁) = ⟨i.val, by omega⟩ ↔ j = ⟨i.val, by omega⟩ := by
      simp [Fin.ext_iff]
    have h2 : (⟨j.val, hj⟩ : Fin m₁) = ⟨i.val + 1, by omega⟩ ↔ j = ⟨i.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    simp only [h1, h2]
  · have hj' : m₁ ≤ j.val := by omega
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [glPrepend_apply_ge _ _ _ hj', glPrepend_apply_ge _ _ _ hj']
    simp only [simpleRoot_apply_eq]
    have h1 : j ≠ ⟨i.val, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have h2 : j ≠ ⟨i.val + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    simp [h1, h2]

theorem glPrepend_sub_left {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂)
    (i : Fin (m₁ - 1)) (r : ℕ) :
    glPrepend (k - r • simpleRoot i) l =
      glPrepend k l - r • simpleRoot ⟨i.val, by omega⟩ := by
  ext j
  by_cases hj : j.val < m₁
  · simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [glPrepend_apply_lt _ _ _ hj, glPrepend_apply_lt _ _ _ hj]
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, simpleRoot_apply_eq]
    have h1 : (⟨j.val, hj⟩ : Fin m₁) = ⟨i.val, by omega⟩ ↔ j = ⟨i.val, by omega⟩ := by
      simp [Fin.ext_iff]
    have h2 : (⟨j.val, hj⟩ : Fin m₁) = ⟨i.val + 1, by omega⟩ ↔ j = ⟨i.val + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    simp only [h1, h2]
  · have hj' : m₁ ≤ j.val := by omega
    simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [glPrepend_apply_ge _ _ _ hj', glPrepend_apply_ge _ _ _ hj']
    simp only [simpleRoot_apply_eq]
    have h1 : j ≠ ⟨i.val, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have h2 : j ≠ ⟨i.val + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    simp [h1, h2]

theorem glPrepend_add_right {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂)
    (i : Fin (m₂ - 1)) (r : ℕ) :
    glPrepend k (l + r • simpleRoot i) =
      glPrepend k l + r • simpleRoot ⟨m₁ + i.val, by omega⟩ := by
  ext j
  by_cases hj : j.val < m₁
  · simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [glPrepend_apply_lt _ _ _ hj, glPrepend_apply_lt _ _ _ hj]
    simp only [simpleRoot_apply_eq]
    have h1 : j ≠ ⟨m₁ + i.val, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have h2 : j ≠ ⟨m₁ + i.val + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    simp [h1, h2]
  · have hj' : m₁ ≤ j.val := by omega
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [glPrepend_apply_ge _ _ _ hj', glPrepend_apply_ge _ _ _ hj']
    simp only [Pi.add_apply, Pi.mul_apply, Pi.natCast_apply, simpleRoot_apply_eq]
    have h1 : (⟨j.val - m₁, by omega⟩ : Fin m₂) = ⟨i.val, by omega⟩ ↔
        j = ⟨m₁ + i.val, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    have h2 : (⟨j.val - m₁, by omega⟩ : Fin m₂) = ⟨i.val + 1, by omega⟩ ↔
        j = ⟨m₁ + i.val + 1, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    simp only [h1, h2]

theorem glPrepend_sub_right {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂)
    (i : Fin (m₂ - 1)) (r : ℕ) :
    glPrepend k (l - r • simpleRoot i) =
      glPrepend k l - r • simpleRoot ⟨m₁ + i.val, by omega⟩ := by
  ext j
  by_cases hj : j.val < m₁
  · simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [glPrepend_apply_lt _ _ _ hj, glPrepend_apply_lt _ _ _ hj]
    simp only [simpleRoot_apply_eq]
    have h1 : j ≠ ⟨m₁ + i.val, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have h2 : j ≠ ⟨m₁ + i.val + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    simp [h1, h2]
  · have hj' : m₁ ≤ j.val := by omega
    simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rw [glPrepend_apply_ge _ _ _ hj', glPrepend_apply_ge _ _ _ hj']
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.natCast_apply, simpleRoot_apply_eq]
    have h1 : (⟨j.val - m₁, by omega⟩ : Fin m₂) = ⟨i.val, by omega⟩ ↔
        j = ⟨m₁ + i.val, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    have h2 : (⟨j.val - m₁, by omega⟩ : Fin m₂) = ⟨i.val + 1, by omega⟩ ↔
        j = ⟨m₁ + i.val + 1, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    simp only [h1, h2]

theorem glPrepend_assoc_cast {m₁ m₂ m₃ : ℕ}
    (k : GlWeight m₁) (l : GlWeight m₂) (r : GlWeight m₃) :
    glPrepend (glPrepend k l) r =
      fun j : Fin (m₃ + (m₂ + m₁)) ↦
        glPrepend k (glPrepend l r) (Fin.cast (Nat.add_assoc m₃ m₂ m₁).symm j) := by
  ext j
  have hjc : (Fin.cast (Nat.add_assoc m₃ m₂ m₁).symm j).val = j.val := rfl
  by_cases h1 : j.val < m₁
  · rw [glPrepend_apply_lt _ _ _ (by omega), glPrepend_apply_lt _ _ _ h1,
      glPrepend_apply_lt _ _ _ (by rw [hjc]; exact h1)]
    congr 1
  · by_cases h2 : j.val < m₁ + m₂
    · rw [glPrepend_apply_lt _ _ _ (by omega), glPrepend_apply_ge _ _ _ (by dsimp; omega),
        glPrepend_apply_ge _ _ _ (by rw [hjc]; omega),
        glPrepend_apply_lt _ _ _ (by dsimp; omega)]
      congr 1
    · rw [glPrepend_apply_ge _ _ _ (by omega),
        glPrepend_apply_ge _ _ _ (by rw [hjc]; omega),
        glPrepend_apply_ge _ _ _ (by dsimp; omega)]
      congr 1; ext; dsimp; omega

/-- Contiguous shift specification for right-whiskering by a fixed weight `l`. -/
@[expose] def dotWhiskerRightSpec {m₁ m₂ : ℕ} (n : ℕ) (l : GlWeight m₂) :
    DotShiftSpec m₁ (m₂ + m₁) n where
  shift := 0
  hshift := by omega
  embed k := glPrepend k l
  embed_add k i r := by simpa using glPrepend_add_left k l i r
  embed_sub k i r := by simpa using glPrepend_sub_left k l i r
  embed_pairing k i := by
    simp only [weightPairing, Nat.zero_add]
    rw [glPrepend_apply_lt k l ⟨i.val, by omega⟩ (by dsimp; omega),
      glPrepend_apply_lt k l ⟨i.val + 1, by omega⟩ (by dsimp; omega)]
  embed_not_nBounded k hk hkl := hk fun j ↦ by
    have := hkl ⟨j.val, by omega⟩
    rwa [glPrepend_apply_lt k l ⟨j.val, by omega⟩ j.isLt] at this

/-- Contiguous shift specification for left-whiskering by a fixed weight `k`. -/
@[expose] def dotWhiskerLeftSpec {m₁ m₂ : ℕ} (n : ℕ) (k : GlWeight m₁) :
    DotShiftSpec m₂ (m₂ + m₁) n where
  shift := m₁
  hshift := by omega
  embed l := glPrepend k l
  embed_add l i r := glPrepend_add_right k l i r
  embed_sub l i r := glPrepend_sub_right k l i r
  embed_pairing l i := by
    simp only [weightPairing]
    rw [glPrepend_apply_ge k l ⟨m₁ + i.val, by omega⟩ (by dsimp; omega),
      glPrepend_apply_ge k l ⟨m₁ + i.val + 1, by omega⟩ (by dsimp; omega)]
    congr 2 <;> ext <;> dsimp <;> omega
  embed_not_nBounded l hl hkl := hl fun j ↦ by
    have := hkl ⟨m₁ + j.val, by omega⟩
    rw [glPrepend_apply_ge k l ⟨m₁ + j.val, by omega⟩ (by dsimp; omega)] at this
    simpa [Nat.add_sub_cancel_left] using this

/-- Right-whiskering functor `(- ⊗ l)` on `DotUqGlTrunc`: places `l` to the right of `k`. -/
@[expose] def dotTruncWhiskerRight (q : K) {m₁ m₂ : ℕ} (n : ℕ) (l : GlWeight m₂) :
    DotUqGlTrunc K q m₁ n ⥤ DotUqGlTrunc K q (m₂ + m₁) n :=
  dotShiftFunctor q (dotWhiskerRightSpec n l)

/-- Left-whiskering functor `(k ⊗ -)` on `DotUqGlTrunc`: places `k` to the left of `l`. -/
@[expose] def dotTruncWhiskerLeft (q : K) {m₁ m₂ : ℕ} (n : ℕ) (k : GlWeight m₁) :
    DotUqGlTrunc K q m₂ n ⥤ DotUqGlTrunc K q (m₂ + m₁) n :=
  dotShiftFunctor q (dotWhiskerLeftSpec n k)

instance dotTruncWhiskerRight_additive (q : K) {m₁ m₂ : ℕ} (n : ℕ) (l : GlWeight m₂) :
    (dotTruncWhiskerRight (K := K) q (m₁ := m₁) n l).Additive :=
  dotShiftFunctor_additive q _

instance dotTruncWhiskerRight_linear (q : K) {m₁ m₂ : ℕ} (n : ℕ) (l : GlWeight m₂) :
    (dotTruncWhiskerRight (K := K) q (m₁ := m₁) n l).Linear K :=
  dotShiftFunctor_linear q _

instance dotTruncWhiskerLeft_additive (q : K) {m₁ m₂ : ℕ} (n : ℕ) (k : GlWeight m₁) :
    (dotTruncWhiskerLeft (K := K) q (m₂ := m₂) n k).Additive :=
  dotShiftFunctor_additive q _

instance dotTruncWhiskerLeft_linear (q : K) {m₁ m₂ : ℕ} (n : ℕ) (k : GlWeight m₁) :
    (dotTruncWhiskerLeft (K := K) q (m₂ := m₂) n k).Linear K :=
  dotShiftFunctor_linear q _

theorem dotTruncWhiskerRight_map_eDiv (q : K) {m₁ m₂ n : ℕ} (l : GlWeight m₂)
    (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁) :
    (dotTruncWhiskerRight (K := K) q n l).map (dotTruncE (q := q) (n := n) i r k) =
      dotTruncE ⟨i.val, by omega⟩ r (glPrepend k l) ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (glPrepend_add_left k l i r).symm) := by
  have h := dotShiftFunctor_map_eDiv (K := K) q (dotWhiskerRightSpec n l) i r k
  have hidx : (⟨(dotWhiskerRightSpec (m₁ := m₁) (m₂ := m₂) n l).shift + i.val, by
      have := (dotWhiskerRightSpec (m₁ := m₁) (m₂ := m₂) n l).hshift; omega⟩ :
      Fin (m₂ + m₁ - 1)) = ⟨i.val, by omega⟩ := by ext; simp [dotWhiskerRightSpec]
  have hrew : ∀ {j₁ j₂ : Fin (m₂ + m₁ - 1)} (hj : j₁ = j₂)
      (he : glPrepend (k + r • simpleRoot i) l = glPrepend k l + r • simpleRoot j₁),
      dotTruncE (K := K) (q := q) (n := n) j₁ r (glPrepend k l) ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) he.symm) =
      dotTruncE j₂ r (glPrepend k l) ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (by rw [← hj]; exact he.symm)) := by
    intro j₁ j₂ hj; subst hj; intro _; rfl
  exact h.trans (hrew hidx ((dotWhiskerRightSpec (m₁ := m₁) (m₂ := m₂) n l).embed_add k i r))

theorem dotTruncWhiskerRight_map_fDiv (q : K) {m₁ m₂ n : ℕ} (l : GlWeight m₂)
    (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁) :
    (dotTruncWhiskerRight (K := K) q n l).map (dotTruncF (q := q) (n := n) i r k) =
      dotTruncF ⟨i.val, by omega⟩ r (glPrepend k l) ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (glPrepend_sub_left k l i r).symm) := by
  have h := dotShiftFunctor_map_fDiv (K := K) q (dotWhiskerRightSpec n l) i r k
  have hidx : (⟨(dotWhiskerRightSpec (m₁ := m₁) (m₂ := m₂) n l).shift + i.val, by
      have := (dotWhiskerRightSpec (m₁ := m₁) (m₂ := m₂) n l).hshift; omega⟩ :
      Fin (m₂ + m₁ - 1)) = ⟨i.val, by omega⟩ := by ext; simp [dotWhiskerRightSpec]
  have hrew : ∀ {j₁ j₂ : Fin (m₂ + m₁ - 1)} (hj : j₁ = j₂)
      (he : glPrepend (k - r • simpleRoot i) l = glPrepend k l - r • simpleRoot j₁),
      dotTruncF (K := K) (q := q) (n := n) j₁ r (glPrepend k l) ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) he.symm) =
      dotTruncF j₂ r (glPrepend k l) ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (by rw [← hj]; exact he.symm)) := by
    intro j₁ j₂ hj; subst hj; intro _; rfl
  exact h.trans (hrew hidx ((dotWhiskerRightSpec (m₁ := m₁) (m₂ := m₂) n l).embed_sub k i r))

theorem dotTruncWhiskerLeft_map_eDiv (q : K) {m₁ m₂ n : ℕ} (k : GlWeight m₁)
    (i : Fin (m₂ - 1)) (r : ℕ) (l : GlWeight m₂) :
    (dotTruncWhiskerLeft (K := K) q n k).map (dotTruncE (q := q) (n := n) i r l) =
      dotTruncE ⟨m₁ + i.val, by omega⟩ r (glPrepend k l) ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (glPrepend_add_right k l i r).symm) :=
  dotShiftFunctor_map_eDiv (K := K) q (dotWhiskerLeftSpec n k) i r l

theorem dotTruncWhiskerLeft_map_fDiv (q : K) {m₁ m₂ n : ℕ} (k : GlWeight m₁)
    (i : Fin (m₂ - 1)) (r : ℕ) (l : GlWeight m₂) :
    (dotTruncWhiskerLeft (K := K) q n k).map (dotTruncF (q := q) (n := n) i r l) =
      dotTruncF ⟨m₁ + i.val, by omega⟩ r (glPrepend k l) ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (glPrepend_sub_right k l i r).symm) :=
  dotShiftFunctor_map_fDiv (K := K) q (dotWhiskerLeftSpec n k) i r l

private def dotWRMap {q : K} {m₁ m₂ n : ℕ} (l : GlWeight m₂)
    {X Y : DotUqGlTrunc K q m₁ n} (f : X ⟶ Y) :
    dotTruncObj (K := K) (q := q) (m₂ + m₁) n (glPrepend (dotTruncWeight X) l) ⟶
      dotTruncObj (m₂ + m₁) n (glPrepend (dotTruncWeight Y) l) :=
  (dotTruncWhiskerRight q n l).map f

private def dotWLMap {q : K} {m₁ m₂ n : ℕ} (k : GlWeight m₁)
    {X Y : DotUqGlTrunc K q m₂ n} (g : X ⟶ Y) :
    dotTruncObj (K := K) (q := q) (m₂ + m₁) n (glPrepend k (dotTruncWeight X)) ⟶
      dotTruncObj (m₂ + m₁) n (glPrepend k (dotTruncWeight Y)) :=
  (dotTruncWhiskerLeft q n k).map g

/-- Interchange law between `dotTruncWhiskerRight` and `dotTruncWhiskerLeft` in `DotUqGlTrunc`. -/
theorem dotTruncWhisker_interchange {q : K} {m₁ m₂ n : ℕ}
    {X₁ Y₁ : DotUqGlTrunc K q m₁ n} {X₂ Y₂ : DotUqGlTrunc K q m₂ n}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (dotTruncWhiskerRight q n (dotTruncWeight X₂)).map f ≫
        (dotTruncWhiskerLeft q n (dotTruncWeight Y₁)).map g =
      (dotTruncWhiskerLeft q n (dotTruncWeight X₁)).map g ≫
        (dotTruncWhiskerRight q n (dotTruncWeight Y₂)).map f := by
  -- Fold `dotTruncWhiskerRight`/`dotTruncWhiskerLeft` `.map` into `dotWRMap`/`dotWLMap`.
  change dotWRMap (dotTruncWeight X₂) f ≫ dotWLMap (dotTruncWeight Y₁) g =
    dotWLMap (dotTruncWeight X₁) g ≫ dotWRMap (dotTruncWeight Y₂) f
  have hWR_zero : ∀ {l : GlWeight m₂} {A B : DotUqGlTrunc K q m₁ n},
      dotWRMap (q := q) l (0 : A ⟶ B) = 0 :=
    fun {l _ _} ↦ (dotTruncWhiskerRight q n l).map_zero _ _
  have hWL_zero : ∀ {k : GlWeight m₁} {A B : DotUqGlTrunc K q m₂ n},
      dotWLMap (q := q) k (0 : A ⟶ B) = 0 :=
    fun {k _ _} ↦ (dotTruncWhiskerLeft q n k).map_zero _ _
  have hWR_add : ∀ {l : GlWeight m₂} {A B : DotUqGlTrunc K q m₁ n} (u v : A ⟶ B),
      dotWRMap (q := q) l (u + v) = dotWRMap l u + dotWRMap l v :=
    fun {l _ _} u v ↦ (dotTruncWhiskerRight q n l).map_add (f := u) (g := v)
  have hWL_add : ∀ {k : GlWeight m₁} {A B : DotUqGlTrunc K q m₂ n} (u v : A ⟶ B),
      dotWLMap (q := q) k (u + v) = dotWLMap k u + dotWLMap k v :=
    fun {k _ _} u v ↦ (dotTruncWhiskerLeft q n k).map_add (f := u) (g := v)
  have hWR_smul : ∀ {l : GlWeight m₂} {A B : DotUqGlTrunc K q m₁ n} (c : K) (u : A ⟶ B),
      dotWRMap (q := q) l (c • u) = c • dotWRMap l u :=
    fun {_ _ _} c u ↦ Functor.map_smul _ c u
  have hWL_smul : ∀ {k : GlWeight m₁} {A B : DotUqGlTrunc K q m₂ n} (c : K) (u : A ⟶ B),
      dotWLMap (q := q) k (c • u) = c • dotWLMap k u :=
    fun {_ _ _} c u ↦ Functor.map_smul _ c u
  have hWR_id : ∀ {l : GlWeight m₂} (k : GlWeight m₁),
      dotWRMap (q := q) l (𝟙 (dotTruncObj m₁ n k)) = 𝟙 _ :=
    fun {_} k ↦ CategoryTheory.Functor.map_id _ _
  have hWL_id : ∀ {k : GlWeight m₁} (l : GlWeight m₂),
      dotWLMap (q := q) k (𝟙 (dotTruncObj m₂ n l)) = 𝟙 _ :=
    fun {_} l ↦ CategoryTheory.Functor.map_id _ _
  have hWR_comp : ∀ {l : GlWeight m₂} {A B C : DotUqGlTrunc K q m₁ n} (u : A ⟶ B) (v : B ⟶ C),
      dotWRMap (q := q) l (u ≫ v) = dotWRMap l u ≫ dotWRMap l v :=
    fun {_ _ _ _} u v ↦ Functor.map_comp _ u v
  have hWL_comp : ∀ {k : GlWeight m₁} {A B C : DotUqGlTrunc K q m₂ n} (u : A ⟶ B) (v : B ⟶ C),
      dotWLMap (q := q) k (u ≫ v) = dotWLMap k u ≫ dotWLMap k v :=
    fun {_ _ _ _} u v ↦ Functor.map_comp _ u v
  have hWR_E : ∀ (l : GlWeight m₂) (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁),
      dotWRMap (q := q) l (dotTruncE (n := n) i r k) =
        dotTruncE ⟨i.val, by omega⟩ r (glPrepend k l) ≫
          eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (glPrepend_add_left k l i r).symm) :=
    fun l i r k ↦ dotTruncWhiskerRight_map_eDiv q l i r k
  have hWR_F : ∀ (l : GlWeight m₂) (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁),
      dotWRMap (q := q) l (dotTruncF (n := n) i r k) =
        dotTruncF ⟨i.val, by omega⟩ r (glPrepend k l) ≫
          eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (glPrepend_sub_left k l i r).symm) :=
    fun l i r k ↦ dotTruncWhiskerRight_map_fDiv q l i r k
  have hWL_E : ∀ (k : GlWeight m₁) (i : Fin (m₂ - 1)) (r : ℕ) (l : GlWeight m₂),
      dotWLMap (q := q) k (dotTruncE (n := n) i r l) =
        dotTruncE ⟨m₁ + i.val, by omega⟩ r (glPrepend k l) ≫
          eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (glPrepend_add_right k l i r).symm) :=
    fun k i r l ↦ dotTruncWhiskerLeft_map_eDiv q k i r l
  have hWL_F : ∀ (k : GlWeight m₁) (i : Fin (m₂ - 1)) (r : ℕ) (l : GlWeight m₂),
      dotWLMap (q := q) k (dotTruncF (n := n) i r l) =
        dotTruncF ⟨m₁ + i.val, by omega⟩ r (glPrepend k l) ≫
          eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (glPrepend_sub_right k l i r).symm) :=
    fun k i r l ↦ dotTruncWhiskerLeft_map_fDiv q k i r l
  have hE_shift : ∀ (i : Fin (m₂ + m₁ - 1)) (r : ℕ) {w₁ w₂ : GlWeight (m₂ + m₁)} (h : w₁ = w₂),
      eqToHom (congrArg (dotTruncObj (K := K) (q := q) (m₂ + m₁) n) h) ≫ dotTruncE i r w₂ =
      dotTruncE i r w₁ ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (congrArg (· + r • simpleRoot i) h)) := by
    intro i r w₁ w₂ h; subst h; simp
  have hF_shift : ∀ (i : Fin (m₂ + m₁ - 1)) (r : ℕ) {w₁ w₂ : GlWeight (m₂ + m₁)} (h : w₁ = w₂),
      eqToHom (congrArg (dotTruncObj (K := K) (q := q) (m₂ + m₁) n) h) ≫ dotTruncF i r w₂ =
      dotTruncF i r w₁ ≫
        eqToHom (congrArg (dotTruncObj (m₂ + m₁) n) (congrArg (· - r • simpleRoot i) h)) := by
    intro i r w₁ w₂ h; subst h; simp
  revert X₂ Y₂ g
  refine dotTrunc_hom_ind
    (fun {X₁ Y₁} f ↦ ∀ {X₂ Y₂ : DotUqGlTrunc K q m₂ n} (g : X₂ ⟶ Y₂),
      dotWRMap (dotTruncWeight X₂) f ≫ dotWLMap (dotTruncWeight Y₁) g =
        dotWLMap (dotTruncWeight X₁) g ≫ dotWRMap (dotTruncWeight Y₂) f)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ f
  · intro _ _ _ _ g; rw [hWR_zero, hWR_zero, Limits.zero_comp, Limits.comp_zero]
  · intro _ _ f₁ f₂ h₁ h₂ _ _ g
    rw [hWR_add, hWR_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
  · intro _ _ c f₁ h₁ _ _ g
    rw [hWR_smul, hWR_smul, Linear.smul_comp, Linear.comp_smul, h₁]
  · intro k _ _ g; rw [hWR_id, hWR_id, Category.id_comp, Category.comp_id]
  · intro _ _ _ f₁ f₂ h₁ h₂ _ _ g
    rw [hWR_comp, hWR_comp, Category.assoc, h₂ g, ← Category.assoc, h₁ g, Category.assoc]
  · intro i r k X₂ Y₂ g
    refine dotTrunc_hom_ind
      (fun {X₂ Y₂} g ↦
        dotWRMap (dotTruncWeight X₂) (dotTruncE i r k) ≫
            dotWLMap (k + r • simpleRoot i) g =
          dotWLMap k g ≫ dotWRMap (dotTruncWeight Y₂) (dotTruncE i r k))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
    · intro _ _; rw [hWL_zero, hWL_zero, Limits.comp_zero, Limits.zero_comp]
    · intro _ _ g₁ g₂ h₁ h₂
      rw [hWL_add, hWL_add, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂]
    · intro _ _ c g₁ h₁
      rw [hWL_smul, hWL_smul, Linear.comp_smul, Linear.smul_comp, h₁]
    · intro l
      -- Reduce `dotTruncWeight (dotTruncObj m₂ n l)` definitionally to `l`.
      change dotWRMap l (dotTruncE i r k) ≫
          dotWLMap (k + r • simpleRoot i) (𝟙 (dotTruncObj m₂ n l)) =
        dotWLMap k (𝟙 (dotTruncObj m₂ n l)) ≫ dotWRMap l (dotTruncE i r k)
      rw [hWL_id, hWL_id]
      -- Normalize the implicit objects of `𝟙 _` after rewriting `hWL_id`.
      change dotWRMap l (dotTruncE i r k) ≫ 𝟙 _ = 𝟙 _ ≫ dotWRMap l (dotTruncE i r k)
      rw [Category.comp_id, Category.id_comp]
    · intro _ _ _ g₁ g₂ h₁ h₂
      rw [hWL_comp, hWL_comp, ← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]
    · intro j s l
      have hfar : i.val + 1 < m₁ + j.val ∨ (m₁ + j.val) + 1 < i.val := by omega
      -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
      change dotWRMap l (dotTruncE i r k) ≫ dotWLMap (k + r • simpleRoot i) (dotTruncE j s l) =
        dotWLMap k (dotTruncE j s l) ≫ dotWRMap (l + s • simpleRoot j) (dotTruncE i r k)
      rw [hWR_E, hWL_E, hWL_E, hWR_E]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _),
        hE_shift ⟨m₁ + j.val, by omega⟩ s (glPrepend_add_left k l i r).symm,
        ← Category.assoc (eqToHom _),
        hE_shift ⟨i.val, by omega⟩ r (glPrepend_add_right k l j s).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncE _ _ _), ← Category.assoc (dotTruncE _ _ _),
        dotTrunc_comm_E (K := K) (q := q) (n := n) hfar.symm s r (glPrepend k l)]
      simp only [Category.assoc, eqToHom_trans]
    · intro j s l
      have hne : (⟨i.val, by omega⟩ : Fin (m₂ + m₁ - 1)) ≠ ⟨m₁ + j.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
      change dotWRMap l (dotTruncE i r k) ≫ dotWLMap (k + r • simpleRoot i) (dotTruncF j s l) =
        dotWLMap k (dotTruncF j s l) ≫ dotWRMap (l - s • simpleRoot j) (dotTruncE i r k)
      rw [hWR_E, hWL_F, hWL_F, hWR_E]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _),
        hF_shift ⟨m₁ + j.val, by omega⟩ s (glPrepend_add_left k l i r).symm,
        ← Category.assoc (eqToHom _),
        hE_shift ⟨i.val, by omega⟩ r (glPrepend_sub_right k l j s).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncF _ _ _),
        dotTrunc_comm_EF (K := K) (q := q) (n := n) hne r s (glPrepend k l)]
      simp only [Category.assoc, eqToHom_trans]
  · intro i r k X₂ Y₂ g
    refine dotTrunc_hom_ind
      (fun {X₂ Y₂} g ↦
        dotWRMap (dotTruncWeight X₂) (dotTruncF i r k) ≫
            dotWLMap (k - r • simpleRoot i) g =
          dotWLMap k g ≫ dotWRMap (dotTruncWeight Y₂) (dotTruncF i r k))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
    · intro _ _; rw [hWL_zero, hWL_zero, Limits.comp_zero, Limits.zero_comp]
    · intro _ _ g₁ g₂ h₁ h₂
      rw [hWL_add, hWL_add, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂]
    · intro _ _ c g₁ h₁
      rw [hWL_smul, hWL_smul, Linear.comp_smul, Linear.smul_comp, h₁]
    · intro l
      -- Reduce `dotTruncWeight (dotTruncObj m₂ n l)` definitionally to `l`.
      change dotWRMap l (dotTruncF i r k) ≫
          dotWLMap (k - r • simpleRoot i) (𝟙 (dotTruncObj m₂ n l)) =
        dotWLMap k (𝟙 (dotTruncObj m₂ n l)) ≫ dotWRMap l (dotTruncF i r k)
      rw [hWL_id, hWL_id]
      -- Normalize the implicit objects of `𝟙 _` after rewriting `hWL_id`.
      change dotWRMap l (dotTruncF i r k) ≫ 𝟙 _ = 𝟙 _ ≫ dotWRMap l (dotTruncF i r k)
      rw [Category.comp_id, Category.id_comp]
    · intro _ _ _ g₁ g₂ h₁ h₂
      rw [hWL_comp, hWL_comp, ← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]
    · intro j s l
      have hne : (⟨m₁ + j.val, by omega⟩ : Fin (m₂ + m₁ - 1)) ≠ ⟨i.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
      change dotWRMap l (dotTruncF i r k) ≫ dotWLMap (k - r • simpleRoot i) (dotTruncE j s l) =
        dotWLMap k (dotTruncE j s l) ≫ dotWRMap (l + s • simpleRoot j) (dotTruncF i r k)
      rw [hWR_F, hWL_E, hWL_E, hWR_F]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _),
        hE_shift ⟨m₁ + j.val, by omega⟩ s (glPrepend_sub_left k l i r).symm,
        ← Category.assoc (eqToHom _),
        hF_shift ⟨i.val, by omega⟩ r (glPrepend_add_right k l j s).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncF _ _ _),
        dotTrunc_comm_EF (K := K) (q := q) (n := n) hne s r (glPrepend k l)]
      simp only [Category.assoc, eqToHom_trans]
    · intro j s l
      have hfar : i.val + 1 < m₁ + j.val ∨ (m₁ + j.val) + 1 < i.val := by omega
      -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
      change dotWRMap l (dotTruncF i r k) ≫ dotWLMap (k - r • simpleRoot i) (dotTruncF j s l) =
        dotWLMap k (dotTruncF j s l) ≫ dotWRMap (l - s • simpleRoot j) (dotTruncF i r k)
      rw [hWR_F, hWL_F, hWL_F, hWR_F]
      simp only [Category.assoc]
      rw [← Category.assoc (eqToHom _),
        hF_shift ⟨m₁ + j.val, by omega⟩ s (glPrepend_sub_left k l i r).symm,
        ← Category.assoc (eqToHom _),
        hF_shift ⟨i.val, by omega⟩ r (glPrepend_sub_right k l j s).symm]
      simp only [Category.assoc, eqToHom_trans]
      rw [← Category.assoc (dotTruncF _ _ _), ← Category.assoc (dotTruncF _ _ _),
        dotTrunc_comm_F (K := K) (q := q) (n := n) hfar.symm s r (glPrepend k l)]
      simp only [Category.assoc, eqToHom_trans]

end DotTruncEmbed

end Papers.arxiv_1210_6437
