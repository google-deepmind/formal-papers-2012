/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.BraidingDotBraidRel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Induction Principle and Horizontal Whiskering on $\dot{U}^n(\mathfrak{gl}_m)$

Provides the structural induction principle `dotTrunc_hom_ind`, the contiguous shift embeddings
`dotShiftFunctor`, and the horizontal whiskering functors `dotTruncWhiskerLeft` and
`dotTruncWhiskerRight` (with their interchange law `dotTruncWhisker_interchange`) used to build
the monoidal category $\dot{U}^n(\mathfrak{gl}_\bullet)$.

The whiskering functors are the tensor product of morphisms of
$\dot{U}^n(\mathfrak{gl}_\bullet)$ (`BraidingDotMonoidal`), the source category of the braided
functor $\Phi_\bullet^n$ of Theorem 6.2.1.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section DotTruncEmbed

variable {K : Type u} [Field K]

namespace DotUqGlTrunc

/-- Divided powers of distant raising generators commute in $\dot{U}^n(\mathfrak{gl}_m)$
(`arXiv:1210.6437v4`, §4.1):
$E_i^{(r)} E_j^{(s)} \mathbf{1}_{\underline{k}} = E_j^{(s)} E_i^{(r)} \mathbf{1}_{\underline{k}}$
for $|i - j| > 1$. -/
@[reassoc]
theorem divE_comp_divE_comm {q : K} {m n : ℕ} {i j : Fin (m - 1)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) {k a b : GlWeight m}
    (l : GlWeight m) (ha : a = k + s • simpleRoot j) (hb : b = k + r • simpleRoot i) :
    divE (q := q) (n := n) j s k a ≫ divE i r a l = divE i r k b ≫ divE j s b l := by
  simp only [divE, ← Functor.map_comp, DotUqGl.divE_comp_divE_comm hfar r s l ha hb]

/-- Divided powers of distant lowering generators commute in $\dot{U}^n(\mathfrak{gl}_m)$
(`arXiv:1210.6437v4`, §4.1):
$F_i^{(r)} F_j^{(s)} \mathbf{1}_{\underline{k}} = F_j^{(s)} F_i^{(r)} \mathbf{1}_{\underline{k}}$
for $|i - j| > 1$. -/
@[reassoc]
theorem divF_comp_divF_comm {q : K} {m n : ℕ} {i j : Fin (m - 1)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) {k a b : GlWeight m}
    (l : GlWeight m) (ha : a = k - s • simpleRoot j) (hb : b = k - r • simpleRoot i) :
    divF (q := q) (n := n) j s k a ≫ divF i r a l = divF i r k b ≫ divF j s b l := by
  simp only [divF, ← Functor.map_comp, DotUqGl.divF_comp_divF_comm hfar r s l ha hb]

end DotUqGlTrunc

open DotUqGlTrunc

/-- Structural induction principle for morphisms in `DotUqGlTrunc K q m n`: any property closed
under `0`, `+`, `•`, `𝟙`, `≫`, and holding on all divided powers `divE i r k (k + r • α_i)` and
`divF i r k (k - r • α_i)`, holds for every morphism. -/
theorem dotTrunc_hom_ind {q : K} {m n : ℕ}
    (P : ∀ {X Y : DotUqGlTrunc K q m n}, (X ⟶ Y) → Prop)
    (hzero : ∀ {X Y}, P (0 : X ⟶ Y))
    (hadd : ∀ {X Y} {f g : X ⟶ Y}, P f → P g → P (f + g))
    (hsmul : ∀ {X Y} (c : K) {f : X ⟶ Y}, P f → P (c • f))
    (hid : ∀ (k : GlWeight m), P (𝟙 (dotTruncObj (K := K) (q := q) m n k)))
    (hcomp : ∀ {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z}, P f → P g → P (f ≫ g))
    (hE : ∀ (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m),
      P (divE (q := q) (n := n) i r k (k + r • simpleRoot i)))
    (hF : ∀ (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m),
      P (divF (q := q) (n := n) i r k (k - r • simpleRoot i)))
    {X Y : DotUqGlTrunc K q m n} (f : X ⟶ Y) : P f := by
  rcases X with ⟨⟨X0⟩⟩
  rcases Y with ⟨⟨Y0⟩⟩
  obtain ⟨g1, rfl⟩ := (toDotSubQuot K q m (IsNBounded n)).map_surjective f
  obtain ⟨g0, rfl⟩ := (toDotUqGl K q m).map_surjective g1
  -- Write the endpoints as the images of `X0` and `Y0` under the two quotient functors.
  change P ((toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map g0))
  induction g0 using FreeDotUqGl.hom_induction with
  | zero => rw [Functor.map_zero, Functor.map_zero]; exact hzero
  | add h₁ h₂ => rw [Functor.map_add, Functor.map_add]; exact hadd h₁ h₂
  | smul c h => rw [Functor.map_smul, Functor.map_smul]; exact hsmul c h
  | id k => rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; exact hid k
  | comp_divE i r k l g hg =>
    rw [Functor.map_comp, Functor.map_comp, DotUqGl.toDotUqGl_map_divE]
    refine hcomp hg ?_
    by_cases h : l = k + r • simpleRoot i
    · exact h ▸ hE i r k
    · rw [DotUqGl.divE_eq_zero i r h, Functor.map_zero]; exact hzero
  | comp_divF i r k l g hg =>
    rw [Functor.map_comp, Functor.map_comp, DotUqGl.toDotUqGl_map_divF]
    refine hcomp hg ?_
    by_cases h : l = k - r • simpleRoot i
    · exact h ▸ hF i r k
    · rw [DotUqGl.divF_eq_zero i r h, Functor.map_zero]; exact hzero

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
  embed_injective : Function.Injective embed

/-- Images of the generators of $\dot{U}(\mathfrak{gl}_m)$ under the contiguous shift specified
by `S`: $E_i^{(r)} \mathbf{1}_{\underline{k}}$ and $F_i^{(r)} \mathbf{1}_{\underline{k}}$ go to
the generators with index shifted by `S.shift` between the embedded weights. -/
@[expose] def dotShiftData (q : K) {m M n : ℕ} (S : DotShiftSpec m M n) :
    DotGeneratorData m (DotUqGlTrunc K q M n) where
  obj k := dotTruncObj M n (S.embed k)
  mapE i r k l := (toDotSubQuot K q M (IsNBounded n)).map
    (DotUqGl.divE ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) (S.embed l))
  mapF i r k l := (toDotSubQuot K q M (IsNBounded n)).map
    (DotUqGl.divF ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) (S.embed l))

/-- The shifted generators satisfy the relations (4.1) to (4.5) of `arXiv:1210.6437v4`. -/
theorem dotShiftData_map_rel (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    ⦃X Y : FreeDotUqGl K m⦄ ⦃f g : X ⟶ Y⦄ (h : DotRel K q m f g) :
    ((dotShiftData (K := K) q S).freeFunctor K).map f =
      ((dotShiftData (K := K) q S).freeFunctor K).map g := by
  have hs := S.hshift
  have hE : ∀ (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m), l = k + r • simpleRoot i →
      ((dotShiftData (K := K) q S).freeFunctor K).map (FreeDotUqGl.divE i r k l) =
        (toDotSubQuot K q M (IsNBounded n)).map
          (DotUqGl.divE ⟨S.shift + i.val, by omega⟩ r (S.embed k) (S.embed l)) :=
    fun i r _ _ h ↦ (dotShiftData (K := K) q S).freeFunctor_map_divE K i r h
  have hF : ∀ (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m), l = k - r • simpleRoot i →
      ((dotShiftData (K := K) q S).freeFunctor K).map (FreeDotUqGl.divF i r k l) =
        (toDotSubQuot K q M (IsNBounded n)).map
          (DotUqGl.divF ⟨S.shift + i.val, by omega⟩ r (S.embed k) (S.embed l)) :=
    fun i r _ _ h ↦ (dotShiftData (K := K) q S).freeFunctor_map_divF K i r h
  have eAdd : ∀ (i : Fin (m - 1)) (r : ℕ) {k l : GlWeight m}, l = k + r • simpleRoot i →
      S.embed l = S.embed k + r • simpleRoot ⟨S.shift + i.val, by omega⟩ :=
    fun i r k _ h ↦ (congrArg S.embed h).trans (S.embed_add k i r)
  have eSub : ∀ (i : Fin (m - 1)) (r : ℕ) {k l : GlWeight m}, l = k - r • simpleRoot i →
      S.embed l = S.embed k - r • simpleRoot ⟨S.shift + i.val, by omega⟩ :=
    fun i r k _ h ↦ (congrArg S.embed h).trans (S.embed_sub k i r)
  have eAdd1 : ∀ (i : Fin (m - 1)) {k l : GlWeight m}, l = k + simpleRoot i →
      S.embed l = S.embed k + simpleRoot ⟨S.shift + i.val, by omega⟩ := fun i k l h ↦ by
    simpa only [one_nsmul] using eAdd i 1 (k := k) (l := l) (by rw [h, one_nsmul])
  have eSub1 : ∀ (i : Fin (m - 1)) {k l : GlWeight m}, l = k - simpleRoot i →
      S.embed l = S.embed k - simpleRoot ⟨S.shift + i.val, by omega⟩ := fun i k l h ↦ by
    simpa only [one_nsmul] using eSub i 1 (k := k) (l := l) (by rw [h, one_nsmul])
  cases h with
  | zero_E i k =>
    rw [hE i 0 k k (by rw [zero_nsmul, add_zero]), CategoryTheory.Functor.map_id]
    exact (congrArg _ (DotUqGl.divE_zero _ _)).trans (CategoryTheory.Functor.map_id _ _)
  | zero_F i k =>
    rw [hF i 0 k k (by rw [zero_nsmul, sub_zero]), CategoryTheory.Functor.map_id]
    exact (congrArg _ (DotUqGl.divF_zero _ _)).trans (CategoryTheory.Functor.map_id _ _)
  | @switch i r s k l w hl hn =>
    rw [Functor.map_comp, Functor.map_sum, hF i s k l hl, hE i r l w hn]
    have key := congrArg (toDotSubQuot K q M (IsNBounded n)).map
      (DotUqGl.divF_comp_divE (K := K) (q := q) ⟨S.shift + i.val, by omega⟩ r s (S.embed w)
        (eSub i s hl))
    simp only [Functor.map_comp, Functor.map_sum, Functor.map_smul] at key
    refine key.trans (Finset.sum_congr rfl fun t ht ↦ ?_)
    have ht' : t ≤ r ∧ t ≤ s := by have := Finset.mem_range.mp ht; omega
    rw [Functor.map_smul, Functor.map_comp, hE i (r - t) k _ rfl,
      hF i (s - t) _ w (by
        rw [hn, hl]; ext x
        simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
        rw [Nat.cast_sub ht'.left, Nat.cast_sub ht'.right]; ring), S.embed_pairing]
    exact congrArg (fun A : GlWeight M ↦ qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
      ((toDotSubQuot K q M (IsNBounded n)).map
          (DotUqGl.divE ⟨S.shift + i.val, by omega⟩ (r - t) (S.embed k) A) ≫
        (toDotSubQuot K q M (IsNBounded n)).map
          (DotUqGl.divF ⟨S.shift + i.val, by omega⟩ (s - t) A (S.embed w))))
      (S.embed_add k i (r - t)).symm
  | @comm_EF i j hij r s k l l' w hl hl' hn =>
    have hij' : (⟨S.shift + i.val, by omega⟩ : Fin (M - 1)) ≠ ⟨S.shift + j.val, by omega⟩ :=
      fun heq ↦ hij (Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega))
    rw [Functor.map_comp, Functor.map_comp, hF j s k l hl, hE i r l w hn, hE i r k l' hl',
      hF j s l' w (by rw [hn, hl, hl']; abel)]
    have key := congrArg (toDotSubQuot K q M (IsNBounded n)).map
      (DotUqGl.divF_comp_divE_of_ne (K := K) (q := q) hij' r s (S.embed w) (eSub j s hl)
        (eAdd i r hl'))
    simp only [Functor.map_comp] at key
    exact key
  | @serre_E i j hadj k a b c d w ha hb hn hc hd =>
    have hadj' : S.shift + i.val + 1 = S.shift + j.val ∨
        S.shift + j.val + 1 = S.shift + i.val := by omega
    simp only [Functor.map_comp, Functor.map_add]
    rw [hE i 1 k a (by rw [ha, one_nsmul]), hE j 1 a b (by rw [hb, one_nsmul]),
      hE i 1 b w (by rw [hn, one_nsmul]), hE j 1 k c (by rw [hc, one_nsmul]),
      hE i 2 c w (by rw [hn, hb, ha, hc]; abel), hE i 2 k d hd,
      hE j 1 d w (by rw [hn, hb, ha, hd]; abel)]
    have key := congrArg (toDotSubQuot K q M (IsNBounded n)).map
      (DotUqGl.divE_serre (K := K) (q := q) (i := ⟨S.shift + i.val, by omega⟩)
        (j := ⟨S.shift + j.val, by omega⟩) hadj' (S.embed w) (eAdd1 i ha) (eAdd1 j hb)
        (eAdd1 j hc) (eAdd i 2 hd))
    simp only [Functor.map_comp, Functor.map_add] at key
    exact key
  | @serre_F i j hadj k a b c d w ha hb hn hc hd =>
    have hadj' : S.shift + i.val + 1 = S.shift + j.val ∨
        S.shift + j.val + 1 = S.shift + i.val := by omega
    simp only [Functor.map_comp, Functor.map_add]
    rw [hF i 1 k a (by rw [ha, one_nsmul]), hF j 1 a b (by rw [hb, one_nsmul]),
      hF i 1 b w (by rw [hn, one_nsmul]), hF j 1 k c (by rw [hc, one_nsmul]),
      hF i 2 c w (by rw [hn, hb, ha, hc]; abel), hF i 2 k d hd,
      hF j 1 d w (by rw [hn, hb, ha, hd]; abel)]
    have key := congrArg (toDotSubQuot K q M (IsNBounded n)).map
      (DotUqGl.divF_serre (K := K) (q := q) (i := ⟨S.shift + i.val, by omega⟩)
        (j := ⟨S.shift + j.val, by omega⟩) hadj' (S.embed w) (eSub1 i ha) (eSub1 j hb)
        (eSub1 j hc) (eSub i 2 hd))
    simp only [Functor.map_comp, Functor.map_add] at key
    exact key
  | @comm_E i j hfar r s k l l' w hl hl' hn =>
    have hfar' : S.shift + i.val + 1 < S.shift + j.val ∨
        S.shift + j.val + 1 < S.shift + i.val := by omega
    rw [Functor.map_comp, Functor.map_comp, hE j s k l hl, hE i r l w hn, hE i r k l' hl',
      hE j s l' w (by rw [hn, hl, hl']; abel)]
    have key := congrArg (toDotSubQuot K q M (IsNBounded n)).map
      (DotUqGl.divE_comp_divE_comm (K := K) (q := q) (i := ⟨S.shift + i.val, by omega⟩)
        (j := ⟨S.shift + j.val, by omega⟩) hfar' r s (S.embed w) (eAdd j s hl) (eAdd i r hl'))
    simp only [Functor.map_comp] at key
    exact key
  | @comm_F i j hfar r s k l l' w hl hl' hn =>
    have hfar' : S.shift + i.val + 1 < S.shift + j.val ∨
        S.shift + j.val + 1 < S.shift + i.val := by omega
    rw [Functor.map_comp, Functor.map_comp, hF j s k l hl, hF i r l w hn, hF i r k l' hl',
      hF j s l' w (by rw [hn, hl, hl']; abel)]
    have key := congrArg (toDotSubQuot K q M (IsNBounded n)).map
      (DotUqGl.divF_comp_divF_comm (K := K) (q := q) (i := ⟨S.shift + i.val, by omega⟩)
        (j := ⟨S.shift + j.val, by omega⟩) hfar' r s (S.embed w) (eSub j s hl) (eSub i r hl'))
    simp only [Functor.map_comp] at key
    exact key
  | @div_E i r s k l w hl hn =>
    rw [Functor.map_comp, Functor.map_smul, hE i r k l hl, hE i s l w hn,
      hE i (r + s) k w (by rw [hn, hl, add_nsmul, add_assoc])]
    have key := congrArg (toDotSubQuot K q M (IsNBounded n)).map
      (DotUqGl.divE_comp_divE (K := K) (q := q) ⟨S.shift + i.val, by omega⟩ r s (S.embed w)
        (eAdd i r hl))
    simp only [Functor.map_comp, Functor.map_smul] at key
    exact key
  | @div_F i r s k l w hl hn =>
    rw [Functor.map_comp, Functor.map_smul, hF i r k l hl, hF i s l w hn,
      hF i (r + s) k w (by rw [hn, hl, add_nsmul, sub_sub])]
    have key := congrArg (toDotSubQuot K q M (IsNBounded n)).map
      (DotUqGl.divF_comp_divF (K := K) (q := q) ⟨S.shift + i.val, by omega⟩ r s (S.embed w)
        (eSub i r hl))
    simp only [Functor.map_comp, Functor.map_smul] at key
    exact key

/-- The functor induced by the shifted generators sends the identity of a weight that is not
$n$-bounded to zero. -/
theorem dotShiftData_kill (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    (k : GlWeight m) (hk : ¬ IsNBounded n k) :
    ((dotShiftData q S).functor (dotShiftData_map_rel q S)).map (𝟙 (DotUqGl.obj k)) = 0 := by
  rw [CategoryTheory.Functor.map_id]
  exact toDotSubQuot_map_id_eq_zero (K := K) (q := q) (P := IsNBounded n)
    (S.embed_not_nBounded k hk)

/-- Contiguous-shift $K$-linear functor `DotUqGlTrunc K q m n ⥤ DotUqGlTrunc K q M n`,
with `obj X = dotTruncObj M n (S.embed (dotTruncWeight X))` definitionally. -/
@[expose] def dotShiftFunctor (q : K) {m M n : ℕ} (S : DotShiftSpec m M n) :
    DotUqGlTrunc K q m n ⥤ DotUqGlTrunc K q M n where
  obj X := dotTruncObj M n (S.embed (dotTruncWeight X))
  map f := (DotUqGlSubQuot.lift (IsNBounded n)
    ((dotShiftData q S).functor (dotShiftData_map_rel q S)) (dotShiftData_kill q S)).map f
  map_id X := (DotUqGlSubQuot.lift (IsNBounded n)
    ((dotShiftData q S).functor (dotShiftData_map_rel q S)) (dotShiftData_kill q S)).map_id X
  map_comp f g := (DotUqGlSubQuot.lift (IsNBounded n)
    ((dotShiftData q S).functor (dotShiftData_map_rel q S))
    (dotShiftData_kill q S)).map_comp f g

/-- The shift embedding `dotShiftFunctor` is additive. -/
instance dotShiftFunctor_additive (q : K) {m M n : ℕ} (S : DotShiftSpec m M n) :
    (dotShiftFunctor (K := K) q S).Additive where
  map_add := (DotUqGlSubQuot.lift_additive (K := K) (q := q) (IsNBounded n)
    ((dotShiftData q S).functor (dotShiftData_map_rel q S)) (dotShiftData_kill q S)).map_add

/-- The shift embedding `dotShiftFunctor` is $K$-linear. -/
instance dotShiftFunctor_linear (q : K) {m M n : ℕ} (S : DotShiftSpec m M n) :
    (dotShiftFunctor (K := K) q S).Linear K where
  map_smul := (DotUqGlSubQuot.lift_linear (K := K) (q := q) (IsNBounded n)
    ((dotShiftData q S).functor (dotShiftData_map_rel q S)) (dotShiftData_kill q S)).map_smul

/-- The contiguous-shift functor sends the generator
$E_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to the generator with
shifted index between the embedded weights, for all pairs of weights. -/
theorem dotShiftFunctor_map_divE (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    (dotShiftFunctor (K := K) q S).map (divE i r k l) =
      divE ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) (S.embed l) := by
  by_cases h : l = k + r • simpleRoot i
  · exact (dotShiftData q S).functor_map_divE (dotShiftData_map_rel q S) i r h
  · rw [divE_eq_zero i r h, Functor.map_zero,
      divE_eq_zero _ r fun h' ↦ h (S.embed_injective (h'.trans (S.embed_add k i r).symm))]
    rfl

/-- The contiguous-shift functor sends the generator
$F_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ to the generator with
shifted index between the embedded weights, for all pairs of weights. -/
theorem dotShiftFunctor_map_divF (q : K) {m M n : ℕ} (S : DotShiftSpec m M n)
    (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    (dotShiftFunctor (K := K) q S).map (divF i r k l) =
      divF ⟨S.shift + i.val, by have := S.hshift; omega⟩ r (S.embed k) (S.embed l) := by
  by_cases h : l = k - r • simpleRoot i
  · exact (dotShiftData q S).functor_map_divF (dotShiftData_map_rel q S) i r h
  · rw [divF_eq_zero i r h, Functor.map_zero,
      divF_eq_zero _ r fun h' ↦ h (S.embed_injective (h'.trans (S.embed_sub k i r).symm))]
    rfl

/-! ### `glPrepend` / `finPrepend` Arithmetic and Whiskering Functors -/

/-- The first $m_1$ entries of the concatenation $\underline{k}\,\underline{l}$ are those of
$\underline{k}$. -/
theorem glPrepend_apply_lt :
    ∀ {m₁ m₂ : ℕ} (k : GlWeight m₁) (l : GlWeight m₂) (j : Fin (m₂ + m₁)) (hj : j.val < m₁),
      glPrepend k l j = k ⟨j.val, hj⟩
  | 0, _, _, _, _, hj => by omega
  | m₁ + 1, m₂, k, l, ⟨0, _⟩, _ => rfl
  | m₁ + 1, m₂, k, l, ⟨j + 1, hj⟩, hj' =>
    glPrepend_apply_lt (fun x ↦ k x.succ) l ⟨j, by omega⟩ (Nat.lt_of_succ_lt_succ hj')

/-- The last $m_2$ entries of the concatenation $\underline{k}\,\underline{l}$ are those of
$\underline{l}$. -/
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

/-- Adding $r\alpha_i$ to the first block of a concatenation adds $r\alpha_i$ to the
concatenation. -/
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

/-- Subtracting $r\alpha_i$ from the first block of a concatenation subtracts $r\alpha_i$ from
the concatenation. -/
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

/-- Adding $r\alpha_i$ to the second block of a concatenation adds $r\alpha_{m_1 + i}$ to the
concatenation. -/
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

/-- Subtracting $r\alpha_i$ from the second block of a concatenation subtracts
$r\alpha_{m_1 + i}$ from the concatenation. -/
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

/-- Concatenation of weights is associative: $(\underline{k}\,\underline{l})\,\underline{r}$ and
$\underline{k}\,(\underline{l}\,\underline{r})$ have the same entries. -/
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

/-- Concatenation of weights is injective in the first weight. -/
theorem glPrepend_left_injective {m₁ m₂ : ℕ} {k k' : GlWeight m₁} {l : GlWeight m₂}
    (h : glPrepend k l = glPrepend k' l) : k = k' := by
  funext j
  have := congrFun h ⟨j.val, by omega⟩
  rwa [glPrepend_apply_lt k l _ j.isLt, glPrepend_apply_lt k' l _ j.isLt] at this

/-- Concatenation of weights is injective in the second weight. -/
theorem glPrepend_right_injective {m₁ m₂ : ℕ} {k : GlWeight m₁} {l l' : GlWeight m₂}
    (h : glPrepend k l = glPrepend k l') : l = l' := by
  funext j
  have := congrFun h ⟨m₁ + j.val, by omega⟩
  rw [glPrepend_apply_ge k l _ (Nat.le_add_right _ _),
    glPrepend_apply_ge k l' _ (Nat.le_add_right _ _)] at this
  simpa only [Nat.add_sub_cancel_left] using this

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
  embed_injective _ _ h := glPrepend_left_injective h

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
  embed_injective _ _ h := glPrepend_right_injective h

/-- Right-whiskering functor `(- ⊗ l)` on `DotUqGlTrunc`: places `l` to the right of `k`. -/
@[expose] def dotTruncWhiskerRight (q : K) {m₁ m₂ : ℕ} (n : ℕ) (l : GlWeight m₂) :
    DotUqGlTrunc K q m₁ n ⥤ DotUqGlTrunc K q (m₂ + m₁) n :=
  dotShiftFunctor q (dotWhiskerRightSpec n l)

/-- Left-whiskering functor `(k ⊗ -)` on `DotUqGlTrunc`: places `k` to the left of `l`. -/
@[expose] def dotTruncWhiskerLeft (q : K) {m₁ m₂ : ℕ} (n : ℕ) (k : GlWeight m₁) :
    DotUqGlTrunc K q m₂ n ⥤ DotUqGlTrunc K q (m₂ + m₁) n :=
  dotShiftFunctor q (dotWhiskerLeftSpec n k)

/-- The whiskering functor $- \otimes \underline{l}$ of $\dot{U}^n(\mathfrak{gl}_m)$ is additive. -/
instance dotTruncWhiskerRight_additive (q : K) {m₁ m₂ : ℕ} (n : ℕ) (l : GlWeight m₂) :
    (dotTruncWhiskerRight (K := K) q (m₁ := m₁) n l).Additive :=
  dotShiftFunctor_additive q _

/-- The whiskering functor $- \otimes \underline{l}$ of $\dot{U}^n(\mathfrak{gl}_m)$ is
$K$-linear. -/
instance dotTruncWhiskerRight_linear (q : K) {m₁ m₂ : ℕ} (n : ℕ) (l : GlWeight m₂) :
    (dotTruncWhiskerRight (K := K) q (m₁ := m₁) n l).Linear K :=
  dotShiftFunctor_linear q _

/-- The whiskering functor $\underline{k} \otimes -$ of $\dot{U}^n(\mathfrak{gl}_m)$ is additive. -/
instance dotTruncWhiskerLeft_additive (q : K) {m₁ m₂ : ℕ} (n : ℕ) (k : GlWeight m₁) :
    (dotTruncWhiskerLeft (K := K) q (m₂ := m₂) n k).Additive :=
  dotShiftFunctor_additive q _

/-- The whiskering functor $\underline{k} \otimes -$ of $\dot{U}^n(\mathfrak{gl}_m)$ is
$K$-linear. -/
instance dotTruncWhiskerLeft_linear (q : K) {m₁ m₂ : ℕ} (n : ℕ) (k : GlWeight m₁) :
    (dotTruncWhiskerLeft (K := K) q (m₂ := m₂) n k).Linear K :=
  dotShiftFunctor_linear q _

/-- Right whiskering by $\underline{l}$ sends $E_i^{(r)} \mathbf{1}_{\underline{k}}$ to
$E_i^{(r)} \mathbf{1}_{\underline{k}\,\underline{l}}$. -/
theorem dotTruncWhiskerRight_map_divE (q : K) {m₁ m₂ n : ℕ} (l : GlWeight m₂)
    (i : Fin (m₁ - 1)) (r : ℕ) (k k' : GlWeight m₁) :
    (dotTruncWhiskerRight (K := K) q n l).map (divE (q := q) (n := n) i r k k') =
      divE ⟨i.val, by omega⟩ r (glPrepend k l) (glPrepend k' l) :=
  (dotShiftFunctor_map_divE (K := K) q (dotWhiskerRightSpec n l) i r k k').trans
    (congrArg (fun j ↦ divE j r (glPrepend k l) (glPrepend k' l)) (Fin.ext (Nat.zero_add _)))

/-- Right whiskering by $\underline{l}$ sends $F_i^{(r)} \mathbf{1}_{\underline{k}}$ to
$F_i^{(r)} \mathbf{1}_{\underline{k}\,\underline{l}}$. -/
theorem dotTruncWhiskerRight_map_divF (q : K) {m₁ m₂ n : ℕ} (l : GlWeight m₂)
    (i : Fin (m₁ - 1)) (r : ℕ) (k k' : GlWeight m₁) :
    (dotTruncWhiskerRight (K := K) q n l).map (divF (q := q) (n := n) i r k k') =
      divF ⟨i.val, by omega⟩ r (glPrepend k l) (glPrepend k' l) :=
  (dotShiftFunctor_map_divF (K := K) q (dotWhiskerRightSpec n l) i r k k').trans
    (congrArg (fun j ↦ divF j r (glPrepend k l) (glPrepend k' l)) (Fin.ext (Nat.zero_add _)))

/-- Left whiskering by $\underline{k}$ sends $E_i^{(r)} \mathbf{1}_{\underline{l}}$ to
$E_{m_1 + i}^{(r)} \mathbf{1}_{\underline{k}\,\underline{l}}$. -/
theorem dotTruncWhiskerLeft_map_divE (q : K) {m₁ m₂ n : ℕ} (k : GlWeight m₁)
    (i : Fin (m₂ - 1)) (r : ℕ) (l l' : GlWeight m₂) :
    (dotTruncWhiskerLeft (K := K) q n k).map (divE (q := q) (n := n) i r l l') =
      divE ⟨m₁ + i.val, by omega⟩ r (glPrepend k l) (glPrepend k l') :=
  dotShiftFunctor_map_divE (K := K) q (dotWhiskerLeftSpec n k) i r l l'

/-- Left whiskering by $\underline{k}$ sends $F_i^{(r)} \mathbf{1}_{\underline{l}}$ to
$F_{m_1 + i}^{(r)} \mathbf{1}_{\underline{k}\,\underline{l}}$. -/
theorem dotTruncWhiskerLeft_map_divF (q : K) {m₁ m₂ n : ℕ} (k : GlWeight m₁)
    (i : Fin (m₂ - 1)) (r : ℕ) (l l' : GlWeight m₂) :
    (dotTruncWhiskerLeft (K := K) q n k).map (divF (q := q) (n := n) i r l l') =
      divF ⟨m₁ + i.val, by omega⟩ r (glPrepend k l) (glPrepend k l') :=
  dotShiftFunctor_map_divF (K := K) q (dotWhiskerLeftSpec n k) i r l l'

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

/-- Interchange of a fixed right-whiskered morphism `f` with every left-whiskered morphism,
given interchange with the left-whiskered divided powers $E_j^{(s)}$ and $F_j^{(s)}$. -/
private theorem dotTruncWhisker_interchange_of_generators {q : K} {m₁ m₂ n : ℕ}
    {X₁ Y₁ : DotUqGlTrunc K q m₁ n} (f : X₁ ⟶ Y₁)
    (hE : ∀ (j : Fin (m₂ - 1)) (s : ℕ) (l : GlWeight m₂),
      dotWRMap l f ≫
          dotWLMap (dotTruncWeight Y₁) (divE (n := n) j s l (l + s • simpleRoot j)) =
        dotWLMap (dotTruncWeight X₁) (divE j s l (l + s • simpleRoot j)) ≫
          dotWRMap (l + s • simpleRoot j) f)
    (hF : ∀ (j : Fin (m₂ - 1)) (s : ℕ) (l : GlWeight m₂),
      dotWRMap l f ≫
          dotWLMap (dotTruncWeight Y₁) (divF (n := n) j s l (l - s • simpleRoot j)) =
        dotWLMap (dotTruncWeight X₁) (divF j s l (l - s • simpleRoot j)) ≫
          dotWRMap (l - s • simpleRoot j) f)
    {X₂ Y₂ : DotUqGlTrunc K q m₂ n} (g : X₂ ⟶ Y₂) :
    dotWRMap (dotTruncWeight X₂) f ≫ dotWLMap (dotTruncWeight Y₁) g =
      dotWLMap (dotTruncWeight X₁) g ≫ dotWRMap (dotTruncWeight Y₂) f := by
  have hWL_zero : ∀ {k : GlWeight m₁} {A B : DotUqGlTrunc K q m₂ n},
      dotWLMap (q := q) k (0 : A ⟶ B) = 0 :=
    fun {k _ _} ↦ (dotTruncWhiskerLeft q n k).map_zero _ _
  have hWL_add : ∀ {k : GlWeight m₁} {A B : DotUqGlTrunc K q m₂ n} (u v : A ⟶ B),
      dotWLMap (q := q) k (u + v) = dotWLMap k u + dotWLMap k v :=
    fun {k _ _} u v ↦ (dotTruncWhiskerLeft q n k).map_add (f := u) (g := v)
  have hWL_smul : ∀ {k : GlWeight m₁} {A B : DotUqGlTrunc K q m₂ n} (c : K) (u : A ⟶ B),
      dotWLMap (q := q) k (c • u) = c • dotWLMap k u :=
    fun {_ _ _} c u ↦ Functor.map_smul _ c u
  have hWL_id : ∀ {k : GlWeight m₁} (l : GlWeight m₂),
      dotWLMap (q := q) k (𝟙 (dotTruncObj m₂ n l)) = 𝟙 _ :=
    fun {_} l ↦ CategoryTheory.Functor.map_id _ _
  have hWL_comp : ∀ {k : GlWeight m₁} {A B C : DotUqGlTrunc K q m₂ n} (u : A ⟶ B) (v : B ⟶ C),
      dotWLMap (q := q) k (u ≫ v) = dotWLMap k u ≫ dotWLMap k v :=
    fun {_ _ _ _} u v ↦ Functor.map_comp _ u v
  refine dotTrunc_hom_ind
    (fun {X₂ Y₂} g ↦
      dotWRMap (dotTruncWeight X₂) f ≫ dotWLMap (dotTruncWeight Y₁) g =
        dotWLMap (dotTruncWeight X₁) g ≫ dotWRMap (dotTruncWeight Y₂) f)
    ?_ ?_ ?_ ?_ ?_ hE hF g
  · intro _ _; rw [hWL_zero, hWL_zero, Limits.comp_zero, Limits.zero_comp]
  · intro _ _ g₁ g₂ h₁ h₂
    rw [hWL_add, hWL_add, Preadditive.comp_add, Preadditive.add_comp, h₁, h₂]
  · intro _ _ c g₁ h₁
    rw [hWL_smul, hWL_smul, Linear.comp_smul, Linear.smul_comp, h₁]
  · intro l
    -- Reduce `dotTruncWeight (dotTruncObj m₂ n l)` definitionally to `l`.
    change dotWRMap l f ≫ dotWLMap (dotTruncWeight Y₁) (𝟙 (dotTruncObj m₂ n l)) =
      dotWLMap (dotTruncWeight X₁) (𝟙 (dotTruncObj m₂ n l)) ≫ dotWRMap l f
    rw [hWL_id, hWL_id]
    -- Normalize the implicit objects of `𝟙 _` after rewriting `hWL_id`.
    change dotWRMap l f ≫ 𝟙 _ = 𝟙 _ ≫ dotWRMap l f
    rw [Category.comp_id, Category.id_comp]
  · intro _ _ _ g₁ g₂ h₁ h₂
    rw [hWL_comp, hWL_comp, ← Category.assoc, h₁, Category.assoc, h₂, ← Category.assoc]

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
  have hWR_add : ∀ {l : GlWeight m₂} {A B : DotUqGlTrunc K q m₁ n} (u v : A ⟶ B),
      dotWRMap (q := q) l (u + v) = dotWRMap l u + dotWRMap l v :=
    fun {l _ _} u v ↦ (dotTruncWhiskerRight q n l).map_add (f := u) (g := v)
  have hWR_smul : ∀ {l : GlWeight m₂} {A B : DotUqGlTrunc K q m₁ n} (c : K) (u : A ⟶ B),
      dotWRMap (q := q) l (c • u) = c • dotWRMap l u :=
    fun {_ _ _} c u ↦ Functor.map_smul _ c u
  have hWR_id : ∀ {l : GlWeight m₂} (k : GlWeight m₁),
      dotWRMap (q := q) l (𝟙 (dotTruncObj m₁ n k)) = 𝟙 _ :=
    fun {_} k ↦ CategoryTheory.Functor.map_id _ _
  have hWR_comp : ∀ {l : GlWeight m₂} {A B C : DotUqGlTrunc K q m₁ n} (u : A ⟶ B) (v : B ⟶ C),
      dotWRMap (q := q) l (u ≫ v) = dotWRMap l u ≫ dotWRMap l v :=
    fun {_ _ _ _} u v ↦ Functor.map_comp _ u v
  have hWR_E : ∀ (l : GlWeight m₂) (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁),
      dotWRMap (q := q) l (divE (n := n) i r k (k + r • simpleRoot i)) =
        divE ⟨i.val, by omega⟩ r (glPrepend k l) (glPrepend (k + r • simpleRoot i) l) :=
    fun l i r _ ↦ dotTruncWhiskerRight_map_divE q l i r _ _
  have hWR_F : ∀ (l : GlWeight m₂) (i : Fin (m₁ - 1)) (r : ℕ) (k : GlWeight m₁),
      dotWRMap (q := q) l (divF (n := n) i r k (k - r • simpleRoot i)) =
        divF ⟨i.val, by omega⟩ r (glPrepend k l) (glPrepend (k - r • simpleRoot i) l) :=
    fun l i r _ ↦ dotTruncWhiskerRight_map_divF q l i r _ _
  have hWL_E : ∀ (k : GlWeight m₁) (i : Fin (m₂ - 1)) (r : ℕ) (l : GlWeight m₂),
      dotWLMap (q := q) k (divE (n := n) i r l (l + r • simpleRoot i)) =
        divE ⟨m₁ + i.val, by omega⟩ r (glPrepend k l) (glPrepend k (l + r • simpleRoot i)) :=
    fun k i r _ ↦ dotTruncWhiskerLeft_map_divE q k i r _ _
  have hWL_F : ∀ (k : GlWeight m₁) (i : Fin (m₂ - 1)) (r : ℕ) (l : GlWeight m₂),
      dotWLMap (q := q) k (divF (n := n) i r l (l - r • simpleRoot i)) =
        divF ⟨m₁ + i.val, by omega⟩ r (glPrepend k l) (glPrepend k (l - r • simpleRoot i)) :=
    fun k i r _ ↦ dotTruncWhiskerLeft_map_divF q k i r _ _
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
    refine dotTruncWhisker_interchange_of_generators _ (fun j s l ↦ ?_) (fun j s l ↦ ?_) g
    · have hfar : m₁ + j.val + 1 < i.val ∨ i.val + 1 < m₁ + j.val := by omega
      -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
      change dotWRMap l (divE i r k (k + r • simpleRoot i)) ≫
          dotWLMap (k + r • simpleRoot i) (divE j s l (l + s • simpleRoot j)) =
        dotWLMap k (divE j s l (l + s • simpleRoot j)) ≫
          dotWRMap (l + s • simpleRoot j) (divE i r k (k + r • simpleRoot i))
      rw [hWR_E, hWL_E, hWL_E, hWR_E]
      exact divE_comp_divE_comm hfar s r _ (glPrepend_add_left k l i r)
        (glPrepend_add_right k l j s)
    · have hne : (⟨i.val, by omega⟩ : Fin (m₂ + m₁ - 1)) ≠ ⟨m₁ + j.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
      change dotWRMap l (divE i r k (k + r • simpleRoot i)) ≫
          dotWLMap (k + r • simpleRoot i) (divF j s l (l - s • simpleRoot j)) =
        dotWLMap k (divF j s l (l - s • simpleRoot j)) ≫
          dotWRMap (l - s • simpleRoot j) (divE i r k (k + r • simpleRoot i))
      rw [hWR_E, hWL_F, hWL_F, hWR_E]
      exact (divF_comp_divE_of_ne hne r s _ (glPrepend_sub_right k l j s)
        (glPrepend_add_left k l i r)).symm
  · intro i r k X₂ Y₂ g
    refine dotTruncWhisker_interchange_of_generators _ (fun j s l ↦ ?_) (fun j s l ↦ ?_) g
    · have hne : (⟨m₁ + j.val, by omega⟩ : Fin (m₂ + m₁ - 1)) ≠ ⟨i.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
      change dotWRMap l (divF i r k (k - r • simpleRoot i)) ≫
          dotWLMap (k - r • simpleRoot i) (divE j s l (l + s • simpleRoot j)) =
        dotWLMap k (divE j s l (l + s • simpleRoot j)) ≫
          dotWRMap (l + s • simpleRoot j) (divF i r k (k - r • simpleRoot i))
      rw [hWR_F, hWL_E, hWL_E, hWR_F]
      exact divF_comp_divE_of_ne hne s r _ (glPrepend_sub_left k l i r)
        (glPrepend_add_right k l j s)
    · have hfar : m₁ + j.val + 1 < i.val ∨ i.val + 1 < m₁ + j.val := by omega
      -- Reduce `dotTruncWeight (dotTruncObj _ _ _)` definitionally to the underlying weights.
      change dotWRMap l (divF i r k (k - r • simpleRoot i)) ≫
          dotWLMap (k - r • simpleRoot i) (divF j s l (l - s • simpleRoot j)) =
        dotWLMap k (divF j s l (l - s • simpleRoot j)) ≫
          dotWRMap (l - s • simpleRoot j) (divF i r k (k - r • simpleRoot i))
      rw [hWR_F, hWL_F, hWL_F, hWR_F]
      exact divF_comp_divF_comm hfar s r _ (glPrepend_sub_left k l i r)
        (glPrepend_sub_right k l j s)

end DotTruncEmbed

end Papers.arxiv_1210_6437
