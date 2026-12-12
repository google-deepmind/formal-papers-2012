/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweFlat

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Flatness and Basis Theorem for $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$

Constructs the faithful left multiplication representation `bzLeftAction` on `QExtNM K n m`,
establishes `bzExtAlgEquiv : BZExtAlg K q n m ≃ₗ[K] QExtNM K n m`, and proves Berenstein–Zwicknagl
flatness in every degree (`finrank_bzExtAlgDeg`, Theorem 4.2.2(1)).
-/

public noncomputable section

open scoped BigOperators
open Finset

namespace Papers.arxiv_1210_6437

universe u

section BZFlatness

variable {K : Type u} [Field K]

/-- Linear endomorphism of `QExtNM K n m` corresponding to left multiplication by $z_{i,j}$
starting from column `p` (`p ≤ j`). -/
def leftMulStepLin (q : K) {n m : ℕ} (j : Fin m) (p : ℕ) (hp : p ≤ j.val) (i : Fin n) :
    Module.End K (QExtNM K n m) :=
  Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ (leftMulStep q j p hp i S)

@[simp] theorem leftMulStepLin_single (q : K) {n m : ℕ} (j : Fin m) (p : ℕ) (hp : p ≤ j.val)
    (i : Fin n) (S : Fin m → Finset (Fin n)) (c : K) :
    leftMulStepLin q j p hp i (Finsupp.single S c) = c • leftMulStep q j p hp i S := by
  simp [leftMulStepLin]

/-- Commuting a `leftMulStepLin` starting at column `c'` past a `leftMulStep` operating strictly
to the right (`c' < p₁`). -/
private theorem leftMulStepLin_comm_of_lt (q : K) {n m : ℕ}
    (a : Fin n) (c' : ℕ) (q1 q2 : Fin m) (hq1 : c' < q1.val)
    (p₁ : ℕ) (hp₁ : p₁ ≤ q2.val) (hp1_gt : c' < p₁)
    (u : Fin n) (U : Finset (Fin n)) (S' : Fin m → Finset (Fin n)) :
    leftMulStepLin q q1 c' (le_of_lt hq1) a
      (leftMulStep q q2 p₁ hp₁ u (Function.update S' ⟨c', lt_trans hq1 q1.isLt⟩ U)) =
    (crossCol q a U).sum fun tl e ↦
      e • leftMulStepLin q q1 (c' + 1) hq1 tl.snd
        (leftMulStep q q2 p₁ hp₁ u (Function.update S' ⟨c', lt_trans hq1 q1.isLt⟩ tl.fst)) := by
  let cFin : Fin m := ⟨c', lt_trans hq1 q1.isLt⟩
  have haux : ∀ (d₁ : ℕ) (p₂ : ℕ) (hp₂ : p₂ ≤ q2.val), q2.val - p₂ = d₁ → cFin.val < p₂ →
      ∀ (u' : Fin n) (S'' : Fin m → Finset (Fin n)),
        leftMulStepLin q q1 c' (le_of_lt hq1) a
          (leftMulStep q q2 p₂ hp₂ u' (Function.update S'' cFin U)) =
        (crossCol q a U).sum fun tl e ↦
          e • leftMulStepLin q q1 (c' + 1) hq1 tl.snd
            (leftMulStep q q2 p₂ hp₂ u' (Function.update S'' cFin tl.fst)) := by
    intro d₁
    induction d₁ with
    | zero =>
      intro p₂ hp₂ hd₂ hp2_gt u' S''
      have hp2q : p₂ = q2.val := by omega
      subst hp2q
      have hne : q2 ≠ cFin := fun h ↦ by
        have := congrArg Fin.val h; dsimp [cFin] at this hp2_gt; omega
      rw [leftMulStep_eq_self, Function.update_of_ne hne]
      simp only [zTuple_eq]
      rw [map_finsuppSum]
      have hrhs : ∀ (tl : Finset (Fin n) × Fin n),
          leftMulStepLin q q1 (c' + 1) hq1 tl.snd
            (leftMulStep q q2 q2.val hp₂ u' (Function.update S'' cFin tl.fst)) =
          (leftInsertCol q u' (S'' q2)).sum fun V e ↦
            e • leftMulStep q q1 (c' + 1) hq1 tl.snd
              (Function.update (Function.update S'' cFin tl.fst) q2 V) := fun tl ↦ by
        rw [leftMulStep_eq_self, Function.update_of_ne hne]
        simp only [zTuple_eq]
        rw [map_finsuppSum]
        refine Finsupp.sum_congr fun V _ ↦ ?_
        rw [map_smul, leftMulStepLin_single, one_smul]
      simp_rw [hrhs, Finsupp.smul_sum]
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun V _ ↦ ?_
      rw [map_smul, leftMulStepLin_single, one_smul, leftMulStep_of_lt q q1 c' hq1,
        Function.update_of_ne hne.symm, Function.update_self, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun tl _ ↦ ?_
      rw [Function.update_comm hne, Function.update_idem]
      exact smul_comm _ _ _
    | succ d₁ ih₁ =>
      intro p₂ hp₂ hd₂ hp2_gt u' S''
      have hp2_lt : p₂ < q2.val := by omega
      let p2Fin : Fin m := ⟨p₂, lt_trans hp2_lt q2.isLt⟩
      have hne : p2Fin ≠ cFin := fun h ↦ by
        have := congrArg Fin.val h; dsimp [p2Fin, cFin] at this hp2_gt; omega
      rw [leftMulStep_of_lt q q2 p₂ hp2_lt, Function.update_of_ne hne, map_finsuppSum]
      have hrhs : ∀ (tl : Finset (Fin n) × Fin n),
          leftMulStepLin q q1 (c' + 1) hq1 tl.snd
            (leftMulStep q q2 p₂ hp₂ u' (Function.update S'' cFin tl.fst)) =
          (crossCol q u' (S'' p2Fin)).sum fun ul e ↦
            e • leftMulStepLin q q1 (c' + 1) hq1 tl.snd
              (leftMulStep q q2 (p₂ + 1) hp2_lt ul.snd
                (Function.update (Function.update S'' cFin tl.fst) p2Fin ul.fst)) := fun tl ↦ by
        rw [leftMulStep_of_lt q q2 p₂ hp2_lt, Function.update_of_ne hne, map_finsuppSum]
        refine Finsupp.sum_congr fun ul _ ↦ ?_; rw [map_smul]
      simp_rw [hrhs, Finsupp.smul_sum]
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun ul _ ↦ ?_
      rw [map_smul, Function.update_comm hne.symm,
        ih₁ (p₂ + 1) hp2_lt (by omega) (by dsimp [cFin] at hp2_gt ⊢; omega) ul.snd
          (Function.update S'' p2Fin ul.fst), Finsupp.smul_sum]
      refine Finsupp.sum_congr fun tl _ ↦ ?_
      rw [Function.update_comm hne]
      exact smul_comm _ _ _
  exact haux (q2.val - p₁) p₁ hp₁ rfl hp1_gt u S'

/-- Expanding two consecutive `leftMulStep` crossings past column `c'` via `crossCol2`. -/
private theorem leftMulStepLin_comp_of_lt (q : K) {n m : ℕ}
    (q1 q2 : Fin m) (c' : ℕ) (hq1 : c' < q1.val) (hq2 : c' < q2.val)
    (a b : Fin n) (S : Fin m → Finset (Fin n)) :
    leftMulStepLin q q1 c' (le_of_lt hq1) a (leftMulStep q q2 c' (le_of_lt hq2) b S) =
      (crossCol2 q a b (S ⟨c', lt_trans hq1 q1.isLt⟩)).sum fun sp e ↦
        e • leftMulStepLin q q1 (c' + 1) hq1 sp.snd.fst
          (leftMulStep q q2 (c' + 1) hq2 sp.snd.snd
            (Function.update S ⟨c', lt_trans hq1 q1.isLt⟩ sp.fst)) := by
  have hcFin_eq : (⟨c', lt_trans hq2 q2.isLt⟩ : Fin m) = ⟨c', lt_trans hq1 q1.isLt⟩ := Fin.ext rfl
  rw [leftMulStep_of_lt q q2 c' hq2 b S, hcFin_eq, map_finsuppSum]
  simp only [crossCol2_eq]
  rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
  refine Finsupp.sum_congr fun tl _ ↦ ?_
  rw [map_smul, leftMulStepLin_comm_of_lt q a c' q1 q2 hq1 (c' + 1) hq2 (by omega) tl.snd tl.fst S,
    finsupp_sum_smul]
  congr 1
  rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
  refine Finsupp.sum_congr fun ui _ ↦ ?_
  rw [finsupp_sum_smul, Finsupp.sum_single_index (by simp), one_smul]

/-- Base case (`p = j.val`) of same-column quadratic annihilation for `leftMulStepLin`. -/
private theorem leftMulStepLin_same_col_ker_base (q : K) (hq0 : q ≠ 0) {n m : ℕ} (j : Fin m)
    (y' : (Fin n × Fin n) →₀ K) (hy' : sigmaBZ q y' = (-q⁻¹) • y') :
    y'.sum (fun ab c ↦
      c • (leftMulStepLin q j j.val le_rfl ab.fst ∘ₗ leftMulStepLin q j j.val le_rfl ab.snd)) =
      0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [linearMap_finsuppSum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply, leftMulStepLin_single, one_smul, LinearMap.zero_apply]
  let emb : (Finset (Fin n) →₀ K) →ₗ[K] QExtNM K n m :=
    Finsupp.lsum K fun U ↦ LinearMap.toSpanSingleton K _ (zTuple (Function.update S j U))
  have hcomp : ∀ a b : Fin n,
      leftMulStepLin q j j.val le_rfl a (leftMulStep q j j.val le_rfl b S) =
        emb (leftInsertColLin q a (leftInsertColLin q b (Finsupp.single (S j) (1 : K)))) := by
    intro a b
    rw [leftMulStep_eq_self]
    simp only [zTuple_eq]
    rw [map_finsuppSum]
    simp only [map_smul, leftMulStepLin_single, one_smul, leftMulStep_eq_self,
      Function.update_self, Function.update_idem, leftInsertColLin_single]
    rw [leftInsertColLin_eq, finsupp_lsum_toSpan (f := leftInsertCol q b (S j)), map_finsuppSum]
    refine Finsupp.sum_congr fun U _ ↦ ?_
    rw [map_smul, finsupp_lsum_toSpan]
  have hsum_eq : (y'.sum fun ab c ↦ c • leftMulStepLin q j j.val le_rfl ab.fst
      (leftMulStep q j j.val le_rfl ab.snd S)) =
      emb (y'.sum fun ab c ↦ c • leftInsertColLin q ab.fst
        (leftInsertColLin q ab.snd (Finsupp.single (S j) (1 : K)))) := by
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun ab _ ↦ ?_
    rw [map_smul, hcomp]
  rw [hsum_eq, leftInsertCol2_of_sigma q hq0 y' hy', map_zero]

/-- Slicing `∑ (a, b), y(a, b) • crossCol2 q a b U₀` by the resulting column `U` preserves the
`(-q⁻¹)`-eigenspace of `sigmaBZ q`. -/
private theorem crossCol2_slice_eig (q : K) (hq0 : q ≠ 0) {n : ℕ}
    (U₀ : Finset (Fin n)) (y' : (Fin n × Fin n) →₀ K) (hy' : sigmaBZ q y' = (-q⁻¹) • y')
    (U : Finset (Fin n)) :
    let W : (Finset (Fin n) × (Fin n × Fin n)) →₀ K :=
      y'.sum fun ab c ↦ c • crossCol2 q ab.fst ab.snd U₀
    sigmaBZ q (W.sum fun sp c ↦ if sp.fst = U then Finsupp.single sp.snd c else 0) =
      (-q⁻¹) • (W.sum fun sp c ↦ if sp.fst = U then Finsupp.single sp.snd c else 0) := by
  intro W
  let Ψ : ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) →ₗ[K]
      ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) :=
    Finsupp.lsum K fun sp ↦ LinearMap.toSpanSingleton K _ <|
      (sigmaBZPair q sp.snd.fst sp.snd.snd).sum fun ab d ↦
        d • Finsupp.single (sp.fst, ab) (1 : K)
  have hΨW : Ψ W = (-q⁻¹) • W := by
    simp only [W, map_finsuppSum, map_smul]
    have h1 : ∀ ab : Fin n × Fin n,
        Ψ (crossCol2 q ab.fst ab.snd U₀) =
          (sigmaBZPair q ab.fst ab.snd).sum fun uv d ↦ d • crossCol2 q uv.fst uv.snd U₀ :=
      fun ab ↦ by rw [crossCol_ybe q hq0 ab.fst ab.snd U₀]; exact finsupp_lsum_toSpan _ _
    simp_rw [h1]
    let C2 : ((Fin n × Fin n) →₀ K) →ₗ[K] ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) :=
      Finsupp.lsum K fun ab ↦ LinearMap.toSpanSingleton K _ (crossCol2 q ab.fst ab.snd U₀)
    have hLHS : (y'.sum fun ab c ↦ c • (sigmaBZPair q ab.fst ab.snd).sum fun uv d ↦
        d • crossCol2 q uv.fst uv.snd U₀) = C2 (sigmaBZ q y') := by
      rw [sigmaBZ_eq, finsupp_lsum_toSpan (f := y'), map_finsuppSum]
      refine Finsupp.sum_congr fun ab _ ↦ ?_
      rw [map_smul, finsupp_lsum_toSpan]
    rw [hLHS, hy', map_smul, finsupp_lsum_toSpan]
  let proj : ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) →ₗ[K] ((Fin n × Fin n) →₀ K) :=
    Finsupp.lsum K fun sp ↦ LinearMap.toSpanSingleton K _ <|
      if sp.fst = U then Finsupp.single sp.snd (1 : K) else 0
  have hsU : (W.sum fun sp c ↦ if sp.fst = U then Finsupp.single sp.snd c else 0) = proj W := by
    rw [finsupp_lsum_toSpan]
    refine Finsupp.sum_congr fun sp _ ↦ ?_
    split_ifs <;> simp [Finsupp.smul_single]
  have hcomm : sigmaBZ q ∘ₗ proj = proj ∘ₗ Ψ := by
    ext ⟨V, a, b⟩ p
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, proj, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul]
    by_cases hV : V = U
    · subst hV
      simp only [↓reduceIte, sigmaBZ_single, one_smul, Ψ, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply]
      rw [map_finsuppSum]
      simp [Finsupp.lsum_single, Finsupp.smul_single]
    · simp only [hV, ↓reduceIte, map_zero, Ψ, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul]
      rw [map_finsuppSum]
      simp [hV]
  rw [hsU]
  have h1 := LinearMap.congr_fun hcomm W
  simp only [LinearMap.comp_apply] at h1
  rw [h1, hΨW, map_smul]

/-- Inductive step (`p' < j.val`) of same-column quadratic annihilation for `leftMulStepLin`. -/
private theorem leftMulStepLin_same_col_ker_step (q : K) (hq0 : q ≠ 0) {n m : ℕ} (j : Fin m)
    (p' : ℕ) (hp_lt : p' < j.val)
    (ih : ∀ y' : (Fin n × Fin n) →₀ K, sigmaBZ q y' = (-q⁻¹) • y' →
      y'.sum (fun ab c ↦ c • (leftMulStepLin q j (p' + 1) hp_lt ab.fst ∘ₗ
        leftMulStepLin q j (p' + 1) hp_lt ab.snd)) = 0)
    (y' : (Fin n × Fin n) →₀ K) (hy' : sigmaBZ q y' = (-q⁻¹) • y') :
    y'.sum (fun ab c ↦ c • (leftMulStepLin q j p' (le_of_lt hp_lt) ab.fst ∘ₗ
      leftMulStepLin q j p' (le_of_lt hp_lt) ab.snd)) = 0 := by
  let pFin : Fin m := ⟨p', lt_trans hp_lt j.isLt⟩
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [linearMap_finsuppSum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Finsupp.lsingle_apply, leftMulStepLin_single, one_smul, LinearMap.zero_apply]
  simp_rw [leftMulStepLin_comp_of_lt q j j p' hp_lt hp_lt]
  let W : (Finset (Fin n) × (Fin n × Fin n)) →₀ K :=
    y'.sum fun ab c ↦ c • crossCol2 q ab.fst ab.snd (S pFin)
  let slice : Finset (Fin n) → (Fin n × Fin n) →₀ K := fun U ↦
    W.sum fun sp c ↦ if sp.fst = U then Finsupp.single sp.snd c else 0
  let eval : ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) →ₗ[K] QExtNM K n m :=
    Finsupp.lsum K fun sp ↦ LinearMap.toSpanSingleton K _ <|
      leftMulStepLin q j (p' + 1) hp_lt sp.snd.fst
        (leftMulStep q j (p' + 1) hp_lt sp.snd.snd (Function.update S pFin sp.fst))
  have hLHS_eval : (y'.sum fun ab c ↦ c • (crossCol2 q ab.fst ab.snd (S pFin)).sum fun sp d ↦
      d • leftMulStepLin q j (p' + 1) hp_lt sp.snd.fst
        (leftMulStep q j (p' + 1) hp_lt sp.snd.snd (Function.update S pFin sp.fst))) =
      eval W := by
    simp only [W, map_finsuppSum, map_smul]
    refine Finsupp.sum_congr fun ab _ ↦ ?_
    exact congrArg (fun v ↦ y' ab • v) (finsupp_lsum_toSpan _ _).symm
  have heval_decomp : eval W = ∑ U : Finset (Fin n),
      ((slice U).sum fun ab c ↦ c • (leftMulStepLin q j (p' + 1) hp_lt ab.fst ∘ₗ
        leftMulStepLin q j (p' + 1) hp_lt ab.snd)) (zTuple (Function.update S pFin U)) := by
    rw [finsupp_lsum_toSpan]
    have h1 : ∀ U : Finset (Fin n),
        ((slice U).sum fun ab c ↦ c • (leftMulStepLin q j (p' + 1) hp_lt ab.fst ∘ₗ
          leftMulStepLin q j (p' + 1) hp_lt ab.snd)) (zTuple (Function.update S pFin U)) =
        W.sum fun sp c ↦ if sp.fst = U then
          c • leftMulStepLin q j (p' + 1) hp_lt sp.snd.fst
            (leftMulStep q j (p' + 1) hp_lt sp.snd.snd (Function.update S pFin sp.fst))
        else 0 := fun U ↦ by
      simp only [linearMap_finsuppSum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        zTuple_eq, leftMulStepLin_single, one_smul, slice]
      rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
      refine Finsupp.sum_congr fun sp _ ↦ ?_
      split_ifs with hsp
      · subst hsp; simp
      · simp
    simp_rw [h1]
    simp only [Finsupp.sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sp _ ↦ ?_
    simp
  rw [hLHS_eval, heval_decomp]
  refine Finset.sum_eq_zero fun U _ ↦ ?_
  rw [ih (slice U) (crossCol2_slice_eig q hq0 (S pFin) y' hy' U), LinearMap.zero_apply]

/-- Same-column quadratic annihilation for `leftMulStepLin`: any `y` with `sigmaBZ q y = (-q⁻¹) • y`
annihilates `∑ (a, b), y(a,b) • L_{a, j}^{(p)} ∘ L_{b, j}^{(p)}`. -/
theorem leftMulStepLin_same_col_ker (q : K) (hq0 : q ≠ 0) {n m : ℕ} (j : Fin m)
    (p : ℕ) (hp : p ≤ j.val) (y : (Fin n × Fin n) →₀ K) (hy : sigmaBZ q y = (-q⁻¹) • y) :
    y.sum (fun ab c ↦
      c • (leftMulStepLin q j p hp ab.fst ∘ₗ leftMulStepLin q j p hp ab.snd)) = 0 := by
  have hrec : ∀ (d : ℕ) (p' : ℕ) (hp' : p' ≤ j.val), j.val - p' = d →
      ∀ (y' : (Fin n × Fin n) →₀ K), sigmaBZ q y' = (-q⁻¹) • y' →
        y'.sum (fun ab c ↦ c • (leftMulStepLin q j p' hp' ab.fst ∘ₗ
          leftMulStepLin q j p' hp' ab.snd)) = 0 := by
    intro d
    induction d with
    | zero =>
      intro p' hp' hd y' hy'
      have hpj : p' = j.val := by omega
      subst hpj
      exact leftMulStepLin_same_col_ker_base q hq0 j y' hy'
    | succ d ih =>
      intro p' hp' hd y' hy'
      have hp_lt : p' < j.val := by omega
      exact leftMulStepLin_same_col_ker_step q hq0 j p' hp_lt
        (fun y'' hy'' ↦ ih (p' + 1) hp_lt (by omega) y'' hy'') y' hy'
  exact hrec (j.val - p) p hp rfl y hy

/-- Commuting a column-`p` insertion `leftMulStepLin q p p.val` past a `leftMulStep` operating
strictly to the right (`p.val < p₁`). -/
private theorem leftMulStepLin_comm_ins (q : K) {n m : ℕ} {p j : Fin m} (hpj : p < j)
    (a : Fin n) (p₁ : ℕ) (hp₁ : p₁ ≤ j.val) (hp1_gt : p.val < p₁)
    (u : Fin n) (U : Finset (Fin n)) (S' : Fin m → Finset (Fin n)) :
    leftMulStepLin q p p.val le_rfl a (leftMulStep q j p₁ hp₁ u (Function.update S' p U)) =
      (leftInsertCol q a U).sum fun V e ↦
        e • leftMulStep q j p₁ hp₁ u (Function.update S' p V) := by
  have haux : ∀ (d₁ : ℕ) (p₂ : ℕ) (hp₂ : p₂ ≤ j.val), j.val - p₂ = d₁ → p.val < p₂ →
      ∀ (u' : Fin n) (S'' : Fin m → Finset (Fin n)),
        leftMulStepLin q p p.val le_rfl a
          (leftMulStep q j p₂ hp₂ u' (Function.update S'' p U)) =
        (leftInsertCol q a U).sum fun V e ↦
          e • leftMulStep q j p₂ hp₂ u' (Function.update S'' p V) := by
    intro d₁
    induction d₁ with
    | zero =>
      intro p₂ hp₂ hd₂ hp2_gt u' S''
      have hp2j : p₂ = j.val := by omega
      subst hp2j
      have hne : j ≠ p := ne_of_gt hpj
      rw [leftMulStep_eq_self, Function.update_of_ne hne]
      simp only [zTuple_eq]
      rw [map_finsuppSum]
      have hrhs : ∀ (V : Finset (Fin n)),
          leftMulStep q j j.val hp₂ u' (Function.update S'' p V) =
          (leftInsertCol q u' (S'' j)).sum fun W f ↦
            f • zTuple (Function.update (Function.update S'' p V) j W) := fun V ↦ by
        rw [leftMulStep_eq_self, Function.update_of_ne hne]
      simp_rw [hrhs, Finsupp.smul_sum]
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun W _ ↦ ?_
      rw [map_smul, leftMulStepLin_single, one_smul, leftMulStep_eq_self,
        Function.update_of_ne hne.symm, Function.update_self, Finsupp.smul_sum]
      refine Finsupp.sum_congr fun V _ ↦ ?_
      rw [Function.update_comm hne, Function.update_idem]
      exact smul_comm _ _ _
    | succ d₁ ih₁ =>
      intro p₂ hp₂ hd₂ hp2_gt u' S''
      have hp2_lt : p₂ < j.val := by omega
      let p2Fin : Fin m := ⟨p₂, lt_trans hp2_lt j.isLt⟩
      have hne : p2Fin ≠ p := fun h ↦ by
        have := congrArg Fin.val h; dsimp [p2Fin] at this; omega
      rw [leftMulStep_of_lt q j p₂ hp2_lt, Function.update_of_ne hne, map_finsuppSum]
      have hrhs : ∀ (V : Finset (Fin n)),
          leftMulStep q j p₂ hp₂ u' (Function.update S'' p V) =
          (crossCol q u' (S'' p2Fin)).sum fun ul f ↦
            f • leftMulStep q j (p₂ + 1) hp2_lt ul.snd
              (Function.update (Function.update S'' p V) p2Fin ul.fst) := fun V ↦ by
        rw [leftMulStep_of_lt q j p₂ hp2_lt, Function.update_of_ne hne]
      simp_rw [hrhs, Finsupp.smul_sum]
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun ul _ ↦ ?_
      rw [map_smul, Function.update_comm hne.symm,
        ih₁ (p₂ + 1) hp2_lt (by omega) (by omega) ul.snd (Function.update S'' p2Fin ul.fst),
        Finsupp.smul_sum]
      refine Finsupp.sum_congr fun V _ ↦ ?_
      rw [Function.update_comm hne]
      exact smul_comm _ _ _
  exact haux (j.val - p₁) p₁ hp₁ rfl hp1_gt u S'

/-- Base case (`c = p.val`) of cross-column commutation for `leftMulStepLin`. -/
private theorem leftMulStepLin_cross_col_base (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    {p j : Fin m} (hpj : p < j) (i' l' : Fin n) :
    leftMulStepLin q j p.val (le_of_lt hpj) i' ∘ₗ leftMulStepLin q p p.val le_rfl l' =
      (sigmaBZPair q i' l').sum fun ab e ↦
        e • (leftMulStepLin q p p.val le_rfl ab.fst ∘ₗ
          leftMulStepLin q j p.val (le_of_lt hpj) ab.snd) := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, leftMulStepLin_single, one_smul,
    linearMap_finsuppSum_apply, LinearMap.smul_apply]
  rw [leftMulStep_eq_self]
  simp only [zTuple_eq]
  rw [map_finsuppSum]
  have hstepL : ∀ U,
      leftMulStepLin q j p.val (le_of_lt hpj) i'
        (Finsupp.single (Function.update S p U) (1 : K)) =
      (crossCol q i' U).sum fun tl d ↦
        d • leftMulStep q j (p.val + 1) hpj tl.snd (Function.update S p tl.fst) := fun U ↦ by
    rw [leftMulStepLin_single, one_smul, leftMulStep_of_lt q j p.val hpj]
    have hp_eq : (⟨p.val, lt_trans hpj j.isLt⟩ : Fin m) = p := Fin.ext rfl
    rw [hp_eq, Function.update_self]
    refine Finsupp.sum_congr fun tl _ ↦ ?_
    rw [Function.update_idem]
  simp_rw [map_smul, hstepL]
  let L : ((Finset (Fin n) × Fin n) →₀ K) →ₗ[K] QExtNM K n m :=
    Finsupp.lsum K fun tl ↦ LinearMap.toSpanSingleton K _ <|
      leftMulStep q j (p.val + 1) hpj tl.snd (Function.update S p tl.fst)
  have hL1 : ((leftInsertCol q l' (S p)).sum fun U c ↦
      c • (crossCol q i' U).sum fun tl d ↦
        d • leftMulStep q j (p.val + 1) hpj tl.snd (Function.update S p tl.fst)) =
      L ((leftInsertCol q l' (S p)).sum fun U c ↦ c • crossCol q i' U) := by
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun U _ ↦ ?_
    rw [map_smul]
    exact congrArg (fun v ↦ (leftInsertCol q l' (S p)) U • v) (finsupp_lsum_toSpan _ _).symm
  rw [hL1, crossCol_leftInsertCol q hq0 i' l' (S p), stepInsCross_eq, map_finsuppSum]
  refine Finsupp.sum_congr fun ab _ ↦ ?_
  rw [map_smul]; congr 1
  rw [leftMulStep_of_lt q j p.val hpj]
  have hp_eq : (⟨p.val, lt_trans hpj j.isLt⟩ : Fin m) = p := Fin.ext rfl
  rw [hp_eq, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun tl _ ↦ ?_
  rw [map_smul, map_smul,
    leftMulStepLin_comm_ins q hpj ab.fst (p.val + 1) hpj (by omega) tl.snd tl.fst S,
    map_finsuppSum]
  congr 1
  refine Finsupp.sum_congr fun V _ ↦ ?_
  simp [L]

/-- Inductive step (`c' < p.val`) of cross-column commutation for `leftMulStepLin`. -/
private theorem leftMulStepLin_cross_col_step (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    {p j : Fin m} (hpj : p < j) (c' : ℕ) (hc_lt : c' < p.val)
    (ih : ∀ a b : Fin n,
      leftMulStepLin q j (c' + 1) (lt_trans hc_lt hpj) a ∘ₗ
          leftMulStepLin q p (c' + 1) hc_lt b =
        (sigmaBZPair q a b).sum fun ab e ↦
          e • (leftMulStepLin q p (c' + 1) hc_lt ab.fst ∘ₗ
            leftMulStepLin q j (c' + 1) (lt_trans hc_lt hpj) ab.snd))
    (i' l' : Fin n) :
    leftMulStepLin q j c' (le_of_lt (lt_trans hc_lt hpj)) i' ∘ₗ
        leftMulStepLin q p c' (le_of_lt hc_lt) l' =
      (sigmaBZPair q i' l').sum fun ab e ↦
        e • (leftMulStepLin q p c' (le_of_lt hc_lt) ab.fst ∘ₗ
          leftMulStepLin q j c' (le_of_lt (lt_trans hc_lt hpj)) ab.snd) := by
  have hcj_lt : c' < j.val := lt_trans hc_lt hpj
  let cFin : Fin m := ⟨c', lt_trans hc_lt p.isLt⟩
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, leftMulStepLin_single, one_smul,
    linearMap_finsuppSum_apply, LinearMap.smul_apply]
  rw [leftMulStepLin_comp_of_lt q j p c' hcj_lt hc_lt i' l' S]
  simp_rw [leftMulStepLin_comp_of_lt q p j c' hc_lt hcj_lt]
  let R : ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) →ₗ[K] QExtNM K n m :=
    Finsupp.lsum K fun sp ↦ LinearMap.toSpanSingleton K _ <|
      leftMulStepLin q p (c' + 1) hc_lt sp.snd.fst
        (leftMulStep q j (c' + 1) hcj_lt sp.snd.snd (Function.update S cFin sp.fst))
  have hR_rhs : ((sigmaBZPair q i' l').sum fun ab e ↦
      e • (crossCol2 q ab.fst ab.snd (S cFin)).sum fun sp f ↦
        f • leftMulStepLin q p (c' + 1) hc_lt sp.snd.fst
          (leftMulStep q j (c' + 1) hcj_lt sp.snd.snd (Function.update S cFin sp.fst))) =
      R ((sigmaBZPair q i' l').sum fun ab e ↦ e • crossCol2 q ab.fst ab.snd (S cFin)) := by
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun ab _ ↦ ?_
    rw [map_smul]
    exact congrArg (fun v ↦ (sigmaBZPair q i' l') ab • v) (finsupp_lsum_toSpan _ _).symm
  rw [hR_rhs, crossCol_ybe q hq0 i' l' (S cFin), map_finsuppSum]
  refine Finsupp.sum_congr fun sp _ ↦ ?_
  rw [map_smul, map_finsuppSum]; congr 1
  have hih_ap := LinearMap.congr_fun (ih sp.snd.fst sp.snd.snd)
    (zTuple (Function.update S cFin sp.fst))
  simp only [LinearMap.comp_apply, zTuple_eq, leftMulStepLin_single, one_smul,
    linearMap_finsuppSum_apply, LinearMap.smul_apply] at hih_ap
  rw [hih_ap]
  refine Finsupp.sum_congr fun ab _ ↦ ?_
  simp [R]

/-- Cross-column commutation for `leftMulStepLin`: for `p < j` and any starting column `c ≤ p`,
`L_{i, j}^{(c)} ∘ L_{l, p}^{(c)} = ∑ (a, b), σ(i, l)_{a, b} • L_{a, p}^{(c)} ∘ L_{b, j}^{(c)}`. -/
theorem leftMulStepLin_cross_col (q : K) (hq0 : q ≠ 0) {n m : ℕ} {p j : Fin m} (hpj : p < j)
    (c : ℕ) (hc : c ≤ p.val) (i l : Fin n) :
    leftMulStepLin q j c (le_trans hc (le_of_lt hpj)) i ∘ₗ leftMulStepLin q p c hc l =
      (sigmaBZPair q i l).sum fun ab d ↦
        d • (leftMulStepLin q p c hc ab.fst ∘ₗ
          leftMulStepLin q j c (le_trans hc (le_of_lt hpj)) ab.snd) := by
  have hrec : ∀ (d : ℕ) (c' : ℕ) (hc' : c' ≤ p.val), p.val - c' = d →
      ∀ (i' l' : Fin n),
        leftMulStepLin q j c' (le_trans hc' (le_of_lt hpj)) i' ∘ₗ leftMulStepLin q p c' hc' l' =
          (sigmaBZPair q i' l').sum fun ab e ↦
            e • (leftMulStepLin q p c' hc' ab.fst ∘ₗ
              leftMulStepLin q j c' (le_trans hc' (le_of_lt hpj)) ab.snd) := by
    intro d
    induction d with
    | zero =>
      intro c' hc' hd i' l'
      have hcp : c' = p.val := by omega
      subst hcp
      exact leftMulStepLin_cross_col_base q hq0 hpj i' l'
    | succ d ih =>
      intro c' hc' hd i' l'
      have hc_lt : c' < p.val := by omega
      exact leftMulStepLin_cross_col_step q hq0 hpj c' hc_lt
        (fun a b ↦ ih (c' + 1) hc_lt (by omega) a b) i' l'
  exact hrec (p.val - c) c hc rfl i l

/-- Left multiplication representation `BZExtAlg K q n m →ₐ[K] Module.End K (QExtNM K n m)`. -/
def bzLeftAction (q : K) (hq0 : q ≠ 0) (n m : ℕ) :
    BZExtAlg K q n m →ₐ[K] Module.End K (QExtNM K n m) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun p : Fin n × Fin m ↦
      leftMulStepLin q p.snd 0 (Nat.zero_le _) p.fst, by
    intro a b hr
    cases hr with
    | sq_zero i j =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
      have hy : sigmaBZ q (Finsupp.single (i, i) (1 : K)) =
          (-q⁻¹) • Finsupp.single (i, i) (1 : K) := by
        simp [sigmaBZPair_eq]
      have h0 := leftMulStepLin_same_col_ker q hq0 j 0 (Nat.zero_le _) _ hy
      simpa [Module.End.mul_eq_comp] using h0
    | @same_col i l hil j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      have hy : sigmaBZ q (Finsupp.single (i, l) (1 : K) + q • Finsupp.single (l, i) (1 : K)) =
          (-q⁻¹) • (Finsupp.single (i, l) (1 : K) + q • Finsupp.single (l, i) (1 : K)) := by
        simp only [map_add, map_smul, sigmaBZ_single, one_smul, sigmaBZPair_lt q hil,
          sigmaBZPair_gt q hil]
        ext p
        simp only [Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply,
          Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hq0]; ring
      have h0 := leftMulStepLin_same_col_ker q hq0 j 0 (Nat.zero_le _) _ hy
      rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
        Finsupp.sum_single_index (by simp), finsupp_sum_smul,
        Finsupp.sum_single_index (by simp), one_smul, one_smul] at h0
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, neg_smul]
      exact eq_neg_of_add_eq_zero_left h0
    | @same_row i j p hjp =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, Module.End.mul_eq_comp]
      have h := leftMulStepLin_cross_col q hq0 hjp 0 (Nat.zero_le _) i i
      rw [sigmaBZPair_eq, finsupp_sum_smul, Finsupp.sum_single_index (by simp), one_smul] at h
      calc leftMulStepLin q j 0 (Nat.zero_le _) i ∘ₗ leftMulStepLin q p 0 (Nat.zero_le _) i
          = (-q) • ((-q⁻¹) • (leftMulStepLin q j 0 (Nat.zero_le _) i ∘ₗ
              leftMulStepLin q p 0 (Nat.zero_le _) i)) := by
            rw [smul_smul]; simp [hq0]
        _ = (-q) • (leftMulStepLin q p 0 (Nat.zero_le _) i ∘ₗ
              leftMulStepLin q j 0 (Nat.zero_le _) i) := by rw [← h]
    | @lt_lt i l j p hil hjp =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, Module.End.mul_eq_comp]
      have h := leftMulStepLin_cross_col q hq0 hjp 0 (Nat.zero_le _) l i
      rw [sigmaBZPair_gt q hil, Finsupp.sum_neg_index (by simp),
        Finsupp.sum_single_index (by simp)] at h
      simp only [neg_smul, one_smul] at h
      rw [h, neg_neg]
    | @lt_gt i l j p hil hjp =>
      simp only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
        Module.End.mul_eq_comp]
      have h := leftMulStepLin_cross_col q hq0 hjp 0 (Nat.zero_le _) i l
      rw [sigmaBZPair_lt q hil,
        Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
        Finsupp.sum_neg_index (by simp), Finsupp.sum_single_index (by simp),
        finsupp_sum_smul, Finsupp.sum_single_index (by simp)] at h
      simpa only [neg_smul, one_smul] using h⟩

@[simp] theorem bzLeftAction_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin n) (j : Fin m) :
    bzLeftAction q hq0 n m (bzGen q i j) = leftMulStepLin q j 0 (Nat.zero_le _) i := by
  simp [bzLeftAction, bzGen_eq]

/-- Evaluation of `bzLeftAction` on the vacuum vector `zTuple (fun _ ↦ ∅)`. -/
def bzToQExtNM (q : K) (hq0 : q ≠ 0) (n m : ℕ) : BZExtAlg K q n m →ₗ[K] QExtNM K n m where
  toFun x := bzLeftAction q hq0 n m x (zTuple fun _ ↦ ∅)
  map_add' x y := by simp
  map_smul' c x := by simp

theorem bzLeftAction_bzCol_empty_prefix (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    (j : Fin m) (S : Finset (Fin n)) (T : Fin m → Finset (Fin n))
    (hpref : ∀ c : Fin m, c ≤ j → T c = ∅) :
    bzLeftAction q hq0 n m (bzCol q S j) (zTuple T) = zTuple (Function.update T j S) := by
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE
      have hupd : Function.update T j ∅ = T := by
        ext c; by_cases hcj : c = j
        · subst hcj; simp [hpref c le_rfl]
        · simp [Function.update_of_ne hcj]
      simp [hupd]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      rw [hS_eq, bzCol_insert_max q hmax j, map_mul, mul_apply_eq_comp,
        ih S'.card hcard' S' rfl, bzLeftAction_bzGen, zTuple_eq, leftMulStepLin_single, one_smul]
      have hcross_empty : ∀ (p : ℕ) (hp : p ≤ j.val),
          leftMulStep q j p hp a (Function.update T j S') =
            zTuple (Function.update T j (insert a S')) := by
        intro p hp
        have hrec : ∀ (d : ℕ) (p' : ℕ) (hp' : p' ≤ j.val), j.val - p' = d →
            leftMulStep q j p' hp' a (Function.update T j S') =
              zTuple (Function.update T j (insert a S')) := by
          intro d
          induction d with
          | zero =>
            intro p' hp' hd
            have hpj : p' = j.val := by omega
            subst hpj
            rw [leftMulStep_eq_self, Function.update_self]
            have hanot : a ∉ S' := Finset.notMem_erase a S
            have hfilt : S'.filter (a < ·) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hmax x hx))
            simp [leftInsertCol_eq, hanot, hfilt, Function.update_idem]
          | succ d ihd =>
            intro p' hp' hd
            have hp_lt : p' < j.val := by omega
            let pFin : Fin m := ⟨p', lt_trans hp_lt j.isLt⟩
            have hne_pj : pFin ≠ j := fun h ↦ by
              have := congrArg Fin.val h; dsimp [pFin] at this; omega
            have hempty : Function.update T j S' pFin = ∅ := by
              rw [Function.update_of_ne hne_pj]
              exact hpref pFin (le_of_lt (Fin.mk_lt_mk.mpr hp_lt))
            rw [leftMulStep_of_lt q j p' hp_lt, hempty]
            simp only [crossCol_eq, Finset.notMem_empty, ↓reduceIte, Finset.card_empty, pow_zero,
              mul_one, Finset.filter_empty, Finset.sum_empty, add_zero, Finsupp.sum_single_index,
              zero_smul, one_smul]
            have hupd : Function.update (Function.update T j S') pFin ∅ =
                Function.update T j S' := by
              ext c; by_cases hcp : c = pFin
              · subst hcp; simp [hempty]
              · simp [Function.update_of_ne hcp]
            rw [hupd]
            exact ihd (p' + 1) hp_lt (by omega)
        exact hrec (j.val - p) p hp rfl
      exact hcross_empty 0 (Nat.zero_le _)

@[simp] theorem bzToQExtNM_bzTuple (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    (S : Fin m → Finset (Fin n)) :
    bzToQExtNM q hq0 n m (bzTuple q S) = zTuple S := by
  have hdrop : ∀ (d : ℕ) (p : ℕ), m - p = d →
      bzLeftAction q hq0 n m
        ((((List.finRange m).drop p).map fun c ↦ bzCol q (S c) c).prod)
        (zTuple fun _ ↦ ∅) =
      zTuple (fun c : Fin m ↦ if p ≤ c.val then S c else ∅) := by
    intro d
    induction d with
    | zero =>
      intro p hd
      have hpm : m ≤ p := by omega
      have hdrop_nil : (List.finRange m).drop p = [] :=
        List.drop_eq_nil_of_le (by simp [hpm])
      have hfun : (fun c : Fin m ↦ if p ≤ c.val then S c else ∅) = (fun _ ↦ ∅) := by
        funext c
        have hnot : ¬ p ≤ c.val := by omega
        simp [hnot]
      simp [hdrop_nil, hfun]
    | succ d ih =>
      intro p hd
      have hplt : p < m := by omega
      let pFin : Fin m := ⟨p, hplt⟩
      have hdrop_cons : (List.finRange m).drop p = pFin :: (List.finRange m).drop (p + 1) := by
        have hlen : p < (List.finRange m).length := by simp [hplt]
        rw [← List.cons_getElem_drop_succ (h := hlen)]
        simp [pFin]
      rw [hdrop_cons, List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp,
        ih (p + 1) (by omega), bzLeftAction_bzCol_empty_prefix q hq0 pFin (S pFin)]
      · congr 1; ext c
        by_cases hcp : c = pFin
        · subst hcp; simp [pFin]
        · rw [Function.update_of_ne hcp]
          have hval : c.val ≠ p := fun h ↦ hcp (Fin.ext h)
          by_cases hle : p ≤ c.val
          · have hle1 : p + 1 ≤ c.val := by omega
            simp [hle, hle1]
          · have hle1 : ¬ p + 1 ≤ c.val := by omega
            simp [hle, hle1]
      · intro c hcle
        have : ¬ p + 1 ≤ c.val := by have : c.val ≤ p := hcle; omega
        simp [this]
  have h0 := hdrop m 0 (by omega)
  simpa [bzToQExtNM, bzTuple_eq] using h0

/-- Exact `K`-linear equivalence `BZExtAlg K q n m ≃ₗ[K] QExtNM K n m` sending `bzTuple q S` to
`zTuple S`, establishing Berenstein–Zwicknagl flatness (Theorem 4.2.2(1)) for all $q \ne 0$. -/
def bzExtAlgEquiv (q : K) (hq0 : q ≠ 0) (n m : ℕ) :
    BZExtAlg K q n m ≃ₗ[K] QExtNM K n m :=
  LinearEquiv.ofLinearMap (bzToQExtNM q hq0 n m)
    (Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ (bzTuple q S))
    (by
      ext S T
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, bzToQExtNM_bzTuple,
        zTuple_eq])
    (by
      have hspan := span_bzTuple_eq_top (K := K) q hq0 n m
      ext x
      have hx : x ∈ Submodule.span K (Set.range (bzTuple (K := K) (n := n) (m := m) q)) := by
        rw [hspan]; trivial
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        simp only [map_add, LinearMap.comp_apply, LinearMap.id_apply] at ha hb ⊢
        rw [ha, hb]) (fun c a _ ha ↦ by
        simp only [map_smul, LinearMap.comp_apply, LinearMap.id_apply] at ha ⊢
        rw [ha]) hx
      rintro _ ⟨S, rfl⟩
      simp [zTuple_eq])

@[simp] theorem bzExtAlgEquiv_bzTuple (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    (S : Fin m → Finset (Fin n)) :
    bzExtAlgEquiv q hq0 n m (bzTuple q S) = zTuple S :=
  bzToQExtNM_bzTuple q hq0 S

@[simp] theorem bzExtAlgEquiv_symm_zTuple (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    (S : Fin m → Finset (Fin n)) :
    (bzExtAlgEquiv q hq0 n m).symm (zTuple S) = bzTuple q S := by
  simp [bzExtAlgEquiv, zTuple_eq]

theorem bzExtAlgEquiv_mul_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    (i : Fin n) (j : Fin m) (x : BZExtAlg K q n m) :
    bzExtAlgEquiv q hq0 n m (bzGen q i j * x) =
      leftMulStepLin q j 0 (Nat.zero_le _) i (bzExtAlgEquiv q hq0 n m x) := by
  simp only [bzExtAlgEquiv, LinearEquiv.coe_ofLinearMap, bzToQExtNM, LinearMap.coe_mk,
    AddHom.coe_mk, map_mul, bzLeftAction_bzGen, Module.End.mul_eq_comp, LinearMap.comp_apply]

/-- Flatness of the full Berenstein–Zwicknagl algebra: $\dim_K \bigwedge_q^\bullet(\mathbb{C}_q^n
\otimes \mathbb{C}_q^m) = 2^{mn}$ for every $q \ne 0$ (including $q = 1$). -/
theorem finrank_bzExtAlg (q : K) (hq0 : q ≠ 0) (n m : ℕ) :
    Module.finrank K (BZExtAlg K q n m) = 2 ^ (m * n) := by
  rw [(bzExtAlgEquiv q hq0 n m).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Homogeneous degree-$K_{\deg}$ subspace of `BZExtAlg K q n m`. -/
def BZExtAlgDeg (q : K) (n m K_deg : ℕ) : Submodule K (BZExtAlg K q n m) :=
  Submodule.span K (Set.range fun S : {S : Fin m → Finset (Fin n) //
    (∑ j : Fin m, (S j).card) = K_deg} ↦ bzTuple q S.val)

theorem bzExtAlgDeg_eq (q : K) (n m K_deg : ℕ) :
    BZExtAlgDeg (K := K) q n m K_deg =
      Submodule.span K (Set.range fun S : {S : Fin m → Finset (Fin n) //
        (∑ j : Fin m, (S j).card) = K_deg} ↦ bzTuple q S.val) := by rfl

/-- Theorem 4.2.2(1) (`th:qSkewHowe` part 1, flatness in every degree $K_{\deg}$):
$\dim_K \bigwedge_q^{K_{\deg}}(\mathbb{C}_q^n \otimes \mathbb{C}_q^m) = \binom{mn}{K_{\deg}}$
for every $q \ne 0$ (in particular matching the $q = 1$ classical exterior algebra). -/
def bzExtAlgDegEquiv (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ) :
    BZExtAlgDeg (K := K) q n m K_deg ≃ₗ[K] QExtNMDeg K n m K_deg :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ (bzExtAlgEquiv q hq0 n m x.val).comapDomain Subtype.val
        Subtype.val_injective.injOn
      map_add' := fun x y ↦ by ext S; simp
      map_smul' := fun c x ↦ by ext S; simp }
    { toFun := fun v ↦ ⟨v.sum fun S c ↦ c • bzTuple q S.val,
        Submodule.sum_mem _ fun S _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)⟩
      map_add' := fun u v ↦ Subtype.ext <| by
        dsimp only [Submodule.coe_add]
        exact Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _)
      map_smul' := fun c v ↦ Subtype.ext <| finsupp_sum_smul c v _ }
    (by
      ext S T
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum_single_index, zero_smul, one_smul,
        bzExtAlgEquiv_bzTuple, zTuple_eq, Finsupp.comapDomain_apply]
      by_cases hST : S = T
      · subst hST; simp
      · have hne : S.val ≠ T.val := fun h ↦ hST (Subtype.ext h)
        simp only [Finsupp.single_eq_of_ne (Ne.symm hST), Finsupp.single_eq_of_ne (Ne.symm hne)])
    (by
      ext ⟨x, hx⟩
      dsimp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
        have hadd : ((bzExtAlgEquiv q hq0 n m (a + b)).comapDomain Subtype.val
            Subtype.val_injective.injOn : QExtNMDeg K n m K_deg) =
            (bzExtAlgEquiv q hq0 n m a).comapDomain Subtype.val Subtype.val_injective.injOn +
            (bzExtAlgEquiv q hq0 n m b).comapDomain Subtype.val Subtype.val_injective.injOn := by
          ext S; simp
        rw [hadd, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _), ha, hb])
        (fun c a _ ha ↦ by
          have hcomap : ((bzExtAlgEquiv q hq0 n m (c • a)).comapDomain Subtype.val
              Subtype.val_injective.injOn : QExtNMDeg K n m K_deg) =
              c • (bzExtAlgEquiv q hq0 n m a).comapDomain Subtype.val
                Subtype.val_injective.injOn := by ext S; simp
          rw [hcomap, finsupp_sum_smul, ha]) hx
      rintro _ ⟨S, rfl⟩
      rw [bzExtAlgEquiv_bzTuple]
      have hcomap : (zTuple (K := K) S.val).comapDomain Subtype.val Subtype.val_injective.injOn =
          Finsupp.single S (1 : K) := by
        ext T
        simp only [Finsupp.comapDomain_apply, zTuple_eq]
        by_cases hST : S = T
        · subst hST; simp
        · have hne : S.val ≠ T.val := fun h ↦ hST (Subtype.ext h)
          simp only [Finsupp.single_eq_of_ne (Ne.symm hST), Finsupp.single_eq_of_ne (Ne.symm hne)]
      rw [hcomap, Finsupp.sum_single_index (by simp), one_smul])

@[simp] theorem bzExtAlgDegEquiv_symm_single (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    ((bzExtAlgDegEquiv (K := K) q hq0 n m K_deg).symm (Finsupp.single S 1)).val =
      bzTuple q S.val := by
  simp [bzExtAlgDegEquiv]

theorem bzTuple_mem_bzExtAlgDeg (q : K) (n m K_deg : ℕ)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    bzTuple (K := K) q S.val ∈ BZExtAlgDeg q n m K_deg :=
  Submodule.subset_span ⟨S, rfl⟩

@[simp] theorem bzExtAlgDegEquiv_bzTuple (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ)
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    bzExtAlgDegEquiv (K := K) q hq0 n m K_deg
      ⟨bzTuple q S.val, bzTuple_mem_bzExtAlgDeg q n m K_deg S⟩ = Finsupp.single S 1 := by
  apply (bzExtAlgDegEquiv (K := K) q hq0 n m K_deg).symm.injective
  apply Subtype.ext
  simp

theorem finrank_bzExtAlgDeg (q : K) (hq0 : q ≠ 0) (n m K_deg : ℕ) :
    Module.finrank K (BZExtAlgDeg (K := K) q n m K_deg) = (m * n).choose K_deg := by
  rw [(bzExtAlgDegEquiv q hq0 n m K_deg).finrank_eq, finrank_qExtNMDeg]


end BZFlatness

end Papers.arxiv_1210_6437
