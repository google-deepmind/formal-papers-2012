/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweLadder
public import Papers.arxiv_1210_6437.SpiderSerreSym

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor-Product Ladder Operators and Relations in $\mathcal{S}p(\mathrm{SL}_n)$

Defines the tensor product `spiderUpTensor K q n k` of upward strands in `Spider K q n` and the
multi-strand rungs `spiderTensorRungE K q n p r k l` and `spiderTensorRungF K q n p r k l` from
`spiderUpTensor K q n k` to `spiderUpTensor K q n l` (`arXiv:1210.6437v4`, §5.1). The endpoints
are free: a rung is zero unless `l` is `k` with `r` moved between the strands `p` and `p + 1`.
For these rungs the file proves the zero-rung relation, the divided-power relation (5.3)
(`spiderTensorRungE_comp`, `spiderTensorRungF_comp`) and the commutation of distant rungs
(`spiderTensorRungE_comm_far`, `spiderTensorRungF_comm_far`).

The Serre relations (5.5), the commutation of $E$ and $F$ at distinct positions and the square
switch for the free-endpoint rungs are proved in `SpiderLaddersSerre.lean`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Structurally Recursive Weight Shifts and `spiderUpTensor` -/

section SpiderTensorLadders

variable {K : Type u} [Field K] {q : K}

/-- Definitional `Fin.cons` (`finCons a t 0 = a` and `finCons a t j.succ = t j` by `rfl`). -/
@[expose]
def finCons {m : ℕ} (a : ℕ) (t : Fin m → ℕ) : Fin (m + 1) → ℕ
  | ⟨0, _⟩ => a
  | ⟨j + 1, hj⟩ => t ⟨j, Nat.lt_of_succ_lt_succ hj⟩

@[simp] theorem finCons_zero {m : ℕ} (a : ℕ) (t : Fin m → ℕ) : finCons a t 0 = a := rfl
@[simp] theorem finCons_succ {m : ℕ} (a : ℕ) (t : Fin m → ℕ) (j : Fin m) :
    finCons a t j.succ = t j := rfl
@[simp] theorem finCons_one {m : ℕ} (a b : ℕ) (t : Fin m → ℕ) :
    finCons a (finCons b t) 1 = b := rfl

/-- Structurally recursive raising-shifted tuple `(k_p + r, k_{p+1} - r)`.
Using `finCons` ensures `spiderUpTensor (natWeightAddR k p r)` reduces definitionally at both
`p = 0` and `p = p'.succ`. -/
@[expose]
def natWeightAddR : ∀ {m : ℕ}, (Fin m → ℕ) → Fin (m - 1) → ℕ → (Fin m → ℕ)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | _ + 2, k, p, r =>
    match p with
    | ⟨0, _⟩ => finCons (k 0 + r) (finCons (k 1 - r) (fun j ↦ k j.succ.succ))
    | ⟨i + 1, hi⟩ => finCons (k 0) (natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ r)

/-- Structurally recursive lowering-shifted tuple `(k_p - r, k_{p+1} + r)`. -/
@[expose]
def natWeightSubR : ∀ {m : ℕ}, (Fin m → ℕ) → Fin (m - 1) → ℕ → (Fin m → ℕ)
  | 0, _, p, _ => Fin.elim0 p
  | 1, _, p, _ => Fin.elim0 p
  | _ + 2, k, p, r =>
    match p with
    | ⟨0, _⟩ => finCons (k 0 - r) (finCons (k 1 + r) (fun j ↦ k j.succ.succ))
    | ⟨i + 1, hi⟩ => finCons (k 0) (natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ r)

/-- The raising shift at the first position. -/
theorem natWeightAddR_mk_zero {m : ℕ} (k : Fin (m + 2) → ℕ) (h : 0 < m + 2 - 1) (r : ℕ) :
    natWeightAddR k ⟨0, h⟩ r = finCons (k 0 + r) (finCons (k 1 - r) fun j ↦ k j.succ.succ) :=
  rfl

/-- The raising shift at a position after the first. -/
theorem natWeightAddR_mk_succ {m : ℕ} (k : Fin (m + 2) → ℕ) (i : ℕ) (h : i + 1 < m + 2 - 1)
    (r : ℕ) :
    natWeightAddR k ⟨i + 1, h⟩ r =
      finCons (k 0) (natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ r) :=
  rfl

/-- The lowering shift at the first position. -/
theorem natWeightSubR_mk_zero {m : ℕ} (k : Fin (m + 2) → ℕ) (h : 0 < m + 2 - 1) (r : ℕ) :
    natWeightSubR k ⟨0, h⟩ r = finCons (k 0 - r) (finCons (k 1 + r) fun j ↦ k j.succ.succ) :=
  rfl

/-- The lowering shift at a position after the first. -/
theorem natWeightSubR_mk_succ {m : ℕ} (k : Fin (m + 2) → ℕ) (i : ℕ) (h : i + 1 < m + 2 - 1)
    (r : ℕ) :
    natWeightSubR k ⟨i + 1, h⟩ r =
      finCons (k 0) (natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ r) :=
  rfl

theorem natWeightAddR_apply :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ) (j : Fin m),
      natWeightAddR k p r j =
        if j = ⟨p.val + 1, by omega⟩ then k ⟨p.val + 1, by omega⟩ - r
        else if j = ⟨p.val, by omega⟩ then k ⟨p.val, by omega⟩ + r
        else k j
  | 0, _, p, _, _ => Fin.elim0 p
  | 1, _, p, _, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r, j => by
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
    · simp [natWeightAddR]
    · simp [natWeightAddR]
    · simp [natWeightAddR, Fin.ext_iff]
  | m + 2, k, ⟨i + 1, hi⟩, r, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [natWeightAddR, Fin.ext_iff]
    · rw [natWeightAddR_mk_succ, finCons_succ]
      rw [natWeightAddR_apply]
      have h1 : (j' = ⟨i + 1, by omega⟩) ↔ (j'.succ = ⟨i + 1 + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      have h2 : (j' = ⟨i, by omega⟩) ↔ (j'.succ = ⟨i + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      simp only [h1, h2]
      split_ifs <;> rfl

theorem natWeightSubR_apply :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r : ℕ) (j : Fin m),
      natWeightSubR k p r j =
        if j = ⟨p.val + 1, by omega⟩ then k ⟨p.val + 1, by omega⟩ + r
        else if j = ⟨p.val, by omega⟩ then k ⟨p.val, by omega⟩ - r
        else k j
  | 0, _, p, _, _ => Fin.elim0 p
  | 1, _, p, _, _ => Fin.elim0 p
  | m + 2, k, ⟨0, _⟩, r, j => by
    refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
    · simp [natWeightSubR]
    · simp [natWeightSubR]
    · simp [natWeightSubR, Fin.ext_iff]
  | m + 2, k, ⟨i + 1, hi⟩, r, j => by
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [natWeightSubR, Fin.ext_iff]
    · rw [natWeightSubR_mk_succ, finCons_succ]
      rw [natWeightSubR_apply]
      have h1 : (j' = ⟨i + 1, by omega⟩) ↔ (j'.succ = ⟨i + 1 + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      have h2 : (j' = ⟨i, by omega⟩) ↔ (j'.succ = ⟨i + 1, by omega⟩) := by
        simp [Fin.ext_iff]
      simp only [h1, h2]
      split_ifs <;> rfl

theorem natWeightAddR_zero {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) :
    natWeightAddR k p 0 = k := by
  ext j; rw [natWeightAddR_apply]; split_ifs with h1 h2 <;> simp_all

theorem natWeightSubR_zero {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) :
    natWeightSubR k p 0 = k := by
  ext j; rw [natWeightSubR_apply]; split_ifs with h1 h2 <;> simp_all

theorem toNat_add_nsmul_simpleRoot {m n : ℕ} {k : GlWeight m} {p : Fin (m - 1)} {r : ℕ}
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot p)) :
    (fun j : Fin m ↦ ((k + r • simpleRoot p) j).toNat) =
      natWeightAddR (fun j ↦ (k j).toNat) p r := by
  ext j; rw [natWeightAddR_apply]
  have hkj := hk j; have hlj := hl j
  simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot] at hlj ⊢
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · have hne : p.val + 1 ≠ p.val := by omega
    rw [h1] at hkj hlj ⊢
    simp only [hne, ↓reduceIte] at hlj ⊢; omega
  · have h1v : j.val ≠ p.val + 1 := fun h ↦ h1 (Fin.ext h)
    by_cases h2 : j = ⟨p.val, by omega⟩
    · rw [h2] at h1 hkj hlj ⊢
      simp only [h1, ↓reduceIte] at hlj ⊢; omega
    · have h2v : j.val ≠ p.val := fun h ↦ h2 (Fin.ext h)
      simp only [h1, h2, h1v, h2v, ↓reduceIte] at hkj hlj ⊢; omega

theorem toNat_sub_nsmul_simpleRoot {m n : ℕ} {k : GlWeight m} {p : Fin (m - 1)} {r : ℕ}
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot p)) :
    (fun j : Fin m ↦ ((k - r • simpleRoot p) j).toNat) =
      natWeightSubR (fun j ↦ (k j).toNat) p r := by
  ext j; rw [natWeightSubR_apply]
  have hkj := hk j; have hlj := hl j
  simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot] at hlj ⊢
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · have hne : p.val + 1 ≠ p.val := by omega
    rw [h1] at hkj hlj ⊢
    simp only [hne, ↓reduceIte] at hlj ⊢; omega
  · have h1v : j.val ≠ p.val + 1 := fun h ↦ h1 (Fin.ext h)
    by_cases h2 : j = ⟨p.val, by omega⟩
    · rw [h2] at h1 hkj hlj ⊢
      simp only [h1, ↓reduceIte] at hlj ⊢; omega
    · have h2v : j.val ≠ p.val := fun h ↦ h2 (Fin.ext h)
      simp only [h1, h2, h1v, h2v, ↓reduceIte] at hkj hlj ⊢; omega

/-- Right-nested upward tensor product of strands in `Spider K q n`, matching `fundTensorObj`. -/
@[expose]
def spiderUpTensor (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m : ℕ}, (Fin m → ℕ) → Spider K q n
  | 0, _ => 𝟙_ (Spider K q n)
  | _ + 1, k => Spider.strandObj K q n (k 0) ⊗ spiderUpTensor K q n (fun j ↦ k j.succ)

/-- The tensor product of no strands is the unit object. -/
theorem spiderUpTensor_zero {n : ℕ} (k : Fin 0 → ℕ) :
    spiderUpTensor K q n k = 𝟙_ (Spider K q n) :=
  rfl

/-- The tensor product of the strands labelled by a nonempty tuple is the first strand tensored
with the tensor product of the others. -/
theorem spiderUpTensor_succ {n m : ℕ} (k : Fin (m + 1) → ℕ) :
    spiderUpTensor K q n k =
      Spider.strandObj K q n (k 0) ⊗ spiderUpTensor K q n fun j ↦ k j.succ :=
  rfl

/-- The tensor product of the strands labelled by `finCons a t` is the strand `a` tensored with
the tensor product of the strands labelled by `t`. -/
theorem spiderUpTensor_finCons {n m : ℕ} (a : ℕ) (t : Fin m → ℕ) :
    spiderUpTensor K q n (finCons a t) = Spider.strandObj K q n a ⊗ spiderUpTensor K q n t :=
  rfl

/-! ### 2. Multi-strand rungs with free endpoints -/

/-- The identity of `F i` if `i = j`, and zero otherwise. -/
@[expose]
def idOrZero {ι : Type*} [DecidableEq ι] {C : Type*} [Category* C]
    [Limits.HasZeroMorphisms C] (F : ι → C) (i j : ι) : F i ⟶ F j :=
  if h : i = j then eqToHom (congrArg F h) else 0

@[simp]
theorem idOrZero_self {ι : Type*} [DecidableEq ι] {C : Type*} [Category* C]
    [Limits.HasZeroMorphisms C] (F : ι → C) (i : ι) : idOrZero F i i = 𝟙 (F i) := by
  simp [idOrZero]

theorem idOrZero_of_ne {ι : Type*} [DecidableEq ι] {C : Type*} [Category* C]
    [Limits.HasZeroMorphisms C] (F : ι → C) {i j : ι} (h : i ≠ j) : idOrZero F i j = 0 := by
  simp [idOrZero, h]

/-- The multi-strand rung $E_p^{(r)} : \underline{k} \to \underline{l}$ on a tensor product of
upward strands (`arXiv:1210.6437v4`, §5.1): the rung `Spider.rungE` on the strands $p$ and
$p + 1$ and the identity on the others. It is zero unless $\underline{l}$ is $\underline{k}$
with $r$ moved from position $p$ to position $p + 1$. -/
@[expose]
def spiderTensorRungE (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m : ℕ} (_p : Fin (m - 1)) (_r : ℕ) (k l : Fin m → ℕ),
      spiderUpTensor K q n k ⟶ spiderUpTensor K q n l
  | 0, p, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, r, k, l =>
    (α_ _ _ _).inv ≫
      (Spider.rungE K q n r (k 0) (k 1) (l 0) (l 1) ⊗ₘ
        idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
          (fun j ↦ l j.succ.succ)) ≫
      (α_ _ _ _).hom
  | _ + 2, ⟨i + 1, hi⟩, r, k, l =>
    idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l 0) ⊗ₘ
      spiderTensorRungE K q n ⟨i, by omega⟩ r (fun j ↦ k j.succ) (fun j ↦ l j.succ)

/-- The multi-strand rung $F_p^{(r)} : \underline{k} \to \underline{l}$ on a tensor product of
upward strands (`arXiv:1210.6437v4`, §5.1): the rung `Spider.rungF` on the strands $p$ and
$p + 1$ and the identity on the others. It is zero unless $\underline{l}$ is $\underline{k}$
with $r$ moved from position $p + 1$ to position $p$. -/
@[expose]
def spiderTensorRungF (K : Type u) [Field K] (q : K) (n : ℕ) :
    ∀ {m : ℕ} (_p : Fin (m - 1)) (_r : ℕ) (k l : Fin m → ℕ),
      spiderUpTensor K q n k ⟶ spiderUpTensor K q n l
  | 0, p, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, r, k, l =>
    (α_ _ _ _).inv ≫
      (Spider.rungF K q n r (k 0) (k 1) (l 0) (l 1) ⊗ₘ
        idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
          (fun j ↦ l j.succ.succ)) ≫
      (α_ _ _ _).hom
  | _ + 2, ⟨i + 1, hi⟩, r, k, l =>
    idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l 0) ⊗ₘ
      spiderTensorRungF K q n ⟨i, by omega⟩ r (fun j ↦ k j.succ) (fun j ↦ l j.succ)

/-- The multi-strand rung $E_0^{(r)}$ at the first position is the rung on the first two strands
tensored with the identity of the others, or with zero if the other labels differ. -/
theorem spiderTensorRungE_mk_zero {n m : ℕ} (h : 0 < m + 2 - 1) (r : ℕ) (k l : Fin (m + 2) → ℕ) :
    spiderTensorRungE K q n ⟨0, h⟩ r k l =
      (α_ _ _ _).inv ≫
        (Spider.rungE K q n r (k 0) (k 1) (l 0) (l 1) ⊗ₘ
          idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
            (fun j ↦ l j.succ.succ)) ≫
        (α_ _ _ _).hom :=
  rfl

/-- The multi-strand rung $E_{i + 1}^{(r)}$ at a position after the first is the identity of the
first strand, or zero if its labels differ, tensored with the rung $E_i^{(r)}$ on the others. -/
theorem spiderTensorRungE_mk_succ {n m : ℕ} (i : ℕ) (h : i + 1 < m + 2 - 1) (r : ℕ)
    (k l : Fin (m + 2) → ℕ) :
    spiderTensorRungE K q n ⟨i + 1, h⟩ r k l =
      idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l 0) ⊗ₘ
        spiderTensorRungE K q n ⟨i, by omega⟩ r (fun j ↦ k j.succ) (fun j ↦ l j.succ) :=
  rfl

/-- The multi-strand rung $F_0^{(r)}$ at the first position is the rung on the first two strands
tensored with the identity of the others, or with zero if the other labels differ. -/
theorem spiderTensorRungF_mk_zero {n m : ℕ} (h : 0 < m + 2 - 1) (r : ℕ) (k l : Fin (m + 2) → ℕ) :
    spiderTensorRungF K q n ⟨0, h⟩ r k l =
      (α_ _ _ _).inv ≫
        (Spider.rungF K q n r (k 0) (k 1) (l 0) (l 1) ⊗ₘ
          idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
            (fun j ↦ l j.succ.succ)) ≫
        (α_ _ _ _).hom :=
  rfl

/-- The multi-strand rung $F_{i + 1}^{(r)}$ at a position after the first is the identity of the
first strand, or zero if its labels differ, tensored with the rung $F_i^{(r)}$ on the others. -/
theorem spiderTensorRungF_mk_succ {n m : ℕ} (i : ℕ) (h : i + 1 < m + 2 - 1) (r : ℕ)
    (k l : Fin (m + 2) → ℕ) :
    spiderTensorRungF K q n ⟨i + 1, h⟩ r k l =
      idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l 0) ⊗ₘ
        spiderTensorRungF K q n ⟨i, by omega⟩ r (fun j ↦ k j.succ) (fun j ↦ l j.succ) :=
  rfl

/-- The multi-strand rung $E_p^{(r)} : \underline{k} \to \underline{l}$ vanishes unless
$\underline{l}$ is $\underline{k}$ with $r$ moved from position $p$ to position $p + 1$ and the
labels involved lie in $[0, n]$. -/
theorem spiderTensorRungE_eq_zero {n : ℕ} :
    ∀ {m : ℕ} (p : Fin (m - 1)) (r : ℕ) {k l : Fin m → ℕ}
      (_h : ¬ (l = natWeightSubR k p r ∧ r ≤ k ⟨p.val, by omega⟩ ∧ k ⟨p.val, by omega⟩ ≤ n ∧
        k ⟨p.val + 1, by omega⟩ + r ≤ n)),
      spiderTensorRungE K q n p r k l = 0
  | 0, p, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, r, k, l, h => by
    -- Unfold the rung at position `0`.
    change (α_ _ _ _).inv ≫ (Spider.rungE K q n r (k 0) (k 1) (l 0) (l 1) ⊗ₘ
      idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
        (fun j : Fin m ↦ l j.succ.succ)) ≫ (α_ _ _ _).hom = 0
    by_cases ht : (fun j : Fin m ↦ k j.succ.succ) = fun j ↦ l j.succ.succ
    · by_cases hr : l 0 + r = k 0 ∧ k 1 + r = l 1 ∧ k 0 ≤ n ∧ l 1 ≤ n
      · obtain ⟨h0, h1, h0n, h1n⟩ := hr
        refine absurd ⟨funext fun j ↦ ?_, ?_, h0n, ?_⟩ h
        · refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
          · exact Nat.eq_sub_of_add_eq h0
          · exact h1.symm
          · exact (congrFun ht j'').symm
        · exact Nat.le_of_add_left_le (Nat.le_of_eq h0)
        · exact h1 ▸ h1n
      · rw [Spider.rungE_eq_zero hr]
        simp
    · rw [idOrZero_of_ne _ ht]
      simp
  | m + 2, ⟨i + 1, hi⟩, r, k, l, h => by
    -- Unfold the rung at position `i + 1`.
    change idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l 0) ⊗ₘ
      spiderTensorRungE K q n ⟨i, by omega⟩ r (fun j ↦ k j.succ) (fun j ↦ l j.succ) = 0
    by_cases h0 : k 0 = l 0
    · rw [spiderTensorRungE_eq_zero ⟨i, by omega⟩ r (k := fun j ↦ k j.succ)
        (l := fun j ↦ l j.succ) fun hc ↦ h ⟨funext fun j ↦
          Fin.cases h0.symm (fun j' ↦ congrFun hc.left j') j, hc.right⟩]
      simp
    · rw [idOrZero_of_ne _ h0]
      simp

/-- The multi-strand rung $F_p^{(r)} : \underline{k} \to \underline{l}$ vanishes unless
$\underline{l}$ is $\underline{k}$ with $r$ moved from position $p + 1$ to position $p$ and the
labels involved lie in $[0, n]$. -/
theorem spiderTensorRungF_eq_zero {n : ℕ} :
    ∀ {m : ℕ} (p : Fin (m - 1)) (r : ℕ) {k l : Fin m → ℕ}
      (_h : ¬ (l = natWeightAddR k p r ∧ r ≤ k ⟨p.val + 1, by omega⟩ ∧
        k ⟨p.val, by omega⟩ + r ≤ n ∧ k ⟨p.val + 1, by omega⟩ ≤ n)),
      spiderTensorRungF K q n p r k l = 0
  | 0, p, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, r, k, l, h => by
    -- Unfold the rung at position `0`.
    change (α_ _ _ _).inv ≫ (Spider.rungF K q n r (k 0) (k 1) (l 0) (l 1) ⊗ₘ
      idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
        (fun j : Fin m ↦ l j.succ.succ)) ≫ (α_ _ _ _).hom = 0
    by_cases ht : (fun j : Fin m ↦ k j.succ.succ) = fun j ↦ l j.succ.succ
    · by_cases hr : k 0 + r = l 0 ∧ l 1 + r = k 1 ∧ l 0 ≤ n ∧ k 1 ≤ n
      · obtain ⟨h0, h1, h0n, h1n⟩ := hr
        refine absurd ⟨funext fun j ↦ ?_, ?_, ?_, h1n⟩ h
        · refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun j'' ↦ ?_) j') j
          · exact h0.symm
          · exact Nat.eq_sub_of_add_eq h1
          · exact (congrFun ht j'').symm
        · exact Nat.le_of_add_left_le (Nat.le_of_eq h1)
        · exact h0 ▸ h0n
      · rw [Spider.rungF_eq_zero hr]
        simp
    · rw [idOrZero_of_ne _ ht]
      simp
  | m + 2, ⟨i + 1, hi⟩, r, k, l, h => by
    -- Unfold the rung at position `i + 1`.
    change idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l 0) ⊗ₘ
      spiderTensorRungF K q n ⟨i, by omega⟩ r (fun j ↦ k j.succ) (fun j ↦ l j.succ) = 0
    by_cases h0 : k 0 = l 0
    · rw [spiderTensorRungF_eq_zero ⟨i, by omega⟩ r (k := fun j ↦ k j.succ)
        (l := fun j ↦ l j.succ) fun hc ↦ h ⟨funext fun j ↦
          Fin.cases h0.symm (fun j' ↦ congrFun hc.left j') j, hc.right⟩]
      simp
    · rw [idOrZero_of_ne _ h0]
      simp

/-- The multi-strand rung $E_p^{(0)}$ is the identity. -/
theorem spiderTensorRungE_zero {n : ℕ} :
    ∀ {m : ℕ} (p : Fin (m - 1)) (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n),
      spiderTensorRungE K q n p 0 k k = 𝟙 _
  | 0, p, _, _ => Fin.elim0 p
  | 1, p, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, k, hk => by
    rw [spiderTensorRungE_mk_zero, Spider.rungE_zero (hk 0) (hk 1), idOrZero_self]
    simp [spiderUpTensor_succ]
  | m + 2, ⟨i + 1, hi⟩, k, hk => by
    rw [spiderTensorRungE_mk_succ,
      spiderTensorRungE_zero ⟨i, by omega⟩ (fun j ↦ k j.succ) (fun j ↦ hk j.succ),
      idOrZero_self]
    simp [spiderUpTensor_succ]

/-- The multi-strand rung $F_p^{(0)}$ is the identity. -/
theorem spiderTensorRungF_zero {n : ℕ} :
    ∀ {m : ℕ} (p : Fin (m - 1)) (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n),
      spiderTensorRungF K q n p 0 k k = 𝟙 _
  | 0, p, _, _ => Fin.elim0 p
  | 1, p, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, k, hk => by
    rw [spiderTensorRungF_mk_zero, Spider.rungF_zero (hk 0) (hk 1), idOrZero_self]
    simp [spiderUpTensor_succ]
  | m + 2, ⟨i + 1, hi⟩, k, hk => by
    rw [spiderTensorRungF_mk_succ,
      spiderTensorRungF_zero ⟨i, by omega⟩ (fun j ↦ k j.succ) (fun j ↦ hk j.succ),
      idOrZero_self]
    simp [spiderUpTensor_succ]

/-- **Eq. (5.3)** of `arXiv:1210.6437v4` for $E$: $E_p^{(s)} E_p^{(r)} = \begin{bmatrix} r + s
\\ r \end{bmatrix}_q E_p^{(r + s)}$ on a tensor product of upward strands. -/
theorem spiderTensorRungE_comp {n : ℕ} :
    ∀ {m : ℕ} (p : Fin (m - 1)) (r s : ℕ) {k l l' : Fin m → ℕ} (_hl : l = natWeightSubR k p r),
      spiderTensorRungE K q n p r k l ≫ spiderTensorRungE K q n p s l l' =
        qBinom q ((r + s : ℕ) : ℤ) r • spiderTensorRungE K q n p (r + s) k l'
  | 0, p, _, _, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, r, s, k, l, l', hl => by
    subst hl
    have hqb : qBinom q ((s + r : ℕ) : ℤ) s = qBinom q ((r + s : ℕ) : ℤ) r := by
      rw [Nat.add_comm s r, ← qBinom_natCast_symm q (Nat.le_add_left s r), Nat.add_sub_cancel]
    have key : Spider.rungE K q n r (k 0) (k 1) (k 0 - r) (k 1 + r) ≫
        Spider.rungE K q n s (k 0 - r) (k 1 + r) (l' 0) (l' 1) =
        qBinom q ((r + s : ℕ) : ℤ) r • Spider.rungE K q n (r + s) (k 0) (k 1) (l' 0) (l' 1) := by
      by_cases h : l' 0 + s = k 0 - r
      · rw [Spider.rungE_comp_rungE h rfl, hqb, Nat.add_comm s r]
      · rw [Spider.rungE_eq_zero (s := s) (by omega), Spider.rungE_eq_zero (s := r + s) (by omega),
          Limits.comp_zero, smul_zero]
    -- Unfold the rungs at position `0` and evaluate the shifted weight on the first two strands.
    change ((α_ _ _ _).inv ≫
        (Spider.rungE K q n r (k 0) (k 1) (k 0 - r) (k 1 + r) ⊗ₘ
          idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
            (fun j : Fin m ↦ k j.succ.succ)) ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫
        (Spider.rungE K q n s (k 0 - r) (k 1 + r) (l' 0) (l' 1) ⊗ₘ
          idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
            (fun j : Fin m ↦ l' j.succ.succ)) ≫ (α_ _ _ _).hom) =
      qBinom q ((r + s : ℕ) : ℤ) r • ((α_ _ _ _).inv ≫
        (Spider.rungE K q n (r + s) (k 0) (k 1) (l' 0) (l' 1) ⊗ₘ
          idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
            (fun j : Fin m ↦ l' j.succ.succ)) ≫ (α_ _ _ _).hom)
    simp only [idOrZero_self, Category.assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, key]
    simp [tensorHom_def]
  | m + 2, ⟨i + 1, hi⟩, r, s, k, l, l', hl => by
    subst hl
    have ih := spiderTensorRungE_comp (n := n) ⟨i, by omega⟩ r s (k := fun j ↦ k j.succ)
      (l' := fun j ↦ l' j.succ) rfl
    -- Unfold the rungs at position `i + 1`; the shifted weight agrees with `k` at position `0`.
    change (idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (k 0) ⊗ₘ
        spiderTensorRungE K q n ⟨i, by omega⟩ r (fun j ↦ k j.succ)
          (natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ r)) ≫
      (idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l' 0) ⊗ₘ
        spiderTensorRungE K q n ⟨i, by omega⟩ s
          (natWeightSubR (fun j ↦ k j.succ) ⟨i, by omega⟩ r) (fun j ↦ l' j.succ)) =
      qBinom q ((r + s : ℕ) : ℤ) r •
        (idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l' 0) ⊗ₘ
          spiderTensorRungE K q n ⟨i, by omega⟩ (r + s) (fun j ↦ k j.succ) (fun j ↦ l' j.succ))
    rw [tensorHom_comp_tensorHom, ih, idOrZero_self, Category.id_comp]
    simp [tensorHom_def]

/-- **Eq. (5.3)** of `arXiv:1210.6437v4` for $F$: $F_p^{(s)} F_p^{(r)} = \begin{bmatrix} r + s
\\ r \end{bmatrix}_q F_p^{(r + s)}$ on a tensor product of upward strands. -/
theorem spiderTensorRungF_comp {n : ℕ} :
    ∀ {m : ℕ} (p : Fin (m - 1)) (r s : ℕ) {k l l' : Fin m → ℕ} (_hl : l = natWeightAddR k p r),
      spiderTensorRungF K q n p r k l ≫ spiderTensorRungF K q n p s l l' =
        qBinom q ((r + s : ℕ) : ℤ) r • spiderTensorRungF K q n p (r + s) k l'
  | 0, p, _, _, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, r, s, k, l, l', hl => by
    subst hl
    have hqb : qBinom q ((s + r : ℕ) : ℤ) s = qBinom q ((r + s : ℕ) : ℤ) r := by
      rw [Nat.add_comm s r, ← qBinom_natCast_symm q (Nat.le_add_left s r), Nat.add_sub_cancel]
    have key : Spider.rungF K q n r (k 0) (k 1) (k 0 + r) (k 1 - r) ≫
        Spider.rungF K q n s (k 0 + r) (k 1 - r) (l' 0) (l' 1) =
        qBinom q ((r + s : ℕ) : ℤ) r • Spider.rungF K q n (r + s) (k 0) (k 1) (l' 0) (l' 1) := by
      by_cases h : l' 1 + s = k 1 - r
      · rw [Spider.rungF_comp_rungF rfl h, hqb, Nat.add_comm s r]
      · rw [Spider.rungF_eq_zero (r := s) (by omega), Spider.rungF_eq_zero (r := r + s) (by omega),
          Limits.comp_zero, smul_zero]
    -- Unfold the rungs at position `0` and evaluate the shifted weight on the first two strands.
    change ((α_ _ _ _).inv ≫
        (Spider.rungF K q n r (k 0) (k 1) (k 0 + r) (k 1 - r) ⊗ₘ
          idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
            (fun j : Fin m ↦ k j.succ.succ)) ≫ (α_ _ _ _).hom) ≫
      ((α_ _ _ _).inv ≫
        (Spider.rungF K q n s (k 0 + r) (k 1 - r) (l' 0) (l' 1) ⊗ₘ
          idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
            (fun j : Fin m ↦ l' j.succ.succ)) ≫ (α_ _ _ _).hom) =
      qBinom q ((r + s : ℕ) : ℤ) r • ((α_ _ _ _).inv ≫
        (Spider.rungF K q n (r + s) (k 0) (k 1) (l' 0) (l' 1) ⊗ₘ
          idOrZero (spiderUpTensor K q n) (fun j : Fin m ↦ k j.succ.succ)
            (fun j : Fin m ↦ l' j.succ.succ)) ≫ (α_ _ _ _).hom)
    simp only [idOrZero_self, Category.assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, key]
    simp [tensorHom_def]
  | m + 2, ⟨i + 1, hi⟩, r, s, k, l, l', hl => by
    subst hl
    have ih := spiderTensorRungF_comp (n := n) ⟨i, by omega⟩ r s (k := fun j ↦ k j.succ)
      (l' := fun j ↦ l' j.succ) rfl
    -- Unfold the rungs at position `i + 1`; the shifted weight agrees with `k` at position `0`.
    change (idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (k 0) ⊗ₘ
        spiderTensorRungF K q n ⟨i, by omega⟩ r (fun j ↦ k j.succ)
          (natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ r)) ≫
      (idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l' 0) ⊗ₘ
        spiderTensorRungF K q n ⟨i, by omega⟩ s
          (natWeightAddR (fun j ↦ k j.succ) ⟨i, by omega⟩ r) (fun j ↦ l' j.succ)) =
      qBinom q ((r + s : ℕ) : ℤ) r •
        (idOrZero (fun a ↦ Spider.strandObj K q n a) (k 0) (l' 0) ⊗ₘ
          spiderTensorRungF K q n ⟨i, by omega⟩ (r + s) (fun j ↦ k j.succ) (fun j ↦ l' j.succ))
    rw [tensorHom_comp_tensorHom, ih, idOrZero_self, Category.id_comp]
    simp [tensorHom_def]


/-! ### Tuples in `finCons` form -/

/-- Every tuple is the `finCons` of its first entry and its tail. -/
theorem exists_eq_finCons {m : ℕ} (k : Fin (m + 1) → ℕ) :
    ∃ (a : ℕ) (t : Fin m → ℕ), k = finCons a t :=
  ⟨k 0, fun j ↦ k j.succ, by funext j; cases j using Fin.cases <;> rfl⟩

/-- Every tuple of length at least three is the `finCons` of its first three entries and its
tail. -/
theorem exists_eq_finCons₃ {m : ℕ} (k : Fin (m + 3) → ℕ) :
    ∃ (a b c : ℕ) (t : Fin m → ℕ), k = finCons a (finCons b (finCons c t)) := by
  obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
  obtain ⟨b, k, rfl⟩ := exists_eq_finCons k
  obtain ⟨c, k, rfl⟩ := exists_eq_finCons k
  exact ⟨a, b, c, k, rfl⟩

/-- The shift `natWeightAddR` at the first position, on a tuple in `finCons` form. -/
theorem natWeightAddR_cons_zero {m : ℕ} (a b r : ℕ) (t : Fin m → ℕ) (h : 0 < m + 2 - 1) :
    natWeightAddR (finCons a (finCons b t)) ⟨0, h⟩ r = finCons (a + r) (finCons (b - r) t) := rfl

/-- The shift `natWeightAddR` at a position after the first, on a tuple in `finCons` form. -/
theorem natWeightAddR_cons_succ {m : ℕ} (a r : ℕ) (t : Fin (m + 1) → ℕ) (i : ℕ)
    (h : i + 1 < m + 2 - 1) :
    natWeightAddR (finCons a t) ⟨i + 1, h⟩ r =
      finCons a (natWeightAddR t ⟨i, by omega⟩ r) := rfl

/-- The shift `natWeightSubR` at the first position, on a tuple in `finCons` form. -/
theorem natWeightSubR_cons_zero {m : ℕ} (a b r : ℕ) (t : Fin m → ℕ) (h : 0 < m + 2 - 1) :
    natWeightSubR (finCons a (finCons b t)) ⟨0, h⟩ r = finCons (a - r) (finCons (b + r) t) := rfl

/-- The shift `natWeightSubR` at a position after the first, on a tuple in `finCons` form. -/
theorem natWeightSubR_cons_succ {m : ℕ} (a r : ℕ) (t : Fin (m + 1) → ℕ) (i : ℕ)
    (h : i + 1 < m + 2 - 1) :
    natWeightSubR (finCons a t) ⟨i + 1, h⟩ r =
      finCons a (natWeightSubR t ⟨i, by omega⟩ r) := rfl

/-- A rung at the first position, as a whiskering of a rung on the first two strands. -/
theorem spiderTensorRungF_finCons_zero {n m : ℕ} (r a b a' b' : ℕ) (t : Fin m → ℕ)
    (h : 0 < m + 2 - 1) :
    spiderTensorRungF K q n ⟨0, h⟩ r (finCons a (finCons b t)) (finCons a' (finCons b' t)) =
      (α_ _ _ _).inv ≫ Spider.rungF K q n r a b a' b' ▷ spiderUpTensor K q n t ≫
        (α_ _ _ _).hom := by
  -- Unfold the rung at position `0`.
  rw [spiderTensorRungF_mk_zero]
  dsimp only [spiderUpTensor_finCons, finCons_zero, finCons_one, finCons_succ]
  rw [idOrZero_self, tensorHom_id]

/-- A rung at the first position, as a whiskering of a rung on the first two strands. -/
theorem spiderTensorRungE_finCons_zero {n m : ℕ} (r a b a' b' : ℕ) (t : Fin m → ℕ)
    (h : 0 < m + 2 - 1) :
    spiderTensorRungE K q n ⟨0, h⟩ r (finCons a (finCons b t)) (finCons a' (finCons b' t)) =
      (α_ _ _ _).inv ≫ Spider.rungE K q n r a b a' b' ▷ spiderUpTensor K q n t ≫
        (α_ _ _ _).hom := by
  -- Unfold the rung at position `0`.
  rw [spiderTensorRungE_mk_zero]
  dsimp only [spiderUpTensor_finCons, finCons_zero, finCons_one, finCons_succ]
  rw [idOrZero_self, tensorHom_id]

/-- A rung at a position after the first is a whiskering of a rung on the remaining strands. -/
theorem spiderTensorRungF_finCons_succ {n m : ℕ} (r a : ℕ) (t t' : Fin (m + 1) → ℕ) (i : ℕ)
    (h : i + 1 < m + 2 - 1) :
    spiderTensorRungF K q n ⟨i + 1, h⟩ r (finCons a t) (finCons a t') =
      Spider.strandObj K q n a ◁ spiderTensorRungF K q n ⟨i, by omega⟩ r t t' := by
  -- Unfold the rung at position `i + 1`.
  rw [spiderTensorRungF_mk_succ]
  dsimp only [spiderUpTensor_finCons, finCons_zero, finCons_succ]
  rw [idOrZero_self, id_tensorHom]

/-- A rung at a position after the first is a whiskering of a rung on the remaining strands. -/
theorem spiderTensorRungE_finCons_succ {n m : ℕ} (r a : ℕ) (t t' : Fin (m + 1) → ℕ) (i : ℕ)
    (h : i + 1 < m + 2 - 1) :
    spiderTensorRungE K q n ⟨i + 1, h⟩ r (finCons a t) (finCons a t') =
      Spider.strandObj K q n a ◁ spiderTensorRungE K q n ⟨i, by omega⟩ r t t' := by
  -- Unfold the rung at position `i + 1`.
  rw [spiderTensorRungE_mk_succ]
  dsimp only [spiderUpTensor_finCons, finCons_zero, finCons_succ]
  rw [idOrZero_self, id_tensorHom]

/-- A commuting square is preserved by left whiskering. -/
theorem whiskerLeft_comm {C : Type*} [Category* C] [MonoidalCategory C] {P P₁ P₂ P' : C}
    {X₁ : P ⟶ P₁} {X₂ : P₁ ⟶ P'} {Y₁ : P ⟶ P₂} {Y₂ : P₂ ⟶ P'} (h : X₁ ≫ X₂ = Y₁ ≫ Y₂) (A : C) :
    A ◁ X₁ ≫ A ◁ X₂ = A ◁ Y₁ ≫ A ◁ Y₂ := by
  simp only [← MonoidalCategory.whiskerLeft_comp, h]

/-- A morphism on the first two tensor factors commutes with one on the remaining factors. -/
theorem conj_whiskerRight_comp_whiskerLeft {C : Type*} [Category* C] [MonoidalCategory C]
    {A B A' B' T T' : C} (R : A ⊗ B ⟶ A' ⊗ B') (X : T ⟶ T') :
    ((α_ _ _ _).inv ≫ R ▷ T ≫ (α_ _ _ _).hom) ≫ A' ◁ B' ◁ X =
      A ◁ B ◁ X ≫ (α_ _ _ _).inv ≫ R ▷ T' ≫ (α_ _ _ _).hom := by
  simp only [Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-! ### Distant rungs commute -/

/-- Relation (4.4) for $E$, by isotopy (`arXiv:1210.6437v4`, proof of Proposition 5.1.2): the
rungs $E_p^{(r)}$ and $E_{p'}^{(s)}$ commute when $|p - p'| > 1$. -/
theorem spiderTensorRungE_comm_far {n : ℕ} :
    ∀ {m : ℕ} (p p' : Fin (m - 1)) (_hfar : p.val + 1 < p'.val ∨ p'.val + 1 < p.val) (r s : ℕ)
      {k l l' l'' : Fin m → ℕ} (_hl : l = natWeightSubR k p' s) (_hl' : l' = natWeightSubR k p r)
      (_hl'' : l'' = natWeightSubR l p r),
      spiderTensorRungE K q n p' s k l ≫ spiderTensorRungE K q n p r l l'' =
        spiderTensorRungE K q n p r k l' ≫ spiderTensorRungE K q n p' s l' l''
  | 0, p, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, ⟨0, _⟩, hfar, _, _, _, _, _, _, _, _, _ => by omega
  | m + 2, ⟨0, _⟩, ⟨1, _⟩, hfar, _, _, _, _, _, _, _, _, _ => by dsimp only at hfar; omega
  | m + 2, ⟨1, _⟩, ⟨0, _⟩, hfar, _, _, _, _, _, _, _, _, _ => by dsimp only at hfar; omega
  | m + 2, ⟨0, _⟩, ⟨j + 2, hp'⟩, _, r, s, k, l, l', l'', hl, hl', hl'' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightSubR_cons_zero, natWeightSubR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightSubR_cons_zero] at hl''
    subst hl''
    simp only [spiderTensorRungE_finCons_zero, spiderTensorRungE_finCons_succ]
    exact (conj_whiskerRight_comp_whiskerLeft (C := Spider K q n) _ _).symm
  | m + 2, ⟨i + 2, hp⟩, ⟨0, _⟩, _, r, s, k, l, l', l'', hl, hl', hl'' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightSubR_cons_zero, natWeightSubR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightSubR_cons_succ] at hl''
    subst hl''
    simp only [spiderTensorRungE_finCons_zero, spiderTensorRungE_finCons_succ]
    exact conj_whiskerRight_comp_whiskerLeft (C := Spider K q n) _ _
  | m + 2, ⟨i + 1, hp⟩, ⟨j + 1, hp'⟩, hfar, r, s, k, l, l', l'', hl, hl', hl'' => by
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightSubR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightSubR_cons_succ] at hl''
    subst hl''
    simp only [spiderTensorRungE_finCons_succ]
    exact whiskerLeft_comm (spiderTensorRungE_comm_far ⟨i, by omega⟩ ⟨j, by omega⟩
      (by dsimp only at hfar ⊢; omega) r s rfl rfl rfl) _

/-- Relation (4.4) for $F$, by isotopy (`arXiv:1210.6437v4`, proof of Proposition 5.1.2): the
rungs $F_p^{(r)}$ and $F_{p'}^{(s)}$ commute when $|p - p'| > 1$. -/
theorem spiderTensorRungF_comm_far {n : ℕ} :
    ∀ {m : ℕ} (p p' : Fin (m - 1)) (_hfar : p.val + 1 < p'.val ∨ p'.val + 1 < p.val) (r s : ℕ)
      {k l l' l'' : Fin m → ℕ} (_hl : l = natWeightAddR k p' s) (_hl' : l' = natWeightAddR k p r)
      (_hl'' : l'' = natWeightAddR l p r),
      spiderTensorRungF K q n p' s k l ≫ spiderTensorRungF K q n p r l l'' =
        spiderTensorRungF K q n p r k l' ≫ spiderTensorRungF K q n p' s l' l''
  | 0, p, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | 1, p, _, _, _, _, _, _, _, _, _, _, _ => Fin.elim0 p
  | m + 2, ⟨0, _⟩, ⟨0, _⟩, hfar, _, _, _, _, _, _, _, _, _ => by omega
  | m + 2, ⟨0, _⟩, ⟨1, _⟩, hfar, _, _, _, _, _, _, _, _, _ => by dsimp only at hfar; omega
  | m + 2, ⟨1, _⟩, ⟨0, _⟩, hfar, _, _, _, _, _, _, _, _, _ => by dsimp only at hfar; omega
  | m + 2, ⟨0, _⟩, ⟨j + 2, hp'⟩, _, r, s, k, l, l', l'', hl, hl', hl'' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightAddR_cons_zero, natWeightAddR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightAddR_cons_zero] at hl''
    subst hl''
    simp only [spiderTensorRungF_finCons_zero, spiderTensorRungF_finCons_succ]
    exact (conj_whiskerRight_comp_whiskerLeft (C := Spider K q n) _ _).symm
  | m + 2, ⟨i + 2, hp⟩, ⟨0, _⟩, _, r, s, k, l, l', l'', hl, hl', hl'' => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    obtain ⟨a, k, rfl⟩ := exists_eq_finCons k
    obtain ⟨b, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightAddR_cons_zero, natWeightAddR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightAddR_cons_succ] at hl''
    subst hl''
    simp only [spiderTensorRungF_finCons_zero, spiderTensorRungF_finCons_succ]
    exact conj_whiskerRight_comp_whiskerLeft (C := Spider K q n) _ _
  | m + 2, ⟨i + 1, hp⟩, ⟨j + 1, hp'⟩, hfar, r, s, k, l, l', l'', hl, hl', hl'' => by
    obtain ⟨a, t, rfl⟩ := exists_eq_finCons k
    simp only [natWeightAddR_cons_succ] at hl hl'
    subst hl hl'
    simp only [natWeightAddR_cons_succ] at hl''
    subst hl''
    simp only [spiderTensorRungF_finCons_succ]
    exact whiskerLeft_comm (spiderTensorRungF_comm_far ⟨i, by omega⟩ ⟨j, by omega⟩
      (by dsimp only at hfar ⊢; omega) r s rfl rfl rfl) _

/-! ### 3. Sums under whiskering and iterated weight shifts -/

theorem whiskerLeft_sum {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {ι : Type*} (s : Finset ι) (A : C) {X Y : C} (f : ι → (X ⟶ Y)) :
    A ◁ (∑ i ∈ s, f i) = ∑ i ∈ s, A ◁ f i :=
  (tensorLeft A).map_sum f s

theorem whiskerRight_sum {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {ι : Type*} (s : Finset ι) {X Y : C} (f : ι → (X ⟶ Y)) (A : C) :
    (∑ i ∈ s, f i) ▷ A = ∑ i ∈ s, f i ▷ A :=
  (tensorRight A).map_sum f s

theorem natWeightAddR_add {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r s : ℕ) :
    natWeightAddR (natWeightAddR k p r) p s = natWeightAddR k p (r + s) := by
  ext j; simp only [natWeightAddR_apply]
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : j = ⟨p.val, by omega⟩
    · have hne : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      simp only [h2, hne, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]

theorem natWeightSubR_add {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (r s : ℕ) :
    natWeightSubR (natWeightSubR k p r) p s = natWeightSubR k p (r + s) := by
  ext j; simp only [natWeightSubR_apply]
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : j = ⟨p.val, by omega⟩
    · have hne : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      simp only [h2, hne, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]

end SpiderTensorLadders

end Papers.arxiv_1210_6437
