/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweTensor

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensor-Product Ladder Operators and Skew Howe Commutativity

Defines the adjacent-slot ladder operators `repTensorLadderF` and `repTensorLadderE` on
`fundTensorObj`, proves that `fundTensorToQExtNM` intertwines them with `qExtNMLadderE` and
`qExtNMLadderF`, and deduces that `qExtNMDegDotAlgRep` commutes with `qExtNMDegUqSlAlgHom` for
any quantum parameter `u` with `u - u⁻¹ ≠ 0`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section TensorLadders

variable {K : Type u} [Field K]

/-- Raising-shifted tuple of degrees `(k_p + 1, k_{p+1} - 1)` for `repTensorLadderF`. -/
def natWeightAdd {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) : Fin m → ℕ :=
  Function.update
    (Function.update k ⟨p.1, by omega⟩ (k ⟨p.1, by omega⟩ + 1))
    ⟨p.1 + 1, by omega⟩ (k ⟨p.1 + 1, by omega⟩ - 1)

/-- Lowering-shifted tuple of degrees `(k_p - 1, k_{p+1} + 1)` for `repTensorLadderE`. -/
def natWeightSub {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) : Fin m → ℕ :=
  Function.update
    (Function.update k ⟨p.1, by omega⟩ (k ⟨p.1, by omega⟩ - 1))
    ⟨p.1 + 1, by omega⟩ (k ⟨p.1 + 1, by omega⟩ + 1)

theorem natWeightAdd_apply {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (j : Fin m) :
    natWeightAdd k p j =
      if j = ⟨p.1 + 1, by omega⟩ then k ⟨p.1 + 1, by omega⟩ - 1
      else if j = ⟨p.1, by omega⟩ then k ⟨p.1, by omega⟩ + 1
      else k j := by
  simp only [natWeightAdd, Function.update_apply]

theorem natWeightSub_apply {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)) (j : Fin m) :
    natWeightSub k p j =
      if j = ⟨p.1 + 1, by omega⟩ then k ⟨p.1 + 1, by omega⟩ + 1
      else if j = ⟨p.1, by omega⟩ then k ⟨p.1, by omega⟩ - 1
      else k j := by
  simp only [natWeightSub, Function.update_apply]

theorem natWeightAdd_tail {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 ≠ 0) :
    (fun j : Fin (m + 1) ↦ natWeightAdd k p j.succ) =
      natWeightAdd (fun j : Fin (m + 1) ↦ k j.succ) ⟨p.1 - 1, by omega⟩ := by
  funext j
  simp only [natWeightAdd, Function.update_apply]
  have h1 : (j.succ = ⟨p.1 + 1, by omega⟩) ↔ (j = ⟨p.1 - 1 + 1, by omega⟩) := by
    simp only [Fin.ext_iff, Fin.val_succ]; omega
  have h2 : (j.succ = ⟨p.1, by omega⟩) ↔ (j = ⟨p.1 - 1, by omega⟩) := by
    simp only [Fin.ext_iff, Fin.val_succ]; omega
  have h1' : (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1 + 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  have h2' : (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1, by omega⟩ :=
    Fin.ext (by simp; omega)
  by_cases hc1 : j = ⟨p.1 - 1 + 1, by omega⟩
  · rw [hc1, h1']; simp only [↓reduceIte]
  · have hc1' : j.succ ≠ ⟨p.1 + 1, by omega⟩ := mt h1.mp hc1
    simp only [hc1, hc1', ↓reduceIte]
    by_cases hc2 : j = ⟨p.1 - 1, by omega⟩
    · rw [hc2, h2']; simp only [↓reduceIte]
    · have hc2' : j.succ ≠ ⟨p.1, by omega⟩ := mt h2.mp hc2
      simp only [hc2, hc2', ↓reduceIte]

theorem natWeightSub_tail {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 ≠ 0) :
    (fun j : Fin (m + 1) ↦ natWeightSub k p j.succ) =
      natWeightSub (fun j : Fin (m + 1) ↦ k j.succ) ⟨p.1 - 1, by omega⟩ := by
  funext j
  simp only [natWeightSub, Function.update_apply]
  have h1 : (j.succ = ⟨p.1 + 1, by omega⟩) ↔ (j = ⟨p.1 - 1 + 1, by omega⟩) := by
    simp only [Fin.ext_iff, Fin.val_succ]; omega
  have h2 : (j.succ = ⟨p.1, by omega⟩) ↔ (j = ⟨p.1 - 1, by omega⟩) := by
    simp only [Fin.ext_iff, Fin.val_succ]; omega
  have h1' : (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1 + 1, by omega⟩ :=
    Fin.ext (by simp; omega)
  have h2' : (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1, by omega⟩ :=
    Fin.ext (by simp; omega)
  by_cases hc1 : j = ⟨p.1 - 1 + 1, by omega⟩
  · rw [hc1, h1']; simp only [↓reduceIte]
  · have hc1' : j.succ ≠ ⟨p.1 + 1, by omega⟩ := mt h1.mp hc1
    simp only [hc1, hc1', ↓reduceIte]
    by_cases hc2 : j = ⟨p.1 - 1, by omega⟩
    · rw [hc2, h2']; simp only [↓reduceIte]
    · have hc2' : j.succ ≠ ⟨p.1, by omega⟩ := mt h2.mp hc2
      simp only [hc2, hc2', ↓reduceIte]

theorem natWeightAdd_head_ne {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 ≠ 0) :
    natWeightAdd k p 0 = k 0 := by
  have h1 : (0 : Fin (m + 2)) ≠ ⟨p.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have h2 : (0 : Fin (m + 2)) ≠ ⟨p.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [natWeightAdd, h1, h2]

theorem natWeightSub_head_ne {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 ≠ 0) :
    natWeightSub k p 0 = k 0 := by
  have h1 : (0 : Fin (m + 2)) ≠ ⟨p.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have h2 : (0 : Fin (m + 2)) ≠ ⟨p.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [natWeightSub, h1, h2]

theorem natWeightAdd_zero_0 {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0) :
    natWeightAdd k p 0 = k 0 + 1 := by
  have h2 : (0 : Fin (m + 2)) = ⟨p.1, by omega⟩ := Fin.ext hp.symm
  simp [natWeightAdd, h2]

theorem natWeightAdd_zero_1 {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0) :
    natWeightAdd k p 1 = k 1 - 1 := by
  have h1 : (1 : Fin (m + 2)) = ⟨p.1 + 1, by omega⟩ := Fin.ext (by simp [hp])
  simp [natWeightAdd, h1]

theorem natWeightAdd_zero_tail {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0) :
    (fun j : Fin m ↦ natWeightAdd k p j.succ.succ) = fun j : Fin m ↦ k j.succ.succ := by
  funext j
  have h1 : j.succ.succ ≠ ⟨p.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp [hp] at this
  have h2 : j.succ.succ ≠ ⟨p.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp [hp] at this
  simp [natWeightAdd, h1, h2]

theorem natWeightSub_zero_0 {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0) :
    natWeightSub k p 0 = k 0 - 1 := by
  have h2 : (0 : Fin (m + 2)) = ⟨p.1, by omega⟩ := Fin.ext hp.symm
  simp [natWeightSub, h2]

theorem natWeightSub_zero_1 {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0) :
    natWeightSub k p 1 = k 1 + 1 := by
  have h1 : (1 : Fin (m + 2)) = ⟨p.1 + 1, by omega⟩ := Fin.ext (by simp [hp])
  simp [natWeightSub, h1]

theorem natWeightSub_zero_tail {m : ℕ} (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0) :
    (fun j : Fin m ↦ natWeightSub k p j.succ.succ) = fun j : Fin m ↦ k j.succ.succ := by
  funext j
  have h1 : j.succ.succ ≠ ⟨p.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp [hp] at this
  have h2 : j.succ.succ ≠ ⟨p.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp [hp] at this
  simp [natWeightSub, h1, h2]

/-- Single-rung raising ladder operator `id ⊗ repLadderF 1 ⊗ id` on `fundTensorObj hq n k`
at adjacent slots `(p, p + 1)`. -/
def repTensorLadderF {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)),
      fundTensorObj hq n k ⟶ fundTensorObj hq n (natWeightAdd k p)
  | 0, _, p => Fin.elim0 p
  | 1, _, p => Fin.elim0 p
  | m + 2, k, p =>
    if hp : p.1 = 0 then
      (α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (repLadderF hq n (k 0) (k 1) 1 ▷
        fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq n (k 0 + 1)) (fundObj hq n (k 1 - 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom ≫
      ((eqToIso (congrArg (fundObj hq n) (natWeightAdd_zero_0 k p hp).symm)).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq n) (natWeightAdd_zero_1 k p hp).symm)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightAdd_zero_tail k p hp).symm)).hom))
    else
      ((eqToIso (congrArg (fundObj hq n) (natWeightAdd_head_ne k p hp).symm)).hom ⊗ₘ
        (repTensorLadderF hq n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightAdd_tail k p hp).symm)).hom))

/-- Single-rung lowering ladder operator `id ⊗ repLadderE 1 ⊗ id` on `fundTensorObj hq n k`
at adjacent slots `(p, p + 1)`. -/
def repTensorLadderE {q : K} (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ {m : ℕ} (k : Fin m → ℕ) (p : Fin (m - 1)),
      fundTensorObj hq n k ⟶ fundTensorObj hq n (natWeightSub k p)
  | 0, _, p => Fin.elim0 p
  | 1, _, p => Fin.elim0 p
  | m + 2, k, p =>
    if hp : p.1 = 0 then
      (α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (repLadderE hq n (k 0) (k 1) 1 ▷
        fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq n (k 0 - 1)) (fundObj hq n (k 1 + 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom ≫
      ((eqToIso (congrArg (fundObj hq n) (natWeightSub_zero_0 k p hp).symm)).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq n) (natWeightSub_zero_1 k p hp).symm)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightSub_zero_tail k p hp).symm)).hom))
    else
      ((eqToIso (congrArg (fundObj hq n) (natWeightSub_head_ne k p hp).symm)).hom ⊗ₘ
        (repTensorLadderE hq n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightSub_tail k p hp).symm)).hom))

theorem repTensorLadderF_zero {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0) :
    repTensorLadderF hq n k p =
      (α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (repLadderF hq n (k 0) (k 1) 1 ▷
        fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq n (k 0 + 1)) (fundObj hq n (k 1 - 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom ≫
      ((eqToIso (congrArg (fundObj hq n) (natWeightAdd_zero_0 k p hp).symm)).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq n) (natWeightAdd_zero_1 k p hp).symm)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightAdd_zero_tail k p hp).symm)).hom)) := by
  simp only [repTensorLadderF, hp, ↓reduceDIte]; rfl

theorem repTensorLadderF_succ {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 ≠ 0) :
    repTensorLadderF hq n k p =
      ((eqToIso (congrArg (fundObj hq n) (natWeightAdd_head_ne k p hp).symm)).hom ⊗ₘ
        (repTensorLadderF hq n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightAdd_tail k p hp).symm)).hom)) := by
  simp only [repTensorLadderF, hp, ↓reduceDIte]; rfl

theorem repTensorLadderE_zero {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0) :
    repTensorLadderE hq n k p =
      (α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv ≫
      (repLadderE hq n (k 0) (k 1) 1 ▷
        fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ≫
      (α_ (fundObj hq n (k 0 - 1)) (fundObj hq n (k 1 + 1))
        (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom ≫
      ((eqToIso (congrArg (fundObj hq n) (natWeightSub_zero_0 k p hp).symm)).hom ⊗ₘ
        ((eqToIso (congrArg (fundObj hq n) (natWeightSub_zero_1 k p hp).symm)).hom ⊗ₘ
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightSub_zero_tail k p hp).symm)).hom)) := by
  simp only [repTensorLadderE, hp, ↓reduceDIte]; rfl

theorem repTensorLadderE_succ {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 ≠ 0) :
    repTensorLadderE hq n k p =
      ((eqToIso (congrArg (fundObj hq n) (natWeightSub_head_ne k p hp).symm)).hom ⊗ₘ
        (repTensorLadderE hq n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
          (eqToIso (congrArg (fundTensorObj hq n)
            (natWeightSub_tail k p hp).symm)).hom)) := by
  simp only [repTensorLadderE, hp, ↓reduceDIte]; rfl

private theorem invCount_erase_singleton_eq_filter_lt {n : ℕ} {T : Finset (Fin n)} {r : Fin n}
    (_hr : r ∈ T) : invCount (T.erase r) {r} = (T.filter (· < r)).card := by
  rw [invCount_singleton_right]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨hlt.ne, hx⟩, hlt⟩⟩

private theorem invCount_singleton_erase_eq_filter_gt {n : ℕ} {S : Finset (Fin n)} {r : Fin n}
    (_hr : r ∈ S) : invCount {r} (S.erase r) = (S.filter (r < ·)).card := by
  rw [invCount_singleton_left]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hx⟩, hlt⟩ ↦ ⟨hx, hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨⟨hlt.ne', hx⟩, hlt⟩⟩

private theorem hom_hom_map_ksmul {q : K} {n : ℕ}
    {X Y : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⟶ Y) (c : K) (x : X) :
    f.hom.hom (c • x) = c • f.hom.hom x :=
  (f.hom.hom.restrictScalars K).map_smul c x

private theorem eqToIso_fundObj_apply {q : K} (hq : q - q⁻¹ ≠ 0) {n a b : ℕ} (h : a = b)
    (S : SubsetCard n a) :
    (eqToIso (congrArg (fundObj hq n) h)).hom.hom.hom (fundVec S) =
      fundVec (hq := hq) ⟨S.1, S.2.trans h⟩ := by
  subst h; simp

private theorem tmul_smul_fundTensor {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {k : Fin (m + 1) → ℕ} (x : fundObj hq n (k 0)) (c : K)
    (y : fundTensorObj hq n (fun j ↦ k j.succ)) :
    (BialgebraModule.tmul K (UqSl K q n) x (c • y) : fundTensorObj hq n k) =
      c • (BialgebraModule.tmul K (UqSl K q n) x y : fundTensorObj hq n k) := by
  rw [BialgebraModule.tmul_smul]

private theorem tmul_smul_sum_fundTensor {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {k : Fin (m + 1) → ℕ} (x : fundObj hq n (k 0)) (c : K)
    {ι : Type*} (s : Finset ι) (g : ι → fundTensorObj hq n (fun j ↦ k j.succ)) :
    (BialgebraModule.tmul K (UqSl K q n) x (c • ∑ i ∈ s, g i) : fundTensorObj hq n k) =
      c • ∑ i ∈ s, (BialgebraModule.tmul K (UqSl K q n) x (g i) : fundTensorObj hq n k) := by
  rw [BialgebraModule.tmul_smul, BialgebraModule.tmul_sum]

private theorem eqToIso_fundTensorObj_smul_sum {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {k₁ k₂ : Fin m → ℕ} (h : k₁ = k₂) (c : K) {ι : Type*} (s : Finset ι)
    (d : ι → K) (g : ι → fundTensorObj hq n k₁) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom.hom.hom (c • ∑ i ∈ s, d i • g i) =
      c • ∑ i ∈ s, d i • (eqToIso (congrArg (fundTensorObj hq n) h)).hom.hom.hom (g i) := by
  subst h; simp

private theorem eqToIso_fundTensorObj_apply {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    {k k' : Fin m → ℕ} (h : k = k') (S : Fin m → Finset (Fin n)) (hS : ∀ j, (S j).card = k j) :
    (eqToIso (congrArg (fundTensorObj hq n) h)).hom.hom.hom (fundTensorBasis hq n S hS) =
      fundTensorBasis hq n S (fun j ↦ (hS j).trans (congrFun h j)) := by
  subst h; simp

private theorem sum_update_add_self {m : ℕ} (f : Fin m → ℕ) (j : Fin m) (v : ℕ) :
    (∑ r : Fin m, Function.update f j v r) + f j = (∑ r : Fin m, f r) + v := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
  have hrest : ∑ r ∈ Finset.univ.erase j, Function.update f j v r =
      ∑ r ∈ Finset.univ.erase j, f r :=
    Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.mem_erase.mp hr).1 v f
  rw [hrest]; omega

private theorem repTensorLadderF_basis_zero {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0)
    (S : Fin (m + 2) → Finset (Fin n)) (hS : ∀ j, (S j).card = k j)
    (hpos : 1 ≤ k ⟨p.1 + 1, by omega⟩) :
    let p0 : Fin (m + 2) := ⟨p.1, by omega⟩
    let p1 : Fin (m + 2) := ⟨p.1 + 1, by omega⟩
    (repTensorLadderF hq n k p).hom.hom (fundTensorBasis hq n S hS) =
      ((-1 : K) ^ (k p1 + 1)) • ∑ r ∈ (S p1 \ S p0).attach,
        ((-q) ^ (-(((S p1).filter (· < r.1)).card : ℤ)) * (-q) ^ (invCount (S p0) {r.1})) •
          fundTensorBasis hq n
            (Function.update (Function.update S p0 (insert r.1 (S p0))) p1 ((S p1).erase r.1))
            (fun j ↦ by
              have hr1 : r.1 ∈ S p1 := (mem_sdiff.mp r.2).1
              have hr0 : r.1 ∉ S p0 := (mem_sdiff.mp r.2).2
              simp only [natWeightAdd, Function.update_apply]
              split_ifs with h1 h2
              · subst h1; rw [card_erase_of_mem hr1, hS]
              · subst h2; rw [card_insert_of_notMem hr0, hS]
              · exact hS j) := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  have hp0 : (⟨p.1, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext hp
  have hp1 : (⟨p.1 + 1, by omega⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp [hp])
  have hk1 : 1 ≤ k 1 := by simpa [hp1] using hpos
  simp only [repTensorLadderF, hp, ↓reduceDIte, fundTensorBasis]
  change (((eqToIso (congrArg (fundObj hq n) (natWeightAdd_zero_0 k p hp).symm)).hom ⊗ₘ
    ((eqToIso (congrArg (fundObj hq n) (natWeightAdd_zero_1 k p hp).symm)).hom ⊗ₘ
      (eqToIso (congrArg (fundTensorObj hq n)
        (natWeightAdd_zero_tail k p hp).symm)).hom)) :
    fundObj hq n (k 0 + 1) ⊗ (fundObj hq n (k 1 - 1) ⊗
      fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ⟶
    fundObj hq n (natWeightAdd k p 0) ⊗ (fundObj hq n (natWeightAdd k p 1) ⊗
      fundTensorObj hq n (fun j : Fin m ↦ natWeightAdd k p j.succ.succ))).hom.hom
    ((α_ (fundObj hq n (k 0 + 1)) (fundObj hq n (k 1 - 1))
      (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom.hom.hom
      ((repLadderF hq n (k 0) (k 1) 1 ▷
        fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)).hom.hom
        ((α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
          (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv.hom.hom
          (BialgebraModule.tmul K (UqSl K q n) (fundVec ⟨S 0, hS 0⟩)
            (BialgebraModule.tmul K (UqSl K q n) (fundVec ⟨S 1, hS 1⟩)
              (fundTensorBasis hq n (fun j : Fin m ↦ S j.succ.succ)
                (fun j ↦ hS j.succ.succ))))))) = _
  rw [FiniteHopfModuleCat.associator_inv_tmul]
  have hw := FiniteHopfModuleCat.whiskerRight_tmul (repLadderF hq n (k 0) (k 1) 1)
    (BialgebraModule.tmul K (UqSl K q n) (fundVec ⟨S 0, hS 0⟩) (fundVec ⟨S 1, hS 1⟩))
    (fundTensorBasis hq n (fun j : Fin m ↦ S j.succ.succ) (fun j ↦ hS j.succ.succ))
  erw [hw]
  rw [repLadderF_one_fundVec hq hk1 ⟨S 0, hS 0⟩ ⟨S 1, hS 1⟩]
  erw [← BialgebraModule.smul_tmul', hom_hom_map_ksmul, hom_hom_map_ksmul]
  simp only [BialgebraModule.sum_tmul, map_sum]
  have hsign : (-1 : K) ^ (k 1 - 1) = (-1 : K) ^ (k ⟨p.1 + 1, by omega⟩ + 1) := by
    rw [hp1]
    have h2 : k 1 + 1 = (k 1 - 1) + 2 := by omega
    rw [h2, pow_add]; simp
  rw [hsign]
  congr 1
  · simp [hp]
  have hset : S ⟨p.1 + 1, by omega⟩ \ S ⟨p.1, by omega⟩ = S 1 \ S 0 := by
    rw [hp0, hp1]
  apply Finset.sum_bij
    (fun (r : ↥(S 1 \ S 0)) _ ↦ (⟨r.1, by rw [hset]; exact r.2⟩ :
      ↥(S ⟨p.1 + 1, by omega⟩ \ S ⟨p.1, by omega⟩)))
  · exact fun _ _ ↦ Finset.mem_attach _ _
  · exact fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · exact fun r _ ↦ ⟨⟨r.1, by rw [← hset]; exact r.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  · intro r _
    dsimp only
    erw [← BialgebraModule.smul_tmul', hom_hom_map_ksmul, hom_hom_map_ksmul]
    rw [FiniteHopfModuleCat.associator_hom_tmul]
    erw [FiniteHopfModuleCat.tensorHom_tmul, FiniteHopfModuleCat.tensorHom_tmul]
    rw [eqToIso_fundObj_apply hq (natWeightAdd_zero_0 k p hp).symm,
      eqToIso_fundObj_apply hq (natWeightAdd_zero_1 k p hp).symm,
      eqToIso_fundTensorObj_apply hq (natWeightAdd_zero_tail k p hp).symm]
    have hpow : (-q) ^ (-(invCount ((S 1).erase r.1) {r.1} : ℤ) +
          (invCount (S 0) {r.1} : ℤ)) =
        (-q) ^ (-(((S ⟨0 + 1, by omega⟩).filter (· < r.1)).card : ℤ)) *
          (-q) ^ (invCount (S ⟨0, by omega⟩) {r.1}) := by
      rw [zpow_add₀ (neg_ne_zero.mpr hq0), zpow_natCast,
        invCount_erase_singleton_eq_filter_lt (mem_sdiff.mp r.2).1]
      have h01 : (⟨0 + 1, by omega⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp)
      rw [h01]; rfl
    rw [hpow]
    congr 1

private theorem repTensorLadderF_basis {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) (hS : ∀ j, (S j).card = k j)
    (hpos : 1 ≤ k ⟨p.1 + 1, by omega⟩) :
    let p0 : Fin m := ⟨p.1, by omega⟩
    let p1 : Fin m := ⟨p.1 + 1, by omega⟩
    (repTensorLadderF hq n k p).hom.hom (fundTensorBasis hq n S hS) =
      ((-1 : K) ^ (k p1 + 1)) • ∑ r ∈ (S p1 \ S p0).attach,
        ((-q) ^ (-(((S p1).filter (· < r.1)).card : ℤ)) * (-q) ^ (invCount (S p0) {r.1})) •
          fundTensorBasis hq n
            (Function.update (Function.update S p0 (insert r.1 (S p0))) p1 ((S p1).erase r.1))
            (fun j ↦ by
              have hr1 : r.1 ∈ S p1 := (mem_sdiff.mp r.2).1
              have hr0 : r.1 ∉ S p0 := (mem_sdiff.mp r.2).2
              simp only [natWeightAdd, Function.update_apply]
              split_ifs with h1 h2
              · subst h1; rw [card_erase_of_mem hr1, hS]
              · subst h2; rw [card_insert_of_notMem hr0, hS]
              · exact hS j) := by
  revert k p S hS hpos
  induction m with
  | zero => intro _ p; exact Fin.elim0 p
  | succ m ih =>
    cases m with
    | zero => intro _ p; exact Fin.elim0 p
    | succ m =>
        intro k p S hS hpos
        by_cases hp : p.1 = 0
        · exact repTensorLadderF_basis_zero hq k p hp S hS hpos
        · simp only [repTensorLadderF, hp, ↓reduceDIte]
          change (((eqToIso (congrArg (fundObj hq n) (natWeightAdd_head_ne k p hp).symm)).hom ⊗ₘ
            (repTensorLadderF hq n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
              (eqToIso (congrArg (fundTensorObj hq n)
                (natWeightAdd_tail k p hp).symm)).hom)) :
            fundObj hq n (k 0) ⊗ fundTensorObj hq n (fun j ↦ k j.succ) ⟶
            fundObj hq n (natWeightAdd k p 0) ⊗
              fundTensorObj hq n (fun j ↦ natWeightAdd k p j.succ)).hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundVec ⟨S 0, hS 0⟩)
                (fundTensorBasis hq n (fun j ↦ S j.succ) (fun j ↦ hS j.succ))) = _
          rw [FiniteHopfModuleCat.tensorHom_tmul,
            eqToIso_fundObj_apply hq (natWeightAdd_head_ne k p hp).symm]
          change BialgebraModule.tmul K (UqSl K q n) _
            ((eqToIso (congrArg (fundTensorObj hq n) (natWeightAdd_tail k p hp).symm)).hom.hom.hom
              ((repTensorLadderF hq n (fun j ↦ k j.succ)
                ⟨p.1 - 1, by omega⟩).hom.hom _)) = _
          have hpos' : 1 ≤ (fun j : Fin (m + 1) ↦ k j.succ) ⟨(p.1 - 1) + 1, by omega⟩ := by
            have : (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1 + 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            simpa [this] using hpos
          have htail_eval :=
            (congrArg
              (eqToIso (congrArg (fundTensorObj hq n) (natWeightAdd_tail k p hp).symm)).hom.hom.hom
              (ih (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩
                (fun j ↦ S j.succ) (fun j ↦ hS j.succ) hpos')).trans
              (eqToIso_fundTensorObj_smul_sum hq (natWeightAdd_tail k p hp).symm _ _ _ _)
          refine (congrArg (BialgebraModule.tmul K (UqSl K q n) _) htail_eval).trans
            ((tmul_smul_sum_fundTensor (k := natWeightAdd k p) hq _ _ _ _).trans ?_)
          have hidx0 : (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hidx1 : (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1 + 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hkp : k (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ = k ⟨p.1 + 1, by omega⟩ := by
            rw [hidx1]
          refine congrArg₂ (· • ·) (by rw [hkp]) ?_
          have hset : S (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ \
              S (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ =
              S ⟨p.1 + 1, by omega⟩ \ S ⟨p.1, by omega⟩ := by
            rw [hidx0, hidx1]
          refine Finset.sum_bij (fun r _ ↦ ⟨r.1, hset ▸ r.2⟩)
            (fun _ _ ↦ Finset.mem_attach _ _)
            (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun r _ ↦ ⟨⟨r.1, hset.symm ▸ r.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
            (fun r _ ↦ ?_)
          dsimp only
          refine (tmul_smul_fundTensor (k := natWeightAdd k p) hq _ _ _).trans
            (congrArg₂ (· • ·) ?_ ?_)
          · have h1 : (S (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ).filter (· < r.1) =
                (S ⟨p.1 + 1, by omega⟩).filter (· < r.1) :=
              congrArg (fun T ↦ T.filter (· < r.1)) (congrArg S hidx1)
            have h2 : invCount (S (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ) {r.1} =
                invCount (S ⟨p.1, by omega⟩) {r.1} :=
              congrArg (fun T ↦ invCount T {r.1}) (congrArg S hidx0)
            rw [h1, h2]
          · refine (congrArg (BialgebraModule.tmul K (UqSl K q n) _)
              (eqToIso_fundTensorObj_apply hq (natWeightAdd_tail k p hp).symm _ _)).trans ?_
            have hupd : Fin.cons (S 0) (Function.update
                (Function.update (fun j ↦ S j.succ) ⟨p.1 - 1, by omega⟩
                  (insert r.1 (S (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ)))
                ⟨p.1 - 1 + 1, by omega⟩
                ((S (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ).erase r.1)) =
              Function.update (Function.update S ⟨p.1, by omega⟩ (insert r.1 (S ⟨p.1, by omega⟩)))
                ⟨p.1 + 1, by omega⟩ ((S ⟨p.1 + 1, by omega⟩).erase r.1) := by
              funext j
              refine Fin.cases ?_ (fun j' ↦ ?_) j
              · have ha : (0 : Fin (m + 2)) ≠ ⟨p.1 + 1, by omega⟩ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                have hb : (0 : Fin (m + 2)) ≠ ⟨p.1, by omega⟩ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [ha, hb]
              · simp only [Fin.cons_succ, Function.update_apply]
                have ha : (j'.succ = ⟨p.1 + 1, by omega⟩) ↔ (j' = ⟨p.1 - 1 + 1, by omega⟩) := by
                  simp only [Fin.ext_iff, Fin.val_succ]; omega
                have hb : (j'.succ = ⟨p.1, by omega⟩) ↔ (j' = ⟨p.1 - 1, by omega⟩) := by
                  simp only [Fin.ext_iff, Fin.val_succ]; omega
                by_cases h1 : j' = ⟨p.1 - 1 + 1, by omega⟩
                · simp only [h1, hidx1, ↓reduceIte]
                · have h1' : j'.succ ≠ ⟨p.1 + 1, by omega⟩ := mt ha.mp h1
                  simp only [h1', h1, ↓reduceIte]
                  by_cases h2 : j' = ⟨p.1 - 1, by omega⟩
                  · simp only [h2, hidx0, ↓reduceIte]
                  · have h2' : j'.succ ≠ ⟨p.1, by omega⟩ := mt hb.mp h2
                    simp only [h2', h2, ↓reduceIte]
            have hbas : ∀ (f1 f2 : Fin (m + 2) → Finset (Fin n)) (h : f1 = f2)
                (hf2 : ∀ j, (f2 j).card = natWeightAdd k p j),
                fundTensorBasis hq n f1 (fun j ↦ by rw [h]; exact hf2 j) =
                  fundTensorBasis hq n f2 hf2 := by
              intro f1 f2 h hf2; subst h; rfl
            exact hbas _ _ hupd _

/-- Action of `repTensorLadderF` on `fundTensorBasis` matches `qExtNMLadderE` via
`fundTensorToQExtNM`. -/
theorem fundTensorToQExtNM_repTensorLadderF {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) (p : Fin (m - 1)) {K_deg : ℕ}
    (hK : (∑ j : Fin m, k j) = K_deg)
    (hK' : (∑ j : Fin m, natWeightAdd k p j) = K_deg)
    (hpos : 1 ≤ k ⟨p.1 + 1, by omega⟩) (v : fundTensorObj hq n k) :
    fundTensorToQExtNM hq (natWeightAdd k p) hK' ((repTensorLadderF hq n k p).hom.hom v) =
      qExtNMLadderE q p (fundTensorToQExtNM hq k hK v) := by
  refine fundTensor_induction hq n
    (P := fun v ↦ fundTensorToQExtNM hq (natWeightAdd k p) hK'
      ((repTensorLadderF hq n k p).hom.hom v) = qExtNMLadderE q p (fundTensorToQExtNM hq k hK v))
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx]) (fun S hS ↦ ?_) v
  rw [repTensorLadderF_basis hq k p S hS hpos, map_smul, map_sum,
    fundTensorToQExtNM_basis, qExtNMLadderE_single]
  dsimp only
  congr 1
  · rw [hS]
  symm
  conv_lhs =>
    rw [← Finset.sum_filter_add_sum_filter_not (S ⟨p.1 + 1, by omega⟩).attach
      (fun r ↦ r.1 ∉ S ⟨p.1, by omega⟩)]
    arg 2
    rw [Finset.sum_eq_zero (fun r hr ↦ by
      have hmem : r.1 ∈ S ⟨p.1, by omega⟩ := by
        by_contra h; exact (Finset.mem_filter.mp hr).2 h
      simp [hmem])]
  rw [add_zero]
  refine Finset.sum_bij (fun r hr ↦ ⟨r.1, Finset.mem_sdiff.mpr ⟨r.2, (Finset.mem_filter.mp hr).2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun r _ ↦ ⟨⟨r.1, (Finset.mem_sdiff.mp r.2).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp r.2).2⟩, Subtype.ext rfl⟩)
    (fun r hr ↦ ?_)
  have hr0 : r.1 ∉ S ⟨p.1, by omega⟩ := (Finset.mem_filter.mp hr).2
  simp only [hr0, ↓reduceDIte, map_smul, fundTensorToQExtNM_basis]

private theorem repTensorLadderE_basis_zero {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin (m + 2) → ℕ) (p : Fin (m + 1)) (hp : p.1 = 0)
    (S : Fin (m + 2) → Finset (Fin n)) (hS : ∀ j, (S j).card = k j)
    (hpos : 1 ≤ k ⟨p.1, by omega⟩) :
    let p0 : Fin (m + 2) := ⟨p.1, by omega⟩
    let p1 : Fin (m + 2) := ⟨p.1 + 1, by omega⟩
    (repTensorLadderE hq n k p).hom.hom (fundTensorBasis hq n S hS) =
      ((-1 : K) ^ (k p0 + 1)) • ∑ r ∈ (S p0 \ S p1).attach,
        ((-q) ^ (-(((S p0).filter (r.1 < ·)).card : ℤ)) * (-q) ^ (invCount {r.1} (S p1))) •
          fundTensorBasis hq n
            (Function.update (Function.update S p0 ((S p0).erase r.1)) p1 (insert r.1 (S p1)))
            (fun j ↦ by
              have hr0 : r.1 ∈ S p0 := (mem_sdiff.mp r.2).1
              have hr1 : r.1 ∉ S p1 := (mem_sdiff.mp r.2).2
              simp only [natWeightSub, Function.update_apply]
              split_ifs with h1 h2
              · subst h1; rw [card_insert_of_notMem hr1, hS]
              · subst h2; rw [card_erase_of_mem hr0, hS]
              · exact hS j) := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  have hp0 : (⟨p.1, by omega⟩ : Fin (m + 2)) = 0 := Fin.ext hp
  have hp1 : (⟨p.1 + 1, by omega⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp [hp])
  have hk0 : 1 ≤ k 0 := by simpa [hp0] using hpos
  simp only [repTensorLadderE, hp, ↓reduceDIte, fundTensorBasis]
  change (((eqToIso (congrArg (fundObj hq n) (natWeightSub_zero_0 k p hp).symm)).hom ⊗ₘ
    ((eqToIso (congrArg (fundObj hq n) (natWeightSub_zero_1 k p hp).symm)).hom ⊗ₘ
      (eqToIso (congrArg (fundTensorObj hq n)
        (natWeightSub_zero_tail k p hp).symm)).hom)) :
    fundObj hq n (k 0 - 1) ⊗ (fundObj hq n (k 1 + 1) ⊗
      fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)) ⟶
    fundObj hq n (natWeightSub k p 0) ⊗ (fundObj hq n (natWeightSub k p 1) ⊗
      fundTensorObj hq n (fun j : Fin m ↦ natWeightSub k p j.succ.succ))).hom.hom
    ((α_ (fundObj hq n (k 0 - 1)) (fundObj hq n (k 1 + 1))
      (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).hom.hom.hom
      ((repLadderE hq n (k 0) (k 1) 1 ▷
        fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ)).hom.hom
        ((α_ (fundObj hq n (k 0)) (fundObj hq n (k 1))
          (fundTensorObj hq n (fun j : Fin m ↦ k j.succ.succ))).inv.hom.hom
          (BialgebraModule.tmul K (UqSl K q n) (fundVec ⟨S 0, hS 0⟩)
            (BialgebraModule.tmul K (UqSl K q n) (fundVec ⟨S 1, hS 1⟩)
              (fundTensorBasis hq n (fun j : Fin m ↦ S j.succ.succ)
                (fun j ↦ hS j.succ.succ))))))) = _
  rw [FiniteHopfModuleCat.associator_inv_tmul]
  have hw := FiniteHopfModuleCat.whiskerRight_tmul (repLadderE hq n (k 0) (k 1) 1)
    (BialgebraModule.tmul K (UqSl K q n) (fundVec ⟨S 0, hS 0⟩) (fundVec ⟨S 1, hS 1⟩))
    (fundTensorBasis hq n (fun j : Fin m ↦ S j.succ.succ) (fun j ↦ hS j.succ.succ))
  erw [hw]
  rw [repLadderE_one_fundVec hq hk0 ⟨S 0, hS 0⟩ ⟨S 1, hS 1⟩]
  erw [← BialgebraModule.smul_tmul', hom_hom_map_ksmul, hom_hom_map_ksmul]
  simp only [BialgebraModule.sum_tmul, map_sum]
  have hsign : (-1 : K) ^ (k 0 - 1) = (-1 : K) ^ (k ⟨p.1, by omega⟩ + 1) := by
    rw [hp0]
    have h2 : k 0 + 1 = (k 0 - 1) + 2 := by omega
    rw [h2, pow_add]; simp
  rw [hsign]
  congr 1
  · simp [hp]
  have hset : S ⟨p.1, by omega⟩ \ S ⟨p.1 + 1, by omega⟩ = S 0 \ S 1 := by
    rw [hp0, hp1]
  apply Finset.sum_bij
    (fun (r : ↥(S 0 \ S 1)) _ ↦ (⟨r.1, by rw [hset]; exact r.2⟩ :
      ↥(S ⟨p.1, by omega⟩ \ S ⟨p.1 + 1, by omega⟩)))
  · exact fun _ _ ↦ Finset.mem_attach _ _
  · exact fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · exact fun r _ ↦ ⟨⟨r.1, by rw [← hset]; exact r.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  · intro r _
    dsimp only
    erw [← BialgebraModule.smul_tmul', hom_hom_map_ksmul, hom_hom_map_ksmul]
    rw [FiniteHopfModuleCat.associator_hom_tmul]
    erw [FiniteHopfModuleCat.tensorHom_tmul, FiniteHopfModuleCat.tensorHom_tmul]
    rw [eqToIso_fundObj_apply hq (natWeightSub_zero_0 k p hp).symm,
      eqToIso_fundObj_apply hq (natWeightSub_zero_1 k p hp).symm,
      eqToIso_fundTensorObj_apply hq (natWeightSub_zero_tail k p hp).symm]
    have hpow : (-q) ^ (-(invCount {r.1} ((S 0).erase r.1) : ℤ) +
          (invCount {r.1} (S 1) : ℤ)) =
        (-q) ^ (-(((S ⟨0, by omega⟩).filter (r.1 < ·)).card : ℤ)) *
          (-q) ^ (invCount {r.1} (S ⟨0 + 1, by omega⟩)) := by
      rw [zpow_add₀ (neg_ne_zero.mpr hq0), zpow_natCast,
        invCount_singleton_erase_eq_filter_gt (mem_sdiff.mp r.2).1]
      have h01 : (⟨0 + 1, by omega⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp)
      rw [h01]; rfl
    rw [hpow]
    congr 1

private theorem repTensorLadderE_basis {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) (hS : ∀ j, (S j).card = k j)
    (hpos : 1 ≤ k ⟨p.1, by omega⟩) :
    let p0 : Fin m := ⟨p.1, by omega⟩
    let p1 : Fin m := ⟨p.1 + 1, by omega⟩
    (repTensorLadderE hq n k p).hom.hom (fundTensorBasis hq n S hS) =
      ((-1 : K) ^ (k p0 + 1)) • ∑ r ∈ (S p0 \ S p1).attach,
        ((-q) ^ (-(((S p0).filter (r.1 < ·)).card : ℤ)) * (-q) ^ (invCount {r.1} (S p1))) •
          fundTensorBasis hq n
            (Function.update (Function.update S p0 ((S p0).erase r.1)) p1 (insert r.1 (S p1)))
            (fun j ↦ by
              have hr0 : r.1 ∈ S p0 := (mem_sdiff.mp r.2).1
              have hr1 : r.1 ∉ S p1 := (mem_sdiff.mp r.2).2
              simp only [natWeightSub, Function.update_apply]
              split_ifs with h1 h2
              · subst h1; rw [card_insert_of_notMem hr1, hS]
              · subst h2; rw [card_erase_of_mem hr0, hS]
              · exact hS j) := by
  revert k p S hS hpos
  induction m with
  | zero => intro _ p; exact Fin.elim0 p
  | succ m ih =>
    cases m with
    | zero => intro _ p; exact Fin.elim0 p
    | succ m =>
        intro k p S hS hpos
        by_cases hp : p.1 = 0
        · exact repTensorLadderE_basis_zero hq k p hp S hS hpos
        · simp only [repTensorLadderE, hp, ↓reduceDIte]
          change (((eqToIso (congrArg (fundObj hq n) (natWeightSub_head_ne k p hp).symm)).hom ⊗ₘ
            (repTensorLadderE hq n (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩ ≫
              (eqToIso (congrArg (fundTensorObj hq n)
                (natWeightSub_tail k p hp).symm)).hom)) :
            fundObj hq n (k 0) ⊗ fundTensorObj hq n (fun j ↦ k j.succ) ⟶
            fundObj hq n (natWeightSub k p 0) ⊗
              fundTensorObj hq n (fun j ↦ natWeightSub k p j.succ)).hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundVec ⟨S 0, hS 0⟩)
                (fundTensorBasis hq n (fun j ↦ S j.succ) (fun j ↦ hS j.succ))) = _
          rw [FiniteHopfModuleCat.tensorHom_tmul,
            eqToIso_fundObj_apply hq (natWeightSub_head_ne k p hp).symm]
          change BialgebraModule.tmul K (UqSl K q n) _
            ((eqToIso (congrArg (fundTensorObj hq n) (natWeightSub_tail k p hp).symm)).hom.hom.hom
              ((repTensorLadderE hq n (fun j ↦ k j.succ)
                ⟨p.1 - 1, by omega⟩).hom.hom _)) = _
          have hpos' : 1 ≤ (fun j : Fin (m + 1) ↦ k j.succ) ⟨p.1 - 1, by omega⟩ := by
            have : (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1, by omega⟩ :=
              Fin.ext (by simp; omega)
            simpa [this] using hpos
          have htail_eval :=
            (congrArg
              (eqToIso (congrArg (fundTensorObj hq n) (natWeightSub_tail k p hp).symm)).hom.hom.hom
              (ih (fun j ↦ k j.succ) ⟨p.1 - 1, by omega⟩
                (fun j ↦ S j.succ) (fun j ↦ hS j.succ) hpos')).trans
              (eqToIso_fundTensorObj_smul_sum hq (natWeightSub_tail k p hp).symm _ _ _ _)
          refine (congrArg (BialgebraModule.tmul K (UqSl K q n) _) htail_eval).trans
            ((tmul_smul_sum_fundTensor (k := natWeightSub k p) hq _ _ _ _).trans ?_)
          have hidx0 : (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hidx1 : (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ = ⟨p.1 + 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          have hkp : k (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ = k ⟨p.1, by omega⟩ := by
            rw [hidx0]
          refine congrArg₂ (· • ·) (by rw [hkp]) ?_
          have hset : S (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ \
              S (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ =
              S ⟨p.1, by omega⟩ \ S ⟨p.1 + 1, by omega⟩ := by
            rw [hidx0, hidx1]
          refine Finset.sum_bij (fun r _ ↦ ⟨r.1, hset ▸ r.2⟩)
            (fun _ _ ↦ Finset.mem_attach _ _)
            (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun r _ ↦ ⟨⟨r.1, hset.symm ▸ r.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
            (fun r _ ↦ ?_)
          dsimp only
          refine (tmul_smul_fundTensor (k := natWeightSub k p) hq _ _ _).trans
            (congrArg₂ (· • ·) ?_ ?_)
          · have h1 : (S (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ).filter (r.1 < ·) =
                (S ⟨p.1, by omega⟩).filter (r.1 < ·) :=
              congrArg (fun T ↦ T.filter (r.1 < ·)) (congrArg S hidx0)
            have h2 : invCount {r.1} (S (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ) =
                invCount {r.1} (S ⟨p.1 + 1, by omega⟩) :=
              congrArg (fun T ↦ invCount {r.1} T) (congrArg S hidx1)
            rw [h1, h2]
          · refine (congrArg (BialgebraModule.tmul K (UqSl K q n) _)
              (eqToIso_fundTensorObj_apply hq (natWeightSub_tail k p hp).symm _ _)).trans ?_
            have hupd : Fin.cons (S 0) (Function.update
                (Function.update (fun j ↦ S j.succ) ⟨p.1 - 1, by omega⟩
                  ((S (⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succ).erase r.1))
                ⟨p.1 - 1 + 1, by omega⟩
                (insert r.1 (S (⟨p.1 - 1 + 1, by omega⟩ : Fin (m + 1)).succ))) =
              Function.update (Function.update S ⟨p.1, by omega⟩ ((S ⟨p.1, by omega⟩).erase r.1))
                ⟨p.1 + 1, by omega⟩ (insert r.1 (S ⟨p.1 + 1, by omega⟩)) := by
              funext j
              refine Fin.cases ?_ (fun j' ↦ ?_) j
              · have ha : (0 : Fin (m + 2)) ≠ ⟨p.1 + 1, by omega⟩ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                have hb : (0 : Fin (m + 2)) ≠ ⟨p.1, by omega⟩ := fun h ↦ by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp [ha, hb]
              · simp only [Fin.cons_succ, Function.update_apply]
                have ha : (j'.succ = ⟨p.1 + 1, by omega⟩) ↔ (j' = ⟨p.1 - 1 + 1, by omega⟩) := by
                  simp only [Fin.ext_iff, Fin.val_succ]; omega
                have hb : (j'.succ = ⟨p.1, by omega⟩) ↔ (j' = ⟨p.1 - 1, by omega⟩) := by
                  simp only [Fin.ext_iff, Fin.val_succ]; omega
                by_cases h1 : j' = ⟨p.1 - 1 + 1, by omega⟩
                · simp only [h1, hidx1, ↓reduceIte]
                · have h1' : j'.succ ≠ ⟨p.1 + 1, by omega⟩ := mt ha.mp h1
                  simp only [h1', h1, ↓reduceIte]
                  by_cases h2 : j' = ⟨p.1 - 1, by omega⟩
                  · simp only [h2, hidx0, ↓reduceIte]
                  · have h2' : j'.succ ≠ ⟨p.1, by omega⟩ := mt hb.mp h2
                    simp only [h2', h2, ↓reduceIte]
            have hbas : ∀ (f1 f2 : Fin (m + 2) → Finset (Fin n)) (h : f1 = f2)
                (hf2 : ∀ j, (f2 j).card = natWeightSub k p j),
                fundTensorBasis hq n f1 (fun j ↦ by rw [h]; exact hf2 j) =
                  fundTensorBasis hq n f2 hf2 := by
              intro f1 f2 h hf2; subst h; rfl
            exact hbas _ _ hupd _

/-- Action of `repTensorLadderE` on `fundTensorBasis` matches `qExtNMLadderF` via
`fundTensorToQExtNM`. -/
theorem fundTensorToQExtNM_repTensorLadderE {q : K} (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (k : Fin m → ℕ) (p : Fin (m - 1)) {K_deg : ℕ}
    (hK : (∑ j : Fin m, k j) = K_deg)
    (hK' : (∑ j : Fin m, natWeightSub k p j) = K_deg)
    (hpos : 1 ≤ k ⟨p.1, by omega⟩) (v : fundTensorObj hq n k) :
    fundTensorToQExtNM hq (natWeightSub k p) hK' ((repTensorLadderE hq n k p).hom.hom v) =
      qExtNMLadderF q p (fundTensorToQExtNM hq k hK v) := by
  refine fundTensor_induction hq n
    (P := fun v ↦ fundTensorToQExtNM hq (natWeightSub k p) hK'
      ((repTensorLadderE hq n k p).hom.hom v) = qExtNMLadderF q p (fundTensorToQExtNM hq k hK v))
    (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx]) (fun S hS ↦ ?_) v
  rw [repTensorLadderE_basis hq k p S hS hpos, map_smul, map_sum,
    fundTensorToQExtNM_basis, qExtNMLadderF_single]
  dsimp only
  congr 1
  · rw [hS]
  symm
  conv_lhs =>
    rw [← Finset.sum_filter_add_sum_filter_not (S ⟨p.1, by omega⟩).attach
      (fun r ↦ r.1 ∉ S ⟨p.1 + 1, by omega⟩)]
    arg 2
    rw [Finset.sum_eq_zero (fun r hr ↦ by
      have hmem : r.1 ∈ S ⟨p.1 + 1, by omega⟩ := by
        by_contra h; exact (Finset.mem_filter.mp hr).2 h
      simp [hmem])]
  rw [add_zero]
  refine Finset.sum_bij (fun r hr ↦ ⟨r.1, Finset.mem_sdiff.mpr ⟨r.2, (Finset.mem_filter.mp hr).2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun r _ ↦ ⟨⟨r.1, (Finset.mem_sdiff.mp r.2).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_sdiff.mp r.2).2⟩, Subtype.ext rfl⟩)
    (fun r hr ↦ ?_)
  have hr1 : r.1 ∉ S ⟨p.1 + 1, by omega⟩ := (Finset.mem_filter.mp hr).2
  simp only [hr1, ↓reduceDIte, map_smul, fundTensorToQExtNM_basis]

/-- `qExtNMDegDotAlgRep` commutes with `qExtNMDegUqSlAlgHom` for any `u` with `u - u⁻¹ ≠ 0`. -/
theorem qExtNMDegDotAlgRep_comm_uqSl {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (a : DotAlgRing K u (nBoundedSumFinset m n K_deg))
    (x : UqSl K (u : K) n) :
    qExtNMDegDotAlgRep hq n m K_deg a ∘ₗ qExtNMDegUqSlAlgHom hq n m K_deg x =
      qExtNMDegUqSlAlgHom hq n m K_deg x ∘ₗ qExtNMDegDotAlgRep hq n m K_deg a := by
  let S := nBoundedSumFinset m n K_deg
  let ρA := qExtNMDegDotAlgRep hq n m K_deg
  let ρU := qExtNMDegUqSlAlgHom hq n m K_deg
  have hgen : ∀ g : DotAlgGen m S,
      ρA (DotAlgRing.mkAlgHom (FreeAlgebra.ι K g)) ∘ₗ ρU x =
        ρU x ∘ₗ ρA (DotAlgRing.mkAlgHom (FreeAlgebra.ι K g)) := by
    intro g
    cases g with
    | idemp ν =>
      rw [show DotAlgRing.mkAlgHom (FreeAlgebra.ι K (.idemp ν)) = DotAlgRing.idemp u ν from rfl,
        show ρA (DotAlgRing.idemp u ν) = qExtNMWeightProj ν.1 from
          qExtNMDegDotAlgRep_idemp hq n m K_deg ν]
      have hnb := (mem_nBoundedSumFinset.mp ν.2).1
      let k : Fin m → ℕ := fun j ↦ (ν.1 j).toNat
      have hk_eq : (fun j : Fin m ↦ (k j : ℤ)) = ν.1 := by
        funext j; exact Int.toNat_of_nonneg (hnb j).1
      have hK : (∑ j : Fin m, k j) = K_deg := by
        have h1 := (mem_nBoundedSumFinset.mp ν.2).2
        rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
        calc (∑ j : Fin m, (k j : ℤ)) = weightSum ν.1 := by
              rw [weightSum]; exact Finset.sum_congr rfl fun j _ ↦ congrFun hk_eq j
          _ = (K_deg : ℤ) := h1
      apply LinearMap.ext; intro w
      simp only [LinearMap.comp_apply, ← hk_eq,
        ← fundTensorToQExtNM_comp_qExtNMToFundTensor hq k hK]
      rw [qExtNMToFundTensor_smul hq k hK, fundTensorToQExtNM_smul hq k hK]
    | genE p =>
      rw [show DotAlgRing.mkAlgHom (FreeAlgebra.ι K (.genE p)) = DotAlgRing.genE u p from rfl,
        show ρA (DotAlgRing.genE u p) = qExtNMLadderE (u : K) p from
          qExtNMDegDotAlgRep_genE hq n m K_deg p]
      refine Finsupp.lhom_ext' fun T ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      let k : Fin m → ℕ := fun j ↦ (T.1 j).card
      have hK : (∑ j : Fin m, k j) = K_deg := T.2
      have hT : Finsupp.single T (1 : K) =
          fundTensorToQExtNM hq k hK (fundTensorBasis hq n T.1 fun _ ↦ rfl) :=
        (fundTensorToQExtNM_basis hq hK T.1 fun _ ↦ rfl).symm
      rw [hT, ← fundTensorToQExtNM_smul hq k hK]
      by_cases hpos : 1 ≤ k ⟨p.1 + 1, by omega⟩
      · have hK' : (∑ j : Fin m, natWeightAdd k p j) = K_deg := by
          have hp01 : (⟨p.1, by omega⟩ : Fin m) ≠ ⟨p.1 + 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h1 := sum_update_add_self
            (Function.update k ⟨p.1, by omega⟩ (k ⟨p.1, by omega⟩ + 1))
            ⟨p.1 + 1, by omega⟩ (k ⟨p.1 + 1, by omega⟩ - 1)
          have h2 := sum_update_add_self k ⟨p.1, by omega⟩ (k ⟨p.1, by omega⟩ + 1)
          rw [Function.update_of_ne hp01.symm] at h1
          change (∑ j : Fin m, natWeightAdd k p j) + k ⟨p.1 + 1, by omega⟩ = _ at h1
          omega
        rw [← fundTensorToQExtNM_repTensorLadderF hq k p hK hK' hpos,
          ← fundTensorToQExtNM_repTensorLadderF hq k p hK hK' hpos,
          ← fundTensorToQExtNM_smul hq (natWeightAdd k p) hK']
        congr 1
        exact (repTensorLadderF hq n k p).hom.hom.map_smul x _
      · have hzero : ∀ v : fundTensorObj hq n k,
            qExtNMLadderE (u : K) p (fundTensorToQExtNM hq k hK v) = 0 := by
          intro v
          refine fundTensor_induction hq n
            (P := fun v ↦ qExtNMLadderE (u : K) p (fundTensorToQExtNM hq k hK v) = 0)
            (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
            (fun S' hS' ↦ ?_) v
          rw [fundTensorToQExtNM_basis, qExtNMLadderE_single]
          dsimp only
          have hemp : S' ⟨p.1 + 1, by omega⟩ = ∅ :=
            Finset.card_eq_zero.mp (by rw [hS']; omega)
          exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ by
            exfalso; have := r.2; simp [hemp] at this)
        rw [hzero, hzero, map_zero]
    | genF p =>
      rw [show DotAlgRing.mkAlgHom (FreeAlgebra.ι K (.genF p)) = DotAlgRing.genF u p from rfl,
        show ρA (DotAlgRing.genF u p) = qExtNMLadderF (u : K) p from
          qExtNMDegDotAlgRep_genF hq n m K_deg p]
      refine Finsupp.lhom_ext' fun T ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      let k : Fin m → ℕ := fun j ↦ (T.1 j).card
      have hK : (∑ j : Fin m, k j) = K_deg := T.2
      have hT : Finsupp.single T (1 : K) =
          fundTensorToQExtNM hq k hK (fundTensorBasis hq n T.1 fun _ ↦ rfl) :=
        (fundTensorToQExtNM_basis hq hK T.1 fun _ ↦ rfl).symm
      rw [hT, ← fundTensorToQExtNM_smul hq k hK]
      by_cases hpos : 1 ≤ k ⟨p.1, by omega⟩
      · have hK' : (∑ j : Fin m, natWeightSub k p j) = K_deg := by
          have hp01 : (⟨p.1, by omega⟩ : Fin m) ≠ ⟨p.1 + 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have h1 := sum_update_add_self
            (Function.update k ⟨p.1, by omega⟩ (k ⟨p.1, by omega⟩ - 1))
            ⟨p.1 + 1, by omega⟩ (k ⟨p.1 + 1, by omega⟩ + 1)
          have h2 := sum_update_add_self k ⟨p.1, by omega⟩ (k ⟨p.1, by omega⟩ - 1)
          rw [Function.update_of_ne hp01.symm] at h1
          change (∑ j : Fin m, natWeightSub k p j) + k ⟨p.1 + 1, by omega⟩ = _ at h1
          omega
        rw [← fundTensorToQExtNM_repTensorLadderE hq k p hK hK' hpos,
          ← fundTensorToQExtNM_repTensorLadderE hq k p hK hK' hpos,
          ← fundTensorToQExtNM_smul hq (natWeightSub k p) hK']
        congr 1
        exact (repTensorLadderE hq n k p).hom.hom.map_smul x _
      · have hzero : ∀ v : fundTensorObj hq n k,
            qExtNMLadderF (u : K) p (fundTensorToQExtNM hq k hK v) = 0 := by
          intro v
          refine fundTensor_induction hq n
            (P := fun v ↦ qExtNMLadderF (u : K) p (fundTensorToQExtNM hq k hK v) = 0)
            (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ hx ↦ by simp [hx])
            (fun S' hS' ↦ ?_) v
          rw [fundTensorToQExtNM_basis, qExtNMLadderF_single]
          dsimp only
          have hemp : S' ⟨p.1, by omega⟩ = ∅ :=
            Finset.card_eq_zero.mp (by rw [hS']; omega)
          exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ ↦ by
            exfalso; have := r.2; simp [hemp] at this)
        rw [hzero, hzero, map_zero]
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (DotAlgRel (R := K) u S) a
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    have hr : ρA (DotAlgRing.mkAlgHom (algebraMap K _ r)) = algebraMap K _ r := by
      rw [AlgHom.commutes, AlgHom.commutes]
    change ρA (DotAlgRing.mkAlgHom (algebraMap K _ r)) * ρU x =
      ρU x * ρA (DotAlgRing.mkAlgHom (algebraMap K _ r))
    rw [hr, Algebra.commutes]
  | grade1 g => exact hgen g
  | mul y₁ y₂ ih1 ih2 =>
    rw [map_mul, map_mul]
    change (ρA _ * ρA _) * ρU x = ρU x * (ρA _ * ρA _)
    rw [mul_assoc,
      show ρA (DotAlgRing.mkAlgHom y₂) * ρU x = ρU x * ρA (DotAlgRing.mkAlgHom y₂) from ih2,
      ← mul_assoc,
      show ρA (DotAlgRing.mkAlgHom y₁) * ρU x = ρU x * ρA (DotAlgRing.mkAlgHom y₁) from ih1,
      mul_assoc]
  | add y₁ y₂ ih1 ih2 =>
    rw [map_add, map_add]
    change (ρA _ + ρA _) * ρU x = ρU x * (ρA _ + ρA _)
    rw [add_mul, mul_add,
      show ρA (DotAlgRing.mkAlgHom y₁) * ρU x = ρU x * ρA (DotAlgRing.mkAlgHom y₁) from ih1,
      show ρA (DotAlgRing.mkAlgHom y₂) * ρU x = ρU x * ρA (DotAlgRing.mkAlgHom y₂) from ih2]

end TensorLadders

end Papers.arxiv_1210_6437
