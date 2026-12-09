/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweBasis

import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Commuting $U_q(\mathfrak{gl}_m)$ and $U_q(\mathfrak{sl}_n)$ Actions and Lemma 4.2.3

Constructs the commuting actions of $U_q(\mathfrak{gl}_m)$ and $U_q(\mathfrak{gl}_n)$ (hence
$U_q(\mathfrak{sl}_n)$) on $\bigwedge_q^\bullet(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ via
twisted derivations (`Matrix (Fin 2) (Fin 2)` lifts on `BZExtAlg`), proves **Lemma 4.2.3**
(`lem:Eaction` of Cautis–Kamnitzer–Morrison, `arXiv:1210.6437v4`), and induces the commuting
`DotAlgRing` bimodule representations `qExtNMDegDotAlgRep` and `qExtNMDegDualDotAlgRep` on
`QExtNMDeg K n m K_deg`.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Twisted Derivations and $U_q(\mathfrak{gl}_m)$ Relations on `BZExtAlg` -/

section TwistedDerivations

variable {K : Type u} [Field K]

/-- Weight scaling automorphism $L_c^{\varepsilon}$ on `BZExtAlg K q n m` sending
$z_{i,j} \mapsto q^{\varepsilon \delta_{j, c}} z_{i,j}$. -/
def bzActLPowHom (q : K) (_hq0 : q ≠ 0) {n m : ℕ} (c : Fin m) (s : ℤ) :
    BZExtAlg K q n m →ₐ[K] BZExtAlg K q n m :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun p : Fin n × Fin m ↦
      (if p.snd = c then q ^ s else 1) • bzGen q p.fst p.snd, by
    intro a b hr
    cases hr with
    | sq_zero i j =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, smul_mul_assoc, mul_smul_comm,
        bzGen_sq_zero, smul_zero]
    | @same_col i l hil j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, smul_mul_assoc, mul_smul_comm]
      rw [bzGen_same_col q hil j, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    | @same_row i j p hjp =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, smul_mul_assoc, mul_smul_comm]
      rw [bzGen_same_row q i hjp, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    | @lt_lt i l j p hil hjp =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, smul_mul_assoc, mul_smul_comm]
      rw [bzGen_lt_lt q hil hjp, smul_neg, smul_neg, smul_smul, smul_smul]
      congr 2; ring
    | @lt_gt i l j p hil hjp =>
      simp only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply, smul_mul_assoc,
        mul_smul_comm]
      rw [bzGen_lt_gt q hil hjp, smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul,
        smul_smul, smul_smul, smul_smul, smul_smul]
      have h1 : (if j = c then q ^ s else 1) * (if p = c then q ^ s else 1) =
          (if p = c then q ^ s else 1) * (if j = c then q ^ s else 1) := mul_comm _ _
      rw [h1]; congr 2; ring⟩

@[simp] theorem bzActLPowHom_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m) (s : ℤ)
    (i : Fin n) (j : Fin m) :
    bzActLPowHom q hq0 c s (bzGen q i j) = (if j = c then q ^ s else 1) • bzGen q i j := by
  simp [bzActLPowHom, bzGen_eq]

/-- Algebra automorphism $L_c$ on `BZExtAlg K q n m`. -/
def bzActL (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  AlgEquiv.ofAlgHom (bzActLPowHom q hq0 c 1) (bzActLPowHom q hq0 c (-1))
    (by
      apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Function.comp_apply, ← bzGen_eq,
        bzActLPowHom_bzGen, map_smul, smul_smul]
      split_ifs <;> simp [hq0])
    (by
      apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Function.comp_apply, ← bzGen_eq,
        bzActLPowHom_bzGen, map_smul, smul_smul]
      split_ifs <;> simp [hq0])

@[simp] theorem bzActL_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (c : Fin m)
    (i : Fin n) (j : Fin m) :
    bzActL q hq0 c (bzGen q i j) = (if j = c then q else 1) • bzGen q i j := by
  simp only [bzActL, AlgEquiv.ofAlgHom_apply, bzActLPowHom_bzGen, zpow_one]

/-- Algebra automorphism $K_p = L_p L_{p+1}^{-1}$ on `BZExtAlg K q n m`. -/
def bzActK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  (bzActL q hq0 ⟨p.val + 1, by omega⟩).symm.trans (bzActL q hq0 ⟨p.val, by omega⟩)

/-- Inverse Cartan automorphism $K_p^{-1}$ on `BZExtAlg K q n m`. -/
def bzActKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  (bzActK q hq0 p).symm

/-- Scalar factor of $K_p$ on column `j`. -/
def bzKScale (q : K) {m : ℕ} (p : Fin (m - 1)) (j : Fin m) : K :=
  if j.val = p.val then q else if j.val = p.val + 1 then q⁻¹ else 1

theorem bzKScale_eq (q : K) {m : ℕ} (p : Fin (m - 1)) (j : Fin m) :
    bzKScale q p j = if j.val = p.val then q else if j.val = p.val + 1 then q⁻¹ else 1 := by rfl

@[simp] theorem bzKScale_left (q : K) {m : ℕ} (p : Fin (m - 1)) :
    bzKScale q p ⟨p.val, by omega⟩ = q := by
  simp [bzKScale]

@[simp] theorem bzKScale_right (q : K) {m : ℕ} (p : Fin (m - 1)) :
    bzKScale q p ⟨p.val + 1, by omega⟩ = q⁻¹ := by
  simp [bzKScale]

theorem bzKScale_other (q : K) {m : ℕ} (p : Fin (m - 1)) (j : Fin m)
    (h0 : j.val ≠ p.val) (h1 : j.val ≠ p.val + 1) :
    bzKScale q p j = 1 := by
  simp [bzKScale, h0, h1]

theorem bzActK_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (i : Fin n) (j : Fin m) :
    bzActK q hq0 p (bzGen q i j) = bzKScale q p j • bzGen q i j := by
  simp only [bzActK, AlgEquiv.trans_apply, bzActL, AlgEquiv.ofAlgHom_symm_apply,
    AlgEquiv.ofAlgHom_apply, bzActLPowHom_bzGen, map_smul, smul_smul, bzKScale, zpow_one,
    zpow_neg_one]
  by_cases h0 : j.val = p.val
  · have hEq0 : j = ⟨p.val, by omega⟩ := Fin.ext h0
    simp [hEq0]
  · by_cases h1 : j.val = p.val + 1
    · have hEq1 : j = ⟨p.val + 1, by omega⟩ := Fin.ext h1
      simp [hEq1]
    · have hNe0 : j ≠ ⟨p.val, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      have hNe1 : j ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      simp [h0, h1, hNe0, hNe1]

theorem bzActKInv_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (i : Fin n) (j : Fin m) :
    bzActKInv q hq0 p (bzGen q i j) = (bzKScale q p j)⁻¹ • bzGen q i j := by
  simp only [bzActKInv, bzActK, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, bzActL,
    AlgEquiv.ofAlgHom_symm_apply, AlgEquiv.ofAlgHom_apply, bzActLPowHom_bzGen, map_smul,
    smul_smul, bzKScale, zpow_one, zpow_neg_one]
  by_cases h0 : j.val = p.val
  · have hEq0 : j = ⟨p.val, by omega⟩ := Fin.ext h0
    simp [hEq0]
  · by_cases h1 : j.val = p.val + 1
    · have hEq1 : j = ⟨p.val + 1, by omega⟩ := Fin.ext h1
      simp [hEq1]
    · have hNe0 : j ≠ ⟨p.val, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      have hNe1 : j ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
      simp [h0, h1, hNe0, hNe1]

/-- Helper for constructing an upper-triangular $2 \times 2$ matrix over `BZExtAlg K q n m`. -/
def utMat {A : Type*} [Zero A] (a b d : A) : Matrix (Fin 2) (Fin 2) A :=
  !![a, b; 0, d]

theorem utMat_mul {A : Type*} [NonUnitalNonAssocSemiring A] (a₁ b₁ d₁ a₂ b₂ d₂ : A) :
    utMat a₁ b₁ d₁ * utMat a₂ b₂ d₂ = utMat (a₁ * a₂) (a₁ * b₂ + b₁ * d₂) (d₁ * d₂) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [utMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem utMat_add {A : Type*} [AddMonoid A] (a₁ b₁ d₁ a₂ b₂ d₂ : A) :
    utMat a₁ b₁ d₁ + utMat a₂ b₂ d₂ = utMat (a₁ + a₂) (b₁ + b₂) (d₁ + d₂) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [utMat]

theorem utMat_neg {A : Type*} [AddGroup A] (a b d : A) :
    -utMat a b d = utMat (-a) (-b) (-d) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [utMat]

theorem utMat_smul {R A : Type*} [AddMonoid A] [SMulZeroClass R A] (c : R) (a b d : A) :
    c • utMat a b d = utMat (c • a) (c • b) (c • d) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [utMat]

theorem utMat_zero {A : Type*} [Zero A] : (utMat (0 : A) 0 0) = 0 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [utMat]

/-- $2 \times 2$ upper-triangular algebra hom lifting the $(1, K_p)$-derivation $E_p$ on
`BZExtAlg K q n m`. -/
def bzActEMat (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    BZExtAlg K q n m →ₐ[K] Matrix (Fin 2) (Fin 2) (BZExtAlg K q n m) :=
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  let eGen : Fin n → Fin m → BZExtAlg K q n m :=
    fun i j ↦ if j = p1 then bzGen q i p0 else 0
  let kGen : Fin m → K := fun j ↦ bzKScale q p j
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun ij : Fin n × Fin m ↦
      utMat (bzGen q ij.fst ij.snd) (eGen ij.fst ij.snd) (kGen ij.snd • bzGen q ij.fst ij.snd), by
    have hk_p0 : kGen p0 = q := by simp [kGen, bzKScale, p0]
    have hk_p1 : kGen p1 = q⁻¹ := by
      simp [kGen, bzKScale, p1]
    have hk_other : ∀ j : Fin m, j ≠ p0 → j ≠ p1 → kGen j = 1 := by
      intro j h0 h1
      have hv0 : j.val ≠ p.val := fun h ↦ h0 (Fin.ext h)
      have hv1 : j.val ≠ p.val + 1 := fun h ↦ h1 (Fin.ext h)
      simp [kGen, bzKScale, hv0, hv1]
    have hp01 : p0 < p1 := Fin.mk_lt_mk.mpr (by omega)
    intro a b hr
    cases hr with
    | sq_zero i j =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, utMat_mul, ← utMat_zero,
        smul_mul_assoc, mul_smul_comm, bzGen_sq_zero, smul_zero]
      congr 1
      by_cases hj : j = p1
      · subst hj
        simp only [eGen, ↓reduceIte, hk_p1]
        have hsr := bzGen_same_row (K := K) q i hp01
        calc bzGen q i p1 * bzGen q i p0 + q⁻¹ • (bzGen q i p0 * bzGen q i p1)
            = bzGen q i p1 * bzGen q i p0 + q⁻¹ • ((-q) • (bzGen q i p1 * bzGen q i p0)) := by
              rw [hsr]
          _ = bzGen q i p1 * bzGen q i p0 + (-1 : K) • (bzGen q i p1 * bzGen q i p0) := by
              rw [smul_smul]; congr 2; field_simp [hq0]
          _ = 0 := by simp
      · simp [eGen, hj]
    | @same_col i l hil j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, utMat_mul, utMat_smul,
        smul_mul_assoc, mul_smul_comm]
      congr 1
      · exact bzGen_same_col q hil j
      · by_cases hj : j = p1
        · subst hj
          simp only [eGen, ↓reduceIte, hk_p1, smul_add, smul_smul]
          rw [bzGen_lt_gt q hil hp01, bzGen_lt_lt q hil hp01]
          have hq1 : (-q) * q⁻¹ = -1 := by field_simp [hq0]
          rw [hq1, neg_one_smul]
          calc -(bzGen (K := K) q l p0 * bzGen q i p1) +
                (q - q⁻¹) • -(bzGen q l p1 * bzGen q i p0) +
                q⁻¹ • -(bzGen q l p1 * bzGen q i p0)
              = -(bzGen q l p0 * bzGen q i p1) +
                ((q - q⁻¹) + q⁻¹) • -(bzGen q l p1 * bzGen q i p0) := by
                rw [add_assoc, ← add_smul]
            _ = (-q) • (bzGen q l p1 * bzGen q i p0) + -(bzGen q l p0 * bzGen q i p1) := by
                rw [show (q - q⁻¹) + q⁻¹ = q by ring, smul_neg, ← neg_smul]; abel
        · simp [eGen, hj]
      · rw [bzGen_same_col q hil j, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring
    | @same_row i j r hjr =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, utMat_mul, utMat_smul,
        smul_mul_assoc, mul_smul_comm]
      congr 1
      · exact bzGen_same_row q i hjr
      · by_cases hj : j = p1
        · subst hj
          have hrne : r ≠ p1 := ne_of_gt hjr
          have hrne0 : r ≠ p0 := ne_of_gt (lt_trans hp01 hjr)
          have hkr : kGen r = 1 := hk_other r hrne0 hrne
          simp only [eGen, ↓reduceIte, hrne, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
            hkr, one_smul]
          exact bzGen_same_row q i (lt_trans hp01 hjr)
        · by_cases hr : r = p1
          · subst hr
            by_cases hj0 : j = p0
            · subst hj0
              simp only [eGen, hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero,
                hk_p0, bzGen_sq_zero]
            · have hkj : kGen j = 1 := hk_other j hj0 hj
              have hjlt0 : j < p0 := by
                have h1 : j.val < p.val + 1 := hjr
                have h2 : j.val ≠ p.val := fun h ↦ hj0 (Fin.ext h)
                exact Fin.mk_lt_mk.mpr (by omega)
              simp only [eGen, hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
                hkj, one_smul]
              exact bzGen_same_row q i hjlt0
          · simp [eGen, hj, hr]
      · rw [bzGen_same_row q i hjr, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring
    | @lt_lt i l j r hil hjr =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, utMat_mul, utMat_neg,
        smul_mul_assoc, mul_smul_comm]
      congr 1
      · exact bzGen_lt_lt q hil hjr
      · by_cases hj : j = p1
        · subst hj
          have hrne : r ≠ p1 := ne_of_gt hjr
          have hrne0 : r ≠ p0 := ne_of_gt (lt_trans hp01 hjr)
          have hkr : kGen r = 1 := hk_other r hrne0 hrne
          simp only [eGen, ↓reduceIte, hrne, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
            hkr, one_smul]
          exact bzGen_lt_lt q hil (lt_trans hp01 hjr)
        · by_cases hr : r = p1
          · subst hr
            by_cases hj0 : j = p0
            · subst hj0
              simp only [eGen, hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
                hk_p0, ← neg_smul]
              exact bzGen_same_col q hil p0
            · have hkj : kGen j = 1 := hk_other j hj0 hj
              have hjlt0 : j < p0 := by
                have h1 : j.val < p.val + 1 := hjr
                have h2 : j.val ≠ p.val := fun h ↦ hj0 (Fin.ext h)
                exact Fin.mk_lt_mk.mpr (by omega)
              simp only [eGen, hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
                hkj, one_smul]
              exact bzGen_lt_lt q hil hjlt0
          · simp [eGen, hj, hr]
      · rw [bzGen_lt_lt q hil hjr, smul_neg, smul_neg, smul_smul, smul_smul]
        congr 2; ring
    | @lt_gt i l j r hil hjr =>
      simp only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply, utMat_mul,
        utMat_add, utMat_neg, utMat_smul, smul_mul_assoc, mul_smul_comm]
      congr 1
      · exact bzGen_lt_gt q hil hjr
      · by_cases hr : r = p1
        · subst hr
          have hjne : j ≠ p1 := ne_of_gt hjr
          have hjne0 : j ≠ p0 := ne_of_gt (lt_trans hp01 hjr)
          have hkj : kGen j = 1 := hk_other j hjne0 hjne
          simp only [eGen, ↓reduceIte, hjne, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
            hkj, one_smul]
          exact bzGen_lt_gt q hil (lt_trans hp01 hjr)
        · by_cases hj : j = p1
          · subst hj
            by_cases hr0 : r = p0
            · subst hr0
              simp only [eGen, hr, ↓reduceIte, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
                hk_p0]
              have hsc := bzGen_same_col (K := K) q hil p0
              have hrev : -(bzGen (K := K) q l p0 * bzGen q i p0) =
                  q⁻¹ • (bzGen q i p0 * bzGen q l p0) := by
                rw [hsc, smul_smul]
                have h1 : q⁻¹ * (-q) = -1 := by field_simp [hq0]
                rw [h1, neg_one_smul]
              rw [hrev, ← add_smul]
              congr 1; ring
            · have hkr : kGen r = 1 := hk_other r hr0 hr
              have hrlt0 : r < p0 := by
                have h1 : r.val < p.val + 1 := hjr
                have h2 : r.val ≠ p.val := fun h ↦ hr0 (Fin.ext h)
                exact Fin.mk_lt_mk.mpr (by omega)
              simp only [eGen, hr, ↓reduceIte, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
                hkr, one_smul]
              exact bzGen_lt_gt q hil hrlt0
          · simp [eGen, hj, hr]
      · rw [bzGen_lt_gt q hil hjr, smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul,
          smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : kGen j * kGen r = kGen r * kGen j := mul_comm _ _
        rw [h1]; congr 2; ring⟩

/-- Raising operator $E_p \in U_q(\mathfrak{gl}_m)$ on `BZExtAlg K q n m`, extracted from the
$(0, 1)$-entry of `bzActEMat`. -/
def bzActE (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    Module.End K (BZExtAlg K q n m) where
  toFun x := bzActEMat q hq0 p x 0 1
  map_add' x y := by simp
  map_smul' c x := by simp

theorem bzActEMat_entries (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActEMat q hq0 p x = utMat x (bzActE q hq0 p x) (bzActK q hq0 p x) := by
  have h00 : ∀ y : BZExtAlg K q n m, bzActEMat q hq0 p y 0 0 = y := by
    intro y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) y
    induction z using FreeAlgebra.induction with
    | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 ij => simp [bzActEMat, bzGen_eq, utMat]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul z₁ z₂ h₁ h₂ =>
      have h10 : ∀ w : BZExtAlg K q n m, bzActEMat q hq0 p w 1 0 = 0 := by
        intro w
        obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) w
        induction u using FreeAlgebra.induction with
        | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
        | grade1 ij => simp [bzActEMat, utMat]
        | add u₁ u₂ hu₁ hu₂ => simp [map_add, hu₁, hu₂]
        | mul u₁ u₂ hu₁ hu₂ =>
          simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hu₁, hu₂]
      simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, h10]
  have h10 : ∀ y : BZExtAlg K q n m, bzActEMat q hq0 p y 1 0 = 0 := by
    intro y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) y
    induction z using FreeAlgebra.induction with
    | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 ij => simp [bzActEMat, utMat]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul z₁ z₂ h₁ h₂ => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]
  have h11 : ∀ y : BZExtAlg K q n m, bzActEMat q hq0 p y 1 1 = bzActK q hq0 p y := by
    intro y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) y
    induction z using FreeAlgebra.induction with
    | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 ij =>
      rcases ij with ⟨i, j⟩
      rw [← bzGen_eq, bzActK_bzGen]
      simp [bzActEMat, bzGen_eq, utMat]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul z₁ z₂ h₁ h₂ => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, h10]
  ext r c
  fin_cases r <;> fin_cases c
  · exact h00 x
  · rfl
  · exact h10 x
  · exact h11 x

@[simp] theorem bzActE_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (i : Fin n) (j : Fin m) :
    bzActE q hq0 p (bzGen q i j) =
      if j = ⟨p.val + 1, by omega⟩ then bzGen q i ⟨p.val, by omega⟩ else 0 := by
  simp [bzActE, bzActEMat, bzGen_eq, utMat]

@[simp] theorem bzActE_one (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    bzActE q hq0 p (1 : BZExtAlg K q n m) = 0 := by
  simp [bzActE]

theorem bzActE_mul (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (x y : BZExtAlg K q n m) :
    bzActE q hq0 p (x * y) = bzActE q hq0 p x * bzActK q hq0 p y + x * bzActE q hq0 p y := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (BZExtAlg K q n m) ↦ M 0 1)
    (map_mul (bzActEMat q hq0 p) x y)
  rw [bzActEMat_entries q hq0 p x, bzActEMat_entries q hq0 p y, utMat_mul] at h
  simpa [bzActE, utMat, add_comm] using h

/-- $2 \times 2$ upper-triangular algebra hom lifting the $(K_p^{-1}, 1)$-derivation $F_p$ on
`BZExtAlg K q n m`. -/
def bzActFMat (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    BZExtAlg K q n m →ₐ[K] Matrix (Fin 2) (Fin 2) (BZExtAlg K q n m) :=
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  let fGen : Fin n → Fin m → BZExtAlg K q n m :=
    fun i j ↦ if j = p0 then bzGen q i p1 else 0
  let kInvGen : Fin m → K := fun j ↦ (bzKScale q p j)⁻¹
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun ij : Fin n × Fin m ↦
      utMat (kInvGen ij.snd • bzGen q ij.fst ij.snd)
        (fGen ij.fst ij.snd) (bzGen q ij.fst ij.snd), by
    have hk_p0 : kInvGen p0 = q⁻¹ := by simp [kInvGen, bzKScale, p0]
    have hk_p1 : kInvGen p1 = q := by
      simp [kInvGen, bzKScale, p1]
    have hk_other : ∀ j : Fin m, j ≠ p0 → j ≠ p1 → kInvGen j = 1 := by
      intro j h0 h1
      have hv0 : j.val ≠ p.val := fun h ↦ h0 (Fin.ext h)
      have hv1 : j.val ≠ p.val + 1 := fun h ↦ h1 (Fin.ext h)
      simp [kInvGen, bzKScale, hv0, hv1]
    have hp01 : p0 < p1 := Fin.mk_lt_mk.mpr (by omega)
    intro a b hr
    cases hr with
    | sq_zero i j =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, utMat_mul, ← utMat_zero,
        smul_mul_assoc, mul_smul_comm, bzGen_sq_zero, smul_zero]
      congr 1
      by_cases hj : j = p0
      · subst hj
        simp only [fGen, ↓reduceIte, hk_p0]
        have hsr := bzGen_same_row (K := K) q i hp01
        rw [hsr, smul_smul]
        have h1 : q⁻¹ * (-q) = -1 := by field_simp [hq0]
        rw [h1, neg_one_smul, neg_add_cancel]
      · simp [fGen, hj]
    | @same_col i l hil j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, utMat_mul, utMat_smul,
        smul_mul_assoc, mul_smul_comm]
      congr 1
      · rw [bzGen_same_col q hil j, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring
      · by_cases hj : j = p0
        · subst hj
          simp only [fGen, ↓reduceIte, hk_p0, smul_add, smul_smul]
          rw [bzGen_lt_gt q hil hp01, bzGen_lt_lt q hil hp01]
          have hq1 : (-q) * q⁻¹ = -1 := by field_simp [hq0]
          rw [hq1, neg_one_smul]
          calc q⁻¹ • -(bzGen (K := K) q l p1 * bzGen q i p0) +
                (-(bzGen q l p0 * bzGen q i p1) +
                  (q - q⁻¹) • -(bzGen q l p1 * bzGen q i p0))
              = -(bzGen q l p0 * bzGen q i p1) +
                (q⁻¹ + (q - q⁻¹)) • -(bzGen q l p1 * bzGen q i p0) := by
                rw [add_smul]; abel
            _ = -(bzGen q l p0 * bzGen q i p1) + (-q) • (bzGen q l p1 * bzGen q i p0) := by
                rw [show q⁻¹ + (q - q⁻¹) = q by ring, smul_neg, ← neg_smul]
        · simp [fGen, hj]
      · exact bzGen_same_col q hil j
    | @same_row i j r hjr =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, utMat_mul, utMat_smul,
        smul_mul_assoc, mul_smul_comm]
      congr 1
      · rw [bzGen_same_row q i hjr, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring
      · by_cases hr : r = p0
        · subst hr
          have hjne : j ≠ p0 := ne_of_lt hjr
          have hjne1 : j ≠ p1 := ne_of_lt (lt_trans hjr hp01)
          have hkj : kInvGen j = 1 := hk_other j hjne hjne1
          simp only [fGen, ↓reduceIte, hjne, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
            hkj, one_smul]
          exact bzGen_same_row q i (lt_trans hjr hp01)
        · by_cases hj : j = p0
          · subst hj
            by_cases hr1 : r = p1
            · subst hr1
              simp only [fGen, hr, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero,
                hk_p1, bzGen_sq_zero]
            · have hkr : kInvGen r = 1 := hk_other r hr hr1
              have h1ltr : p1 < r := by
                have h1 : p.val < r.val := hjr
                have h2 : r.val ≠ p.val + 1 := fun h ↦ hr1 (Fin.ext h)
                exact Fin.mk_lt_mk.mpr (by omega)
              simp only [fGen, hr, ↓reduceIte, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
                hkr, one_smul]
              exact bzGen_same_row q i h1ltr
          · simp [fGen, hj, hr]
      · exact bzGen_same_row q i hjr
    | @lt_lt i l j r hil hjr =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, utMat_mul, utMat_neg,
        smul_mul_assoc, mul_smul_comm]
      congr 1
      · rw [bzGen_lt_lt q hil hjr, smul_neg, smul_neg, smul_smul, smul_smul]
        congr 2; ring
      · by_cases hr : r = p0
        · subst hr
          have hjne : j ≠ p0 := ne_of_lt hjr
          have hjne1 : j ≠ p1 := ne_of_lt (lt_trans hjr hp01)
          have hkj : kInvGen j = 1 := hk_other j hjne hjne1
          simp only [fGen, ↓reduceIte, hjne, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
            hkj, one_smul]
          exact bzGen_lt_lt q hil (lt_trans hjr hp01)
        · by_cases hj : j = p0
          · subst hj
            by_cases hr1 : r = p1
            · subst hr1
              simp only [fGen, hr, ↓reduceIte, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
                hk_p1, ← neg_smul]
              exact bzGen_same_col q hil p1
            · have hkr : kInvGen r = 1 := hk_other r hr hr1
              have h1ltr : p1 < r := by
                have h1 : p.val < r.val := hjr
                have h2 : r.val ≠ p.val + 1 := fun h ↦ hr1 (Fin.ext h)
                exact Fin.mk_lt_mk.mpr (by omega)
              simp only [fGen, hr, ↓reduceIte, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
                hkr, one_smul]
              exact bzGen_lt_lt q hil h1ltr
          · simp [fGen, hj, hr]
      · exact bzGen_lt_lt q hil hjr
    | @lt_gt i l j r hil hjr =>
      simp only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply, utMat_mul,
        utMat_add, utMat_neg, utMat_smul, smul_mul_assoc, mul_smul_comm]
      congr 1
      · rw [bzGen_lt_gt q hil hjr, smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul,
          smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : kInvGen j * kInvGen r = kInvGen r * kInvGen j := mul_comm _ _
        rw [h1]; congr 2; ring
      · by_cases hj : j = p0
        · subst hj
          have hrne : r ≠ p0 := ne_of_lt hjr
          have hrne1 : r ≠ p1 := ne_of_lt (lt_trans hjr hp01)
          have hkr : kInvGen r = 1 := hk_other r hrne hrne1
          simp only [fGen, ↓reduceIte, hrne, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
            hkr, one_smul]
          exact bzGen_lt_gt q hil (lt_trans hjr hp01)
        · by_cases hr : r = p0
          · subst hr
            by_cases hj1 : j = p1
            · subst hj1
              simp only [fGen, hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
                hk_p1]
              have hsc := bzGen_same_col (K := K) q hil p1
              have hrev : -(bzGen (K := K) q l p1 * bzGen q i p1) =
                  q⁻¹ • (bzGen q i p1 * bzGen q l p1) := by
                rw [hsc, smul_smul]
                have h1 : q⁻¹ * (-q) = -1 := by field_simp [hq0]
                rw [h1, neg_one_smul]
              rw [hrev, ← add_smul]
              congr 1; ring
            · have hkj : kInvGen j = 1 := hk_other j hj hj1
              have h1ltj : p1 < j := by
                have h1 : p.val < j.val := hjr
                have h2 : j.val ≠ p.val + 1 := fun h ↦ hj1 (Fin.ext h)
                exact Fin.mk_lt_mk.mpr (by omega)
              simp only [fGen, hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
                hkj, one_smul]
              exact bzGen_lt_gt q hil h1ltj
          · simp [fGen, hj, hr]
      · exact bzGen_lt_gt q hil hjr⟩

/-- Lowering operator $F_p \in U_q(\mathfrak{gl}_m)$ on `BZExtAlg K q n m`, extracted from the
$(0, 1)$-entry of `bzActFMat`. -/
def bzActF (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    Module.End K (BZExtAlg K q n m) where
  toFun x := bzActFMat q hq0 p x 0 1
  map_add' x y := by simp
  map_smul' c x := by simp

theorem bzActFMat_entries (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActFMat q hq0 p x = utMat (bzActKInv q hq0 p x) (bzActF q hq0 p x) x := by
  have h10 : ∀ y : BZExtAlg K q n m, bzActFMat q hq0 p y 1 0 = 0 := by
    intro y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) y
    induction z using FreeAlgebra.induction with
    | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 ij => simp [bzActFMat, utMat]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul z₁ z₂ h₁ h₂ => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]
  have h00 : ∀ y : BZExtAlg K q n m, bzActFMat q hq0 p y 0 0 = bzActKInv q hq0 p y := by
    intro y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) y
    induction z using FreeAlgebra.induction with
    | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 ij =>
      rcases ij with ⟨i, j⟩
      rw [← bzGen_eq, bzActKInv_bzGen]
      simp [bzActFMat, bzGen_eq, utMat]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul z₁ z₂ h₁ h₂ => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, h10]
  have h11 : ∀ y : BZExtAlg K q n m, bzActFMat q hq0 p y 1 1 = y := by
    intro y
    obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) y
    induction z using FreeAlgebra.induction with
    | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 ij => simp [bzActFMat, bzGen_eq, utMat]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul z₁ z₂ h₁ h₂ => simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂, h10]
  ext r c
  fin_cases r <;> fin_cases c
  · exact h00 x
  · rfl
  · exact h10 x
  · exact h11 x

@[simp] theorem bzActF_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (i : Fin n) (j : Fin m) :
    bzActF q hq0 p (bzGen q i j) =
      if j = ⟨p.val, by omega⟩ then bzGen q i ⟨p.val + 1, by omega⟩ else 0 := by
  simp [bzActF, bzActFMat, bzGen_eq, utMat]

@[simp] theorem bzActF_one (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    bzActF q hq0 p (1 : BZExtAlg K q n m) = 0 := by
  simp [bzActF]

theorem bzActF_mul (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (x y : BZExtAlg K q n m) :
    bzActF q hq0 p (x * y) = bzActF q hq0 p x * y + bzActKInv q hq0 p x * bzActF q hq0 p y := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (BZExtAlg K q n m) ↦ M 0 1)
    (map_mul (bzActFMat q hq0 p) x y)
  rw [bzActFMat_entries q hq0 p x, bzActFMat_entries q hq0 p y, utMat_mul] at h
  simpa [bzActF, utMat, add_comm] using h

/-- **Twisted-derivation uniqueness principle**: any `K`-linear endomorphism `D` of
`BZExtAlg K q n m` satisfying `D (x * y) = D x * ψ y + φ x * D y` (for algebra homs `φ, ψ`)
that vanishes on `1` and all generators `bzGen q i j` is identically `0`. -/
theorem bzExtAlg_twistedDeriv_eq_zero {q : K} {n m : ℕ}
    (D : Module.End K (BZExtAlg K q n m))
    (φ ψ : BZExtAlg K q n m →ₐ[K] BZExtAlg K q n m)
    (hmul : ∀ x y, D (x * y) = D x * ψ y + φ x * D y)
    (h1 : D 1 = 0)
    (hgen : ∀ (i : Fin n) (j : Fin m), D (bzGen q i j) = 0) :
    D = 0 := by
  ext x
  simp only [LinearMap.zero_apply]
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective K (BZRel K q n m) x
  induction z using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  | grade1 ij =>
    simpa [bzGen_eq] using hgen ij.fst ij.snd
  | add z₁ z₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂, add_zero]
  | mul z₁ z₂ h₁ h₂ =>
    rw [map_mul, hmul, h₁, h₂, zero_mul, mul_zero, add_zero]

/-- Cartan automorphisms `K_r` and `K_p` commute on `BZExtAlg K q n m`. -/
theorem bzActK_comm (q : K) (hq0 : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActK q hq0 r (bzActK q hq0 p x) = bzActK q hq0 p (bzActK q hq0 r x) := by
  have h : (bzActK (n := n) q hq0 r).toAlgHom.comp (bzActK q hq0 p).toAlgHom =
      (bzActK q hq0 p).toAlgHom.comp (bzActK q hq0 r).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActK_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

/-- `K_r` and `K_p⁻¹` commute on `BZExtAlg K q n m`. -/
theorem bzActK_comm_KInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActK q hq0 r (bzActKInv q hq0 p x) = bzActKInv q hq0 p (bzActK q hq0 r x) := by
  have h : (bzActK (n := n) q hq0 r).toAlgHom.comp (bzActKInv q hq0 p).toAlgHom =
      (bzActKInv q hq0 p).toAlgHom.comp (bzActK q hq0 r).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActK_bzGen, bzActKInv_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

/-- `K_r⁻¹` and `K_p⁻¹` commute on `BZExtAlg K q n m`. -/
theorem bzActKInv_comm (q : K) (hq0 : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActKInv q hq0 r (bzActKInv q hq0 p x) = bzActKInv q hq0 p (bzActKInv q hq0 r x) := by
  have h : (bzActKInv (n := n) q hq0 r).toAlgHom.comp (bzActKInv q hq0 p).toAlgHom =
      (bzActKInv q hq0 p).toAlgHom.comp (bzActKInv q hq0 r).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨i, j⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActKInv_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

/-- Cartan scalar commutation `K_r * E_p = q^(cartanEntry r p) * E_p * K_r`. -/
theorem bzActK_comp_bzActE (q : K) (hq0 : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1)) :
    (bzActK (n := n) q hq0 r).toLinearMap ∘ₗ bzActE q hq0 p =
      (q ^ cartanEntry r p) • (bzActE q hq0 p ∘ₗ (bzActK q hq0 r).toLinearMap) := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (bzActK q hq0 r).toAlgHom
    ((bzActK q hq0 r).toAlgHom.comp (bzActK q hq0 p).toAlgHom) ?_ ?_ ?_
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      bzActE_mul, map_add, map_mul, smul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
    rw [bzActK_comm q hq0 r p y]; abel
  · simp
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, bzActE_bzGen, bzActK_bzGen, map_smul]
    by_cases hj : j = ⟨p.val + 1, by omega⟩
    · subst hj
      simp only [↓reduceIte, bzActK_bzGen, smul_smul, sub_eq_zero]
      congr 1
      simp only [bzKScale]
      by_cases hrp : r = p
      · subst hrp
        rw [cartanEntry_self, zpow_two]
        split_ifs <;> try omega
        field_simp [hq0]
      · by_cases h1 : r.val + 1 = p.val
        · rw [cartanEntry_of_adj (Or.inl h1), zpow_neg_one]
          split_ifs <;> try omega
          field_simp [hq0]
        · by_cases h2 : p.val + 1 = r.val
          · rw [cartanEntry_of_adj (Or.inr h2), zpow_neg_one]
            split_ifs <;> try omega
            field_simp [hq0]
          · have hdist : r.val + 1 < p.val ∨ p.val + 1 < r.val := by
              have hne : r.val ≠ p.val := fun h ↦ hrp (Fin.ext h)
              omega
            rw [cartanEntry_of_dist hdist, zpow_zero]
            split_ifs <;> try omega
            simp
    · simp [hj]

/-- Inverse Cartan scalar commutation `K_r⁻¹ * E_p = q^(-cartanEntry r p) * E_p * K_r⁻¹`. -/
theorem bzActKInv_comp_bzActE (q : K) (hq0 : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1)) :
    (bzActKInv (n := n) q hq0 r).toLinearMap ∘ₗ bzActE q hq0 p =
      (q ^ (-cartanEntry r p)) • (bzActE q hq0 p ∘ₗ (bzActKInv q hq0 r).toLinearMap) := by
  ext x
  have h := LinearMap.congr_fun (bzActK_comp_bzActE q hq0 r p) (bzActKInv q hq0 r x)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply] at h ⊢
  have hkk : bzActK q hq0 r (bzActKInv q hq0 r x) = x := (bzActK q hq0 r).apply_symm_apply x
  rw [hkk] at h
  have hkk2 : bzActKInv q hq0 r (bzActK q hq0 r (bzActE q hq0 p (bzActKInv q hq0 r x))) =
      bzActE q hq0 p (bzActKInv q hq0 r x) := (bzActK q hq0 r).symm_apply_apply _
  calc bzActKInv q hq0 r (bzActE q hq0 p x)
      = q ^ (-cartanEntry r p) • (q ^ cartanEntry r p • bzActKInv q hq0 r (bzActE q hq0 p x)) := by
        rw [smul_smul, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_smul]
    _ = q ^ (-cartanEntry r p) • bzActE q hq0 p (bzActKInv q hq0 r x) := by
        have h2 := congrArg (bzActKInv q hq0 r) h
        simp only [map_smul] at h2
        rw [hkk2] at h2
        rw [← h2]

/-- Cartan scalar commutation `K_r * F_p = q^(-cartanEntry r p) * F_p * K_r`. -/
theorem bzActK_comp_bzActF (q : K) (hq0 : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1)) :
    (bzActK (n := n) q hq0 r).toLinearMap ∘ₗ bzActF q hq0 p =
      (q ^ (-cartanEntry r p)) • (bzActF q hq0 p ∘ₗ (bzActK q hq0 r).toLinearMap) := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _
    ((bzActK q hq0 r).toAlgHom.comp (bzActKInv q hq0 p).toAlgHom)
    (bzActK q hq0 r).toAlgHom ?_ ?_ ?_
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      bzActF_mul, map_add, map_mul, smul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
    rw [bzActK_comm_KInv q hq0 r p x]; abel
  · simp
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      AlgEquiv.toLinearMap_apply, bzActF_bzGen, bzActK_bzGen, map_smul]
    by_cases hj : j = ⟨p.val, by omega⟩
    · subst hj
      simp only [↓reduceIte, bzActK_bzGen, smul_smul, sub_eq_zero]
      congr 1
      simp only [bzKScale]
      by_cases hrp : r = p
      · subst hrp
        rw [cartanEntry_self, zpow_neg, zpow_two]
        split_ifs <;> try omega
        field_simp [hq0]
      · by_cases h1 : r.val + 1 = p.val
        · rw [cartanEntry_of_adj (Or.inl h1), neg_neg, zpow_one]
          split_ifs <;> try omega
          field_simp [hq0]
        · by_cases h2 : p.val + 1 = r.val
          · rw [cartanEntry_of_adj (Or.inr h2), neg_neg, zpow_one]
            split_ifs <;> try omega
            field_simp [hq0]
          · have hdist : r.val + 1 < p.val ∨ p.val + 1 < r.val := by
              have hne : r.val ≠ p.val := fun h ↦ hrp (Fin.ext h)
              omega
            rw [cartanEntry_of_dist hdist, neg_zero, zpow_zero]
            split_ifs <;> try omega
            simp
    · simp [hj]

/-- Inverse Cartan scalar commutation `K_r⁻¹ * F_p = q^(cartanEntry r p) * F_p * K_r⁻¹`. -/
theorem bzActKInv_comp_bzActF (q : K) (hq0 : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1)) :
    (bzActKInv (n := n) q hq0 r).toLinearMap ∘ₗ bzActF q hq0 p =
      (q ^ cartanEntry r p) • (bzActF q hq0 p ∘ₗ (bzActKInv q hq0 r).toLinearMap) := by
  ext x
  have h := LinearMap.congr_fun (bzActK_comp_bzActF q hq0 r p) (bzActKInv q hq0 r x)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply] at h ⊢
  have hkk : bzActK q hq0 r (bzActKInv q hq0 r x) = x := (bzActK q hq0 r).apply_symm_apply x
  rw [hkk] at h
  have h2 := congrArg (bzActKInv q hq0 r) h
  simp only [map_smul] at h2
  have hkk2 : bzActKInv q hq0 r (bzActK q hq0 r (bzActF q hq0 p (bzActKInv q hq0 r x))) =
      bzActF q hq0 p (bzActKInv q hq0 r x) := (bzActK q hq0 r).symm_apply_apply _
  rw [hkk2] at h2
  calc bzActKInv q hq0 r (bzActF q hq0 p x)
      = q ^ cartanEntry r p • (q ^ (-cartanEntry r p) • bzActKInv q hq0 r (bzActF q hq0 p x)) := by
        rw [smul_smul, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero, one_smul]
    _ = q ^ cartanEntry r p • bzActF q hq0 p (bzActKInv q hq0 r x) := by rw [← h2]

/-- Commutator relation `[E_p, F_r] = δ_{p, r} (q - q⁻¹)⁻¹ (K_p - K_p⁻¹)` on `BZExtAlg K q n m`. -/
theorem bzActE_comm_bzActF (q : K) (hq : q - q⁻¹ ≠ 0) {n m : ℕ} (p r : Fin (m - 1)) :
    let hq0 : q ≠ 0 := by intro h; subst h; simp at hq
    bzActE (n := n) q hq0 p ∘ₗ bzActF q hq0 r - bzActF q hq0 r ∘ₗ bzActE q hq0 p =
      if p = r then
        (q - q⁻¹)⁻¹ • ((bzActK q hq0 p).toLinearMap - (bzActKInv q hq0 p).toLinearMap)
      else 0 := by
  intro hq0
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (bzActKInv q hq0 r).toAlgHom (bzActK q hq0 p).toAlgHom
    ?_ ?_ ?_
  · intro x y
    have h1 : bzActE q hq0 p (bzActKInv q hq0 r x) * bzActK q hq0 p (bzActF q hq0 r y) =
        bzActKInv q hq0 r (bzActE q hq0 p x) * bzActF q hq0 r (bzActK q hq0 p y) := by
      have hA := LinearMap.congr_fun (bzActKInv_comp_bzActE q hq0 r p) x
      have hB := LinearMap.congr_fun (bzActK_comp_bzActF q hq0 p r) y
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply] at hA hB
      have hsym : cartanEntry r p = cartanEntry p r := by
        by_cases h : r = p
        · subst h; rfl
        · by_cases h1 : r.val + 1 = p.val ∨ p.val + 1 = r.val
          · rw [cartanEntry_of_adj h1, cartanEntry_of_adj h1.symm]
          · have h2 : r.val + 1 < p.val ∨ p.val + 1 < r.val := by
              have hne : r.val ≠ p.val := fun he ↦ h (Fin.ext he); omega
            rw [cartanEntry_of_dist h2, cartanEntry_of_dist h2.symm]
      rw [hA, hB, hsym, smul_mul_assoc, mul_smul_comm]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_mul, bzActF_mul,
      map_add, AlgEquiv.coe_toAlgHom]
    split_ifs with hpr
    · subst hpr
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
        map_mul, smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      rw [h1]; abel
    · simp only [LinearMap.zero_apply, sub_zero, sub_mul, mul_sub]
      rw [h1]; abel
  · split_ifs <;> simp
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_bzGen, bzActF_bzGen]
    by_cases hpr : p = r
    · subst hpr
      simp only [↓reduceIte, LinearMap.smul_apply, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
        bzActK_bzGen, bzActKInv_bzGen, bzKScale]
      by_cases hj0 : j.val = p.val
      · have hEq0 : j = ⟨p.val, by omega⟩ := Fin.ext hj0
        have hNe1 : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hEq0, ↓reduceIte, hNe1, map_zero, bzActE_bzGen, sub_zero,
          ← sub_smul, smul_smul, sub_eq_zero]
        have h1 : (q - q⁻¹)⁻¹ * (q - q⁻¹) = 1 := inv_mul_cancel₀ hq
        rw [h1, one_smul]
      · by_cases hj1 : j.val = p.val + 1
        · have hEq1 : j = ⟨p.val + 1, by omega⟩ := Fin.ext hj1
          have hNe0 : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne_val : p.val + 1 ≠ p.val := by omega
          simp only [hEq1, ↓reduceIte, hNe0, map_zero, bzActF_bzGen, zero_sub, hne_val,
            inv_inv, ← sub_smul, smul_smul, sub_eq_zero]
          have h1 : (q - q⁻¹)⁻¹ * (q⁻¹ - q) = -1 := by
            rw [show q⁻¹ - q = -(q - q⁻¹) by ring, mul_neg, inv_mul_cancel₀ hq]
          rw [h1, neg_one_smul]
        · have hNe0 : j ≠ ⟨p.val, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
          have hNe1 : j ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
          simp [hNe0, hNe1, hj0, hj1]
    · simp only [hpr, ↓reduceIte, LinearMap.zero_apply, sub_zero]
      by_cases hjr : j = ⟨r.val, by omega⟩
      · subst hjr
        have hne1 : (⟨r.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦
          hpr (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        by_cases h2 : (⟨r.val, by omega⟩ : Fin m) = ⟨p.val + 1, by omega⟩
        · simp [hne1, h2]
        · simp [hne1, h2]
      · by_cases hjp : j = ⟨p.val + 1, by omega⟩
        · subst hjp
          have hne_p0 : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨r.val, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; exact hpr (Fin.ext hv)
          simp [hjr, hne_p0]
        · simp [hjr, hjp]

/-- Distant `E` generators commute on `BZExtAlg K q n m`. -/
theorem bzActE_comm_of_far (q : K) (hq0 : q ≠ 0) {n m : ℕ} {p r : Fin (m - 1)}
    (hfar : p.val + 1 < r.val ∨ r.val + 1 < p.val) :
    bzActE (n := n) q hq0 p ∘ₗ bzActE q hq0 r = bzActE q hq0 r ∘ₗ bzActE q hq0 p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (AlgHom.id K _)
    ((bzActK q hq0 p).toAlgHom.comp (bzActK q hq0 r).toAlgHom) ?_ ?_ ?_
  · intro x y
    have hpr0 : cartanEntry p r = 0 := cartanEntry_of_dist hfar
    have hrp0 : cartanEntry r p = 0 := cartanEntry_of_dist hfar.symm
    have hKpEr : bzActK q hq0 p (bzActE q hq0 r y) = bzActE q hq0 r (bzActK q hq0 p y) := by
      have h := LinearMap.congr_fun (bzActK_comp_bzActE q hq0 p r) y
      simpa [hpr0] using h
    have hKrEp : bzActK q hq0 r (bzActE q hq0 p y) = bzActE q hq0 p (bzActK q hq0 r y) := by
      have h := LinearMap.congr_fun (bzActK_comp_bzActE q hq0 r p) y
      simpa [hrp0] using h
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.id_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, bzActE_mul, map_add, sub_mul, mul_sub]
    rw [bzActK_comm q hq0 p r y, hKpEr, hKrEp]; abel
  · simp
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_bzGen]
    have hne1 : (⟨r.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨r.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    split_ifs <;> simp [hne1, hne2]

/-- Distant `F` generators commute on `BZExtAlg K q n m`. -/
theorem bzActF_comm_of_far (q : K) (hq0 : q ≠ 0) {n m : ℕ} {p r : Fin (m - 1)}
    (hfar : p.val + 1 < r.val ∨ r.val + 1 < p.val) :
    bzActF (n := n) q hq0 p ∘ₗ bzActF q hq0 r = bzActF q hq0 r ∘ₗ bzActF q hq0 p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _
    ((bzActKInv q hq0 p).toAlgHom.comp (bzActKInv q hq0 r).toAlgHom) (AlgHom.id K _) ?_ ?_ ?_
  · intro x y
    have hpr0 : cartanEntry p r = 0 := cartanEntry_of_dist hfar
    have hrp0 : cartanEntry r p = 0 := cartanEntry_of_dist hfar.symm
    have hKpFr : bzActKInv q hq0 p (bzActF q hq0 r x) =
        bzActF q hq0 r (bzActKInv q hq0 p x) := by
      have h := LinearMap.congr_fun (bzActKInv_comp_bzActF q hq0 p r) x
      simpa [hpr0] using h
    have hKrFp : bzActKInv q hq0 r (bzActF q hq0 p x) =
        bzActF q hq0 p (bzActKInv q hq0 r x) := by
      have h := LinearMap.congr_fun (bzActKInv_comp_bzActF q hq0 r p) x
      simpa [hrp0] using h
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.id_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, bzActF_mul, map_add, sub_mul, mul_sub]
    rw [bzActKInv_comm q hq0 p r x, hKpFr, hKrFp]; abel
  · simp
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActF_bzGen]
    have hne1 : (⟨r.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨r.val, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    split_ifs <;> simp [hne1, hne2]

/-- Quantum Serre relation for adjacent `E` generators on `BZExtAlg K q n m`. -/
theorem bzActE_serre (q : K) (hq0 : q ≠ 0) {n m : ℕ} {p r : Fin (m - 1)}
    (hadj : p.val + 1 = r.val ∨ r.val + 1 = p.val) :
    let E := bzActE (K := K) (n := n) (m := m) q hq0
    E p ∘ₗ E p ∘ₗ E r + E r ∘ₗ E p ∘ₗ E p = (q + q⁻¹) • (E p ∘ₗ E r ∘ₗ E p) := by
  intro E
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (AlgHom.id K _)
    (((bzActK q hq0 p).toAlgHom.comp (bzActK q hq0 p).toAlgHom).comp
      (bzActK q hq0 r).toAlgHom) ?_ ?_ ?_
  · intro x y
    have hKcomm : ∀ z : BZExtAlg K q n m, bzActK q hq0 p (bzActK q hq0 r z) =
        bzActK q hq0 r (bzActK q hq0 p z) := bzActK_comm q hq0 p r
    have hpp : cartanEntry p p = 2 := cartanEntry_self p
    have hpr : cartanEntry p r = -1 := cartanEntry_of_adj hadj
    have hrp : cartanEntry r p = -1 := cartanEntry_of_adj hadj.symm
    have hEpKp : ∀ z, E p (bzActK q hq0 p z) = (q⁻¹ ^ 2) • bzActK q hq0 p (E p z) := fun z ↦ by
      have h := LinearMap.congr_fun (bzActK_comp_bzActE q hq0 p p) z
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
        hpp, zpow_two] at h
      calc E p (bzActK q hq0 p z)
          = (q⁻¹ ^ 2) • ((q * q) • E p (bzActK q hq0 p z)) := by
            rw [smul_smul]; have : q⁻¹ ^ 2 * (q * q) = 1 := by field_simp [hq0]
            rw [this, one_smul]
        _ = (q⁻¹ ^ 2) • bzActK q hq0 p (E p z) := by rw [← h]
    have hEpKr : ∀ z, E p (bzActK q hq0 r z) = q • bzActK q hq0 r (E p z) := fun z ↦ by
      have h := LinearMap.congr_fun (bzActK_comp_bzActE q hq0 r p) z
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
        hrp, zpow_neg_one] at h
      calc E p (bzActK q hq0 r z)
          = q • (q⁻¹ • E p (bzActK q hq0 r z)) := by rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
        _ = q • bzActK q hq0 r (E p z) := by rw [← h]
    have hErKp : ∀ z, E r (bzActK q hq0 p z) = q • bzActK q hq0 p (E r z) := fun z ↦ by
      have h := LinearMap.congr_fun (bzActK_comp_bzActE q hq0 p r) z
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
        hpr, zpow_neg_one] at h
      calc E r (bzActK q hq0 p z)
          = q • (q⁻¹ • E r (bzActK q hq0 p z)) := by rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
        _ = q • bzActK q hq0 p (E r z) := by rw [← h]
    have hq_c : q * q⁻¹ ^ 2 = q⁻¹ := by field_simp [hq0]
    have hq_c' : q⁻¹ ^ 2 * q = q⁻¹ := by field_simp [hq0]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, AlgHom.id_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      E, bzActE_mul, map_add, map_smul, hEpKp, hEpKr, hErKp, hKcomm, add_mul, mul_add, sub_mul,
      mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, add_smul, smul_smul, hq_c, hq_c',
      mul_inv_cancel₀ hq0, inv_mul_cancel₀ hq0]
    module
  · simp [E]
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, E, bzActE_bzGen]
    have hne_pp : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    by_cases hjr : j = ⟨r.val + 1, by omega⟩
    · subst hjr
      have hne_rp : (⟨r.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne_rp, ↓reduceIte, map_zero, bzActE_bzGen, smul_zero, add_zero, sub_zero]
      by_cases h1 : (⟨r.val, by omega⟩ : Fin m) = ⟨p.val + 1, by omega⟩
      · simp [h1, hne_pp]
      · simp [h1]
    · by_cases hjp : j = ⟨p.val + 1, by omega⟩
      · subst hjp
        simp only [hjr, ↓reduceIte, map_zero, bzActE_bzGen, hne_pp, add_zero, zero_sub,
          neg_eq_zero]
        by_cases h1 : (⟨p.val, by omega⟩ : Fin m) = ⟨r.val + 1, by omega⟩
        · have h1v := congrArg Fin.val h1; dsimp at h1v
          have hne_r0 : (⟨r.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, hne_r0]
        · simp [h1]
      · simp [hjr, hjp]

/-- Quantum Serre relation for adjacent `F` generators on `BZExtAlg K q n m`. -/
theorem bzActF_serre (q : K) (hq0 : q ≠ 0) {n m : ℕ} {p r : Fin (m - 1)}
    (hadj : p.val + 1 = r.val ∨ r.val + 1 = p.val) :
    let F := bzActF (K := K) (n := n) (m := m) q hq0
    F p ∘ₗ F p ∘ₗ F r + F r ∘ₗ F p ∘ₗ F p = (q + q⁻¹) • (F p ∘ₗ F r ∘ₗ F p) := by
  intro F
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _
    (((bzActKInv q hq0 p).toAlgHom.comp (bzActKInv q hq0 p).toAlgHom).comp
      (bzActKInv q hq0 r).toAlgHom) (AlgHom.id K _) ?_ ?_ ?_
  · intro x y
    have hKcomm : ∀ z : BZExtAlg K q n m, bzActKInv q hq0 p (bzActKInv q hq0 r z) =
        bzActKInv q hq0 r (bzActKInv q hq0 p z) := bzActKInv_comm q hq0 p r
    have hpp : cartanEntry p p = 2 := cartanEntry_self p
    have hpr : cartanEntry p r = -1 := cartanEntry_of_adj hadj
    have hrp : cartanEntry r p = -1 := cartanEntry_of_adj hadj.symm
    have hFpKp : ∀ z, F p (bzActKInv q hq0 p z) = (q⁻¹ ^ 2) • bzActKInv q hq0 p (F p z) :=
      fun z ↦ by
        have h := LinearMap.congr_fun (bzActKInv_comp_bzActF q hq0 p p) z
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
          hpp, zpow_two] at h
        calc F p (bzActKInv q hq0 p z)
            = (q⁻¹ ^ 2) • ((q * q) • F p (bzActKInv q hq0 p z)) := by
              rw [smul_smul]; have : q⁻¹ ^ 2 * (q * q) = 1 := by field_simp [hq0]
              rw [this, one_smul]
          _ = (q⁻¹ ^ 2) • bzActKInv q hq0 p (F p z) := by rw [← h]
    have hFpKr : ∀ z, F p (bzActKInv q hq0 r z) = q • bzActKInv q hq0 r (F p z) := fun z ↦ by
      have h := LinearMap.congr_fun (bzActKInv_comp_bzActF q hq0 r p) z
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
        hrp, zpow_neg_one] at h
      calc F p (bzActKInv q hq0 r z)
          = q • (q⁻¹ • F p (bzActKInv q hq0 r z)) := by
            rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
        _ = q • bzActKInv q hq0 r (F p z) := by rw [← h]
    have hFrKp : ∀ z, F r (bzActKInv q hq0 p z) = q • bzActKInv q hq0 p (F r z) := fun z ↦ by
      have h := LinearMap.congr_fun (bzActKInv_comp_bzActF q hq0 p r) z
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
        hpr, zpow_neg_one] at h
      calc F r (bzActKInv q hq0 p z)
          = q • (q⁻¹ • F r (bzActKInv q hq0 p z)) := by
            rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
        _ = q • bzActKInv q hq0 p (F r z) := by rw [← h]
    have hq_c : q * q⁻¹ ^ 2 = q⁻¹ := by field_simp [hq0]
    have hq_c' : q⁻¹ ^ 2 * q = q⁻¹ := by field_simp [hq0]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, AlgHom.id_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      F, bzActF_mul, map_add, map_smul, hFpKp, hFpKr, hFrKp, hKcomm, add_mul, mul_add, sub_mul,
      mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, add_smul, smul_smul, hq_c, hq_c',
      mul_inv_cancel₀ hq0, inv_mul_cancel₀ hq0]
    module
  · simp [F]
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, F, bzActF_bzGen]
    have hne_pp : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    by_cases hjr : j = ⟨r.val, by omega⟩
    · subst hjr
      have hne_rp : (⟨r.val, by omega⟩ : Fin m) ≠ ⟨p.val, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [hne_rp, ↓reduceIte, map_zero, bzActF_bzGen, smul_zero, add_zero, sub_zero]
      by_cases h1 : (⟨r.val + 1, by omega⟩ : Fin m) = ⟨p.val, by omega⟩
      · simp [h1, hne_pp]
      · simp [h1]
    · by_cases hjp : j = ⟨p.val, by omega⟩
      · subst hjp
        simp only [hjr, ↓reduceIte, map_zero, bzActF_bzGen, hne_pp, add_zero, zero_sub,
          neg_eq_zero]
        by_cases h1 : (⟨p.val + 1, by omega⟩ : Fin m) = ⟨r.val, by omega⟩
        · have h1v := congrArg Fin.val h1; dsimp at h1v
          have hne_r1 : (⟨r.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [h1, hne_r1]
        · simp [h1]
      · simp [hjr, hjp]

end TwistedDerivations

/-! ### 2. Dual $U_q(\mathfrak{gl}_n)$ Action via Transpose Symmetry and Commutativity -/

section DualAction

variable {K : Type u} [Field K]

/-- Dual Cartan automorphism $K_i^{\mathfrak{sl}_n}$ on `BZExtAlg K q n m` via transpose. -/
def bzDualK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  ((bzTransposeEquiv q n m).trans (bzActK q hq0 i)).trans (bzTransposeEquiv q n m).symm

/-- Inverse dual Cartan automorphism $(K_i^{\mathfrak{sl}_n})^{-1}$. -/
def bzDualKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  (bzDualK q hq0 i).symm

/-- Dual raising operator $E_i^{\mathfrak{sl}_n}$ on `BZExtAlg K q n m` via `bzTransposeEquiv`. -/
def bzDualE (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    Module.End K (BZExtAlg K q n m) :=
  (bzTransposeEquiv q n m).symm.toLinearMap ∘ₗ bzActE q hq0 i ∘ₗ
    (bzTransposeEquiv q n m).toLinearMap

/-- Dual lowering operator $F_i^{\mathfrak{sl}_n}$ on `BZExtAlg K q n m` via `bzTransposeEquiv`. -/
def bzDualF (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    Module.End K (BZExtAlg K q n m) :=
  (bzTransposeEquiv q n m).symm.toLinearMap ∘ₗ bzActF q hq0 i ∘ₗ
    (bzTransposeEquiv q n m).toLinearMap

@[simp] theorem bzDualK_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (a : Fin n) (b : Fin m) :
    bzDualK q hq0 i (bzGen q a b) = bzKScale q i a • bzGen q a b := by
  simp [bzDualK, bzActK_bzGen]

@[simp] theorem bzDualKInv_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (a : Fin n) (b : Fin m) :
    bzDualKInv q hq0 i (bzGen q a b) = (bzKScale q i a)⁻¹ • bzGen q a b := by
  simp only [bzDualKInv, bzDualK, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    bzTransposeEquiv_bzGen]
  rw [show (bzActK q hq0 i).symm = bzActKInv q hq0 i from rfl, bzActKInv_bzGen, map_smul,
    bzTransposeEquiv_symm_bzGen]

@[simp] theorem bzDualE_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (a : Fin n) (b : Fin m) :
    bzDualE q hq0 i (bzGen q a b) =
      if a = ⟨i.val + 1, by omega⟩ then bzGen q ⟨i.val, by omega⟩ b else 0 := by
  simp only [bzDualE, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bzTransposeEquiv_bzGen,
    bzActE_bzGen]
  split_ifs <;> simp

@[simp] theorem bzDualF_bzGen (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (a : Fin n) (b : Fin m) :
    bzDualF q hq0 i (bzGen q a b) =
      if a = ⟨i.val, by omega⟩ then bzGen q ⟨i.val + 1, by omega⟩ b else 0 := by
  simp only [bzDualF, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bzTransposeEquiv_bzGen,
    bzActF_bzGen]
  split_ifs <;> simp

@[simp] theorem bzDualE_one (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    bzDualE (K := K) (n := n) (m := m) q hq0 i 1 = 0 := by
  simp [bzDualE]

@[simp] theorem bzDualF_one (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    bzDualF (K := K) (n := n) (m := m) q hq0 i 1 = 0 := by
  simp [bzDualF]

theorem bzDualE_eq (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzDualE q hq0 i x =
      (bzTransposeEquiv q n m).symm (bzActE q hq0 i (bzTransposeEquiv q n m x)) := by rfl

theorem bzDualF_eq (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzDualF q hq0 i x =
      (bzTransposeEquiv q n m).symm (bzActF q hq0 i (bzTransposeEquiv q n m x)) := by rfl

theorem bzDualE_mul (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x y : BZExtAlg K q n m) :
    bzDualE q hq0 i (x * y) =
      bzDualE q hq0 i x * bzDualK q hq0 i y + x * bzDualE q hq0 i y := by
  simp only [bzDualE, bzDualK, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.trans_apply, map_mul, bzActE_mul, map_add, AlgEquiv.symm_apply_apply]

theorem bzDualF_mul (q : K) (hq0 : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x y : BZExtAlg K q n m) :
    bzDualF q hq0 i (x * y) =
      bzDualF q hq0 i x * y + bzDualKInv q hq0 i x * bzDualF q hq0 i y := by
  simp only [bzDualF, bzDualKInv, bzDualK, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, map_mul, bzActF_mul,
    map_add, AlgEquiv.symm_apply_apply]
  rfl

theorem bzActK_comm_dualK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzActK q hq0 p (bzDualK q hq0 i x) = bzDualK q hq0 i (bzActK q hq0 p x) := by
  have h : (bzActK q hq0 p).toAlgHom.comp (bzDualK q hq0 i).toAlgHom =
      (bzDualK q hq0 i).toAlgHom.comp (bzActK q hq0 p).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨a, b⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActK_bzGen, bzDualK_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

theorem bzActKInv_comm_dualK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzActKInv q hq0 p (bzDualK q hq0 i x) = bzDualK q hq0 i (bzActKInv q hq0 p x) := by
  have h : (bzActKInv q hq0 p).toAlgHom.comp (bzDualK q hq0 i).toAlgHom =
      (bzDualK q hq0 i).toAlgHom.comp (bzActKInv q hq0 p).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨a, b⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActKInv_bzGen, bzDualK_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

theorem bzActK_comm_dualKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzActK q hq0 p (bzDualKInv q hq0 i x) = bzDualKInv q hq0 i (bzActK q hq0 p x) := by
  have h : (bzActK q hq0 p).toAlgHom.comp (bzDualKInv q hq0 i).toAlgHom =
      (bzDualKInv q hq0 i).toAlgHom.comp (bzActK q hq0 p).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨a, b⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActK_bzGen, bzDualKInv_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

theorem bzActKInv_comm_dualKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzActKInv q hq0 p (bzDualKInv q hq0 i x) = bzDualKInv q hq0 i (bzActKInv q hq0 p x) := by
  have h : (bzActKInv q hq0 p).toAlgHom.comp (bzDualKInv q hq0 i).toAlgHom =
      (bzDualKInv q hq0 i).toAlgHom.comp (bzActKInv q hq0 p).toAlgHom := by
    apply RingQuot.ringQuot_ext'; apply FreeAlgebra.hom_ext; funext ⟨a, b⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← bzGen_eq,
      bzActKInv_bzGen, bzDualKInv_bzGen, map_smul, smul_smul, mul_comm]
  exact AlgHom.congr_fun h x

theorem bzActE_comm_dualK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActE (n := n) (m := m) q hq0 p ∘ₗ (bzDualK q hq0 i).toLinearMap =
      (bzDualK q hq0 i).toLinearMap ∘ₗ bzActE q hq0 p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (bzDualK q hq0 i).toAlgHom
    ((bzDualK q hq0 i).toAlgHom.comp (bzActK q hq0 p).toAlgHom) ?_ ?_ ?_
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, bzActE_mul, map_add, sub_mul, mul_sub]
    rw [bzActK_comm_dualK q hq0 p i y]; abel
  · simp
  · intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      bzDualK_bzGen, map_smul, bzActE_bzGen]
    split_ifs <;> simp

theorem bzActF_comm_dualK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActF (n := n) (m := m) q hq0 p ∘ₗ (bzDualK q hq0 i).toLinearMap =
      (bzDualK q hq0 i).toLinearMap ∘ₗ bzActF q hq0 p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _
    ((bzDualK q hq0 i).toAlgHom.comp (bzActKInv q hq0 p).toAlgHom)
    (bzDualK q hq0 i).toAlgHom ?_ ?_ ?_
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, bzActF_mul, map_add, sub_mul, mul_sub]
    rw [bzActKInv_comm_dualK q hq0 p i x]; abel
  · simp
  · intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      bzDualK_bzGen, map_smul, bzActF_bzGen]
    split_ifs <;> simp

theorem bzActE_comm_dualKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActE (n := n) (m := m) q hq0 p ∘ₗ (bzDualKInv q hq0 i).toLinearMap =
      (bzDualKInv q hq0 i).toLinearMap ∘ₗ bzActE q hq0 p := by
  ext x
  have h := LinearMap.congr_fun (bzActE_comm_dualK q hq0 p i) (bzDualKInv q hq0 i x)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bzDualKInv] at h ⊢
  rw [(bzDualK q hq0 i).apply_symm_apply] at h
  have h2 := congrArg (bzDualK q hq0 i).symm h
  simpa [(bzDualK q hq0 i).symm_apply_apply] using h2.symm

theorem bzActF_comm_dualKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActF (n := n) (m := m) q hq0 p ∘ₗ (bzDualKInv q hq0 i).toLinearMap =
      (bzDualKInv q hq0 i).toLinearMap ∘ₗ bzActF q hq0 p := by
  ext x
  have h := LinearMap.congr_fun (bzActF_comm_dualK q hq0 p i) (bzDualKInv q hq0 i x)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bzDualKInv] at h ⊢
  rw [(bzDualK q hq0 i).apply_symm_apply] at h
  have h2 := congrArg (bzDualK q hq0 i).symm h
  simpa [(bzDualK q hq0 i).symm_apply_apply] using h2.symm

theorem bzDualE_comm_actK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzDualE (n := n) (m := m) q hq0 i ∘ₗ (bzActK q hq0 p).toLinearMap =
      (bzActK q hq0 p).toLinearMap ∘ₗ bzDualE q hq0 i := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (bzActK q hq0 p).toAlgHom
    ((bzActK q hq0 p).toAlgHom.comp (bzDualK q hq0 i).toAlgHom) ?_ ?_ ?_
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, bzDualE_mul, map_add, sub_mul, mul_sub]
    rw [bzActK_comm_dualK q hq0 p i y]; abel
  · simp [bzDualE]
  · intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      bzActK_bzGen, map_smul, bzDualE_bzGen]
    split_ifs <;> simp [bzActK_bzGen]

theorem bzDualF_comm_actK (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzDualF (n := n) (m := m) q hq0 i ∘ₗ (bzActK q hq0 p).toLinearMap =
      (bzActK q hq0 p).toLinearMap ∘ₗ bzDualF q hq0 i := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _
    ((bzActK q hq0 p).toAlgHom.comp (bzDualKInv q hq0 i).toAlgHom)
    (bzActK q hq0 p).toAlgHom ?_ ?_ ?_
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul, bzDualF_mul, map_add, sub_mul, mul_sub]
    rw [bzActK_comm_dualKInv q hq0 p i x]; abel
  · simp [bzDualF]
  · intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      bzActK_bzGen, map_smul, bzDualF_bzGen]
    split_ifs <;> simp [bzActK_bzGen]

theorem bzDualE_comm_actKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzDualE (n := n) (m := m) q hq0 i ∘ₗ (bzActKInv q hq0 p).toLinearMap =
      (bzActKInv q hq0 p).toLinearMap ∘ₗ bzDualE q hq0 i := by
  ext x
  have h := LinearMap.congr_fun (bzDualE_comm_actK q hq0 p i) (bzActKInv q hq0 p x)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bzActKInv] at h ⊢
  rw [(bzActK q hq0 p).apply_symm_apply] at h
  have h2 := congrArg (bzActK q hq0 p).symm h
  simpa [(bzActK q hq0 p).symm_apply_apply] using h2.symm

theorem bzDualF_comm_actKInv (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzDualF (n := n) (m := m) q hq0 i ∘ₗ (bzActKInv q hq0 p).toLinearMap =
      (bzActKInv q hq0 p).toLinearMap ∘ₗ bzDualF q hq0 i := by
  ext x
  have h := LinearMap.congr_fun (bzDualF_comm_actK q hq0 p i) (bzActKInv q hq0 p x)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bzActKInv] at h ⊢
  rw [(bzActK q hq0 p).apply_symm_apply] at h
  have h2 := congrArg (bzActK q hq0 p).symm h
  simpa [(bzActK q hq0 p).symm_apply_apply] using h2.symm

/-- Exact commutativity `[E_p^{\mathfrak{gl}_m}, E_i^{\mathfrak{sl}_n}] = 0`. -/
theorem bzActE_comm_dualE (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActE (n := n) (m := m) q hq0 p ∘ₗ bzDualE q hq0 i = bzDualE q hq0 i ∘ₗ bzActE q hq0 p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (AlgHom.id K _)
    ((bzActK q hq0 p).toAlgHom.comp (bzDualK q hq0 i).toAlgHom) ?_ ?_ ?_
  · intro x y
    have h1 := LinearMap.congr_fun (bzActE_comm_dualK q hq0 p i) y
    have h2 := LinearMap.congr_fun (bzDualE_comm_actK q hq0 p i) y
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at h1 h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.id_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, bzActE_mul, bzDualE_mul, map_add, sub_mul, mul_sub]
    rw [bzActK_comm_dualK q hq0 p i y, h1, h2]; abel
  · simp [bzDualE]
  · intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_bzGen, bzDualE_bzGen]
    split_ifs <;> simp [*, bzActE_bzGen, bzDualE_bzGen]

/-- Exact commutativity `[E_p^{\mathfrak{gl}_m}, F_i^{\mathfrak{sl}_n}] = 0`. -/
theorem bzActE_comm_dualF (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActE (n := n) (m := m) q hq0 p ∘ₗ bzDualF q hq0 i = bzDualF q hq0 i ∘ₗ bzActE q hq0 p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (bzDualKInv q hq0 i).toAlgHom
    (bzActK q hq0 p).toAlgHom ?_ ?_ ?_
  · intro x y
    have h1 := LinearMap.congr_fun (bzActE_comm_dualKInv q hq0 p i) x
    have h2 := LinearMap.congr_fun (bzDualF_comm_actK q hq0 p i) y
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at h1 h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.coe_toAlgHom, bzActE_mul,
      bzDualF_mul, map_add, sub_mul, mul_sub]
    rw [h1, h2]; abel
  · simp [bzDualF]
  · intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_bzGen, bzDualF_bzGen]
    split_ifs <;> simp [*, bzActE_bzGen, bzDualF_bzGen]

/-- Exact commutativity `[F_p^{\mathfrak{gl}_m}, E_i^{\mathfrak{sl}_n}] = 0`. -/
theorem bzActF_comm_dualE (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActF (n := n) (m := m) q hq0 p ∘ₗ bzDualE q hq0 i = bzDualE q hq0 i ∘ₗ bzActF q hq0 p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (bzActKInv q hq0 p).toAlgHom
    (bzDualK q hq0 i).toAlgHom ?_ ?_ ?_
  · intro x y
    have h1 := LinearMap.congr_fun (bzDualE_comm_actKInv q hq0 p i) x
    have h2 := LinearMap.congr_fun (bzActF_comm_dualK q hq0 p i) y
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at h1 h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgEquiv.coe_toAlgHom, bzActF_mul,
      bzDualE_mul, map_add, sub_mul, mul_sub]
    rw [h1, h2]; abel
  · simp [bzDualE]
  · intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActF_bzGen, bzDualE_bzGen]
    split_ifs <;> simp [*, bzActF_bzGen, bzDualE_bzGen]

/-- Exact commutativity `[F_p^{\mathfrak{gl}_m}, F_i^{\mathfrak{sl}_n}] = 0`. -/
theorem bzActF_comm_dualF (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActF (n := n) (m := m) q hq0 p ∘ₗ bzDualF q hq0 i = bzDualF q hq0 i ∘ₗ bzActF q hq0 p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _
    ((bzActKInv q hq0 p).toAlgHom.comp (bzDualKInv q hq0 i).toAlgHom) (AlgHom.id K _) ?_ ?_ ?_
  · intro x y
    have h1 := LinearMap.congr_fun (bzActF_comm_dualKInv q hq0 p i) x
    have h2 := LinearMap.congr_fun (bzDualF_comm_actKInv q hq0 p i) x
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply] at h1 h2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.id_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, bzActF_mul, bzDualF_mul, map_add, sub_mul, mul_sub]
    rw [bzActKInv_comm_dualKInv q hq0 p i x, h1, h2]; abel
  · simp [bzDualF]
  · intro a b
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActF_bzGen, bzDualF_bzGen]
    split_ifs <;> simp [*, bzActF_bzGen, bzDualF_bzGen]

end DualAction


end Papers.arxiv_1210_6437
