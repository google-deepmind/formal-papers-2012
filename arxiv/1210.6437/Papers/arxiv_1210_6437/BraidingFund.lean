/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingAntisym

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Braiding on Fundamental Representations $\bigwedge_q^k \mathbb{C}_q^n$

Constructs the fundamental braiding isomorphism
`fundBraid hq v n k l : fundObj n k ⊗ fundObj n l ≅ fundObj n l ⊗ fundObj n k`
from `ybBraid (jimboRIso hq v n)` via the split embeddings `qExtToTensor` and projections
`tensorToQExt`, and proves:

1. `qExtToTensor_comp_ybBraid` and `ybBraid_comp_tensorToQExt` (intertwining with $\iota_k, \pi_k$).
2. `fundBraid_one_one`: `(fundBraid hq v n 1 1).hom = jimboR hq.sub_inv_ne_zero v n`.
3. Naturality with respect to `qExtComul` and `qExtMul` on both sides
   (`fundBraid_natural_qExtComul_left`, `fundBraid_natural_qExtComul_right`,
   `fundBraid_natural_qExtMul_left`, `fundBraid_natural_qExtMul_right`).
4. Zero-strand compatibility (`fundBraid_zero_left`, `fundBraid_zero_right`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section FundamentalBraiding

variable {K : Type u} [Field K] {q : K}

/-- Scalar multiplication pulls out of the left factor of `⊗ₘ` in `FiniteHopfModuleCat`. -/
theorem smul_tensorHom {n : ℕ}
    {X Y Z W : FiniteHopfModuleCat K (UqSl K q n)} (c : K) (f : X ⟶ Y) (g : Z ⟶ W) :
    (c • f) ⊗ₘ g = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def]

/-- Scalar multiplication pulls out of the right factor of `⊗ₘ` in `FiniteHopfModuleCat`. -/
theorem tensorHom_smul {n : ℕ}
    {X Y Z W : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⟶ Y) (c : K) (g : Z ⟶ W) :
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def]

/-! ### 1. Fundamental Representation Braiding `fundBraid` -/

/-- The braiding isomorphism $\beta_{\bigwedge_q^k, \bigwedge_q^l} : \bigwedge_q^k \mathbb{C}_q^n
\otimes \bigwedge_q^l \mathbb{C}_q^n \xrightarrow{\sim} \bigwedge_q^l \mathbb{C}_q^n \otimes
\bigwedge_q^k \mathbb{C}_q^n$ induced by the Jimbo $R$-matrix `jimboRIso hq v n`. -/
def fundBraid (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) :
    fundObj hq.sub_inv_ne_zero n k ⊗ fundObj hq.sub_inv_ne_zero n l ≅
      fundObj hq.sub_inv_ne_zero n l ⊗ fundObj hq.sub_inv_ne_zero n k :=
  let hq' := hq.sub_inv_ne_zero
  let R := jimboRIso hq' v n
  let fk := quantumFactorial q k
  let fl := quantumFactorial q l
  have hfk : fk ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
  have hfl : fl ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
  have hcomm_hom :
      (heckeAntisym hq' n k ⊗ₘ heckeAntisym hq' n l) ≫ (ybBraid R k l).hom =
        (ybBraid R k l).hom ≫ (heckeAntisym hq' n l ⊗ₘ heckeAntisym hq' n k) := by
    rw [tensorHom_def, Category.assoc, heckeAntisym_comm_braidRight hq' v n l k,
      ← Category.assoc, heckeAntisym_comm_braidLeft hq' v n k l, Category.assoc,
      ← tensorHom_def']
  have hcomm_inv :
      (heckeAntisym hq' n l ⊗ₘ heckeAntisym hq' n k) ≫ (ybBraid R k l).inv =
        (ybBraid R k l).inv ≫ (heckeAntisym hq' n k ⊗ₘ heckeAntisym hq' n l) := by
    have h := congrArg (fun f ↦ (ybBraid R k l).inv ≫ f ≫ (ybBraid R k l).inv) hcomm_hom
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h.symm
  { hom := (fk * fl)⁻¹ • ((qExtToTensor hq' n k ⊗ₘ qExtToTensor hq' n l) ≫
      (ybBraid R k l).hom ≫ (tensorToQExt hq' n l ⊗ₘ tensorToQExt hq' n k))
    inv := (fl * fk)⁻¹ • ((qExtToTensor hq' n l ⊗ₘ qExtToTensor hq' n k) ≫
      (ybBraid R k l).inv ≫ (tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n l))
    hom_inv_id := by
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
      have hmid :
          (tensorToQExt hq' n l ⊗ₘ tensorToQExt hq' n k) ≫
            (qExtToTensor hq' n l ⊗ₘ qExtToTensor hq' n k) =
          heckeAntisym hq' n l ⊗ₘ heckeAntisym hq' n k := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom,
          tensorToQExt_comp_qExtToTensor hq n l, tensorToQExt_comp_qExtToTensor hq n k]
      rw [← Category.assoc (tensorToQExt hq' n l ⊗ₘ _), hmid,
        ← Category.assoc (heckeAntisym hq' n l ⊗ₘ _), hcomm_inv,
        ← Category.assoc (ybBraid R k l).hom, Iso.hom_inv_id_assoc]
      have hmid2 :
          (qExtToTensor hq' n k ⊗ₘ qExtToTensor hq' n l) ≫
            (heckeAntisym hq' n k ⊗ₘ heckeAntisym hq' n l) ≫
            (tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n l) =
          ((fk * fl) * (fk * fl)) • 𝟙 _ := by
        rw [← tensorToQExt_comp_qExtToTensor hq n k, ← tensorToQExt_comp_qExtToTensor hq n l,
          ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom,
          qExtToTensor_comp_tensorToQExt hq' n k, qExtToTensor_comp_tensorToQExt hq' n l,
          ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
          qExtToTensor_comp_tensorToQExt hq' n k, qExtToTensor_comp_tensorToQExt hq' n l]
        simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
          Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
        congr 1; ring
      rw [hmid2, smul_smul]
      have hsc : (fl * fk)⁻¹ * (fk * fl)⁻¹ * (fk * fl * (fk * fl)) = 1 := by
        field_simp [hfk, hfl]
      rw [hsc, one_smul]
    inv_hom_id := by
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
      have hmid :
          (tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n l) ≫
            (qExtToTensor hq' n k ⊗ₘ qExtToTensor hq' n l) =
          heckeAntisym hq' n k ⊗ₘ heckeAntisym hq' n l := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom,
          tensorToQExt_comp_qExtToTensor hq n k, tensorToQExt_comp_qExtToTensor hq n l]
      rw [← Category.assoc (tensorToQExt hq' n k ⊗ₘ _), hmid,
        ← Category.assoc (heckeAntisym hq' n k ⊗ₘ _), hcomm_hom,
        ← Category.assoc (ybBraid R k l).inv, Iso.inv_hom_id_assoc]
      have hmid2 :
          (qExtToTensor hq' n l ⊗ₘ qExtToTensor hq' n k) ≫
            (heckeAntisym hq' n l ⊗ₘ heckeAntisym hq' n k) ≫
            (tensorToQExt hq' n l ⊗ₘ tensorToQExt hq' n k) =
          ((fl * fk) * (fl * fk)) • 𝟙 _ := by
        rw [← tensorToQExt_comp_qExtToTensor hq n l, ← tensorToQExt_comp_qExtToTensor hq n k,
          ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc,
          MonoidalCategory.tensorHom_comp_tensorHom,
          qExtToTensor_comp_tensorToQExt hq' n l, qExtToTensor_comp_tensorToQExt hq' n k,
          ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
          qExtToTensor_comp_tensorToQExt hq' n l, qExtToTensor_comp_tensorToQExt hq' n k]
        simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
          Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
        congr 1; ring
      rw [hmid2, smul_smul]
      have hsc : (fk * fl)⁻¹ * (fl * fk)⁻¹ * (fl * fk * (fl * fk)) = 1 := by
        field_simp [hfk, hfl]
      rw [hsc, one_smul] }

/-- Intertwining of `fundBraid` with `qExtToTensor`:
$(\iota_k \otimes \iota_l) \gg \beta^{\mathrm{tens}}_{k,l} = \beta^{\mathrm{fund}}_{k,l} \gg
(\iota_l \otimes \iota_k)$. -/
theorem qExtToTensor_comp_ybBraid (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) :
    (qExtToTensor hq.sub_inv_ne_zero n k ⊗ₘ qExtToTensor hq.sub_inv_ne_zero n l) ≫
        (ybBraid (jimboRIso hq.sub_inv_ne_zero v n) k l).hom =
      (fundBraid hq v n k l).hom ≫
        (qExtToTensor hq.sub_inv_ne_zero n l ⊗ₘ qExtToTensor hq.sub_inv_ne_zero n k) := by
  let hq' := hq.sub_inv_ne_zero
  let R := jimboRIso hq' v n
  have hfk : quantumFactorial q k ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
  have hfl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
  have hcomm :
      (heckeAntisym hq' n k ⊗ₘ heckeAntisym hq' n l) ≫ (ybBraid R k l).hom =
        (ybBraid R k l).hom ≫ (heckeAntisym hq' n l ⊗ₘ heckeAntisym hq' n k) := by
    rw [tensorHom_def, Category.assoc, heckeAntisym_comm_braidRight hq' v n l k,
      ← Category.assoc, heckeAntisym_comm_braidLeft hq' v n k l, Category.assoc,
      ← tensorHom_def']
  dsimp only [fundBraid]
  rw [Linear.smul_comp, Category.assoc, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom,
    tensorToQExt_comp_qExtToTensor hq n l, tensorToQExt_comp_qExtToTensor hq n k,
    ← hcomm, ← Category.assoc, ← tensorToQExt_comp_qExtToTensor hq n k,
    ← tensorToQExt_comp_qExtToTensor hq n l, ← MonoidalCategory.tensorHom_comp_tensorHom,
    ← Category.assoc (qExtToTensor hq' n k ⊗ₘ _),
    MonoidalCategory.tensorHom_comp_tensorHom,
    qExtToTensor_comp_tensorToQExt hq' n k, qExtToTensor_comp_tensorToQExt hq' n l]
  simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
    Linear.smul_comp, Category.id_comp, smul_smul]
  rw [show (quantumFactorial q k * quantumFactorial q l)⁻¹ *
    (quantumFactorial q l * quantumFactorial q k) = 1 by field_simp [hfk, hfl], one_smul]

/-- Intertwining of `fundBraid` with `tensorToQExt`:
$\beta^{\mathrm{tens}}_{k,l} \gg (\pi_l \otimes \pi_k) = (\pi_k \otimes \pi_l) \gg
\beta^{\mathrm{fund}}_{k,l}$. -/
theorem ybBraid_comp_tensorToQExt (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) :
    (ybBraid (jimboRIso hq.sub_inv_ne_zero v n) k l).hom ≫
        (tensorToQExt hq.sub_inv_ne_zero n l ⊗ₘ tensorToQExt hq.sub_inv_ne_zero n k) =
      (tensorToQExt hq.sub_inv_ne_zero n k ⊗ₘ tensorToQExt hq.sub_inv_ne_zero n l) ≫
        (fundBraid hq v n k l).hom := by
  let hq' := hq.sub_inv_ne_zero
  let R := jimboRIso hq' v n
  have hfk : quantumFactorial q k ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
  have hfl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
  have hcomm :
      (heckeAntisym hq' n k ⊗ₘ heckeAntisym hq' n l) ≫ (ybBraid R k l).hom =
        (ybBraid R k l).hom ≫ (heckeAntisym hq' n l ⊗ₘ heckeAntisym hq' n k) := by
    rw [tensorHom_def, Category.assoc, heckeAntisym_comm_braidRight hq' v n l k,
      ← Category.assoc, heckeAntisym_comm_braidLeft hq' v n k l, Category.assoc,
      ← tensorHom_def']
  dsimp only [fundBraid]
  rw [Linear.comp_smul, ← Category.assoc, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom,
    tensorToQExt_comp_qExtToTensor hq n k, tensorToQExt_comp_qExtToTensor hq n l,
    hcomm, Category.assoc, ← tensorToQExt_comp_qExtToTensor hq n l,
    ← tensorToQExt_comp_qExtToTensor hq n k, ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    qExtToTensor_comp_tensorToQExt hq' n l, qExtToTensor_comp_tensorToQExt hq' n k]
  simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
    Linear.comp_smul, Category.comp_id, smul_smul]
  rw [show (quantumFactorial q k * quantumFactorial q l)⁻¹ *
    (quantumFactorial q k * quantumFactorial q l) = 1 by field_simp [hfk, hfl], one_smul]

/-- `fundBraid` on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$ equals the Jimbo $R$-matrix `jimboR`. -/
theorem fundBraid_one_one (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) :
    (fundBraid hq v n 1 1).hom = jimboR hq.sub_inv_ne_zero v n := by
  let hq' := hq.sub_inv_ne_zero
  have h1 : quantumFactorial q 1 = 1 := by simp [quantumFactorial_def, hq']
  dsimp only [fundBraid]
  rw [h1, mul_one, inv_one, one_smul, qExtToTensor_one, tensorToQExt_one]
  rw [ybBraid_succ, ybBraid_zero, ybBraidOne_succ, ybBraidOne_zero]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, jimboRIso_hom,
    tensorHom_id, id_tensorHom]
  monoidal

/-! ### 2. Naturality with Respect to `qExtComul` and `qExtMul` -/

/-- Naturality of `fundBraid` with respect to `qExtComul` on the left. -/
theorem fundBraid_natural_qExtComul_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n k₁ k₂ l : ℕ) :
    (qExtComul hq.sub_inv_ne_zero n k₁ k₂ ▷ fundObj hq.sub_inv_ne_zero n l) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n k₁) (fundObj hq.sub_inv_ne_zero n k₂)
        (fundObj hq.sub_inv_ne_zero n l)).hom ≫
      (fundObj hq.sub_inv_ne_zero n k₁ ◁ (fundBraid hq v n k₂ l).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n k₁) (fundObj hq.sub_inv_ne_zero n l)
        (fundObj hq.sub_inv_ne_zero n k₂)).inv ≫
      ((fundBraid hq v n k₁ l).hom ▷ fundObj hq.sub_inv_ne_zero n k₂) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n l) (fundObj hq.sub_inv_ne_zero n k₁)
        (fundObj hq.sub_inv_ne_zero n k₂)).hom =
    (fundBraid hq v n (k₁ + k₂) l).hom ≫
      (fundObj hq.sub_inv_ne_zero n l ◁ qExtComul hq.sub_inv_ne_zero n k₁ k₂) := by
  let hq' := hq.sub_inv_ne_zero
  let R := jimboRIso hq' v n
  have hcancel : ∀ f g : fundObj hq' n (k₁ + k₂) ⊗ fundObj hq' n l ⟶
      fundObj hq' n l ⊗ (fundObj hq' n k₁ ⊗ fundObj hq' n k₂),
      f ≫ (qExtToTensor hq' n l ⊗ₘ (qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂)) =
      g ≫ (qExtToTensor hq' n l ⊗ₘ (qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂)) →
      f = g := by
    intro f g h
    have hfl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
    have hfk₁ : quantumFactorial q k₁ ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k₁
    have hfk₂ : quantumFactorial q k₂ ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k₂
    have h2 := congrArg
      (· ≫ (tensorToQExt hq' n l ⊗ₘ (tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂))) h
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      qExtToTensor_comp_tensorToQExt] at h2
    simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
      Linear.comp_smul, Category.comp_id, smul_smul] at h2
    have hsc : (quantumFactorial q k₂ * quantumFactorial q k₁ * quantumFactorial q l) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hfk₂ hfk₁) hfl
    have h3 := congrArg ((quantumFactorial q k₂ * quantumFactorial q k₁ *
      quantumFactorial q l)⁻¹ • ·) h2
    simpa only [smul_smul, inv_mul_cancel₀ hsc, one_smul] using h3
  apply hcancel
  suffices
      ((qExtComul hq' n k₁ k₂ ▷ fundObj hq' n l) ≫
        (α_ (fundObj hq' n k₁) (fundObj hq' n k₂) (fundObj hq' n l)).hom ≫
        (fundObj hq' n k₁ ◁ (fundBraid hq v n k₂ l).hom) ≫
        (α_ (fundObj hq' n k₁) (fundObj hq' n l) (fundObj hq' n k₂)).inv ≫
        ((fundBraid hq v n k₁ l).hom ▷ fundObj hq' n k₂) ≫
        (α_ (fundObj hq' n l) (fundObj hq' n k₁) (fundObj hq' n k₂)).hom) ≫
        (qExtToTensor hq' n l ⊗ₘ (qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂)) ≫
        (monTensPow (fundObj hq' n 1) l ◁ (monTensPowAppend (fundObj hq' n 1) k₁ k₂).hom) =
      ((fundBraid hq v n (k₁ + k₂) l).hom ≫
        (fundObj hq' n l ◁ qExtComul hq' n k₁ k₂)) ≫
        (qExtToTensor hq' n l ⊗ₘ (qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂)) ≫
        (monTensPow (fundObj hq' n 1) l ◁ (monTensPowAppend (fundObj hq' n 1) k₁ k₂).hom) by
    have h := congrArg
      (· ≫ (monTensPow (fundObj hq' n 1) l ◁ (monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv)) this
    simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.comp_id] using h
  have hRHS :
      ((fundBraid hq v n (k₁ + k₂) l).hom ≫
        (fundObj hq' n l ◁ qExtComul hq' n k₁ k₂)) ≫
        (qExtToTensor hq' n l ⊗ₘ (qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂)) ≫
        (monTensPow (fundObj hq' n 1) l ◁ (monTensPowAppend (fundObj hq' n 1) k₁ k₂).hom) =
      (qExtComul hq' n k₁ k₂ ▷ fundObj hq' n l) ≫
        ((qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂) ⊗ₘ qExtToTensor hq' n l) ≫
        ((monTensPowAppend (fundObj hq' n 1) k₁ k₂).hom ▷ monTensPow (fundObj hq' n 1) l) ≫
        (ybBraid R (k₁ + k₂) l).hom := by
    have h1 :
        (fundObj hq' n l ◁ qExtComul hq' n k₁ k₂) ≫
          (qExtToTensor hq' n l ⊗ₘ (qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂)) ≫
          (monTensPow (fundObj hq' n 1) l ◁ (monTensPowAppend (fundObj hq' n 1) k₁ k₂).hom) =
        qExtToTensor hq' n l ⊗ₘ qExtToTensor hq' n (k₁ + k₂) := by
      rw [← qExtToTensor_add hq' n k₁ k₂]
      simp only [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    rw [Category.assoc, h1, ← qExtToTensor_comp_ybBraid hq v n (k₁ + k₂) l,
      ← qExtToTensor_add hq' n k₁ k₂]
    simp only [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]
    rfl
  rw [hRHS, ybBraid_append_left R k₁ k₂ l]
  let V := fundObj hq' n 1
  have hB₁ := qExtToTensor_comp_ybBraid hq v n k₁ l
  have hB₂ := qExtToTensor_comp_ybBraid hq v n k₂ l
  have hstep1 :
      (α_ (fundObj hq' n l) (fundObj hq' n k₁) (fundObj hq' n k₂)).hom ≫
        (qExtToTensor hq' n l ⊗ₘ (qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂)) =
      ((qExtToTensor hq' n l ⊗ₘ qExtToTensor hq' n k₁) ⊗ₘ qExtToTensor hq' n k₂) ≫
        (α_ (monTensPow V l) (monTensPow V k₁) (monTensPow V k₂)).hom :=
    (associator_naturality (qExtToTensor hq' n l) (qExtToTensor hq' n k₁)
      (qExtToTensor hq' n k₂)).symm
  have hstep2 :
      ((fundBraid hq v n k₁ l).hom ▷ fundObj hq' n k₂) ≫
        ((qExtToTensor hq' n l ⊗ₘ qExtToTensor hq' n k₁) ⊗ₘ qExtToTensor hq' n k₂) =
      ((qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n l) ⊗ₘ qExtToTensor hq' n k₂) ≫
        ((ybBraid R k₁ l).hom ▷ monTensPow V k₂) := by
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, ← hB₁, Category.id_comp,
      ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hstep3 :
      (α_ (fundObj hq' n k₁) (fundObj hq' n l) (fundObj hq' n k₂)).inv ≫
        ((qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n l) ⊗ₘ qExtToTensor hq' n k₂) =
      (qExtToTensor hq' n k₁ ⊗ₘ (qExtToTensor hq' n l ⊗ₘ qExtToTensor hq' n k₂)) ≫
        (α_ (monTensPow V k₁) (monTensPow V l) (monTensPow V k₂)).inv :=
    (associator_inv_naturality (qExtToTensor hq' n k₁) (qExtToTensor hq' n l)
      (qExtToTensor hq' n k₂)).symm
  have hstep4 :
      (fundObj hq' n k₁ ◁ (fundBraid hq v n k₂ l).hom) ≫
        (qExtToTensor hq' n k₁ ⊗ₘ (qExtToTensor hq' n l ⊗ₘ qExtToTensor hq' n k₂)) =
      (qExtToTensor hq' n k₁ ⊗ₘ (qExtToTensor hq' n k₂ ⊗ₘ qExtToTensor hq' n l)) ≫
        (monTensPow V k₁ ◁ (ybBraid R k₂ l).hom) := by
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, ← hB₂, Category.id_comp,
      ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hstep5 :
      (α_ (fundObj hq' n k₁) (fundObj hq' n k₂) (fundObj hq' n l)).hom ≫
        (qExtToTensor hq' n k₁ ⊗ₘ (qExtToTensor hq' n k₂ ⊗ₘ qExtToTensor hq' n l)) =
      ((qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂) ⊗ₘ qExtToTensor hq' n l) ≫
        (α_ (monTensPow V k₁) (monTensPow V k₂) (monTensPow V l)).hom :=
    (associator_naturality (qExtToTensor hq' n k₁) (qExtToTensor hq' n k₂)
      (qExtToTensor hq' n l)).symm
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (fundObj hq' n l) _ _).hom, hstep1]
  simp only [Category.assoc]
  rw [← Category.assoc ((fundBraid hq v n k₁ l).hom ▷ _), hstep2]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (fundObj hq' n k₁) (fundObj hq' n l) _).inv, hstep3]
  simp only [Category.assoc]
  rw [← Category.assoc (fundObj hq' n k₁ ◁ _), hstep4]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (fundObj hq' n k₁) (fundObj hq' n k₂) _).hom, hstep5]
  simp only [Category.assoc]
  rfl

/-- Naturality of `fundBraid` with respect to `qExtComul` on the right. -/
theorem fundBraid_natural_qExtComul_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n k l₁ l₂ : ℕ) :
    (fundObj hq.sub_inv_ne_zero n k ◁ qExtComul hq.sub_inv_ne_zero n l₁ l₂) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n k) (fundObj hq.sub_inv_ne_zero n l₁)
        (fundObj hq.sub_inv_ne_zero n l₂)).inv ≫
      ((fundBraid hq v n k l₁).hom ▷ fundObj hq.sub_inv_ne_zero n l₂) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n l₁) (fundObj hq.sub_inv_ne_zero n k)
        (fundObj hq.sub_inv_ne_zero n l₂)).hom ≫
      (fundObj hq.sub_inv_ne_zero n l₁ ◁ (fundBraid hq v n k l₂).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n l₁) (fundObj hq.sub_inv_ne_zero n l₂)
        (fundObj hq.sub_inv_ne_zero n k)).inv =
    (fundBraid hq v n k (l₁ + l₂)).hom ≫
      (qExtComul hq.sub_inv_ne_zero n l₁ l₂ ▷ fundObj hq.sub_inv_ne_zero n k) := by
  let hq' := hq.sub_inv_ne_zero
  let R := jimboRIso hq' v n
  have hcancel : ∀ f g : fundObj hq' n k ⊗ fundObj hq' n (l₁ + l₂) ⟶
      (fundObj hq' n l₁ ⊗ fundObj hq' n l₂) ⊗ fundObj hq' n k,
      f ≫ ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂) ⊗ₘ qExtToTensor hq' n k) =
      g ≫ ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂) ⊗ₘ qExtToTensor hq' n k) →
      f = g := by
    intro f g h
    have hfk : quantumFactorial q k ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
    have hfl₁ : quantumFactorial q l₁ ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l₁
    have hfl₂ : quantumFactorial q l₂ ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l₂
    have h2 := congrArg
      (· ≫ ((tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂) ⊗ₘ tensorToQExt hq' n k)) h
    simp only [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      qExtToTensor_comp_tensorToQExt] at h2
    simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
      Linear.comp_smul, Category.comp_id, smul_smul] at h2
    have hsc : quantumFactorial q k * (quantumFactorial q l₂ * quantumFactorial q l₁) ≠ 0 :=
      mul_ne_zero hfk (mul_ne_zero hfl₂ hfl₁)
    have h3 := congrArg ((quantumFactorial q k *
      (quantumFactorial q l₂ * quantumFactorial q l₁))⁻¹ • ·) h2
    simpa only [smul_smul, inv_mul_cancel₀ hsc, one_smul] using h3
  apply hcancel
  suffices
      ((fundObj hq' n k ◁ qExtComul hq' n l₁ l₂) ≫
        (α_ (fundObj hq' n k) (fundObj hq' n l₁) (fundObj hq' n l₂)).inv ≫
        ((fundBraid hq v n k l₁).hom ▷ fundObj hq' n l₂) ≫
        (α_ (fundObj hq' n l₁) (fundObj hq' n k) (fundObj hq' n l₂)).hom ≫
        (fundObj hq' n l₁ ◁ (fundBraid hq v n k l₂).hom) ≫
        (α_ (fundObj hq' n l₁) (fundObj hq' n l₂) (fundObj hq' n k)).inv) ≫
        ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂) ⊗ₘ qExtToTensor hq' n k) ≫
        ((monTensPowAppend (fundObj hq' n 1) l₁ l₂).hom ▷ monTensPow (fundObj hq' n 1) k) =
      ((fundBraid hq v n k (l₁ + l₂)).hom ≫
        (qExtComul hq' n l₁ l₂ ▷ fundObj hq' n k)) ≫
        ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂) ⊗ₘ qExtToTensor hq' n k) ≫
        ((monTensPowAppend (fundObj hq' n 1) l₁ l₂).hom ▷ monTensPow (fundObj hq' n 1) k) by
    have h := congrArg
      (· ≫ ((monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv ▷ monTensPow (fundObj hq' n 1) k)) this
    simpa only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.comp_id] using h
  have hRHS :
      ((fundBraid hq v n k (l₁ + l₂)).hom ≫
        (qExtComul hq' n l₁ l₂ ▷ fundObj hq' n k)) ≫
        ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂) ⊗ₘ qExtToTensor hq' n k) ≫
        ((monTensPowAppend (fundObj hq' n 1) l₁ l₂).hom ▷ monTensPow (fundObj hq' n 1) k) =
      (fundObj hq' n k ◁ qExtComul hq' n l₁ l₂) ≫
        (qExtToTensor hq' n k ⊗ₘ (qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂)) ≫
        (monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).hom) ≫
        (ybBraid R k (l₁ + l₂)).hom := by
    have h1 :
        (qExtComul hq' n l₁ l₂ ▷ fundObj hq' n k) ≫
          ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂) ⊗ₘ qExtToTensor hq' n k) ≫
          ((monTensPowAppend (fundObj hq' n 1) l₁ l₂).hom ▷ monTensPow (fundObj hq' n 1) k) =
        qExtToTensor hq' n (l₁ + l₂) ⊗ₘ qExtToTensor hq' n k := by
      rw [← qExtToTensor_add hq' n l₁ l₂]
      simp only [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    rw [Category.assoc, h1, ← qExtToTensor_comp_ybBraid hq v n k (l₁ + l₂),
      ← qExtToTensor_add hq' n l₁ l₂]
    simp only [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]
    rfl
  rw [hRHS, ybBraid_append_right R k l₁ l₂]
  let V := fundObj hq' n 1
  have hB₁ := qExtToTensor_comp_ybBraid hq v n k l₁
  have hB₂ := qExtToTensor_comp_ybBraid hq v n k l₂
  have hstep1 :
      (α_ (fundObj hq' n l₁) (fundObj hq' n l₂) (fundObj hq' n k)).inv ≫
        ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂) ⊗ₘ qExtToTensor hq' n k) =
      (qExtToTensor hq' n l₁ ⊗ₘ (qExtToTensor hq' n l₂ ⊗ₘ qExtToTensor hq' n k)) ≫
        (α_ (monTensPow V l₁) (monTensPow V l₂) (monTensPow V k)).inv :=
    (associator_inv_naturality (qExtToTensor hq' n l₁) (qExtToTensor hq' n l₂)
      (qExtToTensor hq' n k)).symm
  have hstep2 :
      (fundObj hq' n l₁ ◁ (fundBraid hq v n k l₂).hom) ≫
        (qExtToTensor hq' n l₁ ⊗ₘ (qExtToTensor hq' n l₂ ⊗ₘ qExtToTensor hq' n k)) =
      (qExtToTensor hq' n l₁ ⊗ₘ (qExtToTensor hq' n k ⊗ₘ qExtToTensor hq' n l₂)) ≫
        (monTensPow V l₁ ◁ (ybBraid R k l₂).hom) := by
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, ← hB₂, Category.id_comp,
      ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hstep3 :
      (α_ (fundObj hq' n l₁) (fundObj hq' n k) (fundObj hq' n l₂)).hom ≫
        (qExtToTensor hq' n l₁ ⊗ₘ (qExtToTensor hq' n k ⊗ₘ qExtToTensor hq' n l₂)) =
      ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n k) ⊗ₘ qExtToTensor hq' n l₂) ≫
        (α_ (monTensPow V l₁) (monTensPow V k) (monTensPow V l₂)).hom :=
    (associator_naturality (qExtToTensor hq' n l₁) (qExtToTensor hq' n k)
      (qExtToTensor hq' n l₂)).symm
  have hstep4 :
      ((fundBraid hq v n k l₁).hom ▷ fundObj hq' n l₂) ≫
        ((qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n k) ⊗ₘ qExtToTensor hq' n l₂) =
      ((qExtToTensor hq' n k ⊗ₘ qExtToTensor hq' n l₁) ⊗ₘ qExtToTensor hq' n l₂) ≫
        ((ybBraid R k l₁).hom ▷ monTensPow V l₂) := by
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, ← hB₁, Category.id_comp,
      ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hstep5 :
      (α_ (fundObj hq' n k) (fundObj hq' n l₁) (fundObj hq' n l₂)).inv ≫
        ((qExtToTensor hq' n k ⊗ₘ qExtToTensor hq' n l₁) ⊗ₘ qExtToTensor hq' n l₂) =
      (qExtToTensor hq' n k ⊗ₘ (qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂)) ≫
        (α_ (monTensPow V k) (monTensPow V l₁) (monTensPow V l₂)).inv :=
    (associator_inv_naturality (qExtToTensor hq' n k) (qExtToTensor hq' n l₁)
      (qExtToTensor hq' n l₂)).symm
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (fundObj hq' n l₁) (fundObj hq' n l₂) _).inv, hstep1]
  simp only [Category.assoc]
  rw [← Category.assoc (fundObj hq' n l₁ ◁ _), hstep2]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (fundObj hq' n l₁) (fundObj hq' n k) _).hom, hstep3]
  simp only [Category.assoc]
  rw [← Category.assoc ((fundBraid hq v n k l₁).hom ▷ _), hstep4]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (fundObj hq' n k) (fundObj hq' n l₁) _).inv, hstep5]
  simp only [Category.assoc]
  rfl

/-- Naturality of `fundBraid` with respect to `qExtMul` on the left. -/
theorem fundBraid_natural_qExtMul_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n k₁ k₂ l : ℕ) :
    (qExtMul hq.sub_inv_ne_zero n k₁ k₂ ▷ fundObj hq.sub_inv_ne_zero n l) ≫
      (fundBraid hq v n (k₁ + k₂) l).hom =
    (α_ (fundObj hq.sub_inv_ne_zero n k₁) (fundObj hq.sub_inv_ne_zero n k₂)
      (fundObj hq.sub_inv_ne_zero n l)).hom ≫
      (fundObj hq.sub_inv_ne_zero n k₁ ◁ (fundBraid hq v n k₂ l).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n k₁) (fundObj hq.sub_inv_ne_zero n l)
        (fundObj hq.sub_inv_ne_zero n k₂)).inv ≫
      ((fundBraid hq v n k₁ l).hom ▷ fundObj hq.sub_inv_ne_zero n k₂) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n l) (fundObj hq.sub_inv_ne_zero n k₁)
        (fundObj hq.sub_inv_ne_zero n k₂)).hom ≫
      (fundObj hq.sub_inv_ne_zero n l ◁ qExtMul hq.sub_inv_ne_zero n k₁ k₂) := by
  let hq' := hq.sub_inv_ne_zero
  let R := jimboRIso hq' v n
  have hcancel : ∀ f g : (fundObj hq' n k₁ ⊗ fundObj hq' n k₂) ⊗ fundObj hq' n l ⟶
      fundObj hq' n l ⊗ fundObj hq' n (k₁ + k₂),
      ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂) ⊗ₘ tensorToQExt hq' n l) ≫ f =
      ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂) ⊗ₘ tensorToQExt hq' n l) ≫ g →
      f = g := by
    intro f g h
    have hfk₁ : quantumFactorial q k₁ ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k₁
    have hfk₂ : quantumFactorial q k₂ ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k₂
    have hfl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
    have h2 := congrArg
      (((qExtToTensor hq' n k₁ ⊗ₘ qExtToTensor hq' n k₂) ⊗ₘ qExtToTensor hq' n l) ≫ ·) h
    simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      qExtToTensor_comp_tensorToQExt] at h2
    simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
      Linear.smul_comp, Category.id_comp, smul_smul] at h2
    have hsc : quantumFactorial q l * (quantumFactorial q k₂ * quantumFactorial q k₁) ≠ 0 :=
      mul_ne_zero hfl (mul_ne_zero hfk₂ hfk₁)
    have h3 := congrArg ((quantumFactorial q l *
      (quantumFactorial q k₂ * quantumFactorial q k₁))⁻¹ • ·) h2
    simpa only [smul_smul, inv_mul_cancel₀ hsc, one_smul] using h3
  apply hcancel
  suffices
      ((monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv ▷ monTensPow (fundObj hq' n 1) l) ≫
        ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂) ⊗ₘ tensorToQExt hq' n l) ≫
        (qExtMul hq' n k₁ k₂ ▷ fundObj hq' n l) ≫ (fundBraid hq v n (k₁ + k₂) l).hom =
      ((monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv ▷ monTensPow (fundObj hq' n 1) l) ≫
        ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂) ⊗ₘ tensorToQExt hq' n l) ≫
        (α_ (fundObj hq' n k₁) (fundObj hq' n k₂) (fundObj hq' n l)).hom ≫
        (fundObj hq' n k₁ ◁ (fundBraid hq v n k₂ l).hom) ≫
        (α_ (fundObj hq' n k₁) (fundObj hq' n l) (fundObj hq' n k₂)).inv ≫
        ((fundBraid hq v n k₁ l).hom ▷ fundObj hq' n k₂) ≫
        (α_ (fundObj hq' n l) (fundObj hq' n k₁) (fundObj hq' n k₂)).hom ≫
        (fundObj hq' n l ◁ qExtMul hq' n k₁ k₂) by
    have h := congrArg
      (((monTensPowAppend (fundObj hq' n 1) k₁ k₂).hom ▷ monTensPow (fundObj hq' n 1) l) ≫ ·) this
    simpa only [← MonoidalCategory.comp_whiskerRight_assoc, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp] using h
  have hLHS :
      ((monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv ▷ monTensPow (fundObj hq' n 1) l) ≫
        ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂) ⊗ₘ tensorToQExt hq' n l) ≫
        (qExtMul hq' n k₁ k₂ ▷ fundObj hq' n l) ≫ (fundBraid hq v n (k₁ + k₂) l).hom =
      (ybBraid R (k₁ + k₂) l).hom ≫
        (monTensPow (fundObj hq' n 1) l ◁ (monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv) ≫
        (tensorToQExt hq' n l ⊗ₘ (tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂)) ≫
        (fundObj hq' n l ◁ qExtMul hq' n k₁ k₂) := by
    have h1 :
        ((monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv ▷ monTensPow (fundObj hq' n 1) l) ≫
          ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂) ⊗ₘ tensorToQExt hq' n l) ≫
          (qExtMul hq' n k₁ k₂ ▷ fundObj hq' n l) =
        tensorToQExt hq' n (k₁ + k₂) ⊗ₘ tensorToQExt hq' n l := by
      rw [← tensorToQExt_add hq' n k₁ k₂]
      simp only [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    have h1' :
        ((monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv ▷ monTensPow (fundObj hq' n 1) l) ≫
          ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂) ⊗ₘ tensorToQExt hq' n l) ≫
          (qExtMul hq' n k₁ k₂ ▷ fundObj hq' n l) ≫ (fundBraid hq v n (k₁ + k₂) l).hom =
        (tensorToQExt hq' n (k₁ + k₂) ⊗ₘ tensorToQExt hq' n l) ≫
          (fundBraid hq v n (k₁ + k₂) l).hom := by
      rw [← h1]; simp only [Category.assoc]
    rw [h1', ← ybBraid_comp_tensorToQExt hq v n (k₁ + k₂) l, ← tensorToQExt_add hq' n k₁ k₂]
    simp only [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    rfl
  rw [hLHS]
  have hyb :
      (ybBraid R (k₁ + k₂) l).hom ≫
        (monTensPow (fundObj hq' n 1) l ◁ (monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv) =
      ((monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv ▷ monTensPow (fundObj hq' n 1) l) ≫
        (α_ (monTensPow (fundObj hq' n 1) k₁) (monTensPow (fundObj hq' n 1) k₂)
          (monTensPow (fundObj hq' n 1) l)).hom ≫
        (monTensPow (fundObj hq' n 1) k₁ ◁ (ybBraid R k₂ l).hom) ≫
        (α_ (monTensPow (fundObj hq' n 1) k₁) (monTensPow (fundObj hq' n 1) l)
          (monTensPow (fundObj hq' n 1) k₂)).inv ≫
        ((ybBraid R k₁ l).hom ▷ monTensPow (fundObj hq' n 1) k₂) ≫
        (α_ (monTensPow (fundObj hq' n 1) l) (monTensPow (fundObj hq' n 1) k₁)
          (monTensPow (fundObj hq' n 1) k₂)).hom := by
    have h := congrArg (fun f ↦
      ((monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv ▷ monTensPow (fundObj hq' n 1) l) ≫ f ≫
      (monTensPow (fundObj hq' n 1) l ◁ (monTensPowAppend (fundObj hq' n 1) k₁ k₂).inv))
      (ybBraid_append_left R k₁ k₂ l)
    simpa only [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] using h
  rw [← Category.assoc (ybBraid R (k₁ + k₂) l).hom, hyb]
  let V := fundObj hq' n 1
  have hB₁ := ybBraid_comp_tensorToQExt hq v n k₁ l
  have hB₂ := ybBraid_comp_tensorToQExt hq v n k₂ l
  have hstep1 :
      (α_ (monTensPow V l) (monTensPow V k₁) (monTensPow V k₂)).hom ≫
        (tensorToQExt hq' n l ⊗ₘ (tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂)) =
      ((tensorToQExt hq' n l ⊗ₘ tensorToQExt hq' n k₁) ⊗ₘ tensorToQExt hq' n k₂) ≫
        (α_ (fundObj hq' n l) (fundObj hq' n k₁) (fundObj hq' n k₂)).hom :=
    (associator_naturality (tensorToQExt hq' n l) (tensorToQExt hq' n k₁)
      (tensorToQExt hq' n k₂)).symm
  have hstep2 :
      ((ybBraid R k₁ l).hom ▷ monTensPow V k₂) ≫
        ((tensorToQExt hq' n l ⊗ₘ tensorToQExt hq' n k₁) ⊗ₘ tensorToQExt hq' n k₂) =
      ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n l) ⊗ₘ tensorToQExt hq' n k₂) ≫
        ((fundBraid hq v n k₁ l).hom ▷ fundObj hq' n k₂) := by
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hB₁, Category.id_comp,
      ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hstep3 :
      (α_ (monTensPow V k₁) (monTensPow V l) (monTensPow V k₂)).inv ≫
        ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n l) ⊗ₘ tensorToQExt hq' n k₂) =
      (tensorToQExt hq' n k₁ ⊗ₘ (tensorToQExt hq' n l ⊗ₘ tensorToQExt hq' n k₂)) ≫
        (α_ (fundObj hq' n k₁) (fundObj hq' n l) (fundObj hq' n k₂)).inv :=
    (associator_inv_naturality (tensorToQExt hq' n k₁) (tensorToQExt hq' n l)
      (tensorToQExt hq' n k₂)).symm
  have hstep4 :
      (monTensPow V k₁ ◁ (ybBraid R k₂ l).hom) ≫
        (tensorToQExt hq' n k₁ ⊗ₘ (tensorToQExt hq' n l ⊗ₘ tensorToQExt hq' n k₂)) =
      (tensorToQExt hq' n k₁ ⊗ₘ (tensorToQExt hq' n k₂ ⊗ₘ tensorToQExt hq' n l)) ≫
        (fundObj hq' n k₁ ◁ (fundBraid hq v n k₂ l).hom) := by
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, hB₂, Category.id_comp,
      ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hstep5 :
      (α_ (monTensPow V k₁) (monTensPow V k₂) (monTensPow V l)).hom ≫
        (tensorToQExt hq' n k₁ ⊗ₘ (tensorToQExt hq' n k₂ ⊗ₘ tensorToQExt hq' n l)) =
      ((tensorToQExt hq' n k₁ ⊗ₘ tensorToQExt hq' n k₂) ⊗ₘ tensorToQExt hq' n l) ≫
        (α_ (fundObj hq' n k₁) (fundObj hq' n k₂) (fundObj hq' n l)).hom :=
    (associator_naturality (tensorToQExt hq' n k₁) (tensorToQExt hq' n k₂)
      (tensorToQExt hq' n l)).symm
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (monTensPow V l) _ _).hom, hstep1]
  simp only [Category.assoc]
  rw [← Category.assoc ((ybBraid R k₁ l).hom ▷ _), hstep2]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (monTensPow V k₁) (monTensPow V l) _).inv, hstep3]
  simp only [Category.assoc]
  rw [← Category.assoc (monTensPow V k₁ ◁ _), hstep4]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (monTensPow V k₁) (monTensPow V k₂) _).hom, hstep5]
  simp only [Category.assoc]

/-- Naturality of `fundBraid` with respect to `qExtMul` on the right. -/
theorem fundBraid_natural_qExtMul_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n k l₁ l₂ : ℕ) :
    (fundObj hq.sub_inv_ne_zero n k ◁ qExtMul hq.sub_inv_ne_zero n l₁ l₂) ≫
      (fundBraid hq v n k (l₁ + l₂)).hom =
    (α_ (fundObj hq.sub_inv_ne_zero n k) (fundObj hq.sub_inv_ne_zero n l₁)
      (fundObj hq.sub_inv_ne_zero n l₂)).inv ≫
      ((fundBraid hq v n k l₁).hom ▷ fundObj hq.sub_inv_ne_zero n l₂) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n l₁) (fundObj hq.sub_inv_ne_zero n k)
        (fundObj hq.sub_inv_ne_zero n l₂)).hom ≫
      (fundObj hq.sub_inv_ne_zero n l₁ ◁ (fundBraid hq v n k l₂).hom) ≫
      (α_ (fundObj hq.sub_inv_ne_zero n l₁) (fundObj hq.sub_inv_ne_zero n l₂)
        (fundObj hq.sub_inv_ne_zero n k)).inv ≫
      (qExtMul hq.sub_inv_ne_zero n l₁ l₂ ▷ fundObj hq.sub_inv_ne_zero n k) := by
  let hq' := hq.sub_inv_ne_zero
  let R := jimboRIso hq' v n
  have hcancel : ∀ f g : fundObj hq' n k ⊗ (fundObj hq' n l₁ ⊗ fundObj hq' n l₂) ⟶
      fundObj hq' n (l₁ + l₂) ⊗ fundObj hq' n k,
      (tensorToQExt hq' n k ⊗ₘ (tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂)) ≫ f =
      (tensorToQExt hq' n k ⊗ₘ (tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂)) ≫ g →
      f = g := by
    intro f g h
    have hfk : quantumFactorial q k ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
    have hfl₁ : quantumFactorial q l₁ ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l₁
    have hfl₂ : quantumFactorial q l₂ ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l₂
    have h2 := congrArg
      ((qExtToTensor hq' n k ⊗ₘ (qExtToTensor hq' n l₁ ⊗ₘ qExtToTensor hq' n l₂)) ≫ ·) h
    simp only [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      qExtToTensor_comp_tensorToQExt] at h2
    simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
      Linear.smul_comp, Category.id_comp, smul_smul] at h2
    have hsc : (quantumFactorial q l₂ * quantumFactorial q l₁) * quantumFactorial q k ≠ 0 :=
      mul_ne_zero (mul_ne_zero hfl₂ hfl₁) hfk
    have h3 := congrArg (((quantumFactorial q l₂ * quantumFactorial q l₁) *
      quantumFactorial q k)⁻¹ • ·) h2
    simpa only [smul_smul, inv_mul_cancel₀ hsc, one_smul] using h3
  apply hcancel
  suffices
      (monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv) ≫
        (tensorToQExt hq' n k ⊗ₘ (tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂)) ≫
        (fundObj hq' n k ◁ qExtMul hq' n l₁ l₂) ≫ (fundBraid hq v n k (l₁ + l₂)).hom =
      (monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv) ≫
        (tensorToQExt hq' n k ⊗ₘ (tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂)) ≫
        (α_ (fundObj hq' n k) (fundObj hq' n l₁) (fundObj hq' n l₂)).inv ≫
        ((fundBraid hq v n k l₁).hom ▷ fundObj hq' n l₂) ≫
        (α_ (fundObj hq' n l₁) (fundObj hq' n k) (fundObj hq' n l₂)).hom ≫
        (fundObj hq' n l₁ ◁ (fundBraid hq v n k l₂).hom) ≫
        (α_ (fundObj hq' n l₁) (fundObj hq' n l₂) (fundObj hq' n k)).inv ≫
        (qExtMul hq' n l₁ l₂ ▷ fundObj hq' n k) by
    have h := congrArg
      ((monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).hom) ≫ ·) this
    simpa only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp] using h
  have hLHS :
      (monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv) ≫
        (tensorToQExt hq' n k ⊗ₘ (tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂)) ≫
        (fundObj hq' n k ◁ qExtMul hq' n l₁ l₂) ≫ (fundBraid hq v n k (l₁ + l₂)).hom =
      (ybBraid R k (l₁ + l₂)).hom ≫
        ((monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv ▷ monTensPow (fundObj hq' n 1) k) ≫
        ((tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂) ⊗ₘ tensorToQExt hq' n k) ≫
        (qExtMul hq' n l₁ l₂ ▷ fundObj hq' n k) := by
    have h1 :
        (monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv) ≫
          (tensorToQExt hq' n k ⊗ₘ (tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂)) ≫
          (fundObj hq' n k ◁ qExtMul hq' n l₁ l₂) =
        tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n (l₁ + l₂) := by
      rw [← tensorToQExt_add hq' n l₁ l₂]
      simp only [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    have h1' :
        (monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv) ≫
          (tensorToQExt hq' n k ⊗ₘ (tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂)) ≫
          (fundObj hq' n k ◁ qExtMul hq' n l₁ l₂) ≫ (fundBraid hq v n k (l₁ + l₂)).hom =
        (tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n (l₁ + l₂)) ≫
          (fundBraid hq v n k (l₁ + l₂)).hom := by
      rw [← h1]; simp only [Category.assoc]
    rw [h1', ← ybBraid_comp_tensorToQExt hq v n k (l₁ + l₂), ← tensorToQExt_add hq' n l₁ l₂]
    simp only [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
    rfl
  rw [hLHS]
  have hyb :
      (ybBraid R k (l₁ + l₂)).hom ≫
        ((monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv ▷ monTensPow (fundObj hq' n 1) k) =
      (monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv) ≫
        (α_ (monTensPow (fundObj hq' n 1) k) (monTensPow (fundObj hq' n 1) l₁)
          (monTensPow (fundObj hq' n 1) l₂)).inv ≫
        ((ybBraid R k l₁).hom ▷ monTensPow (fundObj hq' n 1) l₂) ≫
        (α_ (monTensPow (fundObj hq' n 1) l₁) (monTensPow (fundObj hq' n 1) k)
          (monTensPow (fundObj hq' n 1) l₂)).hom ≫
        (monTensPow (fundObj hq' n 1) l₁ ◁ (ybBraid R k l₂).hom) ≫
        (α_ (monTensPow (fundObj hq' n 1) l₁) (monTensPow (fundObj hq' n 1) l₂)
          (monTensPow (fundObj hq' n 1) k)).inv := by
    have h := congrArg (fun f ↦
      (monTensPow (fundObj hq' n 1) k ◁ (monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv) ≫ f ≫
      ((monTensPowAppend (fundObj hq' n 1) l₁ l₂).inv ▷ monTensPow (fundObj hq' n 1) k))
      (ybBraid_append_right R k l₁ l₂)
    simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, ← MonoidalCategory.comp_whiskerRight,
      Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.comp_id] using h
  rw [← Category.assoc (ybBraid R k (l₁ + l₂)).hom, hyb]
  let V := fundObj hq' n 1
  have hB₁ := ybBraid_comp_tensorToQExt hq v n k l₁
  have hB₂ := ybBraid_comp_tensorToQExt hq v n k l₂
  have hstep1 :
      (α_ (monTensPow V l₁) (monTensPow V l₂) (monTensPow V k)).inv ≫
        ((tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂) ⊗ₘ tensorToQExt hq' n k) =
      (tensorToQExt hq' n l₁ ⊗ₘ (tensorToQExt hq' n l₂ ⊗ₘ tensorToQExt hq' n k)) ≫
        (α_ (fundObj hq' n l₁) (fundObj hq' n l₂) (fundObj hq' n k)).inv :=
    (associator_inv_naturality (tensorToQExt hq' n l₁) (tensorToQExt hq' n l₂)
      (tensorToQExt hq' n k)).symm
  have hstep2 :
      (monTensPow V l₁ ◁ (ybBraid R k l₂).hom) ≫
        (tensorToQExt hq' n l₁ ⊗ₘ (tensorToQExt hq' n l₂ ⊗ₘ tensorToQExt hq' n k)) =
      (tensorToQExt hq' n l₁ ⊗ₘ (tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n l₂)) ≫
        (fundObj hq' n l₁ ◁ (fundBraid hq v n k l₂).hom) := by
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, hB₂, Category.id_comp,
      ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hstep3 :
      (α_ (monTensPow V l₁) (monTensPow V k) (monTensPow V l₂)).hom ≫
        (tensorToQExt hq' n l₁ ⊗ₘ (tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n l₂)) =
      ((tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n k) ⊗ₘ tensorToQExt hq' n l₂) ≫
        (α_ (fundObj hq' n l₁) (fundObj hq' n k) (fundObj hq' n l₂)).hom :=
    (associator_naturality (tensorToQExt hq' n l₁) (tensorToQExt hq' n k)
      (tensorToQExt hq' n l₂)).symm
  have hstep4 :
      ((ybBraid R k l₁).hom ▷ monTensPow V l₂) ≫
        ((tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n k) ⊗ₘ tensorToQExt hq' n l₂) =
      ((tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n l₁) ⊗ₘ tensorToQExt hq' n l₂) ≫
        ((fundBraid hq v n k l₁).hom ▷ fundObj hq' n l₂) := by
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hB₁, Category.id_comp,
      ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hstep5 :
      (α_ (monTensPow V k) (monTensPow V l₁) (monTensPow V l₂)).inv ≫
        ((tensorToQExt hq' n k ⊗ₘ tensorToQExt hq' n l₁) ⊗ₘ tensorToQExt hq' n l₂) =
      (tensorToQExt hq' n k ⊗ₘ (tensorToQExt hq' n l₁ ⊗ₘ tensorToQExt hq' n l₂)) ≫
        (α_ (fundObj hq' n k) (fundObj hq' n l₁) (fundObj hq' n l₂)).inv :=
    (associator_inv_naturality (tensorToQExt hq' n k) (tensorToQExt hq' n l₁)
      (tensorToQExt hq' n l₂)).symm
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (monTensPow V l₁) (monTensPow V l₂) _).inv, hstep1]
  simp only [Category.assoc]
  rw [← Category.assoc (monTensPow V l₁ ◁ _), hstep2]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (monTensPow V l₁) (monTensPow V k) _).hom, hstep3]
  simp only [Category.assoc]
  rw [← Category.assoc ((ybBraid R k l₁).hom ▷ _), hstep4]
  simp only [Category.assoc]
  rw [← Category.assoc (α_ (monTensPow V k) (monTensPow V l₁) _).inv, hstep5]
  simp only [Category.assoc]

/-! ### 3. Zero-Strand ($k = 0$) Compatibility -/

theorem fundBraid_zero_left (hq : IsGenericQuantumParameter q) (v : Kˣ) (n l : ℕ) :
    (fundBraid hq v n 0 l).hom =
      ((fundObjZeroIso hq.sub_inv_ne_zero n).hom ▷ fundObj hq.sub_inv_ne_zero n l) ≫
        (λ_ (fundObj hq.sub_inv_ne_zero n l)).hom ≫
        (ρ_ (fundObj hq.sub_inv_ne_zero n l)).inv ≫
        (fundObj hq.sub_inv_ne_zero n l ◁ (fundObjZeroIso hq.sub_inv_ne_zero n).inv) := by
  let hq' := hq.sub_inv_ne_zero
  have hfl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
  have hf0 : quantumFactorial q 0 = 1 := by simp [quantumFactorial_def]
  dsimp only [fundBraid]
  rw [hf0, one_mul, qExtToTensor_zero, tensorToQExt_zero, ybBraid_zero]
  simp only [Iso.trans_hom, Iso.symm_hom]
  have hnat :
      ((fundObjZeroIso hq' n).hom ⊗ₘ qExtToTensor hq' n l) ≫
        ((λ_ (monTensPow (fundObj hq' n 1) l)).hom ≫
          (ρ_ (monTensPow (fundObj hq' n 1) l)).inv) ≫
        (tensorToQExt hq' n l ⊗ₘ (fundObjZeroIso hq' n).inv) =
      ((fundObjZeroIso hq' n).hom ▷ fundObj hq' n l) ≫
        (λ_ (fundObj hq' n l)).hom ≫
        (qExtToTensor hq' n l ≫ tensorToQExt hq' n l) ≫
        (ρ_ (fundObj hq' n l)).inv ≫
        (fundObj hq' n l ◁ (fundObjZeroIso hq' n).inv) := by
    have hL :
        ((fundObjZeroIso hq' n).hom ⊗ₘ qExtToTensor hq' n l) ≫
          (λ_ (monTensPow (fundObj hq' n 1) l)).hom =
        ((fundObjZeroIso hq' n).hom ▷ fundObj hq' n l) ≫
          (λ_ (fundObj hq' n l)).hom ≫ qExtToTensor hq' n l := by
      rw [tensorHom_def, Category.assoc, ← leftUnitor_naturality]
    have hR :
        (ρ_ (monTensPow (fundObj hq' n 1) l)).inv ≫
          (tensorToQExt hq' n l ⊗ₘ (fundObjZeroIso hq' n).inv) =
        tensorToQExt hq' n l ≫ (ρ_ (fundObj hq' n l)).inv ≫
          (fundObj hq' n l ◁ (fundObjZeroIso hq' n).inv) := by
      rw [tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]
    rw [← Category.assoc ((fundObjZeroIso hq' n).hom ⊗ₘ _),
      ← Category.assoc ((fundObjZeroIso hq' n).hom ⊗ₘ _), hL, Category.assoc, Category.assoc,
      hR]
    simp only [Category.assoc]
  rw [hnat, qExtToTensor_comp_tensorToQExt hq' n l]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
    inv_mul_cancel₀ hfl, one_smul]

theorem fundBraid_zero_right (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k : ℕ) :
    (fundBraid hq v n k 0).hom =
      (fundObj hq.sub_inv_ne_zero n k ◁ (fundObjZeroIso hq.sub_inv_ne_zero n).hom) ≫
        (ρ_ (fundObj hq.sub_inv_ne_zero n k)).hom ≫
        (λ_ (fundObj hq.sub_inv_ne_zero n k)).inv ≫
        ((fundObjZeroIso hq.sub_inv_ne_zero n).inv ▷ fundObj hq.sub_inv_ne_zero n k) := by
  let hq' := hq.sub_inv_ne_zero
  let R := jimboRIso hq' v n
  have hfk : quantumFactorial q k ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
  have hf0 : quantumFactorial q 0 = 1 := by simp [quantumFactorial_def]
  have hyb0 : ∀ m : ℕ,
      (ybBraid R m 0).hom =
        (ρ_ (monTensPow (fundObj hq' n 1) m)).hom ≫
          (λ_ (monTensPow (fundObj hq' n 1) m)).inv := by
    intro m
    induction m with
    | zero =>
      rw [ybBraid_zero]; simp only [Iso.trans_hom, Iso.symm_hom]; monoidal
    | succ m ih =>
      rw [ybBraid_succ, ybBraidOne_zero]
      simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
        tensorHom_id, id_tensorHom]
      rw [ih]
      monoidal
  dsimp only [fundBraid]
  rw [hf0, mul_one, hyb0 k, qExtToTensor_zero, tensorToQExt_zero]
  have hnat :
      (qExtToTensor hq' n k ⊗ₘ (fundObjZeroIso hq' n).hom) ≫
        ((ρ_ (monTensPow (fundObj hq' n 1) k)).hom ≫
          (λ_ (monTensPow (fundObj hq' n 1) k)).inv) ≫
        ((fundObjZeroIso hq' n).inv ⊗ₘ tensorToQExt hq' n k) =
      (fundObj hq' n k ◁ (fundObjZeroIso hq' n).hom) ≫
        (ρ_ (fundObj hq' n k)).hom ≫
        (qExtToTensor hq' n k ≫ tensorToQExt hq' n k) ≫
        (λ_ (fundObj hq' n k)).inv ≫
        ((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k) := by
    have hL :
        (qExtToTensor hq' n k ⊗ₘ (fundObjZeroIso hq' n).hom) ≫
          (ρ_ (monTensPow (fundObj hq' n 1) k)).hom =
        (fundObj hq' n k ◁ (fundObjZeroIso hq' n).hom) ≫
          (ρ_ (fundObj hq' n k)).hom ≫ qExtToTensor hq' n k := by
      rw [tensorHom_def', Category.assoc, ← rightUnitor_naturality]
    have hR :
        (λ_ (monTensPow (fundObj hq' n 1) k)).inv ≫
          ((fundObjZeroIso hq' n).inv ⊗ₘ tensorToQExt hq' n k) =
        tensorToQExt hq' n k ≫ (λ_ (fundObj hq' n k)).inv ≫
          ((fundObjZeroIso hq' n).inv ▷ fundObj hq' n k) := by
      rw [tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc]
    rw [← Category.assoc (qExtToTensor hq' n k ⊗ₘ _), ← Category.assoc (qExtToTensor hq' n k ⊗ₘ _),
      hL, Category.assoc, Category.assoc, hR]
    simp only [Category.assoc]
  rw [hnat, qExtToTensor_comp_tensorToQExt hq' n k]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
    inv_mul_cancel₀ hfk, one_smul]

end FundamentalBraiding

end Papers.arxiv_1210_6437
