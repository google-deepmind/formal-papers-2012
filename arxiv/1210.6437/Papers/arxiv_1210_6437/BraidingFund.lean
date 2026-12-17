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
`fundBraid hq v n k l : fundObj K q n k ⊗ fundObj K q n l ≅ fundObj K q n l ⊗ fundObj K q n k`,
for `hq : IsGenericQuantumParameter q`, from `ybBraid (jimboRIso hq.ne_zero v n)` via the split
embeddings `qExtToTensor` and projections `tensorToQExt`, and proves:

1. `qExtToTensor_comp_ybBraid` and `ybBraid_comp_tensorToQExt` (intertwining with $\iota_k, \pi_k$).
2. `fundBraid_one_one`: `(fundBraid hq v n 1 1).hom = jimboR q v n`.
3. Naturality with respect to `qExtSplit` and `qExtMerge` on both sides, for all labels
   (`fundBraid_natural_qExtSplit_left`, `fundBraid_natural_qExtSplit_right`,
   `fundBraid_natural_qExtMerge_left`, `fundBraid_natural_qExtMerge_right`).
4. Zero-strand compatibility (`fundBraid_zero_left`, `fundBraid_zero_right`).

The construction and the naturality statements are carried out once, for the isomorphism
`fundBraidOf` induced by an arbitrary operator satisfying `IsHeckeYangBaxter`
(`fundBraidOf_natural_qExtSplit_left`, `fundBraidOf_natural_qExtMerge_left`,
`fundBraidOf_zero_left`). `fundBraid` is `fundBraidOf` at the normalized $R$-matrix, and
`fundBraidOf` at the inverse $R$-matrix is the inverse of `fundBraid` with the two labels exchanged
(`fundBraidOf_jimboRIso_symm`), so each statement with the moving strand on the right is the
statement with it on the left for the inverse operator, inverted.

In the proof of Theorem 6.2.1 this file provides the braiding on pairs of generating objects of
$\mathcal{R}ep(\mathrm{SL}_n)$ and its naturality with respect to the generating morphisms;
`BraidingTop`, `BraidingTensor` and `BraidingLadderNat` extend both to tensor products.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section FundamentalBraiding

variable {K : Type u} [Field K] {q : K}

attribute [local instance] isSplitEpi_tensorHom isSplitMono_tensorHom

/-- For generic `q` the projection `tensorToQExt` is a split epimorphism: `qExtToTensor` divided
by the quantum factorial `[k]!` is a section. -/
private theorem isSplitEpi_tensorToQExt (hq : IsGenericQuantumParameter q)
    (n k : ℕ) : IsSplitEpi (tensorToQExt q n k) :=
  ⟨⟨⟨(quantumFactorial q k)⁻¹ • qExtToTensor q n k, by
    rw [Linear.smul_comp, qExtToTensor_comp_tensorToQExt hq.sub_inv_ne_zero, smul_smul,
      inv_mul_cancel₀ (forall_quantumFactorial_ne_zero_iff.mpr hq k), one_smul]⟩⟩⟩

/-- For generic `q` the embedding `qExtToTensor` is a split monomorphism: `tensorToQExt` divided
by the quantum factorial `[k]!` is a retraction. -/
private theorem isSplitMono_qExtToTensor (hq : IsGenericQuantumParameter q)
    (n k : ℕ) : IsSplitMono (qExtToTensor q n k) :=
  ⟨⟨⟨(quantumFactorial q k)⁻¹ • tensorToQExt q n k, by
    rw [Linear.comp_smul, qExtToTensor_comp_tensorToQExt hq.sub_inv_ne_zero, smul_smul,
      inv_mul_cancel₀ (forall_quantumFactorial_ne_zero_iff.mpr hq k), one_smul]⟩⟩⟩

/-! ### The braiding of fundamental representations from a Hecke Yang–Baxter operator -/

section Of

variable {n : ℕ}

/-- A morphism `b` between tensor powers that commutes with the antisymmetrizers restricts to the
exterior powers: its compression by $\iota$ and $\pi$ is intertwined with `b` by $\iota$. -/
private theorem qExtToTensor_comp_eq (hq : IsGenericQuantumParameter q) {k l : ℕ}
    {b : tensorPow (fundObj K q n 1) k ⊗ tensorPow (fundObj K q n 1) l ⟶
      tensorPow (fundObj K q n 1) l ⊗ tensorPow (fundObj K q n 1) k}
    (hb : (heckeAntisym q n k ⊗ₘ heckeAntisym q n l) ≫ b =
      b ≫ (heckeAntisym q n l ⊗ₘ heckeAntisym q n k)) :
    (qExtToTensor q n k ⊗ₘ qExtToTensor q n l) ≫ b =
      ((quantumFactorial q k * quantumFactorial q l)⁻¹ •
        ((qExtToTensor q n k ⊗ₘ qExtToTensor q n l) ≫ b ≫
          (tensorToQExt q n l ⊗ₘ tensorToQExt q n k))) ≫
        (qExtToTensor q n l ⊗ₘ qExtToTensor q n k) := by
  have hfk : quantumFactorial q k ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
  have hfl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
  rw [Linear.smul_comp, Category.assoc, Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom,
    tensorToQExt_comp_qExtToTensor hq n l, tensorToQExt_comp_qExtToTensor hq n k,
    ← hb, ← Category.assoc, ← tensorToQExt_comp_qExtToTensor hq n k,
    ← tensorToQExt_comp_qExtToTensor hq n l, ← MonoidalCategory.tensorHom_comp_tensorHom,
    ← Category.assoc (qExtToTensor q n k ⊗ₘ _),
    MonoidalCategory.tensorHom_comp_tensorHom,
    qExtToTensor_comp_tensorToQExt hq.sub_inv_ne_zero n k,
    qExtToTensor_comp_tensorToQExt hq.sub_inv_ne_zero n l]
  simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
    Linear.smul_comp, Category.id_comp, smul_smul]
  rw [show (quantumFactorial q k * quantumFactorial q l)⁻¹ *
    (quantumFactorial q l * quantumFactorial q k) = 1 by field_simp [hfk, hfl], one_smul]

/-- A morphism `b` between tensor powers that commutes with the antisymmetrizers restricts to the
exterior powers: its compression by $\iota$ and $\pi$ is intertwined with `b` by $\pi$. -/
private theorem comp_tensorToQExt_eq (hq : IsGenericQuantumParameter q) {k l : ℕ}
    {b : tensorPow (fundObj K q n 1) k ⊗ tensorPow (fundObj K q n 1) l ⟶
      tensorPow (fundObj K q n 1) l ⊗ tensorPow (fundObj K q n 1) k}
    (hb : (heckeAntisym q n k ⊗ₘ heckeAntisym q n l) ≫ b =
      b ≫ (heckeAntisym q n l ⊗ₘ heckeAntisym q n k)) :
    b ≫ (tensorToQExt q n l ⊗ₘ tensorToQExt q n k) =
      (tensorToQExt q n k ⊗ₘ tensorToQExt q n l) ≫
        ((quantumFactorial q k * quantumFactorial q l)⁻¹ •
          ((qExtToTensor q n k ⊗ₘ qExtToTensor q n l) ≫ b ≫
            (tensorToQExt q n l ⊗ₘ tensorToQExt q n k))) := by
  have hfk : quantumFactorial q k ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq k
  have hfl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
  rw [Linear.comp_smul, ← Category.assoc, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom,
    tensorToQExt_comp_qExtToTensor hq n k, tensorToQExt_comp_qExtToTensor hq n l,
    hb, Category.assoc, ← tensorToQExt_comp_qExtToTensor hq n l,
    ← tensorToQExt_comp_qExtToTensor hq n k, ← MonoidalCategory.tensorHom_comp_tensorHom,
    Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
    qExtToTensor_comp_tensorToQExt hq.sub_inv_ne_zero n l,
    qExtToTensor_comp_tensorToQExt hq.sub_inv_ne_zero n k]
  simp only [smul_tensorHom, tensorHom_smul, MonoidalCategory.id_tensorHom_id,
    Linear.comp_smul, Category.comp_id, smul_smul]
  rw [show (quantumFactorial q k * quantumFactorial q l)⁻¹ *
    (quantumFactorial q k * quantumFactorial q l) = 1 by field_simp [hfk, hfl], one_smul]

variable {R : fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1}

/-- The inverse of the braiding of tensor powers commutes with the antisymmetrizers. -/
private theorem heckeAntisym_tensorHom_comp_ybBraid_inv (hR : IsHeckeYangBaxter n R)
    (k l : ℕ) :
    (heckeAntisym q n l ⊗ₘ heckeAntisym q n k) ≫ (ybBraid R k l).inv =
      (ybBraid R k l).inv ≫ (heckeAntisym q n k ⊗ₘ heckeAntisym q n l) := by
  rw [Iso.comp_inv_eq, Category.assoc, heckeAntisym_tensorHom_comp_ybBraid hR,
    Iso.inv_hom_id_assoc]

/-- The isomorphism $\bigwedge_q^k \mathbb{C}_q^n \otimes \bigwedge_q^l \mathbb{C}_q^n
\xrightarrow{\sim} \bigwedge_q^l \mathbb{C}_q^n \otimes \bigwedge_q^k \mathbb{C}_q^n$ induced by a
Hecke Yang–Baxter operator `R` on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$: the braiding
`ybBraid R k l` of tensor powers, restricted along the embeddings `qExtToTensor` and projections
`tensorToQExt`. For `R` the normalized $R$-matrix this is the braiding `fundBraid` of §6.2, and for
its inverse it is the inverse braiding. -/
def fundBraidOf (hq : IsGenericQuantumParameter q) (hR : IsHeckeYangBaxter n R) (k l : ℕ) :
    fundObj K q n k ⊗ fundObj K q n l ≅ fundObj K q n l ⊗ fundObj K q n k where
  hom := (quantumFactorial q k * quantumFactorial q l)⁻¹ •
    ((qExtToTensor q n k ⊗ₘ qExtToTensor q n l) ≫
      (ybBraid R k l).hom ≫ (tensorToQExt q n l ⊗ₘ tensorToQExt q n k))
  inv := (quantumFactorial q l * quantumFactorial q k)⁻¹ •
    ((qExtToTensor q n l ⊗ₘ qExtToTensor q n k) ≫
      (ybBraid R k l).inv ≫ (tensorToQExt q n k ⊗ₘ tensorToQExt q n l))
  hom_inv_id := by
    have := isSplitMono_qExtToTensor hq n k
    have := isSplitMono_qExtToTensor hq n l
    rw [← cancel_mono (qExtToTensor q n k ⊗ₘ qExtToTensor q n l), Category.assoc,
      ← qExtToTensor_comp_eq hq (heckeAntisym_tensorHom_comp_ybBraid_inv hR k l),
      ← reassoc_of% qExtToTensor_comp_eq hq (heckeAntisym_tensorHom_comp_ybBraid hR k l),
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    have := isSplitMono_qExtToTensor hq n k
    have := isSplitMono_qExtToTensor hq n l
    rw [← cancel_mono (qExtToTensor q n l ⊗ₘ qExtToTensor q n k), Category.assoc,
      ← qExtToTensor_comp_eq hq (heckeAntisym_tensorHom_comp_ybBraid hR k l),
      ← reassoc_of% qExtToTensor_comp_eq hq (heckeAntisym_tensorHom_comp_ybBraid_inv hR k l),
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- The braiding induced by the inverse Yang–Baxter operator is the inverse braiding. -/
theorem fundBraidOf_symm (hq : IsGenericQuantumParameter q) (hR : IsHeckeYangBaxter n R)
    (hR' : IsHeckeYangBaxter n R.symm) (k l : ℕ) :
    fundBraidOf hq hR' l k = (fundBraidOf hq hR k l).symm := by
  ext
  simp only [fundBraidOf, ybBraid_symm, Iso.symm_hom]

/-- Intertwining of `fundBraidOf` with `qExtToTensor`:
$(\iota_k \otimes \iota_l) \gg \beta^{\mathrm{tens}}_{k,l} = \beta^{\mathrm{fund}}_{k,l} \gg
(\iota_l \otimes \iota_k)$. -/
theorem qExtToTensor_comp_ybBraid (hq : IsGenericQuantumParameter q)
    (hR : IsHeckeYangBaxter n R) (k l : ℕ) :
    (qExtToTensor q n k ⊗ₘ qExtToTensor q n l) ≫ (ybBraid R k l).hom =
      (fundBraidOf hq hR k l).hom ≫ (qExtToTensor q n l ⊗ₘ qExtToTensor q n k) :=
  qExtToTensor_comp_eq hq (heckeAntisym_tensorHom_comp_ybBraid hR k l)

/-- Intertwining of `fundBraidOf` with `tensorToQExt`:
$\beta^{\mathrm{tens}}_{k,l} \gg (\pi_l \otimes \pi_k) = (\pi_k \otimes \pi_l) \gg
\beta^{\mathrm{fund}}_{k,l}$. -/
theorem ybBraid_comp_tensorToQExt (hq : IsGenericQuantumParameter q)
    (hR : IsHeckeYangBaxter n R) (k l : ℕ) :
    (ybBraid R k l).hom ≫ (tensorToQExt q n l ⊗ₘ tensorToQExt q n k) =
      (tensorToQExt q n k ⊗ₘ tensorToQExt q n l) ≫ (fundBraidOf hq hR k l).hom :=
  comp_tensorToQExt_eq hq (heckeAntisym_tensorHom_comp_ybBraid hR k l)

/-- Naturality of `fundBraidOf` with respect to `qExtSplit` in the first variable, for all labels:
moving $\bigwedge_q^m$ past $\bigwedge_q^l$ and splitting is splitting and moving the two parts
one after the other. Applied to the inverse Yang–Baxter operator this is naturality of the
braiding in the second variable. -/
theorem fundBraidOf_natural_qExtSplit_left (hq : IsGenericQuantumParameter q)
    (hR : IsHeckeYangBaxter n R) (m k₁ k₂ l : ℕ) :
    (qExtSplit q n m k₁ k₂ ▷ fundObj K q n l) ≫
      (α_ (fundObj K q n k₁) (fundObj K q n k₂) (fundObj K q n l)).hom ≫
      (fundObj K q n k₁ ◁ (fundBraidOf hq hR k₂ l).hom) ≫
      (α_ (fundObj K q n k₁) (fundObj K q n l) (fundObj K q n k₂)).inv ≫
      ((fundBraidOf hq hR k₁ l).hom ▷ fundObj K q n k₂) ≫
      (α_ (fundObj K q n l) (fundObj K q n k₁) (fundObj K q n k₂)).hom =
    (fundBraidOf hq hR m l).hom ≫ (fundObj K q n l ◁ qExtSplit q n m k₁ k₂) := by
  by_cases h : k₁ + k₂ = m
  swap
  · rw [qExtSplit_eq_zero h, MonoidalPreadditive.zero_whiskerRight,
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  obtain rfl : m = k₂ + k₁ := by omega
  have := isSplitMono_qExtToTensor hq n l
  have := isSplitMono_qExtToTensor hq n k₁
  have := isSplitMono_qExtToTensor hq n k₂
  have hι : (fundObj K q n l ◁ qExtSplit q n (k₂ + k₁) k₁ k₂) ≫
      (qExtToTensor q n l ⊗ₘ (qExtToTensor q n k₁ ⊗ₘ qExtToTensor q n k₂)) ≫
      (tensorPow (fundObj K q n 1) l ◁ (tensorPowAddIso (fundObj K q n 1) k₁ k₂).hom) =
      qExtToTensor q n l ⊗ₘ qExtToTensor q n (k₂ + k₁) := by
    rw [← qExtToTensor_add hq.sub_inv_ne_zero n k₁ k₂]
    simp only [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [← cancel_mono ((qExtToTensor q n l ⊗ₘ (qExtToTensor q n k₁ ⊗ₘ qExtToTensor q n k₂)) ≫
    (tensorPow (fundObj K q n 1) l ◁ (tensorPowAddIso (fundObj K q n 1) k₁ k₂).hom))]
  simp only [Category.assoc]
  rw [hι, ← qExtToTensor_comp_ybBraid hq hR (k₂ + k₁) l,
    ← qExtToTensor_add hq.sub_inv_ne_zero n k₁ k₂,
    ← reassoc_of% tensorHom_comp_whiskerLeft_comp_whiskerRight
      (qExtToTensor_comp_ybBraid hq hR k₁ l) (qExtToTensor_comp_ybBraid hq hR k₂ l),
    ← ybBraid_add_left R k₁ k₂ l]
  simp only [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id]

/-- Naturality of `fundBraidOf` with respect to `qExtMerge` in the first variable, for all labels:
merging and moving $\bigwedge_q^m$ past $\bigwedge_q^l$ is moving the two parts one after the
other and merging. Applied to the inverse Yang–Baxter operator this is naturality of the braiding
in the second variable. -/
theorem fundBraidOf_natural_qExtMerge_left (hq : IsGenericQuantumParameter q)
    (hR : IsHeckeYangBaxter n R) (k₁ k₂ m l : ℕ) :
    (qExtMerge q n k₁ k₂ m ▷ fundObj K q n l) ≫ (fundBraidOf hq hR m l).hom =
    (α_ (fundObj K q n k₁) (fundObj K q n k₂) (fundObj K q n l)).hom ≫
      (fundObj K q n k₁ ◁ (fundBraidOf hq hR k₂ l).hom) ≫
      (α_ (fundObj K q n k₁) (fundObj K q n l) (fundObj K q n k₂)).inv ≫
      ((fundBraidOf hq hR k₁ l).hom ▷ fundObj K q n k₂) ≫
      (α_ (fundObj K q n l) (fundObj K q n k₁) (fundObj K q n k₂)).hom ≫
      (fundObj K q n l ◁ qExtMerge q n k₁ k₂ m) := by
  by_cases h : k₁ + k₂ = m
  swap
  · simp only [qExtMerge_eq_zero h, MonoidalPreadditive.zero_whiskerRight,
      MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
  obtain rfl : m = k₂ + k₁ := by omega
  have := isSplitEpi_tensorToQExt hq n k₁
  have := isSplitEpi_tensorToQExt hq n k₂
  have := isSplitEpi_tensorToQExt hq n l
  have hπ : (tensorToQExt q n k₁ ⊗ₘ tensorToQExt q n k₂) ≫ qExtMerge q n k₁ k₂ (k₂ + k₁) =
      (tensorPowAddIso (fundObj K q n 1) k₁ k₂).hom ≫ tensorToQExt q n (k₂ + k₁) := by
    rw [← tensorToQExt_add n k₁ k₂, Iso.hom_inv_id_assoc]
  have hπ₁ : ((tensorToQExt q n k₁ ⊗ₘ tensorToQExt q n k₂) ⊗ₘ tensorToQExt q n l) ≫
      (qExtMerge q n k₁ k₂ (k₂ + k₁) ▷ fundObj K q n l) =
      ((tensorPowAddIso (fundObj K q n 1) k₁ k₂).hom ▷ tensorPow (fundObj K q n 1) l) ≫
        (tensorToQExt q n (k₂ + k₁) ⊗ₘ tensorToQExt q n l) := by
    rw [← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, hπ, Category.comp_id,
      ← tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have hπ₂ : (tensorToQExt q n l ⊗ₘ (tensorToQExt q n k₁ ⊗ₘ tensorToQExt q n k₂)) ≫
      (fundObj K q n l ◁ qExtMerge q n k₁ k₂ (k₂ + k₁)) =
      (tensorPow (fundObj K q n 1) l ◁ (tensorPowAddIso (fundObj K q n 1) k₁ k₂).hom) ≫
        (tensorToQExt q n l ⊗ₘ tensorToQExt q n (k₂ + k₁)) := by
    rw [← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, hπ, Category.comp_id,
      ← id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  rw [← cancel_epi ((tensorToQExt q n k₁ ⊗ₘ tensorToQExt q n k₂) ⊗ₘ tensorToQExt q n l),
    reassoc_of% tensorHom_comp_whiskerLeft_comp_whiskerRight
      (ybBraid_comp_tensorToQExt hq hR k₁ l).symm (ybBraid_comp_tensorToQExt hq hR k₂ l).symm,
    reassoc_of% hπ₁, ← ybBraid_comp_tensorToQExt hq hR (k₂ + k₁) l,
    reassoc_of% ybBraid_add_left R k₁ k₂ l, hπ₂]

/-- The isomorphism `fundBraidOf` for $k = 0$ is the composite of unitors, under the
identification of $\bigwedge_q^0$ with the unit object. -/
theorem fundBraidOf_zero_left (hq : IsGenericQuantumParameter q)
    (hR : IsHeckeYangBaxter n R) (l : ℕ) :
    (fundBraidOf hq hR 0 l).hom =
      ((fundObjZeroIso q n).hom ▷ fundObj K q n l) ≫ (λ_ (fundObj K q n l)).hom ≫
        (ρ_ (fundObj K q n l)).inv ≫ (fundObj K q n l ◁ (fundObjZeroIso q n).inv) := by
  have hfl : quantumFactorial q l ≠ 0 := forall_quantumFactorial_ne_zero_iff.mpr hq l
  have hf0 : quantumFactorial q 0 = 1 := by simp [quantumFactorial_def]
  dsimp only [fundBraidOf]
  rw [hf0, one_mul, qExtToTensor_zero, tensorToQExt_zero, ybBraid_zero]
  simp only [Iso.trans_hom, Iso.symm_hom]
  have hnat :
      ((fundObjZeroIso q n).hom ⊗ₘ qExtToTensor q n l) ≫
        ((λ_ (tensorPow (fundObj K q n 1) l)).hom ≫
          (ρ_ (tensorPow (fundObj K q n 1) l)).inv) ≫
        (tensorToQExt q n l ⊗ₘ (fundObjZeroIso q n).inv) =
      ((fundObjZeroIso q n).hom ▷ fundObj K q n l) ≫
        (λ_ (fundObj K q n l)).hom ≫
        (qExtToTensor q n l ≫ tensorToQExt q n l) ≫
        (ρ_ (fundObj K q n l)).inv ≫
        (fundObj K q n l ◁ (fundObjZeroIso q n).inv) := by
    rw [tensorHom_def, tensorHom_def, Category.assoc, Category.assoc, Category.assoc,
      leftUnitor_naturality_assoc, ← rightUnitor_inv_naturality_assoc]
  rw [hnat, qExtToTensor_comp_tensorToQExt hq.sub_inv_ne_zero n l]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
    inv_mul_cancel₀ hfl, one_smul]

end Of

/-! ### The braiding `fundBraid` -/

/-- The braiding isomorphism $\beta_{\bigwedge_q^k, \bigwedge_q^l} : \bigwedge_q^k \mathbb{C}_q^n
\otimes \bigwedge_q^l \mathbb{C}_q^n \xrightarrow{\sim} \bigwedge_q^l \mathbb{C}_q^n \otimes
\bigwedge_q^k \mathbb{C}_q^n$ induced by the Jimbo $R$-matrix `jimboRIso hq.ne_zero v n`. -/
def fundBraid (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) :
    fundObj K q n k ⊗ fundObj K q n l ≅
      fundObj K q n l ⊗ fundObj K q n k :=
  fundBraidOf hq (isHeckeYangBaxter_jimboRIso hq.ne_zero v n) k l

/-- The braiding `fundBraid` is `fundBraidOf` for the normalized $R$-matrix. -/
theorem fundBraid_eq_fundBraidOf (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) :
    fundBraid hq v n k l =
      fundBraidOf hq (isHeckeYangBaxter_jimboRIso hq.ne_zero v n) k l := by
  rfl

/-- The inverse braiding is `fundBraidOf` for the inverse of the normalized $R$-matrix. -/
theorem fundBraidOf_jimboRIso_symm (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k l : ℕ) :
    fundBraidOf hq (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n) l k =
      (fundBraid hq v n k l).symm :=
  fundBraidOf_symm hq _ _ k l

/-- `fundBraid` on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$ equals the Jimbo $R$-matrix `jimboR`. -/
theorem fundBraid_one_one (hq : IsGenericQuantumParameter q) (v : Kˣ) (n : ℕ) :
    (fundBraid hq v n 1 1).hom = jimboR q v n := by
  let hq' := hq.sub_inv_ne_zero
  have h1 : quantumFactorial q 1 = 1 := by simp [quantumFactorial_def, hq']
  dsimp only [fundBraid, fundBraidOf]
  rw [h1, mul_one, inv_one, one_smul, qExtToTensor_one, tensorToQExt_one]
  rw [ybBraid_succ, ybBraid_zero, ybBraidOne_succ, ybBraidOne_zero]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, jimboRIso_hom,
    tensorHom_id, id_tensorHom]
  monoidal

/-! ### Naturality with Respect to `qExtSplit` and `qExtMerge` -/

/-- Naturality of `fundBraid` with respect to `qExtSplit` on the left, for all labels. -/
theorem fundBraid_natural_qExtSplit_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n m k₁ k₂ l : ℕ) :
    (qExtSplit q n m k₁ k₂ ▷ fundObj K q n l) ≫
      (α_ (fundObj K q n k₁) (fundObj K q n k₂)
        (fundObj K q n l)).hom ≫
      (fundObj K q n k₁ ◁ (fundBraid hq v n k₂ l).hom) ≫
      (α_ (fundObj K q n k₁) (fundObj K q n l)
        (fundObj K q n k₂)).inv ≫
      ((fundBraid hq v n k₁ l).hom ▷ fundObj K q n k₂) ≫
      (α_ (fundObj K q n l) (fundObj K q n k₁)
        (fundObj K q n k₂)).hom =
    (fundBraid hq v n m l).hom ≫
      (fundObj K q n l ◁ qExtSplit q n m k₁ k₂) :=
  fundBraidOf_natural_qExtSplit_left hq _ m k₁ k₂ l

/-- Naturality of `fundBraid` with respect to `qExtSplit` on the right, for all labels. This is
naturality on the left of the inverse braiding. -/
theorem fundBraid_natural_qExtSplit_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n k m l₁ l₂ : ℕ) :
    (fundObj K q n k ◁ qExtSplit q n m l₁ l₂) ≫
      (α_ (fundObj K q n k) (fundObj K q n l₁)
        (fundObj K q n l₂)).inv ≫
      ((fundBraid hq v n k l₁).hom ▷ fundObj K q n l₂) ≫
      (α_ (fundObj K q n l₁) (fundObj K q n k)
        (fundObj K q n l₂)).hom ≫
      (fundObj K q n l₁ ◁ (fundBraid hq v n k l₂).hom) ≫
      (α_ (fundObj K q n l₁) (fundObj K q n l₂)
        (fundObj K q n k)).inv =
    (fundBraid hq v n k m).hom ≫
      (qExtSplit q n m l₁ l₂ ▷ fundObj K q n k) := by
  have h := fundBraidOf_natural_qExtSplit_left hq
    (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n) m l₁ l₂ k
  simp only [fundBraidOf_jimboRIso_symm, Iso.symm_hom] at h
  rw [← Iso.inv_comp_eq, ← reassoc_of% h]
  simp

/-- Naturality of `fundBraid` with respect to `qExtMerge` on the left, for all labels. -/
theorem fundBraid_natural_qExtMerge_left (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n k₁ k₂ m l : ℕ) :
    (qExtMerge q n k₁ k₂ m ▷ fundObj K q n l) ≫
      (fundBraid hq v n m l).hom =
    (α_ (fundObj K q n k₁) (fundObj K q n k₂)
      (fundObj K q n l)).hom ≫
      (fundObj K q n k₁ ◁ (fundBraid hq v n k₂ l).hom) ≫
      (α_ (fundObj K q n k₁) (fundObj K q n l)
        (fundObj K q n k₂)).inv ≫
      ((fundBraid hq v n k₁ l).hom ▷ fundObj K q n k₂) ≫
      (α_ (fundObj K q n l) (fundObj K q n k₁)
        (fundObj K q n k₂)).hom ≫
      (fundObj K q n l ◁ qExtMerge q n k₁ k₂ m) :=
  fundBraidOf_natural_qExtMerge_left hq _ k₁ k₂ m l

/-- Naturality of `fundBraid` with respect to `qExtMerge` on the right, for all labels. This is
naturality on the left of the inverse braiding. -/
theorem fundBraid_natural_qExtMerge_right (hq : IsGenericQuantumParameter q) (v : Kˣ)
    (n k l₁ l₂ m : ℕ) :
    (fundObj K q n k ◁ qExtMerge q n l₁ l₂ m) ≫
      (fundBraid hq v n k m).hom =
    (α_ (fundObj K q n k) (fundObj K q n l₁)
      (fundObj K q n l₂)).inv ≫
      ((fundBraid hq v n k l₁).hom ▷ fundObj K q n l₂) ≫
      (α_ (fundObj K q n l₁) (fundObj K q n k)
        (fundObj K q n l₂)).hom ≫
      (fundObj K q n l₁ ◁ (fundBraid hq v n k l₂).hom) ≫
      (α_ (fundObj K q n l₁) (fundObj K q n l₂)
        (fundObj K q n k)).inv ≫
      (qExtMerge q n l₁ l₂ m ▷ fundObj K q n k) := by
  have h := fundBraidOf_natural_qExtMerge_left hq
    (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n) l₁ l₂ m k
  simp only [fundBraidOf_jimboRIso_symm, Iso.symm_hom] at h
  rw [← Iso.eq_comp_inv]
  simp only [Category.assoc, h]
  simp

/-! ### Zero-Strand ($k = 0$) Compatibility -/

/-- The braiding of $\bigwedge_q^0$ with $\bigwedge_q^l$ is the composite of unitors, under the
identification of $\bigwedge_q^0$ with the unit object. -/
theorem fundBraid_zero_left (hq : IsGenericQuantumParameter q) (v : Kˣ) (n l : ℕ) :
    (fundBraid hq v n 0 l).hom =
      ((fundObjZeroIso q n).hom ▷ fundObj K q n l) ≫
        (λ_ (fundObj K q n l)).hom ≫
        (ρ_ (fundObj K q n l)).inv ≫
        (fundObj K q n l ◁ (fundObjZeroIso q n).inv) :=
  fundBraidOf_zero_left hq _ l

/-- The braiding of $\bigwedge_q^k$ with $\bigwedge_q^0$ is the composite of unitors, under the
identification of $\bigwedge_q^0$ with the unit object. -/
theorem fundBraid_zero_right (hq : IsGenericQuantumParameter q) (v : Kˣ) (n k : ℕ) :
    (fundBraid hq v n k 0).hom =
      (fundObj K q n k ◁ (fundObjZeroIso q n).hom) ≫
        (ρ_ (fundObj K q n k)).hom ≫
        (λ_ (fundObj K q n k)).inv ≫
        ((fundObjZeroIso q n).inv ▷ fundObj K q n k) := by
  have h := fundBraidOf_zero_left hq (isHeckeYangBaxter_jimboRIso_symm hq.ne_zero v n) k
  rw [fundBraidOf_jimboRIso_symm, Iso.symm_hom] at h
  refine ((Iso.comp_inv_eq_id _).mp ?_).symm
  rw [h]
  simp

end FundamentalBraiding

end Papers.arxiv_1210_6437
