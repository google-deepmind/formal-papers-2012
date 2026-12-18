/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingRMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Split Embeddings and the $q$-Antisymmetrizer on $(\mathbb{C}_q^n)^{\otimes k}$

Constructs the split embedding $\iota_k : \bigwedge_q^k \mathbb{C}_q^n \hookrightarrow
(\mathbb{C}_q^n)^{\otimes k}$ (`qExtToTensor`) and projection $\pi_k :
(\mathbb{C}_q^n)^{\otimes k} \twoheadrightarrow \bigwedge_q^k \mathbb{C}_q^n$ (`tensorToQExt`),
and expresses the $q$-antisymmetrizer $\pi_k \gg \iota_k$ purely in the Hecke algebra generated
by `heckeR`:

1. Zero-strand multiplication and comultiplication identities
   (`qExtMerge_zero_*`, `qExtSplit_zero_*`).
2. `qExtToTensor`, `tensorToQExt`, splitting `qExtToTensor_comp_tensorToQExt`
   ($\iota_k \gg \pi_k = [k]_q! \cdot \mathrm{id}$), coassociativity `qExtToTensor_add`,
   and associativity `tensorToQExt_add`.
3. `heckeStep`, `heckeAntisym`, `tensorToQExt_comp_qExtToTensor`
   ($\pi_k \gg \iota_k = \mathrm{heckeAntisym}_k$) via `qExtRungF_comp_qExtRungE_one`.
4. YBE intertwining `heckeAntisym_comm_braidRight` and `heckeAntisym_comm_braidLeft`.

In the proof of Theorem 6.2.1 this is the step from $\mathbb{C}_q^n$ (`BraidingRMatrix`) to its
exterior powers: since the antisymmetrizer commutes with the braiding of tensor powers
(`heckeAntisym_tensorHom_comp_ybBraid`, for any `IsHeckeYangBaxter` operator), that braiding
restricts to the summands $\bigwedge_q^k \mathbb{C}_q^n$, which is how `BraidingFund` defines
`fundBraid`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

open scoped FiniteHopfModuleCat

universe u

section Antisymmetrizer

variable {K : Type u} [Field K] {q : K}

/-! ### Split Embedding $\iota_k : \bigwedge_q^k \hookrightarrow V^{\otimes k}$ and $\pi_k$ -/

/-- Canonical embedding $\iota_k : \bigwedge_q^k \mathbb{C}_q^n \to (\mathbb{C}_q^n)^{\otimes k}$
defined by iterating the comultiplication `qExtSplit` into one strand and the rest. -/
def qExtToTensor (q : K) (n : ℕ) :
    ∀ k : ℕ, fundObj K q n k ⟶ tensorPow (fundObj K q n 1) k
  | 0 => (fundObjZeroIso q n).hom
  | k + 1 => qExtSplit q n (k + 1) 1 k ≫ (fundObj K q n 1 ◁ qExtToTensor q n k)

/-- Canonical projection $\pi_k : (\mathbb{C}_q^n)^{\otimes k} \to \bigwedge_q^k \mathbb{C}_q^n$
defined by iterating the multiplication `qExtMerge` of one strand with the rest. -/
def tensorToQExt (q : K) (n : ℕ) :
    ∀ k : ℕ, tensorPow (fundObj K q n 1) k ⟶ fundObj K q n k
  | 0 => (fundObjZeroIso q n).inv
  | k + 1 => (fundObj K q n 1 ◁ tensorToQExt q n k) ≫ qExtMerge q n 1 k (k + 1)

/-- The embedding of $\bigwedge_q^0$ into the empty tensor power is the identification with the
unit object. -/
theorem qExtToTensor_zero (n : ℕ) :
    qExtToTensor q n 0 = (fundObjZeroIso q n).hom := by
  rw [qExtToTensor]

/-- The recursive step of `qExtToTensor`: split off one strand, then embed the rest. -/
theorem qExtToTensor_succ (n k : ℕ) :
    qExtToTensor q n (k + 1) =
      qExtSplit q n (k + 1) 1 k ≫ (fundObj K q n 1 ◁ qExtToTensor q n k) := by
  rw [qExtToTensor]

/-- The projection of the empty tensor power onto $\bigwedge_q^0$ is the identification with the
unit object. -/
theorem tensorToQExt_zero (n : ℕ) :
    tensorToQExt q n 0 = (fundObjZeroIso q n).inv := by
  rw [tensorToQExt]

/-- The recursive step of `tensorToQExt`: project the last $k$ factors, then multiply by the
first. -/
theorem tensorToQExt_succ (n k : ℕ) :
    tensorToQExt q n (k + 1) =
      (fundObj K q n 1 ◁ tensorToQExt q n k) ≫ qExtMerge q n 1 k (k + 1) := by
  rw [tensorToQExt]

/-- The embedding of $\bigwedge_q^1$ into the first tensor power is the inverse right unitor. -/
theorem qExtToTensor_one (n : ℕ) :
    qExtToTensor q n 1 = (ρ_ (fundObj K q n 1)).inv := by
  rw [qExtToTensor_succ, qExtToTensor_zero, qExtSplit_zero_right, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- The projection of the first tensor power onto $\bigwedge_q^1$ is the right unitor. -/
theorem tensorToQExt_one (n : ℕ) :
    tensorToQExt q n 1 = (ρ_ (fundObj K q n 1)).hom := by
  rw [tensorToQExt_succ, tensorToQExt_zero, qExtMerge_zero_right,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Splitting identity $\iota_k \gg \pi_k = [k]_q! \cdot \mathrm{id}$ on $\bigwedge_q^k$. -/
theorem qExtToTensor_comp_tensorToQExt (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ k : ℕ, qExtToTensor q n k ≫ tensorToQExt q n k =
      quantumFactorial q k • 𝟙 (fundObj K q n k)
  | 0 => by
    simp [qExtToTensor, tensorToQExt, quantumFactorial_def]
  | k + 1 => by
    rw [qExtToTensor_succ, tensorToQExt_succ, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, qExtToTensor_comp_tensorToQExt hq n k,
      MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, qExtSplit_comp_qExtMerge hq (Nat.add_comm 1 k),
      quantumBinomial_succ_self hq, smul_smul, quantumFactorial_succ]
    push_cast
    rfl

/-- Coassociativity of `qExtToTensor`: splitting $\bigwedge_q^{l + k}$ into
$\bigwedge_q^k \otimes \bigwedge_q^l$, embedding both factors and joining the blocks is
$\iota_{l + k}$. -/
theorem qExtToTensor_add (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    ∀ k l : ℕ,
      qExtSplit q n (l + k) k l ≫ (qExtToTensor q n k ⊗ₘ qExtToTensor q n l) ≫
          (tensorPowAddIso (fundObj K q n 1) k l).hom = qExtToTensor q n (l + k)
  | 0, l => by
    have h : qExtSplit q n l 0 l ≫ (qExtToTensor q n 0 ⊗ₘ qExtToTensor q n l) ≫
        (tensorPowAddIso (fundObj K q n 1) 0 l).hom = qExtToTensor q n l := by
      rw [qExtSplit_zero_left, qExtToTensor_zero, tensorPowAddIso_zero]
      simp [tensorHom_def]
    exact h
  | k + 1, l => by
    have ih := qExtToTensor_add hq n k l
    have hco := qExtSplit_coassoc (q := q) (n := n) (m := l) (c := l + k + 1)
      (Nat.add_comm 1 k) (Nat.add_comm k l)
    have hnat := associator_inv_naturality (𝟙 (fundObj K q n 1)) (qExtToTensor q n k)
      (qExtToTensor q n l)
    simp only [id_tensorHom] at hnat
    have e : (qExtSplit q n (k + 1) 1 k ≫ fundObj K q n 1 ◁ qExtToTensor q n k) ⊗ₘ
          qExtToTensor q n l =
        qExtSplit q n (k + 1) 1 k ▷ fundObj K q n l ≫
          ((fundObj K q n 1 ◁ qExtToTensor q n k) ⊗ₘ qExtToTensor q n l) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have key : qExtSplit q n (l + k + 1) (k + 1) l ≫
        (qExtToTensor q n (k + 1) ⊗ₘ qExtToTensor q n l) ≫ (α_ _ _ _).hom ≫
        fundObj K q n 1 ◁ (tensorPowAddIso (fundObj K q n 1) k l).hom =
        qExtToTensor q n (l + k + 1) := by
      rw [qExtToTensor_succ n k, qExtToTensor_succ n (l + k), ← ih, e, Category.assoc,
        reassoc_of% hco, ← reassoc_of% hnat, Iso.inv_hom_id_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp]
    rw [tensorPowAddIso_succ_hom]
    exact key

/-- Associativity of `tensorToQExt`: separating the blocks of $V^{\otimes (l + k)}$, projecting
both and multiplying $\bigwedge_q^k \otimes \bigwedge_q^l \to \bigwedge_q^{l + k}$ is
$\pi_{l + k}$. -/
theorem tensorToQExt_add (n : ℕ) :
    ∀ k l : ℕ,
      (tensorPowAddIso (fundObj K q n 1) k l).inv ≫
          (tensorToQExt q n k ⊗ₘ tensorToQExt q n l) ≫ qExtMerge q n k l (l + k) =
        tensorToQExt q n (l + k)
  | 0, l => by
    have h : (tensorPowAddIso (fundObj K q n 1) 0 l).inv ≫
        (tensorToQExt q n 0 ⊗ₘ tensorToQExt q n l) ≫ qExtMerge q n 0 l l =
        tensorToQExt q n l := by
      rw [qExtMerge_zero_left, tensorToQExt_zero, tensorPowAddIso_zero]
      simp [tensorHom_def']
    exact h
  | k + 1, l => by
    have ih := tensorToQExt_add n k l
    have hass := qExtMerge_assoc (q := q) (n := n) (m := l) (c := l + k + 1)
      (Nat.add_comm 1 k) (Nat.add_comm k l)
    have hnat := associator_inv_naturality (𝟙 (fundObj K q n 1)) (tensorToQExt q n k)
      (tensorToQExt q n l)
    simp only [id_tensorHom] at hnat
    have e : (fundObj K q n 1 ◁ tensorToQExt q n k ≫ qExtMerge q n 1 k (k + 1)) ⊗ₘ
          tensorToQExt q n l =
        ((fundObj K q n 1 ◁ tensorToQExt q n k) ⊗ₘ tensorToQExt q n l) ≫
          qExtMerge q n 1 k (k + 1) ▷ fundObj K q n l := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have key : fundObj K q n 1 ◁ (tensorPowAddIso (fundObj K q n 1) k l).inv ≫ (α_ _ _ _).inv ≫
        (tensorToQExt q n (k + 1) ⊗ₘ tensorToQExt q n l) ≫
        qExtMerge q n (k + 1) l (l + k + 1) = tensorToQExt q n (l + k + 1) := by
      rw [tensorToQExt_succ n k, tensorToQExt_succ n (l + k), ← ih, e, Category.assoc,
        hass, ← reassoc_of% hnat, Iso.inv_hom_id_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [tensorPowAddIso_succ_inv, Category.assoc]
    exact key

/-! ### The $q$-Antisymmetrizer in the Hecke Algebra -/

/-- Recursive step operator $C_{m+1} = q^m \cdot \mathrm{id} -
\tilde{R}_1 \gg (V \triangleleft C_m)$ on $V^{\otimes (m+1)}$. -/
def heckeStep (q : K) (n : ℕ) :
    ∀ m : ℕ, tensorPow (fundObj K q n 1) (m + 1) ⟶ tensorPow (fundObj K q n 1) (m + 1)
  | 0 => 𝟙 _
  | m + 1 =>
    q ^ (m + 1) • 𝟙 _ -
      ((α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).inv ≫
        (heckeR q n ▷ tensorPow (fundObj K q n 1) m) ≫
        (α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).hom) ≫
      (fundObj K q n 1 ◁ heckeStep q n m)

/-- The $q$-antisymmetrizer $A_m = \pi_m \gg \iota_m$ on $V^{\otimes m}$, built purely from
`heckeR`. -/
def heckeAntisym (q : K) (n : ℕ) :
    ∀ m : ℕ, tensorPow (fundObj K q n 1) m ⟶ tensorPow (fundObj K q n 1) m
  | 0 => 𝟙 _
  | m + 1 => (fundObj K q n 1 ◁ heckeAntisym q n m) ≫ heckeStep q n m

private theorem qExtRungE_comp_qExtRungF_eq_merge_split (n m : ℕ) :
    qExtRungE q n 1 1 m 0 (m + 1) ≫ qExtRungF q n 1 0 (m + 1) 1 m =
      qExtMerge q n 1 m (m + 1) ≫ qExtSplit q n (m + 1) 1 m := by
  rw [qExtRungE, qExtRungF, qExtSplit_zero_left, qExtMerge_zero_left]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  exact zeroStrand_conj (fundObjZeroIso q n) _

/-- The square switch $FE = EF + [m]_q$ on $\mathbb{C}_q^n \otimes \bigwedge_q^{m+1}$ for the
rungs with one strand (`qExtRungF_comp_qExtRungE_one`). -/
private theorem qExtRungF_comp_qExtRungE_succ (hq : IsGenericQuantumParameter q) (n m : ℕ) :
    qExtRungF q n 1 1 (m + 1) 2 m ≫
        qExtRungE q n 1 2 m 1 (m + 1) =
      qExtRungE q n 1 1 (m + 1) 0 (m + 2) ≫
          qExtRungF q n 1 0 (m + 2) 1 (m + 1) +
        quantumInteger q (m : ℤ) •
          𝟙 (fundObj K q n 1 ⊗ fundObj K q n (m + 1)) := by
  have h := qExtRungF_comp_qExtRungE_one hq (n := n) (r := 1) (k := 1) (l := m + 1)
    (k₁ := 2) (l₁ := m) (k₂ := 1) (l₂ := m + 1) rfl rfl rfl rfl
  have hm : (((m + 1 : ℕ) : ℤ) - (1 : ℕ) + 1 - (1 : ℕ)) = (m : ℤ) := by
    push_cast; ring
  rw [hm] at h
  exact h.trans (congrArg₂ (· + ·) rfl
    (congrArg (quantumInteger q (m : ℤ) • ·) (qExtRungF_zero n 1 (m + 1))))

/-- If $\iota_m$ intertwines the step operator $C_m$ with $\mu \circ \Delta$, then
$\iota_{m+1}$ intertwines $\tilde{R}_1 \circ (V \lhd C_m)$ with $q [m+1]_q - FE$: the Hecke
generator is $q - \mu \circ \Delta$ on $V \otimes V$, and $\Delta \circ \mu = [m+1]_q$ on
$\bigwedge_q^{m+1}$. -/
private theorem whiskerLeft_qExtToTensor_comp_heckeR_comp_heckeStep
    (hq : IsGenericQuantumParameter q) (n m : ℕ)
    (ih : (fundObj K q n 1 ◁ qExtToTensor q n m) ≫
        heckeStep q n m =
      qExtMerge q n 1 m (m + 1) ≫ qExtSplit q n (m + 1) 1 m ≫
        (fundObj K q n 1 ◁ qExtToTensor q n m)) :
    (fundObj K q n 1 ◁ qExtToTensor q n (m + 1)) ≫
        (((α_ (fundObj K q n 1) (fundObj K q n 1)
            (tensorPow (fundObj K q n 1) m)).inv ≫
          (heckeR q n ▷ tensorPow (fundObj K q n 1) m) ≫
          (α_ (fundObj K q n 1) (fundObj K q n 1)
            (tensorPow (fundObj K q n 1) m)).hom) ≫
          (fundObj K q n 1 ◁ heckeStep q n m)) =
      ((q * quantumInteger q ((m + 1 : ℕ) : ℤ)) •
          𝟙 (fundObj K q n 1 ⊗ fundObj K q n (m + 1)) -
        qExtRungF q n 1 1 (m + 1) 2 m ≫
          qExtRungE q n 1 2 m 1 (m + 1)) ≫
        (fundObj K q n 1 ◁ qExtToTensor q n (m + 1)) := by
  let hq' := hq.sub_inv_ne_zero
  let V := fundObj K q n 1
  have hR := heckeR_eq_smul_id_sub_qExtMerge_comp_qExtSplit hq.ne_zero n
  let ιm := qExtToTensor q n m
  let c1 : fundObj K q n (m + 1) ⟶ V ⊗ fundObj K q n m := qExtSplit q n (m + 1) 1 m
  let m1 : V ⊗ fundObj K q n m ⟶ fundObj K q n (m + 1) := qExtMerge q n 1 m (m + 1)
  have hmid_eq :
      (V ◁ c1) ≫
        ((α_ V V (fundObj K q n m)).inv ≫
          ((qExtMerge q n 1 1 2 ≫ qExtSplit q n 2 1 1) ▷ fundObj K q n m) ≫
          (α_ V V (fundObj K q n m)).hom) ≫
        (V ◁ m1) =
      qExtRungF q n 1 1 (m + 1) 2 m ≫ qExtRungE q n 1 2 m 1 (m + 1) := by
    rw [qExtRungF, qExtRungE]
    simp only [c1, m1, MonoidalCategory.comp_whiskerRight, Category.assoc]
    rfl
  have hcm : c1 ≫ m1 = quantumInteger q ((m + 1 : ℕ) : ℤ) • 𝟙 (fundObj K q n (m + 1)) := by
    dsimp only [c1, m1]
    rw [qExtSplit_comp_qExtMerge hq' (Nat.add_comm 1 m), quantumBinomial_succ_self hq']
  have hι : qExtToTensor q n (m + 1) = c1 ≫ (V ◁ ιm) := qExtToTensor_succ n m
  have hslide :
      (V ◁ (V ◁ ιm)) ≫
        ((α_ V V (tensorPow V m)).inv ≫ (heckeR q n ▷ tensorPow V m) ≫
          (α_ V V (tensorPow V m)).hom) =
      ((α_ V V (fundObj K q n m)).inv ≫ (heckeR q n ▷ fundObj K q n m) ≫
          (α_ V V (fundObj K q n m)).hom) ≫
        (V ◁ (V ◁ ιm)) := by
    calc _ = 𝟙 _ ⊗≫ ((V ⊗ V) ◁ ιm ≫ heckeR q n ▷ tensorPow V m) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        rw [MonoidalCategory.whisker_exchange]
        monoidal
  have hmid_w :
      (V ◁ c1) ≫
        ((α_ V V (fundObj K q n m)).inv ≫ (heckeR q n ▷ fundObj K q n m) ≫
          (α_ V V (fundObj K q n m)).hom) ≫
        (V ◁ (m1 ≫ c1 ≫ (V ◁ ιm))) =
      ((V ◁ c1) ≫
        ((α_ V V (fundObj K q n m)).inv ≫ (heckeR q n ▷ fundObj K q n m) ≫
          (α_ V V (fundObj K q n m)).hom) ≫
        (V ◁ m1)) ≫ (V ◁ (c1 ≫ (V ◁ ιm))) := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hι, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← Category.assoc (V ◁ (V ◁ ιm)), hslide, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ih, hmid_w,
    MonoidalCategory.whiskerLeft_comp V c1 (V ◁ ιm)]
  congr 1
  have hnegR : ∀ {X Y Z : FiniteHopfModuleCat K (UqSl K q n)} (f : X ⟶ Y),
      (-f) ▷ Z = -(f ▷ Z) := fun f ↦ by
    rw [← neg_one_smul K f, MonoidalLinear.smul_whiskerRight, neg_one_smul]
  rw [hR, sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, hnegR,
    MonoidalLinear.smul_whiskerRight, MonoidalCategory.id_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp, Preadditive.comp_neg,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp,
    hcm, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, smul_smul,
    hmid_eq, ← sub_eq_add_neg]

private theorem qExtToTensor_comp_heckeStep (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ m : ℕ,
      (fundObj K q n 1 ◁ qExtToTensor q n m) ≫
          heckeStep q n m =
        qExtMerge q n 1 m (m + 1) ≫ qExtSplit q n (m + 1) 1 m ≫
          (fundObj K q n 1 ◁ qExtToTensor q n m)
  | 0 => by
    rw [heckeStep, Category.comp_id, qExtToTensor_zero, qExtMerge_zero_right,
      qExtSplit_zero_right]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, Category.comp_id]
  | m + 1 => by
    let hq' := hq.sub_inv_ne_zero
    let V := fundObj K q n 1
    let midFE : V ⊗ fundObj K q n (m + 1) ⟶ V ⊗ fundObj K q n (m + 1) :=
      qExtRungF q n 1 1 (m + 1) 2 m ≫ qExtRungE q n 1 2 m 1 (m + 1)
    let midEF : V ⊗ fundObj K q n (m + 1) ⟶ V ⊗ fundObj K q n (m + 1) :=
      qExtRungE q n 1 1 (m + 1) 0 (m + 2) ≫ qExtRungF q n 1 0 (m + 2) 1 (m + 1)
    have hterm2 := whiskerLeft_qExtToTensor_comp_heckeR_comp_heckeStep hq n m
      (qExtToTensor_comp_heckeStep hq n m)
    calc (V ◁ qExtToTensor q n (m + 1)) ≫ heckeStep q n (m + 1)
        = (V ◁ qExtToTensor q n (m + 1)) ≫
            (q ^ (m + 1) • 𝟙 _ -
              ((α_ V V (tensorPow V m)).inv ≫ (heckeR q n ▷ tensorPow V m) ≫
                (α_ V V (tensorPow V m)).hom) ≫ (V ◁ heckeStep q n m)) := rfl
      _ = q ^ (m + 1) • (V ◁ qExtToTensor q n (m + 1)) -
            ((q * quantumInteger q ((m + 1 : ℕ) : ℤ)) • 𝟙 _ - midFE) ≫
              (V ◁ qExtToTensor q n (m + 1)) := by
            rw [Preadditive.comp_sub, Linear.comp_smul, Category.comp_id, hterm2]
      _ = ((q ^ (m + 1) - q * quantumInteger q ((m + 1 : ℕ) : ℤ)) • 𝟙 _ + midFE) ≫
            (V ◁ qExtToTensor q n (m + 1)) := by
            rw [Preadditive.add_comp, Preadditive.sub_comp, Linear.smul_comp, Linear.smul_comp,
              Category.id_comp, sub_smul]
            abel
      _ = midEF ≫ (V ◁ qExtToTensor q n (m + 1)) := by
            -- `midFE` is a `let`; the `show` states `qExtRungF_comp_qExtRungE_succ` in terms
            -- of it so that it can rewrite.
            rw [pow_succ_sub_mul_quantumInteger hq' m,
              show midFE = midEF + quantumInteger q (m : ℤ) • 𝟙 _ from
                qExtRungF_comp_qExtRungE_succ hq n m, neg_smul]
            have hcancel : -(quantumInteger q (m : ℤ) • 𝟙 (V ⊗ fundObj K q n (m + 1))) +
                (midEF + quantumInteger q (m : ℤ) • 𝟙 (V ⊗ fundObj K q n (m + 1))) = midEF := by
              abel
            rw [hcancel]
      _ = qExtMerge q n 1 (m + 1) (m + 1 + 1) ≫ qExtSplit q n (m + 1 + 1) 1 (m + 1) ≫
            (V ◁ qExtToTensor q n (m + 1)) := by
            rw [show midEF = qExtMerge q n 1 (m + 1) (m + 1 + 1) ≫
                qExtSplit q n (m + 1 + 1) 1 (m + 1) from
              qExtRungE_comp_qExtRungF_eq_merge_split n (m + 1), Category.assoc]

/-- Exact Hecke-algebra formula for the $q$-antisymmetrizer:
$\pi_m \gg \iota_m = \mathrm{heckeAntisym}_m$. -/
theorem tensorToQExt_comp_qExtToTensor (hq : IsGenericQuantumParameter q) (n : ℕ) :
    ∀ m : ℕ,
      tensorToQExt q n m ≫ qExtToTensor q n m =
        heckeAntisym q n m
  | 0 => by simp [tensorToQExt, qExtToTensor, heckeAntisym]
  | m + 1 => by
    let hq' := hq.sub_inv_ne_zero
    let V := fundObj K q n 1
    have ih := tensorToQExt_comp_qExtToTensor hq n m
    calc tensorToQExt q n (m + 1) ≫ qExtToTensor q n (m + 1)
        = (V ◁ tensorToQExt q n m) ≫
            (qExtMerge q n 1 m (m + 1) ≫ qExtSplit q n (m + 1) 1 m ≫
              (V ◁ qExtToTensor q n m)) := by
            rw [tensorToQExt_succ, qExtToTensor_succ, Category.assoc]
      _ = (V ◁ tensorToQExt q n m) ≫ (V ◁ qExtToTensor q n m) ≫ heckeStep q n m := by
            rw [← qExtToTensor_comp_heckeStep hq n m]
      _ = (V ◁ heckeAntisym q n m) ≫ heckeStep q n m := by
            rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ih]

/-! ### Yang–Baxter intertwining for `heckeAntisym` -/

variable {n : ℕ}
  {R R' : fundObj K q n 1 ⊗ fundObj K q n 1 ≅ fundObj K q n 1 ⊗ fundObj K q n 1}

/-- The Hecke generator on the first two factors commutes with the braiding built from any
operator `R'` with which `R` on the first two factors commutes. -/
private theorem heckeR_comm_braidLeft (hR : IsHeckeYangBaxter n R)
    (h : ∀ m : ℕ, CommutesWithBraidLeft R' (m := m + 2)
      ((α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).inv ≫
        (R.hom ▷ tensorPow (fundObj K q n 1) m) ≫
        (α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).hom)) (m : ℕ) :
    CommutesWithBraidLeft R' (m := m + 2)
      ((α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).inv ≫
        (heckeR q n ▷ tensorPow (fundObj K q n 1) m) ≫
        (α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).hom) := by
  obtain ⟨a, b, hab⟩ := hR.exists_heckeR_eq
  rw [hab, MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Preadditive.add_comp,
    Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]
  exact commutesWithBraidLeft_add
    (commutesWithBraidLeft_smul a (h m))
    (commutesWithBraidLeft_smul b (commutesWithBraidLeft_id _ (m + 2)))

private theorem heckeStep_comm_braidLeft (hR : IsHeckeYangBaxter n R)
    (h : ∀ m : ℕ, CommutesWithBraidLeft R' (m := m + 2)
      ((α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).inv ≫
        (R.hom ▷ tensorPow (fundObj K q n 1) m) ≫
        (α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).hom)) :
    ∀ m : ℕ, CommutesWithBraidLeft R' (heckeStep q n m)
  | 0 => commutesWithBraidLeft_id _ 1
  | m + 1 => by
    rw [heckeStep, sub_eq_add_neg, ← neg_one_smul K]
    exact commutesWithBraidLeft_add
      (commutesWithBraidLeft_smul _ (commutesWithBraidLeft_id _ (m + 2)))
      (commutesWithBraidLeft_smul _ (commutesWithBraidLeft_comp (heckeR_comm_braidLeft hR h m)
        (commutesWithBraidLeft_whiskerLeft (heckeStep_comm_braidLeft hR h m))))

/-- The antisymmetrizer commutes with the braiding built from any operator `R'` with which a
Hecke Yang–Baxter operator `R` on the first two factors commutes. -/
private theorem heckeAntisym_comm_braidLeft_of (hR : IsHeckeYangBaxter n R)
    (h : ∀ m : ℕ, CommutesWithBraidLeft R' (m := m + 2)
      ((α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).inv ≫
        (R.hom ▷ tensorPow (fundObj K q n 1) m) ≫
        (α_ (fundObj K q n 1) (fundObj K q n 1) (tensorPow (fundObj K q n 1) m)).hom)) :
    ∀ m : ℕ, CommutesWithBraidLeft R' (heckeAntisym q n m)
  | 0 => commutesWithBraidLeft_id _ 0
  | m + 1 =>
    commutesWithBraidLeft_comp
      (commutesWithBraidLeft_whiskerLeft (heckeAntisym_comm_braidLeft_of hR h m))
      (heckeStep_comm_braidLeft hR h m)

/-- The antisymmetrizer on $(\mathbb{C}_q^n)^{\otimes m}$ commutes with the braiding built from a
Hecke Yang–Baxter operator, where the antisymmetrized factors are the ones being moved. -/
theorem heckeAntisym_comm_braidLeft (hR : IsHeckeYangBaxter n R) (m : ℕ) :
    CommutesWithBraidLeft R (heckeAntisym q n m) :=
  heckeAntisym_comm_braidLeft_of hR (commutesWithBraidLeft_R R hR.isYangBaxter) m

/-- The antisymmetrizer on $(\mathbb{C}_q^n)^{\otimes m}$ commutes with the braiding built from a
Hecke Yang–Baxter operator, where the antisymmetrized factors are the ones being passed: this is
the previous statement for the braiding built from $R^{-1}$ (`commutesWithBraidRight_iff`). -/
theorem heckeAntisym_comm_braidRight (hR : IsHeckeYangBaxter n R) (m : ℕ) :
    CommutesWithBraidRight R (heckeAntisym q n m) :=
  commutesWithBraidRight_iff.mpr
    (heckeAntisym_comm_braidLeft_of hR (commutesWithBraidLeft_R_symm R hR.isYangBaxter) m)

/-- The tensor product of two antisymmetrizers commutes with the braiding of the two blocks built
from a Hecke Yang–Baxter operator. -/
theorem heckeAntisym_tensorHom_comp_ybBraid (hR : IsHeckeYangBaxter n R) (k l : ℕ) :
    (heckeAntisym q n k ⊗ₘ heckeAntisym q n l) ≫ (ybBraid R k l).hom =
      (ybBraid R k l).hom ≫ (heckeAntisym q n l ⊗ₘ heckeAntisym q n k) := by
  rw [tensorHom_def, Category.assoc, heckeAntisym_comm_braidRight hR l k,
    ← Category.assoc, heckeAntisym_comm_braidLeft hR k l, Category.assoc, ← tensorHom_def']

end Antisymmetrizer

end Papers.arxiv_1210_6437
