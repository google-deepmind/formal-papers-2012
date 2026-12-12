/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.MainEquivalence
public import Papers.arxiv_1210_6437.YangBaxter

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Jimbo $R$-Matrix on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$

Constructs the Hecke generator `heckeR` and normalized Jimbo $R$-matrix `jimboR` on
`fundObj hq n 1 ⊗ fundObj hq n 1` ($\mathbb{C}_q^n \otimes \mathbb{C}_q^n$), computes their
explicit basis action (`heckeR_tmul_basis`, `heckeRInv_tmul_basis`), invertibility
(`heckeRIso`, `jimboRIso`), Yang–Baxter equation (`heckeR_braid`, `jimboR_braid`), and the
identity `qExtMul_comp_qExtComul_one_one`.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### 2. The Jimbo $R$-Matrix on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$ -/

section JimboRMatrix

variable {K : Type u} [Field K] {q : K}

/-- Standard basis vector $e_a \in \mathbb{C}_q^n$ (`fundObj hq n 1`) for $a : \mathrm{Fin}\, n$. -/
def fundOneVec {hq : q - q⁻¹ ≠ 0} {n : ℕ} (a : Fin n) : fundObj hq n 1 :=
  fundVec ⟨{a}, Finset.card_singleton a⟩

theorem fundOneVec_def {hq : q - q⁻¹ ≠ 0} {n : ℕ} (a : Fin n) :
    fundOneVec (hq := hq) a = fundVec ⟨{a}, Finset.card_singleton a⟩ := by rfl

/-- Every 1-element subset `S : SubsetCard n 1` is a singleton `{a}`. -/
theorem subsetCard_one_eq_singleton {n : ℕ} (S : SubsetCard n 1) :
    ∃ a : Fin n, S = ⟨{a}, Finset.card_singleton a⟩ := by
  rcases Finset.card_eq_one.mp S.property with ⟨a, ha⟩
  exact ⟨a, Subtype.ext ha⟩

private theorem fundObj_hom_ext_fundVec {hq : q - q⁻¹ ≠ 0} {n k : ℕ}
    {Y : FiniteHopfModuleCat K (UqSl K q n)} {f g : fundObj hq n k ⟶ Y}
    (h : ∀ S : SubsetCard n k, f.hom.hom (fundVec S) = g.hom.hom (fundVec S)) : f = g := by
  apply FiniteHopfModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  have hmem : ∀ w : QExtMod hq n k,
      f.hom.hom ((fundObjEquiv hq n k).symm w) = g.hom.hom ((fundObjEquiv hq n k).symm w) :=
    qExtMod_induction (by simp)
      (fun x y hx hy ↦ by simp only [map_add, hx, hy])
      (fun c x hx ↦ by
        have hsm : (fundObjEquiv hq n k).symm (c • x) = c • (fundObjEquiv hq n k).symm x :=
          ((fundObjEquiv hq n k).restrictScalars K).symm.map_smul c x
        rw [hsm, hom_hom_smul, hom_hom_smul, hx])
      (fun S ↦ by
        have hS : (fundObjEquiv hq n k).symm (QExtMod.basisVec S) = fundVec S := by
          apply (fundObjEquiv hq n k).injective
          rw [LinearEquiv.apply_symm_apply, fundObjEquiv_fundVec]
        rw [hS]; exact h S)
  simpa using hmem (fundObjEquiv hq n k v)

private theorem fundOne_hom_ext {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {Y : FiniteHopfModuleCat K (UqSl K q n)} {f g : fundObj hq n 1 ⟶ Y}
    (h : ∀ a : Fin n, f.hom.hom (fundOneVec a) = g.hom.hom (fundOneVec a)) : f = g :=
  fundObj_hom_ext_fundVec fun S ↦ by
    rcases subsetCard_one_eq_singleton S with ⟨a, rfl⟩
    exact h a

private theorem fundOne_tensor_hom_ext {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {Y : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj hq n 1 ⊗ fundObj hq n 1 ⟶ Y}
    (h : ∀ a b : Fin n,
      f.hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) =
        g.hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b))) :
    f = g := by
  refine tensor_hom_ext_tmul fun v w ↦ ?_
  have h1 : ∀ x : QExtMod hq n 1, ∀ y : QExtMod hq n 1,
      f.hom.hom (BialgebraModule.tmul K (UqSl K q n)
        ((fundObjEquiv hq n 1).symm x) ((fundObjEquiv hq n 1).symm y)) =
      g.hom.hom (BialgebraModule.tmul K (UqSl K q n)
        ((fundObjEquiv hq n 1).symm x) ((fundObjEquiv hq n 1).symm y)) := by
    intro x
    refine qExtMod_induction (P := fun x ↦ ∀ y : QExtMod hq n 1,
        f.hom.hom (BialgebraModule.tmul K (UqSl K q n)
          ((fundObjEquiv hq n 1).symm x) ((fundObjEquiv hq n 1).symm y)) =
        g.hom.hom (BialgebraModule.tmul K (UqSl K q n)
          ((fundObjEquiv hq n 1).symm x) ((fundObjEquiv hq n 1).symm y)))
      (fun y ↦ by simp [BialgebraModule.zero_tmul])
      (fun x₁ x₂ hx₁ hx₂ y ↦ by
        simp only [map_add, BialgebraModule.add_tmul, hx₁ y, hx₂ y])
      (fun c x hx y ↦ by
        have hsm : (fundObjEquiv hq n 1).symm (c • x) = c • (fundObjEquiv hq n 1).symm x :=
          ((fundObjEquiv hq n 1).restrictScalars K).symm.map_smul c x
        rw [hsm, ← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul, hx y])
      (fun S y ↦ ?_) x
    refine qExtMod_induction (P := fun y ↦
        f.hom.hom (BialgebraModule.tmul K (UqSl K q n)
          ((fundObjEquiv hq n 1).symm (QExtMod.basisVec S)) ((fundObjEquiv hq n 1).symm y)) =
        g.hom.hom (BialgebraModule.tmul K (UqSl K q n)
          ((fundObjEquiv hq n 1).symm (QExtMod.basisVec S)) ((fundObjEquiv hq n 1).symm y)))
      (by simp [BialgebraModule.tmul_zero])
      (fun y₁ y₂ hy₁ hy₂ ↦ by simp only [map_add, BialgebraModule.tmul_add, hy₁, hy₂])
      (fun c y hy ↦ by
        have hsm : (fundObjEquiv hq n 1).symm (c • y) = c • (fundObjEquiv hq n 1).symm y :=
          ((fundObjEquiv hq n 1).restrictScalars K).symm.map_smul c y
        rw [hsm, BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul, hy])
      (fun T ↦ by
        rcases subsetCard_one_eq_singleton S with ⟨a, rfl⟩
        rcases subsetCard_one_eq_singleton T with ⟨b, rfl⟩
        have hS : (fundObjEquiv hq n 1).symm (QExtMod.basisVec ⟨{a}, card_singleton a⟩) =
            fundOneVec a := by
          apply (fundObjEquiv hq n 1).injective
          rw [LinearEquiv.apply_symm_apply]; exact (fundObjEquiv_fundVec _).symm
        have hT : (fundObjEquiv hq n 1).symm (QExtMod.basisVec ⟨{b}, card_singleton b⟩) =
            fundOneVec b := by
          apply (fundObjEquiv hq n 1).injective
          rw [LinearEquiv.apply_symm_apply]; exact (fundObjEquiv_fundVec _).symm
        rw [hS, hT]; exact h a b) y
  simpa using h1 (fundObjEquiv hq n 1 v) (fundObjEquiv hq n 1 w)

private theorem fundOne_tensor3_hom_ext {hq : q - q⁻¹ ≠ 0} {n : ℕ}
    {Y : FiniteHopfModuleCat K (UqSl K q n)}
    {f g : fundObj hq n 1 ⊗ (fundObj hq n 1 ⊗ fundObj hq n 1) ⟶ Y}
    (h : ∀ a b c : Fin n,
      f.hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a)
        (BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec c))) =
      g.hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a)
        (BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec c)))) :
    f = g := by
  refine tensor_hom_ext_tmul fun v bc ↦ ?_
  let e := BialgebraModule.tensorEquiv K (UqSl K q n) (fundObj hq n 1) (fundObj hq n 1)
  have htmul : ∀ x y : fundObj hq n 1,
      e.symm (x ⊗ₜ[K] y) = BialgebraModule.tmul K (UqSl K q n) x y := fun x y ↦ by
    apply e.injective; simp [e, BialgebraModule.tensorEquiv_tmul]
  suffices ∀ t : (fundObj hq n 1 : Type u) ⊗[K] (fundObj hq n 1 : Type u),
      f.hom.hom (BialgebraModule.tmul K (UqSl K q n) v (e.symm t)) =
      g.hom.hom (BialgebraModule.tmul K (UqSl K q n) v (e.symm t)) by
    simpa using this (e bc)
  intro t
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, BialgebraModule.tmul_add, map_add, map_add, h₁, h₂]
  | tmul w z =>
    rw [htmul]
    have hstep : ∀ x y u : QExtMod hq n 1,
        f.hom.hom (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm x)
          (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm y)
            ((fundObjEquiv hq n 1).symm u))) =
        g.hom.hom (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm x)
          (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm y)
            ((fundObjEquiv hq n 1).symm u))) := by
      intro x
      refine qExtMod_induction (P := fun x ↦ ∀ y u : QExtMod hq n 1,
          f.hom.hom (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm x)
            (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm y)
              ((fundObjEquiv hq n 1).symm u))) =
          g.hom.hom (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm x)
            (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm y)
              ((fundObjEquiv hq n 1).symm u))))
        (fun y u ↦ by simp [BialgebraModule.zero_tmul])
        (fun x₁ x₂ hx₁ hx₂ y u ↦ by
          simp only [map_add, BialgebraModule.add_tmul, hx₁ y u, hx₂ y u])
        (fun r x hx y u ↦ by
          have hsm : (fundObjEquiv hq n 1).symm (r • x) = r • (fundObjEquiv hq n 1).symm x :=
            ((fundObjEquiv hq n 1).restrictScalars K).symm.map_smul r x
          rw [hsm, ← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
            hx y u])
        (fun S y ↦ ?_) x
      refine qExtMod_induction (P := fun y ↦ ∀ u : QExtMod hq n 1,
          f.hom.hom (BialgebraModule.tmul K (UqSl K q n)
            ((fundObjEquiv hq n 1).symm (QExtMod.basisVec S))
            (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm y)
              ((fundObjEquiv hq n 1).symm u))) =
          g.hom.hom (BialgebraModule.tmul K (UqSl K q n)
            ((fundObjEquiv hq n 1).symm (QExtMod.basisVec S))
            (BialgebraModule.tmul K (UqSl K q n) ((fundObjEquiv hq n 1).symm y)
              ((fundObjEquiv hq n 1).symm u))))
        (fun u ↦ by simp [BialgebraModule.zero_tmul, BialgebraModule.tmul_zero])
        (fun y₁ y₂ hy₁ hy₂ u ↦ by
          simp only [map_add, BialgebraModule.add_tmul, BialgebraModule.tmul_add,
            hy₁ u, hy₂ u])
        (fun r y hy u ↦ by
          have hsm : (fundObjEquiv hq n 1).symm (r • y) = r • (fundObjEquiv hq n 1).symm y :=
            ((fundObjEquiv hq n 1).restrictScalars K).symm.map_smul r y
          rw [hsm, ← BialgebraModule.smul_tmul']
          erw [BialgebraModule.tmul_smul]
          rw [hom_hom_tensor_smul, hom_hom_tensor_smul, hy u])
        (fun T u ↦ ?_) y
      refine qExtMod_induction (P := fun u ↦
          f.hom.hom (BialgebraModule.tmul K (UqSl K q n)
            ((fundObjEquiv hq n 1).symm (QExtMod.basisVec S))
            (BialgebraModule.tmul K (UqSl K q n)
              ((fundObjEquiv hq n 1).symm (QExtMod.basisVec T))
              ((fundObjEquiv hq n 1).symm u))) =
          g.hom.hom (BialgebraModule.tmul K (UqSl K q n)
            ((fundObjEquiv hq n 1).symm (QExtMod.basisVec S))
            (BialgebraModule.tmul K (UqSl K q n)
              ((fundObjEquiv hq n 1).symm (QExtMod.basisVec T))
              ((fundObjEquiv hq n 1).symm u))))
        (by simp [BialgebraModule.tmul_zero])
        (fun u₁ u₂ hu₁ hu₂ ↦ by
          simp only [map_add, BialgebraModule.tmul_add, hu₁, hu₂])
        (fun r u hu ↦ by
          have hsm : (fundObjEquiv hq n 1).symm (r • u) = r • (fundObjEquiv hq n 1).symm u :=
            ((fundObjEquiv hq n 1).restrictScalars K).symm.map_smul r u
          rw [hsm, BialgebraModule.tmul_smul]
          erw [BialgebraModule.tmul_smul]
          rw [hom_hom_tensor_smul, hom_hom_tensor_smul, hu])
        (fun U ↦ by
          rcases subsetCard_one_eq_singleton S with ⟨a, rfl⟩
          rcases subsetCard_one_eq_singleton T with ⟨b, rfl⟩
          rcases subsetCard_one_eq_singleton U with ⟨c, rfl⟩
          have hbas : ∀ x : Fin n,
              (fundObjEquiv hq n 1).symm (QExtMod.basisVec ⟨{x}, card_singleton x⟩) =
                fundOneVec x := fun x ↦ by
            apply (fundObjEquiv hq n 1).injective
            rw [LinearEquiv.apply_symm_apply]; exact (fundObjEquiv_fundVec _).symm
          rw [hbas a, hbas b, hbas c]; exact h a b c) u
    simpa using hstep (fundObjEquiv hq n 1 v) (fundObjEquiv hq n 1 w) (fundObjEquiv hq n 1 z)

private theorem invCount_singleton_singleton {n : ℕ} (a b : Fin n) :
    invCount ({a} : Finset (Fin n)) {b} = if a < b then 1 else 0 := by
  rw [invCount_eq_sum, sum_singleton, Finset.filter_singleton]
  by_cases h : a < b <;> simp [h]

/-- The Hecke generator $\tilde{R} = q \cdot \mathrm{id} - \mathrm{repLadderE}(1,1,1) \gg
\mathrm{repLadderF}(0,2,1)$ on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$. -/
def heckeR (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    fundObj hq n 1 ⊗ fundObj hq n 1 ⟶ fundObj hq n 1 ⊗ fundObj hq n 1 :=
  q • 𝟙 _ - (repLadderE hq n 1 1 1 ≫ repLadderF hq n 0 2 1)

theorem heckeR_def (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    heckeR hq n = q • 𝟙 _ - (repLadderE hq n 1 1 1 ≫ repLadderF hq n 0 2 1) := by rfl

/-- The inverse Hecke generator $\tilde{R}^{-1} = q^{-1} \cdot \mathrm{id} -
\mathrm{repLadderE}(1,1,1) \gg \mathrm{repLadderF}(0,2,1)$. -/
def heckeRInv (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    fundObj hq n 1 ⊗ fundObj hq n 1 ⟶ fundObj hq n 1 ⊗ fundObj hq n 1 :=
  q⁻¹ • 𝟙 _ - (repLadderE hq n 1 1 1 ≫ repLadderF hq n 0 2 1)

/-- Basis action of `repLadderE 1 1 1 ≫ repLadderF 0 2 1` on $e_a \otimes e_b$. -/
theorem repLadderEF_one_one_basis (hq : q - q⁻¹ ≠ 0) {n : ℕ} (a b : Fin n) :
    (repLadderE hq n 1 1 1 ≫ repLadderF hq n 0 2 1).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) =
    if a = b then 0
    else if a < b then
      q • BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b) -
        BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec a)
    else
      q⁻¹ • BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b) -
        BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec a) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hmq0 : (-q : K) ≠ 0 := neg_ne_zero.mpr hq0
  -- Unfold categorical composition `(f ≫ g).hom.hom` as function composition.
  change (repLadderF hq n 0 2 1).hom.hom
    ((repLadderE hq n 1 1 1).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b))) = _
  rw [fundOneVec, fundOneVec, repLadderE_one_fundVec hq (le_refl 1)]
  by_cases hab : a = b
  · subst hab
    have hemp : (({a} : Finset (Fin n)) \ {a}).attach = ∅ := by simp
    -- Unify the `Finset` type annotation on `{a} \ {a}` so `rw [hemp]` matches.
    change (repLadderF hq n 0 2 1).hom.hom
      ((-1 : K) ^ (1 - 1) • ∑ r ∈ (({a} : Finset (Fin n)) \ {a}).attach, _) = _
    rw [hemp]
    simp
  · have ha_not : a ∉ ({b} : Finset (Fin n)) := by simpa using hab
    have hsdiff : ({a} : Finset (Fin n)) \ {b} = {a} := by
      ext x; simp only [mem_sdiff, mem_singleton]; constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, hab⟩
    have hsum1 : ∑ r ∈ (({a} : Finset (Fin n)) \ {b}).attach,
        (-q) ^ (-(invCount {r.val} (({a} : Finset (Fin n)).erase r.val) : ℤ) +
          (invCount {r.val} {b} : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n)
          (fundVec (hq := hq) ⟨({a} : Finset (Fin n)).erase r.val, by
            rw [card_erase_of_mem (mem_sdiff.mp r.property).left, card_singleton]⟩)
          (fundVec (hq := hq) ⟨insert r.val {b}, by
            rw [card_insert_of_notMem (mem_sdiff.mp r.property).right, card_singleton]⟩) =
        (-q) ^ (invCount ({a} : Finset (Fin n)) {b} : ℤ) •
          BialgebraModule.tmul K (UqSl K q n)
            (fundVec (hq := hq) ⟨∅, card_empty⟩)
            (fundVec (hq := hq) ⟨{a, b}, by
              rw [card_insert_of_notMem ha_not, card_singleton]⟩) := by
      have hmem : a ∈ ({a} : Finset (Fin n)) \ {b} := by rw [hsdiff]; exact mem_singleton_self a
      have huniq : (({a} : Finset (Fin n)) \ {b}).attach = {⟨a, hmem⟩} := by
        ext ⟨x, hx⟩
        simp only [mem_attach, mem_singleton, Subtype.mk.injEq, true_iff]
        rw [hsdiff, mem_singleton] at hx
        exact hx
      rw [huniq, sum_singleton]
      have her : ({a} : Finset (Fin n)).erase a = ∅ := by simp
      congr 1
      · simp [her, invCount_empty_right]
      · congr 1; exact congrArg fundVec (Subtype.ext her)
    rw [hsum1, pow_zero, one_smul, hom_hom_tensor_smul, repLadderF_one_fundVec hq (by omega)]
    have hsdiff2 : ({a, b} : Finset (Fin n)) \ ∅ = {a, b} := sdiff_empty
    have hsum2 : ∑ r ∈ (({a, b} : Finset (Fin n)) \ ∅).attach,
        (-q) ^ (-(invCount (({a, b} : Finset (Fin n)).erase r.val) {r.val} : ℤ) +
          (invCount ∅ {r.val} : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n)
          (fundVec (hq := hq) ⟨insert r.val ∅, by
            rw [card_insert_of_notMem (mem_sdiff.mp r.property).right, card_empty]⟩)
          (fundVec (hq := hq) ⟨({a, b} : Finset (Fin n)).erase r.val, by
            rw [card_erase_of_mem (mem_sdiff.mp r.property).left,
              card_insert_of_notMem ha_not, card_singleton]⟩) =
        (-q) ^ (-(invCount ({b} : Finset (Fin n)) {a} : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b) +
        (-q) ^ (-(invCount ({a} : Finset (Fin n)) {b} : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec a) := by
      have ha_m : a ∈ ({a, b} : Finset (Fin n)) \ ∅ := by simp
      have hb_m : b ∈ ({a, b} : Finset (Fin n)) \ ∅ := by simp
      have hpair : (({a, b} : Finset (Fin n)) \ ∅).attach = {⟨a, ha_m⟩, ⟨b, hb_m⟩} := by
        ext ⟨x, hx⟩
        simp only [mem_attach, mem_insert, mem_singleton, Subtype.mk.injEq, true_iff]
        rw [hsdiff2] at hx
        simpa using hx
      have hne_sub : (⟨a, ha_m⟩ : {x // x ∈ ({a, b} : Finset (Fin n)) \ ∅}) ≠ ⟨b, hb_m⟩ := by
        intro h; exact hab (congrArg Subtype.val h)
      rw [hpair, sum_pair hne_sub]
      have her_a : ({a, b} : Finset (Fin n)).erase a = {b} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hx, h1 | h2⟩
          · exact absurd h1 hx
          · exact h2
        · rintro rfl; exact ⟨Ne.symm hab, Or.inr rfl⟩
      have her_b : ({a, b} : Finset (Fin n)).erase b = {a} := by
        ext x; simp only [mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hx, h1 | h2⟩
          · exact h1
          · exact absurd h2 hx
        · rintro rfl; exact ⟨hab, Or.inl rfl⟩
      congr 1
      · congr 1
        · simp [her_a, invCount_empty_left]
        · exact congrArg₂ (BialgebraModule.tmul K (UqSl K q n))
            (congrArg fundVec (Subtype.ext (by simp)))
            (congrArg fundVec (Subtype.ext her_a))
      · congr 1
        · simp [her_b, invCount_empty_left]
        · exact congrArg₂ (BialgebraModule.tmul K (UqSl K q n))
            (congrArg fundVec (Subtype.ext (by simp)))
            (congrArg fundVec (Subtype.ext her_b))
    rw [hsum2, invCount_singleton_singleton a b, invCount_singleton_singleton b a]
    simp only [hab, ↓reduceIte]
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    by_cases hlt : a < b
    · have hnot : ¬ b < a := not_lt.mpr hlt.le
      simp only [hlt, hnot, ↓reduceIte, h21, Nat.cast_one, Nat.cast_zero, neg_zero, zpow_one,
        zpow_zero, zpow_neg_one, pow_one, one_smul, smul_add]
      erw [smul_smul, smul_smul, smul_smul]
      rw [show (-q) * (-1 : K) = q by ring, show q * (-q)⁻¹ = -1 by field_simp [hq0]]
      simp only [sub_eq_add_neg, neg_smul, one_smul, fundOneVec]
      rfl
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      simp only [hlt, hgt, ↓reduceIte, h21, Nat.cast_one, Nat.cast_zero, neg_zero,
        zpow_zero, zpow_neg_one, pow_one, one_smul, smul_add]
      erw [smul_smul]
      rw [show (-1 : K) * (-q)⁻¹ = q⁻¹ by field_simp [hq0]]
      simp [sub_eq_add_neg, fundOneVec]

/-- Explicit basis action of the Hecke generator `heckeR` on $e_a \otimes e_b$. -/
theorem heckeR_tmul_basis (hq : q - q⁻¹ ≠ 0) {n : ℕ} (a b : Fin n) :
    (heckeR hq n).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) =
    if a = b then
      q • BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec a)
    else if a < b then
      BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec a)
    else
      BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec a) +
        (q - q⁻¹) • BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b) := by
  have hdef : (heckeR hq n).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) =
      q • BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b) -
        (repLadderE hq n 1 1 1 ≫ repLadderF hq n 0 2 1).hom.hom
          (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) := rfl
  rw [hdef, repLadderEF_one_one_basis hq a b]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]; abel
    · simp only [hlt, ↓reduceIte, sub_smul]; abel

/-- Explicit basis action of `heckeRInv` on $e_a \otimes e_b$. -/
theorem heckeRInv_tmul_basis (hq : q - q⁻¹ ≠ 0) {n : ℕ} (a b : Fin n) :
    (heckeRInv hq n).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) =
    if a = b then
      q⁻¹ • BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec a)
    else if a < b then
      BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec a) -
        (q - q⁻¹) • BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)
    else
      BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec a) := by
  have hdef : (heckeRInv hq n).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) =
      q⁻¹ • BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b) -
        (repLadderE hq n 1 1 1 ≫ repLadderF hq n 0 2 1).hom.hom
          (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) := rfl
  rw [hdef, repLadderEF_one_one_basis hq a b]
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, ↓reduceIte]
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte, sub_smul]; abel
    · simp only [hlt, ↓reduceIte]; abel

theorem heckeR_comp_inv (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    heckeR hq n ≫ heckeRInv hq n = 𝟙 _ := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundOne_tensor_hom_ext fun a b ↦ ?_
  -- Unfold categorical composition `(f ≫ g).hom.hom` and `(𝟙 _).hom.hom` on basis tensors.
  change (heckeRInv hq n).hom.hom ((heckeR hq n).hom.hom
    (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b))) =
    BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)
  rw [heckeR_tmul_basis hq a b]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, hom_hom_tensor_smul, heckeRInv_tmul_basis hq a a]
    erw [smul_smul]
    rw [mul_inv_cancel₀ hq0, one_smul]
  · simp only [hab, ↓reduceIte]
    by_cases hlt : a < b
    · have hgt : ¬ b < a := not_lt.mpr hlt.le
      simp only [hlt, hgt, Ne.symm hab, ↓reduceIte, heckeRInv_tmul_basis hq b a]
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      simp only [hlt, hgt, hab, Ne.symm hab, ↓reduceIte, map_add, hom_hom_tensor_smul,
        heckeRInv_tmul_basis hq b a, heckeRInv_tmul_basis hq a b]
      module

theorem heckeRInv_comp (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    heckeRInv hq n ≫ heckeR hq n = 𝟙 _ := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  refine fundOne_tensor_hom_ext fun a b ↦ ?_
  -- Unfold categorical composition `(f ≫ g).hom.hom` and `(𝟙 _).hom.hom` on basis tensors.
  change (heckeR hq n).hom.hom ((heckeRInv hq n).hom.hom
    (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b))) =
    BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)
  rw [heckeRInv_tmul_basis hq a b]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, hom_hom_tensor_smul, heckeR_tmul_basis hq a a]
    erw [smul_smul]
    rw [inv_mul_cancel₀ hq0, one_smul]
  · simp only [hab, ↓reduceIte]
    by_cases hlt : a < b
    · have hgt : ¬ b < a := not_lt.mpr hlt.le
      simp only [hlt, hgt, hab, Ne.symm hab, ↓reduceIte, map_sub, hom_hom_tensor_smul,
        heckeR_tmul_basis hq b a, heckeR_tmul_basis hq a b]
      module
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      simp only [hlt, hgt, Ne.symm hab, ↓reduceIte, heckeR_tmul_basis hq b a]

/-- Isomorphism `heckeRIso : V ⊗ V ≅ V ⊗ V` given by `heckeR`. -/
def heckeRIso (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    fundObj hq n 1 ⊗ fundObj hq n 1 ≅ fundObj hq n 1 ⊗ fundObj hq n 1 where
  hom := heckeR hq n
  inv := heckeRInv hq n
  hom_inv_id := heckeR_comp_inv hq n
  inv_hom_id := heckeRInv_comp hq n

/-- The normalized Jimbo $R$-matrix $R = v^{-1} \tilde{R}$ on $\mathbb{C}_q^n \otimes
\mathbb{C}_q^n$ for a chosen scalar $v \in K^\times$ (in §6, $v^n = q$). -/
def jimboR (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    fundObj hq n 1 ⊗ fundObj hq n 1 ⟶ fundObj hq n 1 ⊗ fundObj hq n 1 :=
  (v⁻¹ : K) • heckeR hq n

/-- Isomorphism `jimboRIso : V ⊗ V ≅ V ⊗ V` given by `jimboR`. -/
def jimboRIso (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    fundObj hq n 1 ⊗ fundObj hq n 1 ≅ fundObj hq n 1 ⊗ fundObj hq n 1 where
  hom := jimboR hq v n
  inv := (v : K) • heckeRInv hq n
  hom_inv_id := by
    simp only [jimboR, Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ v.ne_zero, one_smul, heckeR_comp_inv]
  inv_hom_id := by
    simp only [jimboR, Linear.smul_comp, Linear.comp_smul, smul_smul,
      inv_mul_cancel₀ v.ne_zero, one_smul, heckeRInv_comp]

theorem jimboR_def (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    jimboR hq v n = (v⁻¹ : K) • heckeR hq n := by rfl

theorem jimboRIso_hom (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) :
    (jimboRIso hq v n).hom = jimboR hq v n := by rfl

private abbrev tmul3 {hq : q - q⁻¹ ≠ 0} {n : ℕ} (a b c : Fin n) :
    (fundObj hq n 1 ⊗ (fundObj hq n 1 ⊗ fundObj hq n 1) :
      FiniteHopfModuleCat K (UqSl K q n)) :=
  BialgebraModule.tmul K (UqSl K q n) (fundOneVec a)
    (BialgebraModule.tmul K (UqSl K q n) (fundOneVec b) (fundOneVec c))

private theorem heckeR_left_tmul3 (hq : q - q⁻¹ ≠ 0) {n : ℕ} (a b c : Fin n) :
    (((α_ (fundObj hq n 1) (fundObj hq n 1) (fundObj hq n 1)).inv ≫
        (heckeR hq n ▷ fundObj hq n 1) ≫
        (α_ (fundObj hq n 1) (fundObj hq n 1) (fundObj hq n 1)).hom).hom.hom)
      (tmul3 (hq := hq) a b c) =
    if a = b then q • tmul3 (hq := hq) a a c
    else if a < b then tmul3 (hq := hq) b a c
    else tmul3 (hq := hq) b a c + (q - q⁻¹) • tmul3 (hq := hq) a b c := by
  rw [hom_hom_comp_apply, hom_hom_comp_apply, FiniteHopfModuleCat.associator_inv_tmul]
  erw [FiniteHopfModuleCat.whiskerRight_tmul]
  rw [heckeR_tmul_basis hq a b]
  split_ifs with hab hlt
  · erw [← BialgebraModule.smul_tmul']
    rw [hom_hom_tensor_smul]
    erw [FiniteHopfModuleCat.associator_hom_tmul]
    rfl
  · erw [FiniteHopfModuleCat.associator_hom_tmul]
    rfl
  · erw [BialgebraModule.add_tmul, ← BialgebraModule.smul_tmul']
    rw [map_add, hom_hom_tensor_smul]
    erw [FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.associator_hom_tmul]
    rfl

private theorem heckeR_right_tmul3 (hq : q - q⁻¹ ≠ 0) {n : ℕ} (a b c : Fin n) :
    ((fundObj hq n 1 ◁ heckeR hq n).hom.hom) (tmul3 (hq := hq) a b c) =
    if b = c then q • tmul3 (hq := hq) a b b
    else if b < c then tmul3 (hq := hq) a c b
    else tmul3 (hq := hq) a c b + (q - q⁻¹) • tmul3 (hq := hq) a b c := by
  erw [FiniteHopfModuleCat.whiskerLeft_tmul]
  rw [heckeR_tmul_basis hq b c]
  split_ifs with hbc hlt
  · erw [BialgebraModule.tmul_smul]
    rfl
  · rfl
  · erw [BialgebraModule.tmul_add, BialgebraModule.tmul_smul]
    rfl

/-- The Yang–Baxter equation for `heckeR`. -/
theorem heckeR_braid (hq : q - q⁻¹ ≠ 0) (n : ℕ) : SatisfiesYB (heckeR hq n) := by
  refine fundOne_tensor3_hom_ext fun a b c ↦ ?_
  let V := fundObj hq n 1
  let R₁ := (α_ V V V).inv ≫ (heckeR hq n ▷ V) ≫ (α_ V V V).hom
  let R₂ := V ◁ heckeR hq n
  let e : Fin n → Fin n → Fin n → (V ⊗ (V ⊗ V) : FiniteHopfModuleCat K (UqSl K q n)) :=
    fun x y z ↦ BialgebraModule.tmul K (UqSl K q n) (fundOneVec x)
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec y) (fundOneVec z))
  have hR₁ : ∀ x y z, R₁.hom.hom (e x y z) =
      if x = y then q • e x x z
      else if x < y then e y x z
      else e y x z + (q - q⁻¹) • e x y z := fun x y z ↦ heckeR_left_tmul3 hq x y z
  have hR₂ : ∀ x y z, R₂.hom.hom (e x y z) =
      if y = z then q • e x y y
      else if y < z then e x z y
      else e x z y + (q - q⁻¹) • e x y z := fun x y z ↦ heckeR_right_tmul3 hq x y z
  have hsmul₁ : ∀ (r : K) v, R₁.hom.hom (r • v) = r • R₁.hom.hom v := fun r v ↦
    hom_hom_tensor_smul R₁ r v
  have hsmul₂ : ∀ (r : K) v, R₂.hom.hom (r • v) = r • R₂.hom.hom v := fun r v ↦
    hom_hom_tensor_smul R₂ r v
  -- Unfold categorical composition `(f ≫ g).hom.hom` in terms of `R₁`, `R₂`, and `e`.
  change R₁.hom.hom (R₂.hom.hom (R₁.hom.hom (e a b c))) =
    R₂.hom.hom (R₁.hom.hom (R₂.hom.hom (e a b c)))
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rcases lt_trichotomy a b with hab | hab | hba
  · rcases lt_trichotomy b c with hbc | hbc | hcb
    · have hac : a < c := hab.trans hbc
      simp only [hR₁, hR₂, hab, hbc, hac, ne_of_lt, ↓reduceIte]
    · subst hbc
      simp only [hR₁, hR₂, hab, ne_of_lt, ↓reduceIte, hsmul₁, hsmul₂]
    · rcases lt_trichotomy a c with hac | hac | hca
      · simp only [hR₁, hR₂, hab, hcb, hac, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
          map_add, hsmul₁, hsmul₂]
      · subst hac
        simp only [hR₁, hR₂, hab, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
          map_add, hsmul₁, hsmul₂, smul_add, smul_smul]
        module
      · simp only [hR₁, hR₂, hab, hcb, hca, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
          map_add, hsmul₁, hsmul₂, smul_add, smul_smul]
        module
  · subst hab
    rcases lt_trichotomy a c with hac | hac | hca
    · simp only [hR₁, hR₂, hac, ne_of_lt, ↓reduceIte, hsmul₁, hsmul₂]
    · subst hac
      simp only [hR₁, hR₂, ↓reduceIte, hsmul₁, hsmul₂]
    · simp only [hR₁, hR₂, hca, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
        map_add, hsmul₁, hsmul₂, smul_add, smul_smul]
      simp only [sub_mul, mul_sub, mul_assoc, mul_inv_cancel₀ hq0, inv_mul_cancel₀ hq0,
        mul_one, one_mul]
      module
  · rcases lt_trichotomy b c with hbc | hbc | hcb
    · rcases lt_trichotomy a c with hac | hac | hca
      · simp only [hR₁, hR₂, hba, hbc, hac, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
          map_add, hsmul₁, hsmul₂]
      · subst hac
        simp only [hR₁, hR₂, hba, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
          map_add, hsmul₁, hsmul₂, smul_add, smul_smul]
        module
      · simp only [hR₁, hR₂, hba, hbc, hca, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
          map_add, hsmul₁, hsmul₂, smul_add, smul_smul]
        module
    · subst hbc
      simp only [hR₁, hR₂, hba, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
        map_add, hsmul₁, hsmul₂, smul_add, smul_smul]
      simp only [sub_mul, mul_sub, mul_assoc, mul_inv_cancel₀ hq0, inv_mul_cancel₀ hq0,
        mul_one, one_mul]
      module
    · have hca : c < a := hcb.trans hba
      simp only [hR₁, hR₂, hba, hcb, hca, ne_of_lt, ne_of_gt, not_lt_of_gt, ↓reduceIte,
        map_add, hsmul₁, hsmul₂, smul_add, smul_smul]
      module

/-- The Yang–Baxter equation for the normalized Jimbo $R$-matrix `jimboR`. -/
theorem jimboR_braid (hq : q - q⁻¹ ≠ 0) (v : Kˣ) (n : ℕ) : SatisfiesYB (jimboR hq v n) := by
  unfold SatisfiesYB jimboR
  simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, smul_smul]
  exact congrArg (((v⁻¹ : K) * (v⁻¹ : K) * (v⁻¹ : K)) • ·) (heckeR_braid hq n)

/-- Connection to `qExtMul 1 1 ≫ qExtComul 1 1`: it equals `q • 𝟙 - heckeR`. -/
theorem qExtMul_comp_qExtComul_one_one (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    qExtMul hq n 1 1 ≫ qExtComul hq n 1 1 =
      repLadderE hq n 1 1 1 ≫ repLadderF hq n 0 2 1 := by
  refine fundOne_tensor_hom_ext fun a b ↦ ?_
  rw [repLadderEF_one_one_basis hq a b]
  -- Unfold categorical composition `(f ≫ g).hom.hom` as function composition.
  change (qExtComul hq n 1 1).hom.hom ((qExtMul hq n 1 1).hom.hom
    (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b))) = _
  apply (fundObjTensorEquiv hq n 1 1).injective
  have hmul : fundObjEquiv hq n 2 ((qExtMul hq n 1 1).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b))) =
      if h : Disjoint ({a} : Finset (Fin n)) {b} then
        (-q) ^ invCount ({a} : Finset (Fin n)) {b} •
          QExtMod.basisVec ⟨{a} ∪ {b}, by
            rw [card_union_of_disjoint h, card_singleton, card_singleton]⟩
      else 0 := by
    have h := qExtMul_tmul_basis hq (n := n) (k := 1) (l := 1)
      ⟨{a}, card_singleton a⟩ ⟨{b}, card_singleton b⟩
    have htm : (fundObjTensorEquiv hq n 1 1).symm
        (BialgebraModule.tmul K (UqSl K q n)
          (QExtMod.basisVec (hq := hq) ⟨{a}, card_singleton a⟩)
          (QExtMod.basisVec (hq := hq) ⟨{b}, card_singleton b⟩)) =
        BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b) := by
      apply (fundObjTensorEquiv hq n 1 1).injective
      rw [LinearEquiv.apply_symm_apply, fundObjTensorEquiv_tmul, fundOneVec, fundOneVec,
        fundObjEquiv_fundVec, fundObjEquiv_fundVec]
    rw [htm] at h
    exact h
  have hmul' : (qExtMul hq n 1 1).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)) =
      (fundObjEquiv hq n 2).symm (fundObjEquiv hq n 2 ((qExtMul hq n 1 1).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (fundOneVec a) (fundOneVec b)))) := by
    simp
  rw [hmul', hmul]
  by_cases hab : a = b
  · subst hab
    simp
  · have hdisj : Disjoint ({a} : Finset (Fin n)) {b} := disjoint_singleton.mpr hab
    simp only [hdisj, hab, ↓reduceDIte, ↓reduceIte]
    have hsm : (fundObjEquiv hq n 2).symm
        ((-q) ^ invCount ({a} : Finset (Fin n)) {b} •
          QExtMod.basisVec (hq := hq) ⟨{a} ∪ {b}, by
            rw [card_union_of_disjoint hdisj, card_singleton, card_singleton]⟩) =
        (-q) ^ invCount ({a} : Finset (Fin n)) {b} •
          (fundObjEquiv hq n 2).symm (QExtMod.basisVec (hq := hq) ⟨{a} ∪ {b}, by
            rw [card_union_of_disjoint hdisj, card_singleton, card_singleton]⟩) :=
      ((fundObjEquiv hq n 2).restrictScalars K).symm.map_smul _ _
    rw [hsm, hom_hom_smul]
    erw [((fundObjTensorEquiv hq n 1 1).restrictScalars K).map_smul]
    -- Unfold `(fundObjTensorEquiv hq n 1 1).restrictScalars K` back to `fundObjTensorEquiv`.
    change (-q) ^ invCount ({a} : Finset (Fin n)) {b} •
      fundObjTensorEquiv hq n 1 1 _ = _
    rw [qExtComul_basis hq]
    have hun : ({a} : Finset (Fin n)) ∪ {b} = {a, b} := by ext x; simp
    have hpow : powersetCard 1 (({a} : Finset (Fin n)) ∪ {b}) = {{a}, {b}} := by
      ext T
      simp only [mem_powersetCard, hun, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hsub, hcard⟩
        rcases card_eq_one.mp hcard with ⟨x, rfl⟩
        have hx := hsub (mem_singleton_self x)
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp
      · rintro (rfl | rfl) <;> simp [subset_iff]
    have hmem_a : ({a} : Finset (Fin n)) ∈ powersetCard 1 (({a} : Finset (Fin n)) ∪ {b}) := by
      rw [hpow]; simp
    have hmem_b : ({b} : Finset (Fin n)) ∈ powersetCard 1 (({a} : Finset (Fin n)) ∪ {b}) := by
      rw [hpow]; simp
    have hatt : (powersetCard 1 (({a} : Finset (Fin n)) ∪ {b})).attach =
        {⟨{a}, hmem_a⟩, ⟨{b}, hmem_b⟩} := by
      ext ⟨T, hT⟩
      simp only [mem_attach, mem_insert, mem_singleton, Subtype.mk.injEq, true_iff]
      rw [hpow, mem_insert, mem_singleton] at hT
      exact hT
    have hne_ab : (⟨{a}, hmem_a⟩ : {T // T ∈ powersetCard 1 (({a} : Finset (Fin n)) ∪ {b})}) ≠
        ⟨{b}, hmem_b⟩ := by
      intro h
      have h1 : ({a} : Finset (Fin n)) = {b} := congrArg Subtype.val h
      exact hab (singleton_injective h1)
    rw [hatt, sum_pair hne_ab]
    have hsd_a : (({a} : Finset (Fin n)) ∪ {b}) \ {a} = {b} := by
      ext x; simp only [mem_sdiff, mem_union, mem_singleton]; constructor
      · rintro ⟨h1 | h2, hxa⟩
        · exact absurd h1 hxa
        · exact h2
      · rintro rfl; exact ⟨Or.inr rfl, Ne.symm hab⟩
    have hsd_b : (({a} : Finset (Fin n)) ∪ {b}) \ {b} = {a} := by
      ext x; simp only [mem_sdiff, mem_union, mem_singleton]; constructor
      · rintro ⟨h1 | h2, hxb⟩
        · exact h1
        · exact absurd h2 hxb
      · rintro rfl; exact ⟨Or.inl rfl, hab⟩
    have hsum_simp :
        ((-q) ^ (-(invCount ((({a} : Finset (Fin n)) ∪ {b}) \ {a}) {a} : ℤ)) •
            BialgebraModule.tmul K (UqSl K q n)
              (QExtMod.basisVec (hq := hq) ⟨{a}, (mem_powersetCard.mp hmem_a).right⟩)
              (QExtMod.basisVec (hq := hq) ⟨(({a} : Finset (Fin n)) ∪ {b}) \ {a}, by
                have h := mem_powersetCard.mp hmem_a
                rw [card_sdiff_of_subset h.left, card_union_of_disjoint hdisj, card_singleton,
                  card_singleton]⟩) +
          (-q) ^ (-(invCount ((({a} : Finset (Fin n)) ∪ {b}) \ {b}) {b} : ℤ)) •
            BialgebraModule.tmul K (UqSl K q n)
              (QExtMod.basisVec (hq := hq) ⟨{b}, (mem_powersetCard.mp hmem_b).right⟩)
              (QExtMod.basisVec (hq := hq) ⟨(({a} : Finset (Fin n)) ∪ {b}) \ {b}, by
                have h := mem_powersetCard.mp hmem_b
                rw [card_sdiff_of_subset h.left, card_union_of_disjoint hdisj, card_singleton,
                  card_singleton]⟩)) =
        (-q) ^ (-(invCount ({b} : Finset (Fin n)) {a} : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n)
            (QExtMod.basisVec (hq := hq) ⟨{a}, card_singleton a⟩)
            (QExtMod.basisVec (hq := hq) ⟨{b}, card_singleton b⟩) +
        (-q) ^ (-(invCount ({a} : Finset (Fin n)) {b} : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n)
            (QExtMod.basisVec (hq := hq) ⟨{b}, card_singleton b⟩)
            (QExtMod.basisVec (hq := hq) ⟨{a}, card_singleton a⟩) := by
      congr 1
      · congr 1
        · rw [hsd_a]
        · exact congrArg (BialgebraModule.tmul K (UqSl K q n) _)
            (congrArg QExtMod.basisVec (Subtype.ext hsd_a))
      · congr 1
        · rw [hsd_b]
        · exact congrArg (BialgebraModule.tmul K (UqSl K q n) _)
            (congrArg QExtMod.basisVec (Subtype.ext hsd_b))
    rw [hsum_simp, invCount_singleton_singleton a b, invCount_singleton_singleton b a]
    have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
    have heq_tmul : ∀ x y : Fin n,
        fundObjTensorEquiv hq n 1 1
          (BialgebraModule.tmul K (UqSl K q n) (fundOneVec x) (fundOneVec y)) =
        BialgebraModule.tmul K (UqSl K q n)
          (QExtMod.basisVec (hq := hq) ⟨{x}, card_singleton x⟩)
          (QExtMod.basisVec (hq := hq) ⟨{y}, card_singleton y⟩) := fun x y ↦ by
      rw [fundObjTensorEquiv_tmul, fundOneVec, fundOneVec, fundObjEquiv_fundVec,
        fundObjEquiv_fundVec]
    have hsm_ten : ∀ (c : K)
        (v : (fundObj hq n 1 ⊗ fundObj hq n 1 : FiniteHopfModuleCat K (UqSl K q n))),
        fundObjTensorEquiv hq n 1 1 (c • v) = c • fundObjTensorEquiv hq n 1 1 v := fun c v ↦
      ((fundObjTensorEquiv hq n 1 1).restrictScalars K).map_smul c v
    by_cases hlt : a < b
    · have hnot : ¬ b < a := not_lt.mpr hlt.le
      simp only [hlt, hnot, ↓reduceIte, map_sub, heq_tmul,
        mul_one, pow_one, Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero, zpow_neg_one,
        one_smul, smul_add, smul_smul]
      have hq1 : (-q) * (-1 : K) = q := by ring
      have hq2 : (-q) * ((-1 : K) * (-q)⁻¹) = -1 := by field_simp [hq0]
      rw [hq1, hq2]
      simp only [neg_smul, one_smul, ← sub_eq_add_neg]
      erw [hsm_ten, heq_tmul]
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      simp only [hlt, hgt, ↓reduceIte, map_sub, heq_tmul,
        mul_one, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one, neg_zero, zpow_zero,
        zpow_neg_one, one_smul, smul_add, smul_smul]
      rw [show (-1 : K) * (-q)⁻¹ = q⁻¹ by field_simp [hq0], sub_eq_add_neg]
      erw [hsm_ten, heq_tmul]
      simp [neg_smul, one_smul]

end JimboRMatrix

end Papers.arxiv_1210_6437
