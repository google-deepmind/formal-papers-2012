/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.ClassicalDotAlg
public import PaperLib.Algebra.QuantumGroup.UqGl.LeviSubalgebra
public import PaperLib.RepresentationTheory.HeckeAlgebra.GenericSemisimplicity

import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tensor-Space Realization and Squeeze 1 for `DotAlgRing`

Builds the tensor-space realization and first dimension squeeze for Doty's theorem (Lemma 4.4.2 of
Cautis–Kamnitzer–Morrison, `arXiv:1210.6437v4`):

1. `uqGlToDotAlgRing`: algebra homomorphism `UqGl K u m →ₐ[K] DotAlgRing K u S` (swapping `e`/`f`
   to match `QuantumGroup.UqGl`'s positive-root convention).
2. `dotAlgTensorRep`: representation `DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] End_K(V^{⊗r})`
   factoring `QuantumGroup.UqGl.stdRepTensor` and commuting with `jimbo (Fin m) u`.
3. **Squeeze 1** (`dotAlgTensorRepToCentEquiv`, `finrank_dotAlgRing_nonnegSumFinset`): over any
   characteristic-zero field `K` with `u : Kˣ` transcendental over `ℚ`,
   `DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K] centralizer K (range (jimbo (Fin m) u))`.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti QuantumGroup.UqGl HeckeAlgebra

namespace Papers.arxiv_1210_6437

universe u

section TensorRealization

open DotAlgRing

/-- Helper: `ringQInt u a` expressed via `(u - u⁻¹)⁻¹ * (u^a - u^(-a))`. -/
theorem ringQInt_eq_inv_mul_zpow_sub {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) (a : ℤ) :
    ringQInt u a = ((u : K) - (u : K)⁻¹)⁻¹ * (((u ^ a : Kˣ) : K) - ((u ^ (-a) : Kˣ) : K)) := by
  rw [ringQInt_eq_quantumInteger u hq a, TauCeti.quantumInteger_def, div_eq_inv_mul]
  simp only [Units.val_zpow_eq_zpow_val]

private theorem dotAlgRing_sum_idemp_mul {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (c₁ c₂ : S → K) :
    (∑ ν : S, c₁ ν • idemp (R := K) u ν) * (∑ ν : S, c₂ ν • idemp u ν) =
      ∑ ν : S, (c₁ ν * c₂ ν) • idemp u ν := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single ν]
  · rw [smul_mul_assoc, mul_smul_comm, idemp_mul]; simp [smul_smul]
  · intro η _ hη; rw [smul_mul_assoc, mul_smul_comm, idemp_mul]; simp [Ne.symm hη]
  · intro h; exact absurd (Finset.mem_univ ν) h

private theorem uqGlToDotAlgRing_hde {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    (S : Finset (GlWeight m)) (j : Fin m) (i : Fin (m - 1)) :
    (∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν) * genF u i =
      cartanScale (u : K) j i •
        (genF u i * ∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν) := by
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  have h1 : (∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν * genF u i) =
      ∑ ν : S, if h : ν.val + simpleRoot i ∈ S then
        ((u ^ (ν.val j) : Kˣ) : K) • (genF u i * idemp u ⟨ν.val + simpleRoot i, h⟩)
      else 0 := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [smul_mul_assoc, idemp_mul_f]; split_ifs <;> simp
  have h2 :
      (∑ ν : S, cartanScale (u : K) j i • (genF u i * ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν)) =
      ∑ ν : S, if h : ν.val - simpleRoot i ∈ S then
        (cartanScale (u : K) j i * ((u ^ (ν.val j) : Kˣ) : K)) • (genF u i * idemp u ν)
      else 0 := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [mul_smul_comm, smul_smul]
    by_cases h : ν.val - simpleRoot i ∈ S
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hz : genF (R := K) u i * idemp u ν = 0 := by rw [f_mul_idemp]; simp [h]
      rw [hz, smul_zero]
  rw [h1, h2]
  refine Finset.sum_bij_ne_zero (fun ν _ hne ↦
    ⟨ν.val + simpleRoot i, by by_contra hm; exact hne (by simp [hm])⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun ν₁ _ _ ν₂ _ _ heq ↦ Subtype.ext (by
      have h' : ν₁.val + simpleRoot i = ν₂.val + simpleRoot i := congrArg Subtype.val heq
      exact add_right_cancel h'))
    (fun η _ hne ↦ by
      have hmem : η.val - simpleRoot i ∈ S := by by_contra hm; exact hne (by simp [hm])
      refine ⟨⟨η.val - simpleRoot i, hmem⟩, Finset.mem_univ _, ?_, ?_⟩
      · intro h0; apply hne
        have hadd : η.val - simpleRoot i + simpleRoot i = η.val := sub_add_cancel _ _
        have hmem' : η.val - simpleRoot i + simpleRoot i ∈ S := by rw [hadd]; exact η.property
        simp only [hmem', ↓reduceDIte] at h0
        have hsub : (⟨η.val - simpleRoot i + simpleRoot i, hmem'⟩ : S) = η := Subtype.ext hadd
        rw [hsub] at h0
        have hmul0 := congrArg (fun x ↦ ((u ^ (-(η.val - simpleRoot i) j) : Kˣ) : K) • x) h0
        rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_smul, smul_zero] at hmul0
        simp [hmem, hmul0]
      · exact Subtype.ext (sub_add_cancel _ _))
    (fun ν _ hne ↦ by
      have hmem : ν.val + simpleRoot i ∈ S := by by_contra hm; exact hne (by simp [hm])
      have hsub : ν.val + simpleRoot i - simpleRoot i = ν.val := add_sub_cancel_right _ _
      have hmem' : ν.val + simpleRoot i - simpleRoot i ∈ S := by rw [hsub]; exact ν.property
      simp only [hmem, hmem', ↓reduceDIte]
      congr 1
      rw [cartanScale_def]
      have hval : (ν.val + simpleRoot i) j =
          ν.val j + if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0 := rfl
      rw [hval]
      by_cases hj1 : j.val = i.val + 1
      · have hne' : i.val + 1 ≠ i.val := by omega
        simp only [hj1, hne', ↓reduceIte]
        rw [zpow_add, Units.val_mul, zpow_neg_one, Units.val_inv_eq_inv_val]
        field_simp [u.ne_zero]
      · by_cases hj0 : j.val = i.val
        · have hne' : i.val ≠ i.val + 1 := by omega
          simp only [hj0, hne', ↓reduceIte]
          rw [zpow_add, Units.val_mul, zpow_one]
          field_simp [u.ne_zero]
        · simp [hj1, hj0])

private theorem uqGlToDotAlgRing_hdf {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    (S : Finset (GlWeight m)) (j : Fin m) (i : Fin (m - 1)) :
    (∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν) * genE u i =
      cartanScaleInv (u : K) j i •
        (genE u i * ∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν) := by
  rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  have h1 : (∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν * genE u i) =
      ∑ ν : S, if h : ν.val - simpleRoot i ∈ S then
        ((u ^ (ν.val j) : Kˣ) : K) • (genE u i * idemp u ⟨ν.val - simpleRoot i, h⟩)
      else 0 := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [smul_mul_assoc, idemp_mul_e]; split_ifs <;> simp
  have h2 : (∑ ν : S, cartanScaleInv (u : K) j i •
        (genE u i * ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν)) =
      ∑ ν : S, if h : ν.val + simpleRoot i ∈ S then
        (cartanScaleInv (u : K) j i * ((u ^ (ν.val j) : Kˣ) : K)) • (genE u i * idemp u ν)
      else 0 := by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [mul_smul_comm, smul_smul]
    by_cases h : ν.val + simpleRoot i ∈ S
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hz : genE (R := K) u i * idemp u ν = 0 := by rw [e_mul_idemp]; simp [h]
      rw [hz, smul_zero]
  rw [h1, h2]
  refine Finset.sum_bij_ne_zero (fun ν _ hne ↦
    ⟨ν.val - simpleRoot i, by by_contra hm; exact hne (by simp [hm])⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun ν₁ _ _ ν₂ _ _ heq ↦ Subtype.ext (by
      have h' : ν₁.val - simpleRoot i = ν₂.val - simpleRoot i := congrArg Subtype.val heq
      exact sub_left_inj.mp h'))
    (fun η _ hne ↦ by
      have hmem : η.val + simpleRoot i ∈ S := by by_contra hm; exact hne (by simp [hm])
      refine ⟨⟨η.val + simpleRoot i, hmem⟩, Finset.mem_univ _, ?_, ?_⟩
      · intro h0; apply hne
        have hsub : η.val + simpleRoot i - simpleRoot i = η.val := add_sub_cancel_right _ _
        have hmem' : η.val + simpleRoot i - simpleRoot i ∈ S := by rw [hsub]; exact η.property
        simp only [hmem', ↓reduceDIte] at h0
        have hsub' : (⟨η.val + simpleRoot i - simpleRoot i, hmem'⟩ : S) = η := Subtype.ext hsub
        rw [hsub'] at h0
        have hmul0 := congrArg (fun x ↦ ((u ^ (-(η.val + simpleRoot i) j) : Kˣ) : K) • x) h0
        rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_smul, smul_zero] at hmul0
        simp [hmem, hmul0]
      · exact Subtype.ext (add_sub_cancel_right _ _))
    (fun ν _ hne ↦ by
      have hmem : ν.val - simpleRoot i ∈ S := by by_contra hm; exact hne (by simp [hm])
      have hadd : ν.val - simpleRoot i + simpleRoot i = ν.val := sub_add_cancel _ _
      have hmem' : ν.val - simpleRoot i + simpleRoot i ∈ S := by rw [hadd]; exact ν.property
      simp only [hmem, hmem', ↓reduceDIte]
      congr 1
      rw [cartanScaleInv_def]
      have hval : (ν.val - simpleRoot i) j =
          ν.val j - if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0 := rfl
      rw [hval]
      by_cases hj1 : j.val = i.val + 1
      · have hne' : i.val + 1 ≠ i.val := by omega
        simp only [hj1, hne', ↓reduceIte, sub_neg_eq_add]
        rw [zpow_add, Units.val_mul, zpow_one]
        field_simp [u.ne_zero]
      · by_cases hj0 : j.val = i.val
        · have hne' : i.val ≠ i.val + 1 := by omega
          simp only [hj0, hne', ↓reduceIte]
          rw [sub_eq_add_neg, zpow_add, Units.val_mul, zpow_neg_one, Units.val_inv_eq_inv_val]
          field_simp [u.ne_zero]
        · simp [hj1, hj0])

private theorem uqGlToDotAlgRing_hefSame {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m : ℕ} (S : Finset (GlWeight m)) (i : Fin (m - 1)) :
    genF u i * genE u i - genE u i * genF u i =
      ((u : K) - (u : K)⁻¹)⁻¹ •
        ((∑ ν : S, ((u ^ (ν.val ⟨i.val + 1, by omega⟩) : Kˣ) : K) • idemp u ν) *
            (∑ ν : S, ((u ^ (-ν.val ⟨i.val, by omega⟩) : Kˣ) : K) • idemp u ν) -
          (∑ ν : S, ((u ^ (ν.val ⟨i.val, by omega⟩) : Kˣ) : K) • idemp u ν) *
            (∑ ν : S, ((u ^ (-ν.val ⟨i.val + 1, by omega⟩) : Kˣ) : K) • idemp u ν)) := by
  have hcomm := ef_comm_same (R := K) (u := u) (S := S) i
  calc genF u i * genE u i - genE u i * genF u i
      = -(genE u i * genF u i - genF u i * genE u i) := by abel
    _ = -(∑ ν : S, ringQInt u (weightPairing ν.val i) • idemp u ν) := by rw [hcomm]
    _ = ∑ ν : S, (-ringQInt u (weightPairing ν.val i)) • idemp u ν := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ν _ ↦ (neg_smul _ _).symm
    _ = _ := by
        rw [dotAlgRing_sum_idemp_mul, dotAlgRing_sum_idemp_mul, ← Finset.sum_sub_distrib _ _,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [← sub_smul, smul_smul, ringQInt_eq_inv_mul_zpow_sub hq]
        congr 1
        simp only [weightPairing, Units.val_zpow_eq_zpow_val, neg_sub]
        rw [← zpow_add₀ u.ne_zero, ← zpow_add₀ u.ne_zero]
        have he1 : ν.val ⟨i.val + 1, by omega⟩ + -ν.val ⟨i.val, by omega⟩ =
            ν.val ⟨i.val + 1, by omega⟩ - ν.val ⟨i.val, by omega⟩ := by omega
        have he2 : ν.val ⟨i.val, by omega⟩ + -ν.val ⟨i.val + 1, by omega⟩ =
            ν.val ⟨i.val, by omega⟩ - ν.val ⟨i.val + 1, by omega⟩ := by omega
        rw [he1, he2]; ring

/-- The algebra homomorphism `UqGl K (u : K) m →ₐ[K] DotAlgRing K u S` sending
`d j ↦ ∑ ν, u^(ν j) • 1_ν`, `dInv j ↦ ∑ ν, u^(-ν j) • 1_ν`, `e i ↦ genF u i`, `f i ↦ genE u i`. -/
def uqGlToDotAlgRing {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} (S : Finset (GlWeight m)) :
    QuantumGroup.UqGl K (u : K) m →ₐ[K] DotAlgRing K u S :=
  let D : Fin m → DotAlgRing K u S := fun j ↦ ∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν
  let DI : Fin m → DotAlgRing K u S := fun j ↦ ∑ ν : S, ((u ^ (-ν.val j) : Kˣ) : K) • idemp u ν
  QuantumGroup.UqGl.lift (q := (u : K)) D DI (genF u) (genE u)
    (fun j ↦ by
      dsimp only [D, DI]; rw [dotAlgRing_sum_idemp_mul]
      have h1 : ∀ ν : S, (((u ^ (ν.val j) : Kˣ) : K) * ((u ^ (-ν.val j) : Kˣ) : K)) = 1 :=
        fun ν ↦ by rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      simp_rw [h1, one_smul]; exact sum_idemp)
    (fun j ↦ by
      dsimp only [D, DI]; rw [dotAlgRing_sum_idemp_mul]
      have h1 : ∀ ν : S, (((u ^ (-ν.val j) : Kˣ) : K) * ((u ^ (ν.val j) : Kˣ) : K)) = 1 :=
        fun ν ↦ by rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      simp_rw [h1, one_smul]; exact sum_idemp)
    (fun j j' ↦ by
      dsimp only [D]; rw [dotAlgRing_sum_idemp_mul, dotAlgRing_sum_idemp_mul]
      exact Finset.sum_congr rfl fun ν _ ↦ by rw [mul_comm])
    (uqGlToDotAlgRing_hde S) (uqGlToDotAlgRing_hdf S) (uqGlToDotAlgRing_hefSame hq S)
    (fun _ _ hij ↦ (ef_comm_ne hij.symm).symm)
    (fun _ _ h ↦ ff_comm (by omega))
    (fun _ _ h ↦ ee_comm (by omega))
    (fun i j h ↦ by
      have hs := serre_f (R := K) (u := u) (S := S) h
      rw [Units.val_inv_eq_inv_val] at hs
      rw [← mul_assoc (genF u j), sub_add_eq_add_sub, hs, sub_self])
    (fun i j h ↦ by
      have hs := serre_e (R := K) (u := u) (S := S) h
      rw [Units.val_inv_eq_inv_val] at hs
      rw [← mul_assoc (genE u j), sub_add_eq_add_sub, hs, sub_self])

@[simp] theorem uqGlToDotAlgRing_e {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} (S : Finset (GlWeight m)) (i : Fin (m - 1)) :
    uqGlToDotAlgRing hq S (e (u : K) i) = genF u i := lift_e i

@[simp] theorem uqGlToDotAlgRing_f {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} (S : Finset (GlWeight m)) (i : Fin (m - 1)) :
    uqGlToDotAlgRing hq S (f (u : K) i) = genE u i := lift_f i

/-- The $\mathfrak{gl}_m$-weight of a word `w : Fin r → Fin m`, counting occurrences of each
letter. -/
def wordGlWeight {m r : ℕ} (w : Fin r → Fin m) : GlWeight m :=
  fun j ↦ ((Finset.univ.filter fun s : Fin r ↦ w s = j).card : ℤ)

theorem wordGlWeight_mem_nonnegSumFinset {m r : ℕ} (w : Fin r → Fin m) :
    wordGlWeight w ∈ nonnegSumFinset m r := by
  rw [mem_nonnegSumFinset]
  refine ⟨fun j ↦ Int.natCast_nonneg _, ?_⟩
  simp only [weightSum, wordGlWeight]
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion (fun a _ b _ h ↦ Finset.disjoint_filter.mpr
    fun s _ h1 h2 ↦ h (h1.symm.trans h2))]
  have huniv : (Finset.univ.biUnion fun j : Fin m ↦ Finset.univ.filter fun s : Fin r ↦ w s = j) =
      Finset.univ := by ext s; simp
  rw [huniv, Finset.card_fin]

theorem wordGlWeight_update {m r : ℕ} (w : Fin r → Fin m) (s : Fin r) (src dst : Fin m)
    (hs : w s = src) (hne : src ≠ dst) :
    wordGlWeight (Function.update w s dst) =
      fun j ↦ wordGlWeight w j + (if j = dst then 1 else if j = src then -1 else 0) := by
  funext j
  simp only [wordGlWeight]
  by_cases hjd : j = dst
  · subst hjd
    have hns : j ≠ src := hne.symm
    simp only [↓reduceIte]
    have hfilt : (Finset.univ.filter fun t : Fin r ↦ Function.update w s j t = j) =
        insert s (Finset.univ.filter fun t : Fin r ↦ w t = j) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hts : t = s
      · subst hts; simp [hs, hns.symm]
      · simp [hts]
    have hnot : s ∉ Finset.univ.filter (fun t : Fin r ↦ w t = j) := by
      simp [hs, hns.symm]
    rw [hfilt, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
  · by_cases hjs : j = src
    · subst hjs
      simp only [hjd, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun t : Fin r ↦ Function.update w s dst t = j) =
          (Finset.univ.filter fun t : Fin r ↦ w t = j).erase s := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hts : t = s
        · subst hts; simp [Ne.symm hjd]
        · simp [hts]
      have hmem : s ∈ Finset.univ.filter (fun t : Fin r ↦ w t = j) := by simp [hs]
      rw [hfilt, Finset.card_erase_of_mem hmem]
      have hpos : 1 ≤ (Finset.univ.filter fun t : Fin r ↦ w t = j).card :=
        Finset.card_pos.mpr ⟨s, hmem⟩
      omega
    · simp only [hjd, hjs, ↓reduceIte, add_zero]
      congr 2; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hts : t = s
      · subst hts; simp [hs, Ne.symm hjd, Ne.symm hjs]
      · simp [Function.update_of_ne hts]

theorem wordGlWeight_comp_swap {m r : ℕ} (w : Fin r → Fin m) (j k : Fin r) :
    wordGlWeight (w ∘ Equiv.swap j k) = wordGlWeight w := by
  funext a
  simp only [wordGlWeight]
  congr 1
  refine Finset.card_bij (fun s _ ↦ Equiv.swap j k s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hs ⊢
    exact hs
  · intro s₁ _ s₂ _ h; exact (Equiv.swap j k).injective h
  · intro s hs
    refine ⟨Equiv.swap j k s, ?_, Equiv.swap_apply_self j k s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hs ⊢
    have hinv : Equiv.swap j k (Equiv.swap j k s) = s := by
      simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all
    rwa [hinv]

/-- Weight-space projector onto words of weight `ν` in `((Fin r → Fin m) →₀ K)`. -/
def weightProj {K : Type u} [Field K] {m r : ℕ} (ν : GlWeight m) :
    Module.End K ((Fin r → Fin m) →₀ K) :=
  Finsupp.lsum K fun w ↦ LinearMap.toSpanSingleton K _ <|
    if wordGlWeight w = ν then Finsupp.single w 1 else 0

@[simp] theorem weightProj_single_coeff {K : Type u} [Field K] {m r : ℕ} (ν : GlWeight m)
    (w : Fin r → Fin m) (c : K) :
    weightProj (K := K) ν (Finsupp.single w c) =
      if wordGlWeight w = ν then Finsupp.single w c else 0 := by
  simp only [weightProj, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs <;> simp

theorem weightProj_single {K : Type u} [Field K] {m r : ℕ} (ν : GlWeight m)
    (w : Fin r → Fin m) :
    weightProj (K := K) ν (Finsupp.single w 1) =
      if wordGlWeight w = ν then Finsupp.single w 1 else 0 :=
  weightProj_single_coeff ν w 1

private theorem weightProj_sum_eq_one {K : Type u} [Field K] (m r : ℕ) :
    (∑ η : nonnegSumFinset m r, weightProj (K := K) (r := r) η.val) = 1 := by
  apply Finsupp.lhom_ext'; intro u'; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
    weightProj_single, one_apply_eq_self]
  rw [Finset.sum_eq_single ⟨wordGlWeight u', wordGlWeight_mem_nonnegSumFinset u'⟩]
  · simp
  · intro η _ hη; simp [show wordGlWeight u' ≠ η.val from fun h ↦ hη (Subtype.ext h.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem weightProj_stdRepTensor_f_single {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (w : Fin r → Fin m)
    (η : GlWeight m) :
    weightProj (K := K) η (stdRepTensor K hq m r (f (u : K) i) (Finsupp.single w 1)) =
      if wordGlWeight w + simpleRoot i = η then
        stdRepTensor K hq m r (f (u : K) i) (Finsupp.single w 1)
      else 0 := by
  rw [stdRepTensor_f_single, map_sum]
  have hterm : ∀ s : Fin r,
      weightProj (K := K) η (if w s = ⟨i.val + 1, by omega⟩ then
        (∏ t : Fin r, if s < t then
          (if (w t : ℕ) = (i : ℕ) + 1 then (u : K)⁻¹
           else if (w t : ℕ) = (i : ℕ) then (u : K) else 1)
         else 1) • Finsupp.single (Function.update w s ⟨i.val, by omega⟩) 1 else 0) =
      if wordGlWeight w + simpleRoot i = η then
        (if w s = ⟨i.val + 1, by omega⟩ then
          (∏ t : Fin r, if s < t then
            (if (w t : ℕ) = (i : ℕ) + 1 then (u : K)⁻¹
             else if (w t : ℕ) = (i : ℕ) then (u : K) else 1)
           else 1) • Finsupp.single (Function.update w s ⟨i.val, by omega⟩) 1 else 0)
      else 0 := fun s ↦ by
    by_cases hs : w s = ⟨i.val + 1, by omega⟩
    · simp only [hs, ↓reduceIte, map_smul, weightProj_single]
      have hupd : wordGlWeight (Function.update w s ⟨i.val, by omega⟩) =
          wordGlWeight w + simpleRoot i := by
        rw [wordGlWeight_update w s ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ hs
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        funext j; simp only [Pi.add_apply, simpleRoot, Fin.ext_iff]
      rw [hupd]; split_ifs <;> simp
    · simp [hs]
  simp_rw [hterm]
  split_ifs <;> simp

private theorem weightProj_stdRepTensor_e_single {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (w : Fin r → Fin m)
    (η : GlWeight m) :
    weightProj (K := K) η (stdRepTensor K hq m r (e (u : K) i) (Finsupp.single w 1)) =
      if wordGlWeight w - simpleRoot i = η then
        stdRepTensor K hq m r (e (u : K) i) (Finsupp.single w 1)
      else 0 := by
  rw [stdRepTensor_e_single, map_sum]
  have hterm : ∀ s : Fin r,
      weightProj (K := K) η (if w s = ⟨i.val, by omega⟩ then
        (∏ t : Fin r, if t < s then
          (if (w t : ℕ) = (i : ℕ) + 1 then (u : K)
           else if (w t : ℕ) = (i : ℕ) then (u : K)⁻¹ else 1)
         else 1) • Finsupp.single (Function.update w s ⟨i.val + 1, by omega⟩) 1 else 0) =
      if wordGlWeight w - simpleRoot i = η then
        (if w s = ⟨i.val, by omega⟩ then
          (∏ t : Fin r, if t < s then
            (if (w t : ℕ) = (i : ℕ) + 1 then (u : K)
             else if (w t : ℕ) = (i : ℕ) then (u : K)⁻¹ else 1)
           else 1) • Finsupp.single (Function.update w s ⟨i.val + 1, by omega⟩) 1 else 0)
      else 0 := fun s ↦ by
    by_cases hs : w s = ⟨i.val, by omega⟩
    · simp only [hs, ↓reduceIte, map_smul, weightProj_single]
      have hupd : wordGlWeight (Function.update w s ⟨i.val + 1, by omega⟩) =
          wordGlWeight w - simpleRoot i := by
        rw [wordGlWeight_update w s ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ hs
          (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        funext j; simp only [Pi.sub_apply, simpleRoot, Fin.ext_iff]
        by_cases h1 : j.val = i.val + 1
        · simp [h1]
        · by_cases h2 : j.val = i.val
          · simp [h2, sub_eq_add_neg]
          · simp [h1, h2]
      rw [hupd]; split_ifs <;> simp
    · simp [hs]
  simp_rw [hterm]
  split_ifs <;> simp

private theorem weightProj_mul_weightProj {K : Type u} [Field K] {m r : ℕ}
    (ν ν' : nonnegSumFinset m r) :
    weightProj (K := K) (r := r) ν.val * weightProj ν'.val =
      if ν = ν' then weightProj ν.val else 0 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, weightProj_single]
  by_cases h1 : wordGlWeight w = ν'.val <;> by_cases h2 : ν = ν'
  · subst h2; simp [h1]
  · have hne : wordGlWeight w ≠ ν.val := fun h ↦ h2 (Subtype.ext (h.symm.trans h1))
    simp [h1, h2, Ne.symm h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

private theorem stdRepTensor_f_mul_weightProj {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (ν : nonnegSumFinset m r) :
    stdRepTensor K hq m r (f (u : K) i) * weightProj ν.val =
      if h : ν.val + simpleRoot i ∈ nonnegSumFinset m r then
        weightProj (⟨ν.val + simpleRoot i, h⟩ : nonnegSumFinset m r).val *
          stdRepTensor K hq m r (f (u : K) i)
      else 0 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, weightProj_single]
  by_cases hm : ν.val + simpleRoot i ∈ nonnegSumFinset m r <;>
    by_cases h1 : wordGlWeight w = ν.val
  · simp only [hm, h1, ↓reduceDIte, ↓reduceIte, mul_apply_eq_comp,
      weightProj_stdRepTensor_f_single]
  · have hne : wordGlWeight w + simpleRoot i ≠ ν.val + simpleRoot i := fun h ↦
      h1 (add_right_cancel h)
    simp only [hm, h1, ↓reduceDIte, ↓reduceIte, mul_apply_eq_comp,
      weightProj_stdRepTensor_f_single, map_zero, hne]
  · simp only [hm, h1, ↓reduceDIte, ↓reduceIte, LinearMap.zero_apply]
    have hsum := congrArg (fun g : Module.End K ((Fin r → Fin m) →₀ K) ↦
        g (stdRepTensor K hq m r (f (u : K) i) (Finsupp.single w 1))) (weightProj_sum_eq_one m r)
    rw [LinearMap.sum_apply, one_apply_eq_self] at hsum
    rw [← hsum]
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    rw [weightProj_stdRepTensor_f_single, h1]
    have hne : ν.val + simpleRoot i ≠ η.val := fun h ↦ hm (h ▸ η.property)
    simp [hne]
  · simp [hm, h1]

private theorem weightProj_mul_stdRepTensor_f {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (ν : nonnegSumFinset m r) :
    weightProj ν.val * stdRepTensor K hq m r (f (u : K) i) =
      if h : ν.val - simpleRoot i ∈ nonnegSumFinset m r then
        stdRepTensor K hq m r (f (u : K) i) *
          weightProj (⟨ν.val - simpleRoot i, h⟩ : nonnegSumFinset m r).val
      else 0 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    weightProj_stdRepTensor_f_single]
  by_cases hm : ν.val - simpleRoot i ∈ nonnegSumFinset m r <;>
    by_cases h1 : wordGlWeight w + simpleRoot i = ν.val
  · have heq : wordGlWeight w = ν.val - simpleRoot i := eq_sub_of_add_eq h1
    simp only [hm, ↓reduceDIte, ↓reduceIte, mul_apply_eq_comp, weightProj_single, heq,
      sub_add_cancel]
  · have hne : wordGlWeight w ≠ ν.val - simpleRoot i := fun h ↦ h1 (by rw [h, sub_add_cancel])
    simp only [hm, h1, ↓reduceDIte, ↓reduceIte, mul_apply_eq_comp, weightProj_single, hne,
      map_zero]
  · exfalso; apply hm
    have heq : ν.val - simpleRoot i = wordGlWeight w := (eq_sub_of_add_eq h1).symm
    rw [heq]; exact wordGlWeight_mem_nonnegSumFinset w
  · simp [hm, h1]

private theorem stdRepTensor_e_mul_weightProj {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (ν : nonnegSumFinset m r) :
    stdRepTensor K hq m r (e (u : K) i) * weightProj ν.val =
      if h : ν.val - simpleRoot i ∈ nonnegSumFinset m r then
        weightProj (⟨ν.val - simpleRoot i, h⟩ : nonnegSumFinset m r).val *
          stdRepTensor K hq m r (e (u : K) i)
      else 0 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, weightProj_single]
  by_cases hm : ν.val - simpleRoot i ∈ nonnegSumFinset m r <;>
    by_cases h1 : wordGlWeight w = ν.val
  · simp only [hm, h1, ↓reduceDIte, ↓reduceIte, mul_apply_eq_comp,
      weightProj_stdRepTensor_e_single]
  · have hne : wordGlWeight w - simpleRoot i ≠ ν.val - simpleRoot i := fun h ↦
      h1 (sub_left_inj.mp h)
    simp only [hm, h1, ↓reduceDIte, ↓reduceIte, mul_apply_eq_comp,
      weightProj_stdRepTensor_e_single, map_zero, hne]
  · simp only [hm, h1, ↓reduceDIte, ↓reduceIte, LinearMap.zero_apply]
    have hsum := congrArg (fun g : Module.End K ((Fin r → Fin m) →₀ K) ↦
        g (stdRepTensor K hq m r (e (u : K) i) (Finsupp.single w 1))) (weightProj_sum_eq_one m r)
    rw [LinearMap.sum_apply, one_apply_eq_self] at hsum
    rw [← hsum]
    refine Finset.sum_eq_zero fun η _ ↦ ?_
    rw [weightProj_stdRepTensor_e_single, h1]
    have hne : ν.val - simpleRoot i ≠ η.val := fun h ↦ hm (h ▸ η.property)
    simp [hne]
  · simp [hm, h1]

private theorem weightProj_mul_stdRepTensor_e {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (ν : nonnegSumFinset m r) :
    weightProj ν.val * stdRepTensor K hq m r (e (u : K) i) =
      if h : ν.val + simpleRoot i ∈ nonnegSumFinset m r then
        stdRepTensor K hq m r (e (u : K) i) *
          weightProj (⟨ν.val + simpleRoot i, h⟩ : nonnegSumFinset m r).val
      else 0 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    weightProj_stdRepTensor_e_single]
  by_cases hm : ν.val + simpleRoot i ∈ nonnegSumFinset m r <;>
    by_cases h1 : wordGlWeight w - simpleRoot i = ν.val
  · have heq : wordGlWeight w = ν.val + simpleRoot i := eq_add_of_sub_eq h1
    simp only [hm, ↓reduceDIte, ↓reduceIte, mul_apply_eq_comp, weightProj_single, heq,
      add_sub_cancel_right]
  · have hne : wordGlWeight w ≠ ν.val + simpleRoot i := fun h ↦
      h1 (by rw [h, add_sub_cancel_right])
    simp only [hm, h1, ↓reduceDIte, ↓reduceIte, mul_apply_eq_comp, weightProj_single, hne,
      map_zero]
  · exfalso; apply hm
    have heq : ν.val + simpleRoot i = wordGlWeight w := (eq_add_of_sub_eq h1).symm
    rw [heq]; exact wordGlWeight_mem_nonnegSumFinset w
  · simp [hm, h1]

private theorem stdRepTensor_ef_comm_same {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) :
    stdRepTensor K hq m r (f (u : K) i) * stdRepTensor K hq m r (e (u : K) i) -
      stdRepTensor K hq m r (e (u : K) i) * stdRepTensor K hq m r (f (u : K) i) =
      ∑ ν : nonnegSumFinset m r, ringQInt u (weightPairing ν.val i) • weightProj ν.val := by
  rw [← map_mul, ← map_mul, ← map_sub]
  have hcomm : f (u : K) i * e (u : K) i - e (u : K) i * f (u : K) i =
      ((u : K) - (u : K)⁻¹)⁻¹ • (kInv (u : K) i - k (u : K) i) := by
    calc f (u : K) i * e (u : K) i - e (u : K) i * f (u : K) i
        = -(e (u : K) i * f (u : K) i - f (u : K) i * e (u : K) i) := by abel
      _ = -(((u : K) - (u : K)⁻¹)⁻¹ • (k (u : K) i - kInv (u : K) i)) := by
          rw [e_mul_f_sub_f_mul_e]
      _ = ((u : K) - (u : K)⁻¹)⁻¹ • (kInv (u : K) i - k (u : K) i) := by
          rw [← smul_neg, neg_sub]
  rw [hcomm, map_smul, map_sub]
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.sum_apply, weightProj_single]
  rw [Finset.sum_eq_single ⟨wordGlWeight w, wordGlWeight_mem_nonnegSumFinset w⟩]
  · simp only [↓reduceIte, stdRepTensor_k_single, stdRepTensor_kInv_single, ← sub_smul, smul_smul]
    congr 1; rw [ringQInt_eq_inv_mul_zpow_sub hq]; congr 1
    have hprod_d : ∀ j : Fin m,
        (∏ s : Fin r, if w s = j then (u : K) else 1) =
          ((u ^ (wordGlWeight w j) : Kˣ) : K) := fun j ↦ by
      rw [← Finset.prod_filter, Finset.prod_const]; simp [wordGlWeight]
    have hprod_dInv : ∀ j : Fin m,
        (∏ s : Fin r, if w s = j then (u : K)⁻¹ else 1) =
          ((u ^ (-wordGlWeight w j) : Kˣ) : K) := fun j ↦ by
      rw [← Finset.prod_filter, Finset.prod_const]; simp [wordGlWeight]
    have hk_eq : (∏ s : Fin r, if (w s : ℕ) = i.val + 1 then (u : K)
        else if (w s : ℕ) = i.val then (u : K)⁻¹ else 1) =
        ((u ^ (-(weightPairing (wordGlWeight w) i)) : Kˣ) : K) := by
      have hsplit : ∀ s : Fin r,
          (if (w s : ℕ) = i.val + 1 then (u : K)
           else if (w s : ℕ) = i.val then (u : K)⁻¹ else 1) =
          (if w s = ⟨i.val + 1, by omega⟩ then (u : K) else 1) *
            (if w s = ⟨i.val, by omega⟩ then (u : K)⁻¹ else 1) := fun s ↦ by
        by_cases h1 : (w s : ℕ) = i.val + 1
        · have h2 : (w s : ℕ) ≠ i.val := by omega
          have h1' : w s = ⟨i.val + 1, by omega⟩ := Fin.ext h1; simp [h1']
        · by_cases h2 : (w s : ℕ) = i.val
          · have h2' : w s = ⟨i.val, by omega⟩ := Fin.ext h2; simp [h2']
          · have h1' : w s ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
            have h2' : w s ≠ ⟨i.val, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
            simp [h1, h2, h1', h2']
      simp_rw [hsplit, Finset.prod_mul_distrib, hprod_d, hprod_dInv, ← Units.val_mul, ← zpow_add]
      congr 2; simp only [weightPairing]; omega
    have hkInv_eq : (∏ s : Fin r, if (w s : ℕ) = i.val + 1 then (u : K)⁻¹
        else if (w s : ℕ) = i.val then (u : K) else 1) =
        ((u ^ (weightPairing (wordGlWeight w) i) : Kˣ) : K) := by
      have hsplit : ∀ s : Fin r,
          (if (w s : ℕ) = i.val + 1 then (u : K)⁻¹
           else if (w s : ℕ) = i.val then (u : K) else 1) =
          (if w s = ⟨i.val + 1, by omega⟩ then (u : K)⁻¹ else 1) *
            (if w s = ⟨i.val, by omega⟩ then (u : K) else 1) := fun s ↦ by
        by_cases h1 : (w s : ℕ) = i.val + 1
        · have h2 : (w s : ℕ) ≠ i.val := by omega
          have h1' : w s = ⟨i.val + 1, by omega⟩ := Fin.ext h1; simp [h1']
        · by_cases h2 : (w s : ℕ) = i.val
          · have h2' : w s = ⟨i.val, by omega⟩ := Fin.ext h2; simp [h2']
          · have h1' : w s ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
            have h2' : w s ≠ ⟨i.val, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
            simp [h1, h2, h1', h2']
      simp_rw [hsplit, Finset.prod_mul_distrib, hprod_d, hprod_dInv, ← Units.val_mul, ← zpow_add]
      congr 2; simp only [weightPairing]; omega
    rw [hk_eq, hkInv_eq]
  · intro η _ hη
    have hne : wordGlWeight w ≠ η.val := fun h ↦ hη (Subtype.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The tensor-space representation `DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] End_K(V^{⊗r})`. -/
def dotAlgTensorRep {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] Module.End K ((Fin r → Fin m) →₀ K) :=
  let S := nonnegSumFinset m r
  let Φ : FreeAlgebra K (DotAlgGen m S) →ₐ[K] Module.End K ((Fin r → Fin m) →₀ K) :=
    FreeAlgebra.lift K fun g ↦ match g with
      | .idemp ν => weightProj ν.val
      | .genE i => stdRepTensor K hq m r (f (u : K) i)
      | .genF i => stdRepTensor K hq m r (e (u : K) i)
  RingQuot.liftAlgHom K ⟨Φ, by
    intro a b hr
    cases hr with
    | idemp_mul ν ν' =>
      simpa only [map_mul, Φ, FreeAlgebra.lift_ι_apply, apply_ite Φ, map_zero] using
        weightProj_mul_weightProj (K := K) ν ν'
    | sum_idemp =>
      simpa only [map_sum, map_one, Φ, FreeAlgebra.lift_ι_apply] using weightProj_sum_eq_one m r
    | e_mul_idemp i ν =>
      simpa only [map_mul, Φ, FreeAlgebra.lift_ι_apply, apply_dite Φ, map_zero] using
        stdRepTensor_f_mul_weightProj hq i ν
    | idemp_mul_e i ν =>
      simpa only [map_mul, Φ, FreeAlgebra.lift_ι_apply, apply_dite Φ, map_zero] using
        weightProj_mul_stdRepTensor_f hq i ν
    | f_mul_idemp i ν =>
      simpa only [map_mul, Φ, FreeAlgebra.lift_ι_apply, apply_dite Φ, map_zero] using
        stdRepTensor_e_mul_weightProj hq i ν
    | idemp_mul_f i ν =>
      simpa only [map_mul, Φ, FreeAlgebra.lift_ι_apply, apply_dite Φ, map_zero] using
        weightProj_mul_stdRepTensor_e hq i ν
    | ef_comm_same i =>
      simpa only [map_sub, map_mul, map_sum, map_smul, Φ, FreeAlgebra.lift_ι_apply] using
        stdRepTensor_ef_comm_same hq i
    | ef_comm_ne hij =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, e_mul_f_of_ne hij.symm]
    | serre_e hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_smul]
      congr 1; have hs := f_serre (q := (u : K)) hadj
      simp only [← mul_assoc] at hs ⊢; rw [Units.val_inv_eq_inv_val]
      exact sub_eq_zero.mp (by rw [← hs]; abel)
    | serre_f hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_smul]
      congr 1; have hs := e_serre (q := (u : K)) hadj
      simp only [← mul_assoc] at hs ⊢; rw [Units.val_inv_eq_inv_val]
      exact sub_eq_zero.mp (by rw [← hs]; abel)
    | ee_comm hfar =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, commute_f (by omega)]
    | ff_comm hfar =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, commute_e (by omega)]⟩

@[simp] theorem dotAlgTensorRep_idemp {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (ν : nonnegSumFinset m r) :
    dotAlgTensorRep hq m r (idemp u ν) = weightProj ν.val := by
  simp [dotAlgTensorRep, idemp]

@[simp] theorem dotAlgTensorRep_genE {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (i : Fin (m - 1)) :
    dotAlgTensorRep hq m r (genE u i) = stdRepTensor K hq m r (f (u : K) i) := by
  simp [dotAlgTensorRep, genE]

@[simp] theorem dotAlgTensorRep_genF {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (i : Fin (m - 1)) :
    dotAlgTensorRep hq m r (genF u i) = stdRepTensor K hq m r (e (u : K) i) := by
  simp [dotAlgTensorRep, genF]

/-- `stdRepTensor` factors through `DotAlgRing K u (nonnegSumFinset m r)`. -/
theorem dotAlgTensorRep_comp_uqGlToDotAlgRing {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) (m r : ℕ) :
    (dotAlgTensorRep hq m r).comp (uqGlToDotAlgRing hq (nonnegSumFinset m r)) =
      stdRepTensor K hq m r := by
  apply QuantumGroup.UqGl.hom_ext
  · intro j
    simp only [AlgHom.comp_apply, uqGlToDotAlgRing, lift_d, map_sum, map_smul,
      dotAlgTensorRep_idemp]
    apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, weightProj_single, stdRepTensor_d_single]
    rw [Finset.sum_eq_single ⟨wordGlWeight w, wordGlWeight_mem_nonnegSumFinset w⟩]
    · simp only [↓reduceIte]
      congr 1
      rw [← Finset.prod_filter, Finset.prod_const]
      simp [wordGlWeight]
    · intro ν _ hν
      simp [show wordGlWeight w ≠ ν.val from fun h ↦ hν (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i; simp
  · intro i; simp

/-- Every element in the image of `dotAlgTensorRep` commutes with the Jimbo Hecke action. -/
theorem dotAlgTensorRep_mem_centralizer {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) (a : DotAlgRing K u (nonnegSumFinset m r)) :
    dotAlgTensorRep (sub_inv_ne_zero_of_transcendental hq) m r a ∈
      Subalgebra.centralizer K
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r))) := by
  have hsub := sub_inv_ne_zero_of_transcendental hq
  have hcent := centralizer_jimbo_eq_range_stdRepTensor hq m r
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K (DotAlgRel (R := K) u (nonnegSumFinset m r)) a
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | grade1 g =>
    cases g with
    | idemp ν =>
      -- Fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to DotAlgRing.idemp
      change dotAlgTensorRep hsub m r (idemp u ν) ∈ _
      rw [dotAlgTensorRep_idemp, Subalgebra.mem_centralizer_iff]
      rintro _ ⟨h, rfl⟩
      obtain ⟨z, rfl⟩ := TauCeti.TypeAHeckeAlgebra.mkAlgHom_surjective (R := K) (q := u) (n := r) h
      have hcomm : Commute (weightProj (K := K) (r := r) ν.val)
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u
            (TauCeti.TypeAHeckeAlgebra.mkAlgHom K u r z)) := by
        induction z using FreeAlgebra.induction with
        | grade0 c =>
          rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes c _).symm
        | grade1 i =>
          rw [TauCeti.TypeAHeckeAlgebra.mkAlgHom_ι, TauCeti.TypeAHeckeAlgebra.jimbo_T]
          rw [Commute, SemiconjBy]
          apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
            weightProj_single, TauCeti.KnotTheory.jimboGenerator_single_one]
          by_cases h1 : w (TauCeti.BraidGroup.strand i) = w (TauCeti.BraidGroup.strandSucc i)
          · by_cases hwt : wordGlWeight w = ν.val <;>
              simp [h1, hwt, weightProj_single_coeff]
          · by_cases h2 : w (TauCeti.BraidGroup.strand i) < w (TauCeti.BraidGroup.strandSucc i)
            · by_cases hwt : wordGlWeight w = ν.val <;>
                simp [h1, h2, hwt, weightProj_single_coeff, wordGlWeight_comp_swap]
            · by_cases hwt : wordGlWeight w = ν.val <;>
                simp [h1, h2, hwt, map_add, map_sub, weightProj_single_coeff,
                  wordGlWeight_comp_swap]
        | add x y hx hy => rw [map_add, map_add]; exact hx.add_right hy
        | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy
      exact hcomm.eq.symm
    | genE i =>
      -- Fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to DotAlgRing.genE
      change dotAlgTensorRep hsub m r (genE u i) ∈ _
      rw [dotAlgTensorRep_genE, hcent]
      exact ⟨f (u : K) i, rfl⟩
    | genF i =>
      -- Fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to DotAlgRing.genF
      change dotAlgTensorRep hsub m r (genF u i) ∈ _
      rw [dotAlgTensorRep_genF, hcent]
      exact ⟨e (u : K) i, rfl⟩
  | add x y hx hy => rw [map_add, map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx hy => rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ hx hy

/-- Corestriction of `dotAlgTensorRep` to the centralizer of the Jimbo Hecke action. -/
def dotAlgTensorRepToCent {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) →ₐ[K]
      Subalgebra.centralizer K (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r))) :=
  (dotAlgTensorRep (sub_inv_ne_zero_of_transcendental hq) m r).codRestrict _
    (dotAlgTensorRep_mem_centralizer hq m r)

theorem dotAlgTensorRepToCent_surjective {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Function.Surjective (dotAlgTensorRepToCent hq m r) := by
  intro ⟨T, hT⟩
  rw [centralizer_jimbo_eq_range_stdRepTensor hq m r] at hT
  rcases hT with ⟨x, rfl⟩
  refine ⟨uqGlToDotAlgRing (sub_inv_ne_zero_of_transcendental hq) (nonnegSumFinset m r) x, ?_⟩
  apply Subtype.ext
  exact congrArg (fun φ : QuantumGroup.UqGl K (u : K) m →ₐ[K] _ ↦ φ x)
    (dotAlgTensorRep_comp_uqGlToDotAlgRing (sub_inv_ne_zero_of_transcendental hq) m r)

/-- **Squeeze 1**: over any characteristic-zero field `K` with `u : Kˣ` transcendental over `ℚ`,
`dotAlgTensorRepToCent hq m r` is a $K$-algebra isomorphism
`DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K] centralizer K (range (jimbo (Fin m) u))`. -/
def dotAlgTensorRepToCentEquiv {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K]
      Subalgebra.centralizer K
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r))) := by
  have _ : FiniteDimensional K (DotAlgRing K u (nonnegSumFinset m r)) :=
    moduleFinite K u (nonnegSumFinset m r)
  have hsurj := dotAlgTensorRepToCent_surjective hq m r
  have hle1 : Module.finrank K
      (Subalgebra.centralizer K (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) ≤
      Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := (dotAlgTensorRepToCent hq m r).toLinearMap) hsurj
  have hle2 : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) ≤
      Module.finrank ℂ (DotAlgRing ℂ (1 : ℂˣ) (nonnegSumFinset m r)) :=
    finrank_dotAlgRing_le_classical hq (nonnegSumFinset m r)
  have hdom_eq : domNonnegSumFinset m r = (nonnegSumFinset m r).filter IsDominant := by
    ext ν; simp only [mem_domNonnegSumFinset, Finset.mem_filter, mem_nonnegSumFinset]; tauto
  have hle3 : Module.finrank ℂ (DotAlgRing ℂ (1 : ℂˣ) (nonnegSumFinset m r)) ≤
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
    rw [hdom_eq]
    exact finrank_dotAlgRing_complex_le (fun _ hν ↦ (mem_nonnegSumFinset.mp hν).right)
  have hle4 : ∑ μ ∈ domNonnegSumFinset m r,
      (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 ≤
      Module.finrank ℂ
        (Subalgebra.centralizer ℂ
          (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) (1 : ℂˣ) (n := r)))) :=
    sum_sq_finrank_glIrreducible_le_centralizer_jimbo m r
  have heq5 : Module.finrank ℂ
      (Subalgebra.centralizer ℂ
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) (1 : ℂˣ) (n := r)))) =
      Module.finrank K
        (Subalgebra.centralizer K
          (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) := by
    rw [finrank_centralizer_jimbo ℂ (1 : ℂˣ) m r, finrank_centralizer_jimbo K u m r]
  have hfin_eq : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) =
      Module.finrank K
        (Subalgebra.centralizer K
          (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) :=
    le_antisymm (hle2.trans (hle3.trans (hle4.trans (le_of_eq heq5)))) hle1
  have hinj : Function.Injective (dotAlgTensorRepToCent hq m r) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (dotAlgTensorRepToCent hq m r).toLinearMap) hfin_eq).mpr hsurj
  exact AlgEquiv.ofBijective (dotAlgTensorRepToCent hq m r) ⟨hinj, hsurj⟩

/-- Exact dimension formula for `DotAlgRing K u (nonnegSumFinset m r)`. -/
theorem finrank_dotAlgRing_nonnegSumFinset {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) =
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
  have hdom_eq : domNonnegSumFinset m r = (nonnegSumFinset m r).filter IsDominant := by
    ext ν; simp only [mem_domNonnegSumFinset, Finset.mem_filter, mem_nonnegSumFinset]; tauto
  have hle1 : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) ≤
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
    rw [hdom_eq]
    exact (finrank_dotAlgRing_le_classical hq _).trans
      (finrank_dotAlgRing_complex_le (fun _ hν ↦ (mem_nonnegSumFinset.mp hν).right))
  have hle2 : ∑ μ ∈ domNonnegSumFinset m r,
      (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 ≤
      Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) := by
    calc ∑ μ ∈ domNonnegSumFinset m r,
            (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2
        ≤ Module.finrank ℂ (Subalgebra.centralizer ℂ
            (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) (1 : ℂˣ) (n := r)))) :=
          sum_sq_finrank_glIrreducible_le_centralizer_jimbo m r
      _ = Module.finrank K (Subalgebra.centralizer K
            (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) := by
          rw [finrank_centralizer_jimbo ℂ (1 : ℂˣ) m r, finrank_centralizer_jimbo K u m r]
      _ = Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) :=
          (dotAlgTensorRepToCentEquiv hq m r).toLinearEquiv.finrank_eq.symm
  exact le_antisymm hle1 hle2

end TensorRealization

end Papers.arxiv_1210_6437
