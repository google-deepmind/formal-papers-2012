/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.ClassicalDotAlg
public import Papers.arxiv_1210_6437.ClassicalTensorSpace
public import PaperLib.Algebra.QuantumGroup.UqGl.LeviSubalgebra
public import PaperLib.RepresentationTheory.HeckeAlgebra.GenericSemisimplicity

import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tensor-Space Realization of `DotAlgRing`

Builds the tensor-space realization used in the proof of Doty's theorem (Lemma 4.4.2 of
Cautis–Kamnitzer–Morrison, `arXiv:1210.6437v4`):

1. `uqGlToDotAlgRing`: algebra homomorphism `UqGl K u m →ₐ[K] DotAlgRing K u S` (swapping `e`/`f`
   to match `QuantumGroup.UqGl`'s positive-root convention).
2. `dotAlgTensorRep`: representation `DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] End_K(V^{⊗r})`
   factoring `QuantumGroup.UqGl.stdRepTensor` and commuting with `jimbo (Fin m) u`.
3. Quantum Schur–Weyl duality (`dotAlgTensorRepToCentEquiv`,
   `finrank_dotAlgRing_nonnegSumFinset`): over any characteristic-zero field `K` with `u : Kˣ`
   transcendental over `ℚ`,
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

private theorem sum_smul_idemp_mul_weightIdemp {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (c : GlWeight m → K) (ν : GlWeight m) :
    (∑ η : S, c η.val • idemp (R := K) u η) * weightIdemp u ν = c ν • weightIdemp u ν := by
  by_cases hν : ν ∈ S
  · rw [weightIdemp_of_mem hν, Finset.sum_mul, Finset.sum_eq_single ⟨ν, hν⟩]
    · rw [smul_mul_assoc, idemp_mul, ite_eq_left rfl]
    · intro η _ hη; rw [smul_mul_assoc, idemp_mul, ite_eq_right hη, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [weightIdemp_of_notMem hν, mul_zero, smul_zero]

/-- A diagonal element $D = \sum_\nu c(\nu) \mathbf{1}_\nu$ commutes, up to the scalar `s`, with
an element `x` that shifts weights by `β`, provided $c(\nu + \beta) = s \, c(\nu)$. -/
private theorem sum_smul_idemp_mul_eq_smul_mul {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (c : GlWeight m → K) (x : DotAlgRing K u S) (β : GlWeight m) (s : K)
    (hx : ∀ ν, x * weightIdemp u ν = weightIdemp u (ν + β) * x) (hc : ∀ ν, c (ν + β) = s * c ν) :
    (∑ ν : S, c ν.val • idemp u ν) * x = s • (x * ∑ ν : S, c ν.val • idemp u ν) := by
  calc (∑ ν : S, c ν.val • idemp u ν) * x
      = ∑ ν ∈ S, (∑ η : S, c η.val • idemp u η) * x * weightIdemp u ν := by
        rw [← Finset.mul_sum, sum_weightIdemp, mul_one]
    _ = ∑ ν ∈ S, (s * c ν) • (x * weightIdemp u ν) := Finset.sum_congr rfl fun ν _ ↦ by
        rw [mul_assoc, hx, ← mul_assoc, sum_smul_idemp_mul_weightIdemp, hc, smul_mul_assoc]
    _ = _ := by
        rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun ν _ ↦ by rw [weightIdemp_coe, mul_smul_comm, smul_smul]

private theorem uqGlToDotAlgRing_hde {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    (S : Finset (GlWeight m)) (j : Fin m) (i : Fin (m - 1)) :
    (∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν) * genF u i =
      cartanScale (u : K) j i •
        (genF u i * ∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν) := by
  refine sum_smul_idemp_mul_eq_smul_mul (fun ν ↦ ((u ^ (ν j) : Kˣ) : K)) _ (-simpleRoot i) _
    (fun ν ↦ by rw [← sub_eq_add_neg, genF_mul_weightIdemp]) fun ν ↦ ?_
  simp only [Pi.add_apply, Pi.neg_apply, simpleRoot, cartanScale_def, zpow_add, Units.val_mul]
  split_ifs <;> first | omega | simp [mul_comm]

private theorem uqGlToDotAlgRing_hdf {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    (S : Finset (GlWeight m)) (j : Fin m) (i : Fin (m - 1)) :
    (∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν) * genE u i =
      cartanScaleInv (u : K) j i •
        (genE u i * ∑ ν : S, ((u ^ (ν.val j) : Kˣ) : K) • idemp u ν) := by
  refine sum_smul_idemp_mul_eq_smul_mul (fun ν ↦ ((u ^ (ν j) : Kˣ) : K)) _ (simpleRoot i) _
    (genE_mul_weightIdemp i) fun ν ↦ ?_
  simp only [Pi.add_apply, simpleRoot, cartanScaleInv_def, zpow_add, Units.val_mul]
  split_ifs <;> first | omega | simp [mul_comm]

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

/-- `uqGlToDotAlgRing` sends the generator `e i` of `UqGl` to $F_i$. -/
@[simp] theorem uqGlToDotAlgRing_e {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} (S : Finset (GlWeight m)) (i : Fin (m - 1)) :
    uqGlToDotAlgRing hq S (e (u : K) i) = genF u i := lift_e i

/-- `uqGlToDotAlgRing` sends the generator `f i` of `UqGl` to $E_i$. -/
@[simp] theorem uqGlToDotAlgRing_f {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} (S : Finset (GlWeight m)) (i : Fin (m - 1)) :
    uqGlToDotAlgRing hq S (f (u : K) i) = genE u i := lift_f i

/-- The $\mathfrak{gl}_m$-weight of a word `w : Fin r → Fin m`, counting occurrences of each
letter. -/
def wordGlWeight {m r : ℕ} (w : Fin r → Fin m) : GlWeight m :=
  fun j ↦ ((Finset.univ.filter fun s : Fin r ↦ w s = j).card : ℤ)

/-- The weight of a word of length $r$ lies in $\Lambda(m, r)$. -/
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

/-- Changing one letter of a word from `src` to `dst` moves one unit of weight from `src` to
`dst`. -/
private theorem wordGlWeight_update {m r : ℕ} (w : Fin r → Fin m) (s : Fin r) (src dst : Fin m)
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

/-- Transposing two letters of a word does not change its weight. -/
private theorem wordGlWeight_comp_swap {m r : ℕ} (w : Fin r → Fin m) (j k : Fin r) :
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
    rwa [Equiv.swap_apply_self]

/-- Weight-space projector onto words of weight `ν` in `((Fin r → Fin m) →₀ K)`. -/
def weightProj {K : Type u} [Field K] {m r : ℕ} (ν : GlWeight m) :
    Module.End K ((Fin r → Fin m) →₀ K) :=
  Finsupp.lsum K fun w ↦ LinearMap.toSpanSingleton K _ <|
    if wordGlWeight w = ν then Finsupp.single w 1 else 0

/-- `weightProj ν` fixes basis words of weight $\nu$ and kills the others. -/
@[simp] theorem weightProj_single_coeff {K : Type u} [Field K] {m r : ℕ} (ν : GlWeight m)
    (w : Fin r → Fin m) (c : K) :
    weightProj (K := K) ν (Finsupp.single w c) =
      if wordGlWeight w = ν then Finsupp.single w c else 0 := by
  simp only [weightProj, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs <;> simp

/-- `weightProj ν` fixes basis words of weight $\nu$ and kills the others. -/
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

/-- `weightProj η` is the identity on vectors supported on words of weight $\nu = \eta$ and
zero on vectors supported on words of weight $\nu \ne \eta$. -/
private theorem weightProj_eq_ite_of_support {K : Type u} [Field K] {m r : ℕ} {ν : GlWeight m}
    {x : (Fin r → Fin m) →₀ K} (hx : ∀ w ∈ x.support, wordGlWeight w = ν) (η : GlWeight m) :
    weightProj (K := K) η x = if ν = η then x else 0 := by
  have h : weightProj (K := K) η x =
      ∑ w ∈ x.support, weightProj (K := K) η (Finsupp.single w (x w)) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    rw [Finsupp.sum, map_sum]
  rw [h, Finset.sum_congr rfl fun w hw ↦ by rw [weightProj_single_coeff, hx w hw]]
  split_ifs
  · exact Finsupp.sum_single x
  · exact Finset.sum_const_zero

/-- A sum of multiples of basis words of weight $\nu$ is supported on words of weight $\nu$. -/
private theorem wordGlWeight_of_mem_support_sum_ite {K : Type u} [Field K] {m r : ℕ}
    {ι : Type*} [Fintype ι] {P : ι → Prop} [DecidablePred P] (c : ι → K)
    (v : ι → Fin r → Fin m) {ν : GlWeight m} (hv : ∀ s, P s → wordGlWeight (v s) = ν) :
    ∀ w ∈ (∑ s, if P s then c s • Finsupp.single (v s) (1 : K) else 0).support,
      wordGlWeight w = ν := by
  intro w hw
  obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
  by_cases hP : P s
  · simp only [hP, ↓reduceIte] at hs
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hs))
    exact hv s hP
  · simp [hP] at hs

private theorem weightProj_stdRepTensor_f_single {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (w : Fin r → Fin m)
    (η : GlWeight m) :
    weightProj (K := K) η (stdRepTensor K hq m r (f (u : K) i) (Finsupp.single w 1)) =
      if wordGlWeight w + simpleRoot i = η then
        stdRepTensor K hq m r (f (u : K) i) (Finsupp.single w 1)
      else 0 := by
  rw [stdRepTensor_f_single]
  refine weightProj_eq_ite_of_support
    (wordGlWeight_of_mem_support_sum_ite _ _ fun s hs ↦ ?_) η
  rw [wordGlWeight_update w s ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ hs
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  funext j; simp only [Pi.add_apply, simpleRoot, Fin.ext_iff]

private theorem weightProj_stdRepTensor_e_single {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (w : Fin r → Fin m)
    (η : GlWeight m) :
    weightProj (K := K) η (stdRepTensor K hq m r (e (u : K) i) (Finsupp.single w 1)) =
      if wordGlWeight w - simpleRoot i = η then
        stdRepTensor K hq m r (e (u : K) i) (Finsupp.single w 1)
      else 0 := by
  rw [stdRepTensor_e_single]
  refine weightProj_eq_ite_of_support
    (wordGlWeight_of_mem_support_sum_ite _ _ fun s hs ↦ ?_) η
  rw [wordGlWeight_update w s ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ hs
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  funext j; simp only [Pi.sub_apply, simpleRoot, Fin.ext_iff]
  by_cases h1 : j.val = i.val + 1
  · simp [h1]
  · by_cases h2 : j.val = i.val
    · simp [h2, sub_eq_add_neg]
    · simp [h1, h2]

private theorem weightProj_mul_weightProj {K : Type u} [Field K] {m r : ℕ} (ν ν' : GlWeight m) :
    weightProj (K := K) (r := r) ν * weightProj ν' = if ν = ν' then weightProj ν else 0 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, weightProj_single]
  by_cases h1 : wordGlWeight w = ν' <;> by_cases h2 : ν = ν'
  · subst h2; simp [h1]
  · simp [h1, h2, Ne.symm h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

private theorem weightProj_eq_zero_of_notMem {K : Type u} [Field K] {m r : ℕ} {ν : GlWeight m}
    (h : ν ∉ nonnegSumFinset m r) : weightProj (K := K) (r := r) ν = 0 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  have hne : wordGlWeight w ≠ ν := fun h' ↦ h (h' ▸ wordGlWeight_mem_nonnegSumFinset w)
  simp [hne]

/-- $F_i$ on tensor space shifts the weight-$\nu$ projector to the weight-$(\nu + \alpha_i)$
projector (with the generators of `UqGl` named so that `f` raises weights of words). -/
private theorem stdRepTensor_f_mul_weightProj {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (ν : GlWeight m) :
    stdRepTensor K hq m r (f (u : K) i) * weightProj ν =
      weightProj (ν + simpleRoot i) * stdRepTensor K hq m r (f (u : K) i) := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, weightProj_single,
    weightProj_stdRepTensor_f_single, add_left_inj]
  split_ifs <;> simp

private theorem stdRepTensor_e_mul_weightProj {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m r : ℕ} (i : Fin (m - 1)) (ν : GlWeight m) :
    stdRepTensor K hq m r (e (u : K) i) * weightProj ν =
      weightProj (ν - simpleRoot i) * stdRepTensor K hq m r (e (u : K) i) := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, weightProj_single,
    weightProj_stdRepTensor_e_single, sub_left_inj]
  split_ifs <;> simp

private theorem prod_ite_letter {K : Type u} [Field K] {m r : ℕ} (w : Fin r → Fin m)
    (i : Fin (m - 1)) (x y : K) :
    (∏ s : Fin r, if (w s : ℕ) = i.val + 1 then x else if (w s : ℕ) = i.val then y else 1) =
      x ^ (Finset.univ.filter fun s ↦ w s = ⟨i.val + 1, by omega⟩).card *
        y ^ (Finset.univ.filter fun s ↦ w s = ⟨i.val, by omega⟩).card := by
  rw [← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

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
    have hk_eq : (∏ s : Fin r, if (w s : ℕ) = i.val + 1 then (u : K)
        else if (w s : ℕ) = i.val then (u : K)⁻¹ else 1) =
        ((u ^ (-(weightPairing (wordGlWeight w) i)) : Kˣ) : K) := by
      rw [prod_ite_letter]
      simp [weightPairing, wordGlWeight, zpow_sub]
    have hkInv_eq : (∏ s : Fin r, if (w s : ℕ) = i.val + 1 then (u : K)⁻¹
        else if (w s : ℕ) = i.val then (u : K) else 1) =
        ((u ^ (weightPairing (wordGlWeight w) i) : Kˣ) : K) := by
      rw [prod_ite_letter, mul_comm]
      simp [weightPairing, wordGlWeight, zpow_sub]
    rw [hk_eq, hkInv_eq]
  · intro η _ hη
    have hne : wordGlWeight w ≠ η.val := fun h ↦ hη (Subtype.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The tensor-space representation `DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] End_K(V^{⊗r})`. -/
def dotAlgTensorRep {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] Module.End K ((Fin r → Fin m) →₀ K) :=
  liftWeight (fun ν ↦ weightProj ν) (fun i ↦ stdRepTensor K hq m r (f (u : K) i))
    (fun i ↦ stdRepTensor K hq m r (e (u : K) i))
    (fun _ h ↦ weightProj_eq_zero_of_notMem h)
    weightProj_mul_weightProj
    (by rw [← Finset.sum_coe_sort]; exact weightProj_sum_eq_one m r)
    (stdRepTensor_f_mul_weightProj hq) (stdRepTensor_e_mul_weightProj hq)
    (fun i ↦ by rw [← Finset.sum_coe_sort]; exact stdRepTensor_ef_comm_same hq i)
    (fun hij ↦ by rw [← map_mul, ← map_mul, e_mul_f_of_ne hij.symm])
    (fun hadj ↦ by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_smul]
      congr 1; have hs := f_serre (q := (u : K)) hadj
      simp only [← mul_assoc] at hs ⊢; rw [Units.val_inv_eq_inv_val]
      exact sub_eq_zero.mp (by rw [← hs]; abel))
    (fun hadj ↦ by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_smul]
      congr 1; have hs := e_serre (q := (u : K)) hadj
      simp only [← mul_assoc] at hs ⊢; rw [Units.val_inv_eq_inv_val]
      exact sub_eq_zero.mp (by rw [← hs]; abel))
    (fun hfar ↦ by rw [← map_mul, ← map_mul, commute_f (by omega)])
    (fun hfar ↦ by rw [← map_mul, ← map_mul, commute_e (by omega)])

/-- On tensor space $\mathbf{1}_\nu$ acts as the projector onto words of weight $\nu$. -/
@[simp] theorem dotAlgTensorRep_idemp {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (ν : nonnegSumFinset m r) :
    dotAlgTensorRep hq m r (idemp u ν) = weightProj ν.val := by
  rw [dotAlgTensorRep, liftWeight_idemp]

/-- On tensor space $E_i$ acts as the generator `f i` of `UqGl`. -/
@[simp] theorem dotAlgTensorRep_genE {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (i : Fin (m - 1)) :
    dotAlgTensorRep hq m r (genE u i) = stdRepTensor K hq m r (f (u : K) i) := by
  rw [dotAlgTensorRep, liftWeight_genE]

/-- On tensor space $F_i$ acts as the generator `e i` of `UqGl`. -/
@[simp] theorem dotAlgTensorRep_genF {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (i : Fin (m - 1)) :
    dotAlgTensorRep hq m r (genF u i) = stdRepTensor K hq m r (e (u : K) i) := by
  rw [dotAlgTensorRep, liftWeight_genF]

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
  induction a using DotAlgRing.induction_on with
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | idemp ν =>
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
    rw [dotAlgTensorRep_genE, hcent]
    exact ⟨f (u : K) i, rfl⟩
  | genF i =>
    rw [dotAlgTensorRep_genF, hcent]
    exact ⟨e (u : K) i, rfl⟩
  | add x y hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

/-- Corestriction of `dotAlgTensorRep` to the centralizer of the Jimbo Hecke action. -/
def dotAlgTensorRepToCent {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) →ₐ[K]
      Subalgebra.centralizer K (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r))) :=
  (dotAlgTensorRep (sub_inv_ne_zero_of_transcendental hq) m r).codRestrict _
    (dotAlgTensorRep_mem_centralizer hq m r)

/-- `dotAlgTensorRep` maps onto the centralizer of the Hecke algebra action. -/
private theorem dotAlgTensorRepToCent_surjective {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Function.Surjective (dotAlgTensorRepToCent hq m r) := by
  intro ⟨T, hT⟩
  rw [centralizer_jimbo_eq_range_stdRepTensor hq m r] at hT
  rcases hT with ⟨x, rfl⟩
  refine ⟨uqGlToDotAlgRing (sub_inv_ne_zero_of_transcendental hq) (nonnegSumFinset m r) x, ?_⟩
  apply Subtype.ext
  exact congrArg (fun φ : QuantumGroup.UqGl K (u : K) m →ₐ[K] _ ↦ φ x)
    (dotAlgTensorRep_comp_uqGlToDotAlgRing (sub_inv_ne_zero_of_transcendental hq) m r)

/-- The classical upper bound, transported to a field `K` with `u` transcendental:
$\dim_K \dot{\mathcal{A}}_K(u, \Lambda(m, r)) \le \sum_\mu (\dim_{\mathbb{C}} L(\mu))^2$. -/
private theorem finrank_dotAlgRing_nonnegSumFinset_le {K : Type u} [Field K] [CharZero K]
    {u : Kˣ} (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) ≤
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
  have hdom_eq : domNonnegSumFinset m r = (nonnegSumFinset m r).filter IsDominant := by
    ext ν; simp only [mem_domNonnegSumFinset, Finset.mem_filter, mem_nonnegSumFinset]; tauto
  rw [hdom_eq]
  exact (finrank_dotAlgRing_le_classical hq _).trans
    (finrank_dotAlgRing_complex_le fun _ hν ↦ (mem_nonnegSumFinset.mp hν).right)

/-- The classical lower bound, transported to any field: the centralizer of the Hecke algebra
on tensor space has dimension at least $\sum_\mu (\dim_{\mathbb{C}} L(\mu))^2$, because its
dimension does not depend on the field or on the parameter. -/
private theorem sum_sq_finrank_glIrreducible_le_centralizer {K : Type u} [Field K] (u : Kˣ)
    (m r : ℕ) :
    ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 ≤
      Module.finrank K (Subalgebra.centralizer K
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) := by
  rw [finrank_centralizer_jimbo K u m r, ← finrank_centralizer_jimbo ℂ (1 : ℂˣ) m r]
  exact sum_sq_finrank_glIrreducible_le_centralizer_jimbo m r

/-- The tensor space representation `dotAlgTensorRepToCent hq m r` is bijective onto the
centralizer of the Hecke algebra action: it is surjective, and the classical bounds show that the
source is no larger than the target. -/
private theorem dotAlgTensorRepToCent_bijective {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Function.Bijective (dotAlgTensorRepToCent hq m r) := by
  have _ : FiniteDimensional K (DotAlgRing K u (nonnegSumFinset m r)) :=
    moduleFinite K u (nonnegSumFinset m r)
  have hsurj := dotAlgTensorRepToCent_surjective hq m r
  have hfin_eq : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) =
      Module.finrank K (Subalgebra.centralizer K
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) :=
    le_antisymm ((finrank_dotAlgRing_nonnegSumFinset_le hq m r).trans
        (sum_sq_finrank_glIrreducible_le_centralizer u m r))
      (LinearMap.finrank_le_finrank_of_surjective
        (f := (dotAlgTensorRepToCent hq m r).toLinearMap) hsurj)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (dotAlgTensorRepToCent hq m r).toLinearMap) hfin_eq).mpr hsurj, hsurj⟩

/-- Over any characteristic-zero field `K` with `u : Kˣ` transcendental over `ℚ`,
`dotAlgTensorRepToCent hq m r` is a $K$-algebra isomorphism
`DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K] centralizer K (range (jimbo (Fin m) u))`. -/
def dotAlgTensorRepToCentEquiv {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K]
      Subalgebra.centralizer K
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r))) :=
  AlgEquiv.ofBijective (dotAlgTensorRepToCent hq m r) (dotAlgTensorRepToCent_bijective hq m r)

/-- Exact dimension formula for `DotAlgRing K u (nonnegSumFinset m r)`. -/
theorem finrank_dotAlgRing_nonnegSumFinset {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) =
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 :=
  le_antisymm (finrank_dotAlgRing_nonnegSumFinset_le hq m r)
    ((sum_sq_finrank_glIrreducible_le_centralizer u m r).trans_eq
      (dotAlgTensorRepToCentEquiv hq m r).toLinearEquiv.finrank_eq.symm)

end TensorRealization

end Papers.arxiv_1210_6437
