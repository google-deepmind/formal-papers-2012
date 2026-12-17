/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgRing

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Functoriality of `DotAlgRing` in the Weight Set

Maps between the finite-weight idempotented algebras `DotAlgRing R u S`
($\dot{\mathcal{A}}_R(\mathfrak{gl}_m)/I_S$ of §4.4 of Cautis–Kamnitzer–Morrison,
`arXiv:1210.6437v4`) for varying weight sets $S$:

1. `shiftWeight c`: translation of weights by $c \cdot (1, \dots, 1)$.
2. `DotAlgRing.restrictFinset`: for $S' \subseteq S$ the quotient map
   $\dot{\mathcal{A}}/I_S \to \dot{\mathcal{A}}/I_{S'}$ killing $\mathbf{1}_\nu$ for
   $\nu \in S \setminus S'$, with its universal property `DotAlgRing.restrictFinsetLift`.
3. `DotAlgRing.shiftEquiv`: translating all weights by a multiple of $(1, \dots, 1)$ is an
   isomorphism.
-/

public noncomputable section

open scoped BigOperators
open Finset

namespace Papers.arxiv_1210_6437

universe u

/-! ### Constant shifts of weights -/

section ShiftWeight

/-- Constant coordinate shift `shiftWeight c ν j = ν j + c` on `GlWeight m`. -/
def shiftWeight {m : ℕ} (c : ℤ) (ν : GlWeight m) : GlWeight m := fun j ↦ ν j + c

/-- `shiftWeight c` adds `c` to every coordinate. -/
@[simp] theorem shiftWeight_apply {m : ℕ} (c : ℤ) (ν : GlWeight m) (j : Fin m) :
    shiftWeight c ν j = ν j + c := by rfl

/-- Shifting by `c` and then by `-c` is the identity. -/
@[simp] theorem shiftWeight_neg_shiftWeight {m : ℕ} (c : ℤ) (ν : GlWeight m) :
    shiftWeight (-c) (shiftWeight c ν) = ν := by
  funext j; simp

/-- Shifting by `-c` and then by `c` is the identity. -/
@[simp] theorem shiftWeight_shiftWeight_neg {m : ℕ} (c : ℤ) (ν : GlWeight m) :
    shiftWeight c (shiftWeight (-c) ν) = ν := by
  funext j; simp

/-- Constant shifts are injective. -/
theorem shiftWeight_injective {m : ℕ} (c : ℤ) : Function.Injective (shiftWeight (m := m) c) :=
  Function.LeftInverse.injective (shiftWeight_neg_shiftWeight c)

/-- Constant shifts commute with adding a simple root. -/
theorem shiftWeight_add_simpleRoot {m : ℕ} (c : ℤ) (ν : GlWeight m) (i : Fin (m - 1)) :
    shiftWeight c (ν + simpleRoot i) = shiftWeight c ν + simpleRoot i := by
  funext j; simp only [shiftWeight, Pi.add_apply]; omega

/-- Constant shifts commute with subtracting a simple root. -/
theorem shiftWeight_sub_simpleRoot {m : ℕ} (c : ℤ) (ν : GlWeight m) (i : Fin (m - 1)) :
    shiftWeight c (ν - simpleRoot i) = shiftWeight c ν - simpleRoot i := by
  funext j; simp only [shiftWeight, Pi.sub_apply]; omega

/-- Constant shifts do not change the pairings $\langle \nu, \alpha_i^\vee \rangle$. -/
@[simp] theorem weightPairing_shiftWeight {m : ℕ} (c : ℤ) (ν : GlWeight m) (i : Fin (m - 1)) :
    weightPairing (shiftWeight c ν) i = weightPairing ν i := by
  simp only [weightPairing, shiftWeight]; omega

/-- Constant shifts preserve dominance of a weight. -/
theorem isDominant_shiftWeight {m : ℕ} (c : ℤ) (ν : GlWeight m) :
    IsDominant (shiftWeight c ν) ↔ IsDominant ν := by
  simp only [IsDominant, shiftWeight]; constructor <;> intro h i <;> have := h i <;> omega

private theorem dominates_shiftWeight_of_dominates {m : ℕ} (c : ℤ) {lam ν : GlWeight m}
    (h : Dominates lam ν) : Dominates (shiftWeight c lam) (shiftWeight c ν) := by
  obtain ⟨σ, hdom, k, hk⟩ := h
  refine ⟨σ, fun i ↦ ?_, k, ?_⟩
  · have h := hdom i; simp only [Function.comp_apply, shiftWeight] at h ⊢; omega
  · funext j; have h := congrFun hk j
    simp only [shiftWeight, Pi.add_apply, Function.comp_apply] at h ⊢; omega

/-- Constant shifts preserve the relation `Dominates`. -/
theorem dominates_shiftWeight {m : ℕ} (c : ℤ) (lam ν : GlWeight m) :
    Dominates (shiftWeight c lam) (shiftWeight c ν) ↔ Dominates lam ν :=
  ⟨fun h ↦ by simpa using dominates_shiftWeight_of_dominates (-c) h,
    dominates_shiftWeight_of_dominates c⟩

/-- A shifted weight lies in the shifted dominated set exactly when the original weight lies in
the original one. -/
theorem shiftWeight_mem_dominatedFinset {m : ℕ} (c : ℤ) (lam ν : GlWeight m) :
    shiftWeight c ν ∈ dominatedFinset (shiftWeight c lam) ↔ ν ∈ dominatedFinset lam := by
  rw [mem_dominatedFinset, mem_dominatedFinset, dominates_shiftWeight]

end ShiftWeight

namespace DotAlgRing

variable {R : Type u} [CommRing R] {u : Rˣ} {m : ℕ} {S S' : Finset (GlWeight m)}


/-! ### Restriction to a subset of weights -/

section Restrict

/-- The quotient map `DotAlgRing R u S →ₐ[R] DotAlgRing R u S'` for `S' ⊆ S`, fixing $E_i$, $F_i$
and $\mathbf{1}_\nu$ for $\nu \in S'$, and killing $\mathbf{1}_\nu$ for $\nu \in S \setminus S'$. -/
def restrictFinset (u : Rˣ) (hSub : S' ⊆ S) : DotAlgRing R u S →ₐ[R] DotAlgRing R u S' :=
  liftWeight (weightIdemp u) (genE u) (genF u)
    (fun _ hν ↦ weightIdemp_of_notMem fun h ↦ hν (hSub h))
    weightIdemp_mul_weightIdemp
    (by rw [← Finset.sum_subset hSub fun ν _ h ↦ weightIdemp_of_notMem h, sum_weightIdemp])
    genE_mul_weightIdemp genF_mul_weightIdemp
    (fun i ↦ by
      rw [genE_mul_genF_sub]
      exact Finset.sum_subset hSub fun ν _ h ↦ by rw [weightIdemp_of_notMem h, smul_zero])
    ef_comm_ne serre_e serre_f ee_comm ff_comm

/-- Restriction sends $\mathbf{1}_\nu$ to $\mathbf{1}_\nu$ for every weight $\nu$. -/
@[simp] theorem restrictFinset_weightIdemp (u : Rˣ) (hSub : S' ⊆ S) (ν : GlWeight m) :
    restrictFinset (R := R) u hSub (weightIdemp u ν) = weightIdemp u ν := by
  rw [restrictFinset, liftWeight_weightIdemp]

/-- Restriction sends the generator $\mathbf{1}_\nu$ to itself if $\nu \in S'$ and to zero
otherwise. -/
@[simp] theorem restrictFinset_idemp (u : Rˣ) (hSub : S' ⊆ S) (ν : S) :
    restrictFinset (R := R) u hSub (idemp u ν) =
      if h : ν.val ∈ S' then idemp u ⟨ν.val, h⟩ else 0 := by
  rw [restrictFinset, liftWeight_idemp, weightIdemp]

/-- Restriction fixes $E_i$. -/
@[simp] theorem restrictFinset_genE (u : Rˣ) (hSub : S' ⊆ S) (i : Fin (m - 1)) :
    restrictFinset (R := R) u hSub (genE u i) = genE u i := by
  rw [restrictFinset, liftWeight_genE]

/-- Restriction fixes $F_i$. -/
@[simp] theorem restrictFinset_genF (u : Rˣ) (hSub : S' ⊆ S) (i : Fin (m - 1)) :
    restrictFinset (R := R) u hSub (genF u i) = genF u i := by
  rw [restrictFinset, liftWeight_genF]

/-- Restriction to a subset of weights is surjective. -/
theorem restrictFinset_surjective (u : Rˣ) (hSub : S' ⊆ S) :
    Function.Surjective (restrictFinset (R := R) u hSub) := by
  intro y
  induction y using induction_on with
  | algebraMap c => exact ⟨algebraMap R _ c, AlgHom.commutes _ c⟩
  | idemp ν =>
    exact ⟨weightIdemp u ν.val, by rw [restrictFinset_weightIdemp, weightIdemp_coe]⟩
  | genE i => exact ⟨genE u i, restrictFinset_genE u hSub i⟩
  | genF i => exact ⟨genF u i, restrictFinset_genF u hSub i⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ a b⟩
  | mul a b ha hb =>
    obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb
    exact ⟨a * b, map_mul _ a b⟩

/-- Restriction is transitive in the weight set. -/
theorem restrictFinset_comp (u : Rˣ) {S₁ S₂ S₃ : Finset (GlWeight m)}
    (h12 : S₁ ⊆ S₂) (h23 : S₂ ⊆ S₃) :
    (restrictFinset (R := R) u h12).comp (restrictFinset u h23) =
      restrictFinset u (h12.trans h23) :=
  algHom_ext
    (fun ν ↦ by
      rw [AlgHom.comp_apply, ← weightIdemp_coe, restrictFinset_weightIdemp,
        restrictFinset_weightIdemp, restrictFinset_weightIdemp])
    (fun i ↦ by simp) (fun i ↦ by simp)

variable {A : Type*} [Ring A] [Algebra R A]

/-- Universal property of `restrictFinset`: a homomorphism out of `DotAlgRing R u S` that kills
$\mathbf{1}_\nu$ for $\nu \in S \setminus S'$ factors through `DotAlgRing R u S'`. -/
def restrictFinsetLift (hSub : S' ⊆ S) (ρ : DotAlgRing R u S →ₐ[R] A)
    (hρ : ∀ ν : S, ν.val ∉ S' → ρ (idemp u ν) = 0) : DotAlgRing R u S' →ₐ[R] A :=
  have hzero : ∀ ν ∉ S', ρ (weightIdemp u ν) = 0 := fun ν hν ↦ by
    by_cases h : ν ∈ S
    · rw [weightIdemp_of_mem h]; exact hρ ⟨ν, h⟩ hν
    · rw [weightIdemp_of_notMem h, map_zero]
  liftWeight (fun ν ↦ ρ (weightIdemp u ν)) (fun i ↦ ρ (genE u i)) (fun i ↦ ρ (genF u i))
    hzero
    (fun ν ν' ↦ by rw [← map_mul, weightIdemp_mul_weightIdemp, apply_ite ρ, map_zero])
    (by rw [Finset.sum_subset hSub fun ν _ h ↦ hzero ν h, ← map_sum, sum_weightIdemp, map_one])
    (fun i ν ↦ by rw [← map_mul, genE_mul_weightIdemp, map_mul])
    (fun i ν ↦ by rw [← map_mul, genF_mul_weightIdemp, map_mul])
    (fun i ↦ by
      rw [← map_mul, ← map_mul, ← map_sub, genE_mul_genF_sub, map_sum,
        Finset.sum_subset hSub fun ν _ h ↦ by rw [hzero ν h, smul_zero]]
      exact Finset.sum_congr rfl fun ν _ ↦ map_smul ρ _ _)
    (fun hij ↦ by rw [← map_mul, ef_comm_ne hij, map_mul])
    (fun hadj ↦ by
      simpa only [map_add, map_mul, map_smul] using congrArg ρ (serre_e (R := R) (S := S) hadj))
    (fun hadj ↦ by
      simpa only [map_add, map_mul, map_smul] using congrArg ρ (serre_f (R := R) (S := S) hadj))
    (fun hfar ↦ by rw [← map_mul, ee_comm hfar, map_mul])
    (fun hfar ↦ by rw [← map_mul, ff_comm hfar, map_mul])

/-- `restrictFinsetLift hSub ρ hρ` composed with `restrictFinset u hSub` recovers `ρ`. -/
theorem restrictFinsetLift_comp_restrictFinset (hSub : S' ⊆ S) (ρ : DotAlgRing R u S →ₐ[R] A)
    (hρ : ∀ ν : S, ν.val ∉ S' → ρ (idemp u ν) = 0) :
    (restrictFinsetLift hSub ρ hρ).comp (restrictFinset u hSub) = ρ :=
  algHom_ext
    (fun ν ↦ by
      rw [AlgHom.comp_apply, ← weightIdemp_coe, restrictFinset_weightIdemp, restrictFinsetLift,
        liftWeight_weightIdemp])
    (fun i ↦ by rw [AlgHom.comp_apply, restrictFinset_genE, restrictFinsetLift, liftWeight_genE])
    (fun i ↦ by rw [AlgHom.comp_apply, restrictFinset_genF, restrictFinsetLift, liftWeight_genF])

end Restrict

/-! ### Constant shifts of the weight set -/

section Shift

/-- The identification `DotAlgRing R u S₁ ≃ₐ[R] DotAlgRing R u S₂` for equal weight sets. -/
def equivOfEq (u : Rˣ) {S₁ S₂ : Finset (GlWeight m)} (h : S₁ = S₂) :
    DotAlgRing R u S₁ ≃ₐ[R] DotAlgRing R u S₂ := by
  subst h; exact AlgEquiv.refl

/-- `equivOfEq` fixes $\mathbf{1}_\nu$. -/
@[simp] theorem equivOfEq_idemp (u : Rˣ) {S₁ S₂ : Finset (GlWeight m)} (h : S₁ = S₂) (ν : S₁) :
    equivOfEq (R := R) u h (idemp u ν) = idemp u ⟨ν.val, h ▸ ν.property⟩ := by
  subst h; rfl

/-- `equivOfEq` fixes $E_i$. -/
@[simp] theorem equivOfEq_genE (u : Rˣ) {S₁ S₂ : Finset (GlWeight m)} (h : S₁ = S₂)
    (i : Fin (m - 1)) : equivOfEq (R := R) u h (genE u i) = genE u i := by
  subst h; rfl

/-- `equivOfEq` fixes $F_i$. -/
@[simp] theorem equivOfEq_genF (u : Rˣ) {S₁ S₂ : Finset (GlWeight m)} (h : S₁ = S₂)
    (i : Fin (m - 1)) : equivOfEq (R := R) u h (genF u i) = genF u i := by
  subst h; rfl

private theorem image_shiftWeight_eq {c : ℤ} (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S) :
    S.image (shiftWeight c) = S' := by
  ext η
  rw [Finset.mem_image]
  constructor
  · rintro ⟨ν, hν, rfl⟩; exact (h ν).mpr hν
  · intro hη
    exact ⟨shiftWeight (-c) η, (h _).mp (by rwa [shiftWeight_shiftWeight_neg]),
      shiftWeight_shiftWeight_neg c η⟩

/-- The homomorphism `DotAlgRing R u S →ₐ[R] DotAlgRing R u S'` sending $\mathbf{1}_\nu$ to
$\mathbf{1}_{\nu + (c, \dots, c)}$ and fixing $E_i$, $F_i$, when `S'` is the translate of `S` by
$(c, \dots, c)$. -/
def shiftHom (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S) :
    DotAlgRing R u S →ₐ[R] DotAlgRing R u S' :=
  liftWeight (fun ν ↦ weightIdemp u (shiftWeight c ν)) (genE u) (genF u)
    (fun ν hν ↦ weightIdemp_of_notMem fun h' ↦ hν ((h ν).mp h'))
    (fun ν ν' ↦ by
      rw [weightIdemp_mul_weightIdemp]
      simp only [(shiftWeight_injective c).eq_iff])
    (by
      rw [← Finset.sum_image (f := weightIdemp u) fun _ _ _ _ h' ↦ shiftWeight_injective c h',
        image_shiftWeight_eq h, sum_weightIdemp])
    (fun i ν ↦ by rw [genE_mul_weightIdemp, shiftWeight_add_simpleRoot])
    (fun i ν ↦ by rw [genF_mul_weightIdemp, shiftWeight_sub_simpleRoot])
    (fun i ↦ by
      rw [genE_mul_genF_sub, ← image_shiftWeight_eq h,
        Finset.sum_image fun _ _ _ _ h' ↦ shiftWeight_injective c h']
      simp only [weightPairing_shiftWeight])
    ef_comm_ne serre_e serre_f ee_comm ff_comm

/-- `shiftHom` sends $\mathbf{1}_\nu$ to $\mathbf{1}_{\nu + (c, \dots, c)}$. -/
@[simp] theorem shiftHom_idemp (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S) (ν : S) :
    shiftHom (R := R) u c h (idemp u ν) = idemp u ⟨shiftWeight c ν.val, (h _).mpr ν.property⟩ := by
  rw [shiftHom, liftWeight_idemp, weightIdemp_of_mem]

/-- `shiftHom` fixes $E_i$. -/
@[simp] theorem shiftHom_genE (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S)
    (i : Fin (m - 1)) : shiftHom (R := R) u c h (genE u i) = genE u i := by
  rw [shiftHom, liftWeight_genE]

/-- `shiftHom` fixes $F_i$. -/
@[simp] theorem shiftHom_genF (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S)
    (i : Fin (m - 1)) : shiftHom (R := R) u c h (genF u i) = genF u i := by
  rw [shiftHom, liftWeight_genF]

/-- Translating the weight set by $(c, \dots, c)$ does not change the algebra:
`DotAlgRing R u S ≃ₐ[R] DotAlgRing R u S'` when `S'` is the translate of `S`. -/
def shiftEquiv (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S) :
    DotAlgRing R u S ≃ₐ[R] DotAlgRing R u S' :=
  have h' : ∀ η, shiftWeight (-c) η ∈ S ↔ η ∈ S' := fun η ↦ by
    rw [← h, shiftWeight_shiftWeight_neg]
  AlgEquiv.ofAlgHom (shiftHom u c h) (shiftHom u (-c) h')
    (algHom_ext
      (fun η ↦ by
        rw [AlgHom.comp_apply, shiftHom_idemp, shiftHom_idemp, AlgHom.id_apply]
        congr 1; exact Subtype.ext (shiftWeight_shiftWeight_neg c η.val))
      (fun i ↦ by simp) (fun i ↦ by simp))
    (algHom_ext
      (fun ν ↦ by
        rw [AlgHom.comp_apply, shiftHom_idemp, shiftHom_idemp, AlgHom.id_apply]
        congr 1; exact Subtype.ext (shiftWeight_neg_shiftWeight c ν.val))
      (fun i ↦ by simp) (fun i ↦ by simp))

/-- `shiftEquiv` sends $\mathbf{1}_\nu$ to $\mathbf{1}_{\nu + (c, \dots, c)}$. -/
@[simp] theorem shiftEquiv_idemp (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S) (ν : S) :
    shiftEquiv (R := R) u c h (idemp u ν) = idemp u ⟨shiftWeight c ν.val, (h _).mpr ν.property⟩ :=
  shiftHom_idemp u c h ν

/-- `shiftEquiv` fixes $E_i$. -/
@[simp] theorem shiftEquiv_genE (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S)
    (i : Fin (m - 1)) : shiftEquiv (R := R) u c h (genE u i) = genE u i :=
  shiftHom_genE u c h i

/-- `shiftEquiv` fixes $F_i$. -/
@[simp] theorem shiftEquiv_genF (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S)
    (i : Fin (m - 1)) : shiftEquiv (R := R) u c h (genF u i) = genF u i :=
  shiftHom_genF u c h i

/-- `shiftEquiv` sends $\mathbf{1}_\nu$ to $\mathbf{1}_{\nu + (c, \dots, c)}$, for every weight
$\nu$. -/
@[simp] theorem shiftEquiv_weightIdemp (u : Rˣ) (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S)
    (ν : GlWeight m) :
    shiftEquiv (R := R) u c h (weightIdemp u ν) = weightIdemp u (shiftWeight c ν) := by
  by_cases hν : ν ∈ S
  · rw [weightIdemp_of_mem hν, shiftEquiv_idemp, weightIdemp_of_mem ((h ν).mpr hν)]
  · rw [weightIdemp_of_notMem hν, map_zero, weightIdemp_of_notMem fun h' ↦ hν ((h ν).mp h')]

/-- Translating the weights commutes with restricting to a subset of weights. -/
theorem shiftEquiv_restrictFinset (u : Rˣ) (c : ℤ) {S₁ S₁' S₂ S₂' : Finset (GlWeight m)}
    (h₁ : ∀ ν, shiftWeight c ν ∈ S₁' ↔ ν ∈ S₁) (h₂ : ∀ ν, shiftWeight c ν ∈ S₂' ↔ ν ∈ S₂)
    (hSub : S₁ ⊆ S₂) (hSub' : S₁' ⊆ S₂') (a : DotAlgRing R u S₂) :
    shiftEquiv u c h₁ (restrictFinset u hSub a) =
      restrictFinset u hSub' (shiftEquiv u c h₂ a) := by
  have hcomp : (shiftEquiv (R := R) u c h₁ : _ →ₐ[R] _).comp (restrictFinset u hSub) =
      (restrictFinset u hSub').comp (shiftEquiv u c h₂ : _ →ₐ[R] _) :=
    algHom_ext
      (fun ν ↦ by
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← weightIdemp_coe,
          restrictFinset_weightIdemp, shiftEquiv_weightIdemp])
      (fun i ↦ by simp)
      (fun i ↦ by simp)
  exact DFunLike.congr_fun hcomp a

end Shift

end DotAlgRing

end Papers.arxiv_1210_6437
