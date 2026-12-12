/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgSl2
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuantumSchurDuality

import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Centralizer Wedderburn Decomposition and Partition–Weight Bijection

Support module for Doty's semisimplicity theorem (`DotyTheorem.lean`), providing:

1. `isGenericQuantumParameter_of_transcendental`: transcendental parameters are generic.
2. `endCentralizerEquivPiEnd`: given a bimodule decomposition `V ≃ₗ[K] ⨁ i, M i ⊗_K S i` into
   pairwise non-isomorphic Schur-split simple `H`-modules `S i`, constructs the $K$-algebra
   isomorphism `(∀ i, Module.End K (M i)) ≃ₐ[K] Subalgebra.centralizer K (Set.range (lsmul H))`.
3. `partitionBoundedEquivDomNonneg`, `dominatedFinset_subset_nonnegSumFinset`,
   `dominatedFinset_subset_dominatedFinset`, and `DotAlgRing.restrictFinset_comp`.
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct HeckeAlgebra
open Finset MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra HeckeAlgebra

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Generic Parameter and Centralizer Wedderburn Decomposition -/

section CentralizerDecomposition

open DotAlgRing

/-- Any transcendental unit `u : Kˣ` over `ℚ` is a generic quantum parameter. -/
theorem isGenericQuantumParameter_of_transcendental {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) : IsGenericQuantumParameter (u : K) :=
  isGenericQuantumParameter_iff.mpr ⟨u.ne_zero, fun n hn h1 ↦
    pow_sub_pow_ne_zero_of_transcendental hq (j := 0) (k := n) (Nat.ne_of_gt hn) (by simp [h1])⟩

private lemma reverseOp_smul_eq_jimbo_doty {K : Type u} [Field K] (u : Kˣ) (m r : ℕ)
    (h : TypeAHeckeAlgebra K u r) (v : (Fin r → Fin m) →₀ K) :
    reverseOpEquiv u r h • v = jimbo (Fin m) u h v := by
  -- Unfold the opposite Hecke action defined via `(reverseOpEquiv u r).symm`.
  change jimbo (Fin m) u ((reverseOpEquiv u r).symm (reverseOpEquiv u r h)) v =
    jimbo (Fin m) u h v
  rw [AlgEquiv.symm_apply_apply]

/-- Identification of the centralizer of `Algebra.lsmul (TypeAHeckeAlgebra K u r)ᵐᵒᵖ` with the
centralizer of `jimbo (Fin m) u`. -/
theorem centralizer_lsmul_hecke_eq_jimbo {K : Type u} [Field K] (u : Kˣ) (m r : ℕ) :
    Subalgebra.centralizer K
        (Set.range (Algebra.lsmul K K ((Fin r → Fin m) →₀ K) (A := (TypeAHeckeAlgebra K u r)ᵐᵒᵖ))) =
      Subalgebra.centralizer K (Set.range (jimbo (Fin m) u (n := r))) := by
  ext T
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff]
  constructor
  · intro hT h
    have h1 := hT (reverseOpEquiv u r h)
    have h2 : Algebra.lsmul K K ((Fin r → Fin m) →₀ K) (reverseOpEquiv u r h) =
        jimbo (Fin m) u h := by
      apply LinearMap.ext; intro v
      exact reverseOp_smul_eq_jimbo_doty u m r h v
    rwa [h2] at h1
  · intro hT h
    have h1 := hT ((reverseOpEquiv u r).symm h)
    have h2 : jimbo (Fin m) u ((reverseOpEquiv u r).symm h) =
        Algebra.lsmul K K ((Fin r → Fin m) →₀ K) h := by
      apply LinearMap.ext; intro v
      rw [← reverseOp_smul_eq_jimbo_doty, AlgEquiv.apply_symm_apply]; rfl
    rwa [h2] at h1

/-- Schur's lemma: any `A`-linear map between non-isomorphic simple `A`-modules is zero. -/
private theorem linearMap_eq_zero_of_isSimple_not_iso {A M N : Type*} [Ring A]
    [AddCommGroup M] [Module A M] [IsSimpleModule A M]
    [AddCommGroup N] [Module A N] [IsSimpleModule A N]
    (hne : ¬ Nonempty (M ≃ₗ[A] N)) (f : M →ₗ[A] N) : f = 0 := by
  by_contra hf
  have hker : LinearMap.ker f = ⊥ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker f) with h | h
    · exact h
    · exfalso; apply hf; ext x
      have hx : x ∈ LinearMap.ker f := by rw [h]; trivial
      exact hx
  have hran : LinearMap.range f = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f) with h | h
    · exfalso; apply hf; ext x
      have hx : f x ∈ LinearMap.range f := ⟨x, rfl⟩
      rw [h] at hx; exact hx
    · exact h
  have hbij : Function.Bijective f :=
    ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hran⟩
  exact hne ⟨LinearEquiv.ofBijective f hbij⟩

private lemma tensor_eq_sum_finBasis {K M S : Type*} [Field K]
    [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup S] [Module K S] (t : M ⊗[K] S) :
    let b := Module.finBasis K M
    t = ∑ p : Fin (Module.finrank K M),
      b p ⊗ₜ[K] (TensorProduct.lid K S)
        ((LinearMap.rTensor S ((Finsupp.lapply p).comp b.repr.toLinearMap)) t) := by
  intro b
  induction t with
  | tmul y u =>
    conv_lhs => rw [← b.sum_repr y]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [TensorProduct.smul_tmul]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [TensorProduct.tmul_add]

private def endCentralizerHom {K : Type u} [Field K] {H : Type u} [Ring H] [Algebra K H]
    {ι : Type*}
    {V : Type u} [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (S : ι → Type u) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module H (S i)]
    [∀ i, IsScalarTower K H (S i)]
    (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i)
    (he_H : ∀ (h : H) (v : V) (i : ι),
      e (h • v) i = (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h)) (e v i)) :
    (∀ i : ι, Module.End K (M i)) →ₐ[K]
      Subalgebra.centralizer K (Set.range (Algebra.lsmul K K V (A := H))) :=
  let blockOp : (∀ i : ι, Module.End K (M i)) →
      ((⨁ i : ι, M i ⊗[K] S i) →ₗ[K] (⨁ i : ι, M i ⊗[K] S i)) :=
    fun f ↦ DirectSum.lmap fun i ↦ LinearMap.rTensor (S i) (f i)
  let rawFun : (∀ i : ι, Module.End K (M i)) → Module.End K V :=
    fun f ↦ e.symm.toLinearMap.comp ((blockOp f).comp e.toLinearMap)
  have hmem : ∀ f, rawFun f ∈
      Subalgebra.centralizer K (Set.range (Algebra.lsmul K K V (A := H))) := by
    intro f
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨h, rfl⟩
    apply LinearMap.ext; intro v; apply e.injective; ext i
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, rawFun, LinearEquiv.coe_coe,
      Algebra.lsmul_coe, he_H, LinearEquiv.apply_symm_apply, blockOp]
    rw [DirectSum.lmap_apply, DirectSum.lmap_apply, he_H]
    induction e v i with
    | tmul x s => simp [Algebra.lsmul_coe]
    | add a b ha hb => simp only [map_add, ha, hb]
  { toFun := fun f ↦ ⟨rawFun f, hmem f⟩
    map_one' := by
      apply Subtype.ext; apply LinearMap.ext; intro v; apply e.injective; ext i
      simp only [OneMemClass.coe_one, one_apply_eq_self, rawFun, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, blockOp]
      rw [DirectSum.lmap_apply]
      induction e v i with
      | tmul x s => simp [one_apply_eq_self]
      | add a b ha hb => simp only [map_add, ha, hb]
    map_mul' := fun f g ↦ by
      apply Subtype.ext; apply LinearMap.ext; intro v; apply e.injective; ext i
      simp only [Subalgebra.coe_mul, mul_apply_eq_comp, LinearMap.comp_apply, rawFun,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, blockOp]
      rw [DirectSum.lmap_apply, DirectSum.lmap_apply, DirectSum.lmap_apply]
      induction e v i with
      | tmul x s => simp [mul_apply_eq_comp]
      | add a b ha hb => simp only [map_add, ha, hb]
    map_zero' := by
      apply Subtype.ext; apply LinearMap.ext; intro v; apply e.injective; ext i
      simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, rawFun, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, blockOp, map_zero,
        DirectSum.zero_apply]
      rw [DirectSum.lmap_apply]; simp
    map_add' := fun f g ↦ by
      apply Subtype.ext; apply LinearMap.ext; intro v; apply e.injective; ext i
      simp only [Subalgebra.coe_add, LinearMap.add_apply, rawFun, LinearMap.comp_apply,
        LinearEquiv.coe_coe, map_add, LinearEquiv.apply_symm_apply, blockOp, DirectSum.add_apply]
      rw [DirectSum.lmap_apply, DirectSum.lmap_apply, DirectSum.lmap_apply]
      induction e v i with
      | tmul x s => simp
      | add a b ha hb => simp only [map_add, ha, hb]; abel
    commutes' := fun c ↦ by
      apply Subtype.ext; apply LinearMap.ext; intro v; apply e.injective; ext i
      simp only [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, OneMemClass.coe_one,
        LinearMap.smul_apply, one_apply_eq_self, rawFun, LinearMap.comp_apply,
        LinearEquiv.coe_coe, map_smul, LinearEquiv.apply_symm_apply, blockOp,
        DirectSum.smul_apply]
      rw [DirectSum.lmap_apply]
      induction e v i with
      | tmul x s => simp [TensorProduct.smul_tmul', one_apply_eq_self]
      | add a b ha hb => simp only [map_add, ha, hb, smul_add] }

private theorem tmul_right_cancel {K : Type u} [Field K] {M S : Type u}
    [AddCommGroup M] [Module K M] [AddCommGroup S] [Module K S]
    {s₀ : S} (hs₀ : s₀ ≠ 0) {y₁ y₂ : M} (hEq : y₁ ⊗ₜ[K] s₀ = y₂ ⊗ₜ[K] s₀) : y₁ = y₂ := by
  let bS := Module.Basis.ofVectorSpace K S
  have hex_j : ∃ j, bS.repr s₀ j ≠ 0 := by
    by_contra hall; push Not at hall; apply hs₀; apply bS.repr.injective; ext j; simp [hall j]
  rcases hex_j with ⟨j₀, hj₀⟩
  let φ : S →ₗ[K] K := (bS.repr s₀ j₀)⁻¹ • ((Finsupp.lapply j₀).comp bS.repr.toLinearMap)
  have hφ : φ s₀ = 1 := by simp [φ, inv_mul_cancel₀ hj₀]
  have hres := congrArg (fun t : M ⊗[K] S ↦
    (TensorProduct.rid K M) ((LinearMap.lTensor M φ) t)) hEq
  simpa [hφ] using hres

private theorem endCentralizerHom_injective {K : Type u} [Field K] {H : Type u} [Ring H]
    [Algebra K H] {ι : Type*}
    {V : Type u} [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (S : ι → Type u) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module H (S i)]
    [∀ i, IsScalarTower K H (S i)]
    (hS_simp : ∀ i, IsSimpleModule H (S i))
    (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i)
    (he_H : ∀ (h : H) (v : V) (i : ι),
      e (h • v) i = (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h)) (e v i)) :
    Function.Injective (endCentralizerHom M S e he_H) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hraw : e.symm.toLinearMap.comp ((DirectSum.lmap fun i ↦
      LinearMap.rTensor (S i) (f i)).comp e.toLinearMap) = 0 := congrArg Subtype.val hf
  funext i
  have _ : Nontrivial (S i) := (hS_simp i).nontrivial
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S i)
  apply LinearMap.ext; intro x
  have h0 : DirectSum.lmap (fun k ↦ LinearMap.rTensor (S k) (f k))
      (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s₀)) = 0 := by
    have hv := congrArg (fun g : Module.End K V ↦
      e (g (e.symm (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s₀))))) hraw
    simpa using hv
  have hi : (DirectSum.lmap (fun k ↦ LinearMap.rTensor (S k) (f k))
      (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s₀))) i = 0 := by
    rw [h0]; rfl
  rw [DirectSum.lmap_apply, DirectSum.of_eq_same, LinearMap.rTensor_tmul] at hi
  exact tmul_right_cancel hs₀ (hi.trans (TensorProduct.zero_tmul _ _).symm)

private theorem endCentralizerHom_surjective {K : Type u} [Field K] {H : Type u} [Ring H]
    [Algebra K H] {ι : Type*}
    {V : Type u} [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, FiniteDimensional K (M i)]
    (S : ι → Type u) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module H (S i)]
    [∀ i, IsScalarTower K H (S i)]
    (hS_simp : ∀ i, IsSimpleModule H (S i))
    (hS_split : ∀ i, Module.IsSchurSplit K H (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≃ₗ[H] S j) → i = j)
    (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i)
    (he_H : ∀ (h : H) (v : V) (i : ι),
      e (h • v) i = (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h)) (e v i)) :
    Function.Surjective (endCentralizerHom M S e he_H) := by
  classical
  rintro ⟨T, hT⟩
  rw [Subalgebra.mem_centralizer_iff] at hT
  have hcomm : ∀ h : H, T.comp (Algebra.lsmul K K V h) = (Algebra.lsmul K K V h).comp T :=
    fun h ↦ (hT (Algebra.lsmul K K V h) ⟨h, rfl⟩).symm
  let DS := ⨁ i : ι, M i ⊗[K] S i
  let T' : DS →ₗ[K] DS := e.toLinearMap.comp (T.comp e.symm.toLinearMap)
  have hT'_H : ∀ (h : H) (z : DS) (j : ι),
      (T' (DirectSum.lmap (fun k ↦ LinearMap.lTensor (M k) (Algebra.lsmul K K (S k) h)) z)) j =
        (LinearMap.lTensor (M j) (Algebra.lsmul K K (S j) h)) ((T' z) j) := by
    intro h z j
    have hz : DirectSum.lmap (fun k ↦ LinearMap.lTensor (M k) (Algebra.lsmul K K (S k) h)) z =
        e (h • e.symm z) := by
      ext k; rw [DirectSum.lmap_apply, he_H, LinearEquiv.apply_symm_apply]
    rw [hz]
    have hc := congrArg (fun g : Module.End K V ↦ e (g (e.symm z)) j) (hcomm h)
    simpa [T', Algebra.lsmul_coe, he_H] using hc
  have hpiece : ∀ (i j : ι) (x : M i) (ψ : M j →ₗ[K] K),
      ∃ g : S i →ₗ[H] S j, ∀ s : S i,
        g s = (TensorProduct.lid K (S j))
          ((LinearMap.rTensor (S j) ψ) ((T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i
            (x ⊗ₜ[K] s))) j)) := by
    intro i j x ψ
    refine ⟨{
      toFun := fun s ↦ (TensorProduct.lid K (S j))
        ((LinearMap.rTensor (S j) ψ) ((T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i
          (x ⊗ₜ[K] s))) j))
      map_add' := fun s₁ s₂ ↦ by
        simp only [TensorProduct.tmul_add, map_add]
        rw [DirectSum.add_apply, map_add, map_add]
      map_smul' := fun h s ↦ by
        have hstep : DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] (h • s)) =
            DirectSum.lmap (fun k ↦ LinearMap.lTensor (M k) (Algebra.lsmul K K (S k) h))
              (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s)) := by
          ext k; rw [DirectSum.lmap_apply]
          by_cases hik : i = k
          · subst hik; simp [Algebra.lsmul_coe]
          · simp [DirectSum.of_eq_of_ne i k _ (Ne.symm hik)]
        rw [hstep, hT'_H]
        induction (T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s))) j with
        | tmul y u =>
          simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
            Algebra.lsmul_coe]
          exact smul_comm (ψ y) h u
        | add a b ha hb => simp only [map_add, ha, hb, smul_add] }, fun _ ↦ rfl⟩
  have hoff : ∀ (i j : ι), i ≠ j → ∀ (x : M i) (s : S i),
      (T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s))) j = 0 := by
    intro i j hij x s
    have hcoord : ∀ ψ : M j →ₗ[K] K,
        (TensorProduct.lid K (S j)) ((LinearMap.rTensor (S j) ψ)
          ((T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s))) j)) = 0 := by
      intro ψ
      obtain ⟨g, hg⟩ := hpiece i j x ψ
      rw [← hg]
      have hg0 : g = 0 := linearMap_eq_zero_of_isSimple_not_iso
        (fun hiso ↦ hij (hS_ne i j hiso)) g
      simp [hg0]
    rw [tensor_eq_sum_finBasis ((T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s))) j)]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [hcoord]; simp
  have hdiag_exists : ∀ (i : ι), ∃ f_i : Module.End K (M i), ∀ (x : M i) (s : S i),
      (T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s))) i = f_i x ⊗ₜ[K] s := by
    intro i
    have _ : Nontrivial (S i) := (hS_simp i).nontrivial
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S i)
    let bM := Module.finBasis K (M i)
    have hscalar : ∀ (x : M i) (ψ : M i →ₗ[K] K), ∃ c : K, ∀ s : S i,
        (TensorProduct.lid K (S i)) ((LinearMap.rTensor (S i) ψ)
          ((T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s))) i)) = c • s := by
      intro x ψ
      obtain ⟨g, hg⟩ := hpiece i i x ψ
      obtain ⟨c, hc⟩ := (hS_split i).algebraMap_end_surjective g
      exact ⟨c, fun s ↦ by rw [← hg, ← hc]; rfl⟩
    choose cFun hcFun using hscalar
    have hdiag_fun : ∀ x : M i, ∀ s : S i,
        (T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s))) i =
          (∑ p : Fin (Module.finrank K (M i)),
            cFun x ((Finsupp.lapply p).comp bM.repr.toLinearMap) • bM p) ⊗ₜ[K] s := by
      intro x s
      rw [tensor_eq_sum_finBasis ((T' (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s))) i),
        TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hcFun x ((Finsupp.lapply p).comp bM.repr.toLinearMap) s, TensorProduct.smul_tmul]
    let fFun : M i → M i := fun x ↦
      ∑ p : Fin (Module.finrank K (M i)),
        cFun x ((Finsupp.lapply p).comp bM.repr.toLinearMap) • bM p
    let f_i : Module.End K (M i) :=
      { toFun := fFun
        map_add' := fun x₁ x₂ ↦ tmul_right_cancel hs₀ <| by
          rw [← hdiag_fun (x₁ + x₂) s₀, TensorProduct.add_tmul, map_add, map_add,
            DirectSum.add_apply, hdiag_fun x₁ s₀, hdiag_fun x₂ s₀, TensorProduct.add_tmul]
        map_smul' := fun r x ↦ tmul_right_cancel hs₀ <| by
          have hof_smul : DirectSum.of (fun k ↦ M k ⊗[K] S k) i ((r • x) ⊗ₜ[K] s₀) =
              r • DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s₀) := by
            ext k; rw [DirectSum.smul_apply]
            by_cases hik : i = k
            · subst hik; simp [TensorProduct.smul_tmul']
            · simp [DirectSum.of_eq_of_ne i k _ (Ne.symm hik)]
          rw [← hdiag_fun (r • x) s₀, hof_smul, map_smul, DirectSum.smul_apply,
            hdiag_fun x s₀, TensorProduct.smul_tmul', RingHom.id_apply] }
    exact ⟨f_i, hdiag_fun⟩
  choose f hf using hdiag_exists
  refine ⟨f, Subtype.ext ?_⟩
  apply LinearMap.ext; intro v; apply e.injective
  have hEq : DirectSum.lmap (fun k ↦ LinearMap.rTensor (S k) (f k)) (e v) = T' (e v) := by
    generalize e v = z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i t =>
      induction t with
      | tmul x s =>
        ext j; rw [DirectSum.lmap_apply]
        by_cases hij : i = j
        · subst hij; rw [hf i x, DirectSum.of_eq_same, LinearMap.rTensor_tmul]
        · rw [hoff i j hij x s, DirectSum.of_eq_of_ne i j _ (Ne.symm hij), map_zero]
      | add a b ha hb => simp only [map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  simpa [endCentralizerHom, T'] using hEq

/-- Given a finite-dimensional `K`-vector space `V` decomposed as `⨁ i, M i ⊗_K S i` where `S i`
are pairwise non-isomorphic Schur-split simple `H`-modules and `H` acts on the right tensor factors,
the `H`-centralizer of `V` is isomorphic as a `K`-algebra to `∀ i, End_K(M i)`. -/
def endCentralizerEquivPiEnd {K : Type u} [Field K] {H : Type u} [Ring H] [Algebra K H]
    {ι : Type*}
    {V : Type u} [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, FiniteDimensional K (M i)]
    (S : ι → Type u) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module H (S i)]
    [∀ i, IsScalarTower K H (S i)]
    (hS_simp : ∀ i, IsSimpleModule H (S i))
    (hS_split : ∀ i, Module.IsSchurSplit K H (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≃ₗ[H] S j) → i = j)
    (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i)
    (he_H : ∀ (h : H) (v : V) (i : ι),
      e (h • v) i = (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h)) (e v i)) :
    (∀ i : ι, Module.End K (M i)) ≃ₐ[K]
      Subalgebra.centralizer K (Set.range (Algebra.lsmul K K V (A := H))) :=
  AlgEquiv.ofBijective (endCentralizerHom M S e he_H)
    ⟨endCentralizerHom_injective M S hS_simp e he_H,
     endCentralizerHom_surjective M S hS_simp hS_split hS_ne e he_H⟩

theorem endCentralizerEquivPiEnd_apply {K : Type u} [Field K] {H : Type u} [Ring H] [Algebra K H]
    {ι : Type*}
    {V : Type u} [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
    (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, FiniteDimensional K (M i)]
    (S : ι → Type u) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module H (S i)]
    [∀ i, IsScalarTower K H (S i)]
    (hS_simp : ∀ i, IsSimpleModule H (S i))
    (hS_split : ∀ i, Module.IsSchurSplit K H (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≃ₗ[H] S j) → i = j)
    (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i)
    (he_H : ∀ (h : H) (v : V) (i : ι),
      e (h • v) i = (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h)) (e v i))
    (f : ∀ i : ι, Module.End K (M i)) (v : V) (i : ι) :
    e ((endCentralizerEquivPiEnd M S hS_simp hS_split hS_ne e he_H f).val v) i =
      LinearMap.rTensor (S i) (f i) (e v i) := by
  -- Unfold `endCentralizerEquivPiEnd` as conjugation by `e` around `DirectSum.lmap`.
  change e (e.symm (DirectSum.lmap (fun k ↦ LinearMap.rTensor (S k) (f k)) (e v))) i = _
  rw [LinearEquiv.apply_symm_apply, DirectSum.lmap_apply]

end CentralizerDecomposition

/-! ### 2. Partition–Weight Bijection and Dominance Inclusion Lemmas -/

section PartitionWeightEquiv

open DotAlgRing

private lemma multiset_map_univ_eq_ofFn {m : ℕ} {α : Type*} (f : Fin m → α) :
    (Finset.univ : Finset (Fin m)).val.map f = ((List.ofFn f) : Multiset α) := by
  have huniv : (Finset.univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := rfl
  rw [huniv, Multiset.map_coe, List.ofFn_eq_map]

private lemma multiset_filter_coe_ne_zero (L : List ℕ) :
    Multiset.filter (· ≠ 0) (L : Multiset ℕ) =
      ((L.filter fun x ↦ decide (x ≠ 0)) : Multiset ℕ) := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha]

private def partitionToWeight {m r : ℕ} (p : PartitionBounded m r) : GlWeight m :=
  fun j ↦ ((p.val.parts.sort (· ≥ ·)).getD j.val 0 : ℤ)

private theorem partitionToWeight_mem {m r : ℕ} (p : PartitionBounded m r) :
    partitionToWeight p ∈ domNonnegSumFinset m r := by
  let L : List ℕ := p.val.parts.sort (· ≥ ·)
  have hL_len : L.length = p.val.parts.card := Multiset.length_sort (· ≥ ·)
  have hL_sorted : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.val.parts (· ≥ ·)
  have hL_sum : L.sum = r := by
    have h1 : (L : Multiset ℕ).sum = L.sum := Multiset.sum_coe L
    have h2 : (L : Multiset ℕ) = p.val.parts := Multiset.sort_eq p.val.parts (· ≥ ·)
    rw [← h1, h2, p.val.parts_sum]
  rw [mem_domNonnegSumFinset]
  refine ⟨?_, fun j ↦ Int.natCast_nonneg _, ?_⟩
  · intro i
    simp only [partitionToWeight, Nat.cast_le]
    -- Fold `p.val.parts.sort (· ≥ ·)` into `L` in the dominance inequality.
    change L.getD (i.val + 1) 0 ≤ L.getD i.val 0
    by_cases h1 : i.val + 1 < L.length
    · have h0 : i.val < L.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0,
        List.getElem?_eq_getElem h1, Option.getD_some]
      exact List.pairwise_iff_getElem.mp hL_sorted i.val (i.val + 1) h0 h1 (by omega)
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h1),
        Option.getD_none, Nat.zero_le]
  · simp only [weightSum, partitionToWeight]
    rw [← Nat.cast_sum]; congr 1
    have hsum_fin : (∑ j : Fin m, L.getD j.val 0) = L.sum := by
      have hlen_le : L.length ≤ m := hL_len ▸ p.property
      have h1 : (∑ j : Fin m, L.getD j.val 0) = ∑ j ∈ Finset.range m, L.getD j 0 :=
        Fin.sum_univ_eq_sum_range (fun k ↦ L.getD k 0) m
      rw [h1, ← Finset.sum_subset (Finset.range_mono hlen_le)]
      · have h2 : (∑ j ∈ Finset.range L.length, L.getD j 0) =
            ∑ j : Fin L.length, L.getD j.val 0 :=
          (Fin.sum_univ_eq_sum_range (fun k ↦ L.getD k 0) L.length).symm
        rw [h2, ← List.sum_ofFn (f := fun j : Fin L.length ↦ L.getD j.val 0)]
        congr 1
        refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
        simp [List.getD_eq_getElem?_getD]
      · intro k _ hk
        simp only [Finset.mem_range, not_lt] at hk
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
    exact hsum_fin.trans hL_sum

private def weightToPartition {m r : ℕ} (μ : domNonnegSumFinset m r) : PartitionBounded m r :=
  let ms : Multiset ℕ := (Finset.univ.val.map fun j : Fin m ↦ (μ.val j).toNat).filter (· ≠ 0)
  ⟨{ parts := ms
     parts_pos := fun h0 ↦ Nat.pos_of_ne_zero (Multiset.mem_filter.mp h0).right
     parts_sum := by
       have hms : ms.sum = (Finset.univ.val.map fun j : Fin m ↦ (μ.val j).toNat).sum := by
         simp only [ms]
         induction (Finset.univ.val.map fun j : Fin m ↦ (μ.val j).toNat) using
           Multiset.induction_on with
         | empty => simp
         | cons a s ih =>
           by_cases ha : a = 0
           · subst ha; simp [ih]
           · simp [ha, ih]
       rw [hms]
       have hsumZ : ((Finset.univ.val.map fun j : Fin m ↦ (μ.val j).toNat).sum : ℤ) = r := by
         have hmem := mem_domNonnegSumFinset.mp μ.property
         rw [← hmem.right.right]
         -- Unfold `weightSum` and rewrite the mapped `Multiset.sum` as a `Finset.sum`.
         change ((∑ j : Fin m, (μ.val j).toNat : ℕ) : ℤ) = ∑ j : Fin m, μ.val j
         rw [Nat.cast_sum]
         refine Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hmem.right.left j)
       exact_mod_cast hsumZ },
   by
     calc ms.card ≤ (Finset.univ.val.map fun j : Fin m ↦ (μ.val j).toNat).card :=
           Multiset.card_le_card (Multiset.filter_le _ _)
       _ = m := by simp⟩

private theorem partitionToWeight_left_inv {m r : ℕ} (p : PartitionBounded m r) :
    weightToPartition ⟨partitionToWeight p, partitionToWeight_mem p⟩ = p := by
  apply Subtype.ext; apply Nat.Partition.ext
  let L : List ℕ := p.val.parts.sort (· ≥ ·)
  have hL_len : L.length = p.val.parts.card := Multiset.length_sort (· ≥ ·)
  have hL_le : L.length ≤ m := hL_len ▸ p.property
  have hL_pos : ∀ a ∈ L, a ≠ 0 := fun a ha ↦ by
    have hm : a ∈ p.val.parts := (Multiset.mem_sort (· ≥ ·)).mp ha
    exact Nat.ne_of_gt (p.val.parts_pos hm)
  -- Unfold `weightToPartition` and `partitionToWeight` in terms of `L`.
  change ((Finset.univ.val.map fun j : Fin m ↦ (L.getD j.val 0 : ℤ).toNat).filter (· ≠ 0)) =
    p.val.parts
  simp only [Int.toNat_natCast]
  rw [multiset_map_univ_eq_ofFn, multiset_filter_coe_ne_zero,
    ← Multiset.sort_eq p.val.parts (· ≥ ·)]
  have hfilt :
      ((List.ofFn fun j : Fin m ↦ L.getD j.val 0).filter (fun x ↦ decide (x ≠ 0))) = L := by
    have hsplit : (List.ofFn fun j : Fin m ↦ L.getD j.val 0) =
        L ++ List.replicate (m - L.length) 0 := by
      refine List.ext_getElem
        (by simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega)
        fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
      by_cases hk : k < L.length
      · rw [List.getElem?_eq_getElem hk, Option.getD_some, List.getElem_append_left hk]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none,
          List.getElem_append_right (Nat.le_of_not_lt hk), List.getElem_replicate]
    rw [hsplit, List.filter_append]
    have h1 : L.filter (fun x ↦ decide (x ≠ 0)) = L :=
      List.filter_eq_self.mpr fun a ha ↦ decide_eq_true (hL_pos a ha)
    have h2 : (List.replicate (m - L.length) 0).filter (fun x ↦ decide (x ≠ 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      rw [(List.mem_replicate.mp ha).right]; decide
    rw [h1, h2, List.append_nil]
  exact congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) hfilt

private theorem antitone_ofFn_eq_filter_append_replicate {m : ℕ} {f : Fin m → ℕ}
    (hf_anti : Antitone f) :
    let L0 : List ℕ := List.ofFn f
    L0 = L0.filter (fun x ↦ decide (x ≠ 0)) ++
      List.replicate (m - (L0.filter (fun x ↦ decide (x ≠ 0))).length) 0 := by
  intro L0
  let k0 := (L0.filter (fun x ↦ decide (x ≠ 0))).length
  have hpos_iff : ∀ t : Fin m, f t ≠ 0 ↔ t.val < k0 := by
    have hall : ∀ (a b : Fin m), a ≤ b → f a = 0 → f b = 0 := fun a b hab ha ↦
      Nat.eq_zero_of_le_zero (ha ▸ hf_anti hab)
    let cnt := (Finset.univ.filter fun t : Fin m ↦ f t ≠ 0).card
    have hk0_eq : k0 = cnt := by
      have h1 : (L0.filter fun x ↦ decide (x ≠ 0)).length =
          (Multiset.filter (· ≠ 0) (Finset.univ.val.map f)).card := by
        rw [multiset_map_univ_eq_ofFn, multiset_filter_coe_ne_zero, Multiset.coe_card]
      have h2 : Multiset.filter (· ≠ 0) (Finset.univ.val.map f) =
          (Finset.univ.val.filter fun t : Fin m ↦ f t ≠ 0).map f := by
        rw [Multiset.filter_map]; rfl
      rw [show k0 = (L0.filter fun x ↦ decide (x ≠ 0)).length from rfl, h1, h2, Multiset.card_map]
      rfl
    intro t; rw [hk0_eq]
    constructor
    · intro ht
      have hsub : (Finset.univ.filter fun s : Fin m ↦ s.val ≤ t.val) ⊆
          Finset.univ.filter fun s : Fin m ↦ f s ≠ 0 := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        intro h0; exact ht (hall s t (Fin.mk_le_mk.mpr hs) h0)
      have hcard_le := Finset.card_le_card hsub
      have hcard_Iic :
          (Finset.univ.filter fun s : Fin m ↦ s.val ≤ t.val).card = t.val + 1 := by
        have hbij : (Finset.univ.filter fun s : Fin m ↦ s.val ≤ t.val) =
            (Finset.range (t.val + 1)).attach.image
              (fun k ↦ ⟨k.val, by have := Finset.mem_range.mp k.property; omega⟩) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hs; exact ⟨s.val, by omega, Fin.ext rfl⟩
          · rintro ⟨k, hk, hEq⟩; have := congrArg Fin.val hEq; dsimp at this; omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦
          Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
      omega
    · intro ht
      by_contra h0
      have hsub : (Finset.univ.filter fun s : Fin m ↦ f s ≠ 0) ⊆
          Finset.univ.filter fun s : Fin m ↦ s.val < t.val := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        by_contra hge
        exact hs (hall t s (Fin.mk_le_mk.mpr (by omega)) h0)
      have hcard_le := Finset.card_le_card hsub
      have hcard_Iio : (Finset.univ.filter fun s : Fin m ↦ s.val < t.val).card = t.val := by
        have hbij : (Finset.univ.filter fun s : Fin m ↦ s.val < t.val) =
            (Finset.range t.val).attach.image
              (fun k ↦ ⟨k.val, by have := Finset.mem_range.mp k.property; omega⟩) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hs; exact ⟨s.val, hs, Fin.ext rfl⟩
          · rintro ⟨k, hk, hEq⟩; have := congrArg Fin.val hEq; dsimp at this; omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦
          Subtype.ext (congrArg Fin.val h)), Finset.card_attach, Finset.card_range]
      omega
  have hlen_le : k0 ≤ m := by
    calc k0 ≤ L0.length := List.length_filter_le _ _
      _ = m := by simp [L0]
  have hfilt_eq : L0.filter (fun x ↦ decide (x ≠ 0)) = L0.take k0 := by
    have h1 : L0 = L0.take k0 ++ L0.drop k0 := (List.take_append_drop k0 L0).symm
    conv_lhs => rw [h1, List.filter_append]
    have ht : (L0.take k0).filter (fun x ↦ decide (x ≠ 0)) = L0.take k0 := by
      refine List.filter_eq_self.mpr fun a ha ↦ ?_
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_take]
      have hlt : idx < m := by
        have : idx < (L0.take k0).length := hidx
        simp only [List.length_take, L0, List.length_ofFn] at this; omega
      have hlt_k0 : idx < k0 := by
        have : idx < (L0.take k0).length := hidx
        simp only [List.length_take] at this; omega
      simp only [L0, List.getElem_ofFn]
      exact decide_eq_true ((hpos_iff ⟨idx, hlt⟩).mpr hlt_k0)
    have hd : (L0.drop k0).filter (fun x ↦ decide (x ≠ 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
      rw [List.getElem_drop]
      have hlt : k0 + idx < m := by
        have : idx < (L0.drop k0).length := hidx
        simp only [List.length_drop, L0, List.length_ofFn] at this; omega
      simp only [L0, List.getElem_ofFn]
      have h0 : f ⟨k0 + idx, hlt⟩ = 0 := by
        by_contra hne
        have hlt' : (⟨k0 + idx, hlt⟩ : Fin m).val < k0 := (hpos_iff ⟨k0 + idx, hlt⟩).mp hne
        dsimp only at hlt'; omega
      simp [h0]
    rw [ht, hd, List.append_nil]
  refine List.ext_getElem (by
      have hL0len : L0.length = m := by simp [L0]
      rw [hL0len, List.length_append, List.length_replicate]
      -- Fold `(L0.filter ...).length` into `k0` so `omega` sees `k0 ≤ m`.
      change m = k0 + (m - k0); omega) fun k hk1 hk2 ↦ ?_
  have hkm : k < m := by simpa [L0] using hk1
  by_cases hk : k < k0
  · rw [List.getElem_append_left hk]
    have hget_f : (L0.filter (fun x ↦ decide (x ≠ 0)))[k]'hk = (L0.take k0)[k]'(by
        rw [List.length_take]; omega) := by congr 1
    rw [hget_f, List.getElem_take]
  · rw [List.getElem_append_right (Nat.le_of_not_lt hk), List.getElem_replicate]
    simp only [L0, List.getElem_ofFn]
    by_contra hne
    have hlt' : (⟨k, hkm⟩ : Fin m).val < k0 := (hpos_iff ⟨k, hkm⟩).mp hne
    dsimp only at hlt'; omega

private theorem partitionToWeight_right_inv {m r : ℕ} (μ : domNonnegSumFinset m r) :
    (⟨partitionToWeight (weightToPartition μ), partitionToWeight_mem _⟩ :
      domNonnegSumFinset m r) = μ := by
  apply Subtype.ext; funext j
  have hmem := mem_domNonnegSumFinset.mp μ.property
  let f : Fin m → ℕ := fun k ↦ (μ.val k).toNat
  have hf_anti : Antitone f := by
    intro a b hab
    have hab' : a.val ≤ b.val := hab
    have hle : μ.val b ≤ μ.val a := by
      have : ∀ d : ℕ, ∀ (k : ℕ) (hk1 : k + d < m),
          μ.val ⟨k + d, hk1⟩ ≤ μ.val ⟨k, by omega⟩ := by
        intro d
        induction d with
        | zero => intro k _; exact le_rfl
        | succ d ih =>
          intro k hk1
          exact le_trans (hmem.left ⟨k + d, by omega⟩) (ih k (by omega))
      have h := this (b.val - a.val) a.val (by have := b.isLt; omega)
      have hb_eq : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin m) = b :=
        Fin.ext (by dsimp only; omega)
      have ha_eq : (⟨a.val, by have := a.isLt; omega⟩ : Fin m) = a := Fin.ext rfl
      rwa [hb_eq, ha_eq] at h
    exact Int.toNat_le_toNat hle
  let L0 : List ℕ := List.ofFn f
  let ms : Multiset ℕ := (Finset.univ.val.map f).filter (· ≠ 0)
  have hms_eq : ms = ((L0.filter (fun x ↦ decide (x ≠ 0))) : Multiset ℕ) := by
    rw [show ms = (Finset.univ.val.map f).filter (· ≠ 0) from rfl,
      multiset_map_univ_eq_ofFn, multiset_filter_coe_ne_zero]
  have hfilt_sorted : (L0.filter (fun x ↦ decide (x ≠ 0))).Pairwise (· ≥ ·) := by
    refine List.Pairwise.filter _ ?_
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [L0, List.getElem_ofFn]
    exact hf_anti (Fin.mk_le_mk.mpr (le_of_lt hab))
  have hsort_eq : ms.sort (· ≥ ·) = L0.filter (fun x ↦ decide (x ≠ 0)) := by
    have hperm : (ms.sort (· ≥ ·)).Perm (L0.filter (fun x ↦ decide (x ≠ 0))) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hms_eq]
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h2 h1)
      (Multiset.pairwise_sort ms (· ≥ ·)) hfilt_sorted hperm
  -- Unfold `partitionToWeight` and `weightToPartition` in terms of `ms`.
  change ((ms.sort (· ≥ ·)).getD j.val 0 : ℤ) = μ.val j
  rw [hsort_eq]
  have hprefix : L0 = L0.filter (fun x ↦ decide (x ≠ 0)) ++
      List.replicate (m - (L0.filter (fun x ↦ decide (x ≠ 0))).length) 0 :=
    antitone_ofFn_eq_filter_append_replicate hf_anti
  have hget : (L0.filter (fun x ↦ decide (x ≠ 0))).getD j.val 0 = f j := by
    have hlen : L0.length = m := by simp [L0]
    have hflen : (L0.filter (fun x ↦ decide (x ≠ 0))).length ≤ m :=
      hlen ▸ List.length_filter_le _ _
    have hEq := congrArg (fun l : List ℕ ↦ l[j.val]?) hprefix
    rw [List.getElem?_eq_getElem (by omega)] at hEq
    simp only [L0, List.getElem_ofFn] at hEq
    by_cases hj : j.val < (L0.filter (fun x ↦ decide (x ≠ 0))).length
    · rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj] at hEq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact (Option.some.inj hEq).symm
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at hEq
      have hrep : (List.replicate (m - (L0.filter (fun x ↦ decide (x ≠ 0))).length) 0)[
          j.val - (L0.filter (fun x ↦ decide (x ≠ 0))).length]? = some 0 := by
        rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; omega), List.getElem_replicate]
      rw [hrep] at hEq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
      exact (Option.some.inj hEq).symm
  rw [hget]
  exact Int.toNat_of_nonneg (hmem.right.left j)

/-- Explicit bijection between partitions of `r` with at most `m` parts and dominant nonnegative
`gl_m`-weights of sum `r`. -/
def partitionBoundedEquivDomNonneg (m r : ℕ) :
    PartitionBounded m r ≃ domNonnegSumFinset m r :=
  { toFun := fun p ↦ ⟨partitionToWeight p, partitionToWeight_mem p⟩
    invFun := weightToPartition
    left_inv := partitionToWeight_left_inv
    right_inv := partitionToWeight_right_inv }

theorem card_partitionBounded_eq_card_domNonneg (m r : ℕ) :
    Fintype.card (PartitionBounded m r) = (domNonnegSumFinset m r).card := by
  simpa using Fintype.card_congr (partitionBoundedEquivDomNonneg m r)

/-- If `μ ∈ domNonnegSumFinset m r`, then `dominatedFinset μ ⊆ nonnegSumFinset m r`. -/
theorem dominatedFinset_subset_nonnegSumFinset {m r : ℕ} {μ : GlWeight m}
    (hμ : μ ∈ domNonnegSumFinset m r) :
    dominatedFinset μ ⊆ nonnegSumFinset m r := by
  intro ν hν
  have hdom := (mem_dominatedFinset μ).mp hν
  have hμ_mem := mem_domNonnegSumFinset.mp hμ
  rw [mem_nonnegSumFinset]
  refine ⟨fun j ↦ ?_, (weightSum_eq_of_dominates hdom).trans hμ_mem.right.right⟩
  rcases hdom with ⟨σ, hdomσ, ⟨k, hk⟩⟩
  have hne_m : 0 < m := Nat.pos_of_ne_zero (fun hm ↦ Fin.elim0 (hm ▸ j))
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast_le : μ last ≤ (ν ∘ σ) last := by
    have hval := congrFun hk last
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    have hsum_nonpos : (∑ i : Fin (m - 1), (k i : ℤ) * simpleRoot i last) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hi1 : last.val ≠ i.val := by dsimp [last]; omega
      simp only [simpleRoot, hi1, ↓reduceIte]
      split_ifs
      · nlinarith
      · simp
    omega
  have hmono : ∀ a b : Fin m, a.val ≤ b.val → (ν ∘ σ) b ≤ (ν ∘ σ) a := by
    intro a b hab
    have : ∀ d : ℕ, ∀ (t : ℕ) (ht : t + d < m),
        (ν ∘ σ) ⟨t + d, ht⟩ ≤ (ν ∘ σ) ⟨t, by omega⟩ := by
      intro d
      induction d with
      | zero => intro t _; exact le_rfl
      | succ d ih =>
        intro t ht
        exact le_trans (hdomσ ⟨t + d, by omega⟩) (ih t (by omega))
    have h := this (b.val - a.val) a.val (by have := b.isLt; omega)
    have hb_eq : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin m) = b :=
      Fin.ext (by dsimp only; omega)
    have ha_eq : (⟨a.val, by have := a.isLt; omega⟩ : Fin m) = a := Fin.ext rfl
    rwa [hb_eq, ha_eq] at h
  have hj_eq : ν j = (ν ∘ σ) (σ.symm j) := by simp
  rw [hj_eq]
  exact le_trans (hμ_mem.right.left last)
    (le_trans hlast_le (hmono (σ.symm j) last (by dsimp [last]; omega)))

/-- Transitivity of `dominatedFinset`: if `μ ∈ dominatedFinset lam` and `IsDominant μ`, then
`dominatedFinset μ ⊆ dominatedFinset lam`. -/
theorem dominatedFinset_subset_dominatedFinset {m : ℕ} {lam μ : GlWeight m}
    (hμ : μ ∈ dominatedFinset lam) (hdom : IsDominant μ) :
    dominatedFinset μ ⊆ dominatedFinset lam := by
  intro ν hν
  rw [mem_dominatedFinset] at hμ hν ⊢
  rcases hμ with ⟨σ₁, hdom₁, ⟨k₁, hk₁⟩⟩
  rcases hν with ⟨σ₂, hdom₂, ⟨k₂, hk₂⟩⟩
  have hμ_eq : μ ∘ σ₁ = μ := by
    have hmono : ∀ (f : GlWeight m), IsDominant f → Antitone f := fun f hf a b hab ↦ by
      have hab' : a.val ≤ b.val := hab
      have : ∀ d : ℕ, ∀ (t : ℕ) (ht : t + d < m), f ⟨t + d, ht⟩ ≤ f ⟨t, by omega⟩ := by
        intro d
        induction d with
        | zero => intro t _; exact le_rfl
        | succ d ih =>
          intro t ht
          exact le_trans (hf ⟨t + d, by omega⟩) (ih t (by omega))
      have h := this (b.val - a.val) a.val (by have := b.isLt; omega)
      have hb_eq : (⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩ : Fin m) = b :=
        Fin.ext (by dsimp only; omega)
      have ha_eq : (⟨a.val, by have := a.isLt; omega⟩ : Fin m) = a := Fin.ext rfl
      rwa [hb_eq, ha_eq] at h
    have hanti1 : Antitone μ := hmono μ hdom
    have hanti2 : Antitone (μ ∘ σ₁) := hmono (μ ∘ σ₁) hdom₁
    have hlist_eq : (List.ofFn μ) = (List.ofFn (μ ∘ σ₁)) := by
      have hperm : (List.ofFn (μ ∘ σ₁)).Perm (List.ofFn μ) := by
        rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
        have hfin : ((List.finRange m).map σ₁).Perm (List.finRange m) := by
          rw [List.perm_ext_iff_of_nodup (List.Nodup.map σ₁.injective (List.nodup_finRange m))
            (List.nodup_finRange m)]
          intro x
          simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
          exact ⟨σ₁.symm x, by simp⟩
        exact hfin.map μ
      have hp1 : (List.ofFn μ).Pairwise (· ≥ ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.getElem_ofFn]
        exact hanti1 (Fin.mk_le_mk.mpr (le_of_lt hab))
      have hp2 : (List.ofFn (μ ∘ σ₁)).Pairwise (· ≥ ·) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        simp only [List.getElem_ofFn]
        exact hanti2 (Fin.mk_le_mk.mpr (le_of_lt hab))
      exact (List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ le_antisymm h2 h1) hp2 hp1 hperm).symm
    funext j
    have h := congrArg (fun l : List ℤ ↦ l[j.val]?) hlist_eq
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at h
    exact h.symm
  rw [hμ_eq] at hk₁
  refine ⟨σ₂, hdom₂, ⟨fun i ↦ k₁ i + k₂ i, ?_⟩⟩
  rw [hk₁, hk₂]
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]
  ring

theorem DotAlgRing.restrictFinset_comp {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S₁ S₂ S₃ : Finset (GlWeight m)} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) :
    (DotAlgRing.restrictFinset (R := R) u h₁₂).comp (DotAlgRing.restrictFinset u h₂₃) =
      DotAlgRing.restrictFinset u (h₁₂.trans h₂₃) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext; funext g
  cases g with
  | idemp ν =>
    -- Unfold `AlgHom.comp` and `FreeAlgebra.ι` generators to `idemp u ν`.
    change DotAlgRing.restrictFinset u h₁₂ (DotAlgRing.restrictFinset u h₂₃ (idemp u ν)) =
      DotAlgRing.restrictFinset u (h₁₂.trans h₂₃) (idemp u ν)
    rw [DotAlgRing.restrictFinset_idemp, DotAlgRing.restrictFinset_idemp]
    by_cases h1 : ν.val ∈ S₁
    · have h2 : ν.val ∈ S₂ := h₁₂ h1
      simp only [h1, h2, ↓reduceDIte, DotAlgRing.restrictFinset_idemp]
    · by_cases h2 : ν.val ∈ S₂
      · simp only [h1, h2, ↓reduceDIte, DotAlgRing.restrictFinset_idemp]
      · simp only [h1, h2, ↓reduceDIte, map_zero]
  | genE i =>
    -- Unfold `AlgHom.comp` and `FreeAlgebra.ι` generators to `genE u i`.
    change DotAlgRing.restrictFinset u h₁₂ (DotAlgRing.restrictFinset u h₂₃ (genE u i)) =
      DotAlgRing.restrictFinset u (h₁₂.trans h₂₃) (genE u i)
    simp
  | genF i =>
    -- Unfold `AlgHom.comp` and `FreeAlgebra.ι` generators to `genF u i`.
    change DotAlgRing.restrictFinset u h₁₂ (DotAlgRing.restrictFinset u h₂₃ (genF u i)) =
      DotAlgRing.restrictFinset u (h₁₂.trans h₂₃) (genF u i)
    simp

end PartitionWeightEquiv

end Papers.arxiv_1210_6437
