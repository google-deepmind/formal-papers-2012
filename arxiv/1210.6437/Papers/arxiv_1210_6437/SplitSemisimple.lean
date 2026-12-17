/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SimultaneousDensity

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Modules over products of endomorphism algebras

General facts about a split semisimple algebra, in the form of a product
`∀ i, Module.End K (M i)` of endomorphism algebras of vector spaces, and about its modules. None
of this is specific to the paper.

* `single_one_mem_of_apply_ne_zero`: a two-sided ideal of a product of rings which contains an
  element with nonzero `i`-th component contains the `i`-th central idempotent, if the `i`-th
  factor is simple.
* `apply_single_one_eq_zero`: if `A ≃ ∀ i, R i` acts on `V`, the factor `R i` is simple, and
  `p : A` has nonzero `i`-th component and `p * x` kills `v : V` for every `x`, then the `i`-th
  central idempotent kills `v`.
* `exists_linearEquiv_directSum_tensorProduct`: the bimodule decomposition
  `V ≃ ⨁ i, M i ⊗ N i` for commuting actions of `∀ i, Module.End K (M i)` and
  `∀ i, Module.End K (N i)` on `V`, given a common fixed vector of the two `i`-th central
  idempotents for every `i` and the equality of dimensions.
* `eq_of_injective_of_piLsmul_surjective`: if an algebra `H` acts on a family of nonzero modules
  `S i` and maps onto `∀ i, Module.End K (S i)`, then the `S i` are pairwise non-isomorphic.
  (That each `S i` is simple with only scalar endomorphisms is
  `Module.isSchurSplit_iff_lsmul_surjective`.)
* `endCentralizerEquivPiEnd`: for `V ≃ ⨁ i, M i ⊗ S i` with pairwise non-isomorphic Schur-split
  simple `H`-modules `S i`, the commutant of `H` in `Module.End K V` is `∀ i, Module.End K (M i)`.
* `bijective_of_linearEquiv_directSum_tensorProduct`: the double centralizer property for a
  bimodule decomposition `V ≃ ⨁ i, WA i ⊗ WB i` over two products of endomorphism algebras.

## Relation to TauCeti

`TauCeti.endAlgEquivPiEnd` (`TauCeti.RingTheory.Semisimple.IsotypicTensor`) identifies
`Module.End A M` with `Π j, Module.End k (S j →ₗ[A] M)` for a semisimple module `M` over an
algebra over an algebraically closed field `k`. `endCentralizerEquivPiEnd` is the same
identification over an arbitrary field, with `IsAlgClosed k` replaced by the hypothesis that each
`S i` is Schur-split, with the multiplicity spaces `M i` and the decomposition
`V ≃ ⨁ i, M i ⊗ S i` given as data, and with the equivalence computed by
`endCentralizerEquivPiEnd_apply` in terms of that decomposition; it applies to fields that are
not algebraically closed, such as `ℚ(q)`. Likewise `TauCeti.toModuleEnd_moduleEnd_bijective`
(`TauCeti.RingTheory.Semisimple.DoubleCentralizer`) is the double centralizer theorem for a
faithful semisimple module, whereas `bijective_of_linearEquiv_directSum_tensorProduct` has an
explicit bimodule decomposition as its hypothesis in place of semisimplicity and faithfulness.
-/

public noncomputable section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_1210_6437

/-! ### Two-sided ideals of a product of rings with a simple factor -/

section TwoSidedIdeal

variable {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Ring (R i)]

/-- A two-sided ideal of a product of rings which contains an element with nonzero `i`-th
component contains the `i`-th central idempotent `Pi.single i 1`, if the `i`-th factor is a simple
ring. -/
theorem single_one_mem_of_apply_ne_zero (I : TwoSidedIdeal (∀ i, R i)) {p : ∀ i, R i} (hp : p ∈ I)
    {i : ι} [IsSimpleRing (R i)] (hi : p i ≠ 0) : Pi.single i 1 ∈ I := by
  -- The preimage of `I` under the inclusion `Pi.single i` of the `i`-th factor.
  let J : TwoSidedIdeal (R i) := .mk' {r | Pi.single i r ∈ I} (by simp [I.zero_mem])
    (fun hx hy ↦ by simpa [Pi.single_add] using I.add_mem hx hy)
    (fun hx ↦ by simpa [Pi.single_neg] using I.neg_mem hx)
    (fun {x y} hy ↦ by simpa [Pi.single_mul] using I.mul_mem_left (Pi.single i x) _ hy)
    (fun {x y} hx ↦ by simpa [Pi.single_mul] using I.mul_mem_right _ (Pi.single i y) hx)
  have hpJ : p i ∈ J := by
    simpa [J, ← Pi.single_mul_right] using I.mul_mem_right p (Pi.single i 1) hp
  simpa [J] using IsSimpleRing.one_mem_of_ne_zero_mem J hi hpJ

/-- Let `A ≃ ∀ i, R i` be a product of rings acting on `V` through `ρ`, with `R i` simple. If
`p : A` has nonzero `i`-th component and `ρ (p * x) v = 0` for every `x : A`, then the `i`-th
central idempotent of `A` kills `v`. -/
theorem apply_single_one_eq_zero {K A V : Type*} [CommRing K] [Ring A] [Algebra K A]
    [∀ i, Algebra K (R i)] [AddCommGroup V] [Module K V] (e : A ≃ₐ[K] ∀ i, R i)
    (ρ : A →ₐ[K] Module.End K V) {v : V} {p : A} (hp : ∀ x, ρ (p * x) v = 0) {i : ι}
    [IsSimpleRing (R i)] (hi : e p i ≠ 0) : ρ (e.symm (Pi.single i 1)) v = 0 := by
  -- The annihilator of the submodule generated by `v`, a two-sided ideal.
  let I : TwoSidedIdeal A := .mk' {a | ∀ x, ρ (a * x) v = 0} (by simp)
    (fun ha hb x ↦ by simp only [add_mul, map_add, LinearMap.add_apply, ha x, hb x, add_zero])
    (fun ha x ↦ by simp only [neg_mul, map_neg, LinearMap.neg_apply, ha x, neg_zero])
    (fun {a b} hb x ↦ by
      rw [mul_assoc, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hb x, map_zero])
    (fun {a b} ha x ↦ by rw [mul_assoc]; exact ha _)
  have hpI : e p ∈ I.comap e.symm := by
    simpa [TwoSidedIdeal.mem_comap, I] using hp
  have h := single_one_mem_of_apply_ne_zero _ hpI hi
  rw [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_mk'] at h
  simpa using h 1

end TwoSidedIdeal

/-! ### The bimodule decomposition for commuting actions of two products of endomorphism algebras -/

section Bimodule

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
  {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] {V : Type*} [AddCommGroup V] [Module K V]

/-- The element of `∀ j, Module.End K (M j)` whose `i`-th component is the rank one map
`z ↦ φ z • x` and whose other components vanish, as a linear function of `x`. -/
def singleSmulRight (i : ι) (φ : Module.Dual K (M i)) : M i →ₗ[K] ∀ j, Module.End K (M j) :=
  LinearMap.single K (fun j ↦ Module.End K (M j)) i ∘ₗ LinearMap.smulRightₗ φ

/-- `singleSmulRight i φ x` has `i`-th component the rank one map `z ↦ φ z • x`. -/
theorem singleSmulRight_apply (i : ι) (φ : Module.Dual K (M i)) (x : M i) :
    singleSmulRight i φ x = Pi.single i (φ.smulRight x) := by rfl

/-- Left multiplication by `a` acts on the vector `x` of the rank one map `z ↦ φ z • x`. -/
theorem mul_singleSmulRight (a : ∀ j, Module.End K (M j)) (i : ι) (φ : Module.Dual K (M i))
    (x : M i) : a * singleSmulRight i φ x = singleSmulRight i φ (a i x) := by
  rw [singleSmulRight_apply, singleSmulRight_apply, ← Pi.single_mul_right]
  congr 1
  ext z
  simp

/-- The `i`-th central idempotent is the sum of the rank one idempotents of a basis of `M i`. -/
theorem sum_singleSmulRight_coord {i : ι} {κ : Type*} [Fintype κ] (b : Module.Basis κ K (M i)) :
    ∑ k, singleSmulRight i (b.coord k) (b k) = Pi.single i 1 := by
  calc ∑ k, singleSmulRight i (b.coord k) (b k)
      = Pi.single i (∑ k, (b.coord k).smulRight (b k)) :=
        (map_sum (AddMonoidHom.single (fun j ↦ Module.End K (M j)) i) _ _).symm
    _ = Pi.single i 1 := congrArg _ (by ext z; simp [b.sum_repr])

/-- The tensor product of the rank one maps `z ↦ b.coord k z • x` and `z ↦ c.coord l z • y` sends
`t` to its coordinate at `(k, l)` in the tensor product basis times `x ⊗ y`. -/
theorem map_coord_smulRight_coord_smulRight {κ κ' P Q P' Q' : Type*} [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q] [AddCommGroup P'] [Module K P'] [AddCommGroup Q'] [Module K Q']
    (b : Module.Basis κ K P) (c : Module.Basis κ' K Q) (kl : κ × κ') (x : P') (y : Q')
    (t : P ⊗[K] Q) :
    TensorProduct.map ((b.coord kl.fst).smulRight x) ((c.coord kl.snd).smulRight y) t =
      (b.tensorProduct c).repr t kl • x ⊗ₜ[K] y := by
  induction t with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, Finsupp.add_apply, add_smul]
  | tmul m n =>
    rw [TensorProduct.map_tmul, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.coord_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, TensorProduct.smul_tmul_smul, smul_eq_mul,
      mul_comm]

variable (ρ : (∀ i, Module.End K (M i)) →ₐ[K] Module.End K V)
  (σ : (∀ i, Module.End K (N i)) →ₐ[K] Module.End K V)

/-- For commuting actions `ρ` and `σ` of `∀ j, Module.End K (M j)` and `∀ j, Module.End K (N j)`
on `V`, linear forms `φ` on `M i` and `ψ` on `N i`, and `u : V`: the linear map
`M i ⊗ N i → V` sending `x ⊗ y` to the image of `u` under the rank one maps `z ↦ φ z • x` and
`z ↦ ψ z • y` of the `i`-th factors. -/
def blockMap (i : ι) (φ : Module.Dual K (M i)) (ψ : Module.Dual K (N i)) (u : V) :
    M i ⊗[K] N i →ₗ[K] V :=
  TensorProduct.lift <| LinearMap.mk₂ K
    (fun x y ↦ ρ (singleSmulRight i φ x) (σ (singleSmulRight i ψ y) u))
    (by simp) (by simp) (by simp) (by simp)

variable {ρ σ}

/-- `blockMap` on a pure tensor. -/
theorem blockMap_tmul (i : ι) (φ : Module.Dual K (M i)) (ψ : Module.Dual K (N i)) (u : V)
    (x : M i) (y : N i) :
    blockMap ρ σ i φ ψ u (x ⊗ₜ y) = ρ (singleSmulRight i φ x) (σ (singleSmulRight i ψ y) u) := by
  rfl

/-- `blockMap` intertwines the two actions with the actions on the tensor factors. -/
theorem apply_apply_blockMap (hcomm : ∀ a b, Commute (ρ a) (σ b)) (a : ∀ j, Module.End K (M j))
    (b : ∀ j, Module.End K (N j)) (i : ι) (φ : Module.Dual K (M i)) (ψ : Module.Dual K (N i))
    (u : V) (t : M i ⊗[K] N i) :
    ρ a (σ b (blockMap ρ σ i φ ψ u t)) =
      blockMap ρ σ i φ ψ u (TensorProduct.map (a i) (b i) t) := by
  induction t with
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul x y =>
    have h : ρ (singleSmulRight i φ x) (σ b (σ (singleSmulRight i ψ y) u)) =
        σ b (ρ (singleSmulRight i φ x) (σ (singleSmulRight i ψ y) u)) :=
      congrArg (· (σ (singleSmulRight i ψ y) u)) (hcomm (singleSmulRight i φ x) b).eq
    rw [TensorProduct.map_tmul, blockMap_tmul, blockMap_tmul, ← h, ← mul_singleSmulRight,
      ← mul_singleSmulRight, map_mul, map_mul]
    rfl

/-- A `blockMap` which is nonzero on some pure tensor is injective. -/
theorem blockMap_injective [∀ i, FiniteDimensional K (M i)] [∀ i, FiniteDimensional K (N i)]
    (hcomm : ∀ a b, Commute (ρ a) (σ b)) {i : ι} {φ : Module.Dual K (M i)}
    {ψ : Module.Dual K (N i)} {u : V} {x : M i} {y : N i}
    (h : blockMap ρ σ i φ ψ u (x ⊗ₜ y) ≠ 0) : Function.Injective (blockMap ρ σ i φ ψ u) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.finBasis K (M i)
  let c := Module.finBasis K (N i)
  refine (b.tensorProduct c).repr.injective (Finsupp.ext fun kl ↦ ?_)
  have h0 := apply_apply_blockMap hcomm (singleSmulRight i (b.coord kl.fst) x)
    (singleSmulRight i (c.coord kl.snd) y) i φ ψ u t
  simp only [singleSmulRight_apply, Pi.single_eq_same] at h0
  rw [ht, map_zero, map_zero, map_coord_smulRight_coord_smulRight, map_smul] at h0
  simpa [h] using h0.symm

/-- A nonzero vector fixed by the `i`-th central idempotents of both actions is not killed by
every `blockMap` of the `i`-th factors. -/
theorem exists_blockMap_tmul_ne_zero [∀ i, FiniteDimensional K (M i)]
    [∀ i, FiniteDimensional K (N i)] {i : ι} {v : V} (hv : v ≠ 0)
    (hρ : ρ (Pi.single i 1) v = v) (hσ : σ (Pi.single i 1) v = v) :
    ∃ (φ : Module.Dual K (M i)) (ψ : Module.Dual K (N i)) (x : M i) (y : N i),
      blockMap ρ σ i φ ψ v (x ⊗ₜ y) ≠ 0 := by
  by_contra! h
  let b := Module.finBasis K (M i)
  let c := Module.finBasis K (N i)
  apply hv
  calc v = ρ (Pi.single i 1) (σ (Pi.single i 1) v) := by rw [hσ, hρ]
    _ = ∑ k, ∑ l, blockMap ρ σ i (b.coord k) (c.coord l) v (b k ⊗ₜ c l) := by
      simp only [← sum_singleSmulRight_coord b, ← sum_singleSmulRight_coord c, map_sum,
        LinearMap.sum_apply, blockMap_tmul]
      exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ h _ _ _ _

/-- **Bimodule decomposition, injective form.** Let `∀ i, Module.End K (M i)` and
`∀ i, Module.End K (N i)` act on `V` by commuting actions `ρ` and `σ`, with all `M i` and `N i`
finite dimensional. If for every `i` some nonzero vector is fixed by the `i`-th central idempotents
of both algebras, then `⨁ i, M i ⊗ N i` embeds in `V` compatibly with the two actions. -/
theorem exists_injective_directSum_tensorProduct [∀ i, FiniteDimensional K (M i)]
    [∀ i, FiniteDimensional K (N i)] (hcomm : ∀ a b, Commute (ρ a) (σ b))
    (v : ι → V) (hv : ∀ i, v i ≠ 0) (hρ : ∀ i, ρ (Pi.single i 1) (v i) = v i)
    (hσ : ∀ i, σ (Pi.single i 1) (v i) = v i) :
    ∃ Ψ : (⨁ i, M i ⊗[K] N i) →ₗ[K] V, Function.Injective Ψ ∧ ∀ a b z,
      ρ a (σ b (Ψ z)) = Ψ (DirectSum.lmap (fun i ↦ TensorProduct.map (a i) (b i)) z) := by
  choose φ ψ x y hne using fun i ↦ exists_blockMap_tmul_ne_zero (hv i) (hρ i) (hσ i)
  let Ψ : (⨁ i, M i ⊗[K] N i) →ₗ[K] V :=
    DirectSum.toModule K ι V fun i ↦ blockMap ρ σ i (φ i) (ψ i) (v i)
  have hΨ : ∀ a b z,
      ρ a (σ b (Ψ z)) = Ψ (DirectSum.lmap (fun i ↦ TensorProduct.map (a i) (b i)) z) := by
    intro a b z
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | of i t =>
      rw [DirectSum.lmap_of]
      simp only [Ψ, ← DirectSum.lof_eq_of K, DirectSum.toModule_lof]
      exact apply_apply_blockMap hcomm a b i _ _ _ t
  refine ⟨Ψ, (injective_iff_map_eq_zero Ψ).mpr fun z hz ↦ DFinsupp.ext fun i ↦ ?_, hΨ⟩
  -- Apply the `i`-th central idempotent of the first algebra to isolate the `i`-th summand.
  have hi : DirectSum.lmap (fun j ↦ TensorProduct.map
      ((Pi.single i 1 : ∀ j, Module.End K (M j)) j) ((1 : ∀ j, Module.End K (N j)) j)) z =
      DirectSum.lof K ι (fun j ↦ M j ⊗[K] N j) i (z i) := by
    refine DFinsupp.ext fun j ↦ ?_
    rw [DirectSum.lmap_apply, DirectSum.lof_eq_of]
    obtain rfl | hj := eq_or_ne j i
    · rw [Pi.single_eq_same, DirectSum.of_eq_same, Pi.one_apply, Module.End.one_eq_id,
        Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply]
    · rw [Pi.single_eq_of_ne hj, DirectSum.of_eq_of_ne _ _ _ hj, TensorProduct.map_zero_left,
        LinearMap.zero_apply]
  have h := hΨ (Pi.single i 1) 1 z
  rw [hz, map_zero, map_zero, hi, DirectSum.toModule_lof] at h
  exact blockMap_injective hcomm (hne i) (h.symm.trans (map_zero _).symm)

/-- **Bimodule decomposition for commuting actions of two split semisimple algebras.** Let
`∀ i, Module.End K (M i)` and `∀ i, Module.End K (N i)` act on a finite dimensional space `V` by
commuting actions `ρ` and `σ`, over a finite index type. If for every `i` some nonzero vector is
fixed by the `i`-th central idempotents of both algebras, and
`∑ i, dim (M i) * dim (N i) = dim V`, then `V ≃ ⨁ i, M i ⊗ N i`, with the first algebra acting on
the left tensor factors and the second on the right tensor factors. -/
theorem exists_linearEquiv_directSum_tensorProduct [Fintype ι] [FiniteDimensional K V]
    [∀ i, FiniteDimensional K (M i)] [∀ i, FiniteDimensional K (N i)]
    (hcomm : ∀ a b, Commute (ρ a) (σ b)) (v : ι → V) (hv : ∀ i, v i ≠ 0)
    (hρ : ∀ i, ρ (Pi.single i 1) (v i) = v i) (hσ : ∀ i, σ (Pi.single i 1) (v i) = v i)
    (hdim : ∑ i, Module.finrank K (M i) * Module.finrank K (N i) = Module.finrank K V) :
    ∃ e : V ≃ₗ[K] ⨁ i, M i ⊗[K] N i,
      (∀ a w i, e (ρ a w) i = LinearMap.rTensor (N i) (a i) (e w i)) ∧
      (∀ b w i, e (σ b w) i = LinearMap.lTensor (M i) (b i) (e w i)) := by
  obtain ⟨Ψ, hinj, hΨ⟩ := exists_injective_directSum_tensorProduct hcomm v hv hρ hσ
  have hfin : Module.finrank K (⨁ i, M i ⊗[K] N i) = Module.finrank K V := by
    simp_rw [Module.finrank_directSum, Module.finrank_tensorProduct, hdim]
  let e := (LinearEquiv.ofBijective Ψ
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩).symm
  have he : ∀ a b w,
      e (ρ a (σ b w)) = DirectSum.lmap (fun i ↦ TensorProduct.map (a i) (b i)) (e w) := by
    intro a b w
    obtain ⟨z, rfl⟩ := e.symm.surjective w
    rw [e.apply_symm_apply]
    exact e.symm.injective ((e.symm_apply_apply _).trans (hΨ a b z))
  refine ⟨e, fun a w i ↦ ?_, fun b w i ↦ ?_⟩
  · simpa [LinearMap.rTensor_def, Module.End.one_eq_id] using
      congrArg (· i) (he a 1 w)
  · simpa [LinearMap.lTensor_def, Module.End.one_eq_id] using
      congrArg (· i) (he 1 b w)

end Bimodule

/-! ### The factors of a split semisimple algebra are pairwise non-isomorphic -/

section NonIsomorphic

variable {K H : Type*} [CommSemiring K] [Semiring H] [Algebra K H] {ι : Type*} {S : ι → Type*}
  [∀ i, AddCommMonoid (S i)] [∀ i, Module K (S i)] [∀ i, Module H (S i)]
  [∀ i, IsScalarTower K H (S i)]

/-- If an algebra `H` acts on modules `S i` so that the product action
`H → ∀ i, Module.End K (S i)` is surjective, then there is no injective `H`-linear map from a
nonzero `S i` to `S j` for `i ≠ j`. In particular nonzero `S i` are pairwise non-isomorphic. -/
theorem eq_of_injective_of_piLsmul_surjective (hsurj : Function.Surjective (Algebra.piLsmul K H S))
    {i j : ι} [Nontrivial (S i)] (f : S i →ₗ[H] S j) (hf : Function.Injective f) : i = j := by
  classical
  by_contra hij
  obtain ⟨w, hw⟩ := exists_ne (0 : S i)
  obtain ⟨c, hc⟩ := hsurj (Pi.single i 1)
  have hi : c • w = w := by
    simpa [Algebra.piLsmul_apply] using congrArg (· i w) hc
  have hj : c • f w = 0 := by
    simpa [Algebra.piLsmul_apply, Pi.single_eq_of_ne (Ne.symm hij)] using congrArg (· j (f w)) hc
  exact hw (hf (by rw [map_zero, ← hi, map_smul, hj]))

end NonIsomorphic

/-! ### Equivariant maps between tensor products with Schur-split simple modules

General linear algebra over a field `K`: for `K`-spaces `M`, `M'` and modules `S`, `S'` over a
`K`-algebra `H`, a `K`-linear map `M ⊗ S → M' ⊗ S'` commuting with the action of `H` on the right
factors vanishes when `S` and `S'` are non-isomorphic simple modules, and is of the form
`f ⊗ id` when `S = S'` is Schur-split. -/

section SchurTensor

variable {K : Type*} [Field K] {H : Type*} [Ring H] [Algebra K H]
  {M M' S S' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M']
  [AddCommGroup S] [Module K S] [Module H S] [IsScalarTower K H S]
  [AddCommGroup S'] [Module K S'] [Module H S'] [IsScalarTower K H S']

/-- Tensoring with a nonzero vector is injective. -/
private theorem tmul_right_cancel {s₀ : S} (hs₀ : s₀ ≠ 0) {y₁ y₂ : M}
    (h : y₁ ⊗ₜ[K] s₀ = y₂ ⊗ₜ[K] s₀) : y₁ = y₂ := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hs₀
  simpa [hφ] using congrArg (fun t ↦ TensorProduct.rid K M (LinearMap.lTensor M φ t)) h

/-- Contraction `ψ ⊗ id : M ⊗ S → S` of the left tensor factor against a functional. -/
private def contractLeft (ψ : M →ₗ[K] K) : M ⊗[K] S →ₗ[K] S :=
  (TensorProduct.lid K S).toLinearMap ∘ₗ LinearMap.rTensor S ψ

@[simp]
private theorem contractLeft_tmul (ψ : M →ₗ[K] K) (x : M) (s : S) :
    contractLeft ψ (x ⊗ₜ[K] s) = ψ x • s := by
  simp [contractLeft]

/-- Contraction of the left factor commutes with the action of `H` on the right factor. -/
private theorem contractLeft_lTensor_lsmul (ψ : M →ₗ[K] K) (h : H) (t : M ⊗[K] S) :
    contractLeft ψ (LinearMap.lTensor M (Algebra.lsmul K K S h) t) = h • contractLeft ψ t := by
  induction t with
  | tmul x s =>
    rw [LinearMap.lTensor_tmul, contractLeft_tmul, contractLeft_tmul, Algebra.lsmul_coe, smul_comm]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]

/-- A tensor in `M ⊗ S` vanishes as soon as all its contractions against functionals on `M`
vanish. -/
private theorem eq_zero_of_forall_contractLeft {t : M ⊗[K] S}
    (h : ∀ ψ : M →ₗ[K] K, contractLeft ψ t = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K M
  have hcoord : ∀ (t : M ⊗[K] S) i,
      TensorProduct.equivFinsuppOfBasisLeft b t i = contractLeft (b.coord i) t := by
    intro t i
    induction t with
    | tmul x s => simp
    | add a c ha hc => simp only [map_add, Finsupp.add_apply, ha, hc]
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i ↦ ?_)
  rw [hcoord, h, map_zero, Finsupp.zero_apply]

variable (T : M ⊗[K] S →ₗ[K] M' ⊗[K] S')
  (hT : ∀ (h : H) (t : M ⊗[K] S), T (LinearMap.lTensor M (Algebra.lsmul K K S h) t) =
    LinearMap.lTensor M' (Algebra.lsmul K K S' h) (T t))

/-- For an `H`-equivariant `T : M ⊗ S → M' ⊗ S'`, a vector `x : M` and a functional `ψ` on `M'`,
the `H`-linear map `s ↦ (ψ ⊗ id) (T (x ⊗ s))`. -/
private def slice (x : M) (ψ : M' →ₗ[K] K) : S →ₗ[H] S' where
  toFun s := contractLeft ψ (T (x ⊗ₜ[K] s))
  map_add' s₁ s₂ := by rw [TensorProduct.tmul_add, map_add, map_add]
  map_smul' h s := by
    have hs := hT h (x ⊗ₜ[K] s)
    simp only [LinearMap.lTensor_tmul, Algebra.lsmul_coe] at hs
    rw [hs, contractLeft_lTensor_lsmul, RingHom.id_apply]

include hT in
/-- An `H`-equivariant map `M ⊗ S → M' ⊗ S'` vanishes when the simple modules `S` and `S'` are
not isomorphic. -/
private theorem eq_zero_of_not_nonempty_linearEquiv [IsSimpleModule H S] [IsSimpleModule H S']
    (hne : ¬ Nonempty (S ≃ₗ[H] S')) : T = 0 := by
  refine TensorProduct.ext' fun x s ↦ ?_
  rw [LinearMap.zero_apply]
  refine eq_zero_of_forall_contractLeft fun ψ ↦ ?_
  exact LinearMap.congr_fun
    (TauCeti.hom_eq_zero_of_isEmpty_linearEquiv (not_nonempty_iff.mp hne) (slice T hT x ψ)) s

/-- An `H`-equivariant map `M ⊗ S → M' ⊗ S` with `S` Schur-split is `f ⊗ id` for a linear map
`f : M → M'`. -/
private theorem exists_eq_rTensor (hS : Module.IsSchurSplit K H S)
    (T : M ⊗[K] S →ₗ[K] M' ⊗[K] S)
    (hT : ∀ (h : H) (t : M ⊗[K] S), T (LinearMap.lTensor M (Algebra.lsmul K K S h) t) =
      LinearMap.lTensor M' (Algebra.lsmul K K S h) (T t)) :
    ∃ f : M →ₗ[K] M', T = LinearMap.rTensor S f := by
  have := hS.nontrivial
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hs₀
  refine ⟨(TensorProduct.rid K M').toLinearMap ∘ₗ LinearMap.lTensor M' φ ∘ₗ T ∘ₗ
    (TensorProduct.mk K M S).flip s₀, TensorProduct.ext' fun x s ↦ ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_contractLeft fun ψ ↦ ?_
  obtain ⟨c, hc⟩ := hS.algebraMap_end_surjective (slice T hT x ψ)
  have hslice : ∀ s, contractLeft ψ (T (x ⊗ₜ[K] s)) = c • s := fun s ↦
    (LinearMap.congr_fun hc s).symm
  have hswap : ∀ t : M' ⊗[K] S,
      ψ (TensorProduct.rid K M' (LinearMap.lTensor M' φ t)) = φ (contractLeft ψ t) := by
    intro t
    induction t with
    | tmul y u => simp [mul_comm]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [map_sub, hslice, LinearMap.rTensor_tmul, contractLeft_tmul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  rw [hswap, hslice, map_smul, hφ, smul_eq_mul, mul_one, sub_self]

end SchurTensor

/-! ### The centralizer of a multiplicity-free bimodule decomposition -/

section CentralizerDecomposition

variable {K : Type*} [Field K] {H : Type*} [Ring H] [Algebra K H] {ι : Type*}
  {V : Type*} [AddCommGroup V] [Module K V] [Module H V] [IsScalarTower K H V]
  (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
  (S : ι → Type*) [∀ i, AddCommGroup (S i)] [∀ i, Module K (S i)] [∀ i, Module H (S i)]
  [∀ i, IsScalarTower K H (S i)]

/-- The algebra homomorphism sending a family `f` to the block-diagonal endomorphism of
`⨁ i, M i ⊗ S i` acting by `f i ⊗ id` on the `i`-th summand. -/
private def blockDiagonal [DecidableEq ι] :
    (∀ i, Module.End K (M i)) →ₐ[K] Module.End K (⨁ i, M i ⊗[K] S i) where
  toFun f := DirectSum.lmap fun i ↦ LinearMap.rTensor (S i) (f i)
  map_one' := DirectSum.linearMap_ext K fun i ↦ TensorProduct.ext' fun x s ↦ by simp
  map_mul' f g := DirectSum.linearMap_ext K fun i ↦ TensorProduct.ext' fun x s ↦ by simp
  map_zero' := DirectSum.linearMap_ext K fun i ↦ TensorProduct.ext' fun x s ↦ by simp
  map_add' f g := DirectSum.linearMap_ext K fun i ↦ TensorProduct.ext' fun x s ↦ by simp
  commutes' c := DirectSum.linearMap_ext K fun i ↦ TensorProduct.ext' fun x s ↦ by
    simp [← TensorProduct.smul_tmul']

section

variable (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i)
  (he_H : ∀ (h : H) (v : V) (i : ι),
    e (h • v) i = (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h)) (e v i))

open scoped Classical in
/-- Block-diagonal endomorphisms of `V ≃ ⨁ i, M i ⊗ S i` commute with the action of `H` on the
right tensor factors. -/
private def endCentralizerHom : (∀ i : ι, Module.End K (M i)) →ₐ[K]
    Subalgebra.centralizer K (Set.range (Algebra.lsmul K K V (A := H))) :=
  AlgHom.codRestrict ((e.symm.conjAlgEquiv K).toAlgHom.comp (blockDiagonal M S)) _ fun f ↦ by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨h, rfl⟩
    refine LinearMap.ext fun v ↦ e.injective (DFinsupp.ext fun i ↦ ?_)
    simp only [blockDiagonal, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
      AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearEquiv.conjAlgEquiv_apply, mul_apply_eq_comp, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      Algebra.lsmul_coe, he_H, DirectSum.lmap_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      LinearMap.rTensor_comp_lTensor]

private theorem endCentralizerHom_apply (f : ∀ i : ι, Module.End K (M i)) (v : V) :
    e ((endCentralizerHom M S e he_H f).val v) =
      DirectSum.lmap (fun i ↦ LinearMap.rTensor (S i) (f i)) (e v) :=
  e.apply_symm_apply _

include he_H in
private theorem endCentralizerHom_injective (hS_simp : ∀ i, IsSimpleModule H (S i)) :
    Function.Injective (endCentralizerHom M S e he_H) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro f hf
  funext i
  have := (hS_simp i).nontrivial
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S i)
  refine LinearMap.ext fun x ↦ tmul_right_cancel (K := K) hs₀ ?_
  have h := endCentralizerHom_apply M S e he_H f
    (e.symm (DirectSum.of (fun k ↦ M k ⊗[K] S k) i (x ⊗ₜ[K] s₀)))
  rw [hf, e.apply_symm_apply, DirectSum.lmap_of] at h
  have hi := congrArg (fun z : ⨁ k, M k ⊗[K] S k ↦ z i) h
  simpa [DirectSum.of_eq_same] using hi.symm

include he_H in
private theorem endCentralizerHom_surjective (hS_simp : ∀ i, IsSimpleModule H (S i))
    (hS_split : ∀ i, Module.IsSchurSplit K H (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≃ₗ[H] S j) → i = j) :
    Function.Surjective (endCentralizerHom M S e he_H) := by
  classical
  rintro ⟨T, hT⟩
  rw [Subalgebra.mem_centralizer_iff] at hT
  have hcomm : ∀ (h : H) (v : V), T (h • v) = h • T v := fun h v ↦
    (LinearMap.congr_fun (hT _ ⟨h, rfl⟩) v).symm
  -- The matrix coefficients of `T` with respect to the decomposition `e`.
  let B (i j : ι) : M i ⊗[K] S i →ₗ[K] M j ⊗[K] S j :=
    DirectSum.component K ι _ j ∘ₗ e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap ∘ₗ
      DirectSum.lof K ι (fun k ↦ M k ⊗[K] S k) i
  have hB_apply : ∀ i j t,
      B i j t = e (T (e.symm (DirectSum.of (fun k ↦ M k ⊗[K] S k) i t))) j := fun _ _ _ ↦ rfl
  have hB : ∀ i j (h : H) (t : M i ⊗[K] S i),
      B i j (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h) t) =
        LinearMap.lTensor (M j) (Algebra.lsmul K K (S j) h) (B i j t) := by
    intro i j h t
    have hof : e.symm (DirectSum.of (fun k ↦ M k ⊗[K] S k) i
          (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h) t)) =
        h • e.symm (DirectSum.of (fun k ↦ M k ⊗[K] S k) i t) := by
      refine e.injective (DFinsupp.ext fun k ↦ ?_)
      rw [e.apply_symm_apply, he_H, e.apply_symm_apply]
      by_cases hik : i = k
      · subst hik
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hik), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hik),
          map_zero]
    rw [hB_apply, hB_apply, hof, hcomm, he_H]
  have hoff : ∀ i j, i ≠ j → B i j = 0 := fun i j hij ↦
    have := hS_simp i
    have := hS_simp j
    eq_zero_of_not_nonempty_linearEquiv (B i j) (hB i j) fun hiso ↦ hij (hS_ne i j hiso)
  choose f hf using fun i ↦ exists_eq_rTensor (hS_split i) (B i i) (hB i i)
  refine ⟨f, Subtype.ext (LinearMap.ext fun v ↦ e.injective ?_)⟩
  rw [endCentralizerHom_apply]
  obtain ⟨z, rfl⟩ := e.symm.surjective v
  rw [e.apply_symm_apply]
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i t =>
    refine DFinsupp.ext fun j ↦ ?_
    rw [DirectSum.lmap_of, ← hB_apply]
    by_cases hij : i = j
    · subst hij
      rw [DirectSum.of_eq_same, hf]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij), hoff i j hij, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

end

/-- In a decomposition `V ≃ ⨁ i, M i ⊗ S i` of a finite-dimensional space, the multiplicity
space `M i` of a nonzero `S i` is finite-dimensional. -/
theorem finiteDimensional_of_linearEquiv_directSum_tensor [FiniteDimensional K V]
    (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i) (i : ι) [Nontrivial (S i)] :
    FiniteDimensional K (M i) := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S i)
  refine FiniteDimensional.of_injective (e.symm.toLinearMap ∘ₗ
    DirectSum.lof K ι (fun k ↦ M k ⊗[K] S k) i ∘ₗ (TensorProduct.mk K (M i) (S i)).flip s₀)
    fun x y h ↦ tmul_right_cancel (K := K) hs₀ ?_
  simpa using DirectSum.of_injective (β := fun k ↦ M k ⊗[K] S k) i (e.symm.injective h)

/-- Given a `K`-vector space `V` decomposed as `⨁ i, M i ⊗_K S i` where the `S i` are pairwise
non-isomorphic Schur-split simple `H`-modules and `H` acts on the right tensor factors, the
`H`-centralizer of `V` is isomorphic as a `K`-algebra to `∀ i, End_K(M i)`. -/
def endCentralizerEquivPiEnd (hS_simp : ∀ i, IsSimpleModule H (S i))
    (hS_split : ∀ i, Module.IsSchurSplit K H (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≃ₗ[H] S j) → i = j)
    (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i)
    (he_H : ∀ (h : H) (v : V) (i : ι),
      e (h • v) i = (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h)) (e v i)) :
    (∀ i : ι, Module.End K (M i)) ≃ₐ[K]
      Subalgebra.centralizer K (Set.range (Algebra.lsmul K K V (A := H))) :=
  AlgEquiv.ofBijective (endCentralizerHom M S e he_H)
    ⟨endCentralizerHom_injective M S e he_H hS_simp,
     endCentralizerHom_surjective M S e he_H hS_simp hS_split hS_ne⟩

/-- `endCentralizerEquivPiEnd` sends a family `f` to the endomorphism acting on the `i`-th summand
$M_i \otimes S_i$ as $f_i \otimes \mathrm{id}$. -/
theorem endCentralizerEquivPiEnd_apply (hS_simp : ∀ i, IsSimpleModule H (S i))
    (hS_split : ∀ i, Module.IsSchurSplit K H (S i))
    (hS_ne : ∀ i j, Nonempty (S i ≃ₗ[H] S j) → i = j)
    (e : V ≃ₗ[K] ⨁ i : ι, M i ⊗[K] S i)
    (he_H : ∀ (h : H) (v : V) (i : ι),
      e (h • v) i = (LinearMap.lTensor (M i) (Algebra.lsmul K K (S i) h)) (e v i))
    (f : ∀ i : ι, Module.End K (M i)) (v : V) (i : ι) :
    e ((endCentralizerEquivPiEnd M S hS_simp hS_split hS_ne e he_H f).val v) i =
      LinearMap.rTensor (S i) (f i) (e v i) :=
  DFunLike.congr_fun (endCentralizerHom_apply M S e he_H f v) i

end CentralizerDecomposition

/-! ### The double centralizer property -/

section DoubleCentralizer

/-- **Double centralizer property of a bimodule decomposition.** Let `A` and `B` be products of
endomorphism algebras of the spaces `WA i` and of the nonzero finite dimensional spaces `WB i`. If
`V ≃ ⨁ i, WA i ⊗ WB i` compatibly with an action of `B` on `V` and with a homomorphism `Φ` from
`A` to the commutant of `B`, then `Φ` is bijective. -/
theorem bijective_of_linearEquiv_directSum_tensorProduct {K : Type*} [Field K]
    {A B V : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    {ι : Type*}
    (WA WB : ι → Type*)
    [∀ i, AddCommGroup (WA i)] [∀ i, Module K (WA i)]
    [∀ i, AddCommGroup (WB i)] [∀ i, Module K (WB i)] [∀ i, FiniteDimensional K (WB i)]
    [∀ i, Nontrivial (WB i)]
    (eA : A ≃ₐ[K] ∀ i : ι, Module.End K (WA i))
    (eB : B ≃ₐ[K] ∀ i : ι, Module.End K (WB i))
    (ρB : B →ₐ[K] Module.End K V)
    (Φ : A →ₐ[K] Subalgebra.centralizer K (Set.range ρB))
    (e : V ≃ₗ[K] ⨁ i : ι, WA i ⊗[K] WB i)
    (heA : ∀ (a : A) (v : V) (i : ι), e ((Φ a).val v) i = LinearMap.rTensor (WB i) (eA a i) (e v i))
    (heB : ∀ (b : B) (v : V) (i : ι), e (ρB b v) i = LinearMap.lTensor (WA i) (eB b i) (e v i)) :
    Function.Bijective Φ := by
  -- `V` and the `WB i` are `B`-modules through `ρB` and the components of `eB`.
  let _ : Module B V := Module.compHom V ρB.toRingHom
  let _ : IsScalarTower K B V := ⟨fun c b v ↦ congrArg (· v) (map_smul ρB c b)⟩
  let _ : ∀ i, Module B (WB i) := fun i ↦
    Module.compHom (WB i)
      ((Pi.evalAlgHom K (fun j ↦ Module.End K (WB j)) i).comp eB.toAlgHom).toRingHom
  let _ : ∀ i, IsScalarTower K B (WB i) := fun i ↦
    ⟨fun c b x ↦ congrArg (fun f ↦ f i x) (map_smul eB c b)⟩
  have hsurj : Function.Surjective (Algebra.piLsmul K B WB) := eB.surjective
  have hsplit : ∀ i, Module.IsSchurSplit K B (WB i) := fun i ↦
    Module.isSchurSplit_iff_lsmul_surjective.mpr ((Function.surjective_eval i).comp hsurj)
  let eCent := endCentralizerEquivPiEnd WA WB (fun i ↦ (hsplit i).isSimpleModule) hsplit
    (fun i j ⟨f⟩ ↦ eq_of_injective_of_piLsmul_surjective hsurj f.toLinearMap f.injective) e heB
  have hEq : ∀ a : A, (Φ a).val = (eCent (eA a)).val := fun a ↦
    LinearMap.ext fun v ↦ e.injective <| DFinsupp.ext fun i ↦
      (heA a v i).trans (endCentralizerEquivPiEnd_apply WA WB _ hsplit _ e heB (eA a) v i).symm
  refine ⟨fun a₁ a₂ h ↦ eA.injective (eCent.injective (Subtype.ext ?_)), fun T ↦ ?_⟩
  · rw [← hEq, ← hEq, h]
  · obtain ⟨g, hg⟩ := eCent.surjective ⟨T.val, T.property⟩
    exact ⟨eA.symm g, Subtype.ext (by rw [hEq, eA.apply_symm_apply, hg])⟩

end DoubleCentralizer

end Papers.arxiv_1210_6437
