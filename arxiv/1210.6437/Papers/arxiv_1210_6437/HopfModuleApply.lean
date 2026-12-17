/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Algebra.Category.FiniteHopfModuleCat.Pivotal

/-!
# Elementwise computation in `FiniteHopfModuleCat`

Morphisms of `TauCeti.FiniteHopfModuleCat k H` are computed on vectors through `f.hom.hom`. This
file provides the vectors and the rewriting rules for doing so with `simp` and `rw`.

The carrier of a tensor product `M ⊗ N` is definitionally `BialgebraModule.Tensor k H M N`, the
carrier of the unit object is `BialgebraModule.Trivial k H` and the carrier of a right dual is
`BialgebraModule.Dual k H M`, but only after unfolding the monoidal structure of a full
subcategory, and the scalar action of `k` on a carrier is restricted from `H` rather than the
native action of these modules. The operations below are therefore typed by the objects of the
category:

* `FiniteHopfModuleCat.tmul m n : ↑(M ⊗ N)`, the pure tensor, which is `k`-linear in each
  argument (`tmulLeft`, `tmulRight`);
* `FiniteHopfModuleCat.unitEquiv k H : ↑(𝟙_ _) ≃ₗ[k] k`, the coordinate on the unit object;
* `FiniteHopfModuleCat.rightDualEquiv M : ↑(Mᘁ) ≃ₗ[k] Module.Dual k M`, the pairing of the right
  dual with the module.

The `simp` lemmas are scoped to this namespace (`open scoped FiniteHopfModuleCat`).

## Relation to TauCeti

`TauCeti.Algebra.Category.FiniteHopfModuleCat.{Monoidal, RightRigid, Pivotal}` compute the
structure morphisms on the pure tensors `BialgebraModule.tmul k H m n`, with the coordinates
`BialgebraModule.trivialEquiv k H` and `BialgebraModule.dualEquiv k H M` of the native carriers.
This file adds the following.

* The three operations above, whose types mention only objects of the category, with their
  linearity over the base field `k` for the action restricted from `H` (`smul_tmul`, `tmul_smul`,
  `tmulLeft`, `tmulRight`, and the `k`-linear equivalences `unitEquiv`, `rightDualEquiv`,
  `tmulEquiv`).
* Evaluation of composites, sums, differences, negatives, scalar multiples and finite sums of
  morphisms on vectors (`comp_hom_hom_apply` and the lemmas after it), and `homOfLinearMap`.
* Extensionality on pure tensors of three-fold tensor products and on basis vectors
  (`tmul_tmul_hom_ext`, `tmul_tmul_right_hom_ext`, `hom_ext_basis`, `tmul_hom_ext_basis`,
  `tmul_tmul_hom_ext_basis`, `rightDual_ext_basis`), and the bases `tmulBasis` and
  `rightDualBasis`.
* The coevaluation in a basis, `coevaluation_apply`, and the values of the double dual comparison
  `TauCeti.FiniteHopfModuleCat.unitEvalIso` (`unitEvalIso_inv_hom_hom_apply`,
  `unitEvalIso_hom_whiskerRight_comp_evaluation_apply`,
  `coevaluation_comp_whiskerLeft_unitEvalIso_inv_apply`).

The operations are definitions rather than notation for TauCeti's. The vector
`BialgebraModule.tmul k H m n` has type `BialgebraModule.Tensor k H M N`, whose action of `k` is
the native one of the tensor product, while the carrier `↑(M ⊗ N)` carries the action of `k`
restricted from `H`. The two actions agree, but only after unfolding the instances, so
`c • BialgebraModule.tmul k H m n` is not of the form to which `hom_hom_smul` or `map_smul` for a
`k`-linear map out of `↑(M ⊗ N)` applies. The same holds for `BialgebraModule.trivialEquiv` and
`BialgebraModule.dualEquiv`, which are `k`-linear for the native actions.

The remaining lemmas are TauCeti's, restated for the operations above so that they belong to the
scoped `simp` set; each is proved by the TauCeti lemma named here.

* `tmul_hom_ext` is `tensor_ext`;
* `tensorHom_hom_hom_tmul`, `whiskerLeft_hom_hom_tmul`, `whiskerRight_hom_hom_tmul` are
  `tensorHom_tmul`, `whiskerLeft_tmul`, `whiskerRight_tmul`;
* `associator_hom_hom_hom_tmul`, `associator_inv_hom_hom_tmul` are `associator_hom_tmul`,
  `associator_inv_tmul`;
* `leftUnitor_hom_hom_hom_tmul`, `leftUnitor_inv_hom_hom_apply`, `rightUnitor_hom_hom_hom_tmul`,
  `rightUnitor_inv_hom_hom_apply` are `leftUnitor_hom_tmul`, `leftUnitor_inv_apply`,
  `rightUnitor_hom_tmul`, `rightUnitor_inv_apply`;
* `evaluation_hom_hom_tmul` is `evaluation_tmul`;
* `rightDualEquiv_rightAdjointMate_apply` is `dualEquiv_rightAdjointMate_apply`;
* `rightDualEquiv_unitEvalIso_hom_apply` is `dualEquiv_unitEvalIso_hom_apply`;
* `unitEquiv_smul`, `rightDualEquiv_smul_apply` are `BialgebraModule.trivialEquiv_smul`,
  `BialgebraModule.dualEquiv_smul_apply`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory ExactPairing
open scoped TensorProduct
open TauCeti TauCeti.FiniteHopfModuleCat

namespace Papers.arxiv_1210_6437.FiniteHopfModuleCat

universe u v

section Bialgebra

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
variable {M M' N N' P X : FiniteHopfModuleCat k H}

/-! ### Morphisms on vectors -/

/-- The identity morphism fixes every vector. -/
@[scoped simp↓]
theorem id_hom_hom_apply (m : M) : (𝟙 M : M ⟶ M).hom.hom m = m := rfl

/-- A composite of morphisms acts on vectors by composition. -/
@[scoped simp↓]
theorem comp_hom_hom_apply (f : M ⟶ N) (g : N ⟶ P) (m : M) :
    (f ≫ g).hom.hom m = g.hom.hom (f.hom.hom m) := rfl

/-- A sum of morphisms acts on vectors pointwise. -/
@[scoped simp↓]
theorem add_hom_hom_apply (f g : M ⟶ N) (m : M) :
    (f + g).hom.hom m = f.hom.hom m + g.hom.hom m := rfl

/-- A difference of morphisms acts on vectors pointwise. -/
@[scoped simp↓]
theorem sub_hom_hom_apply (f g : M ⟶ N) (m : M) :
    (f - g).hom.hom m = f.hom.hom m - g.hom.hom m := rfl

/-- The negative of a morphism acts on vectors pointwise. -/
@[scoped simp↓]
theorem neg_hom_hom_apply (f : M ⟶ N) (m : M) : (-f).hom.hom m = -f.hom.hom m := rfl

/-- The zero morphism sends every vector to zero. -/
@[scoped simp↓]
theorem zero_hom_hom_apply (m : M) : (0 : M ⟶ N).hom.hom m = 0 := rfl

/-- A scalar multiple of a morphism acts on vectors pointwise. -/
@[scoped simp↓]
theorem smul_hom_hom_apply (c : k) (f : M ⟶ N) (m : M) :
    (c • f).hom.hom m = c • f.hom.hom m := rfl

/-- A finite sum of morphisms acts on vectors pointwise. -/
@[scoped simp↓]
theorem sum_hom_hom_apply {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (m : M) :
    (∑ i ∈ s, f i).hom.hom m = ∑ i ∈ s, (f i).hom.hom m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- A morphism commutes with scalar multiplication by the base field. -/
theorem hom_hom_smul (f : M ⟶ N) (c : k) (m : M) : f.hom.hom (c • m) = c • f.hom.hom m :=
  f.hom.hom.map_smul_of_tower c m

/-- The inverse of an isomorphism undoes it on vectors. -/
@[scoped simp]
theorem inv_hom_hom_hom_hom_apply (e : M ≅ N) (m : M) :
    e.inv.hom.hom (e.hom.hom.hom m) = m := by
  rw [← comp_hom_hom_apply, e.hom_inv_id, id_hom_hom_apply]

/-- An isomorphism undoes its inverse on vectors. -/
@[scoped simp]
theorem hom_hom_hom_inv_hom_hom_apply (e : M ≅ N) (n : N) :
    e.hom.hom.hom (e.inv.hom.hom n) = n := by
  rw [← comp_hom_hom_apply, e.inv_hom_id, id_hom_hom_apply]

/-! ### Pure tensors -/

/-- The pure tensor `m ⊗ n` as a vector of the tensor product object `M ⊗ N`. -/
def tmul (m : M) (n : N) : ↑(M ⊗ N) := BialgebraModule.tmul k H m n

/-- The pure tensor of the tensor product object is the pure tensor of
`BialgebraModule.Tensor`. -/
theorem tmul_def (m : M) (n : N) : tmul m n = BialgebraModule.tmul k H m n := (rfl)

/-- Pure tensors are additive in the first factor. -/
@[scoped simp]
theorem add_tmul (m m' : M) (n : N) : tmul (m + m') n = tmul m n + tmul m' n :=
  BialgebraModule.add_tmul k H m m' n

/-- Pure tensors are additive in the second factor. -/
@[scoped simp]
theorem tmul_add (m : M) (n n' : N) : tmul m (n + n') = tmul m n + tmul m n' :=
  BialgebraModule.tmul_add k H m n n'

/-- A zero first factor gives the zero tensor. -/
@[scoped simp]
theorem zero_tmul (n : N) : tmul (0 : M) n = 0 :=
  BialgebraModule.zero_tmul k H n

/-- A zero second factor gives the zero tensor. -/
@[scoped simp]
theorem tmul_zero (m : M) : tmul m (0 : N) = 0 :=
  BialgebraModule.tmul_zero k H m

/-- Pure tensors commute with negation in the first factor. -/
@[scoped simp]
theorem neg_tmul (m : M) (n : N) : tmul (-m) n = -tmul m n :=
  BialgebraModule.neg_tmul k H m n

/-- Pure tensors commute with negation in the second factor. -/
@[scoped simp]
theorem tmul_neg (m : M) (n : N) : tmul m (-n) = -tmul m n :=
  BialgebraModule.tmul_neg k H m n

/-- Pure tensors distribute over finite sums in the first factor. -/
theorem sum_tmul {ι : Type*} (s : Finset ι) (m : ι → M) (n : N) :
    tmul (∑ i ∈ s, m i) n = ∑ i ∈ s, tmul (m i) n :=
  BialgebraModule.sum_tmul k H s m n

/-- Pure tensors distribute over finite sums in the second factor. -/
theorem tmul_sum {ι : Type*} (s : Finset ι) (m : M) (n : ι → N) :
    tmul m (∑ i ∈ s, n i) = ∑ i ∈ s, tmul m (n i) :=
  BialgebraModule.tmul_sum k H s m n

/-- Pure tensors commute with scalars of the base field in the first factor. -/
@[scoped simp]
theorem smul_tmul (c : k) (m : M) (n : N) : tmul (c • m) n = c • tmul m n := by
  -- The base field acts on the carrier of `M ⊗ N` through `algebraMap k H`.
  change BialgebraModule.tmul k H (c • m) n = algebraMap k H c • BialgebraModule.tmul k H m n
  rw [algebraMap_smul, BialgebraModule.smul_tmul']

/-- Pure tensors commute with scalars of the base field in the second factor. -/
@[scoped simp]
theorem tmul_smul (c : k) (m : M) (n : N) : tmul m (c • n) = c • tmul m n := by
  -- The base field acts on the carrier of `M ⊗ N` through `algebraMap k H`.
  change BialgebraModule.tmul k H m (c • n) = algebraMap k H c • BialgebraModule.tmul k H m n
  rw [algebraMap_smul, BialgebraModule.tmul_smul]

/-- The pure tensor `m ⊗ n` as a `k`-linear map in `m`, for a fixed vector `n`. -/
def tmulRight (n : N) : M →ₗ[k] ↑(M ⊗ N) where
  toFun m := tmul m n
  map_add' m m' := add_tmul m m' n
  map_smul' c m := smul_tmul c m n

/-- `tmulRight n` sends `m` to `m ⊗ n`. -/
@[scoped simp]
theorem tmulRight_apply (n : N) (m : M) : tmulRight n m = tmul m n := (rfl)

/-- The pure tensor `m ⊗ n` as a `k`-linear map in `n`, for a fixed vector `m`. -/
def tmulLeft (m : M) : N →ₗ[k] ↑(M ⊗ N) where
  toFun n := tmul m n
  map_add' n n' := tmul_add m n n'
  map_smul' c n := tmul_smul c m n

/-- `tmulLeft m` sends `n` to `m ⊗ n`. -/
@[scoped simp]
theorem tmulLeft_apply (m : M) (n : N) : tmulLeft m n = tmul m n := (rfl)

/-- The `k`-linear map underlying a morphism. -/
def linearMap (f : M ⟶ N) : M →ₗ[k] N := f.hom.hom.restrictScalars k

/-- The `k`-linear map underlying a morphism has the same values. -/
@[scoped simp]
theorem linearMap_apply (f : M ⟶ N) (m : M) : linearMap f m = f.hom.hom m := (rfl)

/-- Morphisms out of a tensor product are determined by their values on pure tensors. -/
theorem tmul_hom_ext {f g : M ⊗ N ⟶ X}
    (h : ∀ (m : M) (n : N), f.hom.hom (tmul m n) = g.hom.hom (tmul m n)) : f = g :=
  tensor_ext h

/-- Morphisms out of `(M ⊗ N) ⊗ P` are determined by their values on pure tensors. -/
theorem tmul_tmul_hom_ext {f g : (M ⊗ N) ⊗ P ⟶ X}
    (h : ∀ (m : M) (n : N) (p : P),
      f.hom.hom (tmul (tmul m n) p) = g.hom.hom (tmul (tmul m n) p)) : f = g := by
  refine hom_ext (BialgebraModule.Tensor.ext fun x p ↦ ?_)
  induction x using BialgebraModule.Tensor.inductionOn with
  | htmul m n => exact h m n p
  | hadd x y hx hy =>
    rw [BialgebraModule.add_tmul, map_add, map_add, hx, hy]

/-- Morphisms out of `M ⊗ (N ⊗ P)` are determined by their values on pure tensors. -/
theorem tmul_tmul_right_hom_ext {f g : M ⊗ (N ⊗ P) ⟶ X}
    (h : ∀ (m : M) (n : N) (p : P),
      f.hom.hom (tmul m (tmul n p)) = g.hom.hom (tmul m (tmul n p))) : f = g := by
  refine hom_ext (BialgebraModule.Tensor.ext fun m x ↦ ?_)
  induction x using BialgebraModule.Tensor.inductionOn with
  | htmul n p => exact h m n p
  | hadd x y hx hy =>
    rw [BialgebraModule.tmul_add, map_add, map_add, hx, hy]

/-- Morphisms are equal if they agree on the vectors of a basis. -/
theorem hom_ext_basis {ι : Type*} (b : Module.Basis ι k M) {f g : M ⟶ X}
    (h : ∀ i, f.hom.hom (b i) = g.hom.hom (b i)) : f = g :=
  hom_ext <| LinearMap.ext fun m ↦ LinearMap.congr_fun
    (b.ext (f₁ := f.hom.hom.restrictScalars k) (f₂ := g.hom.hom.restrictScalars k) h) m

/-- A morphism agrees with a `k`-linear map if they agree on the vectors of a basis. -/
theorem hom_hom_apply_eq_of_basis {ι : Type*} (b : Module.Basis ι k M) (f : M ⟶ X)
    (g : M →ₗ[k] X) (h : ∀ i, f.hom.hom (b i) = g (b i)) (m : M) : f.hom.hom m = g m :=
  LinearMap.congr_fun (b.ext (f₁ := f.hom.hom.restrictScalars k) h) m

/-- Morphisms out of a tensor product are equal if they agree on the pure tensors of basis
vectors. -/
theorem tmul_hom_ext_basis {ι ι' : Type*} [Finite ι] [Finite ι'] (b : Module.Basis ι k M)
    (b' : Module.Basis ι' k N) {f g : M ⊗ N ⟶ X}
    (h : ∀ i j, f.hom.hom (tmul (b i) (b' j)) = g.hom.hom (tmul (b i) (b' j))) : f = g := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  refine tmul_hom_ext fun m n ↦ ?_
  rw [← b.sum_repr m, ← b'.sum_repr n]
  simp only [sum_tmul, tmul_sum, smul_tmul, tmul_smul, map_sum, hom_hom_smul, h]

/-- Morphisms out of `(M ⊗ N) ⊗ P` are equal if they agree on the pure tensors of basis
vectors. -/
theorem tmul_tmul_hom_ext_basis {ι ι' ι'' : Type*} [Finite ι] [Finite ι'] [Finite ι'']
    (b : Module.Basis ι k M) (b' : Module.Basis ι' k N) (b'' : Module.Basis ι'' k P)
    {f g : (M ⊗ N) ⊗ P ⟶ X}
    (h : ∀ i j l, f.hom.hom (tmul (tmul (b i) (b' j)) (b'' l)) =
      g.hom.hom (tmul (tmul (b i) (b' j)) (b'' l))) : f = g := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite ι'
  have := Fintype.ofFinite ι''
  refine tmul_tmul_hom_ext fun m n p ↦ ?_
  rw [← b.sum_repr m, ← b'.sum_repr n, ← b''.sum_repr p]
  simp only [sum_tmul, tmul_sum, smul_tmul, tmul_smul, map_sum, hom_hom_smul, h]

/-! ### Morphisms from `k`-linear maps -/

/-- The morphism with a given underlying `k`-linear map that commutes with the action of `H`. -/
def homOfLinearMap (f : M →ₗ[k] N) (hf : ∀ (h : H) (m : M), f (h • m) = h • f m) : M ⟶ N :=
  ObjectProperty.homMk (ModuleCat.ofHom { toFun := f, map_add' := f.map_add, map_smul' := hf })

/-- The morphism built from a `k`-linear map has the same values. -/
@[scoped simp↓]
theorem homOfLinearMap_hom_hom_apply (f : M →ₗ[k] N) (hf : ∀ (h : H) (m : M), f (h • m) = h • f m)
    (m : M) : (homOfLinearMap f hf).hom.hom m = f m := (rfl)

/-! ### Bases of tensor products -/

/-- The `k`-linear identification of the carrier of `M ⊗ N` with the tensor product of the
carriers. -/
def tmulEquiv (M N : FiniteHopfModuleCat k H) : ↑(M ⊗ N) ≃ₗ[k] M ⊗[k] N where
  toFun x := BialgebraModule.tensorEquiv k H M N x
  invFun y := (BialgebraModule.tensorEquiv k H M N).symm y
  map_add' x y := map_add (BialgebraModule.tensorEquiv k H M N) x y
  map_smul' c x := by
    -- The base field acts on the carrier of `M ⊗ N` through `algebraMap k H`.
    change BialgebraModule.tensorEquiv k H M N
      (algebraMap k H c • (x : BialgebraModule.Tensor k H M N)) = _
    rw [algebraMap_smul, map_smul]
    rfl
  left_inv x := (BialgebraModule.tensorEquiv k H M N).symm_apply_apply x
  right_inv y := (BialgebraModule.tensorEquiv k H M N).apply_symm_apply y

/-- The identification with the tensor product of the carriers preserves pure tensors. -/
@[scoped simp]
theorem tmulEquiv_tmul (m : M) (n : N) : tmulEquiv M N (tmul m n) = m ⊗ₜ[k] n :=
  BialgebraModule.tensorEquiv_tmul k H m n

/-- The basis of `M ⊗ N` formed by the pure tensors of basis vectors. -/
def tmulBasis {ι ι' : Type*} (b : Module.Basis ι k M) (b' : Module.Basis ι' k N) :
    Module.Basis (ι × ι') k ↑(M ⊗ N) :=
  (b.tensorProduct b').map (tmulEquiv M N).symm

/-- The vectors of `tmulBasis b b'` are the pure tensors `b i ⊗ b' j`. -/
@[scoped simp]
theorem tmulBasis_apply {ι ι' : Type*} (b : Module.Basis ι k M) (b' : Module.Basis ι' k N)
    (i : ι) (j : ι') : tmulBasis b b' (i, j) = tmul (b i) (b' j) := by
  rw [tmulBasis, Module.Basis.map_apply, Module.Basis.tensorProduct_apply,
    LinearEquiv.symm_apply_eq, tmulEquiv_tmul]

/-! ### The monoidal structure on pure tensors -/

/-- The tensor product of morphisms acts on pure tensors factorwise. -/
@[scoped simp]
theorem tensorHom_hom_hom_tmul (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N) :
    (f ⊗ₘ g).hom.hom (tmul m n) = tmul (f.hom.hom m) (g.hom.hom n) :=
  tensorHom_tmul f g m n

/-- Left whiskering acts on the right factor of a pure tensor. -/
@[scoped simp]
theorem whiskerLeft_hom_hom_tmul (g : N ⟶ N') (m : M) (n : N) :
    (M ◁ g).hom.hom (tmul m n) = tmul m (g.hom.hom n) :=
  whiskerLeft_tmul g m n

/-- Right whiskering acts on the left factor of a pure tensor. -/
@[scoped simp]
theorem whiskerRight_hom_hom_tmul (f : M ⟶ M') (m : M) (n : N) :
    (f ▷ N).hom.hom (tmul m n) = tmul (f.hom.hom m) n :=
  whiskerRight_tmul f m n

/-- The associator reassociates pure tensors. -/
@[scoped simp]
theorem associator_hom_hom_hom_tmul (m : M) (n : N) (p : P) :
    (α_ M N P).hom.hom.hom (tmul (tmul m n) p) = tmul m (tmul n p) :=
  associator_hom_tmul m n p

/-- The inverse associator reassociates pure tensors. -/
@[scoped simp]
theorem associator_inv_hom_hom_tmul (m : M) (n : N) (p : P) :
    (α_ M N P).inv.hom.hom (tmul m (tmul n p)) = tmul (tmul m n) p :=
  associator_inv_tmul m n p

/-! ### The unit object -/

variable (k H) in
/-- The coordinate on the unit object: its carrier is the base field. -/
def unitEquiv : ↑(𝟙_ (FiniteHopfModuleCat k H)) ≃ₗ[k] k where
  toFun r := BialgebraModule.trivialEquiv k H r
  invFun c := (BialgebraModule.trivialEquiv k H).symm c
  map_add' r s := map_add (BialgebraModule.trivialEquiv k H) r s
  map_smul' c r := by
    -- The base field acts on the carrier of the unit object through `algebraMap k H`.
    change BialgebraModule.trivialEquiv k H (algebraMap k H c • r) = _
    rw [BialgebraModule.trivialEquiv_smul, Bialgebra.counit_algebraMap]
    rfl
  left_inv r := (BialgebraModule.trivialEquiv k H).symm_apply_apply r
  right_inv c := (BialgebraModule.trivialEquiv k H).apply_symm_apply c

/-- The coordinate on the unit object is the coordinate of `BialgebraModule.Trivial`. -/
theorem unitEquiv_apply (r : ↑(𝟙_ (FiniteHopfModuleCat k H))) :
    unitEquiv k H r = BialgebraModule.trivialEquiv k H r := (rfl)

/-- The vector of the unit object with a given coordinate is that of
`BialgebraModule.Trivial`. -/
theorem unitEquiv_symm_apply (c : k) :
    (unitEquiv k H).symm c = (BialgebraModule.trivialEquiv k H).symm c := (rfl)

/-- An element of `H` acts on the unit object through the counit. -/
@[scoped simp]
theorem unitEquiv_smul (h : H) (r : ↑(𝟙_ (FiniteHopfModuleCat k H))) :
    unitEquiv k H (h • r) = Coalgebra.counit h * unitEquiv k H r :=
  BialgebraModule.trivialEquiv_smul k H h r

/-- The left unitor scales by the coordinate of the vector of the unit object. -/
@[scoped simp]
theorem leftUnitor_hom_hom_hom_tmul (r : ↑(𝟙_ (FiniteHopfModuleCat k H))) (m : M) :
    (λ_ M).hom.hom.hom (tmul r m) = unitEquiv k H r • m :=
  leftUnitor_hom_tmul r m

/-- The inverse left unitor inserts the vector of the unit object with coordinate `1`. -/
@[scoped simp↓]
theorem leftUnitor_inv_hom_hom_apply (m : M) :
    (λ_ M).inv.hom.hom m = tmul ((unitEquiv k H).symm 1) m :=
  leftUnitor_inv_apply m

/-- The right unitor scales by the coordinate of the vector of the unit object. -/
@[scoped simp]
theorem rightUnitor_hom_hom_hom_tmul (m : M) (r : ↑(𝟙_ (FiniteHopfModuleCat k H))) :
    (ρ_ M).hom.hom.hom (tmul m r) = unitEquiv k H r • m :=
  rightUnitor_hom_tmul m r

/-- The inverse right unitor inserts the vector of the unit object with coordinate `1`. -/
@[scoped simp↓]
theorem rightUnitor_inv_hom_hom_apply (m : M) :
    (ρ_ M).inv.hom.hom m = tmul m ((unitEquiv k H).symm 1) :=
  rightUnitor_inv_apply m

end Bialgebra

section Hopf

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]
variable {M N : FiniteHopfModuleCat k H}

/-! ### Right duals -/

/-- The pairing of the right dual `Mᘁ` with `M`: its carrier is the linear dual of `M`. -/
def rightDualEquiv (M : FiniteHopfModuleCat k H) :
    ↑(Mᘁ : FiniteHopfModuleCat k H) ≃ₗ[k] Module.Dual k M where
  toFun φ := BialgebraModule.dualEquiv k H M φ
  invFun ψ := (BialgebraModule.dualEquiv k H M).symm ψ
  map_add' φ ψ := map_add (BialgebraModule.dualEquiv k H M) φ ψ
  map_smul' c φ := by
    -- The base field acts on the carrier of the dual through `algebraMap k H`.
    let φ' : BialgebraModule.Dual k H M := φ
    change BialgebraModule.dualEquiv k H M (c • φ') = c • BialgebraModule.dualEquiv k H M φ'
    rw [map_smul]
  left_inv φ := (BialgebraModule.dualEquiv k H M).symm_apply_apply φ
  right_inv ψ := (BialgebraModule.dualEquiv k H M).apply_symm_apply ψ

/-- The pairing of the right dual is the pairing of `BialgebraModule.Dual`. -/
theorem rightDualEquiv_apply (φ : ↑(Mᘁ : FiniteHopfModuleCat k H)) :
    rightDualEquiv M φ = BialgebraModule.dualEquiv k H M φ := (rfl)

/-- An element of `H` acts on a functional by precomposition with the action of its
antipode. -/
@[scoped simp]
theorem rightDualEquiv_smul_apply (h : H) (φ : ↑(Mᘁ : FiniteHopfModuleCat k H)) (m : M) :
    rightDualEquiv M (h • φ) m = rightDualEquiv M φ (HopfAlgebra.antipode k h • m) :=
  BialgebraModule.dualEquiv_smul_apply k H M h φ m

/-- Vectors of the right dual are equal if they pair equally with every vector. -/
theorem rightDual_ext {φ ψ : ↑(Mᘁ : FiniteHopfModuleCat k H)}
    (h : ∀ m : M, rightDualEquiv M φ m = rightDualEquiv M ψ m) : φ = ψ :=
  (rightDualEquiv M).injective (LinearMap.ext h)

/-- Evaluation of the right dual applies the functional to the vector. -/
@[scoped simp]
theorem evaluation_hom_hom_tmul (φ : ↑(Mᘁ : FiniteHopfModuleCat k H)) (m : M) :
    (ε_ M Mᘁ).hom.hom (tmul φ m) = (unitEquiv k H).symm (rightDualEquiv M φ m) :=
  evaluation_tmul M φ m

/-- The right adjoint mate of a morphism is its transpose. -/
@[scoped simp]
theorem rightDualEquiv_rightAdjointMate_apply (f : M ⟶ N)
    (φ : ↑(Nᘁ : FiniteHopfModuleCat k H)) (m : M) :
    rightDualEquiv M ((fᘁ).hom.hom φ) m = rightDualEquiv N φ (f.hom.hom m) :=
  dualEquiv_rightAdjointMate_apply f φ m

/-- The basis of the right dual `Mᘁ` dual to a basis of `M`. -/
def rightDualBasis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι k M) :
    Module.Basis ι k ↑(Mᘁ : FiniteHopfModuleCat k H) :=
  b.dualBasis.map (rightDualEquiv M).symm

section RightDualBasis

variable {ι : Type*} [Finite ι] [DecidableEq ι] (b : Module.Basis ι k M)

/-- The pairing with a vector of the dual basis is the corresponding coordinate. -/
theorem rightDualEquiv_rightDualBasis (i : ι) :
    rightDualEquiv M (rightDualBasis b i) = b.coord i := by
  rw [rightDualBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.coe_dualBasis]

/-- The dual basis pairs with the basis by the Kronecker delta. -/
@[scoped simp]
theorem rightDualEquiv_rightDualBasis_apply (i j : ι) :
    rightDualEquiv M (rightDualBasis b i) (b j) = if j = i then 1 else 0 := by
  rw [rightDualBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.dualBasis_apply_self]

/-- The coordinates of a functional in the dual basis are its values on the basis. -/
@[scoped simp]
theorem rightDualBasis_repr (φ : ↑(Mᘁ : FiniteHopfModuleCat k H)) (i : ι) :
    (rightDualBasis b).repr φ i = rightDualEquiv M φ (b i) := by
  rw [rightDualBasis, Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    Module.Basis.dualBasis_repr]

omit [Finite ι] [DecidableEq ι] in
/-- Vectors of the right dual are equal if they pair equally with the vectors of a basis. -/
theorem rightDual_ext_basis {φ ψ : ↑(Mᘁ : FiniteHopfModuleCat k H)}
    (h : ∀ i, rightDualEquiv M φ (b i) = rightDualEquiv M ψ (b i)) : φ = ψ :=
  (rightDualEquiv M).injective (b.ext h)

end RightDualBasis

omit [Ring H] [HopfAlgebra k H] in
/-- The coevaluation of a finite-dimensional vector space is `∑ i, b i ⊗ b i^*` for any basis
`b`. -/
private theorem coevaluation_eq_sum_basis {V ι : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Fintype ι] (b : Module.Basis ι k V) :
    coevaluation k V 1 = ∑ i, b i ⊗ₜ[k] b.coord i := by
  classical
  apply (TensorProduct.comm k V (Module.Dual k V)).injective
  apply (dualTensorHomEquivOfBasis (N := V) b).injective
  refine LinearMap.ext fun v ↦ ?_
  rw [coevaluation_apply_one]
  simp only [map_sum, TensorProduct.comm_tmul, dualTensorHomEquivOfBasis_apply,
    dualTensorHom_apply, LinearMap.sum_apply, Module.Basis.coord_apply, Module.Basis.sum_repr]

/-- The coevaluation of the right dual is `1 ↦ ∑ i, b i ⊗ b i^*` for any basis `b`. -/
theorem coevaluation_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k M) :
    (η_ M Mᘁ).hom.hom ((unitEquiv k H).symm 1) = ∑ i, tmul (b i) (rightDualBasis b i) := by
  simp only [rightDualBasis, Module.Basis.map_apply, Module.Basis.coe_dualBasis]
  rw [coevaluation_eq_dualCoevaluation, dualCoevaluation_hom_hom]
  -- Present both sides in the module-level carriers of `BialgebraModule`.
  change BialgebraModule.dualCoeval k H M ((BialgebraModule.trivialEquiv k H).symm 1) =
    ∑ i, BialgebraModule.tmul k H (b i) ((BialgebraModule.dualEquiv k H M).symm (b.coord i))
  rw [BialgebraModule.dualCoeval_apply, LinearEquiv.apply_symm_apply,
    coevaluation_eq_sum_basis b, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, LinearEquiv.coe_coe,
    BialgebraModule.tensorEquiv_symm_tmul]

section UnitEvalIso

variable (g : Hˣ)
  (hg : ∀ a : H, HopfAlgebra.antipode k (HopfAlgebra.antipode k a) = g * a * ↑g⁻¹)

/-- The double dual comparison sends `m` to the functional `φ ↦ φ(g m)`. -/
@[scoped simp]
theorem rightDualEquiv_unitEvalIso_hom_apply (m : M) (φ : ↑(Mᘁ : FiniteHopfModuleCat k H)) :
    rightDualEquiv (Mᘁ : FiniteHopfModuleCat k H) ((unitEvalIso g hg M).hom.hom.hom m) φ =
      rightDualEquiv M φ ((g : H) • m) :=
  dualEquiv_unitEvalIso_hom_apply g hg M m φ

/-- The inverse double dual comparison sends the evaluation at `m` to `g⁻¹ m`. -/
theorem unitEvalIso_inv_hom_hom_apply {m : M}
    {ψ : ↑((Mᘁ : FiniteHopfModuleCat k H)ᘁ : FiniteHopfModuleCat k H)}
    (h : ∀ φ, rightDualEquiv (Mᘁ : FiniteHopfModuleCat k H) ψ φ = rightDualEquiv M φ m) :
    (unitEvalIso g hg M).inv.hom.hom ψ = ((g⁻¹ : Hˣ) : H) • m := by
  have hψ : ψ = (unitEvalIso g hg M).hom.hom.hom (((g⁻¹ : Hˣ) : H) • m) :=
    rightDual_ext fun φ ↦ by
      rw [h, rightDualEquiv_unitEvalIso_hom_apply, smul_smul, Units.mul_inv, one_smul]
  rw [hψ, inv_hom_hom_hom_hom_apply]

/-- The evaluation of the double dual comparison against a functional is
`m ⊗ φ ↦ φ(g m)`. -/
theorem unitEvalIso_hom_whiskerRight_comp_evaluation_apply (m : M)
    (φ : ↑(Mᘁ : FiniteHopfModuleCat k H)) :
    ((unitEvalIso g hg M).hom ▷ Mᘁ ≫ ε_ Mᘁ ((Mᘁ : FiniteHopfModuleCat k H)ᘁ)).hom.hom (tmul m φ) =
      (unitEquiv k H).symm (rightDualEquiv M φ ((g : H) • m)) := by
  rw [comp_hom_hom_apply, whiskerRight_hom_hom_tmul, evaluation_hom_hom_tmul,
    rightDualEquiv_unitEvalIso_hom_apply]

/-- The coevaluation of the right dual followed by the inverse double dual comparison is
`1 ↦ ∑ i, b i^* ⊗ g⁻¹ b i` for any basis `b`. -/
theorem coevaluation_comp_whiskerLeft_unitEvalIso_inv_apply {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι k M) :
    (η_ Mᘁ ((Mᘁ : FiniteHopfModuleCat k H)ᘁ) ≫ Mᘁ ◁ (unitEvalIso g hg M).inv).hom.hom
        ((unitEquiv k H).symm 1) =
      ∑ i, tmul (rightDualBasis b i) (((g⁻¹ : Hˣ) : H) • b i) := by
  rw [comp_hom_hom_apply, coevaluation_apply (rightDualBasis b), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [whiskerLeft_hom_hom_tmul, unitEvalIso_inv_hom_hom_apply g hg fun φ ↦ by
    rw [rightDualEquiv_rightDualBasis, Module.Basis.coord_apply, rightDualBasis_repr]]

end UnitEvalIso

end Hopf

end Papers.arxiv_1210_6437.FiniteHopfModuleCat
