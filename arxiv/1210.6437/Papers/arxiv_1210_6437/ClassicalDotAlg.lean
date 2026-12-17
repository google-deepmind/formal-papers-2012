/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.ClassicalLieDotAlg

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import PaperLib.RepresentationTheory.AlgebraRepresentation.SimultaneousDensity
import TauCeti.Algebra.Lie.GeneralLinear.CompleteReducibility
import TauCeti.Algebra.Lie.GeneralLinear.Existence
import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# Classical ($q = 1$) Semisimplicity and Dimension Bounds for `DotAlgRing`

The first classical input to the proof of Doty's theorem (Lemma 4.4.2 of
Cautis–Kamnitzer–Morrison, `arXiv:1210.6437`): the algebra
$\dot{\mathcal{A}}_{\mathbb{C}}(1, S)$ = `DotAlgRing ℂ 1 S` is semisimple, and its simple modules
are irreducible $\mathfrak{gl}_m(\mathbb{C})$-modules with dominant highest weights in $S$.

The reduction to $\mathfrak{gl}_m$ is made once, in the section `GlModule`. A module over
`DotAlgRing ℂ 1 S` is a $\mathfrak{gl}_m(\mathbb{C})$-module through
`glToDotAlgOne S : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ DotAlgRing ℂ 1 S`, and since the image of
`glToDotAlgOne S` generates the algebra (`adjoin_range_glToDotAlgOne`) the two structures have
the same submodules and the same equivariant maps. Complete reducibility and the classification of
irreducibles by highest weight are then those of `TauCeti` for $\mathfrak{gl}_m$.

## Main results

1. `exists_isCompl_dotAlgRing_complex`, `isSemisimpleRing_dotAlgRing_complex`: complete
   reducibility and semisimplicity when the weights of `S` have a common coordinate sum.
2. `finrank_dotAlgRing_complex_le`: $\dim \dot{\mathcal{A}}_{\mathbb{C}}(1, S) \le
   \sum_\mu (\dim L(\mu))^2$, the sum over the dominant $\mu \in S$.
3. `finrank_cyclicIdeal_complex_le`:
   $\dim \dot{\mathcal{A}}_{\mathbb{C}}(1, \Pi(\mu)) \mathbf{1}_\mu \le \dim L(\mu)$.

The second classical input, the lower bound from tensor space, is in `ClassicalTensorSpace.lean`.
-/

public noncomputable section

open scoped BigOperators Matrix
open Finset

namespace Papers.arxiv_1210_6437

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### General lemmas -/

section General

/-- A simple module over a finite-dimensional algebra is finite-dimensional. -/
private theorem finiteDimensional_of_isSimpleModule (k A L : Type*) [Field k] [Ring A]
    [Algebra k A] [FiniteDimensional k A] [AddCommGroup L] [Module k L] [Module A L]
    [IsScalarTower k A L] [IsSimpleModule A L] : FiniteDimensional k L := by
  have _ := IsSimpleModule.nontrivial A L
  obtain ⟨v, hv⟩ := exists_ne (0 : L)
  exact Module.Finite.of_surjective ((LinearMap.toSpanSingleton A L v).restrictScalars k)
    (IsSimpleModule.toSpanSingleton_surjective A hv)

/-- In a semisimple ring, an element that acts by zero on a family of modules containing a copy of
every simple left ideal is zero. -/
private theorem eq_zero_of_forall_smul_eq_zero {A : Type*} [Ring A] [IsSemisimpleRing A]
    {ι : Type*} {L : ι → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module A (L i)]
    (hL : ∀ N : Submodule A A, IsSimpleModule A N → ∃ i, Nonempty (N ≃ₗ[A] L i)) {a : A}
    (ha : ∀ (i : ι) (x : L i), a • x = 0) : a = 0 := by
  have h1 : (1 : A) ∈ ⨆ N : {N : Submodule A A | IsSimpleModule A N}, (N : Submodule A A) := by
    rw [← sSup_eq_iSup', IsSemisimpleModule.sSup_simples_eq_top]
    trivial
  rw [← mul_one a]
  refine Submodule.iSup_induction _ (motive := fun x ↦ a * x = 0) h1 (fun N x hx ↦ ?_)
    (mul_zero a) fun x y hx hy ↦ by rw [mul_add, hx, hy, add_zero]
  obtain ⟨i, ⟨e⟩⟩ := hL N.val N.property
  have h0 : a • (⟨x, hx⟩ : N.val) = 0 := e.injective (by rw [map_smul, ha, map_zero])
  exact congrArg Subtype.val h0

/-- A weight whose image in $\mathbb{C}^m$ is dominant integral for $\mathfrak{gl}_m$ is
dominant. -/
private theorem isDominant_of_isGlDominantIntegral {m : ℕ} {μ : GlWeight m}
    (h : TauCeti.IsGlDominantIntegral (fun j : Fin m ↦ (μ j : ℂ))) : IsDominant μ := by
  intro i
  obtain ⟨k, hk⟩ := h.exists_natCast_sub_of_le
    -- `≤` on `Fin m` is `≤` on the values; the `show` names the two indices being compared.
    (show (⟨i.val, by omega⟩ : Fin m) ≤ ⟨i.val + 1, by omega⟩ from
      Fin.mk_le_mk.mpr (Nat.le_succ _))
  have hZ : μ ⟨i.val, by omega⟩ - μ ⟨i.val + 1, by omega⟩ = (k : ℤ) := by exact_mod_cast hk
  omega

end General

open DotAlgRing

/-! ### Modules over `DotAlgRing ℂ 1 S` as $\mathfrak{gl}_m(\mathbb{C})$-modules -/

section GlModule

variable {m : ℕ}

/-- Induction on `DotAlgRing ℂ 1 S` along the generating image of `glToDotAlgOne S`. -/
@[elab_as_elim]
private theorem glInduction {S : Finset (GlWeight m)} {p : DotAlgRing ℂ (1 : ℂˣ) S → Prop}
    (a : DotAlgRing ℂ (1 : ℂˣ) S) (gl : ∀ X, p (glToDotAlgOne S X))
    (algebraMap : ∀ c : ℂ, p (algebraMap ℂ (DotAlgRing ℂ (1 : ℂˣ) S) c))
    (add : ∀ x y, p x → p y → p (x + y)) (mul : ∀ x y, p x → p y → p (x * y)) : p a := by
  have ha : a ∈ Algebra.adjoin ℂ (Set.range (glToDotAlgOne S)) := by
    rw [adjoin_range_glToDotAlgOne]
    trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨X, rfl⟩ := hx; exact gl X
  | algebraMap c => exact algebraMap c
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

/-- The diagonal matrix unit $E_{jj}$ acts on the image of $\mathbf{1}_\mu$ by $\mu_j$. -/
private theorem glToDotAlgOne_single_self_mul_idemp (S : Finset (GlWeight m)) (j : Fin m)
    (μ : S) :
    glToDotAlgOne S (Matrix.single j j 1) * idemp (1 : ℂˣ) μ =
      (μ.val j : ℂ) • idemp (1 : ℂˣ) μ := by
  rw [glToDotAlgOne_single_self, Finset.sum_mul, Finset.sum_eq_single μ]
  · rw [smul_mul_assoc, idemp_mul, ite_eq_left rfl]
  · intro ν _ hν; rw [smul_mul_assoc, idemp_mul, ite_eq_right hν, smul_zero]
  · intro h; exact absurd (Finset.mem_univ μ) h

variable (S : Finset (GlWeight m)) (M : Type*) [AddCommGroup M] [Module ℂ M]
  [Module (DotAlgRing ℂ (1 : ℂˣ) S) M] [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M]

/-- The action of $\mathfrak{gl}_m(\mathbb{C})$ on a `DotAlgRing ℂ 1 S`-module, through
`glToDotAlgOne S`. -/
private def glAction : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M :=
  { toLinearMap := (Algebra.lsmul ℂ ℂ M).toLinearMap.comp (glToDotAlgOne S).toLinearMap
    map_lie' := fun {X Y} ↦ by
      dsimp only [LinearMap.toFun_eq_coe, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        LieHom.coe_toLinearMap]
      rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul] }

/-- A `DotAlgRing ℂ 1 S`-module as a Lie ring module over $\mathfrak{gl}_m(\mathbb{C})$. -/
private abbrev glLieRingModule : LieRingModule (Matrix (Fin m) (Fin m) ℂ) M :=
  LieRingModule.compLieHom M (glAction S M)

private theorem glLieModule :
    letI := glLieRingModule S M
    LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) M :=
  LieModule.compLieHom M (glAction S M)

/-- The bracket of the $\mathfrak{gl}_m$-module structure is the action through
`glToDotAlgOne S`. -/
private theorem gl_lie (X : Matrix (Fin m) (Fin m) ℂ) (v : M) :
    letI := glLieRingModule S M
    ⁅X, v⁆ = glToDotAlgOne S X • v :=
  rfl

/-- The $\mathfrak{gl}_m(\mathbb{C})$-submodules of a `DotAlgRing ℂ 1 S`-module are its
`DotAlgRing ℂ 1 S`-submodules, because the image of `glToDotAlgOne S` generates the algebra. -/
private def lieSubmoduleOrderIso :
    letI := glLieRingModule S M
    LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) M ≃o Submodule (DotAlgRing ℂ (1 : ℂˣ) S) M :=
  let _ := glLieRingModule S M
  { toFun := fun N ↦
      { carrier := N
        add_mem' := N.add_mem
        zero_mem' := N.zero_mem
        smul_mem' := fun a v hv ↦ by
          induction a using glInduction generalizing v with
          | gl X => exact N.lie_mem hv
          | algebraMap c => rw [algebraMap_smul]; exact N.smul_mem c hv
          | add x y hx hy => rw [add_smul]; exact N.add_mem (hx _ hv) (hy _ hv)
          | mul x y hx hy => rw [mul_smul]; exact hx _ (hy _ hv) }
    invFun := fun N ↦
      { N.restrictScalars ℂ with lie_mem := fun {X v} hv ↦ N.smul_mem (glToDotAlgOne S X) hv }
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }

/-- A simple `DotAlgRing ℂ 1 S`-module is an irreducible $\mathfrak{gl}_m(\mathbb{C})$-module. -/
private theorem isIrreducible_of_isSimpleModule [IsSimpleModule (DotAlgRing ℂ (1 : ℂˣ) S) M] :
    letI := glLieRingModule S M
    LieModule.IsIrreducible ℂ (Matrix (Fin m) (Fin m) ℂ) M :=
  (lieSubmoduleOrderIso S M).isSimpleOrder

variable {S M}

/-- A $\mathfrak{gl}_m(\mathbb{C})$-equivariant linear equivalence of `DotAlgRing ℂ 1 S`-modules
is `DotAlgRing ℂ 1 S`-linear. -/
private def linearEquivOfLieModuleEquiv {M' : Type*} [AddCommGroup M'] [Module ℂ M']
    [Module (DotAlgRing ℂ (1 : ℂˣ) S) M'] [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M']
    (e : letI := glLieRingModule S M
         letI := glLieRingModule S M'
         M ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆ M') :
    M ≃ₗ[DotAlgRing ℂ (1 : ℂˣ) S] M' :=
  let _ := glLieRingModule S M
  let _ := glLieRingModule S M'
  { toEquiv := e.toEquiv
    map_add' := fun x y ↦ map_add e x y
    map_smul' := fun a v ↦ by
      have key : ∀ v : M, e (a • v) = a • e v := by
        induction a using glInduction with
        | gl X => exact fun v ↦ e.map_lie X v
        | algebraMap c => exact fun v ↦ by rw [algebraMap_smul, algebraMap_smul, map_smul]
        | add x y hx hy => exact fun v ↦ by rw [add_smul, map_add, hx, hy, add_smul]
        | mul x y hx hy => exact fun v ↦ by rw [mul_smul, hx, hy, mul_smul]
      exact key v }

omit [Module ℂ M] [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M] in
/-- A vector annihilated by every $E_i$ is annihilated by the image of every matrix unit
$E_{ab}$ with $a < b$. -/
private theorem glToDotAlgOne_single_lt_smul_eq_zero {v : M}
    (hE : ∀ i : Fin (m - 1), (genE (1 : ℂˣ) i : DotAlgRing ℂ (1 : ℂˣ) S) • v = 0)
    {a b : Fin m} (hab : a < b) : glToDotAlgOne S (Matrix.single a b 1) • v = 0 := by
  have hsucc : ∀ a b : Fin m, a.val + 1 = b.val →
      glToDotAlgOne S (Matrix.single a b 1) • v = 0 := fun a b h ↦ by
    have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext h.symm
    rw [hb, show glToDotAlgOne S (Matrix.single a ⟨a.val + 1, by omega⟩ 1) =
      genE (1 : ℂˣ) ⟨a.val, by omega⟩ from glToDotAlgOne_single_succ S ⟨a.val, by omega⟩]
    exact hE _
  obtain ⟨d, hd⟩ : ∃ d : ℕ, a.val + d + 1 = b.val := ⟨b.val - a.val - 1, by omega⟩
  induction d generalizing b with
  | zero => exact hsucc a b hd
  | succ d ih =>
    let c : Fin m := ⟨a.val + d + 1, by omega⟩
    have hac : a < c := Fin.mk_lt_mk.mpr (by omega)
    have hbr : Matrix.single a b (1 : ℂ) =
        ⁅Matrix.single a c (1 : ℂ), Matrix.single c b (1 : ℂ)⁆ := by
      rw [Matrix.lie_single_single, ite_eq_left rfl, ite_eq_right hab.ne', mul_one, sub_zero]
    rw [hbr, LieHom.map_lie, Ring.lie_def, sub_smul, mul_smul, mul_smul,
      hsucc c b (by simp only [c]; omega), ih hac rfl, smul_zero, smul_zero, sub_self]

/-- A `DotAlgRing ℂ 1 S`-module is an irreducible $\mathfrak{gl}_m(\mathbb{C})$-module of highest
weight $\mu$: it is isomorphic to `TauCeti.glIrreducible m μ` as a module over
$\mathfrak{gl}_m(\mathbb{C})$. -/
private def IsGlIrreducibleOfWeight (S : Finset (GlWeight m)) (M : Type*) [AddCommGroup M]
    [Module ℂ M] [Module (DotAlgRing ℂ (1 : ℂˣ) S) M]
    [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M] (μ : GlWeight m) : Prop :=
  let _ := glLieRingModule S M
  Nonempty (M ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆ TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))

private theorem IsGlIrreducibleOfWeight.finrank_eq {μ : GlWeight m}
    (h : IsGlIrreducibleOfWeight S M μ) :
    Module.finrank ℂ M =
      Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ))) := by
  let _ := glLieRingModule S M
  obtain ⟨e⟩ := h
  exact e.toLinearEquiv.finrank_eq

/-- Two `DotAlgRing ℂ 1 S`-modules that are irreducible of the same highest weight over
$\mathfrak{gl}_m(\mathbb{C})$ are isomorphic. -/
private theorem IsGlIrreducibleOfWeight.nonempty_linearEquiv {M' : Type*} [AddCommGroup M']
    [Module ℂ M'] [Module (DotAlgRing ℂ (1 : ℂˣ) S) M']
    [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M'] {μ : GlWeight m}
    (h : IsGlIrreducibleOfWeight S M μ) (h' : IsGlIrreducibleOfWeight S M' μ) :
    Nonempty (M ≃ₗ[DotAlgRing ℂ (1 : ℂˣ) S] M') := by
  let _ := glLieRingModule S M
  let _ := glLieRingModule S M'
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨linearEquivOfLieModuleEquiv (e.trans e'.symm)⟩

/-- A simple `DotAlgRing ℂ 1 S`-module generated by a vector $v = \mathbf{1}_\mu v$ killed by
every $E_i$ is the irreducible $\mathfrak{gl}_m(\mathbb{C})$-module of highest weight $\mu$, and
$\mu$ is dominant. -/
private theorem isGlIrreducibleOfWeight_of_genE_smul_eq_zero
    [IsSimpleModule (DotAlgRing ℂ (1 : ℂˣ) S) M] [FiniteDimensional ℂ M] {μ : S} {v : M}
    (hv : v ≠ 0) (hμ : idemp (1 : ℂˣ) μ • v = v)
    (hE : ∀ i : Fin (m - 1), (genE (1 : ℂˣ) i : DotAlgRing ℂ (1 : ℂˣ) S) • v = 0) :
    IsDominant μ.val ∧ IsGlIrreducibleOfWeight S M μ.val := by
  let _ := glLieRingModule S M
  have _ := glLieModule S M
  have _ := isIrreducible_of_isSimpleModule S M
  have hhw : TauCeti.IsGlHighestWeightVector (fun j : Fin m ↦ (μ.val j : ℂ)) v :=
    TauCeti.isGlHighestWeightVector_iff.mpr ⟨hv, fun j ↦ (gl_lie S M _ v).trans (by
      rw [← hμ, ← mul_smul, glToDotAlgOne_single_self_mul_idemp, smul_assoc]),
      fun a b hab ↦ glToDotAlgOne_single_lt_smul_eq_zero hE hab⟩
  have hdom := hhw.isGlDominantIntegral
  exact ⟨isDominant_of_isGlDominantIntegral hdom,
    TauCeti.nonempty_lieModuleEquiv_glIrreducible hdom hhw⟩

variable (S M) in
omit [Module ℂ M] [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M] in
/-- A nonzero `DotAlgRing ℂ 1 S`-module contains a nonzero vector $v = \mathbf{1}_\mu v$ killed
by every $E_i$: take $\mu$ of maximal height among the weights occurring in the module. -/
private theorem exists_genE_smul_eq_zero [Nontrivial M] :
    ∃ (μ : S) (v : M), v ≠ 0 ∧ idemp (1 : ℂˣ) μ • v = v ∧
      ∀ i : Fin (m - 1), (genE (1 : ℂˣ) i : DotAlgRing ℂ (1 : ℂˣ) S) • v = 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_ne (0 : M)
  let active : Finset S := Finset.univ.filter fun ν : S ↦ ∃ v : M, idemp (1 : ℂˣ) ν • v ≠ 0
  have hne : active.Nonempty := by
    by_contra hemp
    refine hw ?_
    rw [← one_smul (DotAlgRing ℂ (1 : ℂˣ) S) w, ← sum_idemp (u := (1 : ℂˣ)), Finset.sum_smul]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    by_contra h0
    exact hemp ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ ν, w, h0⟩⟩
  obtain ⟨μ, hμ, hmax⟩ := active.exists_max_image (fun ν : S ↦ weightHeight ν.val) hne
  obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp hμ).right
  refine ⟨μ, idemp (1 : ℂˣ) μ • v₀, hv₀, by rw [← mul_smul, idemp_mul, ite_eq_left rfl],
    fun i ↦ ?_⟩
  rw [← mul_smul, e_mul_idemp]
  split_ifs with hm
  · by_contra h0
    have hle := hmax ⟨μ.val + simpleRoot i, hm⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, genE (1 : ℂˣ) i • v₀, by rwa [← mul_smul]⟩)
    simp only [weightHeight_add, weightHeight_simpleRoot] at hle
    omega
  · rw [zero_smul]

variable (S M) in
/-- Every simple `DotAlgRing ℂ 1 S`-module is the irreducible $\mathfrak{gl}_m(\mathbb{C})$-module
of highest weight $\mu$ for some dominant $\mu \in S$. -/
private theorem exists_isGlIrreducibleOfWeight [IsSimpleModule (DotAlgRing ℂ (1 : ℂˣ) S) M] :
    ∃ μ : S, IsDominant μ.val ∧ IsGlIrreducibleOfWeight S M μ.val := by
  have _ := IsSimpleModule.nontrivial (DotAlgRing ℂ (1 : ℂˣ) S) M
  have _ : FiniteDimensional ℂ (DotAlgRing ℂ (1 : ℂˣ) S) := moduleFinite ℂ (1 : ℂˣ) S
  have _ := finiteDimensional_of_isSimpleModule ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M
  obtain ⟨μ, v, hv, hμ, hE⟩ := exists_genE_smul_eq_zero S M
  exact ⟨μ, isGlIrreducibleOfWeight_of_genE_smul_eq_zero hv hμ hE⟩

end GlModule

/-! ### Semisimplicity and dimension upper bounds at $q = 1$ -/

section ClassicalSemisimple

/-- Complete reducibility of any finite-dimensional `DotAlgRing ℂ 1 S`-module when `S` has
constant coordinate sum: the identity matrix of $\mathfrak{gl}_m(\mathbb{C})$ then acts by a
scalar, and Weyl's theorem applies. -/
theorem exists_isCompl_dotAlgRing_complex {m : ℕ} {S : Finset (GlWeight m)} {c : ℤ}
    (hsum : ∀ ν ∈ S, weightSum ν = c) {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (DotAlgRing ℂ (1 : ℂˣ) S) M] [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M]
    [FiniteDimensional ℂ M] (N : Submodule (DotAlgRing ℂ (1 : ℂˣ) S) M) :
    ∃ N' : Submodule (DotAlgRing ℂ (1 : ℂˣ) S) M, IsCompl N N' := by
  let _ := glLieRingModule S M
  have _ := glLieModule S M
  have hc : ∀ v : M, ⁅(1 : Matrix (Fin m) (Fin m) ℂ), v⁆ = (c : ℂ) • v := fun v ↦ by
    rw [gl_lie, glToDotAlgOne_one S hsum, smul_assoc, one_smul]
  obtain ⟨N', hN'⟩ := TauCeti.exists_isCompl_gl_of_forall_one_lie_eq_smul hc
    ((lieSubmoduleOrderIso S M).symm N)
  refine ⟨lieSubmoduleOrderIso S M N', ?_⟩
  have h := (lieSubmoduleOrderIso S M).isCompl hN'
  rwa [OrderIso.apply_symm_apply] at h

/-- When `S` has constant coordinate sum, `DotAlgRing ℂ 1 S` is a semisimple ring. -/
theorem isSemisimpleRing_dotAlgRing_complex {m : ℕ} {S : Finset (GlWeight m)} {c : ℤ}
    (hsum : ∀ ν ∈ S, weightSum ν = c) :
    IsSemisimpleRing (DotAlgRing ℂ (1 : ℂˣ) S) := by
  have _ : FiniteDimensional ℂ (DotAlgRing ℂ (1 : ℂˣ) S) := moduleFinite ℂ (1 : ℂˣ) S
  have _ : ComplementedLattice (Submodule (DotAlgRing ℂ (1 : ℂˣ) S) (DotAlgRing ℂ (1 : ℂˣ) S)) :=
    ⟨exists_isCompl_dotAlgRing_complex hsum⟩
  exact ⟨⟩

/-- **Upper bound on $\dim_{\mathbb{C}} \dot{\mathcal{A}}_{\mathbb{C}}(1, S)$**: for any
constant-sum finset $S$,
$\dim_{\mathbb{C}} \dot{\mathcal{A}}_{\mathbb{C}}(1, S) \le
  \sum_{\mu \in S_{\mathrm{dom}}} (\dim_{\mathbb{C}} L(\mu))^2$.
The algebra acts faithfully on the sum of one simple left ideal for each dominant weight that
occurs, since every simple left ideal is determined by its highest weight. -/
theorem finrank_dotAlgRing_complex_le {m : ℕ} {S : Finset (GlWeight m)} {c : ℤ}
    (hsum : ∀ ν ∈ S, weightSum ν = c) :
    Module.finrank ℂ (DotAlgRing ℂ (1 : ℂˣ) S) ≤
      ∑ μ ∈ S.filter IsDominant,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
  classical
  let A := DotAlgRing ℂ (1 : ℂˣ) S
  have _ : FiniteDimensional ℂ A := moduleFinite ℂ (1 : ℂˣ) S
  have _ : IsSemisimpleRing A := isSemisimpleRing_dotAlgRing_complex hsum
  let realised : Finset (GlWeight m) := (S.filter IsDominant).filter fun μ ↦
    ∃ N : Submodule A A, IsSimpleModule A N ∧ IsGlIrreducibleOfWeight S N μ
  have hex : ∀ μ : realised,
      ∃ N : Submodule A A, IsSimpleModule A N ∧ IsGlIrreducibleOfWeight S N μ.val :=
    fun μ ↦ (Finset.mem_filter.mp μ.property).right
  choose L hL_simple hL_weight using hex
  have _ : ∀ μ : realised, FiniteDimensional ℂ (L μ) := fun μ ↦
    inferInstanceAs (FiniteDimensional ℂ ((L μ).restrictScalars ℂ))
  let π : A →ₐ[ℂ] ∀ μ : realised, Module.End ℂ (L μ) :=
    Algebra.piLsmul ℂ A (fun μ : realised ↦ (L μ : Type))
  have hinj : Function.Injective π := by
    refine (injective_iff_map_eq_zero π).mpr fun a ha ↦
      eq_zero_of_forall_smul_eq_zero (L := fun μ : realised ↦ (L μ : Type)) (fun N _ ↦ ?_)
        fun μ x ↦ LinearMap.congr_fun (congrFun ha μ) x
    obtain ⟨μ, hdom, hμ⟩ := exists_isGlIrreducibleOfWeight S N
    have hmem : μ.val ∈ realised :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨μ.property, hdom⟩, N, inferInstance, hμ⟩
    exact ⟨⟨μ.val, hmem⟩, hμ.nonempty_linearEquiv (hL_weight ⟨μ.val, hmem⟩)⟩
  calc Module.finrank ℂ A
      ≤ Module.finrank ℂ (∀ μ : realised, Module.End ℂ (L μ)) :=
        LinearMap.finrank_le_finrank_of_injective (f := π.toLinearMap) hinj
    _ = ∑ μ : realised,
          (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.val j : ℂ)))) ^ 2 := by
        rw [Module.finrank_pi_fintype]
        exact Finset.sum_congr rfl fun μ _ ↦ by
          rw [Module.finrank_linearMap, ← sq, (hL_weight μ).finrank_eq]
    _ = ∑ μ ∈ realised,
          (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 :=
        Finset.sum_coe_sort realised fun μ ↦
          (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- If $\mu$ is maximal in $S$, so that $\mathbf{1}_\mu \dot{\mathcal{A}} \mathbf{1}_\mu$ is
spanned by $\mathbf{1}_\mu$, then the left ideal $\dot{\mathcal{A}}_{\mathbb{C}}(1, S)
\mathbf{1}_\mu$ is a simple module as soon as it is nonzero: in a decomposition into two
submodules, one of the components of $\mathbf{1}_\mu$ is a nonzero multiple of it. -/
private theorem isSimpleModule_cyclicIdeal {m : ℕ} {S : Finset (GlWeight m)} {c : ℤ}
    (hsum : ∀ ν ∈ S, weightSum ν = c) {μ : S}
    (hmax : ∀ i : Fin (m - 1), μ.val + simpleRoot i ∉ S)
    [Nontrivial (cyclicIdeal ℂ (1 : ℂˣ) S μ)] :
    IsSimpleModule (DotAlgRing ℂ (1 : ℂˣ) S) (cyclicIdeal ℂ (1 : ℂˣ) S μ) := by
  have _ : FiniteDimensional ℂ (cyclicIdeal ℂ (1 : ℂˣ) S μ) :=
    cyclicIdeal_moduleFinite ℂ (1 : ℂˣ) S μ
  let e : cyclicIdeal ℂ (1 : ℂˣ) S μ := ⟨idemp (1 : ℂˣ) μ, idemp_mem_cyclicIdeal μ⟩
  have htop : ∀ P : Submodule (DotAlgRing ℂ (1 : ℂˣ) S) (cyclicIdeal ℂ (1 : ℂˣ) S μ),
      e ∈ P → P = ⊤ := fun P hP ↦ eq_top_iff.mpr fun x _ ↦ by
    rw [show x = x.val • e from Subtype.ext ((mem_cyclicIdeal_iff μ x.val).mp x.property).symm]
    exact P.smul_mem x.val hP
  refine @IsSimpleModule.mk _ _ _ _ _ ⟨fun N ↦ ?_⟩
  obtain ⟨N', hcompl⟩ := exists_isCompl_dotAlgRing_complex hsum N
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := Submodule.mem_sup.mp
    (show e ∈ N ⊔ N' by rw [hcompl.sup_eq_top]; trivial)
  obtain ⟨a, ha⟩ := idemp_mul_dotAlgRing_mul_idemp_of_max (R := ℂ) (u := (1 : ℂˣ)) hmax v₁.val
  have hv₁e : idemp (1 : ℂˣ) μ • v₁ = a • e := by
    apply Subtype.ext
    dsimp only [Submodule.coe_smul_of_tower, smul_eq_mul, e]
    rw [← (mem_cyclicIdeal_iff μ v₁.val).mp v₁.property, ← mul_assoc, ha]
  by_cases ha0 : a = 0
  · have he : e = idemp (1 : ℂˣ) μ • v₂ := by
      rw [← zero_add (idemp (1 : ℂˣ) μ • v₂), ← zero_smul ℂ e, ← ha0, ← hv₁e, ← smul_add, hv]
      exact Subtype.ext (by simp [e, idemp_mul])
    have hN' := htop N' (he ▸ N'.smul_mem _ hv₂)
    rw [hN'] at hcompl
    exact Or.inl (disjoint_top.mp hcompl.disjoint)
  · refine Or.inr (htop N ?_)
    have h := N.smul_mem (a⁻¹ • idemp (1 : ℂˣ) μ) hv₁
    rwa [smul_assoc, hv₁e, smul_smul, inv_mul_cancel₀ ha0, one_smul] at h

/-- For a dominant weight $\mu \in \mathbb{Z}^m$, the cyclic highest-weight ideal
$\dot{\mathcal{A}}_{\mathbb{C}}(1, \Pi(\mu)) \cdot \mathbf{1}_\mu$ has dimension at most
$\dim_{\mathbb{C}} L(\mu)$: when nonzero it is a simple module generated by the highest weight
vector $\mathbf{1}_\mu$. -/
theorem finrank_cyclicIdeal_complex_le {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) :
    Module.finrank ℂ (cyclicIdeal ℂ (1 : ℂˣ) (dominatedFinset μ) μ) ≤
      Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ))) := by
  set S := dominatedFinset μ
  set μS : S := ⟨μ, (mem_dominatedFinset μ).mpr (dominates_refl hdom)⟩
  have hsum : ∀ ν ∈ S, weightSum ν = weightSum μ :=
    fun ν hν ↦ weightSum_eq_of_dominates ((mem_dominatedFinset μ).mp hν)
  have hmax : ∀ i : Fin (m - 1), μS.val + simpleRoot i ∉ S :=
    fun i hm ↦ not_dominates_add_simpleRoot i ((mem_dominatedFinset μ).mp hm)
  have _ : FiniteDimensional ℂ (cyclicIdeal ℂ (1 : ℂˣ) S μS) :=
    cyclicIdeal_moduleFinite ℂ (1 : ℂˣ) S μS
  rcases subsingleton_or_nontrivial (cyclicIdeal ℂ (1 : ℂˣ) S μS) with htriv | htriv
  · rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  · have _ := isSimpleModule_cyclicIdeal hsum hmax
    let e : cyclicIdeal ℂ (1 : ℂˣ) S μS := ⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩
    have he : e ≠ 0 := fun h0 ↦ by
      obtain ⟨x, hx⟩ := exists_ne (0 : cyclicIdeal ℂ (1 : ℂˣ) S μS)
      refine hx (Subtype.ext ?_)
      -- `h0` says the element `idemp μS` of the cyclic ideal is zero; its underlying value is
      -- `idemp (1 : ℂˣ) μS`.
      rw [← (mem_cyclicIdeal_iff μS x.val).mp x.property,
        show idemp (1 : ℂˣ) μS = 0 from congrArg Subtype.val h0, mul_zero]
      rfl
    have hweight := (isGlIrreducibleOfWeight_of_genE_smul_eq_zero (μ := μS) he
      (Subtype.ext (by simp [e, idemp_mul])) fun i ↦ Subtype.ext (by
        dsimp only [Submodule.coe_smul_of_tower, smul_eq_mul, e, Submodule.coe_zero]
        rw [e_mul_idemp, dite_eq_right_of_eq_false (eq_false (hmax i))])).right
    exact hweight.finrank_eq.le

end ClassicalSemisimple

end Papers.arxiv_1210_6437
