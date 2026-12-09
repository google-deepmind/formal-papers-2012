/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.ClassicalLieDotAlg
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuantumSchurAlgebra
public import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.Basic
import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
import PaperLib.RepresentationTheory.AlgebraRepresentation.SchurSplit
import PaperLib.RepresentationTheory.AlgebraRepresentation.SimultaneousDensity
import PaperLib.RepresentationTheory.HeckeAlgebra.TensorSpacePermutation
import TauCeti.Algebra.Lie.GeneralLinear.CompleteReducibility
import TauCeti.Algebra.Lie.GeneralLinear.Existence
import TauCeti.Algebra.Lie.GeneralLinear.HighestWeight

/-!
# Classical ($q = 1$) Semisimplicity and Dimension Bounds for `DotAlgRing`

Uses the Lie algebra homomorphism `glToDotAlgOne S : Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆`
`DotAlgRing ℂ 1 S` from `ClassicalLieDotAlg` to establish the two classical sides of the
simultaneous squeeze for Doty's theorem (Lemma 4.4 of Cautis–Kamnitzer–Morrison, `arXiv:1210.6437`):

1. Complete reducibility (`exists_isCompl_dotAlgRing_complex`), semisimplicity
   (`isSemisimpleRing_dotAlgRing_complex`), and dimension upper bounds
   `finrank_dotAlgRing_complex_le` and `finrank_cyclicIdeal_complex_le`.
2. Centralizer dimension invariance (`finrank_centralizer_jimbo`) and the classical tensor-space
   lower bound `sum_sq_finrank_glIrreducible_le_centralizer_jimbo`.
-/

public noncomputable section

open scoped BigOperators Matrix
open Finset

namespace Papers.arxiv_1210_6437

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### 1. Semisimplicity and Dimension Upper Bounds at $q = 1$ -/

section ClassicalSemisimple

open DotAlgRing

/-- Pull back a `DotAlgRing ℂ 1 S`-module along `glToDotAlgOne S` to a
`Matrix (Fin m) (Fin m) ℂ`-Lie module. -/
private def dotAlgLieHom {m : ℕ} (S : Finset (GlWeight m)) (M : Type*)
    [AddCommGroup M] [Module ℂ M] [Module (DotAlgRing ℂ (1 : ℂˣ) S) M]
    [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M] :
    Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M :=
  { toLinearMap := (Algebra.lsmul ℂ ℂ M).toLinearMap.comp (glToDotAlgOne S).toLinearMap
    map_lie' := fun {X Y} ↦ by
      change (Algebra.lsmul ℂ ℂ M) (glToDotAlgOne S ⁅X, Y⁆) =
        (Algebra.lsmul ℂ ℂ M) (glToDotAlgOne S X) * (Algebra.lsmul ℂ ℂ M) (glToDotAlgOne S Y) -
          (Algebra.lsmul ℂ ℂ M) (glToDotAlgOne S Y) * (Algebra.lsmul ℂ ℂ M) (glToDotAlgOne S X)
      rw [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, map_mul] }

/-- Any `ℂ`-subspace invariant under `glToDotAlgOne S` is a `DotAlgRing ℂ 1 S`-submodule. -/
private theorem isDotAlgSubmodule_of_lieSubmodule {m : ℕ} {S : Finset (GlWeight m)}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (DotAlgRing ℂ (1 : ℂˣ) S) M]
    [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M]
    (N : Submodule ℂ M)
    (hlie : ∀ (X : Matrix (Fin m) (Fin m) ℂ) (v : M), v ∈ N → glToDotAlgOne S X • v ∈ N)
    (a : DotAlgRing ℂ (1 : ℂˣ) S) {v : M} (hv : v ∈ N) : a • v ∈ N := by
  let stab : Subalgebra ℂ (DotAlgRing ℂ (1 : ℂˣ) S) :=
    { carrier := {x | ∀ w ∈ N, x • w ∈ N}
      mul_mem' := fun hx hy w hw ↦ by rw [mul_smul]; exact hx _ (hy w hw)
      one_mem' := fun w hw ↦ by rwa [one_smul]
      add_mem' := fun hx hy w hw ↦ by rw [add_smul]; exact N.add_mem (hx w hw) (hy w hw)
      zero_mem' := fun w _ ↦ by rw [zero_smul]; exact N.zero_mem
      algebraMap_mem' := fun c w hw ↦ by
        rw [algebraMap_smul]; exact N.smul_mem c hw }
  have htop : stab = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_glToDotAlgOne S, Algebra.adjoin_le_iff]
    rintro _ ⟨X, rfl⟩ w hw
    exact hlie X w hw
  have ha : a ∈ stab := by rw [htop]; trivial
  exact ha v hv

/-- Complete reducibility of any finite-dimensional `DotAlgRing ℂ 1 S`-module when `S` has
constant coordinate sum. -/
theorem exists_isCompl_dotAlgRing_complex {m : ℕ} {S : Finset (GlWeight m)} {c : ℤ}
    (hsum : ∀ ν ∈ S, weightSum ν = c) {M : Type*} [AddCommGroup M] [Module ℂ M]
    [Module (DotAlgRing ℂ (1 : ℂˣ) S) M] [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M]
    [FiniteDimensional ℂ M] (N : Submodule (DotAlgRing ℂ (1 : ℂˣ) S) M) :
    ∃ N' : Submodule (DotAlgRing ℂ (1 : ℂˣ) S) M, IsCompl N N' := by
  let ρ := dotAlgLieHom S M
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) M := LieRingModule.compLieHom M ρ
  let _ : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) M := LieModule.compLieHom M ρ
  have hc : ∀ v : M, ⁅(1 : Matrix (Fin m) (Fin m) ℂ), v⁆ = (c : ℂ) • v := fun v ↦ by
    change glToDotAlgOne S 1 • v = (c : ℂ) • v
    rw [glToDotAlgOne_one S hsum, smul_assoc, one_smul]
  let Nlie : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) M :=
    { toSubmodule := N.restrictScalars ℂ
      lie_mem := fun {X v} hv ↦ N.smul_mem (glToDotAlgOne S X) hv }
  obtain ⟨Nlie', hcompl⟩ := TauCeti.exists_isCompl_gl_of_forall_one_lie_eq_smul hc Nlie
  let N' : Submodule (DotAlgRing ℂ (1 : ℂˣ) S) M :=
    { carrier := Nlie'
      add_mem' := fun ha hb ↦ Nlie'.add_mem ha hb
      zero_mem' := Nlie'.zero_mem
      smul_mem' := fun a v hv ↦
        isDotAlgSubmodule_of_lieSubmodule Nlie'.toSubmodule
          (fun X w hw ↦ Nlie'.lie_mem hw) a hv }
  refine ⟨N', ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro v ⟨hv1, hv2⟩
    have hv : v ∈ (Nlie ⊓ Nlie' : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) M) := ⟨hv1, hv2⟩
    rw [hcompl.inf_eq_bot] at hv
    exact hv
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v ∈ (Nlie ⊔ Nlie' : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) M) := by
      rw [hcompl.sup_eq_top]; trivial
    rw [LieSubmodule.mem_sup] at hv
    rcases hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    exact Submodule.add_mem_sup hv₁ hv₂

/-- When `S` has constant coordinate sum, `DotAlgRing ℂ 1 S` is a semisimple ring. -/
theorem isSemisimpleRing_dotAlgRing_complex {m : ℕ} {S : Finset (GlWeight m)} {c : ℤ}
    (hsum : ∀ ν ∈ S, weightSum ν = c) :
    IsSemisimpleRing (DotAlgRing ℂ (1 : ℂˣ) S) := by
  have _ : FiniteDimensional ℂ (DotAlgRing ℂ (1 : ℂˣ) S) := moduleFinite ℂ (1 : ℂˣ) S
  have _ : ComplementedLattice (Submodule (DotAlgRing ℂ (1 : ℂˣ) S) (DotAlgRing ℂ (1 : ℂˣ) S)) :=
    ⟨exists_isCompl_dotAlgRing_complex hsum⟩
  exact ⟨⟩

/-- Multiplying the diagonal Cartan image `glToDotAlgOne S (Matrix.single j j 1)` by `idemp 1 μ`
scales by `μ j`. -/
private theorem glToDotAlgOne_single_self_mul_idemp {m : ℕ} (S : Finset (GlWeight m))
    (j : Fin m) (μ : S) :
    glToDotAlgOne S (Matrix.single j j 1) * idemp (1 : ℂˣ) μ =
      (μ.1 j : ℂ) • idemp (1 : ℂˣ) μ := by
  rw [glToDotAlgOne_single_self, Finset.sum_mul]
  rw [Finset.sum_eq_single μ]
  · rw [smul_mul_assoc, idemp_mul]; simp
  · intro ν _ hν; rw [smul_mul_assoc, idemp_mul]; simp [hν]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- If a vector `v` in a `DotAlgRing ℂ 1 S`-module is annihilated by every `genE 1 i`, then it is
annihilated by `glToDotAlgOne S (Matrix.single a b 1)` for all `a < b`. -/
private theorem glToDotAlgOne_single_lt_smul_eq_zero {m : ℕ} {S : Finset (GlWeight m)}
    {M : Type*} [AddCommGroup M] [Module (DotAlgRing ℂ (1 : ℂˣ) S) M] {v : M}
    (hE : ∀ i : Fin (m - 1), (genE (1 : ℂˣ) i : DotAlgRing ℂ (1 : ℂˣ) S) • v = 0) :
    ∀ {a b : Fin m}, a < b → glToDotAlgOne S (Matrix.single a b 1) • v = 0 := by
  have hstep : ∀ (d a : ℕ) (h : a + d + 1 < m),
      glToDotAlgOne S (Matrix.single ⟨a, by omega⟩ ⟨a + d + 1, h⟩ 1) • v = 0 := by
    intro d
    induction d with
    | zero =>
      intro a h
      have h' := glToDotAlgOne_single_succ S (⟨a, by omega⟩ : Fin (m - 1))
      simpa only [add_zero, h'] using hE ⟨a, by omega⟩
    | succ d ih =>
      intro a h
      have hbr : Matrix.single (⟨a, by omega⟩ : Fin m) (⟨a + (d + 1) + 1, h⟩ : Fin m) (1 : ℂ) =
          ⁅Matrix.single (⟨a, by omega⟩ : Fin m) (⟨a + d + 1, by omega⟩ : Fin m) (1 : ℂ),
            Matrix.single (⟨a + d + 1, by omega⟩ : Fin m)
              (⟨a + (d + 1) + 1, h⟩ : Fin m) (1 : ℂ)⁆ := by
        ext x y
        simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
        have hne : (⟨a + (d + 1) + 1, h⟩ : Fin m) ≠ ⟨a, by omega⟩ := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        rw [Finset.sum_eq_single (⟨a + d + 1, by omega⟩ : Fin m)]
        · rw [Finset.sum_eq_zero]
          · split_ifs <;> simp_all
          · intro k _
            by_cases hk : k = ⟨a, by omega⟩
            · subst hk; simp [hne]
            · split_ifs <;> simp_all
        · intro k _ hk; split_ifs <;> simp_all
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hbr, LieHom.map_lie, Ring.lie_def, sub_smul, mul_smul, mul_smul]
      have h1 : glToDotAlgOne S
          (Matrix.single ⟨a + d + 1, by omega⟩ ⟨a + (d + 1) + 1, h⟩ 1) • v = 0 := by
        have h' := glToDotAlgOne_single_succ S (⟨a + d + 1, by omega⟩ : Fin (m - 1))
        simpa only [show a + (d + 1) + 1 = a + d + 1 + 1 from by omega, h'] using
          hE ⟨a + d + 1, by omega⟩
      have h2 : glToDotAlgOne S (Matrix.single ⟨a, by omega⟩ ⟨a + d + 1, by omega⟩ 1) • v = 0 :=
        ih a (by omega)
      rw [h1, h2, smul_zero, smul_zero, sub_self]
  intro a b hab
  have ha : a = ⟨a.1, by omega⟩ := rfl
  have hb : b = ⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ := by ext; dsimp; omega
  rw [ha, hb]
  exact hstep (b.1 - a.1 - 1) a.1 (by omega)

/-- Every nonzero finite-dimensional `DotAlgRing ℂ 1 S`-module carries a highest-weight vector
whose weight $\mu \in S$ is dominant. -/
private theorem exists_glHighestWeight_of_nontrivial {m : ℕ} {S : Finset (GlWeight m)}
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (DotAlgRing ℂ (1 : ℂˣ) S) M]
    [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M] [FiniteDimensional ℂ M] [Nontrivial M] :
    let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) M :=
      LieRingModule.compLieHom M (dotAlgLieHom S M)
    ∃ (μ : S) (v : M), IsDominant μ.1 ∧
      TauCeti.IsGlHighestWeightVector (fun j : Fin m ↦ (μ.1 j : ℂ)) v := by
  classical
  let ρ := dotAlgLieHom S M
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) M := LieRingModule.compLieHom M ρ
  let _ : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) M := LieModule.compLieHom M ρ
  let active : Finset S := Finset.univ.filter fun ν : S ↦ ∃ v : M, idemp (1 : ℂˣ) ν • v ≠ 0
  have hne : active.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have h1 : (∑ ν : S, idemp (1 : ℂˣ) ν • v) = v := by
      rw [← Finset.sum_smul, sum_idemp, one_smul]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ ν : S, idemp (1 : ℂˣ) ν • v = 0 := by
      intro ν
      by_contra h0
      have hmem : ν ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ ν, v, h0⟩
      rw [hemp] at hmem; exact Finset.notMem_empty ν hmem
    simp [hall] at h1
    exact hv h1.symm
  obtain ⟨μ, hμ_mem, hμ_max⟩ := active.exists_max_image (fun ν : S ↦ weightHeight ν.1) hne
  obtain ⟨v₀, hv₀⟩ := (Finset.mem_filter.mp hμ_mem).2
  set v : M := idemp (1 : ℂˣ) μ • v₀
  have hv_idemp : idemp (1 : ℂˣ) μ • v = v := by
    dsimp only [v]; rw [← mul_smul, idemp_mul]; simp
  have hv_E : ∀ i : Fin (m - 1), (genE (1 : ℂˣ) i : DotAlgRing ℂ (1 : ℂˣ) S) • v = 0 := by
    intro i
    rw [← hv_idemp, ← mul_smul, e_mul_idemp]
    split_ifs with hm
    · by_contra h0
      have hmem' : (⟨μ.1 + simpleRoot i, hm⟩ : S) ∈ active :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, genE (1 : ℂˣ) i • v, by rwa [← mul_smul]⟩
      have hle := hμ_max ⟨μ.1 + simpleRoot i, hm⟩ hmem'
      dsimp only at hle
      have hinc : weightHeight (μ.1 + simpleRoot i) = weightHeight μ.1 + 1 := by
        rw [weightHeight_add, weightHeight_simpleRoot]
      omega
    · simp
  have hhw : TauCeti.IsGlHighestWeightVector (fun j : Fin m ↦ (μ.1 j : ℂ)) v := by
    refine TauCeti.isGlHighestWeightVector_iff.mpr ⟨hv₀, fun j ↦ ?_, fun a b hab ↦ ?_⟩
    · change glToDotAlgOne S (Matrix.single j j 1) • v = (μ.1 j : ℂ) • v
      rw [← hv_idemp, ← mul_smul, glToDotAlgOne_single_self_mul_idemp, smul_assoc, hv_idemp]
    · exact glToDotAlgOne_single_lt_smul_eq_zero hv_E hab
  have hdom_C := hhw.isGlDominantIntegral
  have hdom : IsDominant μ.1 := by
    intro i
    obtain ⟨k, hk⟩ := hdom_C.exists_natCast_sub_of_le
      (show (⟨i.1, by omega⟩ : Fin m) ≤ ⟨i.1 + 1, by omega⟩ from Fin.mk_le_mk.mpr (Nat.le_succ _))
    have hZ : μ.1 ⟨i.1, by omega⟩ - μ.1 ⟨i.1 + 1, by omega⟩ = (k : ℤ) := by
      exact_mod_cast hk
    omega
  exact ⟨μ, v, hdom, hhw⟩

/-- Helper: a `Nontrivial` instance on any simple module. -/
private theorem nontrivial_of_isSimpleModule {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [IsSimpleModule R M] : Nontrivial M := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact bot_ne_top (Subsingleton.elim (⊥ : Submodule R M) ⊤)

/-- Helper: `Nontrivial (LieSubmodule ℂ g M)` from `Nontrivial M`. -/
private theorem nontrivial_lieSubmodule_of_nontrivial {g M : Type*} [LieRing g]
    [AddCommGroup M] [Module ℂ M] [LieRingModule g M] [Nontrivial M] :
    Nontrivial (LieSubmodule ℂ g M) := by
  refine ⟨⊥, ⊤, fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  have hv_top : v ∈ (⊤ : LieSubmodule ℂ g M) := trivial
  rw [← h] at hv_top
  exact hv hv_top

/-- Every simple `DotAlgRing ℂ 1 S`-module is isomorphic as a $\mathfrak{gl}_m(\mathbb{C})$-module
to `TauCeti.glIrreducible m μ` for some dominant $\mu \in S$. -/
private theorem simple_dotAlg_equiv_glIrreducible {m : ℕ} {S : Finset (GlWeight m)}
    {L : Type*} [AddCommGroup L] [Module ℂ L] [Module (DotAlgRing ℂ (1 : ℂˣ) S) L]
    [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) L] [IsSimpleModule (DotAlgRing ℂ (1 : ℂˣ) S) L] :
    let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) L :=
      LieRingModule.compLieHom L (dotAlgLieHom S L)
    let _ : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) L :=
      LieModule.compLieHom L (dotAlgLieHom S L)
    ∃ μ : S, IsDominant μ.1 ∧
      Nonempty (L ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆
        TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.1 j : ℂ))) := by
  let ρ := dotAlgLieHom S L
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) L := LieRingModule.compLieHom L ρ
  let _ : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) L := LieModule.compLieHom L ρ
  have _ : Nontrivial L := nontrivial_of_isSimpleModule (R := DotAlgRing ℂ (1 : ℂˣ) S)
  have _ : FiniteDimensional ℂ (DotAlgRing ℂ (1 : ℂˣ) S) := moduleFinite ℂ (1 : ℂˣ) S
  have _ : FiniteDimensional ℂ L := by
    obtain ⟨v, hv⟩ := exists_ne (0 : L)
    let f : DotAlgRing ℂ (1 : ℂˣ) S →ₗ[DotAlgRing ℂ (1 : ℂˣ) S] L :=
      LinearMap.toSpanSingleton (DotAlgRing ℂ (1 : ℂˣ) S) L v
    have hsurj : Function.Surjective f := by
      have hne : LinearMap.range f ≠ ⊥ := by
        intro hbot
        have hv0 : v ∈ LinearMap.range f := ⟨1, by simp [f]⟩
        rw [hbot] at hv0
        exact hv hv0
      have htop : LinearMap.range f = ⊤ :=
        (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left hne
      intro w
      have hw : w ∈ LinearMap.range f := by rw [htop]; trivial
      exact hw
    exact Module.Finite.of_surjective (f.restrictScalars ℂ) hsurj
  have _ : Nontrivial (LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) L) :=
    nontrivial_lieSubmodule_of_nontrivial
  have _ : LieModule.IsIrreducible ℂ (Matrix (Fin m) (Fin m) ℂ) L :=
    ⟨fun N ↦ by
      let Na : Submodule (DotAlgRing ℂ (1 : ℂˣ) S) L :=
        { carrier := N
          add_mem' := fun ha hb ↦ N.add_mem ha hb
          zero_mem' := N.zero_mem
          smul_mem' := fun a v hv ↦
            isDotAlgSubmodule_of_lieSubmodule N.toSubmodule (fun X w hw ↦ N.lie_mem hw) a hv }
      rcases IsSimpleOrder.eq_bot_or_eq_top Na with hbot | htop
      · left; ext v; exact SetLike.ext_iff.mp hbot v
      · right; ext v; exact SetLike.ext_iff.mp htop v⟩
  obtain ⟨μ, v, hdom, hhw⟩ := exists_glHighestWeight_of_nontrivial (S := S) (M := L)
  have hdomC : TauCeti.IsGlDominantIntegral (fun j : Fin m ↦ (μ.1 j : ℂ)) :=
    hhw.isGlDominantIntegral
  exact ⟨μ, hdom, TauCeti.nonempty_lieModuleEquiv_glIrreducible hdomC hhw⟩

/-- Two `DotAlgRing ℂ 1 S`-modules that are isomorphic as $\mathfrak{gl}_m(\mathbb{C})$-modules
are isomorphic as `DotAlgRing ℂ 1 S`-modules. -/
private theorem linearEquiv_dotAlg_of_lieEquiv {m : ℕ} {S : Finset (GlWeight m)}
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [Module (DotAlgRing ℂ (1 : ℂˣ) S) M₁]
    [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [Module (DotAlgRing ℂ (1 : ℂˣ) S) M₂]
    [IsScalarTower ℂ (DotAlgRing ℂ (1 : ℂˣ) S) M₂]
    (e : let _ := LieRingModule.compLieHom M₁ (dotAlgLieHom S M₁)
         let _ := LieRingModule.compLieHom M₂ (dotAlgLieHom S M₂)
         M₁ ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆ M₂) :
    Nonempty (M₁ ≃ₗ[DotAlgRing ℂ (1 : ℂˣ) S] M₂) := by
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) M₁ :=
    LieRingModule.compLieHom M₁ (dotAlgLieHom S M₁)
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) M₂ :=
    LieRingModule.compLieHom M₂ (dotAlgLieHom S M₂)
  let stab : Subalgebra ℂ (DotAlgRing ℂ (1 : ℂˣ) S) :=
    { carrier := {a | ∀ v : M₁, e (a • v) = a • e v}
      mul_mem' := fun ha hb v ↦ by rw [mul_smul, ha, hb, ← mul_smul]
      one_mem' := fun v ↦ by simp
      add_mem' := fun ha hb v ↦ by rw [add_smul, map_add, ha, hb, ← add_smul]
      zero_mem' := fun v ↦ by simp
      algebraMap_mem' := fun c v ↦ by rw [algebraMap_smul, algebraMap_smul, map_smul] }
  have htop : stab = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_glToDotAlgOne S, Algebra.adjoin_le_iff]
    rintro _ ⟨X, rfl⟩ v
    exact e.map_lie X v
  refine ⟨{ toEquiv := e.toEquiv
            map_add' := fun x y ↦ map_add e x y
            map_smul' := fun a v ↦ (show a ∈ stab by rw [htop]; trivial) v }⟩

/-- **Upper bound on $\dim_{\mathbb{C}} \dot{\mathcal{A}}_{\mathbb{C}}(1, S)$**: for any
constant-sum finset $S$,
$\dim_{\mathbb{C}} \dot{\mathcal{A}}_{\mathbb{C}}(1, S) \le
  \sum_{\mu \in S_{\mathrm{dom}}} (\dim_{\mathbb{C}} L(\mu))^2$. -/
theorem finrank_dotAlgRing_complex_le {m : ℕ} {S : Finset (GlWeight m)} {c : ℤ}
    (hsum : ∀ ν ∈ S, weightSum ν = c) :
    Module.finrank ℂ (DotAlgRing ℂ (1 : ℂˣ) S) ≤
      ∑ μ ∈ S.filter IsDominant,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
  classical
  let A := DotAlgRing ℂ (1 : ℂˣ) S
  have _ : FiniteDimensional ℂ A := moduleFinite ℂ (1 : ℂˣ) S
  let realised : Finset (GlWeight m) :=
    (S.filter IsDominant).filter fun μ ↦
      ∃ N : Submodule A A, IsSimpleModule A N ∧
        let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) N :=
          LieRingModule.compLieHom N (dotAlgLieHom S N)
        Nonempty (N ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆
          TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))
  let L : realised → Submodule A A := fun μ ↦ (Finset.mem_filter.mp μ.2).2.choose
  have hL_equiv : ∀ μ : realised,
      let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) (L μ) :=
        LieRingModule.compLieHom (L μ) (dotAlgLieHom S (L μ))
      Nonempty (L μ ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆
        TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.1 j : ℂ))) :=
    fun μ ↦ (Finset.mem_filter.mp μ.2).2.choose_spec.2
  have _ : ∀ μ : realised, FiniteDimensional ℂ (L μ) := fun μ ↦
    inferInstanceAs (FiniteDimensional ℂ ((L μ).restrictScalars ℂ))
  let π : A →ₐ[ℂ] ∀ μ : realised, Module.End ℂ (L μ) :=
    Algebra.piLsmul ℂ A (fun μ : realised ↦ (L μ : Type))
  have hinj : Function.Injective π := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    let K : Submodule A A :=
      { carrier := RingHom.ker π
        add_mem' := fun {a b} ha hb ↦ by
          change π (a + b) = 0; rw [map_add, show π a = 0 from ha, show π b = 0 from hb, add_zero]
        zero_mem' := by change π 0 = 0; exact map_zero π
        smul_mem' := fun a {x} hx ↦ by
          change π (a * x) = 0; rw [map_mul, show π x = 0 from hx, mul_zero] }
    have hK_ne : K ≠ ⊥ := by
      intro hbot; apply hne
      rw [eq_bot_iff]; intro x hx
      have hx' : x ∈ K := hx
      rw [hbot] at hx'; exact hx'
    let nonZeroSub : Set ℕ :=
      {d | ∃ N : Submodule A A, N ≤ K ∧ N ≠ ⊥ ∧ Module.finrank ℂ (N.restrictScalars ℂ) = d}
    have hnon : nonZeroSub.Nonempty :=
      ⟨Module.finrank ℂ (K.restrictScalars ℂ), K, le_rfl, hK_ne, rfl⟩
    obtain ⟨N, hNK, hNne, hNd⟩ := Nat.find_spec hnon
    have hN_atom : IsAtom N := by
      refine ⟨hNne, fun M hMN ↦ ?_⟩
      by_contra hMne
      have hlt : Module.finrank ℂ (M.restrictScalars ℂ) < Module.finrank ℂ (N.restrictScalars ℂ) :=
        Submodule.finrank_lt_finrank_of_lt (show M.restrictScalars ℂ < N.restrictScalars ℂ from hMN)
      have hge := Nat.find_min' hnon ⟨M, le_trans hMN.le hNK, hMne, rfl⟩
      omega
    have _ : IsSimpleModule A N := isSimpleModule_iff_isAtom.mpr hN_atom
    obtain ⟨μ, hdom, heq⟩ := simple_dotAlg_equiv_glIrreducible (S := S) (L := N)
    have hμ_real : μ.1 ∈ realised :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨μ.2, hdom⟩, N, inferInstance, heq⟩
    let μ' : realised := ⟨μ.1, hμ_real⟩
    let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) N :=
      LieRingModule.compLieHom N (dotAlgLieHom S N)
    let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) (L μ') :=
      LieRingModule.compLieHom (L μ') (dotAlgLieHom S (L μ'))
    obtain ⟨e1⟩ := heq
    obtain ⟨e2⟩ := hL_equiv μ'
    obtain ⟨eA⟩ := linearEquiv_dotAlg_of_lieEquiv (S := S) (e1.trans e2.symm)
    obtain ⟨N', hcompl⟩ := exists_isCompl_dotAlgRing_complex hsum N
    have h1 : (1 : A) ∈ N ⊔ N' := by rw [hcompl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨e, heN, e', he'N', hee'⟩
    have he_ne : e ≠ 0 := by
      intro h0
      subst h0
      rw [zero_add] at hee'
      have htop' : N' = ⊤ := by
        rw [eq_top_iff]; intro a _
        have hmem := N'.smul_mem a he'N'
        rw [smul_eq_mul, hee', mul_one] at hmem
        exact hmem
      rw [htop'] at hcompl
      exact hNne (disjoint_top.mp hcompl.disjoint)
    have hee : e * e = e := by
      have hsub : e - e * e ∈ N ⊓ N' := by
        refine ⟨N.sub_mem heN (N.smul_mem e heN), ?_⟩
        have hmul : e - e * e = e * e' := by
          calc e - e * e = e * (e + e') - e * e := by rw [hee', mul_one]
            _ = e * e' := by rw [mul_add]; abel
        rw [hmul]; exact N'.smul_mem e he'N'
      rw [hcompl.inf_eq_bot] at hsub
      exact (sub_eq_zero.mp hsub).symm
    have heK : e ∈ K := hNK heN
    have hπe : π e = 0 := heK
    have hactL : ∀ w : L μ', e • w = 0 := fun w ↦ by
      have h := congrFun (congrArg (fun f ↦ f μ') hπe) w
      exact h
    have hactN : e • (⟨e, heN⟩ : N) = 0 := by
      apply eA.injective
      rw [map_smul, map_zero, hactL]
    have hval : e * e = 0 := congrArg Subtype.val hactN
    exact he_ne (hee.symm.trans hval)
  have hle := LinearMap.finrank_le_finrank_of_injective (f := π.toLinearMap) hinj
  have hfin_pi : Module.finrank ℂ (∀ μ : realised, Module.End ℂ (L μ)) =
      ∑ μ : realised, (Module.finrank ℂ (L μ)) ^ 2 := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Module.finrank_linearMap, sq]
  rw [hfin_pi] at hle
  have hterm : ∀ μ : realised,
      (Module.finrank ℂ (L μ)) ^ 2 =
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.1 j : ℂ)))) ^ 2 := by
    intro μ
    let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) (L μ) :=
      LieRingModule.compLieHom (L μ) (dotAlgLieHom S (L μ))
    obtain ⟨e⟩ := hL_equiv μ
    rw [e.toLinearEquiv.finrank_eq]
  simp_rw [hterm] at hle
  have hcoe : (∑ μ : realised,
      (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.1 j : ℂ)))) ^ 2) =
      ∑ μ ∈ realised,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 :=
    Finset.sum_coe_sort realised
      (fun μ ↦ (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2)
  rw [hcoe] at hle
  exact hle.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- For a dominant weight $\mu \in \mathbb{Z}^m$, the cyclic highest-weight ideal
$\dot{\mathcal{A}}_{\mathbb{C}}(1, \Pi(\mu)) \cdot \mathbf{1}_\mu$ has dimension at most
$\dim_{\mathbb{C}} L(\mu)$. -/
theorem finrank_cyclicIdeal_complex_le {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) :
    let S := dominatedFinset μ
    let μS : S := ⟨μ, (mem_dominatedFinset μ).mpr (dominates_refl hdom)⟩
    Module.finrank ℂ (cyclicIdeal ℂ (1 : ℂˣ) S μS) ≤
      Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ))) := by
  intro S μS
  let A := DotAlgRing ℂ (1 : ℂˣ) S
  have hsum : ∀ ν ∈ S, weightSum ν = weightSum μ :=
    fun ν hν ↦ weightSum_eq_of_dominates ((mem_dominatedFinset μ).mp hν)
  have _ : FiniteDimensional ℂ A := moduleFinite ℂ (1 : ℂˣ) S
  have _ : FiniteDimensional ℂ (cyclicIdeal ℂ (1 : ℂˣ) S μS) :=
    cyclicIdeal_moduleFinite ℂ (1 : ℂˣ) S μS
  by_cases htriv : Subsingleton (cyclicIdeal ℂ (1 : ℂˣ) S μS)
  · rw [Module.finrank_zero_of_subsingleton]; exact Nat.zero_le _
  · rw [not_subsingleton_iff_nontrivial] at htriv
    have hmax : ∀ i : Fin (m - 1), μS.1 + simpleRoot i ∉ S := by
      intro i hm
      have hdom' := (mem_dominatedFinset μ).mp hm
      have hle := dominanceLe_of_dominates hdom'
      obtain ⟨c, hc⟩ := hle
      have hh1 := congrArg weightHeight hc
      rw [weightHeight_add, weightHeight_add, weightHeight_simpleRoot] at hh1
      have hnonneg : 0 ≤ weightHeight (∑ j : Fin (m - 1), (c j : ℤ) • simpleRoot j) := by
        have h0 : weightHeight (0 : GlWeight m) = 0 := by
          have := weightHeight_add (0 : GlWeight m) 0; rw [add_zero] at this; omega
        have hsm : ∀ (k : ℕ) (w : GlWeight m), weightHeight ((k : ℤ) • w) = k * weightHeight w := by
          intro k w
          induction k with
          | zero => simp [h0]
          | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, weightHeight_add, ih]; ring
        refine Finset.sum_induction (fun j : Fin (m - 1) ↦ (c j : ℤ) • simpleRoot j)
          (fun w : GlWeight m ↦ 0 ≤ weightHeight w)
          (fun a b ha hb ↦ by rw [weightHeight_add]; omega)
          (by rw [h0]) fun j _ ↦ ?_
        rw [hsm, weightHeight_simpleRoot, mul_one]
        exact Int.natCast_nonneg (c j)
      dsimp only [μS] at hh1
      omega
    have _ : Nontrivial (Submodule A (cyclicIdeal ℂ (1 : ℂˣ) S μS)) := by
      refine ⟨⊥, ⊤, fun h ↦ ?_⟩
      obtain ⟨x, hx⟩ := exists_ne (0 : cyclicIdeal ℂ (1 : ℂˣ) S μS)
      have hx_top : x ∈ (⊤ : Submodule A (cyclicIdeal ℂ (1 : ℂˣ) S μS)) := trivial
      rw [← h] at hx_top; exact hx hx_top
    have _ : IsSimpleOrder (Submodule A (cyclicIdeal ℂ (1 : ℂˣ) S μS)) :=
      ⟨fun N ↦ by
        obtain ⟨N', hcompl⟩ := exists_isCompl_dotAlgRing_complex hsum N
        have hmem : (⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ :
            cyclicIdeal ℂ (1 : ℂˣ) S μS) ∈ N ⊔ N' := by
          rw [hcompl.sup_eq_top]; trivial
        rw [Submodule.mem_sup] at hmem
        rcases hmem with ⟨v₁, hv₁, v₂, hv₂, hv12⟩
        have h1 : idemp (1 : ℂˣ) μS • v₁ + idemp (1 : ℂˣ) μS • v₂ =
            ⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ := by
          rw [← smul_add, hv12]
          exact Subtype.ext (by simp [idemp_mul])
        obtain ⟨c₁, hc₁⟩ :=
          idemp_mul_dotAlgRing_mul_idemp_of_max (R := ℂ) (u := (1 : ℂˣ)) hmax v₁.1
        obtain ⟨c₂, hc₂⟩ :=
          idemp_mul_dotAlgRing_mul_idemp_of_max (R := ℂ) (u := (1 : ℂˣ)) hmax v₂.1
        have hv1_eq : idemp (1 : ℂˣ) μS • v₁ =
            c₁ • (⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ :
              cyclicIdeal ℂ (1 : ℂˣ) S μS) := by
          apply Subtype.ext
          change idemp 1 μS * v₁.1 = c₁ • idemp 1 μS
          rw [← (mem_cyclicIdeal_iff μS v₁.1).mp v₁.2, ← mul_assoc, hc₁]
        have hv2_eq : idemp (1 : ℂˣ) μS • v₂ =
            c₂ • (⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ :
              cyclicIdeal ℂ (1 : ℂˣ) S μS) := by
          apply Subtype.ext
          change idemp 1 μS * v₂.1 = c₂ • idemp 1 μS
          rw [← (mem_cyclicIdeal_iff μS v₂.1).mp v₂.2, ← mul_assoc, hc₂]
        have he_ne : (⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ :
            cyclicIdeal ℂ (1 : ℂˣ) S μS) ≠ 0 := by
          intro h0
          have h0' : idemp (1 : ℂˣ) μS = 0 := congrArg Subtype.val h0
          obtain ⟨x, hx⟩ := exists_ne (0 : cyclicIdeal ℂ (1 : ℂˣ) S μS)
          apply hx; apply Subtype.ext
          rw [← (mem_cyclicIdeal_iff μS x.1).mp x.2, h0', mul_zero]; rfl
        have htop_of_mem : ∀ (P : Submodule A (cyclicIdeal ℂ (1 : ℂˣ) S μS)),
            (⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ : cyclicIdeal ℂ (1 : ℂˣ) S μS) ∈ P →
            P = ⊤ := by
          intro P hP
          rw [eq_top_iff]; intro x _
          have hx : x = x.1 • ⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ :=
            Subtype.ext ((mem_cyclicIdeal_iff μS x.1).mp x.2).symm
          rw [hx]; exact P.smul_mem x.1 hP
        by_cases hc1 : c₁ = 0
        · have hc2 : c₂ ≠ 0 := by
            intro hc2
            rw [hv1_eq, hv2_eq, hc1, hc2, zero_smul, add_zero] at h1
            exact he_ne h1.symm
          have hmem2 : (⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ :
              cyclicIdeal ℂ (1 : ℂˣ) S μS) ∈ N' := by
            have hsm : c₂⁻¹ • (idemp (1 : ℂˣ) μS • v₂) ∈ N' := by
              have h := N'.smul_mem (algebraMap ℂ A c₂⁻¹) (N'.smul_mem (idemp (1 : ℂˣ) μS) hv₂)
              rwa [algebraMap_smul] at h
            rwa [hv2_eq, smul_smul, inv_mul_cancel₀ hc2, one_smul] at hsm
          have hN'_top := htop_of_mem N' hmem2
          left; rw [hN'_top] at hcompl; exact disjoint_top.mp hcompl.disjoint
        · have hmem1 : (⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩ :
              cyclicIdeal ℂ (1 : ℂˣ) S μS) ∈ N := by
            have hsm : c₁⁻¹ • (idemp (1 : ℂˣ) μS • v₁) ∈ N := by
              have h := N.smul_mem (algebraMap ℂ A c₁⁻¹) (N.smul_mem (idemp (1 : ℂˣ) μS) hv₁)
              rwa [algebraMap_smul] at h
            rwa [hv1_eq, smul_smul, inv_mul_cancel₀ hc1, one_smul] at hsm
          right; exact htop_of_mem N hmem1⟩
    let ρ := dotAlgLieHom S (cyclicIdeal ℂ (1 : ℂˣ) S μS)
    let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) (cyclicIdeal ℂ (1 : ℂˣ) S μS) :=
      LieRingModule.compLieHom _ ρ
    let _ : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) (cyclicIdeal ℂ (1 : ℂˣ) S μS) :=
      LieModule.compLieHom _ ρ
    have _ : Nontrivial (LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ)
        (cyclicIdeal ℂ (1 : ℂˣ) S μS)) := nontrivial_lieSubmodule_of_nontrivial
    have _ : LieModule.IsIrreducible ℂ (Matrix (Fin m) (Fin m) ℂ)
        (cyclicIdeal ℂ (1 : ℂˣ) S μS) :=
      ⟨fun N ↦ by
        let Na : Submodule A (cyclicIdeal ℂ (1 : ℂˣ) S μS) :=
          { carrier := N
            add_mem' := fun ha hb ↦ N.add_mem ha hb
            zero_mem' := N.zero_mem
            smul_mem' := fun a v hv ↦
              isDotAlgSubmodule_of_lieSubmodule N.toSubmodule (fun X w hw ↦ N.lie_mem hw) a hv }
        rcases IsSimpleOrder.eq_bot_or_eq_top Na with hbot | htop
        · left; ext v; exact SetLike.ext_iff.mp hbot v
        · right; ext v; exact SetLike.ext_iff.mp htop v⟩
    let v0 : cyclicIdeal ℂ (1 : ℂˣ) S μS := ⟨idemp (1 : ℂˣ) μS, idemp_mem_cyclicIdeal μS⟩
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      have h0' : idemp (1 : ℂˣ) μS = 0 := congrArg Subtype.val h0
      obtain ⟨x, hx⟩ := exists_ne (0 : cyclicIdeal ℂ (1 : ℂˣ) S μS)
      apply hx; apply Subtype.ext
      rw [← (mem_cyclicIdeal_iff μS x.1).mp x.2, h0', mul_zero]; rfl
    have hv0_E : ∀ i : Fin (m - 1), (genE (1 : ℂˣ) i : DotAlgRing ℂ (1 : ℂˣ) S) • v0 = 0 :=
      fun i ↦ Subtype.ext (by
        change genE (1 : ℂˣ) i * idemp (1 : ℂˣ) μS = 0
        rw [e_mul_idemp, dite_eq_right_of_eq_false (eq_false (hmax i))])
    have hhw : TauCeti.IsGlHighestWeightVector (fun j : Fin m ↦ (μ j : ℂ)) v0 := by
      refine TauCeti.isGlHighestWeightVector_iff.mpr ⟨hv0_ne, fun j ↦ ?_, fun a b hab ↦ ?_⟩
      · apply Subtype.ext
        exact glToDotAlgOne_single_self_mul_idemp S j μS
      · exact glToDotAlgOne_single_lt_smul_eq_zero hv0_E hab
    have hdomC : TauCeti.IsGlDominantIntegral (fun j : Fin m ↦ (μ j : ℂ)) :=
      hhw.isGlDominantIntegral
    obtain ⟨e⟩ := TauCeti.nonempty_lieModuleEquiv_glIrreducible hdomC hhw
    exact le_of_eq e.toLinearEquiv.finrank_eq

end ClassicalSemisimple

/-! ### 2. Centralizer Dimension and Classical Tensor-Space Lower Bound -/

section TensorSpaceLowerBound

open scoped HeckeAlgebra
open MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra HeckeAlgebra

private lemma reverseOp_smul_eq_jimbo_aux {F : Type*} [CommRing F] (q : Fˣ) (m r : ℕ)
    (h : TypeAHeckeAlgebra F q r) (v : (Fin r → Fin m) →₀ F) :
    reverseOpEquiv q r h • v = jimbo (Fin m) q h v := by
  change jimbo (Fin m) q ((reverseOpEquiv q r).symm (reverseOpEquiv q r h)) v = jimbo (Fin m) q h v
  rw [AlgEquiv.symm_apply_apply]

/-- For any field `F` and unit `q : Fˣ`, the centralizer of `jimbo (Fin m) q` on
`((Fin r → Fin m) →₀ F)` has the same `F`-dimension as `QuantumSchurAlgebra F q m r`, independent
of `F` and `q`. -/
theorem finrank_centralizer_jimbo (F : Type*) [Field F] (q : Fˣ) (m r : ℕ) :
    Module.finrank F (Subalgebra.centralizer F (Set.range (jimbo (Fin m) q (n := r)))) =
      Nat.card (Σ p : WeakComposition m r × WeakComposition m r, DoubleCosetRep p.1 p.2) := by
  let e := tensorSpaceEquivDirectSumPermutation F q m r
  let eF := e.restrictScalars F
  let eqv : Subalgebra.centralizer F (Set.range (jimbo (Fin m) q (n := r))) ≃ₗ[F]
      QuantumSchurAlgebra F q m r :=
    { toFun := fun f ↦
        { toFun := fun x ↦ e (f.1 (e.symm x))
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun a x ↦ by
            simp only [RingHom.id_apply]
            obtain ⟨h, rfl⟩ := (reverseOpEquiv q r).surjective a
            have hc := (LinearMap.congr_fun (f.2 (jimbo (Fin m) q h) ⟨h, rfl⟩) (e.symm x)).symm
            simp only [mul_apply_eq_comp] at hc
            rw [map_smul, reverseOp_smul_eq_jimbo_aux, hc, ← reverseOp_smul_eq_jimbo_aux,
              map_smul] }
      invFun := fun g ↦
        ⟨{ toFun := fun v ↦ e.symm (g (e v))
           map_add' := fun _ _ ↦ by simp
           map_smul' := fun c v ↦ by
             change eF.symm (g (eF (c • v))) = c • eF.symm (g (eF v))
             rw [map_smul, ← algebraMap_smul (TypeAHeckeAlgebra F q r)ᵐᵒᵖ, map_smul,
               algebraMap_smul, map_smul] }, by
          rw [Subalgebra.mem_centralizer_iff]
          rintro _ ⟨h, rfl⟩
          refine LinearMap.ext fun v ↦ ?_
          simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← reverseOp_smul_eq_jimbo_aux, ← reverseOp_smul_eq_jimbo_aux, map_smul,
            map_smul, map_smul]⟩
      left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ by
        change eF (c • f.1 (eF.symm x)) = c • eF (f.1 (eF.symm x)); rw [map_smul] }
  rw [eqv.finrank_eq]
  exact Module.finrank_eq_nat_card_basis (quantumSchurBasis F q m r)

/-! Classical $\mathfrak{gl}_m(\mathbb{C})$ action on `((Fin r → Fin m) →₀ ℂ)` via derivations. -/

private lemma sum_lie_left {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma sum_lie_right {ι A : Type*} [Ring A] (s : Finset ι) (x : A) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private def slotE {m r : ℕ} (a b : Fin m) (s : Fin r) :
    Module.End ℂ ((Fin r → Fin m) →₀ ℂ) :=
  Finsupp.lsum ℂ fun w ↦ LinearMap.toSpanSingleton ℂ _ <|
    if w s = b then Finsupp.single (Function.update w s a) 1 else 0

private theorem slotE_single {m r : ℕ} (a b : Fin m) (s : Fin r) (w : Fin r → Fin m) :
    slotE a b s (Finsupp.single w 1) =
      if w s = b then Finsupp.single (Function.update w s a) 1 else 0 := by
  simp [slotE]

private def derivE {m r : ℕ} (a b : Fin m) : Module.End ℂ ((Fin r → Fin m) →₀ ℂ) :=
  ∑ s : Fin r, slotE a b s

private theorem derivE_single {m r : ℕ} (a b : Fin m) (w : Fin r → Fin m) :
    derivE a b (Finsupp.single w 1) =
      ∑ s : Fin r, if w s = b then Finsupp.single (Function.update w s a) 1 else 0 := by
  simp [derivE, LinearMap.sum_apply, slotE_single]

private theorem lie_derivE {m r : ℕ} (a b c d : Fin m) :
    ⁅derivE (r := r) a b, derivE (r := r) c d⁆ =
      (if b = c then derivE a d else 0) - (if d = a then derivE c b else 0) := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Ring.lie_def, LinearMap.sub_apply,
    mul_apply_eq_comp, derivE_single]
  have hact : ∀ (x y : Fin m) (f : Fin r → ((Fin r → Fin m) →₀ ℂ)),
      derivE x y (∑ s : Fin r, f s) = ∑ s : Fin r, derivE x y (f s) := fun _ _ _ ↦ map_sum _ _ _
  rw [hact, hact]
  have h1 : ∀ s : Fin r,
      derivE a b (if w s = d then Finsupp.single (Function.update w s c) 1 else 0) =
      ∑ t : Fin r,
        if w s = d then
          if Function.update w s c t = b then
            Finsupp.single (Function.update (Function.update w s c) t a) 1
          else 0
        else 0 := fun s ↦ by
    split_ifs with hs
    · rw [derivE_single]
    · simp
  have h2 : ∀ t : Fin r,
      derivE c d (if w t = b then Finsupp.single (Function.update w t a) 1 else 0) =
      ∑ s : Fin r,
        if w t = b then
          if Function.update w t a s = d then
            Finsupp.single (Function.update (Function.update w t a) s c) 1
          else 0
        else 0 := fun t ↦ by
    split_ifs with ht
    · rw [derivE_single]
    · simp
  simp_rw [h1, h2]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun t s ↦ if w t = b then if Function.update w t a s = d then
      Finsupp.single (Function.update (Function.update w t a) s c) 1 else 0 else 0)]
  rw [← Finset.sum_sub_distrib _ _]
  have hdiag : ∀ s : Fin r,
      (∑ t : Fin r, if w s = d then if Function.update w s c t = b then
          Finsupp.single (Function.update (Function.update w s c) t a) (1 : ℂ) else 0 else 0) -
        (∑ t : Fin r, if w t = b then if Function.update w t a s = d then
          Finsupp.single (Function.update (Function.update w t a) s c) (1 : ℂ) else 0 else 0) =
      (if b = c then if w s = d then Finsupp.single (Function.update w s a) (1 : ℂ) else 0 else 0) -
        (if d = a then if w s = b then Finsupp.single (Function.update w s c) (1 : ℂ) else 0
          else 0) := by
    intro s
    rw [← Finset.sum_sub_distrib _ _, Finset.sum_eq_single s]
    · simp only [Function.update_self, Function.update_idem]
      have hcb : (c = b) ↔ (b = c) := eq_comm
      have had : (a = d) ↔ (d = a) := eq_comm
      by_cases hsd : w s = d <;> by_cases hsb : w s = b <;>
        by_cases hbc : b = c <;> by_cases hda : d = a <;>
        simp only [hsd, hsb, hbc, hda, hcb, had, ↓reduceIte, ite_self, sub_self, sub_zero,
          zero_sub]
    · intro t _ hts
      have hst : s ≠ t := hts.symm
      simp only [Function.update_of_ne hts, Function.update_of_ne hst]
      by_cases h1 : w s = d <;> by_cases h2 : w t = b <;>
        simp only [h1, h2, ↓reduceIte, sub_self]
      rw [Function.update_comm hst, sub_self]
    · intro h; exact absurd (Finset.mem_univ s) h
  simp_rw [hdiag, Finset.sum_sub_distrib]
  by_cases hbc : b = c <;> by_cases hda : d = a <;> simp [hbc, hda, derivE_single]

private def glToTensorEnd (m r : ℕ) :
    Matrix (Fin m) (Fin m) ℂ →ₗ⁅ℂ⁆ Module.End ℂ ((Fin r → Fin m) →₀ ℂ) where
  toFun M := ∑ a : Fin m, ∑ b : Fin m, M a b • derivE a b
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
    Finset.smul_sum, mul_smul]
  map_lie' {M N} := by
    have hrhs :
        ⁅∑ a : Fin m, ∑ b : Fin m, M a b • derivE (r := r) a b,
         ∑ c : Fin m, ∑ d : Fin m, N c d • derivE (r := r) c d⁆ =
        ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
          (M a b * N c d) • ((if b = c then derivE a d else 0) -
            (if d = a then derivE c b else 0)) := by
      simp_rw [sum_lie_left, sum_lie_right, smul_lie, lie_smul, smul_smul, lie_derivE]
    rw [hrhs]
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, sub_smul, smul_sub,
      Finset.sum_sub_distrib, Finset.sum_smul]
    congr 1
    · have hterm : ∀ a d : Fin m,
          (∑ b : Fin m, (M a b * N b d) • derivE (r := r) a d) =
          ∑ b : Fin m, ∑ c : Fin m,
            (M a b * N c d) • if b = c then derivE (r := r) a d else 0 := fun a d ↦ by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro c _ hcb; simp [Ne.symm hcb]
        · intro h; exact absurd (Finset.mem_univ b) h
      simp_rw [hterm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hswap : ∀ f : Fin m → Fin m → Fin m → Module.End ℂ ((Fin r → Fin m) →₀ ℂ),
          (∑ d : Fin m, ∑ b : Fin m, ∑ c : Fin m, f b c d) =
          ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f b c d := fun f ↦ by
        calc (∑ d : Fin m, ∑ b : Fin m, ∑ c : Fin m, f b c d)
            = ∑ b : Fin m, ∑ d : Fin m, ∑ c : Fin m, f b c d := Finset.sum_comm
          _ = ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f b c d :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      exact hswap fun b c d ↦ (M a b * N c d) • if b = c then derivE a d else 0
    · have hterm : ∀ c b : Fin m,
          (∑ a : Fin m, (N c a * M a b) • derivE (r := r) c b) =
          ∑ a : Fin m, ∑ d : Fin m,
            (M a b * N c d) • if d = a then derivE (r := r) c b else 0 := fun c b ↦ by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp [mul_comm]
        · intro d _ hda; simp [hda]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hterm]
      have hswap : ∀ f : Fin m → Fin m → Fin m → Fin m → Module.End ℂ ((Fin r → Fin m) →₀ ℂ),
          (∑ c : Fin m, ∑ b : Fin m, ∑ a : Fin m, ∑ d : Fin m, f a b c d) =
          ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d := fun f ↦ by
        calc (∑ c : Fin m, ∑ b : Fin m, ∑ a : Fin m, ∑ d : Fin m, f a b c d)
            = ∑ b : Fin m, ∑ c : Fin m, ∑ a : Fin m, ∑ d : Fin m, f a b c d := Finset.sum_comm
          _ = ∑ b : Fin m, ∑ a : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
          _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, f a b c d := Finset.sum_comm
      exact hswap fun a b c d ↦ (M a b * N c d) • if d = a then derivE c b else 0

private theorem glToTensorEnd_single {m r : ℕ} (a b : Fin m) :
    glToTensorEnd m r (Matrix.single a b 1) = derivE a b := by
  change ∑ i : Fin m, ∑ j : Fin m, Matrix.single a b (1 : ℂ) i j • derivE i j = derivE a b
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro j _ hjb; simp [Matrix.single, Ne.symm hjb]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.single, Ne.symm hia]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem glToTensorEnd_one (m r : ℕ) :
    glToTensorEnd m r (1 : Matrix (Fin m) (Fin m) ℂ) = (r : ℂ) • 1 := by
  apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
  have hone : (1 : Matrix (Fin m) (Fin m) ℂ) = ∑ j : Fin m, Matrix.single j j 1 := by
    ext a b
    simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single]
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; simp [hja]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hone, map_sum]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, one_apply_eq_self]
  simp_rw [glToTensorEnd_single, derivE_single]
  rw [Finset.sum_comm]
  have hterm : ∀ s : Fin r,
      (∑ j : Fin m, if w s = j then Finsupp.single (Function.update w s j) (1 : ℂ) else 0) =
      Finsupp.single w 1 := fun s ↦ by
    rw [Finset.sum_eq_single (w s)]
    · simp [Function.update_eq_self]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ (w s)) h
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

private theorem commute_derivE_jimbo_one {m r : ℕ} (a b : Fin m)
    (h : TypeAHeckeAlgebra ℂ (1 : ℂˣ) r) :
    Commute (derivE (r := r) a b) (jimbo (Fin m) (1 : ℂˣ) h) := by
  have hgen : ∀ i : Fin (r - 1),
      Commute (derivE (r := r) a b) (jimbo (Fin m) (1 : ℂˣ) (T (1 : ℂˣ) i)) := by
    intro i
    rw [Commute, SemiconjBy]
    apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
    set j : Fin r := BraidGroup.strand i
    set k : Fin r := BraidGroup.strandSucc i
    have hjimbo : ∀ u : Fin r → Fin m,
        jimbo (Fin m) (1 : ℂˣ) (T (1 : ℂˣ) i) (Finsupp.single u 1) =
          Finsupp.single (u ∘ Equiv.swap j k) 1 := fun u ↦ by
      rw [jimbo_T, KnotTheory.jimboGenerator_single_one]
      simp only [Units.val_one, inv_one, one_smul, sub_self, zero_smul, add_zero]
      split_ifs with heq
      · congr 1; funext x
        have heq' : u j = u k := heq
        by_cases hxj : x = j
        · subst hxj; simp [heq']
        · by_cases hxk : x = k
          · subst hxk; simp [heq']
          · simp [Equiv.swap_apply_of_ne_of_ne hxj hxk]
      · rfl
      · rfl
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, hjimbo,
      derivE_single, map_sum]
    rw [← Equiv.sum_comp (Equiv.swap j k)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hinv : ∀ x, Equiv.swap j k (Equiv.swap j k x) = x := fun x ↦ by
      simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all
    simp only [Function.comp_apply, hinv]
    split_ifs with hs
    · rw [hjimbo]
      congr 1; funext x
      simp only [Function.comp_apply]
      by_cases hx : x = Equiv.swap j k s
      · subst hx
        rw [Function.update_self, hinv, Function.update_self]
      · have hxs : Equiv.swap j k x ≠ s := by
          intro h; apply hx; rw [← h, hinv]
        rw [Function.update_of_ne hx, Function.update_of_ne hxs]; rfl
    · simp
  obtain ⟨y, rfl⟩ := mkAlgHom_surjective (R := ℂ) (q := (1 : ℂˣ)) (n := r) h
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes c _).symm
  | grade1 i =>
    rw [mkAlgHom_ι]; exact hgen i
  | add x y hx hy =>
    rw [map_add, map_add]; exact hx.add_right hy
  | mul x y hx hy =>
    rw [map_mul, map_mul]; exact hx.mul_right hy

private theorem glToTensorEnd_mem_centralizer {m r : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    glToTensorEnd m r M ∈
      Subalgebra.centralizer ℂ (Set.range (jimbo (Fin m) (1 : ℂˣ) (n := r))) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨h, rfl⟩
  change (jimbo (Fin m) (1 : ℂˣ) h) * (∑ a : Fin m, ∑ b : Fin m, M a b • derivE a b) =
    (∑ a : Fin m, ∑ b : Fin m, M a b • derivE a b) * (jimbo (Fin m) (1 : ℂˣ) h)
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [(commute_derivE_jimbo_one a b h).eq]

/-- Explicit column-antisymmetrized highest-weight vector in `((Fin r → Fin m) →₀ ℂ)` for each
dominant nonnegative weight `μ ∈ domNonnegSumFinset m r`. -/
private theorem exists_glHighestWeight_in_tensorSpace {m r : ℕ} {μ : GlWeight m}
    (hμ : μ ∈ domNonnegSumFinset m r) :
    let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) ((Fin r → Fin m) →₀ ℂ) :=
      LieRingModule.compLieHom _ (glToTensorEnd m r)
    ∃ v : (Fin r → Fin m) →₀ ℂ,
      TauCeti.IsGlHighestWeightVector (fun j : Fin m ↦ (μ j : ℂ)) v := by
  classical
  rcases mem_domNonnegSumFinset.mp hμ with ⟨hdom, hnn, hsum⟩
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) ((Fin r → Fin m) →₀ ℂ) :=
    LieRingModule.compLieHom _ (glToTensorEnd m r)
  let colLen : Fin r → ℕ := fun k ↦ (Finset.univ.filter fun j : Fin m ↦ k.1 < (μ j).toNat).card
  have hcol_le : ∀ k : Fin r, colLen k ≤ m := fun k ↦ by
    calc colLen k ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  have hcol_sum : ∑ k : Fin r, colLen k = r := by
    have hswap : ∑ k : Fin r, colLen k =
        ∑ j : Fin m, (Finset.univ.filter fun k : Fin r ↦ k.1 < (μ j).toNat).card := by
      simp only [colLen, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hcard : ∀ j : Fin m,
        (Finset.univ.filter fun k : Fin r ↦ k.1 < (μ j).toNat).card = (μ j).toNat := by
      intro j
      have hle : (μ j).toNat ≤ r := by
        have h1 : μ j ≤ ∑ i : Fin m, μ i :=
          Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
        rw [show ∑ i : Fin m, μ i = (r : ℤ) from hsum] at h1; omega
      let e : {k : Fin r // k.1 < (μ j).toNat} ≃ Fin (μ j).toNat :=
        { toFun := fun k ↦ ⟨k.1.1, k.2⟩, invFun := fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩, i.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
    simp_rw [hcard]
    have hZ : ((∑ j : Fin m, (μ j).toNat : ℕ) : ℤ) = (r : ℤ) := by
      rw [Nat.cast_sum]
      calc ∑ j : Fin m, ((μ j).toNat : ℤ) = ∑ j : Fin m, μ j :=
            Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hnn j)
        _ = (r : ℤ) := hsum
    exact_mod_cast hZ
  have hcard_sigma : Fintype.card (Σ k : Fin r, Fin (colLen k)) = Fintype.card (Fin r) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simpa [Fintype.card_fin] using hcol_sum
  let idxEquiv : (Σ k : Fin r, Fin (colLen k)) ≃ Fin r := Fintype.equivOfCardEq hcard_sigma
  let w₀ : Fin r → Fin m := fun s ↦
    let p := idxEquiv.symm s
    ⟨p.2.1, lt_of_lt_of_le p.2.2 (hcol_le p.1)⟩
  let G := ∀ k : Fin r, Equiv.Perm (Fin (colLen k))
  let permOf : G → Equiv.Perm (Fin r) := fun σ ↦
    idxEquiv.symm.trans ((Equiv.sigmaCongrRight σ).trans idxEquiv)
  let signOf : G → ℂ := fun σ ↦ ∏ k : Fin r, ((Equiv.Perm.sign (σ k) : ℤ) : ℂ)
  let v : (Fin r → Fin m) →₀ ℂ :=
    ∑ σ : G, signOf σ • Finsupp.single (w₀ ∘ permOf σ) 1
  have hw₀_perm : ∀ (σ : G) (k : Fin r) (i : Fin (colLen k)),
      (w₀ (permOf σ (idxEquiv ⟨k, i⟩))).1 = (σ k i).1 := fun σ k i ↦ by
    dsimp only [w₀, permOf]
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply,
      Equiv.symm_apply_apply]
  have hv_ne : v ≠ 0 := by
    intro h0
    have hcoeff : Finsupp.applyAddHom w₀ v = 0 := by rw [h0]; rfl
    simp only [v, map_sum, Finsupp.applyAddHom_apply, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single (1 : G)] at hcoeff
    · have hp1 : permOf 1 = 1 := by ext s; simp [permOf]
      have hsign1 : signOf 1 = 1 := Finset.prod_eq_one fun k _ ↦ by
        change ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (colLen k))) : ℤ) : ℂ) = 1; simp
      simp only [hsign1, hp1, Equiv.Perm.coe_one, Function.comp_id, ↓reduceIte] at hcoeff
      exact one_ne_zero hcoeff
    · intro σ _ hσ
      have hne : w₀ ∘ permOf σ ≠ w₀ := by
        intro heq
        apply hσ; funext k; ext i
        have h1 := congrArg Fin.val (congrFun heq (idxEquiv ⟨k, i⟩))
        simp only [Function.comp_apply, hw₀_perm] at h1
        have h2 : (w₀ (idxEquiv ⟨k, i⟩)).1 = i.1 := by
          dsimp only [w₀]; rw [Equiv.symm_apply_apply]
        rw [h2] at h1
        exact h1
      simp only [hne, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ (1 : G)) h
  have hv_wt : ∀ j : Fin m,
      ⁅(Matrix.single j j 1 : Matrix (Fin m) (Fin m) ℂ), v⁆ = (μ j : ℂ) • v := by
    intro j
    change glToTensorEnd m r (Matrix.single j j 1) v = (μ j : ℂ) • v
    rw [glToTensorEnd_single]
    simp only [v, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_comm]
    congr 1
    rw [derivE_single]
    have hterm : ∀ s : Fin r,
        (if (w₀ ∘ permOf σ) s = j then
            Finsupp.single (Function.update (w₀ ∘ permOf σ) s j) (1 : ℂ)
          else 0) =
        (if (w₀ ∘ permOf σ) s = j then Finsupp.single (w₀ ∘ permOf σ) 1 else 0) := fun s ↦ by
      split_ifs with hs
      · rw [← hs, Function.update_eq_self]
      · rfl
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1
    have hcnt : (Finset.univ.filter fun s : Fin r ↦ (w₀ ∘ permOf σ) s = j).card = (μ j).toNat := by
      have hperm : (Finset.univ.filter fun s : Fin r ↦ (w₀ ∘ permOf σ) s = j).card =
          (Finset.univ.filter fun p : Σ k : Fin r, Fin (colLen k) ↦
            (p.2.1 : ℕ) = j.1).card := by
        refine Finset.card_bij (fun s _ ↦ idxEquiv.symm (permOf σ s)) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            w₀, Fin.ext_iff] at hs ⊢
          exact hs
        · intro s₁ _ s₂ _ h
          exact (permOf σ).injective (idxEquiv.symm.injective h)
        · intro p hp
          refine ⟨(permOf σ).symm (idxEquiv p), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            w₀, Fin.ext_iff] at hp ⊢
          rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
          exact hp
      rw [hperm]
      have hcol_iff : ∀ k : Fin r, j.1 < colLen k ↔ k.1 < (μ j).toNat := by
        intro k
        have hfilt : (Finset.univ.filter fun i : Fin m ↦ k.1 < (μ i).toNat) =
            Finset.univ.filter fun i : Fin m ↦ i.1 < colLen k := by
          have hdown : ∀ a b : Fin m, a ≤ b → k.1 < (μ b).toNat → k.1 < (μ a).toNat := by
            intro a b hab hb
            have hle := isDominant_antitone hdom hab
            omega
          by_cases he : (Finset.univ.filter fun i : Fin m ↦ k.1 < (μ i).toNat) =
              Finset.univ.filter fun i : Fin m ↦ i.1 < colLen k
          · exact he
          · exfalso
            let Sk := Finset.univ.filter fun i : Fin m ↦ k.1 < (μ i).toNat
            have hsub : ∀ i : Fin m, i ∈ Sk → i.1 < colLen k := by
              intro i hi
              have hle : (Finset.univ.filter fun a : Fin m ↦ a ≤ i).card ≤ Sk.card := by
                refine Finset.card_le_card fun a ha ↦ ?_
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ a,
                  hdown a i (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hi).2⟩
              have hcard_le : (Finset.univ.filter fun a : Fin m ↦ a ≤ i).card = i.1 + 1 := by
                let e : {a : Fin m // a ≤ i} ≃ Fin (i.1 + 1) :=
                  { toFun := fun a ↦ ⟨a.1.1, Nat.lt_succ_of_le a.2⟩
                    invFun := fun b ↦ ⟨⟨b.1, by omega⟩, Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp b.2)⟩
                    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
                rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
              change i.1 < Sk.card; omega
            have hcard_rhs :
                (Finset.univ.filter fun i : Fin m ↦ i.1 < colLen k).card = colLen k := by
              let e : {i : Fin m // i.1 < colLen k} ≃ Fin (colLen k) :=
                { toFun := fun i ↦ ⟨i.1.1, i.2⟩
                  invFun := fun b ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 (hcol_le k)⟩, b.2⟩
                  left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
              rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
            exact he (Finset.eq_of_subset_of_card_le
              (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub i hi⟩)
              (by rw [hcard_rhs]))
        have hmem := Finset.ext_iff.mp hfilt j
        simpa using hmem.symm
      have hcard_p : (Finset.univ.filter fun p : Σ k : Fin r, Fin (colLen k) ↦
          p.2.1 = j.1).card = (Finset.univ.filter fun k : Fin r ↦ k.1 < (μ j).toNat).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
        · intro p hp
          have h1 : p.2.1 = j.1 := (Finset.mem_filter.mp hp).2
          have hlt : j.1 < colLen p.1 := h1 ▸ p.2.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, (hcol_iff p.1).mp hlt⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1 : p₁.2.1 = j.1 := (Finset.mem_filter.mp hp₁).2
          have h2 : p₂.2.1 = j.1 := (Finset.mem_filter.mp hp₂).2
          rcases p₁ with ⟨k₁, i₁⟩; rcases p₂ with ⟨k₂, i₂⟩
          dsimp at heq h1 h2; subst heq
          congr 1; exact Fin.ext (h1.trans h2.symm)
        · intro k hk
          have hlt : j.1 < colLen k := (hcol_iff k).mpr (Finset.mem_filter.mp hk).2
          exact ⟨⟨k, ⟨j.1, hlt⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hcard_p]
      have hle : (μ j).toNat ≤ r := by
        have h1 : μ j ≤ ∑ i : Fin m, μ i :=
          Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)
        rw [show ∑ i : Fin m, μ i = (r : ℤ) from hsum] at h1; omega
      let e : {k : Fin r // k.1 < (μ j).toNat} ≃ Fin (μ j).toNat :=
        { toFun := fun k ↦ ⟨k.1.1, k.2⟩, invFun := fun i ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩, i.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
    rw [hcnt]
    exact_mod_cast Int.toNat_of_nonneg (hnn j)
  have hv_raise : ∀ a b : Fin m, a < b →
      ⁅(Matrix.single a b 1 : Matrix (Fin m) (Fin m) ℂ), v⁆ = 0 := by
    intro a b hab
    change glToTensorEnd m r (Matrix.single a b 1) v = 0
    rw [glToTensorEnd_single]
    simp only [v, map_sum, map_smul, derivE_single, Finset.smul_sum]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp idxEquiv, Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hbk : b.1 < colLen k
    · have hak : a.1 < colLen k := lt_trans hab hbk
      let a' : Fin (colLen k) := ⟨a.1, hak⟩
      let b' : Fin (colLen k) := ⟨b.1, hbk⟩
      have hab' : a' ≠ b' := fun h ↦
        (ne_of_lt hab) (Fin.ext (congrArg (Fin.val : Fin (colLen k) → ℕ) h))
      rw [Finset.sum_comm]
      have hcollapse : ∀ σ : G,
          (∑ i : Fin (colLen k),
            signOf σ •
              if (w₀ ∘ permOf σ) (idxEquiv ⟨k, i⟩) = b then
                Finsupp.single (Function.update (w₀ ∘ permOf σ) (idxEquiv ⟨k, i⟩) a) (1 : ℂ)
              else 0) =
          signOf σ •
            Finsupp.single
              (Function.update (w₀ ∘ permOf σ) (idxEquiv ⟨k, (σ k).symm b'⟩) a) 1 := by
        intro σ
        rw [Finset.sum_eq_single ((σ k).symm b')]
        · have heq : (w₀ ∘ permOf σ) (idxEquiv ⟨k, (σ k).symm b'⟩) = b := by
            apply Fin.ext
            rw [Function.comp_apply, hw₀_perm, Equiv.apply_symm_apply]
          simp only [heq, ↓reduceIte]
        · intro i _ hi
          have hne : (w₀ ∘ permOf σ) (idxEquiv ⟨k, i⟩) ≠ b := by
            intro heq
            apply hi
            have h1 : σ k i = b' := Fin.ext (by
              have := congrArg Fin.val heq
              rw [Function.comp_apply, hw₀_perm] at this
              exact this)
            rw [← h1, Equiv.symm_apply_apply]
          simp only [hne, ↓reduceIte, smul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hcollapse]
      let τ : G := Function.update (1 : G) k (Equiv.swap a' b')
      have hτ_mul : ∀ σ : G, (τ * σ) k = Equiv.swap a' b' * σ k := fun σ ↦ by
        change τ k * σ k = _; simp [τ]
      have hτ_ne : ∀ (σ : G) (k' : Fin r), k' ≠ k → (τ * σ) k' = σ k' := fun σ k' hk' ↦ by
        change τ k' * σ k' = _
        have h1 : τ k' = 1 := by dsimp only [τ]; rw [Function.update_of_ne hk']; rfl
        rw [h1, one_mul]
      have hτ_sign : ∀ σ : G, signOf (τ * σ) = -signOf σ := fun σ ↦ by
        simp only [signOf]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), hτ_mul, map_mul,
          Equiv.Perm.sign_swap hab', Units.val_mul, Units.val_neg, Units.val_one, Int.cast_mul,
          Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul]
        congr 2
        refine Finset.prod_congr rfl fun k' hk' ↦ ?_
        rw [hτ_ne σ k' (Finset.ne_of_mem_erase hk')]
      have hτ_word : ∀ σ : G,
          Function.update (w₀ ∘ permOf (τ * σ)) (idxEquiv ⟨k, ((τ * σ) k).symm b'⟩) a =
            Function.update (w₀ ∘ permOf σ) (idxEquiv ⟨k, (σ k).symm b'⟩) a := by
        intro σ
        funext s
        obtain ⟨⟨k', i⟩, rfl⟩ := idxEquiv.surjective s
        have hsym : ((τ * σ) k).symm b' = (σ k).symm a' := by
          rw [hτ_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap,
            Equiv.swap_apply_right]
        rw [hsym]
        by_cases hk' : k' = k
        · subst k'
          by_cases hi1 : i = (σ k).symm a'
          · subst hi1
            have hne : idxEquiv ⟨k, (σ k).symm a'⟩ ≠ idxEquiv ⟨k, (σ k).symm b'⟩ := by
              intro h; apply hab'
              have h1 := Sigma.mk.inj_iff.mp (idxEquiv.injective h)
              exact (σ k).symm.injective (eq_of_heq h1.2)
            rw [Function.update_self, Function.update_of_ne hne]
            apply Fin.ext
            rw [Function.comp_apply, hw₀_perm, Equiv.apply_symm_apply]
          · by_cases hi2 : i = (σ k).symm b'
            · subst hi2
              have hne : idxEquiv ⟨k, (σ k).symm b'⟩ ≠ idxEquiv ⟨k, (σ k).symm a'⟩ := by
                intro h; apply hab'
                have h1 := Sigma.mk.inj_iff.mp (idxEquiv.injective h)
                exact ((σ k).symm.injective (eq_of_heq h1.2)).symm
              rw [Function.update_of_ne hne, Function.update_self]
              apply Fin.ext
              rw [Function.comp_apply, hw₀_perm, hτ_mul, Equiv.Perm.mul_apply,
                Equiv.apply_symm_apply, Equiv.swap_apply_right]
            · have hne1 : idxEquiv ⟨k, i⟩ ≠ idxEquiv ⟨k, (σ k).symm a'⟩ := fun h ↦
                hi1 (eq_of_heq (Sigma.mk.inj_iff.mp (idxEquiv.injective h)).2)
              have hne2 : idxEquiv ⟨k, i⟩ ≠ idxEquiv ⟨k, (σ k).symm b'⟩ := fun h ↦
                hi2 (eq_of_heq (Sigma.mk.inj_iff.mp (idxEquiv.injective h)).2)
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
              apply Fin.ext
              rw [Function.comp_apply, Function.comp_apply, hw₀_perm, hw₀_perm, hτ_mul,
                Equiv.Perm.mul_apply]
              have hna : σ k i ≠ a' := fun h ↦ hi1 (by rw [← h, Equiv.symm_apply_apply])
              have hnb : σ k i ≠ b' := fun h ↦ hi2 (by rw [← h, Equiv.symm_apply_apply])
              rw [Equiv.swap_apply_of_ne_of_ne hna hnb]
        · have hne1 : idxEquiv ⟨k', i⟩ ≠ idxEquiv ⟨k, (σ k).symm a'⟩ := fun h ↦
            hk' (Sigma.mk.inj_iff.mp (idxEquiv.injective h)).1
          have hne2 : idxEquiv ⟨k', i⟩ ≠ idxEquiv ⟨k, (σ k).symm b'⟩ := fun h ↦
            hk' (Sigma.mk.inj_iff.mp (idxEquiv.injective h)).1
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          apply Fin.ext
          rw [Function.comp_apply, Function.comp_apply, hw₀_perm, hw₀_perm, hτ_ne σ k' hk']
      set Ssum := ∑ σ : G, signOf σ •
        Finsupp.single (Function.update (w₀ ∘ permOf σ) (idxEquiv ⟨k, (σ k).symm b'⟩) a) (1 : ℂ)
      have hneg : Ssum = -Ssum := by
        calc Ssum = ∑ σ : G, signOf (τ * σ) •
              Finsupp.single (Function.update (w₀ ∘ permOf (τ * σ))
                (idxEquiv ⟨k, ((τ * σ) k).symm b'⟩) a) (1 : ℂ) :=
              (Equiv.sum_comp (Equiv.mulLeft τ) _).symm
          _ = ∑ σ : G, -(signOf σ •
              Finsupp.single (Function.update (w₀ ∘ permOf σ)
                (idxEquiv ⟨k, (σ k).symm b'⟩) a) (1 : ℂ)) := by
              refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [hτ_sign, hτ_word, neg_smul]
          _ = -Ssum := by rw [Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) • Ssum = 0 := by
        rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel _
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
      have hne : (w₀ ∘ permOf σ) (idxEquiv ⟨k, i⟩) ≠ b := by
        intro heq
        have hlt : ((w₀ ∘ permOf σ) (idxEquiv ⟨k, i⟩)).1 < colLen k := by
          rw [Function.comp_apply, hw₀_perm]; exact (σ k i).2
        rw [heq] at hlt; exact hbk hlt
      simp only [hne, ↓reduceIte, smul_zero]
  exact ⟨v, TauCeti.isGlHighestWeightVector_iff.mpr ⟨hv_ne, hv_wt, hv_raise⟩⟩

/-- Action of `A = adjoin ℂ (range (glToTensorEnd m r))` on any `gl_m(ℂ)`-Lie submodule of the
tensor space `((Fin r → Fin m) →₀ ℂ)`. -/
private def lieSubmoduleAction {m r : ℕ}
    (L : let _ := LieRingModule.compLieHom ((Fin r → Fin m) →₀ ℂ) (glToTensorEnd m r)
         let _ := LieModule.compLieHom ((Fin r → Fin m) →₀ ℂ) (glToTensorEnd m r)
         LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) ((Fin r → Fin m) →₀ ℂ)) :
    Algebra.adjoin ℂ (Set.range (glToTensorEnd m r)) →ₐ[ℂ] Module.End ℂ L :=
  let V := (Fin r → Fin m) →₀ ℂ
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) V :=
    LieRingModule.compLieHom V (glToTensorEnd m r)
  let _ : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) V := LieModule.compLieHom V (glToTensorEnd m r)
  let stab : Subalgebra ℂ (Module.End ℂ V) :=
    { carrier := {f | ∀ w ∈ L, f w ∈ L}
      mul_mem' := fun hf hg w hw ↦ hf _ (hg w hw)
      one_mem' := fun _ hw ↦ hw
      add_mem' := fun hf hg w hw ↦ L.add_mem (hf w hw) (hg w hw)
      zero_mem' := fun _ _ ↦ L.zero_mem
      algebraMap_mem' := fun c _ hw ↦ L.smul_mem c hw }
  have hle : Algebra.adjoin ℂ (Set.range (glToTensorEnd m r)) ≤ stab := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨M, rfl⟩ w hw; exact L.lie_mem hw
  { toFun := fun a ↦
      { toFun := fun x ↦ ⟨a.1 x.1, hle a.2 x.1 x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add a.1 x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul a.1 c x.1) }
    map_one' := LinearMap.ext fun _ ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl
    map_zero' := LinearMap.ext fun _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl
    commutes' := fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl }

/-- **Classical tensor-space lower bound**:
$\sum_{\mu \in \Lambda_{\mathrm{dom}}(m, r)} (\dim_{\mathbb{C}} L(\mu))^2 \le
  \dim_{\mathbb{C}} Z_{\mathrm{End}((\mathbb{C}^m)^{\otimes r})}(\mathrm{im}(\mathrm{jimbo}_1))$. -/
theorem sum_sq_finrank_glIrreducible_le_centralizer_jimbo (m r : ℕ) :
    ∑ μ ∈ domNonnegSumFinset m r,
      (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 ≤
      Module.finrank ℂ
        (Subalgebra.centralizer ℂ (Set.range (jimbo (Fin m) (1 : ℂˣ) (n := r)))) := by
  classical
  let V := (Fin r → Fin m) →₀ ℂ
  let C := Subalgebra.centralizer ℂ (Set.range (jimbo (Fin m) (1 : ℂˣ) (n := r)))
  let A : Subalgebra ℂ (Module.End ℂ V) := Algebra.adjoin ℂ (Set.range (glToTensorEnd m r))
  have hAC : A ≤ C := by
    rw [Algebra.adjoin_le_iff]; rintro _ ⟨M, rfl⟩; exact glToTensorEnd_mem_centralizer M
  let _ : LieRingModule (Matrix (Fin m) (Fin m) ℂ) V :=
    LieRingModule.compLieHom V (glToTensorEnd m r)
  let _ : LieModule ℂ (Matrix (Fin m) (Fin m) ℂ) V :=
    LieModule.compLieHom V (glToTensorEnd m r)
  have hone : ∀ v : V, ⁅(1 : Matrix (Fin m) (Fin m) ℂ), v⁆ = (r : ℂ) • v := fun v ↦ by
    change glToTensorEnd m r 1 v = (r : ℂ) • v
    rw [glToTensorEnd_one, LinearMap.smul_apply, one_apply_eq_self]
  have hex_irred : ∀ μ : domNonnegSumFinset m r,
      ∃ L : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V,
        LieModule.IsIrreducible ℂ (Matrix (Fin m) (Fin m) ℂ) L ∧
        Nonempty (L ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆
          TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.1 j : ℂ))) := by
    intro μ
    obtain ⟨v, hhw⟩ := exists_glHighestWeight_in_tensorSpace μ.2
    let N : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V :=
      LieSubmodule.lieSpan ℂ (Matrix (Fin m) (Fin m) ℂ) {v}
    have hvN : v ∈ N := LieSubmodule.subset_lieSpan (Set.mem_singleton v)
    have hNne : N ≠ ⊥ := fun hbot ↦ hhw.ne_zero (by rw [hbot] at hvN; exact hvN)
    let propDims : Set ℕ :=
      {d | ∃ P : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V,
        P < N ∧ Module.finrank ℂ P.toSubmodule = d}
    have hprop_non : propDims.Nonempty := ⟨0, ⊥, bot_lt_iff_ne_bot.mpr hNne, by simp⟩
    have hprop_bdd : BddAbove propDims := ⟨Module.finrank ℂ N.toSubmodule, by
      rintro d ⟨P, hPN, rfl⟩; exact Submodule.finrank_mono hPN.le⟩
    let dmax := sSup propDims
    obtain ⟨P, hPN, hPd⟩ := Nat.sSup_mem hprop_non hprop_bdd
    obtain ⟨Q, hcompl⟩ := TauCeti.exists_isCompl_gl_of_forall_one_lie_eq_smul hone P
    let Llie : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V := N ⊓ Q
    have hLP_bot : P ⊓ Llie = ⊥ := by
      rw [eq_bot_iff]; intro x ⟨hxP, _, hxQ⟩
      have hx : x ∈ P ⊓ Q := ⟨hxP, hxQ⟩
      rw [hcompl.inf_eq_bot] at hx; exact hx
    have hLP_sup : P ⊔ Llie = N := by
      refine le_antisymm (sup_le hPN.le inf_le_left) fun x hxN ↦ ?_
      have hx : x ∈ P ⊔ Q := by rw [hcompl.sup_eq_top]; trivial
      rw [LieSubmodule.mem_sup] at hx
      rcases hx with ⟨p, hp, q, hq, rfl⟩
      have hqN : q ∈ N := by simpa using N.sub_mem hxN (hPN.le hp)
      rw [LieSubmodule.mem_sup]; exact ⟨p, hp, q, ⟨hqN, hq⟩, rfl⟩
    have hLlie_irred : ∀ R : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V,
        R ≤ Llie → R = ⊥ ∨ R = Llie := by
      intro R hRL
      have hPR_le : P ⊔ R ≤ N := sup_le hPN.le (hRL.trans inf_le_left)
      by_cases hPR_eq : P ⊔ R = N
      · right
        refine le_antisymm hRL fun x hxL ↦ ?_
        have hx : x ∈ P ⊔ R := hPR_eq.symm ▸ hxL.1
        rw [LieSubmodule.mem_sup] at hx
        rcases hx with ⟨p, hp, y, hyR, rfl⟩
        have hpL : p ∈ Llie := by simpa using Llie.sub_mem hxL (hRL hyR)
        have hp0 : p = 0 := by
          have : p ∈ P ⊓ Llie := ⟨hp, hpL⟩; rw [hLP_bot] at this; exact this
        simpa [hp0] using hyR
      · left
        have hPR_lt : P ⊔ R < N := lt_of_le_of_ne hPR_le hPR_eq
        have hle_d : Module.finrank ℂ (P ⊔ R).toSubmodule ≤ dmax :=
          le_csSup hprop_bdd ⟨P ⊔ R, hPR_lt, rfl⟩
        have hP_eq : P = P ⊔ R := by
          by_contra hne
          have hlt : P < P ⊔ R := lt_of_le_of_ne le_sup_left hne
          have hfin := Submodule.finrank_lt_finrank_of_lt
            (show P.toSubmodule < (P ⊔ R).toSubmodule from hlt)
          omega
        rw [eq_bot_iff]; intro x hxR
        have hx : x ∈ P ⊓ Llie := ⟨hP_eq.symm ▸ (le_sup_right : R ≤ P ⊔ R) hxR, hRL hxR⟩
        rw [hLP_bot] at hx; exact hx
    have hv_notP : v ∉ P := fun hvP ↦
      hPN.not_ge (LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hvP))
    have hv_sup : v ∈ P ⊔ Llie := hLP_sup.symm ▸ hvN
    rw [LieSubmodule.mem_sup] at hv_sup
    rcases hv_sup with ⟨vp, hvp, vl, hvl, hvpvl⟩
    have hvl_ne : vl ≠ 0 := by
      intro h0; subst h0; rw [add_zero] at hvpvl; exact hv_notP (hvpvl ▸ hvp)
    have hvl_hw : ∀ (M : Matrix (Fin m) (Fin m) ℂ) (c : ℂ),
        ⁅M, v⁆ = c • v → ⁅M, vl⁆ = c • vl := by
      intro M c hM
      have hdiff : (⁅M, vl⁆ - c • vl) = -(⁅M, vp⁆ - c • vp) := by
        have h1 : ⁅M, vp + vl⁆ = c • (vp + vl) := by rwa [hvpvl]
        rw [lie_add, smul_add] at h1
        exact eq_neg_of_add_eq_zero_left (by
          calc (⁅M, vl⁆ - c • vl) + (⁅M, vp⁆ - c • vp)
              = (⁅M, vp⁆ + ⁅M, vl⁆) - (c • vp + c • vl) := by abel
            _ = 0 := sub_eq_zero.mpr h1)
      have hmemP : ⁅M, vl⁆ - c • vl ∈ P := by
        rw [hdiff]; exact P.neg_mem (P.sub_mem (P.lie_mem hvp) (P.smul_mem c hvp))
      have hmemL : ⁅M, vl⁆ - c • vl ∈ Llie :=
        Llie.sub_mem (Llie.lie_mem hvl) (Llie.smul_mem c hvl)
      have h0 : ⁅M, vl⁆ - c • vl = 0 := by
        have : ⁅M, vl⁆ - c • vl ∈ P ⊓ Llie := ⟨hmemP, hmemL⟩
        rw [hLP_bot] at this; exact this
      exact sub_eq_zero.mp h0
    have _ : Nontrivial Llie := ⟨⟨vl, hvl⟩, 0, fun h ↦ hvl_ne (congrArg Subtype.val h)⟩
    have _ : Nontrivial (LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) Llie) :=
      nontrivial_lieSubmodule_of_nontrivial
    have hLlie_simple : LieModule.IsIrreducible ℂ (Matrix (Fin m) (Fin m) ℂ) Llie :=
      ⟨fun K ↦ by
        let Klie : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) V :=
          { carrier := Subtype.val '' (K : Set Llie)
            add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, K.add_mem hx hy, rfl⟩
            zero_mem' := ⟨0, K.zero_mem, rfl⟩
            smul_mem' := by rintro c _ ⟨x, hx, rfl⟩; exact ⟨c • x, K.smul_mem c hx, rfl⟩
            lie_mem := by rintro M _ ⟨x, hx, rfl⟩; exact ⟨⁅M, x⁆, K.lie_mem hx, rfl⟩ }
        rcases hLlie_irred Klie (by rintro _ ⟨x, _, rfl⟩; exact x.2) with hbot | htop
        · left; rw [eq_bot_iff]; intro x hx
          have hx' : x.1 ∈ Klie := ⟨x, hx, rfl⟩; rw [hbot] at hx'; exact Subtype.ext hx'
        · right; rw [eq_top_iff]; intro x _
          rcases (htop.symm ▸ x.2 : x.1 ∈ Klie) with ⟨y, hy, hyx⟩; exact Subtype.ext hyx ▸ hy⟩
    have hhwL : TauCeti.IsGlHighestWeightVector (fun j : Fin m ↦ (μ.1 j : ℂ))
        (⟨vl, hvl⟩ : Llie) := by
      refine TauCeti.isGlHighestWeightVector_iff.mpr
        ⟨fun h ↦ hvl_ne (congrArg Subtype.val h), fun j ↦ ?_, fun a b hab ↦ ?_⟩
      · exact Subtype.ext (hvl_hw _ _ (hhw.lie_single_self_eq_smul j))
      · exact Subtype.ext (by
          simpa using hvl_hw (Matrix.single a b 1) 0 (by simpa using hhw.lie_single_eq_zero hab))
    exact ⟨Llie, hLlie_simple,
      TauCeti.nonempty_lieModuleEquiv_glIrreducible hhw.isGlDominantIntegral hhwL⟩
  choose L hL_irred hL_equiv using hex_irred
  let _ : ∀ μ : domNonnegSumFinset m r, Module A (L μ) :=
    fun μ ↦ Module.compHom (L μ) (lieSubmoduleAction (L μ)).toRingHom
  let _ : ∀ μ : domNonnegSumFinset m r, IsScalarTower ℂ A (L μ) := fun μ ↦
    { smul_assoc := fun c a x ↦ Subtype.ext (by
        change (c • a.1) x.1 = c • a.1 x.1; simp) }
  have _ : ∀ μ : domNonnegSumFinset m r, FiniteDimensional ℂ (L μ) := fun μ ↦
    inferInstanceAs (FiniteDimensional ℂ (L μ).toSubmodule)
  have _ : ∀ μ : domNonnegSumFinset m r, IsSimpleModule A (L μ) := fun μ ↦ by
    have _ : Nontrivial (L μ) := by
      by_contra h; rw [not_nontrivial_iff_subsingleton] at h
      exact bot_ne_top (Subsingleton.elim (⊥ : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) (L μ)) ⊤)
    have _ : Nontrivial (Submodule A (L μ)) := by
      refine ⟨⊥, ⊤, fun h ↦ ?_⟩
      obtain ⟨x, hx⟩ := exists_ne (0 : L μ)
      have hx_top : x ∈ (⊤ : Submodule A (L μ)) := trivial
      rw [← h] at hx_top; exact hx hx_top
    have _ : IsSimpleOrder (Submodule A (L μ)) :=
      ⟨fun K ↦ by
        let Klie : LieSubmodule ℂ (Matrix (Fin m) (Fin m) ℂ) (L μ) :=
          { toSubmodule := K.restrictScalars ℂ
            lie_mem := fun {M x} hx ↦
              K.smul_mem ⟨glToTensorEnd m r M, Algebra.subset_adjoin ⟨M, rfl⟩⟩ hx }
        rcases IsSimpleOrder.eq_bot_or_eq_top Klie with hbot | htop
        · left; ext x; exact SetLike.ext_iff.mp hbot x
        · right; ext x; exact SetLike.ext_iff.mp htop x⟩
    exact ⟨⟩
  have hL_split : ∀ μ : domNonnegSumFinset m r, Module.IsSchurSplit ℂ A (L μ) := fun _ ↦
    Module.IsSchurSplit.of_isAlgClosed
  have hL_noniso : Pairwise fun μ₁ μ₂ : domNonnegSumFinset m r ↦
      IsEmpty (L μ₁ ≃ₗ[A] L μ₂) := by
    intro μ₁ μ₂ hne
    refine ⟨fun e ↦ hne ?_⟩
    obtain ⟨e₁⟩ := hL_equiv μ₁
    obtain ⟨e₂⟩ := hL_equiv μ₂
    let eLie : L μ₁ ≃ₗ⁅ℂ,Matrix (Fin m) (Fin m) ℂ⁆ L μ₂ :=
      { toFun := e
        invFun := e.symm
        left_inv := e.left_inv
        right_inv := e.right_inv
        map_add' := fun x y ↦ map_add e x y
        map_smul' := fun c x ↦ by
          change e (c • x) = c • e x
          rw [← algebraMap_smul A c x, ← algebraMap_smul A c (e x), map_smul]
        map_lie' := fun {M x} ↦
          e.map_smul ⟨glToTensorEnd m r M, Algebra.subset_adjoin ⟨M, rfl⟩⟩ x }
    have hdom₁ : TauCeti.IsGlDominantIntegral (fun j : Fin m ↦ (μ₁.1 j : ℂ)) :=
      TauCeti.isGlDominantIntegral_intCast (isDominant_antitone (mem_domNonnegSumFinset.mp μ₁.2).1)
    have hdom₂ : TauCeti.IsGlDominantIntegral (fun j : Fin m ↦ (μ₂.1 j : ℂ)) :=
      TauCeti.isGlDominantIntegral_intCast (isDominant_antitone (mem_domNonnegSumFinset.mp μ₂.2).1)
    have heqC := (TauCeti.nonempty_lieModuleEquiv_glIrreducible_iff hdom₁ hdom₂).mp
      ⟨e₁.symm.trans (eLie.trans e₂)⟩
    apply Subtype.ext; funext j
    have hj := congrFun heqC j
    exact_mod_cast hj
  have hsurj := Module.IsSchurSplit.piLsmul_surjective (k := ℂ) (A := A)
    (S := fun μ : domNonnegSumFinset m r ↦ (L μ : Type)) hL_split hL_noniso
  have hle1 := LinearMap.finrank_le_finrank_of_surjective
    (f := (Algebra.piLsmul ℂ A (fun μ : domNonnegSumFinset m r ↦ (L μ : Type))).toLinearMap) hsurj
  have hle2 : Module.finrank ℂ A ≤ Module.finrank ℂ C :=
    Submodule.finrank_mono (show A.toSubmodule ≤ C.toSubmodule from hAC)
  have hfin_pi : Module.finrank ℂ (∀ μ : domNonnegSumFinset m r, Module.End ℂ (L μ)) =
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
    rw [Module.finrank_pi_fintype]
    have hterm : ∀ μ : domNonnegSumFinset m r,
        Module.finrank ℂ (Module.End ℂ (L μ)) =
          (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.1 j : ℂ)))) ^ 2 := by
      intro μ
      rw [Module.finrank_linearMap, sq]
      obtain ⟨e⟩ := hL_equiv μ
      rw [e.toLinearEquiv.finrank_eq]
    simp_rw [hterm]
    exact Finset.sum_coe_sort (domNonnegSumFinset m r)
      (fun μ ↦ (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2)
  rw [hfin_pi] at hle1
  exact hle1.trans hle2

end TensorSpaceLowerBound

end Papers.arxiv_1210_6437
