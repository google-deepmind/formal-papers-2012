/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgBridge
public import Papers.arxiv_1210_6437.DotAlgWedderburn

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Doty's Semisimplicity Theorem for Finite-Weight Quotients of $\dot{U}(\mathfrak{gl}_m)$

Formalizes Lemma 4.4.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`), proved unconditionally under standard Lean axioms for every
characteristic-zero field `K` and transcendental parameter `u : Kˣ`:

1. **Canonical irreducible modules `dotAlgIrred` and Squeeze 2**: matches `PartitionBounded m r`
   bijectively with `domNonnegSumFinset m r` via maximal-height active weights, identifies each
   multiplicity space `M lam` with `dotAlgIrred K u μ hdom`, and proves
   `finrank K (dotAlgIrred K u μ hdom) = finrank ℂ (TauCeti.glIrreducible m μ)`.
2. **Shift invariance and Squeeze 3 (Lemma 4.4.2)**: establishes the split-semisimple Wedderburn
   decompositions `dotAlgRingDominatedEquivPiEnd`, `dotyTheoremDotAlgQuot`, and
   `dotyTheoremDotAlgTrunc` for every dominant `lam : GlWeight m` and every `K_deg ≤ m * n`,
   together with `IsSemisimpleRing` instances.
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct HeckeAlgebra
open Finset MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra HeckeAlgebra

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Reindexing Products of Endomorphism Algebras -/

section PiEndCongr

/-- Reindexing a product of endomorphism algebras along an index equivalence `eIdx : κ ≃ ι` and
linear equivalences `eV : ∀ j : κ, W j ≃ₗ[K] V (eIdx j)`. -/
private def piEndCongr {K : Type u} [Field K] {ι κ : Type*}
    (V : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (W : κ → Type u) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    (eIdx : κ ≃ ι) (eV : ∀ j : κ, W j ≃ₗ[K] V (eIdx j)) :
    (∀ i : ι, Module.End K (V i)) ≃ₐ[K] (∀ j : κ, Module.End K (W j)) := by
  let Φ : (∀ i : ι, Module.End K (V i)) →ₐ[K] (∀ j : κ, Module.End K (W j)) :=
    { toFun := fun f j ↦ (eV j).symm.toLinearMap.comp ((f (eIdx j)).comp (eV j).toLinearMap)
      map_one' := by
        funext j; apply LinearMap.ext; intro x; simp [one_apply_eq_self]
      map_mul' := fun f g ↦ by
        funext j; apply LinearMap.ext; intro x; simp [mul_apply_eq_comp]
      map_zero' := by
        funext j; apply LinearMap.ext; intro x; simp
      map_add' := fun f g ↦ by
        funext j; apply LinearMap.ext; intro x; simp
      commutes' := fun c ↦ by
        funext j; apply LinearMap.ext; intro x
        simp [Algebra.algebraMap_eq_smul_one, one_apply_eq_self] }
  have hinj : Function.Injective Φ := by
    intro f₁ f₂ hEq
    funext i
    have hstep : ∀ (i' : ι) (j : κ), eIdx j = i' → f₁ i' = f₂ i' := by
      intro i' j hj
      subst hj
      have hjEq := congrFun hEq j
      apply LinearMap.ext; intro y
      have hy := congrArg (fun φ : Module.End K (W j) ↦ eV j (φ ((eV j).symm y))) hjEq
      simpa [Φ] using hy
    exact hstep i (eIdx.symm i) (eIdx.apply_symm_apply i)
  have hsurj : Function.Surjective Φ := by
    intro g
    let castV : ∀ {i₁ i₂ : ι}, i₁ = i₂ → V i₁ ≃ₗ[K] V i₂ := fun h ↦ by
      subst h; exact LinearEquiv.refl K _
    let f : ∀ i : ι, Module.End K (V i) := fun i ↦
      let j := eIdx.symm i
      let e1 : W j ≃ₗ[K] V i := (eV j).trans (castV (eIdx.apply_symm_apply i))
      e1.toLinearMap.comp ((g j).comp e1.symm.toLinearMap)
    refine ⟨f, funext fun j ↦ ?_⟩
    have hstep : ∀ (j' : κ) (hj : j' = j),
        let e1 : W j' ≃ₗ[K] V (eIdx j) := (eV j').trans (castV (congrArg eIdx hj))
        (eV j).symm.toLinearMap.comp
          ((e1.toLinearMap.comp ((g j').comp e1.symm.toLinearMap)).comp (eV j).toLinearMap) =
          g j := by
      intro j' hj; subst hj
      apply LinearMap.ext; intro x
      simp [castV]
    exact hstep (eIdx.symm (eIdx j)) (eIdx.symm_apply_apply j)
  exact AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩

end PiEndCongr

/-! ### 2. Canonical Irreducible Modules `dotAlgIrred` and Squeeze 2 -/

section DotAlgIrredAndSqueeze2

open DotAlgRing

/-- The canonical irreducible highest-weight `DotAlgRing K u (dominatedFinset μ)`-module
`dotAlgIrred K u μ hdom := cyclicIdeal K u (dominatedFinset μ) μ`, for any dominant `μ`. -/
abbrev dotAlgIrred (K : Type u) [Field K] (u : Kˣ) {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ) :
    Type u :=
  DotAlgRing.cyclicIdeal K u (dominatedFinset μ)
    ⟨μ, (mem_dominatedFinset μ).mpr (dominates_refl hdom)⟩

instance instFiniteDimensionalDotAlgIrred (K : Type u) [Field K] (u : Kˣ) {m : ℕ}
    (μ : GlWeight m) (hdom : IsDominant μ) :
    FiniteDimensional K (dotAlgIrred K u μ hdom) :=
  DotAlgRing.cyclicIdeal_moduleFinite K u (dominatedFinset μ)
    ⟨μ, (mem_dominatedFinset μ).mpr (dominates_refl hdom)⟩

/-- Transporting `dotAlgIrred K u μ hdom` along a constant weight shift `shiftWeight c`. -/
def dotAlgIrredShiftEquiv (K : Type u) [Field K] (u : Kˣ) {m : ℕ}
    (μ : GlWeight m) (hdom : IsDominant μ) (c : ℤ) :
    dotAlgIrred K u μ hdom ≃ₗ[K]
      dotAlgIrred K u (shiftWeight c μ) ((isDominant_shiftWeight c μ).mpr hdom) := by
  let S₁ := dominatedFinset μ
  let S₂ := dominatedFinset (shiftWeight c μ)
  have hS : S₁.image (shiftWeight c) = S₂ := (dominatedFinset_shiftWeight c μ).symm
  let eAlg : DotAlgRing K u S₁ ≃ₐ[K] DotAlgRing K u S₂ :=
    (DotAlgRing.shiftEquiv (R := K) u S₁ c).trans (DotAlgRing.equivOfEq (R := K) u hS)
  let μ₁ : S₁ := ⟨μ, (mem_dominatedFinset μ).mpr (dominates_refl hdom)⟩
  let μ₂ : S₂ := ⟨shiftWeight c μ,
    (mem_dominatedFinset _).mpr (dominates_refl ((isDominant_shiftWeight c μ).mpr hdom))⟩
  have he_idemp : eAlg (idemp u μ₁) = idemp u μ₂ := by
    simp only [eAlg, AlgEquiv.trans_apply, DotAlgRing.shiftEquiv_idemp, DotAlgRing.equivOfEq_idemp]
    rfl
  refine LinearEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨eAlg x.val, by
        rw [mem_cyclicIdeal_iff]
        have hx := (mem_cyclicIdeal_iff μ₁ x.val).mp x.property
        rw [← he_idemp, ← map_mul, hx]⟩
       map_add' := fun x y ↦ Subtype.ext (map_add eAlg x.val y.val)
       map_smul' := fun r x ↦ Subtype.ext (map_smul eAlg r x.val) } :
      dotAlgIrred K u μ hdom →ₗ[K] dotAlgIrred K u (shiftWeight c μ) _)
    ⟨fun x y h ↦ Subtype.ext (eAlg.injective (congrArg (fun z : dotAlgIrred K u _ _ ↦ z.val) h)),
      fun y ↦ ?_⟩
  refine ⟨⟨eAlg.symm y.val, ?_⟩, Subtype.ext (eAlg.apply_symm_apply y.val)⟩
  rw [mem_cyclicIdeal_iff]
  apply eAlg.injective
  rw [map_mul, eAlg.apply_symm_apply, he_idemp]
  exact (mem_cyclicIdeal_iff μ₂ y.val).mp y.property

/-- Helper: factoring a `DotAlgRing K u S`-representation through `restrictFinset hSub` when every
idempotent outside `S'` acts as zero. -/
private def factorDotAlgRep {K : Type u} [Field K] (u : Kˣ) {m : ℕ}
    {S' S : Finset (GlWeight m)} (hSub : S' ⊆ S) {M : Type*} [AddCommGroup M] [Module K M]
    (ρ : DotAlgRing K u S →ₐ[K] Module.End K M)
    (hvanish : ∀ ν : S, ν.val ∉ S' → ρ (idemp u ν) = 0) :
    DotAlgRing K u S' →ₐ[K] Module.End K M :=
  let emb : S' → S := fun η ↦ ⟨η.val, hSub η.property⟩
  let Φ : FreeAlgebra K (DotAlgGen m S') →ₐ[K] Module.End K M :=
    FreeAlgebra.lift K fun g ↦ match g with
      | .idemp η => ρ (idemp u (emb η))
      | .genE i => ρ (genE u i)
      | .genF i => ρ (genF u i)
  RingQuot.liftAlgHom K ⟨Φ, by
    intro a b hr
    cases hr with
    | idemp_mul ν ν' =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, idemp_mul]
      by_cases h : ν = ν'
      · subst h; simp
      · have hne : emb ν ≠ emb ν' := fun hEq ↦ h (Subtype.ext (congrArg (fun x : S ↦ x.val) hEq))
        simp [h, hne]
    | sum_idemp =>
      simp only [map_sum, map_one, Φ, FreeAlgebra.lift_ι_apply]
      have hsum : (∑ η : S', ρ (idemp u (emb η))) = ∑ ν : S, ρ (idemp u ν) := by
        refine Finset.sum_bij_ne_zero (fun η _ _ ↦ emb η) (fun _ _ _ ↦ Finset.mem_univ _)
          (fun η₁ _ _ η₂ _ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) h))
          (fun ν _ hne ↦ by
            have hm : ν.val ∈ S' := by by_contra hnot; exact hne (hvanish ν hnot)
            exact ⟨⟨ν.val, hm⟩, Finset.mem_univ _, hne, Subtype.ext rfl⟩)
          (fun _ _ _ ↦ rfl)
      rw [hsum, ← map_sum, sum_idemp, map_one]
    | e_mul_idemp i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, e_mul_idemp]
      simp only [emb]
      by_cases h1 : ν.val + simpleRoot i ∈ S'
      · have h2 : ν.val + simpleRoot i ∈ S := hSub h1
        simp only [h1, h2, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply]
      · by_cases h2 : ν.val + simpleRoot i ∈ S
        · simp only [h1, h2, ↓reduceDIte, map_mul, hvanish ⟨ν.val + simpleRoot i, h2⟩ h1, zero_mul,
            map_zero]
        · simp only [h1, h2, ↓reduceDIte, map_zero]
    | idemp_mul_e i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, idemp_mul_e]
      simp only [emb]
      by_cases h1 : ν.val - simpleRoot i ∈ S'
      · have h2 : ν.val - simpleRoot i ∈ S := hSub h1
        simp only [h1, h2, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply]
      · by_cases h2 : ν.val - simpleRoot i ∈ S
        · simp only [h1, h2, ↓reduceDIte, map_mul, hvanish ⟨ν.val - simpleRoot i, h2⟩ h1, mul_zero,
            map_zero]
        · simp only [h1, h2, ↓reduceDIte, map_zero]
    | f_mul_idemp i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, f_mul_idemp]
      simp only [emb]
      by_cases h1 : ν.val - simpleRoot i ∈ S'
      · have h2 : ν.val - simpleRoot i ∈ S := hSub h1
        simp only [h1, h2, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply]
      · by_cases h2 : ν.val - simpleRoot i ∈ S
        · simp only [h1, h2, ↓reduceDIte, map_mul, hvanish ⟨ν.val - simpleRoot i, h2⟩ h1, zero_mul,
            map_zero]
        · simp only [h1, h2, ↓reduceDIte, map_zero]
    | idemp_mul_f i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, idemp_mul_f]
      simp only [emb]
      by_cases h1 : ν.val + simpleRoot i ∈ S'
      · have h2 : ν.val + simpleRoot i ∈ S := hSub h1
        simp only [h1, h2, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply]
      · by_cases h2 : ν.val + simpleRoot i ∈ S
        · simp only [h1, h2, ↓reduceDIte, map_mul, hvanish ⟨ν.val + simpleRoot i, h2⟩ h1, mul_zero,
            map_zero]
        · simp only [h1, h2, ↓reduceDIte, map_zero]
    | ef_comm_same i =>
      simp only [map_sub, map_mul, map_sum, map_smul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ← map_sub, ef_comm_same, map_sum]
      symm
      refine Finset.sum_bij_ne_zero (fun η _ _ ↦ emb η) (fun _ _ _ ↦ Finset.mem_univ _)
        (fun η₁ _ _ η₂ _ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) h))
        (fun ν _ hne ↦ by
          have hm : ν.val ∈ S' := by
            by_contra hnot; apply hne; rw [map_smul, hvanish ν hnot, smul_zero]
          refine ⟨⟨ν.val, hm⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
          intro h0; apply hne; simpa [map_smul] using h0)
        (fun _ _ _ ↦ by simp [emb, map_smul])
    | ef_comm_ne hij =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ef_comm_ne hij]
    | serre_e hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_smul,
        serre_e hadj]
    | serre_f hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_smul,
        serre_f hadj]
    | ee_comm hfar =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ee_comm hfar]
    | ff_comm hfar =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, ← map_mul, ff_comm hfar]⟩

private theorem factorDotAlgRep_comp_restrictFinset {K : Type u} [Field K] (u : Kˣ) {m : ℕ}
    {S' S : Finset (GlWeight m)} (hSub : S' ⊆ S) {M : Type*} [AddCommGroup M] [Module K M]
    (ρ : DotAlgRing K u S →ₐ[K] Module.End K M)
    (hvanish : ∀ ν : S, ν.val ∉ S' → ρ (idemp u ν) = 0) :
    (factorDotAlgRep u hSub ρ hvanish).comp (DotAlgRing.restrictFinset u hSub) = ρ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext; funext g
  cases g with
  | idemp ν =>
    -- Unfold `AlgHom.comp` and `RingQuot.mkAlgHom` on the generator `idemp u ν`.
    change factorDotAlgRep u hSub ρ hvanish (DotAlgRing.restrictFinset u hSub (idemp u ν)) =
      ρ (idemp u ν)
    rw [DotAlgRing.restrictFinset_idemp]
    by_cases hm : ν.val ∈ S'
    · simp only [hm, ↓reduceDIte, factorDotAlgRep, idemp, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply]
    · simp only [hm, ↓reduceDIte, map_zero, hvanish ν hm]
  | genE i =>
    -- Unfold `AlgHom.comp` and `RingQuot.mkAlgHom` on the generator `genE u i`.
    change factorDotAlgRep u hSub ρ hvanish (DotAlgRing.restrictFinset u hSub (genE u i)) =
      ρ (genE u i)
    rw [DotAlgRing.restrictFinset_genE]
    simp [factorDotAlgRep, genE]
  | genF i =>
    -- Unfold `AlgHom.comp` and `RingQuot.mkAlgHom` on the generator `genF u i`.
    change factorDotAlgRep u hSub ρ hvanish (DotAlgRing.restrictFinset u hSub (genF u i)) =
      ρ (genF u i)
    rw [DotAlgRing.restrictFinset_genF]
    simp [factorDotAlgRep, genF]

/-- Any `DotAlgRing K u S` algebra homomorphism on `dotAlgIrred K u μ hdom` induced via
`restrictFinset` for `dominatedFinset μ ⊆ S`. -/
def dotAlgIrredRep {K : Type u} [Field K] (u : Kˣ) {m : ℕ} {S : Finset (GlWeight m)}
    {μ : GlWeight m} (hdom : IsDominant μ) (hSub : dominatedFinset μ ⊆ S) :
    DotAlgRing K u S →ₐ[K] Module.End K (dotAlgIrred K u μ hdom) :=
  (Algebra.lsmul K K (dotAlgIrred K u μ hdom)).comp (DotAlgRing.restrictFinset u hSub)

theorem dotAlgIrredRep_eq {K : Type u} [Field K] (u : Kˣ) {m : ℕ} {S : Finset (GlWeight m)}
    {μ : GlWeight m} (hdom : IsDominant μ) (hSub : dominatedFinset μ ⊆ S)
    (a : DotAlgRing K u S) :
    dotAlgIrredRep u hdom hSub a =
      Algebra.lsmul K K (dotAlgIrred K u μ hdom) (DotAlgRing.restrictFinset u hSub a) := by rfl

/-- If `ρ : A →ₐ[K] End_K(M)` is surjective and `M` is nontrivial, then `M` is a simple
`A`-module under `Module.compHom M ρ.toRingHom`. -/
private theorem isSimpleModule_of_surj_end {K : Type u} [Field K] {A M : Type*} [Ring A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Nontrivial M]
    (ρ : A →ₐ[K] Module.End K M) (hsurj : Function.Surjective ρ) :
    let _ : Module A M := Module.compHom M ρ.toRingHom
    IsSimpleModule A M := by
  let _ : Module A M := Module.compHom M ρ.toRingHom
  have _ : IsSimpleOrder (Submodule A M) :=
    { eq_bot_or_eq_top := fun N ↦ by
        by_cases hN : N = ⊥
        · exact Or.inl hN
        · right
          rw [Submodule.eq_top_iff']
          have hne : ∃ x ∈ N, x ≠ 0 := by
            by_contra hall; push Not at hall; apply hN; ext x
            simp only [Submodule.mem_bot]
            exact ⟨hall x, fun h ↦ h ▸ N.zero_mem⟩
          rcases hne with ⟨x, hxN, hx0⟩
          intro y
          let bM := Module.Basis.ofVectorSpace K M
          have hex_j : ∃ j, bM.repr x j ≠ 0 := by
            by_contra hall; push Not at hall; apply hx0; apply bM.repr.injective
            ext j; simp [hall j]
          rcases hex_j with ⟨j₀, hj₀⟩
          let φ : M →ₗ[K] K := (bM.repr x j₀)⁻¹ • ((Finsupp.lapply j₀).comp bM.repr.toLinearMap)
          let f : Module.End K M := LinearMap.smulRight φ y
          obtain ⟨a, ha⟩ := hsurj f
          have hax : a • x = y := by
            -- Unfold the `Module.compHom` scalar action `a • x` to `ρ a x`.
            change ρ a x = y
            rw [ha]
            simp [f, φ, inv_mul_cancel₀ hj₀]
          rw [← hax]
          exact N.smul_mem a hxN }
  exact ⟨⟩

/-- Every nontrivial simple `DotAlgRing K u S`-module (with `u` transcendental) has a dominant
maximal-height highest weight `μ : S` whose dominated set contains all active weights. -/
private theorem exists_hw_of_dotAlgSimple {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} {S : Finset (GlWeight m)} {M : Type*}
    [AddCommGroup M] [Module K M] [Nontrivial M]
    (ρ : DotAlgRing K u S →ₐ[K] Module.End K M)
    (hsimp : let _ : Module (DotAlgRing K u S) M := Module.compHom M ρ.toRingHom
      IsSimpleModule (DotAlgRing K u S) M) :
    ∃ (μ : S) (v : M),
      v ≠ 0 ∧ ρ (idemp u μ) v = v ∧
      (∀ i : Fin (m - 1), ρ (genE u i) v = 0) ∧
      IsDominant μ.val ∧
      (∀ ν : S, ν.val ∉ dominatedFinset μ.val → ρ (idemp u ν) = 0) := by
  classical
  let _ : Module (DotAlgRing K u S) M := Module.compHom M ρ.toRingHom
  have _ : IsScalarTower K (DotAlgRing K u S) M :=
    ⟨fun c a x ↦ by
      -- Unfold the `Module.compHom` scalar action `(c • a) • x` to `ρ (c • a) x`.
      change ρ (c • a) x = c • ρ a x; rw [map_smul, LinearMap.smul_apply]⟩
  have _ : IsSimpleModule (DotAlgRing K u S) M := hsimp
  let active : Finset S := Finset.univ.filter fun ν : S ↦ ρ (idemp u ν) ≠ 0
  have hact_ne : active.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h1 : ρ 1 = 0 := by
      rw [← sum_idemp (R := K) (u := u) (S := S), map_sum]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      by_contra hne
      have : ν ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hempty] at this; exact Finset.notMem_empty _ this
    rw [map_one] at h1
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (by simpa using congrArg (fun f : Module.End K M ↦ f x) h1)
  obtain ⟨μ, hμ_act, hμ_max⟩ := Finset.exists_max_image active (fun ν ↦ weightHeight ν.val) hact_ne
  have hμ_ne : ρ (idemp u μ) ≠ 0 := (Finset.mem_filter.mp hμ_act).right
  have hex_v : ∃ v₀ : M, ρ (idemp u μ) v₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hμ_ne; apply LinearMap.ext; intro x; exact hall x
  rcases hex_v with ⟨v₀, hv₀⟩
  let v : M := ρ (idemp u μ) v₀
  have hv_ne : v ≠ 0 := hv₀
  have hv_wt : ρ (idemp u μ) v = v := by
    -- Unfold `v` and rewrite `f (g v₀)` as `(f * g) v₀` in `Module.End K M`.
    change (ρ (idemp u μ) * ρ (idemp u μ)) v₀ = _
    rw [← map_mul, idemp_mul]; simp [v]
  have hv_E : ∀ i : Fin (m - 1), ρ (genE u i) v = 0 := by
    intro i
    rw [← hv_wt]
    -- Rewrite `f (g v)` as `(f * g) v` in `Module.End K M`.
    change (ρ (genE u i) * ρ (idemp u μ)) v = _
    rw [← map_mul, e_mul_idemp]
    by_cases hm : μ.val + simpleRoot i ∈ S
    · simp only [hm, ↓reduceDIte, map_mul, mul_apply_eq_comp]
      have hzero : ρ (idemp u ⟨μ.val + simpleRoot i, hm⟩) = 0 := by
        by_contra hne
        have hmem_act : ⟨μ.val + simpleRoot i, hm⟩ ∈ active :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        have hle := hμ_max ⟨μ.val + simpleRoot i, hm⟩ hmem_act
        rw [weightHeight_add, weightHeight_simpleRoot] at hle
        omega
      rw [hzero]; rfl
    · simp only [hm, ↓reduceDIte, map_zero, LinearMap.zero_apply]
  have hdom : IsDominant μ.val :=
    isDominant_of_max_weightHeight hq (M := M) hv_ne (by exact hv_wt) (by exact hv_E)
  have hvan : ∀ ν : S, ν.val ∉ dominatedFinset μ.val → ρ (idemp u ν) = 0 := by
    intro ν hnot
    by_contra hne
    have hex_w : ∃ w₀ : M, ρ (idemp u ν) w₀ ≠ 0 := by
      by_contra hall; push Not at hall; apply hne; apply LinearMap.ext; intro x; exact hall x
    rcases hex_w with ⟨w₀, hw₀⟩
    let w : M := ρ (idemp u ν) w₀
    have hw_wt : ρ (idemp u ν) w = w := by
      -- Unfold `w` and rewrite `f (g w₀)` as `(f * g) w₀` in `Module.End K M`.
      change (ρ (idemp u ν) * ρ (idemp u ν)) w₀ = _
      rw [← map_mul, idemp_mul]; simp [w]
    exact hnot (active_weight_mem_dominatedFinset hq (M := M) hv_ne (by exact hv_wt)
      (by exact hv_E) hw₀ (by exact hw_wt))
  exact ⟨μ, v, hv_ne, hv_wt, hv_E, hdom, hvan⟩

/-- Two `DotAlgRing K u S`-representations separated by an element `a` (acting as `0` on `M₁` and
`1` on `M₂`) cannot share a highest weight `μ : S`. -/
private theorem false_of_same_hw_separated {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (ρ₁ : DotAlgRing K u S →ₐ[K] Module.End K M₁)
    (ρ₂ : DotAlgRing K u S →ₐ[K] Module.End K M₂)
    {μ : S} {v₁ : M₁} {v₂ : M₂}
    (hv₁_ne : v₁ ≠ 0) (hv₁_wt : ρ₁ (idemp u μ) v₁ = v₁)
    (hv₁_E : ∀ i : Fin (m - 1), ρ₁ (genE u i) v₁ = 0)
    (hv₂_ne : v₂ ≠ 0) (hv₂_wt : ρ₂ (idemp u μ) v₂ = v₂)
    (hv₂_E : ∀ i : Fin (m - 1), ρ₂ (genE u i) v₂ = 0)
    (a : DotAlgRing K u S) (ha1 : ρ₁ a = 0) (ha2 : ρ₂ a = 1) : False := by
  have hmem_span : a ∈ Submodule.span K
      {x : DotAlgRing K u S |
        ∃ (l₁ l₂ : List (Fin (m - 1))) (ξ : S),
          x = wordF u l₁ * wordE u l₂ * idemp u ξ} := by
    rw [span_wordF_wordE_idemp_eq_top]; trivial
  have hscalar_pair : ∀ x ∈ Submodule.span K
      {x : DotAlgRing K u S |
        ∃ (l₁ l₂ : List (Fin (m - 1))) (ξ : S),
          x = wordF u l₁ * wordE u l₂ * idemp u ξ},
      ∃ c : K, ρ₁ (idemp u μ * x * idemp u μ) v₁ = c • v₁ ∧
        ρ₂ (idemp u μ * x * idemp u μ) v₂ = c • v₂ := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨l₁, l₂, ξ, rfl⟩
      by_cases hξ : ξ = μ
      · subst ξ
        cases l₂ with
        | nil =>
          cases l₁ with
          | nil =>
            refine ⟨1, ?_, ?_⟩
            · rw [wordF_nil, wordE_nil, mul_one, one_mul, idemp_mul]
              simp only [↓reduceIte, idemp_mul, one_smul]; exact hv₁_wt
            · rw [wordF_nil, wordE_nil, mul_one, one_mul, idemp_mul]
              simp only [↓reduceIte, idemp_mul, one_smul]; exact hv₂_wt
          | cons i tl =>
            have h0 : idemp (R := K) u μ * (wordF u (i :: tl) * wordE u [] * idemp u μ) *
                idemp u μ = 0 := by
              rw [wordE_nil, mul_one, mul_assoc (idemp u μ), mul_assoc (wordF u _), idemp_mul]
              simp only [↓reduceIte]
              have hshift : ∀ (l : List (Fin (m - 1))) (η ζ : S),
                  idemp (R := K) u η * wordF u l * idemp u ζ ≠ 0 →
                  weightHeight ζ.val = weightHeight η.val + l.length := by
                intro l
                induction l with
                | nil =>
                  intro η ζ hne'
                  rw [wordF_nil, mul_one, idemp_mul] at hne'
                  by_cases h : η = ζ
                  · subst h; simp
                  · simp [h] at hne'
                | cons j t ih =>
                  intro η ζ hne'
                  rw [wordF_cons, ← mul_assoc, idemp_mul_f] at hne'
                  by_cases hm : η.val + simpleRoot j ∈ S
                  · simp only [hm, ↓reduceDIte] at hne'
                    rw [mul_assoc, mul_assoc] at hne'
                    have hne'' : idemp (R := K) u ⟨η.val + simpleRoot j, hm⟩ * wordF u t *
                        idemp u ζ ≠ 0 := by
                      intro h0'; apply hne'
                      rw [← mul_assoc (idemp u _), h0', mul_zero]
                    have hrec := ih ⟨η.val + simpleRoot j, hm⟩ ζ hne''
                    rw [weightHeight_add, weightHeight_simpleRoot] at hrec
                    simp only [List.length_cons]; omega
                  · simp only [hm, ↓reduceDIte, zero_mul, ne_eq, not_true_eq_false] at hne'
              by_contra hne'
              have hht := hshift (i :: tl) μ μ (by rwa [← mul_assoc] at hne')
              simp only [List.length_cons] at hht; omega
            exact ⟨0, by rw [h0]; simp, by rw [h0]; simp⟩
        | cons i tl =>
          have hE_kill : ∀ {M' : Type u} [AddCommGroup M'] [Module K M']
              (ρ' : DotAlgRing K u S →ₐ[K] Module.End K M') (v' : M'),
              (∀ j, ρ' (genE u j) v' = 0) →
              ∀ (l : List (Fin (m - 1))), l ≠ [] → ρ' (wordE u l) v' = 0 := by
            intro M' _ _ ρ' v' hEv l
            induction l with
            | nil => intro h; exact absurd rfl h
            | cons j t ih =>
              intro _
              rw [wordE_cons, map_mul, mul_apply_eq_comp]
              cases t with
              | nil => rw [wordE_nil, map_one, one_apply_eq_self, hEv j]
              | cons j' t' => rw [ih (List.cons_ne_nil _ _), map_zero]
          refine ⟨0, ?_, ?_⟩
          · simp only [map_mul, mul_apply_eq_comp, hv₁_wt,
              hE_kill ρ₁ v₁ hv₁_E (i :: tl) (List.cons_ne_nil _ _), map_zero, zero_smul]
          · simp only [map_mul, mul_apply_eq_comp, hv₂_wt,
              hE_kill ρ₂ v₂ hv₂_E (i :: tl) (List.cons_ne_nil _ _), map_zero, zero_smul]
      · have h0 : idemp (R := K) u μ * (wordF u l₁ * wordE u l₂ * idemp u ξ) *
            idemp u μ = 0 := by
          rw [mul_assoc (idemp u μ), mul_assoc (wordF u l₁ * wordE u l₂), idemp_mul,
            ite_eq_right hξ, mul_zero, mul_zero]
        exact ⟨0, by rw [h0]; simp, by rw [h0]; simp⟩
    · exact ⟨0, by simp, by simp⟩
    · rintro x y _ _ ⟨c₁, h1x, h2x⟩ ⟨c₂, h1y, h2y⟩
      refine ⟨c₁ + c₂, ?_, ?_⟩
      · simp only [mul_add, add_mul, map_add, LinearMap.add_apply, h1x, h1y, add_smul]
      · simp only [mul_add, add_mul, map_add, LinearMap.add_apply, h2x, h2y, add_smul]
    · rintro r' x _ ⟨c, h1x, h2x⟩
      refine ⟨r' * c, ?_, ?_⟩
      · simp only [mul_smul_comm, smul_mul_assoc, map_smul, LinearMap.smul_apply, h1x, smul_smul]
      · simp only [mul_smul_comm, smul_mul_assoc, map_smul, LinearMap.smul_apply, h2x, smul_smul]
  obtain ⟨c, hc1, hc2⟩ := hscalar_pair a hmem_span
  have hb1 : ρ₁ (idemp u μ * a * idemp u μ) v₁ = 0 := by simp [map_mul, ha1]
  have hb2 : ρ₂ (idemp u μ * a * idemp u μ) v₂ = v₂ := by
    simp only [map_mul, ha2, mul_one, mul_apply_eq_comp, hv₂_wt]
  rw [hb1] at hc1
  have hc0 : c = 0 := (smul_eq_zero.mp hc1.symm).resolve_right hv₁_ne
  rw [hc0, zero_smul] at hc2
  exact hv₂_ne (hb2.symm.trans hc2)

/-- **Squeeze 2**: For every characteristic-zero field `K`, transcendental `u : Kˣ`, and `m r : ℕ`,
1. `DotAlgRing K u (nonnegSumFinset m r)` is canonically isomorphic as a `K`-algebra to
   `∀ μ : domNonnegSumFinset m r, Module.End K (dotAlgIrred K u μ.1 ...)`, via `dotAlgIrredRep`.
2. For every `μ ∈ domNonnegSumFinset m r`,
   `Module.finrank K (dotAlgIrred K u μ hdom) = Module.finrank ℂ (TauCeti.glIrreducible m μ)`. -/
theorem squeeze2_nonnegSumFinset {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Function.Bijective
        (AlgHom.pi fun μ : domNonnegSumFinset m r ↦
          dotAlgIrredRep u (mem_domNonnegSumFinset.mp μ.property).left
            (dominatedFinset_subset_nonnegSumFinset μ.property)) ∧
      ∀ μ : domNonnegSumFinset m r,
        Module.finrank K (dotAlgIrred K u μ.val (mem_domNonnegSumFinset.mp μ.property).left) =
          Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.val j : ℂ))) := by
  classical
  have hsub := sub_inv_ne_zero_of_transcendental hq
  obtain ⟨S, hS_simp, hS_split, hS_ne, hM_simp, _hM_ne, e, _he_uqgl, he_hecke⟩ :=
    quantumSchurDuality_bimodule_decomposition hq m r
  let M : PartitionBounded m r → Type u :=
    fun lam ↦ MultiplicitySpace K hsub m r (S lam)
  have hM_fin : ∀ lam, FiniteDimensional K (M lam) := fun lam ↦ by
    have _ : FiniteDimensional K ((Fin r → Fin m) →₀ K) :=
      Module.Finite.of_basis (Finsupp.basisSingleOne)
    have _ : Nontrivial (S lam) := (hS_simp lam).nontrivial
    obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S lam)
    let bS := Module.Basis.ofVectorSpace K (S lam)
    have hex_j : ∃ j, bS.repr s₀ j ≠ 0 := by
      by_contra hall; push Not at hall; apply hs₀; apply bS.repr.injective; ext j; simp [hall j]
    rcases hex_j with ⟨j₀, hj₀⟩
    let φ : S lam →ₗ[K] K := (bS.repr s₀ j₀)⁻¹ • ((Finsupp.lapply j₀).comp bS.repr.toLinearMap)
    have hφ : φ s₀ = 1 := by simp [φ, inv_mul_cancel₀ hj₀]
    let incl : M lam →ₗ[K] ((Fin r → Fin m) →₀ K) :=
      { toFun := fun x ↦ e.symm (DirectSum.of (fun k ↦ M k ⊗[K] S k) lam (x ⊗ₜ[K] s₀))
        map_add' := fun x y ↦ by rw [TensorProduct.add_tmul, map_add, map_add]
        map_smul' := fun c x ↦ by
          have hof : DirectSum.of (fun k ↦ M k ⊗[K] S k) lam ((c • x) ⊗ₜ[K] s₀) =
              c • DirectSum.of (fun k ↦ M k ⊗[K] S k) lam (x ⊗ₜ[K] s₀) := by
            ext k
            rw [DirectSum.smul_apply]
            by_cases h : lam = k
            · subst h; simp [TensorProduct.smul_tmul']
            · simp [DirectSum.of_eq_of_ne lam k _ (Ne.symm h)]
          rw [hof, map_smul]; rfl }
    have hincl : Function.Injective incl := fun x y hEq ↦ by
      have h1 := congrArg (fun v ↦ (e v) lam) hEq
      simp only [incl, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
        DirectSum.of_eq_same] at h1
      have h2 := congrArg (fun t : M lam ⊗[K] S lam ↦
        (TensorProduct.rid K (M lam)) ((LinearMap.lTensor (M lam) φ) t)) h1
      simpa [hφ] using h2
    exact FiniteDimensional.of_injective incl hincl
  let eCent : (∀ lam : PartitionBounded m r, Module.End K (M lam)) ≃ₐ[K]
      Subalgebra.centralizer K (Set.range (jimbo (Fin m) u (n := r))) :=
    (endCentralizerEquivPiEnd M (fun lam ↦ S lam) hS_simp hS_split hS_ne e he_hecke).trans
      (Subalgebra.equivOfEq _ _ (centralizer_lsmul_hecke_eq_jimbo u m r))
  let Ψ : DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K]
      ∀ lam : PartitionBounded m r, Module.End K (M lam) :=
    (dotAlgTensorRepToCentEquiv hq m r).trans eCent.symm
  let ρ : ∀ lam : PartitionBounded m r,
      DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] Module.End K (M lam) :=
    fun lam ↦ (Pi.evalAlgHom K (fun lam ↦ Module.End K (M lam)) lam).comp Ψ.toAlgHom
  have hρ_surj : ∀ lam, Function.Surjective (ρ lam) := fun lam f ↦
    ⟨Ψ.symm (Pi.single lam f), by simp [ρ]⟩
  have hM_dotSimple : ∀ lam,
      let _ : Module (DotAlgRing K u (nonnegSumFinset m r)) (M lam) :=
        Module.compHom (M lam) (ρ lam).toRingHom
      IsSimpleModule (DotAlgRing K u (nonnegSumFinset m r)) (M lam) := fun lam ↦ by
    have _ : Nontrivial (M lam) := (hM_simp lam).nontrivial
    exact isSimpleModule_of_surj_end (ρ lam) (hρ_surj lam)
  have hM_hw : ∀ lam : PartitionBounded m r,
      ∃ (μ : nonnegSumFinset m r) (v : M lam),
        v ≠ 0 ∧ ρ lam (idemp u μ) v = v ∧
        (∀ i : Fin (m - 1), ρ lam (genE u i) v = 0) ∧
        IsDominant μ.val ∧
        (∀ ν : nonnegSumFinset m r, ν.val ∉ dominatedFinset μ.val → ρ lam (idemp u ν) = 0) :=
    fun lam ↦ by
      have _ : Nontrivial (M lam) := (hM_simp lam).nontrivial
      exact exists_hw_of_dotAlgSimple hq (ρ lam) (hM_dotSimple lam)
  choose hw_sub hw_v hw_v_ne hw_v_wt hw_v_E hw_dom hw_van using hM_hw
  let hw : PartitionBounded m r → domNonnegSumFinset m r := fun lam ↦
    ⟨(hw_sub lam).val, mem_domNonnegSumFinset.mpr
      ⟨hw_dom lam, (mem_nonnegSumFinset.mp (hw_sub lam).property).left,
       (mem_nonnegSumFinset.mp (hw_sub lam).property).right⟩⟩
  have hhw_inj : Function.Injective hw := by
    intro lam₁ lam₂ heq
    by_contra hne
    have hμ_eq : hw_sub lam₁ = hw_sub lam₂ :=
      Subtype.ext (congrArg (fun x : domNonnegSumFinset m r ↦ x.val) heq)
    let a : DotAlgRing K u (nonnegSumFinset m r) := Ψ.symm (Pi.single lam₂ 1)
    exact false_of_same_hw_separated (ρ lam₁) (ρ lam₂)
      (hw_v_ne lam₁) (hw_v_wt lam₁) (hw_v_E lam₁)
      (hw_v_ne lam₂) (hμ_eq ▸ hw_v_wt lam₂) (hw_v_E lam₂)
      a (by simp [ρ, a, Pi.single_eq_of_ne hne]) (by simp [ρ, a])
  have hhw_bij : Function.Bijective hw :=
    (Fintype.bijective_iff_injective_and_card hw).mpr
      ⟨hhw_inj, by simpa using card_partitionBounded_eq_card_domNonneg m r⟩
  let ρ_dom : ∀ lam : PartitionBounded m r,
      DotAlgRing K u (dominatedFinset (hw lam).val) →ₐ[K] Module.End K (M lam) :=
    fun lam ↦ factorDotAlgRep u (dominatedFinset_subset_nonnegSumFinset (hw lam).property)
      (ρ lam) (hw_van lam)
  have hρ_dom_comp : ∀ lam,
      (ρ_dom lam).comp (DotAlgRing.restrictFinset u
        (dominatedFinset_subset_nonnegSumFinset (hw lam).property)) = ρ lam :=
    fun lam ↦ factorDotAlgRep_comp_restrictFinset u _ (ρ lam) (hw_van lam)
  let evalIrred : ∀ lam : PartitionBounded m r,
      dotAlgIrred K u (hw lam).val (hw_dom lam) →ₗ[K] M lam :=
    fun lam ↦
      { toFun := fun x ↦ ρ_dom lam x.val (hw_v lam)
        map_add' := fun x y ↦ by simp [map_add]
        map_smul' := fun r' x ↦ by simp [map_smul] }
  have heval_surj : ∀ lam : PartitionBounded m r, Function.Surjective (evalIrred lam) := by
    intro lam y
    let _ : Module (DotAlgRing K u (nonnegSumFinset m r)) (M lam) :=
      Module.compHom (M lam) (ρ lam).toRingHom
    have _ : IsSimpleModule (DotAlgRing K u (nonnegSumFinset m r)) (M lam) := hM_dotSimple lam
    let f : DotAlgRing K u (nonnegSumFinset m r) →ₗ[DotAlgRing K u (nonnegSumFinset m r)] M lam :=
      LinearMap.toSpanSingleton _ _ (hw_v lam)
    have hne : LinearMap.range f ≠ ⊥ := by
      intro hbot
      have hv0 : hw_v lam ∈ LinearMap.range f := ⟨1, by simp [f]⟩
      rw [hbot] at hv0; exact hw_v_ne lam hv0
    have htop : LinearMap.range f = ⊤ :=
      (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left hne
    have hy : y ∈ LinearMap.range f := by rw [htop]; trivial
    rcases hy with ⟨a, ha⟩
    let μS : dominatedFinset (hw lam).val :=
      ⟨(hw lam).val, (mem_dominatedFinset _).mpr (dominates_refl (hw_dom lam))⟩
    let x : dotAlgIrred K u (hw lam).val (hw_dom lam) :=
      ⟨DotAlgRing.restrictFinset u (dominatedFinset_subset_nonnegSumFinset (hw lam).property) a *
        idemp u μS, mul_idemp_mem_cyclicIdeal μS _⟩
    refine ⟨x, ?_⟩
    have hres_idemp : ρ_dom lam (idemp u μS) (hw_v lam) = hw_v lam := by
      have h1 := congrArg (fun φ : DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] Module.End K (M lam)
        ↦ φ (idemp u (hw_sub lam)) (hw_v lam)) (hρ_dom_comp lam)
      have hmemμ : (hw_sub lam).val ∈ dominatedFinset (hw lam).val := μS.property
      simp only [AlgHom.comp_apply, DotAlgRing.restrictFinset_idemp, hmemμ, ↓reduceDIte] at h1
      exact h1.trans (hw_v_wt lam)
    have hres_a : ρ_dom lam
        (DotAlgRing.restrictFinset u (dominatedFinset_subset_nonnegSumFinset (hw lam).property) a) =
        ρ lam a :=
      congrArg (fun φ : DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] Module.End K (M lam) ↦ φ a)
        (hρ_dom_comp lam)
    -- Unfold `evalIrred` on the cyclic-ideal element `restrictFinset a * idemp u μS`.
    change ρ_dom lam (DotAlgRing.restrictFinset u _ a * idemp u μS) (hw_v lam) = y
    rw [map_mul, mul_apply_eq_comp, hres_idemp, hres_a]
    exact ha
  have hle_M_irred : ∀ lam,
      Module.finrank K (M lam) ≤ Module.finrank K (dotAlgIrred K u (hw lam).val (hw_dom lam)) :=
    fun lam ↦ LinearMap.finrank_le_finrank_of_surjective (heval_surj lam)
  have hle_irred_gl : ∀ lam,
      Module.finrank K (dotAlgIrred K u (hw lam).val (hw_dom lam)) ≤
        Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw lam).val j : ℂ))) :=
    fun lam ↦
      (DotAlgRing.finrank_cyclicIdeal_le_classical hq (dominatedFinset (hw lam).val) _).trans
        (finrank_cyclicIdeal_complex_le (hw lam).val (hw_dom lam))
  have hsum_sq_eq :
      (∑ lam : PartitionBounded m r, (Module.finrank K (M lam)) ^ 2) =
        ∑ lam : PartitionBounded m r,
          (Module.finrank ℂ
            (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw lam).val j : ℂ)))) ^ 2 := by
    have h1 : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) =
        ∑ lam : PartitionBounded m r, (Module.finrank K (M lam)) ^ 2 := by
      rw [Ψ.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Module.finrank_linearMap, sq]
    rw [← h1, finrank_dotAlgRing_nonnegSumFinset hq m r]
    symm
    refine Finset.sum_bij (fun lam _ ↦ (hw lam).val) (fun lam _ ↦ (hw lam).property)
      (fun l₁ _ l₂ _ h ↦ hhw_inj (Subtype.ext h))
      (fun μ hμ ↦ by
        obtain ⟨lam, hlam⟩ := hhw_bij.right ⟨μ, hμ⟩
        exact ⟨lam, Finset.mem_univ _, congrArg (fun x : domNonnegSumFinset m r ↦ x.val) hlam⟩)
      (fun _ _ ↦ rfl)
  have hsq_eq : ∀ lam : PartitionBounded m r,
      (Module.finrank K (M lam)) ^ 2 =
        (Module.finrank ℂ
          (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw lam).val j : ℂ)))) ^ 2 := by
    intro lam
    have hle_all : ∀ l ∈ (Finset.univ : Finset (PartitionBounded m r)),
        (Module.finrank K (M l)) ^ 2 ≤
          (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw l).val j : ℂ)))) ^ 2 :=
      fun l _ ↦ Nat.pow_le_pow_left ((hle_M_irred l).trans (hle_irred_gl l)) 2
    exact (Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_sq_eq lam (Finset.mem_univ lam)
  have hfin_eq_all : ∀ lam : PartitionBounded m r,
      Module.finrank K (M lam) = Module.finrank K (dotAlgIrred K u (hw lam).val (hw_dom lam)) ∧
      Module.finrank K (dotAlgIrred K u (hw lam).val (hw_dom lam)) =
        Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw lam).val j : ℂ))) := by
    intro lam
    have h1 : Module.finrank K (M lam) =
        Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw lam).val j : ℂ))) := by
      have hs := hsq_eq lam
      nlinarith
    exact ⟨le_antisymm (hle_M_irred lam) (h1.symm ▸ hle_irred_gl lam),
      le_antisymm (hle_irred_gl lam) (h1 ▸ hle_M_irred lam)⟩
  let heval_equiv : ∀ lam : PartitionBounded m r,
      dotAlgIrred K u (hw lam).val (hw_dom lam) ≃ₗ[K] M lam := fun lam ↦
    LinearEquiv.ofBijective (evalIrred lam)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_eq_all lam).left.symm).mpr
        (heval_surj lam), heval_surj lam⟩
  have heval_intertwine : ∀ (lam : PartitionBounded m r)
      (a : DotAlgRing K u (nonnegSumFinset m r)) (x : dotAlgIrred K u (hw lam).val (hw_dom lam)),
      heval_equiv lam (dotAlgIrredRep u (hw_dom lam)
        (dominatedFinset_subset_nonnegSumFinset (hw lam).property) a x) =
      ρ lam a (heval_equiv lam x) := by
    intro lam a x
    simp only [heval_equiv, evalIrred, dotAlgIrredRep, AlgHom.comp_apply, Algebra.lsmul_coe]
    -- Unfold `LinearEquiv.ofBijective` and left-ideal multiplication on `x`.
    change ρ_dom lam (DotAlgRing.restrictFinset u _ a * x.val) (hw_v lam) =
      ρ lam a (ρ_dom lam x.val (hw_v lam))
    rw [map_mul, mul_apply_eq_comp]
    have hres := congrArg (fun φ : DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] Module.End K (M lam)
      ↦ φ a) (hρ_dom_comp lam)
    exact congrArg (fun f : Module.End K (M lam) ↦ f (ρ_dom lam x.val (hw_v lam))) hres
  let hwEquiv : PartitionBounded m r ≃ domNonnegSumFinset m r := Equiv.ofBijective hw hhw_bij
  refine ⟨?_, ?_⟩
  · let Φ := AlgHom.pi fun μ : domNonnegSumFinset m r ↦
      dotAlgIrredRep u (mem_domNonnegSumFinset.mp μ.property).left
        (dominatedFinset_subset_nonnegSumFinset μ.property)
    let conjEquiv : (∀ μ : domNonnegSumFinset m r,
          Module.End K (dotAlgIrred K u μ.val (mem_domNonnegSumFinset.mp μ.property).left)) ≃ₐ[K]
        ∀ lam : PartitionBounded m r, Module.End K (M lam) :=
      piEndCongr
        (fun μ : domNonnegSumFinset m r ↦
          dotAlgIrred K u μ.val (mem_domNonnegSumFinset.mp μ.property).left)
        M hwEquiv (fun lam ↦ (heval_equiv lam).symm)
    have hcomp : conjEquiv.toAlgHom.comp Φ = Ψ.toAlgHom := by
      apply AlgHom.ext; intro a
      funext lam
      apply LinearMap.ext; intro y
      -- Unfold `conjEquiv` (`piEndCongr`), `AlgHom.comp`, `Φ`, and `Ψ`.
      change heval_equiv lam (dotAlgIrredRep u (hw_dom lam)
        (dominatedFinset_subset_nonnegSumFinset (hw lam).property) a ((heval_equiv lam).symm y)) =
        ρ lam a y
      rw [heval_intertwine lam a ((heval_equiv lam).symm y), LinearEquiv.apply_symm_apply]
    have hbij_comp : Function.Bijective (conjEquiv.toAlgHom.comp Φ) := hcomp ▸ Ψ.bijective
    exact (Function.Bijective.of_comp_iff' conjEquiv.bijective Φ).mp hbij_comp
  · intro μ
    obtain ⟨lam, hlam⟩ := hhw_bij.right μ
    rw [← hlam]
    exact (hfin_eq_all lam).right

/-- Exact dimension of `dotAlgIrred K u μ hdom` for any dominant nonnegative `μ` over a
characteristic-zero field `K` with transcendental `u : Kˣ`. -/
theorem finrank_dotAlgIrred_eq_glIrreducible {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ)
    (hnonneg : ∀ j : Fin m, 0 ≤ μ j) :
    Module.finrank K (dotAlgIrred K u μ hdom) =
      Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ))) := by
  let r : ℕ := (weightSum μ).toNat
  have hsum_nonneg : 0 ≤ weightSum μ := Finset.sum_nonneg fun j _ ↦ hnonneg j
  have hμ_mem : μ ∈ domNonnegSumFinset m r :=
    mem_domNonnegSumFinset.mpr ⟨hdom, hnonneg, (Int.toNat_of_nonneg hsum_nonneg).symm⟩
  exact (squeeze2_nonnegSumFinset hq m r).right ⟨μ, hμ_mem⟩

/-- Canonical Wedderburn isomorphism for `DotAlgRing K u (nonnegSumFinset m r)`. -/
def dotAlgRingNonnegEquivPiEnd {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K]
      ∀ μ : domNonnegSumFinset m r,
        Module.End K (dotAlgIrred K u μ.val (mem_domNonnegSumFinset.mp μ.property).left) :=
  AlgEquiv.ofBijective
    (AlgHom.pi fun μ : domNonnegSumFinset m r ↦
      dotAlgIrredRep u (mem_domNonnegSumFinset.mp μ.property).left
        (dominatedFinset_subset_nonnegSumFinset μ.property))
    (squeeze2_nonnegSumFinset hq m r).left

@[simp] theorem dotAlgRingNonnegEquivPiEnd_apply {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) (a : DotAlgRing K u (nonnegSumFinset m r))
    (μ : domNonnegSumFinset m r) :
    dotAlgRingNonnegEquivPiEnd hq m r a μ =
      dotAlgIrredRep u (mem_domNonnegSumFinset.mp μ.property).left
        (dominatedFinset_subset_nonnegSumFinset μ.property) a := by rfl

end DotAlgIrredAndSqueeze2

/-! ### 3. Squeeze 3 and Doty's Theorem (Lemma 4.4.2) -/

section DotyTheorem

open DotAlgRing

/-- **Squeeze 3 (nonnegative case)**: for any dominant nonnegative `lam : GlWeight m`,
`DotAlgRing K u (dominatedFinset lam)` is canonically isomorphic as a `K`-algebra to the product
of endomorphism algebras `∀ μ : (dominatedFinset lam).filter IsDominant, End_K(dotAlgIrred μ)`. -/
def dotAlgRingDominatedEquivPiEndOfNonneg {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (lam : GlWeight m) (hdom : IsDominant lam)
    (hnonneg : ∀ j : Fin m, 0 ≤ lam j) :
    DotAlgRing K u (dominatedFinset lam) ≃ₐ[K]
      ∀ μ : (dominatedFinset lam).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) := by
  let S := dominatedFinset lam
  let D := S.filter IsDominant
  let Φ : DotAlgRing K u S →ₐ[K]
      ∀ μ : D, Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) :=
    AlgHom.pi fun μ : D ↦ dotAlgIrredRep u (Finset.mem_filter.mp μ.property).right
      (dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp μ.property).left
        (Finset.mem_filter.mp μ.property).right)
  let r : ℕ := (weightSum lam).toNat
  have hlam_mem : lam ∈ domNonnegSumFinset m r :=
    mem_domNonnegSumFinset.mpr
      ⟨hdom, hnonneg, (Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnonneg j)).symm⟩
  have hSubS : S ⊆ nonnegSumFinset m r := dominatedFinset_subset_nonnegSumFinset hlam_mem
  have hsurj : Function.Surjective Φ := by
    intro g
    let g' : ∀ μ : domNonnegSumFinset m r,
        Module.End K (dotAlgIrred K u μ.val (mem_domNonnegSumFinset.mp μ.property).left) :=
      fun μ ↦ if hm : μ.val ∈ S then g ⟨μ.val, Finset.mem_filter.mpr
        ⟨hm, (mem_domNonnegSumFinset.mp μ.property).left⟩⟩ else 0
    let a : DotAlgRing K u (nonnegSumFinset m r) := (dotAlgRingNonnegEquivPiEnd hq m r).symm g'
    refine ⟨DotAlgRing.restrictFinset u hSubS a, ?_⟩
    funext μ
    have hμS : μ.val ∈ S := (Finset.mem_filter.mp μ.property).left
    have hμ_dom : IsDominant μ.val := (Finset.mem_filter.mp μ.property).right
    have hμ_nonneg : μ.val ∈ domNonnegSumFinset m r :=
      mem_domNonnegSumFinset.mpr
        ⟨hμ_dom, (mem_nonnegSumFinset.mp (hSubS hμS)).left,
          (mem_nonnegSumFinset.mp (hSubS hμS)).right⟩
    -- Unfold `AlgHom.pi` evaluation at `μ`.
    change dotAlgIrredRep u hμ_dom (dominatedFinset_subset_dominatedFinset hμS hμ_dom)
      (DotAlgRing.restrictFinset u hSubS a) = g μ
    have hcomp_rep :
        dotAlgIrredRep u hμ_dom (dominatedFinset_subset_dominatedFinset hμS hμ_dom)
          (DotAlgRing.restrictFinset u hSubS a) =
        dotAlgIrredRep u hμ_dom (dominatedFinset_subset_nonnegSumFinset hμ_nonneg) a := by
      simp only [dotAlgIrredRep, AlgHom.comp_apply]
      congr 1
      exact congrArg (fun φ : DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] _ ↦ φ a)
        (DotAlgRing.restrictFinset_comp u (dominatedFinset_subset_dominatedFinset hμS hμ_dom) hSubS)
    rw [hcomp_rep]
    have hval :=
      congrFun ((dotAlgRingNonnegEquivPiEnd hq m r).apply_symm_apply g') ⟨μ.val, hμ_nonneg⟩
    rw [dotAlgRingNonnegEquivPiEnd_apply] at hval
    simpa [g', hμS] using hval
  have _ : FiniteDimensional K (DotAlgRing K u S) := moduleFinite K u S
  have hle1 : Module.finrank K
        (∀ μ : D, Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)) ≤
      Module.finrank K (DotAlgRing K u S) :=
    LinearMap.finrank_le_finrank_of_surjective (f := Φ.toLinearMap) hsurj
  have hle2 : Module.finrank K (DotAlgRing K u S) ≤
      Module.finrank ℂ (DotAlgRing ℂ (1 : ℂˣ) S) :=
    finrank_dotAlgRing_le_classical hq S
  have hle3 : Module.finrank ℂ (DotAlgRing ℂ (1 : ℂˣ) S) ≤
      ∑ μ ∈ D, (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 :=
    finrank_dotAlgRing_complex_le (fun ν hν ↦ (mem_nonnegSumFinset.mp (hSubS hν)).right)
  have heq4 : (∑ μ ∈ D,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2) =
      Module.finrank K
        (∀ μ : D, Module.End K
          (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)) := by
    rw [Module.finrank_pi_fintype, ← Finset.sum_attach D]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Module.finrank_linearMap, sq]
    have hμ_nonneg : ∀ j : Fin m, 0 ≤ μ.val j :=
      (mem_nonnegSumFinset.mp (hSubS (Finset.mem_filter.mp μ.property).left)).left
    rw [finrank_dotAlgIrred_eq_glIrreducible hq μ.val
      (Finset.mem_filter.mp μ.property).right hμ_nonneg]
  have hfin_eq : Module.finrank K (DotAlgRing K u S) =
      Module.finrank K
        (∀ μ : D, Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)) :=
    le_antisymm (hle2.trans (hle3.trans (le_of_eq heq4))) hle1
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ.toLinearMap) hfin_eq).mpr
      hsurj
  exact AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩

/-- **Doty's Theorem for `DotAlgRing`** (for an arbitrary dominant weight `lam : GlWeight m`,
with no nonnegativity restriction): `DotAlgRing K u (dominatedFinset lam)` is split-semisimple
and canonically isomorphic to `∀ μ : (dominatedFinset lam).filter IsDominant, End_K(dotAlgIrred μ)`.
-/
def dotAlgRingDominatedEquivPiEnd {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (lam : GlWeight m) (hdom : IsDominant lam) :
    DotAlgRing K u (dominatedFinset lam) ≃ₐ[K]
      ∀ μ : (dominatedFinset lam).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) := by
  let c : ℤ := ∑ j : Fin m, ((lam j).natAbs : ℤ)
  have hnonneg : ∀ j : Fin m, 0 ≤ shiftWeight c lam j := fun j ↦ by
    have hle : ((lam j).natAbs : ℤ) ≤ c :=
      Finset.single_le_sum (f := fun k : Fin m ↦ ((lam k).natAbs : ℤ))
        (fun k _ ↦ Int.natCast_nonneg _) (Finset.mem_univ j)
    simp only [shiftWeight_apply]
    have habs : -(lam j) ≤ ((lam j).natAbs : ℤ) := by omega
    omega
  have hdom' : IsDominant (shiftWeight c lam) := (isDominant_shiftWeight c lam).mpr hdom
  let eShift : DotAlgRing K u (dominatedFinset lam) ≃ₐ[K]
      DotAlgRing K u (dominatedFinset (shiftWeight c lam)) :=
    (DotAlgRing.shiftEquiv (R := K) u (dominatedFinset lam) c).trans
      (DotAlgRing.equivOfEq (R := K) u (dominatedFinset_shiftWeight c lam).symm)
  let ePos := dotAlgRingDominatedEquivPiEndOfNonneg hq (shiftWeight c lam) hdom' hnonneg
  let idxEquiv : (dominatedFinset lam).filter IsDominant ≃
      (dominatedFinset (shiftWeight c lam)).filter IsDominant :=
    { toFun := fun μ ↦ ⟨shiftWeight c μ.val, Finset.mem_filter.mpr
        ⟨(mem_dominatedFinset _).mpr ((dominates_shiftWeight c lam μ.val).mpr
            ((mem_dominatedFinset lam).mp (Finset.mem_filter.mp μ.property).left)),
         (isDominant_shiftWeight c μ.val).mpr (Finset.mem_filter.mp μ.property).right⟩⟩
      invFun := fun η ↦ ⟨shiftWeight (-c) η.val, Finset.mem_filter.mpr
        ⟨by
          have h1 : shiftWeight c (shiftWeight (-c) η.val) = η.val := by funext j; simp
          exact (mem_dominatedFinset lam).mpr ((dominates_shiftWeight c lam _).mp
            (h1.symm ▸ (mem_dominatedFinset _).mp (Finset.mem_filter.mp η.property).left)),
         (isDominant_shiftWeight (-c) η.val).mpr (Finset.mem_filter.mp η.property).right⟩⟩
      left_inv := fun μ ↦ Subtype.ext (by funext j; simp)
      right_inv := fun η ↦ Subtype.ext (by funext j; simp) }
  let eEnd : (∀ η : (dominatedFinset (shiftWeight c lam)).filter IsDominant,
        Module.End K (dotAlgIrred K u η.val (Finset.mem_filter.mp η.property).right)) ≃ₐ[K]
      ∀ μ : (dominatedFinset lam).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) :=
    piEndCongr
      (fun η : (dominatedFinset (shiftWeight c lam)).filter IsDominant ↦
        dotAlgIrred K u η.val (Finset.mem_filter.mp η.property).right)
      (fun μ : (dominatedFinset lam).filter IsDominant ↦
        dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)
      idxEquiv (fun μ ↦ dotAlgIrredShiftEquiv K u μ.val (Finset.mem_filter.mp μ.property).right c)
  exact (eShift.trans ePos).trans eEnd

/-- **Lemma 4.4.2 (Doty's theorem for `DotAlgQuot`)** (`arXiv:1210.6437v4`, §4.4):
For any dominant weight `lam : GlWeight m`, over a characteristic-zero field `K` with
transcendental parameter `u : Kˣ`, the finite-weight quotient algebra `DotAlgQuot K (u : K) lam`
is split-semisimple and isomorphic to the product of endomorphism algebras of the irreducible
highest-weight modules `dotAlgIrred K u μ hdom` indexed by dominant weights `μ` dominated by `lam`.
-/
def dotyTheoremDotAlgQuot {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (lam : GlWeight m) (hdom : IsDominant lam) :
    DotAlgQuot K (u : K) lam ≃ₐ[K]
      ∀ μ : (dominatedFinset lam).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) := by
  have hgen := isGenericQuantumParameter_of_transcendental hq
  let eBridge : DotAlgRing K u (dominatedFinset lam) ≃ₐ[K] DotAlgQuot K (u : K) lam :=
    dotAlgRingEquivDotAlgOfFinset hgen (Dominates lam) (dominatedFinset lam) (weightSum lam)
      (fun ν ↦ by
        rw [mem_dominatedFinset]
        exact ⟨fun h ↦ ⟨h, weightSum_eq_of_dominates h⟩, fun h ↦ h.left⟩)
  exact eBridge.symm.trans (dotAlgRingDominatedEquivPiEnd hq lam hdom)

/-- **Lemma 4.4.2 (Doty's theorem for `DotAlgTrunc`)** (`arXiv:1210.6437v4`, §4.4):
For `0 ≤ K_deg ≤ m * n`, the degree-`K_deg` block algebra `DotAlgTrunc K (u : K) m n K_deg`
of $\dot{U}^n(\mathfrak{gl}_m)$ is split-semisimple and isomorphic to the product of endomorphism
algebras indexed by dominant $n$-bounded weights of sum `K_deg`. -/
def dotyTheoremDotAlgTrunc {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m n K_deg : ℕ} (hK : K_deg ≤ m * n) :
    DotAlgTrunc K (u : K) m n K_deg ≃ₐ[K]
      ∀ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) := by
  have hgen := isGenericQuantumParameter_of_transcendental hq
  have hS : nBoundedSumFinset m n K_deg = dominatedFinset (maxWeight m n K_deg) :=
    nBoundedSumFinset_eq_dominatedFinset hK
  let e1 : DotAlgTrunc K (u : K) m n K_deg ≃ₐ[K]
      DotAlgQuot K (u : K) (maxWeight m n K_deg) :=
    dotAlgTruncEquivDotAlgQuot hgen hK
  let e2 := dotyTheoremDotAlgQuot hq (maxWeight m n K_deg) (isDominant_maxWeight m n K_deg)
  let idxEq : (nBoundedSumFinset m n K_deg).filter IsDominant ≃
      (dominatedFinset (maxWeight m n K_deg)).filter IsDominant :=
    Equiv.subtypeEquivRight fun μ ↦ by rw [hS]
  let e3 : (∀ μ : (dominatedFinset (maxWeight m n K_deg)).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)) ≃ₐ[K]
      ∀ μ : (nBoundedSumFinset m n K_deg).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right) :=
    piEndCongr
      (fun μ : (dominatedFinset (maxWeight m n K_deg)).filter IsDominant ↦
        dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)
      (fun μ : (nBoundedSumFinset m n K_deg).filter IsDominant ↦
        dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)
      idxEq (fun _ ↦ LinearEquiv.refl K _)
  exact (e1.trans e2).trans e3

/-- Every finite product of finite-dimensional endomorphism algebras over a field `K` is a
semisimple ring. -/
private theorem isSemisimpleRing_pi_end (K : Type u) [Field K] {ι : Type*} [Finite ι]
    (V : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] :
    IsSemisimpleRing (∀ i : ι, Module.End K (V i)) := by
  have _ : ∀ i, IsSemisimpleRing (Module.End K (V i)) := fun i ↦
    IsSemisimpleRing.moduleEnd K (V i)
  infer_instance

/-- `DotAlgRing K u (dominatedFinset lam)` is semisimple for every dominant `lam`. -/
theorem isSemisimpleRing_dotAlgRing_dominated {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (lam : GlWeight m) (hdom : IsDominant lam) :
    IsSemisimpleRing (DotAlgRing K u (dominatedFinset lam)) := by
  have _ := isSemisimpleRing_pi_end K
    (fun μ : (dominatedFinset lam).filter IsDominant ↦
      dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)
  exact (dotAlgRingDominatedEquivPiEnd hq lam hdom).toRingEquiv.symm.isSemisimpleRing

/-- `DotAlgQuot K (u : K) lam` is semisimple for every dominant `lam` (Lemma 4.4.2). -/
theorem isSemisimpleRing_dotAlgQuot {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (lam : GlWeight m) (hdom : IsDominant lam) :
    IsSemisimpleRing (DotAlgQuot K (u : K) lam) := by
  have _ := isSemisimpleRing_pi_end K
    (fun μ : (dominatedFinset lam).filter IsDominant ↦
      dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)
  exact (dotyTheoremDotAlgQuot hq lam hdom).toRingEquiv.symm.isSemisimpleRing

/-- `DotAlgTrunc K (u : K) m n K_deg` is semisimple for `K_deg ≤ m * n` (Lemma 4.4.2). -/
theorem isSemisimpleRing_dotAlgTrunc {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m n K_deg : ℕ} (hK : K_deg ≤ m * n) :
    IsSemisimpleRing (DotAlgTrunc K (u : K) m n K_deg) := by
  have _ := isSemisimpleRing_pi_end K
    (fun μ : (nBoundedSumFinset m n K_deg).filter IsDominant ↦
      dotAlgIrred K u μ.val (Finset.mem_filter.mp μ.property).right)
  exact (dotyTheoremDotAlgTrunc hq hK).toRingEquiv.symm.isSemisimpleRing

end DotyTheorem

end Papers.arxiv_1210_6437
