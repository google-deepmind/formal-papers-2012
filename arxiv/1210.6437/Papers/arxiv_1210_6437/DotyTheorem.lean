/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgEquivCategory
public import Papers.arxiv_1210_6437.DotAlgWedderburn

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import PaperLib.RepresentationTheory.Algebra.Burnside

/-!
# Doty's Semisimplicity Theorem for Finite-Weight Quotients of $\dot{U}(\mathfrak{gl}_m)$

Lemma 4.4.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality*
(`arXiv:1210.6437v4`): for a dominant weight $\lambda$, the action map
$\dot{U}_q(\mathfrak{gl}_m) / I_\lambda \to \bigoplus_{\mu \le \lambda} \operatorname{End}(V(\mu))$
is an isomorphism. It is proved for every field `K` of characteristic zero and every
transcendental parameter `u : Kˣ`.

* `dotAlgIrred K u μ` is the cyclic module $\dot{\mathcal{A}} \mathbf{1}_\mu$ over the algebra
  truncated to the weights dominated by `μ`, defined for every weight `μ`; for dominant `μ` it is
  the simple module $V(\mu)$, of dimension `finrank_dotAlgIrred_eq_glIrreducible`.
  `dotAlgIrredRep` is the action of a truncated algebra on it and `dotAlgIrredPiRep` the product
  of these actions over the dominant weights.
* `bijective_dotAlgIrredPiRep` is the lemma for the presented algebra `DotAlgRing K u S`, with
  `dotAlgRingDominatedEquivPiEnd` and `dotAlgRingNBoundedEquivPiEnd` the resulting isomorphisms.
* `dotAlgQuotPiRep` and `dotAlgTruncPiRep` are the action maps of
  $\dot{U}_q(\mathfrak{gl}_m) / I_\lambda$ and of the degree $K$ block of
  $\dot{U}_q^n(\mathfrak{gl}_m)$; `dotAlgQuotEquivPiEnd` and `dotAlgTruncEquivPiEnd` are
  Lemma 4.4.2 for them, with `dotAlgQuotEquivPiEnd_apply` and `dotAlgTruncEquivPiEnd_apply`
  saying that the isomorphisms are the action maps.
* `isSemisimpleRing_dotAlgQuot`, `isSemisimpleRing_dotAlgTrunc`: these algebras are semisimple.
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct HeckeAlgebra
open Finset MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra HeckeAlgebra

namespace Papers.arxiv_1210_6437

universe u

/-! ### Reindexing Products of Endomorphism Algebras -/

section PiEndCongr

/-- Reindexing a product of endomorphism algebras along an index equivalence `eIdx : κ ≃ ι` and
linear equivalences `eV : ∀ j : κ, W j ≃ₗ[K] V (eIdx j)`. -/
private def piEndCongr {K : Type u} [Field K] {ι κ : Type*}
    (V : ι → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (W : κ → Type u) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
    (eIdx : κ ≃ ι) (eV : ∀ j : κ, W j ≃ₗ[K] V (eIdx j)) :
    (∀ i : ι, Module.End K (V i)) ≃ₐ[K] (∀ j : κ, Module.End K (W j)) :=
  (AlgEquiv.piCongrLeft K (fun i ↦ Module.End K (V i)) eIdx).symm.trans
    (AlgEquiv.piCongrRight fun j ↦ (eV j).symm.conjAlgEquiv K)

end PiEndCongr

/-! ### Canonical Irreducible Modules `dotAlgIrred` and the Nonnegative Weights of Fixed Sum -/

section DotAlgIrred

open DotAlgRing

/-- The cyclic highest weight module $\dot{\mathcal{A}} \mathbf{1}_\mu$ over the algebra
`DotAlgRing K u (dominatedFinset μ)` truncated to the weights dominated by `μ`. For dominant `μ`
and transcendental `u` it is the simple module $V(\mu)$ of Lemma 4.4.2; for a weight `μ` that is
not dominant it is zero. -/
abbrev dotAlgIrred (K : Type u) [Field K] (u : Kˣ) {m : ℕ} (μ : GlWeight m) : Type u :=
  DotAlgRing.cyclicIdeal K u (dominatedFinset μ) μ

/-- `dotAlgIrred K u μ` is finite-dimensional. -/
instance instFiniteDimensionalDotAlgIrred (K : Type u) [Field K] (u : Kˣ) {m : ℕ}
    (μ : GlWeight m) : FiniteDimensional K (dotAlgIrred K u μ) :=
  DotAlgRing.cyclicIdeal_moduleFinite K u (dominatedFinset μ) μ

/-- An isomorphism of truncated algebras matching the idempotents $\mathbf{1}_\mu$ and
$\mathbf{1}_{\mu'}$ restricts to a linear isomorphism of the cyclic left ideals they generate. -/
private def cyclicIdealCongr {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S S' : Finset (GlWeight m)}
    (e : DotAlgRing K u S ≃ₐ[K] DotAlgRing K u S') {μ μ' : GlWeight m}
    (he : e (weightIdemp u μ) = weightIdemp u μ') :
    cyclicIdeal K u S μ ≃ₗ[K] cyclicIdeal K u S' μ' where
  toFun x := ⟨e x.val, (mem_cyclicIdeal_iff_mul_weightIdemp μ' _).mpr (by
    rw [← he, ← map_mul, (mem_cyclicIdeal_iff_mul_weightIdemp μ x.val).mp x.property])⟩
  invFun y := ⟨e.symm y.val, (mem_cyclicIdeal_iff_mul_weightIdemp μ _).mpr (e.injective (by
    rw [map_mul, e.apply_symm_apply, he,
      (mem_cyclicIdeal_iff_mul_weightIdemp μ' y.val).mp y.property]))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' r x := Subtype.ext (map_smul e r x.val)

/-- Transporting `dotAlgIrred K u μ` along a constant weight shift `shiftWeight c`. -/
def dotAlgIrredShiftEquiv (K : Type u) [Field K] (u : Kˣ) {m : ℕ} (μ : GlWeight m) (c : ℤ) :
    dotAlgIrred K u μ ≃ₗ[K] dotAlgIrred K u (shiftWeight c μ) :=
  cyclicIdealCongr (DotAlgRing.shiftEquiv u c (shiftWeight_mem_dominatedFinset c μ))
    (shiftEquiv_weightIdemp u c _ μ)

/-- The underlying element of `dotAlgIrredShiftEquiv K u μ c x` is the image of `x` under
`DotAlgRing.shiftEquiv`. -/
theorem coe_dotAlgIrredShiftEquiv {K : Type u} [Field K] (u : Kˣ) {m : ℕ} (μ : GlWeight m) (c : ℤ)
    (x : dotAlgIrred K u μ) :
    (dotAlgIrredShiftEquiv K u μ c x).val =
      DotAlgRing.shiftEquiv u c (shiftWeight_mem_dominatedFinset c μ) x.val := by
  rfl

/-- The representation of `DotAlgRing K u S` on `dotAlgIrred K u μ`, for `dominatedFinset μ ⊆ S`:
restriction to `dominatedFinset μ` followed by left multiplication. -/
def dotAlgIrredRep {K : Type u} [Field K] (u : Kˣ) {m : ℕ} {S : Finset (GlWeight m)}
    {μ : GlWeight m} (hSub : dominatedFinset μ ⊆ S) :
    DotAlgRing K u S →ₐ[K] Module.End K (dotAlgIrred K u μ) :=
  (Algebra.lsmul K K (dotAlgIrred K u μ)).comp (DotAlgRing.restrictFinset u hSub)

/-- `dotAlgIrredRep` is left multiplication by the restriction to `dominatedFinset μ`. -/
theorem dotAlgIrredRep_eq {K : Type u} [Field K] (u : Kˣ) {m : ℕ} {S : Finset (GlWeight m)}
    {μ : GlWeight m} (hSub : dominatedFinset μ ⊆ S) (a : DotAlgRing K u S) :
    dotAlgIrredRep u hSub a =
      Algebra.lsmul K K (dotAlgIrred K u μ) (DotAlgRing.restrictFinset u hSub a) := by rfl

/-- The underlying element of `dotAlgIrredRep u hSub a x` is the product of the restriction of
`a` with `x`. -/
theorem coe_dotAlgIrredRep_apply {K : Type u} [Field K] (u : Kˣ) {m : ℕ}
    {S : Finset (GlWeight m)} {μ : GlWeight m} (hSub : dominatedFinset μ ⊆ S)
    (a : DotAlgRing K u S) (x : dotAlgIrred K u μ) :
    (dotAlgIrredRep u hSub a x).val = DotAlgRing.restrictFinset u hSub a * x.val := by
  rfl

/-- The shift `dotAlgIrredShiftEquiv` intertwines the representations `dotAlgIrredRep` of an
algebra and of its translate by $(c, \dots, c)$. -/
theorem dotAlgIrredShiftEquiv_dotAlgIrredRep {K : Type u} [Field K] (u : Kˣ) {m : ℕ}
    {S S' : Finset (GlWeight m)} (c : ℤ) (h : ∀ ν, shiftWeight c ν ∈ S' ↔ ν ∈ S)
    {μ : GlWeight m} (hSub : dominatedFinset μ ⊆ S)
    (hSub' : dominatedFinset (shiftWeight c μ) ⊆ S') (a : DotAlgRing K u S)
    (x : dotAlgIrred K u μ) :
    dotAlgIrredShiftEquiv K u μ c (dotAlgIrredRep u hSub a x) =
      dotAlgIrredRep u hSub' (DotAlgRing.shiftEquiv u c h a) (dotAlgIrredShiftEquiv K u μ c x) :=
  Subtype.ext <| by
    rw [coe_dotAlgIrredShiftEquiv, coe_dotAlgIrredRep_apply, coe_dotAlgIrredRep_apply, map_mul,
      coe_dotAlgIrredShiftEquiv, shiftEquiv_restrictFinset u c _ h hSub hSub']

/-- Every nontrivial simple `DotAlgRing K u S`-module (with `u` transcendental) has a dominant
maximal-height highest weight `μ : S` whose dominated set contains all active weights. -/
private theorem exists_hw_of_dotAlgSimple {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} {S : Finset (GlWeight m)} {M : Type*}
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
      -- The `Module.compHom` scalar action `a • x` is `ρ a x` by definition.
      change ρ (c • a) x = c • ρ a x; rw [map_smul, LinearMap.smul_apply]⟩
  have _ : IsSimpleModule (DotAlgRing K u S) M := hsimp
  -- Some weight idempotent acts nontrivially; choose one of maximal height.
  have hact : (Finset.univ.filter fun ν : S ↦ ρ (idemp u ν) ≠ 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
    have h1 : ρ 1 = 0 := by
      rw [← sum_idemp (R := K) (u := u) (S := S), map_sum]
      exact Finset.sum_eq_zero fun ν hν ↦ not_not.mp (hempty hν)
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx (by simpa using LinearMap.congr_fun h1 x)
  obtain ⟨μ, hμ_act, hμ_max⟩ :=
    Finset.exists_max_image _ (fun ν : S ↦ weightHeight ν.val) hact
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : M, ρ (idemp u μ) v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact (Finset.mem_filter.mp hμ_act).right (LinearMap.ext hall)
  have hidem : ∀ (ν : S) (x : M), ρ (idemp u ν) (ρ (idemp u ν) x) = ρ (idemp u ν) x :=
    fun ν x ↦ by
      rw [← mul_apply_eq_comp (ρ (idemp u ν)) (ρ (idemp u ν)) x, ← map_mul, idemp_mul]
      simp only [↓reduceIte]
  have hv_E : ∀ i : Fin (m - 1), ρ (genE u i) (ρ (idemp u μ) v₀) = 0 := by
    intro i
    rw [← mul_apply_eq_comp (ρ (genE u i)) (ρ (idemp u μ)) v₀, ← map_mul, e_mul_idemp]
    by_cases hm : μ.val + simpleRoot i ∈ S
    · have hzero : ρ (idemp u ⟨μ.val + simpleRoot i, hm⟩) = 0 := by
        by_contra hne
        have hle := hμ_max ⟨_, hm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [weightHeight_add, weightHeight_simpleRoot] at hle
        omega
      simp only [hm, ↓reduceDIte, map_mul, hzero, zero_mul, LinearMap.zero_apply]
    · simp only [hm, ↓reduceDIte, map_zero, LinearMap.zero_apply]
  refine ⟨μ, ρ (idemp u μ) v₀, hv₀, hidem μ v₀, hv_E,
    isDominant_of_max_weightHeight hq (M := M) hv₀ (hidem μ v₀) hv_E, fun ν hnot ↦ ?_⟩
  by_contra hne
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : M, ρ (idemp u ν) w₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (LinearMap.ext hall)
  exact hnot (active_weight_mem_dominatedFinset hq (M := M) hv₀ (hidem μ v₀) hv_E hw₀
    (hidem ν w₀))

section HighestWeightScalar

variable {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}

/-- A nonempty word in the $E_i$ kills every highest weight vector. -/
private theorem wordE_apply_eq_zero {M : Type*} [AddCommGroup M] [Module K M]
    (ρ : DotAlgRing K u S →ₐ[K] Module.End K M) {v : M}
    (hE : ∀ i : Fin (m - 1), ρ (genE u i) v = 0) {l : List (Fin (m - 1))} (hl : l ≠ []) :
    ρ (wordE u l) v = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons j t ih =>
    rw [wordE_cons, map_mul, mul_apply_eq_comp]
    cases t with
    | nil => rw [wordE_nil, map_one, one_apply_eq_self, hE j]
    | cons j' t' => rw [ih (List.cons_ne_nil _ _), map_zero]

/-- A nonempty word in the $F_i$ has no component of weight zero:
$\mathbf{1}_\mu F_{i_1} \cdots F_{i_k} \mathbf{1}_\mu = 0$ for $k > 0$. -/
private theorem idemp_mul_wordF_mul_idemp_eq_zero (μ : S) {l : List (Fin (m - 1))}
    (hl : l ≠ []) : idemp (R := K) u μ * wordF u l * idemp u μ = 0 := by
  rw [← weightIdemp_coe]
  refine weightIdemp_mul_wordF_mul_weightIdemp_of_ne l fun h ↦ ?_
  have hh := congrArg weightHeight h
  rw [weightHeight_sub, weightHeight_sum_map_simpleRoot] at hh
  have := List.length_pos_iff.mpr hl
  omega

/-- The element $\mathbf{1}_\mu a \mathbf{1}_\mu$ acts on every highest weight vector of weight
$\mu$, in every representation, by one and the same scalar. -/
private theorem exists_scalar_forall_highestWeight (μ : S) (a : DotAlgRing K u S) :
    ∃ c : K, ∀ {M : Type u} [AddCommGroup M] [Module K M]
      (ρ : DotAlgRing K u S →ₐ[K] Module.End K M) (v : M),
      ρ (idemp u μ) v = v → (∀ i : Fin (m - 1), ρ (genE u i) v = 0) →
      ρ (idemp u μ * a * idemp u μ) v = c • v := by
  have ha : a ∈ Submodule.span K {x : DotAlgRing K u S |
      ∃ (l₁ l₂ : List (Fin (m - 1))) (ξ : S), x = wordF u l₁ * wordE u l₂ * idemp u ξ} := by
    rw [span_wordF_wordE_idemp_eq_top]; trivial
  have hzero : ∀ {x : DotAlgRing K u S}, idemp u μ * x * idemp u μ = 0 →
      ∃ c : K, ∀ {M : Type u} [AddCommGroup M] [Module K M]
        (ρ : DotAlgRing K u S →ₐ[K] Module.End K M) (v : M),
        ρ (idemp u μ) v = v → (∀ i : Fin (m - 1), ρ (genE u i) v = 0) →
        ρ (idemp u μ * x * idemp u μ) v = c • v := fun h0 ↦
    ⟨0, fun ρ v _ _ ↦ by rw [h0, map_zero, LinearMap.zero_apply, zero_smul]⟩
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l₁, l₂, ξ, rfl⟩ := hx
    by_cases hξ : ξ = μ
    · subst hξ
      by_cases hl₂ : l₂ = []
      · subst hl₂
        by_cases hl₁ : l₁ = []
        · subst hl₁
          refine ⟨1, fun ρ v hwt _ ↦ ?_⟩
          simp only [wordF_nil, wordE_nil, mul_one, one_mul, idemp_mul, ↓reduceIte, hwt, one_smul]
        · refine hzero ?_
          rw [wordE_nil, mul_one, ← mul_assoc, idemp_mul_wordF_mul_idemp_eq_zero ξ hl₁, zero_mul]
      · refine ⟨0, fun ρ v hwt hE ↦ ?_⟩
        simp only [map_mul, mul_apply_eq_comp, hwt, wordE_apply_eq_zero ρ hE hl₂, map_zero,
          zero_smul]
    · refine hzero ?_
      rw [mul_assoc, mul_assoc, idemp_mul, ite_eq_right hξ, mul_zero, mul_zero]
  | zero => exact hzero (by rw [mul_zero, zero_mul])
  | add x y _ _ hx hy =>
    obtain ⟨c₁, h₁⟩ := hx
    obtain ⟨c₂, h₂⟩ := hy
    exact ⟨c₁ + c₂, fun ρ v hwt hE ↦ by
      rw [mul_add, add_mul, map_add, LinearMap.add_apply, h₁ ρ v hwt hE, h₂ ρ v hwt hE,
        add_smul]⟩
  | smul r x _ hx =>
    obtain ⟨c, h⟩ := hx
    exact ⟨r * c, fun ρ v hwt hE ↦ by
      rw [mul_smul_comm, smul_mul_assoc, map_smul, LinearMap.smul_apply, h ρ v hwt hE,
        smul_smul]⟩

/-- Two `DotAlgRing K u S`-representations separated by an element `a` (acting as `0` on `M₁` and
`1` on `M₂`) cannot share a highest weight `μ : S`. -/
private theorem false_of_same_hw_separated {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (ρ₁ : DotAlgRing K u S →ₐ[K] Module.End K M₁)
    (ρ₂ : DotAlgRing K u S →ₐ[K] Module.End K M₂)
    {μ : S} {v₁ : M₁} {v₂ : M₂}
    (hv₁_ne : v₁ ≠ 0) (hv₁_wt : ρ₁ (idemp u μ) v₁ = v₁)
    (hv₁_E : ∀ i : Fin (m - 1), ρ₁ (genE u i) v₁ = 0)
    (hv₂_ne : v₂ ≠ 0) (hv₂_wt : ρ₂ (idemp u μ) v₂ = v₂)
    (hv₂_E : ∀ i : Fin (m - 1), ρ₂ (genE u i) v₂ = 0)
    (a : DotAlgRing K u S) (ha1 : ρ₁ a = 0) (ha2 : ρ₂ a = 1) : False := by
  obtain ⟨c, hc⟩ := exists_scalar_forall_highestWeight μ a
  have hc1 := hc ρ₁ v₁ hv₁_wt hv₁_E
  have hc2 := hc ρ₂ v₂ hv₂_wt hv₂_E
  simp only [map_mul, ha1, mul_zero, zero_mul, LinearMap.zero_apply] at hc1
  simp only [map_mul, ha2, mul_one, mul_apply_eq_comp, hv₂_wt] at hc2
  rw [(smul_eq_zero.mp hc1.symm).resolve_right hv₁_ne, zero_smul] at hc2
  exact hv₂_ne hc2

/-- A simple representation `ρ` of `DotAlgRing K u S` with a highest weight vector of dominant
weight `μ`, in which the weights outside `dominatedFinset μ` do not occur, is a quotient of the
cyclic module `dotAlgIrred K u μ`. -/
private theorem exists_surjective_dotAlgIrred_of_highestWeight {M : Type*}
    [AddCommGroup M] [Module K M] (ρ : DotAlgRing K u S →ₐ[K] Module.End K M)
    (hsimp : let _ : Module (DotAlgRing K u S) M := Module.compHom M ρ.toRingHom
      IsSimpleModule (DotAlgRing K u S) M)
    {μ : S} (hdom : IsDominant μ.val) (hSub : dominatedFinset μ.val ⊆ S) {v : M}
    (hv_ne : v ≠ 0) (hv_wt : ρ (idemp u μ) v = v)
    (hvan : ∀ ν : S, ν.val ∉ dominatedFinset μ.val → ρ (idemp u ν) = 0) :
    ∃ f : dotAlgIrred K u μ.val →ₗ[K] M, Function.Surjective f ∧
      ∀ (a : DotAlgRing K u S) (x : dotAlgIrred K u μ.val),
        f (dotAlgIrredRep u hSub a x) = ρ a (f x) := by
  have hρ' : ∀ a, restrictFinsetLift hSub ρ hvan (DotAlgRing.restrictFinset u hSub a) = ρ a :=
    AlgHom.congr_fun (restrictFinsetLift_comp_restrictFinset hSub ρ hvan)
  let μS : dominatedFinset μ.val := ⟨μ.val, (mem_dominatedFinset _).mpr (dominates_refl hdom)⟩
  have hidemp : restrictFinsetLift hSub ρ hvan (idemp u μS) v = v := by
    have h := hρ' (idemp u μ)
    rw [DotAlgRing.restrictFinset_idemp, dite_eq_left_of_eq_true (eq_true μS.property)] at h
    rw [show restrictFinsetLift hSub ρ hvan (idemp u μS) = ρ (idemp u μ) from h, hv_wt]
  let f : dotAlgIrred K u μ.val →ₗ[K] M :=
    { toFun := fun x ↦ restrictFinsetLift hSub ρ hvan x.val v
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun c x ↦ by simp [map_smul] }
  have hf : ∀ x, f x = restrictFinsetLift hSub ρ hvan x.val v := fun _ ↦ rfl
  refine ⟨f, fun y ↦ ?_, fun a x ↦ ?_⟩
  · let _ : Module (DotAlgRing K u S) M := Module.compHom M ρ.toRingHom
    have _ : IsSimpleModule (DotAlgRing K u S) M := hsimp
    obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective (DotAlgRing K u S) hv_ne y
    refine ⟨⟨DotAlgRing.restrictFinset u hSub a * idemp u μS, mul_idemp_mem_cyclicIdeal μS _⟩, ?_⟩
    rw [hf, map_mul, mul_apply_eq_comp, hidemp, hρ']
    exact ha
  · rw [hf, hf, dotAlgIrredRep_eq, Algebra.lsmul_coe, Submodule.coe_smul, smul_eq_mul, map_mul,
      mul_apply_eq_comp, hρ']

end HighestWeightScalar

/-- Highest weights of the factors of a Wedderburn decomposition: let `Ψ` be an isomorphism of
`DotAlgRing K u (nonnegSumFinset m r)` with a product of endomorphism algebras of nonzero
finite-dimensional spaces `M lam` indexed by the partitions of `r` with at most `m` parts. Then
the highest weights of the simple modules `M lam` are in bijection with the dominant nonnegative
weights of sum `r`, and each `M lam` is a quotient of the cyclic module of its highest weight. -/
private theorem exists_highestWeight_bijective_of_algEquiv {K : Type u} [Field K]
    [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K)) {m r : ℕ}
    (M : PartitionBounded m r → Type u) [∀ lam, AddCommGroup (M lam)] [∀ lam, Module K (M lam)]
    [∀ lam, Nontrivial (M lam)]
    (Ψ : DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K] ∀ lam, Module.End K (M lam)) :
    ∃ hw : PartitionBounded m r → domNonnegSumFinset m r, Function.Bijective hw ∧
      ∀ lam, ∃ f : dotAlgIrred K u (hw lam).val →ₗ[K] M lam, Function.Surjective f ∧
        ∀ (a : DotAlgRing K u (nonnegSumFinset m r)) (x : dotAlgIrred K u (hw lam).val),
          f (dotAlgIrredRep u (dominatedFinset_subset_nonnegSumFinset (hw lam).property) a x) =
            Ψ a lam (f x) := by
  classical
  -- The simple modules `M lam` and their highest weights.
  let ρ : ∀ lam : PartitionBounded m r,
      DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] Module.End K (M lam) :=
    fun lam ↦ (Pi.evalAlgHom K (fun lam ↦ Module.End K (M lam)) lam).comp Ψ.toAlgHom
  have hρ_surj : ∀ lam, Function.Surjective (ρ lam) := fun lam f ↦
    ⟨Ψ.symm (Pi.single lam f), by simp [ρ]⟩
  have hsimp : ∀ lam,
      let _ : Module (DotAlgRing K u (nonnegSumFinset m r)) (M lam) :=
        Module.compHom (M lam) (ρ lam).toRingHom
      IsSimpleModule (DotAlgRing K u (nonnegSumFinset m r)) (M lam) := fun lam ↦ by
    let _ : Module (DotAlgRing K u (nonnegSumFinset m r)) (M lam) :=
      Module.compHom (M lam) (ρ lam).toRingHom
    have : IsScalarTower K (DotAlgRing K u (nonnegSumFinset m r)) (M lam) :=
      ⟨fun c a v ↦ congrArg (· v) (map_smul (ρ lam) c a)⟩
    exact PaperLib.isSimpleModule_of_lsmul_surjective fun f ↦
      (hρ_surj lam f).imp fun a ha ↦ ha ▸ rfl
  choose hw_sub hw_v hw_v_ne hw_v_wt hw_v_E hw_dom hw_van using fun lam ↦
    exists_hw_of_dotAlgSimple (isGenericQuantumParameter_of_transcendental hq) (ρ lam) (hsimp lam)
  have hw_mem : ∀ lam, (hw_sub lam).val ∈ domNonnegSumFinset m r := fun lam ↦
    mem_domNonnegSumFinset.mpr ⟨hw_dom lam, mem_nonnegSumFinset.mp (hw_sub lam).property⟩
  let hw : PartitionBounded m r → domNonnegSumFinset m r := fun lam ↦
    ⟨(hw_sub lam).val, hw_mem lam⟩
  -- Distinct factors have distinct highest weights, so `hw` is a bijection by counting.
  have hhw_inj : Function.Injective hw := by
    intro lam₁ lam₂ heq
    by_contra hne
    have hμ_eq : hw_sub lam₁ = hw_sub lam₂ :=
      Subtype.ext (show (hw_sub lam₁).val = (hw_sub lam₂).val from
        congrArg (fun x : domNonnegSumFinset m r ↦ x.val) heq)
    exact false_of_same_hw_separated (ρ lam₁) (ρ lam₂)
      (hw_v_ne lam₁) (hw_v_wt lam₁) (hw_v_E lam₁)
      (hw_v_ne lam₂) (hμ_eq ▸ hw_v_wt lam₂) (hw_v_E lam₂)
      (Ψ.symm (Pi.single lam₂ 1)) (by simp [ρ, Pi.single_eq_of_ne hne]) (by simp [ρ])
  have hhw_bij : Function.Bijective hw :=
    (Fintype.bijective_iff_injective_and_card hw).mpr
      ⟨hhw_inj, by simpa using card_partitionBounded_eq_card_domNonneg m r⟩
  -- Each `M lam` is a quotient of the cyclic module of its highest weight.
  choose f hf_surj hf using fun lam ↦
    exists_surjective_dotAlgIrred_of_highestWeight (ρ lam) (hsimp lam) (hw_dom lam)
      (dominatedFinset_subset_nonnegSumFinset (hw_mem lam)) (hw_v_ne lam) (hw_v_wt lam)
      (hw_van lam)
  exact ⟨hw, hhw_bij, fun lam ↦ ⟨f lam, hf_surj lam, hf lam⟩⟩

/-- Highest weight theory for a Wedderburn decomposition: let `Ψ` be an isomorphism of
`DotAlgRing K u (nonnegSumFinset m r)` with a product of endomorphism algebras of nonzero
finite-dimensional spaces `M lam` indexed by the partitions of `r` with at most `m` parts. Then
1. `DotAlgRing K u (nonnegSumFinset m r)` is canonically isomorphic as a `K`-algebra to
   `∀ μ : domNonnegSumFinset m r, Module.End K (dotAlgIrred K u μ ...)`, via `dotAlgIrredRep`.
2. For every `μ ∈ domNonnegSumFinset m r`,
   `Module.finrank K (dotAlgIrred K u μ) = Module.finrank ℂ (TauCeti.glIrreducible m μ)`. -/
private theorem bijective_pi_dotAlgIrredRep_of_algEquiv {K : Type u} [Field K]
    [CharZero K] {u : Kˣ} (hq : Transcendental ℚ (u : K)) {m r : ℕ}
    (M : PartitionBounded m r → Type u) [∀ lam, AddCommGroup (M lam)] [∀ lam, Module K (M lam)]
    [∀ lam, Nontrivial (M lam)] [∀ lam, FiniteDimensional K (M lam)]
    (Ψ : DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K] ∀ lam, Module.End K (M lam)) :
    Function.Bijective
        (AlgHom.pi fun μ : domNonnegSumFinset m r ↦
          dotAlgIrredRep u (dominatedFinset_subset_nonnegSumFinset μ.property)) ∧
      ∀ μ : domNonnegSumFinset m r,
        Module.finrank K (dotAlgIrred K u μ.val) =
          Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.val j : ℂ))) := by
  classical
  obtain ⟨hw, hhw_bij, hf⟩ := exists_highestWeight_bijective_of_algEquiv hq M Ψ
  choose f hf_surj hf using hf
  have hw_dom : ∀ lam, IsDominant (hw lam).val := fun lam ↦
    (mem_domNonnegSumFinset.mp (hw lam).property).left
  -- Dimension count: `dim M lam ≤ dim dotAlgIrred ≤ dim glIrreducible`, with equal sums of squares.
  have hle_M_irred : ∀ lam,
      Module.finrank K (M lam) ≤ Module.finrank K (dotAlgIrred K u (hw lam).val) :=
    fun lam ↦ LinearMap.finrank_le_finrank_of_surjective (hf_surj lam)
  have hle_irred_gl : ∀ lam,
      Module.finrank K (dotAlgIrred K u (hw lam).val) ≤
        Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw lam).val j : ℂ))) :=
    fun lam ↦
      (DotAlgRing.finrank_cyclicIdeal_le_classical hq (dominatedFinset (hw lam).val)
        ⟨(hw lam).val, (mem_dominatedFinset _).mpr (dominates_refl (hw_dom lam))⟩).trans
        (finrank_cyclicIdeal_complex_le (hw lam).val (hw_dom lam))
  have hsum_sq_eq :
      (∑ lam : PartitionBounded m r, (Module.finrank K (M lam)) ^ 2) =
        ∑ lam : PartitionBounded m r,
          (Module.finrank ℂ
            (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw lam).val j : ℂ)))) ^ 2 := by
    have h1 : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) =
        ∑ lam : PartitionBounded m r, (Module.finrank K (M lam)) ^ 2 := by
      rw [Ψ.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun lam _ ↦ by rw [Module.finrank_linearMap, sq]
    rw [← h1, finrank_dotAlgRing_nonnegSumFinset hq m r, ← Finset.sum_coe_sort]
    exact (Fintype.sum_equiv (Equiv.ofBijective hw hhw_bij) _ _ fun _ ↦ rfl).symm
  have hfin_eq : ∀ lam : PartitionBounded m r,
      Module.finrank K (M lam) =
        Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ ((hw lam).val j : ℂ))) :=
    fun lam ↦ Nat.pow_left_injective two_ne_zero
      ((Finset.sum_eq_sum_iff_of_le fun l _ ↦
        Nat.pow_le_pow_left ((hle_M_irred l).trans (hle_irred_gl l)) 2).mp hsum_sq_eq lam
          (Finset.mem_univ lam))
  let fEquiv : ∀ lam : PartitionBounded m r,
      dotAlgIrred K u (hw lam).val ≃ₗ[K] M lam := fun lam ↦
    LinearEquiv.ofBijective (f lam)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (le_antisymm ((hle_irred_gl lam).trans_eq (hfin_eq lam).symm) (hle_M_irred lam))).mpr
          (hf_surj lam), hf_surj lam⟩
  refine ⟨?_, fun μ ↦ ?_⟩
  · -- Conjugating by the `fEquiv lam` and reindexing along `hw` turns the product of the
    -- representations `dotAlgIrredRep` into `Ψ`.
    let Φ := AlgHom.pi fun μ : domNonnegSumFinset m r ↦
      dotAlgIrredRep u (dominatedFinset_subset_nonnegSumFinset μ.property)
    let conjEquiv : (∀ μ : domNonnegSumFinset m r,
          Module.End K (dotAlgIrred K u μ.val)) ≃ₐ[K]
        ∀ lam : PartitionBounded m r, Module.End K (M lam) :=
      piEndCongr
        (fun μ : domNonnegSumFinset m r ↦
          dotAlgIrred K u μ.val)
        M (Equiv.ofBijective hw hhw_bij) (fun lam ↦ (fEquiv lam).symm)
    have hcomp : conjEquiv.toAlgHom.comp Φ = Ψ.toAlgHom := by
      refine AlgHom.ext fun a ↦ funext fun lam ↦ LinearMap.ext fun y ↦ ?_
      obtain ⟨x, rfl⟩ := (fEquiv lam).surjective y
      -- Unfold `conjEquiv` (`piEndCongr`), `AlgHom.comp`, `Φ`, and `Ψ`.
      change fEquiv lam
        (dotAlgIrredRep u (dominatedFinset_subset_nonnegSumFinset (hw lam).property) a
          ((fEquiv lam).symm (fEquiv lam x))) = Ψ a lam (fEquiv lam x)
      rw [LinearEquiv.symm_apply_apply]
      exact hf lam a x
    have hbij : Function.Bijective (conjEquiv.toAlgHom.comp Φ) := hcomp ▸ Ψ.bijective
    exact (Function.Bijective.of_comp_iff' conjEquiv.bijective Φ).mp hbij
  · obtain ⟨lam, rfl⟩ := hhw_bij.right μ
    exact le_antisymm (hle_irred_gl lam) ((hfin_eq lam).symm.trans_le (hle_M_irred lam))

/-- For every characteristic-zero field `K`, transcendental `u : Kˣ`, and `m r : ℕ`,
1. `DotAlgRing K u (nonnegSumFinset m r)` is canonically isomorphic as a `K`-algebra to
   `∀ μ : domNonnegSumFinset m r, Module.End K (dotAlgIrred K u μ ...)`, via `dotAlgIrredRep`.
2. For every `μ ∈ domNonnegSumFinset m r`,
   `Module.finrank K (dotAlgIrred K u μ) = Module.finrank ℂ (TauCeti.glIrreducible m μ)`.

By quantum Schur–Weyl duality the algebra is the centralizer of the Hecke algebra on tensor
space, hence a product of endomorphism algebras of the multiplicity spaces. -/
private theorem bijective_pi_dotAlgIrredRep_and_finrank_dotAlgIrred {K : Type u} [Field K]
    [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Function.Bijective
        (AlgHom.pi fun μ : domNonnegSumFinset m r ↦
          dotAlgIrredRep u (dominatedFinset_subset_nonnegSumFinset μ.property)) ∧
      ∀ μ : domNonnegSumFinset m r,
        Module.finrank K (dotAlgIrred K u μ.val) =
          Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ.val j : ℂ))) := by
  classical
  have hsub := sub_inv_ne_zero_of_transcendental hq
  obtain ⟨S, hS_simp, hS_split, hS_ne, hM_simp, -, e, -, he_hecke⟩ :=
    quantumSchurDuality_bimodule_decomposition hq m r
  let M : PartitionBounded m r → Type u :=
    fun lam ↦ MultiplicitySpace K hsub m r (S lam)
  have hM_nontrivial : ∀ lam, Nontrivial (M lam) := fun lam ↦ (hM_simp lam).nontrivial
  have hM_fin : ∀ lam, FiniteDimensional K (M lam) := fun lam ↦
    have : Nontrivial (S lam) := (hS_simp lam).nontrivial
    have : FiniteDimensional K ((Fin r → Fin m) →₀ K) :=
      Module.Finite.of_basis Finsupp.basisSingleOne
    finiteDimensional_of_linearEquiv_directSum_tensor M (fun lam ↦ S lam) e lam
  exact bijective_pi_dotAlgIrredRep_of_algEquiv hq M
    ((dotAlgTensorRepToCentEquiv hq m r).trans
      ((endCentralizerEquivPiEnd M (fun lam ↦ S lam) hS_simp hS_split hS_ne e he_hecke).trans
        (Subalgebra.equivOfEq _ _ (centralizer_lsmul_hecke_eq_jimbo u m r))).symm)

/-- Exact dimension of `dotAlgIrred K u μ` for any dominant nonnegative `μ` over a
characteristic-zero field `K` with transcendental `u : Kˣ`. -/
theorem finrank_dotAlgIrred_eq_glIrreducible {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (μ : GlWeight m) (hdom : IsDominant μ)
    (hnonneg : ∀ j : Fin m, 0 ≤ μ j) :
    Module.finrank K (dotAlgIrred K u μ) =
      Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ))) := by
  let r : ℕ := (weightSum μ).toNat
  have hsum_nonneg : 0 ≤ weightSum μ := Finset.sum_nonneg fun j _ ↦ hnonneg j
  have hμ_mem : μ ∈ domNonnegSumFinset m r :=
    mem_domNonnegSumFinset.mpr ⟨hdom, hnonneg, (Int.toNat_of_nonneg hsum_nonneg).symm⟩
  exact (bijective_pi_dotAlgIrredRep_and_finrank_dotAlgIrred hq m r).right ⟨μ, hμ_mem⟩

/-- Canonical Wedderburn isomorphism for `DotAlgRing K u (nonnegSumFinset m r)`. -/
def dotAlgRingNonnegEquivPiEnd {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K]
      ∀ μ : domNonnegSumFinset m r,
        Module.End K (dotAlgIrred K u μ.val) :=
  AlgEquiv.ofBijective
    (AlgHom.pi fun μ : domNonnegSumFinset m r ↦
      dotAlgIrredRep u (dominatedFinset_subset_nonnegSumFinset μ.property))
    (bijective_pi_dotAlgIrredRep_and_finrank_dotAlgIrred hq m r).left

/-- The components of `dotAlgRingNonnegEquivPiEnd` are the representations `dotAlgIrredRep`. -/
@[simp] theorem dotAlgRingNonnegEquivPiEnd_apply {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) (a : DotAlgRing K u (nonnegSumFinset m r))
    (μ : domNonnegSumFinset m r) :
    dotAlgRingNonnegEquivPiEnd hq m r a μ =
      dotAlgIrredRep u (dominatedFinset_subset_nonnegSumFinset μ.property) a := by rfl

end DotAlgIrred

/-! ### Doty's Theorem (Lemma 4.4.2) -/

section DotyTheorem

open DotAlgRing

variable {K : Type u} [Field K] {u : Kˣ} {m : ℕ}

/-- The action map of Lemma 4.4.2 on the presented algebra: for a set `S` of weights containing
the weights dominated by each of its dominant members, the product over the dominant `μ ∈ S` of
the representations `dotAlgIrredRep` of `DotAlgRing K u S` on the modules `dotAlgIrred K u μ`. -/
def dotAlgIrredPiRep (u : Kˣ) {S : Finset (GlWeight m)}
    (hsub : ∀ μ ∈ S.filter IsDominant, dominatedFinset μ ⊆ S) :
    DotAlgRing K u S →ₐ[K] ∀ μ : S.filter IsDominant, Module.End K (dotAlgIrred K u μ.val) :=
  AlgHom.pi fun μ ↦ dotAlgIrredRep u (hsub μ.val μ.property)

/-- The components of `dotAlgIrredPiRep` are the representations `dotAlgIrredRep`. -/
@[simp] theorem dotAlgIrredPiRep_apply (u : Kˣ) {S : Finset (GlWeight m)}
    (hsub : ∀ μ ∈ S.filter IsDominant, dominatedFinset μ ⊆ S) (a : DotAlgRing K u S)
    (μ : S.filter IsDominant) :
    dotAlgIrredPiRep u hsub a μ = dotAlgIrredRep u (hsub μ.val μ.property) a := by
  rfl

/-- For a set `S` of nonnegative weights of sum `r`, the representations of `DotAlgRing K u S` on
the modules `dotAlgIrred K u μ` are jointly surjective: they are restrictions of those of the
algebra truncated to all nonnegative weights of sum `r`. -/
private theorem surjective_dotAlgIrredPiRep_of_subset [CharZero K]
    (hq : Transcendental ℚ (u : K)) {r : ℕ} {S : Finset (GlWeight m)}
    (hS : S ⊆ nonnegSumFinset m r) (hsub : ∀ μ ∈ S.filter IsDominant, dominatedFinset μ ⊆ S) :
    Function.Surjective (dotAlgIrredPiRep (K := K) u hsub) := by
  intro g
  have hmem : ∀ μ : S.filter IsDominant, μ.val ∈ domNonnegSumFinset m r := fun μ ↦ by
    obtain ⟨hμS, hdom⟩ := Finset.mem_filter.mp μ.property
    obtain ⟨hnonneg, hsum⟩ := mem_nonnegSumFinset.mp (hS hμS)
    exact mem_domNonnegSumFinset.mpr ⟨hdom, hnonneg, hsum⟩
  -- Extend `g` by zero to all dominant nonnegative weights and lift it to the larger algebra.
  let g' : ∀ μ : domNonnegSumFinset m r, Module.End K (dotAlgIrred K u μ.val) :=
    fun μ ↦ if hm : μ.val ∈ S then
      g ⟨μ.val, Finset.mem_filter.mpr ⟨hm, (mem_domNonnegSumFinset.mp μ.property).left⟩⟩
    else 0
  refine ⟨DotAlgRing.restrictFinset u hS ((dotAlgRingNonnegEquivPiEnd hq m r).symm g'),
    funext fun μ ↦ ?_⟩
  have happly := congrFun
    ((dotAlgRingNonnegEquivPiEnd hq m r).apply_symm_apply g') ⟨μ.val, hmem μ⟩
  rw [dotAlgRingNonnegEquivPiEnd_apply, dotAlgIrredRep_eq] at happly
  rw [dotAlgIrredPiRep_apply, dotAlgIrredRep_eq, ← AlgHom.comp_apply (restrictFinset u _),
    DotAlgRing.restrictFinset_comp, happly]
  simp only [g', (Finset.mem_filter.mp μ.property).left, ↓reduceDIte]

/-- Lemma 4.4.2 for the presented algebra and a dominant weight `lam` with nonnegative entries:
the action map is surjective by quantum Schur–Weyl duality, and the dimension of the algebra is
at most that of the product of matrix algebras by comparison with $q = 1$. -/
private theorem bijective_dotAlgIrredPiRep_of_nonneg [CharZero K]
    (hq : Transcendental ℚ (u : K)) {lam : GlWeight m} (hdom : IsDominant lam)
    (hnonneg : ∀ j : Fin m, 0 ≤ lam j)
    (hsub : ∀ μ ∈ (dominatedFinset lam).filter IsDominant,
      dominatedFinset μ ⊆ dominatedFinset lam) :
    Function.Bijective (dotAlgIrredPiRep (K := K) u hsub) := by
  have hlam : lam ∈ domNonnegSumFinset m (weightSum lam).toNat := mem_domNonnegSumFinset.mpr
    ⟨hdom, hnonneg, (Int.toNat_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnonneg j)).symm⟩
  have hS := dominatedFinset_subset_nonnegSumFinset hlam
  have hsurj := surjective_dotAlgIrredPiRep_of_subset hq hS hsub
  have _ : FiniteDimensional K (DotAlgRing K u (dominatedFinset lam)) := moduleFinite K u _
  have hfin : Module.finrank K (DotAlgRing K u (dominatedFinset lam)) =
      Module.finrank K (∀ μ : (dominatedFinset lam).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val)) := by
    refine le_antisymm ?_
      (LinearMap.finrank_le_finrank_of_surjective
        (f := (dotAlgIrredPiRep u hsub).toLinearMap) hsurj)
    refine (finrank_dotAlgRing_le_classical hq _).trans ((finrank_dotAlgRing_complex_le
      fun ν hν ↦ (mem_nonnegSumFinset.mp (hS hν)).right).trans_eq ?_)
    rw [Module.finrank_pi_fintype, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    obtain ⟨hμS, hμdom⟩ := Finset.mem_filter.mp μ.property
    rw [Module.finrank_linearMap, sq, finrank_dotAlgIrred_eq_glIrreducible hq μ.val hμdom
      (mem_nonnegSumFinset.mp (hS hμS)).left]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (dotAlgIrredPiRep u hsub).toLinearMap) hfin).mpr hsurj, hsurj⟩

/-- Lemma 4.4.2 for the presented algebra and an arbitrary dominant weight `lam`: translating
the weights by a constant reduces to weights with nonnegative entries. -/
private theorem bijective_dotAlgIrredPiRep_dominated [CharZero K]
    (hq : Transcendental ℚ (u : K)) {lam : GlWeight m} (hdom : IsDominant lam)
    (hsub : ∀ μ ∈ (dominatedFinset lam).filter IsDominant,
      dominatedFinset μ ⊆ dominatedFinset lam) :
    Function.Bijective (dotAlgIrredPiRep (K := K) u hsub) := by
  let c : ℤ := ∑ j : Fin m, ((lam j).natAbs : ℤ)
  have hnonneg : ∀ j : Fin m, 0 ≤ shiftWeight c lam j := fun j ↦ by
    have hle : ((lam j).natAbs : ℤ) ≤ c :=
      Finset.single_le_sum (f := fun k : Fin m ↦ ((lam k).natAbs : ℤ))
        (fun k _ ↦ Int.natCast_nonneg _) (Finset.mem_univ j)
    simp only [shiftWeight_apply]
    omega
  have hmemD : ∀ μ, shiftWeight c μ ∈ (dominatedFinset (shiftWeight c lam)).filter IsDominant ↔
      μ ∈ (dominatedFinset lam).filter IsDominant := fun μ ↦ by
    rw [Finset.mem_filter, Finset.mem_filter, shiftWeight_mem_dominatedFinset,
      isDominant_shiftWeight]
  have hsub' : ∀ μ ∈ (dominatedFinset (shiftWeight c lam)).filter IsDominant,
      dominatedFinset μ ⊆ dominatedFinset (shiftWeight c lam) := fun μ hμ ↦
    dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp hμ).left
  have hbij := bijective_dotAlgIrredPiRep_of_nonneg hq
    ((isDominant_shiftWeight c lam).mpr hdom) hnonneg hsub'
  let e := DotAlgRing.shiftEquiv (R := K) u c (shiftWeight_mem_dominatedFinset c lam)
  -- The action map of `lam` is conjugate to that of its translate, which is injective.
  have hinj : Function.Injective (dotAlgIrredPiRep (K := K) u hsub) := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha ↦
      (map_eq_zero_iff e e.injective).mp ((map_eq_zero_iff _ hbij.injective).mp ?_)
    funext ⟨μ', hμ'⟩
    obtain ⟨μ, rfl⟩ : ∃ μ, shiftWeight c μ = μ' :=
      ⟨shiftWeight (-c) μ', shiftWeight_shiftWeight_neg c μ'⟩
    have hμ := (hmemD μ).mp hμ'
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := (dotAlgIrredShiftEquiv K u μ c).surjective y
    rw [dotAlgIrredPiRep_apply, ← dotAlgIrredShiftEquiv_dotAlgIrredRep u c _ (hsub μ hμ),
      ← dotAlgIrredPiRep_apply u hsub a ⟨μ, hμ⟩, ha]
    simp only [Pi.zero_apply, LinearMap.zero_apply, map_zero]
  have _ : FiniteDimensional K (DotAlgRing K u (dominatedFinset lam)) := moduleFinite K u _
  have hfin : Module.finrank K (DotAlgRing K u (dominatedFinset lam)) =
      Module.finrank K (∀ μ : (dominatedFinset lam).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val)) := by
    rw [e.toLinearEquiv.finrank_eq, (AlgEquiv.ofBijective _ hbij).toLinearEquiv.finrank_eq,
      Module.finrank_pi_fintype, Module.finrank_pi_fintype,
      Finset.sum_coe_sort _ fun ν : GlWeight m ↦
        Module.finrank K (Module.End K (dotAlgIrred K u ν)),
      Finset.sum_coe_sort _ fun ν : GlWeight m ↦
        Module.finrank K (Module.End K (dotAlgIrred K u ν))]
    refine (Finset.sum_nbij' (shiftWeight c) (shiftWeight (-c)) (fun μ hμ ↦ (hmemD μ).mpr hμ)
      (fun μ' hμ' ↦ (hmemD _).mp (by rwa [shiftWeight_shiftWeight_neg]))
      (fun μ _ ↦ shiftWeight_neg_shiftWeight c μ) (fun μ' _ ↦ shiftWeight_shiftWeight_neg c μ')
      fun μ _ ↦ ?_).symm
    rw [Module.finrank_linearMap, Module.finrank_linearMap,
      (dotAlgIrredShiftEquiv K u μ c).finrank_eq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (dotAlgIrredPiRep u hsub).toLinearMap) hfin).mp hinj⟩

/-- **Lemma 4.4.2** for the presented algebra: if `S` is the set of weights dominated by a
dominant weight `lam`, the action map `dotAlgIrredPiRep` of `DotAlgRing K u S` on the modules
`dotAlgIrred K u μ`, `μ ∈ S` dominant, is bijective. -/
theorem bijective_dotAlgIrredPiRep [CharZero K] (hq : Transcendental ℚ (u : K))
    {S : Finset (GlWeight m)} {lam : GlWeight m} (hdom : IsDominant lam)
    (hS : S = dominatedFinset lam)
    (hsub : ∀ μ ∈ S.filter IsDominant, dominatedFinset μ ⊆ S) :
    Function.Bijective (dotAlgIrredPiRep (K := K) u hsub) := by
  subst hS
  exact bijective_dotAlgIrredPiRep_dominated hq hdom hsub

/-- **Lemma 4.4.2** for the presented algebra `DotAlgRing K u (dominatedFinset lam)` of a
dominant weight `lam`: the action map `dotAlgIrredPiRep` is an isomorphism onto the product of
the endomorphism algebras of the modules `dotAlgIrred K u μ`, `μ ≤ lam` dominant. -/
def dotAlgRingDominatedEquivPiEnd [CharZero K] (hq : Transcendental ℚ (u : K))
    (lam : GlWeight m) (hdom : IsDominant lam) :
    DotAlgRing K u (dominatedFinset lam) ≃ₐ[K]
      ∀ μ : (dominatedFinset lam).filter IsDominant, Module.End K (dotAlgIrred K u μ.val) :=
  AlgEquiv.ofBijective
    (dotAlgIrredPiRep u fun _ hμ ↦
      dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp hμ).left)
    (bijective_dotAlgIrredPiRep hq hdom rfl _)

/-- Each component of `dotAlgRingDominatedEquivPiEnd` is the representation `dotAlgIrredRep`. -/
@[simp] theorem dotAlgRingDominatedEquivPiEnd_apply [CharZero K] (hq : Transcendental ℚ (u : K))
    (lam : GlWeight m) (hdom : IsDominant lam) (a : DotAlgRing K u (dominatedFinset lam))
    (μ : (dominatedFinset lam).filter IsDominant) :
    dotAlgRingDominatedEquivPiEnd hq lam hdom a μ =
      dotAlgIrredRep u
        (dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp μ.property).left) a := by
  rfl

/-- **Lemma 4.4.2** for the algebra $\dot{U}_q(\mathfrak{gl}_m)$ truncated to the $n$-bounded
weights of sum $d \le mn$: the action map `dotAlgIrredPiRep` is an isomorphism onto the product
of the endomorphism algebras of the modules `dotAlgIrred K u μ` of dominant $n$-bounded highest
weight of sum $d$. -/
def dotAlgRingNBoundedEquivPiEnd [CharZero K] (hq : Transcendental ℚ (u : K))
    (m n d : ℕ) (hK : d ≤ m * n) :
    DotAlgRing K u (nBoundedSumFinset m n d) ≃ₐ[K]
      ∀ μ : (nBoundedSumFinset m n d).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val) :=
  AlgEquiv.ofBijective
    (dotAlgIrredPiRep u fun _ hμ ↦ dominatedFinset_subset_nBoundedSumFinset hK hμ)
    (bijective_dotAlgIrredPiRep hq (isDominant_maxWeight m n d)
      (nBoundedSumFinset_eq_dominatedFinset hK) _)

/-- Each component of `dotAlgRingNBoundedEquivPiEnd` is the corresponding irreducible
representation `dotAlgIrredRep`. -/
@[simp] theorem dotAlgRingNBoundedEquivPiEnd_apply [CharZero K] (hq : Transcendental ℚ (u : K))
    (m n d : ℕ) (hK : d ≤ m * n) (a : DotAlgRing K u (nBoundedSumFinset m n d))
    (μ : (nBoundedSumFinset m n d).filter IsDominant) :
    dotAlgRingNBoundedEquivPiEnd hq m n d hK a μ =
      dotAlgIrredRep u (dominatedFinset_subset_nBoundedSumFinset hK μ.property) a := by
  rfl

/-- A weight is dominated by `lam` exactly when it is dominated by `lam` and has the same sum. -/
theorem mem_dominatedFinset_iff_and_weightSum (lam ν : GlWeight m) :
    ν ∈ dominatedFinset lam ↔ Dominates lam ν ∧ weightSum ν = weightSum lam := by
  rw [mem_dominatedFinset]
  exact ⟨fun h ↦ ⟨h, weightSum_eq_of_dominates h⟩, fun h ↦ h.left⟩

/-- The action map of Lemma 4.4.2: the representation of the quotient
$\dot{U}_q(\mathfrak{gl}_m) / I_\lambda$ on the direct sum of the modules $V(\mu)$,
$\mu \le \lambda$ dominant. It is the action `dotAlgIrredPiRep` of the presented algebra,
transported along the presentation `dotAlgRingEquivDotAlgOfFinset`. -/
def dotAlgQuotPiRep (hq : IsGenericQuantumParameter (u : K)) (lam : GlWeight m) :
    DotAlgQuot K (u : K) lam →ₐ[K]
      ∀ μ : (dominatedFinset lam).filter IsDominant, Module.End K (dotAlgIrred K u μ.val) :=
  (dotAlgIrredPiRep u fun _ hμ ↦
      dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp hμ).left).comp
    (dotAlgRingEquivDotAlgOfFinset hq (Dominates lam) (dominatedFinset lam) (weightSum lam)
      (mem_dominatedFinset_iff_and_weightSum lam)).symm

/-- On the image of an element `a` of the presented algebra, `dotAlgQuotPiRep` is the
representation `dotAlgIrredRep` of `a` on each module `dotAlgIrred K u μ`. -/
theorem dotAlgQuotPiRep_apply (hq : IsGenericQuantumParameter (u : K)) (lam : GlWeight m)
    (a : DotAlgRing K u (dominatedFinset lam)) (μ : (dominatedFinset lam).filter IsDominant) :
    dotAlgQuotPiRep hq lam
        (dotAlgRingEquivDotAlgOfFinset hq (Dominates lam) (dominatedFinset lam) (weightSum lam)
          (mem_dominatedFinset_iff_and_weightSum lam) a) μ =
      dotAlgIrredRep u
        (dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp μ.property).left) a := by
  rw [dotAlgQuotPiRep, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    dotAlgIrredPiRep_apply]

/-- **Lemma 4.4.2** (`arXiv:1210.6437v4`, §4.4): for a dominant weight `lam`, a field `K` of
characteristic zero and a transcendental parameter `u`, the action map `dotAlgQuotPiRep` of
$\dot{U}_q(\mathfrak{gl}_m) / I_\lambda$ on $\bigoplus_{\mu \le \lambda} V(\mu)$ is an
isomorphism onto $\prod_{\mu \le \lambda} \operatorname{End}(V(\mu))$, the product over the
dominant weights `μ` dominated by `lam`. -/
def dotAlgQuotEquivPiEnd [CharZero K] (hq : Transcendental ℚ (u : K)) (lam : GlWeight m)
    (hdom : IsDominant lam) :
    DotAlgQuot K (u : K) lam ≃ₐ[K]
      ∀ μ : (dominatedFinset lam).filter IsDominant, Module.End K (dotAlgIrred K u μ.val) :=
  AlgEquiv.ofBijective (dotAlgQuotPiRep (isGenericQuantumParameter_of_transcendental hq) lam)
    ((bijective_dotAlgIrredPiRep hq hdom rfl fun _ hμ ↦
      dominatedFinset_subset_dominatedFinset (Finset.mem_filter.mp hμ).left).comp
        (AlgEquiv.bijective _))

/-- The isomorphism `dotAlgQuotEquivPiEnd` of Lemma 4.4.2 is the action map `dotAlgQuotPiRep`. -/
@[simp] theorem dotAlgQuotEquivPiEnd_apply [CharZero K] (hq : Transcendental ℚ (u : K))
    (lam : GlWeight m) (hdom : IsDominant lam) (x : DotAlgQuot K (u : K) lam) :
    dotAlgQuotEquivPiEnd hq lam hdom x =
      dotAlgQuotPiRep (isGenericQuantumParameter_of_transcendental hq) lam x := by
  rfl

/-- The action map of Lemma 4.4.2 for the degree `d` block of
$\dot{U}_q^n(\mathfrak{gl}_m)$, `d ≤ m * n`: its representation on the direct sum of the
modules $V(\mu)$ of dominant $n$-bounded highest weight of sum `d`. It is the action
`dotAlgIrredPiRep` of the presented algebra, transported along the presentation
`dotAlgRingEquivDotAlgOfFinset`. -/
def dotAlgTruncPiRep (hq : IsGenericQuantumParameter (u : K)) {n d : ℕ}
    (hK : d ≤ m * n) :
    DotAlgTrunc K (u : K) m n d →ₐ[K]
      ∀ μ : (nBoundedSumFinset m n d).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val) :=
  (dotAlgIrredPiRep u fun _ hμ ↦ dominatedFinset_subset_nBoundedSumFinset hK hμ).comp
    (dotAlgRingEquivDotAlgOfFinset hq (IsNBounded n) (nBoundedSumFinset m n d) (d : ℤ)
      fun _ ↦ mem_nBoundedSumFinset).symm

/-- On the image of an element `a` of the presented algebra, `dotAlgTruncPiRep` is the
representation `dotAlgIrredRep` of `a` on each module `dotAlgIrred K u μ`. -/
theorem dotAlgTruncPiRep_apply (hq : IsGenericQuantumParameter (u : K)) {n d : ℕ}
    (hK : d ≤ m * n) (a : DotAlgRing K u (nBoundedSumFinset m n d))
    (μ : (nBoundedSumFinset m n d).filter IsDominant) :
    dotAlgTruncPiRep hq hK
        (dotAlgRingEquivDotAlgOfFinset hq (IsNBounded n) (nBoundedSumFinset m n d)
          (d : ℤ) (fun _ ↦ mem_nBoundedSumFinset) a) μ =
      dotAlgIrredRep u (dominatedFinset_subset_nBoundedSumFinset hK μ.property) a := by
  rw [dotAlgTruncPiRep, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    dotAlgIrredPiRep_apply]

/-- **Lemma 4.4.2** for the degree `d` block of $\dot{U}_q^n(\mathfrak{gl}_m)$
(`arXiv:1210.6437v4`, §4.4): for `d ≤ m * n`, a field `K` of characteristic zero and a
transcendental parameter `u`, the action map `dotAlgTruncPiRep` is an isomorphism onto the
product of the endomorphism algebras of the modules $V(\mu)$ of dominant $n$-bounded highest
weight of sum `d`. -/
def dotAlgTruncEquivPiEnd [CharZero K] (hq : Transcendental ℚ (u : K)) {n d : ℕ}
    (hK : d ≤ m * n) :
    DotAlgTrunc K (u : K) m n d ≃ₐ[K]
      ∀ μ : (nBoundedSumFinset m n d).filter IsDominant,
        Module.End K (dotAlgIrred K u μ.val) :=
  AlgEquiv.ofBijective (dotAlgTruncPiRep (isGenericQuantumParameter_of_transcendental hq) hK)
    ((bijective_dotAlgIrredPiRep hq (isDominant_maxWeight m n d)
      (nBoundedSumFinset_eq_dominatedFinset hK) fun _ hμ ↦
        dominatedFinset_subset_nBoundedSumFinset hK hμ).comp (AlgEquiv.bijective _))

/-- The isomorphism `dotAlgTruncEquivPiEnd` of Lemma 4.4.2 is the action map
`dotAlgTruncPiRep`. -/
@[simp] theorem dotAlgTruncEquivPiEnd_apply [CharZero K] (hq : Transcendental ℚ (u : K))
    {n d : ℕ} (hK : d ≤ m * n) (x : DotAlgTrunc K (u : K) m n d) :
    dotAlgTruncEquivPiEnd hq hK x =
      dotAlgTruncPiRep (isGenericQuantumParameter_of_transcendental hq) hK x := by
  rfl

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
      dotAlgIrred K u μ.val)
  exact (dotAlgRingDominatedEquivPiEnd hq lam hdom).toRingEquiv.symm.isSemisimpleRing

/-- `DotAlgQuot K (u : K) lam` is semisimple for every dominant `lam` (Lemma 4.4.2). -/
theorem isSemisimpleRing_dotAlgQuot {K : Type u} [Field K] [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {m : ℕ} (lam : GlWeight m) (hdom : IsDominant lam) :
    IsSemisimpleRing (DotAlgQuot K q lam) := by
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = q := ⟨.mk0 q hq.ne_zero, rfl⟩
  have _ := isSemisimpleRing_pi_end K
    (fun μ : (dominatedFinset lam).filter IsDominant ↦
      dotAlgIrred K u μ.val)
  exact (dotAlgQuotEquivPiEnd hq lam hdom).toRingEquiv.symm.isSemisimpleRing

/-- `DotAlgTrunc K (u : K) m n d` is semisimple for `d ≤ m * n` (Lemma 4.4.2). -/
theorem isSemisimpleRing_dotAlgTrunc {K : Type u} [Field K] [CharZero K] {q : K}
    (hq : Transcendental ℚ q) {m n d : ℕ} (hK : d ≤ m * n) :
    IsSemisimpleRing (DotAlgTrunc K q m n d) := by
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = q := ⟨.mk0 q hq.ne_zero, rfl⟩
  have _ := isSemisimpleRing_pi_end K
    (fun μ : (nBoundedSumFinset m n d).filter IsDominant ↦
      dotAlgIrred K u μ.val)
  exact (dotAlgTruncEquivPiEnd hq hK).toRingEquiv.symm.isSemisimpleRing

end DotyTheorem

end Papers.arxiv_1210_6437
