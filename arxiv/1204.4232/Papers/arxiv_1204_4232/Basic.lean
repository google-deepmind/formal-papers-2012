module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Cao, Geng Tian, Bingzhe Hou, "Schauder
   Bases and Operator Theory III: Schauder Spectrums", arXiv:1204.4232v1,
   https://arxiv.org/abs/1204.4232. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Data.Nat.Nth
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Core Definitions: Schauder Operators, Schauder Spectrum, Orbits, and Unitary Spreads

This module introduces the foundational operator-theoretic notions from Sections 1, 2, and 3 of
Cao, Tian, and Hou (*Schauder Bases and Operator Theory III: Schauder Spectrums*,
`arXiv:1204.4232v1`): Schauder operators, the Schauder spectrum and resolvent set, general linear
and unitary orbits `O_{gl}(T)` and `O_u(T)`, equivalence of Schauder operators, Gowers--Maurey
spread operators `S_{A,B}`, permutation unitary operators `U_σ`, unitary spreads, and the unitary
polar decomposition for injective operators with dense range.

## Main declarations

- `Papers.arxiv_1204_4232.HasUniqueSchauderExpansion`,
  `Papers.arxiv_1204_4232.IsSchauderOperator`: Schauder operators via `HilbertBasis` and
  `SchauderBasis`.
- `Papers.arxiv_1204_4232.schauderSpectrum`,
  `Papers.arxiv_1204_4232.schauderResolventSet`: the Schauder spectrum `σ_S(T)` and resolvent
  set `ρ_S(T)`.
- `Papers.arxiv_1204_4232.glOrbit`, `Papers.arxiv_1204_4232.unitaryOrbit`,
  `Papers.arxiv_1204_4232.IsEquivalentSchauderOp`: orbits `O_{gl}(T)`, `O_u(T)` and operator
  equivalence.
- `Papers.arxiv_1204_4232.polarFactor_mem_unitary_of_injective_denseRange`,
  `Papers.arxiv_1204_4232.unitaryOrbit_eq_unitaryOrbit_modulus`: unitary polar factor and
  equality of unitary orbits `O_u(T) = O_u(|T|)`.
- `Papers.arxiv_1204_4232.spreadCLM`, `Papers.arxiv_1204_4232.permEquiv`,
  `Papers.arxiv_1204_4232.permOp`, `Papers.arxiv_1204_4232.IsUnitarySpread`,
  `Papers.arxiv_1204_4232.IsFiniteUnitarySpread`: Gowers--Maurey spreads and unitary spreads.

## Source correspondence

- `main.tex` (Section 1, lines 77--132; Section 2, lines 160--165;
  Section 3.1, lines 266--296; Section 3.2, lines 387--416).

-/

namespace Papers.arxiv_1204_4232

open Filter Function Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section SchauderOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A sequence `f : ℕ → H` has unique norm-convergent series expansions if every `x : H` admits a
unique coefficient sequence `c : ℕ → ℂ` with `∑ k ∈ Finset.range n, c k • f k → x`. -/
def HasUniqueSchauderExpansion (f : ℕ → H) : Prop :=
  ∀ x : H, ∃! c : ℕ → ℂ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • f k) atTop (𝓝 x)

lemma hasUniqueSchauderExpansion_def (f : ℕ → H) :
    HasUniqueSchauderExpansion f ↔
      ∀ x : H, ∃! c : ℕ → ℂ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • f k) atTop (𝓝 x) :=
  Iff.rfl

@[simp, grind =]
lemma hasUniqueSchauderExpansion_iff (f : ℕ → H) :
    HasUniqueSchauderExpansion f ↔
      ∀ x : H, ∃! c : ℕ → ℂ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • f k) atTop (𝓝 x) :=
  Iff.rfl

/-- Every `SchauderBasis ℂ H` has unique norm-convergent series expansions. -/
theorem hasUniqueSchauderExpansion_of_schauderBasis (b : SchauderBasis ℂ H) :
    HasUniqueSchauderExpansion (b : ℕ → H) := by
  intro x
  refine ⟨fun k ↦ b.coord k x, ?_, fun c hc ↦ ?_⟩
  · simpa [b.proj_apply] using b.tendsto_proj x
  · ext k
    have h1 : Tendsto (fun n ↦ b.coord k (∑ j ∈ Finset.range n, c j • b j)) atTop
        (𝓝 (b.coord k x)) :=
      (b.coord k).continuous.continuousAt.tendsto.comp hc
    have h2 : ∀ᶠ n in atTop, b.coord k (∑ j ∈ Finset.range n, c j • b j) = c k := by
      refine Filter.eventually_atTop.mpr ⟨k + 1, fun n hn ↦ ?_⟩
      rw [map_sum]
      have hk : k ∈ Finset.range n := Finset.mem_range.mpr hn
      rw [Finset.sum_eq_single k]
      · simp only [map_smul, smul_eq_mul]
        have ho := b.ortho k k
        simp only [Pi.single_eq_same] at ho
        rw [ho, mul_one]
      · intro j _ hjk
        simp only [map_smul, smul_eq_mul]
        have ho := b.ortho k j
        simp only [Pi.single_apply, ite_eq_right (Ne.symm hjk)] at ho
        rw [ho, mul_zero]
      · intro hnot; exact absurd hk hnot
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm)) h1

/-- If `e : HilbertBasis ℕ ℂ H` and `T ∘ e` has unique norm-convergent series expansions, then `T`
is injective and has dense range. -/
theorem injective_and_denseRange_of_hasUniqueSchauderExpansion
    {T : H →L[ℂ] H} {e : HilbertBasis ℕ ℂ H}
    (h : HasUniqueSchauderExpansion (fun n ↦ T (e n))) :
    Function.Injective T ∧ DenseRange T := by
  refine ⟨?_, ?_⟩
  · suffices h0 : ∀ z : H, T z = 0 → z = 0 by
      intro x y hxy
      rw [← sub_eq_zero]
      exact h0 (x - y) (by rw [map_sub, hxy, sub_self])
    intro z hz
    have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, e.repr z k • e k) atTop (𝓝 z) :=
      (e.hasSum_repr z).tendsto_sum_nat
    have hTsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, e.repr z k • T (e k)) atTop (𝓝 0) := by
      have hcont := T.continuous.continuousAt.tendsto.comp hsum
      simp only [Function.comp_def, map_sum, map_smul, hz] at hcont
      exact hcont
    have hzero : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (0 : ℂ) • T (e k)) atTop (𝓝 0) := by
      simp
    have hceq : (fun k ↦ e.repr z k) = 0 := (h 0).unique hTsum hzero
    apply e.repr.injective
    ext k
    simp [congrFun hceq k]
  · rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨c, hc, -⟩ := h x
    rw [Metric.tendsto_atTop] at hc
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨T (∑ k ∈ Finset.range N, c k • e k), ⟨_, rfl⟩, ?_⟩
    have hT : T (∑ k ∈ Finset.range N, c k • e k) = ∑ k ∈ Finset.range N, c k • T (e k) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ map_smul T (c k) (e k)
    rw [hT, dist_comm]
    exact hN N le_rfl

/-- A bounded operator `T : H →L[ℂ] H` is a *Schauder operator* if there exists an orthonormal
basis `e : HilbertBasis ℕ ℂ H` whose image sequence `fun n ↦ T (e n)` forms a Schauder basis of
`H`. -/
def IsSchauderOperator (T : H →L[ℂ] H) : Prop :=
  ∃ (e : HilbertBasis ℕ ℂ H) (b : SchauderBasis ℂ H), ∀ n : ℕ, b n = T (e n)

lemma isSchauderOperator_def (T : H →L[ℂ] H) :
    IsSchauderOperator T ↔
      ∃ (e : HilbertBasis ℕ ℂ H) (b : SchauderBasis ℂ H), ∀ n : ℕ, b n = T (e n) :=
  Iff.rfl

@[simp, grind =]
lemma isSchauderOperator_iff (T : H →L[ℂ] H) :
    IsSchauderOperator T ↔
      ∃ (e : HilbertBasis ℕ ℂ H) (b : SchauderBasis ℂ H), ∀ n : ℕ, b n = T (e n) :=
  Iff.rfl

/-- Every Schauder operator is injective and has dense range. -/
theorem IsSchauderOperator.injective_and_denseRange {T : H →L[ℂ] H}
    (hT : IsSchauderOperator T) : Function.Injective T ∧ DenseRange T := by
  obtain ⟨e, b, hb⟩ := hT
  refine injective_and_denseRange_of_hasUniqueSchauderExpansion (e := e) ?_
  simpa only [← hb] using hasUniqueSchauderExpansion_of_schauderBasis b

/-- Every Schauder operator is injective. -/
theorem IsSchauderOperator.injective {T : H →L[ℂ] H}
    (hT : IsSchauderOperator T) : Function.Injective T :=
  hT.injective_and_denseRange.1

/-- Every Schauder operator has dense range. -/
theorem IsSchauderOperator.denseRange {T : H →L[ℂ] H}
    (hT : IsSchauderOperator T) : DenseRange T :=
  hT.injective_and_denseRange.2

/-- Left-composing a Schauder operator with an invertible bounded linear map yields a Schauder
operator. -/
theorem IsSchauderOperator.comp_of_isUnit {T X : H →L[ℂ] H} (hT : IsSchauderOperator T)
    (hX : IsUnit X) : IsSchauderOperator (X ∘L T) := by
  obtain ⟨e, b, hb⟩ := hT
  obtain ⟨u, rfl⟩ := hX
  let uCLE : H ≃L[ℂ] H :=
    { toLinearMap := (u : H →L[ℂ] H).toLinearMap
      invFun := (↑u⁻¹ : H →L[ℂ] H)
      left_inv := fun x ↦ by
        change ((u⁻¹ : (H →L[ℂ] H)ˣ) * u : H →L[ℂ] H) x = x
        simp
      right_inv := fun x ↦ by
        change ((u : (H →L[ℂ] H)ˣ) * u⁻¹ : H →L[ℂ] H) x = x
        simp
      continuous_toFun := (u : H →L[ℂ] H).continuous
      continuous_invFun := (↑u⁻¹ : H →L[ℂ] H).continuous }
  let b' : SchauderBasis ℂ H :=
    { basis := fun n ↦ uCLE (b n)
      coord := fun n ↦ (b.coord n).comp uCLE.symm.toContinuousLinearMap
      ortho := fun i j ↦ by simp [b.ortho]
      expansion := fun x ↦ by
        have hx := (uCLE : H →L[ℂ] H).hasSum (b.expansion (uCLE.symm x))
        simpa [ContinuousLinearMap.comp_apply, map_smul, uCLE.apply_symm_apply] using hx }
  refine ⟨e, b', fun n ↦ ?_⟩
  change uCLE (b n) = (u : H →L[ℂ] H) (T (e n))
  rw [hb]
  rfl

/-- Left-composition by an invertible operator preserves the Schauder operator property. -/
theorem isSchauderOperator_comp_iff_of_isUnit {T X : H →L[ℂ] H} (hX : IsUnit X) :
    IsSchauderOperator (X ∘L T) ↔ IsSchauderOperator T := by
  refine ⟨fun hXT ↦ ?_, fun hT ↦ hT.comp_of_isUnit hX⟩
  obtain ⟨u, rfl⟩ := hX
  have hinv : IsUnit (↑u⁻¹ : H →L[ℂ] H) := Units.isUnit u⁻¹
  have heq : T = (↑u⁻¹ : H →L[ℂ] H) ∘L ((u : H →L[ℂ] H) ∘L T) := by
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change T x = ((u⁻¹ : (H →L[ℂ] H)ˣ) * u : H →L[ℂ] H) (T x)
    simp
  rw [heq]
  exact hXT.comp_of_isUnit hinv

/-- Every invertible operator on a Hilbert space admitting an `ℕ`-indexed orthonormal basis is a
Schauder operator. -/
theorem isSchauderOperator_of_isUnit (hont : Nonempty (HilbertBasis ℕ ℂ H)) {X : H →L[ℂ] H}
    (hX : IsUnit X) : IsSchauderOperator X := by
  obtain ⟨e⟩ := hont
  have hid : IsSchauderOperator (ContinuousLinearMap.id ℂ H) :=
    ⟨e, e.toSchauderBasis, fun n ↦ rfl⟩
  simpa only [ContinuousLinearMap.comp_id] using hid.comp_of_isUnit hX

end SchauderOperator

section SpectrumAndOrbits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The *Schauder spectrum* `σ_S(T)` of `T : H →L[ℂ] H` is the set of complex numbers `λ` for
which `λ • 1 - T` is not a Schauder operator. -/
def schauderSpectrum (T : H →L[ℂ] H) : Set ℂ :=
  {μ : ℂ | ¬ IsSchauderOperator (μ • (1 : H →L[ℂ] H) - T)}

lemma schauderSpectrum_def (T : H →L[ℂ] H) :
    schauderSpectrum T = {μ : ℂ | ¬ IsSchauderOperator (μ • (1 : H →L[ℂ] H) - T)} := by rfl

@[simp, grind =]
lemma mem_schauderSpectrum_iff {T : H →L[ℂ] H} {μ : ℂ} :
    μ ∈ schauderSpectrum T ↔ ¬ IsSchauderOperator (μ • (1 : H →L[ℂ] H) - T) :=
  Iff.rfl

/-- The *Schauder resolvent set* `ρ_S(T) = ℂ \ σ_S(T)`. -/
def schauderResolventSet (T : H →L[ℂ] H) : Set ℂ :=
  (schauderSpectrum T)ᶜ

lemma schauderResolventSet_def (T : H →L[ℂ] H) :
    schauderResolventSet T = (schauderSpectrum T)ᶜ := by rfl

@[simp, grind =]
lemma mem_schauderResolventSet_iff {T : H →L[ℂ] H} {μ : ℂ} :
    μ ∈ schauderResolventSet T ↔ IsSchauderOperator (μ • (1 : H →L[ℂ] H) - T) := by
  simp [schauderResolventSet, schauderSpectrum]

/-- When `H` admits an `ℕ`-indexed orthonormal basis, the Schauder spectrum is contained in the
ordinary spectrum: `σ_S(T) ⊆ σ(T)`. -/
theorem schauderSpectrum_subset_spectrum (hont : Nonempty (HilbertBasis ℕ ℂ H)) (T : H →L[ℂ] H) :
    schauderSpectrum T ⊆ spectrum ℂ T := by
  intro μ hμ hres
  rw [spectrum.mem_resolventSet_iff] at hres
  have hunit : IsUnit (μ • (1 : H →L[ℂ] H) - T) := by
    simpa [Algebra.algebraMap_eq_smul_one] using hres
  exact hμ (isSchauderOperator_of_isUnit hont hunit)

/-- The `GL(H)`-orbit `O_{gl}(T) = {X ∘L T | X invertible}`. -/
def glOrbit (T : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  {S : H →L[ℂ] H | ∃ X : H →L[ℂ] H, IsUnit X ∧ S = X ∘L T}

lemma glOrbit_def (T : H →L[ℂ] H) :
    glOrbit T = {S : H →L[ℂ] H | ∃ X : H →L[ℂ] H, IsUnit X ∧ S = X ∘L T} := by rfl

@[simp, grind =]
lemma mem_glOrbit_iff {T S : H →L[ℂ] H} :
    S ∈ glOrbit T ↔ ∃ X : H →L[ℂ] H, IsUnit X ∧ S = X ∘L T :=
  Iff.rfl

/-- Every operator belongs to its own `GL(H)`-orbit. -/
theorem self_mem_glOrbit (T : H →L[ℂ] H) : T ∈ glOrbit T :=
  ⟨1, isUnit_one, by simp [ContinuousLinearMap.one_def]⟩

/-- The unitary orbit `O_u(T) = {U ∘L T | U ∈ unitary (H →L[ℂ] H)}`. -/
def unitaryOrbit [CompleteSpace H] (T : H →L[ℂ] H) : Set (H →L[ℂ] H) :=
  {S : H →L[ℂ] H | ∃ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) ∧ S = U ∘L T}

lemma unitaryOrbit_def [CompleteSpace H] (T : H →L[ℂ] H) :
    unitaryOrbit T =
      {S : H →L[ℂ] H | ∃ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) ∧ S = U ∘L T} := by rfl

@[simp, grind =]
lemma mem_unitaryOrbit_iff [CompleteSpace H] {T S : H →L[ℂ] H} :
    S ∈ unitaryOrbit T ↔ ∃ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) ∧ S = U ∘L T :=
  Iff.rfl

/-- Every operator belongs to its own unitary orbit. -/
theorem self_mem_unitaryOrbit [CompleteSpace H] (T : H →L[ℂ] H) : T ∈ unitaryOrbit T :=
  ⟨1, (unitary (H →L[ℂ] H)).one_mem, by simp [ContinuousLinearMap.one_def]⟩

/-- The unitary orbit of `T` is contained in its `GL(H)`-orbit. -/
theorem unitaryOrbit_subset_glOrbit [CompleteSpace H] (T : H →L[ℂ] H) :
    unitaryOrbit T ⊆ glOrbit T := by
  rintro S ⟨U, hU, rfl⟩
  exact ⟨U, Unitary.isUnit_coe (U := ⟨U, hU⟩), rfl⟩

/-- Two Schauder operators `T₁` and `T₂` are equivalent (`T₁ ~ T₂`) when `T₂ ∈ O_{gl}(T₁)`. -/
def IsEquivalentSchauderOp (T₁ T₂ : H →L[ℂ] H) : Prop :=
  IsSchauderOperator T₁ ∧ IsSchauderOperator T₂ ∧ T₂ ∈ glOrbit T₁

lemma isEquivalentSchauderOp_def (T₁ T₂ : H →L[ℂ] H) :
    IsEquivalentSchauderOp T₁ T₂ ↔
      IsSchauderOperator T₁ ∧ IsSchauderOperator T₂ ∧ T₂ ∈ glOrbit T₁ :=
  Iff.rfl

@[simp, grind =]
lemma isEquivalentSchauderOp_iff (T₁ T₂ : H →L[ℂ] H) :
    IsEquivalentSchauderOp T₁ T₂ ↔
      IsSchauderOperator T₁ ∧ IsSchauderOperator T₂ ∧ T₂ ∈ glOrbit T₁ :=
  Iff.rfl

end SpectrumAndOrbits

section PolarUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T : H →L[ℂ] H` is injective and has dense range, then the partial isometry `T.polarFactor`
in its polar decomposition `T = T.polarFactor ∘L T.modulus` is unitary. -/
theorem polarFactor_mem_unitary_of_injective_denseRange {T : H →L[ℂ] H}
    (hinj : Function.Injective T) (hdense : DenseRange T) :
    T.polarFactor ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff]
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrange : T.range.topologicalClosure = ⊤ := by
    apply SetLike.ext'
    simpa [Submodule.topologicalClosure_coe, LinearMap.coe_range] using hdense.closure_eq
  refine ⟨?_, ?_⟩
  · change T.polarFactor† ∘L T.polarFactor = 1
    rw [T.adjoint_polarFactor_comp_polarFactor]
    ext x
    change (T.kerᗮ.starProjection x) = x
    rw [Submodule.starProjection_eq_self_iff, hker, Submodule.bot_orthogonal_eq_top]
    trivial
  · change T.polarFactor ∘L T.polarFactor† = 1
    rw [T.polarFactor_comp_adjoint_polarFactor]
    ext x
    change (T.range.topologicalClosure.starProjection x) = x
    rw [Submodule.starProjection_eq_self_iff, hrange]
    trivial

/-- If `T : H →L[ℂ] H` is injective, then `T.modulus` is injective. -/
theorem injective_modulus_of_injective {T : H →L[ℂ] H} (hinj : Function.Injective T) :
    Function.Injective T.modulus := by
  have hker : T.modulus.ker = ⊥ := by
    rw [T.ker_modulus, LinearMap.ker_eq_bot.mpr hinj]
  exact LinearMap.ker_eq_bot.mp hker

/-- If `T : H →L[ℂ] H` is injective, then `T.modulus` has dense range (since `T.modulus` is
self-adjoint with trivial kernel). -/
theorem denseRange_modulus_of_injective {T : H →L[ℂ] H} (hinj : Function.Injective T) :
    DenseRange T.modulus := by
  have hclo : T.modulus.range.topologicalClosure = ⊤ := by
    rw [T.topologicalClosure_range_modulus, LinearMap.ker_eq_bot.mpr hinj,
      Submodule.bot_orthogonal_eq_top]
  have h1 : (T.modulus.range.topologicalClosure : Set H) = Set.univ := by
    rw [hclo, Submodule.top_coe]
  have hrange : (T.modulus.range : Set H) = Set.range T.modulus := rfl
  rw [DenseRange, dense_iff_closure_eq, ← hrange, ← Submodule.topologicalClosure_coe]
  exact h1

/-- If `T : H →L[ℂ] H` is injective with dense range and `T = T.polarFactor ∘L T.modulus` is its
polar decomposition, then `O_u(T) = O_u(T.modulus)`. -/
theorem unitaryOrbit_eq_unitaryOrbit_modulus {T : H →L[ℂ] H} (hinj : Function.Injective T)
    (hdense : DenseRange T) : unitaryOrbit T = unitaryOrbit T.modulus := by
  have hW : T.polarFactor ∈ unitary (H →L[ℂ] H) :=
    polarFactor_mem_unitary_of_injective_denseRange hinj hdense
  let W : unitary (H →L[ℂ] H) := ⟨T.polarFactor, hW⟩
  ext S
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U * (W : H →L[ℂ] H), (unitary (H →L[ℂ] H)).mul_mem hU hW, ?_⟩
    ext x
    change U (T x) = (U * T.polarFactor) (T.modulus x)
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      T.polarFactor_modulus_apply]
  · rintro ⟨V, hV, rfl⟩
    refine ⟨V * star (W : H →L[ℂ] H), (unitary (H →L[ℂ] H)).mul_mem hV (Unitary.star_mem hW), ?_⟩
    ext x
    change V (T.modulus x) = (V * T.polarFactor†) (T x)
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      T.adjoint_polarFactor_apply_apply]

end PolarUnitary

section SpreadsAndPermutations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma injOn_nth_count (A B : Set ℕ) [DecidablePred (· ∈ B)] (hA : A.Infinite) :
    B.InjOn (fun m ↦ Nat.nth (· ∈ A) (Nat.count (· ∈ B) m)) := by
  intro m₁ hm₁ m₂ hm₂ hgm
  have hnthA : StrictMono (Nat.nth (· ∈ A)) := Nat.nth_strictMono hA
  have hcnt : Nat.count (· ∈ B) m₁ = Nat.count (· ∈ B) m₂ := hnthA.injective hgm
  rw [← Nat.nth_count (p := (· ∈ B)) hm₁, ← Nat.nth_count (p := (· ∈ B)) hm₂, hcnt]

private noncomputable def lpSpreadAux (A B : Set ℕ) (hA : A.Infinite) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := by
  classical
  let g : ℕ → ℕ := fun m ↦ Nat.nth (· ∈ A) (Nat.count (· ∈ B) m)
  have hg_inj : B.InjOn g := injOn_nth_count A B hA
  let L : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦
        ⟨B.indicator (fun m ↦ x (g m)), (lp.memℓp x).indicator_comp hg_inj⟩
      map_add' := fun x y ↦ by
        ext m
        simp only [lp.coeFn_add, Pi.add_apply, Set.indicator]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext m
        simp only [lp.coeFn_smul, Pi.smul_apply, Set.indicator]
        split_ifs <;> simp }
  refine L.mkContinuous 1 fun x ↦ ?_
  rw [one_mul]
  exact lp.norm_le_of_forall_eq_indicator_comp hg_inj fun m ↦ rfl

private lemma lpSpreadAux_apply (A B : Set ℕ) (hA : A.Infinite)
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (m : ℕ) :
    lpSpreadAux A B hA x m =
      by classical exact if m ∈ B then x (Nat.nth (· ∈ A) (Nat.count (· ∈ B) m)) else 0 := by
  classical
  change B.indicator (fun m ↦ x (Nat.nth (· ∈ A) (Nat.count (· ∈ B) m))) m = _
  simp [Set.indicator]

private lemma norm_lpSpreadAux_le (A B : Set ℕ) (hA : A.Infinite) :
    ‖lpSpreadAux A B hA‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine lp.norm_le_of_forall_eq_indicator_comp (injOn_nth_count A B hA) fun m ↦ ?_
  rw [lpSpreadAux_apply]
  simp [Set.indicator]

/-- The Gowers--Maurey spread operator `S_{A,B}` relative to an `ℕ`-indexed Hilbert basis `e`:
when `A` and `B` are infinite subsets of `ℕ`, `S_{A,B}` sends `e (a_k)` to `e (b_k)` (for the
increasing enumerations `a_k = Nat.nth (· ∈ A) k` and `b_k = Nat.nth (· ∈ B) k`) and sends `e n`
to `0` for `n ∉ A`. If either `A` or `B` is finite, it defaults to `0`. -/
noncomputable def spreadCLM (e : HilbertBasis ℕ ℂ H) (A B : Set ℕ) : H →L[ℂ] H := by
  classical
  exact if h : A.Infinite ∧ B.Infinite then
    e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((lpSpreadAux A B h.1).comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  else 0

lemma spreadCLM_of_not_infinite (e : HilbertBasis ℕ ℂ H) {A B : Set ℕ}
    (h : ¬ (A.Infinite ∧ B.Infinite)) : spreadCLM e A B = 0 := by
  classical
  simp [spreadCLM, h]

/-- Every spread operator `spreadCLM e A B` is a contraction (`‖spreadCLM e A B‖ ≤ 1`). -/
theorem norm_spreadCLM_le (e : HilbertBasis ℕ ℂ H) (A B : Set ℕ) : ‖spreadCLM e A B‖ ≤ 1 := by
  classical
  by_cases h : A.Infinite ∧ B.Infinite
  · rw [spreadCLM, dite_eq_left h]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ‖e.repr.symm (lpSpreadAux A B h.1 (e.repr x))‖ ≤ ‖x‖
    rw [e.repr.symm.norm_map]
    calc ‖lpSpreadAux A B h.1 (e.repr x)‖
        ≤ ‖lpSpreadAux A B h.1‖ * ‖e.repr x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖e.repr x‖ := mul_le_mul_of_nonneg_right
          (norm_lpSpreadAux_le A B h.1) (norm_nonneg _)
      _ = ‖x‖ := by rw [one_mul, e.repr.norm_map]
  · rw [spreadCLM_of_not_infinite e h]; simp

@[simp]
theorem spreadCLM_apply_nth (e : HilbertBasis ℕ ℂ H) {A B : Set ℕ} (hA : A.Infinite)
    (hB : B.Infinite) (k : ℕ) :
    spreadCLM e A B (e (Nat.nth (· ∈ A) k)) = e (Nat.nth (· ∈ B) k) := by
  classical
  have h : A.Infinite ∧ B.Infinite := ⟨hA, hB⟩
  rw [spreadCLM, dite_eq_left h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change e.repr.symm (lpSpreadAux A B hA (e.repr (e (Nat.nth (· ∈ A) k)))) =
    e (Nat.nth (· ∈ B) k)
  apply e.repr.injective
  rw [e.repr.apply_symm_apply, e.repr_self, e.repr_self]
  ext m
  rw [lpSpreadAux_apply, lp.single_apply, lp.single_apply]
  by_cases hm : m ∈ B
  · rw [ite_eq_left hm]
    have hleft : Nat.nth (· ∈ A) k = Nat.nth (· ∈ A) (Nat.count (· ∈ B) m) ↔
        m = Nat.nth (· ∈ B) k := by
      constructor
      · intro heq
        have hcnt := (Nat.nth_strictMono hA).injective heq
        rw [← Nat.nth_count (p := (· ∈ B)) hm, ← hcnt]
      · rintro rfl
        have hcB : Nat.count (· ∈ B) (Nat.nth (· ∈ B) k) = k := Nat.count_nth_of_infinite hB k
        rw [hcB]
    by_cases heqm : m = Nat.nth (· ∈ B) k
    · have heqA : Nat.nth (· ∈ A) k = Nat.nth (· ∈ A) (Nat.count (· ∈ B) m) := hleft.mpr heqm
      simp [heqm, heqA]
    · have hneA : Nat.nth (· ∈ A) k ≠ Nat.nth (· ∈ A) (Nat.count (· ∈ B) m) :=
        fun hcontra ↦ heqm (hleft.mp hcontra)
      simp [heqm, hneA]
  · have hneB : m ≠ Nat.nth (· ∈ B) k := by
      rintro rfl
      exact hm (Nat.nth_mem_of_infinite hB k)
    simp [hm, hneB]

@[simp]
theorem spreadCLM_apply_notMem (e : HilbertBasis ℕ ℂ H) {A B : Set ℕ} (hA : A.Infinite)
    (hB : B.Infinite) {n : ℕ} (hn : n ∉ A) :
    spreadCLM e A B (e n) = 0 := by
  classical
  have h : A.Infinite ∧ B.Infinite := ⟨hA, hB⟩
  rw [spreadCLM, dite_eq_left h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change e.repr.symm (lpSpreadAux A B hA (e.repr (e n))) = 0
  apply e.repr.injective
  rw [e.repr.apply_symm_apply, e.repr_self, map_zero]
  ext m
  rw [lpSpreadAux_apply]
  simp only [lp.coeFn_zero, Pi.zero_apply]
  split_ifs with hm
  · rw [lp.single_apply]
    have hne : n ≠ Nat.nth (· ∈ A) (Nat.count (· ∈ B) m) := by
      intro heq
      exact hn (heq ▸ Nat.nth_mem_of_infinite hA _)
    simp [hne]
  · rfl

/-- Two bounded linear operators agreeing on a Hilbert basis are equal. -/
theorem clm_ext_hilbertBasis {ι : Type*} (e : HilbertBasis ι ℂ H) {T S : H →L[ℂ] H}
    (h : ∀ i : ι, T (e i) = S (e i)) : T = S := by
  ext x
  have hT : HasSum (fun i ↦ e.repr x i • T (e i)) (T x) := by
    simpa only [map_smul] using T.hasSum (e.hasSum_repr x)
  have hS : HasSum (fun i ↦ e.repr x i • S (e i)) (S x) := by
    simpa only [map_smul] using S.hasSum (e.hasSum_repr x)
  exact hT.unique (by simpa only [h] using hS)

section PermAndSpread

variable [CompleteSpace H]

/-- The linear isometry equivalence `U_σ : H ≃ₗᵢ[ℂ] H` induced by a bijection `σ : ι ≃ ι` on a
Hilbert basis `e : HilbertBasis ι ℂ H`, sending `e i` to `e (σ i)`. -/
noncomputable def permEquiv {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) : H ≃ₗᵢ[ℂ] H :=
  let e' : HilbertBasis ι ℂ H :=
    HilbertBasis.mk (e.orthonormal.comp σ σ.injective)
      (by rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]; exact e.dense_span.ge)
  e.repr.trans e'.repr.symm

@[simp]
theorem permEquiv_apply_basis {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) (i : ι) :
    permEquiv e σ (e i) = e (σ i) := by
  classical
  let e' : HilbertBasis ι ℂ H :=
    HilbertBasis.mk (e.orthonormal.comp σ σ.injective)
      (by rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]; exact e.dense_span.ge)
  change e'.repr.symm (e.repr (e i)) = e (σ i)
  rw [e.repr_self, e'.repr_symm_single]
  simp only [e', HilbertBasis.coe_mk, Function.comp_apply]

@[simp]
theorem permEquiv_symm_apply_basis {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) (i : ι) :
    (permEquiv e σ).symm (e i) = e (σ.symm i) := by
  apply (permEquiv e σ).injective
  rw [(permEquiv e σ).apply_symm_apply, permEquiv_apply_basis, σ.apply_symm_apply]

/-- The permutation unitary operator `U_σ : H →L[ℂ] H` sending `e i` to `e (σ i)`. -/
noncomputable def permOp {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) : H →L[ℂ] H :=
  (permEquiv e σ).toContinuousLinearEquiv.toContinuousLinearMap

lemma permOp_def {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) :
    permOp e σ = (permEquiv e σ).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

@[simp]
theorem permOp_apply_basis {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) (i : ι) :
    permOp e σ (e i) = e (σ i) :=
  permEquiv_apply_basis e σ i

/-- Every basis permutation operator `permOp e σ` is unitary. -/
theorem permOp_mem_unitary {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) :
    permOp e σ ∈ unitary (H →L[ℂ] H) := by
  have heq : permOp e σ = (Unitary.linearIsometryEquiv.symm (permEquiv e σ) : H →L[ℂ] H) := by
    ext x; rfl
  rw [heq]
  exact (Unitary.linearIsometryEquiv.symm (permEquiv e σ)).2

@[simp]
theorem permOp_adjoint_eq_symm {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) :
    (permOp e σ)† = permOp e σ.symm := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hsym : permOp e σ.symm =
      (permEquiv e σ).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine clm_ext_hilbertBasis e fun i ↦ ?_
    simp [permOp]
  calc ⟪permOp e σ.symm x, y⟫_ℂ
      = ⟪(permEquiv e σ).symm x, y⟫_ℂ := by rw [hsym]; rfl
    _ = ⟪permEquiv e σ ((permEquiv e σ).symm x), permEquiv e σ y⟫_ℂ :=
        ((permEquiv e σ).inner_map_map _ _).symm
    _ = ⟪x, permOp e σ y⟫_ℂ := by simp [permOp]

theorem permOp_adjoint_apply_basis {ι : Type*} (e : HilbertBasis ι ℂ H) (σ : ι ≃ ι) (i : ι) :
    ((permOp e σ)†) (e i) = e (σ.symm i) := by
  rw [permOp_adjoint_eq_symm, permOp_apply_basis]

/-- A unitary operator `U : H →L[ℂ] H` is a *unitary spread* if there exist an `ℕ`-indexed
Hilbert basis `e` and a sequence of spreads `spreadCLM e (A n) (B n)` whose series converges to `U`
in the strong operator topology. -/
def IsUnitarySpread (U : H →L[ℂ] H) : Prop :=
  U ∈ unitary (H →L[ℂ] H) ∧
    ∃ (e : HilbertBasis ℕ ℂ H) (A B : ℕ → Set ℕ),
      (∀ n : ℕ, (A n).Infinite ∧ (B n).Infinite) ∧
      ∀ x : H, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, spreadCLM e (A n) (B n) x) atTop (𝓝 (U x))

lemma isUnitarySpread_def (U : H →L[ℂ] H) :
    IsUnitarySpread U ↔
      U ∈ unitary (H →L[ℂ] H) ∧
        ∃ (e : HilbertBasis ℕ ℂ H) (A B : ℕ → Set ℕ),
          (∀ n : ℕ, (A n).Infinite ∧ (B n).Infinite) ∧
          ∀ x : H, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, spreadCLM e (A n) (B n) x) atTop
            (𝓝 (U x)) :=
  Iff.rfl

@[simp, grind =]
lemma isUnitarySpread_iff (U : H →L[ℂ] H) :
    IsUnitarySpread U ↔
      U ∈ unitary (H →L[ℂ] H) ∧
        ∃ (e : HilbertBasis ℕ ℂ H) (A B : ℕ → Set ℕ),
          (∀ n : ℕ, (A n).Infinite ∧ (B n).Infinite) ∧
          ∀ x : H, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, spreadCLM e (A n) (B n) x) atTop
            (𝓝 (U x)) :=
  Iff.rfl

/-- A unitary operator `U : H →L[ℂ] H` is a *finite unitary spread* if it can be written as a
finite linear combination of spreads relative to some `ℕ`-indexed Hilbert basis `e`. -/
def IsFiniteUnitarySpread (U : H →L[ℂ] H) : Prop :=
  U ∈ unitary (H →L[ℂ] H) ∧
    ∃ (e : HilbertBasis ℕ ℂ H) (k : ℕ) (c : Fin k → ℂ) (A B : Fin k → Set ℕ),
      (∀ i : Fin k, (A i).Infinite ∧ (B i).Infinite) ∧
      U = ∑ i : Fin k, c i • spreadCLM e (A i) (B i)

lemma isFiniteUnitarySpread_def (U : H →L[ℂ] H) :
    IsFiniteUnitarySpread U ↔
      U ∈ unitary (H →L[ℂ] H) ∧
        ∃ (e : HilbertBasis ℕ ℂ H) (k : ℕ) (c : Fin k → ℂ) (A B : Fin k → Set ℕ),
          (∀ i : Fin k, (A i).Infinite ∧ (B i).Infinite) ∧
          U = ∑ i : Fin k, c i • spreadCLM e (A i) (B i) :=
  Iff.rfl

@[simp, grind =]
lemma isFiniteUnitarySpread_iff (U : H →L[ℂ] H) :
    IsFiniteUnitarySpread U ↔
      U ∈ unitary (H →L[ℂ] H) ∧
        ∃ (e : HilbertBasis ℕ ℂ H) (k : ℕ) (c : Fin k → ℂ) (A B : Fin k → Set ℕ),
          (∀ i : Fin k, (A i).Infinite ∧ (B i).Infinite) ∧
          U = ∑ i : Fin k, c i • spreadCLM e (A i) (B i) :=
  Iff.rfl

end PermAndSpread

end SpreadsAndPermutations

end

end Papers.arxiv_1204_4232
