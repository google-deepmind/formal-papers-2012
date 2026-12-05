module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Anderson Pinheiro, Marcelo Firer,
   "Classification of poset-block spaces admitting MacWilliams-type identity", arXiv:1202.6409
   (v1), https://arxiv.org/abs/1202.6409, DOI: https://doi.org/10.1109/TIT.2012.2210192.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Papers.arxiv_1202_6409.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Sufficient Condition for Poset-Block MacWilliams-Type Identities

Formalization of Section 2.2 (sufficiency direction) of Pinheiro and Firer (2012),
*Classification of poset-block spaces admitting MacWilliams-type identity* (`arXiv:1202.6409v1`):

1. **Additive characters and discrete Poisson summation**: unit-norm complex additive characters
   on finite fields (`IsUnitNormAddChar`, `exists_nontrivial_unitNormAddChar`), orthogonality
   relations (`lemma23_dotProduct`, `lemma24_code`), `hadamardTransform`, and
   `discretePoissonSummation`.
2. **Hadamard transform of the dual weight factor**: `dualWeightFactor`,
   `sum_dual_dualWeightFactor`, `levelZeroPrefixSet`, `levelPrefixSum`, and
   `hadamardTransform_dualWeightFactor`.
3. **Sufficiency lemmas**: exact formula for `levelPrefixSum` under hierarchical posets and equal
   level block dimensions (`levelPrefixSum_eq`), MacWilliams rational/polynomial transforms
   (`qTransformRatio`, `macWilliamsCoeffA`, `macWilliamsCoeffC`), and the main leveled identity
   (`sum_hadamardTransform_dualWeightFactor`, `sum_coeffC_mul_card_subcodeLevel`,
   `sum_term_mul_card_subcodeLevel`).
4. **Main sufficiency theorem**: `leveledWeightEnumerator_euclideanDual_eq` and `sufficient_cond`,
   proving `AdmitsMacWilliamsIdentity F P π` whenever `IsHierarchical P` and
   `EqualLevelDims P π`.

## Source correspondence

* `bare_jrnl.tex`, Section 2.2 (`L350-585`): Lemmas 4–10, Eqs. (6)–(17), and Theorem 2.
-/

public section

namespace Papers.arxiv_1202_6409

open Finset Order PosetBlock

/-! ### 1. Additive Characters and Discrete Poisson Summation -/

section CharactersAndPoisson

/-- An additive character on `F` with complex values has unit norm if `‖χ a‖ = 1` for every
`a : F`. -/
def IsUnitNormAddChar {F : Type*} [Field F] (χ : AddChar F ℂ) : Prop :=
  ∀ a : F, ‖χ a‖ = 1

@[simp]
theorem isUnitNormAddChar_def {F : Type*} [Field F] (χ : AddChar F ℂ) :
    IsUnitNormAddChar χ ↔ ∀ a : F, ‖χ a‖ = 1 := by rfl

/-- Every complex-valued additive character of a finite field has unit norm. -/
theorem isUnitNormAddChar_of_finite {F : Type*} [Field F] [Finite F] (χ : AddChar F ℂ) :
    IsUnitNormAddChar χ := by
  rw [isUnitNormAddChar_def]
  intro a
  have hp : ringChar F ≠ 0 := CharP.ringChar_ne_zero_of_finite F
  refine Complex.norm_eq_one_of_pow_eq_one ?_ hp
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
    AddChar.map_zero_eq_one]

/-- A complex-valued additive character on a field is nontrivial iff it is primitive. -/
theorem addChar_ne_one_iff_isPrimitive {F : Type*} [Field F] (χ : AddChar F ℂ) :
    χ ≠ 1 ↔ χ.IsPrimitive := by
  refine ⟨AddChar.IsPrimitive.of_ne_one, fun h h1 ↦ ?_⟩
  have hmul : AddChar.mulShift χ (1 : F) = 1 := by
    ext x
    simp [h1]
  exact h one_ne_zero hmul

/-- Every finite field admits a nontrivial unit-norm complex additive character. -/
theorem exists_nontrivial_unitNormAddChar (F : Type*) [Field F] [Finite F] :
    ∃ χ : AddChar F ℂ, IsUnitNormAddChar χ ∧ χ ≠ 1 := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero p := ⟨hp.1.ne_zero⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.1.ne_zero
  let ψ : AddChar (ZMod p) ℂ := AddChar.zmodChar p hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root p hζ
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  let χ : AddChar F ℂ := ψ.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  refine ⟨χ, isUnitNormAddChar_of_finite χ, ?_⟩
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at hb
  refine AddChar.ne_one_iff.mpr ⟨b, fun h1 ↦ ?_⟩
  exact hb ((hψ.zmod_char_eq_one_iff p (Algebra.trace (ZMod p) F b)).mp h1)

/-- Orthogonality of a nontrivial additive character on `Fin d → F`. -/
theorem lemma23_dotProduct {F : Type*} [Field F] [Fintype F] [DecidableEq F] {χ : AddChar F ℂ}
    (hχ : χ ≠ 1) {d : ℕ} (α : Fin d → F) :
    ∑ β : Fin d → F, χ (α ⬝ᵥ β) = if α = 0 then (Nat.card F : ℂ) ^ d else 0 := by
  have hprim : χ.IsPrimitive := (addChar_ne_one_iff_isPrimitive χ).mp hχ
  simpa [Nat.card_eq_fintype_card] using AddChar.sum_apply_dotProduct hprim α

/-- Orthogonality of a nontrivial additive character on a linear poset-block code and its
Euclidean dual. -/
theorem lemma24_code {ι F : Type*} [Fintype ι] {π : ι → ℕ} [Field F] [Finite F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    [DecidablePred (· ∈ Submodule.euclideanDual C)] (u : ((j : ι) × Fin (π j)) → F) :
    ∑ v ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset, χ (u ⬝ᵥ v) =
      if u ∈ Submodule.euclideanDual C then (Nat.card C : ℂ) else 0 := by
  classical
  let _ : Fintype F := .ofFinite F
  let _ : Fintype C := .ofFinite C
  have hprim : χ.IsPrimitive := (addChar_ne_one_iff_isPrimitive χ).mp hχ
  have hsum :
      ∑ v ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset, χ (u ⬝ᵥ v) =
        ∑ c : C, χ ((c : ((j : ι) × Fin (π j)) → F) ⬝ᵥ u) := by
    rw [Finset.sum_subtype (F := ‹Fintype C›) _ fun _ ↦ Set.Finite.mem_toFinset _]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [dotProduct_comm]
  rw [hsum, Submodule.sum_addChar_dotProduct hprim u, Nat.card_eq_fintype_card]

/-- The Hadamard transform of a complex-valued function on `((j : ι) × Fin (π j)) → F`
with respect to an additive character `χ`. -/
noncomputable def hadamardTransform {ι F : Type*} [Fintype ι] {π : ι → ℕ} [Field F] [Finite F]
    (χ : AddChar F ℂ) (f : (((j : ι) × Fin (π j)) → F) → ℂ)
    (u : ((j : ι) × Fin (π j)) → F) : ℂ :=
  ∑ v ∈ (Set.univ : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset, χ (u ⬝ᵥ v) * f v

theorem hadamardTransform_def {ι F : Type*} [Fintype ι] {π : ι → ℕ} [Field F] [Finite F]
    (χ : AddChar F ℂ) (f : (((j : ι) × Fin (π j)) → F) → ℂ) :
    hadamardTransform χ f = fun u ↦
      ∑ v ∈ (Set.univ : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
        χ (u ⬝ᵥ v) * f v := by rfl

@[simp]
theorem hadamardTransform_apply {ι F : Type*} [Fintype ι] {π : ι → ℕ} [Field F] [Finite F]
    (χ : AddChar F ℂ) (f : (((j : ι) × Fin (π j)) → F) → ℂ)
    (u : ((j : ι) × Fin (π j)) → F) :
    hadamardTransform χ f u =
      ∑ v ∈ (Set.univ : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
        χ (u ⬝ᵥ v) * f v := by rfl

private lemma toFinset_univ_eq {α : Type*} [Fintype α] :
    (Set.univ : Set α).toFinite.toFinset = (Finset.univ : Finset α) := by
  ext x
  simp

/-- Discrete Poisson summation formula for a linear poset-block code and its Euclidean dual. -/
theorem discretePoissonSummation {ι F : Type*} [Fintype ι] {π : ι → ℕ} [Field F] [Finite F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    (f : (((j : ι) × Fin (π j)) → F) → ℂ) :
    ∑ v ∈ (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset, f v =
      (Nat.card C : ℂ)⁻¹ *
        ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
          hadamardTransform χ f u := by
  classical
  let _ : Fintype F := .ofFinite F
  let _ : Fintype C := .ofFinite C
  let _ : Fintype (Submodule.euclideanDual C) := .ofFinite _
  have hprim : χ.IsPrimitive := (addChar_ne_one_iff_isPrimitive χ).mp hχ
  have hpoisson := Submodule.sum_sum_addChar_dotProduct_smul (C := C) (S := ℂ) (M := ℂ) hprim f
  have hlhs :
      ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
          hadamardTransform χ f u =
        ∑ c : C, ∑ y, χ ((c : ((j : ι) × Fin (π j)) → F) ⬝ᵥ y) • f y := by
    rw [Finset.sum_subtype (F := ‹Fintype C›) _ fun _ ↦ Set.Finite.mem_toFinset _]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hadamardTransform_apply, toFinset_univ_eq]
    simp [smul_eq_mul]
  have hrhs :
      ∑ v ∈ (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
          f v =
        ∑ y : Submodule.euclideanDual C, f (y : ((j : ι) × Fin (π j)) → F) := by
    rw [Finset.sum_subtype (F := ‹Fintype (Submodule.euclideanDual C)›) _
      fun _ ↦ Set.Finite.mem_toFinset _]
  rw [hlhs, hpoisson, ← hrhs, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hC0 : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [inv_mul_cancel_left₀ hC0]

end CharactersAndPoisson

/-! ### 2. Hadamard Transform of the Dual Weight Factor -/

section DualWeightTransform

/-- The dual weight factor `x ^ w_{(\overline{P},\pi)}(u) * z_{s_{\overline{P}}(u)}`. -/
noncomputable def dualWeightFactor {ι F : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    [Zero F] (x : ℂ) (z : ℕ → ℂ) (u : ((j : ι) × Fin (π j)) → F) : ℂ :=
  x ^ posetBlockWeight (PosetBlock.dualOrder P) π u * z (bottomSupportLevel P π u)

theorem dualWeightFactor_def {ι F : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    [Zero F] (x : ℂ) (z : ℕ → ℂ) :
    dualWeightFactor P π x z = fun (u : ((j : ι) × Fin (π j)) → F) ↦
      x ^ posetBlockWeight (PosetBlock.dualOrder P) π u * z (bottomSupportLevel P π u) := by
  rfl

@[simp]
theorem dualWeightFactor_apply {ι F : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    [Zero F] (x : ℂ) (z : ℕ → ℂ) (u : ((j : ι) × Fin (π j)) → F) :
    dualWeightFactor P π x z u =
      x ^ posetBlockWeight (PosetBlock.dualOrder P) π u * z (bottomSupportLevel P π u) := by
  rfl

private lemma one_le_bottomSupportLevel {ι F : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) [Zero F] (u : ((j : ι) × Fin (π j)) → F) :
    1 ≤ bottomSupportLevel P π u := by
  classical
  rw [bottomSupportLevel_def]
  dsimp only
  split_ifs with h
  · obtain ⟨r, _, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image (posetRank P)))
    have h1 := one_le_posetRank P r
    omega
  · omega

private lemma bottomSupportLevel_le_posetHeight_add_one {ι F : Type*} [Fintype ι]
    (P : PartialOrder ι) (π : ι → ℕ) [Zero F] (u : ((j : ι) × Fin (π j)) → F) :
    bottomSupportLevel P π u ≤ posetHeight P + 1 := by
  classical
  rw [bottomSupportLevel_def]
  dsimp only
  split_ifs with h
  · obtain ⟨r, _, _⟩ := Finset.mem_image.mp (Finset.min'_mem _ (h.image (posetRank P)))
    have hle := posetRank_le_posetHeight P r
    omega
  · omega

/-- Summing `dualWeightFactor P π x z` over `C⊥` yields the leveled weight enumerator of `C⊥`
with respect to `(dualOrder P, π)` evaluated at `(x; z_{h(P)+1}, ..., z_1)`. -/
theorem sum_dual_dualWeightFactor {ι F : Type*} [Fintype ι] {P : PartialOrder ι}
    (hP : IsHierarchical P) (π : ι → ℕ) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (x : ℂ) (z : ℕ → ℂ) :
    ∑ u ∈ (Submodule.euclideanDual C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
        dualWeightFactor P π x z u =
      leveledWeightEnumerator (PosetBlock.dualOrder P) π (Submodule.euclideanDual C) x
        (fun k ↦ z (posetHeight P + 1 - k)) := by
  rw [leveledWeightEnumerator_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [dualWeightFactor_apply, topSupportLevel_dualOrder hP π u]
  have hle := bottomSupportLevel_le_posetHeight_add_one P π u
  rw [show posetHeight P + 1 - (posetHeight P + 1 - bottomSupportLevel P π u) =
      bottomSupportLevel P π u by omega]

/-- The set of words whose lowest active level equals `i + 1`. -/
def levelZeroPrefixSet {ι F : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ) [Zero F]
    (i : ℕ) : Set (((j : ι) × Fin (π j)) → F) :=
  {v | bottomSupportLevel P π v = i + 1}

@[simp, grind =]
theorem mem_levelZeroPrefixSet_iff {ι F : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    [Zero F] (i : ℕ) (v : ((j : ι) × Fin (π j)) → F) :
    v ∈ levelZeroPrefixSet P π i ↔ bottomSupportLevel P π v = i + 1 := by rfl

/-- At `i = posetHeight P`, `levelZeroPrefixSet P π (posetHeight P)` is `{0}`. -/
@[simp]
theorem levelZeroPrefixSet_posetHeight {ι F : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) [Zero F] :
    (levelZeroPrefixSet P π (posetHeight P) : Set (((j : ι) × Fin (π j)) → F)) = {0} := by
  classical
  ext v
  rw [Set.mem_singleton_iff, mem_levelZeroPrefixSet_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  by_contra hv0
  obtain ⟨j, hj⟩ := Set.nonempty_iff_ne_empty.mpr ((blockSupport_eq_empty_iff π v).not.mpr hv0)
  let s := Finset.univ.filter (fun r ↦ r ∈ blockSupport π v)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  have hjmem : posetRank P j ∈ s.image (posetRank P) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  have hmin : (s.image (posetRank P)).min' (hs.image _) ≤ posetRank P j :=
    Finset.min'_le _ _ hjmem
  rw [bottomSupportLevel_def] at h
  change (if hs' : s.Nonempty then (s.image (posetRank P)).min' (hs'.image _) else _) = _ at h
  split_ifs at h
  have hle := posetRank_le_posetHeight P j
  omega

/-- For `i < posetHeight P`, membership in `levelZeroPrefixSet P π i` means vanishing on all
blocks of rank `≤ i` and having at least one nonzero block at level `i + 1`. -/
theorem mem_levelZeroPrefixSet_iff_blockSlice {ι F : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) [Zero F] {i : ℕ} (hi : i < posetHeight P)
    (v : ((j : ι) × Fin (π j)) → F) :
    v ∈ levelZeroPrefixSet P π i ↔
      (∀ j : ι, posetRank P j ≤ i → blockSlice π v j = 0) ∧
        ∃ j ∈ posetLevel P (i + 1), blockSlice π v j ≠ 0 := by
  rw [mem_levelZeroPrefixSet_iff, bottomSupportLevel_eq_iff P π v (by omega)]
  simp only [Nat.lt_succ_iff]

/-- Partial Hadamard sum over the level prefix set `levelZeroPrefixSet P π i`. -/
noncomputable def levelPrefixSum {ι F : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    [Field F] [Finite F] (χ : AddChar F ℂ) (x : ℂ) (z : ℕ → ℂ) (i : ℕ)
    (u : ((j : ι) × Fin (π j)) → F) : ℂ :=
  ∑ v ∈ (levelZeroPrefixSet P π i : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
    χ (u ⬝ᵥ v) * dualWeightFactor P π x z v

theorem levelPrefixSum_def {ι F : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    [Field F] [Finite F] (χ : AddChar F ℂ) (x : ℂ) (z : ℕ → ℂ) (i : ℕ) :
    levelPrefixSum P π χ x z i = fun u ↦
      ∑ v ∈ (levelZeroPrefixSet P π i : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
        χ (u ⬝ᵥ v) * dualWeightFactor P π x z v := by rfl

@[simp]
theorem levelPrefixSum_apply {ι F : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    [Field F] [Finite F] (χ : AddChar F ℂ) (x : ℂ) (z : ℕ → ℂ) (i : ℕ)
    (u : ((j : ι) × Fin (π j)) → F) :
    levelPrefixSum P π χ x z i u =
      ∑ v ∈ (levelZeroPrefixSet P π i : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
        χ (u ⬝ᵥ v) * dualWeightFactor P π x z v := by rfl

/-- Decomposition of the Hadamard transform of `dualWeightFactor P π x z` into level prefix
sums. -/
theorem hadamardTransform_dualWeightFactor {ι F : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) [Field F] [Finite F] (χ : AddChar F ℂ) (x : ℂ) (z : ℕ → ℂ)
    (u : ((j : ι) × Fin (π j)) → F) :
    hadamardTransform χ (dualWeightFactor P π x z) u =
      z (posetHeight P + 1) +
        ∑ i ∈ Finset.Icc 1 (posetHeight P), levelPrefixSum P π χ x z (i - 1) u := by
  classical
  let _ : Fintype F := .ofFinite F
  rw [hadamardTransform_apply, toFinset_univ_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v ↦ bottomSupportLevel P π v - 1)
    (t := Finset.range (posetHeight P + 1)) (fun v _ ↦ Finset.mem_range.mpr (by
      have h1 := one_le_bottomSupportLevel P π v
      have h2 := bottomSupportLevel_le_posetHeight_add_one P π v
      omega))]
  have hterm : ∀ i ∈ Finset.range (posetHeight P + 1),
      ∑ v with bottomSupportLevel P π v - 1 = i,
          χ (u ⬝ᵥ v) * dualWeightFactor P π x z v =
        levelPrefixSum P π χ x z i u := by
    intro i _
    rw [levelPrefixSum_apply]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
      mem_levelZeroPrefixSet_iff]
    have h1 := one_le_bottomSupportLevel P π v
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, add_comm]
  congr 1
  · rw [levelPrefixSum_apply]
    have hfin :
        (levelZeroPrefixSet P π (posetHeight P) :
          Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset = {0} := by
      ext v
      rw [Set.Finite.mem_toFinset, levelZeroPrefixSet_posetHeight, Set.mem_singleton_iff,
        Finset.mem_singleton]
    rw [hfin, Finset.sum_singleton, dotProduct_zero, AddChar.map_zero_eq_one, one_mul,
      dualWeightFactor_apply, posetBlockWeight_zero, pow_zero, one_mul,
      bottomSupportLevel_zero]
  · refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩) (fun k _ ↦ by simp)
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega

end DualWeightTransform

/-! ### 3. Four Main Sufficiency Lemmas -/

section SufficiencyLemmas

private lemma addChar_map_sum {ι R M : Type*} [AddCommMonoid R] [CommMonoid M]
    (χ : AddChar R M) (s : Finset ι) (f : ι → R) :
    χ (∑ j ∈ s, f j) = ∏ j ∈ s, χ (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma single_block_character_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (x : ℂ) {d : ℕ} (α : Fin d → F) :
    ∑ β : Fin d → F, χ (α ⬝ᵥ β) * (if β = 0 then (1 : ℂ) else x) =
      if α = 0 then 1 + ((Nat.card F : ℂ) ^ d - 1) * x else 1 - x := by
  have hsplit : ∀ β : Fin d → F,
      χ (α ⬝ᵥ β) * (if β = 0 then (1 : ℂ) else x) =
        x * χ (α ⬝ᵥ β) + if β = 0 then 1 - x else 0 := fun β ↦ by
    by_cases hβ : β = 0
    · subst hβ; simp [dotProduct_zero, AddChar.map_zero_eq_one]
    · simp [hβ, mul_comm]
  rw [Finset.sum_congr rfl fun β _ ↦ hsplit β, Finset.sum_add_distrib, ← Finset.mul_sum,
    lemma23_dotProduct hχ α, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  split_ifs <;> ring

private lemma prod_ite_eq_zero_pow {α : Type*} [Fintype α] {β : α → Type*}
    [∀ j, Zero (β j)] [∀ j, DecidableEq (β j)] (v : ∀ j : α, β j) (x : ℂ) :
    (∏ j : α, (if v j = 0 then (1 : ℂ) else x)) =
      x ^ (Finset.univ.filter (fun j : α ↦ v j ≠ 0)).card := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]

private lemma suffixLevelDim_eq_sum_gt {ι : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) (i : ℕ) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ i < posetRank P j), π j = suffixLevelDim P π i := by
  rw [suffixLevelDim_eq_sum_Ioc, ← Finset.sum_fiberwise_of_maps_to
    (g := posetRank P) (t := Finset.Ioc i (posetHeight P))
    (fun j hj ↦ Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hj).2, posetRank_le_posetHeight P j⟩)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [levelDim_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_posetLevel_iff]
  rw [Finset.mem_Ioc] at hk
  exact ⟨fun ⟨_, hr⟩ ↦ hr, fun hr ↦ ⟨hr ▸ hk.1, hr⟩⟩

private lemma levelBlockWeight_eq_card_filter {ι F : Type*} [Fintype ι] (P : PartialOrder ι)
    (π : ι → ℕ) [Zero F] (i : ℕ) (u : ((j : ι) × Fin (π j)) → F)
    [DecidablePred (fun j : ι ↦ j ∈ posetLevel P i ∧ blockSlice π u j ≠ 0)] :
    levelBlockWeight P π i u =
      (Finset.univ.filter fun j ↦ j ∈ posetLevel P i ∧ blockSlice π u j ≠ 0).card := by
  rw [levelBlockWeight_def]
  congr 1
  ext j
  simp

/-- Exact formula for `levelPrefixSum P π χ x z (i - 1) u` when `P` is hierarchical and `π` has
equal block dimensions on every level. -/
theorem levelPrefixSum_eq {ι F : Type*} [Fintype ι] {P : PartialOrder ι}
    (hP : IsHierarchical P) {π : ι → ℕ} (hπ : EqualLevelDims P π) [Field F] [Finite F]
    [DecidableEq F] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (x : ℂ) (z : ℕ → ℂ) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (posetHeight P)) (u : ((j : ι) × Fin (π j)) → F) :
    levelPrefixSum P π χ x z (i - 1) u =
      if ∀ j : ι, i < posetRank P j → blockSlice π u j = 0 then
        z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
          ((1 - x) ^ levelBlockWeight P π i u *
            (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^
              (levelCard P i - levelBlockWeight P π i u) - 1)
      else 0 := by
  classical
  let _ : Fintype F := .ofFinite F
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hit : i ≤ posetHeight P := (Finset.mem_Icc.mp hi).2
  have hi_lt : i - 1 < posetHeight P := by omega
  have hisucc : i - 1 + 1 = i := Nat.sub_add_cancel hi1
  let s_gt : Finset ι := Finset.univ.filter fun j ↦ i < posetRank P j
  let I_eq := ↥(posetLevel P i)
  let I_gt := ↥s_gt
  let V_eq := ∀ j : I_eq, Fin (π j.1) → F
  let V_gt := ∀ j : I_gt, Fin (π j.1) → F
  let split : (((j : ι) × Fin (π j)) → F) → V_eq × V_gt :=
    fun v ↦ (fun j ↦ blockSlice π v j.1, fun j ↦ blockSlice π v j.1)
  let join : V_eq × V_gt → (((j : ι) × Fin (π j)) → F) := fun p q ↦
    if h : posetRank P q.1 = i then p.1 ⟨q.1, (mem_posetLevel_iff P).mpr h⟩ q.2
    else if h' : i < posetRank P q.1 then
      p.2 ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, h'⟩⟩ q.2
    else 0
  have hjoin_eq : ∀ (p : V_eq × V_gt) (j : I_eq),
      blockSlice π (join p) j.1 = p.1 j := fun p j ↦ by
    ext k
    have hr : posetRank P j.1 = i := (mem_posetLevel_iff P).mp j.2
    simp only [blockSlice_apply, join]
    split_ifs
    rfl
  have hjoin_gt : ∀ (p : V_eq × V_gt) (j : I_gt),
      blockSlice π (join p) j.1 = p.2 j := fun p j ↦ by
    ext k
    have hgt : i < posetRank P j.1 := (Finset.mem_filter.mp j.2).2
    have hne : posetRank P j.1 ≠ i := ne_of_gt hgt
    simp only [blockSlice_apply, join]
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    split_ifs
    rfl
  have hjoin_lt : ∀ (p : V_eq × V_gt) (j : ι), posetRank P j < i →
      blockSlice π (join p) j = 0 := fun p j hj ↦ by
    ext k
    have hne : posetRank P j ≠ i := ne_of_lt hj
    have hngt : ¬ i < posetRank P j := not_lt_of_gt hj
    simp only [blockSlice_apply, join]
    rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      dite_eq_right_iff.mpr (fun h ↦ absurd h hngt)]
    rfl
  have hjoin_mem : ∀ p : V_eq × V_gt, p.1 ≠ 0 →
      join p ∈ (levelZeroPrefixSet P π (i - 1) :
        Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset := by
    intro p hp1
    rw [Set.Finite.mem_toFinset, mem_levelZeroPrefixSet_iff_blockSlice P π hi_lt, hisucc]
    refine ⟨fun j hj ↦ hjoin_lt p j (by omega), ?_⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp1
    exact ⟨j.1, j.2, by rwa [hjoin_eq p j]⟩
  have hsplit_join : ∀ p : V_eq × V_gt, split (join p) = p := fun p ↦ by
    ext j k
    · exact congrFun (hjoin_eq p j) k
    · exact congrFun (hjoin_gt p j) k
  have hjoin_split : ∀ v ∈ (levelZeroPrefixSet P π (i - 1) :
      Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset, join (split v) = v := by
    intro v hv
    rw [Set.Finite.mem_toFinset, mem_levelZeroPrefixSet_iff_blockSlice P π hi_lt, hisucc] at hv
    ext ⟨j, k⟩
    by_cases h1 : posetRank P j = i
    · simp only [join, split, blockSlice_apply]
      split_ifs
      rfl
    · by_cases h2 : i < posetRank P j
      · simp only [join, split, blockSlice_apply]
        split_ifs
        rfl
      · simp only [join]
        split_ifs
        rw [← blockSlice_apply π v j k]
        exact (congrFun (hv.1 j (by omega)) k).symm
  let prodSet : Finset (V_eq × V_gt) := (Finset.univ.erase 0) ×ˢ Finset.univ
  have hbij :
      levelPrefixSum P π χ x z (i - 1) u =
        ∑ p ∈ prodSet,
          χ (u ⬝ᵥ join p) * dualWeightFactor P π x z (join p) := by
    rw [levelPrefixSum_apply]
    refine Finset.sum_bij (fun v _ ↦ split v) (fun v hv ↦ ?_)
      (fun v₁ hv₁ v₂ hv₂ h ↦ by rw [← hjoin_split v₁ hv₁, ← hjoin_split v₂ hv₂, h])
      (fun p hp ↦ ?_) (fun v hv ↦ by rw [hjoin_split v hv])
    · rw [Set.Finite.mem_toFinset, mem_levelZeroPrefixSet_iff_blockSlice P π hi_lt, hisucc] at hv
      refine Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Finset.mem_univ _⟩
      obtain ⟨j, hj, hne⟩ := hv.2
      exact Function.ne_iff.mpr ⟨⟨j, hj⟩, hne⟩
    · have hp1 : p.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
      exact ⟨join p, hjoin_mem p hp1, hsplit_join p⟩
  have hdot : ∀ p : V_eq × V_gt,
      u ⬝ᵥ join p =
        (∑ j : I_eq, blockSlice π u j.1 ⬝ᵥ p.1 j) +
          ∑ j : I_gt, blockSlice π u j.1 ⬝ᵥ p.2 j := fun p ↦ by
    have hsigma : u ⬝ᵥ join p = ∑ j : ι, blockSlice π u j ⬝ᵥ blockSlice π (join p) j := by
      simp only [dotProduct, blockSlice_apply]
      exact Fintype.sum_sigma (fun q ↦ u q * join p q)
    rw [hsigma]
    have hpart :
        (Finset.univ : Finset ι) =
          (Finset.univ.filter fun j ↦ posetRank P j < i) ∪ (posetLevel P i ∪ s_gt) := by
      ext j
      simp only [s_gt, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        mem_posetLevel_iff, true_iff]
      omega
    have hd1 : Disjoint (Finset.univ.filter fun j ↦ posetRank P j < i)
        (posetLevel P i ∪ s_gt) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        rw [Finset.mem_filter] at hj1
        rw [Finset.mem_union, mem_posetLevel_iff] at hj2
        rcases hj2 with h2 | h2
        · omega
        · rw [Finset.mem_filter] at h2; omega
    have hd2 : Disjoint (posetLevel P i) s_gt :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        rw [mem_posetLevel_iff] at hj1
        rw [Finset.mem_filter] at hj2
        omega
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
    have h0 :
        ∑ j ∈ Finset.univ.filter (fun j ↦ posetRank P j < i),
            blockSlice π u j ⬝ᵥ blockSlice π (join p) j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hjoin_lt p j (Finset.mem_filter.mp hj).2, dotProduct_zero]
    rw [h0, zero_add]
    congr 1
    · rw [Finset.sum_subtype (posetLevel P i) (fun _ ↦ Iff.rfl)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hjoin_eq p j]
    · rw [Finset.sum_subtype s_gt (fun _ ↦ Iff.rfl)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hjoin_gt p j]
  have hwt_eq : ∀ p : V_eq × V_gt,
      levelBlockWeight P π i (join p) =
        (Finset.univ.filter fun j : I_eq ↦ p.1 j ≠ 0).card := fun p ↦ by
    rw [levelBlockWeight_eq_card_filter]
    refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2.1⟩)
      (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun j hj ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne := (Finset.mem_filter.mp hj).2.2
      rwa [← hjoin_eq p ⟨j, (Finset.mem_filter.mp hj).2.1⟩]
    · refine ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, j.2, ?_⟩, Subtype.ext rfl⟩
      rw [hjoin_eq p j]
      exact (Finset.mem_filter.mp hj).2
  have hsnd : ∀ p ∈ prodSet,
      χ (u ⬝ᵥ join p) * dualWeightFactor P π x z (join p) =
        (z i * x ^ suffixLevelCard P i) *
          (∏ j : I_gt, χ (blockSlice π u j.1 ⬝ᵥ p.2 j)) *
            ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ p.1 j) *
              (if p.1 j = 0 then (1 : ℂ) else x) := by
    intro p hp
    have hp1 : p.1 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    have hmem := (Set.Finite.mem_toFinset _).mp (hjoin_mem p hp1)
    rw [mem_levelZeroPrefixSet_iff, hisucc] at hmem
    have hbw := posetBlockWeight_dual_eq_of_bottomSupportLevel hP π hi1 hit hmem
    have hprod_eq :
        (∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ p.1 j)) *
            (∏ j : I_eq, if p.1 j = 0 then (1 : ℂ) else x) =
          ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ p.1 j) * if p.1 j = 0 then 1 else x :=
      Finset.prod_mul_distrib.symm
    rw [dualWeightFactor_apply, hmem, hbw, pow_add, hwt_eq p, ← prod_ite_eq_zero_pow p.1 x,
      hdot p, AddChar.map_add_eq_mul, addChar_map_sum, addChar_map_sum]
    calc
      (∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ p.1 j)) *
            (∏ j : I_gt, χ (blockSlice π u j.1 ⬝ᵥ p.2 j)) *
          ((x ^ suffixLevelCard P i * ∏ j : I_eq, if p.1 j = 0 then (1 : ℂ) else x) * z i)
          = (z i * x ^ suffixLevelCard P i) *
              (∏ j : I_gt, χ (blockSlice π u j.1 ⬝ᵥ p.2 j)) *
              ((∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ p.1 j)) *
                (∏ j : I_eq, if p.1 j = 0 then (1 : ℂ) else x)) := by ring
      _ = _ := by rw [hprod_eq]
  rw [hbij, Finset.sum_congr rfl hsnd]
  have hprod :
      ∑ p ∈ prodSet,
          (z i * x ^ suffixLevelCard P i) *
            (∏ j : I_gt, χ (blockSlice π u j.1 ⬝ᵥ p.2 j)) *
              ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ p.1 j) *
                (if p.1 j = 0 then (1 : ℂ) else x) =
        (z i * x ^ suffixLevelCard P i) *
          (∑ v_gt : V_gt, ∏ j : I_gt, χ (blockSlice π u j.1 ⬝ᵥ v_gt j)) *
            ∑ v_eq ∈ Finset.univ.erase (0 : V_eq),
              ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ v_eq j) *
                (if v_eq j = 0 then (1 : ℂ) else x) := by
    rw [Finset.sum_product]
    calc
      ∑ v_eq ∈ Finset.univ.erase (0 : V_eq), ∑ v_gt : V_gt,
          (z i * x ^ suffixLevelCard P i) *
            (∏ j : I_gt, χ (blockSlice π u j.1 ⬝ᵥ v_gt j)) *
            ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ v_eq j) *
              (if v_eq j = 0 then (1 : ℂ) else x)
          = ∑ v_eq ∈ Finset.univ.erase (0 : V_eq),
              ((z i * x ^ suffixLevelCard P i) *
                ∑ v_gt : V_gt, ∏ j : I_gt, χ (blockSlice π u j.1 ⬝ᵥ v_gt j)) *
                ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ v_eq j) *
                  (if v_eq j = 0 then (1 : ℂ) else x) :=
            Finset.sum_congr rfl fun v_eq _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = _ := by rw [← Finset.mul_sum]
  rw [hprod]
  have hgt_sum :
      ∑ v_gt : V_gt, ∏ j : I_gt, χ (blockSlice π u j.1 ⬝ᵥ v_gt j) =
        if ∀ j : ι, i < posetRank P j → blockSlice π u j = 0 then
          (Nat.card F : ℂ) ^ suffixLevelDim P π i
        else 0 := by
    rw [← Fintype.prod_sum (fun (j : I_gt) (β : Fin (π j.1) → F) ↦
      χ (blockSlice π u j.1 ⬝ᵥ β))]
    have hfac : ∀ j : I_gt,
        ∑ β : Fin (π j.1) → F, χ (blockSlice π u j.1 ⬝ᵥ β) =
          if blockSlice π u j.1 = 0 then (Nat.card F : ℂ) ^ π j.1 else 0 :=
      fun j ↦ lemma23_dotProduct hχ (blockSlice π u j.1)
    simp_rw [hfac]
    split_ifs with hu
    · have h1 : ∀ j : I_gt,
          (if blockSlice π u j.1 = 0 then (Nat.card F : ℂ) ^ π j.1 else 0) =
            (Nat.card F : ℂ) ^ π j.1 :=
        fun j ↦ ite_eq_left_iff.mpr fun hne ↦ absurd (hu j.1 (Finset.mem_filter.mp j.2).2) hne
      rw [Finset.prod_congr rfl fun j _ ↦ h1 j, Finset.prod_pow_eq_pow_sum]
      congr 1
      rw [← suffixLevelDim_eq_sum_gt P π i, Finset.sum_subtype s_gt (fun _ ↦ Iff.rfl)]
    · push Not at hu
      obtain ⟨j₀, hj₀, hne⟩ := hu
      have hj₀mem : j₀ ∈ s_gt := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨j₀, hj₀mem⟩ : I_gt))
        (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne)
  have heq_sum :
      ∑ v_eq ∈ Finset.univ.erase (0 : V_eq),
          ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ v_eq j) *
            (if v_eq j = 0 then (1 : ℂ) else x) =
        (1 - x) ^ levelBlockWeight P π i u *
          (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^
            (levelCard P i - levelBlockWeight P π i u) - 1 := by
    have h0_term :
        (∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ (0 : V_eq) j) *
          (if (0 : V_eq) j = 0 then (1 : ℂ) else x)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by simp [V_eq]
    have hsub :
        ∑ v_eq ∈ Finset.univ.erase (0 : V_eq),
            ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ v_eq j) *
              (if v_eq j = 0 then (1 : ℂ) else x) =
          (∑ v_eq : V_eq,
            ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ v_eq j) *
              (if v_eq j = 0 then (1 : ℂ) else x)) - 1 := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset V_eq)
        (fun v_eq ↦ ∏ j : I_eq, χ (blockSlice π u j.1 ⬝ᵥ v_eq j) *
          (if v_eq j = 0 then (1 : ℂ) else x)) (Finset.mem_univ 0)
      rw [h0_term] at hadd
      exact eq_sub_of_add_eq' hadd
    rw [hsub, ← Fintype.prod_sum (fun (j : I_eq) (β : Fin (π j.1) → F) ↦
      χ (blockSlice π u j.1 ⬝ᵥ β) * (if β = 0 then (1 : ℂ) else x))]
    have hfac : ∀ j : I_eq,
        ∑ β : Fin (π j.1) → F,
            χ (blockSlice π u j.1 ⬝ᵥ β) * (if β = 0 then (1 : ℂ) else x) =
          if blockSlice π u j.1 = 0 then
            1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x
          else 1 - x := fun j ↦ by
      rw [single_block_character_sum hχ x (blockSlice π u j.1)]
      split_ifs
      · rw [commonBlockDim_eq hπ j.2]
      · rfl
    rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, mul_comm]
    have hw_eq :
        (Finset.univ.filter fun j : I_eq ↦ ¬ blockSlice π u j.1 = 0).card =
          levelBlockWeight P π i u := by
      rw [levelBlockWeight_eq_card_filter]
      refine Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ j.1, j.2, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, rfl⟩)
    have hcard_eq : Fintype.card I_eq = levelCard P i := by
      rw [levelCard_def, Fintype.card_coe]
    have hc_eq :
        (Finset.univ.filter fun j : I_eq ↦ blockSlice π u j.1 = 0).card =
          levelCard P i - levelBlockWeight P π i u := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset I_eq)) (p := fun j ↦ blockSlice π u j.1 = 0)
      rw [Finset.card_univ, hcard_eq, hw_eq] at htot
      omega
    rw [hw_eq, hc_eq]
  rw [hgt_sum, heq_sum]
  split_ifs with hu
  · ring
  · simp

/-- The rational transform `Q_i(x) = (1 - x) / (1 + (q ^ d_i - 1) * x)` at level `i`. -/
noncomputable def qTransformRatio {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (i : ℕ) : ℂ :=
  (1 - x) / (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x)

theorem qTransformRatio_def {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (i : ℕ) :
    qTransformRatio P π F x i =
      (1 - x) / (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) := by rfl

/-- The MacWilliams coefficient `a_i(x)` at level `i`. -/
noncomputable def macWilliamsCoeffA {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (i : ℕ) : ℂ :=
  (Nat.card F : ℂ) ^ suffixLevelDim P π i *
    ((1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) / x) ^
      (Fintype.card ι - suffixLevelCard P i) *
    (1 - x) ^ suffixLevelCard P (i - 1)

theorem macWilliamsCoeffA_def {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (i : ℕ) :
    macWilliamsCoeffA P π F x i =
      (Nat.card F : ℂ) ^ suffixLevelDim P π i *
        ((1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) / x) ^
          (Fintype.card ι - suffixLevelCard P i) *
        (1 - x) ^ suffixLevelCard P (i - 1) := by rfl

/-- The MacWilliams coefficient `c_i(x)` at level `i`. -/
noncomputable def macWilliamsCoeffC {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (i : ℕ) : ℂ :=
  x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
    ((1 - x) / qTransformRatio P π F x i) ^ levelCard P i

theorem macWilliamsCoeffC_def {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (i : ℕ) :
    macWilliamsCoeffC P π F x i =
      x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
        ((1 - x) / qTransformRatio P π F x i) ^ levelCard P i := by rfl

/-- Sum of the Hadamard transform of `dualWeightFactor` over a linear code `C` expressed via the
level weight enumerators `LW^{(i)}` and the subcode sizes `|C_{i-1}|`, `|C_i|`. -/
theorem sum_hadamardTransform_dualWeightFactor {ι F : Type*} [Fintype ι]
    {P : PartialOrder ι} (hP : IsHierarchical P) {π : ι → ℕ} (hπ : EqualLevelDims P π)
    [Field F] [Finite F] {χ : AddChar F ℂ} (hχ : χ ≠ 1)
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hxγ : ∀ i ∈ Finset.Icc 1 (posetHeight P),
      1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x ≠ 0)
    (z : ℕ → ℂ) :
    ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
        hadamardTransform χ (dualWeightFactor P π x z) u =
      (Nat.card C : ℂ) * z (posetHeight P + 1) +
        (x / (1 - x)) ^ Fintype.card ι *
          ∑ i ∈ Finset.Icc 1 (posetHeight P),
            macWilliamsCoeffA P π F x i * z i *
              Polynomial.eval (qTransformRatio P π F x i)
                (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) +
        ∑ i ∈ Finset.Icc 1 (posetHeight P),
          z i * macWilliamsCoeffC P π F x i * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
        ∑ i ∈ Finset.Icc 1 (posetHeight P),
          z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
            (Nat.card (subcodeLevel P π C i) : ℂ) := by
  classical
  let Cf := (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset
  have h1mx : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have hcardC :
      ∑ _ ∈ Cf, z (posetHeight P + 1) = (Nat.card C : ℂ) * z (posetHeight P + 1) := by
    have hcoe : Nat.card C = Nat.card (C : Set (((j : ι) × Fin (π j)) → F)) := rfl
    rw [Finset.sum_const, nsmul_eq_mul, hcoe, Nat.card_eq_card_finite_toFinset (Set.toFinite _)]
  have hexp :
      ∑ u ∈ Cf, hadamardTransform χ (dualWeightFactor P π x z) u =
        (Nat.card C : ℂ) * z (posetHeight P + 1) +
          ∑ i ∈ Finset.Icc 1 (posetHeight P),
            ∑ u ∈ Cf, levelPrefixSum P π χ x z (i - 1) u := by
    simp_rw [hadamardTransform_dualWeightFactor]
    rw [Finset.sum_add_distrib, hcardC, Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.Icc 1 (posetHeight P),
      ∑ u ∈ Cf, levelPrefixSum P π χ x z (i - 1) u =
        (x / (1 - x)) ^ Fintype.card ι *
            (macWilliamsCoeffA P π F x i * z i *
              Polynomial.eval (qTransformRatio P π F x i)
                (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i))) +
          z i * macWilliamsCoeffC P π F x i * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
          z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
            (Nat.card (subcodeLevel P π C i) : ℂ) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hγ : 1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x ≠ 0 := hxγ i hi
    let Q := qTransformRatio P π F x i
    have hQ0 : Q ≠ 0 := div_ne_zero h1mx hγ
    have hQdiv : (1 - x) / Q = 1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x := by
      rw [show Q = qTransformRatio P π F x i from rfl, qTransformRatio_def, div_div_eq_mul_div,
        mul_div_cancel_left₀ _ h1mx]
    have hfilt :
        Cf.filter (fun u ↦ ∀ j : ι, i < posetRank P j → blockSlice π u j = 0) =
          (subcodeLevel P π C i : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset := by
      ext u
      simp only [Cf, Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
        mem_subcodeLevel_iff, topSupportLevel_le_iff]
    have hCi_card :
        ((subcodeLevel P π C i : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset.card : ℂ) =
          (Nat.card (subcodeLevel P π C i) : ℂ) := by
      have hcoe : Nat.card (subcodeLevel P π C i) =
          Nat.card (subcodeLevel P π C i : Set (((j : ι) × Fin (π j)) → F)) := rfl
      rw [hcoe, Nat.card_eq_card_finite_toFinset (Set.toFinite _)]
    have hCprev_card :
        ((subcodeLevel P π C (i - 1) :
            Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset.card : ℂ) =
          (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) := by
      have hcoe : Nat.card (subcodeLevel P π C (i - 1)) =
          Nat.card (subcodeLevel P π C (i - 1) : Set (((j : ι) × Fin (π j)) → F)) := rfl
      rw [hcoe, Nat.card_eq_card_finite_toFinset (Set.toFinite _)]
    have hstep1 :
        ∑ u ∈ Cf, levelPrefixSum P π χ x z (i - 1) u =
          ∑ u ∈ (subcodeLevel P π C i :
              Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
            z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
              (((1 - x) / Q) ^ levelCard P i * Q ^ levelBlockWeight P π i u - 1) := by
      simp_rw [levelPrefixSum_eq hP hπ hχ x z hi, ← Finset.sum_filter, hfilt]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hle : levelBlockWeight P π i u ≤ levelCard P i := levelBlockWeight_le_levelCard P π i u
      have hpow :
          ((1 - x) / Q) ^ levelCard P i * Q ^ levelBlockWeight P π i u =
            (1 - x) ^ levelBlockWeight P π i u *
              (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^
                (levelCard P i - levelBlockWeight P π i u) := by
        rw [hQdiv]
        calc
          (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^ levelCard P i *
              Q ^ levelBlockWeight P π i u
              = (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^
                    (levelCard P i - levelBlockWeight P π i u) *
                  ((1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^
                      levelBlockWeight P π i u *
                    Q ^ levelBlockWeight P π i u) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
          _ = (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^
                  (levelCard P i - levelBlockWeight P π i u) *
                (1 - x) ^ levelBlockWeight P π i u := by
                rw [← mul_pow, show Q = qTransformRatio P π F x i from rfl,
                  qTransformRatio_def, mul_div_cancel₀ _ hγ]
          _ = (1 - x) ^ levelBlockWeight P π i u *
                (1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x) ^
                  (levelCard P i - levelBlockWeight P π i u) := mul_comm _ _
      rw [hpow]
    have hpart_Ci :
        (subcodeLevel P π C i : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset =
          (subcodeLevelStrict P π C i).toFinite.toFinset ∪
            (subcodeLevel P π C (i - 1) :
              Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset := by
      ext u
      simp only [Set.Finite.mem_toFinset, Finset.mem_union, SetLike.mem_coe,
        mem_subcodeLevel_iff, mem_subcodeLevelStrict_iff hi1]
      exact ⟨fun ⟨hu, hle⟩ ↦ (eq_or_lt_of_le hle).elim
        (fun heq ↦ Or.inl ⟨hu, heq⟩) (fun hlt ↦ Or.inr ⟨hu, by omega⟩),
        fun h ↦ h.elim (fun ⟨hu, heq⟩ ↦ ⟨hu, heq.le⟩) (fun ⟨hu, hle⟩ ↦ ⟨hu, by omega⟩)⟩
    have hdisj_Ci :
        Disjoint (subcodeLevelStrict P π C i).toFinite.toFinset
          (subcodeLevel P π C (i - 1) :
            Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset :=
      Finset.disjoint_left.mpr fun u h1 h2 ↦ by
        rw [Set.Finite.mem_toFinset, mem_subcodeLevelStrict_iff hi1] at h1
        rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_subcodeLevel_iff] at h2
        omega
    let r := prefixLevelCard P (i - 1)
    have hsum_strict :
        ∑ u ∈ (subcodeLevelStrict P π C i).toFinite.toFinset, Q ^ levelBlockWeight P π i u =
          Q⁻¹ ^ r *
            Polynomial.eval Q
              (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) := by
      have hterm : ∀ u ∈ (subcodeLevelStrict P π C i).toFinite.toFinset,
          Q ^ levelBlockWeight P π i u = Q⁻¹ ^ r * Q ^ posetBlockWeight P π u := by
        intro u hu
        rw [Set.Finite.mem_toFinset, mem_subcodeLevelStrict_iff hi1] at hu
        have hwt := posetBlockWeight_eq_of_topSupportLevel hP π hi1 hu.2
        rw [hwt, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hQ0, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        levelWeightEnumerator_eq_sum_subcodeLevelStrict hP π C hi1,
        Polynomial.map_sum, Polynomial.eval_finsetSum]
      simp [Q]
    have hsum_prev :
        ∑ u ∈ (subcodeLevel P π C (i - 1) :
            Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset, Q ^ levelBlockWeight P π i u =
          (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) := by
      have hterm : ∀ u ∈ (subcodeLevel P π C (i - 1) :
            Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
          Q ^ levelBlockWeight P π i u = 1 := by
        intro u hu
        rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_subcodeLevel_iff,
          topSupportLevel_le_iff] at hu
        have hbw0 : levelBlockWeight P π i u = 0 := by
          rw [levelBlockWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨hj, hne⟩
          have hr : i - 1 < posetRank P j := by
            rw [(mem_posetLevel_iff P).mp hj]
            omega
          exact hne (hu.2 j hr)
        rw [hbw0, pow_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hCprev_card]
    have hsum_Ci :
        ∑ u ∈ (subcodeLevel P π C i :
            Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
            Q ^ levelBlockWeight P π i u =
          Q⁻¹ ^ r *
              Polynomial.eval Q
                (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) +
            (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) := by
      rw [hpart_Ci, Finset.sum_union hdisj_Ci, hsum_strict, hsum_prev]
    have hfactor :
        ∑ u ∈ (subcodeLevel P π C i :
            Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
            z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
              (((1 - x) / Q) ^ levelCard P i * Q ^ levelBlockWeight P π i u - 1) =
          z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
            (((1 - x) / Q) ^ levelCard P i *
              (Q⁻¹ ^ r *
                  Polynomial.eval Q
                    (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) +
                (Nat.card (subcodeLevel P π C (i - 1)) : ℂ)) -
              (Nat.card (subcodeLevel P π C i) : ℂ)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_Ci,
        Finset.sum_const, nsmul_eq_mul, mul_one, hCi_card]
    rw [hstep1, hfactor]
    have hm_rel : Fintype.card ι = suffixLevelCard P (i - 1) + r :=
      (suffixLevelCard_add_prefixLevelCard P (i - 1)).symm
    have hsuff_rel : suffixLevelCard P (i - 1) = suffixLevelCard P i + levelCard P i := by
      have hs := suffixLevelCard_sub_succ P (i - 1)
      rwa [Nat.sub_add_cancel hi1] at hs
    have hcoeff_A :
        z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
            (((1 - x) / Q) ^ levelCard P i * Q⁻¹ ^ r) =
          (x / (1 - x)) ^ Fintype.card ι * (macWilliamsCoeffA P π F x i * z i) := by
      have hm_sub : Fintype.card ι - suffixLevelCard P i = r + levelCard P i := by omega
      rw [macWilliamsCoeffA_def, hm_sub, hm_rel, hsuff_rel, hQdiv,
        show Q = qTransformRatio P π F x i from rfl, qTransformRatio_def, inv_div]
      simp only [div_pow, pow_add]
      field_simp [hx0, h1mx, hγ]
    have hcoeff_C :
        z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
            ((1 - x) / Q) ^ levelCard P i =
          z i * macWilliamsCoeffC P π F x i := by
      rw [macWilliamsCoeffC_def]
      ring
    calc
      z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
            (((1 - x) / Q) ^ levelCard P i *
                (Q⁻¹ ^ r *
                    Polynomial.eval Q
                      (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) +
                  (Nat.card (subcodeLevel P π C (i - 1)) : ℂ)) -
              (Nat.card (subcodeLevel P π C i) : ℂ))
          = (z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
                (((1 - x) / Q) ^ levelCard P i * Q⁻¹ ^ r)) *
              Polynomial.eval Q
                (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) +
            (z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
                ((1 - x) / Q) ^ levelCard P i) *
              (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
            z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
              (Nat.card (subcodeLevel P π C i) : ℂ) := by ring
      _ = (x / (1 - x)) ^ Fintype.card ι *
              (macWilliamsCoeffA P π F x i * z i *
                Polynomial.eval (qTransformRatio P π F x i)
                  (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i))) +
            z i * macWilliamsCoeffC P π F x i * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) -
            z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
              (Nat.card (subcodeLevel P π C i) : ℂ) := by
          rw [hcoeff_A, hcoeff_C]
          ring
  rw [hexp, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]
  simp only [mul_assoc]
  ring

/-- The auxiliary weight map `g_j = ∑_{i=j+1}^t c_i(x) z_i` for `j < t` and `0` for `j = t`. -/
noncomputable def gFun {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (z : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.Icc (j + 1) (posetHeight P), macWilliamsCoeffC P π F x i * z i

theorem gFun_def {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (z : ℕ → ℂ) :
    gFun P π F x z = fun j ↦
      ∑ i ∈ Finset.Icc (j + 1) (posetHeight P), macWilliamsCoeffC P π F x i * z i := by rfl

@[simp]
theorem gFun_apply {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (z : ℕ → ℂ) (j : ℕ) :
    gFun P π F x z j =
      ∑ i ∈ Finset.Icc (j + 1) (posetHeight P), macWilliamsCoeffC P π F x i * z i := by rfl

/-- Summation identity expressing `∑_{i=1}^t z_i c_i(x) |C_{i-1}|` as
`W_{C,(P,\pi)}(1; g_0, ..., g_t)`. -/
theorem sum_coeffC_mul_card_subcodeLevel {ι F : Type*} [Fintype ι]
    {P : PartialOrder ι} (hP : IsHierarchical P) (π : ι → ℕ) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (x : ℂ) (z : ℕ → ℂ) :
    ∑ i ∈ Finset.Icc 1 (posetHeight P),
        z i * macWilliamsCoeffC P π F x i * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) =
      leveledWeightEnumerator P π C 1 (gFun P π F x z) := by
  classical
  let L : ℕ → ℂ := fun j ↦
    Polynomial.eval 1 (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C j))
  have hcard : ∀ i ∈ Finset.Icc 1 (posetHeight P),
      (Nat.card (subcodeLevel P π C (i - 1)) : ℂ) =
        ∑ j ∈ Finset.range (posetHeight P + 1), if j < i then L j else 0 := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hit : i ≤ posetHeight P := (Finset.mem_Icc.mp hi).2
    have hz := congrArg (Int.cast (R := ℂ)) (natCard_subcodeLevel_eq_sum_eval_one hP π C (i - 1))
    simp only [Int.cast_natCast, Int.cast_sum] at hz
    have hL : ∀ j, (((levelWeightEnumerator P π C j).eval (1 : ℤ) : ℤ) : ℂ) = L j := by
      intro j
      dsimp only [L]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_one, eq_intCast]
    simp_rw [hL, Nat.sub_add_cancel hi1] at hz
    rw [hz, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc
    ∑ i ∈ Finset.Icc 1 (posetHeight P),
        z i * macWilliamsCoeffC P π F x i * (Nat.card (subcodeLevel P π C (i - 1)) : ℂ)
        = ∑ i ∈ Finset.Icc 1 (posetHeight P),
            ∑ j ∈ Finset.range (posetHeight P + 1),
              if j < i then L j * (macWilliamsCoeffC P π F x i * z i) else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hcard i hi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ j ∈ Finset.range (posetHeight P + 1),
          L j * ∑ i ∈ (Finset.Icc 1 (posetHeight P)).filter (fun i ↦ j < i),
            macWilliamsCoeffC P π F x i * z i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
    _ = ∑ j ∈ Finset.range (posetHeight P + 1), L j * gFun P π F x z j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [gFun_apply]
          congr 2
          ext i
          simp only [Finset.mem_filter, Finset.mem_Icc]
          omega
    _ = leveledWeightEnumerator P π C 1 (gFun P π F x z) :=
          (leveledWeightEnumerator_eq_sum_level hP π C 1 (gFun P π F x z)).symm

/-- The auxiliary weight map `h_j` for the subtracted subcode terms. -/
noncomputable def hFun {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (z : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j = 0 then
    ∑ i ∈ Finset.Icc 1 (posetHeight P),
      z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i
  else
    ∑ i ∈ Finset.Icc j (posetHeight P),
      z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i

theorem hFun_def {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (z : ℕ → ℂ) :
    hFun P π F x z = fun j ↦
      if j = 0 then
        ∑ i ∈ Finset.Icc 1 (posetHeight P),
          z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i
      else
        ∑ i ∈ Finset.Icc j (posetHeight P),
          z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i := by rfl

@[simp]
theorem hFun_apply {ι : Type*} [Fintype ι] (P : PartialOrder ι) (π : ι → ℕ)
    (F : Type*) (x : ℂ) (z : ℕ → ℂ) (j : ℕ) :
    hFun P π F x z j =
      if j = 0 then
        ∑ i ∈ Finset.Icc 1 (posetHeight P),
          z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i
      else
        ∑ i ∈ Finset.Icc j (posetHeight P),
          z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i := by rfl

/-- Summation identity expressing `∑_{i=1}^t z_i x^{\widehat{m_i}} q^{\widehat{b_i}} |C_i|` as
`W_{C,(P,\pi)}(1; h_0, ..., h_t)`. -/
theorem sum_term_mul_card_subcodeLevel {ι F : Type*} [Fintype ι]
    {P : PartialOrder ι} (hP : IsHierarchical P) (π : ι → ℕ) [Field F] [Finite F]
    (C : TauCeti.LinearCode F ((j : ι) × Fin (π j))) (x : ℂ) (z : ℕ → ℂ) :
    ∑ i ∈ Finset.Icc 1 (posetHeight P),
        z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
          (Nat.card (subcodeLevel P π C i) : ℂ) =
      leveledWeightEnumerator P π C 1 (hFun P π F x z) := by
  classical
  let L : ℕ → ℂ := fun j ↦
    Polynomial.eval 1 (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C j))
  have hcard : ∀ i ∈ Finset.Icc 1 (posetHeight P),
      (Nat.card (subcodeLevel P π C i) : ℂ) =
        ∑ j ∈ Finset.range (posetHeight P + 1), if j ≤ i then L j else 0 := by
    intro i hi
    have hit : i ≤ posetHeight P := (Finset.mem_Icc.mp hi).2
    have hz := congrArg (Int.cast (R := ℂ)) (natCard_subcodeLevel_eq_sum_eval_one hP π C i)
    simp only [Int.cast_natCast, Int.cast_sum] at hz
    have hL : ∀ j, (((levelWeightEnumerator P π C j).eval (1 : ℤ) : ℤ) : ℂ) = L j := by
      intro j
      dsimp only [L]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_one, eq_intCast]
    simp_rw [hL] at hz
    rw [hz, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  calc
    ∑ i ∈ Finset.Icc 1 (posetHeight P),
        z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i *
          (Nat.card (subcodeLevel P π C i) : ℂ)
        = ∑ i ∈ Finset.Icc 1 (posetHeight P),
            ∑ j ∈ Finset.range (posetHeight P + 1),
              if j ≤ i then
                L j * (z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i)
              else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hcard i hi, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
    _ = ∑ j ∈ Finset.range (posetHeight P + 1),
          L j * ∑ i ∈ (Finset.Icc 1 (posetHeight P)).filter (fun i ↦ j ≤ i),
            z i * x ^ suffixLevelCard P i * (Nat.card F : ℂ) ^ suffixLevelDim P π i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
    _ = ∑ j ∈ Finset.range (posetHeight P + 1), L j * hFun P π F x z j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hFun_apply]
          congr 1
          split_ifs with hj
          · subst hj
            congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          · congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
    _ = leveledWeightEnumerator P π C 1 (hFun P π F x z) :=
          (leveledWeightEnumerator_eq_sum_level hP π C 1 (hFun P π F x z)).symm

end SufficiencyLemmas

/-! ### 4. Main Sufficiency Theorem -/

section MainSufficiency

/-- Explicit MacWilliams-type identity for the leveled weight enumerator of the Euclidean dual
`C⊥` with respect to `(dualOrder P, π)` when `P` is hierarchical and `π` has equal block
dimensions on every level. -/
theorem leveledWeightEnumerator_euclideanDual_eq {ι F : Type*} [Fintype ι]
    {P : PartialOrder ι} (hP : IsHierarchical P) {π : ι → ℕ} (hπ : EqualLevelDims P π)
    [Field F] [Finite F] (C : TauCeti.LinearCode F ((j : ι) × Fin (π j)))
    {x : ℂ} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hxγ : ∀ i ∈ Finset.Icc 1 (posetHeight P),
      1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x ≠ 0)
    (z : ℕ → ℂ) :
    (Nat.card C : ℂ) *
        leveledWeightEnumerator (PosetBlock.dualOrder P) π (Submodule.euclideanDual C) x
          (fun k ↦ z (posetHeight P + 1 - k)) =
      (Nat.card C : ℂ) * z (posetHeight P + 1) +
        (x / (1 - x)) ^ Fintype.card ι *
          ∑ i ∈ Finset.Icc 1 (posetHeight P),
            leveledWeightEnumerator P π C (qTransformRatio P π F x i)
              (fun j ↦ if j = i then macWilliamsCoeffA P π F x i * z i else 0) +
        leveledWeightEnumerator P π C 1 (gFun P π F x z) -
        leveledWeightEnumerator P π C 1 (hFun P π F x z) := by
  classical
  obtain ⟨χ, _, hχ⟩ := exists_nontrivial_unitNormAddChar F
  have hC0 : (Nat.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hdual :
      (Nat.card C : ℂ) *
          leveledWeightEnumerator (PosetBlock.dualOrder P) π (Submodule.euclideanDual C) x
            (fun k ↦ z (posetHeight P + 1 - k)) =
        ∑ u ∈ (C : Set (((j : ι) × Fin (π j)) → F)).toFinite.toFinset,
          hadamardTransform χ (dualWeightFactor P π x z) u := by
    rw [← sum_dual_dualWeightFactor hP π C x z,
      discretePoissonSummation hχ C (dualWeightFactor P π x z), mul_inv_cancel_left₀ hC0]
  have hlevel : ∀ i ∈ Finset.Icc 1 (posetHeight P),
      leveledWeightEnumerator P π C (qTransformRatio P π F x i)
          (fun j ↦ if j = i then macWilliamsCoeffA P π F x i * z i else 0) =
        macWilliamsCoeffA P π F x i * z i *
          Polynomial.eval (qTransformRatio P π F x i)
            (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i)) := by
    intro i hi
    rw [leveledWeightEnumerator_eq_sum_level hP π C]
    have himem : i ∈ Finset.range (posetHeight P + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
    have hterm : ∀ j ∈ Finset.range (posetHeight P + 1),
        Polynomial.eval (qTransformRatio P π F x i)
            (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C j)) *
            (if j = i then macWilliamsCoeffA P π F x i * z i else 0) =
          if j = i then
            macWilliamsCoeffA P π F x i * z i *
              Polynomial.eval (qTransformRatio P π F x i)
                (Polynomial.map (Int.castRingHom ℂ) (levelWeightEnumerator P π C i))
          else 0 := by
      intro j _
      split_ifs with hji
      · subst hji; exact mul_comm _ _
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [himem]
  rw [hdual, sum_hadamardTransform_dualWeightFactor hP hπ hχ C hx0 hx1 hxγ z,
    sum_coeffC_mul_card_subcodeLevel hP π C x z, sum_term_mul_card_subcodeLevel hP π C x z]
  congr 2
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ (hlevel i hi).symm

/-- **Main sufficiency theorem**: every hierarchical poset-block space with equal block
dimensions at each level admits a MacWilliams-type identity over any finite field `F`. -/
theorem sufficient_cond (F : Type*) [Field F] [Finite F] {ι : Type*} [Fintype ι]
    {P : PartialOrder ι} {π : ι → ℕ} (hP : IsHierarchical P) (hπ : EqualLevelDims P π) :
    AdmitsMacWilliamsIdentity F P π := by
  classical
  rw [PosetBlock.admitsMacWilliamsIdentity_def]
  intro C₁ C₂ hpoly
  have hw : ∀ w,
      posetBlockWeightDistribution P π (C₁ : Set (((j : ι) × Fin (π j)) → F)) w =
        posetBlockWeightDistribution P π (C₂ : Set (((j : ι) × Fin (π j)) → F)) w :=
    (PosetBlock.posetBlockWeightPolynomial_eq_iff_weightDistribution_eq P π _ _).mp hpoly
  have hLW : ∀ i : ℕ, levelWeightEnumerator P π C₁ i = levelWeightEnumerator P π C₂ i := by
    intro i
    rw [levelWeightEnumerator_def, levelWeightEnumerator_def]
    split_ifs
    · rw [hw 0]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [hw]
  have hlev : ∀ (x' : ℂ) (y' : ℕ → ℂ),
      leveledWeightEnumerator P π C₁ x' y' = leveledWeightEnumerator P π C₂ x' y' := by
    intro x' y'
    rw [leveledWeightEnumerator_eq_sum_level hP π C₁,
      leveledWeightEnumerator_eq_sum_level hP π C₂]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hLW i]
  have hcard : Nat.card C₁ = Nat.card C₂ := Int.ofNat.inj <| by
    have hev := congrArg (fun p : Polynomial ℤ ↦ p.eval 1) hpoly
    rwa [PosetBlock.eval_one_posetBlockWeightPolynomial P π (Set.toFinite _),
      PosetBlock.eval_one_posetBlockWeightPolynomial P π (Set.toFinite _),
      Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hev
  let bad : Finset ℂ :=
    {0, 1} ∪ (Finset.Icc 1 (posetHeight P)).image
      fun i ↦ -(1 : ℂ) / ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1)
  let p₁ : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ)
    (posetBlockWeightPolynomial (PosetBlock.dualOrder P) π
      (Submodule.euclideanDual C₁ : Set (((j : ι) × Fin (π j)) → F)))
  let p₂ : Polynomial ℂ := Polynomial.map (Int.castRingHom ℂ)
    (posetBlockWeightPolynomial (PosetBlock.dualOrder P) π
      (Submodule.euclideanDual C₂ : Set (((j : ι) × Fin (π j)) → F)))
  have heval : ∀ x ∈ (bad : Set ℂ)ᶜ, Polynomial.eval x p₁ = Polynomial.eval x p₂ := by
    intro x hx
    rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image] at hx
    have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl (Or.inl h))
    have hx1 : x ≠ 1 := fun h ↦ hx (Or.inl (Or.inr h))
    have hxγ : ∀ i ∈ Finset.Icc 1 (posetHeight P),
        1 + ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x ≠ 0 := by
      intro i hi heq
      have hmul : ((Nat.card F : ℂ) ^ commonBlockDim P π i - 1) * x = -1 :=
        eq_neg_of_add_eq_zero_right heq
      have hγ0 : (Nat.card F : ℂ) ^ commonBlockDim P π i - 1 ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at hmul
        norm_num at hmul
      apply hx
      exact Or.inr ⟨i, hi, (div_eq_iff hγ0).mpr (by rw [mul_comm]; exact hmul.symm)⟩
    have h1 := leveledWeightEnumerator_euclideanDual_eq hP hπ C₁ hx0 hx1 hxγ (fun _ ↦ 1)
    have h2 := leveledWeightEnumerator_euclideanDual_eq hP hπ C₂ hx0 hx1 hxγ (fun _ ↦ 1)
    have hrhs :
        (Nat.card C₁ : ℂ) *
            leveledWeightEnumerator (PosetBlock.dualOrder P) π (Submodule.euclideanDual C₁) x
              (fun _ ↦ 1) =
          (Nat.card C₂ : ℂ) *
            leveledWeightEnumerator (PosetBlock.dualOrder P) π (Submodule.euclideanDual C₂) x
              (fun _ ↦ 1) := by
      rw [h1, h2, hcard, hlev 1, hlev 1]
      congr 2
      congr 2
      exact Finset.sum_congr rfl fun i _ ↦ hlev _ _
    rw [hcard] at hrhs
    have hC2_0 : (Nat.card C₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hle := mul_left_cancel₀ hC2_0 hrhs
    rwa [leveledWeightEnumerator_ones, leveledWeightEnumerator_ones] at hle
  have hinf : Set.Infinite {x : ℂ | Polynomial.eval x p₁ = Polynomial.eval x p₂} :=
    bad.finite_toSet.infinite_compl.mono heval
  have hp_eq : p₁ = p₂ := Polynomial.eq_of_infinite_eval_eq p₁ p₂ hinf
  exact Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective hp_eq

end MainSufficiency

end Papers.arxiv_1202_6409
