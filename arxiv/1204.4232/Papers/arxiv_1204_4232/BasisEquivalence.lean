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

public import Mathlib.Analysis.Normed.Module.Bases
public import Papers.arxiv_1204_4232.Basic
public import Papers.arxiv_1204_4232.SchauderSpectrum
public import Papers.arxiv_1204_4232.UnitarySpreads

import Papers.arxiv_1204_4232.SpectralHelpers

/-!
# Schauder Sequence Spaces, Basis Equivalence, and Completions of Sections 1–3

This module formalizes the basis-equivalence theory from Section 1 of Cao, Tian, and Hou (*Schauder
Bases and Operator Theory III: Schauder Spectrums*, `arXiv:1204.4232v1`), together with remaining
unconditional-basis and bilateral-shift statements from Proposition 3.1 and Example 2.10:

1. **Schauder sequence spaces and Arsove's theorem** (`Section 1`): the sequence space
   `schauderSequenceSpace b` associated with a Schauder basis `b`, basis equivalence
   `IsEquivalentSchauderBasis`, and Arsove's characterization
   `isEquivalentSchauderBasis_iff_exists_continuousLinearEquiv` via the Banach--Steinhaus theorem.
2. **Equivalence of Schauder operators** (`Section 1`): equivalence of `IsEquivalentSchauderOp`
   on the subtype of Schauder operators (and of `glOrbit` on `H →L[ℂ] H`), together with the
   characterization `isEquivalentSchauderOp_iff_same_basis_equiv` via equivalent bases under the
   same orthonormal basis.
3. **Completion of Proposition 3.1**: basis equivalence `isEquivalentSchauderBasis_unitaryComp`
   for unitary left-multiplication, `unitaryCompUnconditionalSchauderBasis`, and invariance of
   finite-subset projection norms (`norm_unitaryCompUnconditionalSchauderBasis_proj_eq`) and the
   unconditional basis constant (`nnnormProjBound_unitaryCompUnconditionalSchauderBasis`).
4. **Completion of Example 2.10**: injectivity (`cibwsOp_injective`), dense range
   (`cibwsOp_denseRange`), and the Schauder-operator property (`isSchauderOperator_cibwsOp`) for
   the compact injective bilateral weighted shift `cibwsOp e`.

## Main declarations

- `Papers.arxiv_1204_4232.schauderSequenceSpace`,
  `Papers.arxiv_1204_4232.IsEquivalentSchauderBasis`,
  `Papers.arxiv_1204_4232.equivalence_isEquivalentSchauderBasis`,
  `Papers.arxiv_1204_4232.isEquivalentSchauderBasis_iff_exists_continuousLinearEquiv`: sequence
  spaces, basis equivalence, and Arsove's theorem.
- `Papers.arxiv_1204_4232.equivalence_isEquivalentSchauderOp`,
  `Papers.arxiv_1204_4232.isEquivalentSchauderOp_iff_same_basis_equiv`: equivalence of Schauder
  operators and equivalence of the associated bases under an ONB.
- `Papers.arxiv_1204_4232.isEquivalentSchauderBasis_unitaryComp`,
  `Papers.arxiv_1204_4232.unitaryCompUnconditionalSchauderBasis`,
  `Papers.arxiv_1204_4232.norm_unitaryCompUnconditionalSchauderBasis_proj_eq`: unitary
  invariance of Schauder basis equivalence and unconditional projection norms.
- `Papers.arxiv_1204_4232.cibwsOp_injective`,
  `Papers.arxiv_1204_4232.cibwsOp_denseRange`,
  `Papers.arxiv_1204_4232.isSchauderOperator_cibwsOp`: injectivity, dense range, and Schauder
  property of the Example 2.10 bilateral weighted shift.

## Source correspondence

- `main.tex` (Section 1, lines 81--86, 97--103; Section 2,
  Example 2.10, lines 209--234; Section 3.1, Proposition 3.1, lines 276--282).

-/

namespace Papers.arxiv_1204_4232

open Filter Function Set Topology
open scoped ENNReal InnerProduct InnerProductSpace

public section

section SequenceSpacesAndArsove

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The *sequence space* associated with a Schauder basis `b : SchauderBasis ℂ H`, consisting of
all complex sequences `c : ℕ → ℂ` for which `∑ k ∈ Finset.range n, c k • b k` converges in norm
in `H`. -/
def schauderSequenceSpace (b : SchauderBasis ℂ H) : Submodule ℂ (ℕ → ℂ) where
  carrier :=
    {c : ℕ → ℂ | ∃ x : H, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • b k) atTop (𝓝 x)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro c₁ c₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    refine ⟨x₁ + x₂, ?_⟩
    have hsum : (fun n ↦ ∑ k ∈ Finset.range n, (c₁ + c₂) k • b k) =
        fun n ↦ (∑ k ∈ Finset.range n, c₁ k • b k) + ∑ k ∈ Finset.range n, c₂ k • b k := by
      ext n
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [hsum]
    exact hx₁.add hx₂
  smul_mem' := by
    rintro a c ⟨x, hx⟩
    refine ⟨a • x, ?_⟩
    have hsum : (fun n ↦ ∑ k ∈ Finset.range n, (a • c) k • b k) =
        fun n ↦ a • ∑ k ∈ Finset.range n, c k • b k := by
      ext n
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    rw [hsum]
    exact hx.const_smul a

lemma schauderSequenceSpace_def (b : SchauderBasis ℂ H) :
    (schauderSequenceSpace b : Set (ℕ → ℂ)) =
      {c : ℕ → ℂ | ∃ x : H, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • b k) atTop (𝓝 x)} := by
  rfl

@[simp, grind =]
lemma mem_schauderSequenceSpace_iff {b : SchauderBasis ℂ H} {c : ℕ → ℂ} :
    c ∈ schauderSequenceSpace b ↔
      ∃ x : H, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k • b k) atTop (𝓝 x) := by
  rfl

/-- Every vector `x : H` has coordinate sequence `fun k ↦ b.coord k x` in
`schauderSequenceSpace b`. -/
theorem coord_mem_schauderSequenceSpace (b : SchauderBasis ℂ H) (x : H) :
    (fun k ↦ b.coord k x) ∈ schauderSequenceSpace b := by
  rw [mem_schauderSequenceSpace_iff]
  exact ⟨x, by simpa [SchauderBasis.proj_apply] using b.tendsto_proj x⟩

/-- Two Schauder bases `b₁` and `b₂` of `H` are *equivalent* when they have the same associated
sequence space: `schauderSequenceSpace b₁ = schauderSequenceSpace b₂`. -/
def IsEquivalentSchauderBasis (b₁ b₂ : SchauderBasis ℂ H) : Prop :=
  schauderSequenceSpace b₁ = schauderSequenceSpace b₂

lemma isEquivalentSchauderBasis_def (b₁ b₂ : SchauderBasis ℂ H) :
    IsEquivalentSchauderBasis b₁ b₂ ↔ schauderSequenceSpace b₁ = schauderSequenceSpace b₂ :=
  Iff.rfl

@[simp, grind =]
lemma isEquivalentSchauderBasis_iff (b₁ b₂ : SchauderBasis ℂ H) :
    IsEquivalentSchauderBasis b₁ b₂ ↔ schauderSequenceSpace b₁ = schauderSequenceSpace b₂ :=
  Iff.rfl

/-- Equivalence of Schauder bases is an equivalence relation on `SchauderBasis ℂ H`. -/
theorem equivalence_isEquivalentSchauderBasis :
    Equivalence (IsEquivalentSchauderBasis (H := H)) where
  refl _ := rfl
  symm h := h.symm
  trans h₁₂ h₂₃ := h₁₂.trans h₂₃

/-- If a continuous linear equivalence `u : H ≃L[ℂ] H` maps `b₁ n` to `b₂ n` for all `n`, then
`b₁` and `b₂` are equivalent Schauder bases. -/
theorem isEquivalentSchauderBasis_of_continuousLinearEquiv {b₁ b₂ : SchauderBasis ℂ H}
    (u : H ≃L[ℂ] H) (hu : ∀ n : ℕ, u (b₁ n) = b₂ n) :
    IsEquivalentSchauderBasis b₁ b₂ := by
  rw [isEquivalentSchauderBasis_iff]
  ext c
  rw [mem_schauderSequenceSpace_iff, mem_schauderSequenceSpace_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    refine ⟨u x, ?_⟩
    have hcont := u.continuous.continuousAt.tendsto.comp hx
    simpa [Function.comp_def, map_sum, map_smul, hu] using hcont
  · rintro ⟨y, hy⟩
    refine ⟨u.symm y, ?_⟩
    have hcont := u.symm.continuous.continuousAt.tendsto.comp hy
    have hsymm : ∀ k : ℕ, u.symm (b₂ k) = b₁ k := fun k ↦ by
      rw [← hu k, u.symm_apply_apply]
    simpa [Function.comp_def, map_sum, map_smul, hsymm] using hcont

private lemma exists_continuousLinearMap_of_sequenceSpace_le [CompleteSpace H]
    (b₁ b₂ : SchauderBasis ℂ H) (hle : schauderSequenceSpace b₁ ≤ schauderSequenceSpace b₂) :
    ∃ Φ : H →L[ℂ] H, ∀ n : ℕ, Φ (b₁ n) = b₂ n := by
  let P : ℕ → H →L[ℂ] H := fun n ↦ ∑ k ∈ Finset.range n, (b₁.coord k).smulRight (b₂ k)
  have hP_apply : ∀ (n : ℕ) (x : H), P n x = ∑ k ∈ Finset.range n, b₁.coord k x • b₂ k := by
    intro n x
    simp [P, ContinuousLinearMap.smulRight_apply]
  have hconv : ∀ x : H, ∃ y : H, Tendsto (fun n ↦ P n x) atTop (𝓝 y) := by
    intro x
    have hc : (fun k ↦ b₁.coord k x) ∈ schauderSequenceSpace b₂ :=
      hle (coord_mem_schauderSequenceSpace b₁ x)
    rw [mem_schauderSequenceSpace_iff] at hc
    simpa only [hP_apply] using hc
  let Φfun : H → H := fun x ↦ Classical.choose (hconv x)
  have hΦ_tendsto : ∀ x : H, Tendsto (fun n ↦ P n x) atTop (𝓝 (Φfun x)) :=
    fun x ↦ Classical.choose_spec (hconv x)
  have hbdd_norm : ∃ C : ℝ, ∀ n : ℕ, ‖P n‖ ≤ C := by
    refine banach_steinhaus fun x ↦ ?_
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
      (Metric.isBounded_range_of_tendsto (fun n ↦ P n x) (hΦ_tendsto x))
    exact ⟨M, Set.forall_mem_range.mp hM⟩
  obtain ⟨C₀, hC₀⟩ := hbdd_norm
  let C : ℝ := max C₀ 0
  have hC_le : ∀ n : ℕ, ‖P n‖ ≤ C := fun n ↦ (hC₀ n).trans (le_max_left _ _)
  let Φlin : H →ₗ[ℂ] H :=
    { toFun := Φfun
      map_add' := fun x y ↦ by
        have hsum : (fun n ↦ P n (x + y)) = fun n ↦ P n x + P n y := by
          ext n; exact map_add (P n) x y
        have ht : Tendsto (fun n ↦ P n (x + y)) atTop (𝓝 (Φfun x + Φfun y)) := by
          rw [hsum]
          exact (hΦ_tendsto x).add (hΦ_tendsto y)
        exact tendsto_nhds_unique (hΦ_tendsto (x + y)) ht
      map_smul' := fun a x ↦ by
        have hsmul : (fun n ↦ P n (a • x)) = fun n ↦ a • P n x := by
          ext n; exact map_smul (P n) a x
        have ht : Tendsto (fun n ↦ P n (a • x)) atTop (𝓝 (a • Φfun x)) := by
          rw [hsmul]
          exact (hΦ_tendsto x).const_smul a
        exact tendsto_nhds_unique (hΦ_tendsto (a • x)) ht }
  let Φ : H →L[ℂ] H := LinearMap.mkContinuous Φlin C fun x ↦ by
    have hnorm_tendsto : Tendsto (fun n ↦ ‖P n x‖) atTop (𝓝 ‖Φfun x‖) :=
      continuous_norm.continuousAt.tendsto.comp (hΦ_tendsto x)
    have hle_ev : ∀ n : ℕ, ‖P n x‖ ≤ C * ‖x‖ := fun n ↦ by
      calc ‖P n x‖
          ≤ ‖P n‖ * ‖x‖ := ContinuousLinearMap.le_opNorm (P n) x
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (hC_le n) (norm_nonneg x)
    exact le_of_tendsto hnorm_tendsto (Filter.Eventually.of_forall hle_ev)
  refine ⟨Φ, fun m ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, P n (b₁ m) = b₂ m := by
    refine Filter.eventually_atTop.mpr ⟨m + 1, fun n hn ↦ ?_⟩
    rw [hP_apply]
    have hm : m ∈ Finset.range n := Finset.mem_range.mpr hn
    rw [Finset.sum_eq_single m]
    · simp only [b₁.ortho m m, Pi.single_eq_same, one_smul]
    · intro k _ hkm
      simp [b₁.ortho k m, hkm]
    · intro hnot; exact absurd hm hnot
  have hconst : Tendsto (fun n ↦ P n (b₁ m)) atTop (𝓝 (b₂ m)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique (hΦ_tendsto (b₁ m)) hconst

/-- **Arsove's Theorem**: On a complete normed space `H`, two Schauder bases `b₁` and `b₂` are
equivalent if and only if there exists a continuous linear equivalence `u : H ≃L[ℂ] H` mapping
`b₁ n` to `b₂ n` for every `n : ℕ`. -/
theorem isEquivalentSchauderBasis_iff_exists_continuousLinearEquiv [CompleteSpace H]
    (b₁ b₂ : SchauderBasis ℂ H) :
    IsEquivalentSchauderBasis b₁ b₂ ↔ ∃ u : H ≃L[ℂ] H, ∀ n : ℕ, u (b₁ n) = b₂ n := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ isEquivalentSchauderBasis_of_continuousLinearEquiv u hu⟩
  rw [isEquivalentSchauderBasis_iff] at h
  obtain ⟨Φ, hΦ⟩ := exists_continuousLinearMap_of_sequenceSpace_le b₁ b₂ (le_of_eq h)
  obtain ⟨Ψ, hΨ⟩ := exists_continuousLinearMap_of_sequenceSpace_le b₂ b₁ (le_of_eq h.symm)
  have hleft : ∀ x : H, Ψ (Φ x) = x := by
    intro x
    have hx : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, b₁.coord k x • b₁ k) atTop (𝓝 x) := by
      simpa [SchauderBasis.proj_apply] using b₁.tendsto_proj x
    have hcomp :
        Tendsto (fun n ↦ (Ψ ∘L Φ) (∑ k ∈ Finset.range n, b₁.coord k x • b₁ k)) atTop
          (𝓝 ((Ψ ∘L Φ) x)) :=
      (Ψ ∘L Φ).continuous.continuousAt.tendsto.comp hx
    have hseq : (fun n ↦ (Ψ ∘L Φ) (∑ k ∈ Finset.range n, b₁.coord k x • b₁ k)) =
        fun n ↦ ∑ k ∈ Finset.range n, b₁.coord k x • b₁ k := by
      ext n
      simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, hΦ, hΨ]
    rw [hseq] at hcomp
    exact tendsto_nhds_unique hcomp hx
  have hright : ∀ y : H, Φ (Ψ y) = y := by
    intro y
    have hy : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, b₂.coord k y • b₂ k) atTop (𝓝 y) := by
      simpa [SchauderBasis.proj_apply] using b₂.tendsto_proj y
    have hcomp :
        Tendsto (fun n ↦ (Φ ∘L Ψ) (∑ k ∈ Finset.range n, b₂.coord k y • b₂ k)) atTop
          (𝓝 ((Φ ∘L Ψ) y)) :=
      (Φ ∘L Ψ).continuous.continuousAt.tendsto.comp hy
    have hseq : (fun n ↦ (Φ ∘L Ψ) (∑ k ∈ Finset.range n, b₂.coord k y • b₂ k)) =
        fun n ↦ ∑ k ∈ Finset.range n, b₂.coord k y • b₂ k := by
      ext n
      simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul, hΨ, hΦ]
    rw [hseq] at hcomp
    exact tendsto_nhds_unique hcomp hy
  let u : H ≃L[ℂ] H :=
    { toLinearMap := Φ.toLinearMap
      invFun := Ψ
      left_inv := hleft
      right_inv := hright
      continuous_toFun := Φ.continuous
      continuous_invFun := Ψ.continuous }
  exact ⟨u, hΦ⟩

end SequenceSpacesAndArsove

section OperatorBasisEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every Schauder operator is equivalent to itself under `IsEquivalentSchauderOp`. -/
theorem isEquivalentSchauderOp_refl {T : H →L[ℂ] H} (hT : IsSchauderOperator T) :
    IsEquivalentSchauderOp T T := by
  rw [isEquivalentSchauderOp_iff]
  exact ⟨hT, hT, self_mem_glOrbit T⟩

/-- `IsEquivalentSchauderOp` is symmetric. -/
theorem isEquivalentSchauderOp_symm {T₁ T₂ : H →L[ℂ] H} (h : IsEquivalentSchauderOp T₁ T₂) :
    IsEquivalentSchauderOp T₂ T₁ := by
  rw [isEquivalentSchauderOp_iff] at h ⊢
  rcases h with ⟨hT₁, hT₂, hmem⟩
  rw [mem_glOrbit_iff] at hmem ⊢
  obtain ⟨X, hX, rfl⟩ := hmem
  obtain ⟨u, rfl⟩ := hX
  refine ⟨hT₂, hT₁, ↑u⁻¹, Units.isUnit u⁻¹, ?_⟩
  ext x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  change T₁ x = ((u⁻¹ : (H →L[ℂ] H)ˣ) * u : H →L[ℂ] H) (T₁ x)
  simp

/-- `IsEquivalentSchauderOp` is transitive. -/
theorem isEquivalentSchauderOp_trans {T₁ T₂ T₃ : H →L[ℂ] H}
    (h₁₂ : IsEquivalentSchauderOp T₁ T₂) (h₂₃ : IsEquivalentSchauderOp T₂ T₃) :
    IsEquivalentSchauderOp T₁ T₃ := by
  rw [isEquivalentSchauderOp_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ⟨hT₁, _, hmem₁₂⟩
  rcases h₂₃ with ⟨_, hT₃, hmem₂₃⟩
  rw [mem_glOrbit_iff] at hmem₁₂ hmem₂₃ ⊢
  obtain ⟨X, hX, rfl⟩ := hmem₁₂
  obtain ⟨Y, hY, rfl⟩ := hmem₂₃
  refine ⟨hT₁, hT₃, Y ∘L X, ?_, ?_⟩
  · change IsUnit (Y * X)
    exact hY.mul hX
  · ext x; simp [ContinuousLinearMap.comp_apply]

/-- Membership in `GL(H)`-orbits (`T₂ ∈ glOrbit T₁`) is an equivalence relation on `H →L[ℂ] H`. -/
theorem equivalence_mem_glOrbit :
    Equivalence (fun T₁ T₂ : H →L[ℂ] H ↦ T₂ ∈ glOrbit T₁) where
  refl T := self_mem_glOrbit T
  symm h := by
    rw [mem_glOrbit_iff] at h ⊢
    obtain ⟨X, hX, rfl⟩ := h
    obtain ⟨u, rfl⟩ := hX
    refine ⟨↑u⁻¹, Units.isUnit u⁻¹, ?_⟩
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change _ = ((u⁻¹ : (H →L[ℂ] H)ˣ) * u : H →L[ℂ] H) _
    simp
  trans h₁₂ h₂₃ := by
    rw [mem_glOrbit_iff] at h₁₂ h₂₃ ⊢
    obtain ⟨X, hX, rfl⟩ := h₁₂
    obtain ⟨Y, hY, rfl⟩ := h₂₃
    refine ⟨Y ∘L X, ?_, ?_⟩
    · change IsUnit (Y * X)
      exact hY.mul hX
    · ext x; simp [ContinuousLinearMap.comp_apply]

/-- Equivalence of Schauder operators is an equivalence relation on the subtype of Schauder
operators `{T : H →L[ℂ] H // IsSchauderOperator T}`. -/
theorem equivalence_isEquivalentSchauderOp :
    Equivalence
      (fun T₁ T₂ : {T : H →L[ℂ] H // IsSchauderOperator T} ↦
        IsEquivalentSchauderOp T₁.1 T₂.1) where
  refl T := isEquivalentSchauderOp_refl T.2
  symm h := isEquivalentSchauderOp_symm h
  trans h₁₂ h₂₃ := isEquivalentSchauderOp_trans h₁₂ h₂₃

private def unitToCLE (u : (H →L[ℂ] H)ˣ) : H ≃L[ℂ] H where
  toLinearMap := (u : H →L[ℂ] H).toLinearMap
  invFun := (↑u⁻¹ : H →L[ℂ] H)
  left_inv x := by
    change ((u⁻¹ : (H →L[ℂ] H)ˣ) * u : H →L[ℂ] H) x = x
    simp
  right_inv x := by
    change ((u : (H →L[ℂ] H)ˣ) * u⁻¹ : H →L[ℂ] H) x = x
    simp
  continuous_toFun := (u : H →L[ℂ] H).continuous
  continuous_invFun := (↑u⁻¹ : H →L[ℂ] H).continuous

/-- Two operators `T₁` and `T₂` on a complete Hilbert space `H` are equivalent Schauder operators
if and only if there exists an orthonormal basis `e : HilbertBasis ℕ ℂ H` under which `T₁ ∘ e`
and `T₂ ∘ e` form equivalent Schauder bases. -/
theorem isEquivalentSchauderOp_iff_same_basis_equiv [CompleteSpace H] (T₁ T₂ : H →L[ℂ] H) :
    IsEquivalentSchauderOp T₁ T₂ ↔
      ∃ (e : HilbertBasis ℕ ℂ H) (b₁ b₂ : SchauderBasis ℂ H),
        (∀ n : ℕ, b₁ n = T₁ (e n)) ∧
        (∀ n : ℕ, b₂ n = T₂ (e n)) ∧
        IsEquivalentSchauderBasis b₁ b₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [isEquivalentSchauderOp_iff] at h
    rcases h with ⟨hT₁, _, hmem⟩
    rw [isSchauderOperator_iff] at hT₁
    obtain ⟨e, b₁, hb₁⟩ := hT₁
    rw [mem_glOrbit_iff] at hmem
    obtain ⟨X, hX, hT₂⟩ := hmem
    obtain ⟨u, rfl⟩ := hX
    let uCLE : H ≃L[ℂ] H := unitToCLE u
    let b₂ : SchauderBasis ℂ H :=
      { basis := fun n ↦ uCLE (b₁ n)
        coord := fun n ↦ (b₁.coord n).comp uCLE.symm.toContinuousLinearMap
        ortho := fun i j ↦ by simp [b₁.ortho]
        expansion := fun x ↦ by
          have hx := (uCLE : H →L[ℂ] H).hasSum (b₁.expansion (uCLE.symm x))
          simpa [ContinuousLinearMap.comp_apply, map_smul, uCLE.apply_symm_apply] using hx }
    refine ⟨e, b₁, b₂, hb₁, fun n ↦ ?_, ?_⟩
    · change uCLE (b₁ n) = T₂ (e n)
      rw [hb₁ n, hT₂, ContinuousLinearMap.comp_apply]
      rfl
    · exact isEquivalentSchauderBasis_of_continuousLinearEquiv uCLE fun _ ↦ rfl
  · rintro ⟨e, b₁, b₂, hb₁, hb₂, hequiv⟩
    have hT₁ : IsSchauderOperator T₁ := by
      rw [isSchauderOperator_iff]
      exact ⟨e, b₁, hb₁⟩
    have hT₂ : IsSchauderOperator T₂ := by
      rw [isSchauderOperator_iff]
      exact ⟨e, b₂, hb₂⟩
    obtain ⟨u, hu⟩ := (isEquivalentSchauderBasis_iff_exists_continuousLinearEquiv b₁ b₂).mp hequiv
    let X : H →L[ℂ] H := u.toContinuousLinearMap
    have hX : IsUnit X := ⟨u.toUnit, rfl⟩
    have hcomp : T₂ = X ∘L T₁ := by
      refine clm_ext_hilbertBasis e fun n ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ← hb₁ n, ← hb₂ n]
      exact (hu n).symm
    rw [isEquivalentSchauderOp_iff]
    exact ⟨hT₁, hT₂, mem_glOrbit_iff.mpr ⟨X, hX, hcomp⟩⟩

/-- If `e` is an orthonormal basis such that `T₁ ∘ e = b₁` and `T₂ ∘ e = b₂` are Schauder bases,
then `T₁` and `T₂` are equivalent Schauder operators if and only if `b₁` and `b₂` are equivalent
Schauder bases. -/
theorem isEquivalentSchauderOp_iff_isEquivalentSchauderBasis_of_basis [CompleteSpace H]
    {T₁ T₂ : H →L[ℂ] H} (e : HilbertBasis ℕ ℂ H) {b₁ b₂ : SchauderBasis ℂ H}
    (hb₁ : ∀ n : ℕ, b₁ n = T₁ (e n)) (hb₂ : ∀ n : ℕ, b₂ n = T₂ (e n)) :
    IsEquivalentSchauderOp T₁ T₂ ↔ IsEquivalentSchauderBasis b₁ b₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (isEquivalentSchauderOp_iff_same_basis_equiv T₁ T₂).mpr ⟨e, b₁, b₂, hb₁, hb₂, h⟩⟩
  rw [isEquivalentSchauderOp_iff] at h
  rcases h with ⟨_, _, hmem⟩
  rw [mem_glOrbit_iff] at hmem
  obtain ⟨X, hX, hT₂⟩ := hmem
  obtain ⟨u, rfl⟩ := hX
  let uCLE : H ≃L[ℂ] H := unitToCLE u
  refine isEquivalentSchauderBasis_of_continuousLinearEquiv uCLE fun n ↦ ?_
  change (u : H →L[ℂ] H) (b₁ n) = b₂ n
  rw [hb₁ n, hb₂ n, hT₂, ContinuousLinearMap.comp_apply]

end OperatorBasisEquivalence

section Proposition31Completion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma unitary_adjoint_apply_apply' {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (x : H) : (U†) (U x) = x := by
  have hmul : (star U * U : H →L[ℂ] H) x = (1 : H →L[ℂ] H) x :=
    DFunLike.congr_fun (Unitary.mem_iff.mp hU).1 x
  simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hmul

private lemma unitary_apply_adjoint_apply' {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (x : H) : U ((U†) x) = x := by
  have hmul : (U * star U : H →L[ℂ] H) x = (1 : H →L[ℂ] H) x :=
    DFunLike.congr_fun (Unitary.mem_iff.mp hU).2 x
  simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hmul

private lemma norm_unitary_apply' {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) (x : H) :
    ‖U x‖ = ‖x‖ := by
  have hℂ : ⟪U x, U x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, unitary_adjoint_apply_apply' hU]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hℂ
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast hℂ
  nlinarith [norm_nonneg (U x), norm_nonneg x]

private lemma norm_unitary_conj_eq' {U P : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖U ∘L P ∘L U†‖ = ‖P‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, norm_unitary_apply' hU]
    calc ‖P ((U†) x)‖
        ≤ ‖P‖ * ‖(U†) x‖ := ContinuousLinearMap.le_opNorm P _
      _ = ‖P‖ * ‖U ((U†) x)‖ := by rw [norm_unitary_apply' hU]
      _ = ‖P‖ * ‖x‖ := by rw [unitary_apply_adjoint_apply' hU]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (U ∘L P ∘L U†)) fun y ↦ ?_
    have hy : P y = (U†) ((U ∘L P ∘L U†) (U y)) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        unitary_adjoint_apply_apply' hU, unitary_adjoint_apply_apply' hU]
    calc ‖P y‖
        = ‖(U†) ((U ∘L P ∘L U†) (U y))‖ := by rw [hy]
      _ = ‖U ((U†) ((U ∘L P ∘L U†) (U y)))‖ := (norm_unitary_apply' hU _).symm
      _ = ‖(U ∘L P ∘L U†) (U y)‖ := by rw [unitary_apply_adjoint_apply' hU]
      _ ≤ ‖U ∘L P ∘L U†‖ * ‖U y‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖U ∘L P ∘L U†‖ * ‖y‖ := by rw [norm_unitary_apply' hU]

/-- **Proposition 3.1 (Basis Equivalence)**: Left-multiplying a Schauder basis `b` by a unitary
operator `U` yields an equivalent Schauder basis `unitaryCompSchauderBasis hU b`. -/
theorem isEquivalentSchauderBasis_unitaryComp {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (b : SchauderBasis ℂ H) :
    IsEquivalentSchauderBasis b (unitaryCompSchauderBasis hU b) := by
  let uCLE : H ≃L[ℂ] H :=
    { toLinearMap := U.toLinearMap
      invFun := U†
      left_inv := unitary_adjoint_apply_apply' hU
      right_inv := unitary_apply_adjoint_apply' hU
      continuous_toFun := U.continuous
      continuous_invFun := (U†).continuous }
  exact isEquivalentSchauderBasis_of_continuousLinearEquiv uCLE fun n ↦ by
    change U (b n) = (unitaryCompSchauderBasis hU b) n
    rw [unitaryCompSchauderBasis_apply]

/-- Left-multiplying an unconditional Schauder basis `u` by a unitary operator `U` produces an
unconditional Schauder basis `i ↦ U (u i)` with coordinate functionals `i ↦ (u.coord i).comp U†`.
-/
noncomputable def unitaryCompUnconditionalSchauderBasis {β : Type*} {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (u : UnconditionalSchauderBasis β ℂ H) :
    UnconditionalSchauderBasis β ℂ H where
  basis := fun i ↦ U (u i)
  coord := fun i ↦ (u.coord i).comp (U†)
  ortho := fun i j ↦ by
    simp [ContinuousLinearMap.comp_apply, unitary_adjoint_apply_apply' hU, u.ortho]
  expansion := fun x ↦ by
    have hexp := U.hasSum (u.expansion ((U†) x))
    simpa [ContinuousLinearMap.comp_apply, map_smul, unitary_apply_adjoint_apply' hU] using hexp

@[simp]
theorem unitaryCompUnconditionalSchauderBasis_apply {β : Type*} {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (u : UnconditionalSchauderBasis β ℂ H) (i : β) :
    (unitaryCompUnconditionalSchauderBasis hU u) i = U (u i) := by
  rfl

@[simp]
theorem unitaryCompUnconditionalSchauderBasis_coord {β : Type*} {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (u : UnconditionalSchauderBasis β ℂ H) (i : β) :
    (unitaryCompUnconditionalSchauderBasis hU u).coord i = (u.coord i).comp (U†) := by
  rfl

/-- The finite-subset projection `proj F` of `unitaryCompUnconditionalSchauderBasis hU u` is
`U ∘L u.proj F ∘L U†`. -/
theorem unitaryCompUnconditionalSchauderBasis_proj_eq {β : Type*} {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (u : UnconditionalSchauderBasis β ℂ H) (F : Finset β) :
    (unitaryCompUnconditionalSchauderBasis hU u).proj F = U ∘L u.proj F ∘L U† := by
  ext x
  simp [GeneralSchauderBasis.proj_apply, map_sum, map_smul]

/-- **Proposition 3.1 (Unconditional Projection Norms)**: Unitary left-multiplication preserves
all finite-subset projection norms `‖u.proj F‖` of an unconditional Schauder basis `u`. -/
theorem norm_unitaryCompUnconditionalSchauderBasis_proj_eq {β : Type*} {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (u : UnconditionalSchauderBasis β ℂ H) (F : Finset β) :
    ‖(unitaryCompUnconditionalSchauderBasis hU u).proj F‖ = ‖u.proj F‖ := by
  rw [unitaryCompUnconditionalSchauderBasis_proj_eq]
  exact norm_unitary_conj_eq' hU

/-- **Proposition 3.1 (Unconditional Basis Constant)**: Unitary left-multiplication preserves
`UnconditionalSchauderBasis.nnNormProjBound`. -/
theorem nnnormProjBound_unitaryCompUnconditionalSchauderBasis {β : Type*} {U : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (u : UnconditionalSchauderBasis β ℂ H) :
    (unitaryCompUnconditionalSchauderBasis hU u).nnNormProjBound = u.nnNormProjBound := by
  simp only [UnconditionalSchauderBasis.nnNormProjBound]
  congr 1
  ext F
  exact norm_unitaryCompUnconditionalSchauderBasis_proj_eq hU u F

end Proposition31Completion

section Example29CIBWSCompletion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma cibwsWeights_ne_zero' (n : ℕ) : cibwsWeights n ≠ 0 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, cibwsWeights_apply_two_mul]
    have hne : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : k + 2 ≠ 0)
    exact div_ne_zero one_ne_zero hne
  · rw [cibwsWeights_apply_two_mul_add_one]
    have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    exact div_ne_zero one_ne_zero hne

/-- The compact bilateral weighted shift `cibwsOp e` of Example 2.10 is injective. -/
theorem cibwsOp_injective [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) :
    Function.Injective (cibwsOp e) := by
  rw [cibwsOp_def]
  have hperm_inj : Function.Injective (permOp e cibwsPerm) := by
    let U := permOp e cibwsPerm
    have hU : U ∈ unitary (H →L[ℂ] H) := permOp_mem_unitary e cibwsPerm
    intro x y hxy
    have h1 : (U†) (U x) = (U†) (U y) := congrArg (U†) hxy
    rwa [unitary_adjoint_apply_apply' hU, unitary_adjoint_apply_apply' hU] at h1
  have hdiag_inj : Function.Injective (diagOp e cibwsWeights cibwsWeights_bdd) := by
    have h0 : (0 : ℂ) ∉ (diagOp e cibwsWeights cibwsWeights_bdd).pointSpectrum ℂ := by
      rw [pointSpectrum_diagOp]
      rintro ⟨n, hn⟩
      exact cibwsWeights_ne_zero' n hn
    have hneg :=
      (injective_sub_smul_iff_not_mem_pointSpectrum
        (T := diagOp e cibwsWeights cibwsWeights_bdd) (μ := 0)).mpr h0
    have hsub :
        (0 : ℂ) • (1 : H →L[ℂ] H) - diagOp e cibwsWeights cibwsWeights_bdd =
          -diagOp e cibwsWeights cibwsWeights_bdd := by simp
    rw [hsub] at hneg
    intro x y hxy
    exact hneg (by simp [hxy])
  exact hperm_inj.comp hdiag_inj

/-- The compact injective bilateral weighted shift `cibwsOp e` of Example 2.10 has dense
range. -/
theorem cibwsOp_denseRange [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) :
    DenseRange (cibwsOp e) := by
  have hsub : Set.range (e : ℕ → H) ⊆ Set.range (cibwsOp e) := by
    rintro _ ⟨n, rfl⟩
    let m : ℕ := cibwsPerm.symm n
    refine ⟨(cibwsWeights m)⁻¹ • e m, ?_⟩
    rw [map_smul, cibwsOp_apply_basis, smul_smul, inv_mul_cancel₀ (cibwsWeights_ne_zero' m),
      one_smul, Equiv.apply_symm_apply]
  have hspan : Submodule.span ℂ (Set.range (e : ℕ → H)) ≤ (cibwsOp e).range :=
    Submodule.span_le.mpr fun x hx ↦ hsub hx
  have htop : (cibwsOp e).range.topologicalClosure = ⊤ :=
    top_unique (e.dense_span.symm.le.trans (Submodule.topologicalClosure_mono hspan))
  rw [denseRange_iff_closure_range]
  have hclo : closure (Set.range (cibwsOp e)) =
      ((cibwsOp e).range.topologicalClosure : Set H) := by
    simp [Submodule.topologicalClosure_coe, LinearMap.coe_range]
  rw [hclo, htop, Submodule.top_coe]

/-- The compact injective bilateral weighted shift `cibwsOp e` of Example 2.10 is a
Schauder operator on any separable infinite-dimensional complex Hilbert space. -/
theorem isSchauderOperator_cibwsOp [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hinf : ¬ FiniteDimensional ℂ H) (e : HilbertBasis ℕ ℂ H) :
    IsSchauderOperator (cibwsOp e) :=
  isSchauderOperator_of_injective_denseRange hinf (cibwsOp_injective e) (cibwsOp_denseRange e)

end Example29CIBWSCompletion

end

end Papers.arxiv_1204_4232
