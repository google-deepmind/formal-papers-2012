module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Operator Covariant
   Transform and Local Principle", arXiv:1201.1749 (v1), https://arxiv.org/abs/1201.1749, DOI:
   https://doi.org/10.1088/1751-8113/45/24/244022. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1749.InverseSynthesis

/-!
# Intertwining and Counterexample for Inverse Covariant Operator Synthesis `ℳ`

This module formalizes two results for `normalizedSynthesisSlice` (Section 4,
`\label{sec:local-invar}`, lines 728–733 of Vladimir V. Kisil, *Operator Covariant Transform and
Local Principle*, `arXiv:1201.1749v1`):

1. **Intertwining with `leftRegularAction` and `doubleOpRep`**: translating an operator field
   `A_field` by `leftRegularAction h₀` and conjugating values by `doubleOpRep h₀ h₀`
   (`opFieldAct h₀ A_field`) shifts the scale by `h₀.fst⁻¹` and conjugates the matrix element by
   `semidirectLpRep h₀⁻¹` (`normalizedSynthesisSlice_doubleOpRep_leftRegularAction` and
   `tendsto_normalizedSynthesisSlice_doubleOpRep_leftRegularAction`, plus scalar specialization
   `normalizedSynthesisSlice_leftRegularAction_smul_one` and
   `tendsto_normalizedSynthesisSlice_leftRegularAction_smul_one`).
2. **Refutation of synthesis `ℳ` on `hilbertOp1DEuclid`**: for `F_e = euclidClosedUnitBall 1`
   and `L²` indicators `hilbertCounterexampleLeft` (`[0, 1]`) and `hilbertCounterexampleRight`
   (`[2, 3]`), every compressed matrix element vanishes for `t < 1 / 2`
   (`normalizedSynthesisSlice_hilbertOp1DEuclid_eq_zero`,
   `tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid_zero`), whereas
   `inner_hilbertOp1DEuclid_ne_zero` proves `⟨ψ, H f⟩ ≠ 0`
   (`not_tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology InnerProductSpace

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### 1. Intertwining of `normalizedSynthesisSlice` with `leftRegularAction` and `doubleOpRep` -/

section SynthesisIntertwining

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

local notation "μG" => HomogeneousGroup.haarMeasure G
local notation "ρL2" => semidirectLpRep (E := ℂ) (G := G) (p := 2) (𝕜 := ℂ)

private theorem inv_mul_semidirect_eq (t₀ : PosReal) (g₀ : G) (t : PosReal) (g : G) :
    (⟨t₀, g₀⟩ : HomogeneousSemidirect G)⁻¹ * ⟨t, g⟩ =
      ⟨t₀⁻¹ * t, HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)⟩ := by
  ext
  · rfl
  · simp only [HomogeneousSemidirect.mul_snd, HomogeneousSemidirect.inv_fst_val,
      HomogeneousSemidirect.inv_snd, ← HomogeneousGroup.dilation_mul (inv_pos.mpr t₀.pos)]

private theorem tendsto_mul_left_nhdsGT_zero' {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  nth_rw 1 [← comap_mulLeft_nhdsGT_zero hc]; exact tendsto_comap

/-- Left action of `h₀` on an operator field `A_field : HomogeneousSemidirect G → B(L²(G))`
combining `leftRegularAction h₀` with diagonal conjugation `doubleOpRep h₀ h₀`. -/
@[expose] noncomputable def opFieldAct (h₀ : HomogeneousSemidirect G)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (h : HomogeneousSemidirect G) : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG :=
  doubleOpRep h₀ h₀ (CovariantTransform.leftRegularAction h₀ A_field h)

/-- Definitional unfolding of `opFieldAct`. -/
theorem opFieldAct_def (h₀ : HomogeneousSemidirect G)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) :
    opFieldAct h₀ A_field =
      fun h ↦ doubleOpRep h₀ h₀ (CovariantTransform.leftRegularAction h₀ A_field h) := rfl

/-- Pointwise evaluation of `opFieldAct`. -/
@[simp, grind =]
theorem opFieldAct_apply (h₀ : HomogeneousSemidirect G)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (h : HomogeneousSemidirect G) :
    opFieldAct h₀ A_field h = doubleOpRep h₀ h₀ (A_field (h₀⁻¹ * h)) := rfl

/-- Intertwining of `fiducialAction` with left translation `(h₀ * k)` and `doubleOpRep h₀ h₀`. -/
theorem fiducialAction_mul_doubleOpRep (F_e : Set G) (hFe : MeasurableSet F_e)
    (h₀ k : HomogeneousSemidirect G) (C : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) :
    fiducialAction F_e hFe (h₀ * k) (doubleOpRep h₀ h₀ C) =
      doubleOpRep h₀ h₀ (fiducialAction F_e hFe k C) := by
  rw [fiducialAction_eq_doubleOpRep F_e hFe (h₀ * k),
    fiducialAction_eq_doubleOpRep F_e hFe k, mul_inv_rev,
    doubleOpRep_mul k⁻¹ k⁻¹ h₀⁻¹ h₀⁻¹, ← doubleOpRep_mul h₀⁻¹ h₀⁻¹ h₀ h₀,
    inv_mul_cancel, doubleOpRep_one_one, ← doubleOpRep_mul h₀ h₀ k k]

/-- Matrix elements of `doubleOpRep h₀ h₀ B` intertwine by `semidirectLpRep h₀⁻¹`. -/
theorem inner_doubleOpRep_diag (h₀ : HomogeneousSemidirect G)
    (B : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) (f ψ : Lp ℂ 2 μG) :
    inner ℂ ψ (doubleOpRep h₀ h₀ B f) = inner ℂ (ρL2 h₀⁻¹ ψ) (B (ρL2 h₀⁻¹ f)) := by
  rw [doubleOpRep_apply]
  have hunit := (ρL2 h₀).inner_map_map (ρL2 h₀⁻¹ ψ) (B (ρL2 h₀⁻¹ f))
  have hψ : ρL2 h₀ (ρL2 h₀⁻¹ ψ) = ψ := by
    rw [← semidirectLpRep_mul_apply, mul_inv_cancel, semidirectLpRep_one]; rfl
  rw [← hunit, hψ]

/-- Unweighted synthesis slice scales by `h₀.fst.val ^ homDim G` under `opFieldAct h₀`. -/
theorem unweightedSynthesisSlice_opFieldAct (F_e : Set G) (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (h₀ : HomogeneousSemidirect G) (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    unweightedSynthesisSlice F_e hFe
        (fun h ↦ doubleOpRep h₀ h₀ (CovariantTransform.leftRegularAction h₀ A_field h)) t f ψ =
      ((h₀.fst.val ^ HomogeneousGroup.homDim G : ℝ) : ℂ) *
        unweightedSynthesisSlice F_e hFe A_field (h₀.fst⁻¹ * t) (ρL2 h₀⁻¹ f) (ρL2 h₀⁻¹ ψ) := by
  obtain ⟨t₀, g₀, rfl⟩ : ∃ t₀ g₀, h₀ = ⟨t₀, g₀⟩ := ⟨h₀.fst, h₀.snd, rfl⟩
  let φ : G → ℂ := fun u ↦ inner ℂ (ρL2 (⟨t₀, g₀⟩ : HomogeneousSemidirect G)⁻¹ ψ)
    (fiducialAction F_e hFe ⟨t₀⁻¹ * t, u⟩ (A_field ⟨t₀⁻¹ * t, u⟩)
      (ρL2 (⟨t₀, g₀⟩ : HomogeneousSemidirect G)⁻¹ f))
  have hintegrand : ∀ g : G,
      inner ℂ ψ (fiducialAction F_e hFe ⟨t, g⟩
        (doubleOpRep (⟨t₀, g₀⟩ : HomogeneousSemidirect G) ⟨t₀, g₀⟩
          (CovariantTransform.leftRegularAction (⟨t₀, g₀⟩ : HomogeneousSemidirect G) A_field
            ⟨t, g⟩)) f) =
      φ (HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)) := fun g ↦ by
    have hact : fiducialAction (E := ℂ) (G := G) (p := 2) (𝕜 := ℂ) F_e hFe ⟨t, g⟩ =
        fiducialAction F_e hFe (⟨t₀, g₀⟩ * ((⟨t₀, g₀⟩ : HomogeneousSemidirect G)⁻¹ * ⟨t, g⟩)) := by
      rw [mul_inv_cancel_left]
    rw [CovariantTransform.leftRegularAction_apply, hact, fiducialAction_mul_doubleOpRep,
      inner_doubleOpRep_diag, inv_mul_semidirect_eq]
  change (∫ g : G, _ ∂μG) = ((t₀.val ^ HomogeneousGroup.homDim G : ℝ) : ℂ) * ∫ u : G, φ u ∂μG
  simp_rw [hintegrand]
  have h1 : (∫ g : G, φ (HomogeneousGroup.dilation t₀.val⁻¹ (g₀⁻¹ * g)) ∂μG) =
      ∫ z : G, φ (HomogeneousGroup.dilation t₀.val⁻¹ z) ∂μG :=
    (measurePreserving_mul_left μG g₀⁻¹).integral_comp
      (Homeomorph.mulLeft g₀⁻¹).measurableEmbedding
      (fun z : G ↦ φ (HomogeneousGroup.dilation t₀.val⁻¹ z))
  rw [h1, HomogeneousGroup.integral_comp_dilation (inv_pos.mpr t₀.pos) φ,
    Real.inv_rpow t₀.pos.le, Real.rpow_neg t₀.pos.le, inv_inv, Complex.real_smul]

/-- **General operator-field intertwining of `normalizedSynthesisSlice`**:
applying `leftRegularAction h₀` together with diagonal conjugation `doubleOpRep h₀ h₀` shifts
the scale `t` to `h₀.fst⁻¹ * t` and conjugates the vectors by `semidirectLpRep h₀⁻¹`. -/
theorem normalizedSynthesisSlice_doubleOpRep_leftRegularAction (F_e : Set G)
    (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (h₀ : HomogeneousSemidirect G) (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    normalizedSynthesisSlice F_e hFe
        (fun h ↦ doubleOpRep h₀ h₀ (CovariantTransform.leftRegularAction h₀ A_field h)) t f ψ =
      normalizedSynthesisSlice F_e hFe A_field (h₀.fst⁻¹ * t) (ρL2 h₀⁻¹ f) (ρL2 h₀⁻¹ ψ) := by
  change (((t.val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ)) *
      unweightedSynthesisSlice F_e hFe
        (fun h ↦ doubleOpRep h₀ h₀ (CovariantTransform.leftRegularAction h₀ A_field h)) t f ψ =
    ((((h₀.fst⁻¹ * t).val ^ (-HomogeneousGroup.homDim G) * ((μG F_e).toReal)⁻¹ : ℝ) : ℂ)) *
      unweightedSynthesisSlice F_e hFe A_field (h₀.fst⁻¹ * t) (ρL2 h₀⁻¹ f) (ρL2 h₀⁻¹ ψ)
  rw [unweightedSynthesisSlice_opFieldAct, ← mul_assoc]; congr 1; norm_cast
  have hmul_val : (h₀.fst⁻¹ * t).val = h₀.fst.val⁻¹ * t.val := rfl
  rw [hmul_val, Real.mul_rpow (inv_nonneg.mpr h₀.fst.pos.le) t.pos.le,
    Real.inv_rpow h₀.fst.pos.le, Real.rpow_neg h₀.fst.pos.le, inv_inv]; ring

/-- Limit covariance corollary for `normalizedSynthesisSlice` on general operator fields. -/
theorem tendsto_normalizedSynthesisSlice_doubleOpRep_leftRegularAction (F_e : Set G)
    (hFe : MeasurableSet F_e)
    (A_field : HomogeneousSemidirect G → (Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG))
    (h₀ : HomogeneousSemidirect G) (M_A : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) (f ψ : Lp ℂ 2 μG)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalizedSynthesisSlice F_e hFe A_field ⟨t, ht⟩ (ρL2 h₀⁻¹ f) (ρL2 h₀⁻¹ ψ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℂ (ρL2 h₀⁻¹ ψ) (M_A (ρL2 h₀⁻¹ f))))) :
    Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalizedSynthesisSlice F_e hFe
          (fun h ↦ doubleOpRep h₀ h₀ (CovariantTransform.leftRegularAction h₀ A_field h))
          ⟨t, ht⟩ f ψ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℂ ψ (doubleOpRep h₀ h₀ M_A f))) := by
  rw [inner_doubleOpRep_diag]
  refine (hlim.comp (tendsto_mul_left_nhdsGT_zero' (inv_pos.mpr h₀.fst.pos))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : 0 < h₀.fst.val⁻¹ * t := mul_pos (inv_pos.mpr h₀.fst.pos) ht
  dsimp only [Function.comp_apply]; simp only [ht, ht', ↓reduceDIte]
  rw [normalizedSynthesisSlice_doubleOpRep_leftRegularAction,
    show h₀.fst⁻¹ * ⟨t, ht⟩ = ⟨h₀.fst.val⁻¹ * t, ht'⟩ from PosReal.ext rfl]

/-- Scalar multiples of the identity operator are invariant under diagonal `doubleOpRep h₀ h₀`. -/
@[simp]
theorem doubleOpRep_smul_one (h₀ : HomogeneousSemidirect G) (c : ℂ) :
    doubleOpRep h₀ h₀ (c • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) =
      c • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) := by
  ext1 f; rw [doubleOpRep_apply, smul_apply, one_apply_eq_self, map_smul,
    ← semidirectLpRep_mul_apply, mul_inv_cancel, semidirectLpRep_one]; rfl

/-- **Scalar-field intertwining of `normalizedSynthesisSlice`**: for a scalar field
`Φ : HomogeneousSemidirect G → ℂ`, translating `Φ` by `leftRegularAction h₀` shifts `t` to
`h₀.fst⁻¹ * t` and conjugates the vectors by `semidirectLpRep h₀⁻¹`. -/
theorem normalizedSynthesisSlice_leftRegularAction_smul_one (F_e : Set G)
    (hFe : MeasurableSet F_e) (Φ : HomogeneousSemidirect G → ℂ)
    (h₀ : HomogeneousSemidirect G) (t : PosReal) (f ψ : Lp ℂ 2 μG) :
    normalizedSynthesisSlice F_e hFe
        (fun h ↦ (CovariantTransform.leftRegularAction h₀ Φ h) •
          (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) t f ψ =
      normalizedSynthesisSlice F_e hFe
        (fun h ↦ Φ h • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) (h₀.fst⁻¹ * t)
        (ρL2 h₀⁻¹ f) (ρL2 h₀⁻¹ ψ) := by
  have hfield : (fun h ↦ (CovariantTransform.leftRegularAction h₀ Φ h) •
        (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) =
      fun h ↦ doubleOpRep h₀ h₀ (CovariantTransform.leftRegularAction h₀
        (fun k ↦ Φ k • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) h) := by
    ext1 h; exact (doubleOpRep_smul_one h₀ (CovariantTransform.leftRegularAction h₀ Φ h)).symm
  rw [hfield]
  exact normalizedSynthesisSlice_doubleOpRep_leftRegularAction F_e hFe
    (fun k ↦ Φ k • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) h₀ t f ψ

/-- Limit covariance corollary for `normalizedSynthesisSlice` on scalar operator fields
`Φ h • 1`. -/
theorem tendsto_normalizedSynthesisSlice_leftRegularAction_smul_one (F_e : Set G)
    (hFe : MeasurableSet F_e) (Φ : HomogeneousSemidirect G → ℂ)
    (h₀ : HomogeneousSemidirect G) (M_Φ : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG) (f ψ : Lp ℂ 2 μG)
    (hlim : Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalizedSynthesisSlice F_e hFe
          (fun h ↦ Φ h • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) ⟨t, ht⟩
          (ρL2 h₀⁻¹ f) (ρL2 h₀⁻¹ ψ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℂ (ρL2 h₀⁻¹ ψ) (M_Φ (ρL2 h₀⁻¹ f))))) :
    Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalizedSynthesisSlice F_e hFe
          (fun h ↦ (CovariantTransform.leftRegularAction h₀ Φ h) •
            (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) ⟨t, ht⟩ f ψ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℂ ψ (doubleOpRep h₀ h₀ M_Φ f))) := by
  have hlim' := tendsto_normalizedSynthesisSlice_doubleOpRep_leftRegularAction F_e hFe
    (fun k ↦ Φ k • (1 : Lp ℂ 2 μG →L[ℂ] Lp ℂ 2 μG)) h₀ M_Φ f ψ hlim
  refine hlim'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [ht, ↓reduceDIte]; symm; congr 2; ext1 h
  exact (doubleOpRep_smul_one h₀ (CovariantTransform.leftRegularAction h₀ Φ h)).symm

end SynthesisIntertwining

/-! ### 2. Refutation of normalized synthesis `ℳ` on the 1D Hilbert transform -/

section HilbertSynthesisRefutation

local notation "R1" => Multiplicative (Fin 1 → ℝ)
local notation "μR1" => HomogeneousGroup.haarMeasure (Multiplicative (Fin 1 → ℝ))

/-- Indicator of `[0, 1]` transported to `Lp ℂ 2 μR1` via `euclidOneLpEquiv.symm`. -/
@[expose] noncomputable def hilbertCounterexampleLeft : Lp ℂ 2 μR1 :=
  euclidOneLpEquiv.symm MeasureTheory.unitIntervalIndicatorL2

/-- Definitional unfolding of `hilbertCounterexampleLeft`. -/
theorem hilbertCounterexampleLeft_def :
    hilbertCounterexampleLeft = euclidOneLpEquiv.symm MeasureTheory.unitIntervalIndicatorL2 := rfl

/-- Indicator of `[2, 3]` transported to `Lp ℂ 2 μR1` via `euclidOneLpEquiv.symm`. -/
@[expose] noncomputable def hilbertCounterexampleRight : Lp ℂ 2 μR1 :=
  euclidOneLpEquiv.symm (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (2 : ℝ) 3))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℂ))

/-- Definitional unfolding of `hilbertCounterexampleRight`. -/
theorem hilbertCounterexampleRight_def :
    hilbertCounterexampleRight = euclidOneLpEquiv.symm
      (indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (2 : ℝ) 3))
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℂ)) := rfl

private theorem euclidOneLpEquiv_symm_coeFn (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (euclidOneLpEquiv.symm g : R1 → ℂ) =ᵐ[μR1] fun u ↦ g (euclidOneEquiv u) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ (f := euclidOneEquiv.symm)
    (g := euclidOneEquiv) measurePreserving_euclidOneEquiv_symm measurePreserving_euclidOneEquiv
    (.of_forall fun _ ↦ by apply Multiplicative.toAdd.injective; ext i; fin_cases i; rfl) g

private theorem hilbertCounterexampleLeft_ae :
    (hilbertCounterexampleLeft : R1 → ℂ) =ᵐ[μR1]
      {x : R1 | euclidOneEquiv x ∈ Set.Icc (0 : ℝ) 1}.indicator (fun _ ↦ (1 : ℂ)) := by
  filter_upwards [euclidOneLpEquiv_symm_coeFn MeasureTheory.unitIntervalIndicatorL2,
    measurePreserving_euclidOneEquiv.quasiMeasurePreserving.ae_eq_comp
      MeasureTheory.coeFn_unitIntervalIndicatorL2] with x hx1 hx2
  rw [hilbertCounterexampleLeft_def, hx1]
  simpa [Function.comp_apply, Set.indicator_apply] using hx2

private theorem hilbertCounterexampleRight_ae :
    (hilbertCounterexampleRight : R1 → ℂ) =ᵐ[μR1]
      {x : R1 | euclidOneEquiv x ∈ Set.Icc (2 : ℝ) 3}.indicator (fun _ ↦ (1 : ℂ)) := by
  have hne : (volume : Measure ℝ) (Set.Icc (2 : ℝ) 3) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  filter_upwards [euclidOneLpEquiv_symm_coeFn (indicatorConstLp 2 measurableSet_Icc hne (1 : ℂ)),
    measurePreserving_euclidOneEquiv.quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2)
        (hs := measurableSet_Icc) (hμs := hne) (c := (1 : ℂ)))] with x hx1 hx2
  rw [hilbertCounterexampleRight_def, hx1]
  simpa [Function.comp_apply, Set.indicator_apply] using hx2

private theorem mem_smul_euclidClosedUnitBall_iff (t : PosReal) (g x : R1) :
    x ∈ (⟨t, g⟩ : HomogeneousSemidirect R1) • euclidClosedUnitBall 1 ↔
      euclidOneEquiv x ∈ Set.Icc (euclidOneEquiv g - t.val) (euclidOneEquiv g + t.val) := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, HomogeneousSemidirect.inv_smul_eq,
    euclidClosedUnitBall_def, Set.mem_ofPred_eq, Fin.sum_univ_one]
  have hd : Multiplicative.toAdd (HomogeneousGroup.dilation t.val⁻¹ (g⁻¹ * x)) 0 =
      t.val⁻¹ * (euclidOneEquiv x - euclidOneEquiv g) := by
    have h1 := HomogeneousGroup.coords_dilation t.val⁻¹ (g⁻¹ * x) 0
    change t.val⁻¹ ^ (1 : ℝ) * Multiplicative.toAdd (g⁻¹ * x) 0 = _ at h1
    rw [Real.rpow_one, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply, add_comm,
      ← sub_eq_add_neg] at h1; exact h1.symm
  rw [hd, show (t.val⁻¹ * (euclidOneEquiv x - euclidOneEquiv g)) ^ 2 ≤ 1 ↔
      |euclidOneEquiv x - euclidOneEquiv g| ≤ t.val by
    rw [mul_pow, ← sq_abs (euclidOneEquiv x - euclidOneEquiv g), inv_pow,
      inv_mul_le_iff₀ (sq_pos_of_pos t.pos), mul_one, sq_le_sq, abs_abs, abs_of_pos t.pos],
    abs_sub_le_iff, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem disjoint_smul_euclidClosedUnitBall (t : PosReal) (ht : t.val < 1 / 2) (g : R1) :
    Disjoint ((⟨t, g⟩ : HomogeneousSemidirect R1) • euclidClosedUnitBall 1)
        {x : R1 | euclidOneEquiv x ∈ Set.Icc (0 : ℝ) 1} ∨
      Disjoint ((⟨t, g⟩ : HomogeneousSemidirect R1) • euclidClosedUnitBall 1)
        {x : R1 | euclidOneEquiv x ∈ Set.Icc (2 : ℝ) 3} := by
  by_contra h; rw [not_or, Set.not_disjoint_iff, Set.not_disjoint_iff] at h
  obtain ⟨⟨x, hxB, hx01⟩, ⟨y, hyB, hy23⟩⟩ := h
  rw [mem_smul_euclidClosedUnitBall_iff] at hxB hyB
  simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx01 hy23 hxB hyB; linarith

/-- For every `t < 1 / 2` and every `g : R1`, the compressed Hilbert matrix element
`⟨hilbertCounterexampleRight, P_{(t, g)} H P_{(t, g)} hilbertCounterexampleLeft⟩` vanishes. -/
theorem inner_fiducialAction_hilbertOp1DEuclid_eq_zero
    (hFe : MeasurableSet (euclidClosedUnitBall 1)) {t : PosReal} (ht : t.val < 1 / 2) (g : R1) :
    inner ℂ hilbertCounterexampleRight
      (fiducialAction (euclidClosedUnitBall 1) hFe ⟨t, g⟩ hilbertOp1DEuclid
        hilbertCounterexampleLeft) = 0 := by
  let B : Set R1 := (⟨t, g⟩ : HomogeneousSemidirect R1) • euclidClosedUnitBall 1
  have hB : MeasurableSet B := HomogeneousSemidirect.measurableSet_smul_set ⟨t, g⟩ hFe
  rcases disjoint_smul_euclidClosedUnitBall t ht g with hdisj0 | hdisj2
  · have hPf : indicatorProjLp μR1 2 ℂ B hB hilbertCounterexampleLeft = 0 := by
      rw [indicatorProjLp_eq_iff]
      filter_upwards [hilbertCounterexampleLeft_ae, Lp.coeFn_zero ℂ 2 μR1] with x hx hz
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB, hx,
          Set.indicator_of_notMem (Set.disjoint_left.mp hdisj0 hxB), hz, Pi.zero_apply]
      · rw [Set.indicator_of_notMem hxB, hz, Pi.zero_apply]
    rw [fiducialAction_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change inner ℂ hilbertCounterexampleRight (indicatorProjLp μR1 2 ℂ B hB
      (hilbertOp1DEuclid (indicatorProjLp μR1 2 ℂ B hB hilbertCounterexampleLeft))) = 0
    rw [hPf, map_zero, map_zero, inner_zero_right]
  · rw [fiducialAction_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      L2.inner_def]
    let u := hilbertOp1DEuclid (indicatorProjLp μR1 2 ℂ B hB hilbertCounterexampleLeft)
    have hae : (fun x : R1 ↦ inner ℂ (hilbertCounterexampleRight x)
        ((indicatorProjLp μR1 2 ℂ B hB u) x)) =ᵐ[μR1] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hilbertCounterexampleRight_ae, coeFn_indicatorProjLp (𝕜 := ℂ) hB u] with
        x hxR hxB_u
      rw [hxR, hxB_u]; by_cases hxB : x ∈ B
      · rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj2 hxB), inner_zero_left]
      · rw [Set.indicator_of_notMem hxB, inner_zero_right]
    rw [integral_congr_ae hae, integral_zero]

/-- For every `t < 1 / 2`, the normalized synthesis slice of `hilbertOp1DEuclid` on
`(hilbertCounterexampleLeft, hilbertCounterexampleRight)` vanishes identically. -/
theorem normalizedSynthesisSlice_hilbertOp1DEuclid_eq_zero
    (hFe : MeasurableSet (euclidClosedUnitBall 1)) {t : PosReal} (ht : t.val < 1 / 2) :
    normalizedSynthesisSlice (euclidClosedUnitBall 1) hFe
      (fun _ ↦ hilbertOp1DEuclid) t hilbertCounterexampleLeft hilbertCounterexampleRight = 0 := by
  change (((t.val ^ (-HomogeneousGroup.homDim R1) *
      ((μR1 (euclidClosedUnitBall 1)).toReal)⁻¹ : ℝ) : ℂ)) *
    (∫ g : R1, inner ℂ hilbertCounterexampleRight (fiducialAction (euclidClosedUnitBall 1) hFe
      ⟨t, g⟩ hilbertOp1DEuclid hilbertCounterexampleLeft) ∂μR1) = 0
  simp_rw [fun g ↦ inner_fiducialAction_hilbertOp1DEuclid_eq_zero hFe ht g, integral_zero,
    mul_zero]

/-- As `t → 0⁺`, the normalized synthesis slice of `hilbertOp1DEuclid` on
`(hilbertCounterexampleLeft, hilbertCounterexampleRight)` converges to `0`. -/
theorem tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid_zero
    (hFe : MeasurableSet (euclidClosedUnitBall 1)) :
    Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        normalizedSynthesisSlice (euclidClosedUnitBall 1) hFe (fun _ ↦ hilbertOp1DEuclid)
          ⟨t, ht⟩ hilbertCounterexampleLeft hilbertCounterexampleRight else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  simp only [ht.1, ↓reduceDIte]
  exact (normalizedSynthesisSlice_hilbertOp1DEuclid_eq_zero hFe ht.2).symm

/-- Non-vanishing of `⟨hilbertCounterexampleRight, hilbertOp1DEuclid hilbertCounterexampleLeft⟩`,
bounded below in real part by `Real.pi⁻¹ * Real.log (3 / 2) > 0`. -/
theorem inner_hilbertOp1DEuclid_ne_zero :
    inner ℂ hilbertCounterexampleRight (hilbertOp1DEuclid hilbertCounterexampleLeft) ≠ 0 := by
  have hne : (volume : Measure ℝ) (Set.Icc (2 : ℝ) 3) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  let ind23 : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hne (1 : ℂ)
  have hinner_eq : inner ℂ hilbertCounterexampleRight
      (hilbertOp1DEuclid hilbertCounterexampleLeft) =
      inner ℂ ind23 (MeasureTheory.hilbertTransform MeasureTheory.unitIntervalIndicatorL2) := by
    rw [← euclidOneLpEquiv.inner_map_map, hilbertCounterexampleRight_def,
      hilbertCounterexampleLeft_def, euclidOneLpEquiv.apply_symm_apply]
    congr 1; change euclidOneLpEquiv (euclidOneLpEquiv.symm (hilbertOp1D (euclidOneLpEquiv
      (euclidOneLpEquiv.symm MeasureTheory.unitIntervalIndicatorL2)))) = _
    rw [euclidOneLpEquiv.apply_symm_apply, euclidOneLpEquiv.apply_symm_apply,
      hilbertOp1D_def, MeasureTheory.hilbertTransform_def]
  have hae : (fun x : ℝ ↦ inner ℂ (ind23 x)
      (MeasureTheory.hilbertTransform MeasureTheory.unitIntervalIndicatorL2 x)) =ᵐ[volume]
      (Set.Icc (2 : ℝ) 3).indicator
        (fun x : ℝ ↦ ((Real.pi⁻¹ * Real.log (x / (x - 1)) : ℝ) : ℂ)) := by
    filter_upwards [indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2)
        (hs := measurableSet_Icc) (hμs := hne) (c := (1 : ℂ)),
      MeasureTheory.ae_hilbertTransform_unitIntervalIndicator_eq_of_one_lt] with x hx1 hx2
    rw [hx1]; by_cases hx23 : x ∈ Set.Icc (2 : ℝ) 3
    · rw [Set.indicator_of_mem hx23, Set.indicator_of_mem hx23, hx2 (by linarith [hx23.1]),
        RCLike.inner_apply, starRingEnd_apply, star_one, mul_one]
    · rw [Set.indicator_of_notMem hx23, Set.indicator_of_notMem hx23, inner_zero_left]
  have hint_eq : inner ℂ ind23
      (MeasureTheory.hilbertTransform MeasureTheory.unitIntervalIndicatorL2) =
      ((∫ x in Set.Icc (2 : ℝ) 3, Real.pi⁻¹ * Real.log (x / (x - 1)) : ℝ) : ℂ) := by
    rw [L2.inner_def, integral_congr_ae hae, integral_indicator measurableSet_Icc]
    exact integral_ofReal
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.pi⁻¹ * Real.log (x / (x - 1)))
      (Set.Icc (2 : ℝ) 3) :=
    continuousOn_const.mul ((continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      fun y hy ↦ by have h2 : (2 : ℝ) ≤ y := hy.1; change y - 1 ≠ 0; linarith).log
      fun y hy ↦ by
        have h2 : (2 : ℝ) ≤ y := hy.1
        change y / (y - 1) ≠ 0; exact div_ne_zero (by linarith) (by linarith))
  have hlb : Real.pi⁻¹ * Real.log (3 / 2) ≤
      ∫ x in Set.Icc (2 : ℝ) 3, Real.pi⁻¹ * Real.log (x / (x - 1)) := by
    calc Real.pi⁻¹ * Real.log (3 / 2)
      _ = (Real.pi⁻¹ * Real.log (3 / 2)) * (3 - 2) := by ring
      _ = ∫ _ in Set.Icc (2 : ℝ) 3, (Real.pi⁻¹ * Real.log (3 / 2)) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
      _ ≤ ∫ x in Set.Icc (2 : ℝ) 3, Real.pi⁻¹ * Real.log (x / (x - 1)) := by
          refine setIntegral_mono_on (integrableOn_const (hs := hne))
            hcont.integrableOn_Icc measurableSet_Icc fun x hx ↦ ?_
          refine mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) ?_)
            (inv_nonneg.mpr Real.pi_pos.le)
          rw [div_le_div_iff₀ (by norm_num) (by linarith [hx.1])]; linarith [hx.1, hx.2]
  have hre_pos : 0 < (inner ℂ hilbertCounterexampleRight
      (hilbertOp1DEuclid hilbertCounterexampleLeft)).re := by
    rw [hinner_eq, hint_eq, Complex.ofReal_re]
    exact lt_of_lt_of_le (mul_pos (inv_pos.mpr Real.pi_pos) (Real.log_pos (by norm_num))) hlb
  intro hzero; rw [hzero, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos

/-- **Headline refutation of inverse covariant synthesis `ℳ` on `hilbertOp1DEuclid`**
(Section 4, lines 728–733): `hilbertOp1DEuclid` is a homogeneous shift-invariant compact
generalized singular integral on `Multiplicative (Fin 1 → ℝ)`, yet for
`F_e = euclidClosedUnitBall 1` and `L²` indicators `f = hilbertCounterexampleLeft` (`[0, 1]`)
and `ψ = hilbertCounterexampleRight` (`[2, 3]`), `normalizedSynthesisSlice` converges to `0` as
`t → 0⁺` while `⟨ψ, hilbertOp1DEuclid f⟩ ≠ 0`. -/
theorem not_tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid :
    ∃ (hFe : MeasurableSet (euclidClosedUnitBall 1)) (f ψ : Lp ℂ 2 μR1),
      Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalizedSynthesisSlice (euclidClosedUnitBall 1) hFe
            (fun _ ↦ hilbertOp1DEuclid) ⟨t, ht⟩ f ψ else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      inner ℂ ψ (hilbertOp1DEuclid f) ≠ 0 ∧
      ¬ Filter.Tendsto (fun t : ℝ ↦ if ht : 0 < t then
          normalizedSynthesisSlice (euclidClosedUnitBall 1) hFe
            (fun _ ↦ hilbertOp1DEuclid) ⟨t, ht⟩ f ψ else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℂ ψ (hilbertOp1DEuclid f))) := by
  have hFe : MeasurableSet (euclidClosedUnitBall 1) :=
    (isCompact_euclidClosedUnitBall 1).isClosed.measurableSet
  refine ⟨hFe, hilbertCounterexampleLeft, hilbertCounterexampleRight,
    tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid_zero hFe,
    inner_hilbertOp1DEuclid_ne_zero, fun hlim ↦ ?_⟩
  exact inner_hilbertOp1DEuclid_ne_zero
    (tendsto_nhds_unique hlim (tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid_zero hFe))

end HilbertSynthesisRefutation

end Papers.arxiv_1201_1749.HomogeneousLocalization
