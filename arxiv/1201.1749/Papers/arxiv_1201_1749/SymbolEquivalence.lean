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

public import Papers.arxiv_1201_1749.HomogeneousSemidirect

/-!
# Local Equivalence via the Simonenko Symbol

Formalization of lines 626–632 of Section 3 (`\label{sec:affine-group-local}`) of Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`): local equivalence of
operators at a point `g ∈ G` via the vanishing limit `lim_{t → 0⁺} ‖S_{A - B}(t, g)‖_ess = 0`
of the Simonenko symbol, its algebraic permanence laws, and its equivalence with Simonenko's
neighborhood-based `LocallyEquivAt`.

## Main declarations

* `Papers.«arxiv-1201.1749».HomogeneousLocalization.LocallyEquivAtSymbol`: local equivalence
  `A ~^g B` via `lim_{t → 0⁺} ‖S_{A - B}(t, g)‖_ess = 0`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.locallyEquivAtSymbol_refl`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.locallyEquivAtSymbol_symm`,
  `Papers.«arxiv-1201.1749».HomogeneousLocalization.locallyEquivAtSymbol_trans`:
  equivalence-relation properties of `LocallyEquivAtSymbol`.
* `Papers.«arxiv-1201.1749».HomogeneousLocalization.locallyEquivAtSymbol_iff_locallyEquivAt`:
  coincidence between `LocallyEquivAtSymbol` and Simonenko's `LocallyEquivAt` for local-type
  operators when `F_e` is a compact neighborhood of `1`.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:affine-group-local}`,
  lines 626–632): `LocallyEquivAtSymbol` and `locallyEquivAtSymbol_iff_locallyEquivAt`.

## Formalization notes

None in this module (see `Papers/arxiv-1201.1749/SymbolErrata.lean`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_1201_1749.HomogeneousLocalization

open CovariantTransform SimonenkoLocal

/-! ### Local equivalence via `simonenkoSymbol` (lines 626–632) -/

section SymbolLocalEquiv

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μG" => HomogeneousGroup.haarMeasure G
local notation "LpG" => Lp E p (HomogeneousGroup.haarMeasure G)

/-- Two operators `A, B` on `Lp E p (haarMeasure G)` are symbol-locally equivalent at `g : G`
relative to `F_e` if `lim_{t → 0⁺} ‖S_{A - B}(t, g)‖_ess = 0`. -/
def LocallyEquivAtSymbol (F_e : Set G) (hFe : MeasurableSet F_e)
    (A B : LpG →L[𝕜] LpG) (g : G) : Prop :=
  Filter.Tendsto
    (fun t : ℝ ↦ if ht : 0 < t then
      (simonenkoSymbol F_e hFe (A - B) ⟨⟨t, ht⟩, g⟩).essentialNorm else 0)
    (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- Definitional unfolding of `LocallyEquivAtSymbol`. -/
theorem locallyEquivAtSymbol_def (F_e : Set G) (hFe : MeasurableSet F_e)
    (A B : LpG →L[𝕜] LpG) (g : G) :
    LocallyEquivAtSymbol F_e hFe A B g ↔
      Filter.Tendsto
        (fun t : ℝ ↦ if ht : 0 < t then
          (simonenkoSymbol F_e hFe (A - B) ⟨⟨t, ht⟩, g⟩).essentialNorm else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  Iff.rfl

@[simp] theorem simonenkoPresymbol_zero (F_e : Set G) (hFe : MeasurableSet F_e)
    (h₁ h₂ : HomogeneousSemidirect G) :
    simonenkoPresymbol (E := E) (p := p) (𝕜 := 𝕜) F_e hFe 0 h₁ h₂ = 0 := by
  ext1 f; simp [simonenkoPresymbol_def, doubleOpRep_apply]

@[simp] theorem simonenkoSymbol_zero (F_e : Set G) (hFe : MeasurableSet F_e)
    (h : HomogeneousSemidirect G) :
    simonenkoSymbol (E := E) (p := p) (𝕜 := 𝕜) F_e hFe 0 h = 0 :=
  simonenkoPresymbol_zero F_e hFe h h

theorem simonenkoPresymbol_sub (F_e : Set G) (hFe : MeasurableSet F_e)
    (A B : LpG →L[𝕜] LpG) (h₁ h₂ : HomogeneousSemidirect G) :
    simonenkoPresymbol F_e hFe (A - B) h₁ h₂ =
      simonenkoPresymbol F_e hFe A h₁ h₂ - simonenkoPresymbol F_e hFe B h₁ h₂ := by
  ext1 f; simp [simonenkoPresymbol_def, doubleOpRep_apply]

theorem simonenkoSymbol_sub (F_e : Set G) (hFe : MeasurableSet F_e)
    (A B : LpG →L[𝕜] LpG) (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe (A - B) h =
      simonenkoSymbol F_e hFe A h - simonenkoSymbol F_e hFe B h :=
  simonenkoPresymbol_sub F_e hFe A B h h

theorem simonenkoSymbol_add (F_e : Set G) (hFe : MeasurableSet F_e)
    (A B : LpG →L[𝕜] LpG) (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe (A + B) h =
      simonenkoSymbol F_e hFe A h + simonenkoSymbol F_e hFe B h := by
  ext1 f; simp [simonenkoSymbol_def, simonenkoPresymbol_def, doubleOpRep_apply]

theorem simonenkoSymbol_neg (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe (-A) h = -simonenkoSymbol F_e hFe A h := by
  ext1 f; simp [simonenkoSymbol_def, simonenkoPresymbol_def, doubleOpRep_apply]

theorem simonenkoSymbol_smul (F_e : Set G) (hFe : MeasurableSet F_e)
    (c : 𝕜) (A : LpG →L[𝕜] LpG) (h : HomogeneousSemidirect G) :
    simonenkoSymbol F_e hFe (c • A) h = c • simonenkoSymbol F_e hFe A h := by
  ext1 f; simp [simonenkoSymbol_def, simonenkoPresymbol_def, doubleOpRep_apply]

private theorem norm_simonenkoSymbol_apply_eq (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (h : HomogeneousSemidirect G) :
    (simonenkoSymbol F_e hFe A h).essentialNorm =
      ((indicatorProjLp μG p 𝕜 (h • F_e) (HomogeneousSemidirect.measurableSet_smul_set h hFe)).comp
        (A.comp (indicatorProjLp μG p 𝕜 (h • F_e)
          (HomogeneousSemidirect.measurableSet_smul_set h hFe)))).essentialNorm :=
  essentialNorm_simonenkoSymbol_eq_alt F_e hFe A h

/-- `LocallyEquivAtSymbol` is reflexive. -/
@[simp]
theorem locallyEquivAtSymbol_refl (F_e : Set G) (hFe : MeasurableSet F_e)
    (A : LpG →L[𝕜] LpG) (g : G) : LocallyEquivAtSymbol F_e hFe A A g := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [ht]

/-- `LocallyEquivAtSymbol` is symmetric. -/
theorem locallyEquivAtSymbol_symm {F_e : Set G} {hFe : MeasurableSet F_e}
    {A B : LpG →L[𝕜] LpG} {g : G} (h : LocallyEquivAtSymbol F_e hFe A B g) :
    LocallyEquivAtSymbol F_e hFe B A g := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [ht, ↓reduceDIte]
  rw [show B - A = -(A - B) from (neg_sub A B).symm, simonenkoSymbol_neg,
    ContinuousLinearMap.essentialNorm_neg]

/-- Symmetry equivalence for `LocallyEquivAtSymbol`. -/
theorem locallyEquivAtSymbol_comm {F_e : Set G} {hFe : MeasurableSet F_e}
    {A B : LpG →L[𝕜] LpG} {g : G} :
    LocallyEquivAtSymbol F_e hFe A B g ↔ LocallyEquivAtSymbol F_e hFe B A g :=
  ⟨locallyEquivAtSymbol_symm, locallyEquivAtSymbol_symm⟩

private theorem tendsto_zero_of_eventually_nonneg_le {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf0 : ∀ᶠ x in l, 0 ≤ f x) (hfg : ∀ᶠ x in l, f x ≤ g x)
    (hg : Filter.Tendsto g l (𝓝 0)) : Filter.Tendsto f l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg hf0 hfg

/-- `LocallyEquivAtSymbol` is transitive. -/
theorem locallyEquivAtSymbol_trans {F_e : Set G} {hFe : MeasurableSet F_e}
    {A B C : LpG →L[𝕜] LpG} {g : G}
    (hAB : LocallyEquivAtSymbol F_e hFe A B g) (hBC : LocallyEquivAtSymbol F_e hFe B C g) :
    LocallyEquivAtSymbol F_e hFe A C g := by
  have hsum : Filter.Tendsto (fun t : ℝ ↦
      (if ht : 0 < t then (simonenkoSymbol F_e hFe (A - B) ⟨⟨t, ht⟩, g⟩).essentialNorm else 0) +
      (if ht : 0 < t then (simonenkoSymbol F_e hFe (B - C) ⟨⟨t, ht⟩, g⟩).essentialNorm else 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using hAB.add hBC
  refine tendsto_zero_of_eventually_nonneg_le ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte, ContinuousLinearMap.essentialNorm_nonneg]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte]
    rw [show A - C = (A - B) + (B - C) by abel, simonenkoSymbol_add]
    exact ContinuousLinearMap.essentialNorm_add_le _ _

/-- `LocallyEquivAtSymbol` is preserved under addition. -/
theorem locallyEquivAtSymbol_add {F_e : Set G} {hFe : MeasurableSet F_e}
    {A₁ A₂ B₁ B₂ : LpG →L[𝕜] LpG} {g : G}
    (h₁ : LocallyEquivAtSymbol F_e hFe A₁ B₁ g) (h₂ : LocallyEquivAtSymbol F_e hFe A₂ B₂ g) :
    LocallyEquivAtSymbol F_e hFe (A₁ + A₂) (B₁ + B₂) g := by
  have hsum : Filter.Tendsto (fun t : ℝ ↦
      (if ht : 0 < t then (simonenkoSymbol F_e hFe (A₁ - B₁) ⟨⟨t, ht⟩, g⟩).essentialNorm else 0) +
      (if ht : 0 < t then (simonenkoSymbol F_e hFe (A₂ - B₂) ⟨⟨t, ht⟩, g⟩).essentialNorm else 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [add_zero] using h₁.add h₂
  refine tendsto_zero_of_eventually_nonneg_le ?_ ?_ hsum
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte, ContinuousLinearMap.essentialNorm_nonneg]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [ht, ↓reduceDIte]
    rw [show (A₁ + A₂) - (B₁ + B₂) = (A₁ - B₁) + (A₂ - B₂) by abel, simonenkoSymbol_add]
    exact ContinuousLinearMap.essentialNorm_add_le _ _

/-- `LocallyEquivAtSymbol` is preserved under negation. -/
theorem locallyEquivAtSymbol_neg {F_e : Set G} {hFe : MeasurableSet F_e}
    {A B : LpG →L[𝕜] LpG} {g : G} (h : LocallyEquivAtSymbol F_e hFe A B g) :
    LocallyEquivAtSymbol F_e hFe (-A) (-B) g := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [ht, ↓reduceDIte]
  rw [show -A - -B = -(A - B) by abel, simonenkoSymbol_neg, ContinuousLinearMap.essentialNorm_neg]

/-- `LocallyEquivAtSymbol` is preserved under subtraction. -/
theorem locallyEquivAtSymbol_sub {F_e : Set G} {hFe : MeasurableSet F_e}
    {A₁ A₂ B₁ B₂ : LpG →L[𝕜] LpG} {g : G}
    (h₁ : LocallyEquivAtSymbol F_e hFe A₁ B₁ g) (h₂ : LocallyEquivAtSymbol F_e hFe A₂ B₂ g) :
    LocallyEquivAtSymbol F_e hFe (A₁ - A₂) (B₁ - B₂) g := by
  simpa only [sub_eq_add_neg] using locallyEquivAtSymbol_add h₁ (locallyEquivAtSymbol_neg h₂)

/-- `LocallyEquivAtSymbol` is preserved under scalar multiplication. -/
theorem locallyEquivAtSymbol_smul {F_e : Set G} {hFe : MeasurableSet F_e}
    {A B : LpG →L[𝕜] LpG} {g : G} (h : LocallyEquivAtSymbol F_e hFe A B g) (c : 𝕜) :
    LocallyEquivAtSymbol F_e hFe (c • A) (c • B) g := by
  have hmul : Filter.Tendsto (fun t : ℝ ↦ ‖c‖ *
      (if ht : 0 < t then (simonenkoSymbol F_e hFe (A - B) ⟨⟨t, ht⟩, g⟩).essentialNorm else 0))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul h
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [ht, ↓reduceDIte]
  rw [← smul_sub c A B, simonenkoSymbol_smul, ContinuousLinearMap.essentialNorm_smul]

theorem isClosed_smul_of_isCompact {F_e : Set G} (hFc : IsCompact F_e)
    (h : HomogeneousSemidirect G) : IsClosed (h • F_e) := by
  have : T2Space G := HomogeneousGroup.t2Space G
  exact (HomogeneousSemidirect.isCompact_smul_set h hFc).isClosed

private theorem exists_radius_smul_subset {F_e : Set G} (hFc : IsCompact F_e) {g : G} {U : Set G}
    (hU : U ∈ 𝓝 g) :
    ∃ δ > 0, ∀ t : PosReal, t.val < δ → (⟨t, g⟩ : HomogeneousSemidirect G) • F_e ⊆ U := by
  let V : Set G := (fun y : G ↦ g * y) ⁻¹' U
  have hV : V ∈ 𝓝 (1 : G) := by
    simpa [V] using (continuous_const_mul g).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr_pos, hr_sub⟩ := HomogeneousGroup.exists_homBall_subset_nhds hV
  have hM : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ F_e, HomogeneousGroup.homNorm x ≤ M := by
    by_cases hne : F_e.Nonempty
    · obtain ⟨M, hM⟩ := hFc.bddAbove_image HomogeneousGroup.continuous_homNorm.continuousOn
      refine ⟨max M 1, by positivity, fun x hx ↦ (hM ⟨x, hx, rfl⟩).trans (le_max_left M 1)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (by rw [hne] at hx; exact hx)⟩
  obtain ⟨M, hM_pos, hM⟩ := hM
  refine ⟨r / (2 * M), by positivity, fun t ht_lt y hy ↦ ?_⟩
  rcases hy with ⟨x, hx, rfl⟩
  have hmem : HomogeneousGroup.dilation t.val x ∈ HomogeneousGroup.homBall (1 : G) r := by
    rw [HomogeneousGroup.mem_homBall_iff, HomogeneousGroup.homDist_one_left,
      HomogeneousGroup.homNorm_dilation t.pos.le]
    have hxM : HomogeneousGroup.homNorm x ≤ M := hM x hx
    have hlt2 : t.val * (2 * M) < r := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp ht_lt
    have hmul : t.val * HomogeneousGroup.homNorm x ≤ t.val * M :=
      mul_le_mul_of_nonneg_left hxM t.pos.le
    nlinarith [t.pos]
  exact hr_sub hmem

theorem smul_mem_nhds_of_mem_nhds_one {F_e : Set G} (hF_nhds : F_e ∈ 𝓝 (1 : G))
    (g : G) (t : PosReal) :
    (⟨t, g⟩ : HomogeneousSemidirect G) • F_e ∈ 𝓝 g := by
  have him : (⟨t, g⟩ : HomogeneousSemidirect G) • (1 : G) = g := by
    change g * HomogeneousGroup.dilation t.val (1 : G) = g
    simp [HomogeneousGroup.dilation_apply_one]
  simpa only [him] using HomogeneousSemidirect.smul_set_mem_nhds ⟨t, g⟩ hF_nhds

/-- On a homogeneous group `G`, if `F_e` is compact and contains a neighborhood of `1`, then for
operators `A, B` of local type, symbol equivalence `LocallyEquivAtSymbol F_e hFe A B g` at `g`
coincides with Simonenko's local equivalence `LocallyEquivAt A B g` (lines 626–632). -/
theorem locallyEquivAtSymbol_iff_locallyEquivAt {F_e : Set G} (hFc : IsCompact F_e)
    (hF_nhds : F_e ∈ 𝓝 (1 : G)) (hFe : MeasurableSet F_e)
    {A B : LpG →L[𝕜] LpG} (hA : IsLocalType A) (hB : IsLocalType B) (g : G) :
    LocallyEquivAtSymbol F_e hFe A B g ↔ LocallyEquivAt A B g := by
  have : T2Space G := HomogeneousGroup.t2Space G
  have : LocallyCompactSpace G := HomogeneousGroup.locallyCompactSpace G
  have : OpensMeasurableSpace G := BorelSpace.opensMeasurable
  have hAB : IsLocalType (A - B) := isLocalType_sub hA hB
  constructor
  · intro hsym ε hε
    obtain ⟨δ, hδ_pos, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsym ε hε
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have ht_mem : t ∈ Set.Ioi (0 : ℝ) := ht_pos
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ_pos
    have hK'_lt : (simonenkoSymbol F_e hFe (A - B) ⟨⟨t, ht_pos⟩, g⟩).essentialNorm < ε := by
      have h1 := hlt ht_mem ht_dist
      simp only [ht_pos, ↓reduceDIte, Real.dist_eq, sub_zero,
        abs_of_nonneg (ContinuousLinearMap.essentialNorm_nonneg _)] at h1
      exact h1
    let h₀ : HomogeneousSemidirect G := ⟨⟨t, ht_pos⟩, g⟩
    let K' : Set G := h₀ • F_e
    have hK'_nhds : K' ∈ 𝓝 g := smul_mem_nhds_of_mem_nhds_one hF_nhds g ⟨t, ht_pos⟩
    have hK'_meas : MeasurableSet K' := HomogeneousSemidirect.measurableSet_smul_set h₀ hFe
    obtain ⟨u, hu_nhds, hu_closed, hu_sub⟩ :=
      exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hK'_nhds)
    have hu_meas : MeasurableSet u := hu_closed.measurableSet
    have hint_meas : MeasurableSet (interior K') := isOpen_interior.measurableSet
    have hPK' : ((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
        ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).essentialNorm < ε := by
      rwa [← norm_simonenkoSymbol_apply_eq]
    have hR : ((A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas)).essentialNorm < ε := by
      have heq : (indicatorProjLp μG p 𝕜 (interior K') hint_meas).comp
            ((A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas)) =
          (indicatorProjLp μG p 𝕜 (interior K') hint_meas).comp
            (((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).comp
              (indicatorProjLp μG p 𝕜 u hu_meas)) := by
        simp only [ContinuousLinearMap.comp_assoc,
          indicatorProjLp_comp_of_subset_right (hu_sub.trans interior_subset) hu_meas hK'_meas]
        simp only [← ContinuousLinearMap.comp_assoc,
          indicatorProjLp_comp_of_subset interior_subset hint_meas hK'_meas]
      have hK_cpt : IsCompactOperator ((indicatorProjLp μG p 𝕜 (interior K')ᶜ hint_meas.compl).comp
          ((A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas))) :=
        hAB (interior K')ᶜ u isOpen_interior.isClosed_compl hu_closed
          (Set.disjoint_compl_left_iff_subset.mpr hu_sub) hint_meas.compl hu_meas
      have hdecomp : (A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas) =
          (indicatorProjLp μG p 𝕜 (interior K') hint_meas).comp
            ((A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas)) +
          (indicatorProjLp μG p 𝕜 (interior K')ᶜ hint_meas.compl).comp
            ((A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas)) := by
        rw [← ContinuousLinearMap.add_comp, indicatorProjLp_add_compl hint_meas,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
      rw [hdecomp, ContinuousLinearMap.essentialNorm_add_of_isCompactOperator _ (by convert hK_cpt),
        heq]
      refine (ContinuousLinearMap.essentialNorm_comp_le_left _ _).trans_lt ?_
      calc ‖indicatorProjLp (E := E) μG p 𝕜 (interior K') hint_meas‖ *
            (((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).comp
              (indicatorProjLp μG p 𝕜 u hu_meas)).essentialNorm
        _ ≤ 1 * ((((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).essentialNorm) *
              ‖indicatorProjLp (E := E) μG p 𝕜 u hu_meas‖) := by
            refine mul_le_mul (opNorm_indicatorProjLp_le hint_meas)
              (ContinuousLinearMap.essentialNorm_comp_le_right _ _)
              (ContinuousLinearMap.essentialNorm_nonneg _) zero_le_one
        _ ≤ 1 * (((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).essentialNorm * 1) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (opNorm_indicatorProjLp_le hu_meas)
                (ContinuousLinearMap.essentialNorm_nonneg _)) zero_le_one
        _ < ε := by simpa only [one_mul, mul_one] using hPK'
    have hL : ((indicatorProjLp μG p 𝕜 u hu_meas).comp (A - B)).essentialNorm < ε := by
      have heq : (indicatorProjLp μG p 𝕜 u hu_meas).comp
            ((A - B).comp (indicatorProjLp μG p 𝕜 (interior K') hint_meas)) =
          (indicatorProjLp μG p 𝕜 u hu_meas).comp
            (((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).comp
              (indicatorProjLp μG p 𝕜 (interior K') hint_meas)) := by
        simp only [ContinuousLinearMap.comp_assoc,
          indicatorProjLp_comp_of_subset_right interior_subset hint_meas hK'_meas]
        simp only [← ContinuousLinearMap.comp_assoc,
          indicatorProjLp_comp_of_subset (hu_sub.trans interior_subset) hu_meas hK'_meas]
      have hK_cpt : IsCompactOperator ((indicatorProjLp μG p 𝕜 u hu_meas).comp
          ((A - B).comp (indicatorProjLp μG p 𝕜 (interior K')ᶜ hint_meas.compl))) := by
        simpa only [ContinuousLinearMap.comp_assoc] using
          hAB u (interior K')ᶜ hu_closed isOpen_interior.isClosed_compl
            (Set.disjoint_compl_right_iff_subset.mpr hu_sub) hu_meas hint_meas.compl
      have hdecomp : (indicatorProjLp μG p 𝕜 u hu_meas).comp (A - B) =
          (indicatorProjLp μG p 𝕜 u hu_meas).comp
            ((A - B).comp (indicatorProjLp μG p 𝕜 (interior K') hint_meas)) +
          (indicatorProjLp μG p 𝕜 u hu_meas).comp
            ((A - B).comp (indicatorProjLp μG p 𝕜 (interior K')ᶜ hint_meas.compl)) := by
        rw [← ContinuousLinearMap.comp_add, ← ContinuousLinearMap.comp_add,
          indicatorProjLp_add_compl hint_meas, ContinuousLinearMap.one_def,
          ContinuousLinearMap.comp_id]
      rw [hdecomp, ContinuousLinearMap.essentialNorm_add_of_isCompactOperator _ (by convert hK_cpt),
        heq]
      refine (ContinuousLinearMap.essentialNorm_comp_le_left _ _).trans_lt ?_
      calc ‖indicatorProjLp (E := E) μG p 𝕜 u hu_meas‖ *
            (((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).comp
              (indicatorProjLp μG p 𝕜 (interior K') hint_meas)).essentialNorm
        _ ≤ 1 * ((((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).essentialNorm) *
              ‖indicatorProjLp (E := E) μG p 𝕜 (interior K') hint_meas‖) := by
            refine mul_le_mul (opNorm_indicatorProjLp_le hu_meas)
              (ContinuousLinearMap.essentialNorm_comp_le_right _ _)
              (ContinuousLinearMap.essentialNorm_nonneg _) zero_le_one
        _ ≤ 1 * (((indicatorProjLp μG p 𝕜 K' hK'_meas).comp
              ((A - B).comp (indicatorProjLp μG p 𝕜 K' hK'_meas))).essentialNorm * 1) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (opNorm_indicatorProjLp_le hint_meas)
                (ContinuousLinearMap.essentialNorm_nonneg _)) zero_le_one
        _ < ε := by simpa only [one_mul, mul_one] using hPK'
    exact ⟨u, hu_nhds, hu_meas, hR, hL⟩
  · intro hloc
    rw [locallyEquivAtSymbol_def, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨u, hu_nhds, hu_meas, hR, _⟩ := hloc ε hε
    obtain ⟨δ, hδ_pos, hsub⟩ := exists_radius_smul_subset hFc hu_nhds
    refine ⟨δ, hδ_pos, fun {t} ht_mem ht_dist ↦ ?_⟩
    have ht_pos : 0 < t := ht_mem
    have ht_lt : t < δ := by
      simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_dist
    simp only [ht_pos, ↓reduceDIte, Real.dist_eq, sub_zero,
      abs_of_nonneg (ContinuousLinearMap.essentialNorm_nonneg _)]
    let h₀ : HomogeneousSemidirect G := ⟨⟨t, ht_pos⟩, g⟩
    have hK_sub : h₀ • F_e ⊆ u := hsub ⟨t, ht_pos⟩ ht_lt
    have hK_meas : MeasurableSet (h₀ • F_e) := HomogeneousSemidirect.measurableSet_smul_set h₀ hFe
    rw [norm_simonenkoSymbol_apply_eq]
    calc ((indicatorProjLp μG p 𝕜 (h₀ • F_e) hK_meas).comp
            ((A - B).comp (indicatorProjLp μG p 𝕜 (h₀ • F_e) hK_meas))).essentialNorm
      _ ≤ ‖indicatorProjLp (E := E) μG p 𝕜 (h₀ • F_e) hK_meas‖ *
            ((A - B).comp (indicatorProjLp μG p 𝕜 (h₀ • F_e) hK_meas)).essentialNorm :=
          ContinuousLinearMap.essentialNorm_comp_le_left _ _
      _ ≤ 1 * ((A - B).comp (indicatorProjLp μG p 𝕜 (h₀ • F_e) hK_meas)).essentialNorm :=
          mul_le_mul_of_nonneg_right (opNorm_indicatorProjLp_le hK_meas)
            (ContinuousLinearMap.essentialNorm_nonneg _)
      _ = ((A - B).comp (indicatorProjLp μG p 𝕜 (h₀ • F_e) hK_meas)).essentialNorm := one_mul _
      _ = (((A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas)).comp
            (indicatorProjLp μG p 𝕜 (h₀ • F_e) hK_meas)).essentialNorm := by
          rw [ContinuousLinearMap.comp_assoc,
            indicatorProjLp_comp_of_subset_right hK_sub hK_meas hu_meas]
      _ ≤ ((A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas)).essentialNorm *
            ‖indicatorProjLp (E := E) μG p 𝕜 (h₀ • F_e) hK_meas‖ :=
          ContinuousLinearMap.essentialNorm_comp_le_right _ _
      _ ≤ ((A - B).comp (indicatorProjLp μG p 𝕜 u hu_meas)).essentialNorm * 1 :=
          mul_le_mul_of_nonneg_left (opNorm_indicatorProjLp_le hK_meas)
            (ContinuousLinearMap.essentialNorm_nonneg _)
      _ < ε := by simpa only [mul_one] using hR

end SymbolLocalEquiv

end Papers.arxiv_1201_1749.HomogeneousLocalization
