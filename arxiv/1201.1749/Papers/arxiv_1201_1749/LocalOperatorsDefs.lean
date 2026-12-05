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

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Classical Localization Definitions on `Lᵖ`

Core definitions and foundational API for Section 2.1 (`\label{sec:class-local-techn}`) of
Vladimir V. Kisil, *Operator Covariant Transform and Local Principle* (`arXiv:1201.1749v1`):
indicator projections `P_F` on `Lp E p μ`, Simonenko operators of local type, local equivalence
modulo compact operators (`LocallyEquivAt`), envelopes (`IsEnvelope`), and finite partition
approximations (`envelopeApprox`).

## Main declarations

* `Papers.«arxiv-1201.1749».SimonenkoLocal.indicatorProjLp`: indicator projection
  `P_F : Lp E p μ →L[𝕜] Lp E p μ` onto a measurable set `F`.
* `Papers.«arxiv-1201.1749».SimonenkoLocal.IsLocalType`: Simonenko's local-type property.
* `Papers.«arxiv-1201.1749».SimonenkoLocal.LocallyEquivAt`: Simonenko's local equivalence
  `A ~^{x₀} B`.
* `Papers.«arxiv-1201.1749».SimonenkoLocal.envelopeApprox`: finite partition sum
  `∑ j ∈ s, P_{u j} ∘L Ax (x j) ∘L P_{u j}`.
* `Papers.«arxiv-1201.1749».SimonenkoLocal.IsEnvelope`: Simonenko's operator envelope predicate.

## Source correspondence

* `localisation-covariant.tex` (`\label{sec:class-local-techn}`,
  `arXiv:1201.1749v1`): Eq. `\label{eq:project-defn}` (lines 160–167), Simonenko 1965a `\S~I.1`
  (lines 170–173), Definition `\label{de:local-equiv}` (lines 175–183), Simonenko 1965a `\S~I.5`
  and Eq. `\label{eq:envelope-approx}` (lines 188–201).

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1201_1749.SimonenkoLocal

/-! ### Indicator projections on `Lᵖ` -/

section IndicatorProj

variable {α : Type*} [MeasurableSpace α]

/-- The indicator projection `P_F : Lp E p μ →L[𝕜] Lp E p μ` multiplying an `Lᵖ` class by the
characteristic function of a measurable set `F`. -/
noncomputable def indicatorProjLp (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (𝕜 : Type*)
    [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (F : Set α) (hF : MeasurableSet F) : Lp E p μ →L[𝕜] Lp E p μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).indicator hF.nullMeasurableSet).toLp (F.indicator f)
      map_add' := fun f g ↦ by
        classical
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator hF.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hF.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp g).indicator hF.nullMeasurableSet),
          Lp.coeFn_add (((Lp.memLp f).indicator hF.nullMeasurableSet).toLp (F.indicator f))
            (((Lp.memLp g).indicator hF.nullMeasurableSet).toLp (F.indicator g)),
          Lp.coeFn_add f g] with x hfg hf hg hadd hadd'
        rw [hfg, hadd, Pi.add_apply, hf, hg, Set.indicator_apply, Set.indicator_apply,
          Set.indicator_apply]
        by_cases hx : x ∈ F
        · simp only [hx, ↓reduceIte, hadd', Pi.add_apply]
        · simp only [hx, ↓reduceIte, add_zero]
      map_smul' := fun c f ↦ by
        classical
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator hF.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hF.nullMeasurableSet),
          Lp.coeFn_smul c (((Lp.memLp f).indicator hF.nullMeasurableSet).toLp (F.indicator f)),
          Lp.coeFn_smul c f] with x hcf hf hsmul hsmul'
        rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf, Set.indicator_apply,
          Set.indicator_apply]
        by_cases hx : x ∈ F
        · simp only [hx, ↓reduceIte, hsmul', Pi.smul_apply]
        · simp only [hx, ↓reduceIte, smul_zero] }
    1
    (fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_indicator_le (⇑f) hF.nullMeasurableSet))

variable {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Definitional unfolding of `indicatorProjLp` applied to an `Lᵖ` function. -/
theorem indicatorProjLp_def {F : Set α} (hF : MeasurableSet F) (f : Lp E p μ) :
    indicatorProjLp μ p 𝕜 F hF f =
      ((Lp.memLp f).indicator hF.nullMeasurableSet).toLp (F.indicator f) := rfl

/-- Applying `indicatorProjLp μ p 𝕜 F hF` agrees almost everywhere with `F.indicator f`. -/
theorem coeFn_indicatorProjLp {F : Set α} (hF : MeasurableSet F) (f : Lp E p μ) :
    ⇑(indicatorProjLp μ p 𝕜 F hF f) =ᵐ[μ] F.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hF.nullMeasurableSet)

/-- Characterization of `indicatorProjLp μ p 𝕜 F hF f = g` via a.e. equality. -/
theorem indicatorProjLp_eq_iff {F : Set α} (hF : MeasurableSet F) {f g : Lp E p μ} :
    indicatorProjLp μ p 𝕜 F hF f = g ↔ F.indicator f =ᵐ[μ] g :=
  ⟨fun h ↦ h ▸ (coeFn_indicatorProjLp hF f).symm,
    fun h ↦ Lp.ext ((coeFn_indicatorProjLp hF f).trans h)⟩

/-- Every indicator projection has operator norm at most `1`. -/
theorem opNorm_indicatorProjLp_le {F : Set α} (hF : MeasurableSet F) :
    ‖indicatorProjLp (E := E) μ p 𝕜 F hF‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Applying an indicator projection does not increase the `Lᵖ` norm. -/
theorem norm_indicatorProjLp_le {F : Set α} (hF : MeasurableSet F) (f : Lp E p μ) :
    ‖indicatorProjLp μ p 𝕜 F hF f‖ ≤ ‖f‖ := by
  rw [indicatorProjLp_def, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le (⇑f) hF.nullMeasurableSet)

/-- The indicator projection onto the empty set is zero. -/
@[simp, grind =]
theorem indicatorProjLp_empty :
    indicatorProjLp (E := E) μ p 𝕜 (∅ : Set α) MeasurableSet.empty = 0 := by
  ext1 f; rw [indicatorProjLp_eq_iff, zero_apply]
  filter_upwards [Lp.coeFn_zero E p μ] with x hx; rw [hx, Set.indicator_empty]; rfl

/-- The indicator projection onto the whole space is the identity operator. -/
@[simp, grind =]
theorem indicatorProjLp_univ :
    indicatorProjLp (E := E) μ p 𝕜 (Set.univ : Set α) MeasurableSet.univ = 1 := by
  ext1 f; rw [indicatorProjLp_eq_iff, one_apply_eq_self]; simp

/-- Equal measurable sets define equal indicator projections. -/
theorem indicatorProjLp_congr {F₁ F₂ : Set α} (h : F₁ = F₂) (hF₁ : MeasurableSet F₁)
    (hF₂ : MeasurableSet F₂) :
    indicatorProjLp (E := E) μ p 𝕜 F₁ hF₁ = indicatorProjLp μ p 𝕜 F₂ hF₂ := by subst h; rfl

/-- Almost everywhere equal measurable sets define equal indicator projections. -/
theorem indicatorProjLp_congr_ae {F₁ F₂ : Set α} (h : F₁ =ᵐ[μ] F₂) (hF₁ : MeasurableSet F₁)
    (hF₂ : MeasurableSet F₂) :
    indicatorProjLp (E := E) μ p 𝕜 F₁ hF₁ = indicatorProjLp μ p 𝕜 F₂ hF₂ := by
  ext1 f; rw [indicatorProjLp_eq_iff]
  filter_upwards [coeFn_indicatorProjLp (𝕜 := 𝕜) hF₂ f, h] with x hx _
  rw [hx]; by_cases hx1 : x ∈ F₁ <;> simp_all

/-- The indicator projection onto a null set is zero. -/
theorem indicatorProjLp_of_measure_eq_zero {F : Set α} (hF : MeasurableSet F) (hμF : μ F = 0) :
    indicatorProjLp (E := E) μ p 𝕜 F hF = 0 :=
  (indicatorProjLp_congr_ae ((measure_eq_zero_iff_ae_notMem.mp hμF).mono fun _ hx ↦ by simp [hx])
    hF MeasurableSet.empty).trans indicatorProjLp_empty

/-- Composing indicator projections corresponds to intersecting their sets. -/
@[simp, grind =]
theorem indicatorProjLp_comp_indicatorProjLp {F₁ F₂ : Set α} (hF₁ : MeasurableSet F₁)
    (hF₂ : MeasurableSet F₂) :
    (indicatorProjLp (E := E) μ p 𝕜 F₁ hF₁).comp (indicatorProjLp μ p 𝕜 F₂ hF₂) =
      indicatorProjLp μ p 𝕜 (F₁ ∩ F₂) (hF₁.inter hF₂) := by
  ext1 f; rw [ContinuousLinearMap.comp_apply, indicatorProjLp_eq_iff]
  filter_upwards [coeFn_indicatorProjLp (𝕜 := 𝕜) hF₂ f,
    coeFn_indicatorProjLp (𝕜 := 𝕜) (hF₁.inter hF₂) f] with x hx₂ hx₁₂
  rw [hx₁₂]; by_cases hx1 : x ∈ F₁ <;> by_cases hx2 : x ∈ F₂ <;> simp [hx1, hx2, hx₂]

/-- Every indicator projection is idempotent. -/
theorem indicatorProjLp_comp_self {F : Set α} (hF : MeasurableSet F) :
    (indicatorProjLp (E := E) μ p 𝕜 F hF).comp (indicatorProjLp μ p 𝕜 F hF) =
      indicatorProjLp μ p 𝕜 F hF := by
  rw [indicatorProjLp_comp_indicatorProjLp, indicatorProjLp_congr (Set.inter_self F)]

/-- Indicator projections commute with each other. -/
theorem indicatorProjLp_comm {F₁ F₂ : Set α} (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) :
    (indicatorProjLp (E := E) μ p 𝕜 F₁ hF₁).comp (indicatorProjLp μ p 𝕜 F₂ hF₂) =
      (indicatorProjLp μ p 𝕜 F₂ hF₂).comp (indicatorProjLp μ p 𝕜 F₁ hF₁) := by
  rw [indicatorProjLp_comp_indicatorProjLp, indicatorProjLp_comp_indicatorProjLp,
    indicatorProjLp_congr (Set.inter_comm F₁ F₂)]

/-- Post-composing a larger indicator projection by a smaller one yields the smaller projection
(`P_{F₁} ∘L P_{F₂} = P_{F₁}` when `F₁ ⊆ F₂`). -/
theorem indicatorProjLp_comp_of_subset {F₁ F₂ : Set α} (h : F₁ ⊆ F₂) (hF₁ : MeasurableSet F₁)
    (hF₂ : MeasurableSet F₂) :
    (indicatorProjLp (E := E) μ p 𝕜 F₁ hF₁).comp (indicatorProjLp μ p 𝕜 F₂ hF₂) =
      indicatorProjLp μ p 𝕜 F₁ hF₁ := by
  rw [indicatorProjLp_comp_indicatorProjLp, indicatorProjLp_congr (Set.inter_eq_left.mpr h)]

/-- Pre-composing a larger indicator projection by a smaller one yields the smaller projection
(`P_{F₂} ∘L P_{F₁} = P_{F₁}` when `F₁ ⊆ F₂`). -/
theorem indicatorProjLp_comp_of_subset_right {F₁ F₂ : Set α} (h : F₁ ⊆ F₂)
    (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) :
    (indicatorProjLp (E := E) μ p 𝕜 F₂ hF₂).comp (indicatorProjLp μ p 𝕜 F₁ hF₁) =
      indicatorProjLp μ p 𝕜 F₁ hF₁ := by rw [indicatorProjLp_comm, indicatorProjLp_comp_of_subset h]

/-- The composition of indicator projections onto disjoint sets is zero. -/
theorem indicatorProjLp_comp_of_disjoint {F₁ F₂ : Set α} (h : Disjoint F₁ F₂)
    (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) :
    (indicatorProjLp (E := E) μ p 𝕜 F₁ hF₁).comp (indicatorProjLp μ p 𝕜 F₂ hF₂) = 0 := by
  rw [indicatorProjLp_comp_indicatorProjLp,
    indicatorProjLp_congr h.inter_eq _ MeasurableSet.empty, indicatorProjLp_empty]

/-- Complementary indicator projections sum to the identity operator. -/
@[simp]
theorem indicatorProjLp_add_compl {F : Set α} (hF : MeasurableSet F) :
    indicatorProjLp (E := E) μ p 𝕜 F hF + indicatorProjLp μ p 𝕜 Fᶜ hF.compl = 1 := by
  ext1 f; rw [add_apply, one_apply_eq_self]; refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (indicatorProjLp μ p 𝕜 F hF f)
      (indicatorProjLp μ p 𝕜 Fᶜ hF.compl f),
    coeFn_indicatorProjLp (𝕜 := 𝕜) hF f, coeFn_indicatorProjLp (𝕜 := 𝕜) hF.compl f]
    with x hadd hF_ae hFc_ae
  rw [hadd, Pi.add_apply, hF_ae, hFc_ae]; by_cases hx : x ∈ F <;> simp [hx]

/-- The complementary indicator projection equals `1 - P_F`. -/
theorem indicatorProjLp_compl {F : Set α} (hF : MeasurableSet F) :
    indicatorProjLp (E := E) μ p 𝕜 Fᶜ hF.compl = 1 - indicatorProjLp μ p 𝕜 F hF :=
  eq_sub_iff_add_eq'.mpr (indicatorProjLp_add_compl hF)

/-- The indicator projection onto a disjoint union is the sum of the two projections. -/
theorem indicatorProjLp_union_of_disjoint {F₁ F₂ : Set α} (h : Disjoint F₁ F₂)
    (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂) :
    indicatorProjLp (E := E) μ p 𝕜 (F₁ ∪ F₂) (hF₁.union hF₂) =
      indicatorProjLp μ p 𝕜 F₁ hF₁ + indicatorProjLp μ p 𝕜 F₂ hF₂ := by
  ext1 f; rw [add_apply, indicatorProjLp_eq_iff]
  filter_upwards [Lp.coeFn_add (indicatorProjLp μ p 𝕜 F₁ hF₁ f)
      (indicatorProjLp μ p 𝕜 F₂ hF₂ f),
    coeFn_indicatorProjLp (𝕜 := 𝕜) hF₁ f, coeFn_indicatorProjLp (𝕜 := 𝕜) hF₂ f]
    with x hadd h1 h2
  rw [hadd, Pi.add_apply, h1, h2, Set.indicator_union_of_disjoint h]

/-- The indicator projection onto a finite pairwise disjoint union equals the sum of the
component projections. -/
theorem indicatorProjLp_biUnion_of_disjoint {ι : Type*} (s : Finset ι) (v : ι → Set α)
    (hv : ∀ i, MeasurableSet (v i)) (hdisj : (s : Set ι).Pairwise (Disjoint on v)) :
    indicatorProjLp (E := E) μ p 𝕜 (⋃ i ∈ s, v i)
        (MeasurableSet.biUnion s.countable_toSet fun i _ ↦ hv i) =
      ∑ i ∈ s, indicatorProjLp μ p 𝕜 (v i) (hv i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
      exact (indicatorProjLp_congr rfl _ MeasurableSet.empty).trans indicatorProjLp_empty
  | @insert a s ha ih =>
      have ha_disj : Disjoint (v a) (⋃ i ∈ s, v i) :=
        Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj (Finset.mem_insert_self a s)
          (Finset.mem_insert_of_mem hi) (fun h_eq ↦ ha (h_eq ▸ hi))
      have hUs := MeasurableSet.biUnion s.countable_toSet fun i _ ↦ hv i
      rw [indicatorProjLp_congr (Finset.set_biUnion_insert a s v) _ ((hv a).union hUs),
        indicatorProjLp_union_of_disjoint ha_disj (hv a) hUs, Finset.sum_insert ha,
        ih (hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

end IndicatorProj

/-! ### Core predicates: `IsLocalType`, `LocallyEquivAt`, `envelopeApprox`, `IsEnvelope` -/

section CoreDefs

variable {α 𝕜 E : Type*} [TopologicalSpace α] [MeasurableSpace α]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Simonenko's local-type property: `A` is of **local type** if `P_{F₁} ∘L A ∘L P_{F₂}` is a
compact operator for every pair of disjoint closed measurable sets `F₁, F₂`. -/
def IsLocalType (A : Lp E p μ →L[𝕜] Lp E p μ) : Prop :=
  ∀ F₁ F₂ : Set α, IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ →
    ∀ (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂),
      IsCompactOperator ((indicatorProjLp μ p 𝕜 F₁ hF₁).comp
        (A.comp (indicatorProjLp μ p 𝕜 F₂ hF₂)))

/-- Definitional unfolding of `IsLocalType`. -/
theorem isLocalType_def (A : Lp E p μ →L[𝕜] Lp E p μ) :
    IsLocalType A ↔
      ∀ F₁ F₂ : Set α, IsClosed F₁ → IsClosed F₂ → Disjoint F₁ F₂ →
        ∀ (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂),
          IsCompactOperator ((indicatorProjLp μ p 𝕜 F₁ hF₁).comp
            (A.comp (indicatorProjLp μ p 𝕜 F₂ hF₂))) := Iff.rfl

/-- Simonenko's local equivalence (`\label{de:local-equiv}`): operators `A, B` on `Lp E p μ` are
**locally equivalent at `x₀`** if for every `ε > 0` there is a measurable neighborhood `u ∈ 𝓝 x₀`
such that both `(A - B) ∘L P_u` and `P_u ∘L (A - B)` have essential norm strictly below `ε`. -/
def LocallyEquivAt (A B : Lp E p μ →L[𝕜] Lp E p μ) (x₀ : α) : Prop :=
  ∀ ε > 0, ∃ u ∈ 𝓝 x₀, ∃ hu : MeasurableSet u,
    ((A - B).comp (indicatorProjLp μ p 𝕜 u hu)).essentialNorm < ε ∧
      ((indicatorProjLp μ p 𝕜 u hu).comp (A - B)).essentialNorm < ε

/-- Definitional unfolding of `LocallyEquivAt`. -/
theorem locallyEquivAt_def (A B : Lp E p μ →L[𝕜] Lp E p μ) (x₀ : α) :
    LocallyEquivAt A B x₀ ↔
      ∀ ε > 0, ∃ u ∈ 𝓝 x₀, ∃ hu : MeasurableSet u,
        ((A - B).comp (indicatorProjLp μ p 𝕜 u hu)).essentialNorm < ε ∧
          ((indicatorProjLp μ p 𝕜 u hu).comp (A - B)).essentialNorm < ε := Iff.rfl

/-- Local equivalence expressed via norms in `ContinuousLinearMap.CalkinAlgebra`. -/
theorem locallyEquivAt_iff_calkinMk (A B : Lp E p μ →L[𝕜] Lp E p μ) (x₀ : α) :
    LocallyEquivAt A B x₀ ↔
      ∀ ε > 0, ∃ u ∈ 𝓝 x₀, ∃ hu : MeasurableSet u,
        ‖(ContinuousLinearMap.calkinMk 𝕜 (Lp E p μ) A -
            ContinuousLinearMap.calkinMk 𝕜 (Lp E p μ) B) *
            ContinuousLinearMap.calkinMk 𝕜 (Lp E p μ) (indicatorProjLp μ p 𝕜 u hu)‖ < ε ∧
          ‖ContinuousLinearMap.calkinMk 𝕜 (Lp E p μ) (indicatorProjLp μ p 𝕜 u hu) *
            (ContinuousLinearMap.calkinMk 𝕜 (Lp E p μ) A -
              ContinuousLinearMap.calkinMk 𝕜 (Lp E p μ) B)‖ < ε := by
  simp only [locallyEquivAt_def, ← map_sub, ← map_mul, ContinuousLinearMap.norm_calkinMk,
    ContinuousLinearMap.mul_def]

/-- Simonenko's envelope predicate (`\S~I.5`): `A` is an **envelope** of the operator family
`Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)` if `A` is locally equivalent to `Ax x` at every `x : α`. -/
def IsEnvelope (A : Lp E p μ →L[𝕜] Lp E p μ) (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) : Prop :=
  ∀ x : α, LocallyEquivAt A (Ax x) x

/-- Definitional unfolding of `IsEnvelope`. -/
theorem isEnvelope_def (A : Lp E p μ →L[𝕜] Lp E p μ)
    (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) :
    IsEnvelope A Ax ↔ ∀ x : α, LocallyEquivAt A (Ax x) x := Iff.rfl

/-- Equivalence characterizing `IsEnvelope A Ax`. -/
theorem isEnvelope_iff (A : Lp E p μ →L[𝕜] Lp E p μ) (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) :
    IsEnvelope A Ax ↔ ∀ x : α, LocallyEquivAt A (Ax x) x := Iff.rfl

/-- Pointwise extraction of local equivalence from an envelope witness. -/
theorem locallyEquivAt_of_isEnvelope {A : Lp E p μ →L[𝕜] Lp E p μ}
    {Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)} (h : IsEnvelope A Ax) (x : α) :
    LocallyEquivAt A (Ax x) x := h x

/-- Constructing an envelope from pointwise local equivalence witnesses. -/
theorem isEnvelope_of_locallyEquivAt {A : Lp E p μ →L[𝕜] Lp E p μ}
    {Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)} (h : ∀ x : α, LocallyEquivAt A (Ax x) x) :
    IsEnvelope A Ax := h

end CoreDefs

section EnvelopeApproxDef

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Finite Riemann-type envelope approximation (`\label{eq:envelope-approx}`):
`∑ j ∈ s, P_{u j} ∘L Ax (x j) ∘L P_{u j}`. -/
noncomputable def envelopeApprox {ι : Type*} (u : ι → Set α) (hu : ∀ j, MeasurableSet (u j))
    (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) (x : ι → α) (s : Finset ι) :
    Lp E p μ →L[𝕜] Lp E p μ :=
  ∑ j ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
    ((Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j)))

/-- Definitional unfolding of `envelopeApprox`. -/
theorem envelopeApprox_def {ι : Type*} (u : ι → Set α) (hu : ∀ j, MeasurableSet (u j))
    (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) (x : ι → α) (s : Finset ι) :
    envelopeApprox u hu Ax x s =
      ∑ j ∈ s, (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        ((Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) := rfl

/-- On pairwise disjoint sets `u`, precomposing `envelopeApprox` with `P_{u j}` (`j ∈ s`)
isolates the `j`-th term `P_{u j} ∘L Ax (x j) ∘L P_{u j}`. -/
theorem envelopeApprox_comp_indicatorProjLp_of_mem {ι : Type*} (u : ι → Set α)
    (hu : ∀ j, MeasurableSet (u j)) (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) (x : ι → α)
    {s : Finset ι} (hdisj : (s : Set ι).Pairwise (Disjoint on u)) {j : ι} (hj : j ∈ s) :
    (envelopeApprox u hu Ax x s).comp (indicatorProjLp μ p 𝕜 (u j) (hu j)) =
      (indicatorProjLp μ p 𝕜 (u j) (hu j)).comp
        ((Ax (x j)).comp (indicatorProjLp μ p 𝕜 (u j) (hu j))) := by
  rw [envelopeApprox_def, ContinuousLinearMap.finsetSum_comp]
  refine (Finset.sum_eq_single j (fun k hk hkj ↦ ?_) (fun hnj ↦ False.elim (hnj hj))).trans ?_
  · rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      indicatorProjLp_comp_of_disjoint (hdisj hk hj hkj) (hu k) (hu j),
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
  · simp only [ContinuousLinearMap.comp_assoc, indicatorProjLp_comp_self]

/-- On pairwise disjoint sets `u`, evaluating `envelopeApprox` on an element `f` supported in
`u j` (`P_{u j} f = f`, `j ∈ s`) reduces to `P_{u j} (Ax (x j) f)`. -/
theorem envelopeApprox_apply_of_mem {ι : Type*} (u : ι → Set α) (hu : ∀ j, MeasurableSet (u j))
    (Ax : α → (Lp E p μ →L[𝕜] Lp E p μ)) (x : ι → α) {s : Finset ι}
    (hdisj : (s : Set ι).Pairwise (Disjoint on u)) {j : ι} (hj : j ∈ s) {f : Lp E p μ}
    (hf : indicatorProjLp μ p 𝕜 (u j) (hu j) f = f) :
    envelopeApprox u hu Ax x s f = indicatorProjLp μ p 𝕜 (u j) (hu j) (Ax (x j) f) := by
  have hcomp := congrArg (fun T : Lp E p μ →L[𝕜] Lp E p μ ↦ T f)
    (envelopeApprox_comp_indicatorProjLp_of_mem u hu Ax x hdisj hj)
  simpa only [ContinuousLinearMap.comp_apply, hf] using hcomp

end EnvelopeApproxDef

end Papers.arxiv_1201_1749.SimonenkoLocal
