module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Averaging operators over
   nondegenerate quadratic surfaces in finite fields", arXiv:1209.1220v2,
   https://arxiv.org/abs/1209.1220v2. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Foundational Measure, Operator, and Quadric Infrastructure

This module develops the foundational measure-theoretic, convolution/averaging, quadratic-form,
and convex-geometric infrastructure for averaging operators over nondegenerate quadratic surfaces in
finite-field vector spaces `Fin d → F`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1209_1220.countMeasure`, `Papers.arxiv_1209_1220.normCountMeasure`:
  counting measure `dm` and normalized counting measure `dx` on `Fin d → F`, together with
  finite-sum `L^p`, Hölder, log-convexity, duality, and Riesz–Thorin interpolation lemmas.
* `Papers.arxiv_1209_1220.normConv`, `Papers.arxiv_1209_1220.surfaceIntegral`,
  `Papers.arxiv_1209_1220.surfaceDensity`, `Papers.arxiv_1209_1220.averagingOp`,
  `Papers.arxiv_1209_1220.averagingOpLinearMap`: normalized convolution, surface measure, and
  averaging operator over subsets of `Fin d → F`.
* `Papers.arxiv_1209_1220.diagQuadric`, `Papers.arxiv_1209_1220.dualDiagQuadric`,
  `Papers.arxiv_1209_1220.quadricSurface`, `Papers.arxiv_1209_1220.ContainsHalfDimSubspace`:
  diagonal and general quadratic surfaces and half-dimensional totally isotropic subspaces.
* `Papers.arxiv_1209_1220.averagingExponentVertices`,
  `Papers.arxiv_1209_1220.averagingExponentPentagon`,
  `Papers.arxiv_1209_1220.DiagQuadricAveragingBounded`,
  `Papers.arxiv_1209_1220.SplitQuadricAveragingBounded`,
  `Papers.arxiv_1209_1220.QuadricFormAveragingBounded`: uniform `L^p → L^r` averaging predicates
  and the five-vertex exponent pentagon together with its half-space characterization.

## Source correspondence

* Section 1 (`\label{Apq}`, Definition 1.1, Remark 1.3,
  Remark 1.4): `normCountMeasure`, `averagingOp`, `diagQuadric`, `quadricSurface`,
  `ContainsHalfDimSubspace`, `averagingExponentVertices`, `averagingExponentPentagon`,
  `mem_averagingExponentPentagon_iff`, `DiagQuadricAveragingBounded`,
  `SplitQuadricAveragingBounded`, `QuadricFormAveragingBounded`.
-/

public section

open scoped BigOperators ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_1209_1220

/-! ### 1. Counting and Normalized Counting Measures and `L^p` API on `Fin d → F` -/

/-- The counting measure `dm` on the finite-dimensional coordinate space `Fin d → F`, equipped with
the discrete measurable space `⊤`. -/
noncomputable def countMeasure (F : Type*) (d : ℕ) : @MeasureTheory.Measure (Fin d → F) ⊤ :=
  @MeasureTheory.Measure.count (Fin d → F) ⊤

/-- Unfolds `countMeasure` to the discrete counting measure on `Fin d → F`. -/
theorem countMeasure_def (F : Type*) (d : ℕ) :
    countMeasure F d = @MeasureTheory.Measure.count (Fin d → F) ⊤ := by rfl

/-- The normalized counting measure `dx` on `Fin d → F`, assigning weight `(|F| ^ d)⁻¹` to each
point. -/
noncomputable def normCountMeasure (F : Type*) [Fintype F] (d : ℕ) :
    @MeasureTheory.Measure (Fin d → F) ⊤ :=
  ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹ • countMeasure F d

/-- Unfolds `normCountMeasure` in terms of `countMeasure`. -/
theorem normCountMeasure_def (F : Type*) [Fintype F] (d : ℕ) :
    normCountMeasure F d = ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹ • countMeasure F d := by rfl

private theorem card_pow_ennreal_ne_zero (F : Type*) [Fintype F] [Nonempty F] (d : ℕ) :
    (Fintype.card F : ℝ≥0∞) ^ d ≠ 0 :=
  pow_ne_zero d (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

private theorem card_pow_ennreal_ne_top (F : Type*) [Fintype F] (d : ℕ) :
    (Fintype.card F : ℝ≥0∞) ^ d ≠ ∞ :=
  ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

private theorem normCountWeight_eq_coe (F : Type*) [Fintype F] [Nonempty F] (d : ℕ) :
    ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹ = ((((Fintype.card F : ℝ≥0) ^ d)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hpos : (Fintype.card F : ℝ≥0) ^ d ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  rw [ENNReal.coe_inv hpos, ENNReal.coe_pow, ENNReal.coe_natCast]

/-- On a nonempty finite base type `F`, `normCountMeasure F d` is a probability measure. -/
theorem isProbabilityMeasure_normCountMeasure (F : Type*) [Fintype F] [Nonempty F] (d : ℕ) :
    @MeasureTheory.IsProbabilityMeasure (Fin d → F) ⊤ (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : MeasurableSingletonClass (Fin d → F) := ⟨fun _ ↦ trivial⟩
  refine ⟨?_⟩
  rw [normCountMeasure_def, countMeasure_def, smul_apply, MeasureTheory.Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  change ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹ * ((Fintype.card F ^ d : ℕ) : ℝ≥0∞) = 1
  rw [Nat.cast_pow]
  exact ENNReal.inv_mul_cancel (card_pow_ennreal_ne_zero F d) (card_pow_ennreal_ne_top F d)

/-- When `F` is nonempty, `normCountMeasure F d` is nonzero. -/
theorem normCountMeasure_ne_zero (F : Type*) [Fintype F] [Nonempty F] (d : ℕ) :
    normCountMeasure F d ≠ 0 := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (normCountMeasure F d) :=
    isProbabilityMeasure_normCountMeasure F d
  exact MeasureTheory.IsProbabilityMeasure.ne_zero (normCountMeasure F d)

/-- Every function on `Fin d → F` with values in a normed group belongs to `L^p` for
`normCountMeasure F d`. -/
theorem memLp_normCountMeasure {F : Type*} [Fintype F] {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : (Fin d → F) → E) (p : ℝ≥0∞) :
    @MeasureTheory.MemLp (Fin d → F) E ⊤ _ _ f p (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : MeasurableSingletonClass (Fin d → F) := ⟨fun _ ↦ trivial⟩
  rcases isEmpty_or_nonempty F with hF | hF
  · cases d with
    | zero =>
      have : Nonempty (Fin 0 → F) := ⟨Fin.elim0⟩
      change MeasureTheory.eLpNorm f p (normCountMeasure F 0) < ∞
      rw [normCountMeasure_def, countMeasure_def]
      simpa using MeasureTheory.eLpNorm_count_lt_top_of_lt fun _ ↦ eNorm_lt_top
    | succ d =>
      have _ : IsEmpty (Fin (d + 1) → F) := ⟨fun v ↦ hF.false (v 0)⟩
      have hf0 : f = 0 := Subsingleton.elim f 0
      change MeasureTheory.eLpNorm f p (normCountMeasure F (d + 1)) < ∞
      rw [hf0]
      exact MeasureTheory.MemLp.zero
  · change MeasureTheory.eLpNorm f p (normCountMeasure F d) < ∞
    rw [normCountMeasure_def, countMeasure_def]
    refine (MeasureTheory.eLpNorm_smul_measure_le _ f p _).trans_lt ?_
    rw [smul_eq_mul]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (card_pow_ennreal_ne_zero F d)))
      (MeasureTheory.eLpNorm_count_lt_top_of_lt fun _ ↦ eNorm_lt_top)

/-- For finite `p ≠ 0`, the `L^p` norm with respect to `normCountMeasure F d` is the normalized
finite `ℓ^p` sum. -/
theorem lpNorm_normCountMeasure_eq_sum {F : Type*} [Fintype F] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (f : (Fin d → F) → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    MeasureTheory.lpNorm f p (normCountMeasure F d) =
      (((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ p.toReal) ^ (p.toReal)⁻¹ := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : MeasurableSingletonClass (Fin d → F) := ⟨fun _ ↦ trivial⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let c : ℝ≥0∞ := ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹
  rw [← MeasureTheory.toReal_eLpNorm, normCountMeasure_def, countMeasure_def]
  change (MeasureTheory.eLpNorm f p (c • MeasureTheory.Measure.count)).toReal = _
  rw [MeasureTheory.eLpNorm_smul_measure_of_ne_top hptop f c .of_discrete,
    MeasureTheory.eLpNorm_count_eq_tsum hp0 hptop, tsum_fintype, one_div]
  have hsum : (∑ i : Fin d → F, ‖f i‖ₑ ^ p.toReal) =
      ENNReal.ofReal (∑ i : Fin d → F, ‖f i‖ ^ p.toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← ofReal_norm (f x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  have hp_inv_eq : p⁻¹.toReal = p.toReal⁻¹ := by simp
  rw [hsum, smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity), hp_inv_eq,
    one_div, ← Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [c, ENNReal.toReal_inv, ENNReal.toReal_pow]

/-- Raising `lpNorm f p (normCountMeasure F d)` to `p.toReal` gives the normalized sum of
`‖f x‖ ^ p.toReal`. -/
theorem lpNorm_normCountMeasure_rpow {F : Type*} [Fintype F] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (f : (Fin d → F) → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    MeasureTheory.lpNorm f p (normCountMeasure F d) ^ p.toReal =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [lpNorm_normCountMeasure_eq_sum f hp0 hptop,
    ← Real.rpow_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)),
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

/-- The `L^1` norm for `normCountMeasure F d` is the average of `‖f x‖` over `Fin d → F`. -/
theorem lpNorm_normCountMeasure_one {F : Type*} [Fintype F] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (f : (Fin d → F) → E) :
    MeasureTheory.lpNorm f 1 (normCountMeasure F d) =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ := by
  simpa using lpNorm_normCountMeasure_rpow f one_ne_zero ENNReal.one_ne_top

/-- The squared `L^2` norm for `normCountMeasure F d` is the average of `‖f x‖ ^ 2`. -/
theorem lpNorm_normCountMeasure_sq {F : Type*} [Fintype F] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (f : (Fin d → F) → E) :
    MeasureTheory.lpNorm f 2 (normCountMeasure F d) ^ 2 =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ 2 := by
  have h := lpNorm_normCountMeasure_rpow f two_ne_zero ENNReal.ofNat_ne_top
  simpa [Real.rpow_two] using h

/-- Pointwise bound by the `L^∞` norm on `normCountMeasure F d`. -/
theorem norm_le_lpNorm_normCountMeasure_top {F : Type*} [Fintype F] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] (f : (Fin d → F) → E) (x : Fin d → F) :
    ‖f x‖ ≤ MeasureTheory.lpNorm f ∞ (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : MeasurableSingletonClass (Fin d → F) := ⟨fun _ ↦ trivial⟩
  let c : ℝ≥0∞ := ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹
  have hc : c ≠ 0 := ENNReal.inv_ne_zero.2 (card_pow_ennreal_ne_top F d)
  rw [← MeasureTheory.toReal_eLpNorm, normCountMeasure_def, countMeasure_def]
  change ‖f x‖ ≤ (MeasureTheory.eLpNorm f ∞ (c • MeasureTheory.Measure.count)).toReal
  rw [MeasureTheory.eLpNorm_smul_measure_of_ne_zero hc f ∞]
  simp only [one_div, ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, smul_eq_mul,
    one_mul]
  have hle : ‖f x‖ₑ ≤ MeasureTheory.eLpNorm f ∞ MeasureTheory.Measure.count :=
    MeasureTheory.eNorm_le_eLpNorm_count f x ENNReal.top_ne_zero
  have htop : MeasureTheory.eLpNorm f ∞ MeasureTheory.Measure.count ≠ ∞ :=
    (MeasureTheory.eLpNorm_count_lt_top_of_lt fun _ ↦ eNorm_lt_top).ne
  rw [← toReal_eNorm (f x)]
  exact (ENNReal.toReal_le_toReal eNorm_lt_top.ne htop).2 hle

/-- Characterization of upper bounds on the `L^∞` norm for `normCountMeasure F d`. -/
theorem lpNorm_normCountMeasure_top_le_iff {F : Type*} [Fintype F] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] (f : (Fin d → F) → E) {C : ℝ} (hC : 0 ≤ C) :
    MeasureTheory.lpNorm f ∞ (normCountMeasure F d) ≤ C ↔ ∀ x, ‖f x‖ ≤ C := by
  refine ⟨fun h x ↦ (norm_le_lpNorm_normCountMeasure_top f x).trans h, fun h ↦ ?_⟩
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : MeasurableSingletonClass (Fin d → F) := ⟨fun _ ↦ trivial⟩
  let c : ℝ≥0∞ := ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹
  have hc : c ≠ 0 := ENNReal.inv_ne_zero.2 (card_pow_ennreal_ne_top F d)
  rw [← MeasureTheory.toReal_eLpNorm, normCountMeasure_def, countMeasure_def]
  change (MeasureTheory.eLpNorm f ∞ (c • MeasureTheory.Measure.count)).toReal ≤ C
  rw [MeasureTheory.eLpNorm_smul_measure_of_ne_zero hc f ∞]
  simp only [one_div, ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, smul_eq_mul,
    one_mul]
  rw [MeasureTheory.eLpNorm_count_top, ← ENNReal.toReal_ofReal hC]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun x ↦ ?_)
  rw [← ofReal_norm (f x)]
  exact ENNReal.ofReal_le_ofReal (h x)

/-- The `L^p` norm of the indicator `E.indicator 1` on `normCountMeasure F d`. -/
theorem lpNorm_normCountMeasure_indicator_one {F : Type*} [Fintype F] {d : ℕ}
    (E : Set (Fin d → F)) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    MeasureTheory.lpNorm (E.indicator (1 : (Fin d → F) → ℂ)) p (normCountMeasure F d) =
      (((Fintype.card F : ℝ) ^ d)⁻¹ * (E.ncard : ℝ)) ^ (p.toReal)⁻¹ := by
  classical
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  rw [lpNorm_normCountMeasure_eq_sum _ hp0 hptop]
  congr 2
  have hsum : (∑ x : Fin d → F, ‖E.indicator (1 : (Fin d → F) → ℂ) x‖ ^ p.toReal) =
      ∑ x : Fin d → F, if x ∈ E then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ E
    · simp [hx]
    · simp [hx, Real.zero_rpow hp_pos.ne']
  rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_one,
    ← Set.ncard_coe_finset (Finset.univ.filter (· ∈ E))]
  congr 2
  ext x
  simp

/-- The `L^1` norm of the indicator `E.indicator 1` on `normCountMeasure F d` is
`(|F| ^ d)⁻¹ * E.ncard`. -/
theorem lpNorm_normCountMeasure_indicator_one_one {F : Type*} [Fintype F] {d : ℕ}
    (E : Set (Fin d → F)) :
    MeasureTheory.lpNorm (E.indicator (1 : (Fin d → F) → ℂ)) 1 (normCountMeasure F d) =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * (E.ncard : ℝ) := by
  simpa using lpNorm_normCountMeasure_indicator_one E one_ne_zero ENNReal.one_ne_top

/-- Squaring the `L^r` norm of a complex-valued function gives the `L^{r / 2}` norm of `f * f`. -/
theorem lpNorm_normCountMeasure_sq_eq_mul_self {F : Type*} [Fintype F] {d : ℕ}
    (f : (Fin d → F) → ℂ) {r : ℝ≥0∞} (hr0 : 0 < r) (hrtop : r ≠ ∞) :
    MeasureTheory.lpNorm f r (normCountMeasure F d) ^ 2 =
      MeasureTheory.lpNorm (fun x ↦ f x * f x) (r / 2) (normCountMeasure F d) := by
  have hr2_ne_zero : r / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hr0.ne', ENNReal.ofNat_ne_top⟩
  have hr2_ne_top : r / 2 ≠ ∞ := ENNReal.div_ne_top hrtop two_ne_zero
  have htoReal : (r / 2).toReal = r.toReal / 2 := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  rw [lpNorm_normCountMeasure_eq_sum f hr0.ne' hrtop,
    lpNorm_normCountMeasure_eq_sum (fun x ↦ f x * f x) hr2_ne_zero hr2_ne_top, htoReal,
    ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))]
  have hexp : r.toReal⁻¹ * (2 : ℕ) = (r.toReal / 2)⁻¹ := by
    push_cast
    ring
  rw [hexp]
  congr 2
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [norm_mul, ← sq, ← Real.rpow_natCast ‖f x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

/-- Minkowski's triangle inequality for `lpNorm` on `normCountMeasure F d`. -/
theorem lpNorm_normCountMeasure_add_le {F : Type*} [Fintype F] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] (f g : (Fin d → F) → E) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MeasureTheory.lpNorm (f + g) p (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f p (normCountMeasure F d) +
        MeasureTheory.lpNorm g p (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  exact MeasureTheory.lpNorm_add_le (memLp_normCountMeasure f p) hp

/-- Finite-sum Minkowski inequality for `lpNorm` on `normCountMeasure F d`. -/
theorem lpNorm_normCountMeasure_sum_le {F : Type*} [Fintype F] {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → (Fin d → F) → E) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    MeasureTheory.lpNorm (∑ i ∈ s, f i) p (normCountMeasure F d) ≤
      ∑ i ∈ s, MeasureTheory.lpNorm (f i) p (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  exact MeasureTheory.lpNorm_sum_le (fun i _ ↦ memLp_normCountMeasure (f i) p) hp

/-- Homogeneity of `lpNorm` on `normCountMeasure F d` under scalar multiplication. -/
theorem lpNorm_normCountMeasure_const_smul {F : Type*} [Fintype F] {d : ℕ} {𝕜 E : Type*}
    [NormedField 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (c : 𝕜) (f : (Fin d → F) → E) (p : ℝ≥0∞) :
    MeasureTheory.lpNorm (c • f) p (normCountMeasure F d) =
      ‖c‖ * MeasureTheory.lpNorm f p (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  simpa [coe_nnNorm] using
    MeasureTheory.lpNorm_const_smul (p := p) c f (normCountMeasure F d)

/-- Pointwise norm domination implies `lpNorm` domination on `normCountMeasure F d`. -/
theorem lpNorm_normCountMeasure_mono {F : Type*} [Fintype F] {d : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {f : (Fin d → F) → E₁}
    {g : (Fin d → F) → E₂} (p : ℝ≥0∞) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    MeasureTheory.lpNorm f p (normCountMeasure F d) ≤
      MeasureTheory.lpNorm g p (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have hg : MeasureTheory.MemLp (fun x ↦ ‖g x‖) p (normCountMeasure F d) :=
    memLp_normCountMeasure (fun x ↦ ‖g x‖) p
  calc MeasureTheory.lpNorm f p (normCountMeasure F d)
      ≤ MeasureTheory.lpNorm (fun x ↦ ‖g x‖) p (normCountMeasure F d) :=
        MeasureTheory.lpNorm_mono_real hg h
    _ = MeasureTheory.lpNorm g p (normCountMeasure F d) :=
        MeasureTheory.lpNorm_norm (memLp_normCountMeasure g p).aestronglyMeasurable p

/-- Monotonicity of `lpNorm` in the exponent `p ≤ q` for the probability measure
`normCountMeasure F d`. -/
theorem lpNorm_normCountMeasure_mono_exponent {F : Type*} [Fintype F] [Nonempty F] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] (f : (Fin d → F) → E) {p q : ℝ≥0∞} (hpq : p ≤ q) :
    MeasureTheory.lpNorm f p (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f q (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : MeasureTheory.IsProbabilityMeasure (normCountMeasure F d) :=
    isProbabilityMeasure_normCountMeasure F d
  rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm]
  exact ENNReal.toReal_mono (memLp_normCountMeasure f q).eLpNorm_ne_top
    (MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- Invariance of `lpNorm` on `normCountMeasure F d` under precomposition by a bijection. -/
theorem lpNorm_normCountMeasure_comp_equiv {F : Type*} [Fintype F] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] (e : (Fin d → F) ≃ (Fin d → F))
    (f : (Fin d → F) → E) (p : ℝ≥0∞) :
    MeasureTheory.lpNorm (f ∘ e) p (normCountMeasure F d) =
      MeasureTheory.lpNorm f p (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne p ∞ with rfl | hptop
  · apply le_antisymm
    · rw [lpNorm_normCountMeasure_top_le_iff _ MeasureTheory.lpNorm_nonneg]
      intro x
      exact norm_le_lpNorm_normCountMeasure_top f (e x)
    · rw [lpNorm_normCountMeasure_top_le_iff _ MeasureTheory.lpNorm_nonneg]
      intro y
      simpa using norm_le_lpNorm_normCountMeasure_top (f ∘ e) (e.symm y)
  · rw [lpNorm_normCountMeasure_eq_sum _ hp0 hptop, lpNorm_normCountMeasure_eq_sum _ hp0 hptop]
    congr 2
    exact e.sum_comp fun y ↦ ‖f y‖ ^ p.toReal

/-- `L^∞ × L^p → L^p` product bound on `normCountMeasure F d`. -/
theorem lpNorm_normCountMeasure_mul_le_top_left {F : Type*} [Fintype F] {d : ℕ}
    (f g : (Fin d → F) → ℂ) (p : ℝ≥0∞) :
    MeasureTheory.lpNorm (fun x ↦ f x * g x) p (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f ∞ (normCountMeasure F d) *
        MeasureTheory.lpNorm g p (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have hf := memLp_normCountMeasure f ∞
  have hg := memLp_normCountMeasure g p
  rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm,
    ← MeasureTheory.toReal_eLpNorm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  change MeasureTheory.eLpNorm (f * g) p (normCountMeasure F d) ≤
    MeasureTheory.eLpNorm f ∞ (normCountMeasure F d) *
      MeasureTheory.eLpNorm g p (normCountMeasure F d)
  exact MeasureTheory.eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hf.aestronglyMeasurable

/-- Hölder's inequality for products on `normCountMeasure F d` when `r⁻¹ = p⁻¹ + q⁻¹`. -/
theorem lpNorm_normCountMeasure_mul_le_holder {F : Type*} [Fintype F] {d : ℕ}
    (f g : (Fin d → F) → ℂ) {p q r : ℝ≥0∞} (hr : r⁻¹ = p⁻¹ + q⁻¹) :
    MeasureTheory.lpNorm (fun x ↦ f x * g x) r (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f p (normCountMeasure F d) *
        MeasureTheory.lpNorm g q (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : ENNReal.HolderTriple p q r := ⟨hr.symm⟩
  have hf := memLp_normCountMeasure f p
  have hg := memLp_normCountMeasure g q
  rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm,
    ← MeasureTheory.toReal_eLpNorm, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) ?_
  change MeasureTheory.eLpNorm (f * g) r (normCountMeasure F d) ≤
    MeasureTheory.eLpNorm f p (normCountMeasure F d) *
      MeasureTheory.eLpNorm g q (normCountMeasure F d)
  exact MeasureTheory.eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- Ready-to-use `L^{3/2}` Hölder product bound controlled by `L^6` and `L^2` norms on
`normCountMeasure F d`. -/
theorem lpNorm_normCountMeasure_mul_three_halves_le {F : Type*} [Fintype F] {d : ℕ}
    (f g : (Fin d → F) → ℂ) :
    MeasureTheory.lpNorm (fun x ↦ f x * g x) (3 / 2 : ℝ≥0∞) (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f 6 (normCountMeasure F d) *
        MeasureTheory.lpNorm g 2 (normCountMeasure F d) := by
  apply lpNorm_normCountMeasure_mul_le_holder
  rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have h1 : (2 : ℝ≥0∞) / 3 = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by norm_num
  have h2 : (6 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = ((6⁻¹ + 2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_inv (by norm_num), ENNReal.coe_inv (by norm_num)]
    norm_num
  rw [h1, h2]
  congr 1
  norm_num

/-- Log-convexity interpolation of `lpNorm` between `L^2` and `L^∞` on `normCountMeasure F d` for
`2 ≤ s`. -/
theorem lpNorm_normCountMeasure_le_l2_rpow_mul_top_rpow {F : Type*} [Fintype F]
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] (f : (Fin d → F) → E) {s : ℝ} (hs : 2 ≤ s) :
    MeasureTheory.lpNorm f (ENNReal.ofReal s) (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f 2 (normCountMeasure F d) ^ (2 / s) *
        MeasureTheory.lpNorm f ∞ (normCountMeasure F d) ^ (1 - 2 / s) := by
  have hs0 : 0 < s := by linarith
  have h2s : 0 ≤ 2 / s := by positivity
  have h12s : 0 ≤ 1 - 2 / s := by
    rw [sub_nonneg, div_le_one hs0]
    exact hs
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have hf2 := memLp_normCountMeasure f 2
  have hftop := memLp_normCountMeasure f ∞
  have hθ : 1 - 2 / s ∈ Set.Icc (0 : ℝ) 1 := ⟨h12s, by linarith⟩
  have hp : (ENNReal.ofReal s)⁻¹ =
      ENNReal.ofReal (1 - (1 - 2 / s)) * (2 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal (1 - 2 / s) * ∞⁻¹ := by
    have hsub : 1 - (1 - 2 / s) = 2 / s := by ring
    rw [hsub, ENNReal.inv_top, mul_zero, add_zero, ← ENNReal.ofReal_inv_of_pos hs0,
      div_eq_mul_inv, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      mul_comm (2 : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      mul_one]
  have key := MeasureTheory.eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow
    (f := f) (μ := normCountMeasure F d) hθ hp
  have hsub : 1 - (1 - 2 / s) = 2 / s := by ring
  rw [hsub] at key
  rw [← MeasureTheory.toReal_eLpNorm, ← MeasureTheory.toReal_eLpNorm,
    ← MeasureTheory.toReal_eLpNorm, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg h2s hf2.eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg h12s hftop.eLpNorm_ne_top)) key

/-- Norming an `L^q` function on `normCountMeasure F d` by normalized bilinear pairings against
`L^{q'}` test functions for Hölder conjugate exponents `q` and `q'`. -/
theorem lpNorm_normCountMeasure_le_of_forall_pairing_le {F : Type*} [Fintype F] [Nonempty F]
    {d : ℕ} {q q' : ℝ≥0∞} [q.HolderConjugate q'] (h : (Fin d → F) → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ g : (Fin d → F) → ℂ,
      ((Fintype.card F : ℝ) ^ d)⁻¹ * ‖∑ x : Fin d → F, h x * g x‖ ≤
        C * MeasureTheory.lpNorm g q' (normCountMeasure F d)) :
    MeasureTheory.lpNorm h q (normCountMeasure F d) ≤ C := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  have _ : MeasurableSingletonClass (Fin d → F) := ⟨fun _ ↦ trivial⟩
  let μ := normCountMeasure F d
  have _ : MeasureTheory.IsProbabilityMeasure μ := isProbabilityMeasure_normCountMeasure F d
  have hh : MeasureTheory.MemLp h q μ := memLp_normCountMeasure h q
  have key : MeasureTheory.eLpNorm h q μ ≤ ENNReal.ofReal C := by
    refine hh.eLpNorm_le_of_forall_enorm_integral_mul_le (q' := q') fun g hg ↦ ?_
    have hint : ∫ x, h x * g x ∂μ =
        (((Fintype.card F : ℂ) ^ d)⁻¹) * ∑ x : Fin d → F, h x * g x := by
      let c : ℝ≥0 := ((Fintype.card F : ℝ≥0) ^ d)⁻¹
      have hc_eq : ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹ = (c : ℝ≥0∞) := normCountWeight_eq_coe F d
      change ∫ x, h x * g x ∂(normCountMeasure F d) = _
      rw [normCountMeasure_def, countMeasure_def, hc_eq]
      change ∫ x, h x * g x ∂(c • MeasureTheory.Measure.count) = _
      rw [MeasureTheory.integral_smul_nnreal_measure, MeasureTheory.integral_count]
      simp [c, Algebra.smul_def]
    rw [hint, ← ofReal_norm, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
      ← MeasureTheory.ofReal_lpNorm hg, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hpair g)
  rw [← MeasureTheory.toReal_eLpNorm, ← ENNReal.toReal_ofReal hC]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top key

/-- Riesz–Thorin complex interpolation theorem specialized to complex-linear operators on
`(Fin d → F, normCountMeasure F d)`. -/
theorem rieszThorin_normCountMeasure {F : Type*} [Fintype F] [Nonempty F] {d : ℕ}
    (T : ((Fin d → F) → ℂ) →ₗ[ℂ] ((Fin d → F) → ℂ))
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, MeasureTheory.lpNorm (T f) q₀ (normCountMeasure F d) ≤
      M₀ * MeasureTheory.lpNorm f p₀ (normCountMeasure F d))
    (h₁ : ∀ f, MeasureTheory.lpNorm (T f) q₁ (normCountMeasure F d) ≤
      M₁ * MeasureTheory.lpNorm f p₁ (normCountMeasure F d))
    (f : (Fin d → F) → ℂ) :
    MeasureTheory.lpNorm (T f) q (normCountMeasure F d) ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * MeasureTheory.lpNorm f p (normCountMeasure F d) := by
  let _ : MeasurableSpace (Fin d → F) := ⊤
  let μ := normCountMeasure F d
  have _ : MeasureTheory.IsProbabilityMeasure μ := isProbabilityMeasure_normCountMeasure F d
  let toSimple : ((Fin d → F) → ℂ) → MeasureTheory.SimpleFunc (Fin d → F) ℂ := fun g ↦
    { toFun := g
      measurableSet_fiber' := fun _ ↦ trivial
      finite_range' := Set.toFinite _ }
  let mkAE (u : (Fin d → F) → ℂ) : (Fin d → F) →ₘ[μ] ℂ :=
    MeasureTheory.AEEqFun.mk u (.of_discrete : MeasureTheory.AEStronglyMeasurable u μ)
  let TS : MeasureTheory.SimpleFunc (Fin d → F) ℂ →ₗ[ℂ] ((Fin d → F) →ₘ[μ] ℂ) :=
    { toFun := fun g ↦ mkAE (T g)
      map_add' := fun g₁ g₂ ↦ by
        refine MeasureTheory.AEEqFun.ext ?_
        have h1 : (mkAE (T ⇑(g₁ + g₂))) =ᵐ[μ] T ⇑(g₁ + g₂) :=
          MeasureTheory.AEEqFun.coeFn_mk (T ⇑(g₁ + g₂)) _
        have h2 : (mkAE (T ⇑g₁)) =ᵐ[μ] T ⇑g₁ := MeasureTheory.AEEqFun.coeFn_mk (T ⇑g₁) _
        have h3 : (mkAE (T ⇑g₂)) =ᵐ[μ] T ⇑g₂ := MeasureTheory.AEEqFun.coeFn_mk (T ⇑g₂) _
        have hadd := MeasureTheory.AEEqFun.coeFn_add (mkAE (T ⇑g₁)) (mkAE (T ⇑g₂))
        filter_upwards [h1, h2, h3, hadd] with x hx1 hx2 hx3 hxadd
        have hcoe : (⇑(g₁ + g₂) : (Fin d → F) → ℂ) = ⇑g₁ + ⇑g₂ := rfl
        have heq1 : (mkAE (T ⇑(g₁ + g₂))) x = T ⇑(g₁ + g₂) x := hx1
        have heq2 : (mkAE (T ⇑g₁)) x = T ⇑g₁ x := hx2
        have heq3 : (mkAE (T ⇑g₂)) x = T ⇑g₂ x := hx3
        have heqa : (mkAE (T ⇑g₁) + mkAE (T ⇑g₂)) x = (mkAE (T ⇑g₁)) x + (mkAE (T ⇑g₂)) x :=
          hxadd
        rw [heq1, heqa, heq2, heq3, hcoe, map_add, Pi.add_apply]
      map_smul' := fun c g ↦ by
        refine MeasureTheory.AEEqFun.ext ?_
        have h1 : (mkAE (T ⇑(c • g))) =ᵐ[μ] T ⇑(c • g) :=
          MeasureTheory.AEEqFun.coeFn_mk (T ⇑(c • g)) _
        have h2 : (mkAE (T ⇑g)) =ᵐ[μ] T ⇑g := MeasureTheory.AEEqFun.coeFn_mk (T ⇑g) _
        have hsmul := MeasureTheory.AEEqFun.coeFn_smul c (mkAE (T ⇑g))
        filter_upwards [h1, h2, hsmul] with x hx1 hx2 hxsmul
        have hcoe : (⇑(c • g) : (Fin d → F) → ℂ) = c • ⇑g := rfl
        have heq1 : (mkAE (T ⇑(c • g))) x = T ⇑(c • g) x := hx1
        have heq2 : (mkAE (T ⇑g)) x = T ⇑g x := hx2
        have heqs : (c • mkAE (T ⇑g)) x = c * (mkAE (T ⇑g)) x := hxsmul
        change (mkAE (T ⇑(c • g))) x = (c • mkAE (T ⇑g)) x
        rw [heq1, heqs, heq2, hcoe, map_smul, Pi.smul_apply, smul_eq_mul] }
  let M₀' : ℝ≥0 := ⟨M₀, hM₀⟩
  let M₁' : ℝ≥0 := ⟨M₁, hM₁⟩
  have hTS_eLpNorm : ∀ (g : MeasureTheory.SimpleFunc (Fin d → F) ℂ) (s : ℝ≥0∞),
      MeasureTheory.eLpNorm (TS g) s μ = MeasureTheory.eLpNorm (T g) s μ := fun g s ↦
    MeasureTheory.eLpNorm_congr_ae (MeasureTheory.AEEqFun.coeFn_mk (T g) _)
  have h₀' : ∀ g : MeasureTheory.SimpleFunc (Fin d → F) ℂ,
      MeasureTheory.eLpNorm (TS g) q₀ μ ≤ M₀' * MeasureTheory.eLpNorm g p₀ μ := by
    intro g
    have hM0_eq : (M₀' : ℝ) = M₀ := rfl
    rw [hTS_eLpNorm, ← MeasureTheory.ofReal_lpNorm (memLp_normCountMeasure (T g) q₀),
      ← MeasureTheory.ofReal_lpNorm (memLp_normCountMeasure g p₀), ← ENNReal.ofReal_coe_nnreal,
      hM0_eq, ← ENNReal.ofReal_mul hM₀]
    exact ENNReal.ofReal_le_ofReal (h₀ g)
  have h₁' : ∀ g : MeasureTheory.SimpleFunc (Fin d → F) ℂ,
      MeasureTheory.eLpNorm (TS g) q₁ μ ≤ M₁' * MeasureTheory.eLpNorm g p₁ μ := by
    intro g
    have hM1_eq : (M₁' : ℝ) = M₁ := rfl
    rw [hTS_eLpNorm, ← MeasureTheory.ofReal_lpNorm (memLp_normCountMeasure (T g) q₁),
      ← MeasureTheory.ofReal_lpNorm (memLp_normCountMeasure g p₁), ← ENNReal.ofReal_coe_nnreal,
      hM1_eq, ← ENNReal.ofReal_mul hM₁]
    exact ENNReal.ofReal_le_ofReal (h₁ g)
  have key := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm (T := TS) (μ := μ) (ν := μ)
    hq₀ hq₁ hθ hp hq h₀' h₁' (toSimple f)
  rw [hTS_eLpNorm] at key
  have hfin : (↑(M₀' ^ (1 - θ) * M₁' ^ θ) : ℝ≥0∞) * MeasureTheory.eLpNorm (toSimple f) p μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (memLp_normCountMeasure f p).eLpNorm_ne_top
  have hreal := ENNReal.toReal_mono hfin key
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
    at hreal
  exact hreal

/-! ### 2. Normalized Convolution, Surface Measure, Averaging Operator & Quadratic Surfaces -/

/-- Normalized convolution `(f * g)(x) = (|F| ^ d)⁻¹ ∑_y f(x - y) g(y)` on `(Fin d → F, dx)`. -/
noncomputable def normConv {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (f g : (Fin d → F) → ℂ) (x : Fin d → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f (x - y) * g y

/-- Unfolds `normConv` at the function level. -/
theorem normConv_def {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (f g : (Fin d → F) → ℂ) :
    normConv f g = fun x ↦ ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f (x - y) * g y := by
  rfl

theorem normConv_apply {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (f g : (Fin d → F) → ℂ) (x : Fin d → F) :
    normConv f g x = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ y : Fin d → F, f (x - y) * g y := by rfl

theorem normConv_add_left {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (f₁ f₂ g : (Fin d → F) → ℂ) :
    normConv (f₁ + f₂) g = normConv f₁ g + normConv f₂ g := by
  ext x
  simp [normConv_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem normConv_add_right {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (f g₁ g₂ : (Fin d → F) → ℂ) :
    normConv f (g₁ + g₂) = normConv f g₁ + normConv f g₂ := by
  ext x
  simp [normConv_apply, mul_add, Finset.sum_add_distrib]

theorem normConv_smul_left {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (c : ℂ) (f g : (Fin d → F) → ℂ) :
    normConv (c • f) g = c • normConv f g := by
  ext x
  simp only [normConv_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ y : Fin d → F, c * f (x - y) * g y) =
      c * ∑ y : Fin d → F, f (x - y) * g y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hsum]
  ring

theorem normConv_sum_left {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → (Fin d → F) → ℂ) (g : (Fin d → F) → ℂ) :
    normConv (∑ i ∈ s, f i) g = ∑ i ∈ s, normConv (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [normConv_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, normConv_add_left, ih, Finset.sum_insert ha]

theorem normConv_comm {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (f g : (Fin d → F) → ℂ) :
    normConv f g = normConv g f := by
  ext x
  simp only [normConv_apply]
  congr 1
  rw [← Equiv.sum_comp (Equiv.subLeft x) (fun y ↦ g (x - y) * f y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [mul_comm]

/-- Young's `L^1 * L^∞ → L^∞` convolution inequality on `(Fin d → F, dx)`. -/
theorem lpNorm_normConv_le_mul_top {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (f g : (Fin d → F) → ℂ) :
    MeasureTheory.lpNorm (normConv f g) ∞ (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f 1 (normCountMeasure F d) *
        MeasureTheory.lpNorm g ∞ (normCountMeasure F d) := by
  have _ : Nonempty F := ⟨0⟩
  rw [lpNorm_normCountMeasure_top_le_iff _ (mul_nonneg MeasureTheory.lpNorm_nonneg
    MeasureTheory.lpNorm_nonneg)]
  intro x
  rw [normConv_apply, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
    lpNorm_normCountMeasure_one]
  calc ((Fintype.card F : ℝ) ^ d)⁻¹ * ‖∑ y : Fin d → F, f (x - y) * g y‖
      ≤ ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ y : Fin d → F, ‖f (x - y) * g y‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ ((Fintype.card F : ℝ) ^ d)⁻¹ *
        ∑ y : Fin d → F, ‖f (x - y)‖ * MeasureTheory.lpNorm g ∞ (normCountMeasure F d) := by
        gcongr with y
        rw [norm_mul]
        gcongr
        exact norm_le_lpNorm_normCountMeasure_top g y
    _ = (((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ y : Fin d → F, ‖f (x - y)‖) *
        MeasureTheory.lpNorm g ∞ (normCountMeasure F d) := by
        rw [← Finset.sum_mul, mul_assoc]
    _ = (((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ y : Fin d → F, ‖f y‖) *
        MeasureTheory.lpNorm g ∞ (normCountMeasure F d) := by
        congr 2
        exact Equiv.sum_comp (Equiv.subLeft x) (fun y ↦ ‖f y‖)

/-- Since `normConv f 1` is constant of modulus at most `‖f‖_{L^1(dx)}`, its `L^r` norm is bounded
by `‖f‖_{L^p(dx)}` for all `1 ≤ p` and all `r : ℝ≥0∞`. -/
theorem lpNorm_normConv_one_le {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (f : (Fin d → F) → ℂ) {p r : ℝ≥0∞} (hp : 1 ≤ p) :
    MeasureTheory.lpNorm (normConv f 1) r (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f p (normCountMeasure F d) := by
  have _ : Nonempty F := ⟨0⟩
  have htop1 : MeasureTheory.lpNorm (1 : (Fin d → F) → ℂ) ∞ (normCountMeasure F d) ≤ 1 := by
    rw [lpNorm_normCountMeasure_top_le_iff _ zero_le_one]
    intro x
    simp
  calc MeasureTheory.lpNorm (normConv f 1) r (normCountMeasure F d)
      ≤ MeasureTheory.lpNorm (normConv f 1) ∞ (normCountMeasure F d) :=
        lpNorm_normCountMeasure_mono_exponent _ le_top
    _ ≤ MeasureTheory.lpNorm f 1 (normCountMeasure F d) *
        MeasureTheory.lpNorm (1 : (Fin d → F) → ℂ) ∞ (normCountMeasure F d) :=
        lpNorm_normConv_le_mul_top f 1
    _ ≤ MeasureTheory.lpNorm f 1 (normCountMeasure F d) * 1 :=
        mul_le_mul_of_nonneg_left htop1 MeasureTheory.lpNorm_nonneg
    _ = MeasureTheory.lpNorm f 1 (normCountMeasure F d) := mul_one _
    _ ≤ MeasureTheory.lpNorm f p (normCountMeasure F d) :=
        lpNorm_normCountMeasure_mono_exponent f hp

/-- Normalized surface integral `(|V|)⁻¹ ∑_{x ∈ V} f(x)` over a subset `V ⊆ Fin d → F`. -/
noncomputable def surfaceIntegral {F : Type*} [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) : ℂ :=
  (V.ncard : ℂ)⁻¹ * ∑ x : Fin d → F, V.indicator f x

/-- Unfolds `surfaceIntegral`. -/
theorem surfaceIntegral_def {F : Type*} [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) :
    surfaceIntegral V f = (V.ncard : ℂ)⁻¹ * ∑ x : Fin d → F, V.indicator f x := by rfl

/-- Radon–Nikodym density `dσ / dx` of the normalized surface measure on `V` with respect to
`normCountMeasure F d`, taking value `|F| ^ d / |V|` on `V` and `0` off `V`. -/
noncomputable def surfaceDensity {F : Type*} [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) : (Fin d → F) → ℂ :=
  V.indicator (fun _ ↦ ((Fintype.card F : ℂ) ^ d) / (V.ncard : ℂ))

/-- Unfolds `surfaceDensity`. -/
theorem surfaceDensity_def {F : Type*} [Fintype F] {d : ℕ} (V : Set (Fin d → F)) :
    surfaceDensity V = V.indicator (fun _ ↦ ((Fintype.card F : ℂ) ^ d) / (V.ncard : ℂ)) := by rfl

/-- The averaging operator `A_V f(x) = (|V|)⁻¹ ∑_{y ∈ V} f(x - y)` over `V ⊆ Fin d → F`. -/
noncomputable def averagingOp {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) (x : Fin d → F) : ℂ :=
  (V.ncard : ℂ)⁻¹ * ∑ y : Fin d → F, V.indicator (fun y ↦ f (x - y)) y

/-- Unfolds `averagingOp`. -/
theorem averagingOp_def {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) (x : Fin d → F) :
    averagingOp V f x = (V.ncard : ℂ)⁻¹ * ∑ y : Fin d → F, V.indicator (fun y ↦ f (x - y)) y := by
  rfl

/-- The averaging operator `averagingOp V` bundled as a `ℂ`-linear endomorphism of
`(Fin d → F) → ℂ`. -/
noncomputable def averagingOpLinearMap {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) : ((Fin d → F) → ℂ) →ₗ[ℂ] ((Fin d → F) → ℂ) where
  toFun := averagingOp V
  map_add' f g := by
    ext x
    simp only [averagingOp_def, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ V <;> simp [hy]
  map_smul' c f := by
    ext x
    simp only [averagingOp_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ y : Fin d → F, V.indicator (fun y ↦ c * f (x - y)) y) =
        c * ∑ y : Fin d → F, V.indicator (fun y ↦ f (x - y)) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ V <;> simp [hy]
    rw [hsum]
    ring

@[simp, grind =]
theorem averagingOpLinearMap_apply {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) :
    averagingOpLinearMap V f = averagingOp V f := by rfl

/-- The averaging operator `averagingOp V f` equals the normalized convolution
`normConv f (surfaceDensity V)`. -/
theorem averagingOp_eq_normConv_surfaceDensity {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) :
    averagingOp V f = normConv f (surfaceDensity V) := by
  have _ : Nonempty F := ⟨0⟩
  have hcard : ((Fintype.card F : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  ext x
  rw [averagingOp_def, normConv_apply, surfaceDensity_def]
  have hsum : (∑ y : Fin d → F,
      f (x - y) * V.indicator (fun _ ↦ (Fintype.card F : ℂ) ^ d / (V.ncard : ℂ)) y) =
      ((Fintype.card F : ℂ) ^ d * (V.ncard : ℂ)⁻¹) *
        ∑ y : Fin d → F, V.indicator (fun y ↦ f (x - y)) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ V
    · simp [hy, div_eq_mul_inv]
      ring
    · simp [hy]
  rw [hsum, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

private theorem sum_indicator_const_one {α : Type*} [Fintype α] (V : Set α) :
    (∑ y : α, V.indicator (fun _ ↦ (1 : ℝ)) y) = (V.ncard : ℝ) := by
  classical
  have h : (∑ y : α, V.indicator (fun _ ↦ (1 : ℝ)) y) =
      ∑ y : α, if y ∈ V then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ V <;> simp [hy]
  rw [h, ← Finset.sum_filter, Finset.sum_const, nsmul_one,
    ← Set.ncard_coe_finset (Finset.univ.filter (· ∈ V))]
  congr 1
  simp [Finset.coe_filter]

/-- Pointwise triangle inequality for `averagingOp`: `‖averagingOp V f x‖` is bounded by the real
part of `averagingOp V (fun y ↦ (‖f y‖ : ℂ)) x`. -/
theorem norm_averagingOp_le_averagingOp_ofReal_norm {F : Type*} [AddCommGroup F] [Fintype F]
    {d : ℕ} (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) (x : Fin d → F) :
    ‖averagingOp V f x‖ ≤ (averagingOp V (fun y ↦ (‖f y‖ : ℂ)) x).re := by
  have hre : (averagingOp V (fun y ↦ (‖f y‖ : ℂ)) x).re =
      (V.ncard : ℝ)⁻¹ * ∑ y : Fin d → F, V.indicator (fun y ↦ ‖f (x - y)‖) y := by
    have hcoe : averagingOp V (fun y ↦ (‖f y‖ : ℂ)) x =
        (((V.ncard : ℝ)⁻¹ * ∑ y : Fin d → F, V.indicator (fun y ↦ ‖f (x - y)‖) y : ℝ) : ℂ) := by
      rw [averagingOp_def]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ V <;> simp [hy]
    rw [hcoe, Complex.ofReal_re]
  rw [hre, averagingOp_def, norm_mul, norm_inv, Complex.norm_natCast]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  by_cases hy : y ∈ V <;> simp [hy]

/-- Monotonicity of `averagingOp V` on real-valued functions embedded in `ℂ`. -/
theorem averagingOp_ofReal_mono {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) {g₁ g₂ : (Fin d → F) → ℝ} (hle : ∀ y, g₁ y ≤ g₂ y) (x : Fin d → F) :
    (averagingOp V (fun y ↦ (g₁ y : ℂ)) x).re ≤
      (averagingOp V (fun y ↦ (g₂ y : ℂ)) x).re := by
  have hre : ∀ g : (Fin d → F) → ℝ,
      (averagingOp V (fun y ↦ (g y : ℂ)) x).re =
        (V.ncard : ℝ)⁻¹ * ∑ y : Fin d → F, V.indicator (fun y ↦ g (x - y)) y := by
    intro g
    have hcoe : averagingOp V (fun y ↦ (g y : ℂ)) x =
        (((V.ncard : ℝ)⁻¹ * ∑ y : Fin d → F, V.indicator (fun y ↦ g (x - y)) y : ℝ) : ℂ) := by
      rw [averagingOp_def]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ V <;> simp [hy]
    rw [hcoe, Complex.ofReal_re]
  rw [hre, hre]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (by positivity)
  by_cases hy : y ∈ V
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    exact hle (x - y)
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

/-- Pointwise domination `‖f y‖ ≤ g y` transfers to `L^r` domination for `averagingOp V`. -/
theorem lpNorm_averagingOp_le_of_norm_le {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) (g : (Fin d → F) → ℝ)
    (hle : ∀ y, ‖f y‖ ≤ g y) (r : ℝ≥0∞) :
    MeasureTheory.lpNorm (averagingOp V f) r (normCountMeasure F d) ≤
      MeasureTheory.lpNorm (averagingOp V (fun y ↦ (g y : ℂ))) r (normCountMeasure F d) := by
  refine lpNorm_normCountMeasure_mono r fun x ↦ ?_
  calc ‖averagingOp V f x‖
      ≤ (averagingOp V (fun y ↦ (‖f y‖ : ℂ)) x).re :=
        norm_averagingOp_le_averagingOp_ofReal_norm V f x
    _ ≤ (averagingOp V (fun y ↦ (g y : ℂ)) x).re :=
        averagingOp_ofReal_mono V hle x
    _ ≤ ‖averagingOp V (fun y ↦ (g y : ℂ)) x‖ := Complex.re_le_norm _

/-- Contraction of `averagingOp V` on `L^∞(dx)` for every subset `V`. -/
theorem lpNorm_averagingOp_top_le {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) :
    MeasureTheory.lpNorm (averagingOp V f) ∞ (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f ∞ (normCountMeasure F d) := by
  have _ : Nonempty F := ⟨0⟩
  rw [lpNorm_normCountMeasure_top_le_iff _ MeasureTheory.lpNorm_nonneg]
  intro x
  rw [averagingOp_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc (V.ncard : ℝ)⁻¹ * ‖∑ y : Fin d → F, V.indicator (fun y ↦ f (x - y)) y‖
      ≤ (V.ncard : ℝ)⁻¹ * ∑ y : Fin d → F, ‖V.indicator (fun y ↦ f (x - y)) y‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (V.ncard : ℝ)⁻¹ * ∑ y : Fin d → F,
        V.indicator (fun _ ↦ MeasureTheory.lpNorm f ∞ (normCountMeasure F d)) y := by
        gcongr with y
        by_cases hy : y ∈ V
        · simp [hy, norm_le_lpNorm_normCountMeasure_top f (x - y)]
        · simp [hy]
    _ = (V.ncard : ℝ)⁻¹ * ((∑ y : Fin d → F, V.indicator (fun _ ↦ (1 : ℝ)) y) *
        MeasureTheory.lpNorm f ∞ (normCountMeasure F d)) := by
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ V <;> simp [hy]
    _ ≤ MeasureTheory.lpNorm f ∞ (normCountMeasure F d) := by
        rw [sum_indicator_const_one, ← mul_assoc]
        rcases eq_or_ne V.ncard 0 with h0 | h0
        · simp [h0, MeasureTheory.lpNorm_nonneg]
        · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 h0), one_mul]

/-- Contraction of `averagingOp V` on `L^1(dx)` for every subset `V`. -/
theorem lpNorm_averagingOp_one_le {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) :
    MeasureTheory.lpNorm (averagingOp V f) 1 (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f 1 (normCountMeasure F d) := by
  have _ : Nonempty F := ⟨0⟩
  rw [lpNorm_normCountMeasure_one, lpNorm_normCountMeasure_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ x : Fin d → F, ‖averagingOp V f x‖
      ≤ ∑ x : Fin d → F, (V.ncard : ℝ)⁻¹ *
        ∑ y : Fin d → F, V.indicator (fun y ↦ ‖f (x - y)‖) y := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [averagingOp_def, norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        by_cases hy : y ∈ V <;> simp [hy]
    _ = (V.ncard : ℝ)⁻¹ * ∑ y : Fin d → F,
        V.indicator (fun y ↦ ∑ x : Fin d → F, ‖f (x - y)‖) y := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ V <;> simp [hy]
    _ = (V.ncard : ℝ)⁻¹ * ((∑ y : Fin d → F, V.indicator (fun _ ↦ (1 : ℝ)) y) *
        ∑ x : Fin d → F, ‖f x‖) := by
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ V
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
          exact Equiv.sum_comp (Equiv.subRight y) (fun x ↦ ‖f x‖)
        · simp [hy]
    _ ≤ ∑ x : Fin d → F, ‖f x‖ := by
        rw [sum_indicator_const_one, ← mul_assoc]
        rcases eq_or_ne V.ncard 0 with h0 | h0
        · rw [h0, Nat.cast_zero, inv_zero, zero_mul, zero_mul]
          exact Finset.sum_nonneg fun x _ ↦ norm_nonneg (f x)
        · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 h0), one_mul]

/-- Young's contraction `‖averagingOp V f‖_{L^r(dx)} ≤ ‖f‖_{L^p(dx)}` for all `1 ≤ r ≤ p`. -/
theorem lpNorm_averagingOp_le_of_le {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ) {p r : ℝ≥0∞} (hr : 1 ≤ r) (hrp : r ≤ p) :
    MeasureTheory.lpNorm (averagingOp V f) r (normCountMeasure F d) ≤
      MeasureTheory.lpNorm f p (normCountMeasure F d) := by
  have _ : Nonempty F := ⟨0⟩
  suffices hdiag : ∀ s : ℝ≥0∞, 1 ≤ s →
      MeasureTheory.lpNorm (averagingOp V f) s (normCountMeasure F d) ≤
        MeasureTheory.lpNorm f s (normCountMeasure F d) by
    exact (hdiag r hr).trans (lpNorm_normCountMeasure_mono_exponent f hrp)
  intro s hs
  rcases hs.eq_or_lt with rfl | hs1
  · exact lpNorm_averagingOp_one_le V f
  rcases eq_or_ne s ∞ with rfl | hstop
  · exact lpNorm_averagingOp_top_le V f
  obtain ⟨θ, hθ, hsθ⟩ := TauCeti.exists_inv_eq_of_mem_Ioo one_ne_zero ⟨hs1, hstop.lt_top⟩
  have h := rieszThorin_normCountMeasure (averagingOpLinearMap V) le_rfl le_top hθ hsθ hsθ
    zero_le_one zero_le_one (fun g ↦ by simpa using lpNorm_averagingOp_one_le V g)
    (fun g ↦ by simpa using lpNorm_averagingOp_top_le V g) f
  simpa using h

/-- When `V` is symmetric (`-V ⊆ V`), `averagingOp V` is symmetric with respect to the bilinear
pairing `∑_x f(x) g(x)`. -/
theorem sum_averagingOp_mul_eq_of_neg_mem {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (hV : ∀ y ∈ V, -y ∈ V) (f g : (Fin d → F) → ℂ) :
    ∑ x : Fin d → F, averagingOp V f x * g x = ∑ x : Fin d → F, f x * averagingOp V g x := by
  have hneg_iff : ∀ y, -y ∈ V ↔ y ∈ V := fun y ↦
    ⟨fun h ↦ by simpa using hV (-y) h, fun h ↦ hV y h⟩
  have hL : (∑ x : Fin d → F, averagingOp V f x * g x) =
      (V.ncard : ℂ)⁻¹ * ∑ x : Fin d → F, ∑ y : Fin d → F,
        V.indicator (fun y ↦ f (x - y) * g x) y := by
    simp_rw [averagingOp_def, mul_assoc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ V <;> simp [hy]
  have hR : (∑ x : Fin d → F, f x * averagingOp V g x) =
      (V.ncard : ℂ)⁻¹ * ∑ x : Fin d → F, ∑ y : Fin d → F,
        V.indicator (fun y ↦ f x * g (x - y)) y := by
    simp_rw [averagingOp_def]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_comm (f x), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ V <;> simp [hy]
  rw [hL, hR]
  congr 1
  rw [Finset.sum_comm]
  have hshift : (∑ y : Fin d → F, ∑ x : Fin d → F, V.indicator (fun y ↦ f (x - y) * g x) y) =
      ∑ y : Fin d → F, ∑ x : Fin d → F, V.indicator (fun y ↦ f x * g (x + y)) y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hy : y ∈ V <;> simp [hy]
  rw [hshift, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.neg (Fin d → F))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Equiv.neg_apply]
  by_cases hy : y ∈ V
  · rw [Set.indicator_of_mem ((hneg_iff y).2 hy), Set.indicator_of_mem hy, sub_eq_add_neg]
  · rw [Set.indicator_of_notMem (mt (hneg_iff y).1 hy), Set.indicator_of_notMem hy]

/-- Duality for `averagingOp V` when `-V ⊆ V`: an `L^p → L^r` bound implies the conjugate
`L^{r'} → L^{p'}` bound with the same constant `C`. -/
theorem lpNorm_averagingOp_dual_of_neg_mem {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (V : Set (Fin d → F)) (hV : ∀ y ∈ V, -y ∈ V)
    {p p' r r' : ℝ≥0∞} [p.HolderConjugate p'] [r.HolderConjugate r']
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ f : (Fin d → F) → ℂ,
      MeasureTheory.lpNorm (averagingOp V f) r (normCountMeasure F d) ≤
        C * MeasureTheory.lpNorm f p (normCountMeasure F d))
    (g : (Fin d → F) → ℂ) :
    MeasureTheory.lpNorm (averagingOp V g) p' (normCountMeasure F d) ≤
      C * MeasureTheory.lpNorm g r' (normCountMeasure F d) := by
  have _ : Nonempty F := ⟨0⟩
  have _ : p'.HolderConjugate p := ‹p.HolderConjugate p'›.symm
  refine lpNorm_normCountMeasure_le_of_forall_pairing_le (q := p') (q' := p)
    (averagingOp V g) (mul_nonneg hC MeasureTheory.lpNorm_nonneg) fun f ↦ ?_
  have hsymm : ∑ x : Fin d → F, averagingOp V g x * f x =
      ∑ x : Fin d → F, averagingOp V f x * g x := by
    rw [sum_averagingOp_mul_eq_of_neg_mem V hV g f]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [hsymm]
  calc ((Fintype.card F : ℝ) ^ d)⁻¹ * ‖∑ x : Fin d → F, averagingOp V f x * g x‖
      ≤ ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖averagingOp V f x * g x‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = MeasureTheory.lpNorm (fun x ↦ averagingOp V f x * g x) 1 (normCountMeasure F d) := by
        rw [lpNorm_normCountMeasure_one]
    _ ≤ MeasureTheory.lpNorm (averagingOp V f) r (normCountMeasure F d) *
        MeasureTheory.lpNorm g r' (normCountMeasure F d) := by
        apply lpNorm_normCountMeasure_mul_le_holder
        simpa using ‹r.HolderConjugate r'›.inv_add_inv_eq_one.symm
    _ ≤ (C * MeasureTheory.lpNorm f p (normCountMeasure F d)) *
        MeasureTheory.lpNorm g r' (normCountMeasure F d) :=
        mul_le_mul_of_nonneg_right (hbdd f) MeasureTheory.lpNorm_nonneg
    _ = C * MeasureTheory.lpNorm g r' (normCountMeasure F d) *
        MeasureTheory.lpNorm f p (normCountMeasure F d) := by ring

/-- Equivariance of `averagingOp` under an additive equivalence of `Fin d → F`. -/
theorem averagingOp_preimage_addEquiv {F : Type*} [AddCommGroup F] [Fintype F] {d : ℕ}
    (e : (Fin d → F) ≃+ (Fin d → F)) (V : Set (Fin d → F)) (f : (Fin d → F) → ℂ)
    (x : Fin d → F) :
    averagingOp (e ⁻¹' V) f x = averagingOp V (f ∘ e.symm) (e x) := by
  have hcard : (e ⁻¹' V).ncard = V.ncard := by
    rw [show (e ⁻¹' V) = (e.toEquiv ⁻¹' V) from rfl, ← Equiv.image_symm_eq_preimage e.toEquiv]
    exact Set.ncard_image_of_injective V e.symm.injective
  rw [averagingOp_def, averagingOp_def, hcard]
  congr 1
  rw [← e.toEquiv.sum_comp (fun y ↦ V.indicator (fun y ↦ (f ∘ e.symm) (e x - y)) y)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have he1 : e.toEquiv y = e y := rfl
  rw [he1]
  by_cases hy : e y ∈ V
  · have hy' : y ∈ e ⁻¹' V := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]
    simp [map_sub]
  · have hy' : y ∉ e ⁻¹' V := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]

/-- Diagonal quadratic surface `{x ∈ Fin d → F | ∑ i, a i * x i ^ 2 = 0}`. -/
def diagQuadric {F : Type*} [CommRing F] {d : ℕ} (a : Fin d → F) : Set (Fin d → F) :=
  {x | ∑ i : Fin d, a i * x i ^ 2 = 0}

/-- Unfolds `diagQuadric`. -/
theorem diagQuadric_def {F : Type*} [CommRing F] {d : ℕ} (a : Fin d → F) :
    diagQuadric a = {x | ∑ i : Fin d, a i * x i ^ 2 = 0} := by rfl

@[simp, grind =]
theorem mem_diagQuadric {F : Type*} [CommRing F] {d : ℕ} {a : Fin d → F} {x : Fin d → F} :
    x ∈ diagQuadric a ↔ ∑ i : Fin d, a i * x i ^ 2 = 0 := by rfl

theorem zero_mem_diagQuadric {F : Type*} [CommRing F] {d : ℕ} (a : Fin d → F) :
    (0 : Fin d → F) ∈ diagQuadric a := by
  simp

theorem neg_mem_diagQuadric {F : Type*} [CommRing F] {d : ℕ} {a : Fin d → F} {x : Fin d → F}
    (hx : x ∈ diagQuadric a) : -x ∈ diagQuadric a := by
  simpa using hx

theorem diagQuadric_nonempty {F : Type*} [CommRing F] {d : ℕ} (a : Fin d → F) :
    (diagQuadric a).Nonempty :=
  ⟨0, zero_mem_diagQuadric a⟩

theorem ncard_diagQuadric_pos {F : Type*} [CommRing F] [Finite F] {d : ℕ} (a : Fin d → F) :
    0 < (diagQuadric a).ncard :=
  (Set.ncard_pos (Set.toFinite _)).2 (diagQuadric_nonempty a)

/-- Identification of `diagQuadric a` with the zero locus of `QuadraticMap.weightedSumSquares F a`.
-/
theorem diagQuadric_eq_zeroLocus_weightedSumSquares {F : Type*} [CommRing F] {d : ℕ}
    (a : Fin d → F) :
    diagQuadric a = {x | QuadraticMap.weightedSumSquares F a x = 0} := by
  ext x
  simp [QuadraticMap.weightedSumSquares_apply, sq]

/-- Dual diagonal quadratic surface `{m ∈ Fin d → F | ∑ i, m i ^ 2 / a i = 0}`. -/
def dualDiagQuadric {F : Type*} [DivisionRing F] {d : ℕ} (a : Fin d → F) : Set (Fin d → F) :=
  {m | ∑ i : Fin d, m i ^ 2 / a i = 0}

/-- Unfolds `dualDiagQuadric`. -/
theorem dualDiagQuadric_def {F : Type*} [DivisionRing F] {d : ℕ} (a : Fin d → F) :
    dualDiagQuadric a = {m | ∑ i : Fin d, m i ^ 2 / a i = 0} := by rfl

@[simp, grind =]
theorem mem_dualDiagQuadric {F : Type*} [DivisionRing F] {d : ℕ} {a : Fin d → F}
    {m : Fin d → F} :
    m ∈ dualDiagQuadric a ↔ ∑ i : Fin d, m i ^ 2 / a i = 0 := by rfl

/-- Over a commutative field, `dualDiagQuadric a` is `diagQuadric (fun i ↦ (a i)⁻¹)`. -/
theorem dualDiagQuadric_eq_diagQuadric_inv {F : Type*} [Field F] {d : ℕ} (a : Fin d → F) :
    dualDiagQuadric a = diagQuadric (fun i ↦ (a i)⁻¹) := by
  ext m
  simp [div_eq_inv_mul]

/-- Quadratic surface `{x ∈ Fin d → F | Q x = 0}` associated to `Q : QuadraticForm F (Fin d → F)`.
-/
def quadricSurface {F : Type*} [CommRing F] {d : ℕ} (Q : QuadraticForm F (Fin d → F)) :
    Set (Fin d → F) :=
  {x | Q x = 0}

/-- Unfolds `quadricSurface`. -/
theorem quadricSurface_def {F : Type*} [CommRing F] {d : ℕ} (Q : QuadraticForm F (Fin d → F)) :
    quadricSurface Q = {x | Q x = 0} := by rfl

@[simp, grind =]
theorem mem_quadricSurface {F : Type*} [CommRing F] {d : ℕ} {Q : QuadraticForm F (Fin d → F)}
    {x : Fin d → F} :
    x ∈ quadricSurface Q ↔ Q x = 0 := by rfl

theorem zero_mem_quadricSurface {F : Type*} [CommRing F] {d : ℕ}
    (Q : QuadraticForm F (Fin d → F)) :
    (0 : Fin d → F) ∈ quadricSurface Q := by simp

theorem neg_mem_quadricSurface {F : Type*} [CommRing F] {d : ℕ}
    {Q : QuadraticForm F (Fin d → F)} {x : Fin d → F} (hx : x ∈ quadricSurface Q) :
    -x ∈ quadricSurface Q := by simpa using hx

theorem quadricSurface_nonempty {F : Type*} [CommRing F] {d : ℕ}
    (Q : QuadraticForm F (Fin d → F)) :
    (quadricSurface Q).Nonempty := ⟨0, zero_mem_quadricSurface Q⟩

/-- Predicate asserting that `S ⊆ Fin d → F` contains a `d / 2`-dimensional `F`-linear subspace. -/
def ContainsHalfDimSubspace {F : Type*} [Field F] {d : ℕ} (S : Set (Fin d → F)) : Prop :=
  ∃ H : Submodule F (Fin d → F), Module.finrank F H = d / 2 ∧ (H : Set (Fin d → F)) ⊆ S

/-- Unfolds `ContainsHalfDimSubspace`. -/
theorem containsHalfDimSubspace_def {F : Type*} [Field F] {d : ℕ} (S : Set (Fin d → F)) :
    ContainsHalfDimSubspace S =
      ∃ H : Submodule F (Fin d → F), Module.finrank F H = d / 2 ∧ (H : Set (Fin d → F)) ⊆ S := by
  rfl

theorem containsHalfDimSubspace_iff {F : Type*} [Field F] {d : ℕ} {S : Set (Fin d → F)} :
    ContainsHalfDimSubspace S ↔
      ∃ H : Submodule F (Fin d → F), Module.finrank F H = d / 2 ∧ (H : Set (Fin d → F)) ⊆ S := by
  rfl

/-- In even dimension `d`, the alternating-sign diagonal quadric `∑ i, (-1) ^ i * x i ^ 2 = 0`
contains the `d / 2`-dimensional subspace of repeated coordinate pairs. -/
theorem containsHalfDimSubspace_alternating_diagQuadric {F : Type*} [Field F] {d : ℕ}
    (hd : Even d) :
    ContainsHalfDimSubspace (diagQuadric (fun i : Fin d ↦ (-1 : F) ^ (i : ℕ))) := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hd
  let φ : (Fin k → F) →ₗ[F] (Fin (2 * k) → F) :=
    { toFun := fun t i ↦ t ⟨i / 2, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    ext j
    have hj := congr_fun h ⟨2 * j.1, by omega⟩
    simpa [φ, Nat.mul_div_right _ zero_lt_two] using hj
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hφ_inj, Module.finrank_fin_fun,
      Nat.mul_div_right _ zero_lt_two]
  · rintro x ⟨t, rfl⟩
    rw [mem_diagQuadric]
    let pairEquiv : Fin k × Fin 2 ≃ Fin (2 * k) :=
      { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ zero_lt_two⟩)
        left_inv := fun ⟨j, r⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun i ↦ by ext; dsimp; omega }
    rw [← pairEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    have h0 : (2 * j.1 + 0) / 2 = j.1 := by omega
    have h1 : (2 * j.1 + 1) / 2 = j.1 := by omega
    have hv0 : (2 * j.1 + 0 : ℕ) = 2 * j.1 := Nat.add_zero _
    have hidx0 : (⟨(2 * j.1 + 0) / 2, by omega⟩ : Fin k) = j := Fin.ext h0
    have hidx1 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext h1
    simp only [pairEquiv, φ, Equiv.coe_fn_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero,
      Fin.val_one]
    rw [hidx0, hidx1, hv0, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, one_mul]
    ring

/-! ### 3. Exponent Pentagon and Uniform Averaging Boundedness Predicates -/

/-- The five vertices of the critical `(1 / p, 1 / r)` region for averaging over split even-rank
quadratic surfaces in dimension `d`. -/
noncomputable def averagingExponentVertices (d : ℕ) : Set (ℝ × ℝ) :=
  {(0, 0), (0, 1), (1, 1),
    (((d : ℝ) ^ 2 - 2 * d + 2) / (d * (d - 1)), 1 / ((d : ℝ) - 1)),
    (((d : ℝ) - 2) / (d - 1), ((d : ℝ) - 2) / (d * (d - 1)))}

/-- Unfolds `averagingExponentVertices`. -/
theorem averagingExponentVertices_def (d : ℕ) :
    averagingExponentVertices d =
      {(0, 0), (0, 1), (1, 1),
        (((d : ℝ) ^ 2 - 2 * d + 2) / (d * (d - 1)), 1 / ((d : ℝ) - 1)),
        (((d : ℝ) - 2) / (d - 1), ((d : ℝ) - 2) / (d * (d - 1)))} := by rfl

/-- The convex hull of `averagingExponentVertices d` in `ℝ × ℝ`. -/
noncomputable def averagingExponentPentagon (d : ℕ) : Set (ℝ × ℝ) :=
  convexHull ℝ (averagingExponentVertices d)

/-- Unfolds `averagingExponentPentagon`. -/
theorem averagingExponentPentagon_def (d : ℕ) :
    averagingExponentPentagon d = convexHull ℝ (averagingExponentVertices d) := by rfl

private theorem combo3_mem_convexHull {S : Set (ℝ × ℝ)} {A B C : ℝ × ℝ}
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) {wa wb wc : ℝ}
    (hwa : 0 ≤ wa) (hwb : 0 ≤ wb) (hwc : 0 ≤ wc) (hsum : wa + wb + wc = 1) :
    wa • A + wb • B + wc • C ∈ convexHull ℝ S := by
  have hconv := convex_convexHull ℝ S
  have hAS := subset_convexHull ℝ S hA
  have hBS := subset_convexHull ℝ S hB
  have hCS := subset_convexHull ℝ S hC
  rcases (add_nonneg hwb hwc).eq_or_lt with hbc0 | hbc_pos
  · have hb0 : wb = 0 := by linarith
    have hc0 : wc = 0 := by linarith
    have ha1 : wa = 1 := by linarith
    simpa [ha1, hb0, hc0] using hAS
  · have hQ : (wb / (wb + wc)) • B + (wc / (wb + wc)) • C ∈ convexHull ℝ S :=
      hconv hBS hCS (by positivity) (by positivity) (by field_simp)
    have hP := hconv hAS hQ hwa hbc_pos.le (by linarith)
    convert hP using 1
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc_pos.ne',
      mul_div_cancel₀ _ hbc_pos.ne', add_assoc]

/-- Half-space characterization of `averagingExponentPentagon d` for `3 ≤ d`. -/
theorem mem_averagingExponentPentagon_iff {d : ℕ} (hd : 3 ≤ d) {x y : ℝ} :
    (x, y) ∈ averagingExponentPentagon d ↔
      0 ≤ x ∧ y ≤ 1 ∧ x ≤ (d : ℝ) * y ∧ (d : ℝ) * x - y ≤ (d : ℝ) - 1 ∧
        (d : ℝ) * (x - y) ≤ (d : ℝ) - 2 := by
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  constructor
  · intro hxy
    let H : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.2 ≤ 1 ∧ p.1 ≤ (d : ℝ) * p.2 ∧
      (d : ℝ) * p.1 - p.2 ≤ (d : ℝ) - 1 ∧ (d : ℝ) * (p.1 - p.2) ≤ (d : ℝ) - 2}
    have hconv : Convex ℝ H := by
      rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁, h1₁, h2₁, h3₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂, h1₂, h2₂, h3₂⟩ a b ha hb hab
      dsimp [H] at hx₁ hy₁ h1₁ h2₁ h3₁ hx₂ hy₂ h1₂ h2₂ h3₂ ⊢
      refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
      · calc a * y₁ + b * y₂ ≤ a * 1 + b * 1 := by gcongr
          _ = 1 := by linarith
      · nlinarith
      · nlinarith
      · nlinarith
    have hverts : averagingExponentVertices d ⊆ H := by
      rintro p (rfl | rfl | rfl | rfl | rfl)
      · refine ⟨le_rfl, zero_le_one, by linarith, by linarith, by linarith⟩
      · refine ⟨le_rfl, le_rfl, by linarith, by linarith, by nlinarith⟩
      · refine ⟨zero_le_one, le_rfl, by linarith, by linarith, by linarith⟩
      · dsimp [H]
        have hnum : 0 ≤ (d : ℝ) ^ 2 - 2 * d + 2 := by nlinarith
        refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
        · rw [div_le_one hd1]; linarith
        · rw [div_le_iff₀ (mul_pos hd0 hd1)]
          have : (d : ℝ) * (1 / ((d : ℝ) - 1)) * ((d : ℝ) * ((d : ℝ) - 1)) = (d : ℝ) ^ 2 := by
            field_simp
          linarith
        · have : (d : ℝ) * (((d : ℝ) ^ 2 - 2 * d + 2) / ((d : ℝ) * ((d : ℝ) - 1))) -
              1 / ((d : ℝ) - 1) = (d : ℝ) - 1 := by
            field_simp
            ring
          linarith
        · have : (d : ℝ) * ((((d : ℝ) ^ 2 - 2 * d + 2) / ((d : ℝ) * ((d : ℝ) - 1))) -
              1 / ((d : ℝ) - 1)) = (d : ℝ) - 2 := by
            field_simp
            ring
          exact le_of_eq this
      · dsimp [H]
        refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
        · rw [div_le_iff₀ (mul_pos hd0 hd1)]
          nlinarith
        · have : (d : ℝ) * (((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 1))) =
              ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
            field_simp
          linarith
        · have : (d : ℝ) * (((d : ℝ) - 2) / ((d : ℝ) - 1)) -
              ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 1)) =
              (d : ℝ) - 1 - 2 / (d : ℝ) := by
            field_simp
            ring
          linarith [div_pos zero_lt_two hd0]
        · have : (d : ℝ) * ((((d : ℝ) - 2) / ((d : ℝ) - 1)) -
              ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 1))) = (d : ℝ) - 2 := by
            field_simp
          exact le_of_eq this
    exact convexHull_min hverts hconv hxy
  · rintro ⟨hx0, hy1, hxdy, hdxy, hdiff⟩
    have hV0 : ((0 : ℝ), (0 : ℝ)) ∈ averagingExponentVertices d := by
      simp [averagingExponentVertices]
    have hV1 : ((0 : ℝ), (1 : ℝ)) ∈ averagingExponentVertices d := by
      simp [averagingExponentVertices]
    have hV2 : ((1 : ℝ), (1 : ℝ)) ∈ averagingExponentVertices d := by
      simp [averagingExponentVertices]
    have hV3 : ((((d : ℝ) ^ 2 - 2 * d + 2) / (d * (d - 1))), 1 / ((d : ℝ) - 1)) ∈
        averagingExponentVertices d := by
      simp [averagingExponentVertices]
    have hV4 : ((((d : ℝ) - 2) / (d - 1)), ((d : ℝ) - 2) / (d * (d - 1))) ∈
        averagingExponentVertices d := by
      simp [averagingExponentVertices]
    rcases le_or_gt x y with hxy | hyx
    · have h := combo3_mem_convexHull hV0 hV1 hV2 (wa := 1 - y) (wb := y - x) (wc := x)
        (by linarith) (by linarith) hx0 (by ring)
      have hxy_eq : ((1 - y) • ((0 : ℝ), (0 : ℝ)) + (y - x) • ((0 : ℝ), (1 : ℝ)) +
          x • ((1 : ℝ), (1 : ℝ))) = (x, y) := by
        ext <;> simp
      rwa [hxy_eq] at h
    · rcases le_or_gt ((d : ℝ) * x) (((d : ℝ) ^ 2 - 2 * d + 2) * y) with hray | hray
      · let w0 := ((d : ℝ) - 1 - ((d : ℝ) * x - y)) / ((d : ℝ) - 1)
        let w2 := (((d : ℝ) ^ 2 - 2 * d + 2) * y - (d : ℝ) * x) /
          (((d : ℝ) - 1) * ((d : ℝ) - 2))
        let w3 := (d : ℝ) * (x - y) / ((d : ℝ) - 2)
        have h := combo3_mem_convexHull hV0 hV2 hV3 (wa := w0) (wb := w2) (wc := w3)
          (div_nonneg (by linarith) hd1.le) (div_nonneg (by linarith) (mul_pos hd1 hd2).le)
          (div_nonneg (mul_nonneg hd0.le (by linarith)) hd2.le) (by
            dsimp [w0, w2, w3]
            field_simp
            ring)
        have hxy_eq : (w0 • ((0 : ℝ), (0 : ℝ)) + w2 • ((1 : ℝ), (1 : ℝ)) +
            w3 • ((((d : ℝ) ^ 2 - 2 * d + 2) / (d * (d - 1))), 1 / ((d : ℝ) - 1))) = (x, y) := by
          ext
          · dsimp [w0, w2, w3]; field_simp; ring
          · dsimp [w0, w2, w3]; field_simp; ring
        rwa [hxy_eq] at h
      · let w0 := ((d : ℝ) - 2 - (d : ℝ) * (x - y)) / ((d : ℝ) - 2)
        let w3 := (d : ℝ) * ((d : ℝ) * y - x) / 2
        let w4 := (d : ℝ) * ((d : ℝ) * x - ((d : ℝ) ^ 2 - 2 * d + 2) * y) / (2 * ((d : ℝ) - 2))
        have h := combo3_mem_convexHull hV0 hV3 hV4 (wa := w0) (wb := w3) (wc := w4)
          (div_nonneg (by linarith) hd2.le) (div_nonneg (mul_nonneg hd0.le (by linarith))
            zero_le_two)
          (div_nonneg (mul_nonneg hd0.le (by linarith)) (by positivity)) (by
            dsimp [w0, w3, w4]
            field_simp
            ring)
        have hxy_eq : (w0 • ((0 : ℝ), (0 : ℝ)) +
            w3 • ((((d : ℝ) ^ 2 - 2 * d + 2) / (d * (d - 1))), 1 / ((d : ℝ) - 1)) +
            w4 • ((((d : ℝ) - 2) / (d - 1)), ((d : ℝ) - 2) / (d * (d - 1)))) = (x, y) := by
          ext
          · dsimp [w0, w3, w4]; field_simp; ring
          · dsimp [w0, w3, w4]; field_simp; ring
        rwa [hxy_eq] at h

/-- Uniform `L^p → L^r` boundedness of `averagingOp` over all finite field extensions `E / F` for a
fixed diagonal weight tuple `a : Fin d → F`. -/
def DiagQuadricAveragingBounded {F : Type} [Field F] {d : ℕ} (a : Fin d → F) (p r : ℝ≥0∞) :
    Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [Field E] [Fintype E] [Algebra F E] (f : (Fin d → E) → ℂ),
    MeasureTheory.lpNorm (averagingOp (diagQuadric (fun i ↦ algebraMap F E (a i))) f) r
      (normCountMeasure E d) ≤ C * MeasureTheory.lpNorm f p (normCountMeasure E d)

/-- Unfolds `DiagQuadricAveragingBounded`. -/
theorem diagQuadricAveragingBounded_def {F : Type} [Field F] {d : ℕ} (a : Fin d → F)
    (p r : ℝ≥0∞) :
    DiagQuadricAveragingBounded a p r =
      ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [Field E] [Fintype E] [Algebra F E] (f : (Fin d → E) → ℂ),
        MeasureTheory.lpNorm (averagingOp (diagQuadric (fun i ↦ algebraMap F E (a i))) f) r
          (normCountMeasure E d) ≤ C * MeasureTheory.lpNorm f p (normCountMeasure E d) := by rfl

theorem diagQuadricAveragingBounded_iff {F : Type} [Field F] {d : ℕ} {a : Fin d → F}
    {p r : ℝ≥0∞} :
    DiagQuadricAveragingBounded a p r ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (E : Type) [Field E] [Fintype E] [Algebra F E] (f : (Fin d → E) → ℂ),
        MeasureTheory.lpNorm (averagingOp (diagQuadric (fun i ↦ algebraMap F E (a i))) f) r
          (normCountMeasure E d) ≤ C * MeasureTheory.lpNorm f p (normCountMeasure E d) := by rfl

/-- Uniform `L^p → L^r` boundedness of `averagingOp (diagQuadric a)` across all odd-characteristic
finite fields `F` and all nondegenerate diagonal quadrics containing a `d / 2`-dimensional
subspace. -/
def SplitQuadricAveragingBounded (d : ℕ) (p r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
    ∀ (a : Fin d → F), (∀ i, a i ≠ 0) → ContainsHalfDimSubspace (diagQuadric a) →
      ∀ (f : (Fin d → F) → ℂ),
        MeasureTheory.lpNorm (averagingOp (diagQuadric a) f) r (normCountMeasure F d) ≤
          C * MeasureTheory.lpNorm f p (normCountMeasure F d)

/-- Unfolds `SplitQuadricAveragingBounded`. -/
theorem splitQuadricAveragingBounded_def (d : ℕ) (p r : ℝ≥0∞) :
    SplitQuadricAveragingBounded d p r =
      ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
        ∀ (a : Fin d → F), (∀ i, a i ≠ 0) → ContainsHalfDimSubspace (diagQuadric a) →
          ∀ (f : (Fin d → F) → ℂ),
            MeasureTheory.lpNorm (averagingOp (diagQuadric a) f) r (normCountMeasure F d) ≤
              C * MeasureTheory.lpNorm f p (normCountMeasure F d) := by rfl

theorem splitQuadricAveragingBounded_iff {d : ℕ} {p r : ℝ≥0∞} :
    SplitQuadricAveragingBounded d p r ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
        ∀ (a : Fin d → F), (∀ i, a i ≠ 0) → ContainsHalfDimSubspace (diagQuadric a) →
          ∀ (f : (Fin d → F) → ℂ),
            MeasureTheory.lpNorm (averagingOp (diagQuadric a) f) r (normCountMeasure F d) ≤
              C * MeasureTheory.lpNorm f p (normCountMeasure F d) := by rfl

/-- Uniform `L^p → L^r` boundedness of `averagingOp (quadricSurface Q)` across all
odd-characteristic finite fields `F` and all nondegenerate quadratic forms `Q` whose zero locus
contains a `d / 2`-dimensional subspace. -/
def QuadricFormAveragingBounded (d : ℕ) (p r : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
    ∀ (Q : QuadraticForm F (Fin d → F)), Q.Nondegenerate →
      ContainsHalfDimSubspace (quadricSurface Q) → ∀ (f : (Fin d → F) → ℂ),
        MeasureTheory.lpNorm (averagingOp (quadricSurface Q) f) r (normCountMeasure F d) ≤
          C * MeasureTheory.lpNorm f p (normCountMeasure F d)

/-- Unfolds `QuadricFormAveragingBounded`. -/
theorem quadricFormAveragingBounded_def (d : ℕ) (p r : ℝ≥0∞) :
    QuadricFormAveragingBounded d p r =
      ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
        ∀ (Q : QuadraticForm F (Fin d → F)), Q.Nondegenerate →
          ContainsHalfDimSubspace (quadricSurface Q) → ∀ (f : (Fin d → F) → ℂ),
            MeasureTheory.lpNorm (averagingOp (quadricSurface Q) f) r (normCountMeasure F d) ≤
              C * MeasureTheory.lpNorm f p (normCountMeasure F d) := by rfl

theorem quadricFormAveragingBounded_iff {d : ℕ} {p r : ℝ≥0∞} :
    QuadricFormAveragingBounded d p r ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 →
        ∀ (Q : QuadraticForm F (Fin d → F)), Q.Nondegenerate →
          ContainsHalfDimSubspace (quadricSurface Q) → ∀ (f : (Fin d → F) → ℂ),
            MeasureTheory.lpNorm (averagingOp (quadricSurface Q) f) r (normCountMeasure F d) ≤
              C * MeasureTheory.lpNorm f p (normCountMeasure F d) := by rfl

/-- Over a field in which `2` is invertible, `Q.Nondegenerate` is equivalent to
`(QuadraticMap.associated Q).SeparatingLeft`. -/
theorem nondegenerate_iff_associated_separatingLeft {F : Type*} [Field F] [Invertible (2 : F)]
    {d : ℕ} (Q : QuadraticForm F (Fin d → F)) :
    Q.Nondegenerate ↔ (QuadraticMap.associated (R := F) Q).SeparatingLeft := by
  rw [← QuadraticMap.nondegenerate_associated_iff,
    (QuadraticForm.associated_isSymm F Q).isRefl.nondegenerate_iff_separatingLeft]

/-- Equivalence of uniform averaging bounds over general nondegenerate quadratic forms and over
diagonal quadratic forms via orthogonal-basis diagonalization. -/
theorem quadricFormAveragingBounded_iff_splitQuadricAveragingBounded (d : ℕ) (p r : ℝ≥0∞) :
    QuadricFormAveragingBounded d p r ↔ SplitQuadricAveragingBounded d p r := by
  constructor
  · rintro ⟨C, hC, hQ⟩
    refine ⟨C, hC, fun F _ _ hchar a ha hH f ↦ ?_⟩
    let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
    let Q : QuadraticForm F (Fin d → F) := QuadraticMap.weightedSumSquares F a
    have hsurf : diagQuadric a = quadricSurface Q :=
      diagQuadric_eq_zeroLocus_weightedSumSquares a
    have hnd : Q.Nondegenerate :=
      QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ (ha i).isUnit.isRegular
    rw [hsurf] at hH ⊢
    exact hQ F hchar Q hnd hH f
  · rintro ⟨C, hC, hsplit⟩
    refine ⟨C, hC, fun F _ _ hchar Q hQ hH f ↦ ?_⟩
    let _ : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hchar)
    obtain ⟨b, hb_ortho, hb_ne⟩ := hQ.exists_orthogonal_basis
    let eFin : Fin (Module.finrank F (Fin d → F)) ≃ Fin d :=
      finCongr (Module.finrank_fin_fun (R := F) (n := d))
    let v : Module.Basis (Fin d) F (Fin d → F) := b.reindex eFin
    have hv_apply : ∀ i : Fin d, v i = b (eFin.symm i) := fun i ↦ b.reindex_apply eFin i
    have hv_ortho : (QuadraticMap.associated (R := F) Q).IsOrthoᵢ v := by
      intro i j hij
      change (QuadraticMap.associated (R := F) Q) (v i) (v j) = 0
      rw [hv_apply i, hv_apply j]
      exact QuadraticMap.associated_isOrtho.2 (hb_ortho _ _ (eFin.symm.injective.ne hij))
    let a : Fin d → F := fun i ↦ Q (v i)
    have ha : ∀ i, a i ≠ 0 := fun i ↦ by
      dsimp [a]
      rw [hv_apply i]
      exact hb_ne (eFin.symm i)
    let e : (Fin d → F) ≃ₗ[F] (Fin d → F) := v.equivFun
    have hQ_eq : ∀ x : Fin d → F, Q x = ∑ i : Fin d, a i * (e x i) ^ 2 := by
      intro x
      have hrepr := QuadraticMap.congr_fun (QuadraticMap.basisRepr_eq_of_iIsOrtho Q v hv_ortho)
        (e x)
      have hx : v.equivFun.symm (e x) = x := v.equivFun.symm_apply_apply x
      change Q x = _
      rw [← hx]
      simpa [QuadraticMap.basisRepr, QuadraticMap.weightedSumSquares_apply, a, sq, e] using hrepr
    have hsurf : quadricSurface Q = e.toAddEquiv ⁻¹' diagQuadric a := by
      ext x
      simp [hQ_eq x, e]
    have hHa : ContainsHalfDimSubspace (diagQuadric a) := by
      obtain ⟨H, hdim, hsub⟩ := hH
      refine ⟨H.map e.toLinearMap, ?_, ?_⟩
      · rw [LinearEquiv.finrank_map_eq, hdim]
      · rintro y ⟨x, hxH, rfl⟩
        have hxQ : x ∈ quadricSurface Q := hsub hxH
        simpa [hsurf] using hxQ
    have havg : averagingOp (quadricSurface Q) f =
        (averagingOp (diagQuadric a) (f ∘ e.symm)) ∘ e := by
      ext x
      rw [hsurf]
      exact averagingOp_preimage_addEquiv e.toAddEquiv (diagQuadric a) f x
    rw [havg]
    change MeasureTheory.lpNorm ((averagingOp (diagQuadric a) (f ∘ e.symm)) ∘ e.toEquiv) r
      (normCountMeasure F d) ≤ _
    rw [lpNorm_normCountMeasure_comp_equiv e.toEquiv]
    calc MeasureTheory.lpNorm (averagingOp (diagQuadric a) (f ∘ e.symm)) r (normCountMeasure F d)
        ≤ C * MeasureTheory.lpNorm (f ∘ e.symm) p (normCountMeasure F d) :=
          hsplit F hchar a ha hHa (f ∘ e.symm)
      _ = C * MeasureTheory.lpNorm f p (normCountMeasure F d) := by
          change C * MeasureTheory.lpNorm (f ∘ e.symm.toEquiv) p (normCountMeasure F d) = _
          rw [lpNorm_normCountMeasure_comp_equiv e.symm.toEquiv]

end Papers.arxiv_1209_1220
