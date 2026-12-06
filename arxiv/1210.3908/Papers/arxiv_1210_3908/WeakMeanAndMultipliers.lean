module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gray, Andrew Vogt, "The Mean:
   Axiomatics, Generalizations, Applications", arXiv:1210.3908 (v2),
   https://arxiv.org/abs/1210.3908. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Independence.KolmogorovWeakLaw
public import Papers.arxiv_1210_3908.TruncatedMean
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_1210_3908.SampleMeanAxioms

/-!
# Weak Means, Doubly Weak Means, and Multipliers

Formalization of Section 4 ("Weak Means and Multipliers", and Kosko's Cauchy stability remark
from Section 1) of John E. Gray and Andrew Vogt, *The Mean: Axiomatics, Generalizations,
Applications* (`arXiv:1210.3908v2`).

## Main declarations

- **Doubly weak mean $E_{ww}(X)$ and weak mean $E_w(X)$**:
  `HasDoublyWeakMean`, `hasDoublyWeakMean_iff_exists_two`,
  `hasWeakMean_id_iff_symTruncMean`, `hasSymTruncMean_zero_of_hasWeakMean`.
- **Proposition 4.1 (Kolmogorov, 1928)**:
  `prop_4_1_kolmogorov_wlln_at`, `prop_4_1_kolmogorov_wlln`,
  `prop_4_1_kolmogorov_wlln_infinitePi_at`, `prop_4_1_kolmogorov_wlln_infinitePi`.
- **Corollary 4.2**:
  `cor_4_2_i` (existence of ordinary mean implies weak mean) and `cor_4_2_ii` (existence of
  weak mean implies doubly weak mean).
- **Strict hierarchy witnesses & Kosko's Cauchy stability**:
  - `kolmogorovWeakNotStrongMeasure`: symmetric probability measure satisfying
    `ProbabilityTheory.HasWeakMean id 0` (hence WLLN) while failing `Integrable id` and almost
    sure SLLN convergence (`not_ae_tendsto_average_kolmogorovWeakNotStrongMeasure`).
  - `hasDoublyWeakMean_cauchyMeasure`, `not_hasWeakMean_cauchyMeasure`, and
    `kosko_cauchy_average_invariance`: nondegenerate Cauchy laws have doubly weak mean `x₀`
    while failing weak mean and remaining invariant under sample averaging.
- **Half-line integral trichotomy & asymmetric power-law witness**:
  `integrable_id_of_integrableOn_Iic_Ici`, `hasExtSymTruncMean_top_of_integrableOn_Iic`,
  `hasExtSymTruncMean_bot_of_integrableOn_Ici`, and `asymmetricPowerLawMeasure` with $1/x^2$
  decay on $[0, \infty)$ and $1/|x|^{3/2}$ decay on $(-\infty, 0)$, satisfying
  `HasExtSymTruncMean asymmetricPowerLawMeasure c ⊥` for every `c : ℝ`.
- **Multipliers & Cauchy multiplier pathology**:
  `HasMultiplierMeanAlong`, `HasMultiplierMeanAt`, `HasMultiplierMean`,
  `not_hasMultiplierMean_zero`, `indicatorMultiplier`, `tendsto_indicatorMultiplier_one`,
  `hasMultiplierMean_indicatorMultiplier_iff`, `cauchyExpMultiplier`,
  `tendsto_cauchyExpMultiplier_one`, `integrable_cauchyExpMultiplier_cauchy`,
  `cauchyExpMultiplier_integral_eq_mul`, `tendsto_cauchyExpMultiplier_integral_one`, and
  `hasMultiplierMean_cauchyExpMultiplier`.

## Source correspondence

From `main.tex` (`arXiv:1210.3908v2`, Section 4 and Section 1):

- Kosko's Cauchy averaging remark (lines 117–123): `kosko_cauchy_average_invariance`.
- Doubly weak mean $E_{ww}(X)$ and weak mean $E_w(X)$ (lines 854–872): `HasDoublyWeakMean`,
  `hasDoublyWeakMean_iff_exists_two`, `hasWeakMean_id_iff_symTruncMean`.
- Proposition 4.1 (lines 874–886): `prop_4_1_kolmogorov_wlln_at`, `prop_4_1_kolmogorov_wlln`,
  `prop_4_1_kolmogorov_wlln_infinitePi_at`, `prop_4_1_kolmogorov_wlln_infinitePi`.
- Corollary 4.2 (lines 894–903): `cor_4_2_i`, `cor_4_2_ii`.
- Strictness of the mean / weak mean / doubly weak mean inclusions (lines 948–953):
  `kolmogorovWeakNotStrongMeasure_*`, `hasDoublyWeakMean_cauchyMeasure`,
  `not_hasWeakMean_cauchyMeasure`.
- Half-line integral trichotomy and asymmetric $1/x^2$ vs. $1/|x|^{3/2}$ density example
  (lines 971–988): `integrable_id_of_integrableOn_Iic_Ici`,
  `hasExtSymTruncMean_top_of_integrableOn_Iic`,
  `hasExtSymTruncMean_bot_of_integrableOn_Ici`, `asymmetricPowerLawMeasure_*`.
- Multipliers and the Cauchy multiplier pathology $\phi_{\lambda, c}$ (lines 954–970, 990–1063):
  `HasMultiplierMeanAlong`, `HasMultiplierMeanAt`, `HasMultiplierMean`, `indicatorMultiplier`,
  `tendsto_indicatorMultiplier_one`, `hasMultiplierMean_indicatorMultiplier_iff`,
  `cauchyExpMultiplier`, `tendsto_cauchyExpMultiplier_one`,
  `integrable_cauchyExpMultiplier_cauchy`, `cauchyExpMultiplier_integral_eq_mul`,
  `tendsto_cauchyExpMultiplier_integral_one`, `hasMultiplierMean_cauchyExpMultiplier`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1210_3908

section WeakAndDoublyWeakMean

/-- A probability law `P` on `ℝ` has **doubly weak mean** `m : ℝ` (`E_{ww}(X) = m`) if the
symmetric truncated mean `L(c)` exists and equals `m` for every center `c : ℝ`. -/
def HasDoublyWeakMean (P : Measure ℝ) (m : ℝ) : Prop := ∀ c : ℝ, HasSymTruncMean P c m

/-- Unfolding lemma for `HasDoublyWeakMean`. -/
theorem hasDoublyWeakMean_def (P : Measure ℝ) (m : ℝ) :
    HasDoublyWeakMean P m ↔ ∀ c : ℝ, HasSymTruncMean P c m := Iff.rfl

/-- Logical equivalence characterizing `HasDoublyWeakMean`. -/
@[simp, grind =]
theorem hasDoublyWeakMean_iff (P : Measure ℝ) (m : ℝ) :
    HasDoublyWeakMean P m ↔ ∀ c : ℝ, HasSymTruncMean P c m := Iff.rfl

/-- Specialization of `HasDoublyWeakMean` to a given center `c : ℝ`. -/
theorem HasDoublyWeakMean.hasSymTruncMean {P : Measure ℝ} {m : ℝ}
    (h : HasDoublyWeakMean P m) (c : ℝ) : HasSymTruncMean P c m := h c

/-- Uniqueness of the doubly weak mean. -/
theorem HasDoublyWeakMean.unique {P : Measure ℝ} {m₁ m₂ : ℝ}
    (h₁ : HasDoublyWeakMean P m₁) (h₂ : HasDoublyWeakMean P m₂) : m₁ = m₂ := (h₁ 0).unique (h₂ 0)

/-- By Lemma 3.2 and Theorem 3.3 (`symTruncMean_pentachotomy`, informally referred to as
Lemma 3.1 and Theorem 3.1 in the paper's prose), a Borel probability measure `P` on `ℝ` has
doubly weak mean `m` if and only if `L(c) = m` holds at two distinct centers. -/
theorem hasDoublyWeakMean_iff_exists_two (P : Measure ℝ) [IsProbabilityMeasure P] (m : ℝ) :
    HasDoublyWeakMean P m ↔
      ∃ c₁ c₂ : ℝ, c₁ ≠ c₂ ∧ HasSymTruncMean P c₁ m ∧ HasSymTruncMean P c₂ m := by
  refine ⟨fun h ↦ ⟨0, 1, zero_ne_one, h 0, h 1⟩, ?_⟩
  rintro ⟨c₁, c₂, hne, h1, h2⟩
  rcases symTruncMean_pentachotomy P with hnone | hunique | hall | hright | hleft
  · exact (hnone c₁ ⟨(m : EReal), h1.hasExtSymTruncMean⟩).elim
  · obtain ⟨c₀, _, huniq⟩ := hunique
    exact (hne ((huniq c₁ ⟨m, h1⟩).trans (huniq c₂ ⟨m, h2⟩).symm)).elim
  · obtain ⟨L, hL⟩ := hall
    have hmL : (m : EReal) = L := h1.hasExtSymTruncMean.unique (hL c₁)
    exact fun c ↦ ((hmL ▸ hL c) : HasExtSymTruncMean P c (m : EReal)).hasSymTruncMean
  · obtain ⟨c₀, hpos, _⟩ := hright
    let d := max c₁ c₀ + 1
    have hc1d : c₁ < d := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hc0d : c₀ < d := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    exact (EReal.coe_ne_top m
      (eq_of_hasExtSymTruncMean_of_lt hc1d h1.hasExtSymTruncMean (hpos d hc0d))).elim
  · obtain ⟨c₀, hneg, _⟩ := hleft
    let d := min c₁ c₀ - 1
    have hdc1 : d < c₁ := by linarith [min_le_left c₁ c₀]
    have hdc0 : d < c₀ := by linarith [min_le_right c₁ c₀]
    exact (EReal.coe_ne_bot m
      (eq_of_hasExtSymTruncMean_of_lt hdc1 (hneg d hdc0) h1.hasExtSymTruncMean).symm).elim

/-- Bridge between Kolmogorov's weak mean `ProbabilityTheory.HasWeakMean id m P` and the symmetric
truncated mean at center `0`. -/
theorem hasWeakMean_id_iff_symTruncMean (P : Measure ℝ) (m : ℝ) :
    ProbabilityTheory.HasWeakMean id m P ↔
      Tendsto (fun n : ℕ ↦ P.real {x : ℝ | (n : ℝ) < |x|} * n) atTop (𝓝 0) ∧
        HasSymTruncMean P 0 m := by
  rw [ProbabilityTheory.hasWeakMean_iff, hasSymTruncMean_iff]
  refine and_congr_right' (tendsto_congr fun n ↦ ?_)
  have hset : {ω : ℝ | |id ω| ≤ (n : ℝ)} = Icc (-(n : ℝ)) n := by ext ω; simp [abs_le]
  rw [symTruncIntegral_def, zero_sub, zero_add, hset]; rfl

/-- Continuous-threshold form of `hasWeakMean_id_iff_symTruncMean` for finite measures. -/
theorem hasWeakMean_id_iff_real_tail_and_symTruncMean (P : Measure ℝ) [IsFiniteMeasure P] (m : ℝ) :
    ProbabilityTheory.HasWeakMean id m P ↔
      Tendsto (fun M : ℝ ↦ M * P.real {x : ℝ | M < |x|}) atTop (𝓝 0) ∧
        HasSymTruncMean P 0 m := by
  rw [ProbabilityTheory.hasWeakMean_iff_real_tail, hasSymTruncMean_iff]
  refine and_congr_right' (tendsto_congr fun M ↦ ?_)
  have hset : {ω : ℝ | |id ω| ≤ M} = Icc (-M) M := by ext ω; simp [abs_le]
  rw [symTruncIntegral_def, zero_sub, zero_add, hset]; rfl

/-- Every weak mean `m` is in particular the symmetric truncated mean `L(0) = m` at `0`. -/
theorem hasSymTruncMean_zero_of_hasWeakMean {P : Measure ℝ} {m : ℝ}
    (h : ProbabilityTheory.HasWeakMean id m P) : HasSymTruncMean P 0 m :=
  ((hasWeakMean_id_iff_symTruncMean P m).mp h).2

/-- Uniqueness of the weak mean `m : ℝ` of a measure `P` on `ℝ`. -/
theorem unique_of_hasWeakMean_id {P : Measure ℝ} {m₁ m₂ : ℝ}
    (h₁ : ProbabilityTheory.HasWeakMean id m₁ P)
    (h₂ : ProbabilityTheory.HasWeakMean id m₂ P) : m₁ = m₂ :=
  (hasSymTruncMean_zero_of_hasWeakMean h₁).unique (hasSymTruncMean_zero_of_hasWeakMean h₂)

end WeakAndDoublyWeakMean

section PropositionFourOneAndCorollaryFourTwo

/-- **Proposition 4.1 (Kolmogorov, 1928, fixed-limit form, lines 874–886)**: for i.i.d. real
random variables `X : ℕ → Ω → ℝ` with common law `P`, the sample averages converge in
probability to `m` if and only if `P` has weak mean `m`. -/
theorem prop_4_1_kolmogorov_wlln_at {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) P μ) (m : ℝ) :
    (∀ ε > 0, Tendsto (fun n : ℕ ↦ μ.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
        atTop (𝓝 0)) ↔ ProbabilityTheory.HasWeakMean id m P :=
  ProbabilityTheory.tendsto_average_in_prob_iff_kolmogorov_of_hasLaw hind hlaw m

/-- **Proposition 4.1 (Kolmogorov, 1928, existential form, lines 874–886)**: there exists `m : ℝ`
for which the Weak Law of Large Numbers holds for i.i.d. copies of a random variable with law `P`
if and only if `P` possesses a weak mean. -/
theorem prop_4_1_kolmogorov_wlln {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hlaw : ∀ n, HasLaw (X n) P μ) :
    (∃ m : ℝ, ∀ ε > 0,
        Tendsto (fun n : ℕ ↦ μ.real {ω | ε < |(∑ i ∈ Finset.range n, X i ω) / n - m|})
          atTop (𝓝 0)) ↔ ∃ m : ℝ, ProbabilityTheory.HasWeakMean id m P :=
  exists_congr fun m ↦ prop_4_1_kolmogorov_wlln_at hind hlaw m

/-- **Proposition 4.1 on `Measure.infinitePi` (fixed-limit form)**. -/
theorem prop_4_1_kolmogorov_wlln_infinitePi_at (P : Measure ℝ) [IsProbabilityMeasure P] (m : ℝ) :
    (∀ ε > 0, Tendsto (fun n : ℕ ↦
        (Measure.infinitePi fun _ : ℕ ↦ P).real
          {ω : ℕ → ℝ | ε < |(∑ i ∈ Finset.range n, ω i) / n - m|}) atTop (𝓝 0)) ↔
      ProbabilityTheory.HasWeakMean id m P :=
  ProbabilityTheory.tendsto_average_in_prob_infinitePi_iff_kolmogorov P m

/-- **Proposition 4.1 on `Measure.infinitePi` (existential form)**: there exists `m : ℝ` for
which the Weak Law of Large Numbers holds on `(ℕ → ℝ, Measure.infinitePi (fun _ : ℕ ↦ P))` if
and only if `P` has a weak mean. -/
theorem prop_4_1_kolmogorov_wlln_infinitePi (P : Measure ℝ) [IsProbabilityMeasure P] :
    (∃ m : ℝ, ∀ ε > 0, Tendsto (fun n : ℕ ↦
        (Measure.infinitePi fun _ : ℕ ↦ P).real
          {ω : ℕ → ℝ | ε < |(∑ i ∈ Finset.range n, ω i) / n - m|}) atTop (𝓝 0)) ↔
      ∃ m : ℝ, ProbabilityTheory.HasWeakMean id m P :=
  exists_congr fun m ↦ prop_4_1_kolmogorov_wlln_infinitePi_at P m

/-- **Corollary 4.2(i) (lines 894–898, 905–917)**: if `x ↦ x` is `P`-integrable, then `P` has
weak mean equal to the ordinary expectation `∫ x, x ∂P`. -/
theorem cor_4_2_i {P : Measure ℝ} [IsProbabilityMeasure P] (hint : Integrable id P) :
    ProbabilityTheory.HasWeakMean id (∫ x, x ∂P) P := hint.hasWeakMean

/-- **Corollary 4.2(ii) (lines 894–903, 918–946)**: if `P` has weak mean `m`, then `P` has doubly
weak mean `m` (`L(c) = m` for every `c : ℝ`). -/
theorem cor_4_2_ii {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℝ}
    (hw : ProbabilityTheory.HasWeakMean id m P) :
    HasDoublyWeakMean P m := by
  obtain ⟨htail, h0⟩ := (hasWeakMean_id_iff_real_tail_and_symTruncMean P m).mp hw
  have htail0 : Tendsto (fun M : ℝ ↦ P.real {x : ℝ | M < |x|}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
    exact le_mul_of_one_le_left measureReal_nonneg hM
  have hright_shift : ∀ c : ℝ,
      Tendsto (fun M : ℝ ↦ (M + c) * P.real {x : ℝ | M < |x|}) atTop (𝓝 0) := fun c ↦ by
    have hsum : Tendsto (fun M : ℝ ↦ M * P.real {x : ℝ | M < |x|} + c * P.real {x : ℝ | M < |x|})
        atTop (𝓝 0) := by simpa using htail.add (htail0.const_mul c)
    exact hsum.congr fun M ↦ by ring
  intro c
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have h_eq : ∀ᶠ M : ℝ in atTop, symTruncIntegral P c M =
        symTruncIntegral P 0 M - (∫ x in Ioc (c + M) M, x ∂P) +
          (∫ x in Ico (c - M) (-M), x ∂P) := by
      filter_upwards [eventually_ge_atTop (-c)] with M hM
      have hsplit := symTruncIntegral_eq_add_sub (P := P) hc_neg.le (by linarith : 0 - M ≤ c + M)
      simp only [zero_add, zero_sub] at hsplit
      linarith
    have h_pos_piece : Tendsto (fun M : ℝ ↦ ∫ x in Ioc (c + M) M, x ∂P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((hright_shift (-c)).comp (tendsto_atTop_add_const_left atTop c tendsto_id)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (-c)] with M _
        exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦ by linarith [hx.1]
      · filter_upwards [eventually_ge_atTop (-c)] with M _
        have hsub : Ioc (c + M) M ⊆ {x : ℝ | c + M < |x|} :=
          fun x hx ↦ lt_of_lt_of_le hx.1 (le_abs_self x)
        calc ∫ x in Ioc (c + M) M, x ∂P ≤ ∫ _ in Ioc (c + M) M, (c + M + -c) ∂P :=
              setIntegral_mono_on (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (integrableOn_const (by simp)) measurableSet_Ioc fun x hx ↦ by linarith [hx.2]
          _ = P.real (Ioc (c + M) M) * (c + M + -c) := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ (c + M + -c) * P.real {x : ℝ | c + M < |x|} := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by linarith)
    have h_neg_piece : Tendsto (fun M : ℝ ↦ ∫ x in Ico (c - M) (-M), x ∂P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (hright_shift (-c)).neg)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
        have hsub : Ico (c - M) (-M) ⊆ {x : ℝ | M < |x|} := fun x hx ↦
          lt_of_lt_of_le (by linarith [hx.2] : M < -x) (neg_le_abs x)
        have hneg_int : ∫ x in Ico (c - M) (-M), (-x) ∂P ≤
            (M + -c) * P.real {x : ℝ | M < |x|} := by
          have hint_neg_id : IntegrableOn (fun x : ℝ ↦ -x) (Ico (c - M) (-M)) P :=
            (continuousOn_id.integrableOn_Icc.mono_set Ico_subset_Icc_self).neg
          calc ∫ x in Ico (c - M) (-M), (-x) ∂P ≤ ∫ _ in Ico (c - M) (-M), (M + -c) ∂P :=
                setIntegral_mono_on hint_neg_id (integrableOn_const (by simp))
                  measurableSet_Ico fun x hx ↦ by linarith [hx.1]
            _ = P.real (Ico (c - M) (-M)) * (M + -c) := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ (M + -c) * P.real {x : ℝ | M < |x|} := by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by linarith)
        rw [integral_neg] at hneg_int; linarith
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _
        exact setIntegral_nonpos measurableSet_Ico fun x hx ↦ by linarith [hx.2]
    have hlim : Tendsto (fun M : ℝ ↦
        symTruncIntegral P 0 M - (∫ x in Ioc (c + M) M, x ∂P) +
          (∫ x in Ico (c - M) (-M), x ∂P)) atTop (𝓝 m) := by
      simpa using (h0.sub h_pos_piece).add h_neg_piece
    rw [hasSymTruncMean_iff]; exact hlim.congr' (h_eq.mono fun _ hM ↦ hM.symm)
  · exact h0
  · have h_eq : ∀ᶠ M : ℝ in atTop, symTruncIntegral P c M =
        symTruncIntegral P 0 M + (∫ x in Ioc M (c + M), x ∂P) -
          (∫ x in Ico (-M) (c - M), x ∂P) := by
      filter_upwards [eventually_ge_atTop c] with M hM
      have hsplit := symTruncIntegral_eq_add_sub (P := P) hc_pos.le (by linarith : c - M ≤ 0 + M)
      simp only [zero_add, zero_sub] at hsplit; exact hsplit
    have h_pos_piece : Tendsto (fun M : ℝ ↦ ∫ x in Ioc M (c + M), x ∂P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hright_shift c) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _
        exact setIntegral_nonneg measurableSet_Ioc fun x hx ↦ by linarith [hx.1]
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M _
        have hsub : Ioc M (c + M) ⊆ {x : ℝ | M < |x|} :=
          fun x hx ↦ lt_of_lt_of_le hx.1 (le_abs_self x)
        calc ∫ x in Ioc M (c + M), x ∂P ≤ ∫ _ in Ioc M (c + M), (M + c) ∂P :=
              setIntegral_mono_on (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                (integrableOn_const (by simp)) measurableSet_Ioc fun x hx ↦ by linarith [hx.2]
          _ = P.real (Ioc M (c + M)) * (M + c) := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ (M + c) * P.real {x : ℝ | M < |x|} := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by linarith)
    have h_neg_piece : Tendsto (fun M : ℝ ↦ ∫ x in Ico (-M) (c - M), x ∂P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using ((hright_shift c).comp
          (tendsto_atTop_add_const_right atTop (-c) tendsto_id)).neg)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop c] with M hM
        have hsub : Ico (-M) (c - M) ⊆ {x : ℝ | M < |x| + c} := fun x hx ↦
          sub_lt_iff_lt_add.mp ((by linarith [hx.2] : M - c < -x).trans_le (neg_le_abs x))
        have hneg_int : ∫ x in Ico (-M) (c - M), (-x) ∂P ≤ M * P.real {x : ℝ | M < |x| + c} := by
          have hint_neg_id : IntegrableOn (fun x : ℝ ↦ -x) (Ico (-M) (c - M)) P :=
            (continuousOn_id.integrableOn_Icc.mono_set Ico_subset_Icc_self).neg
          calc ∫ x in Ico (-M) (c - M), (-x) ∂P ≤ ∫ _ in Ico (-M) (c - M), M ∂P :=
                setIntegral_mono_on hint_neg_id (integrableOn_const (by simp))
                  measurableSet_Ico fun x hx ↦ by linarith [hx.1]
            _ = P.real (Ico (-M) (c - M)) * M := by rw [setIntegral_const, smul_eq_mul]
            _ ≤ M * P.real {x : ℝ | M < |x| + c} := by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by linarith)
        rw [integral_neg] at hneg_int; linarith
      · filter_upwards [eventually_ge_atTop c] with M _
        exact setIntegral_nonpos measurableSet_Ico fun x hx ↦ by linarith [hx.2]
    have hlim : Tendsto (fun M : ℝ ↦
        symTruncIntegral P 0 M + (∫ x in Ioc M (c + M), x ∂P) -
          (∫ x in Ico (-M) (c - M), x ∂P)) atTop (𝓝 m) := by
      simpa using (h0.add h_pos_piece).sub h_neg_piece
    rw [hasSymTruncMean_iff]; exact hlim.congr' (h_eq.mono fun _ hM ↦ hM.symm)

end PropositionFourOneAndCorollaryFourTwo

section StrictHierarchyAndCauchy

private noncomputable def kolmogorovTailSeq (k : ℕ) : ℝ :=
  1 / (((k + 2 : ℝ)) * (2 : ℝ) ^ (k + 1))

private noncomputable def kolmogorovAtomWeight (k : ℕ) : ℝ :=
  (kolmogorovTailSeq k - kolmogorovTailSeq (k + 1)) / 2

private lemma kolmogorovTailSeq_pos (k : ℕ) : 0 < kolmogorovTailSeq k := by
  dsimp [kolmogorovTailSeq]; positivity

private lemma kolmogorovTailSeq_tendsto_zero : Tendsto kolmogorovTailSeq atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    (fun k ↦ (kolmogorovTailSeq_pos k).le) (fun k ↦ ?_)
  dsimp [kolmogorovTailSeq, Function.comp_def]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℝ)) * (2 : ℝ) ^ (k + 1) := by push_cast; nlinarith
  rw [one_div]; exact inv_anti₀ (by positivity) h2

private lemma kolmogorovAtomWeight_pos (k : ℕ) : 0 < kolmogorovAtomWeight k := by
  dsimp [kolmogorovAtomWeight, kolmogorovTailSeq]
  push_cast
  have h1 : (0 : ℝ) < ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1) := by positivity
  have h2 : ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 1) < ((k : ℝ) + 1 + 2) * (2 : ℝ) ^ (k + 1 + 1) := by
    have hpow : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    have hp : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    rw [hpow]; nlinarith
  have hlt := one_div_lt_one_div_of_lt h1 h2
  linarith

private lemma hasSum_two_mul_kolmogorovAtomWeight_from (m : ℕ) :
    HasSum (fun j : ℕ ↦ 2 * kolmogorovAtomWeight (m + j)) (kolmogorovTailSeq m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun j ↦ mul_nonneg (by norm_num) (kolmogorovAtomWeight_pos _).le)]
  have hsum (N : ℕ) : (∑ j ∈ Finset.range N, 2 * kolmogorovAtomWeight (m + j)) =
      kolmogorovTailSeq m - kolmogorovTailSeq (m + N) := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; dsimp [kolmogorovAtomWeight]; rw [← add_assoc]; ring
  simp_rw [hsum]
  have hlim : Tendsto (fun n : ℕ ↦ kolmogorovTailSeq m - kolmogorovTailSeq (m + n))
      atTop (𝓝 (kolmogorovTailSeq m - 0)) :=
    tendsto_const_nhds.sub
      ((kolmogorovTailSeq_tendsto_zero.comp (tendsto_add_atTop_nat m)).congr fun n ↦ by
        simp [add_comm])
  simpa using hlim

/-- **Kolmogorov's WLLN vs. SLLN counterexample measure (lines 948–949)**:
a symmetric discrete probability law assigning mass `3/4` to `0` and equal masses
`w_k = (T_k - T_{k+1}) / 2` to `± 2^{k+2}` where `T_k = 1 / ((k + 2) * 2^{k+1})`.
It satisfies `ProbabilityTheory.HasWeakMean id 0` while having infinite first absolute moment
(`¬ Integrable id`) and failing almost sure SLLN convergence. -/
noncomputable def kolmogorovWeakNotStrongMeasure : Measure ℝ :=
  ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac 0 +
    Measure.sum fun k : ℕ ↦
      ENNReal.ofReal ((1 / (((k + 2 : ℝ)) * (2 : ℝ) ^ (k + 1)) -
          1 / (((k + 1 + 2 : ℝ)) * (2 : ℝ) ^ (k + 1 + 1))) / 2) •
        (Measure.dirac ((2 : ℝ) ^ (k + 2)) + Measure.dirac (-((2 : ℝ) ^ (k + 2))))

/-- Unfolding lemma for `kolmogorovWeakNotStrongMeasure`. -/
theorem kolmogorovWeakNotStrongMeasure_def :
    kolmogorovWeakNotStrongMeasure =
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac 0 +
        Measure.sum fun k : ℕ ↦
          ENNReal.ofReal ((1 / (((k + 2 : ℝ)) * (2 : ℝ) ^ (k + 1)) -
              1 / (((k + 1 + 2 : ℝ)) * (2 : ℝ) ^ (k + 1 + 1))) / 2) •
            (Measure.dirac ((2 : ℝ) ^ (k + 2)) + Measure.dirac (-((2 : ℝ) ^ (k + 2)))) := by rfl

private lemma kolmogorovWeakNotStrongMeasure_eq :
    kolmogorovWeakNotStrongMeasure =
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac 0 +
        Measure.sum fun k : ℕ ↦
          ENNReal.ofReal (kolmogorovAtomWeight k) •
            (Measure.dirac ((2 : ℝ) ^ (k + 2)) + Measure.dirac (-((2 : ℝ) ^ (k + 2)))) := by
  dsimp [kolmogorovWeakNotStrongMeasure, kolmogorovAtomWeight, kolmogorovTailSeq]
  push_cast; rfl

private lemma kolmogorovWeakNotStrongMeasure_univ :
    kolmogorovWeakNotStrongMeasure Set.univ = 1 := by
  rw [kolmogorovWeakNotStrongMeasure_eq]
  have hs := hasSum_two_mul_kolmogorovAtomWeight_from 0
  simp only [zero_add] at hs
  have htsum : (∑' k : ℕ, ENNReal.ofReal (2 * kolmogorovAtomWeight k)) =
      ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (by norm_num) (kolmogorovAtomWeight_pos k).le) hs.summable, hs.tsum_eq]
    dsimp [kolmogorovTailSeq]; norm_num
  rw [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.sum_apply _ MeasurableSet.univ]
  have hterm (k : ℕ) :
      (ENNReal.ofReal (kolmogorovAtomWeight k) •
        (Measure.dirac ((2 : ℝ) ^ (k + 2)) + Measure.dirac (-((2 : ℝ) ^ (k + 2))))) Set.univ =
      ENNReal.ofReal (2 * kolmogorovAtomWeight k) := by
    simp only [smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul]
    rw [mul_add, mul_one, ← ENNReal.ofReal_add (kolmogorovAtomWeight_pos k).le
      (kolmogorovAtomWeight_pos k).le]
    congr 1; ring
  simp_rw [hterm, htsum]; simp only [smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

/-- `kolmogorovWeakNotStrongMeasure` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_kolmogorovWeakNotStrongMeasure :
    IsProbabilityMeasure kolmogorovWeakNotStrongMeasure :=
  ⟨kolmogorovWeakNotStrongMeasure_univ⟩

private lemma kolmogorovWeakNotStrongMeasure_map_neg :
    kolmogorovWeakNotStrongMeasure.map Neg.neg = kolmogorovWeakNotStrongMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, kolmogorovWeakNotStrongMeasure_eq,
    add_apply, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurable_neg hs), Measure.dirac_apply' _ hs,
    Measure.sum_apply _ (measurable_neg hs), Measure.sum_apply _ hs]
  congr 1
  · by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]
  · refine tsum_congr fun k ↦ ?_
    simp only [smul_apply, add_apply, Measure.dirac_apply' _ (measurable_neg hs),
      Measure.dirac_apply' _ hs, smul_eq_mul]
    by_cases h1 : (2 : ℝ) ^ (k + 2) ∈ s <;> by_cases h2 : -((2 : ℝ) ^ (k + 2)) ∈ s <;>
      simp [h1, h2]

/-- The symmetric truncated integral of `kolmogorovWeakNotStrongMeasure` about `0` vanishes
identically for every `M : ℝ`. -/
theorem symTruncIntegral_kolmogorovWeakNotStrongMeasure_zero (M : ℝ) :
    symTruncIntegral kolmogorovWeakNotStrongMeasure 0 M = 0 := by
  have hsym_set : Neg.neg ⁻¹' Icc (-M) M = Icc (-M) M := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hneg_int : symTruncIntegral kolmogorovWeakNotStrongMeasure 0 M =
      -symTruncIntegral kolmogorovWeakNotStrongMeasure 0 M := by
    calc
      symTruncIntegral kolmogorovWeakNotStrongMeasure 0 M
          = ∫ x in Icc (-M) M, x ∂(kolmogorovWeakNotStrongMeasure.map Neg.neg) := by
              rw [symTruncIntegral_def, zero_sub, zero_add, kolmogorovWeakNotStrongMeasure_map_neg]
      _ = ∫ x in Neg.neg ⁻¹' Icc (-M) M, (-x) ∂kolmogorovWeakNotStrongMeasure :=
            setIntegral_map measurableSet_Icc aestronglyMeasurable_id measurable_neg.aemeasurable
      _ = -symTruncIntegral kolmogorovWeakNotStrongMeasure 0 M := by
            rw [hsym_set, integral_neg, symTruncIntegral_def, zero_sub, zero_add]
  linarith

/-- `kolmogorovWeakNotStrongMeasure` has Kolmogorov weak mean `0` (`E_w(X) = 0`), so the Weak
Law of Large Numbers holds for i.i.d. draws from it. -/
theorem hasWeakMean_kolmogorovWeakNotStrongMeasure :
    ProbabilityTheory.HasWeakMean id 0 kolmogorovWeakNotStrongMeasure := by
  rw [hasWeakMean_id_iff_symTruncMean]
  refine ⟨?_, ?_⟩
  · have hlog_lim : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((Nat.log 2 n - 1 + 2 : ℕ) : ℝ))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
      refine ⟨2 ^ (K + 1), fun n hn ↦ ?_⟩
      have hlog_ge : K + 1 ≤ Nat.log 2 n :=
        (Nat.le_log_iff_pow_le (by norm_num) (by
          have : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow; omega)).mpr hn
      have hk_ge : K + 2 ≤ Nat.log 2 n - 1 + 2 := by omega
      have hpos1 : (0 : ℝ) < (K : ℝ) := by
        rcases Nat.eq_zero_or_pos K with rfl | hKp
        · simp at hK; linarith [div_pos zero_lt_two hε]
        · exact Nat.cast_pos.mpr hKp
      have hK_lt : (2 : ℝ) / ((K + 2 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have h2 : 2 < ε * (K : ℝ) := by linarith [(div_lt_iff₀ hε).mp hK]
        push_cast; nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact (div_le_div_of_nonneg_left zero_le_two (by positivity)
        (Nat.cast_le.mpr hk_ge)).trans_lt hK_lt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog_lim
      (Eventually.of_forall fun _ ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    let k : ℕ := Nat.log 2 n - 1
    have hlog_ge : 2 ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by norm_num; omega)
    have hk_eq : k + 1 = Nat.log 2 n := Nat.sub_add_cancel (by omega : 1 ≤ Nat.log 2 n)
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ (k + 2) := by
      have hnat : n < 2 ^ (k + 2) := by
        rw [show k + 2 = (k + 1) + 1 by omega, hk_eq]
        exact Nat.lt_pow_succ_log_self (by norm_num) n
      exact_mod_cast hnat
    have hmeas_eq : kolmogorovWeakNotStrongMeasure {x : ℝ | (n : ℝ) < |x|} =
        ENNReal.ofReal (kolmogorovTailSeq k) := by
      have hs_open : MeasurableSet {x : ℝ | (n : ℝ) < |x|} :=
        (isOpen_lt continuous_const continuous_abs).measurableSet
      rw [kolmogorovWeakNotStrongMeasure_eq, add_apply, smul_apply,
        Measure.dirac_apply' _ hs_open, Measure.sum_apply _ hs_open]
      have h0_not : (0 : ℝ) ∉ {x : ℝ | (n : ℝ) < |x|} := by
        simp only [Set.mem_ofPred_eq, abs_zero, not_lt]; exact Nat.cast_nonneg n
      rw [Set.indicator_of_notMem h0_not, smul_zero, zero_add]
      have hterm (j : ℕ) :
          (ENNReal.ofReal (kolmogorovAtomWeight j) •
            (Measure.dirac ((2 : ℝ) ^ (j + 2)) + Measure.dirac (-((2 : ℝ) ^ (j + 2)))))
            {x : ℝ | (n : ℝ) < |x|} =
          ENNReal.ofReal (if k ≤ j then 2 * kolmogorovAtomWeight j else 0) := by
        simp only [smul_apply, add_apply, Measure.dirac_apply' _ hs_open, smul_eq_mul]
        have hposj : (0 : ℝ) < (2 : ℝ) ^ (j + 2) := by positivity
        by_cases hkj : k ≤ j
        · have hgt : (n : ℝ) < (2 : ℝ) ^ (j + 2) :=
            hn_lt.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hkj 2))
          have hm1 : (2 : ℝ) ^ (j + 2) ∈ {x : ℝ | (n : ℝ) < |x|} := by
            simp only [Set.mem_ofPred_eq, abs_of_pos hposj]; exact hgt
          have hm2 : -((2 : ℝ) ^ (j + 2)) ∈ {x : ℝ | (n : ℝ) < |x|} := by
            simp only [Set.mem_ofPred_eq, abs_neg, abs_of_pos hposj]; exact hgt
          rw [ite_eq_left hkj, Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Pi.one_apply,
            Pi.one_apply, mul_add, mul_one,
            ← ENNReal.ofReal_add (kolmogorovAtomWeight_pos j).le (kolmogorovAtomWeight_pos j).le]
          congr 1; ring
        · have hle_nat : 2 ^ (j + 2) ≤ n := by
            have hj1 : j + 2 ≤ k + 1 := by omega
            have hpow_le : 2 ^ (j + 2) ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) hj1
            rw [hk_eq] at hpow_le
            exact hpow_le.trans (Nat.pow_log_le_self 2 (by omega))
          have hle : (2 : ℝ) ^ (j + 2) ≤ (n : ℝ) := by exact_mod_cast hle_nat
          have hnm1 : (2 : ℝ) ^ (j + 2) ∉ {x : ℝ | (n : ℝ) < |x|} := by
            simp only [Set.mem_ofPred_eq, abs_of_pos hposj, not_lt]; exact hle
          have hnm2 : -((2 : ℝ) ^ (j + 2)) ∉ {x : ℝ | (n : ℝ) < |x|} := by
            simp only [Set.mem_ofPred_eq, abs_neg, abs_of_pos hposj, not_lt]; exact hle
          rw [ite_eq_right hkj, Set.indicator_of_notMem hnm1, Set.indicator_of_notMem hnm2,
            add_zero, mul_zero, ENNReal.ofReal_zero]
      simp_rw [hterm]
      have hnn_ite (j : ℕ) : 0 ≤ if k ≤ j then 2 * kolmogorovAtomWeight j else 0 := by
        by_cases hkj : k ≤ j
        · rw [ite_eq_left hkj]; exact mul_nonneg (by norm_num) (kolmogorovAtomWeight_pos j).le
        · rw [ite_eq_right hkj]
      have hsumm0 : Summable (fun j : ℕ ↦ 2 * kolmogorovAtomWeight j) := by
        simpa only [zero_add] using (hasSum_two_mul_kolmogorovAtomWeight_from 0).summable
      have hsumm_ite : Summable (fun j : ℕ ↦ if k ≤ j then 2 * kolmogorovAtomWeight j else 0) :=
        hsumm0.of_nonneg_of_le hnn_ite fun j ↦ by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (by norm_num) (kolmogorovAtomWeight_pos j).le
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn_ite hsumm_ite]
      congr 1
      have hshift := hsumm_ite.sum_add_tsum_nat_add k
      have hfin0 : (∑ i ∈ Finset.range k, if k ≤ i then 2 * kolmogorovAtomWeight i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))
      have htail_eq : (∑' i : ℕ, if k ≤ i + k then 2 * kolmogorovAtomWeight (i + k) else 0) =
          kolmogorovTailSeq k := by
        rw [← (hasSum_two_mul_kolmogorovAtomWeight_from k).tsum_eq]
        exact tsum_congr fun i ↦ by rw [ite_eq_left (Nat.le_add_left k i), add_comm i k]
      linarith
    rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal (kolmogorovTailSeq_pos k).le]
    calc kolmogorovTailSeq k * (n : ℝ)
        ≤ kolmogorovTailSeq k * (2 : ℝ) ^ (k + 2) :=
            mul_le_mul_of_nonneg_left hn_lt.le (kolmogorovTailSeq_pos k).le
      _ = (2 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
            dsimp [kolmogorovTailSeq]
            rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, pow_succ]
            have hcast : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
            rw [hcast]; field_simp [(by positivity : (2 : ℝ) ^ (k + 1) ≠ 0)]; ring
  · rw [hasSymTruncMean_iff]
    exact tendsto_const_nhds.congr fun M ↦
      (symTruncIntegral_kolmogorovWeakNotStrongMeasure_zero M).symm

/-- `kolmogorovWeakNotStrongMeasure` does NOT have a finite ordinary mean (`¬ Integrable id`),
establishing the strict inclusion Mean ⊊ Weak Mean. -/
theorem not_integrable_id_kolmogorovWeakNotStrongMeasure :
    ¬ Integrable id kolmogorovWeakNotStrongMeasure := by
  intro hint
  have hfin : ∫⁻ x : ℝ, ‖x‖ₑ ∂kolmogorovWeakNotStrongMeasure < ⊤ := hint.2
  rw [kolmogorovWeakNotStrongMeasure_eq, lintegral_add_measure, lintegral_smul_measure,
    lintegral_sum_measure] at hfin
  have htop_lt : (∑' k : ℕ, ∫⁻ x : ℝ, ‖x‖ₑ ∂(ENNReal.ofReal (kolmogorovAtomWeight k) •
      (Measure.dirac ((2 : ℝ) ^ (k + 2)) + Measure.dirac (-((2 : ℝ) ^ (k + 2)))))) < ⊤ :=
    lt_of_le_of_lt le_add_self hfin
  have hterm (k : ℕ) : (∫⁻ x : ℝ, ‖x‖ₑ ∂(ENNReal.ofReal (kolmogorovAtomWeight k) •
      (Measure.dirac ((2 : ℝ) ^ (k + 2)) + Measure.dirac (-((2 : ℝ) ^ (k + 2)))))) =
      ENNReal.ofReal (2 * kolmogorovAtomWeight k * (2 : ℝ) ^ (k + 2)) := by
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp only [Real.eNorm_eq_ofReal_abs, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 2)), smul_eq_mul]
    rw [← two_mul, mul_left_comm, ← ENNReal.ofReal_mul (kolmogorovAtomWeight_pos k).le,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc]
  simp_rw [hterm] at htop_lt
  have hnn (k : ℕ) : 0 ≤ 2 * kolmogorovAtomWeight k * (2 : ℝ) ^ (k + 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (kolmogorovAtomWeight_pos k).le) (by positivity)
  have hreal_sum : Summable (fun k : ℕ ↦ 2 * kolmogorovAtomWeight k * (2 : ℝ) ^ (k + 2)) := by
    refine summable_of_sum_range_le
      (c := (∑' k : ℕ, ENNReal.ofReal (2 * kolmogorovAtomWeight k * (2 : ℝ) ^ (k + 2))).toReal)
      hnn fun N ↦ (ENNReal.ofReal_le_iff_le_toReal htop_lt.ne).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k]
    exact _root_.sum_le_tsum (Finset.range N)
  have hlow : ∀ k : ℕ,
      (1 : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 2 * kolmogorovAtomWeight k * (2 : ℝ) ^ (k + 2) := by
    intro k
    have hid : 2 * kolmogorovAtomWeight k * (2 : ℝ) ^ (k + 2) =
        ((k + 4 : ℝ)) / (((k + 2 : ℝ)) * ((k + 3 : ℝ))) := by
      dsimp [kolmogorovAtomWeight, kolmogorovTailSeq]; push_cast
      rw [show (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring]
      field_simp [(by positivity : (2 : ℝ) ^ (k + 1) ≠ 0)]; ring
    rw [hid]; push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) := by
    rw [← summable_nat_add_iff 3]
    exact hreal_sum.of_nonneg_of_le (fun k ↦ by positivity) hlow
  exact Real.not_summable_one_div_natCast hharm

/-- Consequently, sample averages of i.i.d. draws from `kolmogorovWeakNotStrongMeasure` do NOT
converge almost surely to any finite constant `m : ℝ` (Strong Law fails while Weak Law holds). -/
theorem not_ae_tendsto_average_kolmogorovWeakNotStrongMeasure (m : ℝ) :
    ¬ ∀ᵐ (x : ℕ → ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ kolmogorovWeakNotStrongMeasure),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, x i) / n) atTop (𝓝 m) := by
  intro hae
  have hae' : ∀ᵐ (x : ℕ → ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ kolmogorovWeakNotStrongMeasure),
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, (id : ℝ → ℝ) (x i)) / n) atTop (𝓝 m) := by
    simpa only [id_eq] using hae
  exact not_integrable_id_kolmogorovWeakNotStrongMeasure
    (strong_law_converse_infinitePi kolmogorovWeakNotStrongMeasure aemeasurable_id hae').1

/-- Every nondegenerate Cauchy distribution `cauchyMeasure x₀ γ` (`γ ≠ 0`) has doubly weak mean
equal to its location parameter `x₀` (lines 858–859, 949–951). -/
theorem hasDoublyWeakMean_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    HasDoublyWeakMean (ProbabilityTheory.cauchyMeasure x₀ γ) x₀ :=
  fun c ↦ hasSymTruncMean_cauchyMeasure x₀ hγ c

/-- No nondegenerate Cauchy distribution `cauchyMeasure x₀ γ` (`γ ≠ 0`) possesses a weak mean
(and hence violates the Weak Law of Large Numbers, lines 949–952), because
`n * P(|X| > n)` stays bounded away from `0`. -/
theorem not_hasWeakMean_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (m : ℝ) :
    ¬ ProbabilityTheory.HasWeakMean id m (ProbabilityTheory.cauchyMeasure x₀ γ) := by
  intro hw
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hc_pos : 0 < (γ : ℝ) / (10 * Real.pi) := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|x₀| + (γ : ℝ) + 1)
  have hlow : ∀ n : ℕ, N₀ ≤ n →
      (γ : ℝ) / (10 * Real.pi) ≤
        (ProbabilityTheory.cauchyMeasure x₀ γ).real {x : ℝ | (n : ℝ) < |x|} * n := by
    intro n hn
    have hn_ge : |x₀| + (γ : ℝ) + 1 ≤ (n : ℝ) := hN₀.trans (Nat.cast_le.mpr hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [abs_nonneg x₀, hγpos]
    have hsub : Ioc (n : ℝ) (2 * (n : ℝ)) ⊆ {x : ℝ | (n : ℝ) < |x|} :=
      fun x hx ↦ lt_of_lt_of_le hx.1 (le_abs_self x)
    have hmeas_ge : (γ : ℝ) / (10 * Real.pi * (n : ℝ)) ≤
        (ProbabilityTheory.cauchyMeasure x₀ γ).real (Ioc (n : ℝ) (2 * (n : ℝ))) := by
      rw [measureReal_def, cauchyMeasure_of_scale_ne_zero x₀ hγ,
        withDensity_apply _ measurableSet_Ioc]
      have hpt : ∀ x ∈ Ioc (n : ℝ) (2 * (n : ℝ)),
          ENNReal.ofReal ((γ : ℝ) / (10 * Real.pi * (n : ℝ) ^ 2)) ≤ cauchyPDF x₀ γ x := by
        intro x hx
        rw [cauchyPDF_def, cauchyPDFReal_def]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx_abs : |x - x₀| ≤ 3 * (n : ℝ) := by
          calc |x - x₀| ≤ |x| + |x₀| := abs_sub x x₀
            _ = x + |x₀| := by rw [abs_of_pos (hn_pos.trans hx.1)]
            _ ≤ 3 * (n : ℝ) := by linarith [hx.2]
        have hsq : (x - x₀) ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by
          nlinarith [sq_abs (x - x₀), abs_nonneg (x - x₀)]
        have hγsq : (γ : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [abs_nonneg x₀]
        have hden_le : Real.pi * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2) ≤ 10 * Real.pi * (n : ℝ) ^ 2 := by
          nlinarith [Real.pi_pos]
        calc (γ : ℝ) / (10 * Real.pi * (n : ℝ) ^ 2)
            = (γ : ℝ) * (10 * Real.pi * (n : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
          _ ≤ (γ : ℝ) * (Real.pi * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_left
                (inv_anti₀ (mul_pos Real.pi_pos (by positivity)) hden_le) hγpos.le
          _ = Real.pi⁻¹ * (γ : ℝ) * ((x - x₀) ^ 2 + (γ : ℝ) ^ 2)⁻¹ := by rw [mul_inv]; ring
      have hlint_ge : ENNReal.ofReal ((γ : ℝ) / (10 * Real.pi * (n : ℝ))) ≤
          ∫⁻ x in Ioc (n : ℝ) (2 * (n : ℝ)), cauchyPDF x₀ γ x := by
        calc ENNReal.ofReal ((γ : ℝ) / (10 * Real.pi * (n : ℝ)))
            = ENNReal.ofReal ((γ : ℝ) / (10 * Real.pi * (n : ℝ) ^ 2)) *
                volume (Ioc (n : ℝ) (2 * (n : ℝ))) := by
              rw [Real.volume_Ioc, show 2 * (n : ℝ) - (n : ℝ) = (n : ℝ) by ring,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1; field_simp [hn_pos.ne']
          _ = ∫⁻ _ in Ioc (n : ℝ) (2 * (n : ℝ)),
                ENNReal.ofReal ((γ : ℝ) / (10 * Real.pi * (n : ℝ) ^ 2)) := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ x in Ioc (n : ℝ) (2 * (n : ℝ)), cauchyPDF x₀ γ x :=
              setLIntegral_mono' measurableSet_Ioc hpt
      have hfin : (∫⁻ x in Ioc (n : ℝ) (2 * (n : ℝ)), cauchyPDF x₀ γ x) ≠ ⊤ := by
        rw [← withDensity_apply _ measurableSet_Ioc, ← cauchyMeasure_of_scale_ne_zero x₀ hγ]
        exact measure_ne_top _ _
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hlint_ge
    calc (γ : ℝ) / (10 * Real.pi)
        = ((γ : ℝ) / (10 * Real.pi * (n : ℝ))) * (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ (ProbabilityTheory.cauchyMeasure x₀ γ).real (Ioc (n : ℝ) (2 * (n : ℝ))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hmeas_ge hn_pos.le
      _ ≤ (ProbabilityTheory.cauchyMeasure x₀ γ).real {x : ℝ | (n : ℝ) < |x|} * (n : ℝ) :=
            mul_le_mul_of_nonneg_right (measureReal_mono hsub) hn_pos.le
  linarith [ge_of_tendsto hw.tail_tendsto (eventually_atTop.mpr ⟨N₀, hlow⟩)]

/-- **Kosko's Cauchy averaging critique (Section 1, lines 117–123)**: for any nonempty finite
sample of i.i.d. Cauchy random variables `X : Fin n → Ω → ℝ` (`n ≥ 1`) with location `x₀` and
scale `γ`, the sample average `(∑ i, X i) / n` has the exact same Cauchy distribution
`cauchyMeasure x₀ γ`—averaging does not reduce dispersion at all. -/
theorem kosko_cauchy_average_invariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x₀ : ℝ} {γ : ℝ≥0} {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (ProbabilityTheory.cauchyMeasure x₀ γ) P) :
    HasLaw (fun ω ↦ (∑ i, X i ω) / n) (ProbabilityTheory.cauchyMeasure x₀ γ) P := by
  simpa only [Fintype.card_fin, inv_mul_eq_div] using hindep.hasLaw_average_cauchyMeasure hlaw

end StrictHierarchyAndCauchy

section HalfLineTrichotomy

/-- **Half-line integral trichotomy, case 1 (lines 975–981)**: if `x ↦ x` is integrable on both
`(-∞, 0]` and `[0, ∞)`, then `x ↦ x` is integrable on `ℝ` and the ordinary mean is finite. -/
theorem integrable_id_of_integrableOn_Iic_Ici {P : Measure ℝ}
    (hneg : IntegrableOn id (Iic 0) P) (hpos : IntegrableOn id (Ici 0) P) :
    Integrable id P := by
  rw [← integrableOn_univ, ← Iic_union_Ici]
  exact hneg.union hpos

private lemma tendsto_setIntegral_Icc_zero_atTop_of_not_integrableOn_Ici
    {P : Measure ℝ} [IsLocallyFiniteMeasure P] (hpos : ¬ IntegrableOn id (Ici 0) P) :
    Tendsto (fun R : ℝ ↦ ∫ x in Icc 0 R, x ∂P) atTop atTop := by
  have hlint_top : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal x ∂P = ⊤ := by
    by_contra hne
    apply hpos
    refine ⟨aestronglyMeasurable_id, ?_⟩
    have hae : (fun x : ℝ ↦ ‖(id x : ℝ)‖ₑ) =ᵐ[P.restrict (Ici 0)] fun x : ℝ ↦ ENNReal.ofReal x := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
    change ∫⁻ x in Ici (0 : ℝ), ‖(id x : ℝ)‖ₑ ∂P < ⊤
    rw [lintegral_congr_ae hae]; exact lt_top_iff_ne_top.mpr hne
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Icc (0 : ℝ) (n : ℝ)).indicator fun x ↦ ENNReal.ofReal x
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ENNReal.measurable_ofReal.indicator measurableSet_Icc
  have hf_mono : Monotone f := fun m n hmn x ↦
    indicator_le_indicator_of_subset (Icc_subset_Icc_right (Nat.cast_le.mpr hmn)) (fun _ ↦ bot_le) x
  have hsup : (⨆ n : ℕ, f n) = (Ici (0 : ℝ)).indicator fun x ↦ ENNReal.ofReal x := by
    ext x; simp only [iSup_apply, f]
    by_cases hx : x ∈ Ici (0 : ℝ)
    · obtain ⟨n, hn⟩ := exists_nat_ge x
      rw [indicator_of_mem hx]
      refine le_antisymm (iSup_le fun k ↦ by by_cases hxk : x ∈ Icc (0 : ℝ) (k : ℝ) <;> simp [hxk])
        (le_iSup_of_le n (by simp [show x ∈ Icc (0 : ℝ) (n : ℝ) from ⟨hx, hn⟩]))
    · rw [indicator_of_notMem hx]
      have hzero : ∀ k : ℕ, (Icc (0 : ℝ) (k : ℝ)).indicator (fun y ↦ ENNReal.ofReal y) x = 0 :=
        fun k ↦ indicator_of_notMem (fun (hxk : x ∈ Icc (0 : ℝ) (k : ℝ)) ↦ hx hxk.1) _
      simp [hzero]
  have hnat_top : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ x in Icc (0 : ℝ) (n : ℝ), x ∂P))
      atTop (𝓝 ⊤) := by
    have h_eq (n : ℕ) : ENNReal.ofReal (∫ x in Icc (0 : ℝ) (n : ℝ), x ∂P) = ∫⁻ x, f n x ∂P := by
      dsimp [f]
      have hint_n : IntegrableOn (fun x : ℝ ↦ x) (Icc 0 (n : ℝ)) P :=
        continuousOn_id.integrableOn_Icc
      rw [lintegral_indicator measurableSet_Icc, ← ofReal_integral_eq_lintegral_ofReal hint_n
        (ae_restrict_of_forall_mem measurableSet_Icc fun _ hx ↦ hx.1)]
    simp_rw [h_eq]
    rw [← hlint_top, ← lintegral_indicator measurableSet_Ici, ← hsup]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hf_meas hf_mono]
    exact tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hf_mono hmn)
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hnat_top.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := max B 1))))
  refine ⟨(N : ℝ), fun R hR ↦ ?_⟩
  have hN_le : max B 1 ≤ ∫ x in Icc (0 : ℝ) (N : ℝ), x ∂P :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp (hN N le_rfl) |>.le
  have hmono_R : ∫ x in Icc (0 : ℝ) (N : ℝ), x ∂P ≤ ∫ x in Icc (0 : ℝ) R, x ∂P :=
    setIntegral_mono_set continuousOn_id.integrableOn_Icc
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with _ hx; exact hx.1)
      (Eventually.of_forall (Icc_subset_Icc_right hR))
  exact (le_max_left B 1).trans (hN_le.trans hmono_R)

/-- **Half-line integral trichotomy, case 2 (lines 975–982)**: if `x ↦ x` is integrable on
`(-∞, 0]` while failing integrability on `[0, ∞)`, then `L(c) = +∞` for every `c : ℝ`. -/
theorem hasExtSymTruncMean_top_of_integrableOn_Iic {P : Measure ℝ} [IsLocallyFiniteMeasure P]
    (hneg : IntegrableOn id (Iic 0) P) (hpos : ¬ IntegrableOn id (Ici 0) P) (c : ℝ) :
    HasExtSymTruncMean P c ⊤ := by
  let C₁ : ℝ := ∫ x in Iic (0 : ℝ), |x| ∂P
  have h_bound : ∀ᶠ M : ℝ in atTop,
      (∫ x in Icc (0 : ℝ) (c + M), x ∂P) - C₁ ≤ symTruncIntegral P c M := by
    filter_upwards [eventually_ge_atTop |c|] with M hM
    have hc_abs := abs_le.mp hM
    have hunion : Icc (c - M) (c + M) = Ico (c - M) 0 ∪ Icc 0 (c + M) :=
      (Ico_union_Icc_eq_Icc (by linarith [hc_abs.1]) (by linarith [hc_abs.2])).symm
    have hdisj : Disjoint (Ico (c - M) (0 : ℝ)) (Icc (0 : ℝ) (c + M)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    have hi1 : IntegrableOn (fun x : ℝ ↦ x) (Ico (c - M) 0) P :=
      continuousOn_id.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hi2 : IntegrableOn (fun x : ℝ ↦ x) (Icc 0 (c + M)) P :=
      continuousOn_id.integrableOn_Icc
    rw [symTruncIntegral_def, hunion, setIntegral_union hdisj measurableSet_Icc hi1 hi2]
    have habs : |∫ x in Ico (c - M) (0 : ℝ), x ∂P| ≤ C₁ :=
      abs_integral_le_integral_abs.trans
        (setIntegral_mono_set hneg.norm (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ hx ↦ hx.2.le))
    linarith [(abs_le.mp habs).1]
  have hlim_sub : Tendsto (fun M : ℝ ↦ (∫ x in Icc (0 : ℝ) (c + M), x ∂P) - C₁) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-C₁)
      ((tendsto_setIntegral_Icc_zero_atTop_of_not_integrableOn_Ici hpos).comp
        (tendsto_atTop_add_const_left atTop c tendsto_id))
  rw [hasExtSymTruncMean_iff]
  exact EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_atTop_mono' atTop h_bound hlim_sub)

/-- **Half-line integral trichotomy, case 3 (lines 975–982)**: if `x ↦ x` is integrable on `[0, ∞)`
while failing integrability on `(-∞, 0]`, then `L(c) = -∞` for every center `c : ℝ`. -/
theorem hasExtSymTruncMean_bot_of_integrableOn_Ici {P : Measure ℝ} [IsLocallyFiniteMeasure P]
    (hpos : IntegrableOn id (Ici 0) P) (hneg : ¬ IntegrableOn id (Iic 0) P) (c : ℝ) :
    HasExtSymTruncMean P c ⊥ := by
  let P' : Measure ℝ := P.map Neg.neg
  have hP'_lf : IsLocallyFiniteMeasure P' := by
    refine ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [Measure.map_apply measurable_neg measurableSet_Ioo]
    have hpre : Neg.neg ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-x - 1) (-x + 1) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre]; exact measure_Ioo_lt_top
  have hneg' : IntegrableOn id (Iic 0) P' := by
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by ext x; simp
    have hmap_res : (P.restrict (Ici 0)).map Neg.neg = P'.restrict (Iic 0) := by
      dsimp [P']; rw [Measure.restrict_map measurable_neg measurableSet_Iic, hpre]
    rw [IntegrableOn, ← hmap_res,
      integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable]
    exact hpos.neg
  have hpos' : ¬ IntegrableOn id (Ici 0) P' := by
    intro hp'
    apply hneg
    have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by ext x; simp
    have hmap_res : (P.restrict (Iic 0)).map Neg.neg = P'.restrict (Ici 0) := by
      dsimp [P']; rw [Measure.restrict_map measurable_neg measurableSet_Ici, hpre]
    dsimp only [IntegrableOn] at hp'
    rw [← hmap_res,
      integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable] at hp'
    have hp_neg : Integrable (fun x : ℝ ↦ -x) (P.restrict (Iic 0)) := by
      simpa [Function.comp_def] using hp'
    exact hp_neg.neg.congr (ae_of_all _ fun x ↦ neg_neg x)
  have htop' := hasExtSymTruncMean_top_of_integrableOn_Iic hneg' hpos' (-c)
  have hsym_eq (M : ℝ) : symTruncIntegral P c M = -symTruncIntegral P' (-c) M := by
    have hpre : Neg.neg ⁻¹' Icc (-c - M) (-c + M) = Icc (c - M) (c + M) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have haesm : AEStronglyMeasurable (fun x : ℝ ↦ x) P' := aestronglyMeasurable_id
    dsimp [P'] at haesm ⊢
    rw [symTruncIntegral_def, symTruncIntegral_def,
      setIntegral_map measurableSet_Icc haesm measurable_neg.aemeasurable,
      hpre, integral_neg, neg_neg]
  rw [hasExtSymTruncMean_iff] at htop' ⊢
  simp_rw [hsym_eq, EReal.coe_neg]
  have hcomp : Tendsto (Neg.neg ∘ fun M : ℝ ↦ ((symTruncIntegral P' (-c) M : ℝ) : EReal))
      atTop (𝓝 (-⊤)) :=
    ((continuous_neg : Continuous (Neg.neg : EReal → EReal)).tendsto ⊤).comp htop'
  simpa only [Function.comp_def, EReal.neg_top] using hcomp

/-- Explicit asymmetric density `f : ℝ → ℝ` decaying as `1 / (π x²)` as `x → ∞` and as
`1 / (4 |x|^{3/2})` as `x → -∞`, normalized so `∫ x, f x = 1` (lines 984–988). -/
noncomputable def asymmetricPowerLawDensity (x : ℝ) : ℝ :=
  if 0 ≤ x then (Real.pi * (1 + x ^ 2))⁻¹ else (1 - x) ^ (-(3 / 2 : ℝ)) / 4

/-- Unfolding lemma for `asymmetricPowerLawDensity`. -/
theorem asymmetricPowerLawDensity_def (x : ℝ) : asymmetricPowerLawDensity x =
    if 0 ≤ x then (Real.pi * (1 + x ^ 2))⁻¹ else (1 - x) ^ (-(3 / 2 : ℝ)) / 4 := by rfl

private lemma asymmetricPowerLawDensity_nonneg (x : ℝ) : 0 ≤ asymmetricPowerLawDensity x := by
  dsimp [asymmetricPowerLawDensity]; split_ifs with hx
  · positivity
  · exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num)

private lemma measurable_asymmetricPowerLawDensity : Measurable asymmetricPowerLawDensity :=
  Measurable.ite measurableSet_Ici (by fun_prop)
    (((measurable_const.sub measurable_id).pow_const _).div_const 4)

private lemma integral_Ioi_asymmetricPowerLawDensity :
    ∫ x in Ioi (0 : ℝ), asymmetricPowerLawDensity x = 1 / 2 := by
  have hcongr : Set.EqOn asymmetricPowerLawDensity (fun x : ℝ ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹)
      (Ioi 0) := fun x hx ↦ by
    simp only [asymmetricPowerLawDensity, ite_eq_left (le_of_lt hx), mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]; field_simp [Real.pi_ne_zero]

private lemma integrableOn_Ioi_asymmetricPowerLawDensity :
    IntegrableOn asymmetricPowerLawDensity (Ioi 0) := by
  have hcongr : Set.EqOn asymmetricPowerLawDensity (fun x : ℝ ↦ Real.pi⁻¹ * (1 + x ^ 2)⁻¹)
      (Ioi 0) := fun x hx ↦ by
    simp only [asymmetricPowerLawDensity, ite_eq_left (le_of_lt hx), mul_inv]
  exact (integrable_inv_one_add_sq.const_mul Real.pi⁻¹).integrableOn.congr_fun hcongr.symm
    measurableSet_Ioi

private lemma integrableOn_Iic_asymmetricPowerLawDensity :
    IntegrableOn asymmetricPowerLawDensity (Iic 0) := by
  rw [integrableOn_Iic_iff_integrableOn_Iio]
  have hcongr : Set.EqOn asymmetricPowerLawDensity
      (fun x : ℝ ↦ (1 - x) ^ (-(3 / 2 : ℝ)) / 4) (Iio 0) := fun x hx ↦ by
    simp only [asymmetricPowerLawDensity, ite_eq_right (not_le_of_gt hx)]
  rw [integrableOn_congr_fun hcongr measurableSet_Iio]
  have hcomp : IntegrableOn (fun u : ℝ ↦ (u + 1) ^ (-(3 / 2 : ℝ)) / 4) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num : -(1 : ℝ) < 0)).div_const 4
  have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
  have hneg := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr hcomp
  rw [hpre] at hneg
  refine hneg.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
  simp only [Function.comp_apply, sub_eq_add_neg, add_comm]

private lemma integral_Iic_asymmetricPowerLawDensity :
    ∫ x in Iic (0 : ℝ), asymmetricPowerLawDensity x = 1 / 2 := by
  rw [integral_Iic_eq_integral_Iio]
  have hcongr : Set.EqOn asymmetricPowerLawDensity
      (fun x : ℝ ↦ (1 - x) ^ (-(3 / 2 : ℝ)) / 4) (Iio 0) := fun x hx ↦ by
    simp only [asymmetricPowerLawDensity, ite_eq_right (not_le_of_gt hx)]
  rw [setIntegral_congr_fun measurableSet_Iio hcongr]
  have hcomp : (∫ x in Iio (0 : ℝ), (1 - x) ^ (-(3 / 2 : ℝ)) / 4) =
      ∫ u in Ioi (0 : ℝ), (u + 1) ^ (-(3 / 2 : ℝ)) / 4 := by
    have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (fun x : ℝ ↦ (1 - x) ^ (-(3 / 2 : ℝ)) / 4)
    simp only [neg_zero, integral_Iic_eq_integral_Iio] at h
    rw [← h]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [neg_neg, sub_eq_add_neg, add_comm]
  rw [hcomp, integral_div]
  have hd : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -2 * (t + 1) ^ (-(1 / 2 : ℝ))) ((u + 1) ^ (-(3 / 2 : ℝ))) u := by
    intro u hu
    have h2 := (((hasDerivAt_id' u).add_const 1).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (by linarith [mem_Ici.mp hu]))).const_mul (-2 : ℝ)
    convert h2 using 1; rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have ht : Tendsto (fun t : ℝ ↦ -2 * (t + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)).const_mul (-2 : ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num : -(1 : ℝ) < 0)) ht]; simp; norm_num

/-- The asymmetric power-law probability measure `P_X` on `ℝ` with density
`asymmetricPowerLawDensity` (`1 / (π x²)` on `[0, ∞)` and `1 / (4 |x|^{3/2})` on `(-∞, 0)`). -/
noncomputable def asymmetricPowerLawMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (asymmetricPowerLawDensity x)

/-- Unfolding lemma for `asymmetricPowerLawMeasure`. -/
theorem asymmetricPowerLawMeasure_def :
    asymmetricPowerLawMeasure =
      volume.withDensity fun x ↦ ENNReal.ofReal (asymmetricPowerLawDensity x) := by rfl

/-- `asymmetricPowerLawMeasure` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_asymmetricPowerLawMeasure :
    IsProbabilityMeasure asymmetricPowerLawMeasure := by
  refine ⟨?_⟩
  rw [asymmetricPowerLawMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable asymmetricPowerLawDensity := by
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact integrableOn_Iic_asymmetricPowerLawDensity.union
      integrableOn_Ioi_asymmetricPowerLawDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ asymmetricPowerLawDensity_nonneg)]
  have htot : ∫ x : ℝ, asymmetricPowerLawDensity x = 1 := by
    rw [← integral_add_compl measurableSet_Iic hint, compl_Iic,
      integral_Iic_asymmetricPowerLawDensity, integral_Ioi_asymmetricPowerLawDensity]; norm_num
  rw [htot, ENNReal.ofReal_one]

/-- **Asymmetric tail-decay example (lines 984–988)**: for `asymmetricPowerLawMeasure` (whose
density decays as `1 / x²` as `x → ∞` and `1 / |x|^{3/2}` as `x → -∞`), the negative tail
dominates (`-∞` of order `√M` vs. `+∞` of order `log M`), so `L(c) = -∞` for every `c : ℝ`. -/
theorem hasExtSymTruncMean_bot_asymmetricPowerLawMeasure (c : ℝ) :
    HasExtSymTruncMean asymmetricPowerLawMeasure c ⊥ := by
  have h_bound : ∀ᶠ M : ℝ in atTop,
      symTruncIntegral asymmetricPowerLawMeasure c M ≤
        Real.log (1 + (c + M) ^ 2) / (2 * Real.pi) -
          (1 / (4 * Real.sqrt 2)) * Real.sqrt (M - c - 1) + 1 / (4 * Real.sqrt 2) := by
    filter_upwards [eventually_ge_atTop (|c| + 2)] with M hM
    have hcM_pos : 1 ≤ c + M := by linarith [neg_le_abs c]
    have hMc_ge : 2 ≤ M - c := by linarith [le_abs_self c]
    have h_eq : symTruncIntegral asymmetricPowerLawMeasure c M =
        ∫ x in Icc (c - M) (c + M), asymmetricPowerLawDensity x * x := by
      have hf_meas : Measurable fun x : ℝ ↦ ENNReal.ofReal (asymmetricPowerLawDensity x) :=
        ENNReal.measurable_ofReal.comp measurable_asymmetricPowerLawDensity
      rw [symTruncIntegral_def, asymmetricPowerLawMeasure,
        setIntegral_withDensity_eq_setIntegral_toReal_smul hf_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun x : ℝ ↦ x) measurableSet_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      rw [ENNReal.toReal_ofReal (asymmetricPowerLawDensity_nonneg x), smul_eq_mul]
    rw [h_eq]
    have hunion : Icc (c - M) (c + M) = Ico (c - M) 0 ∪ Icc 0 (c + M) :=
      (Ico_union_Icc_eq_Icc (by linarith [neg_le_abs c]) (by linarith [le_abs_self c])).symm
    have hdisj : Disjoint (Ico (c - M) (0 : ℝ)) (Icc (0 : ℝ) (c + M)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    have hint_neg :
        IntegrableOn (fun x : ℝ ↦ asymmetricPowerLawDensity x * x) (Ico (c - M) (0 : ℝ)) :=
      ((integrableOn_Iic_asymmetricPowerLawDensity.mono_set Icc_subset_Iic_self).mul_continuousOn
        continuousOn_id isCompact_Icc).mono_set Ico_subset_Icc_self
    have hcont : Continuous fun x : ℝ ↦ x / (Real.pi * (1 + x ^ 2)) :=
      continuous_id.div (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
        fun x ↦ by positivity
    have hint_pos :
        IntegrableOn (fun x : ℝ ↦ asymmetricPowerLawDensity x * x) (Icc (0 : ℝ) (c + M)) :=
      (hcont.continuousOn.integrableOn_Icc).congr_fun
        (fun x hx ↦ by simp only [asymmetricPowerLawDensity, ite_eq_left hx.1, inv_mul_eq_div])
        measurableSet_Icc
    rw [hunion, setIntegral_union hdisj measurableSet_Icc hint_neg hint_pos]
    have hright_eval : ∫ x in Icc (0 : ℝ) (c + M), asymmetricPowerLawDensity x * x =
        Real.log (1 + (c + M) ^ 2) / (2 * Real.pi) := by
      have hcongr : Set.EqOn (fun x : ℝ ↦ asymmetricPowerLawDensity x * x)
          (fun x : ℝ ↦ x / (Real.pi * (1 + x ^ 2))) (Icc 0 (c + M)) := fun x hx ↦ by
        simp only [asymmetricPowerLawDensity, ite_eq_left hx.1, inv_mul_eq_div]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [le_abs_self c, neg_le_abs c])]
      have hd : ∀ x ∈ uIcc (0 : ℝ) (c + M),
          HasDerivAt (fun t : ℝ ↦ Real.log (1 + t ^ 2) / (2 * Real.pi))
            (x / (Real.pi * (1 + x ^ 2))) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
          simpa [pow_two] using ((hasDerivAt_id' x).pow 2).const_add 1
        convert (h1.log (by positivity : 1 + x ^ 2 ≠ 0)).div_const (2 * Real.pi) using 1
        field_simp [Real.pi_ne_zero]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]; simp
    have hleft_bound : ∫ x in Ico (c - M) (0 : ℝ), asymmetricPowerLawDensity x * x ≤
        -(1 / (4 * Real.sqrt 2)) * Real.sqrt (M - c - 1) + 1 / (4 * Real.sqrt 2) := by
      have hsub_int : ∫ x in Ico (c - M) (0 : ℝ), asymmetricPowerLawDensity x * x ≤
          ∫ x in Icc (c - M) (-1), asymmetricPowerLawDensity x * x := by
        have hsplit2 : Ico (c - M) (0 : ℝ) = Icc (c - M) (-1) ∪ Ioo (-1) 0 := by
          ext x; simp only [mem_Ico, mem_union, mem_Icc, mem_Ioo]
          exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt x (-1)).imp (fun hx ↦ ⟨h1, hx⟩) (fun hx ↦ ⟨hx, h2⟩),
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩) (fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)⟩
        have hdisj2 : Disjoint (Icc (c - M) (-1 : ℝ)) (Ioo (-1) 0) :=
          Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
        rw [hsplit2, setIntegral_union hdisj2 measurableSet_Ioo
          (hint_neg.mono_set fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
          (hint_neg.mono_set fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)]
        have hnonpos : ∫ x in Ioo (-1 : ℝ) 0, asymmetricPowerLawDensity x * x ≤ 0 :=
          setIntegral_nonpos measurableSet_Ioo fun x hx ↦
            mul_nonpos_of_nonneg_of_nonpos (asymmetricPowerLawDensity_nonneg x) hx.2.le
        linarith
      have hpt : ∀ x ∈ Icc (c - M) (-1 : ℝ),
          asymmetricPowerLawDensity x * x ≤ -(1 / (8 * Real.sqrt 2)) * (-x) ^ (-(1 / 2 : ℝ)) := by
        intro x hx
        have hx_pos : 0 < -x := by linarith [hx.2]
        simp only [asymmetricPowerLawDensity, ite_eq_right (by linarith [hx.2] : ¬ 0 ≤ x)]
        have hrpow_le : (2 * (-x)) ^ (-(3 / 2 : ℝ)) ≤ (1 - x) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith [hx.2]) (by linarith [hx.2]) (by norm_num)
        have h2pow : (2 * (-x)) ^ (-(3 / 2 : ℝ)) =
            (1 / (2 * Real.sqrt 2)) * (-x) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hx_pos.le, Real.rpow_neg (by norm_num),
            show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
            Real.rpow_one, Real.sqrt_eq_rpow, one_div]; ring
        have hx_mul : (-x) ^ (-(3 / 2 : ℝ)) * (-x) = (-x) ^ (-(1 / 2 : ℝ)) := by
          conv_rhs => rw [show -(1 / 2 : ℝ) = -(3 / 2 : ℝ) + 1 by norm_num,
            Real.rpow_add hx_pos, Real.rpow_one]
        calc ((1 - x) ^ (-(3 / 2 : ℝ)) / 4) * x
            = -(((1 - x) ^ (-(3 / 2 : ℝ)) / 4) * (-x)) := by ring
          _ ≤ -(((2 * (-x)) ^ (-(3 / 2 : ℝ)) / 4) * (-x)) := by gcongr
          _ = -(1 / (8 * Real.sqrt 2)) * ((-x) ^ (-(3 / 2 : ℝ)) * (-x)) := by rw [h2pow]; ring
          _ = -(1 / (8 * Real.sqrt 2)) * (-x) ^ (-(1 / 2 : ℝ)) := by rw [hx_mul]
      have hmono : ∫ x in Icc (c - M) (-1 : ℝ), asymmetricPowerLawDensity x * x ≤
          ∫ x in Icc (c - M) (-1 : ℝ), -(1 / (8 * Real.sqrt 2)) * (-x) ^ (-(1 / 2 : ℝ)) :=
        setIntegral_mono_on (hint_neg.mono_set fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
          ((continuousOn_neg.rpow_const fun _ hx ↦ Or.inl (by linarith [hx.2])).const_mul
            (-(1 / (8 * Real.sqrt 2))) |>.integrableOn_Icc) measurableSet_Icc hpt
      have hftc : ∫ x in Icc (c - M) (-1 : ℝ), -(1 / (8 * Real.sqrt 2)) * (-x) ^ (-(1 / 2 : ℝ)) =
          -(1 / (4 * Real.sqrt 2)) * Real.sqrt (M - c) + 1 / (4 * Real.sqrt 2) := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [neg_le_abs c])]
        have hd : ∀ x ∈ uIcc (c - M) (-1 : ℝ),
            HasDerivAt (fun t : ℝ ↦ -2 * (-t) ^ (1 / 2 : ℝ)) ((-x) ^ (-(1 / 2 : ℝ))) x :=
          fun x hx ↦ by
            have hx_neg : x ≤ -1 := by rcases mem_uIcc.mp hx with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
            have h2 := ((hasDerivAt_neg x).rpow_const (p := (1 / 2 : ℝ))
              (Or.inl (by linarith))).const_mul (-2 : ℝ)
            convert h2 using 1; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring
        have hcont_r : ContinuousOn (fun x : ℝ ↦ (-x) ^ (-(1 / 2 : ℝ))) (uIcc (c - M) (-1)) :=
          continuousOn_neg.rpow_const fun _ hx ↦ Or.inl <| by
            rcases mem_uIcc.mp hx with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_r.intervalIntegrable]
        simp only [neg_neg, ← Real.sqrt_eq_rpow, Real.sqrt_one, show -(c - M) = M - c by ring]
        field_simp [(by positivity : (Real.sqrt 2 : ℝ) ≠ 0)]; ring
      linarith [hsub_int, hmono, hftc, mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith : M - c - 1 ≤ M - c))
        (by positivity : 0 ≤ 1 / (4 * Real.sqrt 2))]
    linarith
  have hlog_sub_sqrt : Tendsto (fun M : ℝ ↦
      Real.log (1 + (c + M) ^ 2) / (2 * Real.pi) -
        (1 / (4 * Real.sqrt 2)) * Real.sqrt (M - c - 1)) atTop atBot := by
    have hlog_div : Tendsto (fun M : ℝ ↦
        (Real.log (1 + (c + M) ^ 2) / (2 * Real.pi)) / Real.sqrt (M - c - 1)) atTop (𝓝 0) := by
      have hpow_lim : Tendsto (fun y : ℝ ↦ Real.log y / y ^ (4⁻¹ : ℝ)) atTop (𝓝 0) :=
        (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4⁻¹)).tendsto_div_nhds_zero
      have hcomp := (hpow_lim.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_left atTop c tendsto_id)))).const_mul (1 / Real.pi)
      rw [mul_zero] at hcomp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp ?_ ?_
      · filter_upwards [eventually_ge_atTop (|c| + 2)] with M hM
        exact div_nonneg (div_nonneg (Real.log_nonneg (by linarith [sq_nonneg (c + M)]))
          (by positivity)) (Real.sqrt_nonneg _)
      · filter_upwards [eventually_ge_atTop (4 * |c| + 8)] with M hM
        have hMc1_pos : 0 < M - c - 1 := by linarith [le_abs_self c, neg_le_abs c]
        have hy_pos : 0 < 1 + (c + M) ^ 2 := by positivity
        have h1_rpow : (1 + (c + M) ^ 2) ^ (4⁻¹ : ℝ) ≤ 2 * Real.sqrt (M - c - 1) := by
          have h4le : (4 : ℝ) ^ (4⁻¹ : ℝ) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
              (by norm_num : (4⁻¹ : ℝ) ≤ 1 / 2)).trans_eq
              (by rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)])
          have hsq_rpow : ((M - c - 1) ^ (2 : ℝ)) ^ (4⁻¹ : ℝ) = Real.sqrt (M - c - 1) := by
            rw [← Real.rpow_mul hMc1_pos.le, show (2 : ℝ) * (4⁻¹ : ℝ) = 1 / 2 by norm_num,
              Real.sqrt_eq_rpow]
          calc (1 + (c + M) ^ 2) ^ (4⁻¹ : ℝ)
              ≤ (4 * (M - c - 1) ^ 2) ^ (4⁻¹ : ℝ) :=
                  Real.rpow_le_rpow hy_pos.le
                    (by nlinarith [abs_nonneg c, le_abs_self c, neg_le_abs c]) (by norm_num)
            _ = (4 : ℝ) ^ (4⁻¹ : ℝ) * ((M - c - 1) ^ (2 : ℝ)) ^ (4⁻¹ : ℝ) := by
                  rw [Real.mul_rpow (by norm_num) (sq_nonneg _), Real.rpow_two]
            _ ≤ 2 * Real.sqrt (M - c - 1) := by
                  rw [hsq_rpow]; exact mul_le_mul_of_nonneg_right h4le (Real.sqrt_nonneg _)
        have hsqrt_pos : 0 < Real.sqrt (M - c - 1) := Real.sqrt_pos.mpr hMc1_pos
        have hrpow_pos : 0 < (1 + (c + M) ^ 2) ^ (4⁻¹ : ℝ) := Real.rpow_pos_of_pos hy_pos _
        calc (Real.log (1 + (c + M) ^ 2) / (2 * Real.pi)) / Real.sqrt (M - c - 1)
            = (1 / (2 * Real.pi)) * (Real.log (1 + (c + M) ^ 2) / Real.sqrt (M - c - 1)) := by ring
          _ ≤ (1 / (2 * Real.pi)) *
                (Real.log (1 + (c + M) ^ 2) / ((1 + (c + M) ^ 2) ^ (4⁻¹ : ℝ) / 2)) := by
              gcongr
              · exact Real.log_nonneg (by linarith [sq_nonneg (c + M)])
              · linarith
          _ = (1 / Real.pi) * (Real.log (1 + (c + M) ^ 2) / (1 + (c + M) ^ 2) ^ (4⁻¹ : ℝ)) := by
              field_simp [Real.pi_ne_zero]
    have hsqrt_atTop : Tendsto (fun M : ℝ ↦ Real.sqrt (M - c - 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_atTop_add_const_right atTop (-1 : ℝ)
          (tendsto_atTop_add_const_right atTop (-c) tendsto_id)))
    have hsub := hlog_div.sub_const (1 / (4 * Real.sqrt 2)); rw [zero_sub] at hsub
    have hlim_neg : Tendsto (fun M : ℝ ↦
        Real.sqrt (M - c - 1) *
          ((Real.log (1 + (c + M) ^ 2) / (2 * Real.pi)) / Real.sqrt (M - c - 1) -
            1 / (4 * Real.sqrt 2))) atTop atBot :=
      Tendsto.atTop_mul_neg (by norm_num : -(1 / (4 * Real.sqrt 2)) < 0) hsqrt_atTop hsub
    refine hlim_neg.congr' ?_
    filter_upwards [eventually_ge_atTop (|c| + 2)] with M hM
    have hsqrt_ne : Real.sqrt (M - c - 1) ≠ 0 :=
      (Real.sqrt_pos.mpr (by linarith [le_abs_self c, neg_le_abs c])).ne'
    field_simp [hsqrt_ne]
  rw [hasExtSymTruncMean_iff]
  exact EReal.tendsto_coe_nhds_bot_iff.mpr
    (tendsto_atBot_mono' atTop h_bound (tendsto_atBot_add_const_right atTop _ hlog_sub_sqrt))

end HalfLineTrichotomy

section MultipliersAndCauchyPathology

/-- A probability law `P` on `ℝ` has **multiplier mean** `m : ℝ` along a parameter filter
`l : Filter Λ` with respect to `φ : Λ → ℝ → ℝ` (`E_{mult}(X) = lim_λ E[φ_λ(X) X] = m`,
`main.tex` lines 958–962, 994–996) if `φ_λ(x) → 1` along `l` for `P`-a.e. `x`,
`x ↦ φ_λ(x) * x` is `P`-integrable eventually along `l`, and `∫ x, φ_λ(x) * x ∂P → m` along `l`. -/
def HasMultiplierMeanAlong {Λ : Type*} (l : Filter Λ) (P : Measure ℝ)
    (φ : Λ → ℝ → ℝ) (m : ℝ) : Prop :=
  (∀ᵐ x ∂P, Tendsto (fun lam ↦ φ lam x) l (𝓝 1)) ∧
    (∀ᶠ lam in l, Integrable (fun x ↦ φ lam x * x) P) ∧
    Tendsto (fun lam ↦ ∫ x, φ lam x * x ∂P) l (𝓝 m)

theorem hasMultiplierMeanAlong_def {Λ : Type*} (l : Filter Λ) (P : Measure ℝ)
    (φ : Λ → ℝ → ℝ) (m : ℝ) :
    HasMultiplierMeanAlong l P φ m ↔
      (∀ᵐ x ∂P, Tendsto (fun lam ↦ φ lam x) l (𝓝 1)) ∧
        (∀ᶠ lam in l, Integrable (fun x ↦ φ lam x * x) P) ∧
        Tendsto (fun lam ↦ ∫ x, φ lam x * x ∂P) l (𝓝 m) := Iff.rfl

theorem HasMultiplierMeanAlong.unique {Λ : Type*} {l : Filter Λ} [l.NeBot] {P : Measure ℝ}
    {φ : Λ → ℝ → ℝ} {m₁ m₂ : ℝ} (h₁ : HasMultiplierMeanAlong l P φ m₁)
    (h₂ : HasMultiplierMeanAlong l P φ m₂) : m₁ = m₂ :=
  tendsto_nhds_unique h₁.2.2 h₂.2.2

/-- Multiplier mean at `lam₀ : ℝ` (`λ → λ₀`, `λ ≠ λ₀`, `main.tex` lines 958–962, 994–996). -/
def HasMultiplierMeanAt (lam₀ : ℝ) (P : Measure ℝ) (φ : ℝ → ℝ → ℝ) (m : ℝ) : Prop :=
  HasMultiplierMeanAlong (𝓝[≠] lam₀) P φ m

theorem hasMultiplierMeanAt_def (lam₀ : ℝ) (P : Measure ℝ) (φ : ℝ → ℝ → ℝ) (m : ℝ) :
    HasMultiplierMeanAt lam₀ P φ m ↔
      (∀ᵐ x ∂P, Tendsto (fun lam ↦ φ lam x) (𝓝[≠] lam₀) (𝓝 1)) ∧
        (∀ᶠ lam in 𝓝[≠] lam₀, Integrable (fun x ↦ φ lam x * x) P) ∧
        Tendsto (fun lam ↦ ∫ x, φ lam x * x ∂P) (𝓝[≠] lam₀) (𝓝 m) := Iff.rfl

/-- Right-hand (`λ → 0⁺`) **multiplier mean** `HasMultiplierMeanAlong (𝓝[>] 0) P φ m`, matching
the one-sided limit `λ → 0⁺` used by both Section 4 multiplier families (`indicatorMultiplier`
at `main.tex` lines 962–969 and `cauchyExpMultiplier` at lines 1004–1061). -/
def HasMultiplierMean (P : Measure ℝ) (φ : ℝ → ℝ → ℝ) (m : ℝ) : Prop :=
  HasMultiplierMeanAlong (𝓝[>] (0 : ℝ)) P φ m

theorem hasMultiplierMean_def (P : Measure ℝ) (φ : ℝ → ℝ → ℝ) (m : ℝ) :
    HasMultiplierMean P φ m ↔
      (∀ᵐ x ∂P, Tendsto (fun lam ↦ φ lam x) (𝓝[>] 0) (𝓝 1)) ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ), Integrable (fun x ↦ φ lam x * x) P) ∧
        Tendsto (fun lam ↦ ∫ x, φ lam x * x ∂P) (𝓝[>] 0) (𝓝 m) := Iff.rfl

/-- Logical equivalence characterizing `HasMultiplierMean`. -/
@[grind =]
theorem hasMultiplierMean_iff (P : Measure ℝ) (φ : ℝ → ℝ → ℝ) (m : ℝ) :
    HasMultiplierMean P φ m ↔
      (∀ᵐ x ∂P, Tendsto (fun lam ↦ φ lam x) (𝓝[>] 0) (𝓝 1)) ∧
        (∀ᶠ lam in 𝓝[>] (0 : ℝ), Integrable (fun x ↦ φ lam x * x) P) ∧
        Tendsto (fun lam ↦ ∫ x, φ lam x * x ∂P) (𝓝[>] 0) (𝓝 m) := Iff.rfl

theorem HasMultiplierMeanAt.hasMultiplierMean {P : Measure ℝ} {φ : ℝ → ℝ → ℝ} {m : ℝ}
    (h : HasMultiplierMeanAt 0 P φ m) : HasMultiplierMean P φ m :=
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'
  ⟨h.1.mono fun _ hx ↦ hx.mono_left hle, hle h.2.1, h.2.2.mono_left hle⟩

/-- Non-triviality guard: `φ ≡ 0` cannot witness a multiplier mean for any nonzero measure `P`. -/
theorem not_hasMultiplierMeanAlong_zero {Λ : Type*} {l : Filter Λ} [l.NeBot]
    {P : Measure ℝ} (hP : P Set.univ ≠ 0) (m : ℝ) :
    ¬ HasMultiplierMeanAlong l P (fun _ _ ↦ 0) m := by
  rintro ⟨h_ae, _⟩
  have hne : ∃ x : ℝ, Tendsto (fun _ : Λ ↦ (0 : ℝ)) l (𝓝 1) := by
    by_contra h_all; push Not at h_all
    exact hP (measure_mono_null (fun x _ ↦ h_all x) (ae_iff.mp h_ae))
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hne.choose_spec)

/-- In particular, `φ ≡ 0` does not satisfy `HasMultiplierMean` for any probability measure `P`. -/
theorem not_hasMultiplierMean_zero (P : Measure ℝ) [IsProbabilityMeasure P] (m : ℝ) :
    ¬ HasMultiplierMean P (fun _ _ ↦ 0) m :=
  not_hasMultiplierMeanAlong_zero (by simp) m

/-- Symmetric indicator multiplier `φ_λ(x) = χ_{[c - 1/λ, c + 1/λ]}(x)` (`main.tex` line 965). -/
noncomputable def indicatorMultiplier (c lam x : ℝ) : ℝ :=
  (Icc (c - lam⁻¹) (c + lam⁻¹)).indicator 1 x

theorem indicatorMultiplier_def (c lam x : ℝ) :
    indicatorMultiplier c lam x = (Icc (c - lam⁻¹) (c + lam⁻¹)).indicator 1 x := by rfl

/-- Evaluation of `indicatorMultiplier`. -/
@[simp, grind =]
theorem indicatorMultiplier_apply (c lam x : ℝ) :
    indicatorMultiplier c lam x = (Icc (c - lam⁻¹) (c + lam⁻¹)).indicator 1 x := by rfl

/-- Pointwise convergence `indicatorMultiplier c lam x → 1` as `lam → 0⁺`
(`main.tex` lines 960–969). -/
theorem tendsto_indicatorMultiplier_one (c x : ℝ) :
    Tendsto (fun lam ↦ indicatorMultiplier c lam x) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually_ge_atTop |x - c|] with lam hlam
  have hx_mem : x ∈ Icc (c - lam⁻¹) (c + lam⁻¹) := by
    rw [abs_le] at hlam; exact ⟨by linarith, by linarith⟩
  simp [hx_mem]

/-- **Indicator multiplier equivalence (`main.tex` lines 962–969)**: for locally finite `P`,
`HasMultiplierMean P (indicatorMultiplier c) m ↔ HasSymTruncMean P c m`. -/
theorem hasMultiplierMean_indicatorMultiplier_iff (P : Measure ℝ) [IsLocallyFiniteMeasure P]
    (c m : ℝ) :
    HasMultiplierMean P (indicatorMultiplier c) m ↔ HasSymTruncMean P c m := by
  have hfun (lam : ℝ) : (fun x ↦ indicatorMultiplier c lam x * x) =
      (Icc (c - lam⁻¹) (c + lam⁻¹)).indicator id := by
    ext x; by_cases hx : x ∈ Icc (c - lam⁻¹) (c + lam⁻¹) <;> simp [indicatorMultiplier, hx]
  have hint (lam : ℝ) : Integrable (fun x ↦ indicatorMultiplier c lam x * x) P := by
    rw [hfun]; exact (continuousOn_id.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have heval (lam : ℝ) : ∫ x, indicatorMultiplier c lam x * x ∂P = symTruncIntegral P c lam⁻¹ := by
    rw [hfun, integral_indicator measurableSet_Icc, symTruncIntegral_def]; simp only [id_eq]
  rw [hasMultiplierMean_def, hasSymTruncMean_iff]
  simp_rw [heval]
  refine ⟨fun ⟨_, _, hlim⟩ ↦ ?_, fun hlim ↦
    ⟨ae_of_all P (tendsto_indicatorMultiplier_one c), Eventually.of_forall hint,
      hlim.comp tendsto_inv_nhdsGT_zero⟩⟩
  have hinv_atTop : Tendsto Inv.inv atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM; exact inv_pos.mpr hM)
  simpa [Function.comp_def, inv_inv] using hlim.comp hinv_atTop

/-- Gray–Vogt asymmetric exponential multiplier family `φ_{λ, c}` (`main.tex` lines 1008–1014). -/
noncomputable def cauchyExpMultiplier (c lam x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-lam * x) else Real.exp (lam * x) * (1 + Real.pi * c * lam * x)

theorem cauchyExpMultiplier_def (c lam x : ℝ) :
    cauchyExpMultiplier c lam x =
      if 0 ≤ x then Real.exp (-lam * x) else Real.exp (lam * x) * (1 + Real.pi * c * lam * x) := by
  rfl

/-- Evaluation of `cauchyExpMultiplier`. -/
@[simp, grind =]
theorem cauchyExpMultiplier_apply (c lam x : ℝ) :
    cauchyExpMultiplier c lam x =
      if 0 ≤ x then Real.exp (-lam * x) else Real.exp (lam * x) * (1 + Real.pi * c * lam * x) := by
  rfl

/-- Pointwise convergence `cauchyExpMultiplier c lam x → 1` as `lam → 0⁺`
(`main.tex` lines 1017–1019). -/
theorem tendsto_cauchyExpMultiplier_one (c x : ℝ) :
    Tendsto (fun lam ↦ cauchyExpMultiplier c lam x) (𝓝[>] 0) (𝓝 1) := by
  by_cases hx : 0 ≤ x
  · simp_rw [cauchyExpMultiplier_def, ite_eq_left hx]
    simpa using ((by fun_prop : Continuous fun lam : ℝ ↦ Real.exp (-lam * x)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  · simp_rw [cauchyExpMultiplier_def, ite_eq_right hx]
    have hcont : Continuous fun lam : ℝ ↦ Real.exp (lam * x) * (1 + Real.pi * c * lam * x) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma cauchyPDFReal_zero_one (x : ℝ) :
    cauchyPDFReal 0 1 x = (Real.pi * (1 + x ^ 2))⁻¹ := by rw [cauchyPDFReal_def]; simp; ring

/-- **Integrability against the standard Cauchy distribution (`main.tex` lines 1016–1018)**:
for every `c : ℝ` and `0 < lam`, `x ↦ φ_{λ, c}(x) * x` is `cauchyMeasure 0 1`-integrable. -/
theorem integrable_cauchyExpMultiplier_cauchy (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x ↦ cauchyExpMultiplier c lam x * x) (ProbabilityTheory.cauchyMeasure 0 1) := by
  rw [TauCeti.Probability.integrable_cauchyMeasure_iff 0 one_ne_zero]
  simp only [smul_eq_mul]
  have haesm : AEStronglyMeasurable
      (fun x : ℝ ↦ cauchyPDFReal 0 1 x * (cauchyExpMultiplier c lam x * x)) volume :=
    ((measurable_cauchyPDFReal 0 1).mul (Measurable.mul
      (Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop))
      measurable_id)).aestronglyMeasurable
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_exp_mul_Iic hlam 0).const_mul (Real.pi⁻¹ + |c| * lam)).mono'
      haesm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, cauchyPDFReal_zero_one]
    have hquad_pos : 0 < 1 + x ^ 2 := by positivity
    rw [abs_of_pos (inv_pos.mpr (mul_pos Real.pi_pos hquad_pos))]
    have hx_le_quad : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    by_cases hx0 : x = 0
    · rw [hx0, cauchyExpMultiplier_def, ite_eq_left le_rfl, mul_zero, abs_zero, mul_zero,
        mul_zero]; positivity
    · rw [cauchyExpMultiplier_def, ite_eq_right (not_le_of_gt (lt_of_le_of_ne hx hx0)),
        abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlin : |1 + Real.pi * c * lam * x| ≤ 1 + Real.pi * |c| * lam * |x| := by
        simpa [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hlam] using
          abs_add_le (1 : ℝ) (Real.pi * c * lam * x)
      calc (Real.pi * (1 + x ^ 2))⁻¹ * (Real.exp (lam * x) * |1 + Real.pi * c * lam * x| * |x|)
          ≤ (Real.pi * (1 + x ^ 2))⁻¹ *
              (Real.exp (lam * x) * (1 + Real.pi * |c| * lam * |x|) * |x|) := by gcongr
        _ = Real.exp (lam * x) *
              (Real.pi⁻¹ * (|x| / (1 + x ^ 2)) + |c| * lam * (x ^ 2 / (1 + x ^ 2))) := by
              rw [← sq_abs x]; field_simp [Real.pi_ne_zero, hquad_pos.ne']
        _ ≤ Real.exp (lam * x) * (Real.pi⁻¹ * 1 + |c| * lam * 1) := by
              gcongr <;> exact (div_le_one hquad_pos).mpr (by first | exact hx_le_quad | linarith)
        _ = (Real.pi⁻¹ + |c| * lam) * Real.exp (lam * x) := by ring
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul Real.pi⁻¹).mono'
      haesm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, cauchyExpMultiplier_def, ite_eq_left hx.le, cauchyPDFReal_zero_one]
    have hquad_pos : 0 < 1 + x ^ 2 := by positivity
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
      (mul_nonneg (Real.exp_pos _).le hx.le))]
    calc (Real.pi * (1 + x ^ 2))⁻¹ * (Real.exp (-lam * x) * x)
        = Real.pi⁻¹ * (x / (1 + x ^ 2)) * Real.exp (-lam * x) := by
            field_simp [Real.pi_ne_zero, hquad_pos.ne']
      _ ≤ Real.pi⁻¹ * 1 * Real.exp (-lam * x) := by
            gcongr; exact (div_le_one hquad_pos).mpr (by nlinarith [sq_nonneg (x - 1)])
      _ = Real.pi⁻¹ * Real.exp (-lam * x) := by ring

private lemma integral_cauchyExpMultiplier_eq (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, cauchyExpMultiplier c lam x * x ∂(ProbabilityTheory.cauchyMeasure 0 1) =
      c * ∫ x in Ioi (0 : ℝ), lam * Real.exp (-lam * x) * (x ^ 2 / (1 + x ^ 2)) := by
  have hint := (TauCeti.Probability.integrable_cauchyMeasure_iff 0 one_ne_zero).mp
    (integrable_cauchyExpMultiplier_cauchy c hlam)
  simp only [smul_eq_mul] at hint
  have hpos_congr : Set.EqOn
      (fun x : ℝ ↦ cauchyPDFReal 0 1 x * (cauchyExpMultiplier c lam x * x))
      (fun x : ℝ ↦ Real.exp (-lam * x) * (x / (Real.pi * (1 + x ^ 2)))) (Ioi 0) := fun x hx ↦ by
    dsimp only; rw [cauchyExpMultiplier_def, ite_eq_left hx.le, cauchyPDFReal_zero_one]; ring
  have hneg_congr : Set.EqOn
      (fun x : ℝ ↦ cauchyPDFReal 0 1 x * (cauchyExpMultiplier c lam x * x))
      (fun x : ℝ ↦ Real.exp (lam * x) * (x / (Real.pi * (1 + x ^ 2))) +
        c * (lam * Real.exp (lam * x) * (x ^ 2 / (1 + x ^ 2)))) (Iio 0) := fun x hx ↦ by
    dsimp only; rw [cauchyExpMultiplier_def, ite_eq_right (not_le_of_gt hx), cauchyPDFReal_zero_one]
    field_simp [Real.pi_ne_zero]
  rw [TauCeti.Probability.integral_cauchyMeasure_eq 0 one_ne_zero]
  simp only [smul_eq_mul]
  rw [← integral_add_compl measurableSet_Iic hint, compl_Iic, integral_Iic_eq_integral_Iio,
    setIntegral_congr_fun measurableSet_Iio hneg_congr,
    setIntegral_congr_fun measurableSet_Ioi hpos_congr]
  have hcomp_neg := integral_comp_neg_Ioi (c := (0 : ℝ))
    (fun x : ℝ ↦ Real.exp (lam * x) * (x / (Real.pi * (1 + x ^ 2))) +
      c * (lam * Real.exp (lam * x) * (x ^ 2 / (1 + x ^ 2))))
  simp only [neg_zero, integral_Iic_eq_integral_Iio] at hcomp_neg
  rw [← hcomp_neg]
  have hneg_simp : Set.EqOn
      (fun u : ℝ ↦ Real.exp (lam * -u) * (-u / (Real.pi * (1 + (-u) ^ 2))) +
        c * (lam * Real.exp (lam * -u) * ((-u) ^ 2 / (1 + (-u) ^ 2))))
      (fun u : ℝ ↦ -(Real.exp (-lam * u) * (u / (Real.pi * (1 + u ^ 2)))) +
        c * (lam * Real.exp (-lam * u) * (u ^ 2 / (1 + u ^ 2)))) (Ioi 0) := fun u _ ↦ by
    dsimp only; rw [show lam * -u = -lam * u by ring, neg_sq u]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hneg_simp]
  have hint_sq_piece : IntegrableOn
      (fun u : ℝ ↦ lam * Real.exp (-lam * u) * (u ^ 2 / (1 + u ^ 2))) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).const_mul lam).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity : 0 < 1 + u ^ 2)).mpr (by linarith))
  have hneg_piece : IntegrableOn
      (fun x ↦ -(Real.exp (-lam * x) * (x / (Real.pi * (1 + x ^ 2))))) (Ioi 0) :=
    (hint.integrableOn.congr_fun hpos_congr measurableSet_Ioi).neg
  rw [integral_add hneg_piece (hint_sq_piece.const_mul c), integral_neg, integral_const_mul]
  ring

/-- **Linear scaling in `c` of the Cauchy multiplier integral (`main.tex` lines 1025–1029)**. -/
theorem cauchyExpMultiplier_integral_eq_mul (c : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, cauchyExpMultiplier c lam x * x ∂(ProbabilityTheory.cauchyMeasure 0 1) =
      c * ∫ x, cauchyExpMultiplier 1 lam x * x ∂(ProbabilityTheory.cauchyMeasure 0 1) := by
  rw [integral_cauchyExpMultiplier_eq c hlam, integral_cauchyExpMultiplier_eq 1 hlam, one_mul]

/-- **Normalization limit `m(λ, 1) → 1` as `λ → 0⁺` (`main.tex` lines 1033–1051)**. -/
theorem tendsto_cauchyExpMultiplier_integral_one :
    Tendsto (fun lam ↦ ∫ x, cauchyExpMultiplier 1 lam x * x ∂(ProbabilityTheory.cauchyMeasure 0 1))
      (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let K : ℝ := max 1 (2 / ε)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_frac : 1 - ε / 2 < K ^ 2 / (1 + K ^ 2) := by
    have hεK : 2 ≤ K * ε := (div_le_iff₀ hε).mp (le_max_right _ _)
    rw [lt_div_iff₀ (by positivity : 0 < 1 + K ^ 2)]; nlinarith
  have h_exp_lim : Tendsto (fun lam : ℝ ↦ (K ^ 2 / (1 + K ^ 2)) * Real.exp (-lam * K))
      (𝓝 0) (𝓝 (K ^ 2 / (1 + K ^ 2))) := by
    simpa using ((by fun_prop : Continuous fun lam : ℝ ↦
      (K ^ 2 / (1 + K ^ 2)) * Real.exp (-lam * K)).tendsto 0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((Metric.tendsto_nhds.mp h_exp_lim) ((K ^ 2 / (1 + K ^ 2)) - (1 - ε / 2))
      (sub_pos.mpr hK_frac))
  refine ⟨δ, hδ_pos, fun {lam} hlam_pos hlam_dist ↦ ?_⟩
  rw [mem_Ioi] at hlam_pos
  rw [integral_cauchyExpMultiplier_eq 1 hlam_pos, one_mul, Real.dist_eq, abs_lt]
  have hint_exp : IntegrableOn (fun u : ℝ ↦ lam * Real.exp (-lam * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam_pos) 0).const_mul lam
  have hpt_le : ∀ u : ℝ,
      lam * Real.exp (-lam * u) * (u ^ 2 / (1 + u ^ 2)) ≤ lam * Real.exp (-lam * u) := fun u ↦
    mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity : 0 < 1 + u ^ 2)).mpr (by linarith))
  have hint_main : IntegrableOn
      (fun u : ℝ ↦ lam * Real.exp (-lam * u) * (u ^ 2 / (1 + u ^ 2))) (Ioi 0) := by
    refine hint_exp.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt_le u
  have hupper : ∫ u in Ioi (0 : ℝ), lam * Real.exp (-lam * u) * (u ^ 2 / (1 + u ^ 2)) ≤ 1 := by
    refine (setIntegral_mono_on hint_main hint_exp measurableSet_Ioi fun u _ ↦ hpt_le u).trans_eq ?_
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam_pos) 0]
    simp only [mul_zero, Real.exp_zero]; field_simp [hlam_pos.ne']
  have hlower : (K ^ 2 / (1 + K ^ 2)) * Real.exp (-lam * K) ≤
      ∫ u in Ioi (0 : ℝ), lam * Real.exp (-lam * u) * (u ^ 2 / (1 + u ^ 2)) := by
    calc (K ^ 2 / (1 + K ^ 2)) * Real.exp (-lam * K)
        = ∫ u in Ioi K, lam * Real.exp (-lam * u) * (K ^ 2 / (1 + K ^ 2)) := by
            rw [integral_mul_const, integral_const_mul,
              integral_exp_mul_Ioi (neg_lt_zero.mpr hlam_pos) K]; field_simp [hlam_pos.ne']
      _ ≤ ∫ u in Ioi K, lam * Real.exp (-lam * u) * (u ^ 2 / (1 + u ^ 2)) := by
            refine setIntegral_mono_on
              ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam_pos) K).const_mul lam |>.mul_const _)
              (hint_main.mono_set (Ioi_subset_Ioi hK_pos.le)) measurableSet_Ioi fun u hu ↦
              mul_le_mul_of_nonneg_left
                ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
                  (by nlinarith [show K < u from hu])) (by positivity)
      _ ≤ ∫ u in Ioi (0 : ℝ), lam * Real.exp (-lam * u) * (u ^ 2 / (1 + u ^ 2)) :=
            setIntegral_mono_set hint_main (ae_of_all _ fun _ ↦ by positivity)
              (Eventually.of_forall (Ioi_subset_Ioi hK_pos.le))
  have hdist_exp := hδ hlam_dist
  rw [Real.dist_eq, abs_lt] at hdist_exp
  constructor <;> linarith

/-- **Cauchy multiplier pathology (`main.tex` lines 1053–1063)**: for EVERY real constant
`c : ℝ`, the standard Cauchy distribution `cauchyMeasure 0 1` has multiplier mean equal to `c`
with respect to `cauchyExpMultiplier c`. Thus, unlike `L(c)` (which is uniquely `0`), multiplier
means can be tuned to any arbitrary real number by choosing the mollifier's left/right tail
weights. -/
theorem hasMultiplierMean_cauchyExpMultiplier (c : ℝ) :
    HasMultiplierMean (ProbabilityTheory.cauchyMeasure 0 1) (cauchyExpMultiplier c) c := by
  refine ⟨ae_of_all _ (tendsto_cauchyExpMultiplier_one c),
    Filter.eventually_of_mem self_mem_nhdsWithin fun _ (hlam : 0 < _) ↦
      integrable_cauchyExpMultiplier_cauchy c hlam, ?_⟩
  refine (by simpa using tendsto_cauchyExpMultiplier_integral_one.const_mul c :
    Tendsto (fun lam ↦
      c * ∫ x, cauchyExpMultiplier 1 lam x * x ∂(ProbabilityTheory.cauchyMeasure 0 1))
      (𝓝[>] 0) (𝓝 c)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  exact (cauchyExpMultiplier_integral_eq_mul c hlam).symm

end MultipliersAndCauchyPathology

end Papers.arxiv_1210_3908
