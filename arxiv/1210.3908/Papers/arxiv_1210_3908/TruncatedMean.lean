module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gray, Andrew Vogt, "The Mean:
   Axiomatics, Generalizations, Applications", arXiv:1210.3908 (v2),
   https://arxiv.org/abs/1210.3908. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import TauCeti.Probability.Distributions.Cauchy.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extending the Mean via Symmetric and Asymmetric Truncations

Formalization of the general theory in Section 3 ("Extending the Mean") of John E. Gray and
Andrew Vogt, *The Mean: Axiomatics, Generalizations, Applications* (`arXiv:1210.3908v2`).

## Main declarations

- `symTruncIntegral`, `HasSymTruncMean`, `HasExtSymTruncMean`: symmetric truncated integrals
  $\int_{[c - M, c + M]} x \, P(dx)$ and their finite (`ℝ`) and extended-real (`[-∞, ∞]`)
  limits $L(c)$ as $M \to \infty$, together with uniqueness, interval-splitting identities,
  monotonicity in the center $c$, and agreement with the Bochner integral when $x \in L^1(P)$
  (`Integrable.hasSymTruncMean`).
- `hasSymTruncMean_cauchyMeasure`: for every nondegenerate Cauchy law `cauchyMeasure x₀ γ`
  (`γ ≠ 0`), $L(c) = x_0$ for all $c \in \mathbb{R}$ (in particular, $L(c) = 0$ for all $c$
  for the standard Cauchy distribution).
- `HasAsymTruncMeanOne` and `hasAsymTruncMeanOne_iff_hasSymTruncMean_midpoint`: asymmetric
  extension L-1 over $[a - M, b + M]$ reduces to $L((a + b) / 2)$.
- `HasAsymTruncMeanTwo`, `hasAsymTruncMeanTwo_iff_integrable`, and
  `hasAsymTruncMeanTwo_eq_integral` (Proposition 3.1): independent two-sided truncation
  $\lim_{\min\{M, K\} \to \infty} \int_{[a - M, b + K]} x \, P(dx)$ exists if and only if
  $x$ is $P$-integrable, in which case it equals $\int x \, dP$.
- `liminf_symTruncIntegral_ge_of_hasExtSymTruncMean`,
  `limsup_symTruncIntegral_le_of_hasExtSymTruncMean`, and
  `eq_of_hasExtSymTruncMean_of_lt` (Lemma 3.2, informally cited as Lemma 3.1 in the paper's
  prose): order comparison of $\liminf$ and $\limsup$ across centers $c_1 < c_2$, and constancy
  $L(c_1) = L(c_2)$ whenever both limits exist in $[-\infty, \infty]$.
- `SymTruncMeanNone`, `SymTruncMeanUniqueFinite`, `SymTruncMeanAllConst`,
  `SymTruncMeanRightPosInfty`, `SymTruncMeanLeftNegInfty`,
  `symTruncMean_pentachotomy_disjoint`, `symTruncMean_pentachotomy`, and
  `symTruncMean_pentachotomy_exact` (Theorem 3.3, informally cited as Theorem 3.1 in the paper's
  prose): exact five-way classification of the existence and constancy of $L(c)$ for a Borel
  probability measure on $\mathbb{R}$.

## Source correspondence

From `main.tex` (`arXiv:1210.3908v2`, Section 3):

- Symmetric truncated integral and limit $L(c)$ (lines 488–503): `symTruncIntegral`,
  `HasSymTruncMean`, `Integrable.hasSymTruncMean`, `hasSymTruncMean_cauchyMeasure`.
- Asymmetric extensions L-1 and L-2, and Proposition 3.1 (lines 505–563):
  `HasAsymTruncMeanOne`, `hasAsymTruncMeanOne_iff_hasSymTruncMean_midpoint`,
  `HasAsymTruncMeanTwo`, `hasAsymTruncMeanTwo_iff_integrable`,
  `hasAsymTruncMeanTwo_eq_integral`.
- Extended-real limit $L(c) \in [-\infty, \infty]$ and Lemma 3.2 (prose "Lemma 3.1",
  lines 565–642): `HasExtSymTruncMean`, `liminf_symTruncIntegral_ge_of_hasExtSymTruncMean`,
  `limsup_symTruncIntegral_le_of_hasExtSymTruncMean`, `eq_of_hasExtSymTruncMean_of_lt`.
- Theorem 3.3 pentachotomy (prose "Theorem 3.1", lines 644–712): `SymTruncMeanNone`,
  `SymTruncMeanUniqueFinite`, `SymTruncMeanAllConst`, `SymTruncMeanRightPosInfty`,
  `SymTruncMeanLeftNegInfty`, `symTruncMean_pentachotomy_disjoint`,
  `symTruncMean_pentachotomy`, `symTruncMean_pentachotomy_exact`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_1210_3908

section TruncatedIntegral

/-- The symmetric truncated integral of `x ↦ x` about center `c` with half-width `M`,
defined as `∫ x in Set.Icc (c - M) (c + M), x ∂P`. -/
noncomputable def symTruncIntegral (P : Measure ℝ) (c M : ℝ) : ℝ :=
  ∫ x in Icc (c - M) (c + M), x ∂P

/-- Unfolding lemma for `symTruncIntegral`. -/
theorem symTruncIntegral_def (P : Measure ℝ) (c M : ℝ) :
    symTruncIntegral P c M = ∫ x in Icc (c - M) (c + M), x ∂P := by
  rfl

private lemma integrableOn_id_Icc (P : Measure ℝ) [IsLocallyFiniteMeasure P] (a b : ℝ) :
    IntegrableOn id (Icc a b) P :=
  continuousOn_id.integrableOn_Icc

private lemma integrableOn_id_Ioc (P : Measure ℝ) [IsLocallyFiniteMeasure P] (a b : ℝ) :
    IntegrableOn id (Ioc a b) P :=
  (integrableOn_id_Icc P a b).mono_set Ioc_subset_Icc_self

private lemma integrableOn_id_Ico (P : Measure ℝ) [IsLocallyFiniteMeasure P] (a b : ℝ) :
    IntegrableOn id (Ico a b) P :=
  (integrableOn_id_Icc P a b).mono_set Ico_subset_Icc_self

private lemma disjoint_Ico_Icc (a b c : ℝ) : Disjoint (Ico a b) (Icc b c) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]

private lemma disjoint_Icc_Ioc (a b c : ℝ) : Disjoint (Icc a b) (Ioc b c) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]

private lemma disjoint_Ioc_Ioc (a b c : ℝ) : Disjoint (Ioc a b) (Ioc b c) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]

private lemma disjoint_Ico_Ico (a b c : ℝ) : Disjoint (Ico a b) (Ico b c) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by linarith [hx1.2, hx2.1]

/-- Interval-splitting identity comparing symmetric truncated integrals at centers `c₁ ≤ c₂`
whenever `M` is large enough that `c₂ - M ≤ c₁ + M` (the two truncation intervals overlap). -/
theorem symTruncIntegral_eq_add_sub {P : Measure ℝ} [IsLocallyFiniteMeasure P]
    {c₁ c₂ M : ℝ} (hc : c₁ ≤ c₂) (hM : c₂ - M ≤ c₁ + M) :
    symTruncIntegral P c₂ M = symTruncIntegral P c₁ M +
      (∫ x in Ioc (c₁ + M) (c₂ + M), x ∂P) - (∫ x in Ico (c₁ - M) (c₂ - M), x ∂P) := by
  have h1 : Icc (c₁ - M) (c₁ + M) = Ico (c₁ - M) (c₂ - M) ∪ Icc (c₂ - M) (c₁ + M) :=
    (Ico_union_Icc_eq_Icc (by linarith) hM).symm
  have h2 : Icc (c₂ - M) (c₂ + M) = Icc (c₂ - M) (c₁ + M) ∪ Ioc (c₁ + M) (c₂ + M) :=
    (Icc_union_Ioc_eq_Icc hM (by linarith)).symm
  have hint1 : symTruncIntegral P c₁ M =
      (∫ x in Ico (c₁ - M) (c₂ - M), x ∂P) + (∫ x in Icc (c₂ - M) (c₁ + M), x ∂P) := by
    rw [symTruncIntegral_def, h1]
    exact setIntegral_union (disjoint_Ico_Icc _ _ _) measurableSet_Icc
      (integrableOn_id_Ico P _ _) (integrableOn_id_Icc P _ _)
  have hint2 : symTruncIntegral P c₂ M =
      (∫ x in Icc (c₂ - M) (c₁ + M), x ∂P) + (∫ x in Ioc (c₁ + M) (c₂ + M), x ∂P) := by
    rw [symTruncIntegral_def, h2]
    exact setIntegral_union (disjoint_Icc_Ioc _ _ _) measurableSet_Ioc
      (integrableOn_id_Icc P _ _) (integrableOn_id_Ioc P _ _)
  linarith

/-- For `c₁ ≤ c₂` and `M ≥ max (-c₁) c₂`, the symmetric truncated integral is monotone in the
center: `symTruncIntegral P c₁ M ≤ symTruncIntegral P c₂ M`. -/
theorem symTruncIntegral_mono_center {P : Measure ℝ} [IsLocallyFiniteMeasure P]
    {c₁ c₂ M : ℝ} (hc : c₁ ≤ c₂) (hM : max (-c₁) c₂ ≤ M) :
    symTruncIntegral P c₁ M ≤ symTruncIntegral P c₂ M := by
  have hM1 : -c₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : c₂ ≤ M := le_trans (le_max_right _ _) hM
  have hoverlap : c₂ - M ≤ c₁ + M := by linarith
  have hpos : 0 ≤ ∫ x in Ioc (c₁ + M) (c₂ + M), x ∂P := by
    refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
    linarith [hx.1]
  have hneg : ∫ x in Ico (c₁ - M) (c₂ - M), x ∂P ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ico fun x hx ↦ ?_
    linarith [hx.2]
  rw [symTruncIntegral_eq_add_sub hc hoverlap]
  linarith

end TruncatedIntegral

section SymmetricMean

/-- `HasSymTruncMean P c m` holds when the symmetric truncated integral about `c` converges to
the finite real number `m` as `M → ∞`. -/
@[expose] def HasSymTruncMean (P : Measure ℝ) (c m : ℝ) : Prop :=
  Tendsto (symTruncIntegral P c) atTop (𝓝 m)

/-- Unfolding lemma for `HasSymTruncMean`. -/
theorem hasSymTruncMean_def (P : Measure ℝ) (c m : ℝ) :
    HasSymTruncMean P c m ↔ Tendsto (symTruncIntegral P c) atTop (𝓝 m) :=
  Iff.rfl

/-- Characterization of `HasSymTruncMean` in terms of `Filter.Tendsto`. -/
@[simp, grind =]
theorem hasSymTruncMean_iff (P : Measure ℝ) (c m : ℝ) :
    HasSymTruncMean P c m ↔ Tendsto (symTruncIntegral P c) atTop (𝓝 m) :=
  Iff.rfl

/-- Uniqueness of the finite symmetric truncated mean at a fixed center `c`. -/
theorem HasSymTruncMean.unique {P : Measure ℝ} {c m₁ m₂ : ℝ}
    (h₁ : HasSymTruncMean P c m₁) (h₂ : HasSymTruncMean P c m₂) : m₁ = m₂ :=
  tendsto_nhds_unique h₁ h₂

/-- `HasExtSymTruncMean P c L` holds when the symmetric truncated integral about `c` converges
in `EReal` (`[-∞, ∞]`) to `L` as `M → ∞`. -/
@[expose] def HasExtSymTruncMean (P : Measure ℝ) (c : ℝ) (L : EReal) : Prop :=
  Tendsto (fun M : ℝ ↦ ((symTruncIntegral P c M : ℝ) : EReal)) atTop (𝓝 L)

/-- Unfolding lemma for `HasExtSymTruncMean`. -/
theorem hasExtSymTruncMean_def (P : Measure ℝ) (c : ℝ) (L : EReal) :
    HasExtSymTruncMean P c L ↔
      Tendsto (fun M : ℝ ↦ ((symTruncIntegral P c M : ℝ) : EReal)) atTop (𝓝 L) :=
  Iff.rfl

/-- Characterization of `HasExtSymTruncMean` in terms of `Filter.Tendsto`. -/
@[simp, grind =]
theorem hasExtSymTruncMean_iff (P : Measure ℝ) (c : ℝ) (L : EReal) :
    HasExtSymTruncMean P c L ↔
      Tendsto (fun M : ℝ ↦ ((symTruncIntegral P c M : ℝ) : EReal)) atTop (𝓝 L) :=
  Iff.rfl

/-- Uniqueness of the extended-real symmetric truncated mean at a fixed center `c`. -/
theorem HasExtSymTruncMean.unique {P : Measure ℝ} {c : ℝ} {L₁ L₂ : EReal}
    (h₁ : HasExtSymTruncMean P c L₁) (h₂ : HasExtSymTruncMean P c L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A finite symmetric truncated mean `m` gives an extended-real symmetric truncated mean
`(m : EReal)`. -/
theorem HasSymTruncMean.hasExtSymTruncMean {P : Measure ℝ} {c m : ℝ}
    (h : HasSymTruncMean P c m) : HasExtSymTruncMean P c (m : EReal) :=
  EReal.tendsto_coe.mpr h

/-- If the extended-real symmetric truncated mean at `c` equals a finite value `(m : EReal)`,
then `HasSymTruncMean P c m` holds. -/
theorem HasExtSymTruncMean.hasSymTruncMean {P : Measure ℝ} {c m : ℝ}
    (h : HasExtSymTruncMean P c (m : EReal)) : HasSymTruncMean P c m :=
  EReal.tendsto_coe.mp h

/-- Equivalence between `HasExtSymTruncMean P c (m : EReal)` and `HasSymTruncMean P c m`. -/
theorem hasExtSymTruncMean_coe_iff (P : Measure ℝ) (c m : ℝ) :
    HasExtSymTruncMean P c (m : EReal) ↔ HasSymTruncMean P c m :=
  EReal.tendsto_coe

/-- By the Dominated Convergence Theorem, if `x ↦ x` is `P`-integrable then `L(c)` exists
and equals `∫ x, x ∂P` for every `c : ℝ`. -/
theorem Integrable.hasSymTruncMean {P : Measure ℝ} (hP : Integrable id P) (c : ℝ) :
    HasSymTruncMean P c (∫ x, x ∂P) := by
  have hrew : ∀ M : ℝ, symTruncIntegral P c M =
      ∫ x, (Icc (c - M) (c + M)).indicator (fun y : ℝ ↦ y) x ∂P := fun M ↦ by
    rw [symTruncIntegral_def, ← integral_indicator measurableSet_Icc]
  rw [hasSymTruncMean_iff, funext hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖x‖)
    (Eventually.of_forall fun M ↦ aestronglyMeasurable_id.indicator measurableSet_Icc)
    (Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦
      norm_indicator_le_norm_self (fun y : ℝ ↦ y) x)
    hP.norm (Eventually.of_forall fun x ↦ ?_)
  have hev : ∀ᶠ M : ℝ in atTop, (x : ℝ) = (Icc (c - M) (c + M)).indicator (fun y : ℝ ↦ y) x := by
    filter_upwards [eventually_ge_atTop |x - c|] with M hM
    have hx : x ∈ Icc (c - M) (c + M) := by
      rw [abs_le] at hM
      exact ⟨by linarith, by linarith⟩
    rw [indicator_of_mem hx]
  exact tendsto_const_nhds.congr' hev

end SymmetricMean

section CauchyExample

private lemma hasDerivAt_cauchyCenteredLog (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ ((γ : ℝ) / (2 * Real.pi)) * Real.log ((z - x₀) ^ 2 + (γ : ℝ) ^ 2))
      (cauchyPDFReal x₀ γ x * (x - x₀)) x := by
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hquad_pos : 0 < (x - x₀) ^ 2 + (γ : ℝ) ^ 2 := by positivity
  have hinner : HasDerivAt (fun z : ℝ ↦ (z - x₀) ^ 2 + (γ : ℝ) ^ 2) (2 * (x - x₀)) x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z - x₀) 1 x := (hasDerivAt_id' x).sub_const x₀
    simpa [pow_two] using (h1.pow 2).add_const ((γ : ℝ) ^ 2)
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log ((z - x₀) ^ 2 + (γ : ℝ) ^ 2))
      (2 * (x - x₀) / ((x - x₀) ^ 2 + (γ : ℝ) ^ 2)) x :=
    hinner.log hquad_pos.ne'
  have hmul := hlog.const_mul ((γ : ℝ) / (2 * Real.pi))
  have hval : ((γ : ℝ) / (2 * Real.pi)) * (2 * (x - x₀) / ((x - x₀) ^ 2 + (γ : ℝ) ^ 2)) =
      cauchyPDFReal x₀ γ x * (x - x₀) := by
    rw [cauchyPDFReal_def]
    field_simp [Real.pi_ne_zero]
  simpa only [hval] using hmul

private lemma integral_Icc_cauchyPDFReal_mul_sub (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0)
    {c M : ℝ} (hM : 0 ≤ M) :
    ∫ x in Icc (c - M) (c + M), cauchyPDFReal x₀ γ x * (x - x₀) =
      ((γ : ℝ) / (2 * Real.pi)) *
        Real.log (((c + M - x₀) ^ 2 + (γ : ℝ) ^ 2) / ((c - M - x₀) ^ 2 + (γ : ℝ) ^ 2)) := by
  have hle : c - M ≤ c + M := by linarith
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hcont : Continuous fun x : ℝ ↦ cauchyPDFReal x₀ γ x * (x - x₀) :=
    (TauCeti.Probability.contDiff_cauchyPDFReal x₀ γ (n := 0)).continuous.mul
      (continuous_id.sub continuous_const)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_cauchyCenteredLog x₀ hγ x) (hcont.intervalIntegrable _ _)]
  have hp1 : 0 < (c + M - x₀) ^ 2 + (γ : ℝ) ^ 2 := by positivity
  have hp2 : 0 < (c - M - x₀) ^ 2 + (γ : ℝ) ^ 2 := by positivity
  rw [← mul_sub, ← Real.log_div hp1.ne' hp2.ne']

private lemma tendsto_cauchy_ratio_one (x₀ : ℝ) (γ : ℝ≥0) (c : ℝ) :
    Tendsto (fun M : ℝ ↦ ((c + M - x₀) ^ 2 + (γ : ℝ) ^ 2) / ((c - M - x₀) ^ 2 + (γ : ℝ) ^ 2))
      atTop (𝓝 1) := by
  let a : ℝ := c - x₀
  have h1 : Tendsto (fun M : ℝ ↦ (1 + a / M) ^ 2 + ((γ : ℝ) / M) ^ 2) atTop (𝓝 1) := by
    have ha : Tendsto (fun M : ℝ ↦ a / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hg : Tendsto (fun M : ℝ ↦ (γ : ℝ) / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add ha).pow 2).add (hg.pow 2)
  have h2 : Tendsto (fun M : ℝ ↦ (-1 + a / M) ^ 2 + ((γ : ℝ) / M) ^ 2) atTop (𝓝 1) := by
    have ha : Tendsto (fun M : ℝ ↦ a / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hg : Tendsto (fun M : ℝ ↦ (γ : ℝ) / M) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((tendsto_const_nhds (x := (-1 : ℝ))).add ha).pow 2).add (hg.pow 2)
  have hdiv : Tendsto (fun M : ℝ ↦
      ((1 + a / M) ^ 2 + ((γ : ℝ) / M) ^ 2) / ((-1 + a / M) ^ 2 + ((γ : ℝ) / M) ^ 2))
      atTop (𝓝 1) := by
    have hdiv' := h1.div h2 one_ne_zero
    rw [div_one] at hdiv'
    exact hdiv'
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
  have hM0 : M ≠ 0 := hM.ne'
  dsimp [a]
  field_simp [hM0]
  ring

/-- **Cauchy distribution example (Section 3, lines 501–503)**: for every nondegenerate Cauchy
distribution `cauchyMeasure x₀ γ` (`γ ≠ 0`), the symmetric truncated mean `L(c)` exists and
equals the location parameter `x₀` for every choice of center `c : ℝ`. In particular, for the
standard Cauchy distribution (`x₀ = 0, γ = 1`), `L(c) = 0` for all `c : ℝ`. -/
theorem hasSymTruncMean_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) (c : ℝ) :
    HasSymTruncMean (ProbabilityTheory.cauchyMeasure x₀ γ) c x₀ := by
  have h_eq : ∀ᶠ M : ℝ in atTop, symTruncIntegral (cauchyMeasure x₀ γ) c M =
      ((γ : ℝ) / (2 * Real.pi)) *
        Real.log (((c + M - x₀) ^ 2 + (γ : ℝ) ^ 2) / ((c - M - x₀) ^ 2 + (γ : ℝ) ^ 2)) +
      x₀ * (∫ x in Icc (c - M) (c + M), cauchyPDFReal x₀ γ x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    rw [symTruncIntegral_def, ← integral_indicator measurableSet_Icc,
      TauCeti.Probability.integral_cauchyMeasure_eq x₀ hγ]
    have hfn : (fun x : ℝ ↦ cauchyPDFReal x₀ γ x • (Icc (c - M) (c + M)).indicator id x) =
        (Icc (c - M) (c + M)).indicator (fun x : ℝ ↦ cauchyPDFReal x₀ γ x * x) := by
      ext x
      by_cases hx : x ∈ Icc (c - M) (c + M) <;> simp [hx]
    have hfn_id : (fun x : ℝ ↦ cauchyPDFReal x₀ γ x • (Icc (c - M) (c + M)).indicator
        (fun y : ℝ ↦ y) x) =
        (Icc (c - M) (c + M)).indicator (fun x : ℝ ↦ cauchyPDFReal x₀ γ x * x) := hfn
    rw [hfn_id, integral_indicator measurableSet_Icc]
    have hint1 : IntegrableOn (fun x : ℝ ↦ cauchyPDFReal x₀ γ x * (x - x₀)) (Icc (c - M) (c + M)) :=
      ((TauCeti.Probability.contDiff_cauchyPDFReal x₀ γ (n := 0)).continuous.mul
        (continuous_id.sub continuous_const)).integrableOn_Icc
    have hint2 : IntegrableOn (fun x : ℝ ↦ x₀ * cauchyPDFReal x₀ γ x) (Icc (c - M) (c + M)) :=
      ((integrable_cauchyPDFReal x₀).const_mul x₀).integrableOn
    have hsplit : ∫ x in Icc (c - M) (c + M), cauchyPDFReal x₀ γ x * x =
        (∫ x in Icc (c - M) (c + M), cauchyPDFReal x₀ γ x * (x - x₀)) +
        (∫ x in Icc (c - M) (c + M), x₀ * cauchyPDFReal x₀ γ x) := by
      rw [← integral_add hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      ring
    rw [hsplit, integral_Icc_cauchyPDFReal_mul_sub x₀ hγ hM, integral_const_mul]
  have h1 : Tendsto (fun M : ℝ ↦ ((γ : ℝ) / (2 * Real.pi)) *
      Real.log (((c + M - x₀) ^ 2 + (γ : ℝ) ^ 2) / ((c - M - x₀) ^ 2 + (γ : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun M : ℝ ↦
        Real.log (((c + M - x₀) ^ 2 + (γ : ℝ) ^ 2) / ((c - M - x₀) ^ 2 + (γ : ℝ) ^ 2)))
        atTop (𝓝 0) := by
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp
        (tendsto_cauchy_ratio_one x₀ γ c)
      rw [Real.log_one] at hcomp
      exact hcomp
    simpa using hlog.const_mul ((γ : ℝ) / (2 * Real.pi))
  have h2 : Tendsto (fun M : ℝ ↦ x₀ * (∫ x in Icc (c - M) (c + M), cauchyPDFReal x₀ γ x))
      atTop (𝓝 x₀) := by
    have hpdf_nonneg : ∀ y : ℝ, 0 ≤ cauchyPDFReal x₀ γ y := by
      intro y
      have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
      rw [cauchyPDFReal_def]
      positivity
    have h_int_one : ∫ x : ℝ, cauchyPDFReal x₀ γ x = 1 := by
      have hprob : (cauchyMeasure x₀ γ) Set.univ = 1 := measure_univ
      rw [cauchyMeasure_of_scale_ne_zero x₀ hγ,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        funext (cauchyPDF_def x₀ γ)] at hprob
      have hpos : 0 ≤ᵐ[volume] cauchyPDFReal x₀ γ := ae_of_all _ hpdf_nonneg
      rw [integral_eq_lintegral_of_nonneg_ae hpos
        (measurable_cauchyPDFReal x₀ γ).aestronglyMeasurable, hprob]
      simp
    have h_dom : Tendsto (fun M : ℝ ↦ ∫ x in Icc (c - M) (c + M), cauchyPDFReal x₀ γ x)
        atTop (𝓝 (∫ x : ℝ, cauchyPDFReal x₀ γ x)) := by
      simp_rw [← integral_indicator measurableSet_Icc]
      refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ cauchyPDFReal x₀ γ x)
        (Eventually.of_forall fun M ↦
          (measurable_cauchyPDFReal x₀ γ).aestronglyMeasurable.indicator measurableSet_Icc)
        (Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun y _ ↦ hpdf_nonneg y) x)]
          exact indicator_le_self' (fun y _ ↦ hpdf_nonneg y) x)
        (integrable_cauchyPDFReal x₀)
        (Eventually.of_forall fun x ↦ ?_)
      have hev : ∀ᶠ M : ℝ in atTop, cauchyPDFReal x₀ γ x =
          (Icc (c - M) (c + M)).indicator (cauchyPDFReal x₀ γ) x := by
        filter_upwards [eventually_ge_atTop |x - c|] with M hM
        have hx : x ∈ Icc (c - M) (c + M) := by
          rw [abs_le] at hM
          exact ⟨by linarith, by linarith⟩
        rw [indicator_of_mem hx]
      exact tendsto_const_nhds.congr' hev
    rw [h_int_one] at h_dom
    simpa using h_dom.const_mul x₀
  have hsum : Tendsto (fun M : ℝ ↦
      ((γ : ℝ) / (2 * Real.pi)) *
        Real.log (((c + M - x₀) ^ 2 + (γ : ℝ) ^ 2) / ((c - M - x₀) ^ 2 + (γ : ℝ) ^ 2)) +
      x₀ * (∫ x in Icc (c - M) (c + M), cauchyPDFReal x₀ γ x)) atTop (𝓝 x₀) := by
    simpa using h1.add h2
  rw [hasSymTruncMean_iff]
  refine hsum.congr' ?_
  filter_upwards [h_eq] with M hM
  exact hM.symm

end CauchyExample

section AsymmetricMeans

/-- Asymmetric truncated mean L-1 (Section 3, line 508):
`lim_{M → ∞} ∫ x in Set.Icc (a - M) (b + M), x ∂P = m`. -/
@[expose] def HasAsymTruncMeanOne (P : Measure ℝ) (a b m : ℝ) : Prop :=
  Tendsto (fun M : ℝ ↦ ∫ x in Icc (a - M) (b + M), x ∂P) atTop (𝓝 m)

/-- Unfolding lemma for `HasAsymTruncMeanOne`. -/
theorem hasAsymTruncMeanOne_def (P : Measure ℝ) (a b m : ℝ) :
    HasAsymTruncMeanOne P a b m ↔
      Tendsto (fun M : ℝ ↦ ∫ x in Icc (a - M) (b + M), x ∂P) atTop (𝓝 m) :=
  Iff.rfl

/-- Characterization of `HasAsymTruncMeanOne` in terms of `Filter.Tendsto`. -/
@[simp, grind =]
theorem hasAsymTruncMeanOne_iff (P : Measure ℝ) (a b m : ℝ) :
    HasAsymTruncMeanOne P a b m ↔
      Tendsto (fun M : ℝ ↦ ∫ x in Icc (a - M) (b + M), x ∂P) atTop (𝓝 m) :=
  Iff.rfl

/-- L-1 coincides with the symmetric truncated mean centered at the midpoint `(a + b) / 2`
(Section 3, lines 517–522). -/
theorem hasAsymTruncMeanOne_iff_hasSymTruncMean_midpoint (P : Measure ℝ) (a b m : ℝ) :
    HasAsymTruncMeanOne P a b m ↔ HasSymTruncMean P ((a + b) / 2) m := by
  have h_eq : ∀ M : ℝ, (∫ x in Icc (a - M) (b + M), x ∂P) =
      symTruncIntegral P ((a + b) / 2) (M + (b - a) / 2) := by
    intro M
    rw [symTruncIntegral_def]
    have h1 : a - M = (a + b) / 2 - (M + (b - a) / 2) := by ring
    have h2 : b + M = (a + b) / 2 + (M + (b - a) / 2) := by ring
    rw [h1, h2]
  rw [hasAsymTruncMeanOne_iff, hasSymTruncMean_iff]
  simp_rw [h_eq]
  constructor
  · intro h
    have hshift : Tendsto (fun M : ℝ ↦ M - (b - a) / 2) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-((b - a) / 2)) tendsto_id
    refine (h.comp hshift).congr fun M ↦ ?_
    dsimp [Function.comp_def]
    congr 1
    ring
  · intro h
    have hshift : Tendsto (fun M : ℝ ↦ M + (b - a) / 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop ((b - a) / 2) tendsto_id
    exact h.comp hshift

/-- Asymmetric truncated mean L-2 (Section 3, line 511):
`lim_{min {M, K} → ∞} ∫ x in Set.Icc (a - M) (b + K), x ∂P = m`. -/
@[expose] def HasAsymTruncMeanTwo (P : Measure ℝ) (a b m : ℝ) : Prop :=
  Tendsto (fun p : ℝ × ℝ ↦ ∫ x in Icc (a - p.1) (b + p.2), x ∂P) (atTop ×ˢ atTop) (𝓝 m)

/-- Unfolding lemma for `HasAsymTruncMeanTwo`. -/
theorem hasAsymTruncMeanTwo_def (P : Measure ℝ) (a b m : ℝ) :
    HasAsymTruncMeanTwo P a b m ↔
      Tendsto (fun p : ℝ × ℝ ↦ ∫ x in Icc (a - p.1) (b + p.2), x ∂P) (atTop ×ˢ atTop) (𝓝 m) :=
  Iff.rfl

/-- Characterization of `HasAsymTruncMeanTwo` in terms of `Filter.Tendsto`. -/
@[simp, grind =]
theorem hasAsymTruncMeanTwo_iff (P : Measure ℝ) (a b m : ℝ) :
    HasAsymTruncMeanTwo P a b m ↔
      Tendsto (fun p : ℝ × ℝ ↦ ∫ x in Icc (a - p.1) (b + p.2), x ∂P) (atTop ×ˢ atTop) (𝓝 m) :=
  Iff.rfl

private theorem integrable_hasAsymTruncMeanTwo {P : Measure ℝ} (hP : Integrable id P)
    (a b : ℝ) : HasAsymTruncMeanTwo P a b (∫ x, x ∂P) := by
  have hrew : ∀ p : ℝ × ℝ, (∫ x in Icc (a - p.1) (b + p.2), x ∂P) =
      ∫ x, (Icc (a - p.1) (b + p.2)).indicator (fun y : ℝ ↦ y) x ∂P := fun p ↦ by
    rw [← integral_indicator measurableSet_Icc]
  rw [hasAsymTruncMeanTwo_iff]
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖x‖)
    (Eventually.of_forall fun p ↦ aestronglyMeasurable_id.indicator measurableSet_Icc)
    (Eventually.of_forall fun p ↦ Eventually.of_forall fun x ↦
      norm_indicator_le_norm_self (fun y : ℝ ↦ y) x)
    hP.norm (Eventually.of_forall fun x ↦ ?_)
  have hev : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop,
      (x : ℝ) = (Icc (a - p.1) (b + p.2)).indicator (fun y : ℝ ↦ y) x := by
    filter_upwards [(eventually_ge_atTop (a - x)).prod_mk (eventually_ge_atTop (x - b))] with p hp
    have hx : x ∈ Icc (a - p.1) (b + p.2) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    rw [indicator_of_mem hx]
  exact tendsto_const_nhds.congr' hev

private lemma integrableOn_Ioi_of_hasAsymTruncMeanTwo {P : Measure ℝ} [IsProbabilityMeasure P]
    {a b m : ℝ} (hab : a ≤ b) (h : HasAsymTruncMeanTwo P a b m) :
    IntegrableOn id (Ioi b) P := by
  rw [hasAsymTruncMeanTwo_iff, Metric.tendsto_nhds] at h
  have hball := h (1 / 2) (by norm_num)
  rw [Filter.eventually_prod_iff] at hball
  obtain ⟨p, hp, q, hq, hpq⟩ := hball
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hp
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hq
  let M₁ : ℝ := max M₀ 0
  let K₁ : ℝ := max K₀ (max 0 (-b))
  have hM₁_ge : M₀ ≤ M₁ := le_max_left _ _
  have hM₁_nonneg : 0 ≤ M₁ := le_max_right _ _
  have hK₁_ge : K₀ ≤ K₁ := le_max_left _ _
  have hK₁_nonneg : 0 ≤ K₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbK₁_nonneg : 0 ≤ b + K₁ := by
    have : -b ≤ K₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  let C : ℝ := m + 1 / 2 - ∫ x in Icc (a - M₁) (b + K₁), x ∂P
  have hbound_Ioc : ∀ K : ℝ, K₁ ≤ K → ∫ x in Ioc (b + K₁) (b + K), x ∂P ≤ C := by
    intro K hK
    have hdist : dist (∫ x in Icc (a - M₁) (b + K), x ∂P) m < 1 / 2 :=
      hpq (hM₀ M₁ hM₁_ge) (hK₀ K (le_trans hK₁_ge hK))
    have hle_m : ∫ x in Icc (a - M₁) (b + K), x ∂P ≤ m + 1 / 2 := by
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [hdist.2]
    have hunion : Icc (a - M₁) (b + K) = Icc (a - M₁) (b + K₁) ∪ Ioc (b + K₁) (b + K) :=
      (Icc_union_Ioc_eq_Icc (by linarith) (by linarith)).symm
    have hsplit : ∫ x in Icc (a - M₁) (b + K), x ∂P =
        (∫ x in Icc (a - M₁) (b + K₁), x ∂P) + (∫ x in Ioc (b + K₁) (b + K), x ∂P) := by
      rw [hunion]
      exact setIntegral_union (disjoint_Icc_Ioc _ _ _) measurableSet_Ioc
        (integrableOn_id_Icc P _ _) (integrableOn_id_Ioc P _ _)
    dsimp [C]
    linarith
  have hC_nonneg : 0 ≤ C := by
    have h0 := hbound_Ioc K₁ le_rfl
    simpa using h0
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioc (b + K₁) (b + K₁ + n)).indicator (fun x ↦ ENNReal.ofReal x)
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ENNReal.measurable_ofReal.indicator measurableSet_Ioc
  have hf_mono : Monotone f := by
    intro m n hmn x
    dsimp [f]
    refine indicator_le_indicator_of_subset (Ioc_subset_Ioc_right ?_) (fun _ ↦ bot_le) x
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hf_lintegral : ∀ n : ℕ, ∫⁻ x, f n x ∂P ≤ ENNReal.ofReal C := by
    intro n
    dsimp [f]
    rw [lintegral_indicator measurableSet_Ioc]
    have hint_fn : IntegrableOn (fun x : ℝ ↦ x) (Ioc (b + K₁) (b + K₁ + n)) P :=
      integrableOn_id_Ioc P _ _
    have hae_nonneg : ∀ᵐ x ∂P.restrict (Ioc (b + K₁) (b + K₁ + n)), 0 ≤ x := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      have : b + K₁ < x := hx.1
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_fn hae_nonneg, add_assoc]
    exact ENNReal.ofReal_le_ofReal
      (hbound_Ioc (K₁ + n) (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  have hsup_eq : (⨆ n : ℕ, f n) = (Ioi (b + K₁)).indicator (fun x ↦ ENNReal.ofReal x) := by
    ext x
    simp only [iSup_apply, f]
    by_cases hx : x ∈ Ioi (b + K₁)
    · obtain ⟨n, hn⟩ := exists_nat_ge (x - (b + K₁))
      have hxn : x ∈ Ioc (b + K₁) (b + K₁ + n) := ⟨hx, by linarith⟩
      have hle : ENNReal.ofReal x ≤ ⨆ k : ℕ,
          (Ioc (b + K₁) (b + K₁ + k)).indicator (fun y ↦ ENNReal.ofReal y) x := by
        refine le_iSup_of_le n ?_
        simp [hxn]
      have hge : (⨆ k : ℕ,
          (Ioc (b + K₁) (b + K₁ + k)).indicator (fun y ↦ ENNReal.ofReal y) x) ≤
          ENNReal.ofReal x := by
        refine iSup_le fun k ↦ ?_
        by_cases hxk : x ∈ Ioc (b + K₁) (b + K₁ + k) <;> simp [hxk]
      rw [indicator_of_mem hx]
      exact le_antisymm hge hle
    · rw [indicator_of_notMem hx]
      have hzero : ∀ k : ℕ,
          (Ioc (b + K₁) (b + K₁ + k)).indicator (fun y ↦ ENNReal.ofReal y) x = 0 := fun k ↦
        indicator_of_notMem (fun (hxk : x ∈ Ioc (b + K₁) (b + K₁ + k)) ↦ hx hxk.1) _
      simp [hzero]
  have h_fin : HasFiniteIntegral id (P.restrict (Ioi (b + K₁))) := by
    rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_Ioi]
    have h_eq_fn : (Ioi (b + K₁)).indicator (fun x : ℝ ↦ ‖(id x : ℝ)‖ₑ) =
        (Ioi (b + K₁)).indicator (fun x : ℝ ↦ ENNReal.ofReal x) := by
      ext x
      by_cases hx : x ∈ Ioi (b + K₁)
      · have hxpos : 0 ≤ x := by
          have : b + K₁ < x := hx
          linarith
        simp [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hxpos]
      · simp [hx]
    rw [h_eq_fn, ← hsup_eq]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hf_meas hf_mono]
    exact lt_of_le_of_lt (iSup_le hf_lintegral) ENNReal.ofReal_lt_top
  have hint_tail : IntegrableOn id (Ioi (b + K₁)) P :=
    ⟨aestronglyMeasurable_id, h_fin⟩
  have hunion_tail : Ioi b = Ioc b (b + K₁) ∪ Ioi (b + K₁) :=
    (Ioc_union_Ioi_eq_Ioi (by linarith)).symm
  rw [hunion_tail]
  exact (integrableOn_id_Ioc P b (b + K₁)).union hint_tail

private lemma integrableOn_Iio_of_hasAsymTruncMeanTwo {P : Measure ℝ} [IsProbabilityMeasure P]
    {a b m : ℝ} (hab : a ≤ b) (h : HasAsymTruncMeanTwo P a b m) :
    IntegrableOn id (Iio a) P := by
  rw [hasAsymTruncMeanTwo_iff, Metric.tendsto_nhds] at h
  have hball := h (1 / 2) (by norm_num)
  rw [Filter.eventually_prod_iff] at hball
  obtain ⟨p, hp, q, hq, hpq⟩ := hball
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hp
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hq
  let M₁ : ℝ := max M₀ (max 0 a)
  let K₁ : ℝ := max K₀ 0
  have hM₁_ge : M₀ ≤ M₁ := le_max_left _ _
  have hM₁_nonneg : 0 ≤ M₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have haM₁_nonpos : a - M₁ ≤ 0 := by
    have : a ≤ M₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hK₁_ge : K₀ ≤ K₁ := le_max_left _ _
  have hK₁_nonneg : 0 ≤ K₁ := le_max_right _ _
  let C : ℝ := (∫ x in Icc (a - M₁) (b + K₁), x ∂P) - (m - 1 / 2)
  have hbound_Ico : ∀ M : ℝ, M₁ ≤ M → -(∫ x in Ico (a - M) (a - M₁), x ∂P) ≤ C := by
    intro M hM
    have hdist : dist (∫ x in Icc (a - M) (b + K₁), x ∂P) m < 1 / 2 :=
      hpq (hM₀ M (le_trans hM₁_ge hM)) (hK₀ K₁ hK₁_ge)
    have hge_m : m - 1 / 2 ≤ ∫ x in Icc (a - M) (b + K₁), x ∂P := by
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [hdist.1]
    have hunion : Icc (a - M) (b + K₁) = Ico (a - M) (a - M₁) ∪ Icc (a - M₁) (b + K₁) :=
      (Ico_union_Icc_eq_Icc (by linarith) (by linarith)).symm
    have hsplit : ∫ x in Icc (a - M) (b + K₁), x ∂P =
        (∫ x in Ico (a - M) (a - M₁), x ∂P) + (∫ x in Icc (a - M₁) (b + K₁), x ∂P) := by
      rw [hunion]
      exact setIntegral_union (disjoint_Ico_Icc _ _ _) measurableSet_Icc
        (integrableOn_id_Ico P _ _) (integrableOn_id_Icc P _ _)
    dsimp [C]
    linarith
  have hC_nonneg : 0 ≤ C := by
    have h0 := hbound_Ico M₁ le_rfl
    simpa using h0
  let f : ℕ → ℝ → ℝ≥0∞ := fun n ↦
    (Ico (a - M₁ - n) (a - M₁)).indicator (fun x ↦ ENNReal.ofReal (-x))
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    (ENNReal.measurable_ofReal.comp measurable_neg).indicator measurableSet_Ico
  have hf_mono : Monotone f := by
    intro m n hmn x
    dsimp [f]
    refine indicator_le_indicator_of_subset (Ico_subset_Ico_left ?_) (fun _ ↦ bot_le) x
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  have hf_lintegral : ∀ n : ℕ, ∫⁻ x, f n x ∂P ≤ ENNReal.ofReal C := by
    intro n
    dsimp [f]
    rw [lintegral_indicator measurableSet_Ico]
    have hint_fn : IntegrableOn (fun x : ℝ ↦ -x) (Ico (a - M₁ - n) (a - M₁)) P :=
      (integrableOn_id_Ico P _ _).neg
    have hae_nonneg : ∀ᵐ x ∂P.restrict (Ico (a - M₁ - n) (a - M₁)), 0 ≤ -x := by
      refine ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ ?_
      have : x < a - M₁ := hx.2
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hint_fn hae_nonneg, integral_neg, sub_sub]
    exact ENNReal.ofReal_le_ofReal
      (hbound_Ico (M₁ + n) (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  have hsup_eq : (⨆ n : ℕ, f n) = (Iio (a - M₁)).indicator (fun x ↦ ENNReal.ofReal (-x)) := by
    ext x
    simp only [iSup_apply, f]
    by_cases hx : x ∈ Iio (a - M₁)
    · obtain ⟨n, hn⟩ := exists_nat_ge ((a - M₁) - x)
      have hxn : x ∈ Ico (a - M₁ - n) (a - M₁) := ⟨by linarith, hx⟩
      have hle : ENNReal.ofReal (-x) ≤ ⨆ k : ℕ,
          (Ico (a - M₁ - k) (a - M₁)).indicator (fun y ↦ ENNReal.ofReal (-y)) x := by
        refine le_iSup_of_le n ?_
        simp [hxn]
      have hge : (⨆ k : ℕ,
          (Ico (a - M₁ - k) (a - M₁)).indicator (fun y ↦ ENNReal.ofReal (-y)) x) ≤
          ENNReal.ofReal (-x) := by
        refine iSup_le fun k ↦ ?_
        by_cases hxk : x ∈ Ico (a - M₁ - k) (a - M₁) <;> simp [hxk]
      rw [indicator_of_mem hx]
      exact le_antisymm hge hle
    · rw [indicator_of_notMem hx]
      have hzero : ∀ k : ℕ,
          (Ico (a - M₁ - k) (a - M₁)).indicator (fun y ↦ ENNReal.ofReal (-y)) x = 0 := fun k ↦
        indicator_of_notMem (fun (hxk : x ∈ Ico (a - M₁ - k) (a - M₁)) ↦ hx hxk.2) _
      simp [hzero]
  have h_fin : HasFiniteIntegral id (P.restrict (Iio (a - M₁))) := by
    rw [HasFiniteIntegral, ← lintegral_indicator measurableSet_Iio]
    have h_eq_fn : (Iio (a - M₁)).indicator (fun x : ℝ ↦ ‖(id x : ℝ)‖ₑ) =
        (Iio (a - M₁)).indicator (fun x : ℝ ↦ ENNReal.ofReal (-x)) := by
      ext x
      by_cases hx : x ∈ Iio (a - M₁)
      · have hxneg : x ≤ 0 := by
          have : x < a - M₁ := hx
          linarith
        simp [hx, Real.eNorm_eq_ofReal_abs, abs_of_nonpos hxneg]
      · simp [hx]
    rw [h_eq_fn, ← hsup_eq]
    simp_rw [iSup_apply]
    rw [lintegral_iSup hf_meas hf_mono]
    exact lt_of_le_of_lt (iSup_le hf_lintegral) ENNReal.ofReal_lt_top
  have hint_tail : IntegrableOn id (Iio (a - M₁)) P :=
    ⟨aestronglyMeasurable_id, h_fin⟩
  have hunion_tail : Iio a = Iio (a - M₁) ∪ Ico (a - M₁) a :=
    (Iio_union_Ico_eq_Iio (by linarith)).symm
  rw [hunion_tail]
  exact hint_tail.union (integrableOn_id_Ico P (a - M₁) a)

/-- **Proposition 3.1 (lines 526–535)**: for `a ≤ b` and a probability measure `P` on `ℝ`, the
two-parameter asymmetric truncated mean L-2 exists if and only if `x ↦ x` is `P`-integrable. -/
theorem hasAsymTruncMeanTwo_iff_integrable (P : Measure ℝ) [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a ≤ b) :
    (∃ m : ℝ, HasAsymTruncMeanTwo P a b m) ↔ Integrable id P := by
  constructor
  · rintro ⟨m, hm⟩
    have h1 : IntegrableOn id (Iio a) P := integrableOn_Iio_of_hasAsymTruncMeanTwo hab hm
    have h2 : IntegrableOn id (Icc a b) P := integrableOn_id_Icc P a b
    have h3 : IntegrableOn id (Ioi b) P := integrableOn_Ioi_of_hasAsymTruncMeanTwo hab hm
    have huniv : (univ : Set ℝ) = (Iio a ∪ Icc a b) ∪ Ioi b := by
      ext x
      simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      by_cases hxa : x < a
      · exact Or.inl (Or.inl hxa)
      · by_cases hxb : x ≤ b
        · exact Or.inl (Or.inr ⟨not_lt.mp hxa, hxb⟩)
        · exact Or.inr (not_le.mp hxb)
    rw [← integrableOn_univ, huniv]
    exact (h1.union h2).union h3
  · intro hInt
    exact ⟨∫ x, x ∂P, integrable_hasAsymTruncMeanTwo hInt a b⟩

/-- **Proposition 3.1, value identification (line 563)**: whenever L-2 exists with limit `m`
(for `a ≤ b`), `m` coincides with the ordinary expectation `∫ x, x ∂P`. -/
theorem hasAsymTruncMeanTwo_eq_integral (P : Measure ℝ) [IsProbabilityMeasure P]
    {a b m : ℝ} (hab : a ≤ b) (h : HasAsymTruncMeanTwo P a b m) :
    m = ∫ x, x ∂P := by
  have hInt : Integrable id P := (hasAsymTruncMeanTwo_iff_integrable P hab).mp ⟨m, h⟩
  exact tendsto_nhds_unique h (integrable_hasAsymTruncMeanTwo hInt a b)

end AsymmetricMeans

section LemmaThreeTwo

/-- **Lemma 3.2(i) (prose "Lemma 3.1(i)", lines 574–579)**: if `c₁ < c₂` and `L(c₁)` exists in
`[-∞, ∞]`, then `L(c₁) ≤ liminf_{M → ∞} symTruncIntegral P c₂ M`. -/
theorem liminf_symTruncIntegral_ge_of_hasExtSymTruncMean {P : Measure ℝ}
    [IsProbabilityMeasure P] {c₁ c₂ : ℝ} (hc : c₁ < c₂) {L : EReal}
    (h1 : HasExtSymTruncMean P c₁ L) :
    L ≤ Filter.liminf (fun M : ℝ ↦ ((symTruncIntegral P c₂ M : ℝ) : EReal)) atTop := by
  have hev : (fun M : ℝ ↦ ((symTruncIntegral P c₁ M : ℝ) : EReal)) ≤ᶠ[atTop]
      (fun M : ℝ ↦ ((symTruncIntegral P c₂ M : ℝ) : EReal)) := by
    filter_upwards [eventually_ge_atTop (max (-c₁) c₂)] with M hM
    exact EReal.coe_le_coe_iff.mpr (symTruncIntegral_mono_center hc.le hM)
  rw [← h1.liminf_eq]
  exact Filter.liminf_le_liminf hev

/-- **Lemma 3.2(ii) (prose "Lemma 3.1(ii)", lines 582–587)**: if `c₁ < c₂` and `L(c₂)` exists in
`[-∞, ∞]`, then `limsup_{M → ∞} symTruncIntegral P c₁ M ≤ L(c₂)`. -/
theorem limsup_symTruncIntegral_le_of_hasExtSymTruncMean {P : Measure ℝ}
    [IsProbabilityMeasure P] {c₁ c₂ : ℝ} (hc : c₁ < c₂) {L : EReal}
    (h2 : HasExtSymTruncMean P c₂ L) :
    Filter.limsup (fun M : ℝ ↦ ((symTruncIntegral P c₁ M : ℝ) : EReal)) atTop ≤ L := by
  have hev : (fun M : ℝ ↦ ((symTruncIntegral P c₁ M : ℝ) : EReal)) ≤ᶠ[atTop]
      (fun M : ℝ ↦ ((symTruncIntegral P c₂ M : ℝ) : EReal)) := by
    filter_upwards [eventually_ge_atTop (max (-c₁) c₂)] with M hM
    exact EReal.coe_le_coe_iff.mpr (symTruncIntegral_mono_center hc.le hM)
  rw [← h2.limsup_eq]
  exact Filter.limsup_le_limsup hev

private lemma not_bddAbove_harmonic_shifted {K A δ : ℝ} (hK : 0 < K) (hA : 0 < A) (hδ : 0 < δ) :
    ¬ BddAbove (Set.range fun N : ℕ ↦ ∑ j ∈ Finset.range N, K / (A + (j : ℝ) * δ)) := by
  intro hbdd
  obtain ⟨B, hB⟩ := hbdd
  have hnonneg : ∀ j : ℕ, 0 ≤ K / (A + (j : ℝ) * δ) := fun j ↦ by positivity
  have hsum : Summable (fun j : ℕ ↦ K / (A + (j : ℝ) * δ)) :=
    summable_of_sum_range_le hnonneg fun N ↦ hB ⟨N, rfl⟩
  have hcomp : Summable (fun j : ℕ ↦ (K / (A + δ)) * (1 / ((j : ℝ) + 1))) := by
    refine hsum.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    have hden1 : 0 < (A + δ) * ((j : ℝ) + 1) := by positivity
    have hden2 : 0 < A + (j : ℝ) * δ := by positivity
    have hden_le : A + (j : ℝ) * δ ≤ (A + δ) * ((j : ℝ) + 1) := by
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      nlinarith
    calc
      (K / (A + δ)) * (1 / ((j : ℝ) + 1)) = K / ((A + δ) * ((j : ℝ) + 1)) := by
        rw [div_mul_div_comm, mul_one]
      _ ≤ K / (A + (j : ℝ) * δ) := div_le_div_of_nonneg_left hK.le hden2 hden_le
  have hharm_shift : Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) := by
    have hpos : K / (A + δ) ≠ 0 := by positivity
    refine (hcomp.mul_left ((K / (A + δ))⁻¹)).congr fun j ↦ ?_
    field_simp [hpos]
  have hharm : Summable (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.cast_add, Nat.cast_one] using hharm_shift
  exact Real.not_summable_one_div_natCast hharm

/-- **Lemma 3.2(iii) (prose "Lemma 3.1(iii)", lines 591–642)**: if `c₁ < c₂` and both `L(c₁)` and
`L(c₂)` exist in `[-∞, ∞]`, then `L(c₁) = L(c₂)`. -/
theorem eq_of_hasExtSymTruncMean_of_lt {P : Measure ℝ} [IsProbabilityMeasure P]
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) {L₁ L₂ : EReal}
    (h1 : HasExtSymTruncMean P c₁ L₁) (h2 : HasExtSymTruncMean P c₂ L₂) :
    L₁ = L₂ := by
  have hle : L₁ ≤ L₂ := by
    have h := liminf_symTruncIntegral_ge_of_hasExtSymTruncMean hc h1
    rwa [h2.liminf_eq] at h
  by_contra hne
  have hlt : L₁ < L₂ := lt_of_le_of_ne hle hne
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  obtain ⟨v, hv1, hv2⟩ := exists_between hu2
  have hu_bot : ⊥ < u := lt_of_le_of_lt bot_le hu1
  have hv_bot : ⊥ < v := lt_trans hu_bot hv1
  have hv_top : v < ⊤ := lt_of_lt_of_le hv2 le_top
  have hu_top : u < ⊤ := lt_trans hv1 hv_top
  let a : ℝ := u.toReal
  let b : ℝ := v.toReal
  have ha_coe : (a : EReal) = u := EReal.coe_toReal hu_top.ne hu_bot.ne'
  have hb_coe : (b : EReal) = v := EReal.coe_toReal hv_top.ne hv_bot.ne'
  have hab : a < b := by
    rw [← EReal.coe_lt_coe_iff, ha_coe, hb_coe]
    exact hv1
  let K : ℝ := b - a
  have hK : 0 < K := sub_pos.mpr hab
  have hev1 : ∀ᶠ M : ℝ in atTop, symTruncIntegral P c₁ M < a := by
    have h := h1.eventually (Iio_mem_nhds (ha_coe ▸ hu1))
    filter_upwards [h] with M hM
    exact EReal.coe_lt_coe_iff.mp hM
  have hev2 : ∀ᶠ M : ℝ in atTop, b < symTruncIntegral P c₂ M := by
    have h := h2.eventually (Ioi_mem_nhds (hb_coe ▸ hv2))
    filter_upwards [h] with M hM
    exact EReal.coe_lt_coe_iff.mp hM
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev1.and hev2)
  let M₁ : ℝ := max M₀ (max 1 (max (-c₁) c₂))
  have hM₁_ge_M₀ : M₀ ≤ M₁ := le_max_left _ _
  have hM₁_ge_one : 1 ≤ M₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₁_ge_c : max (-c₁) c₂ ≤ M₁ := le_trans (le_max_right _ _) (le_max_right _ _)
  let d : ℝ := max |c₁| |c₂|
  have hd_nonneg : 0 ≤ d := le_trans (abs_nonneg c₁) (le_max_left _ _)
  have hc₁_le_d : |c₁| ≤ d := le_max_left _ _
  have hc₂_le_d : |c₂| ≤ d := le_max_right _ _
  let A : ℝ → Set ℝ := fun M ↦ Ioc (c₁ + M) (c₂ + M) ∪ Ico (c₁ - M) (c₂ - M)
  have hprob_bound : ∀ M : ℝ, M₁ ≤ M → K / (M + d) ≤ P.real (A M) := by
    intro M hM
    obtain ⟨h1M, h2M⟩ := hM₀ M (le_trans hM₁_ge_M₀ hM)
    have hK_lt : K < symTruncIntegral P c₂ M - symTruncIntegral P c₁ M := by
      dsimp [K]
      linarith
    have hMc : max (-c₁) c₂ ≤ M := le_trans hM₁_ge_c hM
    have hM1 : -c₁ ≤ M := le_trans (le_max_left _ _) hMc
    have hM2 : c₂ ≤ M := le_trans (le_max_right _ _) hMc
    have hoverlap : c₂ - M ≤ c₁ + M := by linarith
    have hsplit := symTruncIntegral_eq_add_sub (P := P) hc.le hoverlap
    have h_pos_bound : ∫ x in Ioc (c₁ + M) (c₂ + M), x ∂P ≤
        (M + d) * P.real (Ioc (c₁ + M) (c₂ + M)) := by
      have hle_const : ∀ x ∈ Ioc (c₁ + M) (c₂ + M), x ≤ M + d := by
        intro x hx
        have hc₂d : c₂ ≤ d := le_trans (le_abs_self c₂) hc₂_le_d
        linarith [hx.2]
      calc
        ∫ x in Ioc (c₁ + M) (c₂ + M), x ∂P ≤ ∫ _ in Ioc (c₁ + M) (c₂ + M), (M + d) ∂P :=
          setIntegral_mono_on (integrableOn_id_Ioc P _ _) (integrableOn_const (by simp))
            measurableSet_Ioc hle_const
        _ = P.real (Ioc (c₁ + M) (c₂ + M)) * (M + d) := by
          rw [setIntegral_const, smul_eq_mul]
        _ = (M + d) * P.real (Ioc (c₁ + M) (c₂ + M)) := mul_comm _ _
    have h_neg_bound : -(∫ x in Ico (c₁ - M) (c₂ - M), x ∂P) ≤
        (M + d) * P.real (Ico (c₁ - M) (c₂ - M)) := by
      rw [← integral_neg]
      have hle_const : ∀ x ∈ Ico (c₁ - M) (c₂ - M), -x ≤ M + d := by
        intro x hx
        have hnc₁d : -c₁ ≤ d := le_trans (neg_le_abs c₁) hc₁_le_d
        linarith [hx.1]
      calc
        ∫ x in Ico (c₁ - M) (c₂ - M), (-x) ∂P ≤ ∫ _ in Ico (c₁ - M) (c₂ - M), (M + d) ∂P :=
          setIntegral_mono_on (integrableOn_id_Ico P _ _).neg (integrableOn_const (by simp))
            measurableSet_Ico hle_const
        _ = P.real (Ico (c₁ - M) (c₂ - M)) * (M + d) := by
          rw [setIntegral_const, smul_eq_mul]
        _ = (M + d) * P.real (Ico (c₁ - M) (c₂ - M)) := mul_comm _ _
    have hdisj : Disjoint (Ioc (c₁ + M) (c₂ + M)) (Ico (c₁ - M) (c₂ - M)) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have : 0 < x := by linarith [hx1.1]
      have : x < 0 := by linarith [hx2.2]
      linarith
    have hunion_real : P.real (A M) =
        P.real (Ioc (c₁ + M) (c₂ + M)) + P.real (Ico (c₁ - M) (c₂ - M)) :=
      measureReal_union hdisj measurableSet_Ico
    have hMd_pos : 0 < M + d := by linarith
    have hmul : K ≤ (M + d) * P.real (A M) := by
      rw [hunion_real]
      linarith
    exact (div_le_iff₀' hMd_pos).mpr hmul
  let δ : ℝ := c₂ - c₁
  have hδ : 0 < δ := sub_pos.mpr hc
  let Mseq : ℕ → ℝ := fun j ↦ M₁ + (j : ℝ) * δ
  have hMseq_ge : ∀ j : ℕ, M₁ ≤ Mseq j := fun j ↦ le_add_of_nonneg_right (by positivity)
  have hA_meas : ∀ j : ℕ, MeasurableSet (A (Mseq j)) := fun _ ↦
    measurableSet_Ioc.union measurableSet_Ico
  have hA_disj : Pairwise fun i j : ℕ ↦ Disjoint (A (Mseq i)) (A (Mseq j)) := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (A (Mseq i)) (A (Mseq j)) := by
      intro i j hij
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      have hstep : Mseq i + δ ≤ Mseq j := by
        dsimp [Mseq]
        nlinarith
      have hMi : max (-c₁) c₂ ≤ Mseq i := le_trans hM₁_ge_c (hMseq_ge i)
      have hMj : max (-c₁) c₂ ≤ Mseq j := le_trans hM₁_ge_c (hMseq_ge j)
      have hci1 : 0 ≤ c₁ + Mseq i := by linarith [le_max_left (-c₁) c₂]
      have hcj2 : c₂ - Mseq j ≤ 0 := by linarith [le_max_right (-c₁) c₂]
      rw [Set.disjoint_left]
      intro x hxi hxj
      rcases hxi with ⟨hxi1, hxi2⟩ | ⟨hxi1, hxi2⟩ <;>
        rcases hxj with ⟨hxj1, hxj2⟩ | ⟨hxj1, hxj2⟩
      · dsimp [δ] at hstep
        linarith
      · linarith
      · linarith
      · dsimp [δ] at hstep
        linarith
    intro i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hlt_disj hij
    · exact (hlt_disj hji).symm
  have hN_bound : ∀ N : ℕ, ∑ j ∈ Finset.range N, K / (M₁ + d + (j : ℝ) * δ) ≤ 1 := by
    intro N
    calc
      ∑ j ∈ Finset.range N, K / (M₁ + d + (j : ℝ) * δ) =
          ∑ j ∈ Finset.range N, K / (Mseq j + d) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [Mseq]
        ring_nf
      _ ≤ ∑ j ∈ Finset.range N, P.real (A (Mseq j)) :=
        Finset.sum_le_sum fun j _ ↦ hprob_bound (Mseq j) (hMseq_ge j)
      _ = P.real (⋃ j ∈ Finset.range N, A (Mseq j)) :=
        (measureReal_biUnion_finset (fun i _ j _ hij ↦ hA_disj hij) (fun j _ ↦ hA_meas j)).symm
      _ ≤ P.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  exact not_bddAbove_harmonic_shifted hK (by linarith : 0 < M₁ + d) hδ
    ⟨1, by rintro _ ⟨N, rfl⟩; exact hN_bound N⟩

end LemmaThreeTwo

section TheoremThreeThree

/-- Theorem 3.3(i) (prose "Theorem 3.1(i)"): `L(c)` does not exist in `[-∞, ∞]` for any real
number `c`. -/
@[expose] def SymTruncMeanNone (P : Measure ℝ) : Prop :=
  ∀ c : ℝ, ¬ ∃ L : EReal, HasExtSymTruncMean P c L

/-- Theorem 3.3(ii) (prose "Theorem 3.1(ii)"): `L(c)` exists in `(-∞, ∞)` for a unique real
number `c`. -/
@[expose] def SymTruncMeanUniqueFinite (P : Measure ℝ) : Prop :=
  ∃! c : ℝ, ∃ m : ℝ, HasSymTruncMean P c m

/-- Theorem 3.3(iii) (prose "Theorem 3.1(iii)"): `L(c)` exists in `[-∞, ∞]` for all `c : ℝ` and is
independent of `c`. -/
@[expose] def SymTruncMeanAllConst (P : Measure ℝ) : Prop :=
  ∃ L : EReal, ∀ c : ℝ, HasExtSymTruncMean P c L

/-- Theorem 3.3(iv) (prose "Theorem 3.1(iv)"): there is `c₀ : ℝ` such that `L(c) = ∞` for
`c > c₀` and `L(c)` does not exist for `c < c₀`. -/
@[expose] def SymTruncMeanRightPosInfty (P : Measure ℝ) : Prop :=
  ∃ c₀ : ℝ, (∀ c : ℝ, c₀ < c → HasExtSymTruncMean P c ⊤) ∧
    (∀ c : ℝ, c < c₀ → ¬ ∃ L : EReal, HasExtSymTruncMean P c L)

/-- Theorem 3.3(v) (prose "Theorem 3.1(v)"): there is `c₀ : ℝ` such that `L(c) = -∞` for
`c < c₀` and `L(c)` does not exist for `c > c₀`. -/
@[expose] def SymTruncMeanLeftNegInfty (P : Measure ℝ) : Prop :=
  ∃ c₀ : ℝ, (∀ c : ℝ, c < c₀ → HasExtSymTruncMean P c ⊥) ∧
    (∀ c : ℝ, c₀ < c → ¬ ∃ L : EReal, HasExtSymTruncMean P c L)

/-- Pairwise mutual exclusion of the five cases in Theorem 3.3. -/
theorem symTruncMean_pentachotomy_disjoint (P : Measure ℝ) [IsProbabilityMeasure P] :
    (SymTruncMeanNone P → ¬ SymTruncMeanUniqueFinite P) ∧
    (SymTruncMeanNone P → ¬ SymTruncMeanAllConst P) ∧
    (SymTruncMeanNone P → ¬ SymTruncMeanRightPosInfty P) ∧
    (SymTruncMeanNone P → ¬ SymTruncMeanLeftNegInfty P) ∧
    (SymTruncMeanUniqueFinite P → ¬ SymTruncMeanAllConst P) ∧
    (SymTruncMeanUniqueFinite P → ¬ SymTruncMeanRightPosInfty P) ∧
    (SymTruncMeanUniqueFinite P → ¬ SymTruncMeanLeftNegInfty P) ∧
    (SymTruncMeanAllConst P → ¬ SymTruncMeanRightPosInfty P) ∧
    (SymTruncMeanAllConst P → ¬ SymTruncMeanLeftNegInfty P) ∧
    (SymTruncMeanRightPosInfty P → ¬ SymTruncMeanLeftNegInfty P) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro h1 ⟨c, ⟨m, hm⟩, _⟩
    exact h1 c ⟨(m : EReal), hm.hasExtSymTruncMean⟩
  · rintro h1 ⟨L, hL⟩
    exact h1 0 ⟨L, hL 0⟩
  · rintro h1 ⟨c₀, hpos, _⟩
    exact h1 (c₀ + 1) ⟨⊤, hpos (c₀ + 1) (by linarith)⟩
  · rintro h1 ⟨c₀, hneg, _⟩
    exact h1 (c₀ - 1) ⟨⊥, hneg (c₀ - 1) (by linarith)⟩
  · rintro ⟨c₁, ⟨m₁, hm₁⟩, huniq⟩ ⟨L, hL⟩
    have heq : (m₁ : EReal) = L := hm₁.hasExtSymTruncMean.unique (hL c₁)
    subst heq
    have h0 : (0 : ℝ) = c₁ := huniq 0 ⟨m₁, (hL 0).hasSymTruncMean⟩
    have h1 : (1 : ℝ) = c₁ := huniq 1 ⟨m₁, (hL 1).hasSymTruncMean⟩
    linarith
  · rintro ⟨c₁, ⟨m₁, hm₁⟩, _⟩ ⟨c₀, hpos, _⟩
    let c := max c₁ c₀ + 1
    have hc1 : c₁ < c := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hc0 : c₀ < c := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    have heq := eq_of_hasExtSymTruncMean_of_lt hc1 hm₁.hasExtSymTruncMean (hpos c hc0)
    exact EReal.coe_ne_top m₁ heq
  · rintro ⟨c₁, ⟨m₁, hm₁⟩, _⟩ ⟨c₀, hneg, _⟩
    let c := min c₁ c₀ - 1
    have hc1 : c < c₁ := by linarith [min_le_left c₁ c₀]
    have hc0 : c < c₀ := by linarith [min_le_right c₁ c₀]
    have heq := eq_of_hasExtSymTruncMean_of_lt hc1 (hneg c hc0) hm₁.hasExtSymTruncMean
    exact EReal.coe_ne_bot m₁ heq.symm
  · rintro ⟨L, hL⟩ ⟨c₀, _, hnone⟩
    exact hnone (c₀ - 1) (by linarith) ⟨L, hL (c₀ - 1)⟩
  · rintro ⟨L, hL⟩ ⟨c₀, _, hnone⟩
    exact hnone (c₀ + 1) (by linarith) ⟨L, hL (c₀ + 1)⟩
  · rintro ⟨c₁, hpos, _⟩ ⟨c₂, _, hnone⟩
    let c := max c₁ c₂ + 1
    have hc1 : c₁ < c := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hc2 : c₂ < c := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
    exact hnone c hc2 ⟨⊤, hpos c hc1⟩

private lemma tendsto_Ioc_and_Ico_zero_of_two_finite {P : Measure ℝ} [IsProbabilityMeasure P]
    {c₁ c₂ m₁ m₂ : ℝ} (hc : c₁ < c₂)
    (h1 : HasSymTruncMean P c₁ m₁) (h2 : HasSymTruncMean P c₂ m₂) :
    ∀ δ : ℝ, 0 ≤ δ →
      Tendsto (fun M : ℝ ↦ ∫ x in Ioc M (M + δ), x ∂P) atTop (𝓝 0) ∧
      Tendsto (fun M : ℝ ↦ ∫ x in Ico (-M - δ) (-M), x ∂P) atTop (𝓝 0) := by
  have hm_eq : m₁ = m₂ := EReal.coe_eq_coe_iff.mp
    (eq_of_hasExtSymTruncMean_of_lt hc h1.hasExtSymTruncMean h2.hasExtSymTruncMean)
  subst hm_eq
  let δ₀ : ℝ := c₂ - c₁
  have hδ₀ : 0 < δ₀ := sub_pos.mpr hc
  have hdiff_zero : Tendsto (fun M : ℝ ↦ symTruncIntegral P c₂ M - symTruncIntegral P c₁ M)
      atTop (𝓝 0) := by
    simpa using h2.sub h1
  have hIoc_δ₀ : Tendsto (fun M : ℝ ↦ ∫ x in Ioc M (M + δ₀), x ∂P) atTop (𝓝 0) := by
    have hsub_tendsto : Tendsto (fun M : ℝ ↦ ∫ x in Ioc (c₁ + M) (c₂ + M), x ∂P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_zero ?_ ?_
      · filter_upwards [eventually_ge_atTop (max (-c₁) c₂)] with M hM
        have hM1 : -c₁ ≤ M := le_trans (le_max_left _ _) hM
        refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
        linarith [hx.1]
      · filter_upwards [eventually_ge_atTop (max (-c₁) c₂)] with M hM
        have hM1 : -c₁ ≤ M := le_trans (le_max_left _ _) hM
        have hM2 : c₂ ≤ M := le_trans (le_max_right _ _) hM
        have hoverlap : c₂ - M ≤ c₁ + M := by linarith
        have hneg : ∫ x in Ico (c₁ - M) (c₂ - M), x ∂P ≤ 0 := by
          refine setIntegral_nonpos measurableSet_Ico fun x hx ↦ ?_
          linarith [hx.2]
        rw [symTruncIntegral_eq_add_sub hc.le hoverlap]
        linarith
    have hshift : Tendsto (fun M : ℝ ↦ M - c₁) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c₁) tendsto_id
    refine (hsub_tendsto.comp hshift).congr fun M ↦ ?_
    dsimp [Function.comp_def, δ₀]
    have ha1 : c₁ + (M - c₁) = M := by ring
    have ha2 : c₂ + (M - c₁) = M + (c₂ - c₁) := by ring
    rw [ha1, ha2]
  have hIco_δ₀ : Tendsto (fun M : ℝ ↦ ∫ x in Ico (-M - δ₀) (-M), x ∂P) atTop (𝓝 0) := by
    have hsub_tendsto : Tendsto (fun M : ℝ ↦ ∫ x in Ico (c₁ - M) (c₂ - M), x ∂P) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using hdiff_zero.neg) tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop (max (-c₁) c₂)] with M hM
        have hM1 : -c₁ ≤ M := le_trans (le_max_left _ _) hM
        have hM2 : c₂ ≤ M := le_trans (le_max_right _ _) hM
        have hoverlap : c₂ - M ≤ c₁ + M := by linarith
        have hpos : 0 ≤ ∫ x in Ioc (c₁ + M) (c₂ + M), x ∂P := by
          refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
          linarith [hx.1]
        rw [symTruncIntegral_eq_add_sub hc.le hoverlap]
        linarith
      · filter_upwards [eventually_ge_atTop (max (-c₁) c₂)] with M hM
        have hM2 : c₂ ≤ M := le_trans (le_max_right _ _) hM
        refine setIntegral_nonpos measurableSet_Ico fun x hx ↦ ?_
        linarith [hx.2]
    have hshift : Tendsto (fun M : ℝ ↦ M + c₂) atTop atTop :=
      tendsto_atTop_add_const_right atTop c₂ tendsto_id
    refine (hsub_tendsto.comp hshift).congr fun M ↦ ?_
    dsimp [Function.comp_def, δ₀]
    have ha1 : c₁ - (M + c₂) = -M - (c₂ - c₁) := by ring
    have ha2 : c₂ - (M + c₂) = -M := by ring
    rw [ha1, ha2]
  have h_le : ∀ {d₁ d₂ : ℝ}, 0 ≤ d₁ → d₁ ≤ d₂ →
      Tendsto (fun M : ℝ ↦ ∫ x in Ioc M (M + d₂), x ∂P) atTop (𝓝 0) →
      Tendsto (fun M : ℝ ↦ ∫ x in Ioc M (M + d₁), x ∂P) atTop (𝓝 0) := by
    intro d₁ d₂ hd₁ hd₁₂ ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
      linarith [hx.1]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      refine setIntegral_mono_set (integrableOn_id_Ioc P _ _) ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        change 0 ≤ x
        linarith [hx.1]
      · exact Eventually.of_forall (Ioc_subset_Ioc_right (by linarith))
  have h_le_neg : ∀ {d₁ d₂ : ℝ}, 0 ≤ d₁ → d₁ ≤ d₂ →
      Tendsto (fun M : ℝ ↦ ∫ x in Ico (-M - d₂) (-M), x ∂P) atTop (𝓝 0) →
      Tendsto (fun M : ℝ ↦ ∫ x in Ico (-M - d₁) (-M), x ∂P) atTop (𝓝 0) := by
    intro d₁ d₂ hd₁ hd₁₂ ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      have hneg_integrable : IntegrableOn (fun x : ℝ ↦ -x) (Ico (-M - d₂) (-M)) P :=
        (integrableOn_id_Ico P _ _).neg
      have hpos : ∫ x in Ico (-M - d₂) (-M), (-x) ∂P ≥
          ∫ x in Ico (-M - d₁) (-M), (-x) ∂P := by
        refine setIntegral_mono_set hneg_integrable ?_ ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
          change 0 ≤ -x
          have : x < -M := hx.2
          linarith
        · exact Eventually.of_forall (Ico_subset_Ico_left (by linarith))
      rw [integral_neg, integral_neg] at hpos
      linarith
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      refine setIntegral_nonpos measurableSet_Ico fun x hx ↦ ?_
      linarith [hx.2]
  have h_nat : ∀ n : ℕ,
      Tendsto (fun M : ℝ ↦ ∫ x in Ioc M (M + (n : ℝ) * δ₀), x ∂P) atTop (𝓝 0) ∧
      Tendsto (fun M : ℝ ↦ ∫ x in Ico (-M - (n : ℝ) * δ₀) (-M), x ∂P) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · have hsplit : ∀ M : ℝ, (∫ x in Ioc M (M + ((n + 1 : ℕ) : ℝ) * δ₀), x ∂P) =
            (∫ x in Ioc M (M + (n : ℝ) * δ₀), x ∂P) +
            (∫ x in Ioc (M + (n : ℝ) * δ₀) (M + (n : ℝ) * δ₀ + δ₀), x ∂P) := by
          intro M
          have hn : (0 : ℝ) ≤ (n : ℝ) * δ₀ := by positivity
          have hunion : Ioc M (M + ((n + 1 : ℕ) : ℝ) * δ₀) =
              Ioc M (M + (n : ℝ) * δ₀) ∪ Ioc (M + (n : ℝ) * δ₀) (M + (n : ℝ) * δ₀ + δ₀) := by
            have heq : M + ((n + 1 : ℕ) : ℝ) * δ₀ = M + (n : ℝ) * δ₀ + δ₀ := by
              push_cast
              ring
            rw [heq]
            exact (Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
          rw [hunion]
          exact setIntegral_union (disjoint_Ioc_Ioc _ _ _) measurableSet_Ioc
            (integrableOn_id_Ioc P _ _) (integrableOn_id_Ioc P _ _)
        simp_rw [hsplit]
        have hshift : Tendsto (fun M : ℝ ↦ M + (n : ℝ) * δ₀) atTop atTop :=
          tendsto_atTop_add_const_right atTop ((n : ℝ) * δ₀) tendsto_id
        simpa using ih.1.add (hIoc_δ₀.comp hshift)
      · have hsplit : ∀ M : ℝ, (∫ x in Ico (-M - ((n + 1 : ℕ) : ℝ) * δ₀) (-M), x ∂P) =
            (∫ x in Ico (-(M + (n : ℝ) * δ₀) - δ₀) (-(M + (n : ℝ) * δ₀)), x ∂P) +
            (∫ x in Ico (-M - (n : ℝ) * δ₀) (-M), x ∂P) := by
          intro M
          have hn : (0 : ℝ) ≤ (n : ℝ) * δ₀ := by positivity
          have hunion : Ico (-M - ((n + 1 : ℕ) : ℝ) * δ₀) (-M) =
              Ico (-(M + (n : ℝ) * δ₀) - δ₀) (-(M + (n : ℝ) * δ₀)) ∪
              Ico (-M - (n : ℝ) * δ₀) (-M) := by
            have heq1 : -M - ((n + 1 : ℕ) : ℝ) * δ₀ = -(M + (n : ℝ) * δ₀) - δ₀ := by
              push_cast
              ring
            have heq2 : -M - (n : ℝ) * δ₀ = -(M + (n : ℝ) * δ₀) := by ring
            rw [heq1, heq2]
            exact (Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
          have hdisj : Disjoint (Ico (-(M + (n : ℝ) * δ₀) - δ₀) (-(M + (n : ℝ) * δ₀)))
              (Ico (-M - (n : ℝ) * δ₀) (-M)) := by
            have heq2 : -M - (n : ℝ) * δ₀ = -(M + (n : ℝ) * δ₀) := by ring
            rw [heq2]
            exact disjoint_Ico_Ico _ _ _
          rw [hunion]
          exact setIntegral_union hdisj measurableSet_Ico
            (integrableOn_id_Ico P _ _) (integrableOn_id_Ico P _ _)
        simp_rw [hsplit]
        have hshift : Tendsto (fun M : ℝ ↦ M + (n : ℝ) * δ₀) atTop atTop :=
          tendsto_atTop_add_const_right atTop ((n : ℝ) * δ₀) tendsto_id
        simpa using (hIco_δ₀.comp hshift).add ih.2
  intro δ hδ
  obtain ⟨n, hn⟩ := exists_nat_ge (δ / δ₀)
  have hδ_le : δ ≤ (n : ℝ) * δ₀ := (div_le_iff₀ hδ₀).mp hn
  exact ⟨h_le hδ hδ_le (h_nat n).1, h_le_neg hδ hδ_le (h_nat n).2⟩

private lemma allConst_of_two_finite {P : Measure ℝ} [IsProbabilityMeasure P]
    {c₁ c₂ m₁ m₂ : ℝ} (hc : c₁ < c₂)
    (h1 : HasSymTruncMean P c₁ m₁) (h2 : HasSymTruncMean P c₂ m₂) :
    SymTruncMeanAllConst P := by
  have htails := tendsto_Ioc_and_Ico_zero_of_two_finite hc h1 h2
  refine ⟨(m₁ : EReal), fun c ↦ ?_⟩
  apply HasSymTruncMean.hasExtSymTruncMean
  rcases lt_trichotomy c c₁ with hlt | rfl | hgt
  · let δ := c₁ - c
    have hδ : 0 < δ := sub_pos.mpr hlt
    have h_eq : ∀ᶠ M : ℝ in atTop, symTruncIntegral P c M =
        symTruncIntegral P c₁ M - (∫ x in Ioc (c + M) (c + M + δ), x ∂P) +
        (∫ x in Ico (-(M - c₁) - δ) (-(M - c₁)), x ∂P) := by
      filter_upwards [eventually_ge_atTop (max (-c) c₁)] with M hM
      have hMc : -c ≤ M := le_trans (le_max_left _ _) hM
      have hMc1 : c₁ ≤ M := le_trans (le_max_right _ _) hM
      have hoverlap : c₁ - M ≤ c + M := by linarith
      have hsplit := symTruncIntegral_eq_add_sub (P := P) hlt.le hoverlap
      have hi1 : c₁ + M = c + M + δ := by dsimp [δ]; ring
      have hi2 : c - M = -(M - c₁) - δ := by dsimp [δ]; ring
      have hi3 : c₁ - M = -(M - c₁) := by ring
      rw [hi1, hi2, hi3] at hsplit
      linarith
    have hshift1 : Tendsto (fun M : ℝ ↦ c + M) atTop atTop :=
      tendsto_atTop_add_const_left atTop c tendsto_id
    have hshift2 : Tendsto (fun M : ℝ ↦ M - c₁) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c₁) tendsto_id
    have ht1 := (htails δ hδ.le).1.comp hshift1
    have ht2 := (htails δ hδ.le).2.comp hshift2
    have hlim : Tendsto (fun M : ℝ ↦
        symTruncIntegral P c₁ M - (∫ x in Ioc (c + M) (c + M + δ), x ∂P) +
        (∫ x in Ico (-(M - c₁) - δ) (-(M - c₁)), x ∂P)) atTop (𝓝 m₁) := by
      simpa using (h1.sub ht1).add ht2
    rw [hasSymTruncMean_iff]
    refine hlim.congr' ?_
    filter_upwards [h_eq] with M hM
    exact hM.symm
  · exact h1
  · let δ := c - c₁
    have hδ : 0 < δ := sub_pos.mpr hgt
    have h_eq : ∀ᶠ M : ℝ in atTop, symTruncIntegral P c M =
        symTruncIntegral P c₁ M + (∫ x in Ioc (c₁ + M) (c₁ + M + δ), x ∂P) -
        (∫ x in Ico (-(M - c) - δ) (-(M - c)), x ∂P) := by
      filter_upwards [eventually_ge_atTop (max (-c₁) c)] with M hM
      have hMc1 : -c₁ ≤ M := le_trans (le_max_left _ _) hM
      have hMc : c ≤ M := le_trans (le_max_right _ _) hM
      have hoverlap : c - M ≤ c₁ + M := by linarith
      have hsplit := symTruncIntegral_eq_add_sub (P := P) hgt.le hoverlap
      have hi1 : c + M = c₁ + M + δ := by dsimp [δ]; ring
      have hi2 : c₁ - M = -(M - c) - δ := by dsimp [δ]; ring
      have hi3 : c - M = -(M - c) := by ring
      rw [hi1, hi2, hi3] at hsplit
      linarith
    have hshift1 : Tendsto (fun M : ℝ ↦ c₁ + M) atTop atTop :=
      tendsto_atTop_add_const_left atTop c₁ tendsto_id
    have hshift2 : Tendsto (fun M : ℝ ↦ M - c) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-c) tendsto_id
    have ht1 := (htails δ hδ.le).1.comp hshift1
    have ht2 := (htails δ hδ.le).2.comp hshift2
    have hlim : Tendsto (fun M : ℝ ↦
        symTruncIntegral P c₁ M + (∫ x in Ioc (c₁ + M) (c₁ + M + δ), x ∂P) -
        (∫ x in Ico (-(M - c) - δ) (-(M - c)), x ∂P)) atTop (𝓝 m₁) := by
      simpa using (h1.add ht1).sub ht2
    rw [hasSymTruncMean_iff]
    refine hlim.congr' ?_
    filter_upwards [h_eq] with M hM
    exact hM.symm

private lemma hasExtSymTruncMean_top_of_liminf_ge {P : Measure ℝ} {c : ℝ}
    (hlim : (⊤ : EReal) ≤
      Filter.liminf (fun M : ℝ ↦ ((symTruncIntegral P c M : ℝ) : EReal)) atTop) :
    HasExtSymTruncMean P c ⊤ := by
  have heq : Filter.liminf (fun M : ℝ ↦ ((symTruncIntegral P c M : ℝ) : EReal)) atTop = ⊤ :=
    top_le_iff.mp hlim
  rw [hasExtSymTruncMean_iff, tendsto_order]
  exact ⟨fun a ha ↦ eventually_lt_of_lt_liminf (heq ▸ ha),
    fun a ha ↦ (not_lt_of_ge le_top ha).elim⟩

private lemma hasExtSymTruncMean_bot_of_limsup_le {P : Measure ℝ} {c : ℝ}
    (hlim : Filter.limsup (fun M : ℝ ↦ ((symTruncIntegral P c M : ℝ) : EReal)) atTop ≤ ⊥) :
    HasExtSymTruncMean P c ⊥ := by
  have heq : Filter.limsup (fun M : ℝ ↦ ((symTruncIntegral P c M : ℝ) : EReal)) atTop = ⊥ :=
    le_bot_iff.mp hlim
  rw [hasExtSymTruncMean_iff, tendsto_order]
  exact ⟨fun a ha ↦ (not_lt_of_ge bot_le ha).elim,
    fun a ha ↦ eventually_lt_of_limsup_lt (heq ▸ ha)⟩

/-- **Theorem 3.3 (prose "Theorem 3.1", lines 644–660)**: for any Borel probability measure `P` on
`ℝ`, at least one of the five cases (i)–(v) holds. -/
theorem symTruncMean_pentachotomy (P : Measure ℝ) [IsProbabilityMeasure P] :
    SymTruncMeanNone P ∨
    SymTruncMeanUniqueFinite P ∨
    SymTruncMeanAllConst P ∨
    SymTruncMeanRightPosInfty P ∨
    SymTruncMeanLeftNegInfty P := by
  let S : Set ℝ := {c : ℝ | ∃ L : EReal, HasExtSymTruncMean P c L}
  by_cases hS_nonempty : S.Nonempty
  · by_cases htop : ∃ c₁ : ℝ, HasExtSymTruncMean P c₁ ⊤
    · obtain ⟨c₁, hc₁⟩ := htop
      have h_all_S_top : ∀ c ∈ S, HasExtSymTruncMean P c ⊤ := by
        rintro c ⟨L, hL⟩
        let d := max c c₁ + 1
        have hcd : c < d := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
        have hc1d : c₁ < d := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
        have hd_top : HasExtSymTruncMean P d ⊤ :=
          hasExtSymTruncMean_top_of_liminf_ge
            (liminf_symTruncIntegral_ge_of_hasExtSymTruncMean hc1d hc₁)
        have heq := eq_of_hasExtSymTruncMean_of_lt hcd hL hd_top
        rwa [heq] at hL
      by_cases hbdd : BddBelow S
      · right; right; right; left
        let c₀ : ℝ := sInf S
        refine ⟨c₀, ?_, ?_⟩
        · intro c hc
          obtain ⟨c', hc'S, hc'lt⟩ := (csInf_lt_iff hbdd hS_nonempty).mp hc
          exact hasExtSymTruncMean_top_of_liminf_ge
            (liminf_symTruncIntegral_ge_of_hasExtSymTruncMean hc'lt (h_all_S_top c' hc'S))
        · intro c hc hcS
          have hle : c₀ ≤ c := csInf_le hbdd hcS
          linarith
      · right; right; left
        refine ⟨⊤, fun c ↦ ?_⟩
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨c', hc'S, hc'lt⟩ := hbdd c
        exact hasExtSymTruncMean_top_of_liminf_ge
          (liminf_symTruncIntegral_ge_of_hasExtSymTruncMean hc'lt (h_all_S_top c' hc'S))
    · by_cases hbot : ∃ c₁ : ℝ, HasExtSymTruncMean P c₁ ⊥
      · obtain ⟨c₁, hc₁⟩ := hbot
        have h_all_S_bot : ∀ c ∈ S, HasExtSymTruncMean P c ⊥ := by
          rintro c ⟨L, hL⟩
          let d := min c c₁ - 1
          have hdc : d < c := by linarith [min_le_left c c₁]
          have hdc1 : d < c₁ := by linarith [min_le_right c c₁]
          have hd_bot : HasExtSymTruncMean P d ⊥ :=
            hasExtSymTruncMean_bot_of_limsup_le
              (limsup_symTruncIntegral_le_of_hasExtSymTruncMean hdc1 hc₁)
          have heq := eq_of_hasExtSymTruncMean_of_lt hdc hd_bot hL
          rwa [← heq] at hL
        by_cases hbdd : BddAbove S
        · right; right; right; right
          let c₀ : ℝ := sSup S
          refine ⟨c₀, ?_, ?_⟩
          · intro c hc
            obtain ⟨c', hc'S, hltc'⟩ := (lt_csSup_iff hbdd hS_nonempty).mp hc
            exact hasExtSymTruncMean_bot_of_limsup_le
              (limsup_symTruncIntegral_le_of_hasExtSymTruncMean hltc' (h_all_S_bot c' hc'S))
          · intro c hc hcS
            have hle : c ≤ c₀ := le_csSup hbdd hcS
            linarith
        · right; right; left
          refine ⟨⊥, fun c ↦ ?_⟩
          rw [not_bddAbove_iff] at hbdd
          obtain ⟨c', hc'S, hltc'⟩ := hbdd c
          exact hasExtSymTruncMean_bot_of_limsup_le
            (limsup_symTruncIntegral_le_of_hasExtSymTruncMean hltc' (h_all_S_bot c' hc'S))
      · have h_all_S_fin : ∀ c ∈ S, ∃ m : ℝ, HasSymTruncMean P c m := by
          rintro c ⟨L, hL⟩
          have hne_top : L ≠ ⊤ := fun h ↦ htop ⟨c, h ▸ hL⟩
          have hne_bot : L ≠ ⊥ := fun h ↦ hbot ⟨c, h ▸ hL⟩
          refine ⟨L.toReal, ?_⟩
          apply HasExtSymTruncMean.hasSymTruncMean
          rwa [EReal.coe_toReal hne_top hne_bot]
        by_cases hsub : S.Subsingleton
        · right; left
          obtain ⟨c₀, hc₀S⟩ := hS_nonempty
          exact ⟨c₀, h_all_S_fin c₀ hc₀S, fun c ⟨m, hm⟩ ↦
            hsub ⟨(m : EReal), hm.hasExtSymTruncMean⟩ hc₀S⟩
        · right; right; left
          rw [Set.not_subsingleton_iff] at hsub
          obtain ⟨c₁, hc₁S, c₂, hc₂S, hne⟩ := hsub
          obtain ⟨m₁, hm₁⟩ := h_all_S_fin c₁ hc₁S
          obtain ⟨m₂, hm₂⟩ := h_all_S_fin c₂ hc₂S
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact allConst_of_two_finite hlt hm₁ hm₂
          · exact allConst_of_two_finite hgt hm₂ hm₁
  · left
    intro c hc
    exact hS_nonempty ⟨c, hc⟩

/-- **Theorem 3.3 (exact unique alternative, prose "Theorem 3.1", lines 644–660)**: for any Borel
probability measure `P` on `ℝ`, one and only one of the five possibilities (i)–(v) holds. -/
theorem symTruncMean_pentachotomy_exact (P : Measure ℝ) [IsProbabilityMeasure P] :
    (SymTruncMeanNone P ∧ ¬ SymTruncMeanUniqueFinite P ∧ ¬ SymTruncMeanAllConst P ∧
      ¬ SymTruncMeanRightPosInfty P ∧ ¬ SymTruncMeanLeftNegInfty P) ∨
    (SymTruncMeanUniqueFinite P ∧ ¬ SymTruncMeanNone P ∧ ¬ SymTruncMeanAllConst P ∧
      ¬ SymTruncMeanRightPosInfty P ∧ ¬ SymTruncMeanLeftNegInfty P) ∨
    (SymTruncMeanAllConst P ∧ ¬ SymTruncMeanNone P ∧ ¬ SymTruncMeanUniqueFinite P ∧
      ¬ SymTruncMeanRightPosInfty P ∧ ¬ SymTruncMeanLeftNegInfty P) ∨
    (SymTruncMeanRightPosInfty P ∧ ¬ SymTruncMeanNone P ∧ ¬ SymTruncMeanUniqueFinite P ∧
      ¬ SymTruncMeanAllConst P ∧ ¬ SymTruncMeanLeftNegInfty P) ∨
    (SymTruncMeanLeftNegInfty P ∧ ¬ SymTruncMeanNone P ∧ ¬ SymTruncMeanUniqueFinite P ∧
      ¬ SymTruncMeanAllConst P ∧ ¬ SymTruncMeanRightPosInfty P) := by
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ :=
    symTruncMean_pentachotomy_disjoint P
  rcases symTruncMean_pentachotomy P with h1 | h2 | h3 | h4 | h5
  · exact Or.inl ⟨h1, d12 h1, d13 h1, d14 h1, d15 h1⟩
  · exact Or.inr (Or.inl ⟨h2, fun h1 ↦ d12 h1 h2, d23 h2, d24 h2, d25 h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, fun h1 ↦ d13 h1 h3, fun h2 ↦ d23 h2 h3, d34 h3, d35 h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h4, fun h1 ↦ d14 h1 h4, fun h2 ↦ d24 h2 h4, fun h3 ↦ d34 h3 h4, d45 h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h5, fun h1 ↦ d15 h1 h5, fun h2 ↦ d25 h2 h5, fun h3 ↦ d35 h3 h5, fun h4 ↦ d45 h4 h5⟩)))

end TheoremThreeThree

end Papers.arxiv_1210_3908
