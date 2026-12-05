module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojing Shen, Pramod K. Varshney, Yunmin
   Zhu, "Robust Distributed Maximum Likelihood Estimation with Dependent Quantized Data",
   arXiv:1208.4161 (v1), https://arxiv.org/abs/1208.4161v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_1208_4161.QuantizedModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bivariate Clayton–Gamma Distributed CFAR Estimation Model

This module formalizes the two-sensor constant false alarm rate (CFAR) parametric model and
four-threshold binary quantization scheme under standard Lean axioms. Each sensor $S_i$ ($i = 1, 2$)
has marginal distribution $\mathrm{Gamma}(\theta_i, 4)$ (shape $\theta_i > 0$, scale $4$, rate
$1/4$), and their joint density is coupled via a bivariate Clayton copula with dependence parameter
$\theta_0$. The fusion center collects $1$-bit threshold observations from $J = 4$ quantizer
groups with uniform thresholds $25, 20, 15, 10$ and equal sample allocation $N_j = N / 4$.

## Main declarations

- `Papers.arxiv_1208_4161.cfarGammaPdf`, `Papers.arxiv_1208_4161.cfarGammaCdf`:
  marginal $\mathrm{Gamma}(\theta_i, 4)$ probability density and cumulative distribution functions,
  with strict positivity on $(0, \infty)$ and $(0, 1)$-valued range on $(0, \infty)$.
- `Papers.arxiv_1208_4161.claytonCopulaDensityPaper`,
  `Papers.arxiv_1208_4161.claytonCopulaDensity`,
  `Papers.arxiv_1208_4161.hasDerivAt_clayton_density`:
  the paper's Clayton copula density formula, its lower-Fréchet-truncated positive-part repair, and
  its identification as the mixed second partial derivative of `ProbabilityTheory.Copula.clayton`
  for $\theta_0 > 0$.
- `Papers.arxiv_1208_4161.claytonCopulaDensityPaper_neg_counterexample`:
  explicit counterexample showing that the paper's unclipped Clayton density takes negative values
  (e.g. $-18 < 0$ at $\theta_0 = -1/3$, $v_1 = v_2 = 1/27$) on $\theta_0 \in [-1, 0)$.
- `Papers.arxiv_1208_4161.cfarJointDensity`, `Papers.arxiv_1208_4161.thresholdBit`,
  `Papers.arxiv_1208_4161.cfarQuantizerThresholds`, `Papers.arxiv_1208_4161.cfarQuantizer`,
  `Papers.arxiv_1208_4161.cfarSampleWeight`:
  the three-parameter Sklar joint density, the four binary threshold quantizer profiles, cell
  characterizations, and equal group weights $\omega_j = 1/4$.

## Source correspondence

- `Auto_single_MLE.tex` (`arXiv:1208.4161v1`):
  - `\label{sec_5}` (lines 1297–1376): `cfarGammaPdf`, `cfarGammaCdf`,
    `claytonCopulaDensityPaper`, `claytonCopulaDensity`, `cfarJointDensity`, `thresholdBit`,
    `cfarQuantizerThresholds`, `cfarQuantizer`, `cfarSampleWeight`.

## Formalization Notes

- In `\label{sec_5}` (lines 1338–1342), the Clayton copula density
  $c(v_1, v_2 \mid \theta_0) = (1 + \theta_0) v_1^{-1 - \theta_0} v_2^{-1 - \theta_0}
  (-1 + v_1^{-\theta_0} + v_2^{-\theta_0})^{-2 - 1/\theta_0}$ is stated for all
  $\theta_0 \in [-1, \infty) \setminus \{0\}$ without restricting to the support
  $v_1^{-\theta_0} + v_2^{-\theta_0} > 1$. When $\theta_0 \in [-1, 0)$, the factor
  $-1 + v_1^{-\theta_0} + v_2^{-\theta_0}$ can be negative on $(0, 1)^2$; for instance at
  $\theta_0 = -1/3$ and $v_1 = v_2 = 1/27$, it evaluates to $-18 < 0$
  (`claytonCopulaDensityPaper_neg_counterexample`). The repaired `claytonCopulaDensity` sets the
  density to $0$ outside $\{v_1^{-\theta_0} + v_2^{-\theta_0} > 1\}$, restoring nonnegativity.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped BigOperators Matrix unitInterval

namespace Papers.arxiv_1208_4161

/-! ### 1. Marginal Gamma($\theta_i, 4$) PDF and CDF -/

/-- Marginal probability density function $p_i(y_i \mid \theta_i)$ of $\mathrm{Gamma}(\theta_i, 4)$
(shape $\theta_i$, scale $4$, rate $1/4$). -/
noncomputable def cfarGammaPdf (θ_i y : ℝ) : ℝ :=
  gammaPDFReal θ_i (1 / 4) y

/-- Definitional unfolding of `cfarGammaPdf`. -/
theorem cfarGammaPdf_def (θ_i y : ℝ) :
    cfarGammaPdf θ_i y = gammaPDFReal θ_i (1 / 4) y := by
  unfold cfarGammaPdf; rfl

/-- Closed-form expression
$p_i(y \mid \theta_i) = \frac{y^{\theta_i - 1} e^{-y/4}}{4^{\theta_i} \Gamma(\theta_i)}$ on
$[0, \infty)$ and $0$ on $(-\infty, 0)$. -/
theorem cfarGammaPdf_eq (θ_i y : ℝ) :
    cfarGammaPdf θ_i y =
      if 0 ≤ y then y ^ (θ_i - 1) * Real.exp (-y / 4) / (4 ^ θ_i * Real.Gamma θ_i) else 0 := by
  rw [cfarGammaPdf_def, gammaPDFReal]
  split_ifs with hy
  · rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 4), Real.one_rpow]
    have hexp : -(1 / 4 * y) = -y / 4 := by ring
    rw [hexp]
    ring
  · rfl

/-- Positivity of `cfarGammaPdf` for shape $\theta_i > 0$ and observation $y > 0$. -/
theorem cfarGammaPdf_pos {θ_i y : ℝ} (hθ : 0 < θ_i) (hy : 0 < y) :
    0 < cfarGammaPdf θ_i y :=
  gammaPDFReal_pos hθ (by norm_num) hy

/-- Nonnegativity of `cfarGammaPdf` for shape $\theta_i > 0$. -/
theorem cfarGammaPdf_nonneg {θ_i : ℝ} (hθ : 0 < θ_i) (y : ℝ) :
    0 ≤ cfarGammaPdf θ_i y :=
  gammaPDFReal_nonneg hθ (by norm_num) y

/-- Borel measurability of `cfarGammaPdf θ_i`. -/
theorem measurable_cfarGammaPdf (θ_i : ℝ) : Measurable (cfarGammaPdf θ_i) :=
  measurable_gammaPDFReal θ_i (1 / 4)

/-- Marginal cumulative distribution function $F_i(y \mid \theta_i)$ of
$\mathrm{Gamma}(\theta_i, 4)$. -/
noncomputable def cfarGammaCdf (θ_i y : ℝ) : ℝ :=
  cdf (gammaMeasure θ_i (1 / 4)) y

/-- Definitional unfolding of `cfarGammaCdf`. -/
theorem cfarGammaCdf_def (θ_i y : ℝ) :
    cfarGammaCdf θ_i y = cdf (gammaMeasure θ_i (1 / 4)) y := by
  unfold cfarGammaCdf; rfl

/-- Unit-interval-valued marginal CDF of $\mathrm{Gamma}(\theta_i, 4)$. -/
noncomputable def cfarGammaCdfUnit (θ_i y : ℝ) : unitInterval :=
  cdfUnit (gammaMeasure θ_i (1 / 4)) y

/-- Definitional unfolding of `cfarGammaCdfUnit`. -/
theorem cfarGammaCdfUnit_def (θ_i y : ℝ) :
    cfarGammaCdfUnit θ_i y = cdfUnit (gammaMeasure θ_i (1 / 4)) y := by
  unfold cfarGammaCdfUnit; rfl

/-- Coercion of `cfarGammaCdfUnit` to `ℝ` equals `cfarGammaCdf`. -/
@[simp, grind =]
theorem coe_cfarGammaCdfUnit (θ_i y : ℝ) :
    (cfarGammaCdfUnit θ_i y : ℝ) = cfarGammaCdf θ_i y :=
  coe_cdfUnit (gammaMeasure θ_i (1 / 4)) y

/-- Integral representation $F_i(y \mid \theta_i) = \int_{(-\infty, y]} p_i(x \mid \theta_i)\,dx$
for $\theta_i > 0$. -/
theorem cfarGammaCdf_eq_integral {θ_i : ℝ} (hθ : 0 < θ_i) (y : ℝ) :
    cfarGammaCdf θ_i y = ∫ x in Set.Iic y, cfarGammaPdf θ_i x :=
  cdf_gammaMeasure_eq_integral hθ (by norm_num) y

/-- Every value of `cfarGammaCdf` lies in $[0, 1]$. -/
theorem cfarGammaCdf_mem_Icc (θ_i y : ℝ) :
    cfarGammaCdf θ_i y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

/-- Nonnegativity of `cfarGammaCdf`. -/
theorem cfarGammaCdf_nonneg (θ_i y : ℝ) : 0 ≤ cfarGammaCdf θ_i y :=
  cdf_nonneg _ _

/-- Upper bound `cfarGammaCdf θ_i y ≤ 1`. -/
theorem cfarGammaCdf_le_one (θ_i y : ℝ) : cfarGammaCdf θ_i y ≤ 1 :=
  cdf_le_one _ _

private lemma lintegral_gammaPDF_Iic_pos {a r y : ℝ} (ha : 0 < a) (hr : 0 < r) (hy : 0 < y) :
    0 < ∫⁻ x in Set.Iic y, gammaPDF a r x := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Iic y)), gammaPDF a r x = 0 :=
    (lintegral_eq_zero_iff (Measurable.ennreal_ofReal (measurable_gammaPDFReal a r))).mp hzero
  rw [ae_restrict_iff' measurableSet_Iic] at hae
  have hmeas_pos : volume (Set.Ioo (0 : ℝ) y) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hy)).ne'
  have hnonempty : (Set.Ioo (0 : ℝ) y ∩ {x | x ∈ Set.Iic y → gammaPDF a r x = 0}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Ioo (0 : ℝ) y ⊆ {x | x ∈ Set.Iic y → gammaPDF a r x = 0}ᶜ :=
      Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr hemp)
    exact hmeas_pos (measure_mono_null hsub hae)
  rcases hnonempty with ⟨x, hx_ioo, hx_zero⟩
  have hpdf_pos : 0 < gammaPDF a r x :=
    ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha hr hx_ioo.1)
  exact hpdf_pos.ne' (hx_zero hx_ioo.2.le)

private lemma lintegral_gammaPDF_Ioi_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    0 < ∫⁻ x in Set.Ioi y, gammaPDF a r x := by
  rw [pos_iff_ne_zero]
  intro hzero
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Ioi y)), gammaPDF a r x = 0 :=
    (lintegral_eq_zero_iff (Measurable.ennreal_ofReal (measurable_gammaPDFReal a r))).mp hzero
  rw [ae_restrict_iff' measurableSet_Ioi] at hae
  have hmeas_pos : volume (Set.Ioi (max y 0)) ≠ 0 := by
    rw [Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  have hnonempty :
      (Set.Ioi (max y 0) ∩ {x | x ∈ Set.Ioi y → gammaPDF a r x = 0}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Ioi (max y 0) ⊆ {x | x ∈ Set.Ioi y → gammaPDF a r x = 0}ᶜ :=
      Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr hemp)
    exact hmeas_pos (measure_mono_null hsub hae)
  rcases hnonempty with ⟨x, hx_ioi, hx_zero⟩
  have hx_y : y < x := lt_of_le_of_lt (le_max_left y 0) hx_ioi
  have hx_0 : 0 < x := lt_of_le_of_lt (le_max_right y 0) hx_ioi
  have hpdf_pos : 0 < gammaPDF a r x :=
    ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha hr hx_0)
  exact hpdf_pos.ne' (hx_zero hx_y)

/-- For $\theta_i > 0$ and $y > 0$, the Gamma CDF satisfies $0 < F_i(y \mid \theta_i)$. -/
theorem cfarGammaCdf_pos_of_pos {θ_i y : ℝ} (hθ : 0 < θ_i) (hy : 0 < y) :
    0 < cfarGammaCdf θ_i y := by
  rw [cfarGammaCdf_def, cdf_gammaMeasure_eq_lintegral hθ (by norm_num)]
  have hle_one : (∫⁻ x in Set.Iic y, gammaPDF θ_i (1 / 4) x) ≤ 1 := by
    calc ∫⁻ x in Set.Iic y, gammaPDF θ_i (1 / 4) x
        ≤ ∫⁻ x, gammaPDF θ_i (1 / 4) x := setLIntegral_le_lintegral _ _
      _ = 1 := lintegral_gammaPDF_eq_one hθ (by norm_num)
  exact ENNReal.toReal_pos (lintegral_gammaPDF_Iic_pos hθ (by norm_num) hy).ne'
    (lt_of_le_of_lt hle_one ENNReal.one_lt_top).ne

/-- For $\theta_i > 0$ and any $y \in \mathbb{R}$, the Gamma CDF satisfies
$F_i(y \mid \theta_i) < 1$. -/
theorem cfarGammaCdf_lt_one {θ_i : ℝ} (hθ : 0 < θ_i) (y : ℝ) :
    cfarGammaCdf θ_i y < 1 := by
  rw [cfarGammaCdf_def, cdf_gammaMeasure_eq_lintegral hθ (by norm_num)]
  have hsplit :
      (∫⁻ x in Set.Iic y, gammaPDF θ_i (1 / 4) x) +
        (∫⁻ x in Set.Ioi y, gammaPDF θ_i (1 / 4) x) = 1 := by
    rw [← compl_Iic, lintegral_add_compl _ measurableSet_Iic,
      lintegral_gammaPDF_eq_one hθ (by norm_num)]
  have hlt_one : (∫⁻ x in Set.Iic y, gammaPDF θ_i (1 / 4) x) < 1 := by
    have hpos := lintegral_gammaPDF_Ioi_pos (r := 1 / 4) hθ (by norm_num) y
    have hfin : (∫⁻ x in Set.Iic y, gammaPDF θ_i (1 / 4) x) ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at hsplit
      exact ENNReal.top_ne_one hsplit
    calc ∫⁻ x in Set.Iic y, gammaPDF θ_i (1 / 4) x
        < (∫⁻ x in Set.Iic y, gammaPDF θ_i (1 / 4) x) +
            (∫⁻ x in Set.Ioi y, gammaPDF θ_i (1 / 4) x) :=
          ENNReal.lt_add_right hfin hpos.ne'
      _ = 1 := hsplit
  simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt_one

/-- For $\theta_i > 0$ and $y > 0$, $F_i(y \mid \theta_i)$ lies strictly in $(0, 1)$, avoiding the
boundary singularities of the Clayton copula density. -/
theorem cfarGammaCdf_mem_Ioo_of_pos {θ_i y : ℝ} (hθ : 0 < θ_i) (hy : 0 < y) :
    cfarGammaCdf θ_i y ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨cfarGammaCdf_pos_of_pos hθ hy, cfarGammaCdf_lt_one hθ y⟩

/-! ### 2. Clayton Copula Density, Connection to `Copula.clayton`, and Erratum -/

/-- Unclipped Clayton copula density formula stated in `\label{sec_5}`:
$c(v_1, v_2 \mid \theta_0) = (1 + \theta_0) v_1^{-1 - \theta_0} v_2^{-1 - \theta_0}
(-1 + v_1^{-\theta_0} + v_2^{-\theta_0})^{-2 - 1/\theta_0}$. -/
noncomputable def claytonCopulaDensityPaper (θ₀ v₁ v₂ : ℝ) : ℝ :=
  (1 + θ₀) * v₁ ^ (-1 - θ₀) * v₂ ^ (-1 - θ₀) *
    (-1 + v₁ ^ (-θ₀) + v₂ ^ (-θ₀)) ^ (-2 - 1 / θ₀)

/-- Definitional unfolding of `claytonCopulaDensityPaper`. -/
theorem claytonCopulaDensityPaper_def (θ₀ v₁ v₂ : ℝ) :
    claytonCopulaDensityPaper θ₀ v₁ v₂ =
      (1 + θ₀) * v₁ ^ (-1 - θ₀) * v₂ ^ (-1 - θ₀) *
        (-1 + v₁ ^ (-θ₀) + v₂ ^ (-θ₀)) ^ (-2 - 1 / θ₀) := by
  unfold claytonCopulaDensityPaper; rfl

/-- Repaired Clayton copula density truncated to $0$ outside the strict Fréchet support
$-1 + v_1^{-\theta_0} + v_2^{-\theta_0} > 0$. -/
noncomputable def claytonCopulaDensity (θ₀ v₁ v₂ : ℝ) : ℝ :=
  if 0 < -1 + v₁ ^ (-θ₀) + v₂ ^ (-θ₀) then claytonCopulaDensityPaper θ₀ v₁ v₂ else 0

/-- Definitional unfolding of `claytonCopulaDensity`. -/
theorem claytonCopulaDensity_def (θ₀ v₁ v₂ : ℝ) :
    claytonCopulaDensity θ₀ v₁ v₂ =
      if 0 < -1 + v₁ ^ (-θ₀) + v₂ ^ (-θ₀) then claytonCopulaDensityPaper θ₀ v₁ v₂ else 0 := by
  unfold claytonCopulaDensity; rfl

/-- For $\theta_0 > 0$ and $v_1, v_2 \in (0, 1]$,
$-1 + v_1^{-\theta_0} + v_2^{-\theta_0} \ge 1 > 0$, so `claytonCopulaDensity` agrees with
`claytonCopulaDensityPaper` and is strictly positive. -/
theorem claytonCopulaDensity_eq_paper_of_pos {θ₀ v₁ v₂ : ℝ} (hθ₀ : 0 < θ₀)
    (hv₁ : v₁ ∈ Set.Ioc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Ioc (0 : ℝ) 1) :
    claytonCopulaDensity θ₀ v₁ v₂ = claytonCopulaDensityPaper θ₀ v₁ v₂ ∧
      0 < claytonCopulaDensity θ₀ v₁ v₂ := by
  have hv₁_ge : 1 ≤ v₁ ^ (-θ₀) := by
    simpa using Real.rpow_le_rpow_of_nonpos hv₁.1 hv₁.2 (neg_nonpos.mpr hθ₀.le)
  have hv₂_ge : 1 ≤ v₂ ^ (-θ₀) := by
    simpa using Real.rpow_le_rpow_of_nonpos hv₂.1 hv₂.2 (neg_nonpos.mpr hθ₀.le)
  have hbase : 0 < -1 + v₁ ^ (-θ₀) + v₂ ^ (-θ₀) := by linarith
  have heq : claytonCopulaDensity θ₀ v₁ v₂ = claytonCopulaDensityPaper θ₀ v₁ v₂ := by
    rw [claytonCopulaDensity_def]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hbase)
  refine ⟨heq, ?_⟩
  rw [heq, claytonCopulaDensityPaper_def]
  have h1 : 0 < 1 + θ₀ := by linarith
  have h2 : 0 < v₁ ^ (-1 - θ₀) := Real.rpow_pos_of_pos hv₁.1 _
  have h3 : 0 < v₂ ^ (-1 - θ₀) := Real.rpow_pos_of_pos hv₂.1 _
  have h4 : 0 < (-1 + v₁ ^ (-θ₀) + v₂ ^ (-θ₀)) ^ (-2 - 1 / θ₀) :=
    Real.rpow_pos_of_pos hbase _
  positivity

/-- Nonnegativity of the repaired `claytonCopulaDensity` for all $\theta_0 \ge -1$
($\theta_0 \ne 0$) and $v_1, v_2 \ge 0$. -/
theorem claytonCopulaDensity_nonneg {θ₀ v₁ v₂ : ℝ} (hθ₀ : -1 ≤ θ₀)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    0 ≤ claytonCopulaDensity θ₀ v₁ v₂ := by
  rw [claytonCopulaDensity_def]
  split_ifs with hbase
  · rw [claytonCopulaDensityPaper_def]
    have h1 : 0 ≤ 1 + θ₀ := by linarith
    have h2 : 0 ≤ v₁ ^ (-1 - θ₀) := Real.rpow_nonneg hv₁ _
    have h3 : 0 ≤ v₂ ^ (-1 - θ₀) := Real.rpow_nonneg hv₂ _
    have h4 : 0 ≤ (-1 + v₁ ^ (-θ₀) + v₂ ^ (-θ₀)) ^ (-2 - 1 / θ₀) :=
      Real.rpow_nonneg hbase.le _
    positivity
  · exact le_rfl

/-- Bridge to `ProbabilityTheory.Copula.clayton`: for $\theta_0 > 0$ and $(u, v) \in (0, 1)^2$, the
mixed second partial derivative $\frac{\partial^2}{\partial v \, \partial u} C_{\mathrm{Cl},
\theta_0}(u, v)$ equals `claytonCopulaDensity θ₀ u v`. -/
theorem hasDerivAt_clayton_density {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    let d₁ : ℝ → ℝ := fun y ↦ u ^ (-θ₀ - 1) * (u ^ (-θ₀) + y ^ (-θ₀) - 1) ^ (-1 / θ₀ - 1)
    (∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x ↦ (Copula.clayton θ₀ hθ₀
        (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y) : ℝ)) (d₁ y) u) ∧
      HasDerivAt d₁ (claytonCopulaDensity θ₀ u v) v := by
  intro d₁
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · have hy_ge : 1 ≤ y ^ (-θ₀) := by
      simpa using Real.rpow_le_rpow_of_nonpos hy.1 hy.2.le (neg_nonpos.mpr hθ₀.le)
    have hbase : 0 < u ^ (-θ₀) + y ^ (-θ₀) - 1 := by
      have hu_pos : 0 < u ^ (-θ₀) := Real.rpow_pos_of_pos hu.1 _
      linarith
    have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (-θ₀)) ((-θ₀) * u ^ (-θ₀ - 1)) u := by
      simpa using Real.hasDerivAt_rpow_const (p := -θ₀) (Or.inl hu.1.ne')
    have hd_inner : HasDerivAt (fun x : ℝ ↦ x ^ (-θ₀) + y ^ (-θ₀) - 1)
        ((-θ₀) * u ^ (-θ₀ - 1)) u := by
      simpa using (hd_pow.add_const (y ^ (-θ₀))).sub_const 1
    have hd_outer : HasDerivAt (fun z : ℝ ↦ z ^ (-1 / θ₀))
        ((-1 / θ₀) * (u ^ (-θ₀) + y ^ (-θ₀) - 1) ^ (-1 / θ₀ - 1))
        (u ^ (-θ₀) + y ^ (-θ₀) - 1) := by
      simpa using Real.hasDerivAt_rpow_const (p := -1 / θ₀) (Or.inl hbase.ne')
    have hd_raw : HasDerivAt (fun x : ℝ ↦ (x ^ (-θ₀) + y ^ (-θ₀) - 1) ^ (-1 / θ₀))
        (d₁ y) u := by
      refine (hd_outer.comp u hd_inner).congr_deriv ?_
      have hmul : (-1 / θ₀) * (-θ₀) = 1 := by field_simp [hθ₀.ne']
      calc (-1 / θ₀) * (u ^ (-θ₀) + y ^ (-θ₀) - 1) ^ (-1 / θ₀ - 1) * ((-θ₀) * u ^ (-θ₀ - 1))
          = ((-1 / θ₀) * (-θ₀)) *
              (u ^ (-θ₀ - 1) * (u ^ (-θ₀) + y ^ (-θ₀) - 1) ^ (-1 / θ₀ - 1)) := by
              ring
        _ = u ^ (-θ₀ - 1) * (u ^ (-θ₀) + y ^ (-θ₀) - 1) ^ (-1 / θ₀ - 1) := by rw [hmul, one_mul]
    refine hd_raw.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    have hx_proj : Set.projIcc 0 1 zero_le_one x = ⟨x, hx.1.le, hx.2.le⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩
    have hy_proj : Set.projIcc 0 1 zero_le_one y = ⟨y, hy.1.le, hy.2.le⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨hy.1.le, hy.2.le⟩
    rw [hx_proj, hy_proj, Copula.clayton_apply_of_pos hθ₀ hx.1 hy.1]
  · have hv_ge : 1 ≤ v ^ (-θ₀) := by
      simpa using Real.rpow_le_rpow_of_nonpos hv.1 hv.2.le (neg_nonpos.mpr hθ₀.le)
    have hbase : 0 < u ^ (-θ₀) + v ^ (-θ₀) - 1 := by
      have hu_pos : 0 < u ^ (-θ₀) := Real.rpow_pos_of_pos hu.1 _
      linarith
    have hd_pow : HasDerivAt (fun y : ℝ ↦ y ^ (-θ₀)) ((-θ₀) * v ^ (-θ₀ - 1)) v := by
      simpa using Real.hasDerivAt_rpow_const (p := -θ₀) (Or.inl hv.1.ne')
    have hd_inner : HasDerivAt (fun y : ℝ ↦ u ^ (-θ₀) + y ^ (-θ₀) - 1)
        ((-θ₀) * v ^ (-θ₀ - 1)) v := by
      simpa using ((hasDerivAt_const v (u ^ (-θ₀))).add hd_pow).sub_const 1
    have hd_outer : HasDerivAt (fun z : ℝ ↦ z ^ (-1 / θ₀ - 1))
        ((-1 / θ₀ - 1) * (u ^ (-θ₀) + v ^ (-θ₀) - 1) ^ (-1 / θ₀ - 1 - 1))
        (u ^ (-θ₀) + v ^ (-θ₀) - 1) := by
      simpa using Real.hasDerivAt_rpow_const (p := -1 / θ₀ - 1) (Or.inl hbase.ne')
    have hd_prod : HasDerivAt d₁
        (u ^ (-θ₀ - 1) * ((-1 / θ₀ - 1) * (u ^ (-θ₀) + v ^ (-θ₀) - 1) ^ (-1 / θ₀ - 1 - 1) *
          ((-θ₀) * v ^ (-θ₀ - 1)))) v :=
      (hd_outer.comp v hd_inner).const_mul (u ^ (-θ₀ - 1))
    convert hd_prod using 1
    rw [(claytonCopulaDensity_eq_paper_of_pos hθ₀ ⟨hu.1, hu.2.le⟩ ⟨hv.1, hv.2.le⟩).1,
      claytonCopulaDensityPaper_def]
    have hcoeff : (-1 / θ₀ - 1) * (-θ₀) = 1 + θ₀ := by
      field_simp [hθ₀.ne']
      ring
    have hexp : -θ₀ - 1 = -1 - θ₀ := by ring
    have hexp_z : -1 / θ₀ - 1 - 1 = -2 - 1 / θ₀ := by ring
    have hbase_eq : u ^ (-θ₀) + v ^ (-θ₀) - 1 = -1 + u ^ (-θ₀) + v ^ (-θ₀) := by ring
    rw [hexp, hexp_z, hbase_eq]
    calc (1 + θ₀) * u ^ (-1 - θ₀) * v ^ (-1 - θ₀) *
            (-1 + u ^ (-θ₀) + v ^ (-θ₀)) ^ (-2 - 1 / θ₀)
        = u ^ (-1 - θ₀) * (((-1 / θ₀ - 1) * (-θ₀)) * v ^ (-1 - θ₀) *
            (-1 + u ^ (-θ₀) + v ^ (-θ₀)) ^ (-2 - 1 / θ₀)) := by
            rw [hcoeff]; ring
      _ = u ^ (-1 - θ₀) * ((-1 / θ₀ - 1) *
            (-1 + u ^ (-θ₀) + v ^ (-θ₀)) ^ (-2 - 1 / θ₀) * ((-θ₀) * v ^ (-1 - θ₀))) := by
            ring

private lemma rpow_one_twentyseventh_one_third :
    ((1 / 27 : ℝ)) ^ (1 / 3 : ℝ) = 1 / 3 := by
  have h27 : (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h27, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

private lemma rpow_one_twentyseventh_neg_two_thirds :
    ((1 / 27 : ℝ)) ^ (-2 / 3 : ℝ) = 9 := by
  have h27 : (1 / 27 : ℝ) = (1 / 3 : ℝ) ^ (3 : ℝ) := by norm_num
  rw [h27, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

/-- **Source erratum counterexample**: for $\theta_0 = -1/3 \in [-1, 0) \setminus \{0\}$ and
$v_1 = v_2 = 1/27 \in (0, 1)$, the unclipped Clayton density formula `claytonCopulaDensityPaper`
evaluates to $-18 < 0$, whereas the truncated `claytonCopulaDensity` vanishes. -/
theorem claytonCopulaDensityPaper_neg_counterexample :
    (-1 / 3 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 ∧ (-1 / 3 : ℝ) ≠ 0 ∧
      (1 / 27 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      claytonCopulaDensityPaper (-1 / 3 : ℝ) (1 / 27 : ℝ) (1 / 27 : ℝ) = -18 ∧
      claytonCopulaDensityPaper (-1 / 3 : ℝ) (1 / 27 : ℝ) (1 / 27 : ℝ) < 0 ∧
      claytonCopulaDensity (-1 / 3 : ℝ) (1 / 27 : ℝ) (1 / 27 : ℝ) = 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [claytonCopulaDensityPaper_def]
    have he1 : (-1 - (-1 / 3 : ℝ)) = -2 / 3 := by norm_num
    have he2 : -(-1 / 3 : ℝ) = 1 / 3 := by norm_num
    have he3 : (-2 - 1 / (-1 / 3 : ℝ)) = 1 := by norm_num
    rw [he1, he2, he3, rpow_one_twentyseventh_neg_two_thirds, rpow_one_twentyseventh_one_third]
    norm_num
  · rw [claytonCopulaDensityPaper_def]
    have he1 : (-1 - (-1 / 3 : ℝ)) = -2 / 3 := by norm_num
    have he2 : -(-1 / 3 : ℝ) = 1 / 3 := by norm_num
    have he3 : (-2 - 1 / (-1 / 3 : ℝ)) = 1 := by norm_num
    rw [he1, he2, he3, rpow_one_twentyseventh_neg_two_thirds, rpow_one_twentyseventh_one_third]
    norm_num
  · rw [claytonCopulaDensity_def]
    have he2 : -(-1 / 3 : ℝ) = 1 / 3 := by norm_num
    rw [he2, rpow_one_twentyseventh_one_third]
    norm_num

/-! ### 3. Sklar Joint Density and Four-Threshold Binary Quantizers -/

/-- Bivariate Sklar joint probability density
$p(y_1, y_2 \mid \theta) = c(F_1(y_1 \mid \theta_1), F_2(y_2 \mid \theta_2) \mid \theta_0)
p_1(y_1 \mid \theta_1) p_2(y_2 \mid \theta_2)$ for parameter vector
$\theta = (\theta_0, \theta_1, \theta_2) \in \mathbb{R}^3$ and two-sensor observation
$y = (y_1, y_2) \in \mathbb{R}^1 \times \mathbb{R}^1$. -/
noncomputable def cfarJointDensity (θ : EuclideanSpace ℝ (Fin 3))
    (y : SensorSpace 2 (fun _ ↦ 1)) : ℝ :=
  claytonCopulaDensity (θ 0) (cfarGammaCdf (θ 1) (y 0 0)) (cfarGammaCdf (θ 2) (y 1 0)) *
    cfarGammaPdf (θ 1) (y 0 0) * cfarGammaPdf (θ 2) (y 1 0)

/-- Definitional unfolding of `cfarJointDensity`. -/
theorem cfarJointDensity_def (θ : EuclideanSpace ℝ (Fin 3))
    (y : SensorSpace 2 (fun _ ↦ 1)) :
    cfarJointDensity θ y =
      claytonCopulaDensity (θ 0) (cfarGammaCdf (θ 1) (y 0 0)) (cfarGammaCdf (θ 2) (y 1 0)) *
        cfarGammaPdf (θ 1) (y 0 0) * cfarGammaPdf (θ 2) (y 1 0) := by
  unfold cfarJointDensity; rfl

/-- On the positive orthant $y_1 > 0, y_2 > 0$ with $\theta_0, \theta_1, \theta_2 > 0$,
`cfarJointDensity` agrees with the unclipped paper formula and is strictly positive. -/
theorem cfarJointDensity_eq_paper_and_pos {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ₀ : 0 < θ 0) (hθ₁ : 0 < θ 1) (hθ₂ : 0 < θ 2)
    {y : SensorSpace 2 (fun _ ↦ 1)} (hy₀ : 0 < y 0 0) (hy₁ : 0 < y 1 0) :
    cfarJointDensity θ y =
      claytonCopulaDensityPaper (θ 0)
        (cfarGammaCdf (θ 1) (y 0 0)) (cfarGammaCdf (θ 2) (y 1 0)) *
        cfarGammaPdf (θ 1) (y 0 0) * cfarGammaPdf (θ 2) (y 1 0) ∧
      0 < cfarJointDensity θ y := by
  have hc₁ := cfarGammaCdf_mem_Ioo_of_pos hθ₁ hy₀
  have hc₂ := cfarGammaCdf_mem_Ioo_of_pos hθ₂ hy₁
  have hcop := claytonCopulaDensity_eq_paper_of_pos hθ₀ ⟨hc₁.1, hc₁.2.le⟩ ⟨hc₂.1, hc₂.2.le⟩
  refine ⟨?_, ?_⟩
  · rw [cfarJointDensity_def, hcop.1]
  · rw [cfarJointDensity_def]
    have hp₁ := cfarGammaPdf_pos hθ₁ hy₀
    have hp₂ := cfarGammaPdf_pos hθ₂ hy₁
    have hcop_pos := hcop.2
    positivity

/-- Nonnegativity of `cfarJointDensity` everywhere on `SensorSpace 2 (fun _ ↦ 1)` for
$\theta_0 \ge -1$ and $\theta_1, \theta_2 > 0$. -/
theorem cfarJointDensity_nonneg {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ₀ : -1 ≤ θ 0) (hθ₁ : 0 < θ 1) (hθ₂ : 0 < θ 2)
    (y : SensorSpace 2 (fun _ ↦ 1)) :
    0 ≤ cfarJointDensity θ y := by
  rw [cfarJointDensity_def]
  have hcop := claytonCopulaDensity_nonneg hθ₀
    (cfarGammaCdf_nonneg (θ 1) (y 0 0)) (cfarGammaCdf_nonneg (θ 2) (y 1 0))
  have hp₁ := cfarGammaPdf_nonneg hθ₁ (y 0 0)
  have hp₂ := cfarGammaPdf_nonneg hθ₂ (y 1 0)
  positivity

/-- Single-threshold $1$-bit quantizer $I[x - c] = \mathbf{1}_{\{x \ge c\}} \in \{0, 1\}$. -/
noncomputable def thresholdBit (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : Fin 2 :=
  if c ≤ x 0 then 1 else 0

/-- Definitional unfolding of `thresholdBit`. -/
theorem thresholdBit_def (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    thresholdBit c x = if c ≤ x 0 then 1 else 0 := by
  unfold thresholdBit; rfl

/-- Characterization of `thresholdBit c x = 1`. -/
@[simp, grind =]
theorem thresholdBit_eq_one_iff (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    thresholdBit c x = 1 ↔ c ≤ x 0 := by
  rw [thresholdBit_def]
  split_ifs with h <;> simp [h]

/-- Characterization of `thresholdBit c x = 0`. -/
@[simp, grind =]
theorem thresholdBit_eq_zero_iff (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    thresholdBit c x = 0 ↔ x 0 < c := by
  rw [thresholdBit_def]
  split_ifs with h <;> simp [h, not_le.mp]

/-- Every single-threshold quantizer `thresholdBit c` is Borel measurable. -/
theorem measurable_thresholdBit (c : ℝ) : Measurable (thresholdBit c) := by
  have hcoord : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (continuous_apply 0).measurable.comp (EuclideanSpace.equiv (Fin 1) ℝ).continuous.measurable
  exact measurable_const.ite (measurableSet_le measurable_const hcoord) measurable_const

/-- Uniformly spaced threshold levels $25, 20, 15, 10 \in [10, 25]$ for the $J = 4$ quantizer
groups in `\label{sec_5}`. -/
def cfarQuantizerThresholds : Fin 4 → ℝ
  | 0 => 25
  | 1 => 20
  | 2 => 15
  | 3 => 10

/-- Evaluation of `cfarQuantizerThresholds` at index `0`. -/
@[simp] theorem cfarQuantizerThresholds_zero : cfarQuantizerThresholds 0 = 25 := by
  unfold cfarQuantizerThresholds; rfl

/-- Evaluation of `cfarQuantizerThresholds` at index `1`. -/
@[simp] theorem cfarQuantizerThresholds_one : cfarQuantizerThresholds 1 = 20 := by
  unfold cfarQuantizerThresholds; rfl

/-- Evaluation of `cfarQuantizerThresholds` at index `2`. -/
@[simp] theorem cfarQuantizerThresholds_two : cfarQuantizerThresholds 2 = 15 := by
  unfold cfarQuantizerThresholds; rfl

/-- Evaluation of `cfarQuantizerThresholds` at index `3`. -/
@[simp] theorem cfarQuantizerThresholds_three : cfarQuantizerThresholds 3 = 10 := by
  unfold cfarQuantizerThresholds; rfl

/-- All four quantizer thresholds lie in the prior interval $[10, 25]$. -/
theorem cfarQuantizerThresholds_mem_Icc (j : Fin 4) :
    cfarQuantizerThresholds j ∈ Set.Icc (10 : ℝ) 25 := by
  fin_cases j <;> simp <;> norm_num

/-- The four quantizer thresholds are strictly decreasing: $25 > 20 > 15 > 10$. -/
theorem cfarQuantizerThresholds_strictAnti : StrictAnti cfarQuantizerThresholds := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- The $j$-th two-sensor binary quantizer profile
$I^{(j)}(y) = (I[y_1 - c_j], I[y_2 - c_j])$ for $j \in \{0, 1, 2, 3\}$. -/
noncomputable def cfarQuantizer (j : Fin 4) : QuantizerProfile 2 (fun _ ↦ 1) :=
  fun _ ↦ thresholdBit (cfarQuantizerThresholds j)

/-- Definitional unfolding of `cfarQuantizer`. -/
theorem cfarQuantizer_def (j : Fin 4) :
    cfarQuantizer j = fun _ ↦ thresholdBit (cfarQuantizerThresholds j) := by
  unfold cfarQuantizer; rfl

/-- Sensor evaluation of `cfarQuantizer`. -/
@[simp, grind =]
theorem cfarQuantizer_apply (j : Fin 4) (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    cfarQuantizer j i x = thresholdBit (cfarQuantizerThresholds j) x := by
  unfold cfarQuantizer; rfl

/-- Each sensor map in `cfarQuantizer j` is Borel measurable. -/
theorem measurable_cfarQuantizer (j : Fin 4) (i : Fin 2) :
    Measurable (cfarQuantizer j i) :=
  measurable_thresholdBit (cfarQuantizerThresholds j)

/-- Every quantization cell $\Xi_u^{(j)}$ of `cfarQuantizer j` is Borel measurable. -/
theorem measurableSet_quantizationCell_cfarQuantizer (j : Fin 4) (u : Fin 2 → Fin 2) :
    MeasurableSet (quantizationCell (cfarQuantizer j) u) :=
  measurableSet_quantizationCell (measurable_cfarQuantizer j) u

/-- Explicit half-line characterization of the quantization cell $\Xi_u^{(j)}$: sensor `i` lies in
$[c_j, \infty)$ when $u_i = 1$ and in $(-\infty, c_j)$ when $u_i = 0$. -/
theorem mem_quantizationCell_cfarQuantizer_iff (j : Fin 4) (u : Fin 2 → Fin 2)
    (y : SensorSpace 2 (fun _ ↦ 1)) :
    y ∈ quantizationCell (cfarQuantizer j) u ↔
      ∀ i : Fin 2, y i 0 ∈
        if u i = 1 then Set.Ici (cfarQuantizerThresholds j)
        else Set.Iio (cfarQuantizerThresholds j) := by
  rw [mem_quantizationCell_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [jointQuantizer_apply, cfarQuantizer_apply]
  match u i with
  | 0 => simp
  | 1 => simp

/-- Nonnegativity of the induced quantized PMF $f_U^{(j)}(u \mid \theta)$ for every quantizer group
$j \in \{0, 1, 2, 3\}$ and codeword $u \in \{0, 1\}^2$. -/
theorem quantizedPmf_cfar_nonneg {θ : EuclideanSpace ℝ (Fin 3)}
    (hθ₀ : -1 ≤ θ 0) (hθ₁ : 0 < θ 1) (hθ₂ : 0 < θ 2)
    (j : Fin 4) (u : Fin 2 → Fin 2) :
    0 ≤ quantizedPmf cfarJointDensity (cfarQuantizer j) θ u :=
  quantizedPmf_nonneg (cfarQuantizer j) (cfarJointDensity_nonneg hθ₀ hθ₁ hθ₂) u

/-- Equal group sample weight $\omega_j = N_j / N = (N / 4) / N$ across the $J = 4$ quantizer
groups. -/
noncomputable def cfarSampleWeight (N : ℕ) (_j : Fin 4) : ℝ :=
  ((N : ℝ) / 4) / (N : ℝ)

/-- Definitional unfolding of `cfarSampleWeight`. -/
theorem cfarSampleWeight_def (N : ℕ) (j : Fin 4) :
    cfarSampleWeight N j = ((N : ℝ) / 4) / (N : ℝ) := by
  unfold cfarSampleWeight; rfl

/-- For any nonzero total sample budget $N \neq 0$, each of the four quantizer groups receives
weight $\omega_j = 1 / 4$. -/
theorem cfarSampleWeight_eq_quarter {N : ℕ} (hN : N ≠ 0) (j : Fin 4) :
    cfarSampleWeight N j = 1 / 4 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [cfarSampleWeight_def]
  field_simp

/-- The four equal group weights sum to $1$ whenever $N \neq 0$. -/
theorem sum_cfarSampleWeight {N : ℕ} (hN : N ≠ 0) :
    ∑ j : Fin 4, cfarSampleWeight N j = 1 := by
  simp_rw [cfarSampleWeight_eq_quarter hN]
  norm_num

/-- Under equal allocation $N_1 = N_2 = N_3 = N_4 = N / 4$ ($N \neq 0$), the weighted Fisher
information matrix reduces to the uniform $1/4$-weighted combination across the four quantizers. -/
theorem weightedFisherMatrix_cfarSampleWeight_eq {d N : ℕ} (hN : N ≠ 0)
    (I_mat : Fin 4 → Matrix (Fin d) (Fin d) ℝ) :
    weightedFisherMatrix (cfarSampleWeight N) I_mat =
      weightedFisherMatrix (fun _ : Fin 4 ↦ 1 / 4) I_mat := by
  ext a b
  simp [cfarSampleWeight_eq_quarter hN]

/-- Positive definiteness of the four-quantizer CFAR weighted Fisher information matrix whenever
each quantizer's Fisher matrix is positive semidefinite and at least one quantizer $j_0 \in \{0, 1,
2, 3\}$ yields a positive definite Fisher matrix. -/
theorem weightedFisherMatrix_cfar_posDef {N : ℕ} (hN : N ≠ 0)
    {I_mat : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hI_psd : ∀ j : Fin 4, (I_mat j).PosSemidef)
    {j₀ : Fin 4} (hI_pd : (I_mat j₀).PosDef) :
    (weightedFisherMatrix (cfarSampleWeight N) I_mat).PosDef :=
  weightedFisherMatrix_posDef
    (fun j ↦ by rw [cfarSampleWeight_eq_quarter hN]; norm_num)
    hI_psd
    (by rw [cfarSampleWeight_eq_quarter hN]; norm_num)
    hI_pd

/-- Positive definiteness of the four-quantizer CFAR weighted Fisher information matrix evaluated
directly on the quantized PMFs $f_U^{(j)}(u \mid \theta) = \int_{\Xi_u^{(j)}} p(y \mid \theta)\,dy$
induced by `cfarJointDensity` and `cfarQuantizer`. -/
theorem weightedFisherMatrix_cfar_quantized_posDef {N : ℕ} (hN : N ≠ 0)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ₀ : -1 ≤ θ 0) (hθ₁ : 0 < θ 1) (hθ₂ : 0 < θ 2)
    {j₀ : Fin 4}
    (hI_pd : (discreteFisherMatrix (quantizedPmf cfarJointDensity (cfarQuantizer j₀)) θ).PosDef) :
    (weightedFisherMatrix (cfarSampleWeight N)
      (fun j ↦ discreteFisherMatrix (quantizedPmf cfarJointDensity (cfarQuantizer j)) θ)).PosDef :=
  weightedFisherMatrix_cfar_posDef hN
    (fun j ↦ discreteFisherMatrix_posSemidef (quantizedPmf_cfar_nonneg hθ₀ hθ₁ hθ₂ j)) hI_pd

end Papers.arxiv_1208_4161
