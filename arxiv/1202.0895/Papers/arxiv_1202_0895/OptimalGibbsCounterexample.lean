module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Photios A. Stavrou, Charalambos D.
   Charalambous, Christos K. Kourtellaris, "Causal Rate Distortion Function on Abstract
   Alphabets: Optimal Reconstruction and Properties", arXiv:1202.0895 (v1),
   https://arxiv.org/abs/1202.0895. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1202_0895.OptimalKernel

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Faithful Gibbs Eq. (14)–(15) Formulation and Disproof of Theorem 4.3 (`th6`)

This module formalizes Equations (14)–(15) (`ex14`, `ex15`) from Section 4.1 of
Stavrou, Charalambous, and Kourtellaris (`arXiv:1202.0895v1`) and constructs an explicit
counterexample refuting Theorem 4.3 (`th6`) in its unguarded myopic form:

* **Eq. (14)–(15) definitions**: `snocPast`, `gibbsPartitionFn`, `gibbsStepKernel`,
  `IsGibbsCausalKernelSeq`, `causalPrefixPastKernel`, and `gibbsRateDistortionRHS`.
* **Counterexample (`optimalKernel_th6_false`)**: On the stationary homogeneous binary constant
  source $X_0 = X_1 \sim \mathrm{Bern}(1/2)$ (`th6Source`) with single-letter Hamming distortion
  (`th6Distortion`) at horizon $n = 1$ and $D = 1/5$, we compute
  $R_{0,1}^c(1/5) = \frac{13}{10}\log 2 - \frac{1}{2}\log 5 > 0$, show that the unique
  Lagrangian dual slope is $s^* = -\log 2$, and prove that **every** causal kernel sequence of
  the uncoupled Eq. (14) Gibbs form has causal Lagrangian strictly exceeding
  $R_{0,1}^c(1/5)$ (by at least $\frac{1}{2}\log(4/3) - \frac{1}{30}\log 2 - R_{0,1}^c(1/5) > 0$).
  By contrast, the true optimum `(BSC(1/5), δ_{y_0})` achieves $R_{0,1}^c(1/5)$ and even satisfies
  Assumption 4.1 (`IsStationaryCausalSeq`).

The positive backward Bellman dynamic programming repair is proved in
`Papers.arxiv_1202_0895.BellmanOptimal`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1202_0895

section GibbsEq14

variable {𝒳 𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒳 t)] [∀ t, MeasurableSpace (𝒴 t)]

/-- Append a current symbol $y_i \in \mathcal{Y}_i$ to a past trajectory
$y^{i-1} \in \mathcal{Y}_{0,i-1}$ to obtain $y^i \in \mathcal{Y}_{0,i}$. -/
def snocPast {𝒴 : ℕ → Type*} {i : ℕ} (yPrev : PastSpace 𝒴 i) (yᵢ : 𝒴 i) :
    PrefixSpace 𝒴 i :=
  Fin.snoc (α := fun k : Fin (i + 1) => 𝒴 k.val) yPrev yᵢ

@[simp]
theorem snocPast_apply_castSucc {𝒴 : ℕ → Type*} {i : ℕ}
    (yPrev : PastSpace 𝒴 i) (yᵢ : 𝒴 i) (k : Fin i) :
    snocPast yPrev yᵢ k.castSucc = yPrev k := by
  unfold snocPast
  exact Fin.snoc_castSucc (α := fun j : Fin (i + 1) => 𝒴 j.val) yᵢ yPrev k

@[simp]
theorem snocPast_apply_last {𝒴 : ℕ → Type*} {i : ℕ}
    (yPrev : PastSpace 𝒴 i) (yᵢ : 𝒴 i) :
    snocPast yPrev yᵢ (Fin.last i) = yᵢ := by
  unfold snocPast
  exact Fin.snoc_last (α := fun j : Fin (i + 1) => 𝒴 j.val) yᵢ yPrev

theorem measurable_snocPast {𝒴 : ℕ → Type*} [∀ t, MeasurableSpace (𝒴 t)] {i : ℕ} :
    Measurable (Function.uncurry (snocPast (𝒴 := 𝒴) (i := i))) := by
  refine Measurable.of_eval fun k => ?_
  refine Fin.lastCases ?_ ?_ k
  · simp only [Function.uncurry_def, snocPast_apply_last]
    exact measurable_snd
  · intro j
    simp only [Function.uncurry_def, snocPast_apply_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Step-$i$ Gibbs partition integral
$Z_i(y^{i-1}, x^i) = \int_{\mathcal{Y}_i} e^{s \rho_i(x^i, y^i)} \nu_i(dy_i; y^{i-1})$
appearing in Eq. (14)–(15). -/
noncomputable def gibbsPartitionFn {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (i : Fin (n + 1)) (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) : ℝ :=
  ∫ yᵢ : 𝒴 i.val, Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ)) ∂(ν i p.1)

omit [∀ t, MeasurableSpace (𝒳 t)] in
theorem gibbsPartitionFn_def {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (i : Fin (n + 1)) (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) :
    gibbsPartitionFn ρ s ν i p =
      ∫ yᵢ : 𝒴 i.val, Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ)) ∂(ν i p.1) := by
  unfold gibbsPartitionFn; rfl

theorem gibbsPartitionFn_pos_and_le_one {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)]
    (i : Fin (n + 1)) (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) :
    0 < gibbsPartitionFn ρ s ν i p ∧ gibbsPartitionFn ρ s ν i p ≤ 1 := by
  have : IsProbabilityMeasure (ν i p.1) := (hν i).isProbabilityMeasure p.1
  let f : 𝒴 i.val → ℝ := fun yᵢ => Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ))
  have hf_meas : Measurable f := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    exact (hρ_meas i).comp (measurable_const.prodMk
      (measurable_snocPast.comp (measurable_const.prodMk measurable_id)))
  have hf_le1 : ∀ yᵢ, f yᵢ ≤ 1 := fun yᵢ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs (hρ_nonneg i _ _))
  have hf_int : Integrable f (ν i p.1) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun yᵢ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hf_le1 yᵢ)
  refine ⟨MeasureTheory.integral_exp_pos hf_int, ?_⟩
  calc gibbsPartitionFn ρ s ν i p
      = ∫ yᵢ, f yᵢ ∂(ν i p.1) := gibbsPartitionFn_def ρ s ν i p
    _ ≤ ∫ _yᵢ : 𝒴 i.val, (1 : ℝ) ∂(ν i p.1) :=
          integral_mono hf_int (integrable_const _) hf_le1
    _ = 1 := by simp [probReal_univ]

theorem measurable_gibbsPartitionFn {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1)) :
    Measurable (gibbsPartitionFn ρ s ν i) := by
  let g : (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) × 𝒴 i.val → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (Real.exp (s * ρ i q.1.2 (snocPast q.1.1 q.2)))
  have hg_meas : Measurable g :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul ((hρ_meas i).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snocPast.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))).ennreal_ofReal)
  let η : Kernel (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) (𝒴 i.val) :=
    (ν i).comap Prod.fst measurable_fst
  have hη : IsSFiniteKernel η := by dsimp only [η]; infer_instance
  have hlint_meas : Measurable fun p => ∫⁻ yᵢ, g (p, yᵢ) ∂(η p) :=
    Measurable.lintegral_kernel_prod_right hg_meas
  have h_eq : gibbsPartitionFn ρ s ν i = fun p => (∫⁻ yᵢ, g (p, yᵢ) ∂(η p)).toReal := by
    ext p
    have : IsProbabilityMeasure (ν i p.1) := (hν i).isProbabilityMeasure p.1
    have hf_meas : Measurable (fun yᵢ => Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ))) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul ((hρ_meas i).comp
        (measurable_const.prodMk (measurable_snocPast.comp
          (measurable_const.prodMk measurable_id)))))
    have hf_int : Integrable (fun yᵢ => Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ))) (ν i p.1) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun yᵢ => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs (hρ_nonneg i _ _)))
    rw [gibbsPartitionFn_def, Kernel.comap_apply,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall fun yᵢ =>
        (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun yᵢ => (Real.exp_pos _).le)]
  rw [h_eq]
  exact hlint_meas.ennreal_toReal

/-- Normalized Eq. (14) Gibbs transition density kernel
$q_i(dy_i; y^{i-1}, x^i) = \frac{e^{s \rho_i(x^i, y^i)} \nu_i(dy_i; y^{i-1})}{Z_i(y^{i-1}, x^i)}$.
-/
noncomputable def gibbsStepKernel {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1)) :
    Kernel (PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) (𝒴 i.val) :=
  ((ν i).comap Prod.fst measurable_fst).withDensity fun p yᵢ =>
    ENNReal.ofReal (Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ)) / gibbsPartitionFn ρ s ν i p)

theorem measurable_gibbsDensity {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1)) :
    Measurable (Function.uncurry fun p (yᵢ : 𝒴 i.val) =>
      ENNReal.ofReal
        (Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ)) / gibbsPartitionFn ρ s ν i p)) := by
  have hz_meas := measurable_gibbsPartitionFn ρ hρ_meas hρ_nonneg hs ν i
  refine ((Real.continuous_exp.measurable.comp (measurable_const.mul ((hρ_meas i).comp
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snocPast.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))).div
    (hz_meas.comp measurable_fst)).ennreal_ofReal

theorem gibbsStepKernel_apply {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1))
    (p : PastSpace 𝒴 i.val × PrefixSpace 𝒳 i.val) :
    gibbsStepKernel ρ s ν i p =
      (ν i p.1).withDensity fun yᵢ =>
        ENNReal.ofReal
          (Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ)) / gibbsPartitionFn ρ s ν i p) := by
  unfold gibbsStepKernel
  rw [Kernel.withDensity_apply _ (measurable_gibbsDensity ρ hρ_meas hρ_nonneg hs ν i) p,
    Kernel.comap_apply]

theorem isMarkovKernel_gibbsStepKernel {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n)
    (hρ_meas : ∀ i : Fin (n + 1), Measurable (Function.uncurry (ρ i)))
    (hρ_nonneg : ∀ i x y, 0 ≤ ρ i x y) {s : ℝ} (hs : s ≤ 0)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [hν : ∀ i, IsMarkovKernel (ν i)] (i : Fin (n + 1)) :
    IsMarkovKernel (gibbsStepKernel ρ s ν i) := by
  refine ⟨fun p => ⟨?_⟩⟩
  rw [gibbsStepKernel_apply ρ hρ_meas hρ_nonneg hs ν i p, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  have hz := (gibbsPartitionFn_pos_and_le_one ρ hρ_meas hρ_nonneg hs ν i p).1
  have : IsProbabilityMeasure (ν i p.1) := (hν i).isProbabilityMeasure p.1
  let f : 𝒴 i.val → ℝ := fun yᵢ => Real.exp (s * ρ i p.2 (snocPast p.1 yᵢ))
  have hf_meas : Measurable f := Real.continuous_exp.measurable.comp
    (measurable_const.mul ((hρ_meas i).comp (measurable_const.prodMk
      (measurable_snocPast.comp (measurable_const.prodMk measurable_id)))))
  have hf_int : Integrable f (ν i p.1) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun yᵢ => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs (hρ_nonneg i _ _)))
  have hdiv_int : Integrable (fun yᵢ => f yᵢ / gibbsPartitionFn ρ s ν i p) (ν i p.1) :=
    hf_int.div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int
    (Eventually.of_forall fun yᵢ => div_nonneg (Real.exp_pos _).le hz.le),
    integral_div, ← gibbsPartitionFn_def, div_self hz.ne', ENNReal.ofReal_one]

/-- **Equation (14)** (`ex14`): A causal kernel sequence `q` has the Eq. (14) Gibbs product form
with parameter `s` and reference causal marginals `ν`. -/
def IsGibbsCausalKernelSeq {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] (q : CausalKernelSeq 𝒳 𝒴 n) : Prop :=
  ∀ i p, q i p = gibbsStepKernel ρ s ν i p

theorem isGibbsCausalKernelSeq_def {n : ℕ} (ρ : DistortionSeq 𝒳 𝒴 n) (s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    [∀ i, IsMarkovKernel (ν i)] (q : CausalKernelSeq 𝒳 𝒴 n) :
    IsGibbsCausalKernelSeq ρ s ν q ↔ ∀ i p, q i p = gibbsStepKernel ρ s ν i p := by
  unfold IsGibbsCausalKernelSeq; rfl

/-- Past-output conditional kernel $x^i \mapsto \overrightarrow{q}_{0,i-1}(dy^{i-1}; x^{i-1})$
occurring in Eq. (15) (`ex15`). -/
noncomputable def causalPrefixPastKernel {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    (i : Fin (n + 1)) : Kernel (PrefixSpace 𝒳 i.val) (PastSpace 𝒴 i.val) :=
  match h : i.val with
  | 0 => Kernel.const (PrefixSpace 𝒳 0) (Measure.dirac (fun k : Fin 0 => Fin.elim0 k))
  | m + 1 =>
      have hm : m ≤ n := by omega
      (causalConvolveAux q m hm).comap (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev

theorem causalPrefixPastKernel_zero {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    (h0 : (0 : ℕ) < n + 1) :
    causalPrefixPastKernel q ⟨0, h0⟩ =
      Kernel.const (PrefixSpace 𝒳 0) (Measure.dirac (fun k : Fin 0 => Fin.elim0 k)) := by
  rfl

theorem causalPrefixPastKernel_succ {n m : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    (hm : m + 1 < n + 1) :
    causalPrefixPastKernel q ⟨m + 1, hm⟩ =
      (causalConvolveAux q m (Nat.le_of_succ_le (Nat.le_of_lt_succ hm))).comap
        (prefixPrev (𝒳 := 𝒳)) measurable_prefixPrev := by
  rfl

instance instIsMarkovKernel_causalPrefixPastKernel {n : ℕ} (q : CausalKernelSeq 𝒳 𝒴 n)
    [∀ i, IsMarkovKernel (q i)] (i : Fin (n + 1)) :
    IsMarkovKernel (causalPrefixPastKernel q i) := by
  rcases i with ⟨m, hm⟩
  cases m with
  | zero => rw [causalPrefixPastKernel_zero]; infer_instance
  | succ m => rw [causalPrefixPastKernel_succ]; infer_instance

/-- **Equation (15)** (`ex15`): The myopic Gibbs rate-distortion formula
$s D - \frac{1}{n+1} \sum_{i=0}^n \int \log Z_i(y^{i-1}, x^i)
\, \overrightarrow{q}^*_{0,i-1}(dy^{i-1}; x^{i-1}) \otimes \mu_{0,i}(dx^i)$. -/
noncomputable def gibbsRateDistortionRHS {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (q : CausalKernelSeq 𝒳 𝒴 n) : ℝ :=
  s * D - (∑ i : Fin (n + 1),
    ∫ z : PrefixSpace 𝒳 i.val × PastSpace 𝒴 i.val,
      Real.log (gibbsPartitionFn ρ s ν i (z.2, z.1))
      ∂((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))) ⊗ₘ
        (causalPrefixPastKernel q i))) / (n + 1 : ℝ)

theorem gibbsRateDistortionRHS_def {n : ℕ} (μ : Measure (PrefixSpace 𝒳 n))
    (ρ : DistortionSeq 𝒳 𝒴 n) (D s : ℝ)
    (ν : ∀ i : Fin (n + 1), Kernel (PastSpace 𝒴 i.val) (𝒴 i.val))
    (q : CausalKernelSeq 𝒳 𝒴 n) :
    gibbsRateDistortionRHS μ ρ D s ν q =
      s * D - (∑ i : Fin (n + 1),
        ∫ z : PrefixSpace 𝒳 i.val × PastSpace 𝒴 i.val,
          Real.log (gibbsPartitionFn ρ s ν i (z.2, z.1))
          ∂((μ.map (prefixTrunc (Nat.le_of_lt_succ i.isLt))) ⊗ₘ
            (causalPrefixPastKernel q i))) / (n + 1 : ℝ) := by
  unfold gibbsRateDistortionRHS; rfl

end GibbsEq14

section Th6Counterexample

private lemma klDiv_fintype_eq_ofReal_sum_log {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν = ENNReal.ofReal
      ((∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
        ν.real Set.univ - μ.real Set.univ) := by
  have hac_m : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs => by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx => hac x (measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs)
  rw [klDiv_of_ac_of_integrable hac_m Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite]
  have hsum : (∑ x : α, μ.real {x} • llr μ ν x) =
      ∑ x : α, μ.real {x} * Real.log (μ.real {x} / ν.real {x}) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [smul_eq_mul, llr]
    by_cases hνx : ν {x} = 0
    · simp [Measure.real, hac x hνx]
    · rw [Measure.rnDeriv_eq_measure_singleton_div hνx (measure_ne_top ν _), ENNReal.toReal_div]
      rfl
  rw [hsum]

/-- Constant fair-coin binary source $(X_0, X_1, \dots) = (X_0, X_0, \dots)$ with
$X_0 \sim \mathrm{Bern}(1/2)$. It satisfies `IsStationarySource` at every horizon. -/
private noncomputable def th6Source (n : ℕ) : Measure (PrefixSpace (fun _ => Bool) n) :=
  Measure.map (fun b : Bool => fun _ : Fin (n + 1) => b) InformationTheory.uniformBoolMeasure

private instance instIsProbabilityMeasure_th6Source (n : ℕ) :
    IsProbabilityMeasure (th6Source n) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete).aemeasurable).mpr inferInstance

private lemma th6Source_stationary : IsStationarySource th6Source := by
  rw [isStationarySource_def]
  refine ⟨?_, ?_⟩
  · rw [isProjectiveSource_def]
    intro n
    rw [th6Source, th6Source, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1; ext b k; simp [prefixPrev_apply]
  · intro n
    rw [th6Source, th6Source, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1; ext b k; simp [shiftPrefix_apply]

private lemma th6Source_one_singleton (x : PrefixSpace (fun _ => Bool) 1) :
    th6Source 1 {x} = if x 0 = x 1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [th6Source, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  by_cases hx : x 0 = x 1
  · have hpre : ((fun b : Bool => fun _ : Fin 2 => b) ⁻¹' {x}) = {x 0} := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h => congrFun h 0, fun hb => funext fun k => ?_⟩
      fin_cases k
      · exact hb
      · exact hb.trans hx
    rw [hpre, InformationTheory.uniformBoolMeasure_singleton,
      ite_eq_left_iff.mpr (fun h => absurd hx h)]
  · have hpre : ((fun b : Bool => fun _ : Fin 2 => b) ⁻¹' {x}) = ∅ := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hx ((congrFun h 0).symm.trans (congrFun h 1))
    rw [hpre, measure_empty, ite_eq_right_iff.mpr (fun h => absurd h hx)]

private lemma th6Source_one_coord_map (k : Fin 2) :
    (th6Source 1).map (fun x => x k) = InformationTheory.uniformBoolMeasure := by
  rw [th6Source, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact Measure.map_id

/-- Single-letter binary Hamming distortion $\rho_i(x^i, y^i) = \mathbf{1}_{x_i \ne y_i}$. -/
private def th6Distortion (n : ℕ) : DistortionSeq (fun _ => Bool) (fun _ => Bool) n :=
  fun i x y => if x (Fin.last i.val) = y (Fin.last i.val) then 0 else 1

private lemma th6Distortion_singleLetter : IsSingleLetterDistortion th6Distortion := by
  rw [isSingleLetterDistortion_def]
  exact ⟨fun a b => if a = b then 0 else 1, fun _ _ _ _ => rfl⟩

private lemma th6Distortion_meas (n : ℕ) (i : Fin (n + 1)) :
    Measurable (Function.uncurry (th6Distortion n i)) :=
  Measurable.of_discrete

private lemma th6Distortion_nonneg (n : ℕ) (i : Fin (n + 1))
    (x : PrefixSpace (fun _ => Bool) i.val) (y : PrefixSpace (fun _ => Bool) i.val) :
    0 ≤ th6Distortion n i x y := by
  dsimp only [th6Distortion]; split_ifs <;> norm_num

private lemma avgDistortion_th6_one (x y : PrefixSpace (fun _ => Bool) 1) :
    avgDistortion (th6Distortion 1) x y =
      ((if x 0 = y 0 then (0 : ℝ) else 1) + (if x 1 = y 1 then (0 : ℝ) else 1)) / 2 := by
  rw [avgDistortion_def, totalDistortion_def, Fin.sum_univ_two]
  dsimp only [th6Distortion]
  simp only [prefixTrunc_apply]
  norm_num; rfl

/-- Deterministic-copy causal kernel sequence for `n = 1`: step 0 is `BSC(p)` (`q_0` flips `x_0`
with probability `p`), and step 1 deterministically copies `y_0` (`y_1 = y_0`). -/
private noncomputable def th6CopySeq (p : ℝ) :
    CausalKernelSeq (fun _ => Bool) (fun _ => Bool) 1
  | ⟨0, _⟩ =>
      { toFun := fun q =>
          ENNReal.ofReal (1 - p) • Measure.dirac (q.2 ⟨0, Nat.zero_lt_succ _⟩) +
            ENNReal.ofReal p • Measure.dirac (!(q.2 ⟨0, Nat.zero_lt_succ _⟩))
        measurable' := Measurable.of_discrete }
  | ⟨1, _⟩ =>
      { toFun := fun q => Measure.dirac (q.1 ⟨0, Nat.one_pos⟩)
        measurable' := Measurable.of_discrete }
  | ⟨_ + 2, h⟩ => absurd h (by omega)

private lemma isMarkovKernel_th6CopySeq {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    IsMarkovKernel (th6CopySeq p i) := by
  fin_cases i
  · refine ⟨fun q => ⟨?_⟩⟩
    dsimp only [th6CopySeq]
    rw [Kernel.coe_mk, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]
  · refine ⟨fun q => ⟨?_⟩⟩
    dsimp only [th6CopySeq]
    rw [Kernel.coe_mk, measure_univ]

private lemma th6CopySeq_convolve_singleton {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x y : PrefixSpace (fun _ => Bool) 1) :
    causalConvolve (th6CopySeq p) x {y} =
      if y 0 = y 1 then
        (if x 0 = y 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p)
      else 0 := by
  have : ∀ i, IsMarkovKernel (th6CopySeq p i) := isMarkovKernel_th6CopySeq hp
  have h0 : ∀ x₀ y₀ : PrefixSpace (fun _ => Bool) 0,
      causalConvolveAux (th6CopySeq p) 0 (Nat.zero_le 1) x₀ {y₀} =
        if x₀ 0 = y₀ 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p := by
    intro x₀ y₀
    rw [causalConvolveAux_zero,
      Kernel.map_apply' _ Measurable.of_discrete _ MeasurableSet.of_discrete, Kernel.comap_apply]
    dsimp only [th6CopySeq]
    rw [Kernel.coe_mk]
    have hpre :
        ((fun z : Bool => fun k : Fin 1 => (Fin.eq_zero k) ▸ z) ⁻¹' {y₀}) = {y₀ 0} := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun h => ?_, fun h => funext fun k => ?_⟩
      · have h' := congrFun h 0; simpa using h'
      · rcases Fin.eq_zero k with rfl; exact h
    rw [hpre, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    change ENNReal.ofReal (1 - p) * Set.indicator {y₀ 0} 1 (x₀ 0) +
        ENNReal.ofReal p * Set.indicator {y₀ 0} 1 (!(x₀ 0)) = _
    cases hx : x₀ 0 <;> cases hy : y₀ 0 <;> simp
  rw [causalConvolve_def, causalConvolveAux_succ,
    Kernel.map_apply' _ Measurable.of_discrete _ MeasurableSet.of_discrete,
    Kernel.compProd_apply MeasurableSet.of_discrete]
  have hterm : ∀ y₀ : PrefixSpace (fun _ => Bool) 0,
      ((th6CopySeq p 1).comap
          (fun q : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 0 => (q.2, q.1))
          measurable_swap) (x, y₀) (Prod.mk y₀ ⁻¹' (snocPrefix ⁻¹' {y})) =
        if y₀ 0 = y 0 ∧ y 0 = y 1 then 1 else 0 := by
    intro y₀
    rw [Kernel.comap_apply]
    dsimp only [th6CopySeq]
    rw [Kernel.coe_mk, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    by_cases hcond : y₀ 0 = y 0 ∧ y 0 = y 1
    · rw [ite_eq_left_iff.mpr (fun h' => absurd hcond h'), Set.indicator_of_mem]
      · simp
      · simp only [Set.mem_preimage, Set.mem_singleton_iff]
        ext k
        fin_cases k
        · simp only [Fin.zero_eta, Fin.isValue]
          exact (snocPrefix_apply_castSucc (y₀, y₀ 0) 0).trans hcond.1
        · simp only [Fin.mk_one, Fin.isValue]
          exact (snocPrefix_apply_last (y₀, y₀ 0)).trans (hcond.1.trans hcond.2)
    · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hcond), Set.indicator_of_notMem]
      intro hmem
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmem
      have ha0 := congrFun hmem (Fin.castSucc (0 : Fin 1))
      have ha1 := congrFun hmem (Fin.last 1)
      rw [snocPrefix_apply_castSucc] at ha0
      rw [snocPrefix_apply_last] at ha1
      exact hcond ⟨ha0, ha0.symm.trans ha1⟩
  rw [lintegral_fintype]
  let y_match : PrefixSpace (fun _ => Bool) 0 := fun _ => y 0
  have hsum_single : ∀ y₀ : PrefixSpace (fun _ => Bool) 0,
      ((th6CopySeq p ⟨0 + 1, Nat.lt_succ_of_le (le_refl 1)⟩).comap
          (fun q : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 0 => (q.2, q.1))
          measurable_swap) (x, y₀) (Prod.mk y₀ ⁻¹' (snocPrefix ⁻¹' {y})) *
        ((causalConvolveAux (th6CopySeq p) 0 (Nat.zero_le 1)).comap
          (prefixPrev (𝒳 := fun _ => Bool)) measurable_prefixPrev) x {y₀} =
      if y₀ = y_match then
        (if y 0 = y 1 then
          (if x 0 = y 0 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) else 0)
      else 0 := by
    intro y₀
    change ((th6CopySeq p 1).comap
        (fun q : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 0 => (q.2, q.1))
        measurable_swap) (x, y₀) (Prod.mk y₀ ⁻¹' (snocPrefix ⁻¹' {y})) *
      ((causalConvolveAux (th6CopySeq p) 0 (Nat.zero_le 1)).comap
        (prefixPrev (𝒳 := fun _ => Bool)) measurable_prefixPrev) x {y₀} = _
    rw [hterm y₀, Kernel.comap_apply, h0, prefixPrev_apply]
    by_cases hy₀ : y₀ = y_match
    · subst hy₀
      have h00 : y_match 0 = y 0 := rfl
      simp only [h00, true_and, ↓reduceIte]
      by_cases hy01 : y 0 = y 1 <;> simp [hy01]
    · have hne0 : y₀ 0 ≠ y 0 := fun h =>
        hy₀ (funext fun k => by rcases Fin.eq_zero k with rfl; exact h)
      simp [hne0, hy₀]
  rw [Finset.sum_congr rfl fun y₀ _ => hsum_single y₀, Finset.sum_ite_eq']
  simp

private lemma th6CopySeq_joint_singleton {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (x y : PrefixSpace (fun _ => Bool) 1) :
    jointMeasure (th6Source 1) (causalConvolve (th6CopySeq p)) {(x, y)} =
      if x 0 = x 1 ∧ y 0 = y 1 then
        (if x 0 = y 0 then ENNReal.ofReal ((1 - p) / 2) else ENNReal.ofReal (p / 2))
      else 0 := by
  have : ∀ i, IsMarkovKernel (th6CopySeq p i) := isMarkovKernel_th6CopySeq hp
  rw [jointMeasure_def, Measure.compProd_apply MeasurableSet.of_discrete, lintegral_fintype]
  have hterm : ∀ x' : PrefixSpace (fun _ => Bool) 1,
      causalConvolve (th6CopySeq p) x' (Prod.mk x' ⁻¹' {(x, y)}) * th6Source 1 {x'} =
        if x' = x then
          (if x 0 = x 1 ∧ y 0 = y 1 then
            (if x 0 = y 0 then ENNReal.ofReal ((1 - p) / 2) else ENNReal.ofReal (p / 2)) else 0)
        else 0 := by
    intro x'
    by_cases hx : x' = x
    · subst hx
      have hpre : Prod.mk x' ⁻¹' {(x', y)} = ({y} : Set (PrefixSpace (fun _ => Bool) 1)) := by
        ext z; simp [Prod.ext_iff]
      rw [hpre, th6CopySeq_convolve_singleton hp x' y, th6Source_one_singleton]
      have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      simp only [↓reduceIte]
      by_cases hx01 : x' 0 = x' 1 <;> by_cases hy01 : y 0 = y 1 <;>
        simp only [hx01, hy01, ↓reduceIte, and_self, and_true, and_false,
          mul_zero, zero_mul]
      split_ifs
      · rw [hhalf, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2)]; ring_nf
      · rw [hhalf, ← ENNReal.ofReal_mul hp.1]; ring_nf
    · have hpre : Prod.mk x' ⁻¹' {(x, y)} = ∅ := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hx
      rw [hpre, measure_empty, zero_mul, ite_eq_right_iff.mpr (fun h => absurd h hx)]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def prefixOneBoolEquiv : Equiv (PrefixSpace (fun _ => Bool) 1) (Bool × Bool) where
  toFun x := (x 0, x 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv x := funext fun i => by fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma th6CopySeq_marginal_singleton {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (y : PrefixSpace (fun _ => Bool) 1) :
    marginalMeasure (th6Source 1) (causalConvolve (th6CopySeq p)) {y} =
      if y 0 = y 1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  have : ∀ i, IsMarkovKernel (th6CopySeq p i) := isMarkovKernel_th6CopySeq hp
  rw [← jointMeasure_snd, Measure.snd_apply MeasurableSet.of_discrete]
  have hpre : (Prod.snd ⁻¹' {y} :
        Set (PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1)) =
      ⋃ x ∈ (Finset.univ : Finset (PrefixSpace (fun _ => Bool) 1)), {(x, y)} := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [hpre, measure_biUnion_finset (fun a _ b _ hab =>
      Set.disjoint_singleton.mpr fun h => hab (congrArg Prod.fst h))
    (fun _ _ => measurableSet_singleton _)]
  simp_rw [th6CopySeq_joint_singleton hp]
  rw [← Equiv.sum_comp prefixOneBoolEquiv.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have hs : ∀ a b : Bool, prefixOneBoolEquiv.symm (a, b) 0 = a ∧
      prefixOneBoolEquiv.symm (a, b) 1 = b := fun _ _ => ⟨rfl, rfl⟩
  simp only [hs]
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  cases hy0 : y 0 <;> cases hy1 : y 1 <;>
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      and_self, and_false, and_true, add_zero, zero_add]
  · rw [← ENNReal.ofReal_add (div_nonneg hp.1 (by norm_num))
      (div_nonneg (sub_nonneg.mpr hp.2) (by norm_num)),
      show p / 2 + (1 - p) / 2 = 1 / 2 by ring, hhalf]
  · rw [← ENNReal.ofReal_add (div_nonneg (sub_nonneg.mpr hp.2) (by norm_num))
      (div_nonneg hp.1 (by norm_num)),
      show (1 - p) / 2 + p / 2 = 1 / 2 by ring, hhalf]

private lemma th6CopySeq_stationary {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsStationaryCausalSeq (th6Source 1) (th6CopySeq p) := by
  have : ∀ i, IsMarkovKernel (th6CopySeq p i) := isMarkovKernel_th6CopySeq hp
  rw [isStationaryCausalSeq_def]
  intro k m hk
  cases m with
  | zero =>
      have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · have h0 : windowSlice (X₀ := Bool) 0 0 hk = prefixTrunc (by omega : 0 ≤ 1) := by
          ext x j
          rcases Fin.eq_zero j with rfl
          simp only [windowSlice_apply, prefixTrunc_apply]
          rfl
        rw [h0]
      · set P := jointMeasure (th6Source 1) (causalConvolve (th6CopySeq p))
        have hae : ∀ᵐ z ∂P,
            Prod.map (windowSlice (X₀ := Bool) 1 0 hk) (windowSlice (X₀ := Bool) 1 0 hk) z =
              Prod.map (prefixTrunc (by omega : 0 ≤ 1)) (prefixTrunc (by omega : 0 ≤ 1)) z := by
          rw [ae_iff]
          let S : Set (PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1) :=
            {z | Prod.map (windowSlice (X₀ := Bool) 1 0 hk)
                (windowSlice (X₀ := Bool) 1 0 hk) z ≠
              Prod.map (prefixTrunc (by omega : 0 ≤ 1))
                (prefixTrunc (by omega : 0 ≤ 1)) z}
          have hzero : P S = 0 := by
            rw [← Set.Finite.coe_toFinset (Set.toFinite S), ← sum_measure_singleton]
            refine Finset.sum_eq_zero fun z hz => ?_
            have hz_ne := (Set.Finite.mem_toFinset _).mp hz
            have hxy : ¬ (z.1 0 = z.1 1 ∧ z.2 0 = z.2 1) := by
              rintro ⟨hx, hy⟩
              apply hz_ne
              ext j
              · rcases Fin.eq_zero j with rfl
                dsimp only [Prod.map]
                rw [windowSlice_apply, prefixTrunc_apply]
                exact hx.symm
              · rcases Fin.eq_zero j with rfl
                dsimp only [Prod.map]
                rw [windowSlice_apply, prefixTrunc_apply]
                exact hy.symm
            simp [P, th6CopySeq_joint_singleton hp z.1 z.2, hxy]
          exact hzero
        exact Measure.map_congr hae
  | succ m' =>
      have hk0 : k = 0 := by omega
      have hm0 : m' = 0 := by omega
      subst hk0; subst hm0
      have h0 : windowSlice (X₀ := Bool) 0 1 hk = prefixTrunc (by omega : 1 ≤ 1) := by
        ext x j; simp only [windowSlice_apply, prefixTrunc_apply]
        exact congrArg x (Fin.ext (Nat.zero_add _))
      rw [h0]

private lemma th6CopySeq_expectedDistortion {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    expectedDistortion (th6Source 1) (causalConvolve (th6CopySeq p)) (th6Distortion 1) = p := by
  have : ∀ i, IsMarkovKernel (th6CopySeq p i) := isMarkovKernel_th6CopySeq hp
  have : IsProbabilityMeasure (jointMeasure (th6Source 1) (causalConvolve (th6CopySeq p))) := by
    rw [jointMeasure_def]; infer_instance
  rw [expectedDistortion_def, integral_fintype Integrable.of_finite]
  rw [Fintype.sum_prod_type, ← Equiv.sum_comp prefixOneBoolEquiv.symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp prefixOneBoolEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
  have hval : ∀ x₀ x₁ y₀ y₁ : Bool,
      (jointMeasure (th6Source 1) (causalConvolve (th6CopySeq p))).real
          {(prefixOneBoolEquiv.symm (x₀, x₁), prefixOneBoolEquiv.symm (y₀, y₁))} •
        avgDistortion (th6Distortion 1) (prefixOneBoolEquiv.symm (x₀, x₁))
          (prefixOneBoolEquiv.symm (y₀, y₁)) =
      (if x₀ = x₁ ∧ y₀ = y₁ then
        (if x₀ = y₀ then (0 : ℝ) else p / 2) else 0) := fun x₀ x₁ y₀ y₁ => by
    rw [smul_eq_mul, measureReal_def, th6CopySeq_joint_singleton hp, avgDistortion_th6_one]
    have hs1 : prefixOneBoolEquiv.symm (x₀, x₁) 0 = x₀ := rfl
    have hs2 : prefixOneBoolEquiv.symm (x₀, x₁) 1 = x₁ := rfl
    have hs3 : prefixOneBoolEquiv.symm (y₀, y₁) 0 = y₀ := rfl
    have hs4 : prefixOneBoolEquiv.symm (y₀, y₁) 1 = y₁ := rfl
    rw [hs1, hs2, hs3, hs4]
    cases hx0 : x₀ <;> cases hx1 : x₁ <;> cases hy0 : y₀ <;> cases hy1 : y₁ <;>
      simp [ENNReal.toReal_ofReal (div_nonneg hp.1 (by norm_num : (0 : ℝ) ≤ 2)),
        ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hp.2) (by norm_num : (0 : ℝ) ≤ 2))]
  simp_rw [hval]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, and_true, and_false,
    and_self, add_zero, zero_add]
  ring

private lemma th6CopySeq_causalMutualInfo {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    causalMutualInfo (th6Source 1) (causalConvolve (th6CopySeq p)) =
      ENNReal.ofReal (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) := by
  have : ∀ i, IsMarkovKernel (th6CopySeq p i) := isMarkovKernel_th6CopySeq hp
  have h1 : IsProbabilityMeasure (jointMeasure (th6Source 1) (causalConvolve (th6CopySeq p))) := by
    rw [jointMeasure_def]; infer_instance
  have h2 : IsProbabilityMeasure
      (productMeasure (th6Source 1) (causalConvolve (th6CopySeq p))) := by
    rw [productMeasure_def, marginalMeasure_def]; infer_instance
  rw [causalMutualInfo_def, klDiv_fintype_eq_ofReal_sum_log _ _ fun z hz => ?_]
  · simp_rw [probReal_univ, add_sub_cancel_right]
    congr 1
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp prefixOneBoolEquiv.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp prefixOneBoolEquiv.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    have hprod : ∀ a b : Bool,
        (productMeasure (th6Source 1) (causalConvolve (th6CopySeq p))).real
          {(prefixOneBoolEquiv.symm (a, a), prefixOneBoolEquiv.symm (b, b))} = 1 / 4 := by
      intro a b
      rw [measureReal_def, productMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
        th6Source_one_singleton, th6CopySeq_marginal_singleton hp]
      have hs : ∀ u : Bool, prefixOneBoolEquiv.symm (u, u) 0 =
          prefixOneBoolEquiv.symm (u, u) 1 := fun _ => rfl
      simp [hs, ENNReal.toReal_mul]; norm_num
    have hjoint : ∀ x₀ x₁ y₀ y₁ : Bool,
        (jointMeasure (th6Source 1) (causalConvolve (th6CopySeq p))).real
          {(prefixOneBoolEquiv.symm (x₀, x₁), prefixOneBoolEquiv.symm (y₀, y₁))} =
          if x₀ = x₁ ∧ y₀ = y₁ then
            (if x₀ = y₀ then (1 - p) / 2 else p / 2) else 0 := fun x₀ x₁ y₀ y₁ => by
      rw [measureReal_def, th6CopySeq_joint_singleton hp]
      have hs1 : prefixOneBoolEquiv.symm (x₀, x₁) 0 = x₀ := rfl
      have hs2 : prefixOneBoolEquiv.symm (x₀, x₁) 1 = x₁ := rfl
      have hs3 : prefixOneBoolEquiv.symm (y₀, y₁) 0 = y₀ := rfl
      have hs4 : prefixOneBoolEquiv.symm (y₀, y₁) 1 = y₁ := rfl
      rw [hs1, hs2, hs3, hs4]
      split_ifs
      · exact ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hp.2) (by norm_num))
      · exact ENNReal.toReal_ofReal (div_nonneg hp.1 (by norm_num))
      · simp
    simp only [hjoint, Bool.true_eq_false, ↓reduceIte, Bool.false_eq_true, and_self,
      and_true, true_and, zero_mul, add_zero, zero_add]
    simp only [hprod]
    have hterm1 : ((1 - p) / 2) * Real.log (((1 - p) / 2) / (1 / 4)) =
        ((1 - p) / 2) * (Real.log 2 + Real.log (1 - p)) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hp.2) with h1p | h1p
      · simp [← h1p]
      · rw [show ((1 - p) / 2) / (1 / 4) = 2 * (1 - p) by ring,
          Real.log_mul (by norm_num) h1p.ne']
    have hterm2 : (p / 2) * Real.log ((p / 2) / (1 / 4)) =
        (p / 2) * (Real.log 2 + Real.log p) := by
      rcases eq_or_lt_of_le hp.1 with hp0 | hp0
      · simp [← hp0]
      · rw [show (p / 2) / (1 / 4) = 2 * p by ring, Real.log_mul (by norm_num) hp0.ne']
    rw [hterm1, hterm2]; ring
  · rw [productMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
      th6Source_one_singleton, th6CopySeq_marginal_singleton hp] at hz
    rw [th6CopySeq_joint_singleton hp]
    split_ifs at hz <;> simp_all

private lemma binaryMutualInfo_antitone_Icc {d D : ℝ} (hd0 : 0 ≤ d) (hdD : d ≤ D)
    (hD : D ≤ 1 / 2) :
    Real.log 2 + D * Real.log D + (1 - D) * Real.log (1 - D) ≤
      Real.log 2 + d * Real.log d + (1 - d) * Real.log (1 - d) := by
  rcases eq_or_lt_of_le (hd0.trans hdD) with hD0 | hD_pos
  · have hd_eq : d = 0 := by linarith
    subst hd_eq; rw [← hD0]
  have h1D_pos : 0 < 1 - D := by linarith
  have hkl1 : 0 ≤ D * klFun (d / D) :=
    mul_nonneg hD_pos.le (klFun_nonneg (div_nonneg hd0 hD_pos.le))
  have hkl2 : 0 ≤ (1 - D) * klFun ((1 - d) / (1 - D)) :=
    mul_nonneg h1D_pos.le (klFun_nonneg (div_nonneg (by linarith) h1D_pos.le))
  have hlin : 0 ≤ (d - D) * Real.log (D / (1 - D)) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hdD)
      (Real.log_nonpos (div_nonneg hD_pos.le h1D_pos.le) ((div_le_one h1D_pos).mpr (by linarith)))
  have hid1 : D * klFun (d / D) =
      (if d = 0 then D else d * Real.log d - d * Real.log D - d + D) := by
    rcases eq_or_lt_of_le hd0 with rfl | hd_pos
    · simp [klFun_zero]
    · simp only [hd_pos.ne', ↓reduceIte]
      rw [klFun_apply, Real.log_div hd_pos.ne' hD_pos.ne']
      field_simp [hD_pos.ne']; ring
  have hid2 : (1 - D) * klFun ((1 - d) / (1 - D)) =
      (1 - d) * Real.log (1 - d) - (1 - d) * Real.log (1 - D) - (1 - d) + (1 - D) := by
    have h1d_pos : 0 < 1 - d := by linarith
    rw [klFun_apply, Real.log_div h1d_pos.ne' h1D_pos.ne']
    field_simp [h1D_pos.ne']; ring
  have hlogD : Real.log (D / (1 - D)) = Real.log D - Real.log (1 - D) :=
    Real.log_div hD_pos.ne' h1D_pos.ne'
  rw [hid1] at hkl1
  rw [hid2] at hkl2
  rw [hlogD] at hlin
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · simp only [↓reduceIte] at hkl1
    simp only [sub_zero, one_mul, Real.log_one, mul_zero, zero_sub] at hkl2 hlin
    simp only [zero_mul, add_zero, sub_zero, Real.log_one, mul_zero]
    linarith
  · simp only [hd_pos.ne', ↓reduceIte] at hkl1
    linarith

private lemma th6_all_markov_finite_mutualInfo
    (κ : Kernel (PrefixSpace (fun _ => Bool) 1) (PrefixSpace (fun _ => Bool) 1))
    [IsMarkovKernel κ] :
    causalMutualInfo (th6Source 1) κ ≠ ∞ := by
  have h1 : IsProbabilityMeasure (jointMeasure (th6Source 1) κ) := by
    rw [jointMeasure_def]; infer_instance
  have h2 : IsProbabilityMeasure (productMeasure (th6Source 1) κ) := by
    rw [productMeasure_def, marginalMeasure_def]; infer_instance
  rw [causalMutualInfo_def, klDiv_fintype_eq_ofReal_sum_log]
  · exact ENNReal.ofReal_ne_top
  · intro z hz
    rw [productMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod, mul_eq_zero] at hz
    rcases hz with hx | hy
    · rw [jointMeasure_def, Measure.compProd_apply MeasurableSet.of_discrete, lintegral_fintype]
      refine Finset.sum_eq_zero fun x' _ => ?_
      by_cases hxx : x' = z.1
      · subst hxx; simp [hx]
      · have hpre : Prod.mk x' ⁻¹' ({z} : Set _) = ∅ := by
          ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.ext_iff,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro h; exact absurd h hxx
        simp [hpre]
    · rw [← jointMeasure_snd] at hy
      have hle : jointMeasure (th6Source 1) κ {z} ≤
          (jointMeasure (th6Source 1) κ).snd {z.2} := by
        rw [Measure.snd_apply (measurableSet_singleton z.2)]
        exact measure_mono fun w hw => by simp_all
      exact nonpos_iff_eq_zero.mp (hle.trans_eq hy)

private lemma th6_map_prod_decide_eq_uniform
    (κ : Kernel (PrefixSpace (fun _ => Bool) 1) (PrefixSpace (fun _ => Bool) 1))
    [IsMarkovKernel κ] (k : Fin 2) :
    let P := jointMeasure (th6Source 1) κ
    let dk := P.real {z : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1 |
      z.1 k ≠ z.2 k}
    0 ≤ dk ∧ dk ≤ 1 ∧
      ENNReal.ofReal (Real.log 2 + dk * Real.log dk + (1 - dk) * Real.log (1 - dk)) ≤
        causalMutualInfo (th6Source 1) κ := by
  set P := jointMeasure (th6Source 1) κ
  set π₀ := productMeasure (th6Source 1) κ
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; rw [jointMeasure_def]; infer_instance
  have hπ_prob : IsProbabilityMeasure π₀ := by
    dsimp only [π₀]; rw [productMeasure_def, marginalMeasure_def]; infer_instance
  let E : Set (PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1) :=
    {z | z.1 k ≠ z.2 k}
  set dk := P.real E
  have hdk0 : 0 ≤ dk := ENNReal.toReal_nonneg
  have hdk1 : dk ≤ 1 := by
    dsimp only [dk]
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  let g : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1 → Bool :=
    fun z => decide (z.1 k = z.2 k)
  have hg_meas : Measurable g := Measurable.of_discrete
  have hPg_false : (P.map g) {false} = ENNReal.ofReal dk := by
    rw [Measure.map_apply hg_meas (measurableSet_singleton false)]
    have hpre : g ⁻¹' {false} = E := by ext z; simp [g, E]
    rw [hpre]
    dsimp only [dk]
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hPg_true : (P.map g) {true} = ENNReal.ofReal (1 - dk) := by
    have : IsProbabilityMeasure (P.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
    have hsum : (P.map g) {true} + (P.map g) {false} = 1 := by
      have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
      rw [← measure_union (by simp) (measurableSet_singleton _), huniv, measure_univ]
    rw [hPg_false] at hsum
    have hsub := ENNReal.sub_eq_of_eq_add ENNReal.ofReal_ne_top hsum.symm
    rw [← hsub, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hdk0]
  have hπg : π₀.map g = InformationTheory.uniformBoolMeasure := by
    have : IsProbabilityMeasure (marginalMeasure (th6Source 1) κ) := by
      rw [marginalMeasure_def]; infer_instance
    refine Measure.ext_of_singleton fun b => ?_
    dsimp only [π₀]
    rw [Measure.map_apply hg_meas (measurableSet_singleton b), productMeasure_def,
      Measure.prod_apply_symm (hg_meas (measurableSet_singleton b))]
    have hinner : ∀ y : PrefixSpace (fun _ => Bool) 1,
        th6Source 1 ((fun x : PrefixSpace (fun _ => Bool) 1 => (x, y)) ⁻¹' (g ⁻¹' {b})) =
          (2 : ℝ≥0∞)⁻¹ := fun y => by
      let t : Bool := if b then y k else !(y k)
      have hpre : (fun x : PrefixSpace (fun _ => Bool) 1 => (x, y)) ⁻¹' (g ⁻¹' {b}) =
          (fun x => x k) ⁻¹' {t} := by
        ext x; cases b <;> cases hy : y k <;> cases hx : x k <;> simp [g, t, hy, hx]
      rw [hpre, ← Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton t),
        th6Source_one_coord_map k, InformationTheory.uniformBoolMeasure_singleton]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one,
      InformationTheory.uniformBoolMeasure_singleton]
  have hdpi : klDiv (P.map g) (π₀.map g) ≤ causalMutualInfo (th6Source 1) κ := by
    rw [causalMutualInfo_def]
    exact InformationTheory.klDiv_map_le P π₀ hg_meas
  have hkl_eval : klDiv (P.map g) (π₀.map g) =
      ENNReal.ofReal (Real.log 2 + dk * Real.log dk + (1 - dk) * Real.log (1 - dk)) := by
    have : IsProbabilityMeasure (P.map g) :=
      (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
    rw [hπg, klDiv_fintype_eq_ofReal_sum_log _ _ fun b hb => by
      rw [InformationTheory.uniformBoolMeasure_singleton] at hb; norm_num at hb]
    simp_rw [probReal_univ, add_sub_cancel_right, Fintype.sum_bool]
    have h_m : ∀ b : Bool, (InformationTheory.uniformBoolMeasure).real {b} = 1 / 2 := fun b => by
      rw [Measure.real, InformationTheory.uniformBoolMeasure_singleton,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    have ht : (P.map g).real {true} = 1 - dk := by
      rw [Measure.real, hPg_true, ENNReal.toReal_ofReal (sub_nonneg.mpr hdk1)]
    have hf : (P.map g).real {false} = dk := by
      rw [Measure.real, hPg_false, ENNReal.toReal_ofReal hdk0]
    rw [h_m true, h_m false, ht, hf]
    have hterm1 : (1 - dk) * Real.log ((1 - dk) / (1 / 2)) =
        (1 - dk) * (Real.log 2 + Real.log (1 - dk)) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hdk1) with h1d | h1d
      · simp [← h1d]
      · rw [show (1 - dk) / (1 / 2) = 2 * (1 - dk) by ring, Real.log_mul (by norm_num) h1d.ne']
    have hterm2 : dk * Real.log (dk / (1 / 2)) = dk * (Real.log 2 + Real.log dk) := by
      rcases eq_or_lt_of_le hdk0 with hd0 | hd0
      · simp [← hd0]
      · rw [show dk / (1 / 2) = 2 * dk by ring, Real.log_mul (by norm_num) hd0.ne']
    rw [hterm1, hterm2]; ring_nf
  exact ⟨hdk0, hdk1, hkl_eval ▸ hdpi⟩

private lemma th6_expectedDistortion_eq
    (κ : Kernel (PrefixSpace (fun _ => Bool) 1) (PrefixSpace (fun _ => Bool) 1))
    [IsMarkovKernel κ] :
    expectedDistortion (th6Source 1) κ (th6Distortion 1) =
      ((jointMeasure (th6Source 1) κ).real {z | z.1 0 ≠ z.2 0} +
        (jointMeasure (th6Source 1) κ).real {z | z.1 1 ≠ z.2 1}) / 2 := by
  set P := jointMeasure (th6Source 1) κ
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; rw [jointMeasure_def]; infer_instance
  let E : Fin 2 → Set (PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1) :=
    fun k => {z | z.1 k ≠ z.2 k}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun _ => MeasurableSet.of_discrete
  rw [expectedDistortion_def]
  have hfun : (fun z : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1 =>
        avgDistortion (th6Distortion 1) z.1 z.2) =
      fun z => ((E 0).indicator (fun _ => (1 : ℝ)) z +
        (E 1).indicator (fun _ => (1 : ℝ)) z) / 2 := by
    ext z
    rw [avgDistortion_th6_one]
    simp only [E, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h0 : z.1 0 = z.2 0 <;> by_cases h1 : z.1 1 = z.2 1 <;> simp [h0, h1]
  rw [hfun, integral_div, integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator (hE_meas 0), integral_indicator (hE_meas 1)]
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rfl

private lemma th6_channel_mutualInfo_lower_bound
    (κ : Kernel (PrefixSpace (fun _ => Bool) 1) (PrefixSpace (fun _ => Bool) 1))
    [IsMarkovKernel κ] {D : ℝ} (hD : D ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hdist : expectedDistortion (th6Source 1) κ (th6Distortion 1) ≤ D) :
    ENNReal.ofReal (Real.log 2 + D * Real.log D + (1 - D) * Real.log (1 - D)) ≤
      causalMutualInfo (th6Source 1) κ := by
  set P := jointMeasure (th6Source 1) κ
  have hdist_eq := th6_expectedDistortion_eq κ
  have hk_ex : ∃ k : Fin 2, P.real {z | z.1 k ≠ z.2 k} ≤ D := by
    by_contra hnot
    push Not at hnot
    linarith [hnot 0, hnot 1]
  rcases hk_ex with ⟨k, hk_le⟩
  rcases th6_map_prod_decide_eq_uniform κ k with ⟨hdk0, _, hlb⟩
  exact (ENNReal.ofReal_le_ofReal (binaryMutualInfo_antitone_Icc hdk0 hk_le hD.2)).trans hlb

private lemma th6_causalInfoRateDistortion_eq {D : ℝ} (hD : D ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    causalInfoRateDistortion (th6Source 1) (th6Distortion 1) D =
      ENNReal.ofReal ((Real.log 2 + D * Real.log D + (1 - D) * Real.log (1 - D)) / 2) := by
  have hD1 : D ∈ Set.Icc (0 : ℝ) 1 := ⟨hD.1, hD.2.trans (by norm_num)⟩
  have hmarkov : ∀ i, IsMarkovKernel (th6CopySeq D i) := isMarkovKernel_th6CopySeq hD1
  have hprob : IsProbabilityMeasure
      (jointMeasure (th6Source 1) (causalConvolve (th6CopySeq D))) := by
    rw [jointMeasure_def]; infer_instance
  have hfeas : causalConvolve (th6CopySeq D) ∈
      feasibleCausalKernels (th6Source 1) (th6Distortion 1) D :=
    (mem_feasibleCausalKernels_iff).mpr
      ⟨causalConvolve_mem_causalChannelSet _, Integrable.of_finite,
        (th6CopySeq_expectedDistortion hD1).le⟩
  refine le_antisymm ?_ ?_
  · rw [causalInfoRateDistortion_def]
    refine (iInf_le_of_le (causalConvolve (th6CopySeq D)) (iInf_le_of_le hfeas le_rfl)).trans_eq ?_
    rw [th6CopySeq_causalMutualInfo hD1, show ((1 : ℕ) : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rw [causalInfoRateDistortion_def]
    refine le_iInf fun κ => le_iInf fun hκ => ?_
    rw [mem_feasibleCausalKernels_iff] at hκ
    have : IsMarkovKernel κ := isMarkovKernel_of_mem_causalChannelSet hκ.1
    have hlb := th6_channel_mutualInfo_lower_bound κ hD hκ.2.2
    have hdiv := ENNReal.div_le_div_right hlb (ENNReal.ofReal 2)
    rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at hdiv
    simpa only [show ((1 : ℕ) : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num] using hdiv

private lemma th6_dual_slope_eq_neg_log_two {s : ℝ} (hs : s ≤ 0)
    (hs_att : sInf (causalLagrangian (th6Source 1) (th6Distortion 1) (1 / 5) s ''
        causalLagrangianDomain (th6Source 1) (th6Distortion 1)) =
      (causalInfoRateDistortion (th6Source 1) (th6Distortion 1) (1 / 5)).toReal) :
    s = -Real.log 2 := by
  have hD : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by norm_num
  have hR_nonneg : 0 ≤ Real.log 2 + (1 / 5 : ℝ) * Real.log (1 / 5) +
      (1 - 1 / 5 : ℝ) * Real.log (1 - 1 / 5) := by
    have hbin := Real.binEntropy_le_log_two (p := (1 / 5 : ℝ))
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def] at hbin
    dsimp only at hbin
    linarith
  have hR_eq : (causalInfoRateDistortion (th6Source 1) (th6Distortion 1) (1 / 5)).toReal =
      (Real.log 2 + (1 / 5 : ℝ) * Real.log (1 / 5) +
        (1 - 1 / 5 : ℝ) * Real.log (1 - 1 / 5)) / 2 := by
    rw [th6_causalInfoRateDistortion_eq hD,
      ENNReal.toReal_ofReal (div_nonneg hR_nonneg (by norm_num))]
  let φ : ℝ → ℝ := fun p =>
    (Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p)) / 2 - s * (p - 1 / 5)
  have hbb : BddBelow (causalLagrangian (th6Source 1) (th6Distortion 1) (1 / 5) s ''
      causalLagrangianDomain (th6Source 1) (th6Distortion 1)) :=
    bddBelow_causalLagrangian_of_nonneg (th6Source 1) (th6Distortion 1)
      (th6Distortion_nonneg 1) (1 / 5) hs
  have hle_Icc : ∀ p ∈ Set.Icc (0 : ℝ) 1, φ (1 / 5) ≤ φ p := by
    intro p hp
    have hmarkov : ∀ i, IsMarkovKernel (th6CopySeq p i) := isMarkovKernel_th6CopySeq hp
    have hprob : IsProbabilityMeasure
        (jointMeasure (th6Source 1) (causalConvolve (th6CopySeq p))) := by
      rw [jointMeasure_def]; infer_instance
    have hmi_nonneg : 0 ≤ Real.log 2 + p * Real.log p + (1 - p) * Real.log (1 - p) := by
      have hbin := Real.binEntropy_le_log_two (p := p)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def] at hbin
      dsimp only at hbin
      linarith
    have hdom : causalConvolve (th6CopySeq p) ∈
        causalLagrangianDomain (th6Source 1) (th6Distortion 1) :=
      (mem_causalLagrangianDomain_iff).mpr
        ⟨causalConvolve_mem_causalChannelSet _,
          th6_all_markov_finite_mutualInfo _, Integrable.of_finite⟩
    have hlag : causalLagrangian (th6Source 1) (th6Distortion 1) (1 / 5) s
        (causalConvolve (th6CopySeq p)) = φ p := by
      rw [causalLagrangian_def, th6CopySeq_causalMutualInfo hp, th6CopySeq_expectedDistortion hp,
        ENNReal.toReal_ofReal hmi_nonneg]
      norm_num [φ]
    have hinf := csInf_le hbb ⟨causalConvolve (th6CopySeq p), hdom, hlag⟩
    rw [hs_att, hR_eq] at hinf
    simpa [φ] using hinf
  have hloc : IsLocalMin φ (1 / 5) :=
    Eventually.mono (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1))
      fun p hp => hle_Icc p hp
  have hd1 : HasDerivAt (fun p : ℝ => p * Real.log p) (Real.log (1 / 5) + 1) (1 / 5) := by
    have h := (hasDerivAt_id (1 / 5 : ℝ)).fun_mul (Real.hasDerivAt_log (by norm_num))
    simpa only [id, one_mul, mul_inv_cancel₀ (by norm_num : (1 / 5 : ℝ) ≠ 0)] using h
  have hd2 : HasDerivAt (fun p : ℝ => (1 - p) * Real.log (1 - p))
      (-Real.log (1 - 1 / 5) - 1) (1 / 5) := by
    have hlin : HasDerivAt (fun p : ℝ => (1 : ℝ) - p) (-1) (1 / 5) :=
      ((hasDerivAt_const (1 / 5 : ℝ) (1 : ℝ)).fun_sub
        (hasDerivAt_id (1 / 5 : ℝ))).congr_deriv (by norm_num)
    have hlog := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 1 / 5 ≠ 0)).comp (1 / 5 : ℝ) hlin
    exact (hlin.fun_mul hlog).congr_deriv (by
      simp only [Function.comp_apply, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num]
      field_simp; ring)
  have hderiv_val : (Real.log (1 / 5) + 1 + (-Real.log (1 - 1 / 5) - 1)) / 2 - s =
      -Real.log 2 - s := by
    have hdiff : Real.log (1 / 5) - Real.log (1 - 1 / 5) = -(2 * Real.log 2) := by
      rw [show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, ← Real.log_div (by norm_num) (by norm_num),
        show (1 / 5 : ℝ) / (4 / 5) = (2 ^ 2 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    linarith
  have hdφ : HasDerivAt φ (-Real.log 2 - s) (1 / 5) := by
    have hlin : HasDerivAt (fun p : ℝ => s * (p - 1 / 5)) s (1 / 5) :=
      (((hasDerivAt_id (1 / 5 : ℝ)).fun_sub
        (hasDerivAt_const (1 / 5 : ℝ) (1 / 5 : ℝ))).const_mul s).congr_deriv (by ring)
    have hnum := ((hasDerivAt_const (1 / 5 : ℝ) (Real.log 2)).fun_add hd1).fun_add hd2
    exact ((hnum.div_const 2).fun_sub hlin).congr_deriv (by rw [← hderiv_val]; ring)
  have hzero := hloc.hasDerivAt_eq_zero hdφ
  linarith

private lemma th6_gibbs_step0_dist
    (ν : ∀ i : Fin 2, Kernel (PastSpace (fun _ => Bool) i.val) Bool)
    [hν : ∀ i, IsMarkovKernel (ν i)]
    (q : CausalKernelSeq (fun _ => Bool) (fun _ => Bool) 1)
    (hq : IsGibbsCausalKernelSeq (th6Distortion 1) (-Real.log 2) ν q) :
    1 / 3 ≤ (jointMeasure (th6Source 1) (causalConvolve q)).real {z | z.1 0 ≠ z.2 0} := by
  have hs : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_pos (by norm_num)).le
  have hq_markov : ∀ i, IsMarkovKernel (q i) := fun i => by
    have := isMarkovKernel_gibbsStepKernel (th6Distortion 1) (th6Distortion_meas 1)
      (th6Distortion_nonneg 1) hs ν i
    have heq : q i = gibbsStepKernel (th6Distortion 1) (-Real.log 2) ν i := by
      ext p s; rw [hq i p]
    rw [heq]; infer_instance
  let yPrev₀ : PastSpace (fun _ => Bool) 0 := fun k => Fin.elim0 k
  have hyPrev_uniq : ∀ y : PastSpace (fun _ => Bool) 0, y = yPrev₀ := fun y =>
    funext fun k => Fin.elim0 k
  have hν0_prob : IsProbabilityMeasure (ν 0 yPrev₀) := (hν 0).isProbabilityMeasure yPrev₀
  set a : ℝ := (ν 0 yPrev₀).real {true}
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := by
    dsimp only [a]
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have ha_false : (ν 0 yPrev₀).real {false} = 1 - a := by
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    have hsum : (ν 0 yPrev₀).real {true} + (ν 0 yPrev₀).real {false} = 1 := by
      rw [← measureReal_union (by simp) (measurableSet_singleton _), huniv, probReal_univ]
    dsimp only [a]; linarith
  have hexp0 : Real.exp (-Real.log 2 * 0) = 1 := by simp
  have hexp1 : Real.exp (-Real.log 2 * 1) = 1 / 2 := by
    rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hz_eval : ∀ x₀ : PrefixSpace (fun _ => Bool) 0,
      gibbsPartitionFn (th6Distortion 1) (-Real.log 2) ν 0 (yPrev₀, x₀) =
        if x₀ 0 then (1 + a) / 2 else (2 - a) / 2 := fun x₀ => by
    rw [gibbsPartitionFn_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hsT : th6Distortion 1 0 x₀ (snocPast yPrev₀ true) =
        if x₀ 0 = true then 0 else 1 := rfl
    have hsF : th6Distortion 1 0 x₀ (snocPast yPrev₀ false) =
        if x₀ 0 = false then 0 else 1 := rfl
    simp only [smul_eq_mul, hsT, hsF]
    change a * _ + (ν 0 yPrev₀).real {false} * _ = _
    rw [ha_false]
    cases x₀ 0
    · simp only [Bool.false_eq_true, ↓reduceIte, hexp1, hexp0]; ring
    · simp only [Bool.true_eq_false, ↓reduceIte, hexp0, hexp1]; ring
  have hq0_eval : ∀ x₀ : PrefixSpace (fun _ => Bool) 0,
      (q 0 (yPrev₀, x₀)).real {!(x₀ 0)} =
        if x₀ 0 then (1 - a) / (1 + a) else a / (2 - a) := fun x₀ => by
    rw [hq 0 _, gibbsStepKernel_apply (th6Distortion 1) (th6Distortion_meas 1)
        (th6Distortion_nonneg 1) hs ν 0 _,
      measureReal_def, withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal]
    · have hs' : th6Distortion 1 0 x₀ (snocPast yPrev₀ !(x₀ 0)) = 1 := by
        change (if x₀ 0 = !(x₀ 0) then (0 : ℝ) else 1) = 1
        cases x₀ 0 <;> simp
      dsimp only
      rw [hs', hexp1, hz_eval x₀]
      cases hx : x₀ 0
      · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        change a * (1 / 2 / ((2 - a) / 2)) = _
        have h2a : 2 - a ≠ 0 := by linarith
        field_simp [h2a]
      · simp only [Bool.not_true, ↓reduceIte]
        change (ν 0 yPrev₀).real {false} * (1 / 2 / ((1 + a) / 2)) = _
        rw [ha_false]
        have h1a : 1 + a ≠ 0 := by linarith
        field_simp [h1a]
    · exact div_nonneg (Real.exp_pos _).le
        (gibbsPartitionFn_pos_and_le_one (th6Distortion 1) (th6Distortion_meas 1)
          (th6Distortion_nonneg 1) hs ν 0 _).1.le
  have hconv0 : ∀ (x : PrefixSpace (fun _ => Bool) 1) (b : Bool),
      (causalConvolve q x) {y : PrefixSpace (fun _ => Bool) 1 | y 0 = b} =
        q 0 (yPrev₀, prefixPrev x) {b} := fun x b => by
    rw [causalConvolve_def, causalConvolveAux_succ,
      Kernel.map_apply' _ Measurable.of_discrete _ MeasurableSet.of_discrete,
      Kernel.compProd_apply MeasurableSet.of_discrete]
    have hstep_univ : ∀ y₀ : PrefixSpace (fun _ => Bool) 0,
        ((q 1).comap (fun p : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 0 =>
            (p.2, p.1)) measurable_swap)
          (x, y₀) (Prod.mk y₀ ⁻¹' (snocPrefix ⁻¹' {y | y 0 = b})) =
          if y₀ 0 = b then 1 else 0 := fun y₀ => by
      by_cases hy : y₀ 0 = b
      · have hpre : Prod.mk y₀ ⁻¹' (snocPrefix ⁻¹' {y | y 0 = b}) = Set.univ := by
          ext y₁
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          change snocPrefix (y₀, y₁) (Fin.castSucc (0 : Fin 1)) = b
          rw [snocPrefix_apply_castSucc]
          exact hy
        rw [ite_eq_left_iff.mpr (fun h => absurd hy h), hpre, measure_univ]
      · have hpre : Prod.mk y₀ ⁻¹' (snocPrefix ⁻¹' {y | y 0 = b}) = ∅ := by
          ext y₁
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          change snocPrefix (y₀, y₁) (Fin.castSucc (0 : Fin 1)) ≠ b
          rw [snocPrefix_apply_castSucc]
          exact hy
        rw [ite_eq_right_iff.mpr (fun h => absurd h hy), hpre, measure_empty]
    have hprev :
        ∫⁻ y₀ : PrefixSpace (fun _ => Bool) 0, (if y₀ 0 = b then (1 : ℝ≥0∞) else 0)
          ∂(((causalConvolveAux q 0 (Nat.zero_le 1)).comap
            (prefixPrev (𝒳 := fun _ => Bool)) measurable_prefixPrev) x) =
        causalConvolveAux q 0 (Nat.zero_le 1) (prefixPrev x) {y₀ | y₀ 0 = b} := by
      have hind : (fun y₀ : PrefixSpace (fun _ => Bool) 0 =>
          if y₀ 0 = b then (1 : ℝ≥0∞) else 0) =
          ({y₀ : PrefixSpace (fun _ => Bool) 0 | y₀ 0 = b}).indicator 1 := by
        ext y₀; simp [Set.indicator_apply]
      rw [hind, lintegral_indicator_one MeasurableSet.of_discrete, Kernel.comap_apply]
    have hlint_eq :
        ∫⁻ y₀ : PrefixSpace (fun _ => Bool) 0,
          ((q ⟨0 + 1, Nat.lt_succ_of_le (le_refl 1)⟩).comap
            (fun p : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 0 =>
              (p.2, p.1)) measurable_swap)
            (x, y₀) (Prod.mk y₀ ⁻¹' (snocPrefix ⁻¹' {y | y 0 = b}))
          ∂(((causalConvolveAux q 0 (Nat.zero_le 1)).comap
            (prefixPrev (𝒳 := fun _ => Bool)) measurable_prefixPrev) x) =
        ∫⁻ y₀ : PrefixSpace (fun _ => Bool) 0, (if y₀ 0 = b then (1 : ℝ≥0∞) else 0)
          ∂(((causalConvolveAux q 0 (Nat.zero_le 1)).comap
            (prefixPrev (𝒳 := fun _ => Bool)) measurable_prefixPrev) x) :=
      lintegral_congr fun y₀ => hstep_univ y₀
    rw [hlint_eq, hprev, causalConvolveAux_zero,
      Kernel.map_apply' _ Measurable.of_discrete _ MeasurableSet.of_discrete, Kernel.comap_apply]
    let s₀ : Set (PrefixSpace (fun _ => Bool) 0) := {y₀ | y₀ 0 = b}
    have hpre0 :
        ((fun y₀ : (fun _ : ℕ => Bool) 0 =>
          (fun k : Fin 1 => (Fin.eq_zero k) ▸ y₀ : PrefixSpace (fun _ => Bool) 0)) ⁻¹' s₀) =
        {b} := by
      ext c; simp [s₀]
    have hy_eq : (fun k : Fin 0 => Fin.elim0 k) = yPrev₀ := hyPrev_uniq _
    rw [show ({y₀ : PrefixSpace (fun _ => Bool) 0 | y₀ 0 = b} :
        Set (PrefixSpace (fun _ => Bool) 0)) = s₀ from rfl, hpre0, hy_eq]
    rfl
  have hP0_eq : (jointMeasure (th6Source 1) (causalConvolve q)).real {z | z.1 0 ≠ z.2 0} =
      (1 / 2) * ((1 - a) / (1 + a)) + (1 / 2) * (a / (2 - a)) := by
    rw [measureReal_def, jointMeasure_def, Measure.compProd_apply MeasurableSet.of_discrete,
      lintegral_fintype]
    have hterm : ∀ x : PrefixSpace (fun _ => Bool) 1,
        (causalConvolve q x) (Prod.mk x ⁻¹' {z | z.1 0 ≠ z.2 0}) * th6Source 1 {x} =
          if x 0 = x 1 then (2 : ℝ≥0∞)⁻¹ * q 0 (yPrev₀, prefixPrev x) {!(x 0)} else 0 := fun x => by
      have hpre : Prod.mk x ⁻¹'
            {z : PrefixSpace (fun _ => Bool) 1 × PrefixSpace (fun _ => Bool) 1 |
              z.1 0 ≠ z.2 0} =
          {y : PrefixSpace (fun _ => Bool) 1 | y 0 = !(x 0)} := by
        ext y; cases hx : x 0 <;> cases hy : y 0 <;> simp [hx, hy]
      rw [hpre, hconv0 x !(x 0), th6Source_one_singleton]
      split_ifs <;> simp [mul_comm]
    simp_rw [hterm]
    rw [← Equiv.sum_comp prefixOneBoolEquiv.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    have h0 : ∀ u v : Bool, prefixOneBoolEquiv.symm (u, v) 0 = u ∧
        prefixOneBoolEquiv.symm (u, v) 1 = v := fun _ _ => ⟨rfl, rfl⟩
    simp only [h0, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    have h2inv : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    have hqT := hq0_eval (prefixPrev (prefixOneBoolEquiv.symm (true, true)))
    have hqF := hq0_eval (prefixPrev (prefixOneBoolEquiv.symm (false, false)))
    have hpT : prefixPrev (prefixOneBoolEquiv.symm (true, true)) 0 = true := by
      rw [prefixPrev_apply]; rfl
    have hpF : prefixPrev (prefixOneBoolEquiv.symm (false, false)) 0 = false := by
      rw [prefixPrev_apply]; rfl
    simp only [hpT, hpF, Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true] at hqT hqF
    rw [h2inv]
    simp only [← measureReal_def, Bool.not_true, Bool.not_false]
    rw [hqT, hqF, add_comm]
  rw [hP0_eq]
  have h1a : 0 < 1 + a := by linarith
  have h2a : 0 < 2 - a := by linarith
  have hden : 0 < 3 * (1 + a) * (2 - a) := by positivity
  have hdiff : (1 / 2) * ((1 - a) / (1 + a)) + (1 / 2) * (a / (2 - a)) - 1 / 3 =
      (2 * a - 1) ^ 2 / (3 * (1 + a) * (2 - a)) := by
    have h1a' : 1 + a ≠ 0 := h1a.ne'
    have h2a' : 2 - a ≠ 0 := h2a.ne'
    field_simp [h1a', h2a']; ring
  have hsq : 0 ≤ (2 * a - 1) ^ 2 / (3 * (1 + a) * (2 - a)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

private lemma binaryMutualInfo_add_slope_lower_bound {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    Real.log (4 / 3) - d * Real.log 2 ≤
      Real.log 2 + d * Real.log d + (1 - d) * Real.log (1 - d) := by
  have hkl1 : 0 ≤ (1 / 3 : ℝ) * klFun (3 * d) :=
    mul_nonneg (by norm_num) (klFun_nonneg (mul_nonneg (by norm_num) hd.1))
  have hkl2 : 0 ≤ (2 / 3 : ℝ) * klFun ((3 / 2 : ℝ) * (1 - d)) :=
    mul_nonneg (by norm_num) (klFun_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd.2)))
  have hid1 : (1 / 3 : ℝ) * klFun (3 * d) =
      d * Real.log 3 + d * Real.log d + 1 / 3 - d := by
    rcases eq_or_lt_of_le hd.1 with rfl | hd_pos
    · simp [klFun_zero]
    · rw [klFun_apply, Real.log_mul (by norm_num) hd_pos.ne']; ring
  have hid2 : (2 / 3 : ℝ) * klFun ((3 / 2 : ℝ) * (1 - d)) =
      (1 - d) * (Real.log 3 - Real.log 2) + (1 - d) * Real.log (1 - d) + 2 / 3 - (1 - d) := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hd.2) with h1d | h1d
    · have hd1 : d = 1 := by linarith
      subst hd1
      simp [klFun_zero]
    · rw [klFun_apply, Real.log_mul (by norm_num) h1d.ne', Real.log_div (by norm_num) (by norm_num)]
      ring
  have hlog43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [hid1] at hkl1
  rw [hid2] at hkl2
  rw [hlog43]
  linarith

private lemma th6_gibbs_lagrangian_strict_gt
    (ν : ∀ i : Fin 2, Kernel (PastSpace (fun _ => Bool) i.val) Bool)
    [∀ i, IsMarkovKernel (ν i)]
    (q : CausalKernelSeq (fun _ => Bool) (fun _ => Bool) 1)
    (hq : IsGibbsCausalKernelSeq (th6Distortion 1) (-Real.log 2) ν q) :
    (causalInfoRateDistortion (th6Source 1) (th6Distortion 1) (1 / 5)).toReal <
      causalLagrangian (th6Source 1) (th6Distortion 1) (1 / 5) (-Real.log 2)
        (causalConvolve q) := by
  have hs : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_pos (by norm_num)).le
  have : ∀ i, IsMarkovKernel (q i) := fun i => by
    have := isMarkovKernel_gibbsStepKernel (th6Distortion 1) (th6Distortion_meas 1)
      (th6Distortion_nonneg 1) hs ν i
    have heq : q i = gibbsStepKernel (th6Distortion 1) (-Real.log 2) ν i := by
      ext p s; rw [hq i p]
    rw [heq]; infer_instance
  have hmi_fin : causalMutualInfo (th6Source 1) (causalConvolve q) ≠ ∞ :=
    th6_all_markov_finite_mutualInfo (causalConvolve q)
  rcases th6_map_prod_decide_eq_uniform (causalConvolve q) 1 with ⟨hd1_0, hd1_1, hmi_lb_enn⟩
  have hmi_lb :
      Real.log 2 +
          (jointMeasure (th6Source 1) (causalConvolve q)).real {z | z.1 1 ≠ z.2 1} *
            Real.log ((jointMeasure (th6Source 1) (causalConvolve q)).real {z | z.1 1 ≠ z.2 1}) +
          (1 - (jointMeasure (th6Source 1) (causalConvolve q)).real {z | z.1 1 ≠ z.2 1}) *
            Real.log (1 - (jointMeasure (th6Source 1) (causalConvolve q)).real
              {z | z.1 1 ≠ z.2 1}) ≤
        (causalMutualInfo (th6Source 1) (causalConvolve q)).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hmi_fin).mp hmi_lb_enn
  have hbin_lb := binaryMutualInfo_add_slope_lower_bound ⟨hd1_0, hd1_1⟩
  have hδ0 : 1 / 3 ≤
      (jointMeasure (th6Source 1) (causalConvolve q)).real {z | z.1 0 ≠ z.2 0} :=
    th6_gibbs_step0_dist ν q hq
  have hexp := th6_expectedDistortion_eq (causalConvolve q)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlag_lb : (1 / 2 : ℝ) * Real.log (4 / 3) - (1 / 30 : ℝ) * Real.log 2 ≤
      causalLagrangian (th6Source 1) (th6Distortion 1) (1 / 5) (-Real.log 2)
        (causalConvolve q) := by
    rw [causalLagrangian_def, hexp]
    norm_num
    nlinarith [hmi_lb, hbin_lb, hδ0, hlog2_pos]
  have hR_nonneg : 0 ≤ Real.log 2 + (1 / 5 : ℝ) * Real.log (1 / 5) +
      (1 - 1 / 5 : ℝ) * Real.log (1 - 1 / 5) := by
    have hbin := Real.binEntropy_le_log_two (p := (1 / 5 : ℝ))
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def] at hbin
    dsimp only at hbin
    linarith
  have hR_val : (causalInfoRateDistortion (th6Source 1) (th6Distortion 1) (1 / 5)).toReal =
      (13 / 10 : ℝ) * Real.log 2 - (1 / 2 : ℝ) * Real.log 5 := by
    rw [th6_causalInfoRateDistortion_eq (by norm_num),
      ENNReal.toReal_ofReal (div_nonneg hR_nonneg (by norm_num)),
      show (1 - 1 / 5 : ℝ) = 4 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub, Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; ring
  have hlog43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h108_125 : 2 * Real.log 2 + 3 * Real.log 3 < 3 * Real.log 5 := by
    have hpow : (2 : ℝ) ^ 2 * (3 : ℝ) ^ 3 < (5 : ℝ) ^ 3 := by norm_num
    have hlt := Real.log_lt_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlt
    norm_num at hlt ⊢; exact hlt
  rw [hR_val]
  rw [hlog43] at hlag_lb
  linarith

end Th6Counterexample

/-- **Disproof of Theorem 4.3 (`th6`, Eqs. (14)–(15))**: Even on finite homogeneous alphabets
(`Bool`), under strict-sense source stationarity (`IsStationarySource`), single-letter nonnegative
distortion (`IsSingleLetterDistortion`), `0 < R_{0,n}^c(D) < ∞`, and even when the true optimal
causal channel satisfies Assumption 4.1 (`IsStationaryCausalSeq`), there do **not** exist a dual
optimal multiplier `s ≤ 0` of Eq. (13) and an Eq. (14) Gibbs causal kernel sequence `q` attaining
the Eq. (13) Lagrangian infimum. (The positive backward Bellman dynamic programming repair is proved
in `Papers.arxiv_1202_0895.BellmanOptimal`.) -/
theorem optimalKernel_th6_false :
    ¬ (∀ (X₀ Y₀ : Type) [MeasurableSpace X₀] [MeasurableSpace Y₀]
      (μ : ∀ n, Measure (PrefixSpace (fun _ => X₀) n))
      [∀ n, IsProbabilityMeasure (μ n)]
      (ρ : ∀ n, DistortionSeq (fun _ => X₀) (fun _ => Y₀) n)
      (n : ℕ) (D : ℝ),
      IsStationarySource μ →
      IsSingleLetterDistortion ρ →
      (∀ i x y, 0 ≤ ρ n i x y) →
      0 < causalInfoRateDistortion (μ n) (ρ n) D →
      causalInfoRateDistortion (μ n) (ρ n) D ≠ ∞ →
      (∃ κOpt ∈ feasibleCausalKernels (μ n) (ρ n) D,
        causalMutualInfo (μ n) κOpt / (n + 1 : ℝ≥0∞) =
          causalInfoRateDistortion (μ n) (ρ n) D ∧
        ∃ qOpt : CausalKernelSeq (fun _ => X₀) (fun _ => Y₀) n,
          (∀ i, IsMarkovKernel (qOpt i)) ∧
          κOpt = causalConvolve qOpt ∧
          IsStationaryCausalSeq (μ n) qOpt) →
      ∃ s ≤ (0 : ℝ),
        sInf (causalLagrangian (μ n) (ρ n) D s ''
          causalLagrangianDomain (μ n) (ρ n)) =
          (causalInfoRateDistortion (μ n) (ρ n) D).toReal ∧
        ∃ (ν : ∀ i : Fin (n + 1), Kernel (PastSpace (fun _ => Y₀) i.val) Y₀)
          (hν : ∀ i, IsMarkovKernel (ν i))
          (q : CausalKernelSeq (fun _ => X₀) (fun _ => Y₀) n),
          @IsGibbsCausalKernelSeq (fun _ => X₀) (fun _ => Y₀) _ _ _ (ρ n) s ν hν q ∧
          causalConvolve q ∈ causalLagrangianDomain (μ n) (ρ n) ∧
          causalLagrangian (μ n) (ρ n) D s (causalConvolve q) =
            sInf (causalLagrangian (μ n) (ρ n) D s ''
              causalLagrangianDomain (μ n) (ρ n))) := by
  intro hthm
  have hD : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by norm_num
  have hD1 : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hR_pos_real : 0 < Real.log 2 + (1 / 5 : ℝ) * Real.log (1 / 5) +
      (1 - 1 / 5 : ℝ) * Real.log (1 - 1 / 5) := by
    have hpow : (5 : ℝ) ^ 5 < (2 : ℝ) ^ 13 := by norm_num
    have hlt := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlt
    rw [show (1 - 1 / 5 : ℝ) = 4 / 5 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub, Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at hlt ⊢; linarith
  have hR_pos : 0 < causalInfoRateDistortion (th6Source 1) (th6Distortion 1) (1 / 5) := by
    rw [th6_causalInfoRateDistortion_eq hD, ENNReal.ofReal_pos]
    exact div_pos hR_pos_real (by norm_num)
  have hR_fin : causalInfoRateDistortion (th6Source 1) (th6Distortion 1) (1 / 5) ≠ ∞ := by
    rw [th6_causalInfoRateDistortion_eq hD]; exact ENNReal.ofReal_ne_top
  have hmarkovOpt : ∀ i, IsMarkovKernel (th6CopySeq (1 / 5) i) := isMarkovKernel_th6CopySeq hD1
  have hprobOpt : IsProbabilityMeasure
      (jointMeasure (th6Source 1) (causalConvolve (th6CopySeq (1 / 5)))) := by
    rw [jointMeasure_def]; infer_instance
  have hopt_feas : causalConvolve (th6CopySeq (1 / 5)) ∈
      feasibleCausalKernels (th6Source 1) (th6Distortion 1) (1 / 5) :=
    (mem_feasibleCausalKernels_iff).mpr
      ⟨causalConvolve_mem_causalChannelSet _, Integrable.of_finite,
        (th6CopySeq_expectedDistortion hD1).le⟩
  have hopt_eq : causalMutualInfo (th6Source 1) (causalConvolve (th6CopySeq (1 / 5))) /
      ((1 : ℕ) + 1 : ℝ≥0∞) =
      causalInfoRateDistortion (th6Source 1) (th6Distortion 1) (1 / 5) := by
    rw [th6CopySeq_causalMutualInfo hD1, th6_causalInfoRateDistortion_eq hD,
      show ((1 : ℕ) : ℝ≥0∞) + 1 = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hopt_witness :
      ∃ κOpt ∈ feasibleCausalKernels (th6Source 1) (th6Distortion 1) (1 / 5),
        causalMutualInfo (th6Source 1) κOpt / ((1 : ℕ) + 1 : ℝ≥0∞) =
          causalInfoRateDistortion (th6Source 1) (th6Distortion 1) (1 / 5) ∧
        ∃ qOpt : CausalKernelSeq (fun _ => Bool) (fun _ => Bool) 1,
          (∀ i, IsMarkovKernel (qOpt i)) ∧
          κOpt = causalConvolve qOpt ∧
          IsStationaryCausalSeq (th6Source 1) qOpt :=
    ⟨causalConvolve (th6CopySeq (1 / 5)), hopt_feas, hopt_eq, th6CopySeq (1 / 5),
      hmarkovOpt, rfl, th6CopySeq_stationary hD1⟩
  rcases hthm Bool Bool th6Source th6Distortion 1 (1 / 5) th6Source_stationary
      th6Distortion_singleLetter (th6Distortion_nonneg 1) hR_pos hR_fin hopt_witness with
    ⟨s, hs, hs_att, ν, hν, q, hgibbs, _, hlag_eq⟩
  have hs_neg : s = -Real.log 2 := th6_dual_slope_eq_neg_log_two hs hs_att
  subst hs_neg
  have hgt := th6_gibbs_lagrangian_strict_gt ν q hgibbs
  linarith

end Papers.arxiv_1202_0895
