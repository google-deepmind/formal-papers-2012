module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shiri, "Galerkin method for linear
   Integral-Algebraic Equations of index 1", arXiv:1212.3802 (v1),
   https://arxiv.org/abs/1212.3802. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralEquation.Compact
public import Papers.arxiv_1212_3802.VolterraOperator
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.IntegralEquation.Volterra.CazenaveScialom
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Compactness and Invertibility of the Indirect Volterra Operators

This module formalizes, under standard Lean axioms, Lemma 3.1 (`\\label{s21}`) for the
$2 \\times 2$ substituted Fredholm--Volterra operator $K$ (`indirectVolterraCLM`) and the raw
indirect integral operator $W$ (`indirectRawVolterraCLM`), the norm-convergent $2 \\times 2$
continuous ramp approximation $K_n \\to K$, the Volterra causal eigenvalue-free Gronwall proof
establishing injectivity of $I - K$, bijectivity of $I - K$ and $A - W$ via the Fredholm
alternative, and the identification of classical continuous solutions with `L2ProdIcc T` solutions
from Section 3 of B. Shiri, *"Galerkin method for linear Integral-Algebraic Equations of
index 1"*, `arXiv:1212.3802v1`.

## Main declarations

* Compactness & $2 \\times 2$ ramp approximation: `isCompactOperator_indirectVolterraCLM`,
  `isCompactOperator_indirectRawVolterraCLM`, `indirectRampCLM`, `tendsto_indirectRampCLM`.
* Invertibility of $I - K$ and $A - W$ and solution identification:
  `bijective_id_sub_indirectVolterraCLM`, `bijective_lowerTri_sub_indirectRawVolterraCLM`,
  `toL2Prod_eq_unique_solution`.

## Source correspondence

* `galer.tex`, §3, Lemma 3.1 `\\label{s21}` (lines 277–312):
  `isCompactOperator_indirectVolterraCLM`, `isCompactOperator_indirectRawVolterraCLM`,
  `indirectRampCLM`, `tendsto_indirectRampCLM`.
* `galer.tex`, §3, invertibility of $I - K$ (lines 314–318):
  `bijective_id_sub_indirectVolterraCLM`, `bijective_lowerTri_sub_indirectRawVolterraCLM`,
  `toL2Prod_eq_unique_solution`.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_1212_3802

section VolterraInvertibility

/-! ### 4. Compactness of $K$, Ramp Approximation of $K$, and Invertibility of $I - K$ -/

/-- **Compactness of the substituted Fredholm--Volterra operator:**
`indirectVolterraCLM` is compact on `L2ProdIcc T`. -/
theorem isCompactOperator_indirectVolterraCLM {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    IsCompactOperator (indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne) := by
  rw [indirectVolterraCLM_def]
  exact isCompactOperator_blockL2CLM
    (isCompactOperator_causalIntegralCLM hT _ _)
    (isCompactOperator_causalIntegralCLM hT _ _)
    (isCompactOperator_causalIntegralCLM hT _ _)
    (isCompactOperator_causalIntegralCLM hT _ _)

/-- **Compactness of the raw indirect integral operator $W$** on `L2ProdIcc T`. -/
theorem isCompactOperator_indirectRawVolterraCLM {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    IsCompactOperator (indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne) := by
  have hd22 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₂ p.1 p.1) (iaeTriangle T) :=
    hk₂₂.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ mem_iaeTriangle.mpr ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
        le_rfl, (mem_iaeTriangle.mp hp).2.2⟩
  have hne : ∀ p ∈ iaeTriangle T, k₂₂ p.1 p.1 ≠ 0 :=
    fun _ hp ↦ hk₂₂_ne _ ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
      (mem_iaeTriangle.mp hp).2.2⟩
  have hk21_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s)
      (iaeTriangle T) :=
    (((continuousOn_const (c := (1 : ℝ))).div hd22 hne).neg).mul (continuousOn_partialT hT hk₂₁)
  have hk22_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s)
      (iaeTriangle T) :=
    (((continuousOn_const (c := (1 : ℝ))).div hd22 hne).neg).mul (continuousOn_partialT hT hk₂₂)
  rw [indirectRawVolterraCLM_def hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne hk21_raw hk22_raw]
  exact isCompactOperator_blockL2CLM
    (isCompactOperator_causalIntegralCLM hT _ _)
    (isCompactOperator_causalIntegralCLM hT _ _)
    (isCompactOperator_causalIntegralCLM hT _ _)
    (isCompactOperator_causalIntegralCLM hT _ _)

/-- Continuous $2 \times 2$ ramp approximation $K_n$ to `indirectVolterraCLM` on `L2ProdIcc T`. -/
noncomputable def indirectRampCLM {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    L2ProdIcc T →L[ℝ] L2ProdIcc T :=
  let hk2 := continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  blockL2CLM
    (repairedRampCLM hT k₁₁ hk₁₁ hn)
    (repairedRampCLM hT k₁₂ hk₁₂ hn)
    (repairedRampCLM hT _ hk2.1 hn)
    (repairedRampCLM hT _ hk2.2 hn)

/-- Definitional expansion of `indirectRampCLM` as a `blockL2CLM`. -/
theorem indirectRampCLM_def {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    indirectRampCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne hn =
      blockL2CLM
        (repairedRampCLM hT k₁₁ hk₁₁ hn)
        (repairedRampCLM hT k₁₂ hk₁₂ hn)
        (repairedRampCLM hT _ (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).1 hn)
        (repairedRampCLM hT _ (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).2 hn) := by
  rfl

/-- Operator-norm convergence of `indirectRampCLM` to `indirectVolterraCLM` as `n → ∞`. -/
theorem tendsto_indirectRampCLM {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        ‖indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne -
          indirectRampCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne hn‖
      else 0) atTop (𝓝 0) := by
  have hk2 := continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  let d11 : ℕ → ℝ := fun n ↦
    if hn : 1 ≤ n then ‖causalIntegralCLM hT k₁₁ hk₁₁ - repairedRampCLM hT k₁₁ hk₁₁ hn‖ else 0
  let d12 : ℕ → ℝ := fun n ↦
    if hn : 1 ≤ n then ‖causalIntegralCLM hT k₁₂ hk₁₂ - repairedRampCLM hT k₁₂ hk₁₂ hn‖ else 0
  let d21 : ℕ → ℝ := fun n ↦
    if hn : 1 ≤ n then ‖causalIntegralCLM hT _ hk2.1 - repairedRampCLM hT _ hk2.1 hn‖ else 0
  let d22 : ℕ → ℝ := fun n ↦
    if hn : 1 ≤ n then ‖causalIntegralCLM hT _ hk2.2 - repairedRampCLM hT _ hk2.2 hn‖ else 0
  have h11 : Tendsto d11 atTop (𝓝 0) := tendsto_repairedRampCLM hT k₁₁ hk₁₁
  have h12 : Tendsto d12 atTop (𝓝 0) := tendsto_repairedRampCLM hT k₁₂ hk₁₂
  have h21 : Tendsto d21 atTop (𝓝 0) := tendsto_repairedRampCLM hT _ hk2.1
  have h22 : Tendsto d22 atTop (𝓝 0) := tendsto_repairedRampCLM hT _ hk2.2
  have hsum_lim : Tendsto (fun n ↦
      Real.sqrt (2 * (d11 n ^ 2 + d12 n ^ 2 + d21 n ^ 2 + d22 n ^ 2))) atTop (𝓝 0) := by
    have hinner : Tendsto (fun n ↦ 2 * (d11 n ^ 2 + d12 n ^ 2 + d21 n ^ 2 + d22 n ^ 2))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun n ↦ d11 n ^ 2 + d12 n ^ 2 + d21 n ^ 2 + d22 n ^ 2) atTop (𝓝 0) := by
        simpa using (((h11.pow 2).add (h12.pow 2)).add (h21.pow 2)).add (h22.pow 2)
      simpa using hsq.const_mul 2
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hinner
    simpa [Function.comp_def] using hcomp
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by
    split_ifs with hn
    · exact norm_nonneg _
    · exact le_rfl) ?_ hsum_lim
  filter_upwards [eventually_ge_atTop 1] with n hn
  split_ifs with h
  · have hnorm := norm_blockL2CLM_sub_le
      (causalIntegralCLM hT k₁₁ hk₁₁) (causalIntegralCLM hT k₁₂ hk₁₂)
      (causalIntegralCLM hT _ hk2.1) (causalIntegralCLM hT _ hk2.2)
      (repairedRampCLM hT k₁₁ hk₁₁ hn) (repairedRampCLM hT k₁₂ hk₁₂ hn)
      (repairedRampCLM hT _ hk2.1 hn) (repairedRampCLM hT _ hk2.2 hn)
    rw [indirectVolterraCLM_def, indirectRampCLM_def]
    dsimp only [d11, d12, d21, d22]
    split_ifs
    exact hnorm
  · exact absurd hn h

private lemma ae_zero_of_volterra_eigen {T : ℝ} (hT : 0 < T) {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (u : L2ProdIcc T)
    (hu : indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne u = u) :
    u = 0 := by
  have hk2 := continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  obtain ⟨M11, hM11_0, hM11⟩ := exists_bound_clampTriangle hT.le hk₁₁
  obtain ⟨M12, _, hM12⟩ := exists_bound_clampTriangle hT.le hk₁₂
  obtain ⟨M21, _, hM21⟩ := exists_bound_clampTriangle hT.le hk2.1
  obtain ⟨M22, _, hM22⟩ := exists_bound_clampTriangle hT.le hk2.2
  let M : ℝ := max (max M11 M12) (max M21 M22)
  have hM0 : 0 ≤ M := le_trans hM11_0 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hb11 : ∀ t s, (t, s) ∈ iaeTriangle T → |k₁₁ t s| ≤ M := fun t s hts ↦ by
    have heq := clampTriangle_eq_of_mem (g := k₁₁) hts
    rw [← heq]
    exact (hM11 t s).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hb12 : ∀ t s, (t, s) ∈ iaeTriangle T → |k₁₂ t s| ≤ M := fun t s hts ↦ by
    have heq := clampTriangle_eq_of_mem (g := k₁₂) hts
    rw [← heq]
    exact (hM12 t s).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hb21 : ∀ t s, (t, s) ∈ iaeTriangle T →
      |(-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s)| ≤ M :=
    fun t s hts ↦ by
      have heq := clampTriangle_eq_of_mem
        (g := fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) hts
      rw [← heq]
      exact (hM21 t s).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hb22 : ∀ t s, (t, s) ∈ iaeTriangle T →
      |(-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s)| ≤ M :=
    fun t s hts ↦ by
      have heq := clampTriangle_eq_of_mem
        (g := fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) hts
      rw [← heq]
      exact (hM22 t s).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hfst_eq : causalIntegralCLM hT k₁₁ hk₁₁ u.fst +
      causalIntegralCLM hT k₁₂ hk₁₂ u.snd = u.fst := by
    have := congrArg WithLp.fst hu
    simpa only [indirectVolterraCLM_fst] using this
  have hsnd_eq : causalIntegralCLM hT _ hk2.1 u.fst +
      causalIntegralCLM hT _ hk2.2 u.snd = u.snd := by
    have := congrArg WithLp.snd hu
    simpa only [indirectVolterraCLM_snd] using this
  have hae1 : (u.fst : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
      (∫ s in (0 : ℝ)..t, k₁₁ t s * u.fst s) + ∫ s in (0 : ℝ)..t, k₁₂ t s * u.snd s := by
    refine ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) ?_
    filter_upwards [Lp.coeFn_add (causalIntegralCLM hT k₁₁ hk₁₁ u.fst)
        (causalIntegralCLM hT k₁₂ hk₁₂ u.snd),
      coeFn_causalIntegralCLM hT k₁₁ hk₁₁ u.fst,
      coeFn_causalIntegralCLM hT k₁₂ hk₁₂ u.snd] with t hadd h1 h2
    have hL : (u.fst : ℝ → ℝ) t =
        ((causalIntegralCLM hT k₁₁ hk₁₁ u.fst + causalIntegralCLM hT k₁₂ hk₁₂ u.snd : L2Icc T) :
          ℝ → ℝ) t := by rw [hfst_eq]
    rw [hL, hadd, Pi.add_apply, h1, h2]
  have hae2 : (u.snd : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦
      (∫ s in (0 : ℝ)..t,
        (-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) * u.fst s) +
      ∫ s in (0 : ℝ)..t,
        (-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) * u.snd s := by
    refine ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) ?_
    filter_upwards [Lp.coeFn_add (causalIntegralCLM hT _ hk2.1 u.fst)
        (causalIntegralCLM hT _ hk2.2 u.snd),
      coeFn_causalIntegralCLM hT _ hk2.1 u.fst,
      coeFn_causalIntegralCLM hT _ hk2.2 u.snd] with t hadd h1 h2
    have hL : (u.snd : ℝ → ℝ) t =
        ((causalIntegralCLM hT _ hk2.1 u.fst + causalIntegralCLM hT _ hk2.2 u.snd : L2Icc T) :
          ℝ → ℝ) t := by rw [hsnd_eq]
    rw [hL, hadd, Pi.add_apply, h1, h2]
  let g : ℝ → ℝ := fun s ↦ u.fst s ^ 2 + u.snd s ^ 2
  have h_u1_sq_int : Integrable (fun s ↦ u.fst s ^ 2) (volume.restrict (Icc 0 T)) :=
    (Lp.memLp u.fst).integrable_sq
  have h_u2_sq_int : Integrable (fun s ↦ u.snd s ^ 2) (volume.restrict (Icc 0 T)) :=
    (Lp.memLp u.snd).integrable_sq
  have hg_int : IntegrableOn g (Ioo 0 T) volume :=
    (Integrable.mono_measure (h_u1_sq_int.add h_u2_sq_int)
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
  have hint_u1 : ∀ {t : ℝ}, t ∈ Ioo 0 T → IntegrableOn (⇑u.fst) (Ioo 0 t) volume := by
    intro t ht
    have hmem : MemLp (⇑u.fst) 2 (volume.restrict (Ioo 0 t)) :=
      (Lp.memLp u.fst).mono_measure
        (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2.le)) le_rfl)
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 t)) := by
      have : Fact (volume (Ioo 0 t) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
      infer_instance
    exact memLp_one_iff_integrable.mp (hmem.mono_exponent (by norm_num))
  have hint_u2 : ∀ {t : ℝ}, t ∈ Ioo 0 T → IntegrableOn (⇑u.snd) (Ioo 0 t) volume := by
    intro t ht
    have hmem : MemLp (⇑u.snd) 2 (volume.restrict (Ioo 0 t)) :=
      (Lp.memLp u.snd).mono_measure
        (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2.le)) le_rfl)
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 t)) := by
      have : Fact (volume (Ioo 0 t) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
      infer_instance
    exact memLp_one_iff_integrable.mp (hmem.mono_exponent (by norm_num))
  have hCS_sq : ∀ {v : L2Icc T} {t : ℝ}, t ∈ Ioo 0 T →
      (∫ s in Ioo 0 t, |v s|) ^ 2 ≤ T * ∫ s in Ioo 0 t, v s ^ 2 := by
    intro v t ht
    have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 t)) := by
      have : Fact (volume (Ioo 0 t) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
      infer_instance
    have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Ioo 0 t)) :=
      memLp_const 1
    have hv_mem : MemLp (fun s ↦ |v s|) (ENNReal.ofReal 2) (volume.restrict (Ioo 0 t)) := by
      have hm := (Lp.memLp v).mono_measure
        (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2.le)) le_rfl)
      simpa using hm.norm
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioo 0 t))
      (by constructor <;> norm_num : (2 : ℝ).HolderConjugate 2)
      (Eventually.of_forall fun _ ↦ zero_le_one)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) h1_mem hv_mem
    have h_lhs : (∫ s in Ioo 0 t, 1 * |v s|) = ∫ s in Ioo 0 t, |v s| := by
      simp only [one_mul]
    have h_f1 : (∫ s in Ioo 0 t, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = t ^ ((2 : ℝ)⁻¹) := by
      have h1 : (∫ _ in Ioo 0 t, (1 : ℝ) ^ (2 : ℝ)) = t := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.1.le]
        ring
      rw [h1, one_div]
    have h_f2 : (∫ s in Ioo 0 t, |v s| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        (∫ s in Ioo 0 t, v s ^ 2) ^ ((2 : ℝ)⁻¹) := by
      have hr : (fun s ↦ |v s| ^ (2 : ℝ)) = fun s ↦ v s ^ 2 := funext fun s ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      rw [hr, one_div]
    rw [h_lhs, h_f1, h_f2] at hholder
    have hint_abs_nn : 0 ≤ ∫ s in Ioo 0 t, |v s| := integral_nonneg fun _ ↦ abs_nonneg _
    have hsq_le := pow_le_pow_left₀ hint_abs_nn hholder 2
    rw [mul_pow, ← Real.rpow_natCast (t ^ _),
      ← Real.rpow_natCast ((∫ s in Ioo 0 t, v s ^ 2) ^ _),
      ← Real.rpow_mul ht.1.le,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq_le
    norm_num at hsq_le
    exact hsq_le.trans (mul_le_mul_of_nonneg_right ht.2.le (integral_nonneg fun _ ↦ sq_nonneg _))
  have hg_ineq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      g t ≤ 0 + (8 * M ^ 2 * T) * ∫ s in Ioo 0 t, g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae1, hae2] with t ht ht1 ht2
    have hrow_sq : ∀ (q₁ q₂ : ℝ → ℝ → ℝ)
        (hq1 : ∀ s ∈ Icc 0 t, |q₁ t s| ≤ M) (hq2 : ∀ s ∈ Icc 0 t, |q₂ t s| ≤ M)
        (hq1_cont : ContinuousOn (fun s ↦ q₁ t s) (Icc 0 t))
        (hq2_cont : ContinuousOn (fun s ↦ q₂ t s) (Icc 0 t))
        (lhs : ℝ) (hlhs : lhs = (∫ s in (0 : ℝ)..t, q₁ t s * u.fst s) +
          ∫ s in (0 : ℝ)..t, q₂ t s * u.snd s),
        lhs ^ 2 ≤ 4 * M ^ 2 * T * ∫ s in Ioo 0 t, g s := by
      intro q₁ q₂ hq1 hq2 hq1_cont hq2_cont lhs hlhs
      have hbd : ∀ {v : L2Icc T} {q : ℝ → ℝ}
          (hq : ∀ s ∈ Icc 0 t, |q s| ≤ M) (hq_cont : ContinuousOn q (Icc 0 t))
          (hv_int : IntegrableOn (⇑v) (Ioo 0 t) volume),
          |∫ s in (0 : ℝ)..t, q s * v s| ≤ M * ∫ s in Ioo 0 t, |v s| := by
        intro v q hq hq_cont hv_int
        rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
        obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
        have hmem_q : MemLp q ⊤ (volume.restrict (Ioo 0 t)) :=
          MemLp.of_bound ((hq_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
            B (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hB s (Ioo_subset_Icc_self hs))
        have hint_qv : Integrable (fun s ↦ q s * v s) (volume.restrict (Ioo 0 t)) :=
          memLp_one_iff_integrable.mp (hmem_q.mul (memLp_one_iff_integrable.mpr hv_int))
        have hnorm_le : |∫ s in Ioo 0 t, q s * v s| ≤ ∫ s in Ioo 0 t, ‖q s * v s‖ :=
          MeasureTheory.norm_integral_le_integral_norm (fun s ↦ q s * v s)
        refine hnorm_le.trans ?_
        refine (integral_mono_ae hint_qv.norm (hv_int.norm.const_mul M) ?_).trans_eq ?_
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hq s (Ioo_subset_Icc_self hs)) (abs_nonneg _)
        · rw [MeasureTheory.integral_const_mul]
          rfl
      have h1_abs := hbd hq1 hq1_cont (hint_u1 ht)
      have h2_abs := hbd hq2 hq2_cont (hint_u2 ht)
      set A1 : ℝ := M * ∫ s in Ioo 0 t, |u.fst s|
      set A2 : ℝ := M * ∫ s in Ioo 0 t, |u.snd s|
      have h_tri : |lhs| ≤ A1 + A2 := by
        rw [hlhs]
        exact (abs_add_le _ _).trans (add_le_add h1_abs h2_abs)
      have h1_sq : A1 ^ 2 ≤ M ^ 2 * T * ∫ s in Ioo 0 t, u.fst s ^ 2 := by
        dsimp only [A1]
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCS_sq ht) (sq_nonneg M)
      have h2_sq : A2 ^ 2 ≤ M ^ 2 * T * ∫ s in Ioo 0 t, u.snd s ^ 2 := by
        dsimp only [A2]
        rw [mul_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hCS_sq ht) (sq_nonneg M)
      have hi1_sq : IntegrableOn (fun s ↦ u.fst s ^ 2) (Ioo 0 t) volume :=
        Integrable.mono_measure h_u1_sq_int
          (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2.le)) le_rfl)
      have hi2_sq : IntegrableOn (fun s ↦ u.snd s ^ 2) (Ioo 0 t) volume :=
        Integrable.mono_measure h_u2_sq_int
          (Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2.le)) le_rfl)
      set I1 : ℝ := ∫ s in Ioo 0 t, u.fst s ^ 2
      set I2 : ℝ := ∫ s in Ioo 0 t, u.snd s ^ 2
      have hgi : 0 ≤ ∫ s in Ioo 0 t, g s :=
        integral_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
      have h_mul_nn : 0 ≤ 2 * M ^ 2 * T * ∫ s in Ioo 0 t, g s := by positivity
      calc
        lhs ^ 2 = |lhs| ^ 2 := (sq_abs lhs).symm
        _ ≤ (A1 + A2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h_tri 2
        _ ≤ 2 * (A1 ^ 2 + A2 ^ 2) := by nlinarith [sq_nonneg (A1 - A2)]
        _ ≤ 2 * (M ^ 2 * T * I1 + M ^ 2 * T * I2) := by linarith [h1_sq, h2_sq]
        _ = 2 * M ^ 2 * T * (I1 + I2) := by ring
        _ = 2 * M ^ 2 * T * ∫ s in Ioo 0 t, g s := by rw [integral_add hi1_sq hi2_sq]
        _ ≤ 4 * M ^ 2 * T * ∫ s in Ioo 0 t, g s := by linarith
    have hsq1 := hrow_sq k₁₁ k₁₂
      (fun s hs ↦ hb11 t s (slice_mem_iaeTriangle' (Ioo_subset_Icc_self ht) hs))
      (fun s hs ↦ hb12 t s (slice_mem_iaeTriangle' (Ioo_subset_Icc_self ht) hs))
      (hk₁₁.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ slice_mem_iaeTriangle' (Ioo_subset_Icc_self ht) hs)
      (hk₁₂.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ slice_mem_iaeTriangle' (Ioo_subset_Icc_self ht) hs) (u.fst t) ht1
    have hsq2 := hrow_sq
      (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s)
      (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s)
      (fun s hs ↦ hb21 t s (slice_mem_iaeTriangle' (Ioo_subset_Icc_self ht) hs))
      (fun s hs ↦ hb22 t s (slice_mem_iaeTriangle' (Ioo_subset_Icc_self ht) hs))
      (hk2.1.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ slice_mem_iaeTriangle' (Ioo_subset_Icc_self ht) hs)
      (hk2.2.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ slice_mem_iaeTriangle' (Ioo_subset_Icc_self ht) hs) (u.snd t) ht2
    dsimp only [g]
    linarith
  have hg_zero_ae := MeasureTheory.ae_le_mul_exp_of_ae_le_add_setIntegral_const
    (by positivity : 0 ≤ 8 * M ^ 2 * T) hg_int hg_ineq
  have h_le_res : volume.restrict (Icc (0 : ℝ) T) ≤ volume.restrict (Ioo (0 : ℝ) T) :=
    ((Measure.restrict_congr_set Ioo_ae_eq_Icc).symm).le
  have hu1_zero : u.fst = 0 := by
    refine Lp.ext ?_
    have h_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), u.fst t = (0 : ℝ → ℝ) t := by
      filter_upwards [hg_zero_ae] with t hgt
      rw [zero_mul] at hgt
      have hsq : u.fst t ^ 2 ≤ 0 := (le_add_of_nonneg_right (sq_nonneg (u.snd t))).trans hgt
      have hsq0 : u.fst t ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have h_icc : (u.fst : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] (0 : ℝ → ℝ) :=
      ae_mono h_le_res h_ae
    exact h_icc.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) T))).symm
  have hu2_zero : u.snd = 0 := by
    refine Lp.ext ?_
    have h_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), u.snd t = (0 : ℝ → ℝ) t := by
      filter_upwards [hg_zero_ae] with t hgt
      rw [zero_mul] at hgt
      have hsq : u.snd t ^ 2 ≤ 0 := (le_add_of_nonneg_left (sq_nonneg (u.fst t))).trans hgt
      have hsq0 : u.snd t ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq0
    have h_icc : (u.snd : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] (0 : ℝ → ℝ) :=
      ae_mono h_le_res h_ae
    exact h_icc.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Icc (0 : ℝ) T))).symm
  exact WithLp.ofLp_injective 2 (Prod.ext hu1_zero hu2_zero)

/-- **Invertibility of $I - K$ on $(L^2([0, T]))^2$:**
via the Fredholm alternative (`IsCompactOperator.hasEigenvalue_or_mem_resolventSet`), since
$K = \mathrm{indirectVolterraCLM}$ is compact and has no eigenvalue $1$ (Volterra causal
uniqueness), $I - K$ is bijective on `L2ProdIcc T`. -/
theorem bijective_id_sub_indirectVolterraCLM {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    Function.Bijective
      (ContinuousLinearMap.id ℝ (L2ProdIcc T) -
        indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne) := by
  let K := indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  have hK : IsCompactOperator K :=
    isCompactOperator_indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  have hno_eig : ¬ Module.End.HasEigenvalue (K : Module.End ℝ (L2ProdIcc T)) 1 := by
    intro heig
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    have hKv : K v = v := by simpa [Module.End.HasEigenvector] using hv.apply_eq_smul
    exact hv.2 (ae_zero_of_volterra_eigen hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne v hKv)
  have hres := (hK.hasEigenvalue_or_mem_resolventSet one_ne_zero).resolve_left hno_eig
  rw [spectrum.mem_resolventSet_iff] at hres
  have h_id_eq : algebraMap ℝ (L2ProdIcc T →L[ℝ] L2ProdIcc T) 1 - K =
      ContinuousLinearMap.id ℝ (L2ProdIcc T) - K := by
    ext v; simp [Algebra.algebraMap_eq_smul_one]
  rw [h_id_eq] at hres
  exact ContinuousLinearMap.isUnit_iff_bijective.mp hres

/-- **Bijectivity of the raw lower-triangular operator $A - W$** on `L2ProdIcc T`, deduced from
`bijective_id_sub_indirectVolterraCLM` and `id_sub_indirectVolterraCLM_eq_comp`. -/
theorem bijective_lowerTri_sub_indirectRawVolterraCLM {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    Function.Bijective
      (lowerTriCLM (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
        indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne) := by
  let M := diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne
  let L := lowerTriCLM M -
    indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  have hcomp : ContinuousLinearMap.id ℝ (L2ProdIcc T) -
      indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne =
      lowerTriCLM (-M) ∘L L :=
    id_sub_indirectVolterraCLM_eq_comp hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  have hunit_comp : IsUnit (lowerTriCLM (-M) ∘L L) := by
    rw [← hcomp, ContinuousLinearMap.isUnit_iff_bijective]
    exact bijective_id_sub_indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  have hunit_M : IsUnit (lowerTriCLM M) := isUnit_lowerTriCLM M
  have hL_eq : L = lowerTriCLM M ∘L (lowerTriCLM (-M) ∘L L) := by
    rw [← ContinuousLinearMap.comp_assoc, lowerTriCLM_comp, add_neg_cancel, lowerTriCLM_zero,
      ContinuousLinearMap.id_comp]
  change Function.Bijective L
  rw [← ContinuousLinearMap.isUnit_iff_bijective, hL_eq]
  exact hunit_M.mul hunit_comp

/-- Exact identification: if `(x, y)` is a continuous solution of `IsSemiExplicitIAESolution`,
then its embedding into `L2ProdIcc T` solves `(I - K) u = F` (and `(A - W) u = G`). -/
theorem toL2Prod_eq_unique_solution {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (hsol : IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y) :
    (ContinuousLinearMap.id ℝ (L2ProdIcc T) -
        indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
      (WithLp.toLp 2
        (toL2Icc x (isSemiExplicitIAESolution_iff.mp hsol).1,
         toL2Icc y (isSemiExplicitIAESolution_iff.mp hsol).2.1)) =
      indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne := by
  have hx := (isSemiExplicitIAESolution_iff.mp hsol).1
  have hy := (isSemiExplicitIAESolution_iff.mp hsol).2.1
  have hind := (isSemiExplicitIAESolution_iff_isIndirectVolterraSolution hT hf₂ hf₂0
    hk₂₁ hk₂₂ hk₂₂_ne).mp hsol
  have hrat : ContinuousOn (fun t ↦ k₂₁ t t / k₂₂ t t) (Icc 0 T) :=
    (hk₂₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
      fun _ ht ↦ diag_mem_iaeTriangle' ht).div
      (hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
        fun _ ht ↦ diag_mem_iaeTriangle' ht) hk₂₂_ne
  have hd22 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₂ p.1 p.1) (iaeTriangle T) :=
    hk₂₂.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ mem_iaeTriangle.mpr ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
        le_rfl, (mem_iaeTriangle.mp hp).2.2⟩
  have hne : ∀ p ∈ iaeTriangle T, k₂₂ p.1 p.1 ≠ 0 :=
    fun _ hp ↦ hk₂₂_ne _ ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
      (mem_iaeTriangle.mp hp).2.2⟩
  have hk21_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s)
      (iaeTriangle T) :=
    (((continuousOn_const (c := (1 : ℝ))).div hd22 hne).neg).mul (continuousOn_partialT hT hk₂₁)
  have hk22_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s)
      (iaeTriangle T) :=
    (((continuousOn_const (c := (1 : ℝ))).div hd22 hne).neg).mul (continuousOn_partialT hT hk₂₂)
  have hV11 := continuousOn_volterraIntegral hk₁₁ hx
  have hV12 := continuousOn_volterraIntegral hk₁₂ hy
  have hV21 := continuousOn_volterraIntegral hk21_raw hx
  have hV22 := continuousOn_volterraIntegral hk22_raw hy
  have hraw : (lowerTriCLM (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
      indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
      (WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy)) =
      indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · have hL_fst : ((lowerTriCLM
            (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
            indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
            (WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy))).fst =
          toL2Icc x hx - (causalIntegralCLM hT k₁₁ hk₁₁ (toL2Icc x hx) +
            causalIntegralCLM hT k₁₂ hk₁₂ (toL2Icc y hy)) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, WithLp.sub_fst, lowerTriCLM_fst,
          indirectRawVolterraCLM_fst, WithLp.toLp_fst, WithLp.toLp_snd]
      have hR_fst : (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne).fst = toL2Icc f₁ hf₁ :=
        indirectRawRHS_fst hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne
      change ((lowerTriCLM
            (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
            indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
            (WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy))).fst =
          (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne).fst
      rw [hL_fst, hR_fst, causalIntegralCLM_toL2Icc hT hk₁₁ hx hV11,
        causalIntegralCLM_toL2Icc hT hk₁₂ hy hV12, ← toL2Icc_add, ← toL2Icc_sub]
      refine toL2Icc_congr _ _ fun t ht ↦ ?_
      have hi1 : IntervalIntegrable (fun s ↦ k₁₁ t s * x s) volume 0 t :=
        (((hk₁₁.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hs ↦ slice_mem_iaeTriangle' ht hs).mul
          (hx.mono (Icc_subset_Icc_right ht.2))).mono
          (by rw [uIcc_of_le ht.1])).intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ k₁₂ t s * y s) volume 0 t :=
        (((hk₁₂.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hs ↦ slice_mem_iaeTriangle' ht hs).mul
          (hy.mono (Icc_subset_Icc_right ht.2))).mono
          (by rw [uIcc_of_le ht.1])).intervalIntegrable
      have heq1 := (isIndirectVolterraSolution_iff.mp hind).2.2.1 t ht
      rw [intervalIntegral.integral_add hi1 hi2] at heq1
      linarith
    · have hL_snd : ((lowerTriCLM
            (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
            indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
            (WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy))).snd =
          (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne (toL2Icc x hx) +
            toL2Icc y hy) -
          (causalIntegralCLM hT _ hk21_raw (toL2Icc x hx) +
            causalIntegralCLM hT _ hk22_raw (toL2Icc y hy)) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, WithLp.sub_snd, lowerTriCLM_snd,
          WithLp.toLp_fst, WithLp.toLp_snd]
        rw [indirectRawVolterraCLM_snd hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
          hk21_raw hk22_raw (WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy))]
        rfl
      have hneg_div : ContinuousOn (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) (Icc 0 T) :=
        ((hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).div
          (hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
            fun _ ht ↦ diag_mem_iaeTriangle' ht) hk₂₂_ne).neg
      have hR_snd : (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne).snd =
          toL2Icc (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) hneg_div :=
        indirectRawRHS_snd hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne hneg_div
      have hmul_x :
          diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne (toL2Icc x hx) =
            toL2Icc (fun t ↦ (k₂₁ t t / k₂₂ t t) * x t) (hrat.mul hx) := by
        rw [diagRatioMulCLM_def k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne hrat]
        exact mulIccCLM_toL2Icc hrat hx
      have hc1 : causalIntegralCLM hT _ hk21_raw (toL2Icc x hx) =
          toL2Icc (fun t ↦ ∫ s in (0 : ℝ)..t, -(1 / k₂₂ t t) * partialT T k₂₁ t s * x s) hV21 :=
        causalIntegralCLM_toL2Icc hT hk21_raw hx hV21
      have hc2 : causalIntegralCLM hT _ hk22_raw (toL2Icc y hy) =
          toL2Icc (fun t ↦ ∫ s in (0 : ℝ)..t, -(1 / k₂₂ t t) * partialT T k₂₂ t s * y s) hV22 :=
        causalIntegralCLM_toL2Icc hT hk22_raw hy hV22
      change ((lowerTriCLM
            (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
            indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
            (WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy))).snd =
          (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne).snd
      rw [hL_snd, hR_snd, hmul_x, hc1, hc2, ← toL2Icc_add, ← toL2Icc_add, ← toL2Icc_sub]
      refine toL2Icc_congr _ _ fun t ht ↦ ?_
      have hi1 : IntervalIntegrable (fun s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s * x s)
          volume 0 t :=
        ((hk21_raw.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hs ↦ slice_mem_iaeTriangle' ht hs).mul
          (hx.mono (Icc_subset_Icc_right ht.2))).mono
          (by rw [uIcc_of_le ht.1]) |>.intervalIntegrable
      have hi2 : IntervalIntegrable (fun s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s * y s)
          volume 0 t :=
        ((hk22_raw.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hs ↦ slice_mem_iaeTriangle' ht hs).mul
          (hy.mono (Icc_subset_Icc_right ht.2))).mono
          (by rw [uIcc_of_le ht.1]) |>.intervalIntegrable
      have heq2 := (isIndirectVolterraSolution_iff.mp hind).2.2.2 t ht
      have hint_eq : (∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
            (1 / k₂₂ t t) * partialT T k₂₂ t s * y s)) =
          -((∫ s in (0 : ℝ)..t, -(1 / k₂₂ t t) * partialT T k₂₁ t s * x s) +
            ∫ s in (0 : ℝ)..t, -(1 / k₂₂ t t) * partialT T k₂₂ t s * y s) := by
        rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hint_eq] at heq2
      have hneg_eq : -derivWithin f₂ (Icc 0 T) t / k₂₂ t t =
          -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) := by ring
      linarith
  rw [id_sub_indirectVolterraCLM_eq_comp, ContinuousLinearMap.comp_apply, hraw,
    ← indirectRHS_eq_lowerTri]

end VolterraInvertibility

end Papers.arxiv_1212_3802
