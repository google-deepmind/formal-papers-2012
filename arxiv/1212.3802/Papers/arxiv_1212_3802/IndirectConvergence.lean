module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shiri, "Galerkin method for linear
   Integral-Algebraic Equations of index 1", arXiv:1212.3802 (v1),
   https://arxiv.org/abs/1212.3802. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_1212_3802.GalerkinSystems
public import Papers.arxiv_1212_3802.IndexOneIAE
public import Papers.arxiv_1212_3802.ProjectionMethod
public import Papers.arxiv_1212_3802.ShiftedLegendre
public import Papers.arxiv_1212_3802.VolterraOperator

import Papers.arxiv_1212_3802.VolterraInvertibility

/-!
# Best-Approximation Convergence Order of Indirect Shifted Legendre Galerkin Methods

This module formalizes, under standard Lean axioms, the main convergence theorem (Section 3,
Theorem 3.4) of B. Shiri, *"Galerkin method for linear Integral-Algebraic Equations of index 1"*,
`arXiv:1212.3802v1`.

We embed finite shifted Legendre coefficient pairs `(cx, cy) : (Fin n → ℝ) × (Fin n → ℝ)` into the
product Hilbert space `L2ProdIcc T = (L²[0, T])²` via `galerkinPairL2`, establish the bijective
correspondence between coefficient pairs and `galerkinSubspace (shiftedLegendreProdBasis hT) (2*n)`,
and prove exact equivalences between the discrete moment systems (`IsInfGalerkinCoeffSolution` and
`IsRepairedIndirectGalerkinCoeffSolution`) and projected operator equations on `L2ProdIcc T`.

Combining Atkinson's second-kind perturbation theory and coupled block lower-triangular
quasi-optimality (`ProjectionMethod`) with compactness and Volterra invertibility
(`VolterraInvertibility`), we prove unique discrete solvability for `n ≥ N`, uniform two-sided
`Metric.infDist` best-approximation bounds, norm convergence to zero, and `Asymptotics.IsTheta`
convergence-order equivalence for both the substituted Fredholm--Volterra indirect Galerkin method
and the repaired indirect Galerkin method (for general non-constant diagonal ratios
$k^{21}(t,t)/k^{22}(t,t)$, under either $|k^{22}(t,t)| \ge k_0 > 0$ or $k^{22}(t,t) \ge k_0 > 0$,
and both with $f_2(0) = 0$ for `IsSemiExplicitIAESolution` and without $f_2(0) = 0$ for
`IsIndirectVolterraSolution`).

## Main declarations

* Coefficient-pair embedding and trial-subspace bijection: `galerkinPairL2`, `galerkinPairL2_def`,
  `galerkinPairL2_fst`, `galerkinPairL2_snd`, `galerkinPairL2_mem_range_prodProj`,
  `galerkinPairL2_mem_galerkinSubspace`, `galerkinPairL2_eq_iff`, `galerkinPairL2_inj`,
  `existsUnique_coeffs_of_mem_range_prodProj`, `existsUnique_coeffs_of_mem_galerkinSubspace`,
  `norm_sub_prodProj_shiftedLegendre_eq_infDist`.
* Operator-projection equivalences: `isInfGalerkinCoeffSolution_iff_operator_eq`,
  `isInfGalerkinCoeffSolution_iff_prodBasis_operator_eq`,
  `isRepairedIndirectGalerkinCoeffSolution_iff_operator_eq`,
  `isRepairedIndirectGalerkinCoeffSolution_iff_prodBasis_operator_eq`.
* Differentiated indirect Volterra solvability without `f₂ 0 = 0`:
  `exists_unique_indirectVolterraSolution`.
* Substituted indirect Galerkin convergence order:
  `indirect_inf_galerkin_convergence_order_indirect`, `indirect_inf_galerkin_convergence_order`,
  `indirect_inf_galerkin_convergence_order_of_ge`,
  `indirect_inf_galerkin_convergence_order_indirect_of_ge`,
  `indirect_inf_galerkin_isTheta_bestApprox`.
* Repaired (`\label{e3a}`–`\label{e3c}`) indirect Galerkin convergence order:
  `repaired_e3ac_galerkin_convergence_order_indirect`, `repaired_e3ac_galerkin_convergence_order`,
  `repaired_e3ac_galerkin_convergence_order_of_ge`,
  `repaired_e3ac_galerkin_convergence_order_indirect_of_ge`,
  `repaired_e3ac_galerkin_isTheta_bestApprox`.
* Non-vacuity benchmark: `variableRatio_indirect_galerkin_convergence_benchmark`.

## Source correspondence

* `galer.tex`, §3, lines 148–153 and 314: `galerkinPairL2`,
  `galerkinPairL2_mem_galerkinSubspace`, `existsUnique_coeffs_of_mem_galerkinSubspace`,
  `isInfGalerkinCoeffSolution_iff_operator_eq`,
  `isRepairedIndirectGalerkinCoeffSolution_iff_operator_eq`.
* `galer.tex`, §3, Theorem 3.4 (lines 229–319) for the substituted
  `\label{INF}` indirect Galerkin system: `indirect_inf_galerkin_convergence_order`,
  `indirect_inf_galerkin_convergence_order_of_ge`,
  `indirect_inf_galerkin_convergence_order_indirect_of_ge`,
  `indirect_inf_galerkin_isTheta_bestApprox`.
* `galer.tex`, §3, Theorem 3.4 (lines 229–319) for the repaired
  `\label{e3a}`–`\label{e3c}` indirect Galerkin system: `repaired_e3ac_galerkin_convergence_order`,
  `repaired_e3ac_galerkin_convergence_order_of_ge`,
  `repaired_e3ac_galerkin_convergence_order_indirect_of_ge`,
  `repaired_e3ac_galerkin_isTheta_bestApprox`.

## Formalization Notes

* In `arXiv:1212.3802v1`, §3, Theorem 3.4 (`galer.tex`, lines 232–234), condition (1) writes
  $f_i \in C^1(0, T)$ where integrability up to the endpoints requires $f_i \in C^1([0, T])$,
  condition (2) writes $k^{22}(t, t) \ge k_0 > 0$ whereas Sections 1–2 state
  $|k^{22}(t, t)| \ge k_0 > 0$, and equivalence with the undifferentiated IAE
  `\label{e1a}`–`\label{e1b}` uses $f_2(0) = 0$ from Sections 1–2. All four combinations
  (with/without $|{\cdot}|$ and with/without $f_2(0) = 0$) are formalized below.
* In `arXiv:1212.3802v1`, §3 (`galer.tex`, line 314), applying the Galerkin method to `\label{INF}`
  is asserted to be equivalent to `\label{e3a}`–`\label{e3c}` (with the omitted factor $V_{T_j}(t)$
  in `\label{e3c}` restored). For non-constant $k^{21}(t, t)/k^{22}(t, t)$, multiplication by the
  diagonal ratio need not commute with $P_n$ (see `GalerkinDiscrepancies`); we prove Theorem 3.4
  directly for both discrete systems without assuming constant diagonal ratio.
-/

public section

open Filter MeasureTheory Metric Set intervalIntegral
open scoped InnerProductSpace Topology

namespace Papers.arxiv_1212_3802

private lemma l2ProdIcc_ext {T : ℝ} {u v : L2ProdIcc T} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) :
    u = v :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-! ### 1. Embedding Shifted Legendre Coefficient Pairs into `L2ProdIcc T` -/

section CoefficientEmbedding

/-- Embeds a pair of finite shifted Legendre coefficient vectors `(cx, cy)` of length `n` into the
product Hilbert space `L2ProdIcc T = (L²[0, T])²`. -/
noncomputable def galerkinPairL2 (T : ℝ) {n : ℕ} (cx cy : Fin n → ℝ) : L2ProdIcc T :=
  WithLp.toLp 2
    (toL2Icc (shiftedLegendreExpansion T cx) (continuousOn_shiftedLegendreExpansion T cx),
     toL2Icc (shiftedLegendreExpansion T cy) (continuousOn_shiftedLegendreExpansion T cy))

/-- Definitional formula for `galerkinPairL2`. -/
theorem galerkinPairL2_def (T : ℝ) {n : ℕ} (cx cy : Fin n → ℝ) :
    galerkinPairL2 T cx cy =
      WithLp.toLp 2
        (toL2Icc (shiftedLegendreExpansion T cx) (continuousOn_shiftedLegendreExpansion T cx),
         toL2Icc (shiftedLegendreExpansion T cy)
           (continuousOn_shiftedLegendreExpansion T cy)) := by rfl

/-- First coordinate of `galerkinPairL2 T cx cy` in `L2Icc T`. -/
@[simp]
theorem galerkinPairL2_fst (T : ℝ) {n : ℕ} (cx cy : Fin n → ℝ) :
    (galerkinPairL2 T cx cy).fst =
      toL2Icc (shiftedLegendreExpansion T cx) (continuousOn_shiftedLegendreExpansion T cx) := by
  rfl

/-- Second coordinate of `galerkinPairL2 T cx cy` in `L2Icc T`. -/
@[simp]
theorem galerkinPairL2_snd (T : ℝ) {n : ℕ} (cx cy : Fin n → ℝ) :
    (galerkinPairL2 T cx cy).snd =
      toL2Icc (shiftedLegendreExpansion T cy) (continuousOn_shiftedLegendreExpansion T cy) := by
  rfl

/-- Basis-sum expansion of the first coordinate of `galerkinPairL2 T cx cy`. -/
theorem galerkinPairL2_fst_eq_sum {T : ℝ} (hT : 0 < T) {n : ℕ} (cx cy : Fin n → ℝ) :
    (galerkinPairL2 T cx cy).fst = ∑ i : Fin n, cx i • shiftedLegendreBasis hT i := by
  rw [galerkinPairL2_fst, toL2Icc_shiftedLegendreExpansion hT cx]

/-- Basis-sum expansion of the second coordinate of `galerkinPairL2 T cx cy`. -/
theorem galerkinPairL2_snd_eq_sum {T : ℝ} (hT : 0 < T) {n : ℕ} (cx cy : Fin n → ℝ) :
    (galerkinPairL2 T cx cy).snd = ∑ i : Fin n, cy i • shiftedLegendreBasis hT i := by
  rw [galerkinPairL2_snd, toL2Icc_shiftedLegendreExpansion hT cy]

/-- Every `galerkinPairL2 T cx cy` lies in the range of
`prodProj (galerkinProj (shiftedLegendreBasis hT)) n`. -/
theorem galerkinPairL2_mem_range_prodProj {T : ℝ} (hT : 0 < T) {n : ℕ} (cx cy : Fin n → ℝ) :
    galerkinPairL2 T cx cy ∈ LinearMap.range
      (prodProj (galerkinProj (shiftedLegendreBasis hT)) n : L2ProdIcc T →ₗ[ℝ] L2ProdIcc T) := by
  rw [mem_range_prodProj_iff, range_galerkinProj]
  exact ⟨shiftedLegendreExpansion_mem_galerkinSubspace hT cx,
    shiftedLegendreExpansion_mem_galerkinSubspace hT cy⟩

/-- Every `galerkinPairL2 T cx cy` belongs to the `(2 * n)`-dimensional trial subspace
`galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n)`. -/
theorem galerkinPairL2_mem_galerkinSubspace {T : ℝ} (hT : 0 < T) {n : ℕ} (cx cy : Fin n → ℝ) :
    galerkinPairL2 T cx cy ∈ galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) := by
  rw [galerkinSubspace_shiftedLegendreProdBasis_two_mul hT n]
  exact galerkinPairL2_mem_range_prodProj hT cx cy

/-- `prodProj (galerkinProj (shiftedLegendreBasis hT)) n` fixes `galerkinPairL2 T cx cy`. -/
@[simp]
theorem prodProj_galerkinPairL2 {T : ℝ} (hT : 0 < T) {n : ℕ} (cx cy : Fin n → ℝ) :
    prodProj (galerkinProj (shiftedLegendreBasis hT)) n (galerkinPairL2 T cx cy) =
      galerkinPairL2 T cx cy := by
  rw [← galerkinProj_shiftedLegendreProdBasis_two_mul hT n, galerkinProj_eq_self_iff]
  exact galerkinPairL2_mem_galerkinSubspace hT cx cy

/-- Equality of embedded coefficient pairs holds iff both coefficient vectors agree. -/
theorem galerkinPairL2_eq_iff {T : ℝ} (hT : 0 < T) {n : ℕ} {cx₁ cy₁ cx₂ cy₂ : Fin n → ℝ} :
    galerkinPairL2 T cx₁ cy₁ = galerkinPairL2 T cx₂ cy₂ ↔ cx₁ = cx₂ ∧ cy₁ = cy₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have hfst := congrArg WithLp.fst h
  have hsnd := congrArg WithLp.snd h
  rw [galerkinPairL2_fst_eq_sum hT, galerkinPairL2_fst_eq_sum hT, sum_smul_basis_eq_iff] at hfst
  rw [galerkinPairL2_snd_eq_sum hT, galerkinPairL2_snd_eq_sum hT, sum_smul_basis_eq_iff] at hsnd
  exact ⟨hfst, hsnd⟩

/-- Uncurried injectivity of `galerkinPairL2 T` on `(Fin n → ℝ) × (Fin n → ℝ)` for `0 < T`. -/
theorem galerkinPairL2_inj {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Function.Injective (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ galerkinPairL2 T p.1 p.2) := by
  intro p₁ p₂ hp
  obtain ⟨h1, h2⟩ := (galerkinPairL2_eq_iff hT).mp hp
  exact Prod.ext h1 h2

/-- Every vector in `LinearMap.range (prodProj (galerkinProj (shiftedLegendreBasis hT)) n)` is
represented by a unique coefficient pair `(cx, cy) : (Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem existsUnique_coeffs_of_mem_range_prodProj {T : ℝ} (hT : 0 < T) {n : ℕ} {u : L2ProdIcc T}
    (hu : u ∈ LinearMap.range
      (prodProj (galerkinProj (shiftedLegendreBasis hT)) n : L2ProdIcc T →ₗ[ℝ] L2ProdIcc T)) :
    ∃! coeff : (Fin n → ℝ) × (Fin n → ℝ), galerkinPairL2 T coeff.1 coeff.2 = u := by
  rw [mem_range_prodProj_iff, range_galerkinProj, mem_galerkinSubspace_iff,
    mem_galerkinSubspace_iff] at hu
  obtain ⟨⟨cx, hcx⟩, ⟨cy, hcy⟩⟩ := hu
  have heq : galerkinPairL2 T cx cy = u := l2ProdIcc_ext
    (by rw [galerkinPairL2_fst_eq_sum hT, hcx]) (by rw [galerkinPairL2_snd_eq_sum hT, hcy])
  exact ⟨(cx, cy), heq, fun coeff' h' ↦ galerkinPairL2_inj hT n (h'.trans heq.symm)⟩

/-- Bijective parameterization of `galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n)` by
coefficient pairs `(cx, cy) : (Fin n → ℝ) × (Fin n → ℝ)`. -/
theorem existsUnique_coeffs_of_mem_galerkinSubspace {T : ℝ} (hT : 0 < T) {n : ℕ} {u : L2ProdIcc T}
    (hu : u ∈ galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n)) :
    ∃! coeff : (Fin n → ℝ) × (Fin n → ℝ), galerkinPairL2 T coeff.1 coeff.2 = u := by
  rw [galerkinSubspace_shiftedLegendreProdBasis_two_mul hT n] at hu
  exact existsUnique_coeffs_of_mem_range_prodProj hT hu

/-- The componentwise projection error `‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖`
equals `Metric.infDist u (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n))`. -/
theorem norm_sub_prodProj_shiftedLegendre_eq_infDist {T : ℝ} (hT : 0 < T) (n : ℕ)
    (u : L2ProdIcc T) :
    ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ =
      Metric.infDist u
        (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) := by
  rw [← galerkinProj_shiftedLegendreProdBasis_two_mul hT n u, norm_sub_galerkinProj_eq_infDist]

end CoefficientEmbedding

/-! ### 2. Exact Operator-Projection Equivalences on `L2ProdIcc T` -/

section OperatorProjectionEquivalences

private lemma slice_mul_ii {T : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (iaeTriangle T)) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ q t s * u s) volume 0 t :=
  (((hq.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ hs ↦ slice_mem_iaeTriangle' ht hs).mul
    (hu.mono (Icc_subset_Icc_right ht.2))).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable

private lemma indirectRHS_fst_eq {T : ℝ} (hT : 0 < T) {k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) (hF₁ : ContinuousOn (infRHS1 f₁) (Icc 0 T)) :
    (indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne).fst = toL2Icc (infRHS1 f₁) hF₁ := by
  rw [indirectRHS_eq_lowerTri hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne, lowerTriCLM_fst, indirectRawRHS_fst]
  exact toL2Icc_congr hf₁ hF₁ fun _ _ ↦ (infRHS1_apply _ _).symm

private lemma indirectRHS_snd_eq {T : ℝ} (hT : 0 < T) {k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (hF₂ : ContinuousOn (infRHS2 T k₂₁ k₂₂ f₁ f₂) (Icc 0 T)) :
    (indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne).snd =
      toL2Icc (infRHS2 T k₂₁ k₂₂ f₁ f₂) hF₂ := by
  have hrat : ContinuousOn (fun t ↦ k₂₁ t t / k₂₂ t t) (Icc 0 T) :=
    (continuousOn_diag hk₂₁.continuousOn).div (continuousOn_diag hk₂₂.continuousOn) hk₂₂_ne
  have hneg_div : ContinuousOn (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) (Icc 0 T) :=
    ((hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).div
      (continuousOn_diag hk₂₂.continuousOn) hk₂₂_ne).neg
  rw [indirectRHS_eq_lowerTri hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne, lowerTriCLM_snd, neg_apply,
    indirectRawRHS_fst, indirectRawRHS_snd hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne hneg_div,
    diagRatioMulCLM_def k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne hrat,
    mulIccCLM_toL2Icc hrat hf₁, neg_add_eq_sub, ← toL2Icc_sub]
  refine toL2Icc_congr _ hF₂ fun t _ ↦ ?_
  rw [infRHS2_apply]; ring

private lemma id_sub_indirectVolterraCLM_galerkinPairL2 {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {n : ℕ} (cx cy : Fin n → ℝ)
    (hL₁ : ContinuousOn (fun t ↦ shiftedLegendreExpansion T cx t -
      ∫ s in (0 : ℝ)..T, (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
        infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T))
    (hL₂ : ContinuousOn (fun t ↦ shiftedLegendreExpansion T cy t -
      ∫ s in (0 : ℝ)..T, (infKernel21 T k₁₁ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cx s +
        infKernel22 T k₁₂ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T)) :
    (ContinuousLinearMap.id ℝ (L2ProdIcc T) -
        indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
      (galerkinPairL2 T cx cy) = WithLp.toLp 2 (toL2Icc _ hL₁, toL2Icc _ hL₂) := by
  let hx := continuousOn_shiftedLegendreExpansion T cx
  let hy := continuousOn_shiftedLegendreExpansion T cy
  let hk2 := continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  refine l2ProdIcc_ext ?_ ?_
  · change (galerkinPairL2 T cx cy).fst -
        (indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
          (galerkinPairL2 T cx cy)).fst = toL2Icc _ hL₁
    rw [indirectVolterraCLM_fst, galerkinPairL2_fst, galerkinPairL2_snd,
      causalIntegralCLM_toL2Icc hT hk₁₁ hx, causalIntegralCLM_toL2Icc hT hk₁₂ hy,
      ← toL2Icc_add, ← toL2Icc_sub]
    refine toL2Icc_congr _ hL₁ fun t ht ↦ ?_
    rw [← intervalIntegral.integral_add (slice_mul_ii hk₁₁ hx ht) (slice_mul_ii hk₁₂ hy ht),
      ← intervalIntegral_zero_to_T_infKernel1 hk₁₁ hk₁₂ hx hy ht]
  · change (galerkinPairL2 T cx cy).snd -
        (indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
          (galerkinPairL2 T cx cy)).snd = toL2Icc _ hL₂
    rw [indirectVolterraCLM_snd, galerkinPairL2_fst, galerkinPairL2_snd,
      causalIntegralCLM_toL2Icc hT hk2.1 hx, causalIntegralCLM_toL2Icc hT hk2.2 hy,
      ← toL2Icc_add, ← toL2Icc_sub]
    refine toL2Icc_congr _ hL₂ fun t ht ↦ ?_
    have hi_k1 := (slice_mul_ii hk₁₁ hx ht).add (slice_mul_ii hk₁₂ hy ht)
    have hi_p := (slice_mul_ii (continuousOn_invDiag_mul_partialT hT hk₂₁ hk₂₂ hk₂₂_ne) hx ht).add
      (slice_mul_ii (continuousOn_invDiag_mul_partialT hT hk₂₂ hk₂₂ hk₂₂_ne) hy ht)
    have hsum_eq :
        (∫ s in (0 : ℝ)..t,
          (-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) *
            shiftedLegendreExpansion T cx s) +
        (∫ s in (0 : ℝ)..t,
          (-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) *
            shiftedLegendreExpansion T cy s) =
        -(k₂₁ t t / k₂₂ t t) *
          (∫ s in (0 : ℝ)..t, (k₁₁ t s * shiftedLegendreExpansion T cx s +
            k₁₂ t s * shiftedLegendreExpansion T cy s)) -
          ∫ s in (0 : ℝ)..t,
            ((1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s +
             (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s) := by
      rw [← intervalIntegral.integral_add (slice_mul_ii hk2.1 hx ht) (slice_mul_ii hk2.2 hy ht),
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hi_k1.const_mul _) hi_p]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    dsimp only
    rw [intervalIntegral_zero_to_T_infKernel2 hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hx hy ht, hsum_eq]

/-- Equivalence between the discrete substituted Fredholm--Volterra Galerkin system
`IsInfGalerkinCoeffSolution` and the projected operator equation on `L2ProdIcc T` under
`prodProj (galerkinProj (shiftedLegendreBasis hT)) n`. -/
theorem isInfGalerkinCoeffSolution_iff_operator_eq {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {n : ℕ} (cx cy : Fin n → ℝ) :
    IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      prodProj (galerkinProj (shiftedLegendreBasis hT)) n
          ((ContinuousLinearMap.id ℝ (L2ProdIcc T) -
              indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
            (galerkinPairL2 T cx cy)) =
        prodProj (galerkinProj (shiftedLegendreBasis hT)) n
          (indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne) := by
  let hx := continuousOn_shiftedLegendreExpansion T cx
  let hy := continuousOn_shiftedLegendreExpansion T cy
  have hL₁ : ContinuousOn (fun t ↦ shiftedLegendreExpansion T cx t -
      ∫ s in (0 : ℝ)..T, (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
        infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T) :=
    (hx.sub (continuousOn_volterraSum hk₁₁ hk₁₂ hx hy)).congr fun t ht ↦ by
      simp only [Pi.sub_apply, intervalIntegral_zero_to_T_infKernel1 hk₁₁ hk₁₂ hx hy ht]
  have hL₂ := continuousOn_infRow2 hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne hx hy
  have hF₁ : ContinuousOn (infRHS1 f₁) (Icc 0 T) := hf₁.congr fun _ _ ↦ by rw [infRHS1_apply]
  have hF₂ : ContinuousOn (infRHS2 T k₂₁ k₂₂ f₁ f₂) (Icc 0 T) :=
    (((hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).neg.div
      (continuousOn_diag hk₂₂.continuousOn) hk₂₂_ne).sub
      (((continuousOn_diag hk₂₁.continuousOn).div
        (continuousOn_diag hk₂₂.continuousOn) hk₂₂_ne).mul hf₁)).congr fun t _ ↦ by
      simp [infRHS2_apply]
  rw [isInfGalerkinCoeffSolution_iff_proj hT hf₁ hf₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne cx cy
    hL₁ hL₂ hF₁ hF₂,
    id_sub_indirectVolterraCLM_galerkinPairL2 hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne cx cy hL₁ hL₂]
  constructor
  · rintro ⟨h1, h2⟩
    refine l2ProdIcc_ext ?_ ?_
    · rw [prodProj_fst, prodProj_fst, WithLp.toLp_fst,
        indirectRHS_fst_eq hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne hF₁]; exact h1
    · rw [prodProj_snd, prodProj_snd, WithLp.toLp_snd,
        indirectRHS_snd_eq hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne hF₂]; exact h2
  · intro h
    have h1 := congrArg WithLp.fst h
    have h2 := congrArg WithLp.snd h
    rw [prodProj_fst, prodProj_fst, WithLp.toLp_fst,
      indirectRHS_fst_eq hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne hF₁] at h1
    rw [prodProj_snd, prodProj_snd, WithLp.toLp_snd,
      indirectRHS_snd_eq hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne hF₂] at h2
    exact ⟨h1, h2⟩

/-- Interleaved product-basis form of `isInfGalerkinCoeffSolution_iff_operator_eq` using
`galerkinProj (shiftedLegendreProdBasis hT) (2 * n)`. -/
theorem isInfGalerkinCoeffSolution_iff_prodBasis_operator_eq {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {n : ℕ} (cx cy : Fin n → ℝ) :
    IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      galerkinProj (shiftedLegendreProdBasis hT) (2 * n)
          ((ContinuousLinearMap.id ℝ (L2ProdIcc T) -
              indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
            (galerkinPairL2 T cx cy)) =
        galerkinProj (shiftedLegendreProdBasis hT) (2 * n)
          (indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne) := by
  rw [galerkinProj_shiftedLegendreProdBasis_two_mul hT n,
    galerkinProj_shiftedLegendreProdBasis_two_mul hT n]
  exact isInfGalerkinCoeffSolution_iff_operator_eq hT hf₁ hf₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne cx cy

/-- Equivalence between the repaired discrete indirect Galerkin system
`IsRepairedIndirectGalerkinCoeffSolution` and the projected block lower-triangular operator
equation on `L2ProdIcc T` under `prodProj (galerkinProj (shiftedLegendreBasis hT)) n`. -/
theorem isRepairedIndirectGalerkinCoeffSolution_iff_operator_eq {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {n : ℕ} (cx cy : Fin n → ℝ) :
    IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      prodProj (galerkinProj (shiftedLegendreBasis hT)) n
          ((lowerTriCLM (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
              indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
            (galerkinPairL2 T cx cy)) =
        prodProj (galerkinProj (shiftedLegendreBasis hT)) n
          (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne) := by
  let hx := continuousOn_shiftedLegendreExpansion T cx
  let hy := continuousOn_shiftedLegendreExpansion T cy
  let Q := galerkinProj (shiftedLegendreBasis hT) n
  let M := diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne
  let L_raw := lowerTriCLM M - indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  let G := indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne
  have hrat : ContinuousOn (fun t ↦ k₂₁ t t / k₂₂ t t) (Icc 0 T) :=
    (continuousOn_diag hk₂₁.continuousOn).div (continuousOn_diag hk₂₂.continuousOn) hk₂₂_ne
  have hneg_div : ContinuousOn (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) (Icc 0 T) :=
    ((hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).div
      (continuousOn_diag hk₂₂.continuousOn) hk₂₂_ne).neg
  have hk21_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s)
      (iaeTriangle T) :=
    (continuousOn_invDiag_mul_partialT hT hk₂₁ hk₂₂ hk₂₂_ne).neg.congr fun _ _ ↦ by
      dsimp only [Function.uncurry, Pi.neg_apply]; ring
  have hk22_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s)
      (iaeTriangle T) :=
    (continuousOn_invDiag_mul_partialT hT hk₂₂ hk₂₂ hk₂₂_ne).neg.congr fun _ _ ↦ by
      dsimp only [Function.uncurry, Pi.neg_apply]; ring
  have hR₁ : ContinuousOn (fun t ↦ f₁ t + ∫ s in (0 : ℝ)..t,
      (k₁₁ t s * shiftedLegendreExpansion T cx s +
       k₁₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T) :=
    hf₁.add (continuousOn_volterraSum hk₁₁ hk₁₂ hx hy)
  have hR₂ : ContinuousOn (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
      (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t -
      ∫ s in (0 : ℝ)..t,
        ((1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s +
         (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T) :=
    (hneg_div.sub (hrat.mul hx)).sub
      (continuousOn_volterraSum (continuousOn_invDiag_mul_partialT hT hk₂₁ hk₂₂ hk₂₂_ne)
        (continuousOn_invDiag_mul_partialT hT hk₂₂ hk₂₂ hk₂₂_ne) hx hy)
  let V₁ : L2Icc T :=
    causalIntegralCLM hT k₁₁ hk₁₁ (toL2Icc _ hx) + causalIntegralCLM hT k₁₂ hk₁₂ (toL2Icc _ hy)
  let M_x : L2Icc T := M (toL2Icc _ hx)
  let W₂ : L2Icc T :=
    causalIntegralCLM hT _ hk21_raw (toL2Icc _ hx) + causalIntegralCLM hT _ hk22_raw (toL2Icc _ hy)
  have hfst_L : (L_raw (galerkinPairL2 T cx cy)).fst = toL2Icc _ hx - V₁ := by
    simp only [L_raw, sub_apply, WithLp.sub_fst, lowerTriCLM_fst, indirectRawVolterraCLM_fst,
      galerkinPairL2_fst, galerkinPairL2_snd, V₁]
  have hsnd_L : (L_raw (galerkinPairL2 T cx cy)).snd = (M_x + toL2Icc _ hy) - W₂ := by
    simp only [L_raw, sub_apply, WithLp.sub_snd, lowerTriCLM_snd, galerkinPairL2_fst,
      galerkinPairL2_snd, M_x]
    rw [indirectRawVolterraCLM_snd hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
      hk21_raw hk22_raw (galerkinPairL2 T cx cy)]; rfl
  have hR₁_eq : toL2Icc f₁ hf₁ + V₁ = toL2Icc _ hR₁ := by
    dsimp only [V₁]
    rw [causalIntegralCLM_toL2Icc hT hk₁₁ hx, causalIntegralCLM_toL2Icc hT hk₁₂ hy,
      ← toL2Icc_add, ← toL2Icc_add]
    refine toL2Icc_congr _ hR₁ fun t ht ↦ ?_
    change f₁ t + ((∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreExpansion T cx s) +
        ∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreExpansion T cy s) =
      f₁ t + ∫ s in (0 : ℝ)..t,
        (k₁₁ t s * shiftedLegendreExpansion T cx s + k₁₂ t s * shiftedLegendreExpansion T cy s)
    rw [← intervalIntegral.integral_add (slice_mul_ii hk₁₁ hx ht) (slice_mul_ii hk₁₂ hy ht)]
  have hR₂_eq : toL2Icc (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) hneg_div - M_x + W₂ =
      toL2Icc _ hR₂ := by
    dsimp only [M_x, M, W₂]
    rw [diagRatioMulCLM_def k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne hrat,
      mulIccCLM_toL2Icc hrat hx, causalIntegralCLM_toL2Icc hT hk21_raw hx,
      causalIntegralCLM_toL2Icc hT hk22_raw hy, ← toL2Icc_add, ← toL2Icc_sub, ← toL2Icc_add]
    refine toL2Icc_congr _ hR₂ fun t ht ↦ ?_
    have hneg_int :
        (∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s +
           (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s)) =
        -((∫ s in (0 : ℝ)..t,
            -(1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s) +
          ∫ s in (0 : ℝ)..t,
            -(1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s) := by
      rw [← intervalIntegral.integral_add (slice_mul_ii hk21_raw hx ht)
        (slice_mul_ii hk22_raw hy ht), ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    change -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t +
        ((∫ s in (0 : ℝ)..t,
            -(1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s) +
          ∫ s in (0 : ℝ)..t,
            -(1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s) =
      -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t -
        ∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s +
           (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s)
    rw [hneg_int]; ring
  rw [isRepairedIndirectGalerkinCoeffSolution_iff_proj hT hf₁ hf₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
    cx cy hx hR₁ hy hR₂]
  constructor
  · rintro ⟨h1, h2⟩
    refine l2ProdIcc_ext ?_ ?_
    · rw [prodProj_fst, prodProj_fst, hfst_L, indirectRawRHS_fst, map_sub, sub_eq_iff_eq_add,
        ← map_add, hR₁_eq]; exact h1
    · rw [prodProj_snd, prodProj_snd]
      change Q (L_raw (galerkinPairL2 T cx cy)).snd = Q G.snd
      rw [hsnd_L, indirectRawRHS_snd hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne hneg_div,
        map_sub Q _ W₂, map_add Q M_x _, h2, ← hR₂_eq, map_add Q _ W₂, map_sub Q _ M_x]
      abel
  · intro h
    have h1 := congrArg WithLp.fst h
    have h2 := congrArg WithLp.snd h
    rw [prodProj_fst, prodProj_fst] at h1
    rw [prodProj_snd, prodProj_snd] at h2
    change Q (L_raw (galerkinPairL2 T cx cy)).fst = Q G.fst at h1
    change Q (L_raw (galerkinPairL2 T cx cy)).snd = Q G.snd at h2
    rw [hfst_L, indirectRawRHS_fst, map_sub, sub_eq_iff_eq_add, ← map_add, hR₁_eq] at h1
    rw [hsnd_L, indirectRawRHS_snd hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne hneg_div] at h2
    refine ⟨h1, ?_⟩
    have hid : toL2Icc _ hy = ((M_x + toL2Icc _ hy) - W₂) - M_x + W₂ := by abel
    calc
      Q (toL2Icc _ hy) = Q (((M_x + toL2Icc _ hy) - W₂) - M_x + W₂) := congrArg Q hid
      _ = Q ((M_x + toL2Icc _ hy) - W₂) - Q M_x + Q W₂ := by
            rw [map_add Q _ W₂, map_sub Q _ M_x]
      _ = Q (toL2Icc (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) hneg_div) - Q M_x +
            Q W₂ := by rw [h2]
      _ = Q (toL2Icc (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) hneg_div - M_x + W₂) := by
            rw [← map_sub Q _ M_x, ← map_add Q _ W₂]
      _ = Q (toL2Icc _ hR₂) := by rw [hR₂_eq]

/-- Interleaved product-basis form of `isRepairedIndirectGalerkinCoeffSolution_iff_operator_eq`
using `galerkinProj (shiftedLegendreProdBasis hT) (2 * n)`. -/
theorem isRepairedIndirectGalerkinCoeffSolution_iff_prodBasis_operator_eq {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {n : ℕ} (cx cy : Fin n → ℝ) :
    IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      galerkinProj (shiftedLegendreProdBasis hT) (2 * n)
          ((lowerTriCLM (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
              indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
            (galerkinPairL2 T cx cy)) =
        galerkinProj (shiftedLegendreProdBasis hT) (2 * n)
          (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne) := by
  rw [galerkinProj_shiftedLegendreProdBasis_two_mul hT n,
    galerkinProj_shiftedLegendreProdBasis_two_mul hT n]
  exact isRepairedIndirectGalerkinCoeffSolution_iff_operator_eq hT hf₁ hf₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂
    hk₂₂_ne cx cy

end OperatorProjectionEquivalences

/-! ### 3. Exact Indirect Volterra Solvability and Abstract Convergence-Order Bridge -/

section IndirectSolvabilityAndBridge

private lemma derivWithin_sub_zero_val {T : ℝ} (hT : 0 < T) {f₂ : ℝ → ℝ}
    (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (fun τ ↦ f₂ τ - f₂ 0) (Icc 0 T) t = derivWithin f₂ (Icc 0 T) t := by
  have hd : HasDerivWithinAt (fun τ ↦ f₂ τ - f₂ 0)
      (derivWithin f₂ (Icc 0 T) t - 0) (Icc 0 T) t :=
    ((hf₂.differentiableOn one_ne_zero t ht).hasDerivWithinAt).sub
      (hasDerivWithinAt_const t (Icc 0 T) (f₂ 0))
  simpa only [sub_zero] using hd.derivWithin (uniqueDiffOn_Icc hT t ht)

private lemma isIndirectVolterraSolution_sub_zero_iff {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ} (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) :
    IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ (fun τ ↦ f₂ τ - f₂ 0) x y ↔
      IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y := by
  simp only [isIndirectVolterraSolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t ht ↦ ?_
  rw [derivWithin_sub_zero_val hT hf₂ ht]

/-- Global unique continuous solvability of the differentiated indirect Volterra system on `[0, T]`
without requiring `f₂ 0 = 0`. -/
theorem exists_unique_indirectVolterraSolution {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_pos : ∃ k₀ > 0, ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    ∃ x y : ℝ → ℝ,
      IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
        ∀ x' y' : ℝ → ℝ,
          IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
            EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T) := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := hk₂₂_pos
  have hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0 :=
    fun t ht ↦ abs_pos.mp (lt_of_lt_of_le hk₀_pos (hk₀ t ht))
  let f₂_0 : ℝ → ℝ := fun τ ↦ f₂ τ - f₂ 0
  have hf₂_0 : ContDiffOn ℝ 1 f₂_0 (Icc 0 T) := hf₂.sub contDiffOn_const
  have hiff : ∀ x' y' : ℝ → ℝ,
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂_0 x' y' ↔
        IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' := fun _ _ ↦
    (isSemiExplicitIAESolution_iff_isIndirectVolterraSolution hT hf₂_0 (sub_self (f₂ 0))
      hk₂₁ hk₂₂ hk₂₂_ne).trans (isIndirectVolterraSolution_sub_zero_iff hT hf₂)
  obtain ⟨x, y, hsol, huniq⟩ := exists_unique_semiExplicitIAESolution hT hf₁ hf₂_0
    (sub_self (f₂ 0)) hk₁₁ hk₁₂ hk₂₁ hk₂₂ ⟨k₀, hk₀_pos, hk₀⟩
  exact ⟨x, y, (hiff x y).mp hsol, fun x' y' hsol' ↦ huniq x' y' ((hiff x' y').mpr hsol')⟩

private lemma toL2Prod_eq_indirect_and_raw_solution {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ x y : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hsol : IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y) :
    (ContinuousLinearMap.id ℝ (L2ProdIcc T) -
        indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
      (WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy)) =
        indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne ∧
    (lowerTriCLM (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
        indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)
      (WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy)) =
        indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne := by
  let f₂_0 : ℝ → ℝ := fun τ ↦ f₂ τ - f₂ 0
  have hf₂_0 : ContDiffOn ℝ 1 f₂_0 (Icc 0 T) := hf₂.sub contDiffOn_const
  have hsemi : IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂_0 x y :=
    (isSemiExplicitIAESolution_iff_isIndirectVolterraSolution hT hf₂_0 (sub_self (f₂ 0))
      hk₂₁ hk₂₂ hk₂₂_ne).mpr ((isIndirectVolterraSolution_sub_zero_iff hT hf₂).mpr hsol)
  have hinf0 := toL2Prod_eq_unique_solution hT hf₁ hf₂_0 (sub_self (f₂ 0))
    hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne hsemi
  have hrhs_eq : indirectRHS hT k₂₁ k₂₂ f₁ f₂_0 hf₁ hf₂_0 hk₂₁ hk₂₂ hk₂₂_ne =
      indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne := by
    have hF₁ : ContinuousOn (infRHS1 f₁) (Icc 0 T) := hf₁.congr fun _ _ ↦ by rw [infRHS1_apply]
    have hF₂_0 := continuousOn_infRHS2 hT hf₁ hf₂_0 hk₂₁ hk₂₂ hk₂₂_ne
    have hF₂ := continuousOn_infRHS2 hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne
    refine l2ProdIcc_ext ?_ ?_
    · rw [indirectRHS_fst_eq hT hf₁ hf₂_0 hk₂₁ hk₂₂ hk₂₂_ne hF₁,
        indirectRHS_fst_eq hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne hF₁]
    · rw [indirectRHS_snd_eq hT hf₁ hf₂_0 hk₂₁ hk₂₂ hk₂₂_ne hF₂_0,
        indirectRHS_snd_eq hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne hF₂]
      refine toL2Icc_congr hF₂_0 hF₂ fun t ht ↦ ?_
      dsimp only [f₂_0]
      rw [infRHS2_apply, infRHS2_apply, derivWithin_sub_zero_val hT hf₂ ht]
  have hinf := hinf0.trans hrhs_eq
  refine ⟨hinf, ?_⟩
  let M := diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne
  let L_raw := lowerTriCLM M - indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  let u := WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy)
  have hcomp : lowerTriCLM (-M) (L_raw u) =
      lowerTriCLM (-M) (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne) := by
    calc
      lowerTriCLM (-M) (L_raw u) = (lowerTriCLM (-M) ∘L L_raw) u := rfl
      _ = (ContinuousLinearMap.id ℝ (L2ProdIcc T) -
            indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne) u := by
            rw [← id_sub_indirectVolterraCLM_eq_comp hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne]
      _ = indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne := hinf
      _ = lowerTriCLM (-M) (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne) :=
            indirectRHS_eq_lowerTri hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne
  calc
    L_raw u = (lowerTriCLM M ∘L lowerTriCLM (-M)) (L_raw u) := by
      rw [lowerTriCLM_comp, add_neg_cancel, lowerTriCLM_zero, ContinuousLinearMap.id_apply]
    _ = lowerTriCLM M (lowerTriCLM (-M) (L_raw u)) := rfl
    _ = lowerTriCLM M (lowerTriCLM (-M)
          (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne)) := by rw [hcomp]
    _ = (lowerTriCLM M ∘L lowerTriCLM (-M))
          (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne) := rfl
    _ = indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne := by
      rw [lowerTriCLM_comp, add_neg_cancel, lowerTriCLM_zero, ContinuousLinearMap.id_apply]

private lemma existsUnique_coeff_of_existsUnique_proj {T : ℝ} (hT : 0 < T) {n : ℕ}
    {Pred : (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    {L : L2ProdIcc T →L[ℝ] L2ProdIcc T} {F : L2ProdIcc T}
    (hiff : ∀ cx cy : Fin n → ℝ, Pred cx cy ↔
      prodProj (galerkinProj (shiftedLegendreBasis hT)) n (L (galerkinPairL2 T cx cy)) =
        prodProj (galerkinProj (shiftedLegendreBasis hT)) n F)
    (hu : ∃! u_n : L2ProdIcc T,
      u_n ∈ LinearMap.range
        (prodProj (galerkinProj (shiftedLegendreBasis hT)) n : L2ProdIcc T →ₗ[ℝ] L2ProdIcc T) ∧
      prodProj (galerkinProj (shiftedLegendreBasis hT)) n (L u_n) =
        prodProj (galerkinProj (shiftedLegendreBasis hT)) n F) :
    ∃! coeff : (Fin n → ℝ) × (Fin n → ℝ), Pred coeff.1 coeff.2 := by
  obtain ⟨u_n, ⟨hu_mem, hu_eq⟩, hu_uniq⟩ := hu
  obtain ⟨coeff, hcoeff_eq, -⟩ := existsUnique_coeffs_of_mem_range_prodProj hT hu_mem
  refine ⟨coeff, (hiff coeff.1 coeff.2).mpr (by rw [hcoeff_eq]; exact hu_eq), fun coeff' h' ↦ ?_⟩
  have hv_eq : galerkinPairL2 T coeff'.1 coeff'.2 = u_n :=
    hu_uniq _ ⟨galerkinPairL2_mem_range_prodProj hT coeff'.1 coeff'.2, (hiff _ _).mp h'⟩
  exact galerkinPairL2_inj hT n (hv_eq.trans hcoeff_eq.symm)

private lemma tendsto_and_isTheta_of_quasiOptimality {T : ℝ} (hT : 0 < T) (u : L2ProdIcc T)
    {N : ℕ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    {Pred : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℝ) → Prop}
    (huniq : ∀ n ≥ N, ∃! coeff : (Fin n → ℝ) × (Fin n → ℝ), Pred coeff.1 coeff.2)
    (hbounds : ∀ n ≥ N, ∀ cx cy : Fin n → ℝ, Pred cx cy →
      c₁ * Metric.infDist u
          (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ≤
        ‖u - galerkinPairL2 T cx cy‖ ∧
      ‖u - galerkinPairL2 T cx cy‖ ≤
        c₂ * Metric.infDist u
          (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))) :
    (∃ u_seq : ℕ → L2ProdIcc T,
      ∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ, Pred cx cy ∧ u_seq n = galerkinPairL2 T cx cy) ∧
    ∀ u_seq : ℕ → L2ProdIcc T,
      (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ, Pred cx cy ∧ u_seq n = galerkinPairL2 T cx cy) →
        Tendsto u_seq atTop (𝓝 u) ∧
        Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
        Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
          (fun n ↦ Metric.infDist u
            (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))) := by
  classical
  let d : ℕ → ℝ := fun n ↦
    Metric.infDist u (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))
  have hd_eq : ∀ n, d n = ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ :=
    fun n ↦ (norm_sub_prodProj_shiftedLegendre_eq_infDist hT n u).symm
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n ↦ by rw [hd_eq n]; exact norm_nonneg _
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖)
        atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp
        (tendsto_prodProj (tendsto_galerkinProj (shiftedLegendreBasis hT)) u)
    exact h0.congr fun n ↦ (hd_eq n).symm
  refine ⟨?_, fun u_seq hu_seq ↦ ?_⟩
  · let coeff_seq : ∀ n : ℕ, (Fin n → ℝ) × (Fin n → ℝ) := fun n ↦
      if h : ∃ coeff : (Fin n → ℝ) × (Fin n → ℝ), Pred coeff.1 coeff.2 then
        Classical.choose h
      else (0, 0)
    refine ⟨fun n ↦ galerkinPairL2 T (coeff_seq n).1 (coeff_seq n).2, ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hex : ∃ coeff : (Fin n → ℝ) × (Fin n → ℝ), Pred coeff.1 coeff.2 := (huniq n hn).exists
    have hspec : Pred (coeff_seq n).1 (coeff_seq n).2 := by
      dsimp only [coeff_seq]; split_ifs; exact Classical.choose_spec hex
    exact ⟨(coeff_seq n).1, (coeff_seq n).2, hspec, rfl⟩
  · have hev_bd : ∀ᶠ n in atTop, c₁ * d n ≤ ‖u - u_seq n‖ ∧ ‖u - u_seq n‖ ≤ c₂ * d n := by
      filter_upwards [eventually_ge_atTop N, hu_seq] with n hn ⟨cx, cy, hpred, hu_eq⟩
      rw [hu_eq]; exact hbounds n hn cx cy hpred
    have hnorm_zero : Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hev_bd.mono fun _ h ↦ h.2)
        (by simpa only [mul_zero] using hd_zero.const_mul c₂)
    have hu_lim : Tendsto u_seq atTop (𝓝 u) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [norm_sub_rev] using hnorm_zero)
    refine ⟨hu_lim, hnorm_zero, ⟨Asymptotics.IsBigO.of_bound c₂ ?_,
      Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩⟩
    · filter_upwards [hev_bd] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hd_nonneg n)]; exact hn.2
    · filter_upwards [hev_bd] with n hn
      rw [Real.norm_of_nonneg (hd_nonneg n), Real.norm_of_nonneg (norm_nonneg _)]
      calc
        d n = c₁⁻¹ * (c₁ * d n) := by field_simp [hc₁.ne']
        _ ≤ c₁⁻¹ * ‖u - u_seq n‖ := mul_le_mul_of_nonneg_left hn.1 (inv_nonneg.mpr hc₁.le)

end IndirectSolvabilityAndBridge

/-! ### 4. Convergence Order of the Substituted Indirect Galerkin Method -/

section SubstitutedGalerkinConvergence

/-- Best-approximation convergence order of the substituted Fredholm--Volterra indirect Galerkin
method for `IsIndirectVolterraSolution` under `|k₂₂ t t| ≥ k₀ > 0` without `f₂ 0 = 0`. -/
theorem indirect_inf_galerkin_convergence_order_indirect {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_bd : ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      (∀ x' y' : ℝ → ℝ, IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          (∀ n ≥ N,
            (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2) ∧
            Metric.infDist u
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
              ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
            ∀ cx cy : Fin n → ℝ,
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T))) ∧
          ∀ u_seq : ℕ → L2ProdIcc T,
            (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
                u_seq n = galerkinPairL2 T cx cy) →
              Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
              Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                (fun n ↦ Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                    Set (L2ProdIcc T))) := by
  have hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0 :=
    fun t ht ↦ abs_pos.mp (lt_of_lt_of_le hk₀ (hk₂₂_bd t ht))
  obtain ⟨x, y, hsol, huniq_xy⟩ := exists_unique_indirectVolterraSolution hT
    hf₁.continuousOn hf₂ hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ ⟨k₀, hk₀, hk₂₂_bd⟩
  have hx : ContinuousOn x (Icc 0 T) := (isIndirectVolterraSolution_iff.mp hsol).1
  have hy : ContinuousOn y (Icc 0 T) := (isIndirectVolterraSolution_iff.mp hsol).2.1
  let u : L2ProdIcc T := WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy)
  let K := indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂
    hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne
  let F := indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁.continuousOn hf₂ hk₂₁ hk₂₂ hk₂₂_ne
  let P : ℕ → L2ProdIcc T →L[ℝ] L2ProdIcc T := prodProj (galerkinProj (shiftedLegendreBasis hT))
  have hbij1 : Function.Bijective ((1 : ℝ) • ContinuousLinearMap.id ℝ (L2ProdIcc T) - K) := by
    simpa only [one_smul] using bijective_id_sub_indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂
      hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne
  have hK_comp : IsCompactOperator K :=
    isCompactOperator_indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂
      hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne
  have hu_eq : ((1 : ℝ) • ContinuousLinearMap.id ℝ (L2ProdIcc T) - K) u = F := by
    simpa only [one_smul] using (toL2Prod_eq_indirect_and_raw_solution hT
      hf₁.continuousOn hf₂ hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne hx hy hsol).1
  obtain ⟨N, c₁, c₂, hc₁, hc₁₂, hAtk⟩ := exists_quasiOptimality_bounds_of_atkinson K 1
    one_ne_zero hbij1 P (prodProj_comp_self (galerkinProj_comp_self (shiftedLegendreBasis hT)))
    (tendsto_prodProj (tendsto_galerkinProj (shiftedLegendreBasis hT))) hK_comp
  have hcoeff_uniq : ∀ n ≥ N, ∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
      IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2 := fun n hn ↦ by
    refine existsUnique_coeff_of_existsUnique_proj hT (fun cx cy ↦ ?_) (hAtk n hn F).2.1
    simpa only [one_smul] using isInfGalerkinCoeffSolution_iff_operator_eq hT
      hf₁.continuousOn hf₂ hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne cx cy
  have hcoeff_bd : ∀ n ≥ N, ∀ cx cy : Fin n → ℝ,
      IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
        c₁ * Metric.infDist u
            (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ≤
          ‖u - galerkinPairL2 T cx cy‖ ∧
        ‖u - galerkinPairL2 T cx cy‖ ≤
          c₂ * Metric.infDist u
            (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) := by
    intro n hn cx cy hinf_n
    have hop_n : P n (((1 : ℝ) • ContinuousLinearMap.id ℝ (L2ProdIcc T) - K)
        (galerkinPairL2 T cx cy)) = P n F := by
      simpa only [one_smul] using (isInfGalerkinCoeffSolution_iff_operator_eq hT
        hf₁.continuousOn hf₂ hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne cx cy).mp hinf_n
    have hpair := (hAtk n hn F).2.2 u (galerkinPairL2 T cx cy) hu_eq
      (galerkinPairL2_mem_range_prodProj hT cx cy) hop_n
    rwa [← norm_sub_prodProj_shiftedLegendre_eq_infDist hT n u]
  have hseq := tendsto_and_isTheta_of_quasiOptimality hT u hc₁ hcoeff_uniq hcoeff_bd
  exact ⟨x, y, hx, hy, hsol, huniq_xy, u, rfl, N, c₁, c₂, hc₁, hc₁₂,
    fun n hn ↦ ⟨hcoeff_uniq n hn, (norm_sub_prodProj_shiftedLegendre_eq_infDist hT n u).symm,
      hcoeff_bd n hn⟩,
    fun u_seq hu_seq ↦ ⟨(hseq.2 u_seq hu_seq).2.1, (hseq.2 u_seq hu_seq).2.2⟩⟩

/-- Best-approximation convergence order of the substituted Fredholm--Volterra indirect Galerkin
method for semi-explicit index-$1$ linear IAEs (`IsSemiExplicitIAESolution`, under `f₂ 0 = 0` and
`|k₂₂ t t| ≥ k₀ > 0`). -/
theorem indirect_inf_galerkin_convergence_order {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_bd : ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      (∀ x' y' : ℝ → ℝ, IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          (∀ n ≥ N,
            (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2) ∧
            Metric.infDist u
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
              ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
            ∀ cx cy : Fin n → ℝ,
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T))) ∧
          ∀ u_seq : ℕ → L2ProdIcc T,
            (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
                u_seq n = galerkinPairL2 T cx cy) →
              Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
              Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                (fun n ↦ Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                    Set (L2ProdIcc T))) := by
  have hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0 :=
    fun t ht ↦ abs_pos.mp (lt_of_lt_of_le hk₀ (hk₂₂_bd t ht))
  have hiff : ∀ x' y' : ℝ → ℝ,
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' ↔
        IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' := fun _ _ ↦
    isSemiExplicitIAESolution_iff_isIndirectVolterraSolution hT hf₂ hf₂0 hk₂₁ hk₂₂ hk₂₂_ne
  obtain ⟨x, y, hx, hy, hsol, huniq, rest⟩ := indirect_inf_galerkin_convergence_order_indirect
    hT hf₁ hf₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₀ hk₂₂_bd
  exact ⟨x, y, hx, hy, (hiff x y).mpr hsol, fun x' y' h' ↦ huniq x' y' ((hiff x' y').mp h'), rest⟩

/-- Literal positive-diagonal specialization (`k₂₂ t t ≥ k₀ > 0`) of
`indirect_inf_galerkin_convergence_order` for `IsSemiExplicitIAESolution`. -/
theorem indirect_inf_galerkin_convergence_order_of_ge {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_ge : ∀ t ∈ Icc 0 T, k₂₂ t t ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      (∀ x' y' : ℝ → ℝ, IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          (∀ n ≥ N,
            (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2) ∧
            Metric.infDist u
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
              ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
            ∀ cx cy : Fin n → ℝ,
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T))) ∧
          ∀ u_seq : ℕ → L2ProdIcc T,
            (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
                u_seq n = galerkinPairL2 T cx cy) →
              Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
              Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                (fun n ↦ Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                    Set (L2ProdIcc T))) := by
  exact indirect_inf_galerkin_convergence_order hT hf₁ hf₂ hf₂0 hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₀
    fun t ht ↦ (hk₂₂_ge t ht).trans (le_abs_self _)

/-- Literal positive-diagonal specialization (`k₂₂ t t ≥ k₀ > 0`) for `IsIndirectVolterraSolution`
without assuming `f₂ 0 = 0`. -/
theorem indirect_inf_galerkin_convergence_order_indirect_of_ge {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_ge : ∀ t ∈ Icc 0 T, k₂₂ t t ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      (∀ x' y' : ℝ → ℝ, IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          (∀ n ≥ N,
            (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2) ∧
            Metric.infDist u
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
              ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
            ∀ cx cy : Fin n → ℝ,
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T))) ∧
          ∀ u_seq : ℕ → L2ProdIcc T,
            (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
              IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
                u_seq n = galerkinPairL2 T cx cy) →
              Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
              Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                (fun n ↦ Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                    Set (L2ProdIcc T))) := by
  exact indirect_inf_galerkin_convergence_order_indirect hT hf₁ hf₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₀
    fun t ht ↦ (hk₂₂_ge t ht).trans (le_abs_self _)

/-- Asymptotic `Asymptotics.IsTheta` best-approximation theorem for the substituted
Fredholm--Volterra indirect Galerkin method. -/
theorem indirect_inf_galerkin_isTheta_bestApprox {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_bd : ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ u_seq : ℕ → L2ProdIcc T,
          (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
            IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
              u_seq n = galerkinPairL2 T cx cy) ∧
          Tendsto u_seq atTop (𝓝 u) ∧
          Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
          Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
            (fun n ↦ Metric.infDist u
              (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))) := by
  obtain ⟨x, y, hx, hy, hsol, -, u, hu_def, N, c₁, c₂, hc₁, -, hN, -⟩ :=
    indirect_inf_galerkin_convergence_order hT hf₁ hf₂ hf₂0 hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₀ hk₂₂_bd
  obtain ⟨⟨u_seq, hu_seq⟩, hconv⟩ := tendsto_and_isTheta_of_quasiOptimality hT u hc₁
    (fun n hn ↦ (hN n hn).1) (fun n hn ↦ (hN n hn).2.2)
  obtain ⟨hlim, hnorm, htheta⟩ := hconv u_seq hu_seq
  exact ⟨x, y, hx, hy, hsol, u, hu_def, u_seq, hu_seq, hlim, hnorm, htheta⟩

end SubstitutedGalerkinConvergence

/-! ### 5. Convergence Order of the Repaired `(\ref{e3a})–(\ref{e3c})` Indirect Galerkin Method -/

section RepairedGalerkinConvergence

/-- Best-approximation convergence order of the repaired indirect Galerkin method
`IsRepairedIndirectGalerkinCoeffSolution` for general (possibly non-constant) diagonal ratio
$k^{21}(t, t) / k^{22}(t, t)$, proved for `IsIndirectVolterraSolution` under
`|k₂₂ t t| ≥ k₀ > 0` without `f₂ 0 = 0`. -/
theorem repaired_e3ac_galerkin_convergence_order_indirect {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_bd : ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      (∀ x' y' : ℝ → ℝ, IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          (∀ n ≥ N,
            (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2) ∧
            Metric.infDist u
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
              ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
            ∀ cx cy : Fin n → ℝ,
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T))) ∧
          ∀ u_seq : ℕ → L2ProdIcc T,
            (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
                u_seq n = galerkinPairL2 T cx cy) →
              Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
              Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                (fun n ↦ Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                    Set (L2ProdIcc T))) := by
  have hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0 :=
    fun t ht ↦ abs_pos.mp (lt_of_lt_of_le hk₀ (hk₂₂_bd t ht))
  obtain ⟨x, y, hsol, huniq_xy⟩ := exists_unique_indirectVolterraSolution hT
    hf₁.continuousOn hf₂ hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ ⟨k₀, hk₀, hk₂₂_bd⟩
  have hx : ContinuousOn x (Icc 0 T) := (isIndirectVolterraSolution_iff.mp hsol).1
  have hy : ContinuousOn y (Icc 0 T) := (isIndirectVolterraSolution_iff.mp hsol).2.1
  let u : L2ProdIcc T := WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy)
  let M := diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne
  let W := indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂
    hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne
  let G := indirectRawRHS hT k₂₂ f₁ f₂ hf₁.continuousOn hf₂ hk₂₂ hk₂₂_ne
  let Q := galerkinProj (shiftedLegendreBasis hT)
  have hW_comp : IsCompactOperator W :=
    isCompactOperator_indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂
      hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne
  have hbij_raw : Function.Bijective (lowerTriCLM M - W) :=
    bijective_lowerTri_sub_indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂
      hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne
  have hu_raw : (lowerTriCLM M - W) u = G :=
    (toL2Prod_eq_indirect_and_raw_solution hT
      hf₁.continuousOn hf₂ hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne hx hy hsol).2
  obtain ⟨N, c₁, c₂, hc₁, hc₁₂, hTri⟩ := blockLowerTriangular_galerkin_quasiOptimality Q
    (galerkinProj_comp_self (shiftedLegendreBasis hT))
    (tendsto_galerkinProj (shiftedLegendreBasis hT)) M W hW_comp hbij_raw
  have hcoeff_uniq : ∀ n ≥ N, ∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
      IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2 :=
    fun n hn ↦ existsUnique_coeff_of_existsUnique_proj hT
      (fun cx cy ↦ isRepairedIndirectGalerkinCoeffSolution_iff_operator_eq hT
        hf₁.continuousOn hf₂ hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne cx cy)
      (hTri n hn G).2.1
  have hcoeff_bd : ∀ n ≥ N, ∀ cx cy : Fin n → ℝ,
      IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
        c₁ * Metric.infDist u
            (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) ≤
          ‖u - galerkinPairL2 T cx cy‖ ∧
        ‖u - galerkinPairL2 T cx cy‖ ≤
          c₂ * Metric.infDist u
            (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) := by
    intro n hn cx cy hrep_n
    have hop_n := (isRepairedIndirectGalerkinCoeffSolution_iff_operator_eq hT
      hf₁.continuousOn hf₂ hk₁₁.continuousOn hk₁₂.continuousOn hk₂₁ hk₂₂ hk₂₂_ne cx cy).mp hrep_n
    have hpair := (hTri n hn G).2.2 u (galerkinPairL2 T cx cy) hu_raw
      (galerkinPairL2_mem_range_prodProj hT cx cy) hop_n
    rwa [← norm_sub_prodProj_shiftedLegendre_eq_infDist hT n u]
  have hseq := tendsto_and_isTheta_of_quasiOptimality hT u hc₁ hcoeff_uniq hcoeff_bd
  exact ⟨x, y, hx, hy, hsol, huniq_xy, u, rfl, N, c₁, c₂, hc₁, hc₁₂,
    fun n hn ↦ ⟨hcoeff_uniq n hn, (norm_sub_prodProj_shiftedLegendre_eq_infDist hT n u).symm,
      hcoeff_bd n hn⟩,
    fun u_seq hu_seq ↦ ⟨(hseq.2 u_seq hu_seq).2.1, (hseq.2 u_seq hu_seq).2.2⟩⟩

/-- Best-approximation convergence order of the repaired indirect Galerkin method
`IsRepairedIndirectGalerkinCoeffSolution` for semi-explicit index-$1$ linear IAEs
(`IsSemiExplicitIAESolution`, under `f₂ 0 = 0` and `|k₂₂ t t| ≥ k₀ > 0`, for general non-constant
diagonal ratio $k^{21}(t, t) / k^{22}(t, t)$). -/
theorem repaired_e3ac_galerkin_convergence_order {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_bd : ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      (∀ x' y' : ℝ → ℝ, IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          (∀ n ≥ N,
            (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2) ∧
            Metric.infDist u
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
              ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
            ∀ cx cy : Fin n → ℝ,
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T))) ∧
          ∀ u_seq : ℕ → L2ProdIcc T,
            (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
                u_seq n = galerkinPairL2 T cx cy) →
              Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
              Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                (fun n ↦ Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                    Set (L2ProdIcc T))) := by
  have hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0 :=
    fun t ht ↦ abs_pos.mp (lt_of_lt_of_le hk₀ (hk₂₂_bd t ht))
  have hiff : ∀ x' y' : ℝ → ℝ,
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' ↔
        IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' := fun _ _ ↦
    isSemiExplicitIAESolution_iff_isIndirectVolterraSolution hT hf₂ hf₂0 hk₂₁ hk₂₂ hk₂₂_ne
  obtain ⟨x, y, hx, hy, hsol, huniq, rest⟩ := repaired_e3ac_galerkin_convergence_order_indirect
    hT hf₁ hf₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₀ hk₂₂_bd
  exact ⟨x, y, hx, hy, (hiff x y).mpr hsol, fun x' y' h' ↦ huniq x' y' ((hiff x' y').mp h'), rest⟩

/-- Literal positive-diagonal specialization (`k₂₂ t t ≥ k₀ > 0`) of
`repaired_e3ac_galerkin_convergence_order` for `IsSemiExplicitIAESolution`. -/
theorem repaired_e3ac_galerkin_convergence_order_of_ge {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_ge : ∀ t ∈ Icc 0 T, k₂₂ t t ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      (∀ x' y' : ℝ → ℝ, IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          (∀ n ≥ N,
            (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2) ∧
            Metric.infDist u
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
              ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
            ∀ cx cy : Fin n → ℝ,
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T))) ∧
          ∀ u_seq : ℕ → L2ProdIcc T,
            (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
                u_seq n = galerkinPairL2 T cx cy) →
              Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
              Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                (fun n ↦ Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                    Set (L2ProdIcc T))) := by
  exact repaired_e3ac_galerkin_convergence_order hT hf₁ hf₂ hf₂0 hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₀
    fun t ht ↦ (hk₂₂_ge t ht).trans (le_abs_self _)

/-- Literal positive-diagonal specialization (`k₂₂ t t ≥ k₀ > 0`) of
`repaired_e3ac_galerkin_convergence_order_indirect` without assuming `f₂ 0 = 0`. -/
theorem repaired_e3ac_galerkin_convergence_order_indirect_of_ge {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_ge : ∀ t ∈ Icc 0 T, k₂₂ t t ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      (∀ x' y' : ℝ → ℝ, IsIndirectVolterraSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x' y' →
        EqOn x' x (Icc 0 T) ∧ EqOn y' y (Icc 0 T)) ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ (N : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ c₁ ≤ c₂ ∧
          (∀ n ≥ N,
            (∃! coeff : (Fin n → ℝ) × (Fin n → ℝ),
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ coeff.1 coeff.2) ∧
            Metric.infDist u
                (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T)) =
              ‖u - prodProj (galerkinProj (shiftedLegendreBasis hT)) n u‖ ∧
            ∀ cx cy : Fin n → ℝ,
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy →
                c₁ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T)) ≤
                  ‖u - galerkinPairL2 T cx cy‖ ∧
                ‖u - galerkinPairL2 T cx cy‖ ≤
                  c₂ * Metric.infDist u
                    (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                      Set (L2ProdIcc T))) ∧
          ∀ u_seq : ℕ → L2ProdIcc T,
            (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
              IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
                u_seq n = galerkinPairL2 T cx cy) →
              Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
              Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
                (fun n ↦ Metric.infDist u
                  (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) :
                    Set (L2ProdIcc T))) := by
  exact repaired_e3ac_galerkin_convergence_order_indirect hT hf₁ hf₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₀
    fun t ht ↦ (hk₂₂_ge t ht).trans (le_abs_self _)

/-- Asymptotic `Asymptotics.IsTheta` best-approximation theorem for the repaired indirect Galerkin
method `IsRepairedIndirectGalerkinCoeffSolution` (valid for general non-constant diagonal ratio
$k^{21}(t, t) / k^{22}(t, t)$). -/
theorem repaired_e3ac_galerkin_isTheta_bestApprox {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 1 f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T)) (hf₂0 : f₂ 0 = 0)
    (hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    {k₀ : ℝ} (hk₀ : 0 < k₀) (hk₂₂_bd : ∀ t ∈ Icc 0 T, |k₂₂ t t| ≥ k₀) :
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)),
      IsSemiExplicitIAESolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ x y ∧
      ∃ u : L2ProdIcc T, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        ∃ u_seq : ℕ → L2ProdIcc T,
          (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
            IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ∧
              u_seq n = galerkinPairL2 T cx cy) ∧
          Tendsto u_seq atTop (𝓝 u) ∧
          Tendsto (fun n ↦ ‖u - u_seq n‖) atTop (𝓝 0) ∧
          Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_seq n‖)
            (fun n ↦ Metric.infDist u
              (galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) : Set (L2ProdIcc T))) := by
  obtain ⟨x, y, hx, hy, hsol, -, u, hu_def, N, c₁, c₂, hc₁, -, hN, -⟩ :=
    repaired_e3ac_galerkin_convergence_order hT hf₁ hf₂ hf₂0 hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₀ hk₂₂_bd
  obtain ⟨⟨u_seq, hu_seq⟩, hconv⟩ := tendsto_and_isTheta_of_quasiOptimality hT u hc₁
    (fun n hn ↦ (hN n hn).1) (fun n hn ↦ (hN n hn).2.2)
  obtain ⟨hlim, hnorm, htheta⟩ := hconv u_seq hu_seq
  exact ⟨x, y, hx, hy, hsol, u, hu_def, u_seq, hu_seq, hlim, hnorm, htheta⟩

/-! ### 6. Concrete Variable-Ratio Index-1 Benchmark Instantiation -/

/-- Non-vacuity benchmark on $[0, 1]$ with variable diagonal ratio
$k^{21}(t, t) / k^{22}(t, t) = t / (1 + t)$ ($k^{11}(t, s) = t s$, $k^{12}(t, s) = 1$,
$k^{21}(t, s) = t$, $k^{22}(t, s) = 1 + s$, $f_1(t) = 1 + t$, $f_2(t) = t$), certifying that all
hypotheses of both indirect Galerkin convergence theorems are jointly satisfied on a genuine
index-$1$ linear IAE. -/
theorem variableRatio_indirect_galerkin_convergence_benchmark :
    HasIAEIndex 1 semiExplicitMatrixA
      (semiExplicitMatrixK (fun t s ↦ t * s) (fun _ _ ↦ 1) (fun t _ ↦ t) (fun _ s ↦ 1 + s)) 1 ∧
    ∃ (x y : ℝ → ℝ) (hx : ContinuousOn x (Icc 0 1)) (hy : ContinuousOn y (Icc 0 1)),
      IsSemiExplicitIAESolution 1 (fun t s ↦ t * s) (fun _ _ ↦ 1) (fun t _ ↦ t)
        (fun _ s ↦ 1 + s) (fun t ↦ 1 + t) (fun t ↦ t) x y ∧
      ∃ u : L2ProdIcc 1, u = WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) ∧
        (∃ u_inf : ℕ → L2ProdIcc 1,
          (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
            IsInfGalerkinCoeffSolution 1 (fun t s ↦ t * s) (fun _ _ ↦ 1) (fun t _ ↦ t)
              (fun _ s ↦ 1 + s) (fun t ↦ 1 + t) (fun t ↦ t) cx cy ∧
              u_inf n = galerkinPairL2 1 cx cy) ∧
          Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_inf n‖)
            (fun n ↦ Metric.infDist u
              (galerkinSubspace (shiftedLegendreProdBasis zero_lt_one) (2 * n) :
                Set (L2ProdIcc 1)))) ∧
        (∃ u_rep : ℕ → L2ProdIcc 1,
          (∀ᶠ n in atTop, ∃ cx cy : Fin n → ℝ,
            IsRepairedIndirectGalerkinCoeffSolution 1 (fun t s ↦ t * s) (fun _ _ ↦ 1)
              (fun t _ ↦ t) (fun _ s ↦ 1 + s) (fun t ↦ 1 + t) (fun t ↦ t) cx cy ∧
              u_rep n = galerkinPairL2 1 cx cy) ∧
          Asymptotics.IsTheta atTop (fun n ↦ ‖u - u_rep n‖)
            (fun n ↦ Metric.infDist u
              (galerkinSubspace (shiftedLegendreProdBasis zero_lt_one) (2 * n) :
                Set (L2ProdIcc 1)))) := by
  have hf₁ : ContDiffOn ℝ 1 (fun t : ℝ ↦ 1 + t) (Icc 0 1) := contDiffOn_const.add contDiffOn_id
  have hf₂ : ContDiffOn ℝ 1 (fun t : ℝ ↦ t) (Icc 0 1) := contDiffOn_id
  have hk₁₁ : ContDiffOn ℝ 1 (Function.uncurry fun t s : ℝ ↦ t * s) (iaeTriangle 1) :=
    contDiffOn_fst.mul contDiffOn_snd
  have hk₁₂ : ContDiffOn ℝ 1 (Function.uncurry fun _ _ : ℝ ↦ (1 : ℝ)) (iaeTriangle 1) :=
    contDiffOn_const
  have hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry fun t _ : ℝ ↦ t) (iaeTriangle 1) := contDiffOn_fst
  have hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry fun _ s : ℝ ↦ 1 + s) (iaeTriangle 1) :=
    contDiffOn_const.add contDiffOn_snd
  have hk₂₂_bd : ∀ t ∈ Icc (0 : ℝ) 1, |1 + t| ≥ (1 : ℝ) := fun t ht ↦ by
    rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
  have hidx := hasIAEIndex_one_semiExplicit zero_lt_one hk₁₁.continuousOn hk₁₂.continuousOn
    hk₂₁ hk₂₂ ⟨1, zero_lt_one, hk₂₂_bd⟩
  obtain ⟨x, y, hx, hy, hsol, huniq, -⟩ := indirect_inf_galerkin_convergence_order zero_lt_one
    hf₁ hf₂ rfl hk₁₁ hk₁₂ hk₂₁ hk₂₂ zero_lt_one hk₂₂_bd
  obtain ⟨x₁, y₁, hx₁, hy₁, hsol₁, _, rfl, u_inf, hu_inf, -, -, htheta_inf⟩ :=
    indirect_inf_galerkin_isTheta_bestApprox zero_lt_one hf₁ hf₂ rfl hk₁₁ hk₁₂ hk₂₁ hk₂₂
      zero_lt_one hk₂₂_bd
  obtain ⟨x₂, y₂, hx₂, hy₂, hsol₂, _, rfl, u_rep, hu_rep, -, -, htheta_rep⟩ :=
    repaired_e3ac_galerkin_isTheta_bestApprox zero_lt_one hf₁ hf₂ rfl hk₁₁ hk₁₂ hk₂₁ hk₂₂
      zero_lt_one hk₂₂_bd
  have hu₁ : WithLp.toLp 2 (toL2Icc x₁ hx₁, toL2Icc y₁ hy₁) =
      WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) :=
    l2ProdIcc_ext (toL2Icc_congr hx₁ hx (huniq x₁ y₁ hsol₁).1)
      (toL2Icc_congr hy₁ hy (huniq x₁ y₁ hsol₁).2)
  have hu₂ : WithLp.toLp 2 (toL2Icc x₂ hx₂, toL2Icc y₂ hy₂) =
      WithLp.toLp 2 (toL2Icc x hx, toL2Icc y hy) :=
    l2ProdIcc_ext (toL2Icc_congr hx₂ hx (huniq x₂ y₂ hsol₂).1)
      (toL2Icc_congr hy₂ hy (huniq x₂ y₂ hsol₂).2)
  rw [hu₁] at htheta_inf; rw [hu₂] at htheta_rep
  exact ⟨hidx, x, y, hx, hy, hsol, _, rfl,
    ⟨u_inf, hu_inf, htheta_inf⟩, ⟨u_rep, hu_rep, htheta_rep⟩⟩

end RepairedGalerkinConvergence

end Papers.arxiv_1212_3802
