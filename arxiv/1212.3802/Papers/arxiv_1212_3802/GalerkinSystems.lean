module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shiri, "Galerkin method for linear
   Integral-Algebraic Equations of index 1", arXiv:1212.3802 (v1),
   https://arxiv.org/abs/1212.3802. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1212_3802.IndexOneIAE
public import Papers.arxiv_1212_3802.ProjectionMethod
public import Papers.arxiv_1212_3802.ShiftedLegendre

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shifted Legendre Galerkin Discretizations for Index-1 Linear IAEs

Formalizes under standard Lean axioms the shifted Legendre Galerkin projection bridge, the
direct and indirect discrete Galerkin linear systems, and the substituted Fredholm--Volterra
Galerkin system of B. Shiri, *"Galerkin method for linear Integral-Algebraic Equations of
index 1"*, `arXiv:1212.3802v1`.

Given a horizon $T > 0$ and shifted Legendre trial functions $V_{T_i}(t)$, we define finite
shifted Legendre expansions $x_n(t) = \sum_{i < n} c_{x, i} V_{T_i}(t)$ and
$y_n(t) = \sum_{i < n} c_{y, i} V_{T_i}(t)$, establish the product projection identity
$P_{2n}^{\mathrm{prod}}([x, y]) = (P_n x, P_n y)$ for the interleaved product Hilbert basis,
formulate the direct, repaired indirect, literal printed, and substituted Fredholm--Volterra
coefficient systems, prove their exact $L^2([0, T])$ orthogonal-projection equivalences, and
establish the constant-ratio equivalence theorem between the repaired indirect and substituted
systems (see `Papers.arxiv_1212_3802.GalerkinDiscrepancies` for the printed basis omission and
variable-ratio non-equivalence counterexamples).

## Main declarations

* Finite shifted Legendre expansions and product projection: `shiftedLegendreExpansion`,
  `continuous_shiftedLegendreExpansion`, `toL2Icc_shiftedLegendreExpansion`,
  `shiftedLegendreExpansion_mem_galerkinSubspace`,
  `galerkinProj_shiftedLegendreProdBasis_two_mul`,
  `galerkinSubspace_shiftedLegendreProdBasis_two_mul`.
* Discrete Galerkin coefficient systems: `IsDirectGalerkinCoeffSolution`,
  `IsRepairedIndirectGalerkinCoeffSolution`, `IsPrintedE3cEquation`,
  `IsInfGalerkinCoeffSolution`, together with their `_def` and `_iff` lemmas.
* Hilbert-space projection equivalences: `isDirectGalerkinCoeffSolution_iff_proj`,
  `isRepairedIndirectGalerkinCoeffSolution_iff_proj`, `isInfGalerkinCoeffSolution_iff_proj`.
* Constant-ratio equivalence: `isRepairedIndirect_iff_isInfGalerkin_of_const_ratio`.

## Source correspondence

* `galer.tex`, §3, lines 148–153: `shiftedLegendreExpansion`,
  `toL2Icc_shiftedLegendreExpansion`, `galerkinProj_shiftedLegendreProdBasis_two_mul`,
  `galerkinSubspace_shiftedLegendreProdBasis_two_mul`.
* `galer.tex`, §3, `\label{e2c}`
  (lines 154–172): `isDirectGalerkinCoeffSolution_iff_proj`,
  `isRepairedIndirectGalerkinCoeffSolution_iff_proj`.
* `galer.tex`, §3, `\label{e3c}`
  (lines 179–201): `IsDirectGalerkinCoeffSolution`, `IsRepairedIndirectGalerkinCoeffSolution`,
  `IsPrintedE3cEquation`.
* `galer.tex`, §3, discrete `\label{INF}` Galerkin system
  (line 314): `IsInfGalerkinCoeffSolution`, `isInfGalerkinCoeffSolution_iff_proj`,
  `isRepairedIndirect_iff_isInfGalerkin_of_const_ratio`.

## Formalization Notes

* In `arXiv:1212.3802v1`, §3, equation `\label{e3c}` (`galer.tex`, line 193), the first integral
  on the right-hand side is printed as $-\int_0^T (f_2'(t) / k^{22}(t, t))\,dt$, omitting the
  test basis factor $V_{T_j}(t)$ that enters when multiplying `\label{e2c}` by $V_{T_j}(t)$.
* In `arXiv:1212.3802v1`, §3, line 314 asserts unconditionally that applying the Galerkin method
  to the substituted Fredholm--Volterra system `\label{INF}` yields a linear system equivalent to
  `\label{e3a}` and `\label{e3c}`. Because the algebraic substitution multiplies the first
  equation by the generally non-constant ratio $k^{21}(t, t) / k^{22}(t, t)$, which does not
  commute with the finite-rank projection $P_n$, equivalence holds when
  $k^{21}(t, t) / k^{22}(t, t)$ is constant on $[0, T]$
  (`isRepairedIndirect_iff_isInfGalerkin_of_const_ratio`) but can fail when the diagonal ratio
  varies (see `GalerkinDiscrepancies`).
-/

public section

open Finset MeasureTheory Set intervalIntegral
open scoped InnerProductSpace

namespace Papers.arxiv_1212_3802

/-! ### 1. Shifted Legendre Finite Expansions and Product Projection Bridge -/

section ShiftedLegendreExpansion

/-- Finite shifted Legendre expansion $\sum_{i < n} c_i V_{T_i}(t)$ on $\mathbb{R}$. -/
noncomputable def shiftedLegendreExpansion (T : ℝ) {n : ℕ} (c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, c i * shiftedLegendreFun T i t

/-- Definitional formula for `shiftedLegendreExpansion`. -/
theorem shiftedLegendreExpansion_def (T : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    shiftedLegendreExpansion T c = fun t ↦ ∑ i : Fin n, c i * shiftedLegendreFun T i t := by rfl

/-- Pointwise evaluation of `shiftedLegendreExpansion`. -/
@[simp]
theorem shiftedLegendreExpansion_apply (T : ℝ) {n : ℕ} (c : Fin n → ℝ) (t : ℝ) :
    shiftedLegendreExpansion T c t = ∑ i : Fin n, c i * shiftedLegendreFun T i t := by rfl

/-- Every finite shifted Legendre expansion is continuous on $\mathbb{R}$. -/
theorem continuous_shiftedLegendreExpansion (T : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    Continuous (shiftedLegendreExpansion T c) := by
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun t ↦ ∑ i ∈ s, c i * shiftedLegendreFun T i t) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      rw [show (fun t ↦ ∑ i ∈ insert a s, c i * shiftedLegendreFun T i t) =
          fun t ↦ c a * shiftedLegendreFun T a t + ∑ i ∈ s, c i * shiftedLegendreFun T i t from
        funext fun _ ↦ Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_shiftedLegendreFun T a)).add ih
  simpa [shiftedLegendreExpansion_def] using hsum Finset.univ

/-- Every finite shifted Legendre expansion is continuous on `[0, T]`. -/
theorem continuousOn_shiftedLegendreExpansion (T : ℝ) {n : ℕ} (c : Fin n → ℝ) :
    ContinuousOn (shiftedLegendreExpansion T c) (Icc 0 T) :=
  (continuous_shiftedLegendreExpansion T c).continuousOn

/-- Embedding a finite shifted Legendre expansion into `L2Icc T` agrees with the corresponding
linear combination of `shiftedLegendreBasis hT`. -/
theorem toL2Icc_shiftedLegendreExpansion {T : ℝ} (hT : 0 < T) {n : ℕ} (c : Fin n → ℝ)
    (hcont : ContinuousOn (shiftedLegendreExpansion T c) (Icc 0 T) :=
      continuousOn_shiftedLegendreExpansion T c) :
    toL2Icc (shiftedLegendreExpansion T c) hcont = ∑ i : Fin n, c i • shiftedLegendreBasis hT i :=
  toL2Icc_sum_mul_shiftedLegendreFun hT c hcont

/-- Every embedded shifted Legendre expansion of length `n` belongs to the `n`-th Galerkin
subspace of `L2Icc T`. -/
theorem shiftedLegendreExpansion_mem_galerkinSubspace {T : ℝ} (hT : 0 < T) {n : ℕ}
    (c : Fin n → ℝ) (hcont : ContinuousOn (shiftedLegendreExpansion T c) (Icc 0 T) :=
      continuousOn_shiftedLegendreExpansion T c) :
    toL2Icc (shiftedLegendreExpansion T c) hcont ∈
      galerkinSubspace (shiftedLegendreBasis hT) n := by
  rw [toL2Icc_shiftedLegendreExpansion hT c hcont]
  exact sum_smul_mem_galerkinSubspace (shiftedLegendreBasis hT) n c

private lemma prodProj_shiftedLegendre_apply {T : ℝ} (hT : 0 < T) (n : ℕ) (u : L2ProdIcc T) :
    prodProj (galerkinProj (shiftedLegendreBasis hT)) n u =
      ∑ i : Fin n,
        (inner ℝ u (shiftedLegendreProdBasis hT (2 * i.1)) •
          shiftedLegendreProdBasis hT (2 * i.1) +
         inner ℝ u (shiftedLegendreProdBasis hT (2 * i.1 + 1)) •
          shiftedLegendreProdBasis hT (2 * i.1 + 1)) := by
  have heq : ∀ i : Fin n,
      inner ℝ u.fst (shiftedLegendreBasis hT i) •
          WithLp.toLp 2 (shiftedLegendreBasis hT i, (0 : L2Icc T)) +
        inner ℝ u.snd (shiftedLegendreBasis hT i) •
          WithLp.toLp 2 ((0 : L2Icc T), shiftedLegendreBasis hT i) =
      inner ℝ u (shiftedLegendreProdBasis hT (2 * i.1)) •
          shiftedLegendreProdBasis hT (2 * i.1) +
        inner ℝ u (shiftedLegendreProdBasis hT (2 * i.1 + 1)) •
          shiftedLegendreProdBasis hT (2 * i.1 + 1) := fun i ↦ by
    simp only [shiftedLegendreProdBasis_two_mul hT i.1,
      shiftedLegendreProdBasis_two_mul_add_one hT i.1, inner_l2ProdIcc_eq, WithLp.toLp_fst,
      WithLp.toLp_snd, inner_zero_right, add_zero, zero_add]
  have hsum_eq :
      (∑ i : Fin n,
        (inner ℝ u.fst (shiftedLegendreBasis hT i) •
            WithLp.toLp 2 (shiftedLegendreBasis hT i, (0 : L2Icc T)) +
          inner ℝ u.snd (shiftedLegendreBasis hT i) •
            WithLp.toLp 2 ((0 : L2Icc T), shiftedLegendreBasis hT i))) =
      WithLp.toLp 2
        (∑ i : Fin n, inner ℝ u.fst (shiftedLegendreBasis hT i) • shiftedLegendreBasis hT i,
         ∑ i : Fin n, inner ℝ u.snd (shiftedLegendreBasis hT i) • shiftedLegendreBasis hT i) := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum, Finset.sum_add_distrib]
    · simp [Prod.snd_sum, Finset.sum_add_distrib]
  rw [prodProj_apply, galerkinProj_apply, galerkinProj_apply, ← hsum_eq]
  exact Finset.sum_congr rfl fun i _ ↦ heq i

/-- **Product projection identity:** projecting onto the first `2 * n` interleaved product basis
vectors of `(L²[0, T])²` coincides with applying the `n`-th component projection on each factor. -/
theorem galerkinProj_shiftedLegendreProdBasis_two_mul {T : ℝ} (hT : 0 < T) (n : ℕ)
    (u : L2ProdIcc T) :
    galerkinProj (shiftedLegendreProdBasis hT) (2 * n) u =
      prodProj (galerkinProj (shiftedLegendreBasis hT)) n u := by
  rw [galerkinProj_apply, prodProj_shiftedLegendre_apply hT n u]
  let f : ℕ → L2ProdIcc T := fun k ↦
    inner ℝ u (shiftedLegendreProdBasis hT k) • shiftedLegendreProdBasis hT k
  change (∑ k : Fin (2 * n), f k.1) = ∑ i : Fin n, (f (2 * i.1) + f (2 * i.1 + 1))
  rw [Fin.sum_univ_eq_sum_range f (2 * n),
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ f (2 * i) + f (2 * i + 1)) n]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

/-- The `(2 * n)`-th Galerkin subspace of the interleaved product basis is the range of the
componentwise product projection `prodProj (galerkinProj (shiftedLegendreBasis hT)) n`. -/
theorem galerkinSubspace_shiftedLegendreProdBasis_two_mul {T : ℝ} (hT : 0 < T) (n : ℕ) :
    galerkinSubspace (shiftedLegendreProdBasis hT) (2 * n) =
      LinearMap.range
        (prodProj (galerkinProj (shiftedLegendreBasis hT)) n :
          L2ProdIcc T →ₗ[ℝ] L2ProdIcc T) := by
  rw [← range_galerkinProj (shiftedLegendreProdBasis hT) (2 * n)]
  ext u
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    galerkinProj_shiftedLegendreProdBasis_two_mul hT n]

end ShiftedLegendreExpansion

/-! ### 2. Analytic Regularity Helpers and Direct, Indirect, Printed, and `INF` Systems -/

section GalerkinSystems

/-- Restricting a continuous kernel on $\mathbb{D}$ to the diagonal $t \mapsto q(t, t)$ is
continuous on $[0, T]$. -/
theorem continuousOn_diag {T : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (iaeTriangle T)) :
    ContinuousOn (fun t ↦ q t t) (Icc 0 T) :=
  hq.comp (continuousOn_id.prodMk continuousOn_id) fun _ ht ↦
    mem_iaeTriangle.mpr ⟨ht.1, le_rfl, ht.2⟩

/-- Multiplying the partial $t$-derivative by $1 / k_{22}(t, t)$ preserves joint continuity on
$\mathbb{D}$. -/
theorem continuousOn_invDiag_mul_partialT {T : ℝ} (hT : 0 < T) {q k₂₂ : ℝ → ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 (Function.uncurry q) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    ContinuousOn (Function.uncurry fun t s ↦ (1 / k₂₂ t t) * partialT T q t s)
      (iaeTriangle T) := by
  have hdiag22 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₂ p.1 p.1) (iaeTriangle T) :=
    hk₂₂.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ mem_iaeTriangle.mpr ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
        le_rfl, (mem_iaeTriangle.mp hp).2.2⟩
  exact (continuousOn_const.div hdiag22 fun _ hp ↦ hk₂₂_ne _
    ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
     (mem_iaeTriangle.mp hp).2.2⟩).mul (continuousOn_partialT hT hq)

private lemma continuousOn_volterraIntegral {T : ℝ} {q : ℝ → ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (iaeTriangle T)) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, q t s * u s) (Icc 0 T) := by
  rcases le_or_gt (0 : ℝ) T with h0T | hlt
  · let K : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t s ↦ ContinuousLinearMap.mul ℝ ℝ (q t (min s t))
    have hK_cont : ContinuousOn K.uncurry (Icc 0 T ×ˢ Icc 0 T) := by
      have hq_clamp : ContinuousOn (fun p : ℝ × ℝ ↦ q p.1 (min p.2 p.1))
          (Icc 0 T ×ˢ Icc 0 T) :=
        hq.comp (continuous_fst.prodMk (continuous_snd.min continuous_fst)).continuousOn
          fun _ hp ↦ mem_iaeTriangle.mpr ⟨le_min (mem_prod.mp hp).2.1 (mem_prod.mp hp).1.1,
            min_le_right _ _, (mem_prod.mp hp).1.2⟩
      exact (ContinuousLinearMap.mul ℝ ℝ).continuous.comp_continuousOn hq_clamp
    refine (continuousOn_volterraOp h0T hK_cont hu).congr fun t ht ↦ ?_
    rw [volterraOp_apply]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      simp [K, min_eq_left (uIcc_of_le ht.1 ▸ hs).2]
  · simp [Set.Icc_eq_empty_of_lt hlt]

/-- A sum of two causal Volterra integrals with jointly continuous kernels and continuous inputs
is continuous on $[0, T]$. -/
theorem continuousOn_volterraSum {T : ℝ} {k₁ k₂ : ℝ → ℝ → ℝ}
    (hk₁ : ContinuousOn (Function.uncurry k₁) (iaeTriangle T))
    (hk₂ : ContinuousOn (Function.uncurry k₂) (iaeTriangle T))
    {x y : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, (k₁ t s * x s + k₂ t s * y s)) (Icc 0 T) := by
  have heq : EqOn (fun t ↦ ∫ s in (0 : ℝ)..t, (k₁ t s * x s + k₂ t s * y s))
      (fun t ↦ (∫ s in (0 : ℝ)..t, k₁ t s * x s) + ∫ s in (0 : ℝ)..t, k₂ t s * y s)
      (Icc 0 T) := fun t ht ↦ by
    have hsub : uIcc 0 t ⊆ Icc 0 t := by rw [uIcc_of_le ht.1]
    have hslice₁ : ContinuousOn (fun s ↦ k₁ t s) (Icc 0 t) :=
      hk₁.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
    have hslice₂ : ContinuousOn (fun s ↦ k₂ t s) (Icc 0 t) :=
      hk₂.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
    have hi1 : IntervalIntegrable (fun s ↦ k₁ t s * x s) volume 0 t :=
      ((hslice₁.mul (hx.mono (Icc_subset_Icc_right ht.2))).mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ k₂ t s * y s) volume 0 t :=
      ((hslice₂.mul (hy.mono (Icc_subset_Icc_right ht.2))).mono hsub).intervalIntegrable
    exact intervalIntegral.integral_add hi1 hi2
  exact ((continuousOn_volterraIntegral hk₁ hx).add
    (continuousOn_volterraIntegral hk₂ hy)).congr heq

private lemma intervalIntegrable_double_kernel_basis {T : ℝ} (hT : 0 < T) {q : ℝ → ℝ → ℝ}
    (hq : ContinuousOn (Function.uncurry q) (iaeTriangle T)) (i j : ℕ) :
    IntervalIntegrable
      (fun t ↦ (∫ s in (0 : ℝ)..t, q t s * shiftedLegendreFun T i s) *
        shiftedLegendreFun T j t) volume 0 T :=
  (((continuousOn_volterraIntegral hq (continuous_shiftedLegendreFun T i).continuousOn).mul
    (continuous_shiftedLegendreFun T j).continuousOn).mono
    (by rw [uIcc_of_le hT.le])).intervalIntegrable

private lemma intervalIntegral_double_sum_mul_basis {T : ℝ} (hT : 0 < T)
    {k₁ k₂ : ℝ → ℝ → ℝ}
    (hk₁ : ContinuousOn (Function.uncurry k₁) (iaeTriangle T))
    (hk₂ : ContinuousOn (Function.uncurry k₂) (iaeTriangle T))
    {n : ℕ} (cx cy : Fin n → ℝ) (j : ℕ) :
    (∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t,
          (k₁ t s * shiftedLegendreExpansion T cx s +
           k₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) =
      (∑ i : Fin n, cx i *
        ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁ t s * shiftedLegendreFun T i s) *
            shiftedLegendreFun T j t) +
      (∑ i : Fin n, cy i *
        ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₂ t s * shiftedLegendreFun T i s) *
            shiftedLegendreFun T j t) := by
  have hinner_eq : ∀ t ∈ Icc 0 T,
      (∫ s in (0 : ℝ)..t,
          (k₁ t s * shiftedLegendreExpansion T cx s +
           k₂ t s * shiftedLegendreExpansion T cy s)) =
        (∑ i : Fin n, cx i * ∫ s in (0 : ℝ)..t, k₁ t s * shiftedLegendreFun T i s) +
        (∑ i : Fin n, cy i * ∫ s in (0 : ℝ)..t, k₂ t s * shiftedLegendreFun T i s) := by
    intro t ht
    have hsub : uIcc 0 t ⊆ Icc 0 t := by rw [uIcc_of_le ht.1]
    have hslice₁ : ContinuousOn (fun s ↦ k₁ t s) (Icc 0 t) :=
      hk₁.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
    have hslice₂ : ContinuousOn (fun s ↦ k₂ t s) (Icc 0 t) :=
      hk₂.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
    have hi_k1 : ∀ i : Fin n,
        IntervalIntegrable (fun s ↦ cx i * (k₁ t s * shiftedLegendreFun T i s)) volume 0 t :=
      fun i ↦ ((hslice₁.mul (continuous_shiftedLegendreFun T i).continuousOn).mono
        hsub).intervalIntegrable.const_mul (cx i)
    have hi_k2 : ∀ i : Fin n,
        IntervalIntegrable (fun s ↦ cy i * (k₂ t s * shiftedLegendreFun T i s)) volume 0 t :=
      fun i ↦ ((hslice₂.mul (continuous_shiftedLegendreFun T i).continuousOn).mono
        hsub).intervalIntegrable.const_mul (cy i)
    have hpt : (fun s ↦ k₁ t s * shiftedLegendreExpansion T cx s +
        k₂ t s * shiftedLegendreExpansion T cy s) =
        fun s ↦ (∑ i : Fin n, cx i * (k₁ t s * shiftedLegendreFun T i s)) +
          (∑ i : Fin n, cy i * (k₂ t s * shiftedLegendreFun T i s)) := by
      ext s
      simp only [shiftedLegendreExpansion_apply, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hs1 : IntervalIntegrable
        (fun s ↦ ∑ i : Fin n, cx i * (k₁ t s * shiftedLegendreFun T i s)) volume 0 t := by
      convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hi_k1 i
      simp
    have hs2 : IntervalIntegrable
        (fun s ↦ ∑ i : Fin n, cy i * (k₂ t s * shiftedLegendreFun T i s)) volume 0 t := by
      convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hi_k2 i
      simp
    rw [hpt, intervalIntegral.integral_add hs1 hs2,
      intervalIntegral.integral_finsetSum fun i _ ↦ hi_k1 i,
      intervalIntegral.integral_finsetSum fun i _ ↦ hi_k2 i]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  have houter_congr :
      (∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t,
          (k₁ t s * shiftedLegendreExpansion T cx s +
           k₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) =
      ∫ t in (0 : ℝ)..T,
        ((∑ i : Fin n, cx i *
            ((∫ s in (0 : ℝ)..t, k₁ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t)) +
         (∑ i : Fin n, cy i *
            ((∫ s in (0 : ℝ)..t, k₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hinner_eq t (uIcc_of_le hT.le ▸ ht), add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  have ho1 : ∀ i : Fin n, IntervalIntegrable (fun t ↦ cx i *
      ((∫ s in (0 : ℝ)..t, k₁ t s * shiftedLegendreFun T i s) *
        shiftedLegendreFun T j t)) volume 0 T := fun i ↦
    (intervalIntegrable_double_kernel_basis hT hk₁ i.1 j).const_mul (cx i)
  have ho2 : ∀ i : Fin n, IntervalIntegrable (fun t ↦ cy i *
      ((∫ s in (0 : ℝ)..t, k₂ t s * shiftedLegendreFun T i s) *
        shiftedLegendreFun T j t)) volume 0 T := fun i ↦
    (intervalIntegrable_double_kernel_basis hT hk₂ i.1 j).const_mul (cy i)
  have hso1 : IntervalIntegrable (fun t ↦ ∑ i : Fin n, cx i *
      ((∫ s in (0 : ℝ)..t, k₁ t s * shiftedLegendreFun T i s) *
        shiftedLegendreFun T j t)) volume 0 T := by
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦ ho1 i
    simp
  have hso2 : IntervalIntegrable (fun t ↦ ∑ i : Fin n, cy i *
      ((∫ s in (0 : ℝ)..t, k₂ t s * shiftedLegendreFun T i s) *
        shiftedLegendreFun T j t)) volume 0 T := by
    convert IntervalIntegrable.sum Finset.univ fun i _ ↦ ho2 i
    simp
  rw [houter_congr, intervalIntegral.integral_add hso1 hso2,
    intervalIntegral.integral_finsetSum fun i _ ↦ ho1 i,
    intervalIntegral.integral_finsetSum fun i _ ↦ ho2 i]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _

/-- **Direct shifted Legendre Galerkin linear system** for the semi-explicit index-$1$ IAE. -/
def IsDirectGalerkinCoeffSolution (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ) {n : ℕ} (cx cy : Fin n → ℝ) : Prop :=
  (∀ j : Fin n,
    cx j =
      (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
      (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
      (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t)) ∧
  (∀ j : Fin n,
    (0 : ℝ) =
      (∫ t in (0 : ℝ)..T, f₂ t * shiftedLegendreFun T j t) +
      (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, k₂₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
      (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, k₂₂ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t))

theorem isDirectGalerkinCoeffSolution_def (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ) {n : ℕ} (cx cy : Fin n → ℝ) :
    IsDirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy =
      ((∀ j : Fin n,
        cx j =
          (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t) +
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t)) ∧
      (∀ j : Fin n,
        (0 : ℝ) =
          (∫ t in (0 : ℝ)..T, f₂ t * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₂₁ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t) +
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₂₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t))) := by rfl

@[simp, grind =]
theorem isDirectGalerkinCoeffSolution_iff {T : ℝ} {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {n : ℕ} {cx cy : Fin n → ℝ} :
    IsDirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      (∀ j : Fin n,
        cx j =
          (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t) +
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t)) ∧
      (∀ j : Fin n,
        (0 : ℝ) =
          (∫ t in (0 : ℝ)..T, f₂ t * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₂₁ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t) +
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₂₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t)) := Iff.rfl

/-- **Repaired indirect shifted Legendre Galerkin linear system** with the test basis factor
$V_{T_j}(t)$ included inside the differentiated forcing integral. -/
def IsRepairedIndirectGalerkinCoeffSolution (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ) {n : ℕ} (cx cy : Fin n → ℝ) : Prop :=
  (∀ j : Fin n,
    cx j =
      (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
      (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
      (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t)) ∧
  (∀ j : Fin n,
    cy j =
      -(∫ t in (0 : ℝ)..T,
          (derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) -
      (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreFun T i s) *
          shiftedLegendreFun T j t) -
      (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) -
      (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreFun T i s) *
          shiftedLegendreFun T j t))

theorem isRepairedIndirectGalerkinCoeffSolution_def (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ) {n : ℕ} (cx cy : Fin n → ℝ) :
    IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy =
      ((∀ j : Fin n,
        cx j =
          (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t) +
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t)) ∧
      (∀ j : Fin n,
        cy j =
          -(∫ t in (0 : ℝ)..T,
              (derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s *
              shiftedLegendreFun T i s) * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s *
              shiftedLegendreFun T i s) * shiftedLegendreFun T j t))) := by rfl

@[simp, grind =]
theorem isRepairedIndirectGalerkinCoeffSolution_iff {T : ℝ} {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {n : ℕ} {cx cy : Fin n → ℝ} :
    IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      (∀ j : Fin n,
        cx j =
          (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t) +
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t)) ∧
      (∀ j : Fin n,
        cy j =
          -(∫ t in (0 : ℝ)..T,
              (derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s *
              shiftedLegendreFun T i s) * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s *
              shiftedLegendreFun T i s) * shiftedLegendreFun T j t)) := Iff.rfl

/-- **Unprojected second indirect coordinate equation**, omitting the test factor $V_{T_j}(t)$
inside the first integral on the right-hand side. -/
def IsPrintedE3cEquation (T : ℝ) (k₂₁ k₂₂ : ℝ → ℝ → ℝ) (f₂ : ℝ → ℝ)
    {n : ℕ} (cx cy : Fin n → ℝ) : Prop :=
  ∀ j : Fin n,
    cy j =
      -(∫ t in (0 : ℝ)..T, derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
      (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreFun T i s) *
          shiftedLegendreFun T j t) -
      (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) -
      (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
        (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreFun T i s) *
          shiftedLegendreFun T j t)

theorem isPrintedE3cEquation_def (T : ℝ) (k₂₁ k₂₂ : ℝ → ℝ → ℝ) (f₂ : ℝ → ℝ)
    {n : ℕ} (cx cy : Fin n → ℝ) :
    IsPrintedE3cEquation T k₂₁ k₂₂ f₂ cx cy =
      (∀ j : Fin n,
        cy j =
          -(∫ t in (0 : ℝ)..T, derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s *
              shiftedLegendreFun T i s) * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s *
              shiftedLegendreFun T i s) * shiftedLegendreFun T j t)) := by rfl

@[simp, grind =]
theorem isPrintedE3cEquation_iff {T : ℝ} {k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₂ : ℝ → ℝ}
    {n : ℕ} {cx cy : Fin n → ℝ} :
    IsPrintedE3cEquation T k₂₁ k₂₂ f₂ cx cy ↔
      ∀ j : Fin n,
        cy j =
          -(∫ t in (0 : ℝ)..T, derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s *
              shiftedLegendreFun T i s) * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s *
              shiftedLegendreFun T i s) * shiftedLegendreFun T j t) := Iff.rfl

/-- **Substituted Fredholm--Volterra Galerkin coefficient system**, obtained by testing the
components of $(I - K)(x_n, y_n) = (F_1, F_2)$ against $V_{T_j}$ on `[0, T]`. -/
def IsInfGalerkinCoeffSolution (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ) {n : ℕ} (cx cy : Fin n → ℝ) : Prop :=
  (∀ j : Fin n,
    (∫ t in (0 : ℝ)..T,
      (shiftedLegendreExpansion T cx t -
        ∫ s in (0 : ℝ)..T,
          (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
           infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) *
        shiftedLegendreFun T j t) =
      ∫ t in (0 : ℝ)..T, infRHS1 f₁ t * shiftedLegendreFun T j t) ∧
  (∀ j : Fin n,
    (∫ t in (0 : ℝ)..T,
      (shiftedLegendreExpansion T cy t -
        ∫ s in (0 : ℝ)..T,
          (infKernel21 T k₁₁ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cx s +
           infKernel22 T k₁₂ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cy s)) *
        shiftedLegendreFun T j t) =
      ∫ t in (0 : ℝ)..T, infRHS2 T k₂₁ k₂₂ f₁ f₂ t * shiftedLegendreFun T j t)

theorem isInfGalerkinCoeffSolution_def (T : ℝ) (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (f₁ f₂ : ℝ → ℝ) {n : ℕ} (cx cy : Fin n → ℝ) :
    IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy =
      ((∀ j : Fin n,
        (∫ t in (0 : ℝ)..T,
          (shiftedLegendreExpansion T cx t -
            ∫ s in (0 : ℝ)..T,
              (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
               infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) *
            shiftedLegendreFun T j t) =
          ∫ t in (0 : ℝ)..T, infRHS1 f₁ t * shiftedLegendreFun T j t) ∧
      (∀ j : Fin n,
        (∫ t in (0 : ℝ)..T,
          (shiftedLegendreExpansion T cy t -
            ∫ s in (0 : ℝ)..T,
              (infKernel21 T k₁₁ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cx s +
               infKernel22 T k₁₂ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cy s)) *
            shiftedLegendreFun T j t) =
          ∫ t in (0 : ℝ)..T, infRHS2 T k₂₁ k₂₂ f₁ f₂ t * shiftedLegendreFun T j t)) := by rfl

@[simp, grind =]
theorem isInfGalerkinCoeffSolution_iff {T : ℝ} {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} {n : ℕ} {cx cy : Fin n → ℝ} :
    IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      (∀ j : Fin n,
        (∫ t in (0 : ℝ)..T,
          (shiftedLegendreExpansion T cx t -
            ∫ s in (0 : ℝ)..T,
              (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
               infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) *
            shiftedLegendreFun T j t) =
          ∫ t in (0 : ℝ)..T, infRHS1 f₁ t * shiftedLegendreFun T j t) ∧
      (∀ j : Fin n,
        (∫ t in (0 : ℝ)..T,
          (shiftedLegendreExpansion T cy t -
            ∫ s in (0 : ℝ)..T,
              (infKernel21 T k₁₁ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cx s +
               infKernel22 T k₁₂ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cy s)) *
            shiftedLegendreFun T j t) =
          ∫ t in (0 : ℝ)..T, infRHS2 T k₂₁ k₂₂ f₁ f₂ t * shiftedLegendreFun T j t) := Iff.rfl

/-! ### 3. $L^2$ Galerkin Projection Equivalences -/

private lemma inner_toL2Icc_expansion_basis {T : ℝ} (hT : 0 < T) {n : ℕ} (c : Fin n → ℝ)
    (j : Fin n) :
    inner ℝ (toL2Icc (shiftedLegendreExpansion T c)
        (continuousOn_shiftedLegendreExpansion T c))
      (shiftedLegendreBasis hT j) = c j := by
  rw [toL2Icc_shiftedLegendreExpansion hT c, sum_inner]
  have hterm : ∀ i : Fin n,
      inner ℝ (c i • shiftedLegendreBasis hT i) (shiftedLegendreBasis hT j) =
        if i = j then c i else 0 := fun i ↦ by
    rw [real_inner_smul_left, inner_shiftedLegendreBasis hT i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Fin.val_injective.ne hij]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma intervalIntegral_expansion_mul_basis {T : ℝ} (hT : 0 < T) {n : ℕ}
    (c : Fin n → ℝ) (j : Fin n) :
    (∫ t in (0 : ℝ)..T, shiftedLegendreExpansion T c t * shiftedLegendreFun T j t) = c j := by
  rw [← inner_toL2Icc_shiftedLegendreBasis hT (continuousOn_shiftedLegendreExpansion T c) j,
    inner_toL2Icc_expansion_basis hT c j]

/-- Reduction of the first causal substituted integral over `[0, T]` to `[0, t]`. -/
theorem intervalIntegral_zero_to_T_infKernel1 {T : ℝ} {k₁₁ k₁₂ : ℝ → ℝ → ℝ}
    {x y : ℝ → ℝ} (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..T, (infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s)) =
      ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s) := by
  have h1 : IntervalIntegrable
      (fun s ↦ infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s) volume 0 t := by
    have hslice₁ : ContinuousOn (fun s ↦ k₁₁ t s) (Icc 0 t) :=
      hk₁₁.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
    have hslice₂ : ContinuousOn (fun s ↦ k₁₂ t s) (Icc 0 t) :=
      hk₁₂.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
    have hc : ContinuousOn (fun s ↦ k₁₁ t s * x s + k₁₂ t s * y s) (Icc 0 t) :=
      (hslice₁.mul (hx.mono (Icc_subset_Icc_right ht.2))).add
        (hslice₂.mul (hy.mono (Icc_subset_Icc_right ht.2)))
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (((hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).congr_fun
        (fun s hs ↦ by simp [infKernel11_apply, infKernel12_apply, hs.2])
        measurableSet_Ioc)
  have h2 : IntervalIntegrable
      (fun s ↦ infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s) volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
      ((integrableOn_zero (μ := volume) (s := Ioc t T)).congr_fun
        (fun s hs ↦ by simp [infKernel11_apply, infKernel12_apply, not_le.mpr hs.1])
        measurableSet_Ioc)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have ha : (∫ s in (0 : ℝ)..t,
      (infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s)) =
      ∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s) := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ by
      simp [infKernel11_apply, infKernel12_apply, hs.2]
  have hb : (∫ s in t..T, (infKernel11 k₁₁ t s * x s + infKernel12 k₁₂ t s * y s)) = 0 := by
    rw [intervalIntegral.integral_of_le ht.2]
    exact (setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ by
      simp [infKernel11_apply, infKernel12_apply, not_le.mpr hs.1]).trans
      (MeasureTheory.integral_zero ℝ ℝ)
  rw [ha, hb, add_zero]

/-- Reduction of the second causal substituted integral over `[0, T]` to `[0, t]`. -/
theorem intervalIntegral_zero_to_T_infKernel2 {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {x y : ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0 : ℝ)..T,
      (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) =
      -(k₂₁ t t / k₂₂ t t) * (∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) -
        ∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
           (1 / k₂₂ t t) * partialT T k₂₂ t s * y s) := by
  have hp₂₁ := continuousOn_partialT hT hk₂₁
  have hp₂₂ := continuousOn_partialT hT hk₂₂
  have hslice₁ : ContinuousOn (fun s ↦ k₁₁ t s) (Icc 0 t) :=
    hk₁₁.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
  have hslice₂ : ContinuousOn (fun s ↦ k₁₂ t s) (Icc 0 t) :=
    hk₁₂.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
  have hpslice₁ : ContinuousOn (fun s ↦ partialT T k₂₁ t s) (Icc 0 t) :=
    hp₂₁.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
  have hpslice₂ : ContinuousOn (fun s ↦ partialT T k₂₂ t s) (Icc 0 t) :=
    hp₂₂.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ mem_iaeTriangle.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2, ht.2⟩
  have hk1 : ContinuousOn (fun s ↦ k₁₁ t s * x s) (Icc 0 t) :=
    hslice₁.mul (hx.mono (Icc_subset_Icc_right ht.2))
  have hk2 : ContinuousOn (fun s ↦ k₁₂ t s * y s) (Icc 0 t) :=
    hslice₂.mul (hy.mono (Icc_subset_Icc_right ht.2))
  have hp1 : ContinuousOn (fun s ↦ partialT T k₂₁ t s * x s) (Icc 0 t) :=
    hpslice₁.mul (hx.mono (Icc_subset_Icc_right ht.2))
  have hp2 : ContinuousOn (fun s ↦ partialT T k₂₂ t s * y s) (Icc 0 t) :=
    hpslice₂.mul (hy.mono (Icc_subset_Icc_right ht.2))
  have hc_trunc : ContinuousOn (fun s ↦
      (-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) * x s +
      (-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) * y s)
      (Icc 0 t) :=
    ((hk1.const_mul (-(k₂₁ t t / k₂₂ t t))).sub (hp1.const_mul (1 / k₂₂ t t))).add
      ((hk2.const_mul (-(k₂₁ t t / k₂₂ t t))).sub (hp2.const_mul (1 / k₂₂ t t))) |>.congr
      fun _ _ ↦ by dsimp; ring
  have h1 : IntervalIntegrable
      (fun s ↦ infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (((hc_trunc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).congr_fun
        (fun _ hs ↦ by simp [infKernel21_apply, infKernel22_apply, hs.2])
        measurableSet_Ioc)
  have h2 : IntervalIntegrable
      (fun s ↦ infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)
      volume t T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2).mpr
      ((integrableOn_zero (μ := volume) (s := Ioc t T)).congr_fun
        (fun _ hs ↦ by simp [infKernel21_apply, infKernel22_apply, not_le.mpr hs.1])
        measurableSet_Ioc)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hb : (∫ s in t..T,
      (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) = 0 := by
    rw [intervalIntegral.integral_of_le ht.2]
    exact (setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ by
      simp [infKernel21_apply, infKernel22_apply, not_le.mpr hs.1]).trans
      (MeasureTheory.integral_zero ℝ ℝ)
  have ha : (∫ s in (0 : ℝ)..t,
      (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) =
      -(k₂₁ t t / k₂₂ t t) * (∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) -
        ∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
           (1 / k₂₂ t t) * partialT T k₂₂ t s * y s) := by
    have hcongr_left : (∫ s in (0 : ℝ)..t,
        (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) =
        ∫ s in (0 : ℝ)..t,
          ((-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) * x s +
           (-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) * y s) := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ hs ↦ by
        simp [infKernel21_apply, infKernel22_apply, hs.2]
    have hsub : uIcc 0 t ⊆ Icc 0 t := by rw [uIcc_of_le ht.1]
    have hi1 : IntervalIntegrable
        (fun s ↦ -(k₂₁ t t / k₂₂ t t) * (k₁₁ t s * x s + k₁₂ t s * y s)) volume 0 t :=
      (((hk1.add hk2).const_mul (-(k₂₁ t t / k₂₂ t t))).mono hsub).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun s ↦ (1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
          (1 / k₂₂ t t) * partialT T k₂₂ t s * y s) volume 0 t :=
      (((hp1.const_mul (1 / k₂₂ t t)).add (hp2.const_mul (1 / k₂₂ t t))).congr
        (fun _ _ ↦ by dsimp; ring) |>.mono hsub).intervalIntegrable
    rw [hcongr_left, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [ha, hb, add_zero]

/-- Continuity of the second substituted right-hand side `infRHS2` on $[0, T]$. -/
theorem continuousOn_infRHS2 {T : ℝ} (hT : 0 < T) {k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    ContinuousOn (infRHS2 T k₂₁ k₂₂ f₁ f₂) (Icc 0 T) := by
  have hdf₂ := hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hd21 := continuousOn_diag hk₂₁.continuousOn
  have hd22 := continuousOn_diag hk₂₂.continuousOn
  refine ((hdf₂.neg.div hd22 hk₂₂_ne).sub ((hd21.div hd22 hk₂₂_ne).mul hf₁)).congr
    fun t _ ↦ by
      simp only [infRHS2_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, Pi.mul_apply]

/-- Continuity of the second substituted operator component on $[0, T]$. -/
theorem continuousOn_infRow2 {T : ℝ} (hT : 0 < T) {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {x y : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T)) :
    ContinuousOn (fun t ↦ y t - ∫ s in (0 : ℝ)..T,
      (infKernel21 T k₁₁ k₂₁ k₂₂ t s * x s + infKernel22 T k₁₂ k₂₁ k₂₂ t s * y s)) (Icc 0 T) := by
  have hd21 := continuousOn_diag hk₂₁.continuousOn
  have hd22 := continuousOn_diag hk₂₂.continuousOn
  have hv1 := continuousOn_volterraSum hk₁₁ hk₁₂ hx hy
  have hv2 := continuousOn_volterraSum (continuousOn_invDiag_mul_partialT hT hk₂₁ hk₂₂ hk₂₂_ne)
    (continuousOn_invDiag_mul_partialT hT hk₂₂ hk₂₂ hk₂₂_ne) hx hy
  have htarget : ContinuousOn (fun t ↦ y t -
      (-(k₂₁ t t / k₂₂ t t) * (∫ s in (0 : ℝ)..t, (k₁₁ t s * x s + k₁₂ t s * y s)) -
        ∫ s in (0 : ℝ)..t, ((1 / k₂₂ t t) * partialT T k₂₁ t s * x s +
          (1 / k₂₂ t t) * partialT T k₂₂ t s * y s))) (Icc 0 T) :=
    hy.sub (((hd21.div hd22 hk₂₂_ne).neg.mul hv1).sub
      (hv2.congr fun t ht ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring))
  exact htarget.congr fun t ht ↦ by
    rw [intervalIntegral_zero_to_T_infKernel2 hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hx hy ht]

private lemma intervalIntegrable_volterraSum_mul_basis {T : ℝ} (hT : 0 < T)
    {k₁ k₂ : ℝ → ℝ → ℝ} (hk₁ : ContinuousOn (Function.uncurry k₁) (iaeTriangle T))
    (hk₂ : ContinuousOn (Function.uncurry k₂) (iaeTriangle T))
    {n : ℕ} (cx cy : Fin n → ℝ) (j : ℕ) :
    IntervalIntegrable
      (fun t ↦ (∫ s in (0 : ℝ)..t,
        (k₁ t s * shiftedLegendreExpansion T cx s +
         k₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t)
      volume 0 T :=
  ((continuousOn_volterraSum hk₁ hk₂
    (continuousOn_shiftedLegendreExpansion T cx)
    (continuousOn_shiftedLegendreExpansion T cy)).mul
    (continuous_shiftedLegendreFun T j).continuousOn).mono
    (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)

/-- **Direct Galerkin projection equivalence:** `(cx, cy)` solves `IsDirectGalerkinCoeffSolution`
if and only if `galerkinProj (shiftedLegendreBasis hT) n` applied to the two components of
`iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂ x_n y_n` equals `galerkinProj (shiftedLegendreBasis hT) n` applied
to `(f₁, f₂)` in `L2Icc T`. -/
theorem isDirectGalerkinCoeffSolution_iff_proj {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContinuousOn f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContinuousOn (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContinuousOn (Function.uncurry k₂₂) (iaeTriangle T))
    {n : ℕ} (cx cy : Fin n → ℝ)
    (hK₁ : ContinuousOn (fun t ↦ (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂
      (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) t).1) (Icc 0 T) :=
      ((continuousOn_shiftedLegendreExpansion T cx).sub (continuousOn_volterraSum hk₁₁ hk₁₂
        (continuousOn_shiftedLegendreExpansion T cx)
        (continuousOn_shiftedLegendreExpansion T cy))).congr fun _ _ ↦ by
          simp [iaeDirectOp_fst])
    (hK₂ : ContinuousOn (fun t ↦ (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂
      (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) t).2) (Icc 0 T) :=
      ((continuousOn_volterraSum hk₂₁ hk₂₂
        (continuousOn_shiftedLegendreExpansion T cx)
        (continuousOn_shiftedLegendreExpansion T cy)).neg).congr fun _ _ ↦ by
          simp [iaeDirectOp_snd]) :
    IsDirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      galerkinProj (shiftedLegendreBasis hT) n
          (toL2Icc (fun t ↦ (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂
            (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) t).1) hK₁) =
          galerkinProj (shiftedLegendreBasis hT) n (toL2Icc f₁ hf₁) ∧
        galerkinProj (shiftedLegendreBasis hT) n
          (toL2Icc (fun t ↦ (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂
            (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) t).2) hK₂) =
          galerkinProj (shiftedLegendreBasis hT) n (toL2Icc f₂ hf₂) := by
  rw [galerkinProj_eq_iff, galerkinProj_eq_iff, isDirectGalerkinCoeffSolution_iff]
  simp_rw [inner_toL2Icc_shiftedLegendreBasis hT]
  have hf_sub : ∀ j : Fin n,
      (∫ t in (0 : ℝ)..T, (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂
        (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) t).1 *
        shiftedLegendreFun T j t) =
      cx j -
        (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) -
        (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) *
            shiftedLegendreFun T j t) := fun j ↦ by
    have hx_int : IntervalIntegrable
        (fun t ↦ shiftedLegendreExpansion T cx t * shiftedLegendreFun T j t) volume 0 T :=
      ((continuousOn_shiftedLegendreExpansion T cx).mul
        (continuous_shiftedLegendreFun T j).continuousOn).mono
        (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
    have hv_int := intervalIntegrable_volterraSum_mul_basis hT hk₁₁ hk₁₂ cx cy j.1
    have hsplit : (fun t ↦ (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂
        (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) t).1 *
        shiftedLegendreFun T j t) =
        fun t ↦ shiftedLegendreExpansion T cx t * shiftedLegendreFun T j t -
          (∫ s in (0 : ℝ)..t, (k₁₁ t s * shiftedLegendreExpansion T cx s +
            k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t := by
      ext t; simp [iaeDirectOp_fst, sub_mul]
    rw [hsplit, intervalIntegral.integral_sub hx_int hv_int,
      intervalIntegral_expansion_mul_basis hT cx j,
      intervalIntegral_double_sum_mul_basis hT hk₁₁ hk₁₂ cx cy j]
    ring
  have hs_sub : ∀ j : Fin n,
      (∫ t in (0 : ℝ)..T, (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂
        (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) t).2 *
        shiftedLegendreFun T j t) =
      -(∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₂₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) -
        (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₂₂ t s * shiftedLegendreFun T i s) *
            shiftedLegendreFun T j t) := fun j ↦ by
    have hsplit : (fun t ↦ (iaeDirectOp k₁₁ k₁₂ k₂₁ k₂₂
        (shiftedLegendreExpansion T cx) (shiftedLegendreExpansion T cy) t).2 *
        shiftedLegendreFun T j t) =
        fun t ↦ -((∫ s in (0 : ℝ)..t, (k₂₁ t s * shiftedLegendreExpansion T cx s +
            k₂₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) := by
      ext t; simp [iaeDirectOp_snd, neg_mul]
    rw [hsplit, intervalIntegral.integral_neg,
      intervalIntegral_double_sum_mul_basis hT hk₂₁ hk₂₂ cx cy j]
    ring
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [hf_sub j]; constructor <;> intro h <;> linarith
  · rw [hs_sub j]; constructor <;> intro h <;> linarith

private lemma intervalIntegral_row1_rhs_eq {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ : ℝ → ℝ → ℝ} {f₁ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    {n : ℕ} (cx cy : Fin n → ℝ) (j : Fin n) :
    (∫ t in (0 : ℝ)..T, (f₁ t + ∫ s in (0 : ℝ)..t,
        (k₁₁ t s * shiftedLegendreExpansion T cx s +
         k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) =
      (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
        (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
        (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) := by
  have hi1 : IntervalIntegrable (fun t ↦ f₁ t * shiftedLegendreFun T j t) volume 0 T :=
    (hf₁.mul (continuous_shiftedLegendreFun T j).continuousOn).mono
      (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
  have hi2 := intervalIntegrable_volterraSum_mul_basis hT hk₁₁ hk₁₂ cx cy j.1
  have hsplit : (fun t ↦ (f₁ t + ∫ s in (0 : ℝ)..t,
      (k₁₁ t s * shiftedLegendreExpansion T cx s +
       k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) =
      fun t ↦ f₁ t * shiftedLegendreFun T j t +
        (∫ s in (0 : ℝ)..t, (k₁₁ t s * shiftedLegendreExpansion T cx s +
          k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t := by
    ext t; ring
  rw [hsplit, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral_double_sum_mul_basis hT hk₁₁ hk₁₂ cx cy j, add_assoc]

private lemma intervalIntegral_row2_rhs_eq {T : ℝ} (hT : 0 < T)
    {k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₂ : ℝ → ℝ} (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) {n : ℕ} (cx cy : Fin n → ℝ) (j : Fin n) :
    (∫ t in (0 : ℝ)..T, (-(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t -
        ∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s +
           (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s)) *
        shiftedLegendreFun T j t) =
      -(∫ t in (0 : ℝ)..T,
          (derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) -
        (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreFun T i s) *
            shiftedLegendreFun T j t) -
        (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
          (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) -
        (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreFun T i s) *
            shiftedLegendreFun T j t) := by
  have hdf₂ := hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hd21 := continuousOn_diag hk₂₁.continuousOn
  have hd22 := continuousOn_diag hk₂₂.continuousOn
  have hk_p1 := continuousOn_invDiag_mul_partialT hT hk₂₁ hk₂₂ hk₂₂_ne
  have hk_p2 := continuousOn_invDiag_mul_partialT hT hk₂₂ hk₂₂ hk₂₂_ne
  have hif : IntervalIntegrable
      (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) volume 0 T :=
    (((hdf₂.div hd22 hk₂₂_ne).neg).mul
      (continuous_shiftedLegendreFun T j).continuousOn).mono
      (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
  have hix : IntervalIntegrable
      (fun t ↦ (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t * shiftedLegendreFun T j t)
      volume 0 T :=
    (((hd21.div hd22 hk₂₂_ne).mul (continuousOn_shiftedLegendreExpansion T cx)).mul
      (continuous_shiftedLegendreFun T j).continuousOn).mono
      (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
  have hiv : IntervalIntegrable
      (fun t ↦ (∫ s in (0 : ℝ)..t,
        (((1 / k₂₂ t t) * partialT T k₂₁ t s) * shiftedLegendreExpansion T cx s +
         ((1 / k₂₂ t t) * partialT T k₂₂ t s) * shiftedLegendreExpansion T cy s)) *
        shiftedLegendreFun T j t) volume 0 T := by
    have hiv_raw := ((continuousOn_volterraSum hk_p1 hk_p2
      (continuousOn_shiftedLegendreExpansion T cx)
      (continuousOn_shiftedLegendreExpansion T cy)).mul
      (continuous_shiftedLegendreFun T j).continuousOn).mono
      (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
    simpa only [Pi.mul_def, mul_assoc] using hiv_raw
  have hsplit : (fun t ↦ (-(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
      (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t -
      ∫ s in (0 : ℝ)..t,
        (((1 / k₂₂ t t) * partialT T k₂₁ t s) * shiftedLegendreExpansion T cx s +
         ((1 / k₂₂ t t) * partialT T k₂₂ t s) * shiftedLegendreExpansion T cy s)) *
      shiftedLegendreFun T j t) =
      fun t ↦ (-(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t -
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t * shiftedLegendreFun T j t) -
        (∫ s in (0 : ℝ)..t,
          (((1 / k₂₂ t t) * partialT T k₂₁ t s) * shiftedLegendreExpansion T cx s +
           ((1 / k₂₂ t t) * partialT T k₂₂ t s) * shiftedLegendreExpansion T cy s)) *
          shiftedLegendreFun T j t := by
    ext t; ring
  have hdiag_sum :
      (∫ t in (0 : ℝ)..T,
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t * shiftedLegendreFun T j t) =
      ∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t := by
    have hid : ∀ i : Fin n, IntervalIntegrable (fun t ↦ cx i * ((k₂₁ t t / k₂₂ t t) *
        shiftedLegendreFun T i t * shiftedLegendreFun T j t)) volume 0 T := fun i ↦
      ((((hd21.div hd22 hk₂₂_ne).mul (continuous_shiftedLegendreFun T i).continuousOn).mul
        (continuous_shiftedLegendreFun T j).continuousOn).mono
        (by rw [uIcc_of_le hT.le])).intervalIntegrable.const_mul (cx i)
    have hpt : (fun t ↦ (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t *
        shiftedLegendreFun T j t) =
        fun t ↦ ∑ i : Fin n, cx i * ((k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t *
          shiftedLegendreFun T j t) := by
      ext t
      simp only [shiftedLegendreExpansion_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpt, intervalIntegral.integral_finsetSum fun i _ ↦ hid i]
    refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  have hint_neg : (∫ t in (0 : ℝ)..T,
      -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) =
      -(∫ t in (0 : ℝ)..T, (derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) := by
    simp_rw [neg_mul, intervalIntegral.integral_neg]
  rw [hsplit, intervalIntegral.integral_sub (hif.sub hix) hiv,
    intervalIntegral.integral_sub hif hix, hint_neg, hdiag_sum,
    intervalIntegral_double_sum_mul_basis hT hk_p1 hk_p2 cx cy j]
  simp_rw [mul_assoc]
  ring

/-- **Repaired indirect Galerkin projection equivalence:** `(cx, cy)` solves
`IsRepairedIndirectGalerkinCoeffSolution` if and only if `galerkinProj (shiftedLegendreBasis hT) n`
applied to the left- and right-hand sides of the indirect Volterra equations coincide in
`L2Icc T`. -/
theorem isRepairedIndirectGalerkinCoeffSolution_iff_proj {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    {n : ℕ} (cx cy : Fin n → ℝ)
    (hL₁ : ContinuousOn (shiftedLegendreExpansion T cx) (Icc 0 T) :=
      continuousOn_shiftedLegendreExpansion T cx)
    (hR₁ : ContinuousOn (fun t ↦ f₁ t + ∫ s in (0 : ℝ)..t,
        (k₁₁ t s * shiftedLegendreExpansion T cx s +
         k₁₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T) :=
      hf₁.add (continuousOn_volterraSum hk₁₁ hk₁₂
        (continuousOn_shiftedLegendreExpansion T cx)
        (continuousOn_shiftedLegendreExpansion T cy)))
    (hL₂ : ContinuousOn (shiftedLegendreExpansion T cy) (Icc 0 T) :=
      continuousOn_shiftedLegendreExpansion T cy)
    (hR₂ : ContinuousOn (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t -
        ∫ s in (0 : ℝ)..t,
          ((1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s +
           (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T) :=
      ((hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).div
        (continuousOn_diag hk₂₂.continuousOn) hk₂₂_ne |>.neg.sub
        (((continuousOn_diag hk₂₁.continuousOn).div (continuousOn_diag hk₂₂.continuousOn)
          hk₂₂_ne).mul (continuousOn_shiftedLegendreExpansion T cx))).sub
        (continuousOn_volterraSum (continuousOn_invDiag_mul_partialT hT hk₂₁ hk₂₂ hk₂₂_ne)
          (continuousOn_invDiag_mul_partialT hT hk₂₂ hk₂₂ hk₂₂_ne)
          (continuousOn_shiftedLegendreExpansion T cx)
          (continuousOn_shiftedLegendreExpansion T cy))) :
    IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      galerkinProj (shiftedLegendreBasis hT) n
          (toL2Icc (shiftedLegendreExpansion T cx) hL₁) =
          galerkinProj (shiftedLegendreBasis hT) n
            (toL2Icc (fun t ↦ f₁ t + ∫ s in (0 : ℝ)..t,
              (k₁₁ t s * shiftedLegendreExpansion T cx s +
               k₁₂ t s * shiftedLegendreExpansion T cy s)) hR₁) ∧
        galerkinProj (shiftedLegendreBasis hT) n
          (toL2Icc (shiftedLegendreExpansion T cy) hL₂) =
          galerkinProj (shiftedLegendreBasis hT) n
            (toL2Icc (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) -
              (k₂₁ t t / k₂₂ t t) * shiftedLegendreExpansion T cx t -
              ∫ s in (0 : ℝ)..t,
                ((1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreExpansion T cx s +
                 (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreExpansion T cy s))
              hR₂) := by
  rw [galerkinProj_eq_iff, galerkinProj_eq_iff, isRepairedIndirectGalerkinCoeffSolution_iff]
  simp_rw [inner_toL2Icc_shiftedLegendreBasis hT, intervalIntegral_expansion_mul_basis hT]
  refine and_congr (forall_congr' fun j ↦ ?_) (forall_congr' fun j ↦ ?_)
  · rw [intervalIntegral_row1_rhs_eq hT hf₁ hk₁₁ hk₁₂ cx cy j]
  · rw [intervalIntegral_row2_rhs_eq hT hf₂ hk₂₁ hk₂₂ hk₂₂_ne cx cy j]

/-- **Substituted Fredholm--Volterra Galerkin projection equivalence:** `(cx, cy)` solves
`IsInfGalerkinCoeffSolution` if and only if `galerkinProj (shiftedLegendreBasis hT) n` applied
to the two components of $(I - K)(x_n, y_n)$ equals `galerkinProj (shiftedLegendreBasis hT) n`
applied to `(infRHS1 f₁, infRHS2 T k₂₁ k₂₂ f₁ f₂)`. -/
theorem isInfGalerkinCoeffSolution_iff_proj {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    {n : ℕ} (cx cy : Fin n → ℝ)
    (hL₁ : ContinuousOn (fun t ↦ shiftedLegendreExpansion T cx t -
      ∫ s in (0 : ℝ)..T,
        (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
         infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T) :=
      ((continuousOn_shiftedLegendreExpansion T cx).sub (continuousOn_volterraSum hk₁₁ hk₁₂
        (continuousOn_shiftedLegendreExpansion T cx)
        (continuousOn_shiftedLegendreExpansion T cy))).congr fun t ht ↦ by
          simp only [Pi.sub_apply, intervalIntegral_zero_to_T_infKernel1 hk₁₁ hk₁₂
            (continuousOn_shiftedLegendreExpansion T cx)
            (continuousOn_shiftedLegendreExpansion T cy) ht])
    (hL₂ : ContinuousOn (fun t ↦ shiftedLegendreExpansion T cy t -
      ∫ s in (0 : ℝ)..T,
        (infKernel21 T k₁₁ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cx s +
         infKernel22 T k₁₂ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cy s)) (Icc 0 T) :=
      continuousOn_infRow2 hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
        (continuousOn_shiftedLegendreExpansion T cx)
        (continuousOn_shiftedLegendreExpansion T cy))
    (hF₁ : ContinuousOn (infRHS1 f₁) (Icc 0 T) := hf₁.congr fun _ _ ↦ by rw [infRHS1_apply])
    (hF₂ : ContinuousOn (infRHS2 T k₂₁ k₂₂ f₁ f₂) (Icc 0 T) :=
      continuousOn_infRHS2 hT hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne) :
    IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      galerkinProj (shiftedLegendreBasis hT) n (toL2Icc _ hL₁) =
          galerkinProj (shiftedLegendreBasis hT) n (toL2Icc _ hF₁) ∧
        galerkinProj (shiftedLegendreBasis hT) n (toL2Icc _ hL₂) =
          galerkinProj (shiftedLegendreBasis hT) n (toL2Icc _ hF₂) := by
  rw [galerkinProj_eq_iff, galerkinProj_eq_iff, isInfGalerkinCoeffSolution_iff]
  simp_rw [inner_toL2Icc_shiftedLegendreBasis hT]

/-! ### 4. Constant-Ratio Equivalence Theorem -/

/-- Exact coefficient-form rewrite of the first substituted Fredholm--Volterra Galerkin
equation. -/
theorem isInfGalerkin_fst_rewrite {T : ℝ} (hT : 0 < T) {k₁₁ k₁₂ : ℝ → ℝ → ℝ}
    {f₁ : ℝ → ℝ} (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    {n : ℕ} (cx cy : Fin n → ℝ) (j : Fin n) :
    ((∫ t in (0 : ℝ)..T,
        (shiftedLegendreExpansion T cx t -
          ∫ s in (0 : ℝ)..T,
            (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
             infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) *
          shiftedLegendreFun T j t) =
        ∫ t in (0 : ℝ)..T, infRHS1 f₁ t * shiftedLegendreFun T j t) ↔
      cx j =
        (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
        (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
        (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) := by
  have hx_int : IntervalIntegrable
      (fun t ↦ shiftedLegendreExpansion T cx t * shiftedLegendreFun T j t) volume 0 T :=
    ((continuousOn_shiftedLegendreExpansion T cx).mul
      (continuous_shiftedLegendreFun T j).continuousOn).mono
      (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
  have hv_int := intervalIntegrable_volterraSum_mul_basis hT hk₁₁ hk₁₂ cx cy j.1
  have hcongr :
      (∫ t in (0 : ℝ)..T,
        (shiftedLegendreExpansion T cx t -
          ∫ s in (0 : ℝ)..T,
            (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
             infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) *
          shiftedLegendreFun T j t) =
      cx j -
        (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) -
        (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
          (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) := by
    have hsplit :
        (∫ t in (0 : ℝ)..T,
          (shiftedLegendreExpansion T cx t -
            ∫ s in (0 : ℝ)..T,
              (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
               infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) *
            shiftedLegendreFun T j t) =
        ∫ t in (0 : ℝ)..T,
          (shiftedLegendreExpansion T cx t * shiftedLegendreFun T j t -
            (∫ s in (0 : ℝ)..t, (k₁₁ t s * shiftedLegendreExpansion T cx s +
              k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [intervalIntegral_zero_to_T_infKernel1 hk₁₁ hk₁₂
        (continuousOn_shiftedLegendreExpansion T cx)
        (continuousOn_shiftedLegendreExpansion T cy) (uIcc_of_le hT.le ▸ ht), sub_mul]
    rw [hsplit, intervalIntegral.integral_sub hx_int hv_int,
      intervalIntegral_expansion_mul_basis hT cx j,
      intervalIntegral_double_sum_mul_basis hT hk₁₁ hk₁₂ cx cy j]
    ring
  rw [hcongr]
  simp only [infRHS1_apply]
  constructor <;> intro h <;> linarith

/-- **Sharp positive equivalence theorem:** when the diagonal ratio $k^{21}(t, t) / k^{22}(t, t)$
is constant on $[0, T]$, the finite-rank Galerkin projection commutes with multiplication by that
ratio, so `IsRepairedIndirectGalerkinCoeffSolution` and `IsInfGalerkinCoeffSolution` have
identical solution sets at every truncation level `n`. -/
theorem isRepairedIndirect_iff_isInfGalerkin_of_const_ratio {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (hconst : ∃ α : ℝ, ∀ t ∈ Icc 0 T, k₂₁ t t / k₂₂ t t = α)
    {n : ℕ} (cx cy : Fin n → ℝ) :
    IsRepairedIndirectGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy ↔
      IsInfGalerkinCoeffSolution T k₁₁ k₁₂ k₂₁ k₂₂ f₁ f₂ cx cy := by
  obtain ⟨α, hα⟩ := hconst
  have hdf₂ := hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hd22 := continuousOn_diag hk₂₂.continuousOn
  have hk_p1 := continuousOn_invDiag_mul_partialT hT hk₂₁ hk₂₂ hk₂₂_ne
  have hk_p2 := continuousOn_invDiag_mul_partialT hT hk₂₂ hk₂₂ hk₂₂_ne
  have hfst_iff :
      (∀ j : Fin n,
        cx j =
          (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t)) ↔
      (∀ j : Fin n,
        (∫ t in (0 : ℝ)..T,
          (shiftedLegendreExpansion T cx t -
            ∫ s in (0 : ℝ)..T,
              (infKernel11 k₁₁ t s * shiftedLegendreExpansion T cx s +
               infKernel12 k₁₂ t s * shiftedLegendreExpansion T cy s)) *
            shiftedLegendreFun T j t) =
          ∫ t in (0 : ℝ)..T, infRHS1 f₁ t * shiftedLegendreFun T j t) :=
    forall_congr' fun j ↦ (isInfGalerkin_fst_rewrite hT hk₁₁ hk₁₂ cx cy j).symm
  have hdiag_const : ∀ j : Fin n,
      (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
        (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) =
      α * cx j := fun j ↦ by
    have hterm : ∀ i : Fin n,
        (∫ t in (0 : ℝ)..T,
          (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) =
        α * (if i.1 = j.1 then (1 : ℝ) else 0) := fun i ↦ by
      have hcongr : (∫ t in (0 : ℝ)..T,
          (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) =
          ∫ t in (0 : ℝ)..T, α * (shiftedLegendreFun T i t * shiftedLegendreFun T j t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [hα t (uIcc_of_le hT.le ▸ ht)]; ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral_shiftedLegendreFun_mul hT i.1 j.1]
    simp_rw [hterm]
    have hsum : (∑ i : Fin n, cx i * (α * if i.1 = j.1 then 1 else 0)) =
        ∑ i : Fin n, if i = j then α * cx i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · simp [hij, Fin.val_injective.ne hij]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hinf2_rewrite : ∀ j : Fin n,
      (∫ t in (0 : ℝ)..T,
        (shiftedLegendreExpansion T cy t -
          ∫ s in (0 : ℝ)..T,
            (infKernel21 T k₁₁ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cx s +
             infKernel22 T k₁₂ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cy s)) *
          shiftedLegendreFun T j t) -
        (∫ t in (0 : ℝ)..T, infRHS2 T k₂₁ k₂₂ f₁ f₂ t * shiftedLegendreFun T j t) =
      (cy j -
        (-(∫ t in (0 : ℝ)..T,
            (derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t) -
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (k₂₁ t t / k₂₂ t t) * shiftedLegendreFun T i t * shiftedLegendreFun T j t) -
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t))) -
        α * (cx j -
          ((∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
          (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
            (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) *
              shiftedLegendreFun T j t))) := fun j ↦ by
    have hV1 := continuousOn_volterraSum hk₁₁ hk₁₂
      (continuousOn_shiftedLegendreExpansion T cx)
      (continuousOn_shiftedLegendreExpansion T cy)
    have hV2 := continuousOn_volterraSum hk_p1 hk_p2
      (continuousOn_shiftedLegendreExpansion T cx)
      (continuousOn_shiftedLegendreExpansion T cy)
    have hy_int : IntervalIntegrable
        (fun t ↦ shiftedLegendreExpansion T cy t * shiftedLegendreFun T j t) volume 0 T :=
      ((continuousOn_shiftedLegendreExpansion T cy).mul
        (continuous_shiftedLegendreFun T j).continuousOn).mono
        (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
    have hV1_int : IntervalIntegrable
        (fun t ↦ (α * ∫ s in (0 : ℝ)..t,
          (k₁₁ t s * shiftedLegendreExpansion T cx s +
           k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t)
        volume 0 T :=
      ((hV1.const_mul α).mul
        (continuous_shiftedLegendreFun T j).continuousOn).mono
        (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
    have hV2_int : IntervalIntegrable
        (fun t ↦ (∫ s in (0 : ℝ)..t,
          (((1 / k₂₂ t t) * partialT T k₂₁ t s) * shiftedLegendreExpansion T cx s +
           ((1 / k₂₂ t t) * partialT T k₂₂ t s) * shiftedLegendreExpansion T cy s)) *
          shiftedLegendreFun T j t) volume 0 T := by
      have hV2_raw := (hV2.mul (continuous_shiftedLegendreFun T j).continuousOn).mono
        (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
      simpa only [Pi.mul_def, mul_assoc] using hV2_raw
    have hdf_int : IntervalIntegrable
        (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t)
        volume 0 T :=
      (((hdf₂.div hd22 hk₂₂_ne).neg).mul
        (continuous_shiftedLegendreFun T j).continuousOn).mono
        (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
    have hf1_int : IntervalIntegrable
        (fun t ↦ α * f₁ t * shiftedLegendreFun T j t) volume 0 T := by
      have hf1_raw := ((hf₁.const_mul α).mul
        (continuous_shiftedLegendreFun T j).continuousOn).mono
        (by rw [uIcc_of_le hT.le]) |>.intervalIntegrable (μ := volume)
      simpa only [Pi.mul_def, mul_assoc] using hf1_raw
    have hL_congr :
        (∫ t in (0 : ℝ)..T,
          (shiftedLegendreExpansion T cy t -
            ∫ s in (0 : ℝ)..T,
              (infKernel21 T k₁₁ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cx s +
               infKernel22 T k₁₂ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cy s)) *
            shiftedLegendreFun T j t) =
        cy j +
          α * ((∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
              (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
            (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
              (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) *
                shiftedLegendreFun T j t)) +
          ((∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
              (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreFun T i s) *
                shiftedLegendreFun T j t) +
            (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
              (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreFun T i s) *
                shiftedLegendreFun T j t)) := by
      have hpt :
          (∫ t in (0 : ℝ)..T,
            (shiftedLegendreExpansion T cy t -
              ∫ s in (0 : ℝ)..T,
                (infKernel21 T k₁₁ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cx s +
                 infKernel22 T k₁₂ k₂₁ k₂₂ t s * shiftedLegendreExpansion T cy s)) *
              shiftedLegendreFun T j t) =
          ∫ t in (0 : ℝ)..T,
            ((shiftedLegendreExpansion T cy t * shiftedLegendreFun T j t +
              (α * ∫ s in (0 : ℝ)..t, (k₁₁ t s * shiftedLegendreExpansion T cx s +
                k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) +
              (∫ s in (0 : ℝ)..t,
                (((1 / k₂₂ t t) * partialT T k₂₁ t s) * shiftedLegendreExpansion T cx s +
                 ((1 / k₂₂ t t) * partialT T k₂₂ t s) * shiftedLegendreExpansion T cy s)) *
                shiftedLegendreFun T j t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have htIcc := uIcc_of_le hT.le ▸ ht
        rw [intervalIntegral_zero_to_T_infKernel2 hT hk₁₁ hk₁₂ hk₂₁ hk₂₂
          (continuousOn_shiftedLegendreExpansion T cx)
          (continuousOn_shiftedLegendreExpansion T cy) htIcc, hα t htIcc]
        simp_rw [mul_assoc]
        ring
      have hV1_pulled :
          (∫ t in (0 : ℝ)..T, (α * ∫ s in (0 : ℝ)..t,
            (k₁₁ t s * shiftedLegendreExpansion T cx s +
             k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) =
          α * ((∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
              (∫ s in (0 : ℝ)..t, k₁₁ t s * shiftedLegendreFun T i s) * shiftedLegendreFun T j t) +
            (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
              (∫ s in (0 : ℝ)..t, k₁₂ t s * shiftedLegendreFun T i s) *
                shiftedLegendreFun T j t)) := by
        have hmul_eq : (fun t ↦ (α * ∫ s in (0 : ℝ)..t,
            (k₁₁ t s * shiftedLegendreExpansion T cx s +
             k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) =
            fun t ↦ α * ((∫ s in (0 : ℝ)..t,
              (k₁₁ t s * shiftedLegendreExpansion T cx s +
               k₁₂ t s * shiftedLegendreExpansion T cy s)) * shiftedLegendreFun T j t) := by
          ext t; ring
        rw [hmul_eq, intervalIntegral.integral_const_mul,
          intervalIntegral_double_sum_mul_basis hT hk₁₁ hk₁₂ cx cy j]
      have hV2_pulled :
          (∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t,
            (((1 / k₂₂ t t) * partialT T k₂₁ t s) * shiftedLegendreExpansion T cx s +
             ((1 / k₂₂ t t) * partialT T k₂₂ t s) * shiftedLegendreExpansion T cy s)) *
            shiftedLegendreFun T j t) =
          (∑ i : Fin n, cx i * ∫ t in (0 : ℝ)..T,
              (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₁ t s * shiftedLegendreFun T i s) *
                shiftedLegendreFun T j t) +
            (∑ i : Fin n, cy i * ∫ t in (0 : ℝ)..T,
              (∫ s in (0 : ℝ)..t, (1 / k₂₂ t t) * partialT T k₂₂ t s * shiftedLegendreFun T i s) *
                shiftedLegendreFun T j t) := by
        rw [intervalIntegral_double_sum_mul_basis hT hk_p1 hk_p2 cx cy j]
      rw [hpt, intervalIntegral.integral_add (hy_int.add hV1_int) hV2_int,
        intervalIntegral.integral_add hy_int hV1_int,
        intervalIntegral_expansion_mul_basis hT cy j, hV1_pulled, hV2_pulled]
    have hR_congr :
        (∫ t in (0 : ℝ)..T, infRHS2 T k₂₁ k₂₂ f₁ f₂ t * shiftedLegendreFun T j t) =
        -(∫ t in (0 : ℝ)..T,
            (derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) -
          α * (∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t) := by
      have hpt : (∫ t in (0 : ℝ)..T, infRHS2 T k₂₁ k₂₂ f₁ f₂ t * shiftedLegendreFun T j t) =
          ∫ t in (0 : ℝ)..T,
            (-(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t -
              α * f₁ t * shiftedLegendreFun T j t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        have htIcc := uIcc_of_le hT.le ▸ ht
        simp only [infRHS2_apply, hα t htIcc]
        ring
      have hf1_pull : (∫ t in (0 : ℝ)..T, α * f₁ t * shiftedLegendreFun T j t) =
          α * ∫ t in (0 : ℝ)..T, f₁ t * shiftedLegendreFun T j t := by
        have hmul : (fun t ↦ α * f₁ t * shiftedLegendreFun T j t) =
            fun t ↦ α * (f₁ t * shiftedLegendreFun T j t) := by ext t; ring
        rw [hmul, intervalIntegral.integral_const_mul]
      have hneg_pull : (∫ t in (0 : ℝ)..T,
          -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) =
          -(∫ t in (0 : ℝ)..T,
            (derivWithin f₂ (Icc 0 T) t / k₂₂ t t) * shiftedLegendreFun T j t) := by
        simp_rw [neg_mul, intervalIntegral.integral_neg]
      rw [hpt, intervalIntegral.integral_sub hdf_int hf1_int, hneg_pull, hf1_pull]
    rw [hL_congr, hR_congr, hdiag_const j]
    simp_rw [mul_assoc]
    ring
  rw [isRepairedIndirectGalerkinCoeffSolution_iff, isInfGalerkinCoeffSolution_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hfst_iff.mp h1, fun j ↦ ?_⟩
    have hdiff := hinf2_rewrite j
    rw [sub_eq_zero.mpr (h2 j), sub_eq_zero.mpr (h1 j), mul_zero, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  · rintro ⟨h1, h2⟩
    have h1' := hfst_iff.mpr h1
    refine ⟨h1', fun j ↦ ?_⟩
    have hdiff := hinf2_rewrite j
    rw [sub_eq_zero.mpr (h2 j), sub_eq_zero.mpr (h1' j), mul_zero, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff.symm

end GalerkinSystems

end Papers.arxiv_1212_3802
