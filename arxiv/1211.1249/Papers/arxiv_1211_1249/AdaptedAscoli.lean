module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuemei Chen, Yingying Qi, Chunyan Yang,
   "New Existence Theorems about the Solutions of Some Stochastic Integral Equations",
   arXiv:1211.1249, https://arxiv.org/abs/1211.1249. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Papers.arxiv_1211_1249.StochasticEmbeddings

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Arzelà–Ascoli and Non-Compactness Witnesses in Adapted `L²` Spaces

This module formalizes Lemma 2.2 of Xuemei Chen, Yingying Qi, and Chunyan Yang, *New Existence
Theorems about the Solutions of Some Stochastic Integral Equations* (`arXiv:1211.1249`), together
with explicit counterexamples to the unamended statements in Section 2 and Section 3:
1. `arzelaAscoli_adapted_repaired`: relative compactness in `L2ContinuousAdapted ℱ P a b` under
   equicontinuity and pointwise relative compactness in `Lp ℝ 2 P`.
2. `arzelaAscoli_adapted_counterexample`: bounded and equicontinuous (both in `L²(P)` norm and
   pointwise everywhere) orthonormal-sine sequence on `[0, 1]` failing relative compactness in
   both `L2ContinuousAdapted` and `L2Adapted`.
3. `sdeBall_noncompact_counterexample`: non-compactness of `[a, b] × closedBall 0 r` inside
   `ℝ≥0 × Lp ℝ 2 P` whenever `a ≤ b`, `0 < r`, and `P = volume.restrict (Set.Icc 0 1)`.

## Main declarations

* `Papers.arxiv_1211_1249.arzelaAscoli_adapted_repaired`
* `Papers.arxiv_1211_1249.arzelaAscoli_adapted_counterexample`
* `Papers.arxiv_1211_1249.sdeBall_noncompact_counterexample`

## Source correspondence

* `main.tex`: Lemma 2.2 and Section 3 (`Step 2`).

## Formalization Notes

* Lemma 2.2 omits the pointwise relative compactness hypothesis on `{X t | X ∈ M}` in `L²(P)`.
* Section 3 (`Step 2(a)`) treats `Q = [a, b] × closedBall 0 r` in `L²(P)` as compact, which fails
  whenever `L²(P)` is infinite-dimensional and `r > 0`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1211_1249

section ArzelaAscoli

/-- **Repaired Arzelà–Ascoli theorem in `L2ContinuousAdapted`**: if `M` is equicontinuous and
for every `t : Set.Icc a b` the evaluation image `{X t | X ∈ M}` has compact closure in
`Lp ℝ 2 P`, then `closure M` is compact. -/
theorem arzelaAscoli_adapted_repaired {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {a b : ℝ≥0}
    (M : Set (L2ContinuousAdapted ℱ P a b))
    (hequi : Equicontinuous (fun X : M ↦ ⇑(X.1 : C(Set.Icc a b, Lp ℝ 2 P))))
    (hpt : ∀ t : Set.Icc a b, IsCompact (closure
      ((fun X : L2ContinuousAdapted ℱ P a b ↦ (X : C(Set.Icc a b, Lp ℝ 2 P)) t) '' M))) :
    IsCompact (closure M) := by
  let ι : L2ContinuousAdapted ℱ P a b → C(Set.Icc a b, Lp ℝ 2 P) := Subtype.val
  have hclosed_emb : Topology.IsClosedEmbedding ι :=
    (isClosed_L2ContinuousAdaptedSubmodule ℱ P a b).isClosedEmbedding_subtypeVal
  have hcomp_range : IsCompact (closure (Set.range (fun X : M ↦ ι X.1))) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi
      fun t ↦ ⟨_, hpt t, fun X ↦ subset_closure ⟨X.1, X.2, rfl⟩⟩
  have hpre : closure M ⊆ ι ⁻¹' closure (Set.range (fun X : M ↦ ι X.1)) :=
    closure_minimal (fun X hX ↦ subset_closure ⟨⟨X, hX⟩, rfl⟩)
      (isClosed_closure.preimage hclosed_emb.continuous)
  exact hclosed_emb.isEmbedding.isCompact_iff.mpr (hcomp_range.of_isClosed_subset
    (hclosed_emb.isClosedMap _ isClosed_closure) (Set.image_subset_iff.mpr hpre))

private lemma not_isCompact_closure_range_of_separated {E : Type*} [MetricSpace E]
    (f : ℕ → E) {r : ℝ} (hr : 0 < r) (hsep : ∀ m n, m ≠ n → r ≤ dist (f m) (f n)) :
    ¬ IsCompact (closure (Set.range f)) := by
  intro hc; obtain ⟨g, -, φ, hφ, hlim⟩ := hc.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq r hr
  exact absurd ((hsep (φ N) (φ (N + 1)) (hφ N.lt_succ_self).ne).trans_lt
    (hN N le_rfl (N + 1) N.le_succ)) (lt_irrefl _)

private noncomputable def counterexampleMode (n : ℕ) (ω : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * ω)

private lemma integral_counterexampleMode_mul (m n : ℕ) :
    ∫ ω, counterexampleMode m ω * counterexampleMode n ω
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = if m = n then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have heq : (fun ω : ℝ ↦ counterexampleMode m ω * counterexampleMode n ω) =
      fun ω : ℝ ↦ 2 * (Real.sin (((m : ℝ) + 1) * (Real.pi * ω)) *
        Real.sin (((n : ℝ) + 1) * (Real.pi * ω))) := by
    ext ω; dsimp [counterexampleMode]
    rw [show (Real.sqrt 2 * Real.sin (((m : ℝ) + 1) * Real.pi * ω)) *
        (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * ω)) =
        (Real.sqrt 2 * Real.sqrt 2) * (Real.sin (((m : ℝ) + 1) * (Real.pi * ω)) *
          Real.sin (((n : ℝ) + 1) * (Real.pi * ω))) by ring_nf, Real.mul_self_sqrt (by norm_num)]
  rw [heq, intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun θ : ℝ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)) Real.pi_ne_zero
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  rw [hsub, ← mul_assoc, ← div_eq_mul_inv]
  exact TauCeti.two_div_pi_mul_integral_sin_succ_mul_sin_succ m n

private lemma integral_counterexampleMode_sub_sq
    {P : Measure ℝ} (hP : P = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hmem : ∀ n, MemLp (counterexampleMode n) 2 P) {m n : ℕ} (hmn : m ≠ n) :
    (∫ ω, (counterexampleMode m ω - counterexampleMode n ω) ^ 2 ∂P) = 2 := by
  subst hP
  have heq : (fun ω ↦ (counterexampleMode m ω - counterexampleMode n ω) ^ 2) =
      fun ω ↦ (counterexampleMode m ω * counterexampleMode m ω -
        2 * (counterexampleMode m ω * counterexampleMode n ω)) +
        counterexampleMode n ω * counterexampleMode n ω := by ext ω; ring
  have himm := (hmem m).integrable_mul (hmem m)
  have himn := (hmem m).integrable_mul (hmem n)
  have hinn := (hmem n).integrable_mul (hmem n)
  have hmm : (∫ ω, counterexampleMode m ω * counterexampleMode m ω
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = 1 := by
    simpa using integral_counterexampleMode_mul m m
  have hmn0 : (∫ ω, counterexampleMode m ω * counterexampleMode n ω
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = 0 := by
    simpa [hmn] using integral_counterexampleMode_mul m n
  have hnn : (∫ ω, counterexampleMode n ω * counterexampleMode n ω
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = 1 := by
    simpa using integral_counterexampleMode_mul n n
  rw [heq, integral_add (f := fun ω ↦ counterexampleMode m ω * counterexampleMode m ω -
      2 * (counterexampleMode m ω * counterexampleMode n ω))
      (g := fun ω ↦ counterexampleMode n ω * counterexampleMode n ω)
      (himm.sub (himn.const_mul 2)) hinn,
    integral_sub (f := fun ω ↦ counterexampleMode m ω * counterexampleMode m ω)
      (g := fun ω ↦ 2 * (counterexampleMode m ω * counterexampleMode n ω))
      himm (himn.const_mul 2), integral_const_mul, hmm, hmn0, hnn]
  linarith

private lemma memLp_counterexampleMode_prod {P : Measure ℝ}
    (hP : P = volume.restrict (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    MemLp (Function.uncurry fun (t : ℝ≥0) (ω : ℝ) ↦ (t : ℝ) * counterexampleMode n ω) 2
      (prodIntervalMeasure P 0 1) := by
  subst hP
  have hcont : Continuous (fun p : ℝ≥0 × ℝ ↦ (p.1 : ℝ) * counterexampleMode n p.2) := by
    change Continuous (fun p : ℝ≥0 × ℝ ↦
      (p.1 : ℝ) * (Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * p.2)))
    fun_prop
  have hle : ∀ p : ℝ≥0 × ℝ, p ∈ Set.Ioc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
      ‖Function.uncurry (fun (t : ℝ≥0) (ω : ℝ) ↦ (t : ℝ) * counterexampleMode n ω) p‖ ≤
        Real.sqrt 2 := by
    rintro ⟨t, ω⟩ ⟨ht, _⟩
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_of_nonneg t.coe_nonneg]
    have habs : |counterexampleMode n ω| ≤ Real.sqrt 2 := by
      dsimp [counterexampleMode]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)
    exact (mul_le_mul (NNReal.coe_le_coe.mpr ht.2) habs (abs_nonneg _)
      (zero_le_one : (0 : ℝ) ≤ 1)).trans_eq (by simp)
  have hae_mem : ∀ᵐ p ∂(prodIntervalMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) 0 1),
      p ∈ Set.Ioc (0 : ℝ≥0) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [prodIntervalMeasure_def]
    simp_rw [Set.mem_prod]
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Icc),
      timeIntervalMeasure_def, ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [ae_restrict_iff' measurableSet_Icc]; exact Eventually.of_forall fun ω hω ↦ ⟨ht, hω⟩
  exact MemLp.of_bound hcont.aestronglyMeasurable (Real.sqrt 2) (hae_mem.mono hle)

/-- **Counterexample to unguarded Arzelà–Ascoli in adapted `L²` spaces**: on `[0, 1]` with
Lebesgue probability measure `P = volume.restrict (Set.Icc 0 1)` on `ℝ` and the constant
filtration, the adapted continuous processes
`X n t ω = (t : ℝ) * (Real.sqrt 2 * Real.sin ((n + 1 : ℝ) * Real.pi * ω))`
are uniformly bounded by `1` (in both `L2ContinuousAdapted` and `L2Adapted`) and equicontinuous
(both in `L²(P)` norm and pointwise on `[0, 1] × ℝ`), yet pairwise separated by `Real.sqrt 2 ≥ 1`
in `L2ContinuousAdapted` and `Real.sqrt (2 / 3)` in `L2Adapted`, so their range is not
relatively compact in either space. -/
theorem arzelaAscoli_adapted_counterexample :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      (X : ℕ → L2ContinuousAdapted ℱ P 0 1),
      (∀ n, ‖X n‖ ≤ 1) ∧ (∀ n, ‖toL2Adapted (X n)‖ ≤ 1) ∧
      Equicontinuous (fun n ↦ ⇑(X n : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))) ∧
      (∀ m n, m ≠ n → ‖(X m : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P)) -
        (X n : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))‖ = Real.sqrt 2) ∧
      (∀ m n, m ≠ n → ‖toL2Adapted (X m) - toL2Adapted (X n)‖ = Real.sqrt (2 / 3)) ∧
      (∀ m n, m ≠ n → 1 ≤ ‖X m - X n‖) ∧
      ¬ IsCompact (closure (Set.range X)) ∧
      ¬ IsCompact (closure (Set.range (fun n ↦ toL2Adapted (X n)))) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    Filtration.const ℝ≥0 inferInstance le_rfl
  let φ := counterexampleMode
  have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦ by
    change Continuous (fun ω ↦ Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * ω)); fun_prop
  have hφ_mem : ∀ n, MemLp (φ n) 2 P := fun n ↦
    MemLp.of_bound (hφ_cont n).aestronglyMeasurable (Real.sqrt 2) (Eventually.of_forall fun ω ↦ by
      dsimp [φ, counterexampleMode]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _))
  let e : ℕ → Lp ℝ 2 P := fun n ↦ (hφ_mem n).toLp (φ n)
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    have hsq : ‖e n‖ ^ 2 = 1 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (e n),
        show (∫ ω, ‖e n ω‖ ^ 2 ∂P) = ∫ ω, φ n ω * φ n ω ∂P from by
          refine integral_congr_ae ?_; filter_upwards [(hφ_mem n).coeFn_toLp] with ω hω
          rw [hω, Real.norm_eq_abs, sq_abs, sq]]
      simpa [φ] using integral_counterexampleMode_mul n n
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have he_diff_norm : ∀ m n, m ≠ n → ‖e m - e n‖ = Real.sqrt 2 := fun m n hmn ↦ by
    have hsq : ‖e m - e n‖ ^ 2 = 2 := by
      rw [← norm_lp_sub_sq_eq (hφ_mem m).coeFn_toLp.symm (hφ_mem n).coeFn_toLp.symm]
      exact integral_counterexampleMode_sub_sq rfl hφ_mem hmn
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  let X : ℕ → L2ContinuousAdapted ℱ P 0 1 := fun n ↦
    ⟨⟨fun t : Set.Icc (0 : ℝ≥0) 1 ↦ (t.1 : ℝ) • e n, by fun_prop⟩, fun t ↦
      ⟨fun ω ↦ (t.1 : ℝ) * φ n ω, ((hφ_cont n).const_mul (t.1 : ℝ)).stronglyMeasurable, by
        filter_upwards [(hφ_mem n).coeFn_toLp, Lp.coeFn_smul (t.1 : ℝ) (e n)] with ω h1 hsmul
        change (↑((t.1 : ℝ) • e n) : ℝ → ℝ) ω = (t.1 : ℝ) * φ n ω
        rw [hsmul, Pi.smul_apply, smul_eq_mul, h1]⟩⟩
  have hX_norm : ∀ n, ‖X n‖ ≤ 1 := fun n ↦
    L2ContinuousAdapted.norm_le_of_forall zero_le_one fun t ↦ by
    change ‖(t.1 : ℝ) • e n‖ ≤ 1
    rw [norm_smul, he_norm n, mul_one, Real.norm_of_nonneg t.1.coe_nonneg]; exact t.2.2
  have hX_equi : Equicontinuous (fun n ↦ ⇑(X n : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))) :=
    Metric.equicontinuous_of_continuity_modulus id tendsto_id _ fun s t n ↦ by
      have hlip : LipschitzWith 1 (X n : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P)) :=
        LipschitzWith.of_dist_le_mul fun u v ↦ by
          change dist ((u.1 : ℝ) • e n) ((v.1 : ℝ) • e n) ≤ 1 * dist u v
          rw [dist_eq_norm, ← sub_smul, norm_smul, he_norm n, mul_one, one_mul,
            Subtype.dist_eq, NNReal.dist_eq, Real.norm_eq_abs]
      simpa using hlip.dist_le_mul s t
  have hX_dist : ∀ m n, m ≠ n → ‖(X m : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P)) -
      (X n : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))‖ = Real.sqrt 2 := fun m n hmn ↦ le_antisymm
    (by rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg 2)]; intro t
        change ‖(t.1 : ℝ) • e m - (t.1 : ℝ) • e n‖ ≤ Real.sqrt 2
        rw [← smul_sub, norm_smul, he_diff_norm m n hmn, Real.norm_of_nonneg t.1.coe_nonneg]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg 2) t.2.2)
    (by let t₁ : Set.Icc (0 : ℝ≥0) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
        have hle := ContinuousMap.norm_coe_le_norm
          ((X m : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P)) -
            (X n : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))) t₁
        rwa [show ((X m : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P)) -
            (X n : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))) t₁ = e m - e n by simp [X, t₁],
          he_diff_norm m n hmn] at hle)
  have hproc_pred : ∀ n, IsStronglyPredictable ℱ (fun (t : ℝ≥0) (ω : ℝ) ↦ (t : ℝ) * φ n ω) :=
    fun n ↦ StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ ((hφ_cont n).const_mul (t : ℝ)).stronglyMeasurable) fun ω ↦ by fun_prop
  have hproc_mem : ∀ n, MemLp (Function.uncurry fun (t : ℝ≥0) (ω : ℝ) ↦ (t : ℝ) * φ n ω) 2
      (prodIntervalMeasure P 0 1) := fun n ↦ memLp_counterexampleMode_prod rfl n
  have htoL2 : ∀ n, toL2Adapted (X n) = L2Adapted.mkOfPredictable
      (fun t ω ↦ (t : ℝ) * φ n ω) (hproc_pred n) (hproc_mem n) := fun n ↦ by
    refine toL2Adapted_eq_mkOfPredictable (X n) (hproc_pred n) (hproc_mem n) fun t ↦ ?_
    filter_upwards [(hφ_mem n).coeFn_toLp, Lp.coeFn_smul (t.1 : ℝ) (e n)] with ω h1 hsmul
    have hxt : (X n t : Lp ℝ 2 P) = (t.1 : ℝ) • e n := rfl
    rw [hxt, hsmul, Pi.smul_apply, smul_eq_mul, h1]
  have htime_sq : (∫ t, (t : ℝ) ^ 2 ∂(timeIntervalMeasure 0 1)) = 1 / 3 := by
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeIntervalMeasure 0 1) =
        volume.restrict (Set.Ioc (0 : ℝ) 1) := by
      rw [timeIntervalMeasure_def, ← NNReal.comap_volume_restrict_Ioc 1,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap]
      exact Measure.restrict_eq_self_of_ae_mem (by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun x hx ↦ ⟨⟨x, hx.1.le⟩, rfl⟩)
    have hchange : (∫ t, (t : ℝ) ^ 2 ∂(timeIntervalMeasure 0 1)) =
        ∫ x : ℝ, x ^ 2 ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← hmap, integral_map NNReal.continuous_coe.aemeasurable
        (continuous_pow 2).aestronglyMeasurable]
    rw [hchange, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; norm_num
  have hL2_norm : ∀ n, ‖toL2Adapted (X n)‖ ≤ 1 := fun n ↦ by
    have hsq : ‖toL2Adapted (X n)‖ ^ 2 = 1 / 3 := by
      rw [htoL2 n, L2Adapted.norm_mkOfPredictable_sq, prodIntervalMeasure_def,
        show (fun p : ℝ≥0 × ℝ ↦ ((p.1 : ℝ) * φ n p.2) ^ 2) =
          fun p : ℝ≥0 × ℝ ↦ (p.1 : ℝ) ^ 2 * (φ n p.2 * φ n p.2) by ext p; ring,
        integral_prod_mul (fun t : ℝ≥0 ↦ (t : ℝ) ^ 2) (fun ω : ℝ ↦ φ n ω * φ n ω), htime_sq,
        show (∫ ω, φ n ω * φ n ω ∂P) = 1 by simpa [φ] using integral_counterexampleMode_mul n n,
        mul_one]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    exact (Real.sqrt_le_sqrt (by norm_num)).trans_eq Real.sqrt_one
  have hL2_dist : ∀ m n, m ≠ n →
      ‖toL2Adapted (X m) - toL2Adapted (X n)‖ = Real.sqrt (2 / 3) := by
    intro m n hmn; have hsq : ‖toL2Adapted (X m) - toL2Adapted (X n)‖ ^ 2 = 2 / 3 := by
      have hpred_sub : IsStronglyPredictable ℱ
          (fun (t : ℝ≥0) (ω : ℝ) ↦ (t : ℝ) * φ m ω - (t : ℝ) * φ n ω) := by
        let _ : MeasurableSpace (ℝ≥0 × ℝ) := ℱ.predictable
        exact (hproc_pred m).sub (hproc_pred n)
      have hmem_sub : MemLp (Function.uncurry
          fun (t : ℝ≥0) (ω : ℝ) ↦ (t : ℝ) * φ m ω - (t : ℝ) * φ n ω) 2
          (prodIntervalMeasure P 0 1) := (hproc_mem m).sub (hproc_mem n)
      have hsub : toL2Adapted (X m) - toL2Adapted (X n) = L2Adapted.mkOfPredictable
          (fun (t : ℝ≥0) (ω : ℝ) ↦ (t : ℝ) * φ m ω - (t : ℝ) * φ n ω)
          hpred_sub hmem_sub := by
        rw [htoL2 m, htoL2 n]; exact Subtype.ext (Lp.ext ((Lp.coeFn_sub _ _).trans
          (((hproc_mem m).coeFn_toLp.sub (hproc_mem n).coeFn_toLp).trans
            hmem_sub.coeFn_toLp.symm)))
      rw [hsub, L2Adapted.norm_mkOfPredictable_sq, prodIntervalMeasure_def,
        show (fun p : ℝ≥0 × ℝ ↦ ((p.1 : ℝ) * φ m p.2 - (p.1 : ℝ) * φ n p.2) ^ 2) =
          fun p : ℝ≥0 × ℝ ↦ (p.1 : ℝ) ^ 2 * (φ m p.2 - φ n p.2) ^ 2 by ext p; ring,
        integral_prod_mul (fun t : ℝ≥0 ↦ (t : ℝ) ^ 2) (fun ω : ℝ ↦ (φ m ω - φ n ω) ^ 2),
        htime_sq, integral_counterexampleMode_sub_sq rfl hφ_mem hmn]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hX_sep : ∀ m n, m ≠ n → 1 ≤ ‖X m - X n‖ := fun m n hmn ↦ by
    have hcoe : ‖X m - X n‖ = ‖(X m : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P)) -
        (X n : C(Set.Icc (0 : ℝ≥0) 1, Lp ℝ 2 P))‖ := rfl
    rw [hcoe, hX_dist m n hmn, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  exact ⟨P, hP, ℱ, X, hX_norm, hL2_norm, hX_equi, hX_dist, hL2_dist, hX_sep,
    not_isCompact_closure_range_of_separated X zero_lt_one fun m n hmn ↦ by
      simpa [dist_eq_norm] using hX_sep m n hmn,
    not_isCompact_closure_range_of_separated (fun n ↦ toL2Adapted (X n))
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2 / 3))
      fun m n hmn ↦ by rw [dist_eq_norm, hL2_dist m n hmn]⟩

/-- **Non-compactness of `[a, b] × closedBall 0 r` in `ℝ≥0 × L²(P)`**: for any `a ≤ b` and
`r > 0`, the closed ball of radius `r` in `L²(volume.restrict [0, 1])` is not compact. -/
theorem sdeBall_noncompact_counterexample {a b r : ℝ≥0} (hab : a ≤ b) (hr : 0 < r) :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P),
      ¬ IsCompact (Set.Icc a b ×ˢ Metric.closedBall (0 : Lp ℝ 2 P) (r : ℝ)) := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := ⟨by simp [P]⟩
  refine ⟨P, hP, fun hcomp ↦ ?_⟩
  let φ := counterexampleMode
  have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦ by
    change Continuous (fun ω ↦ Real.sqrt 2 * Real.sin (((n : ℝ) + 1) * Real.pi * ω)); fun_prop
  have hφ_mem : ∀ n, MemLp (φ n) 2 P := fun n ↦
    MemLp.of_bound (hφ_cont n).aestronglyMeasurable (Real.sqrt 2) (Eventually.of_forall fun ω ↦ by
      dsimp [φ, counterexampleMode]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _))
  let e : ℕ → Lp ℝ 2 P := fun n ↦ (hφ_mem n).toLp (φ n)
  have he_norm : ∀ n, ‖e n‖ = 1 := fun n ↦ by
    have hsq : ‖e n‖ ^ 2 = 1 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (e n),
        show (∫ ω, ‖e n ω‖ ^ 2 ∂P) = ∫ ω, φ n ω * φ n ω ∂P from by
          refine integral_congr_ae ?_; filter_upwards [(hφ_mem n).coeFn_toLp] with ω hω
          rw [hω, Real.norm_eq_abs, sq_abs, sq]]
      simpa [φ] using integral_counterexampleMode_mul n n
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have he_diff_norm : ∀ m n, m ≠ n → ‖e m - e n‖ = Real.sqrt 2 := fun m n hmn ↦ by
    have hsq : ‖e m - e n‖ ^ 2 = 2 := by
      rw [← norm_lp_sub_sq_eq (hφ_mem m).coeFn_toLp.symm (hφ_mem n).coeFn_toLp.symm]
      exact integral_counterexampleMode_sub_sq rfl hφ_mem hmn
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  let seq : ℕ → ℝ≥0 × Lp ℝ 2 P := fun n ↦ (a, (r : ℝ) • e n)
  have hmem : ∀ n, seq n ∈ Set.Icc a b ×ˢ Metric.closedBall (0 : Lp ℝ 2 P) (r : ℝ) := fun n ↦ by
    refine ⟨⟨le_rfl, hab⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he_norm n, mul_one,
      Real.norm_of_nonneg r.coe_nonneg]
  have hsep : ∀ m n, m ≠ n → (r : ℝ) * Real.sqrt 2 ≤ dist (seq m) (seq n) := fun m n hmn ↦ by
    have hle : dist ((r : ℝ) • e m) ((r : ℝ) • e n) ≤ dist (seq m) (seq n) :=
      le_max_right _ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, he_diff_norm m n hmn,
      Real.norm_of_nonneg r.coe_nonneg] at hle
    exact hle
  obtain ⟨_, -, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ((r : ℝ) * Real.sqrt 2) (by positivity)
  exact absurd ((hsep (ψ N) (ψ (N + 1)) (hψ N.lt_succ_self).ne).trans_lt
    (hN N le_rfl (N + 1) N.le_succ)) (lt_irrefl _)

end ArzelaAscoli

end Papers.arxiv_1211_1249
