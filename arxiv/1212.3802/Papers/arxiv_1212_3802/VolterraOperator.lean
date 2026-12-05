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
public import Papers.arxiv_1212_3802.IndexOneIAE
public import Papers.arxiv_1212_3802.ProjectionMethod
public import Papers.arxiv_1212_3802.ShiftedLegendre
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
import PaperLib.Analysis.IntegralEquation.Volterra.CazenaveScialom
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.Compact

/-!
# Compact Volterra Block Operators, Ramp Kernel Approximations, and Invertibility

This module formalizes, under standard Lean axioms, the Hilbert-space Volterra operator
construction, continuous ramp-kernel compactness proof, algebraic block factorization, and
second-kind invertibility in Section 3 of B. Shiri, *"Galerkin method for linear
Integral-Algebraic Equations of index 1"*, `arXiv:1212.3802v1`.

## Main declarations

* Scalar causal Volterra & multiplication operators on `L2Icc T`: `causalIntegralCLM`,
  `causalIntegralCLM_toL2Icc`, `causalIntegralCLM_eq_toL2Icc`, `mulIccCLM`, `mulIccCLM_toL2Icc`.
* Continuous ramp approximations & printed-sign counterexample: `printedRampKernel`,
  `not_continuousAt_printedRampKernel`, `not_continuousOn_printedRampKernel_example`,
  `repairedRampKernel`, `continuousOn_repairedRampKernel`, `repairedRampCLM`,
  `isCompactOperator_repairedRampCLM`, `tendsto_repairedRampCLM`,
  `isCompactOperator_causalIntegralCLM`.
* $2 \times 2$ block operators on `L2ProdIcc T`, `\label{INF}` operator $K$, and invertibility:
  `blockL2CLM`, `blockL2CLM_fst`, `blockL2CLM_snd`, `isCompactOperator_blockL2CLM`,
  `indirectVolterraCLM`, `indirectRHS`, `diagRatioMulCLM`, `indirectRawVolterraCLM`,
  `indirectRawRHS`, `id_sub_indirectVolterraCLM_eq_comp`, `indirectRHS_eq_lowerTri`,
  `isCompactOperator_indirectVolterraCLM`, `isCompactOperator_indirectRawVolterraCLM`,
  (for Section 4 compactness of $K$, $K_n \\to K$, and invertibility of $I - K$, see
  `Papers.arxiv_1212_3802.VolterraInvertibility`).

## Source correspondence

* `galer.tex`, §3, `\label{INF}` (lines 240–276):
  `indirectVolterraCLM`, `indirectRHS`, `diagRatioMulCLM`, `indirectRawVolterraCLM`,
  `indirectRawRHS`, `id_sub_indirectVolterraCLM_eq_comp`, `indirectRHS_eq_lowerTri`.
* `galer.tex`, §3, continuous ramp kernels $K_n$ and Lemma 3.1
  `\label{s21}` (lines 277–312): `printedRampKernel`, `repairedRampKernel`, `repairedRampCLM`,
  `isCompactOperator_repairedRampCLM`, `tendsto_repairedRampCLM`,
  `isCompactOperator_causalIntegralCLM`.

## Formalization Notes

* In `arXiv:1212.3802v1`, §3 (`galer.tex`, lines 290–299), whereas lines 302 and 308 factor out
  the minus sign of $K^{2j}(t, s)$ so $K^{21}_n$ and $K^{22}_n$ equal
  $+n K^{2j}(t, t)((t + 1/n) - s)$ on $s \in [t, t + 1/n]$, lines 292 and 297 print
  $-n k^{1j}(t, t)((t + 1/n) - s)$ for $K^{11}_n$ and $K^{12}_n$ (where $K^{1j}(t, s) =
  +k^{1j}(t, s)$ for $s \le t$, and line 296 prints $k_n^{12}$ for $k^{12}$), giving $-k^{1j}(t, t)$
  at $s = t$ and jumping whenever $k^{1j}(t, t) \ne 0$ (`not_continuousAt_printedRampKernel`,
  `not_continuousOn_printedRampKernel_example`). Using $+n g(t, t)((t + 1/n) - s)$
  (`repairedRampKernel`) restores continuity on $[0, T]^2$ (`tendsto_repairedRampCLM`).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_1212_3802

/-! ### 1. Scalar Causal Volterra and Multiplication Operators on `L²([0, T])` -/

section ScalarVolterraAndMul

private instance instIsFiniteMeasureIcc (T : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := by
  have : Fact (volume (Icc (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
  infer_instance

lemma diag_mem_iaeTriangle' {T t : ℝ} (ht : t ∈ Icc 0 T) : (t, t) ∈ iaeTriangle T :=
  mem_iaeTriangle.mpr ⟨ht.1, le_rfl, ht.2⟩

lemma slice_mem_iaeTriangle' {T t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) :
    (t, s) ∈ iaeTriangle T :=
  mem_iaeTriangle.mpr ⟨hs.1, hs.2, ht.2⟩

/-- Clamped extension of a kernel on `iaeTriangle T` to all of `ℝ × ℝ`. -/
noncomputable def clampTriangle (T : ℝ) (g : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  g (max 0 (min t T)) (max 0 (min s (min t T)))

private lemma clampTriangle_mem {T : ℝ} (hT : 0 ≤ T) (t s : ℝ) :
    (max 0 (min t T), max 0 (min s (min t T))) ∈ iaeTriangle T := by
  refine mem_iaeTriangle.mpr ⟨le_max_left _ _, ?_, max_le hT (min_le_right t T)⟩
  exact max_le (le_max_left _ _) ((min_le_right s (min t T)).trans (le_max_right _ _))

lemma clampTriangle_eq_of_mem {T : ℝ} {g : ℝ → ℝ → ℝ} {t s : ℝ}
    (hts : (t, s) ∈ iaeTriangle T) : clampTriangle T g t s = g t s := by
  have hm := mem_iaeTriangle.mp hts
  have ht0 : 0 ≤ t := hm.1.trans hm.2.1
  rw [clampTriangle, min_eq_left hm.2.2, max_eq_right ht0, min_eq_left hm.2.1,
    max_eq_right hm.1]

private lemma continuous_clampTriangle {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) :
    Continuous (Function.uncurry (clampTriangle T g)) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (max 0 (min p.1 T), max 0 (min p.2 (min p.1 T)))
  have hφ : Continuous φ :=
    (continuous_const.max (continuous_fst.min continuous_const)).prodMk
      (continuous_const.max (continuous_snd.min (continuous_fst.min continuous_const)))
  exact hg.comp_continuous hφ fun p ↦ clampTriangle_mem hT p.1 p.2

lemma exists_bound_clampTriangle {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t s : ℝ, |clampTriangle T g t s| ≤ M := by
  obtain ⟨M0, hM0⟩ := (isCompact_iaeTriangle T).exists_bound_of_continuousOn hg
  refine ⟨max M0 0, le_max_right _ _, fun t s ↦ ?_⟩
  change |Function.uncurry g (max 0 (min t T), max 0 (min s (min t T)))| ≤ max M0 0
  simpa only [Real.norm_eq_abs] using
    (hM0 _ (clampTriangle_mem hT t s)).trans (le_max_left M0 0)

/-- Causal extension $1_{s \le t}\, g(t, s)$ clamped to `[0, T]^2` for Hilbert--Schmidt
$L^2$-kernel representation. -/
noncomputable def causalKernelFn (T : ℝ) (g : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ p.1 then clampTriangle T g p.1 p.2 else 0

lemma causalKernelFn_memLp {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) :
    MemLp (causalKernelFn T g) 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T))) := by
  have hmeas : Measurable (causalKernelFn T g) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (continuous_clampTriangle hT hg).measurable measurable_const
  obtain ⟨M, hM0, hM⟩ := exists_bound_clampTriangle hT hg
  refine MemLp.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun p ↦ ?_)
  dsimp only [causalKernelFn]
  split_ifs
  · simpa only [Real.norm_eq_abs] using hM p.1 p.2
  · simpa using hM0

/-- Joint continuity of the causal Volterra integral $\int_0^t q(t, s)\,u(s)\,ds$ on $[0, T]$. -/
theorem continuousOn_volterraIntegral {T : ℝ} {q : ℝ → ℝ → ℝ}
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

/-- The $L^2([0, T]^2)$ kernel element representing a causal kernel `g` on `iaeTriangle T`. -/
noncomputable def causalKernelL2 {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) :
    Lp ℝ 2 ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T))) :=
  (causalKernelFn_memLp hT hg).toLp (causalKernelFn T g)

/-- Causal Volterra integral operator $u \mapsto \bigl(t \mapsto \int_0^t g(t, s)\,u(s)\,ds\bigr)$
on `L2Icc T = L²([0, T])`, constructed via `MeasureTheory.hilbertSchmidtIntegralCLM`. -/
noncomputable def causalIntegralCLM {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) :
    L2Icc T →L[ℝ] L2Icc T :=
  MeasureTheory.hilbertSchmidtIntegralCLM (causalKernelL2 hT.le g hg)

/-- Definitional formula for `causalIntegralCLM`. -/
theorem causalIntegralCLM_def {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) :
    causalIntegralCLM hT g hg =
      MeasureTheory.hilbertSchmidtIntegralCLM (causalKernelL2 hT.le g hg) := by
  rfl

lemma ae_mem_Icc_restrict (T : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), t ∈ Icc (0 : ℝ) T :=
  ae_restrict_mem measurableSet_Icc

private lemma integral_causalKernel_eq_interval {T : ℝ} {g : ℝ → ℝ → ℝ}
    (_hg : ContinuousOn (Function.uncurry g) (iaeTriangle T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (u : ℝ → ℝ) :
    (∫ s, causalKernelFn T g (t, s) * u s ∂(volume.restrict (Icc (0 : ℝ) T))) =
      ∫ s in (0 : ℝ)..t, g t s * u s := by
  have hfun : (fun s ↦ causalKernelFn T g (t, s) * u s) =
      (Iic t).indicator (fun s ↦ clampTriangle T g t s * u s) := by
    ext s
    by_cases hst : s ≤ t
    · simp [causalKernelFn, hst]
    · simp [causalKernelFn, hst]
  have hinter : Iic t ∩ Icc (0 : ℝ) T = Icc 0 t := by
    ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨hst, hs0, _⟩ ↦ ⟨hs0, hst⟩, fun ⟨hs0, hst⟩ ↦ ⟨hst, hs0, hst.trans ht.2⟩⟩
  rw [hfun, setIntegral_indicator measurableSet_Iic, inter_comm, hinter,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hsIcc : s ∈ Icc 0 t := uIcc_of_le ht.1 ▸ hs
  rw [clampTriangle_eq_of_mem (slice_mem_iaeTriangle' ht hsIcc)]

/-- Pointwise a.e. representation of `causalIntegralCLM hT g hg u` on `[0, T]`. -/
theorem coeFn_causalIntegralCLM {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) (u : L2Icc T) :
    (causalIntegralCLM hT g hg u : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun t ↦ ∫ s in (0 : ℝ)..t, g t s * u s := by
  have hker : ∀ᵐ (t : ℝ) ∂volume.restrict (Icc 0 T),
      ∀ᵐ (s : ℝ) ∂volume.restrict (Icc 0 T),
        (causalKernelL2 hT.le g hg) (t, s) = causalKernelFn T g (t, s) :=
    Measure.ae_ae_of_ae_prod (MemLp.coeFn_toLp (causalKernelFn_memLp hT.le hg))
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (causalKernelL2 hT.le g hg) u,
    hker, ae_mem_Icc_restrict T] with t ht_op ht_k ht_mem
  have hint_eq : (∫ s, (causalKernelL2 hT.le g hg) (t, s) * u s
        ∂(volume.restrict (Icc (0 : ℝ) T))) =
      ∫ s, causalKernelFn T g (t, s) * u s ∂(volume.restrict (Icc (0 : ℝ) T)) :=
    integral_congr_ae (ht_k.mono fun s hs ↦ by dsimp only; rw [hs])
  rw [causalIntegralCLM_def, ht_op, hint_eq, integral_causalKernel_eq_interval hg ht_mem]

/-- Continuous-function evaluation of `causalIntegralCLM` in `L2Icc T`: when $u \in C([0, T])$,
`causalIntegralCLM hT g hg (toL2Icc u hu)` equals `toL2Icc (t ↦ ∫ s in 0..t, g t s * u s)`. -/
theorem causalIntegralCLM_toL2Icc {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 T))
    (hres : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, g t s * u s) (Icc 0 T) :=
      continuousOn_volterraIntegral hg hu) :
    causalIntegralCLM hT g hg (toL2Icc u hu) =
      toL2Icc (fun t ↦ ∫ s in (0 : ℝ)..t, g t s * u s) hres := by
  refine Lp.ext ?_
  filter_upwards [coeFn_causalIntegralCLM hT g hg (toL2Icc u hu),
    coeFn_toL2Icc hres, ae_mem_Icc_restrict T] with t hL hR ht_mem
  rw [hL, hR]
  have hu_ae : (toL2Icc u hu : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] u := coeFn_toL2Icc hu
  have hu_sub : (toL2Icc u hu : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 t)] u :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2))
      le_rfl) hu_ae
  rw [intervalIntegral.integral_of_le ht_mem.1, intervalIntegral.integral_of_le ht_mem.1]
  have hcongr : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
      g t s * (toL2Icc u hu : ℝ → ℝ) s = g t s * u s :=
    hu_sub.mono fun s hs ↦ congrArg (g t s * ·) hs
  exact integral_congr_ae hcongr

/-- Exact $L^2$-kernel characterization of `causalIntegralCLM hT g hg`. -/
theorem causalIntegralCLM_eq_toL2Icc {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T))
    {u : L2Icc T} {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 T))
    (hae : (fun t ↦ ∫ s in (0 : ℝ)..t, g t s * u s) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v) :
    causalIntegralCLM hT g hg u = toL2Icc v hv := by
  refine Lp.ext ?_
  filter_upwards [coeFn_causalIntegralCLM hT g hg u, hae, coeFn_toL2Icc hv] with t h1 h2 h3
  rw [h1, h2, h3]

private lemma mulIcc_memLp {T : ℝ} {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T)) (u : L2Icc T) :
    MemLp (fun t ↦ m t * u t) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hm
    have hm_top : MemLp m ⊤ (volume.restrict (Icc (0 : ℝ) T)) := by
      refine MemLp.of_bound (hm.aestronglyMeasurable measurableSet_Icc) (max B 0) ?_
      filter_upwards [ae_mem_Icc_restrict T] with t ht
      exact (hB t ht).trans (le_max_left B 0)
    have hmul : MemLp (m • ⇑u) 2 (volume.restrict (Icc (0 : ℝ) T)) := hm_top.mul (Lp.memLp u)
    exact hmul
  · have hIcc : Icc (0 : ℝ) T = ∅ := Icc_eq_empty (not_le.mp hT).not_ge
    simp [hIcc, MemLp]

/-- Bounded pointwise multiplication operator $u \mapsto (t \mapsto m(t)\,u(t))$ on `L2Icc T`
induced by a function $m \in C([0, T])$. -/
noncomputable def mulIccCLM {T : ℝ} (m : ℝ → ℝ) (hm : ContinuousOn m (Icc 0 T)) :
    L2Icc T →L[ℝ] L2Icc T := by
  classical
  let M : ℝ := if 0 ≤ T then max (sSup ((fun t ↦ |m t|) '' Icc 0 T)) 0 else 0
  refine LinearMap.mkContinuous
    { toFun := fun u ↦ (mulIcc_memLp hm u).toLp (fun t ↦ m t * u t)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr (mulIcc_memLp hm (u + v))
          ((mulIcc_memLp hm u).add (mulIcc_memLp hm v)) ?_
        filter_upwards [Lp.coeFn_add u v] with t ht
        change m t * ((u + v : L2Icc T) : ℝ → ℝ) t = m t * u t + m t * v t
        rw [ht, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr (mulIcc_memLp hm (c • u))
          ((mulIcc_memLp hm u).const_smul c) ?_
        filter_upwards [Lp.coeFn_smul c u] with t ht
        simp only [Pi.smul_apply, smul_eq_mul, ht, mul_left_comm] }
    M fun u ↦ ?_
  change ‖(mulIcc_memLp hm u).toLp (fun t ↦ m t * u t)‖ ≤ M * ‖u‖
  by_cases hT : 0 ≤ T
  · have hM_eq : M = max (sSup ((fun t ↦ |m t|) '' Icc 0 T)) 0 := by
      dsimp only [M]; split_ifs; rfl
    have hbdd : BddAbove ((fun t ↦ |m t|) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn hm.abs).bddAbove
    have hM0 : 0 ≤ M := by rw [hM_eq]; exact le_max_right _ _
    have hpt : ∀ t ∈ Icc (0 : ℝ) T, |m t| ≤ M := fun t ht ↦ by
      rw [hM_eq]
      exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hM0, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) ?_
    have hconst : ENNReal.ofReal M * eLpNorm (⇑u) 2 (volume.restrict (Icc (0 : ℝ) T)) =
        eLpNorm (fun t ↦ M * u t) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
      have hsmul : (fun t ↦ M * u t) = (M • ⇑u) := rfl
      rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
    rw [hconst]
    refine eLpNorm_mono_ae ((mulIcc_memLp hm u).aestronglyMeasurable) ?_
    filter_upwards [ae_mem_Icc_restrict T] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hpt t ht) (abs_nonneg _)
  · have hIcc : Icc (0 : ℝ) T = ∅ := Icc_eq_empty (not_le.mp hT).not_ge
    simp [hIcc, Lp.norm_def]

/-- Almost-everywhere evaluation of `mulIccCLM m hm u` on `[0, T]`. -/
theorem coeFn_mulIccCLM {T : ℝ} {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T)) (u : L2Icc T) :
    (mulIccCLM m hm u : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun t ↦ m t * u t :=
  MemLp.coeFn_toLp (mulIcc_memLp hm u)

/-- Continuous-function evaluation of `mulIccCLM m hm`. -/
theorem mulIccCLM_toL2Icc {T : ℝ} {m u : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) :
    mulIccCLM m hm (toL2Icc u hu) = toL2Icc (fun t ↦ m t * u t) (hm.mul hu) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulIccCLM hm (toL2Icc u hu), coeFn_toL2Icc hu,
    coeFn_toL2Icc (hm.mul hu)] with t h1 h2 h3
  have h3' : (toL2Icc (fun t ↦ m t * u t) (hm.mul hu) : ℝ → ℝ) t = m t * u t := h3
  rw [h1, h2, h3']

/-- Exact $L^2$-kernel characterization of `mulIccCLM m hm`. -/
theorem mulIccCLM_eq_toL2Icc {T : ℝ} {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T))
    {u : L2Icc T} {v : ℝ → ℝ} (hv : ContinuousOn v (Icc 0 T))
    (hae : (fun t ↦ m t * u t) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v) :
    mulIccCLM m hm u = toL2Icc v hv := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulIccCLM hm u, hae, coeFn_toL2Icc hv] with t h1 h2 h3
  rw [h1, h2, h3]

end ScalarVolterraAndMul

/-! ### 2. Continuous Ramp Kernel Approximations and Compactness of `causalIntegralCLM` -/

section RampApproximation

/-- **Negative-sign ramp kernel:** uses the negative sign
`-(n : ℝ) * k t t * ((t + 1 / (n : ℝ)) - s)` on the transition strip $t \le s \le t + 1/n$. -/
noncomputable def printedRampKernel (k : ℝ → ℝ → ℝ) (n : ℕ) (t s : ℝ) : ℝ :=
  if s < t then k t s
  else if s ≤ t + 1 / (n : ℝ) then -(n : ℝ) * k t t * ((t + 1 / (n : ℝ)) - s)
  else 0

/-- Definitional formula for `printedRampKernel`. -/
theorem printedRampKernel_def (k : ℝ → ℝ → ℝ) (n : ℕ) (t s : ℝ) :
    printedRampKernel k n t s =
      if s < t then k t s
      else if s ≤ t + 1 / (n : ℝ) then -(n : ℝ) * k t t * ((t + 1 / (n : ℝ)) - s)
      else 0 := by
  rfl

/-- **Discontinuity of `printedRampKernel` along the diagonal:**
whenever `k` is continuous at `(t, t)` and `k t t ≠ 0`, `printedRampKernel k n` (`n ≥ 1`)
jumps at `(t, t)` and is not continuous there. -/
theorem not_continuousAt_printedRampKernel {k : ℝ → ℝ → ℝ} {t : ℝ}
    (hk : ContinuousAt (Function.uncurry k) (t, t)) (hne : k t t ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContinuousAt (Function.uncurry (printedRampKernel k n)) (t, t) := by
  intro hcont
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  let seq : ℕ → ℝ × ℝ := fun m ↦ (t, t - 1 / ((m : ℝ) + 1))
  have hseq_lim : Tendsto seq atTop (𝓝 (t, t)) := by
    have h1 : Tendsto (fun m : ℕ ↦ t - 1 / ((m : ℝ) + 1)) atTop (𝓝 (t - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have h1' : Tendsto (fun m : ℕ ↦ t - 1 / ((m : ℝ) + 1)) atTop (𝓝 t) := by
      simpa only [sub_zero] using h1
    exact tendsto_const_nhds.prodMk_nhds h1'
  have hk_lim : Tendsto (fun m ↦ k (seq m).1 (seq m).2) atTop (𝓝 (k t t)) :=
    hk.tendsto.comp hseq_lim
  have heq : ∀ m : ℕ, printedRampKernel k n (seq m).1 (seq m).2 = k (seq m).1 (seq m).2 :=
    fun m ↦ by
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hlt : t - 1 / ((m : ℝ) + 1) < t := sub_lt_self t hpos
      dsimp only [seq, printedRampKernel]
      split_ifs
      rfl
  have hval_lim : Tendsto (fun m ↦ printedRampKernel k n (seq m).1 (seq m).2) atTop (𝓝 (k t t)) :=
    hk_lim.congr (fun m ↦ (heq m).symm)
  have h_also : Tendsto (fun m ↦ printedRampKernel k n (seq m).1 (seq m).2) atTop
      (𝓝 (printedRampKernel k n t t)) :=
    hcont.tendsto.comp hseq_lim
  have h_eq := tendsto_nhds_unique h_also hval_lim
  have h_at : printedRampKernel k n t t = -(k t t) := by
    have hlt : ¬ t < t := lt_irrefl t
    have hle : t ≤ t + 1 / (n : ℝ) := le_add_of_nonneg_right hinv_pos.le
    dsimp only [printedRampKernel]
    split_ifs
    simp only [add_sub_cancel_left]
    field_simp [hn_pos.ne']
  rw [h_at] at h_eq
  have h0 : k t t = 0 := by linarith
  exact hne h0

/-- Concrete counterexample showing that for $T = 1$ and $k(t, s) = 1$, every negative-sign ramp
kernel `printedRampKernel k n` ($n \ge 1$) fails to be continuous on $[0, 1]^2$, jumping from
$1$ for $s < t$ to $-1$ at $s = t$ along interior points $(t, t)$ with $t \in (0, 1)$. -/
theorem not_continuousOn_printedRampKernel_example {n : ℕ} (hn : 1 ≤ n) :
    ¬ ContinuousOn (Function.uncurry (printedRampKernel (fun _ _ ↦ (1 : ℝ)) n))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro hcont
  have hopen : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 ((1 / 2 : ℝ), (1 / 2 : ℝ)) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨by norm_num, by norm_num⟩
  have hnhds : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∈ 𝓝 ((1 / 2 : ℝ), (1 / 2 : ℝ)) :=
    mem_of_superset hopen (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hcat : ContinuousAt (Function.uncurry (printedRampKernel (fun _ _ ↦ (1 : ℝ)) n))
      (1 / 2, 1 / 2) :=
    hcont.continuousAt hnhds
  exact not_continuousAt_printedRampKernel continuous_const.continuousAt one_ne_zero hn hcat

/-- **Continuous ramp kernel:** uses $+n\,k(t, t)\,((t + 1/n) - s)$ on the transition strip
$t \le s \le t + 1/n$ so that the value matches $k(t, t)$ along $s = t$ and vanishes along
$s = t + 1/n$. -/
noncomputable def repairedRampKernel (k : ℝ → ℝ → ℝ) (n : ℕ) (t s : ℝ) : ℝ :=
  if s ≤ t then k t s
  else if s ≤ t + 1 / (n : ℝ) then (n : ℝ) * k t t * ((t + 1 / (n : ℝ)) - s)
  else 0

/-- Definitional formula for `repairedRampKernel`. -/
theorem repairedRampKernel_def (k : ℝ → ℝ → ℝ) (n : ℕ) (t s : ℝ) :
    repairedRampKernel k n t s =
      if s ≤ t then k t s
      else if s ≤ t + 1 / (n : ℝ) then (n : ℝ) * k t t * ((t + 1 / (n : ℝ)) - s)
      else 0 := by
  rfl

/-- For `T ≥ 0`, `n ≥ 1`, and a kernel `k` continuous on the lower triangle `iaeTriangle T`,
the clamped repaired ramp kernel `(t, s) ↦ repairedRampKernel (clampTriangle T k) n t s` is
globally continuous on `ℝ × ℝ`, and hence `repairedRampKernel k n` is jointly continuous on the
lower triangle and equals `k` for $s \le t$ and $0$ for $s > t + 1/n$. -/
private lemma continuous_repairedRamp_clamp {T : ℝ} (hT : 0 ≤ T) {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (iaeTriangle T)) {n : ℕ} (hn : 1 ≤ n) :
    Continuous (Function.uncurry (repairedRampKernel (clampTriangle T k) n)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc := continuous_clampTriangle hT hk
  have hdiag : Continuous (fun p : ℝ × ℝ ↦ clampTriangle T k p.1 p.1) :=
    hc.comp (continuous_fst.prodMk continuous_fst)
  let tail : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ p.1 + 1 / (n : ℝ) then
      (n : ℝ) * clampTriangle T k p.1 p.1 * ((p.1 + 1 / (n : ℝ)) - p.2)
    else 0
  have htail : Continuous tail := by
    refine Continuous.if_le ?_ continuous_const continuous_snd (continuous_fst.add continuous_const)
      fun p hp ↦ ?_
    · exact ((continuous_const.mul hdiag).mul
        ((continuous_fst.add continuous_const).sub continuous_snd))
    · simp [hp]
  have hwhole : Continuous (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then clampTriangle T k p.1 p.2 else tail p) := by
    refine Continuous.if_le hc htail continuous_snd continuous_fst fun p hp ↦ ?_
    have hle : p.2 ≤ p.1 + 1 / (n : ℝ) := by linarith [hp, (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    dsimp only [tail]
    split_ifs
    simp only [hp, add_sub_cancel_left]
    field_simp [hn_pos.ne']
  exact hwhole

/-- Joint continuity of `repairedRampKernel` on `Icc 0 T ×ˢ Icc 0 T` for any kernel extended
from `iaeTriangle T` by clamping `(t, s) ↦ k (max 0 (min t T)) (max 0 (min s (min t T)))`. -/
theorem continuousOn_repairedRampKernel_clamp {T : ℝ} (hT : 0 ≤ T) {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (iaeTriangle T)) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn
      (Function.uncurry
        (repairedRampKernel (fun t s ↦ k (max 0 (min t T)) (max 0 (min s (min t T)))) n))
      (Icc 0 T ×ˢ Icc 0 T) :=
  (continuous_repairedRamp_clamp hT hk hn).continuousOn

/-- Joint continuity of `repairedRampKernel k n` on `Icc 0 T ×ˢ Icc 0 T` whenever `k` is
continuous on `Icc 0 T ×ˢ Icc 0 T`. -/
theorem continuousOn_repairedRampKernel {T : ℝ} {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (Icc 0 T ×ˢ Icc 0 T)) {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (Function.uncurry (repairedRampKernel k n)) (Icc 0 T ×ˢ Icc 0 T) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiag : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.1) (Icc 0 T ×ˢ Icc 0 T) :=
    hk.comp (continuousOn_fst.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.1, hp.1⟩
  let tail : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ p.1 + 1 / (n : ℝ) then (n : ℝ) * k p.1 p.1 * ((p.1 + 1 / (n : ℝ)) - p.2) else 0
  have htail : ContinuousOn tail (Icc 0 T ×ˢ Icc 0 T) := by
    refine ContinuousOn.if ?_ ?_ continuousOn_const
    · rintro p ⟨⟨_, _⟩, hfr⟩
      have hsub : frontier {q : ℝ × ℝ | q.2 ≤ q.1 + 1 / (n : ℝ)} ⊆
          {q : ℝ × ℝ | q.2 = q.1 + 1 / (n : ℝ)} :=
        frontier_le_subset_eq continuous_snd (continuous_fst.add continuous_const)
      have heq : p.2 = p.1 + 1 / (n : ℝ) := hsub hfr
      simp [heq]
    · exact ((continuousOn_const.mul hdiag).mul
        ((continuousOn_fst.add continuousOn_const).sub continuousOn_snd)).mono
        Set.inter_subset_left
  have hwhole : ContinuousOn (fun p : ℝ × ℝ ↦ if p.2 ≤ p.1 then k p.1 p.2 else tail p)
      (Icc 0 T ×ˢ Icc 0 T) := by
    refine ContinuousOn.if ?_ (hk.mono Set.inter_subset_left)
      (htail.mono Set.inter_subset_left)
    rintro p ⟨⟨_, _⟩, hfr⟩
    have hsub : frontier {q : ℝ × ℝ | q.2 ≤ q.1} ⊆ {q : ℝ × ℝ | q.2 = q.1} :=
      frontier_le_subset_eq continuous_snd continuous_fst
    have heq : p.2 = p.1 := hsub hfr
    have hle : p.2 ≤ p.1 + 1 / (n : ℝ) := by linarith [heq, (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    dsimp only [tail]
    split_ifs
    simp only [heq, add_sub_cancel_left]
    field_simp [hn_pos.ne']
  exact hwhole

private lemma repairedRampKernel_memLp {T : ℝ} (hT : 0 ≤ T) {k : ℝ → ℝ → ℝ}
    (hk : ContinuousOn (Function.uncurry k) (iaeTriangle T)) {n : ℕ} (hn : 1 ≤ n) :
    MemLp (Function.uncurry (repairedRampKernel (clampTriangle T k) n)) 2
      ((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Icc (0 : ℝ) T))) := by
  have hc := continuous_repairedRamp_clamp hT hk hn
  have hcOn := hc.continuousOn (s := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcOn
  refine MemLp.of_bound hc.measurable.aestronglyMeasurable M ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Icc 0 T))
      (ν := volume.restrict (Icc 0 T))).tendsto_ae.eventually (ae_mem_Icc_restrict T),
    (Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Icc 0 T))
      (ν := volume.restrict (Icc 0 T))).tendsto_ae.eventually (ae_mem_Icc_restrict T)]
    with p hp1 hp2
  exact hM p ⟨hp1, hp2⟩

/-- Hilbert--Schmidt integral operator on `L2Icc T` induced by the repaired continuous ramp
kernel `repairedRampKernel (clampTriangle T k) n`. -/
noncomputable def repairedRampCLM {T : ℝ} (hT : 0 < T) (k : ℝ → ℝ → ℝ)
    (hk : ContinuousOn (Function.uncurry k) (iaeTriangle T)) {n : ℕ} (hn : 1 ≤ n) :
    L2Icc T →L[ℝ] L2Icc T :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    ((repairedRampKernel_memLp hT.le hk hn).toLp
      (Function.uncurry (repairedRampKernel (clampTriangle T k) n)))

/-- Every continuous ramp approximation operator `repairedRampCLM` is compact on `L2Icc T`. -/
theorem isCompactOperator_repairedRampCLM {T : ℝ} (hT : 0 < T) (k : ℝ → ℝ → ℝ)
    (hk : ContinuousOn (Function.uncurry k) (iaeTriangle T)) {n : ℕ} (hn : 1 ≤ n) :
    IsCompactOperator (repairedRampCLM hT k hk hn) :=
  MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM _

/-- **Operator-norm convergence of continuous ramp approximations:**
`‖causalIntegralCLM hT g hg - repairedRampCLM hT g hg hn‖ → 0` as `n → ∞`, proved via the
Hilbert--Schmidt norm bound on the strip $t < s \le t + 1/n$ of area $O(1/n)$. -/
theorem tendsto_repairedRampCLM {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then ‖causalIntegralCLM hT g hg - repairedRampCLM hT g hg hn‖ else 0)
      atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := exists_bound_clampTriangle hT.le hg
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
  have hnorm_bound : ∀ (n : ℕ) (hn : 1 ≤ n),
      ‖causalIntegralCLM hT g hg - repairedRampCLM hT g hg hn‖ ≤
        Real.sqrt ((M ^ 2 * T) / (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set K0 := (causalKernelFn_memLp hT.le hg).toLp (causalKernelFn T g)
    set Kn := (repairedRampKernel_memLp hT.le hg hn).toLp
      (Function.uncurry (repairedRampKernel (clampTriangle T g) n))
    have hsub : causalIntegralCLM hT g hg - repairedRampCLM hT g hg hn =
        MeasureTheory.hilbertSchmidtIntegralCLM (K0 - Kn) := by
      rw [causalIntegralCLM_def, repairedRampCLM, ← map_sub]
      rfl
    rw [hsub]
    refine (MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_le (K0 - Kn)).trans ?_
    have hL2_sq : ‖K0 - Kn‖ ^ 2 ≤ (M ^ 2 * T) / (n : ℝ) := by
      have hmeas_strip : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + 1 / (n : ℝ)} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
      have hae_diff : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ),
          ‖(K0 - Kn) p‖ ^ 2 ≤
            if p.1 < p.2 ∧ p.2 ≤ p.1 + 1 / (n : ℝ) then M ^ 2 else 0 := by
        filter_upwards [Lp.coeFn_sub K0 Kn,
          MemLp.coeFn_toLp (causalKernelFn_memLp hT.le hg),
          MemLp.coeFn_toLp (repairedRampKernel_memLp hT.le hg hn)] with p hp_sub hp0 hpn
        have hp0' : K0 p = causalKernelFn T g p := hp0
        have hpn' : Kn p = Function.uncurry (repairedRampKernel (clampTriangle T g) n) p := hpn
        rw [hp_sub, Pi.sub_apply, hp0', hpn', Real.norm_eq_abs, sq_abs]
        dsimp only [Function.uncurry, causalKernelFn, repairedRampKernel]
        by_cases hle : p.2 ≤ p.1
        · split_ifs
          · simp [sq_nonneg M]
          · simp
        · have hlt : p.1 < p.2 := lt_of_not_ge hle
          by_cases hstrip : p.2 ≤ p.1 + 1 / (n : ℝ)
          · have hcond : p.1 < p.2 ∧ p.2 ≤ p.1 + 1 / (n : ℝ) := ⟨hlt, hstrip⟩
            split_ifs
            rw [zero_sub, neg_sq]
            have h01 : 0 ≤ (n : ℝ) * ((p.1 + 1 / (n : ℝ)) - p.2) :=
              mul_nonneg hn_pos.le (sub_nonneg.mpr hstrip)
            have hle1 : (n : ℝ) * ((p.1 + 1 / (n : ℝ)) - p.2) ≤ 1 := by
              have : (n : ℝ) * ((p.1 + 1 / (n : ℝ)) - p.2) = 1 - (n : ℝ) * (p.2 - p.1) := by
                field_simp [hn_pos.ne']; ring
              linarith [mul_nonneg hn_pos.le (sub_nonneg.mpr hlt.le)]
            have hprod_le :
                |((n : ℝ) * clampTriangle T g p.1 p.1 * ((p.1 + 1 / (n : ℝ)) - p.2))| ≤
                  |clampTriangle T g p.1 p.1| := by
              have heq : (n : ℝ) * clampTriangle T g p.1 p.1 * ((p.1 + 1 / (n : ℝ)) - p.2) =
                  clampTriangle T g p.1 p.1 * ((n : ℝ) * ((p.1 + 1 / (n : ℝ)) - p.2)) := by ring
              rw [heq, abs_mul, abs_of_nonneg h01]
              exact mul_le_of_le_one_right (abs_nonneg _) hle1
            have habs : |((n : ℝ) * clampTriangle T g p.1 p.1 *
                ((p.1 + 1 / (n : ℝ)) - p.2))| ≤ M := hprod_le.trans (hM p.1 p.1)
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          · have hcond : ¬ (p.1 < p.2 ∧ p.2 ≤ p.1 + 1 / (n : ℝ)) := fun h ↦ hstrip h.2
            split_ifs
            simp
      have hint_sq : Integrable (fun p : ℝ × ℝ ↦ ‖(K0 - Kn) p‖ ^ 2) (μ.prod μ) := by
        simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (K0 - Kn)).integrable_sq
      have hint_strip : Integrable (fun p : ℝ × ℝ ↦
          if p.1 < p.2 ∧ p.2 ≤ p.1 + 1 / (n : ℝ) then M ^ 2 else 0) (μ.prod μ) := by
        refine Integrable.of_bound
          ((Measurable.ite hmeas_strip measurable_const measurable_const).aestronglyMeasurable)
          (M ^ 2) (Eventually.of_forall fun p ↦ ?_)
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg M)]
        · simpa using sq_nonneg M
      have hnorm_sq_eq : ‖K0 - Kn‖ ^ 2 = ∫ p, ‖(K0 - Kn) p‖ ^ 2 ∂(μ.prod μ) := by
        have h : ∀ p, ⟪(K0 - Kn) p, (K0 - Kn) p⟫_ℝ = ‖(K0 - Kn) p‖ ^ 2 := fun p ↦ by
          rw [real_inner_self_eq_norm_sq]
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae (Eventually.of_forall h)]
      have h_int_bound : ∫ p : ℝ × ℝ,
          (if p.1 < p.2 ∧ p.2 ≤ p.1 + 1 / (n : ℝ) then M ^ 2 else 0) ∂(μ.prod μ) ≤
          (M ^ 2 * T) / (n : ℝ) := by
        rw [integral_prod _ hint_strip]
        have hslice : ∀ t ∈ Icc (0 : ℝ) T,
            (∫ s : ℝ, (if t < s ∧ s ≤ t + 1 / (n : ℝ) then M ^ 2 else 0) ∂μ) ≤
              M ^ 2 / (n : ℝ) := fun t _ ↦ by
          have hs_ind : (fun s ↦ if t < s ∧ s ≤ t + 1 / (n : ℝ) then M ^ 2 else 0) =
              (Ioc t (t + 1 / (n : ℝ))).indicator (fun _ ↦ M ^ 2) := by
            ext s; simp [Set.indicator, mem_Ioc]
          rw [hs_ind, MeasureTheory.integral_indicator measurableSet_Ioc, setIntegral_const,
            smul_eq_mul, Measure.real_def, Measure.restrict_apply measurableSet_Ioc]
          have hmeas_le : (volume (Ioc t (t + 1 / (n : ℝ)) ∩ Icc 0 T)).toReal ≤ 1 / (n : ℝ) := by
            have hsub := measure_mono (Set.inter_subset_left (s := Ioc t (t + 1 / (n : ℝ)))
              (t := Icc (0 : ℝ) T)) (μ := volume)
            have hvol : volume (Ioc t (t + 1 / (n : ℝ))) = ENNReal.ofReal (1 / (n : ℝ)) := by
              rw [Real.volume_Ioc, add_sub_cancel_left]
            have hle_enn : volume (Ioc t (t + 1 / (n : ℝ)) ∩ Icc 0 T) ≤
                ENNReal.ofReal (1 / (n : ℝ)) := hsub.trans hvol.le
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
              (ENNReal.toReal_ofReal (by positivity))
          calc
            (volume (Ioc t (t + 1 / (n : ℝ)) ∩ Icc 0 T)).toReal * M ^ 2 ≤
                (1 / (n : ℝ)) * M ^ 2 := mul_le_mul_of_nonneg_right hmeas_le (sq_nonneg M)
            _ = M ^ 2 / (n : ℝ) := by ring
        have hleft_int : Integrable (fun t ↦
            ∫ s, (if t < s ∧ s ≤ t + 1 / (n : ℝ) then M ^ 2 else 0) ∂μ) μ :=
          hint_strip.integral_prod_left
        calc
          ∫ t, (∫ s, (if t < s ∧ s ≤ t + 1 / (n : ℝ) then M ^ 2 else 0) ∂μ) ∂μ
              ≤ ∫ _t, (M ^ 2 / (n : ℝ)) ∂μ := by
                refine integral_mono_ae hleft_int (integrable_const _) ?_
                filter_upwards [ae_mem_Icc_restrict T] with t ht using hslice t ht
          _ = (M ^ 2 * T) / (n : ℝ) := by
                rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real_def]
                simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
                  ENNReal.toReal_ofReal hT.le]
                ring
      rw [hnorm_sq_eq]
      exact (integral_mono_ae hint_sq hint_strip hae_diff).trans h_int_bound
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hL2_sq)
  have hlim_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt ((M ^ 2 * T) / (n : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (M ^ 2 * T) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hdiv
    simpa [Function.comp_def] using hcomp
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by
    split_ifs with hn
    · exact norm_nonneg _
    · exact le_rfl) ?_ hlim_sqrt
  filter_upwards [eventually_ge_atTop 1] with n hn
  split_ifs with h
  · exact hnorm_bound n hn
  · exact absurd hn h

/-- **Compactness of causal Volterra operators via continuous ramp approximation:**
`causalIntegralCLM hT g hg` is the operator-norm limit of compact integral operators with
continuous ramp kernels `repairedRampCLM`, hence compact on `L2Icc T`. -/
theorem isCompactOperator_causalIntegralCLM {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ → ℝ)
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T)) :
    IsCompactOperator (causalIntegralCLM hT g hg) := by
  let F : ℕ → L2Icc T →L[ℝ] L2Icc T := fun n ↦
    if hn : 1 ≤ n then repairedRampCLM hT g hg hn else 0
  have hF_lim : Tendsto F atTop (𝓝 (causalIntegralCLM hT g hg)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcongr : (fun n : ℕ ↦ ‖F n - causalIntegralCLM hT g hg‖) =ᶠ[atTop]
        fun n : ℕ ↦
          if hn : 1 ≤ n then ‖causalIntegralCLM hT g hg - repairedRampCLM hT g hg hn‖ else 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [F]
      split_ifs with h
      · rw [norm_sub_rev]
      · exact absurd hn h
    exact (tendsto_repairedRampCLM hT g hg).congr' hcongr.symm
  refine isCompactOperator_of_tendsto hF_lim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [F]
  split_ifs with h
  · exact isCompactOperator_repairedRampCLM hT g hg hn
  · exact absurd hn h

end RampApproximation

/-! ### 3. $2 \times 2$ Block Operators on `L2ProdIcc T` and Substituted Operator $K$ -/

section BlockOperators

/-- Assemble four bounded scalar operators $T_{11}, T_{12}, T_{21}, T_{22}$ on `L2Icc T` into a
$2 \times 2$ block continuous linear operator on `L2ProdIcc T = WithLp 2 (L2Icc T × L2Icc T)`. -/
noncomputable def blockL2CLM {T : ℝ}
    (T₁₁ T₁₂ T₂₁ T₂₂ : L2Icc T →L[ℝ] L2Icc T) :
    L2ProdIcc T →L[ℝ] L2ProdIcc T :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Icc T) (L2Icc T)).symm.toContinuousLinearMap ∘L
    ((T₁₁ ∘L WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T) +
        T₁₂ ∘L WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T)).prod
      (T₂₁ ∘L WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T) +
        T₂₂ ∘L WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T)))

/-- Definitional formula for `blockL2CLM`. -/
theorem blockL2CLM_def {T : ℝ} (T₁₁ T₁₂ T₂₁ T₂₂ : L2Icc T →L[ℝ] L2Icc T) :
    blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ =
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Icc T) (L2Icc T)).symm.toContinuousLinearMap ∘L
        ((T₁₁ ∘L WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T) +
            T₁₂ ∘L WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T)).prod
          (T₂₁ ∘L WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T) +
            T₂₂ ∘L WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T))) := by
  rfl

/-- Pointwise evaluation of `blockL2CLM`. -/
theorem blockL2CLM_apply {T : ℝ} (T₁₁ T₁₂ T₂₁ T₂₂ : L2Icc T →L[ℝ] L2Icc T)
    (u : L2ProdIcc T) :
    blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ u =
      WithLp.toLp 2 (T₁₁ u.fst + T₁₂ u.snd, T₂₁ u.fst + T₂₂ u.snd) := by
  rfl

/-- First coordinate of `blockL2CLM`. -/
@[simp]
theorem blockL2CLM_fst {T : ℝ} (T₁₁ T₁₂ T₂₁ T₂₂ : L2Icc T →L[ℝ] L2Icc T)
    (u : L2ProdIcc T) :
    (blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ u).fst = T₁₁ u.fst + T₁₂ u.snd := by
  rfl

/-- Second coordinate of `blockL2CLM`. -/
@[simp]
theorem blockL2CLM_snd {T : ℝ} (T₁₁ T₁₂ T₂₁ T₂₂ : L2Icc T →L[ℝ] L2Icc T)
    (u : L2ProdIcc T) :
    (blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ u).snd = T₂₁ u.fst + T₂₂ u.snd := by
  rfl

/-- A $2 \times 2$ block operator `blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂` is compact if each of its four
scalar block entries is compact. -/
theorem isCompactOperator_blockL2CLM {T : ℝ}
    {T₁₁ T₁₂ T₂₁ T₂₂ : L2Icc T →L[ℝ] L2Icc T}
    (h₁₁ : IsCompactOperator T₁₁) (h₁₂ : IsCompactOperator T₁₂)
    (h₂₁ : IsCompactOperator T₂₁) (h₂₂ : IsCompactOperator T₂₂) :
    IsCompactOperator (blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂) := by
  let inl : L2Icc T →L[ℝ] L2ProdIcc T :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Icc T) (L2Icc T)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℝ (L2Icc T) (L2Icc T)
  let inr : L2Icc T →L[ℝ] L2ProdIcc T :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Icc T) (L2Icc T)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inr ℝ (L2Icc T) (L2Icc T)
  have hdecom : blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ =
      (inl ∘L T₁₁ ∘L WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T) +
        inl ∘L T₁₂ ∘L WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T)) +
      (inr ∘L T₂₁ ∘L WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T) +
        inr ∘L T₂₂ ∘L WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T)) := by
    ext u
    · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;> simp [inl, inr]
  have h11' : IsCompactOperator (inl ∘L T₁₁ ∘L WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T)) :=
    ((h₁₁.comp_clm (WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T))).clm_comp inl)
  have h12' : IsCompactOperator (inl ∘L T₁₂ ∘L WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T)) :=
    ((h₁₂.comp_clm (WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T))).clm_comp inl)
  have h21' : IsCompactOperator (inr ∘L T₂₁ ∘L WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T)) :=
    ((h₂₁.comp_clm (WithLp.fstL 2 ℝ (L2Icc T) (L2Icc T))).clm_comp inr)
  have h22' : IsCompactOperator (inr ∘L T₂₂ ∘L WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T)) :=
    ((h₂₂.comp_clm (WithLp.sndL 2 ℝ (L2Icc T) (L2Icc T))).clm_comp inr)
  rw [hdecom]
  exact (h11'.add h12').add (h21'.add h22')

/-- Operator-norm continuity of `blockL2CLM`:
`‖blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ - blockL2CLM S₁₁ S₁₂ S₂₁ S₂₂‖` is bounded by the Euclidean norm
of the four entry differences. -/
theorem norm_blockL2CLM_sub_le {T : ℝ}
    (T₁₁ T₁₂ T₂₁ T₂₂ S₁₁ S₁₂ S₂₁ S₂₂ : L2Icc T →L[ℝ] L2Icc T) :
    ‖blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ - blockL2CLM S₁₁ S₁₂ S₂₁ S₂₂‖ ≤
      Real.sqrt (2 * (‖T₁₁ - S₁₁‖ ^ 2 + ‖T₁₂ - S₁₂‖ ^ 2 + ‖T₂₁ - S₂₁‖ ^ 2 + ‖T₂₂ - S₂₂‖ ^ 2)) := by
  let B : ℝ := 2 * (‖T₁₁ - S₁₁‖ ^ 2 + ‖T₁₂ - S₁₂‖ ^ 2 + ‖T₂₁ - S₂₁‖ ^ 2 + ‖T₂₂ - S₂₂‖ ^ 2)
  have hB0 : 0 ≤ B := by positivity
  refine ContinuousLinearMap.opNorm_le_sqrt_of_forall_sq_norm_le _ hB0 fun u ↦ ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have hfst : ((blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ - blockL2CLM S₁₁ S₁₂ S₂₁ S₂₂) u).fst =
      (T₁₁ - S₁₁) u.fst + (T₁₂ - S₁₂) u.snd := by
    simp only [FunLike.coe_sub, Pi.sub_apply, WithLp.sub_fst, blockL2CLM_fst]
    abel
  have hsnd : ((blockL2CLM T₁₁ T₁₂ T₂₁ T₂₂ - blockL2CLM S₁₁ S₁₂ S₂₁ S₂₂) u).snd =
      (T₂₁ - S₂₁) u.fst + (T₂₂ - S₂₂) u.snd := by
    simp only [FunLike.coe_sub, Pi.sub_apply, WithLp.sub_snd, blockL2CLM_snd]
    abel
  have h1 : ‖(T₁₁ - S₁₁) u.fst + (T₁₂ - S₁₂) u.snd‖ ^ 2 ≤
      2 * (‖T₁₁ - S₁₁‖ ^ 2 * ‖u.fst‖ ^ 2 + ‖T₁₂ - S₁₂‖ ^ 2 * ‖u.snd‖ ^ 2) := by
    calc
      ‖(T₁₁ - S₁₁) u.fst + (T₁₂ - S₁₂) u.snd‖ ^ 2
          ≤ (‖(T₁₁ - S₁₁) u.fst‖ + ‖(T₁₂ - S₁₂) u.snd‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖(T₁₁ - S₁₁) u.fst‖ ^ 2 + ‖(T₁₂ - S₁₂) u.snd‖ ^ 2) := by
            nlinarith [sq_nonneg (‖(T₁₁ - S₁₁) u.fst‖ - ‖(T₁₂ - S₁₂) u.snd‖)]
      _ ≤ 2 * ((‖T₁₁ - S₁₁‖ * ‖u.fst‖) ^ 2 + (‖T₁₂ - S₁₂‖ * ‖u.snd‖) ^ 2) := by
            gcongr
            · exact (T₁₁ - S₁₁).le_opNorm u.fst
            · exact (T₁₂ - S₁₂).le_opNorm u.snd
      _ = 2 * (‖T₁₁ - S₁₁‖ ^ 2 * ‖u.fst‖ ^ 2 + ‖T₁₂ - S₁₂‖ ^ 2 * ‖u.snd‖ ^ 2) := by ring
  have h2 : ‖(T₂₁ - S₂₁) u.fst + (T₂₂ - S₂₂) u.snd‖ ^ 2 ≤
      2 * (‖T₂₁ - S₂₁‖ ^ 2 * ‖u.fst‖ ^ 2 + ‖T₂₂ - S₂₂‖ ^ 2 * ‖u.snd‖ ^ 2) := by
    calc
      ‖(T₂₁ - S₂₁) u.fst + (T₂₂ - S₂₂) u.snd‖ ^ 2
          ≤ (‖(T₂₁ - S₂₁) u.fst‖ + ‖(T₂₂ - S₂₂) u.snd‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖(T₂₁ - S₂₁) u.fst‖ ^ 2 + ‖(T₂₂ - S₂₂) u.snd‖ ^ 2) := by
            nlinarith [sq_nonneg (‖(T₂₁ - S₂₁) u.fst‖ - ‖(T₂₂ - S₂₂) u.snd‖)]
      _ ≤ 2 * ((‖T₂₁ - S₂₁‖ * ‖u.fst‖) ^ 2 + (‖T₂₂ - S₂₂‖ * ‖u.snd‖) ^ 2) := by
            gcongr
            · exact (T₂₁ - S₂₁).le_opNorm u.fst
            · exact (T₂₂ - S₂₂).le_opNorm u.snd
      _ = 2 * (‖T₂₁ - S₂₁‖ ^ 2 * ‖u.fst‖ ^ 2 + ‖T₂₂ - S₂₂‖ ^ 2 * ‖u.snd‖ ^ 2) := by ring
  rw [hfst, hsnd]
  have hadd := add_le_add h1 h2
  refine hadd.trans ?_
  have hn11 : ‖T₁₁ - S₁₁‖ ^ 2 * ‖u.fst‖ ^ 2 ≤ ‖T₁₁ - S₁₁‖ ^ 2 * (‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hn12 : ‖T₁₂ - S₁₂‖ ^ 2 * ‖u.snd‖ ^ 2 ≤ ‖T₁₂ - S₁₂‖ ^ 2 * (‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  have hn21 : ‖T₂₁ - S₂₁‖ ^ 2 * ‖u.fst‖ ^ 2 ≤ ‖T₂₁ - S₂₁‖ ^ 2 * (‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  have hn22 : ‖T₂₂ - S₂₂‖ ^ 2 * ‖u.snd‖ ^ 2 ≤ ‖T₂₂ - S₂₂‖ ^ 2 * (‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- Continuity on `iaeTriangle T` of the second-row substituted Volterra kernel components. -/
lemma continuousOn_k_p_ratio {T : ℝ} (hT : 0 < T) {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    ContinuousOn (Function.uncurry fun t s ↦
      -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) (iaeTriangle T) ∧
    ContinuousOn (Function.uncurry fun t s ↦
      -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) (iaeTriangle T) := by
  have hd21 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₁ p.1 p.1) (iaeTriangle T) :=
    hk₂₁.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ mem_iaeTriangle.mpr ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
        le_rfl, (mem_iaeTriangle.mp hp).2.2⟩
  have hd22 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₂ p.1 p.1) (iaeTriangle T) :=
    hk₂₂.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ mem_iaeTriangle.mpr ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
        le_rfl, (mem_iaeTriangle.mp hp).2.2⟩
  have hne : ∀ p ∈ iaeTriangle T, k₂₂ p.1 p.1 ≠ 0 :=
    fun _ hp ↦ hk₂₂_ne _ ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
      (mem_iaeTriangle.mp hp).2.2⟩
  have hrat := (hd21.div hd22 hne).neg
  have hinv := (continuousOn_const (c := (1 : ℝ))).div hd22 hne
  exact ⟨(hrat.mul hk₁₁).sub (hinv.mul (continuousOn_partialT hT hk₂₁)),
    (hrat.mul hk₁₂).sub (hinv.mul (continuousOn_partialT hT hk₂₂))⟩

/-- The $2 \times 2$ compact Volterra integral operator $K$ on `L2ProdIcc T` for the substituted
second-kind Fredholm--Volterra formulation. -/
noncomputable def indirectVolterraCLM {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    L2ProdIcc T →L[ℝ] L2ProdIcc T :=
  let hk2 := continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne
  blockL2CLM
    (causalIntegralCLM hT k₁₁ hk₁₁)
    (causalIntegralCLM hT k₁₂ hk₁₂)
    (causalIntegralCLM hT _ hk2.1)
    (causalIntegralCLM hT _ hk2.2)

/-- Definitional expansion of `indirectVolterraCLM` as a `blockL2CLM`. -/
theorem indirectVolterraCLM_def {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne =
      blockL2CLM
        (causalIntegralCLM hT k₁₁ hk₁₁)
        (causalIntegralCLM hT k₁₂ hk₁₂)
        (causalIntegralCLM hT _ (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).1)
        (causalIntegralCLM hT _ (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).2) := by
  rfl

/-- First coordinate of `indirectVolterraCLM`. -/
@[simp]
theorem indirectVolterraCLM_fst {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) (u : L2ProdIcc T) :
    (indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne u).fst =
      causalIntegralCLM hT k₁₁ hk₁₁ u.fst + causalIntegralCLM hT k₁₂ hk₁₂ u.snd := by
  rfl

/-- Second coordinate of `indirectVolterraCLM`. -/
@[simp]
theorem indirectVolterraCLM_snd {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) (u : L2ProdIcc T) :
    (indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne u).snd =
      causalIntegralCLM hT _ (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).1 u.fst +
        causalIntegralCLM hT _
          (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).2 u.snd := by
  rfl

/-- The right-hand side $F = (F_1, F_2)$ in `L2ProdIcc T` for the substituted second-kind
Fredholm--Volterra formulation. -/
noncomputable def indirectRHS {T : ℝ} (hT : 0 < T)
    (k₂₁ k₂₂ : ℝ → ℝ → ℝ) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) : L2ProdIcc T :=
  let hdf₂ := hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  let hd21 := hk₂₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
    fun _ ht ↦ diag_mem_iaeTriangle' ht
  let hd22 := hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
    fun _ ht ↦ diag_mem_iaeTriangle' ht
  let hF₁ : ContinuousOn (infRHS1 f₁) (Icc 0 T) := by
    simpa only [infRHS1_def] using hf₁
  let hF₂ : ContinuousOn (infRHS2 T k₂₁ k₂₂ f₁ f₂) (Icc 0 T) := by
    have h0 := (hdf₂.neg.div hd22 hk₂₂_ne).sub ((hd21.div hd22 hk₂₂_ne).mul hf₁)
    refine h0.congr fun t _ ↦ ?_
    simp [infRHS2_apply]
  WithLp.toLp 2 (toL2Icc (infRHS1 f₁) hF₁, toL2Icc (infRHS2 T k₂₁ k₂₂ f₁ f₂) hF₂)

/-- Multiplication operator $x \mapsto \bigl(t \mapsto (k^{21}(t,t)/k^{22}(t,t))\,x(t)\bigr)$
on `L2Icc T` appearing as the off-diagonal block of the raw indirect operator $A$. -/
noncomputable def diagRatioMulCLM {T : ℝ}
    (k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₂₁ : ContinuousOn (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContinuousOn (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    L2Icc T →L[ℝ] L2Icc T :=
  let hd21 := hk₂₁.comp (continuousOn_id.prodMk continuousOn_id) fun _ ht ↦ diag_mem_iaeTriangle' ht
  let hd22 := hk₂₂.comp (continuousOn_id.prodMk continuousOn_id) fun _ ht ↦ diag_mem_iaeTriangle' ht
  mulIccCLM (fun t ↦ k₂₁ t t / k₂₂ t t) (hd21.div hd22 hk₂₂_ne)

/-- Definitional formula for `diagRatioMulCLM`. -/
theorem diagRatioMulCLM_def {T : ℝ}
    (k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₂₁ : ContinuousOn (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContinuousOn (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (hrat : ContinuousOn (fun t ↦ k₂₁ t t / k₂₂ t t) (Icc 0 T)) :
    diagRatioMulCLM k₂₁ k₂₂ hk₂₁ hk₂₂ hk₂₂_ne =
      mulIccCLM (fun t ↦ k₂₁ t t / k₂₂ t t) hrat := by
  rfl

/-- The compact $2 \times 2$ integral part $W$ of the raw (unsubstituted) indirect Volterra
system `lowerTriCLM (diagRatioMulCLM ...) - W`. -/
noncomputable def indirectRawVolterraCLM {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    L2ProdIcc T →L[ℝ] L2ProdIcc T :=
  let hd22 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₂ p.1 p.1) (iaeTriangle T) :=
    hk₂₂.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ mem_iaeTriangle.mpr ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
        le_rfl, (mem_iaeTriangle.mp hp).2.2⟩
  let hne : ∀ p ∈ iaeTriangle T, k₂₂ p.1 p.1 ≠ 0 :=
    fun _ hp ↦ hk₂₂_ne _ ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
      (mem_iaeTriangle.mp hp).2.2⟩
  let hk21 : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s)
      (iaeTriangle T) :=
    (((continuousOn_const (c := (1 : ℝ))).div hd22 hne).neg).mul (continuousOn_partialT hT hk₂₁)
  let hk22 : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s)
      (iaeTriangle T) :=
    (((continuousOn_const (c := (1 : ℝ))).div hd22 hne).neg).mul (continuousOn_partialT hT hk₂₂)
  blockL2CLM
    (causalIntegralCLM hT k₁₁ hk₁₁)
    (causalIntegralCLM hT k₁₂ hk₁₂)
    (causalIntegralCLM hT _ hk21)
    (causalIntegralCLM hT _ hk22)

/-- Definitional expansion of `indirectRawVolterraCLM` as a `blockL2CLM`. -/
theorem indirectRawVolterraCLM_def {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (hk21_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s)
      (iaeTriangle T))
    (hk22_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s)
      (iaeTriangle T)) :
    indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne =
      blockL2CLM
        (causalIntegralCLM hT k₁₁ hk₁₁)
        (causalIntegralCLM hT k₁₂ hk₁₂)
        (causalIntegralCLM hT _ hk21_raw)
        (causalIntegralCLM hT _ hk22_raw) := by
  rfl

/-- First coordinate of `indirectRawVolterraCLM`. -/
@[simp]
theorem indirectRawVolterraCLM_fst {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) (u : L2ProdIcc T) :
    (indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne u).fst =
      causalIntegralCLM hT k₁₁ hk₁₁ u.fst + causalIntegralCLM hT k₁₂ hk₁₂ u.snd := by
  rfl

/-- Second coordinate of `indirectRawVolterraCLM`. -/
theorem indirectRawVolterraCLM_snd {T : ℝ} (hT : 0 < T)
    (k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ)
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (hk21_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s)
      (iaeTriangle T))
    (hk22_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s)
      (iaeTriangle T)) (u : L2ProdIcc T) :
    (indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne u).snd =
      causalIntegralCLM hT _ hk21_raw u.fst + causalIntegralCLM hT _ hk22_raw u.snd := by
  rfl

/-- Right-hand side of the raw (unsubstituted) indirect Volterra system in `L2ProdIcc T`. -/
noncomputable def indirectRawRHS {T : ℝ} (hT : 0 < T)
    (k₂₂ : ℝ → ℝ → ℝ) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) : L2ProdIcc T :=
  let hdf₂ := hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  let hd22 := hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
    fun _ ht ↦ diag_mem_iaeTriangle' ht
  WithLp.toLp 2 (toL2Icc f₁ hf₁,
    toL2Icc (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) (hdf₂.div hd22 hk₂₂_ne).neg)

/-- First coordinate of `indirectRawRHS`. -/
@[simp]
theorem indirectRawRHS_fst {T : ℝ} (hT : 0 < T)
    (k₂₂ : ℝ → ℝ → ℝ) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne).fst = toL2Icc f₁ hf₁ := by
  rfl

/-- Second coordinate of `indirectRawRHS`. -/
theorem indirectRawRHS_snd {T : ℝ} (hT : 0 < T)
    (k₂₂ : ℝ → ℝ → ℝ) (f₁ f₂ : ℝ → ℝ)
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0)
    (hneg_div : ContinuousOn (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) (Icc 0 T)) :
    (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne).snd =
      toL2Icc (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) hneg_div := by
  rfl

private lemma mulIccCLM_comp_causalIntegralCLM {T : ℝ} (hT : 0 < T)
    {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T)) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (iaeTriangle T))
    (hmg : ContinuousOn (Function.uncurry fun t s ↦ m t * g t s) (iaeTriangle T)) :
    mulIccCLM m hm ∘L causalIntegralCLM hT g hg =
      causalIntegralCLM hT (fun t s ↦ m t * g t s) hmg := by
  ext1 u
  refine Lp.ext (E := ℝ) (p := 2) (μ := volume.restrict (Icc 0 T)) ?_
  filter_upwards [coeFn_mulIccCLM hm (causalIntegralCLM hT g hg u),
    coeFn_causalIntegralCLM hT g hg u,
    coeFn_causalIntegralCLM hT (fun t s ↦ m t * g t s) hmg u] with t hmul hcg hmg_op
  have h1 : (mulIccCLM m hm (causalIntegralCLM hT g hg u) : ℝ → ℝ) t =
      m t * (causalIntegralCLM hT g hg u : ℝ → ℝ) t := hmul
  have h2 : (causalIntegralCLM hT g hg u : ℝ → ℝ) t = ∫ s in (0 : ℝ)..t, g t s * u s := hcg
  have h3 : (causalIntegralCLM hT (fun t s ↦ m t * g t s) hmg u : ℝ → ℝ) t =
      ∫ s in (0 : ℝ)..t, (m t * g t s) * u s := hmg_op
  change (mulIccCLM m hm (causalIntegralCLM hT g hg u) : ℝ → ℝ) t =
    (causalIntegralCLM hT (fun t s ↦ m t * g t s) hmg u : ℝ → ℝ) t
  rw [h1, h2, h3]
  have hsub : (fun s ↦ m t * g t s * u s) = fun s ↦ m t * (g t s * u s) := by
    ext s; ring
  rw [hsub, intervalIntegral.integral_const_mul]

/-- **Exact algebraic block factorization:** composing the unipotent lower-triangular inverse
`lowerTriCLM (-(diagRatioMulCLM ...))` with `lowerTriCLM (diagRatioMulCLM ...) - W_raw` gives
`id - indirectVolterraCLM`, and maps `indirectRawRHS` to `indirectRHS`. -/
theorem id_sub_indirectVolterraCLM_eq_comp {T : ℝ} (hT : 0 < T)
    {k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ → ℝ}
    (hk₁₁ : ContinuousOn (Function.uncurry k₁₁) (iaeTriangle T))
    (hk₁₂ : ContinuousOn (Function.uncurry k₁₂) (iaeTriangle T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    ContinuousLinearMap.id ℝ (L2ProdIcc T) -
        indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne =
      lowerTriCLM (-(diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne)) ∘L
        (lowerTriCLM (diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne) -
          indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne) := by
  let M := diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne
  let hd21 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₁ p.1 p.1) (iaeTriangle T) :=
    hk₂₁.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ mem_iaeTriangle.mpr ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
        le_rfl, (mem_iaeTriangle.mp hp).2.2⟩
  let hd22 : ContinuousOn (fun p : ℝ × ℝ ↦ k₂₂ p.1 p.1) (iaeTriangle T) :=
    hk₂₂.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
      fun _ hp ↦ mem_iaeTriangle.mpr ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
        le_rfl, (mem_iaeTriangle.mp hp).2.2⟩
  let hne : ∀ p ∈ iaeTriangle T, k₂₂ p.1 p.1 ≠ 0 :=
    fun _ hp ↦ hk₂₂_ne _ ⟨(mem_iaeTriangle.mp hp).1.trans (mem_iaeTriangle.mp hp).2.1,
      (mem_iaeTriangle.mp hp).2.2⟩
  let hrat : ContinuousOn (fun t ↦ k₂₁ t t / k₂₂ t t) (Icc 0 T) :=
    (hk₂₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
      fun _ ht ↦ diag_mem_iaeTriangle' ht).div
      (hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
        fun _ ht ↦ diag_mem_iaeTriangle' ht) hk₂₂_ne
  let hm : ContinuousOn (fun t ↦ -(k₂₁ t t / k₂₂ t t)) (Icc 0 T) := hrat.neg
  have hM_neg : -M = mulIccCLM (fun t ↦ -(k₂₁ t t / k₂₂ t t)) hm := by
    ext1 u
    refine Lp.ext (E := ℝ) (p := 2) (μ := volume.restrict (Icc 0 T)) ?_
    filter_upwards [Lp.coeFn_neg (M u), coeFn_mulIccCLM hrat u,
      coeFn_mulIccCLM hm u] with t h1 h2 h3
    change ((-M) u : ℝ → ℝ) t = (mulIccCLM (fun t ↦ -(k₂₁ t t / k₂₂ t t)) hm u : ℝ → ℝ) t
    have h1' : ((-M) u : ℝ → ℝ) t = -(M u : ℝ → ℝ) t := h1
    have h2' : (M u : ℝ → ℝ) t = (k₂₁ t t / k₂₂ t t) * u t := h2
    have h3' : (mulIccCLM (fun t ↦ -(k₂₁ t t / k₂₂ t t)) hm u : ℝ → ℝ) t =
        -(k₂₁ t t / k₂₂ t t) * u t := h3
    rw [h1', h2', h3', neg_mul]
  let hk11_mul : ContinuousOn (Function.uncurry fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s)
      (iaeTriangle T) := (hd21.div hd22 hne).neg.mul hk₁₁
  let hk12_mul : ContinuousOn (Function.uncurry fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s)
      (iaeTriangle T) := (hd21.div hd22 hne).neg.mul hk₁₂
  let hk21_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s)
      (iaeTriangle T) :=
    (((continuousOn_const (c := (1 : ℝ))).div hd22 hne).neg).mul (continuousOn_partialT hT hk₂₁)
  let hk22_raw : ContinuousOn (Function.uncurry fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s)
      (iaeTriangle T) :=
    (((continuousOn_const (c := (1 : ℝ))).div hd22 hne).neg).mul (continuousOn_partialT hT hk₂₂)
  have hrow21 : (-M) ∘L causalIntegralCLM hT k₁₁ hk₁₁ +
      causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) hk21_raw =
      causalIntegralCLM hT
        (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s)
        (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).1 := by
    rw [hM_neg, mulIccCLM_comp_causalIntegralCLM hT hm hk₁₁ hk11_mul]
    ext1 u
    refine Lp.ext (E := ℝ) (p := 2) (μ := volume.restrict (Icc 0 T)) ?_
    filter_upwards [Lp.coeFn_add
        (causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s) hk11_mul u)
        (causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) hk21_raw u),
      coeFn_causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s) hk11_mul u,
      coeFn_causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) hk21_raw u,
      coeFn_causalIntegralCLM hT
        (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s)
        (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).1 u,
      ae_mem_Icc_restrict T] with t hadd h1 h2 h3 ht_mem
    have hadd' :
        ((causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s) hk11_mul u +
          causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) hk21_raw u :
            L2Icc T) : ℝ → ℝ) t =
          (causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s) hk11_mul u :
            ℝ → ℝ) t +
          (causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) hk21_raw u :
            ℝ → ℝ) t := hadd
    have h1' : (causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s) hk11_mul u :
          ℝ → ℝ) t =
        ∫ s in (0 : ℝ)..t, -(k₂₁ t t / k₂₂ t t) * k₁₁ t s * u s := h1
    have h2' : (causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) hk21_raw u :
          ℝ → ℝ) t = ∫ s in (0 : ℝ)..t, -(1 / k₂₂ t t) * partialT T k₂₁ t s * u s := h2
    have h3' : (causalIntegralCLM hT
        (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s)
        (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).1 u :
          ℝ → ℝ) t =
        ∫ s in (0 : ℝ)..t,
          (-(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s) * u s := h3
    change ((causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s) hk11_mul u +
        causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) hk21_raw u :
          L2Icc T) : ℝ → ℝ) t =
      (causalIntegralCLM hT
        (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s - (1 / k₂₂ t t) * partialT T k₂₁ t s)
        (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).1 u :
          ℝ → ℝ) t
    rw [hadd', h1', h2', h3']
    have hint1 : IntervalIntegrable (fun s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s * u s) volume 0 t := by
      have hslice : ContinuousOn (fun s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s) (Icc 0 t) :=
        hk11_mul.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hs ↦ slice_mem_iaeTriangle' ht_mem hs
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hslice
      have hm1 : MemLp (fun s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₁ t s) 2 (volume.restrict (Ioc 0 t)) :=
        MemLp.of_bound ((hslice.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s (Ioc_subset_Icc_self hs))
      have hm2 : MemLp (⇑u) 2 (volume.restrict (Ioc 0 t)) :=
        (Lp.memLp u).mono_measure
          (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)) le_rfl)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_mem.1).mpr
        (hm1.integrable_mul hm2)
    have hint2 : IntervalIntegrable (fun s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s * u s)
        volume 0 t := by
      have hslice : ContinuousOn (fun s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) (Icc 0 t) :=
        hk21_raw.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hs ↦ slice_mem_iaeTriangle' ht_mem hs
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hslice
      have hm1 : MemLp (fun s ↦ -(1 / k₂₂ t t) * partialT T k₂₁ t s) 2
          (volume.restrict (Ioc 0 t)) :=
        MemLp.of_bound ((hslice.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s (Ioc_subset_Icc_self hs))
      have hm2 : MemLp (⇑u) 2 (volume.restrict (Ioc 0 t)) :=
        (Lp.memLp u).mono_measure
          (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)) le_rfl)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_mem.1).mpr
        (hm1.integrable_mul hm2)
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hrow22 : (-M) ∘L causalIntegralCLM hT k₁₂ hk₁₂ +
      causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) hk22_raw =
      causalIntegralCLM hT
        (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s)
        (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).2 := by
    rw [hM_neg, mulIccCLM_comp_causalIntegralCLM hT hm hk₁₂ hk12_mul]
    ext1 u
    refine Lp.ext (E := ℝ) (p := 2) (μ := volume.restrict (Icc 0 T)) ?_
    filter_upwards [Lp.coeFn_add
        (causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s) hk12_mul u)
        (causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) hk22_raw u),
      coeFn_causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s) hk12_mul u,
      coeFn_causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) hk22_raw u,
      coeFn_causalIntegralCLM hT
        (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s)
        (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).2 u,
      ae_mem_Icc_restrict T] with t hadd h1 h2 h3 ht_mem
    have hadd' :
        ((causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s) hk12_mul u +
          causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) hk22_raw u :
            L2Icc T) : ℝ → ℝ) t =
          (causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s) hk12_mul u :
            ℝ → ℝ) t +
          (causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) hk22_raw u :
            ℝ → ℝ) t := hadd
    have h1' : (causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s) hk12_mul u :
          ℝ → ℝ) t =
        ∫ s in (0 : ℝ)..t, -(k₂₁ t t / k₂₂ t t) * k₁₂ t s * u s := h1
    have h2' : (causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) hk22_raw u :
          ℝ → ℝ) t = ∫ s in (0 : ℝ)..t, -(1 / k₂₂ t t) * partialT T k₂₂ t s * u s := h2
    have h3' : (causalIntegralCLM hT
        (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s)
        (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).2 u :
          ℝ → ℝ) t =
        ∫ s in (0 : ℝ)..t,
          (-(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s) * u s := h3
    change ((causalIntegralCLM hT (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s) hk12_mul u +
        causalIntegralCLM hT (fun t s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) hk22_raw u :
          L2Icc T) : ℝ → ℝ) t =
      (causalIntegralCLM hT
        (fun t s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s - (1 / k₂₂ t t) * partialT T k₂₂ t s)
        (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).2 u :
          ℝ → ℝ) t
    rw [hadd', h1', h2', h3']
    have hint1 : IntervalIntegrable (fun s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s * u s) volume 0 t := by
      have hslice : ContinuousOn (fun s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s) (Icc 0 t) :=
        hk12_mul.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hs ↦ slice_mem_iaeTriangle' ht_mem hs
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hslice
      have hm1 : MemLp (fun s ↦ -(k₂₁ t t / k₂₂ t t) * k₁₂ t s) 2 (volume.restrict (Ioc 0 t)) :=
        MemLp.of_bound ((hslice.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s (Ioc_subset_Icc_self hs))
      have hm2 : MemLp (⇑u) 2 (volume.restrict (Ioc 0 t)) :=
        (Lp.memLp u).mono_measure
          (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)) le_rfl)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_mem.1).mpr
        (hm1.integrable_mul hm2)
    have hint2 : IntervalIntegrable (fun s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s * u s)
        volume 0 t := by
      have hslice : ContinuousOn (fun s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) (Icc 0 t) :=
        hk22_raw.comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hs ↦ slice_mem_iaeTriangle' ht_mem hs
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hslice
      have hm1 : MemLp (fun s ↦ -(1 / k₂₂ t t) * partialT T k₂₂ t s) 2
          (volume.restrict (Ioc 0 t)) :=
        MemLp.of_bound ((hslice.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s (Ioc_subset_Icc_self hs))
      have hm2 : MemLp (⇑u) 2 (volume.restrict (Ioc 0 t)) :=
        (Lp.memLp u).mono_measure
          (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)) le_rfl)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_mem.1).mpr
        (hm1.integrable_mul hm2)
    rw [← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  ext u
  · refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp [indirectVolterraCLM, indirectRawVolterraCLM]
    · have h21 := DFunLike.congr_fun hrow21 u.fst
      have h22 := DFunLike.congr_fun hrow22 u.snd
      simp only [add_apply, ContinuousLinearMap.comp_apply, neg_apply] at h21 h22
      have hL_snd : ((ContinuousLinearMap.id ℝ (L2ProdIcc T) -
          indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne) u).snd =
          u.snd - (causalIntegralCLM hT _
            (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).1 u.fst +
            causalIntegralCLM hT _
            (continuousOn_k_p_ratio hT hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne).2 u.snd) := by
        simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply, WithLp.sub_snd,
          indirectVolterraCLM, blockL2CLM_snd]
      have hR_snd : ((lowerTriCLM (-M) ∘L (lowerTriCLM M -
          indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)) u).snd =
          (-M) (u.fst - (causalIntegralCLM hT k₁₁ hk₁₁ u.fst +
            causalIntegralCLM hT k₁₂ hk₁₂ u.snd)) +
          (M u.fst + u.snd - (causalIntegralCLM hT _ hk21_raw u.fst +
            causalIntegralCLM hT _ hk22_raw u.snd)) := by
        simp only [ContinuousLinearMap.comp_apply, lowerTriCLM_snd, FunLike.coe_sub,
          Pi.sub_apply, WithLp.sub_fst, WithLp.sub_snd, lowerTriCLM_fst,
          indirectRawVolterraCLM, blockL2CLM_fst, blockL2CLM_snd]
      change ((ContinuousLinearMap.id ℝ (L2ProdIcc T) -
          indirectVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne) u).snd =
        ((lowerTriCLM (-M) ∘L (lowerTriCLM M -
          indirectRawVolterraCLM hT k₁₁ k₁₂ k₂₁ k₂₂ hk₁₁ hk₁₂ hk₂₁ hk₂₂ hk₂₂_ne)) u).snd
      rw [hL_snd, hR_snd]
      simp only [neg_apply, map_sub, map_add]
      rw [← h21, ← h22]
      abel

/-- Lower-triangular inverse image of `indirectRawRHS` equals `indirectRHS`. -/
theorem indirectRHS_eq_lowerTri {T : ℝ} (hT : 0 < T)
    {k₂₁ k₂₂ : ℝ → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc 0 T)) (hf₂ : ContDiffOn ℝ 1 f₂ (Icc 0 T))
    (hk₂₁ : ContDiffOn ℝ 1 (Function.uncurry k₂₁) (iaeTriangle T))
    (hk₂₂ : ContDiffOn ℝ 1 (Function.uncurry k₂₂) (iaeTriangle T))
    (hk₂₂_ne : ∀ t ∈ Icc 0 T, k₂₂ t t ≠ 0) :
    indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne =
      lowerTriCLM (-(diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne))
        (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne) := by
  have hrat : ContinuousOn (fun t ↦ k₂₁ t t / k₂₂ t t) (Icc 0 T) :=
    (hk₂₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
      fun _ ht ↦ diag_mem_iaeTriangle' ht).div
      (hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
        fun _ ht ↦ diag_mem_iaeTriangle' ht) hk₂₂_ne
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne).fst =
      (lowerTriCLM (-(diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne))
        (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne)).fst
    simp only [indirectRHS, lowerTriCLM_fst, indirectRawRHS]
    exact toL2Icc_congr _ _ fun t _ ↦ by simp [infRHS1_apply]
  · have hL_snd : (indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne).snd =
        toL2Icc (infRHS2 T k₂₁ k₂₂ f₁ f₂)
          (by
            have hdf₂ := hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
            have hd21 := hk₂₁.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
              fun _ ht ↦ diag_mem_iaeTriangle' ht
            have hd22 := hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
              fun _ ht ↦ diag_mem_iaeTriangle' ht
            exact ((hdf₂.neg.div hd22 hk₂₂_ne).sub ((hd21.div hd22 hk₂₂_ne).mul hf₁)).congr
              fun t _ ↦ by simp [infRHS2_apply]) := rfl
    have hdf₂ : ContinuousOn (fun t ↦ derivWithin f₂ (Icc 0 T) t) (Icc 0 T) :=
      hf₂.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
    have hd22 : ContinuousOn (fun t ↦ k₂₂ t t) (Icc 0 T) :=
      hk₂₂.continuousOn.comp (continuousOn_id.prodMk continuousOn_id)
        fun _ ht ↦ diag_mem_iaeTriangle' ht
    have hneg_div : ContinuousOn (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) (Icc 0 T) :=
      (hdf₂.div hd22 hk₂₂_ne).neg
    have hR_snd :
        (lowerTriCLM (-(diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne))
            (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne)).snd =
          -(diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne
              (toL2Icc f₁ hf₁)) +
            toL2Icc (fun t ↦ -(derivWithin f₂ (Icc 0 T) t / k₂₂ t t)) hneg_div := by
      simp only [lowerTriCLM_snd, neg_apply, indirectRawRHS]
      rfl
    have hmul :
        diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne (toL2Icc f₁ hf₁) =
          toL2Icc (fun t ↦ (k₂₁ t t / k₂₂ t t) * f₁ t) (hrat.mul hf₁) :=
      mulIccCLM_toL2Icc hrat hf₁
    have hneg_mul : ContinuousOn (fun t ↦ -((k₂₁ t t / k₂₂ t t) * f₁ t)) (Icc 0 T) :=
      (hrat.mul hf₁).neg
    have h_neg :
        -toL2Icc (fun t ↦ (k₂₁ t t / k₂₂ t t) * f₁ t) (hrat.mul hf₁) =
          toL2Icc (fun t ↦ -((k₂₁ t t / k₂₂ t t) * f₁ t)) hneg_mul := by
      refine Lp.ext (E := ℝ) (p := 2) (μ := volume.restrict (Icc 0 T)) ?_
      filter_upwards [Lp.coeFn_neg (toL2Icc (fun t ↦ (k₂₁ t t / k₂₂ t t) * f₁ t) (hrat.mul hf₁)),
        coeFn_toL2Icc (hrat.mul hf₁), coeFn_toL2Icc hneg_mul] with t h1 h2 h3
      have h1' : ((-toL2Icc (fun t ↦ (k₂₁ t t / k₂₂ t t) * f₁ t) (hrat.mul hf₁) : L2Icc T) :
            ℝ → ℝ) t =
          -(toL2Icc (fun t ↦ (k₂₁ t t / k₂₂ t t) * f₁ t) (hrat.mul hf₁) : ℝ → ℝ) t := h1
      have h2' : (toL2Icc (fun t ↦ (k₂₁ t t / k₂₂ t t) * f₁ t) (hrat.mul hf₁) : ℝ → ℝ) t =
          (k₂₁ t t / k₂₂ t t) * f₁ t := h2
      have h3' : (toL2Icc (fun t ↦ -((k₂₁ t t / k₂₂ t t) * f₁ t)) hneg_mul : ℝ → ℝ) t =
          -((k₂₁ t t / k₂₂ t t) * f₁ t) := h3
      change ((-toL2Icc (fun t ↦ (k₂₁ t t / k₂₂ t t) * f₁ t) (hrat.mul hf₁) : L2Icc T) :
            ℝ → ℝ) t =
        (toL2Icc (fun t ↦ -((k₂₁ t t / k₂₂ t t) * f₁ t)) hneg_mul : ℝ → ℝ) t
      rw [h1', h2', h3']
    change (indirectRHS hT k₂₁ k₂₂ f₁ f₂ hf₁ hf₂ hk₂₁ hk₂₂ hk₂₂_ne).snd =
      (lowerTriCLM (-(diagRatioMulCLM k₂₁ k₂₂ hk₂₁.continuousOn hk₂₂.continuousOn hk₂₂_ne))
        (indirectRawRHS hT k₂₂ f₁ f₂ hf₁ hf₂ hk₂₂ hk₂₂_ne)).snd
    rw [hL_snd, hR_snd, hmul, h_neg, ← toL2Icc_add hneg_mul hneg_div]
    refine toL2Icc_congr _ _ fun t _ ↦ ?_
    simp only [infRHS2_apply]
    ring

end BlockOperators

end Papers.arxiv_1212_3802
