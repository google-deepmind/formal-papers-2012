module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ushangi Goginava, Artur Sahakian, "On the
   convergence of multiple Fourier series of functions of bounded partial generalized
   variation", arXiv:1210.4440v1, https://arxiv.org/abs/1210.4440v1. Original paper copyright (c)
   2012 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Piecewise
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.DivergenceSpace
public import Papers.arxiv_1210_4440.FourierDivergence

/-!
# Continuity, Periodicity, Sup-Norm Bound, and Active-Box API for Test Functions $f_N$

This module establishes continuity, coordinatewise $2\pi$-periodicity, the uniform sup-norm bound,
and active test-box localization helpers for the multidimensional test-function family
`periodicTestFunction`:

* `isContinuousPeriodic_periodicTestFunction`: $f_N \in C(T^d)$.
* `supNormTorus_periodicTestFunction_le`: $\|f_N\|_C \le \lambda_1$.
* `testFunction_eq_on_box`, `periodicTestFunction_eq_testFunction_on_torusCube`,
  `abs_periodicTestFunction_le_weight_of_mem_box`: box-wise evaluation and weight bounds on $T^d$.
* `boxCoordIndex`, `activeBoxAt`, `mem_testSubInterval_iff_boxCoordIndex`,
  `mem_testBox_iff_activeBoxAt`, `periodicTestFunction_eq_zero_of_activeBoxAt_none`,
  `abs_diff_box_le_of_same_box`, `activeBoxAt_update_eq_some_iff`: active-box lookup and
  coordinate-slice difference estimates used in the $PBV_\Lambda$ norm bound.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation MultipleFourier
open scoped ENNReal

/-! ### Part 1: Continuity and Periodicity of `periodicTestFunction` -/

private theorem sin_mul_left_endpoint_zero (N k : ℕ) :
    Real.sin (((N : ℝ) + 1 / 2) * (Real.pi * (k : ℝ) / ((N : ℝ) + 1 / 2))) = 0 := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  rw [show ((N : ℝ) + 1 / 2) * (Real.pi * (k : ℝ) / ((N : ℝ) + 1 / 2)) = (k : ℝ) * Real.pi by
    field_simp [hpos.ne'], Real.sin_nat_mul_pi]

private theorem sin_mul_right_endpoint_zero (N k : ℕ) :
    Real.sin (((N : ℝ) + 1 / 2) * (Real.pi * ((k : ℝ) + 1) / ((N : ℝ) + 1 / 2))) = 0 := by
  have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  rw [show ((N : ℝ) + 1 / 2) * (Real.pi * ((k : ℝ) + 1) / ((N : ℝ) + 1 / 2)) =
    (((k + 1 : ℕ) : ℝ) * Real.pi) by push_cast; field_simp [hpos.ne'], Real.sin_nat_mul_pi]

private theorem frontier_testSubInterval_subset (N k : ℕ) :
    frontier (testSubInterval N k) ⊆
      {Real.pi * (k : ℝ) / ((N : ℝ) + 1 / 2),
       Real.pi * ((k : ℝ) + 1) / ((N : ℝ) + 1 / 2)} := by
  rw [testSubInterval_def]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  exact (frontier_Ico (by gcongr; linarith)).subset

private theorem continuous_boxTerm {d : ℕ} (Λ : ℕ → ℝ) (δ : ℝ) (N : ℕ)
    (idx : Fin d → ℕ) :
    Continuous fun y : Fin d → ℝ ↦
      (testBox N idx).indicator
        (fun z ↦ testWeight Λ δ (lastCoord idx) *
          ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * z s)) y := by
  classical
  have hcont_body : Continuous fun z : Fin d → ℝ ↦
      testWeight Λ δ (lastCoord idx) *
        ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * z s) := by
    refine continuous_const.mul ?_
    have hstep : ∀ S : Finset (Fin d),
        Continuous fun z : Fin d → ℝ ↦ ∏ s ∈ S, Real.sin (((N : ℝ) + 1 / 2) * z s) := fun S ↦ by
      induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a S ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (Real.continuous_sin.comp (continuous_const.mul (continuous_apply a))).mul ih
    exact hstep Finset.univ
  have hind : (testBox N idx).indicator
      (fun z : Fin d → ℝ ↦ testWeight Λ δ (lastCoord idx) *
        ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * z s)) =
      Set.piecewise (testBox N idx)
        (fun z : Fin d → ℝ ↦ testWeight Λ δ (lastCoord idx) *
          ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * z s))
        (fun _ ↦ 0) := by ext y; simp [Set.piecewise, Set.indicator]
  rw [hind]
  refine Continuous.piecewise (fun y hy ↦ ?_) hcont_body continuous_const
  rw [testBox_def] at hy
  have hfront : ∃ s : Fin d, y s ∈ frontier (testSubInterval N (idx s)) := by
    rcases hy with ⟨hy_clos, hy_nint⟩; by_contra hnone; push Not at hnone
    have hint : ∀ s : Fin d, y s ∈ interior (testSubInterval N (idx s)) := fun s ↦ by
      have hsub_pre : Set.pi Set.univ (fun j : Fin d ↦ testSubInterval N (idx j)) ⊆
          (fun z : Fin d → ℝ ↦ z s) ⁻¹' testSubInterval N (idx s) := fun z hz ↦ hz s trivial
      have hy_cl_s : y s ∈ closure (testSubInterval N (idx s)) :=
        (continuous_apply s).closure_preimage_subset _ (closure_mono hsub_pre hy_clos)
      exact by_contra fun hni ↦ hnone s ⟨hy_cl_s, hni⟩
    have hU_sub : Set.pi Set.univ (fun s : Fin d ↦ interior (testSubInterval N (idx s))) ⊆
        Set.pi Set.univ fun s : Fin d ↦ testSubInterval N (idx s) :=
      fun z hz s _ ↦ interior_subset (hz s trivial)
    exact hy_nint (interior_maximal hU_sub
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_interior) fun s _ ↦ hint s)
  rcases hfront with ⟨s, hs⟩
  have hsin : Real.sin (((N : ℝ) + 1 / 2) * y s) = 0 := by
    rcases frontier_testSubInterval_subset N (idx s) hs with hL | hR
    · rw [show y s = Real.pi * (idx s : ℝ) / ((N : ℝ) + 1 / 2) from hL]
      exact sin_mul_left_endpoint_zero N (idx s)
    · rw [show y s = Real.pi * ((idx s : ℝ) + 1) / ((N : ℝ) + 1 / 2) from hR]
      exact sin_mul_right_endpoint_zero N (idx s)
  have hprod0 : (∏ j : Fin d, Real.sin (((N : ℝ) + 1 / 2) * y j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ s) hsin
  simp only [hprod0, mul_zero]

private theorem continuous_testFunction {d : ℕ} (Λ : ℕ → ℝ) (δ : ℝ) (N : ℕ) :
    Continuous (testFunction (d := d) Λ δ N) := by
  have hfun : testFunction (d := d) Λ δ N = fun x ↦
      ∑ idx ∈ testIndexSet d δ N,
        (testBox N idx).indicator
          (fun y ↦ testWeight Λ δ (lastCoord idx) *
            ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * y s)) x := by ext x; rw [testFunction_def]
  rw [hfun]
  have hstep : ∀ S : Finset (Fin d → ℕ),
      Continuous fun x : Fin d → ℝ ↦
        ∑ idx ∈ S,
          (testBox N idx).indicator
            (fun y ↦ testWeight Λ δ (lastCoord idx) *
              ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * y s)) x := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a S ha ih => simp_rw [Finset.sum_insert ha]; exact (continuous_boxTerm Λ δ N a).add ih
  exact hstep (testIndexSet d δ N)

private theorem testFunction_eq_zero_of_notMem_Ioo {d : ℕ} (hd : 1 ≤ d)
    (Λ : ℕ → ℝ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) {x : Fin d → ℝ}
    (hx : ∃ s : Fin d, x s ∉ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    testFunction Λ δ N x = 0 := by
  rw [testFunction_def]
  refine Finset.sum_eq_zero fun idx hidx ↦ ?_
  refine Set.indicator_of_notMem ?_ _
  intro hxbox
  rw [testBox_def] at hxbox
  rcases hx with ⟨s, hs⟩
  have hb := (mem_testIndexSet_bounds hd hδ hidx).2.2 s
  have hsub := testSubInterval_subset_Ioo_zero_pi hb.1 hb.2 (hxbox s trivial)
  exact hs ⟨hsub.1, hsub.2.trans (by linarith [Real.pi_pos])⟩

private theorem toTorusCoord_add_two_pi_mul_int (u : ℝ) (k : ℤ) :
    toTorusCoord (u + 2 * Real.pi * (k : ℝ)) = toTorusCoord u := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : (u + 2 * Real.pi * (k : ℝ)) / (2 * Real.pi) = u / (2 * Real.pi) + (k : ℝ) := by
    field_simp [hpi.ne']
  rw [toTorusCoord_def, toTorusCoord_def, hdiv, Int.floor_add_intCast]; push_cast; ring

private theorem periodicTestFunction_eq_zero_of_coord_outside {d : ℕ} (hd : 1 ≤ d)
    (Λ : ℕ → ℝ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) {y : Fin d → ℝ}
    (hs : ∃ s : Fin d, toTorusCoord (y s) < Real.pi / ((N : ℝ) + 1 / 2) ∨
      Real.pi ≤ toTorusCoord (y s)) :
    periodicTestFunction (d := d) Λ δ N y = 0 := by
  rw [periodicTestFunction_def, testFunction_def]
  refine Finset.sum_eq_zero fun idx hidx ↦ Set.indicator_of_notMem (fun hybox ↦ ?_) _
  rw [testBox_def] at hybox
  rcases hs with ⟨s, hs_lt | hs_ge⟩
  · have hb := (mem_testIndexSet_bounds hd hδ hidx).2.2 s
    have hmem : toTorus y s ∈ testSubInterval N (idx s) := hybox s trivial
    rw [testSubInterval_def, Set.mem_Ico] at hmem
    have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
    have h1 : (1 : ℝ) ≤ (idx s : ℝ) := by exact_mod_cast hb.1
    have hpi1 : Real.pi / ((N : ℝ) + 1 / 2) ≤ Real.pi * (idx s : ℝ) / ((N : ℝ) + 1 / 2) := by
      gcongr; exact le_mul_of_one_le_right Real.pi_pos.le h1
    rw [toTorus_apply] at hmem; linarith [hmem.1]
  · have hb := (mem_testIndexSet_bounds hd hδ hidx).2.2 s
    have hsub := testSubInterval_subset_Ioo_zero_pi hb.1 hb.2 (hybox s trivial)
    rw [toTorus_apply] at hsub; exact lt_irrefl _ (hs_ge.trans_lt hsub.2)

private theorem floor_div_two_pi_eq_of_mem {u : ℝ} {m : ℤ}
    (hlo : 2 * Real.pi * (m : ℝ) ≤ u) (hhi : u < 2 * Real.pi * (m : ℝ) + 2 * Real.pi) :
    Int.floor (u / (2 * Real.pi)) = m := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ hpi, div_lt_iff₀ hpi]
  exact ⟨by linarith, by linarith⟩

private theorem continuousAt_periodicTestFunction {d : ℕ} (hd : 1 ≤ d)
    (Λ : ℕ → ℝ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) (x₀ : Fin d → ℝ) :
    ContinuousAt (periodicTestFunction (d := d) Λ δ N) x₀ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hfun0 : periodicTestFunction (d := d) Λ δ 0 = fun _ ↦ 0 := by
      ext y; rw [periodicTestFunction_def, testFunction_def]
      refine Finset.sum_eq_zero fun idx hidx ↦ ?_
      have hb := (mem_testIndexSet_bounds hd hδ hidx).2.2 ⟨0, hd⟩
      omega
    rw [hfun0]; exact continuousAt_const
  let r : ℝ := Real.pi / (2 * ((N : ℝ) + 1 / 2))
  have hr_pos : 0 < r := by positivity
  have hr_half : 2 * r = Real.pi / ((N : ℝ) + 1 / 2) := by
    dsimp [r]; have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
    field_simp [hpos.ne']
  have hr_le_pi : 2 * r ≤ Real.pi := by
    rw [hr_half]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    exact div_le_self Real.pi_pos.le (by linarith)
  by_cases hbd : ∃ s : Fin d, toTorusCoord (x₀ s) ≤ r ∨ 2 * Real.pi - r ≤ toTorusCoord (x₀ s)
  · rcases hbd with ⟨s, hs⟩
    let U : Set (Fin d → ℝ) := {y : Fin d → ℝ | |y s - x₀ s| < r}
    have hU_open : IsOpen U :=
      isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply s).sub continuous_const))
    have hx₀_U : x₀ ∈ U := by simp [U, hr_pos]
    have heq : periodicTestFunction (d := d) Λ δ N =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℝ) := by
      refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx₀_U) fun y hy ↦ ?_
      refine periodicTestFunction_eq_zero_of_coord_outside hd Λ hδ N ⟨s, ?_⟩
      let m : ℤ := Int.floor (x₀ s / (2 * Real.pi))
      have hm : toTorusCoord (x₀ s) = x₀ s - 2 * Real.pi * (m : ℝ) := toTorusCoord_def (x₀ s)
      have hy_dist : |y s - x₀ s| < r := hy
      rcases abs_lt.mp hy_dist with ⟨hy_lo, hy_hi⟩
      rcases hs with hs_le | hs_ge
      · have hx₀_nn : 0 ≤ toTorusCoord (x₀ s) := (toTorusCoord_mem_Ico (x₀ s)).1
        by_cases hy_nonneg : 2 * Real.pi * (m : ℝ) ≤ y s
        · have hfl : Int.floor (y s / (2 * Real.pi)) = m :=
            floor_div_two_pi_eq_of_mem hy_nonneg (by linarith [Real.pi_pos])
          rw [toTorusCoord_def, hfl, ← hr_half]; left; linarith
        · have hy_lt : y s < 2 * Real.pi * (m : ℝ) := lt_of_not_ge hy_nonneg
          have hfl : Int.floor (y s / (2 * Real.pi)) = m - 1 :=
            floor_div_two_pi_eq_of_mem (by push_cast; linarith [Real.pi_pos])
              (by push_cast; linarith)
          rw [toTorusCoord_def, hfl]; push_cast; right; linarith
      · have hx₀_lt : toTorusCoord (x₀ s) < 2 * Real.pi := (toTorusCoord_mem_Ico (x₀ s)).2
        by_cases hy_lt : y s < 2 * Real.pi * (m : ℝ) + 2 * Real.pi
        · have hfl : Int.floor (y s / (2 * Real.pi)) = m :=
            floor_div_two_pi_eq_of_mem (by linarith [Real.pi_pos]) hy_lt
          rw [toTorusCoord_def, hfl]; right; linarith
        · have hy_ge : 2 * Real.pi * (m : ℝ) + 2 * Real.pi ≤ y s := le_of_not_gt hy_lt
          have hfl : Int.floor (y s / (2 * Real.pi)) = m + 1 :=
            floor_div_two_pi_eq_of_mem (by push_cast; linarith)
              (by push_cast; linarith [Real.pi_pos])
          rw [toTorusCoord_def, hfl, ← hr_half]; push_cast; left; linarith
    exact continuousAt_const.congr heq.symm
  · push Not at hbd
    let U : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∀ s : Fin d, |y s - x₀ s| < r}
    have hU_open : IsOpen U := by
      rw [show U = ⋂ s : Fin d, {y : Fin d → ℝ | |y s - x₀ s| < r} by ext y; simp [U]]
      exact isOpen_iInter_of_finite fun s ↦
        isOpen_Iio.preimage (continuous_abs.comp ((continuous_apply s).sub continuous_const))
    have hx₀_U : x₀ ∈ U := fun _ ↦ by simp [hr_pos]
    let g : (Fin d → ℝ) → (Fin d → ℝ) := fun y s ↦
      y s - 2 * Real.pi * (Int.floor (x₀ s / (2 * Real.pi)) : ℝ)
    have hg_cont : Continuous g := continuous_pi fun s ↦ (continuous_apply s).sub continuous_const
    have heq : periodicTestFunction (d := d) Λ δ N =ᶠ[𝓝 x₀] fun y ↦ testFunction Λ δ N (g y) := by
      refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds hx₀_U) fun y hy ↦ ?_
      rw [periodicTestFunction_def]; congr 1; ext s; rw [toTorus_apply, toTorusCoord_def]
      have hfl : Int.floor (y s / (2 * Real.pi)) = Int.floor (x₀ s / (2 * Real.pi)) := by
        have hx₀s : toTorusCoord (x₀ s) =
            x₀ s - 2 * Real.pi * (Int.floor (x₀ s / (2 * Real.pi)) : ℝ) := toTorusCoord_def (x₀ s)
        rcases abs_lt.mp (hy s) with ⟨hy_lo, hy_hi⟩
        exact floor_div_two_pi_eq_of_mem (by linarith [(hbd s).1]) (by linarith [(hbd s).2])
      rw [hfl]
    exact ((continuous_testFunction Λ δ N).continuousAt.comp hg_cont.continuousAt).congr heq.symm

/-- Continuity and coordinatewise $2\pi$-periodicity of `periodicTestFunction`. -/
theorem isContinuousPeriodic_periodicTestFunction {d : ℕ} (hd : 1 ≤ d)
    (Λ : ℕ → ℝ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) :
    IsContinuousPeriodic (periodicTestFunction (d := d) Λ δ N) := by
  change MultipleFourier.IsContinuousPeriodic (periodicTestFunction (d := d) Λ δ N)
  rw [MultipleFourier.isContinuousPeriodic_def, LambdaVariation.isCoordPeriodic_def]
  refine ⟨continuous_iff_continuousAt.mpr (continuousAt_periodicTestFunction hd Λ hδ N),
    fun i x ↦ ?_⟩
  rw [periodicTestFunction_def, periodicTestFunction_def]
  have htor : toTorus (Function.update x i (x i + 2 * Real.pi)) = toTorus x := by
    ext s
    rw [toTorus_apply, toTorus_apply]
    by_cases hsi : s = i
    · subst hsi
      rw [Function.update_self]
      have h1 : x s + 2 * Real.pi = x s + 2 * Real.pi * ((1 : ℤ) : ℝ) := by ring
      rw [h1]
      exact toTorusCoord_add_two_pi_mul_int (x s) 1
    · rw [Function.update_of_ne hsi]
  rw [htor]

/-! ### Part 2: Uniform Sup-Norm and Test-Box Helpers -/

private theorem abs_periodicTestFunction_le {d : ℕ} (hd : 1 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ)
    (x : Fin d → ℝ) :
    |periodicTestFunction Λ δ N x| ≤ Λ 1 := by
  rw [periodicTestFunction_def, testFunction_def]
  have hΛpos : ∀ n ≥ 1, 0 < Λ n := fun n hn ↦ hΛ.pos hn
  have hΛ1 : 0 ≤ Λ 1 := (hΛpos 1 le_rfl).le
  by_cases hex : ∃ idx ∈ testIndexSet d δ N, toTorus x ∈ testBox N idx
  · rcases hex with ⟨idx₀, hidx₀, hx₀⟩
    have hsingle :
        ∑ idx ∈ testIndexSet d δ N,
          (testBox N idx).indicator
            (fun y ↦ testWeight Λ δ (lastCoord idx) *
              ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * y s)) (toTorus x) =
          testWeight Λ δ (lastCoord idx₀) *
            ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * toTorus x s) := by
      rw [Finset.sum_eq_single idx₀]
      · exact Set.indicator_of_mem hx₀ _
      · intro idx _ hne
        refine Set.indicator_of_notMem ?_ _
        intro hx
        exact Set.disjoint_left.mp (disjoint_testBox N hne) hx hx₀
      · intro hnot
        exact absurd hidx₀ hnot
    rw [hsingle, abs_mul, Finset.abs_prod]
    have hlast : 1 ≤ lastCoord idx₀ := (mem_testIndexSet_bounds hd hδ hidx₀).1
    have hw_pos : 0 < testWeight Λ δ (lastCoord idx₀) :=
      testWeight_pos (by linarith) hΛpos hlast
    have hw_le : testWeight Λ δ (lastCoord idx₀) ≤ Λ 1 :=
      testWeight_le_first (by linarith) hΛpos hlast
    have hprod_le : (∏ s : Fin d, |Real.sin (((N : ℝ) + 1 / 2) * toTorus x s)|) ≤ 1 := by
      calc
        ∏ s : Fin d, |Real.sin (((N : ℝ) + 1 / 2) * toTorus x s)|
          ≤ ∏ _s : Fin d, (1 : ℝ) := by
            gcongr with s _
            exact Real.abs_sin_le_one _
        _ = 1 := by simp
    calc
      |testWeight Λ δ (lastCoord idx₀)| *
          ∏ s : Fin d, |Real.sin (((N : ℝ) + 1 / 2) * toTorus x s)|
        = testWeight Λ δ (lastCoord idx₀) *
            ∏ s : Fin d, |Real.sin (((N : ℝ) + 1 / 2) * toTorus x s)| := by
          rw [abs_of_pos hw_pos]
      _ ≤ Λ 1 * 1 := mul_le_mul hw_le hprod_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hΛ1
      _ = Λ 1 := mul_one _
  · push Not at hex
    have hzero :
        ∑ idx ∈ testIndexSet d δ N,
          (testBox N idx).indicator
            (fun y ↦ testWeight Λ δ (lastCoord idx) *
              ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * y s)) (toTorus x) = 0 :=
      Finset.sum_eq_zero fun idx hidx ↦ Set.indicator_of_notMem (hex idx hidx) _
    rw [hzero, abs_zero]
    exact hΛ1

/-- Uniform sup-norm bound $\|f_N\|_C \le \lambda_1$ on $T^d$. -/
theorem supNormTorus_periodicTestFunction_le {d : ℕ} (hd : 1 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) :
    MultipleFourier.supNormTorus (periodicTestFunction (d := d) Λ δ N) ≤ Λ 1 := by
  rw [MultipleFourier.supNormTorus_def]
  refine csSup_le ⟨|periodicTestFunction Λ δ N 0|, 0, zero_mem_torusCube d, rfl⟩ ?_
  rintro y ⟨x, _, rfl⟩
  exact abs_periodicTestFunction_le hd hΛ hδ N x

/-- Formula for `testFunction` on an active test box. -/
theorem testFunction_eq_on_box {d : ℕ} (Λ : ℕ → ℝ) (δ : ℝ) (N : ℕ)
    {idx : Fin d → ℕ} (hidx : idx ∈ testIndexSet d δ N) {y : Fin d → ℝ}
    (hy : y ∈ testBox N idx) :
    testFunction Λ δ N y =
      testWeight Λ δ (lastCoord idx) *
        ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * y s) := by
  rw [testFunction_def, Finset.sum_eq_single idx]
  · exact Set.indicator_of_mem hy _
  · intro idx' _ hne
    refine Set.indicator_of_notMem ?_ _
    intro hy'
    exact Set.disjoint_left.mp (disjoint_testBox N hne) hy' hy
  · intro hnot
    exact absurd hidx hnot

/-- Agreement of `periodicTestFunction` and `testFunction` on the fundamental cube $[0, 2\pi]^d$. -/
theorem periodicTestFunction_eq_testFunction_on_torusCube {d : ℕ} (hd : 1 ≤ d)
    (Λ : ℕ → ℝ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) {x : Fin d → ℝ}
    (hx : x ∈ torusCube d) :
    periodicTestFunction Λ δ N x = testFunction Λ δ N x := by
  rw [periodicTestFunction_def]
  by_cases hIoo : ∀ s : Fin d, x s ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)
  · have htor : toTorus x = x := by
      ext s
      have hs := hIoo s
      have hpi : 0 < 2 * Real.pi := by positivity
      have hfl : Int.floor (x s / (2 * Real.pi)) = 0 := by
        rw [Int.floor_eq_zero_iff, Set.mem_Ico]
        exact ⟨div_nonneg hs.1.le hpi.le, (div_lt_one hpi).mpr hs.2⟩
      rw [toTorus_apply, toTorusCoord_def, hfl]
      simp
    rw [htor]
  · push Not at hIoo
    rcases hIoo with ⟨s, hs⟩
    have h1 : testFunction Λ δ N x = 0 :=
      testFunction_eq_zero_of_notMem_Ioo hd Λ hδ N ⟨s, hs⟩
    have h2 : testFunction Λ δ N (toTorus x) = 0 := by
      rw [mem_torusCube_iff] at hx
      have hbd := hx s
      have htor_not : toTorus x s ∉ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
        rcases eq_or_lt_of_le hbd.1 with h0 | hpos
        · have htor0 : toTorus x s = 0 := by
            rw [toTorus_apply, toTorusCoord_def, ← h0]
            simp
          rw [htor0]
          simp
        · have h2pi : x s = 2 * Real.pi := by
            by_contra hne
            exact hs ⟨hpos, lt_of_le_of_ne hbd.2 hne⟩
          have htor0 : toTorus x s = 0 := by
            have hpi : 0 < 2 * Real.pi := by positivity
            rw [toTorus_apply, toTorusCoord_def, h2pi, div_self hpi.ne', Int.floor_one]
            simp
          rw [htor0]
          simp
      exact testFunction_eq_zero_of_notMem_Ioo hd Λ hδ N ⟨s, htor_not⟩
    rw [h1, h2]

/-- Pointwise bound $|f_N(x)| \le t_{i_d}$ on an active test box $A_i$. -/
theorem abs_periodicTestFunction_le_weight_of_mem_box {d : ℕ} (hd : 1 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ)
    {x : Fin d → ℝ} {idx : Fin d → ℕ} (hidx : idx ∈ testIndexSet d δ N)
    (hx : x ∈ testBox N idx) :
    |periodicTestFunction Λ δ N x| ≤ testWeight Λ δ (lastCoord idx) := by
  have htc : x ∈ torusCube d := testBox_subset_torusCube hd hδ hidx hx
  rw [periodicTestFunction_eq_testFunction_on_torusCube hd Λ hδ N htc,
    testFunction_eq_on_box Λ δ N hidx hx, abs_mul, Finset.abs_prod]
  have hw_pos : 0 < testWeight Λ δ (lastCoord idx) :=
    testWeight_pos (by linarith) (fun n hn ↦ hΛ.pos hn)
      (mem_testIndexSet_bounds hd hδ hidx).1
  have hprod_le : (∏ s : Fin d, |Real.sin (((N : ℝ) + 1 / 2) * x s)|) ≤ 1 := by
    calc
      ∏ s : Fin d, |Real.sin (((N : ℝ) + 1 / 2) * x s)|
        ≤ ∏ _s : Fin d, (1 : ℝ) := by
          gcongr with s _
          exact Real.abs_sin_le_one _
      _ = 1 := by simp
  rw [abs_of_pos hw_pos]
  exact mul_le_of_le_one_right hw_pos.le hprod_le

/-- The 1D test-box coordinate index $\lfloor (N + 1/2) u / \pi \rfloor$. -/
def boxCoordIndex (N : ℕ) (u : ℝ) : ℕ :=
  Nat.floor (((N : ℝ) + 1 / 2) * u / Real.pi)

/-- Definitional equation for `boxCoordIndex`. -/
theorem boxCoordIndex_def (N : ℕ) (u : ℝ) :
    boxCoordIndex N u = Nat.floor (((N : ℝ) + 1 / 2) * u / Real.pi) := by
  rfl

/-- Characterization of membership in `testSubInterval N k` via `boxCoordIndex`. -/
theorem mem_testSubInterval_iff_boxCoordIndex {N k : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    u ∈ testSubInterval N k ↔ boxCoordIndex N u = k := by
  rw [testSubInterval_def, Set.mem_Ico, boxCoordIndex_def]
  have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnonneg : 0 ≤ ((N : ℝ) + 1 / 2) * u / Real.pi := by positivity
  rw [Nat.floor_eq_iff hnonneg]
  have h1 : Real.pi * (k : ℝ) / ((N : ℝ) + 1 / 2) ≤ u ↔
      (k : ℝ) ≤ ((N : ℝ) + 1 / 2) * u / Real.pi := by
    rw [div_le_iff₀ hpos, le_div_iff₀ hpi]
    ring_nf
  have h2 : u < Real.pi * ((k : ℝ) + 1) / ((N : ℝ) + 1 / 2) ↔
      ((N : ℝ) + 1 / 2) * u / Real.pi < (k : ℝ) + 1 := by
    rw [lt_div_iff₀ hpos, div_lt_iff₀ hpi]
    ring_nf
  rw [h1, h2]

/-- The unique active test-box index in $W$ containing $y$, if one exists. -/
def activeBoxAt {d : ℕ} (δ : ℝ) (N : ℕ) (y : Fin d → ℝ) : Option (Fin d → ℕ) :=
  let idx : Fin d → ℕ := fun s ↦ boxCoordIndex N (y s)
  if idx ∈ testIndexSet d δ N then some idx else none

/-- Definitional equation for `activeBoxAt`. -/
theorem activeBoxAt_def {d : ℕ} (δ : ℝ) (N : ℕ) (y : Fin d → ℝ) :
    activeBoxAt δ N y =
      if (fun s ↦ boxCoordIndex N (y s)) ∈ testIndexSet d δ N then
        some (fun s ↦ boxCoordIndex N (y s))
      else none := by
  rfl

/-- Characterization of membership in an active test box on $[0, 2\pi]^d$ via `activeBoxAt`. -/
theorem mem_testBox_iff_activeBoxAt {d : ℕ} {δ : ℝ} {N : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ torusCube d) (idx : Fin d → ℕ) :
    (idx ∈ testIndexSet d δ N ∧ y ∈ testBox N idx) ↔ activeBoxAt δ N y = some idx := by
  rw [mem_torusCube_iff] at hy
  have hbox_iff : y ∈ testBox N idx ↔ (fun s ↦ boxCoordIndex N (y s)) = idx := by
    rw [testBox_def, Set.mem_univ_pi]
    constructor
    · intro h
      ext s
      exact (mem_testSubInterval_iff_boxCoordIndex (hy s).1).mp (h s)
    · rintro rfl s
      exact (mem_testSubInterval_iff_boxCoordIndex (hy s).1).mpr rfl
  rw [activeBoxAt_def]
  split_ifs with hmem
  · simp only [Option.some.injEq]
    constructor
    · rintro ⟨_, hbox⟩
      exact hbox_iff.mp hbox
    · rintro rfl
      exact ⟨hmem, hbox_iff.mpr rfl⟩
  · simp only [iff_false, not_and]
    intro hidx hbox
    rw [hbox_iff.mp hbox] at hmem
    exact hmem hidx

/-- Vanishing of `periodicTestFunction` at points of $[0, 2\pi]^d$ outside all active test boxes. -/
theorem periodicTestFunction_eq_zero_of_activeBoxAt_none {d : ℕ} (hd : 1 ≤ d)
    (Λ : ℕ → ℝ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ) {y : Fin d → ℝ}
    (hy : y ∈ torusCube d) (hnone : activeBoxAt δ N y = none) :
    periodicTestFunction Λ δ N y = 0 := by
  rw [periodicTestFunction_eq_testFunction_on_torusCube hd Λ hδ N hy, testFunction_def]
  refine Finset.sum_eq_zero fun idx hidx ↦ ?_
  refine Set.indicator_of_notMem ?_ _
  intro hbox
  have hsome := (mem_testBox_iff_activeBoxAt hy idx).mp ⟨hidx, hbox⟩
  rw [hnone] at hsome
  cases hsome

/-- Difference bound for `periodicTestFunction` along a coordinate slice inside a single box. -/
theorem abs_diff_box_le_of_same_box {d : ℕ} (hd : 1 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) {δ : ℝ} (hδ : 1 < δ) (N : ℕ)
    {x : Fin d → ℝ} (k : Fin d) {a b : ℝ}
    (ha_mem : Function.update x k a ∈ torusCube d)
    (hb_mem : Function.update x k b ∈ torusCube d)
    {idx : Fin d → ℕ}
    (h1 : activeBoxAt δ N (Function.update x k a) = some idx)
    (h2 : activeBoxAt δ N (Function.update x k b) = some idx) :
    |periodicTestFunction Λ δ N (Function.update x k b) -
        periodicTestFunction Λ δ N (Function.update x k a)| ≤
      testWeight Λ δ (lastCoord idx) *
        |Real.sin (((N : ℝ) + 1 / 2) * b) - Real.sin (((N : ℝ) + 1 / 2) * a)| := by
  have hmem₁ := (mem_testBox_iff_activeBoxAt ha_mem idx).mpr h1
  have hmem₂ := (mem_testBox_iff_activeBoxAt hb_mem idx).mpr h2
  rw [periodicTestFunction_eq_testFunction_on_torusCube hd Λ hδ N ha_mem,
    periodicTestFunction_eq_testFunction_on_torusCube hd Λ hδ N hb_mem,
    testFunction_eq_on_box Λ δ N hmem₁.1 hmem₁.2,
    testFunction_eq_on_box Λ δ N hmem₂.1 hmem₂.2]
  have hprod₁ :
      ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k a s) =
        Real.sin (((N : ℝ) + 1 / 2) * a) *
          ∏ s ∈ Finset.univ.erase k, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k a s) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  have hprod₂ :
      ∏ s : Fin d, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k b s) =
        Real.sin (((N : ℝ) + 1 / 2) * b) *
          ∏ s ∈ Finset.univ.erase k, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k b s) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
  rw [hprod₁, hprod₂]
  have hother_prod :
      ∏ s ∈ Finset.univ.erase k, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k b s) =
        ∏ s ∈ Finset.univ.erase k, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k a s) := by
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hne : s ≠ k := Finset.ne_of_mem_erase hs
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  rw [hother_prod]
  have hw_pos : 0 < testWeight Λ δ (lastCoord idx) :=
    testWeight_pos (by linarith) (fun n hn ↦ hΛ.pos hn)
      (mem_testIndexSet_bounds hd hδ hmem₁.1).1
  have hfactor :
      testWeight Λ δ (lastCoord idx) *
          (Real.sin (((N : ℝ) + 1 / 2) * b) *
            ∏ s ∈ Finset.univ.erase k, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k a s)) -
        testWeight Λ δ (lastCoord idx) *
          (Real.sin (((N : ℝ) + 1 / 2) * a) *
            ∏ s ∈ Finset.univ.erase k, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k a s)) =
      testWeight Λ δ (lastCoord idx) *
        (Real.sin (((N : ℝ) + 1 / 2) * b) - Real.sin (((N : ℝ) + 1 / 2) * a)) *
        ∏ s ∈ Finset.univ.erase k, Real.sin (((N : ℝ) + 1 / 2) * Function.update x k a s) := by
    ring
  rw [hfactor, abs_mul, abs_mul, abs_of_pos hw_pos, Finset.abs_prod]
  have hprod_le :
      ∏ s ∈ Finset.univ.erase k,
        |Real.sin (((N : ℝ) + 1 / 2) * Function.update x k a s)| ≤ 1 := by
    calc
      ∏ s ∈ Finset.univ.erase k, |Real.sin (((N : ℝ) + 1 / 2) * Function.update x k a s)|
        ≤ ∏ _s ∈ Finset.univ.erase k, (1 : ℝ) := by
          gcongr with s _
          exact Real.abs_sin_le_one _
      _ = 1 := by simp
  exact mul_le_of_le_one_right (mul_nonneg hw_pos.le (abs_nonneg _)) hprod_le

/-- Characterization of `activeBoxAt` at a single-coordinate update `Function.update x k u`. -/
theorem activeBoxAt_update_eq_some_iff {d : ℕ} {δ : ℝ}
    (N : ℕ) (x : Fin d → ℝ) (k : Fin d) (u : ℝ) (idx : Fin d → ℕ) :
    activeBoxAt δ N (Function.update x k u) = some idx ↔
      idx ∈ testIndexSet d δ N ∧
      (∀ s : Fin d, s ≠ k → boxCoordIndex N (x s) = idx s) ∧
      boxCoordIndex N u = idx k := by
  rw [activeBoxAt_def]
  split_ifs with hmem
  · simp only [Option.some.injEq]
    constructor
    · intro heq
      refine ⟨heq ▸ hmem, fun s hne ↦ ?_, ?_⟩
      · have hs := congrFun heq s; rwa [Function.update_of_ne hne] at hs
      · have hk := congrFun heq k; rwa [Function.update_self] at hk
    · rintro ⟨_, hother, hk⟩
      ext s
      by_cases hsk : s = k
      · subst hsk; rw [Function.update_self]; exact hk
      · rw [Function.update_of_ne hsk]; exact hother s hsk
  · constructor
    · intro h; cases h
    · rintro ⟨hidx, hother, hk⟩
      have heq : (fun s ↦ boxCoordIndex N (Function.update x k u s)) = idx := by
        ext s
        by_cases hsk : s = k
        · subst hsk; rw [Function.update_self]; exact hk
        · rw [Function.update_of_ne hsk]; exact hother s hsk
      rw [heq] at hmem
      exact absurd hidx hmem

end Papers.arxiv_1210_4440

end
end
