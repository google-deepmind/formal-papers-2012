module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shiri, "Galerkin method for linear
   Integral-Algebraic Equations of index 1", arXiv:1212.3802 (v1),
   https://arxiv.org/abs/1212.3802. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Shifted Legendre Hilbert Bases and Gauss–Legendre Quadrature on `[0, T]` and `𝔻`

Formalizes under standard Lean axioms the Hilbert-space, orthonormal shifted Legendre basis, and
Gauss–Legendre numerical quadrature infrastructure of B. Shiri, *"Galerkin method for linear
Integral-Algebraic Equations of index 1"*, `arXiv:1212.3802v1`.

## Main declarations

* `Papers.arxiv_1212_3802.L2Icc`, `Papers.arxiv_1212_3802.L2ProdIcc`,
  `Papers.arxiv_1212_3802.inner_l2ProdIcc_eq`, `Papers.arxiv_1212_3802.continuousOnMemLpL2`,
  `Papers.arxiv_1212_3802.toL2Icc`, `Papers.arxiv_1212_3802.coeFn_toL2Icc`,
  `Papers.arxiv_1212_3802.inner_toL2Icc_eq_intervalIntegral`,
  `Papers.arxiv_1212_3802.toL2Icc_inj_on_continuousOn`,
  `Papers.arxiv_1212_3802.nontrivial_l2Icc`, `Papers.arxiv_1212_3802.nontrivial_l2ProdIcc`.
* `Papers.arxiv_1212_3802.legendreOrthonormalPoly`, `Papers.arxiv_1212_3802.shiftedLegendreFun`,
  `Papers.arxiv_1212_3802.continuous_shiftedLegendreFun`,
  `Papers.arxiv_1212_3802.shiftedLegendreFun_zero`,
  `Papers.arxiv_1212_3802.intervalIntegral_shiftedLegendreFun_mul`,
  `Papers.arxiv_1212_3802.shiftedLegendreBasis`,
  `Papers.arxiv_1212_3802.shiftedLegendreBasis_eq_toL2Icc`,
  `Papers.arxiv_1212_3802.coeFn_shiftedLegendreBasis`,
  `Papers.arxiv_1212_3802.shiftedLegendreProdBasis`,
  `Papers.arxiv_1212_3802.shiftedLegendreProdBasis_two_mul`,
  `Papers.arxiv_1212_3802.shiftedLegendreProdBasis_two_mul_add_one`.
* `Papers.arxiv_1212_3802.gaussLegendreNode`, `Papers.arxiv_1212_3802.gaussLegendreWeight`,
  `Papers.arxiv_1212_3802.shiftedGaussNode`, `Papers.arxiv_1212_3802.shiftedGaussQuadSingle`,
  `Papers.arxiv_1212_3802.intervalIntegral_eval_eq_shiftedGaussQuadSingle`,
  `Papers.arxiv_1212_3802.shiftedGaussQuadTriangle`,
  `Papers.arxiv_1212_3802.iteratedIntervalIntegral_mvEval_eq_shiftedGaussQuadTriangle`,
  `Papers.arxiv_1212_3802.printedGaussTriangleRHS`,
  `Papers.arxiv_1212_3802.jacobianRestoredDiagonalGaussTriangle`,
  `Papers.arxiv_1212_3802.printedGaussTriangleRHS_discrepancy_const_one`,
  `Papers.arxiv_1212_3802.jacobianRestoredDiagonalGaussTriangle_discrepancy_snd`.

## Source correspondence

* `galer.tex`, §3 (lines 144–153): `L2Icc`, `L2ProdIcc`,
  `inner_l2ProdIcc_eq`, `legendreOrthonormalPoly`, `shiftedLegendreFun`,
  `intervalIntegral_shiftedLegendreFun_mul`, `shiftedLegendreBasis`, `shiftedLegendreProdBasis`,
  `toL2Icc_sum_mul_shiftedLegendreFun`.
* `galer.tex`, §4, Remark 4.1 (`\label{gass}`, lines 385–405):
  `gaussLegendreNode`, `gaussLegendreWeight`, `shiftedGaussNode`, `shiftedGaussQuadSingle`,
  `intervalIntegral_eval_eq_shiftedGaussQuadSingle`, `shiftedGaussQuadTriangle`,
  `iteratedIntervalIntegral_mvEval_eq_shiftedGaussQuadTriangle`.

## Formalization Notes

* In `arXiv:1212.3802v1`, §4, Remark 4.1 (`\label{gass}`, lines 393 and 399), the displayed
  quadrature formulas on `[0, T]` and on `0 ≤ s ≤ t ≤ T` omit the affine Jacobian factors `T / 2`
  and `(T / 2) * (t_i / 2)` (`t_i = T x_i / 2 + T / 2`), and line 399 writes the inner node with
  the outer index `x_i` instead of `x_j`. `printedGaussTriangleRHS_discrepancy_const_one` and
  `jacobianRestoredDiagonalGaussTriangle_discrepancy_snd` certify both discrepancies, while
  `shiftedGaussQuadSingle` and `shiftedGaussQuadTriangle` provide the exact repaired formulas.
-/

public section

open Finset MeasureTheory Polynomial
open scoped InnerProductSpace

namespace Papers.arxiv_1212_3802

/-! ### 1. Canonical `L²([0, T])` and `(L²([0, T]))²` Hilbert Spaces -/

/-- The canonical real Hilbert space `L²([0, T])` on `Set.Icc 0 T`. -/
abbrev L2Icc (T : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) T))

/-- The canonical product real Hilbert space `(L²([0, T]))²` with `ℓ²` product norm. -/
abbrev L2ProdIcc (T : ℝ) : Type := WithLp 2 (L2Icc T × L2Icc T)

/-- Sum formula for the inner product on `L2ProdIcc T = (L²([0, T]))²`. -/
@[simp] theorem inner_l2ProdIcc_eq {T : ℝ} (u v : L2ProdIcc T) :
    inner ℝ u v = inner ℝ u.fst v.fst + inner ℝ u.snd v.snd := by rfl

private instance instIsFiniteMeasureRestrictIcc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Icc a b)) := by
  have : Fact (volume (Set.Icc a b) < ⊤) := ⟨by simp [Real.volume_Icc]⟩; infer_instance

/-- Every real-valued function continuous on `Set.Icc 0 T` belongs to `L²([0, T])`. -/
theorem continuousOnMemLpL2 {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hC t ht

/-- Canonical embedding of a function continuous on `Set.Icc 0 T` into `L2Icc T`. -/
noncomputable def toL2Icc {T : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 T)) : L2Icc T :=
  (continuousOnMemLpL2 hf).toLp f

/-- Definitional characterization of `toL2Icc`. -/
theorem toL2Icc_def {T : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 T)) :
    toL2Icc f hf = (continuousOnMemLpL2 hf).toLp f := by rfl

/-- Almost-everywhere representative characterization of `toL2Icc f hf` on `Set.Icc 0 T`. -/
theorem coeFn_toL2Icc {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) :
    (toL2Icc f hf : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 T)] f :=
  (continuousOnMemLpL2 hf).coeFn_toLp

@[simp] theorem toL2Icc_zero (T : ℝ) :
    toL2Icc (fun _ : ℝ ↦ (0 : ℝ)) (continuousOn_const : ContinuousOn _ (Set.Icc 0 T)) = 0 :=
  Lp.eq_zero_iff_ae_eq_zero.mpr (coeFn_toL2Icc continuousOn_const)

/-- Pointwise agreement on `Set.Icc 0 T` implies equality of `toL2Icc` classes. -/
theorem toL2Icc_congr {T : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T)) (hfg : Set.EqOn f g (Set.Icc 0 T)) :
    toL2Icc f hf = toL2Icc g hg := by
  rw [Lp.ext_iff]
  refine (coeFn_toL2Icc hf).trans (Filter.EventuallyEq.trans ?_ (coeFn_toL2Icc hg).symm)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using hfg ht

theorem toL2Icc_add {T : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    toL2Icc (fun t ↦ f t + g t) (hf.add hg) = toL2Icc f hf + toL2Icc g hg :=
  MemLp.toLp_add (continuousOnMemLpL2 hf) (continuousOnMemLpL2 hg)

theorem toL2Icc_sub {T : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T))
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    toL2Icc (fun t ↦ f t - g t) (hf.sub hg) = toL2Icc f hf - toL2Icc g hg :=
  MemLp.toLp_sub (continuousOnMemLpL2 hf) (continuousOnMemLpL2 hg)

theorem toL2Icc_smul {T : ℝ} (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 T)) :
    toL2Icc (fun t ↦ c * f t) (continuousOn_const.mul hf) = c • toL2Icc f hf :=
  MemLp.toLp_const_smul c (continuousOnMemLpL2 hf)

private lemma continuousOn_finset_sum_Icc {ι : Type*} {T : ℝ} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Icc 0 T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- Pointwise finite sums of functions continuous on `Set.Icc 0 T` remain continuous there. -/
theorem continuousOn_sum_fin {T : ℝ} {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i : Fin n, ContinuousOn (f i) (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ ∑ i : Fin n, f i t) (Set.Icc 0 T) :=
  continuousOn_finset_sum_Icc Finset.univ fun i _ ↦ hf i

/-- Embedding a finite sum of continuous functions into `L2Icc T` commutes with summation. -/
theorem toL2Icc_sum_fin {T : ℝ} {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i : Fin n, ContinuousOn (f i) (Set.Icc 0 T))
    (hsum : ContinuousOn (fun t ↦ ∑ i : Fin n, f i t) (Set.Icc 0 T) := continuousOn_sum_fin hf) :
    toL2Icc (fun t ↦ ∑ i : Fin n, f i t) hsum = ∑ i : Fin n, toL2Icc (f i) (hf i) := by
  suffices ∀ (s : Finset (Fin n)) (hs : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Icc 0 T)),
      toL2Icc (fun t ↦ ∑ i ∈ s, f i t) hs = ∑ i ∈ s, toL2Icc (f i) (hf i) from
    this Finset.univ hsum
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro hs; rw [Finset.sum_empty, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [coeFn_toL2Icc hs] with t ht using by simpa using ht
  | @insert a s ha ih =>
    intro hs
    have hfs : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Icc 0 T) :=
      continuousOn_finset_sum_Icc s fun i _ ↦ hf i
    have hadd : ContinuousOn (fun t ↦ f a t + ∑ i ∈ s, f i t) (Set.Icc 0 T) := (hf a).add hfs
    rw [toL2Icc_congr hs hadd (fun _ _ ↦ Finset.sum_insert ha), toL2Icc_add (hf a) hfs, ih hfs,
      Finset.sum_insert ha]

/-- For `0 ≤ T`, `⟪toL2Icc f, toL2Icc g⟫ = ∫ t in 0..T, f t * g t`. -/
theorem inner_toL2Icc_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T)) :
    inner ℝ (toL2Icc f hf) (toL2Icc g hg) = ∫ t in (0 : ℝ)..T, f t * g t := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hT,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toL2Icc hf, coeFn_toL2Icc hg] with t hft hgt
  rw [hft, hgt, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

/-- For `0 < T`, two continuous functions on `[0, T]` with the same `L²([0, T])` class agree at
every point of `Set.Icc 0 T`. -/
theorem toL2Icc_inj_on_continuousOn {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (heq : toL2Icc f hf = toL2Icc g hg) : Set.EqOn f g (Set.Icc 0 T) :=
  Measure.eqOn_Icc_of_ae_eq volume hT.ne
    ((coeFn_toL2Icc hf).symm.trans ((Lp.ext_iff.mp heq).trans (coeFn_toL2Icc hg))) hf hg

/-- Exact equality characterization for continuous functions in `L2Icc T` when `0 < T`. -/
theorem toL2Icc_eq_iff_eqOn {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T)) :
    toL2Icc f hf = toL2Icc g hg ↔ Set.EqOn f g (Set.Icc 0 T) :=
  ⟨toL2Icc_inj_on_continuousOn hT hf hg, toL2Icc_congr hf hg⟩

/-- `L2Icc T` is nontrivial whenever `0 < T`. -/
theorem nontrivial_l2Icc {T : ℝ} (hT : 0 < T) : Nontrivial (L2Icc T) := by
  refine ⟨toL2Icc (fun _ ↦ (0 : ℝ)) continuousOn_const,
    toL2Icc (fun _ ↦ (1 : ℝ)) continuousOn_const, fun heq ↦ ?_⟩
  have h01 := toL2Icc_inj_on_continuousOn hT continuousOn_const continuousOn_const heq
    ⟨le_rfl, hT.le⟩
  norm_num at h01

/-- `L2ProdIcc T` is nontrivial whenever `0 < T`. -/
theorem nontrivial_l2ProdIcc {T : ℝ} (hT : 0 < T) : Nontrivial (L2ProdIcc T) := by
  let _ := nontrivial_l2Icc hT
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (L2Icc T)
  exact ⟨WithLp.toLp 2 (x, 0), WithLp.toLp 2 (y, 0), fun heq ↦ hxy (congrArg WithLp.fst heq)⟩

/-! ### 2. Orthonormal Legendre and Shifted Legendre Hilbert Bases on `[0, T]` and `[0, T]²` -/

private lemma intervalIntegral_zero_to_eq_half_mul (T : ℝ) (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..T, f t = (T / 2) * ∫ x in (-1 : ℝ)..1, f (T * x / 2 + T / 2) := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a := -1) (b := 1) f (T / 2) (T / 2)
  rw [show T / 2 * (-1 : ℝ) + T / 2 = 0 by ring, show T / 2 * (1 : ℝ) + T / 2 = T by ring,
    smul_eq_mul] at h
  exact h.symm.trans
    (congrArg (T / 2 * ·) (intervalIntegral.integral_congr fun _ _ ↦ congrArg f (by ring)))

private lemma jacobiWeight_zero_zero (x : ℝ) : Polynomial.jacobiWeight 0 0 x = 1 := by
  simp [Polynomial.jacobiWeight_def]

/-- The `i`-th orthonormal Legendre polynomial on `[-1, 1]` (`orthonormalJacobiPoly 0 0 i`). -/
noncomputable def legendreOrthonormalPoly (i : ℕ) : ℝ[X] := Polynomial.orthonormalJacobiPoly 0 0 i

/-- Definitional unfolding of `legendreOrthonormalPoly`. -/
theorem legendreOrthonormalPoly_def (i : ℕ) :
    legendreOrthonormalPoly i = Polynomial.orthonormalJacobiPoly 0 0 i := by rfl

@[simp] theorem legendreOrthonormalPoly_zero :
    legendreOrthonormalPoly 0 = Polynomial.C (Real.sqrt 2)⁻¹ :=
  Polynomial.orthonormalJacobiPoly_legendre_zero

theorem degree_legendreOrthonormalPoly (i : ℕ) :
    (legendreOrthonormalPoly i).degree = (i : WithBot ℕ) :=
  Polynomial.degree_orthonormalJacobiPoly (by norm_num) (by norm_num) i

theorem natDegree_legendreOrthonormalPoly (i : ℕ) : (legendreOrthonormalPoly i).natDegree = i :=
  Polynomial.natDegree_orthonormalJacobiPoly (by norm_num) (by norm_num) i

theorem legendreOrthonormalPoly_ne_zero (i : ℕ) : legendreOrthonormalPoly i ≠ 0 :=
  Polynomial.orthonormalJacobiPoly_ne_zero (by norm_num) (by norm_num) i

/-- Interval-integral orthonormality of `legendreOrthonormalPoly` on `[-1, 1]`. -/
theorem intervalIntegral_legendreOrthonormalPoly_mul (i j : ℕ) :
    ∫ x in (-1 : ℝ)..1,
        (legendreOrthonormalPoly i).eval x * (legendreOrthonormalPoly j).eval x =
      if i = j then 1 else 0 := by
  have h := Polynomial.integral_orthonormalJacobiPoly_mul_intervalIntegral
    (α := 0) (β := 0) (by norm_num) (by norm_num) i j
  simpa [legendreOrthonormalPoly_def, jacobiWeight_zero_zero] using h

/-- The `i`-th orthonormal shifted Legendre function `√(2 / T) * V_i((2s - T) / T)` on `[0, T]`. -/
noncomputable def shiftedLegendreFun (T : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (2 / T) * (legendreOrthonormalPoly i).eval ((2 * s - T) / T)

/-- Definitional unfolding of `shiftedLegendreFun`. -/
theorem shiftedLegendreFun_def (T : ℝ) (i : ℕ) (s : ℝ) :
    shiftedLegendreFun T i s =
      Real.sqrt (2 / T) * (legendreOrthonormalPoly i).eval ((2 * s - T) / T) := by rfl

/-- Continuity of `shiftedLegendreFun T i` on `ℝ`. -/
theorem continuous_shiftedLegendreFun (T : ℝ) (i : ℕ) : Continuous (shiftedLegendreFun T i) :=
  continuous_const.mul ((legendreOrthonormalPoly i).continuous.comp
    (((continuous_const.mul continuous_id).sub continuous_const).div_const T))

/-- Explicit constant value of `shiftedLegendreFun T 0` for `0 < T`. -/
theorem shiftedLegendreFun_zero {T : ℝ} (_hT : 0 < T) (s : ℝ) :
    shiftedLegendreFun T 0 s = Real.sqrt (1 / T) := by
  rw [shiftedLegendreFun_def, legendreOrthonormalPoly_zero, eval_C,
    Real.sqrt_div zero_le_two T, Real.sqrt_div zero_le_one T, Real.sqrt_one]
  field_simp [(Real.sqrt_pos.mpr two_pos).ne']

private noncomputable def shiftedLegendrePoly (T : ℝ) (i : ℕ) : ℝ[X] :=
  Polynomial.C (Real.sqrt (2 / T)) *
    (legendreOrthonormalPoly i).comp (Polynomial.C (2 / T) * Polynomial.X - 1)

private theorem eval_shiftedLegendrePoly {T : ℝ} (hT : T ≠ 0) (i : ℕ) (s : ℝ) :
    (shiftedLegendrePoly T i).eval s = shiftedLegendreFun T i s := by
  rw [shiftedLegendrePoly, shiftedLegendreFun_def]
  simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_one]
  exact congrArg (Real.sqrt (2 / T) * (legendreOrthonormalPoly i).eval ·) (by field_simp [hT])

private theorem degree_shiftedLegendrePoly {T : ℝ} (hT : 0 < T) (i : ℕ) :
    (shiftedLegendrePoly T i).degree = (i : WithBot ℕ) := by
  have hc : Real.sqrt (2 / T) ≠ 0 := (Real.sqrt_pos.mpr (div_pos two_pos hT)).ne'
  have ha : (2 / T : ℝ) ≠ 0 := (div_pos two_pos hT).ne'
  let L : ℝ[X] := Polynomial.C (2 / T) * Polynomial.X - 1
  have hlin_nd : L.natDegree = 1 := le_antisymm
    ((Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp)))
    (Polynomial.le_natDegree_of_ne_zero (by simpa [L, Polynomial.coeff_one] using ha))
  have hcomp_ne : (legendreOrthonormalPoly i).comp L ≠ 0 := fun h0 ↦ by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [legendreOrthonormalPoly_zero, Polynomial.C_comp] at h0
      exact (inv_ne_zero (Real.sqrt_pos.mpr two_pos).ne') (Polynomial.C_eq_zero.mp h0)
    · have hnd := Polynomial.natDegree_comp (p := legendreOrthonormalPoly i) (q := L)
      rw [h0, Polynomial.natDegree_zero, natDegree_legendreOrthonormalPoly, hlin_nd, mul_one] at hnd
      exact hi hnd.symm
  rw [shiftedLegendrePoly,
    Polynomial.degree_eq_natDegree (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hcomp_ne),
    Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp,
    natDegree_legendreOrthonormalPoly, hlin_nd, mul_one]

/-- Interval-integral orthonormality of `shiftedLegendreFun` on `[0, T]` for `0 < T`. -/
theorem intervalIntegral_shiftedLegendreFun_mul {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    ∫ s in (0 : ℝ)..T, shiftedLegendreFun T i s * shiftedLegendreFun T j s =
      if i = j then 1 else 0 := by
  rw [intervalIntegral_zero_to_eq_half_mul]
  have hcongr : (fun x : ℝ ↦ shiftedLegendreFun T i (T * x / 2 + T / 2) *
        shiftedLegendreFun T j (T * x / 2 + T / 2)) =
      fun x : ℝ ↦ (2 / T) *
        ((legendreOrthonormalPoly i).eval x * (legendreOrthonormalPoly j).eval x) := by
    ext x; simp only [shiftedLegendreFun_def]
    have hx : (2 * (T * x / 2 + T / 2) - T) / T = x := by field_simp [hT.ne']; ring
    have hsq := Real.mul_self_sqrt (div_pos two_pos hT).le
    rw [hx]
    linear_combination ((legendreOrthonormalPoly i).eval x *
      (legendreOrthonormalPoly j).eval x) * hsq
  have hcancel : T / 2 * (2 / T) = 1 := by field_simp [hT.ne']
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral_legendreOrthonormalPoly_mul,
    ← mul_assoc, hcancel, one_mul]

private noncomputable def shiftedLegendreVec {T : ℝ} (_hT : 0 < T) (i : ℕ) : L2Icc T :=
  toL2Icc (shiftedLegendreFun T i) (continuous_shiftedLegendreFun T i).continuousOn

private theorem orthonormal_shiftedLegendreVec {T : ℝ} (hT : 0 < T) :
    Orthonormal ℝ (shiftedLegendreVec hT) :=
  orthonormal_iff_ite.mpr fun i j ↦ (inner_toL2Icc_eq_intervalIntegral hT.le _ _).trans
    (intervalIntegral_shiftedLegendreFun_mul hT i j)

private theorem orthogonal_span_shiftedLegendreVec_eq_bot {T : ℝ} (hT : 0 < T) :
    (Submodule.span ℝ (Set.range (shiftedLegendreVec hT)))ᗮ = ⊥ := by
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) T)
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν :=
    ⟨1, one_pos, (continuousOnMemLpL2
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).continuousOn).integrable
      (by norm_num)⟩
  let hseq : Polynomial.Sequence ℝ := ⟨shiftedLegendrePoly T, degree_shiftedLegendrePoly hT⟩
  have hspan : Submodule.span ℝ (Set.range (shiftedLegendrePoly T)) = ⊤ :=
    Polynomial.Sequence.span hseq fun i ↦
      isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.Sequence.ne_zero _ i))
  rw [Submodule.eq_bot_iff]; intro G hG
  have hGmem : MemLp (⇑G) 2 ν := Lp.memLp G
  have hint : ∀ q : ℝ[X], Integrable (fun s : ℝ ↦ q.eval s * G s) ν := fun q ↦ by
    simpa only [Pi.mul_def, Algebra.algebraMap_self, RingHom.id_apply] using
      (TauCeti.memLp_two_algebraMap_eval (𝕜 := ℝ) hexp q).integrable_mul hGmem
  let F : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun q ↦ ∫ s, q.eval s * G s ∂ν
      map_add' := fun a b ↦ by
        rw [← integral_add (hint a) (hint b)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [add_mul])
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
          simp [Algebra.smul_def, mul_assoc]) }
  have hF : F = 0 := (Submodule.linearMap_eq_zero_iff_of_span_eq_top F hspan).mpr <| by
    rintro ⟨_, i, rfl⟩
    have h0 := (Submodule.mem_orthogonal _ _).mp hG _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [MeasureTheory.L2.inner_def] at h0
    refine Eq.trans (integral_congr_ae ?_) h0
    filter_upwards [coeFn_toL2Icc (continuous_shiftedLegendreFun T i).continuousOn] with s hs
    change (shiftedLegendrePoly T i).eval s * G s = inner ℝ (shiftedLegendreVec hT i s) (G s)
    rw [shiftedLegendreVec, hs, eval_shiftedLegendrePoly hT.ne', RCLike.inner_apply,
      RCLike.conj_to_real, mul_comm]
  have hmom : ∀ n : ℕ, ∫ s, (algebraMap ℝ ℝ s) ^ n * G s ∂ν = 0 := fun n ↦ by
    simpa [F] using LinearMap.congr_fun hF (Polynomial.X ^ n)
  exact Lp.eq_zero_iff_ae_eq_zero.mpr
    (TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp hGmem hmom)

/-- **Shifted Legendre Hilbert basis of `L²([0, T])`** for `0 < T`. -/
noncomputable def shiftedLegendreBasis {T : ℝ} (hT : 0 < T) : HilbertBasis ℕ ℝ (L2Icc T) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_shiftedLegendreVec hT) (orthogonal_span_shiftedLegendreVec_eq_bot hT)

/-- Exact identification of `shiftedLegendreBasis hT i` with `toL2Icc (shiftedLegendreFun T i)`. -/
theorem shiftedLegendreBasis_eq_toL2Icc {T : ℝ} (hT : 0 < T) (i : ℕ) :
    shiftedLegendreBasis hT i =
      toL2Icc (shiftedLegendreFun T i) (continuous_shiftedLegendreFun T i).continuousOn :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- Almost-everywhere representative of `shiftedLegendreBasis hT i` on `Set.Icc 0 T`. -/
theorem coeFn_shiftedLegendreBasis {T : ℝ} (hT : 0 < T) (i : ℕ) :
    (shiftedLegendreBasis hT i : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 T)]
      shiftedLegendreFun T i :=
  (shiftedLegendreBasis_eq_toL2Icc hT i) ▸
    coeFn_toL2Icc (continuous_shiftedLegendreFun T i).continuousOn

/-- Orthonormality of `shiftedLegendreBasis hT` in `L2Icc T`. -/
theorem inner_shiftedLegendreBasis {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    inner ℝ (shiftedLegendreBasis hT i) (shiftedLegendreBasis hT j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (shiftedLegendreBasis hT).orthonormal i j

/-- Inner product of an embedded continuous function against `shiftedLegendreBasis hT i`. -/
theorem inner_toL2Icc_shiftedLegendreBasis {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (i : ℕ) :
    inner ℝ (toL2Icc f hf) (shiftedLegendreBasis hT i) =
      ∫ s in (0 : ℝ)..T, f s * shiftedLegendreFun T i s := by
  rw [shiftedLegendreBasis_eq_toL2Icc, inner_toL2Icc_eq_intervalIntegral hT.le]

/-- Embedding a finite shifted Legendre expansion matches its linear combination in
`shiftedLegendreBasis hT`. -/
theorem toL2Icc_sum_mul_shiftedLegendreFun {T : ℝ} (hT : 0 < T) {n : ℕ} (c : Fin n → ℝ)
    (hcont : ContinuousOn (fun s ↦ ∑ i : Fin n, c i * shiftedLegendreFun T i s) (Set.Icc 0 T) :=
      continuousOn_sum_fin fun i ↦
        continuousOn_const.mul (continuous_shiftedLegendreFun T i).continuousOn) :
    toL2Icc (fun s ↦ ∑ i : Fin n, c i * shiftedLegendreFun T i s) hcont =
      ∑ i : Fin n, c i • shiftedLegendreBasis hT i := by
  rw [toL2Icc_sum_fin (f := fun i s ↦ c i * shiftedLegendreFun T i s)
    (fun i ↦ continuousOn_const.mul (continuous_shiftedLegendreFun T i).continuousOn) hcont]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toL2Icc_smul, shiftedLegendreBasis_eq_toL2Icc]

private noncomputable def shiftedLegendreProdVec {T : ℝ} (hT : 0 < T) (k : ℕ) : L2ProdIcc T :=
  if k % 2 = 0 then WithLp.toLp 2 (shiftedLegendreBasis hT (k / 2), 0)
  else WithLp.toLp 2 (0, shiftedLegendreBasis hT (k / 2))

private lemma shiftedLegendreProdVec_two_mul {T : ℝ} (hT : 0 < T) (i : ℕ) :
    shiftedLegendreProdVec hT (2 * i) = WithLp.toLp 2 (shiftedLegendreBasis hT i, 0) := by
  simp [shiftedLegendreProdVec]

private lemma shiftedLegendreProdVec_two_mul_add_one {T : ℝ} (hT : 0 < T) (i : ℕ) :
    shiftedLegendreProdVec hT (2 * i + 1) = WithLp.toLp 2 (0, shiftedLegendreBasis hT i) := by
  simp [shiftedLegendreProdVec, show (2 * i + 1) % 2 = 1 by omega,
    show (2 * i + 1) / 2 = i by omega]

private theorem orthonormal_shiftedLegendreProdVec {T : ℝ} (hT : 0 < T) :
    Orthonormal ℝ (shiftedLegendreProdVec hT) := by
  rw [orthonormal_iff_ite]; intro m n
  by_cases hm : m % 2 = 0 <;> by_cases hn : n % 2 = 0
  · simp only [shiftedLegendreProdVec, hm, hn, ↓reduceIte, inner_l2ProdIcc_eq, WithLp.toLp_fst,
      WithLp.toLp_snd, inner_zero_right, add_zero, inner_shiftedLegendreBasis hT]
    simp [show m / 2 = n / 2 ↔ m = n from ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩]
  · simp [shiftedLegendreProdVec, hm, hn, show m ≠ n by omega]
  · simp [shiftedLegendreProdVec, hm, hn, show m ≠ n by omega]
  · simp only [shiftedLegendreProdVec, hm, hn, ↓reduceIte, inner_l2ProdIcc_eq, WithLp.toLp_fst,
      WithLp.toLp_snd, inner_zero_right, zero_add, inner_shiftedLegendreBasis hT]
    simp [show m / 2 = n / 2 ↔ m = n from ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩]

private theorem orthogonal_span_shiftedLegendreProdVec_eq_bot {T : ℝ} (hT : 0 < T) :
    (Submodule.span ℝ (Set.range (shiftedLegendreProdVec hT)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hfst : u.fst = 0 := (shiftedLegendreBasis hT).repr.injective <| by
    ext i
    rw [(shiftedLegendreBasis hT).repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have h0 := (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨2 * i, rfl⟩)
    rwa [shiftedLegendreProdVec_two_mul, inner_l2ProdIcc_eq, WithLp.toLp_fst, WithLp.toLp_snd,
      inner_zero_left, add_zero] at h0
  have hsnd : u.snd = 0 := (shiftedLegendreBasis hT).repr.injective <| by
    ext i
    rw [(shiftedLegendreBasis hT).repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have h0 := (Submodule.mem_orthogonal _ _).mp hu _ (Submodule.subset_span ⟨2 * i + 1, rfl⟩)
    rwa [shiftedLegendreProdVec_two_mul_add_one, inner_l2ProdIcc_eq, WithLp.toLp_fst,
      WithLp.toLp_snd, inner_zero_left, zero_add] at h0
  exact (WithLp.linearEquiv 2 ℝ (L2Icc T × L2Icc T)).injective (Prod.ext hfst hsnd)

/-- **Interleaved Shifted Legendre Hilbert basis of `(L²([0, T]))²`**, mapping `2 * i` to
`(V_{T, i}, 0)` and `2 * i + 1` to `(0, V_{T, i})`. -/
noncomputable def shiftedLegendreProdBasis {T : ℝ} (hT : 0 < T) :
    HilbertBasis ℕ ℝ (L2ProdIcc T) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_shiftedLegendreProdVec hT) (orthogonal_span_shiftedLegendreProdVec_eq_bot hT)

/-- Even indices `2 * i` of `shiftedLegendreProdBasis` give `(shiftedLegendreBasis hT i, 0)`. -/
theorem shiftedLegendreProdBasis_two_mul {T : ℝ} (hT : 0 < T) (i : ℕ) :
    shiftedLegendreProdBasis hT (2 * i) = WithLp.toLp 2 (shiftedLegendreBasis hT i, 0) :=
  (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (2 * i)).trans
    (shiftedLegendreProdVec_two_mul hT i)

/-- Odd indices `2 * i + 1` of `shiftedLegendreProdBasis` give `(0, shiftedLegendreBasis hT i)`. -/
theorem shiftedLegendreProdBasis_two_mul_add_one {T : ℝ} (hT : 0 < T) (i : ℕ) :
    shiftedLegendreProdBasis hT (2 * i + 1) = WithLp.toLp 2 (0, shiftedLegendreBasis hT i) :=
  (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (2 * i + 1)).trans
    (shiftedLegendreProdVec_two_mul_add_one hT i)

/-! ### 3. Gauss–Legendre Quadrature on `[0, T]` and Iterated Triangle `𝔻` -/

/-- The `i`-th `n`-point Gauss–Legendre quadrature node on `(-1, 1)`. -/
noncomputable def gaussLegendreNode (n : ℕ) (i : Fin n) : ℝ := Polynomial.jacobiZero 0 0 n i

/-- Definitional unfolding of `gaussLegendreNode`. -/
theorem gaussLegendreNode_def (n : ℕ) (i : Fin n) :
    gaussLegendreNode n i = Polynomial.jacobiZero 0 0 n i := by rfl

/-- Every Gauss–Legendre node lies strictly inside `(-1, 1)`. -/
theorem gaussLegendreNode_mem_Ioo (n : ℕ) (i : Fin n) :
    gaussLegendreNode n i ∈ Set.Ioo (-1 : ℝ) 1 :=
  Polynomial.jacobiZero_mem_Ioo (by norm_num) (by norm_num) n i

/-- The Gauss–Legendre nodes are strictly increasing in `i : Fin n`. -/
theorem strictMono_gaussLegendreNode (n : ℕ) : StrictMono (gaussLegendreNode n) :=
  Polynomial.strictMono_jacobiZero (by norm_num) (by norm_num) n

/-- Every `gaussLegendreNode n i` is a root of `legendreOrthonormalPoly n`. -/
@[simp]
theorem eval_legendreOrthonormalPoly_gaussLegendreNode (n : ℕ) (i : Fin n) :
    (legendreOrthonormalPoly n).eval (gaussLegendreNode n i) = 0 := by
  rw [legendreOrthonormalPoly_def, Polynomial.orthonormalJacobiPoly_def, eval_mul, eval_C,
    gaussLegendreNode_def, Polynomial.eval_jacobiZero (by norm_num) (by norm_num) n i, mul_zero]

@[simp] theorem gaussLegendreNode_one_zero : gaussLegendreNode 1 0 = 0 :=
  Polynomial.jacobiZero_legendre_one.1

/-- The `i`-th `n`-point Gauss–Legendre quadrature weight on `[-1, 1]`. -/
noncomputable def gaussLegendreWeight (n : ℕ) (i : Fin n) : ℝ :=
  Polynomial.gaussJacobiWeight 0 0 n i

/-- Definitional unfolding of `gaussLegendreWeight`. -/
theorem gaussLegendreWeight_def (n : ℕ) (i : Fin n) :
    gaussLegendreWeight n i = Polynomial.gaussJacobiWeight 0 0 n i := by rfl

/-- Strict positivity of every Gauss–Legendre quadrature weight. -/
theorem gaussLegendreWeight_pos (n : ℕ) (i : Fin n) : 0 < gaussLegendreWeight n i :=
  Polynomial.gaussJacobiWeight_pos (by norm_num) (by norm_num) n i

/-- The sum of the `n` Gauss–Legendre weights on `[-1, 1]` equals `2` for `0 < n`. -/
theorem sum_gaussLegendreWeight {n : ℕ} (hn : 0 < n) :
    ∑ i : Fin n, gaussLegendreWeight n i = 2 := by
  simp_rw [gaussLegendreWeight_def]
  have h := Polynomial.sum_gaussJacobiWeight (α := 0) (β := 0) (by norm_num) (by norm_num) hn
  rw [Polynomial.jacobiNormSq_zero_zero] at h; norm_num at h; exact h

@[simp] theorem gaussLegendreWeight_one_zero : gaussLegendreWeight 1 0 = 2 :=
  Polynomial.gaussJacobiWeight_legendre_one

/-- Classical `n`-point Gauss–Legendre exactness on `[-1, 1]` for polynomials of degree `< 2n`. -/
theorem integral_eq_sum_gaussLegendreWeight (n : ℕ) {p : ℝ[X]} (hp : p.degree < (2 * n : ℕ)) :
    ∫ x in (-1 : ℝ)..1, p.eval x =
      ∑ i : Fin n, gaussLegendreWeight n i * p.eval (gaussLegendreNode n i) := by
  have h := Polynomial.integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight
    (α := 0) (β := 0) (by norm_num) (by norm_num) n hp
  simpa [jacobiWeight_zero_zero, gaussLegendreWeight_def, gaussLegendreNode_def] using h

/-- The `i`-th `n`-point Gauss–Legendre node shifted to `(0, T)`: `T * x_i / 2 + T / 2`. -/
noncomputable def shiftedGaussNode (T : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  T * gaussLegendreNode n i / 2 + T / 2

/-- Definitional unfolding of `shiftedGaussNode`. -/
theorem shiftedGaussNode_def (T : ℝ) (n : ℕ) (i : Fin n) :
    shiftedGaussNode T n i = T * gaussLegendreNode n i / 2 + T / 2 := by rfl

/-- Multiplicative scaling identity `shiftedGaussNode T n i = T * shiftedGaussNode 1 n i`. -/
theorem shiftedGaussNode_eq_mul_one (T : ℝ) (n : ℕ) (i : Fin n) :
    shiftedGaussNode T n i = T * shiftedGaussNode 1 n i := by
  simp only [shiftedGaussNode_def]; ring

/-- For `0 < T`, every shifted Gauss–Legendre node lies strictly inside `(0, T)`. -/
theorem shiftedGaussNode_mem_Ioo {T : ℝ} (hT : 0 < T) (n : ℕ) (i : Fin n) :
    shiftedGaussNode T n i ∈ Set.Ioo (0 : ℝ) T := by
  have hx := gaussLegendreNode_mem_Ioo n i
  rw [shiftedGaussNode_def]; exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

/-- For `0 < T`, the shifted Gauss–Legendre nodes are strictly increasing in `i : Fin n`. -/
theorem strictMono_shiftedGaussNode {T : ℝ} (hT : 0 < T) (n : ℕ) :
    StrictMono (shiftedGaussNode T n) := fun _ _ hij ↦ by
  have hlt := strictMono_gaussLegendreNode n hij
  simp only [shiftedGaussNode_def]; nlinarith

/-- For `0 < T`, `shiftedGaussNode T n i` is a root of `shiftedLegendreFun T n`. -/
@[simp] theorem eval_shiftedLegendreFun_shiftedGaussNode {T : ℝ} (hT : 0 < T) (n : ℕ) (i : Fin n) :
    shiftedLegendreFun T n (shiftedGaussNode T n i) = 0 := by
  rw [shiftedLegendreFun_def, shiftedGaussNode_def]
  have hx : (2 * (T * gaussLegendreNode n i / 2 + T / 2) - T) / T = gaussLegendreNode n i := by
    field_simp [hT.ne']; ring
  rw [hx, eval_legendreOrthonormalPoly_gaussLegendreNode, mul_zero]

/-- **Repaired `n`-point Gauss–Legendre quadrature rule on `[0, T]`** with Jacobian `T / 2`. -/
noncomputable def shiftedGaussQuadSingle (T : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (T / 2) * ∑ i : Fin n, gaussLegendreWeight n i * f (shiftedGaussNode T n i)

/-- Definitional unfolding of `shiftedGaussQuadSingle`. -/
theorem shiftedGaussQuadSingle_def (T : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    shiftedGaussQuadSingle T n f =
      (T / 2) * ∑ i : Fin n, gaussLegendreWeight n i * f (shiftedGaussNode T n i) := by rfl

theorem shiftedGaussQuadSingle_finsetSum {ι : Type*} (T : ℝ) (n : ℕ) (s : Finset ι)
    (f : ι → ℝ → ℝ) :
    shiftedGaussQuadSingle T n (fun t ↦ ∑ k ∈ s, f k t) =
      ∑ k ∈ s, shiftedGaussQuadSingle T n (f k) := by
  simp only [shiftedGaussQuadSingle_def, mul_sum]; rw [Finset.sum_comm]

/-- **Exactness of `shiftedGaussQuadSingle` on `[0, T]`** for polynomials of degree `< 2 * n`. -/
theorem intervalIntegral_eval_eq_shiftedGaussQuadSingle (T : ℝ) (n : ℕ) {p : ℝ[X]}
    (hp : p.degree < (2 * n : ℕ)) :
    ∫ t in (0 : ℝ)..T, p.eval t = shiftedGaussQuadSingle T n (fun t ↦ p.eval t) := by
  rw [intervalIntegral_zero_to_eq_half_mul, shiftedGaussQuadSingle_def]
  let q : ℝ[X] := p.comp (Polynomial.C (T / 2) * Polynomial.X + Polynomial.C (T / 2))
  have hq_deg : q.degree < (2 * n : ℕ) := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simpa [q] using hp
    · have hlin : (Polynomial.C (T / 2) * Polynomial.X + Polynomial.C (T / 2)).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have hq_nd : q.natDegree ≤ p.natDegree := by
        simpa only [q, Polynomial.natDegree_comp, mul_one] using
          Nat.mul_le_mul_left p.natDegree hlin
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact Polynomial.degree_le_natDegree.trans_lt ((WithBot.coe_le_coe.mpr hq_nd).trans_lt hp)
  have hev : (fun x : ℝ ↦ p.eval (T * x / 2 + T / 2)) = fun x : ℝ ↦ q.eval x :=
    funext fun _ ↦ by
      simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X]
      exact congrArg p.eval (by ring)
  rw [hev, integral_eq_sum_gaussLegendreWeight n hq_deg]
  exact congrArg (T / 2 * ·) (Finset.sum_congr rfl fun i _ ↦ by
    rw [← congrFun hev (gaussLegendreNode n i), ← shiftedGaussNode_def])

/-- Convenience `natDegree` form of `intervalIntegral_eval_eq_shiftedGaussQuadSingle`. -/
theorem intervalIntegral_eval_eq_shiftedGaussQuadSingle_of_natDegree_lt (T : ℝ) {n : ℕ}
    {p : ℝ[X]} (hp : p.natDegree < 2 * n) :
    ∫ t in (0 : ℝ)..T, p.eval t = shiftedGaussQuadSingle T n (fun t ↦ p.eval t) :=
  intervalIntegral_eval_eq_shiftedGaussQuadSingle T n
    (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hp))

/-- **Repaired iterated `n × n`-point Gauss–Legendre quadrature rule on the triangle**
`𝔻 = {(t, s) : 0 ≤ s ≤ t ≤ T}`, including `(T / 2) * (t_i / 2)` and inner index `j`. -/
noncomputable def shiftedGaussQuadTriangle (T : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (T / 2) * (shiftedGaussNode T n i / 2) *
    gaussLegendreWeight n i * gaussLegendreWeight n j *
    f (shiftedGaussNode T n i) (shiftedGaussNode (shiftedGaussNode T n i) n j)

/-- Definitional unfolding of `shiftedGaussQuadTriangle`. -/
theorem shiftedGaussQuadTriangle_def (T : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) :
    shiftedGaussQuadTriangle T n f =
      ∑ i : Fin n, ∑ j : Fin n, (T / 2) * (shiftedGaussNode T n i / 2) *
        gaussLegendreWeight n i * gaussLegendreWeight n j *
        f (shiftedGaussNode T n i) (shiftedGaussNode (shiftedGaussNode T n i) n j) := by rfl

/-- Iterated decomposition of `shiftedGaussQuadTriangle` via `shiftedGaussQuadSingle`. -/
theorem shiftedGaussQuadTriangle_eq_iterated_single (T : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) :
    shiftedGaussQuadTriangle T n f =
      shiftedGaussQuadSingle T n (fun t ↦ shiftedGaussQuadSingle t n (f t)) := by
  simp only [shiftedGaussQuadTriangle_def, shiftedGaussQuadSingle_def, mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma iteratedIntervalIntegral_monomial_eq_shiftedGaussQuadTriangle (T : ℝ) {n : ℕ}
    (c : ℝ) {a b : ℕ} (hab : a + b + 1 < 2 * n) :
    ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, c * t ^ a * s ^ b) =
      shiftedGaussQuadTriangle T n (fun t s ↦ c * t ^ a * s ^ b) := by
  have hinner : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, c * t ^ a * s ^ b =
      shiftedGaussQuadSingle t n (fun s ↦ c * t ^ a * s ^ b) := fun t ↦ by
    let q : ℝ[X] := Polynomial.C (c * t ^ a) * Polynomial.X ^ b
    have hq_deg : q.degree < (2 * n : ℕ) :=
      (Polynomial.degree_C_mul_X_pow_le b (c * t ^ a)).trans_lt
        (by exact_mod_cast (by omega : b < 2 * n))
    simpa [q] using intervalIntegral_eval_eq_shiftedGaussQuadSingle t n hq_deg
  let K : ℝ := ∑ j : Fin n, (1 / 2 : ℝ) * gaussLegendreWeight n j * c * (shiftedGaussNode 1 n j) ^ b
  let R : ℝ[X] := Polynomial.C K * Polynomial.X ^ (a + b + 1)
  have hR_eval : ∀ t : ℝ, shiftedGaussQuadSingle t n (fun s ↦ c * t ^ a * s ^ b) = R.eval t :=
    fun t ↦ by
      simp only [shiftedGaussQuadSingle_def, R, K, eval_mul, eval_C, eval_pow, eval_X, sum_mul,
        mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [shiftedGaussNode_eq_mul_one t n j, mul_pow]; ring
  have hR_deg : R.degree < (2 * n : ℕ) :=
    (Polynomial.degree_C_mul_X_pow_le (a + b + 1) K).trans_lt (by exact_mod_cast hab)
  calc
    ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, c * t ^ a * s ^ b) = ∫ t in (0 : ℝ)..T, R.eval t :=
      intervalIntegral.integral_congr fun t _ ↦ (hinner t).trans (hR_eval t)
    _ = shiftedGaussQuadSingle T n (fun t ↦ R.eval t) :=
      intervalIntegral_eval_eq_shiftedGaussQuadSingle T n hR_deg
    _ = shiftedGaussQuadSingle T n
          (fun t ↦ shiftedGaussQuadSingle t n (fun s ↦ c * t ^ a * s ^ b)) := by simp only [hR_eval]
    _ = shiftedGaussQuadTriangle T n (fun t s ↦ c * t ^ a * s ^ b) :=
      (shiftedGaussQuadTriangle_eq_iterated_single T n _).symm

/-- **Exactness of `shiftedGaussQuadTriangle` on `0 ≤ s ≤ t ≤ T`** for every bivariate polynomial
`p : MvPolynomial (Fin 2) ℝ` satisfying `p.totalDegree + 1 < 2 * n`. -/
theorem iteratedIntervalIntegral_mvEval_eq_shiftedGaussQuadTriangle (T : ℝ) (n : ℕ)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree + 1 < 2 * n) :
    ∫ t in (0 : ℝ)..T, (∫ s in (0 : ℝ)..t, MvPolynomial.eval ![t, s] p) =
      shiftedGaussQuadTriangle T n (fun t s ↦ MvPolynomial.eval ![t, s] p) := by
  classical
  have hp_eval : ∀ t s : ℝ, MvPolynomial.eval ![t, s] p =
      ∑ d ∈ p.support, p.coeff d * t ^ (d 0) * s ^ (d 1) := fun t s ↦ by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]; simp [mul_assoc]
  have hd_deg : ∀ d ∈ p.support, d 0 + d 1 + 1 < 2 * n := fun d hd ↦ by
    have hle : (d.sum fun _ e ↦ e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hle; omega
  have hinner_sum : ∀ t : ℝ, ∫ s in (0 : ℝ)..t, MvPolynomial.eval ![t, s] p =
      ∑ d ∈ p.support, ∫ s in (0 : ℝ)..t, p.coeff d * t ^ (d 0) * s ^ (d 1) := fun t ↦ by
    simp_rw [hp_eval t]
    exact intervalIntegral.integral_finsetSum fun d _ ↦
      (continuous_const.mul (continuous_pow (d 1))).intervalIntegrable 0 t
  have houter_int : ∀ d ∈ p.support,
      IntervalIntegrable (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, p.coeff d * t ^ (d 0) * s ^ (d 1))
        volume 0 T := fun d _ ↦ by
    have hfun : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, p.coeff d * t ^ (d 0) * s ^ (d 1)) =
        fun t : ℝ ↦ p.coeff d * t ^ (d 0) * (t ^ (d 1 + 1) / (d 1 + 1 : ℝ)) := funext fun _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
        sub_zero]
    rw [hfun]
    exact ((continuous_const.mul (continuous_pow (d 0))).mul
      ((continuous_pow (d 1 + 1)).div_const _)).intervalIntegrable 0 T
  simp_rw [hinner_sum]; rw [intervalIntegral.integral_finsetSum houter_int]
  simp only [hp_eval, shiftedGaussQuadTriangle_eq_iterated_single, shiftedGaussQuadSingle_finsetSum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← shiftedGaussQuadTriangle_eq_iterated_single]
  exact iteratedIntervalIntegral_monomial_eq_shiftedGaussQuadTriangle T (p.coeff d) (hd_deg d hd)

/-! ### 4. Literal Printed Quadrature Formulas and Discrepancy Counterexamples -/

/-- Literal printed triangular quadrature sum omitting `(T / 2) * (t_i / 2)` and using inner index
`i` instead of `j`. -/
noncomputable def printedGaussTriangleRHS (T : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, gaussLegendreWeight n i * gaussLegendreWeight n j *
    f (shiftedGaussNode T n i) (shiftedGaussNode (shiftedGaussNode T n i) n i)

/-- Definitional unfolding of `printedGaussTriangleRHS`. -/
theorem printedGaussTriangleRHS_def (T : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) :
    printedGaussTriangleRHS T n f =
      ∑ i : Fin n, ∑ j : Fin n, gaussLegendreWeight n i * gaussLegendreWeight n j *
        f (shiftedGaussNode T n i) (shiftedGaussNode (shiftedGaussNode T n i) n i) := by rfl

/-- **Discrepancy counterexample 1 (missing Jacobian `(T / 2) * (t_i / 2)`)**: at
`T = 1, n = 1, f = 1`, the exact triangle integral is `1 / 2`, whereas `printedGaussTriangleRHS`
evaluates to `4`. -/
theorem printedGaussTriangleRHS_discrepancy_const_one :
    (∫ t in (0 : ℝ)..1, ∫ _s in (0 : ℝ)..t, (1 : ℝ)) = 1 / 2 ∧
      printedGaussTriangleRHS 1 1 (fun _ _ ↦ (1 : ℝ)) = 4 ∧
      (∫ t in (0 : ℝ)..1, ∫ _s in (0 : ℝ)..t, (1 : ℝ)) ≠
        printedGaussTriangleRHS 1 1 (fun _ _ ↦ (1 : ℝ)) := by
  have hint : (∫ t in (0 : ℝ)..1, ∫ _s in (0 : ℝ)..t, (1 : ℝ)) = 1 / 2 := by
    have hp := iteratedIntervalIntegral_mvEval_eq_shiftedGaussQuadTriangle 1 1
      (p := (1 : MvPolynomial (Fin 2) ℝ)) (by simp)
    simp only [map_one, shiftedGaussQuadTriangle_def, Fin.sum_univ_one,
      gaussLegendreWeight_one_zero, shiftedGaussNode_def, gaussLegendreNode_one_zero] at hp
    linarith
  have hrhs : printedGaussTriangleRHS 1 1 (fun _ _ ↦ (1 : ℝ)) = 4 := by
    rw [printedGaussTriangleRHS_def, Fin.sum_univ_one]; simp; norm_num
  exact ⟨hint, hrhs, by rw [hint, hrhs]; norm_num⟩

/-- Triangular quadrature sum with the Jacobian factor `(T / 2) * (t_i / 2)` restored, but
retaining the printed inner node index `i` in place of `j`. -/
noncomputable def jacobianRestoredDiagonalGaussTriangle (T : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (T / 2) * (shiftedGaussNode T n i / 2) *
    gaussLegendreWeight n i * gaussLegendreWeight n j *
    f (shiftedGaussNode T n i) (shiftedGaussNode (shiftedGaussNode T n i) n i)

/-- Definitional unfolding of `jacobianRestoredDiagonalGaussTriangle`. -/
theorem jacobianRestoredDiagonalGaussTriangle_def (T : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) :
    jacobianRestoredDiagonalGaussTriangle T n f =
      ∑ i : Fin n, ∑ j : Fin n, (T / 2) * (shiftedGaussNode T n i / 2) *
        gaussLegendreWeight n i * gaussLegendreWeight n j *
        f (shiftedGaussNode T n i) (shiftedGaussNode (shiftedGaussNode T n i) n i) := by rfl

/-- **Discrepancy counterexample 2 (inner index typo `i` instead of `j`)**: even with the Jacobian
factor `(T / 2) * (t_i / 2)` restored, retaining the inner node index `i` fails exactness at
`T = 1, n = 2` on `f(t, s) = s` (`1 / 6 ≠ 1 / 4`). -/
theorem jacobianRestoredDiagonalGaussTriangle_discrepancy_snd :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, s) = 1 / 6 ∧
      jacobianRestoredDiagonalGaussTriangle 1 2 (fun _ s ↦ s) = 1 / 4 ∧
      (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, s) ≠
        jacobianRestoredDiagonalGaussTriangle 1 2 (fun _ s ↦ s) := by
  have hint : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..t, s) = 1 / 6 := by
    have hinner : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, s) = t ^ 2 / 2 := fun t ↦ by
      have h1 := integral_pow (a := (0 : ℝ)) (b := t) 1; simp only [pow_one] at h1; linarith
    simp_rw [hinner, intervalIntegral.integral_div]; rw [integral_pow]; norm_num
  have hrhs : jacobianRestoredDiagonalGaussTriangle 1 2 (fun _ s ↦ s) = 1 / 4 := by
    have hdiag : jacobianRestoredDiagonalGaussTriangle 1 2 (fun _ s ↦ s) =
        shiftedGaussQuadSingle 1 2 (fun t ↦ t ^ 3) := by
      rw [jacobianRestoredDiagonalGaussTriangle_def, shiftedGaussQuadSingle_def, mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfactor : ∑ j : Fin 2, (1 / 2 : ℝ) * (shiftedGaussNode 1 2 i / 2) *
            gaussLegendreWeight 2 i * gaussLegendreWeight 2 j *
            shiftedGaussNode (shiftedGaussNode 1 2 i) 2 i =
          ((1 / 2 : ℝ) * (shiftedGaussNode 1 2 i / 2) * gaussLegendreWeight 2 i *
            shiftedGaussNode (shiftedGaussNode 1 2 i) 2 i) * ∑ j, gaussLegendreWeight 2 j := by
        rw [mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, sum_gaussLegendreWeight (by norm_num : 0 < 2),
        shiftedGaussNode_eq_mul_one (shiftedGaussNode 1 2 i) 2 i]; ring
    have hquad := intervalIntegral_eval_eq_shiftedGaussQuadSingle 1 2
      (p := Polynomial.X ^ 3) (by rw [Polynomial.degree_X_pow]; norm_num)
    simp only [eval_pow, eval_X] at hquad; rw [hdiag, ← hquad, integral_pow]; norm_num
  exact ⟨hint, hrhs, by rw [hint, hrhs]; norm_num⟩

end Papers.arxiv_1212_3802
