module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Yin, Hehu Xie, "Metric tensors for
   the interpolation error and its gradient in $L^p$ norm", arXiv:1201.1632 (v1),
   https://arxiv.org/abs/1201.1632. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Monitor Functions, Practical SPD Regularization, and Huang–Russell Comparison

This module formalizes the monitor functions, regularized positive-definite Hessian metrics,
unitary size normalization, and comparison with the Huang–Russell monitor from Sections 1 and 3
of Yin–Xie (`arXiv:1201.1632v1`):

1. **Monitor functions (`monitorExponentDet`, `monitorExponentTr`, `monitorFunction`,
   `(1.5)`–`(1.7)`)**: positive definiteness (`posDef_monitorFunction`) and the `p → +∞` limit
   (`tendsto_monitorFunction_atTop`).
2. **Practical SPD regularization (`absSymmMatrix`, `regAbsHessian`, `practicalMonitor`,
   `metricTensor`, `metricDensity`, `(3.1)`, `(3.3)`)**: symmetry, positive semidefiniteness,
   quadratic-form majorant bounds, identity on `PosSemidef` matrices, strict positive
   definiteness of `α • 1 + |H|`, and the unitary-volume size requirement `(3.1)`.
3. **Comparison with Huang–Russell (`symmSpectralNorm`, `huangRussellMonitor`,
   `(1.2)`–`(1.4)`)**: exact coincidence for `m = 0` (`monitorFunction_zero_eq_huangRussell`),
   sharp Loewner equivalence for `m = 1` (`monitorFunction_one_loewner_equiv`), strict separation
   at the identity (`monitorFunction_one_ne_huangRussell_witness`), and full-range realization of
   the trace-to-spectral-norm ratio on `(1, 2]`.
-/

public section

namespace Papers.arxiv_1201_1632

open Filter Finset Matrix MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace Topology

/-! ### 1. Monitor Exponents and Monitor Functions `(1.5)`–`(1.7)` -/

section MonitorFunctions

/-- Determinant exponent `-1 / (2 + p * (2 - m))` in the anisotropic monitor function, equal to
`0` at `p = ⊤`. -/
noncomputable def monitorExponentDet (m : Fin 2) (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 0 else -1 / (2 + p.toReal * (2 - ((m : ℕ) : ℝ)))

/-- Unapplied definitional unfolding of `monitorExponentDet`. -/
theorem monitorExponentDet_def :
    monitorExponentDet = fun (m : Fin 2) (p : ℝ≥0∞) ↦
      if p = ⊤ then 0 else -1 / (2 + p.toReal * (2 - ((m : ℕ) : ℝ))) := by
  ext m p; rw [monitorExponentDet]

/-- Pointwise evaluation formula for `monitorExponentDet`. -/
@[simp]
theorem monitorExponentDet_apply (m : Fin 2) (p : ℝ≥0∞) :
    monitorExponentDet m p =
      if p = ⊤ then 0 else -1 / (2 + p.toReal * (2 - ((m : ℕ) : ℝ))) := by
  rw [monitorExponentDet_def]

/-- At `p = ⊤`, `monitorExponentDet m ⊤ = 0`. -/
theorem monitorExponentDet_top (m : Fin 2) : monitorExponentDet m ⊤ = 0 := by simp

/-- Formula for `monitorExponentDet m p` when `p ≠ ⊤`. -/
theorem monitorExponentDet_of_ne_top (m : Fin 2) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    monitorExponentDet m p = -1 / (2 + p.toReal * (2 - ((m : ℕ) : ℝ))) := by simp [hp]

/-- For `m = 0` and `p ≠ ⊤`, `monitorExponentDet 0 p = -1 / (2 * (p.toReal + 1))`. -/
theorem monitorExponentDet_zero_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    monitorExponentDet 0 p = -1 / (2 * (p.toReal + 1)) := by
  rw [monitorExponentDet_of_ne_top 0 hp]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, sub_zero]
  ring

/-- For `m = 1` and `p ≠ ⊤`, `monitorExponentDet 1 p = -1 / (p.toReal + 2)`. -/
theorem monitorExponentDet_one_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    monitorExponentDet 1 p = -1 / (p.toReal + 2) := by
  rw [monitorExponentDet_of_ne_top 1 hp]
  simp only [Fin.val_one, Nat.cast_one]
  ring

/-- Trace exponent `m * p / (2 + p * (2 - m))` in the anisotropic monitor function, equal to
`(m : ℝ)` at `p = ⊤`. -/
noncomputable def monitorExponentTr (m : Fin 2) (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then ((m : ℕ) : ℝ)
  else ((m : ℕ) : ℝ) * p.toReal / (2 + p.toReal * (2 - ((m : ℕ) : ℝ)))

/-- Unapplied definitional unfolding of `monitorExponentTr`. -/
theorem monitorExponentTr_def :
    monitorExponentTr = fun (m : Fin 2) (p : ℝ≥0∞) ↦
      if p = ⊤ then ((m : ℕ) : ℝ)
      else ((m : ℕ) : ℝ) * p.toReal / (2 + p.toReal * (2 - ((m : ℕ) : ℝ))) := by
  ext m p; rw [monitorExponentTr]

/-- Pointwise evaluation formula for `monitorExponentTr`. -/
@[simp]
theorem monitorExponentTr_apply (m : Fin 2) (p : ℝ≥0∞) :
    monitorExponentTr m p =
      if p = ⊤ then ((m : ℕ) : ℝ)
      else ((m : ℕ) : ℝ) * p.toReal / (2 + p.toReal * (2 - ((m : ℕ) : ℝ))) := by
  rw [monitorExponentTr_def]

/-- At `p = ⊤`, `monitorExponentTr m ⊤ = (m : ℝ)`. -/
theorem monitorExponentTr_top (m : Fin 2) : monitorExponentTr m ⊤ = ((m : ℕ) : ℝ) := by simp

/-- Formula for `monitorExponentTr m p` when `p ≠ ⊤`. -/
theorem monitorExponentTr_of_ne_top (m : Fin 2) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    monitorExponentTr m p =
      ((m : ℕ) : ℝ) * p.toReal / (2 + p.toReal * (2 - ((m : ℕ) : ℝ))) := by simp [hp]

/-- For `m = 0`, the trace exponent vanishes identically for all `p : ℝ≥0∞`. -/
theorem monitorExponentTr_zero (p : ℝ≥0∞) : monitorExponentTr 0 p = 0 := by
  by_cases hp : p = ⊤ <;> simp [hp]

/-- For `m = 1` and `p ≠ ⊤`, `monitorExponentTr 1 p = p.toReal / (p.toReal + 2)`. -/
theorem monitorExponentTr_one_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    monitorExponentTr 1 p = p.toReal / (p.toReal + 2) := by
  rw [monitorExponentTr_of_ne_top 1 hp]
  simp only [Fin.val_one, Nat.cast_one]
  ring

/-- The trace exponent `monitorExponentTr m p` is always nonnegative. -/
theorem monitorExponentTr_nonneg (m : Fin 2) (p : ℝ≥0∞) : 0 ≤ monitorExponentTr m p := by
  by_cases hp : p = ⊤
  · rw [hp, monitorExponentTr_top]; positivity
  · rw [monitorExponentTr_of_ne_top m hp]
    have hm : ((m : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
    have hden : 0 < 2 + p.toReal * (2 - ((m : ℕ) : ℝ)) := by
      have : 0 ≤ p.toReal * (2 - ((m : ℕ) : ℝ)) := mul_nonneg ENNReal.toReal_nonneg (by linarith)
      linarith
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg) hden.le

/-- For `m = 1` and `0 < p`, the trace exponent `monitorExponentTr 1 p` is strictly positive. -/
theorem monitorExponentTr_one_pos {p : ℝ≥0∞} (hp : 0 < p) : 0 < monitorExponentTr 1 p := by
  by_cases htop : p = ⊤
  · simp [htop]
  · rw [monitorExponentTr_one_of_ne_top htop]
    have hq : 0 < p.toReal := ENNReal.toReal_pos hp.ne' htop
    positivity

/-- Unified monitor function `M_{m,p}^n` for `W^{m,p}` interpolation error control in two
spatial dimensions. -/
noncomputable def monitorFunction (m : Fin 2) (p : ℝ≥0∞) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (H.det ^ monitorExponentDet m p * H.trace ^ monitorExponentTr m p) • H

/-- Unapplied definitional unfolding of `monitorFunction`. -/
theorem monitorFunction_def :
    monitorFunction = fun (m : Fin 2) (p : ℝ≥0∞) (H : Matrix (Fin 2) (Fin 2) ℝ) ↦
      (H.det ^ monitorExponentDet m p * H.trace ^ monitorExponentTr m p) • H := by
  ext m p H i j; rw [monitorFunction]

/-- Pointwise evaluation formula for `monitorFunction`. -/
@[simp]
theorem monitorFunction_apply (m : Fin 2) (p : ℝ≥0∞) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    monitorFunction m p H =
      (H.det ^ monitorExponentDet m p * H.trace ^ monitorExponentTr m p) • H := by
  rw [monitorFunction_def]

/-- Specialization of `monitorFunction` for `m = 0` (`L^p` error) and finite `p`. -/
theorem monitorFunction_zero_eq {p : ℝ≥0∞} (hp : p ≠ ⊤) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    monitorFunction 0 p H = (H.det ^ (-1 / (2 * (p.toReal + 1)))) • H := by
  rw [monitorFunction_apply, monitorExponentDet_zero_of_ne_top hp, monitorExponentTr_zero,
    Real.rpow_zero, mul_one]

/-- Specialization of `monitorFunction` for `m = 1` (`W^{1,p}` seminorm error) and
finite `p`. -/
theorem monitorFunction_one_eq {p : ℝ≥0∞} (hp : p ≠ ⊤) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    monitorFunction 1 p H =
      (H.det ^ (-1 / (p.toReal + 2)) * H.trace ^ (p.toReal / (p.toReal + 2))) • H := by
  rw [monitorFunction_apply, monitorExponentDet_one_of_ne_top hp,
    monitorExponentTr_one_of_ne_top hp]

/-- At `p = ⊤`, `monitorFunction 0 ⊤ H = H`. -/
theorem monitorFunction_zero_top (H : Matrix (Fin 2) (Fin 2) ℝ) :
    monitorFunction 0 ⊤ H = H := by simp

/-- At `p = ⊤`, `monitorFunction 1 ⊤ H = H.trace • H`. -/
theorem monitorFunction_one_top (H : Matrix (Fin 2) (Fin 2) ℝ) :
    monitorFunction 1 ⊤ H = H.trace • H := by simp

/-- The monitor function `monitorFunction m p H` preserves positive definiteness. -/
theorem posDef_monitorFunction (m : Fin 2) (p : ℝ≥0∞) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.PosDef) : (monitorFunction m p H).PosDef := by
  rw [monitorFunction_apply]
  exact hH.smul (mul_pos (Real.rpow_pos_of_pos hH.det_pos _)
    (Real.rpow_pos_of_pos hH.trace_pos _))

/-- Determinant identity for `monitorFunction m p H`. -/
theorem det_monitorFunction (m : Fin 2) (p : ℝ≥0∞) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (monitorFunction m p H).det =
      (H.det ^ monitorExponentDet m p * H.trace ^ monitorExponentTr m p) ^ 2 * H.det := by
  rw [monitorFunction_apply, Matrix.det_smul, Fintype.card_fin]

/-- Positive homogeneity of `monitorFunction m p` for finite `p` on positive-definite
matrices. -/
theorem monitorFunction_smul_of_ne_top (m : Fin 2) {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {c : ℝ} (hc : 0 < c) {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef) :
    monitorFunction m p (c • H) =
      c ^ (2 * p.toReal / (2 + p.toReal * (2 - ((m : ℕ) : ℝ)))) • monitorFunction m p H := by
  have hm : ((m : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
  have hden : 2 + p.toReal * (2 - ((m : ℕ) : ℝ)) ≠ 0 := by
    have : 0 ≤ p.toReal * (2 - ((m : ℕ) : ℝ)) := mul_nonneg ENNReal.toReal_nonneg (by linarith)
    linarith
  rw [monitorFunction_apply, monitorFunction_apply, Matrix.det_smul, Fintype.card_fin,
    Matrix.trace_smul, smul_eq_mul, Real.mul_rpow (pow_nonneg hc.le 2) hH.det_pos.le,
    Real.mul_rpow hc.le hH.trace_pos.le, ← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
    smul_smul]
  simp only [Nat.cast_ofNat]
  have hexp :
      2 * monitorExponentDet m p + monitorExponentTr m p + 1 =
        2 * p.toReal / (2 + p.toReal * (2 - ((m : ℕ) : ℝ))) := by
    rw [monitorExponentDet_of_ne_top m hp, monitorExponentTr_of_ne_top m hp]
    field_simp [hden]; ring
  rw [← hexp, smul_smul]
  congr 1
  rw [Real.rpow_add hc, Real.rpow_add hc, Real.rpow_one]; ring

/-- Limit as `p → +∞` of `monitorFunction m (ENNReal.ofReal p) H` equals
`monitorFunction m ⊤ H` whenever `H` is positive definite. -/
theorem tendsto_monitorFunction_atTop (m : Fin 2) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.PosDef) :
    Tendsto (fun q : ℝ ↦ monitorFunction m (ENNReal.ofReal q) H) atTop
      (𝓝 (monitorFunction m ⊤ H)) := by
  have hm_lt : 2 - ((m : ℕ) : ℝ) > 0 := by
    have : ((m : ℕ) : ℝ) < 2 := by exact_mod_cast m.isLt
    linarith
  have hden_top : Tendsto (fun q : ℝ ↦ 2 + q * (2 - ((m : ℕ) : ℝ))) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.atTop_mul_const hm_lt)
  have hexpDet : Tendsto (fun q : ℝ ↦ monitorExponentDet m (ENNReal.ofReal q)) atTop
      (𝓝 (monitorExponentDet m ⊤)) := by
    have hev : (fun q : ℝ ↦ monitorExponentDet m (ENNReal.ofReal q)) =ᶠ[atTop]
        fun q : ℝ ↦ -1 / (2 + q * (2 - ((m : ℕ) : ℝ))) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
      rw [monitorExponentDet_of_ne_top m ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq]
    rw [monitorExponentDet_top]
    exact Filter.Tendsto.congr' hev.symm
      (by simpa [neg_div] using (tendsto_inv_atTop_zero.comp hden_top).neg)
  have hexpTr : Tendsto (fun q : ℝ ↦ monitorExponentTr m (ENNReal.ofReal q)) atTop
      (𝓝 (monitorExponentTr m ⊤)) := by
    rw [monitorExponentTr_top]
    fin_cases m
    · simp
    · have hev : (fun q : ℝ ↦ monitorExponentTr 1 (ENNReal.ofReal q)) =ᶠ[atTop]
          fun q : ℝ ↦ (1 + 2 * q⁻¹)⁻¹ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
        rw [monitorExponentTr_one_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
        have hq0 : q ≠ 0 := hq.ne'
        field_simp [hq0]
      refine Filter.Tendsto.congr' hev.symm ?_
      have hinv : Tendsto (fun q : ℝ ↦ 1 + 2 * q⁻¹) atTop (𝓝 (1 + 2 * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
      simpa using hinv.inv₀ (by norm_num)
  have hdet := tendsto_const_nhds.rpow hexpDet (Or.inl hH.det_pos.ne')
  have htr := tendsto_const_nhds.rpow hexpTr (Or.inl hH.trace_pos.ne')
  simpa [monitorFunction_apply] using (hdet.mul htr).smul tendsto_const_nhds

end MonitorFunctions

/-! ### 2. Practical SPD Regularization and Unitary Size Requirement `(3.1)`, `(3.3)` -/

section PracticalRegularization

/-- Spectral absolute value `|H| = R diag(|λ₁|, |λ₂|) Rᵀ` of a symmetric `2 × 2` real
matrix `H`, returning `0` when `H` is not symmetric. -/
noncomputable def absSymmMatrix (H : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if hH : H.IsSymm then
    let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
    let R : Matrix (Fin 2) (Fin 2) ℝ := hH'.eigenvectorUnitary
    R * diagonal (fun i ↦ |hH'.eigenvalues i|) * star R
  else 0

/-- Unapplied definitional unfolding of `absSymmMatrix`. -/
theorem absSymmMatrix_def :
    absSymmMatrix = fun H ↦
      if hH : H.IsSymm then
        let hH' := Matrix.isHermitian_iff_isSymm.mpr hH
        let R : Matrix (Fin 2) (Fin 2) ℝ := hH'.eigenvectorUnitary
        R * diagonal (fun i ↦ |hH'.eigenvalues i|) * star R
      else 0 := by
  ext H i j; rw [absSymmMatrix]

/-- Explicit spectral formula for `absSymmMatrix H` when `H.IsSymm`. -/
theorem absSymmMatrix_of_isSymm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    absSymmMatrix H =
      ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
        diagonal (fun i ↦ |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i|) *
        star ((Matrix.isHermitian_iff_isSymm.mpr hH).eigenvectorUnitary :
          Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [absSymmMatrix_def]; dsimp only; split_ifs; rfl

/-- Outside symmetric matrices, `absSymmMatrix H` evaluates to `0`. -/
theorem absSymmMatrix_of_not_isSymm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : ¬ H.IsSymm) :
    absSymmMatrix H = 0 := by
  rw [absSymmMatrix_def]; dsimp only; exact dite_eq_right_iff.mpr fun hp ↦ absurd hp hH

/-- `absSymmMatrix H` is always positive semidefinite. -/
theorem posSemidef_absSymmMatrix (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (absSymmMatrix H).PosSemidef := by
  by_cases hH : H.IsSymm
  · rw [absSymmMatrix_of_isSymm hH]
    set hH' := Matrix.isHermitian_iff_isSymm.mpr hH
    set R : Matrix (Fin 2) (Fin 2) ℝ := (hH'.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
    have hD : (diagonal (fun i ↦ |hH'.eigenvalues i|)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun _ ↦ abs_nonneg _
    simpa [Matrix.star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same R
  · rw [absSymmMatrix_of_not_isSymm hH]
    exact Matrix.PosSemidef.zero

/-- `absSymmMatrix H` is always symmetric. -/
theorem isSymm_absSymmMatrix (H : Matrix (Fin 2) (Fin 2) ℝ) : (absSymmMatrix H).IsSymm :=
  (posSemidef_absSymmMatrix H).isHermitian.isSymm

private lemma dotProduct_conj_diagonal_mulVec (R : Matrix (Fin 2) (Fin 2) ℝ) (d v : Fin 2 → ℝ) :
    v ⬝ᵥ ((R * diagonal d * star R) *ᵥ v) = ∑ i : Fin 2, d i * ((star R *ᵥ v) i) ^ 2 := by
  have hRt : Rᵀ = star R := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  calc
    v ⬝ᵥ ((R * diagonal d * star R) *ᵥ v)
        = v ⬝ᵥ (R *ᵥ (diagonal d *ᵥ (star R *ᵥ v))) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (Rᵀ *ᵥ v) ⬝ᵥ (diagonal d *ᵥ (star R *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    _ = (star R *ᵥ v) ⬝ᵥ (diagonal d *ᵥ (star R *ᵥ v)) := by rw [hRt]
    _ = ∑ i : Fin 2, d i * ((star R *ᵥ v) i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Majorant property of `absSymmMatrix`: for symmetric `H` and any `v`,
`|v ⬝ᵥ H *ᵥ v| ≤ v ⬝ᵥ absSymmMatrix H *ᵥ v`. -/
theorem abs_dotProduct_mulVec_le_absSymmMatrix {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.IsSymm) (v : Fin 2 → ℝ) :
    |v ⬝ᵥ (H *ᵥ v)| ≤ v ⬝ᵥ (absSymmMatrix H *ᵥ v) := by
  set hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  set R : Matrix (Fin 2) (Fin 2) ℝ := (hH'.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  have hspec : H = R * diagonal hH'.eigenvalues * star R := by
    simpa [R, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using hH'.spectral_theorem
  have hL : v ⬝ᵥ (H *ᵥ v) = ∑ i : Fin 2, hH'.eigenvalues i * ((star R *ᵥ v) i) ^ 2 := by
    conv_lhs => rw [hspec]
    exact dotProduct_conj_diagonal_mulVec R hH'.eigenvalues v
  have hR : v ⬝ᵥ (absSymmMatrix H *ᵥ v) =
      ∑ i : Fin 2, |hH'.eigenvalues i| * ((star R *ᵥ v) i) ^ 2 := by
    rw [absSymmMatrix_of_isSymm hH]
    exact dotProduct_conj_diagonal_mulVec R (fun i ↦ |hH'.eigenvalues i|) v
  rw [hL, hR]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [abs_mul, abs_of_nonneg (sq_nonneg ((star R *ᵥ v) i))]

/-- On positive semidefinite matrices, `absSymmMatrix H = H`. -/
theorem absSymmMatrix_eq_self_of_posSemidef {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.PosSemidef) : absSymmMatrix H = H := by
  have hsym : H.IsSymm := hH.isHermitian.isSymm
  rw [absSymmMatrix_of_isSymm hsym]
  have heig : (fun i ↦ |(Matrix.isHermitian_iff_isSymm.mpr hsym).eigenvalues i|) =
      (Matrix.isHermitian_iff_isSymm.mpr hsym).eigenvalues := by
    ext i; exact abs_of_nonneg (hH.eigenvalues_nonneg i)
  rw [heig]
  simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using
    (Matrix.isHermitian_iff_isSymm.mpr hsym).spectral_theorem.symm

/-- Trace of `absSymmMatrix H` equals the sum of eigenvalue absolute values when `H.IsSymm`. -/
theorem trace_absSymmMatrix_of_isSymm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    (absSymmMatrix H).trace =
      ∑ i : Fin 2, |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i| := by
  set hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  set R : Matrix (Fin 2) (Fin 2) ℝ := (hH'.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)
  rw [absSymmMatrix_of_isSymm hH, Matrix.trace_mul_cycle,
    show star R * R = (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [R],
    Matrix.one_mul, Matrix.trace_diagonal]

/-- Regularized Hessian `ℋ = α I + |H|`. -/
noncomputable def regAbsHessian (α : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  α • 1 + absSymmMatrix H

/-- Unapplied definitional unfolding of `regAbsHessian`. -/
theorem regAbsHessian_def : regAbsHessian = fun α H ↦ α • 1 + absSymmMatrix H := by
  ext α H i j; rw [regAbsHessian]

/-- Pointwise evaluation formula for `regAbsHessian`. -/
@[simp]
theorem regAbsHessian_apply (α : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    regAbsHessian α H = α • 1 + absSymmMatrix H := by rw [regAbsHessian_def]

/-- `regAbsHessian α H` is always symmetric. -/
theorem isSymm_regAbsHessian (α : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (regAbsHessian α H).IsSymm := by
  rw [regAbsHessian_apply, ← Matrix.isHermitian_iff_isSymm]
  exact (Matrix.isHermitian_one.smul (IsSelfAdjoint.all α)).add
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_absSymmMatrix H))

/-- `regAbsHessian α H` is positive semidefinite for `0 ≤ α`. -/
theorem posSemidef_regAbsHessian {α : ℝ} (hα : 0 ≤ α) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (regAbsHessian α H).PosSemidef :=
  (Matrix.PosSemidef.one.smul hα).add (posSemidef_absSymmMatrix H)

/-- `regAbsHessian α H` is strictly positive definite for every flooring parameter `α > 0`. -/
theorem posDef_regAbsHessian {α : ℝ} (hα : 0 < α) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (regAbsHessian α H).PosDef :=
  (Matrix.PosDef.one.smul hα).add_posSemidef (posSemidef_absSymmMatrix H)

/-- Quadratic-form majorant property of `regAbsHessian α H`:
`|v ⬝ᵥ H *ᵥ v| ≤ v ⬝ᵥ regAbsHessian α H *ᵥ v` for `0 ≤ α` and symmetric `H`. -/
theorem abs_dotProduct_mulVec_le_regAbsHessian {α : ℝ} (hα : 0 ≤ α)
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) (v : Fin 2 → ℝ) :
    |v ⬝ᵥ (H *ᵥ v)| ≤ v ⬝ᵥ (regAbsHessian α H *ᵥ v) := by
  rw [regAbsHessian_apply, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : 0 ≤ α * (v ⬝ᵥ v) := mul_nonneg hα (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
  linarith [abs_dotProduct_mulVec_le_absSymmMatrix hH v]

/-- Loewner upper-majorant property `(regAbsHessian α H - H).PosSemidef` for `0 ≤ α` and
symmetric `H`. -/
theorem posSemidef_regAbsHessian_sub {α : ℝ} (hα : 0 ≤ α)
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    (regAbsHessian α H - H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · exact Matrix.isHermitian_iff_isSymm.mpr ((isSymm_regAbsHessian α H).sub hH)
  · simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
    linarith [abs_dotProduct_mulVec_le_regAbsHessian hα hH v, le_abs_self (v ⬝ᵥ (H *ᵥ v))]

/-- Loewner lower-majorant property `(regAbsHessian α H + H).PosSemidef` for `0 ≤ α` and
symmetric `H`. -/
theorem posSemidef_regAbsHessian_add {α : ℝ} (hα : 0 ≤ α)
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    (regAbsHessian α H + H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · exact Matrix.isHermitian_iff_isSymm.mpr ((isSymm_regAbsHessian α H).add hH)
  · simp only [star_trivial, Matrix.add_mulVec, dotProduct_add]
    linarith [abs_dotProduct_mulVec_le_regAbsHessian hα hH v, neg_le_abs (v ⬝ᵥ (H *ᵥ v))]

/-- Combined positive-definite and Hessian-majorant property of `regAbsHessian α H` for
`0 < α` and symmetric `H`. -/
theorem regAbsHessian_posDef_hessian {α : ℝ} (hα : 0 < α)
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    (regAbsHessian α H).PosDef ∧
      (regAbsHessian α H - H).PosSemidef ∧ (regAbsHessian α H + H).PosSemidef :=
  ⟨posDef_regAbsHessian hα H, posSemidef_regAbsHessian_sub hα.le hH,
    posSemidef_regAbsHessian_add hα.le hH⟩

/-- Practical regularized monitor function `monitorFunction m p (regAbsHessian α H)`. -/
noncomputable def practicalMonitor (m : Fin 2) (p : ℝ≥0∞) (α : ℝ)
    (H : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  monitorFunction m p (regAbsHessian α H)

/-- Unapplied definitional unfolding of `practicalMonitor`. -/
theorem practicalMonitor_def :
    practicalMonitor = fun m p α H ↦ monitorFunction m p (regAbsHessian α H) := by
  ext m p α H i j; rw [practicalMonitor]

/-- Pointwise evaluation formula for `practicalMonitor`. -/
@[simp]
theorem practicalMonitor_apply (m : Fin 2) (p : ℝ≥0∞) (α : ℝ)
    (H : Matrix (Fin 2) (Fin 2) ℝ) :
    practicalMonitor m p α H = monitorFunction m p (regAbsHessian α H) := by
  rw [practicalMonitor_def]

/-- For `α > 0`, `practicalMonitor m p α H` is always symmetric positive definite. -/
theorem posDef_practicalMonitor (m : Fin 2) (p : ℝ≥0∞) {α : ℝ} (hα : 0 < α)
    (H : Matrix (Fin 2) (Fin 2) ℝ) : (practicalMonitor m p α H).PosDef :=
  posDef_monitorFunction m p (posDef_regAbsHessian hα H)

/-- Normalized metric tensor `ℳ = (N / σ) • M`. -/
noncomputable def metricTensor (N σ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (N / σ) • M

/-- Unapplied definitional unfolding of `metricTensor`. -/
theorem metricTensor_def : metricTensor = fun N σ M ↦ (N / σ) • M := by
  ext N σ M i j; rw [metricTensor]

/-- Pointwise evaluation formula for `metricTensor`. -/
@[simp]
theorem metricTensor_apply (N σ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    metricTensor N σ M = (N / σ) • M := by rw [metricTensor_def]

/-- `metricTensor N σ M` is positive definite when `N > 0`, `σ > 0`, and `M` is positive
definite. -/
theorem posDef_metricTensor {N σ : ℝ} (hN : 0 < N) (hσ : 0 < σ)
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.PosDef) :
    (metricTensor N σ M).PosDef := by
  rw [metricTensor_apply]; exact hM.smul (div_pos hN hσ)

/-- Scalar multiplication invariance of `metricTensor` when normalizing total mass `σ`. -/
theorem metricTensor_smul_invariant {N σ c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    metricTensor N (c * σ) (c • M) = metricTensor N σ M := by
  rw [metricTensor_apply, metricTensor_apply, smul_smul]; congr 1; field_simp [hc]

/-- Pointwise metric volume density `ρ(x) = √det(M(x))` on `ℝ²`. -/
noncomputable def metricDensity (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (M x).det

/-- Unapplied definitional unfolding of `metricDensity`. -/
theorem metricDensity_def : metricDensity = fun M x ↦ Real.sqrt (M x).det := by
  ext M x; rw [metricDensity]

/-- Pointwise evaluation formula for `metricDensity`. -/
@[simp]
theorem metricDensity_apply (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    metricDensity M x = Real.sqrt (M x).det := by rw [metricDensity_def]

/-- Total metric mass `σ = ∫_Ω √det(M(x)) dx` over a domain `Ω ⊆ ℝ²`. -/
noncomputable def metricTotalMass (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ x in Ω, metricDensity M x

/-- Unapplied definitional unfolding of `metricTotalMass`. -/
theorem metricTotalMass_def : metricTotalMass = fun M Ω ↦ ∫ x in Ω, metricDensity M x := by
  ext M Ω; rw [metricTotalMass]

/-- Pointwise evaluation formula for `metricTotalMass`. -/
@[simp]
theorem metricTotalMass_apply (M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    metricTotalMass M Ω = ∫ x in Ω, metricDensity M x := by rw [metricTotalMass_def]

/-- Unitary volume size requirement: under equidistribution `∫_K √det(M(x)) dx = σ / N` of a
positive-definite metric density, the normalized metric tensor `ℳ = (N / σ) M` assigns unit
metric area `∫_K √det(ℳ(x)) dx = 1` to element `K`. -/
theorem size_requirement_unitary_integral
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : MeasurableSet K)
    {N σ : ℝ} (hN : 0 < N) (hσ : 0 < σ)
    {M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ x ∈ K, (M x).PosDef)
    (hEq : ∫ x in K, metricDensity M x = σ / N) :
    ∫ x in K, Real.sqrt (metricTensor N σ (M x)).det = 1 := by
  have hcongr : ∫ x in K, Real.sqrt (metricTensor N σ (M x)).det =
      ∫ x in K, (N / σ) * metricDensity M x := by
    refine setIntegral_congr_fun hK fun x hx ↦ ?_
    rw [metricTensor_apply, Matrix.det_smul, Fintype.card_fin,
      Real.sqrt_mul' _ (hM x hx).det_pos.le,
      Real.sqrt_sq (div_nonneg hN.le hσ.le), metricDensity_apply]
  rw [hcongr, integral_const_mul, hEq]
  have hN0 : N ≠ 0 := hN.ne'; have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp [hN0, hσ0]

/-- Normalization identity for `metricTotalMass`: if `σ = metricTotalMass M Ω` is positive, then
the normalized metric tensor has total mass `N` over `Ω`. -/
theorem metricTotalMass_metricTensor
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ω)
    {N σ : ℝ} (hN : 0 < N) (hσ : 0 < σ)
    {M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ x ∈ Ω, (M x).PosDef)
    (hMass : metricTotalMass M Ω = σ) :
    metricTotalMass (fun x ↦ metricTensor N σ (M x)) Ω = N := by
  rw [metricTotalMass_apply]
  have hcongr : ∫ x in Ω, metricDensity (fun x ↦ metricTensor N σ (M x)) x =
      ∫ x in Ω, (N / σ) * metricDensity M x := by
    refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
    rw [metricDensity_apply, metricTensor_apply, Matrix.det_smul, Fintype.card_fin,
      Real.sqrt_mul' _ (hM x hx).det_pos.le,
      Real.sqrt_sq (div_nonneg hN.le hσ.le), metricDensity_apply]
  rw [hcongr, integral_const_mul, ← metricTotalMass_apply, hMass]
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp [hσ0]

end PracticalRegularization

/-! ### 3. Spectral Norm and Comparison with Huang–Russell `(1.2)`–`(1.4)` -/

section HuangRussellComparison

/-- Euclidean operator 2-norm `‖H‖₂` of a `2 × 2` real matrix `H`, represented via
`Matrix.toEuclideanCLM`. -/
noncomputable def symmSpectralNorm (H : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H‖

/-- Unapplied definitional unfolding of `symmSpectralNorm`. -/
theorem symmSpectralNorm_def :
    symmSpectralNorm = fun H ↦ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H‖ := by
  ext H; rw [symmSpectralNorm]

/-- Pointwise evaluation formula for `symmSpectralNorm`. -/
@[simp]
theorem symmSpectralNorm_apply (H : Matrix (Fin 2) (Fin 2) ℝ) :
    symmSpectralNorm H = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H‖ := by
  rw [symmSpectralNorm_def]

/-- Operator bound on `EuclideanSpace ℝ (Fin 2)`: `‖H v‖₂ ≤ symmSpectralNorm H * ‖v‖₂`. -/
theorem norm_mulVec_le_symmSpectralNorm (H : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ≤ symmSpectralNorm H * ‖v‖ := by
  rw [← Matrix.toEuclideanCLM_toLp H v.ofLp, symmSpectralNorm_apply]
  exact (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H).le_opNorm v

/-- For a symmetric `2 × 2` real matrix `H`, `symmSpectralNorm H` equals `max |λ₀| |λ₁|`. -/
theorem symmSpectralNorm_eq_max_abs_eigenvalues {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    symmSpectralNorm H =
      max |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues 0|
          |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues 1| := by
  set hH' := Matrix.isHermitian_iff_isSymm.mpr hH
  set b := hH'.eigenvectorBasis
  set T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) H
  set M := max |hH'.eigenvalues 0| |hH'.eigenvalues 1|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hTb : ∀ i : Fin 2, T (b i) = hH'.eigenvalues i • b i := fun i ↦ PiLp.ext fun j ↦ by
    simpa [T, Matrix.ofLp_toEuclideanCLM] using congrFun (hH'.mulVec_eigenvectorBasis i) j
  have hTsym : (Matrix.toEuclideanLin H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH'
  have hinner : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      ⟪b i, T x⟫_ℝ = hH'.eigenvalues i * ⟪b i, x⟫_ℝ := fun i x ↦ by
    have hTcoe : ∀ y : EuclideanSpace ℝ (Fin 2), T y = Matrix.toEuclideanLin H y := fun _ ↦ by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ) H]; rfl
    rw [hTcoe x, ← hTsym (b i) x, ← hTcoe (b i), hTb i, inner_smul_left, conj_trivial]
  have hle : ‖T‖ ≤ M := by
    refine T.opNorm_le_bound hM fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
    rw [← b.sum_sq_inner_right (T x), mul_pow, ← b.sum_sq_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hinner i x, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hi : |hH'.eigenvalues i| ≤ M := by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hge_i : ∀ i : Fin 2, |hH'.eigenvalues i| ≤ ‖T‖ := fun i ↦ by
    have hbn : ‖b i‖ = 1 := b.orthonormal.1 i
    calc |hH'.eigenvalues i|
        = ‖T (b i)‖ := by rw [hTb, norm_smul, Real.norm_eq_abs, hbn, mul_one]
      _ ≤ ‖T‖ := by simpa [hbn] using T.le_opNorm (b i)
  rw [symmSpectralNorm_apply]
  exact le_antisymm hle (max_le (hge_i 0) (hge_i 1))

/-- Supremum characterization `symmSpectralNorm H = ⨆ i : Fin 2, |λᵢ|` for symmetric `H`. -/
theorem symmSpectralNorm_eq_iSup_abs_eigenvalues {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.IsSymm) :
    symmSpectralNorm H =
      ⨆ i : Fin 2, |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i| := by
  rw [symmSpectralNorm_eq_max_abs_eigenvalues hH]
  have hbdd : BddAbove (Set.range fun i : Fin 2 ↦
      |(Matrix.isHermitian_iff_isSymm.mpr hH).eigenvalues i|) := (Set.finite_range _).bddAbove
  refine le_antisymm (max_le (le_ciSup hbdd 0) (le_ciSup hbdd 1)) (ciSup_le fun i ↦ ?_)
  fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]

/-- For positive semidefinite `H`, `symmSpectralNorm H` is the maximum eigenvalue. -/
theorem symmSpectralNorm_eq_max_eigenvalues_of_posSemidef {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.PosSemidef) :
    symmSpectralNorm H = max (hH.isHermitian.eigenvalues 0) (hH.isHermitian.eigenvalues 1) := by
  rw [symmSpectralNorm_eq_max_abs_eigenvalues hH.isHermitian.isSymm]
  simp only [abs_of_nonneg (hH.eigenvalues_nonneg 0), abs_of_nonneg (hH.eigenvalues_nonneg 1)]

/-- `symmSpectralNorm H > 0` whenever `H` is positive definite. -/
theorem symmSpectralNorm_pos {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef) :
    0 < symmSpectralNorm H := by
  rw [symmSpectralNorm_eq_max_eigenvalues_of_posSemidef hH.posSemidef]
  exact lt_max_of_lt_left (hH.eigenvalues_pos 0)

/-- For positive definite `H` in dimension 2, `symmSpectralNorm H < H.trace`. -/
theorem symmSpectralNorm_lt_trace {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef) :
    symmSpectralNorm H < H.trace := by
  rw [symmSpectralNorm_eq_max_eigenvalues_of_posSemidef hH.posSemidef]
  have htr : H.trace = hH.isHermitian.eigenvalues 0 + hH.isHermitian.eigenvalues 1 := by
    simpa [Fin.sum_univ_two] using hH.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  exact max_lt (lt_add_of_pos_right _ (hH.eigenvalues_pos 1))
    (lt_add_of_pos_left _ (hH.eigenvalues_pos 0))

/-- For positive semidefinite `H` in dimension 2, `symmSpectralNorm H ≤ H.trace`. -/
theorem symmSpectralNorm_le_trace {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosSemidef) :
    symmSpectralNorm H ≤ H.trace := by
  rw [symmSpectralNorm_eq_max_eigenvalues_of_posSemidef hH]
  have htr : H.trace = hH.isHermitian.eigenvalues 0 + hH.isHermitian.eigenvalues 1 := by
    simpa [Fin.sum_univ_two] using hH.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  exact max_le (le_add_of_nonneg_right (hH.eigenvalues_nonneg 1))
    (le_add_of_nonneg_left (hH.eigenvalues_nonneg 0))

/-- For positive semidefinite `H` in dimension 2, `H.trace ≤ 2 * symmSpectralNorm H`. -/
theorem trace_le_two_mul_symmSpectralNorm {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosSemidef) :
    H.trace ≤ 2 * symmSpectralNorm H := by
  rw [symmSpectralNorm_eq_max_eigenvalues_of_posSemidef hH]
  have htr : H.trace = hH.isHermitian.eigenvalues 0 + hH.isHermitian.eigenvalues 1 := by
    simpa [Fin.sum_univ_two] using hH.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  linarith [le_max_left (hH.isHermitian.eigenvalues 0) (hH.isHermitian.eigenvalues 1),
    le_max_right (hH.isHermitian.eigenvalues 0) (hH.isHermitian.eigenvalues 1)]

/-- For any `2 × 2` positive definite matrix `H`, `tr(H) / ‖H‖₂ ∈ (1, 2]`. -/
theorem trace_div_symmSpectralNorm_mem_Ioc {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef) :
    H.trace / symmSpectralNorm H ∈ Set.Ioc 1 2 :=
  ⟨(one_lt_div (symmSpectralNorm_pos hH)).mpr (symmSpectralNorm_lt_trace hH),
    (div_le_iff₀ (symmSpectralNorm_pos hH)).mpr (trace_le_two_mul_symmSpectralNorm hH.posSemidef)⟩

/-- `symmSpectralNorm` of the `2 × 2` identity matrix is `1`. -/
theorem symmSpectralNorm_one : symmSpectralNorm 1 = 1 := by
  rw [symmSpectralNorm_apply, map_one]; exact ContinuousLinearMap.norm_id

/-- For a diagonal `2 × 2` real matrix, `symmSpectralNorm (diagonal v) = max |v 0| |v 1|`. -/
theorem symmSpectralNorm_diagonal (v : Fin 2 → ℝ) :
    symmSpectralNorm (Matrix.diagonal v) = max |v 0| |v 1| := by
  open scoped Matrix.Norms.L2Operator in
  rw [symmSpectralNorm_apply, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i <;> simp [Real.norm_eq_abs]
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1

/-- Huang–Russell monitor function `M_{m,p}` using the spectral norm `‖H‖` instead of
`tr(H)`. -/
noncomputable def huangRussellMonitor (m : Fin 2) (p : ℝ≥0∞)
    (H : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (H.det ^ monitorExponentDet m p * (symmSpectralNorm H) ^ monitorExponentTr m p) • H

/-- Unapplied definitional unfolding of `huangRussellMonitor`. -/
theorem huangRussellMonitor_def :
    huangRussellMonitor = fun (m : Fin 2) (p : ℝ≥0∞) (H : Matrix (Fin 2) (Fin 2) ℝ) ↦
      (H.det ^ monitorExponentDet m p * (symmSpectralNorm H) ^ monitorExponentTr m p) • H := by
  ext m p H i j; rw [huangRussellMonitor]

/-- Pointwise evaluation formula for `huangRussellMonitor`. -/
@[simp]
theorem huangRussellMonitor_apply (m : Fin 2) (p : ℝ≥0∞) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    huangRussellMonitor m p H =
      (H.det ^ monitorExponentDet m p * (symmSpectralNorm H) ^ monitorExponentTr m p) • H := by
  rw [huangRussellMonitor_def]

/-- For `m = 0` (`L^p` norm), `monitorFunction 0 p H` and `huangRussellMonitor 0 p H` coincide
identically. -/
theorem monitorFunction_zero_eq_huangRussell (p : ℝ≥0∞) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    monitorFunction 0 p H = huangRussellMonitor 0 p H := by
  rw [monitorFunction_apply, huangRussellMonitor_apply, monitorExponentTr_zero,
    Real.rpow_zero, Real.rpow_zero]

/-- Sharp Loewner equivalence for `m = 1` (`W^{1,p}` norm): for every positive-definite `H` and
every `p : ℝ≥0∞`, `M_{1,p}^HR ≤ M_{1,p}^ours ≤ 2^{p/(p+2)} M_{1,p}^HR` in the Loewner partial
order. -/
theorem monitorFunction_one_loewner_equiv (p : ℝ≥0∞) {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hH : H.PosDef) :
    (monitorFunction 1 p H - huangRussellMonitor 1 p H).PosSemidef ∧
      ((2 : ℝ) ^ monitorExponentTr 1 p • huangRussellMonitor 1 p H -
        monitorFunction 1 p H).PosSemidef := by
  have hnorm := symmSpectralNorm_pos hH
  have heTr := monitorExponentTr_nonneg 1 p
  have hdet := Real.rpow_pos_of_pos hH.det_pos (monitorExponentDet 1 p)
  have hrpow₁ : (symmSpectralNorm H) ^ monitorExponentTr 1 p ≤ H.trace ^ monitorExponentTr 1 p :=
    Real.rpow_le_rpow hnorm.le (symmSpectralNorm_le_trace hH.posSemidef) heTr
  have hrpow₂ : H.trace ^ monitorExponentTr 1 p ≤
      (2 : ℝ) ^ monitorExponentTr 1 p * (symmSpectralNorm H) ^ monitorExponentTr 1 p := by
    calc H.trace ^ monitorExponentTr 1 p
        ≤ (2 * symmSpectralNorm H) ^ monitorExponentTr 1 p :=
          Real.rpow_le_rpow hH.trace_pos.le (trace_le_two_mul_symmSpectralNorm hH.posSemidef) heTr
      _ = (2 : ℝ) ^ monitorExponentTr 1 p * (symmSpectralNorm H) ^ monitorExponentTr 1 p :=
          Real.mul_rpow (by norm_num) hnorm.le
  refine ⟨?_, ?_⟩
  · rw [monitorFunction_apply, huangRussellMonitor_apply, ← sub_smul]
    refine hH.posSemidef.smul ?_
    linarith [mul_le_mul_of_nonneg_left hrpow₁ hdet.le]
  · rw [huangRussellMonitor_apply, monitorFunction_apply, smul_smul, ← sub_smul]
    refine hH.posSemidef.smul ?_
    have hmul := mul_le_mul_of_nonneg_left hrpow₂ hdet.le
    linarith [hmul]

/-- For `m = 1`, `0 < p`, and any positive-definite `H`, `monitorFunction 1 p H` strictly
dominates `huangRussellMonitor 1 p H` in the Loewner order. -/
theorem posDef_monitorFunction_one_sub_huangRussell {p : ℝ≥0∞} (hp : 0 < p)
    {H : Matrix (Fin 2) (Fin 2) ℝ} (hH : H.PosDef) :
    (monitorFunction 1 p H - huangRussellMonitor 1 p H).PosDef := by
  rw [monitorFunction_apply, huangRussellMonitor_apply, ← sub_smul]
  refine hH.smul ?_
  have hlt := Real.rpow_lt_rpow (symmSpectralNorm_pos hH).le (symmSpectralNorm_lt_trace hH)
    (monitorExponentTr_one_pos hp)
  linarith [mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hH.det_pos (monitorExponentDet 1 p))]

/-- Strict separation witness at the `2 × 2` identity matrix `H = 1`: for every `0 < p`,
`monitorFunction 1 p 1 = 2 ^ (monitorExponentTr 1 p) • huangRussellMonitor 1 p 1` and
`monitorFunction 1 p 1 ≠ huangRussellMonitor 1 p 1`. -/
theorem monitorFunction_one_ne_huangRussell_witness {p : ℝ≥0∞} (hp : 0 < p) :
    monitorFunction 1 p 1 = (2 : ℝ) ^ monitorExponentTr 1 p • huangRussellMonitor 1 p 1 ∧
      monitorFunction 1 p 1 ≠ huangRussellMonitor 1 p 1 := by
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace_one]
  have heq : monitorFunction 1 p 1 =
      (2 : ℝ) ^ monitorExponentTr 1 p • huangRussellMonitor 1 p 1 := by
    rw [monitorFunction_apply, huangRussellMonitor_apply, Matrix.det_one, Real.one_rpow,
      symmSpectralNorm_one, Real.one_rpow, htr, one_mul, one_mul, one_smul]
  refine ⟨heq, fun hcontra ↦ ?_⟩
  have h2gt : (1 : ℝ) < (2 : ℝ) ^ monitorExponentTr 1 p :=
    Real.one_lt_rpow (by norm_num) (monitorExponentTr_one_pos hp)
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hcontra
  rw [heq, huangRussellMonitor_apply, Matrix.det_one, Real.one_rpow, symmSpectralNorm_one,
    Real.one_rpow, one_mul, one_smul] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  linarith

/-- Every ratio `r ∈ (1, 2]` is realized as `tr(H) / ‖H‖₂` by the positive-definite diagonal
matrix `diag(1, r - 1)`. -/
theorem exists_posDef_trace_div_symmSpectralNorm_eq {r : ℝ} (hr : r ∈ Set.Ioc 1 2) :
    ∃ H : Matrix (Fin 2) (Fin 2) ℝ, H.PosDef ∧ H.trace / symmSpectralNorm H = r := by
  refine ⟨Matrix.diagonal ![1, r - 1], Matrix.PosDef.diagonal fun i ↦ ?_, ?_⟩
  · fin_cases i
    · norm_num
    · exact sub_pos.mpr hr.1
  · have htr : (Matrix.diagonal ![1, r - 1]).trace = r := by
      simp [Matrix.trace_diagonal, Fin.sum_univ_two]
    have hnorm : symmSpectralNorm (Matrix.diagonal ![1, r - 1]) = 1 := by
      rw [symmSpectralNorm_diagonal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one]
      exact max_eq_left (by rw [abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2])
    rw [htr, hnorm, div_one]

/-- Anisotropic rank-1 limit: as `ε → 0⁺`, `tr(diag(1, ε)) / ‖diag(1, ε)‖₂ → 1`. -/
theorem tendsto_anisotropic_trace_div_symmSpectralNorm :
    Tendsto
      (fun ε : ℝ ↦
        (Matrix.diagonal ![1, ε]).trace / symmSpectralNorm (Matrix.diagonal ![1, ε]))
      (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ε : ℝ ↦
      (Matrix.diagonal ![1, ε]).trace / symmSpectralNorm (Matrix.diagonal ![1, ε])) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ 1 + ε := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    have htr : (Matrix.diagonal ![1, ε]).trace = 1 + ε := by
      simp [Matrix.trace_diagonal, Fin.sum_univ_two]
    have hnorm : symmSpectralNorm (Matrix.diagonal ![1, ε]) = 1 := by
      rw [symmSpectralNorm_diagonal]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, abs_of_pos hε.1]
      exact max_eq_left hε.2.le
    rw [htr, hnorm, div_one]
  refine Filter.Tendsto.congr' hev.symm ?_
  simpa using (tendsto_const_nhds.add ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left
    nhdsWithin_le_nhds))

end HuangRussellComparison

end Papers.arxiv_1201_1632
