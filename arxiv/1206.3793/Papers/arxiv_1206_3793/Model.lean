module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Fagnani, Sophie M. Fosson, Chiara
   Ravazzi, "A distributed classification/estimation algorithm for sensor networks",
   arXiv:1206.3793 (v1), https://arxiv.org/abs/1206.3793. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Statistics.Clustering.Standardization
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sensor Network Model, Mixture Log-Likelihood, and Partial Maximizers

Formalizes Sections 2 and 3.1–3.2 (model and partial maximizations) of Fagnani, Fosson, and
Ravazzi (`arXiv:1206.3793v1`), together with the lazy-matrix remark of Section 4.2.

## Main declarations

* `IsAdaptedTo`, `isPrimitive_of_connected_of_diag_pos`, `lazyMatrix_isPrimitive_pos_eigs`:
  Section 2 graph and stochastic-matrix preliminaries and lazy-matrix spectral positivity,
  reusing Mathlib's `hammingDist` and PaperLib's `ProbabilityTheory.sampleMean`.
* `thresholdDelta`, `thresholdDelta_pos`, `sq_thresholdDelta`, `gaussianDensityAt`,
  `twoCompSimplex`, `gaussianMixturePDF`, `jointDensity`, `scaledLogLikelihood`,
  `scaledLogLikelihood_eq`, `thetaHat`, `omegaHat`, `thetaHat_mem_range`, `thetaHat_isMaxOn`,
  `omegaHat_isMaxOn`: Section 3 Bayesian mixture model (on `TauCeti.Probability`), joint
  log-likelihood, and partial ML/MAP maximizers.

## Source correspondence (`IDCAforARXIV.tex`, `arXiv:1206.3793v1`)

* Section 2: `_root_.hammingDist`, `ProbabilityTheory.sampleMean`, `IsAdaptedTo`,
  `isPrimitive_of_connected_of_diag_pos`.
* Section 3.1 (Eqs. (1)–(3)): `gaussianDensityAt`, `gaussianMixturePDF`.
* Section 3.2 (Eqs. (4)–(8)): `jointDensity`,
  `scaledLogLikelihood`, `scaledLogLikelihood_eq`, `thetaHat`, `omegaHat`, `thresholdDelta`,
  `thetaHat_isMaxOn`, `omegaHat_isMaxOn`.
* Remark on lazy stochastic matrices (Section 4.2): `lazyMatrix_isPrimitive_pos_eigs`.

## Formalization notes

* Eqs. (6) and (15) in `IDCAforARXIV.tex` write `+ log(((1 - p) / p) * (β / α))` inside
  the negated sum, reversing the sign of the log-prior/scale term; `scaledLogLikelihood_eq` proves
  the exact sign `- Real.log (((1 - p) / p) * (β / α))` matching Eqs. (2)–(3) and Eq. (8).
* Throughout Sections 3–4, `0 < α < β`, `0 < p < 1`, and `1 < ((1 - p) / p) * (β / α)` ensure
  `δ > 0`.
-/

public section

namespace Papers.arxiv_1206_3793

open Convexity Finset MeasureTheory ProbabilityTheory Real
open scoped Matrix NNReal

/-! ### 1. Graph-theoretic and vector preliminaries -/

section Preliminaries

theorem sampleMean_add {V : Type*} [Fintype V] (x y : V → ℝ) :
    sampleMean (x + y) = sampleMean x + sampleMean y := by
  simp [sampleMean_apply, Finset.sum_add_distrib, add_div]

theorem sampleMean_sub {V : Type*} [Fintype V] (x y : V → ℝ) :
    sampleMean (x - y) = sampleMean x - sampleMean y := by
  simp [sampleMean_apply, Finset.sum_sub_distrib, sub_div]

theorem sampleMean_smul_eq {V : Type*} [Fintype V] (c : ℝ) (x : V → ℝ) :
    sampleMean (c • x) = c * sampleMean x :=
  sampleMean_const_mul c x

theorem sampleMean_mulVec_of_rowStochastic_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (x : V → ℝ) : sampleMean (P *ᵥ x) = sampleMean x := by
  have hcol (j : V) : ∑ i : V, P i j = 1 := by
    have hr := Matrix.sum_row_of_mem_rowStochastic hPs j
    simpa [hPsym.apply] using hr
  simp only [sampleMean_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, hcol j, one_mul]

/-- A matrix `P` is adapted to a simple graph `G` when positive off-diagonal entries of `P` only
occur along edges of `G`. -/
def IsAdaptedTo {V : Type*} (P : Matrix V V ℝ) (G : SimpleGraph V) : Prop :=
  ∀ i j : V, i ≠ j → 0 < P i j → G.Adj i j

/-- Definitional expansion of `IsAdaptedTo`. -/
theorem isAdaptedTo_def {V : Type*} (P : Matrix V V ℝ) (G : SimpleGraph V) :
    IsAdaptedTo P G = ∀ i j : V, i ≠ j → 0 < P i j → G.Adj i j := by rfl

private lemma pow_apply_pos_of_adj_walk {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hnn : ∀ i j, 0 ≤ P i j) {G : SimpleGraph V}
    (hadj : ∀ i j, G.Adj i j → 0 < P i j) {u v : V} (w : G.Walk u v) :
    0 < (P ^ w.length) u v := by
  induction w with
  | nil => simp
  | @cons u x v hux w ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hnn u k) (Matrix.pow_apply_nonneg hnn _ k v))
      ⟨x, Finset.mem_univ x, mul_pos (hadj u x hux) ih⟩

private lemma pow_apply_pos_self_of_pos_diag {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hnn : ∀ i j, 0 ≤ P i j) {i₀ : V} (hdiag : 0 < P i₀ i₀) (m : ℕ) :
    0 < (P ^ m) i₀ i₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hnn i₀ k) (Matrix.pow_apply_nonneg hnn _ k i₀))
      ⟨i₀, Finset.mem_univ i₀, mul_pos hdiag ih⟩

/-- Sufficient condition for primitivity (Section 2): if `G` is connected, `P` has nonnegative
entries, every edge of `G` carries strictly positive weight in `P`, and `P` has at least one
strictly positive diagonal entry, then `P` is primitive. -/
theorem isPrimitive_of_connected_of_diag_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {P : Matrix V V ℝ}
    (hnn : ∀ i j, 0 ≤ P i j) (hadj : ∀ i j, G.Adj i j → 0 < P i j)
    (hdiag : ∃ i₀ : V, 0 < P i₀ i₀) : P.IsPrimitive := by
  classical
  obtain ⟨i₀, hi₀⟩ := hdiag
  have hwalk : ∀ u v : V, ∃ m : ℕ, 0 < (P ^ m) u v := fun u v ↦ by
    obtain ⟨w⟩ := hG.preconnected u v
    exact ⟨w.length, pow_apply_pos_of_adj_walk hnn hadj w⟩
  choose d hd using hwalk
  set K : ℕ := (Finset.univ.sup fun u : V ↦ d u i₀) + (Finset.univ.sup fun v : V ↦ d i₀ v) + 1
  refine ⟨hnn, K, Nat.succ_pos _, fun u v ↦ ?_⟩
  have hle₁ : d u i₀ ≤ Finset.univ.sup fun x : V ↦ d x i₀ :=
    Finset.le_sup (f := fun x : V ↦ d x i₀) (Finset.mem_univ u)
  have hle₂ : d i₀ v ≤ Finset.univ.sup fun y : V ↦ d i₀ y :=
    Finset.le_sup (f := fun y : V ↦ d i₀ y) (Finset.mem_univ v)
  set r : ℕ := K - (d u i₀ + d i₀ v)
  have hK : K = d u i₀ + (r + d i₀ v) := by omega
  rw [hK, pow_add, Matrix.mul_apply]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn _ u k)
    (Matrix.pow_apply_nonneg hnn _ k v)) ⟨i₀, Finset.mem_univ i₀, mul_pos (hd u i₀) ?_⟩
  rw [pow_add, Matrix.mul_apply]
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn _ i₀ k)
    (Matrix.pow_apply_nonneg hnn _ k v))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (pow_apply_pos_self_of_pos_diag hnn hi₀ r) (hd i₀ v)⟩

/-- Lazy damping `P_τ = (1 - τ) I + τ P` of a symmetric stochastic primitive matrix preserves
symmetry, row-stochasticity, and primitivity, and yields strictly positive eigenvalues for
`0 < τ < 1 / 2` (Remark in Section 4.2). -/
theorem lazyMatrix_isPrimitive_pos_eigs {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    let Pτ : Matrix V V ℝ := (1 - τ) • (1 : Matrix V V ℝ) + τ • P
    Pτ ∈ Matrix.rowStochastic ℝ V ∧
      ∃ hsym : Pτ.IsSymm, Pτ.IsPrimitive ∧
        ∀ i : V, 0 < (Matrix.isHermitian_iff_isSymm.mpr hsym).eigenvalues i := by
  intro Pτ
  have hPnn : ∀ i j, 0 ≤ P i j := fun i j ↦ Matrix.nonneg_of_mem_rowStochastic hPs
  have hstoch : Pτ ∈ Matrix.rowStochastic ℝ V :=
    Matrix.convex_rowStochastic (Matrix.rowStochastic ℝ V).one_mem hPs (by linarith) hτ0.le
      (by linarith)
  have hsym : Pτ.IsSymm := by
    ext x y; simp [Pτ, Matrix.one_apply, eq_comm, hPsym.apply]
  have hnn : ∀ i j, 0 ≤ Pτ i j := fun i j ↦ Matrix.nonneg_of_mem_rowStochastic hstoch
  have hprim' : Pτ.IsPrimitive := by
    obtain ⟨_, k, hk0, hk⟩ := hPrim
    refine ⟨hnn, k, hk0, fun i j ↦ ?_⟩
    have hτP_nn : ∀ a b, 0 ≤ (τ • P) a b := fun a b ↦ mul_nonneg hτ0.le (hPnn a b)
    have hle_entry (a b : V) : (τ • P) a b ≤ Pτ a b := by
      simp only [Pτ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> linarith
    have hpow_le : ∀ (m : ℕ) (a b : V), ((τ • P) ^ m) a b ≤ (Pτ ^ m) a b := by
      intro m
      induction m with
      | zero => intro a b; simp
      | succ m ih =>
        intro a b
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_le_sum fun r _ ↦
          mul_le_mul (ih a r) (hle_entry r b) (hτP_nn r b) (Matrix.pow_apply_nonneg hnn m a r)
    have hsmul_pow : ∀ m : ℕ, (τ • P) ^ m = (τ ^ m) • (P ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih, pow_succ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ]
    have hpos : 0 < ((τ • P) ^ k) i j := by
      rw [hsmul_pow k, Matrix.smul_apply, smul_eq_mul]
      exact mul_pos (pow_pos hτ0 k) (hk i j)
    exact hpos.trans_le (hpow_le k i j)
  refine ⟨hstoch, hsym, hprim', fun i ↦ ?_⟩
  · have hHτ : Pτ.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsym
    set v : V → ℝ := ⇑(hHτ.eigenvectorBasis i)
    have hv_eig : Pτ *ᵥ v = hHτ.eigenvalues i • v := hHτ.mulVec_eigenvectorBasis i
    have hv_norm : ∑ j : V, v j ^ 2 = 1 := by
      have h1 : ‖hHτ.eigenvectorBasis i‖ = 1 := hHτ.eigenvectorBasis.orthonormal.1 i
      have h2 : ‖hHτ.eigenvectorBasis i‖ ^ 2 = 1 := by rw [h1, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h2
      simpa [v, Real.norm_eq_abs, sq_abs] using h2
    have hquad_P : |∑ j : V, v j * (P *ᵥ v) j| ≤ 1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (P *ᵥ v)
      have hPnorm : ∑ j : V, (P *ᵥ v) j ^ 2 ≤ 1 := by
        calc ∑ j : V, (∑ k : V, P j k * v k) ^ 2
          _ ≤ ∑ j : V, ∑ k : V, P j k * v k ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hconv := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun k ↦ √(P j k)) (fun k ↦ √(P j k) * v k)
              have hsum1 : ∑ k : V, √(P j k) ^ 2 = 1 := by
                simp_rw [Real.sq_sqrt (hPnn j _)]
                exact Matrix.sum_row_of_mem_rowStochastic hPs j
              have hsum2 : ∑ k : V, (√(P j k) * (√(P j k) * v k)) = ∑ k : V, P j k * v k :=
                Finset.sum_congr rfl fun k _ ↦ by
                  rw [← mul_assoc, Real.mul_self_sqrt (hPnn j k)]
              have hsum3 : ∑ k : V, (√(P j k) * v k) ^ 2 = ∑ k : V, P j k * v k ^ 2 :=
                Finset.sum_congr rfl fun k _ ↦ by
                  rw [mul_pow, Real.sq_sqrt (hPnn j k)]
              rw [hsum2, hsum1, one_mul, hsum3] at hconv
              exact hconv
          _ = ∑ k : V, (∑ j : V, P j k) * v k ^ 2 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
          _ = ∑ k : V, v k ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
              have hc : ∑ j : V, P j k = 1 := by
                simpa [hPsym.apply] using Matrix.sum_row_of_mem_rowStochastic hPs k
              rw [hc, one_mul]
          _ = 1 := hv_norm
      have hsq : (∑ j : V, v j * (P *ᵥ v) j) ^ 2 ≤ 1 := by
        calc (∑ j : V, v j * (P *ᵥ v) j) ^ 2
          _ ≤ (∑ j : V, v j ^ 2) * (∑ j : V, (P *ᵥ v) j ^ 2) := hcs
          _ ≤ 1 * 1 := by rw [hv_norm]; exact mul_le_mul_of_nonneg_left hPnorm zero_le_one
          _ = 1 := one_mul 1
      exact abs_le.mpr (abs_le_of_sq_le_sq' (hsq.trans_eq (one_pow 2).symm) zero_le_one)
    have heig_eq : hHτ.eigenvalues i = (1 - τ) + τ * (∑ j : V, v j * (P *ᵥ v) j) := by
      calc hHτ.eigenvalues i
        _ = hHτ.eigenvalues i * ∑ j : V, v j ^ 2 := by rw [hv_norm, mul_one]
        _ = ∑ j : V, v j * (hHτ.eigenvalues i • v) j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]; ring
        _ = ∑ j : V, v j * (Pτ *ᵥ v) j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [← hv_eig]
        _ = ∑ j : V, ((1 - τ) * v j ^ 2 + τ * (v j * (P *ᵥ v) j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [Pτ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq]
            ring
        _ = (1 - τ) * ∑ j : V, v j ^ 2 + τ * ∑ j : V, v j * (P *ᵥ v) j := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 - τ) + τ * ∑ j : V, v j * (P *ᵥ v) j := by rw [hv_norm, mul_one]
    have hge : -1 ≤ ∑ j : V, v j * (P *ᵥ v) j := (abs_le.mp hquad_P).1
    rw [heig_eq]
    nlinarith

end Preliminaries

/-! ### 2. Bayesian mixture model and partial ML/MAP maximizers -/

section Likelihood

/-- Classification threshold `δ = √(2 * log (((1 - p) / p) * (β / α)) / (α⁻¹ ^ 2 - β⁻¹ ^ 2))`
from Section 3.2. -/
noncomputable def thresholdDelta (α β p : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log ((1 - p) / p * (β / α)) / (α⁻¹ ^ 2 - β⁻¹ ^ 2))

/-- Definitional expansion of `thresholdDelta`. -/
theorem thresholdDelta_def (α β p : ℝ) :
    thresholdDelta α β p =
      Real.sqrt (2 * Real.log ((1 - p) / p * (β / α)) / (α⁻¹ ^ 2 - β⁻¹ ^ 2)) := by rfl

theorem thresholdDelta_pos {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) : 0 < thresholdDelta α β p := by
  have hlog : 0 < Real.log ((1 - p) / p * (β / α)) := Real.log_pos hp_thresh
  have hdiff : 0 < α⁻¹ ^ 2 - β⁻¹ ^ 2 := by
    have h1 : β⁻¹ < α⁻¹ := inv_strictAnti₀ hα hαβ
    nlinarith [inv_pos.mpr (hα.trans hαβ)]
  rw [thresholdDelta_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hlog) hdiff)

theorem sq_thresholdDelta {α β p : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) :
    thresholdDelta α β p ^ 2 =
      2 * Real.log ((1 - p) / p * (β / α)) / (α⁻¹ ^ 2 - β⁻¹ ^ 2) := by
  have hlog : 0 ≤ Real.log ((1 - p) / p * (β / α)) := (Real.log_pos hp_thresh).le
  have hdiff : 0 ≤ α⁻¹ ^ 2 - β⁻¹ ^ 2 := by
    have h1 : β⁻¹ < α⁻¹ := inv_strictAnti₀ hα hαβ
    nlinarith [inv_pos.mpr (hα.trans hαβ)]
  rw [thresholdDelta_def]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le hlog) hdiff)

/-- Univariate Gaussian density `f(y | θ, σ)` using Mathlib's `gaussianPDFReal`. -/
noncomputable def gaussianDensityAt (θ σ y : ℝ) : ℝ :=
  gaussianPDFReal θ (Real.toNNReal (σ ^ 2)) y

/-- Definitional expansion of `gaussianDensityAt`. -/
theorem gaussianDensityAt_def (θ σ y : ℝ) :
    gaussianDensityAt θ σ y = gaussianPDFReal θ (Real.toNNReal (σ ^ 2)) y := by rfl

theorem gaussianDensityAt_eq {θ σ y : ℝ} (hσ : 0 < σ) :
    gaussianDensityAt θ σ y =
      (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y - θ) ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianDensityAt_def, gaussianPDFReal.eq_1, Real.coe_toNNReal _ (sq_nonneg σ)]
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  rw [Real.sqrt_mul h2pi, Real.sqrt_sq hσ.le, mul_comm (Real.sqrt (2 * Real.pi)) σ]

theorem gaussianDensityAt_pos {θ σ y : ℝ} (hσ : 0 < σ) : 0 < gaussianDensityAt θ σ y := by
  rw [gaussianDensityAt_eq hσ]; positivity

/-- Two-point probability weights `(1 - clamp(p), clamp(p))` in `StdSimplex ℝ≥0 (Fin 2)`. -/
noncomputable def twoCompSimplex (p : ℝ) : StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm
    ![Real.toNNReal (1 - max 0 (min 1 p)), Real.toNNReal (max 0 (min 1 p))]
  nonneg _ := bot_le
  total := by
    set q := max 0 (min 1 p)
    have hq0 : 0 ≤ q := le_max_left _ _
    have hq1 : q ≤ 1 := max_le zero_le_one (min_le_left _ _)
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    ext
    simp [Real.coe_toNNReal _ (sub_nonneg.mpr hq1), Real.coe_toNNReal _ hq0]

@[simp]
theorem twoCompSimplex_weights_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((twoCompSimplex p).weights 0 : ℝ) = 1 - p := by
  simp [twoCompSimplex, min_eq_right hp1, max_eq_right hp0, sub_nonneg.mpr hp1]

@[simp]
theorem twoCompSimplex_weights_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((twoCompSimplex p).weights 1 : ℝ) = p := by
  simp [twoCompSimplex, min_eq_right hp1, hp0]

/-- Marginal Gaussian mixture PDF `f(y) = (1 - p) f(y | θ⋆, α) + p f(y | θ⋆, β)`
(equation `gaumix`) instantiated via `TauCeti.Probability.gaussianMixturePDFReal`. -/
noncomputable def gaussianMixturePDF (α β p θStar y : ℝ) : ℝ :=
  TauCeti.Probability.gaussianMixturePDFReal (twoCompSimplex p)
    (fun _ ↦ θStar) ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)] y

/-- Definitional expansion of `gaussianMixturePDF`. -/
theorem gaussianMixturePDF_def (α β p θStar y : ℝ) :
    gaussianMixturePDF α β p θStar y =
      TauCeti.Probability.gaussianMixturePDFReal (twoCompSimplex p)
        (fun _ ↦ θStar) ![Real.toNNReal (α ^ 2), Real.toNNReal (β ^ 2)] y := by rfl

theorem gaussianMixturePDF_eq {α β p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (θStar y : ℝ) :
    gaussianMixturePDF α β p θStar y =
      (1 - p) * gaussianDensityAt θStar α y + p * gaussianDensityAt θStar β y := by
  rw [gaussianMixturePDF_def, TauCeti.Probability.gaussianMixturePDFReal_def, Fin.sum_univ_two]
  simp [twoCompSimplex_weights_zero hp0 hp1, twoCompSimplex_weights_one hp0 hp1,
    gaussianDensityAt_def]

theorem gaussianMixturePDF_pos {α β p θStar y : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 < gaussianMixturePDF α β p θStar y := by
  rw [gaussianMixturePDF_def]
  rcases hp1.eq_or_lt with rfl | hp1'
  · refine TauCeti.Probability.gaussianMixturePDFReal_pos ⟨1, ?_, fun h0 ↦ ?_⟩ y
    · rw [← NNReal.coe_pos, twoCompSimplex_weights_one hp0 le_rfl]; exact one_pos
    · exact (pow_pos hβ 2).ne' (by simpa [sq_nonneg β] using congrArg NNReal.toReal h0)
  · refine TauCeti.Probability.gaussianMixturePDFReal_pos ⟨0, ?_, fun h0 ↦ ?_⟩ y
    · rw [← NNReal.coe_pos, twoCompSimplex_weights_zero hp0 hp1'.le]; linarith
    · exact (pow_pos hα 2).ne' (by simpa [sq_nonneg α] using congrArg NNReal.toReal h0)

/-- Joint density/mass `f(y, ω | θ)` for sensor measurements and binary `{α, β}` states. -/
noncomputable def jointDensity {V : Type*} [Fintype V] (y : V → ℝ) (α β p θ : ℝ)
    (ω : V → ℝ) : ℝ :=
  ∏ j : V, (if ω j = α then 1 - p else if ω j = β then p else 0) * gaussianDensityAt θ (ω j) (y j)

/-- Definitional expansion of `jointDensity`. -/
theorem jointDensity_def {V : Type*} [Fintype V] (y : V → ℝ) (α β p θ : ℝ) (ω : V → ℝ) :
    jointDensity y α β p θ ω =
      ∏ j : V, (if ω j = α then 1 - p else if ω j = β then p else 0) *
        gaussianDensityAt θ (ω j) (y j) := by rfl

/-- Rescaled joint log-likelihood `L_N(θ, ω) = N⁻¹ log f(y, ω | θ)` (equation `likelihood`). -/
noncomputable def scaledLogLikelihood {V : Type*} [Fintype V] (y : V → ℝ) (α β p θ : ℝ)
    (ω : V → ℝ) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * Real.log (jointDensity y α β p θ ω)

/-- Definitional expansion of `scaledLogLikelihood`. -/
theorem scaledLogLikelihood_def {V : Type*} [Fintype V] (y : V → ℝ) (α β p θ : ℝ)
    (ω : V → ℝ) :
    scaledLogLikelihood y α β p θ ω =
      (Fintype.card V : ℝ)⁻¹ * Real.log (jointDensity y α β p θ ω) := by rfl

/-- Explicit expansion of `L_N(θ, ω)` matching Eq. (6) with the corrected sign on
`Real.log ((1 - p) / p * (β / α))`. -/
theorem scaledLogLikelihood_eq {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (θ : ℝ) {ω : V → ℝ} (hω : ∀ j : V, ω j = α ∨ ω j = β) :
    scaledLogLikelihood y α β p θ ω =
      -(Fintype.card V : ℝ)⁻¹ * ∑ j : V,
        ((y j - θ) ^ 2 / (2 * β ^ 2) +
          (if ω j = α then
            (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
          else 0)) + Real.log (p / (β * Real.sqrt (2 * Real.pi))) := by
  have hβ : 0 < β := hα.trans hαβ
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm_pos (j : V) :
      0 < (if ω j = α then 1 - p else if ω j = β then p else 0) *
        gaussianDensityAt θ (ω j) (y j) := by
    rcases hω j with h | h
    · simp only [h, ↓reduceIte]
      exact mul_pos (sub_pos.mpr hp1) (gaussianDensityAt_pos hα)
    · simp only [h, hαβ.ne', ↓reduceIte]
      exact mul_pos hp0 (gaussianDensityAt_pos hβ)
  have hlog_prod :
      Real.log (jointDensity y α β p θ ω) =
        ∑ j : V, Real.log ((if ω j = α then 1 - p else if ω j = β then p else 0) *
          gaussianDensityAt θ (ω j) (y j)) := by
    rw [jointDensity_def]
    exact Real.log_prod fun j _ ↦ (hterm_pos j).ne'
  have hterm_log (j : V) :
      Real.log ((if ω j = α then 1 - p else if ω j = β then p else 0) *
          gaussianDensityAt θ (ω j) (y j)) =
        Real.log (p / (β * Real.sqrt (2 * Real.pi))) -
          ((y j - θ) ^ 2 / (2 * β ^ 2) +
            (if ω j = α then
              (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
            else 0)) := by
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rcases hω j with h | h
    · simp only [h, ↓reduceIte, gaussianDensityAt_eq hα]
      have hpos2 : 0 < Real.exp (-(y j - θ) ^ 2 / (2 * α ^ 2)) := Real.exp_pos _
      rw [← mul_assoc, Real.log_mul (by positivity) hpos2.ne', Real.log_exp]
      have hratio : (1 - p) * (α * Real.sqrt (2 * Real.pi))⁻¹ =
          (p / (β * Real.sqrt (2 * Real.pi))) * ((1 - p) / p * (β / α)) := by
        field_simp [hp0.ne', hα.ne', hβ.ne', hsqrt.ne']
      rw [hratio, Real.log_mul (by positivity) (by positivity)]
      ring_nf
    · simp only [h, hαβ.ne', ↓reduceIte, gaussianDensityAt_eq hβ]
      rw [← mul_assoc, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      rw [show p * (β * Real.sqrt (2 * Real.pi))⁻¹ = p / (β * Real.sqrt (2 * Real.pi)) by ring]
      ring
  rw [scaledLogLikelihood_def, hlog_prod]
  simp_rw [hterm_log, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  ring

/-- Partial maximizer `θ̂(ω) = (∑ j, y_j / ω_j^2) / (∑ j, 1 / ω_j^2)` (equation `partial max`). -/
noncomputable def thetaHat {V : Type*} [Fintype V] (y ω : V → ℝ) : ℝ :=
  (∑ j : V, y j / ω j ^ 2) / (∑ j : V, 1 / ω j ^ 2)

/-- Definitional expansion of `thetaHat`. -/
theorem thetaHat_def {V : Type*} [Fintype V] (y ω : V → ℝ) :
    thetaHat y ω = (∑ j : V, y j / ω j ^ 2) / (∑ j : V, 1 / ω j ^ 2) := by rfl

/-- Partial maximizer `ω̂(θ)_i = α` if `|y_i - θ| < δ` else `β` (equation `partial max`). -/
noncomputable def omegaHat {V : Type*} (y : V → ℝ) (α β δ θ : ℝ) (i : V) : ℝ :=
  if |y i - θ| < δ then α else β

/-- Definitional expansion of `omegaHat`. -/
theorem omegaHat_def {V : Type*} (y : V → ℝ) (α β δ θ : ℝ) :
    omegaHat y α β δ θ = fun i ↦ if |y i - θ| < δ then α else β := by rfl

@[simp]
theorem omegaHat_apply {V : Type*} (y : V → ℝ) (α β δ θ : ℝ) (i : V) :
    omegaHat y α β δ θ i = if |y i - θ| < δ then α else β := by rfl

theorem omegaHat_mem {V : Type*} (y : V → ℝ) (α β δ θ : ℝ) (i : V) :
    omegaHat y α β δ θ i = α ∨ omegaHat y α β δ θ i = β := by
  rw [omegaHat_apply]
  by_cases h : |y i - θ| < δ <;> simp [h]

theorem thetaHat_mem_range {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {ω : V → ℝ} (hω : ∀ j, ω j ≠ 0) :
    Finset.univ.inf' Finset.univ_nonempty y ≤ thetaHat y ω ∧
      thetaHat y ω ≤ Finset.univ.sup' Finset.univ_nonempty y := by
  have hden : 0 < ∑ j : V, 1 / ω j ^ 2 :=
    Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (sq_pos_of_ne_zero (hω j))) Finset.univ_nonempty
  rw [thetaHat_def, le_div_iff₀ hden, div_le_iff₀ hden, Finset.mul_sum, Finset.mul_sum]
  constructor <;> refine Finset.sum_le_sum fun j _ ↦ ?_
  · rw [mul_one_div]; exact div_le_div_of_nonneg_right
      (Finset.inf'_le y (Finset.mem_univ j)) (sq_nonneg (ω j))
  · rw [mul_one_div]; exact div_le_div_of_nonneg_right
      (Finset.le_sup' y (Finset.mem_univ j)) (sq_nonneg (ω j))

/-- For fixed `ω`, `θ ↦ L_N(θ, ω)` attains its unique global maximum at `thetaHat y ω`. -/
theorem thetaHat_isMaxOn {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    {ω : V → ℝ} (hω : ∀ j : V, ω j = α ∨ ω j = β) (θ : ℝ) :
    scaledLogLikelihood y α β p θ ω ≤ scaledLogLikelihood y α β p (thetaHat y ω) ω := by
  have hβ : 0 < β := hα.trans hαβ
  have hω_pos (j : V) : 0 < ω j := by rcases hω j with h | h <;> linarith
  have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [scaledLogLikelihood_eq y hα hαβ hp0 hp1 θ hω,
    scaledLogLikelihood_eq y hα hαβ hp0 hp1 (thetaHat y ω) hω, add_le_add_iff_right,
    neg_mul, neg_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard.le)
  have hterm (j : V) (x : ℝ) :
      (y j - x) ^ 2 / (2 * β ^ 2) +
        (if ω j = α then (y j - x) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
         else 0) =
      (y j - x) ^ 2 / (2 * ω j ^ 2) -
        (if ω j = α then Real.log ((1 - p) / p * (β / α)) else 0) := by
    rcases hω j with h | h
    · simp only [h, ↓reduceIte]; field_simp [hα.ne', hβ.ne']; ring
    · simp only [h, hαβ.ne', ↓reduceIte]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, sub_le_sub_iff_right]
  set W : ℝ := ∑ j : V, 1 / ω j ^ 2
  have hW : 0 < W :=
    Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (sq_pos_of_ne_zero (hω_pos j).ne'))
      Finset.univ_nonempty
  have hsplit (x : ℝ) :
      ∑ j : V, (y j - x) ^ 2 / (2 * ω j ^ 2) =
        (∑ j : V, (y j - thetaHat y ω) ^ 2 / (2 * ω j ^ 2)) +
          W / 2 * (x - thetaHat y ω) ^ 2 := by
    have hcross : ∑ j : V, (y j - thetaHat y ω) / ω j ^ 2 = 0 := by
      simp_rw [sub_div, Finset.sum_sub_distrib]
      have hmul_W : ∑ j : V, thetaHat y ω / ω j ^ 2 = thetaHat y ω * W := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul_W, thetaHat_def, div_mul_cancel₀ _ hW.ne', sub_self]
    calc ∑ j : V, (y j - x) ^ 2 / (2 * ω j ^ 2)
      _ = ∑ j : V, ((y j - thetaHat y ω) ^ 2 / (2 * ω j ^ 2) -
            (x - thetaHat y ω) * ((y j - thetaHat y ω) / ω j ^ 2) +
            1 / ω j ^ 2 / 2 * (x - thetaHat y ω) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [(hω_pos j).ne']; ring
      _ = (∑ j : V, (y j - thetaHat y ω) ^ 2 / (2 * ω j ^ 2)) -
            (x - thetaHat y ω) * (∑ j : V, (y j - thetaHat y ω) / ω j ^ 2) +
            (∑ j : V, 1 / ω j ^ 2) / 2 * (x - thetaHat y ω) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_div, ← Finset.sum_mul]
      _ = (∑ j : V, (y j - thetaHat y ω) ^ 2 / (2 * ω j ^ 2)) +
            W / 2 * (x - thetaHat y ω) ^ 2 := by
          rw [hcross, mul_zero, sub_zero]
  rw [hsplit (thetaHat y ω), hsplit θ]
  have hnonneg : 0 ≤ W / 2 * (θ - thetaHat y ω) ^ 2 := mul_nonneg (half_pos hW).le (sq_nonneg _)
  linarith

/-- For fixed `θ`, `ω ↦ L_N(θ, ω)` is maximized over `{α, β}^V` at `omegaHat y α β δ θ`. -/
theorem omegaHat_isMaxOn {V : Type*} [Fintype V] [Nonempty V] (y : V → ℝ)
    {α β p : ℝ} (hα : 0 < α) (hαβ : α < β) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_thresh : 1 < (1 - p) / p * (β / α)) (θ : ℝ) {ω : V → ℝ}
    (hω : ∀ j : V, ω j = α ∨ ω j = β) :
    scaledLogLikelihood y α β p θ ω ≤
      scaledLogLikelihood y α β p θ (omegaHat y α β (thresholdDelta α β p) θ) := by
  set δ := thresholdDelta α β p
  have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff_pos : 0 < α⁻¹ ^ 2 - β⁻¹ ^ 2 := by
    have h1 : β⁻¹ < α⁻¹ := inv_strictAnti₀ hα hαβ
    nlinarith [inv_pos.mpr (hα.trans hαβ)]
  have hδ_sq : δ ^ 2 = 2 * Real.log ((1 - p) / p * (β / α)) / (α⁻¹ ^ 2 - β⁻¹ ^ 2) :=
    sq_thresholdDelta hα hαβ hp_thresh
  have hδ_pos : 0 < δ := thresholdDelta_pos hα hαβ hp_thresh
  have hkey (j : V) :
      (if omegaHat y α β δ θ j = α then
        (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
      else 0) ≤
      (if ω j = α then
        (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α))
      else 0) := by
    have hlog : Real.log ((1 - p) / p * (β / α)) = (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * δ ^ 2 := by
      calc Real.log ((1 - p) / p * (β / α))
        _ = ((α⁻¹ ^ 2 - β⁻¹ ^ 2) / (α⁻¹ ^ 2 - β⁻¹ ^ 2)) * Real.log ((1 - p) / p * (β / α)) := by
            rw [div_self hdiff_pos.ne', one_mul]
        _ = (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 *
              (2 * Real.log ((1 - p) / p * (β / α)) / (α⁻¹ ^ 2 - β⁻¹ ^ 2)) := by ring
        _ = (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * δ ^ 2 := by rw [← hδ_sq]
    have hsign :
        (y j - θ) ^ 2 / 2 * (α⁻¹ ^ 2 - β⁻¹ ^ 2) - Real.log ((1 - p) / p * (β / α)) =
          (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * ((y j - θ) ^ 2 - δ ^ 2) := by
      rw [hlog]; ring
    rw [hsign]
    have hlt_iff : |y j - θ| < δ ↔ (y j - θ) ^ 2 < δ ^ 2 := by
      rw [sq_lt_sq, abs_of_pos hδ_pos]
    by_cases h : |y j - θ| < δ
    · have h1 : omegaHat y α β δ θ j = α := by simp [omegaHat_apply, h]
      have hsq : (y j - θ) ^ 2 - δ ^ 2 ≤ 0 := sub_nonpos.mpr (hlt_iff.mp h).le
      have hval : (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * ((y j - θ) ^ 2 - δ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (half_pos hdiff_pos).le hsq
      simp only [h1, ↓reduceIte]
      split_ifs <;> linarith
    · have h1 : omegaHat y α β δ θ j = β := by simp [omegaHat_apply, h]
      have hsq : 0 ≤ (y j - θ) ^ 2 - δ ^ 2 := sub_nonneg.mpr (not_lt.mp (mt hlt_iff.mpr h))
      have hval : 0 ≤ (α⁻¹ ^ 2 - β⁻¹ ^ 2) / 2 * ((y j - θ) ^ 2 - δ ^ 2) :=
        mul_nonneg (half_pos hdiff_pos).le hsq
      simp only [h1, hαβ.ne', ↓reduceIte]
      split_ifs <;> linarith
  rw [scaledLogLikelihood_eq y hα hαβ hp0 hp1 θ hω,
    scaledLogLikelihood_eq y hα hαβ hp0 hp1 θ (omegaHat_mem y α β δ θ),
    add_le_add_iff_right, neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ add_le_add le_rfl (hkey j)) (inv_nonneg.mpr hcard.le)

end Likelihood

end Papers.arxiv_1206_3793
