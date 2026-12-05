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

public import Papers.arxiv_1206_3793.Algorithm
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Consensus Dynamics and Asymptotic Agreement of IA

Formalizes Section 4.2 and Appendix A (Eq. (20)–Corollary A.5) of
Fagnani, Fosson, and Ravazzi (`arXiv:1206.3793v1`) under standard Lean axioms, reusing
`Matrix.consensusProjMatrix` (`PaperLib.LinearAlgebra.Matrix.ConsensusProjection`) and
`ProbabilityTheory.sampleMean` / `ProbabilityTheory.centerVec`
(`PaperLib.Statistics.Clustering.Standardization`).
-/

public section

namespace Papers.arxiv_1206_3793

open Asymptotics Filter Finset ProbabilityTheory Real
open scoped Matrix InnerProductSpace RealInnerProductSpace Topology

theorem consensusProjMatrix_mulVec_eq_centerVec {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) : Matrix.consensusProjMatrix V *ᵥ x = centerVec x := by
  ext i; rw [Matrix.consensusProjMatrix_mulVec_apply, centerVec_apply, sampleMean_apply]

theorem sum_consensusProjMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V] (x : V → ℝ) :
    ∑ i : V, (Matrix.consensusProjMatrix V *ᵥ x) i = 0 := by
  rw [consensusProjMatrix_mulVec_eq_centerVec]; exact sum_centerVec x

theorem consensusProjMatrix_mulVec_comm_of_rowStochastic_isSymm {V : Type*} [Fintype V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (x : V → ℝ) :
    Matrix.consensusProjMatrix V *ᵥ (P *ᵥ x) = P *ᵥ (Matrix.consensusProjMatrix V *ᵥ x) := by
  ext i
  rw [consensusProjMatrix_mulVec_eq_centerVec, consensusProjMatrix_mulVec_eq_centerVec,
    centerVec_apply, sampleMean_mulVec_of_rowStochastic_isSymm hPs hPsym x]
  simp only [Matrix.mulVec, dotProduct, centerVec_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hPs i, one_mul]

theorem euclidNormSq_consensusProjMatrix_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) :
    ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x)‖ ^ 2 =
      ∑ i : V, (x i - sampleMean x) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Matrix.consensusProjMatrix_mulVec_apply, sampleMean_apply]

theorem norm_toLp_consensusProjMatrix_mulVec_le {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) :
    ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), euclidNormSq_consensusProjMatrix_mulVec,
    EuclideanSpace.real_norm_sq_eq]
  have h1 := Matrix.dotProduct_consensusProjMatrix_mulVec x
  have h2 := Matrix.dotProduct_consensusProjMatrix_mulVec_eq_sub x
  simp only [dotProduct, Matrix.consensusProjMatrix_mulVec_apply, sampleMean_apply, sq] at h1 h2 ⊢
  rw [← h1, h2]
  linarith [sq_nonneg (∑ i : V, Matrix.consensusUnitVec V i * x i)]

theorem abs_apply_le_norm_toLp {V : Type*} [Fintype V] (z : V → ℝ) (i : V) :
    |z i| ≤ ‖WithLp.toLp 2 z‖ := by
  have hsq : z i ^ 2 ≤ ‖WithLp.toLp 2 z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by simpa [sq_abs] using hsq) (norm_nonneg _))

private lemma norm_toLp_le_sum_abs {V : Type*} [Fintype V] (z : V → ℝ) :
    ‖WithLp.toLp 2 z‖ ≤ ∑ i : V, |z i| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i)),
    EuclideanSpace.real_norm_sq_eq]
  simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i ↦ |z i|) (fun _ _ ↦ abs_nonneg _)

/-! ### Spectral contraction and eigenvector decomposition -/

theorem isStochasticMatrix_of_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) :
    ProbabilityTheory.IsStochasticMatrix P :=
  ⟨fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hPs,
   fun i ↦ Matrix.sum_row_of_mem_rowStochastic hPs i⟩

theorem eigenvectorBasis_const_of_eigenvalue_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {j : V}
    (hj : (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j = 1) (a b : V) :
    (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j a =
      (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j b := by
  set v : V → ℝ := ((Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j).ofLp
  have hv : P *ᵥ v = v := by
    simpa [v, hj] using (Matrix.isHermitian_iff_isSymm.mpr hPsym).mulVec_eigenvectorBasis j
  have : Nonempty V := ⟨a⟩; obtain ⟨_, k, _, hk⟩ := hPrim
  have hPpow (m : ℕ) : P ^ m *ᵥ v = v := by
    induction m with | zero => simp | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hv]
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  have hconst (x : V) : v x = v a₀ := by
    have hsum : ∑ y : V, (P ^ k) a₀ y * (v a₀ - v y) = 0 := by
      have hrow := Matrix.sum_row_of_mem_rowStochastic (pow_mem hPs k) a₀
      have hmul : ∑ y : V, (P ^ k) a₀ y * v y = v a₀ := congrFun (hPpow k) a₀
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul]; linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg (hk a₀ y).le
      (sub_nonneg.mpr (ha₀.symm ▸ Finset.le_sup' v (Finset.mem_univ y)))).mp hsum x (mem_univ x)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (hk a₀ x).ne')).symm
  exact (hconst a).trans (hconst b).symm

private lemma inner_toLp_eq_sum {V : Type*} [Fintype V] (u : EuclideanSpace ℝ V) (z : V → ℝ) :
    ⟪u, WithLp.toLp 2 z⟫_ℝ = ∑ i : V, z i * u i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

theorem inner_eigenvectorBasis_eq_zero_of_eigenvalue_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {j : V}
    (hj : (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvalues j = 1)
    {z : V → ℝ} (hz : ∑ i : V, z i = 0) :
    ⟪(Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j, WithLp.toLp 2 z⟫_ℝ = 0 := by
  rw [inner_toLp_eq_sum]
  simp_rw [fun i ↦ eigenvectorBasis_const_of_eigenvalue_eq_one hPs hPsym hPrim hj i j,
    ← Finset.sum_mul, hz, zero_mul]

private lemma inner_eigenvectorBasis_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPsym : P.IsSymm) (j : V) (z : V → ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
    ⟪hH.eigenvectorBasis j, WithLp.toLp 2 (P *ᵥ z)⟫_ℝ =
      hH.eigenvalues j * ⟪hH.eigenvectorBasis j, WithLp.toLp 2 z⟫_ℝ := by
  intro hH; rw [inner_toLp_eq_sum, inner_toLp_eq_sum, Finset.mul_sum]
  simp_rw [Matrix.mulVec, dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrFun (hH.mulVec_eigenvectorBasis j) k
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
  have heq : ∑ i : V, P i k * z k * hH.eigenvectorBasis j i =
      z k * ∑ i : V, P k i * hH.eigenvectorBasis j i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hPsym.apply k i]; ring
  rw [heq, hk]; ring

private lemma inner_eigenvectorBasis_pow_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPsym : P.IsSymm) (j : V) (t : ℕ) (z : V → ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
    ⟪hH.eigenvectorBasis j, WithLp.toLp 2 (P ^ t *ᵥ z)⟫_ℝ =
      hH.eigenvalues j ^ t * ⟪hH.eigenvectorBasis j, WithLp.toLp 2 z⟫_ℝ := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro hH; rw [pow_succ', ← Matrix.mulVec_mulVec, inner_eigenvectorBasis_mulVec hPsym j, ih,
      pow_succ', mul_assoc]

theorem eigenvectorBasis_pow_mulVec_consensusProjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) (t : ℕ) (x : V → ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
    WithLp.toLp 2 (P ^ t *ᵥ (Matrix.consensusProjMatrix V *ᵥ x)) =
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j ≠ 1),
        (hH.eigenvalues j ^ t * ⟪hH.eigenvectorBasis j, WithLp.toLp 2 x⟫_ℝ) •
          hH.eigenvectorBasis j := by
  intro hH
  rw [← hH.eigenvectorBasis.sum_repr'
      (WithLp.toLp 2 (P ^ t *ᵥ (Matrix.consensusProjMatrix V *ᵥ x))),
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : V ↦ hH.eigenvalues j ≠ 1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : V ↦ ¬ hH.eigenvalues j ≠ 1),
      ⟪hH.eigenvectorBasis j,
        WithLp.toLp 2 (P ^ t *ᵥ (Matrix.consensusProjMatrix V *ᵥ x))⟫_ℝ •
        hH.eigenvectorBasis j = 0 := Finset.sum_eq_zero fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    have hz0 := inner_eigenvectorBasis_eq_zero_of_eigenvalue_eq_one hPs hPsym hPrim hj
      (sum_consensusProjMatrix_mulVec x)
    rw [inner_eigenvectorBasis_pow_mulVec hPsym, hz0, mul_zero, zero_smul]
  rw [hzero, add_zero]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have h1 : ⟪hH.eigenvectorBasis j, WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))⟫_ℝ = 0 := by
    have hP1 : P *ᵥ (fun _ : V ↦ (1 : ℝ)) = fun _ : V ↦ 1 := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.sum_row_of_mem_rowStochastic hPs i]
    have heq := inner_eigenvectorBasis_mulVec hPsym j (fun _ : V ↦ 1); rw [hP1] at heq
    exact (mul_eq_zero.mp (by linarith : (hH.eigenvalues j - 1) * _ = 0)).resolve_left
      (sub_ne_zero.mpr hj)
  have hsplit : WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ x) =
      WithLp.toLp 2 x - sampleMean x • WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)) := by
    ext i; simp [consensusProjMatrix_mulVec_eq_centerVec, centerVec_apply]
  rw [inner_eigenvectorBasis_pow_mulVec hPsym, hsplit, inner_sub_right, inner_smul_right, h1,
    mul_zero, sub_zero]

theorem pow_mulVec_consensusProjMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) (t : ℕ) (x : V → ℝ) (i₀ : V) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
    (P ^ t *ᵥ (Matrix.consensusProjMatrix V *ᵥ x)) i₀ =
      ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j ≠ 1),
        hH.eigenvalues j ^ t * ⟪hH.eigenvectorBasis j, WithLp.toLp 2 x⟫_ℝ *
          hH.eigenvectorBasis j i₀ := by
  intro hH
  simpa [Finset.sum_apply, mul_assoc] using congrArg (fun v : EuclideanSpace ℝ V ↦ v.ofLp i₀)
    (eigenvectorBasis_pow_mulVec_consensusProjMatrix hPs hPsym hPrim t x)

private lemma inner_eigenvectorBasis_toLp_piSingle {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPsym : P.IsSymm) (j i₀ : V) (c : ℝ) :
    ⟪(Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j,
      WithLp.toLp 2 (Pi.single i₀ c)⟫_ℝ =
      c * (Matrix.isHermitian_iff_isSymm.mpr hPsym).eigenvectorBasis j i₀ := by
  rw [inner_toLp_eq_sum]; simp [Pi.single_apply]

theorem pow_mulVec_consensusProjMatrix_piSingle_apply {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) (t : ℕ) (i₀ : V) (c : ℝ) :
    let hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
    (P ^ t *ᵥ (Matrix.consensusProjMatrix V *ᵥ Pi.single i₀ c)) i₀ =
      c * ∑ j ∈ Finset.univ.filter (fun j : V ↦ hH.eigenvalues j ≠ 1),
        hH.eigenvalues j ^ t * (hH.eigenvectorBasis j i₀) ^ 2 := by
  intro hH
  rw [pow_mulVec_consensusProjMatrix_apply hPs hPsym hPrim t (Pi.single i₀ c) i₀, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_eigenvectorBasis_toLp_piSingle hPsym]; ring

theorem secondEigenvalueAbs_lt_one_of_mem_rowStochastic_isPrimitive {V : Type*} [Fintype V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V)
    (hPrim : P.IsPrimitive) : P.secondEigenvalueAbs < 1 :=
  Matrix.secondEigenvalueAbs_lt_one_of_isPrimitive
    (isStochasticMatrix_of_mem_rowStochastic hPs) hPrim

theorem norm_toLp_pow_mulVec_le_secondEigenvalueAbs {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) (t : ℕ) {z : V → ℝ} (hz : ∑ i : V, z i = 0) :
    ‖WithLp.toLp 2 (P ^ t *ᵥ z)‖ ≤ P.secondEigenvalueAbs ^ t * ‖WithLp.toLp 2 z‖ := by
  set hH := Matrix.isHermitian_iff_isSymm.mpr hPsym
  have hρ_nn : 0 ≤ P.secondEigenvalueAbs := Matrix.secondEigenvalueAbs_nonneg P
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg hρ_nn t) (norm_nonneg _)),
    ← hH.eigenvectorBasis.sum_sq_inner_right (WithLp.toLp 2 (P ^ t *ᵥ z)),
    mul_pow, ← hH.eigenvectorBasis.sum_sq_inner_right (WithLp.toLp 2 z), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [inner_eigenvectorBasis_pow_mulVec hPsym j t z]
  by_cases hj : hH.eigenvalues j = 1
  · rw [inner_eigenvectorBasis_eq_zero_of_eigenvalue_eq_one hPs hPsym hPrim hj hz, mul_zero,
      sq, mul_zero]; positivity
  · have hmem : (hH.eigenvalues j : ℂ) ∈ spectrum ℂ (P.map Complex.ofReal) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
        show (P.map Complex.ofReal).charpoly = P.charpoly.map Complex.ofRealHom from
          Matrix.charpoly_map P Complex.ofRealHom, hH.charpoly_eq]
      simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.IsRoot.def, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
      exact ⟨j, by simp⟩
    have habs : |hH.eigenvalues j| ≤ P.secondEigenvalueAbs := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        Matrix.norm_le_secondEigenvalueAbs_of_mem_spectrum hmem (by exact_mod_cast hj)
    have hpow : (hH.eigenvalues j ^ t) ^ 2 ≤ (P.secondEigenvalueAbs ^ t) ^ 2 := by
      rw [← sq_abs (hH.eigenvalues j ^ t), abs_pow]; gcongr
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)

/-! ### Admissible step sizes and product decay (Eq. (20)) -/

/-- Admissible step-size sequence `γ : ℕ → ℝ` for stochastic consensus algorithms. -/
structure IsAdmissibleStepSize (γ : ℕ → ℝ) : Prop where
  mem_Ioo : ∀ t : ℕ, γ t ∈ Set.Ioo 0 1
  tendsto_zero : Tendsto γ atTop (𝓝 0)
  eventually_ge_inv : ∀ᶠ (t : ℕ) in atTop, (t : ℝ)⁻¹ ≤ γ t
  tendsto_ratio : Tendsto (fun t ↦ γ (t + 1) / γ t) atTop (𝓝 1)

theorem IsAdmissibleStepSize.pos {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (t : ℕ) : 0 < γ t :=
  (hγ.mem_Ioo t).1
theorem IsAdmissibleStepSize.lt_one {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (t : ℕ) : γ t < 1 :=
  (hγ.mem_Ioo t).2

theorem isAdmissibleStepSize_rpow_neg {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    IsAdmissibleStepSize (fun t : ℕ ↦ ((t + 2 : ℕ) : ℝ) ^ (-ζ)) where
  mem_Ioo t := by
    have hgt : (1 : ℝ) < ((t + 2 : ℕ) : ℝ) := by norm_cast; omega
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hgt) _,
      Real.rpow_lt_one_of_one_lt_of_neg hgt (neg_lt_zero.mpr hζ0)⟩
  tendsto_zero := (tendsto_rpow_neg_atTop hζ0).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  eventually_ge_inv := by
    have hgrow := (tendsto_rpow_atTop (sub_pos.mpr hζ1)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [hgrow.eventually_ge_atTop ((2 : ℝ) ^ ζ), eventually_ge_atTop 2] with t ht ht2
    have ht_pos : (0 : ℝ) < t := by norm_cast; omega
    have hrpow : (2 * (t : ℝ)) ^ (-ζ) ≤ ((t + 2 : ℕ) : ℝ) ^ (-ζ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by norm_cast; omega) (neg_nonpos.mpr hζ0.le)
    have hmul := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg zero_le_two (-ζ))
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero] at hmul
    have h1 : (1 : ℝ) ≤ (t : ℝ) * (2 * (t : ℝ)) ^ (-ζ) := hmul.trans_eq <| by
      dsimp only [Function.comp_apply]
      rw [show (1 : ℝ) - ζ = -ζ + 1 by ring, Real.rpow_add_one ht_pos.ne',
        Real.mul_rpow zero_le_two ht_pos.le]; ring
    exact ((inv_le_iff_one_le_mul₀' ht_pos).mpr h1).trans hrpow
  tendsto_ratio := by
    have hfrac : Tendsto (fun t : ℕ ↦ ((t + 3 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      rw [show (fun t : ℕ ↦ ((t + 3 : ℕ) : ℝ) / ((t + 2 : ℕ) : ℝ)) =
          fun t : ℕ ↦ 1 + ((t + 2 : ℕ) : ℝ)⁻¹ by ext t; push_cast; field_simp; ring]
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)))
    have hcomp := ((Real.continuousAt_rpow_const 1 (-ζ) (Or.inl one_ne_zero)).tendsto.comp hfrac)
    rw [Real.one_rpow] at hcomp
    exact hcomp.congr' (Eventually.of_forall fun t ↦ by
      simp only [Function.comp_apply]
      rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_add])

theorem prod_one_sub_le_div {γ : ℕ → ℝ} {t₀ t : ℕ} (ht₀ : 1 ≤ t₀) (ht : t₀ ≤ t)
    (hγ_lt : ∀ s ∈ Finset.Ico t₀ t, γ s < 1)
    (hγ_inv : ∀ s ∈ Finset.Ico t₀ t, (s : ℝ)⁻¹ ≤ γ s) :
    ∏ s ∈ Finset.Ico t₀ t, (1 - γ s) ≤ (t₀ : ℝ) / (t : ℝ) := by
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (ht₀.trans ht)
  have hprod : ∏ s ∈ Finset.Ico t₀ t, (1 - γ s) ≤ ∏ s ∈ Finset.Ico t₀ t, Real.exp (-(s : ℝ)⁻¹) :=
    Finset.prod_le_prod₀ (fun s hs ↦ sub_nonneg.mpr (hγ_lt s hs).le) fun s hs ↦ by
      linarith [hγ_inv s hs, Real.add_one_le_exp (-(s : ℝ)⁻¹)]
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod
  have hlog : Real.log ((t : ℝ) / (t₀ : ℝ)) ≤ ∑ s ∈ Finset.Ico t₀ t, (s : ℝ)⁻¹ := by
    have htele : ∑ s ∈ Finset.Ico t₀ t, (Real.log ((s + 1 : ℕ) : ℝ) - Real.log (s : ℝ)) =
        Real.log (t : ℝ) - Real.log (t₀ : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simpa [Nat.add_assoc, Nat.add_sub_of_le ht] using
        Finset.sum_range_sub (fun k ↦ Real.log ((t₀ + k : ℕ) : ℝ)) (t - t₀)
    rw [Real.log_div ht_pos.ne' ht₀_pos.ne', ← htele]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (ht₀.trans (Finset.mem_Ico.mp hs).1)
    have hs1 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos s)
    have hsub := Real.log_le_sub_one_of_pos (div_pos hs1 hs0)
    rw [Real.log_div hs1.ne' hs0.ne'] at hsub
    exact hsub.trans_eq (by push_cast; field_simp [hs0.ne']; ring)
  exact (hprod.trans (Real.exp_le_exp.mpr (neg_le_neg hlog))).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (div_pos ht_pos ht₀_pos), inv_div])

theorem prod_one_sub_le_mul_step {γ : ℕ → ℝ} {t₀ t : ℕ} (ht₀ : 1 ≤ t₀) (ht : t₀ ≤ t)
    (hγ_lt : ∀ s ∈ Finset.Ico t₀ t, γ s < 1)
    (hγ_inv : ∀ s ∈ Finset.Ico t₀ t, (s : ℝ)⁻¹ ≤ γ s) (ht_inv : (t : ℝ)⁻¹ ≤ γ t) :
    ∏ s ∈ Finset.Ico t₀ t, (1 - γ s) ≤ (t₀ : ℝ) * γ t :=
  (prod_one_sub_le_div ht₀ ht hγ_lt hγ_inv).trans
    (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left ht_inv (Nat.cast_nonneg _))

theorem prod_one_sub_isBigO {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (t₀ : ℕ) :
    (fun t : ℕ ↦ ∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) =O[atTop] γ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hγ.eventually_ge_inv
  set t₁ : ℕ := max (max t₀ 1) N
  refine IsBigO.of_bound ((∏ s ∈ Finset.Ico t₀ t₁, (1 - γ s)) * (t₁ : ℝ)) ?_
  filter_upwards [eventually_ge_atTop t₁] with t ht
  have hsplit := (Finset.prod_Ico_consecutive (fun s ↦ 1 - γ s)
    ((le_max_left _ _).trans (le_max_left _ _)) ht).symm
  have hpref : 0 ≤ ∏ s ∈ Finset.Ico t₀ t₁, (1 - γ s) :=
    Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (hγ.lt_one s).le
  have hsuf : 0 ≤ ∏ s ∈ Finset.Ico t₁ t, (1 - γ s) :=
    Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (hγ.lt_one s).le
  have hle := prod_one_sub_le_mul_step ((le_max_right _ _).trans (le_max_left _ _)) ht
    (fun s _ ↦ hγ.lt_one s) (fun s hs ↦ hN s ((le_max_right _ _).trans (Finset.mem_Ico.mp hs).1))
    (hN t ((le_max_right _ _).trans ht))
  rw [Real.norm_of_nonneg (hsplit ▸ mul_nonneg hpref hsuf), Real.norm_of_nonneg (hγ.pos t).le,
    hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle hpref

theorem tendsto_prod_one_sub_zero {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (t₀ : ℕ) :
    Tendsto (fun t : ℕ ↦ ∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) atTop (𝓝 0) :=
  (prod_one_sub_isBigO hγ t₀).trans_tendsto hγ.tendsto_zero

/-! ### Main consensus lemmas (`retta`, `input_costante`, `rapportomedie`, corollaries) -/

private lemma isBigO_apply_of_norm_toLp {V : Type*} [Fintype V] {f : ℕ → V → ℝ} {γ : ℕ → ℝ}
    (h : (fun t ↦ ‖WithLp.toLp 2 (f t)‖) =O[atTop] γ) (i : V) : (fun t ↦ f t i) =O[atTop] γ :=
  (IsBigO.of_norm_le fun t ↦
    (Real.norm_eq_abs _).trans_le (abs_apply_le_norm_toLp (f t) i)).trans h

private lemma inv_isBigO_one_of_eventually_pos_le {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ᶠ t in atTop, c ≤ f t) : (fun t : ℕ ↦ (f t)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound c⁻¹ ?_; filter_upwards [hf] with t ht
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_inv, abs_of_pos (hc.trans_le ht)]
  exact inv_anti₀ hc ht

theorem consensusProjMatrix_linearConsensusSeq_eq {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm) (γ : ℕ → ℝ)
    (u : ℕ → V → ℝ) (x₀ : V → ℝ) {t₀ t : ℕ} (ht : t₀ ≤ t) :
    Matrix.consensusProjMatrix V *ᵥ linearConsensusSeq P γ u x₀ t =
      (∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) •
        (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ linearConsensusSeq P γ u x₀ t₀)) +
        ∑ s ∈ Finset.Ico t₀ t, ((∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k)) * γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t hle ih =>
    rw [linearConsensusSeq_succ, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      consensusProjMatrix_mulVec_comm_of_rowStochastic_isSymm hPs hPsym, ih, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_sum, smul_add, smul_smul, Finset.smul_sum]
    have ht1 : ((1 - γ t) * ∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) •
        (P *ᵥ (P ^ (t - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ
          linearConsensusSeq P γ u x₀ t₀))) =
        (∏ s ∈ Finset.Ico t₀ (t + 1), (1 - γ s)) •
          (P ^ (t + 1 - t₀) *ᵥ (Matrix.consensusProjMatrix V *ᵥ
            linearConsensusSeq P γ u x₀ t₀)) := by
      rw [Finset.prod_Ico_succ_top hle, mul_comm, show t + 1 - t₀ = (t - t₀) + 1 by omega,
        pow_succ', ← Matrix.mulVec_mulVec]
    have ht2 : ∑ s ∈ Finset.Ico t₀ t, (1 - γ t) • (P *ᵥ
        (((∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k)) * γ s) •
          (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)))) =
        ∑ s ∈ Finset.Ico t₀ t, ((∏ k ∈ Finset.Ico (s + 1) (t + 1), (1 - γ k)) * γ s) •
          (P ^ (t + 1 - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hs_lt : s < t := (Finset.mem_Ico.mp hs).2
        rw [Matrix.mulVec_smul, smul_smul, Finset.prod_Ico_succ_top hs_lt,
          show t + 1 - 1 - s = (t - 1 - s) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec]
        congr 1; ring
    rw [ht1, ht2, add_assoc, Finset.sum_Ico_succ_top hle]; simp

theorem consensusProjMatrix_linearConsensusSeq_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {u : ℕ → V → ℝ}
    (hbd : ∃ K : ℝ, ∀ t : ℕ, ‖WithLp.toLp 2 (u t)‖ ≤ K) (x₀ : V → ℝ) :
    (fun t : ℕ ↦ ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ
      linearConsensusSeq P γ u x₀ t)‖) =O[atTop] γ := by
  obtain ⟨K, hK⟩ := hbd
  let K₀ := max K 0; have hKu (t : ℕ) : ‖WithLp.toLp 2 (u t)‖ ≤ K₀ := (hK t).trans (le_max_left _ _)
  let ρ := P.secondEigenvalueAbs; have hρ_nn : 0 ≤ ρ := Matrix.secondEigenvalueAbs_nonneg P
  have hρ_lt : ρ < 1 := secondEigenvalueAbs_lt_one_of_mem_rowStochastic_isPrimitive hPs hPrim
  let ε := (1 - ρ) / 2; have h1ε_pos : 0 < 1 - ε := by dsimp [ε]; linarith
  obtain ⟨t₀, ht₀_ge⟩ := eventually_atTop.mp ((hγ.tendsto_ratio.eventually
    (le_mem_nhds (show 1 - ε < 1 by dsimp [ε]; linarith))).and hγ.eventually_ge_inv)
  set t₁ := max t₀ 1
  have hγ_back (s t : ℕ) (hs : t₁ ≤ s) (hst : s ≤ t) : γ s ≤ (1 - ε)⁻¹ ^ (t - s) * γ t := by
    induction t, hst using Nat.le_induction with
    | base => simp
    | succ t hle ih =>
      have h1 := (le_div_iff₀ (hγ.pos t)).mp ((ht₀_ge t ((le_max_left _ _).trans (hs.trans hle))).1)
      have hstep : γ t ≤ (1 - ε)⁻¹ * γ (t + 1) :=
        (by field_simp [h1ε_pos.ne'] : γ t = (1 - ε)⁻¹ * ((1 - ε) * γ t)).trans_le
          (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1ε_pos.le))
      exact (ih.trans (mul_le_mul_of_nonneg_left hstep (by positivity))).trans_eq
        (by rw [show t + 1 - s = (t - s) + 1 by omega, pow_succ']; ring)
  let r := ρ / (1 - ε); have hr_lt : r < 1 := (div_lt_one h1ε_pos).mpr (by dsimp [ε]; linarith)
  set C := (t₁ : ℝ) * ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ
    linearConsensusSeq P γ u x₀ t₁)‖ + K₀ * (1 - ε)⁻¹ * (1 - r)⁻¹
  refine IsBigO.of_bound C ?_; filter_upwards [eventually_ge_atTop t₁] with t ht
  have hnorm_le : ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ
        linearConsensusSeq P γ u x₀ t)‖ ≤
      (∏ s ∈ Finset.Ico t₁ t, (1 - γ s)) *
        ‖WithLp.toLp 2 (P ^ (t - t₁) *ᵥ (Matrix.consensusProjMatrix V *ᵥ
          linearConsensusSeq P γ u x₀ t₁))‖ +
      ∑ s ∈ Finset.Ico t₁ t, ((∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k)) * γ s) *
        ‖WithLp.toLp 2 (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))‖ := by
    have htoLp := congrArg (WithLp.toLp 2)
      (consensusProjMatrix_linearConsensusSeq_eq hPs hPsym γ u x₀ ht)
    simp only [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_sum] at htoLp; rw [htoLp]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg
        (Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (hγ.lt_one s).le)]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ ↦
        sub_nonneg.mpr (hγ.lt_one k).le) (hγ.pos s).le)]
  have hfirst : (∏ s ∈ Finset.Ico t₁ t, (1 - γ s)) *
      ‖WithLp.toLp 2 (P ^ (t - t₁) *ᵥ (Matrix.consensusProjMatrix V *ᵥ
        linearConsensusSeq P γ u x₀ t₁))‖ ≤
      (t₁ : ℝ) * ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ
        linearConsensusSeq P γ u x₀ t₁)‖ * γ t := by
    have hprod := prod_one_sub_le_mul_step (le_max_right _ _) ht (fun s _ ↦ hγ.lt_one s)
      (fun s hs ↦ (ht₀_ge s ((le_max_left _ _).trans (Finset.mem_Ico.mp hs).1)).2)
      ((ht₀_ge t ((le_max_left _ _).trans ht)).2)
    have hcontr : ‖WithLp.toLp 2 (P ^ (t - t₁) *ᵥ
        (Matrix.consensusProjMatrix V *ᵥ linearConsensusSeq P γ u x₀ t₁))‖ ≤
        ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ linearConsensusSeq P γ u x₀ t₁)‖ :=
      (norm_toLp_pow_mulVec_le_secondEigenvalueAbs hPs hPsym hPrim (t - t₁)
        (sum_consensusProjMatrix_mulVec _)).trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ hρ_nn hρ_lt.le))
    exact (mul_le_mul hprod hcontr (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hγ.pos t).le)).trans_eq (by ring)
  have hsecond : ∑ s ∈ Finset.Ico t₁ t, ((∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k)) * γ s) *
        ‖WithLp.toLp 2 (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))‖ ≤
      (K₀ * (1 - ε)⁻¹ * (1 - r)⁻¹) * γ t := by
    have hterm (s : ℕ) (hs : s ∈ Finset.Ico t₁ t) :
        ((∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k)) * γ s) *
          ‖WithLp.toLp 2 (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))‖ ≤
        (K₀ * (1 - ε)⁻¹ * γ t) * r ^ (t - 1 - s) := by
      obtain ⟨hs_ge, hs_lt⟩ := Finset.mem_Ico.mp hs
      have hprod1 : ∏ k ∈ Finset.Ico (s + 1) t, (1 - γ k) ≤ 1 :=
        (Finset.prod_le_prod₀ (fun k _ ↦ sub_nonneg.mpr (hγ.lt_one k).le)
          fun k _ ↦ sub_le_self (1 : ℝ) (hγ.pos k).le).trans_eq Finset.prod_const_one
      have hγs : γ s ≤ (1 - ε)⁻¹ * (1 - ε)⁻¹ ^ (t - 1 - s) * γ t :=
        (hγ_back s t hs_ge hs_lt.le).trans_eq
          (by rw [show t - s = (t - 1 - s) + 1 by omega, pow_succ'])
      have hcontr : ‖WithLp.toLp 2 (P ^ (t - 1 - s) *ᵥ (Matrix.consensusProjMatrix V *ᵥ u s))‖ ≤
          ρ ^ (t - 1 - s) * K₀ :=
        (norm_toLp_pow_mulVec_le_secondEigenvalueAbs hPs hPsym hPrim (t - 1 - s)
          (sum_consensusProjMatrix_mulVec _)).trans (mul_le_mul_of_nonneg_left
          ((norm_toLp_consensusProjMatrix_mulVec_le (u s)).trans (hKu s)) (pow_nonneg hρ_nn _))
      have hγt := (hγ.pos t).le
      exact (mul_le_mul (mul_le_mul hprod1 hγs (hγ.pos s).le zero_le_one) hcontr
        (norm_nonneg _) (by positivity)).trans_eq
        (by rw [show r = ρ * (1 - ε)⁻¹ from div_eq_mul_inv _ _, mul_pow]; ring)
    have hsum_geom : ∑ s ∈ Finset.Ico t₁ t, r ^ (t - 1 - s) =
        ∑ j ∈ Finset.range (t - t₁), r ^ j :=
      Finset.sum_bij (fun s _ ↦ t - 1 - s)
        (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega))
        (fun s₁ hs₁ s₂ hs₂ _ ↦ by
          have := Finset.mem_Ico.mp hs₁; have := Finset.mem_Ico.mp hs₂; omega)
        (fun j hj ↦ ⟨t - 1 - j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_range] at hj; omega,
          by rw [Finset.mem_range] at hj; omega⟩, by rw [Finset.mem_range] at hj; omega⟩)
        (fun _ _ ↦ rfl)
    have hgeom_le : ∑ j ∈ Finset.range (t - t₁), r ^ j ≤ (1 - r)⁻¹ := by
      rw [← one_div, le_div_iff₀ (sub_pos.mpr hr_lt), geom_sum_mul_neg]
      exact sub_le_self 1 (pow_nonneg (div_nonneg hρ_nn h1ε_pos.le) _)
    have hγt := (hγ.pos t).le
    exact ((Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, hsum_geom])).trans <|
      (mul_le_mul_of_nonneg_left hgeom_le (by positivity)).trans_eq (by ring)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (hγ.pos t).le]
  exact (hnorm_le.trans (add_le_add hfirst hsecond)).trans_eq (by dsimp [C]; ring)

theorem consensusProjMatrix_linearConsensusSeq_apply_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {u : ℕ → V → ℝ}
    (hbd : ∃ K : ℝ, ∀ t : ℕ, ‖WithLp.toLp 2 (u t)‖ ≤ K) (x₀ : V → ℝ) (i : V) :
    (fun t : ℕ ↦ (Matrix.consensusProjMatrix V *ᵥ linearConsensusSeq P γ u x₀ t) i) =O[atTop] γ :=
  isBigO_apply_of_norm_toLp
    (consensusProjMatrix_linearConsensusSeq_isBigO hPs hPsym hPrim hγ hbd x₀) i

theorem tendsto_norm_consensusProjMatrix_linearConsensusSeq {V : Type*} [Fintype V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {u : ℕ → V → ℝ}
    (hbd : ∃ K : ℝ, ∀ t : ℕ, ‖WithLp.toLp 2 (u t)‖ ≤ K) (x₀ : V → ℝ) :
    Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ
      linearConsensusSeq P γ u x₀ t)‖) atTop (𝓝 0) :=
  (consensusProjMatrix_linearConsensusSeq_isBigO hPs hPsym hPrim hγ hbd x₀).trans_tendsto
    hγ.tendsto_zero

theorem tendsto_consensusProjMatrix_linearConsensusSeq_apply {V : Type*} [Fintype V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {u : ℕ → V → ℝ}
    (hbd : ∃ K : ℝ, ∀ t : ℕ, ‖WithLp.toLp 2 (u t)‖ ≤ K) (x₀ : V → ℝ) (i : V) :
    Tendsto (fun t : ℕ ↦ (Matrix.consensusProjMatrix V *ᵥ linearConsensusSeq P γ u x₀ t) i)
      atTop (𝓝 0) :=
  (consensusProjMatrix_linearConsensusSeq_apply_isBigO hPs hPsym hPrim hγ hbd x₀ i).trans_tendsto
    hγ.tendsto_zero

private lemma u_isBounded_of_pointwise {V : Type*} [Fintype V] {u : ℕ → V → ℝ} {M : ℝ}
    (hu : ∀ t i, |u t i| ≤ M) : ∃ K : ℝ, ∀ t : ℕ, ‖WithLp.toLp 2 (u t)‖ ≤ K :=
  ⟨(Fintype.card V : ℝ) * M, fun t ↦ (norm_toLp_le_sum_abs (u t)).trans <| by
    simpa [nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i ↦ |u t i|) M fun i _ ↦ hu t i⟩

private lemma omegaHatSeq_sq_ge {V : Type*} [Fintype V] (P : Matrix V V ℝ) (γ : ℕ → ℝ)
    (y : V → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) (t : ℕ) (i : V) :
    α ^ 2 ≤ omegaHatSeq P γ y α β δ t i ^ 2 := by
  rcases omegaHatSeq_mem P γ y α β δ t i with h | h <;> rw [h]; nlinarith

theorem consensusProjMatrix_muSeq_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) :
    (fun t : ℕ ↦ ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ muSeq P γ y α β δ t)‖)
      =O[atTop] γ := by
  have hbd := u_isBounded_of_pointwise (u := fun t i ↦ y i / omegaHatSeq P γ y α β δ t i ^ 2)
    (M := (∑ j : V, |y j|) * α⁻¹ ^ 2) fun t i ↦ by
      rw [abs_div, abs_pow, sq_abs]
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hα)
        (omegaHatSeq_sq_ge P γ y hα hαβ δ t i)).trans <|
        (by rw [div_eq_mul_inv, inv_pow] : |y i| / α ^ 2 = |y i| * α⁻¹ ^ 2).trans_le <|
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ abs_nonneg (y j)) (Finset.mem_univ i)) (sq_nonneg _)
  simpa [muSeq_eq_linearConsensusSeq] using
    consensusProjMatrix_linearConsensusSeq_isBigO hPs hPsym hPrim hγ hbd 0

theorem consensusProjMatrix_nuSeq_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) :
    (fun t : ℕ ↦ ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ nuSeq P γ y α β δ t)‖)
      =O[atTop] γ := by
  have hbd := u_isBounded_of_pointwise (u := fun t i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2)
    (M := α⁻¹ ^ 2) fun t i ↦ by
      rw [abs_div, abs_one, abs_pow, sq_abs, one_div, inv_pow]
      exact inv_anti₀ (sq_pos_of_pos hα) (omegaHatSeq_sq_ge P γ y hα hαβ δ t i)
  simpa [nuSeq_eq_linearConsensusSeq] using
    consensusProjMatrix_linearConsensusSeq_isBigO hPs hPsym hPrim hγ hbd 0

theorem linearConsensusSeq_sub_sampleMean_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {u : ℕ → V → ℝ}
    {x₀ u₀ : V → ℝ} (hconst : ∃ t₀ : ℕ, ∀ t ≥ t₀, u t = u₀) (i : V) :
    (fun t : ℕ ↦ linearConsensusSeq P γ u x₀ t i - sampleMean u₀) =O[atTop] γ := by
  obtain ⟨t₀, hu⟩ := hconst
  have hbd : ∃ K : ℝ, ∀ t : ℕ, ‖WithLp.toLp 2 (u t)‖ ≤ K := by
    set S := (Finset.range (t₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun t ↦ ‖WithLp.toLp 2 (u t)‖)
    refine ⟨max S ‖WithLp.toLp 2 u₀‖, fun t ↦ ?_⟩
    by_cases ht : t < t₀
    · exact (Finset.le_sup' (fun s ↦ ‖WithLp.toLp 2 (u s)‖)
        (Finset.mem_range.mpr (by omega))).trans (le_max_left _ _)
    · rw [hu t (Nat.le_of_not_lt ht)]; exact le_max_right _ _
  have hmean_eq (t : ℕ) (ht : t₀ ≤ t) : sampleMean (linearConsensusSeq P γ u x₀ t) - sampleMean u₀ =
      (∏ s ∈ Finset.Ico t₀ t, (1 - γ s)) *
        (sampleMean (linearConsensusSeq P γ u x₀ t₀) - sampleMean u₀) := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t hle ih =>
      rw [linearConsensusSeq_succ, sampleMean_add, sampleMean_smul_eq, sampleMean_smul_eq,
        sampleMean_mulVec_of_rowStochastic_isSymm hPs hPsym, hu t hle, Finset.prod_Ico_succ_top hle]
      exact (show _ = (1 - γ t) * (sampleMean (linearConsensusSeq P γ u x₀ t) - sampleMean u₀) by
        ring).trans (by rw [ih]; ring)
  have hmean : (fun t : ℕ ↦ sampleMean (linearConsensusSeq P γ u x₀ t) - sampleMean u₀) =O[atTop]
      γ := by
    refine ((prod_one_sub_isBigO hγ t₀).const_mul_left
      (sampleMean (linearConsensusSeq P γ u x₀ t₀) - sampleMean u₀)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop t₀] with t ht; rw [mul_comm, ← hmean_eq t ht]
  simpa [consensusProjMatrix_mulVec_eq_centerVec, centerVec_apply, sub_add_sub_cancel] using
    (consensusProjMatrix_linearConsensusSeq_apply_isBigO hPs hPsym hPrim hγ hbd x₀ i).add hmean

theorem tendsto_linearConsensusSeq_of_eventually_const {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) {u : ℕ → V → ℝ}
    {x₀ u₀ : V → ℝ} (hconst : ∃ t₀ : ℕ, ∀ t ≥ t₀, u t = u₀) (i : V) :
    Tendsto (fun t : ℕ ↦ linearConsensusSeq P γ u x₀ t i) atTop (𝓝 (sampleMean u₀)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    ((linearConsensusSeq_sub_sampleMean_isBigO hPs hPsym hPrim hγ hconst i).norm_left.trans_tendsto
      hγ.tendsto_zero)

theorem sampleMean_nuSeq_ge_min_pos {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) {γ : ℕ → ℝ}
    (hγ : ∀ t, γ t ∈ Set.Ioo 0 1) (y : V → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (δ : ℝ) (t : ℕ) : min (γ 0 * α⁻¹ ^ 2) (β⁻¹ ^ 2) ≤ sampleMean (nuSeq P γ y α β δ (t + 1)) :=
  (sampleMean_const (ι := V) _).symm.trans_le <| by
    simp only [sampleMean_apply]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
      nuSeq_ge_min_pos hPs hγ y hα hαβ δ t i) (Nat.cast_nonneg _)

theorem eventually_half_inv_sq_le_sampleMean_nuSeq {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) (δ : ℝ) : ∀ᶠ t in atTop, β⁻¹ ^ 2 / 2 ≤ sampleMean (nuSeq P γ y α β δ t) := by
  have hβ : 0 < β := hα.trans hαβ
  have hω_ge (t : ℕ) : β⁻¹ ^ 2 ≤ sampleMean (fun i ↦ 1 / omegaHatSeq P γ y α β δ t i ^ 2) :=
    (sampleMean_const (ι := V) _).symm.trans_le <| by
      simp only [sampleMean_apply]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
      rcases omegaHatSeq_mem P γ y α β δ t i with h | h <;> rw [h, one_div, inv_pow]; gcongr
  have hgap (t : ℕ) :
      β⁻¹ ^ 2 - sampleMean (nuSeq P γ y α β δ t) ≤
        (∏ s ∈ Finset.Ico 0 t, (1 - γ s)) * β⁻¹ ^ 2 := by
    induction t with
    | zero => simp [sampleMean_apply]
    | succ t ih =>
      rw [sampleMean_nuSeq_succ hPs hPsym, Finset.prod_Ico_succ_top (Nat.zero_le t)]
      linarith [mul_le_mul_of_nonneg_left (hω_ge t) (hγ.pos t).le,
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hγ.lt_one t).le)]
  filter_upwards [(tendsto_prod_one_sub_zero hγ 0).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht
  linarith [hgap t, mul_le_mul_of_nonneg_right ht (sq_nonneg β⁻¹)]

private lemma eventually_min_pos_le_nuSeq {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) {γ : ℕ → ℝ}
    (hγ : IsAdmissibleStepSize γ) (y : V → ℝ) {α β : ℝ} (hα : 0 < α) (hαβ : α < β)
    (δ : ℝ) (i : V) : ∀ᶠ t : ℕ in atTop, min (γ 0 * α⁻¹ ^ 2) (β⁻¹ ^ 2) ≤ nuSeq P γ y α β δ t i := by
  filter_upwards [eventually_ge_atTop 1] with t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact nuSeq_ge_min_pos hPs hγ.mem_Ioo y hα hαβ δ k i

private lemma ratio_muSeq_nuSeq_isBigO_one {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) (δ : ℝ) :
    (fun t : ℕ ↦ sampleMean (muSeq P γ y α β δ t) / sampleMean (nuSeq P γ y α β δ t)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  let Mμ : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |y j|) * α⁻¹ ^ 2
  have hMμ_nn : 0 ≤ Mμ := mul_nonneg ((abs_nonneg _).trans
    (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ (Classical.arbitrary V)))) (sq_nonneg _)
  let cν : ℝ := β⁻¹ ^ 2 / 2
  have hcν : 0 < cν := half_pos (sq_pos_of_pos (inv_pos.mpr (hα.trans hαβ)))
  refine IsBigO.of_bound (Mμ / cν) ?_
  filter_upwards [eventually_half_inv_sq_le_sampleMean_nuSeq hPs hPsym hγ y hα hαβ δ] with t ht
  have hcard : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_le : |sampleMean (muSeq P γ y α β δ t)| ≤ Mμ := by
    rw [sampleMean_apply, abs_div, abs_of_pos hcard, div_le_iff₀ hcard]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      abs_muSeq_le hPs hγ.mem_Ioo y hα hαβ δ t i).trans
      (by simp [Mμ, Finset.sum_const, mul_comm, inv_pow]))
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_div, abs_of_pos (hcν.trans_le ht)]
  exact div_le_div₀ hMμ_nn hμ_le hcν ht

theorem thetaHatSeq_sub_ratio_isLittleO {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) (i : V) :
    let r : ℕ → ℝ := fun t ↦ sampleMean (muSeq P γ y α β δ t) / sampleMean (nuSeq P γ y α β δ t)
    (fun t : ℕ ↦ thetaHatSeq P γ y α β δ t i - r t -
      ((Matrix.consensusProjMatrix V *ᵥ muSeq P γ y α β δ t) i -
        r t * (Matrix.consensusProjMatrix V *ᵥ nuSeq P γ y α β δ t) i) /
        sampleMean (nuSeq P γ y α β δ t)) =o[atTop] γ := by
  intro r
  let cν : ℝ := β⁻¹ ^ 2 / 2
  have hcν : 0 < cν := half_pos (sq_pos_of_pos (inv_pos.mpr (hα.trans hαβ)))
  let mν : ℝ := min (γ 0 * α⁻¹ ^ 2) (β⁻¹ ^ 2)
  have hmν : 0 < mν := lt_min (mul_pos (hγ.pos 0) (sq_pos_of_pos (inv_pos.mpr hα)))
    (sq_pos_of_pos (inv_pos.mpr (hα.trans hαβ)))
  let Mμ : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun j ↦ |y j|) * α⁻¹ ^ 2
  have hMμ_nn : 0 ≤ Mμ := mul_nonneg ((abs_nonneg _).trans
    (Finset.le_sup' (fun j ↦ |y j|) (Finset.mem_univ i))) (sq_nonneg _)
  have hμ_proj :=
    isBigO_apply_of_norm_toLp (consensusProjMatrix_muSeq_isBigO hPs hPsym hPrim hγ y hα hαβ δ) i
  have hν_proj :=
    isBigO_apply_of_norm_toLp (consensusProjMatrix_nuSeq_isBigO hPs hPsym hPrim hγ y hα hαβ δ) i
  have hev_ν := eventually_half_inv_sq_le_sampleMean_nuSeq hPs hPsym hγ y hα hαβ δ
  have hev_νi := eventually_min_pos_le_nuSeq hPs hγ y hα hαβ δ i
  have hinv_bd := inv_isBigO_one_of_eventually_pos_le hcν hev_ν
  have hdiff_isBigO : (fun t : ℕ ↦ r t - thetaHatSeq P γ y α β δ t i) =O[atTop] γ := by
    have h1 : (fun t : ℕ ↦ (Matrix.consensusProjMatrix V *ᵥ muSeq P γ y α β δ t) i /
        sampleMean (nuSeq P γ y α β δ t)) =O[atTop] γ := by
      simpa only [div_eq_mul_inv, mul_one] using hμ_proj.mul hinv_bd
    have hcoef : (fun t : ℕ ↦ muSeq P γ y α β δ t i /
        (nuSeq P γ y α β δ t i * sampleMean (nuSeq P γ y α β δ t))) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ)) := by
      refine IsBigO.of_bound (Mμ / (mν * cν)) ?_
      filter_upwards [hev_ν, hev_νi] with t ht hνk
      rw [Real.norm_eq_abs, norm_one, mul_one, abs_div,
        abs_of_pos (mul_pos (hmν.trans_le hνk) (hcν.trans_le ht))]
      exact div_le_div₀ hMμ_nn (abs_muSeq_le hPs hγ.mem_Ioo y hα hαβ δ t i)
        (mul_pos hmν hcν) (mul_le_mul hνk ht hcν.le (hmν.trans_le hνk).le)
    have h2 : (fun t : ℕ ↦
        muSeq P γ y α β δ t i / (nuSeq P γ y α β δ t i * sampleMean (nuSeq P γ y α β δ t)) *
          (Matrix.consensusProjMatrix V *ᵥ nuSeq P γ y α β δ t) i) =O[atTop] γ := by
      simpa only [one_mul] using hcoef.mul hν_proj
    refine ((h1.sub h2).neg_left).congr' ?_ EventuallyEq.rfl
    filter_upwards [hev_ν, hev_νi] with t ht hνk
    have hS_ne : ∑ j : V, nuSeq P γ y α β δ t j ≠ 0 :=
      fun h ↦ (hcν.trans_le ht).ne' (by rw [sampleMean_apply, h, zero_div])
    simp only [r, thetaHatSeq_def, consensusProjMatrix_mulVec_eq_centerVec, centerVec_apply,
      sampleMean_apply]
    field_simp [(hmν.trans_le hνk).ne', hS_ne, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]; ring
  have hfrac_isBigO : (fun t : ℕ ↦ (Matrix.consensusProjMatrix V *ᵥ nuSeq P γ y α β δ t) i /
      sampleMean (nuSeq P γ y α β δ t)) =O[atTop] γ := by
    simpa only [div_eq_mul_inv, mul_one] using hν_proj.mul hinv_bd
  have hgg : (fun t : ℕ ↦ γ t * γ t) =o[atTop] γ := by
    simpa using ((isLittleO_one_iff ℝ).mpr hγ.tendsto_zero).mul_isBigO (isBigO_refl γ atTop)
  refine ((hdiff_isBigO.mul hfrac_isBigO).trans_isLittleO hgg).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_ν, hev_νi] with t ht hνk
  have hS_ne : ∑ j : V, nuSeq P γ y α β δ t j ≠ 0 :=
    fun h ↦ (hcν.trans_le ht).ne' (by rw [sampleMean_apply, h, zero_div])
  simp only [r, thetaHatSeq_def, consensusProjMatrix_mulVec_eq_centerVec, centerVec_apply,
    sampleMean_apply]
  field_simp [(hmν.trans_le hνk).ne', hS_ne, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]; ring

theorem sampleMean_thetaHatSeq_isLittleO {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) :
    (fun t : ℕ ↦ sampleMean (thetaHatSeq P γ y α β δ t) -
      sampleMean (muSeq P γ y α β δ t) / sampleMean (nuSeq P γ y α β δ t)) =o[atTop] γ := by
  let r : ℕ → ℝ := fun t ↦ sampleMean (muSeq P γ y α β δ t) / sampleMean (nuSeq P γ y α β δ t)
  have hsum : (fun t : ℕ ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, (thetaHatSeq P γ y α β δ t i - r t -
      ((Matrix.consensusProjMatrix V *ᵥ muSeq P γ y α β δ t) i -
        r t * (Matrix.consensusProjMatrix V *ᵥ nuSeq P γ y α β δ t) i) /
        sampleMean (nuSeq P γ y α β δ t))) =o[atTop] γ :=
    (IsLittleO.fun_sum fun i _ ↦
      thetaHatSeq_sub_ratio_isLittleO hPs hPsym hPrim hγ y hα hαβ δ i).const_mul_left _
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  dsimp only; have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hzero : ∑ i : V, ((Matrix.consensusProjMatrix V *ᵥ muSeq P γ y α β δ t) i -
      r t * (Matrix.consensusProjMatrix V *ᵥ nuSeq P γ y α β δ t) i) /
      sampleMean (nuSeq P γ y α β δ t) = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_consensusProjMatrix_mulVec, sum_consensusProjMatrix_mulVec, mul_zero, sub_self, zero_div]
  rw [Finset.sum_sub_distrib, hzero, sub_zero, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul,
    sampleMean_apply, div_eq_inv_mul]

theorem consensusProjMatrix_thetaHatSeq_isBigO {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) :
    (fun t : ℕ ↦ ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ
      thetaHatSeq P γ y α β δ t)‖) =O[atTop] γ := by
  let r : ℕ → ℝ := fun t ↦ sampleMean (muSeq P γ y α β δ t) / sampleMean (nuSeq P γ y α β δ t)
  have hcν : 0 < β⁻¹ ^ 2 / 2 := half_pos (sq_pos_of_pos (inv_pos.mpr (hα.trans hαβ)))
  have hr_bd := ratio_muSeq_nuSeq_isBigO_one hPs hPsym hγ y hα hαβ δ
  have hinv_bd := inv_isBigO_one_of_eventually_pos_le hcν
    (eventually_half_inv_sq_le_sampleMean_nuSeq hPs hPsym hγ y hα hαβ δ)
  have hcomp (i : V) :
      (fun t : ℕ ↦ (Matrix.consensusProjMatrix V *ᵥ thetaHatSeq P γ y α β δ t) i) =O[atTop] γ := by
    have h1 := (thetaHatSeq_sub_ratio_isLittleO hPs hPsym hPrim hγ y hα hαβ δ i).isBigO
    have hμ :=
      isBigO_apply_of_norm_toLp (consensusProjMatrix_muSeq_isBigO hPs hPsym hPrim hγ y hα hαβ δ) i
    have hν :=
      isBigO_apply_of_norm_toLp (consensusProjMatrix_nuSeq_isBigO hPs hPsym hPrim hγ y hα hαβ δ) i
    have hrν : (fun t : ℕ ↦ r t * (Matrix.consensusProjMatrix V *ᵥ nuSeq P γ y α β δ t) i) =O[atTop]
        γ := by
      simpa only [one_mul] using hr_bd.mul hν
    have h2 : (fun t : ℕ ↦ ((Matrix.consensusProjMatrix V *ᵥ muSeq P γ y α β δ t) i -
        r t * (Matrix.consensusProjMatrix V *ᵥ nuSeq P γ y α β δ t) i) /
        sampleMean (nuSeq P γ y α β δ t)) =O[atTop] γ := by
      simpa only [div_eq_mul_inv, mul_one] using (hμ.sub hrν).mul hinv_bd
    simpa [r, consensusProjMatrix_mulVec_eq_centerVec, centerVec_apply, sub_add_cancel,
      sub_sub_sub_cancel_right] using
      (h1.add h2).sub (sampleMean_thetaHatSeq_isLittleO hPs hPsym hPrim hγ y hα hαβ δ).isBigO
  exact (IsBigO.of_norm_le fun t ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le
    (norm_toLp_le_sum_abs _)).trans (IsBigO.fun_sum fun i _ ↦ (hcomp i).abs_left)

theorem tendsto_norm_consensusProjMatrix_thetaHatSeq {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) :
    Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 (Matrix.consensusProjMatrix V *ᵥ
      thetaHatSeq P γ y α β δ t)‖) atTop (𝓝 0) :=
  (consensusProjMatrix_thetaHatSeq_isBigO hPs hPsym hPrim hγ y hα hαβ δ).trans_tendsto
    hγ.tendsto_zero

theorem thetaHatSeq_sub_thetaHat_isBigO {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) {ωIA : V → ℝ}
    (hstab : ∃ t₀ : ℕ, ∀ t ≥ t₀, omegaHatSeq P γ y α β δ t = ωIA) (i : V) :
    (fun t : ℕ ↦ thetaHatSeq P γ y α β δ t i - thetaHat y ωIA) =O[atTop] γ := by
  obtain ⟨t₀, hω⟩ := hstab
  have hω_pos (j : V) : 0 < ωIA j := by
    have hβ := hα.trans hαβ
    rcases (hω t₀ le_rfl ▸ omegaHatSeq_mem P γ y α β δ t₀ j) with h | h <;> linarith
  let uμ₀ : V → ℝ := fun j ↦ y j / ωIA j ^ 2
  let uν₀ : V → ℝ := fun j ↦ 1 / ωIA j ^ 2
  have hμ_O : (fun t : ℕ ↦ muSeq P γ y α β δ t i - sampleMean uμ₀) =O[atTop] γ := by
    simpa [muSeq_eq_linearConsensusSeq] using linearConsensusSeq_sub_sampleMean_isBigO
      hPs hPsym hPrim hγ ⟨t₀, fun t ht ↦ by ext j; simp [uμ₀, hω t ht]⟩ i
  have hν_O : (fun t : ℕ ↦ nuSeq P γ y α β δ t i - sampleMean uν₀) =O[atTop] γ := by
    simpa [nuSeq_eq_linearConsensusSeq] using linearConsensusSeq_sub_sampleMean_isBigO
      hPs hPsym hPrim hγ ⟨t₀, fun t ht ↦ by ext j; simp [uν₀, hω t ht]⟩ i
  have huν₀_pos : 0 < sampleMean uν₀ := by
    rw [sampleMean_apply]; exact div_pos
      (Finset.sum_pos (fun j _ ↦ one_div_pos.mpr (sq_pos_of_pos (hω_pos j))) Finset.univ_nonempty)
      (Nat.cast_pos.mpr Fintype.card_pos)
  have htheta_eq : thetaHat y ωIA = sampleMean uμ₀ / sampleMean uν₀ := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [thetaHat_def, sampleMean_apply, sampleMean_apply, div_div_div_cancel_right₀ hcard]
  set mν : ℝ := min (γ 0 * α⁻¹ ^ 2) (β⁻¹ ^ 2)
  have hmν : 0 < mν := lt_min (mul_pos (hγ.pos 0) (sq_pos_of_pos (inv_pos.mpr hα)))
    (sq_pos_of_pos (inv_pos.mpr (hα.trans hαβ)))
  have hev_νi := eventually_min_pos_le_nuSeq hPs hγ y hα hαβ δ i
  have hprod_O := ((hμ_O.const_mul_left (sampleMean uν₀)).sub
    (hν_O.const_mul_left (sampleMean uμ₀))).mul
    (inv_isBigO_one_of_eventually_pos_le (mul_pos hmν huν₀_pos)
      (hev_νi.mono fun t ht ↦ mul_le_mul_of_nonneg_right ht huν₀_pos.le))
  rw [show (fun x ↦ γ x * (1 : ℝ)) = γ from funext fun x ↦ mul_one (γ x)] at hprod_O
  refine hprod_O.congr' ?_ EventuallyEq.rfl
  filter_upwards [hev_νi] with t hνk
  rw [thetaHatSeq_def, htheta_eq]; field_simp [(hmν.trans_le hνk).ne', huν₀_pos.ne']; ring

theorem tendsto_thetaHatSeq_of_eventually_const {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {P : Matrix V V ℝ} (hPs : P ∈ Matrix.rowStochastic ℝ V) (hPsym : P.IsSymm)
    (hPrim : P.IsPrimitive) {γ : ℕ → ℝ} (hγ : IsAdmissibleStepSize γ) (y : V → ℝ)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (δ : ℝ) {ωIA : V → ℝ}
    (hstab : ∃ t₀ : ℕ, ∀ t ≥ t₀, omegaHatSeq P γ y α β δ t = ωIA) (i : V) :
    Tendsto (fun t : ℕ ↦ thetaHatSeq P γ y α β δ t i) atTop (𝓝 (thetaHat y ωIA)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    ((thetaHatSeq_sub_thetaHat_isBigO hPs hPsym hPrim hγ y hα hαβ δ hstab i).norm_left.trans_tendsto
      hγ.tendsto_zero)

end Papers.arxiv_1206_3793
