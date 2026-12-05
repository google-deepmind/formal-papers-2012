module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ExponentialLength
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_1212_6809.Defs

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Smooth Matrix-Family Infrastructure for Unitary Path Approximation

Provides the local unitary logarithm near the identity, fine rectifiable-partition selection,
smooth `List.ofFn` exponential-product interpolation, and 2D smooth matrix-family arc-length
stability lemmas used to prove Corollary `\label{leng}` in `PathApproximation.lean`.

## Main declarations

- `exists_local_unitary_log`: smooth branch of the matrix logarithm on a ball around `1` in
  $M_k(\mathbb{C})$ with exact skew-Hermitian and geodesic-arccos norm identities.
- `exists_strictMono_partition_of_unitaryPathLength`: strictly monotone partition of `[0, 1]`
  simultaneously witnessing small oscillation and near-total variation of a rectifiable path.
- `evalUnitaryPath`, `matrixFamilyToUnitaryPath`: continuous bridges between unitary paths in
  $M_k(C([0,1], \mathbb{C}))$ and 2-parameter unitary matrix families on `[0,1] × [0,1]`.
- `norm_unitary_star_mul_sub_one`, `norm_unitary_mul_sub_self`, `norm_unitary_mul_sub_mul`:
  unitary-invariance norm identities used across piecewise path variation bounds.
- `approx_unitary_cont_by_contDiff`: smooth 1D approximation of a continuous unitary loop/path
  in $U(M_k(\mathbb{C}))$.
- `abs_unitaryPathLength_sub_le_of_derivWithin_sub_le`: stability of unitary path length under
  uniform closeness of $s$-derivatives on `[0, 1]^2`.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 201--308):
- Section 3, proof of Corollary `\label{leng}` (lines 203--308): local matrix logarithm,
  partition selection, piecewise exponential interpolation, and derivative-stability estimates.

-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ContDiff ENNReal Topology unitInterval

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Local Unitary Logarithm and Trigonometric Bounds -/

section LocalUnitaryLog

private lemma eq_two_sin_half_arccos {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    x = 2 * Real.sin (Real.arccos (1 - x ^ 2 / 2) / 2) := by
  set θ : ℝ := Real.arccos (1 - x ^ 2 / 2)
  have hcos : Real.cos θ = 1 - x ^ 2 / 2 := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.arccos_nonneg (1 - x ^ 2 / 2)])
      (by linarith [Real.arccos_le_pi (1 - x ^ 2 / 2), Real.pi_pos])
  have hx_eq : (2 * Real.sin (θ / 2)) ^ 2 = x ^ 2 := by nlinarith
  nlinarith

/-- Quantitative linear bound `Real.arccos (1 - x^2 / 2) ≤ (1 + ε₁) * x` for `x ∈ [0, δ₀]`. -/
lemma arccos_one_sub_sq_div_two_le_one_add_mul {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 2,
      ∀ x ∈ Set.Icc (0 : ℝ) δ₀, Real.arccos (1 - x ^ 2 / 2) ≤ (1 + ε₁) * x := by
  let r : ℝ := min (1 / 2) (ε₁ / (1 + ε₁))
  have hr_pos : 0 < r := lt_min (by norm_num) (div_pos hε₁ (by linarith))
  have hr_lt_pi2 : r < Real.pi / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.two_le_pi])
  have hsinr_pos : 0 < Real.sin r :=
    Real.sin_pos_of_pos_of_lt_pi hr_pos (lt_trans hr_lt_pi2 (by linarith [Real.pi_pos]))
  have hsinr_lt_one : Real.sin r < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hr_lt_pi2
  refine ⟨2 * Real.sin r, ⟨by linarith, by linarith⟩, fun x hx ↦ ?_⟩
  set θ : ℝ := Real.arccos (1 - x ^ 2 / 2)
  have hx_eq : x = 2 * Real.sin (θ / 2) :=
    eq_two_sin_half_arccos hx.1 (hx.2.trans (by linarith))
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hθ2_le_r : θ / 2 ≤ r := by
    by_contra hgt; push Not at hgt
    have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) hgt
    linarith [hx.2]
  rcases eq_or_lt_of_le hθ0 with hθzero | hθpos
  · rw [hx_eq, ← hθzero]; simp
  · have hy_pos : 0 < θ / 2 := by linarith
    have hy_sq : (θ / 2) ^ 2 ≤ ε₁ / (1 + ε₁) :=
      (show (θ / 2) ^ 2 ≤ θ / 2 by nlinarith [min_le_left (1 / 2) (ε₁ / (1 + ε₁))]).trans
        (hθ2_le_r.trans (min_le_right _ _))
    have hcube := Real.sin_gt_sub_cube hy_pos
    have hfac : 1 / (1 + ε₁) ≤ 1 - (θ / 2) ^ 2 / 6 := by
      have h1 : 1 / (1 + ε₁) = 1 - ε₁ / (1 + ε₁) := by field_simp; ring
      nlinarith
    have h1 : (θ / 2) * (1 / (1 + ε₁)) ≤ (θ / 2) * (1 - (θ / 2) ^ 2 / 6) :=
      mul_le_mul_of_nonneg_left hfac hy_pos.le
    have h2 : (θ / 2) * (1 - (θ / 2) ^ 2 / 6) < Real.sin (θ / 2) := by
      linarith [show (θ / 2) * (1 - (θ / 2) ^ 2 / 6) = θ / 2 - (θ / 2) ^ 3 / 6 by ring]
    have h3 : (θ / 2) / (1 + ε₁) ≤ Real.sin (θ / 2) := by
      have : (θ / 2) * (1 / (1 + ε₁)) = (θ / 2) / (1 + ε₁) := by ring
      linarith
    have h4 : θ / 2 ≤ (1 + ε₁) * Real.sin (θ / 2) := by
      linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε₁)).mp h3]
    rw [hx_eq]; linarith

/-- Global geodesic arccos bound `Real.arccos (1 - x^2 / 2) ≤ (π / 2) * x` on `[0, 2]`. -/
lemma arccos_one_sub_sq_div_two_le_pi_div_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.arccos (1 - x ^ 2 / 2) ≤ (Real.pi / 2) * x := by
  set θ : ℝ := Real.arccos (1 - x ^ 2 / 2)
  have hx_eq : x = 2 * Real.sin (θ / 2) := eq_two_sin_half_arccos hx0 hx2
  have hsin_ge : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith [Real.arccos_nonneg (1 - x ^ 2 / 2)])
      (by linarith [Real.arccos_le_pi (1 - x ^ 2 / 2)])
  have h1 : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp
    linarith
  have h2 : θ ≤ Real.sin (θ / 2) * Real.pi := (div_le_iff₀ Real.pi_pos).mp h1
  rw [hx_eq]; linarith

/-- Smooth local unitary logarithm on a ball around `1` in `CStarMatrix (Fin k) (Fin k) ℂ`,
mapping unitaries near `1` to skew-Hermitian matrices with geodesic norm
`Real.arccos (1 - ‖U - 1‖^2 / 2)`. -/
theorem exists_local_unitary_log (k : ℕ) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 2, ∃ r₁ ∈ Set.Ioo (0 : ℝ) Real.pi,
      ∃ logU : CStarMatrix (Fin k) (Fin k) ℂ → CStarMatrix (Fin k) (Fin k) ℂ,
        ContDiffOn ℝ ⊤ logU (Metric.ball 1 r₀) ∧
        (∀ M : CStarMatrix (Fin k) (Fin k) ℂ, ‖M‖ < r₁ → logU (NormedSpace.exp M) = M) ∧
        (∀ U ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ), ‖U - 1‖ < r₀ →
          ‖logU U‖ < r₁ ∧ NormedSpace.exp (logU U) = U ∧
          star (logU U) = -(logU U) ∧ ‖logU U‖ = Real.arccos (1 - ‖U - 1‖ ^ 2 / 2)) := by
  let B := CStarMatrix (Fin k) (Fin k) ℂ
  have hcd : ContDiffAt ℝ ⊤ (NormedSpace.exp : B → B) 0 :=
    (NormedSpace.contDiff_exp (𝕂 := ℝ)).contDiffAt
  let idEquiv : B ≃L[ℝ] B :=
    { (1 : B →L[ℝ] B) with
      invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := (1 : B →L[ℝ] B).continuous, continuous_invFun := continuous_id }
  have hfd : HasFDerivAt (NormedSpace.exp : B → B) (idEquiv : B →L[ℝ] B) 0 :=
    hasFDerivAt_exp_zero
  have htop_ne : (⊤ : ℕ∞ω) ≠ 0 := by simp
  have hstrict := hcd.hasStrictFDerivAt hfd htop_ne
  let logU : B → B := hcd.localInverse hfd htop_ne
  have hexp0 : NormedSpace.exp (0 : B) = 1 := NormedSpace.exp_zero
  obtain ⟨u, hu_nhds, hu_cd⟩ :=
    (hexp0 ▸ hcd.to_localInverse hfd htop_ne).contDiffOn le_rfl (by simp)
  have hlog_one : hstrict.localInverse NormedSpace.exp idEquiv 0 1 = 0 :=
    hexp0 ▸ hstrict.localInverse_apply_image
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.mem_nhds_iff.mp hstrict.eventually_left_inverse
  let r₁ : ℝ := min r₁' (Real.pi / 2)
  have hr₁_pos : 0 < r₁ := lt_min hr₁'_pos (half_pos Real.pi_pos)
  have hr₁_ltpi : r₁ < Real.pi := (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  have hr₁_le : r₁ ≤ r₁' := min_le_left _ _
  have h_norm : ∀ᶠ y in 𝓝 (1 : B), ‖logU y‖ < r₁ :=
    (hexp0 ▸ hstrict.localInverse_continuousAt).norm.preimage_mem_nhds
      (Iio_mem_nhds (by simpa [hlog_one] using hr₁_pos))
  obtain ⟨r₀', hr₀'_pos, hr₀'_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hu_nhds (hexp0 ▸ hstrict.eventually_right_inverse)) h_norm)
  let r₀ : ℝ := min r₀' 1
  have hr₀_pos : 0 < r₀ := lt_min hr₀'_pos zero_lt_one
  have hr₀_lt2 : r₀ < 2 := (min_le_right _ _).trans_lt one_lt_two
  have hr₀_le : r₀ ≤ r₀' := min_le_left _ _
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt2⟩, r₁, ⟨hr₁_pos, hr₁_ltpi⟩, logU,
    hu_cd.mono fun y hy ↦ (hr₀'_sub (Metric.ball_subset_ball hr₀_le hy)).1.1,
    fun M hM ↦ hr₁'_sub (by simpa [Metric.mem_ball, dist_zero_right] using hM.trans_le hr₁_le),
    fun U hU hU_dist ↦ ?_⟩
  obtain ⟨⟨_, hexp_eq'⟩, hnorm_lt⟩ := hr₀'_sub
    (by simpa [Metric.mem_ball, dist_eq_norm] using hU_dist.trans_le hr₀_le)
  have hexp_eq : NormedSpace.exp (logU U) = U := hexp_eq'
  have hstar_exp : NormedSpace.exp (star (logU U)) = star U := by
    rw [← NormedSpace.star_exp, hexp_eq]
  have hneg_exp : NormedSpace.exp (-logU U) = star U := by
    let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ _
    have hmul : NormedSpace.exp (-logU U) * U = 1 := by
      calc
        NormedSpace.exp (-logU U) * U
          = NormedSpace.exp (-logU U) * NormedSpace.exp (logU U) := by rw [hexp_eq]
        _ = NormedSpace.exp (-logU U + logU U) :=
            (NormedSpace.exp_add_of_commute (Commute.neg_left rfl)).symm
        _ = 1 := by rw [neg_add_cancel, NormedSpace.exp_zero]
    calc
      NormedSpace.exp (-logU U)
        = NormedSpace.exp (-logU U) * (U * star U) := by rw [(Unitary.mem_iff.mp hU).2, mul_one]
      _ = (NormedSpace.exp (-logU U) * U) * star U := (mul_assoc _ _ _).symm
      _ = star U := by rw [hmul, one_mul]
  have hlog_star : logU (NormedSpace.exp (star (logU U))) = star (logU U) :=
    hr₁'_sub (by simpa [Metric.mem_ball, dist_zero_right, norm_star] using
      hnorm_lt.trans_le hr₁_le)
  have hlog_neg : logU (NormedSpace.exp (-logU U)) = -logU U :=
    hr₁'_sub (by simpa [Metric.mem_ball, dist_zero_right, norm_neg] using
      hnorm_lt.trans_le hr₁_le)
  have hskew : star (logU U) = -(logU U) := by rw [← hlog_star, ← hlog_neg, hstar_exp, hneg_exp]
  let h : selfAdjoint B := ⟨(-Complex.I) • logU U, by
    rw [selfAdjoint.mem_iff, star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      hskew, smul_neg, neg_smul]⟩
  have hI_coe : Complex.I • (h : B) = logU U := by
    change Complex.I • ((-Complex.I) • logU U) = logU U; rw [← mul_smul]; norm_num
  have hexp_sa : selfAdjoint.expUnitary h = ⟨U, hU⟩ :=
    Subtype.ext (by rw [selfAdjoint.expUnitary_coe, hI_coe, hexp_eq])
  have hh_norm : ‖(h : B)‖ = ‖logU U‖ := by
    change ‖(-Complex.I) • logU U‖ = ‖logU U‖; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have harg : Unitary.argSelfAdjoint (⟨U, hU⟩ : unitary B) = h :=
    hexp_sa ▸ argSelfAdjoint_expUnitary
      (by change ‖(h : B)‖ < Real.pi; exact hh_norm ▸ hnorm_lt.trans hr₁_ltpi)
  have harc : ‖logU U‖ = Real.arccos (1 - ‖U - 1‖ ^ 2 / 2) := by
    rw [← hh_norm]; change ‖h‖ = Real.arccos (1 - ‖((⟨U, hU⟩ : unitary B) : B) - 1‖ ^ 2 / 2)
    rw [← harg]; exact Unitary.norm_argSelfAdjoint (hU_dist.trans hr₀_lt2)
  exact ⟨hnorm_lt, hexp_eq, hskew, harc⟩

end LocalUnitaryLog

/-! ### Section 2: Fine Partition Approximating Unitary Path Length -/

section PartitionApprox

/-- Given a rectifiable path `F_tilde` in `U(M_k(C[0, 1]))` and tolerances `η_len, δ_step > 0`,
constructs a strictly monotone partition `0 = s_0 < ... < s_n = 1` with step oscillation
`< δ_step / 2` and polygonal chord sum within `η_len` of `unitaryPathLength F_tilde`. -/
theorem exists_strictMono_partition_of_unitaryPathLength {k : ℕ}
    (F_tilde : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))))
    (hrect : CStarAlgebra.unitaryPathLength F_tilde < ⊤)
    {η_len δ_step : ℝ} (hη : 0 < η_len) (hδ : 0 < δ_step) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (s : Fin (n + 1) → ℝ) (_ : StrictMono s),
      s 0 = 0 ∧
      s ⟨n, Nat.lt_succ_self n⟩ = 1 ∧
      (∀ j : Fin (n + 1), s j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (j : Fin n) (t : unitInterval), (t : ℝ) ∈ Set.Icc (s j.castSucc) (s j.succ) →
        ‖(F_tilde t : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) -
          (F_tilde (Set.projIcc 0 1 zero_le_one (s j.castSucc)) : _)‖ < δ_step / 2) ∧
      (∑ j : Fin n,
        ‖(F_tilde (Set.projIcc 0 1 zero_le_one (s j.succ)) :
            CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) -
          (F_tilde (Set.projIcc 0 1 zero_le_one (s j.castSucc)) : _)‖) ≤
        (CStarAlgebra.unitaryPathLength F_tilde).toReal ∧
      (CStarAlgebra.unitaryPathLength F_tilde).toReal ≤
        (∑ j : Fin n,
          ‖(F_tilde (Set.projIcc 0 1 zero_le_one (s j.succ)) :
              CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) -
            (F_tilde (Set.projIcc 0 1 zero_le_one (s j.castSucc)) : _)‖) + η_len := by
  let A := CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)
  let f : ℝ → A := fun t ↦ (F_tilde (Set.projIcc 0 1 zero_le_one t) : A)
  have huc : UniformContinuous fun t : unitInterval ↦ (F_tilde t : A) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp F_tilde.continuous)
  obtain ⟨r_uc, hr_uc_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp huc (δ_step / 2) (half_pos hδ)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / r_uc)
  have hN_pos : 0 < N := by exact_mod_cast lt_trans (div_pos zero_lt_one hr_uc_pos) hN_gt
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hinv_lt_r : (1 : ℝ) / N < r_uc := by
    rw [div_lt_iff₀ hN_real_pos]; linarith [(div_lt_iff₀ hr_uc_pos).mp hN_gt]
  let L : ℝ := (CStarAlgebra.unitaryPathLength F_tilde).toReal
  have hL_eq : ENNReal.ofReal L = CStarAlgebra.unitaryPathLength F_tilde :=
    ENNReal.ofReal_toReal hrect.ne
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hex_u : ∃ (m : ℕ) (u : ℕ → ℝ), Monotone u ∧ (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧
      L ≤ (∑ i ∈ Finset.range m, dist (f (u (i + 1))) (f (u i))) + η_len := by
    by_cases hL0 : L = 0
    · exact ⟨0, fun _ ↦ 0, monotone_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp [hL0, hη.le]⟩
    · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      have hv_lt_e : ENNReal.ofReal (max (L - η_len) 0) < eVariationOn f (Set.Icc 0 1) := by
        rw [← CStarAlgebra.unitaryPathLength_def, ← hL_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (max_lt (by linarith) hL_pos)
      rw [eVariationOn] at hv_lt_e
      obtain ⟨⟨m, u, hu_mono, hu_mem⟩, hsum_gt⟩ := lt_iSup_iff.mp hv_lt_e
      have hsum_eq : ∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i)) =
          ENNReal.ofReal (∑ i ∈ Finset.range m, dist (f (u (i + 1))) (f (u i))) := by
        simp_rw [edist_dist]; exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg).symm
      rw [hsum_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)] at hsum_gt
      exact ⟨m, u, hu_mono, hu_mem, by linarith [le_max_left (L - η_len) 0]⟩
  obtain ⟨m, u, hu_mono, hu_mem, hu_sum⟩ := hex_u
  let P : Finset ℝ :=
    {0, 1} ∪ (Finset.univ.image fun j : Fin (N + 1) ↦ (j : ℝ) / N) ∪
      (Finset.range (m + 1)).image u
  have hP_sub : ∀ x ∈ P, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦ by
    simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_range] at hx
    rcases hx with ((rfl | rfl) | ⟨j, rfl⟩) | ⟨i, _, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨div_nonneg (Nat.cast_nonneg _) hN_real_pos.le,
        (div_le_one hN_real_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.2)⟩
    · exact hu_mem i
  have hP_card : 2 ≤ P.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ P := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [P]
    exact (Finset.card_pair (by norm_num)).symm.trans_le (Finset.card_le_card hsub)
  let n : ℕ := P.card - 1
  have hn_pos : 1 ≤ n := by omega
  let e : Fin (n + 1) ≃o P := P.orderIsoOfFin (by omega)
  let s : Fin (n + 1) → ℝ := fun j ↦ (e j : ℝ)
  have hs_strict : StrictMono s := fun _ _ hij ↦ e.strictMono hij
  have hs_mem : ∀ j : Fin (n + 1), s j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hP_sub _ (e j).2
  have hs0 : s 0 = 0 := le_antisymm (by
    simpa [s] using show (e 0 : ℝ) ≤ (e (e.symm ⟨0, by simp [P]⟩) : ℝ) from
      e.monotone (Fin.zero_le _)) (hs_mem 0).1
  have hs_last : s ⟨n, Nat.lt_succ_self n⟩ = 1 := le_antisymm (hs_mem _).2 (by
    simpa [s] using show (e (e.symm ⟨1, by simp [P]⟩) : ℝ) ≤
      (e ⟨n, Nat.lt_succ_self n⟩ : ℝ) from e.monotone (Fin.le_last _))
  have hs_step : ∀ j : Fin n, s j.succ - s j.castSucc ≤ 1 / (N : ℝ) := fun j ↦ by
    have hlt1 : s j.castSucc < 1 :=
      hs_last ▸ hs_strict (show j.castSucc < ⟨n, Nat.lt_succ_self n⟩ from j.2)
    have h0le : 0 ≤ (N : ℝ) * s j.castSucc := mul_nonneg hN_real_pos.le (hs_mem j.castSucc).1
    let r : ℕ := Nat.floor ((N : ℝ) * s j.castSucc)
    have hr_le : (r : ℝ) ≤ (N : ℝ) * s j.castSucc := Nat.floor_le h0le
    have hr_lt : (N : ℝ) * s j.castSucc < ((r + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((N : ℝ) * s j.castSucc)
    have hr_lt_N : r < N := by exact_mod_cast show (r : ℝ) < N by nlinarith
    have hr1_mem : ((r + 1 : ℕ) : ℝ) / N ∈ P := by
      simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      left; right; exact ⟨⟨r + 1, by omega⟩, rfl⟩
    let p_r1 : P := ⟨((r + 1 : ℕ) : ℝ) / N, hr1_mem⟩
    have hi_gt : j.castSucc < e.symm p_r1 := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact Subtype.coe_lt_coe.mp ((lt_div_iff₀ hN_real_pos).mpr (by linarith))
    have hs_succ_le : s j.succ ≤ ((r + 1 : ℕ) : ℝ) / N := by
      simpa [s, p_r1] using show (e j.succ : ℝ) ≤ (e (e.symm p_r1) : ℝ) from
        e.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hi_gt))
    have hr_div_le : (r : ℝ) / N ≤ s j.castSucc := (div_le_iff₀ hN_real_pos).mpr (by linarith)
    calc
      s j.succ - s j.castSucc ≤ ((r + 1 : ℕ) : ℝ) / N - (r : ℝ) / N := by linarith
      _ = 1 / (N : ℝ) := by push_cast; ring
  have hs_step_close : ∀ (j : Fin n) (t : unitInterval),
      (t : ℝ) ∈ Set.Icc (s j.castSucc) (s j.succ) →
      ‖(F_tilde t : A) - (F_tilde (Set.projIcc 0 1 zero_le_one (s j.castSucc)) : A)‖ <
        δ_step / 2 := fun j t ht ↦ by
    rw [Set.projIcc_of_mem zero_le_one (hs_mem j.castSucc)]
    have hd : dist t ⟨s j.castSucc, hs_mem j.castSucc⟩ < r_uc := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact ((sub_le_sub_right ht.2 _).trans (hs_step j)).trans_lt hinv_lt_r
    simpa only [dist_eq_norm] using hr_uc hd
  have hs_le_var : (∑ j : Fin n, ‖f (s j.succ) - f (s j.castSucc)‖) ≤ L := by
    let u_s : ℕ → ℝ := fun i ↦ if h : i ≤ n then s ⟨i, Nat.lt_succ_of_le h⟩ else 1
    have he_sum := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (s := Set.Icc (0 : ℝ) 1)
      (n := n) (u := u_s)
      (fun a ha b hb hab ↦ by
        simp only [Set.mem_Iic] at ha hb
        simp only [u_s, ha, hb, ↓reduceDIte]; exact hs_strict.monotone (by exact_mod_cast hab))
      (fun i hi ↦ by simp only [u_s, hi, ↓reduceDIte]; exact hs_mem _)
    have hfin_eq : ∑ j ∈ Finset.range n, edist (f (u_s (j + 1))) (f (u_s j)) =
        ENNReal.ofReal (∑ j : Fin n, ‖f (s j.succ) - f (s j.castSucc)‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _, Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj1 : j ≤ n := hj.le; have hj2 : j + 1 ≤ n := hj
      simp only [u_s, hj, hj1, hj2, ↓reduceDIte, edist_dist, dist_eq_norm]; rfl
    rw [hfin_eq, ← CStarAlgebra.unitaryPathLength_def, ← hL_eq] at he_sum
    exact (ENNReal.ofReal_le_ofReal_iff hL_nn).mp he_sum
  have hu_le_s : ∑ i ∈ Finset.range m, dist (f (u (i + 1))) (f (u i)) ≤
      ∑ j : Fin n, ‖f (s j.succ) - f (s j.castSucc)‖ := by
    have hidx : ∀ i ≤ m, ∃ a : Fin (n + 1), s a = u i := fun i hi ↦ by
      have hui : u i ∈ P := by
        simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        right; exact ⟨i, Nat.lt_succ_of_le hi, rfl⟩
      exact ⟨e.symm ⟨u i, hui⟩, by simp [s]⟩
    choose a ha using hidx
    have ha_mono : ∀ (i : ℕ) (hi : i < m), (a i (Nat.le_of_lt hi)).1 ≤ (a (i + 1) hi).1 :=
      fun i hi ↦ hs_strict.le_iff_le.mp (by
        rw [ha i (Nat.le_of_lt hi), ha (i + 1) hi]; exact hu_mono (Nat.le_succ i))
    let d : ℕ → ℝ := fun j ↦
      if h : j < n then ‖f (s ⟨j + 1, by omega⟩) - f (s ⟨j, by omega⟩)‖ else 0
    have htri : ∀ (p q : ℕ) (hpq : p ≤ q) (hq : q ≤ n),
        dist (f (s ⟨q, by omega⟩)) (f (s ⟨p, by omega⟩)) ≤ ∑ j ∈ Finset.Ico p q, d j := by
      intro p q hpq hq
      obtain ⟨k_diff, rfl⟩ := Nat.exists_eq_add_of_le hpq
      induction k_diff with
      | zero => simp
      | succ k_diff ih =>
        have hstep : dist (f (s ⟨p + k_diff + 1, by omega⟩)) (f (s ⟨p + k_diff, by omega⟩)) =
            d (p + k_diff) := by simp [d, dist_eq_norm, show p + k_diff < n by omega]
        have hidx_eq : (⟨p + (k_diff + 1), by omega⟩ : Fin (n + 1)) =
            ⟨p + k_diff + 1, by omega⟩ := by ext; dsimp; omega
        have hsum_eq : ∑ j ∈ Finset.Ico p (p + (k_diff + 1)), d j =
            (∑ j ∈ Finset.Ico p (p + k_diff), d j) + d (p + k_diff) := by
          rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : p ≤ p + k_diff)]
        rw [hidx_eq, hsum_eq]
        exact (dist_triangle _ (f (s ⟨p + k_diff, by omega⟩)) _).trans
          (by linarith [ih (by omega) (by omega)])
    have hsum_Ico : ∀ (r : ℕ) (hr : r ≤ m),
        ∑ i ∈ Finset.range r, dist (f (u (i + 1))) (f (u i)) ≤
          ∑ j ∈ Finset.Ico (a 0 (Nat.zero_le m)).1 (a r hr).1, d j := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        have hr_le : r ≤ m := Nat.le_of_succ_le hr
        have ha_0_le : (a 0 (Nat.zero_le m)).1 ≤ (a r hr_le).1 := hs_strict.le_iff_le.mp (by
          rw [ha 0 (Nat.zero_le m), ha r hr_le]; exact hu_mono (Nat.zero_le r))
        have hterm : dist (f (u (r + 1))) (f (u r)) ≤
            ∑ j ∈ Finset.Ico (a r hr_le).1 (a (r + 1) hr).1, d j := by
          rw [← ha r hr_le, ← ha (r + 1) hr]
          exact htri _ _ (ha_mono r hr) (Nat.le_of_lt_succ (a (r + 1) hr).2)
        rw [Finset.sum_range_succ, ← Finset.sum_Ico_consecutive d ha_0_le (ha_mono r hr)]
        exact add_le_add (ih hr_le) hterm
    have hsub_ico : Finset.Ico (a 0 (Nat.zero_le m)).1 (a m le_rfl).1 ⊆ Finset.range n :=
      fun j hj ↦ Finset.mem_range.mpr
        ((Finset.mem_Ico.mp hj).2.trans_le (Nat.le_of_lt_succ (a m le_rfl).2))
    calc
      ∑ i ∈ Finset.range m, dist (f (u (i + 1))) (f (u i))
        ≤ ∑ j ∈ Finset.Ico (a 0 (Nat.zero_le m)).1 (a m le_rfl).1, d j := hsum_Ico m le_rfl
      _ ≤ ∑ j ∈ Finset.range n, d j := Finset.sum_le_sum_of_subset_of_nonneg hsub_ico
          fun j _ _ ↦ by dsimp only [d]; split_ifs <;> positivity
      _ = ∑ j : Fin n, ‖f (s j.succ) - f (s j.castSucc)‖ := by
          rw [Finset.sum_fin_eq_sum_range]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [d, Finset.mem_range.mp hj]
  exact ⟨n, hn_pos, s, hs_strict, hs0, hs_last, hs_mem, hs_step_close,
    hs_le_var, hu_sum.trans (add_le_add hu_le_s le_rfl)⟩

end PartitionApprox

/-! ### Section 3: Smooth `List.ofFn` Exponential-Product Interpolation -/

section SmoothExponentialProduct

/-- Real scalar multiplication on `CStarMatrix (Fin k) (Fin k) ℂ` preserves `ContDiffOn`. -/
lemma contDiffOn_real_smul_cstar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {m : ℕ∞ω} {s : Set E} {φ : E → ℝ} {f : E → CStarMatrix (Fin k) (Fin k) ℂ}
    (hφ : ContDiffOn ℝ m φ s) (hf : ContDiffOn ℝ m f s) :
    ContDiffOn ℝ m (fun x ↦ φ x • f x) s := by
  have heq : (fun x ↦ φ x • f x) = fun x ↦ (Complex.ofRealCLM (φ x)) • f x := by
    funext x; exact (Complex.coe_smul (φ x) (f x)).symm
  rw [heq]
  exact ((Complex.ofRealCLM.contDiff.of_le le_top).comp_contDiffOn hφ).smul hf

private lemma contDiff_real_smul_cstar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {m : ℕ∞ω} {φ : E → ℝ} {f : E → CStarMatrix (Fin k) (Fin k) ℂ}
    (hφ : ContDiff ℝ m φ) (hf : ContDiff ℝ m f) :
    ContDiff ℝ m fun x ↦ φ x • f x := by
  rw [← contDiffOn_univ] at hφ hf ⊢
  exact contDiffOn_real_smul_cstar hφ hf

private lemma contDiff_list_prod_ofFn {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing B] [NormedAlgebra ℝ B] {m : ℕ∞ω} :
    ∀ {n : ℕ} {f : Fin n → E → B}, (∀ i : Fin n, ContDiff ℝ m (f i)) →
      ContDiff ℝ m fun x : E ↦ (List.ofFn fun i : Fin n ↦ f i x).prod
  | 0, _, _ => by simpa using contDiff_const
  | n + 1, f, hf => by
    have heq : (fun x : E ↦ (List.ofFn fun i : Fin (n + 1) ↦ f i x).prod) =
        fun x : E ↦ f 0 x * (List.ofFn fun i : Fin n ↦ f i.succ x).prod := by
      funext x; rw [List.ofFn_succ, List.prod_cons]
    rw [heq]
    exact (hf 0).mul (contDiff_list_prod_ofFn fun i ↦ hf i.succ)

/-- Finite ordered `List.ofFn` products preserve `ContDiffOn`. -/
lemma contDiffOn_list_prod_ofFn {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing B] [NormedAlgebra ℝ B] {m : ℕ∞ω} {s : Set E} :
    ∀ {n : ℕ} {f : Fin n → E → B}, (∀ i : Fin n, ContDiffOn ℝ m (f i) s) →
      ContDiffOn ℝ m (fun x : E ↦ (List.ofFn fun i : Fin n ↦ f i x).prod) s
  | 0, _, _ => by simpa using contDiffOn_const
  | n + 1, f, hf => by
    have heq : (fun x : E ↦ (List.ofFn fun i : Fin (n + 1) ↦ f i x).prod) =
        fun x : E ↦ f 0 x * (List.ofFn fun i : Fin n ↦ f i.succ x).prod := by
      funext x; rw [List.ofFn_succ, List.prod_cons]
    rw [heq]
    exact (hf 0).mul (contDiffOn_list_prod_ofFn fun i ↦ hf i.succ)

/-- Finite `List.ofFn` products of unitaries are unitary. -/
lemma list_prod_ofFn_mem_unitary {B : Type*} [Ring B] [StarRing B] :
    ∀ {n : ℕ} {f : Fin n → B}, (∀ i : Fin n, f i ∈ unitary B) →
      (List.ofFn f).prod ∈ unitary B
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [List.ofFn_succ, List.prod_cons]
    exact Submonoid.mul_mem _ (hf 0) (list_prod_ofFn_mem_unitary fun i ↦ hf i.succ)

/-- If all factors strictly after index `r₀` equal `1`, `(List.ofFn f).prod` collapses to the
prefix product through `r₀`. -/
lemma list_prod_ofFn_eq_prefix_mul_of_gt_eq_one {B : Type*} [Monoid B] :
    ∀ {n : ℕ} {f : Fin n → B} (r₀ : Fin n),
      (∀ r : Fin n, r₀ < r → f r = 1) →
      (List.ofFn f).prod = (List.ofFn fun j : Fin r₀.1 ↦ f ⟨j.1, by omega⟩).prod * f r₀
  | 0, _, r₀, _ => Fin.elim0 r₀
  | n + 1, f, r₀, hgt => by
    rw [List.ofFn_succ', List.prod_concat]
    by_cases hr : r₀.1 = n
    · have hr₀ : r₀ = Fin.last n := Fin.ext hr; subst hr₀; rfl
    · have hr_lt : r₀.1 < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r₀.2) hr
      rw [hgt (Fin.last n) (Fin.mk_lt_mk.mpr hr_lt), mul_one]
      exact list_prod_ofFn_eq_prefix_mul_of_gt_eq_one ⟨r₀.1, hr_lt⟩ fun r hr ↦ hgt r.castSucc hr

/-- Telescoping unitary product identity `v 0 * ∏_{r < q} (v r)* v (r + 1) = v q`. -/
lemma list_prod_ofFn_telescope {B : Type*} [Ring B] [StarRing B]
    {m : ℕ} {v : Fin (m + 1) → B} (hv : ∀ j : Fin (m + 1), v j ∈ unitary B) :
    ∀ q : ℕ, (hq : q ≤ m) →
      v 0 * (List.ofFn fun r : Fin q ↦ star (v ⟨r.1, by omega⟩) * v ⟨r.1 + 1, by omega⟩).prod =
        v ⟨q, by omega⟩
  | 0, _ => by simp
  | q + 1, hq => by
    rw [List.ofFn_succ', List.prod_concat, ← mul_assoc]
    have ih : v 0 * (List.ofFn fun i : Fin q ↦
          star (v ⟨i.castSucc.1, by omega⟩) * v ⟨i.castSucc.1 + 1, by omega⟩).prod =
        v ⟨q, by omega⟩ := list_prod_ofFn_telescope hv q (Nat.le_of_succ_le hq)
    rw [ih]
    simp only [Fin.val_last]
    rw [← mul_assoc, (Unitary.mem_iff.mp (hv ⟨q, by omega⟩)).2, one_mul]

/-- The exponential of a skew-Hermitian matrix in `CStarMatrix (Fin k) (Fin k) ℂ` is unitary. -/
lemma exp_skewHerm_mem_unitary {k : ℕ} {S : CStarMatrix (Fin k) (Fin k) ℂ}
    (hS : star S = -S) : NormedSpace.exp S ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ) := by
  rw [Unitary.mem_iff, NormedSpace.star_exp, hS]
  let +nondep : NormedAlgebra ℚ (CStarMatrix (Fin k) (Fin k) ℂ) := .restrictScalars ℚ ℂ _
  constructor
  · rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]

/-- Monotonicity of `‖exp (α • S) - 1‖ ≤ ‖exp S - 1‖` along skew-Hermitian geodesic segments
with `‖S‖ < π`. -/
lemma norm_exp_smul_sub_one_le {k : ℕ} {S : CStarMatrix (Fin k) (Fin k) ℂ}
    (hS : star S = -S) (hS_lt : ‖S‖ < Real.pi) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ‖NormedSpace.exp (α • S) - 1‖ ≤ ‖NormedSpace.exp S - 1‖ := by
  let B := CStarMatrix (Fin k) (Fin k) ℂ
  let h : selfAdjoint B :=
    ⟨(-Complex.I) • S, by
      rw [selfAdjoint.mem_iff, star_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
        hS, smul_neg, neg_smul]⟩
  have hI_h : Complex.I • (h : B) = S := by
    change Complex.I • ((-Complex.I) • S) = S; rw [← mul_smul]; norm_num
  have hI_ah : Complex.I • ((α • h : selfAdjoint B) : B) = α • S := by
    rw [selfAdjoint.val_smul, smul_comm, hI_h]
  have hh_norm : ‖h‖ = ‖S‖ := by
    change ‖(-Complex.I) • S‖ = ‖S‖; rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hah_le : ‖α • h‖ ≤ ‖h‖ := by
    change ‖α • (h : B)‖ ≤ ‖(h : B)‖
    have hsmul : (α : ℝ) • (h : B) = (α : ℂ) • (h : B) := (Complex.coe_smul α (h : B)).symm
    rw [hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hα.2
  have hh_le_pi : ‖h‖ ≤ Real.pi := hh_norm ▸ hS_lt.le
  have h1 : ‖NormedSpace.exp (α • S) - 1‖ ^ 2 = 2 * (1 - Real.cos ‖α • h‖) := by
    rw [← hI_ah, ← selfAdjoint.expUnitary_coe]
    exact selfAdjoint.norm_sq_expUnitary_sub_one (hah_le.trans hh_le_pi)
  have h2 : ‖NormedSpace.exp S - 1‖ ^ 2 = 2 * (1 - Real.cos ‖h‖) := by
    rw [← hI_h, ← selfAdjoint.expUnitary_coe]
    exact selfAdjoint.norm_sq_expUnitary_sub_one hh_le_pi
  have hcos : Real.cos ‖h‖ ≤ Real.cos ‖α • h‖ :=
    Real.cos_le_cos_of_nonneg_of_le_pi (norm_nonneg _) hh_le_pi hah_le
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Lipschitz bound `‖exp (α • S) - exp (β • S)‖ ≤ |α - β| * ‖S‖` for skew-Hermitian `S`. -/
lemma norm_exp_smul_sub_exp_smul_le {k : ℕ} {S : CStarMatrix (Fin k) (Fin k) ℂ}
    (hS : star S = -S) (α β : ℝ) :
    ‖NormedSpace.exp (α • S) - NormedSpace.exp (β • S)‖ ≤ |α - β| * ‖S‖ := by
  let B := CStarMatrix (Fin k) (Fin k) ℂ
  let f : ℝ → B := fun t ↦ NormedSpace.exp (t • S)
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt f (f t * S) Set.univ t :=
    fun t _ ↦ (hasDerivAt_exp_smul_const (𝕂 := ℝ) S t).hasDerivWithinAt
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖f t * S‖ ≤ ‖S‖ := fun t _ ↦ by
    have hts : star (t • S) = -(t • S) := by rw [star_smul, star_trivial, hS, smul_neg]
    exact (CStarRing.norm_coe_unitary_mul ⟨f t, exp_skewHerm_mem_unitary hts⟩ S).le
  simpa [f, Real.norm_eq_abs, mul_comm] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (Set.mem_univ β) (Set.mem_univ α)

end SmoothExponentialProduct

/-! ### Section 4: Smooth 1D Approximation and 2D Matrix-Family Bridges -/

section SmoothMatrixFamily

/-- Pointwise evaluation of a unitary in $M_k(C([0,1], \mathbb{C}))$ is unitary in
`CStarMatrix (Fin k) (Fin k) ℂ`. -/
lemma evalMatrix_cstar_mem_unitary {k : ℕ}
    (u : unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))) (t : unitInterval) :
    CStarMatrix.ofMatrix (evalMatrix u.1 t) ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ) := by
  have hm := evalMatrix_mem_unitaryGroup u t
  rw [Unitary.mem_iff]
  constructor
  · ext a b
    simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply,
      Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hm) a) b
  · ext a b
    simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.one_apply,
      Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hm) a) b

/-- Views a unitary element `u ∈ U(M_k(C([0,1], ℂ)))` as a continuous path
`[0, 1] → U(M_k(ℂ))`. -/
def evalUnitaryPath {k : ℕ}
    (u : unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))) :
    C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) ℂ)) where
  toFun t :=
    ⟨matrixContinuousEquiv unitInterval k u.1 t, by
      rw [← ofMatrix_evalMatrix]
      exact evalMatrix_cstar_mem_unitary u t⟩
  continuous_toFun :=
    (matrixContinuousEquiv unitInterval k u.1).continuous.subtype_mk _

lemma evalUnitaryPath_def {k : ℕ}
    (u : unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))) (t : unitInterval) :
    (evalUnitaryPath u t : CStarMatrix (Fin k) (Fin k) ℂ) =
      matrixContinuousEquiv unitInterval k u.1 t := by rfl

@[simp]
lemma coe_evalUnitaryPath_apply {k : ℕ}
    (u : unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))) (t : unitInterval) :
    (evalUnitaryPath u t : CStarMatrix (Fin k) (Fin k) ℂ) =
      CStarMatrix.ofMatrix (evalMatrix u.1 t) :=
  (ofMatrix_evalMatrix u.1 t).symm

/-- Unitary invariance `‖star u * v - 1‖ = ‖v - u‖` in a unital $C^*$-ring. -/
lemma norm_unitary_star_mul_sub_one {B : Type*} [NormedRing B] [StarRing B] [CStarRing B]
    {u v : B} (hu : u ∈ unitary B) : ‖star u * v - 1‖ = ‖v - u‖ := by
  have h : u * (star u * v - 1) = v - u := by
    rw [mul_sub, mul_one, ← mul_assoc, (Unitary.mem_iff.mp hu).2, one_mul]
  rw [← h]
  exact (CStarRing.norm_coe_unitary_mul ⟨u, hu⟩ (star u * v - 1)).symm

/-- Unitary invariance `‖u * x - u‖ = ‖x - 1‖` in a unital $C^*$-ring. -/
lemma norm_unitary_mul_sub_self {B : Type*} [NormedRing B] [StarRing B] [CStarRing B]
    {u : B} (hu : u ∈ unitary B) (x : B) : ‖u * x - u‖ = ‖x - 1‖ := by
  rw [show u * x - u = u * (x - 1) by rw [mul_sub, mul_one]]
  exact CStarRing.norm_coe_unitary_mul ⟨u, hu⟩ (x - 1)

/-- Unitary invariance `‖u * x - u * y‖ = ‖x - y‖` in a unital $C^*$-ring. -/
lemma norm_unitary_mul_sub_mul {B : Type*} [NormedRing B] [StarRing B] [CStarRing B]
    {u : B} (hu : u ∈ unitary B) (x y : B) : ‖u * x - u * y‖ = ‖x - y‖ := by
  rw [← mul_sub]; exact CStarRing.norm_coe_unitary_mul ⟨u, hu⟩ (x - y)

/-- Uniform pointwise norm bound implies strict distance bound on `C([0,1], U(M_k(C[0,1])))`. -/
lemma dist_lt_of_forall_coe_sub_lt {k : ℕ}
    {F G : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)))}
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ s : unitInterval,
      ‖(F s : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) - (G s : _)‖ < ε) :
    dist F G < ε := by
  rw [ContinuousMap.dist_lt_iff hε]
  exact fun s ↦ by simpa only [Subtype.dist_eq, dist_eq_norm] using h s

/-- Locates a subinterval `[s j.castSucc, s j.succ]` containing `x ∈ [0, 1]` for a boundary-
preserving grid `s`. -/
lemma exists_fin_mem_Icc_of_partition {n : ℕ} (hn : 1 ≤ n) {s : Fin (n + 1) → ℝ}
    (hs0 : s 0 = 0) (hs1 : s ⟨n, Nat.lt_succ_self n⟩ = 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin n, x ∈ Set.Icc (s j.castSucc) (s j.succ) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ s j.castSucc ≤ x
  have h0_mem : (⟨0, hn⟩ : Fin n) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change s 0 ≤ x; rw [hs0]; exact hx.1
  let j₀ : Fin n := S.max' ⟨⟨0, hn⟩, h0_mem⟩
  refine ⟨j₀, (Finset.mem_filter.mp (S.max'_mem _)).2, ?_⟩
  by_cases hlast : j₀.1 + 1 = n
  · rw [show j₀.succ = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext hlast, hs1]; exact hx.2
  · let j₁ : Fin n := ⟨j₀.1 + 1, by omega⟩
    have hj₁_not : j₁ ∉ S := fun hmem ↦
      (not_le_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j₀.1))) (S.le_max' j₁ hmem)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj₁_not
    rw [show j₀.succ = j₁.castSucc from Fin.ext rfl]; exact hj₁_not.le

private lemma isometry_matrixContinuousEquiv_symm {k : ℕ} :
    Isometry (matrixContinuousEquiv unitInterval k).symm := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← norm_matrixContinuousEquiv,
    StarAlgEquiv.apply_symm_apply]

private def matrixFamilyToContinuousMap {k : ℕ}
    (f : ℝ × ℝ → CStarMatrix (Fin k) (Fin k) ℂ)
    (hf : ContinuousOn f (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    C(unitInterval × unitInterval, CStarMatrix (Fin k) (Fin k) ℂ) :=
  ⟨fun p ↦ f ((p.1 : ℝ), (p.2 : ℝ)),
    hf.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      fun p ↦ Set.mk_mem_prod p.1.2 p.2.2⟩

/-- Converts a continuous unitary 2-parameter matrix family on `[0, 1] × [0, 1]` into a
continuous path in `U(M_k(C([0,1], ℂ)))`. -/
def matrixFamilyToUnitaryPath {k : ℕ}
    (f : ℝ × ℝ → CStarMatrix (Fin k) (Fin k) ℂ)
    (hf : ContinuousOn f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hfu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, f x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ)) :
    C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ))) where
  toFun s :=
    ⟨(matrixContinuousEquiv unitInterval k).symm
        ((matrixFamilyToContinuousMap f hf).curry s), by
      rw [Unitary.mem_iff]
      have hunit : (matrixFamilyToContinuousMap f hf).curry s ∈
          unitary (C(unitInterval, CStarMatrix (Fin k) (Fin k) ℂ)) := by
        rw [Unitary.mem_iff]
        refine ⟨?_, ?_⟩
        · ext t i j
          have hm := (Unitary.mem_iff.mp (hfu ((s : ℝ), (t : ℝ)) (Set.mk_mem_prod s.2 t.2))).1
          simpa [matrixFamilyToContinuousMap] using congrFun (congrFun hm i) j
        · ext t i j
          have hm := (Unitary.mem_iff.mp (hfu ((s : ℝ), (t : ℝ)) (Set.mk_mem_prod s.2 t.2))).2
          simpa [matrixFamilyToContinuousMap] using congrFun (congrFun hm i) j
      have h1 := congrArg (matrixContinuousEquiv unitInterval k).symm (Unitary.mem_iff.mp hunit).1
      have h2 := congrArg (matrixContinuousEquiv unitInterval k).symm (Unitary.mem_iff.mp hunit).2
      rw [map_mul, map_star, map_one] at h1 h2
      exact ⟨h1, h2⟩⟩
  continuous_toFun := Continuous.subtype_mk
    (isometry_matrixContinuousEquiv_symm.continuous.comp
      (matrixFamilyToContinuousMap f hf).curry.continuous) _

/-- Evaluating `matrixFamilyToUnitaryPath f hf hfu s` at `t` recovers `f (s, t)`. -/
lemma ofMatrix_evalMatrix_matrixFamilyToUnitaryPath {k : ℕ}
    {f : ℝ × ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    {hf : ContinuousOn f (Set.Icc 0 1 ×ˢ Set.Icc 0 1)}
    {hfu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, f x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ)}
    (s t : unitInterval) :
    CStarMatrix.ofMatrix
        (evalMatrix (matrixFamilyToUnitaryPath f hf hfu s :
          CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) t) =
      f ((s : ℝ), (t : ℝ)) := by
  rw [ofMatrix_evalMatrix]
  change (matrixContinuousEquiv unitInterval k
    ((matrixContinuousEquiv unitInterval k).symm _)) t = _
  rw [StarAlgEquiv.apply_symm_apply]; rfl

/-- Pointwise strict norm closeness of two unitary matrix families yields strict norm closeness of
their associated paths in `M_k(C([0,1], ℂ))`. -/
lemma norm_matrixFamily_sub_lt {k : ℕ}
    {f g : ℝ × ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    {hf : ContinuousOn f (Set.Icc 0 1 ×ˢ Set.Icc 0 1)}
    {hfu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, f x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ)}
    {hg : ContinuousOn g (Set.Icc 0 1 ×ˢ Set.Icc 0 1)}
    {hgu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, g x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ)}
    {s₁ s₂ : unitInterval} {c : ℝ} (hc : 0 < c)
    (hpt : ∀ t : unitInterval, ‖f ((s₁ : ℝ), (t : ℝ)) - g ((s₂ : ℝ), (t : ℝ))‖ < c) :
    ‖(matrixFamilyToUnitaryPath f hf hfu s₁ : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) -
      (matrixFamilyToUnitaryPath g hg hgu s₂ : _)‖ < c := by
  let diff := matrixContinuousEquiv unitInterval k
    ((matrixFamilyToUnitaryPath f hf hfu s₁ : CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)) -
      (matrixFamilyToUnitaryPath g hg hgu s₂ : _))
  rw [← norm_matrixContinuousEquiv]
  change ‖diff‖ < c
  rw [ContinuousMap.norm_lt_iff _ hc]
  intro t
  have heq : diff t = f ((s₁ : ℝ), (t : ℝ)) - g ((s₂ : ℝ), (t : ℝ)) := by
    simp only [diff, map_sub, ContinuousMap.sub_apply]
    rw [← ofMatrix_evalMatrix, ← ofMatrix_evalMatrix,
      ofMatrix_evalMatrix_matrixFamilyToUnitaryPath,
      ofMatrix_evalMatrix_matrixFamilyToUnitaryPath]
  rw [heq]; exact hpt t

/-- Smooth (`ContDiff ℝ ∞`) unitary approximation of a continuous unitary path
`u : C([0,1], U(M_k(ℂ)))` within arbitrary tolerance `η > 0`. -/
theorem approx_unitary_cont_by_contDiff {k : ℕ}
    (u : C(unitInterval, unitary (CStarMatrix (Fin k) (Fin k) ℂ)))
    {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ → CStarMatrix (Fin k) (Fin k) ℂ,
      ContDiff ℝ ∞ g ∧
      (∀ t : ℝ, g t ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ)) ∧
      (∀ t : unitInterval, ‖g (t : ℝ) - (u t : CStarMatrix (Fin k) (Fin k) ℂ)‖ < η) := by
  let B := CStarMatrix (Fin k) (Fin k) ℂ
  obtain ⟨r₀, hr₀, r₁, hr₁, logU, _, _, hlog_spec⟩ := exists_local_unitary_log k
  let δ : ℝ := min r₀ (η / 2)
  have hδ : 0 < δ := lt_min hr₀.1 (half_pos hη)
  have huc : UniformContinuous fun t : unitInterval ↦ (u t : B) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp u.continuous)
  obtain ⟨r_uc, hr_uc_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / r_uc)
  have hM_pos : 0 < M := by exact_mod_cast lt_trans (div_pos zero_lt_one hr_uc_pos) hM_gt
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hinv_lt_r : (1 : ℝ) / M < r_uc := by
    rw [div_lt_iff₀ hM_real_pos]; linarith [(div_lt_iff₀ hr_uc_pos).mp hM_gt]
  let t_grid : Fin (M + 1) → unitInterval := fun i ↦
    ⟨(i : ℝ) / M, ⟨div_nonneg (Nat.cast_nonneg _) hM_real_pos.le,
      (div_le_one hM_real_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ i.2)⟩⟩
  let v : Fin (M + 1) → B := fun i ↦ (u (t_grid i) : B)
  have hv_u : ∀ i : Fin (M + 1), v i ∈ unitary B := fun i ↦ (u (t_grid i)).2
  let stepU : Fin M → B := fun i ↦ star (v i.castSucc) * v i.succ
  have hstep_u : ∀ i : Fin M, stepU i ∈ unitary B := fun i ↦
    Submonoid.mul_mem _ (Unitary.star_mem (hv_u i.castSucc)) (hv_u i.succ)
  have hstep_dist : ∀ i : Fin M, ‖stepU i - 1‖ < δ := fun i ↦ by
    rw [show stepU i = star (v i.castSucc) * v i.succ from rfl,
      norm_unitary_star_mul_sub_one (hv_u i.castSucc)]
    have hd : dist (t_grid i.succ) (t_grid i.castSucc) < r_uc := by
      rw [Subtype.dist_eq, Real.dist_eq,
        show (t_grid i.succ : ℝ) - (t_grid i.castSucc : ℝ) = 1 / M by
          change ((i.1 + 1 : ℕ) : ℝ) / M - (i.1 : ℝ) / M = 1 / M; push_cast; ring,
        abs_of_pos (div_pos zero_lt_one hM_real_pos)]
      exact hinv_lt_r
    simpa only [dist_eq_norm] using hr_uc hd
  let S : Fin M → B := fun i ↦ logU (stepU i)
  have hS_spec : ∀ i : Fin M,
      ‖S i‖ < r₁ ∧ NormedSpace.exp (S i) = stepU i ∧ star (S i) = -(S i) := fun i ↦
    ⟨(hlog_spec (stepU i) (hstep_u i) ((hstep_dist i).trans_le (min_le_left _ _))).1,
      (hlog_spec (stepU i) (hstep_u i) ((hstep_dist i).trans_le (min_le_left _ _))).2.1,
      (hlog_spec (stepU i) (hstep_u i) ((hstep_dist i).trans_le (min_le_left _ _))).2.2.1⟩
  let g : ℝ → B := fun t ↦ v 0 * (List.ofFn fun i : Fin M ↦
    NormedSpace.exp (Real.smoothTransition ((M : ℝ) * t - (i : ℝ)) • S i)).prod
  refine ⟨g, ?_, ?_, ?_⟩
  · refine contDiff_const.mul (contDiff_list_prod_ofFn fun i ↦ ?_)
    have hξ : ContDiff ℝ ∞ fun t : ℝ ↦ Real.smoothTransition ((M : ℝ) * t - (i : ℝ)) :=
      (Real.smoothTransition.contDiff (n := ⊤)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_real_smul_cstar hξ contDiff_const)
  · intro t
    refine Submonoid.mul_mem _ (hv_u 0) (list_prod_ofFn_mem_unitary fun i ↦
      exp_skewHerm_mem_unitary ?_)
    rw [star_smul, star_trivial, (hS_spec i).2.2, smul_neg]
  · intro t
    have hxt : ∃ i₀ : Fin M, (i₀ : ℝ) ≤ (M : ℝ) * (t : ℝ) ∧ (M : ℝ) * (t : ℝ) ≤ (i₀ : ℝ) + 1 := by
      by_cases ht1 : (t : ℝ) = 1
      · refine ⟨⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩, ?_, ?_⟩
        · rw [ht1, mul_one]; exact_mod_cast Nat.sub_le M 1
        · rw [ht1, mul_one]; exact_mod_cast (Nat.sub_add_cancel hM_pos).symm.le
      · have hmul_nn : 0 ≤ (M : ℝ) * (t : ℝ) := mul_nonneg hM_real_pos.le t.2.1
        have hmul_lt : (M : ℝ) * (t : ℝ) < (M : ℝ) := by
          simpa only [mul_one] using
            mul_lt_mul_of_pos_left (lt_of_le_of_ne t.2.2 ht1) hM_real_pos
        exact ⟨⟨Nat.floor ((M : ℝ) * (t : ℝ)),
          by exact_mod_cast (Nat.floor_le hmul_nn).trans_lt hmul_lt⟩,
          Nat.floor_le hmul_nn, (Nat.lt_floor_add_one _).le⟩
    obtain ⟨i₀, hi₀_le, hi₀_ge⟩ := hxt
    let fac : Fin M → B := fun i ↦
      NormedSpace.exp (Real.smoothTransition ((M : ℝ) * (t : ℝ) - (i : ℝ)) • S i)
    have hgt_one : ∀ r : Fin M, i₀ < r → fac r = 1 := fun r hr ↦ by
      have hle_r : (i₀ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hr
      have hnonpos : (M : ℝ) * (t : ℝ) - (r : ℝ) ≤ 0 := by linarith
      simp [fac, Real.smoothTransition.zero_of_nonpos hnonpos]
    have hpref : ∀ j : Fin i₀.1,
        fac ⟨j.1, by omega⟩ = star (v ⟨j.1, by omega⟩) * v ⟨j.1 + 1, by omega⟩ := fun j ↦ by
      have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
      have hge1 : 1 ≤ (M : ℝ) * (t : ℝ) - (j.1 : ℝ) := by
        have h1 : ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by push_cast; ring
        linarith
      have hj_lt : j.1 < M := j.2.trans i₀.2
      change NormedSpace.exp
        (Real.smoothTransition ((M : ℝ) * (t : ℝ) - (j.1 : ℝ)) • S ⟨j.1, hj_lt⟩) = _
      rw [Real.smoothTransition.one_of_one_le hge1, one_smul, (hS_spec ⟨j.1, hj_lt⟩).2.1]; rfl
    have hg_eq : g (t : ℝ) = v i₀.castSucc * fac i₀ := by
      dsimp only [g]
      rw [list_prod_ofFn_eq_prefix_mul_of_gt_eq_one (f := fac) i₀ hgt_one, ← mul_assoc]
      have hpref_prod : (List.ofFn fun j : Fin i₀.1 ↦ fac ⟨j.1, by omega⟩).prod =
          (List.ofFn fun j : Fin i₀.1 ↦
            star (v ⟨j.1, by omega⟩) * v ⟨j.1 + 1, by omega⟩).prod := by
        congr 1; exact List.ofFn_inj.mpr (funext hpref)
      rw [hpref_prod, list_prod_ofFn_telescope hv_u i₀.1 i₀.2.le]; rfl
    have hdiff1 : ‖g (t : ℝ) - v i₀.castSucc‖ < η / 2 := by
      rw [hg_eq, norm_unitary_mul_sub_self (hv_u i₀.castSucc)]
      have hα : Real.smoothTransition ((M : ℝ) * (t : ℝ) - (i₀ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hle := norm_exp_smul_sub_one_le (hS_spec i₀).2.2 ((hS_spec i₀).1.trans hr₁.2) hα
      rw [(hS_spec i₀).2.1] at hle
      exact hle.trans_lt ((hstep_dist i₀).trans_le (min_le_right _ _))
    have hdiff2 : ‖v i₀.castSucc - (u t : B)‖ < η / 2 := by
      have hd : dist (t_grid i₀.castSucc) t < r_uc := by
        rw [Subtype.dist_eq, Real.dist_eq]
        dsimp only [t_grid]
        have h1 : (i₀ : ℝ) / M - (t : ℝ) = ((i₀ : ℝ) - (M : ℝ) * (t : ℝ)) / M := by
          field_simp [hM_real_pos.ne']
        rw [Fin.val_castSucc, h1, abs_div, abs_of_pos hM_real_pos]
        exact (div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩)
          hM_real_pos.le).trans_lt hinv_lt_r
      have hlt : ‖v i₀.castSucc - (u t : B)‖ < δ := by
        simpa only [dist_eq_norm] using hr_uc hd
      exact hlt.trans_le (min_le_right _ _)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt (by linarith)

/-- Bounds `eVariationOn f [a, b]` by `ENNReal.ofReal (C * (hi - lo))` from a monotone potential
bound `dist (f p₂) (f p₁) ≤ C * (φ p₂ - φ p₁)`. -/
lemma eVariationOn_Icc_le_of_dist_le {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {a b C lo hi : ℝ} (hC : 0 ≤ C) {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Set.Icc a b, φ x ∈ Set.Icc lo hi)
    (hstep : ∀ p₁ ∈ Set.Icc a b, ∀ p₂ ∈ Set.Icc a b, p₁ ≤ p₂ →
      dist (f p₂) (f p₁) ≤ C * (φ p₂ - φ p₁)) :
    eVariationOn f (Set.Icc a b) ≤ ENNReal.ofReal (C * (hi - lo)) := by
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  have hsum_eq : ∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range m, dist (f (u (i + 1))) (f (u i))) := by
    simp_rw [edist_dist]; exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg).symm
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    ∑ i ∈ Finset.range m, dist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range m, C * (φ (u (i + 1)) - φ (u i)) :=
        Finset.sum_le_sum fun i _ ↦
          hstep (u i) (hu_mem i) (u (i + 1)) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
    _ = C * (φ (u m) - φ (u 0)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ φ (u i)) m]
    _ ≤ C * (hi - lo) := mul_le_mul_of_nonneg_left
        (sub_le_sub (hφ (u m) (hu_mem m)).2 (hφ (u 0) (hu_mem 0)).1) hC

private lemma eVariationOn_Icc_le_add_of_step_le {E : Type*} [NormedAddCommGroup E]
    {f g : ℝ → E} {δ Lg : ℝ} (hδ : 0 ≤ δ) (hLg_nn : 0 ≤ Lg)
    (hLg : eVariationOn g (Set.Icc 0 1) = ENNReal.ofReal Lg)
    (hstep : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, s₁ ≤ s₂ →
      ‖f s₂ - f s₁‖ ≤ ‖g s₂ - g s₁‖ + δ * (s₂ - s₁)) :
    eVariationOn f (Set.Icc 0 1) ≤ ENNReal.ofReal (Lg + δ) := by
  refine iSup_le fun ⟨m, u, hu_mono, hu_mem⟩ ↦ ?_
  have hsum_eq : ∑ i ∈ Finset.range m, edist (f (u (i + 1))) (f (u i)) =
      ENNReal.ofReal (∑ i ∈ Finset.range m, ‖f (u (i + 1)) - f (u i)‖) := by
    simp_rw [edist_dist, dist_eq_norm]
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _).symm
  rw [hsum_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hg_sum : ∑ i ∈ Finset.range m, ‖g (u (i + 1)) - g (u i)‖ ≤ Lg := by
    have he := eVariationOn.sum_le (f := g) (n := m) hu_mono hu_mem
    have heq : ∑ i ∈ Finset.range m, edist (g (u (i + 1))) (g (u i)) =
        ENNReal.ofReal (∑ i ∈ Finset.range m, ‖g (u (i + 1)) - g (u i)‖) := by
      simp_rw [edist_dist, dist_eq_norm]
      exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _).symm
    rw [heq, hLg] at he; exact (ENNReal.ofReal_le_ofReal_iff hLg_nn).mp he
  have htele : ∑ i ∈ Finset.range m, δ * (u (i + 1) - u i) ≤ δ := by
    rw [← Finset.mul_sum, Finset.sum_range_sub u m]
    exact mul_le_of_le_one_right hδ (by linarith [(hu_mem m).2, (hu_mem 0).1])
  calc
    ∑ i ∈ Finset.range m, ‖f (u (i + 1)) - f (u i)‖
      ≤ ∑ i ∈ Finset.range m, (‖g (u (i + 1)) - g (u i)‖ + δ * (u (i + 1) - u i)) :=
        Finset.sum_le_sum fun i _ ↦
          hstep (u i) (hu_mem i) (u (i + 1)) (hu_mem (i + 1)) (hu_mono (Nat.le_succ i))
    _ = (∑ i ∈ Finset.range m, ‖g (u (i + 1)) - g (u i)‖) +
          ∑ i ∈ Finset.range m, δ * (u (i + 1) - u i) := Finset.sum_add_distrib
    _ ≤ Lg + δ := add_le_add hg_sum htele

private lemma hasDerivWithinAt_first_of_contDiffOn {k : ℕ}
    {f : ℝ × ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ f (x, t))
      (derivWithin (fun x ↦ f (x, t)) (Set.Icc 0 1) s) (Set.Icc 0 1) s :=
  (((hf.of_le (by simp)).comp (contDiffOn_id.prodMk contDiffOn_const)
    fun _ hx ↦ Set.mk_mem_prod hx ht).differentiableOn one_ne_zero s hs).hasDerivWithinAt

/-- If two smooth unitary 2-parameter matrix families on `[0, 1]^2` have `s`-derivatives within
`δ` uniformly in `(s, t)`, and one induces a rectifiable unitary path, then so does the other and
their path lengths differ by at most `δ`. -/
theorem abs_unitaryPathLength_sub_le_of_derivWithin_sub_le {k : ℕ}
    {f g : ℝ × ℝ → CStarMatrix (Fin k) (Fin k) ℂ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hfu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, f x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ))
    (hg : ContDiffOn ℝ ∞ g (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hgu : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1, g x ∈ unitary (CStarMatrix (Fin k) (Fin k) ℂ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hderiv : ∀ x ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1,
      ‖derivWithin (fun s ↦ f (s, x.2)) (Set.Icc 0 1) x.1 -
        derivWithin (fun s ↦ g (s, x.2)) (Set.Icc 0 1) x.1‖ ≤ δ)
    (hg_fin : CStarAlgebra.unitaryPathLength
      (matrixFamilyToUnitaryPath g hg.continuousOn hgu) < ⊤) :
    CStarAlgebra.unitaryPathLength (matrixFamilyToUnitaryPath f hf.continuousOn hfu) < ⊤ ∧
      |(CStarAlgebra.unitaryPathLength
          (matrixFamilyToUnitaryPath f hf.continuousOn hfu)).toReal -
        (CStarAlgebra.unitaryPathLength
          (matrixFamilyToUnitaryPath g hg.continuousOn hgu)).toReal| ≤ δ := by
  let A := CStarMatrix (Fin k) (Fin k) C(unitInterval, ℂ)
  let F := matrixFamilyToUnitaryPath f hf.continuousOn hfu
  let G := matrixFamilyToUnitaryPath g hg.continuousOn hgu
  let fFun : ℝ → A := fun s ↦ (F (Set.projIcc 0 1 zero_le_one s) : A)
  let gFun : ℝ → A := fun s ↦ (G (Set.projIcc 0 1 zero_le_one s) : A)
  have hstep_diff : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Set.Icc (0 : ℝ) 1 → s₂ ∈ Set.Icc (0 : ℝ) 1 → s₁ ≤ s₂ →
      |‖fFun s₂ - fFun s₁‖ - ‖gFun s₂ - gFun s₁‖| ≤ δ * (s₂ - s₁) :=
    fun {s₁ s₂} hs₁ hs₂ hs₁₂ ↦ by
      have hpt : ∀ t : unitInterval,
          ‖(f (s₂, (t : ℝ)) - g (s₂, (t : ℝ))) - (f (s₁, (t : ℝ)) - g (s₁, (t : ℝ)))‖ ≤
            δ * (s₂ - s₁) := fun t ↦ by
        have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s hs ↦ (hasDerivWithinAt_first_of_contDiffOn hf hs t.2).sub
            (hasDerivWithinAt_first_of_contDiffOn hg hs t.2))
          (fun s hs ↦ hderiv (s, (t : ℝ)) (Set.mk_mem_prod hs t.2)) hs₁ hs₂
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs₁₂)] using hmv
      have hnorm_sub : ‖(fFun s₂ - fFun s₁) - (gFun s₂ - gFun s₁)‖ ≤ δ * (s₂ - s₁) := by
        dsimp only [fFun, gFun]
        rw [Set.projIcc_of_mem zero_le_one hs₁, Set.projIcc_of_mem zero_le_one hs₂,
          norm_le_iff_forall_evalMatrix _ (mul_nonneg hδ (sub_nonneg.mpr hs₁₂))]
        intro t
        have heq : CStarMatrix.ofMatrix (evalMatrix (((F ⟨s₂, hs₂⟩ : A) - (F ⟨s₁, hs₁⟩ : A)) -
              ((G ⟨s₂, hs₂⟩ : A) - (G ⟨s₁, hs₁⟩ : A))) t) =
            (f (s₂, (t : ℝ)) - g (s₂, (t : ℝ))) - (f (s₁, (t : ℝ)) - g (s₁, (t : ℝ))) := by
          simp only [evalMatrix_sub]
          rw [← CStarMatrix.of_sub_of, ← CStarMatrix.of_sub_of, ← CStarMatrix.of_sub_of,
            ofMatrix_evalMatrix_matrixFamilyToUnitaryPath,
            ofMatrix_evalMatrix_matrixFamilyToUnitaryPath,
            ofMatrix_evalMatrix_matrixFamilyToUnitaryPath,
            ofMatrix_evalMatrix_matrixFamilyToUnitaryPath]
          abel
        rw [heq]; exact hpt t
      exact (abs_norm_sub_norm_le (fFun s₂ - fFun s₁) (gFun s₂ - gFun s₁)).trans hnorm_sub
  let LG : ℝ := (CStarAlgebra.unitaryPathLength G).toReal
  have hLG_eq : eVariationOn gFun (Set.Icc 0 1) = ENNReal.ofReal LG := by
    rw [← CStarAlgebra.unitaryPathLength_def]; exact (ENNReal.ofReal_toReal hg_fin.ne).symm
  have hF_le : CStarAlgebra.unitaryPathLength F ≤ ENNReal.ofReal (LG + δ) := by
    rw [CStarAlgebra.unitaryPathLength_def]
    exact eVariationOn_Icc_le_add_of_step_le hδ ENNReal.toReal_nonneg hLG_eq fun s₁ hs₁ s₂ hs₂ h ↦
      by linarith [(abs_le.mp (hstep_diff hs₁ hs₂ h)).2]
  have hf_fin : CStarAlgebra.unitaryPathLength F < ⊤ := lt_of_le_of_lt hF_le ENNReal.ofReal_lt_top
  let LF : ℝ := (CStarAlgebra.unitaryPathLength F).toReal
  have hLF_eq : eVariationOn fFun (Set.Icc 0 1) = ENNReal.ofReal LF := by
    rw [← CStarAlgebra.unitaryPathLength_def]; exact (ENNReal.ofReal_toReal hf_fin.ne).symm
  have hLF_le : LF ≤ LG + δ :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hδ) hF_le
  have hG_le : CStarAlgebra.unitaryPathLength G ≤ ENNReal.ofReal (LF + δ) := by
    rw [CStarAlgebra.unitaryPathLength_def]
    exact eVariationOn_Icc_le_add_of_step_le hδ ENNReal.toReal_nonneg hLF_eq fun s₁ hs₁ s₂ hs₂ h ↦
      by linarith [(abs_le.mp (hstep_diff hs₁ hs₂ h)).1]
  have hLG_le : LG ≤ LF + δ :=
    ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg hδ) hG_le
  exact ⟨hf_fin, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end SmoothMatrixFamily

end Papers.arxiv_1212_6809

end
