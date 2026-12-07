module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisong Yang, Ruifeng Zhang, "Existence of
   Optical Vortices", arXiv:1209.1449 (v2), https://arxiv.org/abs/1209.1449. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.WeakStarCompactness
public import Papers.arxiv_1209_1449.RadialGN
public import Papers.arxiv_1209_1449.Regularity
public import Papers.arxiv_1209_1449.TentProfile

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_1209_1449.Inequalities

/-!
# Constrained Minimization and Theorem 2.1 for Focusing Optical Vortices

Existence of positive constrained minimizers and classical vortex solution pairs `(u, β)` for the
focusing (`s = 1`) radial $n$-vortex problem, lower and sign bounds on the wave propagation
constant $\beta$, small-power nonexistence, and the non-positive potential corollaries.

## Main declarations

- `exists_constrainedMinimizer_focusing`: direct-method existence of a nonnegative constrained
  minimizer for $0 < P_0 < 4\pi |n|$.
- `theorem1_part_i`, `exists_pos_isVortexSolution_focusing`: existence of a strictly positive
  interior solution pair `(u, β)` with $P(u) < 4\pi |n|$.
- `theorem1_part_ii`, `theorem1_part_ii_alt`: lower bounds `(2.9)` and `(2.42)` on $\beta$.
- `theorem1_part_iii`, `theorem1_part_iii_sqrt`: negative propagation constant criterion `(2.10)`.
- `theorem1_part_iv`, `theorem1_part_iv_of_Ioc`: small-power nonexistence `(iv)` for
  $P(u) \le 1/2$.
- `beta_neg_of_pot_nonpos`, `eq_zero_of_pot_nonpos_small_beamPower`,
  `eq_zero_of_pot_nonpos_small_beamPower_beta_nonneg`: non-positive potential corollaries
  `(4.9)`--`(4.10)` in Section 4.

## Source correspondence

Formalizes Theorem 2.1 (parts `(i)`--`(iv)`, equations `(2.9)`, `(2.10)`, `(2.32)`--`(2.33)`,
`(2.42)`, `(2.43)`, `(2.46)`--`(2.47)`) and the Section 4 focusing non-positive potential
corollaries (`(4.9)`--`(4.10)`) of `arXiv:1209.1449v2` (`main.tex`), proved under standard Lean
axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_1209_1449

/-! ### Existence of nonnegative constrained minimizers and Theorem 2.1(i) -/

/-- Direct-method existence of a nonnegative constrained minimizer for the focusing (`s = 1`)
action functional when $n \neq 0$, $V$ is continuous on $[0, R]$, and $0 < P_0 < 4\pi |n|$. -/
theorem exists_constrainedMinimizer_focusing {R P₀ : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hn : n ≠ 0) (hP0_lt : P₀ < 4 * Real.pi * |(n : ℝ)|)
    (hV : ContinuousOn V (Icc 0 R)) :
    ∃ u : ℝ → ℝ, IsConstrainedMinimizer R n V 1 P₀ u ∧ ∀ r ∈ Icc 0 R, 0 ≤ u r := by
  let S : Set ℝ :=
    (fun v : VortexSpace R ↦ actionFunctional R n V 1 v) ''
      {v : VortexSpace R | beamPower R v = P₀}
  obtain ⟨b, _, hu₀_adm, hu₀_P, _⟩ := exists_tentProfile_beamPower_eq hR hP0
  let u₀ : VortexSpace R := VortexSpace.ofAdmissible hR hu₀_adm
  have hu₀_PH : beamPower R u₀ = P₀ := (VortexSpace.beamPower_ofAdmissible hR hu₀_adm).trans hu₀_P
  have hS_ne : S.Nonempty := ⟨actionFunctional R n V 1 u₀, u₀, hu₀_PH, rfl⟩
  have hS_bdd : BddBelow S := by
    refine ⟨-(1 / (4 * Real.pi)) * P₀ * potAbsMax V R, ?_⟩
    rintro y ⟨v, hvP, rfl⟩
    have hcoerc := actionFunctional_coercive_of_beamPower_lt hR hn hP0 hP0_lt hV hvP
    have hsq : P₀ ^ 2 < (4 * Real.pi * |(n : ℝ)|) ^ 2 := by nlinarith
    have hfrac : P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by nlinarith [sq_abs (n : ℝ)])
    have hc_pos : 0 < (1 - P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)) / 4 := by linarith
    have hnonneg : 0 ≤ ((1 - P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)) / 4) * ‖v‖ ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    linarith
  let α : ℝ := sInf S
  have hex_seq : ∀ m : ℕ, ∃ u : VortexSpace R,
      beamPower R u = P₀ ∧ actionFunctional R n V 1 u < α + 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨y, ⟨u, huP, rfl⟩, hy⟩ :=
      exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right α (by positivity : 0 < (1 : ℝ) / (m + 1)))
    exact ⟨u, huP, hy⟩
  choose seq hseq_P hseq_I using hex_seq
  let u_pos : ℕ → VortexSpace R := fun m ↦ (seq m).abs hR
  have hu_P : ∀ m, beamPower R (u_pos m) = P₀ := fun m ↦
    (VortexSpace.beamPower_abs_vortex hR (seq m)).trans (hseq_P m)
  have hu_I : ∀ m, actionFunctional R n V 1 (u_pos m) < α + 1 / ((m : ℝ) + 1) := fun m ↦
    (VortexSpace.actionFunctional_abs_le hR n V 1 (seq m)).trans_lt (hseq_I m)
  have hu_nn : ∀ m r, 0 ≤ u_pos m r := fun m r ↦ VortexSpace.abs_nonneg hR (seq m) r
  let M : ℝ :=
    (α + 1 + (1 / (4 * Real.pi)) * P₀ * potAbsMax V R) /
      ((1 - P₀ ^ 2 / (16 * Real.pi ^ 2 * (n : ℝ) ^ 2)) / 4)
  have hu_norm : ∀ m, ‖u_pos m‖ ≤ Real.sqrt (max M 0) := by
    intro m
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
    have hle : ‖u_pos m‖ ^ 2 ≤ M :=
      vortex_norm_sq_le_of_actionFunctional_le hR hn hP0 hP0_lt hV (hu_P m)
        ((hu_I m).le.trans (by linarith))
    rw [← Real.sqrt_sq (norm_nonneg (u_pos m))]
    exact Real.sqrt_le_sqrt (hle.trans (le_max_left _ _))
  obtain ⟨w, _, φ, hφ, hw⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hu_norm
  have hw_P : beamPower R w = P₀ := by
    have hlim := tendsto_beamPower_of_tendsto_toWeakSpace hR hw
    have hconst : Tendsto (fun k ↦ beamPower R (u_pos (φ k))) atTop (𝓝 P₀) := by
      simp only [hu_P]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hconst
  have hw_nn : ∀ r ∈ Icc 0 R, 0 ≤ w r := fun r hr ↦
    ge_of_tendsto (tendsto_apply_of_tendsto_toWeakSpace hR hw hr)
      (Eventually.of_forall fun k ↦ hu_nn (φ k) r)
  have hI_lim : Tendsto (fun k ↦ actionFunctional R n V 1 (u_pos (φ k))) atTop (𝓝 α) := by
    have hup : Tendsto (fun k : ℕ ↦ α + 1 / ((k : ℝ) + 1)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup ?_ ?_
    · exact fun k ↦ csInf_le hS_bdd ⟨u_pos (φ k), hu_P (φ k), rfl⟩
    · intro k
      have hk : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
      have hdiv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact (hu_I (φ k)).le.trans (add_le_add le_rfl hdiv)
  have hw_I_le : actionFunctional R n V 1 w ≤ α := by
    have hlsc := actionFunctional_le_liminf_of_tendsto_toWeakSpace hR n hV 1 hw
    rwa [hI_lim.liminf_eq] at hlsc
  have hw_minH : ∀ v : VortexSpace R, beamPower R v = P₀ →
      actionFunctional R n V 1 w ≤ actionFunctional R n V 1 v := fun v hvP ↦
    hw_I_le.trans (csInf_le hS_bdd ⟨v, hvP, rfl⟩)
  obtain ⟨β, hsol⟩ := isVortexSolution_of_constrained_minimizer hR hP0 n hV 1 hw_P hw_minH
  have hw_adm : IsAdmissible R (w : ℝ → ℝ) := isAdmissible_of_isVortexSolution hR hn hV 1 β hsol
  refine ⟨w, isConstrainedMinimizer_iff.mpr ⟨hw_adm, hw_P, fun v hv_adm hv_P ↦ ?_⟩, hw_nn⟩
  let vH : VortexSpace R := VortexSpace.ofAdmissible hR hv_adm
  have hvH_P : beamPower R vH = P₀ := (VortexSpace.beamPower_ofAdmissible hR hv_adm).trans hv_P
  calc actionFunctional R n V 1 w ≤ actionFunctional R n V 1 vH := hw_minH vH hvH_P
    _ = actionFunctional R n V 1 v := VortexSpace.actionFunctional_ofAdmissible hR n V 1 hv_adm

/-- **Theorem 2.1(i)**: for $n \neq 0$, continuous $V$ on $[0, R]$, and $0 < P_0 < 4\pi |n|$,
the constrained minimization problem produces a classical vortex solution pair `(u, β)` with
$u > 0$ on $(0, R)$ and $P(u) < 4\pi |n|$. -/
theorem theorem1_part_i {R P₀ : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hn : n ≠ 0) (hP0_lt : P₀ < 4 * Real.pi * |(n : ℝ)|)
    (hV : ContinuousOn V (Icc 0 R)) :
    ∃ (u : ℝ → ℝ) (β : ℝ), IsConstrainedMinimizer R n V 1 P₀ u ∧
      IsVortexSolution R n V 1 β u ∧ (∀ r ∈ Ioo 0 R, 0 < u r) ∧
      beamPower R u < 4 * Real.pi * |(n : ℝ)| := by
  obtain ⟨u, hmin, hnn⟩ := exists_constrainedMinimizer_focusing hR hP0 hn hP0_lt hV
  obtain ⟨β, hsol⟩ := isVortexSolution_of_isConstrainedMinimizer hR hP0 n hV 1 hmin
  have hP : beamPower R u = P₀ := (isConstrainedMinimizer_iff.mp hmin).2.1
  have hpos : ∀ r ∈ Ioo 0 R, 0 < u r :=
    pos_on_Ioo_of_isVortexSolution_nonneg hR hV 1 β hsol
      (fun r hr ↦ hnn r (Ioo_subset_Icc_self hr)) (hP.symm ▸ hP0)
  exact ⟨u, β, hmin, hsol, hpos, hP.symm ▸ hP0_lt⟩

/-- Unconditional existence form of **Theorem 2.1(i)**: for any $n \neq 0$, $R > 0$, and
continuous $V$ on $[0, R]$, there exists a classical solution pair `(u, β)` with $u > 0$ on
$(0, R)$ and $P(u) < 4\pi |n|$. -/
theorem exists_pos_isVortexSolution_focusing {R : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) :
    ∃ (u : ℝ → ℝ) (β : ℝ), IsVortexSolution R n V 1 β u ∧ (∀ r ∈ Ioo 0 R, 0 < u r) ∧
      beamPower R u < 4 * Real.pi * |(n : ℝ)| := by
  have hn_pos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have hP0 : 0 < 2 * Real.pi * |(n : ℝ)| := by positivity
  have hP0_lt : 2 * Real.pi * |(n : ℝ)| < 4 * Real.pi * |(n : ℝ)| := by nlinarith [Real.pi_pos]
  obtain ⟨u, β, _, hsol, hpos, hpow⟩ := theorem1_part_i hR hP0 hn hP0_lt hV
  exact ⟨u, β, hsol, hpos, hpow⟩

/-! ### Lower estimate on `β`: Theorem 2.1(ii) -/

/-- **Theorem 2.1(ii), form `(2.42)`**: lower estimate on the Lagrange multiplier $\beta$
of a focusing constrained minimizer solution `(u, β)`. -/
theorem theorem1_part_ii_alt {R P₀ β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hmin : IsConstrainedMinimizer R n V 1 P₀ u) (hsol : IsVortexSolution R n V 1 β u) :
    (12 / R ^ 2) * (7 / (60 * Real.pi) * P₀ -
      ((1 / 12 : ℝ) * potNegMax V R * R ^ 2 + 1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1))) ≤ β := by
  rcases isConstrainedMinimizer_iff.mp hmin with ⟨hu_adm, hu_P, hu_min⟩
  rcases isAdmissible_iff.mp hu_adm with ⟨_, _, _, hu_fe⟩
  rcases hasFiniteEnergy_iff.mp hu_fe with ⟨hdu_int, hu2_int, hu4_int⟩
  rcases isVortexSolution_iff.mp hsol with ⟨hu_c, _, _, _, _⟩
  have hi_du : IntervalIntegrable (fun r ↦ r * (deriv u r) ^ 2) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hdu_int
  have hi_u2r : IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
      ((hu2_int.const_mul ((n : ℝ) ^ 2)).congr (Eventually.of_forall fun _ ↦ by ring))
  have hi_Vu2 : IntervalIntegrable (fun r ↦ r * V r * (u r) ^ 2) volume 0 R :=
    ((continuousOn_id.mul hV).mul (hu_c.pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_u4 : IntervalIntegrable (fun r ↦ r * (u r) ^ 4) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hu4_int
  have hi_u4_half : IntervalIntegrable (fun r ↦ (1 : ℝ) * (r / 2) * (u r) ^ 4) volume 0 R :=
    (show (fun r ↦ (1 : ℝ) * (r / 2) * (u r) ^ 4) = fun r ↦ (1 / 2 : ℝ) * (r * (u r) ^ 4) from
      funext fun _ ↦ by ring) ▸ hi_u4.const_mul (1 / 2 : ℝ)
  have hI_split : 2 * actionFunctional R n V 1 u =
      (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
      (∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2) -
      (∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2) -
      (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..R, r * (u r) ^ 4) := by
    rw [actionFunctional_def, intervalIntegral.integral_sub ((hi_du.add hi_u2r).sub hi_Vu2)
      hi_u4_half, intervalIntegral.integral_sub (hi_du.add hi_u2r) hi_Vu2,
      intervalIntegral.integral_add hi_du hi_u2r]
    have h4eq : ∫ r in (0 : ℝ)..R, (1 : ℝ) * (r / 2) * (u r) ^ 4 =
        (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [h4eq]; ring
  have hvirial := virial_identity_of_isVortexSolution hR hn hV 1 β hsol
  have hvir_split : β * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2) + (∫ r in (0 : ℝ)..R, r * (u r) ^ 4) -
      ((∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2) +
        (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2)) := by
    rw [hvirial, show (fun r ↦ r * V r * (u r) ^ 2 + 1 * r * (u r) ^ 4) =
        fun r ↦ r * V r * (u r) ^ 2 + r * (u r) ^ 4 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add hi_Vu2 hi_u4, intervalIntegral.integral_add hi_u2r hi_du]
  obtain ⟨b, _, hu₀_adm, hu₀_P, hab⟩ := exists_tentProfile_beamPower_eq hR hP0
  let a : ℝ := R / 2
  have ha : 0 < a := half_pos hR
  have h2a : 2 * a = R := by dsimp only [a]; ring
  have htent_le := actionFunctional_tentProfile_le ha n (h2a.symm ▸ hV) b
  rw [h2a] at htent_le
  have hI_le : actionFunctional R n V 1 u ≤
      b ^ 2 * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
        (1 / 3 : ℝ) * potNegMax V R * a ^ 2 - (1 / 10 : ℝ) * a ^ 2 * b ^ 2) :=
    (hu_min (tentProfile a b) hu₀_adm hu₀_P).trans htent_le
  have h227 : -2 * (b ^ 2 * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
        (1 / 3 : ℝ) * potNegMax V R * a ^ 2 - (1 / 10 : ℝ) * a ^ 2 * b ^ 2)) +
      (1 / 2 : ℝ) * (∫ r in (0 : ℝ)..R, r * (u r) ^ 4) ≤
      β * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) := by
    linarith
  have hIu2_eq : ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 = P₀ / (2 * Real.pi) := by
    have hdef := beamPower_def R u; rw [hu_P] at hdef
    field_simp [Real.pi_ne_zero]; linarith
  have hP2 : (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) ^ 2 / R ^ 2 ≤
      (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
    have hcs := sq_integral_mul_sq_le_half_sq_mul_integral_mul_pow_four_ofAdmissible hR hu_adm
    rw [div_le_iff₀ (sq_pos_of_pos hR)]; linarith
  have hb_sq : b ^ 2 = 3 * P₀ / (Real.pi * R ^ 2) := by
    have h1 : (R / 2) ^ 2 * b ^ 2 = 3 * P₀ / (4 * Real.pi) := hab
    field_simp [hR.ne', Real.pi_ne_zero] at h1 ⊢; linarith
  have h_ident : (P₀ / (2 * Real.pi)) * ((12 / R ^ 2) * (7 / (60 * Real.pi) * P₀ -
      ((1 / 12 : ℝ) * potNegMax V R * R ^ 2 + 1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1)))) =
      -2 * (b ^ 2 * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1) +
        (1 / 3 : ℝ) * potNegMax V R * a ^ 2 - (1 / 10 : ℝ) * a ^ 2 * b ^ 2)) +
      (P₀ / (2 * Real.pi)) ^ 2 / R ^ 2 := by
    rw [hb_sq]; dsimp only [a]; field_simp [hR.ne', Real.pi_ne_zero]; ring
  have hIu2_pos : 0 < P₀ / (2 * Real.pi) := by positivity
  have hmul_le : (P₀ / (2 * Real.pi)) * ((12 / R ^ 2) * (7 / (60 * Real.pi) * P₀ -
      ((1 / 12 : ℝ) * potNegMax V R * R ^ 2 + 1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1)))) ≤
      (P₀ / (2 * Real.pi)) * β := by
    rw [h_ident, ← hIu2_eq]; linarith
  exact le_of_mul_le_mul_left hmul_le hIu2_pos

/-- **Theorem 2.1(ii), form `(2.9)`**: lower bound on the propagation constant $\beta$
of a focusing constrained minimizer solution `(u, β)`. -/
theorem theorem1_part_ii {R P₀ β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hmin : IsConstrainedMinimizer R n V 1 P₀ u) (hsol : IsVortexSolution R n V 1 β u) :
    7 * P₀ / (5 * Real.pi * R ^ 2) - potNegMax V R -
      (12 / R ^ 2) * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1)) ≤ β := by
  have heq : 7 * P₀ / (5 * Real.pi * R ^ 2) - potNegMax V R -
      (12 / R ^ 2) * (1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1)) =
      (12 / R ^ 2) * (7 / (60 * Real.pi) * P₀ -
        ((1 / 12 : ℝ) * potNegMax V R * R ^ 2 + 1 + (n : ℝ) ^ 2 * (2 * Real.log 2 - 1))) := by
    field_simp [hR.ne', Real.pi_ne_zero]; ring
  rw [heq]
  exact theorem1_part_ii_alt hR hP0 hn hV hmin hsol

/-! ### Sign criterion for `β < 0`: Theorem 2.1(iii) -/

/-- **Theorem 2.1(iii)** (squared form): if $P(u) = P_0 > 0$ and
$\frac{P_0^2}{4\pi^2} + \max_{r \in [0, R]} r^2 V^+(r) < n^2$, then $\beta < 0$. -/
theorem theorem1_part_iii {R P₀ β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hV : ContinuousOn V (Icc 0 R)) (hn : n ≠ 0)
    (hsol : IsVortexSolution R n V 1 β u) (hP : beamPower R u = P₀)
    (hcond : P₀ ^ 2 / (4 * Real.pi ^ 2) + weightedPotPosMax V R < (n : ℝ) ^ 2) :
    β < 0 := by
  have hu_adm := isAdmissible_of_isVortexSolution hR hn hV 1 β hsol
  have hvir := virial_identity_of_isVortexSolution hR hn hV 1 β hsol
  refine beta_neg_of_virial_weightedPotPosMax hR hV hu_adm ?_ (hP.symm ▸ hP0) (hP.symm ▸ hcond)
  simpa only [one_mul] using hvir

/-- **Theorem 2.1(iii)** (`(Piii)` square-root form): if $P(u) = P_0 > 0$ and
$|n| > \sqrt{\frac{P_0^2}{4\pi^2} + \max_{r \in [0, R]} r^2 V^+(r)}$, then $\beta < 0$. -/
theorem theorem1_part_iii_sqrt {R P₀ β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hV : ContinuousOn V (Icc 0 R)) (hn : n ≠ 0)
    (hsol : IsVortexSolution R n V 1 β u) (hP : beamPower R u = P₀)
    (hcond : Real.sqrt (P₀ ^ 2 / (4 * Real.pi ^ 2) + weightedPotPosMax V R) < |(n : ℝ)|) :
    β < 0 := by
  have hnn : 0 ≤ P₀ ^ 2 / (4 * Real.pi ^ 2) + weightedPotPosMax V R :=
    add_nonneg (by positivity) (weightedPotPosMax_nonneg hR.le hV)
  have hsq : P₀ ^ 2 / (4 * Real.pi ^ 2) + weightedPotPosMax V R < (n : ℝ) ^ 2 := by
    have hlt := pow_lt_pow_left₀ hcond (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hnn, sq_abs] at hlt
  exact theorem1_part_iii hR hP0 hV hn hsol hP hsq

/-! ### Small-power nonexistence: Theorem 2.1(iv) -/

/-- **Theorem 2.1(iv)** (interior form `(2.47)`): if $n \neq 0$, $P(u) \le 1/2$, and
$\frac{n^2}{r^2} - V(r) + \beta > 0$ for all $r \in (0, R]$, then $u \equiv 0$ on $[0, R]$. -/
theorem theorem1_part_iv_of_Ioc {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hsol : IsVortexSolution R n V 1 β u) (hP : beamPower R u ≤ 1 / 2)
    (hcond : ∀ r ∈ Ioc 0 R, 0 < (n : ℝ) ^ 2 / r ^ 2 - V r + β) :
    ∀ r ∈ Icc 0 R, u r = 0 := by
  have hu_adm := isAdmissible_of_isVortexSolution hR hn hV 1 β hsol
  rcases isAdmissible_iff.mp hu_adm with ⟨_, _, _, hu_fe⟩
  rcases hasFiniteEnergy_iff.mp hu_fe with ⟨hdu_int, hu2_int, hu4_int⟩
  rcases isVortexSolution_iff.mp hsol with ⟨hu_c, _, hu0, huR, _⟩
  have hi_du : IntervalIntegrable (fun r ↦ r * (deriv u r) ^ 2) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hdu_int
  have hi_u2r : IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
      ((hu2_int.const_mul ((n : ℝ) ^ 2)).congr (Eventually.of_forall fun _ ↦ by ring))
  have hi_Vu2 : IntervalIntegrable (fun r ↦ r * V r * (u r) ^ 2) volume 0 R :=
    ((continuousOn_id.mul hV).mul (hu_c.pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_u2 : IntervalIntegrable (fun r ↦ r * (u r) ^ 2) volume 0 R :=
    (continuousOn_id.mul (hu_c.pow 2)).intervalIntegrable_of_Icc hR.le
  have hi_u4 : IntervalIntegrable (fun r ↦ r * (u r) ^ 4) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hu4_int
  let g : ℝ → ℝ := fun r ↦ ((n : ℝ) ^ 2 / r ^ 2 - V r + β) * (r * (u r) ^ 2)
  have hg_eq : ∀ r ∈ Ioc 0 R, g r =
      ((n : ℝ) ^ 2 / r) * (u r) ^ 2 - r * V r * (u r) ^ 2 + β * (r * (u r) ^ 2) := by
    intro r hr; dsimp only [g]; field_simp [hr.1.ne']
  have hi_rhs : IntervalIntegrable (fun r ↦
      ((n : ℝ) ^ 2 / r) * (u r) ^ 2 - r * V r * (u r) ^ 2 + β * (r * (u r) ^ 2)) volume 0 R :=
    (hi_u2r.sub hi_Vu2).add (hi_u2.const_mul β)
  have hi_g : IntervalIntegrable g volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hi_rhs).congr_fun
      (fun r hr ↦ (hg_eq r hr).symm) measurableSet_Ioc
  have hg_int_eq : ∫ r in (0 : ℝ)..R, g r =
      (∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2) -
      (∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2) +
      β * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) := by
    rw [intervalIntegral.integral_of_le hR.le, setIntegral_congr_fun measurableSet_Ioc hg_eq,
      ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_add (hi_u2r.sub hi_Vu2) (hi_u2.const_mul β),
      intervalIntegral.integral_sub hi_u2r hi_Vu2, intervalIntegral.integral_const_mul]
  have hvir := virial_identity_of_isVortexSolution hR hn hV 1 β hsol
  rw [show (fun r ↦ r * V r * (u r) ^ 2 + 1 * r * (u r) ^ 4) =
      fun r ↦ r * V r * (u r) ^ 2 + r * (u r) ^ 4 from funext fun _ ↦ by ring,
    intervalIntegral.integral_add hi_Vu2 hi_u4,
    intervalIntegral.integral_add hi_u2r hi_du] at hvir
  have hgn := integral_mul_pow_four_le_two_beamPower_ofAdmissible hR hu_adm
  have hdu_nn : 0 ≤ ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (sq_nonneg _)
  have hg_le : ∫ r in (0 : ℝ)..R, g r ≤ 0 := by nlinarith
  have hg_zero : ∫ r in Ioc 0 R, g r = 0 := by
    have hnn : 0 ≤ ∫ r in (0 : ℝ)..R, g r := intervalIntegral.integral_nonneg hR.le fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr0
      · simp [g]
      · exact mul_nonneg (hcond r ⟨hr0, hr.2⟩).le (mul_nonneg hr.1 (sq_nonneg _))
    rw [← intervalIntegral.integral_of_le hR.le]
    exact le_antisymm hg_le hnn
  have hg_ae : ∀ᵐ r ∂volume.restrict (Ioc 0 R), g r = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦
        mul_nonneg (hcond r hr).le (mul_nonneg hr.1.le (sq_nonneg _)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp hi_g)).mp hg_zero
  have hu_Ioo : ∀ r ∈ Ioo 0 R, u r = 0 := by
    intro r hr
    by_contra hne
    have hpos : ∀ᶠ x in 𝓝 r, g x ≠ 0 := by
      have hu_contAt : ContinuousAt u r :=
        (hu_c.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hr)
      filter_upwards [hu_contAt.eventually_ne hne, isOpen_Ioo.mem_nhds hr] with x hxu hxI
      have h1 : 0 < (n : ℝ) ^ 2 / x ^ 2 - V x + β := hcond x (Ioo_subset_Ioc_self hxI)
      have h2 : 0 < x * (u x) ^ 2 := mul_pos hxI.1 (sq_pos_of_ne_zero hxu)
      exact (mul_pos h1 h2).ne'
    obtain ⟨U, hUsub, hUopen, hrU⟩ := _root_.mem_nhds_iff.mp
      (Filter.inter_mem hpos (isOpen_Ioo.mem_nhds hr))
    have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨r, hrU⟩
    have hnull : volume {x ∈ Ioc 0 R | g x ≠ 0} = 0 := by
      have h1 := ae_iff.mp hg_ae
      rwa [Measure.restrict_apply' measurableSet_Ioc, inter_comm] at h1
    refine hUpos.ne' (measure_mono_null (fun x hx ↦ ?_) hnull)
    exact ⟨Ioo_subset_Ioc_self (hUsub hx).2, (hUsub hx).1⟩
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · exact hu0
  · rcases eq_or_lt_of_le hr.2 with rfl | hrR
    · exact huR
    · exact hu_Ioo r ⟨hr0, hrR⟩

/-- **Theorem 2.1(iv)**: if $P(u) \le 1/2$ and $r^2 (V^+(r) - \beta) < n^2$ for all
$r \in [0, R]$, then the focusing BVP solution vanishes identically on $[0, R]$. -/
theorem theorem1_part_iv {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R))
    (hsol : IsVortexSolution R n V 1 β u) (hP : beamPower R u ≤ 1 / 2)
    (hcond : ∀ r ∈ Icc 0 R, r ^ 2 * (potPos V r - β) < (n : ℝ) ^ 2) :
    ∀ r ∈ Icc 0 R, u r = 0 := by
  have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have h0 := hcond 0 (left_mem_Icc.mpr hR.le)
    simpa using h0
  have hn : n ≠ 0 := by
    intro hzero; subst hzero; simp at hn_sq
  refine theorem1_part_iv_of_Ioc hR hn hV hsol hP fun r hr ↦ ?_
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr.1
  have h1 : r ^ 2 * (V r - β) < (n : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (le_potPos V r) β) hr2.le).trans_lt
      (hcond r (Ioc_subset_Icc_self hr))
  have h2 : V r - β < (n : ℝ) ^ 2 / r ^ 2 := (lt_div_iff₀' hr2).mpr h1
  linarith

/-! ### Non-positive potential corollaries (Section 4, `(4.9)`--`(4.10)`) -/

/-- Non-positive potential corollary `(4.9)`: if $V \le 0$ on $[0, R]$, $P(u) = P_0 > 0$, and
$|n| > P_0 / (2\pi)$, then $\beta < 0$. -/
theorem beta_neg_of_pot_nonpos {R P₀ β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hV : ContinuousOn V (Icc 0 R))
    (hnonpos : ∀ r ∈ Icc 0 R, V r ≤ 0)
    (hsol : IsVortexSolution R n V 1 β u) (hP : beamPower R u = P₀)
    (hcond : P₀ / (2 * Real.pi) < |(n : ℝ)|) :
    β < 0 := by
  have hn : n ≠ 0 := Int.cast_ne_zero.mp <| abs_pos.mp <| lt_trans (by positivity) hcond
  have hw_zero : weightedPotPosMax V R = 0 := weightedPotPosMax_eq_zero_of_nonpos hR.le hV hnonpos
  have hsqrt : Real.sqrt (P₀ ^ 2 / (4 * Real.pi ^ 2) + weightedPotPosMax V R) =
      P₀ / (2 * Real.pi) := by
    rw [hw_zero, add_zero, show P₀ ^ 2 / (4 * Real.pi ^ 2) = (P₀ / (2 * Real.pi)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  exact theorem1_part_iii_sqrt hR hP0 hV hn hsol hP (hsqrt ▸ hcond)

/-- Non-positive potential corollary `(4.10)`: if $V \le 0$ on $[0, R]$, $P(u) \le 1/2$, and
$-r^2 \beta < n^2$ for all $r \in [0, R]$, then $u \equiv 0$ on $[0, R]$. -/
theorem eq_zero_of_pot_nonpos_small_beamPower {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hV : ContinuousOn V (Icc 0 R))
    (hnonpos : ∀ r ∈ Icc 0 R, V r ≤ 0)
    (hsol : IsVortexSolution R n V 1 β u) (hP : beamPower R u ≤ 1 / 2)
    (hcond : ∀ r ∈ Icc 0 R, -(r ^ 2 * β) < (n : ℝ) ^ 2) :
    ∀ r ∈ Icc 0 R, u r = 0 := by
  refine theorem1_part_iv hR hV hsol hP fun r hr ↦ ?_
  rw [potPos_eq_zero_of_nonpos (hnonpos r hr), zero_sub, mul_neg]
  exact hcond r hr

/-- Non-positive potential corollary (Section 4, following `(4.10)`): if $V \le 0$ on $[0, R]$,
$n \neq 0$, $P(u) \le 1/2$, and $\beta \ge 0$, then $u \equiv 0$ on $[0, R]$. -/
theorem eq_zero_of_pot_nonpos_small_beamPower_beta_nonneg {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hnonpos : ∀ r ∈ Icc 0 R, V r ≤ 0)
    (hsol : IsVortexSolution R n V 1 β u) (hP : beamPower R u ≤ 1 / 2) (hβ : 0 ≤ β) :
    ∀ r ∈ Icc 0 R, u r = 0 := by
  refine eq_zero_of_pot_nonpos_small_beamPower hR hV hnonpos hsol hP fun r _ ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hnonpos_term : -(r ^ 2 * β) ≤ 0 := neg_nonpos.mpr (mul_nonneg (sq_nonneg r) hβ)
  exact hnonpos_term.trans_lt hn_pos

end Papers.arxiv_1209_1449

end
