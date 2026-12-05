module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisong Yang, Ruifeng Zhang, "Existence of
   Optical Vortices", arXiv:1209.1449 (v1), https://arxiv.org/abs/1209.1449. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.WeakStarCompactness
public import Papers.arxiv_1209_1449.BesselPoincare
public import Papers.arxiv_1209_1449.Regularity
public import Papers.arxiv_1209_1449.TentProfile

import Mathlib.Topology.Instances.Int
import Papers.arxiv_1209_1449.Inequalities

/-!
# The Defocusing Optical Vortex Problem (`s = -1`)

Existence of positive constrained minimizers and classical solutions, virial identity `(4.3)`,
vanishing for large propagation constants $\beta \ge V_0^+$, sharp Bessel--Poincaré upper bound
`(4.6)` on $\beta$ and divergence $\beta \to -\infty$ as $|n| \to \infty$, sign $\beta < 0$ for
non-positive potentials, and the Bessel optical lattice example in the defocusing case `s = -1`.

## Main declarations

- `actionFunctional_coercive_defocusing`: unconditional coercivity of
  `actionFunctional R n V (-1)` on `VortexSpace R`.
- `exists_constrainedMinimizer_defocusing`, `exists_vortexSolution_defocusing`: existence of a
  nonnegative constrained minimizer and positive classical solution pair `(u, β)`.
- `virial_defocusing`: defocusing virial identity `(4.3)`.
- `eq_zero_of_defocusing_ge_potPosMax`: triviality `u = 0` on `[0, R]` when `potPosMax V R ≤ β`.
- `defocusing_beta_lt_bessel_bound`, `defocusing_beta_tendsto_atBot`: sharp Bessel upper bound
  `(4.6)` on `β` and asymptotic decay as `|n| → ∞`.
- `defocusing_beta_neg_of_pot_nonpos`: negativity `β < 0` for non-positive potentials (Section 4).
- `defocusing_bessel_lattice_example`: continuity and `potNeg = 0` for `p * (J₁ (b * r)) ^ 2`.

## Source correspondence

Formalizes Section 4 (`s = -1`, equations `(4.1)`--`(4.6)` and the Bessel-lattice and
non-positive potential corollaries) of `arXiv:1209.1449v1` (`main.tex`), proved under standard
Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Interval

namespace Papers.arxiv_1209_1449

/-! ### Coercivity and existence of positive constrained minimizers (`s = -1`) -/

/-- Unconditional $H$-norm coercivity of the defocusing action functional (`s = -1`) on
`VortexSpace R` for $n \neq 0$ and continuous $V$ on $[0, R]$. -/
theorem actionFunctional_coercive_defocusing {R : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) (u : VortexSpace R) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / (4 * Real.pi)) * beamPower R u * potAbsMax V R ≤
      actionFunctional R n V (-1) u := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [sq_abs (n : ℝ)]
  have hi1 : IntervalIntegrable (fun r ↦ r * (deriv u r) ^ 2) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr (u.integrableOn_mul_deriv_sq hR)
  have hi2_base : IntervalIntegrable (fun r ↦ (u r) ^ 2 / r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr u.integrableOn_sq_div
  have hi2 : IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2) volume 0 R :=
    (show (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2) = fun r ↦ (n : ℝ) ^ 2 * ((u r) ^ 2 / r) from
      funext fun _ ↦ by ring) ▸ hi2_base.const_mul ((n : ℝ) ^ 2)
  have hi3 : IntervalIntegrable (fun r ↦ r * V r * (u r) ^ 2) volume 0 R :=
    ((continuousOn_id.mul hV).mul ((u.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le
  have hi4 : IntervalIntegrable (fun r ↦ (-1 : ℝ) * (r / 2) * (u r) ^ 4) volume 0 R :=
    ((continuousOn_const.mul (continuousOn_id.div_const 2)).mul
      ((u.continuousOn_Icc hR).pow 4)).intervalIntegrable_of_Icc hR.le
  have h2_eq : ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2 =
      (n : ℝ) ^ 2 * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hsplit : actionFunctional R n V (-1) u = (1 / 2 : ℝ) *
      ((∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (n : ℝ) ^ 2 * (∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) -
        (∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2) -
        ∫ r in (0 : ℝ)..R, (-1 : ℝ) * (r / 2) * (u r) ^ 4) := by
    rw [actionFunctional_def]; congr 1
    rw [intervalIntegral.integral_sub ((hi1.add hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, h2_eq]
  have hI2_nn : 0 ≤ ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ div_nonneg (sq_nonneg _) hr.1
  have hI2_le : ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r ≤
      (n : ℝ) ^ 2 * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := le_mul_of_one_le_left hI2_nn hn_ge
  have hpot : ∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2 ≤
      potAbsMax V R * (beamPower R u / (2 * Real.pi)) := by
    have hsq : IntervalIntegrable (fun r ↦ r * (u r) ^ 2) volume 0 R :=
      (continuousOn_id.mul ((u.continuousOn_Icc hR).pow 2)).intervalIntegrable_of_Icc hR.le
    have hm := intervalIntegral.integral_mono_on hR.le hi3 (hsq.const_mul (potAbsMax V R))
      fun r hr ↦ by
        rw [show r * V r * (u r) ^ 2 = V r * (r * (u r) ^ 2) from by ring]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_le_potAbsMax hV hr))
          (mul_nonneg hr.1 (sq_nonneg _))
    have hP_eq : ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 = beamPower R u / (2 * Real.pi) := by
      rw [beamPower_def]; field_simp [Real.pi_ne_zero]
    rwa [intervalIntegral.integral_const_mul, hP_eq] at hm
  have hI4_nn : 0 ≤ -∫ r in (0 : ℝ)..R, (-1 : ℝ) * (r / 2) * (u r) ^ 4 := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hR.le fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.1
      have h4 : 0 ≤ (u r) ^ 4 := by positivity
      linarith [mul_nonneg (div_nonneg hr0 (by norm_num : (0 : ℝ) ≤ 2)) h4]
  have hnorm : ‖u‖ ^ 2 =
      (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) + ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r :=
    u.norm_sq_eq_add_integrals hR
  have hcoeff : (1 / (4 * Real.pi)) * beamPower R u * potAbsMax V R =
      (1 / 2 : ℝ) * (potAbsMax V R * (beamPower R u / (2 * Real.pi))) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hsplit, hnorm, hcoeff]
  linarith

private lemma exists_vortexSolution_defocusing_aux {R P₀ : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) :
    ∃ u : ℝ → ℝ, ∃ β : ℝ, IsConstrainedMinimizer R n V (-1) P₀ u ∧
      IsVortexSolution R n V (-1) β u ∧ (∀ r ∈ Icc 0 R, 0 ≤ u r) ∧
      (∀ r ∈ Ioo 0 R, 0 < u r) := by
  let S : Set (VortexSpace R) := {v | beamPower R v = P₀}
  let J : VortexSpace R → ℝ := fun v ↦ actionFunctional R n V (-1) v
  obtain ⟨b, _, hadm_b, hP_b, _⟩ := exists_tentProfile_beamPower_eq hR hP0
  let v₀ : VortexSpace R := VortexSpace.ofAdmissible hR hadm_b
  have hv₀ : v₀ ∈ S := (VortexSpace.beamPower_ofAdmissible hR hadm_b).trans hP_b
  have hSne : (J '' S).Nonempty := ⟨J v₀, v₀, hv₀, rfl⟩
  let L : ℝ := -(1 / (4 * Real.pi)) * P₀ * potAbsMax V R
  have hbdd : BddBelow (J '' S) := by
    refine ⟨L, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hvP : beamPower R v = P₀ := hv
    have hc := actionFunctional_coercive_defocusing hR hn hV v
    rw [hvP] at hc
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by positivity
    dsimp only [J, L]; linarith
  let m₀ : ℝ := sInf (J '' S)
  have hex_seq : ∀ k : ℕ, ∃ v ∈ S, J v < m₀ + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hSne
      (lt_add_of_pos_right m₀ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨v, hv, hy⟩
  choose w hwS hwJ using hex_seq
  let B : ℝ := max 0 (2 * (m₀ + 1 + (1 / (4 * Real.pi)) * P₀ * potAbsMax V R))
  let C : ℝ := Real.sqrt B
  have hC : ∀ k : ℕ, ‖w k‖ ≤ C := fun k ↦ by
    have hk_le : J (w k) ≤ m₀ + 1 := by
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      exact (hwJ k).le.trans (by linarith)
    have hc := actionFunctional_coercive_defocusing hR hn hV (w k)
    have hwP : beamPower R (w k) = P₀ := hwS k
    rw [hwP] at hc
    have hsq : ‖w k‖ ^ 2 ≤ B := le_max_of_le_right (by dsimp only [J] at hk_le; linarith)
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg B) ?_
    dsimp only [C]; rwa [Real.sq_sqrt (le_max_left 0 _)]
  obtain ⟨u₀, _, φ, hφ, hlim⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hC
  have hu₀_P : beamPower R u₀ = P₀ := by
    have ht := tendsto_beamPower_of_tendsto_toWeakSpace hR hlim
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun k ↦ (hwS (φ k)).symm)
  have hm₀_le : m₀ ≤ J u₀ := csInf_le hbdd ⟨u₀, hu₀_P, rfl⟩
  have hJ_lsc : J u₀ ≤ liminf (fun k ↦ J (w (φ k))) atTop :=
    actionFunctional_le_liminf_of_tendsto_toWeakSpace hR n hV (-1) hlim
  have hlim_ub : Tendsto (fun k : ℕ ↦ m₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 m₀) := by
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add hdiv
  have hliminf_le : liminf (fun k ↦ J (w (φ k))) atTop ≤ m₀ := by
    have hbd_f : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ J (w (φ k))) :=
      ⟨m₀, eventually_map.mpr (Eventually.of_forall fun k ↦ csInf_le hbdd ⟨w (φ k), hwS _, rfl⟩)⟩
    have hle_k : ∀ k : ℕ, J (w (φ k)) ≤ m₀ + 1 / ((k : ℝ) + 1) := fun k ↦ by
      have hle_idx : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (hφ.id_le k)
      have hdiv : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle_idx
      exact (hwJ (φ k)).le.trans (by linarith)
    exact (liminf_le_liminf (Eventually.of_forall hle_k) hbd_f
      hlim_ub.isCoboundedUnder_ge).trans_eq hlim_ub.liminf_eq
  let u₁ : VortexSpace R := u₀.abs hR
  have hP₁ : beamPower R u₁ = P₀ := (VortexSpace.beamPower_abs_vortex hR u₀).trans hu₀_P
  have hJ₁ : J u₁ ≤ m₀ :=
    (VortexSpace.actionFunctional_abs_le hR n V (-1) u₀).trans (hJ_lsc.trans hliminf_le)
  have hmin₁ : ∀ v : VortexSpace R, beamPower R v = P₀ → J u₁ ≤ J v := fun v hv ↦
    hJ₁.trans (csInf_le hbdd ⟨v, hv, rfl⟩)
  obtain ⟨β, hsol⟩ := isVortexSolution_of_constrained_minimizer hR hP0 n hV (-1) hP₁ hmin₁
  have hadm₁ : IsAdmissible R u₁ := isAdmissible_of_isVortexSolution hR hn hV (-1) β hsol
  have hcmin₁ : IsConstrainedMinimizer R n V (-1) P₀ u₁ := by
    refine isConstrainedMinimizer_iff.mpr ⟨hadm₁, hP₁, fun v hv_adm hv_P ↦ ?_⟩
    let vH : VortexSpace R := VortexSpace.ofAdmissible hR hv_adm
    have hvH_P : beamPower R vH = P₀ := (VortexSpace.beamPower_ofAdmissible hR hv_adm).trans hv_P
    have hle := hmin₁ vH hvH_P
    dsimp only [J] at hle
    rwa [VortexSpace.actionFunctional_ofAdmissible hR n V (-1) hv_adm] at hle
  have hnn₁ : ∀ r ∈ Icc 0 R, 0 ≤ u₁ r := fun r _ ↦ u₀.abs_nonneg hR r
  have hpos₁ : ∀ r ∈ Ioo 0 R, 0 < u₁ r := pos_on_Ioo_of_isVortexSolution_nonneg hR hV (-1) β hsol
    (fun r _ ↦ u₀.abs_nonneg hR r) (hP₁.symm ▸ hP0)
  exact ⟨u₁, β, hcmin₁, hsol, hnn₁, hpos₁⟩

/-- Existence of a nonnegative constrained minimizer for the defocusing problem (`s = -1`) for
any $R > 0$, $P_0 > 0$, $n \neq 0$, and continuous $V$ on $[0, R]$. -/
theorem exists_constrainedMinimizer_defocusing {R P₀ : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) :
    ∃ u : ℝ → ℝ, IsConstrainedMinimizer R n V (-1) P₀ u ∧ ∀ r ∈ Icc 0 R, 0 ≤ u r := by
  obtain ⟨u, _, hcmin, _, hnn, _⟩ := exists_vortexSolution_defocusing_aux hR hP0 hn hV
  exact ⟨u, hcmin, hnn⟩

/-- Existence of a positive classical vortex solution pair `(u, β)` via constrained minimization
in the defocusing case (`s = -1`). -/
theorem exists_vortexSolution_defocusing {R P₀ : ℝ} {n : ℤ} {V : ℝ → ℝ}
    (hR : 0 < R) (hP0 : 0 < P₀) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R)) :
    ∃ u : ℝ → ℝ, ∃ β : ℝ, IsConstrainedMinimizer R n V (-1) P₀ u ∧
      IsVortexSolution R n V (-1) β u ∧ ∀ r ∈ Ioo 0 R, 0 < u r := by
  obtain ⟨u, β, hcmin, hsol, _, hpos⟩ := exists_vortexSolution_defocusing_aux hR hP0 hn hV
  exact ⟨u, β, hcmin, hsol, hpos⟩

/-! ### Defocusing virial identity `(4.3)`, vanishing, and sharp Bessel bounds -/

private lemma defocusing_integrables {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hsol : IsVortexSolution R n V (-1) β u) :
    IntervalIntegrable (fun r ↦ r * (deriv u r) ^ 2) volume 0 R ∧
      IntervalIntegrable (fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2) volume 0 R ∧
      IntervalIntegrable (fun r ↦ r * potNeg V r * (u r) ^ 2) volume 0 R ∧
      IntervalIntegrable (fun r ↦ r * (u r) ^ 4) volume 0 R := by
  have hadm := isAdmissible_of_isVortexSolution hR hn hV (-1) β hsol
  obtain ⟨hfe1, hfe2, _⟩ := hasFiniteEnergy_iff.mp (isAdmissible_iff.mp hadm).2.2.2
  have hu_c : ContinuousOn u (Icc 0 R) := (isVortexSolution_iff.mp hsol).1
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr hfe1,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mpr
      ((hfe2.const_mul ((n : ℝ) ^ 2)).congr (Eventually.of_forall fun _ ↦ by ring)),
    ((continuousOn_id.mul (continuousOn_potNeg hV)).mul (hu_c.pow 2)).intervalIntegrable_of_Icc
      hR.le,
    (continuousOn_id.mul (hu_c.pow 4)).intervalIntegrable_of_Icc hR.le⟩

/-- Defocusing virial identity `(4.3)`:
$\int_0^R (\beta - V^+) r u^2\,dr =
  -\int_0^R (r u_r^2 + \frac{n^2}{r} u^2 + r V^- u^2 + r u^4)\,dr$. -/
theorem virial_defocusing {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hsol : IsVortexSolution R n V (-1) β u) :
    ∫ r in (0 : ℝ)..R, (β - potPos V r) * r * (u r) ^ 2 =
      -∫ r in (0 : ℝ)..R,
        (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2 +
          r * potNeg V r * (u r) ^ 2 + r * (u r) ^ 4) := by
  obtain ⟨h1, h2, hm, h4⟩ := defocusing_integrables hR hn hV hsol
  have hu_c : ContinuousOn u (Icc 0 R) := (isVortexSolution_iff.mp hsol).1
  have hsq : IntervalIntegrable (fun r ↦ r * (u r) ^ 2) volume 0 R :=
    (continuousOn_id.mul (hu_c.pow 2)).intervalIntegrable_of_Icc hR.le
  have hp : IntervalIntegrable (fun r ↦ r * potPos V r * (u r) ^ 2) volume 0 R :=
    ((continuousOn_id.mul (continuousOn_potPos hV)).mul (hu_c.pow 2)).intervalIntegrable_of_Icc
      hR.le
  have hV_int : IntervalIntegrable (fun r ↦ r * V r * (u r) ^ 2) volume 0 R :=
    ((continuousOn_id.mul hV).mul (hu_c.pow 2)).intervalIntegrable_of_Icc hR.le
  have hvir := virial_identity_of_isVortexSolution hR hn hV (-1) β hsol
  have hV_eq : ∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, r * potPos V r * (u r) ^ 2) -
        ∫ r in (0 : ℝ)..R, r * potNeg V r * (u r) ^ 2 := by
    rw [← intervalIntegral.integral_sub hp hm]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [← potPos_sub_potNeg V r]; ring
  have hvir_l : (∫ r in (0 : ℝ)..R, (r * V r * (u r) ^ 2 + (-1 : ℝ) * r * (u r) ^ 4)) =
      (∫ r in (0 : ℝ)..R, r * V r * (u r) ^ 2) - ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
    rw [← intervalIntegral.integral_sub hV_int h4]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hvir_r : ∫ r in (0 : ℝ)..R, (((n : ℝ) ^ 2 / r) * (u r) ^ 2 + r * (deriv u r) ^ 2) =
      (∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2) +
        ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 := intervalIntegral.integral_add h2 h1
  have hlhs : ∫ r in (0 : ℝ)..R, (β - potPos V r) * r * (u r) ^ 2 =
      β * (∫ r in (0 : ℝ)..R, r * (u r) ^ 2) - ∫ r in (0 : ℝ)..R, r * potPos V r * (u r) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hsq.const_mul β) hp]
    refine intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hrhs : ∫ r in (0 : ℝ)..R,
        (r * (deriv u r) ^ 2 + ((n : ℝ) ^ 2 / r) * (u r) ^ 2 +
          r * potNeg V r * (u r) ^ 2 + r * (u r) ^ 4) =
      (∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2) +
        (∫ r in (0 : ℝ)..R, r * potNeg V r * (u r) ^ 2) +
        ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 := by
    rw [intervalIntegral.integral_add ((h1.add h2).add hm) h4,
      intervalIntegral.integral_add (h1.add h2) hm, intervalIntegral.integral_add h1 h2]
  linarith

private lemma virial_defocusing_split {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hsol : IsVortexSolution R n V (-1) β u) :
    ∫ r in (0 : ℝ)..R, (β - potPos V r) * r * (u r) ^ 2 =
      -((∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2) +
        (∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2) +
        (∫ r in (0 : ℝ)..R, r * potNeg V r * (u r) ^ 2) +
        ∫ r in (0 : ℝ)..R, r * (u r) ^ 4) := by
  obtain ⟨h1, h2, hm, h4⟩ := defocusing_integrables hR hn hV hsol
  have hvir := virial_defocusing hR hn hV hsol
  rw [intervalIntegral.integral_add ((h1.add h2).add hm) h4,
    intervalIntegral.integral_add (h1.add h2) hm, intervalIntegral.integral_add h1 h2] at hvir
  exact hvir

/-- Nonexistence of nontrivial defocusing solutions when `potPosMax V R ≤ β`: every solution
vanishes identically on `[0, R]`. -/
theorem eq_zero_of_defocusing_ge_potPosMax {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hsol : IsVortexSolution R n V (-1) β u) (hβ : potPosMax V R ≤ β) :
    ∀ r ∈ Icc 0 R, u r = 0 := by
  rcases isVortexSolution_iff.mp hsol with ⟨hu_c, _, hu0, huR, _⟩
  obtain ⟨_, _, _, h4⟩ := defocusing_integrables hR hn hV hsol
  have hI1_nn : 0 ≤ ∫ r in (0 : ℝ)..R, r * (deriv u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (sq_nonneg _)
  have hI2_nn : 0 ≤ ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦
      mul_nonneg (div_nonneg (sq_nonneg _) hr.1) (sq_nonneg _)
  have hIm_nn : 0 ≤ ∫ r in (0 : ℝ)..R, r * potNeg V r * (u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun r hr ↦
      mul_nonneg (mul_nonneg hr.1 (potNeg_nonneg V r)) (sq_nonneg _)
  have hI4_nn : 0 ≤ ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 :=
    intervalIntegral.integral_nonneg hR.le fun _ hr ↦ mul_nonneg hr.1 (by positivity)
  have hlhs_nn : 0 ≤ ∫ r in (0 : ℝ)..R, (β - potPos V r) * r * (u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun r hr ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ((potPos_le_potPosMax hV hr).trans hβ)) hr.1)
        (sq_nonneg _)
  have hvir := virial_defocusing_split hR hn hV hsol
  have hI4_eq : ∫ r in (0 : ℝ)..R, r * (u r) ^ 4 = 0 := by linarith
  have hae : (fun r ↦ r * (u r) ^ 4) =ᵐ[volume.restrict (Ioc 0 R)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hR.le
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr ↦ mul_nonneg hr.1.le (by positivity))
      h4).mp hI4_eq
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · exact hu0
  · rcases eq_or_lt_of_le hr.2 with rfl | hrR
    · exact huR
    · by_contra hur
      have hpos : 0 < r * (u r) ^ 4 := by
        rw [show (u r) ^ 4 = ((u r) ^ 2) ^ 2 by ring]
        exact mul_pos hr0 (pow_pos (sq_pos_iff.mpr hur) 2)
      have hcont_f : ContinuousAt (fun t ↦ t * (u t) ^ 4) r :=
        ((continuousOn_id.mul (hu_c.pow 4)).continuousAt (Icc_mem_nhds hr0 hrR))
      obtain ⟨U, hUsub, hUopen, hrU⟩ := _root_.mem_nhds_iff.mp
        (Filter.inter_mem (hcont_f.eventually (Ioi_mem_nhds hpos))
          (isOpen_Ioo.mem_nhds ⟨hr0, hrR⟩))
      have hU_pos : 0 < volume U := hUopen.measure_pos volume ⟨r, hrU⟩
      have hnull : volume (U ∩ Ioc 0 R) = 0 := by
        have hsub : U ∩ Ioc 0 R ⊆ {t ∈ Ioc 0 R | t * (u t) ^ 4 ≠ 0} := fun t ht ↦
          ⟨ht.2, ((hUsub ht.1).1).ne'⟩
        have hae0 : volume.restrict (Ioc 0 R) {t | t * (u t) ^ 4 ≠ 0} = 0 := ae_iff.mp hae
        rw [Measure.restrict_apply' measurableSet_Ioc, inter_comm] at hae0
        exact measure_mono_null hsub hae0
      have hU_eq : U ∩ Ioc 0 R = U :=
        inter_eq_left.mpr fun _ ht ↦ Ioo_subset_Ioc_self (hUsub ht).2
      rw [hU_eq] at hnull
      exact hU_pos.ne' hnull

/-- Sharp Bessel--Poincaré upper bound `(4.6)` on the propagation constant $\beta$ for any
nontrivial defocusing vortex solution: $\beta < -((r_0^2 + n^2)/R^2 - V_0^+)$. -/
theorem defocusing_beta_lt_bessel_bound {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hsol : IsVortexSolution R n V (-1) β u) (hP : 0 < beamPower R u) :
    β < -(((Real.besselJZero 1) ^ 2 + (n : ℝ) ^ 2) / R ^ 2 - potPosMax V R) := by
  have hadm := isAdmissible_of_isVortexSolution hR hn hV (-1) β hsol
  have hu_c : ContinuousOn u (Icc 0 R) := (isVortexSolution_iff.mp hsol).1
  let I₂ : ℝ := ∫ r in (0 : ℝ)..R, r * (u r) ^ 2
  let I₄ : ℝ := ∫ r in (0 : ℝ)..R, r * (u r) ^ 4
  have hI₂_pos : 0 < I₂ := by
    have hP_eq : beamPower R u = 2 * Real.pi * I₂ := beamPower_def R u
    nlinarith [Real.pi_pos]
  have hI₄_pos : 0 < I₄ := by
    have hcs := sq_integral_mul_sq_le_half_sq_mul_integral_mul_pow_four_ofAdmissible hR hadm
    exact pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hI₂_pos) hcs) (by positivity)
  have hsq : IntervalIntegrable (fun r ↦ r * (u r) ^ 2) volume 0 R :=
    (continuousOn_id.mul (hu_c.pow 2)).intervalIntegrable_of_Icc hR.le
  have hlhs_lb : (β - potPosMax V R) * I₂ ≤
      ∫ r in (0 : ℝ)..R, (β - potPos V r) * r * (u r) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hR.le (hsq.const_mul _)
      ((((continuousOn_const.sub (continuousOn_potPos hV)).mul continuousOn_id).mul
        (hu_c.pow 2)).intervalIntegrable_of_Icc hR.le) fun r hr ↦ ?_
    rw [show (β - potPos V r) * r * (u r) ^ 2 = (β - potPos V r) * (r * (u r) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (potPos_le_potPosMax hV hr) β)
      (mul_nonneg hr.1 (sq_nonneg _))
  have hbp := besselPoincare_weighted_ofAdmissible hR hadm
  have hr22 : ((n : ℝ) ^ 2 / R ^ 2) * I₂ ≤ ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (integral_mul_sq_le_sq_mul_integral_sq_div_ofAdmissible hR hadm)
      (div_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg R))
    have hrew1 : ((n : ℝ) ^ 2 / R ^ 2) * (R ^ 2 * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r) =
        (n : ℝ) ^ 2 * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := by field_simp [hR.ne']
    have hrew2 : ∫ r in (0 : ℝ)..R, ((n : ℝ) ^ 2 / r) * (u r) ^ 2 =
        (n : ℝ) ^ 2 * ∫ r in (0 : ℝ)..R, (u r) ^ 2 / r := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    dsimp only [I₂]
    linarith
  have hIm_nn : 0 ≤ ∫ r in (0 : ℝ)..R, r * potNeg V r * (u r) ^ 2 :=
    intervalIntegral.integral_nonneg hR.le fun r hr ↦
      mul_nonneg (mul_nonneg hr.1 (potNeg_nonneg V r)) (sq_nonneg _)
  have hvir := virial_defocusing_split hR hn hV hsol
  have hmul_lt : (β - potPosMax V R) * I₂ <
      -(((Real.besselJZero 1) ^ 2 + (n : ℝ) ^ 2) / R ^ 2) * I₂ := by
    have hsum_eq : (Real.besselJZero 1 / R) ^ 2 * I₂ + ((n : ℝ) ^ 2 / R ^ 2) * I₂ =
        (((Real.besselJZero 1) ^ 2 + (n : ℝ) ^ 2) / R ^ 2) * I₂ := by ring
    dsimp only [I₂, I₄] at hlhs_lb hbp hr22 hI₄_pos hsum_eq ⊢
    linarith
  have hsub_lt : β - potPosMax V R < -(((Real.besselJZero 1) ^ 2 + (n : ℝ) ^ 2) / R ^ 2) :=
    lt_of_mul_lt_mul_right hmul_lt hI₂_pos.le
  linarith

/-- Divergence of the defocusing Bessel--Poincaré upper bound (Section 4, following `(4.6)`) to
$-\infty$ as $|n| \to \infty$ (along `Filter.cocompact ℤ`). -/
theorem defocusing_beta_tendsto_atBot {R : ℝ} (hR : 0 < R) (V : ℝ → ℝ) :
    Tendsto (fun n : ℤ ↦ -(((Real.besselJZero 1) ^ 2 + (n : ℝ) ^ 2) / R ^ 2 - potPosMax V R))
      (Filter.cocompact ℤ) atBot := by
  rw [tendsto_atBot, cocompact_eq_cofinite]
  intro B
  rw [Filter.eventually_cofinite]
  obtain ⟨K, hK⟩ := exists_nat_gt (max ((potPosMax V R - B) * R ^ 2) 1)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := (le_max_right _ _).trans hK.le
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  refine (Set.finite_Icc (-(K : ℤ)) K).subset fun n hn ↦ ?_
  simp only [mem_ofPred_eq, not_le] at hn
  have hlt1 : ((Real.besselJZero 1) ^ 2 + (n : ℝ) ^ 2) / R ^ 2 < potPosMax V R - B := by linarith
  have hlt2 : (Real.besselJZero 1) ^ 2 + (n : ℝ) ^ 2 < (potPosMax V R - B) * R ^ 2 :=
    (div_lt_iff₀ hR2).mp hlt1
  have hlt3 : (n : ℝ) ^ 2 < (K : ℝ) ^ 2 := by
    have hnn : 0 ≤ (Real.besselJZero 1) ^ 2 := sq_nonneg _
    have hK_lt : (potPosMax V R - B) * R ^ 2 < (K : ℝ) := (le_max_left _ _).trans_lt hK
    nlinarith
  have habs : |(n : ℝ)| < (K : ℝ) :=
    (sq_lt_sq.mp hlt3).trans_eq (abs_of_nonneg (Nat.cast_nonneg K))
  rw [abs_lt] at habs
  exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; exact habs.1.le),
    Int.cast_le (R := ℝ).mp habs.2.le⟩

/-- Negativity $\beta < 0$ for any nontrivial defocusing vortex solution under a non-positive
potential (Section 4). -/
theorem defocusing_beta_neg_of_pot_nonpos {R β : ℝ} {n : ℤ} {V u : ℝ → ℝ}
    (hR : 0 < R) (hn : n ≠ 0) (hV : ContinuousOn V (Icc 0 R))
    (hnonpos : ∀ r ∈ Icc 0 R, V r ≤ 0) (hsol : IsVortexSolution R n V (-1) β u)
    (hP : 0 < beamPower R u) : β < 0 := by
  by_contra! hβ0
  have hzero := eq_zero_of_defocusing_ge_potPosMax hR hn hV hsol
    ((potPosMax_eq_zero_of_nonpos hR.le hV hnonpos).symm ▸ hβ0)
  have hP0 : beamPower R u = 0 := by
    rw [beamPower_def, intervalIntegral.integral_of_le hR.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [hzero r (Ioo_subset_Icc_self hr)],
      mul_zero]
  linarith

/-- Bessel optical lattice potential example (Section 4): for $p \ge 0$ and $b \in \mathbb{R}$,
$V(r) = p J_1(br)^2$ is continuous on $\mathbb{R}$ and satisfies $V^- \equiv 0$. -/
theorem defocusing_bessel_lattice_example {p : ℝ} (hp : 0 ≤ p) (b : ℝ) :
    Continuous (fun r ↦ p * (Real.besselJ 1 (b * r)) ^ 2) ∧
      ∀ r : ℝ, potNeg (fun r ↦ p * (Real.besselJ 1 (b * r)) ^ 2) r = 0 := by
  have hcont1 : Continuous (Real.besselJ 1) := by
    simpa using Real.continuous_besselJ_natCast 1
  exact ⟨continuous_const.mul ((hcont1.comp (continuous_const.mul continuous_id)).pow 2),
    fun r ↦ potNeg_eq_zero_of_nonneg (mul_nonneg hp (sq_nonneg _))⟩

end Papers.arxiv_1209_1449

end
