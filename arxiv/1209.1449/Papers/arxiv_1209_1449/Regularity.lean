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

public import Papers.arxiv_1209_1449.VariationalDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Qualitative Estimates, Virial Identity, and Positivity for Vortex Solutions

Boundary decay `(2.21)`, classical-to-admissible regularity (`isAdmissible_of_isVortexSolution`),
the Pohozaev/virial identity `(2.25)`, and strict interior positivity via ODE uniqueness.

## Main declarations

- `not_exists_lower_bound_mul_deriv`, `liminf_mul_deriv_eq_zero`: boundary decay `(2.21)`.
- `isAdmissible_of_isVortexSolution`: any $C^2((0,R)) \cap C([0,R])$ vortex solution with $n \ne 0$
  and continuous $V$ on $[0, R]$ belongs to `IsAdmissible R`.
- `virial_identity_of_isVortexSolution`: the Pohozaev/virial identity `(2.25)`.
- `pos_on_Ioo_of_isVortexSolution_nonneg`: strict positivity $u(r) > 0$ on $(0, R)$ when
  $u \ge 0$ and $P(u) > 0$.

## Source correspondence

Formalizes the boundary behavior, classical regularity, Pohozaev/virial identity, and strict
positivity arguments of `arXiv:1209.1449v2` (`main.tex`),
Sections 2–3 (`(2.27)`, `(2.30)`, `(2.31)`, and Theorem 2.1(i) positivity), proved under
standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

namespace Papers.arxiv_1209_1449

/-! ### Boundary decay, classical-to-admissible, virial identity, and positivity -/

/-- Boundary product decay `(2.21)`: no finite-energy admissible function can satisfy
$r |u(r)| |u'(r)| \ge \varepsilon_0 > 0$ on an entire punctured right neighborhood $(0, r_0)$. -/
theorem not_exists_lower_bound_mul_deriv {R : ℝ} (_hR : 0 < R) {u : ℝ → ℝ}
    (hu : IsAdmissible R u) :
    ¬ ∃ ε₀ > 0, ∃ r₀ ∈ Ioc 0 R, ∀ r ∈ Ioo 0 r₀, ε₀ ≤ r * |u r| * |deriv u r| := by
  rintro ⟨ε₀, hε₀, r₀, hr₀, hbd⟩
  rcases hasFiniteEnergy_iff.mp (isAdmissible_iff.mp hu).2.2.2 with ⟨hdu, hu2, _⟩
  have hsum : IntegrableOn (fun r ↦ (u r) ^ 2 / r + r * (deriv u r) ^ 2) (Ioc 0 r₀) :=
    (hu2.add hdu).mono_set (Ioc_subset_Ioc_right hr₀.2)
  have hinv_le : IntegrableOn (fun r ↦ (2 * ε₀) * r⁻¹) (Ioc 0 r₀) := by
    refine hsum.mono' (Measurable.aestronglyMeasurable (measurable_inv.const_mul _)) ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    have hsq : (u r) ^ 2 + r ^ 2 * (deriv u r) ^ 2 - 2 * (r * |u r| * |deriv u r|) =
        (|u r| - r * |deriv u r|) ^ 2 := by
      rw [← sq_abs (u r), ← sq_abs (deriv u r)]; ring
    have h2 : 2 * ε₀ ≤ (u r) ^ 2 + r ^ 2 * (deriv u r) ^ 2 := by
      linarith [sq_nonneg (|u r| - r * |deriv u r|), hbd r hr]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (2 * ε₀) * r⁻¹ = 2 * ε₀ / r := div_eq_mul_inv _ _
      _ ≤ ((u r) ^ 2 + r ^ 2 * (deriv u r) ^ 2) / r := div_le_div_of_nonneg_right h2 hr0
      _ = (u r) ^ 2 / r + r * (deriv u r) ^ 2 := by field_simp [hr.1.ne']
  have hinv : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 0 r₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀.1.le]
    exact (hinv_le.const_mul (2 * ε₀)⁻¹).congr
      (Eventually.of_forall fun r ↦ by dsimp; field_simp [hε₀.ne'])
  rw [intervalIntegrable_inv_iff, uIcc_of_le hr₀.1.le] at hinv
  exact hinv.elim (fun h ↦ hr₀.1.ne h) fun h ↦ h ⟨le_rfl, hr₀.1.le⟩

/-- Boundary decay `(2.21)` expressed as $\liminf_{r \to 0^+} r |u(r)| |u'(r)| = 0$. -/
theorem liminf_mul_deriv_eq_zero {R : ℝ} (hR : 0 < R) {u : ℝ → ℝ} (hu : IsAdmissible R u) :
    Filter.liminf (fun r ↦ r * |u r| * |deriv u r|) (𝓝[>] 0) = 0 := by
  rw [Filter.liminf_eq]
  have hset : {a : ℝ | ∀ᶠ r in 𝓝[>] 0, a ≤ r * |u r| * |deriv u r|} = Iic 0 := by
    ext a
    simp only [mem_ofPred_eq, mem_Iic]
    refine ⟨fun ha ↦ not_lt.mp fun ha0 ↦ ?_, fun ha0 ↦ ?_⟩
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ha
      refine not_exists_lower_bound_mul_deriv hR hu
        ⟨a, ha0, min (δ / 2) R, ⟨lt_min (half_pos hδ) hR, min_le_right _ _⟩, fun r hr ↦ hsub ?_⟩
      refine ⟨?_, hr.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_le ((min_le_left _ _).trans (by linarith))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      exact ha0.trans (by positivity)
  rw [hset, csSup_Iic]

private lemma hasDerivAt_neg_inv_mul_pow (q : ℕ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -(((q + 1 : ℕ) : ℝ) * x ^ (q + 1))⁻¹) (1 / t ^ (q + 2)) t := by
  have hq : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  refine (((((hasDerivAt_pow (q + 1) t).const_mul ((q + 1 : ℕ) : ℝ)).inv
    (mul_ne_zero hq (pow_ne_zero _ ht))).neg)).congr_deriv ?_
  simp only [Nat.add_sub_cancel]; field_simp [hq, ht]; ring

private lemma exists_bounds_of_isVortexSolution {R : ℝ} (hR : 0 < R) {n : ℤ} (hn : n ≠ 0)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (s β : ℝ) {u : ℝ → ℝ}
    (hu : IsVortexSolution R n V s β u) :
    ∃ Cu Cd : ℝ, 0 ≤ Cu ∧ 0 ≤ Cd ∧
      (∀ r ∈ Ioo 0 R, |u r| ≤ Cu * r) ∧ (∀ r ∈ Ioo 0 R, |deriv u r| ≤ Cd) := by
  rcases isVortexSolution_iff.mp hu with ⟨hu_c, hu_c2, _, _, hode⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
  let m : ℕ := k + 1
  have hm2 : (m : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    change ((k.succ : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2
    rw [show ((k.succ : ℕ) : ℝ) = (n.natAbs : ℝ) by exact_mod_cast hk.symm]; simp
  let g : ℝ → ℝ := fun r ↦ (β - V r - s * (u r) ^ 2) * u r
  have hg_c : ContinuousOn g (Icc 0 R) :=
    ((continuousOn_const.sub hV).sub (continuousOn_const.mul (hu_c.pow 2))).mul hu_c
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_c
  obtain ⟨C₀', hC₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  let M : ℝ := max M₀ 0
  let C₀ : ℝ := max C₀' 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hC0 : 0 ≤ C₀ := le_max_right _ _
  have hg_bd r (hr : r ∈ Icc 0 R) : |g r| ≤ M :=
    (Real.norm_eq_abs _ ▸ hM₀ r hr).trans (le_max_left _ _)
  have hu_bd r (hr : r ∈ Icc 0 R) : |u r| ≤ C₀ :=
    (Real.norm_eq_abs _ ▸ hC₀' r hr).trans (le_max_left _ _)
  let H : ℝ → ℝ := fun r ↦ r ^ m * (r * deriv u r) - (m : ℝ) * r ^ m * u r
  let J : ℝ → ℝ := fun r ↦ ∫ t in (0 : ℝ)..r, t ^ (m + 1) * g t
  have hJg_c : ContinuousOn (fun t ↦ t ^ (m + 1) * g t) (Icc 0 R) :=
    (continuousOn_pow (m + 1)).mul hg_c
  have hJ_bd r (hr : r ∈ Icc 0 R) : |J r| ≤ M * r ^ (m + 2) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t ↦ t ^ (m + 1) * g t) (a := (0 : ℝ)) (b := r) (C := M * r ^ (m + 1))
      fun t ht ↦ by
        rw [uIoc_of_le hr.1] at ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.1.le _)]
        calc t ^ (m + 1) * |g t| ≤ r ^ (m + 1) * M :=
              mul_le_mul (pow_le_pow_left₀ ht.1.le ht.2 _) (hg_bd t ⟨ht.1.le, ht.2.trans hr.2⟩)
                (abs_nonneg _) (pow_nonneg hr.1 _)
          _ = M * r ^ (m + 1) := mul_comm _ _
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hr.1] at hle
    calc |J r| ≤ M * r ^ (m + 1) * r := hle
      _ = M * r ^ (m + 2) := by ring
  have hJ_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt J (r ^ (m + 1) * g r) r :=
    intervalIntegral.integral_hasDerivAt_right
      ((hJg_c.mono (uIcc_of_le hr.1.le ▸ Icc_subset_Icc_right hr.2.le)).intervalIntegrable)
      ((hJg_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      ((hJg_c.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hr))
  have hJ_cont : ContinuousOn J (Ioo 0 R) := fun r hr ↦
    (hJ_deriv r hr).continuousAt.continuousWithinAt
  have hu_at r (hr : r ∈ Ioo 0 R) : HasDerivAt u (deriv u r) r :=
    ((hu_c2.differentiableOn (by simp) r hr).differentiableAt
      (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hdu_diff : DifferentiableOn ℝ (deriv u) (Ioo 0 R) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 1)).mp hu_c2).2.2.differentiableOn
      (by simp)
  have hH_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt H (r ^ (m + 1) * g r) r := by
    have htdu : HasDerivAt (fun t ↦ t * deriv u t) (deriv (fun t ↦ t * deriv u t) r) r :=
      (differentiableAt_id.mul ((hdu_diff r hr).differentiableAt
        (isOpen_Ioo.mem_nhds hr))).hasDerivAt
    refine (((hasDerivAt_pow m r).mul htdu).sub
      (((hasDerivAt_pow m r).const_mul (m : ℝ)).mul (hu_at r hr))).congr_deriv ?_
    have hode_r : deriv (fun t ↦ t * deriv u t) r = ((m : ℝ) ^ 2 / r) * u r + r * g r := by
      have h0 := hode r hr; dsimp only [g]; rw [← hm2] at h0; linarith
    rw [Nat.add_sub_cancel, hode_r, pow_succ r k]; field_simp [hr.1.ne']; ring
  obtain ⟨L, hHL⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo 0 R).isPreconnected
    (fun r hr ↦ ((hH_deriv r hr).sub (hJ_deriv r hr)).differentiableAt.differentiableWithinAt)
    fun r hr ↦ by rw [((hH_deriv r hr).sub (hJ_deriv r hr)).deriv, sub_self, Pi.zero_apply]
  let w : ℝ → ℝ := fun r ↦ u r / r ^ m
  have hw_deriv r (hr : r ∈ Ioo 0 R) : HasDerivAt w ((L + J r) / r ^ (2 * m + 1)) r := by
    refine ((hu_at r hr).div (hasDerivAt_pow m r) (pow_ne_zero m hr.1.ne')).congr_deriv ?_
    have hHJ : L + J r = H r := by have : H r - J r = L := hHL r hr; linarith
    rw [hHJ]; dsimp only [H]; rw [Nat.add_sub_cancel]; field_simp [hr.1.ne']
    rw [pow_succ r k]; ring
  have hw_int {a b : ℝ} (ha : a ∈ Ioo 0 R) (hb : b ∈ Ioo 0 R) (hab : a ≤ b) :
      IntervalIntegrable (fun t ↦ (L + J t) / t ^ (2 * m + 1)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ((continuousOn_const.add
      (hJ_cont.mono (show Icc a b ⊆ Ioo 0 R from fun t ht ↦
        ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩))).div (continuousOn_pow _) fun t ht ↦
        pow_ne_zero _ (ha.1.trans_le ht.1).ne')
  have hL0 : L = 0 := by
    by_contra hL
    let B : ℝ := M * R ^ (m + 1)
    let r₁ : ℝ := min (R / 2) (|L| / (2 * (B + 1)))
    have hr₁0 : 0 < r₁ := lt_min (half_pos hR) (div_pos (abs_pos.mpr hL) (by positivity))
    have hr₁R : r₁ < R := (min_le_left _ _).trans_lt (half_lt_self hR)
    let A : ℝ := |L| / (4 * (m : ℝ))
    have hA0 : 0 < A := div_pos (abs_pos.mpr hL) (by positivity)
    let D : ℝ := A / r₁ ^ m + |u r₁| + C₀
    let r₂ : ℝ := min (min r₁ 1) (A / (D + 1)) / 2
    have hD0 : 0 ≤ D := by positivity
    have hmin0 : 0 < min (min r₁ 1) (A / (D + 1)) :=
      lt_min (lt_min hr₁0 one_pos) (div_pos hA0 (by linarith))
    have hr₂0 : 0 < r₂ := half_pos hmin0
    have hr₂r₁ : r₂ < r₁ :=
      (half_lt_self hmin0).trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hr₂_one : r₂ < 1 :=
      (half_lt_self hmin0).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hr₂_A : r₂ < A / (D + 1) := (half_lt_self hmin0).trans_le (min_le_right _ _)
    have hr₁I : r₁ ∈ Ioo 0 R := ⟨hr₁0, hr₁R⟩
    have hr₂I : r₂ ∈ Ioo 0 R := ⟨hr₂0, hr₂r₁.trans hr₁R⟩
    have hinv_int : IntervalIntegrable (fun t : ℝ ↦ 1 / t ^ (2 * m + 1)) volume r₂ r₁ :=
      ((continuousOn_const.div (continuousOn_pow _) fun t ht ↦
        pow_ne_zero _ (hr₂0.trans_le (uIcc_of_le hr₂r₁.le ▸ ht).1).ne')).intervalIntegrable
    have hinv_eval : ∫ t in r₂..r₁, 1 / t ^ (2 * m + 1) =
        (2 * (m : ℝ) * r₂ ^ (2 * m))⁻¹ - (2 * (m : ℝ) * r₁ ^ (2 * m))⁻¹ := by
      have hexp2 : 2 * m + 1 = (2 * k + 1) + 2 := by omega
      have heq : (∫ t in r₂..r₁, 1 / t ^ (2 * m + 1)) =
          ∫ t in r₂..r₁, 1 / t ^ ((2 * k + 1) + 2) := by
        simp only [hexp2]
      rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hasDerivAt_neg_inv_mul_pow (2 * k + 1)
          (hr₂0.trans_le (uIcc_of_le hr₂r₁.le ▸ ht).1).ne')
        (by simpa [hexp2] using hinv_int)]
      have hm_eq : ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * (m : ℝ) := by
        have : 2 * k + 1 + 1 = 2 * m := by omega
        rw [this]; push_cast; ring
      have hexp : 2 * k + 1 + 1 = 2 * m := by omega
      rw [hm_eq, hexp]; ring
    have hw_eval : w r₁ - w r₂ = ∫ t in r₂..r₁, (L + J t) / t ^ (2 * m + 1) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hw_deriv t (by
          rw [uIcc_of_le hr₂r₁.le] at ht; exact ⟨hr₂0.trans_le ht.1, ht.2.trans_lt hr₁R⟩))
        (hw_int hr₂I hr₁I hr₂r₁.le)).symm
    have hJ_half t (ht : t ∈ Icc r₂ r₁) : |J t| ≤ |L| / 2 := by
      have htI : t ∈ Icc 0 R := ⟨(hr₂0.trans_le ht.1).le, ht.2.trans hr₁R.le⟩
      calc |J t| ≤ M * t ^ (m + 2) := hJ_bd t htI
        _ = M * t ^ (m + 1) * t := by ring
        _ ≤ B * t := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htI.1 htI.2 _) hM0) htI.1
        _ ≤ B * r₁ := mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ ≤ B * (|L| / (2 * (B + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ ≤ |L| / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [abs_nonneg L]
    have hlow : (|L| / 2) * ∫ t in r₂..r₁, 1 / t ^ (2 * m + 1) ≤ |w r₁ - w r₂| := by
      rw [← intervalIntegral.integral_const_mul, hw_eval]
      rcases lt_or_gt_of_ne hL with hLn | hLp
      · refine le_trans ?_ (neg_le_abs _)
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_mono_on hr₂r₁.le (hinv_int.const_mul (|L| / 2))
          (hw_int hr₂I hr₁I hr₂r₁.le).neg fun t ht ↦ ?_
        have hJt := (abs_le.mp (hJ_half t ht)).2
        have hL_eq : |L| = -L := abs_of_neg hLn
        have htpos : 0 < t ^ (2 * m + 1) := pow_pos (hr₂0.trans_le ht.1) _
        rw [show |L| / 2 * (1 / t ^ (2 * m + 1)) = (|L| / 2) / t ^ (2 * m + 1) by ring,
          show -((L + J t) / t ^ (2 * m + 1)) = (-(L + J t)) / t ^ (2 * m + 1) by ring]
        exact div_le_div_of_nonneg_right (by linarith) htpos.le
      · refine le_trans ?_ (le_abs_self _)
        refine intervalIntegral.integral_mono_on hr₂r₁.le (hinv_int.const_mul (|L| / 2))
          (hw_int hr₂I hr₁I hr₂r₁.le) fun t ht ↦ ?_
        have hJt := (abs_le.mp (hJ_half t ht)).1
        have hL_eq : |L| = L := abs_of_pos hLp
        have htpos : 0 < t ^ (2 * m + 1) := pow_pos (hr₂0.trans_le ht.1) _
        rw [show |L| / 2 * (1 / t ^ (2 * m + 1)) = (|L| / 2) / t ^ (2 * m + 1) by ring]
        exact div_le_div_of_nonneg_right (by linarith) htpos.le
    rw [hinv_eval] at hlow
    have hup : |w r₁ - w r₂| ≤ |u r₁| / r₁ ^ m + C₀ / r₂ ^ m := by
      calc |w r₁ - w r₂| ≤ |w r₁| + |w r₂| := abs_sub _ _
        _ = |u r₁| / r₁ ^ m + |u r₂| / r₂ ^ m := by
              simp only [w, abs_div, abs_of_pos (pow_pos hr₁0 m), abs_of_pos (pow_pos hr₂0 m)]
        _ ≤ |u r₁| / r₁ ^ m + C₀ / r₂ ^ m :=
              add_le_add le_rfl (div_le_div_of_nonneg_right (hu_bd r₂ (Ioo_subset_Icc_self hr₂I))
                (pow_pos hr₂0 m).le)
    have hm_pow : r₂ ^ m ≤ r₁ ^ m := pow_le_pow_left₀ hr₂0.le hr₂r₁.le m
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans hup) (pow_pos hr₂0 m).le
    have hleft : A / r₂ ^ m - A / r₁ ^ m ≤
        r₂ ^ m * ((|L| / 2) *
          ((2 * (m : ℝ) * r₂ ^ (2 * m))⁻¹ - (2 * (m : ℝ) * r₁ ^ (2 * m))⁻¹)) := by
      have h1 : r₂ ^ m * ((|L| / 2) * (2 * (m : ℝ) * r₂ ^ (2 * m))⁻¹) = A / r₂ ^ m := by
        have h2m : r₂ ^ (2 * m) = r₂ ^ m * r₂ ^ m := by rw [two_mul, pow_add]
        dsimp only [A]; rw [h2m, div_div]; field_simp [(pow_pos hr₂0 m).ne']; ring
      have h2 : r₂ ^ m * ((|L| / 2) * (2 * (m : ℝ) * r₁ ^ (2 * m))⁻¹) ≤ A / r₁ ^ m := by
        have h2m : r₁ ^ (2 * m) = r₁ ^ m * r₁ ^ m := by rw [two_mul, pow_add]
        have h1m : r₁ ^ m * ((|L| / 2) * (2 * (m : ℝ) * r₁ ^ (2 * m))⁻¹) = A / r₁ ^ m := by
          dsimp only [A]; rw [h2m, div_div]; field_simp [(pow_pos hr₁0 m).ne']; ring
        rw [← h1m]; exact mul_le_mul_of_nonneg_right hm_pow (by positivity)
      linarith
    have hright : r₂ ^ m * (|u r₁| / r₁ ^ m + C₀ / r₂ ^ m) ≤ |u r₁| + C₀ := by
      have h1 : r₂ ^ m * (|u r₁| / r₁ ^ m) ≤ |u r₁| := by
        calc r₂ ^ m * (|u r₁| / r₁ ^ m) = |u r₁| * (r₂ ^ m / r₁ ^ m) := by ring
          _ ≤ |u r₁| * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (pow_pos hr₁0 m)).mpr hm_pow) (abs_nonneg _)
          _ = |u r₁| := mul_one _
      rw [mul_add, mul_div_cancel₀ _ (pow_pos hr₂0 m).ne']
      exact add_le_add h1 le_rfl
    have hAD : A / r₂ ^ m ≤ D := by dsimp only [D]; linarith
    have hr₂_pow : r₂ ^ m ≤ r₂ := by
      simpa using pow_le_pow_of_le_one hr₂0.le hr₂_one.le (Nat.succ_le_succ (Nat.zero_le k))
    have hDr₂ : A ≤ D * r₂ :=
      (div_le_iff₀ hr₂0).mp
        ((div_le_div_of_nonneg_left hA0.le (pow_pos hr₂0 m) hr₂_pow).trans hAD)
    have hDlt : D * r₂ < A := calc
      D * r₂ ≤ (D + 1) * r₂ := by nlinarith [hr₂0]
      _ < (D + 1) * (A / (D + 1)) := mul_lt_mul_of_pos_left hr₂_A (by linarith)
      _ = A := mul_div_cancel₀ _ (by linarith)
    linarith
  have hw_deriv0 r (hr : r ∈ Ioo 0 R) : HasDerivAt w (J r / r ^ (2 * m + 1)) r := by
    simpa [hL0] using hw_deriv r hr
  have hw_int0 {a b : ℝ} (ha : a ∈ Ioo 0 R) (hb : b ∈ Ioo 0 R) (hab : a ≤ b) :
      IntervalIntegrable (fun t ↦ J t / t ^ (2 * m + 1)) volume a b := by
    simpa [hL0] using hw_int ha hb hab
  let R₂ : ℝ := R / 2
  have hR₂I : R₂ ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  have hhalf : ∃ Cu1 : ℝ, 0 ≤ Cu1 ∧ ∀ r ∈ Ioc 0 R₂, |u r| ≤ Cu1 * r := by
    cases hk_eq : k with
    | zero =>
      refine ⟨|u R₂| / R₂ + M * R₂, by positivity, fun r hr ↦ ?_⟩
      rcases eq_or_lt_of_le hr.2 with hr_eq | hr_lt
      · rw [hr_eq, add_mul, div_mul_cancel₀ _ hR₂I.1.ne']
        exact le_add_of_nonneg_right (by positivity)
      · have hm1 : m = 1 := by simp [m, hk_eq]
        have hrI : r ∈ Ioo 0 R := ⟨hr.1, hr_lt.trans hR₂I.2⟩
        have hw_eq : w R₂ - w r = ∫ t in r..R₂, J t / t ^ 3 := by
          simpa [hm1] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hw_deriv0 t (by
              rw [uIcc_of_le hr_lt.le] at ht; exact ⟨hr.1.trans_le ht.1, ht.2.trans_lt hR₂I.2⟩))
            (hw_int0 hrI hR₂I hr_lt.le)).symm
        have hbd_int : |w R₂ - w r| ≤ M * R₂ := by
          rw [hw_eq]
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun t ↦ J t / t ^ 3) (a := r) (b := R₂) (C := M) fun t ht ↦ by
              rw [uIoc_of_le hr_lt.le] at ht
              have ht0 : 0 < t := hr.1.trans ht.1
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht0 3)]
              exact (div_le_iff₀ (pow_pos ht0 3)).mpr
                (by simpa [hm1] using hJ_bd t ⟨ht0.le, ht.2.trans hR₂I.2.le⟩)
          rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr_lt)] at hle
          exact hle.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hr.1.le) hM0)
        have hwr : |u r| / r ≤ |u R₂| / R₂ + M * R₂ := by
          have h1 : |w r| ≤ |w R₂| + |w R₂ - w r| := by
            have := abs_sub_le (w r) (w R₂) 0
            rw [sub_zero, sub_zero, abs_sub_comm, add_comm] at this; exact this
          have h2 : |w R₂| = |u R₂| / R₂ := by
            simp only [w, hm1, pow_one, abs_div, abs_of_pos hR₂I.1]
          calc |u r| / r = |w r| := by simp only [w, hm1, pow_one, abs_div, abs_of_pos hr.1]
            _ ≤ |w R₂| + |w R₂ - w r| := h1
            _ ≤ |u R₂| / R₂ + M * R₂ := h2 ▸ add_le_add le_rfl hbd_int
        exact (div_le_iff₀ hr.1).mp hwr
    | succ k' =>
      refine ⟨|u R₂| / R₂ ^ m * R₂ ^ k + M * R₂ / (k : ℝ), by positivity, fun r hr ↦ ?_⟩
      rcases eq_or_lt_of_le hr.2 with hr_eq | hr_lt
      · rw [hr_eq]
        calc |u R₂| = |u R₂| / R₂ ^ m * R₂ ^ k * R₂ := by
              rw [show m = k + 1 from rfl, pow_succ R₂ k]; field_simp [hR₂I.1.ne']
          _ ≤ (|u R₂| / R₂ ^ m * R₂ ^ k + M * R₂ / (k : ℝ)) * R₂ :=
                mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hR₂I.1.le
      · have hrI : r ∈ Ioo 0 R := ⟨hr.1, hr_lt.trans hR₂I.2⟩
        have hw_eq : w R₂ - w r = ∫ t in r..R₂, J t / t ^ (2 * m + 1) :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hw_deriv0 t (by
              rw [uIcc_of_le hr_lt.le] at ht; exact ⟨hr.1.trans_le ht.1, ht.2.trans_lt hR₂I.2⟩))
            (hw_int0 hrI hR₂I hr_lt.le)).symm
        have hinv_int :
            IntervalIntegrable (fun t : ℝ ↦ (M * R₂) * (1 / t ^ (k' + 2))) volume r R₂ :=
          ((continuousOn_const.mul (continuousOn_const.div (continuousOn_pow _) fun t ht ↦
            pow_ne_zero _ (hr.1.trans_le (uIcc_of_le hr_lt.le ▸ ht).1).ne')).intervalIntegrable)
        have hinv_eval : ∫ t in r..R₂, (M * R₂) * (1 / t ^ (k' + 2)) =
            (M * R₂) * (((k : ℝ) * r ^ k)⁻¹ - ((k : ℝ) * R₂ ^ k)⁻¹) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t ht ↦ hasDerivAt_neg_inv_mul_pow k'
                (hr.1.trans_le (uIcc_of_le hr_lt.le ▸ ht).1).ne')
              ((continuousOn_const.div (continuousOn_pow (k' + 2)) fun t ht ↦
                pow_ne_zero _ (hr.1.trans_le (uIcc_of_le hr_lt.le ▸ ht).1).ne').intervalIntegrable)]
          have hk_eq' : ((k' + 1 : ℕ) : ℝ) = (k : ℝ) := by rw [hk_eq]
          rw [hk_eq', ← hk_eq]; ring
        have hbd_int : |w R₂ - w r| ≤ (M * R₂ / (k : ℝ)) / r ^ k := by
          calc |w R₂ - w r| = |∫ t in r..R₂, J t / t ^ (2 * m + 1)| := by rw [hw_eq]
            _ ≤ ∫ t in r..R₂, |J t / t ^ (2 * m + 1)| :=
                  intervalIntegral.abs_integral_le_integral_abs hr_lt.le
            _ ≤ ∫ t in r..R₂, (M * R₂) * (1 / t ^ (k' + 2)) := by
                  refine intervalIntegral.integral_mono_on hr_lt.le
                    (hw_int0 hrI hR₂I hr_lt.le).abs hinv_int fun t ht ↦ ?_
                  have ht0 : 0 < t := hr.1.trans_le ht.1
                  rw [abs_div, abs_of_pos (pow_pos ht0 _)]
                  have hJt := hJ_bd t ⟨ht0.le, ht.2.trans hR₂I.2.le⟩
                  have hexp1 : 2 * m + 1 = (m + 2) + k := by simp [m, hk_eq]; omega
                  have hexp2 : k' + 2 = k + 1 := by omega
                  calc |J t| / t ^ (2 * m + 1) ≤ (M * t ^ (m + 2)) / t ^ (2 * m + 1) :=
                        div_le_div_of_nonneg_right hJt (pow_pos ht0 _).le
                    _ = M / t ^ k := by
                        rw [hexp1, pow_add, pow_add]; field_simp [ht0.ne']; ring
                    _ = (M * t) / t ^ (k' + 2) := by
                        rw [hexp2, pow_succ]; field_simp [ht0.ne']
                    _ ≤ (M * R₂) * (1 / t ^ (k' + 2)) := by
                        rw [mul_one_div]
                        exact div_le_div_of_nonneg_right
                          (mul_le_mul_of_nonneg_left ht.2 hM0) (pow_pos ht0 _).le
            _ = (M * R₂) * (((k : ℝ) * r ^ k)⁻¹ - ((k : ℝ) * R₂ ^ k)⁻¹) := hinv_eval
            _ ≤ (M * R₂) * ((k : ℝ) * r ^ k)⁻¹ :=
                  mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
            _ = (M * R₂ / (k : ℝ)) / r ^ k := by rw [mul_inv, div_eq_mul_inv]; ring
        have hwr : |u r| / r ^ m ≤ |u R₂| / R₂ ^ m + (M * R₂ / (k : ℝ)) / r ^ k := by
          have h1 : |w r| ≤ |w R₂| + |w R₂ - w r| := by
            have := abs_sub_le (w r) (w R₂) 0
            rw [sub_zero, sub_zero, abs_sub_comm, add_comm] at this; exact this
          have h2 : |w R₂| = |u R₂| / R₂ ^ m := by
            simp only [w, abs_div, abs_of_pos (pow_pos hR₂I.1 m)]
          calc |u r| / r ^ m = |w r| := by simp only [w, abs_div, abs_of_pos (pow_pos hr.1 m)]
            _ ≤ |w R₂| + |w R₂ - w r| := h1
            _ ≤ |u R₂| / R₂ ^ m + (M * R₂ / (k : ℝ)) / r ^ k := h2 ▸ add_le_add le_rfl hbd_int
        have hmul_rm := mul_le_mul_of_nonneg_right hwr (pow_pos hr.1 m).le
        have hrm : r ^ m = r ^ k * r := pow_succ r k
        have h1 : |u r| / r ^ m * r ^ m = |u r| := div_mul_cancel₀ _ (pow_pos hr.1 m).ne'
        have h2 : (M * R₂ / (k : ℝ)) / r ^ k * r ^ m = (M * R₂ / (k : ℝ)) * r := by
          rw [hrm]; field_simp [(pow_pos hr.1 k).ne']
        have h3 : |u R₂| / R₂ ^ m * r ^ m ≤ (|u R₂| / R₂ ^ m * R₂ ^ k) * r := by
          rw [hrm, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hr.2 k) (by positivity))
            hr.1.le
        rw [h1, add_mul, h2] at hmul_rm; linarith
  rcases hhalf with ⟨Cu1, hCu1, hu_half⟩
  let Cu : ℝ := max Cu1 (2 * C₀ / R)
  have hu_le : ∀ r ∈ Ioo 0 R, |u r| ≤ Cu * r := by
    intro r hr
    rcases le_or_gt r R₂ with hr_le | hr_gt
    · exact (hu_half r ⟨hr.1, hr_le⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le)
    · have hC_le : C₀ ≤ (2 * C₀ / R) * r := calc
        C₀ = (2 * C₀ / R) * R₂ := by dsimp only [R₂]; field_simp [hR.ne']
        _ ≤ (2 * C₀ / R) * r := mul_le_mul_of_nonneg_left hr_gt.le (by positivity)
      exact (hu_bd r (Ioo_subset_Icc_self hr)).trans
        (hC_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le))
  refine ⟨Cu, (m : ℝ) * Cu + M * R, le_trans hCu1 (le_max_left _ _), by positivity, hu_le, ?_⟩
  intro r hr
  have hHJ : H r = J r := by have : H r - J r = L := hHL r hr; linarith
  have h1 : r ^ (m + 1) * deriv u r = (m : ℝ) * r ^ m * u r + J r := by
    rw [pow_succ]; dsimp only [H] at hHJ; linarith
  have hdu_eq : deriv u r = (m : ℝ) * (u r / r) + J r / r ^ (m + 1) := by
    calc deriv u r = (r ^ (m + 1) * deriv u r) / r ^ (m + 1) :=
          (mul_div_cancel_left₀ _ (pow_pos hr.1 _).ne').symm
      _ = ((m : ℝ) * r ^ m * u r + J r) / r ^ (m + 1) := by rw [h1]
      _ = (m : ℝ) * (u r / r) + J r / r ^ (m + 1) := by
          rw [pow_succ r m]; field_simp [hr.1.ne', (pow_pos hr.1 m).ne']
  have h1' : |u r| / r ≤ Cu := (div_le_iff₀ hr.1).mpr (hu_le r hr)
  have h2' : |J r| / r ^ (m + 1) ≤ M * r := by
    rw [div_le_iff₀ (pow_pos hr.1 (m + 1))]
    calc |J r| ≤ M * r ^ (m + 2) := hJ_bd r (Ioo_subset_Icc_self hr)
      _ = M * r * r ^ (m + 1) := by rw [pow_succ']; ring
  calc |deriv u r| = |(m : ℝ) * (u r / r) + J r / r ^ (m + 1)| := by rw [hdu_eq]
    _ ≤ |(m : ℝ) * (u r / r)| + |J r / r ^ (m + 1)| := abs_add_le _ _
    _ = (m : ℝ) * (|u r| / r) + |J r| / r ^ (m + 1) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_div, abs_of_pos hr.1,
            abs_div, abs_of_pos (pow_pos hr.1 (m + 1))]
    _ ≤ (m : ℝ) * Cu + M * r :=
          add_le_add (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg m)) h2'
    _ ≤ (m : ℝ) * Cu + M * R :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.2.le hM0)

/-- Classical-to-admissible regularity: any classical solution `IsVortexSolution R n V s β u`
with $n \neq 0$ and continuous $V$ on $[0, R]$ belongs to the admissible class `IsAdmissible R u`.
-/
theorem isAdmissible_of_isVortexSolution {R : ℝ} (hR : 0 < R) {n : ℤ} (hn : n ≠ 0)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (s β : ℝ) {u : ℝ → ℝ}
    (hu : IsVortexSolution R n V s β u) : IsAdmissible R u := by
  obtain ⟨Cu, Cd, hCu0, hCd0, h_u, h_du⟩ := exists_bounds_of_isVortexSolution hR hn hV s β hu
  rcases isVortexSolution_iff.mp hu with ⟨hu_c, hu_c2, hu0, huR, _⟩
  have hslope_le : ∀ a b, a ∈ Icc 0 R → b ∈ Icc 0 R → a < b → |u b - u a| ≤ Cd * (b - a) := by
    intro a b ha hb hab
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hab
      (hu_c.mono (Icc_subset_Icc ha.1 hb.2)) fun t ht ↦
        ((hu_c2.differentiableOn (by simp) t
          ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).differentiableAt
          (isOpen_Ioo.mem_nhds ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩)).hasDerivAt
    have heq : |u b - u a| = |deriv u c| * (b - a) := by
      have := congrArg abs hslope
      rwa [abs_div, abs_of_pos (sub_pos.mpr hab), eq_div_iff (sub_pos.mpr hab).ne',
        eq_comm] at this
    rw [heq]
    exact mul_le_mul_of_nonneg_right (h_du c ⟨ha.1.trans_lt hc.1, hc.2.trans_le hb.2⟩)
      (sub_pos.mpr hab).le
  refine isAdmissible_iff.mpr ⟨?_, hu0, huR, hasFiniteEnergy_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal Cd) ?_
    rw [uIcc_of_le hR.le, lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    rw [Real.coe_toNNReal Cd hCd0]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x y, abs_sub_comm (u x) (u y),
        abs_of_pos (sub_pos.mpr hxy)]
      exact hslope_le x y hx hy hxy
    · simp
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hyx)]
      exact hslope_le y x hy hx hyx
  · have : IsFiniteMeasure (volume.restrict (Ioo 0 R)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hcont : ContinuousOn (fun r ↦ r * (deriv u r) ^ 2) (Ioo 0 R) :=
      continuousOn_id.mul ((hu_c2.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).pow 2)
    refine Integrable.of_mem_Icc 0 (R * Cd ^ 2)
      (hcont.aestronglyMeasurable measurableSet_Ioo).aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine ⟨mul_nonneg hr.1.le (sq_nonneg _), mul_le_mul hr.2.le ?_ (sq_nonneg _) hR.le⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h_du r hr) 2
  · have : IsFiniteMeasure (volume.restrict (Ioo 0 R)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hcont : ContinuousOn (fun r ↦ (u r) ^ 2 / r) (Ioo 0 R) :=
      ((hu_c.mono Ioo_subset_Icc_self).pow 2).div (continuousOn_id (s := Ioo 0 R))
        fun r hr ↦ hr.1.ne'
    refine Integrable.of_mem_Icc 0 (Cu ^ 2 * R)
      (hcont.aestronglyMeasurable measurableSet_Ioo).aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine ⟨div_nonneg (sq_nonneg _) hr.1.le, ?_⟩
    have husq : (u r) ^ 2 ≤ (Cu * r) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h_u r hr) 2
    calc (u r) ^ 2 / r ≤ (Cu * r) ^ 2 / r := div_le_div_of_nonneg_right husq hr.1.le
      _ = Cu ^ 2 * r := by field_simp [hr.1.ne']
      _ ≤ Cu ^ 2 * R := mul_le_mul_of_nonneg_left hr.2.le (sq_nonneg Cu)
  · exact ((continuousOn_id.mul (hu_c.pow 4)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

private lemma tendsto_integral_Icc_endpoints {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 R) {a b : ℕ → ℝ}
    (ha_mem : ∀ k, a k ∈ Icc 0 R) (hb_mem : ∀ k, b k ∈ Icc 0 R)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 R)) :
    Tendsto (fun k ↦ ∫ t in a k..b k, f t) atTop (𝓝 (∫ t in (0 : ℝ)..R, f t)) := by
  let F : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  have hF_cont : ContinuousOn F (Icc 0 R) := by
    rw [← uIcc_of_le hR.le]
    exact intervalIntegral.continuousOn_primitive_interval
      (by rwa [uIcc_of_le hR.le, ← intervalIntegrable_iff_integrableOn_Icc_of_le hR.le])
  have heq k : ∫ t in a k..b k, f t = F (b k) - F (a k) :=
    (intervalIntegral.integral_interval_sub_left
      (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hR.le ▸ hb_mem k)))
      (hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hR.le ▸ ha_mem k)))).symm
  simp_rw [heq]
  have hFb : Tendsto (fun k ↦ F (b k)) atTop (𝓝 (F R)) :=
    (hF_cont.continuousWithinAt (right_mem_Icc.mpr hR.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb (Eventually.of_forall hb_mem))
  have hFa : Tendsto (fun k ↦ F (a k)) atTop (𝓝 (F 0)) :=
    (hF_cont.continuousWithinAt (left_mem_Icc.mpr hR.le)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha (Eventually.of_forall ha_mem))
  simpa [F] using hFb.sub hFa

/-- Virial (Pohozaev-type) identity `(2.25)`: multiplying `(2.1)` by $u$, integrating by parts on
$[0, R]$, and using boundary decay gives
$$\beta \int_0^R r u^2\,dr = \int_0^R (r V u^2 + s r u^4)\,dr -
\int_0^R \left(\frac{n^2}{r} u^2 + r u_r^2\right) dr.$$ -/
theorem virial_identity_of_isVortexSolution {R : ℝ} (hR : 0 < R) {n : ℤ} (hn : n ≠ 0)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 R)) (s β : ℝ) {u : ℝ → ℝ}
    (hu : IsVortexSolution R n V s β u) :
    β * ∫ r in (0 : ℝ)..R, r * (u r) ^ 2 =
      (∫ r in (0 : ℝ)..R, (r * V r * (u r) ^ 2 + s * r * (u r) ^ 4)) -
        ∫ r in (0 : ℝ)..R, (((n : ℝ) ^ 2 / r) * (u r) ^ 2 + r * (deriv u r) ^ 2) := by
  obtain ⟨_, Cd, _, hCd0, _, hdu_bd⟩ := exists_bounds_of_isVortexSolution hR hn hV s β hu
  obtain ⟨_, _, _, hfe⟩ := isAdmissible_iff.mp (isAdmissible_of_isVortexSolution hR hn hV s β hu)
  obtain ⟨hfe1, hfe2, _⟩ := hasFiniteEnergy_iff.mp hfe
  rcases isVortexSolution_iff.mp hu with ⟨hu_c, hu_c2, hu0, huR, hode⟩
  let f₁ : ℝ → ℝ := fun r ↦ r * (u r) ^ 2
  let f₂ : ℝ → ℝ := fun r ↦ r * V r * (u r) ^ 2 + s * r * (u r) ^ 4
  let f₃ : ℝ → ℝ := fun r ↦ ((n : ℝ) ^ 2 / r) * (u r) ^ 2 + r * (deriv u r) ^ 2
  have hf₁ : IntervalIntegrable f₁ volume 0 R :=
    (continuousOn_id.mul (hu_c.pow 2)).intervalIntegrable_of_Icc hR.le
  have hf₂ : IntervalIntegrable f₂ volume 0 R :=
    (((continuousOn_id.mul hV).mul (hu_c.pow 2)).add
      ((continuousOn_const.mul continuousOn_id).mul (hu_c.pow 4))).intervalIntegrable_of_Icc
      hR.le
  have hf₃ : IntervalIntegrable f₃ volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
    exact ((hfe2.const_mul ((n : ℝ) ^ 2)).congr
      (Eventually.of_forall fun r ↦ by dsimp; ring)).add hfe1
  let a : ℕ → ℝ := fun k ↦ R / ((k : ℝ) + 4)
  let b : ℕ → ℝ := fun k ↦ R - R / ((k : ℝ) + 4)
  have ha_pos k : 0 < a k := div_pos hR (by positivity)
  have ha_lt_b k : a k < b k := by
    have h4 : R / ((k : ℝ) + 4) ≤ R / 4 :=
      div_le_div_of_nonneg_left hR.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp only [a, b]; linarith
  have hb_lt k : b k < R := sub_lt_self R (ha_pos k)
  have hab_Ioo k {t : ℝ} (ht : t ∈ uIcc (a k) (b k)) : t ∈ Ioo 0 R := by
    rw [uIcc_of_le (ha_lt_b k).le] at ht
    exact ⟨(ha_pos k).trans_le ht.1, ht.2.trans_lt (hb_lt k)⟩
  have hdu_diff : DifferentiableOn ℝ (deriv u) (Ioo 0 R) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 1)).mp hu_c2).2.2.differentiableOn
      (by simp)
  have hid k : (b k * deriv u (b k)) * u (b k) - (a k * deriv u (a k)) * u (a k) =
      (∫ r in a k..b k, f₃ r) - (∫ r in a k..b k, f₂ r) + β * ∫ r in a k..b k, f₁ r := by
    have hderiv : ∀ t ∈ uIcc (a k) (b k),
        HasDerivAt (fun x ↦ (x * deriv u x) * u x) (f₃ t - f₂ t + β * f₁ t) t := by
      intro t ht
      have htI := hab_Ioo k ht
      have hu_at : HasDerivAt u (deriv u t) t :=
        ((hu_c2.differentiableOn (by simp) t htI).differentiableAt
          (isOpen_Ioo.mem_nhds htI)).hasDerivAt
      have htdu : HasDerivAt (fun x ↦ x * deriv u x) (deriv (fun x ↦ x * deriv u x) t) t :=
        (differentiableAt_id.mul ((hdu_diff t htI).differentiableAt
          (isOpen_Ioo.mem_nhds htI))).hasDerivAt
      refine (htdu.mul hu_at).congr_deriv ?_
      have h0 := congrArg (· * u t) (hode t htI); dsimp only [f₁, f₂, f₃]; linarith
    have hi_sub (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 R) :
        IntervalIntegrable f volume (a k) (b k) :=
      hf.mono_set (by
        rw [uIcc_of_le hR.le, uIcc_of_le (ha_lt_b k).le]
        exact Icc_subset_Icc (ha_pos k).le (hb_lt k).le)
    have hi1 := hi_sub f₁ hf₁; have hi2 := hi_sub f₂ hf₂; have hi3 := hi_sub f₃ hf₃
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hi3.sub hi2).add (hi1.const_mul β)),
      intervalIntegral.integral_add (hi3.sub hi2) (hi1.const_mul β),
      intervalIntegral.integral_sub hi3 hi2, intervalIntegral.integral_const_mul]
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hb_lim : Tendsto b atTop (𝓝 R) := by simpa [b] using tendsto_const_nhds.sub ha_lim
  have ha_mem k : a k ∈ Icc 0 R := Ioo_subset_Icc_self (hab_Ioo k left_mem_uIcc)
  have hb_mem k : b k ∈ Icc 0 R := Ioo_subset_Icc_self (hab_Ioo k right_mem_uIcc)
  have hbd_end {c : ℕ → ℝ} (hcI : ∀ k, c k ∈ Ioo 0 R)
      (hc0 : Tendsto (fun k ↦ u (c k)) atTop (𝓝 0)) :
      Tendsto (fun k ↦ (c k * deriv u (c k)) * u (c k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa using (hc0.abs.const_mul (R * Cd))))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hcI k).1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hcI k).2.le (hdu_bd _ (hcI k)) (abs_nonneg _) hR.le) (abs_nonneg _)
  have hlhs : Tendsto (fun k ↦
      (b k * deriv u (b k)) * u (b k) - (a k * deriv u (a k)) * u (a k)) atTop (𝓝 0) := by
    have hua : Tendsto (fun k ↦ u (a k)) atTop (𝓝 0) := by
      rw [← hu0]
      exact (hu_c.continuousWithinAt (left_mem_Icc.mpr hR.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_lim
          (Eventually.of_forall ha_mem))
    have hub : Tendsto (fun k ↦ u (b k)) atTop (𝓝 0) := by
      rw [← huR]
      exact (hu_c.continuousWithinAt (right_mem_Icc.mpr hR.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_lim
          (Eventually.of_forall hb_mem))
    simpa using (hbd_end (fun k ↦ hab_Ioo k right_mem_uIcc) hub).sub
      (hbd_end (fun k ↦ hab_Ioo k left_mem_uIcc) hua)
  have hrhs : Tendsto (fun k ↦
      (∫ r in a k..b k, f₃ r) - (∫ r in a k..b k, f₂ r) + β * ∫ r in a k..b k, f₁ r) atTop
      (𝓝 ((∫ r in (0 : ℝ)..R, f₃ r) - (∫ r in (0 : ℝ)..R, f₂ r) +
        β * ∫ r in (0 : ℝ)..R, f₁ r)) :=
    ((tendsto_integral_Icc_endpoints hR hf₃ ha_mem hb_mem ha_lim hb_lim).sub
      (tendsto_integral_Icc_endpoints hR hf₂ ha_mem hb_mem ha_lim hb_lim)).add
      ((tendsto_integral_Icc_endpoints hR hf₁ ha_mem hb_mem ha_lim hb_lim).const_mul β)
  have heq0 := tendsto_nhds_unique (hlhs.congr (fun k ↦ hid k)) hrhs
  change β * ∫ r in (0 : ℝ)..R, f₁ r = (∫ r in (0 : ℝ)..R, f₂ r) - ∫ r in (0 : ℝ)..R, f₃ r
  linarith

/-- Strict interior positivity: any nonnegative classical solution `IsVortexSolution R n V s β u`
with positive beam power `0 < beamPower R u` satisfies `u r > 0` for all $r \in (0, R)$. -/
theorem pos_on_Ioo_of_isVortexSolution_nonneg {R : ℝ} (hR : 0 < R) {n : ℤ} {V : ℝ → ℝ}
    (hV : ContinuousOn V (Icc 0 R)) (s β : ℝ) {u : ℝ → ℝ}
    (hu : IsVortexSolution R n V s β u) (hnn : ∀ r ∈ Ioo 0 R, 0 ≤ u r)
    (hpow : 0 < beamPower R u) :
    ∀ r ∈ Ioo 0 R, 0 < u r := by
  rcases isVortexSolution_iff.mp hu with ⟨hu_c, hu_c2, _, _, hode⟩
  have hex : ∃ r₁ ∈ Ioo 0 R, u r₁ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hP0 : beamPower R u = 0 := by
      rw [beamPower_def, intervalIntegral.integral_of_le hR.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by simp [hnone r hr], mul_zero]
    linarith
  obtain ⟨r₁, hr₁I, hr₁_ne⟩ := hex
  intro r₀ hr₀I
  by_contra hle
  have hu_r₀ : u r₀ = 0 := le_antisymm (not_lt.mp hle) (hnn r₀ hr₀I)
  have hdu_r₀ : deriv u r₀ = 0 := IsLocalMin.deriv_eq_zero <|
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr₀I) fun t ht ↦ hu_r₀ ▸ hnn t ht
  let a : ℝ := min r₀ r₁ / 2
  let b : ℝ := (max r₀ r₁ + R) / 2
  have ha0 : 0 < a := half_pos (lt_min hr₀I.1 hr₁I.1)
  have hbR : b < R := by dsimp only [b]; linarith [max_lt hr₀I.2 hr₁I.2]
  have hr₀_ab : r₀ ∈ Ioo a b :=
    ⟨(half_lt_self (lt_min hr₀I.1 hr₁I.1)).trans_le (min_le_left _ _),
      (le_max_left r₀ r₁).trans_lt (by dsimp only [b]; linarith [max_lt hr₀I.2 hr₁I.2])⟩
  have hr₁_ab : r₁ ∈ Ioo a b :=
    ⟨(half_lt_self (lt_min hr₀I.1 hr₁I.1)).trans_le (min_le_right _ _),
      (le_max_right r₀ r₁).trans_lt (by dsimp only [b]; linarith [max_lt hr₀I.2 hr₁I.2])⟩
  obtain ⟨U₀, hU₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_c
  let U : ℝ := max U₀ 0
  have hU0 : 0 ≤ U := le_max_right _ _
  have hu_bd t (ht : t ∈ Icc 0 R) : |u t| ≤ U :=
    (Real.norm_eq_abs _ ▸ hU₀ t ht).trans (le_max_left _ _)
  let S : ℝ → Set (ℝ × ℝ) := fun _ ↦ {p : ℝ × ℝ | |p.1| ≤ U}
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p ↦
    (p.2 / t, (((n : ℝ) ^ 2 / t - t * (V t - β)) * p.1 - s * t * p.1 ^ 3))
  let K₂ : ℝ := (n : ℝ) ^ 2 / a + R * (potAbsMax V R + |β|) + |s| * R * (3 * U ^ 2)
  have hVmax := potAbsMax_nonneg hR.le hV
  have hK₂ : 0 ≤ K₂ := add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) ha0.le)
    (mul_nonneg hR.le (add_nonneg hVmax (abs_nonneg _)))) (by positivity)
  let K : NNReal := ⟨max (1 / a) K₂, le_trans hK₂ (le_max_right _ _)⟩
  have hLip : ∀ t ∈ Ioo a b, LipschitzOnWith K (v t) (S t) := by
    intro t ht
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro p₁ hp₁ p₂ hp₂
    have htI : t ∈ Icc 0 R := ⟨(ha0.trans ht.1).le, (ht.2.trans hbR).le⟩
    have ht_pos : 0 < t := ha0.trans ht.1
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, show (v t p₁ - v t p₂).1 = (p₁.2 - p₂.2) / t by dsimp [v]; ring,
        abs_div, abs_of_pos ht_pos]
      calc |p₁.2 - p₂.2| / t ≤ |p₁.2 - p₂.2| / a :=
            div_le_div_of_nonneg_left (abs_nonneg _) ha0 ht.1.le
        _ = (1 / a) * ‖p₁.2 - p₂.2‖ := by rw [Real.norm_eq_abs]; ring
        _ ≤ (K : ℝ) * max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ :=
            mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) K.coe_nonneg
    · rw [Real.norm_eq_abs]
      have hdiff : (v t p₁ - v t p₂).2 = ((n : ℝ) ^ 2 / t - t * (V t - β) -
          s * t * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)) * (p₁.1 - p₂.1) := by dsimp [v]; ring
      have hcoef : |(n : ℝ) ^ 2 / t - t * (V t - β) -
            s * t * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)| ≤ K₂ := by
        have hp1 : |p₁.1| ≤ U := hp₁
        have hp2 : |p₂.1| ≤ U := hp₂
        have h1 : |(n : ℝ) ^ 2 / t| ≤ (n : ℝ) ^ 2 / a := by
          rw [abs_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_left (sq_nonneg _) ha0 ht.1.le
        have h2 : |t * (V t - β)| ≤ R * (potAbsMax V R + |β|) := by
          rw [abs_mul, abs_of_pos ht_pos]
          exact mul_le_mul htI.2
            ((abs_sub _ _).trans (add_le_add (abs_le_potAbsMax hV htI) le_rfl))
            (abs_nonneg _) hR.le
        have h3 : |s * t * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)| ≤ |s| * R * (3 * U ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos ht_pos]
          have hpoly : |p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2| ≤ 3 * U ^ 2 := calc
            |p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2|
              ≤ |p₁.1 ^ 2| + |p₁.1 * p₂.1| + |p₂.1 ^ 2| :=
                  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ = |p₁.1| ^ 2 + |p₁.1| * |p₂.1| + |p₂.1| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
            _ ≤ U ^ 2 + U * U + U ^ 2 := by nlinarith [abs_nonneg p₁.1, abs_nonneg p₂.1]
            _ = 3 * U ^ 2 := by ring
          exact mul_le_mul (mul_le_mul_of_nonneg_left htI.2 (abs_nonneg _)) hpoly (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) hR.le)
        calc |(n : ℝ) ^ 2 / t - t * (V t - β) - s * t * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)|
            ≤ |(n : ℝ) ^ 2 / t| + |t * (V t - β)| +
                |s * t * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2)| :=
              (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          _ ≤ K₂ := by dsimp only [K₂]; linarith
      rw [hdiff, abs_mul]
      calc |((n : ℝ) ^ 2 / t - t * (V t - β) -
              s * t * (p₁.1 ^ 2 + p₁.1 * p₂.1 + p₂.1 ^ 2))| * |p₁.1 - p₂.1|
          ≤ K₂ * ‖p₁.1 - p₂.1‖ := by
            rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ ≤ (K : ℝ) * max ‖p₁.1 - p₂.1‖ ‖p₁.2 - p₂.2‖ :=
            mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) K.coe_nonneg
  have hdu_diff : DifferentiableOn ℝ (deriv u) (Ioo 0 R) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 1)).mp hu_c2).2.2.differentiableOn
      (by simp)
  let Y : ℝ → ℝ × ℝ := fun t ↦ (u t, t * deriv u t)
  have hY_sol : ∀ t ∈ Ioo a b, HasDerivAt Y (v t (Y t)) t ∧ Y t ∈ S t := by
    intro t ht
    have htI : t ∈ Ioo 0 R := ⟨ha0.trans ht.1, ht.2.trans hbR⟩
    refine ⟨?_, hu_bd t (Ioo_subset_Icc_self htI)⟩
    have hu_at : HasDerivAt u (deriv u t) t :=
      ((hu_c2.differentiableOn (by simp) t htI).differentiableAt
        (isOpen_Ioo.mem_nhds htI)).hasDerivAt
    have htdu : HasDerivAt (fun x ↦ x * deriv u x) (deriv (fun x ↦ x * deriv u x) t) t :=
      (differentiableAt_id.mul ((hdu_diff t htI).differentiableAt
        (isOpen_Ioo.mem_nhds htI))).hasDerivAt
    refine hasDerivAt_iff_hasFDerivAt.mpr
      ((hu_at.hasFDerivAt.prodMk htdu.hasFDerivAt).congr_fderiv ?_)
    ext
    · simp [v, Y, mul_div_cancel_left₀ _ htI.1.ne']
    · have h0 := hode t htI; simp [v, Y]; linarith
  have h0_sol : ∀ t ∈ Ioo a b, HasDerivAt (fun _ : ℝ ↦ (0 : ℝ × ℝ)) (v t 0) t ∧
      (0 : ℝ × ℝ) ∈ S t :=
    fun t _ ↦ ⟨(hasDerivAt_const t (0 : ℝ × ℝ)).congr_deriv (by ext <;> simp [v]),
      by simp [S, hU0]⟩
  have hY0 : Y r₀ = 0 := by simp [Y, hu_r₀, hdu_r₀]
  have heq := ODE_solution_unique_of_mem_Ioo hLip hr₀_ab hY_sol h0_sol hY0 hr₁_ab
  exact hr₁_ne (congrArg Prod.fst heq)

end Papers.arxiv_1209_1449

end
