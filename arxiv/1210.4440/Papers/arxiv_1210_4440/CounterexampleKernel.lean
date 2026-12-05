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

public import PaperLib.Analysis.Fourier.MultipleFourier.LambdaConvergence
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dirichlet Kernel Bounds and 1D Half-Period Pairing for $\gamma_n = n / \log^2(n + 20)$

This module develops the 1D analytical machinery under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the counterexample convergence analysis of
$\gamma_n := n / \log^2(n + 20)$:

* Monotonicity, decay, and reciprocal comparison bounds for `gammaLog20`.
* Pointwise and $L^1$ estimates for the Dirichlet kernel (`dirichletDenomInv`, `gridPt`,
  `integral_abs_dirichletKernel_head_le`, `integral_abs_dirichletKernel_initial_le`,
  `integral_abs_dirichletKernel_tail_le`).
* Half-period interval families (`IsHalfPeriodFamily`), 1D generalized variation on $[0, \pi]$
  (`BoundedVarOnPi1D`), and the 1D half-period pairing estimate (`abs_intervalIntegral_paired_le`).
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset MeasureTheory MultipleFourier

theorem continuousOn_sum {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {F : ι → X → ℝ} {T : Set X} (hF : ∀ i ∈ s, ContinuousOn (F i) T) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, F i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

theorem intervalIntegral_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ → ℝ} {a b : ℝ} (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, F i x) = ∑ i ∈ s, ∫ x in a..b, F i x := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (F i) volume a b) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, F i x) volume a b ∧
        (∫ x in a..b, ∑ i ∈ t, F i x) = ∑ i ∈ t, ∫ x in a..b, F i x := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert i t hi ih =>
      intro ht; have h1 := ht i (Finset.mem_insert_self i t)
      obtain ⟨h2i, h2e⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
      simp_rw [Finset.sum_insert hi]
      exact ⟨h1.add h2i, (intervalIntegral.integral_add h1 h2i).trans (by rw [h2e])⟩
  exact (hint s hF).2

theorem abs_four_signed_div_le (a b c d g : ℝ) (hg : 0 < g) :
    |(a - b) + (c - d)| / g ≤ |a| / g + |b| / g + |c| / g + |d| / g := by
  have habs : |(a - b) + (c - d)| ≤ |a| + |b| + |c| + |d| := by
    linarith [abs_add_le (a - b) (c - d), abs_sub a b, abs_sub c d]
  simpa [add_div] using div_le_div_of_nonneg_right habs hg.le

/-! ## Part 1: The Weight Sequence $\gamma_n = n / (\log(n + 20))^2$ -/

/-- The counterexample weight sequence $\gamma_n := n / \log^2(n + 20)$. -/
@[expose] def gammaLog20 (n : ℕ) : ℝ := (n : ℝ) / (Real.log ((n : ℝ) + 20)) ^ 2

theorem gammaLog20_def (n : ℕ) :
    gammaLog20 n = (n : ℝ) / (Real.log ((n : ℝ) + 20)) ^ 2 := rfl

theorem two_lt_log_add_twenty (n : ℕ) : 2 < Real.log ((n : ℝ) + 20) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    simpa using inv_le_of_inv_le₀ (by norm_num) h1
  have hexp2 : Real.exp 2 ≤ 16 := by
    rw [show (2 : ℝ) = ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp_half 4).trans (by norm_num)
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith)

theorem gammaLog20_pos {n : ℕ} (hn : 1 ≤ n) : 0 < gammaLog20 n := by
  rw [gammaLog20_def]
  have hlog : 0 < Real.log ((n : ℝ) + 20) := by linarith [two_lt_log_add_twenty n]
  positivity

theorem gammaLog20_mono : Monotone gammaLog20 := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos_nat
  · rw [gammaLog20_def, Nat.cast_zero, zero_div, gammaLog20_def]; positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let t : ℝ := (n : ℝ) / (m : ℝ)
    have ht_ge : 1 ≤ t := (one_le_div hm_pos).mpr (by exact_mod_cast hmn)
    have ht_pos : 0 < t := by positivity
    have hnt : (n : ℝ) = t * (m : ℝ) := (div_mul_cancel₀ _ hm_pos.ne').symm
    have harg : (n : ℝ) + 20 ≤ t * ((m : ℝ) + 20) := by nlinarith
    have hlog_m := two_lt_log_add_twenty m; have hlog_n := two_lt_log_add_twenty n
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hlog_t : Real.log t ≤ Real.log ((m : ℝ) + 20) * (Real.sqrt t - 1) := by
      have hsq : Real.log t = 2 * Real.log (Real.sqrt t) := by
        rw [← Real.log_rpow hsqrt_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.sq_sqrt ht_pos.le]
      have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 :=
        mul_le_mul_of_nonneg_right hlog_m.le (sub_nonneg.mpr (Real.one_le_sqrt.mpr ht_ge))
      linarith
    have hlog_le : Real.log ((n : ℝ) + 20) ≤ Real.sqrt t * Real.log ((m : ℝ) + 20) := by
      have h1 : Real.log ((n : ℝ) + 20) ≤ Real.log t + Real.log ((m : ℝ) + 20) := by
        rw [← Real.log_mul ht_pos.ne' (by positivity)]
        exact Real.log_le_log (by positivity) harg
      nlinarith
    have hlog_sq : (Real.log ((n : ℝ) + 20)) ^ 2 ≤ t * (Real.log ((m : ℝ) + 20)) ^ 2 :=
      (pow_le_pow_left₀ (by linarith) hlog_le 2).trans_eq (by rw [mul_pow, Real.sq_sqrt ht_pos.le])
    rw [gammaLog20_def, gammaLog20_def,
      div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
    exact (mul_le_mul_of_nonneg_left hlog_sq hm_pos.le).trans_eq
      (by rw [← mul_assoc, mul_comm (m : ℝ) t, ← hnt])

theorem gammaLog20_div_antitone :
    AntitoneOn (fun n : ℕ ↦ gammaLog20 n / (n : ℝ)) (Set.Ici 1) := by
  intro m hm n hn hmn; dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Set.mem_Ici.mp hm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Set.mem_Ici.mp hn)
  rw [gammaLog20_def, gammaLog20_def, div_div, div_div, mul_comm _ (m : ℝ),
    mul_comm _ (n : ℝ), ← div_div, ← div_div, div_self hm_pos.ne', div_self hn_pos.ne',
    one_div, one_div]
  have hlog_m : 0 < Real.log ((m : ℝ) + 20) := by linarith [two_lt_log_add_twenty m]
  exact inv_anti₀ (sq_pos_of_pos hlog_m)
    (pow_le_pow_left₀ hlog_m.le (Real.log_le_log (by positivity) (by gcongr)) 2)

theorem tendsto_gammaLog20_div :
    Tendsto (fun n : ℕ ↦ gammaLog20 n / (n : ℝ)) atTop (𝓝 0) := by
  have h_ev : (fun n : ℕ ↦ gammaLog20 n / (n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ ↦ (Real.log ((n : ℝ) + 20)) ^ (-2 : ℤ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log ((n : ℝ) + 20) := by linarith [two_lt_log_add_twenty n]
    rw [gammaLog20_def, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp [hn_pos.ne', hlog_pos.ne']
  rw [tendsto_congr' h_ev]
  exact (tendsto_zpow_atTop_zero (by norm_num : (-2 : ℤ) < 0)).comp
    (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (20 : ℝ)))))

theorem one_div_add_le_inv_log_sq_mul_gamma (J r : ℕ) :
    1 / ((J + 1 + r : ℕ) : ℝ) ≤
      (1 / (Real.log ((J : ℝ) + 20)) ^ 2) * (gammaLog20 (r + 1))⁻¹ := by
  let k := J + 1 + r
  have hlog_J := two_lt_log_add_twenty J; have hlog_k := two_lt_log_add_twenty k
  have hinv_log : 1 / (Real.log ((k : ℝ) + 20)) ^ 2 ≤ 1 / (Real.log ((J : ℝ) + 20)) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith) (Real.log_le_log (by positivity)
        (by exact_mod_cast (by omega : J + 20 ≤ k + 20))) 2)
  have hgam_r := gammaLog20_pos (by omega : 1 ≤ r + 1)
  have hgam_k := gammaLog20_pos (by omega : 1 ≤ k)
  have heq : 1 / (k : ℝ) = (1 / (Real.log ((k : ℝ) + 20)) ^ 2) * (gammaLog20 k)⁻¹ := by
    rw [gammaLog20_def]; have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    field_simp [hk_pos.ne', (by linarith : Real.log ((k : ℝ) + 20) ≠ 0)]
  change 1 / (k : ℝ) ≤ (1 / (Real.log ((J : ℝ) + 20)) ^ 2) * (gammaLog20 (r + 1))⁻¹
  rw [heq]
  exact mul_le_mul hinv_log (inv_anti₀ hgam_r (gammaLog20_mono (by omega : r + 1 ≤ k)))
    (inv_nonneg.mpr hgam_k.le) (by positivity)

/-! ## Part 2: Dirichlet Kernel Bounds and Grid Geometry -/

/-- The reciprocal Dirichlet denominator $(2 \sin(t / 2))^{-1}$ on $(0, \pi]$. -/
def dirichletDenomInv (t : ℝ) : ℝ := (2 * Real.sin (t / 2))⁻¹

theorem dirichletDenomInv_def (t : ℝ) :
    dirichletDenomInv t = (2 * Real.sin (t / 2))⁻¹ := by
  rfl

theorem dirichletDenomInv_pos {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    0 < dirichletDenomInv t :=
  inv_pos.mpr (mul_pos two_pos
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])))

theorem dirichletDenomInv_anti {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t)
    (htpi : t ≤ Real.pi) : dirichletDenomInv t ≤ dirichletDenomInv s := by
  have hsin_s := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < s / 2)
    (by linarith [Real.pi_pos] : s / 2 < Real.pi)
  have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith : -(Real.pi / 2) ≤ s / 2) (by linarith : t / 2 ≤ Real.pi / 2) (by linarith)
  exact inv_anti₀ (by linarith) (by linarith)

theorem dirichletDenomInv_le_three_div {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    dirichletDenomInv t ≤ 3 / t := by
  rw [dirichletDenomInv]
  have hcube := Real.sin_ge_sub_cube (by linarith : 0 ≤ t / 2)
  have htsq : t ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four]
  have hsin_ge : t / 3 ≤ 2 * Real.sin (t / 2) := by
    have h1 : 2 * (t / 2 - (t / 2) ^ 3 / 6) = t * (1 - t ^ 2 / 24) := by ring
    nlinarith
  exact (inv_anti₀ (by positivity) hsin_ge).trans_eq (by ring)

theorem abs_dirichletKernel_le_dirichletDenomInv {N : ℕ} {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) : |dirichletKernel N t| ≤ dirichletDenomInv t := by
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < t / 2)
    (by linarith [Real.pi_pos] : t / 2 < Real.pi)
  rw [dirichletKernel_eq_sin_div N hsin_pos.ne', abs_div, dirichletDenomInv,
    abs_of_pos (by linarith : 0 < 2 * Real.sin (t / 2)), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith)) (Real.abs_sin_le_one _)

theorem abs_dirichletKernel_le_one_of_pi_div_two_le {N : ℕ} {t : ℝ}
    (ht1 : Real.pi / 2 ≤ t) (ht2 : t ≤ Real.pi) : |dirichletKernel N t| ≤ 1 := by
  have hle := abs_dirichletKernel_le_dirichletDenomInv (N := N) (by linarith [Real.pi_pos]) ht2
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4)
    (by linarith : t / 2 ≤ Real.pi / 2) (by linarith : Real.pi / 4 ≤ t / 2)
  rw [Real.sin_pi_div_four] at hsin
  exact hle.trans (inv_le_one_of_one_le₀
    (by linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]))

theorem dirichletKernel_two_pi_sub (N : ℕ) (u : ℝ) :
    dirichletKernel N (2 * Real.pi - u) = dirichletKernel N u := by
  rw [dirichletKernel_def, dirichletKernel_def]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (2 * Real.pi - u) = ((2 * n : ℕ) : ℝ) * Real.pi - (n : ℝ) * u by
    push_cast; ring, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi,
    show (-1 : ℝ) ^ (2 * n) = 1 by rw [pow_mul]; norm_num]
  ring

/-- The Dirichlet kernel grid point $t_k^{(N)} := k \pi / (N + 1/2)$. -/
def gridPt (N k : ℕ) : ℝ := (k : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2))

theorem gridPt_def (N k : ℕ) :
    gridPt N k = (k : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2)) := by
  rfl

theorem gridPt_zero (N : ℕ) : gridPt N 0 = 0 := by simp [gridPt]

theorem gridPt_succ (N k : ℕ) :
    gridPt N (k + 1) = gridPt N k + Real.pi / ((N : ℝ) + 1 / 2) := by
  rw [gridPt, gridPt]; push_cast; ring

theorem gridPt_mono (N : ℕ) : Monotone (gridPt N) := fun _ _ hjk ↦
  mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) (by positivity)

theorem gridPt_le_pi {N k : ℕ} (hk : k ≤ N) : gridPt N k ≤ Real.pi := by
  rw [gridPt]; have hpos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hk_le : (k : ℝ) ≤ (N : ℝ) + 1 / 2 := by linarith [(by exact_mod_cast hk : (k : ℝ) ≤ N)]
  exact (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans_eq (by field_simp [hpos.ne'])

theorem gridPt_odd_add_pos (N J k : ℕ) {u : ℝ} (hu0 : 0 ≤ u) :
    0 < gridPt N (2 * (J + 1 + k) - 1) + u := by
  have h1 : Real.pi / ((N : ℝ) + 1 / 2) ≤ gridPt N (2 * (J + 1 + k) - 1) := by
    simpa [gridPt] using gridPt_mono N (by omega : 1 ≤ 2 * (J + 1 + k) - 1)
  have hpos : 0 < Real.pi / ((N : ℝ) + 1 / 2) := by positivity
  linarith

theorem gridPt_even_add_le_pi (N J k m : ℕ) (hJm : J + m ≤ (N - 1) / 2)
    (hk : k < m) {u : ℝ} (huh : u ≤ Real.pi / ((N : ℝ) + 1 / 2)) :
    gridPt N (2 * (J + 1 + k)) + u ≤ Real.pi := by
  have h1 := (gridPt_succ N (2 * (J + 1 + k))).symm
  linarith [gridPt_le_pi (by omega : 2 * (J + 1 + k) + 1 ≤ N)]

theorem dirichletKernel_step (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N)
    {u : ℝ} (hu0 : 0 ≤ u) (huh : u ≤ Real.pi / ((N : ℝ) + 1 / 2)) :
    dirichletKernel N (gridPt N k + u) =
      (-1 : ℝ) ^ k * Real.sin (((N : ℝ) + 1 / 2) * u) * dirichletDenomInv (gridPt N k + u) := by
  have hpos_den : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hstep_pos : 0 < Real.pi / ((N : ℝ) + 1 / 2) := by positivity
  have ht0 : 0 < gridPt N k + u := by
    have h1 : Real.pi / ((N : ℝ) + 1 / 2) ≤ gridPt N k := by
      simpa [gridPt] using gridPt_mono N hk1
    linarith
  have htpi : gridPt N k + u ≤ Real.pi := by
    have h2 := (gridPt_succ N k).symm; linarith [gridPt_le_pi hkN]
  have hsin_ne : Real.sin ((gridPt N k + u) / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])).ne'
  rw [dirichletKernel_eq_sin_div N hsin_ne, dirichletDenomInv, div_eq_mul_inv]; congr 1
  have harg : ((N : ℝ) + 1 / 2) * (gridPt N k + u) =
      ((N : ℝ) + 1 / 2) * u + (k : ℝ) * Real.pi := by
    rw [gridPt]; field_simp [hpos_den.ne']; ring
  rw [harg, Real.sin_add_nat_mul_pi]

theorem continuous_abs_dirichletKernel (N : ℕ) :
    Continuous (fun t : ℝ ↦ |dirichletKernel N t|) :=
  continuous_abs.comp (continuous_dirichletKernel N)

theorem integral_abs_dirichletKernel_head_le (N : ℕ) :
    ∫ t in (0 : ℝ)..gridPt N 1, |dirichletKernel N t| ≤ 2 * Real.pi := by
  have hle0 : (0 : ℝ) ≤ gridPt N 1 := by
    rw [← gridPt_zero N]; exact gridPt_mono N (Nat.zero_le 1)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hle0
    ((continuous_abs_dirichletKernel N).intervalIntegrable 0 (gridPt N 1))
    (continuous_const.intervalIntegrable 0 (gridPt N 1)) fun t _ ↦ abs_dirichletKernel_le N t
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hpos_den : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hfrac : Real.pi / ((N : ℝ) + 1 / 2) * ((N : ℝ) + 1) ≤ 2 * Real.pi := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos_den]; nlinarith [Real.pi_pos]
  exact hmono.trans ((by simp [gridPt] : gridPt N 1 * ((N : ℝ) + 1) =
    Real.pi / ((N : ℝ) + 1 / 2) * ((N : ℝ) + 1)).trans_le hfrac)

theorem integral_abs_dirichletKernel_initial_le (N J : ℕ) (hJN : 2 * J + 1 ≤ N) :
    ∫ t in (0 : ℝ)..gridPt N (2 * J + 1), |dirichletKernel N t| ≤
      2 * Real.pi + 6 * Real.log ((J : ℝ) + 20) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · have hlog : 0 ≤ Real.log ((0 : ℕ) + 20 : ℝ) := by linarith [two_lt_log_add_twenty 0]
    simp only [Nat.mul_zero, zero_add, CharP.cast_eq_zero] at hlog ⊢
    linarith [integral_abs_dirichletKernel_head_le N]
  · have h1_le : gridPt N 1 ≤ gridPt N (2 * J + 1) := gridPt_mono N (by omega)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((continuous_abs_dirichletKernel N).intervalIntegrable 0 (gridPt N 1))
      ((continuous_abs_dirichletKernel N).intervalIntegrable (gridPt N 1)
        (gridPt N (2 * J + 1)))).symm
    have h1_pos : 0 < gridPt N 1 := by rw [gridPt, Nat.cast_one, one_mul]; positivity
    have h2_pos : 0 < gridPt N (2 * J + 1) := lt_of_lt_of_le h1_pos h1_le
    have hpi_le : gridPt N (2 * J + 1) ≤ Real.pi := gridPt_le_pi hJN
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ 3 * t⁻¹) volume
        (gridPt N 1) (gridPt N (2 * J + 1)) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le h1_le]
      exact continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ by linarith [ht.1])
    have htail := intervalIntegral.integral_mono_on (μ := volume) h1_le
      ((continuous_abs_dirichletKernel N).intervalIntegrable (gridPt N 1) (gridPt N (2 * J + 1)))
      hint_inv fun t ht ↦
        (abs_dirichletKernel_le_dirichletDenomInv (lt_of_lt_of_le h1_pos ht.1)
          (ht.2.trans hpi_le)).trans ((dirichletDenomInv_le_three_div
            (lt_of_lt_of_le h1_pos ht.1) (ht.2.trans hpi_le)).trans_eq (div_eq_mul_inv _ _))
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h1_pos h2_pos,
      show gridPt N (2 * J + 1) / gridPt N 1 = ((2 * J + 1 : ℕ) : ℝ) by
        rw [gridPt, gridPt, Nat.cast_one, one_mul]
        field_simp [(by positivity : Real.pi / ((N : ℝ) + 1 / 2) ≠ 0)]] at htail
    have hlog_le : Real.log (((2 * J + 1 : ℕ) : ℝ)) ≤ 2 * Real.log ((J : ℝ) + 20) := by
      rw [show (2 : ℝ) * Real.log ((J : ℝ) + 20) = Real.log (((J : ℝ) + 20) ^ 2) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by push_cast; nlinarith)
    linarith [integral_abs_dirichletKernel_head_le N]

theorem integral_abs_dirichletKernel_tail_le (N : ℕ) (hN : 4 ≤ N) :
    ∫ t in gridPt N (2 * ((N - 1) / 2) + 1)..Real.pi, |dirichletKernel N t| ≤
      2 * (Real.pi / ((N : ℝ) + 1 / 2)) := by
  let M : ℕ := (N - 1) / 2
  have h_le_pi : gridPt N (2 * M + 1) ≤ Real.pi := gridPt_le_pi (by omega)
  have hpos_den : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hpi2_le : Real.pi / 2 ≤ gridPt N (2 * M + 1) := by
    rw [gridPt, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hcast : (N : ℝ) + 1 / 2 ≤ 2 * ((2 * M + 1 : ℕ) : ℝ) := by
      have : ((N + 1 : ℕ) : ℝ) ≤ ((2 * (2 * M + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N + 1 ≤ 2 * (2 * M + 1))
      push_cast at this ⊢; linarith
    have hpi_eq : Real.pi = ((N : ℝ) + 1 / 2) * (Real.pi / ((N : ℝ) + 1 / 2)) := by
      field_simp [hpos_den.ne']
    nlinarith [show 0 ≤ Real.pi / ((N : ℝ) + 1 / 2) by positivity]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) h_le_pi
    ((continuous_abs_dirichletKernel N).intervalIntegrable (gridPt N (2 * M + 1)) Real.pi)
    (continuous_const.intervalIntegrable (gridPt N (2 * M + 1)) Real.pi)
    fun t ht ↦ abs_dirichletKernel_le_one_of_pi_div_two_le (hpi2_le.trans ht.1) ht.2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
  have hcast : (N : ℝ) + 1 / 2 - ((2 * M + 1 : ℕ) : ℝ) ≤ 2 := by
    have : (N : ℝ) ≤ ((2 * M + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * M + 2)
    push_cast at this ⊢; linarith
  have hdiff : Real.pi - gridPt N (2 * M + 1) ≤ 2 * (Real.pi / ((N : ℝ) + 1 / 2)) := by
    rw [gridPt, show Real.pi - ((2 * M + 1 : ℕ) : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2)) =
      ((N : ℝ) + 1 / 2 - ((2 * M + 1 : ℕ) : ℝ)) * (Real.pi / ((N : ℝ) + 1 / 2)) by
      field_simp [hpos_den.ne']]
    exact mul_le_mul_of_nonneg_right hcast (by positivity)
  exact hmono.trans hdiff

/-! ## Part 3: 1D Half-Period Pairing and Variation Bounds -/

/-- A finite family of pairwise interior-disjoint subintervals $[a_k, b_k] \subseteq [0, \pi]$
with $a_k < b_k$. -/
def IsHalfPeriodFamily (m : ℕ) (a b : Fin m → ℝ) : Prop :=
  (∀ k : Fin m, 0 ≤ a k ∧ a k < b k ∧ b k ≤ Real.pi) ∧
    Pairwise fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))

theorem isHalfPeriodFamily_def (m : ℕ) (a b : Fin m → ℝ) :
    IsHalfPeriodFamily m a b ↔
      (∀ k : Fin m, 0 ≤ a k ∧ a k < b k ∧ b k ≤ Real.pi) ∧
        Pairwise fun i j ↦ Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)) := by
  rfl

/-- Boundedness of the 1D $\Gamma$-variation of $\varphi$ over all nonoverlapping families in
$[0, \pi]$ by $V$. -/
def BoundedVarOnPi1D (φ : ℝ → ℝ) (V : ℝ) : Prop :=
  ∀ (m : ℕ) (a b : Fin m → ℝ), IsHalfPeriodFamily m a b →
    (∑ k : Fin m, |φ (b k) - φ (a k)| / gammaLog20 (k.val + 1)) ≤ V

theorem boundedVarOnPi1D_def (φ : ℝ → ℝ) (V : ℝ) :
    BoundedVarOnPi1D φ V ↔
      ∀ (m : ℕ) (a b : Fin m → ℝ), IsHalfPeriodFamily m a b →
        (∑ k : Fin m, |φ (b k) - φ (a k)| / gammaLog20 (k.val + 1)) ≤ V := by
  rfl

theorem intervalIntegral_swap_of_continuousOn {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y := by
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Set.uIoc_of_le hab, Set.uIoc_of_le hcd]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le hcd, ← Set.uIoc_of_le hcd]
  exact MeasureTheory.intervalIntegral_integral_swap hint

theorem continuousOn_dirichletDenomInv_shift (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N) :
    ContinuousOn (fun u : ℝ ↦ dirichletDenomInv (gridPt N k + u))
      (Set.Icc 0 (Real.pi / ((N : ℝ) + 1 / 2))) := by
  refine ContinuousOn.inv₀ ((continuous_const.mul (Real.continuous_sin.comp
    ((continuous_const.add continuous_id).div_const 2))).continuousOn) fun u hu ↦ ?_
  have hstep_pos : 0 < Real.pi / ((N : ℝ) + 1 / 2) := by positivity
  have ht0 : 0 < gridPt N k + u := by
    have h1 : Real.pi / ((N : ℝ) + 1 / 2) ≤ gridPt N k := by
      simpa [gridPt] using gridPt_mono N hk1
    linarith [hu.1]
  have htpi : gridPt N k + u ≤ Real.pi := by
    have h2 := (gridPt_succ N k).symm; linarith [hu.2, gridPt_le_pi hkN]
  linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (gridPt N k + u) / 2)
    (by linarith [Real.pi_pos] : (gridPt N k + u) / 2 < Real.pi)]

/-- The paired half-period integrand term for $\varphi$ at grid index $J + 1 + r$ and shift $u$. -/
def pairedTerm1D (φ : ℝ → ℝ) (N J r : ℕ) (u : ℝ) : ℝ :=
  φ (gridPt N (2 * (J + 1 + r)) + u) * dirichletDenomInv (gridPt N (2 * (J + 1 + r)) + u) -
  φ (gridPt N (2 * (J + 1 + r) - 1) + u) *
    dirichletDenomInv (gridPt N (2 * (J + 1 + r) - 1) + u)

theorem pairedTerm1D_def (φ : ℝ → ℝ) (N J r : ℕ) (u : ℝ) :
    pairedTerm1D φ N J r u =
      φ (gridPt N (2 * (J + 1 + r)) + u) * dirichletDenomInv (gridPt N (2 * (J + 1 + r)) + u) -
      φ (gridPt N (2 * (J + 1 + r) - 1) + u) *
        dirichletDenomInv (gridPt N (2 * (J + 1 + r) - 1) + u) := by
  rfl

theorem continuousOn_pairedTerm1D (φ : ℝ → ℝ) (hφ : Continuous φ)
    (N J r : ℕ) (hr : J + 1 + r ≤ (N - 1) / 2) :
    ContinuousOn (pairedTerm1D φ N J r) (Set.Icc 0 (Real.pi / ((N : ℝ) + 1 / 2))) :=
  ((hφ.comp (continuous_const.add continuous_id)).continuousOn.mul
      (continuousOn_dirichletDenomInv_shift N (2 * (J + 1 + r)) (by omega) (by omega))).sub
    ((hφ.comp (continuous_const.add continuous_id)).continuousOn.mul
      (continuousOn_dirichletDenomInv_shift N (2 * (J + 1 + r) - 1) (by omega) (by omega)))

private theorem integral_grid_subinterval_eq (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N)
    (φ : ℝ → ℝ) :
    (∫ t in gridPt N k..gridPt N (k + 1), φ t * dirichletKernel N t) =
      ∫ u in (0 : ℝ)..(Real.pi / ((N : ℝ) + 1 / 2)),
        (-1 : ℝ) ^ k * Real.sin (((N : ℝ) + 1 / 2) * u) *
          (φ (gridPt N k + u) * dirichletDenomInv (gridPt N k + u)) := by
  let h := Real.pi / ((N : ℝ) + 1 / 2)
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun t ↦ φ t * dirichletKernel N t) (gridPt N k) (a := 0) (b := h)
  rw [zero_add, add_comm h (gridPt N k), ← gridPt_succ] at hcomp
  rw [← hcomp]; refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (by positivity)] at hu
  rw [add_comm u (gridPt N k), dirichletKernel_step N k hk1 hkN hu.1 hu.2]; ring

theorem intervalIntegral_paired_eq (N J : ℕ) (hN : 1 ≤ N)
    (hJM : J ≤ (N - 1) / 2) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ t in gridPt N (2 * J + 1)..gridPt N (2 * ((N - 1) / 2) + 1),
      φ t * dirichletKernel N t =
    ∫ u in (0 : ℝ)..(Real.pi / ((N : ℝ) + 1 / 2)),
      Real.sin (((N : ℝ) + 1 / 2) * u) *
        ∑ r ∈ Finset.range ((N - 1) / 2 - J), pairedTerm1D φ N J r u := by
  let M := (N - 1) / 2; let h := Real.pi / ((N : ℝ) + 1 / 2)
  have hh_nonneg : 0 ≤ h := by positivity
  have hcont_prod : Continuous (fun t : ℝ ↦ φ t * dirichletKernel N t) :=
    hφ.mul (continuous_dirichletKernel N)
  let endPt : ℕ → ℝ := fun r ↦ gridPt N (2 * (J + r) + 1)
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := endPt)
    (n := M - J) (fun _ _ ↦ hcont_prod.intervalIntegrable _ _)
  rw [show endPt 0 = gridPt N (2 * J + 1) by simp [endPt],
    show endPt (M - J) = gridPt N (2 * M + 1) by dsimp [endPt]; congr 2; omega] at hadj
  have hterm_int : ∀ r ∈ Finset.range (M - J),
      IntervalIntegrable (fun u : ℝ ↦ Real.sin (((N : ℝ) + 1 / 2) * u) * pairedTerm1D φ N J r u)
        volume 0 h := fun r hr ↦ by
    have hr_lt : r < M - J := Finset.mem_range.mp hr
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hh_nonneg]
    exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_pairedTerm1D φ hφ N J r (by omega))
  have hpair : ∀ r ∈ Finset.range (M - J),
      (∫ t in endPt r..endPt (r + 1), φ t * dirichletKernel N t) =
      ∫ u in (0 : ℝ)..h, Real.sin (((N : ℝ) + 1 / 2) * u) * pairedTerm1D φ N J r u := by
    intro r hr; have hr_lt : r < M - J := Finset.mem_range.mp hr; let p : ℕ := J + 1 + r
    have h_e1 : endPt r = gridPt N (2 * p - 1) := by dsimp [endPt, p]; congr 1; omega
    have h_e2 : gridPt N ((2 * p - 1) + 1) = gridPt N (2 * p) := by congr 1; omega
    have h_e3 : endPt (r + 1) = gridPt N (2 * p + 1) := by dsimp [endPt, p]; congr 1; omega
    rw [h_e1, h_e3]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_prod.intervalIntegrable (gridPt N (2 * p - 1)) (gridPt N (2 * p)))
      (hcont_prod.intervalIntegrable (gridPt N (2 * p)) (gridPt N (2 * p + 1)))).symm
    have hint1 := integral_grid_subinterval_eq N (2 * p - 1) (by omega) (by omega) φ
    rw [h_e2] at hint1
    have hint2 := integral_grid_subinterval_eq N (2 * p) (by omega) (by omega) φ
    have hi_sub : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ N →
        IntervalIntegrable (fun u : ℝ ↦ (-1 : ℝ) ^ k * Real.sin (((N : ℝ) + 1 / 2) * u) *
          (φ (gridPt N k + u) * dirichletDenomInv (gridPt N k + u))) volume 0 h := by
      intro k hk1 hkN; refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hh_nonneg]
      exact (continuousOn_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((hφ.comp (continuous_const.add continuous_id)).continuousOn.mul
          (continuousOn_dirichletDenomInv_shift N k hk1 hkN))
    rw [hsplit, hint1, hint2, add_comm,
      ← intervalIntegral.integral_add (hi_sub (2 * p) (by omega) (by omega))
        (hi_sub (2 * p - 1) (by omega) (by omega))]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hm1 : (-1 : ℝ) ^ (2 * p - 1) = -1 := by
      rw [show 2 * p - 1 = 2 * (p - 1) + 1 by omega, pow_add, pow_mul]; norm_num
    have hp1 : (-1 : ℝ) ^ (2 * p) = 1 := by rw [pow_mul]; norm_num
    dsimp [pairedTerm1D]; rw [hm1, hp1]; ring
  change ∫ t in gridPt N (2 * J + 1)..gridPt N (2 * M + 1), φ t * dirichletKernel N t =
    ∫ u in (0 : ℝ)..h, Real.sin (((N : ℝ) + 1 / 2) * u) * ∑ r ∈ Finset.range (M - J), _
  rw [← hadj, Finset.sum_congr rfl hpair, ← intervalIntegral_sum (Finset.range (M - J)) hterm_int]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [Finset.mul_sum]

theorem sum_mul_dirichletDenomInv_le (N J m : ℕ) (hN : 1 ≤ N)
    (hJm : J + m ≤ (N - 1) / 2) {u : ℝ}
    (hu0 : 0 ≤ u) (huh : u ≤ Real.pi / ((N : ℝ) + 1 / 2))
    (w : Fin m → ℝ) (hw : ∀ k : Fin m, 0 ≤ w k) :
    (∑ k : Fin m, w k * dirichletDenomInv (gridPt N (2 * (J + 1 + k.val)) + u)) ≤
      (3 / ((Real.pi / ((N : ℝ) + 1 / 2)) * (Real.log ((J : ℝ) + 20)) ^ 2)) *
        ∑ k : Fin m, w k / gammaLog20 (k.val + 1) := by
  let h : ℝ := Real.pi / ((N : ℝ) + 1 / 2); have hh_pos : 0 < h := by positivity
  have hlog_pos : 0 < Real.log ((J : ℝ) + 20) := by linarith [two_lt_log_add_twenty J]
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  let b : ℝ := gridPt N (2 * (J + 1 + k.val)) + u
  have hb_pi : b ≤ Real.pi := gridPt_even_add_le_pi N J k.val m hJm k.isLt huh
  have hidx_pos : (0 : ℝ) < ((J + 1 + k.val : ℕ) : ℝ) * h := by positivity
  have hb_ge : ((J + 1 + k.val : ℕ) : ℝ) * h ≤ b :=
    (le_add_of_nonneg_right hu0).trans' (gridPt_mono N (by omega : J + 1 + k.val ≤ _))
  have hinv_b : dirichletDenomInv b ≤ (3 / h) * (1 / ((J + 1 + k.val : ℕ) : ℝ)) :=
    (dirichletDenomInv_le_three_div (lt_of_lt_of_le hidx_pos hb_ge) hb_pi).trans
      ((div_le_div_of_nonneg_left (by norm_num) hidx_pos hb_ge).trans_eq (by ring))
  have hden_le : dirichletDenomInv b ≤
      (3 / (h * (Real.log ((J : ℝ) + 20)) ^ 2)) * (gammaLog20 (k.val + 1))⁻¹ :=
    hinv_b.trans ((mul_le_mul_of_nonneg_left
      (one_div_add_le_inv_log_sq_mul_gamma J k.val) (by positivity)).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left hden_le (hw k)).trans_eq (by rw [div_eq_mul_inv]; ring)

theorem sum_delta_dirichletDenomInv_le (N J m : ℕ) (hN : 1 ≤ N)
    (hJm : J + m ≤ (N - 1) / 2) {u : ℝ}
    (hu0 : 0 ≤ u) (huh : u ≤ Real.pi / ((N : ℝ) + 1 / 2)) :
    (∑ k : Fin m,
      (dirichletDenomInv (gridPt N (2 * (J + 1 + k.val) - 1) + u) -
        dirichletDenomInv (gridPt N (2 * (J + 1 + k.val)) + u))) ≤
      3 / (((2 * J + 1 : ℕ) : ℝ) * (Real.pi / ((N : ℝ) + 1 / 2))) := by
  let h : ℝ := Real.pi / ((N : ℝ) + 1 / 2); have hh_pos : 0 < h := by positivity
  rw [Fin.sum_univ_eq_sum_range (fun r ↦
    dirichletDenomInv (gridPt N (2 * (J + 1 + r) - 1) + u) -
      dirichletDenomInv (gridPt N (2 * (J + 1 + r)) + u)) m]
  let c : ℕ → ℝ := fun r ↦
    if r < m then dirichletDenomInv (gridPt N (2 * (J + 1 + r) - 1) + u) else 0
  have hstep : ∀ r ∈ Finset.range m,
      dirichletDenomInv (gridPt N (2 * (J + 1 + r) - 1) + u) -
        dirichletDenomInv (gridPt N (2 * (J + 1 + r)) + u) ≤ c r - c (r + 1) := by
    intro r hr_mem; have hr : r < m := Finset.mem_range.mp hr_mem; simp only [c, hr, ↓reduceIte]
    have hb_pos : 0 < gridPt N (2 * (J + 1 + r)) + u :=
      lt_of_lt_of_le (gridPt_odd_add_pos N J r hu0)
        (add_le_add_left (gridPt_mono N (by omega)) u)
    have hb_pi : gridPt N (2 * (J + 1 + r)) + u ≤ Real.pi :=
      gridPt_even_add_le_pi N J r m hJm hr huh
    by_cases hr1 : r + 1 < m
    · simp only [hr1, ↓reduceIte]
      have ha_pi : gridPt N (2 * (J + 1 + (r + 1)) - 1) + u ≤ Real.pi := by
        have h1 : gridPt N (2 * (J + 1 + (r + 1)) - 1) + h =
            gridPt N (2 * (J + 1 + (r + 1))) := by
          rw [← gridPt_succ,
            show (2 * (J + 1 + (r + 1)) - 1) + 1 = 2 * (J + 1 + (r + 1)) by omega]
        linarith [gridPt_le_pi (by omega : 2 * (J + 1 + (r + 1)) ≤ N)]
      linarith [dirichletDenomInv_anti hb_pos
        (add_le_add_left (gridPt_mono N
          (by omega : 2 * (J + 1 + r) ≤ 2 * (J + 1 + (r + 1)) - 1)) u)
        ha_pi]
    · simp only [hr1, ↓reduceIte, sub_zero]; linarith [dirichletDenomInv_pos hb_pos hb_pi]
  have hsum_le := (Finset.sum_le_sum hstep).trans (Finset.sum_range_sub' c m).le
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [sub_self] at hsum_le; exact hsum_le.trans (by positivity)
  · have hcm : c m = 0 := by simp [c]
    have hc0 : c 0 = dirichletDenomInv (gridPt N (2 * J + 1) + u) := by
      simp [c, hm_pos, show 2 * (J + 1 + 0) - 1 = 2 * J + 1 by omega]
    rw [hcm, sub_zero, hc0] at hsum_le
    have ha0_pos : 0 < gridPt N (2 * J + 1) := by
      simpa [show 2 * (J + 1 + 0) - 1 = 2 * J + 1 by omega] using
        gridPt_odd_add_pos N J 0 le_rfl
    have ha0_pi : gridPt N (2 * J + 1) + u ≤ Real.pi := by
      have h1 := (gridPt_succ N (2 * J + 1)).symm
      linarith [gridPt_le_pi (by omega : 2 * J + 2 ≤ N)]
    have hanti := dirichletDenomInv_anti ha0_pos (by linarith) ha0_pi
    have hthree := dirichletDenomInv_le_three_div ha0_pos (gridPt_le_pi (by omega : 2 * J + 1 ≤ N))
    change _ ≤ 3 / gridPt N (2 * J + 1); linarith

theorem halfPeriodGrid_intervalFamily (N J m : ℕ) (hN : 1 ≤ N)
    (hJm : J + m ≤ (N - 1) / 2) {u : ℝ}
    (hu0 : 0 ≤ u) (huh : u ≤ Real.pi / ((N : ℝ) + 1 / 2)) :
    IsHalfPeriodFamily m
      (fun k : Fin m ↦ gridPt N (2 * (J + 1 + k.val) - 1) + u)
      (fun k : Fin m ↦ gridPt N (2 * (J + 1 + k.val)) + u) := by
  let h : ℝ := Real.pi / ((N : ℝ) + 1 / 2); have hh_pos : 0 < h := by positivity
  refine ⟨fun k ↦ ⟨add_nonneg (by rw [← gridPt_zero N]; exact gridPt_mono N (Nat.zero_le _)) hu0,
      ?_, gridPt_even_add_le_pi N J k.val m hJm k.isLt huh⟩, fun i j hij ↦ ?_⟩
  · have hsucc : gridPt N (2 * (J + 1 + k.val)) = gridPt N (2 * (J + 1 + k.val) - 1) + h := by
      rw [← gridPt_succ, show (2 * (J + 1 + k.val) - 1) + 1 = 2 * (J + 1 + k.val) by omega]
    linarith
  · dsimp only; rw [Set.disjoint_left]; intro x hxi hxj; simp only [Set.mem_Ioo] at hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · linarith [gridPt_mono N (by omega : 2 * (J + 1 + i.val) ≤ 2 * (J + 1 + j.val) - 1)]
    · linarith [gridPt_mono N (by omega : 2 * (J + 1 + j.val) ≤ 2 * (J + 1 + i.val) - 1)]

theorem abs_intervalIntegral_paired_le (N J : ℕ) (hN : 1 ≤ N)
    (hJM : J ≤ (N - 1) / 2) {φ : ℝ → ℝ} (hφ : Continuous φ)
    {Mφ Vφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hbound : ∀ x ∈ Set.Icc 0 Real.pi, |φ x| ≤ Mφ) (hvar : BoundedVarOnPi1D φ Vφ) :
    |∫ t in gridPt N (2 * J + 1)..gridPt N (2 * ((N - 1) / 2) + 1),
      φ t * dirichletKernel N t| ≤
      (3 / (Real.log ((J : ℝ) + 20)) ^ 2) * Vφ + (3 / ((2 * J + 1 : ℕ) : ℝ)) * Mφ := by
  let M := (N - 1) / 2; let m := M - J; have hJm : J + m ≤ (N - 1) / 2 := by omega
  let h := Real.pi / ((N : ℝ) + 1 / 2); have hh_pos : 0 < h := by positivity
  rw [intervalIntegral_paired_eq N J hN hJM hφ]
  refine (intervalIntegral.abs_integral_le_integral_abs hh_pos.le).trans ?_
  let S1 : ℝ → ℝ := fun u ↦ ∑ r ∈ Finset.range m, pairedTerm1D φ N J r u
  let C : ℝ := (3 / (h * (Real.log ((J : ℝ) + 20)) ^ 2)) * Vφ +
    (3 / (((2 * J + 1 : ℕ) : ℝ) * h)) * Mφ
  have hint_abs : IntervalIntegrable
      (fun u : ℝ ↦ |Real.sin (((N : ℝ) + 1 / 2) * u) * S1 u|) volume 0 h := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hh_pos.le]
    exact ContinuousOn.abs ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_sum (Finset.range m) fun r hr ↦
        continuousOn_pairedTerm1D φ hφ N J r (by have := Finset.mem_range.mp hr; omega)))
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hh_pos.le hint_abs
    (continuous_const.intervalIntegrable 0 h) fun u hu ↦ by
      let a : Fin m → ℝ := fun k ↦ gridPt N (2 * (J + 1 + k.val) - 1) + u
      let b : Fin m → ℝ := fun k ↦ gridPt N (2 * (J + 1 + k.val)) + u
      have hfam := halfPeriodGrid_intervalFamily N J m hN hJm hu.1 hu.2
      have hterm : ∀ k : Fin m, |pairedTerm1D φ N J k.val u| ≤
          |φ (b k) - φ (a k)| * dirichletDenomInv (b k) +
            Mφ * (dirichletDenomInv (a k) - dirichletDenomInv (b k)) := fun k ↦ by
        have hk := hfam.1 k
        have hKb := dirichletDenomInv_pos (hk.1.trans_lt hk.2.1) hk.2.2
        have hΔK := sub_nonneg.mpr
          (dirichletDenomInv_anti (gridPt_odd_add_pos N J k.val hu.1) hk.2.1.le hk.2.2)
        rw [show pairedTerm1D φ N J k.val u = (φ (b k) - φ (a k)) * dirichletDenomInv (b k) -
          φ (a k) * (dirichletDenomInv (a k) - dirichletDenomInv (b k)) by
          dsimp [pairedTerm1D, a, b]; ring]
        have h1 := abs_sub ((φ (b k) - φ (a k)) * dirichletDenomInv (b k))
          (φ (a k) * (dirichletDenomInv (a k) - dirichletDenomInv (b k)))
        rw [abs_mul, abs_mul, abs_of_pos hKb, abs_of_nonneg hΔK] at h1
        linarith [mul_le_mul_of_nonneg_right (hbound (a k) ⟨hk.1, hk.2.1.le.trans hk.2.2⟩) hΔK]
      have h1 := (sum_mul_dirichletDenomInv_le N J m hN hJm hu.1 hu.2
        (fun k ↦ |φ (b k) - φ (a k)|) (fun _ ↦ abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hvar m a b hfam) (by positivity))
      have h2 : (∑ k : Fin m, Mφ * (dirichletDenomInv (a k) - dirichletDenomInv (b k))) ≤
          (3 / (((2 * J + 1 : ℕ) : ℝ) * h)) * Mφ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left
          (sum_delta_dirichletDenomInv_le N J m hN hJm hu.1 hu.2) hMφ).trans_eq (by ring)
      have hsum_le : |S1 u| ≤ C := by
        rw [show S1 u = ∑ k : Fin m, pairedTerm1D φ N J k.val u from
          (Fin.sum_univ_eq_sum_range (fun r ↦ pairedTerm1D φ N J r u) m).symm]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_)
        rw [Finset.sum_add_distrib]; exact add_le_add h1 h2
      rw [abs_mul]
      exact (mul_le_mul (Real.abs_sin_le_one _) hsum_le (abs_nonneg _) zero_le_one).trans_eq
        (one_mul C)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  have hC_eq : h * C =
      (3 / (Real.log ((J : ℝ) + 20)) ^ 2) * Vφ + (3 / ((2 * J + 1 : ℕ) : ℝ)) * Mφ := by
    dsimp [C]; have h2J : ((2 * J + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hlog : Real.log ((J : ℝ) + 20) ≠ 0 := by linarith [two_lt_log_add_twenty J]
    field_simp [hh_pos.ne', h2J, hlog]
  linarith

end Papers.arxiv_1210_4440

end
end
