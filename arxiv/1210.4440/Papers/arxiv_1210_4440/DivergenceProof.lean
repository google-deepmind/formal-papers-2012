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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_1210_4440.Defs
public import Papers.arxiv_1210_4440.DivergenceNormBound
public import Papers.arxiv_1210_4440.DivergenceSpace
public import Papers.arxiv_1210_4440.DivergenceTestFunction
public import Papers.arxiv_1210_4440.FourierDivergence
public import Papers.arxiv_1210_4440.LambdaConvergenceResults
public import Papers.arxiv_1210_4440.MuVariationMajorants
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Order.Monotone.Basic

/-!
# Repaired Theorem 3(b), Corollary 2(b), and Corollary 3 for $PBV_\Lambda(T^d)$

This module proves the divergence half of Theorem 3 (`main.tex`, lines 541–670), Corollary 2(b)
(`main.tex`, lines 681–686), and Corollary 3 (`main.tex`, lines 690–694) for U. Goginava and
A. Sahakian, *"On the convergence of multiple Fourier series of functions of bounded partial
generalized variation"* (`arXiv:1210.4440v1`):

* `IsQuasiAntitoneDivId` (and `IsQuasiAntitoneDivId.of_antitoneOn`): the sharp quasi-decreasing
  condition $\lambda_m / m \le C (\lambda_i / i)$ ($1 \le i \le m$) repairing the implicit
  monotonicity step at `main.tex`, line 633.
* `ineq3_rectFourierPartialSum_lower_bound`: the cubic Fourier partial-sum lower bound
  (`main.tex`, lines 630–663).
* `theorem_3_b_repaired`, `theorem_3_b_of_antitone`, and
  `theorem_3_b_not_isClassOfConvergence_repaired`: Banach–Steinhaus divergence at $0$ under
  standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
* `corollary_3_repaired` and `corollary_3_of_antitone`: $PBV_\Lambda \not\subseteq CV_H$ via
  Bakhvalov's theorem (`theorem_B`).
* `corollary_2_b`, `exists_properLambdaSeq_log_pow`, `nonvacuity_theorem_3_b_repaired`, and
  `isClassOfConvergence_pbvLambda_one_log_pow_zero`: the critical logarithmic boundary
  $\lambda_n = n / \log^{d-1} n$ for $d \ge 2$ under standard Lean axioms only, contrasted with
  the $d = 1$ convergence boundary via `theorem_WS`.
-/

public section
noncomputable section

namespace Papers.arxiv_1210_4440

open Set Filter Topology BigOperators Finset MeasureTheory LambdaVariation MultipleFourier

/-! ### Part 1: Quasi-Antitonicity of $\lambda_n / n$ and Weight Lower Bound -/

/-- Quasi-decreasing condition on $\lambda_n / n$: there exists $C > 0$ such that
$\lambda_m / m \le C (\lambda_i / i)$ for all $1 \le i \le m$ (repairing the implicit monotonicity
step in `main.tex`, line 633). -/
def IsQuasiAntitoneDivId (Λ : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ⦃i m : ℕ⦄, 1 ≤ i → i ≤ m → Λ m / (m : ℝ) ≤ C * (Λ i / (i : ℝ))

/-- Definitional characterization of `IsQuasiAntitoneDivId`. -/
theorem isQuasiAntitoneDivId_def (Λ : ℕ → ℝ) :
    IsQuasiAntitoneDivId Λ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ ⦃i m : ℕ⦄, 1 ≤ i → i ≤ m → Λ m / (m : ℝ) ≤ C * (Λ i / (i : ℝ)) :=
  Iff.rfl

/-- Any sequence $\Lambda$ for which $n \mapsto \lambda_n / n$ is antitone on $\{n \ge 1\}$
satisfies `IsQuasiAntitoneDivId`. -/
theorem IsQuasiAntitoneDivId.of_antitoneOn {Λ : ℕ → ℝ}
    (hΛ : AntitoneOn (fun n : ℕ ↦ Λ n / (n : ℝ)) (Set.Ici 1)) :
    IsQuasiAntitoneDivId Λ :=
  ⟨1, one_pos, fun i m hi him ↦ by
    simpa only [one_mul] using hΛ (Set.mem_Ici.mpr hi) (Set.mem_Ici.mpr (hi.trans him)) him⟩

private theorem div_flip_le {a b c d C : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (h : a / b ≤ C * (c / d)) : d / c ≤ C * (b / a) := by
  have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ b * d / (a * c) by positivity)
  calc d / c = (a / b) * (b * d / (a * c)) := by field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
    _ ≤ C * (c / d) * (b * d / (a * c)) := hmul
    _ = C * (b / a) := by field_simp [ha.ne', hb.ne', hc.ne', hd.ne']

private theorem one_le_two_mul_log {j : ℕ} (hj : 2 ≤ j) : (1 : ℝ) ≤ 2 * Real.log (j : ℝ) := by
  have h1 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr (by simpa using inv_le_of_inv_le₀ (by norm_num) h1)
  have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  linarith [Real.log_le_log (by norm_num) hj2]

private theorem testWeight_mul_log_ge {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hq : IsQuasiAntitoneDivId Λ) {δ : ℝ} (hδ : 1 < δ)
    (hbigO : (fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ))) :
    ∃ c > 0, ∃ J₀ ≥ 2, ∀ j ≥ J₀, c * (Λ j / (j : ℝ)) ≤ testWeight Λ δ j * Real.log (j : ℝ) := by
  rcases hq with ⟨C₁, hC₁_pos, hC₁⟩
  rcases hbigO.bound with ⟨C₂, hC₂_ev⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hC₂_ev
  let C₂' : ℝ := max C₂ 1
  let K : ℝ := C₁ * C₂' * (2 + δ)
  have hC₂_pos : 0 < C₂' := lt_of_lt_of_le zero_lt_one (le_max_right C₂ 1)
  have hK_pos : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.mpr hK_pos, max N₀ 2, le_max_right N₀ 2, fun j hj ↦ ?_⟩
  have hj2 : 2 ≤ j := (le_max_right N₀ 2).trans hj
  let m : ℕ := testM δ j
  have hm1 : 1 ≤ m := testM_pos (by linarith) (by omega)
  have hΛj_pos : 0 < Λ j := hΛ.pos (by omega)
  have hΛm_pos : 0 < Λ m := hΛ.pos hm1
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
  have hbigO_j : Λ j / (j : ℝ) ≤ C₂' * (Λ m / (m : ℝ)) := by
    have hnorm := hN₀ j ((le_max_left N₀ 2).trans hj)
    rw [← testM_def] at hnorm
    change ‖Λ j / (j : ℝ)‖ ≤ C₂ * ‖Λ m / (m : ℝ)‖ at hnorm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hΛj_pos hj_pos),
      abs_of_pos (div_pos hΛm_pos hm_pos)] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (div_pos hΛm_pos hm_pos).le)
  have hm_div_le := div_flip_le hΛj_pos hj_pos hΛm_pos hm_pos hbigO_j
  have hterm_le : ∀ i ∈ Finset.Icc 1 m,
      (1 : ℝ) / Λ i ≤ C₁ * ((m : ℝ) / Λ m) * ((1 : ℝ) / (i : ℝ)) := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    have hi_le := div_flip_le hΛm_pos hm_pos (hΛ.pos hi.1) hi_pos (hC₁ hi.1 hi.2)
    calc (1 : ℝ) / Λ i = ((i : ℝ) / Λ i) * ((1 : ℝ) / (i : ℝ)) := by field_simp [hi_pos.ne']
      _ ≤ (C₁ * ((m : ℝ) / Λ m)) * ((1 : ℝ) / (i : ℝ)) :=
          mul_le_mul_of_nonneg_right hi_le (by positivity)
  have hharm : ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (i : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    have hshift : Finset.Icc 1 m = (Finset.Icc 0 (m - 1)).image (· + 1) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_image]; constructor
      · rintro ⟨_, _⟩; exact ⟨i - 1, ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · rintro ⟨_, ⟨_, _⟩, rfl⟩; omega
    rw [hshift, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
    simpa [Nat.sub_add_cancel hm1] using harmonic_Icc_le_one_add_log (m - 1)
  have hlogm_le : 1 + Real.log (m : ℝ) ≤ (2 + δ) * Real.log (j : ℝ) := by
    have hm_le : (m : ℝ) ≤ (j : ℝ) ^ δ := by
      dsimp [m]; rw [testM_def]; exact Nat.floor_le (by positivity)
    have hlogm : Real.log (m : ℝ) ≤ δ * Real.log (j : ℝ) :=
      (Real.log_le_log hm_pos hm_le).trans_eq (Real.log_rpow hj_pos δ)
    linarith [one_le_two_mul_log hj2]
  have hinv_weight : (testWeight Λ δ j)⁻¹ ≤ K * ((j : ℝ) * Real.log (j : ℝ) / Λ j) := by
    rw [testWeight_def, inv_inv]
    calc ∑ i ∈ Finset.Icc 1 m, 1 / Λ i
        ≤ C₁ * ((m : ℝ) / Λ m) * ∑ i ∈ Finset.Icc 1 m, (1 : ℝ) / (i : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
      _ ≤ C₁ * (C₂' * ((j : ℝ) / Λ j)) * ((2 + δ) * Real.log (j : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_div_le hC₁_pos.le) (hharm.trans hlogm_le)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = K * ((j : ℝ) * Real.log (j : ℝ) / Λ j) := by dsimp [K]; ring
  have hw_pos : 0 < testWeight Λ δ j :=
    testWeight_pos (by linarith) (fun _ ↦ hΛ.pos) (by omega)
  rw [← inv_le_inv₀ (by positivity) (by positivity)]
  calc (testWeight Λ δ j * Real.log (j : ℝ))⁻¹ = (testWeight Λ δ j)⁻¹ / Real.log (j : ℝ) := by
        rw [mul_inv, div_eq_mul_inv]
    _ ≤ (K * ((j : ℝ) * Real.log (j : ℝ) / Λ j)) / Real.log (j : ℝ) :=
        div_le_div_of_nonneg_right hinv_weight hlogj_pos.le
    _ = (K⁻¹ * (Λ j / (j : ℝ)))⁻¹ := by
        field_simp [hK_pos.ne', hlogj_pos.ne', hΛj_pos.ne', hj_pos.ne']

/-! ### Part 2: 1D Dirichlet Integral and Cubic Partial-Sum Lower Bound -/

private theorem integral_testSubInterval_lower_bound {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k + 1 ≤ N) :
    (1 / 4 : ℝ) * (1 / (k : ℝ)) ≤
      ∫ u in testSubInterval N k, Real.sin (((N : ℝ) + 1 / 2) * u) * dirichletKernel N u := by
  let c : ℝ := (N : ℝ) + 1 / 2
  let a : ℝ := Real.pi * (k : ℝ) / c
  let b : ℝ := Real.pi * ((k : ℝ) + 1) / c
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have ha_lt_b : a < b := by dsimp [a, b]; gcongr; linarith
  have hab_Ioo : ∀ u ∈ Set.Ioc a b, u ∈ Set.Ioo 0 Real.pi := fun u hu ↦ by
    have ha_pos : 0 < a := by
      dsimp [a]; exact div_pos (mul_pos Real.pi_pos (by exact_mod_cast hk1)) hc_pos
    have hb_lt : b < Real.pi := by
      dsimp [b, c]; rw [div_lt_iff₀ (by positivity)]
      have hle : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
      nlinarith [Real.pi_pos]
    exact ⟨ha_pos.trans hu.1, hu.2.trans_lt hb_lt⟩
  have hb_pos : 0 < b := (hab_Ioo b (Set.right_mem_Ioc.mpr ha_lt_b)).1
  have hsin_sq_int : ∫ u in a..b, Real.sin (c * u) ^ 2 = (Real.pi / 2) / c := by
    rw [intervalIntegral.integral_comp_mul_left (f := fun x ↦ Real.sin x ^ 2) hc_pos.ne',
      show c * a = (k : ℝ) * Real.pi by dsimp [a]; field_simp [hc_pos.ne'],
      show c * b = (((k + 1 : ℕ) : ℝ) * Real.pi) by dsimp [b]; push_cast; field_simp [hc_pos.ne'],
      integral_sin_sq, Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
    push_cast; ring
  have hlower_int :
      ∫ u in Set.Ioc a b, Real.sin (c * u) ^ 2 / b = (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by
    rw [MeasureTheory.integral_div, ← intervalIntegral.integral_of_le ha_lt_b.le, hsin_sq_int]
    dsimp [b]; field_simp [hc_pos.ne', Real.pi_ne_zero]
  have hmono : ∫ u in Set.Ioc a b, Real.sin (c * u) ^ 2 / b ≤
      ∫ u in Set.Ioc a b, Real.sin (c * u) * dirichletKernel N u := by
    refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun u hu ↦ ?_
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2 |>.div_const
        b).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (continuous_dirichletKernel N)).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    · have hu_Ioo := hab_Ioo u hu
      have hsin_pos : 0 < Real.sin (u / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (half_pos hu_Ioo.1) (by linarith [hu_Ioo.2, Real.pi_pos])
      have hdk : Real.sin (c * u) * dirichletKernel N u =
          Real.sin (c * u) ^ 2 / (2 * Real.sin (u / 2)) := by
        change Real.sin (c * u) * MultipleFourier.dirichletKernel N u = _
        rw [dirichletKernel_eq_sin_div N hsin_pos.ne']; ring
      rw [hdk]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by linarith [Real.sin_le (half_pos hu_Ioo.1).le, hu.2])
  rw [testSubInterval_def]
  change (1 / 4 : ℝ) * (1 / (k : ℝ)) ≤ ∫ u in Set.Ico a b, Real.sin (c * u) * dirichletKernel N u
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc]
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  refine le_trans ?_ (hlower_int.symm.trans_le hmono)
  rw [show (1 / 4 : ℝ) * (1 / (k : ℝ)) = 1 / (4 * (k : ℝ)) by ring]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem sum_piFinset_prod_const {d : ℕ} (t : Fin d → Finset ℕ) (f : ℕ → ℝ) :
    ∑ idx ∈ Fintype.piFinset t, ∏ s : Fin d, f (idx s) = ∏ s : Fin d, ∑ k ∈ t s, f k := by
  classical
  rw [Finset.prod_sum]
  refine (Finset.sum_bij (fun p _ s ↦ p s (Finset.mem_univ s))
    (fun p hp ↦ Fintype.mem_piFinset.mpr fun s ↦ Finset.mem_pi.mp hp s (Finset.mem_univ s))
    (fun _ _ _ _ h ↦ by ext s _; exact congrFun h s)
    (fun idx hidx ↦ ⟨fun s _ ↦ idx s, Finset.mem_pi.mpr fun s _ ↦
      Fintype.mem_piFinset.mp hidx s, rfl⟩)
    (fun p _ ↦ Finset.prod_attach Finset.univ (fun s ↦ f (p s (Finset.mem_univ s))))).symm

private theorem sum_Ico_sub_succ (f : ℕ → ℝ) :
    ∀ {a b : ℕ}, a ≤ b → ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a
  | _, 0, h => by obtain rfl := Nat.eq_zero_of_le_zero h; simp
  | a, b + 1, h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hab : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab, sum_Ico_sub_succ f hab]; ring

private theorem sum_inv_Ioo_ge_log {δ : ℝ} (hδ : 1 < δ) {j : ℕ} (hj2 : 2 ≤ j)
    (hj_log : 2 * Real.log 2 ≤ (δ - 1) * Real.log (j : ℝ)) :
    ((δ - 1) / 2) * Real.log (j : ℝ) ≤
      ∑ i ∈ Finset.Ioo j (j + testM δ j), (1 : ℝ) / (i : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hj1_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
  have hm_gt : (j : ℝ) ^ δ - 1 < (testM δ j : ℝ) := by
    have := Nat.lt_floor_add_one ((j : ℝ) ^ δ)
    rw [← testM_def] at this
    linarith
  have hrpow_lt_sum : (j : ℝ) ^ δ < ((j + testM δ j : ℕ) : ℝ) := by push_cast; linarith
  have hjp1_le : j + 1 ≤ j + testM δ j :=
    Nat.add_le_add_left (testM_pos (by linarith) (by omega)) j
  rw [show Finset.Ioo j (j + testM δ j) = Finset.Ico (j + 1) (j + testM δ j) by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega]
  have hstep : ∀ i ∈ Finset.Ico (j + 1) (j + testM δ j),
      Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) ≤ (1 : ℝ) / (i : ℝ) := fun i hi ↦ by
    have hi1 : 1 ≤ i := by rw [Finset.mem_Ico] at hi; omega
    have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
    have hi1_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hi_pos hi1_pos)
    rw [Real.log_div hi_pos.ne' hi1_pos.ne', inv_div] at hlog
    have hdiff : (1 : ℝ) - ((i + 1 : ℕ) : ℝ) / (i : ℝ) = -(1 / (i : ℝ)) := by
      push_cast; field_simp [hi_pos.ne']; ring
    linarith
  have hsum_ge : Real.log ((j + testM δ j : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.Ico (j + 1) (j + testM δ j), (1 : ℝ) / (i : ℝ) :=
    (sum_Ico_sub_succ (fun i ↦ Real.log (i : ℝ)) hjp1_le).symm.trans_le (Finset.sum_le_sum hstep)
  have hlog_hi : δ * Real.log (j : ℝ) ≤ Real.log ((j + testM δ j : ℕ) : ℝ) := by
    rw [← Real.log_rpow hj_pos]; exact Real.log_le_log (by positivity) hrpow_lt_sum.le
  have hlog_lo : Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (j : ℝ) := by
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    rw [← Real.log_mul two_ne_zero hj_pos.ne']
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  linarith

private theorem sum_testIndexFiber_inv {d : ℕ} (hd : 0 < d) (δ : ℝ) (j : ℕ) :
    ∑ idx ∈ testIndexFiber d δ j, ∏ s : Fin d, (1 : ℝ) / (idx s : ℝ) =
      (1 / (j : ℝ)) * (∑ i ∈ Finset.Ioo j (j + testM δ j), (1 : ℝ) / (i : ℝ)) ^ (d - 1) := by
  rw [testIndexFiber_def, sum_piFinset_prod_const _ (fun k ↦ (1 : ℝ) / (k : ℝ))]
  let s₀ : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  have hs₀ : s₀.val + 1 = d := by dsimp [s₀]; omega
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
  have hfirst : (∑ k ∈ (if s₀.val + 1 = d then {j} else Finset.Ioo j (j + testM δ j)),
      (1 : ℝ) / (k : ℝ)) = 1 / (j : ℝ) := by simp [hs₀]
  have hterm : ∀ s ∈ Finset.univ.erase s₀,
      (∑ k ∈ (if s.val + 1 = d then {j} else Finset.Ioo j (j + testM δ j)),
        (1 : ℝ) / (k : ℝ)) = ∑ i ∈ Finset.Ioo j (j + testM δ j), (1 : ℝ) / (i : ℝ) :=
    fun s hs ↦ by
      have hne : s.val + 1 ≠ d := fun h ↦
        Finset.ne_of_mem_erase hs (Fin.ext (by dsimp [s₀]; omega))
      simp [hne]
  rw [hfirst, Finset.prod_congr rfl hterm, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ s₀), Finset.card_univ, Fintype.card_fin]

private theorem rectFourierPartialSum_testFunction_ge_sum {d : ℕ} (hd : 2 ≤ d) (Λ : ℕ → ℝ)
    {δ : ℝ} (hδ : 1 < δ) (N J₁ : ℕ) (hJ₁ : 2 ≤ J₁)
    (hJ_log : ∀ j ≥ J₁, 2 * Real.log 2 ≤ (δ - 1) * Real.log (j : ℝ))
    (hw_nn : ∀ j ≥ 1, 0 ≤ testWeight Λ δ j) :
    ((1 / Real.pi ^ d) * (1 / 4 : ℝ) ^ d * ((δ - 1) / 2) ^ (d - 1)) *
        ∑ j ∈ Finset.Icc J₁ (testNDelta δ N),
          (testWeight Λ δ j * Real.log (j : ℝ)) * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ≤
      rectFourierPartialSum (fun _ ↦ N) (periodicTestFunction (d := d) Λ δ N) 0 := by
  have hd1 : 0 < d := by omega
  have hpi_pos : 0 < Real.pi ^ d := pow_pos Real.pi_pos d
  let g₁ : ℝ → ℝ := fun u ↦ Real.sin (((N : ℝ) + 1 / 2) * u) * dirichletKernel N u
  have hg₁_cont : Continuous g₁ :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (continuous_dirichletKernel N)
  let body : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun idx y ↦
    testWeight Λ δ (lastCoord idx) * ∏ s : Fin d, g₁ (y s)
  have hcompact_tc : IsCompact (torusCube d) := by
    change IsCompact (LambdaVariation.torusCube d)
    rw [torusCube_def, torusInterval_def]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmeas_tc : MeasurableSet (torusCube d) := by
    change MeasurableSet (LambdaVariation.torusCube d)
    rw [torusCube_def, torusInterval_def]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hmeas_box : ∀ idx : Fin d → ℕ, MeasurableSet (testBox N idx) := fun idx ↦ by
    rw [testBox_def]
    exact MeasurableSet.univ_pi fun _ ↦ by rw [testSubInterval_def]; exact measurableSet_Ico
  have hint_split :
      ∫ t in torusCube d,
          periodicTestFunction (d := d) Λ δ N t * ∏ s : Fin d, dirichletKernel N (t s) =
        ∑ idx ∈ testIndexSet d δ N,
          testWeight Λ δ (lastCoord idx) * ∏ s : Fin d, ∫ u in testSubInterval N (idx s), g₁ u := by
    have hcongr :
        ∫ t in torusCube d,
            periodicTestFunction (d := d) Λ δ N t * ∏ s : Fin d, dirichletKernel N (t s) =
          ∫ t in torusCube d, ∑ idx ∈ testIndexSet d δ N,
            (testBox N idx).indicator (body idx) t := by
      refine MeasureTheory.setIntegral_congr_fun hmeas_tc fun t ht ↦ ?_
      rw [periodicTestFunction_eq_testFunction_on_torusCube (by omega) Λ hδ N ht,
        testFunction_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      by_cases hbox : t ∈ testBox N idx
      · simp only [Set.indicator_of_mem hbox, body, g₁, mul_assoc, ← Finset.prod_mul_distrib]
      · simp [Set.indicator_of_notMem hbox]
    have hcont_prod : Continuous fun y : Fin d → ℝ ↦ ∏ s : Fin d, g₁ (y s) := by
      have hstep : ∀ S : Finset (Fin d), Continuous fun y : Fin d → ℝ ↦ ∏ s ∈ S, g₁ (y s) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a S ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (hg₁_cont.comp (continuous_apply a)).mul ih
      exact hstep Finset.univ
    have hsum_int :
        ∫ t in torusCube d, ∑ idx ∈ testIndexSet d δ N, (testBox N idx).indicator (body idx) t =
          ∑ idx ∈ testIndexSet d δ N,
            ∫ t in torusCube d, (testBox N idx).indicator (body idx) t :=
      MeasureTheory.integral_finsetSum (testIndexSet d δ N) fun idx _ ↦
        ((continuous_const.mul hcont_prod).continuousOn.integrableOn_compact
          hcompact_tc).indicator (hmeas_box idx)
    rw [hcongr, hsum_int]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    rw [MeasureTheory.setIntegral_indicator (hmeas_box idx),
      Set.inter_eq_right.mpr (testBox_subset_torusCube hd1 hδ hidx),
      MeasureTheory.integral_const_mul, testBox_def, MeasureTheory.volume_pi,
      MeasureTheory.Measure.restrict_pi_pi]
    exact congrArg (testWeight Λ δ (lastCoord idx) * ·)
      (MeasureTheory.integral_fintype_prod_eq_prod (fun _ u ↦ g₁ u))
  have hterm_ge : ∀ idx ∈ testIndexSet d δ N,
      testWeight Λ δ (lastCoord idx) * ((1 / 4 : ℝ) ^ d * ∏ s : Fin d, (1 / (idx s : ℝ))) ≤
        testWeight Λ δ (lastCoord idx) *
          ∏ s : Fin d, ∫ u in testSubInterval N (idx s), g₁ u := fun idx hidx ↦ by
    have hb := mem_testIndexSet_bounds hd1 hδ hidx
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn _ hb.1)
    have hprod_le : (∏ s : Fin d, (1 / 4 : ℝ) * (1 / (idx s : ℝ))) ≤
        ∏ s : Fin d, ∫ u in testSubInterval N (idx s), g₁ u :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun s _ ↦
        integral_testSubInterval_lower_bound (hb.2.2 s).1 (hb.2.2 s).2
    simpa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      hprod_le
  have hfiber_sum :
      ∑ idx ∈ testIndexSet d δ N,
        testWeight Λ δ (lastCoord idx) * ((1 / 4 : ℝ) ^ d * ∏ s : Fin d, (1 / (idx s : ℝ))) =
      ∑ j ∈ Finset.Icc 1 (testNDelta δ N), testWeight Λ δ j * (1 / 4 : ℝ) ^ d *
        ((1 / (j : ℝ)) * (∑ i ∈ Finset.Ioo j (j + testM δ j), (1 : ℝ) / (i : ℝ)) ^ (d - 1)) := by
    rw [testIndexSet_def, Finset.sum_biUnion fun _ _ _ _ hne ↦ disjoint_testIndexFiber hd1 δ hne]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ∑ idx ∈ testIndexFiber d δ j,
          testWeight Λ δ (lastCoord idx) * ((1 / 4 : ℝ) ^ d * ∏ s : Fin d, (1 / (idx s : ℝ)))
        = (testWeight Λ δ j * (1 / 4 : ℝ) ^ d) *
            ∑ idx ∈ testIndexFiber d δ j, ∏ s : Fin d, (1 : ℝ) / (idx s : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx hidx ↦ ?_
          rw [lastCoord_of_mem_testIndexFiber hd1 hidx]; ring
      _ = _ := by rw [sum_testIndexFiber_inv hd1 δ j]
  have hsub_sum :
      ((1 / 4 : ℝ) ^ d * ((δ - 1) / 2) ^ (d - 1)) *
        ∑ j ∈ Finset.Icc J₁ (testNDelta δ N),
          (testWeight Λ δ j * Real.log (j : ℝ)) * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 (testNDelta δ N), testWeight Λ δ j * (1 / 4 : ℝ) ^ d *
        ((1 / (j : ℝ)) * (∑ i ∈ Finset.Ioo j (j + testM δ j), (1 : ℝ) / (i : ℝ)) ^ (d - 1)) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc ((by norm_num : 1 ≤ 2).trans hJ₁) le_rfl) fun j hj _ ↦ by
        have hw := hw_nn j (Finset.mem_Icc.mp hj).1
        have hpow : 0 ≤ (∑ i ∈ Finset.Ioo j (j + testM δ j), (1 : ℝ) / (i : ℝ)) ^ (d - 1) :=
          pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _
        positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_ge : J₁ ≤ j := (Finset.mem_Icc.mp hj).1
    have hw : 0 ≤ testWeight Λ δ j := hw_nn j (by omega)
    have hpow_ge : (((δ - 1) / 2) * Real.log (j : ℝ)) ^ (d - 1) ≤
        (∑ i ∈ Finset.Ioo j (j + testM δ j), (1 : ℝ) / (i : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.log_natCast_nonneg j))
        (sum_inv_Ioo_ge_log hδ (hJ₁.trans hj_ge) (hJ_log j hj_ge)) (d - 1)
    have hexp_log : Real.log (j : ℝ) ^ (d - 1) = Real.log (j : ℝ) * Real.log (j : ℝ) ^ (d - 2) := by
      conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
    calc ((1 / 4 : ℝ) ^ d * ((δ - 1) / 2) ^ (d - 1)) *
          ((testWeight Λ δ j * Real.log (j : ℝ)) * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ))
        = testWeight Λ δ j * (1 / 4 : ℝ) ^ d *
            ((1 / (j : ℝ)) * (((δ - 1) / 2) * Real.log (j : ℝ)) ^ (d - 1)) := by
          rw [mul_pow, hexp_log]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
            (by positivity)
  have hpi_lhs :
      ((1 / 4 : ℝ) ^ d * ((δ - 1) / 2) ^ (d - 1)) *
        ∑ j ∈ Finset.Icc J₁ (testNDelta δ N),
          (testWeight Λ δ j * Real.log (j : ℝ)) * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ≤
      Real.pi ^ d * rectFourierPartialSum (fun _ ↦ N) (periodicTestFunction (d := d) Λ δ N) 0 := by
    rw [rectFourierPartialSum_zero, hint_split]
    exact hsub_sum.trans (hfiber_sum ▸ Finset.sum_le_sum hterm_ge)
  have hfinal := mul_le_mul_of_nonneg_left hpi_lhs (one_div_nonneg.mpr hpi_pos.le)
  conv at hfinal => rhs; rw [← mul_assoc, one_div_mul_cancel hpi_pos.ne', one_mul]
  simpa only [mul_assoc] using hfinal

/-- Cubic partial-sum lower bound (**Theorem 3(b)**, Eq. (18), `main.tex:641-663`):
under $d \ge 2$, properness and quasi-antitonicity of $\Lambda$, $\delta > 1$,
and $\lambda_n / n = O(\lambda_{\lfloor n^\delta \rfloor} / \lfloor n^\delta \rfloor)$, there
exist $c > 0$ and $J_1 \ge 2$ such that for every $N$,
$S_{N,\ldots,N}(f_N; 0) \ge c \sum_{j = J_1}^{N_\delta} \lambda_j \log^{d-2} j / j^2$. -/
theorem ineq3_rectFourierPartialSum_lower_bound {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) (hq : IsQuasiAntitoneDivId Λ)
    {δ : ℝ} (hδ : 1 < δ)
    (hbigO : (fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ))) :
    ∃ c > 0, ∃ J₁ ≥ 2, ∀ N : ℕ,
      c * (∑ j ∈ Finset.Icc J₁ (testNDelta δ N),
        Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2) ≤
        rectFourierPartialSum (fun _ ↦ N) (periodicTestFunction (d := d) Λ δ N) 0 := by
  obtain ⟨c₀, hc₀_pos, J₀, _, hw_ge⟩ := testWeight_mul_log_ge hΛ hq hδ hbigO
  obtain ⟨J_exp, hJ_exp⟩ := exists_nat_ge (Real.exp (2 * Real.log 2 / (δ - 1)))
  let J₁ : ℕ := max J₀ (max 2 J_exp)
  have hJ₁_ge_2 : 2 ≤ J₁ := (le_max_left 2 J_exp).trans (le_max_right J₀ _)
  have hJ_log : ∀ j ≥ J₁, 2 * Real.log 2 ≤ (δ - 1) * Real.log (j : ℝ) := fun j hj ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hlog := (Real.le_log_iff_exp_le hj_pos).mpr (hJ_exp.trans
      (by exact_mod_cast (le_max_right 2 J_exp).trans ((le_max_right J₀ _).trans hj)))
    rw [div_le_iff₀ (by linarith : 0 < δ - 1)] at hlog; linarith
  let C_geom : ℝ := (1 / Real.pi ^ d) * (1 / 4 : ℝ) ^ d * ((δ - 1) / 2) ^ (d - 1)
  have hC_geom_pos : 0 < C_geom := by positivity
  refine ⟨C_geom * c₀, mul_pos hC_geom_pos hc₀_pos, J₁, hJ₁_ge_2, fun N ↦ ?_⟩
  have hgeo := rectFourierPartialSum_testFunction_ge_sum hd Λ hδ N J₁ hJ₁_ge_2 hJ_log
    fun j hj ↦ (testWeight_pos (by linarith) (fun n hn ↦ hΛ.pos hn) hj).le
  have hsum_le :
      c₀ * ∑ j ∈ Finset.Icc J₁ (testNDelta δ N), Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2 ≤
        ∑ j ∈ Finset.Icc J₁ (testNDelta δ N),
          (testWeight Λ δ j * Real.log (j : ℝ)) * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hwj := hw_ge j ((le_max_left J₀ _).trans (Finset.mem_Icc.mp hj).1)
    have hpow_nn : 0 ≤ Real.log (j : ℝ) ^ (d - 2) := pow_nonneg (Real.log_natCast_nonneg j) _
    calc c₀ * (Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2)
        = (c₀ * (Λ j / (j : ℝ))) * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) := by ring
      _ ≤ (testWeight Λ δ j * Real.log (j : ℝ)) * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) := by
          gcongr
  calc (C_geom * c₀) *
        ∑ j ∈ Finset.Icc J₁ (testNDelta δ N), Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2
      = C_geom * (c₀ * ∑ j ∈ Finset.Icc J₁ (testNDelta δ N),
          Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2) := by ring
    _ ≤ C_geom * ∑ j ∈ Finset.Icc J₁ (testNDelta δ N),
          (testWeight Λ δ j * Real.log (j : ℝ)) * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le hC_geom_pos.le
    _ ≤ _ := hgeo

/-! ### Part 3: Repaired Theorem 3(b) and Repaired Corollary 3 -/

private theorem exists_testNDelta_ge (δ : ℝ) (hδ : 0 < δ) (M : ℕ) :
    ∃ N : ℕ, M ≤ testNDelta δ N := by
  let N : ℕ := 2 * Nat.ceil ((M : ℝ) ^ δ)
  refine ⟨N, ?_⟩
  rw [testNDelta_def, Nat.le_floor_iff (by positivity)]
  have h1 : (M : ℝ) ^ δ ≤ (N : ℝ) / 2 := by
    have hceil : (M : ℝ) ^ δ ≤ (Nat.ceil ((M : ℝ) ^ δ) : ℝ) := Nat.le_ceil _
    have hN : (N : ℝ) / 2 = (Nat.ceil ((M : ℝ) ^ δ) : ℝ) := by dsimp [N]; push_cast; ring
    linarith
  calc (M : ℝ) = ((M : ℝ) ^ δ) ^ (1 / δ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg M), mul_one_div_cancel hδ.ne', Real.rpow_one]
    _ ≤ ((N : ℝ) / 2) ^ (1 / δ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)

private theorem not_tendsto_of_not_bddAbove_abs_diag {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hunb : ¬ BddAbove (Set.range fun N : ℕ ↦ |rectFourierPartialSum (fun _ ↦ N) f 0|)) :
    ¬ Tendsto (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f 0)
        (Filter.pi fun _ ↦ atTop) (𝓝 (f 0)) := by
  intro hlim
  have h_abs : Tendsto (fun N : ℕ ↦ |rectFourierPartialSum (fun _ ↦ N) f 0|) atTop (𝓝 |f 0|) :=
    (continuous_abs.tendsto _).comp (hlim.comp (Filter.tendsto_pi.mpr fun _ ↦ tendsto_id))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h_abs.eventually (gt_mem_nhds (lt_add_one |f 0|)))
  let M : ℝ := (|f 0| + 1) + ∑ n ∈ Finset.range N₀, |rectFourierPartialSum (fun _ ↦ n) f 0|
  refine hunb ⟨M, ?_⟩
  rintro _ ⟨N, rfl⟩
  by_cases hN : N < N₀
  · have hle : |rectFourierPartialSum (fun _ ↦ N) f 0| ≤
        ∑ n ∈ Finset.range N₀, |rectFourierPartialSum (fun _ ↦ n) f 0| :=
      Finset.single_le_sum (f := fun n ↦ |rectFourierPartialSum (fun _ ↦ n) f 0|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hN)
    linarith [abs_nonneg (f 0)]
  · have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N₀, |rectFourierPartialSum (fun _ ↦ n) f 0| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith [hN₀ N (Nat.le_of_not_lt hN)]

/-- **Repaired Theorem 3(b)** (`main.tex:541-552`, proved under standard Lean axioms only): for
$d \ge 2$, any proper weight sequence $\Lambda$ satisfying `IsQuasiAntitoneDivId Λ` and
$\lambda_n / n = O(\lambda_{\lfloor n^\delta \rfloor} / \lfloor n^\delta \rfloor)$ for some
$\delta > 1$ for which $\sum_{n=1}^\infty \lambda_n \log^{d-2} n / n^2 = \infty$, there exists a
continuous $2\pi$-periodic function $f \in PBV_\Lambda$ whose rectangular Fourier partial sums
diverge unboundedly at $0$. -/
theorem theorem_3_b_repaired {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hq : IsQuasiAntitoneDivId Λ) {δ : ℝ} (hδ : 1 < δ)
    (hbigO : (fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ)))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    ∃ f : (Fin d → ℝ) → ℝ,
      IsContinuousPeriodic f ∧ f ∈ PBVLambda d Λ ∧
      ¬ BddAbove (Set.range fun N : ℕ ↦ |rectFourierPartialSum (fun _ ↦ N) f 0|) ∧
      ¬ Tendsto (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f 0)
          (Filter.pi fun _ ↦ atTop) (𝓝 (f 0)) := by
  have h_unb : ∃ f : PBVContSpace d Λ,
      ¬ BddAbove (Set.range fun N : ℕ ↦ |rectFourierPartialSum (fun _ ↦ N) f.1 0|) := by
    by_contra h_all; push Not at h_all
    have h_pt : ∀ f : PBVContSpace d Λ, ∃ C : ℝ, ∀ N : ℕ,
        ‖partialSumAtZeroCLM (d := d) (Λ := Λ) N f‖ ≤ C := fun f ↦
      let ⟨C, hC⟩ := h_all f
      ⟨C, fun N ↦ by simpa [partialSumAtZeroCLM_apply, Real.norm_eq_abs] using hC ⟨N, rfl⟩⟩
    obtain ⟨C', hC'⟩ := banach_steinhaus (g := fun N ↦ partialSumAtZeroCLM (d := d) (Λ := Λ) N) h_pt
    have hC'_nn : 0 ≤ C' := (norm_nonneg (partialSumAtZeroCLM (d := d) (Λ := Λ) 0)).trans (hC' 0)
    obtain ⟨c, hc_pos, J₁, _, hineq3⟩ := ineq3_rectFourierPartialSum_lower_bound hd hΛ hq hδ hbigO
    let M_norm : ℝ := Λ 1 + (d : ℝ) * 8
    have h_sum_ub : ∀ N : ℕ,
        ∑ j ∈ Finset.Icc J₁ (testNDelta δ N),
          Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2 ≤ (C' * M_norm) / c := fun N ↦ by
      let fN : PBVContSpace d Λ :=
        ⟨periodicTestFunction Λ δ N, isContinuousPeriodic_periodicTestFunction (by omega) Λ hδ N,
         mem_pbvLambda_periodicTestFunction hd hΛ hδ N⟩
      have h_upper : rectFourierPartialSum (fun _ ↦ N) (periodicTestFunction (d := d) Λ δ N) 0 ≤
          C' * M_norm := by
        refine (le_abs_self _).trans ?_
        rw [← partialSumAtZeroCLM_apply (d := d) (Λ := Λ) N fN, ← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hC' N)
            (by rw [PBVContSpace.norm_def]; exact pbvNorm_periodicTestFunction_le hd hΛ hδ N)
            (norm_nonneg _) hC'_nn)
      rw [le_div_iff₀ hc_pos, mul_comm]; exact (hineq3 N).trans h_upper
    apply hdiv; rw [← summable_nat_add_iff J₁]
    refine summable_of_sum_range_le (c := (C' * M_norm) / c) (fun n ↦ by
      have := (hΛ.pos (Nat.succ_pos (n + J₁))).le
      have := Real.log_natCast_nonneg (n + J₁ + 1)
      positivity) fun K ↦ ?_
    obtain ⟨N, hN⟩ := exists_testNDelta_ge δ (by linarith) (J₁ + K)
    have himg : (Finset.range K).image (fun n ↦ n + J₁ + 1) ⊆ Finset.Icc J₁ (testNDelta δ N) := by
      intro j hj; rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨by omega, (by omega : n + J₁ + 1 ≤
        J₁ + K).trans hN⟩
    calc ∑ n ∈ Finset.range K, Λ (n + J₁ + 1) * Real.log ((n + J₁ + 1 : ℕ) : ℝ) ^ (d - 2) /
            ((n + J₁ + 1 : ℕ) : ℝ) ^ 2
        = ∑ j ∈ (Finset.range K).image (fun n ↦ n + J₁ + 1),
            Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun j ↦ Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2)
            (g := fun n ↦ n + J₁ + 1) (fun _ _ _ _ h ↦ by dsimp only at h; omega)).symm
      _ ≤ ∑ j ∈ Finset.Icc J₁ (testNDelta δ N), Λ j * Real.log (j : ℝ) ^ (d - 2) / (j : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun j hj _ ↦ by
            have := (hΛ.pos (by have := (Finset.mem_Icc.mp hj).1; linarith)).le
            have := Real.log_natCast_nonneg j; positivity
      _ ≤ (C' * M_norm) / c := h_sum_ub N
  rcases h_unb with ⟨f, hunb⟩
  exact ⟨f.1, f.2, f.3, hunb, not_tendsto_of_not_bddAbove_abs_diag hunb⟩

/-- Specialization of `theorem_3_b_repaired` when $n \mapsto \lambda_n / n$ is antitone on
$\{n \ge 1\}$ (**Theorem 3(b)**, `main.tex:541-552`). -/
theorem theorem_3_b_of_antitone {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hanti : AntitoneOn (fun n : ℕ ↦ Λ n / (n : ℝ)) (Set.Ici 1)) {δ : ℝ} (hδ : 1 < δ)
    (hbigO : (fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ)))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    ∃ f : (Fin d → ℝ) → ℝ,
      IsContinuousPeriodic f ∧ f ∈ PBVLambda d Λ ∧
      ¬ BddAbove (Set.range fun N : ℕ ↦ |rectFourierPartialSum (fun _ ↦ N) f 0|) ∧
      ¬ Tendsto (fun N : Fin d → ℕ ↦ rectFourierPartialSum N f 0)
          (Filter.pi fun _ ↦ atTop) (𝓝 (f 0)) :=
  theorem_3_b_repaired hd hΛ (IsQuasiAntitoneDivId.of_antitoneOn hanti) hδ hbigO hdiv

private theorem not_isClassOfConvergence_of_cp {d : ℕ} {V : Set ((Fin d → ℝ) → ℝ)}
    {f : (Fin d → ℝ) → ℝ} (hf_cp : IsContinuousPeriodic f) (hfV : f ∈ V)
    (hunb : ¬ BddAbove (Set.range fun N : ℕ ↦ |rectFourierPartialSum (fun _ ↦ N) f 0|)) :
    ¬ IsClassOfConvergence V := by
  have hf_cont : Continuous f := ((MultipleFourier.isContinuousPeriodic_def f).mp hf_cp).1
  exact not_isClassOfConvergence_of_unbounded_at_zero hfV hf_cont.continuousAt fun M ↦
    let ⟨_, ⟨N, rfl⟩, hM⟩ := not_bddAbove_iff.mp hunb M; ⟨N, hM⟩

/-- Failure of `IsClassOfConvergence` for $PBV_\Lambda(T^d)$ under the hypotheses of
`theorem_3_b_repaired` (**Theorem 3(b)**, `main.tex:541-552`, proved under standard Lean axioms
only). -/
theorem theorem_3_b_not_isClassOfConvergence_repaired {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ) (hq : IsQuasiAntitoneDivId Λ)
    {δ : ℝ} (hδ : 1 < δ)
    (hbigO : (fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ)))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    ¬ IsClassOfConvergence (torusClass (PBVLambda d Λ)) := by
  obtain ⟨f, hf_cp, hf_pbv, hunb, _⟩ := theorem_3_b_repaired hd hΛ hq hδ hbigO hdiv
  exact not_isClassOfConvergence_of_cp hf_cp
    (mem_torusClass_iff.mpr ⟨hf_pbv, hf_cp.isTorusFunction⟩) hunb

/-- **Repaired Corollary 3** (`main.tex:690-694`): under the hypotheses of
`theorem_3_b_repaired`, $PBV_\Lambda \not\subseteq CV_H$ (proved via `theorem_B`). -/
theorem corollary_3_repaired {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hq : IsQuasiAntitoneDivId Λ) {δ : ℝ} (hδ : 1 < δ)
    (hbigO : (fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ)))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    ¬ (PBVLambda d Λ ⊆ CVH d) := by
  intro hsub
  obtain ⟨f, hf_cp, hf_pbv, hunb, _⟩ := theorem_3_b_repaired hd hΛ hq hδ hbigO hdiv
  exact not_isClassOfConvergence_of_cp hf_cp
    (mem_torusClass_iff.mpr ⟨hsub hf_pbv, hf_cp.isTorusFunction⟩) hunb
    (theorem_B (by omega : 1 ≤ d))

/-- Specialization of `corollary_3_repaired` when $n \mapsto \lambda_n / n$ is antitone on
$\{n \ge 1\}$ (**Corollary 3**, `main.tex:690-694`). -/
theorem corollary_3_of_antitone {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hanti : AntitoneOn (fun n : ℕ ↦ Λ n / (n : ℝ)) (Set.Ici 1)) {δ : ℝ} (hδ : 1 < δ)
    (hbigO : (fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ)))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    ¬ (PBVLambda d Λ ⊆ CVH d) :=
  corollary_3_repaired hd hΛ (IsQuasiAntitoneDivId.of_antitoneOn hanti) hδ hbigO hdiv

/-! ### Part 4: Corollary 2(b), Non-Vacuity, and $d = 1$ Boundary Contrast -/

private theorem not_summable_one_div_nat_mul_log :
    ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) * Real.log (n : ℝ))) := by
  let f : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) * Real.log (n : ℝ))
  have hnn : 0 ≤ᶠ[atTop] f := Filter.eventually_atTop.mpr ⟨2, fun n _ ↦ by
    have := Real.log_natCast_nonneg n; dsimp [f]; positivity⟩
  have hmono : ∀ᶠ k in atTop, f (k + 1) ≤ f k := Filter.eventually_atTop.mpr ⟨2, fun k hk ↦ by
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    exact one_div_le_one_div_of_le (mul_pos (by positivity) hlog_pos)
      (mul_le_mul (by exact_mod_cast Nat.le_succ k)
        (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)) hlog_pos.le
        (by positivity))⟩
  intro hsum
  have hcond1 : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * f (2 ^ (k + 1))) :=
    (summable_nat_add_iff 1).mpr ((summable_condensed_iff_of_eventually_nonneg hnn hmono).mpr hsum)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    refine (hcond1.mul_left (Real.log 2)).congr fun k ↦ ?_
    have h2k : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by norm_cast
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp [f]; rw [h2k, Real.log_pow]
    field_simp [h2k_pos.ne', hlog2_pos.ne', hk_pos.ne']
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hharm))

private theorem corollary_2_b_hyps {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hΛ_eq : ∃ N₀ : ℕ, ∀ n ≥ N₀, Λ n = (n : ℝ) / Real.log (n : ℝ) ^ (d - 1)) :
    IsQuasiAntitoneDivId Λ ∧
      ((fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ (2 : ℝ))) /
          ((Nat.floor ((n : ℝ) ^ (2 : ℝ)) : ℕ) : ℝ))) ∧
      ¬ Summable (fun n : ℕ ↦
        Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  rcases hΛ_eq with ⟨N₀, hN₀⟩
  let M : ℕ := max N₀ 2
  have hM1 : 1 ≤ M := by omega
  have hΛmono : MonotoneOn Λ (Set.Ici 1) := ((isProperLambdaSeq_iff Λ).mp hΛ).2.1
  have hΛ_tail : ∀ n ≥ M, Λ n / (n : ℝ) = 1 / Real.log (n : ℝ) ^ (d - 1) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [hN₀ n ((le_max_left N₀ 2).trans hn)]; field_simp [hn_pos.ne']
  have hanti_tail : AntitoneOn (fun n : ℕ ↦ Λ n / (n : ℝ)) (Set.Ici M) := fun a ha b hb hab ↦ by
    dsimp only; rw [hΛ_tail a ha, hΛ_tail b hb]
    have ha2 : 2 ≤ a := (le_max_right N₀ 2).trans ha
    have hlog_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
    exact one_div_le_one_div_of_le (pow_pos hlog_pos _)
      (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by positivity) (by exact_mod_cast hab)) _)
  have hq : IsQuasiAntitoneDivId Λ := by
    let C : ℝ := max 1 (Λ M * (M : ℝ) / Λ 1)
    have hΛ1_pos : 0 < Λ 1 := hΛ.pos le_rfl
    have hΛM_pos : 0 < Λ M := hΛ.pos hM1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hC_ge : 1 ≤ C := le_max_left 1 _
    refine ⟨C, zero_lt_one.trans_le hC_ge, fun i m hi him ↦ ?_⟩
    by_cases hiM : M ≤ i
    · exact (hanti_tail (Set.mem_Ici.mpr hiM) (Set.mem_Ici.mpr (hiM.trans him)) him).trans
        (le_mul_of_one_le_left (div_nonneg (hΛ.pos hi).le (Nat.cast_nonneg i)) hC_ge)
    · have hm_le_ΛM : Λ m / (m : ℝ) ≤ Λ M := by
        by_cases hmM : M ≤ m
        · exact (hanti_tail (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hmM) hmM).trans
            (div_le_self hΛM_pos.le (by exact_mod_cast hM1))
        · exact (div_le_self (hΛ.pos (hi.trans him)).le (by exact_mod_cast (hi.trans him))).trans
            (hΛmono (Set.mem_Ici.mpr (hi.trans him)) (Set.mem_Ici.mpr hM1) (by omega))
      have hi_ge : Λ 1 / (M : ℝ) ≤ Λ i / (i : ℝ) :=
        div_le_div₀ (hΛ.pos hi).le (hΛmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hi) hi)
          (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast (by omega : i ≤ M))
      calc Λ m / (m : ℝ) ≤ Λ M := hm_le_ΛM
        _ = (Λ M * (M : ℝ) / Λ 1) * (Λ 1 / (M : ℝ)) := by field_simp [hΛ1_pos.ne', hM_pos.ne']
        _ ≤ C * (Λ i / (i : ℝ)) := mul_le_mul (le_max_right 1 _) hi_ge
            (div_nonneg hΛ1_pos.le hM_pos.le) (zero_lt_one.trans_le hC_ge).le
  have hbigO : (fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ (2 : ℝ))) /
        ((Nat.floor ((n : ℝ) ^ (2 : ℝ)) : ℕ) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ (d - 1))
      (Filter.eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩)
    have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn
    have hfl : Nat.floor ((n : ℝ) ^ (2 : ℝ)) = n ^ 2 := by
      rw [show (n : ℝ) ^ (2 : ℝ) = ((n ^ 2 : ℕ) : ℝ) by rw [Real.rpow_two]; push_cast; rfl,
        Nat.floor_natCast]
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [hfl, hΛ_tail n hn, hΛ_tail (n ^ 2) (hn.trans (by nlinarith)),
      show Real.log ((n ^ 2 : ℕ) : ℝ) = 2 * Real.log (n : ℝ) by
        rw [Nat.cast_pow, Real.log_pow]; push_cast; ring,
      mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (pow_pos hlog_pos _)),
      abs_of_pos (one_div_pos.mpr (mul_pos (by positivity) (pow_pos hlog_pos _)))]
    exact (by field_simp [(pow_pos hlog_pos (d - 1)).ne'] :
      1 / Real.log (n : ℝ) ^ (d - 1) =
        (2 : ℝ) ^ (d - 1) * (1 / ((2 : ℝ) ^ (d - 1) * Real.log (n : ℝ) ^ (d - 1)))).le
  have hdiv : ¬ Summable (fun n : ℕ ↦
      Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro hsum
    have htail : Summable (fun n : ℕ ↦
        1 / (((n + M + 1 : ℕ) : ℝ) * Real.log ((n + M + 1 : ℕ) : ℝ))) := by
      refine ((summable_nat_add_iff M).mpr hsum).congr fun n ↦ ?_
      have hnM : M ≤ n + M + 1 := by omega
      have hn2 : 2 ≤ n + M + 1 := (le_max_right N₀ 2).trans hnM
      have hlog_pos : 0 < Real.log ((n + M + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n + M + 1))
      have hk_pos : (0 : ℝ) < ((n + M + 1 : ℕ) : ℝ) := by positivity
      have hexp : Real.log ((n + M + 1 : ℕ) : ℝ) ^ (d - 1) =
          Real.log ((n + M + 1 : ℕ) : ℝ) ^ (d - 2) * Real.log ((n + M + 1 : ℕ) : ℝ) := by
        conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
      rw [hN₀ (n + M + 1) ((le_max_left N₀ 2).trans hnM), hexp]
      field_simp [(pow_pos hlog_pos (d - 2)).ne', hlog_pos.ne', hk_pos.ne']
    exact not_summable_one_div_nat_mul_log
      ((summable_nat_add_iff (M + 1)).mp (by simpa [Nat.add_assoc] using htail))
  exact ⟨hq, hbigO, hdiv⟩

/-- **Corollary 2(b)** (`main.tex:681-686`, proved under standard Lean axioms only): for every
dimension $d \ge 2$ and every proper weight sequence $\Lambda$ eventually equal to
$n / \log^{d - 1} n$, $PBV_\Lambda$ is not a class of convergence on $T^d$. -/
theorem corollary_2_b {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hΛ_eq : ∃ N₀ : ℕ, ∀ n ≥ N₀, Λ n = (n : ℝ) / Real.log (n : ℝ) ^ (d - 1)) :
    ¬ IsClassOfConvergence (torusClass (PBVLambda d Λ)) := by
  obtain ⟨hq, hbigO, hdiv⟩ := corollary_2_b_hyps hd hΛ hΛ_eq
  exact theorem_3_b_not_isClassOfConvergence_repaired hd hΛ hq one_lt_two hbigO hdiv

/-- Real-exponent variant of `corollary_2_b` (**Corollary 2(b)**, `main.tex:681-686`) matching
`corollary_2_a`'s signature style. -/
theorem corollary_2_b_rpow {d : ℕ} (hd : 2 ≤ d) {Λ : ℕ → ℝ} (hΛ : IsProperLambdaSeq Λ)
    (hΛ_eq : ∃ N₀ : ℕ, ∀ n ≥ N₀, Λ n = (n : ℝ) / Real.log (n : ℝ) ^ ((d : ℝ) - 1)) :
    ¬ IsClassOfConvergence (torusClass (PBVLambda d Λ)) := by
  refine corollary_2_b hd hΛ ?_
  rcases hΛ_eq with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hN₀ n hn, ← hcast, Real.rpow_natCast]

/-- Non-vacuity existence theorem for `corollary_2_b` (**Corollary 2(b)**, `main.tex:681-686`,
proved under standard Lean axioms only): for every $d \ge 2$, there exists a proper weight sequence
$\Lambda$ eventually equal to $n / \log^{d - 1} n$. -/
theorem exists_properLambdaSeq_log_pow (d : ℕ) (hd : 2 ≤ d) :
    ∃ Λ : ℕ → ℝ, IsProperLambdaSeq Λ ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, Λ n = (n : ℝ) / Real.log (n : ℝ) ^ (d - 1) := by
  obtain ⟨Λ, hΛ, N₀, hN₀⟩ :=
    exists_properLambdaSeq_log_pow_eps (d - 1) (by omega : 1 ≤ d - 1) zero_lt_one
  refine ⟨Λ, hΛ, N₀, fun n hn ↦ ?_⟩
  rw [hN₀ n hn]
  have hexp : ((d - 1 : ℕ) : ℝ) - 1 + 1 = ((d - 1 : ℕ) : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]

/-- Joint non-vacuity witness for `theorem_3_b_repaired` (**Theorem 3(b)**, `main.tex:541-552`),
`theorem_3_b_not_isClassOfConvergence_repaired`, `corollary_3_repaired` (**Corollary 3**,
`main.tex:690-694`), and `corollary_2_b` (**Corollary 2(b)**, `main.tex:681-686`) (proved under
standard Lean axioms only): for every $d \ge 2$, there exist $\Lambda$ and $\delta > 1$ satisfying
all hypotheses simultaneously. -/
theorem nonvacuity_theorem_3_b_repaired (d : ℕ) (hd : 2 ≤ d) :
    ∃ (Λ : ℕ → ℝ) (δ : ℝ),
      IsProperLambdaSeq Λ ∧
      IsQuasiAntitoneDivId Λ ∧
      1 < δ ∧
      ((fun n : ℕ ↦ Λ n / (n : ℝ)) =O[atTop]
        (fun n : ℕ ↦ Λ (Nat.floor ((n : ℝ) ^ δ)) / ((Nat.floor ((n : ℝ) ^ δ) : ℕ) : ℝ))) ∧
      ¬ Summable (fun n : ℕ ↦
        Λ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (d - 2) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨Λ, hΛ, hΛ_eq⟩ := exists_properLambdaSeq_log_pow d hd
  obtain ⟨hq, hbigO, hdiv⟩ := corollary_2_b_hyps hd hΛ hΛ_eq
  exact ⟨Λ, 2, hΛ, hq, one_lt_two, hbigO, hdiv⟩

/-- Boundary contrast at $d = 1$: for $d = 1$, $n / \log^{1 - 1} n = n = \mathrm{harmonicSeq}(n)$
gives $PBV_\Lambda = BV_H$, which IS a class of convergence on $T^1$ by Waterman–Sahakian's
theorem (`theorem_WS`). -/
theorem isClassOfConvergence_pbvLambda_one_log_pow_zero :
    (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) ^ (1 - 1)) = harmonicSeq ∧
    PBVLambda 1 harmonicSeq = BVH 1 ∧
    IsClassOfConvergence (torusClass (PBVLambda 1 harmonicSeq)) := by
  have hseq : (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ) ^ (1 - 1)) = harmonicSeq := by
    ext n; simp [harmonicSeq_apply]
  have hpbv : PBVLambda 1 harmonicSeq = BVH 1 := by
    ext f
    rw [mem_pbvLambda_iff_forall, mem_bvH_iff, mem_bvLambda_iff_forall_nonempty]
    constructor
    · intro hf α hα
      have hα0 : α = {0} := by
        ext i
        rw [Finset.mem_singleton, Subsingleton.elim i 0]
        exact ⟨fun _ ↦ rfl, fun _ ↦ by obtain ⟨j, hj⟩ := hα; rwa [Subsingleton.elim 0 j]⟩
      rw [hα0]
      exact hf 0
    · intro hf i
      exact hf {i} (Finset.singleton_nonempty i)
  refine ⟨hseq, hpbv, ?_⟩
  rw [hpbv]
  exact theorem_WS (Or.inl rfl)

end Papers.arxiv_1210_4440

end
end
