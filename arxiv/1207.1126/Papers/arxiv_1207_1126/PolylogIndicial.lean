module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "Two New Zeta Constants:
   Fractal String, Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function",
   arXiv:1207.1126v1, https://arxiv.org/abs/1207.1126v1. Original paper copyright (c) 2012 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1207_1126.PolylogODE

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# General Solution and Frobenius Indicial Equation of the Polylogarithm ODE

This module formalizes the general solution of the $(n + 1)$-th order polylogarithm differential
equation on $(0, 1)$ (Section 1.1.4, Eq (22)), together with the Frobenius indicial equation at the
regular singular point $t = 1$ (Section 1.1.4, Eq (25)), its Gamma-ratio representation, the
$(1 - t)^\rho$ indicial exponent limit, and its root structure $\{0, 1, \dots, n - 1\}$ with
repeated root $n - 1$ of multiplicity $2$ equal to the hypergeometric balance excess of
$\mathrm{Li}_n^F(t)$, from Stephen Crowley's preprint *Two New Zeta Constants: Fractal String,
Continued Fraction, and Hypergeometric Aspects of the Riemann Zeta Function* (`arXiv:1207.1126v1`).

## Main declarations

- **General solution on $(0, 1)$**: `Papers.arxiv_1207_1126.polylogGeneralSol`,
  `Papers.arxiv_1207_1126.polylogDiffOpReal_polylogGeneralSol_eq_zero`,
  `Papers.arxiv_1207_1126.polylogDiffOpReal_eq_zero_iff_exists_polylogGeneralSol`,
  `Papers.arxiv_1207_1126.polylogDiffOpReal_zero_eq_zero_iff`,
  `Papers.arxiv_1207_1126.polylogDiffOp_zero_const_one_ne_zero`.
- **Indicial polynomial & Gamma ratio**: `Papers.arxiv_1207_1126.polylogIndicial`,
  `Papers.arxiv_1207_1126.polylogIndicial_monic`,
  `Papers.arxiv_1207_1126.polylogIndicial_natDegree`,
  `Papers.arxiv_1207_1126.polylogIndicial_eval`, `Papers.arxiv_1207_1126.polylogIndicialGamma`,
  `Papers.arxiv_1207_1126.polylogIndicialGamma_eq_eval_polylogIndicial`.
- **Frobenius indicial limit & root multiplicities**:
  `Papers.arxiv_1207_1126.tendsto_polylogDiffOpReal_one_sub_cpow`,
  `Papers.arxiv_1207_1126.polylogIndicial_isRoot_iff`,
  `Papers.arxiv_1207_1126.polylogIndicial_roots`,
  `Papers.arxiv_1207_1126.polylogIndicial_rootMultiplicity`,
  `Papers.arxiv_1207_1126.polylogIndicial_rootMultiplicity_balance`.

## Source correspondence

- `TwoNewZetaConstants.tex`: Section 1.1.4 (Eqs (22) and (25)–(26)).

## Formalization notes

- In Section 1.1.4, Eq (22), the general solution includes a constant term $x$ for all $n$,
  whereas at
  $n = 0$ the ODE evaluates to $x$ on $x + y G_0(t)$ (witnessed in
  `polylogDiffOp_zero_const_one_ne_zero`).
-/

@[expose] public section

namespace Papers.arxiv_1207_1126

open Finset Filter Polynomial Set
open scoped Nat Real Topology

/-! ### 1. General Solution of the Polylogarithm Differential Equation on `(0, 1)` -/
section PolylogGeneralSolution

/-- General solution `x + y * G_n(t) + ∑_{m=1}^{n-1} z_m (log t)^m` (Section 1.1.4, Eq (22)). -/
noncomputable def polylogGeneralSol (n : ℕ) (x y : ℂ) (z : ℕ → ℂ) (t : ℂ) : ℂ :=
  x + y * polylogGenSolG n t + ∑ m ∈ Ico 1 n, z m * Complex.log t ^ m

/-- Definitional expansion of `polylogGeneralSol`. -/
theorem polylogGeneralSol_def (n : ℕ) (x y : ℂ) (z : ℕ → ℂ) (t : ℂ) :
    polylogGeneralSol n x y z t =
      x + y * polylogGenSolG n t + ∑ m ∈ Ico 1 n, z m * Complex.log t ^ m := rfl

private lemma iterEulerThetaOpReal_const_mul (k : ℕ) (c : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    iterEulerThetaOpReal k (fun s ↦ c * f s) t = c * iterEulerThetaOpReal k f t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have hfun : iterEulerThetaOpReal k (fun s ↦ c * f s) = fun s ↦ c * iterEulerThetaOpReal k f s :=
      _root_.funext ih
    rw [iterEulerThetaOpReal_succ, iterEulerThetaOpReal_succ, hfun, eulerThetaOpReal_apply,
      eulerThetaOpReal_apply, deriv_const_mul_field]; ring

private lemma iterEulerThetaOpReal_add (k : ℕ) {f g : ℝ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ k f t) (hg : ContDiffAt ℝ k g t) :
    iterEulerThetaOpReal k (fun s ↦ f s + g s) t =
      iterEulerThetaOpReal k f t + iterEulerThetaOpReal k g t := by
  rw [iterEulerThetaOpReal_eq_sum_stirlingSecond k (hf.add hg),
    iterEulerThetaOpReal_eq_sum_stirlingSecond k hf,
    iterEulerThetaOpReal_eq_sum_stirlingSecond k hg, ← sum_add_distrib]
  refine sum_congr rfl fun m hm ↦ ?_
  have hle : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show (fun s ↦ f s + g s) = f + g from rfl,
    iteratedDeriv_add (hf.of_le (by exact_mod_cast hle)) (hg.of_le (by exact_mod_cast hle))]; ring

private lemma iterEulerThetaOpReal_finset_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (F : ι → ℝ → ℂ) {t : ℝ} (hF : ∀ i ∈ s, ContDiffAt ℝ k (F i) t) :
    iterEulerThetaOpReal k (fun u ↦ ∑ i ∈ s, F i u) t =
      ∑ i ∈ s, iterEulerThetaOpReal k (F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    induction k generalizing t with
    | zero => rfl
    | succ k ih =>
      have h0 : iterEulerThetaOpReal k (fun _ ↦ (0 : ℂ)) = fun _ ↦ 0 :=
        _root_.funext (fun u ↦ ih (fun _ h ↦ False.elim (Finset.notMem_empty _ h)))
      rw [iterEulerThetaOpReal_succ, h0, eulerThetaOpReal_apply, deriv_const', mul_zero]
  | @insert i s hi ih =>
    have hF' : ∀ j ∈ s, ContDiffAt ℝ k (F j) t := fun j hj ↦ hF j (mem_insert_of_mem hj)
    rw [show (fun u ↦ ∑ j ∈ insert i s, F j u) = fun u ↦ F i u + ∑ j ∈ s, F j u from
        _root_.funext fun u ↦ sum_insert hi,
      iterEulerThetaOpReal_add k (hF i (mem_insert_self i s))
        (ContDiffAt.sum fun j hj ↦ hF' j hj), ih hF', sum_insert hi]

private lemma iterEulerThetaOpReal_congr_nhds (k : ℕ) {f g : ℝ → ℂ} {t : ℝ} (h : f =ᶠ[𝓝 t] g) :
    iterEulerThetaOpReal k f =ᶠ[𝓝 t] iterEulerThetaOpReal k g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds] with s hs
    rw [iterEulerThetaOpReal_succ, iterEulerThetaOpReal_succ, eulerThetaOpReal_apply,
      eulerThetaOpReal_apply, hs.deriv_eq]

private lemma iterEulerThetaOpReal_polylogGenSolG :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      iterEulerThetaOpReal n (fun s : ℝ ↦ polylogGenSolG n (s : ℂ)) t = -polylogGenSolG 0 (t : ℂ)
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, t, ht => by
    rw [iterEulerThetaOpReal_succ, iterEulerThetaOpReal_zero, eulerThetaOpReal_apply,
      (hasDerivAt_polylogGenSolG_one_ofReal ht).deriv, polylogGenSolG_zero]
    have h1t : 1 - (t : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith [ht.2]
    have ht1 : (t : ℂ) - 1 ≠ 0 := fun h0 ↦ h1t (by linear_combination -h0)
    rw [mul_one_div, ← neg_div, div_eq_div_iff ht1 h1t]; ring
  | n + 2, _, t, ht => by
    have hev : eulerThetaOpReal (fun s : ℝ ↦ polylogGenSolG (n + 2) (s : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ polylogGenSolG (n + 1) (s : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [eulerThetaOpReal_apply,
        (hasDerivAt_polylogGenSolG_ofReal (n := n + 2) (by omega) hs).deriv,
        show n + 2 - 1 = n + 1 by omega, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs.1.ne')]
    have hstep : iterEulerThetaOpReal (n + 2) (fun s : ℝ ↦ polylogGenSolG (n + 2) (s : ℂ)) t =
        iterEulerThetaOpReal (n + 1)
          (eulerThetaOpReal (fun s : ℝ ↦ polylogGenSolG (n + 2) (s : ℂ))) t := by
      rw [iterEulerThetaOpReal_def, iterEulerThetaOpReal_def, Function.iterate_succ_apply]
    rw [hstep, (iterEulerThetaOpReal_congr_nhds (n + 1) hev).eq_of_nhds]
    exact iterEulerThetaOpReal_polylogGenSolG (by omega) ht

private lemma eulerThetaOpReal_polylogGenSolG_zero {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((t : ℂ) - 1) * eulerThetaOpReal (fun s : ℝ ↦ polylogGenSolG 0 (s : ℂ)) t +
      polylogGenSolG 0 (t : ℂ) = 0 := by
  have h1t : 1 - (t : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith [ht.2]
  have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id' t).ofReal_comp
  have hd : HasDerivAt (fun s : ℝ ↦ polylogGenSolG 0 (s : ℂ)) (1 / (1 - (t : ℂ)) ^ 2) t := by
    refine ((hid.fun_div ((hasDerivAt_const t (1 : ℂ)).fun_sub hid) h1t).congr_of_eventuallyEq
      (Filter.EventuallyEq.of_eq (funext fun s ↦ (polylogGenSolG_zero (s : ℂ)).symm))).congr_deriv
      ?_
    field_simp [h1t]; ring
  rw [eulerThetaOpReal_apply, hd.deriv, polylogGenSolG_zero]; field_simp [h1t]; ring

private lemma contDiffAt_log_pow_ofReal (m k : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ k (fun s : ℝ ↦ Complex.log (s : ℂ) ^ m) t := by
  have hev : (fun s : ℝ ↦ Complex.log (s : ℂ) ^ m) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (Real.log s : ℂ) ^ m := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; rw [Complex.ofReal_log hs.le]
  exact (((Complex.ofRealCLM.contDiff.contDiffAt.comp t
    (Real.contDiffAt_log.mpr ht.ne')).pow m)).congr_of_eventuallyEq hev

private lemma iterEulerThetaOpReal_log_pow_eq_factorial :
    ∀ (m : ℕ) {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
      iterEulerThetaOpReal m (fun s : ℝ ↦ Complex.log (s : ℂ) ^ m) t = (m ! : ℂ)
  | 0, _, _ => by simp
  | m + 1, t, ht => by
    have hev : eulerThetaOpReal (fun s : ℝ ↦ Complex.log (s : ℂ) ^ (m + 1)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ ((m + 1 : ℂ)) * Complex.log (s : ℂ) ^ m := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hlog : HasDerivAt (fun u : ℝ ↦ Complex.log (u : ℂ)) (s : ℂ)⁻¹ s := by
        have hev_s : (fun u : ℝ ↦ Complex.log (u : ℂ)) =ᶠ[𝓝 s] fun u : ℝ ↦ (Real.log u : ℂ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs.1] with u hu; rw [Complex.ofReal_log hu.le]
        simpa only [Complex.ofReal_inv] using
          (Real.hasDerivAt_log hs.1.ne').ofReal_comp.congr_of_eventuallyEq hev_s
      rw [eulerThetaOpReal_apply, (hlog.fun_pow (m + 1)).deriv, Nat.add_sub_cancel]
      field_simp [Complex.ofReal_ne_zero.mpr hs.1.ne']; push_cast; ring
    have hstep : iterEulerThetaOpReal (m + 1) (fun s : ℝ ↦ Complex.log (s : ℂ) ^ (m + 1)) t =
        iterEulerThetaOpReal m
          (eulerThetaOpReal (fun s : ℝ ↦ Complex.log (s : ℂ) ^ (m + 1))) t := by
      rw [iterEulerThetaOpReal_def, iterEulerThetaOpReal_def, Function.iterate_succ_apply]
    rw [hstep, (iterEulerThetaOpReal_congr_nhds m hev).eq_of_nhds,
      iterEulerThetaOpReal_const_mul, iterEulerThetaOpReal_log_pow_eq_factorial m ht,
      Nat.factorial_succ]; push_cast; ring

private lemma iterEulerThetaOpReal_log_pow_of_lt {m k : ℕ} (hmk : m < k) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    iterEulerThetaOpReal k (fun s : ℝ ↦ Complex.log (s : ℂ) ^ m) t = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hmk; clear hmk
  induction r generalizing t with
  | zero =>
    have hev : iterEulerThetaOpReal m (fun s : ℝ ↦ Complex.log (s : ℂ) ^ m) =ᶠ[𝓝 t]
        fun _ ↦ (m ! : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact iterEulerThetaOpReal_log_pow_eq_factorial m hs
    rw [Nat.zero_add, iterEulerThetaOpReal_succ, eulerThetaOpReal_apply, hev.deriv_eq,
      deriv_const', mul_zero]
  | succ r ih =>
    have hev : iterEulerThetaOpReal (r + (m + 1)) (fun s : ℝ ↦ Complex.log (s : ℂ) ^ m) =ᶠ[𝓝 t]
        fun _ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact ih hs
    rw [show r + 1 + m.succ = (r + (m + 1)) + 1 by omega, iterEulerThetaOpReal_succ,
      eulerThetaOpReal_apply, hev.deriv_eq, deriv_const', mul_zero]

private lemma iterEulerThetaOpReal_const_succ :
    ∀ (k : ℕ) (c : ℂ) (t : ℝ), iterEulerThetaOpReal (k + 1) (fun _ ↦ c) t = 0
  | 0, _, _ => by simp [eulerThetaOpReal_apply]
  | k + 1, c, t => by
    have hfun : iterEulerThetaOpReal (k + 1) (fun _ ↦ c) = fun _ ↦ 0 :=
      _root_.funext (iterEulerThetaOpReal_const_succ k c)
    rw [iterEulerThetaOpReal_succ, hfun, eulerThetaOpReal_apply, deriv_const', mul_zero]

/-- Soundness of `polylogGeneralSol n x y z` on `(0, 1)` for `1 ≤ n`. -/
theorem polylogDiffOpReal_polylogGeneralSol_eq_zero {n : ℕ} (hn : 1 ≤ n) (x y : ℂ) (z : ℕ → ℂ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    polylogDiffOpReal n (fun s : ℝ ↦ polylogGeneralSol n x y z (s : ℂ)) t = 0 := by
  let f : ℝ → ℂ := fun s ↦ polylogGeneralSol n x y z (s : ℂ)
  have hf_cd : ∀ k : ℕ, ContDiffAt ℝ k f t := fun k ↦
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_polylogGenSolG_ofReal n k ht))).add
      (ContDiffAt.sum fun m _ ↦ contDiffAt_const.mul (contDiffAt_log_pow_ofReal m k ht.1))
  have htheta : ∀ k : ℕ, n ≤ k → iterEulerThetaOpReal k f t =
      y * iterEulerThetaOpReal k (fun s : ℝ ↦ polylogGenSolG n (s : ℂ)) t := fun k hnk ↦ by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    have h1 : ContDiffAt ℝ (r + 1) (fun _ : ℝ ↦ x) t := contDiffAt_const
    have h2 : ContDiffAt ℝ (r + 1) (fun s : ℝ ↦ y * polylogGenSolG n (s : ℂ)) t :=
      contDiffAt_const.mul (contDiffAt_polylogGenSolG_ofReal n (r + 1) ht)
    have h3 : ContDiffAt ℝ (r + 1) (fun s : ℝ ↦ ∑ m ∈ Ico 1 n, z m * Complex.log (s : ℂ) ^ m) t :=
      ContDiffAt.sum fun m _ ↦ contDiffAt_const.mul (contDiffAt_log_pow_ofReal m (r + 1) ht.1)
    rw [show f = fun s : ℝ ↦ (x + y * polylogGenSolG n (s : ℂ)) +
          ∑ m ∈ Ico 1 n, z m * Complex.log (s : ℂ) ^ m by
        funext s; dsimp only [f]; rw [polylogGeneralSol_def],
      iterEulerThetaOpReal_add (r + 1) (h1.add h2) h3, iterEulerThetaOpReal_add (r + 1) h1 h2,
      iterEulerThetaOpReal_const_succ, zero_add, iterEulerThetaOpReal_const_mul,
      iterEulerThetaOpReal_finset_sum _ (r + 1) _
        (fun m _ ↦ contDiffAt_const.mul (contDiffAt_log_pow_ofReal m (r + 1) ht.1)),
      sum_eq_zero (fun m hm ↦ by
        rw [iterEulerThetaOpReal_const_mul,
          iterEulerThetaOpReal_log_pow_of_lt (by have := (Finset.mem_Ico.mp hm).2; omega) ht,
          mul_zero]), add_zero]
  have hfac := mul_sq_polylogDiffOpReal_eq hn (hf_cd (n + 1))
  have hG_n := iterEulerThetaOpReal_polylogGenSolG hn ht
  have hG_n1 : iterEulerThetaOpReal (n + 1) (fun s : ℝ ↦ polylogGenSolG n (s : ℂ)) t =
      -eulerThetaOpReal (fun s : ℝ ↦ polylogGenSolG 0 (s : ℂ)) t := by
    have hev : iterEulerThetaOpReal n (fun s : ℝ ↦ polylogGenSolG n (s : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ -polylogGenSolG 0 (s : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact iterEulerThetaOpReal_polylogGenSolG hn hs
    rw [iterEulerThetaOpReal_succ, eulerThetaOpReal_apply, hev.deriv_eq, deriv.fun_neg,
      eulerThetaOpReal_apply]; ring
  rw [htheta (n + 1) (Nat.le_succ n), htheta n le_rfl, hG_n, hG_n1] at hfac
  have hzero : ((t : ℂ) - 1) * (y * -eulerThetaOpReal (fun s : ℝ ↦ polylogGenSolG 0 (s : ℂ)) t) +
      y * -polylogGenSolG 0 (t : ℂ) = 0 := by
    linear_combination -y * eulerThetaOpReal_polylogGenSolG_zero ht
  rw [hzero] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht.1.ne'))

private lemma exists_poly_log_of_iterEulerThetaOpReal_eq_zero :
    ∀ (k : ℕ), 1 ≤ k → ∀ {h : ℝ → ℂ}, (∀ t ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ k h t) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, iterEulerThetaOpReal k h t = 0) →
      ∃ (x : ℂ) (z : ℕ → ℂ), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        h t = x + ∑ m ∈ Ico 1 k, z m * Complex.log (t : ℂ) ^ m
  | 0, hk, _, _, _ => absurd hk (by omega)
  | 1, _, h, hh_cd, hh0 => by
    have hderiv0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv h t = 0 := fun t ht ↦ by
      have h1 := hh0 t ht
      rw [iterEulerThetaOpReal_succ, iterEulerThetaOpReal_zero, eulerThetaOpReal_apply] at h1
      exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr ht.1.ne')
    have hconst : ∀ t ∈ Set.Ioo (0 : ℝ) 1, h t = h (1 / 2) := fun t ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ ((hh_cd s hs).differentiableAt (by simp)).differentiableWithinAt)
        hderiv0 ht (by constructor <;> norm_num)
    exact ⟨h (1 / 2), fun _ ↦ 0, fun t ht ↦ by simp [hconst t ht]⟩
  | k + 2, _, h, hh_cd, hh0 => by
    have hk1_cd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ (k + 1) h t := fun t ht ↦
      (hh_cd t ht).of_le (by exact_mod_cast Nat.le_succ (k + 1))
    have htheta_deriv0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (iterEulerThetaOpReal (k + 1) h) t = 0 :=
      fun t ht ↦ by
        have h1 := hh0 t ht; rw [iterEulerThetaOpReal_succ, eulerThetaOpReal_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr ht.1.ne')
    set C : ℂ := iterEulerThetaOpReal (k + 1) h (1 / 2)
    have htheta_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, iterEulerThetaOpReal (k + 1) h t = C :=
      fun t ht ↦ isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (differentiableAt_iterEulerThetaOpReal (k + 1)
          (hh_cd s hs)).differentiableWithinAt)
        htheta_deriv0 ht (by constructor <;> norm_num)
    let c : ℂ := C / ((k + 1 : ℕ)! : ℂ)
    let h' : ℝ → ℂ := fun s ↦ h s - c * Complex.log (s : ℂ) ^ (k + 1)
    have hh'_cd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ (k + 1) h' t := fun t ht ↦
      (hk1_cd t ht).sub (contDiffAt_const.mul (contDiffAt_log_pow_ofReal (k + 1) (k + 1) ht.1))
    have hh'0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, iterEulerThetaOpReal (k + 1) h' t = 0 := fun t ht ↦ by
      rw [show h' = fun s ↦ h s + (-c) * Complex.log (s : ℂ) ^ (k + 1) from _root_.funext fun _ ↦
        by ring,
        iterEulerThetaOpReal_add (k + 1) (hk1_cd t ht)
          (contDiffAt_const.mul (contDiffAt_log_pow_ofReal (k + 1) (k + 1) ht.1)),
        htheta_const t ht, iterEulerThetaOpReal_const_mul,
        iterEulerThetaOpReal_log_pow_eq_factorial (k + 1) ht]
      dsimp only [c]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))]; ring
    obtain ⟨x, z, hz⟩ :=
      exists_poly_log_of_iterEulerThetaOpReal_eq_zero (k + 1) (by omega) hh'_cd hh'0
    refine ⟨x, Function.update z (k + 1) c, fun t ht ↦ ?_⟩
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), Function.update_self,
      sum_congr rfl (fun m hm ↦ by rw [Function.update_of_ne (Finset.mem_Ico.mp hm).2.ne])]
    linear_combination hz t ht

private lemma exists_eq_mul_polylogGenSolG_zero_of_euler {u : ℝ → ℂ}
    (hu_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u t)
    (heul : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ((t : ℂ) - 1) * eulerThetaOpReal u t + u t = 0) :
    ∃ c₀ : ℂ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, u t = c₀ * polylogGenSolG 0 (t : ℂ) := by
  let v : ℝ → ℂ := fun s ↦ ((1 - (s : ℂ)) / (s : ℂ)) * u s
  have hv_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ v t ∧ deriv v t = 0 := fun t ht ↦ by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id' t).ofReal_comp
    have hrat : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) / (s : ℂ)) (-(t : ℂ)⁻¹ ^ 2) t := by
      refine (((hasDerivAt_const t (1 : ℂ)).fun_sub hc).fun_div hc ht0).congr_deriv ?_
      field_simp [ht0]; ring
    have hmul := hrat.fun_mul (hu_diff t ht).hasDerivAt
    have h0 := heul t ht; rw [eulerThetaOpReal_apply] at h0
    refine ⟨hmul.differentiableAt, ?_⟩
    rw [hmul.deriv]; field_simp [ht0]; linear_combination -h0
  have hv_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, v t = v (1 / 2) := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hv_deriv s hs).1.differentiableWithinAt)
      (fun s hs ↦ (hv_deriv s hs).2) ht (by constructor <;> norm_num)
  refine ⟨v (1 / 2), fun t ht ↦ ?_⟩
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have h1t : 1 - (t : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this; linarith [ht.2]
  have hvc : (1 - (t : ℂ)) / (t : ℂ) * u t = v (1 / 2) := hv_const t ht
  rw [polylogGenSolG_zero]; field_simp [ht0, h1t] at hvc ⊢; linear_combination hvc

/-- **General solution soundness and completeness on `(0, 1)`** (Section 1.1.4, Eq (22)):
for `1 ≤ n` and any `C^(n+1)` function `f : ℝ → ℂ` on `(0, 1)`, `polylogDiffOpReal n f t = 0`
on `(0, 1)` iff `f t = polylogGeneralSol n x y z (t : ℂ)` on `(0, 1)`. -/
theorem polylogDiffOpReal_eq_zero_iff_exists_polylogGeneralSol {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℂ} (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ (n + 1) f t) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, polylogDiffOpReal n f t = 0) ↔
      ∃ (x y : ℂ) (z : ℕ → ℂ), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        f t = polylogGeneralSol n x y z (t : ℂ) := by
  constructor
  · intro hode
    let u : ℝ → ℂ := iterEulerThetaOpReal n f
    have hu_eul : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ((t : ℂ) - 1) * eulerThetaOpReal u t + u t = 0 :=
      fun t ht ↦ by
        have hfac := mul_sq_polylogDiffOpReal_eq hn (hf t ht)
        rw [hode t ht, mul_zero, iterEulerThetaOpReal_succ] at hfac
        exact hfac.symm
    obtain ⟨c₀, hu_eq⟩ := exists_eq_mul_polylogGenSolG_zero_of_euler
      (fun t ht ↦ differentiableAt_iterEulerThetaOpReal n (hf t ht)) hu_eul
    let y : ℂ := -c₀
    let h : ℝ → ℂ := fun s ↦ f s - y * polylogGenSolG n (s : ℂ)
    have hh_cd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ n h t := fun t ht ↦
      ((hf t ht).of_le (by exact_mod_cast Nat.le_succ n)).sub
        (contDiffAt_const.mul (contDiffAt_polylogGenSolG_ofReal n n ht))
    have hh0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, iterEulerThetaOpReal n h t = 0 := fun t ht ↦ by
      rw [show h = fun s : ℝ ↦ f s + (-y) * polylogGenSolG n (s : ℂ) from
          _root_.funext fun _ ↦ by ring,
        iterEulerThetaOpReal_add n ((hf t ht).of_le (by exact_mod_cast Nat.le_succ n))
          (contDiffAt_const.mul (contDiffAt_polylogGenSolG_ofReal n n ht)),
        iterEulerThetaOpReal_const_mul, iterEulerThetaOpReal_polylogGenSolG hn ht]
      rw [hu_eq t ht]; dsimp only [y]; ring
    obtain ⟨x, z, hz⟩ := exists_poly_log_of_iterEulerThetaOpReal_eq_zero n hn hh_cd hh0
    exact ⟨x, y, z, fun t ht ↦ by rw [polylogGeneralSol_def]; linear_combination hz t ht⟩
  · rintro ⟨x, y, z, hsol⟩ t ht
    have hev : f =ᶠ[𝓝 t] fun s : ℝ ↦ polylogGeneralSol n x y z (s : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hsol s hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [polylogDiffOpReal_succ_apply, hev.deriv_eq]
    have hcongr : deriv (fun s : ℝ ↦ polylogGeneralSol (m + 1) x y z (s : ℂ)) t +
        ∑ k ∈ Ico 2 (m + 3), iteratedDeriv k f t *
          ((t : ℂ) ^ (k - 1) * (Nat.stirlingSecond (m + 2) k : ℂ) -
            (t : ℂ) ^ (k - 2) * (rStirlingSecond 2 (m + 2) k : ℂ)) =
        polylogDiffOpReal (m + 1) (fun s : ℝ ↦ polylogGeneralSol (m + 1) x y z (s : ℂ)) t := by
      rw [polylogDiffOpReal_succ_apply]; congr 1
      exact sum_congr rfl fun k _ ↦ by rw [(hev.iteratedDeriv k).eq_of_nhds]
    rw [hcongr]; exact polylogDiffOpReal_polylogGeneralSol_eq_zero hn x y z ht

/-- Zeroth-order general solution characterization on `(0, 1)`. -/
theorem polylogDiffOpReal_zero_eq_zero_iff {f : ℝ → ℂ}
    (hf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 1 f t) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, polylogDiffOpReal 0 f t = 0) ↔
      ∃ y : ℂ, ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = y * polylogGenSolG 0 (t : ℂ) := by
  constructor
  · intro hode
    exact exists_eq_mul_polylogGenSolG_zero_of_euler
      (fun t ht ↦ (hf t ht).differentiableAt (by simp))
      (fun t ht ↦ by rw [← iterEulerThetaOpReal_zero f, ← iterEulerThetaOpReal_succ,
        ← polylogDiffOpReal_zero_eq]; exact hode t ht)
  · rintro ⟨y, hy⟩ t ht
    have hev : f =ᶠ[𝓝 t] fun s : ℝ ↦ y * polylogGenSolG 0 (s : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hy s hs
    rw [polylogDiffOpReal_zero_eq, iterEulerThetaOpReal_zero, iterEulerThetaOpReal_succ,
      iterEulerThetaOpReal_zero, hev.eq_of_nhds,
      show eulerThetaOpReal f t = y * eulerThetaOpReal (fun s : ℝ ↦ polylogGenSolG 0 (s : ℂ)) t by
        rw [eulerThetaOpReal_apply, eulerThetaOpReal_apply, hev.deriv_eq, deriv_const_mul_field]
        ring]
    linear_combination y * eulerThetaOpReal_polylogGenSolG_zero ht

/-- Counterexample showing that at `n = 0`, the constant `x` in Eq (22) must vanish. -/
theorem polylogDiffOp_zero_const_one_ne_zero (t : ℂ) :
    polylogDiffOp 0 (fun _ ↦ 1) t ≠ 0 := by simp [polylogDiffOp_def]

end PolylogGeneralSolution

/-! ### 2. Indicial Equation at `t = 1` and Multiplicities -/
section PolylogIndicialEquation

/-- Monic indicial polynomial of the polylogarithm ODE at `t = 1` (Section 1.1.4, Eq (25)). -/
noncomputable def polylogIndicial (n : ℕ) : ℂ[X] :=
  (∏ k ∈ range (n - 1), (X - C (k : ℂ))) * (X - C ((n - 1 : ℕ) : ℂ)) ^ 2

/-- Definitional expansion of `polylogIndicial`. -/
theorem polylogIndicial_def (n : ℕ) :
    polylogIndicial n =
      (∏ k ∈ range (n - 1), (X - C (k : ℂ))) * (X - C ((n - 1 : ℕ) : ℂ)) ^ 2 := rfl

/-- `polylogIndicial n` is monic. -/
theorem polylogIndicial_monic (n : ℕ) : (polylogIndicial n).Monic :=
  (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).mul ((monic_X_sub_C _).pow 2)

/-- For `1 ≤ n`, `polylogIndicial n` has degree `n + 1`. -/
theorem polylogIndicial_natDegree {n : ℕ} (hn : 1 ≤ n) :
    (polylogIndicial n).natDegree = n + 1 := by
  have hp1 : (∏ k ∈ range (n - 1), (X - C (k : ℂ))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hp2 : ((X - C ((n - 1 : ℕ) : ℂ)) ^ 2).Monic := (monic_X_sub_C _).pow 2
  rw [polylogIndicial_def, natDegree_mul hp1.ne_zero hp2.ne_zero,
    natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _), Polynomial.natDegree_pow]
  simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one]; omega

/-- Pointwise evaluation of `polylogIndicial n`. -/
@[simp, grind =] theorem polylogIndicial_eval (n : ℕ) (t : ℂ) :
    (polylogIndicial n).eval t =
      (∏ k ∈ range (n - 1), (t - (k : ℂ))) * (t - ((n - 1 : ℕ) : ℂ)) ^ 2 := by
  rw [polylogIndicial_def, eval_mul, eval_prod, eval_pow]; simp

/-- Gamma-ratio expression for the indicial equation at `t = 1` (Section 1.1.4, Eq (25)). -/
noncomputable def polylogIndicialGamma (n : ℕ) (t : ℂ) : ℂ :=
  -(t * (-1 : ℂ) ^ (n - 1) * Complex.Gamma ((n : ℂ) - 1 - t) * (t - (n : ℂ) + 1) ^ 2 /
    Complex.Gamma (1 - t))

/-- Definitional expansion of `polylogIndicialGamma`. -/
theorem polylogIndicialGamma_def (n : ℕ) (t : ℂ) :
    polylogIndicialGamma n t =
      -(t * (-1 : ℂ) ^ (n - 1) * Complex.Gamma ((n : ℂ) - 1 - t) * (t - (n : ℂ) + 1) ^ 2 /
        Complex.Gamma (1 - t)) := rfl

/-- Evaluation of `polylogIndicialGamma` at `t = 0`. -/
@[simp, grind =] theorem polylogIndicialGamma_zero_right (n : ℕ) :
    polylogIndicialGamma n 0 = 0 := by simp [polylogIndicialGamma_def]

private lemma gamma_add_nat_eq_prod (s : ℂ) (hs : ∀ k : ℕ, s + (k : ℂ) ≠ 0) (m : ℕ) :
    Complex.Gamma (s + (m : ℂ)) = (∏ j ∈ range m, (s + (j : ℂ))) * Complex.Gamma s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ (hs m), ih]; ring

/-- Agreement of `polylogIndicialGamma` with `(polylogIndicial n).eval t` away from poles. -/
theorem polylogIndicialGamma_eq_eval_polylogIndicial {n : ℕ} (hn : 1 ≤ n) {t : ℂ}
    (ht : ∀ m : ℕ, 1 - t ≠ -(m : ℂ)) :
    polylogIndicialGamma n t = (polylogIndicial n).eval t := by
  have hG1t : Complex.Gamma (1 - t) ≠ 0 := Complex.Gamma_ne_zero ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases r with
  | zero =>
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have hG_rec : Complex.Gamma (1 - t) = (-t) * Complex.Gamma (-t) := by
        simpa [sub_eq_add_neg, add_comm] using Complex.Gamma_add_one (-t) (neg_ne_zero.mpr ht0)
      have hGnt : Complex.Gamma (-t) ≠ 0 := fun h0 ↦ hG1t (by rw [hG_rec, h0, mul_zero])
      rw [polylogIndicialGamma_def, polylogIndicial_eval]
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, sub_self,
        zero_sub, range_zero, Nat.cast_zero, sub_zero]
      rw [hG_rec]; field_simp [ht0, hGnt]; ring
  | succ m =>
    have hs : ∀ j : ℕ, (1 - t) + (j : ℂ) ≠ 0 := fun j h0 ↦ by
      cases j with
      | zero => exact ht 0 (by simp; linear_combination h0)
      | succ j => exact ht (j + 1) (by push_cast at h0 ⊢; linear_combination h0)
    have hG := gamma_add_nat_eq_prod (1 - t) hs m
    have hprod_eq : ∏ j ∈ range m, ((1 - t) + (j : ℂ)) =
        (-1 : ℂ) ^ m * ∏ j ∈ range m, (t - ((j + 1 : ℕ) : ℂ)) := by
      calc ∏ j ∈ range m, ((1 - t) + (j : ℂ))
          = ∏ j ∈ range m, ((-1 : ℂ) * (t - ((j + 1 : ℕ) : ℂ))) :=
            prod_congr rfl fun j _ ↦ by push_cast; ring
        _ = (-1 : ℂ) ^ m * ∏ j ∈ range m, (t - ((j + 1 : ℕ) : ℂ)) := by
            rw [prod_mul_distrib, prod_const, card_range]
    have hprod_shift : ∏ k ∈ range (m + 1), (t - (k : ℂ)) =
        t * ∏ j ∈ range m, (t - ((j + 1 : ℕ) : ℂ)) := by rw [prod_range_succ']; simp [mul_comm]
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
    rw [polylogIndicialGamma_def, polylogIndicial_eval, show ((m + 1 + 1 : ℕ) : ℂ) - 1 - t =
        (1 - t) + (m : ℂ) by push_cast; ring, hG, hprod_eq,
      show m + 1 + 1 - 1 = m + 1 by omega, pow_succ (-1 : ℂ) m, hprod_shift,
      show (t - ((m + 1 + 1 : ℕ) : ℂ) + 1) ^ 2 = (t - ((m + 1 : ℕ) : ℂ)) ^ 2 by push_cast; ring,
      ← neg_div, div_eq_iff hG1t]
    linear_combination (t * (∏ j ∈ range m, (t - ((j + 1 : ℕ) : ℂ))) *
      (t - ((m + 1 : ℕ) : ℂ)) ^ 2 * Complex.Gamma (1 - t)) * hsign

private noncomputable def fallingProd (ρ : ℂ) (m : ℕ) : ℂ := ∏ j ∈ range m, (ρ - (j : ℂ))

private lemma fallingProd_succ_left (ρ : ℂ) (m : ℕ) :
    fallingProd ρ (m + 1) = ρ * fallingProd (ρ - 1) m := by
  rw [fallingProd, prod_range_succ', fallingProd, mul_comm]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  congr 1; exact prod_congr rfl fun _ _ ↦ by ring

private lemma iteratedDeriv_one_sub_cpow : ∀ (m : ℕ) (ρ : ℂ) {t : ℝ}, t < 1 →
    iteratedDeriv m (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ ρ) t =
      (-1 : ℂ) ^ m * fallingProd ρ m * ((1 - t : ℝ) : ℂ) ^ (ρ - (m : ℂ))
  | 0, _, _, _ => by simp [fallingProd]
  | m + 1, ρ, t, ht => by
    have hev : deriv (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ ρ) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (-ρ) * ((1 - s : ℝ) : ℂ) ^ (ρ - 1) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      have hslit := Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hs)
      have hfd := ((Complex.hasStrictDerivAt_cpow_const hslit
        (c := ρ)).hasDerivAt.comp_ofReal).scomp s ((hasDerivAt_id' s).const_sub (1 : ℝ))
      have hd : HasDerivAt (fun u : ℝ ↦ ((1 - u : ℝ) : ℂ) ^ ρ)
          ((-ρ) * ((1 - s : ℝ) : ℂ) ^ (ρ - 1)) s := by
        refine hfd.congr_deriv ?_
        simp only [neg_smul, one_smul]; ring
      exact hd.deriv
    rw [iteratedDeriv_succ', (hev.iteratedDeriv m).eq_of_nhds,
      iteratedDeriv_const_mul_field (-ρ) _, iteratedDeriv_one_sub_cpow m (ρ - 1) ht,
      fallingProd_succ_left, pow_succ', Nat.cast_succ, sub_sub, add_comm (1 : ℂ) (m : ℂ)]
    ring

/-- **Frobenius indicial limit at `t = 1`** connecting `polylogIndicial n` to `polylogDiffOpReal n`.
-/
theorem tendsto_polylogDiffOpReal_one_sub_cpow {n : ℕ} (hn : 1 ≤ n) (ρ : ℂ) :
    Tendsto (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ ((n : ℂ) - ρ) *
        polylogDiffOpReal n (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) ^ ρ) t)
      (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ n * (polylogIndicial n).eval ρ)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let gFun : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) ^ ρ
  have hc_lim : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (k : ℂ)) (𝓝[<] 1) (𝓝 0) := fun k hk ↦ by
    have hre : Tendsto (fun t : ℝ ↦ ((1 - t) ^ k : ℝ)) (𝓝[<] 1) (𝓝 0) := by
      simpa [zero_pow (by omega : k ≠ 0)] using
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ k) 1).tendsto.mono_left
          nhdsWithin_le_nhds
    refine ((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hre).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t _; rw [Complex.cpow_natCast]; simp
  have ht1 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio 1))
  let L : ℕ → ℂ := fun m ↦ if m = r + 1 then (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 1)
    else if m = r + 2 then (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 2) else 0
  have hm_tend : ∀ m ∈ Finset.Ico 1 (r + 3),
      Tendsto (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (((r + 1 : ℕ) : ℂ) - ρ) * iteratedDeriv m gFun t *
          (if m = 1 then (1 : ℂ)
           else (t : ℂ) ^ (m - 1) * (Nat.stirlingSecond (r + 2) m : ℂ) -
             (t : ℂ) ^ (m - 2) * (rStirlingSecond 2 (r + 2) m : ℂ))) (𝓝[<] 1) (𝓝 (L m)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm2 : m ≤ r + 2 := by have := (Finset.mem_Ico.mp hm).2; omega
    have hpow_mul : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ((1 - t : ℝ) : ℂ) ^ (((r + 1 : ℕ) : ℂ) - ρ) * ((1 - t : ℝ) : ℂ) ^ (ρ - (m : ℂ)) =
          ((1 - t : ℝ) : ℂ) ^ (((r + 1 : ℕ) : ℂ) - (m : ℂ)) := fun t ht ↦ by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by linarith [ht.2]))]; congr 1; ring
    by_cases hmr1 : m = r + 1
    · subst hmr1
      have hcoeff : Tendsto (fun t : ℝ ↦ if r + 1 = 1 then (1 : ℂ)
          else (t : ℂ) ^ (r + 1 - 1) * (Nat.stirlingSecond (r + 2) (r + 1) : ℂ) -
            (t : ℂ) ^ (r + 1 - 2) * (rStirlingSecond 2 (r + 2) (r + 1) : ℂ)) (𝓝[<] 1) (𝓝 1) := by
        cases r with
        | zero => simp
        | succ k =>
          have hst_z := congrArg (Int.cast (R := ℂ))
            (rStirlingSecond_two_int_eq_sub (k := k + 3) (by omega) (k + 2))
          push_cast at hst_z
          have hlim_val : (Nat.stirlingSecond (k + 3) (k + 2) : ℂ) -
              (rStirlingSecond 2 (k + 3) (k + 2) : ℂ) = 1 := by
            rw [hst_z, sub_sub_cancel, Nat.stirlingSecond_self, Nat.cast_one]
          have hsub := ((ht1.pow (k + 1)).mul (tendsto_const_nhds (x :=
            (Nat.stirlingSecond (k + 3) (k + 2) : ℂ)))).sub
            ((ht1.pow k).mul (tendsto_const_nhds (x := (rStirlingSecond 2 (k + 3) (k + 2) : ℂ))))
          rw [one_pow, one_pow, one_mul, one_mul, hlim_val] at hsub
          simp only [show k + 1 + 1 ≠ 1 by omega, ↓reduceIte,
            show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega]
          exact hsub
      have hres := (tendsto_const_nhds (x := (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 1))).mul hcoeff
      rw [mul_one] at hres
      have hL : L (r + 1) = (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 1) := by simp [L]
      rw [hL]; refine hres.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      rw [iteratedDeriv_one_sub_cpow (r + 1) ρ ht.2]
      have hp := hpow_mul t ht; rw [sub_self, Complex.cpow_zero] at hp
      linear_combination -((-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 1) *
        (if r + 1 = 1 then (1 : ℂ)
         else (t : ℂ) ^ (r + 1 - 1) * (Nat.stirlingSecond (r + 2) (r + 1) : ℂ) -
           (t : ℂ) ^ (r + 1 - 2) * (rStirlingSecond 2 (r + 2) (r + 1) : ℂ))) * hp
    · by_cases hmr2 : m = r + 2
      · subst hmr2
        have hst2 : rStirlingSecond 2 (r + 2) (r + 2) = 1 := by
          rw [rStirlingSecond_two_eq_sub (by omega), Nat.stirlingSecond_self,
            show r + 2 - 1 = r + 1 by omega,
            Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self (r + 1))]
        have hlim_t : Tendsto (fun t : ℝ ↦ (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 2) *
            (t : ℂ) ^ r) (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 2))) := by
          simpa using (tendsto_const_nhds (x := (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 2))).mul
            (ht1.pow r)
        have hL : L (r + 2) = (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 2) := by simp [L]
        rw [hL]; refine hlim_t.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hne : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.2])
        have hcp : ((1 - t : ℝ) : ℂ) ^ (((r + 1 : ℕ) : ℂ) - ρ) *
            ((1 - t : ℝ) : ℂ) ^ (ρ - ((r + 2 : ℕ) : ℂ)) * ((1 - t : ℝ) : ℂ) = 1 := by
          rw [hpow_mul t ht, show (((r + 1 : ℕ) : ℂ) - ((r + 2 : ℕ) : ℂ)) = (-1 : ℂ) by
            push_cast; ring, Complex.cpow_neg_one, inv_mul_cancel₀ hne]
        have hpoly : (t : ℂ) ^ (r + 2 - 1) * (Nat.stirlingSecond (r + 2) (r + 2) : ℂ) -
            (t : ℂ) ^ (r + 2 - 2) * (rStirlingSecond 2 (r + 2) (r + 2) : ℂ) =
            -((1 - t : ℝ) : ℂ) * (t : ℂ) ^ r := by
          rw [Nat.stirlingSecond_self, hst2, show r + 2 - 1 = r + 1 by omega,
            show r + 2 - 2 = r by omega, pow_succ]
          push_cast; ring
        have hr2_ne : r + 2 ≠ 1 := by omega
        simp only [hr2_ne, ↓reduceIte]
        rw [iteratedDeriv_one_sub_cpow (r + 2) ρ ht.2, hpoly, pow_succ]
        linear_combination -((-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 2) * (t : ℂ) ^ r) * hcp
      · have hmlt : m < r + 1 := by omega
        have hcoeff : Tendsto (fun t : ℝ ↦ (-1 : ℂ) ^ m * fallingProd ρ m *
            (if m = 1 then (1 : ℂ) else (t : ℂ) ^ (m - 1) * (Nat.stirlingSecond (r + 2) m : ℂ) -
              (t : ℂ) ^ (m - 2) * (rStirlingSecond 2 (r + 2) m : ℂ)))
            (𝓝[<] 1) (𝓝 ((-1 : ℂ) ^ m * fallingProd ρ m *
              (if m = 1 then (1 : ℂ) else (Nat.stirlingSecond (r + 2) m : ℂ) -
                (rStirlingSecond 2 (r + 2) m : ℂ)))) := by
          split_ifs with hm_eq
          · exact tendsto_const_nhds
          · refine tendsto_const_nhds.mul ?_
            simpa only [one_pow, one_mul] using ((ht1.pow (m - 1)).mul tendsto_const_nhds).sub
              ((ht1.pow (m - 2)).mul tendsto_const_nhds)
        have hlim_zero := (hc_lim (r + 1 - m) (by omega)).mul hcoeff
        rw [zero_mul] at hlim_zero
        have hL : L m = 0 := by simp [L, hmr1, hmr2]
        rw [hL]; refine hlim_zero.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        rw [iteratedDeriv_one_sub_cpow m ρ ht.2]
        have hp : ((1 - t : ℝ) : ℂ) ^ (((r + 1 : ℕ) : ℂ) - ρ) *
            ((1 - t : ℝ) : ℂ) ^ (ρ - (m : ℂ)) = ((1 - t : ℝ) : ℂ) ^ ((r + 1 - m : ℕ) : ℂ) := by
          rw [hpow_mul t ht, Nat.cast_sub hmlt.le]
        linear_combination -((-1 : ℂ) ^ m * fallingProd ρ m *
          (if m = 1 then (1 : ℂ)
           else (t : ℂ) ^ (m - 1) * (Nat.stirlingSecond (r + 2) m : ℂ) -
             (t : ℂ) ^ (m - 2) * (rStirlingSecond 2 (r + 2) m : ℂ))) * hp
  have hsum_tend := tendsto_finsetSum (Finset.Ico 1 (r + 3)) hm_tend
  have hsum_eq : ∑ m ∈ Finset.Ico 1 (r + 3), L m =
      (-1 : ℂ) ^ (r + 1) * (polylogIndicial (r + 1)).eval ρ := by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 2),
      Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1),
      sum_eq_zero (fun m hm ↦ by
        simp [L, show m ≠ r + 1 by have := (Finset.mem_Ico.mp hm).2; omega,
          show m ≠ r + 2 by have := (Finset.mem_Ico.mp hm).2; omega]), zero_add]
    have hL1 : L (r + 1) = (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 1) := by simp [L]
    have hL2 : L (r + 2) = (-1 : ℂ) ^ (r + 1) * fallingProd ρ (r + 2) := by simp [L]
    rw [hL1, hL2, polylogIndicial_eval, Nat.add_sub_cancel,
      show fallingProd ρ (r + 2) = fallingProd ρ (r + 1) * (ρ - ((r + 1 : ℕ) : ℂ)) by
        rw [fallingProd, prod_range_succ, fallingProd],
      show fallingProd ρ (r + 1) = (∏ k ∈ range r, (ρ - (k : ℂ))) * (ρ - (r : ℂ)) by
        rw [fallingProd, prod_range_succ]]
    push_cast; ring
  rw [hsum_eq] at hsum_tend
  refine hsum_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t _
  have hIco : Finset.Ico 1 (r + 3) = insert 1 (Finset.Ico 2 (r + 3)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [polylogDiffOpReal_succ_apply, ← iteratedDeriv_one, mul_add, mul_sum, hIco,
    Finset.sum_insert (by simp)]
  simp only [↓reduceIte, mul_one]; congr 1
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_ne : m ≠ 1 := by have := (Finset.mem_Ico.mp hm).1; omega
  simp only [hm_ne, ↓reduceIte]; ring

/-- Root characterization for `polylogIndicial n` (`1 ≤ n`). -/
theorem polylogIndicial_isRoot_iff {n : ℕ} (hn : 1 ≤ n) (t : ℂ) :
    (polylogIndicial n).IsRoot t ↔ ∃ k : ℕ, k < n ∧ t = (k : ℂ) := by
  rw [Polynomial.IsRoot.def, polylogIndicial_eval, mul_eq_zero, prod_eq_zero_iff,
    pow_eq_zero_iff (by norm_num), sub_eq_zero]
  constructor
  · rintro (⟨k, hk, htk⟩ | rfl)
    · exact ⟨k, by have := Finset.mem_range.mp hk; omega, eq_of_sub_eq_zero htk⟩
    · exact ⟨n - 1, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases hkn : k = n - 1
    · right; rw [hkn]
    · left; exact ⟨k, Finset.mem_range.mpr (by omega), sub_self _⟩

/-- Multiset of roots of `polylogIndicial n` (`1 ≤ n`): `{0, 1, ..., n - 1, n - 1}`. -/
theorem polylogIndicial_roots {n : ℕ} (hn : 1 ≤ n) :
    (polylogIndicial n).roots =
      (Multiset.range n).map (Nat.cast : ℕ → ℂ) + {((n - 1 : ℕ) : ℂ)} := by
  have hp1 : (∏ k ∈ range (n - 1), (X - C (k : ℂ))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hp2 : ((X - C ((n - 1 : ℕ) : ℂ)) ^ 2).Monic := (monic_X_sub_C _).pow 2
  rw [polylogIndicial_def, Polynomial.roots_mul (mul_ne_zero hp1.ne_zero hp2.ne_zero),
    Polynomial.roots_prod _ _ hp1.ne_zero, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    two_nsmul]
  simp_rw [Polynomial.roots_X_sub_C]
  rw [show (range (n - 1)).val.bind (fun k ↦ ({(k : ℂ)} : Multiset ℂ)) =
      (Multiset.range (n - 1)).map (Nat.cast : ℕ → ℂ) by rw [Multiset.bind_singleton]; rfl]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Multiset.range_succ, Multiset.map_cons, ← Multiset.singleton_add,
    add_comm {((m : ℕ) : ℂ)} _]; abel

/-- Root multiplicities of `polylogIndicial n` (`1 ≤ n`): `1` for `k < n - 1`, `2` for `n - 1`. -/
theorem polylogIndicial_rootMultiplicity {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (polylogIndicial n).rootMultiplicity (k : ℂ) =
      if k = n - 1 then 2 else if k < n - 1 then 1 else 0 := by
  have hcnt : (Multiset.range n).count k = if k < n then 1 else 0 := by
    split_ifs with hk
    · exact Multiset.count_eq_one_of_mem (Multiset.nodup_range n) (Multiset.mem_range.mpr hk)
    · exact Multiset.count_eq_zero.mpr (by simpa using hk)
  rw [← Polynomial.count_roots, polylogIndicial_roots hn, Multiset.count_add,
    Multiset.count_map_eq_count' (Nat.cast : ℕ → ℂ) _ Nat.cast_injective, hcnt,
    Multiset.count_singleton]
  simp only [Nat.cast_inj]
  split_ifs <;> omega

/-- The repeated root `n - 1` of multiplicity `2` equals the balance excess of `Li_n^F(t)`. -/
theorem polylogIndicial_rootMultiplicity_balance {n : ℕ} (hn : 1 ≤ n) :
    (polylogIndicial n).rootMultiplicity
        (Hypergeometric.balanceExcess (constVec (1 : ℂ) (n + 1)) (constVec (2 : ℂ) n)) = 2 := by
  rw [balanceExcess_polylogHG, show (n : ℂ) - 1 = ((n - 1 : ℕ) : ℂ) by
    rw [Nat.cast_sub hn, Nat.cast_one]]
  simpa using polylogIndicial_rootMultiplicity hn (n - 1)

end PolylogIndicialEquation

end Papers.arxiv_1207_1126
