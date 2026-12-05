module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "A Finite Reflection
   Formula For A Polynomial Approximation To The Riemann Zeta Function", arXiv:1210.7357,
   https://arxiv.org/abs/1210.7357. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_7357.Defs
public import Papers.arxiv_1210_7357.MellinAndZeta
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Residue Formulas for the Finite Reflection Function

This module establishes the analyticity and derivative formulas for the finite sawtooth sum
$F(N; s)$, the closed-form residue of the finite reflection function $\chi(N; s)$ at its double
pole $s = 0$ and its symmetry with $-\mathrm{Res}_{s=1}(\chi(N; s)^{-1})$, the closed-form
residue of $\chi(N; s)^{-1}$ at its simple pole $s = 2$, and the vanishing of the latter residue
as $N \to \infty$. All results use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_7357

open Complex Filter Finset Topology

/-! ### Analyticity and derivatives of `sawtoothSum` -/

private lemma ofReal_cpow_neg_eq_exp {c : ℝ} (hc : 0 < c) (s : ℂ) :
    (c : ℂ) ^ (-s) = Complex.exp (-(Real.log c : ℂ) * s) := by
  have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [Complex.cpow_def_of_ne_zero hc_ne, ← Complex.ofReal_log hc.le]
  ring_nf

private lemma hasDerivAt_ofReal_cpow_neg {c : ℝ} (hc : 0 < c) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (c : ℂ) ^ (-z))
      (-(Real.log c : ℂ) * (c : ℂ) ^ (-s)) s := by
  have heq : (fun z : ℂ ↦ (c : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp (-(Real.log c : ℂ) * z) := by
    ext z; exact ofReal_cpow_neg_eq_exp hc z
  rw [heq, ofReal_cpow_neg_eq_exp hc s]
  have hlin : HasDerivAt (fun z : ℂ ↦ -(Real.log c : ℂ) * z) (-(Real.log c : ℂ)) s := by
    simpa using (hasDerivAt_id s).const_mul (-(Real.log c : ℂ))
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_dirichletPartial (N : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))
      (-∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) s := by
  have hsum : HasDerivAt (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc 1 N, (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) s := by
    refine HasDerivAt.fun_sum fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      positivity
    simpa using hasDerivAt_ofReal_cpow_neg hn_pos s
  simpa [Finset.sum_neg_distrib, neg_mul] using hsum

private lemma hasDerivAt_dirichletPartial_deriv (N : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ -∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)) s := by
  have hsum : HasDerivAt
      (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-z))
      (∑ n ∈ Finset.Icc 1 N,
        (Real.log (n : ℝ) : ℂ) * (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s))) s := by
    refine HasDerivAt.fun_sum fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      positivity
    exact (hasDerivAt_ofReal_cpow_neg hn_pos s).const_mul (Real.log (n : ℝ) : ℂ)
  convert hsum.neg using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma hasDerivAt_sawtoothSum (N : ℕ) (s : ℂ) :
    HasDerivAt (sawtoothSum N)
      ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
        (s - 1) * (-∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
        (N : ℂ) * (Real.log ((N : ℝ) + 1) : ℂ) * ((N + 1 : ℂ) ^ (-s))) s := by
  have heq : sawtoothSum N = fun z : ℂ ↦
      (z - 1) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) +
        (N : ℂ) * ((N + 1 : ℂ) ^ (-z)) := by
    ext z; exact sawtoothSum_eq_partial_sum_add N z
  rw [heq]
  have h1 : HasDerivAt (fun z : ℂ ↦ z - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have h2 := h1.mul (hasDerivAt_dirichletPartial N s)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h3 : HasDerivAt (fun z : ℂ ↦ (N : ℂ) * ((N + 1 : ℂ) ^ (-z)))
      ((N : ℂ) * (-(Real.log ((N : ℝ) + 1) : ℂ) * ((N + 1 : ℂ) ^ (-s)))) s := by
    have hpow := hasDerivAt_ofReal_cpow_neg hN1_pos s
    simpa [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
      hpow.const_mul (N : ℂ)
  convert h2.add h3 using 1
  ring

private lemma deriv_sawtoothSum_eq (N : ℕ) (s : ℂ) :
    deriv (sawtoothSum N) s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
        (s - 1) * (-∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
        (N : ℂ) * (Real.log ((N : ℝ) + 1) : ℂ) * ((N + 1 : ℂ) ^ (-s)) :=
  (hasDerivAt_sawtoothSum N s).deriv

private lemma hasDerivAt_deriv_sawtoothSum (N : ℕ) (s : ℂ) :
    HasDerivAt (deriv (sawtoothSum N))
      (2 * (-∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) +
        (s - 1) * (∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) ^ 2 * (n : ℂ) ^ (-s)) +
        (N : ℂ) * (Real.log ((N : ℝ) + 1) : ℂ) ^ 2 * ((N + 1 : ℂ) ^ (-s))) s := by
  have heq : deriv (sawtoothSum N) = fun z : ℂ ↦
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) +
        (z - 1) * (-∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-z)) -
        (N : ℂ) * (Real.log ((N : ℝ) + 1) : ℂ) * ((N + 1 : ℂ) ^ (-z)) := by
    ext z; exact deriv_sawtoothSum_eq N z
  rw [heq]
  have h1 := hasDerivAt_dirichletPartial N s
  have h2 := ((hasDerivAt_id' s).sub_const 1).fun_mul (hasDerivAt_dirichletPartial_deriv N s)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h3 : HasDerivAt
      (fun z : ℂ ↦ (N : ℂ) * (Real.log ((N : ℝ) + 1) : ℂ) * ((N + 1 : ℂ) ^ (-z)))
      ((N : ℂ) * (Real.log ((N : ℝ) + 1) : ℂ) *
        (-(Real.log ((N : ℝ) + 1) : ℂ) * ((N + 1 : ℂ) ^ (-s)))) s := by
    have hpow := hasDerivAt_ofReal_cpow_neg hN1_pos s
    simpa [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
      hpow.const_mul ((N : ℂ) * (Real.log ((N : ℝ) + 1) : ℂ))
  convert (h1.fun_add h2).fun_sub h3 using 1
  ring

/-- The finite sawtooth sum $F(N; s)$ is entire on $\mathbb{C}$. -/
theorem analyticOnNhd_sawtoothSum (N : ℕ) :
    AnalyticOnNhd ℂ (sawtoothSum N) Set.univ := by
  have hdiff : DifferentiableOn ℂ (sawtoothSum N) Set.univ :=
    fun s _ ↦ (hasDerivAt_sawtoothSum N s).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_univ

/-- The first derivative of $F(N; s)$ at $s = 0$ equals $N - a(N)$. -/
theorem deriv_sawtoothSum_zero (N : ℕ) :
    deriv (sawtoothSum N) 0 = (((N : ℝ) - auxA N : ℝ) : ℂ) := by
  rw [deriv_sawtoothSum_eq, auxA_eq_mul_log_sub_sum_log]
  simp only [neg_zero, Complex.cpow_zero, mul_one, zero_sub, neg_mul, one_mul, neg_neg,
    Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

private lemma real_log_gamma_nat_add_one (N : ℕ) :
    Real.log (Real.Gamma ((N : ℝ) + 1)) = ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
  rw [Real.Gamma_nat_eq_factorial]
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, ← ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero N), add_comm]

/-- The second derivative of $F(N; s)$ at $s = 0$ equals $2(c(N) - \ln \Gamma(N + 1))$. -/
theorem iteratedDeriv_two_sawtoothSum_zero (N : ℕ) :
    iteratedDeriv 2 (sawtoothSum N) 0 =
      ((2 * (auxC N - Real.log (Real.Gamma ((N : ℝ) + 1))) : ℝ) : ℂ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    (hasDerivAt_deriv_sawtoothSum N 0).deriv, auxC_eq_half_mul_log_sq_sub_sum_log_sq,
    real_log_gamma_nat_add_one]
  simp only [neg_zero, Complex.cpow_zero, mul_one, zero_sub, neg_mul, one_mul,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_sum]
  ring

private lemma sum_Icc_inv_eq_harmonic (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((n : ℝ)⁻¹)) = (harmonic N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, add_comm]

/-- The first derivative of $F(N; s)$ at $s = 1$ equals
$H_N - \frac{N}{N + 1} \ln(N + 1)$. -/
theorem deriv_sawtoothSum_one (N : ℕ) :
    deriv (sawtoothSum N) 1 =
      (((harmonic N : ℝ) - (N : ℝ) / ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) : ℝ) : ℂ) := by
  rw [deriv_sawtoothSum_eq]
  have hsum : ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 : ℂ)) = ((harmonic N : ℝ) : ℂ) := by
    rw [← sum_Icc_inv_eq_harmonic, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.cpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [hsum, sub_self, zero_mul, add_zero, Complex.cpow_neg_one]
  push_cast
  ring

private lemma sum_Icc_mul_succ_log_diff (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) * (Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) * (n : ℝ) -
          Real.log (n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) =
      (N : ℝ) * ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) -
        2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * Real.log (n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot, ih]
    push_cast
    ring

private lemma sum_Icc_nat_real (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) = ((N : ℝ) + 1) ^ 2 / 2 - (N : ℝ) / 2 - 1 / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]
    push_cast
    ring

/-- The first derivative of $F(N; s)$ at $s = -1$. -/
theorem deriv_sawtoothSum_neg_one (N : ℕ) :
    deriv (sawtoothSum N) (-1) =
      (((((N : ℝ) + 1) ^ 2 / 2 - (N : ℝ) / 2 - 1 / 2) -
        ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * (Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) * (n : ℝ) -
            Real.log (n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) : ℝ) : ℂ) := by
  rw [deriv_sawtoothSum_eq, sum_Icc_mul_succ_log_diff, ← sum_Icc_nat_real]
  simp only [neg_neg, Complex.cpow_one, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  have hcomm : ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) * (Real.log (n : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [hcomm]
  ring

/-! ### Residue of `chiW` at `s = 0` and symmetry with `s = 1` -/

private lemma real_digamma_nat_add_two (N : ℕ) :
    Real.digamma ((N : ℝ) + 2) + Real.eulerMascheroniConstant = (harmonic (N + 1) : ℝ) := by
  have hpos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have h1 : (Real.digamma ((N : ℝ) + 2) : ℂ) = Complex.digamma (((N : ℝ) + 2 : ℝ) : ℂ) := by
    simpa [Real.polygamma_zero, Complex.polygamma_zero] using
      Real.ofReal_polygamma_of_pos 0 hpos
  have h2 := Complex.digamma_nat_add_one (N + 1)
  have hcast : ((((N + 1 : ℕ) : ℂ) + 1)) = (((N : ℝ) + 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, ← h1] at h2
  have h3 : ((Real.digamma ((N : ℝ) + 2) + Real.eulerMascheroniConstant : ℝ) : ℂ) =
      ((harmonic (N + 1) : ℝ) : ℂ) := by
    push_cast
    linear_combination h2
  exact Complex.ofReal_inj.mp h3

/-- Simplified rational form of the closed-form residue expression `chiWZeroResidueExpr N`
for every $N \ge 1$. -/
theorem chiWZeroResidueExpr_eq_simplified {N : ℕ} (hN : 1 ≤ N) :
    chiWZeroResidueExpr N =
      ((-(harmonic N : ℝ) + (N : ℝ) / ((N : ℝ) + 1) * (Real.log ((N : ℝ) + 1) - 1)) *
          ((N : ℝ) - auxA N) -
        ((N : ℝ) / ((N : ℝ) + 1)) * (auxC N - Real.log (Real.Gamma ((N : ℝ) + 1)))) /
        ((N : ℝ) - auxA N) ^ 2 := by
  have hden : (N : ℝ) - auxA N ≠ 0 := sub_ne_zero.mpr (ne_of_gt (auxA_lt hN))
  have hden' : auxA N - (N : ℝ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt (auxA_lt hN))
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hdig : Real.eulerMascheroniConstant + Real.digamma ((N : ℝ) + 2) =
      (harmonic N : ℝ) + ((N : ℝ) + 1)⁻¹ := by
    have h := real_digamma_nat_add_two N
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one] at h
    linarith
  rw [chiWZeroResidueExpr_apply, auxB_eq]
  have hrew : 1 + Real.eulerMascheroniConstant + Real.digamma ((N : ℝ) + 2) =
      1 + ((harmonic N : ℝ) + ((N : ℝ) + 1)⁻¹) := by linarith
  rw [hrew]
  field_simp [hden, hden', hN1]
  ring

private lemma deriv_dslope_zero_eq_half_iteratedDeriv_two {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    deriv (dslope f 0) 0 = (1 / 2 : ℂ) * iteratedDeriv 2 f 0 := by
  set g : ℂ → ℂ := dslope f 0
  have hg : AnalyticAt ℂ g 0 := hf.dslope 0
  have hf_eq : f = fun z ↦ f 0 + z * g z := by
    ext z
    have h := sub_smul_dslope f 0 z
    simp only [sub_zero, smul_eq_mul] at h
    linear_combination -h
  have hderiv_ev : deriv f =ᶠ[𝓝 0] fun z ↦ g z + z * deriv g z := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have hgz : DifferentiableAt ℂ g z := hz.differentiableAt
    have hmul : HasDerivAt (fun w ↦ f 0 + w * g w) (1 * g z + z * deriv g z) z := by
      simpa using ((hasDerivAt_id z).mul hgz.hasDerivAt).const_add (f 0)
    rw [hf_eq, hmul.deriv, one_mul]
  have hderiv2 : iteratedDeriv 2 f 0 = 2 * deriv g 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hderiv_ev.deriv_eq]
    have hg0 : DifferentiableAt ℂ g 0 := hg.differentiableAt
    have hdg0 : DifferentiableAt ℂ (deriv g) 0 := hg.deriv.differentiableAt
    have hsum : HasDerivAt (fun z ↦ g z + z * deriv g z)
        (deriv g 0 + (1 * deriv g 0 + 0 * deriv (deriv g) 0)) 0 :=
      hg0.hasDerivAt.add ((hasDerivAt_id 0).mul hdg0.hasDerivAt)
    rw [hsum.deriv]
    ring
  rw [hderiv2]
  ring

private def chiWZeroQuotient (N : ℕ) (s : ℂ) : ℂ :=
  (1 - s) * sawtoothSum N (1 - s) / dslope (sawtoothSum N) 0 s

private lemma analyticAt_chiWZeroQuotient {N : ℕ} (hN : 1 ≤ N) :
    AnalyticAt ℂ (chiWZeroQuotient N) 0 := by
  have hF : AnalyticOnNhd ℂ (sawtoothSum N) Set.univ := analyticOnNhd_sawtoothSum N
  have hnum : AnalyticAt ℂ (fun s ↦ (1 - s) * sawtoothSum N (1 - s)) 0 := by
    have hsub : AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) 0 := analyticAt_const.sub analyticAt_id
    exact hsub.mul ((hF (1 - 0) (Set.mem_univ _)).comp hsub)
  have hden : AnalyticAt ℂ (dslope (sawtoothSum N) 0) 0 :=
    (hF 0 (Set.mem_univ _)).dslope 0
  have hden0 : dslope (sawtoothSum N) 0 0 ≠ 0 := by
    rw [dslope_same, deriv_sawtoothSum_zero]
    exact_mod_cast sub_ne_zero.mpr (ne_of_gt (auxA_lt hN))
  exact hnum.div hden hden0

private lemma chiW_eventuallyEq_zpow_chiWZeroQuotient {N : ℕ} (hN : 1 ≤ N) :
    chiW N =ᶠ[𝓝[≠] (0 : ℂ)] fun s ↦ (s - 0) ^ (-2 : ℤ) • chiWZeroQuotient N s := by
  have hden_an : AnalyticAt ℂ (dslope (sawtoothSum N) 0) 0 :=
    (analyticOnNhd_sawtoothSum N 0 (Set.mem_univ _)).dslope 0
  have hden0 : dslope (sawtoothSum N) 0 0 ≠ 0 := by
    rw [dslope_same, deriv_sawtoothSum_zero]
    exact_mod_cast sub_ne_zero.mpr (ne_of_gt (auxA_lt hN))
  have hne1 : ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), s ≠ 1 :=
    (isOpen_ne (x := (1 : ℂ))).mem_nhds (by norm_num)
  have hden_ne : ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), dslope (sawtoothSum N) 0 s ≠ 0 :=
    hden_an.continuousAt.eventually_ne hden0
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne1,
    nhdsWithin_le_nhds hden_ne] with s hs0 hs1 hds
  have hs0' : s ≠ 0 := hs0
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hF_eq : sawtoothSum N s = s * dslope (sawtoothSum N) 0 s := by
    have h := sub_smul_dslope (sawtoothSum N) 0 s
    rw [sawtoothSum_zero, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  rw [chiW_apply, zetaW_apply, zetaW_apply, hF_eq, chiWZeroQuotient, smul_eq_mul, sub_zero,
    zpow_neg, zpow_two]
  have h1s : 1 - s - 1 = -s := by ring
  rw [h1s]
  field_simp [hs0', hs1', hds]
  ring

private lemma deriv_chiWZeroQuotient_zero {N : ℕ} (hN : 1 ≤ N) :
    deriv (chiWZeroQuotient N) 0 = (chiWZeroResidueExpr N : ℂ) := by
  have hF : AnalyticOnNhd ℂ (sawtoothSum N) Set.univ := analyticOnNhd_sawtoothSum N
  set u : ℂ → ℂ := fun s ↦ (1 - s) * sawtoothSum N (1 - s)
  set v : ℂ → ℂ := dslope (sawtoothSum N) 0
  have hu : HasDerivAt u (-sawtoothSum N 1 - deriv (sawtoothSum N) 1) 0 := by
    have hsub : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1) 0 := by
      simpa only [zero_sub] using (hasDerivAt_id' (0 : ℂ)).const_sub (1 : ℂ)
    have hcomp : HasDerivAt (fun s : ℂ ↦ sawtoothSum N (1 - s))
        (deriv (sawtoothSum N) 1 * (-1)) 0 := by
      have hF1 : HasDerivAt (sawtoothSum N) (deriv (sawtoothSum N) 1) (1 - 0) := by
        simpa only [sub_zero] using (hF 1 (Set.mem_univ _)).differentiableAt.hasDerivAt
      exact hF1.comp (0 : ℂ) hsub
    have hmul : HasDerivAt u
        ((-1) * sawtoothSum N (1 - 0) + (1 - 0) * (deriv (sawtoothSum N) 1 * (-1))) 0 :=
      hsub.fun_mul hcomp
    convert hmul using 1
    simp only [sub_zero]
    ring
  have hv_an : AnalyticAt ℂ v 0 := (hF 0 (Set.mem_univ _)).dslope 0
  have hv0 : v 0 = (((N : ℝ) - auxA N : ℝ) : ℂ) := by
    simp only [v, dslope_same, deriv_sawtoothSum_zero]
  have hv0_ne : v 0 ≠ 0 := by
    rw [hv0]
    exact_mod_cast sub_ne_zero.mpr (ne_of_gt (auxA_lt hN))
  have hv' : deriv v 0 = ((auxC N - Real.log (Real.Gamma ((N : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [deriv_dslope_zero_eq_half_iteratedDeriv_two (hF 0 (Set.mem_univ _)),
      iteratedDeriv_two_sawtoothSum_zero]
    push_cast
    ring
  have hquot : HasDerivAt (chiWZeroQuotient N)
      (((-sawtoothSum N 1 - deriv (sawtoothSum N) 1) * v 0 - u 0 * deriv v 0) / v 0 ^ 2) 0 :=
    hu.fun_div hv_an.differentiableAt.hasDerivAt hv0_ne
  rw [hquot.deriv, chiWZeroResidueExpr_eq_simplified hN, hv0, hv']
  have hu0 : u 0 = (N : ℂ) / ((N : ℂ) + 1) := by
    simp only [u, sub_zero, one_mul, sawtoothSum_one]
  rw [hu0, sawtoothSum_one, deriv_sawtoothSum_one]
  push_cast
  ring

/-- The residue of $\chi(N; s)$ at $s = 0$ equals the real closed-form expression
`chiWZeroResidueExpr N` for every $N \ge 1$. -/
theorem residue_chiW_zero_eq_expr {N : ℕ} (hN : 1 ≤ N) :
    TauCeti.Contour.residue (chiW N) 0 = (chiWZeroResidueExpr N : ℂ) := by
  have hres := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := (-2 : ℤ))
    (by decide) (analyticAt_chiWZeroQuotient hN) (chiW_eventuallyEq_zpow_chiWZeroQuotient hN)
  have hnat : (-1 - (-2 : ℤ)).toNat = 1 := by decide
  rw [hres, hnat, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one,
    deriv_chiWZeroQuotient_zero hN]

/-- Reflection symmetry of residues:
$\mathrm{Res}_{s=0}(\chi(N; s)) = -\mathrm{Res}_{s=1}(\chi(N; s)^{-1})$ for every $N \ge 1$. -/
theorem residue_chiW_zero_eq_neg_residue_inv_one {N : ℕ} (hN : 1 ≤ N) :
    TauCeti.Contour.residue (chiW N) 0 =
      -TauCeti.Contour.residue (fun s ↦ (chiW N s)⁻¹) 1 := by
  set ψ : ℂ → ℂ := fun w ↦ chiWZeroQuotient N (1 - w)
  have hsub : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w) 1 := analyticAt_const.sub analyticAt_id
  have hψ_an : AnalyticAt ℂ ψ 1 := by
    have h0 : (1 : ℂ) - 1 = 0 := sub_self 1
    have hq := analyticAt_chiWZeroQuotient hN
    rw [← h0] at hq
    exact hq.comp hsub
  have htend : Filter.Tendsto (fun w : ℂ ↦ 1 - w) (𝓝[≠] (1 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun w : ℂ ↦ 1 - w) 1 := continuousAt_const.sub continuousAt_id
      simpa [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact sub_ne_zero.mpr (Ne.symm hw)
  have hev_inv : (fun w : ℂ ↦ (chiW N w)⁻¹) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun w ↦ (w - 1) ^ (-2 : ℤ) • ψ w := by
    filter_upwards [htend.eventually (chiW_eventuallyEq_zpow_chiWZeroQuotient hN)] with w hw
    have hinv : (chiW N w)⁻¹ = chiW N (1 - w) := by
      simp [chiW_apply, inv_div]
    rw [hinv, hw]
    simp only [ψ, sub_zero, smul_eq_mul, zpow_neg, zpow_two]
    have hsq : (1 - w) * (1 - w) = (w - 1) * (w - 1) := by ring
    rw [hsq]
  have hres1 := TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := (-2 : ℤ))
    (by decide) hψ_an hev_inv
  have hnat : (-1 - (-2 : ℤ)).toNat = 1 := by decide
  rw [hres1, hnat, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one]
  have hderiv_ψ : deriv ψ 1 = -deriv (chiWZeroQuotient N) 0 := by
    have hsub_d : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) 1 := by
      simpa only [zero_sub] using (hasDerivAt_id' (1 : ℂ)).const_sub (1 : ℂ)
    have hq_d : HasDerivAt (chiWZeroQuotient N) (deriv (chiWZeroQuotient N) 0) (1 - 1) := by
      simpa only [sub_self] using (analyticAt_chiWZeroQuotient hN).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt ψ (deriv (chiWZeroQuotient N) 0 * (-1)) 1 :=
      hq_d.comp (1 : ℂ) hsub_d
    rw [hcomp.deriv]
    ring
  rw [hderiv_ψ, neg_neg, deriv_chiWZeroQuotient_zero hN, residue_chiW_zero_eq_expr hN]

/-! ### Residue of `chiW⁻¹` at `s = 2` and its limit as `N → ∞` -/

/-- The denominator appearing in the residue of $\chi(N; s)^{-1}$ at $s = 2$:
$\frac{(N+1)^2}{2} - \frac{N}{2} - \frac{1}{2} -
\sum_{n=1}^N n(\ln(n+1) + n\ln(n+1) - \ln n - n\ln n)$. -/
def chiWInvTwoResidueDenom (N : ℕ) : ℝ :=
  ((N : ℝ) + 1) ^ 2 / 2 - (N : ℝ) / 2 - 1 / 2 -
    ∑ n ∈ Finset.Icc 1 N,
      (n : ℝ) * (Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) * (n : ℝ) -
        Real.log (n : ℝ) - (n : ℝ) * Real.log (n : ℝ))

/-- Definitional unfolding of `chiWInvTwoResidueDenom`. -/
lemma chiWInvTwoResidueDenom_def :
    chiWInvTwoResidueDenom = fun N : ℕ ↦
      ((N : ℝ) + 1) ^ 2 / 2 - (N : ℝ) / 2 - 1 / 2 -
        ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * (Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) * (n : ℝ) -
            Real.log (n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) := by rfl

/-- Pointwise evaluation of `chiWInvTwoResidueDenom`. -/
@[simp]
lemma chiWInvTwoResidueDenom_apply (N : ℕ) :
    chiWInvTwoResidueDenom N =
      ((N : ℝ) + 1) ^ 2 / 2 - (N : ℝ) / 2 - 1 / 2 -
        ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * (Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) * (n : ℝ) -
            Real.log (n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) := by rfl

private lemma two_mul_le_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hcont : ContinuousOn g (Set.Icc 0 u) := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    exact (((continuousAt_const.add continuousAt_id).log h1).sub
      ((continuousAt_const.sub continuousAt_id).log h2)).sub
      (continuousAt_const.mul continuousAt_id) |>.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 1 + t ≠ 0 := by linarith [ht.1]
    have h2 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log h2
    have hd3 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    convert (hd1.sub hd2).sub hd3 using 1
    have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [hsq]
    field_simp [h1, h2]
    ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ 2 * t ^ 2 / (1 - t ^ 2))
    hu0 hcont hdiff
  have hc_nonneg : 0 ≤ 2 * c ^ 2 / (1 - c ^ 2) := by
    have hc1 : c < 1 := lt_trans hc.2 hu1
    have hc0 : 0 < c := hc.1
    have hden : 0 < 1 - c ^ 2 := by nlinarith
    positivity
  have hgu : 0 ≤ g u := by
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero] at hslope
    have hdiv : 0 ≤ g u / u := hslope ▸ hc_nonneg
    exact (div_nonneg_iff.mp hdiv).resolve_right (fun h ↦ by linarith) |>.1
  have hlog : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  simp only [g] at hgu
  linarith

/-- Explicit upper bound `chiWInvTwoResidueDenom N ≤ -N / 3` for every $N \in \mathbb{N}$. -/
theorem chiWInvTwoResidueDenom_le (N : ℕ) :
    chiWInvTwoResidueDenom N ≤ -(N : ℝ) / 3 := by
  rw [chiWInvTwoResidueDenom_apply, ← sum_Icc_nat_real, ← Finset.sum_sub_distrib]
  have hbound : -(N : ℝ) / 3 = ∑ _n ∈ Finset.Icc 1 N, (-(1 / 3 : ℝ)) := by
    simp [Finset.sum_const, Nat.card_Icc]
    ring
  rw [hbound]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set u : ℝ := 1 / (2 * (n : ℝ) + 1)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by
    have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : (1 + u) / (1 - u) = ((n : ℝ) + 1) / (n : ℝ) := by
    have h2n : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [u]
    field_simp [h2n, hn_pos.ne']
    ring
  have hlog_lb : 2 / (2 * (n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
    have h := two_mul_le_log_one_add_div_one_sub hu0 hu1
    rw [hratio, Real.log_div hn1_pos.ne' hn_pos.ne'] at h
    have h2u : 2 * u = 2 / (2 * (n : ℝ) + 1) := by simp only [u]; ring
    linarith
  have hfactor : (n : ℝ) * (Real.log ((n : ℝ) + 1) + Real.log ((n : ℝ) + 1) * (n : ℝ) -
      Real.log (n : ℝ) - (n : ℝ) * Real.log (n : ℝ)) =
      (n : ℝ) * ((n : ℝ) + 1) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by ring
  rw [hfactor]
  have hmul := mul_le_mul_of_nonneg_left hlog_lb (show (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) by
    positivity)
  have hstep : (n : ℝ) - (n : ℝ) * ((n : ℝ) + 1) * (2 / (2 * (n : ℝ) + 1)) =
      -((n : ℝ) / (2 * (n : ℝ) + 1)) := by
    have h2n : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2n]
    ring
  have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hfrac : 1 / 3 ≤ (n : ℝ) / (2 * (n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  linarith

private lemma analyticAt_zetaW (N : ℕ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (zetaW N) s := by
  have heq : zetaW N = fun z : ℂ ↦ (z - 1)⁻¹ * sawtoothSum N z := by
    ext z; exact zetaW_apply N z
  rw [heq]
  have hinv : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) s :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hs)
  exact hinv.mul (analyticOnNhd_sawtoothSum N s (Set.mem_univ _))

private lemma residue_chiW_inv_two_eq_zetaW {N : ℕ} (hN : 1 ≤ N) :
    TauCeti.Contour.residue (fun s ↦ (chiW N s)⁻¹) 2 =
      2 * zetaW N 2 / (chiWInvTwoResidueDenom N : ℂ) := by
  have heq : (fun s : ℂ ↦ (chiW N s)⁻¹) = fun s : ℂ ↦ zetaW N s / zetaW N (1 - s) := by
    ext s; simp [chiW_apply, inv_div]
  rw [heq]
  have hg : AnalyticAt ℂ (zetaW N) 2 := analyticAt_zetaW N (by norm_num)
  have hsub : AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) 2 := analyticAt_const.sub analyticAt_id
  have hh : AnalyticAt ℂ (fun s : ℂ ↦ zetaW N (1 - s)) 2 := by
    have hneg1 : (1 : ℂ) - 2 = -1 := by norm_num
    have h1 := analyticAt_zetaW N (by norm_num : (-1 : ℂ) ≠ 1)
    rw [← hneg1] at h1
    exact h1.comp hsub
  have hh0 : zetaW N (1 - 2) = 0 := by
    rw [show (1 : ℂ) - 2 = -1 by norm_num, zetaW_neg_one]
  have hderiv_zetaW_neg1 : deriv (zetaW N) (-1) =
      -(1 / 2 : ℂ) * (chiWInvTwoResidueDenom N : ℂ) := by
    have hfun : zetaW N = fun z : ℂ ↦ (z - 1)⁻¹ * sawtoothSum N z := by
      ext z; exact zetaW_apply N z
    rw [hfun]
    have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) (-1) :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).inv (by norm_num))
    have h2 : HasDerivAt (sawtoothSum N) (deriv (sawtoothSum N) (-1)) (-1) :=
      (analyticOnNhd_sawtoothSum N (-1) (Set.mem_univ _)).differentiableAt.hasDerivAt
    have hprod := h1.hasDerivAt.fun_mul h2
    rw [hprod.deriv, sawtoothSum_neg_one, mul_zero, zero_add, deriv_sawtoothSum_neg_one,
      ← chiWInvTwoResidueDenom_apply]
    ring
  have hderiv_h : deriv (fun s : ℂ ↦ zetaW N (1 - s)) 2 =
      (1 / 2 : ℂ) * (chiWInvTwoResidueDenom N : ℂ) := by
    have hsub_d : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1) 2 := by
      simpa only [zero_sub] using (hasDerivAt_id' (2 : ℂ)).const_sub (1 : ℂ)
    have hzw_d : HasDerivAt (zetaW N) (deriv (zetaW N) (-1)) (1 - 2) := by
      rw [show (1 : ℂ) - 2 = -1 by norm_num]
      exact (analyticAt_zetaW N (by norm_num)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun s : ℂ ↦ zetaW N (1 - s)) (deriv (zetaW N) (-1) * (-1)) 2 :=
      hzw_d.comp (2 : ℂ) hsub_d
    rw [hcomp.deriv, hderiv_zetaW_neg1]
    ring
  have hden_ne : (chiWInvTwoResidueDenom N : ℂ) ≠ 0 := by
    have hle := chiWInvTwoResidueDenom_le N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    exact_mod_cast (show chiWInvTwoResidueDenom N ≠ 0 by linarith)
  have hh' : deriv (fun s : ℂ ↦ zetaW N (1 - s)) 2 ≠ 0 := by
    rw [hderiv_h]
    exact mul_ne_zero (by norm_num) hden_ne
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg hh hh0 hh', hderiv_h]
  field_simp [hden_ne]

/-- Closed-form expression for the residue of $\chi(N; s)^{-1}$ at $s = 2$ for every $N \ge 1$. -/
theorem residue_chiW_inv_two {N : ℕ} (hN : 1 ≤ N) :
    TauCeti.Contour.residue (fun s ↦ (chiW N s)⁻¹) 2 =
      (2 * (N : ℂ) / ((N : ℂ) + 1) ^ 2 - 2 * Complex.polygamma 1 ((N : ℂ) + 1) +
        2 * riemannZeta 2) / (chiWInvTwoResidueDenom N : ℂ) := by
  rw [residue_chiW_inv_two_eq_zetaW hN]
  have hzw := zetaW_nat_eq_polygamma N (by decide : 2 ≤ 2)
  have hcos : Complex.cos (Real.pi * (2 : ℂ)) = 1 := by
    have h : (Real.pi : ℂ) * (2 : ℂ) = (((2 : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_cos, Real.cos_two_pi, Complex.ofReal_one]
  have hgam : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = (1 : ℕ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  have hpow : ((N : ℂ) + 1) ^ (2 : ℂ) = ((N : ℂ) + 1) ^ 2 := by
    exact_mod_cast Complex.cpow_natCast ((N : ℂ) + 1) 2
  simp only [Nat.cast_ofNat, Nat.reduceSub, hcos, hgam, one_mul, div_one, hpow] at hzw
  rw [hzw]
  ring

/-- Vanishing of the residue at $s = 2$:
$\lim_{N \to \infty} \mathrm{Res}_{s=2}(\chi(N; s)^{-1}) = 0$. -/
theorem tendsto_residue_chiW_inv_two :
    Filter.Tendsto (fun N : ℕ ↦ TauCeti.Contour.residue (fun s ↦ (chiW N s)⁻¹) 2)
      Filter.atTop (nhds 0) := by
  have hnum : Filter.Tendsto (fun N : ℕ ↦ 2 * zetaW N 2) Filter.atTop
      (nhds (2 * riemannZeta 2)) := by
    simpa only [Nat.cast_ofNat] using (tendsto_zetaW_nat_N (by decide : 2 ≤ 2)).const_mul 2
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (chiWInvTwoResidueDenom N : ℂ)⁻¹)
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Filter.Tendsto (fun N : ℕ ↦ (3 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hle := chiWInvTwoResidueDenom_le N
    have habs : (N : ℝ) / 3 ≤ |chiWInvTwoResidueDenom N| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc |chiWInvTwoResidueDenom N|⁻¹
        ≤ ((N : ℝ) / 3)⁻¹ := inv_anti₀ (by positivity) habs
      _ = 3 / (N : ℝ) := by field_simp
  have hprod : Filter.Tendsto
      (fun N : ℕ ↦ (2 * zetaW N 2) * (chiWInvTwoResidueDenom N : ℂ)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hnum.mul hinv
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [residue_chiW_inv_two_eq_zetaW hN, div_eq_mul_inv]

end Papers.arxiv_1210_7357
