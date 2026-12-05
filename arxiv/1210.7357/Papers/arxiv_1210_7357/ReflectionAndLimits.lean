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
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.Analysis.Contour.Residue.Quotient
import TauCeti.Analysis.Contour.Residue.SimplePole

/-!
# Finite Reflection Identities, Special-Point Limits, and Limiting Residues

This module establishes the finite reflection equation $\zeta_w(N; 1 - s) = \chi(N; s)
\zeta_w(N; s)$, the explicit ratio and inversion identities for $\chi(N; s)$, the six
special-point limits at $s = 0, 1/2, 1, 2$ (including blow-up of all derivatives at $s = 0$),
unit modulus on the critical line $\mathrm{Re}(s) = 1/2$ and complex-conjugate symmetry, the
successive-quotient limit $\lim_{s \to 1} \chi(N+1; s) / \chi(N; s)$, convergence of
$\chi(N; s)$ to $\nu(s) = \zeta(1 - s) / \zeta(s)$ in the critical strip, and the residues of
$\nu(s)$ at $s = 0$ and at negative integers together with the counterexample refuting the
sign error in the stated formula at negative even integers. All results use only standard Lean
axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_7357

open Complex Filter Finset Topology

/-! ### Finite reflection identities -/

/-- The finite reflection equation $\zeta_w(N; 1 - s) = \chi(N; s)\,\zeta_w(N; s)$ whenever
$\zeta_w(N; s) \ne 0$. -/
theorem zetaW_one_sub_eq_chiW_mul (N : ℕ) {s : ℂ} (hs : zetaW N s ≠ 0) :
    zetaW N (1 - s) = chiW N s * zetaW N s := by
  rw [chiW_apply, div_mul_cancel₀ _ hs]

/-- Explicit finite-sum ratio formula for $\chi(N; s)$ away from $s = 0$ and $s = 1$. -/
theorem chiW_eq_ratio_explicit (N : ℕ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    chiW N s =
      -((s - 1) * ∑ n ∈ Finset.Icc 1 N,
          (-(n : ℂ) ^ s + ((n : ℂ) + 1) ^ (s - 1) * (n : ℂ) +
            (n : ℂ) ^ (s - 1) - (n : ℂ) ^ (s - 1) * s)) /
        (s * ∑ n ∈ Finset.Icc 1 N,
          (-(n : ℂ) ^ (1 - s) + ((n : ℂ) + 1) ^ (-s) * (n : ℂ) + (n : ℂ) ^ (-s) * s)) := by
  rw [chiW_apply, zetaW_apply, zetaW_apply, sawtoothSum_apply, sawtoothSum_apply]
  have hnum : ∑ n ∈ Finset.Icc 1 N, sawtoothTerm n (1 - s) =
      ∑ n ∈ Finset.Icc 1 N,
        (-(n : ℂ) ^ s + ((n : ℂ) + 1) ^ (s - 1) * (n : ℂ) +
          (n : ℂ) ^ (s - 1) - (n : ℂ) ^ (s - 1) * s) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sawtoothTerm_apply]
    have h1 : -(1 - s) = s - 1 := by ring
    have h2 : 1 - (1 - s) = s := by ring
    rw [h1, h2]
    ring
  have hden : ∑ n ∈ Finset.Icc 1 N, sawtoothTerm n s =
      ∑ n ∈ Finset.Icc 1 N,
        (-(n : ℂ) ^ (1 - s) + ((n : ℂ) + 1) ^ (-s) * (n : ℂ) + (n : ℂ) ^ (-s) * s) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sawtoothTerm_apply]
    ring
  rw [hnum, hden, show (1 : ℂ) - s - 1 = -s by ring]
  set A : ℂ := ∑ n ∈ Finset.Icc 1 N,
    (-(n : ℂ) ^ s + ((n : ℂ) + 1) ^ (s - 1) * (n : ℂ) +
      (n : ℂ) ^ (s - 1) - (n : ℂ) ^ (s - 1) * s)
  set B : ℂ := ∑ n ∈ Finset.Icc 1 N,
    (-(n : ℂ) ^ (1 - s) + ((n : ℂ) + 1) ^ (-s) * (n : ℂ) + (n : ℂ) ^ (-s) * s)
  by_cases hB : B = 0
  · simp [hB]
  · have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hs0, hs1', hB]

/-- Reciprocal reflection identity $\chi(N; 1 - s) = \chi(N; s)^{-1}$. -/
theorem chiW_one_sub_eq_inv (N : ℕ) (s : ℂ) : chiW N (1 - s) = (chiW N s)⁻¹ := by
  simp [chiW_apply, inv_div]

/-! ### Local analyticity helpers for `sawtoothSum` and `chiW` -/

private lemma hasDerivAt_ofReal_cpow_neg {c : ℝ} (hc : 0 < c) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ (c : ℂ) ^ (-z))
      (-(Real.log c : ℂ) * (c : ℂ) ^ (-s)) s := by
  have hcpow : ∀ z : ℂ, (c : ℂ) ^ (-z) = Complex.exp (-(Real.log c : ℂ) * z) := by
    intro z
    have hc_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [Complex.cpow_def_of_ne_zero hc_ne, ← Complex.ofReal_log hc.le]
    ring_nf
  have heq : (fun z : ℂ ↦ (c : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp (-(Real.log c : ℂ) * z) := funext hcpow
  rw [heq, hcpow s]
  have hlin : HasDerivAt (fun z : ℂ ↦ -(Real.log c : ℂ) * z) (-(Real.log c : ℂ)) s := by
    simpa using (hasDerivAt_id' s).const_mul (-(Real.log c : ℂ))
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_sawtoothSum_loc (N : ℕ) (s : ℂ) :
    HasDerivAt (sawtoothSum N)
      ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) +
        (s - 1) * (-∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) -
        (N : ℂ) * (Real.log ((N : ℝ) + 1) : ℂ) * ((N + 1 : ℂ) ^ (-s))) s := by
  have heq : sawtoothSum N = fun z : ℂ ↦
      (z - 1) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z)) +
        (N : ℂ) * ((N + 1 : ℂ) ^ (-z)) :=
    funext (sawtoothSum_eq_partial_sum_add N)
  rw [heq]
  have hsum : HasDerivAt (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z))
      (-∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) s := by
    have h := HasDerivAt.fun_sum (u := Finset.Icc 1 N)
      (A := fun n (z : ℂ) ↦ (n : ℂ) ^ (-z))
      (A' := fun n ↦ -(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-s)) (x := s) fun n hn ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          positivity
        simpa using hasDerivAt_ofReal_cpow_neg hn_pos s
    simpa [Finset.sum_neg_distrib, neg_mul] using h
  have h1 := ((hasDerivAt_id' s).sub_const 1).fun_mul hsum
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : HasDerivAt (fun z : ℂ ↦ (N : ℂ) * ((N + 1 : ℂ) ^ (-z)))
      ((N : ℂ) * (-(Real.log ((N : ℝ) + 1) : ℂ) * ((N + 1 : ℂ) ^ (-s)))) s := by
    simpa [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
      (hasDerivAt_ofReal_cpow_neg hN1_pos s).const_mul (N : ℂ)
  convert h1.fun_add h2 using 1
  ring

private lemma analyticOnNhd_sawtoothSum_loc (N : ℕ) :
    AnalyticOnNhd ℂ (sawtoothSum N) Set.univ := by
  have hdiff : DifferentiableOn ℂ (sawtoothSum N) Set.univ :=
    fun s _ ↦ (hasDerivAt_sawtoothSum_loc N s).differentiableAt.differentiableWithinAt
  exact hdiff.analyticOnNhd isOpen_univ

private lemma deriv_sawtoothSum_zero_loc (N : ℕ) :
    deriv (sawtoothSum N) 0 = (((N : ℝ) - auxA N : ℝ) : ℂ) := by
  rw [(hasDerivAt_sawtoothSum_loc N 0).deriv, auxA_eq_mul_log_sub_sum_log]
  simp only [neg_zero, Complex.cpow_zero, mul_one, zero_sub, neg_mul, one_mul, neg_neg,
    Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_sum]
  ring

private lemma analyticAt_zetaW_loc (N : ℕ) {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ (zetaW N) s := by
  have heq : zetaW N = fun z : ℂ ↦ (z - 1)⁻¹ * sawtoothSum N z :=
    funext (zetaW_apply N)
  rw [heq]
  exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hs)).mul
    (analyticOnNhd_sawtoothSum_loc N s (Set.mem_univ _))

private lemma eventuallyEq_deriv_nhdsNE {f g : ℂ → ℂ} {z₀ : ℂ}
    (h : f =ᶠ[𝓝[≠] z₀] g) : deriv f =ᶠ[𝓝[≠] z₀] deriv g := by
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff, eventually_nhds_iff] at h
  obtain ⟨U, hU, hU_open, hz₀U⟩ := h
  have hopen : IsOpen (U ∩ ({z₀}ᶜ : Set ℂ)) := hU_open.inter isOpen_compl_singleton
  have hmem : U ∩ ({z₀}ᶜ : Set ℂ) ∈ 𝓝[≠] z₀ :=
    Filter.inter_mem (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)) self_mem_nhdsWithin
  filter_upwards [hmem] with z hz
  have hEqz : f =ᶠ[𝓝 z] g := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact hU w hw.1 hw.2
  exact hEqz.deriv_eq

private lemma iteratedDeriv_pole_form {f : ℂ → ℂ} {k : ℕ} (hk : 1 ≤ k) {φ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 ≠ 0)
    (hf : f =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (-(k : ℤ)) * φ z) (n : ℕ) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 ≠ 0 ∧
      iteratedDeriv n f =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ z ^ (-((k + n : ℕ) : ℤ)) * ψ z := by
  induction n with
  | zero =>
    exact ⟨φ, hφ, hφ0, by simpa using hf⟩
  | succ n ih =>
    obtain ⟨ψ, hψ_an, hψ0, hfn⟩ := ih
    set m : ℕ := k + n
    have hm1 : 1 ≤ m := by omega
    refine ⟨fun z ↦ -(m : ℂ) * ψ z + z * deriv ψ z, ?_, ?_, ?_⟩
    · exact (analyticAt_const.mul hψ_an).add (analyticAt_id.mul hψ_an.deriv)
    · simp only [zero_mul, add_zero, neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
      exact ⟨by exact_mod_cast (show m ≠ 0 by omega), hψ0⟩
    · have hderiv_eq := eventuallyEq_deriv_nhdsNE hfn
      rw [iteratedDeriv_succ]
      filter_upwards [hderiv_eq, self_mem_nhdsWithin,
        nhdsWithin_le_nhds hψ_an.eventually_analyticAt] with z hz hz0 hψz
      rw [hz]
      have hz0' : z ≠ 0 := hz0
      have hpow := hasDerivAt_zpow (-(m : ℤ)) z (Or.inl hz0')
      have hprod := hpow.fun_mul hψz.differentiableAt.hasDerivAt
      rw [hprod.deriv]
      have hexp1 : (-(m : ℤ) - 1) = -((k + (n + 1) : ℕ) : ℤ) := by
        simp only [m]; push_cast; ring
      have hexp2 : z ^ (-(m : ℤ)) = z ^ (-((k + (n + 1) : ℕ) : ℤ)) * z := by
        rw [← hexp1, zpow_sub_one₀ hz0', inv_mul_cancel_right₀ hz0']
      rw [hexp1, hexp2]
      push_cast
      ring

private lemma tendsto_norm_zpow_neg_mul {m : ℕ} (hm : 1 ≤ m) {ψ : ℂ → ℂ}
    (hψ : ContinuousAt ψ 0) (hψ0 : ψ 0 ≠ 0) :
    Filter.Tendsto (fun z : ℂ ↦ ‖z ^ (-(m : ℤ)) * ψ z‖) (𝓝[≠] (0 : ℂ)) Filter.atTop := by
  have hnorm_pow : Filter.Tendsto (fun z : ℂ ↦ (‖z‖ ^ m)⁻¹) (𝓝[≠] (0 : ℂ)) Filter.atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : (0 : ℝ) ^ m = 0 := zero_pow (by omega)
      have hc : ContinuousAt (fun z : ℂ ↦ ‖z‖ ^ m) 0 := (continuous_norm.pow m).continuousAt
      simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact pow_pos (norm_pos_iff.mpr hz) m
  have hnorm_ψ : Filter.Tendsto (fun z : ℂ ↦ ‖ψ z‖) (𝓝[≠] (0 : ℂ)) (nhds ‖ψ 0‖) :=
    (continuous_norm.continuousAt.comp hψ).tendsto.mono_left nhdsWithin_le_nhds
  have hmul := hnorm_pow.atTop_mul_pos (norm_pos_iff.mpr hψ0) hnorm_ψ
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [norm_mul, zpow_neg, zpow_natCast, norm_inv, norm_pow]

/-! ### Special-point limits for `chiW` -/

/-- Every $n$-th derivative of $\chi(N; s)$ blows up in norm as $s \to 0$ ($s \ne 0$) for
every $N \ge 1$. -/
theorem tendsto_norm_iteratedDeriv_chiW_zero {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    Filter.Tendsto (fun s : ℂ ↦ ‖iteratedDeriv n (chiW N) s‖) (𝓝[≠] (0 : ℂ)) Filter.atTop := by
  set φ : ℂ → ℂ := fun s ↦ (1 - s) * sawtoothSum N (1 - s) / dslope (sawtoothSum N) 0 s
  have hF : AnalyticOnNhd ℂ (sawtoothSum N) Set.univ := analyticOnNhd_sawtoothSum_loc N
  have hden_an : AnalyticAt ℂ (dslope (sawtoothSum N) 0) 0 :=
    (hF 0 (Set.mem_univ _)).dslope 0
  have hden0 : dslope (sawtoothSum N) 0 0 ≠ 0 := by
    rw [dslope_same, deriv_sawtoothSum_zero_loc]
    exact_mod_cast sub_ne_zero.mpr (ne_of_gt (auxA_lt hN))
  have hφ_an : AnalyticAt ℂ φ 0 := by
    have hsub : AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) 0 := analyticAt_const.sub analyticAt_id
    exact (hsub.mul ((hF (1 - 0) (Set.mem_univ _)).comp hsub)).div hden_an hden0
  have hφ0 : φ 0 ≠ 0 := by
    simp only [φ, sub_zero, one_mul, sawtoothSum_one]
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hN1_ne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    exact div_ne_zero (div_ne_zero hN_ne hN1_ne) hden0
  have hf_eq : chiW N =ᶠ[𝓝[≠] (0 : ℂ)] fun s ↦ s ^ (-(2 : ℤ)) * φ s := by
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
    rw [chiW_apply, zetaW_apply, zetaW_apply, hF_eq, zpow_neg, zpow_two]
    simp only [φ]
    rw [show (1 : ℂ) - s - 1 = -s by ring]
    field_simp [hs0', hs1', hds]
    ring
  obtain ⟨ψ, hψ_an, hψ0, hiter⟩ := iteratedDeriv_pole_form (k := 2) (by decide) hφ_an hφ0 hf_eq n
  have hlim := tendsto_norm_zpow_neg_mul (m := 2 + n) (by omega) hψ_an.continuousAt hψ0
  refine hlim.congr' ?_
  filter_upwards [hiter] with s hs
  rw [hs]

/-- Blow-up of $\chi(N; s)$ at $s = 0$: $\lim_{s \to 0, s \ne 0} \|\chi(N; s)\| = \infty$ for
every $N \ge 1$. -/
theorem tendsto_norm_chiW_zero {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (fun s : ℂ ↦ ‖chiW N s‖) (𝓝[≠] (0 : ℂ)) Filter.atTop := by
  simpa using tendsto_norm_iteratedDeriv_chiW_zero hN 0

private lemma sum_inv_sqrt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, 1 / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) - 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; simp; norm_num
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hih := ih hN1
      have hstep : 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
        have ha : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hb : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
        have hle : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
        have hdiff : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
            (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by
          have hs1 : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = (N : ℝ) + 1 := by
            rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
          have hs2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (by positivity)
          nlinarith
        have hsum_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ) := by linarith
        rw [div_le_iff₀ ha]
        nlinarith [mul_le_mul_of_nonneg_left hle ha.le]
      linarith

/-- Nonvanishing of $\zeta_w(N; 1/2)$ for every $N \ge 1$. -/
theorem zetaW_half_ne_zero {N : ℕ} (hN : 1 ≤ N) : zetaW N (1 / 2 : ℂ) ≠ 0 := by
  have hre : (zetaW N (1 / 2 : ℂ)).re =
      (∑ n ∈ Finset.Icc 1 N, 1 / Real.sqrt (n : ℝ)) -
        2 * (N : ℝ) / Real.sqrt ((N : ℝ) + 1) := by
    rw [zetaW_eq_partial_sum_add N (by norm_num : (1 / 2 : ℂ) ≠ 1)]
    have hpow_neg : ∀ n ∈ Finset.Icc 1 N,
        (n : ℂ) ^ (-(1 / 2 : ℂ)) = ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        positivity
      rw [Complex.cpow_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, ← Real.sqrt_eq_rpow,
        one_div, Complex.ofReal_inv]
    have hsum : ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 : ℂ)) =
        ((∑ n ∈ Finset.Icc 1 N, 1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl hpow_neg
    have hN1_pow : ((N : ℂ) + 1) ^ (1 / 2 : ℂ) = (Real.sqrt ((N : ℝ) + 1) : ℂ) := by
      have hcast : (N : ℂ) + 1 = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    rw [hsum, hN1_pow]
    have hrem : (N : ℂ) / (((1 / 2 : ℂ) - 1) * (Real.sqrt ((N : ℝ) + 1) : ℂ)) =
        ((-2 * (N : ℝ) / Real.sqrt ((N : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      have hsq_ne : (Real.sqrt ((N : ℝ) + 1) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) + 1)).ne'
      field_simp [hsq_ne]
      ring
    rw [hrem, ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  have hlt : (zetaW N (1 / 2 : ℂ)).re < 0 := by
    rw [hre]
    have hle := sum_inv_sqrt_le hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsq1_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsq1_gt : 1 < Real.sqrt ((N : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hsq_lt : 2 * Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) + 1) <
        2 * (N : ℝ) + Real.sqrt ((N : ℝ) + 1) := by
      have hsq_lhs : (2 * Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) + 1)) ^ 2 =
          4 * (N : ℝ) * ((N : ℝ) + 1) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt (by positivity)]
        ring
      have hsq_rhs : (2 * (N : ℝ) + Real.sqrt ((N : ℝ) + 1)) ^ 2 =
          4 * (N : ℝ) ^ 2 + 4 * (N : ℝ) * Real.sqrt ((N : ℝ) + 1) + ((N : ℝ) + 1) := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)
        nlinarith
      have hlt_sq : (2 * Real.sqrt (N : ℝ) * Real.sqrt ((N : ℝ) + 1)) ^ 2 <
          (2 * (N : ℝ) + Real.sqrt ((N : ℝ) + 1)) ^ 2 := by
        rw [hsq_lhs, hsq_rhs]
        nlinarith
      nlinarith [Real.sqrt_nonneg (N : ℝ)]
    have hdiv : 2 * Real.sqrt (N : ℝ) - 1 < 2 * (N : ℝ) / Real.sqrt ((N : ℝ) + 1) := by
      rw [lt_div_iff₀ hsq1_pos]
      linarith
    linarith
  intro h0
  rw [h0, zero_re] at hlt
  exact lt_irrefl 0 hlt

/-- Limit at the symmetry center: $\lim_{s \to 1/2} \chi(N; s) = 1$ for every $N \ge 1$. -/
theorem tendsto_chiW_half {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (chiW N) (nhds (1 / 2 : ℂ)) (nhds 1) := by
  have h1 : ContinuousAt (zetaW N) (1 / 2 : ℂ) :=
    (analyticAt_zetaW_loc N (by norm_num)).continuousAt
  have h2 : ContinuousAt (fun s : ℂ ↦ zetaW N (1 - s)) (1 / 2 : ℂ) := by
    have hsub : ContinuousAt (fun s : ℂ ↦ 1 - s) (1 / 2 : ℂ) :=
      continuousAt_const.sub continuousAt_id
    have h1' : ContinuousAt (zetaW N) (1 - (1 / 2 : ℂ)) := by
      rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
      exact h1
    exact h1'.comp hsub
  have hcont : ContinuousAt (chiW N) (1 / 2 : ℂ) := by
    have heq : chiW N = fun s : ℂ ↦ zetaW N (1 - s) / zetaW N s := funext (chiW_apply N)
    rw [heq]
    exact h2.div h1 (zetaW_half_ne_zero hN)
  have hval : chiW N (1 / 2 : ℂ) = 1 := by
    rw [chiW_apply, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
      div_self (zetaW_half_ne_zero hN)]
  simpa only [hval] using hcont.tendsto

/-- Limit at $s = 2$: $\lim_{s \to 2} \chi(N; s) = 0$ for every $N \ge 1$. -/
theorem tendsto_chiW_two {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (chiW N) (nhds 2) (nhds 0) := by
  have hzw2_ne : zetaW N 2 ≠ 0 := by
    have hre : 0 < (zetaW N 2).re := by
      rw [zetaW_eq_partial_sum_add N (by norm_num : (2 : ℂ) ≠ 1)]
      have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(2 : ℂ)) =
          ((∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast; rfl
      have hrem_eq : (N : ℂ) / (((2 : ℂ) - 1) * ((N : ℂ) + 1) ^ (2 : ℂ)) =
          (((N : ℝ) / ((N : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast; ring
      rw [hsum_eq, hrem_eq, ← Complex.ofReal_add, Complex.ofReal_re]
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
      have hsum_pos : 0 < ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹ :=
        Finset.sum_pos (fun n hn ↦ by
          have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          positivity) ⟨1, h1_mem⟩
      have hrem_nonneg : 0 ≤ (N : ℝ) / ((N : ℝ) + 1) ^ 2 := by positivity
      linarith
    intro h0
    rw [h0, zero_re] at hre
    exact lt_irrefl 0 hre
  have h1 : ContinuousAt (zetaW N) 2 := (analyticAt_zetaW_loc N (by norm_num)).continuousAt
  have h2 : ContinuousAt (fun s : ℂ ↦ zetaW N (1 - s)) 2 := by
    have hsub : ContinuousAt (fun s : ℂ ↦ 1 - s) 2 := continuousAt_const.sub continuousAt_id
    have hneg : ContinuousAt (zetaW N) (1 - (2 : ℂ)) := by
      rw [show (1 : ℂ) - 2 = -1 by norm_num]
      exact (analyticAt_zetaW_loc N (by norm_num)).continuousAt
    exact hneg.comp hsub
  have hcont : ContinuousAt (chiW N) 2 := by
    have heq : chiW N = fun s : ℂ ↦ zetaW N (1 - s) / zetaW N s := funext (chiW_apply N)
    rw [heq]
    exact h2.div h1 hzw2_ne
  have hval : chiW N 2 = 0 := by
    rw [chiW_apply, show (1 : ℂ) - 2 = -1 by norm_num, zetaW_neg_one, zero_div]
  simpa only [hval] using hcont.tendsto

private def chiWOneFactor (N : ℕ) (s : ℂ) : ℂ :=
  dslope (sawtoothSum N) 0 (1 - s) / (s * sawtoothSum N s)

private lemma analyticAt_chiWOneFactor {N : ℕ} (hN : 1 ≤ N) :
    AnalyticAt ℂ (chiWOneFactor N) 1 := by
  have hF : AnalyticOnNhd ℂ (sawtoothSum N) Set.univ := analyticOnNhd_sawtoothSum_loc N
  have hsub : AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) 1 := analyticAt_const.sub analyticAt_id
  have hnum : AnalyticAt ℂ (fun s : ℂ ↦ dslope (sawtoothSum N) 0 (1 - s)) 1 := by
    have hd : AnalyticAt ℂ (dslope (sawtoothSum N) 0) ((1 : ℂ) - 1) := by
      simpa only [sub_self] using (hF 0 (Set.mem_univ _)).dslope 0
    exact hd.comp hsub
  have hden : AnalyticAt ℂ (fun s : ℂ ↦ s * sawtoothSum N s) 1 :=
    analyticAt_id.mul (hF 1 (Set.mem_univ _))
  have hden1 : (1 : ℂ) * sawtoothSum N 1 ≠ 0 := by
    rw [one_mul, sawtoothSum_one]
    exact div_ne_zero (by exact_mod_cast (show N ≠ 0 by omega))
      (by exact_mod_cast Nat.succ_ne_zero N)
  exact hnum.div hden hden1

private lemma chiWOneFactor_one {N : ℕ} (hN : 1 ≤ N) :
    chiWOneFactor N 1 =
      ((((N : ℝ) + 1) * ((N : ℝ) - auxA N) / (N : ℝ) : ℝ) : ℂ) := by
  simp only [chiWOneFactor, sub_self, dslope_same, deriv_sawtoothSum_zero_loc, one_mul,
    sawtoothSum_one]
  have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1_ne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  push_cast
  field_simp [hN_ne, hN1_ne]

private lemma chiW_eventuallyEq_sq_mul_chiWOneFactor {N : ℕ} (hN : 1 ≤ N) :
    chiW N =ᶠ[𝓝[≠] (1 : ℂ)] fun s ↦ (s - 1) ^ 2 * chiWOneFactor N s := by
  have hF : AnalyticOnNhd ℂ (sawtoothSum N) Set.univ := analyticOnNhd_sawtoothSum_loc N
  have hne0 : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), s ≠ 0 :=
    (isOpen_ne (x := (0 : ℂ))).mem_nhds (by norm_num)
  have hF1_ne : sawtoothSum N 1 ≠ 0 := by
    rw [sawtoothSum_one]
    exact div_ne_zero (by exact_mod_cast (show N ≠ 0 by omega))
      (by exact_mod_cast Nat.succ_ne_zero N)
  have hF_ne : ∀ᶠ s : ℂ in 𝓝 (1 : ℂ), sawtoothSum N s ≠ 0 :=
    (hF 1 (Set.mem_univ _)).continuousAt.eventually_ne hF1_ne
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne0,
    nhdsWithin_le_nhds hF_ne] with s hs1 hs0 hFs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hF1s : sawtoothSum N (1 - s) = (1 - s) * dslope (sawtoothSum N) 0 (1 - s) := by
    have h := sub_smul_dslope (sawtoothSum N) 0 (1 - s)
    rw [sawtoothSum_zero, sub_zero, sub_zero, smul_eq_mul] at h
    exact h.symm
  rw [chiW_apply, zetaW_apply, zetaW_apply, hF1s, chiWOneFactor,
    show (1 : ℂ) - s - 1 = -s by ring]
  field_simp [hs0, hs1', hFs]
  ring

/-- Limit at $s = 1$: $\lim_{s \to 1, s \ne 1} \chi(N; s) = 0$ for every $N \ge 1$. -/
theorem tendsto_chiW_one {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (chiW N) (𝓝[≠] (1 : ℂ)) (nhds 0) := by
  have hc : ContinuousAt (fun s : ℂ ↦ (s - 1) ^ 2 * chiWOneFactor N s) 1 :=
    ((continuousAt_id.sub continuousAt_const).pow 2).mul
      (analyticAt_chiWOneFactor hN).continuousAt
  have hlim : Filter.Tendsto (fun s : ℂ ↦ (s - 1) ^ 2 * chiWOneFactor N s)
      (𝓝[≠] (1 : ℂ)) (nhds 0) := by
    simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (chiW_eventuallyEq_sq_mul_chiWOneFactor hN).symm

/-- Vanishing derivative at $s = 1$: $\lim_{s \to 1, s \ne 1} \chi'(N; s) = 0$ for every
$N \ge 1$. -/
theorem tendsto_deriv_chiW_one {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (deriv (chiW N)) (𝓝[≠] (1 : ℂ)) (nhds 0) := by
  have hψ_an : AnalyticAt ℂ (chiWOneFactor N) 1 := analyticAt_chiWOneFactor hN
  have hderiv_eq : deriv (chiW N) =ᶠ[𝓝[≠] (1 : ℂ)]
      fun s ↦ 2 * (s - 1) * chiWOneFactor N s + (s - 1) ^ 2 * deriv (chiWOneFactor N) s := by
    have hd := eventuallyEq_deriv_nhdsNE (chiW_eventuallyEq_sq_mul_chiWOneFactor hN)
    filter_upwards [hd, nhdsWithin_le_nhds hψ_an.eventually_analyticAt] with s hs hψs
    rw [hs]
    have hsq : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ 2) (2 * (s - 1)) s := by
      simpa using ((hasDerivAt_id' s).sub_const 1).fun_pow 2
    have hprod := hsq.fun_mul hψs.differentiableAt.hasDerivAt
    exact hprod.deriv
  have hc : ContinuousAt
      (fun s : ℂ ↦ 2 * (s - 1) * chiWOneFactor N s +
        (s - 1) ^ 2 * deriv (chiWOneFactor N) s) 1 :=
    ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
      hψ_an.continuousAt).add
      (((continuousAt_id.sub continuousAt_const).pow 2).mul hψ_an.deriv.continuousAt)
  have hlim : Filter.Tendsto
      (fun s : ℂ ↦ 2 * (s - 1) * chiWOneFactor N s + (s - 1) ^ 2 * deriv (chiWOneFactor N) s)
      (𝓝[≠] (1 : ℂ)) (nhds 0) := by
    simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hderiv_eq.symm

/-! ### Critical-line unit modulus and conjugate symmetry -/

/-- Complex-conjugate symmetry $\chi(N; \overline{s}) = \overline{\chi(N; s)}$. -/
theorem chiW_conj (N : ℕ) (s : ℂ) :
    chiW N (starRingEnd ℂ s) = starRingEnd ℂ (chiW N s) := by
  rw [chiW_apply, chiW_apply, map_div₀, ← zetaW_conj, ← zetaW_conj]
  have h1 : (1 : ℂ) - starRingEnd ℂ s = starRingEnd ℂ (1 - s) := by simp
  rw [h1]

/-- Conjugate symmetry in Cartesian coordinates:
$\chi(N; x + i y) = \overline{\chi(N; x - i y)}$. -/
theorem chiW_add_mul_I_eq_conj_sub (N : ℕ) (x y : ℝ) :
    chiW N ((x : ℂ) + (y : ℂ) * Complex.I) =
      starRingEnd ℂ (chiW N ((x : ℂ) - (y : ℂ) * Complex.I)) := by
  have hconj : (x : ℂ) + (y : ℂ) * Complex.I =
      starRingEnd ℂ ((x : ℂ) - (y : ℂ) * Complex.I) := by
    simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hconj, chiW_conj]

/-- Constant unit modulus on the critical line $\mathrm{Re}(s) = 1/2$:
$|\chi(N; 1/2 + i s)| = 1$ whenever $\zeta_w(N; 1/2 + i s) \ne 0$. -/
theorem norm_chiW_critical_line (N : ℕ) (s : ℝ)
    (h : zetaW N (1 / 2 + (s : ℂ) * Complex.I) ≠ 0) :
    ‖chiW N (1 / 2 + (s : ℂ) * Complex.I)‖ = 1 := by
  set z : ℂ := 1 / 2 + (s : ℂ) * Complex.I
  have h1z : 1 - z = starRingEnd ℂ z := by
    simp only [z, map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [chiW_apply, h1z, zetaW_conj, norm_div, RCLike.norm_conj,
    div_self (norm_ne_zero_iff.mpr h)]

/-! ### Successive-quotient limit at `s = 1` -/

/-- Limit at $s = 1$ of the quotient of successive reflection functions
$\chi(N + 1; s) / \chi(N; s)$ for every $N \ge 1$. -/
theorem tendsto_chiW_succ_div_chiW_one {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (fun s : ℂ ↦ chiW (N + 1) s / chiW N s) (𝓝[≠] (1 : ℂ))
      (nhds (((((N : ℝ) + 2) * (N : ℝ) * ((N : ℝ) + 1 - auxA (N + 1))) /
        (((N : ℝ) + 1) ^ 2 * ((N : ℝ) - auxA N)) : ℝ) : ℂ)) := by
  have hψN_an := analyticAt_chiWOneFactor hN
  have hψN1_an := analyticAt_chiWOneFactor (Nat.succ_pos N)
  have hψN_ne : chiWOneFactor N 1 ≠ 0 := by
    rw [chiWOneFactor_one hN]
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) - auxA N ≠ 0 := sub_ne_zero.mpr (ne_of_gt (auxA_lt hN))
    have h3 : (N : ℝ) ≠ 0 := by positivity
    exact_mod_cast div_ne_zero (mul_ne_zero h1 h2) h3
  have hlim_ratio : Filter.Tendsto (fun s : ℂ ↦ chiWOneFactor (N + 1) s / chiWOneFactor N s)
      (𝓝[≠] (1 : ℂ)) (nhds (chiWOneFactor (N + 1) 1 / chiWOneFactor N 1)) :=
    (hψN1_an.continuousAt.div hψN_an.continuousAt hψN_ne).tendsto.mono_left nhdsWithin_le_nhds
  have hval : chiWOneFactor (N + 1) 1 / chiWOneFactor N 1 =
      (((((N : ℝ) + 2) * (N : ℝ) * ((N : ℝ) + 1 - auxA (N + 1))) /
        (((N : ℝ) + 1) ^ 2 * ((N : ℝ) - auxA N)) : ℝ) : ℂ) := by
    rw [chiWOneFactor_one (Nat.succ_pos N), chiWOneFactor_one hN]
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hN1_ne : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hA_ne : ((N : ℝ) - auxA N : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (ne_of_gt (auxA_lt hN))
    push_cast
    field_simp [hN_ne, hN1_ne, hA_ne]
    ring
  rw [hval] at hlim_ratio
  refine hlim_ratio.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    chiW_eventuallyEq_sq_mul_chiWOneFactor hN,
    chiW_eventuallyEq_sq_mul_chiWOneFactor (Nat.succ_pos N)] with s hs1 heqN heqN1
  rw [heqN, heqN1]
  have hsq : (s - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hs1)
  rw [mul_div_mul_left _ _ hsq]

/-! ### Convergence to `nuFn` and residues at `0` and negative integers -/

/-- Convergence of $\chi(N; s)$ to $\nu(s) = \zeta(1 - s) / \zeta(s)$ in the open critical
strip $0 < \mathrm{Re}(s) < 1$ away from zeros of $\zeta$. -/
theorem tendsto_chiW_atTop_nuFn {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (hz : riemannZeta s ≠ 0) :
    Filter.Tendsto (fun N : ℕ ↦ chiW N s) Filter.atTop (nhds (nuFn s)) := by
  have hs_ne1 : s ≠ 1 := by intro h; rw [h, one_re] at hs1; exact lt_irrefl 1 hs1
  have h1s_pos : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have h1s_ne1 : 1 - s ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp only [sub_re, one_re] at this
    linarith
  have hnum := tendsto_zetaW_atTop h1s_pos h1s_ne1
  have hden := tendsto_zetaW_atTop hs0 hs_ne1
  rw [nuFn_apply]
  exact (hnum.div hden hz).congr fun N ↦ (chiW_apply N s).symm

/-- Derivative of the Riemann zeta function at negative even integers $-2k$ ($k \ge 1$):
$\zeta'(-2k) = \frac{(-1)^k (2k)!}{2 (2\pi)^{2k}} \zeta(1 + 2k)$. -/
theorem deriv_riemannZeta_neg_two_mul {k : ℕ} (hk : 1 ≤ k) :
    deriv riemannZeta (-(2 * k : ℂ)) =
      (-1 : ℂ) ^ k * ((2 * k).factorial : ℂ) / (2 * (2 * Real.pi : ℂ) ^ (2 * k)) *
        riemannZeta (1 + (2 * k : ℂ)) := by
  set z₀ : ℂ := -(2 * k : ℂ)
  let A : ℂ → ℂ := fun s ↦
    2 * (2 * Real.pi : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) * riemannZeta (1 - s)
  let B : ℂ → ℂ := fun s ↦ Complex.sin ((Real.pi : ℂ) * s / 2)
  have hfe : riemannZeta =ᶠ[𝓝 z₀] fun s ↦ A s * B s := by
    have hopen : IsOpen {s : ℂ | s.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have hz₀_re : z₀.re < 0 := by
      simp only [z₀, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
        sub_zero]
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    filter_upwards [hopen.mem_nhds hz₀_re] with s hs_re
    have h1s_re : 1 < (1 - s).re := by simp only [sub_re, one_re]; linarith
    have h1s_ne_neg : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := by
      intro n h
      have := congr_arg Complex.re h
      simp only [sub_re, one_re, neg_re, natCast_re] at this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have h1s_ne1 : 1 - s ≠ 1 := by
      intro h; rw [h, one_re] at h1s_re; exact lt_irrefl 1 h1s_re
    have h := riemannZeta_one_sub h1s_ne_neg h1s_ne1
    rw [sub_sub_cancel] at h
    have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) =
        Complex.sin ((Real.pi : ℂ) * s / 2) := by
      have heq : (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 := by
        ring
      rw [heq, Complex.cos_pi_div_two_sub]
    rw [h, hcos, show -(1 - s) = s - 1 by ring]
    simp only [A, B]
    ring
  rw [hfe.deriv_eq]
  have hA_diff : DifferentiableAt ℂ A z₀ := by
    have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
    have hpow : DifferentiableAt ℂ (fun s : ℂ ↦ (2 * Real.pi : ℂ) ^ (s - 1)) z₀ := by
      have heq : (fun s : ℂ ↦ (2 * Real.pi : ℂ) ^ (s - 1)) =
          fun s : ℂ ↦ Complex.exp (Complex.log (2 * Real.pi : ℂ) * (s - 1)) := by
        ext s; exact Complex.cpow_def_of_ne_zero h2pi_ne (s - 1)
      rw [heq]
      exact (differentiableAt_const _ |>.mul
        (differentiableAt_id.sub (differentiableAt_const 1))).cexp
    have hgam : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.Gamma (1 - s)) z₀ := by
      have h1z : ∀ m : ℕ, 1 - z₀ ≠ -(m : ℂ) := by
        intro m h
        have := congr_arg Complex.re h
        simp only [z₀, sub_re, one_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat,
          natCast_im, mul_zero, sub_zero] at this
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact (Complex.differentiableAt_Gamma (1 - z₀) h1z).comp z₀
        ((differentiableAt_const 1).sub differentiableAt_id)
    have hzeta : DifferentiableAt ℂ (fun s : ℂ ↦ riemannZeta (1 - s)) z₀ := by
      have h1z : 1 - z₀ ≠ 1 := by
        intro h
        have := congr_arg Complex.re h
        simp only [z₀, sub_re, one_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat,
          natCast_im, mul_zero, sub_zero] at this
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      exact (analyticOn_riemannZeta (1 - z₀) h1z).differentiableAt.comp z₀
        ((differentiableAt_const 1).sub differentiableAt_id)
    exact (((differentiableAt_const 2).mul hpow).mul hgam).mul hzeta
  have hB_deriv : HasDerivAt B ((-1 : ℂ) ^ k * ((Real.pi : ℂ) / 2)) z₀ := by
    have hlin : HasDerivAt (fun s : ℂ ↦ (Real.pi : ℂ) * s / 2) ((Real.pi : ℂ) / 2) z₀ := by
      simpa using ((hasDerivAt_id' z₀).const_mul (Real.pi : ℂ)).div_const (2 : ℂ)
    have hsin := hlin.csin
    have harg : (Real.pi : ℂ) * z₀ / 2 = -((k : ℂ) * (Real.pi : ℂ)) := by
      simp only [z₀]; ring
    have hcos_val : Complex.cos ((Real.pi : ℂ) * z₀ / 2) = (-1 : ℂ) ^ k := by
      rw [harg, Complex.cos_neg]
      have h : (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
      rw [h, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      push_cast; rfl
    rw [hcos_val] at hsin
    simpa [B] using hsin
  have hB0 : B z₀ = 0 := by
    simp only [B, z₀]
    rw [show (Real.pi : ℂ) * -(2 * (k : ℂ)) / 2 = -((k : ℂ) * (Real.pi : ℂ)) by ring,
      Complex.sin_neg]
    have h : (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [h, ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero, neg_zero]
  have hprod := hA_diff.hasDerivAt.fun_mul hB_deriv
  rw [hprod.deriv, hB0, mul_zero, zero_add]
  simp only [A, z₀]
  have h1z : (1 : ℂ) - -(2 * (k : ℂ)) = 1 + 2 * (k : ℂ) := by ring
  have hgam_val : Complex.Gamma (1 - -(2 * (k : ℂ))) = ((2 * k).factorial : ℂ) := by
    rw [show (1 : ℂ) - -(2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have hpow_val : (2 * (Real.pi : ℂ)) ^ (-(2 * (k : ℂ)) - 1) =
      ((2 * (Real.pi : ℂ)) ^ (2 * k) * (2 * (Real.pi : ℂ)))⁻¹ := by
    rw [show -(2 * (k : ℂ)) - 1 = -(((2 * k + 1 : ℕ) : ℂ)) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast, pow_succ]
  rw [hgam_val, hpow_val, h1z]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi_ne]

/-- Nonvanishing of $\zeta'(-2k)$ for every integer $k \ge 1$. -/
theorem deriv_riemannZeta_neg_two_mul_ne_zero {k : ℕ} (hk : 1 ≤ k) :
    deriv riemannZeta (-(2 * k : ℂ)) ≠ 0 := by
  rw [deriv_riemannZeta_neg_two_mul hk]
  have h1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2 : ((2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2 * k)
  have h3 : 2 * (2 * (Real.pi : ℂ)) ^ (2 * k) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero
      (by exact_mod_cast Real.pi_ne_zero)))
  have h4 : riemannZeta (1 + (2 * k : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    simp only [add_re, one_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact mul_ne_zero (div_ne_zero (mul_ne_zero h1 h2) h3) h4

/-- Residue of $\nu(s) = \zeta(1 - s) / \zeta(s)$ at negative even integers $-2k$ ($k \ge 1$). -/
theorem residue_nuFn_neg_even {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.Contour.residue nuFn (-(2 * k : ℂ)) =
      riemannZeta (1 + (2 * k : ℂ)) / deriv riemannZeta (-(2 * k : ℂ)) := by
  set z₀ : ℂ := -(2 * k : ℂ)
  have heq : nuFn = fun s : ℂ ↦ riemannZeta (1 - s) / riemannZeta s := funext nuFn_apply
  rw [heq]
  have hz₀_ne1 : z₀ ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp only [z₀, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero, one_re] at this
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1z₀_ne1 : 1 - z₀ ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp only [z₀, sub_re, one_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
      mul_zero, sub_zero] at this
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hg : AnalyticAt ℂ (fun s : ℂ ↦ riemannZeta (1 - s)) z₀ :=
    (analyticOn_riemannZeta (1 - z₀) h1z₀_ne1).comp (analyticAt_const.sub analyticAt_id)
  have hh : AnalyticAt ℂ riemannZeta z₀ := analyticOn_riemannZeta z₀ hz₀_ne1
  have hh0 : riemannZeta z₀ = 0 := by
    have hk_eq : z₀ = -2 * (((k - 1 : ℕ) : ℂ) + 1) := by
      simp only [z₀]
      rw [Nat.cast_sub hk, Nat.cast_one]
      ring
    rw [hk_eq]
    exact riemannZeta_neg_two_mul_nat_add_one (k - 1)
  have hh' : deriv riemannZeta z₀ ≠ 0 := deriv_riemannZeta_neg_two_mul_ne_zero hk
  rw [TauCeti.Contour.residue_div_of_zero_deriv_ne_zero hg hh hh0 hh',
    show (1 : ℂ) - z₀ = 1 + 2 * (k : ℂ) by simp only [z₀]; ring]

/-- Closed-form residue of $\nu(s)$ at negative even integers $-2k$ ($k \ge 1$):
$\mathrm{Res}_{s=-2k}(\nu(s)) = (-1)^k \cdot 2 (2\pi)^{2k} / (2k)!$. -/
theorem residue_nuFn_neg_even_eq_closed {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.Contour.residue nuFn (-(2 * k : ℂ)) =
      (-1 : ℂ) ^ k * 2 * (2 * Real.pi : ℂ) ^ (2 * k) / ((2 * k).factorial : ℂ) := by
  rw [residue_nuFn_neg_even hk, deriv_riemannZeta_neg_two_mul hk]
  have hzeta_ne : riemannZeta (1 + (2 * k : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    simp only [add_re, one_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hfac_ne : ((2 * k).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * k)
  have h2pi_ne : (2 * (Real.pi : ℂ)) ^ (2 * k) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
  have hsign_ne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  field_simp [hzeta_ne, hfac_ne, h2pi_ne, hsign_ne]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Vanishing of the residue of $\nu(s)$ at negative odd integers $-(2k + 1)$ ($k \ge 0$). -/
theorem residue_nuFn_neg_odd (k : ℕ) :
    TauCeti.Contour.residue nuFn (-((2 * k + 1 : ℕ) : ℂ)) = 0 := by
  set z₀ : ℂ := -((2 * k + 1 : ℕ) : ℂ)
  have hz₀_ne1 : z₀ ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp only [z₀, neg_re, natCast_re, one_re] at this
    have : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have h1z₀_ne1 : 1 - z₀ ≠ 1 := by
    intro h
    have := congr_arg Complex.re h
    simp only [z₀, sub_re, one_re, neg_re, natCast_re] at this
    have : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * k)
    linarith
  have hzeta_ne : riemannZeta z₀ ≠ 0 := by
    set w : ℂ := ((2 * k + 2 : ℕ) : ℂ)
    have hw_sub : 1 - w = z₀ := by simp only [w, z₀]; push_cast; ring
    have hw_ne_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := by
      intro n h
      have := congr_arg Complex.re h
      simp only [w, natCast_re, neg_re] at this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (2 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * k + 2 by omega)
      linarith
    have hw_ne1 : w ≠ 1 := by
      intro h
      have := congr_arg Complex.re h
      simp only [w, natCast_re, one_re] at this
      have : (2 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * k + 2 by omega)
      linarith
    rw [← hw_sub, riemannZeta_one_sub hw_ne_neg hw_ne1]
    have h2pi_ne : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero two_ne_zero
        (by exact_mod_cast Real.pi_ne_zero))]
      exact Complex.exp_ne_zero _
    have hgam_ne : Complex.Gamma w ≠ 0 := by
      rw [show w = ((2 * k + 1 : ℕ) : ℂ) + 1 by simp only [w]; push_cast; ring,
        Complex.Gamma_nat_eq_factorial]
      exact_mod_cast Nat.factorial_ne_zero (2 * k + 1)
    have hcos_ne : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
      have harg : (Real.pi : ℂ) * w / 2 = ((((k + 1 : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) := by
        simp only [w]; push_cast; ring
      rw [harg, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
      exact_mod_cast pow_ne_zero (k + 1) (by norm_num : (-1 : ℝ) ≠ 0)
    have hzw_ne : riemannZeta w ≠ 0 := by
      apply riemannZeta_ne_zero_of_one_lt_re
      simp only [w, natCast_re]
      exact_mod_cast (show 1 < 2 * k + 2 by omega)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2pi_ne) hgam_ne)
      hcos_ne) hzw_ne
  have han : AnalyticAt ℂ nuFn z₀ := by
    have heq : nuFn = fun s : ℂ ↦ riemannZeta (1 - s) / riemannZeta s := funext nuFn_apply
    rw [heq]
    exact ((analyticOn_riemannZeta (1 - z₀) h1z₀_ne1).comp
      (analyticAt_const.sub analyticAt_id)).div (analyticOn_riemannZeta z₀ hz₀_ne1) hzeta_ne
  exact TauCeti.Contour.residue_eq_zero_of_analyticAt han

/-- Residue of $\nu(s)$ at $s = 0$: $\mathrm{Res}_{s=0}(\nu(s)) = 2$. -/
theorem residue_nuFn_zero : TauCeti.Contour.residue nuFn 0 = 2 := by
  have hz0_ne : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  have hzeta_an0 : AnalyticAt ℂ riemannZeta 0 := analyticOn_riemannZeta 0 (by norm_num)
  have htend_sub : Filter.Tendsto (fun s : ℂ ↦ 1 - s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun s : ℂ ↦ 1 - s) 0 := continuousAt_const.sub continuousAt_id
      simpa [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h
      exact (Set.mem_compl_singleton_iff.mp hs)
        (by linear_combination -(Set.mem_singleton_iff.mp h))
  have hlim : Filter.Tendsto (fun s : ℂ ↦ (s - 0) * nuFn s) (𝓝[≠] (0 : ℂ)) (nhds 2) := by
    have hnum : Filter.Tendsto (fun s : ℂ ↦ -(((1 - s) - 1) * riemannZeta (1 - s)))
        (𝓝[≠] (0 : ℂ)) (nhds (-1)) := (riemannZeta_residue_one.comp htend_sub).neg
    have hden : Filter.Tendsto riemannZeta (𝓝[≠] (0 : ℂ)) (nhds (riemannZeta 0)) :=
      hzeta_an0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv := hnum.div hden hz0_ne
    have hval : (-1 : ℂ) / riemannZeta 0 = 2 := by rw [riemannZeta_zero]; norm_num
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp only [Pi.div_apply, nuFn_apply, sub_zero]
    ring
  have hdiff : ∀ᶠ s : ℂ in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ nuFn s := by
    have hne1 : ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), s ≠ 1 :=
      (isOpen_ne (x := (1 : ℂ))).mem_nhds (by norm_num)
    have hzne : ∀ᶠ s : ℂ in 𝓝 (0 : ℂ), riemannZeta s ≠ 0 :=
      hzeta_an0.continuousAt.eventually_ne hz0_ne
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne1,
      nhdsWithin_le_nhds hzne] with s hs0 hs1 hzs
    have heq : nuFn = fun w : ℂ ↦ riemannZeta (1 - w) / riemannZeta w := funext nuFn_apply
    rw [heq]
    have h1s_ne1 : 1 - s ≠ 1 :=
      fun h ↦ (Set.mem_compl_singleton_iff.mp hs0) (by linear_combination -h)
    have hnum_d : DifferentiableAt ℂ (fun w : ℂ ↦ riemannZeta (1 - w)) s :=
      (analyticOn_riemannZeta (1 - s) h1s_ne1).differentiableAt.comp s
        ((differentiableAt_const 1).sub differentiableAt_id)
    exact hnum_d.div (analyticOn_riemannZeta s hs1).differentiableAt hzs
  have hmero : MeromorphicAt nuFn 0 := TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hdiff hlim
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero hlim

/-- Counterexample at $s = -2$ refuting the sign error $\zeta(1 - n) / \zeta'(-n)$ in place of
$\zeta(1 + n) / \zeta'(-n)$ for positive even $n$. -/
theorem eq26_counterexample_neg_two :
    TauCeti.Contour.residue nuFn (-2) ≠ riemannZeta (1 - 2) / deriv riemannZeta (-2) := by
  have hres := residue_nuFn_neg_even (k := 1) (by decide)
  have hd_ne := deriv_riemannZeta_neg_two_mul_ne_zero (k := 1) (by decide)
  have h2eq : -(2 * ((1 : ℕ) : ℂ)) = -2 := by norm_num
  have h3eq : 1 + 2 * ((1 : ℕ) : ℂ) = 3 := by norm_num
  rw [h2eq, h3eq] at hres
  rw [h2eq] at hd_ne
  intro hEq
  rw [hres, show (1 : ℂ) - 2 = -1 by norm_num] at hEq
  have hzeta_eq : riemannZeta 3 = riemannZeta (-1) := by
    exact (div_left_inj₀ hd_ne).mp hEq
  have hz_neg1 : riemannZeta (-1) = -1 / 12 := by
    have h := riemannZeta_one_sub (s := 2) (fun n h ↦ by
      have := congr_arg Complex.re h
      simp only [re_ofNat, neg_re, natCast_re] at this
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith) (by norm_num)
    rw [show (1 : ℂ) - 2 = -1 by norm_num] at h
    have hgam : Complex.Gamma (2 : ℂ) = 1 := by
      rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
      norm_num
    have hcos : Complex.cos ((Real.pi : ℂ) * 2 / 2) = -1 := by
      rw [show (Real.pi : ℂ) * 2 / 2 = (Real.pi : ℂ) by ring, Complex.cos_pi]
    have hpow : (2 * (Real.pi : ℂ)) ^ (-(2 : ℂ)) = ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ := by
      rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rw [h, hgam, hcos, hpow, riemannZeta_two]
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi_ne]
    ring
  have hz3_pos : 0 < (riemannZeta 3).re := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : (1 : ℝ) < (3 : ℂ).re)]
    have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (3 : ℂ) =
        ((1 / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
      intro n
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast; rfl
    have hsumm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
      have h0 := (Real.summable_one_div_nat_pow).mpr (by decide : 1 < 3)
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
    have htsum_eq : (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (3 : ℂ)) =
        ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
      simp_rw [hterm]
      exact (Complex.ofReal_tsum _).symm
    rw [htsum_eq, Complex.ofReal_re]
    have hle : (1 : ℝ) ≤ ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 3 := by
      have h0 := hsumm.le_tsum 0 (fun n _ ↦ by positivity)
      simpa only [Nat.cast_zero, zero_add, one_pow, div_one] using h0
    linarith
  rw [hzeta_eq, hz_neg1] at hz3_pos
  norm_num at hz3_pos

end Papers.arxiv_1210_7357
