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
public import Papers.arxiv_1210_7357.ResidueFormulas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Residue Asymptotics and Sign Change for `arXiv:1210.7357`

This module proves the asymptotic limit $\lim_{N \to \infty} \mathrm{Res}_{s=0}(\chi(N; s)) = 1$
(Equation (15)) and the sign change of the residue from negative to positive between $N = 176$
and $N = 177$ (Abstract and Section 1.1.2) for the closed-form residue expression
`chiWZeroResidueExpr`. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_1210_7357

open Filter Finset Topology

/-! ### Exact algebraic simplification of `chiWZeroResidueExpr` -/

private lemma sum_Icc_inv_eq_range (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((k : ℝ))⁻¹ = ∑ k ∈ Finset.range M, ((1 : ℝ) + (k : ℝ))⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ]
    push_cast
    ring

private lemma digamma_add_two_add_eulerMascheroni (N : ℕ) :
    Real.digamma ((N : ℝ) + 2) + Real.eulerMascheroniConstant = (harmonic (N + 1) : ℝ) := by
  have hne : ∀ m : ℕ, (1 : ℝ) ≠ -(m : ℝ) := by
    intro m; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdg := Real.digamma_apply_add_nat hne (N + 1)
  have harg : (1 : ℝ) + ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
  rw [harg, Real.digamma_one] at hdg
  have hharm : (harmonic (N + 1) : ℝ) = ∑ k ∈ Finset.range (N + 1), ((1 : ℝ) + (k : ℝ))⁻¹ := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact sum_Icc_inv_eq_range (N + 1)
  linarith

private lemma log_Gamma_nat_add_one (N : ℕ) :
    Real.log (Real.Gamma ((N : ℝ) + 1)) = ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
  rw [Real.Gamma_nat_eq_factorial]
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih, hIcc, Finset.sum_insert hnot]

private noncomputable def resDenom (N : ℕ) : ℝ :=
  (N : ℝ) - auxA N

private noncomputable def resLinear (N : ℕ) : ℝ :=
  (harmonic N : ℝ) - ((N : ℝ) / ((N : ℝ) + 1)) * (Real.log ((N : ℝ) + 1) - 1)

private noncomputable def resQuad (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ)) - auxC N

private lemma resDenom_pos {N : ℕ} (hN : 1 ≤ N) : 0 < resDenom N := by
  unfold resDenom
  linarith [auxA_lt hN]

private lemma chiWZeroResidueExpr_eq_num_div {N : ℕ} (hN : 1 ≤ N) :
    chiWZeroResidueExpr N =
      ((N : ℝ) * resQuad N - ((N : ℝ) + 1) * resLinear N * resDenom N) /
        (((N : ℝ) + 1) * (resDenom N) ^ 2) := by
  have hA : resDenom N ≠ 0 := (resDenom_pos hN).ne'
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hdg := digamma_add_two_add_eulerMascheroni N
  have hharm : (harmonic (N + 1) : ℝ) = (harmonic N : ℝ) + ((N : ℝ) + 1)⁻¹ := by
    rw [harmonic_succ]; push_cast; rfl
  have hgam := log_Gamma_nat_add_one N
  have hb := auxB_eq N
  rw [chiWZeroResidueExpr_apply, hgam, hb]
  have hdg' : Real.eulerMascheroniConstant + Real.digamma ((N : ℝ) + 2) =
      (harmonic N : ℝ) + ((N : ℝ) + 1)⁻¹ := by linarith
  have hsub : auxA N - (N : ℝ) = -resDenom N := by unfold resDenom; ring
  have hsub' : (N : ℝ) - auxA N = resDenom N := rfl
  rw [show 1 + Real.eulerMascheroniConstant + Real.digamma ((N : ℝ) + 2) =
        1 + (Real.eulerMascheroniConstant + Real.digamma ((N : ℝ) + 2)) by ring,
    hdg', hsub, hsub']
  have hlin : 1 + ((harmonic N : ℝ) + ((N : ℝ) + 1)⁻¹) - 2 / ((N : ℝ) + 1) +
      -((N : ℝ) / ((N : ℝ) + 1)) * Real.log ((N : ℝ) + 1) = resLinear N := by
    unfold resLinear
    field_simp
    ring
  rw [hlin]
  change (resLinear N - (N : ℝ) * resQuad N / (resDenom N * ((N : ℝ) + 1))) / (-resDenom N) = _
  field_simp
  ring

private lemma chiWZeroResidueExpr_eq_sub {N : ℕ} (hN : 1 ≤ N) :
    chiWZeroResidueExpr N =
      ((N : ℝ) / ((N : ℝ) + 1)) * (resQuad N / (resDenom N) ^ 2) - resLinear N / resDenom N := by
  rw [chiWZeroResidueExpr_eq_num_div hN]
  have hA : resDenom N ≠ 0 := (resDenom_pos hN).ne'
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-! ### Elementary logarithmic inequalities and asymptotic limit (Equation 15) -/

private lemma log_one_add_ge {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_id t).const_add 1).log ht1
      simpa using h
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      have hval : (2 : ℕ) * t ^ (2 - 1) / 2 = t := by norm_num
      rwa [hval] at h
    have h3 : HasDerivAt f (1 / (1 + t) - 1 + t) t :=
      (h1.fun_sub (hasDerivAt_id t)).fun_add h2
    have hval : 1 / (1 + t) - 1 + t = t ^ 2 / (1 + t) := by field_simp; ring
    rwa [hval] at h3
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [(hderiv t (interior_subset ht)).deriv]
      positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

private lemma log_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 3 / (1 + t)) t := by
    intro t ht
    have ht1 : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const 2
      have hval : (2 : ℕ) * t ^ (2 - 1) / 2 = t := by norm_num
      rwa [hval] at h
    have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (t ^ 2) t := by
      have h := (hasDerivAt_pow 3 t).div_const 3
      have hval : (3 : ℕ) * t ^ (3 - 1) / 3 = t ^ 2 := by norm_num
      rwa [hval] at h
    have hall : HasDerivAt g (1 - t + t ^ 2 - 1 / (1 + t)) t :=
      (((hasDerivAt_id t).fun_sub h2).fun_add h3).fun_sub hlog
    have hval : 1 - t + t ^ 2 - 1 / (1 + t) = t ^ 3 / (1 + t) := by field_simp; ring
    rwa [hval] at hall
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [(hderiv t (interior_subset ht)).deriv]
      positivity
  have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [g, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at hle
  linarith

private lemma log_diff_eq_log_one_add {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [← Real.log_div (by positivity) hn_pos.ne']
  congr 1
  field_simp

private lemma one_sub_mul_log_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * (n : ℝ)) - 1 / (3 * (n : ℝ) ^ 2) ≤
        1 - (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ∧
      1 - (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) := by
  rw [log_diff_eq_log_one_add hn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hx : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hlo := log_one_add_ge hx
  have hhi := log_one_add_le hx
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hhi hn_pos.le
    have hsimp : (n : ℝ) * (1 / (n : ℝ) - (1 / (n : ℝ)) ^ 2 / 2 + (1 / (n : ℝ)) ^ 3 / 3) =
        1 - 1 / (2 * (n : ℝ)) + 1 / (3 * (n : ℝ) ^ 2) := by field_simp
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hlo hn_pos.le
    have hsimp : (n : ℝ) * (1 / (n : ℝ) - (1 / (n : ℝ)) ^ 2 / 2) = 1 - 1 / (2 * (n : ℝ)) := by
      field_simp
    linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  have haux : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 ≤
      if M = 0 then 0 else 2 - 1 / (M : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      cases M with
      | zero => simp; norm_num
      | succ M =>
        have hIcc : Finset.Icc 1 (M + 2) = insert (M + 2) (Finset.Icc 1 (M + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : M + 2 ∉ Finset.Icc 1 (M + 1) := by simp
        simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte, one_ne_zero] at ih ⊢
        rw [hIcc, Finset.sum_insert hnot]
        have hstep : (1 : ℝ) / ((M + 2 : ℕ) : ℝ) ^ 2 ≤
            1 / ((M + 1 : ℕ) : ℝ) - 1 / ((M + 2 : ℕ) : ℝ) := by
          have h1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
          have h2 : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
          rw [div_sub_div _ _ h1.ne' h2.ne']
          have hnum : (1 : ℝ) * ((M + 2 : ℕ) : ℝ) - ((M + 1 : ℕ) : ℝ) * 1 = 1 := by
            push_cast; ring
          rw [hnum]
          apply div_le_div_of_nonneg_left zero_le_one (by positivity)
          have hle : ((M + 1 : ℕ) : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by push_cast; linarith
          nlinarith
        linarith
  have h := haux N
  split_ifs at h with h0
  · linarith
  · have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma antitoneOn_log_div : AntitoneOn (fun x : ℝ ↦ Real.log x / x) (Set.Ici 3) := by
  have hderiv : ∀ x ∈ Set.Ici (3 : ℝ),
      HasDerivAt (fun u : ℝ ↦ Real.log u / u) ((1 - Real.log x) / x ^ 2) x := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := by linarith [Set.mem_Ici.mp hx]
    have h := (Real.hasDerivAt_log hx_pos.ne').fun_div (hasDerivAt_id x) hx_pos.ne'
    have hval : (x⁻¹ * x - Real.log x * 1) / x ^ 2 = (1 - Real.log x) / x ^ 2 := by
      field_simp
    rwa [show id x = x from rfl, hval] at h
  apply antitoneOn_of_deriv_nonpos (convex_Ici 3)
  · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx3 : (3 : ℝ) ≤ x := Set.mem_Ici.mp (interior_subset hx)
    rw [(hderiv x (interior_subset hx)).deriv]
    have h1 : (1 : ℝ) ≤ Real.log x := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlog : Real.log (Real.exp 1) ≤ Real.log x :=
        Real.log_le_log (Real.exp_pos 1) (le_trans he.le hx3)
      rwa [Real.log_exp] at hlog
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

private lemma half_log_sq_diff_bounds {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ≤
        (Real.log ((n : ℝ) + 1)) ^ 2 / 2 - (Real.log (n : ℝ)) ^ 2 / 2 ∧
      (Real.log ((n : ℝ) + 1)) ^ 2 / 2 - (Real.log (n : ℝ)) ^ 2 / 2 ≤
        Real.log (n : ℝ) / (n : ℝ) := by
  let F : ℝ → ℝ := fun x ↦ (Real.log x) ^ 2 / 2
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) < (n : ℝ) + 1 := by linarith
  have hderiv : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt F (Real.log x / x) x := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := by linarith [hx.1]
    have h := ((Real.hasDerivAt_log hx_pos.ne').fun_pow 2).div_const 2
    have hval : (2 : ℕ) * Real.log x ^ (2 - 1) * x⁻¹ / 2 = Real.log x / x := by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
    rwa [hval] at h
  have hcont : ContinuousOn F (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ Real.log x / x) hlt hcont
    (fun x hx ↦ hderiv x ⟨hx.1.le, hx.2.le⟩)
  have hval : Real.log c / c = F ((n : ℝ) + 1) - F (n : ℝ) := by
    rw [hslope, show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, div_one]
  have hlo : Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) ≤ Real.log c / c :=
    antitoneOn_log_div (Set.mem_Ici.mpr (by linarith [hn3, hc.1]))
      (Set.mem_Ici.mpr (by linarith [hn3])) hc.2.le
  have hhi : Real.log c / c ≤ Real.log (n : ℝ) / (n : ℝ) :=
    antitoneOn_log_div (Set.mem_Ici.mpr hn3)
      (Set.mem_Ici.mpr (by linarith [hn3, hc.1])) hc.1.le
  exact ⟨hval ▸ hlo, hval ▸ hhi⟩

private lemma sum_log_div_lower {N : ℕ} (hN : 3 ≤ N) :
    (Real.log (N : ℝ)) ^ 2 / 2 - (Real.log 3) ^ 2 / 2 ≤
      ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) := by
  have hsub : ∑ n ∈ Finset.Icc 3 N, Real.log (n : ℝ) / (n : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k hk _
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact div_nonneg (Real.log_nonneg hk1) (by linarith)
  have htel : ∀ M : ℕ, 3 ≤ M →
      (Real.log ((M : ℝ) + 1)) ^ 2 / 2 - (Real.log 3) ^ 2 / 2 ≤
        ∑ n ∈ Finset.Icc 3 M, Real.log (n : ℝ) / (n : ℝ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      by_cases hM3 : 3 ≤ M
      · have hIcc : Finset.Icc 3 (M + 1) = insert (M + 1) (Finset.Icc 3 M) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : M + 1 ∉ Finset.Icc 3 M := by simp
        rw [hIcc, Finset.sum_insert hnot]
        have hstep := (half_log_sq_diff_bounds (by omega : 3 ≤ M + 1)).2
        have ih' := ih hM3
        push_cast at hstep ⊢
        linarith
      · have hMeq : M + 1 = 3 := by omega
        rw [hMeq]
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hstep := (half_log_sq_diff_bounds (le_refl 3)).2
        push_cast at hstep ⊢
        exact hstep
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_le : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
    Real.log_le_log hNpos (by linarith)
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log ((N : ℝ) + 1)) ^ 2 := by nlinarith
  linarith [htel N hN]

private lemma sum_log_div_upper {N : ℕ} (hN : 4 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) ≤
      (Real.log (N : ℝ)) ^ 2 / 2 +
        (Real.log 2 / 2 + Real.log 3 / 3 - (Real.log 3) ^ 2 / 2) := by
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 3 ∪ Finset.Icc 4 N := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hhead : ∑ n ∈ Finset.Icc (1 : ℕ) 3, Real.log (n : ℝ) / (n : ℝ) =
      Real.log 2 / 2 + Real.log 3 / 3 := by
    have hset : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
    rw [hset]
    simp [Real.log_one]
  have htail : ∀ M : ℕ, 4 ≤ M →
      ∑ n ∈ Finset.Icc 4 M, Real.log (n : ℝ) / (n : ℝ) ≤
        (Real.log (M : ℝ)) ^ 2 / 2 - (Real.log 3) ^ 2 / 2 := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      by_cases hM4 : 4 ≤ M
      · have hIcc : Finset.Icc 4 (M + 1) = insert (M + 1) (Finset.Icc 4 M) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : M + 1 ∉ Finset.Icc 4 M := by simp
        rw [hIcc, Finset.sum_insert hnot]
        have hstep := (half_log_sq_diff_bounds (by omega : 3 ≤ M)).1
        have ih' := ih hM4
        push_cast at hstep ⊢
        linarith
      · have hMeq : M + 1 = 4 := by omega
        rw [hMeq]
        simp only [Finset.Icc_self, Finset.sum_singleton]
        have hstep := (half_log_sq_diff_bounds (le_refl 3)).1
        norm_num at hstep ⊢
        exact hstep
  linarith [hhead, htail N hN]

private lemma tendsto_log_nat_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_add_one_div_add_one :
    Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1)) atTop (nhds 0) := by
  have hlo : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) := by
    filter_upwards with N
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])) (by positivity)
  have hhi : ∀ᶠ N : ℕ in atTop,
      Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) ≤ 2 / Real.sqrt ((N : ℝ) + 1) := by
    filter_upwards with N
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hsq : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hpos.le
    have hspos : (0 : ℝ) < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hpos
    have hlog : Real.log ((N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by
      conv_lhs => rw [← hsq]
      rw [Real.log_pow]
      ring
    have hle : Real.log (Real.sqrt ((N : ℝ) + 1)) ≤ Real.sqrt ((N : ℝ) + 1) := by
      linarith [Real.log_le_sub_one_of_pos hspos]
    rw [hlog, div_le_div_iff₀ hpos hspos]
    nlinarith [hsq]
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt ((N : ℝ) + 1)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
      le_trans (le_max_left b 0) (by
        have h0 : 0 ≤ max b 0 := le_max_right b 0
        rw [← Real.sqrt_sq h0]
        exact Real.sqrt_le_sqrt hx)⟩).comp h1
  have htop : Tendsto (fun N : ℕ ↦ (2 : ℝ) / Real.sqrt ((N : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop hlo hhi

private lemma tendsto_harmonic_div_log :
    Tendsto (fun N : ℕ ↦ (harmonic N : ℝ) / Real.log (N : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ ((harmonic N : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ))
      atTop (nhds 0) :=
    Real.tendsto_harmonic_sub_log.div_atTop tendsto_log_nat_atTop
  have h2 : Tendsto (fun N : ℕ ↦ 1 + ((harmonic N : ℝ) - Real.log (N : ℝ)) / Real.log (N : ℝ))
      atTop (nhds (1 + 0)) := tendsto_const_nhds.add h1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hlog : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  field_simp
  ring

private lemma tendsto_nat_div_add_one :
    Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) atTop (nhds 1) := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / ((N : ℝ) + 1)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub h1
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards with N
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma tendsto_resLinear :
    Tendsto resLinear atTop (nhds (Real.eulerMascheroniConstant + 1)) := by
  have heq : resLinear = fun N : ℕ ↦
      ((harmonic N : ℝ) - Real.log ((N : ℝ) + 1)) +
        Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) + (N : ℝ) / ((N : ℝ) + 1) := by
    ext N
    unfold resLinear
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [heq]
  have h := (Real.tendsto_harmonic_sub_log_add_one.add tendsto_log_add_one_div_add_one).add
    tendsto_nat_div_add_one
  simpa using h

private lemma tendsto_resDenom_div_log :
    Tendsto (fun N : ℕ ↦ resDenom N / Real.log (N : ℝ)) atTop (nhds (1 / 2)) := by
  have hbounds : ∀ N : ℕ, 1 ≤ N →
      (1 / 2 : ℝ) * (harmonic N : ℝ) - 2 / 3 ≤ resDenom N ∧
        resDenom N ≤ (1 / 2 : ℝ) * (harmonic N : ℝ) := by
    intro N hN
    have hAeq : resDenom N = ∑ n ∈ Finset.Icc 1 N,
        (1 - (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))) := by
      unfold resDenom
      rw [auxA_apply, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
      simp
    have hharm : (harmonic N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [one_div]
    rw [hAeq]
    constructor
    · have h1 : ∑ n ∈ Finset.Icc 1 N, (1 / (2 * (n : ℝ)) - 1 / (3 * (n : ℝ) ^ 2)) ≤
          ∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))) :=
        Finset.sum_le_sum fun n hn ↦ (one_sub_mul_log_bounds (Finset.mem_Icc.mp hn).1).1
      rw [Finset.sum_sub_distrib] at h1
      have hs1 : ∑ n ∈ Finset.Icc 1 N, 1 / (2 * (n : ℝ)) = (1 / 2 : ℝ) * (harmonic N : ℝ) := by
        rw [hharm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      have hs2 : ∑ n ∈ Finset.Icc 1 N, 1 / (3 * (n : ℝ) ^ 2) =
          (1 / 3 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      have hsq := sum_inv_sq_le_two N
      linarith
    · have h2 : ∑ n ∈ Finset.Icc 1 N,
            (1 - (n : ℝ) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))) ≤
          ∑ n ∈ Finset.Icc 1 N, 1 / (2 * (n : ℝ)) :=
        Finset.sum_le_sum fun n hn ↦ (one_sub_mul_log_bounds (Finset.mem_Icc.mp hn).1).2
      have hs1 : ∑ n ∈ Finset.Icc 1 N, 1 / (2 * (n : ℝ)) = (1 / 2 : ℝ) * (harmonic N : ℝ) := by
        rw [hharm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      linarith
  have hlo_t : Tendsto (fun N : ℕ ↦
      (1 / 2 : ℝ) * ((harmonic N : ℝ) / Real.log (N : ℝ)) - (2 / 3 : ℝ) / Real.log (N : ℝ))
      atTop (nhds (1 / 2)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * ((harmonic N : ℝ) / Real.log (N : ℝ)))
        atTop (nhds ((1 / 2 : ℝ) * 1)) := tendsto_const_nhds.mul tendsto_harmonic_div_log
    have h2 : Tendsto (fun N : ℕ ↦ (2 / 3 : ℝ) / Real.log (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_nat_atTop
    simpa using h1.sub h2
  have hhi_t : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * ((harmonic N : ℝ) / Real.log (N : ℝ)))
      atTop (nhds (1 / 2)) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ)).mul tendsto_harmonic_div_log)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1 := (hbounds N (by omega)).1
    rw [show (1 / 2 : ℝ) * ((harmonic N : ℝ) / Real.log (N : ℝ)) - (2 / 3 : ℝ) / Real.log (N : ℝ) =
        ((1 / 2 : ℝ) * (harmonic N : ℝ) - 2 / 3) / Real.log (N : ℝ) by ring]
    exact div_le_div_of_nonneg_right h1 hlog.le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h2 := (hbounds N (by omega)).2
    rw [show (1 / 2 : ℝ) * ((harmonic N : ℝ) / Real.log (N : ℝ)) =
        ((1 / 2 : ℝ) * (harmonic N : ℝ)) / Real.log (N : ℝ) by ring]
    exact div_le_div_of_nonneg_right h2 hlog.le

private lemma tendsto_resQuad_div_log_sq :
    Tendsto (fun N : ℕ ↦ resQuad N / (Real.log (N : ℝ)) ^ 2) atTop (nhds (1 / 4)) := by
  have hterm : ∀ n : ℕ, 1 ≤ n →
      Real.log (n : ℝ) / (2 * (n : ℝ)) - 1 / (n : ℝ) ≤
          Real.log (n : ℝ) - (1 / 2 : ℝ) * ((n : ℝ) *
            ((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2)) ∧
        Real.log (n : ℝ) - (1 / 2 : ℝ) * ((n : ℝ) *
            ((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2)) ≤
          Real.log (n : ℝ) / (2 * (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    set Δ := Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)
    have hrew : Real.log (n : ℝ) - (1 / 2 : ℝ) * ((n : ℝ) *
        ((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2)) =
        Real.log (n : ℝ) * (1 - (n : ℝ) * Δ) - (n : ℝ) / 2 * Δ ^ 2 := by
      simp only [Δ]; ring
    rw [hrew]
    have hb := one_sub_mul_log_bounds hn
    have hΔ_nn : 0 ≤ Δ := by
      simp only [Δ, sub_nonneg]
      exact Real.log_le_log hn_pos (by linarith)
    have hΔ_le : Δ ≤ 1 / (n : ℝ) := by
      simp only [Δ]
      rw [log_diff_eq_log_one_add hn]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (n : ℝ) by positivity)]
    have hΔ_sq : (n : ℝ) / 2 * Δ ^ 2 ≤ 1 / (2 * (n : ℝ)) := by
      have hsq : Δ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := by nlinarith
      have hmul : (n : ℝ) / 2 * Δ ^ 2 ≤ (n : ℝ) / 2 * (1 / (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have hsimp : (n : ℝ) / 2 * (1 / (n : ℝ)) ^ 2 = 1 / (2 * (n : ℝ)) := by field_simp
      linarith
    have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hlog_div_sq : Real.log (n : ℝ) / (3 * (n : ℝ) ^ 2) ≤ 1 / (3 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    constructor
    · have h1 : Real.log (n : ℝ) * (1 / (2 * (n : ℝ)) - 1 / (3 * (n : ℝ) ^ 2)) ≤
          Real.log (n : ℝ) * (1 - (n : ℝ) * Δ) :=
        mul_le_mul_of_nonneg_left hb.1 hlog_nn
      have h2 : 1 / (3 * (n : ℝ)) + 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) := by
        have h1' : (1 : ℝ) / (3 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 5 / (6 * (n : ℝ)) := by
          field_simp; ring
        rw [h1', div_le_div_iff₀ (by positivity) hn_pos]
        linarith
      have h3 : Real.log (n : ℝ) * (1 / (2 * (n : ℝ)) - 1 / (3 * (n : ℝ) ^ 2)) =
          Real.log (n : ℝ) / (2 * (n : ℝ)) - Real.log (n : ℝ) / (3 * (n : ℝ) ^ 2) := by ring
      linarith
    · have h1 : Real.log (n : ℝ) * (1 - (n : ℝ) * Δ) ≤ Real.log (n : ℝ) * (1 / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hb.2 hlog_nn
      have h2 : 0 ≤ (n : ℝ) / 2 * Δ ^ 2 := by positivity
      have h3 : Real.log (n : ℝ) * (1 / (2 * (n : ℝ))) = Real.log (n : ℝ) / (2 * (n : ℝ)) := by
        ring
      linarith
  have hQeq : ∀ N : ℕ, resQuad N = ∑ n ∈ Finset.Icc 1 N,
      (Real.log (n : ℝ) - (1 / 2 : ℝ) * ((n : ℝ) *
        ((Real.log ((n : ℝ) + 1)) ^ 2 - (Real.log (n : ℝ)) ^ 2))) := by
    intro N
    unfold resQuad
    rw [auxC_apply, Finset.mul_sum, Finset.sum_sub_distrib]
  have hharm : ∀ N : ℕ, (harmonic N : ℝ) = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
    intro N
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact Finset.sum_congr rfl fun n _ ↦ by rw [one_div]
  have hlog_sq_atTop : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 2) atTop atTop := by
    have hmul := tendsto_log_nat_atTop.atTop_mul_atTop₀ tendsto_log_nat_atTop
    exact hmul.congr fun N ↦ (sq (Real.log (N : ℝ))).symm
  have hH_div_sq : Tendsto (fun N : ℕ ↦ (harmonic N : ℝ) / (Real.log (N : ℝ)) ^ 2)
      atTop (nhds 0) := by
    have h := tendsto_harmonic_div_log.div_atTop tendsto_log_nat_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N _
    ring
  set C0 : ℝ := Real.log 2 / 2 + Real.log 3 / 3 - (Real.log 3) ^ 2 / 2
  have hC0 : C0 = Real.log 2 / 2 + Real.log 3 / 3 - (Real.log 3) ^ 2 / 2 := rfl
  have hlo_t : Tendsto (fun N : ℕ ↦
      (1 / 4 : ℝ) - ((Real.log 3) ^ 2 / 4) / (Real.log (N : ℝ)) ^ 2 -
        (harmonic N : ℝ) / (Real.log (N : ℝ)) ^ 2) atTop (nhds (1 / 4)) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((Real.log 3) ^ 2 / 4) / (Real.log (N : ℝ)) ^ 2)
        atTop (nhds 0) := tendsto_const_nhds.div_atTop hlog_sq_atTop
    simpa using ((tendsto_const_nhds (x := (1 / 4 : ℝ))).sub h1).sub hH_div_sq
  have hhi_t : Tendsto (fun N : ℕ ↦
      (1 / 4 : ℝ) + (C0 / 2) / (Real.log (N : ℝ)) ^ 2) atTop (nhds (1 / 4)) := by
    have h1 : Tendsto (fun N : ℕ ↦ (C0 / 2) / (Real.log (N : ℝ)) ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_sq_atTop
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with N hN
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog
    have hsum1 : ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ) / (2 * (n : ℝ)) - 1 / (n : ℝ)) ≤
        resQuad N := by
      rw [hQeq N]
      exact Finset.sum_le_sum fun n hn ↦ (hterm n (Finset.mem_Icc.mp hn).1).1
    rw [Finset.sum_sub_distrib, ← hharm N] at hsum1
    have hhalf : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (2 * (n : ℝ)) =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hSlo := sum_log_div_lower (by omega : 3 ≤ N)
    have hQlo : (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2 - (Real.log 3) ^ 2 / 4 - (harmonic N : ℝ) ≤
        resQuad N := by linarith
    have hrew : (1 / 4 : ℝ) - ((Real.log 3) ^ 2 / 4) / (Real.log (N : ℝ)) ^ 2 -
        (harmonic N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
        ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2 - (Real.log 3) ^ 2 / 4 - (harmonic N : ℝ)) /
          (Real.log (N : ℝ)) ^ 2 := by
      field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right hQlo hsq_pos.le
  · filter_upwards [eventually_ge_atTop 4] with N hN
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlog
    have hsum2 : resQuad N ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (2 * (n : ℝ)) := by
      rw [hQeq N]
      exact Finset.sum_le_sum fun n hn ↦ (hterm n (Finset.mem_Icc.mp hn).1).2
    have hhalf : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (2 * (n : ℝ)) =
        (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hShi := sum_log_div_upper hN
    have hQhi : resQuad N ≤ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2 + C0 / 2 := by linarith [hC0]
    have hrew : (1 / 4 : ℝ) + (C0 / 2) / (Real.log (N : ℝ)) ^ 2 =
        ((1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 2 + C0 / 2) / (Real.log (N : ℝ)) ^ 2 := by
      field_simp
    rw [hrew]
    exact div_le_div_of_nonneg_right hQhi hsq_pos.le

/-- Equation (15): the residue of $\chi(N; s)$ at $s = 0$ converges to $1$ as $N \to \infty$. -/
theorem tendsto_chiWZeroResidueExpr_one :
    Filter.Tendsto chiWZeroResidueExpr Filter.atTop (nhds 1) := by
  have hA_atTop : Tendsto resDenom atTop atTop := by
    have h := tendsto_resDenom_div_log.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      tendsto_log_nat_atTop
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog : Real.log (N : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    field_simp
  have hlin_div : Tendsto (fun N : ℕ ↦ resLinear N / resDenom N) atTop (nhds 0) :=
    tendsto_resLinear.div_atTop hA_atTop
  have hden_sq : Tendsto (fun N : ℕ ↦ (resDenom N / Real.log (N : ℝ)) ^ 2)
      atTop (nhds ((1 / 2 : ℝ) ^ 2)) :=
    tendsto_resDenom_div_log.pow 2
  have hratio : Tendsto (fun N : ℕ ↦
      (resQuad N / (Real.log (N : ℝ)) ^ 2) / (resDenom N / Real.log (N : ℝ)) ^ 2)
      atTop (nhds ((1 / 4 : ℝ) / (1 / 2 : ℝ) ^ 2)) :=
    tendsto_resQuad_div_log_sq.div hden_sq (by norm_num)
  have hcomb : Tendsto (fun N : ℕ ↦
      ((N : ℝ) / ((N : ℝ) + 1)) *
        ((resQuad N / (Real.log (N : ℝ)) ^ 2) / (resDenom N / Real.log (N : ℝ)) ^ 2) -
        resLinear N / resDenom N)
      atTop (nhds (1 * ((1 / 4 : ℝ) / (1 / 2 : ℝ) ^ 2) - 0)) :=
    (tendsto_nat_div_add_one.mul hratio).sub hlin_div
  have hval : (1 : ℝ) * ((1 / 4 : ℝ) / (1 / 2 : ℝ) ^ 2) - 0 = 1 := by norm_num
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [chiWZeroResidueExpr_eq_sub (by omega)]
  have hlog : Real.log (N : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
  have hA : resDenom N ≠ 0 := (resDenom_pos (by omega)).ne'
  field_simp

/-! ### Verified interval bounds and sign change between `N = 176` and `N = 177` -/

private lemma geom_sum_even (t : ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, t ^ (2 * j)) * (1 - t ^ 2) = 1 - t ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpow : t ^ (2 * (k + 1)) = t ^ (2 * k) * t ^ 2 := by ring
    rw [hpow]
    ring

private lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤
        Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤
        2 * ∑ j ∈ Finset.range k, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
          2 * u ^ (2 * k + 1) / ((2 * (k : ℝ) + 1) * (1 - u ^ 2)) := by
  let L : ℝ → ℝ := fun t ↦ Real.log (1 + t) - Real.log (1 - t)
  let P : ℝ → ℝ := fun t ↦ 2 * ∑ j ∈ Finset.range k, t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hL_eq : L u = Real.log ((1 + u) / (1 - u)) := by
    simp only [L]
    rw [Real.log_div (by linarith) (by linarith)]
  have hL_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt L (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have h2 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log h2
    have hsub : HasDerivAt L (1 / (1 + t) - -1 / (1 - t)) t := hd1.fun_sub hd2
    have hval : 1 / (1 + t) - -1 / (1 - t) = 2 / (1 - t ^ 2) := by
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp
      ring
    rwa [hval] at hsub
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (2 * ∑ j ∈ Finset.range k, t ^ (2 * j)) t := by
    intro t
    have hsum : HasDerivAt
        (fun x : ℝ ↦ ∑ j ∈ Finset.range k, x ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (∑ j ∈ Finset.range k, t ^ (2 * j)) t :=
      HasDerivAt.fun_sum (u := Finset.range k)
        (A := fun j x ↦ x ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (A' := fun j ↦ t ^ (2 * j)) (x := t) (fun j _ ↦ by
          have hd := (hasDerivAt_pow (2 * j + 1) t).div_const (2 * (j : ℝ) + 1)
          have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
          have hval : ((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j + 1 - 1) / (2 * (j : ℝ) + 1) =
              t ^ (2 * j) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
              Nat.add_sub_cancel]
            field_simp
          rwa [hval] at hd)
    exact hsum.const_mul 2
  have hdiff_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x ↦ L x - P x) (2 * t ^ (2 * k) / (1 - t ^ 2)) t := by
    intro t ht
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hsub := (hL_deriv t ht).fun_sub (hP_deriv t)
    have hval : 2 / (1 - t ^ 2) - 2 * ∑ j ∈ Finset.range k, t ^ (2 * j) =
        2 * t ^ (2 * k) / (1 - t ^ 2) := by
      have hgs := geom_sum_even t k
      field_simp
      nlinarith [hgs]
    rwa [hval] at hsub
  have hL0 : L 0 = 0 := by simp [L]
  have hP0 : P 0 = 0 := by
    simp only [P, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [zero_pow (Nat.succ_ne_zero _)]
  rw [← hL_eq]
  constructor
  · have hmono : MonotoneOn (fun x ↦ L x - P x) (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht ↦ (hdiff_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hdiff_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hdiff_deriv t ht').deriv]
        exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht'.1 _))
          (by nlinarith [ht'.1, ht'.2])
    have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp only at hle
    linarith [hL0, hP0]
  · let U : ℝ → ℝ := fun t ↦
      2 * t ^ (2 * k + 1) / ((2 * (k : ℝ) + 1) * (1 - u ^ 2)) - (L t - P t)
    have hU_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt U (2 * t ^ (2 * k) / (1 - u ^ 2) - 2 * t ^ (2 * k) / (1 - t ^ 2)) t := by
      intro t ht
      have hne1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : 1 - u ^ 2 ≠ 0 := by nlinarith
      have hrem : HasDerivAt
          (fun x : ℝ ↦ 2 * x ^ (2 * k + 1) / ((2 * (k : ℝ) + 1) * (1 - u ^ 2)))
          (2 * t ^ (2 * k) / (1 - u ^ 2)) t := by
        have h := ((hasDerivAt_pow (2 * k + 1) t).const_mul 2).div_const
          ((2 * (k : ℝ) + 1) * (1 - u ^ 2))
        have hval : 2 * (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k + 1 - 1)) /
            ((2 * (k : ℝ) + 1) * (1 - u ^ 2)) = 2 * t ^ (2 * k) / (1 - u ^ 2) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
            Nat.add_sub_cancel]
          field_simp
        rwa [hval] at h
      exact hrem.fun_sub (hdiff_deriv t ht)
    have hmono : MonotoneOn U (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht ↦ (hU_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hU_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hU_deriv t ht').deriv]
        have hu2 : 0 < 1 - u ^ 2 := by nlinarith
        have ht2 : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
        have hle := div_le_div_of_nonneg_left
          (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (pow_nonneg ht'.1 (2 * k))) hu2 ht2
        linarith
    have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hU0 : U 0 = 0 := by
      simp [U, hL0, hP0, zero_pow (Nat.succ_ne_zero _)]
    dsimp only [U] at hle
    linarith [hU0]

private def ratioSeriesLo (S num den : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    ratioSeriesLo S num den k +
      (2 * S * num ^ (2 * k + 1)) / ((2 * k + 1) * den ^ (2 * k + 1))

private def ratioSeriesHi (S num den : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    ratioSeriesHi S num den k +
      ((2 * S * num ^ (2 * k + 1)) / ((2 * k + 1) * den ^ (2 * k + 1)) + 1)

private def logRatioLo (S num den k : ℕ) : ℕ :=
  ratioSeriesLo S num den k

private def logRatioHi (S num den k : ℕ) : ℕ :=
  ratioSeriesHi S num den k +
    ((2 * S * num ^ (2 * k + 1)) /
      ((2 * k + 1) * (den * den - num * num) * den ^ (2 * k - 1)) + 1)

private lemma logRatio_bounds {S num den k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) (hlt : num < den) :
    (logRatioLo S num den k : ℝ) / (S : ℝ) ≤
        Real.log (((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ))) ∧
      Real.log (((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ))) ≤
        (logRatioHi S num den k : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
  set u : ℝ := (num : ℝ) / (den : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by
    rw [div_lt_one hden_pos]
    exact_mod_cast hlt
  have hratio : (1 + u) / (1 - u) = ((den : ℝ) + (num : ℝ)) / ((den : ℝ) - (num : ℝ)) := by
    simp only [u]
    have hsub : (den : ℝ) - (num : ℝ) ≠ 0 := by
      have : (num : ℝ) < (den : ℝ) := by exact_mod_cast hlt
      linarith
    field_simp
  have hb := log_one_add_div_one_sub_bounds hu0 hu1 k
  rw [hratio] at hb
  have hlo : ∀ m : ℕ, (ratioSeriesLo S num den m : ℝ) / (S : ℝ) ≤
      2 * ∑ j ∈ Finset.range m, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp [ratioSeriesLo]
    | succ m ih =>
      rw [ratioSeriesLo, Finset.sum_range_succ, mul_add]
      push_cast
      rw [add_div]
      set q := (2 * m + 1) * den ^ (2 * m + 1)
      have hqpos : (0 : ℝ) < (q : ℝ) := by
        have hq : 0 < q := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
        exact_mod_cast hq
      have hnat : ((2 * S * num ^ (2 * m + 1)) / q) * q ≤ 2 * S * num ^ (2 * m + 1) :=
        Nat.div_mul_le_self _ _
      have h1 : (((2 * S * num ^ (2 * m + 1)) / q : ℕ) : ℝ) ≤
          2 * (S : ℝ) * (num : ℝ) ^ (2 * m + 1) / (q : ℝ) := by
        rw [le_div_iff₀ hqpos]
        exact_mod_cast hnat
      have h2 := div_le_div_of_nonneg_right h1 hSpos.le
      have hterm : 2 * (S : ℝ) * (num : ℝ) ^ (2 * m + 1) / (q : ℝ) / (S : ℝ) =
          2 * (u ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) := by
        simp only [u, q, div_pow]
        push_cast
        have hm0 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      linarith
  have hhi : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, u ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤
      (ratioSeriesHi S num den m : ℝ) / (S : ℝ) := by
    intro m
    induction m with
    | zero => simp [ratioSeriesHi]
    | succ m ih =>
      rw [ratioSeriesHi, Finset.sum_range_succ, mul_add]
      push_cast
      rw [add_div]
      set q := (2 * m + 1) * den ^ (2 * m + 1)
      have hq : 0 < q := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hnat : 2 * S * num ^ (2 * m + 1) < ((2 * S * num ^ (2 * m + 1)) / q + 1) * q := by
        have hmod := Nat.div_add_mod (2 * S * num ^ (2 * m + 1)) q
        have hlt' := Nat.mod_lt (2 * S * num ^ (2 * m + 1)) hq
        nlinarith
      have h1 : 2 * (S : ℝ) * (num : ℝ) ^ (2 * m + 1) / (q : ℝ) ≤
          (((2 * S * num ^ (2 * m + 1)) / q : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hqpos]
        have hreal : (2 * (S : ℝ) * (num : ℝ) ^ (2 * m + 1)) <
            ((((2 * S * num ^ (2 * m + 1)) / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
          exact_mod_cast hnat
        exact hreal.le
      have h2 := div_le_div_of_nonneg_right h1 hSpos.le
      have hterm : 2 * (S : ℝ) * (num : ℝ) ^ (2 * m + 1) / (q : ℝ) / (S : ℝ) =
          2 * (u ^ (2 * m + 1) / (2 * (m : ℝ) + 1)) := by
        simp only [u, q, div_pow]
        push_cast
        have hm0 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      linarith
  constructor
  · exact le_trans (hlo k) hb.1
  · set q := (2 * k + 1) * (den * den - num * num) * den ^ (2 * k - 1)
    have hsq_lt : num * num < den * den := Nat.mul_lt_mul'' hlt hlt
    have hq : 0 < q :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hsq_lt)) (Nat.pow_pos (by omega))
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hnat : 2 * S * num ^ (2 * k + 1) < ((2 * S * num ^ (2 * k + 1)) / q + 1) * q := by
      have hmod := Nat.div_add_mod (2 * S * num ^ (2 * k + 1)) q
      have hlt' := Nat.mod_lt (2 * S * num ^ (2 * k + 1)) hq
      nlinarith
    have h1 : 2 * (S : ℝ) * (num : ℝ) ^ (2 * k + 1) / (q : ℝ) ≤
        ((((2 * S * num ^ (2 * k + 1)) / q + 1 : ℕ) : ℝ)) := by
      rw [div_le_iff₀ hqpos]
      have hreal : (2 * (S : ℝ) * (num : ℝ) ^ (2 * k + 1)) <
          (((2 * S * num ^ (2 * k + 1)) / q + 1 : ℕ) : ℝ) * (q : ℝ) := by
        exact_mod_cast hnat
      exact hreal.le
    have h2 := div_le_div_of_nonneg_right h1 hSpos.le
    have hrem : 2 * u ^ (2 * k + 1) / ((2 * (k : ℝ) + 1) * (1 - u ^ 2)) =
        2 * (S : ℝ) * (num : ℝ) ^ (2 * k + 1) / (q : ℝ) / (S : ℝ) := by
      have hqR : (q : ℝ) =
          (2 * (k : ℝ) + 1) * ((den : ℝ) ^ 2 - (num : ℝ) ^ 2) * (den : ℝ) ^ (2 * k - 1) := by
        simp only [q]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsq_lt.le]
        push_cast
        ring
      have hpow : (den : ℝ) ^ (2 * k + 1) = (den : ℝ) ^ (2 * k - 1) * (den : ℝ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have h1u : 1 - u ^ 2 = ((den : ℝ) ^ 2 - (num : ℝ) ^ 2) / (den : ℝ) ^ 2 := by
        simp only [u, div_pow]
        field_simp
      have hdiff0 : (den : ℝ) ^ 2 - (num : ℝ) ^ 2 ≠ 0 := by
        have : (num : ℝ) ^ 2 < (den : ℝ) ^ 2 := by
          have : (num : ℝ) < (den : ℝ) := by exact_mod_cast hlt
          nlinarith
        linarith
      have hk0 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      rw [hqR, h1u]
      simp only [u, div_pow, hpow]
      field_simp
    unfold logRatioHi
    have hcast : ((ratioSeriesHi S num den k +
        ((2 * S * num ^ (2 * k + 1)) / q + 1) : ℕ) : ℝ) / (S : ℝ) =
        (ratioSeriesHi S num den k : ℝ) / (S : ℝ) +
          ((((2 * S * num ^ (2 * k + 1)) / q + 1 : ℕ) : ℝ)) / (S : ℝ) := by
      rw [Nat.cast_add, add_div]
    rw [hcast]
    linarith [hb.2, hhi k, h2, hrem]

private def log2Small (n : ℕ) : ℕ :=
  if n < 2 then 0 else if n < 4 then 1 else if n < 8 then 2 else if n < 16 then 3
  else if n < 32 then 4 else if n < 64 then 5 else if n < 128 then 6 else 7

private lemma log2Small_spec {n : ℕ} (hn1 : 1 ≤ n) (hn256 : n < 256) :
    2 ^ log2Small n ≤ n ∧ n < 2 * 2 ^ log2Small n := by
  unfold log2Small; split_ifs <;> omega

private def logNatLo (S k l2Lo n : ℕ) : ℕ :=
  let a := log2Small n
  let p := 2 ^ a
  a * l2Lo + logRatioLo S (n - p) (n + p) k

private def logNatHi (S k l2Hi n : ℕ) : ℕ :=
  let a := log2Small n
  let p := 2 ^ a
  a * l2Hi + logRatioHi S (n - p) (n + p) k

private lemma logNat_bounds {S k n : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hn256 : n < 256) :
    (logNatLo S k (logRatioLo S 1 3 k) n : ℝ) / (S : ℝ) ≤ Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ (logNatHi S k (logRatioHi S 1 3 k) n : ℝ) / (S : ℝ) := by
  set a := log2Small n
  set p := 2 ^ a
  have hspec := log2Small_spec hn1 hn256
  have hp_le : p ≤ n := hspec.1
  have hp_pos : 0 < p := Nat.pow_pos (by decide)
  have hlt : n - p < n + p := by omega
  have hl2 := logRatio_bounds (S := S) (num := 1) (den := 3) (k := k) hS hk (by decide)
  have h2eq : (((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 2 := by
    norm_num
  rw [h2eq] at hl2
  have hr := logRatio_bounds (S := S) (num := n - p) (den := n + p) (k := k) hS hk hlt
  have hreq : (((n + p : ℕ) : ℝ) + ((n - p : ℕ) : ℝ)) /
      (((n + p : ℕ) : ℝ) - ((n - p : ℕ) : ℝ)) = (n : ℝ) / (p : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hp_le]
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    rw [show ((n : ℝ) + (p : ℝ)) + ((n : ℝ) - (p : ℝ)) = 2 * (n : ℝ) by ring,
      show ((n : ℝ) + (p : ℝ)) - ((n : ℝ) - (p : ℝ)) = 2 * (p : ℝ) by ring]
    field_simp
  rw [hreq] at hr
  have hdecomp : Real.log (n : ℝ) = (a : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (p : ℝ)) := by
    rw [Real.log_div (by positivity) (by exact_mod_cast hp_pos.ne')]
    have hpR : Real.log (p : ℝ) = (a : ℝ) * Real.log 2 := by
      simp only [p, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith
  constructor
  · unfold logNatLo
    change ((a * logRatioLo S 1 3 k + logRatioLo S (n - p) (n + p) k : ℕ) : ℝ) / (S : ℝ) ≤ _
    push_cast
    rw [add_div, mul_div_assoc, hdecomp]
    have ha := mul_le_mul_of_nonneg_left hl2.1 (Nat.cast_nonneg (α := ℝ) a)
    linarith [hr.1]
  · unfold logNatHi
    change _ ≤ ((a * logRatioHi S 1 3 k + logRatioHi S (n - p) (n + p) k : ℕ) : ℝ) / (S : ℝ)
    push_cast
    rw [add_div, mul_div_assoc, hdecomp]
    have ha := mul_le_mul_of_nonneg_left hl2.2 (Nat.cast_nonneg (α := ℝ) a)
    linarith [hr.2]

private def sumTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => if len = 0 then 0 else f a
  | d + 1, a, len =>
    if len ≤ 1 then (if len = 0 then 0 else f a)
    else
      let h := len / 2
      sumTree f d a h + sumTree f d (a + h) (len - h)

private lemma sumTree_eq_sum_Ico (f : ℕ → ℕ) :
    ∀ d a len : ℕ, len ≤ 2 ^ d → sumTree f d a len = ∑ k ∈ Finset.Ico a (a + len), f k := by
  intro d
  induction d with
  | zero =>
    intro a len hlen
    simp only [pow_zero] at hlen
    interval_cases len <;> simp [sumTree]
  | succ d ih =>
    intro a len hlen
    unfold sumTree
    split_ifs with h1 h0
    · subst h0; simp
    · have hlen1 : len = 1 := by omega
      subst hlen1; simp
    · dsimp only
      set h := len / 2
      have hh : h ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      have hrem : len - h ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      rw [ih a h hh, ih (a + h) (len - h) hrem]
      have hadd : a + h + (len - h) = a + len := by omega
      rw [hadd, Finset.sum_Ico_consecutive f (by omega) (by omega)]

private lemma sumTree_eq_sum_Icc (f : ℕ → ℕ) {d N : ℕ} (hN : N ≤ 2 ^ d) :
    sumTree f d 1 N = ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [sumTree_eq_sum_Ico f d 1 N hN]
  have hset : Finset.Ico 1 (1 + N) = Finset.Icc 1 N := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hset]

private lemma sumLog_tree_bounds {S k N : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) (hN : N < 256) :
    ((sumTree (fun n ↦ logNatLo S k (logRatioLo S 1 3 k) n) 8 1 N : ℕ) : ℝ) / (S : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤
        ((sumTree (fun n ↦ logNatHi S k (logRatioHi S 1 3 k) n) 8 1 N : ℕ) : ℝ) / (S : ℝ) := by
  have hN256 : N ≤ 2 ^ 8 := by omega
  constructor
  · rw [sumTree_eq_sum_Icc _ hN256, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun n hn ↦
      (logNat_bounds hS hk (Finset.mem_Icc.mp hn).1 (by have := (Finset.mem_Icc.mp hn).2; omega)).1
  · rw [sumTree_eq_sum_Icc _ hN256, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun n hn ↦
      (logNat_bounds hS hk (Finset.mem_Icc.mp hn).1 (by have := (Finset.mem_Icc.mp hn).2; omega)).2

private lemma sumLogSq_tree_bounds {S k N : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) (hN : N < 256) :
    ((sumTree (fun n ↦ (logNatLo S k (logRatioLo S 1 3 k) n) ^ 2) 8 1 N : ℕ) : ℝ) /
        (S : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ 2 ∧
      ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ 2 ≤
        ((sumTree (fun n ↦ (logNatHi S k (logRatioHi S 1 3 k) n) ^ 2) 8 1 N : ℕ) : ℝ) /
          (S : ℝ) ^ 2 := by
  have hN256 : N ≤ 2 ^ 8 := by omega
  constructor
  · rw [sumTree_eq_sum_Icc _ hN256, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn' := Finset.mem_Icc.mp hn
    have hb := (logNat_bounds hS hk hn'.1 (by omega)).1
    have hnn : 0 ≤ (logNatLo S k (logRatioLo S 1 3 k) n : ℝ) / (S : ℝ) := by positivity
    have hsq : ((logNatLo S k (logRatioLo S 1 3 k) n : ℝ) / (S : ℝ)) ^ 2 ≤
        (Real.log (n : ℝ)) ^ 2 := by nlinarith
    rw [div_pow] at hsq
    simpa [Nat.cast_pow] using hsq
  · rw [sumTree_eq_sum_Icc _ hN256, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn' := Finset.mem_Icc.mp hn
    have hb := (logNat_bounds hS hk hn'.1 (by omega)).2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn'.1)
    have hsq : (Real.log (n : ℝ)) ^ 2 ≤
        ((logNatHi S k (logRatioHi S 1 3 k) n : ℝ) / (S : ℝ)) ^ 2 := by nlinarith
    rw [div_pow] at hsq
    simpa [Nat.cast_pow] using hsq

private lemma harmonic_tree_bounds {S N : ℕ} (hS : 1 ≤ S) (hN : N ≤ 2 ^ 8) :
    ((sumTree (fun n ↦ S / n) 8 1 N : ℕ) : ℝ) / (S : ℝ) ≤ (harmonic N : ℝ) ∧
      (harmonic N : ℝ) ≤ ((sumTree (fun n ↦ S / n + 1) 8 1 N : ℕ) : ℝ) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  constructor
  · rw [harmonic_eq_sum_Icc, sumTree_eq_sum_Icc _ hN, Nat.cast_sum, Finset.sum_div]
    push_cast
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hreal : ((S / n : ℕ) : ℝ) * (n : ℝ) ≤ (S : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self S n
    rw [div_le_iff₀ hSpos, inv_mul_eq_div, le_div_iff₀ hn_pos]
    exact hreal
  · rw [harmonic_eq_sum_Icc, sumTree_eq_sum_Icc _ hN, Nat.cast_sum, Finset.sum_div]
    push_cast
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnat : S < (S / n + 1) * n := by
      have hmod := Nat.div_add_mod S n
      have hlt' := Nat.mod_lt S (by omega : 0 < n)
      nlinarith
    have hreal : (S : ℝ) < (((S / n : ℕ) : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hnat
    rw [le_div_iff₀ hSpos, inv_mul_eq_div, div_le_iff₀ hn_pos]
    exact hreal.le

private lemma chiWZeroResidueExpr_neg_of_bounds
    {S N sumLogLo sumLogHi sumLogSqHi hLo lN1Lo lN1Hi : ℕ}
    (hS : 1 ≤ S) (hN1 : 1 ≤ N)
    (hsumLogLo : (sumLogLo : ℝ) / (S : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ))
    (hsumLogHi : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤ (sumLogHi : ℝ) / (S : ℝ))
    (hsumLogSqHi : ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ 2 ≤ (sumLogSqHi : ℝ) / (S : ℝ) ^ 2)
    (hhLo : (hLo : ℝ) / (S : ℝ) ≤ (harmonic N : ℝ))
    (hlN1Lo : (lN1Lo : ℝ) / (S : ℝ) ≤ Real.log ((N : ℝ) + 1))
    (hlN1Hi : Real.log ((N : ℝ) + 1) ≤ (lN1Hi : ℝ) / (S : ℝ))
    (hA : N * lN1Hi ≤ N * S + sumLogLo)
    (hP : N * lN1Hi ≤ (N + 1) * hLo + N * S)
    (hmain : N * (2 * S * sumLogHi + sumLogSqHi) <
      2 * ((N + 1) * hLo + N * S - N * lN1Hi) * (N * S + sumLogLo - N * lN1Hi) +
        N * (N * lN1Lo ^ 2)) :
    chiWZeroResidueExpr N < 0 := by
  rw [chiWZeroResidueExpr_eq_num_div hN1]
  have hden : 0 < ((N : ℝ) + 1) * (resDenom N) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (resDenom_pos hN1))
  rw [div_neg_iff]
  right
  refine ⟨?_, hden⟩
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hA_lo : ((N * S + sumLogLo - N * lN1Hi : ℕ) : ℝ) ≤ (S : ℝ) * resDenom N := by
    rw [Nat.cast_sub hA]
    unfold resDenom
    rw [auxA_eq_mul_log_sub_sum_log]
    have h1 : (sumLogLo : ℝ) ≤ (S : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
      have := (div_le_iff₀ hSpos).mp hsumLogLo; linarith
    have h2 : (S : ℝ) * Real.log ((N : ℝ) + 1) ≤ (lN1Hi : ℝ) := by
      have := (le_div_iff₀ hSpos).mp hlN1Hi; linarith
    push_cast
    nlinarith
  have hP_lo : (((N + 1) * hLo + N * S - N * lN1Hi : ℕ) : ℝ) ≤
      (S : ℝ) * (((N : ℝ) + 1) * resLinear N) := by
    rw [Nat.cast_sub hP]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hlin : ((N : ℝ) + 1) * resLinear N =
        ((N : ℝ) + 1) * (harmonic N : ℝ) + (N : ℝ) - (N : ℝ) * Real.log ((N : ℝ) + 1) := by
      unfold resLinear; field_simp; ring
    rw [hlin]
    have h1 : (hLo : ℝ) ≤ (S : ℝ) * (harmonic N : ℝ) := by
      have := (div_le_iff₀ hSpos).mp hhLo; linarith
    have h2 : (S : ℝ) * Real.log ((N : ℝ) + 1) ≤ (lN1Hi : ℝ) := by
      have := (le_div_iff₀ hSpos).mp hlN1Hi; linarith
    push_cast
    nlinarith
  have hQ_hi : 2 * (S : ℝ) ^ 2 * resQuad N ≤
      2 * (S : ℝ) * (sumLogHi : ℝ) + (sumLogSqHi : ℝ) - (N : ℝ) * (lN1Lo : ℝ) ^ 2 := by
    unfold resQuad
    rw [auxC_eq_half_mul_log_sq_sub_sum_log_sq]
    have h1 : (S : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤ (sumLogHi : ℝ) := by
      have := (le_div_iff₀ hSpos).mp hsumLogHi; linarith
    have h2 : (S : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ 2 ≤ (sumLogSqHi : ℝ) := by
      have := (le_div_iff₀ (sq_pos_of_pos hSpos)).mp hsumLogSqHi; linarith
    have h3 : (lN1Lo : ℝ) ≤ (S : ℝ) * Real.log ((N : ℝ) + 1) := by
      have := (div_le_iff₀ hSpos).mp hlN1Lo; linarith
    have h3sq : (lN1Lo : ℝ) ^ 2 ≤ ((S : ℝ) * Real.log ((N : ℝ) + 1)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) lN1Lo]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hprod : (((N + 1) * hLo + N * S - N * lN1Hi : ℕ) : ℝ) *
      ((N * S + sumLogLo - N * lN1Hi : ℕ) : ℝ) ≤
      ((S : ℝ) * (((N : ℝ) + 1) * resLinear N)) * ((S : ℝ) * resDenom N) :=
    mul_le_mul hP_lo hA_lo (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hP_lo)
  have hmainR : (N : ℝ) * (2 * (S : ℝ) * (sumLogHi : ℝ) + (sumLogSqHi : ℝ)) <
      2 * (((N + 1) * hLo + N * S - N * lN1Hi : ℕ) : ℝ) *
        ((N * S + sumLogLo - N * lN1Hi : ℕ) : ℝ) + (N : ℝ) * ((N : ℝ) * (lN1Lo : ℝ) ^ 2) := by
    exact_mod_cast hmain
  have hmul : 2 * (S : ℝ) ^ 2 * ((N : ℝ) * resQuad N -
      ((N : ℝ) + 1) * resLinear N * resDenom N) < 0 := by
    have h1 : (N : ℝ) * (2 * (S : ℝ) ^ 2 * resQuad N) ≤
        (N : ℝ) * (2 * (S : ℝ) * (sumLogHi : ℝ) + (sumLogSqHi : ℝ) -
          (N : ℝ) * (lN1Lo : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hQ_hi (Nat.cast_nonneg N)
    nlinarith
  nlinarith [sq_pos_of_pos hSpos]

private lemma chiWZeroResidueExpr_pos_of_bounds
    {S N sumLogLo sumLogHi sumLogSqLo hHi lN1Lo lN1Hi : ℕ}
    (hS : 1 ≤ S) (hN1 : 1 ≤ N)
    (hsumLogLo : (sumLogLo : ℝ) / (S : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ))
    (hsumLogHi : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤ (sumLogHi : ℝ) / (S : ℝ))
    (hsumLogSqLo : (sumLogSqLo : ℝ) / (S : ℝ) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ 2)
    (hhHi : (harmonic N : ℝ) ≤ (hHi : ℝ) / (S : ℝ))
    (hlN1Lo : (lN1Lo : ℝ) / (S : ℝ) ≤ Real.log ((N : ℝ) + 1))
    (hlN1Hi : Real.log ((N : ℝ) + 1) ≤ (lN1Hi : ℝ) / (S : ℝ))
    (hA : N * lN1Lo ≤ N * S + sumLogHi)
    (hP : N * lN1Lo ≤ (N + 1) * hHi + N * S)
    (hmain : 2 * ((N + 1) * hHi + N * S - N * lN1Lo) * (N * S + sumLogHi - N * lN1Lo) +
        N * (N * lN1Hi ^ 2) <
      N * (2 * S * sumLogLo + sumLogSqLo)) :
    0 < chiWZeroResidueExpr N := by
  rw [chiWZeroResidueExpr_eq_num_div hN1]
  have hden : 0 < ((N : ℝ) + 1) * (resDenom N) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_pos (resDenom_pos hN1))
  rw [div_pos_iff]
  left
  refine ⟨?_, hden⟩
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hA_hi : (S : ℝ) * resDenom N ≤ ((N * S + sumLogHi - N * lN1Lo : ℕ) : ℝ) := by
    rw [Nat.cast_sub hA]
    unfold resDenom
    rw [auxA_eq_mul_log_sub_sum_log]
    have h1 : (S : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤ (sumLogHi : ℝ) := by
      have := (le_div_iff₀ hSpos).mp hsumLogHi; linarith
    have h2 : (lN1Lo : ℝ) ≤ (S : ℝ) * Real.log ((N : ℝ) + 1) := by
      have := (div_le_iff₀ hSpos).mp hlN1Lo; linarith
    push_cast
    nlinarith
  have hP_hi : (S : ℝ) * (((N : ℝ) + 1) * resLinear N) ≤
      (((N + 1) * hHi + N * S - N * lN1Lo : ℕ) : ℝ) := by
    rw [Nat.cast_sub hP]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hlin : ((N : ℝ) + 1) * resLinear N =
        ((N : ℝ) + 1) * (harmonic N : ℝ) + (N : ℝ) - (N : ℝ) * Real.log ((N : ℝ) + 1) := by
      unfold resLinear; field_simp; ring
    rw [hlin]
    have h1 : (S : ℝ) * (harmonic N : ℝ) ≤ (hHi : ℝ) := by
      have := (le_div_iff₀ hSpos).mp hhHi; linarith
    have h2 : (lN1Lo : ℝ) ≤ (S : ℝ) * Real.log ((N : ℝ) + 1) := by
      have := (div_le_iff₀ hSpos).mp hlN1Lo; linarith
    push_cast
    nlinarith
  have hQ_lo : 2 * (S : ℝ) * (sumLogLo : ℝ) + (sumLogSqLo : ℝ) - (N : ℝ) * (lN1Hi : ℝ) ^ 2 ≤
      2 * (S : ℝ) ^ 2 * resQuad N := by
    unfold resQuad
    rw [auxC_eq_half_mul_log_sq_sub_sum_log_sq]
    have h1 : (sumLogLo : ℝ) ≤ (S : ℝ) * ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
      have := (div_le_iff₀ hSpos).mp hsumLogLo; linarith
    have h2 : (sumLogSqLo : ℝ) ≤ (S : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 N, (Real.log (n : ℝ)) ^ 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos hSpos)).mp hsumLogSqLo; linarith
    have h3 : (S : ℝ) * Real.log ((N : ℝ) + 1) ≤ (lN1Hi : ℝ) := by
      have := (le_div_iff₀ hSpos).mp hlN1Hi; linarith
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have h3sq : ((S : ℝ) * Real.log ((N : ℝ) + 1)) ^ 2 ≤ (lN1Hi : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hSpos.le hlog_nn]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hApos : 0 < (S : ℝ) * resDenom N := mul_pos hSpos (resDenom_pos hN1)
  have hprod : ((S : ℝ) * (((N : ℝ) + 1) * resLinear N)) * ((S : ℝ) * resDenom N) ≤
      (((N + 1) * hHi + N * S - N * lN1Lo : ℕ) : ℝ) *
        ((N * S + sumLogHi - N * lN1Lo : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hP_hi hApos.le
    have h2 := mul_le_mul_of_nonneg_left hA_hi
      (Nat.cast_nonneg (α := ℝ) ((N + 1) * hHi + N * S - N * lN1Lo))
    exact le_trans h1 h2
  have hmainR : 2 * (((N + 1) * hHi + N * S - N * lN1Lo : ℕ) : ℝ) *
      ((N * S + sumLogHi - N * lN1Lo : ℕ) : ℝ) + (N : ℝ) * ((N : ℝ) * (lN1Hi : ℝ) ^ 2) <
      (N : ℝ) * (2 * (S : ℝ) * (sumLogLo : ℝ) + (sumLogSqLo : ℝ)) := by
    exact_mod_cast hmain
  have hmul : 0 < 2 * (S : ℝ) ^ 2 * ((N : ℝ) * resQuad N -
      ((N : ℝ) + 1) * resLinear N * resDenom N) := by
    have h1 : (N : ℝ) * (2 * (S : ℝ) * (sumLogLo : ℝ) + (sumLogSqLo : ℝ) -
        (N : ℝ) * (lN1Hi : ℝ) ^ 2) ≤ (N : ℝ) * (2 * (S : ℝ) ^ 2 * resQuad N) :=
      mul_le_mul_of_nonneg_left hQ_lo (Nat.cast_nonneg N)
    nlinarith
  nlinarith [sq_pos_of_pos hSpos]

private lemma chiWZeroResidueExpr_neg_of_tree {S k N : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k)
    (hN1 : 1 ≤ N) (hN255 : N < 255) :
    let l2Lo := logRatioLo S 1 3 k
    let l2Hi := logRatioHi S 1 3 k
    let sumLogLo := sumTree (fun n ↦ logNatLo S k l2Lo n) 8 1 N
    let sumLogHi := sumTree (fun n ↦ logNatHi S k l2Hi n) 8 1 N
    let sumLogSqHi := sumTree (fun n ↦ (logNatHi S k l2Hi n) ^ 2) 8 1 N
    let hLo := sumTree (fun n ↦ S / n) 8 1 N
    let lN1Lo := logNatLo S k l2Lo (N + 1)
    let lN1Hi := logNatHi S k l2Hi (N + 1)
    N * lN1Hi ≤ N * S + sumLogLo →
    N * lN1Hi ≤ (N + 1) * hLo + N * S →
    N * (2 * S * sumLogHi + sumLogSqHi) <
      2 * ((N + 1) * hLo + N * S - N * lN1Hi) * (N * S + sumLogLo - N * lN1Hi) +
        N * (N * lN1Lo ^ 2) →
    chiWZeroResidueExpr N < 0 := by
  intro l2Lo l2Hi sumLogLo sumLogHi sumLogSqHi hLo lN1Lo lN1Hi hA hP hmain
  have hSL := sumLog_tree_bounds hS hk (by omega : N < 256)
  have hSQ := sumLogSq_tree_bounds hS hk (by omega : N < 256)
  have hH := harmonic_tree_bounds hS (by omega : N ≤ 2 ^ 8)
  have hLN1 := logNat_bounds (S := S) (k := k) (n := N + 1) hS hk (by omega) (by omega)
  have hcastN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
  rw [hcastN1] at hLN1
  exact chiWZeroResidueExpr_neg_of_bounds hS hN1 hSL.1 hSL.2 hSQ.2 hH.1 hLN1.1 hLN1.2 hA hP hmain

private lemma chiWZeroResidueExpr_pos_of_tree {S k N : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k)
    (hN1 : 1 ≤ N) (hN255 : N < 255) :
    let l2Lo := logRatioLo S 1 3 k
    let l2Hi := logRatioHi S 1 3 k
    let sumLogLo := sumTree (fun n ↦ logNatLo S k l2Lo n) 8 1 N
    let sumLogHi := sumTree (fun n ↦ logNatHi S k l2Hi n) 8 1 N
    let sumLogSqLo := sumTree (fun n ↦ (logNatLo S k l2Lo n) ^ 2) 8 1 N
    let hHi := sumTree (fun n ↦ S / n + 1) 8 1 N
    let lN1Lo := logNatLo S k l2Lo (N + 1)
    let lN1Hi := logNatHi S k l2Hi (N + 1)
    N * lN1Lo ≤ N * S + sumLogHi →
    N * lN1Lo ≤ (N + 1) * hHi + N * S →
    2 * ((N + 1) * hHi + N * S - N * lN1Lo) * (N * S + sumLogHi - N * lN1Lo) +
        N * (N * lN1Hi ^ 2) <
      N * (2 * S * sumLogLo + sumLogSqLo) →
    0 < chiWZeroResidueExpr N := by
  intro l2Lo l2Hi sumLogLo sumLogHi sumLogSqLo hHi lN1Lo lN1Hi hA hP hmain
  have hSL := sumLog_tree_bounds hS hk (by omega : N < 256)
  have hSQ := sumLogSq_tree_bounds hS hk (by omega : N < 256)
  have hH := harmonic_tree_bounds hS (by omega : N ≤ 2 ^ 8)
  have hLN1 := logNat_bounds (S := S) (k := k) (n := N + 1) hS hk (by omega) (by omega)
  have hcastN1 : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
  rw [hcastN1] at hLN1
  exact chiWZeroResidueExpr_pos_of_bounds hS hN1 hSL.1 hSL.2 hSQ.1 hH.2 hLN1.1 hLN1.2 hA hP hmain

/-- The residue of $\chi(N; s)$ at $s = 0$ is strictly negative at $N = 176$. -/
theorem chiWZeroResidueExpr_176_neg : chiWZeroResidueExpr 176 < 0 :=
  chiWZeroResidueExpr_neg_of_tree (S := 10 ^ 8) (k := 8) (N := 176)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The residue of $\chi(N; s)$ at $s = 0$ is strictly positive at $N = 177$. -/
theorem chiWZeroResidueExpr_177_pos : 0 < chiWZeroResidueExpr 177 :=
  chiWZeroResidueExpr_pos_of_tree (S := 10 ^ 8) (k := 8) (N := 177)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Equation (15) directly for the complex residue:
$\lim_{N \to \infty} \mathrm{Res}_{s=0}(\chi(N; s)) = 1$. -/
theorem tendsto_residue_chiW_zero_one :
    Filter.Tendsto (fun N : ℕ ↦ TauCeti.Contour.residue (chiW N) 0) Filter.atTop (nhds 1) := by
  have hreal : Filter.Tendsto (fun N : ℕ ↦ (chiWZeroResidueExpr N : ℂ)) Filter.atTop (nhds 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp tendsto_chiWZeroResidueExpr_one
    rw [Complex.ofReal_one] at h
    exact h
  refine hreal.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (residue_chiW_zero_eq_expr hN).symm

/-- The complex residue $\mathrm{Res}_{s=0}(\chi(176; s))$ is real and strictly negative. -/
theorem residue_chiW_zero_176_neg :
    (TauCeti.Contour.residue (chiW 176) 0).re < 0 ∧
      (TauCeti.Contour.residue (chiW 176) 0).im = 0 := by
  rw [residue_chiW_zero_eq_expr (by decide : 1 ≤ 176), Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨chiWZeroResidueExpr_176_neg, rfl⟩

/-- The complex residue $\mathrm{Res}_{s=0}(\chi(177; s))$ is real and strictly positive. -/
theorem residue_chiW_zero_177_pos :
    0 < (TauCeti.Contour.residue (chiW 177) 0).re ∧
      (TauCeti.Contour.residue (chiW 177) 0).im = 0 := by
  rw [residue_chiW_zero_eq_expr (by decide : 1 ≤ 177), Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨chiWZeroResidueExpr_177_pos, rfl⟩

end Papers.arxiv_1210_7357
