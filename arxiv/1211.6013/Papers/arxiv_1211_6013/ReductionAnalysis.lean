module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehrdad Mahdavi, Tianbao Yang, Rong Jin,
   "Online Stochastic Optimization with Multiple Objectives", arXiv:1211.6013 (v1),
   https://arxiv.org/abs/1211.6013. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1211_6013.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Problem Reduction Analysis and Limitations

Formalization of Section 3 of Mehrdad Mahdavi, Tianbao Yang, and Rong
Jin, *Online Stochastic Optimization with Multiple Objectives* (`arXiv:1211.6013v1`), under
standard Lean axioms:

1. **Empirical average properties**: nonnegativity, upper bounds, uniform concentration from
   pointwise deviation bounds, convexity preservation, and Lipschitz preservation for
   `empiricalAvg`.
2. **Feasible-set containment under uniform convergence**: inclusion of `feasibleSet fbar gamma ∩ S`
   in `relaxedEmpiricalDomain fhat gamma gammaHat` and nonemptiness preservation when
   `eps i ≤ gammaHat i`.
3. **Per-step and cumulative violation rates**: per-step violation bound
   $O((bT)^{-q})$, cumulative violation bound $O((1 - b) b^{-q} T^{1 - q})$ over
   $(1 - b)T$ exploitation rounds, combined regret-plus-violation rate
   $O(T^{-1/2} + T^{-q})$, and strict dominance $T^{-1/2} < T^{-q}$ for $T > 1$ and $q < 1/2$.
4. **Failure of uniform convergence in infinite-dimensional Hilbert space**: explicit families of
   $1$-Lipschitz convex functionals on $\ell^2(\mathbb{N}, \mathbb{R})$ for which every $N$-sample
   empirical average exhibits a uniform estimation gap of at least $1/(N + 1)$ (and unit
   single-coordinate departure) on the unit ball.

## Main declarations

- `empiricalAvg_zero`, `empiricalAvg_nonneg`, `empiricalAvg_le`, `empiricalAvg_sub_le`,
  `convexOn_empiricalAvg`, `lipschitzWith_empiricalAvg`: basic properties of empirical averages.
- `feasibleSet_subset_relaxedEmpiricalDomain`,
  `feasibleSet_subset_relaxedEmpiricalDomain_of_subset`, `nonempty_relaxedEmpiricalDomain`:
  containment and nonemptiness of the relaxed empirical domain.
- `per_step_violation_le`, `per_step_violation_rate_bound`, `cumulative_violation_rate_bound`,
  `combined_regret_and_violation_rate`, `rpow_neg_gt_rpow_neg_half`: violation and rate analysis.
- `exists_hilbert_non_uniform_convergence`, `exists_hilbert_unit_gap_non_uniform_convergence`:
  counterexamples to uniform convergence in $\ell^2(\mathbb{N}, \mathbb{R})$.

## Source correspondence

- Section 3.2: `empiricalAvg_sub_le`,
  `convexOn_empiricalAvg`, `lipschitzWith_empiricalAvg`,
  `feasibleSet_subset_relaxedEmpiricalDomain`, `nonempty_relaxedEmpiricalDomain`.
- Section 3.2 violation & rate analysis (lines 299–303): `per_step_violation_le`,
  `per_step_violation_rate_bound`, `cumulative_violation_rate_bound`,
  `combined_regret_and_violation_rate`, `rpow_neg_gt_rpow_neg_half`.
- Remark 1 (line 305): `exists_hilbert_non_uniform_convergence`,
  `exists_hilbert_unit_gap_non_uniform_convergence`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1211_6013

open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-! ### Empirical Average API -/

section EmpiricalAverage

/-- The empirical average over zero samples vanishes identically. -/
@[simp] theorem empiricalAvg_zero {H : Type*} (fSeq : ℕ → H → ℝ) (w : H) :
    empiricalAvg 0 fSeq w = 0 := by
  simp [empiricalAvg_def]

/-- If every sample function is nonnegative at `w`, then their empirical average at `w` is
nonnegative. -/
theorem empiricalAvg_nonneg {H : Type*} {N : ℕ} {fSeq : ℕ → H → ℝ} {w : H}
    (h : ∀ k < N, 0 ≤ fSeq k w) :
    0 ≤ empiricalAvg N fSeq w := by
  rw [empiricalAvg_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ h k (Finset.mem_range.mp hk))

/-- If `N > 0` and every sample function is bounded above by `B` at `w`, then their empirical
average at `w` is bounded above by `B`. -/
theorem empiricalAvg_le {H : Type*} {N : ℕ} (hN : 0 < N) {fSeq : ℕ → H → ℝ} {w : H} {B : ℝ}
    (h : ∀ k < N, fSeq k w ≤ B) :
    empiricalAvg N fSeq w ≤ B := by
  rw [empiricalAvg_def]
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum : ∑ k ∈ Finset.range N, fSeq k w ≤ (N : ℝ) * B := by
    calc ∑ k ∈ Finset.range N, fSeq k w ≤ ∑ _k ∈ Finset.range N, B :=
          Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_range.mp hk)
      _ = (N : ℝ) * B := by simp
  calc (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, fSeq k w
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * B) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = B := by field_simp [hN'.ne']

/-- If `N > 0` and every sample function deviates from `fbar w` by at most `eps`, then the
empirical average over `N` samples also deviates from `fbar w` by at most `eps`. -/
theorem empiricalAvg_sub_le {H : Type*} {N : ℕ} (hN : 0 < N) {fSeq : ℕ → H → ℝ}
    {fbar : H → ℝ} {w : H} {eps : ℝ} (h : ∀ k < N, |fSeq k w - fbar w| ≤ eps) :
    |empiricalAvg N fSeq w - fbar w| ≤ eps := by
  rw [empiricalAvg_def]
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff :
      (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, fSeq k w - fbar w =
        (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, (fSeq k w - fbar w) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    have hcancel : (1 / (N : ℝ)) * ((N : ℝ) * fbar w) = fbar w := by
      field_simp [hN'.ne']
    rw [hcancel]
  have habs_sum :
      |∑ k ∈ Finset.range N, (fSeq k w - fbar w)| ≤ (N : ℝ) * eps := by
    calc |∑ k ∈ Finset.range N, (fSeq k w - fbar w)|
        ≤ ∑ k ∈ Finset.range N, |fSeq k w - fbar w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range N, eps :=
          Finset.sum_le_sum fun k hk ↦ h k (Finset.mem_range.mp hk)
      _ = (N : ℝ) * eps := by simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ))]
  calc (1 / (N : ℝ)) * |∑ k ∈ Finset.range N, (fSeq k w - fbar w)|
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * eps) := mul_le_mul_of_nonneg_left habs_sum (by positivity)
    _ = eps := by field_simp [hN'.ne']

private theorem convexOn_sum_range {H : Type*} [AddCommMonoid H] [Module ℝ H] {S : Set H}
    (hS : Convex ℝ S) {fSeq : ℕ → H → ℝ} :
    ∀ N : ℕ, (∀ k < N, ConvexOn ℝ S (fSeq k)) →
      ConvexOn ℝ S (fun w ↦ ∑ k ∈ Finset.range N, fSeq k w)
  | 0, _ => by
      simpa using convexOn_const (0 : ℝ) hS
  | N + 1, hconv => by
      have hprev : ConvexOn ℝ S (fun w ↦ ∑ k ∈ Finset.range N, fSeq k w) :=
        convexOn_sum_range hS N fun k hk ↦ hconv k (Nat.lt_succ_of_lt hk)
      have hlast : ConvexOn ℝ S (fSeq N) := hconv N (Nat.lt_succ_self N)
      have hsum : (fun w ↦ ∑ k ∈ Finset.range (N + 1), fSeq k w) =
          (fun w ↦ ∑ k ∈ Finset.range N, fSeq k w) + fSeq N := by
        ext w
        simp [Finset.sum_range_succ]
      rw [hsum]
      exact hprev.add hlast

/-- The empirical average of convex functions on a convex set `S` is convex on `S`. -/
theorem convexOn_empiricalAvg {H : Type*} [AddCommMonoid H] [Module ℝ H] {S : Set H}
    (hS : Convex ℝ S) (N : ℕ) {fSeq : ℕ → H → ℝ}
    (hconv : ∀ k < N, ConvexOn ℝ S (fSeq k)) :
    ConvexOn ℝ S (empiricalAvg N fSeq) := by
  have hsum : ConvexOn ℝ S (fun w ↦ ∑ k ∈ Finset.range N, fSeq k w) :=
    convexOn_sum_range hS N hconv
  have hsmul : ConvexOn ℝ S ((1 / (N : ℝ)) • fun w ↦ ∑ k ∈ Finset.range N, fSeq k w) :=
    hsum.smul (by positivity)
  have heq : empiricalAvg N fSeq = (1 / (N : ℝ)) • fun w ↦ ∑ k ∈ Finset.range N, fSeq k w := by
    ext w
    simp [empiricalAvg_def, smul_eq_mul]
  rwa [heq]

/-- The empirical average of `L`-Lipschitz functions is `L`-Lipschitz. -/
theorem lipschitzWith_empiricalAvg {H : Type*} [PseudoMetricSpace H] (N : ℕ) {L : NNReal}
    {fSeq : ℕ → H → ℝ} (hlip : ∀ k < N, LipschitzWith L (fSeq k)) :
    LipschitzWith L (empiricalAvg N fSeq) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hzero : empiricalAvg 0 fSeq = fun _ ↦ (0 : ℝ) := by
      ext w
      exact empiricalAvg_zero fSeq w
    rw [hzero]
    exact LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp only [dist_self]; positivity
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [empiricalAvg_def, empiricalAvg_def, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1 / (N : ℝ)), ← Finset.sum_sub_distrib]
    have hsum :
        |∑ k ∈ Finset.range N, (fSeq k x - fSeq k y)| ≤ (N : ℝ) * ((L : ℝ) * dist x y) := by
      calc |∑ k ∈ Finset.range N, (fSeq k x - fSeq k y)|
          ≤ ∑ k ∈ Finset.range N, |fSeq k x - fSeq k y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range N, (L : ℝ) * dist x y := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [← Real.dist_eq]
            exact (hlip k (Finset.mem_range.mp hk)).dist_le_mul x y
        _ = (N : ℝ) * ((L : ℝ) * dist x y) := by simp
    calc (1 / (N : ℝ)) * |∑ k ∈ Finset.range N, (fSeq k x - fSeq k y)|
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * ((L : ℝ) * dist x y)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (L : ℝ) * dist x y := by field_simp [hN'.ne']

end EmpiricalAverage

/-! ### Feasible Set Containment under Uniform Convergence -/

section FeasibleContainment

/-- Under uniform convergence `|fhat i w - fbar i w| ≤ eps i` on `S`, choosing relaxation
constants `gammaHat i ≥ eps i` ensures that every feasible point in `feasibleSet fbar gamma ∩ S`
lies in the relaxed empirical domain `relaxedEmpiricalDomain fhat gamma gammaHat`. -/
theorem feasibleSet_subset_relaxedEmpiricalDomain {H : Type*} {m : ℕ} {S : Set H}
    {fhat fbar : Fin m → H → ℝ} {gamma gammaHat eps : Fin m → ℝ}
    (huc : HasUniformConvergence S fhat fbar eps)
    (hrelax : ∀ i : Fin m, eps i ≤ gammaHat i) :
    feasibleSet fbar gamma ∩ S ⊆ relaxedEmpiricalDomain fhat gamma gammaHat := by
  intro w hw i
  rcases hw with ⟨hw_feas, hw_S⟩
  have h1 : fbar i w ≤ gamma i := hw_feas i
  have h2 : |fhat i w - fbar i w| ≤ eps i := huc i w hw_S
  have h3 : fhat i w - fbar i w ≤ eps i := (le_abs_self _).trans h2
  have h4 : eps i ≤ gammaHat i := hrelax i
  linarith

/-- When the true feasible set is contained in `S` (for instance `S = Set.univ`), uniform
convergence with `eps i ≤ gammaHat i` implies `feasibleSet fbar gamma ⊆ relaxedEmpiricalDomain
fhat gamma gammaHat`. -/
theorem feasibleSet_subset_relaxedEmpiricalDomain_of_subset {H : Type*} {m : ℕ} {S : Set H}
    {fhat fbar : Fin m → H → ℝ} {gamma gammaHat eps : Fin m → ℝ}
    (hsub : feasibleSet fbar gamma ⊆ S)
    (huc : HasUniformConvergence S fhat fbar eps)
    (hrelax : ∀ i : Fin m, eps i ≤ gammaHat i) :
    feasibleSet fbar gamma ⊆ relaxedEmpiricalDomain fhat gamma gammaHat := by
  intro w hw
  exact feasibleSet_subset_relaxedEmpiricalDomain huc hrelax ⟨hw, hsub hw⟩

/-- If `feasibleSet fbar gamma ∩ S` is nonempty, then under uniform convergence with
`eps i ≤ gammaHat i`, the relaxed empirical domain `relaxedEmpiricalDomain fhat gamma gammaHat`
is also nonempty. -/
theorem nonempty_relaxedEmpiricalDomain {H : Type*} {m : ℕ} {S : Set H}
    {fhat fbar : Fin m → H → ℝ} {gamma gammaHat eps : Fin m → ℝ}
    (huc : HasUniformConvergence S fhat fbar eps)
    (hrelax : ∀ i : Fin m, eps i ≤ gammaHat i)
    (hne : (feasibleSet fbar gamma ∩ S).Nonempty) :
    (relaxedEmpiricalDomain fhat gamma gammaHat).Nonempty :=
  hne.mono (feasibleSet_subset_relaxedEmpiricalDomain huc hrelax)

end FeasibleContainment

/-! ### Per-Step and Cumulative Constraint Violation Rates -/

section ViolationRates

/-- Any point `w ∈ S ∩ relaxedEmpiricalDomain fhat gamma gammaHat` satisfies the per-step
expected constraint violation bound `fbar i w - gamma i ≤ gammaHat i + eps i`. -/
theorem per_step_violation_le {H : Type*} {m : ℕ} {S : Set H}
    {fhat fbar : Fin m → H → ℝ} {gamma gammaHat eps : Fin m → ℝ}
    (huc : HasUniformConvergence S fhat fbar eps)
    {w : H} (hwS : w ∈ S) (hw' : w ∈ relaxedEmpiricalDomain fhat gamma gammaHat)
    (i : Fin m) :
    fbar i w - gamma i ≤ gammaHat i + eps i := by
  have h1 : fhat i w ≤ gamma i + gammaHat i := hw' i
  have h2 : |fhat i w - fbar i w| ≤ eps i := huc i w hwS
  have h3 : fbar i w - fhat i w ≤ eps i := by
    rw [abs_sub_comm] at h2
    exact (le_abs_self _).trans h2
  linarith

/-- When both the estimation error `eps i` and relaxation `gammaHat i` scale as
`C * (b * T) ^ (-q)`, every point in `S ∩ relaxedEmpiricalDomain fhat gamma gammaHat` incurs
per-step expected violation at most `2 * C * (b * T) ^ (-q)`. -/
theorem per_step_violation_rate_bound {H : Type*} {m : ℕ} {S : Set H}
    {fhat fbar : Fin m → H → ℝ} {gamma gammaHat eps : Fin m → ℝ}
    (huc : HasUniformConvergence S fhat fbar eps)
    {C b q : ℝ} {T : ℕ}
    (hgamma : ∀ i : Fin m, gammaHat i ≤ C * ((b * (T : ℝ)) ^ (-q)))
    (heps : ∀ i : Fin m, eps i ≤ C * ((b * (T : ℝ)) ^ (-q)))
    {w : H} (hwS : w ∈ S) (hw' : w ∈ relaxedEmpiricalDomain fhat gamma gammaHat)
    (i : Fin m) :
    fbar i w - gamma i ≤ 2 * C * ((b * (T : ℝ)) ^ (-q)) := by
  have hstep := per_step_violation_le huc hwS hw' i
  have hg := hgamma i
  have he := heps i
  linarith

/-- Summing per-step violations over `N_exploit ≤ (1 - b) * T` exploitation rounds yields the
cumulative constraint violation bound `2 * C * (1 - b) * b ^ (-q) * T ^ (1 - q)`. -/
theorem cumulative_violation_rate_bound {H : Type*} {m : ℕ} {S : Set H}
    {fhat fbar : Fin m → H → ℝ} {gamma gammaHat eps : Fin m → ℝ}
    (huc : HasUniformConvergence S fhat fbar eps)
    {C b q : ℝ} {T N_exploit : ℕ}
    (hC : 0 ≤ C) (hb0 : 0 < b) (_hb1 : b < 1) (hT : 0 < (T : ℝ))
    (hN_exploit : (N_exploit : ℝ) ≤ (1 - b) * (T : ℝ))
    (hgamma : ∀ i : Fin m, gammaHat i ≤ C * ((b * (T : ℝ)) ^ (-q)))
    (heps : ∀ i : Fin m, eps i ≤ C * ((b * (T : ℝ)) ^ (-q)))
    {w : ℕ → H}
    (hw : ∀ t < N_exploit, w t ∈ S ∧ w t ∈ relaxedEmpiricalDomain fhat gamma gammaHat)
    (i : Fin m) :
    ∑ t ∈ Finset.range N_exploit, (fbar i (w t) - gamma i) ≤
      2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (1 - q)) := by
  have hbase_nonneg : 0 ≤ (b * (T : ℝ)) ^ (-q) := Real.rpow_nonneg (by positivity) _
  have hrate_nonneg : 0 ≤ 2 * C * ((b * (T : ℝ)) ^ (-q)) := by positivity
  have hsum :
      ∑ t ∈ Finset.range N_exploit, (fbar i (w t) - gamma i) ≤
        (N_exploit : ℝ) * (2 * C * ((b * (T : ℝ)) ^ (-q))) := by
    calc ∑ t ∈ Finset.range N_exploit, (fbar i (w t) - gamma i)
        ≤ ∑ _t ∈ Finset.range N_exploit, (2 * C * ((b * (T : ℝ)) ^ (-q))) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          rcases hw t (Finset.mem_range.mp ht) with ⟨hwS, hw'⟩
          exact per_step_violation_rate_bound huc hgamma heps hwS hw' i
      _ = (N_exploit : ℝ) * (2 * C * ((b * (T : ℝ)) ^ (-q))) := by simp
  have hstep1 :
      (N_exploit : ℝ) * (2 * C * ((b * (T : ℝ)) ^ (-q))) ≤
        ((1 - b) * (T : ℝ)) * (2 * C * ((b * (T : ℝ)) ^ (-q))) :=
    mul_le_mul_of_nonneg_right hN_exploit hrate_nonneg
  have hrpow_mul : (b * (T : ℝ)) ^ (-q) = (b ^ (-q)) * ((T : ℝ) ^ (-q)) :=
    Real.mul_rpow hb0.le hT.le
  have hrpow_T : (T : ℝ) * ((T : ℝ) ^ (-q)) = (T : ℝ) ^ (1 - q) := by
    calc (T : ℝ) * ((T : ℝ) ^ (-q))
        = ((T : ℝ) ^ (1 : ℝ)) * ((T : ℝ) ^ (-q)) := by rw [Real.rpow_one]
      _ = (T : ℝ) ^ (1 + (-q)) := (Real.rpow_add hT 1 (-q)).symm
      _ = (T : ℝ) ^ (1 - q) := by ring_nf
  have hident :
      ((1 - b) * (T : ℝ)) * (2 * C * ((b * (T : ℝ)) ^ (-q))) =
        2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (1 - q)) := by
    rw [hrpow_mul]
    calc ((1 - b) * (T : ℝ)) * (2 * C * ((b ^ (-q)) * ((T : ℝ) ^ (-q))))
        = 2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) * ((T : ℝ) ^ (-q))) := by ring
      _ = 2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (1 - q)) := by rw [hrpow_T]
  exact (hsum.trans hstep1).trans_eq hident

/-- Combining cumulative objective regret `O(sqrt((1 - b) * T))` with cumulative constraint
violation `O((1 - b) * b ^ (-q) * T ^ (1 - q))` and dividing by `T > 0` yields the average rate
`O(T ^ (-1/2) + T ^ (-q))`. -/
theorem combined_regret_and_violation_rate {regret violation C_reg C b q : ℝ} {T : ℕ}
    (hb1 : b < 1) (hT : 0 < (T : ℝ))
    (hreg : regret ≤ C_reg * Real.sqrt ((1 - b) * (T : ℝ)))
    (hviol : violation ≤ 2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (1 - q))) :
    (regret + violation) / (T : ℝ) ≤
      C_reg * Real.sqrt (1 - b) * ((T : ℝ) ^ (-(1 / 2 : ℝ))) +
        2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (-q)) := by
  have h1b : 0 ≤ 1 - b := by linarith
  have hsqrt_div : Real.sqrt (T : ℝ) / (T : ℝ) = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc Real.sqrt (T : ℝ) / (T : ℝ)
        = ((T : ℝ) ^ (1 / 2 : ℝ)) / ((T : ℝ) ^ (1 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_one]
      _ = (T : ℝ) ^ ((1 / 2 : ℝ) - 1) := (Real.rpow_sub hT (1 / 2) 1).symm
      _ = (T : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
  have hreg_div :
      (C_reg * Real.sqrt ((1 - b) * (T : ℝ))) / (T : ℝ) =
        C_reg * Real.sqrt (1 - b) * ((T : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [Real.sqrt_mul h1b]
    calc (C_reg * (Real.sqrt (1 - b) * Real.sqrt (T : ℝ))) / (T : ℝ)
        = C_reg * Real.sqrt (1 - b) * (Real.sqrt (T : ℝ) / (T : ℝ)) := by ring
      _ = C_reg * Real.sqrt (1 - b) * ((T : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [hsqrt_div]
  have hrpow_div : ((T : ℝ) ^ (1 - q)) / (T : ℝ) = (T : ℝ) ^ (-q) := by
    calc ((T : ℝ) ^ (1 - q)) / (T : ℝ)
        = ((T : ℝ) ^ (1 - q)) / ((T : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]
      _ = (T : ℝ) ^ ((1 - q) - 1) := (Real.rpow_sub hT (1 - q) 1).symm
      _ = (T : ℝ) ^ (-q) := by ring_nf
  have hviol_div :
      (2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (1 - q))) / (T : ℝ) =
        2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (-q)) := by
    calc (2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (1 - q))) / (T : ℝ)
        = 2 * C * (1 - b) * (b ^ (-q)) * (((T : ℝ) ^ (1 - q)) / (T : ℝ)) := by ring
      _ = 2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (-q)) := by rw [hrpow_div]
  calc (regret + violation) / (T : ℝ)
      = regret / (T : ℝ) + violation / (T : ℝ) := add_div regret violation (T : ℝ)
    _ ≤ (C_reg * Real.sqrt ((1 - b) * (T : ℝ))) / (T : ℝ) +
          (2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (1 - q))) / (T : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right hreg hT.le)
          (div_le_div_of_nonneg_right hviol hT.le)
    _ = C_reg * Real.sqrt (1 - b) * ((T : ℝ) ^ (-(1 / 2 : ℝ))) +
          2 * C * (1 - b) * (b ^ (-q)) * ((T : ℝ) ^ (-q)) := by
        rw [hreg_div, hviol_div]

/-- When `1 < T` and `q < 1 / 2`, the rate `T ^ (-q)` strictly dominates `T ^ (-1/2)`, showing
that `O(T ^ (-1/2) + T ^ (-q))` is strictly slower than `O(T ^ (-1/2))`. -/
theorem rpow_neg_gt_rpow_neg_half {q : ℝ} {T : ℕ} (hT : 1 < (T : ℝ)) (hq : q < 1 / 2) :
    (T : ℝ) ^ (-(1 / 2 : ℝ)) < (T : ℝ) ^ (-q) :=
  Real.rpow_lt_rpow_of_exponent_lt hT (by linarith)

end ViolationRates

/-! ### Failure of Uniform Convergence in Infinite-Dimensional Hilbert Space -/

section InfiniteDimCounterexample

private noncomputable def basisVec (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 m (1 : ℝ)

private noncomputable def coordFunctional (m : ℕ) (w : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ⟪basisVec m, w⟫_ℝ

private theorem coordFunctional_apply (m : ℕ) (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    coordFunctional m w = ⟪basisVec m, w⟫_ℝ := rfl

private theorem coordFunctional_single (m k : ℕ) :
    coordFunctional m (basisVec k) = if m = k then 1 else 0 := by
  rw [coordFunctional_apply, basisVec, basisVec, lp.inner_single_left, RCLike.inner_apply,
    conj_trivial, mul_one, lp.single_apply, Pi.single_apply]

private theorem convexOn_coordFunctional (m : ℕ) :
    ConvexOn ℝ (Set.univ : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (coordFunctional m) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [coordFunctional_apply, inner_add_right, inner_smul_right, smul_eq_mul]
  exact le_rfl

private theorem lipschitzWith_coordFunctional (m : ℕ) :
    LipschitzWith 1 (coordFunctional m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [coordFunctional_apply, Real.dist_eq, ← inner_sub_right, NNReal.coe_one, one_mul]
  have hnorm : ‖basisVec m‖ = 1 := by
    rw [basisVec, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  calc |⟪basisVec m, x - y⟫_ℝ|
      ≤ ‖basisVec m‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
    _ = 1 * dist x y := by rw [hnorm, dist_eq_norm]
    _ = dist x y := one_mul _

private theorem single_unit_mem_primalBall (k : ℕ) :
    basisVec k ∈ primalBall (1 : ℝ) := by
  rw [mem_primalBall_iff, basisVec, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  norm_num

/-- On the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℝ) 2`, for every sample size
`N ≥ 1`, there exist a family of `1`-Lipschitz convex functions `fSample : ℕ → H → ℝ` and a
`1`-Lipschitz convex expectation `fbar : H → ℝ` (namely the uniform average over the first
`N + 1` coordinate functionals) such that for every `N`-sample sequence `idx : ℕ → ℕ`, there
exists `w ∈ primalBall (1 : ℝ)` at which the empirical average deviates from `fbar` by at least
`1 / (N + 1)`. -/
theorem exists_hilbert_non_uniform_convergence {N : ℕ} (_hN : 1 ≤ N) :
    ∃ (fSample : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 → ℝ) (fbar : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ),
      (∀ m : ℕ, ConvexOn ℝ Set.univ (fSample m) ∧ LipschitzWith 1 (fSample m)) ∧
      ConvexOn ℝ Set.univ fbar ∧ LipschitzWith 1 fbar ∧
      ∀ idx : ℕ → ℕ, ∃ w ∈ primalBall (1 : ℝ),
        1 / ((N + 1 : ℕ) : ℝ) ≤
          |empiricalAvg N (fun t u ↦ fSample (idx t) u) w - fbar w| := by
  let fbar : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := empiricalAvg (N + 1) coordFunctional
  refine ⟨coordFunctional, fbar,
    fun m ↦ ⟨convexOn_coordFunctional m, lipschitzWith_coordFunctional m⟩,
    convexOn_empiricalAvg convex_univ (N + 1) fun k _ ↦ convexOn_coordFunctional k,
    lipschitzWith_empiricalAvg (N + 1) fun k _ ↦ lipschitzWith_coordFunctional k,
    fun idx ↦ ?_⟩
  have hcard : ((Finset.range N).image idx).card < (Finset.range (N + 1)).card := by
    calc ((Finset.range N).image idx).card
        ≤ (Finset.range N).card := Finset.card_image_le
      _ = N := Finset.card_range N
      _ < N + 1 := Nat.lt_succ_self N
      _ = (Finset.range (N + 1)).card := (Finset.card_range (N + 1)).symm
  obtain ⟨k, hk_range, hk_not_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨basisVec k, single_unit_mem_primalBall k, ?_⟩
  have hemp :
      empiricalAvg N (fun t u ↦ coordFunctional (idx t) u) (basisVec k) = 0 := by
    rw [empiricalAvg_def]
    have hsum_zero :
        ∑ t ∈ Finset.range N, coordFunctional (idx t) (basisVec k) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hne : idx t ≠ k := fun h ↦
        hk_not_mem (Finset.mem_image.mpr ⟨t, ht, h⟩)
      simp [coordFunctional_single, hne]
    rw [hsum_zero, mul_zero]
  have hfbar : fbar (basisVec k) = 1 / ((N + 1 : ℕ) : ℝ) := by
    change empiricalAvg (N + 1) coordFunctional (basisVec k) =
      1 / ((N + 1 : ℕ) : ℝ)
    rw [empiricalAvg_def]
    have hsum_one :
        ∑ j ∈ Finset.range (N + 1), coordFunctional j (basisVec k) = 1 := by
      simp_rw [coordFunctional_single]
      rw [Finset.sum_ite_eq' (Finset.range (N + 1)) k (fun _ ↦ (1 : ℝ))]
      simp [hk_range]
    rw [hsum_one, mul_one]
  rw [hemp, hfbar, zero_sub, abs_neg, abs_of_nonneg (by positivity)]

/-- For any finite sample sequence `idx : ℕ → ℕ` of length `N` drawn from the coordinate
functionals `w ↦ ⟪lp.single 2 m (1 : ℝ), w⟫_ℝ` on `lp (fun _ : ℕ ↦ ℝ) 2`, there exists an
unsampled coordinate `k : ℕ` and a unit vector `w ∈ primalBall (1 : ℝ)` at which the empirical
average vanishes while the `k`-th coordinate functional equals `1`, producing a full unit
separation between the empirical domain and true constraint domain. -/
theorem exists_hilbert_unit_gap_non_uniform_convergence (N : ℕ) (idx : ℕ → ℕ) :
    ∃ (k : ℕ) (w : lp (fun _ : ℕ ↦ ℝ) 2),
      w ∈ primalBall (1 : ℝ) ∧
      empiricalAvg N (fun t u ↦ ⟪lp.single 2 (idx t) (1 : ℝ), u⟫_ℝ) w = 0 ∧
      ⟪lp.single 2 k (1 : ℝ), w⟫_ℝ = 1 ∧
      |empiricalAvg N (fun t u ↦ ⟪lp.single 2 (idx t) (1 : ℝ), u⟫_ℝ) w -
        ⟪lp.single 2 k (1 : ℝ), w⟫_ℝ| = 1 := by
  let k : ℕ := ((Finset.range N).image idx).sup id + 1
  have hsum_zero :
      ∑ t ∈ Finset.range N, ⟪basisVec (idx t), basisVec k⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hle : idx t ≤ ((Finset.range N).image idx).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem idx ht)
    have hne : idx t ≠ k := Nat.ne_of_lt (Nat.lt_succ_of_le hle)
    change coordFunctional (idx t) (basisVec k) = 0
    simp [coordFunctional_single, hne]
  have hk_one : ⟪basisVec k, basisVec k⟫_ℝ = 1 := by
    change coordFunctional k (basisVec k) = 1
    simp [coordFunctional_single]
  refine ⟨k, basisVec k, single_unit_mem_primalBall k, ?_, hk_one, ?_⟩
  · rw [empiricalAvg_def]
    change (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ⟪basisVec (idx t), basisVec k⟫_ℝ = 0
    rw [hsum_zero, mul_zero]
  · rw [empiricalAvg_def]
    change |(1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ⟪basisVec (idx t), basisVec k⟫_ℝ -
      ⟪basisVec k, basisVec k⟫_ℝ| = 1
    rw [hsum_zero, mul_zero, hk_one]
    norm_num

end InfiniteDimCounterexample

end Papers.arxiv_1211_6013
