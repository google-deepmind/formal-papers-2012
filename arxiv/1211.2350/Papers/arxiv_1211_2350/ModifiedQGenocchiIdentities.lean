module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Ayhan Esi, "A
   note on the q-Dedekind-type Daehee-Changhee sums with weight alpha arising from modified
   q-Genocchi polynomials with weight alpha", arXiv:1211.2350, https://arxiv.org/abs/1211.2350.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1211_2350.ModifiedQGenocchi

/-!
# Explicit Identities for Modified $q$-Genocchi Polynomials and Classical Dedekind-Type D-C Sums

This module formalizes Section 1 identities (Eqs. (1.3)-(1.6)) and classical Dedekind-type
Daehee-Changhee sums from Serkan Araci, Mehmet Acikgoz, and Ayhan Esi, *"A note on the
$q$-Dedekind-type Daehee-Changhee sums with weight $\alpha$ arising from modified $q$-Genocchi
polynomials with weight $\alpha$"*, `arXiv:1211.2350v1`, under standard Lean axioms.

We prove:
1. Unconditional division-free and rational ($q^\alpha \ne 1$) finite alternating-sum identities
   for $\widetilde{G}_{n+1, q}^{(\alpha)}$ and $\widetilde{G}_{n+1, q}^{(\alpha)}(x)$ (Eqs.
   (1.3)-(1.4)).
2. The $q$-umbral binomial translation formula for $\widetilde{G}_{n, q}^{(\alpha)}(x)$ (Eq.
   (1.5)).
3. The weighted odd distribution relation for $\widetilde{G}_{n+1, q}^{(\alpha)}(d x)$ (for odd
   $d$ coprime to $p$ with base $q^d$), together with a $\mathbb{Q}_3$ counterexample to the
   literal base-$q$ right-hand side of Eq. (1.6).
4. The $1$-periodic Euler function `periodicEuler` ($\overline{E}_m(x)$) and Kim's classical
   Dedekind-type Daehee-Changhee sums `dedekindDCSum` ($S_m(h, k)$) on $\mathbb{Q}$, with
   $\mathbb{Q}_3$, $\mathbb{C}_3$, and $\mathbb{Q}$ witnesses.

## Main declarations

* `Papers.arxiv_1211_2350.one_sub_zpow_pow_mul_modifiedQGenocchiPoly_succ`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiNumber_succ_eq_sum`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_succ_eq_sum`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_intCast_succ_eq_sum`: explicit finite-sum
  identities (Eqs. (1.3)-(1.4)).
* `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_eq_sum_choose`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_eq_sum_choose_div`: $q$-umbral binomial
  translation identity (Eq. (1.5)).
* `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_distribution_odd`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_distribution_odd_div`,
  `Papers.arxiv_1211_2350.modifiedQGenocchiPoly_distribution_literal_base_ne_three_four`:
  repaired Eq. (1.6) odd distribution law and literal base-$q$ counterexample.
* `Papers.arxiv_1211_2350.periodicEuler`, `Papers.arxiv_1211_2350.dedekindDCSum`,
  `Papers.arxiv_1211_2350.dedekindDCSum_one_one_three`,
  `Papers.arxiv_1211_2350.dedekindDCSum_two_one_three`: $1$-periodic Euler function and
  classical Dedekind-type D-C sums.

## Source correspondence

Coverage of `main.tex` (`arXiv:1211.2350v1`, Section 1, lines
220-278):
- Eqs. (1.3)-(1.4) (`\label{equation 2}`, `lines 223-229`):
  `one_sub_zpow_pow_mul_modifiedQGenocchiNumber_succ`, `modifiedQGenocchiNumber_succ_eq_sum`,
  `one_sub_zpow_pow_mul_modifiedQGenocchiPoly_succ`, `modifiedQGenocchiPoly_succ_eq_sum`,
  `modifiedQGenocchiPoly_intCast_succ_eq_sum`.
- Eq. (1.5) (`\label{equation 4}`, `lines 230-234`): `modifiedQGenocchiPoly_eq_sum_choose`,
  `modifiedQGenocchiPoly_eq_sum_choose_div`, `modifiedQGenocchiPoly_intCast_eq_sum_choose`,
  `modifiedQGenocchiPoly_intCast_eq_sum_choose_div`.
- Eq. (1.6) (`\label{equation 5}`, `lines 236-243`): `modifiedQGenocchiPoly_distribution_odd`,
  `modifiedQGenocchiPoly_distribution_odd_div`,
  `modifiedQGenocchiPoly_distribution_literal_base_ne_three_four`.
- Dedekind-type D-C sums (`lines 245-252`): `periodicEuler`, `dedekindDCSum`,
  `dedekindDCSum_one_one_three`, `dedekindDCSum_two_one_three`.

## Formalization Notes

- **Section 1, Eq. (1.6) (`\label{equation 5}`, `main.tex` line 240, `arXiv:1211.2350v1`)**:
  on the right-hand side, the subscript base is printed as
  $\widetilde{G}_{n, q}^{(\alpha)}\!\left(x + \frac{a}{d}\right)$ rather than
  $\widetilde{G}_{n, q^d}^{(\alpha)}\!\left(x + \frac{a}{d}\right)$ (compare Eq. (2.2), line
  423, where the rescaled measure $\mathrm{d}\mu_{q^m}(\xi)$ uses base
  $q^m$). At $p = 3$, $d = 5$ (odd, $3 \nmid 5$), $q = 4 \in \mathbb{Q}_3$ ($\lvert 1 - 4 \rvert_3
  = 1 / 3 < 1$), $\alpha = 1$, $n = 1$, and $x = 0$, the left-hand side equals $5 / 2$ whereas the
  literal base-$q$ right-hand side equals $1 / 82 \ne 5 / 2$
  (`modifiedQGenocchiPoly_distribution_literal_base_ne_three_four`). With base $q^d$ (and
  $p \nmid d$), the identity holds (`modifiedQGenocchiPoly_distribution_odd`,
  `modifiedQGenocchiPoly_distribution_odd_div`); for arbitrary odd $m$ including $p \mid m$, the
  integral form holds unconditionally (`fermionicQIntegral_pow_bracket_distribution_odd` in
  `WeightedDistribution.lean`).
-/

@[expose] public section

namespace Papers.arxiv_1211_2350

open PadicInt

/-! ### 1. Explicit finite-sum identities (Eqs. (1.3) and (1.4)) -/

section ExplicitFiniteSums
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Unconditional division-free finite-sum expansion for modified $q$-Genocchi polynomials with
weight $\alpha$ (holding for all $q, \alpha$, including $q^\alpha = 1$). -/
theorem one_sub_zpow_pow_mul_modifiedQGenocchiPoly_succ (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α : ℤ) (n : ℕ) (x : ℤ_[p]) :
    (1 - q ^ α) ^ n * modifiedQGenocchiPoly p hp2 q hq α (n + 1) x =
      ((n + 1 : ℕ) : K) * (1 + q) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x ^ l /
            (1 + q ^ (α * (l : ℤ)))) := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  set qα := padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α)
  have hint_expand :
      ((1 - q ^ α) ^ n) •
          (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
            ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
              ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ n) =
        ∑ l ∈ Finset.range (n + 1), ((n.choose l : K) * (-1 : K) ^ l * qα x ^ l) •
          padicQPow p (q⁻¹ * q ^ (α * (l : ℤ)))
            (norm_mul_sub_one_lt_one (norm_inv_sub_one_lt_one hq)
              (norm_zpow_sub_one_lt_one hq (α * (l : ℤ)))) := by
    refine ContinuousMap.ext fun ξ ↦ ?_
    simp only [qα, ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      smul_eq_mul]
    rw [mul_left_comm ((1 - q ^ α) ^ n), ← mul_pow, one_sub_mul_padicQBracket, padicQPow_add,
      show 1 - qα x * qα ξ = ((-1 : K) * (qα x * qα ξ)) + 1 by ring, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpow_ξ : qα ξ ^ l =
        padicQPow p (q ^ (α * (l : ℤ))) (norm_zpow_sub_one_lt_one hq (α * (l : ℤ))) ξ := by
      rw [← padicQPow_mul_exp (norm_zpow_sub_one_lt_one hq α) l (hn :=
        norm_pow_sub_one_lt_one (norm_zpow_sub_one_lt_one hq α) l)]
      exact congrFun (congrArg DFunLike.coe (padicQPow_congr_base _ _
        (by rw [← zpow_natCast, ← zpow_mul]))) ξ
    rw [one_pow, mul_one, mul_pow, mul_pow, hpow_ξ,
      ← padicQPow_mul_base (norm_inv_sub_one_lt_one hq)
        (norm_zpow_sub_one_lt_one hq (α * (l : ℤ))) ξ]
    ring
  rw [modifiedQGenocchiPoly_succ, ← mul_assoc, mul_comm ((1 - q ^ α) ^ n), mul_assoc,
    ← smul_eq_mul ((1 - q ^ α) ^ n), ← map_smul, hint_expand, map_sum,
    mul_assoc ((n + 1 : ℕ) : K) (1 + q)]
  refine congrArg (((n + 1 : ℕ) : K) * ·) (by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, fermionicQIntegral_padicQPow, ← mul_assoc q q⁻¹,
      mul_inv_cancel₀ hq0, one_mul]; ring)

/-- Unconditional division-free finite-sum expansion for modified $q$-Genocchi numbers with weight
$\alpha$ (holding for all $q, \alpha$, including $q^\alpha = 1$). -/
theorem one_sub_zpow_pow_mul_modifiedQGenocchiNumber_succ (hp2 : p ≠ 2) {q : K}
    (hq : ‖q - 1‖ < 1) (α : ℤ) (n : ℕ) :
    (1 - q ^ α) ^ n * modifiedQGenocchiNumber p hp2 q hq α (n + 1) =
      ((n + 1 : ℕ) : K) * (1 + q) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (1 / (1 + q ^ (α * (l : ℤ)))) := by
  simpa only [modifiedQGenocchiNumber_def, padicQPow_zero, one_pow] using
    one_sub_zpow_pow_mul_modifiedQGenocchiPoly_succ hp2 hq α n 0

/-- **Explicit finite-sum formula for modified $q$-Genocchi numbers** when $q^\alpha \ne 1$. -/
theorem modifiedQGenocchiNumber_succ_eq_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (n : ℕ) :
    modifiedQGenocchiNumber p hp2 q hq α (n + 1) =
      ((n + 1 : ℕ) : K) * ((1 + q) / (1 - q ^ α) ^ n) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (1 / (1 + q ^ (α * (l : ℤ)))) := by
  have hpow : (1 - q ^ α) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hqα.symm)
  refine mul_left_cancel₀ hpow ?_
  rw [one_sub_zpow_pow_mul_modifiedQGenocchiNumber_succ]
  linear_combination -((n + 1 : ℕ) : K) *
    (∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
      (1 / (1 + q ^ (α * (l : ℤ))))) * mul_div_cancel₀ (1 + q) hpow

/-- **Explicit finite-sum formula for modified $q$-Genocchi polynomials** on $\mathbb{Z}_p$ when
$q^\alpha \ne 1$. -/
theorem modifiedQGenocchiPoly_succ_eq_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α (n + 1) x =
      ((n + 1 : ℕ) : K) * ((1 + q) / (1 - q ^ α) ^ n) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x ^ l /
            (1 + q ^ (α * (l : ℤ)))) := by
  have hpow : (1 - q ^ α) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hqα.symm)
  refine mul_left_cancel₀ hpow ?_
  rw [one_sub_zpow_pow_mul_modifiedQGenocchiPoly_succ]
  linear_combination -((n + 1 : ℕ) : K) *
    (∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
      (padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x ^ l /
        (1 + q ^ (α * (l : ℤ))))) * mul_div_cancel₀ (1 + q) hpow

/-- Specialization of the finite-sum polynomial formula at integer arguments $x \in \mathbb{Z}$
when $q^\alpha \ne 1$. -/
theorem modifiedQGenocchiPoly_intCast_succ_eq_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (n : ℕ) (x : ℤ) :
    modifiedQGenocchiPoly p hp2 q hq α (n + 1) (x : ℤ_[p]) =
      ((n + 1 : ℕ) : K) * ((1 + q) / (1 - q ^ α) ^ n) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (q ^ (α * (l : ℤ) * x) / (1 + q ^ (α * (l : ℤ)))) := by
  rw [modifiedQGenocchiPoly_succ_eq_sum hp2 hq hqα]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [padicQPow_intCast, ← zpow_natCast ((q ^ α) ^ x), ← zpow_mul, ← zpow_mul,
    show α * (x * (l : ℤ)) = α * (l : ℤ) * x by ring]

end ExplicitFiniteSums

/-! ### 2. Umbral binomial translation identity (Eq. (1.5)) -/

section UmbralTranslation
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Umbral binomial translation identity** for modified $q$-Genocchi polynomials with weight
$\alpha$ on all of $\mathbb{Z}_p$ (holding unconditionally for all $q, \alpha, n, x$, including
$q^\alpha = 1$). -/
theorem modifiedQGenocchiPoly_eq_sum_choose (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α n x =
      (padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x)⁻¹ *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) *
          padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x ^ l *
          modifiedQGenocchiNumber p hp2 q hq α l *
          padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x ^ (n - l) := by
  cases n with
  | zero => simp
  | succ m =>
    set ux := padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x
    set bx := padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x
    have hux0 : ux ≠ 0 := padicQPow_ne_zero (q ^ α) (norm_zpow_sub_one_lt_one hq α) x
    have hint_binom :
        padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
            ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
              ⟨fun ξ ↦ x + ξ, by fun_prop⟩) ^ m =
          ∑ k ∈ Finset.range (m + 1), ((m.choose k : K) * ux ^ k * bx ^ (m - k)) •
            (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
              (padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)) ^ k) := by
      refine ContinuousMap.ext fun ξ ↦ ?_
      simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul]
      rw [padicQBracket_add, add_comm bx, add_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
    rw [modifiedQGenocchiPoly_succ, hint_binom, map_sum, Finset.mul_sum,
      Finset.sum_range_succ' _ (m + 1), modifiedQGenocchiNumber_zero, mul_zero, zero_mul,
      add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, modifiedQGenocchiNumber_succ, Nat.succ_sub_succ_eq_sub]
    have hch : ((m + 1 : ℕ) : K) * (m.choose k : K) =
        ((m + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) := by
      rw [← Nat.cast_mul, Nat.add_one_mul_choose_eq, Nat.cast_mul]
    have hpow_ux : ux⁻¹ * ux ^ (k + 1) = ux ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hux0, one_mul]
    set Ik := fermionicQIntegral p hp2 q hq (padicQPow p q⁻¹ (norm_inv_sub_one_lt_one hq) *
      padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α) ^ k)
    linear_combination ux ^ k * bx ^ (m - k) * Ik * hch -
      ((m + 1).choose (k + 1) : K) * ((k + 1 : ℕ) : K) * Ik * bx ^ (m - k) * hpow_ux

/-- Rational-bracket form of the umbral binomial translation identity when $q^\alpha \ne 1$. -/
theorem modifiedQGenocchiPoly_eq_sum_choose_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α n x =
      (padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x)⁻¹ *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) *
          padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x ^ l *
          modifiedQGenocchiNumber p hp2 q hq α l *
          ((1 - padicQPow p (q ^ α) (norm_zpow_sub_one_lt_one hq α) x) /
            (1 - q ^ α)) ^ (n - l) := by
  rw [modifiedQGenocchiPoly_eq_sum_choose]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [padicQBracket_eq_div_of_ne_one (norm_zpow_sub_one_lt_one hq α) hqα]

/-- Specialization of the umbral binomial translation identity at integer arguments
$x \in \mathbb{Z}$ (unconditional in $q, \alpha$). -/
theorem modifiedQGenocchiPoly_intCast_eq_sum_choose (hp2 : p ≠ 2) (q : K) (hq : ‖q - 1‖ < 1)
    (α : ℤ) (n : ℕ) (x : ℤ) :
    modifiedQGenocchiPoly p hp2 q hq α n (x : ℤ_[p]) =
      q ^ (-(α * x)) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * q ^ (α * (l : ℤ) * x) *
          modifiedQGenocchiNumber p hp2 q hq α l *
          padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α) (x : ℤ_[p]) ^ (n - l) := by
  rw [modifiedQGenocchiPoly_eq_sum_choose, padicQPow_intCast, ← zpow_mul, ← zpow_neg]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [← zpow_natCast (q ^ (α * x)), ← zpow_mul, show α * x * (l : ℤ) = α * (l : ℤ) * x by ring]

/-- Rational-bracket integer specialization of the umbral binomial translation identity when
$q^\alpha \ne 1$. -/
theorem modifiedQGenocchiPoly_intCast_eq_sum_choose_div (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {α : ℤ} (hqα : q ^ α ≠ 1) (n : ℕ) (x : ℤ) :
    modifiedQGenocchiPoly p hp2 q hq α n (x : ℤ_[p]) =
      q ^ (-(α * x)) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * q ^ (α * (l : ℤ) * x) *
          modifiedQGenocchiNumber p hp2 q hq α l *
          ((1 - q ^ (α * x)) / (1 - q ^ α)) ^ (n - l) := by
  rw [modifiedQGenocchiPoly_intCast_eq_sum_choose]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [padicQBracket_eq_div_of_ne_one (norm_zpow_sub_one_lt_one hq α) hqα, padicQPow_intCast,
    ← zpow_mul]

end UmbralTranslation

/-! ### 3. Distribution relations for odd $d$ coprime to $p$ (Eq. (1.6)) -/

section OddDistribution
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Distribution relation for modified $q$-Genocchi polynomials** for odd $d$ coprime to $p$
(unconditional in $q, \alpha$, with rescaled base $q^d$ on the right-hand side). -/
theorem modifiedQGenocchiPoly_distribution_odd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hd_cop : ¬ p ∣ d) {q : K} (hq : ‖q - 1‖ < 1) (α : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α (n + 1) ((d : ℤ_[p]) * x) =
      ((1 + q) / (1 + q ^ d)) * QAnalogue.qInt (q ^ α) d ^ n *
        ∑ a ∈ Finset.range d, (-1 : K) ^ a *
          modifiedQGenocchiPoly p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d) α (n + 1)
            (x + (a : ℤ_[p]) * ((natUnitOfNotDvd p d hd_cop)⁻¹ : ℤ_[p]ˣ)) := by
  set ud : ℤ_[p]ˣ := natUnitOfNotDvd p d hd_cop
  have hud_mul : (d : ℤ_[p]) * ((ud⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← val_natUnitOfNotDvd (p := p) d hd_cop, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hbase_α : (q ^ α) ^ d = (q ^ d) ^ α := by
    rw [← zpow_natCast (q ^ α) d, ← zpow_mul, ← zpow_natCast q d, ← zpow_mul, mul_comm α (d : ℤ)]
  rw [modifiedQGenocchiPoly_succ,
    fermionicQIntegral_pow_bracket_distribution_odd hp2 hd hq α ((d : ℤ_[p]) * x) n]
  simp only [modifiedQGenocchiPoly_succ]
  rw [← mul_assoc ((n + 1 : ℕ) : K), mul_comm ((n + 1 : ℕ) : K), mul_assoc, Finset.mul_sum,
    mul_assoc ((1 + q) / (1 + q ^ d))]
  refine congrArg (((1 + q) / (1 + q ^ d)) * ·) (by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hint_a :
        (padicQPow p (q ^ d)⁻¹ (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) *
            ((padicQBracket p (q ^ α) (norm_zpow_sub_one_lt_one hq α)).comp
              ⟨fun ξ ↦ (d : ℤ_[p]) * x + (a : ℤ_[p]) + (d : ℤ_[p]) * ξ, by fun_prop⟩) ^ n) =
          (QAnalogue.qInt (q ^ α) d ^ n) •
            (padicQPow p (q ^ d)⁻¹ (norm_inv_sub_one_lt_one (norm_pow_sub_one_lt_one hq d)) *
              ((padicQBracket p ((q ^ d) ^ α)
                  (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq d) α)).comp
                ⟨fun ξ ↦ x + (a : ℤ_[p]) * ((ud⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) + ξ, by fun_prop⟩) ^ n) := by
      refine ContinuousMap.ext fun ξ ↦ ?_
      simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
      have harg : (d : ℤ_[p]) * x + (a : ℤ_[p]) + (d : ℤ_[p]) * ξ =
          (d : ℤ_[p]) * (x + (a : ℤ_[p]) * ((ud⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) + ξ) := by
        linear_combination -(a : ℤ_[p]) * hud_mul
      rw [harg, padicQBracket_natCast_mul, mul_pow,
        padicQBracket_congr_base _ (norm_zpow_sub_one_lt_one (norm_pow_sub_one_lt_one hq d) α)
          hbase_α]
      ring
    rw [hint_a, map_smul, smul_eq_mul]; ring)

/-- Rational-prefactor form of the odd-$d$ distribution relation when $q^\alpha \ne 1$ and
$p \nmid d$ (repaired Eq. (1.6) with base $q^d$ on the right-hand side). -/
theorem modifiedQGenocchiPoly_distribution_odd_div (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d)
    (hd_cop : ¬ p ∣ d) {q : K} (hq : ‖q - 1‖ < 1) {α : ℤ} (hqα : q ^ α ≠ 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α (n + 1) ((d : ℤ_[p]) * x) =
      ((1 + q) / (1 + q ^ d)) * ((1 - q ^ (α * (d : ℤ))) / (1 - q ^ α)) ^ n *
        ∑ a ∈ Finset.range d, (-1 : K) ^ a *
          modifiedQGenocchiPoly p hp2 (q ^ d) (norm_pow_sub_one_lt_one hq d) α (n + 1)
            (x + (a : ℤ_[p]) * ((natUnitOfNotDvd p d hd_cop)⁻¹ : ℤ_[p]ˣ)) := by
  have hqInt : QAnalogue.qInt (q ^ α) d = (1 - q ^ (α * (d : ℤ))) / (1 - q ^ α) :=
    (eq_div_iff (sub_ne_zero.mpr hqα.symm)).mpr
      (by rw [mul_comm, QAnalogue.one_sub_mul_qInt, ← zpow_natCast, ← zpow_mul])
  rw [modifiedQGenocchiPoly_distribution_odd hp2 hd hd_cop hq α n x, hqInt]

end OddDistribution

/-! ### 4. Periodic Euler function and classical Dedekind-type D-C sums $S_m(h, k)$ -/

section DedekindDCSum

/-- The $m$-th $1$-periodic Euler function $\overline{E}_m(x) = E_m(\{x\})$ on $\mathbb{Q}$. -/
noncomputable def periodicEuler (m : ℕ) (x : ℚ) : ℚ := (Polynomial.euler m).eval (Int.fract x)

/-- Definitional unfolding of `periodicEuler`. -/
theorem periodicEuler_def (m : ℕ) (x : ℚ) :
    periodicEuler m x = (Polynomial.euler m).eval (Int.fract x) := rfl

@[simp, grind =] theorem periodicEuler_add_intCast (m : ℕ) (x : ℚ) (z : ℤ) :
    periodicEuler m (x + z) = periodicEuler m x := by
  rw [periodicEuler_def, periodicEuler_def, Int.fract_add_intCast]

@[simp, grind =] theorem periodicEuler_add_one (m : ℕ) (x : ℚ) :
    periodicEuler m (x + 1) = periodicEuler m x := by
  simpa only [Int.cast_one] using periodicEuler_add_intCast m x 1

/-- On $[0, 1) \subset \mathbb{Q}$, `periodicEuler m` agrees with `(Polynomial.euler m).eval`. -/
theorem periodicEuler_of_mem_Ico (m : ℕ) {x : ℚ} (hx : x ∈ Set.Ico (0 : ℚ) 1) :
    periodicEuler m x = (Polynomial.euler m).eval x := by
  rw [periodicEuler_def, Int.fract_eq_self.mpr hx]

/-- **Kim's classical Dedekind-type Daehee-Changhee sum** on $\mathbb{Q}$:
$S_m(h, k) = \sum_{M = 1}^{k - 1} (-1)^{M - 1} \frac{M}{k} \overline{E}_m(h M / k)$. -/
noncomputable def dedekindDCSum (m h k : ℕ) : ℚ :=
  ∑ M ∈ Finset.Ico 1 k, (-1 : ℚ) ^ (M - 1) * ((M : ℚ) / (k : ℚ)) *
    periodicEuler m ((h * M : ℚ) / (k : ℚ))

/-- Definitional unfolding of `dedekindDCSum`. -/
theorem dedekindDCSum_def (m h k : ℕ) :
    dedekindDCSum m h k =
      ∑ M ∈ Finset.Ico 1 k, (-1 : ℚ) ^ (M - 1) * ((M : ℚ) / (k : ℚ)) *
        periodicEuler m ((h * M : ℚ) / (k : ℚ)) := rfl

@[simp, grind =] theorem dedekindDCSum_zero_right (m h : ℕ) : dedekindDCSum m h 0 = 0 := by
  simp [dedekindDCSum_def]

@[simp, grind =] theorem dedekindDCSum_one_right (m h : ℕ) : dedekindDCSum m h 1 = 0 := by
  simp [dedekindDCSum_def]

/-- Nontrivial evaluation witness at $m = 1, h = 1, k = 3$: $S_1(1, 3) = -1 / 6 \ne 0$. -/
theorem dedekindDCSum_one_one_three :
    dedekindDCSum 1 1 3 = -1 / 6 ∧ dedekindDCSum 1 1 3 ≠ 0 := by
  have heval : dedekindDCSum 1 1 3 = -1 / 6 := by
    rw [dedekindDCSum_def, show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) from by decide,
      Finset.sum_pair (by decide)]
    rw [periodicEuler_of_mem_Ico 1 ⟨by norm_num, by norm_num⟩,
      periodicEuler_of_mem_Ico 1 ⟨by norm_num, by norm_num⟩, Polynomial.euler_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; norm_num
  exact ⟨heval, by rw [heval]; norm_num⟩

/-- Nontrivial quadratic evaluation witness at $m = 2, h = 1, k = 3$:
$S_2(1, 3) = 2 / 27 \ne 0$. -/
theorem dedekindDCSum_two_one_three :
    dedekindDCSum 2 1 3 = 2 / 27 ∧ dedekindDCSum 2 1 3 ≠ 0 := by
  have heval : dedekindDCSum 2 1 3 = 2 / 27 := by
    rw [dedekindDCSum_def, show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) from by decide,
      Finset.sum_pair (by decide)]
    rw [periodicEuler_of_mem_Ico 2 ⟨by norm_num, by norm_num⟩,
      periodicEuler_of_mem_Ico 2 ⟨by norm_num, by norm_num⟩, Polynomial.euler_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]; norm_num
  exact ⟨heval, by rw [heval]; norm_num⟩

end DedekindDCSum

/-! ### 5. Concrete $3$-adic witnesses on $\mathbb{Q}_3$ and $\mathbb{C}_3$ and Eq. (1.6) erratum -/

section Witnesses

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

private lemma norm_four_sub_one_padicComplex_three : ‖(4 : ℂ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℂ_[3]) - 1 = ((3 : ℕ) : ℂ_[3]) by norm_num,
    TauCeti.norm_natCast_eq_norm_padic (p := 3), Padic.norm_p]; norm_num

/-- **Counterexample to the literal base-$q$ right-hand side of Eq. (1.6)** in $\mathbb{Q}_3$ at
$p = 3$, $d = 5$ (odd with $3 \nmid 5$), $q = 4$ ($\lvert 4 - 1 \rvert_3 = 1 / 3 < 1$),
$\alpha = 1$, $n = 1$, and $x = 0$: the left-hand side equals $5 / 2$ (matching the repaired
base-$4^5$ right-hand side), whereas the literal base-$4$ right-hand side evaluates to
$1 / 82 \ne 5 / 2$. -/
theorem modifiedQGenocchiPoly_distribution_literal_base_ne_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      let u5 : ℤ_[3]ˣ := natUnitOfNotDvd 3 5 (by decide)
      let lhs := modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1 (((5 : ℕ) : ℤ_[3]) * 0)
      let literalRhs :=
        ((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 5)) *
          ((1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((5 : ℕ) : ℤ))) / (1 - (4 : ℚ_[3]) ^ (1 : ℤ))) ^ 0 *
          ∑ a ∈ Finset.range 5, (-1 : ℚ_[3]) ^ a *
            modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 1
              (0 + (a : ℤ_[3]) * ((u5⁻¹ : ℤ_[3]ˣ) : ℤ_[3]))
      let repairedRhs :=
        ((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 5)) *
          ((1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((5 : ℕ) : ℤ))) / (1 - (4 : ℚ_[3]) ^ (1 : ℤ))) ^ 0 *
          ∑ a ∈ Finset.range 5, (-1 : ℚ_[3]) ^ a *
            modifiedQGenocchiPoly 3 (by decide) ((4 : ℚ_[3]) ^ 5) (norm_pow_sub_one_lt_one hq 5) 1 1
              (0 + (a : ℤ_[3]) * ((u5⁻¹ : ℤ_[3]ˣ) : ℤ_[3]))
      lhs = 5 / 2 ∧ literalRhs = 1 / 82 ∧ repairedRhs = 5 / 2 ∧ lhs ≠ literalRhs := by
  have hlhs : modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1
      (((5 : ℕ) : ℤ_[3]) * 0) = 5 / 2 := by rw [modifiedQGenocchiPoly_one]; norm_num
  have hlit : ((1 + (4 : ℚ_[3])) / (1 + (4 : ℚ_[3]) ^ 5)) *
      ((1 - (4 : ℚ_[3]) ^ ((1 : ℤ) * ((5 : ℕ) : ℤ))) / (1 - (4 : ℚ_[3]) ^ (1 : ℤ))) ^ 0 *
      ∑ a ∈ Finset.range 5, (-1 : ℚ_[3]) ^ a *
        modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 1
          (0 + (a : ℤ_[3]) * (((natUnitOfNotDvd 3 5 (by decide))⁻¹ : ℤ_[3]ˣ) : ℤ_[3])) = 1 / 82 :=
    by simp only [modifiedQGenocchiPoly_one, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty]; norm_num
  refine ⟨norm_four_sub_one_padic_three, hlhs, hlit, ?_, by rw [hlhs, hlit]; norm_num⟩
  exact (modifiedQGenocchiPoly_distribution_odd_div (p := 3) (by decide) (d := 5) (by decide)
    (by decide) norm_four_sub_one_padic_three (by norm_num : (4 : ℚ_[3]) ^ (1 : ℤ) ≠ 1) 0 0).symm
    |>.trans hlhs

/-- Concrete $\mathbb{Q}_3$ witness at $p = 3, q = 4$:
$\widetilde{G}_{1, 4}^{(1)} = 5 / 2 \ne 0$, $\widetilde{G}_{2, 4}^{(1)} = -1 \ne 0$,
$\widetilde{G}_{2, 4}^{(1)}(1) = 1 \ne 0$, and $\widetilde{G}_{2, 4}^{(2)} = -5 / 17 \ne 0$. -/
theorem modifiedQGenocchi_padic_three_four_witness :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      modifiedQGenocchiNumber 3 (by decide) (4 : ℚ_[3]) hq 1 1 = 5 / 2 ∧
      modifiedQGenocchiNumber 3 (by decide) (4 : ℚ_[3]) hq 1 2 = -1 ∧
      modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 2 (1 : ℤ_[3]) = 1 ∧
      modifiedQGenocchiNumber 3 (by decide) (4 : ℚ_[3]) hq 2 2 = -5 / 17 ∧
      modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) hq 1 2 (1 : ℤ_[3]) ≠ 0 := by
  have hpoly1 : modifiedQGenocchiPoly 3 (by decide) (4 : ℚ_[3]) norm_four_sub_one_padic_three 1 2
      (1 : ℤ_[3]) = 1 := by
    have h := modifiedQGenocchiPoly_intCast_succ_eq_sum (p := 3) (by decide)
      norm_four_sub_one_padic_three (α := 1) (by norm_num : (4 : ℚ_[3]) ^ (1 : ℤ) ≠ 1) 1 1
    simp only [Int.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    rw [h]; norm_num
  refine ⟨norm_four_sub_one_padic_three, ?_, ?_, hpoly1, ?_, by rw [hpoly1]; norm_num⟩
  · rw [modifiedQGenocchiNumber_one]; norm_num
  · rw [modifiedQGenocchiNumber_two]; norm_num
  · rw [modifiedQGenocchiNumber_two]; norm_num

/-- Concrete $\mathbb{C}_3$ witness at $p = 3, q = 4$: evaluates modified $q$-Genocchi numbers and
polynomials and verifies the repaired odd distribution identity at $d = 5$ in $\mathbb{C}_3$. -/
theorem modifiedQGenocchi_padicComplex_three_four_witness :
    ∃ hq : ‖(4 : ℂ_[3]) - 1‖ < 1,
      let u5 : ℤ_[3]ˣ := natUnitOfNotDvd 3 5 (by decide)
      modifiedQGenocchiNumber 3 (by decide) (4 : ℂ_[3]) hq 1 1 = 5 / 2 ∧
      modifiedQGenocchiNumber 3 (by decide) (4 : ℂ_[3]) hq 1 2 = -1 ∧
      modifiedQGenocchiPoly 3 (by decide) (4 : ℂ_[3]) hq 1 2 (1 : ℤ_[3]) = 1 ∧
      modifiedQGenocchiNumber 3 (by decide) (4 : ℂ_[3]) hq 2 2 = -5 / 17 ∧
      ((1 + (4 : ℂ_[3])) / (1 + (4 : ℂ_[3]) ^ 5)) * QAnalogue.qInt ((4 : ℂ_[3]) ^ (1 : ℤ)) 5 ^ 1 *
        ∑ a ∈ Finset.range 5, (-1 : ℂ_[3]) ^ a *
          modifiedQGenocchiPoly 3 (by decide) ((4 : ℂ_[3]) ^ 5) (norm_pow_sub_one_lt_one hq 5) 1 2
            ((1 : ℤ_[3]) + (a : ℤ_[3]) * ((u5⁻¹ : ℤ_[3]ˣ) : ℤ_[3])) = 681 := by
  refine ⟨norm_four_sub_one_padicComplex_three, ?_, ?_, ?_, ?_, ?_⟩
  · rw [modifiedQGenocchiNumber_one]; norm_num
  · rw [modifiedQGenocchiNumber_two]; norm_num
  · have h := modifiedQGenocchiPoly_intCast_succ_eq_sum (p := 3) (by decide)
      norm_four_sub_one_padicComplex_three (α := 1) (by norm_num : (4 : ℂ_[3]) ^ (1 : ℤ) ≠ 1) 1 1
    simp only [Int.cast_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    rw [h]; norm_num
  · rw [modifiedQGenocchiNumber_two]; norm_num
  · rw [← modifiedQGenocchiPoly_distribution_odd (p := 3) (by decide) (d := 5) (by decide)
      (by decide) norm_four_sub_one_padicComplex_three 1 1 (1 : ℤ_[3]),
      show (((5 : ℕ) : ℤ_[3]) * (1 : ℤ_[3])) = ((5 : ℤ) : ℤ_[3]) from by norm_num]
    have h := modifiedQGenocchiPoly_intCast_succ_eq_sum (p := 3) (by decide)
      norm_four_sub_one_padicComplex_three (α := 1) (by norm_num : (4 : ℂ_[3]) ^ (1 : ℤ) ≠ 1) 1 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
    rw [h]; norm_num

end Witnesses

end Papers.arxiv_1211_2350
