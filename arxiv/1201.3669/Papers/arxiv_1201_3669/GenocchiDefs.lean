module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, "A note on
   the values of the weighted q-Bernstein polynomials and modified q-Genocchi numbers with
   weight alpha and beta via the p-adic q-integral on Zp", arXiv:1201.3669v2,
   https://arxiv.org/abs/1201.3669, DOI: https://doi.org/10.1186/s13662-015-0369-y. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import PaperLib.NumberTheory.Padics.FermionicIntegral

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum.Prime

/-!
# Weighted $q$-Bernstein Polynomials and Modified $(\alpha, \beta)$-Weighted $q$-Genocchi Numbers

This module formalizes Section 1 of Aracı and Acikgoz (`arXiv:1201.3669v2`), establishing the core
definitions and foundational identities on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (equation numbers follow the compiled `\numberwithin{equation}{section}` numbering):
* equation (1.1): identification of the reciprocal $q$-integer $([p^N]_{-q})^{-1}$ with
  $(1 + q)/(1 + q^{p^N})$, showing that Kim's fermionic $p$-adic $q$-integral
  `PadicInt.fermionicQIntegral` matches $\lim_{N \to \infty} ([p^N]_{-q})^{-1}
  \sum_{\xi=0}^{p^N-1} q^\xi f(\xi) (-1)^\xi$;
* equation (1.2): specialization of the real weighted $q$-Bernstein polynomials
  `Real.weightedQBernstein` and their classical Bernstein limit as $q \to 1$ at weight
  $\alpha = 1$;
* equation (1.3): the $(\alpha, \beta)$-weighted modified $q$-Genocchi polynomials
  `modifiedQGenocchiPoly` and numbers `modifiedQGenocchi` via `PadicInt.fermionicQIntegral`,
  the reduction formula $I_{-q^\beta}(q^{-\beta\xi} f(\xi)) = \frac{[2]_{q^\beta}}{2} I_{-1}(f)$,
  the closed finite-sum evaluation when $q^\alpha \neq 1$, and equation (1.4) giving
  $g_{n,q}^{(\alpha,\beta)}(1) + g_{n,q}^{(\alpha,\beta)} = \delta_{n,1} [2]_{q^\beta}$.

## Main declarations

* `Papers.arxiv_1201_3669.inv_qInt_neg_prime_pow`: reciprocal formula for $[p^N]_{-q}$.
* `Papers.arxiv_1201_3669.weightedQBernsteinReal`: real weighted $q$-Bernstein polynomial
  `Real.weightedQBernstein`, with its $q \to 1$ classical limit
  `tendsto_weightedQBernsteinReal_one`.
* `Papers.arxiv_1201_3669.modifiedQGenocchiPoly`,
  `Papers.arxiv_1201_3669.modifiedQGenocchi`: $(\alpha, \beta)$-weighted modified $q$-Genocchi
  polynomials and numbers on $\mathbb{Z}_p$ for any odd prime $p$ and ultrametric extension
  $K / \mathbb{Q}_p$.
* `Papers.arxiv_1201_3669.fermionicQIntegral_padicQPow_neg_mul_eq`: factorization
  $I_{-q^\beta}(q^{-\beta\xi} f(\xi)) = \frac{1 + q^\beta}{2} I_{-1}(f)$.
* `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_succ_eq_sum`: closed finite binomial sum
  evaluation of $g_{n+1,q}^{(\alpha,\beta)}(x) / (n + 1)$ for $q^\alpha \neq 1$.
* `Papers.arxiv_1201_3669.modifiedQGenocchiPoly_one_add_zero`: equation (1.4) difference
  relation $g_{n,q}^{(\alpha,\beta)}(1) + g_{n,q}^{(\alpha,\beta)} = \delta_{n,1} [2]_{q^\beta}$.

## Source correspondence

- `main.tex` (`arXiv:1201.3669v2`), Section 1:
  - Eq. (1.1): `inv_qInt_neg_prime_pow`, `fermionicQSum_eq_inv_qInt`.
  - Eq. (1.2): `weightedQBernsteinReal`, `weightedQBernsteinReal_one_left`,
    `tendsto_weightedQBernsteinReal_one`.
  - Eq. (1.3): `modifiedQGenocchiPoly`, `modifiedQGenocchi`,
    `modifiedQGenocchiPoly_succ_eq_sum`, `modifiedQGenocchiPoly_one_left`.
  - Eq. (1.4): `modifiedQGenocchiPoly_one_add_zero`.

## Formalization notes

The formal third line of eq. (1.3) in `main.tex`
($[2]_{q^\beta} \sum_{m=0}^\infty (-1)^m [m+x]_{q^\alpha}^n$) does not converge $p$-adically under
$\lVert q - 1 \rVert < 1$; see `Papers.arxiv_1201_3669.ErrataWitnesses` and
`README.md` (`## Formalization Notes`).
-/

public section

open Filter Topology

namespace Papers.arxiv_1201_3669

/-! ### 1. Equation (1.1): Fermionic $p$-adic $q$-integral denominator identity -/

section EqOne

/-- For an odd prime `p ≠ 2`, `[p^N]_{-q}` equals `(1 + q ^ (p ^ N)) / (1 + q)` whenever
`1 + q ≠ 0`, and its reciprocal equals `(1 + q) / (1 + q ^ (p ^ N))`. -/
theorem inv_qInt_neg_prime_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {K : Type*} [Field K]
    {q : K} (hq1 : 1 + q ≠ 0) (N : ℕ) :
    (QAnalogue.qInt (-q) (p ^ N))⁻¹ = (1 + q) / (1 + q ^ (p ^ N)) := by
  have hodd : Odd (p ^ N) := (hp.out.odd_of_ne_two hp2).pow
  have hmul : (1 + q) * QAnalogue.qInt (-q) (p ^ N) = 1 + q ^ (p ^ N) := by
    have htel := QAnalogue.one_sub_mul_qInt (-q) (p ^ N)
    rw [sub_neg_eq_add, hodd.neg_pow, sub_neg_eq_add] at htel
    exact htel
  rcases eq_or_ne (1 + q ^ (p ^ N)) 0 with h0 | hne
  · rw [h0] at hmul
    have hqint : QAnalogue.qInt (-q) (p ^ N) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hq1
    rw [hqint, inv_zero, h0, div_zero]
  · have hqint : QAnalogue.qInt (-q) (p ^ N) ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hmul
      exact hne hmul.symm
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_div_assoc', mul_comm (QAnalogue.qInt (-q) (p ^ N)) (1 + q), hmul]
    exact div_self hne

/-- Rewriting `PadicInt.fermionicQSum` with `(QAnalogue.qInt (-q) (p ^ N))⁻¹` matching eq. (1.1)
of `arXiv:1201.3669v2`. -/
theorem fermionicQSum_eq_inv_qInt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E))
    (N : ℕ) :
    PadicInt.fermionicQSum p q f N =
      (QAnalogue.qInt (-q) (p ^ N))⁻¹ •
        ∑ ξ ∈ Finset.range (p ^ N), q ^ ξ • (-1 : K) ^ ξ • f (ξ : ℤ_[p]) := by
  have hq1 : 1 + q ≠ 0 := by
    simpa only [zpow_one] using PadicInt.one_add_zpow_ne_zero hp2 hq 1
  rw [PadicInt.fermionicQSum_def, inv_qInt_neg_prime_pow hp2 hq1 N]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [smul_smul, neg_eq_neg_one_mul q, mul_pow, mul_comm ((-1 : K) ^ ξ)]

end EqOne

/-! ### 2. Equation (1.2): Real weighted $q$-Bernstein polynomials and the $q \to 1$ limit -/

section EqTwo

/-- Real weighted $q$-Bernstein polynomial $B_{k,n}^{(\alpha)}(x, q)$ of eq. (1.2), defined
directly via `Real.weightedQBernstein`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev weightedQBernsteinReal (α : ℕ) (k n : ℕ) (q x : ℝ) : ℝ :=
  Real.weightedQBernstein (α : ℝ) k n q x

/-- Specialization at $q = 1$: `weightedQBernsteinReal α k n 1 x` equals the classical
Bernstein polynomial `(bernsteinPolynomial ℝ n k).eval x`. -/
theorem weightedQBernsteinReal_one_left (α k n : ℕ) (x : ℝ) :
    weightedQBernsteinReal α k n 1 x = (bernsteinPolynomial ℝ n k).eval x :=
  Real.weightedQBernstein_one_left (α : ℝ) k n x

/-- Limit of `Real.qBracket (q ^ c) x` as `q → 1` (two-sided limit in `ℝ`) is `x` for every
`c x : ℝ`. -/
private lemma tendsto_qBracket_rpow_one (c x : ℝ) :
    Tendsto (fun q : ℝ ↦ Real.qBracket (q ^ c) x) (𝓝 (1 : ℝ)) (𝓝 x) := by
  by_cases hc : c = 0
  · subst hc
    refine (tendsto_const_nhds (x := x)).congr' ?_
    filter_upwards with q
    rw [Real.rpow_zero, Real.qBracket_one_left]
  · have hq0 : ∀ᶠ q : ℝ in 𝓝[≠] (1 : ℝ), q ≠ 1 ∧ 0 < q := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with q hq1 hqpos
      exact ⟨hq1, hqpos⟩
    have hpow_ne : ∀ᶠ q : ℝ in 𝓝[≠] (1 : ℝ), q ^ c ≠ 1 := by
      filter_upwards [hq0] with q ⟨hq1, hqpos⟩
      intro heq
      have hlog := congrArg Real.log heq
      rw [Real.log_rpow hqpos, Real.log_one, mul_eq_zero] at hlog
      rcases hlog with rfl | hlogq
      · exact hc rfl
      · exact hq1 ((Real.log_eq_zero.mp hlogq).resolve_left hqpos.ne' |>.resolve_right
          (by linarith))
    have hder : HasDerivAt (fun q : ℝ ↦ 1 - q ^ (c * x)) (-(c * x)) 1 := by
      have h1 := ((hasDerivAt_id (1 : ℝ)).rpow_const (p := c * x)
        (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))).const_sub 1
      simpa using h1
    have hder' : HasDerivAt (fun q : ℝ ↦ 1 - q ^ c) (-c) 1 := by
      have h1 := ((hasDerivAt_id (1 : ℝ)).rpow_const (p := c)
        (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0))).const_sub 1
      simpa using h1
    have hnum :
        Tendsto (fun q : ℝ ↦ (1 - q ^ (c * x)) / (q - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 (-(c * x))) := by
      have hs := hder.tendsto_slope
      have hseq : slope (fun q : ℝ ↦ 1 - q ^ (c * x)) 1 =
          fun q ↦ (1 - q ^ (c * x)) / (q - 1) := by
        ext q; simp [slope_def_field, div_eq_inv_mul]
      rwa [hseq] at hs
    have hden : Tendsto (fun q : ℝ ↦ (1 - q ^ c) / (q - 1)) (𝓝[≠] (1 : ℝ)) (𝓝 (-c)) := by
      have hs := hder'.tendsto_slope
      have hseq : slope (fun q : ℝ ↦ 1 - q ^ c) 1 = fun q ↦ (1 - q ^ c) / (q - 1) := by
        ext q; simp [slope_def_field, div_eq_inv_mul]
      rwa [hseq] at hs
    have hdiv :
        Tendsto (fun q : ℝ ↦ ((1 - q ^ (c * x)) / (q - 1)) / ((1 - q ^ c) / (q - 1)))
          (𝓝[≠] (1 : ℝ)) (𝓝 ((-(c * x)) / (-c))) :=
      hnum.div hden (neg_ne_zero.mpr hc)
    have hdiv' :
        Tendsto (fun q : ℝ ↦ ((1 - q ^ (c * x)) / (q - 1)) / ((1 - q ^ c) / (q - 1)))
          (𝓝[≠] (1 : ℝ)) (𝓝 x) := by
      rwa [neg_div_neg_eq, mul_div_cancel_left₀ x hc] at hdiv
    have hne : Tendsto (fun q : ℝ ↦ Real.qBracket (q ^ c) x) (𝓝[≠] (1 : ℝ)) (𝓝 x) := by
      refine hdiv'.congr' ?_
      filter_upwards [hq0, hpow_ne] with q ⟨hq1, hqpos⟩ hqcn
      simp only [Real.qBracket_def, hqcn, ↓reduceIte]
      rw [← Real.rpow_mul hqpos.le]
      have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
      rw [div_div_div_cancel_right₀ hqsub]
    have h1val : Real.qBracket ((1 : ℝ) ^ c) x = x := by
      rw [Real.one_rpow, Real.qBracket_one_left]
    have hcont : ContinuousWithinAt (fun q : ℝ ↦ Real.qBracket (q ^ c) x) {(1 : ℝ)}ᶜ 1 := by
      change Tendsto (fun q : ℝ ↦ Real.qBracket (q ^ c) x) (𝓝[≠] (1 : ℝ))
        (𝓝 (Real.qBracket ((1 : ℝ) ^ c) x))
      rwa [h1val]
    simpa only [h1val] using (continuousWithinAt_compl_self.mp hcont).tendsto

/-- Continuity limit of eq. (1.2) (`main.tex:241-251`): as `q → 1` (two-sided limit in `ℝ`),
`weightedQBernsteinReal α k n q x` converges to the classical Bernstein polynomial
`(bernsteinPolynomial ℝ n k).eval x` (and in particular for `α = 1`). -/
theorem tendsto_weightedQBernsteinReal_one (α k n : ℕ) (x : ℝ) :
    Tendsto (fun q : ℝ ↦ weightedQBernsteinReal α k n q x) (𝓝 (1 : ℝ))
      (𝓝 ((bernsteinPolynomial ℝ n k).eval x)) := by
  have hlim1 : Tendsto (fun q : ℝ ↦ Real.qBracket (q ^ (α : ℝ)) x) (𝓝 (1 : ℝ)) (𝓝 x) :=
    tendsto_qBracket_rpow_one (α : ℝ) x
  have hlim2 : Tendsto (fun q : ℝ ↦ Real.qBracket (q ^ (-(α : ℝ))) (1 - x)) (𝓝 (1 : ℝ))
      (𝓝 (1 - x)) :=
    tendsto_qBracket_rpow_one (-(α : ℝ)) (1 - x)
  have hlim :
      Tendsto (fun q : ℝ ↦ weightedQBernsteinReal α k n q x) (𝓝 (1 : ℝ))
        (𝓝 ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) :=
    ((tendsto_const_nhds.mul (hlim1.pow k)).mul (hlim2.pow (n - k)))
  have h1 := weightedQBernsteinReal_one_left α k n x
  rw [weightedQBernsteinReal, Real.weightedQBernstein_def, Real.one_rpow,
    Real.one_rpow, Real.qBracket_one_left, Real.qBracket_one_left] at h1
  exact h1 ▸ hlim

/-- Punctured two-sided limit `q → 1, q ≠ 1` (`𝓝[≠] (1 : ℝ)`) of `weightedQBernsteinReal`. -/
theorem tendsto_weightedQBernsteinReal_one_nhdsNE (α k n : ℕ) (x : ℝ) :
    Tendsto (fun q : ℝ ↦ weightedQBernsteinReal α k n q x) (𝓝[≠] (1 : ℝ))
      (𝓝 ((bernsteinPolynomial ℝ n k).eval x)) :=
  (tendsto_weightedQBernsteinReal_one α k n x).mono_left nhdsWithin_le_nhds

/-- On `x : unitInterval`, the `q → 1` limit at `α = 1` recovers Mathlib's `bernstein n k x`. -/
theorem tendsto_weightedQBernsteinReal_one_unitInterval (k n : ℕ) (x : Set.Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ ↦ weightedQBernsteinReal 1 k n q (x : ℝ)) (𝓝 (1 : ℝ))
      (𝓝 (bernstein n k x)) := by
  simpa only [bernstein_apply, bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one] using
    tendsto_weightedQBernsteinReal_one 1 k n (x : ℝ)

end EqTwo

/-! ### 3. Eqs. (1.3)–(1.4): Modified $(\alpha, \beta)$-weighted $q$-Genocchi polynomials -/

section ModifiedQGenocchi

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Weight-`β` twisted fermionic $p$-adic $q$-integral reduction: for any odd prime `p ≠ 2`,
`‖q - 1‖ < 1`, `β : ℤ`, and `f : C(ℤ_[p], K)`, integrating `ξ ↦ (q ^ β)^{-ξ} * f ξ` against
$\mu_{-q^\beta}$ equals $\frac{1 + q^\beta}{2} I_{-1}(f)$. -/
theorem fermionicQIntegral_padicQPow_neg_mul_eq (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (β : ℤ) (f : C(ℤ_[p], K)) :
    PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) * f ξ,
          (PadicInt.padicQPow p (q ^ β) _).continuous.comp continuous_neg |>.mul f.continuous⟩ =
      ((1 + q ^ β) / 2) * PadicInt.fermionicIntegral p hp2 (K := K) f := by
  set qb : K := q ^ β
  have hqb : ‖qb - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq β
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  let g : C(ℤ_[p], K) :=
    ⟨fun ξ ↦ PadicInt.padicQPow p qb hqb (-ξ) * f ξ,
      (PadicInt.padicQPow p qb hqb).continuous.comp continuous_neg |>.mul f.continuous⟩
  have hsum : ∀ N : ℕ, PadicInt.fermionicQSum p qb g N =
      ((1 + qb) / (1 + qb ^ (p ^ N))) * PadicInt.fermionicSum p K f N := fun N ↦ by
    rw [PadicInt.fermionicQSum_def, PadicInt.fermionicSum_def, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    dsimp only [g, ContinuousMap.coe_mk]
    rw [smul_eq_mul, ← Int.cast_natCast ξ, ← Int.cast_neg,
      PadicInt.padicQPow_intCast, zpow_neg, zpow_natCast]
    have hqb0 : qb ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hqb
    rw [neg_eq_neg_one_mul qb, mul_pow, mul_assoc, ← mul_assoc (qb ^ ξ),
      mul_inv_cancel₀ (pow_ne_zero ξ hqb0), one_mul, smul_eq_mul]
  have hcoeff :
      Tendsto (fun N : ℕ ↦ (1 + qb) / (1 + qb ^ (p ^ N))) atTop (𝓝 ((1 + qb) / 2)) := by
    have hadd : Tendsto (fun N : ℕ ↦ (1 : K) + qb ^ (p ^ N)) atTop (𝓝 (2 : K)) := by
      simpa only [one_add_one_eq_two] using
        (tendsto_const_nhds (x := (1 : K))).add (PadicInt.tendsto_pow_pow_prime (p := p) hqb)
    exact tendsto_const_nhds.div hadd h2
  have hlim := hcoeff.mul (PadicInt.tendsto_fermionicSum hp2 (K := K) f)
  exact tendsto_nhds_unique (PadicInt.tendsto_fermionicQSum hp2 hqb g)
    (hlim.congr fun N ↦ (hsum N).symm)

end ModifiedQGenocchi

/-- Modified $q$-Genocchi polynomials with weights `α, β : ℤ`:
`modifiedQGenocchiPoly p hp2 q hq α β 0 x = 0`, and
`modifiedQGenocchiPoly p hp2 q hq α β (n + 1) x` equals
`(n + 1) * I_{-q^β}(ξ ↦ (q^β)^{-ξ} [x + ξ]_{q^α}^n)`.
Matches eq. (1.3) and eq. (1.4) of `arXiv:1201.3669v2` on `ℤ_[p]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def modifiedQGenocchiPoly (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℤ) : ℕ → ℤ_[p] → K
  | 0, _ => 0
  | n + 1, x =>
    ((n + 1 : ℕ) : K) *
      PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
        ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
            (PadicInt.padicQBracket p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) (x + ξ)) ^ n,
          ((PadicInt.padicQPow p (q ^ β) _).continuous.comp continuous_neg).mul
            (((PadicInt.padicQBracket p (q ^ α) _).continuous.comp
              (continuous_const.add continuous_id)).pow n)⟩

/-- Modified $q$-Genocchi numbers with weights `α, β : ℤ`, specialized at `x = 0`:
$g_{n,q}^{(\alpha,\beta)} = g_{n,q}^{(\alpha,\beta)}(0)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def modifiedQGenocchi (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (q : K) (hq : ‖q - 1‖ < 1) (α β : ℤ) (n : ℕ) : K :=
  modifiedQGenocchiPoly p hp2 q hq α β n 0

section ModifiedQGenocchiProps

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

@[simp, grind =]
theorem modifiedQGenocchiPoly_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α β 0 x = 0 := rfl

@[simp, grind =]
theorem modifiedQGenocchi_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ) :
    modifiedQGenocchi p hp2 q hq α β 0 = 0 := rfl

theorem modifiedQGenocchi_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ) (n : ℕ) :
    modifiedQGenocchi p hp2 q hq α β n = modifiedQGenocchiPoly p hp2 q hq α β n 0 := rfl

/-- Unfolding of `modifiedQGenocchiPoly` at `n + 1`. -/
theorem modifiedQGenocchiPoly_succ_def (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α β (n + 1) x =
      ((n + 1 : ℕ) : K) *
        PadicInt.fermionicQIntegral p hp2 (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β)
          ⟨fun ξ ↦ PadicInt.padicQPow p (q ^ β) (PadicInt.norm_zpow_sub_one_lt_one hq β) (-ξ) *
              (PadicInt.padicQBracket p (q ^ α)
                (PadicInt.norm_zpow_sub_one_lt_one hq α) (x + ξ)) ^ n,
            ((PadicInt.padicQPow p (q ^ β) _).continuous.comp continuous_neg).mul
              (((PadicInt.padicQBracket p (q ^ α) _).continuous.comp
                (continuous_const.add continuous_id)).pow n)⟩ := rfl

/-- Unweighted-measure representation of `modifiedQGenocchiPoly` at `n + 1`:
`g_{n+1,q}^{(α,β)}(x) = (n + 1) * ((1 + q^β)/2) * I_{-1}(ξ ↦ [x + ξ]_{q^α}^n)`. -/
theorem modifiedQGenocchiPoly_succ_eq_fermionicIntegral (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α β (n + 1) x =
      ((n + 1 : ℕ) : K) * ((1 + q ^ β) / 2) *
        PadicInt.fermionicIntegral p hp2 (K := K)
          ⟨fun ξ ↦ (PadicInt.padicQBracket p (q ^ α)
              (PadicInt.norm_zpow_sub_one_lt_one hq α) (x + ξ)) ^ n,
            ((PadicInt.padicQBracket p (q ^ α) _).continuous.comp
              (continuous_const.add continuous_id)).pow n⟩ := by
  let f : C(ℤ_[p], K) :=
    ⟨fun ξ ↦ (PadicInt.padicQBracket p (q ^ α)
        (PadicInt.norm_zpow_sub_one_lt_one hq α) (x + ξ)) ^ n,
      ((PadicInt.padicQBracket p (q ^ α) _).continuous.comp
        (continuous_const.add continuous_id)).pow n⟩
  rw [modifiedQGenocchiPoly_succ_def, mul_assoc]
  exact congrArg (((n + 1 : ℕ) : K) * ·) (fermionicQIntegral_padicQPow_neg_mul_eq hp2 hq β f)

/-- Base evaluation at degree `n = 1`: `g_{1,q}^{(α,β)}(x) = (1 + q ^ β) / 2 = [2]_{q^β} / 2`. -/
@[simp, grind =]
theorem modifiedQGenocchiPoly_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α β 1 x = (1 + q ^ β) / 2 := by
  rw [modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β 0 x]
  simp only [zero_add, Nat.cast_one, one_mul, pow_zero]
  change (1 + q ^ β) / 2 *
      PadicInt.fermionicIntegral p hp2 (K := K) (ContinuousMap.const ℤ_[p] (1 : K)) =
    (1 + q ^ β) / 2
  rw [PadicInt.fermionicIntegral_const, mul_one]

/-- First modified $q$-Genocchi number: `g_{1,q}^{(α,β)} = (1 + q ^ β) / 2`. -/
@[simp, grind =]
theorem modifiedQGenocchi_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (α β : ℤ) :
    modifiedQGenocchi p hp2 q hq α β 1 = (1 + q ^ β) / 2 :=
  modifiedQGenocchiPoly_one hp2 hq α β 0

/-- Continuity of `x ↦ modifiedQGenocchiPoly p hp2 q hq α β n x` on `ℤ_[p]`. -/
theorem continuous_modifiedQGenocchiPoly (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) :
    Continuous (modifiedQGenocchiPoly p hp2 q hq α β n) := by
  cases n with
  | zero => exact continuous_const
  | succ m =>
    have hc : Continuous (fun x : ℤ_[p] ↦
        (⟨fun ξ ↦ (PadicInt.padicQBracket p (q ^ α)
            (PadicInt.norm_zpow_sub_one_lt_one hq α) (x + ξ)) ^ m,
          ((PadicInt.padicQBracket p (q ^ α) _).continuous.comp
            (continuous_const.add continuous_id)).pow m⟩ : C(ℤ_[p], K))) := by
      let b : C(ℤ_[p], K) :=
        PadicInt.padicQBracket p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α)
      let f2 : C(ℤ_[p] × ℤ_[p], K) := ⟨fun z ↦ (b (z.1 + z.2)) ^ m,
        (b.continuous.comp (continuous_fst.add continuous_snd)).pow m⟩
      exact f2.curry.continuous.congr fun _ ↦ ContinuousMap.ext fun _ ↦ rfl
    refine Continuous.congr ?_ fun x ↦
      (modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β m x).symm
    exact continuous_const.mul ((PadicInt.fermionicIntegral p hp2 (K := K)).continuous.comp hc)

/-- Closed finite-sum representation of eq. (1.3) when `q ^ α ≠ 1`:
`g_{n+1,q}^{(α,β)}(x) / (n + 1) = ([2]_{q^β} / ([α]_q^n (1 - q)^n)) *
∑ l ∈ Finset.range (n + 1), (n.choose l) * (-1)^l * (q^α)^{l x} / (1 + q^{α l})`.
(When `q = 1` or `q ^ α = 1`, `[α]_q (1 - q) = 1 - q ^ α = 0`, so this explicit division formula
requires `q ^ α ≠ 1`.) -/
theorem modifiedQGenocchiPoly_succ_eq_sum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (hqa1 : q ^ α ≠ 1) (n : ℕ) (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 q hq α β (n + 1) x / ((n + 1 : ℕ) : K) =
      (qBracket (q ^ β) 2 / ((qBracket q α) ^ n * (1 - q) ^ n)) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : K) * (-1 : K) ^ l *
          (PadicInt.padicQPow p (q ^ α) (PadicInt.norm_zpow_sub_one_lt_one hq α) x) ^ l /
          (1 + (q ^ α) ^ l) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hq0 : q ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hq
  have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h1qa : 1 - q ^ α ≠ 0 := sub_ne_zero.mpr hqa1.symm
  have hden : qBracket q α * (1 - q) = 1 - q ^ α := by
    rw [mul_comm, one_sub_mul_qBracket hq0 α]
  rw [modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β n x,
    mul_assoc ((n + 1 : ℕ) : K), mul_div_cancel_left₀ _ hn0, qBracket_two]
  set u : K := q ^ α
  have hu : ‖u - 1‖ < 1 := PadicInt.norm_zpow_sub_one_lt_one hq α
  set ux : K := PadicInt.padicQPow p u hu x
  have hpow :
      (⟨fun ξ ↦ (PadicInt.padicQBracket p u hu (x + ξ)) ^ n,
        ((PadicInt.padicQBracket p u hu).continuous.comp
          (continuous_const.add continuous_id)).pow n⟩ : C(ℤ_[p], K)) =
      ∑ l ∈ Finset.range (n + 1),
        (((1 - u)⁻¹ ^ n) * (n.choose l : K) * (-1 : K) ^ l * ux ^ l) •
          PadicInt.padicQPow p (u ^ l) (by
            simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu l) := by
    ext ξ
    simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    have hbr : PadicInt.padicQBracket p u hu (x + ξ) =
        (1 - u)⁻¹ * (1 - ux * PadicInt.padicQPow p u hu ξ) := by
      refine mul_left_cancel₀ h1qa ?_
      rw [PadicInt.one_sub_mul_padicQBracket u hu (x + ξ), PadicInt.padicQPow_add u hu x ξ,
        ← mul_assoc, mul_inv_cancel₀ h1qa, one_mul]
    rw [hbr, mul_pow, sub_eq_add_neg (1 : K) (ux * PadicInt.padicQPow p u hu ξ),
      add_comm (1 : K), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [PadicInt.padicQPow_mul_exp hu l ξ, one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow,
      ← mul_pow ux (PadicInt.padicQPow p u hu ξ) l]
    ring
  rw [hpow, map_sum]
  have hterm : ∀ l ∈ Finset.range (n + 1),
      PadicInt.fermionicIntegral p hp2 (K := K)
        ((((1 - u)⁻¹ ^ n) * (n.choose l : K) * (-1 : K) ^ l * ux ^ l) •
          PadicInt.padicQPow p (u ^ l) (by
            simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu l)) =
        (((1 - u)⁻¹ ^ n) * (n.choose l : K) * (-1 : K) ^ l * ux ^ l) * (2 / (1 + u ^ l)) := by
    intro l _
    rw [map_smul, smul_eq_mul, PadicInt.fermionicIntegral_def,
      PadicInt.fermionicQIntegral_padicQPow hp2 (by simp) _]
    simp only [one_add_one_eq_two, one_mul]
  rw [Finset.sum_congr rfl hterm, inv_pow, ← mul_pow, hden, div_eq_mul_inv (1 + q ^ β) 2,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h2 : (2 : K) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
  dsimp only [u]
  field_simp [h1qa, h2]

/-- Classical specialization at $q = 1$: `g_{n,1}^{(α,β)}(x)` evaluates the classical Genocchi
polynomial `Polynomial.genocchi n` on `x : ℤ_[p]` (for `[Algebra ℚ K]`). -/
theorem modifiedQGenocchiPoly_one_left (hp2 : p ≠ 2) [Algebra ℚ K] (α β : ℤ) (n : ℕ)
    (x : ℤ_[p]) :
    modifiedQGenocchiPoly p hp2 (1 : K) (by simp) α β n x =
      Polynomial.aeval (TauCeti.padicIntAlgebraMap p K x) (Polynomial.genocchi n) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 _ α β m x, one_zpow, one_add_one_eq_two,
      div_self (norm_ne_zero_iff.mp
        (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)),
      mul_one]
    have hcont :
        (⟨fun ξ : ℤ_[p] ↦ (PadicInt.padicQBracket p ((1 : K) ^ α)
            (PadicInt.norm_zpow_sub_one_lt_one (by simp) α) (x + ξ)) ^ m,
          by fun_prop⟩ : C(ℤ_[p], K)) =
          ⟨fun y : ℤ_[p] ↦
            (TauCeti.padicIntAlgebraMap p K x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ m,
            by fun_prop⟩ := by
      ext ξ
      simp only [ContinuousMap.coe_mk, one_zpow, PadicInt.padicQBracket_one_left, map_add,
        TauCeti.padicIntAlgebraMap_apply]
    rw [hcont, PadicInt.fermionicIntegral_add_pow hp2]
    have hpoly : Polynomial.genocchi (m + 1) = (m + 1 : ℚ) • Polynomial.euler m := by
      set D : Polynomial ℚ := Polynomial.genocchi (m + 1) - (m + 1 : ℚ) • Polynomial.euler m
      have hdiff : D.comp (Polynomial.X + 1) + D = 0 := by
        have hg := Polynomial.genocchi_comp_X_add_one_add (m + 1)
        have he := Polynomial.euler_comp_X_add_one_add m
        simp only [D, Polynomial.sub_comp, Polynomial.smul_comp]
        have h1 :
            ((m + 1 : ℚ) • (Polynomial.euler m).comp (Polynomial.X + 1)) +
              (m + 1 : ℚ) • Polynomial.euler m =
            (m + 1 : ℚ) • ((Polynomial.euler m).comp (Polynomial.X + 1) + Polynomial.euler m) :=
          (smul_add _ _ _).symm
        rw [sub_add_sub_comm, hg, h1, he]
        simp only [Nat.add_sub_cancel, Polynomial.smul_eq_C_mul, ← Polynomial.C_eq_natCast,
          Nat.cast_add, Nat.cast_one, map_add, map_one]
        ring
      refine sub_eq_zero.mp ?_
      by_contra hD
      have hcoeff := congrArg (fun P : Polynomial ℚ ↦ P.coeff D.natDegree) hdiff
      have hdegc : (D.comp (Polynomial.X + 1)).natDegree = D.natDegree := by
        simp [Polynomial.natDegree_comp]
      have hlcX : (Polynomial.X + (1 : Polynomial ℚ)).leadingCoeff = 1 := by
        simpa using Polynomial.leadingCoeff_X_add_C (1 : ℚ)
      have hlcc : (D.comp (Polynomial.X + 1)).leadingCoeff = D.leadingCoeff := by
        simp [Polynomial.leadingCoeff_comp, hlcX]
      have hlc1 : (D.comp (Polynomial.X + 1)).coeff D.natDegree = D.leadingCoeff := by
        rw [← hdegc, Polynomial.coeff_natDegree, hlcc]
      rw [Polynomial.coeff_add, hlc1, Polynomial.coeff_natDegree, Polynomial.coeff_zero,
        ← two_mul] at hcoeff
      have hlc0 : D.leadingCoeff = 0 := (mul_eq_zero.mp hcoeff).resolve_left (by norm_num)
      exact hD (Polynomial.leadingCoeff_eq_zero.mp hlc0)
    have haev := congrArg (Polynomial.aeval (TauCeti.padicIntAlgebraMap p K x)) hpoly
    rw [map_smul, Algebra.smul_def, map_add, map_natCast, map_one] at haev
    exact_mod_cast haev.symm

/-- Equation (1.4) of `arXiv:1201.3669v2`: `g_{0,q}^{(α,β)} = 0` and
`g_{n,q}^{(α,β)}(1) + g_{n,q}^{(α,β)} = if n = 1 then [2]_{q^β} else 0` for all `n : ℕ`. -/
theorem modifiedQGenocchiPoly_one_add_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    (α β : ℤ) (n : ℕ) :
    modifiedQGenocchiPoly p hp2 q hq α β n 1 + modifiedQGenocchi p hp2 q hq α β n =
      if n = 1 then qBracket (q ^ β) 2 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [modifiedQGenocchi_def, modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β m 1,
      modifiedQGenocchiPoly_succ_eq_fermionicIntegral hp2 hq α β m 0, ← mul_add]
    let f : C(ℤ_[p], K) :=
      ⟨fun ξ ↦ (PadicInt.padicQBracket p (q ^ α)
          (PadicInt.norm_zpow_sub_one_lt_one hq α) ξ) ^ m,
        ((PadicInt.padicQBracket p (q ^ α) _).continuous).pow m⟩
    have hcomp : f.comp ⟨fun ξ ↦ ξ + 1, by fun_prop⟩ =
        ⟨fun ξ ↦ (PadicInt.padicQBracket p (q ^ α)
            (PadicInt.norm_zpow_sub_one_lt_one hq α) (1 + ξ)) ^ m,
          ((PadicInt.padicQBracket p (q ^ α) _).continuous.comp
            (continuous_const.add continuous_id)).pow m⟩ := by
      ext ξ; simp [f, add_comm]
    have h0 :
        (⟨fun ξ ↦ (PadicInt.padicQBracket p (q ^ α)
            (PadicInt.norm_zpow_sub_one_lt_one hq α) (0 + ξ)) ^ m,
          ((PadicInt.padicQBracket p (q ^ α) _).continuous.comp
            (continuous_const.add continuous_id)).pow m⟩ : C(ℤ_[p], K)) = f := by
      ext ξ; simp [f]
    rw [← hcomp, h0, PadicInt.fermionicIntegral_shift_add hp2 f]
    have hf0 : f 0 = if m = 0 then (1 : K) else 0 := by
      cases m <;> simp [f]
    have h2 : (2 : K) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two hp2]; exact one_ne_zero)
    rw [hf0]
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [↓reduceIte, zero_add, Nat.cast_one, one_mul, smul_eq_mul, mul_one, qBracket_two]
      field_simp [h2]
    · simp [hm]

end ModifiedQGenocchiProps

end Papers.arxiv_1201_3669
