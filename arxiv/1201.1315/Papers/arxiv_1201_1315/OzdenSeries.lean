module

/- Source paper attribution (adapted work):
   Adapted from: Serkan Araci, Mehmet Acikgoz, Kyoung-Ho Park, and Hassan Jolany,
   "A unification of the multiple twisted Euler and Genocchi numbers and polynomials
   associated with p-adic q-integral on Z_p at q=-1", arXiv:1201.1315 (v1),
   https://arxiv.org/abs/1201.1315 (Bull. Malays. Math. Sci. Soc. 37(2) (2014) 543-554).
   Copyright (c) 2012 the authors, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (Sections 5-6, Disclaimer of Warranties and Limitation on Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi

/-!
# Formal Generating Series, Polynomials, and Numbers for the Ozden Unification

This module develops the field-polymorphic formal exponential generating power series, polynomials,
and numbers of the single, twisted, and multiple twisted Ozden families over any
characteristic-zero field `K`, following `main.tex`
(`arXiv:1201.1315v1`). Working over an arbitrary `[Field K] [CharZero K]` allows both the complex
analytic / zeta specialization (`ℂ`) and the $p$-adic fermionic integral specializations (`ℚ_[p]`,
`ℂ_[p]`, and complete ultrametric extensions `K / ℚ_[p]`) to share the exact same algebraic
definitions and identities without duplication.

## Main declarations

- Generating kernels and generating series:
  `bernoulliDenomSeries`, `ozdenReducedSeries`,
  `ozdenFactorSeries`, `multiTwistedOzdenGenSeries`,
  `ozdenGenSeries`, `twistedOzdenGenSeries`.
- Polynomial evaluations, numbers, and polynomials:
  `multiTwistedOzdenPolyVal`, `multiTwistedOzdenNumber`,
  `multiTwistedOzdenPoly`, `ozdenPolyVal`,
  `ozdenNumber`, `ozdenPoly`,
  `twistedOzdenPolyVal`, `twistedOzdenNumber`,
  `twistedOzdenPoly`.
- Clearing identities, vanishing, leading values, and field-homomorphism preservation:
  `mul_ozdenFactorSeries`, `eq_ozdenFactorSeries_of_mul_eq`,
  `pow_mul_multiTwistedOzdenGenSeries`,
  `multiTwistedOzdenPolyVal_eq_zero_of_lt`,
  `multiTwistedOzdenPolyVal_mul_self`,
  `map_ozdenFactorSeries`, `map_multiTwistedOzdenPolyVal`.
- Classical specializations (Euler, Genocchi, and Bernoulli polynomials and numbers):
  `ozdenGenSeries_euler`, `ozdenPolyVal_euler`,
  `ozdenNumber_euler`, `ozdenGenSeries_genocchi`,
  `ozdenPolyVal_genocchi`, `ozdenNumber_genocchi`,
  `ozdenGenSeries_bernoulli`, `ozdenPolyVal_bernoulli`,
  `ozdenNumber_bernoulli`.

## Source correspondence

- `main.tex` (`arXiv:1201.1315v1`):
  - Definition 1 (`Eq. (1.4)`) and $x = 0$ specialization (lines 398–453):
    `ozdenGenSeries`, `ozdenPolyVal`, `ozdenNumber`,
    `ozdenPoly`, `ozdenPolyVal_zero_x`,
    `eval_ozdenPoly`.
  - Section 2 (`Eqs. (2.3)–(2.6)`), Remarks 1–3, and Section 3 (`Eq. (3.1)`):
    `ozdenFactorSeries`, `multiTwistedOzdenGenSeries`,
    `multiTwistedOzdenPolyVal`, `multiTwistedOzdenNumber`,
    `multiTwistedOzdenPoly`, `twistedOzdenNumber`,
    `multiTwistedOzdenNumber_one_h`,
    `multiTwistedOzdenGenSeries_one_w`,
    `multiTwistedOzdenNumber_one_h_one_w`.

## Formalization notes

None (see `OzdenIdentities.lean` for Section 1 and Section 2 algebraic statement discrepancies).
-/

public section

open Finset
open PowerSeries (C X coeff constantCoeff exp mk rescale)
open scoped Polynomial PowerSeries

namespace Papers.arxiv_1201_1315

/-! ### Internal and shared formal power-series helpers -/

private lemma eq_of_mul_isUnit_constantCoeff {R : Type*} [CommRing R] {φ f g : R⟦X⟧}
    {u : Rˣ} (hφ : constantCoeff φ = ↑u) (h : φ * f = φ * g) : f = g := by
  calc f = φ.invOfUnit u * (φ * f) := by
        rw [← mul_assoc, PowerSeries.invOfUnit_mul φ u hφ, one_mul]
    _ = φ.invOfUnit u * (φ * g) := by rw [h]
    _ = g := by rw [← mul_assoc, PowerSeries.invOfUnit_mul φ u hφ, one_mul]

private lemma map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (φ : R⟦X⟧) (u : Rˣ) (hφ : constantCoeff φ = ↑u) :
    PowerSeries.map f (φ.invOfUnit u) =
      (PowerSeries.map f φ).invOfUnit (Units.map f.toMonoidHom u) := by
  have hc : constantCoeff (PowerSeries.map f φ) = ↑(Units.map f.toMonoidHom u) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ]; rfl
  refine eq_of_mul_isUnit_constantCoeff hc ?_
  rw [← map_mul, PowerSeries.mul_invOfUnit φ u hφ, map_one,
    PowerSeries.mul_invOfUnit _ (Units.map f.toMonoidHom u) hc]

private lemma rescale_C_apply {R : Type*} [CommRing R] (a c : R) : rescale a (C c) = C c := by
  ext n; cases n <;> simp

section FieldHelpers

variable {K : Type*} [Field K] [CharZero K]

private lemma factorial_ne_zero_cast (n : ℕ) : (n.factorial : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

private lemma choose_ne_zero_cast {n k : ℕ} (hkn : k ≤ n) : (n.choose k : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'

private lemma map_rescale_exp {L : Type*} [Field L] [CharZero L] (f : K →+* L) (a : K) :
    PowerSeries.map f (rescale a (exp K)) = rescale (f a) (exp L) := by
  ext m
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, PowerSeries.coeff_exp, map_mul, map_pow, RingHom.map_rat_algebraMap]

/-- Exponential generating coefficient formula for `F * rescale x (exp K)`:
`n! * coeff n (F * exp(x X)) = ∑ m ≤ n, choose n m * (m! * coeff m F) * x^(n - m)`. -/
theorem fact_coeff_mul_rescale_exp (F : K⟦X⟧) (x : K) (n : ℕ) :
    (n.factorial : K) * coeff n (F * rescale x (exp K)) =
      ∑ m ∈ range (n + 1), (n.choose m : K) * ((m.factorial : K) * coeff m F) * x ^ (n - m) := by
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.le_of_lt_succ (mem_range.mp hm)
  have hchoose : (n.choose m : K) * (m.factorial : K) * ((n - m).factorial : K) =
      (n.factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  dsimp only
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast, ← hchoose]
  field_simp [factorial_ne_zero_cast (K := K) m, factorial_ne_zero_cast (K := K) (n - m)]

/-- Factorial cancellation identity `(n + m)! / (m! * (n + m).choose m) = n!` in a
characteristic-zero field `K`. -/
theorem fact_div_fact_mul_choose (n m : ℕ) :
    ((n + m).factorial : K) / ((m.factorial : K) * ((n + m).choose m : K)) =
      (n.factorial : K) := by
  have hc : ((n + m).choose m : K) * (m.factorial : K) * (n.factorial : K) =
      ((n + m).factorial : K) := by
    simpa [Nat.add_sub_cancel] using
      (mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m n) :
        ((n + m).choose m : K) * (m.factorial : K) * ((n + m - m).factorial : K) =
          ((n + m).factorial : K))
  rw [div_eq_iff (mul_ne_zero (factorial_ne_zero_cast m)
      (choose_ne_zero_cast (Nat.le_add_left m n))), ← hc]
  ring

end FieldHelpers

/-! ### Bernoulli denominator series `(exp X - 1) / X` -/

section BernoulliDenom

variable {K : Type*} [Field K]

variable (K) in
/-- Formal power series
$\frac{\exp(X) - 1}{X} = \sum_{m=0}^\infty \frac{X^m}{(m + 1)!} \in K\llbracket X \rrbracket$,
which has constant coefficient $1$ and resolves the removable singularity of the Ozden generating
factor when $w B = A$ and $k \ge 1$. -/
@[expose] noncomputable def bernoulliDenomSeries : K⟦X⟧ := mk fun m ↦ (((m + 1).factorial : K))⁻¹

/-- Explicit power-series definition of `bernoulliDenomSeries`. -/
theorem bernoulliDenomSeries_def :
    bernoulliDenomSeries K = mk fun m ↦ (((m + 1).factorial : K))⁻¹ := rfl

@[simp, grind =]
theorem coeff_bernoulliDenomSeries (m : ℕ) :
    coeff m (bernoulliDenomSeries K) = (((m + 1).factorial : K))⁻¹ :=
  PowerSeries.coeff_mk m _

@[simp, grind =]
theorem constantCoeff_bernoulliDenomSeries :
    constantCoeff (bernoulliDenomSeries K) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bernoulliDenomSeries, zero_add,
    Nat.factorial_one, Nat.cast_one, inv_one]

@[simp, grind =]
theorem map_bernoulliDenomSeries {L : Type*} [Field L] (f : K →+* L) :
    PowerSeries.map f (bernoulliDenomSeries K) = bernoulliDenomSeries L := by
  ext m
  rw [PowerSeries.coeff_map, coeff_bernoulliDenomSeries, coeff_bernoulliDenomSeries,
    map_inv₀, map_natCast]

end BernoulliDenom

section BernoulliDenomCharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Fundamental factorization $\exp(X) - 1 = X \cdot \mathrm{bernoulliDenomSeries}(K)$. -/
theorem X_mul_bernoulliDenomSeries : (X : K⟦X⟧) * bernoulliDenomSeries K = exp K - 1 := by
  ext n; cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_bernoulliDenomSeries, map_sub, PowerSeries.coeff_exp,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero, one_div, map_inv₀,
      map_natCast]

/-- Inverting `bernoulliDenomSeries K` yields `bernoulliPowerSeries K`. -/
theorem invOfUnit_bernoulliDenomSeries_eq_bernoulliPowerSeries :
    (bernoulliDenomSeries K).invOfUnit 1 = bernoulliPowerSeries K := by
  apply PowerSeries.X_mul_cancel
  have h1 : (X : K⟦X⟧) * (bernoulliDenomSeries K).invOfUnit 1 * bernoulliDenomSeries K = X := by
    rw [mul_assoc, PowerSeries.invOfUnit_mul _ 1 constantCoeff_bernoulliDenomSeries, mul_one]
  have h2 : bernoulliPowerSeries K * ((X : K⟦X⟧) * bernoulliDenomSeries K) = X := by
    rw [X_mul_bernoulliDenomSeries, bernoulliPowerSeries_mul_exp_sub_one]
  refine eq_of_mul_isUnit_constantCoeff (u := 1) constantCoeff_bernoulliDenomSeries ?_
  calc bernoulliDenomSeries K * (X * (bernoulliDenomSeries K).invOfUnit 1)
      = X * (bernoulliDenomSeries K).invOfUnit 1 * bernoulliDenomSeries K := by ring
    _ = X := h1
    _ = bernoulliPowerSeries K * (X * bernoulliDenomSeries K) := h2.symm
    _ = bernoulliDenomSeries K * (X * bernoulliPowerSeries K) := by ring

end BernoulliDenomCharZero

/-! ### Single & multiple twisted Ozden formal generating series, polynomials, and numbers -/

section OzdenSeries

variable {K : Type*} [Field K] [CharZero K]

/-- Reduced Ozden formal power series: $\frac{2 \cdot 2^{-k}}{w B \exp(X) - A}$ when $w B \ne A$,
and $A^{-1} \cdot 2 \cdot 2^{-k} \cdot (\mathrm{bernoulliDenomSeries}(K))^{-1}$ when $w B = A$. -/
@[expose] noncomputable def ozdenReducedSeries (w : K) (k : ℕ) (A B : K) : K⟦X⟧ := by
  classical
  exact if h : w * B = A then
    C (A⁻¹ * 2 * (2 : K)⁻¹ ^ k) * (bernoulliDenomSeries K).invOfUnit 1
  else
    C (2 * (2 : K)⁻¹ ^ k) *
      (C (w * B) * exp K - C A).invOfUnit (Units.mk0 (w * B - A) (sub_ne_zero.mpr h))

/-- Explicit conditional formula for `ozdenReducedSeries`. -/
theorem ozdenReducedSeries_def [DecidableEq K] (w : K) (k : ℕ) (A B : K) :
    ozdenReducedSeries w k A B =
      if h : w * B = A then
        C (A⁻¹ * 2 * (2 : K)⁻¹ ^ k) * (bernoulliDenomSeries K).invOfUnit 1
      else
        C (2 * (2 : K)⁻¹ ^ k) *
          (C (w * B) * exp K - C A).invOfUnit (Units.mk0 (w * B - A) (sub_ne_zero.mpr h)) := by
  rw [ozdenReducedSeries]; congr

/-- Evaluation of `ozdenReducedSeries` in the non-singular case $w B \ne A$. -/
theorem ozdenReducedSeries_of_ne {w : K} (k : ℕ) {A B : K} (h : w * B ≠ A) :
    ozdenReducedSeries w k A B =
      C (2 * (2 : K)⁻¹ ^ k) *
        (C (w * B) * exp K - C A).invOfUnit (Units.mk0 (w * B - A) (sub_ne_zero.mpr h)) := by
  classical rw [ozdenReducedSeries_def, dite_eq_right_of_eq_false (eq_false h)]

/-- Evaluation of `ozdenReducedSeries` in the Bernoulli-type case $w B = A$. -/
theorem ozdenReducedSeries_of_eq {w : K} (k : ℕ) {A B : K} (h : w * B = A) :
    ozdenReducedSeries w k A B =
      C (A⁻¹ * 2 * (2 : K)⁻¹ ^ k) * (bernoulliDenomSeries K).invOfUnit 1 := by
  classical rw [ozdenReducedSeries_def, dite_eq_left_of_eq_true (eq_true h)]

@[simp, grind =]
theorem constantCoeff_ozdenReducedSeries_of_ne {w : K} (k : ℕ) {A B : K} (h : w * B ≠ A) :
    constantCoeff (ozdenReducedSeries w k A B) = 2 * (2 : K)⁻¹ ^ k / (w * B - A) := by
  set D : K⟦X⟧ := C (w * B) * exp K - C A
  have hc : constantCoeff D = ↑(Units.mk0 (w * B - A) (sub_ne_zero.mpr h)) := by simp [D]
  have hinv := congr_arg constantCoeff
    (PowerSeries.mul_invOfUnit D (Units.mk0 (w * B - A) (sub_ne_zero.mpr h)) hc)
  have hD : constantCoeff D = w * B - A := by simp [D]
  rw [map_mul, hD, map_one] at hinv
  rw [ozdenReducedSeries_of_ne k h, map_mul, PowerSeries.constantCoeff_C, div_eq_mul_inv]
  congr 1; exact eq_inv_of_mul_eq_one_right hinv

/-- Unified Ozden generating factor
$\frac{2 (X / 2)^k}{w B \exp(X) - A} \in K\llbracket X \rrbracket$,
handling both the non-singular case $w B \ne A$ (for all $k \ge 0$) and the Bernoulli-type
removable singularity $w B = A$ with $k \ge 1$. -/
@[expose] noncomputable def ozdenFactorSeries (w : K) (k : ℕ) (A B : K) : K⟦X⟧ := by
  classical
  exact if w * B = A then
    if k = 0 then 0 else X ^ (k - 1) * ozdenReducedSeries w k A B
  else
    X ^ k * ozdenReducedSeries w k A B

/-- Explicit conditional formula for `ozdenFactorSeries`. -/
theorem ozdenFactorSeries_def [DecidableEq K] (w : K) (k : ℕ) (A B : K) :
    ozdenFactorSeries w k A B =
      if w * B = A then
        if k = 0 then 0 else X ^ (k - 1) * ozdenReducedSeries w k A B
      else
        X ^ k * ozdenReducedSeries w k A B := by
  rw [ozdenFactorSeries]; congr

/-- When $w B \ne A$, `ozdenFactorSeries w k A B` factors as
$X^k \cdot \mathrm{ozdenReducedSeries}$. -/
theorem ozdenFactorSeries_of_ne {w : K} (k : ℕ) {A B : K} (h : w * B ≠ A) :
    ozdenFactorSeries w k A B = X ^ k * ozdenReducedSeries w k A B := by
  classical rw [ozdenFactorSeries_def, ite_eq_right h]

/-- When $w B = A$ and $1 \le k$, `ozdenFactorSeries w k A B` resolves the simple pole via
$X^{k - 1} \cdot \mathrm{ozdenReducedSeries}$. -/
theorem ozdenFactorSeries_of_eq {w : K} {k : ℕ} {A B : K} (h : w * B = A) (hk : 1 ≤ k) :
    ozdenFactorSeries w k A B = X ^ (k - 1) * ozdenReducedSeries w k A B := by
  classical rw [ozdenFactorSeries_def, ite_eq_left h, ite_eq_right (by omega)]

/-- At the singular parameter $w B = A$ with $k = 0$, `ozdenFactorSeries` evaluates to $0$. -/
theorem ozdenFactorSeries_zero_of_eq {w : K} {A B : K} (h : w * B = A) :
    ozdenFactorSeries w 0 A B = 0 := by
  classical rw [ozdenFactorSeries_def, ite_eq_left h, ite_eq_left rfl]

/-- Absorbing the twist parameter `w` into `B` leaves `ozdenFactorSeries` unchanged. -/
theorem ozdenFactorSeries_eq_one_twist (w : K) (k : ℕ) (A B : K) :
    ozdenFactorSeries w k A B = ozdenFactorSeries 1 k A (w * B) := by
  classical
  have hr : ozdenReducedSeries w k A B = ozdenReducedSeries 1 k A (w * B) := by
    by_cases h : w * B = A
    · rw [ozdenReducedSeries_of_eq k h, ozdenReducedSeries_of_eq k (by simpa using h)]
    · rw [ozdenReducedSeries_of_ne k h, ozdenReducedSeries_of_ne k (by simpa using h)]
      congr 2 <;> simp
  rw [ozdenFactorSeries_def, ozdenFactorSeries_def, one_mul, hr]

/-- Exact algebraic clearing identity for `ozdenFactorSeries`:
$(w B \exp(X) - A) \cdot \mathrm{ozdenFactorSeries}(w, k, A, B) = 2 \cdot 2^{-k} X^k$
whenever $w B \ne A$ or $(1 \le k \land A \ne 0)$. -/
theorem mul_ozdenFactorSeries {w : K} {k : ℕ} {A B : K}
    (h : w * B ≠ A ∨ (1 ≤ k ∧ A ≠ 0)) :
    (C (w * B) * exp K - C A) * ozdenFactorSeries w k A B = C (2 * (2 : K)⁻¹ ^ k) * X ^ k := by
  by_cases hne : w * B ≠ A
  · set u := Units.mk0 (w * B - A) (sub_ne_zero.mpr hne)
    have hc : constantCoeff (C (w * B) * exp K - C A) = ↑u := by simp [u]
    rw [ozdenFactorSeries_of_ne k hne, ozdenReducedSeries_of_ne k hne]
    calc (C (w * B) * exp K - C A) *
            (X ^ k * (C (2 * (2 : K)⁻¹ ^ k) * (C (w * B) * exp K - C A).invOfUnit u))
        = C (2 * (2 : K)⁻¹ ^ k) * X ^ k *
            ((C (w * B) * exp K - C A) * (C (w * B) * exp K - C A).invOfUnit u) := by ring
      _ = C (2 * (2 : K)⁻¹ ^ k) * X ^ k := by rw [PowerSeries.mul_invOfUnit _ _ hc, mul_one]
  · push Not at hne
    rcases h with hlt | ⟨hk, hA⟩
    · exact absurd hne hlt
    · rw [ozdenFactorSeries_of_eq hne hk, ozdenReducedSeries_of_eq k hne, hne]
      have hsub : C A * exp K - C A = C A * (X * bernoulliDenomSeries K) := by
        rw [X_mul_bernoulliDenomSeries, mul_sub, mul_one]
      have hpow : (X : K⟦X⟧) * X ^ (k - 1) = X ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
      have hCA : C A * C (A⁻¹ * 2 * (2 : K)⁻¹ ^ k) = C (2 * (2 : K)⁻¹ ^ k) := by
        rw [← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
      calc (C A * exp K - C A) *
              (X ^ (k - 1) * (C (A⁻¹ * 2 * (2 : K)⁻¹ ^ k) * (bernoulliDenomSeries K).invOfUnit 1))
          = (C A * C (A⁻¹ * 2 * (2 : K)⁻¹ ^ k)) * (X * X ^ (k - 1)) *
              (bernoulliDenomSeries K * (bernoulliDenomSeries K).invOfUnit 1) := by rw [hsub]; ring
        _ = C (2 * (2 : K)⁻¹ ^ k) * X ^ k := by
              rw [hCA, hpow,
                PowerSeries.mul_invOfUnit _ 1 constantCoeff_bernoulliDenomSeries, mul_one]

/-- Uniqueness of `ozdenFactorSeries` from its clearing equation: any formal power series $F$
satisfying $(w B \exp(X) - A) \cdot F = 2 \cdot 2^{-k} X^k$ under
$w B \ne A \lor (1 \le k \land A \ne 0)$ must equal `ozdenFactorSeries w k A B`. -/
theorem eq_ozdenFactorSeries_of_mul_eq {w : K} {k : ℕ} {A B : K}
    (h : w * B ≠ A ∨ (1 ≤ k ∧ A ≠ 0)) {F : K⟦X⟧}
    (hF : (C (w * B) * exp K - C A) * F = C (2 * (2 : K)⁻¹ ^ k) * X ^ k) :
    F = ozdenFactorSeries w k A B := by
  have heq := hF.trans (mul_ozdenFactorSeries h).symm
  by_cases hne : w * B ≠ A
  · exact eq_of_mul_isUnit_constantCoeff
      (u := Units.mk0 (w * B - A) (sub_ne_zero.mpr hne)) (by simp) heq
  · push Not at hne
    rcases h with hlt | ⟨_, hA⟩
    · exact absurd hne hlt
    · rw [hne, show C A * exp K - C A = C A * (X * bernoulliDenomSeries K) by
        rw [X_mul_bernoulliDenomSeries, mul_sub, mul_one]] at heq
      have heq1 : X * (bernoulliDenomSeries K * F) =
          X * (bernoulliDenomSeries K * ozdenFactorSeries w k A B) :=
        eq_of_mul_isUnit_constantCoeff (u := Units.mk0 A hA) (φ := C A) (by simp)
          (by simpa [mul_assoc] using heq)
      exact eq_of_mul_isUnit_constantCoeff (u := 1) constantCoeff_bernoulliDenomSeries
        (PowerSeries.X_mul_cancel heq1)

/-- Field homomorphisms preserve `ozdenFactorSeries`. -/
@[simp, grind =]
theorem map_ozdenFactorSeries {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (w : K) (k : ℕ) (A B : K) :
    PowerSeries.map f (ozdenFactorSeries w k A B) =
      ozdenFactorSeries (f w) k (f A) (f B) := by
  have hred : PowerSeries.map f (ozdenReducedSeries w k A B) =
      ozdenReducedSeries (f w) k (f A) (f B) := by
    by_cases h : w * B = A
    · have hf : f w * f B = f A := by rw [← map_mul, h]
      have hC : PowerSeries.map f (C (A⁻¹ * 2 * (2 : K)⁻¹ ^ k)) =
          C ((f A)⁻¹ * 2 * (2 : L)⁻¹ ^ k) := by
        rw [PowerSeries.map_C]
        exact congr_arg C (by simp [map_ofNat f 2])
      have hu1 : Units.map f.toMonoidHom (1 : Kˣ) = (1 : Lˣ) := map_one _
      rw [ozdenReducedSeries_of_eq k h, ozdenReducedSeries_of_eq k hf, map_mul, hC,
        map_invOfUnit f (bernoulliDenomSeries K) 1 constantCoeff_bernoulliDenomSeries,
        map_bernoulliDenomSeries, hu1]
    · have hf : f w * f B ≠ f A := fun heq ↦ h (f.injective (by simpa [map_mul] using heq))
      have hc : constantCoeff (C (w * B) * exp K - C A) =
          ↑(Units.mk0 (w * B - A) (sub_ne_zero.mpr h)) := by simp
      have hC : PowerSeries.map f (C (2 * (2 : K)⁻¹ ^ k)) = C (2 * (2 : L)⁻¹ ^ k) := by
        rw [PowerSeries.map_C]
        exact congr_arg C (by simp [map_ofNat f 2])
      have hmap_denom : PowerSeries.map f (C (w * B) * exp K - C A) =
          C (f w * f B) * exp L - C (f A) := by
        rw [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_exp, map_mul]
      have hu : Units.map f.toMonoidHom (Units.mk0 (w * B - A) (sub_ne_zero.mpr h)) =
          Units.mk0 (f w * f B - f A) (sub_ne_zero.mpr hf) := by ext; simp
      rw [ozdenReducedSeries_of_ne k h, ozdenReducedSeries_of_ne k hf, map_mul, hC,
        map_invOfUnit f _ _ hc, hmap_denom, hu]
  by_cases h : w * B = A
  · have hf : f w * f B = f A := by rw [← map_mul, h]
    cases k with
    | zero => rw [ozdenFactorSeries_zero_of_eq h, ozdenFactorSeries_zero_of_eq hf, map_zero]
    | succ m =>
      rw [ozdenFactorSeries_of_eq h (Nat.succ_pos m), ozdenFactorSeries_of_eq hf (Nat.succ_pos m),
        map_mul, map_pow, PowerSeries.map_X, hred]
  · have hf : f w * f B ≠ f A := fun heq ↦ h (f.injective (by simpa [map_mul] using heq))
    rw [ozdenFactorSeries_of_ne k h, ozdenFactorSeries_of_ne k hf, map_mul, map_pow,
      PowerSeries.map_X, hred]

/-- Formal exponential generating series
$\left(\frac{2 (X / 2)^k}{w B \exp(X) - A}\right)^h \exp(x X) \in K\llbracket X \rrbracket$
of the multiple twisted Ozden polynomials of order $h$. -/
@[expose]
noncomputable def multiTwistedOzdenGenSeries (h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) : K⟦X⟧ :=
  ozdenFactorSeries w k A B ^ h * rescale x (exp K)

/-- Definitional formula for `multiTwistedOzdenGenSeries`. -/
theorem multiTwistedOzdenGenSeries_def (h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenGenSeries h w x k A B =
      ozdenFactorSeries w k A B ^ h * rescale x (exp K) := rfl

@[simp, grind =]
theorem multiTwistedOzdenGenSeries_zero_x (h : ℕ) (w : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenGenSeries h w 0 k A B = ozdenFactorSeries w k A B ^ h := by
  rw [multiTwistedOzdenGenSeries_def, PowerSeries.rescale_zero, RingHom.comp_apply,
    PowerSeries.constantCoeff_exp, map_one, mul_one]

/-- Exponential shift factorization
$\mathcal{F}^{(h)}(x; X) = \mathcal{F}^{(h)}(0; X) \exp(x X)$. -/
theorem multiTwistedOzdenGenSeries_eq_zero_mul_rescale_exp (h : ℕ) (w : K) (x : K) (k : ℕ)
    (A B : K) :
    multiTwistedOzdenGenSeries h w x k A B =
      multiTwistedOzdenGenSeries h w 0 k A B * rescale x (exp K) := by
  rw [multiTwistedOzdenGenSeries_zero_x, multiTwistedOzdenGenSeries_def]

/-- Cleared-denominator identity for `multiTwistedOzdenGenSeries` of order $h$. -/
theorem pow_mul_multiTwistedOzdenGenSeries (h : ℕ) {w : K} (x : K) {k : ℕ} {A B : K}
    (hc : w * B ≠ A ∨ (1 ≤ k ∧ A ≠ 0)) :
    (C (w * B) * exp K - C A) ^ h * multiTwistedOzdenGenSeries h w x k A B =
      C ((2 * (2 : K)⁻¹ ^ k) ^ h) * X ^ (k * h) * rescale x (exp K) := by
  rw [multiTwistedOzdenGenSeries_def, ← mul_assoc, ← mul_pow, mul_ozdenFactorSeries hc,
    mul_pow, ← map_pow, ← pow_mul]

@[simp, grind =]
theorem map_multiTwistedOzdenGenSeries {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (h : ℕ) (w x : K) (k : ℕ) (A B : K) :
    PowerSeries.map f (multiTwistedOzdenGenSeries h w x k A B) =
      multiTwistedOzdenGenSeries h (f w) (f x) k (f A) (f B) := by
  rw [multiTwistedOzdenGenSeries_def, multiTwistedOzdenGenSeries_def, map_mul, map_pow,
    map_ozdenFactorSeries, map_rescale_exp]

/-- Pointwise evaluation $y_{n,w,\beta}^{(h)}(x : k, a, b) = n! \cdot [X^n] \mathcal{F}^{(h)}(x; X)$
of the multiple twisted Ozden polynomial at $x \in K$ (with $A = a^b$, $B = \beta^b$). -/
@[expose]
noncomputable def multiTwistedOzdenPolyVal (n h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) : K :=
  (n.factorial : K) * coeff n (multiTwistedOzdenGenSeries h w x k A B)

/-- Definitional formula for `multiTwistedOzdenPolyVal`. -/
theorem multiTwistedOzdenPolyVal_def (n h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenPolyVal n h w x k A B =
      (n.factorial : K) * coeff n (multiTwistedOzdenGenSeries h w x k A B) := rfl

@[simp, grind =]
theorem coeff_multiTwistedOzdenGenSeries (n h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    coeff n (multiTwistedOzdenGenSeries h w x k A B) =
      multiTwistedOzdenPolyVal n h w x k A B / (n.factorial : K) := by
  rw [multiTwistedOzdenPolyVal_def, mul_div_cancel_left₀ _ (factorial_ne_zero_cast n)]

/-- Multiple twisted Ozden number $y_{n,w,\beta}^{(h)}(k, a, b)$ (evaluation at $x = 0$). -/
@[expose] noncomputable def multiTwistedOzdenNumber (n h : ℕ) (w : K) (k : ℕ) (A B : K) : K :=
  multiTwistedOzdenPolyVal n h w 0 k A B

/-- Definitional formula for `multiTwistedOzdenNumber`. -/
theorem multiTwistedOzdenNumber_def (n h : ℕ) (w : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenNumber n h w k A B = multiTwistedOzdenPolyVal n h w 0 k A B := rfl

@[simp, grind =]
theorem multiTwistedOzdenPolyVal_zero_x (n h : ℕ) (w : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenPolyVal n h w 0 k A B = multiTwistedOzdenNumber n h w k A B := rfl

/-- Binomial expansion of `multiTwistedOzdenPolyVal` in powers of $x$. -/
theorem multiTwistedOzdenPolyVal_eq_sum (n h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenPolyVal n h w x k A B =
      ∑ m ∈ range (n + 1),
        (n.choose m : K) * multiTwistedOzdenNumber m h w k A B * x ^ (n - m) := by
  rw [multiTwistedOzdenPolyVal_def, multiTwistedOzdenGenSeries_eq_zero_mul_rescale_exp,
    fact_coeff_mul_rescale_exp]; rfl

/-- Genuine polynomial $y_{n,w,\beta}^{(h)}(X : k, a, b) \in K[X]$ of the multiple twisted Ozden
family. -/
@[expose] noncomputable def multiTwistedOzdenPoly (n h : ℕ) (w : K) (k : ℕ) (A B : K) : K[X] :=
  ∑ m ∈ range (n + 1),
    Polynomial.C ((n.choose m : K) * multiTwistedOzdenNumber m h w k A B) * Polynomial.X ^ (n - m)

/-- Definitional formula for `multiTwistedOzdenPoly`. -/
theorem multiTwistedOzdenPoly_def (n h : ℕ) (w : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenPoly n h w k A B =
      ∑ m ∈ range (n + 1),
        Polynomial.C ((n.choose m : K) * multiTwistedOzdenNumber m h w k A B) *
          Polynomial.X ^ (n - m) := rfl

@[simp, grind =]
theorem eval_multiTwistedOzdenPoly (n h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    (multiTwistedOzdenPoly n h w k A B).eval x = multiTwistedOzdenPolyVal n h w x k A B := by
  rw [multiTwistedOzdenPoly_def, multiTwistedOzdenPolyVal_eq_sum, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun m _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Field homomorphisms preserve `multiTwistedOzdenPolyVal`. -/
@[simp, grind =]
theorem map_multiTwistedOzdenPolyVal {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (n h : ℕ) (w x : K) (k : ℕ) (A B : K) :
    f (multiTwistedOzdenPolyVal n h w x k A B) =
      multiTwistedOzdenPolyVal n h (f w) (f x) k (f A) (f B) := by
  have hc := congr_arg (coeff n) (map_multiTwistedOzdenGenSeries f h w x k A B)
  rw [PowerSeries.coeff_map] at hc
  rw [multiTwistedOzdenPolyVal_def, multiTwistedOzdenPolyVal_def, map_mul, map_natCast, hc]

@[simp, grind =]
theorem map_multiTwistedOzdenNumber {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (n h : ℕ) (w : K) (k : ℕ) (A B : K) :
    f (multiTwistedOzdenNumber n h w k A B) = multiTwistedOzdenNumber n h (f w) k (f A) (f B) := by
  simpa only [multiTwistedOzdenNumber_def, map_zero] using
    map_multiTwistedOzdenPolyVal f n h w 0 k A B

@[simp, grind =]
theorem map_multiTwistedOzdenPoly {L : Type*} [Field L] [CharZero L]
    (f : K →+* L) (n h : ℕ) (w : K) (k : ℕ) (A B : K) :
    (multiTwistedOzdenPoly n h w k A B).map f = multiTwistedOzdenPoly n h (f w) k (f A) (f B) := by
  rw [multiTwistedOzdenPoly_def, multiTwistedOzdenPoly_def, Polynomial.map_sum]
  exact sum_congr rfl fun m _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
      map_natCast, map_multiTwistedOzdenNumber]

/-- Vanishing of `multiTwistedOzdenPolyVal` below degree $k h$ when $w B \ne A$. -/
theorem multiTwistedOzdenPolyVal_eq_zero_of_lt {n h : ℕ} {w : K} (x : K) {k : ℕ} {A B : K}
    (hne : w * B ≠ A) (hlt : n < k * h) : multiTwistedOzdenPolyVal n h w x k A B = 0 := by
  rw [multiTwistedOzdenPolyVal_def, multiTwistedOzdenGenSeries_def, ozdenFactorSeries_of_ne k hne,
    mul_pow, ← pow_mul, mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), mul_zero]

/-- Leading evaluation of `multiTwistedOzdenPolyVal` at $n = k h$ when $w B \ne A$:
$y_{k h, w, \beta}^{(h)}(x : k, A, B) = (k h)! \left(\frac{2 \cdot 2^{-k}}{w B - A}\right)^h$. -/
theorem multiTwistedOzdenPolyVal_mul_self (h : ℕ) {w : K} (x : K) (k : ℕ) {A B : K}
    (hne : w * B ≠ A) :
    multiTwistedOzdenPolyVal (k * h) h w x k A B =
      ((k * h).factorial : K) * (2 * (2 : K)⁻¹ ^ k / (w * B - A)) ^ h := by
  rw [multiTwistedOzdenPolyVal_def, multiTwistedOzdenGenSeries_def, ozdenFactorSeries_of_ne k hne,
    mul_pow, ← pow_mul, mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow,
    constantCoeff_ozdenReducedSeries_of_ne k hne, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_exp, mul_one]

/-! ### Specializations (`h = 1` twisted Ozden and `h = 1, w = 1` single Ozden) -/

/-- Untwisted single Ozden generating series $F_{a,b}(x; X; k, \beta)$ ($h = 1, w = 1$),
corresponding to Definition 1 (Eq. (1.4) / equation 8, `main.tex:398–446`). -/
@[expose] noncomputable def ozdenGenSeries (x : K) (k : ℕ) (A B : K) : K⟦X⟧ :=
  multiTwistedOzdenGenSeries 1 1 x k A B

/-- Definitional formula for `ozdenGenSeries`. -/
theorem ozdenGenSeries_def (x : K) (k : ℕ) (A B : K) :
    ozdenGenSeries x k A B = ozdenFactorSeries 1 k A B * rescale x (exp K) := by
  simp [ozdenGenSeries, multiTwistedOzdenGenSeries_def]

/-- Relationship between `ozdenGenSeries` and `multiTwistedOzdenGenSeries`. -/
theorem ozdenGenSeries_eq_multiTwisted (x : K) (k : ℕ) (A B : K) :
    ozdenGenSeries x k A B = multiTwistedOzdenGenSeries 1 1 x k A B := rfl

/-- Untwisted single Ozden polynomial evaluation $y_{n,\beta}(x : k, a, b)$ ($h = 1, w = 1$). -/
@[expose] noncomputable def ozdenPolyVal (n : ℕ) (x : K) (k : ℕ) (A B : K) : K :=
  multiTwistedOzdenPolyVal n 1 1 x k A B

/-- Definitional formula for `ozdenPolyVal`. -/
theorem ozdenPolyVal_def (n : ℕ) (x : K) (k : ℕ) (A B : K) :
    ozdenPolyVal n x k A B = (n.factorial : K) * coeff n (ozdenGenSeries x k A B) := rfl

/-- Relationship between `ozdenPolyVal` and `multiTwistedOzdenPolyVal`. -/
theorem ozdenPolyVal_eq_multiTwisted (n : ℕ) (x : K) (k : ℕ) (A B : K) :
    ozdenPolyVal n x k A B = multiTwistedOzdenPolyVal n 1 1 x k A B := rfl

/-- Untwisted single Ozden number $y_{n,\beta}(k, a, b)$ ($h = 1, w = 1, x = 0$). -/
@[expose] noncomputable def ozdenNumber (n : ℕ) (k : ℕ) (A B : K) : K :=
  multiTwistedOzdenNumber n 1 1 k A B

/-- Definitional formula for `ozdenNumber`. -/
theorem ozdenNumber_def (n : ℕ) (k : ℕ) (A B : K) :
    ozdenNumber n k A B = ozdenPolyVal n 0 k A B := rfl

/-- Relationship between `ozdenNumber` and `multiTwistedOzdenNumber`. -/
theorem ozdenNumber_eq_multiTwisted (n k : ℕ) (A B : K) :
    ozdenNumber n k A B = multiTwistedOzdenNumber n 1 1 k A B := rfl

/-- Evaluating `ozdenPolyVal` at $x = 0$ yields `ozdenNumber`. -/
@[simp, grind =]
theorem ozdenPolyVal_zero_x (n : ℕ) (k : ℕ) (A B : K) :
    ozdenPolyVal n 0 k A B = ozdenNumber n k A B := rfl

/-- Untwisted single Ozden polynomial $y_{n,\beta}(X : k, a, b) \in K[X]$. -/
@[expose] noncomputable def ozdenPoly (n : ℕ) (k : ℕ) (A B : K) : K[X] :=
  multiTwistedOzdenPoly n 1 1 k A B

/-- Definitional formula for `ozdenPoly`. -/
theorem ozdenPoly_def (n : ℕ) (k : ℕ) (A B : K) :
    ozdenPoly n k A B = multiTwistedOzdenPoly n 1 1 k A B := rfl

/-- Evaluating `ozdenPoly` at $x \in K$ recovers `ozdenPolyVal`. -/
@[simp, grind =]
theorem eval_ozdenPoly (n : ℕ) (x : K) (k : ℕ) (A B : K) :
    (ozdenPoly n k A B).eval x = ozdenPolyVal n x k A B :=
  eval_multiTwistedOzdenPoly n 1 1 x k A B

/-- Order-$1$ twisted Ozden generating series $\frac{2(X/2)^k}{w B \exp(X) - A} \exp(x X)$. -/
@[expose] noncomputable def twistedOzdenGenSeries (w : K) (x : K) (k : ℕ) (A B : K) : K⟦X⟧ :=
  multiTwistedOzdenGenSeries 1 w x k A B

/-- Definitional formula for `twistedOzdenGenSeries`. -/
theorem twistedOzdenGenSeries_def (w : K) (x : K) (k : ℕ) (A B : K) :
    twistedOzdenGenSeries w x k A B = ozdenFactorSeries w k A B * rescale x (exp K) := by
  simp [twistedOzdenGenSeries, multiTwistedOzdenGenSeries_def]

/-- Relationship between `twistedOzdenGenSeries` and `multiTwistedOzdenGenSeries`. -/
theorem twistedOzdenGenSeries_eq_multiTwisted (w x : K) (k : ℕ) (A B : K) :
    twistedOzdenGenSeries w x k A B = multiTwistedOzdenGenSeries 1 w x k A B := rfl

/-- Order-$1$ twisted Ozden polynomial evaluation $y_{n,w,\beta}(x : k, a, b)$. -/
@[expose]
noncomputable def twistedOzdenPolyVal (n : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) : K :=
  multiTwistedOzdenPolyVal n 1 w x k A B

/-- Definitional formula for `twistedOzdenPolyVal`. -/
theorem twistedOzdenPolyVal_def (n : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    twistedOzdenPolyVal n w x k A B = multiTwistedOzdenPolyVal n 1 w x k A B := rfl

/-- Order-$1$ twisted Ozden number $y_{n,w,\beta}(k, a, b)$ ($h = 1, x = 0$). -/
@[expose] noncomputable def twistedOzdenNumber (n : ℕ) (w : K) (k : ℕ) (A B : K) : K :=
  multiTwistedOzdenNumber n 1 w k A B

/-- Definitional formula for `twistedOzdenNumber`. -/
theorem twistedOzdenNumber_def (n : ℕ) (w : K) (k : ℕ) (A B : K) :
    twistedOzdenNumber n w k A B = multiTwistedOzdenNumber n 1 w k A B := rfl

/-- Order-$1$ twisted Ozden polynomial $y_{n,w,\beta}(X : k, a, b) \in K[X]$. -/
@[expose] noncomputable def twistedOzdenPoly (n : ℕ) (w : K) (k : ℕ) (A B : K) : K[X] :=
  multiTwistedOzdenPoly n 1 w k A B

/-- Definitional formula for `twistedOzdenPoly`. -/
theorem twistedOzdenPoly_def (n : ℕ) (w : K) (k : ℕ) (A B : K) :
    twistedOzdenPoly n w k A B = multiTwistedOzdenPoly n 1 w k A B := rfl

@[simp, grind =]
theorem eval_twistedOzdenPoly (n : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    (twistedOzdenPoly n w k A B).eval x = twistedOzdenPolyVal n w x k A B :=
  eval_multiTwistedOzdenPoly n 1 w x k A B

/-- Twisting by $w \in K$ in `multiTwistedOzdenGenSeries` replaces $B$ by $w B$ at $w = 1$. -/
theorem multiTwistedOzdenGenSeries_eq_one_twist (h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenGenSeries h w x k A B = multiTwistedOzdenGenSeries h 1 x k A (w * B) := by
  rw [multiTwistedOzdenGenSeries_def, multiTwistedOzdenGenSeries_def,
    ozdenFactorSeries_eq_one_twist]

/-- Twisting by $w \in K$ in `multiTwistedOzdenPolyVal` replaces $B$ by $w B$ at $w = 1$. -/
theorem multiTwistedOzdenPolyVal_eq_one_twist (n h : ℕ) (w : K) (x : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenPolyVal n h w x k A B = multiTwistedOzdenPolyVal n h 1 x k A (w * B) := by
  rw [multiTwistedOzdenPolyVal_def, multiTwistedOzdenGenSeries_eq_one_twist,
    ← multiTwistedOzdenPolyVal_def]

/-- At order $h = 1$, `multiTwistedOzdenNumber` specializes to `twistedOzdenNumber`. -/
@[simp, grind =]
theorem multiTwistedOzdenNumber_one_h (n : ℕ) (w : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenNumber n 1 w k A B = twistedOzdenNumber n w k A B := rfl

/-- At order $h = 1$ and $w = 1$, `multiTwistedOzdenGenSeries` specializes to `ozdenGenSeries`. -/
@[simp, grind =]
theorem multiTwistedOzdenGenSeries_one_w (x : K) (k : ℕ) (A B : K) :
    multiTwistedOzdenGenSeries 1 1 x k A B = ozdenGenSeries x k A B := rfl

@[simp, grind =]
theorem twistedOzdenGenSeries_one_w (x : K) (k : ℕ) (A B : K) :
    twistedOzdenGenSeries 1 x k A B = ozdenGenSeries x k A B := rfl

/-- At order $h = 1$ and $w = 1$, `multiTwistedOzdenNumber` specializes to `ozdenNumber`. -/
theorem multiTwistedOzdenNumber_one_h_one_w (n : ℕ) (k : ℕ) (A B : K) :
    multiTwistedOzdenNumber n 1 1 k A B = ozdenNumber n k A B := rfl

/-! ### Classical specializations (Euler, Genocchi, and Bernoulli families) -/

/-- Classical Euler specialization ($k = 0, A = 1, B = -1$):
`ozdenGenSeries x 0 1 (-1) = -PowerSeries.eulerPoly x`. -/
theorem ozdenGenSeries_euler (x : K) :
    ozdenGenSeries x 0 1 (-1) = -PowerSeries.eulerPoly x := by
  have hne : (1 : K) * (-1 : K) ≠ 1 := by norm_num
  have hF : ozdenFactorSeries (1 : K) 0 1 (-1) = -PowerSeries.eulerPoly (0 : K) := by
    symm; refine eq_ozdenFactorSeries_of_mul_eq (Or.inl hne) ?_
    calc (C ((1 : K) * (-1)) * exp K - C 1) * (-PowerSeries.eulerPoly (0 : K))
        = (exp K + 1) * PowerSeries.eulerPoly (0 : K) := by
            simp only [one_mul, map_neg, map_one]; ring
      _ = 2 := PowerSeries.exp_add_one_mul_eulerPoly_zero K
      _ = C (2 * (2 : K)⁻¹ ^ 0) * X ^ 0 := by simp [map_ofNat]
  rw [ozdenGenSeries_def, hF, neg_mul, ← PowerSeries.eulerPoly_eq_eulerPoly_zero_mul_rescale_exp]

/-- Classical Euler polynomial specialization:
`ozdenPolyVal n x 0 1 (-1) = -Polynomial.aeval x (Polynomial.euler n)`. -/
theorem ozdenPolyVal_euler (n : ℕ) (x : K) :
    ozdenPolyVal n x 0 1 (-1) = -Polynomial.aeval x (Polynomial.euler n) := by
  rw [ozdenPolyVal_def, ozdenGenSeries_euler, map_neg, PowerSeries.coeff_eulerPoly,
    Algebra.smul_def, map_inv₀, map_natCast, mul_neg,
    mul_inv_cancel_left₀ (factorial_ne_zero_cast n)]

/-- Classical Euler number specialization at $x = 0$:
`ozdenNumber n 0 1 (-1) = -Polynomial.aeval (0 : K) (Polynomial.euler n)`. -/
theorem ozdenNumber_euler (n : ℕ) :
    ozdenNumber n 0 1 (-1) = -Polynomial.aeval (0 : K) (Polynomial.euler n) :=
  ozdenPolyVal_euler n 0

/-- Classical Genocchi specialization ($k = 1, A = 1, B = -1$):
`ozdenGenSeries x 1 1 (-1) = -(2⁻¹) • PowerSeries.genocchiPoly x`. -/
theorem ozdenGenSeries_genocchi (x : K) :
    ozdenGenSeries x 1 1 (-1) = -C (2 : K)⁻¹ * PowerSeries.genocchiPoly x := by
  have hne : (1 : K) * (-1 : K) ≠ 1 := by norm_num
  have hF : ozdenFactorSeries (1 : K) 1 1 (-1) = -C (2 : K)⁻¹ * PowerSeries.genocchi K := by
    symm; refine eq_ozdenFactorSeries_of_mul_eq (Or.inl hne) ?_
    have hgen : (exp K + 1) * PowerSeries.genocchi K = (2 : K⟦X⟧) * X := by
      simpa using PowerSeries.exp_add_one_mul_genocchi (A := K)
    calc (C ((1 : K) * (-1)) * exp K - C 1) * (-C (2 : K)⁻¹ * PowerSeries.genocchi K)
        = C (2 : K)⁻¹ * ((exp K + 1) * PowerSeries.genocchi K) := by
            simp only [one_mul, map_neg, map_one]; ring
      _ = C (2 : K)⁻¹ * ((2 : K⟦X⟧) * X) := by rw [hgen]
      _ = C (2 * (2 : K)⁻¹ ^ 1) * X ^ 1 := by rw [← map_ofNat C 2, ← mul_assoc, ← map_mul]; simp
  rw [ozdenGenSeries_def, hF, mul_assoc, ← PowerSeries.genocchiPoly_eq_genocchi_mul_rescale_exp]

/-- Classical Genocchi polynomial specialization:
`ozdenPolyVal n x 1 1 (-1) = -(2⁻¹) * Polynomial.aeval x (Polynomial.genocchi n)`. -/
theorem ozdenPolyVal_genocchi (n : ℕ) (x : K) :
    ozdenPolyVal n x 1 1 (-1) = -(2 : K)⁻¹ * Polynomial.aeval x (Polynomial.genocchi n) := by
  rw [ozdenPolyVal_def, ozdenGenSeries_genocchi, neg_mul, map_neg, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_genocchiPoly, Algebra.smul_def, map_inv₀, map_natCast]
  field_simp [factorial_ne_zero_cast (K := K) n]

/-- Classical Genocchi number specialization at $x = 0$:
`ozdenNumber n 1 1 (-1) = -(2⁻¹) * algebraMap ℚ K (genocchiNumber n)`. -/
theorem ozdenNumber_genocchi (n : ℕ) :
    ozdenNumber n 1 1 (-1) = -(2 : K)⁻¹ * algebraMap ℚ K (genocchiNumber n) := by
  rw [ozdenNumber_def, ozdenPolyVal_genocchi, Polynomial.aeval_genocchi_zero]

/-- Classical Bernoulli specialization ($k = 1, A = 1, B = 1$):
`ozdenGenSeries x 1 1 1 = bernoulliPowerSeries K * rescale x (exp K)`. -/
theorem ozdenGenSeries_bernoulli (x : K) :
    ozdenGenSeries x 1 1 1 = bernoulliPowerSeries K * rescale x (exp K) := by
  have heq : (1 : K) * 1 = 1 := one_mul 1
  rw [ozdenGenSeries_def, ozdenFactorSeries_of_eq heq le_rfl, Nat.sub_self, pow_zero, one_mul,
    ozdenReducedSeries_of_eq 1 heq, inv_one, one_mul, pow_one,
    mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one, one_mul,
    invOfUnit_bernoulliDenomSeries_eq_bernoulliPowerSeries]

/-- Classical Bernoulli polynomial specialization ($k = 1, A = 1, B = 1$):
`ozdenPolyVal n x 1 1 1 = Polynomial.aeval x (Polynomial.bernoulli n)`. -/
theorem ozdenPolyVal_bernoulli (n : ℕ) (x : K) :
    ozdenPolyVal n x 1 1 1 = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [ozdenPolyVal_def, ozdenGenSeries_bernoulli, fact_coeff_mul_rescale_exp,
    Polynomial.bernoulli, map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [bernoulliPowerSeries, PowerSeries.coeff_mk, map_div₀, map_natCast,
    mul_div_cancel₀ _ (factorial_ne_zero_cast m), Polynomial.aeval_monomial, map_mul,
    map_natCast]; ring

/-- Classical Bernoulli number specialization ($k = 1, A = 1, B = 1, x = 0$):
`ozdenNumber n 1 1 1 = algebraMap ℚ K (bernoulli n)`. -/
theorem ozdenNumber_bernoulli (n : ℕ) :
    ozdenNumber n 1 1 1 = algebraMap ℚ K (bernoulli n) := by
  rw [ozdenNumber_def, ozdenPolyVal_bernoulli, ← Polynomial.eval_map_algebraMap,
    Polynomial.eval_zero_map, Polynomial.bernoulli_eval_zero]

end OzdenSeries

end Papers.arxiv_1201_1315
