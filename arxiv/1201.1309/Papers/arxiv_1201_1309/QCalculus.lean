module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serkan Aracı and Mehmet Acikgoz, "q-Analogue of p-Adic log Γ type functions associated with
Modified q-extension of Genocchi numbers with weight α and β", arXiv:1201.1309v2 (Jan. 20, 2012),
https://arxiv.org/abs/1201.1309v2. Original paper copyright (c) 2012 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import PaperLib.NumberTheory.Padics.IwasawaLog
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral

import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Analytic $p$-adic $q$-Powers, $q$-Brackets, and $p$-adic $q$-Integrals

This module develops the analytic $p$-adic $q$-calculus on $\mathbb{C}_p$ and the $p$-adic
$q$-integrals underlying Aracı and Acikgoz's weighted $q$-analogue of the $p$-adic $\log\Gamma$
function (`arXiv:1201.1309v2`, `main.tex`):

* Analytic $p$-adic $q$-powers `qPow q x = exp(x * log(q))` and $q$-brackets
  `qBracket q x = (1 - q^x) / (1 - q)` (extended continuously by `[x]_1 = x`),
  together with the integer signed $q$-brackets `signedQBracket` ($[n]_{-q} =
  (1 - (-q)^n) / (1 + q)$ for $n \in \mathbb{Z}$, noting why $(-q)^x$ does not extend
  analytically via $\exp(x \log(-q))$ when $\lVert -q - 1 \rVert = 1$), agreement with
  `PadicInt.padicQPow` / `PadicInt.padicQBracket` on $\mathbb{Z}_p$, the addition law
  `[x + y]_u = [x]_u + u^x [y]_u`, exact isometry `‖[x]_u‖ = ‖x‖`, uniform linear approximation
  bound `‖[x]_u - x‖ ≤ max ‖x‖ (‖x‖ ^ 2) * (‖u - 1‖ / r_p)`, and $\lim_{q \to 1} [x]_q = x$.
* Bosonic $p$-adic $q$-distribution `bosonicQDist` ($\mu_q(x + p^N \mathbb{Z}_p) =
  q^x / [p^N]_q$) with its projective distribution law, together with the bosonic $p$-adic
  $q$-integral `bosonicQIntegral` on $UD(\mathbb{Z}_p)$ (`PadicInt.ContDiffOne`) and
  its Volkenborn limit $\lim_{q \to 1} I_q(f) = I_1(f)$ (`PadicInt.volkenbornIntegral`).
* Unweighted and weighted fermionic $p$-adic $q$-integrals: the unweighted limit
  `tendsto_fermionicQIntegral_one` ($\lim_{q \to 1} I_{-q}(f) = I_{-1}(f)$), the
  weighted integral `weightedFermionicQIntegral hp2 u hu f = ∫_{ℤ_p} u^{-ξ} f(ξ)
  dμ_{-u}(ξ)` with its exact factorization `((1 + u) / 2) * I_{-1}(f)`, its $q \to 1$ continuity
  limits `tendsto_weightedFermionicQIntegral_one` and `tendsto_weightedFermionicQIntegral_qPow_one`
  ($\lim_{q \to 1} I_{-q^\beta}(q^{-\beta\xi} f) = I_{-1}(f)$), termwise `tsum` integration,
  the general $n$-step shift relation (Eq. (1.8)), and the unit-shift identity (Eq. (1.9)).

## Main declarations

All declarations reside in `namespace Papers.arxiv_1201_1309`.

* `qPow`, `qBracket`, `signedQBracket`: analytic $p$-adic $q$-powers, $q$-brackets, and signed
  integer $q$-brackets on $\mathbb{C}_p$.
* `qBracket_eq_div`, `signedQBracket_eq_div`, `qBracket_one_left`, `tendsto_qBracket_one`:
  rational formulas and $\lim_{q \to 1} [x]_q = x$.
* `qBracket_add`, `qBracket_weight_add`: weighted $q$-bracket addition law (Eq. (1.16)).
* `norm_qBracket_eq`, `norm_qBracket_sub_le`: exact isometry and uniform linear approximation
  bound for `[x]_u`.
* `bosonicQDist`, `bosonicQDist_sum`, `bosonicQDist_sum_of_norm_lt_expRadius`: bosonic
  $q$-distribution on $\mathbb{Z}_p$ and its projective distribution law.
* `bosonicQSum`, `HasBosonicQIntegral`, `bosonicQIntegral`, `hasBosonicQIntegral`,
  `bosonicQIntegral_one`, `tendsto_bosonicQIntegral_one`: bosonic $p$-adic $q$-integral on
  $UD(\mathbb{Z}_p)$ and $I_1(f) = \lim_{q \to 1} I_q(f)$.
* `tendsto_fermionicQIntegral_one`, `weightedFermionicQIntegral`: unweighted limit
  $\lim_{q \to 1} I_{-q}(f) = I_{-1}(f)$ and weighted integral $I_{-u}(u^{-\xi} f(\xi))$ built
  directly on `PadicInt.fermionicQIntegral`, together with
  `tendsto_weightedFermionicQIntegral_one` and `tendsto_weightedFermionicQIntegral_qPow_one`.
* `weightedFermionicQIntegral_eq_half_mul_fermionicIntegral`: exact reduction
  $I_{-u}(u^{-\xi} f(\xi)) = \frac{1 + u}{2} I_{-1}(f)$.
* `weightedFermionicQIntegral_add_natCast`, `weightedFermionicQIntegral_shift_add`: $n$-step
  (Eq. (1.8)) and unit-shift (Eq. (1.9)) identities.

## Source correspondence

- `arXiv:1201.1309v2` (`main.tex`):
  - Eq. (1.1) (lines 166–171): `qPow`, `qBracket`, `qBracket_eq_div`, `signedQBracket`,
    `signedQBracket_eq_div`, `qBracket_one_left`, `tendsto_qBracket_one`.
  - Lines 211–226 ($\mu_q$ distribution): `bosonicQDist`, `bosonicQDist_sum`,
    `bosonicQDist_sum_of_norm_lt_expRadius`.
  - Eq. (1.2) and lines 228–304: `bosonicQSum`, `HasBosonicQIntegral`, `bosonicQIntegral`,
    `hasBosonicQIntegral`, `bosonicQIntegral_one`, `tendsto_bosonicQIntegral_one`,
    `tendsto_fermionicQIntegral_one`, `weightedFermionicQIntegral`,
    `tendsto_weightedFermionicQIntegral_one`, `tendsto_weightedFermionicQIntegral_qPow_one`.
  - Eq. (1.8) (lines 386–398): `weightedFermionicQIntegral_add_natCast`.
  - Eq. (1.9) (lines 400–405): `weightedFermionicQIntegral_shift_add`.
  - Eq. (1.16) (lines 525–534): `qBracket_add`, `qBracket_weight_add`.

## Formalization notes

Under the paper's standing assumption $\lvert 1 - q \rvert_p < r_p = p^{-1/(p-1)}$,
$[p^N]_q \ne 0$ for all $N \ge 0$, whereas if $q$ is a primitive $p$-th root of unity then
$\lvert 1 - q \rvert_p = r_p \le 1$ and $[p]_q = 0$. In Eq. (1.1),
$[x]_{-q} = (1 - (-q)^x) / (1 + q)$ is well-defined on $\mathbb{Z}$ for $\lVert q - 1 \rVert < 1$,
$p \ne 2$, while $\lVert -q - 1 \rVert = 1 \not< r_p$ prevents analytic continuation via
$\exp(x \log(-q))$ for general $x \in \mathbb{Z}_p$ or $\mathbb{C}_p$.
-/

public section

open Filter Topology PadicComplex
open scoped Nat

namespace Papers.arxiv_1201_1309

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### 1. Analytic $p$-adic $q$-powers on `ℂ_[p]` -/

section QPow

/-- Analytic $p$-adic $q$-power $q^x = \exp(x \log q)$ in `ℂ_[p]` via `Padic.exp` and
`PadicComplex.logOneAdd`. -/
@[expose] noncomputable def qPow (q x : ℂ_[p]) : ℂ_[p] :=
  Padic.exp (x * logOneAdd (q - 1))

/-- Definitional unfolding of `qPow`. -/
theorem qPow_def (q x : ℂ_[p]) : qPow q x = Padic.exp (x * logOneAdd (q - 1)) := rfl

/-- On `‖q - 1‖ < 1`, `qPow q x = Padic.exp (x * iwasawaLog q)`. -/
theorem qPow_eq_exp_mul_iwasawaLog {q : ℂ_[p]} (hq : ‖q - 1‖ < 1) (x : ℂ_[p]) :
    qPow q x = Padic.exp (x * iwasawaLog q) := by
  rw [qPow_def, ← iwasawaLog_one_add hq, add_sub_cancel]

/-- Base `q = 1`: `qPow 1 x = 1` for all `x : ℂ_[p]`. -/
@[simp, grind =] theorem qPow_one_left (x : ℂ_[p]) : qPow (1 : ℂ_[p]) x = 1 := by
  simp [qPow_def]

/-- Exponent `x = 0`: `qPow q 0 = 1` for all `q : ℂ_[p]`. -/
@[simp, grind =] theorem qPow_zero_right (q : ℂ_[p]) : qPow q (0 : ℂ_[p]) = 1 := by
  simp [qPow_def]

/-- Exponent `x = 1`: `qPow q 1 = q` whenever `‖q - 1‖ < expRadius p`. -/
@[simp, grind =] theorem qPow_one_right {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) :
    qPow q (1 : ℂ_[p]) = q := by
  rw [qPow_def, one_mul, exp_logOneAdd hq, add_sub_cancel]

/-- Norm of the exponent `x * logOneAdd (q - 1)` when `‖q - 1‖ < expRadius p`. -/
theorem norm_mul_logOneAdd_sub_one {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (x : ℂ_[p]) :
    ‖x * logOneAdd (q - 1)‖ = ‖x‖ * ‖q - 1‖ := by
  rw [norm_mul, norm_logOneAdd_eq hq]

/-- Additive-to-multiplicative law: `qPow q (x + y) = qPow q x * qPow q y`. -/
theorem qPow_add {q x y : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖q - 1‖ < Padic.expRadius p) (hy : ‖y‖ * ‖q - 1‖ < Padic.expRadius p) :
    qPow q (x + y) = qPow q x * qPow q y := by
  rw [qPow_def, qPow_def, qPow_def, add_mul]
  exact Padic.exp_add (by rwa [norm_mul_logOneAdd_sub_one hq])
    (by rwa [norm_mul_logOneAdd_sub_one hq])

/-- Negation law: `qPow q (-x) = (qPow q x)⁻¹`. -/
theorem qPow_neg {q x : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖q - 1‖ < Padic.expRadius p) :
    qPow q (-x) = (qPow q x)⁻¹ := by
  rw [qPow_def, qPow_def, neg_mul]
  exact Padic.exp_neg (by rwa [norm_mul_logOneAdd_sub_one hq])

/-- Nonvanishing of `qPow q x` inside the convergence disc. -/
theorem qPow_ne_zero {q x : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖q - 1‖ < Padic.expRadius p) : qPow q x ≠ 0 :=
  Padic.exp_ne_zero (by rwa [norm_mul_logOneAdd_sub_one hq])

/-- Unit-norm property: `‖qPow q x‖ = 1` inside the convergence disc. -/
theorem norm_qPow_eq_one {q x : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖q - 1‖ < Padic.expRadius p) : ‖qPow q x‖ = 1 :=
  Padic.norm_exp_eq_one (by rwa [norm_mul_logOneAdd_sub_one hq])

/-- Exact distance to `1`: `‖qPow q x - 1‖ = ‖x‖ * ‖q - 1‖` inside the convergence disc. -/
theorem norm_qPow_sub_one_eq {q x : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖q - 1‖ < Padic.expRadius p) : ‖qPow q x - 1‖ = ‖x‖ * ‖q - 1‖ := by
  rw [qPow_def, Padic.norm_exp_sub_one_eq (by rwa [norm_mul_logOneAdd_sub_one hq]),
    norm_mul_logOneAdd_sub_one hq]

/-- Natural-number specialization: `qPow q n = q ^ n` when `‖q - 1‖ < expRadius p`. -/
@[simp, grind =] theorem qPow_natCast {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (n : ℕ) :
    qPow q (n : ℂ_[p]) = q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖(n : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p :=
      (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one ℂ_[p] n)).trans_lt hq
    have h1 : ‖(1 : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p := by simpa only [norm_one, one_mul]
    rw [Nat.cast_succ, qPow_add hq hn h1, ih, qPow_one_right hq, pow_succ]

/-- Nested exponentiation: `qPow (qPow q α) x = qPow q (α * x)` when `‖q - 1‖ < expRadius p` and
`‖α‖ * ‖q - 1‖ < expRadius p`. -/
theorem qPow_qPow {q α : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p) (x : ℂ_[p]) :
    qPow (qPow q α) x = qPow q (α * x) := by
  rw [qPow_def, qPow_def, qPow_def,
    logOneAdd_exp_sub_one (by rwa [norm_mul_logOneAdd_sub_one hq])]
  congr 1; ring

/-- Agreement of `qPow` on `ℤ_[p]` with `PadicInt.padicQPow` when
`‖u - 1‖ < expRadius p`. -/
theorem qPow_padicInt_eq_padicQPow {u : ℂ_[p]} (hu : ‖u - 1‖ < Padic.expRadius p) (ξ : ℤ_[p]) :
    qPow u (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) =
      PadicInt.padicQPow p u (hu.trans Padic.expRadius_lt_one) ξ := by
  have hcont1 : Continuous (fun y : ℤ_[p] ↦ qPow u (algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]))) := by
    have hc := Padic.continuous_degenerateExp_add (p := p) (K := ℂ_[p]) (lam := (0 : ℂ_[p]))
      (x := (0 : ℂ_[p])) (t := logOneAdd (u - 1)) (by
        simp only [norm_zero, max_self, max_eq_left zero_le_one, one_mul, norm_logOneAdd_eq hu]
        exact hu)
    simpa only [Padic.degenerateExp_zero_left, zero_add, qPow_def] using hc
  have hcont2 : Continuous (PadicInt.padicQPow p u (hu.trans Padic.expRadius_lt_one)) :=
    (PadicInt.padicQPow p u (hu.trans Padic.expRadius_lt_one)).continuous
  refine congrFun (PadicInt.denseRange_natCast.equalizer hcont1 hcont2 (funext fun n ↦ ?_)) ξ
  simp only [Function.comp_apply, PadicInt.coe_natCast, map_natCast, qPow_natCast hu,
    PadicInt.padicQPow_natCast]

end QPow

/-! ### 2. Analytic $p$-adic $q$-brackets on `ℂ_[p]` -/

section QBracket

/-- Analytic $p$-adic $q$-bracket $[x]_q = (1 - q^x) / (1 - q)$ for $q \ne 1$, extended
continuously by $[x]_1 = x$. -/
@[expose] noncomputable def qBracket (q x : ℂ_[p]) : ℂ_[p] :=
  @ite _ (q = 1) (Classical.propDecidable _) x ((1 - qPow q x) / (1 - q))

/-- Definitional unfolding of `qBracket`. -/
theorem qBracket_def (q x : ℂ_[p]) :
    qBracket q x = @ite _ (q = 1) (Classical.propDecidable _) x ((1 - qPow q x) / (1 - q)) := rfl

/-- Specialization at `q = 1`: `[x]_1 = x`. -/
@[simp, grind =] theorem qBracket_one_left (x : ℂ_[p]) : qBracket (1 : ℂ_[p]) x = x := by
  rw [qBracket_def, ite_eq_left rfl]

/-- Rational formula for `q ≠ 1`: `[x]_q = (1 - q^x) / (1 - q)`. -/
theorem qBracket_eq_div {q : ℂ_[p]} (hq1 : q ≠ 1) (x : ℂ_[p]) :
    qBracket q x = (1 - qPow q x) / (1 - q) := by
  rw [qBracket_def, ite_eq_right hq1]

/-- At `x = 0`, `[0]_q = 0`. -/
@[simp, grind =] theorem qBracket_zero (q : ℂ_[p]) : qBracket q (0 : ℂ_[p]) = 0 := by
  by_cases hq1 : q = 1
  · subst hq1; exact qBracket_one_left 0
  · rw [qBracket_eq_div hq1, qPow_zero_right, sub_self, zero_div]

/-- At `x = 1`, `[1]_q = 1` when `‖q - 1‖ < expRadius p`. -/
@[simp, grind =] theorem qBracket_one_right {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) :
    qBracket q (1 : ℂ_[p]) = 1 := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [qBracket_eq_div hq1, qPow_one_right hq, div_self (sub_ne_zero.mpr (Ne.symm hq1))]

/-- At `x = 2`, `[2]_q = 1 + q` when `‖q - 1‖ < expRadius p`. -/
@[simp, grind =] theorem qBracket_two {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) :
    qBracket q (2 : ℂ_[p]) = 1 + q := by
  by_cases hq1 : q = 1
  · subst hq1; norm_num
  · rw [qBracket_eq_div hq1, show (2 : ℂ_[p]) = ((2 : ℕ) : ℂ_[p]) by norm_num, qPow_natCast hq]
    have hne : (1 : ℂ_[p]) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    rw [div_eq_iff hne]; ring

/-- Telescoping identity `(1 - q) * [x]_q = 1 - q^x`. -/
theorem one_sub_mul_qBracket (q x : ℂ_[p]) :
    (1 - q) * qBracket q x = 1 - qPow q x := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · rw [qBracket_eq_div hq1, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hq1))]

/-- Signed integer $q$-bracket $[n]_{-q} = \frac{1 - (-q)^n}{1 + q}$ for $n \in \mathbb{Z}$ and
$q \in \mathbb{C}_p$ (extended by `0` when $q = 0$ and $n < 0$, or when $1 + q = 0$). Note that
$(-q)^x$ only extends to $\mathbb{Z}$ here since $\lVert -q - 1 \rVert = 1 \not< r_p$ near
$q = 1$ (and at odd $p$, $\lVert 1 + q \rVert = 1$ for $\lVert q - 1 \rVert < 1$). -/
@[expose] noncomputable def signedQBracket (q : ℂ_[p]) (n : ℤ) : ℂ_[p] :=
  (1 - (-q) ^ n) / (1 + q)

/-- Definitional unfolding of `signedQBracket` for integer exponents `n : ℤ`. -/
theorem signedQBracket_eq_div (q : ℂ_[p]) (n : ℤ) :
    signedQBracket q n = (1 - (-q) ^ n) / (1 + q) := rfl

/-- Telescoping identity `(1 + q) * [n]_{-q} = 1 - (-q)^n` whenever `q ≠ -1` (in particular
for `‖q - 1‖ < 1` at any odd prime `p ≠ 2`). -/
theorem one_add_mul_signedQBracket {q : ℂ_[p]} (hq : 1 + q ≠ 0) (n : ℤ) :
    (1 + q) * signedQBracket q n = 1 - (-q) ^ n := by
  rw [signedQBracket_eq_div, mul_div_cancel₀ _ hq]

/-- Agreement of `signedQBracket` on `ℂ_[p]` with `QAnalogue.signedQInt (-q)` whenever
`q ≠ 0` and `1 + q ≠ 0`. -/
theorem signedQBracket_eq_signedQInt {q : ℂ_[p]} (hq0 : q ≠ 0) (hq1 : 1 + q ≠ 0) (n : ℤ) :
    signedQBracket q n =
      QAnalogue.signedQInt (Units.mk0 (-q) (neg_ne_zero.mpr hq0)) n := by
  refine mul_left_cancel₀ hq1 ?_
  rw [one_add_mul_signedQBracket hq1]
  have h := QAnalogue.one_sub_mul_signedQInt (Units.mk0 (-q) (neg_ne_zero.mpr hq0)) n
  simpa only [Units.val_mk0, Units.val_zpow_eq_zpow_val, sub_neg_eq_add] using h.symm

/-- Non-analyticity of `-q` near `q = 1`: when `p ≠ 2` and `‖q - 1‖ < 1`, `‖-q - 1‖ = 1`
(in particular `¬ ‖-q - 1‖ < Padic.expRadius p`), so `(-q)^x` does not extend via
$\exp(x \log(-q))$ on $\mathbb{Z}_p$ or $\mathbb{C}_p$. -/
theorem norm_neg_sub_one_eq_one (hp2 : p ≠ 2) {q : ℂ_[p]} (hq : ‖q - 1‖ < 1) :
    ‖-q - 1‖ = 1 := by
  rw [show -q - 1 = -(1 + q) by ring, norm_neg]
  simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one hp2 hq 1

/-- Addition law for analytic $q$-brackets:
`[x + y]_u = [x]_u + u^x * [y]_u` whenever `‖u - 1‖ < r_p`, `‖x‖ * ‖u - 1‖ < r_p`, and
`‖y‖ * ‖u - 1‖ < r_p`. -/
theorem qBracket_add {u x y : ℂ_[p]} (hu : ‖u - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖u - 1‖ < Padic.expRadius p) (hy : ‖y‖ * ‖u - 1‖ < Padic.expRadius p) :
    qBracket u (x + y) = qBracket u x + qPow u x * qBracket u y := by
  by_cases hu1 : u = 1
  · subst hu1; simp
  · have hne : (1 : ℂ_[p]) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    rw [qBracket_eq_div hu1, qBracket_eq_div hu1, qBracket_eq_div hu1, qPow_add hu hx hy]
    field_simp [hne]; ring

/-- Weighted $q$-bracket addition law:
`[x + ξ]_{q^α} = [x]_{q^α} + q^{α x} * [ξ]_{q^α}` for `x, ξ ∈ ℂ_[p]` in the convergence disc. -/
theorem qBracket_weight_add {q α x ξ : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p)
    (hξ : ‖ξ‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p) :
    qBracket (qPow q α) (x + ξ) =
      qBracket (qPow q α) x + qPow q (α * x) * qBracket (qPow q α) ξ := by
  have hu : ‖qPow q α - 1‖ < Padic.expRadius p := by rwa [norm_qPow_sub_one_eq hq hα]
  have hxu : ‖x‖ * ‖qPow q α - 1‖ < Padic.expRadius p := by rwa [norm_qPow_sub_one_eq hq hα]
  have hξu : ‖ξ‖ * ‖qPow q α - 1‖ < Padic.expRadius p := by rwa [norm_qPow_sub_one_eq hq hα]
  rw [qBracket_add hu hxu hξu, qPow_qPow hq hα x]

/-- Exact isometry: `‖[x]_u‖ = ‖x‖` whenever `‖u - 1‖ < r_p` and `‖x‖ * ‖u - 1‖ < r_p`. -/
theorem norm_qBracket_eq {u x : ℂ_[p]} (hu : ‖u - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖u - 1‖ < Padic.expRadius p) : ‖qBracket u x‖ = ‖x‖ := by
  by_cases hu1 : u = 1
  · subst hu1; simp
  · have hpos : 0 < ‖u - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu1)
    rw [qBracket_eq_div hu1, norm_div, norm_sub_rev (1 : ℂ_[p]) (qPow u x),
      norm_sub_rev (1 : ℂ_[p]) u, norm_qPow_sub_one_eq hu hx, mul_div_cancel_right₀ _ hpos.ne']

/-- Nonvanishing of `[x]_u` for `x ≠ 0` inside the convergence disc. -/
theorem qBracket_ne_zero {u x : ℂ_[p]} (hu : ‖u - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖u - 1‖ < Padic.expRadius p) (hx0 : x ≠ 0) : qBracket u x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_qBracket_eq hu hx]; exact norm_ne_zero_iff.mpr hx0)

/-- Agreement of `qBracket` on `ℤ_[p]` with `PadicInt.padicQBracket` when
`‖u - 1‖ < expRadius p`. -/
theorem qBracket_padicInt_eq_padicQBracket {u : ℂ_[p]} (hu : ‖u - 1‖ < Padic.expRadius p)
    (ξ : ℤ_[p]) :
    qBracket u (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) =
      PadicInt.padicQBracket p u (hu.trans Padic.expRadius_lt_one) ξ := by
  by_cases hu1 : u = 1
  · subst hu1
    rw [qBracket_one_left, PadicInt.padicQBracket_one_left, TauCeti.padicIntAlgebraMap_apply]
  · have hne : (1 : ℂ_[p]) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
    refine mul_left_cancel₀ hne ?_
    rw [one_sub_mul_qBracket, qPow_padicInt_eq_padicQPow hu ξ,
      PadicInt.one_sub_mul_padicQBracket]

/-- Continuity of `ξ ↦ qBracket u (x + ξ)` on `ℤ_[p]`. -/
theorem continuous_qBracket_add_padicInt {u x : ℂ_[p]} (hu : ‖u - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖u - 1‖ < Padic.expRadius p) :
    Continuous (fun ξ : ℤ_[p] ↦ qBracket u (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) := by
  have heq : (fun ξ : ℤ_[p] ↦ qBracket u (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) =
      fun ξ : ℤ_[p] ↦ qBracket u x +
        qPow u x * PadicInt.padicQBracket p u (hu.trans Padic.expRadius_lt_one) ξ := by
    funext ξ
    have hξ : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ * ‖u - 1‖ < Padic.expRadius p := by
      rw [norm_algebraMap']
      exact (mul_le_of_le_one_left (norm_nonneg _) ξ.norm_le_one).trans_lt hu
    rw [qBracket_add hu hx hξ, qBracket_padicInt_eq_padicQBracket hu ξ]
  rw [heq]
  exact continuous_const.add
    (continuous_const.mul (PadicInt.padicQBracket p u (hu.trans Padic.expRadius_lt_one)).continuous)

private lemma norm_exp_sub_one_sub_self_le {z : ℂ_[p]} (hz : ‖z‖ < Padic.expRadius p) :
    ‖Padic.exp z - 1 - z‖ ≤ ‖z‖ * (‖z‖ / Padic.expRadius p) := by
  have hs := (Padic.summable_exp_term (p := p) hz).sum_add_tsum_nat_add 2
  rw [← Padic.exp_def, Finset.sum_range_succ, Finset.sum_range_one] at hs
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    Nat.factorial_one, pow_one, one_mul] at hs
  rw [show Padic.exp z - 1 - z = ∑' k : ℕ, (((k + 2).factorial : ℂ_[p])⁻¹ * z ^ (k + 2)) by
    linear_combination -hs]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg z) (div_nonneg (norm_nonneg z) Padic.expRadius_pos.le)) fun k ↦ ?_
  have hfac := Padic.norm_inv_natCast_factorial_mul_expRadius_pow_sub_one_le_one
    (p := p) (K := ℂ_[p]) (k := k + 2) (by omega)
  simp only [show k + 2 - 1 = k + 1 by omega] at hfac
  have hrp : 0 < Padic.expRadius p := Padic.expRadius_pos
  have hq : ‖z‖ / Padic.expRadius p ≤ 1 := (div_le_one hrp).mpr hz.le
  have hq0 : 0 ≤ ‖z‖ / Padic.expRadius p := div_nonneg (norm_nonneg z) hrp.le
  have hpow_le : (‖z‖ / Padic.expRadius p) ^ (k + 1) ≤ ‖z‖ / Padic.expRadius p := by
    rw [pow_succ']
    exact mul_le_of_le_one_right hq0 (pow_le_one₀ hq0 hq)
  rw [norm_mul, norm_pow, pow_succ' ‖z‖ (k + 1)]
  have halg : ‖(((k + 2).factorial : ℂ_[p])⁻¹)‖ * (‖z‖ * ‖z‖ ^ (k + 1)) =
      ‖z‖ * (‖(((k + 2).factorial : ℂ_[p])⁻¹)‖ * Padic.expRadius p ^ (k + 1)) *
        (‖z‖ / Padic.expRadius p) ^ (k + 1) := by
    rw [div_pow]; field_simp [hrp.ne']
  rw [halg]
  calc ‖z‖ * (‖(((k + 2).factorial : ℂ_[p])⁻¹)‖ * Padic.expRadius p ^ (k + 1)) *
        (‖z‖ / Padic.expRadius p) ^ (k + 1)
    _ ≤ ‖z‖ * 1 * (‖z‖ / Padic.expRadius p) := mul_le_mul
        (mul_le_mul_of_nonneg_left hfac (norm_nonneg z)) hpow_le (by positivity) (by positivity)
    _ = ‖z‖ * (‖z‖ / Padic.expRadius p) := by rw [mul_one]

/-- Uniform linear approximation bound for `[x]_u` near `u = 1`:
`‖[x]_u - x‖ ≤ max ‖x‖ (‖x‖ ^ 2) * (‖u - 1‖ / expRadius p)` whenever `‖u - 1‖ < r_p` and
`‖x‖ * ‖u - 1‖ < r_p`. -/
theorem norm_qBracket_sub_le {u x : ℂ_[p]} (hu : ‖u - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * ‖u - 1‖ < Padic.expRadius p) :
    ‖qBracket u x - x‖ ≤ max ‖x‖ (‖x‖ ^ 2) * (‖u - 1‖ / Padic.expRadius p) := by
  by_cases hu1 : u = 1
  · subst hu1; simp
  · set w : ℂ_[p] := logOneAdd (u - 1)
    have hw_norm : ‖w‖ = ‖u - 1‖ := norm_logOneAdd_eq hu
    have hw_lt : ‖w‖ < Padic.expRadius p := by rwa [hw_norm]
    have hxw_lt : ‖x * w‖ < Padic.expRadius p := by rwa [norm_mul, hw_norm]
    have hexp_w : Padic.exp w = u := by rw [exp_logOneAdd hu, add_sub_cancel]
    have hne : Padic.exp w - 1 ≠ 0 := by rw [hexp_w]; exact sub_ne_zero.mpr hu1
    have hfrac : qBracket u x - x =
        ((Padic.exp (x * w) - 1 - x * w) - x * (Padic.exp w - 1 - w)) / (Padic.exp w - 1) := by
      rw [qBracket_eq_div hu1, qPow_def]
      have h1u : (1 : ℂ_[p]) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
      have h1w : (1 : ℂ_[p]) - u = -(Padic.exp w - 1) := by rw [hexp_w]; ring
      rw [h1w] at h1u ⊢
      field_simp [hne, h1u]; ring
    rw [hfrac, norm_div, Padic.norm_exp_sub_one_eq hw_lt, sub_eq_add_neg]
    have h1 : ‖Padic.exp (x * w) - 1 - x * w‖ ≤
        (‖x‖ ^ 2 * (‖w‖ / Padic.expRadius p)) * ‖w‖ := by
      have := norm_exp_sub_one_sub_self_le hxw_lt
      rw [norm_mul] at this
      exact this.trans_eq (by ring)
    have h2 : ‖-(x * (Padic.exp w - 1 - w))‖ ≤ (‖x‖ * (‖w‖ / Padic.expRadius p)) * ‖w‖ := by
      rw [norm_neg, norm_mul]
      exact (mul_le_mul_of_nonneg_left (norm_exp_sub_one_sub_self_le hw_lt)
        (norm_nonneg x)).trans_eq (by ring)
    have hw_pos : 0 < ‖w‖ := by rw [hw_norm]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hu1)
    rw [div_le_iff₀ hw_pos, hw_norm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine h1.trans ?_
      rw [hw_norm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (div_nonneg (norm_nonneg _) Padic.expRadius_pos.le)) (norm_nonneg _)
    · refine h2.trans ?_
      rw [hw_norm]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (div_nonneg (norm_nonneg _) Padic.expRadius_pos.le)) (norm_nonneg _)

/-- Limit $\lim_{q \to 1} [x]_q = x$ in $\mathbb{C}_p$. -/
theorem tendsto_qBracket_one (x : ℂ_[p]) :
    Tendsto (fun q : ℂ_[p] ↦ qBracket q x) (𝓝 1) (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M : ℝ := max 1 ‖x‖
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrad : 0 < Padic.expRadius p / M := div_pos Padic.expRadius_pos hM
  have hzero : Tendsto (fun q : ℂ_[p] ↦ max ‖x‖ (‖x‖ ^ 2) * (‖q - 1‖ / Padic.expRadius p))
      (𝓝 1) (𝓝 0) := by
    have hq0 : Tendsto (fun q : ℂ_[p] ↦ ‖q - 1‖) (𝓝 1) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
    simpa only [zero_div, mul_zero] using (hq0.div_const (Padic.expRadius p)).const_mul _
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) hrad] with q hq
  have hq_lt : ‖q - 1‖ < Padic.expRadius p / M := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hq
  have hq1 : ‖q - 1‖ < Padic.expRadius p :=
    hq_lt.trans_le (div_le_self Padic.expRadius_pos.le (le_max_left _ _))
  have hqx : ‖x‖ * ‖q - 1‖ < Padic.expRadius p := by
    calc ‖x‖ * ‖q - 1‖
      _ ≤ M * ‖q - 1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ < M * (Padic.expRadius p / M) := mul_lt_mul_of_pos_left hq_lt hM
      _ = Padic.expRadius p := mul_div_cancel₀ _ hM.ne'
  exact norm_qBracket_sub_le hq1 hqx

end QBracket

/-! ### 3. Unweighted and weighted fermionic $p$-adic $q$-integrals and shift identities -/

section WeightedFermionic

/-- The weighted fermionic $p$-adic $q$-integral
$I_{-u}(u^{-\xi} f(\xi)) = \int_{\mathbb{Z}_p} u^{-\xi} f(\xi)\, d\mu_{-u}(\xi)$
built directly on `PadicInt.fermionicQIntegral` for odd prime `p ≠ 2` and `‖u - 1‖ < 1`. -/
@[expose] noncomputable def weightedFermionicQIntegral (hp2 : p ≠ 2)
    (u : ℂ_[p]) (hu : ‖u - 1‖ < 1) (f : C(ℤ_[p], ℂ_[p])) : ℂ_[p] :=
  PadicInt.fermionicQIntegral p hp2 u hu
    ((PadicInt.padicQPow p u hu).comp ⟨fun ξ ↦ -ξ, continuous_neg⟩ * f)

/-- Definitional unfolding of `weightedFermionicQIntegral`. -/
theorem weightedFermionicQIntegral_def (hp2 : p ≠ 2) (u : ℂ_[p]) (hu : ‖u - 1‖ < 1)
    (f : C(ℤ_[p], ℂ_[p])) :
    weightedFermionicQIntegral hp2 u hu f =
      PadicInt.fermionicQIntegral p hp2 u hu
        ((PadicInt.padicQPow p u hu).comp ⟨fun ξ ↦ -ξ, continuous_neg⟩ * f) := rfl

/-- Exact factorization: for every odd prime `p ≠ 2`, `‖u - 1‖ < 1`, and `f : C(ℤ_[p], ℂ_[p])`,
$\int_{\mathbb{Z}_p} u^{-\xi} f(\xi)\, d\mu_{-u}(\xi) = \frac{1 + u}{2} \int_{\mathbb{Z}_p}
f(\xi)\, d\mu_{-1}(\xi)$. -/
theorem weightedFermionicQIntegral_eq_half_mul_fermionicIntegral (hp2 : p ≠ 2) {u : ℂ_[p]}
    (hu : ‖u - 1‖ < 1) (f : C(ℤ_[p], ℂ_[p])) :
    weightedFermionicQIntegral hp2 u hu f =
      ((1 + u) / 2) * PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f := by
  have hu0 : u ≠ 0 := PadicInt.ne_zero_of_norm_sub_one_lt_one hu
  have h2 : (1 + 1 : ℂ_[p]) ≠ 0 := by
    rw [one_add_one_eq_two]
    exact norm_ne_zero_iff.mp
      (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
  have hcoeff : Tendsto (fun N : ℕ ↦ (1 + u) / (1 + u ^ (p ^ N))) atTop (𝓝 ((1 + u) / 2)) := by
    rw [← one_add_one_eq_two]
    exact ((tendsto_const_nhds (x := (1 : ℂ_[p]) + u)).div
      ((tendsto_const_nhds (x := (1 : ℂ_[p]))).add
        (PadicInt.tendsto_pow_pow_prime (p := p) hu)) h2).congr fun _ ↦ rfl
  have hsum_eq : ∀ N : ℕ,
      PadicInt.fermionicQSum p u
        ((PadicInt.padicQPow p u hu).comp ⟨fun ξ ↦ -ξ, continuous_neg⟩ * f) N =
      ((1 + u) / (1 + u ^ (p ^ N))) *
        ∑ ξ ∈ Finset.range (p ^ N), (-1 : ℂ_[p]) ^ ξ • f (ξ : ℤ_[p]) := fun N ↦ by
    rw [PadicInt.fermionicQSum_def, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      PadicInt.padicQPow_neg, PadicInt.padicQPow_natCast, smul_eq_mul]
    rw [neg_eq_neg_one_mul u, mul_pow, ← mul_assoc, mul_assoc ((-1 : ℂ_[p]) ^ ξ),
      mul_inv_cancel₀ (pow_ne_zero ξ hu0), mul_one]
  exact tendsto_nhds_unique
    (PadicInt.tendsto_fermionicQSum hp2 hu _)
    ((hcoeff.mul (PadicInt.tendsto_fermionicSum hp2 (K := ℂ_[p]) f)).congr
      fun N ↦ (hsum_eq N).symm)

private lemma norm_padicQPow_sub_one_le {q : ℂ_[p]} (hq : ‖q - 1‖ < 1) :
    ‖PadicInt.padicQPow p q hq - 1‖ ≤ ‖q - 1‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro ξ
  have hs : Summable (fun k : ℕ ↦ TauCeti.padicIntAlgebraMap p ℂ_[p] (mahler k ξ) * (q - 1) ^ k) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hq) fun k ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (TauCeti.norm_padicIntAlgebraMap_le_one _)
  change ‖PadicInt.padicQPow p q hq ξ - 1‖ ≤ ‖q - 1‖
  rw [PadicInt.padicQPow_apply, hs.tsum_eq_zero_add]
  have h0 : TauCeti.padicIntAlgebraMap p ℂ_[p] (mahler 0 ξ) * (q - 1) ^ 0 = 1 := by
    simp [mahler_apply]
  rw [h0, add_sub_cancel_left]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k ↦ ?_
  rw [norm_mul, norm_pow, pow_succ]
  exact (mul_le_of_le_one_left (by positivity) (TauCeti.norm_padicIntAlgebraMap_le_one _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le))

/-- Unweighted fermionic $q \to 1$ continuity limit:
$\lim_{q \to 1} \int_{\mathbb{Z}_p} f(\xi)\, d\mu_{-q}(\xi) =
\int_{\mathbb{Z}_p} f(\xi)\, d\mu_{-1}(\xi)$ for every odd prime `p ≠ 2` and
`f : C(ℤ_[p], ℂ_[p])`. -/
theorem tendsto_fermionicQIntegral_one (hp2 : p ≠ 2) (f : C(ℤ_[p], ℂ_[p])) :
    Tendsto (fun q : ℂ_[p] ↦
        if hq : ‖q - 1‖ < 1 then PadicInt.fermionicQIntegral p hp2 q hq f else 0)
      (𝓝 1) (𝓝 (PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f)) := by
  have hid : Tendsto (fun q : ℂ_[p] ↦ ‖q - 1‖) (𝓝 (1 : ℂ_[p])) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp continuousAt_id.tendsto
  have h2 : (2 : ℂ_[p]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
  have hcoeff : Tendsto (fun q : ℂ_[p] ↦ (1 + q) / 2) (𝓝 1) (𝓝 1) := by
    have h : Tendsto (fun q : ℂ_[p] ↦ (1 + q) / 2) (𝓝 1) (𝓝 ((1 + 1) / 2)) :=
      ((continuousAt_const.add continuousAt_id).tendsto).div_const (2 : ℂ_[p])
    simpa only [one_add_one_eq_two, div_self h2] using h
  have hint : Tendsto (fun q : ℂ_[p] ↦
      if hq : ‖q - 1‖ < 1 then
        PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) (PadicInt.padicQPow p q hq * f)
      else 0) (𝓝 1) (𝓝 (PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using hid.const_mul ‖f‖)
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) one_pos] with q hq
    have hq1 : ‖q - 1‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hq
    rw [dite_eq_left_of_eq_true (eq_true hq1), ← map_sub]
    refine (PadicInt.norm_fermionicIntegral_le hp2 (K := ℂ_[p]) _).trans ?_
    rw [show PadicInt.padicQPow p q hq1 * f - f = (PadicInt.padicQPow p q hq1 - 1) * f by ring]
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_padicQPow_sub_one_le hq1) (norm_nonneg f)).trans_eq (mul_comm _ _))
  have hprod := hcoeff.mul hint
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) one_pos] with q hq
  have hq1 : ‖q - 1‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hq
  simp only [dite_eq_left_of_eq_true (eq_true hq1)]
  rw [← weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hq1,
    weightedFermionicQIntegral_def]
  congr 1; ext ξ
  simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    PadicInt.padicQPow_neg, ← mul_assoc,
    inv_mul_cancel₀ (PadicInt.padicQPow_ne_zero (p := p) q hq1 ξ), one_mul]

/-- Specialization at `u = 1`: `weightedFermionicQIntegral` reduces to
`PadicInt.fermionicIntegral`. -/
@[simp, grind =] theorem weightedFermionicQIntegral_one (hp2 : p ≠ 2) {hu : ‖(1 : ℂ_[p]) - 1‖ < 1}
    (f : C(ℤ_[p], ℂ_[p])) :
    weightedFermionicQIntegral hp2 (1 : ℂ_[p]) hu f =
      PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f := by
  have h2 : (2 : ℂ_[p]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
  rw [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu f, one_add_one_eq_two,
    div_self h2, one_mul]

/-- Additivity of `weightedFermionicQIntegral` in `f`. -/
theorem weightedFermionicQIntegral_add (hp2 : p ≠ 2) {u : ℂ_[p]} (hu : ‖u - 1‖ < 1)
    (f g : C(ℤ_[p], ℂ_[p])) :
    weightedFermionicQIntegral hp2 u hu (f + g) =
      weightedFermionicQIntegral hp2 u hu f + weightedFermionicQIntegral hp2 u hu g := by
  simp only [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu, map_add, mul_add]

/-- Subtraction law for `weightedFermionicQIntegral`. -/
theorem weightedFermionicQIntegral_sub (hp2 : p ≠ 2) {u : ℂ_[p]} (hu : ‖u - 1‖ < 1)
    (f g : C(ℤ_[p], ℂ_[p])) :
    weightedFermionicQIntegral hp2 u hu (f - g) =
      weightedFermionicQIntegral hp2 u hu f - weightedFermionicQIntegral hp2 u hu g := by
  simp only [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu, map_sub, mul_sub]

/-- Scalar homogeneity of `weightedFermionicQIntegral`. -/
theorem weightedFermionicQIntegral_smul (hp2 : p ≠ 2) {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) (c : ℂ_[p])
    (f : C(ℤ_[p], ℂ_[p])) :
    weightedFermionicQIntegral hp2 u hu (c • f) =
      c * weightedFermionicQIntegral hp2 u hu f := by
  simp only [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu, map_smul, smul_eq_mul]
  ring

/-- Constant evaluation: `∫_{ℤ_p} u^{-ξ} c dμ_{-u}(ξ) = ((1 + u) / 2) * c`. -/
@[simp, grind =] theorem weightedFermionicQIntegral_const (hp2 : p ≠ 2) {u : ℂ_[p]}
    (hu : ‖u - 1‖ < 1) (c : ℂ_[p]) :
    weightedFermionicQIntegral hp2 u hu (ContinuousMap.const ℤ_[p] c) = ((1 + u) / 2) * c := by
  rw [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu,
    PadicInt.fermionicIntegral_const]

/-- Norm bound `‖weightedFermionicQIntegral hp2 u hu f‖ ≤ ‖f‖`. -/
theorem norm_weightedFermionicQIntegral_le (hp2 : p ≠ 2) {u : ℂ_[p]} (hu : ‖u - 1‖ < 1)
    (f : C(ℤ_[p], ℂ_[p])) : ‖weightedFermionicQIntegral hp2 u hu f‖ ≤ ‖f‖ := by
  rw [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu, norm_mul, norm_div,
    show ‖1 + u‖ = 1 by simpa only [zpow_one] using PadicInt.norm_one_add_zpow_eq_one hp2 hu 1,
    PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2, div_one, one_mul]
  exact PadicInt.norm_fermionicIntegral_le hp2 (K := ℂ_[p]) f

/-- Termwise `tsum` integration for `weightedFermionicQIntegral` when `‖f n‖ → 0`. -/
theorem weightedFermionicQIntegral_tsum_apply (hp2 : p ≠ 2) {u : ℂ_[p]} (hu : ‖u - 1‖ < 1)
    {f : ℕ → C(ℤ_[p], ℂ_[p])} (hf : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0))
    (hc : Continuous fun x : ℤ_[p] ↦ ∑' n, f n x) :
    weightedFermionicQIntegral hp2 u hu ⟨fun x ↦ ∑' n, f n x, hc⟩ =
      ∑' n, weightedFermionicQIntegral hp2 u hu (f n) := by
  simp_rw [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu]
  rw [PadicInt.fermionicIntegral_tsum_apply hp2 (K := ℂ_[p]) hf hc, tsum_mul_left]

/-- Unit-shift identity for the weighted fermionic $p$-adic $q$-integral:
`I_{-q^β}(q^{-β ξ} f(ξ + 1)) + I_{-q^β}(q^{-β ξ} f(ξ)) = [2]_{q^β} * f 0`. -/
theorem weightedFermionicQIntegral_shift_add (hp2 : p ≠ 2) {q β : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p)
    (f : C(ℤ_[p], ℂ_[p])) :
    let u := qPow q β
    let hu : ‖u - 1‖ < 1 := (norm_qPow_sub_one_eq hq hβ).trans_lt (hβ.trans Padic.expRadius_lt_one)
    weightedFermionicQIntegral hp2 u hu (f.comp ⟨fun ξ ↦ ξ + 1, by fun_prop⟩) +
      weightedFermionicQIntegral hp2 u hu f = qBracket u (2 : ℂ_[p]) * f 0 := by
  intro u hu
  have hu_r : ‖u - 1‖ < Padic.expRadius p := by rwa [norm_qPow_sub_one_eq hq hβ]
  have h2 : (2 : ℂ_[p]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
  rw [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu,
    weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu, ← mul_add,
    PadicInt.fermionicIntegral_shift_add hp2 (K := ℂ_[p]) f, smul_eq_mul, qBracket_two hu_r]
  field_simp [h2]

/-- General $n$-step shift identity ($n \ge 1$) for the weighted fermionic $p$-adic $q$-integral:
`I_{-q^β}(q^{-β ξ} f(ξ + n)) + (-1)^(n - 1) * I_{-q^β}(q^{-β ξ} f(ξ)) = [2]_{q^β} *`
`∑_{l=0}^{n-1} (-1)^(n - 1 - l) f(l)`. -/
theorem weightedFermionicQIntegral_add_natCast (hp2 : p ≠ 2) {q β : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p)
    (f : C(ℤ_[p], ℂ_[p])) {n : ℕ} (hn : 1 ≤ n) :
    let u := qPow q β
    let hu : ‖u - 1‖ < 1 := (norm_qPow_sub_one_eq hq hβ).trans_lt (hβ.trans Padic.expRadius_lt_one)
    weightedFermionicQIntegral hp2 u hu (f.comp ⟨fun ξ ↦ ξ + (n : ℤ_[p]), by fun_prop⟩) +
        (-1 : ℂ_[p]) ^ (n - 1) * weightedFermionicQIntegral hp2 u hu f =
      qBracket u (2 : ℂ_[p]) *
        ∑ l ∈ Finset.range n, (-1 : ℂ_[p]) ^ (n - 1 - l) * f (l : ℤ_[p]) := by
  intro u hu
  have hu_r : ‖u - 1‖ < Padic.expRadius p := by rwa [norm_qPow_sub_one_eq hq hβ]
  have h2 : (2 : ℂ_[p]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
  have hstep := PadicInt.fermionicIntegral_add_natCast hp2 (K := ℂ_[p]) f n
  simp only [smul_eq_mul] at hstep
  have hmul := congrArg (fun z : ℂ_[p] ↦ (-1 : ℂ_[p]) ^ (n - 1) * z) hstep
  have hpow_neg1 : (-1 : ℂ_[p]) ^ (n - 1) * (-1 : ℂ_[p]) ^ n = -1 := by
    rw [← pow_add, show n - 1 + n = 2 * (n - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  have hpow_l : ∀ l ∈ Finset.range n,
      (-1 : ℂ_[p]) ^ (n - 1) * ((-1 : ℂ_[p]) ^ l * f (l : ℤ_[p])) =
        (-1 : ℂ_[p]) ^ (n - 1 - l) * f (l : ℤ_[p]) := fun l hl ↦ by
    have hln : l ≤ n - 1 := by have := Finset.mem_range.mp hl; omega
    rw [← mul_assoc, ← pow_add]
    congr 1
    rw [show n - 1 + l = (n - 1 - l) + 2 * l by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  rw [mul_add, ← mul_assoc, hpow_neg1, neg_one_mul, mul_left_comm ((-1 : ℂ_[p]) ^ (n - 1)) 2,
    Finset.mul_sum, Finset.sum_congr rfl hpow_l] at hmul
  have hbase :
      PadicInt.fermionicIntegral p hp2 (K := ℂ_[p])
          (f.comp ⟨fun ξ ↦ ξ + (n : ℤ_[p]), by fun_prop⟩) +
        (-1 : ℂ_[p]) ^ (n - 1) * PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f =
      2 * ∑ l ∈ Finset.range n, (-1 : ℂ_[p]) ^ (n - 1 - l) * f (l : ℤ_[p]) := by
    linear_combination -hmul
  rw [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu,
    weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu,
    mul_left_comm ((-1 : ℂ_[p]) ^ (n - 1)), ← mul_add, hbase, qBracket_two hu_r]
  field_simp [h2]

/-- Continuity of the weighted fermionic $p$-adic $q$-integral at $u = 1$:
$\lim_{u \to 1} \int_{\mathbb{Z}_p} u^{-\xi} f(\xi)\, d\mu_{-u}(\xi) =
\int_{\mathbb{Z}_p} f(\xi)\, d\mu_{-1}(\xi)$ for any odd prime `p ≠ 2` and `f : C(ℤ_[p], ℂ_[p])`. -/
theorem tendsto_weightedFermionicQIntegral_one (hp2 : p ≠ 2) (f : C(ℤ_[p], ℂ_[p])) :
    Tendsto (fun u : ℂ_[p] ↦
        if hu : ‖u - 1‖ < 1 then weightedFermionicQIntegral hp2 u hu f else 0)
      (𝓝 1) (𝓝 (PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f)) := by
  have h2 : (2 : ℂ_[p]) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
  have hlim : Tendsto (fun u : ℂ_[p] ↦
      ((1 + u) / 2) * PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f)
      (𝓝 1) (𝓝 (PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f)) := by
    have hcoeff : Tendsto (fun u : ℂ_[p] ↦ (1 + u) / 2) (𝓝 1) (𝓝 1) := by
      have h : Tendsto (fun u : ℂ_[p] ↦ (1 + u) / 2) (𝓝 1) (𝓝 ((1 + 1) / 2)) :=
        ((continuousAt_const.add continuousAt_id).tendsto).div_const (2 : ℂ_[p])
      simpa only [one_add_one_eq_two, div_self h2] using h
    simpa only [one_mul] using hcoeff.mul_const _
  refine hlim.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) one_pos] with u hu
  have hu1 : ‖u - 1‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hu
  rw [dite_eq_left_of_eq_true (eq_true hu1),
    weightedFermionicQIntegral_eq_half_mul_fermionicIntegral hp2 hu1 f]

/-- Continuity at $q = 1$ with weight $\beta$:
$\lim_{q \to 1} \int_{\mathbb{Z}_p} q^{-\beta \xi} f(\xi)\, d\mu_{-q^\beta}(\xi) =
\int_{\mathbb{Z}_p} f(\xi)\, d\mu_{-1}(\xi)$. -/
theorem tendsto_weightedFermionicQIntegral_qPow_one (hp2 : p ≠ 2) (β : ℂ_[p])
    (f : C(ℤ_[p], ℂ_[p])) :
    Tendsto (fun q : ℂ_[p] ↦
        if h : ‖q - 1‖ < Padic.expRadius p ∧ ‖β‖ * ‖q - 1‖ < Padic.expRadius p then
          weightedFermionicQIntegral hp2 (qPow q β)
            ((norm_qPow_sub_one_eq h.1 h.2).trans_lt (h.2.trans Padic.expRadius_lt_one)) f
        else 0)
      (𝓝 1) (𝓝 (PadicInt.fermionicIntegral p hp2 (K := ℂ_[p]) f)) := by
  have hid : Tendsto (fun q : ℂ_[p] ↦ ‖q - 1‖) (𝓝 (1 : ℂ_[p])) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp continuousAt_id.tendsto
  have hpow : Tendsto (fun q : ℂ_[p] ↦ qPow q β) (𝓝 1) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set S : ℝ := max 1 ‖β‖
    have hS : 0 < S := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hrad : 0 < Padic.expRadius p / S := div_pos Padic.expRadius_pos hS
    have hzero : Tendsto (fun q : ℂ_[p] ↦ ‖β‖ * ‖q - 1‖) (𝓝 1) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul ‖β‖
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) hrad] with q hq
    have hq_lt : ‖q - 1‖ < Padic.expRadius p / S := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hq
    have hq1 : ‖q - 1‖ < Padic.expRadius p :=
      hq_lt.trans_le (div_le_self Padic.expRadius_pos.le (le_max_left _ _))
    have hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p := by
      calc ‖β‖ * ‖q - 1‖
        _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
        _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
        _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
    rw [norm_qPow_sub_one_eq hq1 hβ]
  have hcomp := (tendsto_weightedFermionicQIntegral_one hp2 f).comp hpow
  refine hcomp.congr' ?_
  set S : ℝ := max 1 ‖β‖
  have hS : 0 < S := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrad : 0 < Padic.expRadius p / S := div_pos (Padic.expRadius_pos (p := p)) hS
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) hrad] with q hq
  have hq_lt : ‖q - 1‖ < Padic.expRadius p / S := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hq
  have hq1 : ‖q - 1‖ < Padic.expRadius p :=
    hq_lt.trans_le (div_le_self Padic.expRadius_pos.le (le_max_left _ _))
  have hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p := by
    calc ‖β‖ * ‖q - 1‖
      _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
      _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
  have hu1 : ‖qPow q β - 1‖ < 1 :=
    (norm_qPow_sub_one_eq hq1 hβ).trans_lt (hβ.trans Padic.expRadius_lt_one)
  have hmem : ‖q - 1‖ < Padic.expRadius p ∧ ‖β‖ * ‖q - 1‖ < Padic.expRadius p := ⟨hq1, hβ⟩
  simp only [Function.comp_apply, dite_eq_left_of_eq_true (eq_true hu1),
    dite_eq_left_of_eq_true (eq_true hmem)]

end WeightedFermionic

/-! ### 4. Bosonic $p$-adic $q$-distribution, $q$-integral, and Volkenborn limit -/

section BosonicQIntegral

/-- Bosonic $p$-adic $q$-distribution weight $\mu_q(x + p^N \mathbb{Z}_p) = q^x / [p^N]_q$ on
cosets $x + p^N \mathbb{Z}_p$ ($x \in \mathbb{N}$). -/
@[expose] noncomputable def bosonicQDist (q : ℂ_[p]) (N x : ℕ) : ℂ_[p] :=
  q ^ x / QAnalogue.qInt q (p ^ N)

/-- Definitional unfolding of `bosonicQDist`. -/
theorem bosonicQDist_def (q : ℂ_[p]) (N x : ℕ) :
    bosonicQDist q N x = q ^ x / QAnalogue.qInt q (p ^ N) := rfl

/-- Projective distribution compatibility of $\mu_q$:
$\sum_{j=0}^{p-1} \mu_q(r + p^N j + p^{N+1} \mathbb{Z}_p) = \mu_q(r + p^N \mathbb{Z}_p)$
whenever $[p^{N+1}]_q \ne 0$. -/
theorem bosonicQDist_sum {q : ℂ_[p]} {N : ℕ} (hqN : QAnalogue.qInt q (p ^ (N + 1)) ≠ 0) (r : ℕ) :
    ∑ j ∈ Finset.range p, bosonicQDist q (N + 1) (r + p ^ N * j) = bosonicQDist q N r := by
  have hmul : QAnalogue.qInt q (p ^ (N + 1)) =
      QAnalogue.qInt q (p ^ N) * QAnalogue.qInt (q ^ (p ^ N)) p := by
    rw [pow_succ]; exact QAnalogue.qInt_mul q (p ^ N) p
  have hqM : QAnalogue.qInt q (p ^ N) ≠ 0 := left_ne_zero_of_mul (hmul ▸ hqN)
  have hqP : QAnalogue.qInt (q ^ (p ^ N)) p ≠ 0 := right_ne_zero_of_mul (hmul ▸ hqN)
  simp only [bosonicQDist_def, ← Finset.sum_div]
  have hsum : ∑ j ∈ Finset.range p, q ^ (r + p ^ N * j) =
      q ^ r * QAnalogue.qInt (q ^ (p ^ N)) p := by
    rw [QAnalogue.qInt_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add, pow_mul]
  rw [hsum, hmul]
  field_simp [hqM, hqP]

/-- The $N$-th bosonic $p$-adic $q$-integral approximation sum
`S_{q,N}(f) = ([p^N]_q)⁻¹ * ∑_{x = 0}^{p^N - 1} f(x) q^x`. When `q = 1`, `[p^N]_1 = p^N` so this
agrees with `PadicInt.volkenbornSum f N`. -/
@[expose] noncomputable def bosonicQSum (q : ℂ_[p]) (f : ℤ_[p] → ℂ_[p]) (N : ℕ) : ℂ_[p] :=
  (QAnalogue.qInt q (p ^ N))⁻¹ * ∑ x ∈ Finset.range (p ^ N), f (x : ℤ_[p]) * q ^ x

/-- Definitional unfolding of `bosonicQSum`. -/
theorem bosonicQSum_def (q : ℂ_[p]) (f : ℤ_[p] → ℂ_[p]) (N : ℕ) :
    bosonicQSum q f N =
      (QAnalogue.qInt q (p ^ N))⁻¹ * ∑ x ∈ Finset.range (p ^ N), f (x : ℤ_[p]) * q ^ x := rfl

/-- At `q = 1`, `bosonicQSum 1 f N` equals the Volkenborn partial average
`PadicInt.volkenbornSum f N`. -/
@[simp, grind =] theorem bosonicQSum_one (f : ℤ_[p] → ℂ_[p]) (N : ℕ) :
    bosonicQSum (1 : ℂ_[p]) f N = PadicInt.volkenbornSum f N := by
  rw [bosonicQSum_def, QAnalogue.qInt_one_left, PadicInt.volkenbornSum_def,
    Algebra.smul_def, map_inv₀, map_pow, map_natCast, Nat.cast_pow]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one]

/-- When `‖q - 1‖ < expRadius p`, `[p^N]_q` agrees with `qBracket q (p ^ N)`. -/
theorem qInt_pow_eq_qBracket {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    QAnalogue.qInt q (p ^ N) = qBracket q ((p ^ N : ℕ) : ℂ_[p]) := by
  by_cases hq1 : q = 1
  · subst hq1; simp
  · refine mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hq1)) ?_
    rw [QAnalogue.one_sub_mul_qInt, one_sub_mul_qBracket, qPow_natCast hq]

/-- Predicate asserting that the bosonic $p$-adic $q$-integral of `f` equals `I`. -/
@[expose] def HasBosonicQIntegral (q : ℂ_[p]) (f : ℤ_[p] → ℂ_[p]) (I : ℂ_[p]) : Prop :=
  Tendsto (bosonicQSum q f) atTop (𝓝 I)

/-- Bosonic $p$-adic $q$-integral $I_q(f) = \int_{\mathbb{Z}_p} f(x)\, d\mu_q(x)$ as the limit
of `bosonicQSum q f N` as `N → ∞`. -/
@[expose] noncomputable def bosonicQIntegral (q : ℂ_[p]) (f : ℤ_[p] → ℂ_[p]) : ℂ_[p] :=
  limUnder atTop (bosonicQSum q f)

/-- Definitional unfolding of `bosonicQIntegral`. -/
theorem bosonicQIntegral_def (q : ℂ_[p]) (f : ℤ_[p] → ℂ_[p]) :
    bosonicQIntegral q f = limUnder atTop (bosonicQSum q f) := rfl

private lemma norm_qInt_prime_pow_eq {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    ‖QAnalogue.qInt q (p ^ N)‖ = (p : ℝ) ^ (-(N : ℤ)) := by
  rw [qInt_pow_eq_qBracket hq N]
  have hpn : ‖((p ^ N : ℕ) : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p :=
    (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[p] (p ^ N))).trans_lt hq
  rw [norm_qBracket_eq hq hpn, Nat.cast_pow, norm_pow, PadicComplex.norm_p, inv_pow,
    zpow_neg, zpow_natCast]

private lemma qInt_prime_pow_ne_zero {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    QAnalogue.qInt q (p ^ N) ≠ 0 :=
  norm_ne_zero_iff.mp (by
    rw [norm_qInt_prime_pow_eq hq N]
    exact (zpow_pos (by exact_mod_cast hp.out.pos) _).ne')

/-- Projective distribution compatibility of $\mu_q$ on the analytic $q$-power disc
`‖q - 1‖ < expRadius p`. -/
theorem bosonicQDist_sum_of_norm_lt_expRadius {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (N r : ℕ) :
    ∑ j ∈ Finset.range p, bosonicQDist q (N + 1) (r + p ^ N * j) = bosonicQDist q N r :=
  bosonicQDist_sum (qInt_prime_pow_ne_zero hq (N + 1)) r

private lemma sum_range_mul_split_q {G : Type*} [AddCommMonoid G] (g : ℕ → G) (M Q : ℕ) :
    ∑ k ∈ Finset.range (M * Q), g k =
      ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range Q, g (r + M * j) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (M * Q) r]

private lemma bosonicQSum_succ_sub_diff {f : ℤ_[p] → ℂ_[p]}
    (hf : PadicInt.ContDiffOne f)
    {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    bosonicQSum q f (N + 1) - bosonicQSum q f N =
      (QAnalogue.qInt q (p ^ (N + 1)))⁻¹ *
        ∑ r ∈ Finset.range (p ^ N), ∑ j ∈ Finset.range p,
          ((p ^ N * j : ℕ) : ℂ_[p]) * q ^ (r + p ^ N * j) *
            hf.quotient (((r + p ^ N * j : ℕ) : ℤ_[p]), r) := by
  set M := p ^ N
  have hsplit : ∑ x ∈ Finset.range (p ^ (N + 1)), f (x : ℤ_[p]) * q ^ x =
      ∑ r ∈ Finset.range M,
        ∑ j ∈ Finset.range p, f ((r + M * j : ℕ) : ℤ_[p]) * q ^ (r + M * j) := by
    rw [pow_succ, sum_range_mul_split_q]
  have hmul_q : QAnalogue.qInt q (p ^ (N + 1)) = QAnalogue.qInt q M * QAnalogue.qInt (q ^ M) p := by
    rw [pow_succ]; exact QAnalogue.qInt_mul q M p
  have hM_ne : QAnalogue.qInt q M ≠ 0 := qInt_prime_pow_ne_zero hq N
  have hN1_ne : QAnalogue.qInt q (p ^ (N + 1)) ≠ 0 := qInt_prime_pow_ne_zero hq (N + 1)
  have hqsum_p : (∑ j ∈ Finset.range p, (q ^ M) ^ j) =
      QAnalogue.qInt q (p ^ (N + 1)) / QAnalogue.qInt q M := by
    rw [← QAnalogue.qInt_def, eq_div_iff hM_ne, mul_comm, ← hmul_q]
  have hsecond : bosonicQSum q f N =
      (QAnalogue.qInt q (p ^ (N + 1)))⁻¹ *
        ∑ r ∈ Finset.range M, ∑ j ∈ Finset.range p, f (r : ℤ_[p]) * q ^ (r + M * j) := by
    rw [bosonicQSum_def, show p ^ N = M from rfl]
    have hfac : (∑ r ∈ Finset.range M, ∑ j ∈ Finset.range p, f (r : ℤ_[p]) * q ^ (r + M * j)) =
        (∑ j ∈ Finset.range p, (q ^ M) ^ j) * ∑ r ∈ Finset.range M, f (r : ℤ_[p]) * q ^ r := by
      rw [Finset.sum_mul]
      rw [show (∑ x ∈ Finset.range p, (q ^ M) ^ x * ∑ r ∈ Finset.range M, f (r : ℤ_[p]) * q ^ r) =
          ∑ x ∈ Finset.range p, ∑ r ∈ Finset.range M,
            ((q ^ M) ^ x * (f (r : ℤ_[p]) * q ^ r)) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, pow_mul]; ring
    rw [hfac, hqsum_p]
    field_simp [hM_ne, hN1_ne]
  rw [bosonicQSum_def, hsplit, hsecond, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_mul, hf.sub_eq_smul_quotient _ r, Algebra.smul_def,
    show (((((r + M * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) : ℤ_[p]) : ℚ_[p])) =
        ((M * j : ℕ) : ℚ_[p]) by rw [PadicInt.coe_sub]; push_cast; ring,
    map_natCast]
  ring

private lemma norm_bosonicQSum_succ_sub_le {f : ℤ_[p] → ℂ_[p]}
    (hf : PadicInt.ContDiffOne f)
    {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    ‖bosonicQSum q f (N + 1) - bosonicQSum q f N‖ ≤ (p : ℝ) * ‖hf.quotient‖ := by
  set M := p ^ N
  have h1 : ‖q‖ = 1 := PadicInt.norm_eq_one_of_norm_sub_one_lt_one (hq.trans Padic.expRadius_lt_one)
  rw [bosonicQSum_succ_sub_diff hf hq N, norm_mul, norm_inv, norm_qInt_prime_pow_eq hq (N + 1),
    zpow_neg, inv_inv, zpow_natCast, pow_succ]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hsum_le : ‖∑ r ∈ Finset.range M, ∑ j ∈ Finset.range p,
        ((M * j : ℕ) : ℂ_[p]) * q ^ (r + M * j) * hf.quotient (((r + M * j : ℕ) : ℤ_[p]), r)‖ ≤
      (p : ℝ) ^ (-(N : ℤ)) * ‖hf.quotient‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r _ ↦
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
    rw [norm_mul, norm_mul, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, PadicComplex.norm_p,
      norm_pow, h1, one_pow, mul_one, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact mul_le_mul (mul_le_of_le_one_right (by positivity)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[p] j)) (hf.quotient.norm_coe_le_norm _)
      (norm_nonneg _) (by positivity)
  calc ((p : ℝ) ^ N * (p : ℝ)) * ‖∑ r ∈ Finset.range M, ∑ j ∈ Finset.range p,
        ((M * j : ℕ) : ℂ_[p]) * q ^ (r + M * j) * hf.quotient (((r + M * j : ℕ) : ℤ_[p]), r)‖
    _ ≤ ((p : ℝ) ^ N * (p : ℝ)) * ((p : ℝ) ^ (-(N : ℤ)) * ‖hf.quotient‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (p : ℝ) * ‖hf.quotient‖ := by
        rw [zpow_neg, zpow_natCast]; field_simp [hp_pos.ne']

/-- Uniform norm bound `‖bosonicQSum q f N‖ ≤ max ‖f 0‖ (p * ‖hf.quotient‖)` for any
`f ∈ UD(ℤ_[p])` (`PadicInt.ContDiffOne`) on `‖q - 1‖ < expRadius p`. -/
theorem norm_bosonicQSum_le {f : ℤ_[p] → ℂ_[p]} (hf : PadicInt.ContDiffOne f)
    {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    ‖bosonicQSum q f N‖ ≤ max ‖f 0‖ ((p : ℝ) * ‖hf.quotient‖) := by
  induction N with
  | zero =>
    rw [bosonicQSum_def, pow_zero, QAnalogue.qInt_one_right, inv_one, one_mul,
      Finset.range_one, Finset.sum_singleton, Nat.cast_zero, pow_zero, mul_one]
    exact le_max_left _ _
  | succ N ih =>
    rw [show bosonicQSum q f (N + 1) = bosonicQSum q f N +
        (bosonicQSum q f (N + 1) - bosonicQSum q f N) by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ih ((norm_bosonicQSum_succ_sub_le hf hq N).trans (le_max_right _ _)))

private lemma bosonicQSum_succ_sub_split {f : ℤ_[p] → ℂ_[p]}
    (hf : PadicInt.ContDiffOne f)
    {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (N : ℕ) :
    bosonicQSum q f (N + 1) - bosonicQSum q f N =
      (QAnalogue.qInt q (p ^ (N + 1)))⁻¹ * ((p ^ N : ℕ) : ℂ_[p]) *
        (∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j) *
        (∑ r ∈ Finset.range (p ^ N), q ^ r * hf.quotient (r, r)) +
      (QAnalogue.qInt q (p ^ (N + 1)))⁻¹ *
        ∑ r ∈ Finset.range (p ^ N), ∑ j ∈ Finset.range p,
          ((p ^ N * j : ℕ) : ℂ_[p]) * q ^ (r + p ^ N * j) *
            (hf.quotient (((r + p ^ N * j : ℕ) : ℤ_[p]), r) - hf.quotient (r, r)) := by
  rw [bosonicQSum_succ_sub_diff hf hq N]
  have h1 :
      ((p ^ N : ℕ) : ℂ_[p]) * (∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j) *
          (∑ r ∈ Finset.range (p ^ N), q ^ r * hf.quotient (r, r)) =
        ∑ r ∈ Finset.range (p ^ N), ∑ j ∈ Finset.range p,
          ((p ^ N * j : ℕ) : ℂ_[p]) * q ^ (r + p ^ N * j) * hf.quotient (r, r) := by
    rw [mul_assoc, Finset.mul_sum _ _ _]
    have hexp :
        (∑ r ∈ Finset.range (p ^ N),
            ((p ^ N : ℕ) : ℂ_[p]) * ((∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j) *
              (q ^ r * hf.quotient (r, r)))) =
          ∑ r ∈ Finset.range (p ^ N), ∑ j ∈ Finset.range p,
            ((p ^ N : ℕ) : ℂ_[p]) * ((j : ℂ_[p]) * (q ^ (p ^ N)) ^ j *
              (q ^ r * hf.quotient (r, r))) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul, Finset.mul_sum _ _ _]
    have hmul_c :
        ((p ^ N : ℕ) : ℂ_[p]) * ∑ r ∈ Finset.range (p ^ N),
            (∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j) *
              (q ^ r * hf.quotient (r, r)) =
          ∑ r ∈ Finset.range (p ^ N),
            ((p ^ N : ℕ) : ℂ_[p]) * ((∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j) *
              (q ^ r * hf.quotient (r, r))) :=
      Finset.mul_sum _ _ _
    rw [← hmul_c] at hexp
    rw [hexp]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_mul, pow_add, pow_mul]; ring
  rw [mul_assoc (QAnalogue.qInt q (p ^ (N + 1)))⁻¹ ((p ^ N : ℕ) : ℂ_[p]),
    mul_assoc (QAnalogue.qInt q (p ^ (N + 1)))⁻¹, h1, ← mul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Every `f ∈ UD(ℤ_[p])` (`PadicInt.ContDiffOne`) has a Cauchy sequence of bosonic $q$-sums
on `‖q - 1‖ < expRadius p`. -/
theorem cauchySeq_bosonicQSum {f : ℤ_[p] → ℂ_[p]}
    (hf : PadicInt.ContDiffOne f) {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) :
    CauchySeq (bosonicQSum q f) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hq1 : ‖q - 1‖ < 1 := hq.trans Padic.expRadius_lt_one
  have hqnorm : ‖q‖ = 1 := PadicInt.norm_eq_one_of_norm_sub_one_lt_one hq1
  let g : C(ℤ_[p], ℂ_[p]) :=
    (PadicInt.padicQPow p q hq1) * ⟨fun x : ℤ_[p] ↦ hf.quotient (x, x),
      hf.quotient.continuous.comp (continuous_id.prodMk continuous_id)⟩
  have hg_sum : Tendsto (fun N : ℕ ↦ ∑ r ∈ Finset.range (p ^ N), g (r : ℤ_[p])) atTop (𝓝 0) :=
    PadicInt.tendsto_sum_range_pow_zero g
  have hg_term : ∀ r : ℕ, g (r : ℤ_[p]) = q ^ r * hf.quotient (r, r) := fun r ↦ by
    simp [g, PadicInt.padicQPow_natCast]
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨δ, hδpos, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf.quotient.continuous)
    (ε / (2 * p)) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hg_sum) (ε / (2 * p)) (div_pos hε (by positivity))
  have hstep : ∀ N ≥ max N₀ N₁, ‖bosonicQSum q f (N + 1) - bosonicQSum q f N‖ ≤ ε / 2 := by
    intro N hN
    have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    have hNN₁ : N₁ ≤ N := (le_max_right _ _).trans hN
    rw [bosonicQSum_succ_sub_split hf hq N]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · have hlt := hN₁ N hNN₁
      rw [dist_zero_right] at hlt
      have heq_g : (∑ r ∈ Finset.range (p ^ N), q ^ r * hf.quotient (r, r)) =
          ∑ r ∈ Finset.range (p ^ N), g (r : ℤ_[p]) :=
        Finset.sum_congr rfl fun r _ ↦ (hg_term r).symm
      rw [heq_g, norm_mul, norm_mul, norm_mul, norm_inv, norm_qInt_prime_pow_eq hq (N + 1),
        Nat.cast_pow, norm_pow, PadicComplex.norm_p, zpow_neg, inv_inv, zpow_natCast, pow_succ]
      have hj_le : ‖∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j‖ ≤ 1 :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ by
          rw [norm_mul, norm_pow, norm_pow, hqnorm, one_pow, one_pow, mul_one]
          exact IsUltrametricDist.norm_natCast_le_one ℂ_[p] j
      rw [show (((p : ℝ) ^ N * (p : ℝ)) * ((p : ℝ)⁻¹) ^ N *
            ‖∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j‖) =
          (p : ℝ) * ‖∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j‖ by
          rw [inv_pow]; field_simp [hp_pos.ne']]
      calc (p : ℝ) * ‖∑ j ∈ Finset.range p, (j : ℂ_[p]) * (q ^ (p ^ N)) ^ j‖ *
            ‖∑ r ∈ Finset.range (p ^ N), g (r : ℤ_[p])‖
        _ ≤ (p : ℝ) * (ε / (2 * p)) :=
            mul_le_mul (mul_le_of_le_one_right hp_pos.le hj_le) hlt.le
              (norm_nonneg _) hp_pos.le
        _ = ε / 2 := by field_simp [hp_pos.ne']
    · rw [norm_mul, norm_inv, norm_qInt_prime_pow_eq hq (N + 1), zpow_neg, inv_inv, zpow_natCast,
        pow_succ]
      have hsum_le : ‖∑ r ∈ Finset.range (p ^ N), ∑ j ∈ Finset.range p,
            ((p ^ N * j : ℕ) : ℂ_[p]) * q ^ (r + p ^ N * j) *
              (hf.quotient (((r + p ^ N * j : ℕ) : ℤ_[p]), r) - hf.quotient (r, r))‖ ≤
          (p : ℝ) ^ (-(N : ℤ)) * (ε / (2 * p)) := by
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun r _ ↦
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦ ?_
        rw [norm_mul, norm_mul, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow, PadicComplex.norm_p,
          norm_pow, hqnorm, one_pow, mul_one, inv_pow, ← zpow_natCast, ← zpow_neg]
        have hdist : dist (((r + p ^ N * j : ℕ) : ℤ_[p]), (r : ℤ_[p])) ((r : ℤ_[p]), r) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
            show ((r + p ^ N * j : ℕ) : ℤ_[p]) - (r : ℤ_[p]) =
                (p : ℤ_[p]) ^ N * (j : ℤ_[p]) by push_cast; ring,
            norm_mul, PadicInt.norm_p_pow]
          exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _)
            (PadicInt.norm_le_one _)).trans (zpow_le_zpow_right₀
              (by exact_mod_cast hp.out.one_lt.le) (by omega))).trans_lt hN₀
        exact mul_le_mul (mul_le_of_le_one_right (by positivity)
          (IsUltrametricDist.norm_natCast_le_one ℂ_[p] j))
          (by rw [← dist_eq_norm]; exact (huc hdist).le) (norm_nonneg _) (by positivity)
      calc ((p : ℝ) ^ N * (p : ℝ)) * ‖∑ r ∈ Finset.range (p ^ N), ∑ j ∈ Finset.range p,
            ((p ^ N * j : ℕ) : ℂ_[p]) * q ^ (r + p ^ N * j) *
              (hf.quotient (((r + p ^ N * j : ℕ) : ℤ_[p]), r) - hf.quotient (r, r))‖
        _ ≤ ((p : ℝ) ^ N * (p : ℝ)) * ((p : ℝ) ^ (-(N : ℤ)) * (ε / (2 * p))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ε / 2 := by rw [zpow_neg, zpow_natCast]; field_simp [hp_pos.ne']
  have hmono : ∀ a b, max N₀ N₁ ≤ a → a ≤ b →
      dist (bosonicQSum q f b) (bosonicQSum q f a) ≤ ε / 2 := fun a b ha hab ↦ by
    induction b with
    | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simpa using (half_pos hε).le
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simpa using (half_pos hε).le
      · exact (dist_triangle_max _ (bosonicQSum q f b) _).trans (max_le
          (by rw [dist_eq_norm]; exact hstep b (ha.trans (Nat.lt_succ_iff.mp hlt)))
          (ih (Nat.lt_succ_iff.mp hlt)))
  exact ⟨max N₀ N₁, fun m hm n hn ↦ by
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]; exact (hmono m n hm hmn).trans_lt (half_lt_self hε)
    · exact (hmono n m hn hnm).trans_lt (half_lt_self hε)⟩

/-- Every `f ∈ UD(ℤ_[p])` (`PadicInt.ContDiffOne`) is bosonic $q$-integrable on
`‖q - 1‖ < expRadius p`. -/
theorem hasBosonicQIntegral {f : ℤ_[p] → ℂ_[p]} (hf : PadicInt.ContDiffOne f)
    {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) :
    HasBosonicQIntegral q f (bosonicQIntegral q f) :=
  (cauchySeq_bosonicQSum hf hq).tendsto_limUnder

/-- Uniform norm bound `‖bosonicQIntegral q f‖ ≤ max ‖f 0‖ (p * ‖hf.quotient‖)` for any
`f ∈ UD(ℤ_[p])` (`PadicInt.ContDiffOne`) on `‖q - 1‖ < expRadius p`. -/
theorem norm_bosonicQIntegral_le {f : ℤ_[p] → ℂ_[p]} (hf : PadicInt.ContDiffOne f)
    {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) :
    ‖bosonicQIntegral q f‖ ≤ max ‖f 0‖ ((p : ℝ) * ‖hf.quotient‖) :=
  le_of_tendsto (hasBosonicQIntegral hf hq).norm
    (Eventually.of_forall fun N ↦ norm_bosonicQSum_le hf hq N)

/-- Specialization of `bosonicQIntegral` at `q = 1`: `bosonicQIntegral 1 f` equals the Volkenborn
integral `PadicInt.volkenbornIntegral f`. -/
@[simp, grind =] theorem bosonicQIntegral_one (f : ℤ_[p] → ℂ_[p]) :
    bosonicQIntegral (1 : ℂ_[p]) f = PadicInt.volkenbornIntegral f := by
  rw [bosonicQIntegral_def, PadicInt.volkenbornIntegral_def]
  congr 1; funext N; exact bosonicQSum_one f N

private lemma tendsto_prime_pow_div_qInt {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p)
    (hq1 : q ≠ 1) :
    Tendsto (fun N : ℕ ↦ ((p ^ N : ℕ) : ℂ_[p]) / QAnalogue.qInt q (p ^ N)) atTop
      (𝓝 ((q - 1) / logOneAdd (q - 1))) := by
  set w : ℂ_[p] := logOneAdd (q - 1)
  have hw_norm : ‖w‖ = ‖q - 1‖ := norm_logOneAdd_eq hq
  have hw_lt : ‖w‖ < Padic.expRadius p := by rwa [hw_norm]
  have hw0 : w ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hw_norm]; exact (norm_pos_iff.mpr (sub_ne_zero.mpr hq1)).ne')
  have hqpow : ∀ N : ℕ, q ^ (p ^ N) = Padic.exp (((p ^ N : ℕ) : ℂ_[p]) * w) := fun N ↦ by
    rw [← qPow_def, qPow_natCast hq]
  have hp_lt : ‖(p : ℂ_[p])‖ < 1 := by
    rw [PadicComplex.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hpn_zero : Tendsto (fun N : ℕ ↦ ((p ^ N : ℕ) : ℂ_[p])) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Nat.cast_pow, norm_pow, PadicComplex.norm_p, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hp_lt
  have hnum_zero : Tendsto (fun N : ℕ ↦ ((p ^ N : ℕ) : ℂ_[p]) * w) atTop (𝓝 0) := by
    simpa only [zero_mul] using hpn_zero.mul_const w
  have hratio : Tendsto (fun N : ℕ ↦
      (Padic.exp (((p ^ N : ℕ) : ℂ_[p]) * w) - 1) / (((p ^ N : ℕ) : ℂ_[p]) * w)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ N : ℕ,
        ‖(Padic.exp (((p ^ N : ℕ) : ℂ_[p]) * w) - 1) / (((p ^ N : ℕ) : ℂ_[p]) * w) - 1‖ ≤
          ‖((p ^ N : ℕ) : ℂ_[p]) * w‖ / Padic.expRadius p := fun N ↦ by
      set z : ℂ_[p] := ((p ^ N : ℕ) : ℂ_[p]) * w
      have hz0 : z ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)) hw0
      have hz_lt : ‖z‖ < Padic.expRadius p := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (IsUltrametricDist.norm_natCast_le_one ℂ_[p] (p ^ N))).trans_lt hw_lt
      rw [show (Padic.exp z - 1) / z - 1 = (Padic.exp z - 1 - z) / z by field_simp [hz0],
        norm_div, div_le_iff₀ (norm_pos_iff.mpr hz0), mul_comm (‖z‖ / Padic.expRadius p) ‖z‖]
      exact norm_exp_sub_one_sub_self_le hz_lt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    simpa only [norm_zero, zero_div] using (hnum_zero.norm).div_const (Padic.expRadius p)
  have hrew : ∀ N : ℕ, ((p ^ N : ℕ) : ℂ_[p]) / QAnalogue.qInt q (p ^ N) =
      (q - 1) / (w * ((Padic.exp (((p ^ N : ℕ) : ℂ_[p]) * w) - 1) /
        (((p ^ N : ℕ) : ℂ_[p]) * w))) := fun N ↦ by
    have hp0 : ((p ^ N : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero N hp.out.ne_zero)
    have hqN : QAnalogue.qInt q (p ^ N) ≠ 0 := qInt_prime_pow_ne_zero hq N
    have h1qN : q ^ (p ^ N) - 1 ≠ 0 := by
      have hmul := QAnalogue.qInt_mul_sub_one q (p ^ N)
      intro h0; rw [h0] at hmul
      exact absurd (mul_eq_zero.mp hmul) (not_or.mpr ⟨hqN, sub_ne_zero.mpr hq1⟩)
    rw [hqpow N] at h1qN
    have hrel : QAnalogue.qInt q (p ^ N) =
        (Padic.exp (((p ^ N : ℕ) : ℂ_[p]) * w) - 1) / (q - 1) := by
      rw [eq_div_iff (sub_ne_zero.mpr hq1), ← hqpow N]
      exact QAnalogue.qInt_mul_sub_one q (p ^ N)
    rw [hrel]
    field_simp [hp0, hw0, sub_ne_zero.mpr hq1, h1qN]
  have hlim : Tendsto (fun N : ℕ ↦
      (q - 1) / (w * ((Padic.exp (((p ^ N : ℕ) : ℂ_[p]) * w) - 1) /
        (((p ^ N : ℕ) : ℂ_[p]) * w)))) atTop (𝓝 ((q - 1) / (w * 1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hratio) (mul_ne_zero hw0 one_ne_zero)
  rw [mul_one] at hlim
  exact hlim.congr fun N ↦ (hrew N).symm

/-- Exact factorization `bosonicQIntegral q f = ((q - 1) / logOneAdd (q - 1)) *
volkenbornIntegral (fun x ↦ f x * q^x)` for `q ≠ 1` with `‖q - 1‖ < expRadius p` and
`f ∈ UD(ℤ_[p])`. -/
theorem bosonicQIntegral_eq_mul_volkenbornIntegral {f : ℤ_[p] → ℂ_[p]}
    (hf : PadicInt.ContDiffOne f) {q : ℂ_[p]} (hq : ‖q - 1‖ < Padic.expRadius p) (hq1 : q ≠ 1) :
    bosonicQIntegral q f =
      ((q - 1) / logOneAdd (q - 1)) *
        PadicInt.volkenbornIntegral (fun x : ℤ_[p] ↦
          f x * PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) x) := by
  have hqpow_c1 : PadicInt.ContDiffOne (fun x : ℤ_[p] ↦
      PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) x) := by
    have hc : PadicInt.ContDiffOne (fun y : ℤ_[p] ↦
        Padic.degenerateExp (0 : ℂ_[p]) ((0 : ℂ_[p]) + algebraMap ℚ_[p] ℂ_[p] (y : ℚ_[p]))
          (logOneAdd (q - 1))) := by
      refine Padic.contDiffOne_degenerateExp_add ?_
      simpa only [norm_zero, max_self, max_eq_left zero_le_one, one_mul,
        norm_logOneAdd_eq hq] using hq
    refine PadicInt.contDiffOne_iff.mpr ⟨hc.quotient, fun x y hxy ↦ ?_⟩
    rw [hc.quotient_of_ne hxy]
    congr 2 <;> simp only [Padic.degenerateExp_zero_left, zero_add, ← qPow_def,
      qPow_padicInt_eq_padicQPow hq]
  have hprod_c1 : PadicInt.ContDiffOne (fun x : ℤ_[p] ↦
      f x * PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) x) :=
    hf.mul hqpow_c1
  have hfac : ∀ N : ℕ, bosonicQSum q f N =
      (((p ^ N : ℕ) : ℂ_[p]) / QAnalogue.qInt q (p ^ N)) *
        PadicInt.volkenbornSum (fun x : ℤ_[p] ↦
          f x * PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) x) N := fun N ↦ by
    rw [bosonicQSum_def, PadicInt.volkenbornSum_def, Algebra.smul_def,
      map_inv₀, map_pow, map_natCast, Nat.cast_pow]
    have hp0 : ((p : ℂ_[p]) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have heq_sum : ∑ x ∈ Finset.range (p ^ N), f (x : ℤ_[p]) * q ^ x =
        ∑ x ∈ Finset.range (p ^ N),
          f (x : ℤ_[p]) * PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) (x : ℤ_[p]) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [PadicInt.padicQPow_natCast]
    rw [heq_sum]
    field_simp [hp0]
  exact tendsto_nhds_unique (hasBosonicQIntegral hf hq)
    (((tendsto_prime_pow_div_qInt hq hq1).mul
      hprod_c1.hasVolkenbornIntegral).congr fun N ↦ (hfac N).symm)

private lemma norm_padicQPow_sub_one_quotient_le {q : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) :
    ∃ Φ : C(ℤ_[p] × ℤ_[p], ℂ_[p]),
      (∀ u v : ℤ_[p],
        (PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) u - 1) -
          (PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) v - 1) =
          ((u - v : ℤ_[p]) : ℚ_[p]) • Φ (u, v)) ∧
      ‖Φ‖ ≤ ‖q - 1‖ := by
  let w : ℂ_[p] := logOneAdd (q - 1)
  have hw_norm : ‖w‖ = ‖q - 1‖ := norm_logOneAdd_eq hq
  have hw_lt : ‖w‖ < Padic.expRadius p := by rwa [hw_norm]
  let hc := Padic.contDiffOne_degenerateExp_add (p := p) (lam := (0 : ℂ_[p])) (x := 0) (t := w)
    (by simpa only [norm_zero, max_self, max_eq_left zero_le_one, one_mul] using hw_lt)
  refine ⟨hc.quotient, fun u v ↦ ?_, ?_⟩
  · have hsub := hc.sub_eq_smul_quotient u v
    have hq_eq : ∀ z : ℤ_[p],
        Padic.degenerateExp (0 : ℂ_[p]) ((0 : ℂ_[p]) + algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p])) w =
          PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) z := fun z ↦ by
      simp only [Padic.degenerateExp_zero_left, zero_add, w, ← qPow_def,
        qPow_padicInt_eq_padicQPow hq z]
    rw [hq_eq u, hq_eq v] at hsub
    simpa only [sub_sub_sub_cancel_right] using hsub
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    have hcl : IsClosed {uv : ℤ_[p] × ℤ_[p] | ‖hc.quotient uv‖ ≤ ‖q - 1‖} :=
      isClosed_le hc.quotient.continuous.norm continuous_const
    have hsub : closure {uv : ℤ_[p] × ℤ_[p] | uv.1 ≠ uv.2} ⊆
        {uv : ℤ_[p] × ℤ_[p] | ‖hc.quotient uv‖ ≤ ‖q - 1‖} := by
      refine hcl.closure_subset_iff.mpr ?_
      rintro ⟨u, v⟩ (huv : u ≠ v)
      change ‖hc.quotient (u, v)‖ ≤ ‖q - 1‖
      rw [hc.quotient_of_ne huv, norm_smul, norm_inv, PadicInt.norm_coe]
      have huv0 : (u - v : ℤ_[p]) ≠ 0 := sub_ne_zero.mpr huv
      have hv_lt : ‖algebraMap ℚ_[p] ℂ_[p] (v : ℚ_[p]) * w‖ < Padic.expRadius p := by
        rw [norm_mul, norm_algebraMap']
        exact (mul_le_of_le_one_left (norm_nonneg _) v.norm_le_one).trans_lt hw_lt
      have huv_lt : ‖algebraMap ℚ_[p] ℂ_[p] ((u - v : ℤ_[p]) : ℚ_[p]) * w‖ <
          Padic.expRadius p := by
        rw [norm_mul, norm_algebraMap']
        exact (mul_le_of_le_one_left (norm_nonneg _) (u - v).norm_le_one).trans_lt hw_lt
      have hdiff_eq :
          Padic.degenerateExp (0 : ℂ_[p]) ((0 : ℂ_[p]) + algebraMap ℚ_[p] ℂ_[p] (u : ℚ_[p])) w -
            Padic.degenerateExp (0 : ℂ_[p]) ((0 : ℂ_[p]) + algebraMap ℚ_[p] ℂ_[p] (v : ℚ_[p])) w =
            Padic.exp (algebraMap ℚ_[p] ℂ_[p] (v : ℚ_[p]) * w) *
              (Padic.exp (algebraMap ℚ_[p] ℂ_[p] ((u - v : ℤ_[p]) : ℚ_[p]) * w) - 1) := by
        simp only [Padic.degenerateExp_zero_left, zero_add]
        rw [mul_sub_one, ← Padic.exp_add hv_lt huv_lt, PadicInt.coe_sub, map_sub]
        congr 2; ring
      rw [hdiff_eq, norm_mul, Padic.norm_exp_eq_one hv_lt, one_mul,
        Padic.norm_exp_sub_one_eq huv_lt, norm_mul, norm_algebraMap', PadicInt.norm_coe, hw_norm,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr huv0)]
    exact fun uv ↦ hsub (PadicInt.dense_offDiag_padicInt uv)

/-- Volkenborn limit $\lim_{q \to 1} I_q(f) = I_1(f)$:
for every $f \in UD(\mathbb{Z}_p)$ (`PadicInt.ContDiffOne`), the bosonic $q$-integral converges
to the Volkenborn integral `PadicInt.volkenbornIntegral f` as $q \to 1$ in $\mathbb{C}_p$. -/
theorem tendsto_bosonicQIntegral_one {f : ℤ_[p] → ℂ_[p]}
    (hf : PadicInt.ContDiffOne f) :
    Tendsto (fun q : ℂ_[p] ↦ bosonicQIntegral q f) (𝓝 1) (𝓝 (PadicInt.volkenbornIntegral f)) := by
  have hid : Tendsto (fun q : ℂ_[p] ↦ ‖q - 1‖) (𝓝 (1 : ℂ_[p])) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp continuousAt_id.tendsto
  have hf_bd : ∀ x : ℤ_[p], ‖f x‖ ≤ max ‖f 0‖ ‖hf.quotient‖ := fun x ↦ by
    rw [show f x = f 0 + (f x - f 0) by abel, hf.sub_eq_smul_quotient x 0, Algebra.smul_def]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_left _ _) ?_)
    rw [norm_mul, norm_algebraMap', sub_zero]
    exact ((mul_le_of_le_one_left (norm_nonneg _) x.norm_le_one).trans
      (hf.quotient.norm_coe_le_norm _)).trans (le_max_right _ _)
  set Mf : ℝ := max ‖f 0‖ ‖hf.quotient‖
  have hMf0 : 0 ≤ Mf := le_max_of_le_left (norm_nonneg _)
  have hcoeff : Tendsto (fun q : ℂ_[p] ↦
      @ite _ (q = 1) (Classical.propDecidable _) (1 : ℂ_[p]) ((q - 1) / logOneAdd (q - 1)))
      (𝓝 1) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun q : ℂ_[p] ↦ ‖q - 1‖ / Padic.expRadius p) (𝓝 1) (𝓝 0) := by
      simpa only [zero_div] using hid.div_const (Padic.expRadius p)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) (Padic.expRadius_pos (p := p))] with q hq
    have hq_lt : ‖q - 1‖ < Padic.expRadius p := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hq
    by_cases hq1 : q = 1
    · subst hq1; simp
    · rw [ite_eq_right hq1]
      set w : ℂ_[p] := logOneAdd (q - 1)
      have hw_norm : ‖w‖ = ‖q - 1‖ := norm_logOneAdd_eq hq_lt
      have hw0 : w ≠ 0 := norm_ne_zero_iff.mp
        (by rw [hw_norm]; exact (norm_pos_iff.mpr (sub_ne_zero.mpr hq1)).ne')
      have hlt := Padic.norm_degLog_sub_self_le (p := p) (lam := (1 : ℂ_[p])) (t := q - 1)
        (by simpa only [one_mul] using hq_lt)
      rw [one_mul] at hlt
      rw [show (q - 1) / w - 1 = -((w - (q - 1)) / w) by field_simp [hw0]; ring,
        norm_neg, norm_div, hw_norm]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hq1))).mpr
        (hlt.trans_eq (mul_comm _ _))
  have hint_vol : Tendsto (fun q : ℂ_[p] ↦
      @dite _ (‖q - 1‖ < Padic.expRadius p) (Classical.propDecidable _)
        (fun hq ↦ PadicInt.volkenbornIntegral (fun x : ℤ_[p] ↦
          f x * PadicInt.padicQPow p q (hq.trans Padic.expRadius_lt_one) x))
        (fun _ ↦ 0)) (𝓝 1) (𝓝 (PadicInt.volkenbornIntegral f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C : ℝ := max Mf ((p : ℝ) * max ‖hf.quotient‖ Mf)
    have hzero : Tendsto (fun q : ℂ_[p] ↦ C * ‖q - 1‖) (𝓝 1) (𝓝 0) := by
      simpa only [mul_zero] using hid.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) (Padic.expRadius_pos (p := p))] with q hq
    have hq_lt : ‖q - 1‖ < Padic.expRadius p := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hq
    have hq1 : ‖q - 1‖ < 1 := hq_lt.trans Padic.expRadius_lt_one
    rw [dite_eq_left_of_eq_true (eq_true hq_lt)]
    obtain ⟨Φq, hΦq, hΦq_norm⟩ := norm_padicQPow_sub_one_quotient_le hq_lt
    let gq : ℤ_[p] → ℂ_[p] := fun x ↦ f x * (PadicInt.padicQPow p q hq1 x - 1)
    let Ψq : C(ℤ_[p] × ℤ_[p], ℂ_[p]) :=
      ⟨fun uv ↦ hf.quotient uv * (PadicInt.padicQPow p q hq1 uv.1 - 1) + f uv.2 * Φq uv,
        (hf.quotient.continuous.mul
          (((PadicInt.padicQPow p q hq1).continuous.comp continuous_fst).sub continuous_const)).add
          ((hf.continuous.comp continuous_snd).mul Φq.continuous)⟩
    have hgq_spec : ∀ x y : ℤ_[p], gq x - gq y = ((x - y : ℤ_[p]) : ℚ_[p]) • Ψq (x, y) :=
      fun x y ↦ by
        simp only [gq, Ψq, ContinuousMap.coe_mk]
        have hfx := hf.sub_eq_smul_quotient x y
        have hqx := hΦq x y
        rw [Algebra.smul_def] at hfx hqx ⊢
        linear_combination (PadicInt.padicQPow p q hq1 x - 1) * hfx + (f y) * hqx
    have hqpow_off : ∀ u v : ℤ_[p], u ≠ v →
        Φq (u, v) = ((u - v : ℤ_[p]) : ℚ_[p])⁻¹ •
          (PadicInt.padicQPow p q hq1 u - PadicInt.padicQPow p q hq1 v) := fun u v huv ↦ by
      have huv0 : ((u - v : ℤ_[p]) : ℚ_[p]) ≠ 0 :=
        fun h0 ↦ huv (sub_eq_zero.mp (PadicInt.coe_inj.mp (by simpa using h0)))
      have hqx := hΦq u v
      rw [sub_sub_sub_cancel_right] at hqx
      rw [hqx, inv_smul_smul₀ huv0]
    have hvol_eq :
        PadicInt.volkenbornIntegral (fun x : ℤ_[p] ↦ f x * PadicInt.padicQPow p q hq1 x) -
          PadicInt.volkenbornIntegral f = PadicInt.volkenbornIntegral gq := by
      have hqpow_c1 : PadicInt.ContDiffOne (fun x : ℤ_[p] ↦ PadicInt.padicQPow p q hq1 x) :=
        PadicInt.contDiffOne_iff.mpr ⟨Φq, hqpow_off⟩
      have hprod_int : PadicInt.HasVolkenbornIntegral
          (fun x : ℤ_[p] ↦ f x * PadicInt.padicQPow p q hq1 x)
          (PadicInt.volkenbornIntegral (fun x : ℤ_[p] ↦ f x * PadicInt.padicQPow p q hq1 x)) :=
        (hf.mul hqpow_c1).hasVolkenbornIntegral
      rw [← (hprod_int.sub hf.hasVolkenbornIntegral).volkenbornIntegral_eq]
      exact PadicInt.volkenbornIntegral_congr fun x ↦ by simp only [gq]; ring
    rw [hvol_eq]
    have hbd := PadicInt.norm_volkenbornIntegral_le_of_quotient hgq_spec
    have hgq0 : ‖gq 0‖ ≤ Mf * ‖q - 1‖ := by
      simp only [gq, PadicInt.padicQPow_zero, sub_self, mul_zero, norm_zero]
      exact mul_nonneg hMf0 (norm_nonneg _)
    have hΨq_norm : ‖Ψq‖ ≤ max ‖hf.quotient‖ Mf * ‖q - 1‖ := by
      rw [ContinuousMap.norm_le _ (mul_nonneg (le_max_of_le_left (norm_nonneg _)) (norm_nonneg _))]
      rintro ⟨u, v⟩
      change ‖hf.quotient (u, v) * (PadicInt.padicQPow p q hq1 u - 1) + f v * Φq (u, v)‖ ≤ _
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        have hu1 : ‖PadicInt.padicQPow p q hq1 u - 1‖ ≤ ‖q - 1‖ := by
          have := hΦq u 0
          rw [PadicInt.padicQPow_zero, sub_self, sub_zero, Algebra.smul_def, sub_zero] at this
          rw [this, norm_mul, norm_algebraMap']
          exact (mul_le_mul u.norm_le_one ((Φq.norm_coe_le_norm _).trans hΦq_norm)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact mul_le_mul ((hf.quotient.norm_coe_le_norm _).trans (le_max_left _ _)) hu1
          (norm_nonneg _) (le_max_of_le_left (norm_nonneg _))
      · rw [norm_mul]
        exact mul_le_mul ((hf_bd v).trans (le_max_right _ _))
          ((Φq.norm_coe_le_norm _).trans hΦq_norm) (norm_nonneg _)
          (le_max_of_le_left (norm_nonneg _))
    refine hbd.trans (max_le (hgq0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))) ?_)
    calc (p : ℝ) * ‖Ψq‖ ≤ (p : ℝ) * (max ‖hf.quotient‖ Mf * ‖q - 1‖) :=
        mul_le_mul_of_nonneg_left hΨq_norm (by positivity)
      _ = ((p : ℝ) * max ‖hf.quotient‖ Mf) * ‖q - 1‖ := by ring
      _ ≤ C * ‖q - 1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have hprod := hcoeff.mul hint_vol
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) (Padic.expRadius_pos (p := p))] with q hq
  have hq_lt : ‖q - 1‖ < Padic.expRadius p := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hq
  rw [dite_eq_left_of_eq_true (eq_true hq_lt)]
  by_cases hq1 : q = 1
  · subst hq1
    simp [bosonicQIntegral_one]
  · rw [ite_eq_right hq1]
    exact (bosonicQIntegral_eq_mul_volkenbornIntegral hf hq_lt hq1).symm

end BosonicQIntegral

end Papers.arxiv_1201_1309
