module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serkan Aracı and Mehmet Acikgoz, "q-Analogue of p-Adic log Γ type functions associated with
Modified q-extension of Genocchi numbers with weight α and β", arXiv:1201.1309v2 (Jan. 20, 2012),
https://arxiv.org/abs/1201.1309v2. Original paper copyright (c) 2012 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Papers.arxiv_1201_1309.QCalculus

import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Modified $q$-Genocchi Numbers and Polynomials and Modified $q$-Euler Numbers

This module formalizes the modified $q$-extension of Genocchi numbers and polynomials with weights
$\alpha$ and $\beta$, the modified $q$-Euler numbers with weight $\alpha$, and Proposition 1 from
Aracı and Acikgoz (`arXiv:1201.1309v2`, `main.tex`):

* Classical bridge between Euler polynomials `Polynomial.euler` and Genocchi polynomials
  `Polynomial.genocchi`: $E_n(0) = G_{n+1} / (n + 1)$ and $(n + 1) E_n(X) = G_{n+1}(X)$.
* Modified $q$-Genocchi polynomials `modQGenocchiPoly` ($g_{n,q}^{(\alpha,\beta)}(x)$) and numbers
  `modQGenocchi` ($g_{n,q}^{(\alpha,\beta)} = g_{n,q}^{(\alpha,\beta)}(0)$), including Witt's
  integral formula (Eq. (1.5)), the exponential generating function identity (Eq. (1.4)),
  ultrametric norm bounds, specialization at $q = 1$, and the limit
  $\lim_{q \to 1} g_{n,q}^{(\alpha,\beta)}(x) = G_n(x)$.
* Modified $q$-Euler numbers `modQEuler` ($\widetilde{\xi}_{n,q}^{(\alpha)}$, repaired Eq. (1.6)
  with exponent $n$ on $[\xi]_{q^\alpha}$), **Proposition 1** (Eq. (1.7)) equating
  $\widetilde{\xi}_{n,q}^{(\alpha)} = g_{n+1,q}^{(\alpha,1)} / (n + 1)$, specialization at $q = 1$
  to $E_n(0)$, and the limit $\lim_{q \to 1} \widetilde{\xi}_{n,q}^{(\alpha)} = E_n(0)$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_1201_1309`.

* `eulerZero_eq_genocchiNumber_div`, `natCast_succ_mul_euler_eq_genocchi`: classical bridges
  $E_n(0) = G_{n+1} / (n + 1)$ and $(n + 1) E_n(X) = G_{n+1}(X)$.
* `modQGenocchiPoly`, `modQGenocchi`: modified $q$-Genocchi polynomials and numbers with weights
  $\alpha, \beta$.
* `modQGenocchiPoly_witt`, `modQGenocchi_witt`: Witt's formula (Eq. (1.5)).
* `modQGenocchiPoly_generating`: exponential generating function identity (Eq. (1.4)).
* `modQGenocchi_one_eq_genocchiNumber`, `tendsto_modQGenocchi_one`: classical limit
  $\lim_{q \to 1} g_{n,q}^{(\alpha,\beta)} = G_n$.
* `modQEuler`, `modQEuler_eq_modQGenocchi_div`: modified $q$-Euler numbers (repaired Eq. (1.6))
  and **Proposition 1** (Eq. (1.7)).
* `modQEuler_one_eq_eulerZero`, `tendsto_modQEuler_one`: classical limit
  $\lim_{q \to 1} \widetilde{\xi}_{n,q}^{(\alpha)} = E_n(0)$.

## Source correspondence

- `arXiv:1201.1309v2` (`main.tex`):
  - Eq. (1.4) (lines 318–327): `modQGenocchiPoly_generating`.
  - Eq. (1.5) (lines 331–343): `modQGenocchiPoly`, `modQGenocchi`, `modQGenocchiPoly_witt`,
    `modQGenocchi_witt`.
  - Eq. (1.6) (lines 347–355): `modQEuler` (repaired exponent `^ n` on `[t]_{q^α}`).
  - Proposition 1 / Eq. (1.7) (lines 360–367): `modQEuler_eq_modQGenocchi_div`.

## Formalization notes

- In Eq. (1.6) (line 353), the source omits the exponent $n$ on $[t]_{q^\alpha}$; `modQEuler`
  restores $[t]_{q^\alpha}^n$ (following Rim and Jeong [21] and Proposition 1 / Eq. (1.7)). See
  `README.md` (`## Formalization Notes`, Note 2) and `ErrataWitnesses.lean`.
-/

public section

open Filter Topology PadicComplex
open scoped Nat

namespace Papers.arxiv_1201_1309

/-! ### 1. Classical Genocchi--Euler polynomial and number bridges -/

section ClassicalGenocchiEuler

/-- Classical identity $E_n(0) = G_{n+1} / (n + 1)$ relating the Euler polynomial evaluated at $0$
to the $(n+1)$-st Genocchi number. -/
theorem eulerZero_eq_genocchiNumber_div (n : ℕ) :
    (Polynomial.euler n).eval 0 = genocchiNumber (n + 1) / ((n + 1 : ℕ) : ℚ) := by
  have he := Polynomial.aeval_euler_zero (R := ℚ) n
  simp only [Polynomial.coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at he
  rw [he, genocchiNumber_eq_mul_bernoulli (n + 1), Nat.cast_add, Nat.cast_one]
  ring

/-- Polynomial identity $(n + 1) E_n(X) = G_{n+1}(X)$ in $\mathbb{Q}[X]$. -/
theorem natCast_succ_mul_euler_eq_genocchi (n : ℕ) :
    Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.euler n = Polynomial.genocchi (n + 1) := by
  apply Polynomial.funext
  intro x
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_genocchi]
  have happell := Polynomial.aeval_euler_add (R := ℚ) n 0 x
  simp only [zero_add, Polynomial.coe_aeval_eq_eval] at happell
  rw [happell, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, genocchiNumber_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eulerZero_eq_genocchiNumber_div k, Nat.succ_sub_succ_eq_sub]
  have hch : (((n + 1).choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) * ((n.choose k : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk1]
  rw [← hch]
  ring

/-- Evaluation identity $G_{n+1}(x) = (n + 1) E_n(x)$ in any commutative $\mathbb{Q}$-algebra
$R$. -/
theorem aeval_genocchi_succ_eq_mul_euler {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.genocchi (n + 1)) =
      ((n + 1 : ℕ) : R) * Polynomial.aeval x (Polynomial.euler n) := by
  have h := congrArg (Polynomial.aeval x) (natCast_succ_mul_euler_eq_genocchi n)
  simpa only [map_mul, Polynomial.aeval_C, map_natCast] using h.symm

end ClassicalGenocchiEuler

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### 2. Continuity helpers for analytic $q$-powers and $q$-brackets -/

section QPowLimit

/-- Continuity of `ξ ↦ qBracket u (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))` on `ℤ_[p]`. -/
theorem continuous_qBracket_padicInt {u : ℂ_[p]} (hu : ‖u - 1‖ < Padic.expRadius p) :
    Continuous (fun ξ : ℤ_[p] ↦ qBracket u (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :=
  (funext (qBracket_padicInt_eq_padicQBracket hu)).symm ▸
    (PadicInt.padicQBracket p u (hu.trans Padic.expRadius_lt_one)).continuous

/-- Limit $\lim_{q \to 1} q^x = 1$ in `ℂ_[p]` for every `x : ℂ_[p]`. -/
theorem tendsto_qPow_one (x : ℂ_[p]) :
    Tendsto (fun q : ℂ_[p] ↦ qPow q x) (𝓝 1) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M : ℝ := max 1 ‖x‖
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrad : 0 < Padic.expRadius p / M := div_pos Padic.expRadius_pos hM
  have hzero : Tendsto (fun q : ℂ_[p] ↦ ‖x‖ * ‖q - 1‖) (𝓝 1) (𝓝 0) := by
    have hq0 : Tendsto (fun q : ℂ_[p] ↦ ‖q - 1‖) (𝓝 1) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
    simpa only [mul_zero] using hq0.const_mul ‖x‖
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
  rw [norm_qPow_sub_one_eq hq1 hqx]

end QPowLimit

/-! ### 3. Modified $q$-Genocchi polynomials and numbers with weights $\alpha$ and $\beta$ -/

section ModQGenocchi

/-- Modified $q$-Genocchi polynomials $g_{n,q}^{(\alpha,\beta)}(x)$ with weights $\alpha, \beta$,
defined for odd prime `p ≠ 2` by $g_0 = 0$ and
$g_{n+1,q}^{(\alpha,\beta)}(x) = (n + 1) \int_{\mathbb{Z}_p} q^{-\beta \xi}
[x + \xi]_{q^\alpha}^n\, d\mu_{-q^\beta}(\xi)$ on the convergence disc
`‖q - 1‖ < r_p`, `‖α‖ * ‖q - 1‖ < r_p`, `‖β‖ * ‖q - 1‖ < r_p`, and `‖x‖ * (‖α‖ * ‖q - 1‖) < r_p`
(extended by `0` outside). -/
@[expose] noncomputable def modQGenocchiPoly (hp2 : p ≠ 2) (q α β x : ℂ_[p]) : ℕ → ℂ_[p]
  | 0 => 0
  | n + 1 =>
    @dite _ (‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
        ‖β‖ * ‖q - 1‖ < Padic.expRadius p ∧ ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p)
      (Classical.propDecidable _)
      (fun h ↦
        let uβ := qPow q β
        let huβ : ‖uβ - 1‖ < 1 :=
          (norm_qPow_sub_one_eq h.1 h.2.2.1).trans_lt (h.2.2.1.trans Padic.expRadius_lt_one)
        let uα := qPow q α
        let huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq h.1 h.2.1).trans_lt h.2.1
        let hxuα : ‖x‖ * ‖uα - 1‖ < Padic.expRadius p := by
          rw [norm_qPow_sub_one_eq h.1 h.2.1]; exact h.2.2.2
        ((n + 1 : ℕ) : ℂ_[p]) *
          weightedFermionicQIntegral hp2 uβ huβ
            ⟨fun ξ : ℤ_[p] ↦ qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n,
              (continuous_qBracket_add_padicInt huα hxuα).pow n⟩)
      (fun _ ↦ 0)

/-- Modified $q$-Genocchi numbers $g_{n,q}^{(\alpha,\beta)} := g_{n,q}^{(\alpha,\beta)}(0)$ with
weights $\alpha$ and $\beta$. -/
@[expose] noncomputable def modQGenocchi (hp2 : p ≠ 2) (q α β : ℂ_[p]) (n : ℕ) : ℂ_[p] :=
  modQGenocchiPoly hp2 q α β 0 n

/-- Definitional unfolding of `modQGenocchi`. -/
theorem modQGenocchi_def (hp2 : p ≠ 2) (q α β : ℂ_[p]) (n : ℕ) :
    modQGenocchi hp2 q α β n = modQGenocchiPoly hp2 q α β 0 n := rfl

/-- At $n = 0$, $g_{0,q}^{(\alpha,\beta)}(x) = 0$. -/
@[simp, grind =] theorem modQGenocchiPoly_zero (hp2 : p ≠ 2) (q α β x : ℂ_[p]) :
    modQGenocchiPoly hp2 q α β x 0 = 0 := rfl

/-- At $n = 0$, $g_{0,q}^{(\alpha,\beta)} = 0$. -/
@[simp, grind =] theorem modQGenocchi_zero (hp2 : p ≠ 2) (q α β : ℂ_[p]) :
    modQGenocchi hp2 q α β 0 = 0 := rfl

/-- **Eq. (1.5)** (`main.tex:331-343`): Witt's integral formula for modified $q$-Genocchi
polynomials with weights $\alpha$ and $\beta$:
$g_{n+1,q}^{(\alpha,\beta)}(x) / (n + 1) = \int_{\mathbb{Z}_p} q^{-\beta \xi}
[x + \xi]_{q^\alpha}^n\, d\mu_{-q^\beta}(\xi)$. -/
theorem modQGenocchiPoly_witt (hp2 : p ≠ 2) {q α β x : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p)
    (n : ℕ) :
    let uβ := qPow q β
    let huβ : ‖uβ - 1‖ < 1 :=
      (norm_qPow_sub_one_eq hq hβ).trans_lt (hβ.trans Padic.expRadius_lt_one)
    let uα := qPow q α
    let huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
    let hxuα : ‖x‖ * ‖uα - 1‖ < Padic.expRadius p := by rw [norm_qPow_sub_one_eq hq hα]; exact hx
    modQGenocchiPoly hp2 q α β x (n + 1) / ((n + 1 : ℕ) : ℂ_[p]) =
      weightedFermionicQIntegral hp2 uβ huβ
        ⟨fun ξ : ℤ_[p] ↦ qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n,
          (continuous_qBracket_add_padicInt huα hxuα).pow n⟩ := by
  intro uβ huβ uα huα hxuα
  have hcond : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
      ‖β‖ * ‖q - 1‖ < Padic.expRadius p ∧ ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p :=
    ⟨hq, hα, hβ, hx⟩
  simp only [modQGenocchiPoly, dite_eq_left hcond]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-- **Eq. (1.5)** (`main.tex:331-343`): Witt's integral formula for modified $q$-Genocchi numbers
at $x = 0$:
$g_{n+1,q}^{(\alpha,\beta)} / (n + 1) = \int_{\mathbb{Z}_p} q^{-\beta \xi}
[\xi]_{q^\alpha}^n\, d\mu_{-q^\beta}(\xi)$. -/
theorem modQGenocchi_witt (hp2 : p ≠ 2) {q α β : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) (n : ℕ) :
    let uβ := qPow q β
    let huβ : ‖uβ - 1‖ < 1 :=
      (norm_qPow_sub_one_eq hq hβ).trans_lt (hβ.trans Padic.expRadius_lt_one)
    let uα := qPow q α
    let huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
    modQGenocchi hp2 q α β (n + 1) / ((n + 1 : ℕ) : ℂ_[p]) =
      weightedFermionicQIntegral hp2 uβ huβ
        ⟨fun ξ : ℤ_[p] ↦ qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n,
          (continuous_qBracket_padicInt huα).pow n⟩ := by
  intro uβ huβ uα huα
  rw [modQGenocchi_def, modQGenocchiPoly_witt hp2 hq hα hβ (by simp [Padic.expRadius_pos]) n]
  congr 1; ext ξ; simp only [ContinuousMap.coe_mk, zero_add]; rfl

/-- First modified $q$-Genocchi number: $g_{1,q}^{(\alpha,\beta)} = [2]_{q^\beta} / 2$. -/
theorem modQGenocchi_one_index (hp2 : p ≠ 2) {q α β : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) :
    modQGenocchi hp2 q α β 1 = qBracket (qPow q β) (2 : ℂ_[p]) / 2 := by
  have h := modQGenocchi_witt hp2 hq hα hβ 0
  have huβ_r : ‖qPow q β - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hβ).trans_lt hβ
  simp only [zero_add, Nat.cast_one, div_one, pow_zero] at h
  rw [h, show (⟨fun _ : ℤ_[p] ↦ (1 : ℂ_[p]), continuous_const⟩ : C(ℤ_[p], ℂ_[p])) =
      ContinuousMap.const ℤ_[p] 1 by rfl, weightedFermionicQIntegral_const, mul_one,
    qBracket_two huβ_r]

/-- Ultrametric norm bound for modified $q$-Genocchi polynomials:
`‖g_{n+1,q}^{(α,β)}(x) / (n + 1)‖ ≤ (max 1 ‖x‖) ^ n`. -/
theorem norm_modQGenocchiPoly_div_le (hp2 : p ≠ 2) {q α β x : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p)
    (n : ℕ) :
    ‖modQGenocchiPoly hp2 q α β x (n + 1) / ((n + 1 : ℕ) : ℂ_[p])‖ ≤ (max 1 ‖x‖) ^ n := by
  have huα : ‖qPow q α - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
  rw [modQGenocchiPoly_witt hp2 hq hα hβ hx n]
  refine (norm_weightedFermionicQIntegral_le hp2 _ _).trans ?_
  rw [ContinuousMap.norm_le _ (pow_nonneg (le_max_of_le_left zero_le_one) n)]
  intro ξ
  have hξ_le : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ 1 := by
    rw [norm_algebraMap']; exact ξ.norm_le_one
  have hadd_le : ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ max 1 ‖x‖ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_right _ _)
      (hξ_le.trans (le_max_left _ _)))
  have hadd_lt : ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ * ‖qPow q α - 1‖ < Padic.expRadius p := by
    rw [norm_qPow_sub_one_eq hq hα]
    exact (mul_le_mul_of_nonneg_right hadd_le (by positivity)).trans_lt
      (by rw [max_mul_of_nonneg _ _ (by positivity), one_mul]; exact max_lt hα hx)
  change ‖qBracket (qPow q α) (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n‖ ≤ (max 1 ‖x‖) ^ n
  rw [norm_pow, norm_qBracket_eq huα hadd_lt]
  exact pow_le_pow_left₀ (norm_nonneg _) hadd_le n

/-- Ultrametric integrality bound for modified $q$-Genocchi numbers:
`‖g_{n+1,q}^{(α,β)} / (n + 1)‖ ≤ 1`. -/
theorem norm_modQGenocchi_div_le_one (hp2 : p ≠ 2) {q α β : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) (n : ℕ) :
    ‖modQGenocchi hp2 q α β (n + 1) / ((n + 1 : ℕ) : ℂ_[p])‖ ≤ 1 := by
  have h := norm_modQGenocchiPoly_div_le hp2 hq hα hβ (x := 0) (by simp [Padic.expRadius_pos]) n
  simpa only [modQGenocchi_def, norm_zero, max_eq_left zero_le_one, one_pow] using h

/-- **Eq. (1.4)** (`main.tex:318-327`): exponential generating function identity for modified
$q$-Genocchi polynomials with weights $\alpha$ and $\beta$:
$\sum_{n=0}^{\infty} g_{n,q}^{(\alpha,\beta)}(x) \frac{t^n}{n!} =
t \int_{\mathbb{Z}_p} q^{-\beta \xi} \exp([x + \xi]_{q^\alpha} t)\, d\mu_{-q^\beta}(\xi)$
whenever `max 1 ‖x‖ * ‖t‖ < expRadius p`. -/
theorem modQGenocchiPoly_generating (hp2 : p ≠ 2) {q α β x t : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p)
    (ht : max 1 ‖x‖ * ‖t‖ < Padic.expRadius p) :
    let uβ := qPow q β
    let huβ : ‖uβ - 1‖ < 1 :=
      (norm_qPow_sub_one_eq hq hβ).trans_lt (hβ.trans Padic.expRadius_lt_one)
    let uα := qPow q α
    ∃ hc : Continuous (fun ξ : ℤ_[p] ↦
        Padic.exp (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) * t)),
      ∑' n : ℕ, modQGenocchiPoly hp2 q α β x n * (t ^ n / (n.factorial : ℂ_[p])) =
        t * weightedFermionicQIntegral hp2 uβ huβ ⟨_, hc⟩ := by
  intro uβ huβ uα
  have huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
  have hxuα : ‖x‖ * ‖uα - 1‖ < Padic.expRadius p := by rw [norm_qPow_sub_one_eq hq hα]; exact hx
  let F : ℕ → C(ℤ_[p], ℂ_[p]) := fun n ↦
    ((n.factorial : ℂ_[p])⁻¹ * t ^ n) •
      ⟨fun ξ : ℤ_[p] ↦ qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n,
        (continuous_qBracket_add_padicInt huα hxuα).pow n⟩
  have hM0 : 0 ≤ max 1 ‖x‖ := le_max_of_le_left zero_le_one
  have hF_norm : ∀ n : ℕ, ‖F n‖ ≤ (max 1 ‖x‖ * ‖t‖ / Padic.expRadius p) ^ n := fun n ↦ by
    rw [ContinuousMap.norm_le _ (pow_nonneg (div_nonneg (mul_nonneg hM0 (norm_nonneg t))
      Padic.expRadius_pos.le) n)]
    intro ξ
    have hξ_le : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact ξ.norm_le_one
    have hadd_le : ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ max 1 ‖x‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_right _ _)
        (hξ_le.trans (le_max_left _ _)))
    have hadd_lt : ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ * ‖uα - 1‖ < Padic.expRadius p := by
      rw [norm_qPow_sub_one_eq hq hα]
      exact (mul_le_mul_of_nonneg_right hadd_le (by positivity)).trans_lt
        (by rw [max_mul_of_nonneg _ _ (by positivity), one_mul]; exact max_lt hα hx)
    change ‖((n.factorial : ℂ_[p])⁻¹ * t ^ n) *
        qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_qBracket_eq huα hadd_lt]
    have hleg := Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := ℂ_[p]) n
    have hrp : 0 < Padic.expRadius p := Padic.expRadius_pos
    calc ‖((n.factorial : ℂ_[p])⁻¹)‖ * ‖t‖ ^ n * ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ^ n
      _ ≤ ‖((n.factorial : ℂ_[p])⁻¹)‖ * ‖t‖ ^ n * (max 1 ‖x‖) ^ n := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hadd_le n) (by positivity)
      _ = (‖((n.factorial : ℂ_[p])⁻¹)‖ * Padic.expRadius p ^ n) *
            (max 1 ‖x‖ * ‖t‖ / Padic.expRadius p) ^ n := by
          rw [div_pow, mul_pow]; field_simp [hrp.ne']
      _ ≤ 1 * (max 1 ‖x‖ * ‖t‖ / Padic.expRadius p) ^ n :=
          mul_le_mul_of_nonneg_right hleg (by positivity)
      _ = (max 1 ‖x‖ * ‖t‖ / Padic.expRadius p) ^ n := one_mul _
  have hF_zero : Tendsto (fun n ↦ ‖F n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hF_norm
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (mul_nonneg hM0 (norm_nonneg t))
        Padic.expRadius_pos.le) ((div_lt_one Padic.expRadius_pos).mpr ht))
  have hpt : ∀ ξ : ℤ_[p],
      (∑' n : ℕ, F n ξ) =
        Padic.exp (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) * t) := fun ξ ↦ by
    rw [Padic.exp_def]
    refine tsum_congr fun n ↦ ?_
    change ((n.factorial : ℂ_[p])⁻¹ * t ^ n) *
        qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n =
      (n.factorial : ℂ_[p])⁻¹ *
        (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) * t) ^ n
    rw [mul_pow]; ring
  obtain ⟨_, _, hc_sum, _⟩ := PadicInt.fermionicIntegral_tsum_of_tendsto_norm_zero hp2
    (K := ℂ_[p]) hF_zero
  have hc : Continuous (fun ξ : ℤ_[p] ↦
      Padic.exp (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) * t)) :=
    (funext hpt) ▸ hc_sum
  refine ⟨hc, ?_⟩
  have hint_eq : weightedFermionicQIntegral hp2 uβ huβ ⟨_, hc⟩ =
      ∑' n : ℕ, weightedFermionicQIntegral hp2 uβ huβ (F n) := by
    rw [show (⟨fun ξ : ℤ_[p] ↦ Padic.exp (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) * t),
        hc⟩ : C(ℤ_[p], ℂ_[p])) = ⟨fun ξ : ℤ_[p] ↦ ∑' n : ℕ, F n ξ, hc_sum⟩ from
        ContinuousMap.ext fun ξ ↦ (hpt ξ).symm]
    exact weightedFermionicQIntegral_tsum_apply hp2 huβ hF_zero hc_sum
  have hterm : ∀ n : ℕ,
      t * weightedFermionicQIntegral hp2 uβ huβ (F n) =
        modQGenocchiPoly hp2 q α β x (n + 1) * (t ^ (n + 1) / ((n + 1).factorial : ℂ_[p])) := by
    intro n
    dsimp only [F]
    rw [weightedFermionicQIntegral_smul hp2 huβ, ← modQGenocchiPoly_witt hp2 hq hα hβ hx n]
    have hfac : ((n + 1).factorial : ℂ_[p]) = ((n + 1 : ℕ) : ℂ_[p]) * (n.factorial : ℂ_[p]) := by
      exact_mod_cast Nat.factorial_succ n
    have hn1 : ((n + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hnf : (n.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hfac, pow_succ]
    field_simp [hn1, hnf]
  have hsum_int : Summable (fun n : ℕ ↦ weightedFermionicQIntegral hp2 uβ huβ (F n)) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (div_nonneg (mul_nonneg hM0 (norm_nonneg t))
        Padic.expRadius_pos.le) ((div_lt_one Padic.expRadius_pos).mpr ht)) fun n ↦ ?_
    exact (norm_weightedFermionicQIntegral_le hp2 huβ (F n)).trans (hF_norm n)
  have hsum_shift : Summable (fun n : ℕ ↦
      modQGenocchiPoly hp2 q α β x n * (t ^ n / (n.factorial : ℂ_[p]))) := by
    rw [← summable_nat_add_iff 1]
    exact (hsum_int.mul_left t).congr hterm
  rw [hint_eq, ← tsum_mul_left, hsum_shift.tsum_eq_zero_add, modQGenocchiPoly_zero, zero_mul,
    zero_add]
  exact tsum_congr fun n ↦ (hterm n).symm

/-- Specialization at $q = 1$: `modQGenocchiPoly hp2 1 α β x n = G_n(x)`. -/
@[simp, grind =] theorem modQGenocchiPoly_one (hp2 : p ≠ 2) (α β x : ℂ_[p]) (n : ℕ) :
    modQGenocchiPoly hp2 (1 : ℂ_[p]) α β x n = Polynomial.aeval x (Polynomial.genocchi n) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := modQGenocchiPoly_witt hp2 (q := (1 : ℂ_[p])) (α := α) (β := β) (x := x)
      (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos])
      (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos]) n
    have hn1 : ((n + 1 : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [div_eq_iff hn1] at h
    rw [h, aeval_genocchi_succ_eq_mul_euler, mul_comm _ ((n + 1 : ℕ) : ℂ_[p])]
    congr 1
    simp only [qPow_one_left, qBracket_one_left, weightedFermionicQIntegral_one]
    exact PadicInt.fermionicIntegral_add_pow hp2 (K := ℂ_[p]) x n

/-- Specialization at $q = 1$: `modQGenocchi hp2 1 α β n = G_n`. -/
@[simp, grind =] theorem modQGenocchi_one_eq_genocchiNumber (hp2 : p ≠ 2) (α β : ℂ_[p]) (n : ℕ) :
    modQGenocchi hp2 (1 : ℂ_[p]) α β n = algebraMap ℚ ℂ_[p] (genocchiNumber n) := by
  rw [modQGenocchi_def, modQGenocchiPoly_one, Polynomial.aeval_genocchi_zero]

/-- Classical limit $\lim_{q \to 1} g_{n,q}^{(\alpha,\beta)}(x) = G_n(x)$ in `ℂ_[p]`. -/
theorem tendsto_modQGenocchiPoly_one (hp2 : p ≠ 2) (α β x : ℂ_[p]) (n : ℕ) :
    Tendsto (fun q : ℂ_[p] ↦ modQGenocchiPoly hp2 q α β x n) (𝓝 1)
      (𝓝 (Polynomial.aeval x (Polynomial.genocchi n))) := by
  cases n with
  | zero => simp
  | succ n =>
    set M : ℝ := max 1 ‖x‖
    set S : ℝ := max 1 (max ‖α‖ (max ‖β‖ (‖x‖ * ‖α‖)))
    have hM0 : 0 ≤ M := le_max_of_le_left zero_le_one
    have hS : 0 < S := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hrad : 0 < Padic.expRadius p / S := div_pos Padic.expRadius_pos hS
    have h2 : (2 : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp
      (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
    have hcoeff : Tendsto (fun q : ℂ_[p] ↦ (1 + qPow q β) / 2) (𝓝 1) (𝓝 1) := by
      have h := ((tendsto_const_nhds (x := (1 : ℂ_[p]))).add (tendsto_qPow_one β)).div_const 2
      simpa only [one_add_one_eq_two, div_self h2] using h
    have hint : Tendsto (fun q : ℂ_[p] ↦
        if h : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
            ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p then
          PadicInt.fermionicIntegral p hp2 (K := ℂ_[p])
            ⟨fun ξ : ℤ_[p] ↦ qBracket (qPow q α) (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n,
              (continuous_qBracket_add_padicInt
                ((norm_qPow_sub_one_eq h.1 h.2.1).trans_lt h.2.1)
                (by rw [norm_qPow_sub_one_eq h.1 h.2.1]; exact h.2.2)).pow n⟩
        else 0) (𝓝 1) (𝓝 (Polynomial.aeval x (Polynomial.euler n))) := by
      rw [← PadicInt.fermionicIntegral_add_pow hp2 (K := ℂ_[p]) x n,
        tendsto_iff_norm_sub_tendsto_zero]
      set C : ℝ := max M (M ^ 2) * M ^ (n - 1) * (‖α‖ / Padic.expRadius p)
      have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (le_max_of_le_left hM0) (pow_nonneg hM0 _))
        (div_nonneg (norm_nonneg α) Padic.expRadius_pos.le)
      have hzero : Tendsto (fun q : ℂ_[p] ↦ C * ‖q - 1‖) (𝓝 1) (𝓝 0) := by
        have hq0 : Tendsto (fun q : ℂ_[p] ↦ ‖q - 1‖) (𝓝 1) (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
        simpa only [mul_zero] using hq0.const_mul C
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
      filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) hrad] with q hq
      have hq_lt : ‖q - 1‖ < Padic.expRadius p / S := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hq
      have hq1 : ‖q - 1‖ < Padic.expRadius p :=
        hq_lt.trans_le (div_le_self Padic.expRadius_pos.le (le_max_left _ _))
      have hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p := by
        calc ‖α‖ * ‖q - 1‖
          _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
          _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
          _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
      have hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p := by
        calc ‖x‖ * (‖α‖ * ‖q - 1‖)
          _ = (‖x‖ * ‖α‖) * ‖q - 1‖ := by ring
          _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right
              (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              (norm_nonneg _)
          _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
          _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
      have hcond : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
          ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p := ⟨hq1, hα, hx⟩
      rw [dite_eq_left hcond, ← map_sub]
      refine (PadicInt.norm_fermionicIntegral_le hp2 (K := ℂ_[p]) _).trans ?_
      rw [ContinuousMap.norm_le _ (mul_nonneg hC0 (norm_nonneg _))]
      intro ξ
      set z : ℂ_[p] := x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])
      set uα : ℂ_[p] := qPow q α
      have huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq1 hα).trans_lt hα
      have hξ_le : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ 1 := by
        rw [norm_algebraMap']; exact ξ.norm_le_one
      have hz_le : ‖z‖ ≤ M := (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (le_max_right _ _) (hξ_le.trans (le_max_left _ _)))
      have hzuα : ‖z‖ * ‖uα - 1‖ < Padic.expRadius p := by
        rw [norm_qPow_sub_one_eq hq1 hα]
        exact (mul_le_mul_of_nonneg_right hz_le (by positivity)).trans_lt
          (by rw [max_mul_of_nonneg _ _ (by positivity), one_mul]; exact max_lt hα hx)
      change ‖qBracket uα z ^ n - z ^ n‖ ≤ C * ‖q - 1‖
      cases n with
      | zero => simp only [pow_zero, sub_self, norm_zero]; exact mul_nonneg hC0 (norm_nonneg _)
      | succ m =>
        have htele : qBracket uα z ^ (m + 1) - z ^ (m + 1) =
            (qBracket uα z - z) *
              ∑ k ∈ Finset.range (m + 1), qBracket uα z ^ k * z ^ (m - k) := by
          simpa only [mul_comm, Nat.add_sub_cancel] using
            (geom_sum₂_mul (qBracket uα z) z (m + 1)).symm
        rw [htele, norm_mul]
        have hsum_le : ‖∑ k ∈ Finset.range (m + 1), qBracket uα z ^ k * z ^ (m - k)‖ ≤ M ^ m :=
          IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM0 m) fun k hk ↦ by
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [norm_mul, norm_pow, norm_pow, norm_qBracket_eq huα hzuα, ← pow_add,
              Nat.add_sub_cancel' hkm]
            exact pow_le_pow_left₀ (norm_nonneg z) hz_le m
        have hfrac0 : 0 ≤ ‖α‖ * ‖q - 1‖ / Padic.expRadius p :=
          div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) Padic.expRadius_pos.le
        have hdiff_le : ‖qBracket uα z - z‖ ≤ max M (M ^ 2) * (‖α‖ * ‖q - 1‖ / Padic.expRadius p) :=
          (norm_qBracket_sub_le huα hzuα).trans <| by
            rw [norm_qPow_sub_one_eq hq1 hα]
            exact mul_le_mul_of_nonneg_right
              (max_le_max hz_le (pow_le_pow_left₀ (norm_nonneg z) hz_le 2)) hfrac0
        calc ‖qBracket uα z - z‖ * ‖∑ k ∈ Finset.range (m + 1), qBracket uα z ^ k * z ^ (m - k)‖
          _ ≤ (max M (M ^ 2) * (‖α‖ * ‖q - 1‖ / Padic.expRadius p)) * M ^ m :=
              mul_le_mul hdiff_le hsum_le (norm_nonneg _)
                (mul_nonneg (le_max_of_le_left hM0) hfrac0)
          _ = C * ‖q - 1‖ := by simp only [C, Nat.add_sub_cancel]; ring
    have hprod : Tendsto (fun q : ℂ_[p] ↦ ((n + 1 : ℕ) : ℂ_[p]) *
        (((1 + qPow q β) / 2) *
          if h : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
              ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p then
            PadicInt.fermionicIntegral p hp2 (K := ℂ_[p])
              ⟨fun ξ : ℤ_[p] ↦ qBracket (qPow q α) (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n,
                (continuous_qBracket_add_padicInt
                  ((norm_qPow_sub_one_eq h.1 h.2.1).trans_lt h.2.1)
                  (by rw [norm_qPow_sub_one_eq h.1 h.2.1]; exact h.2.2)).pow n⟩
          else 0))
        (𝓝 1) (𝓝 (((n + 1 : ℕ) : ℂ_[p]) * (1 * Polynomial.aeval x (Polynomial.euler n)))) :=
      (hcoeff.mul hint).const_mul ((n + 1 : ℕ) : ℂ_[p])
    rw [one_mul, ← aeval_genocchi_succ_eq_mul_euler] at hprod
    refine hprod.congr' ?_
    filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) hrad] with q hq
    have hq_lt : ‖q - 1‖ < Padic.expRadius p / S := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hq
    have hq1 : ‖q - 1‖ < Padic.expRadius p :=
      hq_lt.trans_le (div_le_self Padic.expRadius_pos.le (le_max_left _ _))
    have hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p := by
      calc ‖α‖ * ‖q - 1‖
        _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
        _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
        _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
    have hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p := by
      calc ‖β‖ * ‖q - 1‖
        _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (norm_nonneg _)
        _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
        _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
    have hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p := by
      calc ‖x‖ * (‖α‖ * ‖q - 1‖)
        _ = (‖x‖ * ‖α‖) * ‖q - 1‖ := by ring
        _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
            (norm_nonneg _)
        _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
        _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
    have hcond3 : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
        ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p := ⟨hq1, hα, hx⟩
    have hcond4 : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
        ‖β‖ * ‖q - 1‖ < Padic.expRadius p ∧ ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p :=
      ⟨hq1, hα, hβ, hx⟩
    simp only [modQGenocchiPoly, dite_eq_left hcond3, dite_eq_left hcond4,
      weightedFermionicQIntegral_eq_half_mul_fermionicIntegral]

/-- Classical limit $\lim_{q \to 1} g_{n,q}^{(\alpha,\beta)} = G_n$ in `ℂ_[p]`. -/
theorem tendsto_modQGenocchi_one (hp2 : p ≠ 2) (α β : ℂ_[p]) (n : ℕ) :
    Tendsto (fun q : ℂ_[p] ↦ modQGenocchi hp2 q α β n) (𝓝 1)
      (𝓝 (algebraMap ℚ ℂ_[p] (genocchiNumber n))) := by
  simpa only [modQGenocchi_def, Polynomial.aeval_genocchi_zero] using
    tendsto_modQGenocchiPoly_one hp2 α β 0 n

end ModQGenocchi

/-! ### 4. Modified $q$-Euler numbers with weight $\alpha$ and Genocchi relation -/

section ModQEuler

/-- **Eq. (1.6)** (repaired, `main.tex:347-355`): modified $q$-Euler numbers
$\widetilde{\xi}_{n,q}^{(\alpha)} = \int_{\mathbb{Z}_p} q^{-\xi} [\xi]_{q^\alpha}^n\,
d\mu_{-q}(\xi)$ with weight $\alpha$, defined on `‖q - 1‖ < r_p` and `‖α‖ * ‖q - 1‖ < r_p`
(extended by `0` outside). -/
@[expose] noncomputable def modQEuler (hp2 : p ≠ 2) (q α : ℂ_[p]) (n : ℕ) : ℂ_[p] :=
  @dite _ (‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (Classical.propDecidable _)
    (fun h ↦
      let uα := qPow q α
      let huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq h.1 h.2).trans_lt h.2
      weightedFermionicQIntegral hp2 q (h.1.trans Padic.expRadius_lt_one)
        ⟨fun ξ : ℤ_[p] ↦ qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n,
          (continuous_qBracket_padicInt huα).pow n⟩)
    (fun _ ↦ 0)

/-- Integral representation of `modQEuler` inside the convergence disc. -/
theorem modQEuler_eq_integral (hp2 : p ≠ 2) {q α : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p) (n : ℕ) :
    let uα := qPow q α
    let huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
    modQEuler hp2 q α n =
      weightedFermionicQIntegral hp2 q (hq.trans Padic.expRadius_lt_one)
        ⟨fun ξ : ℤ_[p] ↦ qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ n,
          (continuous_qBracket_padicInt huα).pow n⟩ := by
  intro uα huα
  have hcond : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p := ⟨hq, hα⟩
  simp only [modQEuler, dite_eq_left hcond]; rfl

/-- **Proposition 1** / **Eq. (1.7)** (`main.tex:360-367`): relation between modified $q$-Euler
numbers and modified $q$-Genocchi numbers at $\beta = 1$:
$\widetilde{\xi}_{n,q}^{(\alpha)} = g_{n+1,q}^{(\alpha, 1)} / (n + 1)$ whenever
`‖q - 1‖ < expRadius p` and `‖α‖ * ‖q - 1‖ < expRadius p`. -/
theorem modQEuler_eq_modQGenocchi_div (hp2 : p ≠ 2) {q α : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p) (n : ℕ) :
    modQEuler hp2 q α n = modQGenocchi hp2 q α 1 (n + 1) / ((n + 1 : ℕ) : ℂ_[p]) := by
  have h1 : ‖(1 : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p := by simpa only [norm_one, one_mul]
  rw [modQEuler_eq_integral hp2 hq hα n, modQGenocchi_witt hp2 hq hα h1 n]
  simp_rw [weightedFermionicQIntegral_eq_half_mul_fermionicIntegral, qPow_one_right hq]

/-- Ultrametric integrality bound `‖modQEuler hp2 q α n‖ ≤ 1`. -/
theorem norm_modQEuler_le_one (hp2 : p ≠ 2) {q α : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p) (n : ℕ) :
    ‖modQEuler hp2 q α n‖ ≤ 1 := by
  have h1 : ‖(1 : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p := by simpa only [norm_one, one_mul]
  rw [modQEuler_eq_modQGenocchi_div hp2 hq hα n]
  exact norm_modQGenocchi_div_le_one hp2 hq hα h1 n

/-- Specialization at $n = 0$: $\widetilde{\xi}_{0,q}^{(\alpha)} = [2]_q / 2$. -/
theorem modQEuler_zero (hp2 : p ≠ 2) {q α : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p) :
    modQEuler hp2 q α 0 = qBracket q (2 : ℂ_[p]) / 2 := by
  have h1 : ‖(1 : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p := by simpa only [norm_one, one_mul]
  rw [modQEuler_eq_modQGenocchi_div hp2 hq hα 0, Nat.cast_one, div_one,
    modQGenocchi_one_index hp2 hq hα h1, qPow_one_right hq]

/-- Specialization at $q = 1$: $\widetilde{\xi}_{n,1}^{(\alpha)} = E_n(0)$. -/
@[simp, grind =] theorem modQEuler_one_eq_eulerZero (hp2 : p ≠ 2) (α : ℂ_[p]) (n : ℕ) :
    modQEuler hp2 (1 : ℂ_[p]) α n = algebraMap ℚ ℂ_[p] ((Polynomial.euler n).eval 0) := by
  rw [modQEuler_eq_modQGenocchi_div hp2 (by simp [Padic.expRadius_pos])
      (by simp [Padic.expRadius_pos]) n,
    modQGenocchi_one_eq_genocchiNumber, eulerZero_eq_genocchiNumber_div, map_div₀, map_natCast]

/-- Classical limit $\lim_{q \to 1} \widetilde{\xi}_{n,q}^{(\alpha)} = E_n(0)$ in `ℂ_[p]`. -/
theorem tendsto_modQEuler_one (hp2 : p ≠ 2) (α : ℂ_[p]) (n : ℕ) :
    Tendsto (fun q : ℂ_[p] ↦ modQEuler hp2 q α n) (𝓝 1)
      (𝓝 (algebraMap ℚ ℂ_[p] ((Polynomial.euler n).eval 0))) := by
  set S : ℝ := max 1 ‖α‖
  have hS : 0 < S := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrad : 0 < Padic.expRadius p / S := div_pos Padic.expRadius_pos hS
  have hlim : Tendsto (fun q : ℂ_[p] ↦ modQGenocchi hp2 q α 1 (n + 1) / ((n + 1 : ℕ) : ℂ_[p]))
      (𝓝 1) (𝓝 (algebraMap ℚ ℂ_[p] ((Polynomial.euler n).eval 0))) := by
    rw [eulerZero_eq_genocchiNumber_div, map_div₀, map_natCast]
    exact (tendsto_modQGenocchi_one hp2 α 1 (n + 1)).div_const _
  refine hlim.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (1 : ℂ_[p]) hrad] with q hq
  have hq_lt : ‖q - 1‖ < Padic.expRadius p / S := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hq
  have hq1 : ‖q - 1‖ < Padic.expRadius p :=
    hq_lt.trans_le (div_le_self Padic.expRadius_pos.le (le_max_left _ _))
  have hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p := by
    calc ‖α‖ * ‖q - 1‖
      _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
      _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
  exact (modQEuler_eq_modQGenocchi_div hp2 hq1 hα n).symm

end ModQEuler

end Papers.arxiv_1201_1309
