module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Serkan Aracı and Mehmet Acikgoz, "q-Analogue of p-Adic log Γ type functions associated with
Modified q-extension of Genocchi numbers with weight α and β", arXiv:1201.1309v2 (Jan. 20, 2012),
https://arxiv.org/abs/1201.1309v2. Original paper copyright (c) 2012 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1201_1309.GenocchiEuler

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# $q$-Analogue of $p$-Adic $\log\Gamma$-Type Functions with Weights $\alpha$ and $\beta$

This module formalizes the $p$-adic $\log\Gamma$-type functions and all main theorems and
corollaries of Aracı and Acikgoz (`arXiv:1201.1309v2`, `main.tex`):

* Repaired derivative identity for $(1 + x)\log(1 + x)$ (repaired Eq. (1.10)) and the exact
  power-series expansion (Eqs. (1.11)–(1.12)).
* Kim's $q$-analogue `kimQLogGamma` ($G_{p,q}$, Eq. (1.13)), the weight-$\alpha$ analogue
  `weightedQLogGamma` ($G_{p,q}^{(\alpha)}$, Eq. (1.14), with $G_{p,q}^{(1)} = G_{p,q}$), the
  modified weight-$(\alpha, \beta)$ analogue `modQLogGamma` ($G_{p,q}^{(\alpha,\beta)}$,
  Eq. (1.15)), the classical unweighted fermionic $p$-adic $\log\Gamma$ function
  `fermionicLogGamma` ($G_{p,1}$), and the limit $\lim_{q \to 1} G_{p,q}^{(\alpha,\beta)}(x) =
  G_{p,1}(x)$ for all $x \in \mathbb{C}_p \setminus \mathbb{Z}_p$.
* **Theorem 1** (`modQLogGamma_add_one_add`): functional difference equation
  $G_{p,q}^{(\alpha,\beta)}(x + 1) + G_{p,q}^{(\alpha,\beta)}(x) =
  [2]_{q^\beta} [x]_{q^\alpha} (\log_p [x]_{q^\alpha} - 1)$ on
  $\mathbb{C}_p \setminus \mathbb{Z}_p$.
* **Eq. (1.17)** (`qBracket_add_mul_log_sub_one_eq_tsum`): asymptotic expansion
  of $[x + \xi]_{q^\alpha} (\log_p [x + \xi]_{q^\alpha} - 1)$ for $1 < \lVert x \rVert$.
* **Theorem 2** (repaired Eq. (1.18), `modQLogGamma_eq_tsum_modQGenocchi`): Stirling-type
  expansion of $G_{p,q}^{(\alpha,\beta)}(x)$ in terms of $g_{n+2,q}^{(\alpha,\beta)}$ for
  $1 < \lVert x \rVert$.
* **Corollary 1** (repaired, `modQLogGamma_one_eq_tsum_genocchi` and
  `tendsto_modQLogGamma_one_eq_tsum_genocchi`): classical $q \to 1$ expansion in terms
  of Genocchi numbers $G_{n+2} / x^n$.
* **Theorem 3** (repaired Eq. (1.19), `modQLogGamma_one_beta_eq_tsum_modQEuler`):
  $\beta = 1$ expansion of $G_{p,q}^{(\alpha,1)}(x)$ in terms of modified $q$-Euler numbers
  $\widetilde{\xi}_{n+1,q}^{(\alpha)}$.
* **Corollary 2** (repaired, `modQLogGamma_one_eq_tsum_eulerZero` and
  `tendsto_modQLogGamma_one_eq_tsum_eulerZero`): classical $q \to 1$ expansion in terms
  of Euler polynomial values $E_{n+1}(0) / x^n$.

## Main declarations

All declarations reside in `namespace Papers.arxiv_1201_1309`.

* `hasDerivAt_one_add_mul_logOneAdd_eq_tsum`: repaired Eq. (1.10).
* `one_add_mul_logOneAdd_eq_tsum_add_const`: Eqs. (1.11)–(1.12).
* `fermionicLogGamma`, `kimQLogGamma`, `weightedQLogGamma`, `modQLogGamma`: Eqs. (1.13)–(1.15).
* `weightedQLogGamma_one_alpha`, `tendsto_modQLogGamma_one`: specializations and
  $\lim_{q \to 1} G_{p,q}^{(\alpha,\beta)}(x) = G_{p,1}(x)$.
* `modQLogGamma_add_one_add`: **Theorem 1**.
* `qBracket_add_mul_log_sub_one_eq_tsum`: Eq. (1.17).
* `modQLogGamma_eq_tsum_modQGenocchi`: **Theorem 2** (repaired Eq. (1.18)).
* `modQLogGamma_one_eq_tsum_genocchi`, `tendsto_modQLogGamma_one_eq_tsum_genocchi`:
  **Corollary 1** (repaired).
* `modQLogGamma_one_beta_eq_tsum_modQEuler`: **Theorem 3** (repaired Eq. (1.19)).
* `modQLogGamma_one_eq_tsum_eulerZero`, `tendsto_modQLogGamma_one_eq_tsum_eulerZero`:
  **Corollary 2** (repaired).

## Source correspondence

- `arXiv:1201.1309v2` (`main.tex`):
  - Eq. (1.10) (lines 408–423): `hasDerivAt_one_add_mul_logOneAdd_eq_tsum` (repaired).
  - Eqs. (1.11)–(1.12) (lines 425–437): `one_add_mul_logOneAdd_eq_tsum_add_const`,
    `eq_zero_of_one_add_mul_logOneAdd_add_const`.
  - Eq. (1.13) (lines 451–460): `kimQLogGamma`.
  - Eq. (1.14) (lines 474–486): `weightedQLogGamma`, `weightedQLogGamma_one_alpha`.
  - Eq. (1.15) (lines 500–509): `modQLogGamma`.
  - Theorem 1 (lines 514–522): `modQLogGamma_add_one_add`.
  - Eq. (1.17) (lines 539–546): `qBracket_add_mul_log_sub_one_eq_tsum`.
  - Theorem 2 / Eq. (1.18) (lines 554–576): `modQLogGamma_eq_tsum_modQGenocchi`
    (repaired index $g_{n+2,q}^{(\alpha,\beta)}$ and domain $1 < \lVert x \rVert$).
  - Corollary 1 (lines 578–586): `modQLogGamma_one_eq_tsum_genocchi`,
    `tendsto_modQLogGamma_one_eq_tsum_genocchi` (repaired $G_{n+2} / x^n$ and
    $1 < \lVert x \rVert$).
  - Theorem 3 / Eq. (1.19) (lines 588–600): `modQLogGamma_one_beta_eq_tsum_modQEuler`
    (repaired index $\widetilde{\xi}_{n+1,q}^{(\alpha)}$ and domain $1 < \lVert x \rVert$).
  - Corollary 2 (lines 602–611): `modQLogGamma_one_eq_tsum_eulerZero`,
    `tendsto_modQLogGamma_one_eq_tsum_eulerZero` (repaired $E_{n+1}(0) / x^n$ and
    $1 < \lVert x \rVert$).

## Formalization notes

See `README.md` (`## Formalization Notes`) and `ErrataWitnesses.lean` for compiling
counterexamples on $\mathbb{C}_3$ and $\mathbb{C}_5$ to the printed forms of Eq. (1.10),
Eq. (1.17) on $\lVert x \rVert \le 1$, Theorem 2 (Eq. (1.18)), Corollary 1, Theorem 3
(Eq. (1.19)), and Corollary 2.
-/

public section

open Filter Topology PadicComplex
open scoped Nat

namespace Papers.arxiv_1201_1309

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### 1. Derivative and power-series identities for $(1 + x)\log(1 + x)$ -/

section LogSeriesIdentities

/-- **Eq. (1.10)** (repaired, `main.tex:408-423`): for `‖x‖ < 1`, the derivative of
`z ↦ (1 + z) * logOneAdd z` at `x` equals
`1 + logOneAdd x = 1 + ∑' n : ℕ, (-1)^n * x^(n + 1) / (n + 1)`. -/
theorem hasDerivAt_one_add_mul_logOneAdd_eq_tsum {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    HasDerivAt (fun z : ℂ_[p] ↦ (1 + z) * logOneAdd z)
      (1 + ∑' n : ℕ, (-1 : ℂ_[p]) ^ n * x ^ (n + 1) / ((n + 1 : ℕ) : ℂ_[p])) x := by
  simpa only [← logOneAdd_def] using hasDerivAt_one_add_mul_logOneAdd hx

/-- **Eqs. (1.11)–(1.12)** (`main.tex:425-437`): on the open unit disc `‖x‖ < 1`,
`(1 + x) * logOneAdd x = (∑' n : ℕ, (-1)^n / ((n + 1) * (n + 2)) * x^(n + 2)) + x`. -/
theorem one_add_mul_logOneAdd_eq_tsum_add_const {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    (1 + x) * logOneAdd x =
      (∑' n : ℕ, (-1 : ℂ_[p]) ^ n / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) * x ^ (n + 2)) + x := by
  rw [one_add_mul_logOneAdd_eq_tsum hx, add_comm]

/-- **Eqs. (1.11)–(1.12)** (`main.tex:425-437`): determination of the additive integration
constant `c = 0` for `(1 + x) * logOneAdd x` by evaluating at `x = 0`. -/
theorem eq_zero_of_one_add_mul_logOneAdd_add_const {c : ℂ_[p]}
    (hc : ∀ x : ℂ_[p], ‖x‖ < 1 → (1 + x) * logOneAdd x =
      (∑' n : ℕ, (-1 : ℂ_[p]) ^ n / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) * x ^ (n + 2)) + x + c) :
    c = 0 := by
  have h0 := hc 0 (by simp)
  simp only [add_zero, logOneAdd_zero, mul_zero, zero_pow (Nat.succ_ne_zero _), tsum_zero,
    zero_add] at h0
  exact h0.symm

end LogSeriesIdentities

/-! ### 2. $p$-adic $\log\Gamma$-type functions on $\mathbb{C}_p \setminus \mathbb{Z}_p$ -/

section LogGammaDefs

/-- Every `x ∈ ℂ_[p] \ ℤ_[p]` satisfies `x + ξ ≠ 0` for all `ξ ∈ ℤ_[p]`. -/
theorem add_padicInt_ne_zero {x : ℂ_[p]}
    (hx : x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) (ξ : ℤ_[p]) :
    x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]) ≠ 0 := by
  intro h
  exact hx ⟨-ξ, by
    dsimp only
    rw [PadicInt.coe_neg, map_neg]
    exact (eq_neg_of_add_eq_zero_left h).symm⟩

/-- If `x ∈ ℂ_[p] \ ℤ_[p]`, then `x + 1 ∈ ℂ_[p] \ ℤ_[p]`. -/
theorem add_one_not_mem_range_padicInt {x : ℂ_[p]}
    (hx : x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :
    x + 1 ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) := by
  rintro ⟨ξ, hξ⟩
  dsimp only at hξ
  exact hx ⟨ξ - 1, by
    dsimp only
    rw [PadicInt.coe_sub, PadicInt.coe_one, map_sub, map_one, hξ, add_sub_cancel_right]⟩

/-- Every `x ∈ ℂ_[p]` with `1 < ‖x‖` lies in `ℂ_[p] \ ℤ_[p]`. -/
theorem not_mem_range_padicInt_of_one_lt_norm {x : ℂ_[p]} (hx : 1 < ‖x‖) :
    x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) := by
  rintro ⟨ξ, hξ⟩
  have hle : ‖x‖ ≤ 1 := by rw [← hξ, norm_algebraMap']; exact ξ.norm_le_one
  linarith

/-- Continuity of the $\log\Gamma$ integrand `ξ ↦ [x + ξ]_u * (log_p [x + ξ]_u - 1)` on `ℤ_[p]`
for `x ∈ ℂ_[p] \ ℤ_[p]` inside the `q`-power convergence disc. -/
theorem continuous_qBracket_add_mul_iwasawaLog_sub_one {u x : ℂ_[p]}
    (hu : ‖u - 1‖ < Padic.expRadius p) (hx : ‖x‖ * ‖u - 1‖ < Padic.expRadius p)
    (hx_not : x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :
    Continuous (fun ξ : ℤ_[p] ↦
      qBracket u (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
        (iwasawaLog (qBracket u (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1)) := by
  have hg : Continuous (fun ξ : ℤ_[p] ↦ qBracket u (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :=
    continuous_qBracket_add_padicInt hu hx
  have hne : ∀ ξ : ℤ_[p], qBracket u (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ≠ 0 := by
    intro ξ
    have hξ_le : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact ξ.norm_le_one
    have hadd_le : ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ max 1 ‖x‖ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_right _ _)
        (hξ_le.trans (le_max_left _ _)))
    have hadd_lt : ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ * ‖u - 1‖ < Padic.expRadius p :=
      (mul_le_mul_of_nonneg_right hadd_le (norm_nonneg _)).trans_lt
        (by rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]; exact max_lt hu hx)
    exact qBracket_ne_zero hu hadd_lt (add_padicInt_ne_zero hx_not ξ)
  exact hg.mul ((continuousOn_iwasawaLog.comp_continuous hg hne).sub continuous_const)

/-- The unweighted fermionic $p$-adic $\log\Gamma$ function
$G_{p,1}(x) = \int_{\mathbb{Z}_p} (x + \xi)(\log_p(x + \xi) - 1)\, d\mu_{-1}(\xi)$
on $\mathbb{C}_p \setminus \mathbb{Z}_p$ (extended by `0` on $\mathbb{Z}_p$). -/
@[expose] noncomputable def fermionicLogGamma (hp2 : p ≠ 2) (x : ℂ_[p]) : ℂ_[p] :=
  @dite _ (x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])))
    (Classical.propDecidable _)
    (fun hx ↦
      PadicInt.fermionicIntegral p hp2 (K := ℂ_[p])
        ⟨fun ξ : ℤ_[p] ↦ (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
            (iwasawaLog (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) - 1),
          by simpa only [qBracket_one_left] using
            continuous_qBracket_add_mul_iwasawaLog_sub_one (u := (1 : ℂ_[p]))
              (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos]) hx⟩)
    (fun _ ↦ 0)

/-- **Eq. (1.13)** (`main.tex:451-460`): Kim's $q$-analogue of the $p$-adic $\log\Gamma$ function
$G_{p,q}(x) = \int_{\mathbb{Z}_p} [x + \xi]_q (\log_p [x + \xi]_q - 1)\, d\mu_{-q}(\xi)$
on $\mathbb{C}_p \setminus \mathbb{Z}_p$ inside `‖q - 1‖ < r_p`, `‖x‖ * ‖q - 1‖ < r_p` (extended
by `0` outside). -/
@[expose] noncomputable def kimQLogGamma (hp2 : p ≠ 2) (q x : ℂ_[p]) : ℂ_[p] :=
  @dite _ (‖q - 1‖ < Padic.expRadius p ∧ ‖x‖ * ‖q - 1‖ < Padic.expRadius p ∧
      x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])))
    (Classical.propDecidable _)
    (fun h ↦
      PadicInt.fermionicQIntegral p hp2 q (h.1.trans Padic.expRadius_lt_one)
        ⟨fun ξ : ℤ_[p] ↦ qBracket q (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
            (iwasawaLog (qBracket q (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1),
          continuous_qBracket_add_mul_iwasawaLog_sub_one h.1 h.2.1 h.2.2⟩)
    (fun _ ↦ 0)

/-- **Eq. (1.14)** (`main.tex:474-486`): weight-$\alpha$ $q$-analogue of the $p$-adic $\log\Gamma$
function $G_{p,q}^{(\alpha)}(x) = \int_{\mathbb{Z}_p} [x + \xi]_{q^\alpha}
(\log_p [x + \xi]_{q^\alpha} - 1)\, d\mu_{-q}(\xi)$ on $\mathbb{C}_p \setminus \mathbb{Z}_p$
inside `‖q - 1‖ < r_p`, `‖α‖ * ‖q - 1‖ < r_p`, `‖x‖ * (‖α‖ * ‖q - 1‖) < r_p` (extended by `0`
outside). -/
@[expose] noncomputable def weightedQLogGamma (hp2 : p ≠ 2) (q α x : ℂ_[p]) : ℂ_[p] :=
  @dite _ (‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
      ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p ∧
      x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])))
    (Classical.propDecidable _)
    (fun h ↦
      let uα := qPow q α
      let huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq h.1 h.2.1).trans_lt h.2.1
      let hxuα : ‖x‖ * ‖uα - 1‖ < Padic.expRadius p := by
        rw [norm_qPow_sub_one_eq h.1 h.2.1]; exact h.2.2.1
      PadicInt.fermionicQIntegral p hp2 q (h.1.trans Padic.expRadius_lt_one)
        ⟨fun ξ : ℤ_[p] ↦ qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
            (iwasawaLog (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1),
          continuous_qBracket_add_mul_iwasawaLog_sub_one huα hxuα h.2.2.2⟩)
    (fun _ ↦ 0)

/-- **Eq. (1.15)** (`main.tex:500-509`): modified $q$-analogue of the $p$-adic $\log\Gamma$
function with weights $\alpha$ and $\beta$,
$G_{p,q}^{(\alpha,\beta)}(x) = \int_{\mathbb{Z}_p} q^{-\beta \xi} [x + \xi]_{q^\alpha}
(\log_p [x + \xi]_{q^\alpha} - 1)\, d\mu_{-q^\beta}(\xi)$,
on $\mathbb{C}_p \setminus \mathbb{Z}_p$ inside the $q$-power convergence disc (extended by `0`
outside). -/
@[expose] noncomputable def modQLogGamma (hp2 : p ≠ 2) (q α β x : ℂ_[p]) : ℂ_[p] :=
  @dite _ (‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
      ‖β‖ * ‖q - 1‖ < Padic.expRadius p ∧ ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p ∧
      x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])))
    (Classical.propDecidable _)
    (fun h ↦
      let uβ := qPow q β
      let huβ : ‖uβ - 1‖ < 1 :=
        (norm_qPow_sub_one_eq h.1 h.2.2.1).trans_lt (h.2.2.1.trans Padic.expRadius_lt_one)
      let uα := qPow q α
      let huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq h.1 h.2.1).trans_lt h.2.1
      let hxuα : ‖x‖ * ‖uα - 1‖ < Padic.expRadius p := by
        rw [norm_qPow_sub_one_eq h.1 h.2.1]; exact h.2.2.2.1
      weightedFermionicQIntegral hp2 uβ huβ
        ⟨fun ξ : ℤ_[p] ↦ qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
            (iwasawaLog (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1),
          continuous_qBracket_add_mul_iwasawaLog_sub_one huα hxuα h.2.2.2.2⟩)
    (fun _ ↦ 0)

/-- Specialization at weight $\alpha = 1$: $G_{p,q}^{(1)}(x) = G_{p,q}(x)$. -/
@[simp, grind =] theorem weightedQLogGamma_one_alpha (hp2 : p ≠ 2) (q x : ℂ_[p]) :
    weightedQLogGamma hp2 q (1 : ℂ_[p]) x = kimQLogGamma hp2 q x := by
  by_cases h : ‖q - 1‖ < Padic.expRadius p ∧ ‖x‖ * ‖q - 1‖ < Padic.expRadius p ∧
      x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))
  · have h' : ‖q - 1‖ < Padic.expRadius p ∧ ‖(1 : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p ∧
        ‖x‖ * (‖(1 : ℂ_[p])‖ * ‖q - 1‖) < Padic.expRadius p ∧
        x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) := by
      simpa only [norm_one, one_mul] using ⟨h.1, h.1, h.2.1, h.2.2⟩
    simp only [weightedQLogGamma, kimQLogGamma, dite_eq_left h, dite_eq_left h']
    congr 1; ext ξ; simp only [ContinuousMap.coe_mk, qPow_one_right h.1]
  · have h' : ¬(‖q - 1‖ < Padic.expRadius p ∧ ‖(1 : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p ∧
        ‖x‖ * (‖(1 : ℂ_[p])‖ * ‖q - 1‖) < Padic.expRadius p ∧
        x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) := by
      intro hc; exact h ⟨hc.1, by simpa only [norm_one, one_mul] using hc.2.2.1, hc.2.2.2⟩
    simp only [weightedQLogGamma, kimQLogGamma, dite_eq_right h, dite_eq_right h']

/-- Integral formula for `modQLogGamma` inside its convergence domain. -/
theorem modQLogGamma_eq_integral (hp2 : p ≠ 2) {q α β x : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p)
    (hx_not : x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :
    let uβ := qPow q β
    let huβ : ‖uβ - 1‖ < 1 :=
      (norm_qPow_sub_one_eq hq hβ).trans_lt (hβ.trans Padic.expRadius_lt_one)
    let uα := qPow q α
    let huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
    let hxuα : ‖x‖ * ‖uα - 1‖ < Padic.expRadius p := by rw [norm_qPow_sub_one_eq hq hα]; exact hx
    modQLogGamma hp2 q α β x =
      weightedFermionicQIntegral hp2 uβ huβ
        ⟨fun ξ : ℤ_[p] ↦ qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
            (iwasawaLog (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1),
          continuous_qBracket_add_mul_iwasawaLog_sub_one huα hxuα hx_not⟩ := by
  intro uβ huβ uα huα hxuα
  have hcond : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
      ‖β‖ * ‖q - 1‖ < Padic.expRadius p ∧ ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p ∧
      x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) :=
    ⟨hq, hα, hβ, hx, hx_not⟩
  simp only [modQLogGamma, dite_eq_left hcond]; rfl

/-- Specialization at $q = 1$: `modQLogGamma hp2 1 α β x = fermionicLogGamma hp2 x`. -/
@[simp, grind =] theorem modQLogGamma_one (hp2 : p ≠ 2) (α β x : ℂ_[p]) :
    modQLogGamma hp2 (1 : ℂ_[p]) α β x = fermionicLogGamma hp2 x := by
  by_cases hx : x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))
  · have hcond : ‖(1 : ℂ_[p]) - 1‖ < Padic.expRadius p ∧
        ‖α‖ * ‖(1 : ℂ_[p]) - 1‖ < Padic.expRadius p ∧
        ‖β‖ * ‖(1 : ℂ_[p]) - 1‖ < Padic.expRadius p ∧
        ‖x‖ * (‖α‖ * ‖(1 : ℂ_[p]) - 1‖) < Padic.expRadius p ∧
        x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) :=
      ⟨by simp [Padic.expRadius_pos], by simp [Padic.expRadius_pos],
        by simp [Padic.expRadius_pos], by simp [Padic.expRadius_pos], hx⟩
    simp only [modQLogGamma, fermionicLogGamma, dite_eq_left hcond, dite_eq_left hx, qPow_one_left,
      qBracket_one_left, weightedFermionicQIntegral_one]
  · have hcond : ¬(‖(1 : ℂ_[p]) - 1‖ < Padic.expRadius p ∧
        ‖α‖ * ‖(1 : ℂ_[p]) - 1‖ < Padic.expRadius p ∧
        ‖β‖ * ‖(1 : ℂ_[p]) - 1‖ < Padic.expRadius p ∧
        ‖x‖ * (‖α‖ * ‖(1 : ℂ_[p]) - 1‖) < Padic.expRadius p ∧
        x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :=
      fun h ↦ hx h.2.2.2.2
    simp only [modQLogGamma, fermionicLogGamma, dite_eq_right hcond, dite_eq_right hx]

/-- Classical limit $\lim_{q \to 1} G_{p,q}^{(\alpha,\beta)}(x) = G_{p,1}(x)$ for every
$x \in \mathbb{C}_p \setminus \mathbb{Z}_p$ and weights $\alpha, \beta \in \mathbb{C}_p$. -/
theorem tendsto_modQLogGamma_one (hp2 : p ≠ 2) (α β : ℂ_[p]) {x : ℂ_[p]}
    (hx_not : x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :
    Tendsto (fun q : ℂ_[p] ↦ modQLogGamma hp2 q α β x) (𝓝 1) (𝓝 (fermionicLogGamma hp2 x)) := by
  have hcont_add : Continuous (fun ξ : ℤ_[p] ↦ x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) :=
    continuous_const.add ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp
      PadicInt.isEmbedding_coe_ringHom.continuous)
  obtain ⟨ξ₀, -, hξ₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    hcont_add.norm.continuousOn
  set δ : ℝ := ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ₀ : ℚ_[p])‖
  have hδ : 0 < δ := norm_pos_iff.mpr (add_padicInt_ne_zero hx_not ξ₀)
  have hδ_le : ∀ ξ : ℤ_[p], δ ≤ ‖x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ :=
    fun ξ ↦ hξ₀_min (Set.mem_univ ξ)
  have hcont_log : Continuous (fun ξ : ℤ_[p] ↦
      iwasawaLog (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) - 1) :=
    (continuousOn_iwasawaLog.comp_continuous hcont_add (add_padicInt_ne_zero hx_not)).sub
      continuous_const
  obtain ⟨ξ₁, -, hξ₁_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hcont_log.norm.continuousOn
  set L : ℝ := ‖iwasawaLog (x + algebraMap ℚ_[p] ℂ_[p] (ξ₁ : ℚ_[p])) - 1‖
  have hL0 : 0 ≤ L := norm_nonneg _
  have hL_le : ∀ ξ : ℤ_[p], ‖iwasawaLog (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) - 1‖ ≤ L :=
    fun ξ ↦ hξ₁_max (Set.mem_univ ξ)
  set M : ℝ := max 1 ‖x‖
  have hM0 : 0 ≤ M := le_max_of_le_left zero_le_one
  have hM1 : 1 ≤ M := le_max_left _ _
  set K : ℝ := max M (M ^ 2)
  have hK : 0 < K := lt_of_lt_of_le (lt_of_lt_of_le one_pos hM1) (le_max_left _ _)
  set S : ℝ := max 1 (max ‖α‖ (max ‖β‖ (max (‖x‖ * ‖α‖) (K * ‖α‖ / (δ * Padic.expRadius p)))))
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
          ⟨fun ξ : ℤ_[p] ↦ qBracket (qPow q α) (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
              (iwasawaLog (qBracket (qPow q α) (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1),
            continuous_qBracket_add_mul_iwasawaLog_sub_one
              ((norm_qPow_sub_one_eq h.1 h.2.1).trans_lt h.2.1)
              (by rw [norm_qPow_sub_one_eq h.1 h.2.1]; exact h.2.2) hx_not⟩
      else 0) (𝓝 1) (𝓝 (fermionicLogGamma hp2 x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C : ℝ := max L (M / δ) * (K * (‖α‖ / Padic.expRadius p))
    have hC0 : 0 ≤ C := mul_nonneg (le_max_of_le_left hL0)
      (mul_nonneg hK.le (div_nonneg (norm_nonneg α) Padic.expRadius_pos.le))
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
            ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
              (le_max_right _ _)) (norm_nonneg _)
        _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
        _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
    have hsmall : K * (‖α‖ * ‖q - 1‖ / Padic.expRadius p) < δ * Padic.expRadius p := by
      have hK_le : K * ‖α‖ / (δ * Padic.expRadius p) ≤ S :=
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)
      have h1 : (K * ‖α‖ / (δ * Padic.expRadius p)) * ‖q - 1‖ < Padic.expRadius p := by
        calc (K * ‖α‖ / (δ * Padic.expRadius p)) * ‖q - 1‖
          _ ≤ S * ‖q - 1‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
          _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
          _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
      have hrp : 0 < Padic.expRadius p := Padic.expRadius_pos
      have hmul := mul_lt_mul_of_pos_left h1 hδ
      rw [show δ * (K * ‖α‖ / (δ * Padic.expRadius p) * ‖q - 1‖) =
          K * (‖α‖ * ‖q - 1‖ / Padic.expRadius p) by field_simp [hδ.ne', hrp.ne']] at hmul
      exact hmul
    have hcond : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
        ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p := ⟨hq1, hα, hx⟩
    rw [dite_eq_left hcond, fermionicLogGamma, dite_eq_left hx_not, ← map_sub]
    refine (PadicInt.norm_fermionicIntegral_le hp2 (K := ℂ_[p]) _).trans ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg hC0 (norm_nonneg _))]
    intro ξ
    set z : ℂ_[p] := x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])
    set uα : ℂ_[p] := qPow q α
    set w : ℂ_[p] := qBracket uα z
    set d : ℂ_[p] := w - z
    have huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq1 hα).trans_lt hα
    have hξ_le : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact ξ.norm_le_one
    have hz_le : ‖z‖ ≤ M := (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (le_max_right _ _) (hξ_le.trans (le_max_left _ _)))
    have hzuα : ‖z‖ * ‖uα - 1‖ < Padic.expRadius p := by
      rw [norm_qPow_sub_one_eq hq1 hα]
      exact (mul_le_mul_of_nonneg_right hz_le (by positivity)).trans_lt
        (by rw [max_mul_of_nonneg _ _ (by positivity), one_mul]; exact max_lt hα hx)
    have hfrac0 : 0 ≤ ‖α‖ * ‖q - 1‖ / Padic.expRadius p :=
      div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) Padic.expRadius_pos.le
    have hKα0 : 0 ≤ K * (‖α‖ / Padic.expRadius p) :=
      mul_nonneg hK.le (div_nonneg (norm_nonneg _) Padic.expRadius_pos.le)
    have hd_le : ‖d‖ ≤ K * (‖α‖ * ‖q - 1‖ / Padic.expRadius p) :=
      (norm_qBracket_sub_le huα hzuα).trans <| by
        rw [norm_qPow_sub_one_eq hq1 hα]
        exact mul_le_mul_of_nonneg_right
          (max_le_max hz_le (pow_le_pow_left₀ (norm_nonneg z) hz_le 2)) hfrac0
    have hz_ge : δ ≤ ‖z‖ := hδ_le ξ
    have hz_pos : 0 < ‖z‖ := hδ.trans_le hz_ge
    have hd_div_r : ‖d / z‖ < Padic.expRadius p := by
      rw [norm_div, div_lt_iff₀ hz_pos]
      exact (hd_le.trans_lt hsmall).trans_le
        ((mul_le_mul_of_nonneg_right hz_ge Padic.expRadius_pos.le).trans_eq (mul_comm _ _))
    have hd_lt_z : ‖d‖ < ‖z‖ := by
      have := hd_div_r.trans Padic.expRadius_lt_one
      rwa [norm_div, div_lt_one hz_pos] at this
    have hlog_sub : iwasawaLog w - iwasawaLog z = logOneAdd (d / z) := by
      have hw_eq : w = z + d := by simp only [d]; ring
      rw [hw_eq, iwasawaLog_add_eq_add_logOneAdd (add_padicInt_ne_zero hx_not ξ) hd_lt_z,
        add_sub_cancel_left]
    have hnorm_log_sub : ‖iwasawaLog w - iwasawaLog z‖ ≤ ‖d‖ / δ := by
      rw [hlog_sub, norm_logOneAdd_eq hd_div_r, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg d) hδ hz_ge
    have hdecomp : w * (iwasawaLog w - 1) - z * (iwasawaLog z - 1) =
        d * (iwasawaLog z - 1) + w * (iwasawaLog w - iwasawaLog z) := by simp only [d]; ring
    change ‖w * (iwasawaLog w - 1) - z * (iwasawaLog z - 1)‖ ≤ C * ‖q - 1‖
    rw [hdecomp]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖d‖ * ‖iwasawaLog z - 1‖
        _ ≤ (K * (‖α‖ * ‖q - 1‖ / Padic.expRadius p)) * L :=
            mul_le_mul hd_le (hL_le ξ) (norm_nonneg _) (mul_nonneg hK.le hfrac0)
        _ = L * (K * (‖α‖ / Padic.expRadius p)) * ‖q - 1‖ := by ring
        _ ≤ C * ‖q - 1‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hKα0) (norm_nonneg _)
    · rw [norm_mul, norm_qBracket_eq huα hzuα]
      calc ‖z‖ * ‖iwasawaLog w - iwasawaLog z‖
        _ ≤ M * (‖d‖ / δ) := mul_le_mul hz_le hnorm_log_sub (norm_nonneg _) hM0
        _ = (M / δ) * ‖d‖ := by ring
        _ ≤ (M / δ) * (K * (‖α‖ * ‖q - 1‖ / Padic.expRadius p)) :=
            mul_le_mul_of_nonneg_left hd_le (div_nonneg hM0 hδ.le)
        _ = (M / δ) * (K * (‖α‖ / Padic.expRadius p)) * ‖q - 1‖ := by ring
        _ ≤ C * ‖q - 1‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hKα0) (norm_nonneg _)
  have hprod := hcoeff.mul hint
  rw [one_mul] at hprod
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
          ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
            (le_max_right _ _)) (norm_nonneg _)
      _ < S * (Padic.expRadius p / S) := mul_lt_mul_of_pos_left hq_lt hS
      _ = Padic.expRadius p := mul_div_cancel₀ _ hS.ne'
  have hcond3 : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
      ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p := ⟨hq1, hα, hx⟩
  have hcond5 : ‖q - 1‖ < Padic.expRadius p ∧ ‖α‖ * ‖q - 1‖ < Padic.expRadius p ∧
      ‖β‖ * ‖q - 1‖ < Padic.expRadius p ∧ ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p ∧
      x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) :=
    ⟨hq1, hα, hβ, hx, hx_not⟩
  simp only [modQLogGamma, dite_eq_left hcond3, dite_eq_left hcond5,
    weightedFermionicQIntegral_eq_half_mul_fermionicIntegral]

end LogGammaDefs

/-! ### 3. Functional difference equation -/

section Theorem1

/-- **Theorem 1** (`main.tex:514-522`): functional difference equation for the modified
$q$-analogue of the $p$-adic $\log\Gamma$ function: for odd prime `p ≠ 2`,
`x ∈ ℂ_[p] \ ℤ_[p]`, and `q, α, β ∈ ℂ_[p]` in the $q$-power convergence disc,
$G_{p,q}^{(\alpha,\beta)}(x + 1) + G_{p,q}^{(\alpha,\beta)}(x) =
[2]_{q^\beta} [x]_{q^\alpha} (\log_p [x]_{q^\alpha} - 1)$. -/
theorem modQLogGamma_add_one_add (hp2 : p ≠ 2) {q α β x : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p)
    (hx_not : x ∉ Set.range (fun ξ : ℤ_[p] ↦ algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :
    modQLogGamma hp2 q α β (x + 1) + modQLogGamma hp2 q α β x =
      qBracket (qPow q β) (2 : ℂ_[p]) * qBracket (qPow q α) x *
        (iwasawaLog (qBracket (qPow q α) x) - 1) := by
  have hx1_not := add_one_not_mem_range_padicInt hx_not
  have hx1 : ‖x + 1‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p := by
    have hle : ‖x + 1‖ ≤ max ‖x‖ 1 := by
      simpa only [norm_one] using IsUltrametricDist.norm_add_le_max x (1 : ℂ_[p])
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_lt
      (by rw [max_mul_of_nonneg _ _ (by positivity), one_mul]; exact max_lt hx hα)
  have huα : ‖qPow q α - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
  have hxuα : ‖x‖ * ‖qPow q α - 1‖ < Padic.expRadius p := by
    rw [norm_qPow_sub_one_eq hq hα]; exact hx
  let f : C(ℤ_[p], ℂ_[p]) :=
    ⟨fun ξ : ℤ_[p] ↦ qBracket (qPow q α) (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
        (iwasawaLog (qBracket (qPow q α) (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1),
      continuous_qBracket_add_mul_iwasawaLog_sub_one huα hxuα hx_not⟩
  have hshift := weightedFermionicQIntegral_shift_add hp2 hq hβ f
  rw [modQLogGamma_eq_integral hp2 hq hα hβ hx1 hx1_not,
    modQLogGamma_eq_integral hp2 hq hα hβ hx hx_not]
  have hcomp :
      (⟨fun ξ : ℤ_[p] ↦ qBracket (qPow q α) (x + 1 + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
          (iwasawaLog (qBracket (qPow q α) (x + 1 + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1),
        continuous_qBracket_add_mul_iwasawaLog_sub_one huα
          (by rw [norm_qPow_sub_one_eq hq hα]; exact hx1) hx1_not⟩ : C(ℤ_[p], ℂ_[p])) =
      f.comp ⟨fun ξ : ℤ_[p] ↦ ξ + 1, by fun_prop⟩ := by
    ext ξ
    simp only [f, ContinuousMap.coe_mk, ContinuousMap.comp_apply, PadicInt.coe_add,
      PadicInt.coe_one, map_add, map_one]
    have hadd : x + 1 + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]) =
        x + (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]) + 1) := by ring
    rw [hadd]
  rw [hcomp]
  have hf0 : f 0 = qBracket (qPow q α) x * (iwasawaLog (qBracket (qPow q α) x) - 1) := by
    simp only [f, ContinuousMap.coe_mk, PadicInt.coe_zero, map_zero, add_zero]
  rw [hshift, hf0, mul_assoc]

end Theorem1

/-! ### 4. Asymptotic series expansions on $1 < \lVert x \rVert$ -/

section AsymptoticExpansions

private lemma norm_inv_natCast_succ_le (k : ℕ) :
    ‖(((k + 1 : ℕ) : ℂ_[p])⁻¹)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
  have hk0 : ((k + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [norm_inv, TauCeti.norm_natCast_eq_norm_padic (p := p),
    Padic.norm_eq_zpow_neg_valuation hk0, Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.succ_pos k) (pow_multiplicity_dvd p (k + 1))

private lemma tendsto_quad_mul_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) atTop (𝓝 0) := by
  have h2 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have h0 : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hcomb : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
    have h := (((h2.add (h1.mul_left 3)).add (h0.mul_left 2)).mul_right r)
    exact h.congr fun n ↦ by push_cast; rw [pow_succ]; ring
  exact hcomb.tendsto_atTop_zero

/-- **Eq. (1.17)** (`main.tex:539-546`): asymptotic series expansion of
$[x + \xi]_{q^\alpha} (\log_p [x + \xi]_{q^\alpha} - 1)$ for `1 < ‖x‖`, `‖q - 1‖ < r_p`,
`‖α‖ * ‖q - 1‖ < r_p`, `‖x‖ * (‖α‖ * ‖q - 1‖) < r_p`, and `ξ : ℤ_[p]`:
$[x + \xi]_{q^\alpha} (\log_p [x + \xi]_{q^\alpha} - 1) =
([x]_{q^\alpha} + q^{\alpha x} [\xi]_{q^\alpha}) \log_p [x]_{q^\alpha} +
\sum_{n=0}^{\infty} \frac{(-q^{\alpha x})^{n+2}}{(n+1)(n+2)}
\frac{[\xi]_{q^\alpha}^{n+2}}{[x]_{q^\alpha}^{n+1}} - [x]_{q^\alpha}$. -/
theorem qBracket_add_mul_log_sub_one_eq_tsum {q α x : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p) (hx1 : 1 < ‖x‖) (ξ : ℤ_[p]) :
    let uα := qPow q α
    let ξc := algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])
    qBracket uα (x + ξc) * (iwasawaLog (qBracket uα (x + ξc)) - 1) =
      (qBracket uα x + qPow q (α * x) * qBracket uα ξc) * iwasawaLog (qBracket uα x) +
        (∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) *
          (qBracket uα ξc ^ (n + 2) / qBracket uα x ^ (n + 1))) -
        qBracket uα x := by
  intro uα ξc
  have huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
  have hxuα : ‖x‖ * ‖uα - 1‖ < Padic.expRadius p := by rw [norm_qPow_sub_one_eq hq hα]; exact hx
  have hξ_le : ‖ξc‖ ≤ 1 := by rw [norm_algebraMap']; exact ξ.norm_le_one
  have hξα : ‖ξc‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p :=
    (mul_le_of_le_one_left (by positivity) hξ_le).trans_lt hα
  have hξuα : ‖ξc‖ * ‖uα - 1‖ < Padic.expRadius p := by rw [norm_qPow_sub_one_eq hq hα]; exact hξα
  have hadd : qBracket uα (x + ξc) = qBracket uα x + qPow q (α * x) * qBracket uα ξc :=
    qBracket_weight_add hq hα hx hξα
  set A : ℂ_[p] := qBracket uα x
  set B : ℂ_[p] := qPow q (α * x) * qBracket uα ξc
  have hA_norm : ‖A‖ = ‖x‖ := norm_qBracket_eq huα hxuα
  have hA0 : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA_norm]; linarith)
  have hqαx_norm : ‖qPow q (α * x)‖ = 1 :=
    norm_qPow_eq_one hq (by rw [norm_mul, mul_comm ‖α‖ ‖x‖, mul_assoc]; exact hx)
  have hB_norm : ‖B‖ = ‖ξc‖ := by rw [norm_mul, hqαx_norm, one_mul, norm_qBracket_eq huα hξuα]
  have hBA : ‖B‖ < ‖A‖ := by rw [hB_norm, hA_norm]; exact hξ_le.trans_lt hx1
  have hdiv_lt : ‖B / A‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hA0)).mpr hBA
  have hlog : iwasawaLog (A + B) = iwasawaLog A + logOneAdd (B / A) :=
    iwasawaLog_add_eq_add_logOneAdd hA0 hBA
  have h17 := one_add_mul_logOneAdd_eq_tsum hdiv_lt
  have hAB : A + B = A * (1 + B / A) := by field_simp [hA0]
  have hmul17 : (A + B) * logOneAdd (B / A) =
      B + ∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) *
        (qBracket uα ξc ^ (n + 2) / A ^ (n + 1)) := by
    rw [hAB, mul_assoc, h17, mul_add, mul_div_cancel₀ _ hA0, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    have hneg_pow : (-qPow q (α * x)) ^ (n + 2) = (-1 : ℂ_[p]) ^ n * qPow q (α * x) ^ (n + 2) := by
      rw [neg_eq_neg_one_mul, mul_pow, pow_add (-1 : ℂ_[p]) n 2, neg_one_sq, mul_one]
    rw [hneg_pow, div_pow, show B ^ (n + 2) = qPow q (α * x) ^ (n + 2) * qBracket uα ξc ^ (n + 2)
        by simp only [B, mul_pow], pow_succ' A (n + 1)]
    field_simp [hA0]
  rw [hadd, hlog]
  linear_combination hmul17

/-- **Theorem 2** / **Eq. (1.18)** (repaired, `main.tex:554-576`): Stirling-type series
expansion of $G_{p,q}^{(\alpha,\beta)}(x)$ in terms of modified $q$-Genocchi numbers: for odd
prime `p ≠ 2`, `1 < ‖x‖`, and `q, α, β ∈ ℂ_[p]` in the $q$-power convergence disc,
$G_{p,q}^{(\alpha,\beta)}(x) =
\left(\frac{[2]_{q^\beta}}{2} [x]_{q^\alpha} +
q^{\alpha x} \frac{g_{2,q}^{(\alpha,\beta)}}{2}\right)
\log_p [x]_{q^\alpha} +
\sum_{n=0}^{\infty} \frac{(-q^{\alpha x})^{n+2}}{(n+1)(n+2)(n+3)}
\frac{g_{n+3,q}^{(\alpha,\beta)}}{[x]_{q^\alpha}^{n+1}} -
[x]_{q^\alpha} \frac{[2]_{q^\beta}}{2}$. -/
theorem modQLogGamma_eq_tsum_modQGenocchi (hp2 : p ≠ 2) {q α β x : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hβ : ‖β‖ * ‖q - 1‖ < Padic.expRadius p) (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p)
    (hx1 : 1 < ‖x‖) :
    modQLogGamma hp2 q α β x =
      (qBracket (qPow q β) (2 : ℂ_[p]) / 2 * qBracket (qPow q α) x +
          qPow q (α * x) * (modQGenocchi hp2 q α β 2 / 2)) *
          iwasawaLog (qBracket (qPow q α) x) +
        (∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) /
          (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[p]) *
          (modQGenocchi hp2 q α β (n + 3) / qBracket (qPow q α) x ^ (n + 1))) -
        qBracket (qPow q α) x * (qBracket (qPow q β) (2 : ℂ_[p]) / 2) := by
  have hx_not := not_mem_range_padicInt_of_one_lt_norm hx1
  set uβ : ℂ_[p] := qPow q β
  have huβ_r : ‖uβ - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hβ).trans_lt hβ
  have huβ : ‖uβ - 1‖ < 1 := huβ_r.trans Padic.expRadius_lt_one
  set uα : ℂ_[p] := qPow q α
  have huα : ‖uα - 1‖ < Padic.expRadius p := (norm_qPow_sub_one_eq hq hα).trans_lt hα
  have hxuα : ‖x‖ * ‖uα - 1‖ < Padic.expRadius p := by rw [norm_qPow_sub_one_eq hq hα]; exact hx
  have hA_norm : ‖qBracket uα x‖ = ‖x‖ := norm_qBracket_eq huα hxuα
  have hqαx_norm : ‖qPow q (α * x)‖ = 1 :=
    norm_qPow_eq_one hq (by rw [norm_mul, mul_comm ‖α‖ ‖x‖, mul_assoc]; exact hx)
  have hcont_ξ : Continuous (fun ξ : ℤ_[p] ↦ qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) :=
    continuous_qBracket_padicInt huα
  let F : ℕ → C(ℤ_[p], ℂ_[p]) := fun n ↦
    ((-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) /
        qBracket uα x ^ (n + 1)) •
      ⟨fun ξ : ℤ_[p] ↦ qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ (n + 2),
        hcont_ξ.pow (n + 2)⟩
  have hF_norm : ∀ n : ℕ, ‖F n‖ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * (‖x‖⁻¹) ^ (n + 1) := by
    intro n
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro ξ
    have hξ_le : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact ξ.norm_le_one
    have hξuα : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ * ‖uα - 1‖ < Padic.expRadius p :=
      (mul_le_of_le_one_left (norm_nonneg _) hξ_le).trans_lt huα
    change ‖(-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) /
        qBracket uα x ^ (n + 1) * qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ (n + 2)‖ ≤ _
    rw [norm_mul, norm_div, norm_div, norm_pow, norm_neg, hqαx_norm, one_pow, norm_pow, hA_norm,
      norm_pow, norm_qBracket_eq huα hξuα, Nat.cast_mul, norm_mul, one_div, mul_inv, div_eq_mul_inv,
      ← inv_pow, ← norm_inv, ← norm_inv]
    have hξ_pow : ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ^ (n + 2) ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hξ_le
    calc ‖(((n + 1 : ℕ) : ℂ_[p])⁻¹)‖ * ‖(((n + 2 : ℕ) : ℂ_[p])⁻¹)‖ * (‖x‖⁻¹) ^ (n + 1) *
          ‖algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])‖ ^ (n + 2)
      _ ≤ ‖(((n + 1 : ℕ) : ℂ_[p])⁻¹)‖ * ‖(((n + 2 : ℕ) : ℂ_[p])⁻¹)‖ * (‖x‖⁻¹) ^ (n + 1) * 1 :=
          mul_le_mul_of_nonneg_left hξ_pow (by positivity)
      _ = (‖(((n + 1 : ℕ) : ℂ_[p])⁻¹)‖ * ‖(((n + 2 : ℕ) : ℂ_[p])⁻¹)‖) * (‖x‖⁻¹) ^ (n + 1) := by
          rw [mul_one]
      _ ≤ (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) * (‖x‖⁻¹) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (norm_inv_natCast_succ_le n) (norm_inv_natCast_succ_le (n + 1))
              (norm_nonneg _) (by positivity)) (by positivity)
  have hF_zero : Tendsto (fun n ↦ ‖F n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hF_norm
      (tendsto_quad_mul_pow_zero (inv_nonneg.mpr (norm_nonneg x)) (inv_lt_one_of_one_lt₀ hx1))
  obtain ⟨_, _, hc_sum, _⟩ := PadicInt.fermionicIntegral_tsum_of_tendsto_norm_zero hp2
    (K := ℂ_[p]) hF_zero
  let g_const : C(ℤ_[p], ℂ_[p]) :=
    ContinuousMap.const ℤ_[p] (qBracket uα x * iwasawaLog (qBracket uα x) - qBracket uα x)
  let g_lin : C(ℤ_[p], ℂ_[p]) :=
    (qPow q (α * x) * iwasawaLog (qBracket uα x)) •
      ⟨fun ξ : ℤ_[p] ↦ qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ 1,
        hcont_ξ.pow 1⟩
  let g_sum : C(ℤ_[p], ℂ_[p]) := ⟨fun ξ : ℤ_[p] ↦ ∑' n : ℕ, F n ξ, hc_sum⟩
  have hfn_eq :
      (⟨fun ξ : ℤ_[p] ↦ qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
          (iwasawaLog (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1),
        continuous_qBracket_add_mul_iwasawaLog_sub_one huα hxuα hx_not⟩ : C(ℤ_[p], ℂ_[p])) =
      g_const + g_lin + g_sum := by
    ext ξ
    change qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) *
        (iwasawaLog (qBracket uα (x + algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p]))) - 1) =
      (qBracket uα x * iwasawaLog (qBracket uα x) - qBracket uα x) +
        (qPow q (α * x) * iwasawaLog (qBracket uα x)) *
          qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ 1 +
        ∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) /
          qBracket uα x ^ (n + 1) *
          qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ (n + 2)
    rw [qBracket_add_mul_log_sub_one_eq_tsum hq hα hx hx1 ξ, pow_one]
    have htsum : (∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) *
          (qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ (n + 2) / qBracket uα x ^ (n + 1))) =
        ∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) /
          qBracket uα x ^ (n + 1) *
          qBracket uα (algebraMap ℚ_[p] ℂ_[p] (ξ : ℚ_[p])) ^ (n + 2) :=
      tsum_congr fun n ↦ by ring
    rw [htsum]; ring
  rw [modQLogGamma_eq_integral hp2 hq hα hβ hx hx_not, hfn_eq,
    weightedFermionicQIntegral_add hp2 huβ, weightedFermionicQIntegral_add hp2 huβ]
  have hc_int : weightedFermionicQIntegral hp2 uβ huβ g_const =
      (qBracket uβ (2 : ℂ_[p]) / 2) *
        (qBracket uα x * iwasawaLog (qBracket uα x) - qBracket uα x) := by
    rw [weightedFermionicQIntegral_const, qBracket_two huβ_r]
  have hl_int : weightedFermionicQIntegral hp2 uβ huβ g_lin =
      (qPow q (α * x) * iwasawaLog (qBracket uα x)) * (modQGenocchi hp2 q α β 2 / 2) := by
    dsimp only [g_lin]
    rw [weightedFermionicQIntegral_smul hp2 huβ, ← modQGenocchi_witt hp2 hq hα hβ 1]
    norm_num
  have hs_int : weightedFermionicQIntegral hp2 uβ huβ g_sum =
      ∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) /
        (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[p]) *
        (modQGenocchi hp2 q α β (n + 3) / qBracket uα x ^ (n + 1)) := by
    rw [weightedFermionicQIntegral_tsum_apply hp2 huβ hF_zero hc_sum]
    refine tsum_congr fun n ↦ ?_
    dsimp only [F]
    rw [weightedFermionicQIntegral_smul hp2 huβ, ← modQGenocchi_witt hp2 hq hα hβ (n + 2)]
    simp only [Nat.cast_mul]; ring
  rw [hc_int, hl_int, hs_int]; ring

/-- **Corollary 1** (repaired, `main.tex:578-586`): classical Genocchi-number Stirling-type
expansion of $G_{p,1}(x)$ for odd prime `p ≠ 2` and `1 < ‖x‖`:
$G_{p,1}(x) = \left(x + \frac{G_2}{2}\right) \log_p x +
\sum_{n=0}^{\infty} \frac{(-1)^{n+2}}{(n+1)(n+2)(n+3)} \frac{G_{n+3}}{x^{n+1}} - x$. -/
theorem modQLogGamma_one_eq_tsum_genocchi (hp2 : p ≠ 2) {x : ℂ_[p]} (hx1 : 1 < ‖x‖) :
    fermionicLogGamma hp2 x =
      (x + algebraMap ℚ ℂ_[p] (genocchiNumber 2) / 2) * iwasawaLog x +
        (∑' n : ℕ, (-1 : ℂ_[p]) ^ (n + 2) /
          (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[p]) *
          (algebraMap ℚ ℂ_[p] (genocchiNumber (n + 3)) / x ^ (n + 1))) - x := by
  have h := modQLogGamma_eq_tsum_modQGenocchi hp2 (q := (1 : ℂ_[p])) (α := 1) (β := 1)
    (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos])
    (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos]) hx1
  have h2 : (2 : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
  simp only [modQLogGamma_one, qPow_one_left, qBracket_one_left, div_self h2, one_mul, mul_one,
    modQGenocchi_one_eq_genocchiNumber] at h
  exact h

/-- **Corollary 1** (limit form, `main.tex:578-586`): limit $q \to 1$ of
$G_{p,q}^{(\alpha,\beta)}(x)$ to the classical Genocchi-number expansion of $G_{p,1}(x)$ for odd
prime `p ≠ 2`, any weights `α, β ∈ ℂ_[p]`, and `1 < ‖x‖`. -/
theorem tendsto_modQLogGamma_one_eq_tsum_genocchi (hp2 : p ≠ 2) (α β : ℂ_[p]) {x : ℂ_[p]}
    (hx1 : 1 < ‖x‖) :
    Tendsto (fun q : ℂ_[p] ↦ modQLogGamma hp2 q α β x) (𝓝 1)
      (𝓝 ((x + algebraMap ℚ ℂ_[p] (genocchiNumber 2) / 2) * iwasawaLog x +
        (∑' n : ℕ, (-1 : ℂ_[p]) ^ (n + 2) /
          (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[p]) *
          (algebraMap ℚ ℂ_[p] (genocchiNumber (n + 3)) / x ^ (n + 1))) - x)) := by
  rw [← modQLogGamma_one_eq_tsum_genocchi hp2 hx1]
  exact tendsto_modQLogGamma_one hp2 α β (not_mem_range_padicInt_of_one_lt_norm hx1)

/-- **Theorem 3** / **Eq. (1.19)** (repaired, `main.tex:588-600`): Stirling-type series
expansion of $G_{p,q}^{(\alpha,1)}(x)$ in terms of modified $q$-Euler numbers: for odd prime
`p ≠ 2`, `1 < ‖x‖`, and `q, α ∈ ℂ_[p]` in the $q$-power convergence disc,
$G_{p,q}^{(\alpha,1)}(x) =
\left(\frac{[2]_q}{2} [x]_{q^\alpha} + q^{\alpha x} \widetilde{\xi}_{1,q}^{(\alpha)}\right)
\log_p [x]_{q^\alpha} +
\sum_{n=0}^{\infty} \frac{(-q^{\alpha x})^{n+2}}{(n+1)(n+2)}
\frac{\widetilde{\xi}_{n+2,q}^{(\alpha)}}{[x]_{q^\alpha}^{n+1}} -
\frac{[2]_q}{2} [x]_{q^\alpha}$. -/
theorem modQLogGamma_one_beta_eq_tsum_modQEuler (hp2 : p ≠ 2) {q α x : ℂ_[p]}
    (hq : ‖q - 1‖ < Padic.expRadius p) (hα : ‖α‖ * ‖q - 1‖ < Padic.expRadius p)
    (hx : ‖x‖ * (‖α‖ * ‖q - 1‖) < Padic.expRadius p) (hx1 : 1 < ‖x‖) :
    modQLogGamma hp2 q α (1 : ℂ_[p]) x =
      (qBracket q (2 : ℂ_[p]) / 2 * qBracket (qPow q α) x +
          qPow q (α * x) * modQEuler hp2 q α 1) *
          iwasawaLog (qBracket (qPow q α) x) +
        (∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) *
          (modQEuler hp2 q α (n + 2) / qBracket (qPow q α) x ^ (n + 1))) -
        qBracket q (2 : ℂ_[p]) / 2 * qBracket (qPow q α) x := by
  have h1 : ‖(1 : ℂ_[p])‖ * ‖q - 1‖ < Padic.expRadius p := by simpa only [norm_one, one_mul]
  have h := modQLogGamma_eq_tsum_modQGenocchi hp2 hq hα h1 hx hx1
  rw [qPow_one_right hq] at h
  have he1 : modQEuler hp2 q α 1 = modQGenocchi hp2 q α 1 2 / 2 := by
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using modQEuler_eq_modQGenocchi_div hp2 hq hα 1
  have htsum :
      (∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) /
          (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℂ_[p]) *
          (modQGenocchi hp2 q α 1 (n + 3) / qBracket (qPow q α) x ^ (n + 1))) =
      ∑' n : ℕ, (-qPow q (α * x)) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) *
        (modQEuler hp2 q α (n + 2) / qBracket (qPow q α) x ^ (n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    rw [modQEuler_eq_modQGenocchi_div hp2 hq hα (n + 2), Nat.cast_mul]; ring
  rw [h, he1, htsum]; ring

/-- **Corollary 2** (repaired, `main.tex:602-611`): classical Euler-number Stirling-type
expansion of $G_{p,1}(x)$ for odd prime `p ≠ 2` and `1 < ‖x‖`:
$G_{p,1}(x) = (x + E_1(0)) \log_p x +
\sum_{n=0}^{\infty} \frac{(-1)^{n+2}}{(n+1)(n+2)} \frac{E_{n+2}(0)}{x^{n+1}} - x$. -/
theorem modQLogGamma_one_eq_tsum_eulerZero (hp2 : p ≠ 2) {x : ℂ_[p]} (hx1 : 1 < ‖x‖) :
    fermionicLogGamma hp2 x =
      (x + algebraMap ℚ ℂ_[p] ((Polynomial.euler 1).eval 0)) * iwasawaLog x +
        (∑' n : ℕ, (-1 : ℂ_[p]) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) *
          (algebraMap ℚ ℂ_[p] ((Polynomial.euler (n + 2)).eval 0) / x ^ (n + 1))) - x := by
  have h := modQLogGamma_one_beta_eq_tsum_modQEuler hp2 (q := (1 : ℂ_[p])) (α := 1)
    (by simp [Padic.expRadius_pos]) (by simp [Padic.expRadius_pos])
    (by simp [Padic.expRadius_pos]) hx1
  have h2 : (2 : ℂ_[p]) ≠ 0 := norm_ne_zero_iff.mp
    (by rw [PadicInt.norm_two_eq_one_of_ne_two (p := p) hp2]; exact one_ne_zero)
  simp only [modQLogGamma_one, qPow_one_left, qBracket_one_left, div_self h2, one_mul,
    modQEuler_one_eq_eulerZero] at h
  exact h

/-- **Corollary 2** (limit form, `main.tex:602-611`): limit $q \to 1$ of
$G_{p,q}^{(\alpha,\beta)}(x)$ to the classical Euler-number expansion of $G_{p,1}(x)$ for odd
prime `p ≠ 2`, any weights `α, β ∈ ℂ_[p]`, and `1 < ‖x‖`. -/
theorem tendsto_modQLogGamma_one_eq_tsum_eulerZero (hp2 : p ≠ 2) (α β : ℂ_[p]) {x : ℂ_[p]}
    (hx1 : 1 < ‖x‖) :
    Tendsto (fun q : ℂ_[p] ↦ modQLogGamma hp2 q α β x) (𝓝 1)
      (𝓝 ((x + algebraMap ℚ ℂ_[p] ((Polynomial.euler 1).eval 0)) * iwasawaLog x +
        (∑' n : ℕ, (-1 : ℂ_[p]) ^ (n + 2) / (((n + 1) * (n + 2) : ℕ) : ℂ_[p]) *
          (algebraMap ℚ ℂ_[p] ((Polynomial.euler (n + 2)).eval 0) / x ^ (n + 1))) - x)) := by
  rw [← modQLogGamma_one_eq_tsum_eulerZero hp2 hx1]
  exact tendsto_modQLogGamma_one hp2 α β (not_mem_range_padicInt_of_one_lt_norm hx1)

end AsymptoticExpansions

end Papers.arxiv_1201_1309
