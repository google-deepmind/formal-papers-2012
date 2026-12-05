module

/- Source paper attribution (adapted work):
Mehmet Acikgoz and Serkan Araci, "A new approach to modified q-Bernstein polynomials
for functions of two variables with their generating and interpolation functions",
arXiv:1205.4192 (2012-05-18), https://arxiv.org/abs/1205.4192v1 (also published in
Turkish Journal of Analysis and Number Theory, 2013, Vol. 1, No. 1, 36-42,
DOI: 10.12691/tjant-1-1-8). Original paper copyright (c) 2012 the authors, licensed
under Creative Commons Attribution 3.0 Unported (CC BY 3.0):
https://creativecommons.org/licenses/by/3.0/ (legalcode:
https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see CC BY 3.0 Sections 5-6). Modifications: AI-generated Lean 4 formalization adapted
from the source preprint; no endorsement by the authors or licensor is implied. -/

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_1205_4192.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.MellinTransform

/-!
# Interpolation Functions of Modified $q$-Bernstein Polynomials of Two Variables

This module formalizes Section 3 of Acikgoz and Araci (`arXiv:1205.4192v1`), constructing the
complex $q$-interpolation function $S_q(s, k, j; x, y)$ and its classical counterpart
$S(s, k, j; x, y)$ via the Mellin transform of the two-variable modified $q$-Bernstein generating
function, and establishing their interpolation identities, classical limits, boundary asymptotics,
holomorphicity, and iterated $s$-derivatives:

1. **Modified $q$-interpolation and classical interpolation functions**:
   `modQInterpFun` and `classicalInterpFun`, definitional unfoldings, boundary evaluations at
   $s = 0$ and $x = 0$ or $y = 0$, and specialization `modQInterpFun_one_left` at $q = 1$.
2. **Mellin transform derivation and convergence threshold**:
   positivity of $[1 - x]_q + [1 - y]_q$ on $[0, 1]^2 \setminus \{(1, 1)\}$ for $0 < q < 1$,
   genuine `HasMellin` evaluation `hasMellin_modQGenFunC`, integral representation
   `modQInterpFun_eq_mellin_integral` (and classical `classicalInterpFun_eq_mellin_integral`) for
   $\mathrm{Re}(s) > 0$, and non-integrability witnesses
   `not_integrableOn_mellin_modQGenFunC_zero_zero_of_re_nonpos` and
   `not_integrableOn_mellin_modQGenFunC_witness` demonstrating necessity of $\mathrm{Re}(s) > 0$.
3. **Interpolation values at nonpositive integers**:
   finite binomial sums `modQInterpFun_neg_natCast` and `classicalInterpFun_neg_natCast` (together
   with $(k, j) = (0, 0)$ specializations) connecting $S_q(-N, k, j; x, y)$ and
   $S(-N, k, j; x, y)$ back to `modQBernstein2D` and `classicalBernstein2D`.
4. **Classical limit $q \to 1$ and pole behavior as $(x, y) \to (1, 1)$**:
   neighborhood and punctured limits `tendsto_modQInterpFun_nhds_one` and
   `tendsto_modQInterpFun_one` as $q \to 1$, norm divergence `tendsto_norm_classicalInterpFun_atTop`
   (and $q$-analogue `tendsto_norm_modQInterpFun_atTop`) as $(x, y) \to (1, 1)$ from
   $(-\infty, 1)^2$ for $\mathrm{Re}(s) > 0$, and contrasting vanishing
   `tendsto_classicalInterpFun_zero_of_re_neg` for $\mathrm{Re}(s) < 0$.
5. **Holomorphicity and iterated $s$-derivatives**:
   entire differentiability `differentiable_classicalInterpFun` and `differentiable_modQInterpFun`
   (with sharpness witness `not_differentiableAt_classicalInterpFun_one_one` at $(1, 1)$), and
   closed-form $m$-th $s$-derivatives `iteratedDeriv_classicalInterpFun` and
   `iteratedDeriv_modQInterpFun` in both complex-logarithm and real-logarithm forms.

## Main declarations

- `modQInterpFun`, `modQInterpFun_def`, `modQInterpFun_eq_div_mul_cpow`, `modQInterpFun_zero_left`,
  `modQInterpFun_zero_x`, `modQInterpFun_zero_y`
- `classicalInterpFun`, `classicalInterpFun_def`, `classicalInterpFun_zero_left`,
  `classicalInterpFun_zero_x`, `classicalInterpFun_zero_y`, `modQInterpFun_one_left`
- `qBracket_one_sub_add_pos_of_lt_one`, `qBracket_one_sub_add_pos`,
  `qBracket_one_sub_add_pos_of_ne_one`
- `hasMellin_modQGenFunC`, `hasMellin_modQGenFunC_of_mem_unitInterval`,
  `integrableOn_mellin_modQGenFunC`, `modQInterpFun_eq_mellin_integral`,
  `modQInterpFun_eq_mellin_integral_of_mem_unitInterval`, `classicalInterpFun_eq_mellin_integral`,
  `not_integrableOn_mellin_modQGenFunC_zero_zero_of_re_nonpos`,
  `not_integrableOn_mellin_modQGenFunC_witness`
- `modQInterpFun_neg_natCast`, `modQInterpFun_neg_natCast_zero_zero`,
  `classicalInterpFun_neg_natCast`, `classicalInterpFun_neg_natCast_zero_zero`
- `tendsto_modQInterpFun_nhds_one`, `tendsto_modQInterpFun_one`,
  `tendsto_modQInterpFun_one_of_mem_unitInterval_or`,
  `tendsto_modQInterpFun_one_of_mem_unitInterval`, `tendsto_norm_classicalInterpFun_atTop`,
  `tendsto_norm_modQInterpFun_atTop`, `tendsto_classicalInterpFun_zero_of_re_neg`
- `differentiable_classicalInterpFun`, `differentiable_classicalInterpFun_of_mem_unitInterval`,
  `not_differentiableAt_classicalInterpFun_one_one`, `differentiable_modQInterpFun`,
  `differentiable_modQInterpFun_of_mem_unitInterval`
- `iteratedDeriv_classicalInterpFun`, `iteratedDeriv_classicalInterpFun_realLog`,
  `iteratedDeriv_classicalInterpFun_of_mem_unitInterval`,
  `iteratedDeriv_classicalInterpFun_realLog_of_mem_unitInterval`, `iteratedDeriv_modQInterpFun`,
  `iteratedDeriv_modQInterpFun_realLog`, `iteratedDeriv_modQInterpFun_of_mem_unitInterval`,
  `iteratedDeriv_modQInterpFun_realLog_of_mem_unitInterval`

## Source correspondence

- `main.tex` (`arXiv:1205.4192v1`), Section 3 (lines 852–902):
  - Lines 855–868, Eq. (100): Mellin integral representation of $S_q(s, k, j; x, y)$
  - Lines 872–883, Definition 2 / Eq. (50): closed-form definition of $S_q(s, k, j; x, y)$
  - Lines 885–890, Eq. (51): classical $q \to 1$ limit $S(s, k, j; x, y)$
  - Lines 891–892: divergence $S(s, k, j; x, y) \to \infty$ as $(x, y) \to (1, 1)$
  - Lines 894–901, Eq. (52): $m$-th $s$-derivative of $S(s, k, j; x, y)$

## Formalization Notes

In Eq. (100) (lines 855–868), convergence of the Mellin integral
$\int_0^\infty F_{k,j}(-t, q; x, y) t^{s - k - j - 1}\,dt$ near $t = 0$ requires the half-plane
condition $\mathrm{Re}(s) > 0$, as witnessed at $s = -1/2$, $k = j = 0$, $q = x = y = 1/2$ in
`not_integrableOn_mellin_modQGenFunC_witness`; the closed-form expression in Eq. (50) then provides
the analytic continuation in $s \in \mathbb{C}$. Likewise, in lines 891–892, substituting
$(x, y) \to (1, 1)$ into $S(s, k, j; x, y)$ yields norm divergence to $+\infty$ in the half-plane
$\mathrm{Re}(s) > 0$ (`tendsto_norm_classicalInterpFun_atTop`), whereas $S(s, k, j; x, y) \to 0$
for $\mathrm{Re}(s) < 0$ (`tendsto_classicalInterpFun_zero_of_re_neg`).
-/

@[expose] public section

namespace Papers.arxiv_1205_4192

open Filter MeasureTheory Set
open scoped Topology unitInterval

/-! ### 1. Modified $q$-interpolation and classical interpolation functions -/

section Definitions

/-- Two-variable modified $q$-Bernstein interpolation function
$S_q(s, k, j; x, y) = \frac{[x]_q^k [y]_q^j}{k! j!} (-1)^{k + j} ([1 - x]_q + [1 - y]_q)^{-s}$
for $s \in \mathbb{C}$, $k, j \in \mathbb{N}$, and $q, x, y \in \mathbb{R}$. -/
noncomputable def modQInterpFun (s : ℂ) (k j : ℕ) (q x y : ℝ) : ℂ :=
  ((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
    ((k.factorial : ℂ) * (j.factorial : ℂ))) *
    (-1 : ℂ) ^ (k + j) *
    ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)) ^ (-s)

/-- Definitional unfolding of `modQInterpFun`. -/
theorem modQInterpFun_def (s : ℂ) (k j : ℕ) (q x y : ℝ) :
    modQInterpFun s k j q x y =
      ((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
        ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        (-1 : ℂ) ^ (k + j) *
        ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)) ^ (-s) := rfl

/-- Regrouped quotient form
$S_q(s, k, j; x, y) = \frac{(-1)^{k + j} [x]_q^k [y]_q^j}{k! j!} ([1 - x]_q + [1 - y]_q)^{-s}$. -/
theorem modQInterpFun_eq_div_mul_cpow (s : ℂ) (k j : ℕ) (q x y : ℝ) :
    modQInterpFun s k j q x y =
      ((-1 : ℂ) ^ (k + j) * (Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
        ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)) ^ (-s) := by
  rw [modQInterpFun_def]
  ring

/-- Evaluation of `modQInterpFun` at $s = 0$. -/
theorem modQInterpFun_zero_left (k j : ℕ) (q x y : ℝ) :
    modQInterpFun 0 k j q x y =
      ((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
        ((k.factorial : ℂ) * (j.factorial : ℂ))) * (-1 : ℂ) ^ (k + j) := by
  simp [modQInterpFun_def]

/-- Vanishing of `modQInterpFun` at $x = 0$ when $1 \le k$. -/
theorem modQInterpFun_zero_x (s : ℂ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (q y : ℝ) :
    modQInterpFun s k j q 0 y = 0 := by
  rw [modQInterpFun_def, Real.qBracket_zero, Complex.ofReal_zero,
    zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
  simp

/-- Vanishing of `modQInterpFun` at $y = 0$ when $1 \le j$. -/
theorem modQInterpFun_zero_y (s : ℂ) (k : ℕ) {j : ℕ} (hj : 1 ≤ j) (q x : ℝ) :
    modQInterpFun s k j q x 0 = 0 := by
  rw [modQInterpFun_def, Real.qBracket_zero, Complex.ofReal_zero,
    zero_pow (Nat.one_le_iff_ne_zero.mp hj)]
  simp

/-- Classical two-variable Bernstein interpolation function
$S(s, k, j; x, y) = \frac{(-1)^{k + j}}{k! j!} x^k y^j (2 - (x + y))^{-s}$
for $s \in \mathbb{C}$, $k, j \in \mathbb{N}$, and $x, y \in \mathbb{R}$. -/
noncomputable def classicalInterpFun (s : ℂ) (k j : ℕ) (x y : ℝ) : ℂ :=
  ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
    (x : ℂ) ^ k * (y : ℂ) ^ j * ((2 : ℂ) - ((x : ℂ) + (y : ℂ))) ^ (-s)

/-- Definitional unfolding of `classicalInterpFun`. -/
theorem classicalInterpFun_def (s : ℂ) (k j : ℕ) (x y : ℝ) :
    classicalInterpFun s k j x y =
      ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        (x : ℂ) ^ k * (y : ℂ) ^ j * ((2 : ℂ) - ((x : ℂ) + (y : ℂ))) ^ (-s) := rfl

/-- Evaluation of `classicalInterpFun` at $s = 0$. -/
theorem classicalInterpFun_zero_left (k j : ℕ) (x y : ℝ) :
    classicalInterpFun 0 k j x y =
      ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        (x : ℂ) ^ k * (y : ℂ) ^ j := by
  simp [classicalInterpFun_def]

/-- Vanishing of `classicalInterpFun` at $x = 0$ when $1 \le k$. -/
theorem classicalInterpFun_zero_x (s : ℂ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (y : ℝ) :
    classicalInterpFun s k j 0 y = 0 := by
  rw [classicalInterpFun_def, Complex.ofReal_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
  simp

/-- Vanishing of `classicalInterpFun` at $y = 0$ when $1 \le j$. -/
theorem classicalInterpFun_zero_y (s : ℂ) (k : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    classicalInterpFun s k j x 0 = 0 := by
  rw [classicalInterpFun_def, Complex.ofReal_zero, zero_pow (Nat.one_le_iff_ne_zero.mp hj)]
  simp

/-- Specialization of `modQInterpFun` at $q = 1$ to `classicalInterpFun`. -/
@[simp, grind =]
theorem modQInterpFun_one_left (s : ℂ) (k j : ℕ) (x y : ℝ) :
    modQInterpFun s k j 1 x y = classicalInterpFun s k j x y := by
  rw [modQInterpFun_def, classicalInterpFun_def]
  simp only [Real.qBracket_one_left, Complex.ofReal_sub, Complex.ofReal_one]
  have hbase : ((1 : ℂ) - (x : ℂ)) + ((1 : ℂ) - (y : ℂ)) = (2 : ℂ) - ((x : ℂ) + (y : ℂ)) := by
    ring
  rw [hbase]
  ring

end Definitions

/-! ### 2. Positivity helpers and Mellin transform derivation -/

section MellinRepresentation

private lemma two_sub_add_pos_of_mem_unitInterval_or {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hxy : x ≠ 1 ∨ y ≠ 1) :
    0 < 2 - (x + y) := by
  rcases hxy with hx1 | hy1
  · have hlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hy2 := hy.2
    linarith
  · have hlt : y < 1 := lt_of_le_of_ne hy.2 hy1
    have hx2 := hx.2
    linarith

private lemma two_sub_add_pos_of_mem_unitInterval {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    0 < 2 - (x + y) := by
  have hlt_x : x < 1 := lt_of_le_of_ne hx.2 hx1
  have hlt_y : y < 1 := lt_of_le_of_ne hy.2 hy1
  linarith

/-- Strict positivity $[1 - x]_q + [1 - y]_q > 0$ for $0 < q < 1$, $x < 1$, and $y < 1$. -/
theorem qBracket_one_sub_add_pos_of_lt_one {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x < 1) (hy : y < 1) :
    0 < Real.qBracket q (1 - x) + Real.qBracket q (1 - y) :=
  add_pos (qBracket_one_sub_pos hq0 hq1 hx) (qBracket_one_sub_pos hq0 hq1 hy)

/-- Strict positivity $[1 - x]_q + [1 - y]_q > 0$ for $0 < q < 1$ and $(x, y) \in [0, 1]^2$
whenever $x \neq 1$ or $y \neq 1$. -/
theorem qBracket_one_sub_add_pos {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hxy : x ≠ 1 ∨ y ≠ 1) :
    0 < Real.qBracket q (1 - x) + Real.qBracket q (1 - y) := by
  rcases hxy with hx1 | hy1
  · exact add_pos_of_pos_of_nonneg
      (qBracket_one_sub_pos hq0 hq1 (lt_of_le_of_ne hx.2 hx1))
      (Real.qBracket_nonneg hq0 (sub_nonneg.mpr hy.2))
  · exact add_pos_of_nonneg_of_pos
      (Real.qBracket_nonneg hq0 (sub_nonneg.mpr hx.2))
      (qBracket_one_sub_pos hq0 hq1 (lt_of_le_of_ne hy.2 hy1))

/-- Strict positivity $[1 - x]_q + [1 - y]_q > 0$ for $0 < q < 1$, $x, y \in [0, 1]$, $x \neq 1$,
and $y \neq 1$. -/
theorem qBracket_one_sub_add_pos_of_ne_one {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    0 < Real.qBracket q (1 - x) + Real.qBracket q (1 - y) :=
  qBracket_one_sub_add_pos_of_lt_one hq0 hq1 (lt_of_le_of_ne hx.2 hx1) (lt_of_le_of_ne hy.2 hy1)

private lemma modQGenFunC_mul_cpow_eq_on_Ioi (k j : ℕ) (q x y : ℝ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (-(k : ℂ) - (j : ℂ)) =
      (((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
          ((k.factorial : ℂ) * (j.factorial : ℂ))) * (-1 : ℂ) ^ (k + j)) *
        (Real.exp (-((Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) * t)) : ℂ) := by
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
  rw [modQGenFunC_def]
  have htk : ((-t : ℂ) * (Real.qBracket q x : ℂ)) ^ k =
      (-1 : ℂ) ^ k * (Real.qBracket q x : ℂ) ^ k * (t : ℂ) ^ k := by ring
  have htj : ((-t : ℂ) * (Real.qBracket q y : ℂ)) ^ j =
      (-1 : ℂ) ^ j * (Real.qBracket q y : ℂ) ^ j * (t : ℂ) ^ j := by ring
  have hpow : (t : ℂ) ^ k * (t : ℂ) ^ j * (t : ℂ) ^ (-(k : ℂ) - (j : ℂ)) = 1 := by
    rw [← pow_add, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ ht_ne]
    push_cast
    have hexp : (k : ℂ) + (j : ℂ) + (-(k : ℂ) - (j : ℂ)) = 0 := by ring
    rw [hexp, Complex.cpow_zero]
  have hexp_arg :
      (-t : ℂ) * ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)) =
        ((-((Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) * t) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [htk, htj, hexp_arg, ← Complex.ofReal_exp, pow_add (-1 : ℂ) k j]
  calc
    (-1 : ℂ) ^ k * (Real.qBracket q x : ℂ) ^ k * (t : ℂ) ^ k *
        ((-1 : ℂ) ^ j * (Real.qBracket q y : ℂ) ^ j * (t : ℂ) ^ j) *
        (Real.exp (-((Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) * t)) : ℂ) /
        ((k.factorial : ℂ) * (j.factorial : ℂ)) * (t : ℂ) ^ (-(k : ℂ) - (j : ℂ))
      = (((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
          ((k.factorial : ℂ) * (j.factorial : ℂ))) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ j)) *
          (Real.exp (-((Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) * t)) : ℂ) *
          ((t : ℂ) ^ k * (t : ℂ) ^ j * (t : ℂ) ^ (-(k : ℂ) - (j : ℂ))) := by ring
    _ = (((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
          ((k.factorial : ℂ) * (j.factorial : ℂ))) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ j)) *
          (Real.exp (-((Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) * t)) : ℂ) := by
      rw [hpow, mul_one]

private lemma mellin_exp_neg_mul_eq {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) s = (c : ℂ) ^ (-s) * Complex.Gamma s := by
  have hm := mellin_comp_mul_left (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s hc
  have hg : mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) s = Complex.Gamma s := by
    rw [mellin, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp [mul_comm]
  simpa only [smul_eq_mul, hg] using hm

/-- Genuine Mellin transform evaluation: for $\mathrm{Re}(s) > 0$ and
$[1 - x]_q + [1 - y]_q > 0$, the Mellin transform of
$t \mapsto F_{k,j}(-t, q; x, y) t^{-k - j}$ at $s$ converges and equals
$\Gamma(s) S_q(s, k, j; x, y)$. -/
theorem hasMellin_modQGenFunC {s : ℂ} (hs : 0 < s.re) (k j : ℕ) {q x y : ℝ}
    (hqxy : 0 < Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) :
    HasMellin
      (fun t : ℝ ↦ modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (-(k : ℂ) - (j : ℂ)))
      s (Complex.Gamma s * modQInterpFun s k j q x y) := by
  set c : ℝ := Real.qBracket q (1 - x) + Real.qBracket q (1 - y)
  set A : ℂ :=
    ((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
      ((k.factorial : ℂ) * (j.factorial : ℂ))) * (-1 : ℂ) ^ (k + j)
  have hconv : MellinConvergent (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) s :=
    TauCeti.mellinConvergent_exp_neg_mul hqxy hs
  have hsmul : HasMellin (fun t : ℝ ↦ A * (Real.exp (-(c * t)) : ℂ)) s
      (A * mellin (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) s) := by
    simpa only [smul_eq_mul] using hasMellin_const_smul hconv A
  have hval : A * mellin (fun t : ℝ ↦ (Real.exp (-(c * t)) : ℂ)) s =
      Complex.Gamma s * modQInterpFun s k j q x y := by
    rw [mellin_exp_neg_mul_eq hqxy hs, modQInterpFun_def]
    simp only [A, c, Complex.ofReal_add]
    ring
  rw [hval] at hsmul
  refine ⟨?_, ?_⟩
  · refine hsmul.1.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [modQGenFunC_mul_cpow_eq_on_Ioi k j q x y ht]
  · rw [← hsmul.2, mellin, mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [modQGenFunC_mul_cpow_eq_on_Ioi k j q x y ht]

/-- Standing-domain Mellin transform evaluation on $[0, 1]^2$ with $0 < q < 1$, $x \neq 1$,
$y \neq 1$, and $\mathrm{Re}(s) > 0$. -/
theorem hasMellin_modQGenFunC_of_mem_unitInterval {s : ℂ} (hs : 0 < s.re) (k j : ℕ)
    {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    HasMellin
      (fun t : ℝ ↦ modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (-(k : ℂ) - (j : ℂ)))
      s (Complex.Gamma s * modQInterpFun s k j q x y) :=
  hasMellin_modQGenFunC hs k j (qBracket_one_sub_add_pos_of_ne_one hq0 hq1 hx hy hx1 hy1)

private lemma mellin_integrand_eq_on_Ioi (s : ℂ) (k j : ℕ) (q x y : ℝ)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    (t : ℂ) ^ (s - 1) • (modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (-(k : ℂ) - (j : ℂ))) =
      modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (s - (k : ℂ) - (j : ℂ) - 1) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
  have hexp : s - (k : ℂ) - (j : ℂ) - 1 = (s - 1) + (-(k : ℂ) - (j : ℂ)) := by ring
  rw [smul_eq_mul, hexp, Complex.cpow_add _ _ ht_ne]
  ring

/-- Integrability of $t \mapsto F_{k,j}(-t, q; x, y) t^{s - k - j - 1}$ on $(0, \infty)$ for
$\mathrm{Re}(s) > 0$ and $[1 - x]_q + [1 - y]_q > 0$. -/
theorem integrableOn_mellin_modQGenFunC {s : ℂ} (hs : 0 < s.re) (k j : ℕ) {q x y : ℝ}
    (hqxy : 0 < Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) :
    IntegrableOn
      (fun t : ℝ ↦ modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (s - (k : ℂ) - (j : ℂ) - 1))
      (Ioi 0) :=
  (hasMellin_modQGenFunC hs k j hqxy).1.congr_fun
    (fun _ ht ↦ mellin_integrand_eq_on_Ioi s k j q x y ht) measurableSet_Ioi

/-- Mellin integral representation
$S_q(s, k, j; x, y) = \frac{1}{\Gamma(s)} \int_0^\infty F_{k,j}(-t, q; x, y) t^{s - k - j - 1}\,dt$
for $\mathrm{Re}(s) > 0$ and $[1 - x]_q + [1 - y]_q > 0$. -/
theorem modQInterpFun_eq_mellin_integral {s : ℂ} (hs : 0 < s.re) (k j : ℕ) {q x y : ℝ}
    (hqxy : 0 < Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) :
    modQInterpFun s k j q x y =
      (1 / Complex.Gamma s) *
        ∫ t : ℝ in Set.Ioi 0,
          modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (s - (k : ℂ) - (j : ℂ) - 1) := by
  have hm := (hasMellin_modQGenFunC hs k j hqxy).2
  have hint_eq :
      (∫ t : ℝ in Set.Ioi 0,
        modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (s - (k : ℂ) - (j : ℂ) - 1)) =
        mellin
          (fun t : ℝ ↦ modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (-(k : ℂ) - (j : ℂ))) s := by
    rw [mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦
      (mellin_integrand_eq_on_Ioi s k j q x y ht).symm
  have hGamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  rw [hint_eq, hm]
  field_simp

/-- Standing-domain Mellin integral representation of `modQInterpFun` for $0 < q < 1$,
$x, y \in [0, 1]$, $x \neq 1$, $y \neq 1$, and $\mathrm{Re}(s) > 0$. -/
theorem modQInterpFun_eq_mellin_integral_of_mem_unitInterval {s : ℂ} (hs : 0 < s.re) (k j : ℕ)
    {q x y : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    modQInterpFun s k j q x y =
      (1 / Complex.Gamma s) *
        ∫ t : ℝ in Set.Ioi 0,
          modQGenFunC k j (-t : ℂ) q x y * (t : ℂ) ^ (s - (k : ℂ) - (j : ℂ) - 1) :=
  modQInterpFun_eq_mellin_integral hs k j
    (qBracket_one_sub_add_pos_of_ne_one hq0 hq1 hx hy hx1 hy1)

/-- Classical Mellin integral representation of `classicalInterpFun` for $\mathrm{Re}(s) > 0$
and $2 - (x + y) > 0$. -/
theorem classicalInterpFun_eq_mellin_integral {s : ℂ} (hs : 0 < s.re) (k j : ℕ) {x y : ℝ}
    (hxy : 0 < 2 - (x + y)) :
    classicalInterpFun s k j x y =
      (1 / Complex.Gamma s) *
        ∫ t : ℝ in Set.Ioi 0,
          modQGenFunC k j (-t : ℂ) 1 x y * (t : ℂ) ^ (s - (k : ℂ) - (j : ℂ) - 1) := by
  rw [← modQInterpFun_one_left]
  refine modQInterpFun_eq_mellin_integral hs k j ?_
  simp only [Real.qBracket_one_left]
  linarith

/-- Non-integrability on $(0, \infty)$ of the $(k, j) = (0, 0)$ Mellin integrand whenever
$\mathrm{Re}(s) \le 0$, for arbitrary $q, x, y \in \mathbb{R}$. -/
theorem not_integrableOn_mellin_modQGenFunC_zero_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0)
    (q x y : ℝ) :
    ¬ IntegrableOn
      (fun t : ℝ ↦ modQGenFunC 0 0 (-t : ℂ) q x y * (t : ℂ) ^ (s - 1))
      (Set.Ioi 0) := by
  intro hint
  set c : ℝ := Real.qBracket q (1 - x) + Real.qBracket q (1 - y)
  have hint_Ioo :
      IntegrableOn
        (fun t : ℝ ↦ ‖modQGenFunC 0 0 (-t : ℂ) q x y * (t : ℂ) ^ (s - 1)‖)
        (Set.Ioo 0 1) :=
    (hint.mono_set Set.Ioo_subset_Ioi_self).norm
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-|c|) * t ^ (-1 : ℝ))
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine continuousOn_const.mul (continuousOn_of_forall_continuousAt fun t ht ↦ ?_)
    exact Real.continuousAt_rpow_const t (-1) (Or.inl ht.1.ne')
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-|c|) * t ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    refine hint_Ioo.mono' hmeas ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2.le
    have hnonneg : 0 ≤ Real.exp (-|c|) * t ^ (-1 : ℝ) :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_of_nonneg hnonneg]
    have hexp_eq :
        modQGenFunC 0 0 (-t : ℂ) q x y = (Real.exp (-(t * c)) : ℂ) := by
      rw [modQGenFunC_def]
      have harg :
          (-t : ℂ) * ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)) =
            ((-(t * c) : ℝ) : ℂ) := by
        simp only [c]
        push_cast
        ring
      rw [harg, ← Complex.ofReal_exp]
      simp
    rw [hexp_eq, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hexp_le : -|c| ≤ -(t * c) := by
      have htc : t * c ≤ |c| := by
        calc
          t * c ≤ |t * c| := le_abs_self _
          _ = |t| * |c| := abs_mul t c
          _ = t * |c| := by rw [abs_of_pos ht0]
          _ ≤ 1 * |c| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg c)
          _ = |c| := one_mul _
      linarith
    have hrpow_le : t ^ (-1 : ℝ) ≤ t ^ (s - 1).re := by
      refine Real.rpow_le_rpow_of_exponent_ge ht0 ht1 ?_
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact mul_le_mul (Real.exp_le_exp.mpr hexp_le) hrpow_le
      (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioo 0 1) := by
    have hmul : IntegrableOn
        (fun t : ℝ ↦ (Real.exp (-|c|))⁻¹ * (Real.exp (-|c|) * t ^ (-1 : ℝ))) (Set.Ioo 0 1) :=
      hdom.const_mul (Real.exp (-|c|))⁻¹
    refine hmul.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  exact lt_irrefl (-1 : ℝ) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow)

/-- Concrete standing-domain witness ($s = -1/2$, $k = 0$, $j = 0$, $q = 1/2$, $x = 1/2$,
$y = 1/2$) where $t \mapsto F_{0,0}(-t, 1/2; 1/2, 1/2) t^{s - 1}$ is not integrable on
$(0, \infty)$, confirming that $\mathrm{Re}(s) > 0$ is necessary for convergence of the Mellin
integral. -/
theorem not_integrableOn_mellin_modQGenFunC_witness :
    ¬ IntegrableOn
      (fun t : ℝ ↦
        modQGenFunC 0 0 (-t : ℂ) (1 / 2) (1 / 2) (1 / 2) * (t : ℂ) ^ ((-1 / 2 : ℂ) - 1))
      (Set.Ioi 0) :=
  not_integrableOn_mellin_modQGenFunC_zero_zero_of_re_nonpos (by norm_num) (1 / 2) (1 / 2) (1 / 2)

end MellinRepresentation

/-! ### 3. Interpolation values at nonpositive integers -/

section NonpositiveIntegerValues

/-- At nonpositive integer arguments $s = -N$ ($N \in \mathbb{N}$), `modQInterpFun` interpolates
a finite binomial combination of normalized modified $q$-Bernstein polynomials
`modQBernstein2D` of total shifted degree $N + k + j$. -/
theorem modQInterpFun_neg_natCast (N k j : ℕ) (q x y : ℝ) :
    modQInterpFun (-(N : ℂ)) k j q x y =
      ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        ∑ r ∈ Finset.range (N + 1),
          (N.choose r : ℂ) *
            ((modQBernstein2D k j (r + k) (N - r + j) q x y : ℂ) /
              (((r + k).choose k : ℂ) * ((N - r + j).choose j : ℂ))) := by
  rw [modQInterpFun_def, neg_neg, Complex.cpow_natCast, add_pow]
  have hsum :
      (∑ r ∈ Finset.range (N + 1),
        (Real.qBracket q (1 - x) : ℂ) ^ r * (Real.qBracket q (1 - y) : ℂ) ^ (N - r) *
          (N.choose r : ℂ)) *
        ((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j) =
      ∑ r ∈ Finset.range (N + 1),
        (N.choose r : ℂ) *
          ((modQBernstein2D k j (r + k) (N - r + j) q x y : ℂ) /
            (((r + k).choose k : ℂ) * ((N - r + j).choose j : ℂ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc1 : (((r + k).choose k : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left k r)).ne'
    have hc2 : (((N - r + j).choose j : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left j (N - r))).ne'
    rw [modQBernstein2D_eq_prod]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  calc
    ((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
        ((k.factorial : ℂ) * (j.factorial : ℂ))) * (-1 : ℂ) ^ (k + j) *
        ∑ r ∈ Finset.range (N + 1),
          (Real.qBracket q (1 - x) : ℂ) ^ r * (Real.qBracket q (1 - y) : ℂ) ^ (N - r) *
            (N.choose r : ℂ)
      = ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
          ((∑ r ∈ Finset.range (N + 1),
            (Real.qBracket q (1 - x) : ℂ) ^ r * (Real.qBracket q (1 - y) : ℂ) ^ (N - r) *
              (N.choose r : ℂ)) *
            ((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j)) := by ring
    _ = ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
          ∑ r ∈ Finset.range (N + 1),
            (N.choose r : ℂ) *
              ((modQBernstein2D k j (r + k) (N - r + j) q x y : ℂ) /
                (((r + k).choose k : ℂ) * ((N - r + j).choose j : ℂ))) := by rw [hsum]

/-- Specialization of `modQInterpFun_neg_natCast` at $(k, j) = (0, 0)$:
$S_q(-N, 0, 0; x, y) = \sum_{r = 0}^N \binom{N}{r} B_{0,0;r,N-r}(x, y; q)$. -/
theorem modQInterpFun_neg_natCast_zero_zero (N : ℕ) (q x y : ℝ) :
    modQInterpFun (-(N : ℂ)) 0 0 q x y =
      ∑ r ∈ Finset.range (N + 1),
        (N.choose r : ℂ) * (modQBernstein2D 0 0 r (N - r) q x y : ℂ) := by
  simpa using modQInterpFun_neg_natCast N 0 0 q x y

/-- At nonpositive integer arguments $s = -N$ ($N \in \mathbb{N}$), `classicalInterpFun`
interpolates the corresponding finite binomial sum of `classicalBernstein2D` polynomials. -/
theorem classicalInterpFun_neg_natCast (N k j : ℕ) (x y : ℝ) :
    classicalInterpFun (-(N : ℂ)) k j x y =
      ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        ∑ r ∈ Finset.range (N + 1),
          (N.choose r : ℂ) *
            ((classicalBernstein2D k j (r + k) (N - r + j) x y : ℂ) /
              (((r + k).choose k : ℂ) * ((N - r + j).choose j : ℂ))) := by
  simpa only [modQInterpFun_one_left, modQBernstein2D_one_left] using
    modQInterpFun_neg_natCast N k j 1 x y

/-- Specialization of `classicalInterpFun_neg_natCast` at $(k, j) = (0, 0)$:
$S(-N, 0, 0; x, y) = \sum_{r = 0}^N \binom{N}{r} B_{0,0;r,N-r}(x, y)$. -/
theorem classicalInterpFun_neg_natCast_zero_zero (N : ℕ) (x y : ℝ) :
    classicalInterpFun (-(N : ℂ)) 0 0 x y =
      ∑ r ∈ Finset.range (N + 1),
        (N.choose r : ℂ) * (classicalBernstein2D 0 0 r (N - r) x y : ℂ) := by
  simpa using classicalInterpFun_neg_natCast N 0 0 x y

end NonpositiveIntegerValues

/-! ### 4. Classical limit $q \to 1$ and boundary pole behavior as $(x, y) \to (1, 1)$ -/

section LimitsAndPoles

/-- Full neighborhood limit $\lim_{q \to 1} S_q(s, k, j; x, y) = S(s, k, j; x, y)$ on
$\mathcal{N}(1)$ when $2 - (x + y) > 0$. -/
theorem tendsto_modQInterpFun_nhds_one (s : ℂ) (k j : ℕ) {x y : ℝ} (hxy : 0 < 2 - (x + y)) :
    Tendsto (fun q : ℝ ↦ modQInterpFun s k j q x y) (𝓝 1) (𝓝 (classicalInterpFun s k j x y)) := by
  simp_rw [modQInterpFun_def]
  have hqx : Tendsto (fun q : ℝ ↦ (Real.qBracket q x : ℂ)) (𝓝 1) (𝓝 (x : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_qBracket_nhds_one x)
  have hqy : Tendsto (fun q : ℝ ↦ (Real.qBracket q y : ℂ)) (𝓝 1) (𝓝 (y : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_qBracket_nhds_one y)
  have hq1x : Tendsto (fun q : ℝ ↦ (Real.qBracket q (1 - x) : ℂ)) (𝓝 1) (𝓝 ((1 - x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_qBracket_nhds_one (1 - x))
  have hq1y : Tendsto (fun q : ℝ ↦ (Real.qBracket q (1 - y) : ℂ)) (𝓝 1) (𝓝 ((1 - y : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_qBracket_nhds_one (1 - y))
  have hsum :
      Tendsto (fun q : ℝ ↦ (Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ))
        (𝓝 1) (𝓝 ((2 - (x + y) : ℝ) : ℂ)) := by
    have heq : ((1 - x : ℝ) : ℂ) + ((1 - y : ℝ) : ℂ) = ((2 - (x + y) : ℝ) : ℂ) := by
      push_cast; ring
    simpa only [heq] using hq1x.add hq1y
  have hslit : ((2 - (x + y) : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr hxy
  have hcpow :
      Tendsto
        (fun q : ℝ ↦ ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)) ^ (-s))
        (𝓝 1) (𝓝 (((2 - (x + y) : ℝ) : ℂ) ^ (-s))) :=
    (continuousAt_cpow_const hslit).tendsto.comp hsum
  have htarget :
      (((x : ℂ) ^ k * (y : ℂ) ^ j / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        (-1 : ℂ) ^ (k + j) * (((2 - (x + y) : ℝ) : ℂ) ^ (-s))) =
        classicalInterpFun s k j x y := by
    rw [classicalInterpFun_def]
    have hbase : ((2 - (x + y) : ℝ) : ℂ) = (2 : ℂ) - ((x : ℂ) + (y : ℂ)) := by
      push_cast; ring
    rw [hbase]
    ring
  rw [← htarget]
  exact (((((hqx.pow k).mul (hqy.pow j)).div_const _).mul tendsto_const_nhds).mul hcpow)

/-- Punctured limit $\lim_{q \to 1} S_q(s, k, j; x, y) = S(s, k, j; x, y)$ on
$\mathcal{N}_{\neq}(1)$ when $2 - (x + y) > 0$. -/
theorem tendsto_modQInterpFun_one (s : ℂ) (k j : ℕ) {x y : ℝ} (hxy : 0 < 2 - (x + y)) :
    Tendsto (fun q : ℝ ↦ modQInterpFun s k j q x y)
      (𝓝[≠] 1) (𝓝 (classicalInterpFun s k j x y)) :=
  (tendsto_modQInterpFun_nhds_one s k j hxy).mono_left nhdsWithin_le_nhds

/-- Standing-domain punctured limit $\lim_{q \to 1} S_q(s, k, j; x, y) = S(s, k, j; x, y)$ for
$x, y \in [0, 1]$ with $x \neq 1$ or $y \neq 1$. -/
theorem tendsto_modQInterpFun_one_of_mem_unitInterval_or (s : ℂ) (k j : ℕ) {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hxy : x ≠ 1 ∨ y ≠ 1) :
    Tendsto (fun q : ℝ ↦ modQInterpFun s k j q x y)
      (𝓝[≠] 1) (𝓝 (classicalInterpFun s k j x y)) :=
  tendsto_modQInterpFun_one s k j (two_sub_add_pos_of_mem_unitInterval_or hx hy hxy)

/-- Standing-domain punctured limit $\lim_{q \to 1} S_q(s, k, j; x, y) = S(s, k, j; x, y)$ for
$x, y \in [0, 1]$ with $x \neq 1$ and $y \neq 1$. -/
theorem tendsto_modQInterpFun_one_of_mem_unitInterval (s : ℂ) (k j : ℕ) {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    Tendsto (fun q : ℝ ↦ modQInterpFun s k j q x y)
      (𝓝[≠] 1) (𝓝 (classicalInterpFun s k j x y)) :=
  tendsto_modQInterpFun_one s k j (two_sub_add_pos_of_mem_unitInterval hx hy hx1 hy1)

private lemma tendsto_pos_mul_atTop_of_nonneg {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : Tendsto f l (𝓝 c)) (hg_nonneg : ∀ a, 0 ≤ g a) (hg : Tendsto g l atTop) :
    Tendsto (fun a ↦ f a * g a) l atTop := by
  have hev : ∀ᶠ a in l, (c / 2) * g a ≤ f a * g a := by
    filter_upwards [hf.eventually (Ici_mem_nhds (half_lt_self hc))] with a ha
    exact mul_le_mul_of_nonneg_right ha (hg_nonneg a)
  exact tendsto_atTop_mono' l hev (Tendsto.const_mul_atTop (half_pos hc) hg)

/-- Pole divergence $\|S(s, k, j; x, y)\| \to +\infty$ as $(x, y) \to (1, 1)$ within
$\{(x, y) \in \mathbb{R}^2 \mid x < 1 \wedge y < 1\}$ for $\mathrm{Re}(s) > 0$ and all
$k, j \in \mathbb{N}$. -/
theorem tendsto_norm_classicalInterpFun_atTop {s : ℂ} (hs : 0 < s.re) (k j : ℕ) :
    Tendsto (fun p : ℝ × ℝ ↦ ‖classicalInterpFun s k j p.1 p.2‖)
      (𝓝[{p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}] (1, 1)) atTop := by
  set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}
  let g : ℝ × ℝ → ℝ := fun p ↦
    ‖((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
      (p.1 : ℂ) ^ k * (p.2 : ℂ) ^ j‖
  let h : ℝ × ℝ → ℝ := fun p ↦ ‖((2 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ))) ^ (-s)‖
  have hnorm_eq : (fun p : ℝ × ℝ ↦ ‖classicalInterpFun s k j p.1 p.2‖) = fun p ↦ g p * h p := by
    ext p
    rw [classicalInterpFun_def, norm_mul]
  rw [hnorm_eq]
  have hc_pos : 0 < 1 / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by positivity
  have hg_cont : Continuous g := by fun_prop
  have hg_lim : Tendsto g (𝓝[U] (1, 1)) (𝓝 (1 / ((k.factorial : ℝ) * (j.factorial : ℝ)))) := by
    have hg11 : g (1, 1) = 1 / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
      simp [g]
    rw [← hg11]
    exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu_lim : Tendsto (fun p : ℝ × ℝ ↦ 2 - (p.1 + p.2)) (𝓝[U] (1, 1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun p : ℝ × ℝ ↦ 2 - (p.1 + p.2) := by fun_prop
      have hval : (2 : ℝ) - ((1 : ℝ) + (1 : ℝ)) = 0 := by norm_num
      simpa only [hval] using
        (hcont.continuousAt (x := ((1 : ℝ), (1 : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      simp only [U, mem_Ioi] at hp ⊢
      linarith [hp.1, hp.2]
  have hrpow_top :
      Tendsto (fun p : ℝ × ℝ ↦ (2 - (p.1 + p.2)) ^ (-s.re)) (𝓝[U] (1, 1)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hs)).comp hu_lim
  have hh_top : Tendsto h (𝓝[U] (1, 1)) atTop := by
    refine hrpow_top.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hpos : 0 < 2 - (p.1 + p.2) := by linarith [hp.1, hp.2]
    have hbase : (2 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ)) = ((2 - (p.1 + p.2) : ℝ) : ℂ) := by
      push_cast; ring
    dsimp only [h]
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  exact tendsto_pos_mul_atTop_of_nonneg hc_pos hg_lim (fun _ ↦ norm_nonneg _) hh_top

/-- Pole divergence $\|S_q(s, k, j; x, y)\| \to +\infty$ as $(x, y) \to (1, 1)$ within
$\{(x, y) \in \mathbb{R}^2 \mid x < 1 \wedge y < 1\}$ for $0 < q < 1$, $\mathrm{Re}(s) > 0$,
and all $k, j \in \mathbb{N}$. -/
theorem tendsto_norm_modQInterpFun_atTop {s : ℂ} (hs : 0 < s.re) (k j : ℕ)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun p : ℝ × ℝ ↦ ‖modQInterpFun s k j q p.1 p.2‖)
      (𝓝[{p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}] (1, 1)) atTop := by
  set U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}
  let g : ℝ × ℝ → ℝ := fun p ↦
    ‖((Real.qBracket q p.1 : ℂ) ^ k * (Real.qBracket q p.2 : ℂ) ^ j /
      ((k.factorial : ℂ) * (j.factorial : ℂ))) * (-1 : ℂ) ^ (k + j)‖
  let h : ℝ × ℝ → ℝ := fun p ↦
    ‖((Real.qBracket q (1 - p.1) : ℂ) + (Real.qBracket q (1 - p.2) : ℂ)) ^ (-s)‖
  have hnorm_eq : (fun p : ℝ × ℝ ↦ ‖modQInterpFun s k j q p.1 p.2‖) = fun p ↦ g p * h p := by
    ext p
    rw [modQInterpFun_def, norm_mul]
  rw [hnorm_eq]
  have hq_cont := Real.continuous_qBracket hq0
  have hc_pos : 0 < 1 / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by positivity
  have hg_cont : Continuous g := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ (Real.qBracket q p.1 : ℂ) :=
      Complex.continuous_ofReal.comp (hq_cont.comp continuous_fst)
    have h2 : Continuous fun p : ℝ × ℝ ↦ (Real.qBracket q p.2 : ℂ) :=
      Complex.continuous_ofReal.comp (hq_cont.comp continuous_snd)
    exact ((((h1.pow k).mul (h2.pow j)).div_const _).mul continuous_const).norm
  have hg_lim : Tendsto g (𝓝[U] (1, 1)) (𝓝 (1 / ((k.factorial : ℝ) * (j.factorial : ℝ)))) := by
    have hg11 : g (1, 1) = 1 / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
      simp [g]
    rw [← hg11]
    exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hu_lim :
      Tendsto (fun p : ℝ × ℝ ↦ Real.qBracket q (1 - p.1) + Real.qBracket q (1 - p.2))
        (𝓝[U] (1, 1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun p : ℝ × ℝ ↦
          Real.qBracket q (1 - p.1) + Real.qBracket q (1 - p.2) :=
        (hq_cont.comp (continuous_const.sub continuous_fst)).add
          (hq_cont.comp (continuous_const.sub continuous_snd))
      have hval : Real.qBracket q (1 - (1 : ℝ)) + Real.qBracket q (1 - (1 : ℝ)) = 0 := by simp
      simpa only [hval] using
        (hcont.continuousAt (x := ((1 : ℝ), (1 : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact qBracket_one_sub_add_pos_of_lt_one hq0 hq1 hp.1 hp.2
  have hrpow_top :
      Tendsto
        (fun p : ℝ × ℝ ↦ (Real.qBracket q (1 - p.1) + Real.qBracket q (1 - p.2)) ^ (-s.re))
        (𝓝[U] (1, 1)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hs)).comp hu_lim
  have hh_top : Tendsto h (𝓝[U] (1, 1)) atTop := by
    refine hrpow_top.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hpos := qBracket_one_sub_add_pos_of_lt_one hq0 hq1 hp.1 hp.2
    dsimp only [h]
    rw [← Complex.ofReal_add, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  exact tendsto_pos_mul_atTop_of_nonneg hc_pos hg_lim (fun _ ↦ norm_nonneg _) hh_top

/-- Contrasting regime $\mathrm{Re}(s) < 0$: as $(x, y) \to (1, 1)$ within
$\{(x, y) \in \mathbb{R}^2 \mid x < 1 \wedge y < 1\}$, $S(s, k, j; x, y) \to 0$. -/
theorem tendsto_classicalInterpFun_zero_of_re_neg {s : ℂ} (hs : s.re < 0) (k j : ℕ) :
    Tendsto (fun p : ℝ × ℝ ↦ classicalInterpFun s k j p.1 p.2)
      (𝓝[{p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}] (1, 1)) (𝓝 0) := by
  simp_rw [classicalInterpFun_def]
  have hpre :
      Tendsto
        (fun p : ℝ × ℝ ↦
          ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
            (p.1 : ℂ) ^ k * (p.2 : ℂ) ^ j)
        (𝓝[{p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}] (1, 1))
        (𝓝 (((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
          (1 : ℂ) ^ k * (1 : ℂ) ^ j)) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦
        ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
          (p.1 : ℂ) ^ k * (p.2 : ℂ) ^ j := by fun_prop
    simpa using (hcont.continuousAt (x := ((1 : ℝ), (1 : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds
  have hcpow :
      Tendsto (fun p : ℝ × ℝ ↦ ((2 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ))) ^ (-s))
        (𝓝[{p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}] (1, 1)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hu : Tendsto (fun p : ℝ × ℝ ↦ 2 - (p.1 + p.2))
        (𝓝[{p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}] (1, 1)) (𝓝 0) := by
      have hcont : Continuous fun p : ℝ × ℝ ↦ 2 - (p.1 + p.2) := by fun_prop
      have hval : (2 : ℝ) - ((1 : ℝ) + (1 : ℝ)) = 0 := by norm_num
      simpa only [hval] using
        (hcont.continuousAt (x := ((1 : ℝ), (1 : ℝ)))).tendsto.mono_left nhdsWithin_le_nhds
    have hrpow : Tendsto (fun p : ℝ × ℝ ↦ (2 - (p.1 + p.2)) ^ (-s.re))
        (𝓝[{p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1}] (1, 1)) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (-s.re) = 0 := Real.zero_rpow (neg_pos.mpr hs).ne'
      rw [← h0]
      exact (Real.continuousAt_rpow_const 0 (-s.re) (Or.inr (neg_pos.mpr hs).le)).tendsto.comp hu
    refine hrpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hpos : 0 < 2 - (p.1 + p.2) := by linarith [hp.1, hp.2]
    have hbase : (2 : ℂ) - ((p.1 : ℂ) + (p.2 : ℂ)) = ((2 - (p.1 + p.2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  simpa using hpre.mul hcpow

end LimitsAndPoles

/-! ### 5. Holomorphicity and iterated $m$-th $s$-derivatives -/

section Derivatives

/-- Entire complex differentiability of $s \mapsto S(s, k, j; x, y)$ whenever
$2 - (x + y) \neq 0$. -/
theorem differentiable_classicalInterpFun (k j : ℕ) {x y : ℝ} (hxy : 2 - (x + y) ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ classicalInterpFun s k j x y) := by
  simp_rw [classicalInterpFun_def]
  have hbase : ((2 : ℂ) - ((x : ℂ) + (y : ℂ))) ≠ 0 := by
    have heq : ((2 : ℂ) - ((x : ℂ) + (y : ℂ))) = ((2 - (x + y) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr hxy
  exact (differentiable_id.neg.const_cpow (Or.inl hbase)).const_mul _

/-- Standing-domain holomorphicity of $s \mapsto S(s, k, j; x, y)$ for $x, y \in [0, 1]$ with
$x \neq 1$ and $y \neq 1$. -/
theorem differentiable_classicalInterpFun_of_mem_unitInterval (k j : ℕ) {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    Differentiable ℂ (fun s : ℂ ↦ classicalInterpFun s k j x y) :=
  differentiable_classicalInterpFun k j
    (two_sub_add_pos_of_mem_unitInterval hx hy hx1 hy1).ne'

/-- At $(x, y) = (1, 1)$ (where $2 - (x + y) = 0$), $s \mapsto S(s, k, j; 1, 1)$ is not complex
differentiable at $s = 0$, showing sharpness of $2 - (x + y) \neq 0$ for entire holomorphicity. -/
theorem not_differentiableAt_classicalInterpFun_one_one (k j : ℕ) :
    ¬ DifferentiableAt ℂ (fun s : ℂ ↦ classicalInterpFun s k j 1 1) 0 := by
  intro hd
  have hcont : Tendsto (fun s : ℂ ↦ classicalInterpFun s k j 1 1)
      (𝓝[≠] 0) (𝓝 (classicalInterpFun 0 k j 1 1)) :=
    hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun s : ℂ ↦ classicalInterpFun s k j 1 1) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [classicalInterpFun_def]
    have hbase : ((2 : ℂ) - (((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ))) = 0 := by norm_num
    rw [hbase, Complex.zero_cpow (neg_ne_zero.mpr hs), mul_zero]
  have heq := tendsto_nhds_unique hcont hzero
  rw [classicalInterpFun_zero_left] at heq
  have hne :
      ((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
        ((1 : ℝ) : ℂ) ^ k * ((1 : ℝ) : ℂ) ^ j ≠ 0 := by
    have hk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    simp [hk, hj]
  exact hne heq

/-- Entire complex differentiability of $s \mapsto S_q(s, k, j; x, y)$ whenever
$[1 - x]_q + [1 - y]_q \neq 0$. -/
theorem differentiable_modQInterpFun (k j : ℕ) {q x y : ℝ}
    (hqxy : Real.qBracket q (1 - x) + Real.qBracket q (1 - y) ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ modQInterpFun s k j q x y) := by
  simp_rw [modQInterpFun_def]
  have hbase : ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hqxy
  exact (differentiable_id.neg.const_cpow (Or.inl hbase)).const_mul _

/-- Standing-domain holomorphicity of $s \mapsto S_q(s, k, j; x, y)$ for $0 < q < 1$ and
$x, y \in [0, 1]$ with $x \neq 1$ and $y \neq 1$. -/
theorem differentiable_modQInterpFun_of_mem_unitInterval (k j : ℕ) {q x y : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) :
    Differentiable ℂ (fun s : ℂ ↦ modQInterpFun s k j q x y) :=
  differentiable_modQInterpFun k j
    (qBracket_one_sub_add_pos_of_ne_one hq0 hq1 hx hy hx1 hy1).ne'

private lemma iteratedDeriv_const_mul_cpow_neg (m : ℕ) (A : ℂ) {r : ℝ} (hr : 0 < r) (s : ℂ) :
    iteratedDeriv m (fun w : ℂ ↦ A * (r : ℂ) ^ (-w)) s =
      ((Real.log (1 / r) : ℂ)) ^ m * (A * (r : ℂ) ^ (-s)) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hfun :
      (fun w : ℂ ↦ A * (r : ℂ) ^ (-w)) =
        fun w : ℂ ↦ A * Complex.exp (((Real.log (1 / r) : ℂ)) * w) := by
    ext w
    rw [Complex.cpow_def_of_ne_zero hr_ne, ← Complex.ofReal_log hr.le, one_div, Real.log_inv,
      Complex.ofReal_neg]
    congr 2
    ring
  rw [hfun, iteratedDeriv_const_mul_field,
    congr_fun (iteratedDeriv_cexp_const_mul m (Real.log (1 / r) : ℂ)) s]
  have hval : A * (r : ℂ) ^ (-s) = A * Complex.exp (((Real.log (1 / r) : ℂ)) * s) :=
    congr_fun hfun s
  rw [← mul_assoc, mul_comm A, mul_assoc, ← hval]

private lemma complex_log_one_div_of_pos {r : ℝ} (hr : 0 < r) :
    Complex.log (1 / (r : ℂ)) = (Real.log (1 / r) : ℂ) := by
  have hcast : (1 / (r : ℂ)) = ((1 / r : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← Complex.ofReal_log (one_div_pos.mpr hr).le]

/-- Iterated $m$-th $s$-derivative of `classicalInterpFun` in complex-logarithm form:
$\frac{\partial^m}{\partial s^m} S(s, k, j; x, y) = \log^m\left(\frac{1}{2 - (x + y)}\right)
S(s, k, j; x, y)$ for $2 - (x + y) > 0$. -/
theorem iteratedDeriv_classicalInterpFun (m k j : ℕ) {x y : ℝ} (hxy : 0 < 2 - (x + y)) (s : ℂ) :
    iteratedDeriv m (fun s : ℂ ↦ classicalInterpFun s k j x y) s =
      (Complex.log (1 / ((2 : ℂ) - ((x : ℂ) + (y : ℂ))))) ^ m *
        classicalInterpFun s k j x y := by
  have hbase : ((2 : ℂ) - ((x : ℂ) + (y : ℂ))) = ((2 - (x + y) : ℝ) : ℂ) := by
    push_cast; ring
  have hfun :
      (fun w : ℂ ↦ classicalInterpFun w k j x y) =
        fun w : ℂ ↦
          (((-1 : ℂ) ^ (k + j) / ((k.factorial : ℂ) * (j.factorial : ℂ))) *
            (x : ℂ) ^ k * (y : ℂ) ^ j) *
            ((2 - (x + y) : ℝ) : ℂ) ^ (-w) := by
    ext w
    rw [classicalInterpFun_def, hbase]
  rw [hfun, iteratedDeriv_const_mul_cpow_neg m _ hxy s, hbase,
    complex_log_one_div_of_pos hxy, ← congr_fun hfun s]

/-- Iterated $m$-th $s$-derivative of `classicalInterpFun` in real-logarithm form for
$2 - (x + y) > 0$. -/
theorem iteratedDeriv_classicalInterpFun_realLog (m k j : ℕ) {x y : ℝ}
    (hxy : 0 < 2 - (x + y)) (s : ℂ) :
    iteratedDeriv m (fun s : ℂ ↦ classicalInterpFun s k j x y) s =
      ((Real.log (1 / (2 - (x + y))) : ℂ)) ^ m * classicalInterpFun s k j x y := by
  have hbase : ((2 : ℂ) - ((x : ℂ) + (y : ℂ))) = ((2 - (x + y) : ℝ) : ℂ) := by
    push_cast; ring
  rw [iteratedDeriv_classicalInterpFun m k j hxy s, hbase, complex_log_one_div_of_pos hxy]

/-- Standing-domain iterated $m$-th $s$-derivative of `classicalInterpFun` in complex-logarithm
form for $x, y \in [0, 1]$ with $x \neq 1$ and $y \neq 1$. -/
theorem iteratedDeriv_classicalInterpFun_of_mem_unitInterval (m k j : ℕ) {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (s : ℂ) :
    iteratedDeriv m (fun s : ℂ ↦ classicalInterpFun s k j x y) s =
      (Complex.log (1 / ((2 : ℂ) - ((x : ℂ) + (y : ℂ))))) ^ m *
        classicalInterpFun s k j x y :=
  iteratedDeriv_classicalInterpFun m k j
    (two_sub_add_pos_of_mem_unitInterval hx hy hx1 hy1) s

/-- Standing-domain iterated $m$-th $s$-derivative of `classicalInterpFun` in real-logarithm
form for $x, y \in [0, 1]$ with $x \neq 1$ and $y \neq 1$. -/
theorem iteratedDeriv_classicalInterpFun_realLog_of_mem_unitInterval (m k j : ℕ) {x y : ℝ}
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (s : ℂ) :
    iteratedDeriv m (fun s : ℂ ↦ classicalInterpFun s k j x y) s =
      ((Real.log (1 / (2 - (x + y))) : ℂ)) ^ m * classicalInterpFun s k j x y :=
  iteratedDeriv_classicalInterpFun_realLog m k j
    (two_sub_add_pos_of_mem_unitInterval hx hy hx1 hy1) s

/-- Iterated $m$-th $s$-derivative of `modQInterpFun` in complex-logarithm form:
$\frac{\partial^m}{\partial s^m} S_q(s, k, j; x, y) = \log^m\left(\frac{1}{[1 - x]_q + [1 - y]_q}
\right) S_q(s, k, j; x, y)$ for $[1 - x]_q + [1 - y]_q > 0$. -/
theorem iteratedDeriv_modQInterpFun (m k j : ℕ) {q x y : ℝ}
    (hqxy : 0 < Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) (s : ℂ) :
    iteratedDeriv m (fun s : ℂ ↦ modQInterpFun s k j q x y) s =
      (Complex.log (1 / ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)))) ^ m *
        modQInterpFun s k j q x y := by
  have hfun :
      (fun w : ℂ ↦ modQInterpFun w k j q x y) =
        fun w : ℂ ↦
          (((Real.qBracket q x : ℂ) ^ k * (Real.qBracket q y : ℂ) ^ j /
            ((k.factorial : ℂ) * (j.factorial : ℂ))) * (-1 : ℂ) ^ (k + j)) *
            ((Real.qBracket q (1 - x) + Real.qBracket q (1 - y) : ℝ) : ℂ) ^ (-w) := by
    ext w
    rw [modQInterpFun_def, Complex.ofReal_add]
  rw [hfun, iteratedDeriv_const_mul_cpow_neg m _ hqxy s, ← Complex.ofReal_add,
    complex_log_one_div_of_pos hqxy, ← congr_fun hfun s]

/-- Iterated $m$-th $s$-derivative of `modQInterpFun` in real-logarithm form for
$[1 - x]_q + [1 - y]_q > 0$. -/
theorem iteratedDeriv_modQInterpFun_realLog (m k j : ℕ) {q x y : ℝ}
    (hqxy : 0 < Real.qBracket q (1 - x) + Real.qBracket q (1 - y)) (s : ℂ) :
    iteratedDeriv m (fun s : ℂ ↦ modQInterpFun s k j q x y) s =
      ((Real.log (1 / (Real.qBracket q (1 - x) + Real.qBracket q (1 - y))) : ℂ)) ^ m *
        modQInterpFun s k j q x y := by
  rw [iteratedDeriv_modQInterpFun m k j hqxy s, ← Complex.ofReal_add,
    complex_log_one_div_of_pos hqxy]

/-- Standing-domain iterated $m$-th $s$-derivative of `modQInterpFun` in complex-logarithm form
for $0 < q < 1$ and $x, y \in [0, 1]$ with $x \neq 1$ and $y \neq 1$. -/
theorem iteratedDeriv_modQInterpFun_of_mem_unitInterval (m k j : ℕ) {q x y : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (s : ℂ) :
    iteratedDeriv m (fun s : ℂ ↦ modQInterpFun s k j q x y) s =
      (Complex.log (1 / ((Real.qBracket q (1 - x) : ℂ) + (Real.qBracket q (1 - y) : ℂ)))) ^ m *
        modQInterpFun s k j q x y :=
  iteratedDeriv_modQInterpFun m k j
    (qBracket_one_sub_add_pos_of_ne_one hq0 hq1 hx hy hx1 hy1) s

/-- Standing-domain iterated $m$-th $s$-derivative of `modQInterpFun` in real-logarithm form
for $0 < q < 1$ and $x, y \in [0, 1]$ with $x \neq 1$ and $y \neq 1$. -/
theorem iteratedDeriv_modQInterpFun_realLog_of_mem_unitInterval (m k j : ℕ) {q x y : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ unitInterval) (hy : y ∈ unitInterval) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (s : ℂ) :
    iteratedDeriv m (fun s : ℂ ↦ modQInterpFun s k j q x y) s =
      ((Real.log (1 / (Real.qBracket q (1 - x) + Real.qBracket q (1 - y))) : ℂ)) ^ m *
        modQInterpFun s k j q x y :=
  iteratedDeriv_modQInterpFun_realLog m k j
    (qBracket_one_sub_add_pos_of_ne_one hq0 hq1 hx hy hx1 hy1) s

end Derivatives

end Papers.arxiv_1205_4192
