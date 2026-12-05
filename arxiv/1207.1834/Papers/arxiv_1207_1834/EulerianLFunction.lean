module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Deyao Gao,
   "On the Dirichlet's type of Eulerian polynomials", arXiv:1207.1834 (v1),
   https://arxiv.org/abs/1207.1834, DOI: https://doi.org/10.1007/s40096-014-0131-8. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1207_1834.EulerianGenFun
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.CotangentIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Eulerian $L$-Functions, Mellin Transforms, and Negative-Integer Interpolation

This module develops the complex Eulerian $L$-function theory from Section 3 of Araci, Acikgoz,
and Gao, *On the Dirichlet's type of Eulerian polynomials* (`arXiv:1207.1834v1`), proved under
standard Lean axioms on top of the generating functions in `EulerianGenFun`.

Given a Dirichlet character $\chi : (\mathbb{Z}/d\mathbb{Z}) \to \mathbb{C}$ and $q \in
\mathbb{C}$, we formalize both the Witt-consistent Eulerian $L$-function
$$L_E(s \mid \chi) = \frac{q^{-1}}{(1 + q)^{s - 1}}
  \sum_{m = 1}^{\infty} \frac{(-1)^m \chi(m)}{q^m m^s}$$
and the printed ($q^2$-scaled) Eulerian $L$-function $L_E^{\mathrm{pr}}(s \mid \chi) =
q^2 L_E(s \mid \chi)$. For $\|q\| > 1$, the series converges absolutely and defines an entire
function of $s \in \mathbb{C}$; for odd $d > 1$, $\mathrm{Re}(1 + q) > 0$, and $\mathrm{Re}(s)
> 0$, it coincides with the normalized Mellin transform of the generating function; and for odd
$d$ with $0 < n \lor 1 < d$, $L_E(-n \mid \chi)$ interpolates $(-1)^n \mathcal{F}_q^{(n)}(0 \mid
\chi)$ at non-positive integers $-n$.

## Main declarations

* `Papers.arxiv_1207_1834.eulerianL`, `Papers.arxiv_1207_1834.printedEulerianL`,
  `Papers.arxiv_1207_1834.eulerianL_def`, `Papers.arxiv_1207_1834.printedEulerianL_def`,
  `Papers.arxiv_1207_1834.printedEulerianL_eq_sq_mul`: Witt-consistent and printed Eulerian
  $L$-functions and their $q^2$ scaling relation.
* `Papers.arxiv_1207_1834.summable_eulerianL_term`,
  `Papers.arxiv_1207_1834.differentiable_eulerianL`,
  `Papers.arxiv_1207_1834.differentiable_printedEulerianL`: absolute convergence and entireness
  for $1 < \|q\|$.
* `Papers.arxiv_1207_1834.mellin_eulerianGenFun_div_Gamma`,
  `Papers.arxiv_1207_1834.mellin_printedEulerianGenFun_div_Gamma`: normalized Mellin transform
  identities for odd $d > 1$, $\mathrm{Re}(1 + q) > 0$, and $\mathrm{Re}(s) > 0$.
* `Papers.arxiv_1207_1834.eulerianL_neg_nat_eq_neg_one_pow`,
  `Papers.arxiv_1207_1834.eulerianL_neg_nat`,
  `Papers.arxiv_1207_1834.printedEulerianL_neg_nat_eq_neg_one_pow`,
  `Papers.arxiv_1207_1834.printedEulerianL_neg_nat`: negative-integer interpolation for odd
  $d$ and $0 < n \lor 1 < d$.
* `Papers.arxiv_1207_1834.printedEulerianL_modThree_zero`,
  `Papers.arxiv_1207_1834.printedEulerianL_modThree_neg_one`: explicit modulo-$3$ evaluations at
  $q = 2$ for `quadCharModThree ℂ`.

## Source correspondence

* `main.tex` (`arXiv:1207.1834v1`):
  - Section 3, Mellin transform & Definition 2 / Eq. (20) (`main.tex:695–735`): `eulerianL`,
    `printedEulerianL`, `eulerianL_def`, `printedEulerianL_def`, `printedEulerianL_eq_sq_mul`,
    `summable_eulerianL_term`, `differentiable_eulerianL`, `differentiable_printedEulerianL`,
    `mellin_eulerianGenFun_div_Gamma`, `mellin_printedEulerianGenFun_div_Gamma`. Both the printed
    ($q^2$-scaled from Definition 1 / Eq. (13)) and Witt-consistent normalizations are tracked
    and linked by `printedEulerianL_eq_sq_mul`.
  - Section 3, Theorem 3.1 (`main.tex:737–751`): `eulerianL_neg_nat_eq_neg_one_pow`,
    `eulerianL_neg_nat`, `printedEulerianL_neg_nat_eq_neg_one_pow`, `printedEulerianL_neg_nat`.
-/

public section

namespace Papers.arxiv_1207_1834

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### 1. Eulerian $L$-Functions, Entireness, and Mellin Transform -/

section EulerianLFunction

variable {d : ℕ}

/-- Witt-consistent Eulerian $L$-function attached to `χ : DirichletCharacter ℂ d` and `q : ℂ`:
$L_E(s \mid \chi) = \frac{q^{-1}}{(1 + q)^{s - 1}}
\sum_{m = 1}^{\infty} \frac{(-1)^m \chi(m)}{q^m m^s}$. -/
noncomputable def eulerianL (χ : DirichletCharacter ℂ d) (q s : ℂ) : ℂ :=
  (q⁻¹ / (1 + q) ^ (s - 1)) *
    ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) / (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)

/-- Printed Eulerian $L$-function attached to `χ : DirichletCharacter ℂ d` and `q : ℂ`:
$L_E^{\mathrm{pr}}(s \mid \chi) = \frac{q}{(1 + q)^{s - 1}}
\sum_{m = 1}^{\infty} \frac{(-1)^m \chi(m)}{q^m m^s}$. -/
noncomputable def printedEulerianL (χ : DirichletCharacter ℂ d) (q s : ℂ) : ℂ :=
  (q / (1 + q) ^ (s - 1)) *
    ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) / (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)

/-- Definitional unfolding of `eulerianL`. -/
theorem eulerianL_def (χ : DirichletCharacter ℂ d) (q s : ℂ) :
    eulerianL χ q s = (q⁻¹ / (1 + q) ^ (s - 1)) *
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) / (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s) := by
  unfold eulerianL; rfl

/-- Definitional unfolding of `printedEulerianL`. -/
theorem printedEulerianL_def (χ : DirichletCharacter ℂ d) (q s : ℂ) :
    printedEulerianL χ q s = (q / (1 + q) ^ (s - 1)) *
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) / (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s) := by
  unfold printedEulerianL; rfl

/-- The printed Eulerian $L$-function equals `q ^ 2` times the Witt-consistent Eulerian
$L$-function whenever `q ≠ 0`. -/
theorem printedEulerianL_eq_sq_mul (χ : DirichletCharacter ℂ d) {q : ℂ} (hq0 : q ≠ 0) (s : ℂ) :
    printedEulerianL χ q s = q ^ 2 * eulerianL χ q s := by
  simp only [printedEulerianL_def, eulerianL_def]; rw [← mul_assoc]; congr 1; field_simp [hq0]

private lemma one_add_ne_zero_of_one_lt_norm {q : ℂ} (hq : 1 < ‖q‖) : 1 + q ≠ 0 := by
  intro h
  have hq_eq : q = -1 := by linear_combination h
  rw [hq_eq, norm_neg, norm_one] at hq; exact lt_irrefl 1 hq

private lemma norm_exp_neg_mul_lt_of_re_nonneg {q : ℂ} (hq : 1 < ‖q‖)
    (hq_re : 0 ≤ (1 + q).re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-(1 + q) * (t : ℂ))‖ < ‖q‖ := by
  rw [Complex.norm_exp,
    show (-(1 + q) * (t : ℂ)).re = -((1 + q).re * t) by simp [Complex.mul_re]; ring]
  exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans_lt hq

private lemma norm_eulerianL_term_le (χ : DirichletCharacter ℂ d) {q : ℂ} (hq : 1 < ‖q‖)
    {M : ℕ} {s : ℂ} (hs : -s.re ≤ (M : ℝ)) (m : ℕ) :
    ‖(-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) / (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)‖ ≤
      ((m + 1 : ℕ) : ℝ) ^ M * ‖q‖⁻¹ ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_pow,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
  have hχ : ‖χ (m + 1 : ℕ)‖ ≤ 1 := χ.norm_le_one _
  have hrpow_le : ((m + 1 : ℕ) : ℝ) ^ (-s.re) ≤ ((m + 1 : ℕ) : ℝ) ^ M := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hm_ge1 hs
  have hq0 : 0 < ‖q‖ := lt_trans zero_lt_one hq
  calc ‖χ (m + 1 : ℕ)‖ / (‖q‖ ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ s.re)
      ≤ 1 / (‖q‖ ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ s.re) := by gcongr
    _ = ((m + 1 : ℕ) : ℝ) ^ (-s.re) * ‖q‖⁻¹ ^ (m + 1) := by
        rw [Real.rpow_neg hm_pos.le, inv_pow]; ring
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ M * ‖q‖⁻¹ ^ (m + 1) := by gcongr

private lemma summable_pow_mul_inv_norm_pow {q : ℂ} (hq : 1 < ‖q‖) (M : ℕ) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ M * ‖q‖⁻¹ ^ (m + 1)) := by
  have hinv : ‖‖q‖⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (lt_trans zero_lt_one hq).le)]
    exact inv_lt_one_of_one_lt₀ hq
  exact (summable_pow_mul_geometric_of_norm_lt_one M hinv).comp_injective Nat.succ_injective

/-- For `1 < ‖q‖`, the Dirichlet-type Eulerian $L$-series converges absolutely for every
`s : ℂ`. -/
theorem summable_eulerianL_term (χ : DirichletCharacter ℂ d) {q : ℂ} (hq : 1 < ‖q‖) (s : ℂ) :
    Summable (fun m : ℕ ↦
      (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) / (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (-s.re)
  exact Summable.of_norm_bounded (summable_pow_mul_inv_norm_pow hq M)
    (fun m ↦ norm_eulerianL_term_le χ hq hM m)

private lemma differentiable_eulerianL_series (χ : DirichletCharacter ℂ d)
    {q : ℂ} (hq : 1 < ‖q‖) :
    Differentiable ℂ (fun s : ℂ ↦
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) / (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)) := by
  intro s₀
  obtain ⟨M, hM⟩ := exists_nat_ge (-s₀.re + 1)
  let U : Set ℂ := {s : ℂ | -(M : ℝ) < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hs₀U : s₀ ∈ U := by change -(M : ℝ) < s₀.re; linarith
  have hq0 : 0 < ‖q‖ := lt_trans zero_lt_one hq
  refine (Complex.differentiableOn_tsum_of_summable_norm (summable_pow_mul_inv_norm_pow hq M)
    (fun m ↦ ?_) hU_open
    (fun m s hs ↦ norm_eulerianL_term_le χ hq (by linarith [show -(M : ℝ) < s.re from hs])
      m)).differentiableAt (hU_open.mem_nhds hs₀U)
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hterm : Differentiable ℂ (fun s : ℂ ↦
      (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) / (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)) := by
    refine (differentiable_const _).div
      ((differentiable_const _).mul (differentiable_id.const_cpow (Or.inl hm_ne))) fun s ↦ ?_
    refine mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp hq0)) ?_
    rw [Complex.cpow_def_of_ne_zero hm_ne]; exact Complex.exp_ne_zero _
  exact hterm.differentiableOn

/-- For `1 < ‖q‖`, the Witt-consistent Eulerian $L$-function `s ↦ eulerianL χ q s` is entire. -/
theorem differentiable_eulerianL (χ : DirichletCharacter ℂ d) {q : ℂ} (hq : 1 < ‖q‖) :
    Differentiable ℂ (fun s : ℂ ↦ eulerianL χ q s) := by
  have hq1 : 1 + q ≠ 0 := one_add_ne_zero_of_one_lt_norm hq
  have hpre : Differentiable ℂ (fun s : ℂ ↦ q⁻¹ / (1 + q) ^ (s - 1)) := by
    refine (differentiable_const _).div
      ((differentiable_id.sub (differentiable_const _)).const_cpow (Or.inl hq1)) fun s ↦ ?_
    rw [Complex.cpow_def_of_ne_zero hq1]; exact Complex.exp_ne_zero _
  simp_rw [eulerianL_def]
  exact hpre.mul (differentiable_eulerianL_series χ hq)

/-- For `1 < ‖q‖`, the printed Eulerian $L$-function `s ↦ printedEulerianL χ q s` is entire. -/
theorem differentiable_printedEulerianL (χ : DirichletCharacter ℂ d) {q : ℂ} (hq : 1 < ‖q‖) :
    Differentiable ℂ (fun s : ℂ ↦ printedEulerianL χ q s) := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  rw [show (fun s : ℂ ↦ printedEulerianL χ q s) = fun s ↦ q ^ 2 * eulerianL χ q s from
    funext (printedEulerianL_eq_sq_mul χ hq0)]
  exact (differentiable_const _).mul (differentiable_eulerianL χ hq)

private lemma mul_cpow_of_nat_pos {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((m : ℂ) * z) ^ s = (m : ℂ) ^ s * z ^ s := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hmC hz),
    Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hz, ← Complex.exp_add, ← add_mul]
  congr 2
  rw [← Complex.ofReal_natCast, Complex.log_ofReal_mul hmR hz, Complex.ofReal_log hmR.le]

/-- Mellin transform identity for the Witt-consistent generating function: for odd `d > 1`
(ensuring `χ 0 = 0`), `1 < ‖q‖`, `0 < (1 + q).re`, and `0 < s.re`,
`(Complex.Gamma s)⁻¹ * mellin (fun t : ℝ ↦ eulerianGenFun χ q t) s = eulerianL χ q s`. -/
theorem mellin_eulerianGenFun_div_Gamma (χ : DirichletCharacter ℂ d) (hd : Odd d)
    (hd1 : 1 < d) {q s : ℂ} (hq : 1 < ‖q‖) (hq_re : 0 < (1 + q).re) (hs : 0 < s.re) :
    (Complex.Gamma s)⁻¹ * mellin (fun t : ℝ ↦ eulerianGenFun χ q t) s = eulerianL χ q s := by
  have hq0 : 0 < ‖q‖ := lt_trans zero_lt_one hq
  have hq1_ne : 1 + q ≠ 0 := one_add_ne_zero_of_one_lt_norm hq
  let c : ℕ → ℂ := fun m ↦ q⁻¹ * (1 + q) * ((-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) * q⁻¹ ^ (m + 1))
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (t : ℂ) ^ (s - 1) * (c m * Complex.exp (-((m + 1 : ℕ) : ℂ) * (1 + q) * (t : ℂ)))
  have hz_re : ∀ m : ℕ, 0 < (((m + 1 : ℕ) : ℂ) * (1 + q)).re := fun m ↦ by
    have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    simpa [Complex.mul_re] using mul_pos hm_pos hq_re
  have hexp_arg : ∀ (m : ℕ) (t : ℝ),
      Complex.exp (-(t : ℂ) * (((m + 1 : ℕ) : ℂ) * (1 + q))) =
        Complex.exp (-((m + 1 : ℕ) : ℂ) * (1 + q) * (t : ℂ)) := fun m t ↦ by congr 1; ring
  have hpointwise : ∀ t : ℝ, 0 < t →
      (t : ℂ) ^ (s - 1) • eulerianGenFun χ q (t : ℂ) = ∑' m : ℕ, F m t := fun t ht ↦ by
    have hgen := hasSum_eulerianGenFun χ hd hq
      (norm_exp_neg_mul_lt_of_re_nonneg hq hq_re.le ht.le)
    have htsum : eulerianGenFun χ q (t : ℂ) =
        ∑' m : ℕ, c m * Complex.exp (-((m + 1 : ℕ) : ℂ) * (1 + q) * (t : ℂ)) := by
      rw [← hgen.tsum_eq, hgen.summable.tsum_eq_zero_add]
      have h0 : q⁻¹ * (1 + q) * ((-1 : ℂ) ^ 0 * χ (0 : ℕ) * q⁻¹ ^ 0 *
          Complex.exp (-((0 : ℕ) : ℂ) * (1 + q) * (t : ℂ))) = 0 := by simp [χ.map_zero' hd1.ne']
      rw [h0, zero_add]; exact tsum_congr fun m ↦ by dsimp only [c]; ring
    rw [smul_eq_mul, htsum, ← tsum_mul_left]
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Ioi (0 : ℝ))) := fun m ↦ by
    have hint : IntegrableOn
        (fun t : ℝ ↦ c m * ((t : ℂ) ^ (s - 1) *
          Complex.exp (-((t : ℂ) ^ (1 : ℂ)) * (((m + 1 : ℕ) : ℂ) * (1 + q))))) (Ioi (0 : ℝ)) :=
      (Complex.integrableOn_cpow_mul_exp_neg_rpow_mul_Ioi
        (α := 1) (s := s) (z := ((m + 1 : ℕ) : ℂ) * (1 + q)) zero_lt_one hs (hz_re m)).const_mul
        (c m)
    refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]; rw [Complex.cpow_one, hexp_arg]; ring
  have hF_norm_sum : Summable (fun m : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖F m t‖) := by
    have hterm_le : ∀ m : ℕ, ∫ t in Ioi (0 : ℝ), ‖F m t‖ ≤
        (‖q⁻¹ * (1 + q)‖ * (1 / (1 + q).re) ^ s.re * Real.Gamma s.re) *
          (((m + 1 : ℕ) : ℝ) ^ (-s.re) * ‖q‖⁻¹ ^ (m + 1)) := fun m ↦ by
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have heq_int : ∫ t in Ioi (0 : ℝ), ‖F m t‖ =
          ‖c m‖ * ∫ t in Ioi (0 : ℝ),
            t ^ (s.re - 1) * Real.exp (-(((m + 1 : ℕ) : ℝ) * (1 + q).re * t)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        dsimp only [F]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
          Complex.one_re, Complex.norm_exp,
          show (-((m + 1 : ℕ) : ℂ) * (1 + q) * (t : ℂ)).re =
            -(((m + 1 : ℕ) : ℝ) * (1 + q).re * t) by simp [Complex.mul_re]; ring]
        ring
      rw [heq_int, Real.integral_rpow_mul_exp_neg_mul_Ioi hs (mul_pos hm_pos hq_re)]
      have hcm : ‖c m‖ ≤ ‖q⁻¹ * (1 + q)‖ * ‖q‖⁻¹ ^ (m + 1) := by
        dsimp only [c]
        have hχ : ‖χ (m + 1 : ℕ)‖ ≤ 1 := χ.norm_le_one _
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv]
        calc ‖q‖⁻¹ * ‖1 + q‖ * (‖χ (m + 1 : ℕ)‖ * ‖q‖⁻¹ ^ (m + 1))
            ≤ ‖q‖⁻¹ * ‖1 + q‖ * (1 * ‖q‖⁻¹ ^ (m + 1)) := by gcongr
          _ = ‖q‖⁻¹ * ‖1 + q‖ * ‖q‖⁻¹ ^ (m + 1) := by ring
      rw [show (1 / (((m + 1 : ℕ) : ℝ) * (1 + q).re)) ^ s.re =
            (1 / (1 + q).re) ^ s.re * ((m + 1 : ℕ) : ℝ) ^ (-s.re) by
          rw [one_div, mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le, ← one_div, mul_comm]]
      have hGamma_nonneg : 0 ≤ Real.Gamma s.re := (Real.Gamma_pos_of_pos hs).le
      calc ‖c m‖ * ((1 / (1 + q).re) ^ s.re * ((m + 1 : ℕ) : ℝ) ^ (-s.re) * Real.Gamma s.re)
          ≤ (‖q⁻¹ * (1 + q)‖ * ‖q‖⁻¹ ^ (m + 1)) *
              ((1 / (1 + q).re) ^ s.re * ((m + 1 : ℕ) : ℝ) ^ (-s.re) * Real.Gamma s.re) := by
            gcongr
        _ = (‖q⁻¹ * (1 + q)‖ * (1 / (1 + q).re) ^ s.re * Real.Gamma s.re) *
              (((m + 1 : ℕ) : ℝ) ^ (-s.re) * ‖q‖⁻¹ ^ (m + 1)) := by ring
    have hgeom : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-s.re) * ‖q‖⁻¹ ^ (m + 1)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hq)).comp_injective Nat.succ_injective)
      have hm_ge1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      have hrle : ((m + 1 : ℕ) : ℝ) ^ (-s.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
      calc ((m + 1 : ℕ) : ℝ) ^ (-s.re) * ‖q‖⁻¹ ^ (m + 1)
          ≤ 1 * ‖q‖⁻¹ ^ (m + 1) := by gcongr
        _ = ‖q‖⁻¹ ^ (m + 1) := one_mul _
    exact Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hterm_le (hgeom.mul_left _)
  have hinter :
      mellin (fun t : ℝ ↦ eulerianGenFun χ q t) s = ∑' m : ℕ, ∫ t in Ioi (0 : ℝ), F m t := by
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hpointwise]
    exact (integral_tsum_of_summable_integral_norm hF_int hF_norm_sum).symm
  have heval_term : ∀ m : ℕ,
      (Complex.Gamma s)⁻¹ * ∫ t in Ioi (0 : ℝ), F m t =
        (q⁻¹ / (1 + q) ^ (s - 1)) *
          ((-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) /
            (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ s)) := fun m ↦ by
    have hgm := Complex.integral_cpow_mul_exp_neg_rpow_mul_Ioi
      (α := 1) (s := s) (z := ((m + 1 : ℕ) : ℂ) * (1 + q)) zero_lt_one hs (hz_re m)
    simp only [Complex.ofReal_one, inv_one, div_one, one_mul, Complex.cpow_one] at hgm
    have hint_eq : ∫ t in Ioi (0 : ℝ), F m t =
        c m * (Complex.Gamma s * (((m + 1 : ℕ) : ℂ) * (1 + q)) ^ (-s)) := by
      rw [← hgm, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F]; rw [hexp_arg]; ring
    rw [hint_eq, mul_cpow_of_nat_pos (Nat.succ_pos m) hq1_ne (-s),
      Complex.cpow_neg, Complex.cpow_neg]
    have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
    have hcpow_sub : (1 + q) * ((1 + q) ^ s)⁻¹ = ((1 + q) ^ (s - 1))⁻¹ := by
      rw [Complex.cpow_sub s 1 hq1_ne, Complex.cpow_one, inv_div, div_eq_mul_inv]
    dsimp only [c]
    have halg : ∀ a b : ℂ,
        (Complex.Gamma s)⁻¹ * (q⁻¹ * (1 + q) * (a * q⁻¹ ^ (m + 1)) *
          (Complex.Gamma s * (b⁻¹ * ((1 + q) ^ s)⁻¹))) =
        ((Complex.Gamma s)⁻¹ * Complex.Gamma s) * (q⁻¹ * ((1 + q) * ((1 + q) ^ s)⁻¹)) *
          (a * (q⁻¹ ^ (m + 1) * b⁻¹)) := fun _ _ ↦ by ring
    rw [halg, inv_mul_cancel₀ hGamma_ne, hcpow_sub, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
      mul_inv]
    ring
  rw [hinter, ← tsum_mul_left, tsum_congr heval_term, tsum_mul_left, eulerianL_def]

/-- Mellin transform identity for the printed generating function: for odd `d > 1`, `1 < ‖q‖`,
`0 < (1 + q).re`, and `0 < s.re`,
`(Complex.Gamma s)⁻¹ * mellin (fun t : ℝ ↦ printedEulerianGenFun χ q t) s` equals
`printedEulerianL χ q s`. -/
theorem mellin_printedEulerianGenFun_div_Gamma (χ : DirichletCharacter ℂ d) (hd : Odd d)
    (hd1 : 1 < d) {q s : ℂ} (hq : 1 < ‖q‖) (hq_re : 0 < (1 + q).re) (hs : 0 < s.re) :
    (Complex.Gamma s)⁻¹ * mellin (fun t : ℝ ↦ printedEulerianGenFun χ q t) s =
      printedEulerianL χ q s := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  rw [show (fun t : ℝ ↦ printedEulerianGenFun χ q t) =
      fun t : ℝ ↦ q ^ 2 • eulerianGenFun χ q t from
        funext fun t ↦ printedEulerianGenFun_eq_sq_mul χ q t,
    mellin_const_smul, smul_eq_mul, mul_left_comm,
    mellin_eulerianGenFun_div_Gamma χ hd hd1 hq hq_re hs, printedEulerianL_eq_sq_mul χ hq0 s]

end EulerianLFunction

/-! ### 2. Negative-Integer Interpolation -/

section NegativeIntegerInterpolation

variable {d : ℕ}

/-- Negative-integer interpolation for the Witt-consistent Eulerian $L$-function (signed form):
for odd `d`, `1 < ‖q‖`, `n : ℕ`, and `0 < n ∨ 1 < d`,
`eulerianL χ q (-n) = (-1)^n * iteratedDeriv n (eulerianGenFun χ q) 0`. -/
theorem eulerianL_neg_nat_eq_neg_one_pow (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    eulerianL χ q (-(n : ℂ)) = (-1 : ℂ) ^ n * iteratedDeriv n (eulerianGenFun χ q) 0 := by
  rw [eulerianL_def, iteratedDeriv_eulerianGenFun_zero χ hd hq n]
  have hpow_pre : ((1 + q) ^ (-(n : ℂ) - 1))⁻¹ = (1 + q) ^ (n + 1) := by
    rw [show -(n : ℂ) - 1 = -((n + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, inv_inv, Complex.cpow_natCast]
  have htsum_eq :
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * χ (m + 1 : ℕ) /
          (q ^ (m + 1) * ((m + 1 : ℕ) : ℂ) ^ (-(n : ℂ))) =
        ∑' m : ℕ, (-1 : ℂ) ^ m * χ m * (m : ℂ) ^ n / q ^ m := by
    rw [(summable_dirichlet_eulerian_series χ hq n).tsum_eq_zero_add]
    have h0 : (-1 : ℂ) ^ 0 * χ (0 : ℕ) * ((0 : ℕ) : ℂ) ^ n / q ^ 0 = 0 := by
      rcases hn with hn_pos | hd1
      · simp [zero_pow hn_pos.ne']
      · simp [χ.map_zero' hd1.ne']
    rw [h0, zero_add]; refine tsum_congr fun m ↦ ?_
    rw [Complex.cpow_neg, Complex.cpow_natCast, div_mul_eq_div_div, div_inv_eq_mul]; ring
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by rw [← mul_pow]; simp
  rw [div_eq_mul_inv, hpow_pre, htsum_eq]
  have hmul : ∀ a : ℂ, q⁻¹ * (1 + q) ^ (n + 1) * a =
      ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) * (q⁻¹ * (1 + q) ^ (n + 1) * a) := fun a ↦ by
    rw [hsign, one_mul]
  rw [hmul]; ring

/-- Negative-integer interpolation for the Witt-consistent Eulerian $L$-function (parity form):
for odd `d`, `1 < ‖q‖`, `n : ℕ`, and `0 < n ∨ 1 < d`, `eulerianL χ q (-n)` equals
`-iteratedDeriv n (eulerianGenFun χ q) 0` if `n` is odd and
`iteratedDeriv n (eulerianGenFun χ q) 0` if `n` is even. -/
theorem eulerianL_neg_nat (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    eulerianL χ q (-(n : ℂ)) =
      if Odd n then -iteratedDeriv n (eulerianGenFun χ q) 0
      else iteratedDeriv n (eulerianGenFun χ q) 0 := by
  rw [eulerianL_neg_nat_eq_neg_one_pow χ hd hq hn]
  split_ifs with hn_odd
  · rw [hn_odd.neg_one_pow, neg_one_mul]
  · rw [(Nat.not_odd_iff_even.mp hn_odd).neg_one_pow, one_mul]

/-- Negative-integer interpolation for the printed Eulerian $L$-function (signed form):
for odd `d`, `1 < ‖q‖`, `n : ℕ`, and `0 < n ∨ 1 < d`,
`printedEulerianL χ q (-n) = (-1)^n * iteratedDeriv n (printedEulerianGenFun χ q) 0`. -/
theorem printedEulerianL_neg_nat_eq_neg_one_pow (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    printedEulerianL χ q (-(n : ℂ)) =
      (-1 : ℂ) ^ n * iteratedDeriv n (printedEulerianGenFun χ q) 0 := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hq)
  rw [printedEulerianL_eq_sq_mul χ hq0,
    show printedEulerianGenFun χ q = fun t ↦ q ^ 2 * eulerianGenFun χ q t from
      funext (printedEulerianGenFun_eq_sq_mul χ q),
    iteratedDeriv_const_mul_field, eulerianL_neg_nat_eq_neg_one_pow χ hd hq hn]
  ring

/-- Negative-integer interpolation for the printed Eulerian $L$-function (parity form):
for odd `d`, `1 < ‖q‖`, `n : ℕ`, and `0 < n ∨ 1 < d`, `printedEulerianL χ q (-n)` equals
`-iteratedDeriv n (printedEulerianGenFun χ q) 0` if `n` is odd and
`iteratedDeriv n (printedEulerianGenFun χ q) 0` if `n` is even. -/
theorem printedEulerianL_neg_nat (χ : DirichletCharacter ℂ d) (hd : Odd d)
    {q : ℂ} (hq : 1 < ‖q‖) {n : ℕ} (hn : 0 < n ∨ 1 < d) :
    printedEulerianL χ q (-(n : ℂ)) =
      if Odd n then -iteratedDeriv n (printedEulerianGenFun χ q) 0
      else iteratedDeriv n (printedEulerianGenFun χ q) 0 := by
  rw [printedEulerianL_neg_nat_eq_neg_one_pow χ hd hq hn]
  split_ifs with hn_odd
  · rw [hn_odd.neg_one_pow, neg_one_mul]
  · rw [(Nat.not_odd_iff_even.mp hn_odd).neg_one_pow, one_mul]

end NegativeIntegerInterpolation

/-! ### 3. Concrete Modulo-3 Evaluations -/

section ConcreteWitness

/-- Explicit evaluation `printedEulerianL (quadCharModThree ℂ) 2 0 = -4 ≠ 0`. -/
theorem printedEulerianL_modThree_zero :
    printedEulerianL (quadCharModThree ℂ) 2 0 = -4 := by
  simpa [printedEulerianGenFun_modThree_two_zero] using
    printedEulerianL_neg_nat (quadCharModThree ℂ) ⟨1, rfl⟩
      (by norm_num : 1 < ‖(2 : ℂ)‖) (n := 0) (Or.inr (by norm_num))

/-- Explicit evaluation `printedEulerianL (quadCharModThree ℂ) 2 (-1) = -12`. -/
theorem printedEulerianL_modThree_neg_one :
    printedEulerianL (quadCharModThree ℂ) 2 (-1) = -12 := by
  have h := printedEulerianL_neg_nat_eq_neg_one_pow (quadCharModThree ℂ) ⟨1, rfl⟩
    (by norm_num : 1 < ‖(2 : ℂ)‖) (Or.inl zero_lt_one)
  simp only [Nat.cast_one, pow_one] at h
  rw [h]
  have hfun : printedEulerianGenFun (quadCharModThree ℂ) 2 =
      fun t : ℂ ↦ 3 * ((-8 * Complex.exp (-3 * t) - 4 * Complex.exp (-6 * t)) /
        (Complex.exp (-9 * t) + 8)) := by
    ext t
    rw [printedEulerianGenFun_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, quadCharModThree_zero,
      quadCharModThree_one, mul_zero, zero_mul]
    rw [show quadCharModThree ℂ (2 : ZMod 3) = -1 from quadCharModThree_two ℂ]
    rw [show -(1 : ℂ) * (1 + 2) * t = -3 * t by ring,
      show -(2 : ℂ) * (1 + 2) * t = -6 * t by ring,
      show -(3 : ℂ) * (1 + 2) * t = -9 * t by ring]
    ring
  have hd_val : HasDerivAt (printedEulerianGenFun (quadCharModThree ℂ) 2) 12 0 := by
    rw [hfun]
    have he : ∀ a : ℂ, HasDerivAt (fun t : ℂ ↦ Complex.exp (a * t)) a 0 := fun a ↦ by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul a).cexp
    have hnum : HasDerivAt
        (fun t : ℂ ↦ -8 * Complex.exp (-3 * t) - 4 * Complex.exp (-6 * t)) 48 0 :=
      (((he (-3)).const_mul (-8 : ℂ)).sub ((he (-6)).const_mul (4 : ℂ))).congr_deriv (by norm_num)
    have hden : HasDerivAt (fun t : ℂ ↦ Complex.exp (-9 * t) + 8) (-9) 0 := by
      simpa using (he (-9)).add_const (8 : ℂ)
    have hdiv : HasDerivAt
        (fun t : ℂ ↦ (-8 * Complex.exp (-3 * t) - 4 * Complex.exp (-6 * t)) /
          (Complex.exp (-9 * t) + 8)) 4 0 :=
      (hnum.div hden (by simp; norm_num)).congr_deriv (by simp; norm_num)
    exact (hdiv.const_mul (3 : ℂ)).congr_deriv (by norm_num)
  rw [iteratedDeriv_one, hd_val.deriv]; norm_num

end ConcreteWitness

end Papers.arxiv_1207_1834

end
