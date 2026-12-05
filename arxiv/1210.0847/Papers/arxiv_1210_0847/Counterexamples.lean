module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, Yuan He, "Identities involving q-Genocchi numbers and polynomials", arXiv:1210.0847,
   https://arxiv.org/abs/1210.0847. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_0847.ComplexAnalysis
public import Papers.arxiv_1210_0847.DistributionAndZeta

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_1210_0847.Identities

/-!
# Counterexamples for Source Discrepancies in `arXiv:1210.0847`

Machine-checked counterexamples on genuine paper objects (no degenerate proxies) demonstrating each
source discrepancy recorded in `README.md#formalization-notes` from compiled
`main.tex` before `\end{document}`:

1. **Section 1 umbral recurrence branch overlap (`main.tex`, ll. 332–338)**: the `n ≥ 1` zero
   branch overlaps `n = 1` and fails (`2 ≠ 0`).
2. **Eq. `(100)` convergence domain (`main.tex`, ll. 366–375)**: `|\log q + t| < \pi` fails both
   over $\mathbb{C}$ (where poles closer to `0` bound the Taylor radius) and over $\mathbb{Q}_3$
   (where convergence requires $\lVert t \rVert_p < r_p$ and $\lVert x t \rVert_p < r_p$).
3. **Eq. `(106)` binomial index (`main.tex`, ll. 460–465)**: $\binom{n}{k}$ fails at `n = 3, q = 1,
   x = 0, y = 1` (`-3/2 ≠ -1/2`).
4. **Eq. `(112)`, Thm. 6 / `(113)`, Cor. 2 / `(114)` (`main.tex`, ll. 544–593)**: exponent `n + 1`
   and dropped `1/q` factor fail at `n = 1, q = 1, x = 0` (`-5/6 ≠ 1/3`) and `n = 0, q = 4, x = 1`
   (`4/25 ≠ 83/50`, satisfying `‖4 - 1‖_3 < 1`).
5. **Thm. 7 derivation & Cor. 3 (`main.tex`, ll. 597–641)**: `(q - 1)/q`, denominator `(n + 1)`, and
   subscript $G_{2k+2,q}$ fail at `n = 0, q = 4, x = 0` (`-16/25 ≠ -116/125, -107/125, -1`,
   satisfying `‖4 - 1‖_3 < 1`).
6. **Thm. 9 Hankel contour & circle integral (`main.tex`, ll. 678–686)**: ray divergence at
   `x = 0`, negative-real pole at `q = -2`, and circle pole enclosure at `r = 4 > \pi`
   (`-4 ≠ 0`).
7. **Distribution proof & Thm. 10 (`main.tex`, ll. 690–719)**: failure for even modulus `d = 2`
   and for unscaled `q` vs `q^d` in both $\mathbb{Q}$ and $\mathbb{Q}_3$.
8. **Eq. `(118)` series identity (`main.tex`, ll. 724–738)**: `[2]_q`, `n = 1`, `n^m`, and omitted
   $\lVert q \rVert < 1$ fail at `q = 1/2` and `q = 1`.
9. **Eqs. `(119)`–`(120)` & interpolation (`main.tex`, ll. 748–773)**: divergent `n = 0` integral,
   omitted `1/Γ(s)`, dropped `+ x` and `n = 0` term, and divergence for $\lVert q \rVert \ge 1$.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set PaperLib Topology
open scoped Real

namespace Papers.arxiv_1210_0847

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. Umbral branch overlap and generating-series convergence domain -/

section UmbralAndGeneratingDomain

/-- For any field `F` of characteristic zero and `1 + q ≠ 0`, the umbral recurrence at `n = 1`
equals `2 ≠ 0`, refuting any overlapping zero branch at `n = 1`. -/
theorem umbral_branch_overlap_ne_zero {F : Type*} [Field F] [CharZero F] {q : F}
    (hq : 1 + q ≠ 0) :
    q * (∑ k ∈ Finset.range (1 + 1), ((1 : ℕ).choose k : F) * qGenocchiNumber q k) +
        qGenocchiNumber q 1 = 2 ∧
      q * (∑ k ∈ Finset.range (1 + 1), ((1 : ℕ).choose k : F) * qGenocchiNumber q k) +
        qGenocchiNumber q 1 ≠ 0 := by
  have h := qGenocchiNumber_umbral hq 1
  simp only [↓reduceIte] at h
  exact ⟨h, h ▸ two_ne_zero⟩

/-- Concrete rational witness refuting the zero branch at `n = 1`, `q = 1`. -/
theorem umbral_branch_overlap_counterexample_rat :
    (1 : ℚ) * (∑ k ∈ Finset.range (1 + 1), ((1 : ℕ).choose k : ℚ) * qGenocchiNumber 1 k) +
        qGenocchiNumber (1 : ℚ) 1 = 2 ∧
      (1 : ℚ) * (∑ k ∈ Finset.range (1 + 1), ((1 : ℕ).choose k : ℚ) * qGenocchiNumber 1 k) +
        qGenocchiNumber (1 : ℚ) 1 ≠ 0 :=
  umbral_branch_overlap_ne_zero (by norm_num)

/-- Complex counterexample to the convergence condition `|\log q + t| < \pi`: for
`q = -exp 4` and `t = -4 - (π / 2) * I`, we have `q ≠ 0`, `1 + q ≠ 0`, and
`‖Complex.log q + t‖ < π`, yet the Taylor series diverges because `2 w / (q exp w + 1)` has a pole
at `w = -4` (`‖-4‖ = 4 < ‖t‖`). -/
theorem eq_100_complex_domain_counterexample :
    let q : ℂ := -(Real.exp 4 : ℂ)
    let t : ℂ := -(4 : ℂ) - (Real.pi / 2 : ℂ) * Complex.I
    q ≠ 0 ∧ 1 + q ≠ 0 ∧ ‖Complex.log q + t‖ < Real.pi ∧
      ¬ Summable (fun n : ℕ ↦ qGenocchiNumber q n * t ^ n / (n.factorial : ℂ)) := by
  dsimp only
  set q : ℂ := -(Real.exp 4 : ℂ)
  set t : ℂ := -(4 : ℂ) - (Real.pi / 2 : ℂ) * Complex.I
  have hq0 : q ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos 4).ne')
  have hq1 : 1 + q ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [q, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re,
      Complex.zero_re] at hre
    have hexp : (1 : ℝ) < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hlog : Complex.log q = (4 : ℂ) + (Real.pi : ℂ) * Complex.I := by
    have hnorm : ‖q‖ = Real.exp 4 := by
      rw [show q = ((-Real.exp 4 : ℝ) : ℂ) by simp [q], Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos (Real.exp_pos 4)]
    have harg : Complex.arg q = Real.pi := by
      rw [Complex.arg_eq_pi_iff]
      exact ⟨by rw [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]; exact Real.exp_pos 4,
        by rw [Complex.neg_im, Complex.ofReal_im, neg_zero]⟩
    rw [Complex.log, hnorm, Real.log_exp, harg]; push_cast; rfl
  have hnorm_lt : ‖Complex.log q + t‖ < Real.pi := by
    rw [hlog, show ((4 : ℂ) + (Real.pi : ℂ) * Complex.I) + t =
        (((Real.pi / 2 : ℝ) : ℂ)) * Complex.I by simp [t]; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos Real.pi_pos)]
    exact half_lt_self Real.pi_pos
  have ht_gt : (4 : ℝ) < ‖t‖ := by
    have hsq : (4 : ℝ) ^ 2 < ‖t‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : t.re = -4 := by simp [t]
      have him : t.im = -(Real.pi / 2) := by simp [t]
      rw [hre, him]
      nlinarith [Real.pi_pos]
    nlinarith [norm_nonneg t]
  refine ⟨hq0, hq1, hnorm_lt, fun hsum ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ ‖qGenocchiNumber q n * t ^ n / (n.factorial : ℂ)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ := htend.bddAbove_range
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
  set r₀ : ℝ := 4 / ‖t‖
  have hr₀_pos : 0 < r₀ := div_pos (by norm_num) (by linarith)
  have hr₀_lt : r₀ < 1 := (div_lt_one (by linarith)).mpr ht_gt
  set M : ℝ := ∑' n : ℕ, C * r₀ ^ n
  have hM0 : 0 ≤ M := tsum_nonneg fun n ↦ mul_nonneg hC0 (pow_nonneg hr₀_pos.le n)
  set ε : ℝ := min (1 / 2 : ℝ) (3 / (M + 1))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by norm_num) (by linarith))
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le2 : ε ≤ 3 / (M + 1) := min_le_right _ _
  set w : ℂ := ((-4 + ε : ℝ) : ℂ)
  have hw_norm : ‖w‖ = 4 - ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hw_lt4 : ‖w‖ < 4 := by linarith
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) 4, q * Complex.exp z + 1 ≠ 0 := by
    intro z hz heq
    have hz4 : ‖z‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hexp1 : Complex.exp ((4 : ℂ) + z) = 1 := by
      rw [Complex.exp_add, show Complex.exp (4 : ℂ) = (Real.exp 4 : ℂ) by
        rw [← Complex.ofReal_ofNat, Complex.ofReal_exp]]
      have : -(Real.exp 4 : ℂ) * Complex.exp z = -1 := eq_neg_of_add_eq_zero_left heq
      linear_combination -this
    have hre := congr_arg (fun u : ℂ ↦ ‖u‖) hexp1
    rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at hre
    have hre4 : z.re = -4 := by
      have : ((4 : ℂ) + z).re = 4 + z.re := by simp
      linarith
    have hle := Complex.abs_re_le_norm z
    rw [hre4, abs_of_neg (by norm_num)] at hle
    linarith
  have hker := tsum_eval_qGenocchiPoly_div_factorial_of_ball q 0 hball hw_lt4
  simp only [eval_zero_qGenocchiPoly, qGenocchiGenKernel_zero_left] at hker
  have hterm_le : ∀ n : ℕ, ‖qGenocchiNumber q n * w ^ n / (n.factorial : ℂ)‖ ≤ C * r₀ ^ n := by
    intro n
    have ht0 : ‖t‖ ≠ 0 := by linarith
    have hfac : ‖qGenocchiNumber q n * w ^ n / (n.factorial : ℂ)‖ =
        ‖qGenocchiNumber q n * t ^ n / (n.factorial : ℂ)‖ * (‖w‖ / ‖t‖) ^ n := by
      simp only [norm_div, norm_mul, norm_pow]
      rw [div_pow, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ (pow_ne_zero n ht0)]
    rw [hfac]
    have hCn : ‖qGenocchiNumber q n * t ^ n / (n.factorial : ℂ)‖ ≤ C := hC ⟨n, rfl⟩
    have hpow : (‖w‖ / ‖t‖) ^ n ≤ r₀ ^ n :=
      pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by linarith))
        (div_le_div_of_nonneg_right hw_lt4.le (by linarith)) n
    exact mul_le_mul hCn hpow (pow_nonneg (div_nonneg (norm_nonneg _) (by linarith)) n) hC0
  have hsum_w : Summable (fun n : ℕ ↦ qGenocchiNumber q n * w ^ n / (n.factorial : ℂ)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr₀_pos.le hr₀_lt).mul_left C)
      hterm_le
  have hnorm_le_M : ‖(2 * w) / (q * Complex.exp w + 1)‖ ≤ M := by
    rw [← hker]
    exact (norm_tsum_le_tsum_norm hsum_w.norm).trans
      ((hsum_w.norm).tsum_le_tsum hterm_le
        ((summable_geometric_of_lt_one hr₀_pos.le hr₀_lt).mul_left C))
  have hden_eq : q * Complex.exp w + 1 = -(Complex.exp (ε : ℂ) - 1) := by
    rw [show q = -Complex.exp (4 : ℂ) by
        simp [q, ← Complex.ofReal_ofNat, Complex.ofReal_exp],
      show w = (-4 : ℂ) + (ε : ℂ) by simp [w], Complex.exp_add]
    have h4 : Complex.exp (4 : ℂ) * Complex.exp (-4 : ℂ) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc -Complex.exp 4 * (Complex.exp (-4) * Complex.exp (ε : ℂ)) + 1
      _ = -(Complex.exp 4 * Complex.exp (-4)) * Complex.exp (ε : ℂ) + 1 := by ring
      _ = -(Complex.exp (ε : ℂ) - 1) := by rw [h4]; ring
  have hden_bd : ‖q * Complex.exp w + 1‖ ≤ 2 * ε := by
    rw [hden_eq, norm_neg]
    simpa [Complex.norm_real, abs_of_pos hε_pos] using
      Complex.norm_exp_sub_one_le (x := (ε : ℂ)) (by
        simpa [Complex.norm_real, abs_of_pos hε_pos] using hε_le.trans (by norm_num))
  have hden_pos : 0 < ‖q * Complex.exp w + 1‖ :=
    norm_pos_iff.mpr (hball w (by simpa [Metric.mem_ball, dist_zero_right] using hw_lt4))
  have hnum_ge : (6 : ℝ) ≤ ‖2 * w‖ := by
    rw [norm_mul, Complex.norm_ofNat, hw_norm]; linarith
  have hlower : 3 / ε ≤ ‖(2 * w) / (q * Complex.exp w + 1)‖ := by
    rw [norm_div, le_div_iff₀ hden_pos]
    calc (3 / ε) * ‖q * Complex.exp w + 1‖ ≤ (3 / ε) * (2 * ε) :=
          mul_le_mul_of_nonneg_left hden_bd (by positivity)
      _ = 6 := by field_simp [hε_pos.ne']; norm_num
      _ ≤ ‖2 * w‖ := hnum_ge
  have hM_lt : M < 3 / ε := by
    rw [lt_div_iff₀ hε_pos]
    calc M * ε < (M + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one M) hε_pos
      _ ≤ (M + 1) * (3 / (M + 1)) := mul_le_mul_of_nonneg_left hε_le2 (by linarith)
      _ = 3 := by field_simp [(by linarith : M + 1 ≠ 0)]
  linarith

private lemma norm_qGenocchiNumber_one_le (k : ℕ) :
    ‖qGenocchiNumber (1 : ℚ_[3]) k‖ ≤ 1 := by
  cases k with
  | zero => simp
  | succ m =>
    have hq1 : (1 + (1 : ℚ_[3])) ≠ 0 := by norm_num
    rw [qGenocchiNumber_eq_mul_frobeniusEuler one_ne_zero hq1 m, norm_mul, norm_div]
    have htwo : ‖(1 + (1 : ℚ_[3]))‖ = 1 := by
      rw [one_add_one_eq_two]
      exact PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide)
    have h2 : ‖2 * ((m + 1 : ℕ) : ℚ_[3])‖ ≤ 1 := by
      rw [norm_mul, PadicInt.norm_two_eq_one_of_ne_two (p := 3) (by decide), one_mul]
      exact IsUltrametricDist.norm_natCast_le_one ℚ_[3] (m + 1)
    rw [htwo, div_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans
      (PadicInt.norm_frobeniusEuler_neg_inv_le_one (p := 3) (by decide) (q := (1 : ℚ_[3]))
        (by simp) m)

private lemma norm_three_mul_nat_add_one (m : ℕ) :
    ‖((3 * m + 1 : ℕ) : ℚ_[3])‖ = 1 := by
  have hlt : ‖(3 : ℚ_[3]) * (m : ℚ_[3])‖ < ‖(1 : ℚ_[3])‖ := by
    rw [norm_mul, show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p, norm_one]
    calc (3 : ℝ)⁻¹ * ‖(m : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_natCast_le_one ℚ_[3] m) (by positivity)
      _ < 1 := by norm_num
  rw [show ((3 * m + 1 : ℕ) : ℚ_[3]) = (1 : ℚ_[3]) + (3 : ℚ_[3]) * (m : ℚ_[3]) by
      push_cast; ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, norm_one]

/-- $p$-adic counterexample to the convergence condition `|\log q + t| < \pi`: in `ℚ_[3]`, taking
`q = 1`, `x = 3⁻¹`, `t = 1` satisfies `‖q - 1‖ < 1` and `‖t‖ = 1 < π`, yet
`Padic.expRadius 3 ≤ ‖t‖` and the series diverges. -/
theorem eq_100_padic_domain_counterexample :
    let q : ℚ_[3] := 1
    let x : ℚ_[3] := (3 : ℚ_[3])⁻¹
    let t : ℚ_[3] := 1
    ‖q - 1‖ < 1 ∧ ‖t‖ < Real.pi ∧ Padic.expRadius 3 ≤ ‖t‖ ∧
      ¬ Summable (fun n : ℕ ↦ (qGenocchiPoly q n).eval x * t ^ n / (n.factorial : ℚ_[3])) := by
  dsimp only
  refine ⟨by simp,
    by simpa only [norm_one] using (by linarith [Real.pi_gt_three] : (1 : ℝ) < Real.pi),
    by simpa only [norm_one] using (Padic.expRadius_lt_one (p := 3)).le, fun hsum ↦ ?_⟩
  have hge1 : ∀ m : ℕ, 1 ≤
      ‖(qGenocchiPoly (1 : ℚ_[3]) (3 * m + 1)).eval (3⁻¹) * (1 : ℚ_[3]) ^ (3 * m + 1) /
        ((3 * m + 1).factorial : ℚ_[3])‖ := by
    intro m
    have hnorm3inv : ‖((3 : ℚ_[3])⁻¹)‖ = 3 := by
      rw [norm_inv, show (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
    have htop : ‖(((3 * m + 1).choose (3 * m) : ℚ_[3]) * qGenocchiNumber 1 1 *
        ((3 : ℚ_[3])⁻¹) ^ (3 * m))‖ = 3 ^ (3 * m) := by
      rw [← Nat.choose_symm (by omega : 3 * m ≤ 3 * m + 1),
        show 3 * m + 1 - 3 * m = 1 by omega, Nat.choose_one_right, qGenocchiNumber_one,
        show (2 : ℚ_[3]) / (1 + 1) = 1 by norm_num, mul_one, norm_mul,
        norm_three_mul_nat_add_one m, one_mul, norm_pow, hnorm3inv]
    have hrest : ‖∑ l ∈ Finset.range (3 * m),
        ((3 * m + 1).choose l : ℚ_[3]) * qGenocchiNumber 1 (3 * m + 1 - l) *
          ((3 : ℚ_[3])⁻¹) ^ l‖ < 3 ^ (3 * m) := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hle : ∀ l ∈ Finset.range (3 * m),
            ‖((3 * m + 1).choose l : ℚ_[3]) * qGenocchiNumber 1 (3 * m + 1 - l) *
              ((3 : ℚ_[3])⁻¹) ^ l‖ ≤ (3 : ℝ) ^ (3 * m - 1) := by
          intro l hl
          have hlt : l < 3 * m := Finset.mem_range.mp hl
          rw [norm_mul, norm_mul, norm_pow, hnorm3inv]
          calc ‖((3 * m + 1).choose l : ℚ_[3])‖ *
                ‖qGenocchiNumber (1 : ℚ_[3]) (3 * m + 1 - l)‖ * 3 ^ l
            _ ≤ 1 * 1 * 3 ^ l :=
                mul_le_mul (mul_le_mul (IsUltrametricDist.norm_natCast_le_one ℚ_[3] _)
                  (norm_qGenocchiNumber_one_le _) (norm_nonneg _) zero_le_one)
                  le_rfl (by positivity) (by norm_num)
            _ = (3 : ℝ) ^ l := by rw [one_mul, one_mul]
            _ ≤ (3 : ℝ) ^ (3 * m - 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
        exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
          hle).trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
    have heval : ‖(qGenocchiPoly (1 : ℚ_[3]) (3 * m + 1)).eval ((3 : ℚ_[3])⁻¹)‖ =
        3 ^ (3 * m) := by
      rw [eval_qGenocchiPoly, Finset.sum_range_succ, Nat.sub_self, qGenocchiNumber_zero,
        mul_zero, zero_mul, add_zero, Finset.sum_range_succ, Nat.add_sub_cancel_left,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (htop ▸ hrest.ne),
        max_eq_right (htop ▸ hrest.le), htop]
    have hfac_le : ‖((3 * m + 1).factorial : ℚ_[3])‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one ℚ_[3] _
    have hfac_pos : 0 < ‖((3 * m + 1).factorial : ℚ_[3])‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [norm_div, norm_mul, norm_pow, norm_one, one_pow, mul_one, heval,
      le_div_iff₀ hfac_pos, one_mul]
    exact hfac_le.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3))
  have htend : Tendsto (fun n : ℕ ↦ ‖(qGenocchiPoly (1 : ℚ_[3]) n).eval (3⁻¹) *
      (1 : ℚ_[3]) ^ n / (n.factorial : ℚ_[3])‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hN := hN₀ (3 * N₀ + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN
  linarith [hge1 N₀]

end UmbralAndGeneratingDomain

/-! ### 2. Algebraic sum-identity counterexamples -/

section AlgebraicIdentitiesErrata

/-- Counterexample at `n = 3, q = 1, x = 0, y = 1` showing that replacing $\binom{n-2}{k-2}$ with
$\binom{n}{k}$ in the divided-binomial alternating sum fails (`-3/2 ≠ -1/2`). -/
theorem eq_106_counterexample :
    ∑ k ∈ Finset.Icc 2 3, ((3 : ℕ).choose k : ℚ) * (-1 : ℚ) ^ k /
        ((k : ℚ) * ((k - 1 : ℕ) : ℚ)) * (qGenocchiPoly (1 : ℚ) k).eval 0 * (1 : ℚ) ^ (3 - k) ≠
      ((-1 : ℚ) ^ 3 * (qGenocchiPoly (1 : ℚ) 3).eval (0 - 1) +
        (2 / QAnalogue.qInt (1 : ℚ) 2) * (3 : ℚ) * (1 : ℚ) ^ (3 - 1)) /
        ((3 : ℚ) * ((3 - 1 : ℕ) : ℚ)) := by
  have h3 : qGenocchiNumber (1 : ℚ) 3 = 0 := by
    rw [qGenocchiNumber_succ]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    norm_num [qGenocchiNumber_two]
  have hg2 : (qGenocchiPoly (1 : ℚ) 2).eval 0 = -1 := by
    rw [eval_zero_qGenocchiPoly, qGenocchiNumber_two]; norm_num
  have hg3 : (qGenocchiPoly (1 : ℚ) 3).eval (-1) = 6 := by
    rw [eval_qGenocchiPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one,
      Nat.choose_one_right, show (3 - 1 : ℕ) = 2 by rfl, pow_one, show (3 - 2 : ℕ) = 1 by rfl,
      Nat.choose_self, Nat.sub_self, qGenocchiNumber_zero, mul_zero, zero_mul, add_zero,
      qGenocchiNumber_one, qGenocchiNumber_two, h3]
    norm_num
  rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_pair (by decide), QAnalogue.qInt_succ',
    QAnalogue.qInt_one_right, mul_one, zero_sub, hg2, hg3, eval_zero_qGenocchiPoly, h3]
  norm_num

/-- Counterexample at `n = 1, q = 1, x = 0` to the even-index binomial sum with unshifted exponent
`n + 1` and prefactor `2(n + 2)`: `-5/6 ≠ 1/3` (both for `qGenocchiPoly` and `Polynomial.genocchi`).
-/
theorem eq_112_thm_6_cor_2_counterexample :
    (∑ k ∈ Finset.range 2, ((2 * 1 : ℕ).choose (2 * k) : ℚ) /
        (((k + 1 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ)) * (qGenocchiPoly (1 : ℚ) (2 * k + 2)).eval 0 ≠
      2 * ((1 + 2 : ℕ) : ℚ) * (0 : ℚ) ^ (1 + 1) / (((2 * 1 + 1 : ℕ) : ℚ) * ((2 * 1 + 2 : ℕ) : ℚ)) +
        2 * ((1 + 2 : ℕ) : ℚ) * ((0 : ℚ) - 1) ^ (1 + 1) /
          (((2 * 1 + 1 : ℕ) : ℚ) * ((2 * 1 + 2 : ℕ) : ℚ)) -
        (qGenocchiPoly (1 : ℚ) (2 * 1 + 2)).eval 0 /
          ((1 : ℚ) * ((2 * 1 + 1 : ℕ) : ℚ) * ((2 * 1 + 2 : ℕ) : ℚ)) -
        (1 : ℚ) * (qGenocchiPoly (1 : ℚ) (2 * 1 + 2)).eval 0 /
          (((2 * 1 + 1 : ℕ) : ℚ) * ((2 * 1 + 2 : ℕ) : ℚ))) ∧
      (∑ k ∈ Finset.range 2, ((2 * 1 : ℕ).choose (2 * k) : ℚ) /
          (((k + 1 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ)) * Polynomial.aeval (0 : ℚ)
            (Polynomial.genocchi (2 * k + 2)) ≠
        2 * ((1 + 2 : ℕ) : ℚ) * (0 : ℚ) ^ (1 + 1) /
            (((2 * 1 + 1 : ℕ) : ℚ) * ((2 * 1 + 2 : ℕ) : ℚ)) +
          2 * ((1 + 2 : ℕ) : ℚ) * ((0 : ℚ) - 1) ^ (1 + 1) /
            (((2 * 1 + 1 : ℕ) : ℚ) * ((2 * 1 + 2 : ℕ) : ℚ)) -
          Polynomial.aeval (0 : ℚ) (Polynomial.genocchi (2 * 1 + 2)) /
            (((2 * 1 + 1 : ℕ) : ℚ) * ((2 * 1 + 2 : ℕ) : ℚ)) -
          Polynomial.aeval (0 : ℚ) (Polynomial.genocchi (2 * 1 + 2)) /
            (((2 * 1 + 1 : ℕ) : ℚ) * ((2 * 1 + 2 : ℕ) : ℚ))) := by
  have hev := aeval_genocchi_sum_choose_two_mul_even_div (F := ℚ) 0 1
  have h4 : Polynomial.aeval (0 : ℚ) (Polynomial.genocchi 4) = 1 := by
    rw [← eval_qGenocchiPoly_one_left, eval_zero_qGenocchiPoly, qGenocchiNumber_one_left_rat]
    norm_num [genocchiNumber_four]
  have hev_val : ∑ k ∈ Finset.range 2, ((2 * 1 : ℕ).choose (2 * k) : ℚ) /
      (((k + 1 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ)) *
        Polynomial.aeval (0 : ℚ) (Polynomial.genocchi (2 * k + 2)) = -5 / 6 := by
    rw [hev]; norm_num [h4]
  have hq1 : ∑ k ∈ Finset.range 2, ((2 * 1 : ℕ).choose (2 * k) : ℚ) /
      (((k + 1 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ)) *
        (qGenocchiPoly (1 : ℚ) (2 * k + 2)).eval 0 = -5 / 6 := by
    simpa only [eval_qGenocchiPoly_one_left] using hev_val
  have hq4 : (qGenocchiPoly (1 : ℚ) (2 * 1 + 2)).eval 0 = 1 := by
    simpa only [eval_qGenocchiPoly_one_left] using h4
  refine ⟨?_, ?_⟩
  · rw [hq1, hq4]; norm_num
  · rw [hev_val, h4]; norm_num

private lemma eq_112_thm_6_missing_inv_q_of_charZero {F : Type*} [Field F] [CharZero F] :
    ∑ k ∈ Finset.range 1, ((2 * 0 : ℕ).choose (2 * k) : F) /
        (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) *
        (qGenocchiPoly (4 : F) (2 * k + 2)).eval 1 ≠
      2 * ((0 + 2 : ℕ) : F) * (1 : F) ^ (0 + 1) /
          (((2 * 0 + 1 : ℕ) : F) * ((2 * 0 + 2 : ℕ) : F)) +
        2 * ((0 + 2 : ℕ) : F) * ((1 : F) - 1) ^ (0 + 1) /
          (((2 * 0 + 1 : ℕ) : F) * ((2 * 0 + 2 : ℕ) : F)) -
        (qGenocchiPoly (4 : F) (2 * 0 + 2)).eval 1 /
          ((4 : F) * ((2 * 0 + 1 : ℕ) : F) * ((2 * 0 + 2 : ℕ) : F)) -
        (4 : F) * (qGenocchiPoly (4 : F) (2 * 0 + 2)).eval 1 /
          (((2 * 0 + 1 : ℕ) : F) * ((2 * 0 + 2 : ℕ) : F)) := by
  have hg2 : (qGenocchiPoly (4 : F) 2).eval 1 = 4 / 25 := by
    rw [qGenocchiPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  rw [Finset.sum_range_one]
  norm_num [hg2]

/-- Counterexample isolating the omitted `1/q` factor in the even-index binomial sum at
`n = 0, q = 4, x = 1` (satisfying `‖(4 : ℚ_[3]) - 1‖ < 1`, where `n + 1 = 2n + 1 = 1`):
`4/25 ≠ 83/50` over both `ℚ` and `ℚ_[3]`. -/
theorem eq_112_thm_6_missing_inv_q_counterexample :
    ‖(4 : ℚ_[3]) - 1‖ < 1 ∧
      (∑ k ∈ Finset.range 1, ((2 * 0 : ℕ).choose (2 * k) : ℚ) /
          (((k + 1 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ)) *
          (qGenocchiPoly (4 : ℚ) (2 * k + 2)).eval 1 ≠
        2 * ((0 + 2 : ℕ) : ℚ) * (1 : ℚ) ^ (0 + 1) /
            (((2 * 0 + 1 : ℕ) : ℚ) * ((2 * 0 + 2 : ℕ) : ℚ)) +
          2 * ((0 + 2 : ℕ) : ℚ) * ((1 : ℚ) - 1) ^ (0 + 1) /
            (((2 * 0 + 1 : ℕ) : ℚ) * ((2 * 0 + 2 : ℕ) : ℚ)) -
          (qGenocchiPoly (4 : ℚ) (2 * 0 + 2)).eval 1 /
            ((4 : ℚ) * ((2 * 0 + 1 : ℕ) : ℚ) * ((2 * 0 + 2 : ℕ) : ℚ)) -
          (4 : ℚ) * (qGenocchiPoly (4 : ℚ) (2 * 0 + 2)).eval 1 /
            (((2 * 0 + 1 : ℕ) : ℚ) * ((2 * 0 + 2 : ℕ) : ℚ))) ∧
      (∑ k ∈ Finset.range 1, ((2 * 0 : ℕ).choose (2 * k) : ℚ_[3]) /
          (((k + 1 : ℕ) : ℚ_[3]) * ((2 * k + 1 : ℕ) : ℚ_[3])) *
          (qGenocchiPoly (4 : ℚ_[3]) (2 * k + 2)).eval 1 ≠
        2 * ((0 + 2 : ℕ) : ℚ_[3]) * (1 : ℚ_[3]) ^ (0 + 1) /
            (((2 * 0 + 1 : ℕ) : ℚ_[3]) * ((2 * 0 + 2 : ℕ) : ℚ_[3])) +
          2 * ((0 + 2 : ℕ) : ℚ_[3]) * ((1 : ℚ_[3]) - 1) ^ (0 + 1) /
            (((2 * 0 + 1 : ℕ) : ℚ_[3]) * ((2 * 0 + 2 : ℕ) : ℚ_[3])) -
          (qGenocchiPoly (4 : ℚ_[3]) (2 * 0 + 2)).eval 1 /
            ((4 : ℚ_[3]) * ((2 * 0 + 1 : ℕ) : ℚ_[3]) * ((2 * 0 + 2 : ℕ) : ℚ_[3])) -
          (4 : ℚ_[3]) * (qGenocchiPoly (4 : ℚ_[3]) (2 * 0 + 2)).eval 1 /
            (((2 * 0 + 1 : ℕ) : ℚ_[3]) * ((2 * 0 + 2 : ℕ) : ℚ_[3]))) := by
  have hq : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
    rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  exact ⟨hq, eq_112_thm_6_missing_inv_q_of_charZero, eq_112_thm_6_missing_inv_q_of_charZero⟩

private lemma thm_7_and_cor_3_of_charZero {F : Type*} [Field F] [CharZero F] :
    let lhs : F := ∑ k ∈ Finset.range 1, ((2 * 0 + 1 : ℕ).choose (2 * k) : F) /
      (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) *
        (qGenocchiPoly (4 : F) (2 * k + 2)).eval 0
    lhs = -16 / 25 ∧
      lhs ≠ (0 : F) ^ (2 * 0 + 2) / ((4 : F) * ((0 + 1 : ℕ) : F)) -
          ((0 : F) - 1) ^ (2 * 0 + 2) / ((0 + 1 : ℕ) : F) +
        (((4 : F) - 1) / (4 : F)) * (qGenocchiPoly (4 : F) (2 * 0 + 3)).eval 0 /
          (((2 * 0 + 3 : ℕ) : F) * ((2 * 0 + 2 : ℕ) : F)) ∧
      lhs ≠ (0 : F) ^ (2 * 0 + 2) / ((4 : F) * ((0 + 1 : ℕ) : F)) -
          ((0 : F) - 1) ^ (2 * 0 + 2) / ((0 + 1 : ℕ) : F) +
        (((4 : F) - 1) / (4 : F)) * (qGenocchiPoly (4 : F) (2 * 0 + 3)).eval 0 /
          (((2 * 0 + 3 : ℕ) : F) * ((0 + 1 : ℕ) : F)) ∧
      lhs ≠ 2 * (0 : F) ^ (2 * 0 + 2) / ((2 * 0 + 2 : ℕ) : F) -
        2 * ((0 : F) - 1) ^ (2 * 0 + 2) / ((2 * 0 + 2 : ℕ) : F) := by
  have hg2 : (qGenocchiPoly (4 : F) 2).eval 0 = -16 / 25 := by
    rw [eval_zero_qGenocchiPoly, qGenocchiNumber_two]; norm_num
  have hg3 : (qGenocchiPoly (4 : F) 3).eval 0 = 72 / 125 := by
    rw [eval_zero_qGenocchiPoly, qGenocchiNumber_succ]
    simp only [Nat.reduceEqDiff, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    norm_num [qGenocchiNumber_two]
  have hlhs : ∑ k ∈ Finset.range 1, ((2 * 0 + 1 : ℕ).choose (2 * k) : F) /
      (((k + 1 : ℕ) : F) * ((2 * k + 1 : ℕ) : F)) *
        (qGenocchiPoly (4 : F) (2 * k + 2)).eval 0 = -16 / 25 := by
    rw [Finset.sum_range_one]; norm_num [hg2]
  refine ⟨hlhs, ?_, ?_, ?_⟩
  · rw [hlhs, show 2 * 0 + 3 = 3 by rfl, hg3]; norm_num
  · rw [hlhs, show 2 * 0 + 3 = 3 by rfl, hg3]; norm_num
  · rw [hlhs]; norm_num

/-- Counterexamples at `n = 0, q = 4, x = 0` (satisfying `‖(4 : ℚ_[3]) - 1‖ < 1`) to the
odd-index binomial sum formulas using `(q - 1)/q`, denominator `(2n + 3)(n + 1)`, or unspecialized
$q$: over both `ℚ` and `ℚ_[3]`, the LHS is `-16/25`, while the three right-hand sides equal
`-116/125`, `-107/125`, and `-1`. -/
theorem thm_7_and_cor_3_counterexamples :
    ‖(4 : ℚ_[3]) - 1‖ < 1 ∧
      (let lhs : ℚ := ∑ k ∈ Finset.range 1, ((2 * 0 + 1 : ℕ).choose (2 * k) : ℚ) /
        (((k + 1 : ℕ) : ℚ) * ((2 * k + 1 : ℕ) : ℚ)) *
          (qGenocchiPoly (4 : ℚ) (2 * k + 2)).eval 0
      lhs = -16 / 25 ∧
        lhs ≠ (0 : ℚ) ^ (2 * 0 + 2) / ((4 : ℚ) * ((0 + 1 : ℕ) : ℚ)) -
            ((0 : ℚ) - 1) ^ (2 * 0 + 2) / ((0 + 1 : ℕ) : ℚ) +
          (((4 : ℚ) - 1) / (4 : ℚ)) * (qGenocchiPoly (4 : ℚ) (2 * 0 + 3)).eval 0 /
            (((2 * 0 + 3 : ℕ) : ℚ) * ((2 * 0 + 2 : ℕ) : ℚ)) ∧
        lhs ≠ (0 : ℚ) ^ (2 * 0 + 2) / ((4 : ℚ) * ((0 + 1 : ℕ) : ℚ)) -
            ((0 : ℚ) - 1) ^ (2 * 0 + 2) / ((0 + 1 : ℕ) : ℚ) +
          (((4 : ℚ) - 1) / (4 : ℚ)) * (qGenocchiPoly (4 : ℚ) (2 * 0 + 3)).eval 0 /
            (((2 * 0 + 3 : ℕ) : ℚ) * ((0 + 1 : ℕ) : ℚ)) ∧
        lhs ≠ 2 * (0 : ℚ) ^ (2 * 0 + 2) / ((2 * 0 + 2 : ℕ) : ℚ) -
          2 * ((0 : ℚ) - 1) ^ (2 * 0 + 2) / ((2 * 0 + 2 : ℕ) : ℚ)) ∧
      (let lhs : ℚ_[3] := ∑ k ∈ Finset.range 1, ((2 * 0 + 1 : ℕ).choose (2 * k) : ℚ_[3]) /
        (((k + 1 : ℕ) : ℚ_[3]) * ((2 * k + 1 : ℕ) : ℚ_[3])) *
          (qGenocchiPoly (4 : ℚ_[3]) (2 * k + 2)).eval 0
      lhs = -16 / 25 ∧
        lhs ≠ (0 : ℚ_[3]) ^ (2 * 0 + 2) / ((4 : ℚ_[3]) * ((0 + 1 : ℕ) : ℚ_[3])) -
            ((0 : ℚ_[3]) - 1) ^ (2 * 0 + 2) / ((0 + 1 : ℕ) : ℚ_[3]) +
          (((4 : ℚ_[3]) - 1) / (4 : ℚ_[3])) * (qGenocchiPoly (4 : ℚ_[3]) (2 * 0 + 3)).eval 0 /
            (((2 * 0 + 3 : ℕ) : ℚ_[3]) * ((2 * 0 + 2 : ℕ) : ℚ_[3])) ∧
        lhs ≠ (0 : ℚ_[3]) ^ (2 * 0 + 2) / ((4 : ℚ_[3]) * ((0 + 1 : ℕ) : ℚ_[3])) -
            ((0 : ℚ_[3]) - 1) ^ (2 * 0 + 2) / ((0 + 1 : ℕ) : ℚ_[3]) +
          (((4 : ℚ_[3]) - 1) / (4 : ℚ_[3])) * (qGenocchiPoly (4 : ℚ_[3]) (2 * 0 + 3)).eval 0 /
            (((2 * 0 + 3 : ℕ) : ℚ_[3]) * ((0 + 1 : ℕ) : ℚ_[3])) ∧
        lhs ≠ 2 * (0 : ℚ_[3]) ^ (2 * 0 + 2) / ((2 * 0 + 2 : ℕ) : ℚ_[3]) -
          2 * ((0 : ℚ_[3]) - 1) ^ (2 * 0 + 2) / ((2 * 0 + 2 : ℕ) : ℚ_[3])) := by
  have hq : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
    rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  exact ⟨hq, thm_7_and_cor_3_of_charZero, thm_7_and_cor_3_of_charZero⟩

end AlgebraicIdentitiesErrata

/-! ### 3. Hankel ray divergence, negative-real pole, and circle pole enclosure -/

section ComplexContourErrata

/-- Failure of Hankel ray integrability at `q = 1, x = 0, n = 0`: `2 / (exp(-u) + 1) → 2 ≠ 0`
as `u → ∞`. -/
theorem thm_9_ray_divergent_at_zero :
    ¬ IntegrableOn (fun u : ℝ ↦ hankelRayIntegrand 1 0 0 (-u)) (Ioi 1) :=
  not_integrableOn_hankelRayIntegrand_one_zero_zero 1

/-- Negative-real-axis pole witness at `q = -2` and `u = Real.log 2 ≥ 0`:
`(-2 : ℂ) * Complex.exp (-u) + 1 = 0`. -/
theorem thm_9_negative_ray_pole_at_neg_two :
    0 ≤ Real.log 2 ∧ (-2 : ℂ) * Complex.exp (-(Real.log 2 : ℂ)) + 1 = 0 := by
  refine ⟨Real.log_nonneg (by norm_num), ?_⟩
  rw [show -(Real.log 2 : ℂ) = ((-Real.log 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
    Real.exp_neg, Real.exp_log (by norm_num)]
  push_cast; norm_num

private lemma exp_add_one_eq_zero_closedBall_four {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 4)
    (heq : Complex.exp z + 1 = 0) :
    z = (Real.pi : ℂ) * Complex.I ∨ z = -((Real.pi : ℂ) * Complex.I) := by
  have hexp : Complex.exp z = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I]; exact eq_neg_of_add_eq_zero_left heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hz_eq : z = ((2 * k + 1 : ℤ) : ℂ) * Real.pi * Complex.I := by
    rw [hk]; push_cast; ring
  have hnorm : ‖z‖ = |(2 * k + 1 : ℝ)| * Real.pi := by
    rw [hz_eq, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    push_cast; rfl
  have hz4 : ‖z‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rcases eq_or_ne k 0 with rfl | hk0
  · left; rw [hz_eq]; simp
  · rcases eq_or_ne k (-1) with rfl | hk1
    · right; rw [hz_eq]; push_cast; ring
    · have hk_ge : (3 : ℝ) ≤ |(2 * k + 1 : ℝ)| := by
        have hk_int : (3 : ℤ) ≤ |2 * k + 1| := by
          rw [le_abs]
          rcases le_or_gt 1 k with h1 | h1
          · left; omega
          · right; omega
        exact_mod_cast hk_int
      have h9 : 9 < ‖z‖ := by
        rw [hnorm]; nlinarith [Real.pi_gt_three]
      linarith

/-- Circle pole-enclosure counterexample at `q = 1`, `x = 0`, `n = 0`, and radius `r = 4 > π`:
`C(0, 4)` encloses the simple poles `±π i` of `2 / (exp t + 1)`, so
`(0! / (2π i)) ∮_{C(0, 4)} F_1(0, t) / t dt = -4 ≠ 0 = G_{0,1}(0)`. -/
theorem thm_9_circleIntegral_pole_enclosure :
    ((0 : ℕ).factorial : ℂ) / (2 * Real.pi * Complex.I) *
        (∮ t in C(0, 4), qGenocchiGenKernel 1 0 t / t ^ (0 + 1)) = -4 ∧
      ((0 : ℕ).factorial : ℂ) / (2 * Real.pi * Complex.I) *
        (∮ t in C(0, 4), qGenocchiGenKernel 1 0 t / t ^ (0 + 1)) ≠
        (qGenocchiPoly 1 0).eval 0 := by
  set c₁ : ℂ := (Real.pi : ℂ) * Complex.I
  set c₂ : ℂ := -((Real.pi : ℂ) * Complex.I)
  have hc₁_mem : c₁ ∈ Metric.ball (0 : ℂ) 4 := by
    simpa [c₁, Metric.mem_ball, dist_zero_right] using Real.pi_lt_four
  have hc₂_mem : c₂ ∈ Metric.ball (0 : ℂ) 4 := by
    simpa [c₂, Metric.mem_ball, dist_zero_right] using Real.pi_lt_four
  have hc₁_ne_c₂ : c₁ - c₂ ≠ 0 := by
    rw [show c₁ - c₂ = 2 * (Real.pi : ℂ) * Complex.I by simp [c₁, c₂]; ring]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  let φ₁ : ℂ → ℂ := fun w ↦ (dslope Complex.exp c₁ w)⁻¹
  let φ₂ : ℂ → ℂ := fun w ↦ (dslope Complex.exp c₂ w)⁻¹
  let h₁ : ℂ → ℂ := fun w ↦ 2 * dslope φ₁ c₁ w
  let h₂ : ℂ → ℂ := fun w ↦ 2 * dslope φ₂ c₂ w
  let g : ℂ → ℂ := fun z ↦
    if z = c₁ then h₁ c₁ + 2 / (c₁ - c₂)
    else if z = c₂ then h₂ c₂ + 2 / (c₂ - c₁)
    else 2 / (Complex.exp z + 1) + 2 / (z - c₁) + 2 / (z - c₂)
  have hd_h₁ : ContinuousAt h₁ c₁ := by
    have ha : AnalyticAt ℂ (dslope Complex.exp c₁) c₁ :=
      (Complex.differentiable_exp.analyticAt c₁).dslope c₁
    have hval : dslope Complex.exp c₁ c₁ = -1 := by
      rw [dslope_same, Complex.deriv_exp]; simp [c₁]
    have hdiff : DifferentiableAt ℂ φ₁ c₁ :=
      ha.differentiableAt.inv (by rw [hval]; norm_num)
    exact continuous_const.continuousAt.mul (continuousAt_dslope_same.mpr hdiff)
  have hd_h₂ : ContinuousAt h₂ c₂ := by
    have ha : AnalyticAt ℂ (dslope Complex.exp c₂) c₂ :=
      (Complex.differentiable_exp.analyticAt c₂).dslope c₂
    have hval : dslope Complex.exp c₂ c₂ = -1 := by
      rw [dslope_same, Complex.deriv_exp, show c₂ = -c₁ from rfl, Complex.exp_neg]
      simp [c₁, Complex.exp_pi_mul_I]
    have hdiff : DifferentiableAt ℂ φ₂ c₂ :=
      ha.differentiableAt.inv (by rw [hval]; norm_num)
    exact continuous_const.continuousAt.mul (continuousAt_dslope_same.mpr hdiff)
  have hg_eq_h₁ : ∀ z ∈ Metric.ball c₁ (4 - Real.pi), g z = h₁ z + 2 / (z - c₂) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 4 := by
      have h1 : ‖z - c₁‖ < 4 - Real.pi := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 : ‖c₁‖ = Real.pi := by simp [c₁, abs_of_pos Real.pi_pos]
      have htri : ‖z‖ ≤ ‖z - c₁‖ + ‖c₁‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - c₁) c₁
      simpa [Metric.mem_ball, dist_zero_right] using htri.trans_lt (by linarith)
    have hzc₂ : z ≠ c₂ := by
      intro heq; subst heq
      have h1 : ‖c₂ - c₁‖ < 4 - Real.pi := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 : ‖c₂ - c₁‖ = 2 * Real.pi := by
        rw [show c₂ - c₁ = (-(2 * Real.pi) : ℝ) * Complex.I by simp [c₁, c₂]; ring, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
      linarith [Real.pi_gt_three]
    by_cases hzc₁ : z = c₁
    · subst hzc₁; simp [g]
    · have hexp_ne : Complex.exp z + 1 ≠ 0 := by
        intro h0
        rcases exp_add_one_eq_zero_closedBall_four (Metric.ball_subset_closedBall hz_ball) h0 with
          heq | heq
        · exact hzc₁ heq
        · exact hzc₂ heq
      have hexp_c₁ : Complex.exp c₁ = -1 := by simp [c₁]
      have hφ₁ : φ₁ z = (z - c₁) / (Complex.exp z + 1) := by
        simp only [φ₁, dslope_of_ne _ hzc₁, slope_def_field, hexp_c₁, sub_neg_eq_add, inv_div]
      have hφ₁c₁ : φ₁ c₁ = -1 := by
        simp only [φ₁, dslope_same, Complex.deriv_exp, hexp_c₁, inv_neg, inv_one]
      have hh₁ : h₁ z = 2 / (Complex.exp z + 1) + 2 / (z - c₁) := by
        simp only [h₁, dslope_of_ne _ hzc₁, slope_def_field, hφ₁, hφ₁c₁, sub_neg_eq_add]
        field_simp [sub_ne_zero.mpr hzc₁, hexp_ne]
      simp only [g, ite_eq_right hzc₁, ite_eq_right hzc₂, hh₁]
  have hg_eq_h₂ : ∀ z ∈ Metric.ball c₂ (4 - Real.pi), g z = h₂ z + 2 / (z - c₁) := by
    intro z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 4 := by
      have h1 : ‖z - c₂‖ < 4 - Real.pi := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 : ‖c₂‖ = Real.pi := by simp [c₂, abs_of_pos Real.pi_pos]
      have htri : ‖z‖ ≤ ‖z - c₂‖ + ‖c₂‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - c₂) c₂
      simpa [Metric.mem_ball, dist_zero_right] using htri.trans_lt (by linarith)
    have hzc₁ : z ≠ c₁ := by
      intro heq; subst heq
      have h1 : ‖c₁ - c₂‖ < 4 - Real.pi := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 : ‖c₁ - c₂‖ = 2 * Real.pi := by
        rw [show c₁ - c₂ = (2 * Real.pi : ℝ) * Complex.I by simp [c₁, c₂]; ring, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos zero_lt_two Real.pi_pos)]
      linarith [Real.pi_gt_three]
    by_cases hzc₂ : z = c₂
    · subst hzc₂; simp [g, hzc₁]
    · have hexp_ne : Complex.exp z + 1 ≠ 0 := by
        intro h0
        rcases exp_add_one_eq_zero_closedBall_four (Metric.ball_subset_closedBall hz_ball) h0 with
          heq | heq
        · exact hzc₁ heq
        · exact hzc₂ heq
      have hexp_c₂ : Complex.exp c₂ = -1 := by
        rw [show c₂ = -c₁ from rfl, Complex.exp_neg]; simp [c₁, Complex.exp_pi_mul_I]
      have hφ₂ : φ₂ z = (z - c₂) / (Complex.exp z + 1) := by
        simp only [φ₂, dslope_of_ne _ hzc₂, slope_def_field, hexp_c₂, sub_neg_eq_add, inv_div]
      have hφ₂c₂ : φ₂ c₂ = -1 := by
        simp only [φ₂, dslope_same, Complex.deriv_exp, hexp_c₂, inv_neg, inv_one]
      have hh₂ : h₂ z = 2 / (Complex.exp z + 1) + 2 / (z - c₂) := by
        simp only [h₂, dslope_of_ne _ hzc₂, slope_def_field, hφ₂, hφ₂c₂, sub_neg_eq_add]
        field_simp [sub_ne_zero.mpr hzc₂, hexp_ne]
      simp only [g, ite_eq_right hzc₁, ite_eq_right hzc₂, hh₂]; ring
  have hg_diff_off : ∀ z ∈ Metric.closedBall (0 : ℂ) 4 \ ({c₁, c₂} : Set ℂ),
      DifferentiableAt ℂ g z := by
    intro z ⟨hz, hnot⟩
    have hzc₁ : z ≠ c₁ := fun h ↦ hnot (by simp [h])
    have hzc₂ : z ≠ c₂ := fun h ↦ hnot (by simp [h])
    have hexp_ne : Complex.exp z + 1 ≠ 0 := fun h0 ↦ by
      rcases exp_add_one_eq_zero_closedBall_four hz h0 with heq | heq
      · exact hzc₁ heq
      · exact hzc₂ heq
    let U : Set ℂ := {w : ℂ | Complex.exp w + 1 ≠ 0 ∧ w ≠ c₁ ∧ w ≠ c₂}
    have hU_open : IsOpen U :=
      (isOpen_ne.preimage (Complex.continuous_exp.add continuous_const)).inter
        (isOpen_ne.inter isOpen_ne)
    have hU_mem : U ∈ 𝓝 z := hU_open.mem_nhds ⟨hexp_ne, hzc₁, hzc₂⟩
    have hdiff : DifferentiableAt ℂ
        (fun w : ℂ ↦ 2 / (Complex.exp w + 1) + 2 / (w - c₁) + 2 / (w - c₂)) z :=
      (((differentiableAt_const 2).div (Complex.differentiableAt_exp.add (differentiableAt_const 1))
        hexp_ne).add ((differentiableAt_const 2).div
          (differentiableAt_id.sub (differentiableAt_const c₁)) (sub_ne_zero.mpr hzc₁))).add
        ((differentiableAt_const 2).div (differentiableAt_id.sub (differentiableAt_const c₂))
        (sub_ne_zero.mpr hzc₂))
    refine hdiff.congr_of_eventuallyEq (Filter.eventually_of_mem hU_mem fun w hw ↦ ?_)
    simp only [g, ite_eq_right hw.2.1, ite_eq_right hw.2.2]
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 4) := by
    intro z hz
    by_cases hzc₁ : z = c₁
    · subst hzc₁
      have hnb := Metric.ball_mem_nhds c₁ (sub_pos.mpr Real.pi_lt_four)
      have hc_loc : ContinuousAt (fun w ↦ h₁ w + 2 / (w - c₂)) c₁ :=
        hd_h₁.add ((continuousAt_const).div (continuousAt_id.sub continuousAt_const) hc₁_ne_c₂)
      exact (hc_loc.congr (Filter.eventually_of_mem hnb fun w hw ↦
        (hg_eq_h₁ w hw).symm)).continuousWithinAt
    · by_cases hzc₂ : z = c₂
      · subst hzc₂
        have hnb := Metric.ball_mem_nhds c₂ (sub_pos.mpr Real.pi_lt_four)
        have hc_loc : ContinuousAt (fun w ↦ h₂ w + 2 / (w - c₁)) c₂ :=
          hd_h₂.add ((continuousAt_const).div (continuousAt_id.sub continuousAt_const)
            (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hc₁_ne_c₂))))
        exact (hc_loc.congr (Filter.eventually_of_mem hnb fun w hw ↦
          (hg_eq_h₂ w hw).symm)).continuousWithinAt
      · exact (hg_diff_off z ⟨hz, by simp [hzc₁, hzc₂]⟩).continuousAt.continuousWithinAt
  have hg_zero : (∮ z in C(0, 4), g z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
      (({c₁, c₂} : Set ℂ).toFinite.countable) hg_cont fun z hz ↦
      hg_diff_off z ⟨Metric.ball_subset_closedBall hz.1, hz.2⟩
  have hsphere_ne : ∀ z ∈ Metric.sphere (0 : ℂ) 4,
      z ≠ 0 ∧ z ≠ c₁ ∧ z ≠ c₂ ∧ Complex.exp z + 1 ≠ 0 := by
    intro z hz
    have hzn : ‖z‖ = 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hzc₁ : z ≠ c₁ := fun h ↦ by
      have : ‖c₁‖ = Real.pi := by simp [c₁, abs_of_pos Real.pi_pos]
      linarith [Real.pi_lt_four, h ▸ hzn]
    have hzc₂ : z ≠ c₂ := fun h ↦ by
      have : ‖c₂‖ = Real.pi := by simp [c₂, abs_of_pos Real.pi_pos]
      linarith [Real.pi_lt_four, h ▸ hzn]
    have hexp : Complex.exp z + 1 ≠ 0 := fun h0 ↦ by
      rcases exp_add_one_eq_zero_closedBall_four (Metric.sphere_subset_closedBall hz) h0 with
        heq | heq
      · exact hzc₁ heq
      · exact hzc₂ heq
    exact ⟨norm_ne_zero_iff.mp (by linarith), hzc₁, hzc₂, hexp⟩
  have hker_eq : Set.EqOn (fun z ↦ qGenocchiGenKernel 1 0 z / z ^ (0 + 1))
      (fun z ↦ 2 / (Complex.exp z + 1)) (Metric.sphere (0 : ℂ) 4) := by
    intro z hz
    dsimp only
    have hz0 := (hsphere_ne z hz).1
    rw [qGenocchiGenKernel_zero_left, zero_add, pow_one, one_mul]
    field_simp [hz0]
  have hc_ker : ContinuousOn (fun z : ℂ ↦ 2 / (Complex.exp z + 1)) (Metric.sphere (0 : ℂ) 4) :=
    continuousOn_const.div (Complex.continuous_exp.continuousOn.add continuousOn_const)
      fun z hz ↦ (hsphere_ne z hz).2.2.2
  have hc₁_int : ContinuousOn (fun z : ℂ ↦ 2 * (z - c₁)⁻¹) (Metric.sphere (0 : ℂ) 4) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
      sub_ne_zero.mpr (hsphere_ne z hz).2.1)
  have hc₂_int : ContinuousOn (fun z : ℂ ↦ 2 * (z - c₂)⁻¹) (Metric.sphere (0 : ℂ) 4) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦
      sub_ne_zero.mpr (hsphere_ne z hz).2.2.1)
  have hi_ker : CircleIntegrable (fun z : ℂ ↦ 2 / (Complex.exp z + 1)) 0 4 :=
    hc_ker.circleIntegrable (by norm_num)
  have hi₁ : CircleIntegrable (fun z : ℂ ↦ 2 * (z - c₁)⁻¹) 0 4 :=
    hc₁_int.circleIntegrable (by norm_num)
  have hi₂ : CircleIntegrable (fun z : ℂ ↦ 2 * (z - c₂)⁻¹) 0 4 :=
    hc₂_int.circleIntegrable (by norm_num)
  have hg_sph : Set.EqOn g
      (fun z ↦ (2 / (Complex.exp z + 1) + 2 * (z - c₁)⁻¹) + 2 * (z - c₂)⁻¹)
      (Metric.sphere (0 : ℂ) 4) := by
    intro z hz
    obtain ⟨_, hzc₁, hzc₂, _⟩ := hsphere_ne z hz
    simp only [g, ite_eq_right hzc₁, ite_eq_right hzc₂, div_eq_mul_inv]
  have hsum_eq : (∮ z in C(0, 4), 2 / (Complex.exp z + 1)) +
      (∮ z in C(0, 4), 2 * (z - c₁)⁻¹) + (∮ z in C(0, 4), 2 * (z - c₂)⁻¹) = 0 := by
    have hadd₁ : (∮ z in C(0, 4), 2 / (Complex.exp z + 1)) +
        (∮ z in C(0, 4), 2 * (z - c₁)⁻¹) =
        ∮ z in C(0, 4), (2 / (Complex.exp z + 1) + 2 * (z - c₁)⁻¹) :=
      (circleIntegral.integral_add hi_ker hi₁).symm
    have hadd₂ : (∮ z in C(0, 4), (2 / (Complex.exp z + 1) + 2 * (z - c₁)⁻¹)) +
        (∮ z in C(0, 4), 2 * (z - c₂)⁻¹) =
        ∮ z in C(0, 4), ((2 / (Complex.exp z + 1) + 2 * (z - c₁)⁻¹) + 2 * (z - c₂)⁻¹) :=
      (circleIntegral.integral_add (hi_ker.add hi₁) hi₂).symm
    rw [hadd₁, hadd₂, ← circleIntegral.integral_congr (by norm_num) hg_sph, hg_zero]
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hc₁_mem,
    circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hc₂_mem]
    at hsum_eq
  have hker_int : (∮ z in C(0, 4), qGenocchiGenKernel 1 0 z / z ^ (0 + 1)) =
      -4 * (2 * Real.pi * Complex.I) := by
    rw [circleIntegral.integral_congr (by norm_num) hker_eq]
    linear_combination hsum_eq
  have hval : ((0 : ℕ).factorial : ℂ) / (2 * Real.pi * Complex.I) *
      (∮ t in C(0, 4), qGenocchiGenKernel 1 0 t / t ^ (0 + 1)) = -4 := by
    rw [hker_int, Nat.factorial_zero, Nat.cast_one]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    field_simp [h2piI]
  refine ⟨hval, ?_⟩
  rw [hval, qGenocchiPoly_zero, Polynomial.eval_zero]
  norm_num

end ComplexContourErrata

/-! ### 4. Distribution, Eq. `(118)`, and Eqs. `(119)`–`(120)` counterexamples -/

section DistributionAndZetaErrata

/-- Rational counterexample to the unconditioned multiplication law for even modulus `d = 2` (at
`q = 1, n = 2, x = 0`, where `q^d = q = 1`): `-1 ≠ -2`. -/
theorem distribution_even_modulus_counterexample_rat :
    (qGenocchiPoly (1 : ℚ) 2).eval ((2 : ℚ) * 0) ≠
      (2 : ℚ) ^ (2 - 1) * ∑ a ∈ Finset.range 2,
        (-1 : ℚ) ^ a * (1 : ℚ) ^ a * (qGenocchiPoly (1 : ℚ) 2).eval (0 + (a : ℚ) / 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one, qGenocchiPoly_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  norm_num

/-- Rational counterexample to the unscaled multiplication law for odd `d = 3` using `q = 2`
instead of `q^3 = 8` (at `n = 2, x = 0`): `-8/9 ≠ 0`. -/
theorem distribution_unscaled_q_counterexample_rat :
    (qGenocchiPoly (2 : ℚ) 2).eval ((3 : ℚ) * 0) ≠
      (3 : ℚ) ^ (2 - 1) * ∑ a ∈ Finset.range 3,
        (-1 : ℚ) ^ a * (2 : ℚ) ^ a * (qGenocchiPoly (2 : ℚ) 2).eval (0 + (a : ℚ) / 3) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, qGenocchiPoly_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  norm_num

/-- $p$-adic counterexample to the unconditioned distribution formula for even modulus `d = 2` in
`ℚ_[3]` (`q = 1, n = 1, x = 0`): `-1/2 ≠ -1`. -/
theorem distribution_padic_even_counterexample :
    ∃ hq : ‖(1 : ℚ_[3]) - 1‖ < 1,
      PadicInt.fermionicIntegral 3 (by decide) (K := ℚ_[3])
          ⟨fun y : ℤ_[3] ↦ PadicInt.padicQPow 3 (1 : ℚ_[3]) hq y *
              ((0 : ℚ_[3]) + TauCeti.padicIntAlgebraMap 3 ℚ_[3] y) ^ 1, by fun_prop⟩ ≠
        (2 : ℚ_[3]) ^ 1 * ∑ a ∈ Finset.range 2, (-1 : ℚ_[3]) ^ a * (1 : ℚ_[3]) ^ a *
          ((qGenocchiPoly (1 : ℚ_[3]) (1 + 1)).eval (((0 : ℚ_[3]) + (a : ℚ_[3])) / (2 : ℚ_[3])) /
            ((1 + 1 : ℕ) : ℚ_[3])) := by
  have hq : ‖(1 : ℚ_[3]) - 1‖ < 1 := by simp
  refine ⟨hq, ?_⟩
  have hL := eq_108_qGenocchiPoly_succ (p := 3) (by decide) hq (0 : ℚ_[3]) 1
  have hL' : PadicInt.fermionicIntegral 3 (by decide) (K := ℚ_[3])
      ⟨fun y : ℤ_[3] ↦ PadicInt.padicQPow 3 (1 : ℚ_[3]) hq y *
          ((0 : ℚ_[3]) + TauCeti.padicIntAlgebraMap 3 ℚ_[3] y) ^ 1, by fun_prop⟩ = -1 / 2 := by
    have h2 : (qGenocchiPoly (1 : ℚ_[3]) (1 + 1)).eval 0 = -1 := by
      rw [show 1 + 1 = 2 by rfl, qGenocchiPoly_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      norm_num
    rw [h2] at hL
    have htwo : ((1 + 1 : ℕ) : ℚ_[3]) = 2 := by norm_num
    rw [htwo] at hL
    linear_combination (2 : ℚ_[3])⁻¹ * hL
  rw [hL', Finset.sum_range_succ, Finset.sum_range_one, show 1 + 1 = 2 by rfl, qGenocchiPoly_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  norm_num

/-- $p$-adic counterexample to the unscaled distribution formula for odd `d = 3` using `q = 4`
instead of `q^3 = 64` in `ℚ_[3]` (`n = 1, x = 0`): `-8/25 ≠ -32/25`. -/
theorem distribution_padic_unscaled_q_counterexample :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      PadicInt.fermionicIntegral 3 (by decide) (K := ℚ_[3])
          ⟨fun y : ℤ_[3] ↦ PadicInt.padicQPow 3 (4 : ℚ_[3]) hq y *
              ((0 : ℚ_[3]) + TauCeti.padicIntAlgebraMap 3 ℚ_[3] y) ^ 1, by fun_prop⟩ ≠
        (3 : ℚ_[3]) ^ 1 * ∑ a ∈ Finset.range 3, (-1 : ℚ_[3]) ^ a * (4 : ℚ_[3]) ^ a *
          ((qGenocchiPoly (4 : ℚ_[3]) (1 + 1)).eval (((0 : ℚ_[3]) + (a : ℚ_[3])) / (3 : ℚ_[3])) /
            ((1 + 1 : ℕ) : ℚ_[3])) := by
  have hq : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
    rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num
  refine ⟨hq, ?_⟩
  have hL := eq_108_qGenocchiPoly_succ (p := 3) (by decide) hq (0 : ℚ_[3]) 1
  have hL' : PadicInt.fermionicIntegral 3 (by decide) (K := ℚ_[3])
      ⟨fun y : ℤ_[3] ↦ PadicInt.padicQPow 3 (4 : ℚ_[3]) hq y *
          ((0 : ℚ_[3]) + TauCeti.padicIntAlgebraMap 3 ℚ_[3] y) ^ 1, by fun_prop⟩ = -8 / 25 := by
    have h2 : (qGenocchiPoly (4 : ℚ_[3]) (1 + 1)).eval 0 = -16 / 25 := by
      rw [show 1 + 1 = 2 by rfl, qGenocchiPoly_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      norm_num
    rw [h2] at hL
    have htwo : ((1 + 1 : ℕ) : ℚ_[3]) = 2 := by norm_num
    rw [htwo] at hL
    linear_combination (2 : ℚ_[3])⁻¹ * hL
  rw [hL', Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    show 1 + 1 = 2 by rfl, qGenocchiPoly_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  norm_num

/-- Counterexample at `q = 1 / 2` to the unshifted alternating coefficient series with prefactor
`[2]_q` and starting index `n = 1`: for `m = 0, x = 0` (`4/3 ≠ -1/2`) and `m = 1, x = 1`
(`8/9 ≠ -1/3`). -/
theorem eq_118_printed_counterexamples :
    (qGenocchiPoly (1 / 2 : ℂ) (0 + 1)).eval 0 / ((0 + 1 : ℕ) : ℂ) ≠
        QAnalogue.qInt (1 / 2 : ℂ) 2 *
          ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ 0 ∧
      (qGenocchiPoly (1 / 2 : ℂ) (1 + 1)).eval 1 / ((1 + 1 : ℕ) : ℂ) ≠
        QAnalogue.qInt (1 / 2 : ℂ) 2 *
          ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ 1 := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have h0_rep := eq_118_tsum_qGenocchiPoly hq 0 0
  have h0_sum : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n * ((n : ℂ) + 0) ^ 0) := by
    have hs := summable_two_mul_neg_one_pow_mul_q_pow_mul_add_pow hq 0 0
    exact (hs.mul_left (2 : ℂ)⁻¹).congr fun n ↦ by ring
  rw [h0_sum.tsum_eq_zero_add] at h0_rep
  simp only [pow_zero, mul_one, zero_add, Nat.cast_zero, qGenocchiPoly_one,
    Polynomial.eval_C] at h0_rep
  have hsum0 : (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ 0) =
      -1 / 3 := by
    have h0' : 2 * (1 + ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1)) = 4 / 3 := by
      simpa only [pow_zero, mul_one] using h0_rep.trans (by norm_num)
    simp only [pow_zero, mul_one]
    linear_combination (2 : ℂ)⁻¹ * h0'
  have h1_rep := eq_118_tsum_qGenocchiPoly hq 0 1
  have h1_sum : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n * ((n : ℂ) + 0) ^ 1) := by
    have hs := summable_two_mul_neg_one_pow_mul_q_pow_mul_add_pow hq 0 1
    exact (hs.mul_left (2 : ℂ)⁻¹).congr fun n ↦ by ring
  rw [h1_sum.tsum_eq_zero_add] at h1_rep
  simp only [pow_zero, pow_one, mul_one, zero_add, Nat.cast_zero, mul_zero] at h1_rep
  have h2_0 : (qGenocchiPoly (1 / 2 : ℂ) 2).eval 0 = -8 / 9 := by
    rw [qGenocchiPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  have hsum1 : (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ 1) =
      -2 / 9 := by
    rw [show 1 + 1 = 2 by rfl, h2_0] at h1_rep
    have h1' : 2 * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) =
        -4 / 9 := by
      simpa only [pow_one, add_zero] using h1_rep.trans (by norm_num)
    simp only [pow_one]
    linear_combination (2 : ℂ)⁻¹ * h1'
  have h2_1 : (qGenocchiPoly (1 / 2 : ℂ) 2).eval 1 = 16 / 9 := by
    rw [qGenocchiPoly_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one, hsum0, zero_add, qGenocchiPoly_one,
      Polynomial.eval_C]
    norm_num
  · rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one, hsum1, show 1 + 1 = 2 by rfl, h2_1]
    norm_num

/-- Divergence of the unshifted alternating series outside the open unit disc at `q = 1`: the
general term has norm `1 ↛ 0`. -/
theorem eq_118_divergent_outside_unit_disk :
    ¬ Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * (1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ 0) := by
  intro hsum
  have ht := hsum.tendsto_atTop_zero.norm
  have hconst : (fun k : ℕ ↦ ‖(-1 : ℂ) ^ (k + 1) * (1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) ^ 0‖) =
      fun _ ↦ (1 : ℝ) := by
    ext k; simp
  rw [hconst, norm_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique (f := fun _ : ℕ ↦ (1 : ℝ)) tendsto_const_nhds ht)

/-- Divergence of the unshifted `n = 0` integral and missing `1 / Γ(s)` factor at `s = 3`
(`Re(s) > 1`): the `n = 0` integrand `t^2` is not integrable on `(0, ∞)`, and the `n = 1`
integral equals `Γ(3) = 2 ≠ 1 = 1 / 1^3`. -/
theorem eq_119_errata_counterexamples :
    ¬ IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) - 1) * (Real.exp (-(0 * t)) : ℂ)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((3 : ℂ) - 1) * (Real.exp (-(1 * t)) : ℂ)) = Complex.Gamma 3 ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((3 : ℂ) - 1) * (Real.exp (-(1 * t)) : ℂ)) ≠
        1 / ((1 : ℂ) ^ (3 : ℂ)) := by
  have hdiv : ¬ IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) - 1) * (Real.exp (-(0 * t)) : ℂ))
      (Ioi 0) := by
    intro hint
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 1) := by
      refine (hint.mono_set (Ioi_subset_Ioi zero_le_one)).norm.mono'
          aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      rw [zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one, norm_one,
        show (3 : ℂ) - 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
      exact one_le_pow₀ ht1.le
    simp at hconst
  have hgam : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((3 : ℂ) - 1) * (Real.exp (-(1 * t)) : ℂ)) =
      Complex.Gamma 3 := by
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (3 : ℂ)) (r := (1 : ℝ))
      (by norm_num) zero_lt_one
    simp only [Complex.ofReal_one, one_div, inv_one, one_cpow, one_mul] at h
    have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) - 1) * (Real.exp (-(1 * t)) : ℂ))
        (fun t : ℝ ↦ (t : ℂ) ^ ((3 : ℂ) - 1) * Complex.exp (-(t : ℂ))) (Ioi 0) := by
      intro t _
      dsimp only
      rw [one_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, h]
  have hgam3 : Complex.Gamma 3 = 2 := by
    rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num
  refine ⟨hdiv, hgam, ?_⟩
  rw [hgam, hgam3]
  norm_num

/-- Counterexamples to the unshifted `n ≥ 1` series at `q = 1 / 2, x = 1` (disagreeing with
`qHurwitzZeta` at `s = 0` (`-2/3 ≠ 4/3`) and `s = -1` (`-4/9 ≠ 8/9`)) and divergence at `q = 2,
s = 2`. -/
theorem eq_120_errata_counterexamples :
    (2 * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ (0 : ℂ) ≠
        qHurwitzZeta 0 1 (1 / 2 : ℂ)) ∧
      (2 * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) ^ (-1 : ℂ) ≠
        qHurwitzZeta (-1) 1 (1 / 2 : ℂ)) ∧
      ¬ Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (k + 1) /
        ((k + 1 : ℕ) : ℂ) ^ (2 : ℂ)) := by
  have hq : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hs0 : (2 * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) /
      ((k + 1 : ℕ) : ℂ) ^ (0 : ℂ)) = -2 / 3 := by
    have h0_rep := eq_118_tsum_qGenocchiPoly hq 0 0
    have h0_sum : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n * ((n : ℂ) + 0) ^ 0) := by
      have hs := summable_two_mul_neg_one_pow_mul_q_pow_mul_add_pow hq 0 0
      exact (hs.mul_left (2 : ℂ)⁻¹).congr fun n ↦ by ring
    rw [h0_sum.tsum_eq_zero_add] at h0_rep
    simp only [pow_zero, mul_one, zero_add, Nat.cast_zero, qGenocchiPoly_one,
      Polynomial.eval_C] at h0_rep
    have h0' : 2 * (1 + ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1)) = 4 / 3 := by
      exact h0_rep.trans (by norm_num)
    simp only [Complex.cpow_zero, div_one]
    linear_combination h0'
  have hs1 : (2 * ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) /
      ((k + 1 : ℕ) : ℂ) ^ (-1 : ℂ)) = -4 / 9 := by
    have h1_rep := eq_118_tsum_qGenocchiPoly hq 0 1
    have h1_sum : Summable (fun n : ℕ ↦ (-1 : ℂ) ^ n * (1 / 2 : ℂ) ^ n * ((n : ℂ) + 0) ^ 1) := by
      have hs := summable_two_mul_neg_one_pow_mul_q_pow_mul_add_pow hq 0 1
      exact (hs.mul_left (2 : ℂ)⁻¹).congr fun n ↦ by ring
    rw [h1_sum.tsum_eq_zero_add] at h1_rep
    simp only [pow_zero, pow_one, mul_one, zero_add, Nat.cast_zero, mul_zero] at h1_rep
    have h2_0 : (qGenocchiPoly (1 / 2 : ℂ) 2).eval 0 = -8 / 9 := by
      rw [qGenocchiPoly_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      norm_num
    rw [show 1 + 1 = 2 by rfl, h2_0] at h1_rep
    have hterm : (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) /
        ((k + 1 : ℕ) : ℂ) ^ (-1 : ℂ)) =
        fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) := by
      ext k; rw [Complex.cpow_neg_one, div_inv_eq_mul]
    rw [hterm]
    simpa only [pow_one, add_zero] using h1_rep.trans (by norm_num)
  have hdiv : ¬ Summable (fun k : ℕ ↦ (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (k + 1) /
      ((k + 1 : ℕ) : ℂ) ^ (2 : ℂ)) := by
    intro hsum
    have ht := hsum.tendsto_atTop_zero.norm
    have hge1 : ∀ k : ℕ, 4 ≤ k → 1 ≤ ‖(-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (k + 1) /
        ((k + 1 : ℕ) : ℂ) ^ (2 : ℂ)‖ := by
      intro k hk
      have hpow : (k + 1 : ℕ) ^ 2 ≤ 2 ^ (k + 1) := by
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          have h1 : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
          exact h1.trans (by rw [pow_succ' 2 (m + 1)]; exact Nat.mul_le_mul_left 2 ih)
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
        Complex.norm_ofNat, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
        norm_pow, Complex.norm_natCast, one_le_div hpos]
      exact_mod_cast hpow
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    have hN := hN₀ (max N₀ 4) (le_max_left _ _)
    rw [Real.dist_eq, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN
    linarith [hge1 (max N₀ 4) (le_max_right _ _)]
  refine ⟨?_, ?_, hdiv⟩
  · rw [hs0, qHurwitzZeta_witness_complex.1]; norm_num
  · rw [hs1, qHurwitzZeta_witness_complex.2.1]; norm_num

end DistributionAndZetaErrata

end Papers.arxiv_1210_0847
