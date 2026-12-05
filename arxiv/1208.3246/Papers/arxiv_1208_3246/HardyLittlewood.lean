module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Lacruz, "Hardy-Littlewood
   inequalities for norms of positive operators on sequence spaces", arXiv:1208.3246,
   https://arxiv.org/abs/1208.3246. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1208_3246.Defs
public import Papers.arxiv_1208_3246.Duality
public import Papers.arxiv_1208_3246.Maurey
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Hardy-Littlewood Inequalities for Positive Operators (`arXiv:1208.3246`)

This module formalizes the main proofs of Miguel Lacruz, *Hardy-Littlewood inequalities for norms
of positive operators on sequence spaces* (`arXiv:1208.3246`), deriving Theorem 1
and Theorem 2 for positive matrix operators $A \in \mathcal{B}(\ell_p, \ell_q)$
with sharp constant $M = 1$ (and the improved $\ell_r$-norm bound when $r \le 2$) from Maurey's
factorization theorem (Theorem 3) and sequence-space duality.

## Main theorems

- `Papers.arxiv_1208_3246.hardy_positive_first`: first mixed $\ell_r(\ell_2)$ inequality of
  Theorem 1 for positive operators ($1 \le q \le 2 \le p \le \infty$, $q < p$) with $M = 1$.
- `Papers.arxiv_1208_3246.hardy_positive_second`: second mixed $\ell_r(\ell_2)$ inequality of
  Theorem 1 for positive operators via duality $A^* \in \mathcal{B}(\ell_{q^*}, \ell_{p^*})$.
- `Papers.arxiv_1208_3246.hardy_positive_eq_two`: boundary case $p = q = 2$ ($r = \infty$) of
  Theorem 1 for positive operators.
- `Papers.arxiv_1208_3246.hardy_positive`: combined Theorem 1 for positive operators with
  sharp constant $M = 1$.
- `Papers.arxiv_1208_3246.littlewood_positive_all_r`: unified $\ell_r$ inequality of Theorem 2
  for positive operators valid for all $1 \le q < p \le \infty$ (both $r \ge 2$ and $r \le 2$).
- `Papers.arxiv_1208_3246.littlewood_positive_eq`: boundary case $p = q$ ($r = \infty$) of
  Theorem 2 for positive operators.
- `Papers.arxiv_1208_3246.littlewood_positive_le_two_improved`: Theorem 2(ii) ($r \le 2$) with
  $M = 1$ and the improved comparison $\|a\|_s \le \|a\|_r \le \|A\|_{p,q}$.
- `Papers.arxiv_1208_3246.littlewood_positive`: combined Theorem 2 for positive operators.
- `Papers.arxiv_1208_3246.hardy_positive_sharp_one` and
  `Papers.arxiv_1208_3246.littlewood_positive_sharp_one`: sharpness of $M = 1$ and joint
  non-vacuity witnesses on infinite-dimensional positive operators.
-/

public section

open Filter TopologicalSpace Function Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_1208_3246

/-! ### 1. Exponent Helpers for Theorems 1 and 2 -/

private theorem one_le_of_isDiffExponent {p q r : ℝ≥0∞}
    [Fact (1 ≤ q)] (h : IsDiffExponent p q r) :
    1 ≤ r := by
  have hq : q⁻¹ ≤ 1 := by
    simpa using ENNReal.inv_le_inv.2 (Fact.out : (1 : ℝ≥0∞) ≤ q)
  have hr_inv : r⁻¹ ≤ 1 := by
    calc
      r⁻¹ ≤ r⁻¹ + p⁻¹ := le_self_add
      _ = q⁻¹ := (isDiffExponent_iff p q r).1 h
      _ ≤ 1 := hq
  simpa using ENNReal.inv_le_inv.2 hr_inv

private theorem conjExp_le_two {p : ℝ≥0∞} (h2p : 2 ≤ p) :
    conjExp p ≤ 2 := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) h2p).ne'
  have hinv_le : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 h2p
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hsum : (2 : ℝ≥0∞)⁻¹ + p⁻¹ ≤ 1 := by
    rw [← hhalf]
    exact add_le_add le_rfl hinv_le
  have hle : (2 : ℝ≥0∞)⁻¹ ≤ 1 - p⁻¹ :=
    ENNReal.le_sub_of_add_le_right (ENNReal.inv_ne_top.2 hp0) hsum
  rw [conjExp_def]
  have := ENNReal.inv_le_inv.2 hle
  simpa using this

private theorem two_le_conjExp {q : ℝ≥0∞} (hq2 : q ≤ 2) :
    2 ≤ conjExp q := by
  have hinv_ge : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.2 hq2
  have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hle : 1 - q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [tsub_le_iff_right, ← hhalf]
    exact add_le_add le_rfl hinv_ge
  rw [conjExp_def]
  have := ENNReal.inv_le_inv.2 hle
  simpa using this

private theorem conjExp_le_of_isDiffExponent {p q r : ℝ≥0∞}
    [Fact (1 ≤ q)] (h : IsDiffExponent p q r) :
    conjExp r ≤ p := by
  have hq : q⁻¹ ≤ 1 := by
    simpa using ENNReal.inv_le_inv.2 (Fact.out : (1 : ℝ≥0∞) ≤ q)
  have hr1 : 1 ≤ r := one_le_of_isDiffExponent h
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hr_add : r⁻¹ + p⁻¹ ≤ 1 := ((isDiffExponent_iff p q r).1 h).trans_le hq
  have hp_le : p⁻¹ ≤ 1 - r⁻¹ :=
    ENNReal.le_sub_of_add_le_left (ENNReal.inv_ne_top.2 hr0) hr_add
  rw [conjExp_def]
  have := ENNReal.inv_le_inv.2 hp_le
  simpa using this

private theorem holderConjugate_two : (2 : ℝ≥0∞).HolderConjugate 2 := by
  rw [ENNReal.holderConjugate_iff, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private theorem rpow_prod_le_of_le {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hsum : Summable (fun i => f i ^ r)) :
    Summable (fun i => f i ^ s) ∧
      (∑' i, f i ^ s) ^ (1 / s) ≤ (∑' i, f i ^ r) ^ (1 / r) := by
  have hs : 0 < s := hr.trans_le hrs
  set S : ℝ := (∑' i, f i ^ r) ^ (1 / r)
  have hS_nonneg : 0 ≤ S :=
    Real.rpow_nonneg (tsum_nonneg fun i => Real.rpow_nonneg (hf i) _) _
  have hSr : S ^ r = ∑' i, f i ^ r := by
    dsimp [S]
    rw [← Real.rpow_mul (tsum_nonneg fun i => Real.rpow_nonneg (hf i) _),
      one_div_mul_cancel hr.ne', Real.rpow_one]
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · have hsum0 : ∑' i, f i ^ r = 0 := by
      rw [← hSr, ← hS0, Real.zero_rpow hr.ne']
    have hfi0 : ∀ i, f i = 0 := fun i => by
      have hle : f i ^ r ≤ ∑' j, f j ^ r :=
        hsum.le_tsum i (fun j _ => Real.rpow_nonneg (hf j) _)
      have h0 : f i ^ r = 0 := le_antisymm (hle.trans_eq hsum0) (Real.rpow_nonneg (hf i) _)
      rcases (hf i).eq_or_lt with h | h
      · exact h.symm
      · exact absurd h0 (Real.rpow_pos_of_pos h r).ne'
    have hfs0 : (fun i => f i ^ s) = fun _ => 0 := by
      ext i
      simp [hfi0 i, Real.zero_rpow hs.ne']
    refine ⟨by rw [hfs0]; exact summable_zero, ?_⟩
    rw [hfs0, tsum_zero, Real.zero_rpow (one_div_pos.2 hs).ne']
    exact hS_nonneg
  · have hle_S : ∀ i, f i ≤ S := fun i => by
      have h1 : f i ^ r ≤ S ^ r := by
        rw [hSr]
        exact hsum.le_tsum i (fun j _ => Real.rpow_nonneg (hf j) _)
      exact (Real.rpow_le_rpow_iff (hf i) hS_pos.le hr).1 h1
    have hdiv_le : ∀ i, (f i / S) ^ s ≤ (f i / S) ^ r := fun i =>
      Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (hf i) hS_pos.le)
        ((div_le_one hS_pos).2 (hle_S i)) hr.le hrs
    have hpt : ∀ i, f i ^ s ≤ S ^ (s - r) * f i ^ r := fun i => by
      have h1 := hdiv_le i
      rw [Real.div_rpow (hf i) hS_pos.le, Real.div_rpow (hf i) hS_pos.le] at h1
      have hSs : 0 < S ^ s := Real.rpow_pos_of_pos hS_pos s
      have hSr_pos : 0 < S ^ r := Real.rpow_pos_of_pos hS_pos r
      rw [div_le_div_iff₀ hSs hSr_pos] at h1
      calc
        f i ^ s = f i ^ s * S ^ r / S ^ r := (mul_div_cancel_right₀ _ hSr_pos.ne').symm
        _ ≤ (f i ^ r * S ^ s) / S ^ r := div_le_div_of_nonneg_right h1 hSr_pos.le
        _ = (S ^ s / S ^ r) * f i ^ r := by ring
        _ = S ^ (s - r) * f i ^ r := by rw [← Real.rpow_sub hS_pos]
    have hsum_s : Summable (fun i => f i ^ s) :=
      Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hf i) _) hpt (hsum.mul_left _)
    refine ⟨hsum_s, ?_⟩
    have htsum_le : ∑' i, f i ^ s ≤ S ^ s := by
      calc
        ∑' i, f i ^ s ≤ ∑' i, S ^ (s - r) * f i ^ r :=
          hsum_s.tsum_le_tsum hpt (hsum.mul_left _)
        _ = S ^ (s - r) * ∑' i, f i ^ r := tsum_mul_left
        _ = S ^ (s - r) * S ^ r := by rw [hSr]
        _ = S ^ s := by rw [← Real.rpow_add hS_pos, sub_add_cancel]
    have hpow := Real.rpow_le_rpow (tsum_nonneg fun i => Real.rpow_nonneg (hf i) _)
      htsum_le (one_div_pos.2 hs).le
    rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hs.ne', Real.rpow_one] at hpow
    exact hpow

/-! ### 2. Theorem 1 for Positive Operators -/

/-- Given any Maurey factorization $A = \mathrm{diag}(d) B$ of a positive operator
$A \in \mathcal{B}(\ell_p, \ell_q)$ ($1 \le q \le 2 \le p \le \infty$, $q < p$,
$1/r = 1/q - 1/p$), the first mixed $\ell_r(\ell_2)$ norm of $(a_{j,k})$ is bounded by
$\|d\|_r \|B\|_{p,p}$, following lines 93–101 of `arXiv:1208.3246`. -/
theorem hardy_positive_first_of_factorization {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (h2p : 2 ≤ p) (hr_top : r ≠ ∞)
    (h : IsDiffExponent p q r) {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : IsPositiveOperator A) (F : MaureyFactorization h A) :
    (∀ j : ℕ, Summable (fun k : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ))) ∧
      Summable (fun j : ℕ => (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ∧
      (∑' j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ^ (1 / r.toReal) ≤
        ‖F.d‖ * ‖F.B‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two
  have hB_nn : HasNonnegEntries F.B := ((isPositiveOperator_iff F.B).1 F.B_pos).1
  have hr1 : 1 ≤ r := one_le_of_isDiffExponent h
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hinner : ∀ j : ℕ, Summable (fun k : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ)) := fun j => by
    have hB_row := summable_row_rpow (p := p) (t := 2) (t' := 2) h2p h2_top F.B_pos j
    rw [h2_toReal] at hB_row
    refine (hB_row.mul_left ((F.d j).re ^ (2 : ℝ))).congr fun k => ?_
    rw [((isPositiveOperator_iff A).1 hA).1.norm_matrixEntry, F.realMatrixEntry_eq,
      Real.mul_rpow (F.d_nonneg.re_nonneg j) (hB_nn.realMatrixEntry_nonneg j k)]
  have hrow_eq : ∀ j : ℕ,
      (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2) =
        ‖F.d j‖ ^ r.toReal *
          ((∑' k : ℕ, realMatrixEntry F.B j k ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ r.toReal := fun j => by
    have hsum_eq : ∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ) =
        (F.d j).re ^ (2 : ℝ) * ∑' k : ℕ, realMatrixEntry F.B j k ^ (2 : ℝ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [((isPositiveOperator_iff A).1 hA).1.norm_matrixEntry, F.realMatrixEntry_eq,
        Real.mul_rpow (F.d_nonneg.re_nonneg j) (hB_nn.realMatrixEntry_nonneg j k)]
    have hsumB_nn : 0 ≤ ∑' k : ℕ, realMatrixEntry F.B j k ^ (2 : ℝ) :=
      tsum_nonneg fun k => Real.rpow_nonneg (hB_nn.realMatrixEntry_nonneg j k) _
    rw [hsum_eq, Real.mul_rpow (Real.rpow_nonneg (F.d_nonneg.re_nonneg j) _) hsumB_nn,
      ← Real.rpow_mul (F.d_nonneg.re_nonneg j), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← F.d_nonneg.norm_apply j, ← Real.rpow_mul hsumB_nn, one_div_mul_eq_div]
  have hrow_le : ∀ j : ℕ,
      (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2) ≤
        ‖F.d j‖ ^ r.toReal * ‖F.B‖ ^ r.toReal := fun j => by
    rw [hrow_eq j]
    have hBrow := row_rpow_tsum_le (p := p) (t := 2) (t' := 2) h2p h2_top F.B_pos j
    rw [h2_toReal] at hBrow
    have hnn : 0 ≤ (∑' k : ℕ, realMatrixEntry F.B j k ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_nonneg (tsum_nonneg fun k =>
        Real.rpow_nonneg (hB_nn.realMatrixEntry_nonneg j k) _) _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hnn hBrow hr_pos.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hd_summ : Summable (fun j : ℕ => ‖F.d j‖ ^ r.toReal) :=
    (lp.memℓp F.d).summable hr_pos
  have houter : Summable (fun j : ℕ =>
      (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) :=
    Summable.of_nonneg_of_le
      (fun j => Real.rpow_nonneg (tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _) _)
      hrow_le (hd_summ.mul_right _)
  refine ⟨hinner, houter, ?_⟩
  have htsum_le :
      ∑' j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2) ≤
        (‖F.d‖ * ‖F.B‖) ^ r.toReal := by
    calc
      ∑' j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)
        ≤ ∑' j : ℕ, ‖F.d j‖ ^ r.toReal * ‖F.B‖ ^ r.toReal :=
          houter.tsum_le_tsum hrow_le (hd_summ.mul_right _)
      _ = (∑' j : ℕ, ‖F.d j‖ ^ r.toReal) * ‖F.B‖ ^ r.toReal := tsum_mul_right
      _ = ‖F.d‖ ^ r.toReal * ‖F.B‖ ^ r.toReal := by rw [lp.norm_rpow_eq_tsum hr_pos F.d]
      _ = (‖F.d‖ * ‖F.B‖) ^ r.toReal :=
          (Real.mul_rpow (lp.norm_nonneg' F.d) (norm_nonneg F.B)).symm
  have hpow := Real.rpow_le_rpow
    (tsum_nonneg fun j => Real.rpow_nonneg (tsum_nonneg fun k =>
      Real.rpow_nonneg (norm_nonneg _) _) _)
    htsum_le (one_div_pos.2 hr_pos).le
  rw [← Real.rpow_mul (mul_nonneg (lp.norm_nonneg' F.d) (norm_nonneg F.B)),
    mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- **Theorem 1 (`\label{hardy}`, first inequality) for positive operators**:
For $1 \le q \le 2 \le p \le \infty$ with $q < p$, $1/r = 1/q - 1/p$, and every positive operator
$A \in \mathcal{B}(\ell_p, \ell_q)$,
$$\left[ \sum_j \left( \sum_k |a_{j,k}|^2 \right)^{r/2} \right]^{1/r} \le \|A\|_{p,q}.$$ -/
theorem hardy_positive_first {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p) (hr_top : r ≠ ∞)
    (h : IsDiffExponent p q r) {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : IsPositiveOperator A) :
    (∀ j : ℕ, Summable (fun k : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ))) ∧
      Summable (fun j : ℕ => (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ∧
      (∑' j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ^ (1 / r.toReal) ≤
        ‖A‖ := by
  have hqp : q ≤ p := hq2.trans h2p
  have : Nonempty (MaureyFactorization h A) := maurey_factorization_nonempty hqp h hA
  obtain ⟨F₀⟩ := ‹Nonempty (MaureyFactorization h A)›
  have h0 := hardy_positive_first_of_factorization h2p hr_top h hA F₀
  refine ⟨h0.1, h0.2.1, ?_⟩
  rw [maurey_factorization_inf hqp h hA]
  exact le_ciInf fun F => (hardy_positive_first_of_factorization h2p hr_top h hA F).2.2

/-- **Theorem 1 (`\label{hardy}`, second inequality) for positive operators**:
For $1 \le q \le 2 \le p \le \infty$ with $q < p$, $1/r = 1/q - 1/p$, and every positive operator
$A \in \mathcal{B}(\ell_p, \ell_q)$, duality $A^* \in \mathcal{B}(\ell_{q^*}, \ell_{p^*})$ yields
$$\left[ \sum_k \left( \sum_j |a_{j,k}|^2 \right)^{r/2} \right]^{1/r} \le \|A\|_{p,q}.$$ -/
theorem hardy_positive_second {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p) (hr_top : r ≠ ∞)
    (h : IsDiffExponent p q r) {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : IsPositiveOperator A) :
    (∀ k : ℕ, Summable (fun j : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ))) ∧
      Summable (fun k : ℕ => (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ∧
      (∑' k : ℕ, (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ^ (1 / r.toReal) ≤
        ‖A‖ := by
  set p' : ℝ≥0∞ := conjExp p
  set q' : ℝ≥0∞ := conjExp q
  have : p.HolderConjugate p' := holderConjugate_conjExp (Fact.out : 1 ≤ p)
  have : q.HolderConjugate q' := holderConjugate_conjExp (Fact.out : 1 ≤ q)
  have : Fact (1 ≤ p') := ⟨one_le_conjExp (Fact.out : 1 ≤ p)⟩
  have : Fact (1 ≤ q') := ⟨one_le_conjExp (Fact.out : 1 ≤ q)⟩
  have hp'2 : p' ≤ 2 := conjExp_le_two h2p
  have h2q' : 2 ≤ q' := two_le_conjExp hq2
  have hdiff' : IsDiffExponent q' p' r := isDiffExponent_conj h
  have hAT : IsPositiveOperator (transposeOp p' q' hA) := isPositiveOperator_transposeOp p' q' hA
  have hfirst := hardy_positive_first hp'2 h2q' hr_top hdiff' hAT
  have hnorm : ‖transposeOp p' q' hA‖ = ‖A‖ := norm_transposeOp hA
  simpa only [matrixEntry_transposeOp, hnorm] using hfirst

/-- Boundary case $p = q = 2$ ($r = \infty$) of Theorem 1 for positive
operators $A \in \mathcal{B}(\ell_2, \ell_2)$: both the supremum of row $\ell_2$-norms and the
supremum of column $\ell_2$-norms are bounded by $\|A\|_{2,2}$. -/
theorem hardy_positive_eq_two {A : SeqLp 2 →L[ℂ] SeqLp 2} (hA : IsPositiveOperator A) :
    (∀ j : ℕ, Summable (fun k : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ))) ∧
      (∀ k : ℕ, Summable (fun j : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ))) ∧
      (∀ j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ ‖A‖) ∧
      (∀ k : ℕ, (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ ‖A‖) ∧
      (⨆ j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ≤ ‖A‖ ∧
      (⨆ k : ℕ, (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ≤ ‖A‖ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two
  have h2_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hrow_sum : ∀ j : ℕ, Summable (fun k : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ)) := fun j => by
    have h1 := summable_row_rpow (p := 2) (t := 2) (t' := 2) le_rfl h2_top hA j
    rw [h2_toReal] at h1
    simpa only [((isPositiveOperator_iff A).1 hA).1.norm_matrixEntry] using h1
  have hrow_pt :
      ∀ j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ ‖A‖ := fun j => by
    have h1 := row_rpow_tsum_le (p := 2) (t := 2) (t' := 2) le_rfl h2_top hA j
    rw [h2_toReal] at h1
    simpa only [((isPositiveOperator_iff A).1 hA).1.norm_matrixEntry] using h1
  have hrow_sup :
      (⨆ j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ≤ ‖A‖ :=
    ciSup_le hrow_pt
  have hAT : IsPositiveOperator (transposeOp 2 2 hA) := isPositiveOperator_transposeOp 2 2 hA
  have hcol_sum : ∀ k : ℕ, Summable (fun j : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ)) := fun k => by
    have h1 := summable_row_rpow (p := 2) (t := 2) (t' := 2) le_rfl h2_top hAT k
    rw [h2_toReal] at h1
    simpa only [((isPositiveOperator_iff _).1 hAT).1.norm_matrixEntry,
      realMatrixEntry_transposeOp, ← ((isPositiveOperator_iff A).1 hA).1.norm_matrixEntry] using h1
  have hcol_pt :
      ∀ k : ℕ, (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤ ‖A‖ := fun k => by
    have h1 := row_rpow_tsum_le (p := 2) (t := 2) (t' := 2) le_rfl h2_top hAT k
    rw [h2_toReal, norm_transposeOp hA] at h1
    simpa only [((isPositiveOperator_iff _).1 hAT).1.norm_matrixEntry,
      realMatrixEntry_transposeOp, ← ((isPositiveOperator_iff A).1 hA).1.norm_matrixEntry] using h1
  have hcol_sup :
      (⨆ k : ℕ, (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ≤ ‖A‖ :=
    ciSup_le hcol_pt
  exact ⟨hrow_sum, hcol_sum, hrow_pt, hcol_pt, hrow_sup, hcol_sup⟩

/-- **Theorem 1 for positive operators (combined statement, $M = 1$)**:
For $1 \le q \le 2 \le p \le \infty$ with $q < p$, $1/r = 1/q - 1/p$, and every positive operator
$A \in \mathcal{B}(\ell_p, \ell_q)$, both mixed $\ell_r(\ell_2)$ series converge and satisfy the
Hardy-Littlewood inequalities with sharp constant $M = 1$. -/
theorem hardy_positive {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : q ≤ 2) (h2p : 2 ≤ p) (hr_top : r ≠ ∞)
    (h : IsDiffExponent p q r) {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : IsPositiveOperator A) :
    (∀ j : ℕ, Summable (fun k : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ))) ∧
      Summable (fun j : ℕ => (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ∧
      (∑' j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ^ (1 / r.toReal) ≤
        ‖A‖ ∧
      (∀ k : ℕ, Summable (fun j : ℕ => ‖matrixEntry A j k‖ ^ (2 : ℝ))) ∧
      Summable (fun k : ℕ => (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ∧
      (∑' k : ℕ, (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ^ (1 / r.toReal) ≤
        ‖A‖ :=
  let h1 := hardy_positive_first hq2 h2p hr_top h hA
  let h2 := hardy_positive_second hq2 h2p hr_top h hA
  ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

/-! ### 3. Theorem 2 for Positive Operators -/

/-- Given any Maurey factorization $A = \mathrm{diag}(d) B$ of a positive operator
$A \in \mathcal{B}(\ell_p, \ell_q)$ ($1 \le q < p \le \infty$, $1/r = 1/q - 1/p$), the joint
$\ell_r$-norm of $(a_{j,k})$ is bounded by $\|d\|_r \|B\|_{p,p}$, following lines 109–117 of
`arXiv:1208.3246`. -/
theorem littlewood_positive_r_of_factorization {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hr_top : r ≠ ∞)
    (h : IsDiffExponent p q r) {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : IsPositiveOperator A) (F : MaureyFactorization h A) :
    Summable (fun idx : ℕ × ℕ => ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ∧
      (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ^ (1 / r.toReal) ≤
        ‖F.d‖ * ‖F.B‖ := by
  have hr1 : 1 ≤ r := one_le_of_isDiffExponent h
  have : Fact (1 ≤ r) := ⟨hr1⟩
  set r' : ℝ≥0∞ := conjExp r
  have : r.HolderConjugate r' := holderConjugate_conjExp hr1
  have : Fact (1 ≤ r') := ⟨one_le_conjExp hr1⟩
  have hB_nn : HasNonnegEntries F.B := ((isPositiveOperator_iff F.B).1 F.B_pos).1
  have hr'p : r' ≤ p := conjExp_le_of_isDiffExponent h
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  have hinner : ∀ j : ℕ, Summable (fun k : ℕ => ‖matrixEntry A j k‖ ^ r.toReal) := fun j => by
    have hB_row := summable_row_rpow (p := p) (t := r) (t' := r') hr'p hr_top F.B_pos j
    refine (hB_row.mul_left ((F.d j).re ^ r.toReal)).congr fun k => ?_
    rw [((isPositiveOperator_iff A).1 hA).1.norm_matrixEntry, F.realMatrixEntry_eq,
      Real.mul_rpow (F.d_nonneg.re_nonneg j) (hB_nn.realMatrixEntry_nonneg j k)]
  have hrow_le : ∀ j : ℕ,
      ∑' k : ℕ, ‖matrixEntry A j k‖ ^ r.toReal ≤
        ‖F.d j‖ ^ r.toReal * ‖F.B‖ ^ r.toReal := fun j => by
    have hsum_eq : ∑' k : ℕ, ‖matrixEntry A j k‖ ^ r.toReal =
        ‖F.d j‖ ^ r.toReal * ∑' k : ℕ, realMatrixEntry F.B j k ^ r.toReal := by
      rw [← tsum_mul_left, F.d_nonneg.norm_apply j]
      refine tsum_congr fun k => ?_
      rw [((isPositiveOperator_iff A).1 hA).1.norm_matrixEntry, F.realMatrixEntry_eq,
        Real.mul_rpow (F.d_nonneg.re_nonneg j) (hB_nn.realMatrixEntry_nonneg j k)]
    rw [hsum_eq]
    have hBrow := row_rpow_tsum_le (p := p) (t := r) (t' := r') hr'p hr_top F.B_pos j
    have hsumB_nn : 0 ≤ ∑' k : ℕ, realMatrixEntry F.B j k ^ r.toReal :=
      tsum_nonneg fun k => Real.rpow_nonneg (hB_nn.realMatrixEntry_nonneg j k) _
    have hBrow_pow : ∑' k : ℕ, realMatrixEntry F.B j k ^ r.toReal ≤ ‖F.B‖ ^ r.toReal := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hsumB_nn _) hBrow hr_pos.le
      rw [← Real.rpow_mul hsumB_nn, one_div_mul_cancel hr_pos.ne', Real.rpow_one] at h1
      exact h1
    exact mul_le_mul_of_nonneg_left hBrow_pow (Real.rpow_nonneg (norm_nonneg _) _)
  have hd_summ : Summable (fun j : ℕ => ‖F.d j‖ ^ r.toReal) := (lp.memℓp F.d).summable hr_pos
  have houter : Summable (fun j : ℕ => ∑' k : ℕ, ‖matrixEntry A j k‖ ^ r.toReal) :=
    Summable.of_nonneg_of_le
      (fun j => tsum_nonneg fun k => Real.rpow_nonneg (norm_nonneg _) _)
      hrow_le (hd_summ.mul_right _)
  have hprod : Summable (fun idx : ℕ × ℕ => ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) :=
    (summable_prod_of_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)).2 ⟨hinner, houter⟩
  refine ⟨hprod, ?_⟩
  have htsum_eq : ∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal =
      ∑' j : ℕ, ∑' k : ℕ, ‖matrixEntry A j k‖ ^ r.toReal :=
    hprod.tsum_prod
  have htsum_le : ∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal ≤
      (‖F.d‖ * ‖F.B‖) ^ r.toReal := by
    rw [htsum_eq]
    calc
      ∑' j : ℕ, ∑' k : ℕ, ‖matrixEntry A j k‖ ^ r.toReal
        ≤ ∑' j : ℕ, ‖F.d j‖ ^ r.toReal * ‖F.B‖ ^ r.toReal :=
          houter.tsum_le_tsum hrow_le (hd_summ.mul_right _)
      _ = (∑' j : ℕ, ‖F.d j‖ ^ r.toReal) * ‖F.B‖ ^ r.toReal := tsum_mul_right
      _ = ‖F.d‖ ^ r.toReal * ‖F.B‖ ^ r.toReal := by rw [lp.norm_rpow_eq_tsum hr_pos F.d]
      _ = (‖F.d‖ * ‖F.B‖) ^ r.toReal :=
          (Real.mul_rpow (lp.norm_nonneg' F.d) (norm_nonneg F.B)).symm
  have hpow := Real.rpow_le_rpow
    (tsum_nonneg fun idx => Real.rpow_nonneg (norm_nonneg _) _)
    htsum_le (one_div_pos.2 hr_pos).le
  rw [← Real.rpow_mul (mul_nonneg (lp.norm_nonneg' F.d) (norm_nonneg F.B)),
    mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hpow
  exact hpow

/-- **Unified Theorem 2 for positive operators (all $1 \le q < p \le \infty$, whether $r \ge 2$ or
$r \le 2$)**: As observed on line 118 of `arXiv:1208.3246`, inequality (i) holds for every positive
operator $A \in \mathcal{B}(\ell_p, \ell_q)$ with sharp constant $M = 1$ regardless of whether
$r \ge 2$ or $r \le 2$:
$$\left( \sum_{j,k} |a_{j,k}|^r \right)^{1/r} \le \|A\|_{p,q}.$$ -/
theorem littlewood_positive_all_r {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) (hr_top : r ≠ ∞)
    (h : IsDiffExponent p q r) {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : IsPositiveOperator A) :
    Summable (fun idx : ℕ × ℕ => ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ∧
      (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ^ (1 / r.toReal) ≤ ‖A‖ ∧
      (∑' j : ℕ, ∑' k : ℕ, ‖matrixEntry A j k‖ ^ r.toReal) ^ (1 / r.toReal) ≤ ‖A‖ := by
  have : Nonempty (MaureyFactorization h A) := maurey_factorization_nonempty hqp h hA
  obtain ⟨F₀⟩ := ‹Nonempty (MaureyFactorization h A)›
  have hprod := (littlewood_positive_r_of_factorization hr_top h hA F₀).1
  have hbound :
      (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ^ (1 / r.toReal) ≤ ‖A‖ := by
    rw [maurey_factorization_inf hqp h hA]
    exact le_ciInf fun F => (littlewood_positive_r_of_factorization hr_top h hA F).2
  refine ⟨hprod, hbound, ?_⟩
  rwa [← hprod.tsum_prod]

/-- Boundary case $p = q$ ($r = \infty$) of Theorem 2: every matrix entry of
$A \in \mathcal{B}(\ell_p, \ell_p)$ satisfies $\sup_{j,k} |a_{j,k}| \le \|A\|_{p,p}$. -/
theorem littlewood_positive_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : SeqLp p →L[ℂ] SeqLp p} :
    (∀ j k : ℕ, ‖matrixEntry A j k‖ ≤ ‖A‖) ∧
      (⨆ j : ℕ, ⨆ k : ℕ, ‖matrixEntry A j k‖) ≤ ‖A‖ :=
  ⟨fun j k => norm_matrixEntry_le A j k,
    ciSup_le fun j => ciSup_le fun k => norm_matrixEntry_le A j k⟩

/-- **Theorem 2(ii) and improvement for positive operators
($r \le 2$, $M = 1$)**:
For $1 \le q \le p \le \infty$ with $1/r = 1/q - 1/p$, $r \le 2$, and $1/s = 1/(2r) + 1/4$,
we have $r \le s \le 2$ and every positive operator $A \in \mathcal{B}(\ell_p, \ell_q)$ satisfies
the strict improvement
$$\left( \sum_{j,k} |a_{j,k}|^s \right)^{1/s} \le \left( \sum_{j,k} |a_{j,k}|^r \right)^{1/r}
  \le \|A\|_{p,q}.$$ -/
theorem littlewood_positive_le_two_improved {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) (hr2 : r ≤ 2)
    (h : IsDiffExponent p q r) {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : IsPositiveOperator A) :
    let s := littlewoodExponent r.toReal
    r.toReal ≤ s ∧ s ≤ 2 ∧
      Summable (fun idx : ℕ × ℕ => ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ∧
      Summable (fun idx : ℕ × ℕ => ‖matrixEntry A idx.1 idx.2‖ ^ s) ∧
      (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ s) ^ (1 / s) ≤
        (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ^ (1 / r.toReal) ∧
      (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ s) ^ (1 / s) ≤ ‖A‖ := by
  have hr_top : r ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hr2
  have hr1 : 1 ≤ r := one_le_of_isDiffExponent h
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  have hr2_real : r.toReal ≤ 2 := by
    have h1 := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hr2
    simpa using h1
  have ⟨hrs, hs2⟩ := le_littlewoodExponent_and_le_two hr_pos hr2_real
  have hall := littlewood_positive_all_r hqp hr_top h hA
  have ⟨hsum_s, hle_r⟩ := rpow_prod_le_of_le
    (fun idx : ℕ × ℕ => norm_nonneg (matrixEntry A idx.1 idx.2)) hr_pos hrs hall.1
  exact ⟨hrs, hs2, hall.1, hsum_s, hle_r, hle_r.trans hall.2.1⟩

/-- **Theorem 2 for positive operators (combined statement, $M = 1$)**:
For all $1 \le q < p \le \infty$ with $1/r = 1/q - 1/p$ and $1/s = 1/(2r) + 1/4$, every positive
operator $A \in \mathcal{B}(\ell_p, \ell_q)$ has summable $\ell_r$ (and, when $r \le 2$, $\ell_s$)
entry series satisfying both (i) (for all $r$, in particular $r \ge 2$) and (ii) (when $r \le 2$)
with sharp constant $M = 1$. -/
theorem littlewood_positive {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q ≤ p) (hr_top : r ≠ ∞)
    (h : IsDiffExponent p q r) {A : SeqLp p →L[ℂ] SeqLp q}
    (hA : IsPositiveOperator A) :
    Summable (fun idx : ℕ × ℕ => ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ∧
      (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ^ (1 / r.toReal) ≤ ‖A‖ ∧
      (r ≤ 2 →
        Summable (fun idx : ℕ × ℕ =>
            ‖matrixEntry A idx.1 idx.2‖ ^ littlewoodExponent r.toReal) ∧
          (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ littlewoodExponent r.toReal) ^
            (1 / littlewoodExponent r.toReal) ≤ ‖A‖) :=
  let hall := littlewood_positive_all_r hqp hr_top h hA
  ⟨hall.1, hall.2.1, fun hr2 =>
    let himp := littlewood_positive_le_two_improved hqp hr2 h hA
    ⟨himp.2.2.2.1, himp.2.2.2.2.2⟩⟩

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- The rank-one unit coordinate operator $E_{0,0} : \ell_p \to \ell_q$ sending
$x \mapsto x_0 e_0$, with matrix entries $\delta_{j,0}\delta_{k,0}$. -/
noncomputable def rankOneUnitOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    SeqLp p →L[ℂ] SeqLp q :=
  LinearMap.mkContinuous
    { toFun := fun x => x 0 • basisVec q 0
      map_add' := fun x y => by simp [add_smul]
      map_smul' := fun c x => by simp [smul_smul] }
    1
    (fun x => by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      have hq0 : 0 < q := zero_lt_one.trans_le (Fact.out : 1 ≤ q)
      change ‖x 0 • basisVec q 0‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_smul, norm_basisVec hq0, mul_one]
      exact lp.norm_apply_le_norm hp0 x 0)

@[simp]
theorem rankOneUnitOp_apply (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (x : SeqLp p) (j : ℕ) :
    rankOneUnitOp p q x j = if j = 0 then x 0 else 0 := by
  change (x 0 • basisVec q 0) j = if j = 0 then x 0 else 0
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basisVec_apply]
  split_ifs <;> simp

@[simp]
theorem matrixEntry_rankOneUnitOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (j k : ℕ) :
    matrixEntry (rankOneUnitOp p q) j k = if j = 0 ∧ k = 0 then 1 else 0 := by
  rw [matrixEntry_def, rankOneUnitOp_apply, basisVec_apply]
  by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk, eq_comm]

theorem isPositiveOperator_rankOneUnitOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsPositiveOperator (rankOneUnitOp p q) := by
  rw [isPositiveOperator_iff]
  refine ⟨?_, ?_⟩
  · rw [hasNonnegEntries_iff]
    intro j k
    rw [matrixEntry_rankOneUnitOp]
    split_ifs <;> simp
  · rw [isMatrixRepresented_iff]
    intro x j
    rw [rankOneUnitOp_apply]
    refine (hasSum_ite_eq 0 (if j = 0 then x 0 else 0)).congr_fun fun k => ?_
    rw [matrixEntry_rankOneUnitOp]
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]

theorem norm_rankOneUnitOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ‖rankOneUnitOp p q‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  have h1 := norm_matrixEntry_le (rankOneUnitOp p q) 0 0
  simpa [matrixEntry_rankOneUnitOp] using h1

/-- Sharpness of constant $M = 1$ in Theorem 1 for positive operators:
on `rankOneUnitOp p q`, both mixed $\ell_r(\ell_2)$ norms equal $\|E_{0,0}\|_{p,q} = 1$. -/
theorem hardy_positive_sharp_one {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hr_top : r ≠ ∞) (h : IsDiffExponent p q r) :
    let A := rankOneUnitOp p q
    IsPositiveOperator A ∧ ‖A‖ = 1 ∧
      (∑' j : ℕ, (∑' k : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ^ (1 / r.toReal) =
        ‖A‖ ∧
      (∑' k : ℕ, (∑' j : ℕ, ‖matrixEntry A j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) ^ (1 / r.toReal) =
        ‖A‖ := by
  have hr1 : 1 ≤ r := one_le_of_isDiffExponent h
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  refine ⟨isPositiveOperator_rankOneUnitOp p q, norm_rankOneUnitOp p q, ?_, ?_⟩
  · rw [norm_rankOneUnitOp]
    have hinner : ∀ j : ℕ,
        (∑' k : ℕ, ‖matrixEntry (rankOneUnitOp p q) j k‖ ^ (2 : ℝ)) =
          if j = 0 then 1 else 0 := fun j => by
      have hfn : (fun k : ℕ => ‖matrixEntry (rankOneUnitOp p q) j k‖ ^ (2 : ℝ)) =
          fun k : ℕ => if k = 0 then (if j = 0 then (1 : ℝ) else 0) else 0 := by
        ext k
        rw [matrixEntry_rankOneUnitOp]
        by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]
      rw [hfn, tsum_ite_eq]
    have houter : (fun j : ℕ =>
        (∑' k : ℕ, ‖matrixEntry (rankOneUnitOp p q) j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) =
        fun j : ℕ => if j = 0 then (1 : ℝ) else 0 := by
      ext j
      rw [hinner j]
      split_ifs
      · simp
      · exact Real.zero_rpow (by positivity)
    rw [houter, tsum_ite_eq, Real.one_rpow]
  · rw [norm_rankOneUnitOp]
    have hinner : ∀ k : ℕ,
        (∑' j : ℕ, ‖matrixEntry (rankOneUnitOp p q) j k‖ ^ (2 : ℝ)) =
          if k = 0 then 1 else 0 := fun k => by
      have hfn : (fun j : ℕ => ‖matrixEntry (rankOneUnitOp p q) j k‖ ^ (2 : ℝ)) =
          fun j : ℕ => if j = 0 then (if k = 0 then (1 : ℝ) else 0) else 0 := by
        ext j
        rw [matrixEntry_rankOneUnitOp]
        by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]
      rw [hfn, tsum_ite_eq]
    have houter : (fun k : ℕ =>
        (∑' j : ℕ, ‖matrixEntry (rankOneUnitOp p q) j k‖ ^ (2 : ℝ)) ^ (r.toReal / 2)) =
        fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
      ext k
      rw [hinner k]
      split_ifs
      · simp
      · exact Real.zero_rpow (by positivity)
    rw [houter, tsum_ite_eq, Real.one_rpow]

/-- Sharpness of constant $M = 1$ in Theorem 2 for positive operators:
on `rankOneUnitOp p q`, both the $\ell_r$-norm and the $\ell_s$-norm equal
$\|E_{0,0}\|_{p,q} = 1$. -/
theorem littlewood_positive_sharp_one {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hr_top : r ≠ ∞) (h : IsDiffExponent p q r) :
    let A := rankOneUnitOp p q
    IsPositiveOperator A ∧ ‖A‖ = 1 ∧
      (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ r.toReal) ^ (1 / r.toReal) = ‖A‖ ∧
      (∑' idx : ℕ × ℕ, ‖matrixEntry A idx.1 idx.2‖ ^ littlewoodExponent r.toReal) ^
        (1 / littlewoodExponent r.toReal) = ‖A‖ := by
  have hr1 : 1 ≤ r := one_le_of_isDiffExponent h
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr1).ne' hr_top
  have hs_pos : 0 < littlewoodExponent r.toReal := littlewoodExponent_pos hr_pos
  have htsum_pos : ∀ α : ℝ, 0 < α →
      (∑' idx : ℕ × ℕ, ‖matrixEntry (rankOneUnitOp p q) idx.1 idx.2‖ ^ α) ^ (1 / α) = 1 := by
    intro α hα
    have hfn : (fun idx : ℕ × ℕ => ‖matrixEntry (rankOneUnitOp p q) idx.1 idx.2‖ ^ α) =
        fun idx : ℕ × ℕ => if idx = (0, 0) then (1 : ℝ) else 0 := by
      ext ⟨j, k⟩
      rw [matrixEntry_rankOneUnitOp]
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
        simp [hj, hk, Real.zero_rpow hα.ne']
    rw [hfn, tsum_ite_eq, Real.one_rpow]
  exact ⟨isPositiveOperator_rankOneUnitOp p q, norm_rankOneUnitOp p q,
    by rw [norm_rankOneUnitOp]; exact htsum_pos r.toReal hr_pos,
    by rw [norm_rankOneUnitOp]; exact htsum_pos (littlewoodExponent r.toReal) hs_pos⟩

/-- The geometric sequence $g_k = (1/2)^k \in \ell_1(\mathbb{N}, \mathbb{C})$. -/
private noncomputable def geomSeqOne : SeqLp 1 :=
  ⟨fun k : ℕ => ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ), by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) _)]
    exact summable_geometric_two⟩

private theorem summable_geom_mul {p : ℝ≥0∞} [Fact (1 ≤ p)] (x : SeqLp p) :
    Summable (fun k : ℕ => ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_two.mul_right ‖x‖)
  have hnn : (0 : ℝ) ≤ (1 / 2) ^ k := pow_nonneg (by norm_num) k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x k) hnn

/-- A genuinely infinite-dimensional, non-diagonal positive operator with strictly positive entries
everywhere ($a_{j,k} = 2^{-j} 2^{-k} > 0$), serving as a non-degenerate joint non-vacuity witness
for Theorems 1, 2, and 3 on all $\ell_p \to \ell_q$ ($1 \le p, q \le \infty$). -/
noncomputable def strictPosRankOneOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    SeqLp p →L[ℂ] SeqLp q :=
  let gq : SeqLp q := seqInclusion 1 q (Fact.out : 1 ≤ q) geomSeqOne
  LinearMap.mkContinuous
    { toFun := fun x => (∑' k : ℕ, ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k) • gq
      map_add' := fun x y => by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        rw [(summable_geom_mul x).tsum_add (summable_geom_mul y), add_smul]
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hmul : (fun k : ℕ => ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * (c * x k)) =
            fun k : ℕ => c * (((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k) := by
          ext k; ring
        rw [hmul, tsum_mul_left, smul_smul] }
    (2 * ‖gq‖)
    (fun x => by
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      have hnorm : ‖∑' k : ℕ, ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k‖ ≤ 2 * ‖x‖ := by
        have hdom : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k * ‖x‖) :=
          summable_geometric_two.mul_right ‖x‖
        have hle : ∀ k, ‖((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k‖ ≤
            ((1 : ℝ) / 2) ^ k * ‖x‖ := fun k => by
          have hnn : (0 : ℝ) ≤ (1 / 2) ^ k := pow_nonneg (by norm_num) k
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x k) hnn
        have hsumm : Summable (fun k : ℕ => ‖((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hdom
        calc
          ‖∑' k : ℕ, ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k‖
            ≤ ∑' k : ℕ, ‖((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k‖ := norm_tsum_le_tsum_norm hsumm
          _ ≤ ∑' k : ℕ, ((1 : ℝ) / 2) ^ k * ‖x‖ := hsumm.tsum_le_tsum hle hdom
          _ = (∑' k : ℕ, ((1 : ℝ) / 2) ^ k) * ‖x‖ := tsum_mul_right
          _ = 2 * ‖x‖ := by rw [tsum_geometric_two]
      change ‖(∑' k : ℕ, ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k) • gq‖ ≤ (2 * ‖gq‖) * ‖x‖
      rw [norm_smul]
      calc
        ‖∑' k : ℕ, ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k‖ * ‖gq‖
          ≤ (2 * ‖x‖) * ‖gq‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg gq)
        _ = (2 * ‖gq‖) * ‖x‖ := by ring)

theorem matrixEntry_strictPosRankOneOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (j k : ℕ) :
    matrixEntry (strictPosRankOneOp p q) j k =
      (((((1 : ℝ) / 2) ^ j * ((1 : ℝ) / 2) ^ k : ℝ)) : ℂ) := by
  rw [matrixEntry_def]
  change ((∑' m : ℕ, ((((1 : ℝ) / 2) ^ m : ℝ) : ℂ) * basisVec p k m) •
    seqInclusion 1 q (Fact.out : 1 ≤ q) geomSeqOne) j = _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, seqInclusion_apply]
  have hfn : (fun m : ℕ => ((((1 : ℝ) / 2) ^ m : ℝ) : ℂ) * basisVec p k m) =
      fun m : ℕ => if m = k then ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) else 0 := by
    ext m
    rw [basisVec_apply]
    split_ifs with hmk
    · subst hmk; simp
    · simp
  rw [hfn, tsum_ite_eq]
  change ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * ((((1 : ℝ) / 2) ^ j : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, mul_comm]

theorem isPositiveOperator_strictPosRankOneOp (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    IsPositiveOperator (strictPosRankOneOp p q) := by
  rw [isPositiveOperator_iff]
  refine ⟨?_, ?_⟩
  · rw [hasNonnegEntries_iff]
    intro j k
    rw [matrixEntry_strictPosRankOneOp, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_nonneg (pow_nonneg (by norm_num) j) (pow_nonneg (by norm_num) k), rfl⟩
  · rw [isMatrixRepresented_iff]
    intro x j
    have hhs := (summable_geom_mul x).hasSum.mul_left ((((1 : ℝ) / 2) ^ j : ℝ) : ℂ)
    have htarget : strictPosRankOneOp p q x j =
        ((((1 : ℝ) / 2) ^ j : ℝ) : ℂ) *
          ∑' k : ℕ, ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k := by
      change ((∑' k : ℕ, ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k) •
        seqInclusion 1 q (Fact.out : 1 ≤ q) geomSeqOne) j = _
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, seqInclusion_apply]
      change (∑' k : ℕ, ((((1 : ℝ) / 2) ^ k : ℝ) : ℂ) * x k) *
        ((((1 : ℝ) / 2) ^ j : ℝ) : ℂ) = _
      ring
    rw [htarget]
    refine hhs.congr_fun fun k => ?_
    rw [matrixEntry_strictPosRankOneOp, Complex.ofReal_mul, mul_assoc]

/-- Joint non-vacuity witness on a non-degenerate infinite-dimensional positive operator with
strictly positive entries everywhere ($a_{j,k} = 2^{-j-k} > 0$) for exponents $p = 4, q = 4/3$,
$r = 2$ satisfying all hypotheses of Theorems 1, 2, and 3 simultaneously. -/
theorem nonvacuity_strictPos_operator :
    let p : ℝ≥0∞ := 4
    let q : ℝ≥0∞ := 4 / 3
    let r : ℝ≥0∞ := 2
    have : Fact (1 ≤ p) := ⟨by norm_num [p]⟩
    have : Fact (1 ≤ q) := ⟨by
      change (1 : ℝ≥0∞) ≤ 4 / 3
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num⟩
    ∃ A : SeqLp p →L[ℂ] SeqLp q,
      IsPositiveOperator A ∧
        (∀ j k : ℕ, 0 < realMatrixEntry A j k) ∧
        q ≤ 2 ∧ 2 ≤ p ∧ IsDiffExponent p q r ∧
        Nonempty (MaureyFactorization (p := p) (q := q) (r := r) (by
          rw [isDiffExponent_iff]
          change (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (4 / 3 : ℝ≥0∞)⁻¹
          rw [ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
          have h1 : (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 3 / 4 := by
            have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
            rw [div_eq_mul_inv, show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul, h4,
              ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
          exact h1) A) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4 / 3) := ⟨by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num⟩
  have hdiff : IsDiffExponent (4 : ℝ≥0∞) (4 / 3 : ℝ≥0∞) (2 : ℝ≥0∞) := by
    rw [isDiffExponent_iff, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    rw [div_eq_mul_inv, show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_mul, one_mul,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hq2 : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  have h2p : (2 : ℝ≥0∞) ≤ 4 := by norm_num
  refine ⟨strictPosRankOneOp 4 (4 / 3), isPositiveOperator_strictPosRankOneOp 4 (4 / 3),
    fun j k => ?_, hq2, h2p, hdiff,
    maurey_factorization_nonempty (hq2.trans h2p) hdiff
      (isPositiveOperator_strictPosRankOneOp 4 (4 / 3))⟩
  rw [realMatrixEntry_def, matrixEntry_strictPosRankOneOp, Complex.ofReal_re]
  exact mul_pos (pow_pos (by norm_num) j) (pow_pos (by norm_num) k)

end Papers.arxiv_1208_3246
