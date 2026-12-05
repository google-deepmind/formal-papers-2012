module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Crowley, "A Finite Reflection
   Formula For A Polynomial Approximation To The Riemann Zeta Function", arXiv:1210.7357,
   https://arxiv.org/abs/1210.7357. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1210_7357.Defs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Mellin Transform, Truncated Zeta Limits, and Polygamma Representation

This module establishes the Mellin transform representation of the Riemann zeta function via the
harmonic sawtooth map $w(x)$, its piecewise integration over $(1/(n+1), 1/n]$, analytic
continuation to the right half-plane $\{s \in \mathbb{C} : \mathrm{Re}(s) > 0\} \setminus \{1\}$,
the polygamma representation for integer arguments $s \ge 2$, the limits of $\zeta_w(N; s)$ as
$N \to \infty$, $s \to -1$, $s \to 0$, and $n \to \infty$, and counterexamples showing that
convergence to $\zeta(s)$ fails on $\mathrm{Re}(s) \le 0$ (including $s = 0$ and $s = -1/2$).
All results use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_1210_7357

open Complex Filter Finset MeasureTheory Set Topology

/-! ### Piecewise linear formula and boundedness of the harmonic sawtooth map -/

/-- On each subinterval $(1/(n+1), 1/n]$ with $n \ge 1$, the harmonic sawtooth map reduces to
$w(x) = n(xn + x - 1)$. -/
theorem harmonicSawtooth_eq_on_Ioc {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioc (1 / ((n : ℝ) + 1)) (1 / (n : ℝ))) :
    harmonicSawtooth x = (n : ℝ) * (x * (n : ℝ) + x - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hx_pos : 0 < x := lt_trans (by positivity) hx.1
  have hle : (n : ℝ) ≤ x⁻¹ := by
    rw [le_inv_comm₀ hn_pos hx_pos]
    simpa [one_div] using hx.2
  have hlt : x⁻¹ < (n : ℝ) + 1 := by
    rw [inv_lt_comm₀ hx_pos hn1_pos]
    simpa [one_div] using hx.1
  have hfloor : ⌊x⁻¹⌋ = (n : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hle, by exact_mod_cast hlt⟩
  rw [harmonicSawtooth_apply, hfloor]
  norm_cast

/-- On $(0, 1]$, the harmonic sawtooth map takes values in $[0, 1]$. -/
theorem harmonicSawtooth_mem_Icc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    harmonicSawtooth x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx_pos : 0 < x := hx.1
  have hinv_ge : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx_pos).mpr hx.2
  have hfl_ge : (1 : ℝ) ≤ (⌊x⁻¹⌋ : ℝ) := by
    have : (1 : ℤ) ≤ ⌊x⁻¹⌋ := Int.le_floor.mpr (by exact_mod_cast hinv_ge)
    exact_mod_cast this
  have hfl_le : (⌊x⁻¹⌋ : ℝ) ≤ x⁻¹ := Int.floor_le x⁻¹
  have hfl_lt : x⁻¹ < (⌊x⁻¹⌋ : ℝ) + 1 := Int.lt_floor_add_one x⁻¹
  have hxk_le : x * (⌊x⁻¹⌋ : ℝ) ≤ 1 := by
    calc x * (⌊x⁻¹⌋ : ℝ) ≤ x * x⁻¹ := mul_le_mul_of_nonneg_left hfl_le hx_pos.le
      _ = 1 := mul_inv_cancel₀ hx_pos.ne'
  have hxk_gt : 1 < x * ((⌊x⁻¹⌋ : ℝ) + 1) := by
    calc (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx_pos.ne').symm
      _ < x * ((⌊x⁻¹⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left hfl_lt hx_pos
  rw [harmonicSawtooth_apply]
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · calc (⌊x⁻¹⌋ : ℝ) * (x * (⌊x⁻¹⌋ : ℝ) + x - 1)
        ≤ (⌊x⁻¹⌋ : ℝ) * x := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = x * (⌊x⁻¹⌋ : ℝ) := mul_comm _ _
      _ ≤ 1 := hxk_le

private lemma ofReal_inv_nat_cpow {m : ℕ} (hm : 1 ≤ m) (w : ℂ) :
    ((1 / (m : ℝ) : ℝ) : ℂ) ^ w = (m : ℂ) ^ (-w) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [Complex.inv_cpow_eq_ite]
  have harg : (m : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hm_pos.le]
    exact Real.pi_ne_zero.symm
  rw [ite_eq_right (fun h ↦ absurd h harg), Complex.cpow_neg]

/-- Closed-form integration of the `n`-th branch of the harmonic sawtooth map against $x^{s-1}$
over $[1/(n+1), 1/n]$. -/
theorem integral_sawtooth_subinterval {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ -1) :
    ∫ x in (1 / ((n : ℝ) + 1))..(1 / (n : ℝ)),
      ((n : ℝ) * (x * (n : ℝ) + x - 1) : ℂ) * (x : ℂ) ^ (s - 1) =
      -(((n : ℂ) ^ (1 - s) - (n : ℂ) * (n + 1 : ℂ) ^ (-s) - s * (n : ℂ) ^ (-s)) /
        (s * (s + 1))) := by
  set a : ℝ := 1 / ((n : ℝ) + 1)
  set b : ℝ := 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hab : a ≤ b := one_div_le_one_div_of_le hn_pos (by linarith)
  have h0_not_mem : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab, Set.mem_Icc]
    intro h
    have ha_pos : 0 < a := by positivity
    linarith
  have hcongr : ∫ x in a..b, ((n : ℝ) * (x * (n : ℝ) + x - 1) : ℂ) * (x : ℂ) ^ (s - 1) =
      ∫ x in a..b, ((n : ℂ) * ((n : ℂ) + 1) * (x : ℂ) ^ s - (n : ℂ) * (x : ℂ) ^ (s - 1)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx_ne : (x : ℂ) ≠ 0 := by
      have : x ≠ 0 := fun h0 ↦ h0_not_mem (h0 ▸ hx)
      exact_mod_cast this
    have hpow : (x : ℂ) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ s := by
      have h := Complex.cpow_add (1 : ℂ) (s - 1) hx_ne
      rw [Complex.cpow_one, add_sub_cancel] at h
      exact h.symm
    push_cast
    calc (n : ℂ) * ((x : ℂ) * (n : ℂ) + (x : ℂ) - 1) * (x : ℂ) ^ (s - 1)
        = (n : ℂ) * ((n : ℂ) + 1) * ((x : ℂ) * (x : ℂ) ^ (s - 1)) -
            (n : ℂ) * (x : ℂ) ^ (s - 1) := by ring
      _ = (n : ℂ) * ((n : ℂ) + 1) * (x : ℂ) ^ s - (n : ℂ) * (x : ℂ) ^ (s - 1) := by rw [hpow]
  rw [hcongr]
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ s) volume a b :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0_not_mem)
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) volume a b :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0_not_mem)
  rw [intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hInt1 : ∫ x in a..b, (x : ℂ) ^ s = ((b : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)) / (s + 1) :=
    integral_cpow (Or.inr ⟨hs1, h0_not_mem⟩)
  have hInt2 : ∫ x in a..b, (x : ℂ) ^ (s - 1) = ((b : ℂ) ^ s - (a : ℂ) ^ s) / s := by
    have hs1' : s - 1 ≠ -1 := fun h ↦ hs0 (by linear_combination h)
    have h := integral_cpow (a := a) (b := b) (Or.inr ⟨hs1', h0_not_mem⟩)
    simpa [sub_add_cancel] using h
  rw [hInt1, hInt2]
  have ha_eq : a = 1 / ((n + 1 : ℕ) : ℝ) := by simp [a]
  have hb_pow1 : (b : ℂ) ^ (s + 1) = (n : ℂ) ^ (-(s + 1)) := ofReal_inv_nat_cpow hn (s + 1)
  have hb_pow2 : (b : ℂ) ^ s = (n : ℂ) ^ (-s) := ofReal_inv_nat_cpow hn s
  have ha_pow1 : (a : ℂ) ^ (s + 1) = (n + 1 : ℂ) ^ (-(s + 1)) := by
    rw [ha_eq]
    simpa [Nat.cast_add, Nat.cast_one] using ofReal_inv_nat_cpow (Nat.succ_pos n) (s + 1)
  have ha_pow2 : (a : ℂ) ^ s = (n + 1 : ℂ) ^ (-s) := by
    rw [ha_eq]
    simpa [Nat.cast_add, Nat.cast_one] using ofReal_inv_nat_cpow (Nat.succ_pos n) s
  rw [hb_pow1, hb_pow2, ha_pow1, ha_pow2]
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hpow_n1 : (n : ℂ) * (n : ℂ) ^ (-(s + 1)) = (n : ℂ) ^ (-s) := by
    have h := Complex.cpow_add (1 : ℂ) (-(s + 1)) hn_ne
    rw [Complex.cpow_one, show (1 : ℂ) + -(s + 1) = -s by ring] at h
    exact h.symm
  have hpow_n2 : (n : ℂ) * (n : ℂ) ^ (-s) = (n : ℂ) ^ (1 - s) := by
    have h := Complex.cpow_add (1 : ℂ) (-s) hn_ne
    rw [Complex.cpow_one, show (1 : ℂ) + -s = 1 - s by ring] at h
    exact h.symm
  have hpow_n1_1 : (n + 1 : ℂ) * (n + 1 : ℂ) ^ (-(s + 1)) = (n + 1 : ℂ) ^ (-s) := by
    have h := Complex.cpow_add (1 : ℂ) (-(s + 1)) hn1_ne
    rw [Complex.cpow_one, show (1 : ℂ) + -(s + 1) = -s by ring] at h
    exact h.symm
  have hs1_ne : s + 1 ≠ 0 := fun h ↦ hs1 (by linear_combination h)
  field_simp [hs0, hs1_ne]
  linear_combination
    s * (n + 1 : ℂ) * hpow_n1 - s * (n : ℂ) * hpow_n1_1 +
      s * hpow_n2 - (s + 1) * hpow_n2

/-! ### Mellin transform, infinite series, and analytic continuation to `riemannZeta` -/

private def sawtoothPiece (n : ℕ) : Set ℝ :=
  Set.Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))

private lemma iUnion_sawtoothPiece : ⋃ n : ℕ, sawtoothPiece n = Set.Ioc (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, sawtoothPiece, Set.mem_Ioc]
  constructor
  · rintro ⟨n, h1, h2⟩
    refine ⟨lt_trans (by positivity) h1, le_trans h2 ?_⟩
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · rintro ⟨hx0, hx1⟩
    have hinv_ge : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx0).mpr hx1
    have hfl_pos : 1 ≤ ⌊x⁻¹⌋₊ := by
      have : (1 : ℕ) ≤ ⌊x⁻¹⌋₊ := Nat.le_floor (by exact_mod_cast hinv_ge)
      exact this
    refine ⟨⌊x⁻¹⌋₊ - 1, ?_, ?_⟩
    · have hcast : ((⌊x⁻¹⌋₊ - 1 : ℕ) : ℝ) + 2 = (⌊x⁻¹⌋₊ : ℝ) + 1 := by
        rw [Nat.cast_sub hfl_pos, Nat.cast_one]; ring
      rw [hcast, one_div, inv_lt_comm₀ (by positivity) hx0]
      exact Nat.lt_floor_add_one x⁻¹
    · have hcast : ((⌊x⁻¹⌋₊ - 1 : ℕ) : ℝ) + 1 = (⌊x⁻¹⌋₊ : ℝ) := by
        rw [Nat.cast_sub hfl_pos, Nat.cast_one]; ring
      rw [hcast, one_div, le_inv_comm₀ hx0 (by positivity)]
      exact Nat.floor_le (inv_nonneg.mpr hx0.le)

private lemma pairwise_disjoint_sawtoothPiece :
    Pairwise (Function.onFun Disjoint sawtoothPiece) := by
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (by omega)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro x hxm hxn
  have hle : ((m : ℝ) + 2) ≤ (n : ℝ) + 1 := by exact_mod_cast (show m + 2 ≤ n + 1 by omega)
  have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
    one_div_le_one_div_of_le (by positivity) hle
  linarith [hxm.1, hxn.2]

private lemma measurable_harmonicSawtooth : Measurable harmonicSawtooth := by
  rw [harmonicSawtooth_def]
  have hfl : Measurable (fun x : ℝ ↦ (⌊x⁻¹⌋ : ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp measurable_inv)
  exact hfl.mul ((measurable_id.mul hfl).add measurable_id |>.sub measurable_const)

private lemma integrableOn_harmonicSawtooth_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (harmonicSawtooth x : ℂ))
      (Set.Ioc (0 : ℝ) 1) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (Set.Ioc (0 : ℝ) 1) := by
    have h := (hasMellin_one_Ioc hs).1
    rw [MellinConvergent] at h
    have h' : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) •
        Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) x) (Set.Ioc (0 : ℝ) 1) :=
      h.mono_set Set.Ioc_subset_Ioi_self
    refine h'.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    simp [Set.indicator_of_mem hx]
  refine hdom.norm.mono' ?_ ?_
  · have h1 : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const (Or.inl (by
        rw [Complex.ofReal_re]; exact hx.1))
    have h2 : AEStronglyMeasurable (fun x : ℝ ↦ (harmonicSawtooth x : ℂ))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (Complex.measurable_ofReal.comp measurable_harmonicSawtooth).aestronglyMeasurable
    exact h1.mul h2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hmem := harmonicSawtooth_mem_Icc hx
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hmem.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hmem.2

private lemma mellin_harmonicSawtooth_eq_setIntegral (s : ℂ) :
    mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) s =
      ∫ x in Set.Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) * (harmonicSawtooth x : ℂ) := by
  rw [mellin]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) • Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ)) t =
      ∫ t in Set.Ioi (0 : ℝ),
        Set.indicator (Set.Ioc (0 : ℝ) 1)
          (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (harmonicSawtooth x : ℂ)) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · simp [Set.indicator_of_mem ht]
    · simp [Set.indicator_of_notMem ht]
  rw [hcongr, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self]

/-- The Mellin transform of $w \cdot \mathbf{1}_{(0,1]}$ equals the interval integral
$\int_0^1 w(x) x^{s-1}\,dx$. -/
theorem mellin_harmonicSawtooth_eq_intervalIntegral (s : ℂ) :
    mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) s =
      ∫ x in (0 : ℝ)..1, (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [mellin_harmonicSawtooth_eq_setIntegral, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ mul_comm _ _

private lemma hasSum_sawtoothTerm_div {s : ℂ} (hs : 0 < s.re) :
    HasSum
      (fun n : ℕ ↦
        -(((n + 1 : ℂ) ^ (1 - s) - (n + 1 : ℂ) * (n + 2 : ℂ) ^ (-s) -
          s * (n + 1 : ℂ) ^ (-s)) / (s * (s + 1))))
      (mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hs1 : s ≠ -1 := by intro h; rw [h, neg_re, one_re] at hs; linarith
  have hint : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (harmonicSawtooth x : ℂ))
      (⋃ n : ℕ, sawtoothPiece n) := by
    rw [iUnion_sawtoothPiece]
    exact integrableOn_harmonicSawtooth_cpow hs
  have hsum := MeasureTheory.hasSum_integral_iUnion (ι := ℕ) (s := sawtoothPiece)
    (fun n ↦ measurableSet_Ioc) pairwise_disjoint_sawtoothPiece hint
  rw [iUnion_sawtoothPiece, ← mellin_harmonicSawtooth_eq_setIntegral] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hle : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1 : ∫ x in sawtoothPiece n, (x : ℂ) ^ (s - 1) * (harmonicSawtooth x : ℂ) =
      ∫ x in (1 / (((n + 1 : ℕ) : ℝ) + 1))..(1 / ((n + 1 : ℕ) : ℝ)),
        (((n + 1 : ℕ) : ℝ) * (x * ((n + 1 : ℕ) : ℝ) + x - 1) : ℂ) * (x : ℂ) ^ (s - 1) := by
    have heq1 : (1 / (((n + 1 : ℕ) : ℝ) + 1)) = 1 / ((n : ℝ) + 2) := by push_cast; ring
    have heq2 : (1 / ((n + 1 : ℕ) : ℝ)) = 1 / ((n : ℝ) + 1) := by push_cast; ring
    rw [heq1, heq2, intervalIntegral.integral_of_le hle, sawtoothPiece]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hx' : x ∈ Set.Ioc (1 / (((n + 1 : ℕ) : ℝ) + 1)) (1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [heq1, heq2]
      exact hx
    rw [harmonicSawtooth_eq_on_Ioc (Nat.succ_pos n) hx', mul_comm]
    push_cast
    rfl
  rw [h1, integral_sawtooth_subinterval (Nat.succ_pos n) hs0 hs1]
  have hcast1 : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
  have hcast2 : ((n + 1 : ℕ) : ℂ) + 1 = (n : ℂ) + 2 := by push_cast; ring
  rw [hcast2, hcast1]

/-- For $\mathrm{Re}(s) > 0$, the series $\sum_{n=1}^\infty (n(n+1)^{-s} - n^{1-s} + s n^{-s})$
is summable. -/
theorem summable_sawtoothTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ sawtoothTerm (n + 1) s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hs1 : s + 1 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hmul := (hasSum_sawtoothTerm_div hs).mul_left (s * (s + 1))
  refine (hmul.congr_fun fun n ↦ ?_).summable
  have hne : s * (s + 1) ≠ 0 := mul_ne_zero hs0 hs1
  simp only [sawtoothTerm_apply, Nat.cast_add, Nat.cast_one]
  have h2 : (n : ℂ) + 1 + 1 = (n : ℂ) + 2 := by ring
  rw [h2]
  field_simp [hne]
  ring

/-- Series expansion of the Mellin transform of the harmonic sawtooth map for
$\mathrm{Re}(s) > 0$. -/
theorem mellin_harmonicSawtooth_eq_tsum {s : ℂ} (hs : 0 < s.re) :
    mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) s =
      ∑' n : ℕ,
        -(((n + 1 : ℂ) ^ (1 - s) - (n + 1 : ℂ) * (n + 2 : ℂ) ^ (-s) -
          s * (n + 1 : ℂ) ^ (-s)) / (s * (s + 1))) :=
  (hasSum_sawtoothTerm_div hs).tsum_eq.symm

/-- Series expansion of $\int_0^1 w(x) x^{s-1}\,dx$ for $\mathrm{Re}(s) > 0$. -/
theorem integral_harmonicSawtooth_eq_tsum {s : ℂ} (hs : 0 < s.re) :
    ∫ x in (0 : ℝ)..1, (harmonicSawtooth x : ℂ) * (x : ℂ) ^ (s - 1) =
      ∑' n : ℕ,
        -(((n + 1 : ℂ) ^ (1 - s) - (n + 1 : ℂ) * (n + 2 : ℂ) ^ (-s) -
          s * (n + 1 : ℂ) ^ (-s)) / (s * (s + 1))) := by
  rw [← mellin_harmonicSawtooth_eq_intervalIntegral, mellin_harmonicSawtooth_eq_tsum hs]

/-- Relation between the Mellin transform of $w(x)$ and the infinite series $\zeta_w(s)$ on
$\mathrm{Re}(s) > 0$, $s \ne 1$. -/
theorem mellin_mul_eq_zetaWInf {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    s * ((s + 1) / (s - 1)) *
        mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) s =
      zetaWInf s := by
  have hs0 : s ≠ 0 := by intro h; rw [h, zero_re] at hs; exact lt_irrefl 0 hs
  have hsp1 : s + 1 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hmul := (hasSum_sawtoothTerm_div hs).mul_left (s * (s + 1))
  have hsum : HasSum (fun n : ℕ ↦ sawtoothTerm (n + 1) s)
      (s * (s + 1) *
        mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) s) := by
    refine hmul.congr_fun fun n ↦ ?_
    have hne : s * (s + 1) ≠ 0 := mul_ne_zero hs0 hsp1
    simp only [sawtoothTerm_apply, Nat.cast_add, Nat.cast_one]
    have h2 : (n : ℂ) + 1 + 1 = (n : ℂ) + 2 := by ring
    rw [h2]
    field_simp [hne]
    ring
  rw [zetaWInf_apply, hsum.tsum_eq]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']

private lemma sawtoothSum_eq_sum_range (N : ℕ) (s : ℂ) :
    sawtoothSum N s = ∑ n ∈ Finset.range N, sawtoothTerm (n + 1) s := by
  induction N with
  | zero => simp [sawtoothSum_apply]
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    simp only [sawtoothSum_apply] at ih ⊢
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_range_succ, ih, add_comm]

private lemma tendsto_zetaW_zetaWInf {s : ℂ} (hs : 0 < s.re) :
    Filter.Tendsto (fun N : ℕ ↦ zetaW N s) Filter.atTop (nhds (zetaWInf s)) := by
  have hsum := (summable_sawtoothTerm hs).hasSum.tendsto_sum_nat
  have h1 : Filter.Tendsto (fun N : ℕ ↦ sawtoothSum N s) Filter.atTop
      (nhds (∑' n : ℕ, sawtoothTerm (n + 1) s)) := by
    simpa only [sawtoothSum_eq_sum_range] using hsum
  simpa only [zetaW_apply, zetaWInf_apply] using h1.const_mul (s - 1)⁻¹

private lemma zetaWInf_eq_riemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    zetaWInf s = riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; rw [h, one_re] at hs; exact lt_irrefl 1 hs
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ zetaW N s) Filter.atTop (nhds (zetaWInf s)) :=
    tendsto_zetaW_zetaWInf hs0
  have hsumm : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
    have h0 := (Complex.summable_one_div_nat_cpow).mpr hs
    have h1 := (summable_nat_add_iff 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hpart : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
      Filter.atTop (nhds (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hnat := hsumm.hasSum.tendsto_sum_nat
    refine hnat.congr fun N ↦ ?_
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [Finset.sum_range_succ, hIcc, Finset.sum_insert hnot, ih, add_comm]
      simp [Complex.cpow_neg, one_div]
  have hrem : Filter.Tendsto (fun N : ℕ ↦ (N : ℂ) / ((s - 1) * (N + 1 : ℂ) ^ s))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Filter.Tendsto (fun N : ℕ ↦ ‖s - 1‖⁻¹ * ((N : ℝ) + 1) ^ (1 - s.re))
        Filter.atTop (nhds 0) := by
      have hpow : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (1 - s.re))
          Filter.atTop (nhds 0) := by
        have hadd : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop (tendsto_const_nhds (x := (1 : ℝ)))
        have hcomp := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp hadd
        simpa [Function.comp_def, neg_sub] using hcomp
      simpa using hpow.const_mul ‖s - 1‖⁻¹
    refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_) hdom
    rw [norm_div, norm_mul, Complex.norm_natCast]
    have hnorm_pow : ‖(N + 1 : ℂ) ^ s‖ = ((N : ℝ) + 1) ^ s.re := by
      have hcast : (N + 1 : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    rw [hnorm_pow]
    have hne : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1)
    have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ s.re := by positivity
    calc (N : ℝ) / (‖s - 1‖ * ((N : ℝ) + 1) ^ s.re)
        ≤ ((N : ℝ) + 1) / (‖s - 1‖ * ((N : ℝ) + 1) ^ s.re) := by
          gcongr; linarith
      _ = ‖s - 1‖⁻¹ * (((N : ℝ) + 1) / ((N : ℝ) + 1) ^ s.re) := by ring
      _ = ‖s - 1‖⁻¹ * ((N : ℝ) + 1) ^ (1 - s.re) := by
          congr 1
          rw [Real.rpow_sub (by positivity), Real.rpow_one]
  have hlim2 : Filter.Tendsto (fun N : ℕ ↦ zetaW N s) Filter.atTop (nhds (riemannZeta s)) := by
    have hadd := hpart.add hrem
    rw [add_zero] at hadd
    exact hadd.congr fun N ↦ (zetaW_eq_partial_sum_add N hs1).symm
  exact tendsto_nhds_unique hlim1 hlim2

private lemma differentiableAt_mellin_harmonicSawtooth {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ
      (mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ)))) s := by
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))
  have hf_norm : ∀ x : ℝ, ‖f x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · simp only [f, Set.indicator_of_mem hx, Complex.norm_real]
      have hmem := harmonicSawtooth_mem_Icc hx
      rw [Real.norm_of_nonneg hmem.1]
      exact hmem.2
    · simp [f, Set.indicator_of_notMem hx]
  have hloc_all : LocallyIntegrable f volume := by
    intro x
    refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (x - 1) (x + 1)) :=
      integrableOn_const (by simp)
    refine hconst.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact ((Complex.measurable_ofReal.comp measurable_harmonicSawtooth).indicator
        measurableSet_Ioc).aestronglyMeasurable
    · exact hf_norm y
  have hloc : LocallyIntegrableOn f (Set.Ioi (0 : ℝ)) := hloc_all.locallyIntegrableOn _
  have hf_top : f =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-(s.re + 1))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with t ht
    have hnot : t ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ not_le.mpr ht h.2
    simp only [f, Set.indicator_of_notMem hnot, norm_zero]
    positivity
  have hf_bot : f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(0 : ℝ))) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t _
    simpa [Real.rpow_zero] using hf_norm t
  exact mellin_differentiableAt_of_isBigO_rpow hloc hf_top (by linarith) hf_bot hs

private lemma isPreconnected_rightHalfPlane_diff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ ({1} : Set ℂ)) := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ ({1} : Set ℂ)
  have h2 : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have hpath : IsPathConnected U := by
    refine ⟨2, h2, fun z hz ↦ ?_⟩
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    have hjoin_im : ∀ w : ℂ, 0 < w.re → w.im ≠ 0 → JoinedIn U w 2 := by
      intro w hw_re hw_im
      refine ⟨{
        toFun := fun t ↦ ((1 - (t : ℝ) : ℝ) : ℂ) * w + ((t : ℝ) : ℂ) * (2 : ℂ)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }, fun t ↦ ?_⟩
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      refine ⟨?_, ?_⟩
      · change 0 < (((1 - (t : ℝ) : ℝ) : ℂ) * w + ((t : ℝ) : ℂ) * (2 : ℂ)).re
        simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, re_ofNat]
        by_cases ht : (t : ℝ) = 0
        · rw [ht]; linarith
        · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          have h1 : 0 ≤ (1 - (t : ℝ)) * w.re := mul_nonneg (by linarith) hw_re.le
          linarith
      · intro heq
        change ((1 - (t : ℝ) : ℝ) : ℂ) * w + ((t : ℝ) : ℂ) * (2 : ℂ) = 1 at heq
        have him := congr_arg Complex.im heq
        simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, im_ofNat,
          mul_zero, one_im] at him
        have ht1' : (t : ℝ) = 1 := by
          rcases mul_eq_zero.mp him with h | h
          · linarith
          · exact absurd h hw_im
        have hre := congr_arg Complex.re heq
        simp only [ht1', sub_self, ofReal_zero, zero_mul, zero_add, ofReal_one, one_mul,
          re_ofNat, one_re] at hre
        norm_num at hre
    by_cases hzim : z.im ≠ 0
    · exact (hjoin_im z hz_re hzim).symm
    · push Not at hzim
      have hz_re_ne : z.re ≠ 1 := by
        intro hre
        apply hz_ne
        exact Complex.ext hre (by simp [hzim])
      have hseg : JoinedIn U z (z + Complex.I) := by
        refine ⟨{
          toFun := fun t ↦ z + ((t : ℝ) : ℂ) * Complex.I
          continuous_toFun := by fun_prop
          source' := by simp
          target' := by simp }, fun t ↦ ?_⟩
        refine ⟨?_, ?_⟩
        · change 0 < (z + ((t : ℝ) : ℂ) * Complex.I).re
          simp [hz_re]
        · intro heq
          change z + ((t : ℝ) : ℂ) * Complex.I = 1 at heq
          have hre := congr_arg Complex.re heq
          simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, one_re] at hre
          exact hz_re_ne hre
      have hzI_re : 0 < (z + Complex.I).re := by simp [hz_re]
      have hzI_im : (z + Complex.I).im ≠ 0 := by simp [hzim]
      exact (hseg.trans (hjoin_im (z + Complex.I) hzI_re hzI_im)).symm
  exact hpath.isConnected.isPreconnected

/-- On the right half-plane $\mathrm{Re}(s) > 0$, $s \ne 1$, the infinite series $\zeta_w(s)$
coincides with the Riemann zeta function $\zeta(s)$. -/
theorem zetaWInf_eq_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaWInf s = riemannZeta s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re} \ ({1} : Set ℂ)
  let F : ℂ → ℂ := fun z ↦
    z * ((z + 1) / (z - 1)) *
      mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) z
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w * ((w + 1) / (w - 1))) z := by
      refine differentiableAt_id.mul ((differentiableAt_id.add (differentiableAt_const 1)).div
        (differentiableAt_id.sub (differentiableAt_const 1)) hz1)
    exact (h1.mul (differentiableAt_mellin_harmonicSawtooth hz.1)).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F U := hF_diff.analyticOnNhd hU_open
  have hZ_an : AnalyticOnNhd ℂ riemannZeta U :=
    analyticOn_riemannZeta.mono fun z hz ↦ hz.2
  have h2_mem : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have hEq_nhds : F =ᶠ[𝓝 (2 : ℂ)] riemannZeta := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
    have hz0 : 0 < z.re := by linarith
    have hz1 : z ≠ 1 := by intro h; rw [h, one_re] at hz; exact lt_irrefl 1 hz
    change z * ((z + 1) / (z - 1)) *
      mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) z =
      riemannZeta z
    rw [mellin_mul_eq_zetaWInf hz0 hz1, zetaWInf_eq_riemannZeta_of_one_lt_re hz]
  have hEqOn := hF_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
    isPreconnected_rightHalfPlane_diff_one h2_mem hEq_nhds
  rw [← mellin_mul_eq_zetaWInf hs hs1]
  exact hEqOn ⟨hs, hs1⟩

/-- The Mellin transform representation of the Riemann zeta function:
$s \frac{s+1}{s-1} \mathcal{M}[w \cdot \mathbf{1}_{(0,1]}](s) = \zeta(s)$
for $\mathrm{Re}(s) > 0$ and $s \ne 1$. -/
theorem mellin_harmonicSawtooth_eq_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    s * ((s + 1) / (s - 1)) *
        mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ (harmonicSawtooth x : ℂ))) s =
      riemannZeta s := by
  rw [mellin_mul_eq_zetaWInf hs hs1, zetaWInf_eq_riemannZeta hs hs1]

/-! ### Polygamma representation for positive integers `s ≥ 2` -/

/-- Polygamma form of $\zeta_w(N; s)$ for integer arguments $s \ge 2$:
$\zeta_w(N; s) = \frac{N}{(s-1)(N+1)^s} - \frac{\cos(\pi s) \Psi(s-1, N+1)}{\Gamma(s)} + \zeta(s)$.
-/
theorem zetaW_nat_eq_polygamma (N : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    zetaW N (s : ℂ) =
      (N : ℂ) / (((s : ℂ) - 1) * (N + 1 : ℂ) ^ (s : ℂ)) -
        Complex.cos (Real.pi * (s : ℂ)) * Complex.polygamma (s - 1) (N + 1 : ℂ) /
          Complex.Gamma (s : ℂ) +
        riemannZeta (s : ℂ) := by
  have hs1 : (s : ℂ) ≠ 1 := by exact_mod_cast (show s ≠ 1 by omega)
  have hs_re : (1 : ℝ) < (s : ℂ).re := by simp only [natCast_re, Nat.one_lt_cast]; omega
  rw [zetaW_eq_partial_sum_add N hs1]
  have hsumm : Summable (fun k : ℕ ↦ 1 / ((k : ℂ) + 1) ^ (s : ℂ)) := by
    have h0 := (Complex.summable_one_div_nat_cpow).mpr hs_re
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h0
  have hsplit : riemannZeta (s : ℂ) =
      (∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) ^ (s : ℂ)) +
        ∑' k : ℕ, 1 / ((N + 1 : ℂ) + (k : ℂ)) ^ (s : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re, ← hsumm.sum_add_tsum_nat_add N]
    congr 1
    refine tsum_congr fun k ↦ ?_
    congr 1
    push_cast
    ring_nf
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-(s : ℂ)) =
      ∑ k ∈ Finset.range M, 1 / ((k : ℂ) + 1) ^ (s : ℂ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, Finset.sum_range_succ, ih, add_comm]
      simp [Complex.cpow_neg, one_div]
  have hm1 : 1 ≤ s - 1 := by omega
  have hm_succ : s - 1 + 1 = s := by omega
  have hz : ∀ k : ℕ, (N + 1 : ℂ) + (k : ℂ) ≠ 0 := by
    intro k h
    have hre := congr_arg Complex.re h
    simp at hre
    linarith
  have hpg := Complex.hasSum_polygamma hm1 hz
  have hpg_tsum : Complex.polygamma (s - 1) (N + 1 : ℂ) =
      (-1 : ℂ) ^ s * (((s - 1).factorial : ℕ) : ℂ) *
        ∑' k : ℕ, 1 / ((N + 1 : ℂ) + (k : ℂ)) ^ (s : ℂ) := by
    rw [← hpg.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [hm_succ, Complex.cpow_natCast]
    ring
  have hcos : Complex.cos (Real.pi * (s : ℂ)) = (-1 : ℂ) ^ s := by
    have h : (Real.pi : ℂ) * (s : ℂ) = (((s : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast; ring
    rw [h, ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast
    rfl
  have hgamma : Complex.Gamma (s : ℂ) = (((s - 1).factorial : ℕ) : ℂ) := by
    have hcast : (s : ℂ) = ((s - 1 : ℕ) : ℂ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hcast, Complex.Gamma_nat_eq_factorial]
  have hfac_ne : (((s - 1).factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (s - 1)
  have htail : Complex.cos (Real.pi * (s : ℂ)) * Complex.polygamma (s - 1) (N + 1 : ℂ) /
      Complex.Gamma (s : ℂ) = ∑' k : ℕ, 1 / ((N + 1 : ℂ) + (k : ℂ)) ^ (s : ℂ) := by
    rw [hcos, hpg_tsum, hgamma]
    have hsq : ((-1 : ℂ) ^ s) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp [hfac_ne]
    calc ((-1 : ℂ) ^ s) ^ 2 * (∑' k : ℕ, 1 / ((N + 1 : ℂ) + (k : ℂ)) ^ (s : ℂ))
        = 1 * (∑' k : ℕ, 1 / ((N + 1 : ℂ) + (k : ℂ)) ^ (s : ℂ)) := by rw [hsq]
      _ = ∑' k : ℕ, 1 / ((N + 1 : ℂ) + (k : ℂ)) ^ (s : ℂ) := one_mul _
  rw [hpart N, htail]
  linear_combination -hsplit

/-! ### Limits of `zetaW` in `N`, `s`, and integer arguments `n` -/

/-- Convergence of the truncated zeta function $\zeta_w(N; s) \to \zeta(s)$ as $N \to \infty$
for $\mathrm{Re}(s) > 0$ and $s \ne 1$. -/
theorem tendsto_zetaW_atTop {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Filter.Tendsto (fun N : ℕ ↦ zetaW N s) Filter.atTop (nhds (riemannZeta s)) := by
  rw [← zetaWInf_eq_riemannZeta hs hs1]
  exact tendsto_zetaW_zetaWInf hs

private lemma continuousAt_zetaW (N : ℕ) {s : ℂ} (hs : s ≠ 1) :
    ContinuousAt (fun z : ℂ ↦ zetaW N z) s := by
  have hsum : Continuous (fun z : ℂ ↦ sawtoothSum N z) := by
    have : (fun z : ℂ ↦ sawtoothSum N z) =
        fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 N,
          ((n : ℂ) * ((n + 1 : ℂ) ^ (-z)) - (n : ℂ) ^ (1 - z) + z * (n : ℂ) ^ (-z)) := by
      ext z; simp [sawtoothSum_apply, sawtoothTerm_apply]
    rw [this]
    have hterm : ∀ n ∈ Finset.Icc 1 N, Continuous (fun z : ℂ ↦
        (n : ℂ) * ((n + 1 : ℂ) ^ (-z)) - (n : ℂ) ^ (1 - z) + z * (n : ℂ) ^ (-z)) := by
      intro n hn
      have hn_re : 0 < (n : ℂ).re := by
        have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        simp only [natCast_re, Nat.cast_pos]; omega
      have hn1_re : 0 < ((n : ℂ) + 1).re := by
        simp only [add_re, natCast_re, one_re]; positivity
      have hc1 : Continuous (fun z : ℂ ↦ (n + 1 : ℂ) ^ (-z)) :=
        continuous_const.cpow continuous_neg fun _ ↦ Or.inl hn1_re
      have hc2 : Continuous (fun z : ℂ ↦ (n : ℂ) ^ (1 - z)) :=
        continuous_const.cpow (continuous_const.sub continuous_id) fun _ ↦ Or.inl hn_re
      have hc3 : Continuous (fun z : ℂ ↦ (n : ℂ) ^ (-z)) :=
        continuous_const.cpow continuous_neg fun _ ↦ Or.inl hn_re
      exact ((continuous_const.mul hc1).sub hc2).add (continuous_id.mul hc3)
    suffices ∀ S : Finset ℕ,
        (∀ n ∈ S, Continuous (fun z : ℂ ↦
          (n : ℂ) * ((n + 1 : ℂ) ^ (-z)) - (n : ℂ) ^ (1 - z) + z * (n : ℂ) ^ (-z))) →
        Continuous (fun z : ℂ ↦ ∑ n ∈ S,
          ((n : ℂ) * ((n + 1 : ℂ) ^ (-z)) - (n : ℂ) ^ (1 - z) + z * (n : ℂ) ^ (-z))) from
      this _ hterm
    intro S
    induction S using Finset.induction with
    | empty => intro _; simpa using continuous_const
    | @insert a t ha ih =>
      intro h
      have h1 := h a (Finset.mem_insert_self a t)
      have h2 := ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
      simp only [Finset.sum_insert ha]
      exact h1.add h2
  have hinv : ContinuousAt (fun z : ℂ ↦ (z - 1)⁻¹) s :=
    (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs)
  have heq : (fun z : ℂ ↦ zetaW N z) = fun z : ℂ ↦ (z - 1)⁻¹ * sawtoothSum N z := by
    ext z; exact zetaW_apply N z
  rw [heq]
  exact hinv.mul hsum.continuousAt

/-- Real zero limit $\lim_{s \to -1} \zeta_w(N; s) = 0$. -/
theorem tendsto_zetaW_neg_one (N : ℕ) :
    Filter.Tendsto (fun s : ℂ ↦ zetaW N s) (nhds (-1)) (nhds 0) := by
  have h := (continuousAt_zetaW N (by norm_num : (-1 : ℂ) ≠ 1)).tendsto
  rwa [zetaW_neg_one] at h

/-- Real zero limit $\lim_{s \to 0} \zeta_w(N; s) = 0$. -/
theorem tendsto_zetaW_zero (N : ℕ) :
    Filter.Tendsto (fun s : ℂ ↦ zetaW N s) (nhds 0) (nhds 0) := by
  have h := (continuousAt_zetaW N (by norm_num : (0 : ℂ) ≠ 1)).tendsto
  rwa [zetaW_zero] at h

/-- Limit of $\zeta_w(N; n)$ as $N \to \infty$ for integer $n \ge 2$. -/
theorem tendsto_zetaW_nat_N {n : ℕ} (hn : 2 ≤ n) :
    Filter.Tendsto (fun N : ℕ ↦ zetaW N (n : ℂ)) Filter.atTop (nhds (riemannZeta (n : ℂ))) :=
  tendsto_zetaW_atTop (by simp only [natCast_re, Nat.cast_pos]; omega)
    (by exact_mod_cast (show n ≠ 1 by omega))

/-- Limit of $\zeta_w(N; n)$ as $n \to \infty$ for fixed $N \ge 1$. -/
theorem tendsto_zetaW_nat_n {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (fun n : ℕ ↦ zetaW N (n : ℂ)) Filter.atTop (nhds 1) := by
  have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  have hsum_zero : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 2 N, (k : ℂ) ^ (-(n : ℂ)))
      Filter.atTop (nhds 0) := by
    have hterm : ∀ k ∈ Finset.Icc 2 N,
        Filter.Tendsto (fun n : ℕ ↦ (k : ℂ) ^ (-(n : ℂ))) Filter.atTop (nhds 0) := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnorm : ‖((k : ℂ)⁻¹)‖ < 1 := by
        rw [norm_inv, Complex.norm_natCast]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < k by omega))
      have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
      refine hpow.congr fun n ↦ ?_
      rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow]
    suffices ∀ S : Finset ℕ,
        (∀ k ∈ S, Filter.Tendsto (fun n : ℕ ↦ (k : ℂ) ^ (-(n : ℂ))) Filter.atTop (nhds 0)) →
        Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ S, (k : ℂ) ^ (-(n : ℂ))) Filter.atTop (nhds 0) from
      this _ hterm
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro h
      have h1 := h a (Finset.mem_insert_self a t)
      have h2 := ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
      simpa only [Finset.sum_insert ha, zero_add] using h1.add h2
  have hrem_zero : Filter.Tendsto
      (fun n : ℕ ↦ (N : ℂ) / (((n : ℂ) - 1) * (N + 1 : ℂ) ^ (n : ℂ)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hN1_lt : ((N : ℝ) + 1)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < N + 1 by omega))
    have hdom : Filter.Tendsto (fun n : ℕ ↦ (N : ℝ) * ((N : ℝ) + 1)⁻¹ ^ n)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hN1_lt).const_mul (N : ℝ)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.cpow_natCast, norm_pow]
    have hnorm_N1 : ‖(N + 1 : ℂ)‖ = (N : ℝ) + 1 := by
      have : (N + 1 : ℂ) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_n1 : (1 : ℝ) ≤ ‖(n : ℂ) - 1‖ := by
      have : (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith)]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hnorm_N1]
    have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ n := by positivity
    calc (N : ℝ) / (‖(n : ℂ) - 1‖ * ((N : ℝ) + 1) ^ n)
        ≤ (N : ℝ) / (1 * ((N : ℝ) + 1) ^ n) := by
          gcongr
      _ = (N : ℝ) * ((N : ℝ) + 1)⁻¹ ^ n := by
          rw [one_mul, inv_pow, div_eq_mul_inv]
  have hcomb : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℂ) + (∑ k ∈ Finset.Icc 2 N, (k : ℂ) ^ (-(n : ℂ))) +
        (N : ℂ) / (((n : ℂ) - 1) * (N + 1 : ℂ) ^ (n : ℂ)))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.add hsum_zero).add hrem_zero
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn1 : (n : ℂ) ≠ 1 := by exact_mod_cast (show n ≠ 1 by omega)
  rw [zetaW_eq_partial_sum_add N hn1, hIcc, Finset.sum_insert hnot1]
  simp

/-! ### Counterexamples on the closed left half-plane `Re(s) ≤ 0` -/

/-- At $s = 0$, the infinite series vanishes ($\zeta_w(0) = 0$) whereas $\zeta(0) = -1/2$,
refuting the claimed identity $\zeta_w(s) = \zeta(s)$ outside negative integers. -/
theorem zetaWInf_zero_ne_riemannZeta_zero : zetaWInf 0 ≠ riemannZeta 0 := by
  have hzero : zetaWInf 0 = 0 := by
    rw [zetaWInf_apply]
    simp [sawtoothTerm_apply]
  rw [hzero, riemannZeta_zero]
  norm_num

/-- Since $\zeta_w(N; 0) = 0$ for every $N$, $\lim_{N \to \infty} \zeta_w(N; 0) = 0 \ne \zeta(0)$.
-/
theorem not_tendsto_zetaW_zero_riemannZeta_zero :
    ¬ Filter.Tendsto (fun N : ℕ ↦ zetaW N 0) Filter.atTop (nhds (riemannZeta 0)) := by
  intro h
  have h0 : Filter.Tendsto (fun N : ℕ ↦ zetaW N 0) Filter.atTop (nhds 0) := by
    simpa only [zetaW_zero] using tendsto_const_nhds
  have heq : (0 : ℂ) = riemannZeta 0 := tendsto_nhds_unique h0 h
  rw [riemannZeta_zero] at heq
  norm_num at heq

private lemma neg_sawtoothTerm_neg_half_re {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * Real.sqrt n) ≤ -(sawtoothTerm n (-1 / 2 : ℂ)).re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpow_half : ∀ x : ℝ, 0 ≤ x → ((x : ℂ) ^ ((1 / 2 : ℝ) : ℂ)) = (Real.sqrt x : ℂ) := by
    intro x hx
    rw [← Complex.ofReal_cpow hx, Real.sqrt_eq_rpow]
  have hterm : (sawtoothTerm n (-1 / 2 : ℂ)).re =
      (n : ℝ) * Real.sqrt ((n : ℝ) + 1) - (n : ℝ) * Real.sqrt (n : ℝ) -
        (1 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
    rw [sawtoothTerm_apply]
    have h1 : (n + 1 : ℂ) ^ (-(-1 / 2 : ℂ)) = (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
      have he : -(-1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      have hc : (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [he, hc, hpow_half _ hn1_pos.le]
    have h2 : (n : ℂ) ^ (-(-1 / 2 : ℂ)) = (Real.sqrt (n : ℝ) : ℂ) := by
      have he : -(-1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [he, ← Complex.ofReal_natCast, hpow_half _ hn_pos.le]
    have h3 : (n : ℂ) ^ (1 - (-1 / 2 : ℂ)) = (n : ℂ) * (Real.sqrt (n : ℝ) : ℂ) := by
      have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have he : (1 : ℂ) - (-1 / 2 : ℂ) = 1 + (-(-1 / 2 : ℂ)) := by ring
      rw [he, Complex.cpow_add _ _ hne, Complex.cpow_one, h2]
    rw [h1, h2, h3]
    simp only [sub_re, add_re, mul_re, natCast_re, natCast_im, ofReal_re, ofReal_im,
      zero_mul, sub_zero, div_ofNat_re, neg_re, one_re, div_ofNat_im, neg_im, one_im,
      zero_div, neg_zero]
    ring
  rw [hterm]
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have hprod : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 / 2 := by
    have hle : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≤ (n : ℝ) + 1 / 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rwa [← Real.sqrt_mul hn_pos.le]
  have hden_pos : 0 < Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) + (n : ℝ) + 1 / 2 := by
    positivity
  have hden_le : Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) + (n : ℝ) + 1 / 2 ≤ 3 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdiff : -((n : ℝ) * Real.sqrt ((n : ℝ) + 1) - (n : ℝ) * Real.sqrt (n : ℝ) -
      (1 / 2 : ℝ) * Real.sqrt (n : ℝ)) =
      Real.sqrt (n : ℝ) / (4 * (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) +
        (n : ℝ) + 1 / 2)) := by
    have hmul : (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) - ((n : ℝ) + 1 / 2)) *
        (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) + (n : ℝ) + 1 / 2) = -1 / 4 := by
      have hs1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      have hs2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hn1_pos.le
      nlinarith [sq_nonneg (Real.sqrt (n : ℝ)), sq_nonneg (Real.sqrt ((n : ℝ) + 1))]
    have hfactor : (n : ℝ) * Real.sqrt ((n : ℝ) + 1) - (n : ℝ) * Real.sqrt (n : ℝ) -
        (1 / 2 : ℝ) * Real.sqrt (n : ℝ) =
        Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) - ((n : ℝ) + 1 / 2)) := by
      have hs1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith
    rw [hfactor]
    field_simp [hden_pos.ne']
    nlinarith
  rw [hdiff]
  have hstep1 : Real.sqrt (n : ℝ) / (12 * (n : ℝ)) ≤
      Real.sqrt (n : ℝ) / (4 * (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) +
        (n : ℝ) + 1 / 2)) := by
    have h4 :
        4 * (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) + 1) + (n : ℝ) + 1 / 2) ≤ 12 * (n : ℝ) := by
      linarith
    exact div_le_div_of_nonneg_left hsq_pos.le (by positivity) h4
  have hstep2 : 1 / (12 * Real.sqrt (n : ℝ)) = Real.sqrt (n : ℝ) / (12 * (n : ℝ)) := by
    have hs1 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hsq_pos.ne', hn_pos.ne']
    linarith
  linarith

/-- At $s = -1/2$, the real part of $\zeta_w(N; -1/2)$ diverges to $+\infty$ as $N \to \infty$,
so $\zeta_w(N; -1/2)$ does not converge to $\zeta(-1/2)$. -/
theorem not_tendsto_zetaW_neg_half :
    ¬ Filter.Tendsto (fun N : ℕ ↦ zetaW N (-1 / 2 : ℂ)) Filter.atTop
        (nhds (riemannZeta (-1 / 2 : ℂ))) := by
  intro hlim
  have hre_lim : Filter.Tendsto (fun N : ℕ ↦ (zetaW N (-1 / 2 : ℂ)).re) Filter.atTop
      (nhds (riemannZeta (-1 / 2 : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp hlim
  have hlb : ∀ N : ℕ, 1 ≤ N → Real.sqrt (N : ℝ) / 18 ≤ (zetaW N (-1 / 2 : ℂ)).re := by
    intro N hN
    have hcoeff : ((-1 / 2 : ℂ) - 1)⁻¹ = ((-2 / 3 : ℝ) : ℂ) := by
      push_cast; norm_num
    have hre_eq : (zetaW N (-1 / 2 : ℂ)).re =
        (2 / 3 : ℝ) * ∑ n ∈ Finset.Icc 1 N, -(sawtoothTerm n (-1 / 2 : ℂ)).re := by
      rw [zetaW_apply, hcoeff, sawtoothSum_apply]
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_sum,
        Finset.sum_neg_distrib]
      ring
    rw [hre_eq]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsum_lb : (N : ℝ) * (1 / (12 * Real.sqrt (N : ℝ))) ≤
        ∑ n ∈ Finset.Icc 1 N, -(sawtoothTerm n (-1 / 2 : ℂ)).re := by
      have hcard : (N : ℝ) * (1 / (12 * Real.sqrt (N : ℝ))) =
          ∑ _n ∈ Finset.Icc 1 N, (1 / (12 * Real.sqrt (N : ℝ))) := by
        simp [Finset.sum_const, Nat.card_Icc]
      rw [hcard]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hnN)
      have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      calc 1 / (12 * Real.sqrt (N : ℝ))
          ≤ 1 / (12 * Real.sqrt (n : ℝ)) := by gcongr
        _ ≤ -(sawtoothTerm n (-1 / 2 : ℂ)).re := neg_sawtoothTerm_neg_half_re hn1
    have hsimp : (2 / 3 : ℝ) * ((N : ℝ) * (1 / (12 * Real.sqrt (N : ℝ)))) =
        Real.sqrt (N : ℝ) / 18 := by
      have hsN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      field_simp [hsqN_pos.ne']
      linarith
    linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (zetaW N (-1 / 2 : ℂ)).re < (riemannZeta (-1 / 2 : ℂ)).re + 1 :=
    hre_lim.eventually (gt_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  set M : ℝ := max (riemannZeta (-1 / 2 : ℂ)).re 0 + 1
  set N : ℕ := max (max N₀ 1) (Nat.ceil ((18 * M) ^ 2) + 1)
  have hN_ge : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_big : (18 * M) ^ 2 < (N : ℝ) := by
    have hceil : (18 * M) ^ 2 ≤ (Nat.ceil ((18 * M) ^ 2) : ℝ) := Nat.le_ceil _
    have hle : ((Nat.ceil ((18 * M) ^ 2) + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_max_right (max N₀ 1) _)
    push_cast at hle
    linarith
  have hsq_gt : 18 * M < Real.sqrt (N : ℝ) := by
    have hM_pos : 0 < 18 * M := by positivity
    rw [← Real.sqrt_sq hM_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hN_big
  have h1 := hN₀ N hN_ge
  have h2 := hlb N hN1
  have h3 : (riemannZeta (-1 / 2 : ℂ)).re + 1 ≤ M := by
    simp only [M]; linarith [le_max_left (riemannZeta (-1 / 2 : ℂ)).re 0]
  linarith

end Papers.arxiv_1210_7357
