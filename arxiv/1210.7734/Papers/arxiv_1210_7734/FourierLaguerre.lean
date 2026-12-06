module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Askour, "Phase deformed magnetic Berezin
   transforms on $\mathbb{C}^{n}$: A formula representing phase deformed magnetic Berezin
   transforms as functions of the magnetic Laplacian on $\mathbb{C}^{n}$", arXiv:1210.7734 (v1),
   https://arxiv.org/abs/1210.7734. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1210_7734.Boundedness
public import PaperLib.Analysis.OrthogonalPolynomials.LaguerreLinearization

import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
import PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.Defs
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Fourier–Laguerre Expansions, Borel Symbols, and Convergence Estimates (Theorems 3.1–3.2)

Scalar, kernel, Borel-symbol, and convergence results from Section 3 (lines 318–668) of N. Askour
(`arXiv:1210.7734v1`) under standard Lean axioms:
1. Damped Laguerre product coefficients, decay, and Remark 3.1 / eq. (3.12) (`main.tex` lines
   361, 594–603).
2. Repaired Theorem 3.1 Borel symbol `deformedBerezinSymbol3F2`, eq. (3.13),
   `Hypergeometric.terminatingGeneralized` bridge, and literal eqs. (1.10)/(3.9) mismatches.
3. Theorem 3.2 Borel symbol `deformedBerezinSymbol2F1`, eq. (3.45), coincidence on `ℕ`, and
   uniform boundedness.
4. Convergence estimates eqs. (3.11), (3.26)–(3.28), (3.39)–(3.40) and termwise Fubini identity.
-/

public section

namespace Papers.arxiv_1210_7734

open MeasureTheory Complex Filter Finset
open scoped ENNReal NNReal Topology

/-! ### 0. Shared Private Bounds and Measure Helpers -/
private lemma nat_sub_one_gt_neg_one (n : ℕ) [NeZero n] : -1 < (n : ℝ) - 1 := by
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le; linarith
private lemma gamma_nat_pos (n : ℕ) [NeZero n] : 0 < Real.Gamma n :=
  Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n))
private lemma one_le_choose_add_sub_one (n : ℕ) (k : ℕ) :
    (1 : ℝ) ≤ ((k + (n - 1)).choose k : ℝ) := by
  rw [add_comm k (n - 1)]; exact_mod_cast Nat.choose_pos (Nat.le_add_left k (n - 1))
private lemma gamma_add_div_fact_eq_mul_choose (n : ℕ) [NeZero n] (k : ℕ) :
    Real.Gamma (n + k) / (k.factorial : ℝ) = Real.Gamma n * ((k + (n - 1)).choose k : ℝ) := by
  rw [add_comm k (n - 1), ← pochhammerNat_div_factorial_eq_choose,
    pochhammerNat_eq_Gamma_div_Gamma]; field_simp [(gamma_nat_pos n).ne']
private lemma choose_add_sub_one_le (n : ℕ) [NeZero n] (k : ℕ) :
    ((k + (n - 1)).choose k : ℝ) ≤ (n : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1) := by
  rw [← Nat.choose_symm (Nat.le_add_right k (n - 1)), Nat.add_sub_cancel_left]
  have hkn : ((k + (n - 1) : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * n := by exact_mod_cast
    (by nlinarith [NeZero.one_le (n := n), Nat.sub_add_cancel (NeZero.one_le (n := n))] :
      k + (n - 1) ≤ (k + 1) * n)
  exact ((by exact_mod_cast Nat.choose_le_pow (k + (n - 1)) (n - 1) : ((k + (n - 1)).choose
      (n - 1) : ℝ) ≤ ((k + (n - 1) : ℕ) : ℝ) ^ (n - 1)).trans <| (pow_le_pow_left₀ (by positivity)
    hkn (n - 1)).trans_eq (by rw [mul_pow, mul_comm]))
private lemma abs_eval_genLaguerre_sub_one_le (n : ℕ) [NeZero n] (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x| ≤
      ((k + (n - 1)).choose k : ℝ) * Real.exp (x / 2) := by
  rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub NeZero.one_le, Nat.cast_one]]
  exact Polynomial.abs_eval_genLaguerre_nat_le_choose_mul_exp (n - 1) k hx
private lemma laguerre_exp_half_prod_bound {n : ℕ} [NeZero n] (z : EuclideanSpace ℂ (Fin n))
    (k : ℕ) : Integrable (fun w : EuclideanSpace ℂ (Fin n) ↦ (Real.exp (-‖z - w‖ ^ 2 / 2) *
        |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2)|) *
        Real.exp (-‖w‖ ^ 2 / 2)) volume ∧
      ∫ w : EuclideanSpace ℂ (Fin n), (Real.exp (-‖z - w‖ ^ 2 / 2) *
          |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2)|) *
          Real.exp (-‖w‖ ^ 2 / 2) ≤ Real.pi ^ n * Real.sqrt (((k + (n - 1)).choose k : ℝ)) := by
  let f₀ : EuclideanSpace ℂ (Fin n) → ℝ := fun ξ ↦
    Real.exp (-‖ξ‖ ^ 2 / 2) * |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖ξ‖ ^ 2)|
  have hsq : ∀ x : ℝ, Real.exp (-x / 2) ^ 2 = Real.exp (-x) := fun x ↦ by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hf₀ : (fun ξ ↦ f₀ ξ ^ 2) = fun ξ ↦ Real.exp (-‖ξ‖ ^ 2) *
      ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖ξ‖ ^ 2)) ^ 2 :=
    funext fun ξ ↦ by dsimp [f₀]; rw [mul_pow, hsq, sq_abs]
  have h0 : MemLp f₀ 2 volume := (memLp_two_iff_integrable_sq <| by dsimp [f₀]; fun_prop).mpr <|
    hf₀ ▸ ((integrable_magneticBerezinConvKernel (n := n) k).const_mul ((Real.pi ^ n *
      pochhammerNat n k) / (k.factorial : ℝ))).congr (Eventually.of_forall fun _ ↦ by
      have h1 := pow_ne_zero n Real.pi_pos.ne'; have h2 := pochhammerNat_ne_zero (n := n) k
      have h3 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      dsimp only; rw [magneticBerezinConvKernel_apply]; field_simp [h1, h2, h3])
  have hz : MemLp (fun w ↦ f₀ (z - w)) 2 volume := (show (fun w ↦ f₀ (z - w)) = fun w ↦
    f₀ (-(w - z)) by ext w; rw [neg_sub]) ▸ h0.comp_measurePreserving
      ((Measure.measurePreserving_neg volume).comp (measurePreserving_sub_right volume z))
  have hg : MemLp (fun w : EuclideanSpace ℂ (Fin n) ↦ Real.exp (-‖w‖ ^ 2 / 2)) 2 volume :=
    (memLp_two_iff_integrable_sq <| by fun_prop).mpr <| (integrable_exp_neg_norm_sq n).congr
      (Eventually.of_forall fun w ↦ (hsq _).symm)
  have hhold := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (by simpa using hz) (by simpa using hg)
  simp only [Real.norm_of_nonneg (by positivity : 0 ≤ f₀ _),
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_two] at hhold
  rw [integral_sub_left_eq_self (fun ξ ↦ f₀ ξ ^ 2) volume z, hf₀,
    integral_exp_neg_norm_sq_mul_genLaguerre_sq, show (fun w : EuclideanSpace ℂ (Fin n) ↦
      Real.exp (-‖w‖ ^ 2 / 2) ^ 2) = fun w ↦ Real.exp (-‖w‖ ^ 2) from funext fun w ↦ hsq _,
    integral_exp_neg_norm_sq, pochhammerNat_div_factorial_eq_choose, add_comm (n - 1) k,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul (pow_nonneg Real.pi_pos.le n)]
    at hhold
  exact ⟨hz.integrable_mul hg, hhold.trans_eq <| by
    rw [mul_comm (Real.sqrt (Real.pi ^ n)), mul_assoc,
      Real.mul_self_sqrt (pow_nonneg Real.pi_pos.le n), mul_comm]⟩

/-! ### 1. Damped Laguerre Product Coefficients, Decay, and Remark 3.1 -/
section DampedLaguerreProduct
/-- Fourier–Laguerre coefficient of $e^{-x} L_p^{(\alpha)}(x) L_q^{(\alpha)}(x)$ in
$L^2((0, \infty), x^\alpha e^{-x} dx)$. -/
noncomputable def laguerreDampedProductCoeff (α : ℝ) (p q k : ℕ) : ℝ :=
  ((k.factorial : ℝ) / Real.Gamma (k + α + 1)) * ∫ x in Set.Ioi (0 : ℝ),
    x ^ α * Real.exp (-2 * x) * (Polynomial.genLaguerre ℝ α p).eval x *
      (Polynomial.genLaguerre ℝ α q).eval x * (Polynomial.genLaguerre ℝ α k).eval x
theorem laguerreDampedProductCoeff_def (α : ℝ) (p q k : ℕ) :
    laguerreDampedProductCoeff α p q k = ((k.factorial : ℝ) / Real.Gamma (k + α + 1)) *
      ∫ x in Set.Ioi (0 : ℝ), x ^ α * Real.exp (-2 * x) *
        (Polynomial.genLaguerre ℝ α p).eval x * (Polynomial.genLaguerre ℝ α q).eval x *
        (Polynomial.genLaguerre ℝ α k).eval x := by rfl
/-- Fourier–Laguerre coefficient $h(k)$ (`main.tex` eq. (3.16)) for $e^{-x} (L_m^{n-1}(x))^2$. -/
noncomputable def fourierLaguerreCoeff (n m k : ℕ) : ℝ :=
  laguerreDampedProductCoeff ((n : ℝ) - 1) m m k
@[simp, grind =] theorem fourierLaguerreCoeff_def (n m k : ℕ) :
    fourierLaguerreCoeff n m k = laguerreDampedProductCoeff ((n : ℝ) - 1) m m k := by rfl
/-- Closed-form linearization evaluation of `laguerreDampedProductCoeff α p q k` for `-1 < α`. -/
theorem laguerreDampedProductCoeff_eq_sum_linearization {α : ℝ} (hα : -1 < α) (p q k : ℕ) :
    laguerreDampedProductCoeff α p q k = ∑ j ∈ Finset.range (p + q + 1),
      Polynomial.genLaguerreLinearizationCoeff α p q j * (Real.Gamma (j + k + α + 1) /
        ((j.factorial : ℝ) * Real.Gamma (k + α + 1) * (2 : ℝ) ^ (j + k) *
          (2 : ℝ) ^ (α + 1))) := by
  let L := Polynomial.genLaguerre ℝ α
  have hint : ∀ j ∈ Finset.range (p + q + 1), IntegrableOn (fun x : ℝ ↦
      Polynomial.genLaguerreLinearizationCoeff α p q j * (x ^ α * Real.exp (-2 * x) *
        (L j).eval x * (L k).eval x)) (Set.Ioi 0) := fun j _ ↦ by
    have hs : IntegrableOn (fun x : ℝ ↦ ∑ i ∈ Finset.range ((L j * L k).natDegree + 1),
        (L j * L k).coeff i * (Real.exp (-2 * x) * x ^ (α + i) *
          (Polynomial.genLaguerre ℝ α 0).eval x)) (Set.Ioi 0) :=
      integrable_finsetSum _ fun i _ ↦ (Polynomial.integrableOn_exp_neg_mul_rpow_mul_genLaguerre α
        (by linarith [Nat.cast_nonneg (α := ℝ) i] : -1 < α + i) two_pos 0).const_mul _
    refine (IntegrableOn.congr_fun hs (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi).const_mul _
    simp only [Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]
    rw [mul_assoc _ (Polynomial.eval x _), ← Polynomial.eval_mul, Polynomial.eval_eq_sum_range,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.rpow_add hx, Real.rpow_natCast]; ring
  rw [laguerreDampedProductCoeff_def, show (fun x : ℝ ↦ x ^ α * Real.exp (-2 * x) * (L p).eval x *
      (L q).eval x * (L k).eval x) = fun x ↦ ∑ j ∈ Finset.range (p + q + 1),
        Polynomial.genLaguerreLinearizationCoeff α p q j * (x ^ α * Real.exp (-2 * x) *
          (L j).eval x * (L k).eval x) from funext fun x ↦ by
      have hpq := congrArg (Polynomial.eval x)
        (Polynomial.genLaguerre_mul_eq_sum_range_linearization α p q)
      simp only [Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C] at hpq
      rw [show x ^ α * Real.exp (-2 * x) * (L p).eval x * (L q).eval x * (L k).eval x = x ^ α *
        Real.exp (-2 * x) * ((L p).eval x * (L q).eval x) * (L k).eval x by ring, hpq,
        Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, Polynomial.integral_rpow_mul_exp_neg_two_mul_genLaguerre_mul hα j k]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
/-- Exponential-polynomial decay of `laguerreDampedProductCoeff α p q k` for `-1 < α`. -/
theorem exists_bound_laguerreDampedProductCoeff {α : ℝ} (hα : -1 < α) (p q : ℕ) :
    ∃ C > 0, ∀ k : ℕ, |laguerreDampedProductCoeff α p q k| ≤
      C * (((k : ℝ) + 1) ^ (p + q)) * (2 : ℝ) ^ (-(k : ℤ)) := by
  let c : ℕ → ℝ := fun j ↦ |Polynomial.genLaguerreLinearizationCoeff α p q j| *
    ((p + q + |α| + 1 : ℝ) ^ j / ((j.factorial : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ (α + 1)))
  refine ⟨(∑ j ∈ Finset.range (p + q + 1), c j) + 1, by positivity, fun k ↦ ?_⟩
  rw [laguerreDampedProductCoeff_eq_sum_linearization hα p q k]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun j ↦ c j *
    (((k : ℝ) + 1) ^ (p + q) * (2 : ℝ) ^ (-(k : ℤ)))) fun j hj ↦ ?_).trans (by
    rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)).trans_eq (by ring))
  have hjpq : j ≤ p + q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hG := Real.Gamma_add_nat_div_Gamma_eq ((k : ℝ) + α + 1)
    (fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) (n := j)
  have hpoch : ∀ (x : ℝ) (m : ℕ), (ascPochhammer ℝ m).eval x = ∏ i ∈ Finset.range m, (x + i) :=
    fun x m ↦ by induction m with
    | zero => simp | succ m ih => simp [ascPochhammer_succ_eval, ih, prod_range_succ]
  rw [show (k : ℝ) + α + 1 + (j : ℝ) = (j : ℝ) + k + α + 1 by ring, hpoch] at hG
  have hratio : Real.Gamma (j + k + α + 1) / Real.Gamma (k + α + 1) ≤
      (p + q + |α| + 1 : ℝ) ^ j * ((k : ℝ) + 1) ^ (p + q) := by
    have h1 : (k : ℝ) + j + |α| + 1 ≤ ((k : ℝ) + 1) * ((p : ℝ) + q + |α| + 1) := by
      have : (j : ℝ) ≤ (p : ℝ) + q := by exact_mod_cast hjpq
      nlinarith [Nat.cast_nonneg (α := ℝ) k, abs_nonneg α]
    have hprod : ∏ i ∈ Finset.range j, ((k : ℝ) + α + 1 + i) ≤ ((k : ℝ) + j + |α| + 1) ^ j := by
      refine (Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i hi ↦ ?_)).trans_eq
        (by rw [Finset.prod_const, Finset.card_range])
      · have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      · have : (i : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_range.mp hi).le; linarith [le_abs_self α]
    exact (hG.trans_le hprod).trans ((pow_le_pow_left₀ (by positivity) h1 j).trans (by
      rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith) hjpq) (by positivity)))
  have hGj : 0 < Real.Gamma (j + k + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k])
  have hGk : 0 < Real.Gamma (k + α + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  rw [abs_mul, abs_of_pos (div_pos hGj (by positivity)), pow_add 2 j k,
    show Real.Gamma (j + k + α + 1) / ((j.factorial : ℝ) * Real.Gamma (k + α + 1) *
        ((2 : ℝ) ^ j * (2 : ℝ) ^ k) * (2 : ℝ) ^ (α + 1)) = (Real.Gamma (j + k + α + 1) /
          Real.Gamma (k + α + 1)) / ((j.factorial : ℝ) * (2 : ℝ) ^ j * (2 : ℝ) ^ (α + 1)) *
        (2 : ℝ) ^ (-(k : ℤ)) by rw [zpow_neg, zpow_natCast]; ring]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hratio
    (by positivity)) (by positivity)) (abs_nonneg _)).trans_eq (by dsimp [c]; ring)
private lemma summable_add_one_pow_mul_half_pow (D : ℕ) :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ D * (1 / 2 : ℝ) ^ k :=
  ((summable_sum (s := Finset.range (D + 1)) fun i _ ↦ (summable_pow_mul_geometric_of_norm_lt_one
    i (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left (D.choose i : ℝ)).congr fun k ↦ by
    rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring)
private lemma summable_laguerre_term_natParam {n : ℕ} [NeZero n] (p q : ℕ) (ω : ℝ) :
    Summable fun k : ℕ ↦ |laguerreDampedProductCoeff ((n : ℝ) - 1) p q k| *
      (((k + (n - 1)).choose k : ℝ) * Real.exp (ω / 2)) := by
  obtain ⟨C, _, hbound⟩ := exists_bound_laguerreDampedProductCoeff (nat_sub_one_gt_neg_one n) p q
  refine ((summable_add_one_pow_mul_half_pow (p + q + (n - 1))).mul_left
    (C * (n : ℝ) ^ (n - 1) * Real.exp (ω / 2))).of_nonneg_of_le
    (fun k ↦ mul_nonneg (abs_nonneg _) (by positivity)) fun k ↦ ?_
  have h2k : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  exact (mul_le_mul ((hbound k).trans_eq (by rw [h2k])) (mul_le_mul_of_nonneg_right
    (choose_add_sub_one_le n k) (Real.exp_pos _).le) (by positivity) (by positivity)).trans_eq
    (by rw [pow_add]; ring)
/-- **Remark 3.1 (`main.tex` lines 594–603)**: pointwise Fourier–Laguerre expansion of
$e^{-x} L_p^{(n-1)}(x) L_q^{(n-1)}(x)$ for every $n \ge 1$ and every $x \ge 0$. -/
theorem hasSum_laguerreDampedProductCoeff_mul_genLaguerre {n : ℕ} [NeZero n] (p q : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ laguerreDampedProductCoeff ((n : ℝ) - 1) p q k *
        (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x)
      (Real.exp (-x) * (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) p).eval x *
        (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) q).eval x) := by
  have hn1 := nat_sub_one_gt_neg_one n; let α : ℝ := (n : ℝ) - 1
  let L := Polynomial.genLaguerre ℝ α; let b := Polynomial.unitLaguerreHilbertBasis α hn1
  let gFun : ℝ → ℝ := fun t ↦ Real.exp (-t) * (L p).eval t * (L q).eval t
  have hgc : Continuous gFun := by dsimp [gFun]; fun_prop
  have hsum_x : ∀ {t : ℝ}, 0 ≤ t → Summable fun k : ℕ ↦ laguerreDampedProductCoeff α p q k *
      (L k).eval t := fun {t} ht ↦
    (summable_laguerre_term_natParam (n := n) p q t).of_norm_bounded fun k ↦ by
      simpa only [Real.norm_eq_abs, abs_mul] using
        mul_le_mul_of_nonneg_left (abs_eval_genLaguerre_sub_one_le n k ht) (abs_nonneg _)
  have hg_mem : MemLp gFun 2 (MeasureTheory.laguerreMeasure α) := by
    rw [memLp_two_iff_integrable_sq hgc.aestronglyMeasurable, integrable_laguerreMeasure_iff hn1]
    refine (Polynomial.integrableOn_poly_mul_laguerreWeight hn1 ((L p * L q) ^ 2)).mono'
      (((continuousOn_laguerreWeight _).mul (hgc.pow 2).continuousOn).aestronglyMeasurable
        measurableSet_Ioi) ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht0 : 0 < t) ↦ ?_)
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (laguerreWeight_nonneg _ ht0.le)
        (sq_nonneg _)), laguerreWeight_def, Polynomial.eval_pow, Polynomial.eval_mul, mul_pow,
      mul_pow, ← Real.exp_nat_mul, show t ^ α * Real.exp (-t) * ((Real.exp ((2 : ℕ) * -t) *
        (L p).eval t ^ 2) * (L q).eval t ^ 2) = Real.exp ((2 : ℕ) * -t) *
        (((L p).eval t * (L q).eval t) ^ 2 * (t ^ α * Real.exp (-t))) by ring]
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by push_cast; linarith))
  let g : Lp ℝ 2 (MeasureTheory.laguerreMeasure α) := hg_mem.toLp gFun
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (b.hasSum_repr g).tendsto_sum_nat).exists_seq_tendsto_ae
  have hlag : ∀ {P : ℝ → Prop}, (∀ᵐ t ∂(MeasureTheory.laguerreMeasure α), P t) →
      ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), P t := fun hP ↦ by
    rw [laguerreMeasure_def, ae_withDensity_iff (measurable_laguerreWeight α).ennreal_ofReal] at hP
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hP] with t ht hp
    exact hp (ENNReal.ofReal_pos.mpr (laguerreWeight_pos α ht)).ne'
  have hcoeff : ∀ k : ℕ, (fun t : ℝ ↦ b.repr g k • (b k : ℝ → ℝ) t) =ᵐ[laguerreMeasure α]
      fun t : ℝ ↦ laguerreDampedProductCoeff α p q k * (L k).eval t := fun k ↦ by
    have hnorm : Real.sqrt ((k.factorial : ℝ) / Real.Gamma (k + α + 1)) ^ 2 =
        (k.factorial : ℝ) / Real.Gamma (k + α + 1) := Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _)
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le)
    have hinner : b.repr g k = Real.sqrt ((k.factorial : ℝ) / Real.Gamma (k + α + 1)) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ α * Real.exp (-2 * t) * (L p).eval t *
          (L q).eval t * (L k).eval t := by
      rw [HilbertBasis.repr_apply_apply, Polynomial.inner_unitLaguerreHilbertBasis_eq_integral hn1,
        ← integral_const_mul]
      refine integral_congr_ae ((hlag hg_mem.coeFn_toLp).mono fun t ht ↦ ?_)
      dsimp [gFun]; rw [ht, laguerreWeight_def, Polynomial.unitLaguerrePoly_def,
        Polynomial.eval_mul, Polynomial.eval_C, show Real.exp (-2 * t) = Real.exp (-t) *
          Real.exp (-t) by rw [← Real.exp_add]; congr 1; ring]; ring
    filter_upwards [Polynomial.coeFn_unitLaguerreHilbertBasis hn1 k] with t hbt
    dsimp [smul_eq_mul, α] at hbt ⊢; rw [hbt, hinner, Polynomial.unitLaguerrePoly_def,
      Polynomial.eval_mul, Polynomial.eval_C, laguerreDampedProductCoeff_def,
      show ∀ a b c : ℝ, (a * b) * (a * c) = (a ^ 2 * b) * c by intros; ring, hnorm]
  have hsum_ae : ∀ N : ℕ, ⇑(∑ k ∈ Finset.range N, b.repr g k • b k) =ᵐ[laguerreMeasure α]
      fun t : ℝ ↦ ∑ k ∈ Finset.range N, laguerreDampedProductCoeff α p q k * (L k).eval t :=
    fun N ↦ by
      filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun k ↦ b.repr g k • b k),
        ae_all_iff.mpr fun k ↦ Lp.coeFn_smul (b.repr g k) (b k),
        ae_all_iff.mpr hcoeff] with t hs hm hc
      rw [hs, Finset.sum_apply]; exact Finset.sum_congr rfl fun k _ ↦ (hm k).trans (hc k)
  have hae : (fun t : ℝ ↦ ∑' k : ℕ, laguerreDampedProductCoeff α p q k * (L k).eval t) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ici 0)] gFun := by
    rw [← restrict_Ioi_eq_restrict_Ici]; refine hlag ?_
    filter_upwards [hns_ae, ae_all_iff.mpr fun i ↦ hsum_ae (ns i), hg_mem.coeFn_toLp,
      ae_pos_laguerreMeasure hn1] with t hlim hseq hgt ht0
    rw [hgt] at hlim; exact tendsto_nhds_unique ((hsum_x ht0.le).hasSum.tendsto_sum_nat.comp
      hns_mono.tendsto_atTop) (hlim.congr fun i ↦ hseq i)
  have hcont : ContinuousOn (fun t : ℝ ↦ ∑' k : ℕ, laguerreDampedProductCoeff α p q k *
      (L k).eval t) (Set.Ici 0) := fun t ht ↦ by
    have hIcc : ContinuousOn (fun u : ℝ ↦ ∑' k : ℕ, laguerreDampedProductCoeff α p q k *
        (L k).eval u) (Set.Icc 0 (t + 1)) :=
      continuousOn_tsum (fun k ↦ (continuous_const.mul (L k).continuous).continuousOn)
        (summable_laguerre_term_natParam (n := n) p q (t + 1)) fun k u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left
          ((abs_eval_genLaguerre_sub_one_le n k hu.1).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hu.2])) (by positivity))) (abs_nonneg _)
    have hnhds : 𝓝[Set.Icc 0 (t + 1)] t = 𝓝[Set.Ici 0] t :=
      nhdsWithin_eq_iff_eventuallyEqSet.mpr <| eventuallyEqSet_iff.mpr <|
        eventually_of_mem (Iio_mem_nhds (lt_add_one t)) fun _ hy ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy.le⟩⟩
    simpa [ContinuousWithinAt, hnhds] using hIcc.continuousWithinAt ⟨Set.mem_Ici.mp ht, by linarith⟩
  have hSx :=
    Measure.eqOn_of_ae_eq hae hcont hgc.continuousOn (by rw [interior_Ici, closure_Ioi]) hx
  have hs := (hsum_x hx).hasSum; dsimp [gFun, L, α] at hSx; rwa [hSx] at hs
/-- **Remark 3.1 (`main.tex` line 599, $a = 1/2$)**: $e^{-x/2}$ product expansion. -/
theorem hasSum_laguerreDampedProductCoeff_mul_exp_genLaguerre {n : ℕ} [NeZero n] (p q : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ laguerreDampedProductCoeff ((n : ℝ) - 1) p q k *
        (Real.exp (-x / 2) * (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x))
      ((Real.exp (-x / 2) * (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) p).eval x) *
        (Real.exp (-x / 2) * (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) q).eval x) *
        Real.exp (-x / 2)) := by
  have hexp : Real.exp (-x / 2) * Real.exp (-x) = Real.exp (-x / 2) * Real.exp (-x / 2) *
      Real.exp (-x / 2) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  convert (hasSum_laguerreDampedProductCoeff_mul_genLaguerre (n := n) p q hx).mul_left
    (Real.exp (-x / 2)) using 1 <;> [ext k; skip]
  · ring
  · rw [show Real.exp (-x / 2) * (Real.exp (-x) * _ * _) = (Real.exp (-x / 2) * Real.exp (-x)) *
      ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) p).eval x *
        (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) q).eval x) by ring, hexp]; ring
/-- **Equation (3.12) (`main.tex` line 361)**: pointwise expansion of $e^{-x} (L_m^{n-1}(x))^2$. -/
theorem hasSum_fourierLaguerreCoeff_mul_genLaguerre {n : ℕ} [NeZero n] (m : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ ↦ fourierLaguerreCoeff n m k *
        (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x)
      (Real.exp (-x) * ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval x) ^ 2) := by
  simpa only [fourierLaguerreCoeff_def, sq, mul_assoc] using
    hasSum_laguerreDampedProductCoeff_mul_genLaguerre m m hx
end DampedLaguerreProduct

/-! ### 2. Theorem 3.1 Borel Symbols (Repaired `${}_3\tilde{F}_2$` and Literal Mismatches) -/
section Theorem31Symbols
private lemma measurable_gammaRatio_exp (n j : ℕ) :
    Measurable fun lam : ℝ ↦ ((Real.Gamma (j + n + lam) / Real.Gamma (n + lam) *
      Real.exp (-Real.log 2 * lam) : ℝ) : ℂ) :=
  Complex.measurable_ofReal.comp (((Real.measurable_Gamma.comp (measurable_const.add
    measurable_id)).div (Real.measurable_Gamma.comp (measurable_const.add measurable_id))).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable)
private noncomputable def gammaRatioExp (n j : ℕ) (lam : ℝ) : ℂ :=
  (((Real.Gamma (j + n + lam) / Real.Gamma (n + lam)) * Real.exp (-Real.log 2 * lam) : ℝ) : ℂ)
private noncomputable def literalTail (n m : ℕ) (lam : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (m + 1) (2 * m), ((((2 : ℝ) ^ (-(j : ℤ)) / ((j.factorial : ℝ) *
      ((2 * m - j).factorial : ℝ) * Real.Gamma ((j : ℝ) - m + 1) ^ 2) : ℝ) : ℂ) *
    Hypergeometric.terminatingGeneralized ((2 * m - j) / 2)
      ![((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n]
      ![(j : ℂ) - m + 1, (j : ℂ) - m + 1] 1 * gammaRatioExp n j lam)
private lemma genLaguerreLinearizationCoeff_real_eq_complex (n m j : ℕ) (hj : j ≤ 2 * m) :
    ((Polynomial.genLaguerreLinearizationCoeff ((n : ℝ) - 1) m m j : ℝ) : ℂ) =
      (-1 : ℂ) ^ j * (j.factorial : ℂ) * (2 : ℂ) ^ (2 * m - j) /
        ((2 * m - j).factorial : ℂ) * Complex.regularizedHGFun
          {((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n}
          {(j : ℂ) - m + 1, (j : ℂ) - m + 1} 1 := by
  have hj2m : j ≤ m + m := by omega
  have hpoch : ∀ (r : ℕ) (x : ℝ), (((ascPochhammer ℝ r).eval x : ℝ) : ℂ) =
      (ascPochhammer ℂ r).eval (x : ℂ) := fun r x ↦ by
    induction r with | zero => simp | succ r ih => simp [ascPochhammer_succ_eval, ih]
  have hmap : ((Polynomial.genLaguerreLinearizationCoeff ((n : ℝ) - 1) m m j : ℝ) : ℂ) =
      Polynomial.genLaguerreLinearizationCoeff ((n : ℂ) - 1) m m j := by
    rw [Polynomial.genLaguerreLinearizationCoeff_def,
      Polynomial.genLaguerreLinearizationCoeff_def, ite_eq_left hj2m, ite_eq_left hj2m]
    push_cast; refine congrArg (_ * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
    split_ifs <;> simp [hpoch]
  have hneg' : (-1 : ℂ) ^ (m + m - j) = (-1 : ℂ) ^ j := by
    have h2 : (-1 : ℂ) ^ (m + m - j) * (-1 : ℂ) ^ j = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hj2m, ← two_mul, pow_mul]; simp
    have hs : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
    calc (-1 : ℂ) ^ (m + m - j) = (-1 : ℂ) ^ (m + m - j) * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) := by
          rw [hs, mul_one]
      _ = ((-1 : ℂ) ^ (m + m - j) * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ j := by ring
      _ = (-1 : ℂ) ^ j := by rw [h2, one_mul]
  rw [hmap, Polynomial.genLaguerreLinearizationCoeff_eq_mul_genLaguerreReg3F2, ite_eq_left hj2m,
    Polynomial.genLaguerreReg3F2_complex_eq_regularizedHGFun _ hj2m, hneg',
    show m + m - j = 2 * m - j by omega,
    show ((j : ℂ) - (m : ℂ) - (m : ℂ)) = (j : ℂ) - 2 * m by ring,
    show (n : ℂ) - 1 + (j : ℂ) + 1 = (j : ℂ) + n by ring]
/-- Repaired Theorem 3.1 Borel symbol (`main.tex` eqs. (1.10), (3.9), (3.25)). -/
noncomputable def deformedBerezinSymbol3F2 (n m : ℕ) (lam : ℝ) : ℂ :=
  if 0 ≤ lam then (((Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
      (2 : ℝ) ^ ((2 * m : ℤ) - (n : ℤ)) : ℝ) : ℂ) * ∑ j ∈ Finset.range (2 * m + 1),
    (((-1 : ℝ) ^ j * (2 : ℝ) ^ (-(2 * j : ℤ)) / ((2 * m - j).factorial : ℝ) : ℝ) : ℂ) *
      Complex.regularizedHGFun {((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n}
        {(j : ℂ) - m + 1, (j : ℂ) - m + 1} 1 * gammaRatioExp n j lam) else 0
theorem deformedBerezinSymbol3F2_def (n m : ℕ) :
    deformedBerezinSymbol3F2 n m = fun lam : ℝ ↦ if 0 ≤ lam then
      (((Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
          (2 : ℝ) ^ ((2 * m : ℤ) - (n : ℤ)) : ℝ) : ℂ) * ∑ j ∈ Finset.range (2 * m + 1),
        (((-1 : ℝ) ^ j * (2 : ℝ) ^ (-(2 * j : ℤ)) / ((2 * m - j).factorial : ℝ) : ℝ) : ℂ) *
          Complex.regularizedHGFun {((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n}
            {(j : ℂ) - m + 1, (j : ℂ) - m + 1} 1 *
          (((Real.Gamma (j + n + lam) / Real.Gamma (n + lam)) *
            Real.exp (-Real.log 2 * lam) : ℝ) : ℂ)) else 0 := by rfl
@[simp, grind =] theorem deformedBerezinSymbol3F2_of_neg {n m : ℕ} {lam : ℝ} (hlam : lam < 0) :
    deformedBerezinSymbol3F2 n m lam = 0 := ite_eq_right (not_le.mpr hlam)
/-- Borel measurability of `deformedBerezinSymbol3F2 n m` on `ℝ`. -/
theorem measurable_deformedBerezinSymbol3F2 (n m : ℕ) :
    Measurable (deformedBerezinSymbol3F2 n m) :=
  Measurable.ite measurableSet_Ici (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_gammaRatio_exp n j))) measurable_const
/-- Exact evaluation at `k : ℕ` (`main.tex` eq. (3.13)): for $n \ge 1$,
$g(k) = \pi^n \left(\frac{m!}{(n)_m}\right)^2 h(k)$. -/
theorem deformedBerezinSymbol3F2_natCast {n : ℕ} [NeZero n] (m k : ℕ) :
    deformedBerezinSymbol3F2 n m (k : ℝ) =
      ((Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 *
        fourierLaguerreCoeff n m k : ℝ) : ℂ) := by
  rw [deformedBerezinSymbol3F2_def]; dsimp only
  rw [ite_eq_left (Nat.cast_nonneg k), fourierLaguerreCoeff_def,
    laguerreDampedProductCoeff_eq_sum_linearization (nat_sub_one_gt_neg_one n) m m k]
  have hexpR : Real.exp (-Real.log 2 * (k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
  rw [show m + m + 1 = 2 * m + 1 by omega,
    Complex.ofReal_mul (_ * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2),
    Complex.ofReal_mul (_ * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2), mul_assoc]
  congr 1; rw [Complex.ofReal_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2m : j ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have h2mf : ((2 * m - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m - j))
  rw [Complex.ofReal_mul, Complex.ofReal_mul, genLaguerreLinearizationCoeff_real_eq_complex n m j
    hj2m, hexpR, show (j : ℝ) + k + ((n : ℝ) - 1) + 1 = j + n + (k : ℝ) by ring,
    show (k : ℝ) + ((n : ℝ) - 1) + 1 = n + (k : ℝ) by ring,
    show ((n : ℝ) - 1) + 1 = (n : ℝ) by ring, Real.rpow_natCast]; push_cast
  have h2 : ((2 : ℝ) ^ ((2 * m : ℤ) - (n : ℤ)) : ℂ) * ((2 : ℝ) ^ (-(2 * j : ℤ)) : ℂ) *
      ((2 : ℂ) ^ k)⁻¹ = (2 : ℂ) ^ (2 * m - j) / ((2 : ℂ) ^ (j + k) * (2 : ℂ) ^ n) := by
    push_cast; rw [zpow_sub₀ (two_ne_zero' ℂ), zpow_neg,
      show (2 : ℤ) * (j : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    norm_cast; rw [show 2 ^ (2 * m) = 2 ^ (2 * m - j) * 2 ^ j by
        rw [← pow_add, Nat.sub_add_cancel hj2m],
      show 2 ^ (2 * j) = 2 ^ j * 2 ^ j by rw [← pow_add, two_mul], pow_add]
    push_cast; field_simp [pow_ne_zero _ (two_ne_zero' ℂ)]
  push_cast at h2; linear_combination (norm := (field_simp [hjf, h2mf]; ring))
    ((-1 : ℂ) ^ j / ((2 * m - j).factorial : ℂ) * Complex.regularizedHGFun
      {((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n}
      {(j : ℂ) - m + 1, (j : ℂ) - m + 1} 1 * ((Real.Gamma (j + n + k) : ℂ) /
      (Real.Gamma (n + k) : ℂ))) * h2
/-- Hypergeometric bridge for `m ≤ j ≤ 2 * m` to `Hypergeometric.terminatingGeneralized`. -/
theorem regularizedHGFun_laguerre_eq_terminatingGeneralized {n m j : ℕ} (hm : m ≤ j)
    (hj : j ≤ 2 * m) :
    Complex.regularizedHGFun
      {((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n}
      {(j : ℂ) - m + 1, (j : ℂ) - m + 1} 1 =
      (((Real.Gamma ((j : ℝ) - m + 1) ^ 2)⁻¹ : ℝ) : ℂ) *
        Hypergeometric.terminatingGeneralized ((2 * m - j) / 2)
          ![((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n]
          ![(j - m + 1 : ℂ), (j - m + 1 : ℂ)] 1 := by
  have hj2m : j ≤ m + m := by omega
  have h1 := Polynomial.genLaguerreLinearizationCoeff_eq_mul_genLaguerreReg3F2 ((n : ℂ) - 1) m m j
  have h2 := Polynomial.genLaguerreLinearizationCoeff_eq_terminatingGeneralized
    ((n : ℂ) - 1) hm hm hj2m
  rw [ite_eq_left hj2m, Polynomial.genLaguerreReg3F2_complex_eq_regularizedHGFun _ hj2m] at h1
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hmm : ((m + m - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpre_ne : (-1 : ℂ) ^ (m + m - j) * (j.factorial : ℂ) * (2 : ℂ) ^ (m + m - j) /
      ((m + m - j).factorial : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hjf)
      (pow_ne_zero _ (two_ne_zero' ℂ))) hmm
  have hG : (((Real.Gamma ((j : ℝ) - m + 1) ^ 2)⁻¹ : ℝ) : ℂ) =
      (((j - m).factorial : ℂ) * ((j - m).factorial : ℂ))⁻¹ := by
    rw [show (j : ℝ) - m + 1 = ((j - m : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hm],
      Real.Gamma_nat_eq_factorial]; push_cast; ring
  have hfac_ne : ((j - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel := mul_left_cancel₀ hpre_ne (show _ = (-1 : ℂ) ^ (m + m - j) * (j.factorial : ℂ) *
      (2 : ℂ) ^ (m + m - j) / ((m + m - j).factorial : ℂ) *
      ((((j - m).factorial : ℂ) * ((j - m).factorial : ℂ))⁻¹ *
        Hypergeometric.terminatingGeneralized ((m + m - j) / 2)
          ![((j : ℂ) - m - m) / 2, ((j : ℂ) - m - m + 1) / 2, (n : ℂ) - 1 + j + 1]
          ![(j - m + 1 : ℂ), (j - m + 1 : ℂ)] 1) by rw [h1.symm.trans h2]; field_simp [hfac_ne])
  rw [show m + m - j = 2 * m - j by omega, show ((j : ℂ) - (m : ℂ) - (m : ℂ)) = (j : ℂ) - 2 * m by
      ring, show (n : ℂ) - 1 + (j : ℂ) + 1 = (j : ℂ) + n by ring] at hcancel
  rwa [← hG] at hcancel
/-- Literal Theorem 3.1 Borel symbol (`main.tex` eq. (3.9), lines 323–335). -/
noncomputable def deformedBerezinSymbol3F2Literal (n m : ℕ) (lam : ℝ) : ℂ :=
  if 0 ≤ lam then ((((2 : ℝ) ^ ((2 * m : ℤ) - (n : ℤ)) * (m.factorial : ℝ) ^ 3 /
    pochhammerNat n m : ℝ) : ℂ) * literalTail n m lam) else 0
theorem deformedBerezinSymbol3F2Literal_def (n m : ℕ) :
    deformedBerezinSymbol3F2Literal n m = fun lam : ℝ ↦ if 0 ≤ lam then
      ((((2 : ℝ) ^ ((2 * m : ℤ) - (n : ℤ)) * (m.factorial : ℝ) ^ 3 / pochhammerNat n m : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc (m + 1) (2 * m), ((((2 : ℝ) ^ (-(j : ℤ)) / ((j.factorial : ℝ) *
            ((2 * m - j).factorial : ℝ) * Real.Gamma ((j : ℝ) - m + 1) ^ 2) : ℝ) : ℂ) *
          Hypergeometric.terminatingGeneralized ((2 * m - j) / 2)
            ![((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n]
            ![(j : ℂ) - m + 1, (j : ℂ) - m + 1] 1 * (((Real.Gamma (j + n + lam) /
            Real.Gamma (n + lam)) * Real.exp (-Real.log 2 * lam) : ℝ) : ℂ))) else 0 := by rfl
/-- Literal Introduction Theorem 3.1 Borel symbol (`main.tex` eq. (1.10), lines 96–108). -/
noncomputable def deformedBerezinSymbol3F2IntroLiteral (n m : ℕ) (lam : ℝ) : ℂ :=
  if 0 ≤ lam then (((Real.pi ^ n * (m.factorial : ℝ) ^ 2 *
    (2 : ℝ) ^ ((2 * m : ℤ) - (n : ℤ)) : ℝ) : ℂ) * literalTail n m lam) else 0
theorem deformedBerezinSymbol3F2IntroLiteral_def (n m : ℕ) :
    deformedBerezinSymbol3F2IntroLiteral n m = fun lam : ℝ ↦ if 0 ≤ lam then
      (((Real.pi ^ n * (m.factorial : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * m : ℤ) - (n : ℤ)) : ℝ) : ℂ) *
        ∑ j ∈ Finset.Icc (m + 1) (2 * m), ((((2 : ℝ) ^ (-(j : ℤ)) / ((j.factorial : ℝ) *
            ((2 * m - j).factorial : ℝ) * Real.Gamma ((j : ℝ) - m + 1) ^ 2) : ℝ) : ℂ) *
          Hypergeometric.terminatingGeneralized ((2 * m - j) / 2)
            ![((j : ℂ) - 2 * m) / 2, ((j : ℂ) - 2 * m + 1) / 2, (j : ℂ) + n]
            ![(j : ℂ) - m + 1, (j : ℂ) - m + 1] 1 * (((Real.Gamma (j + n + lam) /
            Real.Gamma (n + lam)) * Real.exp (-Real.log 2 * lam) : ℝ) : ℂ))) else 0 := by rfl
theorem measurable_deformedBerezinSymbol3F2Literal (n m : ℕ) :
    Measurable (deformedBerezinSymbol3F2Literal n m) :=
  Measurable.ite measurableSet_Ici (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_gammaRatio_exp n j))) measurable_const
theorem measurable_deformedBerezinSymbol3F2IntroLiteral (n m : ℕ) :
    Measurable (deformedBerezinSymbol3F2IntroLiteral n m) :=
  Measurable.ite measurableSet_Ici (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_gammaRatio_exp n j))) measurable_const
@[simp, grind =] theorem deformedBerezinSymbol3F2Literal_zero (n : ℕ) :
    deformedBerezinSymbol3F2Literal n 0 = 0 := by
  ext lam; rw [deformedBerezinSymbol3F2Literal_def]; dsimp only; split_ifs <;> simp
@[simp, grind =] theorem deformedBerezinSymbol3F2IntroLiteral_zero (n : ℕ) :
    deformedBerezinSymbol3F2IntroLiteral n 0 = 0 := by
  ext lam; rw [deformedBerezinSymbol3F2IntroLiteral_def]; dsimp only; split_ifs <;> simp
/-- Exact eigenvalue of the repaired symbol at `n = 1, m = 1, λ = 0`: `π / 4`. -/
theorem deformedBerezinSymbol3F2_one_one_zero :
    deformedBerezinSymbol3F2 1 1 0 = (Real.pi / 4 : ℂ) := by
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) from Nat.cast_zero.symm,
    deformedBerezinSymbol3F2_natCast (n := 1) 1 0, fourierLaguerreCoeff_def,
    laguerreDampedProductCoeff_def]
  simp only [Nat.cast_one, Nat.cast_zero, sub_self, Real.rpow_zero, one_mul,
    Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one, pochhammerNat_one_right, zero_add,
    Real.Gamma_one, Nat.factorial_one, Nat.factorial_zero, div_one, one_pow, pow_one]
  rw [Polynomial.integral_exp_neg_two_mul_genLaguerre_one_sq]; push_cast; ring
private lemma literalTail_one_one_zero : literalTail 1 1 0 = (1 / 4 : ℂ) := by
  dsimp [literalTail, gammaRatioExp]
  rw [show Finset.Icc ((1 : ℕ) + 1) (2 * 1) = {2} by decide, Finset.sum_singleton]
  simp only [tsub_self, Nat.zero_div, Hypergeometric.terminatingGeneralized_zero, mul_one,
    Nat.cast_ofNat, Nat.cast_one, add_zero, Real.Gamma_one, div_one, mul_zero, Real.exp_zero,
    Nat.factorial_two, Nat.factorial_zero]
  rw [show (2 : ℝ) - 1 + 1 = 2 by norm_num, Real.Gamma_two,
    show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
/-- Literal eq. (3.9) evaluates to `1 / 2 ≠ π / 4` at `n = 1, m = 1, λ = 0`. -/
theorem deformedBerezinSymbol3F2Literal_one_one_zero :
    deformedBerezinSymbol3F2Literal 1 1 0 = (1 / 2 : ℂ) := by
  rw [deformedBerezinSymbol3F2Literal, ite_eq_left le_rfl]
  simp only [Nat.cast_one, pochhammerNat_one_right]; rw [literalTail_one_one_zero]; norm_num
theorem deformedBerezinSymbol3F2Literal_one_one_zero_ne :
    deformedBerezinSymbol3F2Literal 1 1 0 ≠ deformedBerezinSymbol3F2 1 1 0 := by
  rw [deformedBerezinSymbol3F2Literal_one_one_zero, deformedBerezinSymbol3F2_one_one_zero]
  intro h; have hr := congrArg Complex.re h; simp at hr; linarith [Real.pi_gt_three]
/-- Literal eq. (1.10) evaluates to `π / 2 ≠ π / 4` at `n = 1, m = 1, λ = 0`. -/
theorem deformedBerezinSymbol3F2IntroLiteral_one_one_zero :
    deformedBerezinSymbol3F2IntroLiteral 1 1 0 = (Real.pi / 2 : ℂ) := by
  rw [deformedBerezinSymbol3F2IntroLiteral, ite_eq_left le_rfl]
  simp only [Nat.cast_one]; rw [literalTail_one_one_zero]; norm_num; ring
theorem deformedBerezinSymbol3F2IntroLiteral_one_one_zero_ne :
    deformedBerezinSymbol3F2IntroLiteral 1 1 0 ≠ deformedBerezinSymbol3F2 1 1 0 := by
  rw [deformedBerezinSymbol3F2IntroLiteral_one_one_zero, deformedBerezinSymbol3F2_one_one_zero]
  intro h; have hr := congrArg Complex.re h; simp at hr; linarith [Real.pi_gt_three]
end Theorem31Symbols

/-! ### 3. Theorem 3.2 Borel Symbol and Coincidence on $\mathbb{N}$ -/
section Theorem32Symbols
/-- Askour's $\sigma_l^{n,m}$ coefficient (`main.tex` eqs. (1.12), (3.42), (3.46)). -/
noncomputable def askourSigmaCoeff (n m l : ℕ) : ℝ :=
  (-1 : ℝ) ^ l * ∑ i ∈ Finset.range (l + 1), if i ≤ m ∧ l ≤ m + i then
    (l.choose i : ℝ) * ((n + m - 1).choose (m + i - l) : ℝ) * ((n + m - 1).choose (m - i) : ℝ)
  else 0
theorem askourSigmaCoeff_def (n m l : ℕ) :
    askourSigmaCoeff n m l = (-1 : ℝ) ^ l * ∑ i ∈ Finset.range (l + 1),
      if i ≤ m ∧ l ≤ m + i then (l.choose i : ℝ) * ((n + m - 1).choose (m + i - l) : ℝ) *
        ((n + m - 1).choose (m - i) : ℝ) else 0 := by rfl
/-- Agreement of `askourSigmaCoeff n m l` with `Polynomial.genLaguerreFeldheimCoeff` for
$n \ge 1$. -/
theorem askourSigmaCoeff_eq_genLaguerreFeldheimCoeff {n : ℕ} [NeZero n] (m l : ℕ) :
    askourSigmaCoeff n m l =
      Polynomial.genLaguerreFeldheimCoeff ((n : ℝ) - 1) ((n : ℝ) - 1) m m l := by
  rw [askourSigmaCoeff_def, Polynomial.genLaguerreFeldheimCoeff_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with h
  · have : ((n : ℝ) - 1) + (m : ℝ) = ((n + m - 1 : ℕ) : ℝ) := by
      have := NeZero.one_le (n := n)
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; ring
    rw [this, Ring.choose_natCast, Ring.choose_natCast]
  · rfl
/-- **Equation (3.45) (`main.tex` line 629)**: $(L_m^{n-1}(x))^2 =
\sum_{l=0}^{2m} \sigma_l^{n,m} \frac{x^l}{l!}$ for $n \ge 1$. -/
theorem genLaguerre_sq_eq_sum_askourSigmaCoeff {n : ℕ} [NeZero n] (m : ℕ) (x : ℝ) :
    ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval x) ^ 2 =
      ∑ l ∈ Finset.range (2 * m + 1), askourSigmaCoeff n m l * (x ^ l / (l.factorial : ℝ)) := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.genLaguerre_mul_eq_sum_feldheim ((n : ℝ) - 1) ((n : ℝ) - 1) m m)
  rw [Polynomial.eval_mul, ← sq, Polynomial.eval_finsetSum, show m + m + 1 = 2 * m + 1 by omega]
    at h
  rw [h]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    askourSigmaCoeff_eq_genLaguerreFeldheimCoeff]; ring
/-- Theorem 3.2 Borel symbol (`main.tex` eqs. (1.11), (3.41), (3.52)). -/
noncomputable def deformedBerezinSymbol2F1 (n m : ℕ) (lam : ℝ) : ℂ :=
  if 0 ≤ lam then ((((2 : ℝ) ^ (-(n : ℤ)) * Real.pi ^ n / Real.Gamma n) *
    ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 * ∑ l ∈ Finset.range (2 * m + 1),
      (2 : ℝ) ^ (-(l : ℤ)) * askourSigmaCoeff n m l * (Real.Gamma (n + l) / (l.factorial : ℝ)) *
        ordinaryHypergeometric (-lam) (n + l) n (1 / 2) : ℝ) : ℂ) else 0
theorem deformedBerezinSymbol2F1_def (n m : ℕ) :
    deformedBerezinSymbol2F1 n m = fun lam : ℝ ↦ if 0 ≤ lam then
      ((((2 : ℝ) ^ (-(n : ℤ)) * Real.pi ^ n / Real.Gamma n) *
          ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 * ∑ l ∈ Finset.range (2 * m + 1),
        (2 : ℝ) ^ (-(l : ℤ)) * askourSigmaCoeff n m l * (Real.Gamma (n + l) / (l.factorial : ℝ)) *
          ordinaryHypergeometric (-lam) (n + l) n (1 / 2) : ℝ) : ℂ) else 0 := by rfl
@[simp, grind =] theorem deformedBerezinSymbol2F1_of_neg {n m : ℕ} {lam : ℝ} (hlam : lam < 0) :
    deformedBerezinSymbol2F1 n m lam = 0 := ite_eq_right (not_le.mpr hlam)
/-- Borel measurability of `deformedBerezinSymbol2F1 n m` on `ℝ`. -/
theorem measurable_deformedBerezinSymbol2F1 (n m : ℕ) :
    Measurable (deformedBerezinSymbol2F1 n m) := by
  have hmeas : ∀ l : ℕ, Measurable fun lam : ℝ ↦
      ordinaryHypergeometric (-lam) ((n : ℝ) + l) n (1 / 2 : ℝ) := fun l ↦ by
    have hx : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
    rw [show (fun lam : ℝ ↦ ordinaryHypergeometric (-lam) ((n : ℝ) + l) n (1 / 2 : ℝ)) = fun lam ↦
        ∑' k : ℕ, ordinaryHypergeometricCoefficient (-lam) ((n : ℝ) + l) n k * (1 / 2 : ℝ) ^ k
      from funext fun lam ↦ (hasSum_ordinaryHypergeometric (-lam) _ n hx).tsum_eq.symm]
    exact measurable_of_tendsto_metrizable (f := fun N lam ↦ ∑ k ∈ Finset.range N,
        ordinaryHypergeometricCoefficient (-lam) ((n : ℝ) + l) n k * (1 / 2 : ℝ) ^ k)
      (fun N ↦ Finset.measurable_sum _ fun k _ ↦ Measurable.mul
        ((by dsimp only [ordinaryHypergeometricCoefficient]; fun_prop : Continuous fun lam : ℝ ↦
          ordinaryHypergeometricCoefficient (-lam) ((n : ℝ) + l) n k).measurable)
        measurable_const) (tendsto_pi_nhds.mpr fun lam ↦ by
          rw [(hasSum_ordinaryHypergeometric (-lam) ((n : ℝ) + l) n hx).tsum_eq]
          exact (hasSum_ordinaryHypergeometric (-lam) ((n : ℝ) + l) n hx).tendsto_sum_nat)
  exact Measurable.ite measurableSet_Ici (Complex.measurable_ofReal.comp <| measurable_const.mul <|
    Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (hmeas l)) measurable_const
/-- Coincidence on `ℕ` (`main.tex` line 667): for every $n \ge 1$ and every $k \in \mathbb{N}$,
`deformedBerezinSymbol2F1 n m k = deformedBerezinSymbol3F2 n m k`. -/
theorem deformedBerezinSymbol2F1_natCast_eq {n : ℕ} [NeZero n] (m k : ℕ) :
    deformedBerezinSymbol2F1 n m (k : ℝ) = deformedBerezinSymbol3F2 n m (k : ℝ) := by
  have hn1 := nat_sub_one_gt_neg_one n; rw [deformedBerezinSymbol2F1_def]; dsimp only
  rw [ite_eq_left (Nat.cast_nonneg k), deformedBerezinSymbol3F2_natCast, fourierLaguerreCoeff_def,
    laguerreDampedProductCoeff_def]; congr 1
  have hint : ∀ l ∈ Finset.range (2 * m + 1), IntegrableOn (fun x : ℝ ↦
      (askourSigmaCoeff n m l / (l.factorial : ℝ)) * (Real.exp (-2 * x) * x ^ ((n : ℝ) + l - 1) *
        (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x)) (Set.Ioi 0) := fun l _ ↦
    (Polynomial.integrableOn_exp_neg_mul_rpow_mul_genLaguerre ((n : ℝ) - 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) two_pos k).const_mul _
  have hsum_int : (∫ x in Set.Ioi (0 : ℝ), x ^ ((n : ℝ) - 1) * Real.exp (-2 * x) *
      (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval x *
      (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval x *
      (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x) =
      ∑ l ∈ Finset.range (2 * m + 1), (askourSigmaCoeff n m l / (l.factorial : ℝ)) *
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-2 * x) * x ^ ((n : ℝ) + l - 1) *
          (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x := by
    simp_rw [← integral_const_mul]; rw [← integral_finsetSum _ hint]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx0 : 0 < x) ↦ ?_
    rw [show x ^ ((n : ℝ) - 1) * Real.exp (-2 * x) * (Polynomial.genLaguerre ℝ ((n : ℝ) - 1)
          m).eval x * (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval x *
          (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x = x ^ ((n : ℝ) - 1) *
        Real.exp (-2 * x) * ((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval x ^ 2) *
        (Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval x by ring,
      genLaguerre_sq_eq_sum_askourSigmaCoeff (n := n) m x, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show (n : ℝ) + (l : ℝ) - 1 = ((n : ℝ) - 1) + l by ring, Real.rpow_add hx0,
        Real.rpow_natCast]; ring
  rw [hsum_int, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.integral_exp_neg_mul_rpow_mul_genLaguerre_of_gt_neg_one hn1
    (by linarith [Nat.cast_nonneg (α := ℝ) l]) two_pos k]
  have hinv2 : ((2 : ℝ) ^ (-((n : ℝ) + l))) = (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [show -((n : ℝ) + l) = ((-(n : ℤ) : ℤ) : ℝ) + ((-(l : ℤ) : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_add two_pos, Real.rpow_intCast, Real.rpow_intCast]
  have hGnk : Real.Gamma (n + k) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have hGl : Real.Gamma ((n : ℝ) + l) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) l])).ne'
  rw [show (n : ℝ) + l - 1 + 1 = (n : ℝ) + l by ring, show (n : ℝ) - 1 + (k : ℝ) + 1 = (n : ℝ) + k
      by ring, show (n : ℝ) - 1 + 1 = (n : ℝ) by ring, show (k : ℝ) + ((n : ℝ) - 1) + 1 =
      (n : ℝ) + k by ring, show (2 : ℝ)⁻¹ = 1 / 2 from (one_div 2).symm, hinv2]
  field_simp [(gamma_nat_pos n).ne', hGnk, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    hGl, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]
private lemma norm_deformedBerezinSymbol3F2_natCast_le {n : ℕ} [NeZero n] (m : ℕ) :
    ∃ C > 0, ∀ k : ℕ, ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ ≤
      (Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2) * C *
        ((k : ℝ) + 1) ^ (2 * m) * (2 : ℝ) ^ (-(k : ℤ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_laguerreDampedProductCoeff (nat_sub_one_gt_neg_one n) m m
  refine ⟨C, hC, fun k ↦ ?_⟩
  rw [deformedBerezinSymbol3F2_natCast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity), show 2 * m = m + m by omega]
  exact (mul_le_mul_of_nonneg_left (hbound k) (by positivity)).trans_eq (by ring)
/-- Uniform boundedness of `deformedBerezinSymbol3F2 n m` on `ℕ` (and hence of
`deformedBerezinSymbol2F1 n m` on `ℕ`). -/
theorem exists_bound_deformedBerezinSymbol3F2_nat {n : ℕ} [NeZero n] (m : ℕ) :
    ∃ M : ℝ, ∀ k : ℕ, ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ ≤ M := by
  obtain ⟨C, _, hbound⟩ := norm_deformedBerezinSymbol3F2_natCast_le (n := n) m
  have hs : Summable fun k : ℕ ↦ ((k : ℝ) + 1) ^ (2 * m) * (2 : ℝ) ^ (-(k : ℤ)) :=
    (summable_add_one_pow_mul_half_pow (2 * m)).congr fun k ↦ by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  obtain ⟨B, hB⟩ := hs.tendsto_atTop_zero.bddAbove_range
  let pref := Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2
  exact ⟨pref * C * max B 1, fun k ↦ (hbound k).trans <| (mul_le_mul_of_nonneg_left
    ((hB (Set.mem_range_self k)).trans (le_max_left _ _)) (by positivity)).trans_eq'
    (by dsimp [pref]; ring)⟩
end Theorem32Symbols

/-! ### 4. Convergence Estimates Eqs. (3.26)–(3.40) and Kernel/Integral `HasSum` Identities -/
section ConvergenceEstimates
/-- **Equation (3.26) (`main.tex` line 492)**: exponential-polynomial bound
$\|g(k)\| \le \tau P(k) e^{-(\log 2) k}$ with $\deg P \le 2m + n$. -/
theorem deformedBerezinSymbol3F2_decay_eq326 {n : ℕ} [NeZero n] (m : ℕ) :
    ∃ (τ : ℝ) (P : Polynomial ℝ), 0 < τ ∧ P.natDegree ≤ 2 * m + n ∧ ∀ k : ℕ,
      ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ ≤
        τ * P.eval (k : ℝ) * Real.exp (-Real.log 2 * (k : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := norm_deformedBerezinSymbol3F2_natCast_le (n := n) m
  have hpref : 0 < Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 :=
    mul_pos (pow_pos Real.pi_pos n) (sq_pos_of_pos (div_pos (Nat.cast_pos.mpr
      (Nat.factorial_pos m)) (pochhammerNat_pos m)))
  refine ⟨Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 * C,
    (Polynomial.X + 1) ^ (2 * m), mul_pos hpref hC, Polynomial.natDegree_pow_le.trans
      (by rw [show (Polynomial.X + 1 : Polynomial ℝ) = Polynomial.X + Polynomial.C 1 from by simp,
        Polynomial.natDegree_X_add_C]; omega), fun k ↦ ?_⟩
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, neg_mul,
    Real.exp_neg, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
  exact (hbound k).trans_eq (by rw [zpow_neg, zpow_natCast])
private lemma eventually_poly_mul_half_pow_le_div_sq (D : ℕ) :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) + 1) ^ D * (2 : ℝ) ^ (-(k : ℤ)) ≤ C / ((k : ℝ) ^ 2) := by
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ D) * (1 / 2 : ℝ) ^ k)
      atTop (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.range (D + 1)) fun i _ ↦ by
      simpa using (summable_pow_mul_geometric_of_norm_lt_one (i + 2)
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).tendsto_atTop_zero.const_mul (D.choose i : ℝ)
    simp only [Finset.sum_const_zero] at hs; refine hs.congr fun k ↦ ?_
    rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [pow_add]; ring
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one),
    Filter.eventually_ge_atTop 1] with k hk hk1
  have hkd := Metric.mem_ball.mp hk
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hkd
  rw [zpow_neg, zpow_natCast, le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hk1)),
    mul_comm _ ((k : ℝ) ^ 2), ← mul_assoc]; simpa only [one_div, inv_pow] using hkd.le
/-- **Equation (3.28) (`main.tex` line 506)**: uniform $O(1 / k^2)$ decay of
$\|g(k)\| \cdot |L_k^{n-1}(\|z - w\|^2)|$ on $\|z - w\|^2 \le \omega$. -/
theorem deformedBerezinSymbol3F2_kernel_decay_eq328 {n : ℕ} [NeZero n] (m : ℕ) {ω : ℝ} :
    ∃ C > 0, ∀ᶠ k : ℕ in atTop, ∀ z w : EuclideanSpace ℂ (Fin n), ‖z - w‖ ^ 2 ≤ ω →
      ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ *
          |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2)| ≤
        C / ((k : ℝ) ^ 2) := by
  obtain ⟨C₀, _, hbound⟩ := norm_deformedBerezinSymbol3F2_natCast_le (n := n) m
  obtain ⟨C₁, _, hpow⟩ := eventually_poly_mul_half_pow_le_div_sq (2 * m + (n - 1))
  let pref := Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2
  let K := pref * C₀ * (n : ℝ) ^ (n - 1) * Real.exp (ω / 2) * C₁
  refine ⟨max K 1, by positivity, ?_⟩; filter_upwards [hpow] with k hk z w hzw
  have hlag : |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2)| ≤
      (n : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1) * Real.exp (ω / 2) :=
    (abs_eval_genLaguerre_sub_one_le n k (sq_nonneg ‖z - w‖)).trans (mul_le_mul
      (choose_add_sub_one_le n k) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (by positivity))
  have h1 := (mul_le_mul (hbound k) hlag (abs_nonneg _) (by positivity)).trans_eq
    (show pref * C₀ * ((k : ℝ) + 1) ^ (2 * m) * (2 : ℝ) ^ (-(k : ℤ)) *
        ((n : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1) * Real.exp (ω / 2)) =
      (pref * C₀ * (n : ℝ) ^ (n - 1) * Real.exp (ω / 2)) *
        (((k : ℝ) + 1) ^ (2 * m + (n - 1)) * (2 : ℝ) ^ (-(k : ℤ))) by
      rw [pow_add ((k : ℝ) + 1) (2 * m) (n - 1)]; ring)
  exact ((h1.trans (mul_le_mul_of_nonneg_left hk (by positivity))).trans_eq
    (by dsimp [K]; ring)).trans (div_le_div_of_nonneg_right (le_max_left K 1) (sq_nonneg _))
/-- **Equation (3.11) (`main.tex` line 354)**: pointwise Bargmann-series expansion of the deformed
Berezin kernel for every $n \ge 1$ and all $z, w \in \mathbb{C}^n$. -/
theorem hasSum_generalizedBargmannKernel_mul_deformedBerezinSymbol3F2 {n : ℕ} [NeZero n] (m : ℕ)
    (z w : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun k : ℕ ↦ generalizedBargmannKernel n k z w * deformedBerezinSymbol3F2 n m (k : ℝ))
      (((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) *
        Complex.exp (askourInner z w - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) *
        ((((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) m).eval (‖z - w‖ ^ 2)) ^ 2 : ℝ) : ℂ)) := by
  have hmul := (Complex.ofRealCLM.hasSum
    (hasSum_fourierLaguerreCoeff_mul_genLaguerre (n := n) m (sq_nonneg ‖z - w‖))).mul_left
    (((((m.factorial : ℝ) / pochhammerNat n m) ^ 2 : ℝ) : ℂ) * Complex.exp (askourInner z w))
  have hpi : (Real.pi ^ n : ℂ) ≠ 0 := by exact_mod_cast (pow_pos Real.pi_pos n).ne'
  convert hmul using 1
  · ext k; rw [generalizedBargmannKernel_apply, deformedBerezinSymbol3F2_natCast,
      Complex.ofRealCLM_apply]; push_cast; field_simp [hpi]
  · rw [Complex.ofRealCLM_apply, sub_eq_add_neg, Complex.exp_add]; push_cast; ring
private lemma norm_exp_inner_laguerre_le {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) (k : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} {M : ℝ} (hM : ‖φ w‖ ≤ M) :
    ‖Complex.exp (askourInner z w) *
        (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) * φ w *
        ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)‖ ≤
      (M * Real.exp (‖z‖ ^ 2 / 2)) * ((Real.exp (-‖z - w‖ ^ 2 / 2) *
        |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2)|) *
        Real.exp (-‖w‖ ^ 2 / 2)) := by
  have hexp : Real.exp (-‖w‖ ^ 2) * Real.exp (askourInner z w).re =
      Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-‖z - w‖ ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; linarith [norm_sub_sq_eq z w]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity))
    (Real.exp_pos _).le).trans_eq ?_
  linear_combination M * |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2)| * hexp
/-- **Equation (3.39) (`main.tex` line 582)**: uniform $O(\Gamma(n + k) / k!)$ bound on the
$k$-th kernel integral against a continuous compactly supported test function. -/
theorem norm_integral_bargmannKernel_mul_le_eq339 {n : ℕ} [NeZero n]
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ)
    (z : EuclideanSpace ℂ (Fin n)) (k : ℕ) :
    ‖∫ w : EuclideanSpace ℂ (Fin n), Complex.exp (askourInner z w) *
        (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) * φ w *
        ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)‖ ≤
      (2 * Real.pi ^ n / Real.Gamma n) * (⨆ w, ‖φ w‖) * Real.exp (‖z‖ ^ 2) *
        (Real.Gamma (n + k) / (k.factorial : ℝ)) := by
  obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_cont
  have hbdd : BddAbove (Set.range fun w ↦ ‖φ w‖) := ⟨M, by rintro _ ⟨w, rfl⟩; exact hM w⟩
  have hS0 : 0 ≤ ⨆ w, ‖φ w‖ := le_ciSup_of_le hbdd z (norm_nonneg _)
  obtain ⟨hint, hcs⟩ := laguerre_exp_half_prod_bound z k
  have hm := (norm_integral_le_integral_norm _).trans <| ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (hint.const_mul ((⨆ w, ‖φ w‖) *
      Real.exp (‖z‖ ^ 2 / 2))) (Eventually.of_forall fun w ↦ norm_exp_inner_laguerre_le z w k
        (le_ciSup hbdd w))).trans_eq (integral_const_mul _ _)).trans
    (mul_le_mul_of_nonneg_left hcs (mul_nonneg hS0 (Real.exp_pos _).le))
  have hGn := (gamma_nat_pos n).ne'
  have hcho : ((k + (n - 1)).choose k : ℝ) = Real.Gamma (n + k) / (Real.Gamma n * k.factorial) := by
    rw [div_mul_eq_div_div, div_right_comm, gamma_add_div_fact_eq_mul_choose]; field_simp [hGn]
  have hsqrt_le : Real.sqrt (((k + (n - 1)).choose k : ℝ)) ≤
      2 * (Real.Gamma (n + k) / (Real.Gamma n * (k.factorial : ℝ))) := by
    rw [← hcho]; linarith [Real.sqrt_le_iff.mpr ⟨by positivity,
      le_self_pow₀ (one_le_choose_add_sub_one n k) (by norm_num)⟩]
  have hexp : Real.exp (‖z‖ ^ 2 / 2) ≤ Real.exp (‖z‖ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith [sq_nonneg ‖z‖])
  exact hm.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hexp hS0)
    (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) (by positivity)
    (mul_nonneg hS0 (Real.exp_pos _).le)).trans_eq (by field_simp [hGn])
/-- **Equation (3.40) (`main.tex` line 589)**: $O(1 / k^2)$ decay of the $k$-th term of the
integrated Bargmann series against a continuous compactly supported test function. -/
theorem norm_deformedBerezinSymbol3F2_mul_integral_le_eq340 {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ∃ ϑ > 0, ∀ᶠ k : ℕ in atTop,
      ‖deformedBerezinSymbol3F2 n m (k : ℝ) *
          ∫ w : EuclideanSpace ℂ (Fin n), generalizedBargmannKernel n k z w * φ w
            ∂complexGaussianMeasure n‖ ≤ ϑ / ((k : ℝ) ^ 2) := by
  obtain ⟨C₀, _, hbound⟩ := norm_deformedBerezinSymbol3F2_natCast_le (n := n) m
  obtain ⟨C₁, _, hpow⟩ := eventually_poly_mul_half_pow_le_div_sq (2 * m + (n - 1))
  obtain ⟨Mφ, hMφ⟩ := hφ_cpt.exists_bound_of_continuous hφ_cont
  let S : ℝ := ⨆ w, ‖φ w‖
  have hS_nn : 0 ≤ S := le_ciSup_of_le ⟨Mφ, by rintro _ ⟨w, rfl⟩; exact hMφ w⟩ z (norm_nonneg _)
  let pref := Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2
  let K₀ := pref * C₀ * (2 * S * Real.exp (‖z‖ ^ 2) * (n : ℝ) ^ (n - 1)) * C₁
  refine ⟨max K₀ 1, by positivity, ?_⟩; filter_upwards [hpow] with k hk
  have hgam : Real.Gamma (n + k) / (k.factorial : ℝ) ≤
      Real.Gamma n * (n : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1) :=
    (gamma_add_div_fact_eq_mul_choose n k).symm ▸ (mul_le_mul_of_nonneg_left
      (choose_add_sub_one_le n k) (gamma_nat_pos n).le).trans_eq (by ring)
  have hint_rew : (∫ w : EuclideanSpace ℂ (Fin n), generalizedBargmannKernel n k z w * φ w
        ∂complexGaussianMeasure n) =
      ((Real.pi : ℂ) ^ n)⁻¹ * ∫ w : EuclideanSpace ℂ (Fin n), Complex.exp (askourInner z w) *
        (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) * φ w *
        ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ) := by
    rw [integral_complexGaussianMeasure_complex, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [generalizedBargmannKernel_apply]; ring)
  have h339 := (norm_integral_bargmannKernel_mul_le_eq339 hφ_cont hφ_cpt z k).trans
    (mul_le_mul_of_nonneg_left hgam (by positivity))
  rw [norm_mul, hint_rew, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi_ne := pow_ne_zero n Real.pi_pos.ne'; have hgn_ne := (gamma_nat_pos n).ne'
  have hprod := mul_le_mul (hbound k) (mul_le_mul_of_nonneg_left h339
    (inv_nonneg.mpr (pow_nonneg Real.pi_pos.le n))) (by positivity) (by positivity)
  have heq : Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2 * C₀ *
      ((k : ℝ) + 1) ^ (2 * m) * (2 : ℝ) ^ (-(k : ℤ)) * ((Real.pi ^ n)⁻¹ *
        ((2 * Real.pi ^ n / Real.Gamma n * ⨆ w, ‖φ w‖) * Real.exp (‖z‖ ^ 2) *
          (Real.Gamma n * (n : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1)))) =
      (pref * C₀ * (2 * S * Real.exp (‖z‖ ^ 2) * (n : ℝ) ^ (n - 1))) *
        (((k : ℝ) + 1) ^ (2 * m + (n - 1)) * (2 : ℝ) ^ (-(k : ℤ))) := by
    dsimp [pref, S]; rw [pow_add ((k : ℝ) + 1) (2 * m) (n - 1)]; field_simp [hpi_ne, hgn_ne]
  exact (((hprod.trans_eq heq).trans (mul_le_mul_of_nonneg_left hk (by positivity))).trans_eq
    (by dsimp [K₀]; ring)).trans (div_le_div_of_nonneg_right (le_max_left K₀ 1) (sq_nonneg _))
/-- **Fubini series identity (`main.tex` eq. (3.29))**: termwise Bargmann-integral expansion of
`deformedBerezinTransform n m φ z` for continuous compactly supported `φ`. -/
theorem hasSum_deformedBerezinSymbol3F2_mul_integral_bargmannKernel {n : ℕ} [NeZero n] (m : ℕ)
    {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ_cont : Continuous φ) (hφ_cpt : HasCompactSupport φ)
    (z : EuclideanSpace ℂ (Fin n)) :
    HasSum (fun k : ℕ ↦ deformedBerezinSymbol3F2 n m (k : ℝ) *
        ∫ w : EuclideanSpace ℂ (Fin n), generalizedBargmannKernel n k z w * φ w
          ∂complexGaussianMeasure n)
      (deformedBerezinTransform n m φ z) := by
  obtain ⟨Mφ, hMφ⟩ := hφ_cpt.exists_bound_of_continuous hφ_cont
  have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ z)
  let F : ℕ → EuclideanSpace ℂ (Fin n) → ℂ := fun k w ↦
    deformedBerezinSymbol3F2 n m (k : ℝ) * (generalizedBargmannKernel n k z w * φ w)
  have hF_bnd : ∀ (k : ℕ) (w : EuclideanSpace ℂ (Fin n)), Real.exp (-‖w‖ ^ 2) * ‖F k w‖ ≤
      ((Real.pi ^ n)⁻¹ * Real.exp (‖z‖ ^ 2 / 2) * Mφ * ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖) *
        ((Real.exp (-‖z - w‖ ^ 2 / 2) *
          |(Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2)|) *
          Real.exp (-‖w‖ ^ 2 / 2)) := fun k w ↦ by
    have heq : Real.exp (-‖w‖ ^ 2) * ‖F k w‖ = (Real.pi ^ n)⁻¹ *
        ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ * ‖Complex.exp (askourInner z w) *
          (((Polynomial.genLaguerre ℝ ((n : ℝ) - 1) k).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) * φ w *
          ((Real.exp (-‖w‖ ^ 2) : ℝ) : ℂ)‖ := by
      dsimp [F]; simp only [norm_mul, generalizedBargmannKernel_apply, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]; ring
    rw [heq]; exact (mul_le_mul_of_nonneg_left (norm_exp_inner_laguerre_le z w k (hMφ w))
      (by positivity)).trans_eq (by ring)
  have hF_int : ∀ k : ℕ, Integrable (F k) (complexGaussianMeasure n) := fun k ↦ by
    have : Continuous fun w : EuclideanSpace ℂ (Fin n) ↦ askourInner z w := by
      simp_rw [askourInner_apply]; fun_prop
    have hFc : Continuous (F k) := by dsimp [F]; simp_rw [generalizedBargmannKernel_apply]; fun_prop
    rw [integrable_complexGaussianMeasure_iff]
    refine (((laguerre_exp_half_prod_bound z k).1).const_mul _).mono'
      ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).smul hFc).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]; exact hF_bnd k w)
  obtain ⟨C₀, _, hbound⟩ := norm_deformedBerezinSymbol3F2_natCast_le (n := n) m
  let pref := Real.pi ^ n * ((m.factorial : ℝ) / pochhammerNat n m) ^ 2
  let A := ((Real.pi ^ n)⁻¹ * Real.exp (‖z‖ ^ 2 / 2) * Mφ) * (pref * C₀) *
    (Real.pi ^ n * (n : ℝ) ^ (n - 1))
  have hF_sum : Summable fun k : ℕ ↦ ∫ w, ‖F k w‖ ∂complexGaussianMeasure n :=
    ((summable_add_one_pow_mul_half_pow (2 * m + (n - 1))).mul_left A).of_nonneg_of_le
      (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ by
    obtain ⟨hint, hcs⟩ := laguerre_exp_half_prod_bound z k
    have hn := (hF_int k).norm; rw [integrable_complexGaussianMeasure_iff] at hn
    have hF_le : ∫ w, ‖F k w‖ ∂complexGaussianMeasure n ≤ ((Real.pi ^ n)⁻¹ *
        Real.exp (‖z‖ ^ 2 / 2) * Mφ * ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖) *
        (Real.pi ^ n * Real.sqrt (((k + (n - 1)).choose k : ℝ))) := by
      rw [integral_complexGaussianMeasure]
      exact ((integral_mono (hn.congr (Eventually.of_forall fun _ ↦ by simp [smul_eq_mul]))
        (hint.const_mul _) (fun w ↦ by simpa [smul_eq_mul] using hF_bnd k w)).trans_eq
        (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hcs (by positivity))
    have hsym : ‖deformedBerezinSymbol3F2 n m (k : ℝ)‖ ≤
        pref * C₀ * ((k : ℝ) + 1) ^ (2 * m) * (1 / 2 : ℝ) ^ k :=
      (hbound k).trans_eq (by rw [zpow_neg, zpow_natCast, one_div, inv_pow])
    have hsqrt : Real.sqrt (((k + (n - 1)).choose k : ℝ)) ≤
        (n : ℝ) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ (one_le_choose_add_sub_one n k)
        (by norm_num)⟩).trans (choose_add_sub_one_le n k)
    exact hF_le.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hsym (by positivity))
      (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (by positivity) (by positivity)).trans_eq
      (by dsimp [A]; rw [pow_add]; ring)
  have hfub := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : (∫ w, ∑' k : ℕ, F k w ∂complexGaussianMeasure n) =
      deformedBerezinTransform n m φ z := by
    rw [deformedBerezinTransform_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    have hk := (hasSum_generalizedBargmannKernel_mul_deformedBerezinSymbol3F2 m z w).mul_right (φ w)
    exact ((tsum_congr fun k ↦ by dsimp [F]; ring).trans hk.tsum_eq).trans (by ring)
  rw [htsum_eq] at hfub; exact hfub.congr_fun fun k ↦ (integral_const_mul _ _).symm
end ConvergenceEstimates
end Papers.arxiv_1210_7734
