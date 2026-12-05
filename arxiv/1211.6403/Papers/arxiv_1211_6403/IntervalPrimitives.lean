module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Soranzo, Emanuela Epure,
   "Practical Explicitly Invertible Approximation to 4 Decimals of Normal Cumulative
   Distribution Function Modifying Winitzki's Approximation of erf", arXiv:1211.6403,
   https://arxiv.org/abs/1211.6403. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1211_6403.Defs
public import PaperLib.Data.Rat.Interval
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interval Arithmetic Primitives, Argument-Reduced Exp, and Gaussian Quadrature

Constructs computable outward-rounded fixed-point (`ScaledInterval` at scale `10 ^ 10`) primitives
and verified Gaussian integral enclosures:
- Fixed-point scale `certScale = 10 ^ 10`, integer scaling `ivScaleInt`, natural division
  `ivDivNat`, magnitude upper bound `ivAbsHi`, and certified rational enclosures for `(2π)^(-1/2)`,
  `2 / π`, `2 / (3π)`, and `4 / π`.
- Argument-reduced outward-rounded `exp(-t)` via 64th-power scaling and `Real.expNegTaylorPoly`.
- Hermite degree-5 symmetric quadrature `quadStep5` for `Φ(b) - Φ(a)` with telescoping integral
  Taylor remainder.
- Alternating Gaussian integral Taylor enclosure `stdCdfTaylorIv` for `standardNormalCdf`.

## Main declarations

- `Papers.arxiv_1211_6403.certScale`, `Papers.arxiv_1211_6403.ivScaleInt`,
  `Papers.arxiv_1211_6403.ivDivNat`, `Papers.arxiv_1211_6403.ivAbsHi`: fixed-point scale and
  scaled-interval operations.
- `Papers.arxiv_1211_6403.invSqrt2PiIv`, `Papers.arxiv_1211_6403.twoDivPiIv`,
  `Papers.arxiv_1211_6403.twoDiv3PiIv`, `Papers.arxiv_1211_6403.fourDivPiIv`: ten-decimal
  certified enclosures for normalization constants.
- `Papers.arxiv_1211_6403.expNegIv`, `Papers.arxiv_1211_6403.mem_expNegIv`: verified
  outward-rounded `Real.exp (-x)` evaluator on `[0, ∞)`.
- `Papers.arxiv_1211_6403.quadStep5`, `Papers.arxiv_1211_6403.mem_quadStep5`: degree-5
  Hermite quadrature step for `standardNormalCdf`.
- `Papers.arxiv_1211_6403.stdCdfTaylorIv`, `Papers.arxiv_1211_6403.mem_stdCdfTaylorIv`:
  Taylor-series enclosure of `standardNormalCdf` at nonnegative intervals.

## Source correspondence

From `WiniArxSecondSent.tex` (`arXiv:1211.6403`):
- Interval arithmetic and quadrature primitives supporting the uniform error bounds on `[0, ∞)`
  for `\label{eq:ourPhiSimple}`, and `erfSimple` (lines 103–192).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1211_6403

open MeasureTheory ProbabilityTheory Real
open scoped Interval

/-! ### Fixed-Point Scale, Integer Helpers, and Certified Constants -/

/-- Fixed-point scaling factor $S = 10^{10}$ for kernel-checked interval arithmetic. -/
def certScale : ℕ := 10000000000

/-- Positivity of `certScale`. -/
theorem certScale_pos : 0 < certScale := by
  decide

/-- Definitional value of `certScale`. -/
theorem certScale_eq : certScale = 10 ^ 10 := by
  decide

/-- Exact scaling of a `ScaledInterval` by an integer `k : ℤ`. -/
def ivScaleInt (k : ℤ) (I : ScaledInterval) : ScaledInterval :=
  if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩

/-- Soundness of `ivScaleInt`. -/
theorem mem_ivScaleInt {k : ℤ} {I : ScaledInterval} {x : ℝ}
    (hx : I.mem certScale x) : (ivScaleInt k I).mem certScale ((k : ℝ) * x) := by
  rw [ivScaleInt, ScaledInterval.mem_def]
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := Int.cast_nonneg hk
    constructor
    · rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hx.1 hkR
    · rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hx.2 hkR
  · have hkR : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_not_ge hk)
    constructor
    · rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonpos_left hx.2 hkR
    · rw [Int.cast_mul, mul_div_assoc]
      exact mul_le_mul_of_nonpos_left hx.1 hkR

/-- Outward-rounded division of a `ScaledInterval` by a positive natural number `k`. -/
def ivDivNat (I : ScaledInterval) (k : ℕ) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv I.lo k, ScaledInterval.ceilDiv I.hi k⟩

/-- Defining formula for `ivDivNat`. -/
theorem ivDivNat_def (I : ScaledInterval) (k : ℕ) :
    ivDivNat I k = ⟨ScaledInterval.floorDiv I.lo k, ScaledInterval.ceilDiv I.hi k⟩ := rfl

@[simp] theorem ivDivNat_lo (I : ScaledInterval) (k : ℕ) :
    (ivDivNat I k).lo = ScaledInterval.floorDiv I.lo k := rfl

@[simp] theorem ivDivNat_hi (I : ScaledInterval) (k : ℕ) :
    (ivDivNat I k).hi = ScaledInterval.ceilDiv I.hi k := rfl

/-- Soundness of `ivDivNat` for `0 < k`. -/
theorem mem_ivDivNat {I : ScaledInterval} {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : I.mem certScale x) : (ivDivNat I k).mem certScale (x / (k : ℝ)) := by
  rw [ivDivNat, ScaledInterval.mem_def]
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  have hlo := ScaledInterval.floorDiv_le_div (a := I.lo) hk
  have hhi := ScaledInterval.div_le_ceilDiv (a := I.hi) hk
  constructor
  · calc
      (ScaledInterval.floorDiv I.lo k : ℝ) / certScale
          ≤ ((I.lo : ℝ) / k) / certScale := div_le_div_of_nonneg_right hlo hS.le
      _ = ((I.lo : ℝ) / certScale) / k := by ring
      _ ≤ x / k := div_le_div_of_nonneg_right hx.1 hkR.le
  · calc
      x / k ≤ ((I.hi : ℝ) / certScale) / k := div_le_div_of_nonneg_right hx.2 hkR.le
      _ = ((I.hi : ℝ) / certScale) / k := rfl
      _ = ((I.hi : ℝ) / k) / certScale := by ring
      _ ≤ (ScaledInterval.ceilDiv I.hi k : ℝ) / certScale :=
          div_le_div_of_nonneg_right hhi hS.le

/-- Scaled upper bound on `|x|` for `x ∈ I`. -/
def ivAbsHi (I : ScaledInterval) : ℤ :=
  max (-I.lo) I.hi

/-- Soundness of `ivAbsHi`. -/
theorem abs_le_ivAbsHi {I : ScaledInterval} {x : ℝ} (hx : I.mem certScale x) :
    |x| ≤ (ivAbsHi I : ℝ) / certScale := by
  have hS : (0 : ℝ) ≤ certScale := Nat.cast_nonneg _
  rw [ivAbsHi, Int.cast_max, Int.cast_neg, ← max_div_div_right hS, neg_div]
  refine abs_le.mpr ⟨?_, le_trans hx.2 (le_max_right _ _)⟩
  have h1 : -((I.lo : ℝ) / certScale) ≤ max (-((I.lo : ℝ) / certScale)) ((I.hi : ℝ) / certScale) :=
    le_max_left _ _
  linarith [hx.1]

/-- Certified enclosure of `(Real.sqrt (2 * Real.pi))⁻¹` at `certScale`. -/
def invSqrt2PiIv : ScaledInterval :=
  ⟨3989422804, 3989422805⟩

/-- Soundness of `invSqrt2PiIv`. -/
theorem mem_invSqrt2PiIv :
    invSqrt2PiIv.mem certScale (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [invSqrt2PiIv, ScaledInterval.mem_mk, certScale_eq]
  constructor
  · have h := Real.inv_sqrt_two_pi_gt
    linarith [show (3989422804 : ℝ) / (10 ^ 10 : ℕ) = 0.3989422804 by norm_num]
  · have h := Real.inv_sqrt_two_pi_lt
    linarith [show (3989422805 : ℝ) / (10 ^ 10 : ℕ) = 0.3989422805 by norm_num]

/-- Certified enclosure of `2 / Real.pi` at `certScale`. -/
def twoDivPiIv : ScaledInterval :=
  ⟨6366197723, 6366197724⟩

/-- Soundness of `twoDivPiIv`. -/
theorem mem_twoDivPiIv : twoDivPiIv.mem certScale (2 / Real.pi) := by
  rw [twoDivPiIv, ScaledInterval.mem_mk, certScale_eq]
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_eq : ((10 ^ 10 : ℕ) : ℝ) = (10 : ℝ) ^ 10 := by norm_num
  rw [hS_eq]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hpi]
    have h1 : (6366197723 : ℝ) * Real.pi ≤ (6366197723 : ℝ) * 3.14159265358979323847 := by
      gcongr
    have h2 : (6366197723 : ℝ) * 3.14159265358979323847 ≤ 2 * (10 : ℝ) ^ 10 := by norm_num
    exact h1.trans h2
  · rw [div_le_div_iff₀ hpi (by positivity)]
    have h1 : (6366197724 : ℝ) * 3.14159265358979323846 ≤ (6366197724 : ℝ) * Real.pi := by
      gcongr
    have h2 : 2 * (10 : ℝ) ^ 10 ≤ (6366197724 : ℝ) * 3.14159265358979323846 := by norm_num
    exact h2.trans h1

/-- Certified enclosure of `2 / (3 * Real.pi)` at `certScale`. -/
def twoDiv3PiIv : ScaledInterval :=
  ⟨2122065907, 2122065908⟩

/-- Soundness of `twoDiv3PiIv`. -/
theorem mem_twoDiv3PiIv : twoDiv3PiIv.mem certScale (2 / (3 * Real.pi)) := by
  rw [twoDiv3PiIv, ScaledInterval.mem_mk, certScale_eq]
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_eq : ((10 ^ 10 : ℕ) : ℝ) = (10 : ℝ) ^ 10 := by norm_num
  rw [hS_eq]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (2122065907 : ℝ) * (3 * Real.pi) ≤
        (2122065907 : ℝ) * (3 * 3.14159265358979323847) := by gcongr
    have h2 : (2122065907 : ℝ) * (3 * 3.14159265358979323847) ≤ 2 * (10 : ℝ) ^ 10 := by
      norm_num
    exact h1.trans h2
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (2122065908 : ℝ) * (3 * 3.14159265358979323846) ≤
        (2122065908 : ℝ) * (3 * Real.pi) := by gcongr
    have h2 : 2 * (10 : ℝ) ^ 10 ≤ (2122065908 : ℝ) * (3 * 3.14159265358979323846) := by
      norm_num
    exact h2.trans h1

/-- Certified enclosure of `4 / Real.pi` at `certScale`. -/
def fourDivPiIv : ScaledInterval :=
  ⟨12732395447, 12732395448⟩

/-- Soundness of `fourDivPiIv`. -/
theorem mem_fourDivPiIv : fourDivPiIv.mem certScale (4 / Real.pi) := by
  rw [fourDivPiIv, ScaledInterval.mem_mk, certScale_eq]
  have hpi_lo := Real.pi_gt_d20
  have hpi_hi := Real.pi_lt_d20
  have hpi : 0 < Real.pi := Real.pi_pos
  have hS_eq : ((10 ^ 10 : ℕ) : ℝ) = (10 : ℝ) ^ 10 := by norm_num
  rw [hS_eq]
  constructor
  · rw [div_le_div_iff₀ (by positivity) hpi]
    have h1 : (12732395447 : ℝ) * Real.pi ≤ (12732395447 : ℝ) * 3.14159265358979323847 := by
      gcongr
    have h2 : (12732395447 : ℝ) * 3.14159265358979323847 ≤ 4 * (10 : ℝ) ^ 10 := by norm_num
    exact h1.trans h2
  · rw [div_le_div_iff₀ hpi (by positivity)]
    have h1 : (12732395448 : ℝ) * 3.14159265358979323846 ≤ (12732395448 : ℝ) * Real.pi := by
      gcongr
    have h2 : 4 * (10 : ℝ) ^ 10 ≤ (12732395448 : ℝ) * 3.14159265358979323846 := by norm_num
    exact h2.trans h1

/-! ### Argument-Reduced Exponential `exp(-t)` via `Real.expNegTaylorPoly` -/

/-- Pure-`ℕ` degree-10 Taylor lower bound for `exp(-r / certScale)` in scaled fixed-point. -/
def expTaylor10LoNat (r : ℕ) : ℕ :=
  let r2L := Nat.div (Nat.mul r r) 10000000000
  let r2H := Nat.div (Nat.add (Nat.mul r r) 9999999999) 10000000000
  let r3H := Nat.div (Nat.add (Nat.mul r2H r) 9999999999) 10000000000
  let r4L := Nat.div (Nat.mul r2L r2L) 10000000000
  let r4H := Nat.div (Nat.add (Nat.mul r2H r2H) 9999999999) 10000000000
  let r5H := Nat.div (Nat.add (Nat.mul r4H r) 9999999999) 10000000000
  let r6L := Nat.div (Nat.mul r4L r2L) 10000000000
  let r6H := Nat.div (Nat.add (Nat.mul r4H r2H) 9999999999) 10000000000
  let r7H := Nat.div (Nat.add (Nat.mul r6H r) 9999999999) 10000000000
  let r8L := Nat.div (Nat.mul r4L r4L) 10000000000
  let r8H := Nat.div (Nat.add (Nat.mul r4H r4H) 9999999999) 10000000000
  let r9H := Nat.div (Nat.add (Nat.mul r8H r) 9999999999) 10000000000
  let pos := Nat.add 10000000000 (Nat.add (Nat.div r2L 2) (Nat.add (Nat.div r4L 24)
    (Nat.add (Nat.div r6L 720) (Nat.div r8L 40320))))
  let neg := Nat.add r (Nat.add (Nat.div (Nat.add r3H 5) 6)
    (Nat.add (Nat.div (Nat.add r5H 119) 120)
      (Nat.add (Nat.div (Nat.add r7H 5039) 5040) (Nat.div (Nat.add r9H 362879) 362880))))
  Nat.sub pos neg

/-- Pure-`ℕ` degree-11 Taylor upper bound for `exp(-r / certScale)` in scaled fixed-point. -/
def expTaylor11HiNat (r : ℕ) : ℕ :=
  let r2L := Nat.div (Nat.mul r r) 10000000000
  let r2H := Nat.div (Nat.add (Nat.mul r r) 9999999999) 10000000000
  let r3L := Nat.div (Nat.mul r2L r) 10000000000
  let r4L := Nat.div (Nat.mul r2L r2L) 10000000000
  let r4H := Nat.div (Nat.add (Nat.mul r2H r2H) 9999999999) 10000000000
  let r5L := Nat.div (Nat.mul r4L r) 10000000000
  let r6L := Nat.div (Nat.mul r4L r2L) 10000000000
  let r6H := Nat.div (Nat.add (Nat.mul r4H r2H) 9999999999) 10000000000
  let r7L := Nat.div (Nat.mul r6L r) 10000000000
  let r8L := Nat.div (Nat.mul r4L r4L) 10000000000
  let r8H := Nat.div (Nat.add (Nat.mul r4H r4H) 9999999999) 10000000000
  let r9L := Nat.div (Nat.mul r8L r) 10000000000
  let r10H := Nat.div (Nat.add (Nat.mul r8H r2H) 9999999999) 10000000000
  let pos := Nat.add 10000000000 (Nat.add (Nat.div (Nat.add r2H 1) 2)
    (Nat.add (Nat.div (Nat.add r4H 23) 24) (Nat.add (Nat.div (Nat.add r6H 719) 720)
      (Nat.add (Nat.div (Nat.add r8H 40319) 40320)
        (Nat.div (Nat.add r10H 3628799) 3628800)))))
  let neg := Nat.add r (Nat.add (Nat.div r3L 6) (Nat.add (Nat.div r5L 120)
    (Nat.add (Nat.div r7L 5040) (Nat.div r9L 362880))))
  if Nat.ble neg pos then Nat.sub pos neg else 10000000000

/-- Lower-rounded 64th power in scaled fixed-point `ℕ`. -/
def sqPow64NatLo (z : ℕ) : ℕ :=
  let s1 := Nat.div (Nat.mul z z) 10000000000
  let s2 := Nat.div (Nat.mul s1 s1) 10000000000
  let s3 := Nat.div (Nat.mul s2 s2) 10000000000
  let s4 := Nat.div (Nat.mul s3 s3) 10000000000
  let s5 := Nat.div (Nat.mul s4 s4) 10000000000
  Nat.div (Nat.mul s5 s5) 10000000000

/-- Upper-rounded 64th power in scaled fixed-point `ℕ`. -/
def sqPow64NatHi (z : ℕ) : ℕ :=
  let s1 := Nat.div (Nat.add (Nat.mul z z) 9999999999) 10000000000
  let s2 := Nat.div (Nat.add (Nat.mul s1 s1) 9999999999) 10000000000
  let s3 := Nat.div (Nat.add (Nat.mul s2 s2) 9999999999) 10000000000
  let s4 := Nat.div (Nat.add (Nat.mul s3 s3) 9999999999) 10000000000
  let s5 := Nat.div (Nat.add (Nat.mul s4 s4) 9999999999) 10000000000
  Nat.div (Nat.add (Nat.mul s5 s5) 9999999999) 10000000000

private lemma natDiv_le {a d : ℕ} (hd : 0 < d) : (Nat.div a d : ℝ) ≤ (a : ℝ) / d := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast Nat.div_mul_le_self a d

private lemma le_natDivHi {a d : ℕ} (hd : 0 < d) :
    (a : ℝ) / d ≤ (Nat.div (Nat.add a (Nat.sub d 1)) d : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  have hle : a ≤ (a + (d - 1)) / d * d := by
    have hm := Nat.div_add_mod (a + (d - 1)) d
    have hlt := Nat.mod_lt (a + (d - 1)) hd
    rw [Nat.mul_comm] at hm
    omega
  exact_mod_cast hle

private lemma natMulLo_le {a b : ℕ} {x y : ℝ}
    (hx : (a : ℝ) / certScale ≤ x) (hy : (b : ℝ) / certScale ≤ y) :
    (Nat.div (Nat.mul a b) 10000000000 : ℝ) / certScale ≤ x * y := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  have ha0 : 0 ≤ (a : ℝ) / certScale := div_nonneg (Nat.cast_nonneg _) hS.le
  have hb0 : 0 ≤ (b : ℝ) / certScale := div_nonneg (Nat.cast_nonneg _) hS.le
  have hdiv : (Nat.div (Nat.mul a b) 10000000000 : ℝ) / certScale ≤
      ((a : ℝ) / certScale) * ((b : ℝ) / certScale) := by
    have h : (Nat.div (a * b) certScale : ℝ) ≤ ((a * b : ℕ) : ℝ) / certScale :=
      natDiv_le (a := a * b) certScale_pos
    have h1 := div_le_div_of_nonneg_right h hS.le
    change (Nat.div (Nat.mul a b) 10000000000 : ℝ) / certScale ≤
        ((a * b : ℕ) : ℝ) / certScale / certScale at h1
    refine h1.trans_eq ?_
    push_cast
    ring
  exact hdiv.trans (mul_le_mul hx hy hb0 (ha0.trans hx))

private lemma le_natMulHi {a b : ℕ} {x y : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (a : ℝ) / certScale) (hy : y ≤ (b : ℝ) / certScale) :
    x * y ≤ (Nat.div (Nat.add (Nat.mul a b) 9999999999) 10000000000 : ℝ) / certScale := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  have hdiv : ((a : ℝ) / certScale) * ((b : ℝ) / certScale) ≤
      (Nat.div (Nat.add (Nat.mul a b) 9999999999) 10000000000 : ℝ) / certScale := by
    have h : ((a * b : ℕ) : ℝ) / certScale ≤
        (Nat.div (Nat.add (a * b) (Nat.sub certScale 1)) certScale : ℝ) :=
      le_natDivHi (a := a * b) certScale_pos
    have h1 := div_le_div_of_nonneg_right h hS.le
    change ((a * b : ℕ) : ℝ) / certScale / certScale ≤
        (Nat.div (Nat.add (Nat.mul a b) 9999999999) 10000000000 : ℝ) / certScale at h1
    refine (Eq.trans_le ?_ h1)
    push_cast
    ring
  rcases le_total 0 y with hy0 | hy0
  · exact (mul_le_mul hx hy hy0 (div_nonneg (Nat.cast_nonneg _) hS.le)).trans hdiv
  · exact (mul_nonpos_of_nonneg_of_nonpos hx0 hy0).trans
      (div_nonneg (Nat.cast_nonneg _) hS.le)

private lemma expNegTaylorPoly_10_eq (r : ℝ) :
    Real.expNegTaylorPoly 10 r =
      (1 + r ^ 2 / 2 + r ^ 4 / 24 + r ^ 6 / 720 + r ^ 8 / 40320) -
        (r + r ^ 3 / 6 + r ^ 5 / 120 + r ^ 7 / 5040 + r ^ 9 / 362880) := by
  simp only [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

private lemma expNegTaylorPoly_11_eq (r : ℝ) :
    Real.expNegTaylorPoly 11 r =
      (1 + r ^ 2 / 2 + r ^ 4 / 24 + r ^ 6 / 720 + r ^ 8 / 40320 + r ^ 10 / 3628800) -
        (r + r ^ 3 / 6 + r ^ 5 / 120 + r ^ 7 / 5040 + r ^ 9 / 362880) := by
  simp only [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

private lemma expTaylor10LoNat_le (r : ℕ) :
    (expTaylor10LoNat r : ℝ) / certScale ≤ Real.exp (-((r : ℝ) / certScale)) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  set rR : ℝ := (r : ℝ) / certScale
  have hrR : 0 ≤ rR := div_nonneg (Nat.cast_nonneg _) hS.le
  set r2L := Nat.div (Nat.mul r r) 10000000000
  set r2H := Nat.div (Nat.add (Nat.mul r r) 9999999999) 10000000000
  set r3H := Nat.div (Nat.add (Nat.mul r2H r) 9999999999) 10000000000
  set r4L := Nat.div (Nat.mul r2L r2L) 10000000000
  set r4H := Nat.div (Nat.add (Nat.mul r2H r2H) 9999999999) 10000000000
  set r5H := Nat.div (Nat.add (Nat.mul r4H r) 9999999999) 10000000000
  set r6L := Nat.div (Nat.mul r4L r2L) 10000000000
  set r6H := Nat.div (Nat.add (Nat.mul r4H r2H) 9999999999) 10000000000
  set r7H := Nat.div (Nat.add (Nat.mul r6H r) 9999999999) 10000000000
  set r8L := Nat.div (Nat.mul r4L r4L) 10000000000
  set r8H := Nat.div (Nat.add (Nat.mul r4H r4H) 9999999999) 10000000000
  set r9H := Nat.div (Nat.add (Nat.mul r8H r) 9999999999) 10000000000
  have hr2L : (r2L : ℝ) / certScale ≤ rR ^ 2 := by
    rw [sq]; exact natMulLo_le (x := rR) (y := rR) le_rfl le_rfl
  have hr2H : rR ^ 2 ≤ (r2H : ℝ) / certScale := by
    rw [sq]; exact le_natMulHi hrR (x := rR) (y := rR) le_rfl le_rfl
  have hr3H : rR ^ 3 ≤ (r3H : ℝ) / certScale := by
    rw [show rR ^ 3 = rR ^ 2 * rR by ring]
    exact le_natMulHi (by positivity) hr2H (y := rR) le_rfl
  have hr4L : (r4L : ℝ) / certScale ≤ rR ^ 4 := by
    rw [show rR ^ 4 = rR ^ 2 * rR ^ 2 by ring]; exact natMulLo_le hr2L hr2L
  have hr4H : rR ^ 4 ≤ (r4H : ℝ) / certScale := by
    rw [show rR ^ 4 = rR ^ 2 * rR ^ 2 by ring]; exact le_natMulHi (by positivity) hr2H hr2H
  have hr5H : rR ^ 5 ≤ (r5H : ℝ) / certScale := by
    rw [show rR ^ 5 = rR ^ 4 * rR by ring]
    exact le_natMulHi (by positivity) hr4H (y := rR) le_rfl
  have hr6L : (r6L : ℝ) / certScale ≤ rR ^ 6 := by
    rw [show rR ^ 6 = rR ^ 4 * rR ^ 2 by ring]; exact natMulLo_le hr4L hr2L
  have hr6H : rR ^ 6 ≤ (r6H : ℝ) / certScale := by
    rw [show rR ^ 6 = rR ^ 4 * rR ^ 2 by ring]; exact le_natMulHi (by positivity) hr4H hr2H
  have hr7H : rR ^ 7 ≤ (r7H : ℝ) / certScale := by
    rw [show rR ^ 7 = rR ^ 6 * rR by ring]
    exact le_natMulHi (by positivity) hr6H (y := rR) le_rfl
  have hr8L : (r8L : ℝ) / certScale ≤ rR ^ 8 := by
    rw [show rR ^ 8 = rR ^ 4 * rR ^ 4 by ring]; exact natMulLo_le hr4L hr4L
  have hr8H : rR ^ 8 ≤ (r8H : ℝ) / certScale := by
    rw [show rR ^ 8 = rR ^ 4 * rR ^ 4 by ring]; exact le_natMulHi (by positivity) hr4H hr4H
  have hr9H : rR ^ 9 ≤ (r9H : ℝ) / certScale := by
    rw [show rR ^ 9 = rR ^ 8 * rR by ring]
    exact le_natMulHi (by positivity) hr8H (y := rR) le_rfl
  have hdivLo : ∀ (a d : ℕ) (t : ℝ), 0 < d → (a : ℝ) / certScale ≤ t →
      (Nat.div a d : ℝ) / certScale ≤ t / d := fun a d t hd h ↦ by
    have h1 := div_le_div_of_nonneg_right (natDiv_le (a := a) hd) hS.le
    have h2 : ((a : ℝ) / d) / certScale = ((a : ℝ) / certScale) / d := by ring
    exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h (Nat.cast_nonneg d))
  have hdivHi : ∀ (a d : ℕ) (t : ℝ), 0 < d → t ≤ (a : ℝ) / certScale →
      t / d ≤ (Nat.div (Nat.add a (Nat.sub d 1)) d : ℝ) / certScale := fun a d t hd h ↦ by
    have h1 := div_le_div_of_nonneg_right (le_natDivHi (a := a) hd) hS.le
    have h2 : ((a : ℝ) / d) / certScale = ((a : ℝ) / certScale) / d := by ring
    exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg d)).trans (h2 ▸ h1)
  set pos := Nat.add 10000000000 (Nat.add (Nat.div r2L 2) (Nat.add (Nat.div r4L 24)
    (Nat.add (Nat.div r6L 720) (Nat.div r8L 40320))))
  set neg := Nat.add r (Nat.add (Nat.div (Nat.add r3H 5) 6)
    (Nat.add (Nat.div (Nat.add r5H 119) 120)
      (Nat.add (Nat.div (Nat.add r7H 5039) 5040) (Nat.div (Nat.add r9H 362879) 362880))))
  have hpos_le : (pos : ℝ) / certScale ≤
      1 + rR ^ 2 / 2 + rR ^ 4 / 24 + rR ^ 6 / 720 + rR ^ 8 / 40320 := by
    have h1 : (10000000000 : ℝ) / certScale = 1 := by
      have hsc : (certScale : ℝ) = 10000000000 := by norm_num [certScale]
      rw [hsc, div_self (by norm_num)]
    have h2 := hdivLo r2L 2 (rR ^ 2) (by norm_num) hr2L
    have h4 := hdivLo r4L 24 (rR ^ 4) (by norm_num) hr4L
    have h6 := hdivLo r6L 720 (rR ^ 6) (by norm_num) hr6L
    have h8 := hdivLo r8L 40320 (rR ^ 8) (by norm_num) hr8L
    change ((10000000000 + (Nat.div r2L 2 + (Nat.div r4L 24 +
      (Nat.div r6L 720 + Nat.div r8L 40320))) : ℕ) : ℝ) / certScale ≤ _
    push_cast
    simp only [Nat.cast_ofNat, add_div] at h2 h4 h6 h8 ⊢
    linarith [h1, h2, h4, h6, h8]
  have hneg_ge : rR + rR ^ 3 / 6 + rR ^ 5 / 120 + rR ^ 7 / 5040 + rR ^ 9 / 362880 ≤
      (neg : ℝ) / certScale := by
    have h0 : (r : ℝ) / certScale = rR := rfl
    have h3 : rR ^ 3 / 6 ≤ (Nat.div (Nat.add r3H 5) 6 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r3H 6 (rR ^ 3) (by norm_num) hr3H
    have h5 : rR ^ 5 / 120 ≤ (Nat.div (Nat.add r5H 119) 120 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r5H 120 (rR ^ 5) (by norm_num) hr5H
    have h7 : rR ^ 7 / 5040 ≤ (Nat.div (Nat.add r7H 5039) 5040 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r7H 5040 (rR ^ 7) (by norm_num) hr7H
    have h9 : rR ^ 9 / 362880 ≤ (Nat.div (Nat.add r9H 362879) 362880 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r9H 362880 (rR ^ 9) (by norm_num) hr9H
    change _ ≤ ((r + (Nat.div (Nat.add r3H 5) 6 + (Nat.div (Nat.add r5H 119) 120 +
      (Nat.div (Nat.add r7H 5039) 5040 + Nat.div (Nat.add r9H 362879) 362880))) : ℕ) : ℝ) /
      certScale
    push_cast
    simp only [add_div]
    linarith [h0, h3, h5, h7, h9]
  have hpoly : Real.expNegTaylorPoly (2 * 5) rR ≤ Real.exp (-rR) :=
    Real.expNegTaylorPoly_even_le_exp_neg 5 hrR
  rw [show 2 * 5 = 10 by norm_num, expNegTaylorPoly_10_eq] at hpoly
  change ((pos - neg : ℕ) : ℝ) / certScale ≤ Real.exp (-rR)
  rcases le_or_gt neg pos with hle | hgt
  · have hcast : ((pos - neg : ℕ) : ℝ) = (pos : ℝ) - neg := Nat.cast_sub hle
    rw [hcast, sub_div]
    linarith
  · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

private lemma le_expTaylor11HiNat (r : ℕ) :
    Real.exp (-((r : ℝ) / certScale)) ≤ (expTaylor11HiNat r : ℝ) / certScale := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  set rR : ℝ := (r : ℝ) / certScale
  have hrR : 0 ≤ rR := div_nonneg (Nat.cast_nonneg _) hS.le
  set r2L := Nat.div (Nat.mul r r) 10000000000
  set r2H := Nat.div (Nat.add (Nat.mul r r) 9999999999) 10000000000
  set r3L := Nat.div (Nat.mul r2L r) 10000000000
  set r4L := Nat.div (Nat.mul r2L r2L) 10000000000
  set r4H := Nat.div (Nat.add (Nat.mul r2H r2H) 9999999999) 10000000000
  set r5L := Nat.div (Nat.mul r4L r) 10000000000
  set r6L := Nat.div (Nat.mul r4L r2L) 10000000000
  set r6H := Nat.div (Nat.add (Nat.mul r4H r2H) 9999999999) 10000000000
  set r7L := Nat.div (Nat.mul r6L r) 10000000000
  set r8L := Nat.div (Nat.mul r4L r4L) 10000000000
  set r8H := Nat.div (Nat.add (Nat.mul r4H r4H) 9999999999) 10000000000
  set r9L := Nat.div (Nat.mul r8L r) 10000000000
  set r10H := Nat.div (Nat.add (Nat.mul r8H r2H) 9999999999) 10000000000
  have hr2L : (r2L : ℝ) / certScale ≤ rR ^ 2 := by
    rw [sq]; exact natMulLo_le (x := rR) (y := rR) le_rfl le_rfl
  have hr2H : rR ^ 2 ≤ (r2H : ℝ) / certScale := by
    rw [sq]; exact le_natMulHi hrR (x := rR) (y := rR) le_rfl le_rfl
  have hr3L : (r3L : ℝ) / certScale ≤ rR ^ 3 := by
    rw [show rR ^ 3 = rR ^ 2 * rR by ring]
    exact natMulLo_le hr2L (y := rR) le_rfl
  have hr4L : (r4L : ℝ) / certScale ≤ rR ^ 4 := by
    rw [show rR ^ 4 = rR ^ 2 * rR ^ 2 by ring]; exact natMulLo_le hr2L hr2L
  have hr4H : rR ^ 4 ≤ (r4H : ℝ) / certScale := by
    rw [show rR ^ 4 = rR ^ 2 * rR ^ 2 by ring]; exact le_natMulHi (by positivity) hr2H hr2H
  have hr5L : (r5L : ℝ) / certScale ≤ rR ^ 5 := by
    rw [show rR ^ 5 = rR ^ 4 * rR by ring]
    exact natMulLo_le hr4L (y := rR) le_rfl
  have hr6L : (r6L : ℝ) / certScale ≤ rR ^ 6 := by
    rw [show rR ^ 6 = rR ^ 4 * rR ^ 2 by ring]; exact natMulLo_le hr4L hr2L
  have hr6H : rR ^ 6 ≤ (r6H : ℝ) / certScale := by
    rw [show rR ^ 6 = rR ^ 4 * rR ^ 2 by ring]; exact le_natMulHi (by positivity) hr4H hr2H
  have hr7L : (r7L : ℝ) / certScale ≤ rR ^ 7 := by
    rw [show rR ^ 7 = rR ^ 6 * rR by ring]
    exact natMulLo_le hr6L (y := rR) le_rfl
  have hr8L : (r8L : ℝ) / certScale ≤ rR ^ 8 := by
    rw [show rR ^ 8 = rR ^ 4 * rR ^ 4 by ring]; exact natMulLo_le hr4L hr4L
  have hr8H : rR ^ 8 ≤ (r8H : ℝ) / certScale := by
    rw [show rR ^ 8 = rR ^ 4 * rR ^ 4 by ring]; exact le_natMulHi (by positivity) hr4H hr4H
  have hr9L : (r9L : ℝ) / certScale ≤ rR ^ 9 := by
    rw [show rR ^ 9 = rR ^ 8 * rR by ring]
    exact natMulLo_le hr8L (y := rR) le_rfl
  have hr10H : rR ^ 10 ≤ (r10H : ℝ) / certScale := by
    rw [show rR ^ 10 = rR ^ 8 * rR ^ 2 by ring]
    exact le_natMulHi (by positivity) hr8H hr2H
  have hdivLo : ∀ (a d : ℕ) (t : ℝ), 0 < d → (a : ℝ) / certScale ≤ t →
      (Nat.div a d : ℝ) / certScale ≤ t / d := fun a d t hd h ↦ by
    have h1 := div_le_div_of_nonneg_right (natDiv_le (a := a) hd) hS.le
    have h2 : ((a : ℝ) / d) / certScale = ((a : ℝ) / certScale) / d := by ring
    exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h (Nat.cast_nonneg d))
  have hdivHi : ∀ (a d : ℕ) (t : ℝ), 0 < d → t ≤ (a : ℝ) / certScale →
      t / d ≤ (Nat.div (Nat.add a (Nat.sub d 1)) d : ℝ) / certScale := fun a d t hd h ↦ by
    have h1 := div_le_div_of_nonneg_right (le_natDivHi (a := a) hd) hS.le
    have h2 : ((a : ℝ) / d) / certScale = ((a : ℝ) / certScale) / d := by ring
    exact (div_le_div_of_nonneg_right h (Nat.cast_nonneg d)).trans (h2 ▸ h1)
  set pos := Nat.add 10000000000 (Nat.add (Nat.div (Nat.add r2H 1) 2)
    (Nat.add (Nat.div (Nat.add r4H 23) 24) (Nat.add (Nat.div (Nat.add r6H 719) 720)
      (Nat.add (Nat.div (Nat.add r8H 40319) 40320)
        (Nat.div (Nat.add r10H 3628799) 3628800)))))
  set neg := Nat.add r (Nat.add (Nat.div r3L 6) (Nat.add (Nat.div r5L 120)
    (Nat.add (Nat.div r7L 5040) (Nat.div r9L 362880))))
  have hpos_ge : 1 + rR ^ 2 / 2 + rR ^ 4 / 24 + rR ^ 6 / 720 + rR ^ 8 / 40320 +
      rR ^ 10 / 3628800 ≤ (pos : ℝ) / certScale := by
    have h1 : (10000000000 : ℝ) / certScale = 1 := by
      have hsc : (certScale : ℝ) = 10000000000 := by norm_num [certScale]
      rw [hsc, div_self (by norm_num)]
    have h2 : rR ^ 2 / 2 ≤ (Nat.div (Nat.add r2H 1) 2 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r2H 2 (rR ^ 2) (by norm_num) hr2H
    have h4 : rR ^ 4 / 24 ≤ (Nat.div (Nat.add r4H 23) 24 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r4H 24 (rR ^ 4) (by norm_num) hr4H
    have h6 : rR ^ 6 / 720 ≤ (Nat.div (Nat.add r6H 719) 720 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r6H 720 (rR ^ 6) (by norm_num) hr6H
    have h8 : rR ^ 8 / 40320 ≤ (Nat.div (Nat.add r8H 40319) 40320 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r8H 40320 (rR ^ 8) (by norm_num) hr8H
    have h10 : rR ^ 10 / 3628800 ≤ (Nat.div (Nat.add r10H 3628799) 3628800 : ℝ) / certScale := by
      simpa [Nat.cast_ofNat] using hdivHi r10H 3628800 (rR ^ 10) (by norm_num) hr10H
    change _ ≤ ((10000000000 + (Nat.div (Nat.add r2H 1) 2 +
      (Nat.div (Nat.add r4H 23) 24 + (Nat.div (Nat.add r6H 719) 720 +
        (Nat.div (Nat.add r8H 40319) 40320 +
          Nat.div (Nat.add r10H 3628799) 3628800)))) : ℕ) : ℝ) / certScale
    push_cast
    simp only [add_div]
    linarith [h1, h2, h4, h6, h8, h10]
  have hneg_le : (neg : ℝ) / certScale ≤
      rR + rR ^ 3 / 6 + rR ^ 5 / 120 + rR ^ 7 / 5040 + rR ^ 9 / 362880 := by
    have h0 : (r : ℝ) / certScale = rR := rfl
    have h3 := hdivLo r3L 6 (rR ^ 3) (by norm_num) hr3L
    have h5 := hdivLo r5L 120 (rR ^ 5) (by norm_num) hr5L
    have h7 := hdivLo r7L 5040 (rR ^ 7) (by norm_num) hr7L
    have h9 := hdivLo r9L 362880 (rR ^ 9) (by norm_num) hr9L
    change ((r + (Nat.div r3L 6 + (Nat.div r5L 120 +
      (Nat.div r7L 5040 + Nat.div r9L 362880))) : ℕ) : ℝ) / certScale ≤ _
    push_cast
    simp only [Nat.cast_ofNat, add_div] at h3 h5 h7 h9 ⊢
    linarith [h0, h3, h5, h7, h9]
  have hpoly : Real.exp (-rR) ≤ Real.expNegTaylorPoly (2 * 5 + 1) rR :=
    Real.exp_neg_le_expNegTaylorPoly_odd 5 hrR
  rw [show 2 * 5 + 1 = 11 by norm_num, expNegTaylorPoly_11_eq] at hpoly
  change Real.exp (-rR) ≤
      ((if Nat.ble neg pos then pos - neg else 10000000000 : ℕ) : ℝ) / certScale
  split_ifs with hble
  · have hle : neg ≤ pos := Nat.ble_eq.mp hble
    have hcast : ((pos - neg : ℕ) : ℝ) = (pos : ℝ) - neg := Nat.cast_sub hle
    rw [hcast, sub_div]
    linarith
  · have h1 : ((10000000000 : ℕ) : ℝ) / certScale = 1 := by
      have hsc : (certScale : ℝ) = 10000000000 := by norm_num [certScale]
      rw [hsc, Nat.cast_ofNat, div_self (by norm_num)]
    rw [h1]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hrR)

private lemma sqPow64NatLo_le {z : ℕ} {x : ℝ} (hx : (z : ℝ) / certScale ≤ x) :
    (sqPow64NatLo z : ℝ) / certScale ≤ x ^ 64 := by
  have h1 := natMulLo_le hx hx
  have h2 := natMulLo_le h1 h1
  have h3 := natMulLo_le h2 h2
  have h4 := natMulLo_le h3 h3
  have h5 := natMulLo_le h4 h4
  have h6 := natMulLo_le h5 h5
  have hpow : ((((((x * x) * (x * x)) * ((x * x) * (x * x))) *
      (((x * x) * (x * x)) * ((x * x) * (x * x)))) *
      ((((x * x) * (x * x)) * ((x * x) * (x * x))) *
        (((x * x) * (x * x)) * ((x * x) * (x * x))))) *
      (((((x * x) * (x * x)) * ((x * x) * (x * x))) *
        (((x * x) * (x * x)) * ((x * x) * (x * x)))) *
      ((((x * x) * (x * x)) * ((x * x) * (x * x))) *
        (((x * x) * (x * x)) * ((x * x) * (x * x)))))) = x ^ 64 := by ring
  rw [sqPow64NatLo, ← hpow]
  exact h6

private lemma le_sqPow64NatHi {z : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (z : ℝ) / certScale) :
    x ^ 64 ≤ (sqPow64NatHi z : ℝ) / certScale := by
  have h1 := le_natMulHi hx0 hx hx
  have h2 := le_natMulHi (by positivity) h1 h1
  have h3 := le_natMulHi (by positivity) h2 h2
  have h4 := le_natMulHi (by positivity) h3 h3
  have h5 := le_natMulHi (by positivity) h4 h4
  have h6 := le_natMulHi (by positivity) h5 h5
  have hpow : ((((((x * x) * (x * x)) * ((x * x) * (x * x))) *
      (((x * x) * (x * x)) * ((x * x) * (x * x)))) *
      ((((x * x) * (x * x)) * ((x * x) * (x * x))) *
        (((x * x) * (x * x)) * ((x * x) * (x * x))))) *
      (((((x * x) * (x * x)) * ((x * x) * (x * x))) *
        (((x * x) * (x * x)) * ((x * x) * (x * x)))) *
      ((((x * x) * (x * x)) * ((x * x) * (x * x))) *
        (((x * x) * (x * x)) * ((x * x) * (x * x)))))) = x ^ 64 := by ring
  rw [sqPow64NatHi, ← hpow]
  exact h6

/-- Outward-rounded enclosure of `Real.exp (-x)` for `0 ≤ x ∈ I`. -/
def expNegIv (I : ScaledInterval) : ScaledInterval :=
  if I.hi < 0 then ⟨10000000000, 10000000000⟩
  else
    let lo0 : ℕ := I.lo.toNat
    let hi0 : ℕ := I.hi.toNat
    let rHi : ℕ := Nat.div (Nat.add hi0 63) 64
    let rLo : ℕ := Nat.div lo0 64
    ⟨Int.ofNat (sqPow64NatLo (expTaylor10LoNat rHi)),
     Int.ofNat (sqPow64NatHi (expTaylor11HiNat rLo))⟩

/-- Soundness of `expNegIv` for nonnegative reals `x ∈ I`. -/
theorem mem_expNegIv {I : ScaledInterval} {x : ℝ} (hx : I.mem certScale x) (hx0 : 0 ≤ x) :
    (expNegIv I).mem certScale (Real.exp (-x)) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  have hlo0 : (I.lo.toNat : ℝ) / certScale ≤ x := by
    rcases le_or_gt 0 I.lo with h | h
    · have hcast : ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
      rw [hcast]; exact hx.1
    · rw [Int.toNat_of_nonpos h.le, Nat.cast_zero, zero_div]; exact hx0
  have hhi0_nonneg : 0 ≤ I.hi := by
    have : (0 : ℝ) ≤ (I.hi : ℝ) / certScale := hx0.trans hx.2
    exact_mod_cast (div_nonneg_iff.mp this).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le.mpr hS))
  have hhi0 : x ≤ (I.hi.toNat : ℝ) / certScale := by
    have hcast : ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hhi0_nonneg
    rw [hcast]; exact hx.2
  have hx64 : Real.exp (-x) = (Real.exp (-(x / 64))) ^ 64 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hnot_neg : ¬ I.hi < 0 := not_lt.mpr hhi0_nonneg
  have hexp_eq : expNegIv I =
      ⟨Int.ofNat (sqPow64NatLo (expTaylor10LoNat (Nat.div (Nat.add I.hi.toNat 63) 64))),
       Int.ofNat (sqPow64NatHi (expTaylor11HiNat (Nat.div I.lo.toNat 64)))⟩ := by
    rw [expNegIv]
    split_ifs
    rfl
  rw [hexp_eq, ScaledInterval.mem_mk]
  constructor
  · set rHi : ℕ := Nat.div (Nat.add I.hi.toNat 63) 64
    have hxr : x / 64 ≤ (rHi : ℝ) / certScale := by
      have hdiv := le_natDivHi (a := I.hi.toNat) (d := 64) (by norm_num)
      calc
        x / 64 ≤ ((I.hi.toNat : ℝ) / certScale) / 64 :=
          div_le_div_of_nonneg_right hhi0 (by norm_num)
        _ = ((I.hi.toNat : ℝ) / 64) / certScale := by ring
        _ ≤ (rHi : ℝ) / certScale := div_le_div_of_nonneg_right hdiv hS.le
    have hexp_le : Real.exp (-((rHi : ℝ) / certScale)) ≤ Real.exp (-(x / 64)) :=
      Real.exp_le_exp.mpr (neg_le_neg hxr)
    have ht10 := (expTaylor10LoNat_le rHi).trans hexp_le
    calc
      ((Int.ofNat (sqPow64NatLo (expTaylor10LoNat rHi)) : ℤ) : ℝ) / certScale
          = (sqPow64NatLo (expTaylor10LoNat rHi) : ℝ) / certScale := rfl
      _ ≤ (Real.exp (-(x / 64))) ^ 64 := sqPow64NatLo_le ht10
      _ = Real.exp (-x) := hx64.symm
  · set rLo : ℕ := Nat.div I.lo.toNat 64
    have hrx : (rLo : ℝ) / certScale ≤ x / 64 := by
      have hdiv := natDiv_le (a := I.lo.toNat) (d := 64) (by norm_num)
      calc
        (rLo : ℝ) / certScale ≤ ((I.lo.toNat : ℝ) / 64) / certScale :=
          div_le_div_of_nonneg_right hdiv hS.le
        _ = ((I.lo.toNat : ℝ) / certScale) / 64 := by ring
        _ ≤ x / 64 := div_le_div_of_nonneg_right hlo0 (by norm_num)
    have hexp_le : Real.exp (-(x / 64)) ≤ Real.exp (-((rLo : ℝ) / certScale)) :=
      Real.exp_le_exp.mpr (neg_le_neg hrx)
    have ht11 := hexp_le.trans (le_expTaylor11HiNat rLo)
    calc
      Real.exp (-x) = (Real.exp (-(x / 64))) ^ 64 := hx64
      _ ≤ (sqPow64NatHi (expTaylor11HiNat rLo) : ℝ) / certScale :=
          le_sqPow64NatHi (Real.exp_pos _).le ht11
      _ = ((Int.ofNat (sqPow64NatHi (expTaylor11HiNat rLo)) : ℤ) : ℝ) / certScale := rfl

/-! ### Taylor Gaussian Quadrature `quadStep5` and `stdCdfTaylorIv` -/

private def hermiteH : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => -t
  | 2, t => t ^ 2 - 1
  | 3, t => 3 * t - t ^ 3
  | 4, t => t ^ 4 - 6 * t ^ 2 + 3
  | _, t => -t ^ 5 + 10 * t ^ 3 - 15 * t

private noncomputable def hermiteF (k : ℕ) (t : ℝ) : ℝ :=
  hermiteH k t * Real.exp (-t ^ 2 / 2)

private lemma hasDerivAt_gaussWeight (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
  have hq : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-t) t := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    simpa [mul_comm, div_eq_mul_inv] using (hsq.neg.div_const 2).congr_deriv (by ring)
  simpa [mul_comm] using hq.exp

private lemma hasDerivAt_hermiteF (k : ℕ) (hk : k < 5) (t : ℝ) :
    HasDerivAt (hermiteF k) (hermiteF (k + 1) t) t := by
  have hg := hasDerivAt_gaussWeight t
  have hx := hasDerivAt_id t
  match k with
  | 0 =>
    refine (hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · simp [hermiteF, hermiteH]
    · simp [hermiteF, hermiteH]
  | 1 =>
    have h1 : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := hx.neg
    refine ((h1.mul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv
      ?_
    · simp [hermiteF, hermiteH]
    · simp [hermiteF, hermiteH]; ring
  | 2 =>
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).sub_const 1
    refine ((h2.mul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv
      ?_
    · simp [hermiteF, hermiteH]
    · simp [hermiteF, hermiteH]; ring
  | 3 =>
    have h3 : HasDerivAt (fun u : ℝ ↦ 3 * u - u ^ 3) (3 - 3 * t ^ 2) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
      exact ((hx.const_mul 3).sub hp).congr_deriv (by ring)
    refine ((h3.mul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv
      ?_
    · simp [hermiteF, hermiteH]
    · simp [hermiteF, hermiteH]; ring
  | 4 =>
    have h4 : HasDerivAt (fun u : ℝ ↦ u ^ 4 - 6 * u ^ 2 + 3) (4 * t ^ 3 - 12 * t) t := by
      have hp4 : HasDerivAt (fun u : ℝ ↦ u ^ 4) (4 * t ^ 3) t := by simpa using hasDerivAt_pow 4 t
      have hp2 : HasDerivAt (fun u : ℝ ↦ 6 * u ^ 2) (12 * t) t := by
        simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul 6).congr_deriv (by ring)
      exact ((hp4.sub hp2).add_const 3)
    refine ((h4.mul hg).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv
      ?_
    · simp [hermiteF, hermiteH]
    · simp [hermiteF, hermiteH]; ring
  | k + 5 => exact False.elim (by omega)

private lemma gaussWeight_taylor5_eq (m u : ℝ) :
    Real.exp (-(m + u) ^ 2 / 2) -
      (hermiteF 0 m + u * hermiteF 1 m + (u ^ 2 / 2) * hermiteF 2 m +
        (u ^ 3 / 6) * hermiteF 3 m + (u ^ 4 / 24) * hermiteF 4 m) =
      ∫ v in (0 : ℝ)..u, ((u - v) ^ 4 / 24) * hermiteF 5 (m + v) := by
  let T : ℝ → ℝ := fun v ↦
    hermiteF 0 (m + v) + (u - v) * hermiteF 1 (m + v) + ((u - v) ^ 2 / 2) * hermiteF 2 (m + v) +
      ((u - v) ^ 3 / 6) * hermiteF 3 (m + v) + ((u - v) ^ 4 / 24) * hermiteF 4 (m + v)
  have hshift : ∀ k < 5, ∀ v : ℝ,
      HasDerivAt (fun w ↦ hermiteF k (m + w)) (hermiteF (k + 1) (m + v)) v := by
    intro k hk v
    have hlin : HasDerivAt (fun w : ℝ ↦ m + w) 1 v := by simpa using (hasDerivAt_id v).const_add m
    exact ((hasDerivAt_hermiteF k hk (m + v)).comp v hlin).congr_deriv (by ring)
  have huv : ∀ v : ℝ, HasDerivAt (fun w : ℝ ↦ u - w) (-1) v := by
    intro v
    simpa using (hasDerivAt_id v).const_sub u
  have hT_deriv : ∀ v : ℝ, HasDerivAt T (((u - v) ^ 4 / 24) * hermiteF 5 (m + v)) v := by
    intro v
    have d0 := hshift 0 (by omega) v
    have d1 := (huv v).mul (hshift 1 (by omega) v)
    have hpow2 : HasDerivAt (fun w : ℝ ↦ (u - w) ^ 2 / 2) (-(u - v)) v := by
      have hp := ((huv v).fun_pow 2).div_const 2
      exact hp.congr_deriv (by ring)
    have d2 := hpow2.mul (hshift 2 (by omega) v)
    have hpow3 : HasDerivAt (fun w : ℝ ↦ (u - w) ^ 3 / 6) (-((u - v) ^ 2 / 2)) v := by
      have hp := ((huv v).fun_pow 3).div_const 6
      exact hp.congr_deriv (by ring)
    have d3 := hpow3.mul (hshift 3 (by omega) v)
    have hpow4 : HasDerivAt (fun w : ℝ ↦ (u - w) ^ 4 / 24) (-((u - v) ^ 3 / 6)) v := by
      have hp := ((huv v).fun_pow 4).div_const 24
      exact hp.congr_deriv (by ring)
    have d4 := hpow4.mul (hshift 4 (by omega) v)
    exact ((((d0.add d1).add d2).add d3).add d4).congr_deriv (by ring)
  have hcont : Continuous (fun v : ℝ ↦ ((u - v) ^ 4 / 24) * hermiteF 5 (m + v)) := by
    simp only [hermiteF, hermiteH]
    fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (fun v _ ↦ hT_deriv v) (hcont.intervalIntegrable 0 u)
  rw [hint]
  simp [T, hermiteF, hermiteH]

private lemma hermite5_integral_bound {a b d M5 u : ℝ}
    (hm : a = (a + b) / 2 - d) (hb : b = (a + b) / 2 + d)
    (hu : u ∈ Set.Icc (-d) d)
    (hM5 : ∀ x ∈ Set.Icc a b, |hermiteF 5 x| ≤ M5) :
    |∫ v in (0 : ℝ)..u, ((u - v) ^ 4 / 24) * hermiteF 5 ((a + b) / 2 + v)| ≤
      M5 * |u| ^ 5 / 120 := by
  set m := (a + b) / 2
  have hcont : Continuous (fun v : ℝ ↦ ((u - v) ^ 4 / 24) * hermiteF 5 (m + v)) := by
    simp only [hermiteF, hermiteH]
    fun_prop
  have hpow4_int : (∫ v in (0 : ℝ)..u, (u - v) ^ 4 / 24) = u ^ 5 / 120 := by
    have hder : ∀ v ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun w : ℝ ↦ -(u - w) ^ 5 / 120) ((u - v) ^ 4 / 24) v := by
      intro v _
      have hp : HasDerivAt (fun w : ℝ ↦ (u - w) ^ 5) (5 * (u - v) ^ 4 * (-1)) v := by
        have hlin : HasDerivAt (fun w : ℝ ↦ u - w) (-1) v := by
          simpa using (hasDerivAt_id v).const_sub u
        exact hlin.fun_pow 5
      exact (hp.neg.div_const 120).congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous fun v : ℝ ↦ (u - v) ^ 4 / 24).intervalIntegrable 0 u)
    rw [hint]
    ring
  have hmem : ∀ v ∈ Set.uIcc (0 : ℝ) u, m + v ∈ Set.Icc a b := by
    intro v hv
    have hm1 : a = m - d := hm
    have hb1 : b = m + d := hb
    rcases Set.mem_uIcc.mp hv with ⟨h0v, hvu⟩ | ⟨huv, hv0⟩
    · exact ⟨by linarith [hu.1, hu.2, hm1, h0v], by linarith [hu.2, hb1, hvu]⟩
    · exact ⟨by linarith [hu.1, hm1, huv], by linarith [hu.1, hu.2, hb1, hv0]⟩
  have hnorm : ∀ v ∈ Set.uIcc (0 : ℝ) u,
      |((u - v) ^ 4 / 24) * hermiteF 5 (m + v)| ≤ M5 * ((u - v) ^ 4 / 24) := by
    intro v hv
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (u - v) ^ 4 / 24)]
    have h1 := hM5 (m + v) (hmem v hv)
    nlinarith [show 0 ≤ (u - v) ^ 4 / 24 by positivity]
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0]
    have hint1 := intervalIntegral.integral_mono_on hu0
      (hcont.intervalIntegrable (μ := volume) 0 u)
      ((by fun_prop : Continuous fun v : ℝ ↦ M5 * ((u - v) ^ 4 / 24)).intervalIntegrable
        (μ := volume) 0 u)
      fun v hv ↦ (le_abs_self _).trans (hnorm v (Set.uIcc_of_le hu0 ▸ hv))
    have hint2 := intervalIntegral.integral_mono_on hu0
      ((by fun_prop : Continuous fun v : ℝ ↦ -(M5 * ((u - v) ^ 4 / 24))).intervalIntegrable
        (μ := volume) 0 u)
      (hcont.intervalIntegrable (μ := volume) 0 u)
      fun v hv ↦ by
        have h := hnorm v (Set.uIcc_of_le hu0 ▸ hv)
        linarith [neg_le_abs (((u - v) ^ 4 / 24) * hermiteF 5 (m + v))]
    rw [intervalIntegral.integral_const_mul, hpow4_int] at hint1
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hpow4_int] at hint2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos hu0]
    have hsymm : (∫ v in (0 : ℝ)..u, ((u - v) ^ 4 / 24) * hermiteF 5 (m + v)) =
        -(∫ v in u..(0 : ℝ), ((u - v) ^ 4 / 24) * hermiteF 5 (m + v)) :=
      intervalIntegral.integral_symm u 0
    rw [hsymm, abs_neg]
    have hint1 := intervalIntegral.integral_mono_on hu0
      (hcont.intervalIntegrable (μ := volume) u 0)
      ((by fun_prop : Continuous fun v : ℝ ↦ M5 * ((u - v) ^ 4 / 24)).intervalIntegrable
        (μ := volume) u 0)
      fun v hv ↦ (le_abs_self _).trans (hnorm v (Set.uIcc_of_ge hu0 ▸ hv))
    have hint2 := intervalIntegral.integral_mono_on hu0
      ((by fun_prop : Continuous fun v : ℝ ↦ -(M5 * ((u - v) ^ 4 / 24))).intervalIntegrable
        (μ := volume) u 0)
      (hcont.intervalIntegrable (μ := volume) u 0)
      fun v hv ↦ by
        have h := hnorm v (Set.uIcc_of_ge hu0 ▸ hv)
        linarith [neg_le_abs (((u - v) ^ 4 / 24) * hermiteF 5 (m + v))]
    have hpow4_symm : (∫ v in u..(0 : ℝ), (u - v) ^ 4 / 24) = (-u) ^ 5 / 120 := by
      rw [intervalIntegral.integral_symm 0 u, hpow4_int]
      ring
    rw [intervalIntegral.integral_const_mul, hpow4_symm] at hint1
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hpow4_symm] at hint2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma integral_gaussWeight_quad5 {a b M5 : ℝ} (hab : a ≤ b)
    (hM5 : ∀ x ∈ Set.Icc a b, |hermiteF 5 x| ≤ M5) :
    let m := (a + b) / 2
    let d := (b - a) / 2
    |(∫ x in a..b, Real.exp (-x ^ 2 / 2)) -
        2 * Real.exp (-m ^ 2 / 2) *
          (d + (m ^ 2 - 1) / 6 * d ^ 3 + (m ^ 4 - 6 * m ^ 2 + 3) / 120 * d ^ 5)| ≤
      M5 * d ^ 6 / 360 := by
  intro m d
  have hd : 0 ≤ d := by dsimp only [d]; linarith
  have hm_eq : a = m - d := by dsimp only [m, d]; ring
  have hb_eq : b = m + d := by dsimp only [m, d]; ring
  have hshift : (∫ x in a..b, Real.exp (-x ^ 2 / 2)) =
      ∫ u in (-d)..d, Real.exp (-(m + u) ^ 2 / 2) := by
    have hc := intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) m
      (a := -d) (b := d)
    simpa [hm_eq, hb_eq, add_comm, sub_eq_add_neg] using hc.symm
  let poly : ℝ → ℝ := fun u ↦
    hermiteF 0 m + u * hermiteF 1 m + (u ^ 2 / 2) * hermiteF 2 m +
      (u ^ 3 / 6) * hermiteF 3 m + (u ^ 4 / 24) * hermiteF 4 m
  have hpoly_int : (∫ u in (-d)..d, poly u) =
      2 * Real.exp (-m ^ 2 / 2) *
        (d + (m ^ 2 - 1) / 6 * d ^ 3 + (m ^ 4 - 6 * m ^ 2 + 3) / 120 * d ^ 5) := by
    have hder : ∀ u ∈ Set.uIcc (-d) d,
        HasDerivAt (fun w : ℝ ↦
          w * hermiteF 0 m + (w ^ 2 / 2) * hermiteF 1 m + (w ^ 3 / 6) * hermiteF 2 m +
            (w ^ 4 / 24) * hermiteF 3 m + (w ^ 5 / 120) * hermiteF 4 m)
          (poly u) u := by
      intro u _
      have d0 : HasDerivAt (fun w : ℝ ↦ w * hermiteF 0 m) (1 * hermiteF 0 m) u :=
        (hasDerivAt_id u).mul_const _
      have d1 : HasDerivAt (fun w : ℝ ↦ (w ^ 2 / 2) * hermiteF 1 m) (u * hermiteF 1 m) u := by
        simpa using (((hasDerivAt_pow 2 u).div_const 2).mul_const _).congr_deriv (by ring)
      have d2 : HasDerivAt (fun w : ℝ ↦ (w ^ 3 / 6) * hermiteF 2 m) ((u ^ 2 / 2) * hermiteF 2 m)
          u := by
        simpa using (((hasDerivAt_pow 3 u).div_const 6).mul_const _).congr_deriv (by ring)
      have d3 : HasDerivAt (fun w : ℝ ↦ (w ^ 4 / 24) * hermiteF 3 m) ((u ^ 3 / 6) * hermiteF 3 m)
          u := by
        simpa using (((hasDerivAt_pow 4 u).div_const 24).mul_const _).congr_deriv (by ring)
      have d4 : HasDerivAt (fun w : ℝ ↦ (w ^ 5 / 120) * hermiteF 4 m)
          ((u ^ 4 / 24) * hermiteF 4 m) u := by
        simpa using (((hasDerivAt_pow 5 u).div_const 120).mul_const _).congr_deriv (by ring)
      exact ((((d0.add d1).add d2).add d3).add d4).congr_deriv (by dsimp only [poly]; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      ((by fun_prop : Continuous poly).intervalIntegrable (-d) d)
    rw [hint]
    simp only [hermiteF, hermiteH]
    ring
  rw [hshift, ← hpoly_int, ← intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(m + u) ^ 2 / 2)).intervalIntegrable
      (-d) d)
    ((by fun_prop : Continuous poly).intervalIntegrable (-d) d)]
  have hrem_bnd : ∀ u ∈ Set.Icc (-d) d,
      |Real.exp (-(m + u) ^ 2 / 2) - poly u| ≤ M5 * |u| ^ 5 / 120 := by
    intro u hu
    rw [show Real.exp (-(m + u) ^ 2 / 2) - poly u =
        ∫ v in (0 : ℝ)..u, ((u - v) ^ 4 / 24) * hermiteF 5 (m + v) from gaussWeight_taylor5_eq m u]
    exact hermite5_integral_bound hm_eq hb_eq hu hM5
  have hdd : -d ≤ d := by linarith
  have hcont_rem : Continuous (fun u : ℝ ↦ Real.exp (-(m + u) ^ 2 / 2) - poly u) := by
    dsimp only [poly]; fun_prop
  have hcont_abs : Continuous (fun u : ℝ ↦ M5 * |u| ^ 5 / 120) := by fun_prop
  have hup := intervalIntegral.integral_mono_on hdd
    (hcont_rem.intervalIntegrable (μ := volume) (-d) d)
    (hcont_abs.intervalIntegrable (μ := volume) (-d) d)
    fun u hu ↦ (le_abs_self _).trans (hrem_bnd u hu)
  have hlo := intervalIntegral.integral_mono_on hdd
    ((hcont_abs.neg).intervalIntegrable (μ := volume) (-d) d)
    (hcont_rem.intervalIntegrable (μ := volume) (-d) d)
    fun u hu ↦ by
      have h := hrem_bnd u hu
      have hneg : -(M5 * |u| ^ 5 / 120) ≤ Real.exp (-(m + u) ^ 2 / 2) - poly u := by
        linarith [neg_le_abs (Real.exp (-(m + u) ^ 2 / 2) - poly u)]
      exact hneg
  have habs_int : (∫ u in (-d)..d, M5 * |u| ^ 5 / 120) = M5 * d ^ 6 / 360 := by
    have hpos : (∫ u in (0 : ℝ)..d, M5 * |u| ^ 5 / 120) = M5 * d ^ 6 / 720 := by
      have hc : (∫ u in (0 : ℝ)..d, M5 * |u| ^ 5 / 120) =
          ∫ u in (0 : ℝ)..d, M5 * u ^ 5 / 120 :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hd] at hu
          rw [abs_of_nonneg hu.1]
      rw [hc]
      have hder : ∀ u ∈ Set.uIcc (0 : ℝ) d,
          HasDerivAt (fun w : ℝ ↦ M5 * w ^ 6 / 720) (M5 * u ^ 5 / 120) u := fun u _ ↦
        (((hasDerivAt_pow 6 u).const_mul M5).div_const 720).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        ((by fun_prop : Continuous fun u : ℝ ↦ M5 * u ^ 5 / 120).intervalIntegrable 0 d)]
      ring
    have hneg : (∫ u in (-d)..(0 : ℝ), M5 * |u| ^ 5 / 120) = M5 * d ^ 6 / 720 := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := d)
        (fun u : ℝ ↦ M5 * |u| ^ 5 / 120)
      have hc' : (∫ x in (-d)..(0 : ℝ), M5 * |x| ^ 5 / 120) =
          ∫ x in (0 : ℝ)..d, M5 * |x| ^ 5 / 120 := by
        simpa [abs_neg, neg_zero] using hc.symm
      exact hc'.trans hpos
    have hsplit : (∫ u in (-d)..(0 : ℝ), M5 * |u| ^ 5 / 120) +
        (∫ u in (0 : ℝ)..d, M5 * |u| ^ 5 / 120) =
        ∫ u in (-d)..d, M5 * |u| ^ 5 / 120 :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont_abs.intervalIntegrable (-d) 0) (hcont_abs.intervalIntegrable 0 d)
    rw [← hsplit, hneg, hpos]
    ring
  rw [habs_int] at hup
  have hlo' : -(M5 * d ^ 6 / 360) ≤
      ∫ u in (-d)..d, Real.exp (-(m + u) ^ 2 / 2) - poly u := by
    have hneg_int : (∫ u in (-d)..d, (-fun u : ℝ ↦ M5 * |u| ^ 5 / 120) u) =
        -(∫ u in (-d)..d, M5 * |u| ^ 5 / 120) :=
      intervalIntegral.integral_neg
    rw [hneg_int, habs_int] at hlo
    exact hlo
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Hermite degree-5 quadrature step enclosing `standardNormalCdf (b / S)` from
`phiA` enclosing `standardNormalCdf (a / S)`. -/
def quadStep5 (a b : ℤ) (phiA : ScaledInterval) : ScaledInterval :=
  let m : ScaledInterval := ⟨ScaledInterval.floorDiv (a + b) 2, ScaledInterval.ceilDiv (a + b) 2⟩
  let d : ScaledInterval := ⟨ScaledInterval.floorDiv (b - a) 2, ScaledInterval.ceilDiv (b - a) 2⟩
  let d2 := d.sq certScale
  let d3 := d.mul certScale d2
  let d5 := d3.mul certScale d2
  let d6 := d3.sq certScale
  let m2 := m.sq certScale
  let halfM2 : ScaledInterval := ⟨ScaledInterval.floorDiv m2.lo 2, ScaledInterval.ceilDiv m2.hi 2⟩
  let em := expNegIv halfM2
  let phim := invSqrt2PiIv.mul certScale em
  let c3 := ivDivNat (m2.sub (ScaledInterval.ofInt certScale 1)) 6
  let m4 := m2.sq certScale
  let c5 := ivDivNat ((m4.sub (ivScaleInt 6 m2)).add (ScaledInterval.ofInt certScale 3)) 120
  let series := d.add ((c3.mul certScale d3).add (c5.mul certScale d5))
  let mainTerm := (ivScaleInt 2 phim).mul certScale series
  let xIv : ScaledInterval := ⟨a, b⟩
  let x2 := xIv.sq certScale
  let x3 := xIv.mul certScale x2
  let x5 := x3.mul certScale x2
  let p5 := ((ivScaleInt 10 x3).sub x5).sub (ivScaleInt 15 xIv)
  let halfX2 : ScaledInterval := ⟨ScaledInterval.floorDiv x2.lo 2, ScaledInterval.ceilDiv x2.hi 2⟩
  let ex := expNegIv halfX2
  let m5 := ivAbsHi p5
  let errFac := invSqrt2PiIv.mul certScale ((⟨m5, m5⟩ : ScaledInterval).mul certScale ex)
  let remAbs := ScaledInterval.ceilDiv (errFac.mul certScale d6).hi 360
  phiA.add ⟨mainTerm.lo - remAbs, mainTerm.hi + remAbs⟩

/-- Soundness of `quadStep5` when `0 ≤ a ≤ b` and `phiA` encloses `standardNormalCdf (a / S)`. -/
theorem mem_quadStep5 {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) {phiA : ScaledInterval}
    (hphiA : phiA.mem certScale (standardNormalCdf ((a : ℝ) / certScale))) :
    (quadStep5 a b phiA).mem certScale (standardNormalCdf ((b : ℝ) / certScale)) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  set aR : ℝ := (a : ℝ) / certScale
  set bR : ℝ := (b : ℝ) / certScale
  have haR : 0 ≤ aR := div_nonneg (Int.cast_nonneg ha) hS.le
  have habR : aR ≤ bR := div_le_div_of_nonneg_right (Int.cast_le.mpr hab) hS.le
  set mR : ℝ := (aR + bR) / 2
  set dR : ℝ := (bR - aR) / 2
  have hm_mem : ScaledInterval.mem certScale
      ⟨ScaledInterval.floorDiv (a + b) 2, ScaledInterval.ceilDiv (a + b) 2⟩ mR := by
    rw [ScaledInterval.mem_mk]
    have hfl := ScaledInterval.floorDiv_le_div (a := a + b) (b := 2) (by norm_num)
    have hce := ScaledInterval.div_le_ceilDiv (a := a + b) (b := 2) (by norm_num)
    constructor
    · calc
        (ScaledInterval.floorDiv (a + b) 2 : ℝ) / certScale
            ≤ (((a + b : ℤ) : ℝ) / 2) / certScale := div_le_div_of_nonneg_right hfl hS.le
        _ = mR := by dsimp only [mR, aR, bR]; push_cast; ring
    · calc
        mR = (((a + b : ℤ) : ℝ) / 2) / certScale := by
              dsimp only [mR, aR, bR]; push_cast; ring
        _ ≤ (ScaledInterval.ceilDiv (a + b) 2 : ℝ) / certScale :=
            div_le_div_of_nonneg_right hce hS.le
  have hd_mem : ScaledInterval.mem certScale
      ⟨ScaledInterval.floorDiv (b - a) 2, ScaledInterval.ceilDiv (b - a) 2⟩ dR := by
    rw [ScaledInterval.mem_mk]
    have hfl := ScaledInterval.floorDiv_le_div (a := b - a) (b := 2) (by norm_num)
    have hce := ScaledInterval.div_le_ceilDiv (a := b - a) (b := 2) (by norm_num)
    constructor
    · calc
        (ScaledInterval.floorDiv (b - a) 2 : ℝ) / certScale
            ≤ (((b - a : ℤ) : ℝ) / 2) / certScale := div_le_div_of_nonneg_right hfl hS.le
        _ = dR := by dsimp only [dR, aR, bR]; push_cast; ring
    · calc
        dR = (((b - a : ℤ) : ℝ) / 2) / certScale := by
              dsimp only [dR, aR, bR]; push_cast; ring
        _ ≤ (ScaledInterval.ceilDiv (b - a) 2 : ℝ) / certScale :=
            div_le_div_of_nonneg_right hce hS.le
  let mIv : ScaledInterval :=
    ⟨ScaledInterval.floorDiv (a + b) 2, ScaledInterval.ceilDiv (a + b) 2⟩
  let dIv : ScaledInterval :=
    ⟨ScaledInterval.floorDiv (b - a) 2, ScaledInterval.ceilDiv (b - a) 2⟩
  have hd2 := ScaledInterval.mem_sq certScale_pos hd_mem
  have hd3 := ScaledInterval.mem_mul certScale_pos hd_mem hd2
  have hd5 := ScaledInterval.mem_mul certScale_pos hd3 hd2
  have hd6 := ScaledInterval.mem_sq certScale_pos hd3
  have hm2 := ScaledInterval.mem_sq certScale_pos hm_mem
  have hm4 := ScaledInterval.mem_sq certScale_pos hm2
  have hhalfM2 : ScaledInterval.mem certScale
      ⟨ScaledInterval.floorDiv (mIv.sq certScale).lo 2,
       ScaledInterval.ceilDiv (mIv.sq certScale).hi 2⟩ (mR ^ 2 / 2) :=
    mem_ivDivNat (by norm_num) hm2
  have hem := mem_expNegIv hhalfM2 (by positivity)
  have hphim := ScaledInterval.mem_mul certScale_pos mem_invSqrt2PiIv hem
  have hc3 := mem_ivDivNat (by norm_num : 0 < 6)
    (ScaledInterval.mem_sub hm2 (by simpa using ScaledInterval.mem_ofInt certScale_pos 1))
  have hc5 := mem_ivDivNat (by norm_num : 0 < 120)
    (ScaledInterval.mem_add
      (ScaledInterval.mem_sub hm4 (by simpa using mem_ivScaleInt (k := 6) hm2))
      (by simpa using ScaledInterval.mem_ofInt certScale_pos 3))
  have hseries := ScaledInterval.mem_add hd_mem
    (ScaledInterval.mem_add
      (ScaledInterval.mem_mul certScale_pos hc3 hd3)
      (ScaledInterval.mem_mul certScale_pos hc5 hd5))
  have hmain := ScaledInterval.mem_mul certScale_pos
    (by simpa [mul_assoc] using mem_ivScaleInt (k := 2) hphim) hseries
  let xIv : ScaledInterval := ⟨a, b⟩
  let x2 := xIv.sq certScale
  let x3 := xIv.mul certScale x2
  let x5 := x3.mul certScale x2
  let p5 := ((ivScaleInt 10 x3).sub x5).sub (ivScaleInt 15 xIv)
  let halfX2 : ScaledInterval :=
    ⟨ScaledInterval.floorDiv x2.lo 2, ScaledInterval.ceilDiv x2.hi 2⟩
  let ex := expNegIv halfX2
  let m5 := ivAbsHi p5
  let errFac := invSqrt2PiIv.mul certScale ((⟨m5, m5⟩ : ScaledInterval).mul certScale ex)
  have hrem_x : ∀ x ∈ Set.Icc aR bR,
      |hermiteF 5 x| ≤ ((m5 : ℝ) / certScale) * ((ex.hi : ℝ) / certScale) := by
    intro x hx
    have hxI : xIv.mem certScale x := hx
    have hx2 := ScaledInterval.mem_sq certScale_pos hxI
    have hx3 := ScaledInterval.mem_mul certScale_pos hxI hx2
    have hx5 := ScaledInterval.mem_mul certScale_pos hx3 hx2
    have hx3' : x3.mem certScale (x ^ 3) := by
      dsimp only [x3, x2]; convert hx3 using 1; ring
    have hx5' : x5.mem certScale (x ^ 5) := by
      dsimp only [x5, x3, x2]; convert hx5 using 1; ring
    have hp5 : p5.mem certScale ((10 : ℝ) * x ^ 3 - x ^ 5 - (15 : ℝ) * x) :=
      ScaledInterval.mem_sub
        (ScaledInterval.mem_sub (by simpa using mem_ivScaleInt (k := 10) hx3') hx5')
        (by simpa using mem_ivScaleInt (k := 15) hxI)
    have hxh2 : halfX2.mem certScale (x ^ 2 / 2) := mem_ivDivNat (by norm_num) hx2
    have hex := mem_expNegIv hxh2 (by positivity)
    have hp5_abs : |hermiteH 5 x| ≤ (m5 : ℝ) / certScale := by
      have habs := abs_le_ivAbsHi hp5
      simpa [hermiteH, show -x ^ 5 + 10 * x ^ 3 - 15 * x =
        (10 : ℝ) * x ^ 3 - x ^ 5 - (15 : ℝ) * x by ring] using habs
    have hex_le : Real.exp (-x ^ 2 / 2) ≤ (ex.hi : ℝ) / certScale := by
      simpa [show -x ^ 2 / 2 = -(x ^ 2 / 2) by ring] using hex.2
    rw [hermiteF, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hp5_abs hex_le (Real.exp_pos _).le (le_trans (abs_nonneg _) hp5_abs)
  have hcdf_diff : standardNormalCdf bR - standardNormalCdf aR =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x in aR..bR, Real.exp (-x ^ 2 / 2) := by
    have hqA := ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral aR
    have hqB := ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral bR
    rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ← standardNormalCdf_def] at hqA hqB
    have hcontE : Continuous fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) := by fun_prop
    have hint := intervalIntegral.integral_interval_sub_left (μ := volume)
      (a := (0 : ℝ)) (b := bR) (c := aR)
      (hcontE.intervalIntegrable (μ := volume) 0 bR)
      (hcontE.intervalIntegrable (μ := volume) 0 aR)
    have hsub : standardNormalCdf bR - standardNormalCdf aR =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ((∫ u in (0 : ℝ)..bR, Real.exp (-u ^ 2 / 2)) -
            (∫ u in (0 : ℝ)..aR, Real.exp (-u ^ 2 / 2))) := by
      linarith
    rw [hsub, hint]
  set M5R : ℝ := ((m5 : ℝ) / certScale) * ((ex.hi : ℝ) / certScale)
  have hquad := integral_gaussWeight_quad5 habR hrem_x
  have hmain_eq : (Real.sqrt (2 * Real.pi))⁻¹ *
      (2 * Real.exp (-mR ^ 2 / 2) *
        (dR + (mR ^ 2 - 1) / 6 * dR ^ 3 + (mR ^ 4 - 6 * mR ^ 2 + 3) / 120 * dR ^ 5)) =
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(mR ^ 2 / 2))) *
        (dR + (mR ^ 2 - 1) / 6 * dR ^ 3 + (mR ^ 4 - 6 * mR ^ 2 + 3) / 120 * dR ^ 5) := by
    rw [show -mR ^ 2 / 2 = -(mR ^ 2 / 2) by ring]
    ring
  have hdiff_abs : |standardNormalCdf bR - standardNormalCdf aR -
      (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(mR ^ 2 / 2))) *
        (dR + (mR ^ 2 - 1) / 6 * dR ^ 3 + (mR ^ 4 - 6 * mR ^ 2 + 3) / 120 * dR ^ 5))| ≤
      (Real.sqrt (2 * Real.pi))⁻¹ * M5R * dR ^ 6 / 360 := by
    rw [hcdf_diff, ← hmain_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ *
          |(∫ x in aR..bR, Real.exp (-x ^ 2 / 2)) -
            2 * Real.exp (-mR ^ 2 / 2) *
              (dR + (mR ^ 2 - 1) / 6 * dR ^ 3 + (mR ^ 4 - 6 * mR ^ 2 + 3) / 120 * dR ^ 5)|
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (M5R * dR ^ 6 / 360) :=
            mul_le_mul_of_nonneg_left hquad (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * M5R * dR ^ 6 / 360 := by ring
  have herr_bnd : (Real.sqrt (2 * Real.pi))⁻¹ * M5R * dR ^ 6 / 360 ≤
      (ScaledInterval.ceilDiv ((errFac.mul certScale ((dIv.mul certScale (dIv.sq certScale)).sq
        certScale)).hi) 360 : ℝ) / certScale := by
    have hm5_mem : (⟨m5, m5⟩ : ScaledInterval).mem certScale ((m5 : ℝ) / certScale) :=
      ⟨le_rfl, le_rfl⟩
    have hex_mem : ex.mem certScale ((ex.hi : ℝ) / certScale) := by
      have haI : xIv.mem certScale aR := ⟨le_rfl, habR⟩
      have ha_sq := ScaledInterval.mem_sq certScale_pos haI
      have hdiv2 : halfX2.mem certScale (aR ^ 2 / 2) :=
        mem_ivDivNat (by norm_num : 0 < 2) ha_sq
      have h0 : ex.mem certScale (Real.exp (-(aR ^ 2 / 2))) :=
        mem_expNegIv hdiv2 (by positivity)
      exact ⟨le_trans h0.1 h0.2, le_rfl⟩
    have hefac := ScaledInterval.mem_mul certScale_pos mem_invSqrt2PiIv
      (ScaledInterval.mem_mul certScale_pos hm5_mem hex_mem)
    have hd6' : ((dIv.mul certScale (dIv.sq certScale)).sq certScale).mem certScale (dR ^ 6) := by
      have hpow : (dR * dR ^ 2) ^ 2 = dR ^ 6 := by ring
      simpa [hpow] using hd6
    have hprod := ScaledInterval.mem_mul certScale_pos hefac hd6'
    have hdiv := mem_ivDivNat (by norm_num : 0 < 360) hprod
    have hcalc : (Real.sqrt (2 * Real.pi))⁻¹ * M5R * dR ^ 6 / 360 =
        ((Real.sqrt (2 * Real.pi))⁻¹ * (((m5 : ℝ) / certScale) * ((ex.hi : ℝ) / certScale)) *
          dR ^ 6) / 360 := by
      dsimp only [M5R]
    exact hcalc ▸ hdiv.2
  have hsub_le := abs_le.mp (hdiff_abs.trans herr_bnd)
  have hdiff_eq : standardNormalCdf bR =
      standardNormalCdf aR + (standardNormalCdf bR - standardNormalCdf aR) := by ring
  rw [hdiff_eq]
  refine ScaledInterval.mem_add hphiA ?_
  let d2 := dIv.sq certScale
  let d3 := dIv.mul certScale d2
  let d5 := d3.mul certScale d2
  let c3 := ivDivNat (mIv.sq certScale |>.sub (ScaledInterval.ofInt certScale 1)) 6
  let m4 := (mIv.sq certScale).sq certScale
  let c5 := ivDivNat ((m4.sub (ivScaleInt 6 (mIv.sq certScale))).add
    (ScaledInterval.ofInt certScale 3)) 120
  let series := dIv.add ((c3.mul certScale d3).add (c5.mul certScale d5))
  let em := expNegIv ⟨ScaledInterval.floorDiv (mIv.sq certScale).lo 2,
    ScaledInterval.ceilDiv (mIv.sq certScale).hi 2⟩
  let phim := invSqrt2PiIv.mul certScale em
  let mainTerm := (ivScaleInt 2 phim).mul certScale series
  let remAbs := ScaledInterval.ceilDiv
    (errFac.mul certScale ((dIv.mul certScale (dIv.sq certScale)).sq certScale)).hi 360
  have hmain_eq2 :
      2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(mR ^ 2 / 2))) *
        (dR + (mR ^ 2 - 1) / 6 * dR ^ 3 + (mR ^ 4 - 6 * mR ^ 2 + 3) / 120 * dR ^ 5) =
      (2 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(mR ^ 2 / 2))) *
        (dR + ((mR ^ 2 - 1) / ((6 : ℕ) : ℝ) * (dR * dR ^ 2) +
          ((mR ^ 2) ^ 2 - 6 * mR ^ 2 + 3) / ((120 : ℕ) : ℝ) * (dR * dR ^ 2 * dR ^ 2))) := by
    simp only [Nat.cast_ofNat]
    ring
  have h2phim : (ivScaleInt 2 phim).mem certScale
      ((2 : ℝ) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(mR ^ 2 / 2)))) := by
    simpa [mul_assoc] using mem_ivScaleInt (k := 2) hphim
  have hmain' : mainTerm.mem certScale
      (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(mR ^ 2 / 2))) *
        (dR + (mR ^ 2 - 1) / 6 * dR ^ 3 + (mR ^ 4 - 6 * mR ^ 2 + 3) / 120 * dR ^ 5)) := by
    rw [hmain_eq2]
    exact ScaledInterval.mem_mul certScale_pos h2phim hseries
  change (ScaledInterval.mk (mainTerm.lo - remAbs) (mainTerm.hi + remAbs)).mem certScale
    (standardNormalCdf bR - standardNormalCdf aR)
  rw [ScaledInterval.mem_mk]
  constructor
  · rw [Int.cast_sub, sub_div]
    linarith [hmain'.1, hsub_le.1]
  · rw [Int.cast_add, add_div]
    linarith [hmain'.2, hsub_le.2]

/-- Single Taylor term interval for `Real.gaussianTailTaylorPoly`. -/
def tailPolyTermIv (k : ℕ) (xIv : ScaledInterval) : ScaledInterval :=
  let s : ScaledInterval := xIv.pow certScale (2 * k + 1)
  let sNeg := if k % 2 = 0 then s else s.neg
  ivDivNat sNeg (2 ^ k * k.factorial * (2 * k + 1))

private lemma mem_tailPolyTermIv (k : ℕ) {xIv : ScaledInterval} {x : ℝ}
    (hx : xIv.mem certScale x) :
    (tailPolyTermIv k xIv).mem certScale
      ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 ^ k * k.factorial * (2 * k + 1) : ℕ) : ℝ)) := by
  have hden : 0 < 2 ^ k * k.factorial * (2 * k + 1) := by positivity
  have hpow := ScaledInterval.mem_pow certScale_pos hx (2 * k + 1)
  rw [tailPolyTermIv]
  refine mem_ivDivNat hden ?_
  split_ifs with hk
  · have h1 : (-1 : ℝ) ^ k = 1 := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · simp [← two_mul, pow_mul]
      · omega
    simpa [h1] using hpow
  · have h1 : (-1 : ℝ) ^ k = -1 := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · omega
      · rw [pow_add, pow_mul]
        norm_num
    simpa [h1] using ScaledInterval.mem_neg hpow

/-- Partial sum interval evaluator for `Real.gaussianTailTaylorPoly`. -/
def tailPolyIv : ℕ → ScaledInterval → ScaledInterval
  | 0, _ => ⟨0, 0⟩
  | n + 1, xIv => (tailPolyIv n xIv).add (tailPolyTermIv n xIv)

private lemma mem_tailPolyIv : ∀ (n : ℕ) {xIv : ScaledInterval} {x : ℝ},
    xIv.mem certScale x → (tailPolyIv n xIv).mem certScale (Real.gaussianTailTaylorPoly n x)
  | 0, xIv, x, _ => by
    simp [tailPolyIv, ScaledInterval.mem_mk, zero_div]
  | n + 1, xIv, x, hx => by
    rw [tailPolyIv, Real.gaussianTailTaylorPoly_succ]
    exact ScaledInterval.mem_add (mem_tailPolyIv n hx) (mem_tailPolyTermIv n hx)

/-- Taylor enclosure of `standardNormalCdf x` on `[xIv.lo / S, xIv.hi / S]` when
`0 ≤ xIv.lo ≤ xIv.hi`. -/
def stdCdfTaylorIv (m : ℕ) (xIv : ScaledInterval) : ScaledInterval :=
  let half : ScaledInterval := ivDivNat (ScaledInterval.ofInt certScale 1) 2
  let tLo := half.add (invSqrt2PiIv.mul certScale (tailPolyIv (2 * m) ⟨xIv.lo, xIv.lo⟩))
  let tHi := half.add (invSqrt2PiIv.mul certScale (tailPolyIv (2 * m + 1) ⟨xIv.hi, xIv.hi⟩))
  ⟨tLo.lo, tHi.hi⟩

/-- Soundness of `stdCdfTaylorIv`. -/
theorem mem_stdCdfTaylorIv (m : ℕ) {xIv : ScaledInterval} {x : ℝ}
    (hx0 : 0 ≤ xIv.lo) (hle : xIv.lo ≤ xIv.hi) (hx : xIv.mem certScale x) :
    (stdCdfTaylorIv m xIv).mem certScale (standardNormalCdf x) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  set a : ℝ := (xIv.lo : ℝ) / certScale
  set b : ℝ := (xIv.hi : ℝ) / certScale
  have ha0 : 0 ≤ a := div_nonneg (Int.cast_nonneg hx0) hS.le
  have hb0 : 0 ≤ b := le_trans ha0 (div_le_div_of_nonneg_right (Int.cast_le.mpr hle) hS.le)
  have hcdf_eq : ∀ y : ℝ, standardNormalCdf y =
      1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..y, Real.exp (-u ^ 2 / 2) := by
    intro y
    have hq := ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral y
    rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ← standardNormalCdf_def] at hq
    linarith
  have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
  have hlo_cdf : standardNormalCdf a ≤ standardNormalCdf x := hmono hx.1
  have hhi_cdf : standardNormalCdf x ≤ standardNormalCdf b := hmono hx.2
  have hpoly_lo : Real.gaussianTailTaylorPoly (2 * m) a ≤
      ∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2 / 2) :=
    Real.gaussianTailTaylorPoly_even_le_integral m ha0
  have hpoly_hi : (∫ u in (0 : ℝ)..b, Real.exp (-u ^ 2 / 2)) ≤
      Real.gaussianTailTaylorPoly (2 * m + 1) b :=
    Real.integral_le_gaussianTailTaylorPoly_odd m hb0
  have h1 : (ScaledInterval.ofInt certScale 1).mem certScale (1 : ℝ) := by
    simpa using ScaledInterval.mem_ofInt certScale_pos 1
  have hhalf : (ivDivNat (ScaledInterval.ofInt certScale 1) 2).mem certScale ((1 : ℝ) / 2) := by
    simpa using mem_ivDivNat (by norm_num : 0 < 2) h1
  have htLo := ScaledInterval.mem_add hhalf (ScaledInterval.mem_mul certScale_pos mem_invSqrt2PiIv
    (mem_tailPolyIv (2 * m) (xIv := ⟨xIv.lo, xIv.lo⟩) (x := a) ⟨le_rfl, le_rfl⟩))
  have htHi := ScaledInterval.mem_add hhalf (ScaledInterval.mem_mul certScale_pos mem_invSqrt2PiIv
    (mem_tailPolyIv (2 * m + 1) (xIv := ⟨xIv.hi, xIv.hi⟩) (x := b) ⟨le_rfl, le_rfl⟩))
  have hsqrt_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [stdCdfTaylorIv, ScaledInterval.mem_mk]
  constructor
  · calc
      ((ivDivNat (ScaledInterval.ofInt certScale 1) 2).add
          (invSqrt2PiIv.mul certScale (tailPolyIv (2 * m) ⟨xIv.lo, xIv.lo⟩))).lo /
          (certScale : ℝ)
          ≤ 1 / 2 +
              (Real.sqrt (2 * Real.pi))⁻¹ * Real.gaussianTailTaylorPoly (2 * m) a := htLo.1
      _ ≤ 1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..a, Real.exp (-u ^ 2 / 2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hpoly_lo hsqrt_nn) (1 / 2)
      _ = standardNormalCdf a := (hcdf_eq a).symm
      _ ≤ standardNormalCdf x := hlo_cdf
  · calc
      standardNormalCdf x ≤ standardNormalCdf b := hhi_cdf
      _ = 1 / 2 + (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..b, Real.exp (-u ^ 2 / 2) :=
          hcdf_eq b
      _ ≤ 1 / 2 +
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.gaussianTailTaylorPoly (2 * m + 1) b :=
          add_le_add_right (mul_le_mul_of_nonneg_left hpoly_hi hsqrt_nn) (1 / 2)
      _ ≤ ((ivDivNat (ScaledInterval.ofInt certScale 1) 2).add
            (invSqrt2PiIv.mul certScale (tailPolyIv (2 * m + 1) ⟨xIv.hi, xIv.hi⟩))).hi /
            (certScale : ℝ) := htHi.2


end Papers.arxiv_1211_6403

end
