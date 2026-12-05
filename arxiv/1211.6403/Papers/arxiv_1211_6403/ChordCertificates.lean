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

public import Papers.arxiv_1211_6403.IntervalPrimitives
import Papers.arxiv_1211_6403.Invertibility
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Biquadratic Interval Evaluators and Binary Second-Derivative Chord Certificates

Constructs outward-rounded fixed-point interval evaluators (`biquadCdfIv`, `biquadCdfSDerivIv`,
`phiSDerivIv`) and a verified binary-subdivision certificate tree checker (`CertShape`,
`checkLeaf`, `checkCertShape`) bounding `|biquadCdfApprox c x - standardNormalCdf x|`, its
CDF-relative error, and (when `0 < tolErf`) its `erf`-relative error on compact positive intervals
via Rolle's second-derivative chord bound.

## Main declarations

- `Papers.arxiv_1211_6403.CoeffsIv`, `Papers.arxiv_1211_6403.CoeffsIv.Encloses`: interval
  coefficient carrier and real-enclosure predicate.
- `Papers.arxiv_1211_6403.biquadCdfIv`, `Papers.arxiv_1211_6403.mem_biquadCdfIv`,
  `Papers.arxiv_1211_6403.biquadCdfSDerivIv`, `Papers.arxiv_1211_6403.mem_biquadCdfSDerivIv`,
  `Papers.arxiv_1211_6403.phiSDerivIv`, `Papers.arxiv_1211_6403.mem_phiSDerivIv`:
  outward-rounded value and second-derivative interval enclosures.
- `Papers.arxiv_1211_6403.CertShape`, `Papers.arxiv_1211_6403.checkLeaf`,
  `Papers.arxiv_1211_6403.checkLeaf_sound`, `Papers.arxiv_1211_6403.checkCertShape`,
  `Papers.arxiv_1211_6403.checkCertShape_sound`: adaptive binary-subdivision certificate
  verifier on compact positive intervals `[a / S, b / S]`.

## Source correspondence

From `WiniArxSecondSent.tex` (`arXiv:1211.6403`):
- Compact-interval verification engine for `\label{eq:ourPhiSimple}`, and `erfSimple`
  (lines 103–192).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1211_6403

open MeasureTheory ProbabilityTheory Real
open scoped Interval

/-! ### Biquadratic Interval Evaluators and Rolle Second-Derivative Chord Bound -/

/-- Scaled interval enclosure for the five biquadratic coefficients $(a_1, a_2, b_0, b_1, b_2)$. -/
@[ext]
structure CoeffsIv where
  /-- Interval enclosing `a1`. -/
  a1 : ScaledInterval
  /-- Interval enclosing `a2`. -/
  a2 : ScaledInterval
  /-- Interval enclosing `b0`. -/
  b0 : ScaledInterval
  /-- Interval enclosing `b1`. -/
  b1 : ScaledInterval
  /-- Interval enclosing `b2`. -/
  b2 : ScaledInterval
  deriving DecidableEq, Repr

/-- Enclosure predicate linking `CoeffsIv` to concrete `BiquadCoeffs` at `certScale`. -/
def CoeffsIv.Encloses (iv : CoeffsIv) (c : BiquadCoeffs) : Prop :=
  iv.a1.mem certScale c.a1 ∧ iv.a2.mem certScale c.a2 ∧ iv.b0.mem certScale c.b0 ∧
    iv.b1.mem certScale c.b1 ∧ iv.b2.mem certScale c.b2

/-- Unfolding characterization of `CoeffsIv.Encloses`. -/
theorem CoeffsIv.encloses_iff (iv : CoeffsIv) (c : BiquadCoeffs) :
    iv.Encloses c ↔
      iv.a1.mem certScale c.a1 ∧ iv.a2.mem certScale c.a2 ∧ iv.b0.mem certScale c.b0 ∧
        iv.b1.mem certScale c.b1 ∧ iv.b2.mem certScale c.b2 :=
  Iff.rfl

/-- Interval enclosure of `biquadCdfApprox c x` on `xIv` (for `0 ≤ x ∈ xIv`). -/
def biquadCdfIv (cIv : CoeffsIv) (xIv : ScaledInterval) : Option ScaledInterval :=
  let s := xIv.sq certScale
  let s2 := s.sq certScale
  let num := (cIv.a1.mul certScale s).add (cIv.a2.mul certScale s2)
  let den := (cIv.b0.add (cIv.b1.mul certScale s)).add (cIv.b2.mul certScale s2)
  match num.div? certScale den with
  | none => none
  | some u =>
      let eu := expNegIv u
      let w := (ScaledInterval.ofInt certScale 1).sub eu
      match w.sqrt? certScale with
      | none => none
      | some sw =>
          some ((ivDivNat (ScaledInterval.ofInt certScale 1) 2).add (ivDivNat sw 2))

/-- Soundness of `biquadCdfIv` for admissible `c` enclosing `cIv` and `x ∈ xIv`. -/
theorem mem_biquadCdfIv {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {xIv K : ScaledInterval} {x : ℝ}
    (hK : biquadCdfIv cIv xIv = some K) (hx : xIv.mem certScale x) :
    K.mem certScale (biquadCdfApprox c x) := by
  have hs := ScaledInterval.mem_sq certScale_pos hx
  have hs2 := ScaledInterval.mem_sq certScale_pos hs
  have hnum : ((cIv.a1.mul certScale (xIv.sq certScale)).add
      (cIv.a2.mul certScale ((xIv.sq certScale).sq certScale))).mem certScale
      (biquadNum c (x ^ 2)) := by
    rw [biquadNum_def]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul certScale_pos hc.1 hs)
      (ScaledInterval.mem_mul certScale_pos hc.2.1 hs2)
  have hden : ((cIv.b0.add (cIv.b1.mul certScale (xIv.sq certScale))).add
      (cIv.b2.mul certScale ((xIv.sq certScale).sq certScale))).mem certScale
      (biquadDen c (x ^ 2)) := by
    rw [biquadDen_def]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add hc.2.2.1
      (ScaledInterval.mem_mul certScale_pos hc.2.2.2.1 hs))
      (ScaledInterval.mem_mul certScale_pos hc.2.2.2.2 hs2)
  dsimp only [biquadCdfIv] at hK
  cases hdiv : ScaledInterval.div? certScale
      ((cIv.a1.mul certScale (xIv.sq certScale)).add
        (cIv.a2.mul certScale ((xIv.sq certScale).sq certScale)))
      ((cIv.b0.add (cIv.b1.mul certScale (xIv.sq certScale))).add
        (cIv.b2.mul certScale ((xIv.sq certScale).sq certScale))) with
  | none => simp [hdiv] at hK
  | some u =>
      simp only [hdiv] at hK
      have hu := ScaledInterval.mem_div? certScale_pos hdiv hnum hden
      rw [← biquadExponent_def] at hu
      have heu := mem_expNegIv hu (biquadExponent_nonneg c x)
      have hw := ScaledInterval.mem_sub
        (by simpa using ScaledInterval.mem_ofInt certScale_pos 1) heu
      rw [← biquadSqrtArg_def] at hw
      cases hsqrt : ((ScaledInterval.ofInt certScale 1).sub (expNegIv u)).sqrt? certScale with
      | none => simp [hsqrt] at hK
      | some sw =>
          simp only [hsqrt, Option.some.injEq] at hK
          subst hK
          have hsw := ScaledInterval.mem_sqrt? certScale_pos hsqrt hw
          change sw.mem certScale (biquadErfApprox c x) at hsw
          rw [biquadCdfApprox_eq_erf]
          have h1 : (ScaledInterval.ofInt certScale 1).mem certScale (1 : ℝ) := by
            simpa using ScaledInterval.mem_ofInt certScale_pos 1
          have hhalf :
              (ivDivNat (ScaledInterval.ofInt certScale 1) 2).mem certScale ((1 : ℝ) / 2) := by
            simpa using mem_ivDivNat (by norm_num : 0 < 2) h1
          have hdiv2 := mem_ivDivNat (by norm_num : 0 < 2) hsw
          have hsum := ScaledInterval.mem_add hhalf hdiv2
          have hq : (1 : ℝ) / 2 + biquadErfApprox c x / ((2 : ℕ) : ℝ) =
              1 / 2 + 1 / 2 * biquadErfApprox c x := by norm_num; ring
          rwa [hq] at hsum

/-- Interval enclosure of `biquadCdfApproxSDeriv c x` on `xIv`. -/
def biquadCdfSDerivIv (cIv : CoeffsIv) (xIv : ScaledInterval) : Option ScaledInterval :=
  let s := xIv.sq certScale
  let s2 := s.sq certScale
  let num := (cIv.a1.mul certScale s).add (cIv.a2.mul certScale s2)
  let den := (cIv.b0.add (cIv.b1.mul certScale s)).add (cIv.b2.mul certScale s2)
  match num.div? certScale den with
  | none => none
  | some u =>
      let det := (cIv.a2.mul certScale cIv.b1).sub (cIv.a1.mul certScale cIv.b2)
      let usNum := ((cIv.a1.mul certScale cIv.b0).add
        ((ivScaleInt 2 (cIv.a2.mul certScale cIv.b0)).mul certScale s)).add
        (det.mul certScale s2)
      let den2 := den.sq certScale
      match usNum.div? certScale den2 with
      | none => none
      | some us =>
          let twoA2D := ivScaleInt 2 (cIv.a2.mul certScale den)
          let twoB2N := ivScaleInt 2 (cIv.b2.mul certScale num)
          let b1_2b2s := cIv.b1.add (ivScaleInt 2 (cIv.b2.mul certScale s))
          let ussNum := ((twoA2D.sub twoB2N).mul certScale den).sub
            (ivScaleInt 2 (b1_2b2s.mul certScale usNum))
          let den3 := den.mul certScale den2
          match ussNum.div? certScale den3 with
          | none => none
          | some uss =>
              let ux := ivScaleInt 2 (xIv.mul certScale us)
              let uxx := (ivScaleInt 2 us).add (ivScaleInt 4 (s.mul certScale uss))
              let eu := expNegIv u
              let w := (ScaledInterval.ofInt certScale 1).sub eu
              match w.sqrt? certScale with
              | none => none
              | some sw =>
                  let ux2 := ux.sq certScale
                  let inner := ((uxx.sub ux2).mul certScale w).sub
                    (ivDivNat (eu.mul certScale ux2) 2)
                  let top := eu.mul certScale inner
                  let bot := ivScaleInt 4 (w.mul certScale sw)
                  top.div? certScale bot

/-- Soundness of `biquadCdfSDerivIv`. -/
theorem mem_biquadCdfSDerivIv {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {xIv K : ScaledInterval} {x : ℝ}
    (hK : biquadCdfSDerivIv cIv xIv = some K) (hx : xIv.mem certScale x) :
    K.mem certScale (biquadCdfApproxSDeriv c x) := by
  have hs := ScaledInterval.mem_sq certScale_pos hx
  have hs2 := ScaledInterval.mem_sq certScale_pos hs
  have hnum : ((cIv.a1.mul certScale (xIv.sq certScale)).add
      (cIv.a2.mul certScale ((xIv.sq certScale).sq certScale))).mem certScale
      (biquadNum c (x ^ 2)) := by
    rw [biquadNum_def]
    exact ScaledInterval.mem_add (ScaledInterval.mem_mul certScale_pos hc.1 hs)
      (ScaledInterval.mem_mul certScale_pos hc.2.1 hs2)
  have hden : ((cIv.b0.add (cIv.b1.mul certScale (xIv.sq certScale))).add
      (cIv.b2.mul certScale ((xIv.sq certScale).sq certScale))).mem certScale
      (biquadDen c (x ^ 2)) := by
    rw [biquadDen_def]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add hc.2.2.1
      (ScaledInterval.mem_mul certScale_pos hc.2.2.2.1 hs))
      (ScaledInterval.mem_mul certScale_pos hc.2.2.2.2 hs2)
  dsimp only [biquadCdfSDerivIv] at hK
  set sIv := xIv.sq certScale
  set s2Iv := sIv.sq certScale
  set numIv := (cIv.a1.mul certScale sIv).add (cIv.a2.mul certScale s2Iv)
  set denIv := (cIv.b0.add (cIv.b1.mul certScale sIv)).add (cIv.b2.mul certScale s2Iv)
  cases hdivU : numIv.div? certScale denIv with
  | none => simp [hdivU] at hK
  | some u =>
      simp only [hdivU] at hK
      have hu : u.mem certScale (biquadExponent c x) := by
        rw [biquadExponent_def]
        exact ScaledInterval.mem_div? certScale_pos hdivU hnum hden
      have hdet := ScaledInterval.mem_sub (ScaledInterval.mem_mul certScale_pos hc.2.1 hc.2.2.2.1)
        (ScaledInterval.mem_mul certScale_pos hc.1 hc.2.2.2.2)
      have husNum_eq :
          c.a1 * c.b0 + 2 * (c.a2 * c.b0) * x ^ 2 + (c.a2 * c.b1 - c.a1 * c.b2) * (x ^ 2) ^ 2 =
            (c.a1 + 2 * c.a2 * x ^ 2) * biquadDen c (x ^ 2) -
              biquadNum c (x ^ 2) * (c.b1 + 2 * c.b2 * x ^ 2) := by
        rw [biquadExponentSDeriv_num_eq]
        ring
      have h2ab : (ivScaleInt 2 (cIv.a2.mul certScale cIv.b0)).mem certScale
          (2 * (c.a2 * c.b0)) := by
        simpa using mem_ivScaleInt (k := 2) (ScaledInterval.mem_mul certScale_pos hc.2.1 hc.2.2.1)
      have husNum_mem : (((cIv.a1.mul certScale cIv.b0).add
          ((ivScaleInt 2 (cIv.a2.mul certScale cIv.b0)).mul certScale sIv)).add
          (((cIv.a2.mul certScale cIv.b1).sub (cIv.a1.mul certScale cIv.b2)).mul certScale
            s2Iv)).mem certScale
          ((c.a1 + 2 * c.a2 * x ^ 2) * biquadDen c (x ^ 2) -
            biquadNum c (x ^ 2) * (c.b1 + 2 * c.b2 * x ^ 2)) := by
        rw [← husNum_eq]
        exact ScaledInterval.mem_add
          (ScaledInterval.mem_add (ScaledInterval.mem_mul certScale_pos hc.1 hc.2.2.1)
            (ScaledInterval.mem_mul certScale_pos h2ab hs))
          (ScaledInterval.mem_mul certScale_pos hdet hs2)
      have hden2 := ScaledInterval.mem_sq certScale_pos hden
      set usNumIv := ((cIv.a1.mul certScale cIv.b0).add
        ((ivScaleInt 2 (cIv.a2.mul certScale cIv.b0)).mul certScale sIv)).add
        (((cIv.a2.mul certScale cIv.b1).sub (cIv.a1.mul certScale cIv.b2)).mul certScale s2Iv)
      set den2Iv := denIv.sq certScale
      cases hdivUs : usNumIv.div? certScale den2Iv with
      | none => simp [hdivUs] at hK
      | some us =>
          simp only [hdivUs] at hK
          have hus : us.mem certScale (biquadExponentSDeriv c (x ^ 2)) := by
            rw [biquadExponentSDeriv_def]
            exact ScaledInterval.mem_div? certScale_pos hdivUs husNum_mem hden2
          have htwoA2D : (ivScaleInt 2 (cIv.a2.mul certScale denIv)).mem certScale
              (2 * c.a2 * biquadDen c (x ^ 2)) := by
            simpa [mul_assoc] using mem_ivScaleInt (k := 2)
              (ScaledInterval.mem_mul certScale_pos hc.2.1 hden)
          have htwoB2N : (ivScaleInt 2 (cIv.b2.mul certScale numIv)).mem certScale
              (2 * c.b2 * biquadNum c (x ^ 2)) := by
            simpa [mul_assoc] using mem_ivScaleInt (k := 2)
              (ScaledInterval.mem_mul certScale_pos hc.2.2.2.2 hnum)
          have h2b2s : (ivScaleInt 2 (cIv.b2.mul certScale sIv)).mem certScale
              (2 * c.b2 * x ^ 2) := by
            simpa [mul_assoc] using mem_ivScaleInt (k := 2)
              (ScaledInterval.mem_mul certScale_pos hc.2.2.2.2 hs)
          have hb1_2b2s : (cIv.b1.add (ivScaleInt 2 (cIv.b2.mul certScale sIv))).mem certScale
              (c.b1 + 2 * c.b2 * x ^ 2) :=
            ScaledInterval.mem_add hc.2.2.2.1 h2b2s
          set ussNumIv := (((ivScaleInt 2 (cIv.a2.mul certScale denIv)).sub
            (ivScaleInt 2 (cIv.b2.mul certScale numIv))).mul certScale denIv).sub
            (ivScaleInt 2 ((cIv.b1.add (ivScaleInt 2 (cIv.b2.mul certScale sIv))).mul certScale
              usNumIv))
          have hussNum_mem : ussNumIv.mem certScale
              (((2 * c.a2 * biquadDen c (x ^ 2) - 2 * c.b2 * biquadNum c (x ^ 2)) *
                  biquadDen c (x ^ 2)) -
                2 * (c.b1 + 2 * c.b2 * x ^ 2) *
                  ((c.a1 + 2 * c.a2 * x ^ 2) * biquadDen c (x ^ 2) -
                    biquadNum c (x ^ 2) * (c.b1 + 2 * c.b2 * x ^ 2))) := by
            refine ScaledInterval.mem_sub
              (ScaledInterval.mem_mul certScale_pos (ScaledInterval.mem_sub htwoA2D htwoB2N) hden)
              ?_
            simpa [mul_assoc] using mem_ivScaleInt (k := 2)
              (ScaledInterval.mem_mul certScale_pos hb1_2b2s husNum_mem)
          have hden3 : (denIv.mul certScale den2Iv).mem certScale (biquadDen c (x ^ 2) ^ 3) := by
            have hpow : biquadDen c (x ^ 2) * biquadDen c (x ^ 2) ^ 2 =
                biquadDen c (x ^ 2) ^ 3 := by ring
            rw [← hpow]
            exact ScaledInterval.mem_mul certScale_pos hden hden2
          cases hdivUss : ussNumIv.div? certScale (denIv.mul certScale den2Iv) with
          | none => simp [hdivUss] at hK
          | some uss =>
              simp only [hdivUss] at hK
              have huss : uss.mem certScale (biquadExponentSSDeriv c (x ^ 2)) := by
                rw [biquadExponentSSDeriv_def]
                exact ScaledInterval.mem_div? certScale_pos hdivUss hussNum_mem hden3
              have hux : (ivScaleInt 2 (xIv.mul certScale us)).mem certScale
                  (biquadExponentDeriv c x) := by
                rw [biquadExponentDeriv_def]
                simpa [mul_assoc] using mem_ivScaleInt (k := 2)
                  (ScaledInterval.mem_mul certScale_pos hx hus)
              have h2us : (ivScaleInt 2 us).mem certScale (2 * biquadExponentSDeriv c (x ^ 2)) := by
                simpa using mem_ivScaleInt (k := 2) hus
              have h4suss : (ivScaleInt 4 (sIv.mul certScale uss)).mem certScale
                  (4 * x ^ 2 * biquadExponentSSDeriv c (x ^ 2)) := by
                simpa [mul_assoc] using mem_ivScaleInt (k := 4)
                  (ScaledInterval.mem_mul certScale_pos hs huss)
              have huxx : ((ivScaleInt 2 us).add (ivScaleInt 4 (sIv.mul certScale uss))).mem
                  certScale (biquadExponentSDerivX c x) := by
                rw [biquadExponentSDerivX_def]
                exact ScaledInterval.mem_add h2us h4suss
              have heu := mem_expNegIv hu (biquadExponent_nonneg c x)
              have hw := ScaledInterval.mem_sub
                (by simpa using ScaledInterval.mem_ofInt certScale_pos 1) heu
              rw [← biquadSqrtArg_def] at hw
              cases hsqrt : ((ScaledInterval.ofInt certScale 1).sub (expNegIv u)).sqrt?
                  certScale with
              | none => simp [hsqrt] at hK
              | some sw =>
                  simp only [hsqrt] at hK
                  have hsw := ScaledInterval.mem_sqrt? certScale_pos hsqrt hw
                  change sw.mem certScale (biquadErfApprox c x) at hsw
                  have hux2 := ScaledInterval.mem_sq certScale_pos hux
                  have hinner := ScaledInterval.mem_sub
                    (ScaledInterval.mem_mul certScale_pos (ScaledInterval.mem_sub huxx hux2) hw)
                    (mem_ivDivNat (by norm_num : 0 < 2)
                      (ScaledInterval.mem_mul certScale_pos heu hux2))
                  have htop := ScaledInterval.mem_mul certScale_pos heu hinner
                  have hbot : (ivScaleInt 4 (((ScaledInterval.ofInt certScale 1).sub
                      (expNegIv u)).mul certScale sw)).mem certScale
                      (4 * biquadSqrtArg c x * biquadErfApprox c x) := by
                    simpa [mul_assoc] using mem_ivScaleInt (k := 4)
                      (ScaledInterval.mem_mul certScale_pos hw hsw)
                  rw [biquadCdfApproxSDeriv_def]
                  exact ScaledInterval.mem_div? certScale_pos hK htop hbot

/-- Interval enclosure of the second derivative of `standardNormalCdf` on `xIv` (for `0 ≤ x ∈ xIv`).
-/
def phiSDerivIv (xIv : ScaledInterval) : ScaledInterval :=
  let s := xIv.sq certScale
  let halfS : ScaledInterval := ⟨ScaledInterval.floorDiv s.lo 2, ScaledInterval.ceilDiv s.hi 2⟩
  let e := expNegIv halfS
  (xIv.neg.mul certScale invSqrt2PiIv).mul certScale e

/-- Soundness of `phiSDerivIv`. -/
theorem mem_phiSDerivIv {xIv : ScaledInterval} {x : ℝ} (hx : xIv.mem certScale x) :
    (phiSDerivIv xIv).mem certScale (-x * gaussianPDFReal 0 1 x) := by
  have hs := ScaledInterval.mem_sq certScale_pos hx
  have hhs : (⟨ScaledInterval.floorDiv (xIv.sq certScale).lo 2,
      ScaledInterval.ceilDiv (xIv.sq certScale).hi 2⟩ : ScaledInterval).mem certScale
      (x ^ 2 / 2) :=
    mem_ivDivNat (by norm_num : 0 < 2) hs
  have he := mem_expNegIv hhs (by positivity)
  have hnx := ScaledInterval.mem_neg hx
  have hprod := ScaledInterval.mem_mul certScale_pos
    (ScaledInterval.mem_mul certScale_pos hnx mem_invSqrt2PiIv) he
  have heq : -x * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) =
      -x * gaussianPDFReal 0 1 x := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    ring
  rw [phiSDerivIv, ← heq]
  exact hprod

private lemma chord_bound {h h' h'' : ℝ → ℝ} {a b M2 : ℝ} (hM2 : 0 ≤ M2)
    (hcont : ContinuousOn h (Set.Icc a b))
    (hcont' : ContinuousOn h' (Set.Icc a b))
    (hd1 : ∀ x ∈ Set.Ioo a b, HasDerivAt h (h' x) x)
    (hd2 : ∀ x ∈ Set.Ioo a b, HasDerivAt h' (h'' x) x)
    (hbnd : ∀ x ∈ Set.Ioo a b, |h'' x| ≤ M2) :
    ∀ x ∈ Set.Icc a b, |h x| ≤ max |h a| |h b| + M2 * (b - a) ^ 2 / 8 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hax_eq | hax
  · have h0 : 0 ≤ M2 * (b - a) ^ 2 / 8 := by positivity
    rw [← hax_eq]
    exact (le_max_left |h a| |h b|).trans (le_add_of_nonneg_right h0)
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · have h0 : 0 ≤ M2 * (x - a) ^ 2 / 8 := by positivity
    exact (le_max_right |h a| |h x|).trans (le_add_of_nonneg_right h0)
  have hba : 0 < b - a := sub_pos.mpr (hax.trans hxb)
  let slope : ℝ := (h b - h a) / (b - a)
  let L : ℝ → ℝ := fun t ↦ ((b - t) * h a + (t - a) * h b) / (b - a)
  let d : ℝ → ℝ := fun t ↦ h t - L t
  let d' : ℝ → ℝ := fun t ↦ h' t - slope
  have hL_a : L a = h a := by
    dsimp only [L]
    field_simp [hba.ne']
    ring
  have hL_b : L b = h b := by
    dsimp only [L]
    field_simp [hba.ne']
    ring
  have hL_deriv : ∀ t : ℝ, HasDerivAt L slope t := by
    intro t
    have h1 : HasDerivAt (fun w : ℝ ↦ b - w) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub b
    have h2 : HasDerivAt (fun w : ℝ ↦ w - a) 1 t := by
      simpa using (hasDerivAt_id t).sub_const a
    have hnum := ((h1.mul_const (h a)).add (h2.mul_const (h b))).div_const (b - a)
    refine hnum.congr_deriv ?_
    dsimp only [slope]
    ring
  have hd_cont : ContinuousOn d (Set.Icc a b) :=
    hcont.sub ((by fun_prop : Continuous L).continuousOn)
  have hd_a : d a = 0 := by simp [d, hL_a]
  have hd_b : d b = 0 := by simp [d, hL_b]
  let F : ℝ → ℝ := fun t ↦ d t * (x - a) * (b - x) - d x * (t - a) * (b - t)
  have hF_cont_ax : ContinuousOn F (Set.Icc a x) := by
    have hd_sub := hd_cont.mono (Set.Icc_subset_Icc_right hxb.le)
    refine ((hd_sub.mul continuousOn_const).mul continuousOn_const).sub
      (((continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn).mul
        (continuous_const.sub continuous_id).continuousOn))
  have hF_cont_xb : ContinuousOn F (Set.Icc x b) := by
    have hd_sub := hd_cont.mono (Set.Icc_subset_Icc_left hax.le)
    refine ((hd_sub.mul continuousOn_const).mul continuousOn_const).sub
      (((continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn).mul
        (continuous_const.sub continuous_id).continuousOn))
  have hF_a : F a = 0 := by simp [F, hd_a]
  have hF_x : F x = 0 := by dsimp only [F]; ring
  have hF_b : F b = 0 := by simp [F, hd_b]
  let F' : ℝ → ℝ := fun t ↦ d' t * (x - a) * (b - x) - d x * (a + b - 2 * t)
  have hF_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt F (F' t) t := by
    intro t ht
    have hd_t : HasDerivAt d (d' t) t := (hd1 t ht).sub (hL_deriv t)
    have hpoly : HasDerivAt (fun w : ℝ ↦ (w - a) * (b - w)) (a + b - 2 * t) t := by
      have h1 : HasDerivAt (fun w : ℝ ↦ w - a) 1 t := by
        simpa using (hasDerivAt_id t).sub_const a
      have h2 : HasDerivAt (fun w : ℝ ↦ b - w) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub b
      exact (h1.mul h2).congr_deriv (by ring)
    have hsub := ((hd_t.mul_const (x - a)).mul_const (b - x)).sub (hpoly.const_mul (d x))
    refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv rfl
    dsimp only [F]
    simp only [Pi.sub_apply]
    ring
  obtain ⟨c1, hc1, hFc1⟩ := exists_hasDerivAt_eq_zero hax hF_cont_ax (hF_a.trans hF_x.symm)
    fun t ht ↦ hF_deriv t ⟨ht.1, ht.2.trans hxb⟩
  obtain ⟨c2, hc2, hFc2⟩ := exists_hasDerivAt_eq_zero hxb hF_cont_xb (hF_x.trans hF_b.symm)
    fun t ht ↦ hF_deriv t ⟨hax.trans ht.1, ht.2⟩
  have hc12 : c1 < c2 := hc1.2.trans hc2.1
  have hF'_cont : ContinuousOn F' (Set.Icc c1 c2) := by
    have hsub : Set.Icc c1 c2 ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc hc1.1.le hc2.2.le
    have hd'_cont : ContinuousOn d' (Set.Icc c1 c2) :=
      (hcont'.mono hsub).sub continuousOn_const
    exact ((hd'_cont.mul continuousOn_const).mul continuousOn_const).sub
      (continuousOn_const.mul (continuous_const.sub (continuous_const.mul
        continuous_id)).continuousOn)
  have hF'_deriv : ∀ t ∈ Set.Ioo c1 c2,
      HasDerivAt F' (h'' t * (x - a) * (b - x) + 2 * d x) t := by
    intro t ht
    have ht_ab : t ∈ Set.Ioo a b := ⟨hc1.1.trans ht.1, ht.2.trans hc2.2⟩
    have hd'_t : HasDerivAt d' (h'' t) t := by
      simpa [d'] using (hd2 t ht_ab).sub_const slope
    have hlin : HasDerivAt (fun w : ℝ ↦ a + b - 2 * w) (-2) t := by
      have h2 := (hasDerivAt_id t).const_mul 2
      simpa using h2.const_sub (a + b)
    exact (((hd'_t.mul_const (x - a)).mul_const (b - x)).sub (hlin.const_mul (d x))).congr_deriv
      (by ring)
  obtain ⟨c, hc, hFc⟩ := exists_hasDerivAt_eq_zero hc12 hF'_cont (hFc1.trans hFc2.symm) hF'_deriv
  have hc_ab : c ∈ Set.Ioo a b := ⟨hc1.1.trans hc.1, hc.2.trans hc2.2⟩
  have hdx_eq : d x = -(h'' c * (x - a) * (b - x) / 2) := by linarith
  have hquad_pos : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg ((x - a) - (b - x))]
  have hdx_abs : |d x| ≤ M2 * (b - a) ^ 2 / 8 := by
    rw [hdx_eq, abs_neg, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_mul,
      abs_of_pos (sub_pos.mpr hax), abs_of_pos (sub_pos.mpr hxb)]
    have hc_bnd := hbnd c hc_ab
    nlinarith [mul_nonneg (sub_pos.mpr hax).le (sub_pos.mpr hxb).le]
  have hL_abs : |L x| ≤ max |h a| |h b| := by
    have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_pos.mpr hxb).le hba.le
    have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_pos.mpr hax).le hba.le
    have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
    have hL_eq : L x = ((b - x) / (b - a)) * h a + ((x - a) / (b - a)) * h b := by
      dsimp only [L]; ring
    rw [hL_eq]
    calc
      |((b - x) / (b - a)) * h a + ((x - a) / (b - a)) * h b|
          ≤ |((b - x) / (b - a)) * h a| + |((x - a) / (b - a)) * h b| := abs_add_le _ _
      _ = ((b - x) / (b - a)) * |h a| + ((x - a) / (b - a)) * |h b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
      _ ≤ ((b - x) / (b - a)) * max |h a| |h b| + ((x - a) / (b - a)) * max |h a| |h b| := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = max |h a| |h b| := by
          rw [← add_mul, hsum, one_mul]
  have hh_eq : h x = L x + d x := by dsimp only [d]; ring
  rw [hh_eq]
  exact (abs_add_le (L x) (d x)).trans (add_le_add hL_abs hdx_abs)

/-! ### Binary Certificate Tree Checker on `[0.136, 4.904]` -/

/-- Binary subdivision shape for adaptive interval certification on `[a / S, b / S]`. -/
inductive CertShape where
  /-- Leaf interval checked directly via second-derivative chord enclosure. -/
  | leaf : CertShape
  /-- Bisection node splitting `[a, b]` at midpoint `(a + b) / 2`. -/
  | split : CertShape → CertShape → CertShape
  deriving DecidableEq, Repr

/-- Leaf verifier on `[a / S, b / S]`: computes `phiB = quadStep5 a b phiA`, bounds
`max |f - Φ|` via `chord_bound`, and checks absolute, CDF-relative, and (if `0 < tolErf`)
`erf`-relative tolerances. Returns `some phiB` on success. -/
def checkLeaf (cIv : CoeffsIv) (tolAbs tolRel tolErf a b : ℤ)
    (phiA : ScaledInterval) : Option ScaledInterval :=
  if 0 < a ∧ a ≤ b ∧ (certScale : ℤ) < 2 * phiA.lo then
    let phiB := quadStep5 a b phiA
    match biquadCdfIv cIv ⟨a, a⟩, biquadCdfIv cIv ⟨b, b⟩, biquadCdfSDerivIv cIv ⟨a, b⟩ with
    | some fa, some fb, some fpp =>
        let phipp := phiSDerivIv ⟨a, b⟩
        let ga := ivAbsHi (fa.sub phiA)
        let gb := ivAbsHi (fb.sub phiB)
        let m2 := ivAbsHi (fpp.sub phipp)
        let h2 := (⟨b - a, b - a⟩ : ScaledInterval).sq certScale
        let chordErr := ScaledInterval.ceilDiv (h2.mul certScale ⟨m2, m2⟩).hi 8
        let err := max ga gb + chordErr
        if err < tolAbs ∧
           err * (certScale : ℤ) < tolRel * phiA.lo ∧
           (tolErf ≤ 0 ∨ 2 * err * (certScale : ℤ) < tolErf * (2 * phiA.lo - certScale)) then
          some phiB
        else none
    | _, _, _ => none
  else none

/-- Recursive verifier running a `CertShape` binary tree starting from `phiA` at `a`. -/
def checkCertShape (cIv : CoeffsIv) (tolAbs tolRel tolErf a b : ℤ)
    (s : CertShape) (phiA : ScaledInterval) : Option ScaledInterval :=
  match s with
  | .leaf => checkLeaf cIv tolAbs tolRel tolErf a b phiA
  | .split l r =>
      let m := (a + b) / 2
      match checkCertShape cIv tolAbs tolRel tolErf a m l phiA with
      | none => none
      | some phiM => checkCertShape cIv tolAbs tolRel tolErf m b r phiM

/-- Soundness of `checkLeaf`. -/
theorem checkLeaf_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {tolAbs tolRel tolErf a b : ℤ} {phiA phiB : ScaledInterval}
    (hchk : checkLeaf cIv tolAbs tolRel tolErf a b phiA = some phiB)
    (hphiA : phiA.mem certScale (standardNormalCdf ((a : ℝ) / certScale))) :
    phiB.mem certScale (standardNormalCdf ((b : ℝ) / certScale)) ∧
      ∀ x ∈ Set.Icc ((a : ℝ) / certScale) ((b : ℝ) / certScale),
        |biquadCdfApprox c x - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
        |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x <
          (tolRel : ℝ) / certScale ∧
        (0 < tolErf →
          |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
            TauCeti.Real.erf (x / Real.sqrt 2) < (tolErf : ℝ) / certScale) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  unfold checkLeaf at hchk
  dsimp only at hchk
  split_ifs at hchk with hdom
  · obtain ⟨ha_pos, hab_le, hphiA_gt⟩ := hdom
    set phiB_val := quadStep5 a b phiA
    cases hfa : biquadCdfIv cIv ⟨a, a⟩ with
    | none => simp [hfa] at hchk
    | some fa =>
      cases hfb : biquadCdfIv cIv ⟨b, b⟩ with
      | none => simp [hfa, hfb] at hchk
      | some fb =>
        cases hfpp : biquadCdfSDerivIv cIv ⟨a, b⟩ with
        | none => simp [hfa, hfb, hfpp] at hchk
        | some fpp =>
          simp only [hfa, hfb, hfpp] at hchk
          split_ifs at hchk with htol
          obtain rfl := Option.some.inj hchk
          have hphiB : phiB_val.mem certScale (standardNormalCdf ((b : ℝ) / certScale)) :=
            mem_quadStep5 (le_of_lt ha_pos) hab_le hphiA
          refine ⟨hphiB, ?_⟩
          set aR : ℝ := (a : ℝ) / certScale
          set bR : ℝ := (b : ℝ) / certScale
          have haR_pos : 0 < aR := div_pos (Int.cast_pos.mpr ha_pos) hS
          have habR : aR ≤ bR := div_le_div_of_nonneg_right (Int.cast_le.mpr hab_le) hS.le
          have hfa_mem := mem_biquadCdfIv hc hfa (x := aR) ⟨le_rfl, le_rfl⟩
          have hfb_mem := mem_biquadCdfIv hc hfb (x := bR) ⟨le_rfl, le_rfl⟩
          have hga_mem := ScaledInterval.mem_sub hfa_mem hphiA
          have hgb_mem := ScaledInterval.mem_sub hfb_mem hphiB
          set ga := ivAbsHi (fa.sub phiA)
          set gb := ivAbsHi (fb.sub phiB_val)
          set phipp := phiSDerivIv ⟨a, b⟩
          set m2 := ivAbsHi (fpp.sub phipp)
          set h2 := (⟨b - a, b - a⟩ : ScaledInterval).sq certScale
          set chordErr := ScaledInterval.ceilDiv (h2.mul certScale ⟨m2, m2⟩).hi 8
          set err := max ga gb + chordErr
          have hga_bnd : |biquadCdfApprox c aR - standardNormalCdf aR| ≤
              (ga : ℝ) / certScale := abs_le_ivAbsHi hga_mem
          have hgb_bnd : |biquadCdfApprox c bR - standardNormalCdf bR| ≤
              (gb : ℝ) / certScale := abs_le_ivAbsHi hgb_mem
          have hm2_bnd : ∀ y ∈ Set.Icc aR bR,
              |biquadCdfApproxSDeriv c y - (-y * gaussianPDFReal 0 1 y)| ≤
                (m2 : ℝ) / certScale := by
            intro y hy
            have hy_mem : (⟨a, b⟩ : ScaledInterval).mem certScale y := hy
            have hfpp_mem := mem_biquadCdfSDerivIv hc hfpp hy_mem
            have hphipp_mem := mem_phiSDerivIv hy_mem
            exact abs_le_ivAbsHi (ScaledInterval.mem_sub hfpp_mem hphipp_mem)
          have hm2_nn : 0 ≤ (m2 : ℝ) / certScale :=
            (abs_nonneg _).trans (hm2_bnd aR ⟨le_rfl, habR⟩)
          have hchord_le : ((m2 : ℝ) / certScale) * (bR - aR) ^ 2 / 8 ≤
              (chordErr : ℝ) / certScale := by
            have hh_mem : (⟨b - a, b - a⟩ : ScaledInterval).mem certScale (bR - aR) := by
              rw [ScaledInterval.mem_mk]
              have heq : ((b - a : ℤ) : ℝ) / certScale = bR - aR := by
                dsimp only [aR, bR]; push_cast; ring
              rw [heq]
              exact ⟨le_rfl, le_rfl⟩
            have hh2_mem := ScaledInterval.mem_sq certScale_pos hh_mem
            have hprod_mem := ScaledInterval.mem_mul certScale_pos hh2_mem
              (show (⟨m2, m2⟩ : ScaledInterval).mem certScale ((m2 : ℝ) / certScale) from
                ⟨le_rfl, le_rfl⟩)
            have hdiv_mem := mem_ivDivNat (by norm_num : 0 < 8) hprod_mem
            have heq_mul : (bR - aR) ^ 2 * ((m2 : ℝ) / certScale) / 8 =
                ((m2 : ℝ) / certScale) * (bR - aR) ^ 2 / 8 := by ring
            simpa [chordErr, ivDivNat_hi, heq_mul] using hdiv_mem.2
          let hFun : ℝ → ℝ := fun y ↦ biquadCdfApprox c y - standardNormalCdf y
          let hFun' : ℝ → ℝ := fun y ↦ biquadCdfApproxDeriv c y - gaussianPDFReal 0 1 y
          let hFun'' : ℝ → ℝ := fun y ↦ biquadCdfApproxSDeriv c y - (-y * gaussianPDFReal 0 1 y)
          have hcont_h : ContinuousOn hFun (Set.Icc aR bR) := by
            have hc1 : Continuous (biquadCdfApprox c) := continuous_biquadCdfApprox c
            have hc2 : Continuous standardNormalCdf := by
              have heq : standardNormalCdf = fun y ↦ 1 - gaussianQ y := by
                ext y; rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf, standardNormalCdf_def]; ring
              rw [heq]
              exact continuous_const.sub ProbabilityTheory.continuous_gaussianQ
            exact (hc1.sub hc2).continuousOn
          have hcont_h' : ContinuousOn hFun' (Set.Icc aR bR) := by
            intro y hy
            have hy_pos : 0 < y := haR_pos.trans_le hy.1
            have hd_cdf : HasDerivAt (biquadCdfApproxDeriv c) (biquadCdfApproxSDeriv c y) y :=
              hasDerivAt_biquadCdfApproxDeriv c hy_pos.ne'
            have hd_pdf : HasDerivAt (gaussianPDFReal 0 1) (-y * gaussianPDFReal 0 1 y) y := by
              simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 y
            exact (hd_cdf.sub hd_pdf).continuousAt.continuousWithinAt
          have hd1 : ∀ y ∈ Set.Ioo aR bR, HasDerivAt hFun (hFun' y) y := by
            intro y hy
            have hy_pos : 0 < y := haR_pos.trans hy.1
            have hd1a := hasDerivAt_biquadCdfApprox c hy_pos.ne'
            have hd1b := TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero y
            exact hd1a.sub hd1b
          have hd2 : ∀ y ∈ Set.Ioo aR bR, HasDerivAt hFun' (hFun'' y) y := by
            intro y hy
            have hy_pos : 0 < y := haR_pos.trans hy.1
            have hd2a := hasDerivAt_biquadCdfApproxDeriv c hy_pos.ne'
            have hd2b := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 y
            have hsub := hd2a.sub hd2b
            refine hsub.congr_deriv ?_
            dsimp only [hFun'']
            simp only [sub_zero, NNReal.coe_one, div_one]
          have hbnd_y : ∀ y ∈ Set.Ioo aR bR, |hFun'' y| ≤ (m2 : ℝ) / certScale :=
            fun y hy ↦ hm2_bnd y ⟨hy.1.le, hy.2.le⟩
          have hchord := chord_bound hm2_nn hcont_h hcont_h' hd1 hd2 hbnd_y
          intro x hx
          have hx_err : |biquadCdfApprox c x - standardNormalCdf x| ≤ (err : ℝ) / certScale := by
            have hx1 := hchord x hx
            have hmax : max |hFun aR| |hFun bR| ≤ ((max ga gb : ℤ) : ℝ) / certScale := by
              have hm1 : max |hFun aR| |hFun bR| ≤
                  max ((ga : ℝ) / certScale) ((gb : ℝ) / certScale) :=
                max_le_max hga_bnd hgb_bnd
              have hmax_eq : max ((ga : ℝ) / certScale) ((gb : ℝ) / certScale) =
                  ((max ga gb : ℤ) : ℝ) / certScale := by
                rw [Int.cast_max, max_div_div_right hS.le]
              exact hm1.trans_eq hmax_eq
            have hsum : (((max ga gb : ℤ) : ℝ) / certScale) + ((chordErr : ℝ) / certScale) =
                (err : ℝ) / certScale := by
              dsimp only [err]
              push_cast
              ring
            linarith
          obtain ⟨htol_abs, htol_rel, htol_erf⟩ := htol
          have hPhi_ge : (phiA.lo : ℝ) / certScale ≤ standardNormalCdf x := by
            have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
            exact hphiA.1.trans (hmono hx.1)
          have hPhi_lo_pos : 0 < (phiA.lo : ℝ) / certScale := by
            have h1 : (certScale : ℝ) < 2 * (phiA.lo : ℝ) := by exact_mod_cast hphiA_gt
            have h2 : (0 : ℝ) < phiA.lo := by linarith
            exact div_pos h2 hS
          refine ⟨?_, ?_, fun htol_pos ↦ ?_⟩
          · have hlt : (err : ℝ) / certScale < (tolAbs : ℝ) / certScale :=
              div_lt_div_of_pos_right (Int.cast_lt.mpr htol_abs) hS
            exact hx_err.trans_lt hlt
          · have hlt : ((err : ℝ) / certScale) / ((phiA.lo : ℝ) / certScale) <
                (tolRel : ℝ) / certScale := by
              have hphiLo_pos : (0 : ℝ) < phiA.lo := by
                have h1 : (certScale : ℝ) < 2 * (phiA.lo : ℝ) := by exact_mod_cast hphiA_gt
                linarith
              rw [div_div_div_cancel_right₀ hS.ne', div_lt_div_iff₀ hphiLo_pos hS]
              exact_mod_cast htol_rel
            have hdiv_le : |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x ≤
                ((err : ℝ) / certScale) / ((phiA.lo : ℝ) / certScale) :=
              div_le_div₀ ((abs_nonneg _).trans hx_err) hx_err hPhi_lo_pos hPhi_ge
            exact hdiv_le.trans_lt hlt
          · have htol_not_le : ¬ tolErf ≤ 0 := not_le.mpr htol_pos
            have htol_e : 2 * err * (certScale : ℤ) < tolErf * (2 * phiA.lo - certScale) :=
              htol_erf.resolve_left htol_not_le
            have herf_eq : TauCeti.Real.erf (x / Real.sqrt 2) = 2 * standardNormalCdf x - 1 := by
              rw [standardNormalCdf_eq_erf]
              ring
            have hbiquad_eq : biquadErfApprox c x = 2 * biquadCdfApprox c x - 1 := by
              rw [biquadCdfApprox_eq_erf]
              ring
            have hnum_eq : |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| =
                2 * |biquadCdfApprox c x - standardNormalCdf x| := by
              rw [herf_eq, hbiquad_eq,
                show 2 * biquadCdfApprox c x - 1 - (2 * standardNormalCdf x - 1) =
                  2 * (biquadCdfApprox c x - standardNormalCdf x) by ring,
                abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
            have hden_ge : ((2 * phiA.lo - certScale : ℤ) : ℝ) / certScale ≤
                TauCeti.Real.erf (x / Real.sqrt 2) := by
              rw [herf_eq]
              push_cast
              rw [sub_div, mul_div_assoc, div_self hS.ne']
              linarith
            have hden_pos : 0 < ((2 * phiA.lo - certScale : ℤ) : ℝ) / certScale := by
              have h1 : (0 : ℝ) < ((2 * phiA.lo - certScale : ℤ) : ℝ) := by
                exact_mod_cast (sub_pos.mpr hphiA_gt)
              exact div_pos h1 hS
            rw [hnum_eq]
            have hdiv_le : (2 * |biquadCdfApprox c x - standardNormalCdf x|) /
                  TauCeti.Real.erf (x / Real.sqrt 2) ≤
                (2 * ((err : ℝ) / certScale)) /
                  (((2 * phiA.lo - certScale : ℤ) : ℝ) / certScale) :=
              div_le_div₀ (mul_nonneg two_pos.le ((abs_nonneg _).trans hx_err))
                (mul_le_mul_of_nonneg_left hx_err two_pos.le) hden_pos hden_ge
            have hlt : (2 * ((err : ℝ) / certScale)) /
                  (((2 * phiA.lo - certScale : ℤ) : ℝ) / certScale) <
                (tolErf : ℝ) / certScale := by
              have h1 : (0 : ℝ) < ((2 * phiA.lo - certScale : ℤ) : ℝ) := by
                exact_mod_cast (sub_pos.mpr hphiA_gt)
              rw [show (2 * ((err : ℝ) / certScale)) /
                    (((2 * phiA.lo - certScale : ℤ) : ℝ) / certScale) =
                  (2 * (err : ℝ)) / ((2 * phiA.lo - certScale : ℤ) : ℝ) by
                  field_simp [hS.ne', h1.ne'],
                div_lt_div_iff₀ h1 hS]
              exact_mod_cast htol_e
            exact hdiv_le.trans_lt hlt

/-- Soundness of `checkCertShape` on `[a / S, b / S]`. -/
theorem checkCertShape_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {tolAbs tolRel tolErf a b : ℤ} {s : CertShape}
    {phiA phiB : ScaledInterval}
    (hchk : checkCertShape cIv tolAbs tolRel tolErf a b s phiA = some phiB)
    (hphiA : phiA.mem certScale (standardNormalCdf ((a : ℝ) / certScale))) :
    phiB.mem certScale (standardNormalCdf ((b : ℝ) / certScale)) ∧
      ∀ x ∈ Set.Icc ((a : ℝ) / certScale) ((b : ℝ) / certScale),
        |biquadCdfApprox c x - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
        |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x <
          (tolRel : ℝ) / certScale ∧
        (0 < tolErf →
          |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
            TauCeti.Real.erf (x / Real.sqrt 2) < (tolErf : ℝ) / certScale) := by
  induction s generalizing a b phiA phiB with
  | leaf =>
      exact checkLeaf_sound hc hchk hphiA
  | split l r ihl ihr =>
      dsimp only [checkCertShape] at hchk
      set m : ℤ := (a + b) / 2
      cases hl : checkCertShape cIv tolAbs tolRel tolErf a m l phiA with
      | none => simp [hl] at hchk
      | some phiM =>
          simp only [hl] at hchk
          obtain ⟨hphiM, hbndL⟩ := ihl hl hphiA
          obtain ⟨hphiB, hbndR⟩ := ihr hchk hphiM
          refine ⟨hphiB, fun x hx ↦ ?_⟩
          rcases le_total x ((m : ℝ) / certScale) with hxm | hmx
          · exact hbndL x ⟨hx.1, hxm⟩
          · exact hbndR x ⟨hmx, hx.2⟩


end Papers.arxiv_1211_6403

end
