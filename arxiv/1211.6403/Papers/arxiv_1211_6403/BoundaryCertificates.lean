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

public import Papers.arxiv_1211_6403.ChordCertificates
import Papers.arxiv_1211_6403.Invertibility
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.TaylorBounds

/-!
# Near-Zero Taylor, Chernoff Tail, and Pointwise Separation Checkers

Completes the global `[0, ∞)` interval verification engine with:
- Algebraic near-zero checker `checkNearZero` on `[0, sqrt(sMax / S)]` using derivative-free
  Taylor cancellation for `(1 - exp(-w)) / w` and `Real.gaussianTailTaylorPoly`.
- Chernoff upper-tail checker `checkTail` on `[xPt / S, ∞)` and trivial `Φ(x) ≈ 1` tail checker
  `checkTrivialOneTail`.
- Pointwise absolute and relative separation checkers `checkPointGap`, `checkRelPointGap`, and
  `checkErfRelPointGap` via `biquadCdfIv` and `stdCdfTaylorIv`.

## Main declarations

- `Papers.arxiv_1211_6403.checkNearZeroStep`, `Papers.arxiv_1211_6403.checkNearZero`,
  `Papers.arxiv_1211_6403.checkNearZero_sound`: near-zero Taylor verifier on
  `[0, sqrt(sMax / S)]`.
- `Papers.arxiv_1211_6403.checkTail`, `Papers.arxiv_1211_6403.checkTail_sound`,
  `Papers.arxiv_1211_6403.checkTrivialOneTail`,
  `Papers.arxiv_1211_6403.checkTrivialOneTail_sound`: Chernoff tail verifiers on `[xPt / S, ∞)`.
- `Papers.arxiv_1211_6403.checkPointGap`, `Papers.arxiv_1211_6403.checkPointGap_sound`,
  `Papers.arxiv_1211_6403.checkRelPointGap`,
  `Papers.arxiv_1211_6403.checkRelPointGap_sound`,
  `Papers.arxiv_1211_6403.checkErfRelPointGap`,
  `Papers.arxiv_1211_6403.checkErfRelPointGap_sound`:
  pointwise separation witness verifiers.

## Source correspondence

From `WiniArxSecondSent.tex` (`arXiv:1211.6403`):
- Near-zero, asymptotic tail, trivial `x ≥ 7` bound, and comparison separation infrastructure
  for Eq. (5), Eq. (2), Eq. (3), Eq. (4), and `erfSimple` (lines 103–192).
-/

@[expose] public section

namespace Papers.arxiv_1211_6403

open MeasureTheory ProbabilityTheory Real
open scoped Interval

/-! ### Near-Zero Checker on `[0, 0.136]` via Alternating Taylor Enclosures -/

/-- Single subinterval check step for near-zero Taylor verification on `[0, sMax / S]`. -/
def checkNearZeroStep (cIv : CoeffsIv) (tolAbs tolRel tolErf sMax : ℤ)
    (N k : ℕ) : Bool :=
  let s0 : ℤ := ScaledInterval.floorDiv (sMax * (k : ℤ)) N
  let s1 : ℤ := ScaledInterval.ceilDiv (sMax * ((k + 1 : ℕ) : ℤ)) N
  let sIv : ScaledInterval := ⟨s0, s1⟩
  let s2Iv := sIv.sq certScale
  let s3Iv := s2Iv.mul certScale sIv
  let dIv := (cIv.b0.add (cIv.b1.mul certScale sIv)).add (cIv.b2.mul certScale s2Iv)
  let rNum := cIv.a1.add (cIv.a2.mul certScale sIv)
  match sIv.sqrt? certScale, rNum.div? certScale dIv with
  | some xIv, some rIv =>
      let x1 := xIv.hi
      let c0 := cIv.a1.sub (twoDivPiIv.mul certScale cIv.b0)
      let c1 := cIv.a2.sub (twoDivPiIv.mul certScale cIv.b1)
      let c2 := (twoDivPiIv.mul certScale cIv.b2).neg
      let numLin := c1.add (c2.mul certScale sIv)
      match c0.div? certScale dIv, numLin.div? certScale dIv with
      | some diffR0, some ratLin =>
          let r2Iv := rIv.sq certScale
          let halfR2 := ivDivNat r2Iv 2
          let coefS := ratLin.add (twoDiv3PiIv.sub halfR2)
          let linIv := coefS.mul certScale sIv
          let wIv := sIv.mul certScale rIv
          let w2Iv := wIv.sq certScale
          let w3Iv := w2Iv.mul certScale wIv
          let eRemLo : ℤ := -ScaledInterval.ceilDiv (rIv.mul certScale w3Iv).hi 24
          let eRemHi : ℤ := ScaledInterval.ceilDiv (rIv.mul certScale w2Iv).hi 6
          let remE : ScaledInterval := ⟨eRemLo, eRemHi⟩
          let qLin : ScaledInterval :=
            ⟨(certScale : ℤ) - ScaledInterval.ceilDiv s1 6,
             (certScale : ℤ) - ScaledInterval.floorDiv s0 6⟩
          let qRem := (ivDivNat s2Iv 40).sub ⟨0, ScaledInterval.ceilDiv s3Iv.hi 336⟩
          let q2Rem := ((ivDivNat s2Iv 36).add
            (ivScaleInt 2 (qLin.mul certScale qRem))).add (qRem.sq certScale)
          let remQ := (twoDivPiIv.mul certScale q2Rem).neg
          let abIv := (diffR0.add linIv).add (remE.add remQ)
          let abHi := ivAbsHi abIv
          let wHalfMax : ℤ := (certScale : ℤ) - ScaledInterval.ceilDiv wIv.hi 2
          let aLoIv := (⟨rIv.lo, rIv.lo⟩ : ScaledInterval).mul certScale ⟨wHalfMax, wHalfMax⟩
          let qSimpleLo : ℤ := (certScale : ℤ) - ScaledInterval.ceilDiv s1 6
          let bLoIv := (⟨twoDivPiIv.lo, twoDivPiIv.lo⟩ : ScaledInterval).mul certScale
            ((⟨qSimpleLo, qSimpleLo⟩ : ScaledInterval).sq certScale)
          if 0 < rIv.lo ∧ 0 ≤ wHalfMax ∧ 0 < qSimpleLo ∧ 0 < aLoIv.lo ∧ 0 < bLoIv.lo then
            match (⟨aLoIv.lo, aLoIv.lo⟩ : ScaledInterval).sqrt? certScale,
                  (⟨bLoIv.lo, bLoIv.lo⟩ : ScaledInterval).sqrt? certScale with
            | some saLoIv, some sbLoIv =>
                let saLo := saLoIv.lo
                let sbLo := sbLoIv.lo
                let denomSum := saLo + sbLo
                if 0 < saLo ∧ 0 < sbLo then
                  let absBnd := ScaledInterval.ceilDiv (x1 * abHi) (2 * denomSum.toNat)
                  let relBnd := 2 * absBnd
                  let erfBnd := ScaledInterval.ceilDiv
                    (abHi * (certScale : ℤ) * (certScale : ℤ)) (sbLo.toNat * denomSum.toNat)
                  decide (absBnd < tolAbs ∧ relBnd < tolRel ∧
                    (tolErf ≤ 0 ∨ erfBnd < tolErf))
                else false
            | _, _ => false
          else false
      | _, _ => false
  | _, _ => false

/-- Verified near-zero checker subdividing `[0, sMax / S]` into `N` equal subintervals in `s = x^2`.
-/
def checkNearZero (cIv : CoeffsIv) (tolAbs tolRel tolErf sMax : ℤ) (N : ℕ) : Bool :=
  0 < sMax && 0 < N && sMax < 6 * (certScale : ℤ) &&
    (List.range N).all (checkNearZeroStep cIv tolAbs tolRel tolErf sMax N)

private lemma exists_subgrid_s {s : ℝ} {sMax : ℤ} {N : ℕ} (hN : 0 < N)
    (hs0 : 0 ≤ s) (hs1 : s ≤ (sMax : ℝ) / certScale) :
    ∃ k < N,
      (ScaledInterval.floorDiv (sMax * (k : ℤ)) N : ℝ) / certScale ≤ s ∧
        s ≤ (ScaledInterval.ceilDiv (sMax * ((k + 1 : ℕ) : ℤ)) N : ℝ) / certScale := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let g : ℕ → ℝ := fun k ↦ ((sMax : ℝ) * (k : ℝ) / (N : ℝ)) / certScale
  have hg0 : g 0 ≤ s := by simpa [g] using hs0
  have hgN : s ≤ g N := by
    have h1 : g N = (sMax : ℝ) / certScale := by
      dsimp only [g]
      field_simp [hN_pos.ne']
    simpa [h1] using hs1
  have hex : ∀ n : ℕ, 0 < n → g 0 ≤ s → s ≤ g n → ∃ k < n, g k ≤ s ∧ s ≤ g (k + 1) := by
    intro n hn h0 hgn
    induction n with
    | zero => omega
    | succ m ih =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
        · exact ⟨0, Nat.zero_lt_one, h0, hgn⟩
        · rcases le_total s (g m) with hle | hge
          · obtain ⟨k, hkm, hk1, hk2⟩ := ih hm hle
            exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
          · exact ⟨m, Nat.lt_succ_self m, hge, hgn⟩
  obtain ⟨k, hk, hk1, hk2⟩ := hex N hN hg0 hgN
  refine ⟨k, hk, ?_, ?_⟩
  · have hfl := ScaledInterval.floorDiv_le_div (a := sMax * (k : ℤ)) hN
    calc
      (ScaledInterval.floorDiv (sMax * (k : ℤ)) N : ℝ) / certScale
          ≤ (((sMax * (k : ℤ) : ℤ) : ℝ) / (N : ℝ)) / certScale :=
            div_le_div_of_nonneg_right hfl hS.le
      _ = g k := by dsimp only [g]; push_cast; rfl
      _ ≤ s := hk1
  · have hce := ScaledInterval.div_le_ceilDiv (a := sMax * ((k + 1 : ℕ) : ℤ)) hN
    calc
      s ≤ g (k + 1) := hk2
      _ = (((sMax * ((k + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)) / certScale := by
          dsimp only [g]; push_cast; rfl
      _ ≤ (ScaledInterval.ceilDiv (sMax * ((k + 1 : ℕ) : ℤ)) N : ℝ) / certScale :=
          div_le_div_of_nonneg_right hce hS.le

private lemma one_sub_exp_neg_div_bounds {w : ℝ} (hw : 0 < w) :
    1 - w / 2 + w ^ 2 / 6 - w ^ 3 / 24 ≤ (1 - Real.exp (-w)) / w ∧
      (1 - Real.exp (-w)) / w ≤ 1 - w / 2 + w ^ 2 / 6 := by
  have he4 : Real.expNegTaylorPoly 4 w ≤ Real.exp (-w) :=
    Real.expNegTaylorPoly_even_le_exp_neg 2 hw.le
  have he5 : Real.exp (-w) ≤ Real.expNegTaylorPoly 5 w :=
    Real.exp_neg_le_expNegTaylorPoly_odd 2 hw.le
  have h4_eq : Real.expNegTaylorPoly 4 w = 1 - w + w ^ 2 / 2 - w ^ 3 / 6 := by
    simp only [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
    ring
  have h5_eq : Real.expNegTaylorPoly 5 w = 1 - w + w ^ 2 / 2 - w ^ 3 / 6 + w ^ 4 / 24 := by
    simp only [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
    ring
  rw [h4_eq] at he4
  rw [h5_eq] at he5
  constructor
  · rw [le_div_iff₀ hw]
    linarith [show (1 - w / 2 + w ^ 2 / 6 - w ^ 3 / 24) * w =
      w - w ^ 2 / 2 + w ^ 3 / 6 - w ^ 4 / 24 by ring]
  · rw [div_le_iff₀ hw]
    linarith [show (1 - w / 2 + w ^ 2 / 6) * w = w - w ^ 2 / 2 + w ^ 3 / 6 by ring]

private lemma gaussian_int_div_bounds {x : ℝ} (hx : 0 < x) :
    let s := x ^ 2
    1 - s / 6 + s ^ 2 / 40 - s ^ 3 / 336 ≤
        ((1 / x) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) ∧
      ((1 / x) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) ≤ 1 - s / 6 + s ^ 2 / 40 ∧
      1 - s / 6 ≤ ((1 / x) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) := by
  intro s
  have h2 := Real.gaussianTailTaylorPoly_even_le_integral 1 hx.le
  have h3 := Real.integral_le_gaussianTailTaylorPoly_odd 1 hx.le
  have h4 := Real.gaussianTailTaylorPoly_even_le_integral 2 hx.le
  have h2_eq : Real.gaussianTailTaylorPoly 2 x = x * (1 - s / 6) := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
    dsimp only [s]; ring
  have h3_eq : Real.gaussianTailTaylorPoly 3 x = x * (1 - s / 6 + s ^ 2 / 40) := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
    dsimp only [s]; ring
  have h4_eq : Real.gaussianTailTaylorPoly 4 x =
      x * (1 - s / 6 + s ^ 2 / 40 - s ^ 3 / 336) := by
    simp only [Real.gaussianTailTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
    dsimp only [s]; ring
  rw [h2_eq] at h2
  rw [h3_eq] at h3
  rw [h4_eq] at h4
  have hinv_pos : 0 < (1 / x) := one_div_pos.mpr hx
  have hcancel : (1 / x) * (x * 1) = 1 := by field_simp [hx.ne']
  refine ⟨?_, ?_, ?_⟩
  · calc
      1 - s / 6 + s ^ 2 / 40 - s ^ 3 / 336
          = (1 / x) * (x * (1 - s / 6 + s ^ 2 / 40 - s ^ 3 / 336)) := by field_simp [hx.ne']
      _ ≤ (1 / x) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h4 hinv_pos.le
  · calc
      (1 / x) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)
          ≤ (1 / x) * (x * (1 - s / 6 + s ^ 2 / 40)) :=
            mul_le_mul_of_nonneg_left h3 hinv_pos.le
      _ = 1 - s / 6 + s ^ 2 / 40 := by field_simp [hx.ne']
  · calc
      1 - s / 6 = (1 / x) * (x * (1 - s / 6)) := by field_simp [hx.ne']
      _ ≤ (1 / x) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h2 hinv_pos.le

private lemma checkNearZeroStep_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {tolAbs tolRel tolErf sMax : ℤ} {N k : ℕ}
    (hchk : checkNearZeroStep cIv tolAbs tolRel tolErf sMax N k = true)
    {x : ℝ} (hx_pos : 0 < x)
    (hs_lo : (ScaledInterval.floorDiv (sMax * (k : ℤ)) N : ℝ) / certScale ≤ x ^ 2)
    (hs_hi : x ^ 2 ≤ (ScaledInterval.ceilDiv (sMax * ((k + 1 : ℕ) : ℤ)) N : ℝ) / certScale) :
    |biquadCdfApprox c x - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
    |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x <
      (tolRel : ℝ) / certScale ∧
    (0 < tolErf →
      |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
        TauCeti.Real.erf (x / Real.sqrt 2) < (tolErf : ℝ) / certScale) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  set s : ℝ := x ^ 2
  have hs_pos : 0 < s := sq_pos_of_pos hx_pos
  set s0 : ℤ := ScaledInterval.floorDiv (sMax * (k : ℤ)) N
  set s1 : ℤ := ScaledInterval.ceilDiv (sMax * ((k + 1 : ℕ) : ℤ)) N
  set sIv : ScaledInterval := ⟨s0, s1⟩
  have hs_mem : sIv.mem certScale s := ⟨hs_lo, hs_hi⟩
  have hs2_mem := ScaledInterval.mem_sq certScale_pos hs_mem
  have hs3_mem := ScaledInterval.mem_mul certScale_pos hs2_mem hs_mem
  set s2Iv := sIv.sq certScale
  set s3Iv := s2Iv.mul certScale sIv
  set dIv := (cIv.b0.add (cIv.b1.mul certScale sIv)).add (cIv.b2.mul certScale s2Iv)
  set rNum := cIv.a1.add (cIv.a2.mul certScale sIv)
  unfold checkNearZeroStep at hchk
  dsimp only at hchk
  split at hchk <;> try exact False.elim (Bool.false_ne_true hchk)
  rename_i xIv rIv hsqrtX_eq hdivR_eq
  have hsqrtX : sIv.sqrt? certScale = some xIv := hsqrtX_eq
  have hdivR' : rNum.div? certScale dIv = some rIv := hdivR_eq
  set c0 := cIv.a1.sub (twoDivPiIv.mul certScale cIv.b0)
  set c1 := cIv.a2.sub (twoDivPiIv.mul certScale cIv.b1)
  set c2 := (twoDivPiIv.mul certScale cIv.b2).neg
  set numLin := c1.add (c2.mul certScale sIv)
  split at hchk <;> try exact False.elim (Bool.false_ne_true hchk)
  rename_i diffR0 ratLin hdiv0_eq hdiv1_eq
  have hdiv0 : c0.div? certScale dIv = some diffR0 := hdiv0_eq
  have hdiv1 : numLin.div? certScale dIv = some ratLin := hdiv1_eq
  split_ifs at hchk with hposconds
  obtain ⟨hr_pos, hw_half_nn, hq_pos, ha_lo_pos, hb_lo_pos⟩ := hposconds
  set r2Iv := rIv.sq certScale
  set halfR2 := ivDivNat r2Iv 2
  set coefS := ratLin.add (twoDiv3PiIv.sub halfR2)
  set linIv := coefS.mul certScale sIv
  set wIv := sIv.mul certScale rIv
  set w2Iv := wIv.sq certScale
  set w3Iv := w2Iv.mul certScale wIv
  set eRemLo : ℤ := -ScaledInterval.ceilDiv (rIv.mul certScale w3Iv).hi 24
  set eRemHi : ℤ := ScaledInterval.ceilDiv (rIv.mul certScale w2Iv).hi 6
  set remE : ScaledInterval := ⟨eRemLo, eRemHi⟩
  set qLin : ScaledInterval :=
    ⟨(certScale : ℤ) - ScaledInterval.ceilDiv s1 6,
     (certScale : ℤ) - ScaledInterval.floorDiv s0 6⟩
  set qRem := (ivDivNat s2Iv 40).sub ⟨0, ScaledInterval.ceilDiv s3Iv.hi 336⟩
  set q2Rem := ((ivDivNat s2Iv 36).add
    (ivScaleInt 2 (qLin.mul certScale qRem))).add (qRem.sq certScale)
  set remQ := (twoDivPiIv.mul certScale q2Rem).neg
  set abIv := (diffR0.add linIv).add (remE.add remQ)
  set wHalfMax : ℤ := (certScale : ℤ) - ScaledInterval.ceilDiv wIv.hi 2
  set aLoIv := (⟨rIv.lo, rIv.lo⟩ : ScaledInterval).mul certScale ⟨wHalfMax, wHalfMax⟩
  set qSimpleLo : ℤ := (certScale : ℤ) - ScaledInterval.ceilDiv s1 6
  set bLoIv := (⟨twoDivPiIv.lo, twoDivPiIv.lo⟩ : ScaledInterval).mul certScale
    ((⟨qSimpleLo, qSimpleLo⟩ : ScaledInterval).sq certScale)
  split at hchk <;> try exact False.elim (Bool.false_ne_true hchk)
  rename_i saLoIv sbLoIv hsa_eq hsb_eq
  have hsa : (⟨aLoIv.lo, aLoIv.lo⟩ : ScaledInterval).sqrt? certScale = some saLoIv := hsa_eq
  have hsb : (⟨bLoIv.lo, bLoIv.lo⟩ : ScaledInterval).sqrt? certScale = some sbLoIv := hsb_eq
  split_ifs at hchk with hsalosblo
  obtain ⟨hsa_pos, hsb_pos⟩ := hsalosblo
  simp only [decide_eq_true_eq] at hchk
  obtain ⟨habs_int, hrel_int, herf_int⟩ := hchk
  have hd_mem : dIv.mem certScale (biquadDen c s) := by
    rw [biquadDen_def]
    exact ScaledInterval.mem_add (ScaledInterval.mem_add hc.2.2.1
      (ScaledInterval.mem_mul certScale_pos hc.2.2.2.1 hs_mem))
      (ScaledInterval.mem_mul certScale_pos hc.2.2.2.2 hs2_mem)
  have hr_num_mem : rNum.mem certScale (c.a1 + c.a2 * s) :=
    ScaledInterval.mem_add hc.1 (ScaledInterval.mem_mul certScale_pos hc.2.1 hs_mem)
  have hr_mem : rIv.mem certScale (biquadRatio c s) := by
    rw [biquadRatio_def]
    exact ScaledInterval.mem_div? certScale_pos hdivR' hr_num_mem hd_mem
  have hx_mem : xIv.mem certScale x := by
    have hsq : Real.sqrt s = x := Real.sqrt_sq hx_pos.le
    simpa [hsq] using ScaledInterval.mem_sqrt? certScale_pos hsqrtX hs_mem
  have hd_pos : 0 < biquadDen c s := biquadDen_pos c hs_pos.le
  have hr_pos_R : 0 < biquadRatio c s := by
    have h1 : (0 : ℝ) < (rIv.lo : ℝ) / certScale := div_pos (Int.cast_pos.mpr hr_pos) hS
    exact h1.trans_le hr_mem.1
  set w : ℝ := biquadExponent c x
  have hw_eq : w = s * biquadRatio c s := by
    dsimp only [w, s]
    exact biquadExponent_eq_sq_mul_ratio c x
  have hw_pos : 0 < w := by
    rw [hw_eq]
    exact mul_pos hs_pos hr_pos_R
  have hw_mem : wIv.mem certScale w := by
    rw [hw_eq]
    exact ScaledInterval.mem_mul certScale_pos hs_mem hr_mem
  set E : ℝ := (1 - Real.exp (-w)) / w
  set Q : ℝ := (1 / x) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)
  set A : ℝ := biquadRatio c s * E
  set B : ℝ := (2 / Real.pi) * Q ^ 2
  have hQ_bnds := gaussian_int_div_bounds hx_pos
  have hQ_ge : 1 - s / 6 ≤ Q := hQ_bnds.2.2
  have hQ_pos : 0 < Q := by
    have hs_lt : s < 6 := by
      have hce := ScaledInterval.div_le_ceilDiv (a := s1) (b := 6) (by norm_num)
      have hce_lt : (ScaledInterval.ceilDiv s1 6 : ℝ) < certScale := by
        exact_mod_cast sub_pos.mp hq_pos
      have hs1_lt : (s1 : ℝ) / certScale < 6 := by
        have h1 : (s1 : ℝ) / 6 < certScale := hce.trans_lt hce_lt
        rw [div_lt_iff₀ hS]
        linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 6)).mp h1]
      exact hs_hi.trans_lt hs1_lt
    linarith
  have hE_bnds := one_sub_exp_neg_div_bounds hw_pos
  have hc0_mem : c0.mem certScale (c.a1 - (2 / Real.pi) * c.b0) :=
    ScaledInterval.mem_sub hc.1 (ScaledInterval.mem_mul certScale_pos mem_twoDivPiIv hc.2.2.1)
  have hc1_mem : c1.mem certScale (c.a2 - (2 / Real.pi) * c.b1) :=
    ScaledInterval.mem_sub hc.2.1 (ScaledInterval.mem_mul certScale_pos mem_twoDivPiIv hc.2.2.2.1)
  have hc2_mem : c2.mem certScale (-((2 / Real.pi) * c.b2)) :=
    ScaledInterval.mem_neg (ScaledInterval.mem_mul certScale_pos mem_twoDivPiIv hc.2.2.2.2)
  have hdiffR0_mem := ScaledInterval.mem_div? certScale_pos hdiv0 hc0_mem hd_mem
  have hratLin_mem := ScaledInterval.mem_div? certScale_pos hdiv1
    (ScaledInterval.mem_add hc1_mem (ScaledInterval.mem_mul certScale_pos hc2_mem hs_mem)) hd_mem
  have hr2_mem := ScaledInterval.mem_sq certScale_pos hr_mem
  have hhalfR2_mem := mem_ivDivNat (by norm_num : 0 < 2) hr2_mem
  have hcoefS_mem := ScaledInterval.mem_add hratLin_mem
    (ScaledInterval.mem_sub mem_twoDiv3PiIv hhalfR2_mem)
  have hlin_mem := ScaledInterval.mem_mul certScale_pos hcoefS_mem hs_mem
  have hw2_mem := ScaledInterval.mem_sq certScale_pos hw_mem
  have hw3_mem := ScaledInterval.mem_mul certScale_pos hw2_mem hw_mem
  have hremE_mem : remE.mem certScale (biquadRatio c s * (E - (1 - w / 2))) := by
    have hrw3 := ScaledInterval.mem_mul certScale_pos hr_mem hw3_mem
    have hrw2 := ScaledInterval.mem_mul certScale_pos hr_mem hw2_mem
    have hlo_bnd : -((rIv.mul certScale w3Iv).hi : ℝ) / certScale / 24 ≤
        biquadRatio c s * (E - (1 - w / 2)) := by
      have h1 : biquadRatio c s * w ^ 3 ≤ ((rIv.mul certScale w3Iv).hi : ℝ) / certScale := by
        convert hrw3.2 using 1; ring
      have h2 : -(biquadRatio c s * w ^ 3 / 24) ≤ biquadRatio c s * (E - (1 - w / 2)) := by
        have h3 : -(w ^ 3 / 24) ≤ E - (1 - w / 2) := by
          have hw2_nn : 0 ≤ w ^ 2 / 6 := by positivity
          dsimp only [E]
          linarith [hE_bnds.1]
        have hmul := mul_le_mul_of_nonneg_left h3 hr_pos_R.le
        have heq : biquadRatio c s * -(w ^ 3 / 24) = -(biquadRatio c s * w ^ 3 / 24) := by ring
        linarith
      have hdiv : -((rIv.mul certScale w3Iv).hi : ℝ) / certScale / 24 ≤
          -(biquadRatio c s * w ^ 3 / 24) := by
        have heq1 : -(biquadRatio c s * w ^ 3 / 24) = -(biquadRatio c s * w ^ 3) / 24 := by ring
        have heq2 : -((rIv.mul certScale w3Iv).hi : ℝ) / certScale / 24 =
            -(((rIv.mul certScale w3Iv).hi : ℝ) / certScale) / 24 := by ring
        linarith [div_le_div_of_nonneg_right (neg_le_neg h1) (by norm_num : (0 : ℝ) ≤ 24)]
      exact hdiv.trans h2
    have hhi_bnd : biquadRatio c s * (E - (1 - w / 2)) ≤
        ((rIv.mul certScale w2Iv).hi : ℝ) / certScale / 6 := by
      have h1 : biquadRatio c s * w ^ 2 ≤ ((rIv.mul certScale w2Iv).hi : ℝ) / certScale := hrw2.2
      have h2 : E - (1 - w / 2) ≤ w ^ 2 / 6 := by
        dsimp only [E]
        linarith [hE_bnds.2]
      have hmul := mul_le_mul_of_nonneg_left h2 hr_pos_R.le
      have heq : biquadRatio c s * (w ^ 2 / 6) = (biquadRatio c s * w ^ 2) / 6 := by ring
      have hdiv : (biquadRatio c s * w ^ 2) / 6 ≤
          ((rIv.mul certScale w2Iv).hi : ℝ) / certScale / 6 :=
        div_le_div_of_nonneg_right h1 (by norm_num)
      linarith
    have hce24 := ScaledInterval.div_le_ceilDiv (a := (rIv.mul certScale w3Iv).hi) (b := 24)
      (by norm_num)
    have hce6 := ScaledInterval.div_le_ceilDiv (a := (rIv.mul certScale w2Iv).hi) (b := 6)
      (by norm_num)
    rw [ScaledInterval.mem_mk]
    constructor
    · dsimp only [eRemLo]
      push_cast
      rw [neg_div]
      have h1 : ((rIv.mul certScale w3Iv).hi : ℝ) / 24 / certScale ≤
          (ScaledInterval.ceilDiv (rIv.mul certScale w3Iv).hi 24 : ℝ) / certScale :=
        div_le_div_of_nonneg_right hce24 hS.le
      have h2 : -((rIv.mul certScale w3Iv).hi : ℝ) / certScale / 24 =
          -(((rIv.mul certScale w3Iv).hi : ℝ) / 24 / certScale) := by ring
      linarith
    · dsimp only [eRemHi]
      have h1 : ((rIv.mul certScale w2Iv).hi : ℝ) / 6 / certScale ≤
          (ScaledInterval.ceilDiv (rIv.mul certScale w2Iv).hi 6 : ℝ) / certScale :=
        div_le_div_of_nonneg_right hce6 hS.le
      have h2 : ((rIv.mul certScale w2Iv).hi : ℝ) / certScale / 6 =
          ((rIv.mul certScale w2Iv).hi : ℝ) / 6 / certScale := by ring
      linarith
  have hqLin_mem : qLin.mem certScale (1 - s / 6) := by
    rw [ScaledInterval.mem_mk]
    have hce := ScaledInterval.div_le_ceilDiv (a := s1) (b := 6) (by norm_num)
    have hfl := ScaledInterval.floorDiv_le_div (a := s0) (b := 6) (by norm_num)
    constructor
    · push_cast
      rw [sub_div, div_self hS.ne']
      have h1 : s / 6 ≤ ((s1 : ℝ) / certScale) / 6 :=
        div_le_div_of_nonneg_right hs_hi (by norm_num)
      have h2 : ((s1 : ℝ) / 6) / certScale ≤ (ScaledInterval.ceilDiv s1 6 : ℝ) / certScale :=
        div_le_div_of_nonneg_right hce hS.le
      have heq : ((s1 : ℝ) / certScale) / 6 = ((s1 : ℝ) / 6) / certScale := by ring
      linarith
    · push_cast
      rw [sub_div, div_self hS.ne']
      have h1 : ((s0 : ℝ) / certScale) / 6 ≤ s / 6 :=
        div_le_div_of_nonneg_right hs_lo (by norm_num)
      have h2 : (ScaledInterval.floorDiv s0 6 : ℝ) / certScale ≤ ((s0 : ℝ) / 6) / certScale :=
        div_le_div_of_nonneg_right hfl hS.le
      have heq : ((s0 : ℝ) / certScale) / 6 = ((s0 : ℝ) / 6) / certScale := by ring
      linarith
  set dQ : ℝ := Q - (1 - s / 6)
  have hdQ_mem : qRem.mem certScale dQ := by
    have hq1 : s ^ 2 / 40 - s ^ 3 / 336 ≤ dQ := by
      dsimp only [dQ, Q]; linarith [hQ_bnds.1]
    have hq2 : dQ ≤ s ^ 2 / 40 := by
      dsimp only [dQ, Q]; linarith [hQ_bnds.2.1]
    have h40 := mem_ivDivNat (by norm_num : 0 < 40) hs2_mem
    have hce := ScaledInterval.div_le_ceilDiv (a := s3Iv.hi) (b := 336) (by norm_num)
    have hs3_le : s ^ 3 / 336 ≤ (ScaledInterval.ceilDiv s3Iv.hi 336 : ℝ) / certScale := by
      have h3 : s ^ 3 ≤ (s3Iv.hi : ℝ) / certScale := by
        convert hs3_mem.2 using 1; ring
      have h4 : ((s3Iv.hi : ℝ) / 336) / certScale ≤
          (ScaledInterval.ceilDiv s3Iv.hi 336 : ℝ) / certScale :=
        div_le_div_of_nonneg_right hce hS.le
      linarith [show ((s3Iv.hi : ℝ) / certScale) / 336 = ((s3Iv.hi : ℝ) / 336) / certScale by ring]
    have hrem : (⟨0, ScaledInterval.ceilDiv s3Iv.hi 336⟩ : ScaledInterval).mem certScale
        (s ^ 2 / 40 - dQ) := by
      rw [ScaledInterval.mem_mk]
      exact ⟨by simp; linarith, by linarith⟩
    rw [show dQ = s ^ 2 / 40 - (s ^ 2 / 40 - dQ) by ring]
    exact ScaledInterval.mem_sub h40 hrem
  have hq2Rem_mem : q2Rem.mem certScale (Q ^ 2 - (1 - s / 3)) := by
    have hid : Q ^ 2 - (1 - s / 3) = s ^ 2 / 36 + 2 * ((1 - s / 6) * dQ) + dQ ^ 2 := by
      dsimp only [dQ]
      ring
    have h2q : (ivScaleInt 2 (qLin.mul certScale qRem)).mem certScale (2 * ((1 - s / 6) * dQ)) := by
      simpa using mem_ivScaleInt (k := 2) (ScaledInterval.mem_mul certScale_pos hqLin_mem hdQ_mem)
    rw [hid]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add (mem_ivDivNat (by norm_num : 0 < 36) hs2_mem) h2q)
      (ScaledInterval.mem_sq certScale_pos hdQ_mem)
  have hremQ_mem : remQ.mem certScale (-(2 / Real.pi * (Q ^ 2 - (1 - s / 3)))) :=
    ScaledInterval.mem_neg (ScaledInterval.mem_mul certScale_pos mem_twoDivPiIv hq2Rem_mem)
  have hAB_eq : A - B =
      (c.a1 - (2 / Real.pi) * c.b0) / biquadDen c s +
        ((c.a2 - (2 / Real.pi) * c.b1 + -((2 / Real.pi) * c.b2) * s) / biquadDen c s +
          (2 / (3 * Real.pi) - biquadRatio c s ^ 2 / 2)) * s +
        (biquadRatio c s * (E - (1 - w / 2)) + -(2 / Real.pi * (Q ^ 2 - (1 - s / 3)))) := by
    dsimp only [A, B]
    rw [hw_eq]
    simp only [biquadRatio_def]
    field_simp [hd_pos.ne', Real.pi_pos.ne']
    rw [biquadDen_def]
    ring
  have hAB_mem : abIv.mem certScale (A - B) := by
    rw [hAB_eq]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add hdiffR0_mem hlin_mem) (ScaledInterval.mem_add hremE_mem hremQ_mem)
  have hAB_abs : |A - B| ≤ (ivAbsHi abIv : ℝ) / certScale := abs_le_ivAbsHi hAB_mem
  have hwHalf_le : (wHalfMax : ℝ) / certScale ≤ 1 - w / 2 := by
    have hce := ScaledInterval.div_le_ceilDiv (a := wIv.hi) (b := 2) (by norm_num)
    dsimp only [wHalfMax]
    push_cast
    rw [sub_div, div_self hS.ne']
    have heq : ((wIv.hi : ℝ) / certScale) / 2 = ((wIv.hi : ℝ) / 2) / certScale := by ring
    linarith [div_le_div_of_nonneg_right hw_mem.2 (by norm_num : (0 : ℝ) ≤ 2),
      div_le_div_of_nonneg_right hce hS.le]
  have hE_ge_half : 1 - w / 2 ≤ E := by
    dsimp only [E]
    have he3 : Real.exp (-w) ≤ Real.expNegTaylorPoly 3 w :=
      Real.exp_neg_le_expNegTaylorPoly_odd 1 hw_pos.le
    have h3_eq : Real.expNegTaylorPoly 3 w = 1 - w + w ^ 2 / 2 := by
      simp only [Real.expNegTaylorPoly_def, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num [Nat.factorial]
      ring
    rw [h3_eq] at he3
    rw [le_div_iff₀ hw_pos]
    linarith
  have haLo_le : (aLoIv.lo : ℝ) / certScale ≤ A := by
    have hr_lo_le : (rIv.lo : ℝ) / certScale ≤ biquadRatio c s := hr_mem.1
    have hwHalf_nn : 0 ≤ (wHalfMax : ℝ) / certScale :=
      div_nonneg (Int.cast_nonneg hw_half_nn) hS.le
    have hmul := ScaledInterval.mem_mul certScale_pos (I := ⟨rIv.lo, rIv.lo⟩)
      (J := ⟨wHalfMax, wHalfMax⟩) (x := (rIv.lo : ℝ) / certScale)
      (y := (wHalfMax : ℝ) / certScale) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
    calc
      (aLoIv.lo : ℝ) / certScale
          ≤ ((rIv.lo : ℝ) / certScale) * ((wHalfMax : ℝ) / certScale) := hmul.1
      _ ≤ biquadRatio c s * (1 - w / 2) := mul_le_mul hr_lo_le hwHalf_le hwHalf_nn hr_pos_R.le
      _ ≤ biquadRatio c s * E := mul_le_mul_of_nonneg_left hE_ge_half hr_pos_R.le
  have hbLo_le : (bLoIv.lo : ℝ) / certScale ≤ B := by
    have hq_simple_le : (qSimpleLo : ℝ) / certScale ≤ Q := by
      have hce := ScaledInterval.div_le_ceilDiv (a := s1) (b := 6) (by norm_num)
      have h1 : (qSimpleLo : ℝ) / certScale ≤ 1 - s / 6 := by
        dsimp only [qSimpleLo]
        push_cast
        rw [sub_div, div_self hS.ne']
        have heq : ((s1 : ℝ) / certScale) / 6 = ((s1 : ℝ) / 6) / certScale := by ring
        linarith [div_le_div_of_nonneg_right hs_hi (by norm_num : (0 : ℝ) ≤ 6),
          div_le_div_of_nonneg_right hce hS.le]
      exact h1.trans hQ_ge
    have hq_simple_nn : 0 ≤ (qSimpleLo : ℝ) / certScale :=
      div_nonneg (Int.cast_nonneg hq_pos.le) hS.le
    have hsq_mem := ScaledInterval.mem_sq certScale_pos (I := ⟨qSimpleLo, qSimpleLo⟩)
      (x := (qSimpleLo : ℝ) / certScale) ⟨le_rfl, le_rfl⟩
    have hmul := ScaledInterval.mem_mul certScale_pos (I := ⟨twoDivPiIv.lo, twoDivPiIv.lo⟩)
      (J := (⟨qSimpleLo, qSimpleLo⟩ : ScaledInterval).sq certScale)
      (x := (twoDivPiIv.lo : ℝ) / certScale) (y := ((qSimpleLo : ℝ) / certScale) ^ 2)
      ⟨le_rfl, le_rfl⟩ hsq_mem
    calc
      (bLoIv.lo : ℝ) / certScale
          ≤ ((twoDivPiIv.lo : ℝ) / certScale) * ((qSimpleLo : ℝ) / certScale) ^ 2 := hmul.1
      _ ≤ (2 / Real.pi) * Q ^ 2 :=
          mul_le_mul mem_twoDivPiIv.1 (pow_le_pow_left₀ hq_simple_nn hq_simple_le 2)
            (sq_nonneg _) (by positivity)
  have hsa_mem := ScaledInterval.mem_sqrt? certScale_pos hsa (I := ⟨aLoIv.lo, aLoIv.lo⟩)
    (x := (aLoIv.lo : ℝ) / certScale) ⟨le_rfl, le_rfl⟩
  have hsb_mem := ScaledInterval.mem_sqrt? certScale_pos hsb (I := ⟨bLoIv.lo, bLoIv.lo⟩)
    (x := (bLoIv.lo : ℝ) / certScale) ⟨le_rfl, le_rfl⟩
  have hsa_le : (saLoIv.lo : ℝ) / certScale ≤ Real.sqrt A :=
    hsa_mem.1.trans (Real.sqrt_le_sqrt haLo_le)
  have hsb_le : (sbLoIv.lo : ℝ) / certScale ≤ Real.sqrt B :=
    hsb_mem.1.trans (Real.sqrt_le_sqrt hbLo_le)
  have hA_pos : 0 < A := by
    have h1 : (0 : ℝ) < (aLoIv.lo : ℝ) / certScale := div_pos (Int.cast_pos.mpr ha_lo_pos) hS
    exact h1.trans_le haLo_le
  have hB_pos : 0 < B := by
    have h1 : (0 : ℝ) < (bLoIv.lo : ℝ) / certScale := div_pos (Int.cast_pos.mpr hb_lo_pos) hS
    exact h1.trans_le hbLo_le
  have herb_eq : biquadErfApprox c x = x * Real.sqrt A := by
    rw [biquadErfApprox_def]
    have harg : 1 - Real.exp (-biquadExponent c x) = x ^ 2 * A := by
      have hden : x ^ 2 * biquadRatio c s = w := by dsimp only [s]; exact hw_eq.symm
      change 1 - Real.exp (-w) = x ^ 2 * (biquadRatio c s * ((1 - Real.exp (-w)) / w))
      calc
        1 - Real.exp (-w)
            = w * ((1 - Real.exp (-w)) / w) := (mul_div_cancel₀ _ hw_pos.ne').symm
        _ = (x ^ 2 * biquadRatio c s) * ((1 - Real.exp (-w)) / w) := by rw [hden]
        _ = x ^ 2 * (biquadRatio c s * ((1 - Real.exp (-w)) / w)) := by ring
    rw [harg, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx_pos.le]
  have herf_eq : TauCeti.Real.erf (x / Real.sqrt 2) = x * Real.sqrt B := by
    have hq := ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral x
    rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ← standardNormalCdf_def,
      standardNormalCdf_eq_erf] at hq
    have h2pi : 2 * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul zero_le_two]
      field_simp [hs2, hspi]
      rw [Real.sq_sqrt zero_le_two]
    have h1 : TauCeti.Real.erf (x / Real.sqrt 2) = Real.sqrt (2 / Real.pi) * (x * Q) := by
      dsimp only [Q]
      have hc : x * ((1 / x) * ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)) =
          ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) := by
        field_simp [hx_pos.ne']
      rw [hc, ← h2pi]
      linarith
    rw [h1]
    dsimp only [B]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hQ_pos.le]
    ring
  have hsqrt_diff : |Real.sqrt A - Real.sqrt B| = |A - B| / (Real.sqrt A + Real.sqrt B) := by
    have hsum_pos : 0 < Real.sqrt A + Real.sqrt B := by positivity
    have hsq : Real.sqrt A ^ 2 - Real.sqrt B ^ 2 = A - B := by
      rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hB_pos.le]
    have hmul : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = A - B := by linarith
    rw [← hmul, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
  have hdenom_ge : ((saLoIv.lo + sbLoIv.lo : ℤ) : ℝ) / certScale ≤ Real.sqrt A + Real.sqrt B := by
    push_cast; rw [add_div]; exact add_le_add hsa_le hsb_le
  have hdenom_pos : 0 < ((saLoIv.lo + sbLoIv.lo : ℤ) : ℝ) / certScale := by
    have h1 : (0 : ℝ) < (saLoIv.lo + sbLoIv.lo : ℤ) := by exact_mod_cast (add_pos hsa_pos hsb_pos)
    exact div_pos h1 hS
  have hdiff_sqrt : |Real.sqrt A - Real.sqrt B| ≤
      ((ivAbsHi abIv : ℝ) / certScale) / (((saLoIv.lo + sbLoIv.lo : ℤ) : ℝ) / certScale) := by
    rw [hsqrt_diff]
    exact div_le_div₀ ((abs_nonneg _).trans hAB_abs) hAB_abs hdenom_pos hdenom_ge
  have hcdf_err_eq : |biquadCdfApprox c x - standardNormalCdf x| =
      (x / 2) * |Real.sqrt A - Real.sqrt B| := by
    rw [biquadCdfApprox_eq_erf, standardNormalCdf_eq_erf, herb_eq, herf_eq]
    rw [show 1 / 2 + 1 / 2 * (x * Real.sqrt A) - (1 / 2 + 1 / 2 * (x * Real.sqrt B)) =
          (x / 2) * (Real.sqrt A - Real.sqrt B) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / 2)]
  have hdenSum_toNat : ((saLoIv.lo + sbLoIv.lo).toNat : ℤ) = saLoIv.lo + sbLoIv.lo :=
    Int.toNat_of_nonneg (by omega)
  have hsbLo_toNat : (sbLoIv.lo.toNat : ℤ) = sbLoIv.lo := Int.toNat_of_nonneg (by omega)
  set absBnd := ScaledInterval.ceilDiv (xIv.hi * ivAbsHi abIv) (2 * (saLoIv.lo + sbLoIv.lo).toNat)
  have hcdf_bnd : |biquadCdfApprox c x - standardNormalCdf x| ≤ (absBnd : ℝ) / certScale := by
    have hden_pos' : 0 < 2 * (saLoIv.lo + sbLoIv.lo).toNat := by omega
    have hce := ScaledInterval.div_le_ceilDiv (a := xIv.hi * ivAbsHi abIv)
      (b := 2 * (saLoIv.lo + sbLoIv.lo).toNat) hden_pos'
    have hden_cast : ((2 * (saLoIv.lo + sbLoIv.lo).toNat : ℕ) : ℝ) =
        ((2 * (saLoIv.lo + sbLoIv.lo) : ℤ) : ℝ) := by
      exact_mod_cast congrArg (2 * ·) hdenSum_toNat
    calc
      |biquadCdfApprox c x - standardNormalCdf x|
          = (x / 2) * |Real.sqrt A - Real.sqrt B| := hcdf_err_eq
      _ ≤ ((xIv.hi : ℝ) / certScale / 2) *
            (((ivAbsHi abIv : ℝ) / certScale) /
              (((saLoIv.lo + sbLoIv.lo : ℤ) : ℝ) / certScale)) := by
            gcongr
            · exact div_nonneg (hx_pos.le.trans hx_mem.2) (by norm_num)
            · exact hx_mem.2
      _ = (((xIv.hi * ivAbsHi abIv : ℤ) : ℝ) /
            ((2 * (saLoIv.lo + sbLoIv.lo).toNat : ℕ) : ℝ)) / certScale := by
            rw [hden_cast]
            push_cast
            field_simp [hS.ne', hdenom_pos.ne']
      _ ≤ (absBnd : ℝ) / certScale := div_le_div_of_nonneg_right hce hS.le
  have hPhi_half := half_le_standardNormalCdf hx_pos.le
  refine ⟨?_, ?_, fun _ ↦ ?_⟩
  · exact hcdf_bnd.trans_lt (div_lt_div_of_pos_right (Int.cast_lt.mpr habs_int) hS)
  · calc
      |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x
          ≤ ((absBnd : ℝ) / certScale) / (1 / 2) :=
            div_le_div₀ ((abs_nonneg _).trans hcdf_bnd) hcdf_bnd (by norm_num) hPhi_half
      _ = ((2 * absBnd : ℤ) : ℝ) / certScale := by push_cast; ring
      _ < (tolRel : ℝ) / certScale := div_lt_div_of_pos_right (Int.cast_lt.mpr hrel_int) hS
  · have herf_rel_eq :
        |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
          TauCeti.Real.erf (x / Real.sqrt 2) = |Real.sqrt A - Real.sqrt B| / Real.sqrt B := by
      rw [herb_eq, herf_eq, ← mul_sub, abs_mul, abs_of_pos hx_pos,
        mul_div_mul_left _ _ hx_pos.ne']
    have hsb_pos_R : 0 < (sbLoIv.lo : ℝ) / certScale := div_pos (Int.cast_pos.mpr hsb_pos) hS
    have hden_erf_pos : 0 < sbLoIv.lo.toNat * (saLoIv.lo + sbLoIv.lo).toNat :=
      Nat.mul_pos (by omega) (by omega)
    have hce_erf := ScaledInterval.div_le_ceilDiv
      (a := ivAbsHi abIv * (certScale : ℤ) * (certScale : ℤ))
      (b := sbLoIv.lo.toNat * (saLoIv.lo + sbLoIv.lo).toNat) hden_erf_pos
    have hden_erf_cast : ((sbLoIv.lo.toNat * (saLoIv.lo + sbLoIv.lo).toNat : ℕ) : ℝ) =
        ((sbLoIv.lo * (saLoIv.lo + sbLoIv.lo) : ℤ) : ℝ) := by
      exact_mod_cast congrArg₂ (· * ·) hsbLo_toNat hdenSum_toNat
    have herf_not_le : ¬ tolErf ≤ 0 := by omega
    have herf_lt_int : ScaledInterval.ceilDiv
        (ivAbsHi abIv * (certScale : ℤ) * (certScale : ℤ))
        (sbLoIv.lo.toNat * (saLoIv.lo + sbLoIv.lo).toNat) < tolErf :=
      herf_int.resolve_left herf_not_le
    rw [herf_rel_eq]
    calc
      |Real.sqrt A - Real.sqrt B| / Real.sqrt B
          ≤ (((ivAbsHi abIv : ℝ) / certScale) /
              (((saLoIv.lo + sbLoIv.lo : ℤ) : ℝ) / certScale)) / ((sbLoIv.lo : ℝ) / certScale) :=
            div_le_div₀ ((abs_nonneg _).trans hdiff_sqrt) hdiff_sqrt hsb_pos_R hsb_le
      _ = (((ivAbsHi abIv * (certScale : ℤ) * (certScale : ℤ) : ℤ) : ℝ) /
            ((sbLoIv.lo.toNat * (saLoIv.lo + sbLoIv.lo).toNat : ℕ) : ℝ)) / certScale := by
            rw [hden_erf_cast]
            push_cast
            field_simp [hS.ne', hdenom_pos.ne', hsb_pos_R.ne']
      _ ≤ ((ScaledInterval.ceilDiv (ivAbsHi abIv * (certScale : ℤ) * (certScale : ℤ))
            (sbLoIv.lo.toNat * (saLoIv.lo + sbLoIv.lo).toNat) : ℤ) : ℝ) / certScale :=
            div_le_div_of_nonneg_right hce_erf hS.le
      _ < (tolErf : ℝ) / certScale := div_lt_div_of_pos_right (Int.cast_lt.mpr herf_lt_int) hS

/-- Soundness of `checkNearZero`: proves the requested tolerances for all
`x ∈ (0, sqrt(sMax / S)]`, and handles `x = 0` for the CDF bounds. -/
theorem checkNearZero_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {tolAbs tolRel tolErf sMax : ℤ} {N : ℕ}
    (hchk : checkNearZero cIv tolAbs tolRel tolErf sMax N = true)
    (htolAbs : 0 < tolAbs) (htolRel : 0 < tolRel) :
    ∀ {x : ℝ}, 0 ≤ x → x ^ 2 ≤ (sMax : ℝ) / certScale →
      |biquadCdfApprox c x - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
      |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x <
        (tolRel : ℝ) / certScale ∧
      (0 < x → 0 < tolErf →
        |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
          TauCeti.Real.erf (x / Real.sqrt 2) < (tolErf : ℝ) / certScale) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  simp only [checkNearZero, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hchk
  obtain ⟨⟨⟨hsMax_pos, hN_pos⟩, _⟩, hall⟩ := hchk
  intro x hx0 hx_sq
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · refine ⟨?_, ?_, fun h0 _ ↦ False.elim (lt_irrefl 0 h0)⟩
    · simp only [biquadCdfApprox_zero, standardNormalCdf_zero, sub_self, abs_zero]
      exact div_pos (Int.cast_pos.mpr htolAbs) hS
    · simp only [biquadCdfApprox_zero, standardNormalCdf_zero, sub_self, abs_zero, zero_div]
      exact div_pos (Int.cast_pos.mpr htolRel) hS
  · obtain ⟨k, hk, hlo, hhi⟩ := exists_subgrid_s hN_pos (sq_nonneg x) hx_sq
    have hstep := checkNearZeroStep_sound hc (hall k hk) hx_pos hlo hhi
    exact ⟨hstep.1, hstep.2.1, fun _ hte ↦ hstep.2.2 hte⟩

/-! ### Tail Checker (`[x₀, ∞)`) and Pointwise Separation Witness Checker -/

/-- Chernoff tail verifier on `[xPt / S, ∞)`. -/
def checkTail (cIv : CoeffsIv) (xPt tolAbs tolRel tolErf : ℤ) : Bool :=
  if 0 ≤ xPt then
    let xIv : ScaledInterval := ⟨xPt, xPt⟩
    let halfX2 := ivDivNat (xIv.sq certScale) 2
    let qHi : ℤ := ScaledInterval.ceilDiv (expNegIv halfX2).hi 2
    match biquadCdfIv cIv xIv with
    | none => false
    | some f0 =>
        let gap : ℤ := max qHi ((certScale : ℤ) - f0.lo)
        decide (0 < (certScale : ℤ) - 2 * qHi ∧
          gap < tolAbs ∧
          gap * (certScale : ℤ) < tolRel * ((certScale : ℤ) - qHi) ∧
          (tolErf ≤ 0 ∨ 2 * gap * (certScale : ℤ) < tolErf * ((certScale : ℤ) - 2 * qHi)))
  else false

/-- Soundness of `checkTail` on `[xPt / S, ∞)` via
`ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two`. -/
theorem checkTail_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {xPt tolAbs tolRel tolErf : ℤ}
    (hchk : checkTail cIv xPt tolAbs tolRel tolErf = true) :
    ∀ {x : ℝ}, (xPt : ℝ) / certScale ≤ x →
      |biquadCdfApprox c x - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
      |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x <
        (tolRel : ℝ) / certScale ∧
      (0 < tolErf →
        |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
          TauCeti.Real.erf (x / Real.sqrt 2) < (tolErf : ℝ) / certScale) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  intro x hx
  unfold checkTail at hchk
  dsimp only at hchk
  split_ifs at hchk with hx0
  set xIv : ScaledInterval := ⟨xPt, xPt⟩
  cases hf0 : biquadCdfIv cIv xIv with
  | none => simp [hf0] at hchk
  | some f0 =>
      simp only [hf0, decide_eq_true_eq] at hchk
      obtain ⟨hden2, hgap_abs, hgap_rel, hgap_erf⟩ := hchk
      set x0 : ℝ := (xPt : ℝ) / certScale
      have hx0_nn : 0 ≤ x0 := div_nonneg (Int.cast_nonneg hx0) hS.le
      have hx2 := ScaledInterval.mem_sq certScale_pos (I := xIv) (x := x0) ⟨le_rfl, le_rfl⟩
      have hhalfX2 := mem_ivDivNat (by norm_num : 0 < 2) hx2
      have hex := mem_expNegIv hhalfX2 (by positivity)
      set qHi : ℤ := ScaledInterval.ceilDiv (expNegIv (ivDivNat (xIv.sq certScale) 2)).hi 2
      have hq_mem : (1 / 2 : ℝ) * Real.exp (-x0 ^ 2 / 2) ≤ (qHi : ℝ) / certScale := by
        have hce := ScaledInterval.div_le_ceilDiv
          (a := (expNegIv (ivDivNat (xIv.sq certScale) 2)).hi) (b := 2) (by norm_num)
        have hex_le : Real.exp (-x0 ^ 2 / 2) ≤
            ((expNegIv (ivDivNat (xIv.sq certScale) 2)).hi : ℝ) / certScale := by
          simpa [show -x0 ^ 2 / 2 = -(x0 ^ 2 / 2) by ring] using hex.2
        calc
          (1 / 2 : ℝ) * Real.exp (-x0 ^ 2 / 2)
              ≤ (1 / 2 : ℝ) *
                  (((expNegIv (ivDivNat (xIv.sq certScale) 2)).hi : ℝ) / certScale) :=
                mul_le_mul_of_nonneg_left hex_le (by norm_num)
          _ = (((expNegIv (ivDivNat (xIv.sq certScale) 2)).hi : ℝ) / 2) / certScale := by ring
          _ ≤ (qHi : ℝ) / certScale := div_le_div_of_nonneg_right hce hS.le
      have hcher :=
        (ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hx0_nn).trans hq_mem
      rw [ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ← standardNormalCdf_def] at hcher
      have hPhi0_ge : 1 - (qHi : ℝ) / certScale ≤ standardNormalCdf x0 := by linarith
      have hf0_mem := mem_biquadCdfIv hc hf0 (x := x0) ⟨le_rfl, le_rfl⟩
      have hPhi_ge : 1 - (qHi : ℝ) / certScale ≤ standardNormalCdf x :=
        hPhi0_ge.trans
          ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hx)
      have hPhi_lt1 : standardNormalCdf x < 1 := standardNormalCdf_lt_one x
      have hf_ge : (f0.lo : ℝ) / certScale ≤ biquadCdfApprox c x :=
        hf0_mem.1.trans ((strictMonoOn_biquadCdfApprox_Ici c).monotoneOn hx0_nn
          (hx0_nn.trans hx) hx)
      have hf_lt1 : biquadCdfApprox c x < 1 := biquadCdfApprox_lt_one c x
      set gap : ℤ := max qHi ((certScale : ℤ) - f0.lo)
      have hgap_ge_q : (qHi : ℝ) / certScale ≤ (gap : ℝ) / certScale :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) hS.le
      have hgap_ge_f : 1 - (f0.lo : ℝ) / certScale ≤ (gap : ℝ) / certScale := by
        have h1 : (certScale : ℝ) - f0.lo ≤ gap := by exact_mod_cast le_max_right qHi _
        have hsub_eq :
            (1 : ℝ) - (f0.lo : ℝ) / certScale = ((certScale : ℝ) - f0.lo) / certScale := by
          field_simp [hS.ne']
        rw [hsub_eq]
        exact div_le_div_of_nonneg_right h1 hS.le
      have herr_le : |biquadCdfApprox c x - standardNormalCdf x| ≤ (gap : ℝ) / certScale := by
        rw [abs_le]
        constructor <;> linarith
      have hgap_nn : 0 ≤ (gap : ℝ) / certScale := (abs_nonneg _).trans herr_le
      have hden1_pos : (0 : ℝ) < ((certScale : ℤ) - qHi : ℤ) := by
        have hq1 : (1 / 2 : ℝ) * Real.exp (-x0 ^ 2 / 2) > 0 := by positivity
        have h2q : 2 * (qHi : ℝ) < certScale := by exact_mod_cast sub_pos.mp hden2
        have hq_nn : (0 : ℝ) ≤ qHi := by
          have : (0 : ℝ) < (qHi : ℝ) / certScale := hq1.trans_le hq_mem
          exact ((div_pos_iff_of_pos_right hS).mp this).le
        push_cast
        linarith
      have hden1_R : 0 < ((certScale : ℤ) - qHi : ℤ) / (certScale : ℝ) :=
        div_pos (by exact_mod_cast hden1_pos) hS
      have hPhi_ge_den :
          (((certScale : ℤ) - qHi : ℤ) : ℝ) / certScale ≤ standardNormalCdf x := by
        push_cast; rw [sub_div, div_self hS.ne']; exact hPhi_ge
      refine ⟨?_, ?_, fun htol_pos ↦ ?_⟩
      · exact herr_le.trans_lt (div_lt_div_of_pos_right (Int.cast_lt.mpr hgap_abs) hS)
      · have hdiv_le : |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x ≤
            ((gap : ℝ) / certScale) / ((((certScale : ℤ) - qHi : ℤ) : ℝ) / certScale) :=
          div_le_div₀ hgap_nn herr_le hden1_R hPhi_ge_den
        have hlt : ((gap : ℝ) / certScale) / ((((certScale : ℤ) - qHi : ℤ) : ℝ) / certScale) <
            (tolRel : ℝ) / certScale := by
          have h1 : (0 : ℝ) < ((certScale : ℤ) - qHi : ℤ) := by exact_mod_cast hden1_pos
          rw [div_div_div_cancel_right₀ hS.ne', div_lt_div_iff₀ h1 hS]
          exact_mod_cast hgap_rel
        exact hdiv_le.trans_lt hlt
      · have htol_not : ¬ tolErf ≤ 0 := not_le.mpr htol_pos
        have herf_int := hgap_erf.resolve_left htol_not
        have herf_eq : TauCeti.Real.erf (x / Real.sqrt 2) = 2 * standardNormalCdf x - 1 := by
          rw [standardNormalCdf_eq_erf]; ring
        have hbiquad_eq : biquadErfApprox c x = 2 * biquadCdfApprox c x - 1 := by
          rw [biquadCdfApprox_eq_erf]; ring
        have hnum_eq : |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| =
            2 * |biquadCdfApprox c x - standardNormalCdf x| := by
          rw [herf_eq, hbiquad_eq,
            show 2 * biquadCdfApprox c x - 1 - (2 * standardNormalCdf x - 1) =
              2 * (biquadCdfApprox c x - standardNormalCdf x) by ring,
            abs_mul, abs_of_pos two_pos]
        have hden2_pos_R : 0 < ((certScale : ℤ) - 2 * qHi : ℤ) / (certScale : ℝ) :=
          div_pos (by exact_mod_cast hden2) hS
        have hden2_ge : (((certScale : ℤ) - 2 * qHi : ℤ) : ℝ) / certScale ≤
            TauCeti.Real.erf (x / Real.sqrt 2) := by
          rw [herf_eq]
          push_cast
          rw [sub_div, mul_div_assoc, div_self hS.ne']
          linarith
        rw [hnum_eq]
        have hdiv_le : (2 * |biquadCdfApprox c x - standardNormalCdf x|) /
              TauCeti.Real.erf (x / Real.sqrt 2) ≤
            (2 * ((gap : ℝ) / certScale)) /
              ((((certScale : ℤ) - 2 * qHi : ℤ) : ℝ) / certScale) :=
          div_le_div₀ (mul_nonneg two_pos.le hgap_nn)
            (mul_le_mul_of_nonneg_left herr_le two_pos.le) hden2_pos_R hden2_ge
        have hlt : (2 * ((gap : ℝ) / certScale)) /
              ((((certScale : ℤ) - 2 * qHi : ℤ) : ℝ) / certScale) <
            (tolErf : ℝ) / certScale := by
          have h1 : (0 : ℝ) < ((certScale : ℤ) - 2 * qHi : ℤ) := by exact_mod_cast hden2
          rw [show (2 * ((gap : ℝ) / certScale)) /
                ((((certScale : ℤ) - 2 * qHi : ℤ) : ℝ) / certScale) =
              (2 * (gap : ℝ)) / (((certScale : ℤ) - 2 * qHi : ℤ) : ℝ) by
              field_simp [hS.ne', h1.ne'],
            div_lt_div_iff₀ h1 hS]
          exact_mod_cast herf_int
        exact hdiv_le.trans_lt hlt

/-- Pointwise separation verifier proving
`(lb : ℝ) / certScale < |biquadCdfApprox c x - standardNormalCdf x|` for all `x ∈ xIv`. -/
def checkPointGap (cIv : CoeffsIv) (m : ℕ) (xIv : ScaledInterval) (lb : ℤ) : Bool :=
  if 0 ≤ xIv.lo ∧ xIv.lo ≤ xIv.hi then
    match biquadCdfIv cIv xIv with
    | none => false
    | some fIv =>
        let pIv := stdCdfTaylorIv m xIv
        let diff := fIv.sub pIv
        decide (diff.hi < -lb ∨ lb < diff.lo)
  else false

/-- Soundness of `checkPointGap`. -/
theorem checkPointGap_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {m : ℕ} {xIv : ScaledInterval} {lb : ℤ}
    (hchk : checkPointGap cIv m xIv lb = true) {x : ℝ} (hx : xIv.mem certScale x) :
    (lb : ℝ) / certScale < |biquadCdfApprox c x - standardNormalCdf x| := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  unfold checkPointGap at hchk
  dsimp only at hchk
  split_ifs at hchk with hx0
  cases hf : biquadCdfIv cIv xIv with
  | none => simp [hf] at hchk
  | some fIv =>
      simp only [hf, decide_eq_true_eq] at hchk
      have hf_mem := mem_biquadCdfIv hc hf hx
      have hp_mem := mem_stdCdfTaylorIv m hx0.1 hx0.2 hx
      have hdiff_mem := ScaledInterval.mem_sub hf_mem hp_mem
      rcases hchk with hlt | hgt
      · have h1 : biquadCdfApprox c x - standardNormalCdf x < -((lb : ℝ) / certScale) := by
          have h2 : ((fIv.sub (stdCdfTaylorIv m xIv)).hi : ℝ) / certScale <
              (-lb : ℝ) / certScale := div_lt_div_of_pos_right (by exact_mod_cast hlt) hS
          rw [neg_div] at h2
          exact hdiff_mem.2.trans_lt h2
        exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      · have h1 : (lb : ℝ) / certScale < biquadCdfApprox c x - standardNormalCdf x := by
          have h2 : (lb : ℝ) / certScale <
              ((fIv.sub (stdCdfTaylorIv m xIv)).lo : ℝ) / certScale :=
            div_lt_div_of_pos_right (by exact_mod_cast hgt) hS
          exact h2.trans_le hdiff_mem.1
        exact h1.trans_le (le_abs_self _)

private lemma pointGap_abs_ge {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) (m : ℕ) {xIv fIv : ScaledInterval}
    (hx0 : 0 ≤ xIv.lo ∧ xIv.lo ≤ xIv.hi) (hf : biquadCdfIv cIv xIv = some fIv)
    {x : ℝ} (hx : xIv.mem certScale x)
    (hsign : (fIv.sub (stdCdfTaylorIv m xIv)).hi < 0 ∨ 0 < (fIv.sub (stdCdfTaylorIv m xIv)).lo) :
    ((if (fIv.sub (stdCdfTaylorIv m xIv)).hi < 0 then -(fIv.sub (stdCdfTaylorIv m xIv)).hi
        else (fIv.sub (stdCdfTaylorIv m xIv)).lo : ℤ) : ℝ) / certScale ≤
        |biquadCdfApprox c x - standardNormalCdf x| ∧
      (stdCdfTaylorIv m xIv).mem certScale (standardNormalCdf x) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  have hf_mem := mem_biquadCdfIv hc hf hx
  have hp_mem := mem_stdCdfTaylorIv m hx0.1 hx0.2 hx
  have hdiff_mem := ScaledInterval.mem_sub hf_mem hp_mem
  refine ⟨?_, hp_mem⟩
  split_ifs with hneg
  · have h1 : -((fIv.sub (stdCdfTaylorIv m xIv)).hi : ℝ) / certScale ≤
        -(biquadCdfApprox c x - standardNormalCdf x) := by
      have h2 := hdiff_mem.2
      rw [neg_div]
      linarith
    push_cast
    exact h1.trans (neg_le_abs _)
  · have hpos : 0 < (fIv.sub (stdCdfTaylorIv m xIv)).lo := hsign.resolve_left hneg
    exact hdiff_mem.1.trans (le_abs_self _)

/-- Pointwise CDF-relative separation verifier proving
`(lb : ℝ) / certScale < |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x`
for all `x ∈ xIv`. -/
def checkRelPointGap (cIv : CoeffsIv) (m : ℕ) (xIv : ScaledInterval) (lb : ℤ) : Bool :=
  if 0 ≤ xIv.lo ∧ xIv.lo ≤ xIv.hi then
    match biquadCdfIv cIv xIv with
    | none => false
    | some fIv =>
        let pIv := stdCdfTaylorIv m xIv
        let diff := fIv.sub pIv
        let absLo : ℤ := if diff.hi < 0 then -diff.hi else diff.lo
        decide (0 < pIv.hi ∧ (diff.hi < 0 ∨ 0 < diff.lo) ∧ lb * pIv.hi < absLo * (certScale : ℤ))
  else false

/-- Soundness of `checkRelPointGap`. -/
theorem checkRelPointGap_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {m : ℕ} {xIv : ScaledInterval} {lb : ℤ}
    (hchk : checkRelPointGap cIv m xIv lb = true) {x : ℝ} (hx : xIv.mem certScale x) :
    (lb : ℝ) / certScale < |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  unfold checkRelPointGap at hchk
  dsimp only at hchk
  split_ifs at hchk with hx0
  cases hf : biquadCdfIv cIv xIv with
  | none => simp [hf] at hchk
  | some fIv =>
      simp only [hf, decide_eq_true_eq] at hchk
      obtain ⟨hpHi_pos, hsign, hlt_int⟩ := hchk
      obtain ⟨habs_ge, hp_mem⟩ := pointGap_abs_ge hc m hx0 hf hx hsign
      set absLo : ℤ :=
        if (fIv.sub (stdCdfTaylorIv m xIv)).hi < 0 then -(fIv.sub (stdCdfTaylorIv m xIv)).hi
        else (fIv.sub (stdCdfTaylorIv m xIv)).lo
      have hPhi_pos : 0 < standardNormalCdf x := standardNormalCdf_pos x
      have hpHi_pos_R : (0 : ℝ) < ((stdCdfTaylorIv m xIv).hi : ℝ) / certScale :=
        div_pos (Int.cast_pos.mpr hpHi_pos) hS
      have hratio_lt :
          (lb : ℝ) / certScale <
            ((absLo : ℝ) / certScale) / (((stdCdfTaylorIv m xIv).hi : ℝ) / certScale) := by
        rw [div_div_div_cancel_right₀ hS.ne', div_lt_div_iff₀ hS (Int.cast_pos.mpr hpHi_pos)]
        exact_mod_cast hlt_int
      have hratio_le :
          ((absLo : ℝ) / certScale) / (((stdCdfTaylorIv m xIv).hi : ℝ) / certScale) ≤
            |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x :=
        div_le_div₀ (abs_nonneg _) habs_ge hPhi_pos hp_mem.2
      exact hratio_lt.trans_le hratio_le

/-- Pointwise `erf`-relative separation verifier proving
`(lb : ℝ) / certScale < |biquadErfApprox c x - erf (x / √2)| / erf (x / √2)` for all `x ∈ xIv`. -/
def checkErfRelPointGap (cIv : CoeffsIv) (m : ℕ) (xIv : ScaledInterval) (lb : ℤ) : Bool :=
  if 0 < xIv.lo ∧ xIv.lo ≤ xIv.hi then
    match biquadCdfIv cIv xIv with
    | none => false
    | some fIv =>
        let pIv := stdCdfTaylorIv m xIv
        let diff := fIv.sub pIv
        let absLo : ℤ := if diff.hi < 0 then -diff.hi else diff.lo
        decide ((certScale : ℤ) < 2 * pIv.hi ∧ (diff.hi < 0 ∨ 0 < diff.lo) ∧
          lb * (2 * pIv.hi - certScale) < 2 * absLo * (certScale : ℤ))
  else false

/-- Soundness of `checkErfRelPointGap`. -/
theorem checkErfRelPointGap_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {m : ℕ} {xIv : ScaledInterval} {lb : ℤ}
    (hchk : checkErfRelPointGap cIv m xIv lb = true) {x : ℝ} (hx : xIv.mem certScale x) :
    (lb : ℝ) / certScale <
      |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
        TauCeti.Real.erf (x / Real.sqrt 2) := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  unfold checkErfRelPointGap at hchk
  dsimp only at hchk
  split_ifs at hchk with hx0
  cases hf : biquadCdfIv cIv xIv with
  | none => simp [hf] at hchk
  | some fIv =>
      simp only [hf, decide_eq_true_eq] at hchk
      obtain ⟨h2p_gt, hsign, hlt_int⟩ := hchk
      obtain ⟨habs_ge, hp_mem⟩ := pointGap_abs_ge hc m ⟨hx0.1.le, hx0.2⟩ hf hx hsign
      set pIv := stdCdfTaylorIv m xIv
      set absLo : ℤ :=
        if (fIv.sub pIv).hi < 0 then -(fIv.sub pIv).hi else (fIv.sub pIv).lo
      have hx_pos : 0 < x := (div_pos (Int.cast_pos.mpr hx0.1) hS).trans_le hx.1
      have herf_eq : TauCeti.Real.erf (x / Real.sqrt 2) = 2 * standardNormalCdf x - 1 := by
        rw [standardNormalCdf_eq_erf]; ring
      have hbiquad_eq : biquadErfApprox c x = 2 * biquadCdfApprox c x - 1 := by
        rw [biquadCdfApprox_eq_erf]; ring
      have hnum_eq : |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| =
          2 * |biquadCdfApprox c x - standardNormalCdf x| := by
        rw [herf_eq, hbiquad_eq,
          show 2 * biquadCdfApprox c x - 1 - (2 * standardNormalCdf x - 1) =
            2 * (biquadCdfApprox c x - standardNormalCdf x) by ring,
          abs_mul, abs_of_pos two_pos]
      have herf_pos : 0 < TauCeti.Real.erf (x / Real.sqrt 2) := by
        rw [herf_eq]
        have hgt : 1 / 2 < standardNormalCdf x := by
          rw [← standardNormalCdf_zero]
          exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hx_pos
        linarith
      have hden_le : TauCeti.Real.erf (x / Real.sqrt 2) ≤
          ((2 * pIv.hi - certScale : ℤ) : ℝ) / certScale := by
        rw [herf_eq]
        push_cast
        rw [sub_div, mul_div_assoc, div_self hS.ne']
        linarith [hp_mem.2]
      have hden_pos_int : (0 : ℝ) < ((2 * pIv.hi - certScale : ℤ) : ℝ) := by
        exact_mod_cast (sub_pos.mpr h2p_gt)
      have hratio_lt :
          (lb : ℝ) / certScale <
            (2 * ((absLo : ℝ) / certScale)) /
              (((2 * pIv.hi - certScale : ℤ) : ℝ) / certScale) := by
        rw [show (2 * ((absLo : ℝ) / certScale)) /
              (((2 * pIv.hi - certScale : ℤ) : ℝ) / certScale) =
            (2 * (absLo : ℝ)) / ((2 * pIv.hi - certScale : ℤ) : ℝ) by
            field_simp [hS.ne', hden_pos_int.ne'],
          div_lt_div_iff₀ hS hden_pos_int]
        exact_mod_cast hlt_int
      have hratio_le :
          (2 * ((absLo : ℝ) / certScale)) /
              (((2 * pIv.hi - certScale : ℤ) : ℝ) / certScale) ≤
            |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
              TauCeti.Real.erf (x / Real.sqrt 2) := by
        rw [hnum_eq]
        exact div_le_div₀ (mul_nonneg two_pos.le (abs_nonneg _))
          (mul_le_mul_of_nonneg_left habs_ge two_pos.le) herf_pos hden_le
      exact hratio_lt.trans_le hratio_le

/-- Direct trivial bound `1 - Φ(x) < tolAbs / S` and `(1 - Φ(x)) / Φ(x) < tolRel / S`
on `[xPt / S, ∞)`. -/
def checkTrivialOneTail (xPt tolAbs tolRel : ℤ) : Bool :=
  if 0 ≤ xPt then
    let xIv : ScaledInterval := ⟨xPt, xPt⟩
    let halfX2 := ivDivNat (xIv.sq certScale) 2
    let qHi : ℤ := ScaledInterval.ceilDiv (expNegIv halfX2).hi 2
    decide (0 < (certScale : ℤ) - qHi ∧ qHi < tolAbs ∧
      qHi * (certScale : ℤ) < tolRel * ((certScale : ℤ) - qHi))
  else false

/-- Soundness of `checkTrivialOneTail`. -/
theorem checkTrivialOneTail_sound {xPt tolAbs tolRel : ℤ}
    (hchk : checkTrivialOneTail xPt tolAbs tolRel = true) :
    ∀ {x : ℝ}, (xPt : ℝ) / certScale ≤ x →
      |1 - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
      |1 - standardNormalCdf x| / standardNormalCdf x < (tolRel : ℝ) / certScale := by
  have hS : (0 : ℝ) < certScale := Nat.cast_pos.mpr certScale_pos
  intro x hx
  unfold checkTrivialOneTail at hchk
  dsimp only at hchk
  split_ifs at hchk with hx0
  simp only [decide_eq_true_eq] at hchk
  obtain ⟨hden, hq_abs, hq_rel⟩ := hchk
  set xIv : ScaledInterval := ⟨xPt, xPt⟩
  set qHi : ℤ := ScaledInterval.ceilDiv (expNegIv (ivDivNat (xIv.sq certScale) 2)).hi 2
  set x0 : ℝ := (xPt : ℝ) / certScale
  have hx0_nn : 0 ≤ x0 := div_nonneg (Int.cast_nonneg hx0) hS.le
  have hcher := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hx0_nn
  have hx2 := ScaledInterval.mem_sq certScale_pos (I := xIv) (x := x0) ⟨le_rfl, le_rfl⟩
  have hhalfX2 := mem_ivDivNat (by norm_num : 0 < 2) hx2
  have hex := mem_expNegIv hhalfX2 (by positivity)
  have hq_mem : (1 / 2 : ℝ) * Real.exp (-x0 ^ 2 / 2) ≤ (qHi : ℝ) / certScale := by
    have hce := ScaledInterval.div_le_ceilDiv
      (a := (expNegIv (ivDivNat (xIv.sq certScale) 2)).hi) (b := 2) (by norm_num)
    have hex_le : Real.exp (-x0 ^ 2 / 2) ≤
        ((expNegIv (ivDivNat (xIv.sq certScale) 2)).hi : ℝ) / certScale := by
      simpa [show -x0 ^ 2 / 2 = -(x0 ^ 2 / 2) by ring] using hex.2
    calc
      (1 / 2 : ℝ) * Real.exp (-x0 ^ 2 / 2)
          ≤ (1 / 2 : ℝ) * (((expNegIv (ivDivNat (xIv.sq certScale) 2)).hi : ℝ) / certScale) :=
            mul_le_mul_of_nonneg_left hex_le (by norm_num)
      _ = (((expNegIv (ivDivNat (xIv.sq certScale) 2)).hi : ℝ) / 2) / certScale := by ring
      _ ≤ (qHi : ℝ) / certScale := div_le_div_of_nonneg_right hce hS.le
  have hQ0 : 1 - standardNormalCdf x0 ≤ (qHi : ℝ) / certScale := by
    have h1 := hcher.trans hq_mem
    rwa [ProbabilityTheory.gaussianQ_eq_one_sub_cdf, ← standardNormalCdf_def] at h1
  have hmono : standardNormalCdf x0 ≤ standardNormalCdf x :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hx
  have hPhi_lt1 : standardNormalCdf x < 1 := standardNormalCdf_lt_one x
  have hsub_nn : 0 ≤ 1 - standardNormalCdf x := by linarith
  have hsub_le : 1 - standardNormalCdf x ≤ (qHi : ℝ) / certScale := by linarith
  have habs_le : |1 - standardNormalCdf x| ≤ (qHi : ℝ) / certScale := by
    rwa [abs_of_nonneg hsub_nn]
  have hden_pos : 0 < ((certScale : ℤ) - qHi : ℤ) / (certScale : ℝ) :=
    div_pos (by exact_mod_cast hden) hS
  have hPhi_ge : (((certScale : ℤ) - qHi : ℤ) : ℝ) / certScale ≤ standardNormalCdf x := by
    push_cast; rw [sub_div, div_self hS.ne']; linarith
  constructor
  · exact habs_le.trans_lt (div_lt_div_of_pos_right (Int.cast_lt.mpr hq_abs) hS)
  · have hdiv_le : |1 - standardNormalCdf x| / standardNormalCdf x ≤
        ((qHi : ℝ) / certScale) / ((((certScale : ℤ) - qHi : ℤ) : ℝ) / certScale) :=
      div_le_div₀ ((abs_nonneg _).trans habs_le) habs_le hden_pos hPhi_ge
    have hlt : ((qHi : ℝ) / certScale) / ((((certScale : ℤ) - qHi : ℤ) : ℝ) / certScale) <
        (tolRel : ℝ) / certScale := by
      have h1 : (0 : ℝ) < ((certScale : ℤ) - qHi : ℤ) := by exact_mod_cast hden
      rw [div_div_div_cancel_right₀ hS.ne', div_lt_div_iff₀ h1 hS]
      exact_mod_cast hq_rel
    exact hdiv_le.trans_lt hlt

end Papers.arxiv_1211_6403

end
