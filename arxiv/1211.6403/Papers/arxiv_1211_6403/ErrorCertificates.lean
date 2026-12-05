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
import Papers.arxiv_1211_6403.BoundaryCertificates

/-!
# Certified Interval Proofs of Uniform Error Bounds and Separation Witnesses

Discharges concrete kernel-checked interval certificates for all five biquadratic approximations in
`arXiv:1211.6403` across `[0, ∞)` (near-zero Taylor cancellation, two-stage Hermite-quadrature
second-derivative chord trees, and Chernoff tails), together with the `x ≥ 7` trivial tail bound
and pointwise strict separation witnesses.

## Main declarations

- `Papers.arxiv_1211_6403.phiSimple_cert_bounds`: global uniform error bounds on `[0, ∞)` for
  `phiSimple` (`< 4.00e-5` abs, `< 4.53e-5` CDF-rel, `< 1.79e-4` `erf`-rel on `(0, ∞)`).
- `Papers.arxiv_1211_6403.phi735_cert_bounds`: global uniform error bounds on `[0, ∞)` for
  `phi735` and `erf147` (`< 6.21e-5` abs, `< 6.30e-5` CDF-rel, `< 1.28e-4` `erf`-rel on `(0, ∞)`).
- `Papers.arxiv_1211_6403.phi127_cert_bounds`: global uniform error bounds on `[0, ∞)` for
  `phi127` (`< 1.14e-5` abs, `< 1.78e-5` CDF-rel).
- `Papers.arxiv_1211_6403.trivial_one_tail_cert`: certified error bounds `< 10⁻⁸` (and hence
  `< 4.00e-5` abs, `< 4.53e-5` rel) for `1` approximating `Φ(x)` on `[7, ∞)`.
- `Papers.arxiv_1211_6403.phiSimple_point_abs_23098`,
  `Papers.arxiv_1211_6403.phiSimple_point_rel_11566`,
  `Papers.arxiv_1211_6403.phi735_point_abs_22050`,
  `Papers.arxiv_1211_6403.phi735_point_rel_21963`,
  `Papers.arxiv_1211_6403.phiSimple_point_erfRel_007`:
  pointwise strict separation witnesses at `x = 2.3098`, `1.1566`, `2.2050`, `2.1963`, and `0.07`.

## Source correspondence

From `WiniArxSecondSent.tex` (`arXiv:1211.6403`):
- `\label{eq:Wini1.2735457}`: `phi127_cert_bounds`.
- `\label{eq:Wini735}`, `\label{eq:Wini147}`: `phi735_cert_bounds`.
- `\label{eq:ourPhiSimple}`, `erfSimple`, and `x ≥ 7` tail remark (lines 155–192):
  `phiSimple_cert_bounds`, `trivial_one_tail_cert`, pointwise gap theorems.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1211_6403

open Real

private def coeffsPhiSimpleIv : CoeffsIv :=
  ⟨⟨170000000000, 170000000000⟩, ⟨10000000000, 10000000000⟩, ⟨266940000000, 266940000000⟩,
    ⟨20000000000, 20000000000⟩, ⟨0, 0⟩⟩

private def coeffsPhi735Iv : CoeffsIv :=
  ⟨fourDivPiIv, ⟨735000000, 735000000⟩, ⟨20000000000, 20000000000⟩,
    ⟨1470000000, 1470000000⟩, ⟨0, 0⟩⟩

private def coeffsPhi127Iv : CoeffsIv :=
  ⟨⟨12735457000, 12735457000⟩, ⟨743968000, 743968000⟩, ⟨20000000000, 20000000000⟩,
    ⟨1480931000, 1480931000⟩, ⟨2580000, 2580000⟩⟩

private lemma coeffsPhiSimpleIv_encloses : coeffsPhiSimpleIv.Encloses coeffsPhiSimple := by
  rw [CoeffsIv.encloses_iff, coeffsPhiSimpleIv, coeffsPhiSimple_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [ScaledInterval.mem_mk, certScale_eq]; constructor <;> norm_num

private lemma coeffsPhi735Iv_encloses : coeffsPhi735Iv.Encloses coeffsPhi735 := by
  rw [CoeffsIv.encloses_iff, coeffsPhi735Iv, coeffsPhi735_def]
  refine ⟨mem_fourDivPiIv, ?_, ?_, ?_, ?_⟩ <;>
    · rw [ScaledInterval.mem_mk, certScale_eq]; constructor <;> norm_num

private lemma coeffsPhi127Iv_encloses : coeffsPhi127Iv.Encloses coeffsPhi127 := by
  rw [CoeffsIv.encloses_iff, coeffsPhi127Iv, coeffsPhi127_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [ScaledInterval.mem_mk, certScale_eq]; constructor <;> norm_num

private lemma cert_interval_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {tolAbs tolRel tolErf a b : ℤ} {m : ℕ} {s : CertShape}
    (ha : 0 ≤ a)
    (hchk : (checkCertShape cIv tolAbs tolRel tolErf a b s
      (stdCdfTaylorIv m ⟨a, a⟩)).isSome = true) :
    ∀ x ∈ Set.Icc ((a : ℝ) / certScale) ((b : ℝ) / certScale),
      |biquadCdfApprox c x - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
      |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x <
        (tolRel : ℝ) / certScale ∧
      (0 < tolErf →
        |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
          TauCeti.Real.erf (x / Real.sqrt 2) < (tolErf : ℝ) / certScale) := by
  have hphi : (stdCdfTaylorIv m ⟨a, a⟩).mem certScale (standardNormalCdf ((a : ℝ) / certScale)) :=
    mem_stdCdfTaylorIv m ha le_rfl ⟨le_rfl, le_rfl⟩
  cases h : checkCertShape cIv tolAbs tolRel tolErf a b s (stdCdfTaylorIv m ⟨a, a⟩) with
  | none => simp [h] at hchk
  | some _ => exact (checkCertShape_sound hc h hphi).2

private lemma uniform_curve_cert_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {tolAbs tolRel tolErf sMax : ℤ} {N : ℕ}
    {a0 a1 a2 : ℤ} {m0 m1 : ℕ} {s0 s1 : CertShape}
    (htolAbs : 0 < tolAbs) (htolRel : 0 < tolRel)
    (ha0_nn : 0 ≤ a0) (ha01 : a0 ≤ a1)
    (hsq_le : ((a0 : ℝ) / certScale) ^ 2 ≤ (sMax : ℝ) / certScale)
    (hnz : checkNearZero cIv tolAbs tolRel tolErf sMax N = true)
    (hc0 : (checkCertShape cIv tolAbs tolRel tolErf a0 a1 s0
      (stdCdfTaylorIv m0 ⟨a0, a0⟩)).isSome = true)
    (hc1 : (checkCertShape cIv tolAbs tolRel tolErf a1 a2 s1
      (stdCdfTaylorIv m1 ⟨a1, a1⟩)).isSome = true)
    (htail : checkTail cIv a2 tolAbs tolRel tolErf = true) :
    ∀ {x : ℝ}, 0 ≤ x →
      |biquadCdfApprox c x - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
      |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x <
        (tolRel : ℝ) / certScale ∧
      (0 < x → 0 < tolErf →
        |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
          TauCeti.Real.erf (x / Real.sqrt 2) < (tolErf : ℝ) / certScale) := by
  have hc0_bnd := cert_interval_sound hc ha0_nn hc0
  have hc1_bnd := cert_interval_sound hc (ha0_nn.trans ha01) hc1
  intro x hx0
  rcases le_or_gt x ((a0 : ℝ) / certScale) with hx_le0 | hx_gt0
  · have hx_sq : x ^ 2 ≤ (sMax : ℝ) / certScale :=
      (sq_le_sq' (by linarith) hx_le0).trans hsq_le
    exact checkNearZero_sound hc hnz htolAbs htolRel hx0 hx_sq
  · rcases le_or_gt x ((a1 : ℝ) / certScale) with hx_le1 | hx_gt1
    · have h := hc0_bnd x ⟨hx_gt0.le, hx_le1⟩
      exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩
    · rcases le_or_gt x ((a2 : ℝ) / certScale) with hx_le2 | hx_gt2
      · have h := hc1_bnd x ⟨hx_gt1.le, hx_le2⟩
        exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩
      · have h := checkTail_sound hc htail hx_gt2.le
        exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩

private lemma uniform_curve_cert3_sound {cIv : CoeffsIv} {c : BiquadCoeffs} [IsAdmissibleBiquad c]
    (hc : cIv.Encloses c) {tolAbs tolRel tolErf sMax : ℤ} {N : ℕ}
    {a0 a1 a2 a3 : ℤ} {m0 m1 m2 : ℕ} {s0 s1 s2 : CertShape}
    (htolAbs : 0 < tolAbs) (htolRel : 0 < tolRel)
    (ha0_nn : 0 ≤ a0) (ha01 : a0 ≤ a1) (ha12 : a1 ≤ a2)
    (hsq_le : ((a0 : ℝ) / certScale) ^ 2 ≤ (sMax : ℝ) / certScale)
    (hnz : checkNearZero cIv tolAbs tolRel tolErf sMax N = true)
    (hc0 : (checkCertShape cIv tolAbs tolRel tolErf a0 a1 s0
      (stdCdfTaylorIv m0 ⟨a0, a0⟩)).isSome = true)
    (hc1 : (checkCertShape cIv tolAbs tolRel tolErf a1 a2 s1
      (stdCdfTaylorIv m1 ⟨a1, a1⟩)).isSome = true)
    (hc2 : (checkCertShape cIv tolAbs tolRel tolErf a2 a3 s2
      (stdCdfTaylorIv m2 ⟨a2, a2⟩)).isSome = true)
    (htail : checkTail cIv a3 tolAbs tolRel tolErf = true) :
    ∀ {x : ℝ}, 0 ≤ x →
      |biquadCdfApprox c x - standardNormalCdf x| < (tolAbs : ℝ) / certScale ∧
      |biquadCdfApprox c x - standardNormalCdf x| / standardNormalCdf x <
        (tolRel : ℝ) / certScale ∧
      (0 < x → 0 < tolErf →
        |biquadErfApprox c x - TauCeti.Real.erf (x / Real.sqrt 2)| /
          TauCeti.Real.erf (x / Real.sqrt 2) < (tolErf : ℝ) / certScale) := by
  have ha1_nn : 0 ≤ a1 := ha0_nn.trans ha01
  have hc0_bnd := cert_interval_sound hc ha0_nn hc0
  have hc1_bnd := cert_interval_sound hc ha1_nn hc1
  have hc2_bnd := cert_interval_sound hc (ha1_nn.trans ha12) hc2
  intro x hx0
  rcases le_or_gt x ((a0 : ℝ) / certScale) with hx_le0 | hx_gt0
  · have hx_sq : x ^ 2 ≤ (sMax : ℝ) / certScale :=
      (sq_le_sq' (by linarith) hx_le0).trans hsq_le
    exact checkNearZero_sound hc hnz htolAbs htolRel hx0 hx_sq
  · rcases le_or_gt x ((a1 : ℝ) / certScale) with hx_le1 | hx_gt1
    · have h := hc0_bnd x ⟨hx_gt0.le, hx_le1⟩
      exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩
    · rcases le_or_gt x ((a2 : ℝ) / certScale) with hx_le2 | hx_gt2
      · have h := hc1_bnd x ⟨hx_gt1.le, hx_le2⟩
        exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩
      · rcases le_or_gt x ((a3 : ℝ) / certScale) with hx_le3 | hx_gt3
        · have h := hc2_bnd x ⟨hx_gt2.le, hx_le3⟩
          exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩
        · have h := checkTail_sound hc htail hx_gt3.le
          exact ⟨h.1, h.2.1, fun _ ↦ h.2.2⟩

private def phiSimpleShape0 : CertShape :=
  .split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf)))
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf))))
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf))))
          (.split
            (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf))))
        (.split
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) .leaf))
          (.split (.split .leaf .leaf) (.split .leaf .leaf))))
      (.split
        (.split
          (.split (.split .leaf .leaf) (.split .leaf .leaf))
          (.split (.split .leaf .leaf) (.split .leaf .leaf)))
        (.split
          (.split (.split .leaf .leaf) (.split .leaf .leaf))
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf))))))
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split .leaf (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf)))
            (.split
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))))
              (.split
                (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) .leaf))))
          (.split
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf))))
        (.split
          (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))
          (.split (.split .leaf .leaf) (.split .leaf .leaf))))
      (.split
        (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))
        (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))))

private def phiSimpleShape1 : CertShape :=
  .split
    (.split
      (.split
        (.split
          (.split
            (.split .leaf (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))
          (.split
            (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))
            (.split
              (.split
                (.split .leaf (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf)))
              (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf)))))
        (.split
          (.split
            (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))
          (.split (.split .leaf .leaf) (.split .leaf .leaf))))
      (.split
        (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))
        (.split (.split .leaf .leaf) (.split .leaf .leaf))))
    (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))

private def phi735Shape0 : CertShape :=
  .split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf)))
            (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf))))
        (.split
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))))
      (.split
        (.split
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split
              (.split .leaf (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf)))))
        (.split
          (.split
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf))))
            (.split
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf)))
              (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))
          (.split
            (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf))))))
    (.split
      (.split
        (.split
          (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))
          (.split (.split .leaf .leaf) (.split .leaf .leaf)))
        (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf)))
      (.split
        (.split (.split .leaf .leaf) (.split .leaf .leaf))
        (.split
          (.split (.split .leaf .leaf) (.split .leaf .leaf))
          (.split (.split .leaf .leaf) (.split .leaf .leaf)))))

private def phi735Shape1 : CertShape :=
  .split
    (.split
      (.split
        (.split
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf))))
          (.split
            (.split
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf)))
            (.split (.split .leaf .leaf) (.split .leaf .leaf))))
        (.split
          (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))
          (.split (.split .leaf .leaf) (.split .leaf .leaf))))
      (.split
        (.split (.split .leaf .leaf) (.split .leaf .leaf))
        (.split (.split .leaf .leaf) .leaf)))
    (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))

private def phi127Shape0a : CertShape :=
  .split
    (.split
      (.split
        (.split (.split .leaf .leaf) (.split .leaf .leaf))
        (.split (.split .leaf .leaf) (.split .leaf .leaf)))
      (.split
        (.split (.split .leaf .leaf) (.split .leaf .leaf))
        (.split (.split .leaf .leaf) (.split .leaf .leaf))))
    (.split
      (.split
        (.split (.split .leaf .leaf) (.split .leaf .leaf))
        (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf))))
      (.split
        (.split
          (.split (.split .leaf .leaf) (.split .leaf .leaf))
          (.split (.split .leaf .leaf) (.split .leaf .leaf)))
        (.split
          (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))))))

private def phi127Shape0b : CertShape :=
  .split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf)))
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf))))
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf))))
          (.split
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf)))
            (.split (.split (.split .leaf .leaf) .leaf) (.split .leaf .leaf))))
        (.split
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))
          (.split (.split .leaf .leaf) (.split .leaf .leaf))))
      (.split
        (.split
          (.split (.split .leaf .leaf) (.split .leaf .leaf))
          (.split (.split .leaf .leaf) (.split .leaf .leaf)))
        (.split (.split .leaf .leaf) (.split .leaf .leaf))))
    (.split
      (.split
        (.split (.split .leaf .leaf) (.split .leaf .leaf))
        (.split (.split .leaf .leaf) (.split .leaf .leaf)))
      (.split
        (.split (.split .leaf .leaf) (.split .leaf .leaf))
        (.split (.split .leaf .leaf) (.split .leaf (.split .leaf .leaf)))))

private def phi127Shape1 : CertShape :=
  .split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split
                  (.split .leaf (.split .leaf .leaf))
                  (.split (.split .leaf .leaf) (.split .leaf .leaf)))))
            (.split
              (.split
                (.split
                  (.split (.split .leaf .leaf) (.split .leaf .leaf))
                  (.split (.split .leaf .leaf) .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf)))
              (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))))
          (.split
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf)))
            (.split (.split .leaf .leaf) (.split .leaf .leaf))))
        (.split
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))))
          (.split
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf))))
            (.split
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) (.split .leaf .leaf)))
              (.split
                (.split (.split .leaf .leaf) (.split .leaf .leaf))
                (.split (.split .leaf .leaf) .leaf))))))
      (.split
        (.split
          (.split
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf))))
        (.split
          (.split
            (.split (.split .leaf .leaf) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))
          (.split
            (.split (.split .leaf .leaf) (.split (.split .leaf .leaf) (.split .leaf .leaf)))
            (.split
              (.split (.split .leaf .leaf) (.split .leaf .leaf))
              (.split (.split .leaf .leaf) (.split .leaf .leaf)))))))
    (.split
      (.split
        (.split
          (.split
            (.split (.split (.split .leaf .leaf) (.split .leaf .leaf)) (.split .leaf .leaf))
            (.split (.split .leaf .leaf) (.split .leaf .leaf)))
          (.split (.split .leaf .leaf) (.split .leaf .leaf)))
        (.split (.split .leaf .leaf) (.split .leaf .leaf)))
      (.split (.split .leaf .leaf) (.split .leaf .leaf)))

private theorem phiSimple_nz_dec :
    checkNearZero coeffsPhiSimpleIv 400000 453000 1790000 185000000 10 = true := by decide

private theorem phiSimple_c0_dec :
    (checkCertShape coeffsPhiSimpleIv 400000 453000 1790000 1360000000 20000000000
      phiSimpleShape0 (stdCdfTaylorIv 4 ⟨1360000000, 1360000000⟩)).isSome = true := by
  decide +kernel

private theorem phiSimple_c1_dec :
    (checkCertShape coeffsPhiSimpleIv 400000 453000 1790000 20000000000 49040000000
      phiSimpleShape1 (stdCdfTaylorIv 10 ⟨20000000000, 20000000000⟩)).isSome = true := by
  decide +kernel

private theorem phiSimple_tail_dec :
    checkTail coeffsPhiSimpleIv 49040000000 400000 453000 1790000 = true := by decide

private theorem phi735_nz_dec :
    checkNearZero coeffsPhi735Iv 621000 630000 1280000 185000000 5 = true := by decide

private theorem phi735_c0_dec :
    (checkCertShape coeffsPhi735Iv 621000 630000 1280000 1360000000 20000000000
      phi735Shape0 (stdCdfTaylorIv 4 ⟨1360000000, 1360000000⟩)).isSome = true := by
  decide +kernel

private theorem phi735_c1_dec :
    (checkCertShape coeffsPhi735Iv 621000 630000 1280000 20000000000 49040000000
      phi735Shape1 (stdCdfTaylorIv 10 ⟨20000000000, 20000000000⟩)).isSome = true := by
  decide +kernel

private theorem phi735_tail_dec :
    checkTail coeffsPhi735Iv 49040000000 621000 630000 1280000 = true := by decide

private theorem phi127_nz_dec :
    checkNearZero coeffsPhi127Iv 114000 178000 0 185000000 10 = true := by decide

private theorem phi127_c0a_dec :
    (checkCertShape coeffsPhi127Iv 114000 178000 0 1360000000 3300000000
      phi127Shape0a (stdCdfTaylorIv 4 ⟨1360000000, 1360000000⟩)).isSome = true := by
  decide +kernel

private theorem phi127_c0b_dec :
    (checkCertShape coeffsPhi127Iv 114000 178000 0 3300000000 10000000000
      phi127Shape0b (stdCdfTaylorIv 5 ⟨3300000000, 3300000000⟩)).isSome = true := by
  decide +kernel

private theorem phi127_c1_dec :
    (checkCertShape coeffsPhi127Iv 114000 178000 0 10000000000 52000000000
      phi127Shape1 (stdCdfTaylorIv 7 ⟨10000000000, 10000000000⟩)).isSome = true := by
  decide +kernel

private theorem phi127_tail_dec :
    checkTail coeffsPhi127Iv 52000000000 114000 178000 0 = true := by decide

/-- Uniform error bounds on `[0, ∞)` for `phiSimple` and `(0, ∞)` `erf`-relative bound for
`erfSimple`. -/
theorem phiSimple_cert_bounds {x : ℝ} (hx : 0 ≤ x) :
    |phiSimple x - standardNormalCdf x| < 4.00e-5 ∧
    |phiSimple x - standardNormalCdf x| / standardNormalCdf x < 4.53e-5 ∧
    (0 < x →
      |biquadErfApprox coeffsPhiSimple x - TauCeti.Real.erf (x / Real.sqrt 2)| /
        TauCeti.Real.erf (x / Real.sqrt 2) < 1.79e-4) := by
  have h := uniform_curve_cert_sound coeffsPhiSimpleIv_encloses
    (by decide) (by decide) (by decide) (by decide)
    (by rw [certScale_eq]; norm_num)
    phiSimple_nz_dec phiSimple_c0_dec phiSimple_c1_dec phiSimple_tail_dec hx
  rw [phiSimple_def]
  have h1 : (400000 : ℝ) / certScale = 4.00e-5 := by rw [certScale_eq]; norm_num
  have h2 : (453000 : ℝ) / certScale = 4.53e-5 := by rw [certScale_eq]; norm_num
  have h3 : (1790000 : ℝ) / certScale = 1.79e-4 := by rw [certScale_eq]; norm_num
  exact ⟨h1 ▸ h.1, h2 ▸ h.2.1, fun hxpos ↦ h3 ▸ h.2.2 hxpos (by decide)⟩

/-- Uniform error bounds on `[0, ∞)` for `phi735` and `(0, ∞)` `erf`-relative bound for
`erf147`. -/
theorem phi735_cert_bounds {x : ℝ} (hx : 0 ≤ x) :
    |phi735 x - standardNormalCdf x| < 6.21e-5 ∧
    |phi735 x - standardNormalCdf x| / standardNormalCdf x < 6.30e-5 ∧
    (0 < x →
      |biquadErfApprox coeffsPhi735 x - TauCeti.Real.erf (x / Real.sqrt 2)| /
        TauCeti.Real.erf (x / Real.sqrt 2) < 1.28e-4) := by
  have h := uniform_curve_cert_sound coeffsPhi735Iv_encloses
    (by decide) (by decide) (by decide) (by decide)
    (by rw [certScale_eq]; norm_num)
    phi735_nz_dec phi735_c0_dec phi735_c1_dec phi735_tail_dec hx
  rw [phi735_def]
  have h1 : (621000 : ℝ) / certScale = 6.21e-5 := by rw [certScale_eq]; norm_num
  have h2 : (630000 : ℝ) / certScale = 6.30e-5 := by rw [certScale_eq]; norm_num
  have h3 : (1280000 : ℝ) / certScale = 1.28e-4 := by rw [certScale_eq]; norm_num
  exact ⟨h1 ▸ h.1, h2 ▸ h.2.1, fun hxpos ↦ h3 ▸ h.2.2 hxpos (by decide)⟩

/-- Uniform error bounds on `[0, ∞)` for `phi127`. -/
theorem phi127_cert_bounds {x : ℝ} (hx : 0 ≤ x) :
    |phi127 x - standardNormalCdf x| < 1.14e-5 ∧
    |phi127 x - standardNormalCdf x| / standardNormalCdf x < 1.78e-5 := by
  have h := uniform_curve_cert3_sound coeffsPhi127Iv_encloses
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [certScale_eq]; norm_num)
    phi127_nz_dec phi127_c0a_dec phi127_c0b_dec phi127_c1_dec phi127_tail_dec hx
  rw [phi127_def]
  have h1 : (114000 : ℝ) / certScale = 1.14e-5 := by rw [certScale_eq]; norm_num
  have h2 : (178000 : ℝ) / certScale = 1.78e-5 := by rw [certScale_eq]; norm_num
  exact ⟨h1 ▸ h.1, h2 ▸ h.2.1⟩

/-- Certified tail bound for the trivial approximation `1` on `[7, ∞)`. -/
theorem trivial_one_tail_cert {x : ℝ} (hx : 7 ≤ x) :
    |1 - standardNormalCdf x| < 1.0e-8 ∧
    |1 - standardNormalCdf x| / standardNormalCdf x < 1.0e-8 := by
  have hchk : checkTrivialOneTail 70000000000 100 100 = true := by decide
  have hx' : (70000000000 : ℝ) / certScale ≤ x := by
    rw [certScale_eq]
    linarith [show (70000000000 : ℝ) / ((10 ^ 10 : ℕ) : ℝ) = 7 by norm_num]
  have h := checkTrivialOneTail_sound hchk hx'
  have h1 : (100 : ℝ) / certScale = 1.0e-8 := by rw [certScale_eq]; norm_num
  exact ⟨h1 ▸ h.1, h1 ▸ h.2⟩

/-- Pointwise absolute error lower bound for `phiSimple` at `x = 2.3098`. -/
theorem phiSimple_point_abs_23098 :
    3.996e-5 < |phiSimple 2.3098 - standardNormalCdf 2.3098| := by
  have hchk : checkPointGap coeffsPhiSimpleIv 10 ⟨23098000000, 23098000000⟩ 399600 = true := by
    decide
  have hx : (⟨23098000000, 23098000000⟩ : ScaledInterval).mem certScale 2.3098 := by
    rw [ScaledInterval.mem_mk, certScale_eq]; constructor <;> norm_num
  have h := checkPointGap_sound coeffsPhiSimpleIv_encloses hchk hx
  rw [phiSimple_def]
  have h1 : (399600 : ℝ) / certScale = 3.996e-5 := by rw [certScale_eq]; norm_num
  exact h1 ▸ h

/-- Pointwise CDF-relative error lower bound for `phiSimple` at `x = 1.1566`. -/
theorem phiSimple_point_rel_11566 :
    4.520e-5 < |phiSimple 1.1566 - standardNormalCdf 1.1566| / standardNormalCdf 1.1566 := by
  have hchk : checkRelPointGap coeffsPhiSimpleIv 8 ⟨11566000000, 11566000000⟩ 452000 = true := by
    decide
  have hx : (⟨11566000000, 11566000000⟩ : ScaledInterval).mem certScale 1.1566 := by
    rw [ScaledInterval.mem_mk, certScale_eq]; constructor <;> norm_num
  have h := checkRelPointGap_sound coeffsPhiSimpleIv_encloses hchk hx
  rw [phiSimple_def]
  have h1 : (452000 : ℝ) / certScale = 4.520e-5 := by rw [certScale_eq]; norm_num
  exact h1 ▸ h

/-- Pointwise absolute error lower bound for `phi735` at `x = 2.2050`. -/
theorem phi735_point_abs_22050 :
    6.202e-5 < |phi735 2.2050 - standardNormalCdf 2.2050| := by
  have hchk : checkPointGap coeffsPhi735Iv 10 ⟨22050000000, 22050000000⟩ 620200 = true := by
    decide
  have hx : (⟨22050000000, 22050000000⟩ : ScaledInterval).mem certScale 2.2050 := by
    rw [ScaledInterval.mem_mk, certScale_eq]; constructor <;> norm_num
  have h := checkPointGap_sound coeffsPhi735Iv_encloses hchk hx
  rw [phi735_def]
  have h1 : (620200 : ℝ) / certScale = 6.202e-5 := by rw [certScale_eq]; norm_num
  exact h1 ▸ h

/-- Pointwise CDF-relative error lower bound for `phi735` at `x = 2.1963`. -/
theorem phi735_point_rel_21963 :
    6.289e-5 < |phi735 2.1963 - standardNormalCdf 2.1963| / standardNormalCdf 2.1963 := by
  have hchk : checkRelPointGap coeffsPhi735Iv 10 ⟨21963000000, 21963000000⟩ 628900 = true := by
    decide
  have hx : (⟨21963000000, 21963000000⟩ : ScaledInterval).mem certScale 2.1963 := by
    rw [ScaledInterval.mem_mk, certScale_eq]; constructor <;> norm_num
  have h := checkRelPointGap_sound coeffsPhi735Iv_encloses hchk hx
  rw [phi735_def]
  have h1 : (628900 : ℝ) / certScale = 6.289e-5 := by rw [certScale_eq]; norm_num
  exact h1 ▸ h

/-- Pointwise `erf`-relative error lower bound for `phiSimple` at `y = 0.07` (`x = 0.07 / √2`). -/
theorem phiSimple_point_erfRel_007 :
    1.70e-4 <
      |biquadErfApprox coeffsPhiSimple 0.07 - TauCeti.Real.erf (0.07 / Real.sqrt 2)| /
        TauCeti.Real.erf (0.07 / Real.sqrt 2) := by
  have hchk :
      checkErfRelPointGap coeffsPhiSimpleIv 4 ⟨700000000, 700000000⟩ 1700000 = true := by
    decide
  have hx : (⟨700000000, 700000000⟩ : ScaledInterval).mem certScale 0.07 := by
    rw [ScaledInterval.mem_mk, certScale_eq]; constructor <;> norm_num
  have h := checkErfRelPointGap_sound coeffsPhiSimpleIv_encloses hchk hx
  have h1 : (1700000 : ℝ) / certScale = 1.70e-4 := by rw [certScale_eq]; norm_num
  exact h1 ▸ h

end Papers.arxiv_1211_6403

end
