/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serkan Araci, Mehmet Acikgoz, Hassan
   Jolany, "p-adic interpolating function associated with modified Dirichlet's type of twisted
   q-euler numbers and polynomials with weight alpha", arXiv:1201.5490 (v1),
   https://arxiv.org/abs/1201.5490, DOI: https://doi.org/10.7153/jca-02-04. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1201_5490.PadicLInterpolation

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.Padics.Complex.RootsOfUnity
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Non-Vacuity Witness and Errata Counterexamples for $p$-adic Interpolation (`arxiv-1201.5490`, §4)

This module constructs genuine `ℂ_[5]` witnesses and counterexamples for Section 4 of Araci,
Acikgoz, and Jolany (`arXiv:1201.5490v1`):

1. `exists_nonvacuous_padicEulerLFunction_interpolation`: joint witness over `ℂ_[5]` (`p = 5`,
   `f = 3`, `F = 15`, `q = 6`, `q_α = 36 ≠ q`, nontrivial primitive 5th root `w ≠ 1`, `n = 4`)
   satisfying all interpolation hypotheses with `χ_4(5) = -1 ≠ 0` and non-vanishing $s = 0$
   $L$-values.
2. `exists_counterexample_eq25_literal`: refutation of literal Eq. (4.2) (omitting `[F]_{-q}` on
   the left, omitting `w^a`, and evaluating at `(q, w)` instead of `(q^F, w^F)`).
3. `exists_counterexample_eq24_unfiltered`: refutation of omitting the `¬ p ∣ a` filter in
   Eq. (4.1) and the Theorem 10 display (`∑ a = 1..F`).

## Main declarations

* `Papers.arxiv_1201_5490.exists_nonvacuous_padicEulerLFunction_interpolation`
* `Papers.arxiv_1201_5490.exists_counterexample_eq25_literal`
* `Papers.arxiv_1201_5490.exists_counterexample_eq24_unfiltered`

## Formalization notes

* Section 4, Eq. (4.1) and Theorem 10 (lines 1296–1301, 1390–1395): the outer sum must be
  restricted to `a ∈ Finset.range F` with `¬ p ∣ a` (`exists_counterexample_eq24_unfiltered`),
  and the unnormalized sum carries a factor `[F]_{-q}` on `widetilde{E}_{n,q}^{(α,w)}(χ_n)`
  unless divided by `[F]_{-q}` (`padicEulerLFunctionNormalized`).
* Section 4, Eqs. (4.2)–(4.5) (lines 1314–1367): Eq. (4.2) omits the factor
  `[F]_{-q}` on the left, omits `w^a` in the summand, and writes `(q, w)` instead of
  `(q^F, w^F)` (`exists_counterexample_eq25_literal`); similarly Eqs. (4.3)–(4.5)
  omit `w^a` / `(w^p)^η`, use `(q, w)` instead of `(q^F, w^F)`, and sum `η` over
  `Finset.range (F / p)`.
-/

public section

namespace Papers.arxiv_1201_5490

section WitnessesAndCounterexamples

local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma norm_pow_sub_one_lt_one_w {K : Type*} [NormedField K] [IsUltrametricDist K]
    {u : K} (hu : ‖u - 1‖ < 1) (m : ℕ) : ‖u ^ m - 1‖ < 1 := by
  simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hu m

private lemma norm_pow_sub_one_lt_one_of_one_sub_le_w {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [NormedField K] [IsUltrametricDist K] {u : K} (hu : ‖1 - u‖ ≤ (p : ℝ)⁻¹)
    (m : ℕ) : ‖u ^ m - 1‖ < 1 :=
  norm_pow_sub_one_lt_one_w (norm_sub_one_lt_one_of_one_sub_le hp2 hu) m

private lemma quadChar3_setup :
    let χ : DirichletCharacter ℂ_[5] 3 :=
      (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
    (5 : ℕ) ≠ 2 ∧ Odd 3 ∧ Odd 15 ∧
      χ.IsPrimitive ∧ χ.conductor = 3 ∧ χ (0 : ZMod 3) = 0 ∧ χ (1 : ZMod 3) = 1 ∧
      χ (2 : ZMod 3) = -1 := by
  let χ : DirichletCharacter ℂ_[5] 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
  have hcond : χ.conductor = 3 := by
    have h := DirichletCharacter.conductor_changeLevel_quadraticChar
      (p := 3) (R := ℂ_[5]) (N := 3) (by rw [ringChar.eq_zero]; decide) (by decide) (dvd_refl 3)
    rwa [DirichletCharacter.changeLevel_self] at h
  refine ⟨by decide, by decide, by decide,
    (DirichletCharacter.isPrimitive_def χ).mpr hcond, hcond, χ.map_zero, map_one χ, ?_⟩
  simp only [MulChar.ringHomComp_apply, eq_intCast]
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr (by decide : ¬IsSquare (2 : ZMod 3)),
    Int.cast_neg, Int.cast_one]

private lemma norm_sub_six_lt_expRadius_padic5 :
    ‖(1 : ℂ_[5]) - (6 : ℂ_[5])‖ < Padic.expRadius 5 ∧ ‖(6 : ℂ_[5]) - 1‖ < 1 ∧
      ‖(1 : ℂ_[5]) - (6 : ℂ_[5])‖ ≤ (5 : ℝ)⁻¹ := by
  have hnorm : ‖(1 : ℂ_[5]) - (6 : ℂ_[5])‖ = (5 : ℝ)⁻¹ := by
    have h5 : (1 : ℂ_[5]) - (6 : ℂ_[5]) = -(algebraMap ℚ_[5] ℂ_[5] (5 : ℚ_[5])) := by
      rw [map_ofNat]; norm_num
    rw [h5, norm_neg, norm_algebraMap']; exact Padic.norm_p (p := 5)
  have hrad : ‖(1 : ℂ_[5]) - (6 : ℂ_[5])‖ < Padic.expRadius 5 := by
    rw [hnorm, Padic.expRadius_def, ← Real.rpow_neg_one]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  exact ⟨hrad, norm_sub_one_lt_one_of_expRadius hrad, hnorm.le⟩

private lemma teichmullerCharZPow_four_eq_one :
    teichmullerCharZPow 5 ℂ_[5] (-(4 : ℤ)) = 1 := by
  refine MulChar.ext fun x ↦ ?_
  rw [teichmullerCharZPow_unit, MulChar.one_apply x.isUnit]
  have hnd : ¬ 5 ∣ (x : ZMod 5).val := by
    have hcop : Nat.Coprime (x : ZMod 5).val 5 :=
      (ZMod.isUnit_iff_coprime _ 5).mp (by simpa only [ZMod.natCast_zmod_val] using x.isUnit)
    intro hd; exact (by decide : ¬ 5 ∣ 1) (hcop ▸ Nat.dvd_gcd hd dvd_rfl)
  have h4 := teichmullerChar_pow_pred_eq_one (p := 5) ℂ_[5] hnd
  rw [show (5 - 1 : ℕ) = 4 by decide] at h4
  rw [show (x : ZMod 5) = ((x : ZMod 5).val : ZMod 5) by simp, zpow_neg]
  norm_cast; rw [h4, inv_one]

private lemma twistedConductor_quadChar3_zero_four :
    let χ : DirichletCharacter ℂ_[5] 3 :=
      (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
    twistedConductor 5 χ 0 = 3 ∧ twistedConductor 5 χ 4 = 3 ∧
      twistedPrimitiveChar 5 χ 0 5 = -1 ∧ twistedPrimitiveChar 5 χ 4 5 = -1 ∧
      ∀ l : ℕ, ¬ 5 ∣ l → twistedPrimitiveChar 5 χ 0 l = χ l := by
  let χ : DirichletCharacter ℂ_[5] 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
  obtain ⟨_, _, _, hprim, hcond, _, _, hχ2⟩ := quadChar3_setup
  have : NeZero (Nat.lcm 3 5) := ⟨by decide⟩
  have htw0 : twistedCharLevel 5 χ 0 = DirichletCharacter.changeLevel (Nat.dvd_lcm_left 3 5) χ := by
    rw [twistedCharLevel_def, Nat.cast_zero, neg_zero, teichmullerCharZPow_def, zpow_zero,
      DirichletCharacter.changeLevel_one, mul_one]
  have htw4 : twistedCharLevel 5 χ 4 = DirichletCharacter.changeLevel (Nat.dvd_lcm_left 3 5) χ := by
    rw [twistedCharLevel_def, Nat.cast_ofNat, teichmullerCharZPow_four_eq_one,
      DirichletCharacter.changeLevel_one, mul_one]
  have hc0 : twistedConductor 5 χ 0 = 3 := by
    rw [twistedConductor_def, htw0, DirichletCharacter.conductor_changeLevel, hcond]
  have hc4 : twistedConductor 5 χ 4 = 3 := by
    rw [twistedConductor_def, htw4, DirichletCharacter.conductor_changeLevel, hcond]
  have h52_0 : (5 : ZMod (twistedConductor 5 χ 0)) =
      ((2 : ℕ) : ZMod (twistedConductor 5 χ 0)) := by rw [hc0]; decide
  have h52_4 : (5 : ZMod (twistedConductor 5 χ 4)) =
      ((2 : ℕ) : ZMod (twistedConductor 5 χ 4)) := by rw [hc4]; decide
  have hval0 : twistedPrimitiveChar 5 χ 0 5 = -1 := by
    rw [h52_0, twistedPrimitiveChar_apply_of_not_dvd χ hprim 0 (by decide : ¬ 5 ∣ 2), pow_zero,
      mul_one, show ((2 : ℕ) : ZMod 3) = 2 by rfl, hχ2]
  have hval4 : twistedPrimitiveChar 5 χ 4 5 = -1 := by
    rw [h52_4, twistedPrimitiveChar_apply_of_not_dvd χ hprim 4 (by decide : ¬ 5 ∣ 2)]
    have h4 := teichmullerChar_pow_pred_eq_one (p := 5) ℂ_[5] (by decide : ¬ 5 ∣ 2)
    rw [show (5 - 1 : ℕ) = 4 by decide] at h4
    rw [inv_pow, h4, inv_one, mul_one, show ((2 : ℕ) : ZMod 3) = 2 by rfl, hχ2]
  refine ⟨hc0, hc4, hval0, hval4, fun l hl ↦ ?_⟩
  rw [twistedPrimitiveChar_apply_of_not_dvd χ hprim 0 hl, pow_zero, mul_one]

private lemma modifiedDirichletEulerNumber_zero_quad3 (hp2 : (5 : ℕ) ≠ 2)
    (q q_α w : ℂ_[5]) (hq : ‖q - 1‖ < 1) (hq_α : ‖q_α - 1‖ < 1) (hq_α1 : q_α ≠ 1)
    (hw : ‖w - 1‖ < 1) (hw3 : w ^ 3 + 1 ≠ 0) :
    let χ : DirichletCharacter ℂ_[5] 3 :=
      (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
    modifiedDirichletEulerNumber 5 hp2 (odd_twistedConductor hp2 (by decide : Odd 3) χ 0)
        (twistedPrimitiveChar 5 χ 0) q q_α w hq hq_α hw 0 =
      -((1 + q) / (w ^ 3 + 1)) * (w + w ^ 2) := by
  dsimp only
  let χ : DirichletCharacter ℂ_[5] 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
  obtain ⟨_, _, _, _, _, hχ0, hχ1, hχ2⟩ := quadChar3_setup
  obtain ⟨hc0, _, _, _, htw_l⟩ := twistedConductor_quadChar3_zero_four
  have hodd3 : Odd 3 := by decide
  rw [modifiedDirichletEulerNumber_def, modifiedDirichletEulerPoly_eq_closed_form hp2
      (odd_twistedConductor hp2 hodd3 χ 0) (twistedPrimitiveChar 5 χ 0) hq hq_α hq_α1 hw 0 0]
  have hsum : (∑ l ∈ Finset.range (twistedConductor 5 χ 0),
        (-1 : ℂ_[5]) ^ l * w ^ l * twistedPrimitiveChar 5 χ 0 l *
          ∑ k ∈ Finset.range 1,
            ((Nat.choose 0 k : ℂ_[5]) * (-1 : ℂ_[5]) ^ k *
              PadicInt.padicQPow 5 q_α hq_α (k * 0) * q_α ^ (k * l)) /
              (q_α ^ (k * twistedConductor 5 χ 0) * w ^ twistedConductor 5 χ 0 + 1)) =
      -(w + w ^ 2) / (w ^ 3 + 1) := by
    have hrange : Finset.range (twistedConductor 5 χ 0) = Finset.range 3 :=
      congrArg Finset.range hc0
    rw [hrange]
    have hnt : Nontrivial (ZMod (twistedConductor 5 χ 0)) := by rw [hc0]; infer_instance
    have h0 : twistedPrimitiveChar 5 χ 0 ((0 : ℕ) : ZMod (twistedConductor 5 χ 0)) = 0 := by
      rw [Nat.cast_zero]; exact (twistedPrimitiveChar 5 χ 0).map_zero
    have h1 : twistedPrimitiveChar 5 χ 0 ((1 : ℕ) : ZMod (twistedConductor 5 χ 0)) = 1 := by
      rw [htw_l 1 (by decide), show ((1 : ℕ) : ZMod 3) = 1 by rfl, hχ1]
    have h2 : twistedPrimitiveChar 5 χ 0 ((2 : ℕ) : ZMod (twistedConductor 5 χ 0)) = -1 := by
      rw [htw_l 2 (by decide), show ((2 : ℕ) : ZMod 3) = 2 by rfl, hχ2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_zero, zero_mul,
      pow_zero, one_mul, mul_one, Nat.choose_self, PadicInt.padicQPow_zero]
    rw [h0, h1, h2, hc0]
    field_simp [hw3]; ring
  rw [zero_add, pow_zero, div_one, hsum]; ring

/-- Non-vacuity witness over `ℂ_[5]`: `p = 5`, `f = 3`, `F = 15`, primitive quadratic character
`χ₃`, `q = 6`, `q_α = 6 ^ 2 = 36 ≠ q`, nontrivial primitive 5th root of unity `w ≠ 1`, and
`n = 4` jointly satisfy all hypotheses of the main interpolation theorem, with `χ_4(5) = -1 ≠ 0`
and non-vanishing $p$-adic $L$-values at `s = 0`. -/
theorem exists_nonvacuous_padicEulerLFunction_interpolation :
    ∃ (hp2 : (5 : ℕ) ≠ 2) (f : ℕ) (hf : Odd f) (χ : DirichletCharacter ℂ_[5] f)
      (q q_α w : ℂ_[5]) (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ ≤ (5 : ℝ)⁻¹)
      (hw : ‖w - 1‖ < 1) (F : ℕ) (hpF : 5 ∣ F) (n : ℕ),
      Odd F ∧ f ∣ F ∧ χ.IsPrimitive ∧ q_α = Padic.qPow q 2 ∧ q_α ≠ q ∧
        IsPRootOfUnity 5 w ∧ w ≠ 1 ∧ -(n : ℂ_[5]) ∈ washingtonDisc 5 ℂ_[5] ∧
        twistedConductor 5 χ n = 3 ∧ twistedPrimitiveChar 5 χ n 5 = -1 ∧
        twistedPrimitiveChar 5 χ n 5 ≠ 0 ∧
        padicEulerLFunction 5 hp2 χ q q_α w hq hq_α hw F (-(n : ℂ_[5])) =
          QAnalogue.qInt (-q) F *
              modifiedDirichletEulerNumber 5 hp2 (odd_twistedConductor hp2 hf χ n)
                (twistedPrimitiveChar 5 χ n) q q_α w hq
                (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) hw n -
            (Padic.qBracket (q_α ^ F) ((5 : ℂ_[5])⁻¹))⁻¹ ^ n * twistedPrimitiveChar 5 χ n 5 *
              modifiedDirichletEulerSecondNumber 5 hp2 χ q q_α w hq
                (norm_one_sub_lt_expRadius_of_le hp2 hq_α) hw hpF n ∧
        padicEulerLFunctionNormalized 5 hp2 χ q q_α w hq hq_α hw F (-(n : ℂ_[5])) =
          modifiedDirichletEulerNumber 5 hp2 (odd_twistedConductor hp2 hf χ n)
              (twistedPrimitiveChar 5 χ n) q q_α w hq
              (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) hw n -
            (QAnalogue.qInt q_α 5 ^ n / QAnalogue.qInt (-q) 5) * twistedPrimitiveChar 5 χ n 5 *
              modifiedDirichletEulerNumber 5 hp2 (odd_twistedConductor hp2 hf χ n)
                (twistedPrimitiveChar 5 χ n) (q ^ 5) (q_α ^ 5) (w ^ 5)
                (by simpa only [zpow_natCast] using
                      PadicInt.norm_zpow_sub_one_lt_one hq (5 : ℕ))
                (by simpa only [zpow_natCast] using
                      PadicInt.norm_zpow_sub_one_lt_one
                        (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) (5 : ℕ))
                (by simpa only [zpow_natCast] using
                      PadicInt.norm_zpow_sub_one_lt_one hw (5 : ℕ)) n ∧
        padicEulerLFunction 5 hp2 χ q q_α w hq hq_α hw F 0 ≠ 0 ∧
        padicEulerLFunctionNormalized 5 hp2 χ q q_α w hq hq_α hw F 0 ≠ 0 := by
  let χ₃ : DirichletCharacter ℂ_[5] 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
  obtain ⟨hp2, hf, hF_odd, hprim, _, _, _, _⟩ := quadChar3_setup
  obtain ⟨hrad6, hq, hq_le⟩ := norm_sub_six_lt_expRadius_padic5
  have hq_α : ‖(1 : ℂ_[5]) - (36 : ℂ_[5])‖ ≤ (5 : ℝ)⁻¹ := by
    have h1 : (1 : ℂ_[5]) - (36 : ℂ_[5]) = (1 - (6 : ℂ_[5])) * (1 + (6 : ℂ_[5])) := by ring
    rw [h1, norm_mul]
    have hadd : ‖(1 : ℂ_[5]) + 6‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max 1 6).trans
        (max_le norm_one.le (IsUltrametricDist.norm_natCast_le_one _ 6))
    exact (mul_le_of_le_one_right (norm_nonneg _) hadd).trans hq_le
  obtain ⟨w, hw_prim⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[5] 5
  have hw_proot : IsPRootOfUnity 5 w :=
    (isPRootOfUnity_def 5 w).mpr ⟨1, by simpa only [pow_one] using hw_prim.pow_eq_one⟩
  have hw : ‖w - 1‖ < 1 := hw_proot.norm_sub_one_lt_one
  have hw_ne1 : w ≠ 1 := hw_prim.ne_one (by decide)
  obtain ⟨_, hc4, hval0, hval4, _⟩ := twistedConductor_quadChar3_zero_four
  have hq36 : (36 : ℂ_[5]) = Padic.qPow 6 2 := by
    rw [show (2 : ℂ_[5]) = ((2 : ℕ) : ℂ_[5]) by norm_num, Padic.qPow_natCast hrad6 2]; norm_num
  have hL0_norm : padicEulerLFunctionNormalized 5 hp2 χ₃ 6 36 w hq hq_α hw 15 0 ≠ 0 := by
    have heq := padicEulerLFunctionNormalized_neg_natCast hp2 hf χ₃ hprim 6 36 w hq hq_α hw hF_odd
      (by decide) (by decide) 0
    simp only [Nat.cast_zero, neg_zero] at heq
    have hw3_ne : w ^ 3 + 1 ≠ 0 := by
      have := pow_ne_neg_one_of_isPRootOfUnity hp2 (by norm_num : (-1 : ℂ_[5]) ≠ 1) hw_proot 3
      exact fun h ↦ this (eq_neg_of_add_eq_zero_left h)
    have hE1 := modifiedDirichletEulerNumber_zero_quad3 hp2 6 36 w hq
      (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) (by norm_num) hw hw3_ne
    have hE2 := modifiedDirichletEulerNumber_zero_quad3 hp2 (6 ^ 5) (36 ^ 5) (w ^ 5)
      (norm_pow_sub_one_lt_one_w hq 5) (norm_pow_sub_one_lt_one_of_one_sub_le_w hp2 hq_α 5)
      (by norm_num) (norm_pow_sub_one_lt_one_w hw 5)
      (by rw [hw_prim.pow_eq_one]; norm_num)
    have hq5_val : QAnalogue.qInt (-(6 : ℂ_[5])) 5 = 1111 := by
      rw [QAnalogue.qInt_def]; norm_num [Finset.sum_range_succ]
    have hw_cyc : 1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 := by
      have hmul : (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4) = 0 := by
        calc (w - 1) * (1 + w + w ^ 2 + w ^ 3 + w ^ 4) = w ^ 5 - 1 := by ring
          _ = 0 := by rw [hw_prim.pow_eq_one, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw_ne1)
    have hval0' : twistedPrimitiveChar 5 χ₃ 0 ((5 : ℕ) : ZMod (twistedConductor 5 χ₃ 0)) = -1 := by
      simpa only [Nat.cast_ofNat] using hval0
    rw [hE1, hE2, hval0', hw_prim.pow_eq_one, hq5_val] at heq
    have hsimp : padicEulerLFunctionNormalized 5 hp2 χ₃ 6 36 w hq hq_α hw 15 0 =
        7 * w ^ 4 / (w ^ 3 + 1) := by
      rw [heq, pow_zero]; norm_num
      have hw4 : 1 + w + w ^ 2 + w ^ 3 = -w ^ 4 := eq_neg_of_add_eq_zero_left hw_cyc
      field_simp [hw3_ne]
      linear_combination -hw4
    rw [hsimp]
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 fun h ↦ by
      have hpow := hw_prim.pow_eq_one
      rw [h, zero_pow (by decide)] at hpow; exact zero_ne_one hpow)) hw3_ne
  have hL0 : padicEulerLFunction 5 hp2 χ₃ 6 36 w hq hq_α hw 15 0 ≠ 0 := by
    intro h0
    apply hL0_norm
    rw [padicEulerLFunctionNormalized_def, h0, mul_zero]
  refine ⟨hp2, 3, hf, χ₃, 6, 36, w, hq, hq_α, hw, 15, by decide, 4, hF_odd, by decide, hprim,
    hq36, by norm_num, hw_proot, hw_ne1,
    by simpa using intCast_mem_washingtonDisc hp2 ℂ_[5] (-4), hc4, hval4,
    by rw [hval4]; norm_num,
    padicEulerLFunction_neg_natCast hp2 hf χ₃ hprim 6 36 w hq hq_α hw hF_odd (by decide)
      (by decide) 4,
    padicEulerLFunctionNormalized_neg_natCast hp2 hf χ₃ hprim 6 36 w hq hq_α hw hF_odd (by decide)
      (by decide) 4,
    hL0, hL0_norm⟩

/-- Explicit counterexample over `ℂ_[5]` (`p = 5`, `f = 3`, `F = 15`, `q = 6`, `q_α = 26`,
nontrivial primitive 5th root of unity `w ≠ 1`, `n = 0`) refuting literal Eq. (4.2)
(missing `[F]_{-q}` on the left, missing `w^a`, and evaluating at `(q, w)` instead of
`(q^F, w^F)`). -/
theorem exists_counterexample_eq25_literal :
    ∃ (hp2 : (5 : ℕ) ≠ 2) (f : ℕ) (hf : Odd f) (χ : DirichletCharacter ℂ_[5] f)
      (q q_α w : ℂ_[5]) (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ < Padic.expRadius 5)
      (hw : ‖w - 1‖ < 1) (F : ℕ) (n : ℕ)
      (hx : ∀ a : ℕ, ‖(((a : ℚ) / F : ℚ) : ℂ_[5])‖ * ‖1 - q_α‖ < Padic.expRadius 5),
      Odd F ∧ χ.IsPrimitive ∧ f ∣ F ∧ 5 ∣ F ∧ IsPRootOfUnity 5 w ∧ w ≠ 1 ∧
        modifiedDirichletEulerNumber 5 hp2 (odd_twistedConductor hp2 hf χ n)
            (twistedPrimitiveChar 5 χ n) q q_α w hq (norm_sub_one_lt_one_of_expRadius hq_α) hw n ≠
          QAnalogue.qInt q_α F ^ n * ∑ a ∈ (Finset.range F).attach,
            (-1 : ℂ_[5]) ^ a.1 * twistedPrimitiveChar 5 χ n a.1 *
              modifiedEulerPolyRat 5 hp2 q q_α w hq hq_α hw n ((a.1 : ℚ) / F) (hx a.1) := by
  let χ₃ : DirichletCharacter ℂ_[5] 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
  obtain ⟨hp2, hf, hF_odd, hprim, _, hχ0, hχ1, hχ2⟩ := quadChar3_setup
  obtain ⟨hrad6, hq, _⟩ := norm_sub_six_lt_expRadius_padic5
  have hnorm26 : ‖(1 : ℂ_[5]) - (26 : ℂ_[5])‖ = (5 : ℝ)⁻¹ ^ 2 := by
    have h25 : (1 : ℂ_[5]) - (26 : ℂ_[5]) = -(algebraMap ℚ_[5] ℂ_[5] ((5 : ℚ_[5]) ^ 2)) := by
      rw [map_pow, map_ofNat]; norm_num
    rw [h25, norm_neg, norm_algebraMap', norm_pow,
      show (5 : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) by norm_num, Padic.norm_p (p := 5)]; norm_num
  have hq_α : ‖(1 : ℂ_[5]) - (26 : ℂ_[5])‖ < Padic.expRadius 5 := by
    rw [hnorm26, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), Padic.expRadius_def]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hx : ∀ a : ℕ, ‖(((a : ℚ) / 15 : ℚ) : ℂ_[5])‖ * ‖(1 : ℂ_[5]) - 26‖ < Padic.expRadius 5 := by
    intro a
    have h15 : ‖(15 : ℂ_[5])‖ = (5 : ℝ)⁻¹ := by
      rw [show (15 : ℂ_[5]) = algebraMap ℚ_[5] ℂ_[5] ((5 : ℕ) : ℚ_[5]) * ((3 : ℕ) : ℂ_[5]) by
          simp only [map_natCast]; norm_num,
        norm_mul, norm_algebraMap', Padic.norm_p (p := 5),
        TauCeti.norm_natCast_eq_norm_padic (p := 5),
        Padic.norm_natCast_eq_one_iff.mpr (by decide), mul_one]
      norm_num
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, norm_div, h15, hnorm26,
      show ‖(a : ℂ_[5])‖ / (5 : ℝ)⁻¹ * (5 : ℝ)⁻¹ ^ 2 = ‖(a : ℂ_[5])‖ * (5 : ℝ)⁻¹ by ring]
    exact (mul_le_of_le_one_left (by positivity)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[5] a)).trans_lt (Padic.inv_lt_expRadius hp2)
  obtain ⟨w, hw_prim⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[5] 5
  have hw_proot : IsPRootOfUnity 5 w :=
    (isPRootOfUnity_def 5 w).mpr ⟨1, by simpa only [pow_one] using hw_prim.pow_eq_one⟩
  have hw : ‖w - 1‖ < 1 := hw_proot.norm_sub_one_lt_one
  have hw_ne1 : w ≠ 1 := hw_prim.ne_one (by decide)
  have hw1_ne : w + 1 ≠ 0 := by
    have := pow_ne_neg_one_of_isPRootOfUnity hp2 (by norm_num : (-1 : ℂ_[5]) ≠ 1) hw_proot 1
    rw [pow_one] at this; exact fun h ↦ this (eq_neg_of_add_eq_zero_left h)
  have hw3_ne : w ^ 3 + 1 ≠ 0 := by
    have := pow_ne_neg_one_of_isPRootOfUnity hp2 (by norm_num : (-1 : ℂ_[5]) ≠ 1) hw_proot 3
    exact fun h ↦ this (eq_neg_of_add_eq_zero_left h)
  refine ⟨hp2, 3, hf, χ₃, 6, 26, w, hq, hq_α, hw, 15, 0, hx, hF_odd, hprim, by decide, by decide,
    hw_proot, hw_ne1, ?_⟩
  have hLHS := modifiedDirichletEulerNumber_zero_quad3 hp2 6 26 w hq
    (norm_sub_one_lt_one_of_expRadius hq_α) (by norm_num) hw hw3_ne
  have hE0_one : ∀ a : ℕ, modifiedEulerPolyRat 5 hp2 6 26 w hq hq_α hw 0
      ((a : ℚ) / ((15 : ℕ) : ℚ)) (hx a) = (1 + 6) / (w + 1) := fun a ↦ by
    have heq0 : modifiedEulerPolyRat 5 hp2 6 26 w hq hq_α hw 0 ((a : ℚ) / ((15 : ℕ) : ℚ)) (hx a) =
        modifiedDirichletEulerPoly 5 hp2 (by decide : Odd 1) (1 : DirichletCharacter ℂ_[5] 1)
          6 26 w hq (norm_sub_one_lt_one_of_expRadius hq_α) hw 0 0 := by
      rw [modifiedEulerPolyRat_def, modifiedDirichletEulerPoly_one_eq, modifiedEulerPoly_def]
      congr 1
    rw [heq0, modifiedDirichletEulerPoly_eq_closed_form hp2 (by decide : Odd 1)
      (1 : DirichletCharacter ℂ_[5] 1) hq (norm_sub_one_lt_one_of_expRadius hq_α) (by norm_num)
      hw 0 0]
    have hone0 : (1 : DirichletCharacter ℂ_[5] 1) (0 : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    simp only [Finset.sum_range_one, zero_add, pow_zero, Nat.cast_zero, mul_one,
      PadicInt.padicQPow_zero, pow_one, mul_zero, div_one, hone0, Nat.choose_self, Nat.cast_one]
    field_simp [hw1_ne]
  obtain ⟨hc0, _, _, _, htw_l⟩ := twistedConductor_quadChar3_zero_four
  have htw_sum : ∑ a ∈ (Finset.range 15).attach, (-1 : ℂ_[5]) ^ a.1 *
      twistedPrimitiveChar 5 χ₃ 0 a.1 *
      modifiedEulerPolyRat 5 hp2 6 26 w hq hq_α hw 0 ((a.1 : ℚ) / ((15 : ℕ) : ℚ)) (hx a.1) =
      -2 * ((1 + 6) / (w + 1)) := by
    rw [show ∑ a ∈ (Finset.range 15).attach, (-1 : ℂ_[5]) ^ a.1 *
        twistedPrimitiveChar 5 χ₃ 0 a.1 *
        modifiedEulerPolyRat 5 hp2 6 26 w hq hq_α hw 0 ((a.1 : ℚ) / ((15 : ℕ) : ℚ)) (hx a.1) =
        (∑ a ∈ Finset.range 15, (-1 : ℂ_[5]) ^ a * twistedPrimitiveChar 5 χ₃ 0 a) *
          ((1 + 6) / (w + 1)) from by
      rw [Finset.sum_mul, ← Finset.sum_attach (Finset.range 15)]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hE0_one a.1]]
    congr 1
    have hc : ∀ a : ℕ, a < 15 → ¬ 5 ∣ a → twistedPrimitiveChar 5 χ₃ 0 a = χ₃ a :=
      fun a _ ha ↦ htw_l a ha
    have hnt : Nontrivial (ZMod (twistedConductor 5 χ₃ 0)) := by rw [hc0]; infer_instance
    have h0 : twistedPrimitiveChar 5 χ₃ 0 ((0 : ℕ) : ZMod (twistedConductor 5 χ₃ 0)) = 0 := by
      rw [Nat.cast_zero]; exact (twistedPrimitiveChar 5 χ₃ 0).map_zero
    have h5 : twistedPrimitiveChar 5 χ₃ 0 ((5 : ℕ) : ZMod (twistedConductor 5 χ₃ 0)) = -1 := by
      simpa only [Nat.cast_ofNat] using twistedConductor_quadChar3_zero_four.2.2.1
    have h10 : twistedPrimitiveChar 5 χ₃ 0 ((10 : ℕ) : ZMod (twistedConductor 5 χ₃ 0)) = 1 := by
      have h10_1 : ((10 : ℕ) : ZMod (twistedConductor 5 χ₃ 0)) =
          ((1 : ℕ) : ZMod (twistedConductor 5 χ₃ 0)) := by rw [hc0]; decide
      rw [h10_1, htw_l 1 (by decide), show ((1 : ℕ) : ZMod 3) = 1 by rfl, hχ1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h5, h10,
      hc 1 (by decide) (by decide), hc 2 (by decide) (by decide), hc 3 (by decide) (by decide),
      hc 4 (by decide) (by decide), hc 6 (by decide) (by decide), hc 7 (by decide) (by decide),
      hc 8 (by decide) (by decide), hc 9 (by decide) (by decide), hc 11 (by decide) (by decide),
      hc 12 (by decide) (by decide), hc 13 (by decide) (by decide), hc 14 (by decide) (by decide)]
    have hχ_vals : ∀ k : ℕ, χ₃ ((k : ℕ) : ZMod 3) =
        if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1 := fun k ↦ by
      have hm : ((k : ℕ) : ZMod 3) = ((k % 3 : ℕ) : ZMod 3) := by
        conv_lhs => rw [← Nat.div_add_mod k 3]
        push_cast
        rw [show (3 : ZMod 3) = ((3 : ℕ) : ZMod 3) from rfl,
          (ZMod.natCast_eq_zero_iff 3 3).mpr dvd_rfl, zero_mul, zero_add]
      rw [hm]
      rcases Nat.mod_lt k (by decide : 0 < 3) with hlt
      interval_cases h : k % 3
      · dsimp only [χ₃]; rw [Nat.cast_zero]; exact hχ0
      · dsimp only [χ₃]; rw [Nat.cast_one]; exact hχ1
      · dsimp only [χ₃]; rw [Nat.cast_ofNat]; exact hχ2
    simp only [hχ_vals]; norm_num
  rw [hLHS, htw_sum, pow_zero, one_mul]
  intro heq
  have hpoly : (w - 1) * (w + 1) * (w - 2) = 0 := by
    have hcr : -(1 + 6) / (w ^ 3 + 1) * (w + w ^ 2) * (w ^ 3 + 1) * (w + 1) =
        -2 * ((1 + 6) / (w + 1)) * (w ^ 3 + 1) * (w + 1) := by
      have := congrArg (fun z ↦ z * (w ^ 3 + 1) * (w + 1)) heq
      simpa only [neg_div, mul_assoc] using this
    field_simp [hw1_ne, hw3_ne] at hcr
    linear_combination hcr
  rcases mul_eq_zero.mp hpoly with h12 | hw2
  · rcases mul_eq_zero.mp h12 with hw1 | hw_neg1
    · exact hw_ne1 (sub_eq_zero.mp hw1)
    · exact hw1_ne hw_neg1
  · have h2 : w = 2 := sub_eq_zero.mp hw2
    have h32 : (2 : ℂ_[5]) ^ 5 = 1 := by rw [← h2]; exact hw_prim.pow_eq_one
    norm_num at h32

/-- Explicit counterexample over `ℂ_[5]` (`p = 5`, `f = 3`, `F = 15`, `q = 6`, `q_α = 6`,
`w = 1`, `s = 0`) showing that omitting the `¬ p ∣ a` restriction in Eq. (4.1) or the Theorem 10
display (`∑ a = 1..F`) adds `1 + 6 ^ 15 ≠ 0` from the `5 ∣ a` terms (`a = 5, 10`), violating the
interpolation identity. -/
theorem exists_counterexample_eq24_unfiltered :
    ∃ (hp2 : (5 : ℕ) ≠ 2) (f : ℕ) (hf : Odd f) (χ : DirichletCharacter ℂ_[5] f)
      (q q_α w : ℂ_[5]) (hq : ‖q - 1‖ < 1) (hq_α : ‖1 - q_α‖ ≤ (5 : ℝ)⁻¹)
      (hw : ‖w - 1‖ < 1) (F : ℕ) (hpF : 5 ∣ F),
      Odd F ∧ f ∣ F ∧ χ.IsPrimitive ∧ IsPRootOfUnity 5 w ∧
        (∑ a ∈ Finset.range F, χ a * (-1 : ℂ_[5]) ^ a * w ^ a *
            modifiedEulerNumber 5 hp2 (q ^ F) (q_α ^ F) (w ^ F)
              (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F)
              (by simpa only [zpow_natCast] using
                    PadicInt.norm_zpow_sub_one_lt_one
                      (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) F)
              (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F) 0) =
          padicEulerLFunction 5 hp2 χ q q_α w hq hq_α hw F 0 + (1 + q ^ F) ∧
        (∑ a ∈ Finset.Icc 1 F, χ a * (-1 : ℂ_[5]) ^ a * w ^ a *
            modifiedEulerNumber 5 hp2 (q ^ F) (q_α ^ F) (w ^ F)
              (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hq F)
              (by simpa only [zpow_natCast] using
                    PadicInt.norm_zpow_sub_one_lt_one
                      (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) F)
              (by simpa only [zpow_natCast] using PadicInt.norm_zpow_sub_one_lt_one hw F) 0) ≠
          QAnalogue.qInt (-q) F *
              modifiedDirichletEulerNumber 5 hp2 (odd_twistedConductor hp2 hf χ 0)
                (twistedPrimitiveChar 5 χ 0) q q_α w hq
                (norm_sub_one_lt_one_of_one_sub_le hp2 hq_α) hw 0 -
            twistedPrimitiveChar 5 χ 0 5 *
              modifiedDirichletEulerSecondNumber 5 hp2 χ q q_α w hq
                (norm_one_sub_lt_expRadius_of_le hp2 hq_α) hw hpF 0 := by
  let χ₃ : DirichletCharacter ℂ_[5] 3 :=
    (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ_[5])
  obtain ⟨hp2, hf, hF_odd, hprim, _, hχ0, hχ1, hχ2⟩ := quadChar3_setup
  obtain ⟨_, hq, hq_le⟩ := norm_sub_six_lt_expRadius_padic5
  have hw : ‖(1 : ℂ_[5]) - 1‖ < 1 := by simp
  have hE0 : modifiedEulerNumber 5 hp2 ((6 : ℂ_[5]) ^ 15) ((6 : ℂ_[5]) ^ 15) ((1 : ℂ_[5]) ^ 15)
      (norm_pow_sub_one_lt_one_w hq 15) (norm_pow_sub_one_lt_one_of_one_sub_le_w hp2 hq_le 15)
      (norm_pow_sub_one_lt_one_w hw 15) 0 = (1 + (6 : ℂ_[5]) ^ 15) / 2 := by
    rw [modifiedEulerNumber_def, ← modifiedDirichletEulerPoly_one_eq,
      modifiedDirichletEulerPoly_eq_closed_form hp2 (by decide : Odd 1)
        (1 : DirichletCharacter ℂ_[5] 1) (norm_pow_sub_one_lt_one_w hq 15)
        (norm_pow_sub_one_lt_one_of_one_sub_le_w hp2 hq_le 15) (by norm_num)
        (norm_pow_sub_one_lt_one_w hw 15) 0 0]
    have hone0 : (1 : DirichletCharacter ℂ_[5] 1) (0 : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    simp only [Finset.sum_range_one, pow_zero, mul_one, PadicInt.padicQPow_zero, pow_one,
      mul_zero, div_one, one_pow, Nat.cast_zero, hone0]
    norm_num
  have hL0_eq : padicEulerLFunction 5 hp2 χ₃ 6 6 1 hq hq_le hw 15 0 =
      ∑ a ∈ (Finset.range 15).filter (fun a ↦ ¬ 5 ∣ a),
        χ₃ a * (-1 : ℂ_[5]) ^ a * (1 : ℂ_[5]) ^ a *
          modifiedEulerNumber 5 hp2 ((6 : ℂ_[5]) ^ 15) ((6 : ℂ_[5]) ^ 15) ((1 : ℂ_[5]) ^ 15)
            (norm_pow_sub_one_lt_one_w hq 15)
            (norm_pow_sub_one_lt_one_of_one_sub_le_w hp2 hq_le 15)
            (norm_pow_sub_one_lt_one_w hw 15) 0 := by
    rw [padicEulerLFunction_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [neg_zero, Padic.qPow_zero_right, mul_one]
    congr 1
    rw [tsum_eq_single 0]
    · simp
    · intro l hl; rw [Ring.choose_zero_ite]; simp [hl]
  let g : ℕ → ℂ_[5] := fun a ↦ χ₃ a * (-1 : ℂ_[5]) ^ a * (1 : ℂ_[5]) ^ a *
    modifiedEulerNumber 5 hp2 ((6 : ℂ_[5]) ^ 15) ((6 : ℂ_[5]) ^ 15) ((1 : ℂ_[5]) ^ 15)
      (norm_pow_sub_one_lt_one_w hq 15) (norm_pow_sub_one_lt_one_of_one_sub_le_w hp2 hq_le 15)
      (norm_pow_sub_one_lt_one_w hw 15) 0
  have hdvd_sum : ∑ a ∈ (Finset.range 15).filter (fun a ↦ 5 ∣ a), g a = 1 + (6 : ℂ_[5]) ^ 15 := by
    have hfilt : (Finset.range 15).filter (fun a ↦ 5 ∣ a) = {0, 5, 10} := by decide
    rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    dsimp only [g]
    rw [hE0, show ((0 : ℕ) : ZMod 3) = 0 by rfl, hχ0,
      show ((5 : ℕ) : ZMod 3) = 2 by decide, hχ2,
      show ((10 : ℕ) : ZMod 3) = 1 by decide, hχ1]
    ring
  have hrange_eq : ∑ a ∈ Finset.range 15, g a =
      padicEulerLFunction 5 hp2 χ₃ 6 6 1 hq hq_le hw 15 0 + (1 + (6 : ℂ_[5]) ^ 15) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range 15) (fun a ↦ 5 ∣ a) g,
      hdvd_sum, ← hL0_eq, add_comm]
  have hIcc_eq : ∑ a ∈ Finset.Icc 1 15, g a = ∑ a ∈ Finset.range 15, g a := by
    have hsplit1 : Finset.range 15 = insert 0 (Finset.Icc 1 14) := by decide
    have hsplit2 : Finset.Icc 1 15 = insert 15 (Finset.Icc 1 14) := by decide
    rw [hsplit1, hsplit2, Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
    have hg0 : g 0 = 0 := by dsimp only [g]; rw [show ((0 : ℕ) : ZMod 3) = 0 by rfl, hχ0]; ring
    have hg15 : g 15 = 0 := by
      dsimp only [g]; rw [show ((15 : ℕ) : ZMod 3) = 0 by decide, hχ0]; ring
    rw [hg0, hg15]
  have hinterp := padicEulerLFunction_neg_natCast hp2 hf χ₃ hprim 6 6 1 hq hq_le hw hF_odd
    (by decide) (by decide) 0
  simp only [Nat.cast_zero, neg_zero, pow_zero, one_mul] at hinterp
  refine ⟨hp2, 3, hf, χ₃, 6, 6, 1, hq, hq_le, hw, 15, by decide, hF_odd, by decide,
    hprim, isPRootOfUnity_one 5, hrange_eq, ?_⟩
  rw [hIcc_eq, hrange_eq, hinterp]
  intro heq
  have h0 : 1 + (6 : ℂ_[5]) ^ 15 = 0 := add_left_cancel (heq.trans (add_zero _).symm)
  norm_num at h0

end WitnessesAndCounterexamples

end Papers.arxiv_1201_5490
