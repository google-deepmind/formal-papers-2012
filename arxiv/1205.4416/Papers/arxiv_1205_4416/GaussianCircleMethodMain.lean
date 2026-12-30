/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.CircleMethodReduction
public import Papers.arxiv_1205_4416.GaussianScaleParams
import Papers.arxiv_1205_4416.DirichletFareyCover
import Papers.arxiv_1205_4416.Section7MinorArcs
import Papers.arxiv_1205_4416.Section8MinorArcs
import Papers.arxiv_1205_4416.Section9Assembly
import Papers.arxiv_1205_4416.MainTheoremPipeline
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Gaussian-Windowed Circle-Method Assembly to `MainTheoremStatement v₀` (Theorem 1.2)

Assembles all four analytic pillars of Bourgain–Kontorovich (`arXiv:1205.4416v2`) on the
two-scale Gaussian-windowed product ensemble `spinProdEnsemble R₁ R₂` directly into
**`MainTheoremStatement v₀`** (Theorem 1.2), depending **only** on
`KontorovichOhBisectorCounting`:
- **Section 6** (`Section6ParityArchimedean`, `Section6MajorArcs`, `Section6Assembly`):
  Archimedean lower bound, singular-series lower bound, coprime major-arc approximation,
  negative-tail $L^1$ bound, and Möbius-truncation $L^1$ bounds.
- **Section 7** (`Section7MinorArcs`): small-modulus minor-arc $L^2$ bound `thm:IQ0`.
- **Section 8** (`Section8MinorArcs`): intermediate-modulus minor-arc $L^2$ bound `thm:IQX`.
- **Section 9** (`Section9Assembly`): large-modulus minor-arc $L^2$ bound `thm:IQM`.
- **Coordinate `(0, 1)` swap symmetry**: covers all four coordinates `i : Fin 4` by applying
  the `i ∈ {1, 2, 3}` bound to both `v₀` and `v₀ ∘ Equiv.swap 0 1`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Factored Section 9 Factor Bound & Minor-Arc Three-Regime $L^2$ Saving -/

/-- Uniform Section 9 prefactor constant `A_9` for `P : ScaleParams w₀ hKO`. -/
private noncomputable def section9Const {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) : ℝ :=
  let C_J9 : ℝ := 1 + (8 * P.cV / P.cCurv) ^ 2 * (1 + 16 * P.cV)
  let C_τ : ℝ := Nat.divisorRpowBoundConst P.ε
  let K9 : ℕ := Nat.ceil ((4 * P.cV / P.cCurv) * (1 + 16 * P.cV ^ 2 / P.cCurv ^ 2))
  let C_log : ℝ := 1 + Real.sqrt (1 / P.ε)
  let B_Lmax : ℝ := 6 * C_J9 * (C_log * 2)
  2 * (81 * C_J9 ^ 4 * 512 * C_τ * P.cV ^ (9 / 4 : ℝ)) +
  2 * (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 *
    (C_log * 2) ^ (1 / 2 : ℝ) * (C_τ * P.cV ^ P.ε) * P.cV ^ (9 / 4 : ℝ)) +
  2 * (5000 * C_J9 ^ 4 * P.cV ^ 2) +
  2 * (32 * P.cSpec * (C_τ * P.cV ^ (2 * P.ε)) * 2 ^ P.η₀) +
  2 * (16 * ((2 * K9 + 1 : ℕ) : ℝ) ^ 4 *
    (C_τ * (8 * P.cV * B_Lmax ^ 2) ^ P.ε) ^ 2 *
    (C_τ * (4 * P.cV ^ 2) ^ P.ε) * (C_τ * P.cV ^ (2 * P.ε)) ^ 2 *
    (512 * C_J9 ^ 2 * (C_log * 2) ^ 2 +
      192 * C_J9 * P.cV * (C_log * 2) * (1 + 3 / P.ε)) *
    ((2 / hKO.cMain) * 4 ^ ((1 - P.c₁) * apollonianCriticalExponent - 1)))

private lemma section9Const_nonneg {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) : 0 ≤ section9Const P := by
  unfold section9Const
  have hCv_pos : 0 < P.cV := lt_of_lt_of_le zero_lt_one (by rw [P.hC_v_eq]; exact le_max_left _ _)
  have hγ8_pos : 0 < P.gamma8 := by
    rw [P.hγ8_eq]; exact lt_min (by linarith only [P.hη₀_pos]) (by norm_num)
  have hε_pos : 0 < P.ε := by rw [P.hε_eq]; have := P.hκ_pos; positivity
  have hCτ_nn : 0 ≤ Nat.divisorRpowBoundConst P.ε := (Nat.divisorRpowBoundConst_pos hε_pos).le
  have := P.hcCurv; have := P.hC_spec; have := hKO.hcMain
  positivity

/-- Bounds the 5-term Section 9 prefactor by `section9Const P * N^(-η_min)`. -/
private lemma section9_five_terms_le {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) {N : ℕ} (F : LargeScaleFacts P N) :
    let η_min : ℝ := min (P.κ * P.gamma8 / 2)
      (min (P.η₀ / 4) (min (((1 - P.c₁) * apollonianCriticalExponent - 1) / 200) (1 / 20 : ℝ)))
    let C_J9 : ℝ := 1 + (8 * P.cV / P.cCurv) ^ 2 * (1 + 16 * P.cV)
    let C_τ : ℝ := Nat.divisorRpowBoundConst P.ε
    let K9 : ℕ := Nat.ceil ((4 * P.cV / P.cCurv) * (1 + 16 * P.cV ^ 2 / P.cCurv ^ 2))
    let logT : ℝ := 1 + Real.sqrt (Real.log (2 + (N : ℝ)))
    let L_max : ℝ := 6 * C_J9 * (F.U : ℝ) * F.T * logT
    2 * (F.U : ℝ) ^ 2 *
      (81 * C_J9 ^ 4 * 512 * C_τ * (F.U : ℝ) ^ 7 * (F.T * F.X) ^ P.ε *
          (P.cV * F.T) ^ (9 / 4 : ℝ) * F.T ^ (11 / 4 : ℝ) * F.X ^ (-(1 / 4 : ℝ)) +
       81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 * (F.U : ℝ) ^ 8 *
          logT ^ (1 / 2 : ℝ) * (C_τ * (P.cV * F.T) ^ P.ε) * (P.cV * F.T) ^ (9 / 4 : ℝ) *
          F.T ^ (13 / 4 : ℝ) * F.X ^ (-(1 / 4 : ℝ)) +
       5000 * C_J9 ^ 4 * P.cV ^ 2 * (F.U : ℝ) ^ 2 * (2 + (N : ℝ)) ^ (-(10 : ℝ)) +
       32 * P.cSpec * (C_τ * (P.cV * F.T) ^ (2 * P.ε)) * (F.xNat : ℝ) ^ (-P.η₀) +
       16 * ((2 * K9 + 1 : ℕ) : ℝ) ^ 4 *
          (C_τ * (8 * P.cV * F.T * L_max ^ 2) ^ P.ε) ^ 2 *
          (C_τ * (4 * (P.cV * F.T) ^ 2) ^ P.ε) * (C_τ * (P.cV * F.T) ^ (2 * P.ε)) ^ 2 *
          (512 * C_J9 ^ 2 * (F.U : ℝ) ^ 2 * logT ^ 2 +
            192 * C_J9 * P.cV * (F.U : ℝ) * logT * (1 + Real.log ((F.mNat + 1 : ℕ) : ℝ))) *
          (F.T / ((apollonianSpinBall F.R₂).card : ℝ))) ≤
    section9Const P * (N : ℝ) ^ (-η_min) := by
  intro η_min C_J9 C_τ K9 logT L_max
  set C_log : ℝ := 1 + Real.sqrt (1 / P.ε)
  set B_Lmax : ℝ := 6 * C_J9 * (C_log * 2)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := F.hN2; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hT_pos : 0 < F.T := by linarith only [F.hT_ge2]
  have hX_pos : 0 < F.X := by linarith only [F.hX_ge2]
  have hCv_ge1 : 1 ≤ P.cV := by rw [P.hC_v_eq]; exact le_max_left _ _
  have hCv_pos : 0 < P.cV := by linarith only [hCv_ge1]
  have hγ8_pos : 0 < P.gamma8 := by
    rw [P.hγ8_eq]; exact lt_min (by linarith only [P.hη₀_pos]) (by norm_num)
  have hγ8_le : P.gamma8 ≤ 1 / 25 := by rw [P.hγ8_eq]; exact min_le_right _ _
  have hε_pos : 0 < P.ε := by rw [P.hε_eq]; have := P.hκ_pos; positivity
  have hηU_le : P.etaU ≤ 1 / 100000 := by
    rw [P.hηU_eq]; nlinarith only [P.hκ_pos, P.hκ_small, hγ8_pos, hγ8_le]
  have hε_le : P.ε ≤ 1 / 10000000 := by
    rw [P.hε_eq]; nlinarith only [P.hκ_pos, P.hκ_small, hγ8_pos, hγ8_le]
  have hCτ_nn : 0 ≤ C_τ := (Nat.divisorRpowBoundConst_pos hε_pos).le
  have hCJ9_pos : 0 < C_J9 := by dsimp only [C_J9]; have := P.hcCurv; positivity
  have hClog_pos : 0 < C_log := by dsimp only [C_log]; positivity
  have hBL_pos : 0 < B_Lmax := by dsimp only [B_Lmax]; positivity
  have hη_120 : η_min ≤ 1 / 20 := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _))
  have hX_inv4 : F.X ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-(99 / 800 : ℝ)) := by
    calc F.X ^ (-(1 / 4 : ℝ))
        ≤ ((N : ℝ) ^ (99 / 200 : ℝ)) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) F.hX_lo (by norm_num)
      _ = (N : ℝ) ^ (-(99 / 800 : ℝ)) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
  have hTX_le_N : F.T * F.X ≤ (N : ℝ) := by
    rw [← F.hexp_eq_T, F.hTX_eq_M]
    exact F.hM_hi.trans
      ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)).trans (Real.rpow_one _).le)
  have hlogT_le : logT ≤ (C_log * 2) * (N : ℝ) ^ P.ε := by
    have h2N : 2 + (N : ℝ) ≤ 3 * (N : ℝ) := by linarith only [hN_ge1]
    have h1 : Real.log (2 + (N : ℝ)) ≤ (1 / P.ε) * (2 + (N : ℝ)) ^ P.ε :=
      log_le_inv_mul_rpow hε_pos (by linarith only [hN_ge1])
    have h3 : (3 : ℝ) ^ P.ε ≤ 4 := by
      have h31 : (3 : ℝ) ^ P.ε ≤ (3 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε_le])
      rw [Real.rpow_one] at h31; linarith only [h31]
    have h2 : (2 + (N : ℝ)) ^ P.ε ≤ 4 * (N : ℝ) ^ P.ε := by
      calc (2 + (N : ℝ)) ^ P.ε
          ≤ (3 * (N : ℝ)) ^ P.ε := Real.rpow_le_rpow (by positivity) h2N hε_pos.le
        _ = (3 : ℝ) ^ P.ε * (N : ℝ) ^ P.ε := Real.mul_rpow (by norm_num) hN_pos.le
        _ ≤ 4 * (N : ℝ) ^ P.ε := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hsqN : Real.sqrt ((N : ℝ) ^ P.ε) = (N : ℝ) ^ (P.ε / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; ring_nf
    have hsq : Real.sqrt (Real.log (2 + (N : ℝ))) ≤
        Real.sqrt (1 / P.ε) * 2 * (N : ℝ) ^ (P.ε / 2) := by
      calc Real.sqrt (Real.log (2 + (N : ℝ)))
          ≤ Real.sqrt ((1 / P.ε) * (4 * (N : ℝ) ^ P.ε)) :=
            Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
        _ = Real.sqrt (1 / P.ε) * Real.sqrt 4 * Real.sqrt ((N : ℝ) ^ P.ε) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]; ring
        _ = Real.sqrt (1 / P.ε) * 2 * (N : ℝ) ^ (P.ε / 2) := by
            rw [show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hsqN]
    have hN_half_le : (N : ℝ) ^ (P.ε / 2) ≤ (N : ℝ) ^ P.ε :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hε_pos])
    have h1_le : (1 : ℝ) ≤ 2 * (N : ℝ) ^ P.ε := by
      linarith only [Real.one_le_rpow hN_ge1 hε_pos.le]
    have hsq2 := mul_le_mul_of_nonneg_left hN_half_le (by positivity : 0 ≤ Real.sqrt (1 / P.ε) * 2)
    dsimp only [logT, C_log]
    linarith only [hsq, hsq2, h1_le]
  -- Term 9a: off-diagonal
  have ht9a : 2 * (F.U : ℝ) ^ 2 * (81 * C_J9 ^ 4 * 512 * C_τ * (F.U : ℝ) ^ 7 *
        (F.T * F.X) ^ P.ε * (P.cV * F.T) ^ (9 / 4 : ℝ) * F.T ^ (11 / 4 : ℝ) *
        F.X ^ (-(1 / 4 : ℝ))) ≤
      2 * (81 * C_J9 ^ 4 * 512 * C_τ * P.cV ^ (9 / 4 : ℝ)) * (N : ℝ) ^ (-η_min) := by
    rw [Real.mul_rpow hCv_pos.le hT_pos.le]
    have h1 : (F.U : ℝ) ^ 2 * (F.U : ℝ) ^ 7 * (F.T * F.X) ^ P.ε * F.T ^ (9 / 4 : ℝ) *
          F.T ^ (11 / 4 : ℝ) * F.X ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-η_min) := by
      calc _ ≤ ((N : ℝ) ^ P.etaU) ^ 2 * ((N : ℝ) ^ P.etaU) ^ 7 * (N : ℝ) ^ P.ε *
              ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (9 / 4 : ℝ) *
              ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (11 / 4 : ℝ) * (N : ℝ) ^ (-(99 / 800 : ℝ)) := by
            gcongr
            · exact F.hU_hi
            · exact F.hU_hi
            · exact F.hT_hi
            · exact F.hT_hi
        _ = (N : ℝ) ^ (9 * P.etaU + P.ε + 5 / 100 - 99 / 800 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 7,
              ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
        _ ≤ (N : ℝ) ^ (-η_min) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hηU_le, hε_le, hη_120])
    calc _ = (2 * (81 * C_J9 ^ 4 * 512 * C_τ * P.cV ^ (9 / 4 : ℝ))) *
            ((F.U : ℝ) ^ 2 * (F.U : ℝ) ^ 7 * (F.T * F.X) ^ P.ε * F.T ^ (9 / 4 : ℝ) *
              F.T ^ (11 / 4 : ℝ) * F.X ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Term 9b: diagonal Δ ≠ 0
  have ht9b : 2 * (F.U : ℝ) ^ 2 * (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 *
        (F.U : ℝ) ^ 8 * logT ^ (1 / 2 : ℝ) * (C_τ * (P.cV * F.T) ^ P.ε) *
        (P.cV * F.T) ^ (9 / 4 : ℝ) * F.T ^ (13 / 4 : ℝ) * F.X ^ (-(1 / 4 : ℝ))) ≤
      2 * (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 *
        (C_log * 2) ^ (1 / 2 : ℝ) * (C_τ * P.cV ^ P.ε) * P.cV ^ (9 / 4 : ℝ)) *
        (N : ℝ) ^ (-η_min) := by
    rw [Real.mul_rpow hCv_pos.le hT_pos.le, Real.mul_rpow hCv_pos.le hT_pos.le]
    have hlogT_half : logT ^ (1 / 2 : ℝ) ≤ (C_log * 2) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (P.ε / 2) := by
      calc logT ^ (1 / 2 : ℝ)
          ≤ ((C_log * 2) * (N : ℝ) ^ P.ε) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hlogT_le (by norm_num)
        _ = (C_log * 2) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ P.ε) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (C_log * 2) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (P.ε / 2) := by
            rw [← Real.rpow_mul hN_pos.le]; ring_nf
    have h1 : (F.U : ℝ) ^ 2 * (F.U : ℝ) ^ 8 * (N : ℝ) ^ (P.ε / 2) * F.T ^ P.ε *
          F.T ^ (9 / 4 : ℝ) * F.T ^ (13 / 4 : ℝ) * F.X ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-η_min) := by
      calc _ ≤ ((N : ℝ) ^ P.etaU) ^ 2 * ((N : ℝ) ^ P.etaU) ^ 8 * (N : ℝ) ^ (P.ε / 2) *
              ((N : ℝ) ^ (1 / 100 : ℝ)) ^ P.ε *
              ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (9 / 4 : ℝ) *
              ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (13 / 4 : ℝ) * (N : ℝ) ^ (-(99 / 800 : ℝ)) := by
            gcongr
            · exact F.hU_hi
            · exact F.hU_hi
            · exact F.hT_hi
            · exact F.hT_hi
            · exact F.hT_hi
        _ = (N : ℝ) ^ (10 * P.etaU + P.ε / 2 + P.ε / 100 + 11 / 200 - 99 / 800 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 8,
              ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
        _ ≤ (N : ℝ) ^ (-η_min) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hηU_le, hε_le, hη_120])
    have hstep := mul_le_mul_of_nonneg_left hlogT_half (by positivity :
      0 ≤ 2 * (F.U : ℝ) ^ 2 * (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 *
        (F.U : ℝ) ^ 8) * (C_τ * (P.cV ^ P.ε * F.T ^ P.ε)) *
        (P.cV ^ (9 / 4 : ℝ) * F.T ^ (9 / 4 : ℝ)) * F.T ^ (13 / 4 : ℝ) *
        F.X ^ (-(1 / 4 : ℝ)))
    calc _ ≤ (2 * (81 * C_J9 ^ 4 * 2 * (6 * C_J9) ^ (1 / 2 : ℝ) * 512 *
            (C_log * 2) ^ (1 / 2 : ℝ) * (C_τ * P.cV ^ P.ε) * P.cV ^ (9 / 4 : ℝ))) *
          ((F.U : ℝ) ^ 2 * (F.U : ℝ) ^ 8 * (N : ℝ) ^ (P.ε / 2) * F.T ^ P.ε *
            F.T ^ (9 / 4 : ℝ) * F.T ^ (13 / 4 : ℝ) * F.X ^ (-(1 / 4 : ℝ))) := by
          linarith only [hstep]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Term 9c: Gaussian tail
  have ht9c : 2 * (F.U : ℝ) ^ 2 * (5000 * C_J9 ^ 4 * P.cV ^ 2 * (F.U : ℝ) ^ 2 *
        (2 + (N : ℝ)) ^ (-(10 : ℝ))) ≤
      2 * (5000 * C_J9 ^ 4 * P.cV ^ 2) * (N : ℝ) ^ (-η_min) := by
    have h2N : (2 + (N : ℝ)) ^ (-(10 : ℝ)) ≤ (N : ℝ) ^ (-(10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hN_pos (by linarith only) (by norm_num)
    have h1 : (F.U : ℝ) ^ 2 * (F.U : ℝ) ^ 2 * (2 + (N : ℝ)) ^ (-(10 : ℝ)) ≤ (N : ℝ) ^ (-η_min) := by
      calc _ ≤ ((N : ℝ) ^ P.etaU) ^ 2 * ((N : ℝ) ^ P.etaU) ^ 2 * (N : ℝ) ^ (-(10 : ℝ)) := by
            gcongr
            · exact F.hU_hi
            · exact F.hU_hi
        _ = (N : ℝ) ^ (4 * P.etaU - 10 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
        _ ≤ (N : ℝ) ^ (-η_min) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hηU_le, hη_120])
    calc _ = (2 * (5000 * C_J9 ^ 4 * P.cV ^ 2)) *
            ((F.U : ℝ) ^ 2 * (F.U : ℝ) ^ 2 * (2 + (N : ℝ)) ^ (-(10 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Term 9d: diagonal (0, 0) via hspec
  have ht9d : 2 * (F.U : ℝ) ^ 2 * (32 * P.cSpec * (C_τ * (P.cV * F.T) ^ (2 * P.ε)) *
        (F.xNat : ℝ) ^ (-P.η₀)) ≤
      2 * (32 * P.cSpec * (C_τ * P.cV ^ (2 * P.ε)) * 2 ^ P.η₀) * (N : ℝ) ^ (-η_min) := by
    rw [Real.mul_rpow hCv_pos.le hT_pos.le]
    have hXη : (F.xNat : ℝ) ^ (-P.η₀) ≤ 2 ^ P.η₀ * (N : ℝ) ^ (-(99 / 200 * P.η₀)) := by
      have hlo : (1 / 2 : ℝ) * (N : ℝ) ^ (99 / 200 : ℝ) ≤ (F.xNat : ℝ) := by
        linarith only [F.hXnat_half, F.hX_lo]
      calc (F.xNat : ℝ) ^ (-P.η₀)
          ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (99 / 200 : ℝ)) ^ (-P.η₀) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith only [P.hη₀_pos])
        _ = (1 / 2 : ℝ) ^ (-P.η₀) * ((N : ℝ) ^ (99 / 200 : ℝ)) ^ (-P.η₀) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = 2 ^ P.η₀ * (N : ℝ) ^ (-(99 / 200 * P.η₀)) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
              ← Real.rpow_mul hN_pos.le]; ring_nf
    have hη_d : η_min ≤ P.η₀ / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hγ8_le_η : P.gamma8 ≤ P.η₀ / 100 := by rw [P.hγ8_eq]; exact min_le_left _ _
    have h1 : (F.U : ℝ) ^ 2 * F.T ^ (2 * P.ε) * (N : ℝ) ^ (-(99 / 200 * P.η₀)) ≤
        (N : ℝ) ^ (-η_min) := by
      calc _ ≤ ((N : ℝ) ^ P.etaU) ^ 2 * ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (2 * P.ε) *
            (N : ℝ) ^ (-(99 / 200 * P.η₀)) := by
              gcongr
              · exact F.hU_hi
              · exact F.hT_hi
        _ = (N : ℝ) ^ (2 * P.etaU + 2 * P.ε / 100 - 99 / 200 * P.η₀) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
        _ ≤ (N : ℝ) ^ (-η_min) := by
            apply Real.rpow_le_rpow_of_exponent_le hN_ge1
            rw [P.hηU_eq, P.hε_eq]
            nlinarith only [P.hκ_small, P.hκ_pos, hγ8_le_η, P.hη₀_pos, hη_d]
    have hmul := mul_le_mul_of_nonneg_left hXη (by
      have := P.hC_spec; positivity :
      0 ≤ 2 * (F.U : ℝ) ^ 2 * (32 * P.cSpec * (C_τ * (P.cV ^ (2 * P.ε) * F.T ^ (2 * P.ε)))))
    calc _ ≤ (2 * (32 * P.cSpec * (C_τ * P.cV ^ (2 * P.ε)) * 2 ^ P.η₀)) *
          ((F.U : ℝ) ^ 2 * F.T ^ (2 * P.ε) * (N : ℝ) ^ (-(99 / 200 * P.η₀))) := by
          linarith only [hmul]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by have := P.hC_spec; positivity)
  -- Term 9e: diagonal Δ = 0, ≠ 0 via `T / |B(R₂)|`
  have ht9e : 2 * (F.U : ℝ) ^ 2 *
        (16 * ((2 * K9 + 1 : ℕ) : ℝ) ^ 4 *
          (C_τ * (8 * P.cV * F.T * L_max ^ 2) ^ P.ε) ^ 2 *
          (C_τ * (4 * (P.cV * F.T) ^ 2) ^ P.ε) * (C_τ * (P.cV * F.T) ^ (2 * P.ε)) ^ 2 *
          (512 * C_J9 ^ 2 * (F.U : ℝ) ^ 2 * logT ^ 2 +
            192 * C_J9 * P.cV * (F.U : ℝ) * logT * (1 + Real.log ((F.mNat + 1 : ℕ) : ℝ))) *
          (F.T / ((apollonianSpinBall F.R₂).card : ℝ))) ≤
      2 * (16 * ((2 * K9 + 1 : ℕ) : ℝ) ^ 4 *
        (C_τ * (8 * P.cV * B_Lmax ^ 2) ^ P.ε) ^ 2 *
        (C_τ * (4 * P.cV ^ 2) ^ P.ε) * (C_τ * P.cV ^ (2 * P.ε)) ^ 2 *
        (512 * C_J9 ^ 2 * (C_log * 2) ^ 2 +
          192 * C_J9 * P.cV * (C_log * 2) * (1 + 3 / P.ε)) *
        ((2 / hKO.cMain) * 4 ^ ((1 - P.c₁) * apollonianCriticalExponent - 1))) *
        (N : ℝ) ^ (-η_min) := by
    have hLmax_leN : L_max ≤ B_Lmax * (N : ℝ) := by
      have h1 : L_max ≤ B_Lmax * (N : ℝ) ^ (P.etaU + 1 / 100 + P.ε) := by
        calc L_max = 6 * C_J9 * (F.U : ℝ) * F.T * logT := rfl
          _ ≤ 6 * C_J9 * (N : ℝ) ^ P.etaU * (N : ℝ) ^ (1 / 100 : ℝ) *
                ((C_log * 2) * (N : ℝ) ^ P.ε) := by
              gcongr
              · exact F.hU_hi
              · exact F.hT_hi
          _ = B_Lmax * (N : ℝ) ^ (P.etaU + 1 / 100 + P.ε) := by
              dsimp only [B_Lmax]
              have hadd : (N : ℝ) ^ P.etaU * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ P.ε =
                  (N : ℝ) ^ (P.etaU + 1 / 100 + P.ε) := by
                rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
              linear_combination (6 * C_J9 * (C_log * 2)) * hadd
      exact h1.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hηU_le, hε_le])).trans
          (Real.rpow_one _).le) hBL_pos.le)
    have hfac1 : (8 * P.cV * F.T * L_max ^ 2) ^ P.ε ≤
        (8 * P.cV * B_Lmax ^ 2) ^ P.ε * (N : ℝ) ^ (3 * P.ε) := by
      calc (8 * P.cV * F.T * L_max ^ 2) ^ P.ε
          ≤ (8 * P.cV * (N : ℝ) * (B_Lmax * (N : ℝ)) ^ 2) ^ P.ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε_pos.le
            gcongr; exact F.hT_le_N
        _ = ((8 * P.cV * B_Lmax ^ 2) * (N : ℝ) ^ (3 : ℝ)) ^ P.ε := by
            congr 1; rw [show (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ (3 : ℕ) by norm_cast]; ring
        _ = (8 * P.cV * B_Lmax ^ 2) ^ P.ε * (N : ℝ) ^ (3 * P.ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_pos.le]
    have hfac2 : (4 * (P.cV * F.T) ^ 2) ^ P.ε ≤ (4 * P.cV ^ 2) ^ P.ε * (N : ℝ) ^ (2 * P.ε) := by
      calc (4 * (P.cV * F.T) ^ 2) ^ P.ε
          ≤ ((4 * P.cV ^ 2) * (N : ℝ) ^ (2 : ℝ)) ^ P.ε := by
            apply Real.rpow_le_rpow (by positivity) _ hε_pos.le
            rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) by norm_cast, mul_pow]
            have hT2 : F.T ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr; exact F.hT_le_N
            nlinarith only [hT2, show 0 ≤ 4 * P.cV ^ 2 by positivity]
        _ = (4 * P.cV ^ 2) ^ P.ε * (N : ℝ) ^ (2 * P.ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_pos.le]
    have hfac3 : (P.cV * F.T) ^ (2 * P.ε) ≤ P.cV ^ (2 * P.ε) * (N : ℝ) ^ (2 * P.ε) := by
      rw [Real.mul_rpow hCv_pos.le hT_pos.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT_pos.le F.hT_le_N (by positivity)) (by positivity)
    have hlogM : 1 + Real.log ((F.mNat + 1 : ℕ) : ℝ) ≤ (1 + 3 / P.ε) * (N : ℝ) ^ P.ε := by
      have hM1_le : ((F.mNat + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
        push_cast
        have h1 : (F.mNat : ℝ) ≤ (N : ℝ) := F.hM_hi.trans
          ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)).trans (Real.rpow_one _).le)
        linarith only [h1, hN_ge1]
      have h1 : Real.log ((F.mNat + 1 : ℕ) : ℝ) ≤ (1 / P.ε) * ((F.mNat + 1 : ℕ) : ℝ) ^ P.ε :=
        log_le_inv_mul_rpow hε_pos (by exact_mod_cast (show 1 ≤ F.mNat + 1 by omega))
      have h2ε : (2 : ℝ) ^ P.ε ≤ 3 := by
        have h21 : (2 : ℝ) ^ P.ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε_le])
        rw [Real.rpow_one] at h21; linarith only [h21]
      have h2 : ((F.mNat + 1 : ℕ) : ℝ) ^ P.ε ≤ 3 * (N : ℝ) ^ P.ε := by
        calc ((F.mNat + 1 : ℕ) : ℝ) ^ P.ε
            ≤ (2 * (N : ℝ)) ^ P.ε := Real.rpow_le_rpow (by positivity) hM1_le hε_pos.le
          _ = (2 : ℝ) ^ P.ε * (N : ℝ) ^ P.ε := Real.mul_rpow (by norm_num) hN_pos.le
          _ ≤ 3 * (N : ℝ) ^ P.ε := mul_le_mul_of_nonneg_right h2ε (by positivity)
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ P.ε := Real.one_le_rpow hN_ge1 hε_pos.le
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / P.ε)
      have h5 : (1 + 3 / P.ε) * (N : ℝ) ^ P.ε = (N : ℝ) ^ P.ε + (1 / P.ε) * (3 * (N : ℝ) ^ P.ε) :=
        by ring
      linarith only [h1, h3, h4, h5]
    have hmid : 512 * C_J9 ^ 2 * (F.U : ℝ) ^ 2 * logT ^ 2 +
          192 * C_J9 * P.cV * (F.U : ℝ) * logT * (1 + Real.log ((F.mNat + 1 : ℕ) : ℝ)) ≤
        (512 * C_J9 ^ 2 * (C_log * 2) ^ 2 + 192 * C_J9 * P.cV * (C_log * 2) * (1 + 3 / P.ε)) *
          (N : ℝ) ^ (2 * P.etaU + 2 * P.ε) := by
      have hA : 512 * C_J9 ^ 2 * (F.U : ℝ) ^ 2 * logT ^ 2 ≤
          512 * C_J9 ^ 2 * (C_log * 2) ^ 2 * (N : ℝ) ^ (2 * P.etaU + 2 * P.ε) := by
        calc 512 * C_J9 ^ 2 * (F.U : ℝ) ^ 2 * logT ^ 2
            ≤ 512 * C_J9 ^ 2 * ((N : ℝ) ^ P.etaU) ^ 2 * ((C_log * 2) * (N : ℝ) ^ P.ε) ^ 2 := by
              gcongr; exact F.hU_hi
          _ = 512 * C_J9 ^ 2 * (C_log * 2) ^ 2 * (N : ℝ) ^ (2 * P.etaU + 2 * P.ε) := by
              have hadd : ((N : ℝ) ^ P.etaU) ^ 2 * ((N : ℝ) ^ P.ε) ^ 2 =
                  (N : ℝ) ^ (2 * P.etaU + 2 * P.ε) := by
                rw [← Real.rpow_natCast ((N : ℝ) ^ P.etaU) 2,
                  ← Real.rpow_natCast ((N : ℝ) ^ P.ε) 2,
                  ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
                  ← Real.rpow_add hN_pos]; ring_nf
              linear_combination 512 * C_J9 ^ 2 * (C_log * 2) ^ 2 * hadd
      have hB : 192 * C_J9 * P.cV * (F.U : ℝ) * logT * (1 + Real.log ((F.mNat + 1 : ℕ) : ℝ)) ≤
          192 * C_J9 * P.cV * (C_log * 2) * (1 + 3 / P.ε) * (N : ℝ) ^ (2 * P.etaU + 2 * P.ε) := by
        have hU1 : (N : ℝ) ^ P.etaU ≤ (N : ℝ) ^ (2 * P.etaU) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by
            have : 0 < P.etaU := by rw [P.hηU_eq]; have := P.hκ_pos; positivity
            linarith only [this])
        calc _ ≤ 192 * C_J9 * P.cV * (N : ℝ) ^ (2 * P.etaU) *
                ((C_log * 2) * (N : ℝ) ^ P.ε) * ((1 + 3 / P.ε) * (N : ℝ) ^ P.ε) := by
              gcongr; exact F.hU_hi.trans hU1
          _ = 192 * C_J9 * P.cV * (C_log * 2) * (1 + 3 / P.ε) *
                (N : ℝ) ^ (2 * P.etaU + 2 * P.ε) := by
              have hadd : (N : ℝ) ^ (2 * P.etaU) * (N : ℝ) ^ P.ε * (N : ℝ) ^ P.ε =
                  (N : ℝ) ^ (2 * P.etaU + 2 * P.ε) := by
                rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
              linear_combination 192 * C_J9 * P.cV * (C_log * 2) * (1 + 3 / P.ε) * hadd
      linarith only [hA, hB]
    have hTB2 : F.T / ((apollonianSpinBall F.R₂).card : ℝ) ≤
        ((2 / hKO.cMain) * 4 ^ ((1 - P.c₁) * apollonianCriticalExponent - 1)) *
          (N : ℝ) ^ (-(((1 - P.c₁) * apollonianCriticalExponent - 1) / 100)) := by
      set β₂ : ℝ := (1 - P.c₁) * apollonianCriticalExponent - 1
      have hβ₂_pos : 0 < β₂ := by dsimp only [β₂]; linarith only [P.hc₁_δ]
      have hexpB2 : Real.exp (apollonianCriticalExponent * F.R₂) =
          F.T ^ ((1 - P.c₁) * apollonianCriticalExponent) := by
        rw [F.hR₂_eq, F.hR_eq,
          show apollonianCriticalExponent * ((1 - P.c₁) * Real.log F.T) =
            Real.log F.T * ((1 - P.c₁) * apollonianCriticalExponent) by ring,
          Real.exp_mul, Real.exp_log hT_pos]
      have hB2_lb' : (hKO.cMain / 2) * F.T ^ ((1 - P.c₁) * apollonianCriticalExponent) ≤
          ((apollonianSpinBall F.R₂).card : ℝ) := by rw [← hexpB2]; exact F.hB2_lb
      have hdiv : F.T / ((apollonianSpinBall F.R₂).card : ℝ) ≤ (2 / hKO.cMain) * F.T ^ (-β₂) := by
        calc F.T / ((apollonianSpinBall F.R₂).card : ℝ)
            ≤ F.T / ((hKO.cMain / 2) * F.T ^ ((1 - P.c₁) * apollonianCriticalExponent)) :=
              div_le_div_of_nonneg_left hT_pos.le (by have := hKO.hcMain; positivity) hB2_lb'
          _ = (2 / hKO.cMain) * (F.T / F.T ^ ((1 - P.c₁) * apollonianCriticalExponent)) := by ring
          _ = (2 / hKO.cMain) * F.T ^ (-β₂) := by
              congr 1
              calc F.T / F.T ^ ((1 - P.c₁) * apollonianCriticalExponent)
                  = F.T ^ (1 : ℝ) / F.T ^ ((1 - P.c₁) * apollonianCriticalExponent) := by
                    rw [Real.rpow_one]
                _ = F.T ^ (1 - (1 - P.c₁) * apollonianCriticalExponent) :=
                    (Real.rpow_sub hT_pos _ _).symm
                _ = F.T ^ (-β₂) := by congr 1; dsimp only [β₂]; ring
      have hTβ : F.T ^ (-β₂) ≤ 4 ^ β₂ * (N : ℝ) ^ (-(β₂ / 100)) := by
        calc F.T ^ (-β₂)
            ≤ ((1 / 4 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ)) ^ (-β₂) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) F.hT_lo (by linarith only [hβ₂_pos])
          _ = (1 / 4 : ℝ) ^ (-β₂) * ((N : ℝ) ^ (1 / 100 : ℝ)) ^ (-β₂) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = 4 ^ β₂ * (N : ℝ) ^ (-(β₂ / 100)) := by
              rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
                ← Real.rpow_mul hN_pos.le]; ring_nf
      calc F.T / ((apollonianSpinBall F.R₂).card : ℝ)
          ≤ (2 / hKO.cMain) * F.T ^ (-β₂) := hdiv
        _ ≤ (2 / hKO.cMain) * (4 ^ β₂ * (N : ℝ) ^ (-(β₂ / 100))) :=
            mul_le_mul_of_nonneg_left hTβ (by have := hKO.hcMain; positivity)
        _ = ((2 / hKO.cMain) * 4 ^ β₂) * (N : ℝ) ^ (-(β₂ / 100)) := by ring
    have hη_B2 : η_min ≤ ((1 - P.c₁) * apollonianCriticalExponent - 1) / 200 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hexp_9e : (N : ℝ) ^ (2 * P.etaU + 6 * P.ε + 2 * P.ε + 4 * P.ε + (2 * P.etaU + 2 * P.ε) -
          ((1 - P.c₁) * apollonianCriticalExponent - 1) / 100) ≤ (N : ℝ) ^ (-η_min) := by
      apply Real.rpow_le_rpow_of_exponent_le hN_ge1
      have h1 : 4 * P.etaU + 14 * P.ε ≤ P.κ := by
        rw [P.hηU_eq, P.hε_eq]; nlinarith only [P.hκ_pos, hγ8_pos, hγ8_le]
      linarith only [h1, P.hκ_B2, hη_B2, P.hc₁_δ]
    have hstep :
        2 * (F.U : ℝ) ^ 2 *
          (16 * ((2 * K9 + 1 : ℕ) : ℝ) ^ 4 *
            (C_τ * (8 * P.cV * F.T * L_max ^ 2) ^ P.ε) ^ 2 *
            (C_τ * (4 * (P.cV * F.T) ^ 2) ^ P.ε) * (C_τ * (P.cV * F.T) ^ (2 * P.ε)) ^ 2 *
            (512 * C_J9 ^ 2 * (F.U : ℝ) ^ 2 * logT ^ 2 +
              192 * C_J9 * P.cV * (F.U : ℝ) * logT * (1 + Real.log ((F.mNat + 1 : ℕ) : ℝ))) *
            (F.T / ((apollonianSpinBall F.R₂).card : ℝ))) ≤
        2 * ((N : ℝ) ^ P.etaU) ^ 2 *
          (16 * ((2 * K9 + 1 : ℕ) : ℝ) ^ 4 *
            (C_τ * ((8 * P.cV * B_Lmax ^ 2) ^ P.ε * (N : ℝ) ^ (3 * P.ε))) ^ 2 *
            (C_τ * ((4 * P.cV ^ 2) ^ P.ε * (N : ℝ) ^ (2 * P.ε))) *
            (C_τ * (P.cV ^ (2 * P.ε) * (N : ℝ) ^ (2 * P.ε))) ^ 2 *
            ((512 * C_J9 ^ 2 * (C_log * 2) ^ 2 +
                192 * C_J9 * P.cV * (C_log * 2) * (1 + 3 / P.ε)) *
              (N : ℝ) ^ (2 * P.etaU + 2 * P.ε)) *
            (((2 / hKO.cMain) * 4 ^ ((1 - P.c₁) * apollonianCriticalExponent - 1)) *
              (N : ℝ) ^ (-(((1 - P.c₁) * apollonianCriticalExponent - 1) / 100)))) := by
      gcongr
      exact F.hU_hi
    have hrpow_comb :
        ((N : ℝ) ^ P.etaU) ^ 2 * ((N : ℝ) ^ (3 * P.ε)) ^ 2 * (N : ℝ) ^ (2 * P.ε) *
          ((N : ℝ) ^ (2 * P.ε)) ^ 2 * (N : ℝ) ^ (2 * P.etaU + 2 * P.ε) *
          (N : ℝ) ^ (-(((1 - P.c₁) * apollonianCriticalExponent - 1) / 100)) =
        (N : ℝ) ^ (2 * P.etaU + 6 * P.ε + 2 * P.ε + 4 * P.ε + (2 * P.etaU + 2 * P.ε) -
          ((1 - P.c₁) * apollonianCriticalExponent - 1) / 100) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
        ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
    refine (hstep.trans (le_of_eq ?_)).trans
      (mul_le_mul_of_nonneg_left hexp_9e (by have := hKO.hcMain; positivity))
    linear_combination (2 * (16 * ((2 * K9 + 1 : ℕ) : ℝ) ^ 4 *
      (C_τ * (8 * P.cV * B_Lmax ^ 2) ^ P.ε) ^ 2 *
      (C_τ * (4 * P.cV ^ 2) ^ P.ε) * (C_τ * P.cV ^ (2 * P.ε)) ^ 2 *
      (512 * C_J9 ^ 2 * (C_log * 2) ^ 2 + 192 * C_J9 * P.cV * (C_log * 2) * (1 + 3 / P.ε)) *
      ((2 / hKO.cMain) * 4 ^ ((1 - P.c₁) * apollonianCriticalExponent - 1)))) * hrpow_comb
  unfold section9Const
  linarith only [ht9a, ht9b, ht9c, ht9d, ht9e]

/-- Combines Sections 7, 8, and 9 via `intervalIntegral_le_three_regime_farey_sum` into a single
uniform power-saving minor-arc $L^2$ bound at scale `N`. -/
private lemma dyadic_minorArc_L2_saving {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (hdesc : descartesForm w₀ = 0)
    (hprim : Int.gcd (w₀ 0) (Int.gcd (w₀ 1) (Int.gcd (w₀ 2) (w₀ 3))) = 1)
    (hsum : 0 < w₀ 0 + w₀ 1 + w₀ 2 + w₀ 3) (hneg : ∃ i₀ : Fin 4, w₀ i₀ < 0)
    (P : ScaleParams w₀ hKO) :
    let η_min : ℝ := min (P.κ * P.gamma8 / 2)
      (min (P.η₀ / 4) (min (((1 - P.c₁) * apollonianCriticalExponent - 1) / 200) (1 / 20 : ℝ)))
    ∃ C_min : ℝ, 0 ≤ C_min ∧
      ∀ (N : ℕ) (F : LargeScaleFacts P N),
        ∫ θ in (0 : ℝ)..1,
          ‖1 - fareySpike F.Q₀ (N : ℝ) F.K₀ θ‖ ^ 2 *
            ‖gaussProdExpSumMain w₀ P.cCurv F.R₁ F.R₂ F.X F.U θ‖ ^ 2 ≤
        C_min * (N : ℝ) * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 * (N : ℝ) ^ (-η_min) := by
  intro η_min
  have hCv_ge1 : 1 ≤ P.cV := by rw [P.hC_v_eq]; exact le_max_left _ _
  have hCv_pos : 0 < P.cV := by linarith only [hCv_ge1]
  have hγ8_pos : 0 < P.gamma8 := by
    rw [P.hγ8_eq]; exact lt_min (by linarith only [P.hη₀_pos]) (by norm_num)
  have hγ8_le : P.gamma8 ≤ 1 / 25 := by rw [P.hγ8_eq]; exact min_le_right _ _
  have hε_pos : 0 < P.ε := by rw [P.hε_eq]; have := P.hκ_pos; positivity
  have hprim_p : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ w₀ j := by
    intro p hp; by_contra hall; push Not at hall
    have hd : p ∣ Int.gcd (w₀ 0) (Int.gcd (w₀ 1) (Int.gcd (w₀ 2) (w₀ 3))) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp (hall 0))
        (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 1))
          (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 2)) (Int.natCast_dvd.mp (hall 3))))
    rw [hprim] at hd; exact hp.not_dvd_one hd
  set C_B : ℝ := hKO.cMain + hKO.cErr
  have hCB_pos : 0 < C_B := by have := hKO.hcMain; have := hKO.hcErr; positivity
  let K_curv : ℝ := 8 * P.cV / P.cCurv
  let C_7 : ℝ := (2 / P.cCurv) * (1 + K_curv ^ 2 * (1 + 8 * P.cV)) ^ 2
  let A_7 : ℝ := 4 * C_7 ^ 2
  let C_J8 : ℝ := 1 + (8 * P.cV / P.cCurv) ^ 2 * (1 + 8 * P.cV)
  let C_τ : ℝ := Nat.divisorRpowBoundConst P.ε
  let C16 : ℝ := Nat.divisorRpowBoundConst (1 / 16 : ℝ)
  let C_8 : ℝ := (4 / P.cCurv) * C_J8 ^ 4 *
    (12 * P.cSpec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5)
  let A_8 : ℝ := C_8 * (1 + 1 / P.ε) * (2 * P.cV) ^ (10 * P.ε) * 2 ^ P.gamma8 * 2
  let A_9 : ℝ := section9Const P
  let C_min : ℝ := C_B ^ 4 * (A_7 + A_8 + A_9)
  have hCτ_nn : 0 ≤ C_τ := (Nat.divisorRpowBoundConst_pos hε_pos).le
  have hC16_nn : 0 ≤ C16 := (Nat.divisorRpowBoundConst_pos (by norm_num : (0 : ℝ) < 1 / 16)).le
  have hA9_nn : 0 ≤ A_9 := section9Const_nonneg P
  have hCmin_nn : 0 ≤ C_min := by
    have := P.hcCurv; have := P.hC_spec; have := hKO.hcMain; positivity
  refine ⟨C_min, hCmin_nn, fun N F ↦ ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := F.hN2; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hT_pos : 0 < F.T := by linarith only [F.hT_ge2]
  have hX_pos : 0 < F.X := by linarith only [F.hX_ge2]
  have hK₀_pos : 0 < F.K₀ := by linarith only [F.hK₀_ge2]
  have hQ₀_ge2 : 2 ≤ F.Q₀ := le_trans (by norm_num) F.hQ₀_ge
  have hQ₀_ge1 : 1 ≤ F.Q₀ := by omega
  let g_int : ℝ → ℝ := fun θ ↦
    ‖1 - fareySpike F.Q₀ (N : ℝ) F.K₀ θ‖ ^ 2 *
      ‖gaussProdExpSumMain w₀ P.cCurv F.R₁ F.R₂ F.X F.U θ‖ ^ 2
  have hg_cont : Continuous g_int :=
    ((continuous_const.sub (fareySpike_continuous F.Q₀ (N : ℝ) F.K₀)).norm.pow 2).mul
      ((gaussProdExpSumMain_continuous w₀ P.cCurv F.R₁ F.R₂ hX_pos F.U).norm.pow 2)
  have hg_nn : ∀ θ, 0 ≤ g_int θ := fun θ ↦ by dsimp only [g_int]; positivity
  have hg_wrap : ∀ β ∈ Set.Icc (-(1 / (F.mNat : ℝ))) 0, g_int (β + 1) = g_int β := by
    intro β hβ; dsimp only [g_int]
    rw [fareySpike_wrap_eq hQ₀_ge2 hN_pos hK₀_pos F.hM_ge2 F.hsep hβ,
      gaussProdExpSumMain_periodic]
  have hsplit := intervalIntegral_le_three_regime_farey_sum hQ₀_ge1 F.hQ₀_le_Xnat F.hXnat_le_M
    F.hM_ge2 g_int hg_cont hg_nn hg_wrap
  simp_rw [← F.hN_div_X] at hsplit
  set Tdelta1 : ℝ :=
    ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ) /
      Real.exp (F.R₁ + F.R₂)
  have hTdelta1_sq : Tdelta1 ^ 2 ≤ C_B ^ 4 * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 := by
    have hle : Tdelta1 ≤ C_B ^ 2 * F.T ^ (apollonianCriticalExponent - 1) := by
      dsimp only [Tdelta1]; rw [F.hexp_eq_T]
      calc ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ) / F.T
          ≤ (C_B ^ 2 * F.T ^ apollonianCriticalExponent) / F.T :=
            div_le_div_of_nonneg_right (ball_prod_le F) hT_pos.le
        _ = C_B ^ 2 * F.T ^ (apollonianCriticalExponent - 1) := by
            rw [Real.rpow_sub hT_pos, Real.rpow_one]; ring
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ Tdelta1) hle 2
    linarith only [h1, show (C_B ^ 2 * F.T ^ (apollonianCriticalExponent - 1)) ^ 2 =
      C_B ^ 4 * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 by ring]
  have hcurv_ub := curv_ub_of_scaleParams P F.R₁ F.R₂
  -- Section 7
  have hS7_raw := section7_minorArc_I_Q0_le hdesc hsum hprim_p P.hcCurv
    (by linarith only [F.hX_ge2]) hN_pos hK₀_pos hCv_pos F.hTX hcurv_ub hQ₀_ge2
    ((show (F.Q₀ : ℝ) ≤ (F.xNat : ℝ) by exact_mod_cast F.hQ₀_le_Xnat).trans F.hXnat_le)
    F.hdisj F.hKM (U := F.U)
  have hS7 : ∑ q ∈ Finset.Ico 1 F.Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * ((N : ℝ) / F.X))))..(1 / ((q : ℝ) * ((N : ℝ) / F.X))),
            g_int ((r : ℝ) / (q : ℝ) + β) ≤
      A_7 * (N : ℝ) * (N : ℝ) ^ (-η_min) * Tdelta1 ^ 2 := by
    have h1 : (F.Q₀ : ℝ) * (F.U : ℝ) ^ 4 / F.K₀ ≤ (N : ℝ) ^ (-η_min) := by
      rw [div_le_iff₀ hK₀_pos]
      calc (F.Q₀ : ℝ) * (F.U : ℝ) ^ 4
          ≤ (N : ℝ) ^ P.κ * ((N : ℝ) ^ P.etaU) ^ 4 := by
            gcongr
            · exact F.hQ₀_hi
            · exact F.hU_hi
        _ = (N : ℝ) ^ (P.κ + 4 * P.etaU) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
            ring_nf
        _ ≤ (N : ℝ) ^ (2 * P.κ - η_min) := by
            apply Real.rpow_le_rpow_of_exponent_le hN_ge1
            have hη1 : η_min ≤ P.κ * P.gamma8 / 2 := min_le_left _ _
            rw [P.hηU_eq]
            nlinarith only [P.hκ_pos, hγ8_pos, hγ8_le, hη1]
        _ = (N : ℝ) ^ (-η_min) * F.K₀ := by
            rw [F.hK₀_eq, ← Real.rpow_add hN_pos]; ring_nf
    refine hS7_raw.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    calc 4 * C_7 ^ 2 * (F.Q₀ : ℝ) * (F.U : ℝ) ^ 4 * ((N : ℝ) / F.K₀)
        = A_7 * (N : ℝ) * ((F.Q₀ : ℝ) * (F.U : ℝ) ^ 4 / F.K₀) := by dsimp only [A_7]; ring
      _ ≤ A_7 * (N : ℝ) * (N : ℝ) ^ (-η_min) := mul_le_mul_of_nonneg_left h1 (by positivity)
  -- Section 8
  have hS8_raw := section8_minorArc_I_QX_of_spec hdesc hsum hprim hε_pos P.hη₀_pos P.hη₀_le1
    P.hC_spec P.hR_min P.hspec P.hcCurv F.hR_ge_min (by linarith only [F.hX_ge2]) hN_pos hK₀_pos
    hCv_ge1 (by rw [← F.hR₁_eq, ← F.hR₂_eq]; exact F.hTX)
    (by rw [← F.hR₁_eq, ← F.hR₂_eq]; exact hcurv_ub)
    hQ₀_ge2 F.hQ₀_le_Xnat F.hXnat_le F.hU_ge1 F.hdisj F.hXnat_exp
    (by rw [← F.hR₁_eq, ← F.hR₂_eq, F.hexp_eq_T]; exact F.hCv_exp)
  have hS8 : ∑ q ∈ Finset.Ico F.Q₀ F.xNat,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * ((N : ℝ) / F.X))))..(1 / ((q : ℝ) * ((N : ℝ) / F.X))),
            g_int ((r : ℝ) / (q : ℝ) + β) ≤
      A_8 * (N : ℝ) * (N : ℝ) ^ (-η_min) * Tdelta1 ^ 2 := by
    have hlogX : 1 + Real.log (F.xNat : ℝ) ≤ (1 + 1 / P.ε) * (N : ℝ) ^ P.ε := by
      have h1 := log_le_inv_mul_rpow hε_pos
        (by exact_mod_cast F.hXnat_ge1 : (1 : ℝ) ≤ (F.xNat : ℝ))
      have h2 : (F.xNat : ℝ) ^ P.ε ≤ (N : ℝ) ^ P.ε :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (F.hXnat_le.trans F.hX_le_N) hε_pos.le
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ P.ε := Real.one_le_rpow hN_ge1 hε_pos.le
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / P.ε)
      linarith only [h1, h3, h4, show (1 + 1 / P.ε) * (N : ℝ) ^ P.ε =
        (N : ℝ) ^ P.ε + 1 / P.ε * (N : ℝ) ^ P.ε by ring]
    have hT10 : (2 * P.cV * Real.exp (F.R₁ + F.R₂)) ^ (10 * P.ε) ≤
        (2 * P.cV) ^ (10 * P.ε) * (N : ℝ) ^ (10 * P.ε) := by
      rw [F.hexp_eq_T, Real.mul_rpow (by positivity) hT_pos.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hT_pos.le F.hT_le_N (by positivity)) (by positivity)
    have hQγ : (F.Q₀ : ℝ) ^ (-P.gamma8) ≤ 2 ^ P.gamma8 * (N : ℝ) ^ (-(P.κ * P.gamma8)) := by
      calc (F.Q₀ : ℝ) ^ (-P.gamma8)
          ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ P.κ) ^ (-P.gamma8) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) F.hQ₀_lo (by linarith only [hγ8_pos])
        _ = (1 / 2 : ℝ) ^ (-P.gamma8) * ((N : ℝ) ^ P.κ) ^ (-P.gamma8) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = 2 ^ P.gamma8 * (N : ℝ) ^ (-(P.κ * P.gamma8)) := by
            rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
              ← Real.rpow_mul hN_pos.le]; ring_nf
    have hexp_s8 : (N : ℝ) ^ (9 * P.etaU + P.ε + 10 * P.ε - P.κ * P.gamma8) ≤
        (N : ℝ) ^ (-η_min) := by
      apply Real.rpow_le_rpow_of_exponent_le hN_ge1
      have hη1 : η_min ≤ P.κ * P.gamma8 / 2 := min_le_left _ _
      rw [P.hηU_eq, P.hε_eq]
      nlinarith only [P.hκ_pos, hγ8_pos, hη1]
    have hfac : C_8 * (F.U : ℝ) ^ 9 * (1 + Real.log (F.xNat : ℝ)) *
          (2 * P.cV * Real.exp (F.R₁ + F.R₂)) ^ (10 * P.ε) * (F.Q₀ : ℝ) ^ (-P.gamma8) ≤
        A_8 * (N : ℝ) ^ (-η_min) := by
      have hC8_nn : 0 ≤ C_8 := by dsimp only [C_8]; have := P.hcCurv; have := P.hC_spec; positivity
      calc _ ≤ C_8 * ((N : ℝ) ^ P.etaU) ^ 9 * ((1 + 1 / P.ε) * (N : ℝ) ^ P.ε) *
              ((2 * P.cV) ^ (10 * P.ε) * (N : ℝ) ^ (10 * P.ε)) *
              (2 ^ P.gamma8 * (N : ℝ) ^ (-(P.κ * P.gamma8))) := by
            gcongr; exact F.hU_hi
        _ = (C_8 * (1 + 1 / P.ε) * (2 * P.cV) ^ (10 * P.ε) * 2 ^ P.gamma8) *
              (N : ℝ) ^ (9 * P.etaU + P.ε + 10 * P.ε - P.κ * P.gamma8) := by
            rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul hN_pos.le]
            have hadd : (N : ℝ) ^ (P.etaU * 9) * (N : ℝ) ^ P.ε * (N : ℝ) ^ (10 * P.ε) *
                (N : ℝ) ^ (-(P.κ * P.gamma8)) =
                (N : ℝ) ^ (9 * P.etaU + P.ε + 10 * P.ε - P.κ * P.gamma8) := by
              rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
            linear_combination (C_8 * (1 + 1 / P.ε) * (2 * P.cV) ^ (10 * P.ε) * 2 ^ P.gamma8) * hadd
        _ ≤ (C_8 * (1 + 1 / P.ε) * (2 * P.cV) ^ (10 * P.ε) * 2 ^ P.gamma8) * (N : ℝ) ^ (-η_min) :=
            mul_le_mul_of_nonneg_left hexp_s8 (by positivity)
        _ ≤ A_8 * (N : ℝ) ^ (-η_min) := by
            dsimp only [A_8]
            have hnn : 0 ≤ C_8 * (1 + 1 / P.ε) * (2 * P.cV) ^ (10 * P.ε) *
                2 ^ P.gamma8 * (N : ℝ) ^ (-η_min) := by positivity
            linarith only [hnn]
    have h1 := hS8_raw
    rw [← F.hR₁_eq, ← F.hR₂_eq, ← P.hγ8_eq] at h1
    refine h1.trans ?_
    calc _ ≤ (A_8 * (N : ℝ) ^ (-η_min)) * (N : ℝ) * Tdelta1 ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hN_pos.le) (sq_nonneg _)
      _ = A_8 * (N : ℝ) * (N : ℝ) ^ (-η_min) * Tdelta1 ^ 2 := by ring
  -- Section 9
  have hB2_pos : 0 < (apollonianSpinBall F.R₂).card := by
    have h1 : (0 : ℝ) < ((apollonianSpinBall F.R₂).card : ℝ) :=
      lt_of_lt_of_le (by have := hKO.hcMain; positivity) F.hB2_lb
    exact_mod_cast h1
  have hspec_X : ∀ r : ℤ,
      (((spinProdEnsemble F.R₁ F.R₂).filter (fun p' ↦
        (spinProdMat F.R₁ F.R₂ p' *ᵥ w₀) 0 ≡ r [ZMOD F.xNat])).card : ℝ) ≤
      P.cSpec * ((spinProdEnsemble F.R₁ F.R₂).card : ℝ) * (F.xNat : ℝ) ^ (-P.η₀) := by
    intro r
    have h := P.hspec F.R F.hR_ge_min F.xNat F.hXnat_ge1 F.hXnat_exp r
    rwa [← F.hR₁_eq, ← F.hR₂_eq] at h
  have hS9_raw := section9_minorArc_I_QM_le hdesc hprim_p hsum hneg hε_pos P.hC_spec P.hcCurv
    (by linarith only [F.hX_ge2]) hN_ge1 hK₀_pos hCv_ge1 F.hTX
    (by rw [F.hexp_eq_T]; exact F.hT_le_N) F.hX_le_N hcurv_ub hQ₀_ge2 F.hXnat_ge1 F.hXnat_half
    F.hTX_eq_M.symm.le F.hU_ge1 F.hdisj
    (by rw [F.hexp_eq_T]; exact F.hsmall_s9) hB2_pos hspec_X
  have hS9 : ∑ q ∈ Finset.Icc F.xNat F.mNat,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * ((N : ℝ) / F.X))))..(1 / ((q : ℝ) * ((N : ℝ) / F.X))),
            g_int ((r : ℝ) / (q : ℝ) + β) ≤
      A_9 * (N : ℝ) * (N : ℝ) ^ (-η_min) * Tdelta1 ^ 2 := by
    have hIcc_eq : Finset.Icc F.xNat F.mNat = Finset.Ico F.xNat (F.mNat + 1) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc_eq]
    have h1 := hS9_raw
    have hTdelta1_eq :
        ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ) / F.T =
        Tdelta1 := by dsimp only [Tdelta1]; rw [F.hexp_eq_T]
    have hfac9 := section9_five_terms_le P F
    dsimp only at h1 hfac9
    rw [F.hexp_eq_T] at h1
    rw [hTdelta1_eq] at h1
    refine h1.trans ?_
    calc _ ≤ (A_9 * (N : ℝ) ^ (-η_min)) * (N : ℝ) * Tdelta1 ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfac9 hN_pos.le) (sq_nonneg _)
      _ = A_9 * (N : ℝ) * (N : ℝ) ^ (-η_min) * Tdelta1 ^ 2 := by ring
  -- Combine all three regimes
  have hA_nn : 0 ≤ A_7 + A_8 + A_9 := by
    have := P.hcCurv; have := P.hC_spec; have := hKO.hcMain; positivity
  calc ∫ θ in (0 : ℝ)..1, g_int θ
      ≤ A_7 * (N : ℝ) * (N : ℝ) ^ (-η_min) * Tdelta1 ^ 2 +
        A_8 * (N : ℝ) * (N : ℝ) ^ (-η_min) * Tdelta1 ^ 2 +
        A_9 * (N : ℝ) * (N : ℝ) ^ (-η_min) * Tdelta1 ^ 2 := by linarith only [hsplit, hS7, hS8, hS9]
    _ = (A_7 + A_8 + A_9) * (N : ℝ) * Tdelta1 ^ 2 * (N : ℝ) ^ (-η_min) := by ring
    _ ≤ (A_7 + A_8 + A_9) * (N : ℝ) * (C_B ^ 4 * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2) *
          (N : ℝ) ^ (-η_min) := by gcongr
    _ = C_min * (N : ℝ) * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 * (N : ℝ) ^ (-η_min) := by
        dsimp only [C_min]; ring

/-! ### 3. Factored Section 6 $L^1$ Error Bounds -/

private lemma dyadic_S1_le {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) {N : ℕ} (F : LargeScaleFacts P N)
    {Z : Finset ℕ} (hZ_sub : ∀ n ∈ Z, 1 ≤ n ∧ (n : ℝ) ≤ (N : ℝ)) :
    let η_l1 : ℝ := min (P.etaU - 2 * P.ε) (P.κ / 4)
    ∑ n ∈ Z, |gaussProdRepCount w₀ P.cCurv F.R₁ F.R₂ F.X n -
        (fourierCoeffUnit (gaussProdExpSumMain w₀ P.cCurv F.R₁ F.R₂ F.X F.U) (n : ℤ)).re| ≤
      (64 * (hKO.cMain + hKO.cErr) ^ 2) * (N : ℝ) *
        F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) := by
  intro η_l1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := F.hN2; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hX_pos : 0 < F.X := by linarith only [F.hX_ge2]
  have hε_pos : 0 < P.ε := by
    have hγ8 : 0 < P.gamma8 := by
      rw [P.hγ8_eq]; exact lt_min (by linarith only [P.hη₀_pos]) (by norm_num)
    rw [P.hε_eq]; have := P.hκ_pos; positivity
  have hsub : Z ⊆ Finset.range (N + 1) := fun n hn ↦ by
    rw [Finset.mem_range]
    have hle : n ≤ N := Nat.cast_le (α := ℝ).mp (hZ_sub n hn).2
    omega
  have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans
    (gaussProdRepCount_sub_main_L1_le w₀ P.cCurv F.R₁ F.R₂ P.hcCurv hX_pos F.hU_ge1 N)
  have hU_inv : 1 / (F.U : ℝ) ≤ 2 * (N : ℝ) ^ (-P.etaU) := by
    calc 1 / (F.U : ℝ) ≤ 1 / ((1 / 2 : ℝ) * (N : ℝ) ^ P.etaU) :=
          one_div_le_one_div_of_le (by positivity) F.hU_lo
      _ = 2 * (N : ℝ) ^ (-P.etaU) := by rw [Real.rpow_neg hN_pos.le]; field_simp
  have hη_le : (N : ℝ) ^ (-P.etaU) ≤ (N : ℝ) ^ (-η_l1) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1
      (by linarith only [min_le_left (P.etaU - 2 * P.ε) (P.κ / 4), hε_pos])
  calc _ ≤ (32 * (1 / (F.U : ℝ))) * (F.X ^ 2 * ((apollonianSpinBall F.R₁).card : ℝ) *
          ((apollonianSpinBall F.R₂).card : ℝ)) := by
        linarith only [h1, show 32 * F.X ^ 2 / (F.U : ℝ) * ((apollonianSpinBall F.R₁).card : ℝ) *
          ((apollonianSpinBall F.R₂).card : ℝ) = (32 * (1 / (F.U : ℝ))) *
          (F.X ^ 2 * ((apollonianSpinBall F.R₁).card : ℝ) *
            ((apollonianSpinBall F.R₂).card : ℝ)) by ring]
    _ ≤ (32 * (2 * (N : ℝ) ^ (-η_l1))) *
          ((hKO.cMain + hKO.cErr) ^ 2 * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1)) :=
        mul_le_mul (by linarith only [hU_inv, hη_le]) (X2_ball_prod_le F)
          (by positivity) (by positivity)
    _ = _ := by ring

private lemma dyadic_S2_le {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (P : ScaleParams w₀ hKO) {N : ℕ} (F : LargeScaleFacts P N)
    {Z : Finset ℕ} (hZ_sub : ∀ n ∈ Z, 1 ≤ n ∧ (n : ℝ) ≤ (N : ℝ))
    (hZ_card : (Z.card : ℝ) ≤ (N : ℝ)) :
    let η_l1 : ℝ := min (P.etaU - 2 * P.ε) (P.κ / 4)
    let Δ_gap : ℝ := (1 - P.c₁) * (apollonianCriticalExponent - hKO.Θ₀)
    let B2_c : ℝ := 10 * P.cSigma * 1025 * (hKO.cMain + hKO.cErr) ^ 2 +
      3 * 4 ^ 8 * (1 + P.cV * (2 / P.cCurv + 30)) * hKO.cMix * 1025 *
        (hKO.cMain + hKO.cErr) * 4 ^ Δ_gap
    ∑ n ∈ Z, ‖majorArcTerm (fareySpike F.Q₀ (N : ℝ) F.K₀)
          (gaussProdExpSumMain w₀ P.cCurv F.R₁ F.R₂ F.X F.U) (n : ℤ) -
        majorArcTerm (fareySpike F.Q₀ (N : ℝ) F.K₀)
          (gaussProdExpSumCop w₀ P.cCurv F.R₁ F.R₂ F.X) (n : ℤ)‖ ≤
      B2_c * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) := by
  intro η_l1 Δ_gap B2_c
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := F.hN2; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hT_pos : 0 < F.T := by linarith only [F.hT_ge2]
  have hγ8_pos : 0 < P.gamma8 := by
    rw [P.hγ8_eq]; exact lt_min (by linarith only [P.hη₀_pos]) (by norm_num)
  have hγ8_le : P.gamma8 ≤ 1 / 25 := by rw [P.hγ8_eq]; exact min_le_right _ _
  have hηU_pos : 0 < P.etaU := by rw [P.hηU_eq]; have := P.hκ_pos; positivity
  have hηU_le : P.etaU ≤ 1 / 100000 := by
    rw [P.hηU_eq]; nlinarith only [P.hκ_pos, P.hκ_small, hγ8_pos, hγ8_le]
  have hε_pos : 0 < P.ε := by rw [P.hε_eq]; have := P.hκ_pos; positivity
  have hQ₀_ge2 : 2 ≤ F.Q₀ := le_trans (by norm_num) F.hQ₀_ge
  have h1 := P.hcop_L1 F.hR₂_nn (by linarith only [F.hX_ge2]) hN_pos (by linarith only [F.hK₀_ge2])
    F.hK₀_le_N F.hTX hQ₀_ge2 F.hU_ge1 F.hdisj Z hZ_sub
  have hX2U : 512 * (F.X ^ 2 / (F.U : ℝ)) + (F.U : ℝ) ≤ 1025 * F.X ^ 2 * (N : ℝ) ^ (-P.etaU) := by
    have hU_pos : (0 : ℝ) < (F.U : ℝ) := by exact_mod_cast (show 0 < F.U by have := F.hU_ge1; omega)
    have h1a : F.X ^ 2 / (F.U : ℝ) ≤ 2 * F.X ^ 2 * (N : ℝ) ^ (-P.etaU) := by
      rw [div_le_iff₀ hU_pos]
      calc F.X ^ 2 = 2 * F.X ^ 2 * (N : ℝ) ^ (-P.etaU) * ((1 / 2 : ℝ) * (N : ℝ) ^ P.etaU) := by
            rw [Real.rpow_neg hN_pos.le]; field_simp
        _ ≤ 2 * F.X ^ 2 * (N : ℝ) ^ (-P.etaU) * (F.U : ℝ) :=
            mul_le_mul_of_nonneg_left F.hU_lo (by positivity)
    have h1b : (F.U : ℝ) ≤ F.X ^ 2 * (N : ℝ) ^ (-P.etaU) := by
      calc (F.U : ℝ) ≤ (N : ℝ) ^ P.etaU := F.hU_hi
        _ ≤ (N : ℝ) ^ (99 / 100 - P.etaU) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hηU_le])
        _ = ((N : ℝ) ^ (99 / 200 : ℝ)) ^ 2 * (N : ℝ) ^ (-P.etaU) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; ring_nf
        _ ≤ F.X ^ 2 * (N : ℝ) ^ (-P.etaU) := by gcongr; exact F.hX_lo
    linarith only [h1a, h1b]
  have htermA : 10 * P.cSigma * (N : ℝ) ^ P.ε * (512 * (F.X ^ 2 / (F.U : ℝ)) + (F.U : ℝ)) *
        ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ) ≤
      (10 * P.cSigma * 1025 * (hKO.cMain + hKO.cErr) ^ 2) * (N : ℝ) *
        F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) := by
    have hexp : (N : ℝ) ^ P.ε * (N : ℝ) ^ (-P.etaU) ≤ (N : ℝ) ^ (-η_l1) := by
      rw [← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1
        (by linarith only [min_le_left (P.etaU - 2 * P.ε) (P.κ / 4), hε_pos])
    have hCσ := P.hC_σ
    calc _ ≤ 10 * P.cSigma * (N : ℝ) ^ P.ε * (1025 * F.X ^ 2 * (N : ℝ) ^ (-P.etaU)) *
          ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ) := by gcongr
      _ = 10 * P.cSigma * 1025 * ((N : ℝ) ^ P.ε * (N : ℝ) ^ (-P.etaU)) *
            (F.X ^ 2 * ((apollonianSpinBall F.R₁).card : ℝ) *
              ((apollonianSpinBall F.R₂).card : ℝ)) := by ring
      _ ≤ 10 * P.cSigma * 1025 * (N : ℝ) ^ (-η_l1) *
            ((hKO.cMain + hKO.cErr) ^ 2 * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1)) := by
          have hX2 := X2_ball_prod_le F
          gcongr
      _ = _ := by ring
  have htermB : ((Z.card : ℝ) / (N : ℝ)) *
        (3 * 4 ^ 8 * (1 + (12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)|) * (2 / P.cCurv + 30))) *
        hKO.cMix * (F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 * (512 * (F.X ^ 2 / (F.U : ℝ)) + (F.U : ℝ)) *
        ((apollonianSpinBall F.R₁).card : ℝ) * Real.exp (hKO.Θ₀ * F.R₂) ≤
      (3 * 4 ^ 8 * (1 + P.cV * (2 / P.cCurv + 30)) * hKO.cMix * 1025 *
          (hKO.cMain + hKO.cErr) * 4 ^ Δ_gap) *
        (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) := by
    have hZN : (Z.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hZ_card
    have hCv_w : 12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)| ≤ P.cV := by
      rw [P.hC_v_eq]; exact le_max_right _ _
    have hQ10K2 : (F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 * (N : ℝ) ^ (-P.etaU) * (N : ℝ) ^ (-(Δ_gap / 100)) ≤
        (N : ℝ) ^ (-η_l1) := by
      calc _ ≤ ((N : ℝ) ^ P.κ) ^ 10 * ((N : ℝ) ^ (2 * P.κ)) ^ 2 * (N : ℝ) ^ (-P.etaU) *
            (N : ℝ) ^ (-(Δ_gap / 100)) := by rw [F.hK₀_eq]; gcongr; exact F.hQ₀_hi
        _ = (N : ℝ) ^ (14 * P.κ - P.etaU - Δ_gap / 100) := by
            rw [← Real.rpow_natCast _ 10, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
        _ ≤ (N : ℝ) ^ (-η_l1) := by
            apply Real.rpow_le_rpow_of_exponent_le hN_ge1
            have hΔ_pos : 0 < Δ_gap :=
              mul_pos (by linarith only [P.hc₁_le]) (sub_pos.mpr hKO.hΘ₀_lt)
            dsimp only [Δ_gap] at hΔ_pos ⊢
            linarith only [min_le_right (P.etaU - 2 * P.ε) (P.κ / 4), P.hκ_gap, hηU_pos, hΔ_pos]
    have hX2T : F.X ^ 2 * F.T ^ apollonianCriticalExponent =
        (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) := by
      have h1' : F.T * F.X ^ 2 = (N : ℝ) := by rw [← F.hexp_eq_T]; exact F.hTX
      rw [Real.rpow_sub hT_pos, Real.rpow_one]; field_simp; nlinarith only [h1']
    have hcCurv := P.hcCurv; have hcMix := hKO.hcMix
    have hCv_pos : 0 < P.cV :=
      lt_of_lt_of_le zero_lt_one (by rw [P.hC_v_eq]; exact le_max_left _ _)
    have hCB_nn : 0 ≤ hKO.cMain + hKO.cErr := by have := hKO.hcMain; have := hKO.hcErr; positivity
    calc _ = ((Z.card : ℝ) / (N : ℝ)) *
          (3 * 4 ^ 8 * (1 + (12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)|) * (2 / P.cCurv + 30))) *
          hKO.cMix * (F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 * (512 * (F.X ^ 2 / (F.U : ℝ)) + (F.U : ℝ)) *
          (((apollonianSpinBall F.R₁).card : ℝ) * Real.exp (hKO.Θ₀ * F.R₂)) := by ring
      _ ≤ 1 * (3 * 4 ^ 8 * (1 + P.cV * (2 / P.cCurv + 30))) * hKO.cMix *
          (F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 * (1025 * F.X ^ 2 * (N : ℝ) ^ (-P.etaU)) *
          ((hKO.cMain + hKO.cErr) * 4 ^ Δ_gap * F.T ^ apollonianCriticalExponent *
            (N : ℝ) ^ (-(Δ_gap / 100))) := by
          have hB1 := ball1_expTheta_le F
          gcongr
      _ = (3 * 4 ^ 8 * (1 + P.cV * (2 / P.cCurv + 30)) * hKO.cMix * 1025 *
            (hKO.cMain + hKO.cErr) * 4 ^ Δ_gap) *
            (F.X ^ 2 * F.T ^ apollonianCriticalExponent) *
            ((F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 * (N : ℝ) ^ (-P.etaU) * (N : ℝ) ^ (-(Δ_gap / 100))) := by
          ring
      _ ≤ (3 * 4 ^ 8 * (1 + P.cV * (2 / P.cCurv + 30)) * hKO.cMix * 1025 *
            (hKO.cMain + hKO.cErr) * 4 ^ Δ_gap) *
            ((N : ℝ) * F.T ^ (apollonianCriticalExponent - 1)) * (N : ℝ) ^ (-η_l1) := by
          rw [hX2T]; gcongr
      _ = _ := by ring
  dsimp only [B2_c]
  linarith only [h1, htermA, htermB]

private lemma dyadic_S3_le {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (hdesc : descartesForm w₀ = 0)
    (P : ScaleParams w₀ hKO) {N : ℕ} (F : LargeScaleFacts P N)
    {Z : Finset ℕ} (hZ_card : (Z.card : ℝ) ≤ (N : ℝ)) :
    let η_l1 : ℝ := min (P.etaU - 2 * P.ε) (P.κ / 4)
    let Δ_gap : ℝ := (1 - P.c₁) * (apollonianCriticalExponent - hKO.Θ₀)
    let B3_c : ℝ := 4 ^ 8 * 64 * (1 + P.cV * (2 / P.cCurv + 30)) * hKO.cMix *
      (hKO.cMain + hKO.cErr) * 4 ^ Δ_gap
    ∑ n ∈ Z, ‖majorArcTerm (fareySpike F.Q₀ (N : ℝ) F.K₀)
          (gaussProdExpSumCop w₀ P.cCurv F.R₁ F.R₂ F.X) (n : ℤ) -
        ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q) *
            ((gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) : ℝ) : ℂ)‖ ≤
      B3_c * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) := by
  intro η_l1 Δ_gap B3_c
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := F.hN2; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hT_pos : 0 < F.T := by linarith only [F.hT_ge2]
  have hQ₀_ge2 : 2 ≤ F.Q₀ := le_trans (by norm_num) F.hQ₀_ge
  have hCv_w : 12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)| ≤ P.cV := by
    rw [P.hC_v_eq]; exact le_max_right _ _
  have hCv_pos : 0 < P.cV := lt_of_lt_of_le zero_lt_one (by rw [P.hC_v_eq]; exact le_max_left _ _)
  have hQ10K2 : (F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 * (N : ℝ) ^ (-(Δ_gap / 100)) ≤ (N : ℝ) ^ (-η_l1) := by
    calc _ ≤ ((N : ℝ) ^ P.κ) ^ 10 * ((N : ℝ) ^ (2 * P.κ)) ^ 2 * (N : ℝ) ^ (-(Δ_gap / 100)) := by
          rw [F.hK₀_eq]; gcongr; exact F.hQ₀_hi
      _ = (N : ℝ) ^ (14 * P.κ - Δ_gap / 100) := by
          rw [← Real.rpow_natCast _ 10, ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le,
            ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; ring_nf
      _ ≤ (N : ℝ) ^ (-η_l1) := by
          apply Real.rpow_le_rpow_of_exponent_le hN_ge1
          have hΔ_pos : 0 < Δ_gap :=
            mul_pos (by linarith only [P.hc₁_le]) (sub_pos.mpr hKO.hΘ₀_lt)
          dsimp only [Δ_gap] at hΔ_pos ⊢
          linarith only [min_le_right (P.etaU - 2 * P.ε) (P.κ / 4), P.hκ_gap, hΔ_pos]
  have hTdiv : F.T ^ apollonianCriticalExponent / F.T = F.T ^ (apollonianCriticalExponent - 1) := by
    rw [Real.rpow_sub hT_pos, Real.rpow_one]
  have hcCurv := P.hcCurv; have hcMix := hKO.hcMix
  have hCB_nn : 0 ≤ hKO.cMain + hKO.cErr := by have := hKO.hcMain; have := hKO.hcErr; positivity
  have hpt3 : ∀ n ∈ Z, ‖majorArcTerm (fareySpike F.Q₀ (N : ℝ) F.K₀)
          (gaussProdExpSumCop w₀ P.cCurv F.R₁ F.R₂ F.X) (n : ℤ) -
        ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q) *
            ((gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) : ℝ) : ℂ)‖ ≤
      B3_c * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) := by
    intro n _
    have h1 := section6_majorArc_cop_approx hKO hdesc P.hcCurv F.hR₂_nn
      (by linarith only [F.hX_ge2]) hN_pos (by linarith only [F.hK₀_ge2]) F.hTX hQ₀_ge2 F.hdisj
      (n : ℤ)
    refine h1.trans ?_
    rw [F.hexp_eq_T]
    calc (4 ^ 8 * 64 * (1 + (12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)|) * (2 / P.cCurv + 30))) *
          hKO.cMix * (F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 * ((apollonianSpinBall F.R₁).card : ℝ) *
          Real.exp (hKO.Θ₀ * F.R₂) / F.T
        = (4 ^ 8 * 64 * (1 + (12582912 * ∑ j : Fin 4, |(w₀ j : ℝ)|) * (2 / P.cCurv + 30))) *
          hKO.cMix * (F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 *
          (((apollonianSpinBall F.R₁).card : ℝ) * Real.exp (hKO.Θ₀ * F.R₂)) / F.T := by ring
      _ ≤ (4 ^ 8 * 64 * (1 + P.cV * (2 / P.cCurv + 30))) * hKO.cMix *
            (F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 *
            ((hKO.cMain + hKO.cErr) * 4 ^ Δ_gap * F.T ^ apollonianCriticalExponent *
              (N : ℝ) ^ (-(Δ_gap / 100))) / F.T := by
          have hB1 := ball1_expTheta_le F
          gcongr
      _ = B3_c * (F.T ^ apollonianCriticalExponent / F.T) *
            ((F.Q₀ : ℝ) ^ 10 * F.K₀ ^ 2 * (N : ℝ) ^ (-(Δ_gap / 100))) := by
          dsimp only [B3_c]; ring
      _ ≤ B3_c * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) := by
          rw [hTdiv]; gcongr
  calc _ ≤ ∑ _n ∈ Z, (B3_c * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1)) :=
        Finset.sum_le_sum hpt3
    _ = (Z.card : ℝ) * (B3_c * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (B3_c * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1)) :=
        mul_le_mul_of_nonneg_right hZ_card (by positivity)
    _ = _ := by ring

private lemma dyadic_S4_le {w₀ : Fin 4 → ℤ} {hKO : KontorovichOhBisectorCounting}
    (hprim_p : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ w₀ j)
    (P : ScaleParams w₀ hKO) {N : ℕ} (F : LargeScaleFacts P N)
    {Z : Finset ℕ} (hZ_sub : ∀ n ∈ Z, 1 ≤ n ∧ (n : ℝ) ≤ (N : ℝ)) :
    let η_l1 : ℝ := min (P.etaU - 2 * P.ε) (P.κ / 4)
    ∑ n ∈ Z, ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
        max 0 (-(∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re) *
          gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) ≤
      (480 * P.cNeg * Real.sqrt 2 * (hKO.cMain + hKO.cErr) ^ 2) * (N : ℝ) *
        F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) := by
  intro η_l1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := F.hN2; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hγ8_le : P.gamma8 ≤ 1 / 25 := by rw [P.hγ8_eq]; exact min_le_right _ _
  have h1 := P.hneg_L1 (R₁ := F.R₁) (R₂ := F.R₂) (by linarith only [F.hX_ge2]) hN_pos
    (by linarith only [F.hK₀_ge2]) F.hK₀_le_N F.hQ₀_ge F.hQ₀_C2 (fun p hp _ ↦ hprim_p p hp) Z hZ_sub
  have hsqrtQ : (N : ℝ) ^ P.ε / Real.sqrt (F.Q₀ : ℝ) ≤ Real.sqrt 2 * (N : ℝ) ^ (-η_l1) := by
    have hsq_lo : Real.sqrt ((1 / 2 : ℝ) * (N : ℝ) ^ P.κ) ≤ Real.sqrt (F.Q₀ : ℝ) :=
      Real.sqrt_le_sqrt F.hQ₀_lo
    have hsq_eq : Real.sqrt ((1 / 2 : ℝ) * (N : ℝ) ^ P.κ) =
        (1 / Real.sqrt 2) * (N : ℝ) ^ (P.κ / 2) := by
      have hsqN : Real.sqrt ((N : ℝ) ^ P.κ) = (N : ℝ) ^ (P.κ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; ring_nf
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one, hsqN]
    calc (N : ℝ) ^ P.ε / Real.sqrt (F.Q₀ : ℝ)
        ≤ (N : ℝ) ^ P.ε / ((1 / Real.sqrt 2) * (N : ℝ) ^ (P.κ / 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hsq_eq ▸ hsq_lo)
      _ = Real.sqrt 2 * (N : ℝ) ^ (P.ε - P.κ / 2) := by rw [Real.rpow_sub hN_pos]; field_simp
      _ ≤ Real.sqrt 2 * (N : ℝ) ^ (-η_l1) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          apply Real.rpow_le_rpow_of_exponent_le hN_ge1
          have h1' : η_l1 ≤ P.κ / 4 := min_le_right _ _
          have hγ8_pos : 0 < P.gamma8 := by
            rw [P.hγ8_eq]; exact lt_min (by linarith only [P.hη₀_pos]) (by norm_num)
          have h2' : P.ε ≤ P.κ / 4 := by rw [P.hε_eq]; nlinarith only [P.hκ_pos, hγ8_pos, hγ8_le]
          linarith only [h1', h2']
  calc _ ≤ (480 * P.cNeg * ((N : ℝ) ^ P.ε / Real.sqrt (F.Q₀ : ℝ))) *
          (F.X ^ 2 * ((apollonianSpinBall F.R₁).card : ℝ) *
            ((apollonianSpinBall F.R₂).card : ℝ)) := by
        linarith only [h1, show 480 * P.cNeg * ((N : ℝ) ^ P.ε / Real.sqrt (F.Q₀ : ℝ)) * F.X ^ 2 *
          ((apollonianSpinBall F.R₁).card : ℝ) * ((apollonianSpinBall F.R₂).card : ℝ) =
          (480 * P.cNeg * ((N : ℝ) ^ P.ε / Real.sqrt (F.Q₀ : ℝ))) *
          (F.X ^ 2 * ((apollonianSpinBall F.R₁).card : ℝ) *
            ((apollonianSpinBall F.R₂).card : ℝ)) by ring]
    _ ≤ (480 * P.cNeg * (Real.sqrt 2 * (N : ℝ) ^ (-η_l1))) *
          ((hKO.cMain + hKO.cErr) ^ 2 * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrtQ (by have := P.hC_neg; positivity))
          (X2_ball_prod_le F) (by positivity) (by have := P.hC_neg; positivity)
    _ = _ := by ring

/-! ### 4. Dyadic Exceptional-Set Bound for Coordinates `i ∈ {1, 2, 3}` -/

/-- **Dyadic Exceptional-Set Bound for Coordinates `i ∈ {1, 2, 3}`**:
for any bounded primitive Descartes quadruple `w₀` (`hdesc, hprim, hsum, hneg`) and
`hKO : KontorovichOhBisectorCounting`, there exist `η ∈ (0, 1)`, `C > 0`, and `N₀ : ℕ` such that
for all `N ≥ N₀`, the set of `n ∈ (N / 2, N]` spin-locally representable at some `i ∈ {1, 2, 3}`
yet missed by `gasketCurvatures w₀` has cardinality `≤ C * N ^ (1 - η)`. -/
private theorem dyadic_exceptional_card_le_of_coord_123
    (hKO : KontorovichOhBisectorCounting) {w₀ : Fin 4 → ℤ}
    (hdesc : descartesForm w₀ = 0)
    (hprim : Int.gcd (w₀ 0) (Int.gcd (w₀ 1) (Int.gcd (w₀ 2) (w₀ 3))) = 1)
    (hsum : 0 < w₀ 0 + w₀ 1 + w₀ 2 + w₀ 3) (hneg : ∃ i₀ : Fin 4, w₀ i₀ < 0) :
    ∃ (η C : ℝ) (N₀ : ℕ), 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ N : ℕ, N₀ ≤ N →
        open scoped Classical in
        (((Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
          (∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), spinLocalRep w₀ i (n : ℤ)) ∧
          (n : ℤ) ∉ gasketCurvatures w₀)).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
  classical
  obtain ⟨P⟩ := exists_scaleParams hKO hdesc hprim hsum
  obtain ⟨N₀, hN₀⟩ := exists_largeScaleFacts P
  obtain ⟨C_min, hCmin_nn, hminor⟩ := dyadic_minorArc_L2_saving hdesc hprim hsum hneg P
  have hCv_ge1 : 1 ≤ P.cV := by rw [P.hC_v_eq]; exact le_max_left _ _
  have hCv_pos : 0 < P.cV := by linarith only [hCv_ge1]
  have hγ8_pos : 0 < P.gamma8 := by
    rw [P.hγ8_eq]; exact lt_min (by linarith only [P.hη₀_pos]) (by norm_num)
  have hγ8_le : P.gamma8 ≤ 1 / 25 := by rw [P.hγ8_eq]; exact min_le_right _ _
  have hε_pos : 0 < P.ε := by rw [P.hε_eq]; have := P.hκ_pos; positivity
  have hprim_p : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ w₀ j := by
    intro p hp; by_contra hall; push Not at hall
    have hd : p ∣ Int.gcd (w₀ 0) (Int.gcd (w₀ 1) (Int.gcd (w₀ 2) (w₀ 3))) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp (hall 0))
        (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 1))
          (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 2)) (Int.natCast_dvd.mp (hall 3))))
    rw [hprim] at hd; exact hp.not_dvd_one hd
  set c_arch : ℝ := P.cSec * Real.exp (-(8 * Real.pi * P.cV / P.cCurv ^ 2)) *
    (2 / Real.pi) ^ 2 * (semicircleArea / (72 * P.cV))
  have hc_arch_pos : 0 < c_arch := by
    have hsemi : 0 < semicircleArea := by linarith only [one_half_le_semicircleArea]
    have := P.hcSec; have := P.hcCurv; positivity
  set c_main : ℝ := P.cS * c_arch
  have hc_main_pos : 0 < c_main := mul_pos P.hc_S hc_arch_pos
  set η_min : ℝ := min (P.κ * P.gamma8 / 2)
    (min (P.η₀ / 4) (min (((1 - P.c₁) * apollonianCriticalExponent - 1) / 200) (1 / 20 : ℝ)))
  have hη_min_gt : 2 * P.ε < η_min := by
    have h1 : 2 * P.ε < P.κ * P.gamma8 / 2 := by rw [P.hε_eq]; nlinarith only [P.hκ_pos, hγ8_pos]
    have h2 : 2 * P.ε < P.η₀ / 4 := by
      have hγ8_le_η : P.gamma8 ≤ P.η₀ / 100 := by rw [P.hγ8_eq]; exact min_le_left _ _
      rw [P.hε_eq]; nlinarith only [P.hκ_small, P.hκ_pos, hγ8_le_η, P.hη₀_pos]
    have h3 : 2 * P.ε < ((1 - P.c₁) * apollonianCriticalExponent - 1) / 200 := by
      rw [P.hε_eq]; nlinarith only [P.hκ_B2, P.hκ_pos, hγ8_pos, hγ8_le]
    have h4 : 2 * P.ε < 1 / 20 := by
      rw [P.hε_eq]; nlinarith only [P.hκ_pos, P.hκ_small, hγ8_pos, hγ8_le]
    exact lt_min h1 (lt_min h2 (lt_min h3 h4))
  set η_l1 : ℝ := min (P.etaU - 2 * P.ε) (P.κ / 4)
  have hη_l1_gt : P.ε < η_l1 := by
    have h1 : P.ε < P.etaU - 2 * P.ε := by
      rw [P.hηU_eq, P.hε_eq]; nlinarith only [P.hκ_pos, hγ8_pos]
    have h2 : P.ε < P.κ / 4 := by rw [P.hε_eq]; nlinarith only [P.hκ_pos, hγ8_pos, hγ8_le]
    exact lt_min h1 h2
  set η : ℝ := min (η_l1 - P.ε) (η_min - 2 * P.ε)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hη_l1_gt) (sub_pos.mpr hη_min_gt)
  have hη_lt1 : η < 1 := by
    linarith only [min_le_left (η_l1 - P.ε) (η_min - 2 * P.ε),
      min_le_right (P.etaU - 2 * P.ε) (P.κ / 4), P.hκ_small, hε_pos]
  set C_B : ℝ := hKO.cMain + hKO.cErr
  have hCB_pos : 0 < C_B := by have := hKO.hcMain; have := hKO.hcErr; positivity
  set Δ_gap : ℝ := (1 - P.c₁) * (apollonianCriticalExponent - hKO.Θ₀)
  let B1_c : ℝ := 64 * C_B ^ 2
  let B2_c : ℝ := 10 * P.cSigma * 1025 * C_B ^ 2 +
    3 * 4 ^ 8 * (1 + P.cV * (2 / P.cCurv + 30)) * hKO.cMix * 1025 * C_B * 4 ^ Δ_gap
  let B3_c : ℝ := 4 ^ 8 * 64 * (1 + P.cV * (2 / P.cCurv + 30)) * hKO.cMix * C_B * 4 ^ Δ_gap
  let B4_c : ℝ := 480 * P.cNeg * Real.sqrt 2 * C_B ^ 2
  let C_final : ℝ := 2 * (B1_c + B2_c + B3_c + B4_c) / c_main + 4 * C_min / c_main ^ 2 + 1
  have hC_final_pos : 0 < C_final := by
    have := P.hC_σ; have := P.hcCurv; have := hKO.hcMix; have := P.hC_neg; positivity
  refine ⟨η, C_final, N₀, hη_pos, hη_lt1, hC_final_pos, fun N hN ↦ ?_⟩
  obtain ⟨F⟩ := hN₀ N hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by have := F.hN2; omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hT_pos : 0 < F.T := by linarith only [F.hT_ge2]
  have hX_pos : 0 < F.X := by linarith only [F.hX_ge2]
  have hK₀_pos : 0 < F.K₀ := by linarith only [F.hK₀_ge2]
  set Z : Finset ℕ := (Finset.Ioc (N / 2) N).filter (fun n : ℕ ↦
    (∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), spinLocalRep w₀ i (n : ℤ)) ∧
    (n : ℤ) ∉ gasketCurvatures w₀)
  have hZ_sub : ∀ n ∈ Z, 1 ≤ n ∧ (n : ℝ) ≤ (N : ℝ) := by
    intro n hn
    have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
    exact ⟨by omega, by exact_mod_cast hmem.2⟩
  have hZ_card_le_N : (Z.card : ℝ) ≤ (N : ℝ) := by
    have h1 : Z.card ≤ N :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast h1
  let T_arc := fareySpike F.Q₀ (N : ℝ) F.K₀
  let Rhat := gaussProdExpSumMain w₀ P.cCurv F.R₁ F.R₂ F.X F.U
  let Rhat_cop := gaussProdExpSumCop w₀ P.cCurv F.R₁ F.R₂ F.X
  let e1 : ℕ → ℝ := fun n ↦
    |gaussProdRepCount w₀ P.cCurv F.R₁ F.R₂ F.X n - (fourierCoeffUnit Rhat (n : ℤ)).re|
  let e2 : ℕ → ℝ := fun n ↦ ‖majorArcTerm T_arc Rhat (n : ℤ) - majorArcTerm T_arc Rhat_cop (n : ℤ)‖
  let e3 : ℕ → ℝ := fun n ↦ ‖majorArcTerm T_arc Rhat_cop (n : ℤ) -
    ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
      (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q) *
        ((gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) : ℝ) : ℂ)‖
  let e4 : ℕ → ℝ := fun n ↦ ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
    max 0 (-(∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re) *
      gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ)
  let e5 : ℕ → ℝ := fun n ↦ ‖minorArcTerm T_arc Rhat (n : ℤ)‖
  let L : ℝ := c_main * (N : ℝ) ^ (-P.ε) * F.T ^ (apollonianCriticalExponent - 1)
  have hL_pos : 0 < L := by positivity
  have hT_cont : Continuous T_arc := fareySpike_continuous F.Q₀ (N : ℝ) F.K₀
  have hRhat_cont : Continuous Rhat :=
    gaussProdExpSumMain_continuous w₀ P.cCurv F.R₁ F.R₂ hX_pos F.U
  have hpt : ∀ n ∈ Z, L ≤ e1 n + e2 n + e3 n + e4 n + e5 n := by
    intro n hn
    obtain ⟨hn_Ioc, ⟨i₀, hi₀, hloc⟩, hnot⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Ioc] at hn_Ioc
    have hn1 : 1 ≤ n := by omega
    have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_Ioc.2
    have hn_gt_half : (N : ℝ) / 2 < (n : ℝ) := by
      have h2 : (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast (show N < 2 * n by omega)
      linarith only [h2]
    have hR0 : gaussProdRepCount w₀ P.cCurv F.R₁ F.R₂ F.X n = 0 := by
      by_contra hne
      exact hnot (gaussProdRepCount_ne_zero_mem_gasket hdesc P.cCurv F.R₁ F.R₂ F.X n hne)
    have hdecomp : fourierCoeffUnit Rhat (n : ℤ) =
        majorArcTerm T_arc Rhat (n : ℤ) + minorArcTerm T_arc Rhat (n : ℤ) := by
      apply circleMethod_decomp T_arc Rhat (n : ℤ)
      · exact ((hT_cont.mul hRhat_cont).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
      · exact (((continuous_const.sub hT_cont).mul hRhat_cont).mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
    have hsing_i₀ : P.cS * (N : ℝ) ^ (-P.ε) ≤
        (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i₀ (n : ℤ) q).re := by
      have hQ_n : P.cQ1 * (n : ℝ) ^ (4 * P.ε) ≤ (F.Q₀ : ℝ) :=
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le_N (by positivity)) P.hC_Q1.le).trans F.hQ₀_C1
      have h1 := P.hsing n F.Q₀ i₀ hn1 F.hQ₀_ge hQ_n hdesc (fun p hp _ ↦ hprim_p p hp) hloc
      have h2 : (N : ℝ) ^ (-P.ε) ≤ (n : ℝ) ^ (-P.ε) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn1) hn_le_N (by linarith only [hε_pos])
      exact (mul_le_mul_of_nonneg_left h2 P.hc_S.le).trans h1
    have hi₀_or : i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using hi₀
    have harch_i₀ : c_arch * F.T ^ (apollonianCriticalExponent - 1) ≤
        gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i₀ (n : ℤ) := by
      have h1 := gaussProdArchWeight_lower_of_sector hdesc hsum P.hcSec P.hcCurv hX_pos hN_pos
        F.hK₀_ge2 F.hTX (P.hsec_fn F.R₁ F.R₂ F.hR₁_ge_sec F.hR₂_ge_sec) hCv_pos
        (curv_ub_of_scaleParams P F.R₁ F.R₂)
        (by rw [F.hexp_eq_T]; exact F.hN_16CvT)
        (by rw [F.hexp_eq_T]; exact F.hK₀_small)
        hn_gt_half hn_le_N i₀ hi₀_or
      rwa [F.hexp_eq_T] at h1
    have hsum_SW : L ≤
        (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q) *
            ((gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) : ℝ) : ℂ)).re +
        e4 n := by
      have hre : (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q) *
            ((gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) : ℝ) : ℂ)).re =
          ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
            (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re *
              gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) := by
        simp [Complex.re_sum, Complex.mul_re]
      rw [hre]; dsimp only [e4]; rw [← Finset.sum_add_distrib]
      have hterm_nn : ∀ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          0 ≤ (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re *
              gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) +
            max 0 (-(∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re) *
              gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) := by
        intro i _
        have hW_nn := gaussProdArchWeight_nonneg w₀ P.cCurv F.R₁ F.R₂ F.X hN_pos hK₀_pos i (n : ℤ)
        have h1 : 0 ≤ (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re +
            max 0 (-(∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re) := by
          linarith only [le_max_right (0 : ℝ)
            (-(∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q).re)]
        nlinarith only [hW_nn, h1]
      have hsingle := Finset.single_le_sum hterm_nn hi₀
      have hL_le : L ≤
          (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i₀ (n : ℤ) q).re *
            gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i₀ (n : ℤ) := by
        calc L = (P.cS * (N : ℝ) ^ (-P.ε)) *
              (c_arch * F.T ^ (apollonianCriticalExponent - 1)) := by
              dsimp only [L, c_main]; ring
          _ ≤ _ := mul_le_mul hsing_i₀ harch_i₀
              (mul_nonneg hc_arch_pos.le (Real.rpow_nonneg hT_pos.le _))
              (le_trans (mul_nonneg P.hc_S.le (Real.rpow_nonneg hN_pos.le _)) hsing_i₀)
      have hmax_nn : 0 ≤ max 0 (-(∑ q ∈ Finset.Ico 1 F.Q₀,
          apollonianLocalDensityFull0 w₀ i₀ (n : ℤ) q).re) *
          gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i₀ (n : ℤ) :=
        mul_nonneg (le_max_left _ _)
          (gaussProdArchWeight_nonneg w₀ P.cCurv F.R₁ F.R₂ F.X hN_pos hK₀_pos i₀ (n : ℤ))
      linarith only [hsingle, hL_le, hmax_nn]
    have hre1 : (fourierCoeffUnit Rhat (n : ℤ)).re ≤ e1 n := by
      dsimp only [e1]; rw [hR0, zero_sub, abs_neg]; exact le_abs_self _
    have hre2 : (majorArcTerm T_arc Rhat_cop (n : ℤ)).re -
        (majorArcTerm T_arc Rhat (n : ℤ)).re ≤ e2 n := by
      have h := Complex.abs_re_le_norm
        (majorArcTerm T_arc Rhat (n : ℤ) - majorArcTerm T_arc Rhat_cop (n : ℤ))
      rw [Complex.sub_re] at h
      linarith only [h, neg_le_abs ((majorArcTerm T_arc Rhat (n : ℤ)).re -
        (majorArcTerm T_arc Rhat_cop (n : ℤ)).re)]
    have hre3 : (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q) *
            ((gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) : ℝ) : ℂ)).re -
        (majorArcTerm T_arc Rhat_cop (n : ℤ)).re ≤ e3 n := by
      have h := Complex.abs_re_le_norm (majorArcTerm T_arc Rhat_cop (n : ℤ) -
        ∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q) *
            ((gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) : ℝ) : ℂ))
      rw [Complex.sub_re] at h
      linarith only [h, neg_le_abs ((majorArcTerm T_arc Rhat_cop (n : ℤ)).re -
        (∑ i ∈ ({1, 2, 3} : Finset (Fin 4)),
          (∑ q ∈ Finset.Ico 1 F.Q₀, apollonianLocalDensityFull0 w₀ i (n : ℤ) q) *
            ((gaussProdArchWeight w₀ P.cCurv F.R₁ F.R₂ F.X (N : ℝ) F.K₀ i (n : ℤ) : ℝ) : ℂ)).re)]
    have hre5 : -(minorArcTerm T_arc Rhat (n : ℤ)).re ≤ e5 n :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hdecomp_re : (fourierCoeffUnit Rhat (n : ℤ)).re =
        (majorArcTerm T_arc Rhat (n : ℤ)).re + (minorArcTerm T_arc Rhat (n : ℤ)).re := by
      rw [hdecomp, Complex.add_re]
    linarith only [hsum_SW, hre1, hre2, hre3, hre5, hdecomp_re]
  have hS1 := dyadic_S1_le P F hZ_sub
  have hS2 := dyadic_S2_le P F hZ_sub hZ_card_le_N
  have hS3 := dyadic_S3_le hdesc P F hZ_card_le_N
  have hS4 := dyadic_S4_le hprim_p P F hZ_sub
  have hS5 : ∑ n ∈ Z, (e5 n) ^ 2 ≤
      C_min * (N : ℝ) * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 * (N : ℝ) ^ (-η_min) := by
    have hE_cont : Continuous (fun θ ↦ (1 - T_arc θ) * Rhat θ) :=
      (continuous_const.sub hT_cont).mul hRhat_cont
    have hbessel := minorArc_L2_le T_arc Rhat (Z.image (fun n : ℕ ↦ (n : ℤ)))
      ((hE_cont.norm.pow 2).intervalIntegrable 0 1)
      (fun m _ ↦ (hE_cont.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1)
    rw [Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)] at hbessel
    exact hbessel.trans (hminor N F)
  have hmarkov := gaussian_markov_card_le hL_pos (fun _ _ ↦ norm_nonneg _) hpt
    (by positivity) hS1 hS2 hS3 hS4 hS5
  have hT_cancel1 : (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) / L =
      (N : ℝ) ^ (1 - (η_l1 - P.ε)) / c_main := by
    dsimp only [L]
    have hTd_ne : F.T ^ (apollonianCriticalExponent - 1) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    have hNpow : (N : ℝ) * (N : ℝ) ^ (-η_l1) / (N : ℝ) ^ (-P.ε) =
        (N : ℝ) ^ (1 - (η_l1 - P.ε)) := by
      calc (N : ℝ) * (N : ℝ) ^ (-η_l1) / (N : ℝ) ^ (-P.ε)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-η_l1) / (N : ℝ) ^ (-P.ε) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + -η_l1) / (N : ℝ) ^ (-P.ε) := by rw [← Real.rpow_add hN_pos]
        _ = (N : ℝ) ^ (1 - (η_l1 - P.ε)) := by rw [← Real.rpow_sub hN_pos]; ring_nf
    calc (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) /
          (c_main * (N : ℝ) ^ (-P.ε) * F.T ^ (apollonianCriticalExponent - 1))
        = ((N : ℝ) * (N : ℝ) ^ (-η_l1) / (N : ℝ) ^ (-P.ε)) / c_main := by field_simp
      _ = (N : ℝ) ^ (1 - (η_l1 - P.ε)) / c_main := by rw [hNpow]
  have hT_cancel2 : (N : ℝ) * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 *
        (N : ℝ) ^ (-η_min) / L ^ 2 =
      (N : ℝ) ^ (1 - (η_min - 2 * P.ε)) / c_main ^ 2 := by
    dsimp only [L]
    have hTd_ne : F.T ^ (apollonianCriticalExponent - 1) ≠ 0 := (Real.rpow_pos_of_pos hT_pos _).ne'
    have hNpow : (N : ℝ) * (N : ℝ) ^ (-η_min) / ((N : ℝ) ^ (-P.ε)) ^ 2 =
        (N : ℝ) ^ (1 - (η_min - 2 * P.ε)) := by
      calc (N : ℝ) * (N : ℝ) ^ (-η_min) / ((N : ℝ) ^ (-P.ε)) ^ 2
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-η_min) / (N : ℝ) ^ (-P.ε * (2 : ℕ)) := by
            rw [Real.rpow_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]
        _ = (N : ℝ) ^ (1 + -η_min) / (N : ℝ) ^ (-P.ε * (2 : ℕ)) := by rw [← Real.rpow_add hN_pos]
        _ = (N : ℝ) ^ (1 - (η_min - 2 * P.ε)) := by rw [← Real.rpow_sub hN_pos]; push_cast; ring_nf
    calc (N : ℝ) * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 * (N : ℝ) ^ (-η_min) /
          (c_main * (N : ℝ) ^ (-P.ε) * F.T ^ (apollonianCriticalExponent - 1)) ^ 2
        = ((N : ℝ) * (N : ℝ) ^ (-η_min) / ((N : ℝ) ^ (-P.ε)) ^ 2) / c_main ^ 2 := by field_simp
      _ = (N : ℝ) ^ (1 - (η_min - 2 * P.ε)) / c_main ^ 2 := by rw [hNpow]
  have hpow1 : (N : ℝ) ^ (1 - (η_l1 - P.ε)) ≤ (N : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1
      (by linarith only [min_le_left (η_l1 - P.ε) (η_min - 2 * P.ε)])
  have hpow2 : (N : ℝ) ^ (1 - (η_min - 2 * P.ε)) ≤ (N : ℝ) ^ (1 - η) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1
      (by linarith only [min_le_right (η_l1 - P.ε) (η_min - 2 * P.ε)])
  have hB14_nn : 0 ≤ B1_c + B2_c + B3_c + B4_c := by
    have := P.hC_σ; have := P.hcCurv; have := hKO.hcMix; have := P.hC_neg; positivity
  refine hmarkov.trans ?_
  calc 2 * (B1_c * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) +
          B2_c * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) +
          B3_c * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) +
          B4_c * (N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1)) / L +
        4 * (C_min * (N : ℝ) * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 *
          (N : ℝ) ^ (-η_min)) / L ^ 2
      = 2 * (B1_c + B2_c + B3_c + B4_c) *
          ((N : ℝ) * F.T ^ (apollonianCriticalExponent - 1) * (N : ℝ) ^ (-η_l1) / L) +
        4 * C_min * ((N : ℝ) * (F.T ^ (apollonianCriticalExponent - 1)) ^ 2 *
          (N : ℝ) ^ (-η_min) / L ^ 2) := by ring
    _ = 2 * (B1_c + B2_c + B3_c + B4_c) * ((N : ℝ) ^ (1 - (η_l1 - P.ε)) / c_main) +
        4 * C_min * ((N : ℝ) ^ (1 - (η_min - 2 * P.ε)) / c_main ^ 2) := by
        rw [hT_cancel1, hT_cancel2]
    _ ≤ 2 * (B1_c + B2_c + B3_c + B4_c) * ((N : ℝ) ^ (1 - η) / c_main) +
        4 * C_min * ((N : ℝ) ^ (1 - η) / c_main ^ 2) := by gcongr
    _ = (2 * (B1_c + B2_c + B3_c + B4_c) / c_main + 4 * C_min / c_main ^ 2) *
          (N : ℝ) ^ (1 - η) := by ring
    _ ≤ C_final * (N : ℝ) ^ (1 - η) := by
        dsimp only [C_final]; nlinarith only [Real.rpow_pos_of_pos hN_pos (1 - η)]

/-! ### 5. Dyadic Summation & Full `MainTheoremStatement v₀` (Theorem 1.2) -/

/-- Full `[1, N]` exceptional-set bound for coordinates `i ∈ {1, 2, 3}` via `dyadic_Icc_bound`. -/
theorem exceptional_card_le_of_coord_123
    (hKO : KontorovichOhBisectorCounting) {w₀ : Fin 4 → ℤ}
    (hdesc : descartesForm w₀ = 0)
    (hprim : Int.gcd (w₀ 0) (Int.gcd (w₀ 1) (Int.gcd (w₀ 2) (w₀ 3))) = 1)
    (hsum : 0 < w₀ 0 + w₀ 1 + w₀ 2 + w₀ 3) (hneg : ∃ i₀ : Fin 4, w₀ i₀ < 0) :
    ∃ (η C : ℝ), 0 < η ∧ 0 < C ∧
      ∀ N : ℕ, 1 ≤ N →
        open scoped Classical in
        (((Finset.Icc 1 N).filter (fun n : ℕ ↦
          (∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), spinLocalRep w₀ i (n : ℤ)) ∧
          (n : ℤ) ∉ gasketCurvatures w₀)).card : ℝ) ≤ C * (N : ℝ) ^ (1 - η) := by
  classical
  obtain ⟨η, C_dy, N₀, hη_pos, hη_lt1, hC_dy, hdy_large⟩ :=
    dyadic_exceptional_card_le_of_coord_123 hKO hdesc hprim hsum hneg
  let Q : ℕ → Prop := fun n ↦
    (∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), spinLocalRep w₀ i (n : ℤ)) ∧
    (n : ℤ) ∉ gasketCurvatures w₀
  let C_all : ℝ := max C_dy ((N₀ : ℝ) + 1)
  have hC_all_pos : 0 < C_all := lt_of_lt_of_le hC_dy (le_max_left _ _)
  have hdy_all : ∀ M : ℕ, 1 ≤ M →
      (((Finset.Ioc (M / 2) M).filter Q).card : ℝ) ≤ C_all * (M : ℝ) ^ (1 - η) := by
    intro M hM
    by_cases hbig : N₀ ≤ M
    · exact (hdy_large M hbig).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hbig
      have hcard : (((Finset.Ioc (M / 2) M).filter Q).card : ℝ) ≤ (M : ℝ) := by
        have h1 : ((Finset.Ioc (M / 2) M).filter Q).card ≤ M :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Nat.card_Ioc]; omega)
        exact_mod_cast h1
      have hM_le : (M : ℝ) ≤ (N₀ : ℝ) + 1 := by exact_mod_cast (show M ≤ N₀ + 1 by omega)
      have hpow : (1 : ℝ) ≤ (M : ℝ) ^ (1 - η) :=
        Real.one_le_rpow (by exact_mod_cast hM) (by linarith only [hη_lt1])
      have h1 : (M : ℝ) ≤ C_all := hM_le.trans (le_max_right _ _)
      nlinarith only [hcard, hpow, h1, hC_all_pos]
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ (1 - η) := by
    have hlt : (1 / 2 : ℝ) ^ (1 - η) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith only [hη_lt1])
    linarith only [hlt]
  refine ⟨η, C_all / (1 - (1 / 2 : ℝ) ^ (1 - η)), hη_pos, div_pos hC_all_pos hden_pos,
    dyadic_Icc_bound Q C_all η hC_all_pos hη_lt1 hdy_all⟩

/-- **Main Theorem 1.2 (`MainTheoremStatement v₀`) of Bourgain–Kontorovich (`arXiv:1205.4416v2`)**:
proves the density-1 local-global theorem with power-saving exceptional set $O(N^{1 - \eta})$
conditional on `KontorovichOhBisectorCounting` (combining the unconditional local,
exponential-sum, and ball-cardinality bounds with the conditional assembly). -/
theorem gaussian_circle_method_main_theorem (v₀ : Fin 4 → ℤ)
    (hKO : KontorovichOhBisectorCounting) :
    MainTheoremStatement v₀ := by
  classical
  intro hdesc hprim hv0 hv1 hv2 hv3
  have hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3 := by
    by_contra hle
    push Not at hle
    have hneg_s : 0 ≤ -(v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) := by linarith
    have hlt : -(v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) < -v₀ 0 := by linarith
    have hsq : (v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) ^ 2 < (v₀ 0) ^ 2 := by nlinarith
    have hdesc' : (v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) ^ 2 =
        2 * (v₀ 0 ^ 2 + v₀ 1 ^ 2 + v₀ 2 ^ 2 + v₀ 3 ^ 2) := by
      unfold descartesForm at hdesc; linarith
    nlinarith [sq_nonneg (v₀ 1), sq_nonneg (v₀ 2), sq_nonneg (v₀ 3)]
  have hneg : ∃ i₀ : Fin 4, v₀ i₀ < 0 := ⟨0, hv0⟩
  obtain ⟨η₁, C₁, hη₁, hC₁, hbd₁⟩ :=
    exceptional_card_le_of_coord_123 hKO hdesc hprim hsum hneg
  let v₀' : Fin 4 → ℤ := v₀ ∘ Equiv.swap 0 1
  have hdesc' : descartesForm v₀' = 0 := (descartesForm_swap01 v₀).trans hdesc
  have hprim' : Int.gcd (v₀' 0) (Int.gcd (v₀' 1) (Int.gcd (v₀' 2) (v₀' 3))) = 1 :=
    prim_swap01 hprim
  have hsum' : 0 < v₀' 0 + v₀' 1 + v₀' 2 + v₀' 3 := by
    have heq : v₀' 0 + v₀' 1 + v₀' 2 + v₀' 3 = v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3 := by
      dsimp only [v₀', Function.comp_apply]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
        show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide,
        show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]
      ring
    linarith
  have hneg' : ∃ i₀ : Fin 4, v₀' i₀ < 0 := ⟨1, by simpa [v₀'] using hv0⟩
  obtain ⟨η₂, C₂, hη₂, hC₂, hbd₂⟩ :=
    exceptional_card_le_of_coord_123 hKO hdesc' hprim' hsum' hneg'
  refine ⟨min η₁ η₂, C₁ + C₂, lt_min hη₁ hη₂, by positivity, fun N hN ↦ ?_⟩
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set S₁ := (Finset.Icc 1 N).filter (fun n : ℕ ↦
    (∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), spinLocalRep v₀ i (n : ℤ)) ∧
    (n : ℤ) ∉ gasketCurvatures v₀)
  set S₂ := (Finset.Icc 1 N).filter (fun n : ℕ ↦
    (∃ i ∈ ({1, 2, 3} : Finset (Fin 4)), spinLocalRep v₀' i (n : ℤ)) ∧
    (n : ℤ) ∉ gasketCurvatures v₀')
  have hsub : (Finset.Icc 1 N).filter (fun n : ℕ ↦
      (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀) ⊆ S₁ ∪ S₂ := by
    intro n hn
    obtain ⟨hIcc, hadm, hnot⟩ := Finset.mem_filter.mp hn
    rcases admissible_exists_coord_123_or_swap01 v₀ hadm with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hIcc, h1, hnot⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIcc, h2, ?_⟩)
      rwa [gasketCurvatures_swap01 v₀]
  have hcard : (((Finset.Icc 1 N).filter (fun n : ℕ ↦
      (n : ℤ) ∈ admissibleCurvatures v₀ ∧ (n : ℤ) ∉ gasketCurvatures v₀)).card : ℝ) ≤
      (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂))
  have hp1 : (N : ℝ) ^ (1 - η₁) ≤ (N : ℝ) ^ (1 - min η₁ η₂) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [min_le_left η₁ η₂])
  have hp2 : (N : ℝ) ^ (1 - η₂) ≤ (N : ℝ) ^ (1 - min η₁ η₂) :=
    Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [min_le_right η₁ η₂])
  calc _ ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := hcard
    _ ≤ C₁ * (N : ℝ) ^ (1 - η₁) + C₂ * (N : ℝ) ^ (1 - η₂) := add_le_add (hbd₁ N hN) (hbd₂ N hN)
    _ ≤ C₁ * (N : ℝ) ^ (1 - min η₁ η₂) + C₂ * (N : ℝ) ^ (1 - min η₁ η₂) := by gcongr
    _ = (C₁ + C₂) * (N : ℝ) ^ (1 - min η₁ η₂) := by ring

end Papers.arxiv_1205_4416
