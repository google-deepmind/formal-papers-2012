/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.Spectral.JacobiOperator.LimitCircle
public import Papers.arxiv_1211_0308.FockOperators

import PaperLib.Analysis.QCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Jacobi Realizations, Berezanskii Growth, and Self-Adjoint Extensions

Formalization of Theorem 2.1 and the Jacobi-matrix / Berezanskii analysis in Section 2b of
M. N. Hounkonnou, D. Ousmane Samary, E. Baloïtcha, and S. Arjika,
*$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in a $2D$-phase space*
(`arXiv:1211.0308v1`, `main.tex`, lines 382–445) in Lean with
standard Lean axioms.

Building on `FockSpace`, `fockCore`, `posPMap`, and `momPMap` from
`Papers.arxiv_1211_0308.FockOperators`, this module formalizes:
1. **Unitary Jacobi realization of $\hat{p}$**:
   unitary phase conjugation of `momPMap α β` to `minimalHalfLineJacobi (momJacobiOffDiag α β) 0`.
2. **Berezanskii growth verification and Theorem 2.1**:
   the $q$-integer Turán identity $[k+1]_q^2 - [k+2]_q [k]_q = q^k$, divergence to $+\infty$,
   inverse-ratio limit $q^{-1/2} < 1$, inverse summability, the exact product formula from
   `main.tex:435` (with the corrected positive denominator `q - 1`), and strict log-concavity
   on $\alpha, \beta > 0, \alpha\beta < 1$, yielding $(1, 1)$ closure deficiency indices, failure
   of essential self-adjointness, and canonical `Circle` classifications of all self-adjoint
   extensions for both `posPMap α β` and `momPMap α β`.

## Main declarations

* `Papers.arxiv_1211_0308.momJacobiOffDiag`, `Papers.arxiv_1211_0308.unitJacobiOffDiag`,
  `Papers.arxiv_1211_0308.momPMap_eq_unitaryConj_minimalHalfLineJacobi`,
  `Papers.arxiv_1211_0308.qInt_succ_sq_sub_mul`.
* `Papers.arxiv_1211_0308.posJacobiOffDiag_pos`,
  `Papers.arxiv_1211_0308.momJacobiOffDiag_pos`,
  `Papers.arxiv_1211_0308.tendsto_posJacobiOffDiag_atTop`,
  `Papers.arxiv_1211_0308.tendsto_momJacobiOffDiag_atTop`,
  `Papers.arxiv_1211_0308.tendsto_inv_ratio_posJacobiOffDiag`,
  `Papers.arxiv_1211_0308.tendsto_inv_ratio_momJacobiOffDiag`,
  `Papers.arxiv_1211_0308.summable_inv_posJacobiOffDiag`,
  `Papers.arxiv_1211_0308.summable_inv_momJacobiOffDiag`,
  `Papers.arxiv_1211_0308.posJacobiOffDiag_mul_eq`,
  `Papers.arxiv_1211_0308.posJacobiOffDiag_mul_ne_one_sub_q`,
  `Papers.arxiv_1211_0308.posJacobiOffDiag_mul_one_sub_q_witness_half_half`,
  `Papers.arxiv_1211_0308.posJacobiOffDiag_mul_lt_sq`,
  `Papers.arxiv_1211_0308.momJacobiOffDiag_mul_lt_sq`.
* `Papers.arxiv_1211_0308.hasDeficiencyIndicesOneOne_closure_posPMap`,
  `Papers.arxiv_1211_0308.not_isEssentiallySelfAdjoint_posPMap`,
  `Papers.arxiv_1211_0308.posSelfAdjointExtensionsEquivCircle`,
  `Papers.arxiv_1211_0308.exists_distinct_selfAdjoint_extensions_posPMap`,
  `Papers.arxiv_1211_0308.hasDeficiencyIndicesOneOne_closure_momPMap`,
  `Papers.arxiv_1211_0308.not_isEssentiallySelfAdjoint_momPMap`,
  `Papers.arxiv_1211_0308.momSelfAdjointExtensionsEquivCircle`,
  `Papers.arxiv_1211_0308.exists_distinct_selfAdjoint_extensions_momPMap`.

## Source correspondence

Corresponds to `main.tex` (Section 2b, lines 382–445):
* `\label{thm}`, `\label{jacobic}` (lines 382–445):
  `momJacobiOffDiag`, `momPMap_eq_unitaryConj_minimalHalfLineJacobi`, `qInt_succ_sq_sub_mul`,
  `tendsto_posJacobiOffDiag_atTop`, `tendsto_inv_ratio_posJacobiOffDiag`,
  `summable_inv_posJacobiOffDiag`, `posJacobiOffDiag_mul_eq`,
  `posJacobiOffDiag_mul_ne_one_sub_q`, `posJacobiOffDiag_mul_lt_sq`,
  `hasDeficiencyIndicesOneOne_closure_posPMap`, `not_isEssentiallySelfAdjoint_posPMap`,
  `posSelfAdjointExtensionsEquivCircle`, `hasDeficiencyIndicesOneOne_closure_momPMap`,
  `not_isEssentiallySelfAdjoint_momPMap`, `momSelfAdjointExtensionsEquivCircle`.
  Note: `main.tex:435` prints `1 - q` in the denominator of $x_{n+1, \alpha} x_{n-1, \alpha}$
  instead of `q - 1` (`posJacobiOffDiag_mul_ne_one_sub_q`,
  `posJacobiOffDiag_mul_one_sub_q_witness_half_half`); `posJacobiOffDiag_mul_eq` proves the
  identity with the corrected positive denominator `qParam α β - 1`.
-/

public section

noncomputable section

open scoped LinearPMap

namespace Papers.arxiv_1211_0308

/-! ### Jacobi Realization of $\hat{p}$, Berezanskii Growth, and Theorem 2.1 -/

section JacobiAndTheorem21

/-- Off-diagonal Jacobi sequence $x_{n+1, \beta} = m_\beta^{-1} \sqrt{[n+1]_q}$ for $\hat{p}$. -/
def momJacobiOffDiag (α β : ℝ) (n : ℕ) : ℝ :=
  (mBeta α β)⁻¹ * Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1))

lemma momJacobiOffDiag_def (α β : ℝ) (n : ℕ) :
    momJacobiOffDiag α β n =
      (mBeta α β)⁻¹ * Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) := by rfl

/-- Unscaled off-diagonal Jacobi sequence $\sqrt{[n+1]_q}$ underlying $\hat{x}$ and $\hat{p}$. -/
def unitJacobiOffDiag (q : ℝ) (n : ℕ) : ℝ := Real.sqrt (QAnalogue.qInt q (n + 1))

lemma unitJacobiOffDiag_def (q : ℝ) (n : ℕ) :
    unitJacobiOffDiag q n = Real.sqrt (QAnalogue.qInt q (n + 1)) := by rfl

@[simp, grind =]
lemma unitJacobiOffDiag_zero (q : ℝ) : unitJacobiOffDiag q 0 = 1 := by
  rw [unitJacobiOffDiag_def, QAnalogue.qInt_one_right, Real.sqrt_one]

lemma posJacobiOffDiag_eq_mul_unitJacobiOffDiag (α β : ℝ) (n : ℕ) :
    posJacobiOffDiag α β n = (mAlpha α β)⁻¹ * unitJacobiOffDiag (qParam α β) n := by
  rw [posJacobiOffDiag_def, unitJacobiOffDiag_def]

lemma momJacobiOffDiag_eq_mul_unitJacobiOffDiag (α β : ℝ) (n : ℕ) :
    momJacobiOffDiag α β n = (mBeta α β)⁻¹ * unitJacobiOffDiag (qParam α β) n := by
  rw [momJacobiOffDiag_def, unitJacobiOffDiag_def]

/-- **Unitary Jacobi bridge for $\hat{p}$.** Conjugating
`minimalHalfLineJacobi (momJacobiOffDiag α β) 0` by `JacobiOperator.phaseUnitary` yields
`momPMap α β`. -/
theorem momPMap_eq_unitaryConj_minimalHalfLineJacobi (α β : ℝ) :
    momPMap α β =
      LinearPMap.unitaryConj JacobiOperator.phaseUnitary
        (JacobiOperator.minimalHalfLineJacobi (momJacobiOffDiag α β) 0) := by
  rw [momPMap_def]
  let R := LinearPMap.unitaryConj JacobiOperator.phaseUnitary
    (JacobiOperator.minimalHalfLineJacobi (momJacobiOffDiag α β) 0)
  have hdomM : (coreToPMap (momOpCore α β)).domain = JacobiOperator.finiteSupportSubmodule := by
    rw [coreToPMap_domain, fockCore_def]
  have hdomR : R.domain = JacobiOperator.finiteSupportSubmodule :=
    JacobiOperator.unitaryConj_phaseUnitary_minimalHalfLineJacobi_domain
      (momJacobiOffDiag α β) 0
  refine LinearPMap.ext (hdomM.trans hdomR.symm) fun x hxM _ ↦ ?_
  have hspan : x ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) := by
    rwa [← JacobiOperator.finiteSupportSubmodule_def, ← hdomM]
  have hmemM : ∀ y, y ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) →
      y ∈ (coreToPMap (momOpCore α β)).domain := fun y hy ↦ by
    rwa [hdomM, JacobiOperator.finiteSupportSubmodule_def]
  have hmemR : ∀ y, y ∈ Submodule.span ℂ (Set.range fun n : ℕ ↦ lp.single 2 n (1 : ℂ)) →
      y ∈ R.domain := fun y hy ↦ by
    rwa [hdomR, JacobiOperator.finiteSupportSubmodule_def]
  refine Submodule.span_induction
    (p := fun y hy ↦ coreToPMap (momOpCore α β) ⟨y, hmemM y hy⟩ = R ⟨y, hmemR y hy⟩)
    ?_ ?_ ?_ ?_ hspan
  · rintro y ⟨n, hn_eq⟩
    have hy : y = lp.single 2 n (1 : ℂ) := hn_eq.symm
    subst hy
    have hlhs : coreToPMap (momOpCore α β)
        ⟨lp.single 2 n (1 : ℂ), hmemM _ (Submodule.subset_span ⟨n, rfl⟩)⟩ =
        (momOpCore α β (fockBasisCore n) : FockSpace) := by
      rw [coreToPMap_apply_mem]
      exact congrArg (fun u : fockCore ↦ (momOpCore α β u : FockSpace))
        (Subtype.ext (by simp [coe_fockBasisCore, fockBasis_def]))
    rw [hlhs]
    cases n with
    | zero =>
      have hnR : lp.single 2 0 (1 : ℂ) ∈ R.domain :=
        hdomR.symm ▸ JacobiOperator.single_mem_finiteSupportSubmodule 0
      rw [JacobiOperator.unitaryConj_phaseUnitary_minimalHalfLineJacobi_apply_single
        (momJacobiOffDiag α β) 0 0 hnR, momOpCore_fockBasis_zero, Submodule.coe_smul,
        coe_fockBasisCore, fockBasis_def, momJacobiOffDiag_def]
      simp
    | succ k =>
      have hnR : lp.single 2 (k + 1) (1 : ℂ) ∈ R.domain :=
        hdomR.symm ▸ JacobiOperator.single_mem_finiteSupportSubmodule (k + 1)
      rw [JacobiOperator.unitaryConj_phaseUnitary_minimalHalfLineJacobi_apply_single
        (momJacobiOffDiag α β) 0 (k + 1) hnR, momOpCore_fockBasis_succ, Submodule.coe_sub,
        Submodule.coe_smul, Submodule.coe_smul, coe_fockBasisCore, coe_fockBasisCore,
        fockBasis_def, fockBasis_def]
      dsimp only
      rw [momJacobiOffDiag_def, momJacobiOffDiag_def]
      simp [mul_assoc]
  · change coreToPMap (momOpCore α β) 0 = R 0
    rw [(coreToPMap (momOpCore α β)).map_zero, R.map_zero]
  · intro y₁ y₂ hy₁ hy₂ ih₁ ih₂
    change coreToPMap (momOpCore α β) (⟨y₁, hmemM y₁ hy₁⟩ + ⟨y₂, hmemM y₂ hy₂⟩) =
      R (⟨y₁, hmemR y₁ hy₁⟩ + ⟨y₂, hmemR y₂ hy₂⟩)
    rw [(coreToPMap (momOpCore α β)).map_add, R.map_add, ih₁, ih₂]
  · intro c y₁ hy₁ ih₁
    change coreToPMap (momOpCore α β) (c • ⟨y₁, hmemM y₁ hy₁⟩) = R (c • ⟨y₁, hmemR y₁ hy₁⟩)
    rw [(coreToPMap (momOpCore α β)).map_smul, R.map_smul, ih₁]

/-- **Algebraic $q$-integer Turán identity**: in any commutative ring `R`,
$[k+1]_q^2 - [k+2]_q [k]_q = q^k$. -/
theorem qInt_succ_sq_sub_mul {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    QAnalogue.qInt q (k + 1) ^ 2 - QAnalogue.qInt q (k + 2) * QAnalogue.qInt q k = q ^ k := by
  linear_combination
    QAnalogue.qInt q (k + 1) * QAnalogue.qInt_succ' q k -
      QAnalogue.qInt q k * QAnalogue.qInt_succ' q (k + 1) +
      QAnalogue.qInt_succ q k

private lemma unitJacobiOffDiag_pos {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    0 < unitJacobiOffDiag q n :=
  Real.sqrt_pos.mpr (QCalculus.qInt_pos hq (Nat.succ_pos n))

private lemma tendsto_mul_unitJacobiOffDiag_atTop {c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    Filter.Tendsto (fun n : ℕ ↦ c * unitJacobiOffDiag q n) Filter.atTop Filter.atTop := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq.le
  have hqInt : Filter.Tendsto (fun n : ℕ ↦ QAnalogue.qInt q (n + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ by
      rw [QAnalogue.qInt_succ]
      have hnn : 0 ≤ QAnalogue.qInt q n := by
        cases n with
        | zero => simp
        | succ m => exact (QCalculus.qInt_pos hq0 (Nat.succ_pos m)).le
      linarith) (tendsto_pow_atTop_atTop_of_one_lt hq)
  exact Filter.Tendsto.const_mul_atTop hc
    ((Filter.Tendsto.comp Real.tendsto_sqrt_atTop hqInt).congr fun n ↦
      (unitJacobiOffDiag_def q n).symm)

private lemma tendsto_inv_ratio_mul_unitJacobiOffDiag {c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((c * unitJacobiOffDiag q (n + 1))⁻¹) / ((c * unitJacobiOffDiag q n)⁻¹))
      Filter.atTop (nhds (Real.sqrt q⁻¹)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpow0 : Filter.Tendsto (fun n : ℕ ↦ (q⁻¹) ^ (n + 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq)).comp (Filter.tendsto_add_atTop_nat 2)
  have hnum : Filter.Tendsto (fun n : ℕ ↦ q⁻¹ - (q⁻¹) ^ (n + 2)) Filter.atTop (nhds (q⁻¹ - 0)) :=
    tendsto_const_nhds.sub hpow0
  have hden : Filter.Tendsto (fun n : ℕ ↦ 1 - (q⁻¹) ^ (n + 2)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hpow0
  have hrat_inner : Filter.Tendsto
      (fun n : ℕ ↦ (q⁻¹ - (q⁻¹) ^ (n + 2)) / (1 - (q⁻¹) ^ (n + 2)))
      Filter.atTop (nhds q⁻¹) := by
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, sub_zero, div_one] at hdiv
    exact hdiv
  have hsqrt_lim : Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt ((q⁻¹ - (q⁻¹) ^ (n + 2)) / (1 - (q⁻¹) ^ (n + 2))))
      Filter.atTop (nhds (Real.sqrt q⁻¹)) :=
    (Real.continuous_sqrt.tendsto q⁻¹).comp hrat_inner
  refine hsqrt_lim.congr fun n ↦ ?_
  have hu0 : 0 < unitJacobiOffDiag q n := unitJacobiOffDiag_pos hq0.le n
  have hu1 : 0 < unitJacobiOffDiag q (n + 1) := unitJacobiOffDiag_pos hq0.le (n + 1)
  have hqn2 : q ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) hq0.ne'
  have hnum_nonneg : 0 ≤ QAnalogue.qInt q (n + 1) :=
    (QCalculus.qInt_pos hq0.le (Nat.succ_pos n)).le
  have hfrac_eq : (q⁻¹ - (q⁻¹) ^ (n + 2)) / (1 - (q⁻¹) ^ (n + 2)) =
      QAnalogue.qInt q (n + 1) / QAnalogue.qInt q (n + 2) := by
    rw [QCalculus.qInt_eq_one_sub_pow_div hq.ne', QCalculus.qInt_eq_one_sub_pow_div hq.ne',
      div_div_div_cancel_right₀ (sub_ne_zero.mpr hq.ne)]
    have h1qn2 : 1 - q ^ (n + 2) ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hq (by omega)).ne
    have h1qinv : 1 - (q⁻¹) ^ (n + 2) ≠ 0 :=
      sub_ne_zero.mpr
        (pow_lt_one₀ (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq) (by omega)).ne'
    rw [div_eq_div_iff h1qinv h1qn2]
    apply mul_left_cancel₀ hqn2
    have hcancel : q ^ (n + 2) * (q⁻¹) ^ (n + 2) = 1 := by
      rw [inv_pow, mul_inv_cancel₀ hqn2]
    have hq_step : q ^ (n + 2) * q⁻¹ = q ^ (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ q, mul_assoc, mul_inv_cancel₀ hq0.ne',
        mul_one]
    linear_combination (1 - q ^ (n + 1) - (1 - q ^ (n + 2))) * hcancel +
      (1 - q ^ (n + 2)) * hq_step
  change Real.sqrt ((q⁻¹ - (q⁻¹) ^ (n + 2)) / (1 - (q⁻¹) ^ (n + 2))) = _
  rw [hfrac_eq, Real.sqrt_div hnum_nonneg, ← unitJacobiOffDiag_def, ← unitJacobiOffDiag_def]
  field_simp [hc.ne', hu0.ne', hu1.ne']

private lemma summable_inv_mul_unitJacobiOffDiag {c q : ℝ} (hc : 0 < c) (hq : 1 < q) :
    Summable (fun n : ℕ ↦ (c * unitJacobiOffDiag q n)⁻¹) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsqrt_lt : Real.sqrt q⁻¹ < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; exact inv_lt_one_of_one_lt₀ hq)
  refine summable_of_ratio_test_tendsto_lt_one hsqrt_lt
    (Filter.Eventually.of_forall fun n ↦
      inv_ne_zero (mul_pos hc (unitJacobiOffDiag_pos hq0.le n)).ne') ?_
  refine (tendsto_inv_ratio_mul_unitJacobiOffDiag hc hq).congr fun n ↦ ?_
  rw [Real.norm_of_nonneg (inv_pos.mpr (mul_pos hc (unitJacobiOffDiag_pos hq0.le (n + 1)))).le,
    Real.norm_of_nonneg (inv_pos.mpr (mul_pos hc (unitJacobiOffDiag_pos hq0.le n))).le]

private lemma mul_unitJacobiOffDiag_mul_lt_sq {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (n : ℕ) :
    (c * unitJacobiOffDiag q (n + 2)) * (c * unitJacobiOffDiag q n) <
      (c * unitJacobiOffDiag q (n + 1)) ^ 2 := by
  have h1 : 0 < QAnalogue.qInt q (n + 1) := QCalculus.qInt_pos hq.le (Nat.succ_pos n)
  have h2 : 0 < QAnalogue.qInt q (n + 2) := QCalculus.qInt_pos hq.le (Nat.succ_pos (n + 1))
  have h3 : 0 < QAnalogue.qInt q (n + 3) := QCalculus.qInt_pos hq.le (Nat.succ_pos (n + 2))
  have hturan : QAnalogue.qInt q (n + 3) * QAnalogue.qInt q (n + 1) <
      QAnalogue.qInt q (n + 2) ^ 2 := by
    linarith [qInt_succ_sq_sub_mul q (n + 1), pow_pos hq (n + 1)]
  have hsqrt_lt : Real.sqrt (QAnalogue.qInt q (n + 3)) * Real.sqrt (QAnalogue.qInt q (n + 1)) <
      QAnalogue.qInt q (n + 2) := by
    rw [← Real.sqrt_mul h3.le]
    exact (Real.sqrt_lt_sqrt (mul_pos h3 h1).le hturan).trans_eq (Real.sqrt_sq h2.le)
  rw [unitJacobiOffDiag_def, unitJacobiOffDiag_def, unitJacobiOffDiag_def, mul_pow,
    Real.sq_sqrt h2.le]
  calc (c * Real.sqrt (QAnalogue.qInt q (n + 2 + 1))) *
          (c * Real.sqrt (QAnalogue.qInt q (n + 1)))
      = c ^ 2 *
          (Real.sqrt (QAnalogue.qInt q (n + 3)) * Real.sqrt (QAnalogue.qInt q (n + 1))) := by
        ring
    _ < c ^ 2 * QAnalogue.qInt q (n + 2) := mul_lt_mul_of_pos_left hsqrt_lt (pow_pos hc 2)

/-- Strict positivity $x_{n+1, \alpha} > 0$ on the admissible parameter domain. -/
theorem posJacobiOffDiag_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (n : ℕ) :
    0 < posJacobiOffDiag α β n := by
  rw [posJacobiOffDiag_eq_mul_unitJacobiOffDiag]
  exact mul_pos (inv_pos.mpr (mAlpha_pos hα hβ hαβ))
    (unitJacobiOffDiag_pos (qParam_pos hα hβ hαβ).le n)

/-- Strict positivity $x_{n+1, \beta} > 0$ on the admissible parameter domain. -/
theorem momJacobiOffDiag_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (n : ℕ) :
    0 < momJacobiOffDiag α β n := by
  rw [momJacobiOffDiag_eq_mul_unitJacobiOffDiag]
  exact mul_pos (inv_pos.mpr (mBeta_pos hα hβ hαβ))
    (unitJacobiOffDiag_pos (qParam_pos hα hβ hαβ).le n)

/-- Divergence $\lim_{n \to \infty} x_{n+1, \alpha} = +\infty$ (line 427). -/
theorem tendsto_posJacobiOffDiag_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    Filter.Tendsto (posJacobiOffDiag α β) Filter.atTop Filter.atTop :=
  (tendsto_mul_unitJacobiOffDiag_atTop (inv_pos.mpr (mAlpha_pos hα hβ hαβ))
    (one_lt_qParam hα hβ hαβ)).congr fun n ↦
    (posJacobiOffDiag_eq_mul_unitJacobiOffDiag α β n).symm

/-- Divergence $\lim_{n \to \infty} x_{n+1, \beta} = +\infty$ (line 427). -/
theorem tendsto_momJacobiOffDiag_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    Filter.Tendsto (momJacobiOffDiag α β) Filter.atTop Filter.atTop :=
  (tendsto_mul_unitJacobiOffDiag_atTop (inv_pos.mpr (mBeta_pos hα hβ hαβ))
    (one_lt_qParam hα hβ hαβ)).congr fun n ↦
    (momJacobiOffDiag_eq_mul_unitJacobiOffDiag α β n).symm

/-- Asymptotic inverse ratio limit $\lim_{n \to \infty} (x_{n+2, \alpha}^{-1} /
x_{n+1, \alpha}^{-1}) = q^{-1/2}$ (line 431). -/
theorem tendsto_inv_ratio_posJacobiOffDiag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (posJacobiOffDiag α β (n + 1))⁻¹ / (posJacobiOffDiag α β n)⁻¹)
      Filter.atTop (nhds (Real.sqrt (qParam α β)⁻¹)) := by
  refine (tendsto_inv_ratio_mul_unitJacobiOffDiag (inv_pos.mpr (mAlpha_pos hα hβ hαβ))
    (one_lt_qParam hα hβ hαβ)).congr fun n ↦ ?_
  rw [← posJacobiOffDiag_eq_mul_unitJacobiOffDiag, ← posJacobiOffDiag_eq_mul_unitJacobiOffDiag]

/-- Asymptotic inverse ratio limit $\lim_{n \to \infty} (x_{n+2, \beta}^{-1} /
x_{n+1, \beta}^{-1}) = q^{-1/2}$ (line 431). -/
theorem tendsto_inv_ratio_momJacobiOffDiag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ (momJacobiOffDiag α β (n + 1))⁻¹ / (momJacobiOffDiag α β n)⁻¹)
      Filter.atTop (nhds (Real.sqrt (qParam α β)⁻¹)) := by
  refine (tendsto_inv_ratio_mul_unitJacobiOffDiag (inv_pos.mpr (mBeta_pos hα hβ hαβ))
    (one_lt_qParam hα hβ hαβ)).congr fun n ↦ ?_
  rw [← momJacobiOffDiag_eq_mul_unitJacobiOffDiag, ← momJacobiOffDiag_eq_mul_unitJacobiOffDiag]

/-- Strict inequality $q(\alpha, \beta)^{-1/2} < 1$ on the admissible domain (line 431). -/
theorem sqrt_inv_qParam_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    Real.sqrt (qParam α β)⁻¹ < 1 := by
  rw [Real.sqrt_lt' zero_lt_one, one_pow]
  exact inv_lt_one_of_one_lt₀ (one_lt_qParam hα hβ hαβ)

/-- Convergence of $\sum_{n=0}^\infty x_{n+1, \alpha}^{-1}$ (line 429). -/
theorem summable_inv_posJacobiOffDiag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    Summable (fun n : ℕ ↦ (posJacobiOffDiag α β n)⁻¹) := by
  refine (summable_inv_mul_unitJacobiOffDiag (inv_pos.mpr (mAlpha_pos hα hβ hαβ))
    (one_lt_qParam hα hβ hαβ)).congr fun n ↦ ?_
  rw [← posJacobiOffDiag_eq_mul_unitJacobiOffDiag]

/-- Convergence of $\sum_{n=0}^\infty x_{n+1, \beta}^{-1}$ (line 429). -/
theorem summable_inv_momJacobiOffDiag {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    Summable (fun n : ℕ ↦ (momJacobiOffDiag α β n)⁻¹) := by
  refine (summable_inv_mul_unitJacobiOffDiag (inv_pos.mpr (mBeta_pos hα hβ hαβ))
    (one_lt_qParam hα hβ hαβ)).congr fun n ↦ ?_
  rw [← momJacobiOffDiag_eq_mul_unitJacobiOffDiag]

/-- Exact algebraic product formula from `main.tex:435` with corrected positive denominator
`qParam α β - 1` (note: `main.tex:435` prints `1 - q` instead of `q - 1`). -/
theorem posJacobiOffDiag_mul_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (n : ℕ) :
    posJacobiOffDiag α β (n + 2) * posJacobiOffDiag α β n =
      (mAlpha α β ^ 2 * (qParam α β - 1))⁻¹ *
        Real.sqrt
          (1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
            qParam α β ^ (2 * (n + 2))) := by
  have hq1 : 1 < qParam α β := one_lt_qParam hα hβ hαβ
  have hq0 : 0 < qParam α β := qParam_pos hα hβ hαβ
  have hqsub : 0 < qParam α β - 1 := sub_pos.mpr hq1
  have h1 : QAnalogue.qInt (qParam α β) (n + 1) = (qParam α β ^ (n + 1) - 1) / (qParam α β - 1) :=
    eq_div_of_mul_eq hqsub.ne' (QAnalogue.qInt_mul_sub_one (qParam α β) (n + 1))
  have h3 : QAnalogue.qInt (qParam α β) (n + 3) = (qParam α β ^ (n + 3) - 1) / (qParam α β - 1) :=
    eq_div_of_mul_eq hqsub.ne' (QAnalogue.qInt_mul_sub_one (qParam α β) (n + 3))
  have hnum : (qParam α β ^ (n + 3) - 1) * (qParam α β ^ (n + 1) - 1) =
      1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
        qParam α β ^ (2 * (n + 2)) := by
    have hq_inv : qParam α β ^ (n + 2) * (qParam α β)⁻¹ = qParam α β ^ (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (qParam α β), mul_assoc,
        mul_inv_cancel₀ hq0.ne', mul_one]
    have hq_succ : qParam α β ^ (n + 2) * qParam α β = qParam α β ^ (n + 3) := by
      rw [← pow_succ]
    have hq_sq : qParam α β ^ (n + 3) * qParam α β ^ (n + 1) = qParam α β ^ (2 * (n + 2)) := by
      rw [← pow_add]; congr 1; omega
    linear_combination hq_inv + hq_succ + hq_sq
  have hprod : QAnalogue.qInt (qParam α β) (n + 3) * QAnalogue.qInt (qParam α β) (n + 1) =
      (1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
          qParam α β ^ (2 * (n + 2))) /
        (qParam α β - 1) ^ 2 := by
    rw [h3, h1, div_mul_div_comm, ← sq, hnum]
  have hrad_nonneg :
      0 ≤ 1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
        qParam α β ^ (2 * (n + 2)) := by
    rw [← hnum]
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hq1.le)) (sub_nonneg.mpr (one_le_pow₀ hq1.le))
  have hq3_pos : 0 < QAnalogue.qInt (qParam α β) (n + 3) :=
    QCalculus.qInt_pos hq0.le (Nat.succ_pos (n + 2))
  rw [posJacobiOffDiag_def, posJacobiOffDiag_def]
  calc ((mAlpha α β)⁻¹ * Real.sqrt (QAnalogue.qInt (qParam α β) (n + 2 + 1))) *
          ((mAlpha α β)⁻¹ * Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)))
      = (mAlpha α β ^ 2)⁻¹ *
          (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 3)) *
            Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1))) := by ring
    _ = (mAlpha α β ^ 2)⁻¹ *
          Real.sqrt (QAnalogue.qInt (qParam α β) (n + 3) *
            QAnalogue.qInt (qParam α β) (n + 1)) := by
        rw [← Real.sqrt_mul hq3_pos.le]
    _ = (mAlpha α β ^ 2)⁻¹ *
          Real.sqrt
            ((1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
                qParam α β ^ (2 * (n + 2))) /
              (qParam α β - 1) ^ 2) := by rw [hprod]
    _ = (mAlpha α β ^ 2)⁻¹ *
          (Real.sqrt
              (1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
                qParam α β ^ (2 * (n + 2))) /
            (qParam α β - 1)) := by
        rw [Real.sqrt_div hrad_nonneg, Real.sqrt_sq hqsub.le]
    _ = (mAlpha α β ^ 2 * (qParam α β - 1))⁻¹ *
          Real.sqrt
            (1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
              qParam α β ^ (2 * (n + 2))) := by
        rw [mul_inv, div_eq_mul_inv]; ring

/-- **Disproof of the literal `1 - q` denominator in `main.tex:435`**: because $q > 1$, the
printed factor $(m_\alpha^2 (1 - q))^{-1}$ makes the right-hand side strictly negative, whereas
$x_{n+3,\alpha} x_{n+1,\alpha} > 0$. -/
theorem posJacobiOffDiag_mul_ne_one_sub_q {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (n : ℕ) :
    (mAlpha α β ^ 2 * (1 - qParam α β))⁻¹ *
        Real.sqrt
          (1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
            qParam α β ^ (2 * (n + 2))) ≠
      posJacobiOffDiag α β (n + 2) * posJacobiOffDiag α β n := by
  have hq1 : 1 < qParam α β := one_lt_qParam hα hβ hαβ
  have hq0 : 0 < qParam α β := qParam_pos hα hβ hαβ
  have hma : 0 < mAlpha α β := mAlpha_pos hα hβ hαβ
  have hrad_pos :
      0 < 1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
        qParam α β ^ (2 * (n + 2)) := by
    have hnum : (qParam α β ^ (n + 3) - 1) * (qParam α β ^ (n + 1) - 1) =
        1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
          qParam α β ^ (2 * (n + 2)) := by
      have hq_inv : qParam α β ^ (n + 2) * (qParam α β)⁻¹ = qParam α β ^ (n + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ (qParam α β), mul_assoc,
          mul_inv_cancel₀ hq0.ne', mul_one]
      have hq_succ : qParam α β ^ (n + 2) * qParam α β = qParam α β ^ (n + 3) := by
        rw [← pow_succ]
      have hq_sq : qParam α β ^ (n + 3) * qParam α β ^ (n + 1) = qParam α β ^ (2 * (n + 2)) := by
        rw [← pow_add]; congr 1; omega
      linear_combination hq_inv + hq_succ + hq_sq
    rw [← hnum]
    exact mul_pos (sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero _)))
      (sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero _)))
  have hlhs_neg :
      (mAlpha α β ^ 2 * (1 - qParam α β))⁻¹ *
          Real.sqrt
            (1 - qParam α β ^ (n + 2) * ((qParam α β)⁻¹ + qParam α β) +
              qParam α β ^ (2 * (n + 2))) < 0 :=
    mul_neg_of_neg_of_pos
      (inv_neg''.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos hma) (sub_neg.mpr hq1)))
      (Real.sqrt_pos.mpr hrad_pos)
  have hrhs_pos : 0 < posJacobiOffDiag α β (n + 2) * posJacobiOffDiag α β n :=
    mul_pos (posJacobiOffDiag_pos hα hβ hαβ (n + 2)) (posJacobiOffDiag_pos hα hβ hαβ n)
  exact (hlhs_neg.trans hrhs_pos).ne

/-- Concrete counterexample witness to `main.tex:435` at $\alpha = \beta = \frac{1}{2}$ ($q = 3$,
$m_\alpha = 1$) and $n = 0$: the printed formula gives
$-\sqrt{13} < 0 < x_{3,\alpha} x_{1,\alpha}$. -/
theorem posJacobiOffDiag_mul_one_sub_q_witness_half_half :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    (mAlpha α β ^ 2 * (1 - qParam α β))⁻¹ *
        Real.sqrt
          (1 - qParam α β ^ 2 * ((qParam α β)⁻¹ + qParam α β) +
            qParam α β ^ 4) < 0 ∧
      0 < posJacobiOffDiag α β 2 * posJacobiOffDiag α β 0 ∧
      (mAlpha α β ^ 2 * (1 - qParam α β))⁻¹ *
          Real.sqrt
            (1 - qParam α β ^ 2 * ((qParam α β)⁻¹ + qParam α β) +
              qParam α β ^ 4) ≠
        posJacobiOffDiag α β 2 * posJacobiOffDiag α β 0 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (1 / 2 : ℝ) * (1 / 2) < 1 := by norm_num
  have hq : qParam (1 / 2) (1 / 2) = 3 := by
    have hs : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
      rw [← sq, Real.sqrt_sq (by norm_num)]
    rw [qParam_def, hs]; norm_num
  have hm : mAlpha (1 / 2) (1 / 2) = 1 := by
    have hs : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
      rw [← sq, Real.sqrt_sq (by norm_num)]
    rw [mAlpha_def, hs]; norm_num
  have hlhs :
      (mAlpha (1 / 2) (1 / 2) ^ 2 * (1 - qParam (1 / 2) (1 / 2)))⁻¹ *
          Real.sqrt
            (1 - qParam (1 / 2) (1 / 2) ^ 2 *
                ((qParam (1 / 2) (1 / 2))⁻¹ + qParam (1 / 2) (1 / 2)) +
              qParam (1 / 2) (1 / 2) ^ 4) < 0 := by
    rw [hq, hm]
    have hnum : (1 - (3 : ℝ) ^ 2 * (3⁻¹ + 3) + 3 ^ 4 : ℝ) = 52 := by norm_num
    rw [hnum]
    exact mul_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hrhs : 0 < posJacobiOffDiag (1 / 2) (1 / 2) 2 * posJacobiOffDiag (1 / 2) (1 / 2) 0 :=
    mul_pos (posJacobiOffDiag_pos hα hβ hαβ 2) (posJacobiOffDiag_pos hα hβ hαβ 0)
  exact ⟨hlhs, hrhs, (hlhs.trans hrhs).ne⟩

/-- Strict log-concavity $x_{n+3, \alpha} x_{n+1, \alpha} < x_{n+2, \alpha}^2$ (line 435). -/
theorem posJacobiOffDiag_mul_lt_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (n : ℕ) :
    posJacobiOffDiag α β (n + 2) * posJacobiOffDiag α β n <
      posJacobiOffDiag α β (n + 1) ^ 2 := by
  rw [posJacobiOffDiag_eq_mul_unitJacobiOffDiag, posJacobiOffDiag_eq_mul_unitJacobiOffDiag,
    posJacobiOffDiag_eq_mul_unitJacobiOffDiag]
  exact mul_unitJacobiOffDiag_mul_lt_sq (inv_pos.mpr (mAlpha_pos hα hβ hαβ))
    (qParam_pos hα hβ hαβ) n

/-- Strict log-concavity $x_{n+3, \beta} x_{n+1, \beta} < x_{n+2, \beta}^2$ (line 435). -/
theorem momJacobiOffDiag_mul_lt_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (n : ℕ) :
    momJacobiOffDiag α β (n + 2) * momJacobiOffDiag α β n <
      momJacobiOffDiag α β (n + 1) ^ 2 := by
  rw [momJacobiOffDiag_eq_mul_unitJacobiOffDiag, momJacobiOffDiag_eq_mul_unitJacobiOffDiag,
    momJacobiOffDiag_eq_mul_unitJacobiOffDiag]
  exact mul_unitJacobiOffDiag_mul_lt_sq (inv_pos.mpr (mBeta_pos hα hβ hαβ))
    (qParam_pos hα hβ hαβ) n

/-- **Theorem 2.1 (`\label{thm}`, position deficiency indices).** For $\alpha, \beta > 0$ with
$\alpha\beta < 1$, `(posPMap α β).closure` has deficiency indices $(1, 1)$. -/
theorem hasDeficiencyIndicesOneOne_closure_posPMap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    (posPMap α β).closure.HasDeficiencyIndicesOneOne := by
  rw [posPMap_eq_minimalHalfLineJacobi]
  exact JacobiOperator.hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_berezanskii
    (posJacobiOffDiag_pos hα hβ hαβ) ⟨0, fun _ ↦ by simp⟩
    (summable_inv_posJacobiOffDiag hα hβ hαβ)
    ⟨0, fun n _ ↦ (posJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩

/-- **Theorem 2.1 (`\label{thm}`, position non-essential-self-adjointness).** For
$\alpha, \beta > 0$ with $\alpha\beta < 1$, `posPMap α β` is not essentially self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_posPMap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    ¬ (posPMap α β).IsEssentiallySelfAdjoint := by
  rw [posPMap_eq_minimalHalfLineJacobi]
  exact JacobiOperator.not_isEssentiallySelfAdjoint_minimalHalfLineJacobi_of_berezanskii
    (posJacobiOffDiag_pos hα hβ hαβ) ⟨0, fun _ ↦ by simp⟩
    (summable_inv_posJacobiOffDiag hα hβ hαβ)
    ⟨0, fun n _ ↦ (posJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩

/-- Equivalence of self-adjoint extension subtypes induced by equality of symmetric operators. -/
def selfAdjointExtensionsCongr {T S : FockSpace →ₗ.[ℂ] FockSpace} (h : T = S) :
    {A : FockSpace →ₗ.[ℂ] FockSpace // T ≤ A ∧ IsSelfAdjoint A} ≃
      {A : FockSpace →ₗ.[ℂ] FockSpace // S ≤ A ∧ IsSelfAdjoint A} where
  toFun A := ⟨A.1, h ▸ A.2.1, A.2.2⟩
  invFun A := ⟨A.1, h.symm ▸ A.2.1, A.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Theorem 2.1 (`\label{thm}`, position extension family).** Canonical bijection between all
self-adjoint extensions of `posPMap α β` and `Circle`. -/
def posSelfAdjointExtensionsEquivCircle {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    {A : FockSpace →ₗ.[ℂ] FockSpace // posPMap α β ≤ A ∧ IsSelfAdjoint A} ≃ Circle :=
  (selfAdjointExtensionsCongr (posPMap_eq_minimalHalfLineJacobi α β)).trans
    (JacobiOperator.selfAdjointExtensionsEquivCircleOfBerezanskii (posJacobiOffDiag α β) 0
      (posJacobiOffDiag_pos hα hβ hαβ) ⟨0, fun _ ↦ by simp⟩
      (summable_inv_posJacobiOffDiag hα hβ hαβ)
      ⟨0, fun n _ ↦ (posJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩)

lemma posSelfAdjointExtensionsEquivCircle_def {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    posSelfAdjointExtensionsEquivCircle hα hβ hαβ =
      (selfAdjointExtensionsCongr (posPMap_eq_minimalHalfLineJacobi α β)).trans
        (JacobiOperator.selfAdjointExtensionsEquivCircleOfBerezanskii (posJacobiOffDiag α β) 0
          (posJacobiOffDiag_pos hα hβ hαβ) ⟨0, fun _ ↦ by simp⟩
          (summable_inv_posJacobiOffDiag hα hβ hαβ)
          ⟨0, fun n _ ↦ (posJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩) := by rfl

/-- `posPMap α β` admits distinct self-adjoint extensions on `FockSpace`. -/
theorem exists_distinct_selfAdjoint_extensions_posPMap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    ∃ A₁ A₂ : FockSpace →ₗ.[ℂ] FockSpace,
      posPMap α β ≤ A₁ ∧ IsSelfAdjoint A₁ ∧
      posPMap α β ≤ A₂ ∧ IsSelfAdjoint A₂ ∧ A₁ ≠ A₂ := by
  let e := posSelfAdjointExtensionsEquivCircle hα hβ hαβ
  exact ⟨(e.symm 1).1, (e.symm (-1)).1, (e.symm 1).2.1, (e.symm 1).2.2,
    (e.symm (-1)).2.1, (e.symm (-1)).2.2,
    fun hEq ↦ (Circle.neg_ne_self (1 : Circle)).symm (e.symm.injective (Subtype.ext hEq))⟩

/-- **Theorem 2.1 (`\label{thm}`, momentum deficiency indices).** For $\alpha, \beta > 0$ with
$\alpha\beta < 1$, `(momPMap α β).closure` has deficiency indices $(1, 1)$. -/
theorem hasDeficiencyIndicesOneOne_closure_momPMap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    (momPMap α β).closure.HasDeficiencyIndicesOneOne := by
  rw [momPMap_eq_unitaryConj_minimalHalfLineJacobi,
    JacobiOperator.hasDeficiencyIndicesOneOne_closure_unitaryConj_iff]
  exact JacobiOperator.hasDeficiencyIndicesOneOne_closure_minimalHalfLineJacobi_of_berezanskii
    (momJacobiOffDiag_pos hα hβ hαβ) ⟨0, fun _ ↦ by simp⟩
    (summable_inv_momJacobiOffDiag hα hβ hαβ)
    ⟨0, fun n _ ↦ (momJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩

/-- **Theorem 2.1 (`\label{thm}`, momentum non-essential-self-adjointness).** For
$\alpha, \beta > 0$ with $\alpha\beta < 1$, `momPMap α β` is not essentially self-adjoint. -/
theorem not_isEssentiallySelfAdjoint_momPMap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    ¬ (momPMap α β).IsEssentiallySelfAdjoint :=
  LinearPMap.not_isEssentiallySelfAdjoint_of_closure_hasDeficiencyIndicesOneOne
    (by rw [momPMap_def, coreToPMap_domain]; exact dense_fockCore)
    (momPMap_isFormalAdjoint α β) (hasDeficiencyIndicesOneOne_closure_momPMap hα hβ hαβ)

/-- **Theorem 2.1 (`\label{thm}`, momentum extension family).** Canonical bijection between all
self-adjoint extensions of `momPMap α β` and `Circle`. -/
def momSelfAdjointExtensionsEquivCircle {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) :
    {B : FockSpace →ₗ.[ℂ] FockSpace // momPMap α β ≤ B ∧ IsSelfAdjoint B} ≃ Circle :=
  ((selfAdjointExtensionsCongr (momPMap_eq_unitaryConj_minimalHalfLineJacobi α β)).trans
    (JacobiOperator.selfAdjointExtensionsEquivOfUnitaryConj JacobiOperator.phaseUnitary
      (JacobiOperator.minimalHalfLineJacobi (momJacobiOffDiag α β) 0)).symm).trans
    (JacobiOperator.selfAdjointExtensionsEquivCircleOfBerezanskii (momJacobiOffDiag α β) 0
      (momJacobiOffDiag_pos hα hβ hαβ) ⟨0, fun _ ↦ by simp⟩
      (summable_inv_momJacobiOffDiag hα hβ hαβ)
      ⟨0, fun n _ ↦ (momJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩)

lemma momSelfAdjointExtensionsEquivCircle_def {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    momSelfAdjointExtensionsEquivCircle hα hβ hαβ =
      ((selfAdjointExtensionsCongr (momPMap_eq_unitaryConj_minimalHalfLineJacobi α β)).trans
        (JacobiOperator.selfAdjointExtensionsEquivOfUnitaryConj JacobiOperator.phaseUnitary
          (JacobiOperator.minimalHalfLineJacobi (momJacobiOffDiag α β) 0)).symm).trans
        (JacobiOperator.selfAdjointExtensionsEquivCircleOfBerezanskii (momJacobiOffDiag α β) 0
          (momJacobiOffDiag_pos hα hβ hαβ) ⟨0, fun _ ↦ by simp⟩
          (summable_inv_momJacobiOffDiag hα hβ hαβ)
          ⟨0, fun n _ ↦ (momJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩) := by rfl

/-- `momPMap α β` admits distinct self-adjoint extensions on `FockSpace`. -/
theorem exists_distinct_selfAdjoint_extensions_momPMap {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    ∃ B₁ B₂ : FockSpace →ₗ.[ℂ] FockSpace,
      momPMap α β ≤ B₁ ∧ IsSelfAdjoint B₁ ∧
      momPMap α β ≤ B₂ ∧ IsSelfAdjoint B₂ ∧ B₁ ≠ B₂ := by
  let e := momSelfAdjointExtensionsEquivCircle hα hβ hαβ
  exact ⟨(e.symm 1).1, (e.symm (-1)).1, (e.symm 1).2.1, (e.symm 1).2.2,
    (e.symm (-1)).2.1, (e.symm (-1)).2.2,
    fun hEq ↦ (Circle.neg_ne_self (1 : Circle)).symm (e.symm.injective (Subtype.ext hEq))⟩

end JacobiAndTheorem21

end Papers.arxiv_1211_0308

end

end
