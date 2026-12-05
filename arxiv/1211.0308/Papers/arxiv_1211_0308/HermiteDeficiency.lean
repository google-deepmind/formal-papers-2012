/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Analysis.QCalculus.ContinuousHermite
public import Papers.arxiv_1211_0308.SelfAdjointExtensions

import PaperLib.Analysis.QCalculus.Basic
import Papers.arxiv_1211_0308.FockHamiltonian

/-!
# Deficiency Subspaces and Position/Momentum $q$-Hermite Polynomials

Formalization of the deficiency subspace representations and $q$-Hermite polynomial bridges in
Section 2b of M. N. Hounkonnou, D. Ousmane Samary, E. Baloïtcha, and S. Arjika,
*$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in a $2D$-phase space*
(`arXiv:1211.0308v1`, `main.tex`, lines 446–526) in Lean with
standard Lean axioms.

Building on `SelfAdjointExtensions` and `QCalculus.ContinuousHermite`, this module formalizes:
1. **Position and momentum formal eigenpolynomials and $\ell^2$ deficiency states**:
   `unscaledEigenPoly`, `posEigenPoly`, and `momEigenPoly`, three-term recurrences, $\ell^2$
   membership across $\mathbb{C}$, adjoint eigenvalue
   equations, and exact one-dimensional deficiency-subspace spans for `posEigenState` and
   `momEigenState`.
2. **Continuous $q$-Hermite polynomial bridges**:
   identities relating `unscaledEigenPoly`, `posEigenPoly`, and `momEigenPoly` to
   `QCalculus.continuousQHermite` and `QCalculus.signedContinuousQHermite` for both
   $0 \le q < 1$ and $q > 1$.
3. **Imaginary-argument $q$-Hermite recurrence sign (Erratum 3, line 491 vs. line 524)**:
   disproof of the `-` recurrence for `QCalculus.continuousQHermite` at $n = 1$ across all
   $q \ne 1$ and $p \in \mathbb{C}$ (`erratum3_mom_hermite_sign_disproof`, witnessed at
   $\alpha = \beta = \frac{1}{2}$ in `erratum3_witness_half_half`), alongside the exact `+`
   recurrence for `continuousQHermite` and `-` recurrence for `signedContinuousQHermite`.

## Main declarations

* `Papers.arxiv_1211_0308.unscaledEigenPoly`,
  `Papers.arxiv_1211_0308.unscaledEigenPoly_recurrence`,
  `Papers.arxiv_1211_0308.posEigenPoly`, `Papers.arxiv_1211_0308.posEigenPoly_recurrence`,
  `Papers.arxiv_1211_0308.memℓp_posEigenPoly`, `Papers.arxiv_1211_0308.posEigenState`,
  `Papers.arxiv_1211_0308.deficiencySubspace_posPMap_eq`,
  `Papers.arxiv_1211_0308.deficiencySubspace_closure_posPMap_eq`,
  `Papers.arxiv_1211_0308.posPMap_adjoint_posEigenState`.
* `Papers.arxiv_1211_0308.unscaledEigenPoly_mul_sqrt_qPochhammer`,
  `Papers.arxiv_1211_0308.unscaledEigenPoly_mul_sqrt_qFactorial_of_one_lt`,
  `Papers.arxiv_1211_0308.posEigenPoly_eq_signedContinuousQHermite`,
  `Papers.arxiv_1211_0308.posEigenPoly_eq_continuousQHermite`.
* `Papers.arxiv_1211_0308.momEigenPoly`, `Papers.arxiv_1211_0308.momEigenPoly_recurrence`,
  `Papers.arxiv_1211_0308.memℓp_momFormalEigenSeq`,
  `Papers.arxiv_1211_0308.memℓp_momEigenPoly`,
  `Papers.arxiv_1211_0308.momEigenState`,
  `Papers.arxiv_1211_0308.momEigenState_eq_phaseUnitary`,
  `Papers.arxiv_1211_0308.deficiencySubspace_momPMap_eq`,
  `Papers.arxiv_1211_0308.deficiencySubspace_closure_momPMap_eq`,
  `Papers.arxiv_1211_0308.momPMap_adjoint_momEigenState`,
  `Papers.arxiv_1211_0308.momEigenPoly_eq_continuousQHermite`,
  `Papers.arxiv_1211_0308.momEigenPoly_eq_signedContinuousQHermite`.
* `Papers.arxiv_1211_0308.continuousQHermite_imag_recurrence`,
  `Papers.arxiv_1211_0308.signedContinuousQHermite_imag_recurrence`,
  `Papers.arxiv_1211_0308.erratum3_mom_hermite_sign_disproof`,
  `Papers.arxiv_1211_0308.erratum3_witness_half_half`.

## Source correspondence

Corresponds to `main.tex` (Section 2b, lines 446–526):
* `\label{pol}`, `\label{sakl}` (lines 446–497):
  `unscaledEigenPoly`, `unscaledEigenPoly_recurrence`, `posEigenPoly`, `posEigenPoly_recurrence`,
  `posEigenState`, `posPMap_adjoint_posEigenState`, `deficiencySubspace_closure_posPMap_eq`,
  `unscaledEigenPoly_mul_sqrt_qPochhammer`, `posEigenPoly_eq_signedContinuousQHermite`,
  `posEigenPoly_eq_continuousQHermite`.
* `\label{lab5}`, `\label{saki}` (lines 498–526):
  `momEigenPoly`, `momEigenPoly_recurrence`, `momEigenState`, `momPMap_adjoint_momEigenState`,
  `deficiencySubspace_closure_momPMap_eq`, `momEigenPoly_eq_continuousQHermite`,
  `momEigenPoly_eq_signedContinuousQHermite`, `signedContinuousQHermite_imag_recurrence`,
  `erratum3_mom_hermite_sign_disproof`.

## Formalization Notes

3. **Sign discrepancy in the imaginary-argument continuous $q$-Hermite recurrence (Section 2,
   line 491 vs. line 524)**:
   Line 491 defines $H_{n, q}$ by $2 x H_{n, q}(x) = H_{n+1, q}(x) + (1 - q^n) H_{n-1, q}(x)$
   (`QCalculus.continuousQHermite`). Substituting $x \mapsto i p$ into the same polynomial family
   preserves the `+` sign (`continuousQHermite_imag_recurrence`), whereas line 524 writes
   $2 i p H_{n, q}(i p) = H_{n+1, q}(i p) - (1 - q^n) H_{n-1, q}(i p)$. For every $q \ne 1$ and
   every $p \in \mathbb{C}$, the `-` recurrence fails at $n = 1$ with discrepancy $2(1 - q) \ne 0$
   (`erratum3_mom_hermite_sign_disproof`, instantiated on the admissible domain at
   $\alpha = \beta = \frac{1}{2}$, $q = 3$ in `erratum3_witness_half_half`), while the signed
   family $H_n^{(-)}(i p \mid q) = i^n H_n(p \mid q)$ (`QCalculus.signedContinuousQHermite`)
   satisfies the `-` recurrence (`signedContinuousQHermite_imag_recurrence`).
-/

public section

noncomputable section

open scoped LinearPMap

namespace Papers.arxiv_1211_0308

/-! ### Deficiency Subspaces and Position/Momentum $q$-Hermite Polynomials -/

section DeficiencyAndQHermite

private lemma unitJacobiOffDiag_pos {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    0 < unitJacobiOffDiag q n := by
  rw [unitJacobiOffDiag_def]
  exact Real.sqrt_pos.mpr (QCalculus.qInt_pos hq (Nat.succ_pos n))

/-- Unscaled formal eigensolution sequence $P_n(z)$ for off-diagonal $\sqrt{[n+1]_q}$. -/
def unscaledEigenPoly (q : ℝ) (z : ℂ) : ℕ → ℂ :=
  JacobiOperator.formalEigenSeq (unitJacobiOffDiag q) 0 z

lemma unscaledEigenPoly_def (q : ℝ) (z : ℂ) :
    unscaledEigenPoly q z = JacobiOperator.formalEigenSeq (unitJacobiOffDiag q) 0 z := by rfl

@[simp, grind =]
theorem unscaledEigenPoly_zero (q : ℝ) (z : ℂ) : unscaledEigenPoly q z 0 = 1 := by
  rw [unscaledEigenPoly_def, JacobiOperator.formalEigenSeq_zero]

@[simp, grind =]
theorem unscaledEigenPoly_one (q : ℝ) (z : ℂ) : unscaledEigenPoly q z 1 = z := by
  rw [unscaledEigenPoly_def, JacobiOperator.formalEigenSeq_one, Pi.zero_apply,
    unitJacobiOffDiag_zero]; simp

/-- Three-term recurrence `\label{pol}` (line 450):
$\sqrt{[n+2]_q}\, P_{n+2}(z) + \sqrt{[n+1]_q}\, P_n(z) = z\, P_{n+1}(z)$ for $q \ge 0$. -/
theorem unscaledEigenPoly_recurrence {q : ℝ} (hq : 0 ≤ q) (z : ℂ) (n : ℕ) :
    (Real.sqrt (QAnalogue.qInt q (n + 2)) : ℂ) * unscaledEigenPoly q z (n + 2) +
        (Real.sqrt (QAnalogue.qInt q (n + 1)) : ℂ) * unscaledEigenPoly q z n =
      z * unscaledEigenPoly q z (n + 1) := by
  have ha : ∀ k : ℕ, unitJacobiOffDiag q k ≠ 0 := fun k ↦ (unitJacobiOffDiag_pos hq k).ne'
  simpa only [JacobiOperator.halfLineFormalDiff_succ, Pi.zero_apply, Complex.ofReal_zero,
    zero_mul, add_zero, unitJacobiOffDiag_def, ← unscaledEigenPoly_def] using
    JacobiOperator.halfLineFormalDiff_formalEigenSeq (b := 0) ha z (n + 1)

private lemma formalEigenSeq_inv_mul_offDiag {m : ℝ} (hm : m ≠ 0) (a : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    JacobiOperator.formalEigenSeq (fun k ↦ m⁻¹ * a k) 0 z n =
      JacobiOperator.formalEigenSeq a 0 ((m : ℂ) * z) n := by
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [JacobiOperator.formalEigenSeq_one, Pi.zero_apply, Complex.ofReal_zero, sub_zero,
      Complex.ofReal_mul, Complex.ofReal_inv]
    by_cases ha0 : (a 0 : ℂ) = 0 <;> [simp [ha0]; field_simp [hmC, ha0]]
  | more k ih0 ih1 =>
    simp only [JacobiOperator.formalEigenSeq_succ_succ, Pi.zero_apply, Complex.ofReal_zero,
      sub_zero, Complex.ofReal_mul, Complex.ofReal_inv, ih0, ih1]
    by_cases hak : (a (k + 1) : ℂ) = 0 <;> [simp [hak]; field_simp [hmC, hak]]

/-- Position formal eigenpolynomial $P_{n, q}(x)$ solving $\hat{x}|x, q\rangle = x|x, q\rangle$
(`\label{lab3}`, line 456). -/
def posEigenPoly (α β : ℝ) (x : ℂ) : ℕ → ℂ :=
  JacobiOperator.formalEigenSeq (posJacobiOffDiag α β) 0 x

lemma posEigenPoly_def (α β : ℝ) (x : ℂ) :
    posEigenPoly α β x = JacobiOperator.formalEigenSeq (posJacobiOffDiag α β) 0 x := by rfl

@[simp, grind =]
theorem posEigenPoly_zero (α β : ℝ) (x : ℂ) : posEigenPoly α β x 0 = 1 := by
  rw [posEigenPoly_def, JacobiOperator.formalEigenSeq_zero]

/-- Rescaling relation $P_{n, q}(x) = P_n(m_\alpha x)$ on the admissible domain. -/
theorem posEigenPoly_eq_unscaledEigenPoly {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (x : ℂ) (n : ℕ) :
    posEigenPoly α β x n = unscaledEigenPoly (qParam α β) ((mAlpha α β : ℂ) * x) n := by
  have hfun : posJacobiOffDiag α β = fun k ↦ (mAlpha α β)⁻¹ * unitJacobiOffDiag (qParam α β) k :=
    funext (posJacobiOffDiag_eq_mul_unitJacobiOffDiag α β)
  rw [posEigenPoly_def, hfun, formalEigenSeq_inv_mul_offDiag (mAlpha_pos hα hβ hαβ).ne',
    ← unscaledEigenPoly_def]

theorem posEigenPoly_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (x : ℂ) :
    posEigenPoly α β x 1 = (mAlpha α β : ℂ) * x := by
  rw [posEigenPoly_eq_unscaledEigenPoly hα hβ hαβ, unscaledEigenPoly_one]

/-- Three-term recurrence for $P_{n, q}(x)$ (line 460):
$m_\alpha x\, P_{n+1, q}(x) = \sqrt{[n+2]_q}\, P_{n+2, q}(x) + \sqrt{[n+1]_q}\, P_{n, q}(x)$. -/
theorem posEigenPoly_recurrence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (x : ℂ) (n : ℕ) :
    (mAlpha α β : ℂ) * x * posEigenPoly α β x (n + 1) =
      (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 2)) : ℂ) * posEigenPoly α β x (n + 2) +
        (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) : ℂ) * posEigenPoly α β x n := by
  simp only [posEigenPoly_eq_unscaledEigenPoly hα hβ hαβ]
  exact (unscaledEigenPoly_recurrence (qParam_pos hα hβ hαβ).le
    ((mAlpha α β : ℂ) * x) n).symm

/-- Square-summability $\sum_{n=0}^\infty |P_{n, q}(z)|^2 < \infty$ for every
$z \in \mathbb{C}$. -/
theorem memℓp_posEigenPoly {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (z : ℂ) :
    Memℓp (posEigenPoly α β z) 2 :=
  JacobiOperator.memℓp_formalEigenSeq_of_berezanskii (posJacobiOffDiag_pos hα hβ hαβ)
    ⟨0, fun _ ↦ by simp⟩ (summable_inv_posJacobiOffDiag hα hβ hαβ)
    ⟨0, fun n _ ↦ (posJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩ z

/-- Position deficiency state $|z, q\rangle = \sum_{n=0}^\infty P_{n, q}(z) |n, q\rangle \in
\mathcal{F}$. -/
def posEigenState (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) : FockSpace :=
  ⟨posEigenPoly α β z, memℓp_posEigenPoly hα hβ hαβ z⟩

lemma posEigenState_def (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (z : ℂ) :
    posEigenState α β hα hβ hαβ z =
      ⟨posEigenPoly α β z, memℓp_posEigenPoly hα hβ hαβ z⟩ := by rfl

@[simp, grind =]
lemma posEigenState_apply (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (z : ℂ)
    (n : ℕ) :
    posEigenState α β hα hβ hαβ z n = posEigenPoly α β z n := by rfl

theorem posEigenState_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    posEigenState α β hα hβ hαβ z ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun f : FockSpace ↦ f 0) h0
  simp only [posEigenState_apply, posEigenPoly_zero, lp.coeFn_zero, Pi.zero_apply,
    one_ne_zero] at hval

/-- Exact deficiency subspace of `posPMap α β` at $z \in \mathbb{C}$. -/
theorem deficiencySubspace_posPMap_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    (posPMap α β).deficiencySubspace z = Submodule.span ℂ {posEigenState α β hα hβ hαβ z} := by
  rw [posPMap_eq_minimalHalfLineJacobi]
  exact JacobiOperator.deficiencySubspace_minimalHalfLineJacobi_eq
    (fun n ↦ (posJacobiOffDiag_pos hα hβ hαβ n).ne') (memℓp_posEigenPoly hα hβ hαβ z)

/-- Exact deficiency subspace of `(posPMap α β).closure` at $z \in \mathbb{C}$. -/
theorem deficiencySubspace_closure_posPMap_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (z : ℂ) :
    (posPMap α β).closure.deficiencySubspace z =
      Submodule.span ℂ {posEigenState α β hα hβ hαβ z} := by
  rw [posPMap_eq_minimalHalfLineJacobi]
  exact JacobiOperator.deficiencySubspace_closure_minimalHalfLineJacobi_eq
    (fun n ↦ (posJacobiOffDiag_pos hα hβ hαβ n).ne') (memℓp_posEigenPoly hα hβ hαβ z)

theorem posEigenState_mem_adjoint_domain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    posEigenState α β hα hβ hαβ z ∈ (posPMap α β)†.domain :=
  ((LinearPMap.mem_deficiencySubspace_iff _ _ _).mp
    ((deficiencySubspace_posPMap_eq hα hβ hαβ z).symm ▸ Submodule.subset_span rfl)).1

/-- Adjoint eigenvalue equation $\hat{x}^* |z, q\rangle = z |z, q\rangle$. -/
theorem posPMap_adjoint_posEigenState {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    (posPMap α β)†
        ⟨posEigenState α β hα hβ hαβ z, posEigenState_mem_adjoint_domain hα hβ hαβ z⟩ =
      z • posEigenState α β hα hβ hαβ z :=
  ((LinearPMap.mem_deficiencySubspace_iff _ _ _).mp
    ((deficiencySubspace_posPMap_eq hα hβ hαβ z).symm ▸ Submodule.subset_span rfl)).2

private lemma qPochhammer_self_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    0 < TauCeti.qPochhammer q q n := by
  rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial]
  exact mul_pos (pow_pos (sub_pos.mpr hq1) n) (QCalculus.qFactorial_pos hq0 n)

/-- **Classical $0 \le q < 1$ continuous $q$-Hermite bridge (`\label{sak}`,
lines 474–493)**: $(q; q)_n^{1/2} P_n(z) = H_n(\sqrt{1 - q}\, z / 2 \mid q)$. -/
theorem unscaledEigenPoly_mul_sqrt_qPochhammer {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (z : ℂ)
    (n : ℕ) :
    (Real.sqrt (TauCeti.qPochhammer q q n) : ℂ) * unscaledEigenPoly q z n =
      QCalculus.continuousQHermite n (q : ℂ) ((Real.sqrt (1 - q) : ℂ) * z / 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero, pow_zero, mul_one, one_mul,
      unscaledEigenPoly_one, QCalculus.continuousQHermite_one]; ring
  | more k ih0 ih1 =>
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hsub1 : 0 < 1 - q ^ (k + 1) := sub_pos.mpr (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero k))
    have hpoch1 : Real.sqrt (TauCeti.qPochhammer q q (k + 1)) =
        Real.sqrt (TauCeti.qPochhammer q q k) * Real.sqrt (1 - q ^ (k + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ',
        Real.sqrt_mul (qPochhammer_self_pos hq0 hq1 k).le]
    have hpoch2 : Real.sqrt (TauCeti.qPochhammer q q (k + 2)) =
        Real.sqrt (TauCeti.qPochhammer q q (k + 1)) * Real.sqrt (1 - q ^ (k + 2)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ',
        Real.sqrt_mul (qPochhammer_self_pos hq0 hq1 (k + 1)).le]
    have hqint1 : Real.sqrt (1 - q) * Real.sqrt (QAnalogue.qInt q (k + 1)) =
        Real.sqrt (1 - q ^ (k + 1)) := by
      rw [← Real.sqrt_mul h1q.le, QAnalogue.one_sub_mul_qInt]
    have hqint2 : Real.sqrt (1 - q) * Real.sqrt (QAnalogue.qInt q (k + 2)) =
        Real.sqrt (1 - q ^ (k + 2)) := by
      rw [← Real.sqrt_mul h1q.le, QAnalogue.one_sub_mul_qInt]
    have hc2 : (Real.sqrt (TauCeti.qPochhammer q q (k + 2)) : ℂ) =
        (Real.sqrt (TauCeti.qPochhammer q q (k + 1)) : ℂ) * (Real.sqrt (1 - q) : ℂ) *
          (Real.sqrt (QAnalogue.qInt q (k + 2)) : ℂ) := by
      rw [hpoch2, ← hqint2]; push_cast; ring
    have hc1 : (1 - (q : ℂ) ^ (k + 1)) * (Real.sqrt (TauCeti.qPochhammer q q k) : ℂ) =
        (Real.sqrt (TauCeti.qPochhammer q q (k + 1)) : ℂ) * (Real.sqrt (1 - q) : ℂ) *
          (Real.sqrt (QAnalogue.qInt q (k + 1)) : ℂ) := by
      have hsq : 1 - q ^ (k + 1) =
          Real.sqrt (1 - q ^ (k + 1)) * Real.sqrt (1 - q ^ (k + 1)) :=
        (Real.mul_self_sqrt hsub1.le).symm
      exact_mod_cast (by rw [hpoch1, ← hqint1, hsq, ← hqint1]; ring :
        (1 - q ^ (k + 1)) * Real.sqrt (TauCeti.qPochhammer q q k) = _)
    rw [QCalculus.continuousQHermite_succ_succ, ← ih1, ← ih0]
    linear_combination
      unscaledEigenPoly q z (k + 2) * hc2 + unscaledEigenPoly q z k * hc1 +
        (Real.sqrt (TauCeti.qPochhammer q q (k + 1)) : ℂ) * (Real.sqrt (1 - q) : ℂ) *
          unscaledEigenPoly_recurrence hq0 z k

/-- **Unscaled $q > 1$ signed continuous $q$-Hermite bridge**: for $q > 1$,
$(\sqrt{q - 1})^n \sqrt{[n]_q!}\, P_n(z) = H_n^{(-)}(\sqrt{q - 1}\, z / 2 \mid q)$. -/
theorem unscaledEigenPoly_mul_sqrt_qFactorial_of_one_lt {q : ℝ} (hq : 1 < q) (z : ℂ) (n : ℕ) :
    (((Real.sqrt (q - 1)) ^ n * Real.sqrt (QAnalogue.qFactorial q n) : ℝ) : ℂ) *
        unscaledEigenPoly q z n =
      QCalculus.signedContinuousQHermite n (q : ℂ) ((Real.sqrt (q - 1) : ℂ) * z / 2) := by
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pow_one, QAnalogue.qFactorial_one_right, Real.sqrt_one, mul_one, unscaledEigenPoly_one,
      QCalculus.signedContinuousQHermite_one]; ring
  | more k ih0 ih1 =>
    let s : ℕ → ℝ := fun m ↦ (Real.sqrt (q - 1)) ^ m * Real.sqrt (QAnalogue.qFactorial q m)
    have hs_succ : ∀ m : ℕ, s (m + 1) =
        s m * Real.sqrt (q - 1) * Real.sqrt (QAnalogue.qInt q (m + 1)) := fun m ↦ by
      dsimp only [s]
      rw [pow_succ, QAnalogue.qFactorial_succ, Real.sqrt_mul (QCalculus.qFactorial_pos hq0 m).le]
      ring
    have hc1 : (s k : ℂ) * ((q : ℂ) ^ (k + 1) - 1) =
        (s (k + 1) : ℂ) * (Real.sqrt (q - 1) : ℂ) *
          (Real.sqrt (QAnalogue.qInt q (k + 1)) : ℂ) := by
      have hreal : s k * (q ^ (k + 1) - 1) =
          s (k + 1) * Real.sqrt (q - 1) * Real.sqrt (QAnalogue.qInt q (k + 1)) := by
        rw [hs_succ k, ← QAnalogue.qInt_mul_sub_one]
        have hsq1 : Real.sqrt (q - 1) ^ 2 = q - 1 := Real.sq_sqrt hq1.le
        have hsq2 : Real.sqrt (QAnalogue.qInt q (k + 1)) ^ 2 = QAnalogue.qInt q (k + 1) :=
          Real.sq_sqrt (QCalculus.qInt_pos hq0 (Nat.succ_pos k)).le
        linear_combination
          -(s k * Real.sqrt (QAnalogue.qInt q (k + 1)) ^ 2) * hsq1 - (s k * (q - 1)) * hsq2
      exact_mod_cast hreal
    have hc2 : (s (k + 2) : ℂ) =
        (s (k + 1) : ℂ) * (Real.sqrt (q - 1) : ℂ) *
          (Real.sqrt (QAnalogue.qInt q (k + 2)) : ℂ) := by exact_mod_cast hs_succ (k + 1)
    change (s (k + 2) : ℂ) * unscaledEigenPoly q z (k + 2) = _
    rw [QCalculus.signedContinuousQHermite_succ_succ, ← ih1, ← ih0]
    linear_combination
      unscaledEigenPoly q z (k + 2) * hc2 + unscaledEigenPoly q z k * hc1 +
        (s (k + 1) : ℂ) * (Real.sqrt (q - 1) : ℂ) * unscaledEigenPoly_recurrence hq0 z k

private lemma scale_qFactorial_pos {q : ℝ} (hq : 1 < q) (n : ℕ) :
    0 < (Real.sqrt (q - 1)) ^ n * Real.sqrt (QAnalogue.qFactorial q n) :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr hq)) n)
    (Real.sqrt_pos.mpr (QCalculus.qFactorial_pos (zero_lt_one.trans hq).le n))

private lemma signedContinuousQHermite_eq_neg_I_pow_mul_continuousQHermite (n : ℕ) (q y : ℂ) :
    QCalculus.signedContinuousQHermite n q y =
      (-Complex.I) ^ n * QCalculus.continuousQHermite n q (Complex.I * y) := by
  rw [QCalculus.signedContinuousQHermite_complex_eq,
    show -Complex.I * y = -(Complex.I * y) by ring,
    QCalculus.continuousQHermite_neg, ← mul_assoc, ← mul_pow]; simp

/-- **Position $q$-Hermite representation (real signed form, $q > 1$)**:
$P_{n, q}(x) = ((\sqrt{q - 1})^n \sqrt{[n]_q!})^{-1} H_n^{(-)}(\sqrt{q - 1}\, m_\alpha x / 2 \mid
q)$. -/
theorem posEigenPoly_eq_signedContinuousQHermite {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (x : ℂ) (n : ℕ) :
    posEigenPoly α β x n =
      (((Real.sqrt (qParam α β - 1)) ^ n *
          Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ)⁻¹ *
        QCalculus.signedContinuousQHermite n (qParam α β : ℂ)
          ((Real.sqrt (qParam α β - 1) * mAlpha α β : ℂ) * x / 2) := by
  have hq : 1 < qParam α β := one_lt_qParam hα hβ hαβ
  have hs_ne : (((Real.sqrt (qParam α β - 1)) ^ n *
      Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scale_qFactorial_pos hq n).ne'
  rw [posEigenPoly_eq_unscaledEigenPoly hα hβ hαβ]
  have hid := unscaledEigenPoly_mul_sqrt_qFactorial_of_one_lt hq ((mAlpha α β : ℂ) * x) n
  have harg : (Real.sqrt (qParam α β - 1) : ℂ) * ((mAlpha α β : ℂ) * x) / 2 =
      (Real.sqrt (qParam α β - 1) * mAlpha α β : ℂ) * x / 2 := by ring
  rw [← harg, ← hid, inv_mul_cancel_left₀ hs_ne]

/-- **Position $q$-Hermite representation (complex standard form, $q > 1$)**:
$P_{n, q}(x) = (-i)^n ((\sqrt{q - 1})^n \sqrt{[n]_q!})^{-1}
H_n(i \sqrt{q - 1}\, m_\alpha x / 2 \mid q)$. -/
theorem posEigenPoly_eq_continuousQHermite {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (x : ℂ) (n : ℕ) :
    posEigenPoly α β x n =
      (-Complex.I) ^ n *
        (((Real.sqrt (qParam α β - 1)) ^ n *
            Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ)⁻¹ *
        QCalculus.continuousQHermite n (qParam α β : ℂ)
          (Complex.I * (Real.sqrt (qParam α β - 1) * mAlpha α β : ℂ) * x / 2) := by
  rw [posEigenPoly_eq_signedContinuousQHermite hα hβ hαβ,
    signedContinuousQHermite_eq_neg_I_pow_mul_continuousQHermite]
  have harg : Complex.I * ((Real.sqrt (qParam α β - 1) * mAlpha α β : ℂ) * x / 2) =
      Complex.I * (Real.sqrt (qParam α β - 1) * mAlpha α β : ℂ) * x / 2 := by ring
  rw [harg]; ring

/-- Momentum formal eigenpolynomial $Q_{n, q}(p) = i^n u^{(p)}_n$ solving
$\hat{p}|p, q\rangle = p|p, q\rangle$ (`\label{lab5}`, line 501). -/
def momEigenPoly (α β : ℝ) (p : ℂ) : ℕ → ℂ :=
  fun n ↦ Complex.I ^ n * JacobiOperator.formalEigenSeq (momJacobiOffDiag α β) 0 p n

lemma momEigenPoly_def (α β : ℝ) (p : ℂ) :
    momEigenPoly α β p =
      fun n ↦ Complex.I ^ n * JacobiOperator.formalEigenSeq (momJacobiOffDiag α β) 0 p n := by
  rfl

@[simp, grind =]
theorem momEigenPoly_zero (α β : ℝ) (p : ℂ) : momEigenPoly α β p 0 = 1 := by
  rw [momEigenPoly_def]; simp

theorem momEigenPoly_eq_pow_I_mul_unscaledEigenPoly {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (p : ℂ) (n : ℕ) :
    momEigenPoly α β p n =
      Complex.I ^ n * unscaledEigenPoly (qParam α β) ((mBeta α β : ℂ) * p) n := by
  have hfun : momJacobiOffDiag α β = fun k ↦ (mBeta α β)⁻¹ * unitJacobiOffDiag (qParam α β) k :=
    funext (momJacobiOffDiag_eq_mul_unitJacobiOffDiag α β)
  rw [momEigenPoly_def]; dsimp only
  rw [hfun, formalEigenSeq_inv_mul_offDiag (mBeta_pos hα hβ hαβ).ne', ← unscaledEigenPoly_def]

theorem momEigenPoly_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (p : ℂ) :
    momEigenPoly α β p 1 = Complex.I * (mBeta α β : ℂ) * p := by
  rw [momEigenPoly_eq_pow_I_mul_unscaledEigenPoly hα hβ hαβ, pow_one, unscaledEigenPoly_one,
    mul_assoc]

/-- Three-term recurrence for $Q_{n, q}(p)$ (line 505):
$i m_\beta p\, Q_{n+1, q}(p) = \sqrt{[n+2]_q}\, Q_{n+2, q}(p) - \sqrt{[n+1]_q}\, Q_{n, q}(p)$. -/
theorem momEigenPoly_recurrence {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (p : ℂ) (n : ℕ) :
    Complex.I * (mBeta α β : ℂ) * p * momEigenPoly α β p (n + 1) =
      (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 2)) : ℂ) * momEigenPoly α β p (n + 2) -
        (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) : ℂ) * momEigenPoly α β p n := by
  simp only [momEigenPoly_eq_pow_I_mul_unscaledEigenPoly hα hβ hαβ]
  have hrec := unscaledEigenPoly_recurrence (qParam_pos hα hβ hαβ).le ((mBeta α β : ℂ) * p) n
  have hI2 : Complex.I ^ (n + 2) = -Complex.I ^ n := by rw [pow_add, Complex.I_sq]; ring
  calc Complex.I * (mBeta α β : ℂ) * p *
          (Complex.I ^ (n + 1) *
            unscaledEigenPoly (qParam α β) ((mBeta α β : ℂ) * p) (n + 1))
      = Complex.I ^ (n + 2) *
          (((mBeta α β : ℂ) * p) *
            unscaledEigenPoly (qParam α β) ((mBeta α β : ℂ) * p) (n + 1)) := by
        rw [pow_succ']; ring
    _ = Complex.I ^ (n + 2) *
          ((Real.sqrt (QAnalogue.qInt (qParam α β) (n + 2)) : ℂ) *
              unscaledEigenPoly (qParam α β) ((mBeta α β : ℂ) * p) (n + 2) +
            (Real.sqrt (QAnalogue.qInt (qParam α β) (n + 1)) : ℂ) *
              unscaledEigenPoly (qParam α β) ((mBeta α β : ℂ) * p) n) := by rw [← hrec]
    _ = _ := by rw [mul_add]; nth_rw 2 [hI2]; ring

/-- Square-summability of the unrotated momentum formal eigensolution sequence. -/
theorem memℓp_momFormalEigenSeq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    Memℓp (JacobiOperator.formalEigenSeq (momJacobiOffDiag α β) 0 z) 2 :=
  JacobiOperator.memℓp_formalEigenSeq_of_berezanskii (momJacobiOffDiag_pos hα hβ hαβ)
    ⟨0, fun _ ↦ by simp⟩ (summable_inv_momJacobiOffDiag hα hβ hαβ)
    ⟨0, fun n _ ↦ (momJacobiOffDiag_mul_lt_sq hα hβ hαβ n).le⟩ z

/-- Square-summability $\sum_{n=0}^\infty |Q_{n, q}(z)|^2 < \infty$ for every
$z \in \mathbb{C}$. -/
theorem memℓp_momEigenPoly {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (z : ℂ) :
    Memℓp (momEigenPoly α β z) 2 := by
  rw [momEigenPoly_def]
  refine Memℓp.mono' (memℓp_momFormalEigenSeq hα hβ hαβ z) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]

/-- Momentum deficiency state $|z, q\rangle_{\mathrm{mom}} = \sum_{n=0}^\infty Q_{n, q}(z)
|n, q\rangle \in \mathcal{F}$. -/
def momEigenState (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) : FockSpace :=
  ⟨momEigenPoly α β z, memℓp_momEigenPoly hα hβ hαβ z⟩

lemma momEigenState_def (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (z : ℂ) :
    momEigenState α β hα hβ hαβ z =
      ⟨momEigenPoly α β z, memℓp_momEigenPoly hα hβ hαβ z⟩ := by rfl

@[simp, grind =]
lemma momEigenState_apply (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (z : ℂ)
    (n : ℕ) :
    momEigenState α β hα hβ hαβ z n = momEigenPoly α β z n := by rfl

theorem momEigenState_eq_phaseUnitary {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    momEigenState α β hα hβ hαβ z =
      JacobiOperator.phaseUnitary ⟨JacobiOperator.formalEigenSeq (momJacobiOffDiag α β) 0 z,
        memℓp_momFormalEigenSeq hα hβ hαβ z⟩ := by
  ext n; rw [momEigenState_apply, JacobiOperator.phaseUnitary_apply, momEigenPoly_def]

theorem momEigenState_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    momEigenState α β hα hβ hαβ z ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun f : FockSpace ↦ f 0) h0
  simp only [momEigenState_apply, momEigenPoly_zero, lp.coeFn_zero, Pi.zero_apply,
    one_ne_zero] at hval

/-- Exact deficiency subspace of `momPMap α β` at $z \in \mathbb{C}$. -/
theorem deficiencySubspace_momPMap_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    (momPMap α β).deficiencySubspace z =
      Submodule.span ℂ {momEigenState α β hα hβ hαβ z} := by
  rw [momPMap_eq_unitaryConj_minimalHalfLineJacobi,
    JacobiOperator.deficiencySubspace_unitaryConj,
    JacobiOperator.deficiencySubspace_minimalHalfLineJacobi_eq
      (fun n ↦ (momJacobiOffDiag_pos hα hβ hαβ n).ne') (memℓp_momFormalEigenSeq hα hβ hαβ z),
    Submodule.map_span, Set.image_singleton, momEigenState_eq_phaseUnitary hα hβ hαβ z]
  rfl

/-- Exact deficiency subspace of `(momPMap α β).closure` at $z \in \mathbb{C}$. -/
theorem deficiencySubspace_closure_momPMap_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (z : ℂ) :
    (momPMap α β).closure.deficiencySubspace z =
      Submodule.span ℂ {momEigenState α β hα hβ hαβ z} := by
  rw [momPMap_eq_unitaryConj_minimalHalfLineJacobi, LinearPMap.closure_unitaryConj,
    JacobiOperator.deficiencySubspace_unitaryConj,
    JacobiOperator.deficiencySubspace_closure_minimalHalfLineJacobi_eq
      (fun n ↦ (momJacobiOffDiag_pos hα hβ hαβ n).ne') (memℓp_momFormalEigenSeq hα hβ hαβ z),
    Submodule.map_span, Set.image_singleton, momEigenState_eq_phaseUnitary hα hβ hαβ z]
  rfl

theorem momEigenState_mem_adjoint_domain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    momEigenState α β hα hβ hαβ z ∈ (momPMap α β)†.domain :=
  ((LinearPMap.mem_deficiencySubspace_iff _ _ _).mp
    ((deficiencySubspace_momPMap_eq hα hβ hαβ z).symm ▸ Submodule.subset_span rfl)).1

/-- Adjoint eigenvalue equation $\hat{p}^* |z, q\rangle_{\mathrm{mom}} =
z |z, q\rangle_{\mathrm{mom}}$. -/
theorem momPMap_adjoint_momEigenState {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (z : ℂ) :
    (momPMap α β)†
        ⟨momEigenState α β hα hβ hαβ z, momEigenState_mem_adjoint_domain hα hβ hαβ z⟩ =
      z • momEigenState α β hα hβ hαβ z :=
  ((LinearPMap.mem_deficiencySubspace_iff _ _ _).mp
    ((deficiencySubspace_momPMap_eq hα hβ hαβ z).symm ▸ Submodule.subset_span rfl)).2

/-- **Momentum $q$-Hermite representation (standard `continuousQHermite` form)**:
$Q_{n, q}(p) = ((\sqrt{q - 1})^n \sqrt{[n]_q!})^{-1}
H_n(i \sqrt{q - 1}\, m_\beta p / 2 \mid q)$. -/
theorem momEigenPoly_eq_continuousQHermite {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (p : ℂ) (n : ℕ) :
    momEigenPoly α β p n =
      (((Real.sqrt (qParam α β - 1)) ^ n *
          Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ)⁻¹ *
        QCalculus.continuousQHermite n (qParam α β : ℂ)
          (Complex.I * (Real.sqrt (qParam α β - 1) * mBeta α β : ℂ) * p / 2) := by
  have hq : 1 < qParam α β := one_lt_qParam hα hβ hαβ
  have hs_ne : (((Real.sqrt (qParam α β - 1)) ^ n *
      Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (scale_qFactorial_pos hq n).ne'
  rw [momEigenPoly_eq_pow_I_mul_unscaledEigenPoly hα hβ hαβ]
  have hid := unscaledEigenPoly_mul_sqrt_qFactorial_of_one_lt hq ((mBeta α β : ℂ) * p) n
  have hu : unscaledEigenPoly (qParam α β) ((mBeta α β : ℂ) * p) n =
      (((Real.sqrt (qParam α β - 1)) ^ n *
          Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ)⁻¹ *
        QCalculus.signedContinuousQHermite n (qParam α β : ℂ)
          ((Real.sqrt (qParam α β - 1) : ℂ) * ((mBeta α β : ℂ) * p) / 2) := by
    rw [← hid, inv_mul_cancel_left₀ hs_ne]
  have hI_cancel : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  rw [hu, signedContinuousQHermite_eq_neg_I_pow_mul_continuousQHermite]
  have harg : Complex.I * ((Real.sqrt (qParam α β - 1) : ℂ) * ((mBeta α β : ℂ) * p) / 2) =
      Complex.I * (Real.sqrt (qParam α β - 1) * mBeta α β : ℂ) * p / 2 := by ring
  rw [harg]
  linear_combination
    (((Real.sqrt (qParam α β - 1)) ^ n *
        Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ)⁻¹ *
      QCalculus.continuousQHermite n (qParam α β : ℂ)
        (Complex.I * (Real.sqrt (qParam α β - 1) * mBeta α β : ℂ) * p / 2) * hI_cancel

/-- **Momentum $q$-Hermite representation (real signed form)**:
$Q_{n, q}(p) = i^n ((\sqrt{q - 1})^n \sqrt{[n]_q!})^{-1}
H_n^{(-)}(\sqrt{q - 1}\, m_\beta p / 2 \mid q)$. -/
theorem momEigenPoly_eq_signedContinuousQHermite {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) (p : ℂ) (n : ℕ) :
    momEigenPoly α β p n =
      Complex.I ^ n *
        (((Real.sqrt (qParam α β - 1)) ^ n *
            Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ)⁻¹ *
        QCalculus.signedContinuousQHermite n (qParam α β : ℂ)
          ((Real.sqrt (qParam α β - 1) * mBeta α β : ℂ) * p / 2) := by
  rw [momEigenPoly_eq_continuousQHermite hα hβ hαβ,
    signedContinuousQHermite_eq_neg_I_pow_mul_continuousQHermite]
  have hI_cancel : Complex.I ^ n * (-Complex.I) ^ n = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  have harg : Complex.I * ((Real.sqrt (qParam α β - 1) * mBeta α β : ℂ) * p / 2) =
      Complex.I * (Real.sqrt (qParam α β - 1) * mBeta α β : ℂ) * p / 2 := by ring
  rw [harg]
  linear_combination
    -((((Real.sqrt (qParam α β - 1)) ^ n *
        Real.sqrt (QAnalogue.qFactorial (qParam α β) n) : ℝ) : ℂ)⁻¹ *
      QCalculus.continuousQHermite n (qParam α β : ℂ)
        (Complex.I * (Real.sqrt (qParam α β - 1) * mBeta α β : ℂ) * p / 2)) * hI_cancel

/-- Repaired imaginary-argument recurrence for `QCalculus.continuousQHermite` (`+` sign of line
491): $2 i p\, H_{n+1}(i p \mid q) = H_{n+2}(i p \mid q) + (1 - q^{n+1}) H_n(i p \mid q)$. -/
theorem continuousQHermite_imag_recurrence (n : ℕ) (q p : ℂ) :
    2 * (Complex.I * p) * QCalculus.continuousQHermite (n + 1) q (Complex.I * p) =
      QCalculus.continuousQHermite (n + 2) q (Complex.I * p) +
        (1 - q ^ (n + 1)) * QCalculus.continuousQHermite n q (Complex.I * p) := by
  rw [QCalculus.continuousQHermite_succ_succ]; ring

/-- Repaired recurrence via `QCalculus.signedContinuousQHermite` (`-` sign of line 524):
$2 i p\, H_{n+1}^{(-)}(i p \mid q) = H_{n+2}^{(-)}(i p \mid q) - (1 - q^{n+1})
H_n^{(-)}(i p \mid q)$. -/
theorem signedContinuousQHermite_imag_recurrence (n : ℕ) (q p : ℂ) :
    2 * (Complex.I * p) * QCalculus.signedContinuousQHermite (n + 1) q (Complex.I * p) =
      QCalculus.signedContinuousQHermite (n + 2) q (Complex.I * p) -
        (1 - q ^ (n + 1)) * QCalculus.signedContinuousQHermite n q (Complex.I * p) := by
  rw [QCalculus.signedContinuousQHermite_succ_succ]; ring

/-- **Disproof of the literal sign in line 524 (`erratum3_mom_hermite_sign_disproof`).** For every
$q \ne 1$ and every $p \in \mathbb{C}$, `QCalculus.continuousQHermite` does not satisfy
$2 i p H_1(i p \mid q) = H_2(i p \mid q) - (1 - q) H_0(i p \mid q)$. -/
theorem erratum3_mom_hermite_sign_disproof {q : ℂ} (hq : q ≠ 1) (p : ℂ) :
    2 * (Complex.I * p) * QCalculus.continuousQHermite 1 q (Complex.I * p) ≠
      QCalculus.continuousQHermite 2 q (Complex.I * p) -
        (1 - q ^ 1) * QCalculus.continuousQHermite 0 q (Complex.I * p) := by
  rw [QCalculus.continuousQHermite_two, QCalculus.continuousQHermite_one,
    QCalculus.continuousQHermite_zero]
  intro heq
  have hdiff : (2 : ℂ) * (1 - q) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hdiff with h2 | hsub
  · norm_num at h2
  · exact hq (sub_eq_zero.mp hsub).symm

/-- Admissible-domain counterexample witness for Erratum 3 at $\alpha = \beta = \frac{1}{2}$
($q = 3$, $p = 1$). -/
theorem erratum3_witness_half_half :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) * (1 / 2) < 1 ∧
      qParam (1 / 2) (1 / 2) = 3 ∧
      2 * (Complex.I * (1 : ℂ)) *
          QCalculus.continuousQHermite 1 (qParam (1 / 2) (1 / 2) : ℂ) (Complex.I * 1) ≠
        QCalculus.continuousQHermite 2 (qParam (1 / 2) (1 / 2) : ℂ) (Complex.I * 1) -
          (1 - (qParam (1 / 2) (1 / 2) : ℂ) ^ 1) *
            QCalculus.continuousQHermite 0 (qParam (1 / 2) (1 / 2) : ℂ) (Complex.I * 1) := by
  have hq : (qParam (1 / 2) (1 / 2) : ℂ) ≠ 1 := by rw [qParam_half_half]; norm_num
  exact ⟨by norm_num, by norm_num, qParam_half_half, erratum3_mom_hermite_sign_disproof hq 1⟩

end DeficiencyAndQHermite

end Papers.arxiv_1211_0308

end

end
