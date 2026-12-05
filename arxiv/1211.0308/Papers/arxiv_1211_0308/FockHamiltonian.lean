/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1211_0308.FockOperators

import PaperLib.Analysis.QCalculus.Basic

/-!
# Deformed Harmonic Oscillator Hamiltonian, Energy Spectrum, and Joint Witness

Formalization of the Hamiltonian spectrum and factor-of-2 discrepancy in Section 2a of
M. N. Hounkonnou, D. Ousmane Samary, E. Baloïtcha, and S. Arjika,
*$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in a $2D$-phase space*
(`arXiv:1211.0308v1`, `main.tex`, lines 358–375).

## Main declarations

* `Papers.arxiv_1211_0308.deformedEnergy`, `Papers.arxiv_1211_0308.one_half_le_deformedEnergy`,
  `Papers.arxiv_1211_0308.deformedEnergy_pos`: energy levels
  $\mathcal{E}_n(q) = \frac{1}{2}([n]_q + [n+1]_q)$ and strict positivity for $q \ge 0$.
* `Papers.arxiv_1211_0308.hamiltonianCore`, `Papers.arxiv_1211_0308.halfHamiltonianCore`,
  `Papers.arxiv_1211_0308.hamiltonianPMap`, `Papers.arxiv_1211_0308.halfHamiltonianPMap`,
  `Papers.arxiv_1211_0308.hamiltonianCore_fockBasis`,
  `Papers.arxiv_1211_0308.halfHamiltonianCore_fockBasis`: Fock-basis eigenvalues for
  $\hat{H} = \hat{b}\hat{b}^\dagger + \hat{b}^\dagger\hat{b}$ and its half-rescaled version
  $\frac{1}{2}(\hat{b}\hat{b}^\dagger + \hat{b}^\dagger\hat{b})$.
* `Papers.arxiv_1211_0308.hamiltonianCore_fockBasis_ne_deformedEnergy`,
  `Papers.arxiv_1211_0308.erratum2_witness_zero`: disproof and concrete witness for the literal
  factor-of-2 eigenvalue statement.
* `Papers.arxiv_1211_0308.qParam_half_half`, `Papers.arxiv_1211_0308.mAlpha_half_half`,
  `Papers.arxiv_1211_0308.mBeta_half_half`,
  `Papers.arxiv_1211_0308.intended_domain_witness_half_half`: joint non-vacuity witness at
  $\alpha = \beta = \frac{1}{2}$ ($q = 3$).

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 358–375):
* `\label{folie}` (lines 358–362): `deformedEnergy`, `hamiltonianCore`, `halfHamiltonianCore`,
  `hamiltonianCore_fockBasis`, `halfHamiltonianCore_fockBasis`.
* Line 375 ($\hat{H}|n, q\rangle = \mathcal{E}_n|n, q\rangle$):
  `hamiltonianCore_fockBasis_eq_two_mul_deformedEnergy`,
  `hamiltonianCore_fockBasis_ne_deformedEnergy`, `erratum2_witness_zero`.

## Formalization Notes

2. **Factor-of-2 discrepancy in the Hamiltonian eigenvalue (Section 2, lines 358–375)**:
   The source defines $\hat{H} = \hat{b}\hat{b}^\dagger + \hat{b}^\dagger\hat{b}$ alongside
   $\hat{H}|n, q\rangle = \mathcal{E}_n |n, q\rangle$ with $\mathcal{E}_n = \frac{1}{2}([n]_q +
   [n+1]_q)$. On `\label{Harmonic2b}` for every $q \ge 0$, $\hat{H}|n, q\rangle =
   2\mathcal{E}_n |n, q\rangle \ne \mathcal{E}_n |n, q\rangle$
   (`hamiltonianCore_fockBasis_ne_deformedEnergy`, `erratum2_witness_zero`), while
   $\frac{1}{2}(\hat{b}\hat{b}^\dagger + \hat{b}^\dagger\hat{b})$ has eigenvalues $\mathcal{E}_n$
   (`halfHamiltonianCore_fockBasis`).
-/

public section

noncomputable section

open scoped InnerProductSpace LinearPMap

namespace Papers.arxiv_1211_0308

/-! ### Harmonic oscillator Hamiltonian, energy spectrum, and factor-of-2 discrepancy -/

section Hamiltonian

/-- The deformed harmonic oscillator energy levels
$\mathcal{E}_n(q) = \frac{1}{2}([n]_q + [n+1]_q)$. -/
def deformedEnergy (q : ℝ) (n : ℕ) : ℝ :=
  (1 / 2) * (QAnalogue.qInt q n + QAnalogue.qInt q (n + 1))

lemma deformedEnergy_def (q : ℝ) (n : ℕ) :
    deformedEnergy q n = (1 / 2) * (QAnalogue.qInt q n + QAnalogue.qInt q (n + 1)) := by rfl

@[simp, grind =]
lemma deformedEnergy_zero (q : ℝ) : deformedEnergy q 0 = 1 / 2 := by simp [deformedEnergy_def]

@[simp, grind =]
lemma deformedEnergy_one_left (n : ℕ) : deformedEnergy 1 n = (n : ℝ) + 1 / 2 := by
  simp only [deformedEnergy_def, QAnalogue.qInt_one_left, Nat.cast_add, Nat.cast_one]; ring

/-- Lower bound $\frac{1}{2} \le \mathcal{E}_n(q)$ for every $q \ge 0$ and $n \in \mathbb{N}$. -/
theorem one_half_le_deformedEnergy {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    1 / 2 ≤ deformedEnergy q n := by
  rw [deformedEnergy_def]
  have h1 : 0 ≤ QAnalogue.qInt q n := by
    cases n with
    | zero => simp
    | succ k => exact (QCalculus.qInt_pos hq (Nat.succ_pos k)).le
  have h2 : 1 ≤ QAnalogue.qInt q (n + 1) := by
    rw [QAnalogue.qInt_succ']; linarith [mul_nonneg hq h1]
  linarith

/-- Strict positivity $0 < \mathcal{E}_n(q)$ for every $q \ge 0$ and $n \in \mathbb{N}$. -/
theorem deformedEnergy_pos {q : ℝ} (hq : 0 ≤ q) (n : ℕ) : 0 < deformedEnergy q n :=
  lt_of_lt_of_le (by norm_num) (one_half_le_deformedEnergy hq n)

/-- The literal Hamiltonian $\hat{H} = \hat{b}\hat{b}^\dagger + \hat{b}^\dagger\hat{b}$ on
`fockCore`. -/
def hamiltonianCore (q : ℝ) : fockCore →ₗ[ℂ] fockCore :=
  annihilCore q ∘ₗ createCore q + createCore q ∘ₗ annihilCore q

lemma hamiltonianCore_def (q : ℝ) :
    hamiltonianCore q = annihilCore q ∘ₗ createCore q + createCore q ∘ₗ annihilCore q := by rfl

/-- The half-rescaled Hamiltonian $\hat{H}_{1/2} = \frac{1}{2}(\hat{b}\hat{b}^\dagger +
\hat{b}^\dagger\hat{b})$ on `fockCore`. -/
def halfHamiltonianCore (q : ℝ) : fockCore →ₗ[ℂ] fockCore := (1 / 2 : ℂ) • hamiltonianCore q

lemma halfHamiltonianCore_def (q : ℝ) :
    halfHamiltonianCore q = (1 / 2 : ℂ) • hamiltonianCore q := by rfl

/-- The literal Hamiltonian $\hat{H}$ as a densely defined `LinearPMap`. -/
def hamiltonianPMap (q : ℝ) : FockSpace →ₗ.[ℂ] FockSpace := coreToPMap (hamiltonianCore q)

lemma hamiltonianPMap_def (q : ℝ) : hamiltonianPMap q = coreToPMap (hamiltonianCore q) := by rfl

/-- The half-rescaled Hamiltonian $\hat{H}_{1/2}$ as a densely defined `LinearPMap`. -/
def halfHamiltonianPMap (q : ℝ) : FockSpace →ₗ.[ℂ] FockSpace :=
  coreToPMap (halfHamiltonianCore q)

lemma halfHamiltonianPMap_def (q : ℝ) :
    halfHamiltonianPMap q = coreToPMap (halfHamiltonianCore q) := by rfl

/-- Symmetry of `hamiltonianCore q` on `fockCore`. -/
theorem hamiltonianCore_symm (q : ℝ) (u v : fockCore) :
    ⟪hamiltonianCore q u, v⟫_ℂ = ⟪u, hamiltonianCore q v⟫_ℂ := by
  rw [hamiltonianCore_def]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right,
    annihilCore_isFormalAdjoint_createCore, createCore_isFormalAdjoint_annihilCore]

/-- Symmetry of `halfHamiltonianCore q` on `fockCore`. -/
theorem halfHamiltonianCore_symm (q : ℝ) (u v : fockCore) :
    ⟪halfHamiltonianCore q u, v⟫_ℂ = ⟪u, halfHamiltonianCore q v⟫_ℂ := by
  rw [halfHamiltonianCore_def]
  have hconj : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, hconj, hamiltonianCore_symm]

/-- `hamiltonianPMap q` is symmetric on `FockSpace`. -/
theorem hamiltonianPMap_isFormalAdjoint (q : ℝ) :
    (hamiltonianPMap q).IsFormalAdjoint (hamiltonianPMap q) := by
  rw [hamiltonianPMap_def]
  exact coreToPMap_isFormalAdjoint (hamiltonianCore_symm q)

/-- `halfHamiltonianPMap q` is symmetric on `FockSpace`. -/
theorem halfHamiltonianPMap_isFormalAdjoint (q : ℝ) :
    (halfHamiltonianPMap q).IsFormalAdjoint (halfHamiltonianPMap q) := by
  rw [halfHamiltonianPMap_def]
  exact coreToPMap_isFormalAdjoint (halfHamiltonianCore_symm q)

/-- `hamiltonianPMap q` is closable on `FockSpace`. -/
theorem hamiltonianPMap_isClosable (q : ℝ) : (hamiltonianPMap q).IsClosable := by
  rw [hamiltonianPMap_def]
  exact coreToPMap_isClosable (hamiltonianCore_symm q)

/-- `halfHamiltonianPMap q` is closable on `FockSpace`. -/
theorem halfHamiltonianPMap_isClosable (q : ℝ) : (halfHamiltonianPMap q).IsClosable := by
  rw [halfHamiltonianPMap_def]
  exact coreToPMap_isClosable (halfHamiltonianCore_symm q)

/-- Coordinatewise action $(\hat{H} u)_n = ([n]_q + [n+1]_q) u_n$ for $q \ge 0$. -/
theorem hamiltonianCore_apply_coord {q : ℝ} (hq : 0 ≤ q) (u : fockCore) (n : ℕ) :
    (hamiltonianCore q u : FockSpace) n =
      ((QAnalogue.qInt q n + QAnalogue.qInt q (n + 1) : ℝ) : ℂ) * (u : FockSpace) n := by
  rw [hamiltonianCore_def]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.coe_add, lp.coeFn_add,
    Pi.add_apply, annihilCore_createCore_apply_coord hq, createCore_annihilCore_apply_coord hq,
    Complex.ofReal_add]
  ring

/-- Eigenvalue equation $\hat{H} |n, q\rangle = ([n]_q + [n+1]_q) |n, q\rangle$ for $q \ge 0$. -/
theorem hamiltonianCore_fockBasis {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    hamiltonianCore q (fockBasisCore n) =
      ((QAnalogue.qInt q n + QAnalogue.qInt q (n + 1) : ℝ) : ℂ) • fockBasisCore n := by
  rw [hamiltonianCore_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    annihilCore_createCore_fockBasis hq, createCore_annihilCore_fockBasis hq, ← add_smul,
    Complex.ofReal_add, add_comm]

/-- Rewriting the `hamiltonianCore` eigenvalue as $2\mathcal{E}_n(q)$. -/
theorem hamiltonianCore_fockBasis_eq_two_mul_deformedEnergy {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    hamiltonianCore q (fockBasisCore n) =
      ((2 * deformedEnergy q n : ℝ) : ℂ) • fockBasisCore n := by
  rw [hamiltonianCore_fockBasis hq n, deformedEnergy_def]; congr 1; norm_cast; ring

/-- **Deformed harmonic oscillator spectrum**: $\frac{1}{2}(\hat{b}\hat{b}^\dagger +
\hat{b}^\dagger\hat{b}) |n, q\rangle = \mathcal{E}_n(q) |n, q\rangle$. -/
theorem halfHamiltonianCore_fockBasis {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    halfHamiltonianCore q (fockBasisCore n) = (deformedEnergy q n : ℂ) • fockBasisCore n := by
  rw [halfHamiltonianCore_def, LinearMap.smul_apply,
    hamiltonianCore_fockBasis_eq_two_mul_deformedEnergy hq n, smul_smul]
  congr 1; push_cast; ring

/-- **Disproof of the literal Hamiltonian eigenvalue claim**: for every $q \ge 0$ and
$n \in \mathbb{N}$, $\hat{H}|n, q\rangle \ne \mathcal{E}_n(q)|n, q\rangle$. -/
theorem hamiltonianCore_fockBasis_ne_deformedEnergy {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    hamiltonianCore q (fockBasisCore n) ≠ (deformedEnergy q n : ℂ) • fockBasisCore n := by
  rw [hamiltonianCore_fockBasis_eq_two_mul_deformedEnergy hq n]
  intro heq
  have hsub : (((2 * deformedEnergy q n : ℝ) : ℂ) - (deformedEnergy q n : ℂ)) •
      fockBasisCore n = 0 := by rw [sub_smul, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hcoeff | hvec
  · have hreal : 2 * deformedEnergy q n - deformedEnergy q n = 0 := by exact_mod_cast hcoeff
    linarith [deformedEnergy_pos hq n]
  · exact fockBasisCore_ne_zero n hvec

/-- Ground-state witness at $\alpha = \beta = \frac{1}{2}$ ($q = 3$, $n = 0$):
$\hat{H}|0, 3\rangle = |0, 3\rangle \ne \frac{1}{2}|0, 3\rangle = \mathcal{E}_0(3)|0, 3\rangle$. -/
theorem erratum2_witness_zero :
    hamiltonianCore (qParam (1 / 2) (1 / 2)) (fockBasisCore 0) = fockBasisCore 0 ∧
      (deformedEnergy (qParam (1 / 2) (1 / 2)) 0 : ℂ) • fockBasisCore 0 =
        (1 / 2 : ℂ) • fockBasisCore 0 ∧
      hamiltonianCore (qParam (1 / 2) (1 / 2)) (fockBasisCore 0) ≠
        (deformedEnergy (qParam (1 / 2) (1 / 2)) 0 : ℂ) • fockBasisCore 0 := by
  have hq : 0 ≤ qParam (1 / 2) (1 / 2) :=
    (qParam_pos (by norm_num) (by norm_num) (by norm_num)).le
  refine ⟨?_, ?_, hamiltonianCore_fockBasis_ne_deformedEnergy hq 0⟩
  · rw [hamiltonianCore_fockBasis hq 0]; simp
  · rw [deformedEnergy_zero]; push_cast; rfl

end Hamiltonian

/-! ### Intended-domain joint non-vacuity witness at $\alpha = \beta = 1/2$ -/

section Witness

private lemma sqrt_half_mul_half : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
  rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete evaluation $q(1/2, 1/2) = 3$. -/
theorem qParam_half_half : qParam (1 / 2) (1 / 2) = 3 := by
  rw [qParam_def, sqrt_half_mul_half]; norm_num

/-- Concrete evaluation $m_\alpha(1/2, 1/2) = 1$. -/
theorem mAlpha_half_half : mAlpha (1 / 2) (1 / 2) = 1 := by
  rw [mAlpha_def, sqrt_half_mul_half]; norm_num

/-- Concrete evaluation $m_\beta(1/2, 1/2) = 1$. -/
theorem mBeta_half_half : mBeta (1 / 2) (1 / 2) = 1 := by
  rw [mBeta_def, sqrt_half_mul_half]; norm_num

private lemma norm_sq_lincomb_basis (a b : ℂ) {j k : ℕ} (hjk : j ≠ k) :
    ‖a • fockBasisCore j + b • fockBasisCore k‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hinner :
      ⟪a • fockBasisCore j + b • fockBasisCore k,
        a • fockBasisCore j + b • fockBasisCore k⟫_ℂ =
      ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_fockBasisCore, ↓reduceIte, hjk, hjk.symm, mul_one, mul_zero, add_zero, zero_add,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_pow]
  rw [inner_self_eq_norm_sq_to_K] at hinner
  exact Complex.ofReal_injective (by simpa using hinner)

private lemma stdDev_eq_norm_of_inner_zero {T : fockCore →ₗ[ℂ] fockCore} {ψ : fockCore}
    (h : ⟪ψ, T ψ⟫_ℂ = 0) : QuantumInformation.stdDev T ψ = ‖T ψ‖ := by
  have hexp : QuantumInformation.expectationValue T ψ = 0 := by
    rw [QuantumInformation.expectationValue_apply, h]; simp
  rw [QuantumInformation.stdDev_apply, QuantumInformation.deviationOp_apply, hexp]; simp

private lemma stdDev_half_half_values :
    QuantumInformation.stdDev (posOpCore (1 / 2) (1 / 2)) (fockBasisCore 0) = 1 ∧
    QuantumInformation.stdDev (momOpCore (1 / 2) (1 / 2)) (fockBasisCore 0) = 1 ∧
    QuantumInformation.stdDev (posOpCore (1 / 2) (1 / 2)) (fockBasisCore 1) = Real.sqrt 5 ∧
    QuantumInformation.stdDev (momOpCore (1 / 2) (1 / 2)) (fockBasisCore 1) = Real.sqrt 5 := by
  have hq2 : QAnalogue.qInt (qParam (1 / 2) (1 / 2)) 2 = 4 := by
    rw [qParam_half_half, QAnalogue.qInt_succ, QAnalogue.qInt_one_right]; norm_num
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hx0 : posOpCore (1 / 2) (1 / 2) (fockBasisCore 0) = fockBasisCore 1 := by
    rw [posOpCore_fockBasis_zero, mAlpha_half_half]; simp
  have hp0 : momOpCore (1 / 2) (1 / 2) (fockBasisCore 0) = Complex.I • fockBasisCore 1 := by
    rw [momOpCore_fockBasis_zero, mBeta_half_half]; simp
  have hx1 : posOpCore (1 / 2) (1 / 2) (fockBasisCore 1) =
      (2 : ℂ) • fockBasisCore 2 + (1 : ℂ) • fockBasisCore 0 := by
    rw [posOpCore_fockBasis_succ, mAlpha_half_half, hq2, hs4]; simp
  have hp1 : momOpCore (1 / 2) (1 / 2) (fockBasisCore 1) =
      (2 * Complex.I) • fockBasisCore 2 + (-Complex.I) • fockBasisCore 0 := by
    rw [momOpCore_fockBasis_succ, mBeta_half_half, hq2, hs4]
    simp [sub_eq_add_neg, neg_smul, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stdDev_eq_norm_of_inner_zero (by rw [hx0, inner_fockBasisCore]; simp), hx0]; simp
  · rw [stdDev_eq_norm_of_inner_zero (by rw [hp0, inner_smul_right, inner_fockBasisCore]; simp),
      hp0, norm_smul, Complex.norm_I, norm_fockBasisCore, mul_one]
  · rw [stdDev_eq_norm_of_inner_zero (by
      rw [hx1, inner_add_right, inner_smul_right, inner_smul_right, inner_fockBasisCore,
        inner_fockBasisCore]; simp),
      hx1, ← Real.sqrt_sq (norm_nonneg _), norm_sq_lincomb_basis (2 : ℂ) (1 : ℂ) (by decide)]
    norm_num
  · rw [stdDev_eq_norm_of_inner_zero (by
      rw [hp1, inner_add_right, inner_smul_right, inner_smul_right, inner_fockBasisCore,
        inner_fockBasisCore]; simp),
      hp1, ← Real.sqrt_sq (norm_nonneg _),
      norm_sq_lincomb_basis (2 * Complex.I) (-Complex.I) (by decide)]
    simp; norm_num

/-- **Intended-domain joint non-vacuity witness** at $\alpha = \beta = \frac{1}{2}$ ($q = 3$,
$m_\alpha = m_\beta = 1$): verifies simultaneously the admissible domain, parameter values,
normalized basis states, $q$-Heisenberg and $\theta(\hat{x}, \hat{p})$ relations on
$|0, 3\rangle$ and $|1, 3\rangle$, half-Hamiltonian eigenvalues $\mathcal{E}_0(3) = 1/2$ and
$\mathcal{E}_1(3) = 5/2$, saturation of the uncertainty bound on $|0, 3\rangle$ with strict
minimal-uncertainty margin $\sqrt{2/3} < 1$, and strict uncertainty inequality $3 < 5$ on
$|1, 3\rangle$. -/
theorem intended_domain_witness_half_half :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let q : ℝ := qParam α β
    (0 < α ∧ 0 < β ∧ α * β < 1) ∧
    (q = 3 ∧ mAlpha α β = 1 ∧ mBeta α β = 1) ∧
    (QuantumInformation.IsNormalizedState (fockBasisCore 0) ∧
      QuantumInformation.IsNormalizedState (fockBasisCore 1)) ∧
    (annihilCore q (createCore q (fockBasisCore 0)) -
        (q : ℂ) • createCore q (annihilCore q (fockBasisCore 0)) = fockBasisCore 0) ∧
    (annihilCore q (createCore q (fockBasisCore 1)) -
        (q : ℂ) • createCore q (annihilCore q (fockBasisCore 1)) = fockBasisCore 1) ∧
    (posOpCore α β (momOpCore α β (fockBasisCore 0)) -
        momOpCore α β (posOpCore α β (fockBasisCore 0)) =
      Complex.I • (fockBasisCore 0 + (α : ℂ) • posOpCore α β (posOpCore α β (fockBasisCore 0)) +
        (β : ℂ) • momOpCore α β (momOpCore α β (fockBasisCore 0)))) ∧
    (posOpCore α β (momOpCore α β (fockBasisCore 1)) -
        momOpCore α β (posOpCore α β (fockBasisCore 1)) =
      Complex.I • (fockBasisCore 1 + (α : ℂ) • posOpCore α β (posOpCore α β (fockBasisCore 1)) +
        (β : ℂ) • momOpCore α β (momOpCore α β (fockBasisCore 1)))) ∧
    (halfHamiltonianCore q (fockBasisCore 0) = ((1 / 2 : ℝ) : ℂ) • fockBasisCore 0 ∧
      halfHamiltonianCore q (fockBasisCore 1) = ((5 / 2 : ℝ) : ℂ) • fockBasisCore 1) ∧
    (Real.sqrt (β / (1 - α * β)) <
        QuantumInformation.stdDev (posOpCore α β) (fockBasisCore 0) ∧
      (1 / 2 : ℝ) * (1 + α * QuantumInformation.stdDev (posOpCore α β) (fockBasisCore 0) ^ 2 +
          β * QuantumInformation.stdDev (momOpCore α β) (fockBasisCore 0) ^ 2) =
        QuantumInformation.stdDev (posOpCore α β) (fockBasisCore 0) *
          QuantumInformation.stdDev (momOpCore α β) (fockBasisCore 0)) ∧
    ((1 / 2 : ℝ) * (1 + α * QuantumInformation.stdDev (posOpCore α β) (fockBasisCore 1) ^ 2 +
          β * QuantumInformation.stdDev (momOpCore α β) (fockBasisCore 1) ^ 2) <
        QuantumInformation.stdDev (posOpCore α β) (fockBasisCore 1) *
          QuantumInformation.stdDev (momOpCore α β) (fockBasisCore 1)) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (1 / 2 : ℝ) * (1 / 2) < 1 := by norm_num
  have hq : 0 ≤ qParam (1 / 2) (1 / 2) := (qParam_pos hα hβ hαβ).le
  have hE1 : deformedEnergy (qParam (1 / 2) (1 / 2)) 1 = 5 / 2 := by
    rw [deformedEnergy_def, qParam_half_half, QAnalogue.qInt_one_right, QAnalogue.qInt_succ,
      QAnalogue.qInt_one_right]
    norm_num
  obtain ⟨hx0, hp0, hx1, hp1⟩ := stdDev_half_half_values
  refine ⟨⟨hα, hβ, hαβ⟩, ⟨qParam_half_half, mAlpha_half_half, mBeta_half_half⟩,
    ⟨isNormalizedState_fockBasisCore 0, isNormalizedState_fockBasisCore 1⟩,
    qHeisenberg_fockCore hq (fockBasisCore 0), qHeisenberg_fockCore hq (fockBasisCore 1),
    thetaComm_fockCore hα hβ hαβ (fockBasisCore 0),
    thetaComm_fockCore hα hβ hαβ (fockBasisCore 1),
    ⟨by rw [halfHamiltonianCore_fockBasis hq 0, deformedEnergy_zero],
      by rw [halfHamiltonianCore_fockBasis hq 1, hE1]⟩,
    ⟨by rw [hx0, Real.sqrt_lt' zero_lt_one]; norm_num, by rw [hx0, hp0]; norm_num⟩,
    by rw [hx1, hp1, Real.sq_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]; norm_num⟩

end Witness

end Papers.arxiv_1211_0308

end

end
