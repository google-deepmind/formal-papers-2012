/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1211_0308.LinearizedSu2

/-!
# Spin-$S/2$ Hilbert Representation, Eigenvalues, and Fock Embedding

Formalization of the spin-$S/2$ unitary Hilbert-space representation and matrix-element
eigenvalue formulas of Section 4 of M. N. Hounkonnou, D. Ousmane Samary, E. Baloïtcha, and
S. Arjika, *$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in a $2D$-phase
space* (`arXiv:1211.0308v1`, `main.tex`, lines 622–680), proved in
Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_1211_0308.SpinCarrier`, `Papers.arxiv_1211_0308.spinKet`,
  `Papers.arxiv_1211_0308.orthonormal_spinKet`, `Papers.arxiv_1211_0308.stdZ`,
  `Papers.arxiv_1211_0308.stdRaise`, `Papers.arxiv_1211_0308.stdLower`,
  `Papers.arxiv_1211_0308.comm_stdZ_stdRaise`, `Papers.arxiv_1211_0308.comm_stdZ_stdLower`,
  `Papers.arxiv_1211_0308.comm_stdRaise_stdLower`,
  `Papers.arxiv_1211_0308.stdRaise_isFormalAdjoint_stdLower`,
  `Papers.arxiv_1211_0308.stdZ_symm`: finite-dimensional complex Hilbert space
  $\mathbb{C}^{S+1}$ with orthonormal weight basis and standard $\mathfrak{su}(2)$ spin-$S/2$
  operators.
* `Papers.arxiv_1211_0308.spinX`, `Papers.arxiv_1211_0308.spinP`,
  `Papers.arxiv_1211_0308.spinTheta`, `Papers.arxiv_1211_0308.spinX_symm`,
  `Papers.arxiv_1211_0308.spinP_symm`, `Papers.arxiv_1211_0308.spinTheta_symm`,
  `Papers.arxiv_1211_0308.isDeformedSu2Triple_spin`: Hermitian realization of
  `IsDeformedSu2Triple` on `SpinCarrier S` for all $\alpha, \beta > 0$ and $S \in \mathbb{N}$.
* `Papers.arxiv_1211_0308.spinJ`, `Papers.arxiv_1211_0308.spinM`,
  `Papers.arxiv_1211_0308.repairedCPlus`, `Papers.arxiv_1211_0308.repairedCMinus`,
  `Papers.arxiv_1211_0308.repairedCMinus_sq_sub_repairedCPlus_sq`,
  `Papers.arxiv_1211_0308.genJPlus_spinKet`, `Papers.arxiv_1211_0308.genJMinus_spinKet`,
  `Papers.arxiv_1211_0308.prop_ddd_genJ`, `Papers.arxiv_1211_0308.jPlus_spinKet_of_eq`,
  `Papers.arxiv_1211_0308.jMinus_spinKet_of_eq`,
  `jPlus_not_eigenstate_quarter_half`: Proposition 4.1 for `genJPlus`/`genJMinus` with step $\nu
  = \sqrt{\alpha\beta}$,
  equal-parameter ladder actions with $\alpha^{-3/2}$ normalization, and non-eigenvector
  disproof when $\alpha \ne \beta$.
* `Papers.arxiv_1211_0308.half_alpha_sq_jPlus_mul_jMinus_spinKet`,
  `Papers.arxiv_1211_0308.sec4Hamiltonian_spinKet_of_eq`,
  `Papers.arxiv_1211_0308.jSq_spinKet_of_eq`,
  `Papers.arxiv_1211_0308.erratum6c_ladder_coeff_witness`,
  `Papers.arxiv_1211_0308.erratum6d_hamiltonian_eigenvalue_witness`,
  `Papers.arxiv_1211_0308.erratum6e_jSq_eigenvalue_witness`,
  `Papers.arxiv_1211_0308.erratum6f_theta_jMinus_rhs_witness`: Casimir/Hamiltonian/$\hat{J}^2$
  eigenvalue formulas and disproof witnesses.
* `Papers.arxiv_1211_0308.spinToFockIsometry`,
  `Papers.arxiv_1211_0308.spinToFockIsometry_mem_fockCore`,
  `Papers.arxiv_1211_0308.spinWavefunction_sec4Hamiltonian_of_eq`,
  `Papers.arxiv_1211_0308.spinWavefunction_jSq_of_eq`,
  `Papers.arxiv_1211_0308.section4_intended_domain_witness`: isometric Fock embedding,
  matrix-element wavefunctions, and joint intended-domain witness.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 622–680):
* Lines 622–641: `SpinCarrier`, `spinKet`, `orthonormal_spinKet`,
  `isDeformedSu2Triple_spin`, `genJPlus_spinKet`, `genJMinus_spinKet`, `prop_ddd_genJ`,
  `jPlus_not_eigenstate_quarter_half`.
* Lines 656–666: `jPlus_spinKet_of_eq`, `jMinus_spinKet_of_eq`, `repairedCPlus`,
  `repairedCMinus`, `repairedCMinus_sq_sub_repairedCPlus_sq`,
  `erratum6c_ladder_coeff_witness`, `erratum6f_theta_jMinus_rhs_witness`.
* Lines 667–680: `half_alpha_sq_jPlus_mul_jMinus_spinKet`, `sec4Hamiltonian_spinKet_of_eq`,
  `jSq_spinKet_of_eq`, `erratum6d_hamiltonian_eigenvalue_witness`,
  `erratum6e_jSq_eigenvalue_witness`, `spinToFockIsometry`,
  `spinWavefunction_sec4Hamiltonian_of_eq`, `spinWavefunction_jSq_of_eq`,
  `section4_intended_domain_witness`.

## Formalization Notes

1. **Ladder scaling and `\label{ddd}` (`arXiv:1211.0308v1`, lines 629–637, 656–665)**:
   `jPlus` mixes $\theta$-eigenspaces when $\alpha \ne \beta$
   (`jPlus_not_eigenstate_quarter_half`), whereas `genJPlus`/`genJMinus` satisfy `\label{ddd}`
   for all $\alpha, \beta > 0$ (`prop_ddd_genJ`); line 656 writes $\hat{J}_+|j, m\rangle$ on the
   RHS of $\theta\hat{J}_-|j, m\rangle$ (`erratum6f_theta_jMinus_rhs_witness`); and $C_\pm$ in
   line 664 require $\alpha^{-3/2}$ (`erratum6c_ladder_coeff_witness`).
2. **Casimir, $\hat{H}$, and $\hat{J}^2$ eigenvalues (`arXiv:1211.0308v1`, lines 673, 679)**:
   lines 673 and 679 differ from the true eigenvalues of $\hat{H}$ and $\hat{J}^2$
   (`erratum6d_hamiltonian_eigenvalue_witness`, `erratum6e_jSq_eigenvalue_witness`), repaired in
   `sec4Hamiltonian_spinKet_of_eq` and `jSq_spinKet_of_eq`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_1211_0308

/-! ### Unitary spin-$S/2$ Hilbert representation, and eigenvalues -/

section SpinRepresentation

/-- Finite-dimensional complex Hilbert carrier $\mathbb{C}^{S+1}$ for spin $s = S / 2$. -/
abbrev SpinCarrier (S : ℕ) := EuclideanSpace ℂ (Fin (S + 1))

/-- Orthonormal weight basis ket $|j, m_k\rangle \in \mathrm{SpinCarrier}(S)$. -/
def spinKet (S : ℕ) (k : Fin (S + 1)) : SpinCarrier S := EuclideanSpace.single k 1
lemma spinKet_def (S : ℕ) (k : Fin (S + 1)) :
    spinKet S k = EuclideanSpace.single k 1 := by rfl

@[simp, grind =] lemma spinKet_apply (S : ℕ) (k j : Fin (S + 1)) :
    spinKet S k j = if j = k then (1 : ℂ) else 0 := by
  simp [spinKet_def, PiLp.single_apply]

@[simp] lemma norm_spinKet (S : ℕ) (k : Fin (S + 1)) : ‖spinKet S k‖ = 1 :=
  EuclideanSpace.orthonormal_single.norm_eq_one k

lemma spinKet_ne_zero (S : ℕ) (k : Fin (S + 1)) : spinKet S k ≠ 0 := fun h ↦
  zero_ne_one ((norm_zero (E := SpinCarrier S)).symm.trans (h ▸ norm_spinKet S k))

/-- Orthonormality $\langle j, m_k | j, m_{k'} \rangle = \delta_{k, k'}$ on `SpinCarrier S`. -/
theorem orthonormal_spinKet (S : ℕ) : Orthonormal ℂ (spinKet S) :=
  EuclideanSpace.orthonormal_single

@[grind =] lemma inner_spinKet (S : ℕ) (j k : Fin (S + 1)) :
    ⟪spinKet S j, spinKet S k⟫_ℂ = if j = k then (1 : ℂ) else 0 :=
  orthonormal_iff_ite.mp (orthonormal_spinKet S) j k

private lemma eq_sum_spinKet {S : ℕ} (u : SpinCarrier S) :
    u = ∑ k : Fin (S + 1), u k • spinKet S k := by
  have hrepr := (EuclideanSpace.basisFun (Fin (S + 1)) ℂ).sum_repr u
  simpa [spinKet_def] using hrepr.symm

private def linMapOfSpinKet (S : ℕ) (f : Fin (S + 1) → SpinCarrier S) :
    SpinCarrier S →ₗ[ℂ] SpinCarrier S :=
  ∑ k : Fin (S + 1), LinearMap.smulRight (EuclideanSpace.projₗ k) (f k)

private lemma linMapOfSpinKet_spinKet (S : ℕ) (f : Fin (S + 1) → SpinCarrier S)
    (k : Fin (S + 1)) : linMapOfSpinKet S f (spinKet S k) = f k := by
  simp [linMapOfSpinKet, spinKet_apply]

private lemma spinCarrier_linearMap_ext {S : ℕ} {T₁ T₂ : SpinCarrier S →ₗ[ℂ] SpinCarrier S}
    (h : ∀ k : Fin (S + 1), T₁ (spinKet S k) = T₂ (spinKet S k)) : T₁ = T₂ := by
  apply LinearMap.ext; intro u
  rw [eq_sum_spinKet u, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, h k]

private lemma inner_eq_of_spinKet {S : ℕ} {T₁ T₂ : SpinCarrier S →ₗ[ℂ] SpinCarrier S}
    (h : ∀ j k : Fin (S + 1),
      ⟪T₁ (spinKet S j), spinKet S k⟫_ℂ = ⟪spinKet S j, T₂ (spinKet S k)⟫_ℂ)
    (u v : SpinCarrier S) : ⟪T₁ u, v⟫_ℂ = ⟪u, T₂ v⟫_ℂ := by
  have expand1 (T : SpinCarrier S →ₗ[ℂ] SpinCarrier S) :
      ⟪T u, v⟫_ℂ = ∑ j : Fin (S + 1), ∑ k : Fin (S + 1),
        starRingEnd ℂ (u j) * (v k * ⟪T (spinKet S j), spinKet S k⟫_ℂ) := by
    conv_lhs => rw [eq_sum_spinKet u, eq_sum_spinKet v]
    rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]
  have expand2 (T : SpinCarrier S →ₗ[ℂ] SpinCarrier S) :
      ⟪u, T v⟫_ℂ = ∑ j : Fin (S + 1), ∑ k : Fin (S + 1),
        starRingEnd ℂ (u j) * (v k * ⟪spinKet S j, T (spinKet S k)⟫_ℂ) := by
    conv_lhs => rw [eq_sum_spinKet u, eq_sum_spinKet v]
    rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, inner_smul_right]
  rw [expand1, expand2]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [h j k]

/-- Standard spin-$S/2$ diagonal weight operator $J_z$ on `SpinCarrier S`. -/
def stdZ (S : ℕ) : SpinCarrier S →ₗ[ℂ] SpinCarrier S :=
  linMapOfSpinKet S fun k ↦ ((-(S : ℝ) / 2 + (k.1 : ℝ) : ℝ) : ℂ) • spinKet S k

/-- Standard spin-$S/2$ raising operator $J_+$ on `SpinCarrier S`. -/
def stdRaise (S : ℕ) : SpinCarrier S →ₗ[ℂ] SpinCarrier S :=
  linMapOfSpinKet S fun k ↦ if h : k.1 + 1 < S + 1 then
    (Real.sqrt (((S - k.1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ)) : ℂ) •
      spinKet S ⟨k.1 + 1, h⟩ else 0

/-- Standard spin-$S/2$ lowering operator $J_-$ on `SpinCarrier S`. -/
def stdLower (S : ℕ) : SpinCarrier S →ₗ[ℂ] SpinCarrier S :=
  linMapOfSpinKet S fun k ↦ if h : 0 < k.1 then
    (Real.sqrt (((k.1 : ℕ) : ℝ) * ((S - k.1 + 1 : ℕ) : ℝ)) : ℂ) •
      spinKet S ⟨k.1 - 1, by omega⟩ else 0

/-- Action of `stdZ S` on `spinKet S k`. -/
@[simp, grind =]
theorem stdZ_spinKet (S : ℕ) (k : Fin (S + 1)) :
    stdZ S (spinKet S k) = ((-(S : ℝ) / 2 + (k.1 : ℝ) : ℝ) : ℂ) • spinKet S k :=
  linMapOfSpinKet_spinKet S _ k

/-- Action of `stdRaise S` on `spinKet S k`. -/
theorem stdRaise_spinKet (S : ℕ) (k : Fin (S + 1)) :
    stdRaise S (spinKet S k) = if h : k.1 + 1 < S + 1 then
      (Real.sqrt (((S - k.1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ)) : ℂ) •
        spinKet S ⟨k.1 + 1, h⟩
    else 0 := linMapOfSpinKet_spinKet S _ k

/-- Action of `stdLower S` on `spinKet S k`. -/
theorem stdLower_spinKet (S : ℕ) (k : Fin (S + 1)) :
    stdLower S (spinKet S k) = if h : 0 < k.1 then
      (Real.sqrt (((k.1 : ℕ) : ℝ) * ((S - k.1 + 1 : ℕ) : ℝ)) : ℂ) •
        spinKet S ⟨k.1 - 1, by omega⟩ else 0 := linMapOfSpinKet_spinKet S _ k

/-- Standard bracket `[stdZ S, stdRaise S] = stdRaise S`. -/
theorem comm_stdZ_stdRaise (S : ℕ) : stdZ S * stdRaise S - stdRaise S * stdZ S = stdRaise S := by
  apply spinCarrier_linearMap_ext; intro k
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, stdZ_spinKet, stdRaise_spinKet]
  split_ifs with h
  · simp only [map_smul, stdZ_spinKet, stdRaise_spinKet, h, ↓reduceDIte, smul_smul, Nat.cast_add,
      Nat.cast_one]; push_cast; module
  · simp [map_smul, stdRaise_spinKet, h]

/-- Standard bracket `[stdZ S, stdLower S] = -stdLower S`. -/
theorem comm_stdZ_stdLower (S : ℕ) : stdZ S * stdLower S - stdLower S * stdZ S = -stdLower S := by
  apply spinCarrier_linearMap_ext; intro k
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, stdZ_spinKet,
    stdLower_spinKet]
  split_ifs with h
  · simp only [map_smul, stdZ_spinKet, stdLower_spinKet, h, ↓reduceDIte, smul_smul,
      Nat.cast_sub h]
    push_cast; module
  · simp [map_smul, stdLower_spinKet, h]

/-- Exact action `stdRaise S (stdLower S (spinKet S k)) = k(S - k + 1) spinKet S k`. -/
theorem stdRaise_stdLower_spinKet (S : ℕ) (k : Fin (S + 1)) :
    stdRaise S (stdLower S (spinKet S k)) =
      (((k.1 : ℝ) * ((S : ℝ) - (k.1 : ℝ) + 1) : ℝ) : ℂ) • spinKet S k := by
  rw [stdLower_spinKet]; split_ifs with h
  · rw [map_smul, stdRaise_spinKet]; split_ifs with h1
    · have hfin : (⟨k.1 - 1 + 1, h1⟩ : Fin (S + 1)) = k :=
        Fin.ext (show k.1 - 1 + 1 = k.1 by omega)
      rw [hfin, show S - (k.1 - 1) = S - k.1 + 1 by omega, show k.1 - 1 + 1 = k.1 by omega,
        smul_smul, mul_comm ((S - k.1 + 1 : ℕ) : ℝ), ← Complex.ofReal_mul,
        Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Nat.cast_add, Nat.cast_sub (by omega : k.1 ≤ S), Nat.cast_one]
    · dsimp only at h1; omega
  · simp [show k.1 = 0 by omega]

/-- Exact action `stdLower S (stdRaise S (spinKet S k)) = (S - k)(k + 1) spinKet S k`. -/
theorem stdLower_stdRaise_spinKet (S : ℕ) (k : Fin (S + 1)) :
    stdLower S (stdRaise S (spinKet S k)) =
      ((((S : ℝ) - (k.1 : ℝ)) * ((k.1 : ℝ) + 1) : ℝ) : ℂ) • spinKet S k := by
  rw [stdRaise_spinKet]; split_ifs with h
  · rw [map_smul, stdLower_spinKet]; split_ifs with h1
    · have hfin : (⟨k.1 + 1 - 1, by omega⟩ : Fin (S + 1)) = k :=
        Fin.ext (show k.1 + 1 - 1 = k.1 by omega)
      rw [hfin, show S - (k.1 + 1) + 1 = S - k.1 by omega, smul_smul,
        mul_comm ((k.1 + 1 : ℕ) : ℝ), ← Complex.ofReal_mul,
        Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        Nat.cast_sub (by omega : k.1 ≤ S), Nat.cast_add, Nat.cast_one]
    · dsimp only at h1; omega
  · simp [show k.1 = S by omega]

/-- Standard bracket `[stdRaise S, stdLower S] = 2 • stdZ S`. -/
theorem comm_stdRaise_stdLower (S : ℕ) :
    stdRaise S * stdLower S - stdLower S * stdRaise S = (2 : ℂ) • stdZ S := by
  apply spinCarrier_linearMap_ext; intro k
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    stdRaise_stdLower_spinKet, stdLower_stdRaise_spinKet, stdZ_spinKet]
  push_cast; module

/-- Formal adjointness $\langle J_+ u, v \rangle = \langle u, J_- v \rangle$ on
`SpinCarrier S`. -/
theorem stdRaise_isFormalAdjoint_stdLower (S : ℕ) (u v : SpinCarrier S) :
    ⟪stdRaise S u, v⟫_ℂ = ⟪u, stdLower S v⟫_ℂ := by
  apply inner_eq_of_spinKet; intro j k
  rw [stdRaise_spinKet, stdLower_spinKet]; split_ifs with hj hk
  · rw [inner_smul_left, inner_smul_right, inner_spinKet, inner_spinKet, Complex.conj_ofReal]
    by_cases hjk : j.1 + 1 = k.1
    · rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (Fin.ext hjk) hne),
        ite_eq_left_iff.mpr (fun hne ↦ absurd (Fin.ext (show j.1 = k.1 - 1 by omega)) hne),
        ← hjk, show S - (j.1 + 1) + 1 = S - j.1 by omega]
      simp [mul_comm]
    · rw [ite_eq_right_iff.mpr (fun he ↦ absurd (congrArg Fin.val he) hjk),
        ite_eq_right_iff.mpr (fun he ↦ by
          have hv : j.1 = k.1 - 1 := congrArg Fin.val he; omega),
        mul_zero, mul_zero]
  · rw [inner_smul_left, inner_spinKet, inner_zero_right,
      ite_eq_right_iff.mpr (fun he ↦ by
        have hv : j.1 + 1 = k.1 := congrArg Fin.val he; omega),
      mul_zero]
  · rw [inner_zero_left, inner_smul_right, inner_spinKet,
      ite_eq_right_iff.mpr (fun he ↦ by
        have hv : j.1 = k.1 - 1 := congrArg Fin.val he; omega),
      mul_zero]
  · simp

/-- Symmetry $\langle J_z u, v \rangle = \langle u, J_z v \rangle$ on `SpinCarrier S`. -/
theorem stdZ_symm (S : ℕ) (u v : SpinCarrier S) : ⟪stdZ S u, v⟫_ℂ = ⟪u, stdZ S v⟫_ℂ := by
  apply inner_eq_of_spinKet; intro j k
  rw [stdZ_spinKet, stdZ_spinKet, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_spinKet]
  split_ifs with hjk <;> simp [hjk]

/-- Deformed spin-$S/2$ position generator $\hat{x}_S = \frac{\sqrt{\beta}}{2}(J_+ + J_-)$. -/
def spinX (_α β : ℝ) (S : ℕ) : SpinCarrier S →ₗ[ℂ] SpinCarrier S :=
  (Real.sqrt β / 2 : ℂ) • (stdRaise S + stdLower S)
lemma spinX_def (α β : ℝ) (S : ℕ) :
    spinX α β S = (Real.sqrt β / 2 : ℂ) • (stdRaise S + stdLower S) := by rfl

/-- Deformed spin-$S/2$ momentum generator $\hat{p}_S = -i\frac{\sqrt{\alpha}}{2}(J_+ - J_-)$. -/
def spinP (α _β : ℝ) (S : ℕ) : SpinCarrier S →ₗ[ℂ] SpinCarrier S :=
  (-Complex.I * (Real.sqrt α / 2 : ℂ)) • (stdRaise S - stdLower S)
lemma spinP_def (α β : ℝ) (S : ℕ) :
    spinP α β S = (-Complex.I * (Real.sqrt α / 2 : ℂ)) • (stdRaise S - stdLower S) := by rfl

/-- Deformed spin-$S/2$ third generator $\theta_S = \sqrt{\alpha\beta}\, J_z$. -/
def spinTheta (α β : ℝ) (S : ℕ) : SpinCarrier S →ₗ[ℂ] SpinCarrier S :=
  (Real.sqrt (α * β) : ℂ) • stdZ S
lemma spinTheta_def (α β : ℝ) (S : ℕ) :
    spinTheta α β S = (Real.sqrt (α * β) : ℂ) • stdZ S := by rfl

private lemma stdLower_isFormalAdjoint_stdRaise (S : ℕ) (x y : SpinCarrier S) :
    ⟪stdLower S x, y⟫_ℂ = ⟪x, stdRaise S y⟫_ℂ := by
  rw [← inner_conj_symm (stdLower S x) y, ← stdRaise_isFormalAdjoint_stdLower S y x,
    inner_conj_symm]

/-- Hermiticity of `spinX α β S` on `SpinCarrier S`. -/
theorem spinX_symm (α β : ℝ) (S : ℕ) (u v : SpinCarrier S) :
    ⟪spinX α β S u, v⟫_ℂ = ⟪u, spinX α β S v⟫_ℂ := by
  have hc : starRingEnd ℂ (Real.sqrt β / 2 : ℂ) = (Real.sqrt β / 2 : ℂ) := by
    rw [show (Real.sqrt β / 2 : ℂ) = ((Real.sqrt β / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]
  rw [spinX_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, hc, stdRaise_isFormalAdjoint_stdLower,
    stdLower_isFormalAdjoint_stdRaise, add_comm]

/-- Hermiticity of `spinP α β S` on `SpinCarrier S`. -/
theorem spinP_symm (α β : ℝ) (S : ℕ) (u v : SpinCarrier S) :
    ⟪spinP α β S u, v⟫_ℂ = ⟪u, spinP α β S v⟫_ℂ := by
  have hc : starRingEnd ℂ (Real.sqrt α / 2 : ℂ) = (Real.sqrt α / 2 : ℂ) := by
    rw [show (Real.sqrt α / 2 : ℂ) = ((Real.sqrt α / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]
  rw [spinP_def]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, map_mul, map_neg, Complex.conj_I, hc,
    stdRaise_isFormalAdjoint_stdLower, stdLower_isFormalAdjoint_stdRaise]; ring

/-- Hermiticity of `spinTheta α β S` on `SpinCarrier S`. -/
theorem spinTheta_symm (α β : ℝ) (S : ℕ) (u v : SpinCarrier S) :
    ⟪spinTheta α β S u, v⟫_ℂ = ⟪u, spinTheta α β S v⟫_ℂ := by
  rw [spinTheta_def]
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    stdZ_symm]

/-- Concrete instantiation of `IsDeformedSu2Triple` on `SpinCarrier S` for all $\alpha, \beta > 0$
and $S \in \mathbb{N}$. -/
theorem isDeformedSu2Triple_spin {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (S : ℕ) :
    IsDeformedSu2Triple α β (spinX α β S) (spinP α β S) (spinTheta α β S) := by
  rw [isDeformedSu2Triple_iff]
  let r := stdRaise S; let l := stdLower S; let z := stdZ S
  have hmul : (Real.sqrt (α * β) : ℂ) = (Real.sqrt α : ℂ) * (Real.sqrt β : ℂ) := by
    simpa using congrArg (fun t : ℝ ↦ (t : ℂ)) (Real.sqrt_mul hα.le β)
  have hsqα : (Real.sqrt α : ℂ) * (Real.sqrt α : ℂ) = (α : ℂ) := by
    simpa using congrArg (fun t : ℝ ↦ (t : ℂ)) (Real.mul_self_sqrt hα.le)
  have hsqβ : (Real.sqrt β : ℂ) * (Real.sqrt β : ℂ) = (β : ℂ) := by
    simpa using congrArg (fun t : ℝ ↦ (t : ℂ)) (Real.mul_self_sqrt hβ.le)
  refine ⟨?_, ?_, ?_⟩
  · rw [spinX_def, spinP_def, spinTheta_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (-Complex.I * (Real.sqrt α / 2 : ℂ)), ← smul_sub,
      show (r + l) * (r - l) - (r - l) * (r + l) = (-2 : ℂ) • (r * l - l * r) by
        simp only [add_mul, mul_sub, sub_mul, mul_add]; module,
      comm_stdRaise_stdLower S, smul_smul, smul_smul, smul_smul, hmul]
    congr 1; ring
  · rw [spinP_def, spinTheta_def, spinX_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (Real.sqrt (α * β) : ℂ), ← smul_sub,
      show (r - l) * z - z * (r - l) = -(z * r - r * z) + (z * l - l * z) by
        simp only [sub_mul, mul_sub]; abel,
      comm_stdZ_stdRaise S, comm_stdZ_stdLower S, smul_smul, hmul,
      show -r + -l = (-1 : ℂ) • (r + l) by module, smul_smul]
    congr 1; linear_combination (Complex.I * (Real.sqrt β : ℂ) / 2) * hsqα
  · rw [spinTheta_def, spinX_def, spinP_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm (Real.sqrt β / 2 : ℂ), ← smul_sub,
      show z * (r + l) - (r + l) * z = (z * r - r * z) + (z * l - l * z) by
        simp only [mul_add, add_mul]; abel,
      comm_stdZ_stdRaise S, comm_stdZ_stdLower S, ← sub_eq_add_neg, smul_smul, hmul]; congr 1
    have hI : (1 : ℂ) = Complex.I * (-Complex.I) := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc (Real.sqrt α : ℂ) * (Real.sqrt β : ℂ) * (Real.sqrt β / 2 : ℂ)
        = (1 : ℂ) * ((Real.sqrt α : ℂ) / 2) * ((Real.sqrt β : ℂ) * (Real.sqrt β : ℂ)) := by
          ring
      _ = (Complex.I * (β : ℂ)) * (-Complex.I * (Real.sqrt α / 2 : ℂ)) := by
          rw [hI, hsqβ]; ring

/-- Scaled highest-weight parameter $j(\alpha, \beta, S) = \frac{\sqrt{\alpha\beta}\, S}{2}$. -/
def spinJ (α β : ℝ) (S : ℕ) : ℝ := Real.sqrt (α * β) * (S : ℝ) / 2
lemma spinJ_def (α β : ℝ) (S : ℕ) : spinJ α β S = Real.sqrt (α * β) * (S : ℝ) / 2 := by rfl

/-- Scaled magnetic weight $m(\alpha, \beta, S, k) = \sqrt{\alpha\beta}(-S / 2 + k)$. -/
def spinM (α β : ℝ) (S : ℕ) (k : Fin (S + 1)) : ℝ :=
  Real.sqrt (α * β) * (-(S : ℝ) / 2 + (k.1 : ℝ))
lemma spinM_def (α β : ℝ) (S : ℕ) (k : Fin (S + 1)) :
    spinM α β S k = Real.sqrt (α * β) * (-(S : ℝ) / 2 + (k.1 : ℝ)) := by rfl

/-- Equal-parameter highest weight $j(\alpha, \alpha, S) = \alpha S / 2$ for $\alpha > 0$. -/
theorem spinJ_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ) : spinJ α α S = α * (S : ℝ) / 2 := by
  rw [spinJ_def, ← sq, Real.sqrt_sq hα.le]

/-- Equal-parameter magnetic weight $m(\alpha, \alpha, S, k) = \alpha(-S / 2 + k)$. -/
theorem spinM_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ) (k : Fin (S + 1)) :
    spinM α α S k = α * (-(S : ℝ) / 2 + (k.1 : ℝ)) := by
  rw [spinM_def, ← sq, Real.sqrt_sq hα.le]

/-- Diagonal weight action $\theta_S |j, m_k\rangle = m(\alpha, \beta, S, k)|j, m_k\rangle$. -/
@[simp, grind =] theorem spinTheta_spinKet (α β : ℝ) (S : ℕ) (k : Fin (S + 1)) :
    spinTheta α β S (spinKet S k) = (spinM α β S k : ℂ) • spinKet S k := by
  rw [spinTheta_def, LinearMap.smul_apply, stdZ_spinKet, smul_smul, spinM_def, Complex.ofReal_mul]

/-- Repaired raising coefficient $(\alpha\sqrt{\alpha})^{-1}\sqrt{(j - m)(j + m + \alpha)}$. -/
def repairedCPlus (α j m : ℝ) : ℝ :=
  (α * Real.sqrt α)⁻¹ * Real.sqrt ((j - m) * (j + m + α))
lemma repairedCPlus_def (α j m : ℝ) :
    repairedCPlus α j m = (α * Real.sqrt α)⁻¹ * Real.sqrt ((j - m) * (j + m + α)) := by rfl

/-- Repaired lowering coefficient $(\alpha\sqrt{\alpha})^{-1}\sqrt{(j + m)(j - m + \alpha)}$. -/
def repairedCMinus (α j m : ℝ) : ℝ :=
  (α * Real.sqrt α)⁻¹ * Real.sqrt ((j + m) * (j - m + α))
lemma repairedCMinus_def (α j m : ℝ) :
    repairedCMinus α j m = (α * Real.sqrt α)⁻¹ * Real.sqrt ((j + m) * (j - m + α)) := by rfl

/-- Commutator consistency $(C_-^{\mathrm{rep}})^2 - (C_+^{\mathrm{rep}})^2 = 2\alpha^{-2} m$. -/
theorem repairedCMinus_sq_sub_repairedCPlus_sq {α j m : ℝ} (hα : 0 < α) (hjm1 : 0 ≤ j + m)
    (hjm2 : 0 ≤ j - m) :
    repairedCMinus α j m ^ 2 - repairedCPlus α j m ^ 2 = 2 * α⁻¹ ^ 2 * m := by
  rw [repairedCMinus_def, repairedCPlus_def, mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg hjm1 (by linarith)), Real.sq_sqrt (mul_nonneg hjm2 (by linarith)),
    show (α * Real.sqrt α)⁻¹ ^ 2 = (α ^ 3)⁻¹ by rw [inv_pow, mul_pow, Real.sq_sqrt hα.le]; ring]
  field_simp [hα.ne']; ring

private lemma spin_rescaled_half_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (S : ℕ) :
    ((Real.sqrt β)⁻¹ : ℂ) • spinX α β S = (1 / 2 : ℂ) • (stdRaise S + stdLower S) ∧
      (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) • spinP α β S =
        (1 / 2 : ℂ) • (stdRaise S - stdLower S) := by
  have hsα : (Real.sqrt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'
  have hsβ : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  refine ⟨by rw [spinX_def, smul_smul]; congr 1; field_simp [hsβ], ?_⟩
  rw [spinP_def, smul_smul]; congr 1
  calc (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) * (-Complex.I * (Real.sqrt α / 2 : ℂ))
      = -(Complex.I * Complex.I) * ((Real.sqrt α : ℂ)⁻¹ * (Real.sqrt α : ℂ)) / 2 := by ring
    _ = (1 / 2 : ℂ) := by rw [Complex.I_mul_I, inv_mul_cancel₀ hsα]; ring

private lemma genJPlus_spin_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (S : ℕ) :
    genJPlus α β (spinX α β S) (spinP α β S) =
      ((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ) • stdRaise S := by
  obtain ⟨h1, h2⟩ := spin_rescaled_half_eq hα hβ S; rw [genJPlus_def, h1, h2]; congr 1; module

private lemma genJMinus_spin_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (S : ℕ) :
    genJMinus α β (spinX α β S) (spinP α β S) =
      ((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ) • stdLower S := by
  obtain ⟨h1, h2⟩ := spin_rescaled_half_eq hα hβ S; rw [genJMinus_def, h1, h2]; congr 1; module

private lemma sqrt_inv_mul_sqrt_nat {ν : ℝ} (hν : 0 < ν) (A B N : ℝ) (h : A * B = ν ^ 2 * N) :
    (Real.sqrt ν)⁻¹ * Real.sqrt N = (ν * Real.sqrt ν)⁻¹ * Real.sqrt (A * B) := by
  rw [h, Real.sqrt_mul (sq_nonneg ν), Real.sqrt_sq hν.le, mul_inv]; field_simp [hν.ne']

/-- Action of `genJPlus` on `spinKet S k` (`\label{ddd}` with step $\nu = \sqrt{\alpha\beta}$). -/
theorem genJPlus_spinKet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (S : ℕ) (k : Fin (S + 1)) :
    genJPlus α β (spinX α β S) (spinP α β S) (spinKet S k) =
      if h : k.1 + 1 < S + 1 then
        (repairedCPlus (Real.sqrt (α * β)) (spinJ α β S) (spinM α β S k) : ℂ) •
          spinKet S ⟨k.1 + 1, h⟩ else 0 := by
  rw [genJPlus_spin_eq hα hβ S, LinearMap.smul_apply, stdRaise_spinKet]; split_ifs with h
  · rw [smul_smul]; congr 1
    simpa [repairedCPlus_def, Complex.ofReal_mul] using congrArg (fun r : ℝ ↦ (r : ℂ))
      (sqrt_inv_mul_sqrt_nat (Real.sqrt_pos.mpr (mul_pos hα hβ))
        (spinJ α β S - spinM α β S k) (spinJ α β S + spinM α β S k + Real.sqrt (α * β))
        (((S - k.1 : ℕ) : ℝ) * ((k.1 + 1 : ℕ) : ℝ)) (by
          rw [spinJ_def, spinM_def, Nat.cast_sub (by omega : k.1 ≤ S), Nat.cast_add,
            Nat.cast_one]
          ring))
  · simp

/-- Action of `genJMinus` on `spinKet S k` (`\label{ddd}` with step
$\nu = \sqrt{\alpha\beta}$). -/
theorem genJMinus_spinKet {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (S : ℕ) (k : Fin (S + 1)) :
    genJMinus α β (spinX α β S) (spinP α β S) (spinKet S k) =
      if h : 0 < k.1 then
        (repairedCMinus (Real.sqrt (α * β)) (spinJ α β S) (spinM α β S k) : ℂ) •
          spinKet S ⟨k.1 - 1, by omega⟩ else 0 := by
  rw [genJMinus_spin_eq hα hβ S, LinearMap.smul_apply, stdLower_spinKet]; split_ifs with h
  · rw [smul_smul]; congr 1
    simpa [repairedCMinus_def, Complex.ofReal_mul] using congrArg (fun r : ℝ ↦ (r : ℂ))
      (sqrt_inv_mul_sqrt_nat (Real.sqrt_pos.mpr (mul_pos hα hβ))
        (spinJ α β S + spinM α β S k) (spinJ α β S - spinM α β S k + Real.sqrt (α * β))
        (((k.1 : ℕ) : ℝ) * ((S - k.1 + 1 : ℕ) : ℝ)) (by
          rw [spinJ_def, spinM_def, Nat.cast_add, Nat.cast_sub (by omega : k.1 ≤ S),
            Nat.cast_one]
          ring))
  · simp

/-- Proposition 4.1 for `genJPlus` and `genJMinus` with step
$\nu = \sqrt{\alpha\beta}$ for all $\alpha, \beta > 0$. -/
theorem prop_ddd_genJ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (S : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ∀ k : Fin (S + 1),
      spinTheta α β S (spinKet S k) = (spinM α β S k : ℂ) • spinKet S k ∧
      spinTheta α β S (genJPlus α β (spinX α β S) (spinP α β S) (spinKet S k)) =
        ((spinM α β S k + ν : ℝ) : ℂ) • genJPlus α β (spinX α β S) (spinP α β S) (spinKet S k) ∧
      spinTheta α β S (genJMinus α β (spinX α β S) (spinP α β S) (spinKet S k)) =
        ((spinM α β S k - ν : ℝ) : ℂ) •
          genJMinus α β (spinX α β S) (spinP α β S) (spinKet S k) := by
  refine ⟨Real.sqrt (α * β), Real.sqrt_pos.mpr (mul_pos hα hβ), fun k ↦
    ⟨spinTheta_spinKet α β S k, ?_, ?_⟩⟩
  · rw [genJPlus_spinKet hα hβ S k]; split_ifs with h
    · rw [map_smul, spinTheta_spinKet, smul_smul, smul_smul]; congr 1
      rw [show spinM α β S ⟨k.1 + 1, h⟩ = spinM α β S k + Real.sqrt (α * β) by
        rw [spinM_def, spinM_def, Nat.cast_add, Nat.cast_one]; ring, mul_comm]
    · simp
  · rw [genJMinus_spinKet hα hβ S k]; split_ifs with h
    · rw [map_smul, spinTheta_spinKet, smul_smul, smul_smul]; congr 1
      rw [show spinM α β S ⟨k.1 - 1, by omega⟩ = spinM α β S k - Real.sqrt (α * β) by
        rw [spinM_def, spinM_def, Nat.cast_sub h]; ring, mul_comm]
    · simp

/-- Equal-parameter raising ladder action of `jPlus` on `spinKet S k` with `repairedCPlus`. -/
theorem jPlus_spinKet_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ) (k : Fin (S + 1)) :
    jPlus α α (spinX α α S) (spinP α α S) (spinKet S k) =
      if h : k.1 + 1 < S + 1 then
        (repairedCPlus α (spinJ α α S) (spinM α α S k) : ℂ) • spinKet S ⟨k.1 + 1, h⟩
      else 0 := by
  rw [← genJPlus_of_eq hα, genJPlus_spinKet hα hα S k, ← sq, Real.sqrt_sq hα.le]

/-- Equal-parameter lowering ladder action of `jMinus` on `spinKet S k` with `repairedCMinus`. -/
theorem jMinus_spinKet_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ) (k : Fin (S + 1)) :
    jMinus α α (spinX α α S) (spinP α α S) (spinKet S k) =
      if h : 0 < k.1 then
        (repairedCMinus α (spinJ α α S) (spinM α α S k) : ℂ) • spinKet S ⟨k.1 - 1, by omega⟩
      else 0 := by
  rw [← genJMinus_of_eq hα, genJMinus_spinKet hα hα S k, ← sq, Real.sqrt_sq hα.le]

/-- Disproof of unrescaled `\label{ddd}` when $\alpha \ne \beta$: at
$\alpha = \frac{1}{4}, \beta = \frac{1}{2}, S = 2$, `jPlus` applied to `spinKet 2 1` is not an
eigenvector of `spinTheta`. -/
theorem jPlus_not_eigenstate_quarter_half :
    ¬ ∃ c : ℂ,
      spinTheta (1 / 4) (1 / 2) 2
          (jPlus (1 / 4) (1 / 2) (spinX (1 / 4) (1 / 2) 2) (spinP (1 / 4) (1 / 2) 2)
            (spinKet 2 ⟨1, by decide⟩)) =
        c • jPlus (1 / 4) (1 / 2) (spinX (1 / 4) (1 / 2) 2) (spinP (1 / 4) (1 / 2) 2)
          (spinKet 2 ⟨1, by decide⟩) := by
  rintro ⟨c, hc⟩
  let k0 : Fin 3 := ⟨0, by decide⟩; let k1 : Fin 3 := ⟨1, by decide⟩
  let k2 : Fin 3 := ⟨2, by decide⟩
  let v :=
    jPlus (1 / 4) (1 / 2) (spinX (1 / 4) (1 / 2) 2) (spinP (1 / 4) (1 / 2) 2) (spinKet 2 k1)
  have hs14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc2 := congrArg (fun r : ℝ ↦ (r : ℂ))
    (show Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 = 1 by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num)
  push_cast at hc2
  have hv_eq : v = ((1 + Real.sqrt 2 : ℝ) : ℂ) • spinKet 2 k2 +
      ((1 - Real.sqrt 2 : ℝ) : ℂ) • spinKet 2 k0 := by
    have hr1 : stdRaise 2 (spinKet 2 k1) = (Real.sqrt 2 : ℂ) • spinKet 2 k2 := by
      rw [stdRaise_spinKet]; split_ifs with h
      · norm_num; rfl
      · exfalso; exact h (by decide)
    have hl1 : stdLower 2 (spinKet 2 k1) = (Real.sqrt 2 : ℂ) • spinKet 2 k0 := by
      rw [stdLower_spinKet]; split_ifs with h
      · norm_num; rfl
      · exfalso; exact h (by decide)
    dsimp [v]; rw [jPlus_def, spinX_def, spinP_def]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, hr1, hl1, hs14,
      smul_add, smul_sub, smul_smul]
    have hX : ((1 / 2 : ℝ)⁻¹ : ℂ) * (Real.sqrt (1 / 2) / 2 : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
      push_cast; linear_combination hc2
    have hI : (Complex.I * ((1 / 4 : ℝ)⁻¹ : ℂ)) * (-Complex.I * ((1 / 2 : ℝ) / 2 : ℂ)) *
        (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
      push_cast
      calc _ = -(Complex.I * Complex.I) * (Real.sqrt 2 : ℂ) := by ring
        _ = (Real.sqrt 2 : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hX, hI]; module
  have hθv : spinTheta (1 / 4) (1 / 2) 2 v =
      ((Real.sqrt (1 / 8) * (1 + Real.sqrt 2) : ℝ) : ℂ) • spinKet 2 k2 +
        ((-Real.sqrt (1 / 8) * (1 - Real.sqrt 2) : ℝ) : ℂ) • spinKet 2 k0 := by
    rw [hv_eq, map_add, map_smul, map_smul, spinTheta_spinKet, spinTheta_spinKet, smul_smul,
      smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      show (1 + Real.sqrt 2) * spinM (1 / 4) (1 / 2) 2 k2 =
        Real.sqrt (1 / 8) * (1 + Real.sqrt 2) by
          rw [spinM_def]; simp only [k2]; norm_num; ring,
      show (1 - Real.sqrt 2) * spinM (1 / 4) (1 / 2) 2 k0 =
        -Real.sqrt (1 / 8) * (1 - Real.sqrt 2) by
          rw [spinM_def]; simp only [k0]; norm_num; ring]
  have eq2 : (Real.sqrt (1 / 8) : ℂ) * ((1 + Real.sqrt 2 : ℝ) : ℂ) =
      c * ((1 + Real.sqrt 2 : ℝ) : ℂ) := by
    have h := congrArg (fun w : SpinCarrier 2 ↦ w k2) hc
    change (spinTheta (1 / 4) (1 / 2) 2 v) k2 = (c • v) k2 at h
    rw [hθv, hv_eq] at h
    simpa [spinKet_apply, k2, k0, Complex.ofReal_mul] using h
  have eq0 : -(Real.sqrt (1 / 8) : ℂ) * ((1 - Real.sqrt 2 : ℝ) : ℂ) =
      c * ((1 - Real.sqrt 2 : ℝ) : ℂ) := by
    have h := congrArg (fun w : SpinCarrier 2 ↦ w k0) hc
    change (spinTheta (1 / 4) (1 / 2) 2 v) k0 = (c • v) k0 at h
    rw [hθv, hv_eq] at h
    simpa [spinKet_apply, k2, k0, Complex.ofReal_mul, Complex.ofReal_neg] using h
  have hv2_ne : ((1 + Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hv0_ne : ((1 - Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    have hgt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith)
  have hc_pos : c = (Real.sqrt (1 / 8) : ℂ) := mul_right_cancel₀ hv2_ne eq2.symm
  have hc_neg : c = -(Real.sqrt (1 / 8) : ℂ) := mul_right_cancel₀ hv0_ne eq0.symm
  have hre : Real.sqrt (1 / 8) = -Real.sqrt (1 / 8) := by
    exact_mod_cast hc_pos.symm.trans hc_neg
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 8)]

/-- Repaired Casimir-product eigenvalue equation on `spinKet S k`:
$\frac{\alpha^2}{2}\hat{J}_+\hat{J}_- |j, m\rangle =
\frac{(j + m)(j - m + \alpha)}{2\alpha}|j, m\rangle$. -/
theorem half_alpha_sq_jPlus_mul_jMinus_spinKet {α : ℝ} (hα : 0 < α) (S : ℕ) (k : Fin (S + 1)) :
    ((α ^ 2 / 2 : ℝ) : ℂ) •
        ((jPlus α α (spinX α α S) (spinP α α S) *
            jMinus α α (spinX α α S) (spinP α α S)) (spinKet S k)) =
      (((spinJ α α S + spinM α α S k) *
          (spinJ α α S - spinM α α S k + α) / (2 * α) : ℝ) : ℂ) • spinKet S k := by
  have hs : Real.sqrt (α * α) = α := by rw [← sq, Real.sqrt_sq hα.le]
  rw [mul_apply_eq_comp, ← genJPlus_of_eq hα, genJPlus_spin_eq hα hα S, ← genJMinus_of_eq hα,
    genJMinus_spin_eq hα hα S, hs, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    stdRaise_stdLower_spinKet, smul_smul, smul_smul, smul_smul]
  congr 1
  have hr : (α ^ 2 / 2) * (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ *
      ((k.1 : ℝ) * ((S : ℝ) - (k.1 : ℝ) + 1)) =
      (spinJ α α S + spinM α α S k) * (spinJ α α S - spinM α α S k + α) / (2 * α) := by
    rw [spinJ_of_eq hα, spinM_of_eq hα, mul_assoc (α ^ 2 / 2), ← mul_inv,
      Real.mul_self_sqrt hα.le]
    field_simp [hα.ne']; ring
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hr
  push_cast at hc ⊢; linear_combination hc

private lemma add_sq_sub_sub_sq {R : Type*} [Ring R] [Module ℂ R] (c : ℂ) (u v : R) :
    c • ((u + v) * (u + v)) + (-c) • ((u - v) * (u - v)) = (2 * c) • (v * u + u * v) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub]; module

private lemma spinX_sq_add_spinP_sq_spinKet_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ)
    (k : Fin (S + 1)) :
    (spinX α α S ^ 2 + spinP α α S ^ 2) (spinKet S k) =
      (((spinJ α α S * (spinJ α α S + α) - spinM α α S k ^ 2) / α : ℝ) : ℂ) •
        spinKet S k := by
  have hsqα : (Real.sqrt α / 2 : ℂ) * (Real.sqrt α / 2 : ℂ) = (α / 4 : ℂ) := by
    have hr : (Real.sqrt α / 2) * (Real.sqrt α / 2) = α / 4 := by
      calc (Real.sqrt α / 2) * (Real.sqrt α / 2) = Real.sqrt α ^ 2 / 4 := by ring
        _ = α / 4 := by rw [Real.sq_sqrt hα.le]
    have hc := congrArg (fun t : ℝ ↦ (t : ℂ)) hr
    push_cast at hc; exact hc
  have hp : (-Complex.I * (Real.sqrt α / 2 : ℂ)) * (-Complex.I * (Real.sqrt α / 2 : ℂ)) =
      -(α / 4 : ℂ) := by
    calc (-Complex.I * (Real.sqrt α / 2 : ℂ)) * (-Complex.I * (Real.sqrt α / 2 : ℂ))
        = (Complex.I * Complex.I) * ((Real.sqrt α / 2 : ℂ) * (Real.sqrt α / 2 : ℂ)) := by
          ring
      _ = -(α / 4 : ℂ) := by rw [Complex.I_mul_I, hsqα]; ring
  have hop : spinX α α S ^ 2 + spinP α α S ^ 2 =
      (α / 2 : ℂ) • (stdLower S * stdRaise S + stdRaise S * stdLower S) := by
    rw [spinX_def, spinP_def, sq, sq, smul_mul_smul_comm, smul_mul_smul_comm, hsqα, hp,
      add_sq_sub_sub_sq, show 2 * (α / 4 : ℂ) = (α / 2 : ℂ) by ring]
  rw [hop, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    stdLower_stdRaise_spinKet, stdRaise_stdLower_spinKet, ← add_smul, smul_smul]; congr 1
  have hc := congrArg (fun t : ℝ ↦ (t : ℂ))
    (show (α / 2) * (((S : ℝ) - (k.1 : ℝ)) * ((k.1 : ℝ) + 1) +
        (k.1 : ℝ) * ((S : ℝ) - (k.1 : ℝ) + 1)) =
        (spinJ α α S * (spinJ α α S + α) - spinM α α S k ^ 2) / α by
      rw [spinJ_of_eq hα, spinM_of_eq hα]; field_simp [hα.ne']; ring)
  push_cast at hc ⊢; exact hc

/-- Repaired Section 4 Hamiltonian eigenvalue equation at $\alpha = \beta > 0$ on
`spinKet S k`. -/
theorem sec4Hamiltonian_spinKet_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ) (k : Fin (S + 1)) :
    sec4HamiltonianOfXP α α (spinX α α S) (spinP α α S) (spinKet S k) =
      ((((1 + α) * (spinJ α α S * (spinJ α α S + α) -
          spinM α α S k ^ 2) / α + 1) / 2 : ℝ) : ℂ) • spinKet S k := by
  rw [show sec4HamiltonianOfXP α α (spinX α α S) (spinP α α S) =
      ((1 / 2 : ℂ) * (1 + α : ℂ)) • (spinX α α S ^ 2 + spinP α α S ^ 2) + (1 / 2 : ℂ) • 1 by
        rw [sec4HamiltonianOfXP_def]; module,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self,
    spinX_sq_add_spinP_sq_spinKet_of_eq hα S k, smul_smul, ← add_smul]
  congr 1; push_cast; ring

/-- Repaired $\hat{J}^2$ eigenvalue equation at $\alpha = \beta > 0$ on `spinKet S k`. -/
theorem jSq_spinKet_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ) (k : Fin (S + 1)) :
    jSqOfXP α α (spinX α α S) (spinP α α S) (spinKet S k) =
      (((1 + 2 * α) * (spinJ α α S * (spinJ α α S + α) -
          spinM α α S k ^ 2) / α + 1 : ℝ) : ℂ) • spinKet S k := by
  rw [show jSqOfXP α α (spinX α α S) (spinP α α S) =
      (1 + 2 * α : ℂ) • (spinX α α S ^ 2 + spinP α α S ^ 2) + 1 by rw [jSqOfXP_def]; module,
    LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    spinX_sq_add_spinP_sq_spinKet_of_eq hα S k, smul_smul]
  nth_rw 2 [← one_smul ℂ (spinKet S k)]; rw [← add_smul]; congr 1; push_cast; ring

private lemma spin_half_two_evals :
    spinJ (1 / 2) (1 / 2) 2 = 1 / 2 ∧
      spinM (1 / 2) (1 / 2) 2 ⟨1, by decide⟩ = 0 ∧
      spinM (1 / 2) (1 / 2) 2 ⟨2, by decide⟩ = 1 / 2 ∧
      jPlus (1 / 2) (1 / 2) (spinX (1 / 2) (1 / 2) 2) (spinP (1 / 2) (1 / 2) 2)
        (spinKet 2 ⟨1, by decide⟩) = (2 : ℂ) • spinKet 2 ⟨2, by decide⟩ := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hj : spinJ (1 / 2) (1 / 2) 2 = 1 / 2 := by rw [spinJ_of_eq hα]; norm_num
  have hm1 : spinM (1 / 2) (1 / 2) 2 ⟨1, by decide⟩ = 0 := by rw [spinM_of_eq hα]; norm_num
  have hm2 : spinM (1 / 2) (1 / 2) 2 ⟨2, by decide⟩ = 1 / 2 := by rw [spinM_of_eq hα]; norm_num
  refine ⟨hj, hm1, hm2, ?_⟩
  rw [jPlus_spinKet_of_eq hα 2 ⟨1, by decide⟩]; split_ifs with h
  · rw [hj, hm1, repairedCPlus_def]
    congr 1
    have hs : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ))
      (show ((1 / 2 : ℝ) * Real.sqrt (1 / 2))⁻¹ *
          Real.sqrt ((1 / 2 - 0) * (1 / 2 + 0 + 1 / 2)) = 2 by
        rw [show (1 / 2 - (0 : ℝ)) * (1 / 2 + 0 + 1 / 2) = 1 / 2 by norm_num]; field_simp [hs])
  · exfalso; exact h (by decide)

/-- Disproof witness for the unscaled ladder coefficients in lines 660–664 at
$\alpha = \frac{1}{2}$, $S = 2$. -/
theorem erratum6c_ladder_coeff_witness :
    let α : ℝ := 1 / 2; let j : ℝ := spinJ α α 2
    let m1 : ℝ := spinM α α 2 ⟨1, by decide⟩; let m2 : ℝ := spinM α α 2 ⟨2, by decide⟩
    (j + m2) * (j - m2 + α) - (j - m2) * (j + m2 + α) ≠ 2 * α⁻¹ ^ 2 * m2 ∧
      jPlus α α (spinX α α 2) (spinP α α 2) (spinKet 2 ⟨1, by decide⟩) ≠
        (Real.sqrt ((j - m1) * (j + m1 + α)) : ℂ) • spinKet 2 ⟨2, by decide⟩ := by
  obtain ⟨hj, hm1, hm2, hjp⟩ := spin_half_two_evals
  refine ⟨by rw [hj, hm2]; norm_num, fun heq ↦ ?_⟩
  rw [hjp, hj, hm1] at heq
  have hc := congrArg (fun w : SpinCarrier 2 ↦ w ⟨2, by decide⟩) heq
  simp only [PiLp.smul_apply, smul_eq_mul, spinKet_apply, ↓reduceIte, mul_one] at hc
  have hr : (2 : ℝ) = Real.sqrt ((1 / 2 - 0) * (1 / 2 + 0 + 1 / 2)) := by exact_mod_cast hc
  have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hr
  change (2 : ℝ) ^ 2 = Real.sqrt ((1 / 2 - 0) * (1 / 2 + 0 + 1 / 2)) ^ 2 at hsq
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- Disproof witness for the literal Hamiltonian eigenvalue formula of line 673 at
$\alpha = \frac{1}{2}$, $S = 2$ on `k = 2` ($j = m = \frac{1}{2}$). -/
theorem erratum6d_hamiltonian_eigenvalue_witness :
    let α : ℝ := 1 / 2; let j : ℝ := spinJ α α 2; let m : ℝ := spinM α α 2 ⟨2, by decide⟩
    sec4HamiltonianOfXP α α (spinX α α 2) (spinP α α 2) (spinKet 2 ⟨2, by decide⟩) =
        ((7 / 8 : ℝ) : ℂ) • spinKet 2 ⟨2, by decide⟩ ∧
      ((α ^ 2 / 2 * Real.sqrt ((j + m) * (j - m) * (j + m + α) * (j - m + α)) : ℝ) : ℂ) •
          spinKet 2 ⟨2, by decide⟩ = 0 ∧
      sec4HamiltonianOfXP α α (spinX α α 2) (spinP α α 2) (spinKet 2 ⟨2, by decide⟩) ≠
        ((α ^ 2 / 2 * Real.sqrt ((j + m) * (j - m) * (j + m + α) * (j - m + α)) : ℝ) : ℂ) •
          spinKet 2 ⟨2, by decide⟩ := by
  obtain ⟨hj, _, hm, _⟩ := spin_half_two_evals; dsimp only
  have hact : sec4HamiltonianOfXP (1 / 2) (1 / 2) (spinX (1 / 2) (1 / 2) 2)
      (spinP (1 / 2) (1 / 2) 2) (spinKet 2 ⟨2, by decide⟩) =
      ((7 / 8 : ℝ) : ℂ) • spinKet 2 ⟨2, by decide⟩ := by
    rw [sec4Hamiltonian_spinKet_of_eq (by norm_num) 2 ⟨2, by decide⟩, hj, hm]; norm_num
  refine ⟨hact, by rw [hj, hm]; simp, fun heq ↦ ?_⟩
  rw [hact, hj, hm] at heq; simp only [sub_self, mul_zero, zero_mul, Real.sqrt_zero,
    Complex.ofReal_zero, zero_smul] at heq
  exact spinKet_ne_zero 2 ⟨2, by decide⟩ ((smul_eq_zero.mp heq).resolve_left (by norm_num))

/-- Disproof witness for the literal $\hat{J}^2$ eigenvalue formula of line 679 at
$\alpha = \frac{1}{2}$, $S = 2$ on `k = 2` ($j = m = \frac{1}{2}$). -/
theorem erratum6e_jSq_eigenvalue_witness :
    let α : ℝ := 1 / 2; let j : ℝ := spinJ α α 2; let m : ℝ := spinM α α 2 ⟨2, by decide⟩
    jSqOfXP α α (spinX α α 2) (spinP α α 2) (spinKet 2 ⟨2, by decide⟩) =
        (2 : ℂ) • spinKet 2 ⟨2, by decide⟩ ∧
      ((2 * α ^ 2 *
          Real.sqrt ((j + m) * (j - m) * (j + m + 2 * α) * (j - m + 2 * α)) : ℝ) : ℂ) •
          spinKet 2 ⟨2, by decide⟩ = 0 ∧
      jSqOfXP α α (spinX α α 2) (spinP α α 2) (spinKet 2 ⟨2, by decide⟩) ≠
        ((2 * α ^ 2 *
            Real.sqrt ((j + m) * (j - m) * (j + m + 2 * α) * (j - m + 2 * α)) : ℝ) : ℂ) •
          spinKet 2 ⟨2, by decide⟩ := by
  obtain ⟨hj, _, hm, _⟩ := spin_half_two_evals; dsimp only
  have hact : jSqOfXP (1 / 2) (1 / 2) (spinX (1 / 2) (1 / 2) 2) (spinP (1 / 2) (1 / 2) 2)
      (spinKet 2 ⟨2, by decide⟩) = (2 : ℂ) • spinKet 2 ⟨2, by decide⟩ := by
    rw [jSq_spinKet_of_eq (by norm_num) 2 ⟨2, by decide⟩, hj, hm]; norm_num
  refine ⟨hact, by rw [hj, hm]; simp, fun heq ↦ ?_⟩
  rw [hact, hj, hm] at heq; simp only [sub_self, mul_zero, zero_mul, Real.sqrt_zero,
    Complex.ofReal_zero, zero_smul] at heq
  exact spinKet_ne_zero 2 ⟨2, by decide⟩ ((smul_eq_zero.mp heq).resolve_left (by norm_num))

/-- Disproof witness for the literal RHS typo $\theta\hat{J}_-|j, m\rangle =
(m - \alpha)\hat{J}_+|j, m\rangle$ in line 656 at $\alpha = \frac{1}{2}$, $S = 2$ on `k = 1`
($j = \frac{1}{2}, m = 0$): the LHS equals $-|j, -\frac{1}{2}\rangle$ whereas the RHS equals
$-|j, +\frac{1}{2}\rangle$. -/
theorem erratum6f_theta_jMinus_rhs_witness :
    let α : ℝ := 1 / 2; let k : Fin 3 := ⟨1, by decide⟩; let m : ℝ := spinM α α 2 k
    spinTheta α α 2 (jMinus α α (spinX α α 2) (spinP α α 2) (spinKet 2 k)) =
        -(spinKet 2 ⟨0, by decide⟩) ∧
      ((m - α : ℝ) : ℂ) • jPlus α α (spinX α α 2) (spinP α α 2) (spinKet 2 k) =
        -(spinKet 2 ⟨2, by decide⟩) ∧
      spinTheta α α 2 (jMinus α α (spinX α α 2) (spinP α α 2) (spinKet 2 k)) ≠
        ((m - α : ℝ) : ℂ) • jPlus α α (spinX α α 2) (spinP α α 2) (spinKet 2 k) := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hj, hm1, _, hjp⟩ := spin_half_two_evals
  have hm0 : spinM (1 / 2) (1 / 2) 2 ⟨0, by decide⟩ = -(1 / 2 : ℝ) := by
    rw [spinM_of_eq hα]; norm_num
  have hjm : jMinus (1 / 2) (1 / 2) (spinX (1 / 2) (1 / 2) 2) (spinP (1 / 2) (1 / 2) 2)
      (spinKet 2 ⟨1, by decide⟩) = (2 : ℂ) • spinKet 2 ⟨0, by decide⟩ := by
    rw [jMinus_spinKet_of_eq hα 2 ⟨1, by decide⟩]; split_ifs with h
    · rw [hj, hm1, repairedCMinus_def]
      congr 1
      have hs : Real.sqrt (1 / 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      simpa using congrArg (fun r : ℝ ↦ (r : ℂ))
        (show ((1 / 2 : ℝ) * Real.sqrt (1 / 2))⁻¹ *
            Real.sqrt ((1 / 2 + 0) * (1 / 2 - 0 + 1 / 2)) = 2 by
          rw [show (1 / 2 + (0 : ℝ)) * (1 / 2 - 0 + 1 / 2) = 1 / 2 by norm_num]
          field_simp [hs])
    · exfalso; exact h (by decide)
  have hlhs : spinTheta (1 / 2) (1 / 2) 2
      (jMinus (1 / 2) (1 / 2) (spinX (1 / 2) (1 / 2) 2) (spinP (1 / 2) (1 / 2) 2)
        (spinKet 2 ⟨1, by decide⟩)) = -(spinKet 2 ⟨0, by decide⟩) := by
    rw [hjm, map_smul, spinTheta_spinKet, hm0, smul_smul]; push_cast; module
  have hrhs : ((spinM (1 / 2) (1 / 2) 2 ⟨1, by decide⟩ - 1 / 2 : ℝ) : ℂ) •
      jPlus (1 / 2) (1 / 2) (spinX (1 / 2) (1 / 2) 2) (spinP (1 / 2) (1 / 2) 2)
        (spinKet 2 ⟨1, by decide⟩) = -(spinKet 2 ⟨2, by decide⟩) := by
    rw [hm1, hjp, smul_smul]; push_cast; module
  refine ⟨hlhs, hrhs, fun heq ↦ ?_⟩
  rw [hlhs, hrhs] at heq
  have hc := congrArg (fun w : SpinCarrier 2 ↦ w ⟨0, by decide⟩) heq
  simp [spinKet_apply] at hc

/-! ### Isometric Fock-space embedding, matrix-element wavefunctions, and joint witness -/

/-- Linear isometric embedding `SpinCarrier S →ₗᵢ[ℂ] FockSpace` sending `spinKet S k` to
`fockBasis k.1`. -/
def spinToFockIsometry (S : ℕ) : SpinCarrier S →ₗᵢ[ℂ] FockSpace where
  toLinearMap :=
    ∑ k : Fin (S + 1), LinearMap.smulRight (EuclideanSpace.projₗ k) (fockBasis k.1)
  norm_map' u := by
    have hu : u = ∑ k : Fin (S + 1), u k • spinKet S k := eq_sum_spinKet u
    have hinner :
        ⟪∑ k : Fin (S + 1), u k • fockBasis k.1, ∑ k : Fin (S + 1), u k • fockBasis k.1⟫_ℂ =
          ⟪u, u⟫_ℂ :=
      ((orthonormal_fockBasis.comp _ Fin.val_injective).inner_sum u u Finset.univ).trans
        (((orthonormal_spinKet S).inner_sum u u Finset.univ).symm.trans (by rw [← hu]))
    have hsq : ‖∑ k : Fin (S + 1), u k • fockBasis k.1‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg RCLike.re hinner
    rw [show (∑ k : Fin (S + 1),
          LinearMap.smulRight (EuclideanSpace.projₗ k) (fockBasis k.1)) u =
        ∑ k : Fin (S + 1), u k • fockBasis k.1 by simp,
      ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg u), hsq]

/-- `spinToFockIsometry S` maps `spinKet S k` to `fockBasis k.1`. -/
@[simp, grind =]
theorem spinToFockIsometry_spinKet (S : ℕ) (k : Fin (S + 1)) :
    spinToFockIsometry S (spinKet S k) = fockBasis k.1 := by
  change (∑ j : Fin (S + 1), LinearMap.smulRight (EuclideanSpace.projₗ j) (fockBasis j.1))
      (spinKet S k) = fockBasis k.1
  simp [spinKet_apply]

/-- Every embedded spin vector lies in `fockCore`. -/
theorem spinToFockIsometry_mem_fockCore (S : ℕ) (u : SpinCarrier S) :
    spinToFockIsometry S u ∈ fockCore := by
  rw [eq_sum_spinKet u, map_sum]; refine Submodule.sum_mem fockCore fun k _ ↦ ?_
  rw [map_smul, spinToFockIsometry_spinKet]
  exact Submodule.smul_mem fockCore (u k) (fockBasis_mem_fockCore k.1)

/-- Repaired matrix-element wavefunction eigenvalue equation for the Section 4 Hamiltonian. -/
theorem spinWavefunction_sec4Hamiltonian_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ) (bra : FockSpace)
    (k : Fin (S + 1)) :
    ⟪bra, spinToFockIsometry S
        (sec4HamiltonianOfXP α α (spinX α α S) (spinP α α S) (spinKet S k))⟫_ℂ =
      ((((1 + α) * (spinJ α α S * (spinJ α α S + α) -
          spinM α α S k ^ 2) / α + 1) / 2 : ℝ) : ℂ) *
        ⟪bra, spinToFockIsometry S (spinKet S k)⟫_ℂ := by
  rw [sec4Hamiltonian_spinKet_of_eq hα S k, map_smul, inner_smul_right]

/-- Repaired matrix-element wavefunction eigenvalue equation for $\hat{J}^2$. -/
theorem spinWavefunction_jSq_of_eq {α : ℝ} (hα : 0 < α) (S : ℕ) (bra : FockSpace)
    (k : Fin (S + 1)) :
    ⟪bra, spinToFockIsometry S
        (jSqOfXP α α (spinX α α S) (spinP α α S) (spinKet S k))⟫_ℂ =
      (((1 + 2 * α) * (spinJ α α S * (spinJ α α S + α) -
          spinM α α S k ^ 2) / α + 1 : ℝ) : ℂ) *
        ⟪bra, spinToFockIsometry S (spinKet S k)⟫_ℂ := by
  rw [jSq_spinKet_of_eq hα S k, map_smul, inner_smul_right]

/-- **Intended-domain joint non-vacuity witness for Section 4** at $\alpha = \beta = \frac{1}{2}$
and $S = 2$ ($s = 1$, dimension $3$, $j = \frac{1}{2}$). -/
theorem section4_intended_domain_witness :
    let α : ℝ := 1 / 2; let k1 : Fin 3 := ⟨1, by decide⟩; let k2 : Fin 3 := ⟨2, by decide⟩
    (0 < α ∧ α * α < 1) ∧
      thetaCore α α (fockBasisCore 0) = (2 : ℂ) • fockBasisCore 0 ∧
      IsDeformedSu2Triple α α (spinX α α 2) (spinP α α 2) (spinTheta α α 2) ∧
      spinTheta α α 2 (spinKet 2 k1) = 0 ∧
      spinTheta α α 2 (spinKet 2 k2) = ((1 / 2 : ℝ) : ℂ) • spinKet 2 k2 ∧
      jPlus α α (spinX α α 2) (spinP α α 2) (spinKet 2 k1) = (2 : ℂ) • spinKet 2 k2 ∧
      sec4HamiltonianOfXP α α (spinX α α 2) (spinP α α 2) (spinKet 2 k1) =
        ((5 / 4 : ℝ) : ℂ) • spinKet 2 k1 ∧
      jSqOfXP α α (spinX α α 2) (spinP α α 2) (spinKet 2 k1) = (3 : ℂ) • spinKet 2 k1 ∧
      spinToFockIsometry 2 (spinKet 2 k2) = fockBasis 2 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hαα : (1 / 2 : ℝ) * (1 / 2) < 1 := by norm_num
  obtain ⟨hj, hm1, hm2, hjp⟩ := spin_half_two_evals
  refine ⟨⟨hα, hαα⟩, by rw [thetaCore_fockBasis hα hα hαα 0, qParam_half_half]; norm_num,
    isDeformedSu2Triple_spin hα hα 2, by rw [spinTheta_spinKet, hm1]; simp,
    by rw [spinTheta_spinKet, hm2], hjp,
    by rw [sec4Hamiltonian_spinKet_of_eq hα 2 ⟨1, by decide⟩, hj, hm1]; norm_num,
    by rw [jSq_spinKet_of_eq hα 2 ⟨1, by decide⟩, hj, hm1]; norm_num,
    spinToFockIsometry_spinKet 2 ⟨2, by decide⟩⟩

end SpinRepresentation

end Papers.arxiv_1211_0308

end

end
