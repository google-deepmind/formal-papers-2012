module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas F. G. Santiago, Renato Portugal,
   Nolmar Melo, "Non-Pauli Observables for CWS Codes", arXiv:1206.1566 (v1),
   https://arxiv.org/abs/1206.1566v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1206_1566.GraphStabilizer

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Canonical Graph States, Graph Basis Orthonormality, and CWS Error Detection

This module proves the spectral and Hilbert-space properties of the canonical $n$-qubit graph
state $|\psi_G\rangle$ and standard-form CWS codes from Section 2 of Douglas F. G. Santiago,
Renato Portugal, and Nolmar Melo, *"Non-Pauli Observables for CWS Codes"* (`arXiv:1206.1566v1`):

1. Stabilization ($\mathcal{S}^V |\psi_G\rangle = |\psi_G\rangle$) and normalization
   ($\|\psi_G\| = 1$) of $|\psi_G\rangle$.
2. Joint eigenstate law $\mathcal{S}^V (Z^C |\psi_G\rangle) = (-1)^{\langle C, V \rangle} Z^C
   |\psi_G\rangle$, orthonormality of $\{Z^C |\psi_G\rangle\}_{C \in \mathbb{F}_2^n}$, and
   uniqueness up to scalar multiple of the state stabilized by $S = \langle s_1, \dots, s_n
   \rangle$.
3. Reduction of any Pauli error $E \in \mathcal{G}_n$ acting on $|\psi_G\rangle$ modulo a unit
   complex phase to $Z^{\mathrm{Cl}_S(E)} |\psi_G\rangle$, and Cross et al. Theorem 3 reducing
   quantum CWS error detection to classical error detection under $\mathrm{Cl}_S$.

## Main declarations

- `Papers.arxiv_1206_1566.stabGen_graphState`, `Papers.arxiv_1206_1566.stabElem_graphState`,
  `Papers.arxiv_1206_1566.norm_graphState`,
  `Papers.arxiv_1206_1566.isNormalizedState_graphState`: stabilization and unit norm of
  $|\psi_G\rangle$.
- `Papers.arxiv_1206_1566.stabElem_pauliZProd_graphState`,
  `Papers.arxiv_1206_1566.orthonormal_pauliZProd_graphState`,
  `Papers.arxiv_1206_1566.graphBasis`,
  `Papers.arxiv_1206_1566.eq_smul_graphState_of_forall_stabGen`: graph basis eigenstates,
  orthonormality, and 1D joint $+1$ eigenspace uniqueness.
- `Papers.arxiv_1206_1566.pauliOp_graphState_eq_smul_classicalMap`,
  `Papers.arxiv_1206_1566.IsDetectableErrorSet`,
  `Papers.arxiv_1206_1566.isDetectableErrorSet_iff_classical`: classical error reduction on
  $|\psi_G\rangle$ and Cross et al. Theorem 3 (Section 2, lines 125–129).

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 2, lines 118–129 ($S$ stabilizing a single codeword $|\psi\rangle$, $\mathrm{Cl}_S$,
    and Cross et al. Theorem 3): `stabElem_graphState`, `eq_smul_graphState_of_forall_stabGen`,
    `pauliOp_graphState_eq_smul_classicalMap`, `isDetectableErrorSet_iff_classical`.

## Formalization Notes

None in Section 2 graph-state and error-detection properties.
-/

public section

namespace Papers.arxiv_1206_1566

open Matrix Finset QuantumInformation
open scoped InnerProductSpace

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

/-! ### 1. Stabilization and Normalization of $|\psi_G\rangle$ -/

private lemma graphEdgeParity_bitFlip_add {n : ℕ} (G : SimpleGraph (Fin n))
    (k : Fin n) (x : Fin n → Bool) :
    graphEdgeParity G (bitFlip k x) + graphEdgeParity G x =
      ∑ j : Fin n, if x j = true then graphAdjMatrix G k j else 0 := by
  rw [graphEdgeParity_def, graphEdgeParity_def, ← Finset.sum_add_distrib]
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, if i < j ∧ bitFlip k x i = true ∧ bitFlip k x j = true
        then graphAdjMatrix G i j else 0) +
      (∑ j : Fin n, if i < j ∧ x i = true ∧ x j = true then graphAdjMatrix G i j else 0) =
      (∑ j : Fin n, if i = k ∧ k < j ∧ x j = true then graphAdjMatrix G k j else 0) +
      (∑ j : Fin n, if j = k ∧ i < k ∧ x i = true then graphAdjMatrix G i k else 0) := by
    intro i
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      by_cases hjk : j = i
      · subst hjk; simp
      · rw [bitFlip_same, bitFlip_ne x hjk]
        by_cases hij : i < j
        · cases x i <;> cases x j <;> simp [hij, hjk]
        · simp [hij]
    · rw [bitFlip_ne x hik]
      by_cases hjk : j = k
      · subst hjk
        rw [bitFlip_same]
        by_cases hij : i < j
        · cases x i <;> cases x j <;> simp [hij, hik]
        · simp [hij]
      · rw [bitFlip_ne x hjk]
        by_cases hcond : i < j ∧ x i = true ∧ x j = true
        · simp [hcond, hik, hjk, zmod2_add_self]
        · simp [hcond, hik, hjk]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]
  have hs₁ :
      (∑ i : Fin n, ∑ j : Fin n,
        if i = k ∧ k < j ∧ x j = true then graphAdjMatrix G k j else 0) =
      ∑ j : Fin n, if k < j ∧ x j = true then graphAdjMatrix G k j else 0 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hs₂ :
      (∑ i : Fin n, ∑ j : Fin n,
        if j = k ∧ i < k ∧ x i = true then graphAdjMatrix G i k else 0) =
      ∑ j : Fin n, if j < k ∧ x j = true then graphAdjMatrix G k j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [graphAdjMatrix_symm G i k]
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hs₁, hs₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · have hnot : ¬ j < k := not_lt.mpr (le_of_lt hlt)
    simp [hlt, hnot]
  · simp
  · have hnot : ¬ k < j := not_lt.mpr (le_of_lt hgt)
    simp [hgt, hnot]

private lemma prod_bitSpin_eq_zmodSign {n : ℕ} (w : Fin n → ZMod 2) (x : Fin n → Bool) :
    (∏ j : Fin n, if w j ≠ 0 then bitSpin (x j) else 1) =
      zmodSign (∑ j : Fin n, if x j = true then w j else 0) := by
  have hind : ∀ s : Finset (Fin n),
      (∏ j ∈ s, if w j ≠ 0 then bitSpin (x j) else 1) =
        zmodSign (∑ j ∈ s, if x j = true then w j else 0) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert j s hjs ih =>
      rw [Finset.prod_insert hjs, Finset.sum_insert hjs, zmodSign_add, ih]
      congr 1
      rcases zmod2_cases (w j) with hw | hw <;> cases x j <;> simp [hw]
  exact hind Finset.univ

/-- Each standard-form generator $s_k = X_k Z^{r_k}$ stabilizes $|\psi_G\rangle$. -/
@[simp]
theorem stabGen_graphState {n : ℕ} (G : SimpleGraph (Fin n)) (k : Fin n) :
    stabGen G k (graphState G) = graphState G := by
  rw [stabGen_eq_pauliZProd_mul_pauliXOp]
  ext x
  rw [mul_apply_eq_comp, pauliZProd_apply, pauliXOp_apply, graphState_apply, graphState_apply,
    prod_bitSpin_eq_zmodSign]
  have hsum :
      (∑ j : Fin n, if x j = true then graphNeighborVec G k j else 0) =
        graphEdgeParity G (bitFlip k x) + graphEdgeParity G x := by
    simpa [graphNeighborVec_apply] using (graphEdgeParity_bitFlip_add G k x).symm
  rw [hsum, zmodSign_add, ← Complex.ofReal_mul]
  congr 1
  calc (zmodSign (graphEdgeParity G (bitFlip k x)) * zmodSign (graphEdgeParity G x)) *
          ((Real.sqrt 2)⁻¹ ^ n * zmodSign (graphEdgeParity G (bitFlip k x)))
      = ((Real.sqrt 2)⁻¹ ^ n * zmodSign (graphEdgeParity G x)) *
          (zmodSign (graphEdgeParity G (bitFlip k x)) *
            zmodSign (graphEdgeParity G (bitFlip k x))) := by ring
    _ = (Real.sqrt 2)⁻¹ ^ n * zmodSign (graphEdgeParity G x) := by
        rw [zmodSign_mul_self, mul_one]

/-- Every stabilizer operator $\mathcal{S}^V$ ($V \in \mathbb{F}_2^n$) stabilizes the canonical
graph state $|\psi_G\rangle$. -/
@[simp]
theorem stabElem_graphState {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    stabElem G V (graphState G) = graphState G := by
  have hsum : V = ∑ i : Fin n, V i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hind : ∀ s : Finset (Fin n),
      stabElem G (∑ i ∈ s, V i • Pi.single i (1 : ZMod 2)) (graphState G) = graphState G := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, stabElem_add, mul_apply_eq_comp, ih]
      rcases zmod2_cases (V i) with h0 | h1
      · simp [h0]
      · simp [h1]
  simpa [← hsum] using hind Finset.univ

/-- The canonical graph state $|\psi_G\rangle \in \mathrm{QubitSpace}(n)$ has unit norm
$\|\psi_G\| = 1$. -/
theorem norm_graphState {n : ℕ} (G : SimpleGraph (Fin n)) :
    ‖graphState G‖ = 1 := by
  have hsq : ‖graphState G‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool,
        ‖(graphState G).ofLp x‖ ^ 2 = (2⁻¹ : ℝ) ^ n := by
      intro x
      rw [graphState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have hz2 : zmodSign (graphEdgeParity G x) ^ 2 = 1 := by
        rw [sq, zmodSign_mul_self]
      have hs2 : ((Real.sqrt 2)⁻¹ ^ n) ^ 2 = (2⁻¹ : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]
      rw [hz2, mul_one, hs2]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num
  nlinarith [norm_nonneg (graphState G)]

/-- `graphState G` is a normalized quantum state (`IsNormalizedState`). -/
theorem isNormalizedState_graphState {n : ℕ} (G : SimpleGraph (Fin n)) :
    IsNormalizedState (graphState G) := by
  rw [isNormalizedState_iff]
  exact norm_graphState G

/-- The canonical graph state $|\psi_G\rangle$ is nonzero. -/
theorem graphState_ne_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphState G ≠ 0 := by
  intro h
  have hn := norm_graphState G
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma norm_pauliZProd_eq {n : ℕ} (w : Fin n → ZMod 2) (ψ : QubitSpace n) :
    ‖pauliZProd w ψ‖ = ‖ψ‖ := by
  have hsq : ‖pauliZProd w ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pauliZProd_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      prod_bitSpin_eq_zmodSign, sq, zmodSign_mul_self, one_mul]
  nlinarith [norm_nonneg (pauliZProd w ψ), norm_nonneg ψ]

private lemma norm_pauliXProd_eq {n : ℕ} (v : Fin n → ZMod 2) (ψ : QubitSpace n) :
    ‖pauliXProd v ψ‖ = ‖ψ‖ := by
  have hsq : ‖pauliXProd v ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, pauliXProd_apply]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x i ↦ if v i ≠ 0 then !x i else x i
        invFun := fun x i ↦ if v i ≠ 0 then !x i else x i
        left_inv := fun x ↦ by ext i; by_cases hv : v i ≠ 0 <;> simp [hv]
        right_inv := fun x ↦ by ext i; by_cases hv : v i ≠ 0 <;> simp [hv] }
    exact Fintype.sum_equiv e (fun x ↦ ‖ψ.ofLp (e x)‖ ^ 2) (fun y ↦ ‖ψ.ofLp y‖ ^ 2)
      (fun _ ↦ rfl)
  nlinarith [norm_nonneg (pauliXProd v ψ), norm_nonneg ψ]

/-- Every multi-qubit $Z^C$ state $Z^C |\psi_G\rangle$ has unit norm. -/
theorem norm_pauliZProd_graphState {n : ℕ} (G : SimpleGraph (Fin n)) (C : Fin n → ZMod 2) :
    ‖pauliZProd C (graphState G)‖ = 1 := by
  rw [norm_pauliZProd_eq, norm_graphState]

theorem pauliZProd_graphState_ne_zero {n : ℕ} (G : SimpleGraph (Fin n)) (C : Fin n → ZMod 2) :
    pauliZProd C (graphState G) ≠ 0 := by
  intro h
  have hn := norm_pauliZProd_graphState G C
  rw [h, norm_zero] at hn
  norm_num at hn

theorem codewordState_ne_zero {n K : ℕ} (code : StandardCWSCode n K) (j : Fin K) :
    codewordState code j ≠ 0 := by
  rw [codewordState_def, codewordOp_def]
  exact pauliZProd_graphState_ne_zero code.graph (code.codeword j)

/-! ### 2. Orthonormal Graph Basis and Uniqueness of $|\psi_G\rangle$ -/

/-- Simultaneous eigenstate property of the graph basis:
$\mathcal{S}^V (Z^C |\psi_G\rangle) = (-1)^{\langle C, V \rangle} (Z^C |\psi_G\rangle)$. -/
theorem stabElem_pauliZProd_graphState {n : ℕ} (G : SimpleGraph (Fin n))
    (C V : Fin n → ZMod 2) :
    stabElem G V (pauliZProd C (graphState G)) =
      (zmodSign (C ⬝ᵥ V) : ℂ) • pauliZProd C (graphState G) := by
  have hcomm := pauliZProd_mul_stabElem G C V
  have happ := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ f (graphState G)) hcomm
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, stabElem_graphState] at happ
  calc stabElem G V (pauliZProd C (graphState G))
      = (zmodSign (C ⬝ᵥ V) : ℂ) •
          ((zmodSign (C ⬝ᵥ V) : ℂ) • stabElem G V (pauliZProd C (graphState G))) := by
        rw [smul_smul, ← Complex.ofReal_mul, zmodSign_mul_self, Complex.ofReal_one, one_smul]
    _ = (zmodSign (C ⬝ᵥ V) : ℂ) • pauliZProd C (graphState G) := by
        rw [← happ]

/-- The $2^n$ graph-basis states $\{Z^C |\psi_G\rangle\}_{C \in \mathbb{F}_2^n}$ are orthonormal
in `QubitSpace n`. -/
theorem orthonormal_pauliZProd_graphState {n : ℕ} (G : SimpleGraph (Fin n)) :
    Orthonormal ℂ (fun C : Fin n → ZMod 2 ↦ pauliZProd C (graphState G)) := by
  rw [orthonormal_iff_ite]
  intro C₁ C₂
  by_cases hC : C₁ = C₂
  · subst hC
    simp [inner_self_eq_norm_sq_to_K, norm_pauliZProd_graphState]
  · simp only [hC, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hC
    have hD : (C₁ + C₂) i = 1 := by
      rcases zmod2_cases (C₁ i) with h1 | h1 <;> rcases zmod2_cases (C₂ i) with h2 | h2
      · exact absurd (h1.trans h2.symm) hi
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (h1.trans h2.symm) hi
    have hinner :
        ⟪pauliZProd C₁ (graphState G), pauliZProd C₂ (graphState G)⟫_ℂ =
          ⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ := by
      rw [isSymmetric_pauliZProd C₁ _ _, ← LinearMap.comp_apply, ← pauliZProd_add, add_comm]
    rw [hinner]
    have hneg :
        ⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ =
          -⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ := by
      calc ⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ
          = ⟪stabElem G (Pi.single i 1) (graphState G),
              pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ := by rw [stabElem_graphState]
        _ = ⟪graphState G,
              stabElem G (Pi.single i 1) (pauliZProd (C₁ + C₂) (graphState G))⟫_ℂ :=
              isSymmetric_stabElem G (Pi.single i 1) _ _
        _ = -⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ := by
              rw [stabElem_pauliZProd_graphState]
              simp [dotProduct_single, hD]
    have h2 : (2 : ℂ) * ⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ = 0 := by
      calc (2 : ℂ) * ⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ
          = ⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ +
              ⟪graphState G, pauliZProd (C₁ + C₂) (graphState G)⟫_ℂ := two_mul _
        _ = 0 := by conv_lhs => arg 2; rw [hneg]
                    exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- $\mathbb{C}$-basis $\{Z^C |\psi_G\rangle\}_{C \in \mathbb{F}_2^n}$ of `QubitSpace n`. -/
noncomputable def graphBasis {n : ℕ} (G : SimpleGraph (Fin n)) :
    Module.Basis (Fin n → ZMod 2) ℂ (QubitSpace n) :=
  basisOfLinearIndependentOfCardEqFinrank
    (orthonormal_pauliZProd_graphState G).linearIndependent
    (by
      rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fun, ZMod.card 2,
        Fintype.card_bool])

@[simp]
lemma graphBasis_apply {n : ℕ} (G : SimpleGraph (Fin n)) (C : Fin n → ZMod 2) :
    graphBasis G C = pauliZProd C (graphState G) := by
  simp [graphBasis]

lemma graphBasis_repr_apply {n : ℕ} (G : SimpleGraph (Fin n))
    (φ : QubitSpace n) (C : Fin n → ZMod 2) :
    (graphBasis G).repr φ C = ⟪pauliZProd C (graphState G), φ⟫_ℂ := by
  conv_rhs => rw [← (graphBasis G).sum_repr φ]
  rw [inner_sum]
  rw [Finset.sum_eq_single C]
  · rw [graphBasis_apply, inner_smul_right,
      orthonormal_iff_ite.mp (orthonormal_pauliZProd_graphState G) C C]
    simp
  · intro D _ hDC
    rw [graphBasis_apply, inner_smul_right,
      orthonormal_iff_ite.mp (orthonormal_pauliZProd_graphState G) C D]
    simp [hDC.symm]
  · intro hC
    exact absurd (Finset.mem_univ C) hC

/-- Section 2 (line 119): $S = \langle s_1, \dots, s_n \rangle$ stabilizes a **unique** state up
to complex scalar multiple: any $\varphi \in \mathrm{QubitSpace}(n)$ fixed by $s_1, \dots, s_n$
satisfies $\varphi = \langle \psi_G, \varphi \rangle_{\mathbb{C}} |\psi_G\rangle$. -/
theorem eq_smul_graphState_of_forall_stabGen {n : ℕ} (G : SimpleGraph (Fin n))
    {φ : QubitSpace n} (hφ : ∀ i : Fin n, stabGen G i φ = φ) :
    φ = ⟪graphState G, φ⟫_ℂ • graphState G := by
  conv_lhs => rw [← (graphBasis G).sum_repr φ]
  rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
  · simp [graphBasis_repr_apply]
  · intro C _ hC0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hC0
    have hCi : C i = 1 := by
      rcases zmod2_cases (C i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    have horth : ⟪pauliZProd C (graphState G), φ⟫_ℂ = 0 := by
      have hneg : ⟪pauliZProd C (graphState G), φ⟫_ℂ = -⟪pauliZProd C (graphState G), φ⟫_ℂ := by
        calc ⟪pauliZProd C (graphState G), φ⟫_ℂ
            = ⟪pauliZProd C (graphState G), stabElem G (Pi.single i 1) φ⟫_ℂ := by
              rw [stabElem_single, hφ i]
          _ = ⟪stabElem G (Pi.single i 1) (pauliZProd C (graphState G)), φ⟫_ℂ :=
              (isSymmetric_stabElem G (Pi.single i 1) _ _).symm
          _ = -⟪pauliZProd C (graphState G), φ⟫_ℂ := by
              rw [stabElem_pauliZProd_graphState]
              simp [dotProduct_single, hCi]
      have h2 : (2 : ℂ) * ⟪pauliZProd C (graphState G), φ⟫_ℂ = 0 := by
        calc (2 : ℂ) * ⟪pauliZProd C (graphState G), φ⟫_ℂ
            = ⟪pauliZProd C (graphState G), φ⟫_ℂ +
                ⟪pauliZProd C (graphState G), φ⟫_ℂ := two_mul _
          _ = 0 := by conv_lhs => arg 2; rw [hneg]
                      exact add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    simp [graphBasis_repr_apply, horth]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-! ### 3. Classical Error Reduction on $|\psi_G\rangle$ and Cross et al. Theorem 3 -/

private lemma norm_pauliPhase_eq_one (c : ZMod 4) : ‖pauliPhase c‖ = 1 := by
  rw [pauliPhase_def, norm_pow, Complex.norm_I, one_pow]

/-- Action of any Pauli error $g \in \mathcal{G}_n$ on $|\psi_G\rangle$ reduces modulo a unit
phase $\xi \in \mathbb{C}$ ($|\xi| = 1$) to $Z^{\mathrm{Cl}_S(g)} |\psi_G\rangle$ (Section 2,
lines 125–126). -/
theorem pauliOp_graphState_eq_smul_classicalMap {n : ℕ} (G : SimpleGraph (Fin n))
    (g : pauliQubitGroup n) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
      pauliOp g (graphState G) = ξ • pauliZProd (classicalMap G g) (graphState G) := by
  let φ : QubitSpace n := pauliZProd (classicalMap G g) (pauliOp g (graphState G))
  have hstab : ∀ i : Fin n, stabGen G i φ = φ := by
    intro i
    rw [← stabElem_single]
    have h1 := pauliZProd_mul_stabElem G (classicalMap G g) (Pi.single i 1)
    have h2 := pauliOp_mul_stabElem G g (Pi.single i 1)
    have happ1 := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
      f (pauliOp g (graphState G))) h1
    have happ2 := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ f (graphState G)) h2
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, stabElem_graphState] at happ1 happ2
    have hinv : stabElem G (Pi.single i 1) φ =
        (zmodSign (classicalMap G g ⬝ᵥ Pi.single i 1) : ℂ) •
          pauliZProd (classicalMap G g)
            (stabElem G (Pi.single i 1) (pauliOp g (graphState G))) := by
      calc stabElem G (Pi.single i 1) φ
          = (zmodSign (classicalMap G g ⬝ᵥ Pi.single i 1) : ℂ) •
              ((zmodSign (classicalMap G g ⬝ᵥ Pi.single i 1) : ℂ) •
                stabElem G (Pi.single i 1) φ) := by
            rw [smul_smul, ← Complex.ofReal_mul, zmodSign_mul_self, Complex.ofReal_one, one_smul]
        _ = _ := by rw [← happ1]
    have hinv2 : stabElem G (Pi.single i 1) (pauliOp g (graphState G)) =
        (zmodSign (classicalMap G g ⬝ᵥ Pi.single i 1) : ℂ) • pauliOp g (graphState G) := by
      calc stabElem G (Pi.single i 1) (pauliOp g (graphState G))
          = (zmodSign (classicalMap G g ⬝ᵥ Pi.single i 1) : ℂ) •
              ((zmodSign (classicalMap G g ⬝ᵥ Pi.single i 1) : ℂ) •
                stabElem G (Pi.single i 1) (pauliOp g (graphState G))) := by
            rw [smul_smul, ← Complex.ofReal_mul, zmodSign_mul_self, Complex.ofReal_one, one_smul]
        _ = _ := by rw [← happ2]
    rw [hinv, hinv2, map_smul, smul_smul, ← Complex.ofReal_mul, zmodSign_mul_self,
      Complex.ofReal_one, one_smul]
  have hφ := eq_smul_graphState_of_forall_stabGen G hstab
  refine ⟨⟪graphState G, φ⟫_ℂ, ?_, ?_⟩
  · have hnorm_g : ‖pauliOp g (graphState G)‖ = 1 := by
      obtain ⟨c, hc⟩ := pauliOp_eq_phase_smul_zProd_mul_xProd g
      rw [hc, LinearMap.smul_apply, norm_smul, norm_pauliPhase_eq_one, one_mul,
        mul_apply_eq_comp, norm_pauliZProd_eq, norm_pauliXProd_eq, norm_graphState]
    have hnorm_φ : ‖φ‖ = 1 := by
      rw [norm_pauliZProd_eq, hnorm_g]
    rw [hφ, norm_smul, norm_graphState, mul_one] at hnorm_φ
    exact hnorm_φ
  · have happ := congr_arg (pauliZProd (classicalMap G g)) hφ
    rw [← LinearMap.comp_apply, pauliZProd_comp_self, LinearMap.id_apply, map_smul] at happ
    exact happ

/-- Quantum Knill–Laflamme error-detection condition for a CWS code on a Pauli error set
$\mathcal{E} \subseteq \mathcal{G}_n$: for every $E \in \mathcal{E}$, there exists a scalar
$\lambda_E \in \mathbb{C}$ such that
$\langle W_i \psi | E | W_j \psi \rangle = \lambda_E \delta_{ij}$ for all $i, j \in
\mathrm{Fin}\,K$. -/
def IsDetectableErrorSet {n K : ℕ} (code : StandardCWSCode n K)
    (E : Set (pauliQubitGroup n)) : Prop :=
  ∀ e ∈ E, ∃ c : ℂ, ∀ i j : Fin K,
    ⟪codewordState code i, pauliOp e (codewordState code j)⟫_ℂ = if i = j then c else 0

/-- Cross et al. Theorem 3 (Section 2, lines 128–129): for a standard-form CWS code with pairwise
distinct classical codewords $C_1, \dots, C_K$, the quantum code detects errors in $\mathcal{E}$
if and only if (1) the classical code $\{C_j\}$ detects every nonzero classical error
$\mathrm{Cl}_S(E)$ ($C_j + \mathrm{Cl}_S(E) \neq C_i$ for all $i \neq j$), and (2) every $E \in
\mathcal{E}$ with $\mathrm{Cl}_S(E) = 0$ commutes with all codeword operators $Z^{C_j}$. -/
theorem isDetectableErrorSet_iff_classical {n K : ℕ} (code : StandardCWSCode n K)
    (hinj : Function.Injective code.codeword) (E : Set (pauliQubitGroup n)) :
    IsDetectableErrorSet code E ↔
      ∀ e ∈ E,
        (∀ i j : Fin K, i ≠ j → code.codeword i ≠ code.codeword j + classicalMap code.graph e) ∧
        (classicalMap code.graph e = 0 →
          ∀ j : Fin K, Commute (pauliZProd (code.codeword j)) (pauliOp e)) := by
  have hcomm_z : ∀ (C : Fin n → ZMod 2) (e : pauliQubitGroup n),
      pauliOp e * pauliZProd C =
        (zmodSign (C ⬝ᵥ pauliXVec e) : ℂ) • (pauliZProd C * pauliOp e) := by
    intro C e
    rw [← pauliOp_pauliZProdPauli C, pauliOp_mul_comm_sign]
    simp [dotProduct_comm (pauliXVec e) C]
  have hmat_elem : ∀ (e : pauliQubitGroup n), ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ i j : Fin K,
      ⟪codewordState code i, pauliOp e (codewordState code j)⟫_ℂ =
        if code.codeword i = code.codeword j + classicalMap code.graph e then
          ξ * (zmodSign (code.codeword j ⬝ᵥ pauliXVec e) : ℂ)
        else 0 := by
    intro e
    obtain ⟨ξ, hξ, he_psi⟩ := pauliOp_graphState_eq_smul_classicalMap code.graph e
    refine ⟨ξ, hξ, fun i j ↦ ?_⟩
    rw [codewordState_def, codewordState_def, codewordOp_def, codewordOp_def]
    have he_cj := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
      f (graphState code.graph)) (hcomm_z (code.codeword j) e)
    simp only [mul_apply_eq_comp, LinearMap.smul_apply] at he_cj
    rw [he_cj, he_psi, map_smul, smul_smul, ← LinearMap.comp_apply, ← pauliZProd_add,
      inner_smul_right]
    have horth := orthonormal_iff_ite.mp (orthonormal_pauliZProd_graphState code.graph)
      (code.codeword i) (code.codeword j + classicalMap code.graph e)
    rw [horth]
    by_cases hceq : code.codeword i = code.codeword j + classicalMap code.graph e
    · simp [hceq, mul_comm]
    · simp [hceq]
  constructor
  · intro hdet e he
    obtain ⟨c, hc⟩ := hdet e he
    obtain ⟨ξ, hξ, hme⟩ := hmat_elem e
    have hξ0 : ξ ≠ 0 := by intro h0; rw [h0, norm_zero] at hξ; norm_num at hξ
    refine ⟨fun i j hij hcol ↦ ?_, fun hcl0 j ↦ ?_⟩
    · have hval := hc i j
      simp only [hij, ↓reduceIte, hme i j, hcol] at hval
      have hz0 : (zmodSign (code.codeword j ⬝ᵥ pauliXVec e) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (zmodSign_ne_zero _)
      exact mul_ne_zero hξ0 hz0 hval
    · have hc0 := hc code.zeroIdx code.zeroIdx
      simp only [↓reduceIte, hme, hcl0, code.codeword_zeroIdx, zero_add, zero_dotProduct,
        zmodSign_zero, Complex.ofReal_one, mul_one] at hc0
      have hcj := hc j j
      simp only [↓reduceIte, hme, hcl0, add_zero, ← hc0] at hcj
      have hsign1 : (zmodSign (code.codeword j ⬝ᵥ pauliXVec e) : ℂ) = 1 :=
        mul_left_cancel₀ hξ0 (by simpa using hcj)
      have hdot0 : code.codeword j ⬝ᵥ pauliXVec e = 0 := by
        rcases zmod2_cases (code.codeword j ⬝ᵥ pauliXVec e) with h0 | h1
        · exact h0
        · rw [h1, zmodSign_one] at hsign1
          norm_num at hsign1
      change pauliZProd (code.codeword j) * pauliOp e = pauliOp e * pauliZProd (code.codeword j)
      rw [hcomm_z, hdot0, zmodSign_zero, Complex.ofReal_one, one_smul]
  · intro hcond e he
    obtain ⟨hdiff, hzero_comm⟩ := hcond e he
    obtain ⟨ξ, _, hme⟩ := hmat_elem e
    by_cases hcl : classicalMap code.graph e = 0
    · refine ⟨ξ, fun i j ↦ ?_⟩
      rw [hme i j, hcl, add_zero]
      by_cases hij : i = j
      · subst hij
        have hcomm := hzero_comm hcl i
        have hdot0 : code.codeword i ⬝ᵥ pauliXVec e = 0 := by
          have hcomm_p : Commute (pauliZProdPauli (code.codeword i)) e := by
            rw [← commute_pauliOp_iff, pauliOp_pauliZProdPauli]
            exact hcomm
          have := (commute_pauliQubitGroup_iff (pauliZProdPauli (code.codeword i)) e).mp hcomm_p
          simpa [dotProduct_comm (pauliXVec e)] using this
        simp [hdot0]
      · have hne : code.codeword i ≠ code.codeword j := hinj.ne hij
        simp [hij, hne]
    · refine ⟨0, fun i j ↦ ?_⟩
      rw [hme i j]
      by_cases hij : i = j
      · subst hij
        have hne : code.codeword i ≠ code.codeword i + classicalMap code.graph e := by
          intro h
          apply hcl
          have hsub := congr_arg (fun v ↦ v - code.codeword i) h
          simpa using hsub.symm
        simp [hne]
      · simp [hij, hdiff i j hij]

end Papers.arxiv_1206_1566
