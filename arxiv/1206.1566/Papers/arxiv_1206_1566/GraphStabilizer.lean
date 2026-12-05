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

public import Papers.arxiv_1206_1566.CodewordStabilized

import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Graph Stabilizer Group Laws and Symplectic Pauli Commutation

This module establishes the operator decomposition of the $n$-qubit Pauli group $\mathcal{G}_n$,
the elementary abelian $2$-group laws of the standard-form graph stabilizer generators
$s_i = X_i Z^{r_i}$ and stabilizer words $\mathcal{S}^V$, and the binary orthogonality criterion
governing commutation of $\mathcal{S}^O$ with arbitrary Pauli errors via $\mathrm{Cl}_S(E)$ from
Sections 2 and 3 of Douglas F. G. Santiago, Renato Portugal, and Nolmar Melo, *"Non-Pauli
Observables for CWS Codes"* (`arXiv:1206.1566v1`).

## Main declarations

- `Papers.arxiv_1206_1566.pauliOp_pauliXProdPauli`,
  `Papers.arxiv_1206_1566.pauliOp_pauliZProdPauli`,
  `Papers.arxiv_1206_1566.pauliOp_eq_phase_smul_zProd_mul_xProd`,
  `Papers.arxiv_1206_1566.pauliOp_mul_comm_sign`,
  `Papers.arxiv_1206_1566.pauliOp_mul_of_not_commute`: canonical $Z^V X^U$ operator decomposition
  and $\pm 1$ commutation/anticommutation dichotomy in $\mathcal{G}_n$.
- `Papers.arxiv_1206_1566.commute_stabGenPauli`, `Papers.arxiv_1206_1566.stabGenPauli_sq`,
  `Papers.arxiv_1206_1566.stabElemPauli_add`, `Papers.arxiv_1206_1566.stabElem_add`,
  `Papers.arxiv_1206_1566.stabElem_sq`, `Papers.arxiv_1206_1566.mem_stabSubgroup_iff`,
  `Papers.arxiv_1206_1566.isSymmetric_stabElem`: group homomorphism $V \mapsto \mathcal{S}^V$,
  involution, Hermiticity, and $S = \{\mathcal{S}^V \mid V \in \mathbb{F}_2^n\}$.
- `Papers.arxiv_1206_1566.pauliOp_mul_stabElem`,
  `Papers.arxiv_1206_1566.commute_stabElemPauli_iff`,
  `Papers.arxiv_1206_1566.commute_pauliOp_stabElem_iff`,
  `Papers.arxiv_1206_1566.pauliZProd_mul_stabElem`: commutation laws
  $E \mathcal{S}^O = (-1)^{\langle \mathrm{Cl}_S(E), O \rangle} \mathcal{S}^O E$ and
  $Z^C \mathcal{S}^O = (-1)^{\langle C, O \rangle} \mathcal{S}^O Z^C$.

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 2, lines 118–140 ($S = \langle s_1, \dots, s_n \rangle$, $s_i = X_i Z^{r_i}$,
    $\mathcal{S}^V = s_1^{v_1} \cdots s_n^{v_n}$): `commute_stabGenPauli`, `stabElem_add`,
    `stabElem_sq`, `mem_stabSubgroup_iff`, `isSymmetric_stabElem`.
  - Section 3, Eq. on line 386 and lines 390–391: `pauliZProd_mul_stabElem`,
    `pauliOp_mul_stabElem`, `commute_stabElemPauli_iff`.

## Formalization Notes

None in the stabilizer group and commutation identities.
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

/-! ### 1. Pauli Group Operator Bridge and Symplectic Commutation -/

/-- `pauliOp` sends `pauliZProdPauli v` to the multi-qubit $Z^v$ operator `pauliZProd v`. -/
@[simp]
theorem pauliOp_pauliZProdPauli {n : ℕ} (v : Fin n → ZMod 2) :
    pauliOp (pauliZProdPauli v) = pauliZProd v := by
  ext ψ a
  rw [pauliOp_def, pauliZProdPauli_def, pauliZProd_apply]
  change (pauliNMat 0 (fun _ ↦ false) (fun i ↦ decide (v i ≠ 0)) *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
  · rw [pauliNMat_def, pauliPhase_zero, one_mul, Complex.ofReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases zmod2_cases (v i) with hvi | hvi <;> cases a i <;> simp [hvi, finTwoEquiv]
  · intro b _ hba
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hba.symm
    rw [pauliNMat_def, pauliPhase_zero, one_mul]
    have hzero :
        pauliBitMat false (decide (v i ≠ 0)) (finTwoEquiv.symm (a i))
          (finTwoEquiv.symm (b i)) = 0 := by
      rcases zmod2_cases (v i) with hvi | hvi <;>
        cases hai : a i <;> cases hbi : b i <;> simp_all [finTwoEquiv]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- `pauliOp` sends `pauliXProdPauli u` to the multi-qubit $X^u$ operator `pauliXProd u`. -/
@[simp]
theorem pauliOp_pauliXProdPauli {n : ℕ} (u : Fin n → ZMod 2) :
    pauliOp (pauliXProdPauli u) = pauliXProd u := by
  ext ψ a
  rw [pauliOp_def, pauliXProdPauli_def, pauliXProd_apply]
  change (pauliNMat 0 (fun i ↦ decide (u i ≠ 0)) (fun _ ↦ false) *ᵥ ψ.ofLp) a = _
  let target : Fin n → Bool := fun i ↦ if u i ≠ 0 then !a i else a i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single target]
  · rw [pauliNMat_def, pauliPhase_zero, one_mul]
    have h1 : (∏ i : Fin n,
        pauliBitMat (decide (u i ≠ 0)) false (finTwoEquiv.symm (a i))
          (finTwoEquiv.symm (target i))) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rcases zmod2_cases (u i) with hui | hui <;> cases hai : a i <;>
        simp [target, hui, hai, finTwoEquiv, pauliXMatC_def]
    rw [h1, one_mul]
  · intro b _ hbt
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hbt
    rw [pauliNMat_def, pauliPhase_zero, one_mul]
    have hzero :
        pauliBitMat (decide (u i ≠ 0)) false (finTwoEquiv.symm (a i))
          (finTwoEquiv.symm (b i)) = 0 := by
      rcases zmod2_cases (u i) with hui | hui <;>
        cases hai : a i <;> cases hbi : b i <;> simp_all [target, finTwoEquiv]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_mul]
  · intro ht
    exact absurd (Finset.mem_univ target) ht

private lemma pauliOp_central_phase {n : ℕ} (c : ZMod 4) :
    pauliOp ⟨pauliNUnitary c (fun _ : Fin n ↦ false) (fun _ ↦ false),
      pauliNUnitary_mem_pauliQubitGroup c _ _⟩ =
      pauliPhase c • (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
  ext ψ a
  rw [pauliOp_def]
  change (pauliNMat c (fun _ ↦ false) (fun _ ↦ false) *ᵥ ψ.ofLp) a = pauliPhase c * ψ.ofLp a
  have hmat : pauliNMat (n := n) c (fun _ ↦ false) (fun _ ↦ false) = pauliPhase c • 1 := by
    ext x y
    rw [pauliNMat_def, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have h0 := congr_arg (fun M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ ↦ M x y)
      (pauliNMat_zero_false_false (n := n))
    rw [pauliNMat_def, pauliPhase_zero, one_mul, Matrix.one_apply] at h0
    rw [h0]
  rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- Every element $g \in \mathcal{G}_n$ acts on `QubitSpace n` as $i^c Z^{V(g)} X^{U(g)}$ for a
fourth-root-of-unity phase $i^c$. -/
theorem pauliOp_eq_phase_smul_zProd_mul_xProd {n : ℕ} (g : pauliQubitGroup n) :
    ∃ c : ZMod 4,
      pauliOp g = pauliPhase c • (pauliZProd (pauliZVec g) * pauliXProd (pauliXVec g)) := by
  obtain ⟨k, x, z, hg⟩ := mem_pauliQubitGroup_iff.mp g.2
  have hg_eq : g = ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ :=
    Subtype.ext hg
  subst hg_eq
  let c : ZMod 4 := k - ∑ i : Fin n, pauliMulPhase false (z i) (x i) false
  refine ⟨c, ?_⟩
  have hVz : (fun i ↦ decide (pauliZVec ⟨pauliNUnitary k x z,
      pauliNUnitary_mem_pauliQubitGroup k x z⟩ i ≠ 0)) = z := by
    ext i; simp
  have hUx : (fun i ↦ decide (pauliXVec ⟨pauliNUnitary k x z,
      pauliNUnitary_mem_pauliQubitGroup k x z⟩ i ≠ 0)) = x := by
    ext i; simp
  have hdecomp :
      (⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ : pauliQubitGroup n) =
        ⟨pauliNUnitary c (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup c _ _⟩ *
          (pauliZProdPauli (pauliZVec ⟨pauliNUnitary k x z,
              pauliNUnitary_mem_pauliQubitGroup k x z⟩) *
            pauliXProdPauli (pauliXVec ⟨pauliNUnitary k x z,
              pauliNUnitary_mem_pauliQubitGroup k x z⟩)) := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, pauliZProdPauli_def, pauliXProdPauli_def, hVz, hUx,
      pauliNUnitary_mul]
    congr 1
    · simp [c]
    · ext i; simp
    · ext i; simp
  calc pauliOp ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩
      = pauliOp ⟨pauliNUnitary c (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup c _ _⟩ *
          (pauliOp (pauliZProdPauli _) * pauliOp (pauliXProdPauli _)) := by
        conv_lhs => rw [hdecomp]
        rw [pauliOp_mul, pauliOp_mul]
    _ = pauliPhase c • (pauliZProd _ * pauliXProd _) := by
        rw [pauliOp_central_phase, pauliOp_pauliZProdPauli, pauliOp_pauliXProdPauli,
          smul_mul_assoc, one_mul]

/-- Commutation law between `pauliXProd v` and `pauliZProd w` expressed via `zmodSign (v ⬝ᵥ w)`. -/
theorem pauliXProd_mul_pauliZProd {n : ℕ} (v w : Fin n → ZMod 2) :
    pauliXProd v * pauliZProd w =
      (zmodSign (v ⬝ᵥ w) : ℂ) • (pauliZProd w * pauliXProd v) := by
  change pauliXProd v ∘ₗ pauliZProd w =
    (zmodSign (v ⬝ᵥ w) : ℂ) • (pauliZProd w ∘ₗ pauliXProd v)
  rw [pauliXProd_comp_pauliZProd]
  congr 1
  rcases zmod2_cases (v ⬝ᵥ w) with hdot | hdot
  · have heven :
        Even (QuantumCoding.CSSCode.support v ∩ QuantumCoding.CSSCode.support w).card :=
      (QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter v w).mp hdot
    rw [hdot, zmodSign_zero, Complex.ofReal_one, Even.neg_one_pow heven]
  · have hne : v ⬝ᵥ w ≠ 0 := by rw [hdot]; decide
    have hnot_even :
        ¬ Even (QuantumCoding.CSSCode.support v ∩ QuantumCoding.CSSCode.support w).card := by
      rwa [← QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter]
    have hodd :
        Odd (QuantumCoding.CSSCode.support v ∩ QuantumCoding.CSSCode.support w).card :=
      Nat.not_even_iff_odd.mp hnot_even
    rw [hdot, zmodSign_one, Complex.ofReal_neg, Complex.ofReal_one, Odd.neg_one_pow hodd]

/-- Reversed commutation law for $Z^w$ and $X^v$. -/
theorem pauliZProd_mul_pauliXProd {n : ℕ} (w v : Fin n → ZMod 2) :
    pauliZProd w * pauliXProd v =
      (zmodSign (w ⬝ᵥ v) : ℂ) • (pauliXProd v * pauliZProd w) := by
  rw [pauliXProd_mul_pauliZProd v w, smul_smul, ← Complex.ofReal_mul, dotProduct_comm w v,
    zmodSign_mul_self, Complex.ofReal_one, one_smul]

/-- Symplectic commutation identity for arbitrary $n$-qubit Pauli operators $g_1, g_2 \in
\mathcal{G}_n$:
$g_1 g_2 = (-1)^{\langle U_1, V_2 \rangle + \langle V_1, U_2 \rangle} g_2 g_1$. -/
theorem pauliOp_mul_comm_sign {n : ℕ} (g₁ g₂ : pauliQubitGroup n) :
    pauliOp g₁ * pauliOp g₂ =
      (zmodSign (pauliXVec g₁ ⬝ᵥ pauliZVec g₂ + pauliZVec g₁ ⬝ᵥ pauliXVec g₂) : ℂ) •
        (pauliOp g₂ * pauliOp g₁) := by
  obtain ⟨c₁, hc₁⟩ := pauliOp_eq_phase_smul_zProd_mul_xProd g₁
  obtain ⟨c₂, hc₂⟩ := pauliOp_eq_phase_smul_zProd_mul_xProd g₂
  rw [hc₁, hc₂]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  have hmid₁ :
      pauliZProd (pauliZVec g₁) * (pauliXProd (pauliXVec g₁) *
        (pauliZProd (pauliZVec g₂) * pauliXProd (pauliXVec g₂))) =
        (zmodSign (pauliXVec g₁ ⬝ᵥ pauliZVec g₂) : ℂ) •
          ((pauliZProd (pauliZVec g₂) * pauliZProd (pauliZVec g₁)) *
            (pauliXProd (pauliXVec g₂) * pauliXProd (pauliXVec g₁))) := by
    calc pauliZProd (pauliZVec g₁) * (pauliXProd (pauliXVec g₁) *
            (pauliZProd (pauliZVec g₂) * pauliXProd (pauliXVec g₂)))
        = pauliZProd (pauliZVec g₁) *
            ((pauliXProd (pauliXVec g₁) * pauliZProd (pauliZVec g₂)) *
              pauliXProd (pauliXVec g₂)) := by rw [mul_assoc]
      _ = (zmodSign (pauliXVec g₁ ⬝ᵥ pauliZVec g₂) : ℂ) •
            ((pauliZProd (pauliZVec g₁) * pauliZProd (pauliZVec g₂)) *
              (pauliXProd (pauliXVec g₁) * pauliXProd (pauliXVec g₂))) := by
          rw [pauliXProd_mul_pauliZProd, smul_mul_assoc, mul_smul_comm]
          simp only [mul_assoc]
      _ = (zmodSign (pauliXVec g₁ ⬝ᵥ pauliZVec g₂) : ℂ) •
            ((pauliZProd (pauliZVec g₂) * pauliZProd (pauliZVec g₁)) *
              (pauliXProd (pauliXVec g₂) * pauliXProd (pauliXVec g₁))) := by
          rw [(pauliZProd_comm (pauliZVec g₁) (pauliZVec g₂)).eq,
            (pauliXProd_comm (pauliXVec g₁) (pauliXVec g₂)).eq]
  have hmid₂ :
      pauliZProd (pauliZVec g₂) * (pauliXProd (pauliXVec g₂) *
        (pauliZProd (pauliZVec g₁) * pauliXProd (pauliXVec g₁))) =
        (zmodSign (pauliXVec g₂ ⬝ᵥ pauliZVec g₁) : ℂ) •
          ((pauliZProd (pauliZVec g₂) * pauliZProd (pauliZVec g₁)) *
            (pauliXProd (pauliXVec g₂) * pauliXProd (pauliXVec g₁))) := by
    calc pauliZProd (pauliZVec g₂) * (pauliXProd (pauliXVec g₂) *
            (pauliZProd (pauliZVec g₁) * pauliXProd (pauliXVec g₁)))
        = pauliZProd (pauliZVec g₂) *
            ((pauliXProd (pauliXVec g₂) * pauliZProd (pauliZVec g₁)) *
              pauliXProd (pauliXVec g₁)) := by rw [mul_assoc]
      _ = (zmodSign (pauliXVec g₂ ⬝ᵥ pauliZVec g₁) : ℂ) •
            ((pauliZProd (pauliZVec g₂) * pauliZProd (pauliZVec g₁)) *
              (pauliXProd (pauliXVec g₂) * pauliXProd (pauliXVec g₁))) := by
          rw [pauliXProd_mul_pauliZProd, smul_mul_assoc, mul_smul_comm]
          simp only [mul_assoc]
  simp only [mul_assoc] at hmid₁ hmid₂ ⊢
  rw [hmid₁, hmid₂, smul_smul, smul_smul]
  congr 1
  rw [zmodSign_add, dotProduct_comm (pauliZVec g₁) (pauliXVec g₂), Complex.ofReal_mul]
  have hsq : (zmodSign (pauliXVec g₂ ⬝ᵥ pauliZVec g₁) : ℂ) *
      (zmodSign (pauliXVec g₂ ⬝ᵥ pauliZVec g₁) : ℂ) = 1 := by
    exact_mod_cast zmodSign_mul_self (pauliXVec g₂ ⬝ᵥ pauliZVec g₁)
  linear_combination
    -pauliPhase c₂ * pauliPhase c₁ * (zmodSign (pauliXVec g₁ ⬝ᵥ pauliZVec g₂) : ℂ) * hsq

/-- Every pair of $n$-qubit Pauli operators commutes iff
$\langle U_1, V_2 \rangle + \langle V_1, U_2 \rangle = 0$. -/
theorem commute_pauliQubitGroup_iff {n : ℕ} (g₁ g₂ : pauliQubitGroup n) :
    Commute g₁ g₂ ↔ pauliXVec g₁ ⬝ᵥ pauliZVec g₂ + pauliZVec g₁ ⬝ᵥ pauliXVec g₂ = 0 := by
  rw [← commute_pauliOp_iff]
  constructor
  · intro hcomm
    have hsign := pauliOp_mul_comm_sign g₁ g₂
    rw [hcomm.eq] at hsign
    by_contra hne
    have h1 : pauliXVec g₁ ⬝ᵥ pauliZVec g₂ + pauliZVec g₁ ⬝ᵥ pauliXVec g₂ = 1 := by
      rcases zmod2_cases (pauliXVec g₁ ⬝ᵥ pauliZVec g₂ + pauliZVec g₁ ⬝ᵥ pauliXVec g₂) with h0 | h1
      · exact absurd h0 hne
      · exact h1
    rw [h1, zmodSign_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at hsign
    have hprod_unit : pauliOp (g₂ * g₁ * (g₂ * g₁)⁻¹) = 0 := by
      rw [pauliOp_mul, pauliOp_mul]
      have h2 : pauliOp g₂ * pauliOp g₁ = 0 := by
        have hadd : (pauliOp g₂ * pauliOp g₁) + (pauliOp g₂ * pauliOp g₁) = 0 := by
          conv_lhs => arg 1; rw [hsign]
          exact neg_add_cancel _
        have hsmul : (2 : ℂ) • (pauliOp g₂ * pauliOp g₁) = 0 := by
          rwa [two_smul]
        exact (smul_eq_zero.mp hsmul).resolve_left two_ne_zero
      rw [h2, zero_mul]
    rw [mul_inv_cancel, pauliOp_one] at hprod_unit
    have hket := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦
      f (ket fun _ ↦ false)) hprod_unit
    exact ket_ne_zero (fun _ : Fin n ↦ false) hket
  · intro h0
    change pauliOp g₁ * pauliOp g₂ = pauliOp g₂ * pauliOp g₁
    rw [pauliOp_mul_comm_sign, h0, zmodSign_zero, Complex.ofReal_one, one_smul]

/-- If two $n$-qubit Pauli operators do not commute, they anticommute: $G_1 G_2 = - G_2 G_1$. -/
theorem pauliOp_mul_of_not_commute {n : ℕ} {g₁ g₂ : pauliQubitGroup n}
    (h : ¬ Commute (pauliOp g₁) (pauliOp g₂)) :
    pauliOp g₁ * pauliOp g₂ = -(pauliOp g₂ * pauliOp g₁) := by
  have hne : pauliXVec g₁ ⬝ᵥ pauliZVec g₂ + pauliZVec g₁ ⬝ᵥ pauliXVec g₂ ≠ 0 := by
    rwa [commute_pauliOp_iff, commute_pauliQubitGroup_iff] at h
  have h1 : pauliXVec g₁ ⬝ᵥ pauliZVec g₂ + pauliZVec g₁ ⬝ᵥ pauliXVec g₂ = 1 := by
    rcases zmod2_cases (pauliXVec g₁ ⬝ᵥ pauliZVec g₂ + pauliZVec g₁ ⬝ᵥ pauliXVec g₂) with h0 | h1
    · exact absurd h0 hne
    · exact h1
  rw [pauliOp_mul_comm_sign, h1, zmodSign_one, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_smul]

/-! ### 2. Stabilizer Generator and Stabilizer Word Algebra -/

@[simp]
lemma pauliXVec_siteXPauli {n : ℕ} (i : Fin n) :
    pauliXVec (siteXPauli i) = Pi.single i 1 := by
  have hs : siteXPauli i =
      ⟨pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    rw [siteXPauli_def]
    exact Subtype.ext (pauliSiteX_def i)
  ext j
  rw [hs, pauliXVec_mk]
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

@[simp]
lemma pauliZVec_siteXPauli {n : ℕ} (i : Fin n) :
    pauliZVec (siteXPauli i) = 0 := by
  have hs : siteXPauli i =
      ⟨pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    rw [siteXPauli_def]
    exact Subtype.ext (pauliSiteX_def i)
  ext j
  rw [hs, pauliZVec_mk, boolToZMod2_false, Pi.zero_apply]

@[simp]
lemma pauliXVec_stabGenPauli {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    pauliXVec (stabGenPauli G i) = Pi.single i 1 := by
  simp [stabGenPauli_def]

@[simp]
lemma pauliZVec_stabGenPauli {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    pauliZVec (stabGenPauli G i) = graphNeighborVec G i := by
  simp [stabGenPauli_def]

/-- Operator expansion $s_i = X_i Z^{r_i}$ of the $i$-th standard-form stabilizer generator. -/
theorem stabGen_eq_pauliXOp_mul_pauliZProd {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGen G i = pauliXOp i * pauliZProd (graphNeighborVec G i) := by
  rw [stabGen_def, stabGenPauli_def, pauliOp_mul, pauliOp_siteXPauli, pauliOp_pauliZProdPauli]

/-- Since $G$ is loopless ($r_{ii} = 0$), $X_i$ and $Z^{r_i}$ commute, so $s_i = Z^{r_i} X_i$. -/
theorem stabGen_eq_pauliZProd_mul_pauliXOp {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGen G i = pauliZProd (graphNeighborVec G i) * pauliXOp i := by
  rw [stabGen_eq_pauliXOp_mul_pauliZProd, ← pauliXProd_single i, pauliXProd_mul_pauliZProd,
    single_dotProduct, one_mul, graphNeighborVec_apply, graphAdjMatrix_diag, zmodSign_zero,
    Complex.ofReal_one, one_smul]

/-- Every standard-form stabilizer generator $s_i$ squares to the identity operator. -/
@[simp]
theorem stabGen_mul_self {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGen G i * stabGen G i = 1 := by
  calc stabGen G i * stabGen G i
      = (pauliXOp i * pauliZProd (graphNeighborVec G i)) *
          (pauliZProd (graphNeighborVec G i) * pauliXOp i) := by
        conv_lhs => arg 1; rw [stabGen_eq_pauliXOp_mul_pauliZProd]
        conv_lhs => arg 2; rw [stabGen_eq_pauliZProd_mul_pauliXOp]
    _ = pauliXOp i *
          ((pauliZProd (graphNeighborVec G i) * pauliZProd (graphNeighborVec G i)) *
            pauliXOp i) := by simp only [mul_assoc]
    _ = 1 := by
        change pauliXOp i ∘ₗ ((pauliZProd (graphNeighborVec G i) ∘ₗ
          pauliZProd (graphNeighborVec G i)) ∘ₗ pauliXOp i) = LinearMap.id
        rw [pauliZProd_comp_self, LinearMap.id_comp, pauliXOp_comp_self]

@[simp]
theorem stabGen_sq {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGen G i ^ 2 = 1 := by
  rw [sq, stabGen_mul_self]

@[simp]
theorem stabGenPauli_mul_self {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGenPauli G i * stabGenPauli G i = 1 := by
  apply pauliOp_injective
  rw [pauliOp_mul, pauliOp_one, ← stabGen_def, stabGen_mul_self]

@[simp]
theorem stabGenPauli_sq {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabGenPauli G i ^ 2 = 1 := by
  rw [sq, stabGenPauli_mul_self]

/-- All standard-form stabilizer generators $s_i, s_j$ pairwise commute in $\mathcal{G}_n$. -/
theorem commute_stabGenPauli {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Commute (stabGenPauli G i) (stabGenPauli G j) := by
  rw [commute_pauliQubitGroup_iff, pauliXVec_stabGenPauli, pauliZVec_stabGenPauli,
    pauliXVec_stabGenPauli, pauliZVec_stabGenPauli, single_dotProduct, dotProduct_single,
    one_mul, mul_one, graphNeighborVec_apply, graphNeighborVec_apply,
    graphAdjMatrix_symm G j i, zmod2_add_self]

/-- All standard-form stabilizer generator operators $s_i, s_j$ pairwise commute on
`QubitSpace n`. -/
theorem commute_stabGen {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    Commute (stabGen G i) (stabGen G j) := by
  rw [stabGen_def, stabGen_def, commute_pauliOp_iff]
  exact commute_stabGenPauli G i j

private lemma list_prod_pow_zmod2_add {α M : Type*} [Monoid M] (l : List α)
    (f : α → M) (hcomm : ∀ a b, Commute (f a) (f b)) (hsq : ∀ a, f a ^ 2 = 1)
    (V U : α → ZMod 2) :
    (l.map fun a ↦ f a ^ (V a + U a).val).prod =
      (l.map fun a ↦ f a ^ (V a).val).prod * (l.map fun a ↦ f a ^ (U a).val).prod := by
  have hv1 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hpow : f a ^ (V a + U a).val = f a ^ (V a).val * f a ^ (U a).val := by
      rcases zmod2_cases (V a) with hv | hv <;> rcases zmod2_cases (U a) with hu | hu
      · simp [hv, hu]
      · simp [hv, hu]
      · simp [hv, hu]
      · rw [hv, hu, show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, hv1, pow_zero, pow_one,
          ← sq, hsq a]
    have hc : Commute (f a ^ (U a).val) ((tl.map fun b ↦ f b ^ (V b).val).prod) := by
      refine Commute.list_prod_right _ _ ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨b, _, rfl⟩ := hx
      exact (hcomm a b).pow_pow _ _
    simp only [List.map_cons, List.prod_cons, hpow, ih]
    calc (f a ^ (V a).val * f a ^ (U a).val) *
            ((tl.map fun b ↦ f b ^ (V b).val).prod *
              (tl.map fun b ↦ f b ^ (U b).val).prod)
        = f a ^ (V a).val *
            ((f a ^ (U a).val * (tl.map fun b ↦ f b ^ (V b).val).prod) *
              (tl.map fun b ↦ f b ^ (U b).val).prod) := by simp only [mul_assoc]
      _ = (f a ^ (V a).val * (tl.map fun b ↦ f b ^ (V b).val).prod) *
            (f a ^ (U a).val * (tl.map fun b ↦ f b ^ (U b).val).prod) := by
          rw [hc.eq]
          simp only [mul_assoc]

/-- Group homomorphism law $\mathcal{S}^{V + U} = \mathcal{S}^V \mathcal{S}^U$ in
$\mathcal{G}_n$. -/
theorem stabElemPauli_add {n : ℕ} (G : SimpleGraph (Fin n)) (V U : Fin n → ZMod 2) :
    stabElemPauli G (V + U) = stabElemPauli G V * stabElemPauli G U := by
  rw [stabElemPauli_def, stabElemPauli_def, stabElemPauli_def]
  exact list_prod_pow_zmod2_add (List.finRange n) (stabGenPauli G)
    (commute_stabGenPauli G) (stabGenPauli_sq G) V U

/-- Operator multiplication law $\mathcal{S}^{V + U} = \mathcal{S}^V \mathcal{S}^U$ on
`QubitSpace n`. -/
theorem stabElem_add {n : ℕ} (G : SimpleGraph (Fin n)) (V U : Fin n → ZMod 2) :
    stabElem G (V + U) = stabElem G V * stabElem G U := by
  rw [stabElem_def, stabElemPauli_add, pauliOp_mul, ← stabElem_def, ← stabElem_def]

@[simp]
theorem stabElemPauli_mul_self {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    stabElemPauli G V * stabElemPauli G V = 1 := by
  rw [← stabElemPauli_add]
  have h0 : V + V = 0 := by ext i; exact zmod2_add_self (V i)
  rw [h0, stabElemPauli_zero]

@[simp]
theorem stabElemPauli_sq {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    stabElemPauli G V ^ 2 = 1 := by
  rw [sq, stabElemPauli_mul_self]

@[simp]
theorem stabElem_mul_self {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    stabElem G V * stabElem G V = 1 := by
  rw [stabElem_def, ← pauliOp_mul, stabElemPauli_mul_self, pauliOp_one]

@[simp]
theorem stabElem_sq {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    stabElem G V ^ 2 = 1 := by
  rw [sq, stabElem_mul_self]

theorem commute_stabElemPauli {n : ℕ} (G : SimpleGraph (Fin n)) (V U : Fin n → ZMod 2) :
    Commute (stabElemPauli G V) (stabElemPauli G U) := by
  change stabElemPauli G V * stabElemPauli G U = stabElemPauli G U * stabElemPauli G V
  rw [← stabElemPauli_add, add_comm, stabElemPauli_add]

theorem commute_stabElem {n : ℕ} (G : SimpleGraph (Fin n)) (V U : Fin n → ZMod 2) :
    Commute (stabElem G V) (stabElem G U) := by
  rw [stabElem_def, stabElem_def, commute_pauliOp_iff]
  exact commute_stabElemPauli G V U

@[simp]
theorem stabElemPauli_single {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabElemPauli G (Pi.single i 1) = stabGenPauli G i := by
  rw [stabElemPauli_def]
  have hmem : i ∈ List.finRange n := List.mem_finRange i
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  rw [hl, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have hnodup : (l₁ ++ i :: l₂).Nodup := hl ▸ List.nodup_finRange n
  have hi₁ : i ∉ l₁ := fun h ↦
    ((List.nodup_append.mp hnodup).2.2 i h i List.mem_cons_self) rfl
  have hi₂ : i ∉ l₂ := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
  have hp₁ :
      (l₁.map fun j ↦
        stabGenPauli G j ^ ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j).val).prod = 1 := by
    refine List.prod_eq_one fun x hx ↦ ?_
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hji : j ≠ i := fun h ↦ hi₁ (h ▸ hj)
    simp [hji]
  have hp₂ :
      (l₂.map fun j ↦
        stabGenPauli G j ^ ((Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) j).val).prod = 1 := by
    refine List.prod_eq_one fun x hx ↦ ?_
    rw [List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    have hji : j ≠ i := fun h ↦ hi₂ (h ▸ hj)
    simp [hji]
  rw [hp₁, hp₂, one_mul, mul_one, Pi.single_eq_same, ZMod.val_one 2, pow_one]

@[simp]
theorem stabElem_single {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    stabElem G (Pi.single i 1) = stabGen G i := by
  rw [stabElem_def, stabElemPauli_single, stabGen_def]

/-- Exact description of the stabilizer subgroup
$S = \{\mathcal{S}^V \mid V \in \mathbb{F}_2^n\}$. -/
theorem mem_stabSubgroup_iff {n : ℕ} (G : SimpleGraph (Fin n)) (g : pauliQubitGroup n) :
    g ∈ stabSubgroup G ↔ ∃ V : Fin n → ZMod 2, g = stabElemPauli G V := by
  constructor
  · intro hg
    rw [stabSubgroup_def] at hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, (stabElemPauli_single G i).symm⟩
    · exact ⟨0, (stabElemPauli_zero G).symm⟩
    · rintro x y _ _ ⟨V, rfl⟩ ⟨U, rfl⟩
      exact ⟨V + U, (stabElemPauli_add G V U).symm⟩
    · rintro x _ ⟨V, rfl⟩
      exact ⟨V, inv_eq_of_mul_eq_one_right (stabElemPauli_mul_self G V)⟩
  · rintro ⟨V, rfl⟩
    exact stabElemPauli_mem_stabSubgroup G V

@[simp]
lemma pauliXVec_stabElemPauli {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    pauliXVec (stabElemPauli G V) = V := by
  have hsum : V = ∑ i : Fin n, V i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum]
  have hind : ∀ s : Finset (Fin n),
      pauliXVec (stabElemPauli G (∑ i ∈ s, V i • Pi.single i (1 : ZMod 2))) =
        ∑ i ∈ s, V i • Pi.single i (1 : ZMod 2) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, stabElemPauli_add, pauliXVec_mul, ih]
      congr 1
      rcases zmod2_cases (V i) with h0 | h1
      · simp [h0]
      · simp [h1]
  rw [hind Finset.univ, ← hsum]

@[simp]
lemma pauliZVec_stabElemPauli {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    pauliZVec (stabElemPauli G V) = graphAdjMatrix G *ᵥ V := by
  have hsum : V = ∑ i : Fin n, V i • Pi.single i (1 : ZMod 2) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hind : ∀ s : Finset (Fin n),
      pauliZVec (stabElemPauli G (∑ i ∈ s, V i • Pi.single i (1 : ZMod 2))) =
        graphAdjMatrix G *ᵥ (∑ i ∈ s, V i • Pi.single i (1 : ZMod 2)) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert i s his ih =>
      rw [Finset.sum_insert his, stabElemPauli_add, pauliZVec_mul, ih, Matrix.mulVec_add]
      congr 1
      rcases zmod2_cases (V i) with h0 | h1
      · simp [h0]
      · ext j
        simp [h1, Matrix.mulVec, dotProduct, Pi.single_apply, graphAdjMatrix_symm G j i]
  simpa [← hsum] using hind Finset.univ

/-- Every stabilizer operator $\mathcal{S}^V$ is symmetric (Hermitian) on `QubitSpace n`. -/
theorem isSymmetric_stabElem {n : ℕ} (G : SimpleGraph (Fin n)) (V : Fin n → ZMod 2) :
    (stabElem G V).IsSymmetric := by
  have hgen : ∀ i : Fin n, (stabGen G i).IsSymmetric := by
    intro i ψ φ
    calc ⟪stabGen G i ψ, φ⟫_ℂ
        = ⟪pauliXOp i (pauliZProd (graphNeighborVec G i) ψ), φ⟫_ℂ := by
          rw [stabGen_eq_pauliXOp_mul_pauliZProd, mul_apply_eq_comp]
      _ = ⟪ψ, pauliZProd (graphNeighborVec G i) (pauliXOp i φ)⟫_ℂ := by
          rw [isSymmetric_pauliXOp i _ φ, isSymmetric_pauliZProd _ _ _]
      _ = ⟪ψ, stabGen G i φ⟫_ℂ := by
          rw [stabGen_eq_pauliZProd_mul_pauliXOp, mul_apply_eq_comp]
  have hsum : V = ∑ i : Fin n, V i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hind : ∀ s : Finset (Fin n),
      (stabElem G (∑ i ∈ s, V i • Pi.single i (1 : ZMod 2))).IsSymmetric := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      intro ψ φ
      simp
    | insert i s his ih =>
      intro ψ φ
      rw [Finset.sum_insert his, stabElem_add, mul_apply_eq_comp]
      have hterm : (stabElem G (V i • Pi.single i (1 : ZMod 2))).IsSymmetric := by
        rcases zmod2_cases (V i) with h0 | h1
        · intro x y; simp [h0]
        · simpa [h1] using hgen i
      rw [hterm _ φ, ih _ _, ← mul_apply_eq_comp, (commute_stabElem G _ _).eq]
  simpa [← hsum] using hind Finset.univ

/-! ### 3. Commutation of $\mathcal{S}^O$ with General Pauli Operators and Codewords -/

private lemma symp_stabElem_eq_classicalMap_dot {n : ℕ} (G : SimpleGraph (Fin n))
    (g : pauliQubitGroup n) (O : Fin n → ZMod 2) :
    pauliXVec g ⬝ᵥ (graphAdjMatrix G *ᵥ O) + pauliZVec g ⬝ᵥ O = classicalMap G g ⬝ᵥ O := by
  have hsym : pauliXVec g ⬝ᵥ (graphAdjMatrix G *ᵥ O) = (graphAdjMatrix G *ᵥ pauliXVec g) ⬝ᵥ O := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, graphAdjMatrix_transpose]
  rw [hsym, classicalMap_def, add_dotProduct, add_comm]

/-- General commutation law between any $g \in \mathcal{G}_n$ and $\mathcal{S}^O$:
$g \mathcal{S}^O = (-1)^{\langle \mathrm{Cl}_S(g), O \rangle} \mathcal{S}^O g$. -/
theorem pauliOp_mul_stabElem {n : ℕ} (G : SimpleGraph (Fin n))
    (g : pauliQubitGroup n) (O : Fin n → ZMod 2) :
    pauliOp g * stabElem G O =
      (zmodSign (classicalMap G g ⬝ᵥ O) : ℂ) • (stabElem G O * pauliOp g) := by
  rw [stabElem_def, pauliOp_mul_comm_sign, pauliXVec_stabElemPauli, pauliZVec_stabElemPauli,
    symp_stabElem_eq_classicalMap_dot]

/-- Exact binary orthogonality criterion for commutation with $\mathcal{S}^O$:
$\mathcal{S}^O$ commutes with $g \in \mathcal{G}_n$ iff $\langle \mathrm{Cl}_S(g), O \rangle = 0$
(Section 3, lines 390–391). -/
theorem commute_stabElemPauli_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin n → ZMod 2) (g : pauliQubitGroup n) :
    Commute (stabElemPauli G O) g ↔ classicalMap G g ⬝ᵥ O = 0 := by
  rw [Commute.symm_iff, commute_pauliQubitGroup_iff, pauliXVec_stabElemPauli,
    pauliZVec_stabElemPauli, symp_stabElem_eq_classicalMap_dot]

/-- Operator-level commutation criterion: `Commute (pauliOp g) (stabElem G O)` iff
`classicalMap G g ⬝ᵥ O = 0`. -/
theorem commute_pauliOp_stabElem_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (g : pauliQubitGroup n) (O : Fin n → ZMod 2) :
    Commute (pauliOp g) (stabElem G O) ↔ classicalMap G g ⬝ᵥ O = 0 := by
  rw [stabElem_def, commute_pauliOp_iff, Commute.symm_iff, commute_stabElemPauli_iff]

/-- Equation on line 386 of the source paper:
$Z^C \mathcal{S}^O = (-1)^{\langle C, O \rangle} \mathcal{S}^O Z^C$. -/
theorem pauliZProd_mul_stabElem {n : ℕ} (G : SimpleGraph (Fin n)) (C O : Fin n → ZMod 2) :
    pauliZProd C * stabElem G O =
      (zmodSign (C ⬝ᵥ O) : ℂ) • (stabElem G O * pauliZProd C) := by
  rw [← pauliOp_pauliZProdPauli C, pauliOp_mul_stabElem, classicalMap_pauliZProdPauli]

theorem commute_pauliZProd_stabElem_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (C O : Fin n → ZMod 2) :
    Commute (pauliZProd C) (stabElem G O) ↔ C ⬝ᵥ O = 0 := by
  rw [← pauliOp_pauliZProdPauli C, commute_pauliOp_stabElem_iff, classicalMap_pauliZProdPauli]

end Papers.arxiv_1206_1566
