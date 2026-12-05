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

public import Papers.arxiv_1206_1566.TypeFourObservable

/-!
# Pauli and Type-4 Decoding Observables for Standard-Form CWS Codes

This module formalizes the Pauli decoding observables in $N_S(W)$, the matrix-kernel
characterizations of $N_S(W)$ and $N_S(\mathcal{E}')$, Lemma 1, Proposition 2, Theorem 2, and
Corollary 1
from Sections 2 and 3 of Douglas F. G. Santiago, Renato Portugal, and Nolmar Melo, *"Non-Pauli
Observables for CWS Codes"* (`arXiv:1206.1566v1`).

## Main declarations

- `Papers.arxiv_1206_1566.stabElemPauli_mem_stabCentralizer_codewordPauliSet_iff`,
  `Papers.arxiv_1206_1566.isDecodingObservable_pauliOp_of_mem_stabCentralizer`,
  `Papers.arxiv_1206_1566.errorClassicalMatrix`,
  `Papers.arxiv_1206_1566.equivStabCentralizerKer`: Pauli decoding observables in $N_S(W)$ and
  binary matrix-kernel descriptions of $N_S(W)$ and $N_S(\mathcal{E}')$.
- `Papers.arxiv_1206_1566.pairStabOp_graphState`,
  `Papers.arxiv_1206_1566.commute_pauliOp_stabElem_pauliCommShift`,
  `Papers.arxiv_1206_1566.pairStabOp_mul_pauliOp_of_not_commute`,
  `Papers.arxiv_1206_1566.pairStabOp_mul_pauliOp_chain`: stabilization of $|\psi_G\rangle$ by
  $\mathcal{S}^{(V_1, V_2)}$ and Lemma 1.
- `Papers.arxiv_1206_1566.stabilizesCode_mul_pairStabOp_iff`,
  `Papers.arxiv_1206_1566.isTypeObservable_four_and_stabilizesCode_iff`: Proposition 2.
- `Papers.arxiv_1206_1566.decodingSign`,
  `Papers.arxiv_1206_1566.isDecodingObservable_mul_pairStabOp_iff`,
  `Papers.arxiv_1206_1566.isDecodingObservable_of_mem_stabCentralizer`: Theorem 2 and Corollary 1.

## Source correspondence

- `cws-arxiv.tex` (`arXiv:1206.1566v1`):
  - Section 2, lines 130–135: `stabilizesCode_pauliOp_of_mem_stabCentralizer`,
    `isDecodingObservable_pauliOp_of_mem_stabCentralizer`, `stabElem_pauliOp_codewordState`.
  - Section 3, lines 224–241, Lemma 1: `pairStabOp_graphState`,
    `pairStabOp_mul_pauliOp_of_not_commute`, `pairStabOp_mul_pauliOp_chain`.
  - Section 3, Proposition 2 (`\label{auxPrincipal}`, lines 245–273):
    `stabilizesCode_mul_pairStabOp_iff`, `isTypeObservable_four_and_stabilizesCode_iff`.
  - Section 3, Theorem 2 (`\label{Principal}`, lines 306–355):
    `isDecodingObservable_mul_pairStabOp_iff`.
  - Section 3, Corollary 1 (`\label{corollary1}`, lines 359–366):
    `isDecodingObservable_of_mem_stabCentralizer`.
  - Section 3, lines 384–391: `stabElemPauli_mem_stabCentralizer_codewordPauliSet_iff`,
    `stabElemPauli_mem_stabCentralizer_range_iff`, `equivStabCentralizerKer`.

## Formalization Notes

None in Section 2 or Section 3.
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

private lemma zmod2_vec_add_self {n : ℕ} (V : Fin n → ZMod 2) : V + V = 0 := by
  ext i
  exact zmod2_add_self (V i)

private lemma zmod2_vec_add_cancel_left {n : ℕ} (V U : Fin n → ZMod 2) : V + (V + U) = U := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]

private lemma zmod2_vec_add_cancel_right {n : ℕ} (V U : Fin n → ZMod 2) : (V + U) + U = V := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]

/-! ### 1. Pauli Observables in $N_S(W)$ and Matrix-Kernel Characterizations -/

/-- Reverse operator commutation identity:
$\mathcal{S}^O g = (-1)^{\langle \mathrm{Cl}_S(g), O \rangle} g \mathcal{S}^O$. -/
theorem stabElem_mul_pauliOp {n : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin n → ZMod 2) (g : pauliQubitGroup n) :
    stabElem G O * pauliOp g =
      zmodSign (classicalMap G g ⬝ᵥ O) • (pauliOp g * stabElem G O) := by
  calc stabElem G O * pauliOp g
      = (zmodSign (classicalMap G g ⬝ᵥ O) : ℂ) •
          ((zmodSign (classicalMap G g ⬝ᵥ O) : ℂ) • (stabElem G O * pauliOp g)) := by
        rw [smul_smul, ← Complex.ofReal_mul, zmodSign_mul_self, Complex.ofReal_one, one_smul]
    _ = (zmodSign (classicalMap G g ⬝ᵥ O) : ℂ) • (pauliOp g * stabElem G O) := by
        rw [← pauliOp_mul_stabElem]
    _ = zmodSign (classicalMap G g ⬝ᵥ O) • (pauliOp g * stabElem G O) :=
        Complex.coe_smul _ _

/-- Section 3 (lines 385–388): $\mathcal{S}^O \in N_S(W)$ if and only if $O \in \ker(C)$, i.e.,
$C O = 0$ where $C$ is the codeword matrix of Eq. (6). -/
theorem stabElemPauli_mem_stabCentralizer_codewordPauliSet_iff {n K : ℕ}
    (code : StandardCWSCode n K) (O : Fin n → ZMod 2) :
    stabElemPauli code.graph O ∈ stabCentralizer code.graph (codewordPauliSet code) ↔
      codewordMatrix code *ᵥ O = 0 := by
  simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and,
    codewordPauliSet_def, Set.forall_mem_range, codewordPauli_def, commute_stabElemPauli_iff,
    classicalMap_pauliZProdPauli, funext_iff, codewordMatrix_mulVec_apply, Pi.zero_apply]

/-- Complete elementwise description of $N_S(W)$ via $\ker(C)$. -/
theorem mem_stabCentralizer_codewordPauliSet_iff {n K : ℕ}
    (code : StandardCWSCode n K) (g : pauliQubitGroup n) :
    g ∈ stabCentralizer code.graph (codewordPauliSet code) ↔
      ∃ O : Fin n → ZMod 2, codewordMatrix code *ᵥ O = 0 ∧ g = stabElemPauli code.graph O := by
  constructor
  · intro hg
    have hgS := ((mem_stabCentralizer_iff code.graph _ g).mp hg).1
    obtain ⟨O, rfl⟩ := (mem_stabSubgroup_iff code.graph g).mp hgS
    exact ⟨O, (stabElemPauli_mem_stabCentralizer_codewordPauliSet_iff code O).mp hg, rfl⟩
  · rintro ⟨O, hO, rfl⟩
    exact (stabElemPauli_mem_stabCentralizer_codewordPauliSet_iff code O).mpr hO

/-- Eigenvalue action of a Pauli observable $\mathcal{S}^O$ ($O \in \ker(C)$) on any corrupted
codeword state $E W_j |\psi\rangle$ (Section 2, line 132):
$\mathcal{S}^O (E W_j |\psi\rangle) = (-1)^{\langle \mathrm{Cl}_S(E), O \rangle} E W_j
|\psi\rangle$. -/
theorem stabElem_pauliOp_codewordState {n K : ℕ} (code : StandardCWSCode n K)
    {O : Fin n → ZMod 2} (hO : codewordMatrix code *ᵥ O = 0)
    (e : pauliQubitGroup n) (j : Fin K) :
    stabElem code.graph O (pauliOp e (codewordState code j)) =
      (zmodSign (classicalMap code.graph e ⬝ᵥ O) : ℂ) • pauliOp e (codewordState code j) := by
  have hcj : code.codeword j ⬝ᵥ O = 0 := by
    simpa using congr_fun hO j
  have hstab_cw : stabElem code.graph O (codewordState code j) = codewordState code j := by
    rw [codewordState_def, codewordOp_def, stabElem_pauliZProd_graphState, hcj, zmodSign_zero,
      Complex.ofReal_one, one_smul]
  have happ := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ f (codewordState code j))
    (stabElem_mul_pauliOp code.graph O e)
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, hstab_cw] at happ
  rw [happ, ← Complex.coe_smul]

/-- Every element $g \in N_S(W)$ stabilizes the quantum codespace $\mathcal{C}$. -/
theorem stabilizesCode_pauliOp_of_mem_stabCentralizer {n K : ℕ} (code : StandardCWSCode n K)
    {g : pauliQubitGroup n} (hg : g ∈ stabCentralizer code.graph (codewordPauliSet code)) :
    StabilizesCode code (pauliOp g) := by
  obtain ⟨O, hO, rfl⟩ := (mem_stabCentralizer_codewordPauliSet_iff code g).mp hg
  rw [stabilizesCode_iff_forall_codewordState]
  intro j
  have h1 := stabElem_pauliOp_codewordState code hO 1 j
  simpa [stabElem_def] using h1

/-- Section 2 (lines 130–135): Every Pauli stabilizer element $g \in N_S(W)$ is a decoding
observable for the CWS code on any Pauli error set $\mathcal{E} \subseteq \mathcal{G}_n$. -/
theorem isDecodingObservable_pauliOp_of_mem_stabCentralizer {n K : ℕ}
    (code : StandardCWSCode n K) (E : Set (pauliQubitGroup n))
    {g : pauliQubitGroup n} (hg : g ∈ stabCentralizer code.graph (codewordPauliSet code)) :
    IsDecodingObservable code E (pauliOp g) := by
  obtain ⟨O, hO, rfl⟩ := (mem_stabCentralizer_codewordPauliSet_iff code g).mp hg
  rw [← stabElem_def, isDecodingObservable_iff]
  intro e _
  rcases zmod2_cases (classicalMap code.graph e ⬝ᵥ O) with h0 | h1
  · left
    intro j
    rw [stabElem_pauliOp_codewordState code hO e j, h0, zmodSign_zero, Complex.ofReal_one, one_smul]
  · right
    intro j
    rw [stabElem_pauliOp_codewordState code hO e j, h1, zmodSign_one, Complex.ofReal_neg,
      Complex.ofReal_one, neg_one_smul]

/-- Classical error matrix whose $i$-th row is $\mathrm{Cl}_S(E_i) \in \mathbb{F}_2^n$ for an
indexed Pauli error family $E : \iota \to \mathcal{G}_n$ (Section 3, lines 390–391). -/
noncomputable def errorClassicalMatrix {n : ℕ} {ι : Type*} (G : SimpleGraph (Fin n))
    (e : ι → pauliQubitGroup n) : Matrix ι (Fin n) (ZMod 2) :=
  Matrix.of fun i r ↦ classicalMap G (e i) r

@[simp]
lemma errorClassicalMatrix_mulVec_apply {n : ℕ} {ι : Type*} (G : SimpleGraph (Fin n))
    (e : ι → pauliQubitGroup n) (O : Fin n → ZMod 2) (i : ι) :
    (errorClassicalMatrix G e *ᵥ O) i = classicalMap G (e i) ⬝ᵥ O := by
  rfl

/-- Section 3 (lines 390–391): $\mathcal{S}^O \in N_S(\{E_i\})$ if and only if $O$ lies in the
kernel of `errorClassicalMatrix G e`. -/
theorem stabElemPauli_mem_stabCentralizer_range_iff {n : ℕ} {ι : Type*}
    (G : SimpleGraph (Fin n)) (e : ι → pauliQubitGroup n) (O : Fin n → ZMod 2) :
    stabElemPauli G O ∈ stabCentralizer G (Set.range e) ↔
      errorClassicalMatrix G e *ᵥ O = 0 := by
  simp only [mem_stabCentralizer_iff, stabElemPauli_mem_stabSubgroup, true_and,
    Set.forall_mem_range, commute_stabElemPauli_iff, funext_iff,
    errorClassicalMatrix_mulVec_apply, Pi.zero_apply]

/-- Section 3 (line 391): Explicit bijection between $\ker(\mathrm{errorClassicalMatrix}\,G\,e)$
and $N_S(\{E_i\})$. -/
noncomputable def equivStabCentralizerKer {n : ℕ} {ι : Type*} (G : SimpleGraph (Fin n))
    (e : ι → pauliQubitGroup n) :
    {O : Fin n → ZMod 2 // errorClassicalMatrix G e *ᵥ O = 0} ≃
      stabCentralizer G (Set.range e) where
  toFun O := ⟨stabElemPauli G O.1,
    (stabElemPauli_mem_stabCentralizer_range_iff G e O.1).mpr O.2⟩
  invFun g := ⟨pauliXVec g.1, by
    have hgS := ((mem_stabCentralizer_iff G _ g.1).mp g.2).1
    obtain ⟨O, hO⟩ := (mem_stabSubgroup_iff G g.1).mp hgS
    have hx : pauliXVec g.1 = O := by rw [hO, pauliXVec_stabElemPauli]
    rw [hx, ← stabElemPauli_mem_stabCentralizer_range_iff, ← hO]
    exact g.2⟩
  left_inv O := Subtype.ext (pauliXVec_stabElemPauli G O.1)
  right_inv g := by
    apply Subtype.ext
    dsimp only
    have hgS := ((mem_stabCentralizer_iff G _ g.1).mp g.2).1
    obtain ⟨O, hO⟩ := (mem_stabSubgroup_iff G g.1).mp hgS
    rw [hO, pauliXVec_stabElemPauli]

/-! ### 2. Stabilization by $\mathcal{S}^{(V_1, V_2)}$ and Lemma 1 -/

/-- Section 3 (line 226): For any $V_1, V_2 \in \mathbb{F}_2^n$, $\mathcal{S}^{(V_1, V_2)}$
stabilizes the canonical graph state $|\psi_G\rangle$. -/
@[simp]
theorem pairStabOp_graphState {n : ℕ} (G : SimpleGraph (Fin n)) (V₁ V₂ : Fin n → ZMod 2) :
    pairStabOp G V₁ V₂ (graphState G) = graphState G := by
  rw [pairStabOp_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, one_apply_eq_self,
    stabElem_graphState]
  calc (2⁻¹ : ℝ) • (-graphState G + graphState G + graphState G + graphState G)
      = (2⁻¹ : ℝ) • ((2 : ℝ) • graphState G) := by
        congr 1
        rw [neg_add_cancel, zero_add, ← two_smul ℝ]
    _ = graphState G := by rw [smul_smul]; norm_num

theorem stabElem_mul_pairStabOp_graphState {n : ℕ} (G : SimpleGraph (Fin n))
    (V V₁ V₂ : Fin n → ZMod 2) :
    (stabElem G V * pairStabOp G V₁ V₂) (graphState G) = graphState G := by
  rw [mul_apply_eq_comp, pairStabOp_graphState, stabElem_graphState]

/-- If $g \in \mathcal{G}_n$ commutes with both $\mathcal{S}^{V_1}$ and $\mathcal{S}^{V_2}$, then
$g$ commutes with $\mathcal{S}^{(V_1, V_2)}$. -/
theorem commute_pauliOp_pairStabOp_of_commute_both {n : ℕ} (G : SimpleGraph (Fin n))
    {V₁ V₂ : Fin n → ZMod 2} {g : pauliQubitGroup n}
    (h₁ : Commute (pauliOp g) (stabElem G V₁))
    (h₂ : Commute (pauliOp g) (stabElem G V₂)) :
    Commute (pauliOp g) (pairStabOp G V₁ V₂) := by
  have h₁₂ : Commute (pauliOp g) (stabElem G (V₁ + V₂)) := by
    rw [stabElem_add]
    exact Commute.mul_right h₁ h₂
  change pauliOp g * pairStabOp G V₁ V₂ = pairStabOp G V₁ V₂ * pauliOp g
  rw [pairStabOp_def, mul_smul_comm, smul_mul_assoc]
  congr 1
  simp only [mul_add, add_mul, mul_neg, neg_mul, mul_one, one_mul, h₁.eq, h₂.eq, h₁₂.eq]

/-- Every Pauli operator $g \in \mathcal{G}_n$ commutes with $\mathcal{S}^{F(g)}$ (`pauliCommShift`,
Eq. (4) `\label{commut}`). -/
theorem commute_pauliOp_stabElem_pauliCommShift {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ V₂ : Fin n → ZMod 2) (g : pauliQubitGroup n) :
    Commute (pauliOp g) (stabElem G (pauliCommShift G V₁ V₂ g)) := by
  by_cases h₁ : Commute (pauliOp g) (stabElem G V₁) <;>
    by_cases h₂ : Commute (pauliOp g) (stabElem G V₂)
  · rw [pauliCommShift_of_commute_both G V₁ V₂ h₁ h₂, stabElem_zero]
    exact Commute.one_right _
  · rw [pauliCommShift_of_commute_left G V₁ V₂ h₁ h₂]
    exact h₁
  · rw [pauliCommShift_of_commute_right G V₁ V₂ h₁ h₂]
    exact h₂
  · rw [pauliCommShift_of_not_commute_both G V₁ V₂ h₁ h₂, stabElem_add]
    change pauliOp g * (stabElem G V₁ * stabElem G V₂) =
      (stabElem G V₁ * stabElem G V₂) * pauliOp g
    have ha₁ : pauliOp g * stabElem G V₁ = -(stabElem G V₁ * pauliOp g) := by
      rw [stabElem_def] at h₁ ⊢; exact pauliOp_mul_of_not_commute h₁
    have ha₂ : pauliOp g * stabElem G V₂ = -(stabElem G V₂ * pauliOp g) := by
      rw [stabElem_def] at h₂ ⊢; exact pauliOp_mul_of_not_commute h₂
    calc pauliOp g * (stabElem G V₁ * stabElem G V₂)
        = (pauliOp g * stabElem G V₁) * stabElem G V₂ := (mul_assoc _ _ _).symm
      _ = -(stabElem G V₁ * (pauliOp g * stabElem G V₂)) := by
          rw [ha₁, neg_mul, mul_assoc]
      _ = (stabElem G V₁ * stabElem G V₂) * pauliOp g := by
          rw [ha₂, mul_neg, neg_neg, mul_assoc]

/-- **Lemma 1** (`\label{lema1}`, lines 235–241), primary anticommutation identity: if $g \in
\mathcal{G}_n$ fails to commute with $\mathcal{S}^{V_1}$ or $\mathcal{S}^{V_2}$, then
$\mathcal{S}^{(V_1, V_2)} g = - \mathcal{S}^{F(g)} g \mathcal{S}^{(V_1, V_2)}$. -/
theorem pairStabOp_mul_pauliOp_of_not_commute {n : ℕ} (G : SimpleGraph (Fin n))
    {V₁ V₂ : Fin n → ZMod 2} {g : pauliQubitGroup n}
    (h : ¬ Commute (pauliOp g) (stabElem G V₁) ∨ ¬ Commute (pauliOp g) (stabElem G V₂)) :
    pairStabOp G V₁ V₂ * pauliOp g =
      -(stabElem G (pauliCommShift G V₁ V₂ g) * pauliOp g * pairStabOp G V₁ V₂) := by
  have hcommF : stabElem G (pauliCommShift G V₁ V₂ g) * pauliOp g =
      pauliOp g * stabElem G (pauliCommShift G V₁ V₂ g) :=
    (commute_pauliOp_stabElem_pauliCommShift G V₁ V₂ g).symm.eq
  rw [hcommF, mul_assoc]
  have expand_lhs :
      pairStabOp G V₁ V₂ * pauliOp g =
        (2⁻¹ : ℝ) • (pauliOp g *
          (-1 + zmodSign (classicalMap G g ⬝ᵥ V₁) • stabElem G V₁ +
            zmodSign (classicalMap G g ⬝ᵥ V₂) • stabElem G V₂ +
            zmodSign (classicalMap G g ⬝ᵥ V₁ + classicalMap G g ⬝ᵥ V₂) •
              stabElem G (V₁ + V₂))) := by
    rw [pairStabOp_def, smul_mul_assoc]
    congr 1
    simp only [add_mul, neg_mul, one_mul, stabElem_mul_pauliOp, dotProduct_add, mul_add, mul_neg,
      mul_one, mul_smul_comm]
  rw [expand_lhs]
  by_cases h₁ : Commute (pauliOp g) (stabElem G V₁) <;>
    by_cases h₂ : Commute (pauliOp g) (stabElem G V₂)
  · exact False.elim (h.elim (fun hn ↦ hn h₁) (fun hn ↦ hn h₂))
  · have hd₁ : classicalMap G g ⬝ᵥ V₁ = 0 := (commute_pauliOp_stabElem_iff G g V₁).mp h₁
    have hd₂ : classicalMap G g ⬝ᵥ V₂ = 1 := by
      rcases zmod2_cases (classicalMap G g ⬝ᵥ V₂) with h0 | h1
      · exact absurd ((commute_pauliOp_stabElem_iff G g V₂).mpr h0) h₂
      · exact h1
    rw [pauliCommShift_of_commute_left G V₁ V₂ h₁ h₂, stabElem_mul_pairStabOp_eq,
      zmod2_vec_add_self, stabElem_zero, zmod2_vec_add_cancel_left, mul_smul_comm,
      hd₁, hd₂, zero_add, zmodSign_zero, zmodSign_one]
    simp only [one_smul, neg_one_smul, smul_add, smul_neg, mul_add, mul_neg]
    module
  · have hd₁ : classicalMap G g ⬝ᵥ V₁ = 1 := by
      rcases zmod2_cases (classicalMap G g ⬝ᵥ V₁) with h0 | h1
      · exact absurd ((commute_pauliOp_stabElem_iff G g V₁).mpr h0) h₁
      · exact h1
    have hd₂ : classicalMap G g ⬝ᵥ V₂ = 0 := (commute_pauliOp_stabElem_iff G g V₂).mp h₂
    have hV₂₁₂ : V₂ + (V₁ + V₂) = V₁ := by rw [add_comm V₁ V₂, zmod2_vec_add_cancel_left]
    rw [pauliCommShift_of_commute_right G V₁ V₂ h₁ h₂, stabElem_mul_pairStabOp_eq,
      add_comm V₂ V₁, zmod2_vec_add_self, stabElem_zero, hV₂₁₂, mul_smul_comm,
      hd₁, hd₂, add_zero, zmodSign_zero, zmodSign_one]
    simp only [one_smul, neg_one_smul, smul_add, smul_neg, mul_add, mul_neg]
    module
  · have hd₁ : classicalMap G g ⬝ᵥ V₁ = 1 := by
      rcases zmod2_cases (classicalMap G g ⬝ᵥ V₁) with h0 | h1
      · exact absurd ((commute_pauliOp_stabElem_iff G g V₁).mpr h0) h₁
      · exact h1
    have hd₂ : classicalMap G g ⬝ᵥ V₂ = 1 := by
      rcases zmod2_cases (classicalMap G g ⬝ᵥ V₂) with h0 | h1
      · exact absurd ((commute_pauliOp_stabElem_iff G g V₂).mpr h0) h₂
      · exact h1
    have hc1 : (V₁ + V₂) + V₁ = V₂ := by rw [add_comm V₁ V₂, zmod2_vec_add_cancel_right]
    have hc2 : (V₁ + V₂) + V₂ = V₁ := zmod2_vec_add_cancel_right V₁ V₂
    rw [pauliCommShift_of_not_commute_both G V₁ V₂ h₁ h₂, stabElem_mul_pairStabOp_eq,
      hc1, hc2, zmod2_vec_add_self, stabElem_zero, mul_smul_comm,
      hd₁, hd₂, zmod2_add_self, zmodSign_zero, zmodSign_one]
    simp only [one_smul, neg_one_smul, smul_add, smul_neg, mul_add, mul_neg]
    module

/-- **Lemma 1** (`\label{lema1}`, line 236), full three-equality chain:
$\mathcal{S}^{(V_1, V_2)} G = -\mathcal{S}^{F(G)} G \mathcal{S}^{(V_1, V_2)} =
-G \mathcal{S}^{F(G)} \mathcal{S}^{(V_1, V_2)} =
-G \mathcal{S}^{(V_1, V_2)} \mathcal{S}^{F(G)}$. -/
theorem pairStabOp_mul_pauliOp_chain {n : ℕ} (G : SimpleGraph (Fin n))
    {V₁ V₂ : Fin n → ZMod 2} {g : pauliQubitGroup n}
    (h : ¬ Commute (pauliOp g) (stabElem G V₁) ∨ ¬ Commute (pauliOp g) (stabElem G V₂)) :
    pairStabOp G V₁ V₂ * pauliOp g =
      -(stabElem G (pauliCommShift G V₁ V₂ g) * pauliOp g * pairStabOp G V₁ V₂) ∧
    -(stabElem G (pauliCommShift G V₁ V₂ g) * pauliOp g * pairStabOp G V₁ V₂) =
      -(pauliOp g * stabElem G (pauliCommShift G V₁ V₂ g) * pairStabOp G V₁ V₂) ∧
    -(pauliOp g * stabElem G (pauliCommShift G V₁ V₂ g) * pairStabOp G V₁ V₂) =
      -(pauliOp g * pairStabOp G V₁ V₂ * stabElem G (pauliCommShift G V₁ V₂ g)) := by
  refine ⟨pairStabOp_mul_pauliOp_of_not_commute G h, ?_, ?_⟩
  · rw [(commute_pauliOp_stabElem_pauliCommShift G V₁ V₂ g).symm.eq]
  · simp only [mul_assoc, (commute_stabElem_pairStabOp G _ V₁ V₂).eq]

/-! ### 3. Proposition 2, Theorem 2, Corollary 1 -/

private lemma half_sign_sum_eq_zmodSign_or (a b : ZMod 2) :
    (2⁻¹ : ℝ) * (-1 + zmodSign a + zmodSign b + zmodSign (a + b)) = zmodSign (zmodOr a b) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2_add_self] <;> norm_num

/-- Eigenstate action of $\mathcal{S}^{(V_1, V_2)}$ on the graph basis $Z^C |\psi_G\rangle$:
$\mathcal{S}^{(V_1, V_2)} (Z^C |\psi_G\rangle) =
(-1)^{\langle C, V_1 \rangle \vee \langle C, V_2 \rangle} Z^C |\psi_G\rangle$. -/
theorem pairStabOp_pauliZProd_graphState {n : ℕ} (G : SimpleGraph (Fin n))
    (V₁ V₂ C : Fin n → ZMod 2) :
    pairStabOp G V₁ V₂ (pauliZProd C (graphState G)) =
      (zmodSign (zmodOr (C ⬝ᵥ V₁) (C ⬝ᵥ V₂)) : ℂ) • pauliZProd C (graphState G) := by
  rw [pairStabOp_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, one_apply_eq_self,
    stabElem_pauliZProd_graphState, dotProduct_add]
  have hscalar :
      -pauliZProd C (graphState G) +
          (zmodSign (C ⬝ᵥ V₁) : ℂ) • pauliZProd C (graphState G) +
          (zmodSign (C ⬝ᵥ V₂) : ℂ) • pauliZProd C (graphState G) +
          (zmodSign (C ⬝ᵥ V₁ + C ⬝ᵥ V₂) : ℂ) • pauliZProd C (graphState G) =
        ((-1 + zmodSign (C ⬝ᵥ V₁) + zmodSign (C ⬝ᵥ V₂) +
          zmodSign (C ⬝ᵥ V₁ + C ⬝ᵥ V₂) : ℝ) : ℂ) • pauliZProd C (graphState G) := by
    push_cast
    module
  rw [hscalar, Complex.coe_smul, smul_smul, ← Complex.coe_smul, half_sign_sum_eq_zmodSign_or]

/-- Action of $\mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ on each CWS codeword state
$W_j |\psi\rangle$. -/
theorem stabElem_mul_pairStabOp_codewordState {n K : ℕ} (code : StandardCWSCode n K)
    (V V₁ V₂ : Fin n → ZMod 2) (j : Fin K) :
    (stabElem code.graph V * pairStabOp code.graph V₁ V₂) (codewordState code j) =
      (zmodSign (code.codeword j ⬝ᵥ V + parityTarget code V₁ V₂ j) : ℂ) •
        codewordState code j := by
  rw [codewordState_def, codewordOp_def, mul_apply_eq_comp, pairStabOp_pauliZProd_graphState,
    map_smul, stabElem_pauliZProd_graphState, smul_smul, ← Complex.ofReal_mul, ← zmodSign_add,
    add_comm, parityTarget_apply]

/-- **Proposition 2** (`\label{auxPrincipal}`, lines 245–273), parameterized form: for any
$V_1, V_2, V \in \mathbb{F}_2^n$, $\mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ stabilizes the CWS
codespace if and only if $V$ solves the linear system $C V = p$ (`IsSlrSolution code V₁ V₂ V`). -/
theorem stabilizesCode_mul_pairStabOp_iff {n K : ℕ} (code : StandardCWSCode n K)
    (V₁ V₂ V : Fin n → ZMod 2) :
    StabilizesCode code (stabElem code.graph V * pairStabOp code.graph V₁ V₂) ↔
      IsSlrSolution code V₁ V₂ V := by
  rw [stabilizesCode_iff_forall_codewordState, isSlrSolution_iff]
  refine forall_congr' fun j ↦ ?_
  rw [stabElem_mul_pairStabOp_codewordState, ← parityTarget_apply]
  constructor
  · intro h
    rcases zmod2_cases (code.codeword j ⬝ᵥ V + parityTarget code V₁ V₂ j) with h0 | h1
    · calc code.codeword j ⬝ᵥ V
          = code.codeword j ⬝ᵥ V +
              (parityTarget code V₁ V₂ j + parityTarget code V₁ V₂ j) := by
            rw [zmod2_add_self, add_zero]
        _ = (code.codeword j ⬝ᵥ V + parityTarget code V₁ V₂ j) +
              parityTarget code V₁ V₂ j := (add_assoc _ _ _).symm
        _ = parityTarget code V₁ V₂ j := by rw [h0, zero_add]
    · exfalso
      rw [h1, zmodSign_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h
      have h2 : (2 : ℂ) • codewordState code j = 0 := by
        rw [two_smul]
        conv_lhs => arg 1; rw [← h]
        exact neg_add_cancel _
      exact codewordState_ne_zero code j ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  · intro h
    have h0 : code.codeword j ⬝ᵥ V + parityTarget code V₁ V₂ j = 0 := by
      rw [h, zmod2_add_self]
    rw [h0, zmodSign_zero, Complex.ofReal_one, one_smul]

/-- Negated operator $-\mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ never stabilizes a standard-form
CWS code (Section 3, line 260: $A |\psi\rangle = -\mathcal{S}^V \mathcal{S}^{(V_1, V_2)}
|\psi\rangle = -|\psi\rangle \neq |\psi\rangle$). -/
theorem not_stabilizesCode_neg_mul_pairStabOp {n K : ℕ} (code : StandardCWSCode n K)
    (V₁ V₂ V : Fin n → ZMod 2) :
    ¬ StabilizesCode code (-(stabElem code.graph V * pairStabOp code.graph V₁ V₂)) := by
  intro hstab
  have hpsi := (stabilizesCode_def code _).mp hstab (graphState code.graph)
    (graphState_mem_codespace code)
  rw [LinearMap.neg_apply, stabElem_mul_pairStabOp_graphState] at hpsi
  have h2 : (2 : ℂ) • graphState code.graph = 0 := by
    rw [two_smul]
    conv_lhs => arg 1; rw [← hpsi]
    exact neg_add_cancel _
  exact graphState_ne_zero code.graph ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- **Proposition 2** (`\label{auxPrincipal}`, lines 245–273): A type-4 observable $A$ stabilizes
a standard-form CWS code if and only if $A = \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ for some
$V, V_1, V_2 \in \mathbb{F}_2^n$ with $V_1 \neq 0$, $V_2 \neq 0$, $V_1 \neq V_2$, and
$\langle C_j, V \rangle = \langle C_j, V_1 \rangle \vee \langle C_j, V_2 \rangle$ for all $j$. -/
theorem isTypeObservable_four_and_stabilizesCode_iff {n K : ℕ} (code : StandardCWSCode n K)
    (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    IsTypeObservable code.graph 4 A ∧ StabilizesCode code A ↔
      ∃ V V₁ V₂ : Fin n → ZMod 2,
        V₁ ≠ 0 ∧ V₂ ≠ 0 ∧ V₁ ≠ V₂ ∧
          A = stabElem code.graph V * pairStabOp code.graph V₁ V₂ ∧
          IsSlrSolution code V₁ V₂ V := by
  constructor
  · rintro ⟨htype, hstab⟩
    obtain ⟨V, V₁, V₂, hV₁, hV₂, hV₁₂, rfl | rfl⟩ :=
      (isTypeObservable_four_iff code.graph A).mp htype
    · exact ⟨V, V₁, V₂, hV₁, hV₂, hV₁₂, rfl,
        (stabilizesCode_mul_pairStabOp_iff code V₁ V₂ V).mp hstab⟩
    · exact False.elim (not_stabilizesCode_neg_mul_pairStabOp code V₁ V₂ V hstab)
  · rintro ⟨V, V₁, V₂, hV₁, hV₂, hV₁₂, rfl, hslr⟩
    exact ⟨isTypeObservable_four_mul_pairStabOp code.graph V hV₁ hV₂ hV₁₂,
      (stabilizesCode_mul_pairStabOp_iff code V₁ V₂ V).mpr hslr⟩

/-- Eigenvalue sign $(-1)^{\langle \mathrm{Cl}_S(E), V \rangle +
(\langle \mathrm{Cl}_S(E), V_1 \rangle \vee \langle \mathrm{Cl}_S(E), V_2 \rangle)} \in \{\pm 1\}$
arising when commuting $\mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ past a Pauli error $E$ in Theorem
2. -/
noncomputable def decodingSign {n : ℕ} (G : SimpleGraph (Fin n))
    (V V₁ V₂ : Fin n → ZMod 2) (e : pauliQubitGroup n) : ℝ :=
  zmodSign (classicalMap G e ⬝ᵥ V +
    zmodOr (classicalMap G e ⬝ᵥ V₁) (classicalMap G e ⬝ᵥ V₂))

@[simp]
lemma decodingSign_mul_self {n : ℕ} (G : SimpleGraph (Fin n))
    (V V₁ V₂ : Fin n → ZMod 2) (e : pauliQubitGroup n) :
    decodingSign G V V₁ V₂ e * decodingSign G V V₁ V₂ e = 1 :=
  zmodSign_mul_self _

lemma decodingSign_eq_one_or_neg_one {n : ℕ} (G : SimpleGraph (Fin n))
    (V V₁ V₂ : Fin n → ZMod 2) (e : pauliQubitGroup n) :
    decodingSign G V V₁ V₂ e = 1 ∨ decodingSign G V V₁ V₂ e = -1 := by
  unfold decodingSign
  rcases zmod2_cases (classicalMap G e ⬝ᵥ V +
    zmodOr (classicalMap G e ⬝ᵥ V₁) (classicalMap G e ⬝ᵥ V₂)) with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

/-- Operator commutation law underlying both directions of Theorem 2 (`\label{Principal}`,
lines 313–344):
$(\mathcal{S}^V \mathcal{S}^{(V_1, V_2)}) E =
\mathrm{decodingSign}(E) \, E \, (\mathcal{S}^{V + F(E)} \mathcal{S}^{(V_1, V_2)})$. -/
theorem stabElem_mul_pairStabOp_mul_pauliOp {n : ℕ} (G : SimpleGraph (Fin n))
    (V V₁ V₂ : Fin n → ZMod 2) (e : pauliQubitGroup n) :
    (stabElem G V * pairStabOp G V₁ V₂) * pauliOp e =
      decodingSign G V V₁ V₂ e •
        (pauliOp e * (stabElem G (V + pauliCommShift G V₁ V₂ e) * pairStabOp G V₁ V₂)) := by
  by_cases hboth : Commute (pauliOp e) (stabElem G V₁) ∧ Commute (pauliOp e) (stabElem G V₂)
  · obtain ⟨h₁, h₂⟩ := hboth
    have hd₁ : classicalMap G e ⬝ᵥ V₁ = 0 := (commute_pauliOp_stabElem_iff G e V₁).mp h₁
    have hd₂ : classicalMap G e ⬝ᵥ V₂ = 0 := (commute_pauliOp_stabElem_iff G e V₂).mp h₂
    have hds : decodingSign G V V₁ V₂ e = zmodSign (classicalMap G e ⬝ᵥ V) := by
      simp [decodingSign, hd₁, hd₂]
    rw [pauliCommShift_of_commute_both G V₁ V₂ h₁ h₂, add_zero, hds, mul_assoc,
      (commute_pauliOp_pairStabOp_of_commute_both G h₁ h₂).symm.eq, ← mul_assoc,
      stabElem_mul_pauliOp, smul_mul_assoc, mul_assoc]
  · have hor : ¬ Commute (pauliOp e) (stabElem G V₁) ∨ ¬ Commute (pauliOp e) (stabElem G V₂) :=
      not_and_or.mp hboth
    have hor_one : zmodOr (classicalMap G e ⬝ᵥ V₁) (classicalMap G e ⬝ᵥ V₂) = 1 := by
      rw [zmodOr_eq_one_iff]
      rcases hor with hn₁ | hn₂
      · left
        rcases zmod2_cases (classicalMap G e ⬝ᵥ V₁) with h0 | h1
        · exact absurd ((commute_pauliOp_stabElem_iff G e V₁).mpr h0) hn₁
        · exact h1
      · right
        rcases zmod2_cases (classicalMap G e ⬝ᵥ V₂) with h0 | h1
        · exact absurd ((commute_pauliOp_stabElem_iff G e V₂).mpr h0) hn₂
        · exact h1
    have hds : decodingSign G V V₁ V₂ e = -zmodSign (classicalMap G e ⬝ᵥ V) := by
      simp [decodingSign, hor_one, zmodSign_add]
    have hlem1 := pairStabOp_mul_pauliOp_of_not_commute G hor
    have hcommF := (commute_pauliOp_stabElem_pauliCommShift G V₁ V₂ e).symm.eq
    calc (stabElem G V * pairStabOp G V₁ V₂) * pauliOp e
        = stabElem G V * (pairStabOp G V₁ V₂ * pauliOp e) := mul_assoc _ _ _
      _ = -(stabElem G V *
            ((stabElem G (pauliCommShift G V₁ V₂ e) * pauliOp e) * pairStabOp G V₁ V₂)) := by
          rw [hlem1, mul_neg]
      _ = -(stabElem G V *
            (pauliOp e * (stabElem G (pauliCommShift G V₁ V₂ e) * pairStabOp G V₁ V₂))) := by
          rw [hcommF, mul_assoc (pauliOp e)]
      _ = -((stabElem G V * pauliOp e) *
            (stabElem G (pauliCommShift G V₁ V₂ e) * pairStabOp G V₁ V₂)) := by
          rw [mul_assoc (stabElem G V)]
      _ = decodingSign G V V₁ V₂ e •
            (pauliOp e * (stabElem G (V + pauliCommShift G V₁ V₂ e) * pairStabOp G V₁ V₂)) := by
          rw [stabElem_mul_pauliOp, hds, neg_smul, smul_mul_assoc, neg_inj]
          congr 1
          rw [stabElem_add]
          simp only [mul_assoc]

/-- **Theorem 2** (`\label{Principal}`, lines 306–355): An operator of the form
$A = \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ is a decoding observable for a standard-form CWS code
with respect to a Pauli error set $\mathcal{E} \subseteq \mathcal{G}_n$ if and only if for every
$E \in \mathcal{E}$ there exists a solution $V'$ of $C V' = p$ (`IsSlrSolution code V₁ V₂ V'`)
satisfying $V = V' + F(E)$. -/
theorem isDecodingObservable_mul_pairStabOp_iff {n K : ℕ}
    (code : StandardCWSCode n K) (E : Set (pauliQubitGroup n))
    (V V₁ V₂ : Fin n → ZMod 2) :
    IsDecodingObservable code E (stabElem code.graph V * pairStabOp code.graph V₁ V₂) ↔
      ∀ e ∈ E, ∃ V' : Fin n → ZMod 2,
        IsSlrSolution code V₁ V₂ V' ∧ V = V' + pauliCommShift code.graph V₁ V₂ e := by
  rw [isDecodingObservable_iff]
  refine forall₂_congr fun e _ ↦ ?_
  have hop := stabElem_mul_pairStabOp_mul_pauliOp code.graph V V₁ V₂ e
  have happ : ∀ j : Fin K,
      (stabElem code.graph V * pairStabOp code.graph V₁ V₂) (pauliOp e (codewordState code j)) =
        decodingSign code.graph V V₁ V₂ e •
          pauliOp e ((stabElem code.graph (V + pauliCommShift code.graph V₁ V₂ e) *
            pairStabOp code.graph V₁ V₂) (codewordState code j)) := by
    intro j
    have h := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ f (codewordState code j)) hop
    rw [mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp] at h
    exact h
  constructor
  · intro heig
    have hstab : StabilizesCode code
        (stabElem code.graph (V + pauliCommShift code.graph V₁ V₂ e) *
          pairStabOp code.graph V₁ V₂) := by
      rw [stabilizesCode_iff_forall_codewordState]
      have hinv : ∀ φ ψ : QubitSpace n, pauliOp e φ = pauliOp e ψ → φ = ψ := by
        intro φ ψ h
        have h' := congr_arg (pauliOp e⁻¹) h
        simpa only [← mul_apply_eq_comp, ← pauliOp_mul, inv_mul_cancel, pauliOp_one,
          one_apply_eq_self] using h'
      rcases heig with hpos | hneg
      · have h0 := hpos code.zeroIdx
        rw [happ code.zeroIdx, codewordState_zeroIdx, stabElem_mul_pairStabOp_graphState] at h0
        have hds1 : decodingSign code.graph V V₁ V₂ e = 1 := by
          rcases decodingSign_eq_one_or_neg_one code.graph V V₁ V₂ e with h1 | hm1
          · exact h1
          · exfalso
            rw [hm1, neg_one_smul] at h0
            have h2 := hinv (-graphState code.graph) (graphState code.graph) (by simpa using h0)
            have hzero : (2 : ℂ) • graphState code.graph = 0 := by
              rw [two_smul]; conv_lhs => arg 1; rw [← h2]
              exact neg_add_cancel _
            exact graphState_ne_zero code.graph ((smul_eq_zero.mp hzero).resolve_left two_ne_zero)
        intro j
        have hj := hpos j
        rw [happ j, hds1, one_smul] at hj
        exact hinv _ _ hj
      · have h0 := hneg code.zeroIdx
        rw [happ code.zeroIdx, codewordState_zeroIdx, stabElem_mul_pairStabOp_graphState] at h0
        have hdsm1 : decodingSign code.graph V V₁ V₂ e = -1 := by
          rcases decodingSign_eq_one_or_neg_one code.graph V V₁ V₂ e with h1 | hm1
          · exfalso
            rw [h1, one_smul] at h0
            have h2 := hinv _ (-graphState code.graph) (by simpa using h0)
            have hzero : (2 : ℂ) • graphState code.graph = 0 := by
              rw [two_smul]; conv_lhs => arg 2; rw [h2]
              exact add_neg_cancel _
            exact graphState_ne_zero code.graph ((smul_eq_zero.mp hzero).resolve_left two_ne_zero)
          · exact hm1
        intro j
        have hj := hneg j
        rw [happ j, hdsm1, neg_one_smul, neg_inj] at hj
        exact hinv _ _ hj
    exact ⟨V + pauliCommShift code.graph V₁ V₂ e,
      (stabilizesCode_mul_pairStabOp_iff code V₁ V₂ _).mp hstab,
      (zmod2_vec_add_cancel_right V _).symm⟩
  · rintro ⟨V', hslr, hV⟩
    have hV' : V + pauliCommShift code.graph V₁ V₂ e = V' := by
      rw [hV, zmod2_vec_add_cancel_right]
    have hstab : ∀ j : Fin K,
        (stabElem code.graph (V + pauliCommShift code.graph V₁ V₂ e) *
          pairStabOp code.graph V₁ V₂) (codewordState code j) = codewordState code j := by
      rw [hV', ← stabilizesCode_iff_forall_codewordState, stabilizesCode_mul_pairStabOp_iff]
      exact hslr
    rcases decodingSign_eq_one_or_neg_one code.graph V V₁ V₂ e with h1 | hm1
    · left; intro j; rw [happ j, hstab j, h1, one_smul]
    · right; intro j; rw [happ j, hstab j, hm1, neg_one_smul]

/-- Exact $\pm 1$ eigenvalue action of a Theorem-2 decoding observable on $E W_j |\psi\rangle$. -/
theorem stabElem_mul_pairStabOp_pauliOp_codewordState {n K : ℕ}
    (code : StandardCWSCode n K) {V V₁ V₂ : Fin n → ZMod 2} {e : pauliQubitGroup n}
    (hslr : IsSlrSolution code V₁ V₂ (V + pauliCommShift code.graph V₁ V₂ e)) (j : Fin K) :
    (stabElem code.graph V * pairStabOp code.graph V₁ V₂) (pauliOp e (codewordState code j)) =
      (decodingSign code.graph V V₁ V₂ e : ℂ) • pauliOp e (codewordState code j) := by
  have hop := congr_arg (fun f : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ f (codewordState code j))
    (stabElem_mul_pairStabOp_mul_pauliOp code.graph V V₁ V₂ e)
  rw [mul_apply_eq_comp, LinearMap.smul_apply] at hop
  have hstab := (stabilizesCode_iff_forall_codewordState code _).mp
    ((stabilizesCode_mul_pairStabOp_iff code V₁ V₂ _).mpr hslr) j
  rw [hop, mul_apply_eq_comp, hstab, ← Complex.coe_smul]

/-- **Corollary 1** (`\label{corollary1}`, lines 359–366): If $\mathcal{S}^{V_1},
\mathcal{S}^{V_2} \in N_S(\mathcal{E})$ and $V$ solves $C V = p$ (`IsSlrSolution code V₁ V₂ V`),
then $A = \mathcal{S}^V \mathcal{S}^{(V_1, V_2)}$ is a decoding observable for the CWS code on
$\mathcal{E}$. -/
theorem isDecodingObservable_of_mem_stabCentralizer {n K : ℕ}
    (code : StandardCWSCode n K) (E : Set (pauliQubitGroup n))
    {V V₁ V₂ : Fin n → ZMod 2}
    (hV₁ : stabElemPauli code.graph V₁ ∈ stabCentralizer code.graph E)
    (hV₂ : stabElemPauli code.graph V₂ ∈ stabCentralizer code.graph E)
    (hV : IsSlrSolution code V₁ V₂ V) :
    IsDecodingObservable code E (stabElem code.graph V * pairStabOp code.graph V₁ V₂) := by
  rw [isDecodingObservable_mul_pairStabOp_iff]
  intro e he
  have hc₁ : Commute (pauliOp e) (stabElem code.graph V₁) := by
    rw [stabElem_def, commute_pauliOp_iff]
    exact (((mem_stabCentralizer_iff code.graph E _).mp hV₁).2 e he).symm
  have hc₂ : Commute (pauliOp e) (stabElem code.graph V₂) := by
    rw [stabElem_def, commute_pauliOp_iff]
    exact (((mem_stabCentralizer_iff code.graph E _).mp hV₂).2 e he).symm
  exact ⟨V, hV, by rw [pauliCommShift_of_commute_both code.graph V₁ V₂ hc₁ hc₂, add_zero]⟩

/-- Eigenvalue formula under the hypotheses of Corollary 1: for every
$e \in \mathcal{E}$ and $j \in \mathrm{Fin}\,K$,
$(\mathcal{S}^V \mathcal{S}^{(V_1, V_2)})(e W_j |\psi\rangle) =
(-1)^{\langle \mathrm{Cl}_S(e), V \rangle} e W_j |\psi\rangle$. -/
theorem stabElem_mul_pairStabOp_eigenvalue_of_mem_stabCentralizer {n K : ℕ}
    (code : StandardCWSCode n K) {E : Set (pauliQubitGroup n)}
    {V V₁ V₂ : Fin n → ZMod 2}
    (hV₁ : stabElemPauli code.graph V₁ ∈ stabCentralizer code.graph E)
    (hV₂ : stabElemPauli code.graph V₂ ∈ stabCentralizer code.graph E)
    (hV : IsSlrSolution code V₁ V₂ V)
    {e : pauliQubitGroup n} (he : e ∈ E) (j : Fin K) :
    (stabElem code.graph V * pairStabOp code.graph V₁ V₂) (pauliOp e (codewordState code j)) =
      (zmodSign (classicalMap code.graph e ⬝ᵥ V) : ℂ) • pauliOp e (codewordState code j) := by
  have hc₁ : Commute (pauliOp e) (stabElem code.graph V₁) := by
    rw [stabElem_def, commute_pauliOp_iff]
    exact (((mem_stabCentralizer_iff code.graph E _).mp hV₁).2 e he).symm
  have hc₂ : Commute (pauliOp e) (stabElem code.graph V₂) := by
    rw [stabElem_def, commute_pauliOp_iff]
    exact (((mem_stabCentralizer_iff code.graph E _).mp hV₂).2 e he).symm
  have hd₁ : classicalMap code.graph e ⬝ᵥ V₁ = 0 :=
    (commute_pauliOp_stabElem_iff code.graph e V₁).mp hc₁
  have hd₂ : classicalMap code.graph e ⬝ᵥ V₂ = 0 :=
    (commute_pauliOp_stabElem_iff code.graph e V₂).mp hc₂
  have hF0 : pauliCommShift code.graph V₁ V₂ e = 0 :=
    pauliCommShift_of_commute_both code.graph V₁ V₂ hc₁ hc₂
  have hslr0 : IsSlrSolution code V₁ V₂ (V + pauliCommShift code.graph V₁ V₂ e) := by
    rwa [hF0, add_zero]
  have heig := stabElem_mul_pairStabOp_pauliOp_codewordState code hslr0 j
  simpa [decodingSign, hd₁, hd₂] using heig

end Papers.arxiv_1206_1566
