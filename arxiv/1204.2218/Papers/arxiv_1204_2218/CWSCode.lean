module

public import Papers.arxiv_1204_2218.Defs

import TauCeti.Data.ZMod.Pow

/-!
# Section II: CWS Code Basis, Knill–Laflamme Conditions, and Clifford Error Characterization

This module develops the mathematical theory of Section II of *Decoder for Nonbinary CWS Quantum
Codes* (`arXiv:1204.2218v1`, lines 95–119):
1. Orthonormality and linear independence of the CWS basis
   $\{w_l |S\rangle\}_{l \in \mathrm{Fin}\,K}$ and dimension formula $\dim_{\mathbb{C}} Q = K$
   (`CWSCode.finrank_subspace`).
2. Stabilizer conjugation law $w_l g_k w_l^\dagger = \omega_d^{(\mathrm{Cl}_S(w_l))_k} g_k$ and
   stabilization of $|w_l\rangle = w_l |S\rangle$ under $w_l S w_l^\dagger$
   (`CWSCode.wordOp_mul_stabilizerGen_mul_adjoint`, `CWSCode.stabilizer_conj_fixes_codeword`).
3. Basis-to-subspace equivalences for the Knill–Laflamme error-detection and error-correction
   conditions (`detectsErrorOnBasis_iff_detectsError`, `correctsErrors_iff_onBasis`).
4. General CWS quantum error-detection and degeneracy characterization via the symplectic map
   $\mathrm{Cl}_S(\alpha Z^v X^u) = \sum_{l=1}^n (v_l r_l - u_l t_l)$ (`deco5Eng.tex` Eq. (1) &
   line 118): matrix-element vanishing when $c_{i,k} - c_{j,k} \ne (\mathrm{Cl}_S(E))_k$,
   nondegenerate error detection when $\mathrm{Cl}_S(E) \ne 0$ misses all codeword differences
   $c_i - c_j$ ($i \ne j$), degenerate error detection when $\mathrm{Cl}_S(E) = 0$ and all
   $w_l$ commute with $E$, the full if-and-only-if characterization
   (`CWSCode.detectsError_iff_classical_or_comm`), and degeneracy / degeneracy-class equivalence
   (`CWSCode.isDegenerateError_iff_cliffordMap_eq_zero`,
   `CWSCode.sameDegeneracyClass_iff_cliffordMap_eq`).

## Main declarations

- `Papers.arxiv_1204_2218.CWSCode.finrank_subspace`: exact code dimension
  $\dim_{\mathbb{C}} Q = K$ of an $((n, K))_d$ CWS code.
- `Papers.arxiv_1204_2218.CWSCode.wordOp_mul_stabilizerGen_mul_adjoint`,
  `Papers.arxiv_1204_2218.CWSCode.stabilizer_conj_fixes_codeword`: conjugation of stabilizer
  generators $g_k$ by word operators $w_l$ producing classical codewords $c_l$.
- `Papers.arxiv_1204_2218.detectsErrorOnBasis_iff_detectsError`,
  `Papers.arxiv_1204_2218.CWSCode.correctsErrors_iff_onBasis`: equivalence between
  orthonormal-basis and subspace Knill–Laflamme error detection and correction.
- `Papers.arxiv_1204_2218.CWSCode.isNondegenerateError_of_cliffordMap`,
  `Papers.arxiv_1204_2218.CWSCode.detectsError_of_cliffordMap`,
  `Papers.arxiv_1204_2218.CWSCode.detectsError_iff_classical_or_comm`: CWS quantum error
  detection characterized through the classical code $C = \{c_l\}$ and $\mathrm{Cl}_S(E)$.
- `Papers.arxiv_1204_2218.CWSCode.isDegenerateError_iff_cliffordMap_eq_zero`,
  `Papers.arxiv_1204_2218.CWSCode.sameDegeneracyClass_iff_cliffordMap_eq`: degeneracy
  ($\mathrm{Cl}_S(E) = 0$) and degeneracy-class ($\mathrm{Cl}_S(E_1) = \mathrm{Cl}_S(E_2)$)
  characterizations.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section II (lines 95–119,
  Eq. (1)).

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section BasisAndStabilizer

/-- Unitary operators preserve vector norms. -/
lemma norm_map_of_mem_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {U : H →ₗ[ℂ] H} (hU : U ∈ unitary (H →ₗ[ℂ] H)) (ψ : H) :
    ‖U ψ‖ = ‖ψ‖ := by
  have h1 : LinearMap.adjoint U * U = 1 := (Unitary.mem_iff.mp hU).1
  have hinner : ⟪U ψ, U ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ :=
    calc
      ⟪U ψ, U ψ⟫_ℂ = ⟪(LinearMap.adjoint U * U) ψ, ψ⟫_ℂ :=
        (LinearMap.adjoint_inner_left U ψ (U ψ)).symm
      _ = ⟪ψ, ψ⟫_ℂ := by
        rw [h1]
        rfl
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), hinner]

/-- Unitary left inverse law $w_l^\dagger w_l = I$ for CWS word operators. -/
@[simp]
lemma CWSCode.adjoint_mul_wordOp {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (l : Fin K) :
    LinearMap.adjoint (Q.wordOp l) * Q.wordOp l = 1 :=
  (Unitary.mem_iff.mp (Q.wordOp_mem_unitary l)).1

/-- Unitary right inverse law $w_l w_l^\dagger = I$ for CWS word operators. -/
@[simp]
lemma CWSCode.wordOp_mul_adjoint {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (l : Fin K) :
    Q.wordOp l * LinearMap.adjoint (Q.wordOp l) = 1 :=
  (Unitary.mem_iff.mp (Q.wordOp_mem_unitary l)).2

/-- Unitary left inverse law $g_k^\dagger g_k = I$ for CWS stabilizer generators. -/
@[simp]
lemma CWSCode.adjoint_mul_stabilizerGen {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (k : Fin m) :
    LinearMap.adjoint (Q.stabilizerGen k) * Q.stabilizerGen k = 1 :=
  (Unitary.mem_iff.mp (Q.stabilizerGen_mem_unitary k)).1

/-- Unitary right inverse law $g_k g_k^\dagger = I$ for CWS stabilizer generators. -/
@[simp]
lemma CWSCode.stabilizerGen_mul_adjoint {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (k : Fin m) :
    Q.stabilizerGen k * LinearMap.adjoint (Q.stabilizerGen k) = 1 :=
  (Unitary.mem_iff.mp (Q.stabilizerGen_mem_unitary k)).2

/-- Each adjoint stabilizer generator fixes $|S\rangle$: $g_k^\dagger |S\rangle = |S\rangle$. -/
@[simp]
lemma CWSCode.adjoint_stabilizerGen_seed {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (k : Fin m) :
    LinearMap.adjoint (Q.stabilizerGen k) Q.seed = Q.seed := by
  calc
    LinearMap.adjoint (Q.stabilizerGen k) Q.seed
      = LinearMap.adjoint (Q.stabilizerGen k) (Q.stabilizerGen k Q.seed) := by
          rw [Q.stabilizerGen_seed]
    _ = (LinearMap.adjoint (Q.stabilizerGen k) * Q.stabilizerGen k) Q.seed := rfl
    _ = Q.seed := by
      rw [Q.adjoint_mul_stabilizerGen]
      rfl

/-- Linear independence of the CWS basis $\{w_l |S\rangle\}_{l \in \mathrm{Fin}\,K}$. -/
lemma CWSCode.linearIndependent_codeword {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) :
    LinearIndependent ℂ Q.codeword :=
  Q.orthonormal_codewords.linearIndependent

/-- Every $((n, K))_d$ CWS code subspace has exact complex dimension
$\dim_{\mathbb{C}} Q = K$. -/
lemma CWSCode.finrank_subspace {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K) :
    Module.finrank ℂ Q.subspace = K := by
  rw [CWSCode.subspace_def, finrank_span_eq_card Q.linearIndependent_codeword, Fintype.card_fin]

/-- Any operator $s$ fixing $|S\rangle$ conjugates to $w_l s w_l^\dagger$ fixing
$|w_l\rangle = w_l |S\rangle$. -/
lemma CWSCode.stabilizer_conj_fixes_codeword {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (l : Fin K) {s : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hs : s Q.seed = Q.seed) :
    (Q.wordOp l * s * LinearMap.adjoint (Q.wordOp l)) (Q.codeword l) = Q.codeword l := by
  have hunit : (LinearMap.adjoint (Q.wordOp l) * Q.wordOp l) Q.seed = Q.seed := by
    rw [Q.adjoint_mul_wordOp]
    rfl
  calc
    (Q.wordOp l * s * LinearMap.adjoint (Q.wordOp l)) (Q.codeword l)
      = Q.wordOp l (s ((LinearMap.adjoint (Q.wordOp l) * Q.wordOp l) Q.seed)) := rfl
    _ = Q.wordOp l (s Q.seed) := by rw [hunit]
    _ = Q.codeword l := by rw [hs, CWSCode.codeword_def]

/-- Normal form of $X^r Z^t$ as a scaled Pauli operator. -/
lemma pauliXVec_mul_pauliZVec {d n : ℕ} [NeZero d] (r t : Fin n → ZMod d) :
    pauliXVec r * pauliZVec t =
      pauliOp (stdPrimitiveRoot d ^ (∑ l : Fin n, -(r l * t l)).val) t r := by
  simpa [pauliOp_def] using pauliOp_mul (1 : ℂ) 1 0 r t 0

/-- Symplectic commutation law between $g_k = X^{r_k} Z^{t_k}$ and any scaled Pauli operator
$E = \alpha Z^v X^u$: $E g_k = \omega_d^{(\mathrm{Cl}_S(v, u))_k} g_k E$. -/
lemma pauliOp_mul_stabilizerGen {d n m : ℕ} [NeZero d] (r t : Fin m → Fin n → ZMod d)
    (α : ℂ) (v u : Fin n → ZMod d) (k : Fin m) :
    pauliOp α v u * (pauliXVec (r k) * pauliZVec (t k)) =
      (stdPrimitiveRoot d ^ (cliffordMap r t v u k).val) •
        ((pauliXVec (r k) * pauliZVec (t k)) * pauliOp α v u) := by
  rw [pauliXVec_mul_pauliZVec, pauliOp_comm, cliffordMap_def]

/-- Reverse symplectic commutation law:
$g_k (\alpha Z^v X^u) = \omega_d^{-(\mathrm{Cl}_S(v, u))_k} (\alpha Z^v X^u) g_k$. -/
lemma stabilizerGen_mul_pauliOp {d n m : ℕ} [NeZero d] (r t : Fin m → Fin n → ZMod d)
    (α : ℂ) (v u : Fin n → ZMod d) (k : Fin m) :
    (pauliXVec (r k) * pauliZVec (t k)) * pauliOp α v u =
      (stdPrimitiveRoot d ^ (-(cliffordMap r t v u k)).val) •
        (pauliOp α v u * (pauliXVec (r k) * pauliZVec (t k))) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  rw [pauliOp_mul_stabilizerGen, smul_smul, ← TauCeti.pow_val_add hω, neg_add_cancel,
    ZMod.val_zero, pow_zero, one_smul]

/-- Conjugation of the $k$-th stabilizer generator $g_k$ by the $l$-th word operator $w_l$:
$w_l g_k w_l^\dagger = \omega_d^{c_{l,k}} g_k$ where $c_l = \mathrm{Cl}_S(w_l)$ is the associated
classical codeword (`deco5Eng.tex` lines 100–102). -/
lemma CWSCode.wordOp_mul_stabilizerGen_mul_adjoint {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (l : Fin K) (k : Fin m) :
    Q.wordOp l * Q.stabilizerGen k * LinearMap.adjoint (Q.wordOp l) =
      (stdPrimitiveRoot d ^ (Q.classicalWord l k).val) • Q.stabilizerGen k := by
  rw [CWSCode.wordOp_def, CWSCode.stabilizerGen_def, pauliOp_mul_stabilizerGen,
    ← CWSCode.stabilizerGen_def, ← CWSCode.wordOp_def, smul_mul_assoc, mul_assoc,
    Q.wordOp_mul_adjoint, mul_one, CWSCode.classicalWord_def]

end BasisAndStabilizer

section KnillLaflammeEquivalences

/-- Full equivalence between the orthonormal-basis Knill–Laflamme error-detection condition
$\langle \psi_i | E | \psi_j \rangle = C_E \delta_{ij}$ and the subspace condition
$\langle \psi | E | \phi \rangle = C_E \langle \psi | \phi \rangle$ (`deco5Eng.tex` lines
104–108). -/
theorem detectsErrorOnBasis_iff_detectsError {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ι : Type*} [DecidableEq ι] {ψ : ι → H}
    (hψ : Orthonormal ℂ ψ) (E : H →ₗ[ℂ] H) :
    DetectsErrorOnBasis ψ E ↔ DetectsError (Submodule.span ℂ (Set.range ψ)) E := by
  have horth := orthonormal_iff_ite.mp hψ
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun i j ↦ ?_⟩⟩
  · have hright : ∀ i : ι, ⟪ψ i, E v⟫_ℂ = c * ⟪ψ i, v⟫_ℂ := by
      intro i
      induction hv using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨j, rfl⟩
        rw [hc i j, horth i j]
        by_cases hij : i = j
        all_goals simp [hij]
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, inner_add_right, inner_add_right, hx, hy, mul_add]
      | smul a x _ hx =>
        rw [map_smul, inner_smul_right, inner_smul_right, hx, mul_left_comm]
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact hright i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [inner_add_left, inner_add_left, hx, hy, mul_add]
    | smul a x _ hx =>
      rw [inner_smul_left, inner_smul_left, hx, mul_left_comm]
  · have h := hc ⟨ψ i, Submodule.subset_span (Set.mem_range_self i)⟩
      ⟨ψ j, Submodule.subset_span (Set.mem_range_self j)⟩
    dsimp only at h
    rw [h, horth i j]
    by_cases hij : i = j
    all_goals simp [hij]

/-- On a CWS code $Q$, basis error detection $\{w_l |S\rangle\}$ is equivalent to subspace
error detection on $Q$. -/
theorem CWSCode.detectsError_iff_onBasis {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    DetectsError Q.subspace E ↔ DetectsErrorOnBasis Q.codeword E :=
  (detectsErrorOnBasis_iff_detectsError Q.orthonormal_codewords E).symm

/-- On a CWS code $Q$, pair correctability $\mathrm{CorrectsPair}\,Q\,E_1\,E_2$ is equivalent to
$\langle w_i | E_1^\dagger E_2 | w_j \rangle = C_{E_1 E_2} \delta_{ij}$ (`deco5Eng.tex` lines
108–112). -/
theorem CWSCode.correctsPair_iff_onBasis {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (E₁ E₂ : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    CorrectsPair Q.subspace E₁ E₂ ↔
      DetectsErrorOnBasis Q.codeword (LinearMap.adjoint E₁ * E₂) :=
  Q.detectsError_iff_onBasis (LinearMap.adjoint E₁ * E₂)

/-- On a CWS code $Q$, error-set correctability is equivalent to the basis Knill–Laflamme
condition on $\{w_l |S\rangle\}$ (`deco5Eng.tex` lines 108–112). -/
theorem CWSCode.correctsErrors_iff_onBasis {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (Eset : Set (QuditSpace d n →ₗ[ℂ] QuditSpace d n)) :
    CorrectsErrors Q.subspace Eset ↔
      ∀ E₁ ∈ Eset, ∀ E₂ ∈ Eset, DetectsErrorOnBasis Q.codeword (LinearMap.adjoint E₁ * E₂) := by
  refine forall₂_congr fun E₁ _ ↦ forall₂_congr fun E₂ _ ↦ ?_
  exact Q.correctsPair_iff_onBasis E₁ E₂

end KnillLaflammeEquivalences

section CliffordErrorCharacterization

private lemma CWSCode.exists_smul_seed_of_commute_stabilizerGen {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    {T : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (hcomm : ∀ k : Fin m, Q.stabilizerGen k * T = T * Q.stabilizerGen k) :
    ∃ lam : ℂ, T Q.seed = lam • Q.seed := by
  have hmem : T Q.seed ∈ stabilizedSubspace d n (Set.range Q.stabilizerGen) := by
    rw [mem_stabilizedSubspace_iff]
    rintro g ⟨k, rfl⟩
    calc
      Q.stabilizerGen k (T Q.seed) = (Q.stabilizerGen k * T) Q.seed := rfl
      _ = (T * Q.stabilizerGen k) Q.seed := by rw [hcomm k]
      _ = T (Q.stabilizerGen k Q.seed) := rfl
      _ = T Q.seed := by rw [Q.stabilizerGen_seed]
  rw [hS, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨lam, hlam⟩
  exact ⟨lam, hlam.symm⟩

/-- Symplectic selection rule for scaled Pauli errors between CWS codewords: if there exists a
stabilizer index $k \in \mathrm{Fin}\,m$ with $c_{i,k} - c_{j,k} \ne (\mathrm{Cl}_S(v, u))_k$,
then $\langle w_i | (\alpha Z^v X^u) | w_j \rangle = 0$. -/
lemma CWSCode.inner_codeword_pauliOp_eq_zero {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (α : ℂ) (v u : Fin n → ZMod d) (i j : Fin K)
    (hk : ∃ k : Fin m, Q.classicalWord i k - Q.classicalWord j k ≠ cliffordMap Q.r Q.t v u k) :
    ⟪Q.codeword i, pauliOp α v u (Q.codeword j)⟫_ℂ = 0 := by
  rcases hk with ⟨k, hne⟩
  set γ : ZMod d := Q.classicalWord i k - Q.classicalWord j k - cliffordMap Q.r Q.t v u k
  have hγ_ne : γ ≠ 0 := sub_ne_zero.mpr hne
  have hroot_ne : stdPrimitiveRoot d ^ γ.val ≠ 1 := by
    intro h1
    have hdvd := ((isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one_iff_dvd γ.val).mp h1
    have hval : γ.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt γ)
    exact hγ_ne (ZMod.val_injective d (by simp [hval]))
  set T : QuditSpace d n →ₗ[ℂ] QuditSpace d n :=
    LinearMap.adjoint (Q.wordOp i) * pauliOp α v u * Q.wordOp j
  have hT_form : T = pauliOp
      (star (stdPrimitiveRoot d ^ (Q.wordPhase i).val) *
        stdPrimitiveRoot d ^ (∑ l : Fin n, -(Q.wordX i l * Q.wordZ i l)).val *
        α * stdPrimitiveRoot d ^ (∑ l : Fin n, -((-Q.wordX i) l * v l)).val *
        (stdPrimitiveRoot d ^ (Q.wordPhase j).val) *
        stdPrimitiveRoot d ^ (∑ l : Fin n, -((-Q.wordX i + u) l * Q.wordZ j l)).val)
      (-Q.wordZ i + v + Q.wordZ j) (-Q.wordX i + u + Q.wordX j) := by
    dsimp only [T]
    rw [CWSCode.wordOp_def, CWSCode.wordOp_def, pauliOp_adjoint, pauliOp_mul, pauliOp_mul]
  have hcomm : Q.stabilizerGen k * T = (stdPrimitiveRoot d ^ γ.val) • (T * Q.stabilizerGen k) := by
    rw [hT_form, CWSCode.stabilizerGen_def, stabilizerGen_mul_pauliOp]
    congr 2
    have hexp : -(cliffordMap Q.r Q.t (-Q.wordZ i + v + Q.wordZ j)
        (-Q.wordX i + u + Q.wordX j) k) = γ := by
      rw [cliffordMap_add, cliffordMap_add, cliffordMap_neg, Pi.add_apply, Pi.add_apply,
        Pi.neg_apply, ← CWSCode.classicalWord_def, ← CWSCode.classicalWord_def]
      simp only [γ]
      ring
    rw [hexp]
  have hinner_T : ⟪Q.codeword i, pauliOp α v u (Q.codeword j)⟫_ℂ = ⟪Q.seed, T Q.seed⟫_ℂ := by
    simp only [CWSCode.codeword_def, T, mul_apply_eq_comp]
    rw [LinearMap.adjoint_inner_right]
  have hfixed : ⟪Q.seed, T Q.seed⟫_ℂ =
      (stdPrimitiveRoot d ^ γ.val) * ⟪Q.seed, T Q.seed⟫_ℂ := by
    calc
      ⟪Q.seed, T Q.seed⟫_ℂ
        = ⟪LinearMap.adjoint (Q.stabilizerGen k) Q.seed, T Q.seed⟫_ℂ := by
            rw [Q.adjoint_stabilizerGen_seed]
      _ = ⟪Q.seed, Q.stabilizerGen k (T Q.seed)⟫_ℂ :=
            LinearMap.adjoint_inner_left _ _ _
      _ = ⟪Q.seed, (Q.stabilizerGen k * T) Q.seed⟫_ℂ := rfl
      _ = ⟪Q.seed, ((stdPrimitiveRoot d ^ γ.val) • (T * Q.stabilizerGen k)) Q.seed⟫_ℂ := by
            rw [hcomm]
      _ = (stdPrimitiveRoot d ^ γ.val) * ⟪Q.seed, T (Q.stabilizerGen k Q.seed)⟫_ℂ := by
            rw [LinearMap.smul_apply, inner_smul_right]
            rfl
      _ = (stdPrimitiveRoot d ^ γ.val) * ⟪Q.seed, T Q.seed⟫_ℂ := by
            rw [Q.stabilizerGen_seed]
  rw [hinner_T]
  have hdiff : (1 - stdPrimitiveRoot d ^ γ.val) * ⟪Q.seed, T Q.seed⟫_ℂ = 0 := by
    linear_combination hfixed
  rcases mul_eq_zero.mp hdiff with h1 | hzero
  · exact absurd (sub_eq_zero.mp h1).symm hroot_ne
  · exact hzero

/-- Nondegenerate CWS error detection (`deco5Eng.tex` Eq. (1) & line 118): if $\mathrm{Cl}_S(v, u)$
is nonzero and does not equal $c_i - c_j$ for any distinct pair $i \ne j$, then $E = \alpha Z^v X^u$
is a nondegenerate error on $Q$ and is detected by $Q$. -/
theorem CWSCode.isNondegenerateError_of_cliffordMap {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (α : ℂ) (v u : Fin n → ZMod d)
    (hne_zero : cliffordMap Q.r Q.t v u ≠ 0)
    (hdiff : ∀ i j : Fin K, i ≠ j →
      Q.classicalWord i - Q.classicalWord j ≠ cliffordMap Q.r Q.t v u) :
    IsNondegenerateError Q.subspace (pauliOp α v u) := by
  have hbasis : ∀ i j : Fin K, ⟪Q.codeword i, pauliOp α v u (Q.codeword j)⟫_ℂ = 0 := by
    intro i j
    refine Q.inner_codeword_pauliOp_eq_zero α v u i j ?_
    by_cases hij : i = j
    · subst hij
      have hne : (0 : Fin m → ZMod d) ≠ cliffordMap Q.r Q.t v u := hne_zero.symm
      rw [Function.ne_iff] at hne
      rcases hne with ⟨k, hk⟩
      exact ⟨k, by simpa using hk⟩
    · have hne : Q.classicalWord i - Q.classicalWord j ≠ cliffordMap Q.r Q.t v u :=
        hdiff i j hij
      rw [Function.ne_iff] at hne
      exact hne
  intro ⟨ψ, hψ⟩ ⟨φ, hφ⟩
  dsimp only
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    induction hφ using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, rfl⟩
      exact hbasis i j
    | zero => simp
    | add x₁ y₁ _ _ hx₁ hy₁ =>
      rw [map_add, inner_add_right, hx₁, hy₁, add_zero]
    | smul a x₁ _ hx₁ =>
      rw [map_smul, inner_smul_right, hx₁, mul_zero]
  | zero => simp
  | add x₁ y₁ _ _ hx₁ hy₁ =>
    rw [inner_add_left, hx₁, hy₁, add_zero]
  | smul a x₁ _ hx₁ =>
    rw [inner_smul_left, hx₁, mul_zero]

/-- A nondegenerate CWS error (having $\mathrm{Cl}_S(v, u) \ne 0$ and avoiding all $c_i - c_j$
for $i \ne j$) satisfies `DetectsError Q.subspace (pauliOp α v u)`. -/
theorem CWSCode.detectsError_of_cliffordMap {d n m K : ℕ} [NeZero d] (Q : CWSCode d n m K)
    (α : ℂ) (v u : Fin n → ZMod d) (hne_zero : cliffordMap Q.r Q.t v u ≠ 0)
    (hdiff : ∀ i j : Fin K, i ≠ j →
      Q.classicalWord i - Q.classicalWord j ≠ cliffordMap Q.r Q.t v u) :
    DetectsError Q.subspace (pauliOp α v u) :=
  (Q.isNondegenerateError_of_cliffordMap α v u hne_zero hdiff).detectsError

/-- Degenerate CWS error detection (`deco5Eng.tex` line 118): if $\mathrm{Cl}_S(v, u) = 0$,
$E |S\rangle = \lambda |S\rangle$, and $E$ commutes with every word operator $w_l$, then $E$ is
detected on $Q$ with Knill–Laflamme constant $C_E = \lambda$. -/
theorem CWSCode.detectsError_of_cliffordMap_eq_zero {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K) (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n) (lam : ℂ)
    (hseed : E Q.seed = lam • Q.seed)
    (hcomm : ∀ l : Fin K, Q.wordOp l * E = E * Q.wordOp l) :
    DetectsError Q.subspace E := by
  rw [Q.detectsError_iff_onBasis]
  refine ⟨lam, fun i j ↦ ?_⟩
  have hEi : E (Q.codeword j) = lam • Q.codeword j := by
    calc
      E (Q.codeword j) = (E * Q.wordOp j) Q.seed := rfl
      _ = (Q.wordOp j * E) Q.seed := by rw [hcomm j]
      _ = Q.wordOp j (lam • Q.seed) := by rw [mul_apply_eq_comp, hseed]
      _ = lam • Q.codeword j := by rw [map_smul, CWSCode.codeword_def]
  rw [hEi, inner_smul_right, Q.inner_codeword_eq_ite i j]
  by_cases hij : i = j
  all_goals simp [hij]

/-- Classical detectability necessity (`deco5Eng.tex` line 118): when $S$ stabilizes a unique
state $|S\rangle$, if $E = \alpha Z^v X^u$ ($\alpha \ne 0$) is detected by $Q$, then
$\mathrm{Cl}_S(v, u)$ is detected in the associated classical code $C$
($c_i - c_j \ne \mathrm{Cl}_S(v, u)$ for all $i \ne j$). -/
lemma CWSCode.classicalDiff_ne_of_detectsError {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    {α : ℂ} (hα : α ≠ 0) (v u : Fin n → ZMod d)
    (hdet : DetectsError Q.subspace (pauliOp α v u)) :
    ∀ i j : Fin K, i ≠ j →
      Q.classicalWord i - Q.classicalWord j ≠ cliffordMap Q.r Q.t v u := by
  intro i j hij hEq
  rw [Q.detectsError_iff_onBasis] at hdet
  rcases hdet with ⟨c, hc⟩
  set β : ℂ :=
    star (stdPrimitiveRoot d ^ (Q.wordPhase i).val) *
      stdPrimitiveRoot d ^ (∑ l : Fin n, -(Q.wordX i l * Q.wordZ i l)).val *
      α * stdPrimitiveRoot d ^ (∑ l : Fin n, -((-Q.wordX i) l * v l)).val *
      (stdPrimitiveRoot d ^ (Q.wordPhase j).val) *
      stdPrimitiveRoot d ^ (∑ l : Fin n, -((-Q.wordX i + u) l * Q.wordZ j l)).val
  set v' : Fin n → ZMod d := -Q.wordZ i + v + Q.wordZ j
  set u' : Fin n → ZMod d := -Q.wordX i + u + Q.wordX j
  set T : QuditSpace d n →ₗ[ℂ] QuditSpace d n :=
    LinearMap.adjoint (Q.wordOp i) * pauliOp α v u * Q.wordOp j
  have hT_form : T = pauliOp β v' u' := by
    dsimp only [T, β, v', u']
    rw [CWSCode.wordOp_def, CWSCode.wordOp_def, pauliOp_adjoint, pauliOp_mul, pauliOp_mul]
  have hcl0 : cliffordMap Q.r Q.t v' u' = 0 := by
    dsimp only [v', u']
    rw [cliffordMap_add, cliffordMap_add, cliffordMap_neg, ← CWSCode.classicalWord_def,
      ← CWSCode.classicalWord_def]
    ext k
    have hk := congr_fun hEq k
    rw [Pi.sub_apply] at hk
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hk ⊢
    linear_combination -hk
  have hcomm : ∀ k : Fin m, Q.stabilizerGen k * T = T * Q.stabilizerGen k := by
    intro k
    rw [hT_form, CWSCode.stabilizerGen_def, stabilizerGen_mul_pauliOp, hcl0, Pi.zero_apply,
      neg_zero, ZMod.val_zero, pow_zero, one_smul]
  rcases Q.exists_smul_seed_of_commute_stabilizerGen hS hcomm with ⟨lam, hlam⟩
  have hω0 : stdPrimitiveRoot d ≠ 0 := (isPrimitiveRoot_stdPrimitiveRoot d).ne_zero (NeZero.ne d)
  have hβ0 : β ≠ 0 := by
    simp [β, hα, hω0]
  have hunit : pauliOp (1 : ℂ) v' u' ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
    pauliOp_mem_unitary (by simp) v' u'
  have hlam0 : lam ≠ 0 := by
    intro h0
    have hnorm : ‖T Q.seed‖ = ‖β‖ := by
      rw [hT_form, show pauliOp β v' u' = β • pauliOp (1 : ℂ) v' u' by simp [smul_pauliOp],
        LinearMap.smul_apply, norm_smul, norm_map_of_mem_unitary hunit Q.seed, Q.norm_seed, mul_one]
    rw [hlam, h0, zero_smul, norm_zero] at hnorm
    exact hβ0 (norm_eq_zero.mp hnorm.symm)
  have hinner1 : ⟪Q.codeword i, pauliOp α v u (Q.codeword j)⟫_ℂ = lam := by
    calc
      ⟪Q.codeword i, pauliOp α v u (Q.codeword j)⟫_ℂ
        = ⟪Q.seed, T Q.seed⟫_ℂ := by
            simp only [CWSCode.codeword_def, T, mul_apply_eq_comp]
            rw [LinearMap.adjoint_inner_right]
      _ = ⟪Q.seed, lam • Q.seed⟫_ℂ := by rw [hlam]
      _ = lam * ⟪Q.seed, Q.seed⟫_ℂ := inner_smul_right _ _ _
      _ = lam := by
            rw [inner_self_eq_norm_sq_to_K, Q.norm_seed]
            simp
  have hinner0 : ⟪Q.codeword i, pauliOp α v u (Q.codeword j)⟫_ℂ = 0 := by
    rw [hc i j, ite_eq_right hij]
  exact hlam0 (hinner1.symm.trans hinner0)

/-- Full CWS error-detection characterization (`deco5Eng.tex` line 118): when $S$ stabilizes a
unique state $|S\rangle$ and $I \in W$, a nonzero scaled Pauli error $E = \alpha Z^v X^u$ is
detected on $Q$ if and only if $\mathrm{Cl}_S(E)$ is detectable in the associated classical code $C$
and either $\mathrm{Cl}_S(E) \ne 0$ or $\forall l,\; w_l E = E w_l$. -/
theorem CWSCode.detectsError_iff_classical_or_comm {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (hI : ∃ l₀ : Fin K, Q.wordOp l₀ = 1)
    {α : ℂ} (hα : α ≠ 0) (v u : Fin n → ZMod d) :
    DetectsError Q.subspace (pauliOp α v u) ↔
      (∀ i j : Fin K, i ≠ j →
        Q.classicalWord i - Q.classicalWord j ≠ cliffordMap Q.r Q.t v u) ∧
      (cliffordMap Q.r Q.t v u ≠ 0 ∨
        ∀ l : Fin K, Q.wordOp l * pauliOp α v u = pauliOp α v u * Q.wordOp l) := by
  have hker : cliffordMap Q.r Q.t v u = 0 →
      ∃ lam : ℂ, pauliOp α v u Q.seed = lam • Q.seed := by
    intro hcl
    refine Q.exists_smul_seed_of_commute_stabilizerGen hS fun k ↦ ?_
    rw [CWSCode.stabilizerGen_def, stabilizerGen_mul_pauliOp, hcl, Pi.zero_apply,
      neg_zero, ZMod.val_zero, pow_zero, one_smul]
  rcases hI with ⟨l₀, hl₀⟩
  constructor
  · intro hdet
    refine ⟨Q.classicalDiff_ne_of_detectsError hS hα v u hdet, ?_⟩
    by_cases hcl : cliffordMap Q.r Q.t v u = 0
    · right
      rcases hker hcl with ⟨lam, hseed⟩
      rw [Q.detectsError_iff_onBasis] at hdet
      rcases hdet with ⟨c, hc⟩
      have hc0 : c = lam := by
        have h0 := hc l₀ l₀
        simp only [↓reduceIte] at h0
        have hstep : pauliOp α v u (Q.codeword l₀) = lam • Q.codeword l₀ := by
          calc
            pauliOp α v u (Q.codeword l₀)
              = (pauliOp α v u * Q.wordOp l₀) Q.seed := rfl
            _ = (Q.wordOp l₀ * pauliOp α v u) Q.seed := by rw [hl₀, one_mul, mul_one]
            _ = Q.wordOp l₀ (lam • Q.seed) := by rw [mul_apply_eq_comp, hseed]
            _ = lam • Q.codeword l₀ := by rw [map_smul, CWSCode.codeword_def]
        rw [hstep, inner_smul_right, Q.inner_codeword_eq_ite l₀ l₀] at h0
        simpa using h0.symm
      subst hc0
      intro l
      have hl_inner := hc l l
      simp only [↓reduceIte] at hl_inner
      rcases exists_commute_phase_of_isScaledPauliOp (Q.isPauliOp_wordOp l).isScaledPauliOp
        ⟨α, v, u, rfl⟩ with ⟨k, hk⟩
      have hunit : pauliOp (1 : ℂ) v u ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
        pauliOp_mem_unitary (by simp) v u
      have hc_ne : c ≠ 0 := by
        intro hc0
        have hnorm_seed : ‖pauliOp α v u Q.seed‖ = ‖α‖ := by
          rw [show pauliOp α v u = α • pauliOp (1 : ℂ) v u by simp [smul_pauliOp],
            LinearMap.smul_apply, norm_smul, norm_map_of_mem_unitary hunit Q.seed, Q.norm_seed,
            mul_one]
        rw [hseed, hc0, zero_smul, norm_zero] at hnorm_seed
        exact hα (norm_eq_zero.mp hnorm_seed.symm)
      have hcomm_rev : pauliOp α v u * Q.wordOp l =
          (stdPrimitiveRoot d ^ (-k).val) • (Q.wordOp l * pauliOp α v u) := by
        have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
        rw [hk, smul_smul, ← TauCeti.pow_val_add hω, neg_add_cancel, ZMod.val_zero,
          pow_zero, one_smul]
      have hstep : pauliOp α v u (Q.codeword l) =
          (stdPrimitiveRoot d ^ (-k).val * c) • Q.codeword l := by
        calc
          pauliOp α v u (Q.codeword l)
            = (pauliOp α v u * Q.wordOp l) Q.seed := rfl
          _ = ((stdPrimitiveRoot d ^ (-k).val) • (Q.wordOp l * pauliOp α v u)) Q.seed := by
                rw [hcomm_rev]
          _ = (stdPrimitiveRoot d ^ (-k).val) • Q.wordOp l (c • Q.seed) := by
                simp [mul_apply_eq_comp, hseed]
          _ = (stdPrimitiveRoot d ^ (-k).val * c) • Q.codeword l := by
                rw [map_smul, smul_smul, CWSCode.codeword_def]
      rw [hstep, inner_smul_right, Q.inner_codeword_eq_ite l l] at hl_inner
      simp only [↓reduceIte, mul_one] at hl_inner
      have hphase : stdPrimitiveRoot d ^ (-k).val = 1 :=
        mul_right_cancel₀ hc_ne (hl_inner.trans (one_mul c).symm)
      have hcomm_op : pauliOp α v u * Q.wordOp l = Q.wordOp l * pauliOp α v u := by
        rw [hcomm_rev, hphase, one_smul]
      exact hcomm_op.symm
    · exact Or.inl hcl
  · rintro ⟨hdiff, hne | hcomm⟩
    · exact Q.detectsError_of_cliffordMap α v u hne hdiff
    · by_cases hcl : cliffordMap Q.r Q.t v u = 0
      · rcases hker hcl with ⟨lam, hseed⟩
        exact Q.detectsError_of_cliffordMap_eq_zero (pauliOp α v u) lam hseed hcomm
      · exact Q.detectsError_of_cliffordMap α v u hcl hdiff

/-- Degeneracy characterization (`deco5Eng.tex` line 118): for a detected nonzero scaled Pauli
error $E = \alpha Z^v X^u$, $E$ is degenerate on $Q$ if and only if $\mathrm{Cl}_S(v, u) = 0$. -/
theorem CWSCode.isDegenerateError_iff_cliffordMap_eq_zero {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (hI : ∃ l₀ : Fin K, Q.wordOp l₀ = 1)
    {α : ℂ} (hα : α ≠ 0) (v u : Fin n → ZMod d)
    (hdet : DetectsError Q.subspace (pauliOp α v u)) :
    IsDegenerateError Q.subspace (pauliOp α v u) ↔ cliffordMap Q.r Q.t v u = 0 := by
  have hchar := (Q.detectsError_iff_classical_or_comm hS hI hα v u).mp hdet
  rcases hchar with ⟨hdiff, hne_or_comm⟩
  rcases hI with ⟨l₀, hl₀⟩
  constructor
  · rintro ⟨c, hc0, hc⟩
    by_contra hne
    have hnondeg := Q.isNondegenerateError_of_cliffordMap α v u hne hdiff
    have h1 := hc ⟨Q.codeword l₀, Q.codeword_mem_subspace l₀⟩
      ⟨Q.codeword l₀, Q.codeword_mem_subspace l₀⟩
    have h2 := hnondeg ⟨Q.codeword l₀, Q.codeword_mem_subspace l₀⟩
      ⟨Q.codeword l₀, Q.codeword_mem_subspace l₀⟩
    dsimp only at h1 h2
    rw [h2, Q.inner_codeword_eq_ite l₀ l₀, ite_eq_left rfl, mul_one] at h1
    exact hc0 h1.symm
  · intro hcl
    have hcomm : ∀ l : Fin K, Q.wordOp l * pauliOp α v u = pauliOp α v u * Q.wordOp l := by
      rcases hne_or_comm with hne | hcomm
      · exact absurd hcl hne
      · exact hcomm
    have hcommS : ∀ k : Fin m,
        Q.stabilizerGen k * pauliOp α v u = pauliOp α v u * Q.stabilizerGen k := by
      intro k
      rw [CWSCode.stabilizerGen_def, stabilizerGen_mul_pauliOp, hcl, Pi.zero_apply,
        neg_zero, ZMod.val_zero, pow_zero, one_smul]
    rcases Q.exists_smul_seed_of_commute_stabilizerGen hS hcommS with ⟨lam, hseed⟩
    have hunit : pauliOp (1 : ℂ) v u ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
      pauliOp_mem_unitary (by simp) v u
    have hlam0 : lam ≠ 0 := by
      intro h0
      have hnorm : ‖pauliOp α v u Q.seed‖ = ‖α‖ := by
        rw [show pauliOp α v u = α • pauliOp (1 : ℂ) v u by simp [smul_pauliOp],
          LinearMap.smul_apply, norm_smul, norm_map_of_mem_unitary hunit Q.seed, Q.norm_seed,
          mul_one]
      rw [hseed, h0, zero_smul, norm_zero] at hnorm
      exact hα (norm_eq_zero.mp hnorm.symm)
    rw [isDegenerateError_iff]
    refine ⟨lam, hlam0, fun ψ φ ↦ ?_⟩
    have hbasis : DetectsErrorOnBasis Q.codeword (pauliOp α v u) := by
      refine ⟨lam, fun i j ↦ ?_⟩
      have hEi : pauliOp α v u (Q.codeword j) = lam • Q.codeword j := by
        calc
          pauliOp α v u (Q.codeword j) = (pauliOp α v u * Q.wordOp j) Q.seed := rfl
          _ = (Q.wordOp j * pauliOp α v u) Q.seed := by rw [hcomm j]
          _ = Q.wordOp j (lam • Q.seed) := by rw [mul_apply_eq_comp, hseed]
          _ = lam • Q.codeword j := by rw [map_smul, CWSCode.codeword_def]
      rw [hEi, inner_smul_right, Q.inner_codeword_eq_ite i j]
      by_cases hij : i = j
      all_goals simp [hij]
    have hsub := (detectsErrorOnBasis_iff_detectsError Q.orthonormal_codewords
      (pauliOp α v u)).mp hbasis
    rcases hsub with ⟨c', hc'⟩
    have hcc' : c' = lam := by
      have h0 := hc' ⟨Q.codeword l₀, Q.codeword_mem_subspace l₀⟩
        ⟨Q.codeword l₀, Q.codeword_mem_subspace l₀⟩
      have hb0 := hbasis.choose_spec l₀ l₀
      have hlam' : hbasis.choose = lam := by
        have h0' := hbasis.choose_spec l₀ l₀
        have hEi0 : pauliOp α v u (Q.codeword l₀) = lam • Q.codeword l₀ := by
          calc
            pauliOp α v u (Q.codeword l₀) = (pauliOp α v u * Q.wordOp l₀) Q.seed := rfl
            _ = (Q.wordOp l₀ * pauliOp α v u) Q.seed := by rw [hl₀, one_mul, mul_one]
            _ = Q.wordOp l₀ (lam • Q.seed) := by rw [mul_apply_eq_comp, hseed]
            _ = lam • Q.codeword l₀ := by rw [map_smul, CWSCode.codeword_def]
        rw [hEi0, inner_smul_right, Q.inner_codeword_eq_ite l₀ l₀] at h0'
        simp only [↓reduceIte, mul_one] at h0'
        exact h0'.symm
      dsimp only at h0
      rw [Q.inner_codeword_eq_ite l₀ l₀, ite_eq_left rfl, mul_one] at h0
      rw [hb0, ite_eq_left rfl, hlam'] at h0
      exact h0.symm
    subst hcc'
    exact hc' ψ φ

/-- Degeneracy-class characterization (`deco5Eng.tex` line 118): two jointly correctable nonzero
scaled Pauli errors $E_1 = \alpha_1 Z^{v_1} X^{u_1}$ and $E_2 = \alpha_2 Z^{v_2} X^{u_2}$ belong
to the same degeneracy class on $Q$ if and only if $\mathrm{Cl}_S(v_1, u_1) =
\mathrm{Cl}_S(v_2, u_2)$. -/
theorem CWSCode.sameDegeneracyClass_iff_cliffordMap_eq {d n m K : ℕ} [NeZero d]
    (Q : CWSCode d n m K)
    (hS : stabilizedSubspace d n (Set.range Q.stabilizerGen) = Submodule.span ℂ {Q.seed})
    (hI : ∃ l₀ : Fin K, Q.wordOp l₀ = 1)
    {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (v₁ u₁ v₂ u₂ : Fin n → ZMod d)
    (hcorr : CorrectsPair Q.subspace (pauliOp α₁ v₁ u₁) (pauliOp α₂ v₂ u₂)) :
    SameDegeneracyClass Q.subspace (pauliOp α₁ v₁ u₁) (pauliOp α₂ v₂ u₂) ↔
      cliffordMap Q.r Q.t v₁ u₁ = cliffordMap Q.r Q.t v₂ u₂ := by
  have hω0 : stdPrimitiveRoot d ≠ 0 := (isPrimitiveRoot_stdPrimitiveRoot d).ne_zero (NeZero.ne d)
  set β : ℂ :=
    star α₁ * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₁ l)).val * α₂ *
      stdPrimitiveRoot d ^ (∑ l : Fin n, -((-u₁) l * v₂ l)).val
  have hβ0 : β ≠ 0 := by
    simp [β, hα₁, hα₂, hω0]
  have hprod : LinearMap.adjoint (pauliOp α₁ v₁ u₁) * pauliOp α₂ v₂ u₂ =
      pauliOp β (v₂ - v₁) (u₂ - u₁) := by
    rw [pauliOp_adjoint, pauliOp_mul, sub_eq_neg_add v₂ v₁, sub_eq_neg_add u₂ u₁]
  rw [sameDegeneracyClass_iff, hprod]
  rw [correctsPair_iff, hprod] at hcorr
  rw [Q.isDegenerateError_iff_cliffordMap_eq_zero hS hI hβ0 (v₂ - v₁) (u₂ - u₁) hcorr,
    cliffordMap_sub, sub_eq_zero, eq_comm]

end CliffordErrorCharacterization

end Papers.arxiv_1204_2218
