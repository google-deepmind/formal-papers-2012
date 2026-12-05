module

public import Papers.arxiv_1204_2218.UnionDetection

import TauCeti.Data.ZMod.Pow

/-!
# Counterexamples for Section IV Subspace Symmetric Difference, Theorem V.3, and Section VI

This module constructs explicit finite-dimensional counterexamples documenting three boundary
hypotheses omitted in *Decoder for Nonbinary CWS Quantum Codes* (`arXiv:1204.2218v1`):
1. **Section IV subspace symmetric-difference associativity counterexample**
   (`exists_counterexample_symmDiffSubspace_assoc`): three nontrivial 1-dimensional subspaces
   $A = \mathbb{C}|0\rangle$, $B = \mathbb{C}|1\rangle$, and
   $C = \mathbb{C}(|0\rangle + |1\rangle)$ of `QuditSpace 2 1` whose orthogonal projectors fail to
   commute, satisfying $(A \triangle B) \triangle C = C^\perp \ne A = A \triangle (B \triangle C)$
   (`deco5Eng.tex` lines 176–179; repaired under projector commutativity in
   `symmDiffSubspace_assoc` in `UnionProjectors.lean`).
2. **Theorem V.3 composite-$d$ counterexample** (`exists_counterexample_detecta2`): a nontrivial
   $((3, 2))_4$ CWS code $Q$, abelian Pauli subgroup $D = \langle Z_0^2, Z_1 \rangle$ with
   $D \setminus \{I\}$ both nondegenerate and correctable on $Q$, and independent generators
   $d_0 = Z_0^2, d_1 = Z_1$ spanning $D$ where $\mathrm{orderOf}(d_0) = 2 < 4$, such that the
   unguarded range $0 < k_i < d$ permits $E = d_0^2 d_1^1 = Z_1 \in D_{l_0}^1$ with
   $\alpha_1^\dagger \alpha_2 E = I$, so $\mathbb{D}(Q)$ fails to detect $E$.
3. **Section VI exponent upper-bound counterexample** (`exists_counterexample_step6_upper_bound`):
   on the same $((3, 2))_4$ CWS code $Q$ with full-order active subgroup $D = \langle Z_1 \rangle$
   ($\mathrm{orderOf}(Z_1) = 4 = d$), the valid nontrivial error $E = Z_1^{d - 1} = Z_1^3 \in
   D \setminus \{I\}$ satisfies $0 < d - 1 < \mathrm{orderOf}(Z_1) = d$ and is included in
   $0 < k_0 < d$ (`deco5Eng.tex` line 280), while strictly excluded by `deco5Eng.tex` line 304's
   misprint $0 < k_0 < d - 1$.

## Main declarations

- `Papers.arxiv_1204_2218.exists_counterexample_symmDiffSubspace_assoc`: concrete `QuditSpace 2 1`
  counterexample to unguarded associativity of `symmDiffSubspace` (`deco5Eng.tex` lines 176–179).
- `Papers.arxiv_1204_2218.exists_counterexample_detecta2`: concrete $d = 4$, $n = 3$
  counterexample to the unguarded statement of Theorem V.3.
- `Papers.arxiv_1204_2218.exists_counterexample_step6_upper_bound`: concrete $d = 4$, $n = 3$
  witness showing $0 < k_i < d - 1$ (`deco5Eng.tex` line 304) misses $k_i = d - 1$.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section IV (lines 176–179),
  Section V (Theorem V.3, lines 279–290), and Section VI (line 304).

## Formalization notes

See `Papers/arxiv-1204.2218/README.md` (`## Formalization Notes`) for all documented discrepancies
and `UnionProjectors.lean` / `UnionDetection.lean` / `Decoder.lean` for the sharp repaired
statements.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section CounterexampleHelpers

private lemma pauliZVec_eq_pauliOp_ce (v : Fin 3 → ZMod 4) :
    (pauliZVec v : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3) = pauliOp (1 : ℂ) v 0 := by
  ext ψ x
  simp

private lemma adjoint_pauliZVec_ce (v : Fin 3 → ZMod 4) :
    LinearMap.adjoint (pauliZVec v : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3) = pauliZVec (-v) := by
  rw [pauliZVec_eq_pauliOp_ce, pauliOp_adjoint]
  ext ψ x
  simp

private noncomputable def ceSeed43 : QuditSpace 4 3 :=
  WithLp.toLp 2 (fun _ : Fin 3 → ZMod 4 ↦ (1 / 8 : ℂ))

private lemma ceSeed43_norm : ‖ceSeed43‖ = 1 := by
  have hsq : ‖ceSeed43‖ ^ 2 = (1 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin 3 → ZMod 4, ‖ceSeed43.ofLp x‖ ^ 2 = (1 / 64 : ℝ) := fun x ↦ by
      simp only [ceSeed43]
      norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ZMod.card 4, nsmul_eq_mul]
    norm_num
  nlinarith [norm_nonneg ceSeed43]

private lemma ceSeed43_stabilized (k : Fin 3) :
    (pauliXVec (fun j : Fin 3 ↦ if j = k then (1 : ZMod 4) else 0) *
      pauliZVec (0 : Fin 3 → ZMod 4)) ceSeed43 = ceSeed43 := by
  rw [pauliZVec_zero, mul_one, pauliXVec_def]
  refine PiLp.ext (p := 2) fun x ↦ ?_
  simp [ceSeed43]

private lemma pauliZ4_pow (v : Fin 3 → ZMod 4) (k : ℕ) :
    (pauliZVec v : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3) ^ k = pauliZVec (k • v) := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, pauliZVec_mul, succ_nsmul]

private lemma pauliZ4_inj {v₁ v₂ : Fin 3 → ZMod 4}
    (h : (pauliZVec v₁ : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3) = pauliZVec v₂) : v₁ = v₂ := by
  rw [pauliZVec_eq_pauliOp_ce, pauliZVec_eq_pauliOp_ce] at h
  exact (pauliOp_inj (d := 4) (n := 3) one_ne_zero one_ne_zero h).1

private lemma pauliZ4_eq_one_iff (v : Fin 3 → ZMod 4) :
    (pauliZVec v : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3) = 1 ↔ v = 0 :=
  ⟨fun h ↦ pauliZ4_inj (h.trans (pauliZVec_zero 4 3).symm), fun h ↦ by simp [h]⟩

private def ceWord43Z (l : Fin 2) : Fin 3 → ZMod 4 :=
  fun j ↦ if l.val = 1 ∧ j.val = 2 then 1 else 0

private lemma ceCode43_inner_01 :
    ⟪pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z 0) (0 : Fin 3 → ZMod 4)
        ceSeed43,
      pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z 1) (0 : Fin 3 → ZMod 4)
        ceSeed43⟫_ℂ = 0 := by
  have hz0 : ceWord43Z 0 = 0 := by
    ext k
    simp [ceWord43Z]
  rw [hz0, EuclideanSpace.inner_eq_star_dotProduct]
  have hcoord : ∀ x : Fin 3 → ZMod 4,
      (pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z 1) 0 ceSeed43).ofLp x *
        starRingEnd ℂ ((pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val)
          (0 : Fin 3 → ZMod 4) 0 ceSeed43).ofLp x) =
      (1 / 64 : ℂ) * (stdPrimitiveRoot 4) ^ (x 2).val := fun x ↦ by
    have h1 :
        (pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z 1) 0 ceSeed43).ofLp x =
          (stdPrimitiveRoot 4 ^ (x 2).val) * (1 / 8 : ℂ) := by
      simp only [ceSeed43, pauliOp_apply, ZMod.val_zero, pow_zero, one_mul]
      have hdot : (∑ l : Fin 3, ceWord43Z 1 l * x l) = x 2 := by
        simp [Fin.sum_univ_three, ceWord43Z]
      rw [hdot]
    have h0 :
        (pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (0 : Fin 3 → ZMod 4) 0 ceSeed43).ofLp x =
          (1 / 8 : ℂ) := by
      simp [ceSeed43]
    rw [h1, h0, map_div₀, map_one, map_ofNat]
    ring
  change (∑ x : Fin 3 → ZMod 4,
      (pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z 1) 0 ceSeed43).ofLp x *
        starRingEnd ℂ ((pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val)
          (0 : Fin 3 → ZMod 4) 0 ceSeed43).ofLp x)) = 0
  simp_rw [hcoord, ← Finset.mul_sum]
  have hsum : (∑ x : Fin 3 → ZMod 4, (stdPrimitiveRoot 4) ^ (x 2).val) = 0 := by
    have hω := (isPrimitiveRoot_stdPrimitiveRoot 4).pow_eq_one
    have hshift : (∑ x : Fin 3 → ZMod 4, (stdPrimitiveRoot 4) ^ (x 2).val) =
        (stdPrimitiveRoot 4 ^ (1 : ZMod 4).val) *
          (∑ x : Fin 3 → ZMod 4, (stdPrimitiveRoot 4) ^ (x 2).val) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addRight (fun _ : Fin 3 ↦ (1 : ZMod 4)))
        (fun x ↦ (stdPrimitiveRoot 4 ^ (1 : ZMod 4).val) * (stdPrimitiveRoot 4) ^ (x 2).val)
        (fun x ↦ (stdPrimitiveRoot 4) ^ (x 2).val) fun x ↦ ?_).symm
      dsimp only [Equiv.coe_addRight, Pi.add_apply]
      rw [TauCeti.pow_val_add hω (x 2) 1, mul_comm]
    have hne1 : stdPrimitiveRoot 4 ^ (1 : ZMod 4).val ≠ 1 := by
      intro h1
      have hdvd := ((isPrimitiveRoot_stdPrimitiveRoot 4).pow_eq_one_iff_dvd _).mp h1
      revert hdvd
      decide
    have hzero : (1 - stdPrimitiveRoot 4 ^ (1 : ZMod 4).val) *
        (∑ x : Fin 3 → ZMod 4, (stdPrimitiveRoot 4) ^ (x 2).val) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne1.symm)
  rw [hsum, mul_zero]

private lemma ceCode43_diag_norm (l : Fin 2) :
    ⟪pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) (0 : Fin 3 → ZMod 4)
        ceSeed43,
      pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) (0 : Fin 3 → ZMod 4)
        ceSeed43⟫_ℂ = 1 := by
  have hunit :
      pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) (0 : Fin 3 → ZMod 4) ∈
        unitary (QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3) :=
    pauliOp_mem_unitary (by simp) _ _
  have hadj1 : LinearMap.adjoint
        (pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) 0) *
      pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) 0 = 1 :=
    (Unitary.mem_iff.mp hunit).1
  calc ⟪pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) 0 ceSeed43,
        pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) 0 ceSeed43⟫_ℂ
      = ⟪ceSeed43,
          (LinearMap.adjoint
              (pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) 0) *
            pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) 0) ceSeed43⟫_ℂ := by
              rw [← LinearMap.adjoint_inner_right]
              rfl
    _ = ⟪ceSeed43, ceSeed43⟫_ℂ := by
          rw [hadj1]
          rfl
    _ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, ceSeed43_norm]
          norm_num

private lemma ceCode43_orthonormal :
    Orthonormal ℂ (fun l : Fin 2 ↦
      pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z l) (0 : Fin 3 → ZMod 4)
        ceSeed43) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i
  all_goals fin_cases j
  all_goals simp only [↓reduceIte]
  · exact ceCode43_diag_norm 0
  · exact ceCode43_inner_01
  · rw [← inner_conj_symm]
    change (starRingEnd ℂ)
      ⟪pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z 0) (0 : Fin 3 → ZMod 4)
          ceSeed43,
        pauliOp (stdPrimitiveRoot 4 ^ (0 : ZMod 4).val) (ceWord43Z 1) (0 : Fin 3 → ZMod 4)
          ceSeed43⟫_ℂ = 0
    rw [ceCode43_inner_01, map_zero]
  · exact ceCode43_diag_norm 1

private noncomputable def ceCode43 : CWSCode 4 3 3 2 where
  r k j := if j = k then 1 else 0
  t _ _ := 0
  seed := ceSeed43
  norm_seed := ceSeed43_norm
  seed_stabilized := ceSeed43_stabilized
  wordPhase _ := 0
  wordZ := ceWord43Z
  wordX _ _ := 0
  orthonormal_codeword := ceCode43_orthonormal

private lemma ceCode43_subspace_ne_bot : ceCode43.subspace ≠ ⊥ := by
  have hmem : ceCode43.codeword 0 ∈ ceCode43.subspace := ceCode43.codeword_mem_subspace 0
  have hne : ceCode43.codeword 0 ≠ 0 := by
    intro h0
    have hnorm : ‖ceCode43.codeword 0‖ = 1 := ceCode43.orthonormal_codewords.1 0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact (Submodule.ne_bot_iff ceCode43.subspace).mpr ⟨ceCode43.codeword 0, hmem, hne⟩

private def ceVec43 (a : ZMod 2) (b : ZMod 4) : Fin 3 → ZMod 4 :=
  ![(2 * a.val : ℕ), b, 0]

private lemma ceVec43_add (a₁ a₂ : ZMod 2) (b₁ b₂ : ZMod 4) :
    ceVec43 a₁ b₁ + ceVec43 a₂ b₂ = ceVec43 (a₁ + a₂) (b₁ + b₂) := by
  ext j
  rcases j with ⟨j, hj⟩
  interval_cases j
  · change ((2 * a₁.val : ℕ) : ZMod 4) + (2 * a₂.val : ℕ) = (2 * (a₁ + a₂).val : ℕ)
    revert a₁ a₂
    decide
  · rfl
  · simp [ceVec43]

private lemma ceVec43_neg (a : ZMod 2) (b : ZMod 4) :
    -ceVec43 a b = ceVec43 a (-b) := by
  ext j
  rcases j with ⟨j, hj⟩
  interval_cases j
  · change -((2 * a.val : ℕ) : ZMod 4) = (2 * a.val : ℕ)
    revert a
    decide
  · rfl
  · simp [ceVec43]

private lemma ceCode43_isNondegenerateError_ceVec43 (a : ZMod 2) (b : ZMod 4)
    (hne : ceVec43 a b ≠ 0) :
    IsNondegenerateError ceCode43.subspace (pauliZVec (ceVec43 a b)) := by
  rw [pauliZVec_eq_pauliOp_ce]
  refine ceCode43.isNondegenerateError_of_cliffordMap 1 (ceVec43 a b) 0 ?_ ?_
  · have hcl : cliffordMap ceCode43.r ceCode43.t (ceVec43 a b) 0 = ceVec43 a b := by
      ext k
      simp [ceCode43, cliffordMap_apply]
    rwa [hcl]
  · intro i j hij hEq
    have hv2 : ceVec43 a b 2 = 0 := rfl
    have hcl2 : cliffordMap ceCode43.r ceCode43.t (ceVec43 a b) 0 2 = 0 := by
      simp [ceCode43, cliffordMap_apply, hv2]
    have hdiff2 : (ceCode43.classicalWord i - ceCode43.classicalWord j) 2 = 0 := by
      have h := congr_fun hEq 2
      rwa [hcl2] at h
    fin_cases i
    all_goals fin_cases j
    · exact absurd rfl hij
    · revert hdiff2
      decide
    · revert hdiff2
      decide
    · exact absurd rfl hij

private noncomputable def ceSubgroup43 : AbelianPauliSubgroup 4 3 := by
  classical
  exact
    { ops := (Finset.univ : Finset (ZMod 2 × ZMod 4)).image fun p ↦ pauliZVec (ceVec43 p.1 p.2)
      one_mem := Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, by
        have hz : ceVec43 0 0 = 0 := by decide
        rw [hz, pauliZVec_zero]⟩
      mul_mem := by
        rintro _ _ hx hy
        rcases Finset.mem_image.mp hx with ⟨p₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨p₂, _, rfl⟩
        refine Finset.mem_image.mpr ⟨(p₁.1 + p₂.1, p₁.2 + p₂.2), Finset.mem_univ _, ?_⟩
        rw [pauliZVec_mul, ceVec43_add]
      adjoint_mem := by
        rintro _ hx
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        refine Finset.mem_image.mpr ⟨(p.1, -p.2), Finset.mem_univ _, ?_⟩
        rw [adjoint_pauliZVec_ce, ceVec43_neg]
      isPauliOp_mem := by
        rintro _ hx
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact isPauliOp_pauliZVec _
      commute_mem := by
        rintro _ _ hx hy
        rcases Finset.mem_image.mp hx with ⟨p₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨p₂, _, rfl⟩
        rw [pauliZVec_mul, pauliZVec_mul, add_comm] }

private lemma ceSubgroup43_nondeg :
    ∀ F ∈ ceSubgroup43, F ≠ 1 → IsNondegenerateError ceCode43.subspace F := by
  classical
  rintro F hF hFne
  rw [AbelianPauliSubgroup.mem_iff, ceSubgroup43] at hF
  rcases Finset.mem_image.mp hF with ⟨p, _, rfl⟩
  exact ceCode43_isNondegenerateError_ceVec43 p.1 p.2
    (fun hv0 ↦ hFne ((pauliZ4_eq_one_iff _).mpr hv0))

private lemma ceSubgroup43_corrects :
    CorrectsErrors ceCode43.subspace ceSubgroup43.carrier := by
  classical
  rintro E₁ hE₁ E₂ hE₂
  have hmem : LinearMap.adjoint E₁ * E₂ ∈ ceSubgroup43 :=
    ceSubgroup43.mul_mem (ceSubgroup43.adjoint_mem hE₁) hE₂
  rw [AbelianPauliSubgroup.mem_iff, ceSubgroup43] at hmem
  rcases Finset.mem_image.mp hmem with ⟨p, _, hEq⟩
  by_cases hv : ceVec43 p.1 p.2 = 0
  · refine ⟨1, fun ψ φ ↦ ?_⟩
    have h1 : LinearMap.adjoint E₁ * E₂ = 1 := by rw [← hEq, hv, pauliZVec_zero]
    rw [h1]
    simp
  · refine ⟨0, fun ψ φ ↦ ?_⟩
    rw [zero_mul]
    have hnondeg := ceCode43_isNondegenerateError_ceVec43 p.1 p.2 hv
    rw [hEq] at hnondeg
    exact hnondeg ψ φ

private noncomputable def ceGen43 : Fin 2 → QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3 :=
  ![pauliZVec (ceVec43 1 0), pauliZVec (ceVec43 0 1)]

private lemma orderOf_ceZ1 : orderOf (pauliZVec (ceVec43 0 1) :
    QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨?_, fun m hmPos hmLt hpow ↦ ?_⟩
  · rw [pauliZ4_pow, pauliZ4_eq_one_iff]
    decide
  · rw [pauliZ4_pow, pauliZ4_eq_one_iff] at hpow
    have h1 := congr_fun hpow 1
    interval_cases m
    all_goals revert h1
    all_goals decide

end CounterexampleHelpers

section Counterexamples

/-- Concrete $d = 4$, $n = 3$ counterexample showing that Theorem V.3
(`deco5Eng.tex` lines 279–290) fails on composite qudit dimension $d$ when generator orders
$\mathrm{orderOf}(d_{l_i}) = d$ (or upper bounds $0 < k_i < \mathrm{orderOf}(d_{l_i})$) are not
enforced: here $Q$ is a nontrivial $((3, 2))_4$ CWS code, $D = \langle Z_0^2, Z_1 \rangle$ has
$D \setminus \{I\}$ nondegenerate and correctable on $Q$, $d_0 = Z_0^2$ and $d_1 = Z_1$
independently generate $D$, yet $\mathbb{D}(Q)$ fails to detect
$E = d_0^2 d_1^1 = Z_1 \in D_{l_0}^1$. -/
theorem exists_counterexample_detecta2 :
    ∃ (Q : CWSCode 4 3 3 2) (D : AbelianPauliSubgroup 4 3)
      (dGen : Fin 2 → QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3),
      Q.subspace ≠ ⊥ ∧
      (∀ F ∈ D, F ≠ 1 → IsNondegenerateError Q.subspace F) ∧
      CorrectsErrors Q.subspace D.carrier ∧
      (∀ i : Fin 2, dGen i ∈ D) ∧
      (∀ F ∈ D, ∃ k : Fin 2 → ℕ, (∀ i : Fin 2, k i < orderOf (dGen i)) ∧
        F = orderedProd fun i : Fin 2 ↦ dGen i ^ k i) ∧
      (∀ k : Fin 2 → ℕ, (orderedProd fun i : Fin 2 ↦ dGen i ^ k i) = 1 ↔
        ∀ i : Fin 2, orderOf (dGen i) ∣ k i) ∧
      ¬ DetectsErrors
          (errorOrbitSubspace 4 3 (generatorSliceSet dGen (fun _ ↦ 4) 0 1) Q.subspace)
          (generatorPuncturedSet dGen (fun _ ↦ 4) 0 1) := by
  classical
  have hord0 : orderOf (ceGen43 0) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · change pauliZVec (ceVec43 1 0) ^ 2 = 1
      rw [pauliZ4_pow, pauliZ4_eq_one_iff]
      decide
    · change pauliZVec (ceVec43 1 0) ≠ 1
      rw [ne_eq, pauliZ4_eq_one_iff]
      intro h0
      exact absurd (congr_fun h0 0) (by decide)
  have hord1 : orderOf (ceGen43 1) = 4 := orderOf_ceZ1
  refine ⟨ceCode43, ceSubgroup43, ceGen43, ceCode43_subspace_ne_bot,
    ceSubgroup43_nondeg, ceSubgroup43_corrects, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · rw [AbelianPauliSubgroup.mem_iff, ceSubgroup43]
      exact Finset.mem_image.mpr ⟨(1, 0), Finset.mem_univ _, rfl⟩
    · rw [AbelianPauliSubgroup.mem_iff, ceSubgroup43]
      exact Finset.mem_image.mpr ⟨(0, 1), Finset.mem_univ _, rfl⟩
  · intro F hF
    rw [AbelianPauliSubgroup.mem_iff, ceSubgroup43] at hF
    rcases Finset.mem_image.mp hF with ⟨⟨a, b⟩, _, rfl⟩
    refine ⟨![a.val, b.val], ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [hord0] using ZMod.val_lt a
      · simpa [hord1] using ZMod.val_lt b
    · change pauliZVec (ceVec43 a b) =
        pauliZVec (ceVec43 1 0) ^ a.val * (pauliZVec (ceVec43 0 1) ^ b.val * 1)
      rw [mul_one, pauliZ4_pow, pauliZ4_pow, pauliZVec_mul]
      congr 1
      ext j
      rcases j with ⟨j, hj⟩
      interval_cases j
      · simp [ceVec43, ZMod.val_one, mul_comm]
      · simp [ceVec43]
      · simp [ceVec43]
  · intro k
    change (pauliZVec (ceVec43 1 0) ^ k 0 * (pauliZVec (ceVec43 0 1) ^ k 1 * 1)) = 1 ↔
      ∀ i : Fin 2, orderOf (ceGen43 i) ∣ k i
    rw [mul_one, Fin.forall_fin_two, hord0, hord1, pauliZ4_pow, pauliZ4_pow, pauliZVec_mul,
      pauliZ4_eq_one_iff, funext_iff]
    constructor
    · intro hforall
      have h0 : (((2 * k 0 : ℕ) : ZMod 4)) = 0 := by
        simpa [ceVec43, ZMod.val_one, mul_comm] using hforall 0
      have h1 : (((k 1 : ℕ) : ZMod 4)) = 0 := by simpa [ceVec43] using hforall 1
      rw [ZMod.natCast_eq_zero_iff] at h0 h1
      exact ⟨by omega, h1⟩
    · rintro ⟨hk0, hk1⟩ j
      fin_cases j
      · have h0 : (((2 * k 0 : ℕ) : ZMod 4)) = 0 :=
          (ZMod.natCast_eq_zero_iff (2 * k 0) 4).2 (by omega)
        simpa [ceVec43, ZMod.val_one, mul_comm] using h0
      · have h1 : (((k 1 : ℕ) : ZMod 4)) = 0 := (ZMod.natCast_eq_zero_iff (k 1) 4).2 hk1
        simpa [ceVec43] using h1
      · simp [ceVec43]
  · intro hdet
    let E : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3 :=
      orderedProd fun i : Fin 2 ↦ ceGen43 i ^ ![2, 1] i
    let α₁ : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3 :=
      orderedProd fun i : Fin 2 ↦ ceGen43 i ^ ![1, 2] i
    let α₂ : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3 :=
      orderedProd fun i : Fin 2 ↦ ceGen43 i ^ ![1, 1] i
    have hE_z : E = pauliZVec (ceVec43 0 1) := by
      change (pauliZVec (ceVec43 1 0) ^ 2 * (pauliZVec (ceVec43 0 1) ^ 1 * 1)) =
        pauliZVec (ceVec43 0 1)
      rw [mul_one, pauliZ4_pow, pauliZ4_pow, pauliZVec_mul]
      congr 1
      decide
    have hα₁_z : α₁ = pauliZVec (ceVec43 1 2) := by
      change (pauliZVec (ceVec43 1 0) ^ 1 * (pauliZVec (ceVec43 0 1) ^ 2 * 1)) =
        pauliZVec (ceVec43 1 2)
      rw [mul_one, pauliZ4_pow, pauliZ4_pow, pauliZVec_mul]
      congr 1
      decide
    have hα₂_z : α₂ = pauliZVec (ceVec43 1 1) := by
      change (pauliZVec (ceVec43 1 0) ^ 1 * (pauliZVec (ceVec43 0 1) ^ 1 * 1)) =
        pauliZVec (ceVec43 1 1)
      rw [mul_one, pauliZ4_pow, pauliZ4_pow, pauliZVec_mul]
      congr 1
      decide
    have hE_mem : E ∈ generatorPuncturedSet ceGen43 (fun _ ↦ 4) 0 1 := by
      rw [mem_generatorPuncturedSet_iff, mem_generatorBoundedSet_iff,
        mem_generatorFixedCoordSet_iff]
      refine ⟨⟨![2, 1], by decide, rfl⟩, fun ⟨k, hk0, _, hkEq⟩ ↦ ?_⟩
      have hprod2 : (orderedProd fun i : Fin 2 ↦ ceGen43 i ^ k i) =
          pauliZVec (ceVec43 1 (k 1 : ZMod 4)) := by
        change (pauliZVec (ceVec43 1 0) ^ k 0 * (pauliZVec (ceVec43 0 1) ^ k 1 * 1)) =
          pauliZVec (ceVec43 1 (k 1 : ZMod 4))
        rw [mul_one, pauliZ4_pow, pauliZ4_pow, pauliZVec_mul]
        congr 1
        ext j
        rcases j with ⟨j, hj⟩
        interval_cases j
        · simp [ceVec43, hk0]
        · simp [ceVec43]
        · simp [ceVec43]
      have hvec := pauliZ4_inj (hE_z.symm.trans (hkEq.trans hprod2))
      have h0' : (0 : ZMod 4) = 2 := by simpa [ceVec43, ZMod.val_one] using congr_fun hvec 0
      exact absurd h0' (by decide)
    have hα₁_mem : α₁ ∈ generatorSliceSet ceGen43 (fun _ ↦ 4) 0 1 := by
      rw [mem_generatorSliceSet_iff, mem_generatorBoundedSet_iff, mem_generatorPuncturedSet_iff,
        mem_generatorBoundedSet_iff, mem_generatorFixedCoordSet_iff]
      exact ⟨⟨![1, 2], by decide, rfl⟩,
        fun ⟨_, hnot⟩ ↦ hnot ⟨![1, 2], rfl, by decide, rfl⟩⟩
    have hα₂_mem : α₂ ∈ generatorSliceSet ceGen43 (fun _ ↦ 4) 0 1 := by
      rw [mem_generatorSliceSet_iff, mem_generatorBoundedSet_iff, mem_generatorPuncturedSet_iff,
        mem_generatorBoundedSet_iff, mem_generatorFixedCoordSet_iff]
      exact ⟨⟨![1, 1], by decide, rfl⟩,
        fun ⟨_, hnot⟩ ↦ hnot ⟨![1, 1], rfl, by decide, rfl⟩⟩
    rcases hdet E hE_mem with ⟨c, hc⟩
    have hu_mem : α₁ (ceCode43.codeword 0) ∈
        errorOrbitSubspace 4 3 (generatorSliceSet ceGen43 (fun _ ↦ 4) 0 1) ceCode43.subspace :=
      apply_mem_errorOrbitSubspace hα₁_mem (ceCode43.codeword_mem_subspace 0)
    have hv_mem : α₂ (ceCode43.codeword 0) ∈
        errorOrbitSubspace 4 3 (generatorSliceSet ceGen43 (fun _ ↦ 4) 0 1) ceCode43.subspace :=
      apply_mem_errorOrbitSubspace hα₂_mem (ceCode43.codeword_mem_subspace 0)
    have hleft : ⟪α₁ (ceCode43.codeword 0), E (α₂ (ceCode43.codeword 0))⟫_ℂ = 1 := by
      have hadj1 : LinearMap.adjoint α₁ * (E * α₂) = 1 := by
        rw [hα₁_z, hE_z, hα₂_z, adjoint_pauliZVec_ce, pauliZVec_mul, pauliZVec_mul]
        have hv : (-ceVec43 1 2) + (ceVec43 0 1 + ceVec43 1 1) = 0 := by decide
        rw [hv, pauliZVec_zero]
      calc ⟪α₁ (ceCode43.codeword 0), E (α₂ (ceCode43.codeword 0))⟫_ℂ
          = ⟪ceCode43.codeword 0, (LinearMap.adjoint α₁ * (E * α₂)) (ceCode43.codeword 0)⟫_ℂ := by
              rw [← LinearMap.adjoint_inner_right]
              rfl
        _ = ⟪ceCode43.codeword 0, ceCode43.codeword 0⟫_ℂ := by
              rw [hadj1]
              rfl
        _ = 1 := ceCode43.inner_codeword_eq_ite 0 0
    have hright : ⟪α₁ (ceCode43.codeword 0), α₂ (ceCode43.codeword 0)⟫_ℂ = 0 := by
      have hadj_prod : LinearMap.adjoint α₁ * α₂ = pauliOp (1 : ℂ) (ceVec43 0 3) 0 := by
        rw [hα₁_z, hα₂_z, adjoint_pauliZVec_ce, pauliZVec_mul]
        have hv : (-ceVec43 1 2) + ceVec43 1 1 = ceVec43 0 3 := by decide
        rw [hv, pauliZVec_eq_pauliOp_ce]
      have horth :=
        ceCode43.inner_codeword_pauliOp_eq_zero (1 : ℂ) (ceVec43 0 3) 0 0 0 ⟨1, by decide⟩
      calc ⟪α₁ (ceCode43.codeword 0), α₂ (ceCode43.codeword 0)⟫_ℂ
          = ⟪ceCode43.codeword 0, (LinearMap.adjoint α₁ * α₂) (ceCode43.codeword 0)⟫_ℂ := by
              rw [← LinearMap.adjoint_inner_right]
              rfl
        _ = ⟪ceCode43.codeword 0, pauliOp (1 : ℂ) (ceVec43 0 3) 0 (ceCode43.codeword 0)⟫_ℂ := by
              rw [hadj_prod]
        _ = 0 := horth
    have hkl := hc ⟨α₁ (ceCode43.codeword 0), hu_mem⟩ ⟨α₂ (ceCode43.codeword 0), hv_mem⟩
    dsimp only at hkl
    rw [hleft, hright, mul_zero] at hkl
    exact one_ne_zero hkl

private noncomputable def ceZ1Subgroup43 : AbelianPauliSubgroup 4 3 := by
  classical
  exact
    { ops := (Finset.univ : Finset (ZMod 4)).image fun b ↦ pauliZVec (ceVec43 0 b)
      one_mem := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by
        have hz : ceVec43 0 0 = 0 := by decide
        rw [hz, pauliZVec_zero]⟩
      mul_mem := by
        rintro _ _ hx hy
        rcases Finset.mem_image.mp hx with ⟨b₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b₂, _, rfl⟩
        refine Finset.mem_image.mpr ⟨b₁ + b₂, Finset.mem_univ _, ?_⟩
        rw [pauliZVec_mul, ceVec43_add, zero_add]
      adjoint_mem := by
        rintro _ hx
        rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
        refine Finset.mem_image.mpr ⟨-b, Finset.mem_univ _, ?_⟩
        rw [adjoint_pauliZVec_ce, ceVec43_neg]
      isPauliOp_mem := by
        rintro _ hx
        rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
        exact isPauliOp_pauliZVec _
      commute_mem := by
        rintro _ _ hx hy
        rcases Finset.mem_image.mp hx with ⟨b₁, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b₂, _, rfl⟩
        rw [pauliZVec_mul, pauliZVec_mul, add_comm] }

private lemma ceZ1Subgroup43_subset_ceSubgroup43 :
    ∀ F ∈ ceZ1Subgroup43, F ∈ ceSubgroup43 := by
  classical
  rintro F hF
  rw [AbelianPauliSubgroup.mem_iff, ceZ1Subgroup43] at hF
  rcases Finset.mem_image.mp hF with ⟨b, _, rfl⟩
  rw [AbelianPauliSubgroup.mem_iff, ceSubgroup43]
  exact Finset.mem_image.mpr ⟨(0, b), Finset.mem_univ _, rfl⟩

private noncomputable def ceZ1Gen43 : Fin 1 → QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3 :=
  ![pauliZVec (ceVec43 0 1)]

/-- Concrete $d = 4$, $n = 3$ witness showing that Section VI (`deco5Eng.tex` line 304) writing
$0 < k_i < d - 1$ excludes the valid active exponent $k_0 = d - 1$: on the $((3, 2))_4$ CWS
code `ceCode43` with $D = \langle Z_1 \rangle$ and active generator $d_0 = Z_1$ of full order
$\mathrm{orderOf}(d_0) = 4 = d$, the nontrivial correctable error $E = d_0^{4 - 1} = Z_1^3$
satisfies $0 < 4 - 1 < \mathrm{orderOf}(d_0) = 4$ and belongs to `generatorBoundedSet` with
bound $d = 4$ (`deco5Eng.tex` line 280), while failing $4 - 1 < 4 - 1$ and lying outside
`generatorBoundedSet` with bound $d - 1 = 3$ (`deco5Eng.tex` line 304). -/
theorem exists_counterexample_step6_upper_bound :
    ∃ (Q : CWSCode 4 3 3 2) (D : AbelianPauliSubgroup 4 3)
      (dGen : Fin 1 → QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3)
      (E : QuditSpace 4 3 →ₗ[ℂ] QuditSpace 4 3),
      Q.subspace ≠ ⊥ ∧
      (∀ F ∈ D, F ≠ 1 → IsNondegenerateError Q.subspace F) ∧
      CorrectsErrors Q.subspace D.carrier ∧
      (∀ i : Fin 1, dGen i ∈ D ∧ orderOf (dGen i) = 4) ∧
      (∀ F ∈ D, ∃ k : Fin 1 → ℕ, (∀ i : Fin 1, k i < orderOf (dGen i)) ∧
        F = orderedProd fun i : Fin 1 ↦ dGen i ^ k i) ∧
      (∀ k : Fin 1 → ℕ, (orderedProd fun i : Fin 1 ↦ dGen i ^ k i) = 1 ↔
        ∀ i : Fin 1, orderOf (dGen i) ∣ k i) ∧
      E = dGen 0 ^ (4 - 1) ∧
      E ∈ D ∧
      E ≠ 1 ∧
      0 < 4 - 1 ∧
      4 - 1 < orderOf (dGen 0) ∧
      ¬ (4 - 1 < 4 - 1) ∧
      E ∈ generatorBoundedSet dGen (fun _ ↦ 4) ∧
      E ∉ generatorBoundedSet dGen (fun _ ↦ 4 - 1) := by
  classical
  have hord0 : orderOf (ceZ1Gen43 0) = 4 := orderOf_ceZ1
  have hmem0 : ceZ1Gen43 0 ∈ ceZ1Subgroup43 := by
    rw [AbelianPauliSubgroup.mem_iff, ceZ1Subgroup43]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
  refine ⟨ceCode43, ceZ1Subgroup43, ceZ1Gen43, ceZ1Gen43 0 ^ (4 - 1),
    ceCode43_subspace_ne_bot,
    fun F hF hFne ↦ ceSubgroup43_nondeg F (ceZ1Subgroup43_subset_ceSubgroup43 F hF) hFne,
      (fun E₁ hE₁ E₂ hE₂ ↦ ceSubgroup43_corrects E₁
        (ceZ1Subgroup43_subset_ceSubgroup43 E₁ hE₁) E₂
        (ceZ1Subgroup43_subset_ceSubgroup43 E₂ hE₂)),
      (fun i ↦ by
        fin_cases i
        exact ⟨hmem0, hord0⟩),
      ?_, ?_, rfl, pow_mem_abelianPauliSubgroup ceZ1Subgroup43 hmem0 (4 - 1), ?_,
      by decide, hord0.symm ▸ (by decide : 4 - 1 < 4), by decide, ?_, ?_⟩
  · intro F hF
    rw [AbelianPauliSubgroup.mem_iff, ceZ1Subgroup43] at hF
    rcases Finset.mem_image.mp hF with ⟨b, _, rfl⟩
    refine ⟨fun _ ↦ b.val, fun i ↦ ?_, ?_⟩
    · fin_cases i
      simpa [hord0] using ZMod.val_lt b
    · change pauliZVec (ceVec43 0 b) = pauliZVec (ceVec43 0 1) ^ b.val * 1
      rw [mul_one, pauliZ4_pow]
      congr 1
      ext j
      fin_cases j
      all_goals simp [ceVec43]
  · intro k
    change pauliZVec (ceVec43 0 1) ^ k 0 * 1 = 1 ↔ ∀ i : Fin 1, orderOf (ceZ1Gen43 i) ∣ k i
    rw [mul_one, Fin.forall_fin_one, hord0, pauliZ4_pow, pauliZ4_eq_one_iff, funext_iff]
    constructor
    · intro hforall
      have h1 : (((k 0 : ℕ) : ZMod 4)) = 0 := by simpa [ceVec43] using hforall 1
      exact (ZMod.natCast_eq_zero_iff (k 0) 4).1 h1
    · intro hk0 j
      fin_cases j
      · simp [ceVec43]
      · simpa [ceVec43] using (ZMod.natCast_eq_zero_iff (k 0) 4).2 hk0
      · simp [ceVec43]
  · change pauliZVec (ceVec43 0 1) ^ (4 - 1) ≠ 1
    rw [ne_eq, pauliZ4_pow, pauliZ4_eq_one_iff]
    intro h0
    have h1 : (((4 - 1 : ℕ) : ZMod 4)) = 0 := by
      simpa [ceVec43] using congr_fun h0 1
    exact absurd h1 (by decide)
  · rw [mem_generatorBoundedSet_iff]
    refine ⟨fun _ ↦ 4 - 1, by decide, ?_⟩
    simp [orderedProd_succ]
  · rw [mem_generatorBoundedSet_iff]
    rintro ⟨k, hk, hkEq⟩
    have hk0 := hk 0
    have hkEq' : pauliZVec (k 0 • ceVec43 0 1) = pauliZVec ((4 - 1) • ceVec43 0 1) := by
      simpa [orderedProd_succ, ceZ1Gen43, pauliZ4_pow] using hkEq.symm
    have h1 := congr_fun (pauliZ4_inj hkEq') 1
    have h1' : ((k 0 : ℕ) : ZMod 4) = (3 : ZMod 4) := by simpa [ceVec43] using h1
    have hk0_lt : k 0 < 3 := hk0.2
    interval_cases k 0
    all_goals revert h1'
    all_goals decide

/-- Concrete counterexample on `QuditSpace 2 1` ($\mathbb{C}^2$) showing that the subspace
symmetric-difference operation $A \triangle B = (A \cap B^\perp) \oplus (A^\perp \cap B)$
(`deco5Eng.tex` lines 176–179) is not associative without assuming pairwise commutativity of the
orthogonal projectors $P_A, P_B, P_C$ (`symmDiffSubspace_assoc`): for
$A = \mathbb{C}|0\rangle$, $B = \mathbb{C}|1\rangle$, and $C = \mathbb{C}(|0\rangle + |1\rangle)$,
$|0\rangle \in A \triangle (B \triangle C)$ whereas
$|0\rangle \notin (A \triangle B) \triangle C$. -/
theorem exists_counterexample_symmDiffSubspace_assoc :
    ∃ A B C : Submodule ℂ (QuditSpace 2 1),
      A ≠ ⊥ ∧ B ≠ ⊥ ∧ C ≠ ⊥ ∧
      symmDiffSubspace (symmDiffSubspace A B) C ≠ symmDiffSubspace A (symmDiffSubspace B C) := by
  let e0 : QuditSpace 2 1 := ket (fun _ : Fin 1 ↦ (0 : ZMod 2))
  let e1 : QuditSpace 2 1 := ket (fun _ : Fin 1 ↦ (1 : ZMod 2))
  let plus : QuditSpace 2 1 := e0 + e1
  let A : Submodule ℂ (QuditSpace 2 1) := Submodule.span ℂ {e0}
  let B : Submodule ℂ (QuditSpace 2 1) := Submodule.span ℂ {e1}
  let C : Submodule ℂ (QuditSpace 2 1) := Submodule.span ℂ {plus}
  have h01_ne : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ : Fin 1 ↦ (1 : ZMod 2)) := by
    intro h
    exact absurd (congr_fun h 0) (by decide)
  have he0_ne : e0 ≠ 0 := by
    intro h
    have hnorm : ‖e0‖ = 1 := norm_ket _
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have he1_ne : e1 ≠ 0 := by
    intro h
    have hnorm : ‖e1‖ = 1 := norm_ket _
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hplus_ne : plus ≠ 0 := by
    intro h
    have hc := congr_arg (fun ψ : QuditSpace 2 1 ↦ ψ.ofLp (fun _ ↦ 0)) h
    simp [plus, e0, e1, ket_apply, h01_ne] at hc
  have h01_inner : ⟪e0, e1⟫_ℂ = 0 := by
    rw [inner_ket_ket]
    simp [h01_ne]
  have h10_inner : ⟪e1, e0⟫_ℂ = 0 := by
    rw [inner_ket_ket]
    simp [h01_ne.symm]
  have h00_inner : ⟪e0, e0⟫_ℂ = 1 := by
    rw [inner_ket_ket]
    simp
  have h11_inner : ⟪e1, e1⟫_ℂ = 1 := by
    rw [inner_ket_ket]
    simp
  have horthAB : A ⟂ B := by
    rw [Submodule.isOrtho_iff_inner_eq]
    intro u hu v hv
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    rw [inner_smul_left, inner_smul_right, h01_inner, mul_zero, mul_zero]
  have hAB_top : symmDiffSubspace A B = ⊤ := by
    rw [symmDiffSubspace_eq_sup_of_orthogonal horthAB, eq_top_iff]
    intro ψ _
    have hdecomp := sum_inner_ket_smul_ket (d := 2) (n := 1) ψ
    have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) =
        {(fun _ ↦ 0), (fun _ ↦ 1)} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hx0 : x 0 = 0 ∨ x 0 = 1 := by
        have hlt : (x 0).val < 2 := ZMod.val_lt (x 0)
        have hcast : ((x 0).val : ZMod 2) = x 0 := ZMod.natCast_zmod_val (x 0)
        interval_cases (x 0).val
        · left
          simpa using hcast.symm
        · right
          simpa using hcast.symm
      rcases hx0 with hx0 | hx0
      · left
        ext i
        fin_cases i
        exact hx0
      · right
        ext i
        fin_cases i
        exact hx0
    rw [huniv, Finset.sum_insert (by simp [h01_ne]), Finset.sum_singleton] at hdecomp
    rw [← hdecomp]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have hBC_bot : symmDiffSubspace B C = ⊥ := by
    rw [symmDiffSubspace_def, sup_eq_bot_iff]
    refine ⟨eq_bot_iff.mpr fun x ⟨hxB, hxCp⟩ ↦ ?_, eq_bot_iff.mpr fun x ⟨hxBp, hxC⟩ ↦ ?_⟩
    · rcases Submodule.mem_span_singleton.mp hxB with ⟨b, rfl⟩
      have hinner : ⟪plus, b • e1⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span rfl) hxCp
      have hval : ⟪plus, b • e1⟫_ℂ = b := by
        rw [show plus = e0 + e1 from rfl, inner_add_left, inner_smul_right, inner_smul_right,
          h01_inner, h11_inner]
        ring
      rw [hval] at hinner
      simp [hinner]
    · rcases Submodule.mem_span_singleton.mp hxC with ⟨c, rfl⟩
      have hinner : ⟪e1, c • plus⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span rfl) hxBp
      have hval : ⟪e1, c • plus⟫_ℂ = c := by
        rw [inner_smul_right, show plus = e0 + e1 from rfl, inner_add_right, h10_inner, h11_inner]
        ring
      rw [hval] at hinner
      simp [hinner]
  have he0_mem_rhs : e0 ∈ symmDiffSubspace A (symmDiffSubspace B C) := by
    rw [hBC_bot, symmDiffSubspace_def]
    exact Submodule.mem_sup_left ⟨Submodule.subset_span rfl, by simp⟩
  have he0_not_mem_lhs : e0 ∉ symmDiffSubspace (symmDiffSubspace A B) C := by
    rw [hAB_top, symmDiffSubspace_def]
    intro hmem
    have hbot : (⊤ : Submodule ℂ (QuditSpace 2 1))ᗮ = ⊥ := Submodule.top_orthogonal_eq_bot
    rw [hbot, bot_inf_eq, sup_bot_eq, top_inf_eq] at hmem
    have hinner : ⟪plus, e0⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span rfl) hmem
    have hval : ⟪plus, e0⟫_ℂ = 1 := by
      rw [show plus = e0 + e1 from rfl, inner_add_left, h00_inner, h10_inner, add_zero]
    rw [hval] at hinner
    exact one_ne_zero hinner
  refine ⟨A, B, C,
    (Submodule.ne_bot_iff _).mpr ⟨e0, Submodule.subset_span rfl, he0_ne⟩,
    (Submodule.ne_bot_iff _).mpr ⟨e1, Submodule.subset_span rfl, he1_ne⟩,
    (Submodule.ne_bot_iff _).mpr ⟨plus, Submodule.subset_span rfl, hplus_ne⟩,
    fun hEq ↦ he0_not_mem_lhs (hEq.symm ▸ he0_mem_rhs)⟩

end Counterexamples

end Papers.arxiv_1204_2218
