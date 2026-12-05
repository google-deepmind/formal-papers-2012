module

public import Papers.arxiv_1204_2218.PauliGroup

import TauCeti.Data.ZMod.Pow

/-!
# Generalized $n$-Qudit Pauli Group $G_d^n$ and Scaled Pauli Error Operators

This module formalizes general $n$-qudit Weyl operators $\alpha Z^v X^u$ (`pauliOp`), their
multiplication, Hilbert-space adjoint, symplectic commutation, conjugation, unitarity, and
exponent-pair injectivity laws, together with the $n$-qudit Pauli group predicate `IsPauliOp`
($G_d^n = \langle X_l, Z_l, \omega_d^j I \rangle$) and general error predicate `IsScaledPauliOp`.

## Main declarations

- `Papers.arxiv_1204_2218.pauliOp`: scaled multi-qudit Weyl operator $\alpha Z^v X^u$.
- `Papers.arxiv_1204_2218.pauliOp_mul`, `Papers.arxiv_1204_2218.pauliOp_adjoint`,
  `Papers.arxiv_1204_2218.pauliOp_comm`, `Papers.arxiv_1204_2218.pauliOp_conj`,
  `Papers.arxiv_1204_2218.pauliOp_mem_unitary`, `Papers.arxiv_1204_2218.pauliOp_inj`:
  algebraic, symplectic, unitary, and uniqueness identities for `pauliOp`.
- `Papers.arxiv_1204_2218.IsPauliOp`, `Papers.arxiv_1204_2218.IsScaledPauliOp`:
  characterizations of elements of $G_d^n$ and scaled error operators $\alpha Z^v X^u$.
- `Papers.arxiv_1204_2218.exists_noncommuting_pauliOp_four_two`: non-vacuity witness showing
  $Z_0, X_0 \in G_4^2$ do not commute.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section II
  (lines 73–93 & 114).

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218


section WeylOperators

/-- General $n$-qudit Pauli operator $\alpha Z^v X^u$ on `QuditSpace d n`. -/
noncomputable def pauliOp {d n : ℕ} (α : ℂ) (v u : Fin n → ZMod d) :
    QuditSpace d n →ₗ[ℂ] QuditSpace d n :=
  α • (pauliZVec v * pauliXVec u)

/-- Unfolding identity for `pauliOp`. -/
lemma pauliOp_def {d n : ℕ} (α : ℂ) (v u : Fin n → ZMod d) :
    pauliOp α v u = α • (pauliZVec v * pauliXVec u) :=
  rfl

/-- Coordinate evaluation of `pauliOp α v u`. -/
@[simp, grind =]
lemma pauliOp_apply {d n : ℕ} (α : ℂ) (v u : Fin n → ZMod d)
    (ψ : QuditSpace d n) (x : Fin n → ZMod d) :
    (pauliOp α v u ψ).ofLp x =
      α * (stdPrimitiveRoot d ^ (∑ l : Fin n, v l * x l).val) * ψ.ofLp (x - u) := by
  rw [pauliOp_def, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_apply_eq_comp,
    pauliZVec_apply, pauliXVec_apply, mul_assoc]

/-- Action of $\alpha Z^v X^u$ on a computational basis ket $|x\rangle$. -/
@[simp, grind =]
lemma pauliOp_ket {d n : ℕ} (α : ℂ) (v u x : Fin n → ZMod d) :
    pauliOp α v u (ket x) =
      (α * stdPrimitiveRoot d ^ (∑ l : Fin n, v l * (x + u) l).val) • ket (x + u) := by
  rw [pauliOp_def, LinearMap.smul_apply, mul_apply_eq_comp, pauliXVec_ket, pauliZVec_ket,
    smul_smul]

/-- Identity representation: $1 \cdot Z^0 X^0 = I$. -/
@[simp, grind =]
lemma pauliOp_one_zero_zero (d n : ℕ) :
    pauliOp (1 : ℂ) (0 : Fin n → ZMod d) (0 : Fin n → ZMod d) = 1 := by
  simp [pauliOp_def]

/-- Scalar multiplication law for `pauliOp`. -/
@[simp, grind =]
lemma smul_pauliOp {d n : ℕ} (c α : ℂ) (v u : Fin n → ZMod d) :
    c • pauliOp α v u = pauliOp (c * α) v u := by
  rw [pauliOp_def, pauliOp_def, smul_smul]

/-- Multiplication law for $n$-qudit Pauli operators:
$(\alpha_1 Z^{v_1} X^{u_1})(\alpha_2 Z^{v_2} X^{u_2}) =
\alpha_1 \alpha_2 \omega_d^{-\sum_l u_{1,l} v_{2,l}} Z^{v_1 + v_2} X^{u_1 + u_2}$. -/
lemma pauliOp_mul {d n : ℕ} [NeZero d] (α₁ α₂ : ℂ) (v₁ u₁ v₂ u₂ : Fin n → ZMod d) :
    pauliOp α₁ v₁ u₁ * pauliOp α₂ v₂ u₂ =
      pauliOp (α₁ * α₂ * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val)
        (v₁ + v₂) (u₁ + u₂) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  ext ψ x
  simp only [mul_apply_eq_comp, pauliOp_apply, Pi.add_apply]
  rw [sub_sub]
  have hpow : stdPrimitiveRoot d ^ (∑ l : Fin n, v₁ l * x l).val *
      stdPrimitiveRoot d ^ (∑ l : Fin n, v₂ l * (x - u₁) l).val =
      stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val *
        stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l + v₂ l) * x l).val := by
    rw [← TauCeti.pow_val_add hω, ← TauCeti.pow_val_add hω]
    congr 2
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Pi.sub_apply]
    ring
  calc
    α₁ * stdPrimitiveRoot d ^ (∑ l : Fin n, v₁ l * x l).val *
        (α₂ * stdPrimitiveRoot d ^ (∑ l : Fin n, v₂ l * (x - u₁) l).val *
          ψ.ofLp (x - (u₁ + u₂)))
      = α₁ * α₂ * (stdPrimitiveRoot d ^ (∑ l : Fin n, v₁ l * x l).val *
          stdPrimitiveRoot d ^ (∑ l : Fin n, v₂ l * (x - u₁) l).val) *
          ψ.ofLp (x - (u₁ + u₂)) := by ring
    _ = α₁ * α₂ * (stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val *
          stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l + v₂ l) * x l).val) *
          ψ.ofLp (x - (u₁ + u₂)) := by rw [hpow]
    _ = α₁ * α₂ * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val *
          stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l + v₂ l) * x l).val *
          ψ.ofLp (x - (u₁ + u₂)) := by ring

/-- Hilbert-space adjoint of $\alpha Z^v X^u$:
$(\alpha Z^v X^u)^\dagger = \overline{\alpha}\, \omega_d^{-\sum_l u_l v_l} Z^{-v} X^{-u}$. -/
lemma pauliOp_adjoint {d n : ℕ} [NeZero d] (α : ℂ) (v u : Fin n → ZMod d) :
    LinearMap.adjoint (pauliOp α v u) =
      pauliOp (star α * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val) (-v) (-u) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  have hstar : star (stdPrimitiveRoot d) = (stdPrimitiveRoot d)⁻¹ :=
    (Complex.inv_eq_conj (norm_stdPrimitiveRoot d)).symm
  ext φ : 1
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [LinearMap.adjoint_inner_right]
  have hlhs : ⟪pauliOp α v u ψ, φ⟫_ℂ =
      ∑ x : Fin n → ZMod d,
        star (α * stdPrimitiveRoot d ^ (∑ l : Fin n, v l * x l).val * ψ.ofLp (x - u)) *
          φ.ofLp x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [pauliOp_apply]
    ring
  have hrhs : ⟪ψ, pauliOp (star α * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val)
      (-v) (-u) φ⟫_ℂ =
      ∑ y : Fin n → ZMod d,
        star (ψ.ofLp y) * (star α * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val *
          stdPrimitiveRoot d ^ (∑ l : Fin n, (-v) l * y l).val * φ.ofLp (y + u)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [pauliOp_apply, sub_neg_eq_add]
    ring
  rw [hlhs, hrhs]
  have hbij : ∑ x : Fin n → ZMod d,
      star (α * stdPrimitiveRoot d ^ (∑ l : Fin n, v l * x l).val * ψ.ofLp (x - u)) *
        φ.ofLp x =
      ∑ y : Fin n → ZMod d,
      star (α * stdPrimitiveRoot d ^ (∑ l : Fin n, v l * (y + u) l).val * ψ.ofLp y) *
        φ.ofLp (y + u) := by
    refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun x ↦ ?_
    simp
  rw [hbij]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [star_mul, star_pow, hstar, inv_pow, RCLike.star_def, Pi.neg_apply]
  have hinv : (stdPrimitiveRoot d ^ (∑ l : Fin n, v l * (y + u) l).val)⁻¹ =
      stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val *
        stdPrimitiveRoot d ^ (∑ l : Fin n, -v l * y l).val := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← TauCeti.pow_val_add hω, ← TauCeti.pow_val_add hω]
    have hsum : (∑ l : Fin n, v l * (y + u) l) +
        ((∑ l : Fin n, -(u l * v l)) + ∑ l : Fin n, -v l * y l) = 0 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [Pi.add_apply]
      ring
    rw [hsum, ZMod.val_zero, pow_zero]
  rw [hinv]
  ring

/-- Symplectic commutation relation between any two scaled $n$-qudit Pauli operators:
$(\alpha_1 Z^{v_1} X^{u_1})(\alpha_2 Z^{v_2} X^{u_2}) =
\omega_d^{\sum_l (v_{1,l} u_{2,l} - u_{1,l} v_{2,l})}
(\alpha_2 Z^{v_2} X^{u_2})(\alpha_1 Z^{v_1} X^{u_1})$. -/
lemma pauliOp_comm {d n : ℕ} [NeZero d] (α₁ α₂ : ℂ) (v₁ u₁ v₂ u₂ : Fin n → ZMod d) :
    pauliOp α₁ v₁ u₁ * pauliOp α₂ v₂ u₂ =
      (stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l * u₂ l - u₁ l * v₂ l)).val) •
        (pauliOp α₂ v₂ u₂ * pauliOp α₁ v₁ u₁) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  rw [pauliOp_mul, pauliOp_mul, smul_pauliOp, add_comm v₁ v₂, add_comm u₁ u₂]
  congr 1
  have hpow : stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l * u₂ l - u₁ l * v₂ l)).val *
      stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₂ l * v₁ l)).val =
      stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val := by
    rw [← TauCeti.pow_val_add hω]
    congr 2
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  calc
    α₁ * α₂ * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val
      = α₁ * α₂ * (stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l * u₂ l - u₁ l * v₂ l)).val *
          stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₂ l * v₁ l)).val) := by rw [hpow]
    _ = stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l * u₂ l - u₁ l * v₂ l)).val *
          (α₂ * α₁ * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₂ l * v₁ l)).val) := by ring

/-- Conjugation of one scaled Pauli operator by another:
$(\alpha_1 Z^{v_1} X^{u_1}) (\alpha_2 Z^{v_2} X^{u_2}) (\alpha_1 Z^{v_1} X^{u_1})^\dagger =
\alpha_1 \overline{\alpha_1}\, \omega_d^{\sum_l (v_{1,l} u_{2,l} - u_{1,l} v_{2,l})}
(\alpha_2 Z^{v_2} X^{u_2})$. -/
lemma pauliOp_conj {d n : ℕ} [NeZero d] (α₁ α₂ : ℂ) (v₁ u₁ v₂ u₂ : Fin n → ZMod d) :
    pauliOp α₁ v₁ u₁ * pauliOp α₂ v₂ u₂ * LinearMap.adjoint (pauliOp α₁ v₁ u₁) =
      (α₁ * star α₁ * stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l * u₂ l - u₁ l * v₂ l)).val) •
        pauliOp α₂ v₂ u₂ := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  rw [pauliOp_adjoint, pauliOp_mul, pauliOp_mul, smul_pauliOp]
  have hv : v₁ + v₂ + -v₁ = v₂ := by abel
  have hu : u₁ + u₂ + -u₁ = u₂ := by abel
  rw [hv, hu]
  congr 1
  have hpow : stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val *
      stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₁ l)).val *
      stdPrimitiveRoot d ^ (∑ l : Fin n, -((u₁ + u₂) l * (-v₁) l)).val =
      stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l * u₂ l - u₁ l * v₂ l)).val := by
    rw [← TauCeti.pow_val_add hω, ← TauCeti.pow_val_add hω]
    congr 2
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
  calc
    α₁ * α₂ * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val *
        (star α₁ * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₁ l)).val) *
        stdPrimitiveRoot d ^ (∑ l : Fin n, -((u₁ + u₂) l * (-v₁) l)).val
      = α₁ * star α₁ * (stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₂ l)).val *
          stdPrimitiveRoot d ^ (∑ l : Fin n, -(u₁ l * v₁ l)).val *
          stdPrimitiveRoot d ^ (∑ l : Fin n, -((u₁ + u₂) l * (-v₁) l)).val) * α₂ := by ring
    _ = α₁ * star α₁ *
          stdPrimitiveRoot d ^ (∑ l : Fin n, (v₁ l * u₂ l - u₁ l * v₂ l)).val * α₂ := by rw [hpow]

/-- Unitarity of $\alpha Z^v X^u$ whenever $\|\alpha\| = 1$. -/
lemma pauliOp_mem_unitary {d n : ℕ} [NeZero d] {α : ℂ} (hα : ‖α‖ = 1)
    (v u : Fin n → ZMod d) :
    pauliOp α v u ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  have hmul : α * star α = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα]
    norm_num
  have hmul' : star α * α = 1 := by rw [mul_comm, hmul]
  rw [Unitary.mem_iff]
  change LinearMap.adjoint (pauliOp α v u) * pauliOp α v u = 1 ∧
    pauliOp α v u * LinearMap.adjoint (pauliOp α v u) = 1
  rw [pauliOp_adjoint, pauliOp_mul, pauliOp_mul]
  have hexp : (∑ l : Fin n, -(u l * v l)) + ∑ l : Fin n, -((-u) l * v l) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ ↦ by simp
  have hexp' : (∑ l : Fin n, -(u l * (-v) l)) + ∑ l : Fin n, -(u l * v l) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun l _ ↦ by simp
  refine ⟨?_, ?_⟩
  · have hscalar : star α * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val * α *
        stdPrimitiveRoot d ^ (∑ l : Fin n, -((-u) l * v l)).val = 1 := by
      calc
        star α * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val * α *
            stdPrimitiveRoot d ^ (∑ l : Fin n, -((-u) l * v l)).val
          = (star α * α) * (stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val *
              stdPrimitiveRoot d ^ (∑ l : Fin n, -((-u) l * v l)).val) := by ring
        _ = 1 := by
          rw [hmul', one_mul, ← TauCeti.pow_val_add hω, hexp, ZMod.val_zero, pow_zero]
    rw [hscalar, neg_add_cancel, neg_add_cancel, pauliOp_one_zero_zero]
  · have hscalar : α * (star α * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val) *
        stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * (-v) l)).val = 1 := by
      calc
        α * (star α * stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val) *
            stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * (-v) l)).val
          = (α * star α) * (stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * (-v) l)).val *
              stdPrimitiveRoot d ^ (∑ l : Fin n, -(u l * v l)).val) := by ring
        _ = 1 := by
          rw [hmul, one_mul, ← TauCeti.pow_val_add hω, hexp', ZMod.val_zero, pow_zero]
    rw [hscalar, add_neg_cancel, add_neg_cancel, pauliOp_one_zero_zero]

/-- Injectivity of the Weyl exponent pair $(v, u)$ for nonzero scalar multiples $\alpha Z^v X^u$. -/
lemma pauliOp_inj {d n : ℕ} [NeZero d] {α₁ α₂ : ℂ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    {v₁ u₁ v₂ u₂ : Fin n → ZMod d}
    (heq : pauliOp α₁ v₁ u₁ = pauliOp α₂ v₂ u₂) :
    v₁ = v₂ ∧ u₁ = u₂ := by
  have h0 := congr_arg (fun T ↦ T (ket 0)) heq
  simp only [pauliOp_ket, zero_add] at h0
  have hu : u₁ = u₂ := by
    have hcoord := congr_arg (fun ψ : QuditSpace d n ↦ ψ.ofLp u₁) h0
    simp only [PiLp.smul_apply, smul_eq_mul, ket_apply, ↓reduceIte, mul_one] at hcoord
    by_contra hne
    have hne' : u₁ ≠ u₂ := hne
    have hzero : α₁ * stdPrimitiveRoot d ^ (∑ x : Fin n, v₁ x * u₁ x).val = 0 := by
      simpa [hne'] using hcoord
    rcases mul_eq_zero.mp hzero with rfl | hpow
    · exact hα₁ rfl
    · exact pow_ne_zero _ ((isPrimitiveRoot_stdPrimitiveRoot d).ne_zero (NeZero.ne d)) hpow
  subst hu
  refine ⟨?_, rfl⟩
  have hcancel := congr_arg (· * pauliXVec (-u₁)) heq
  simp only [pauliOp_def, smul_mul_assoc, mul_assoc, pauliXVec_mul, add_neg_cancel,
    pauliXVec_zero, mul_one] at hcancel
  have hscalar : α₁ = α₂ := by
    have hk0 := congr_arg (fun T ↦ (T (ket 0)).ofLp 0) hcancel
    simpa using hk0
  subst hscalar
  ext l
  let e : Fin n → ZMod d := Pi.single l 1
  have hkl := congr_arg (fun T ↦ (T (ket e)).ofLp e) hcancel
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, pauliZVec_ket, ket_apply,
    ↓reduceIte, mul_one] at hkl
  have h1 := mul_left_cancel₀ hα₁ hkl
  have hsum (v : Fin n → ZMod d) : (∑ x : Fin n, v x * e x) = v l := by
    rw [Finset.sum_eq_single l]
    · simp [e]
    · intro x _ hxl
      simp [e, hxl]
    · simp
  rw [hsum v₁, hsum v₂] at h1
  exact ZMod.val_injective d ((isPrimitiveRoot_stdPrimitiveRoot d).pow_inj
    (ZMod.val_lt (v₁ l)) (ZMod.val_lt (v₂ l)) h1)

end WeylOperators

section PauliGroupPredicates

/-- Predicate asserting that an operator belongs to the $n$-qudit Pauli group
$G_d^n = \langle X_l, Z_l, \omega_d^j I \rangle$. -/
def IsPauliOp {d n : ℕ} (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n) : Prop :=
  ∃ (j : ZMod d) (v u : Fin n → ZMod d), E = pauliOp (stdPrimitiveRoot d ^ j.val) v u

/-- Unfolding characterization of `IsPauliOp`. -/
@[simp, grind =]
lemma isPauliOp_iff {d n : ℕ} (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    IsPauliOp E ↔ ∃ (j : ZMod d) (v u : Fin n → ZMod d),
      E = pauliOp (stdPrimitiveRoot d ^ j.val) v u :=
  Iff.rfl

/-- Predicate asserting that an operator has the scaled Pauli form $\alpha Z^v X^u$
($\alpha \in \mathbb{C}$, $v, u : \mathrm{Fin}\,n \to \mathrm{ZMod}\,d$). -/
def IsScaledPauliOp {d n : ℕ} (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n) : Prop :=
  ∃ (α : ℂ) (v u : Fin n → ZMod d), E = pauliOp α v u

/-- Unfolding characterization of `IsScaledPauliOp`. -/
@[simp, grind =]
lemma isScaledPauliOp_iff {d n : ℕ} (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    IsScaledPauliOp E ↔ ∃ (α : ℂ) (v u : Fin n → ZMod d), E = pauliOp α v u :=
  Iff.rfl

/-- Every element of $G_d^n$ is a scaled Pauli operator. -/
lemma IsPauliOp.isScaledPauliOp {d n : ℕ}
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hE : IsPauliOp E) :
    IsScaledPauliOp E := by
  rcases hE with ⟨j, v, u, rfl⟩
  exact ⟨_, v, u, rfl⟩

/-- Every element of $G_d^n$ is unitary. -/
lemma IsPauliOp.mem_unitary {d n : ℕ} [NeZero d]
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (hE : IsPauliOp E) :
    E ∈ unitary (QuditSpace d n →ₗ[ℂ] QuditSpace d n) := by
  rcases hE with ⟨j, v, u, rfl⟩
  refine pauliOp_mem_unitary ?_ v u
  rw [norm_pow, norm_stdPrimitiveRoot, one_pow]

/-- The identity operator belongs to $G_d^n$. -/
lemma isPauliOp_one (d n : ℕ) :
    IsPauliOp (1 : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :=
  ⟨0, 0, 0, by simp⟩

/-- Every `pauliOp (stdPrimitiveRoot d ^ j.val) v u` belongs to $G_d^n$. -/
lemma isPauliOp_pauliOp {d n : ℕ} (j : ZMod d) (v u : Fin n → ZMod d) :
    IsPauliOp (pauliOp (stdPrimitiveRoot d ^ j.val) v u) :=
  ⟨j, v, u, rfl⟩

/-- Every $Z^v$ belongs to $G_d^n$. -/
lemma isPauliOp_pauliZVec {d n : ℕ} (v : Fin n → ZMod d) :
    IsPauliOp (pauliZVec v) :=
  ⟨0, v, 0, by simp [pauliOp_def]⟩

/-- Every $X^u$ belongs to $G_d^n$. -/
lemma isPauliOp_pauliXVec {d n : ℕ} (u : Fin n → ZMod d) :
    IsPauliOp (pauliXVec u) :=
  ⟨0, 0, u, by simp [pauliOp_def]⟩

/-- Every single-site shift $X_l$ belongs to $G_d^n$. -/
lemma isPauliOp_pauliX (d n : ℕ) (l : Fin n) :
    IsPauliOp (pauliX d n l) := by
  rw [pauliX_eq_pauliXVec_single]
  exact isPauliOp_pauliXVec _

/-- Every single-site phase $Z_l$ belongs to $G_d^n$. -/
lemma isPauliOp_pauliZ (d n : ℕ) (l : Fin n) :
    IsPauliOp (pauliZ d n l) := by
  rw [pauliZ_eq_pauliZVec_single]
  exact isPauliOp_pauliZVec _

/-- Every phase-shifted identity $\omega_d^j I$ belongs to $G_d^n$. -/
lemma isPauliOp_root_smul_one (d n : ℕ) (j : ZMod d) :
    IsPauliOp ((stdPrimitiveRoot d ^ j.val) • (1 : QuditSpace d n →ₗ[ℂ] QuditSpace d n)) :=
  ⟨j, 0, 0, by simp [pauliOp_def]⟩

/-- Closure of $G_d^n$ under multiplication. -/
lemma IsPauliOp.mul {d n : ℕ} [NeZero d]
    {E₁ E₂ : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (h₁ : IsPauliOp E₁) (h₂ : IsPauliOp E₂) :
    IsPauliOp (E₁ * E₂) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  rcases h₁ with ⟨j₁, v₁, u₁, rfl⟩
  rcases h₂ with ⟨j₂, v₂, u₂, rfl⟩
  rw [pauliOp_mul, ← TauCeti.pow_val_add hω, ← TauCeti.pow_val_add hω]
  exact ⟨j₁ + j₂ + ∑ l : Fin n, -(u₁ l * v₂ l), v₁ + v₂, u₁ + u₂, rfl⟩

/-- Closure of $G_d^n$ under Hilbert-space adjoint. -/
lemma IsPauliOp.adjoint {d n : ℕ} [NeZero d]
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (h : IsPauliOp E) :
    IsPauliOp (LinearMap.adjoint E) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  have hstar : star (stdPrimitiveRoot d) = (stdPrimitiveRoot d)⁻¹ :=
    (Complex.inv_eq_conj (norm_stdPrimitiveRoot d)).symm
  rcases h with ⟨j, v, u, rfl⟩
  rw [pauliOp_adjoint, star_pow, hstar, ← TauCeti.pow_val_neg_one hω,
    ← TauCeti.pow_val_mul hω, ← TauCeti.pow_val_add hω]
  exact ⟨(-1 : ZMod d) * j + ∑ l : Fin n, -(u l * v l), -v, -u, rfl⟩

/-- Closure of `IsScaledPauliOp` under multiplication. -/
lemma IsScaledPauliOp.mul {d n : ℕ} [NeZero d]
    {E₁ E₂ : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (h₁ : IsScaledPauliOp E₁) (h₂ : IsScaledPauliOp E₂) :
    IsScaledPauliOp (E₁ * E₂) := by
  rcases h₁ with ⟨α₁, v₁, u₁, rfl⟩
  rcases h₂ with ⟨α₂, v₂, u₂, rfl⟩
  rw [pauliOp_mul]
  exact ⟨_, _, _, rfl⟩

/-- Closure of `IsScaledPauliOp` under Hilbert-space adjoint. -/
lemma IsScaledPauliOp.adjoint {d n : ℕ} [NeZero d]
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (h : IsScaledPauliOp E) :
    IsScaledPauliOp (LinearMap.adjoint E) := by
  rcases h with ⟨α, v, u, rfl⟩
  rw [pauliOp_adjoint]
  exact ⟨_, _, _, rfl⟩

/-- Any two scaled Pauli operators commute up to a root-of-unity scalar factor
$\omega_d^k \in \mathbb{C}$. -/
lemma exists_commute_phase_of_isScaledPauliOp {d n : ℕ} [NeZero d]
    {E₁ E₂ : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (h₁ : IsScaledPauliOp E₁) (h₂ : IsScaledPauliOp E₂) :
    ∃ k : ZMod d, E₁ * E₂ = (stdPrimitiveRoot d ^ k.val) • (E₂ * E₁) := by
  rcases h₁ with ⟨α₁, v₁, u₁, rfl⟩
  rcases h₂ with ⟨α₂, v₂, u₂, rfl⟩
  exact ⟨∑ l : Fin n, (v₁ l * u₂ l - u₁ l * v₂ l), pauliOp_comm α₁ α₂ v₁ u₁ v₂ u₂⟩

/-- Closure of $G_d^n$ under natural-number powers. -/
lemma IsPauliOp.pow {d n : ℕ} [NeZero d]
    {E : QuditSpace d n →ₗ[ℂ] QuditSpace d n} (h : IsPauliOp E) :
    ∀ r : ℕ, IsPauliOp (E ^ r)
  | 0 => by
    rw [pow_zero]
    exact isPauliOp_one d n
  | r + 1 => by
    rw [pow_succ]
    exact (h.pow r).mul h

/-- Finite set of all operators in the $n$-qudit Pauli group $G_d^n$. -/
noncomputable def pauliGroupFinset (d n : ℕ) [NeZero d] :
    Finset (QuditSpace d n →ₗ[ℂ] QuditSpace d n) := by
  classical
  exact (Finset.univ : Finset (ZMod d × (Fin n → ZMod d) × (Fin n → ZMod d))).image
    fun p ↦ pauliOp (stdPrimitiveRoot d ^ p.1.val) p.2.1 p.2.2

/-- Membership characterization for `pauliGroupFinset`: an operator belongs to
`pauliGroupFinset d n` if and only if it belongs to $G_d^n$. -/
lemma mem_pauliGroupFinset_iff {d n : ℕ} [NeZero d]
    (E : QuditSpace d n →ₗ[ℂ] QuditSpace d n) :
    E ∈ pauliGroupFinset d n ↔ IsPauliOp E := by
  classical
  simp only [pauliGroupFinset, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
    isPauliOp_iff]
  exact ⟨fun ⟨j, v, u, h⟩ ↦ ⟨j, v, u, h.symm⟩, fun ⟨j, v, u, h⟩ ↦ ⟨j, v, u, h.symm⟩⟩

/-- Any two $n$-qudit Pauli operators fixing the same nonzero state $|\psi\rangle \ne 0$
commute. -/
lemma commute_of_isPauliOp_apply_eq_self {d n : ℕ} [NeZero d]
    {ψ : QuditSpace d n} (hψ : ψ ≠ 0)
    {a b : QuditSpace d n →ₗ[ℂ] QuditSpace d n}
    (ha : IsPauliOp a) (hb : IsPauliOp b)
    (haψ : a ψ = ψ) (hbψ : b ψ = ψ) :
    a * b = b * a := by
  rcases exists_commute_phase_of_isScaledPauliOp ha.isScaledPauliOp hb.isScaledPauliOp with
    ⟨k, hk⟩
  have happ := congr_arg (fun T : QuditSpace d n →ₗ[ℂ] QuditSpace d n ↦ T ψ) hk
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, haψ, hbψ] at happ
  have hsub : ((1 : ℂ) - stdPrimitiveRoot d ^ k.val) • ψ = 0 := by
    rw [sub_smul, one_smul, ← happ, sub_self]
  rcases smul_eq_zero.mp hsub with h0 | hψ0
  · have h1 : stdPrimitiveRoot d ^ k.val = 1 := (sub_eq_zero.mp h0).symm
    rw [hk, h1, one_smul]
  · exact absurd hψ0 hψ

/-- Non-vacuity witness: for $d = 4$, $n = 2$, the operators $Z_0$ and $X_0$ belong to $G_4^2$
and fail to commute. -/
theorem exists_noncommuting_pauliOp_four_two :
    ∃ E₁ E₂ : QuditSpace 4 2 →ₗ[ℂ] QuditSpace 4 2,
      IsPauliOp E₁ ∧ IsPauliOp E₂ ∧ E₁ * E₂ ≠ E₂ * E₁ := by
  refine ⟨pauliZ 4 2 0, pauliX 4 2 0, isPauliOp_pauliZ 4 2 0, isPauliOp_pauliX 4 2 0, ?_⟩
  intro hcomm
  have hmul := pauliZ_mul_pauliX_same 4 2 0
  rw [hcomm] at hmul
  have hket := congr_arg (fun T ↦ T (ket 0)) hmul
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, pauliZ_ket, pauliX_ket,
    Pi.zero_apply, ZMod.val_zero, pow_zero, one_smul] at hket
  have hne : stdPrimitiveRoot 4 ≠ 1 := stdPrimitiveRoot_ne_one (by decide)
  have hsub : (stdPrimitiveRoot 4 - 1) • ket (d := 4) (digitShift (0 : Fin 2) 1 0) = 0 := by
    rw [sub_smul, one_smul, ← hket, sub_self]
  rcases smul_eq_zero.mp hsub with h0 | hk
  · exact hne (sub_eq_zero.mp h0)
  · have hnorm : ‖ket (d := 4) (digitShift (0 : Fin 2) 1 0)‖ = ‖(0 : QuditSpace 4 2)‖ :=
      congr_arg norm hk
    rw [norm_ket, norm_zero] at hnorm
    exact one_ne_zero hnorm

end PauliGroupPredicates

end Papers.arxiv_1204_2218
