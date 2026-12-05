module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Data.ZMod.Pow

/-!
# Generalized $d$-ary Single-Site and Multi-Qudit Pauli Operators

This module formalizes the $n$-qudit Hilbert space
$\mathcal{H}_{d,n} = \ell^2(\mathrm{Fin}\,n \to \mathrm{ZMod}\,d, \mathbb{C})$ (`QuditSpace`),
the standard primitive $d$-th root of unity $\omega_d = \exp(2\pi i / d)$ (`stdPrimitiveRoot`),
computational basis kets $|x\rangle$ (`ket`), modular digit shifts (`digitShift`), single-site
shift and phase operators $X_l$ and $Z_l$ (`pauliX`, `pauliZ`), and multi-qudit operators $X^u$ and
$Z^v$ (`pauliXVec`, `pauliZVec`).

## Main declarations

- `Papers.arxiv_1204_2218.stdPrimitiveRoot`,
  `Papers.arxiv_1204_2218.isPrimitiveRoot_stdPrimitiveRoot`: standard complex primitive $d$-th
  root of unity $\omega_d = \exp(2\pi i / d)$.
- `Papers.arxiv_1204_2218.QuditSpace`, `Papers.arxiv_1204_2218.ket`: $n$-qudit Hilbert space
  $\ell^2(\mathrm{Fin}\,n \to \mathrm{ZMod}\,d, \mathbb{C})$ and orthonormal computational basis
  kets $|x\rangle$.
- `Papers.arxiv_1204_2218.digitShift`, `Papers.arxiv_1204_2218.pauliX`,
  `Papers.arxiv_1204_2218.pauliZ`: coordinate shift by $+1 \pmod d$ and phase shift by
  $\omega_d^{x_l}$ with $X_l^d = Z_l^d = I$ and $Z_l X_l = \omega_d X_l Z_l$.
- `Papers.arxiv_1204_2218.pauliXVec`, `Papers.arxiv_1204_2218.pauliZVec`: multi-qudit shift
  and phase operators $X^u = \prod_l X_l^{u_l}$ and $Z^v = \prod_l Z_l^{v_l}$.

## Source correspondence

- `deco5Eng.tex` (`arXiv:1204.2218v1`), Section II (lines 73–93).

## Formalization notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1204_2218

section PrimitiveRoot

/-- Standard complex exponential $\omega_d = \exp(2\pi i / d) \in \mathbb{C}$
(`deco5Eng.tex` Section II, line 73), which is a primitive $d$-th root of unity when $d \ne 0$
(and equals $1$ at $d = 0$). -/
noncomputable def stdPrimitiveRoot (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / d)

/-- Unfolding identity for `stdPrimitiveRoot`. -/
lemma stdPrimitiveRoot_def (d : ℕ) :
    stdPrimitiveRoot d = Complex.exp (2 * Real.pi * Complex.I / d) := rfl

/-- Evaluation of `stdPrimitiveRoot` at $d = 0$. -/
@[simp, grind =]
lemma stdPrimitiveRoot_zero : stdPrimitiveRoot 0 = 1 := by
  simp [stdPrimitiveRoot_def]

/-- Evaluation of `stdPrimitiveRoot` at $d = 1$. -/
@[simp, grind =]
lemma stdPrimitiveRoot_one : stdPrimitiveRoot 1 = 1 := by
  simp [stdPrimitiveRoot_def, Complex.exp_two_pi_mul_I]

/-- Unit-modulus identity $\|\omega_d\| = 1$ for every $d \in \mathbb{N}$. -/
@[simp, grind =]
lemma norm_stdPrimitiveRoot (d : ℕ) : ‖stdPrimitiveRoot d‖ = 1 := by
  rw [stdPrimitiveRoot_def]
  have h : 2 * Real.pi * Complex.I / (d : ℂ) = ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- When $d \ne 0$, `stdPrimitiveRoot d` is a primitive $d$-th root of unity in $\mathbb{C}$. -/
lemma isPrimitiveRoot_stdPrimitiveRoot (d : ℕ) [NeZero d] :
    IsPrimitiveRoot (stdPrimitiveRoot d) d :=
  Complex.isPrimitiveRoot_exp d (NeZero.ne d)

/-- For $d > 1$, the standard primitive $d$-th root of unity $\exp(2\pi i / d)$ is not $1$. -/
lemma stdPrimitiveRoot_ne_one {d : ℕ} (hd : 1 < d) : stdPrimitiveRoot d ≠ 1 := by
  let _ : NeZero d := ⟨(zero_lt_one.trans hd).ne'⟩
  exact (isPrimitiveRoot_stdPrimitiveRoot d).ne_one hd

end PrimitiveRoot

section QuditBasis

/-- The $n$-qudit Hilbert space $\ell^2(\mathrm{Fin}\,n \to \mathrm{ZMod}\,d, \mathbb{C})$. -/
abbrev QuditSpace (d n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → ZMod d)

/-- Computational basis ket $|x\rangle \in \mathrm{QuditSpace}\,d\,n$ indexed by
$x : \mathrm{Fin}\,n \to \mathrm{ZMod}\,d$. -/
noncomputable def ket {d n : ℕ} (x : Fin n → ZMod d) : QuditSpace d n :=
  EuclideanSpace.single x (1 : ℂ)

/-- Unfolding identity for `ket`. -/
lemma ket_def {d n : ℕ} (x : Fin n → ZMod d) :
    ket x = EuclideanSpace.single x (1 : ℂ) :=
  rfl

/-- Coordinate evaluation of a computational basis ket $|x\rangle$. -/
@[simp, grind =]
lemma ket_apply {d n : ℕ} (x y : Fin n → ZMod d) :
    (ket x).ofLp y = if y = x then 1 else 0 := by
  simp [ket_def]

/-- Left inner product with a computational basis ket: $\langle x \mid \psi \rangle = \psi(x)$. -/
@[simp, grind =]
lemma inner_ket_left {d n : ℕ} [NeZero d] (x : Fin n → ZMod d) (ψ : QuditSpace d n) :
    ⟪ket x, ψ⟫_ℂ = ψ.ofLp x := by
  rw [ket_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Right inner product with a computational basis ket:
$\langle \psi \mid x \rangle = \overline{\psi(x)}$. -/
@[simp, grind =]
lemma inner_ket_right {d n : ℕ} [NeZero d] (ψ : QuditSpace d n) (x : Fin n → ZMod d) :
    ⟪ψ, ket x⟫_ℂ = starRingEnd ℂ (ψ.ofLp x) := by
  rw [ket_def, EuclideanSpace.inner_single_right, one_mul]

/-- Inner product between two computational basis kets:
$\langle x \mid y \rangle = \delta_{x, y}$. -/
lemma inner_ket_ket {d n : ℕ} [NeZero d] (x y : Fin n → ZMod d) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_ket_left, ket_apply]

/-- Norm-one identity for computational basis kets: $\| |x\rangle \| = 1$. -/
@[simp, grind =]
lemma norm_ket {d n : ℕ} [NeZero d] (x : Fin n → ZMod d) :
    ‖ket x‖ = 1 := by
  simp [ket_def]

/-- Orthonormality of the computational basis $\{ |x\rangle \}$. -/
lemma orthonormal_ket (d n : ℕ) [NeZero d] :
    Orthonormal ℂ (ket (d := d) (n := n)) := by
  rw [orthonormal_iff_ite]
  exact inner_ket_ket

/-- Completeness of the computational basis on `QuditSpace d n` when $d \ne 0$. -/
lemma sum_inner_ket_smul_ket {d n : ℕ} [NeZero d] (ψ : QuditSpace d n) :
    ∑ x : Fin n → ZMod d, ⟪ket x, ψ⟫_ℂ • ket x = ψ := by
  ext y
  simp [ket_apply]

end QuditBasis

section CoordinateShift

/-- Modular digit shift adding $a \in \mathrm{ZMod}\,d$ to coordinate $l$ of $x$. -/
def digitShift {d n : ℕ} (l : Fin n) (a : ZMod d) (x : Fin n → ZMod d) :
    Fin n → ZMod d :=
  Function.update x l (x l + a)

/-- Unfolding identity for `digitShift`. -/
lemma digitShift_def {d n : ℕ} (l : Fin n) (a : ZMod d) (x : Fin n → ZMod d) :
    digitShift l a x = Function.update x l (x l + a) :=
  rfl

/-- Pointwise evaluation of `digitShift`. -/
lemma digitShift_apply {d n : ℕ} (l : Fin n) (a : ZMod d) (x : Fin n → ZMod d) (j : Fin n) :
    digitShift l a x j = if j = l then x l + a else x j := by
  rw [digitShift_def, Function.update_apply]

/-- Evaluating `digitShift l a x` at the shifted coordinate $l$ yields $x_l + a$. -/
@[simp, grind =]
lemma digitShift_same {d n : ℕ} (l : Fin n) (a : ZMod d) (x : Fin n → ZMod d) :
    digitShift l a x l = x l + a := by
  simp [digitShift_def]

/-- Evaluating `digitShift l a x` at $j \ne l$ leaves $x_j$ unchanged. -/
lemma digitShift_ne {d n : ℕ} {l j : Fin n} (a : ZMod d) (x : Fin n → ZMod d) (h : j ≠ l) :
    digitShift l a x j = x j := by
  simp [digitShift_def, h]

/-- Shifting by $0$ is the identity on coordinates. -/
@[simp, grind =]
lemma digitShift_zero {d n : ℕ} (l : Fin n) (x : Fin n → ZMod d) :
    digitShift l 0 x = x := by
  ext j
  by_cases hj : j = l
  · subst hj
    simp
  · simp [digitShift_ne 0 x hj]

/-- Composing two modular digit shifts at the same site adds their shift amounts. -/
@[simp, grind =]
lemma digitShift_digitShift {d n : ℕ} (l : Fin n) (a b : ZMod d) (x : Fin n → ZMod d) :
    digitShift l a (digitShift l b x) = digitShift l (a + b) x := by
  ext j
  by_cases hj : j = l
  · subst hj
    simp [add_comm, add_left_comm]
  · simp [digitShift_ne _ _ hj]

/-- Composing modular digit shifts at distinct sites commutes. -/
lemma digitShift_comm {d n : ℕ} {l₁ l₂ : Fin n} (h : l₁ ≠ l₂) (a b : ZMod d)
    (x : Fin n → ZMod d) :
    digitShift l₁ a (digitShift l₂ b x) = digitShift l₂ b (digitShift l₁ a x) := by
  ext j
  by_cases hj₁ : j = l₁
  · subst hj₁
    simp [digitShift_ne _ _ h]
  · by_cases hj₂ : j = l₂
    · subst hj₂
      simp [digitShift_ne _ _ h.symm]
    · simp [digitShift_ne _ _ hj₁, digitShift_ne _ _ hj₂]

end CoordinateShift

section SingleSitePauli

/-- Generalized single-qudit shift operator $X_l$ acting by $X_l |x\rangle = |x + e_l\rangle$. -/
def pauliX (d n : ℕ) (l : Fin n) : QuditSpace d n →ₗ[ℂ] QuditSpace d n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (digitShift l (-1) x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `pauliX`. -/
lemma pauliX_def (d n : ℕ) (l : Fin n) (ψ : QuditSpace d n) :
    pauliX d n l ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (digitShift l (-1) x)) :=
  rfl

/-- Coordinate evaluation of `pauliX d n l`. -/
@[simp, grind =]
lemma pauliX_apply (d n : ℕ) (l : Fin n) (ψ : QuditSpace d n)
    (x : Fin n → ZMod d) :
    (pauliX d n l ψ).ofLp x = ψ.ofLp (digitShift l (-1) x) :=
  rfl

/-- Action of $X_l$ on a computational basis ket: $X_l |x\rangle = |x + e_l\rangle$. -/
@[simp, grind =]
lemma pauliX_ket (d n : ℕ) (l : Fin n) (x : Fin n → ZMod d) :
    pauliX d n l (ket x) = ket (digitShift l 1 x) := by
  ext y
  simp only [pauliX_apply, ket_apply]
  have heq : (digitShift l (-1) y = x) ↔ (y = digitShift l 1 x) := by
    constructor
    · intro h
      rw [← h, digitShift_digitShift, add_neg_cancel, digitShift_zero]
    · intro h
      rw [h, digitShift_digitShift, neg_add_cancel, digitShift_zero]
  simp [heq]

/-- Coordinate action of powers $X_l^k$: $(X_l^k \psi)(x) = \psi(x - k e_l)$. -/
lemma pauliX_pow_apply (d n : ℕ) (l : Fin n) (k : ℕ) (ψ : QuditSpace d n)
    (x : Fin n → ZMod d) :
    ((pauliX d n l ^ k) ψ).ofLp x = ψ.ofLp (digitShift l (-(k : ZMod d)) x) := by
  induction k generalizing ψ x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pauliX_apply, ih, digitShift_digitShift,
      Nat.cast_succ, neg_add, add_comm]

/-- Action of powers $X_l^k$ on a computational basis ket:
$X_l^k |x\rangle = |x + k e_l\rangle$. -/
@[simp, grind =]
lemma pauliX_pow_ket (d n : ℕ) (l : Fin n) (k : ℕ) (x : Fin n → ZMod d) :
    (pauliX d n l ^ k) (ket x) = ket (digitShift l (k : ZMod d) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pauliX_ket, digitShift_digitShift,
      Nat.cast_succ, add_comm]

/-- $d$-torsion identity $X_l^d = I$ for all $d \ne 0$. -/
@[simp, grind =]
lemma pauliX_pow_card (d n : ℕ) (l : Fin n) :
    pauliX d n l ^ d = 1 := by
  ext ψ : 1
  ext x
  simp [pauliX_pow_apply]

/-- Generalized single-qudit phase operator $Z_l$ acting by
$Z_l |x\rangle = \omega_d^{x_l} |x\rangle$. -/
noncomputable def pauliZ (d n : ℕ) (l : Fin n) :
    QuditSpace d n →ₗ[ℂ] QuditSpace d n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (stdPrimitiveRoot d ^ (x l).val) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- Unfolding identity for `pauliZ`. -/
lemma pauliZ_def (d n : ℕ) (l : Fin n) (ψ : QuditSpace d n) :
    pauliZ d n l ψ = WithLp.toLp 2 (fun x ↦ (stdPrimitiveRoot d ^ (x l).val) * ψ.ofLp x) :=
  rfl

/-- Coordinate evaluation of `pauliZ d n l`. -/
@[simp, grind =]
lemma pauliZ_apply (d n : ℕ) (l : Fin n) (ψ : QuditSpace d n)
    (x : Fin n → ZMod d) :
    (pauliZ d n l ψ).ofLp x = (stdPrimitiveRoot d ^ (x l).val) * ψ.ofLp x :=
  rfl

/-- Action of $Z_l$ on a computational basis ket: $Z_l |x\rangle = \omega_d^{x_l} |x\rangle$. -/
@[simp, grind =]
lemma pauliZ_ket (d n : ℕ) (l : Fin n) (x : Fin n → ZMod d) :
    pauliZ d n l (ket x) = (stdPrimitiveRoot d ^ (x l).val) • ket x := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy]

/-- Coordinate action of powers $Z_l^k$:
$(Z_l^k \psi)(x) = \omega_d^{(k x_l).\mathrm{val}} \psi(x)$. -/
lemma pauliZ_pow_apply (d n : ℕ) [NeZero d] (l : Fin n) (k : ℕ) (ψ : QuditSpace d n)
    (x : Fin n → ZMod d) :
    ((pauliZ d n l ^ k) ψ).ofLp x =
      (stdPrimitiveRoot d ^ ((k : ZMod d) * x l).val) * ψ.ofLp x := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  induction k generalizing ψ x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pauliZ_apply, ih, ← mul_assoc,
      ← TauCeti.pow_val_add hω]
    congr 3
    push_cast
    ring

/-- Action of powers $Z_l^k$ on a computational basis ket:
$Z_l^k |x\rangle = \omega_d^{(k x_l).\mathrm{val}} |x\rangle$. -/
@[simp, grind =]
lemma pauliZ_pow_ket (d n : ℕ) [NeZero d] (l : Fin n) (k : ℕ) (x : Fin n → ZMod d) :
    (pauliZ d n l ^ k) (ket x) = (stdPrimitiveRoot d ^ ((k : ZMod d) * x l).val) • ket x := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp [pauliZ_pow_apply]
  · simp [pauliZ_pow_apply, hy]

/-- $d$-torsion identity $Z_l^d = I$ for $d \ne 0$. -/
@[simp, grind =]
lemma pauliZ_pow_card (d n : ℕ) [NeZero d] (l : Fin n) :
    pauliZ d n l ^ d = 1 := by
  ext ψ : 1
  ext x
  simp [pauliZ_pow_apply]

/-- Fundamental generalized Pauli commutation relation at the same site:
$Z_l X_l = \omega_d X_l Z_l$. -/
lemma pauliZ_mul_pauliX_same (d n : ℕ) [NeZero d] (l : Fin n) :
    pauliZ d n l * pauliX d n l = stdPrimitiveRoot d • (pauliX d n l * pauliZ d n l) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  ext ψ x
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    pauliZ_apply, pauliX_apply, digitShift_same]
  rw [← mul_assoc]
  have hpow : stdPrimitiveRoot d * stdPrimitiveRoot d ^ (x l + -1).val =
      stdPrimitiveRoot d ^ (x l).val := by
    nth_rw 1 [← TauCeti.pow_val_one hω]
    rw [← TauCeti.pow_val_add hω, add_comm (1 : ZMod d), neg_add_cancel_right]
  rw [hpow]

/-- Commutation of $Z_{l_1}$ and $X_{l_2}$ at distinct sites $l_1 \ne l_2$. -/
lemma pauliZ_mul_pauliX_of_ne (d n : ℕ) {l₁ l₂ : Fin n} (h : l₁ ≠ l₂) :
    pauliZ d n l₁ * pauliX d n l₂ = pauliX d n l₂ * pauliZ d n l₁ := by
  ext ψ x
  simp [mul_apply_eq_comp, digitShift_ne _ _ h]

/-- Commutation of $X_{l_1}$ and $X_{l_2}$ for all sites $l_1, l_2$. -/
lemma pauliX_commute (d n : ℕ) (l₁ l₂ : Fin n) :
    Commute (pauliX d n l₁) (pauliX d n l₂) := by
  ext ψ x
  simp only [mul_apply_eq_comp, pauliX_apply]
  by_cases h : l₁ = l₂
  · subst h
    rfl
  · rw [digitShift_comm h]

/-- Commutation of $Z_{l_1}$ and $Z_{l_2}$ for all sites $l_1, l_2$. -/
lemma pauliZ_commute (d n : ℕ) (l₁ l₂ : Fin n) :
    Commute (pauliZ d n l₁) (pauliZ d n l₂) := by
  ext ψ x
  simp [mul_left_comm]

/-- Power commutation relation at the same site:
$Z_l^v X_l^u = \omega_d^{u v} X_l^u Z_l^v$. -/
lemma pauliZ_pow_mul_pauliX_pow (d n : ℕ) [NeZero d] (l : Fin n) (v u : ℕ) :
    pauliZ d n l ^ v * pauliX d n l ^ u =
      (stdPrimitiveRoot d ^ (u * v)) • (pauliX d n l ^ u * pauliZ d n l ^ v) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  ext ψ x
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    pauliZ_pow_apply, pauliX_pow_apply, digitShift_same]
  rw [← mul_assoc]
  have hpow : stdPrimitiveRoot d ^ (u * v) *
      stdPrimitiveRoot d ^ ((v : ZMod d) * (x l + -(u : ZMod d))).val =
      stdPrimitiveRoot d ^ ((v : ZMod d) * x l).val := by
    rw [← TauCeti.pow_val_natCast hω (u * v), ← TauCeti.pow_val_add hω]
    congr 2
    push_cast
    ring
  rw [hpow]

end SingleSitePauli

section MultiQuditVectors

/-- Multi-qudit shift operator $X^u = \prod_{l=0}^{n-1} X_l^{u_l}$ acting on coordinates by
$(X^u \psi)(x) = \psi(x - u)$. -/
def pauliXVec {d n : ℕ} (u : Fin n → ZMod d) :
    QuditSpace d n →ₗ[ℂ] QuditSpace d n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (x - u))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding identity for `pauliXVec`. -/
lemma pauliXVec_def {d n : ℕ} (u : Fin n → ZMod d) (ψ : QuditSpace d n) :
    pauliXVec u ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (x - u)) :=
  rfl

/-- Coordinate evaluation of `pauliXVec u`. -/
@[simp, grind =]
lemma pauliXVec_apply {d n : ℕ} (u : Fin n → ZMod d) (ψ : QuditSpace d n)
    (x : Fin n → ZMod d) :
    (pauliXVec u ψ).ofLp x = ψ.ofLp (x - u) :=
  rfl

/-- Action of $X^u$ on a computational basis ket: $X^u |x\rangle = |x + u\rangle$. -/
@[simp, grind =]
lemma pauliXVec_ket {d n : ℕ} (u x : Fin n → ZMod d) :
    pauliXVec u (ket x) = ket (x + u) := by
  ext y
  have heq : (y - u = x) ↔ (y = x + u) := sub_eq_iff_eq_add
  simp [heq]

/-- Identity law $X^0 = I$. -/
@[simp, grind =]
lemma pauliXVec_zero (d n : ℕ) :
    pauliXVec (0 : Fin n → ZMod d) = 1 := by
  ext ψ x
  simp

/-- Multiplicative homomorphism law $X^{u_1} X^{u_2} = X^{u_1 + u_2}$. -/
@[simp, grind =]
lemma pauliXVec_mul {d n : ℕ} (u₁ u₂ : Fin n → ZMod d) :
    pauliXVec u₁ * pauliXVec u₂ = pauliXVec (u₁ + u₂) := by
  ext ψ x
  simp [sub_sub]

/-- Single-site shift operator $X_l$ expressed as `pauliXVec (Pi.single l 1)`. -/
lemma pauliX_eq_pauliXVec_single (d n : ℕ) (l : Fin n) :
    pauliX d n l = pauliXVec (Pi.single l (1 : ZMod d)) := by
  ext ψ x
  simp only [pauliX_apply, pauliXVec_apply, digitShift_def]
  refine congr_arg ψ.ofLp (funext fun j ↦ ?_)
  by_cases hj : j = l
  all_goals simp [hj, sub_eq_add_neg]

/-- Product decomposition $X^u = \prod_{l \in \mathrm{Fin}\,n} X_l^{u_l.\mathrm{val}}$. -/
lemma pauliXVec_eq_prod {d n : ℕ} [NeZero d] (u : Fin n → ZMod d) :
    pauliXVec u =
      Finset.univ.noncommProd (fun l : Fin n ↦ pauliX d n l ^ (u l).val)
        (Set.pairwise_of_forall _ _ fun l₁ l₂ ↦
          (pauliX_commute d n l₁ l₂).pow_left _ |>.pow_right _) := by
  classical
  have hgen (s : Finset (Fin n)) :
      pauliXVec (fun l ↦ if l ∈ s then u l else 0) =
        s.noncommProd (fun l : Fin n ↦ pauliX d n l ^ (u l).val)
          (Set.pairwise_of_forall _ _ fun l₁ l₂ ↦
            (pauliX_commute d n l₁ l₂).pow_left _ |>.pow_right _) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.noncommProd_empty]
      exact pauliXVec_zero d n
    | @insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, ← ih]
      refine LinearMap.ext fun ψ ↦ PiLp.ext (p := 2) fun x ↦ ?_
      simp only [mul_apply_eq_comp, pauliX_pow_apply, pauliXVec_apply]
      refine congr_arg ψ.ofLp (funext fun l ↦ ?_)
      by_cases hla : l = a
      · subst hla
        simp [ha, digitShift_same, sub_eq_add_neg]
      · simp [hla, digitShift_ne _ _ hla]
  simpa using hgen Finset.univ

/-- Multi-qudit phase operator $Z^v = \prod_{l=0}^{n-1} Z_l^{v_l}$ acting on coordinates by
$(Z^v \psi)(x) = \omega_d^{(\sum_l v_l x_l).\mathrm{val}} \psi(x)$. -/
noncomputable def pauliZVec {d n : ℕ} (v : Fin n → ZMod d) :
    QuditSpace d n →ₗ[ℂ] QuditSpace d n where
  toFun ψ := WithLp.toLp 2
    (fun x ↦ (stdPrimitiveRoot d ^ (∑ l : Fin n, v l * x l).val) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]

/-- Unfolding identity for `pauliZVec`. -/
lemma pauliZVec_def {d n : ℕ} (v : Fin n → ZMod d) (ψ : QuditSpace d n) :
    pauliZVec v ψ = WithLp.toLp 2
      (fun x ↦ (stdPrimitiveRoot d ^ (∑ l : Fin n, v l * x l).val) * ψ.ofLp x) :=
  rfl

/-- Coordinate evaluation of `pauliZVec v`. -/
@[simp, grind =]
lemma pauliZVec_apply {d n : ℕ} (v : Fin n → ZMod d) (ψ : QuditSpace d n)
    (x : Fin n → ZMod d) :
    (pauliZVec v ψ).ofLp x =
      (stdPrimitiveRoot d ^ (∑ l : Fin n, v l * x l).val) * ψ.ofLp x :=
  rfl

/-- Action of $Z^v$ on a computational basis ket:
$Z^v |x\rangle = \omega_d^{(\sum_l v_l x_l).\mathrm{val}} |x\rangle$. -/
@[simp, grind =]
lemma pauliZVec_ket {d n : ℕ} (v x : Fin n → ZMod d) :
    pauliZVec v (ket x) = (stdPrimitiveRoot d ^ (∑ l : Fin n, v l * x l).val) • ket x := by
  ext y
  by_cases hy : y = x
  · subst hy
    simp
  · simp [hy]

/-- Identity law $Z^0 = I$. -/
@[simp, grind =]
lemma pauliZVec_zero (d n : ℕ) :
    pauliZVec (0 : Fin n → ZMod d) = 1 := by
  ext ψ : 1
  ext x
  simp

/-- Multiplicative homomorphism law $Z^{v_1} Z^{v_2} = Z^{v_1 + v_2}$. -/
@[simp, grind =]
lemma pauliZVec_mul {d n : ℕ} [NeZero d] (v₁ v₂ : Fin n → ZMod d) :
    pauliZVec v₁ * pauliZVec v₂ = pauliZVec (v₁ + v₂) := by
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  ext ψ : 1
  ext x
  simp only [mul_apply_eq_comp, pauliZVec_apply, Pi.add_apply]
  rw [← mul_assoc, ← TauCeti.pow_val_add hω]
  congr 3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Single-site phase operator $Z_l$ expressed as `pauliZVec (Pi.single l 1)`. -/
lemma pauliZ_eq_pauliZVec_single (d n : ℕ) (l : Fin n) :
    pauliZ d n l = pauliZVec (Pi.single l (1 : ZMod d)) := by
  ext ψ : 1
  ext x
  simp only [pauliZ_apply, pauliZVec_apply]
  congr 3
  rw [Finset.sum_eq_single l]
  · simp
  · intro j _ hjl
    simp [hjl]
  · simp

/-- Product decomposition $Z^v = \prod_{l \in \mathrm{Fin}\,n} Z_l^{v_l.\mathrm{val}}$. -/
lemma pauliZVec_eq_prod {d n : ℕ} [NeZero d] (v : Fin n → ZMod d) :
    pauliZVec v =
      Finset.univ.noncommProd (fun l : Fin n ↦ pauliZ d n l ^ (v l).val)
        (Set.pairwise_of_forall _ _ fun l₁ l₂ ↦
          (pauliZ_commute d n l₁ l₂).pow_left _ |>.pow_right _) := by
  classical
  have hω := (isPrimitiveRoot_stdPrimitiveRoot d).pow_eq_one
  have hgen (s : Finset (Fin n)) :
      pauliZVec (fun l ↦ if l ∈ s then v l else 0) =
        s.noncommProd (fun l : Fin n ↦ pauliZ d n l ^ (v l).val)
          (Set.pairwise_of_forall _ _ fun l₁ l₂ ↦
            (pauliZ_commute d n l₁ l₂).pow_left _ |>.pow_right _) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ↓reduceIte, Finset.noncommProd_empty]
      exact pauliZVec_zero d n
    | @insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, ← ih]
      ext ψ : 1
      ext x
      simp only [mul_apply_eq_comp, pauliZ_pow_apply, pauliZVec_apply]
      rw [← mul_assoc, ← TauCeti.pow_val_add hω]
      congr 3
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hsum : ∑ l ∈ Finset.univ.erase a, (if l ∈ insert a s then v l else 0) * x l =
          ∑ l ∈ Finset.univ.erase a, (if l ∈ s then v l else 0) * x l := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hla : l ≠ a := Finset.ne_of_mem_erase hl
        simp [hla]
      rw [← Finset.add_sum_erase Finset.univ (fun l ↦ (if l ∈ s then v l else 0) * x l)
        (Finset.mem_univ a), hsum]
      simp [ha]
  simpa using hgen Finset.univ

end MultiQuditVectors

end Papers.arxiv_1204_2218
