/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweBasis

import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The actions of $U_q(\mathfrak{gl}_m)$ and $U_q(\mathfrak{gl}_n)$ on the quantum exterior algebra

On the algebra `BZExtAlg K q n m` of §4.2 of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`), with
generators $z_{i,j}$, this file constructs

* the automorphisms $L_c$, $K_p$ rescaling the generators of a column (`bzActL`, `bzActK`), as
  instances of the rescaling `bzScale`;
* the operator $E_p$ (`bzActE`), the linear map with $E_p(z_{i,p+1}) = z_{i,p}$, vanishing on the
  other generators, and $E_p(xy) = E_p(x) K_p(y) + x E_p(y)$;
* the operator $F_p$ (`bzActF`), obtained from $E$ by the anti-involution `bzRev` reversing rows,
  columns and products, so that $F_p(z_{i,p}) = z_{i,p+1}$ and
  $F_p(xy) = F_p(x) y + K_p^{-1}(x) F_p(y)$;
* the same operators for rows instead of columns (`bzDualK`, `bzDualE`, `bzDualF`), by conjugating
  with the transpose `bzTransposeEquiv`.

It proves the relations of $U_q(\mathfrak{gl}_m)$ among the column operators
(`bzActE_comm_bzActF`, `bzActE_comm_of_far`, `bzActE_serre` and their analogues for $F$) and that
column operators commute with row operators (`bzActE_comm_dualE` and its three analogues). Every
such identity is an equality of twisted derivations, checked on generators by
`bzExtAlg_twistedDeriv_eq_zero`.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### Twisted derivations of quotients of free algebras

This section is independent of the paper. For algebra homomorphisms `φ ψ`, a
`(φ, ψ)`-twisted derivation is a linear map `D` with `D (x * y) = φ x * D y + D x * ψ y`,
equivalently an algebra homomorphism `x ↦ !![φ x, D x; 0, ψ x]` to upper triangular matrices. -/

section TwistedDerivation

variable {K : Type*} [CommRing K] {X : Type*} {A B : Type*} [Ring A] [Algebra K A] [Ring B]
  [Algebra K B]

/-- The upper triangular matrix `!![a, b; 0, d]`. -/
private def utMat (a b d : B) : Matrix (Fin 2) (Fin 2) B :=
  !![a, b; 0, d]

/-- The algebra homomorphism `x ↦ !![φ x, D x; 0, ψ x]` on a free algebra, where `D` is the
`(φ, ψ)`-twisted derivation with `D (ι g) = d g`. -/
private def freeTwistedDerivMat (φ ψ : FreeAlgebra K X →ₐ[K] B) (d : X → B) :
    FreeAlgebra K X →ₐ[K] Matrix (Fin 2) (Fin 2) B :=
  FreeAlgebra.lift K fun g ↦ utMat (φ (FreeAlgebra.ι K g)) (d g) (ψ (FreeAlgebra.ι K g))

private theorem freeTwistedDerivMat_diag (φ ψ : FreeAlgebra K X →ₐ[K] B) (d : X → B)
    (x : FreeAlgebra K X) :
    freeTwistedDerivMat φ ψ d x 0 0 = φ x ∧ freeTwistedDerivMat φ ψ d x 1 0 = 0 ∧
      freeTwistedDerivMat φ ψ d x 1 1 = ψ x := by
  induction x using FreeAlgebra.induction with
  | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 g => simp [freeTwistedDerivMat, utMat]
  | add x y hx hy =>
    obtain ⟨hx0, hx1, hx2⟩ := hx
    obtain ⟨hy0, hy1, hy2⟩ := hy
    simp [map_add, hx0, hx1, hx2, hy0, hy1, hy2]
  | mul x y hx hy =>
    obtain ⟨hx0, hx1, hx2⟩ := hx
    obtain ⟨hy0, hy1, hy2⟩ := hy
    simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hx0, hx1, hx2, hy0, hy1, hy2]

/-- The `(φ, ψ)`-twisted derivation of the free algebra with prescribed values `d` on the
generators. -/
def freeTwistedDeriv (φ ψ : FreeAlgebra K X →ₐ[K] B) (d : X → B) : FreeAlgebra K X →ₗ[K] B where
  toFun x := freeTwistedDerivMat φ ψ d x 0 1
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The twisted derivation takes the prescribed values on generators. -/
@[simp] theorem freeTwistedDeriv_ι (φ ψ : FreeAlgebra K X →ₐ[K] B) (d : X → B) (g : X) :
    freeTwistedDeriv φ ψ d (FreeAlgebra.ι K g) = d g := by
  simp [freeTwistedDeriv, freeTwistedDerivMat, utMat]

/-- Twisted Leibniz rule `D (x * y) = φ x * D y + D x * ψ y` on the free algebra. -/
theorem freeTwistedDeriv_mul (φ ψ : FreeAlgebra K X →ₐ[K] B) (d : X → B)
    (x y : FreeAlgebra K X) :
    freeTwistedDeriv φ ψ d (x * y) =
      φ x * freeTwistedDeriv φ ψ d y + freeTwistedDeriv φ ψ d x * ψ y := by
  obtain ⟨hx, -, -⟩ := freeTwistedDerivMat_diag φ ψ d x
  obtain ⟨-, -, hy⟩ := freeTwistedDerivMat_diag φ ψ d y
  simp [freeTwistedDeriv, map_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]

variable {r : FreeAlgebra K X → FreeAlgebra K X → Prop}

/-- The `(φ, ψ)`-twisted derivation of a quotient `RingQuot r` of a free algebra with prescribed
values `d` on the generators, given that the twisted derivation of the free algebra respects the
relations `r`. -/
def ringQuotTwistedDeriv (φ ψ : RingQuot r →ₐ[K] B) (d : X → B)
    (h : ∀ ⦃a b⦄, r a b →
      freeTwistedDeriv (φ.comp (RingQuot.mkAlgHom K r)) (ψ.comp (RingQuot.mkAlgHom K r)) d a =
        freeTwistedDeriv (φ.comp (RingQuot.mkAlgHom K r)) (ψ.comp (RingQuot.mkAlgHom K r)) d b) :
    RingQuot r →ₗ[K] B where
  toFun x := RingQuot.liftAlgHom K ⟨freeTwistedDerivMat (φ.comp (RingQuot.mkAlgHom K r))
      (ψ.comp (RingQuot.mkAlgHom K r)) d, by
    intro a b hab
    have hm := RingQuot.mkAlgHom_rel K hab
    obtain ⟨a0, a1, a2⟩ := freeTwistedDerivMat_diag (φ.comp (RingQuot.mkAlgHom K r))
      (ψ.comp (RingQuot.mkAlgHom K r)) d a
    obtain ⟨b0, b1, b2⟩ := freeTwistedDerivMat_diag (φ.comp (RingQuot.mkAlgHom K r))
      (ψ.comp (RingQuot.mkAlgHom K r)) d b
    ext i j
    fin_cases i <;> fin_cases j
    · exact a0.trans ((congrArg φ hm).trans b0.symm)
    · exact h hab
    · exact a1.trans b1.symm
    · exact a2.trans ((congrArg ψ hm).trans b2.symm)⟩ x 0 1
  map_add' x y := by simp
  map_smul' c x := by simp

variable (φ ψ : RingQuot r →ₐ[K] B) (d : X → B)
  (h : ∀ ⦃a b⦄, r a b →
    freeTwistedDeriv (φ.comp (RingQuot.mkAlgHom K r)) (ψ.comp (RingQuot.mkAlgHom K r)) d a =
      freeTwistedDeriv (φ.comp (RingQuot.mkAlgHom K r)) (ψ.comp (RingQuot.mkAlgHom K r)) d b)

/-- The twisted derivation of the quotient is induced by that of the free algebra. -/
theorem ringQuotTwistedDeriv_mkAlgHom (x : FreeAlgebra K X) :
    ringQuotTwistedDeriv φ ψ d h (RingQuot.mkAlgHom K r x) =
      freeTwistedDeriv (φ.comp (RingQuot.mkAlgHom K r)) (ψ.comp (RingQuot.mkAlgHom K r)) d x := by
  simp [ringQuotTwistedDeriv, freeTwistedDeriv]

/-- A twisted derivation kills `1`. -/
@[simp] theorem ringQuotTwistedDeriv_one : ringQuotTwistedDeriv φ ψ d h 1 = 0 := by
  simp [ringQuotTwistedDeriv]

/-- Twisted Leibniz rule `D (x * y) = φ x * D y + D x * ψ y` on the quotient. -/
theorem ringQuotTwistedDeriv_mul (x y : RingQuot r) :
    ringQuotTwistedDeriv φ ψ d h (x * y) =
      φ x * ringQuotTwistedDeriv φ ψ d h y + ringQuotTwistedDeriv φ ψ d h x * ψ y := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective K r x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K r y
  rw [← map_mul, ringQuotTwistedDeriv_mkAlgHom, ringQuotTwistedDeriv_mkAlgHom,
    ringQuotTwistedDeriv_mkAlgHom, freeTwistedDeriv_mul]
  rfl

/-- The commutator of a `(φ₁, ψ₁)`-twisted derivation `D₁` and a `(φ₂, ψ₂)`-twisted derivation
`D₂` is a `(φ₁ ∘ φ₂, ψ₁ ∘ ψ₂)`-twisted derivation, provided each of `φ₁`, `ψ₁` commutes with each
of `D₂`, `φ₂`, `ψ₂`, and each of `φ₂`, `ψ₂` commutes with `D₁`. -/
theorem commutator_twistedDeriv_mul (D₁ D₂ : Module.End K A) (φ₁ ψ₁ φ₂ ψ₂ : A →ₐ[K] A)
    (h₁ : ∀ x y, D₁ (x * y) = D₁ x * ψ₁ y + φ₁ x * D₁ y)
    (h₂ : ∀ x y, D₂ (x * y) = D₂ x * ψ₂ y + φ₂ x * D₂ y)
    (hφ₁ : ∀ x, φ₁ (D₂ x) = D₂ (φ₁ x)) (hψ₁ : ∀ x, ψ₁ (D₂ x) = D₂ (ψ₁ x))
    (hφ₂ : ∀ x, φ₂ (D₁ x) = D₁ (φ₂ x)) (hψ₂ : ∀ x, ψ₂ (D₁ x) = D₁ (ψ₂ x))
    (hφ : ∀ x, φ₂ (φ₁ x) = φ₁ (φ₂ x)) (hψ : ∀ x, ψ₂ (ψ₁ x) = ψ₁ (ψ₂ x)) (x y : A) :
    (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁) (x * y) =
      (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁) x * (ψ₁.comp ψ₂) y + (φ₁.comp φ₂) x * (D₁ ∘ₗ D₂ - D₂ ∘ₗ D₁) y := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.comp_apply, h₁, h₂, map_add,
    hφ₁, hψ₁, hφ₂, hψ₂, hφ, hψ, sub_mul, mul_sub]
  abel

end TwistedDerivation

/-! ### Rescaling automorphisms and the anti-involution of `BZExtAlg` -/

section Scale

variable {K : Type u} [Field K]

/-- Two algebra homomorphisms out of `BZExtAlg K q n m` agreeing on the generators are equal. -/
theorem bzExtAlg_algHom_ext {q : K} {n m : ℕ} {B : Type*} [Semiring B] [Algebra K B]
    {f g : BZExtAlg K q n m →ₐ[K] B} (h : ∀ i j, f (bzGen q i j) = g (bzGen q i j)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j⟩
  simpa [bzGen_eq] using h i j

/-- **Twisted-derivation uniqueness principle**: any `K`-linear endomorphism `D` of
`BZExtAlg K q n m` satisfying `D (x * y) = D x * ψ y + φ x * D y` (for algebra homs `φ, ψ`)
that vanishes on `1` and all generators `bzGen q i j` is identically `0`. -/
theorem bzExtAlg_twistedDeriv_eq_zero {q : K} {n m : ℕ}
    (D : Module.End K (BZExtAlg K q n m))
    (φ ψ : BZExtAlg K q n m →ₐ[K] BZExtAlg K q n m)
    (hmul : ∀ x y, D (x * y) = D x * ψ y + φ x * D y)
    (h1 : D 1 = 0)
    (hgen : ∀ (i : Fin n) (j : Fin m), D (bzGen q i j) = 0) :
    D = 0 := by
  ext x
  induction x using bzExtAlg_induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one, h1]
  | gen i j => simpa using hgen i j
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy =>
    rw [LinearMap.zero_apply] at hx hy
    simp [hmul, hx, hy]

/-- The algebra endomorphism of `BZExtAlg K q n m` rescaling the generators by
$z_{i,j} \mapsto a_i b_j z_{i,j}$. -/
def bzScale (q : K) {n m : ℕ} (a : Fin n → K) (b : Fin m → K) :
    BZExtAlg K q n m →ₐ[K] BZExtAlg K q n m :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun p : Fin n × Fin m ↦
      (a p.fst * b p.snd) • bzGen q p.fst p.snd, by
    intro x y hr
    cases hr with
    | sq_zero i j =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, smul_mul_assoc, mul_smul_comm,
        bzGen_sq_zero, smul_zero]
    | @same_col i l hil j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, smul_mul_assoc, mul_smul_comm]
      rw [bzGen_same_col q hil j, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    | @same_row i j p hjp =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, smul_mul_assoc, mul_smul_comm]
      rw [bzGen_same_row q i hjp, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1; ring
    | @lt_lt i l j p hil hjp =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, smul_mul_assoc, mul_smul_comm]
      rw [bzGen_lt_lt q hil hjp, smul_neg, smul_neg, smul_smul, smul_smul]
      congr 2; ring
    | @lt_gt i l j p hil hjp =>
      simp only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply, smul_mul_assoc,
        mul_smul_comm]
      rw [bzGen_lt_gt q hil hjp, smul_add, smul_add, smul_neg, smul_neg, smul_smul, smul_smul,
        smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2 <;> [(congr 1; ring); ring]⟩

/-- The rescaling multiplies $z_{i,j}$ by $a_i b_j$. -/
@[simp] theorem bzScale_bzGen (q : K) {n m : ℕ} (a : Fin n → K) (b : Fin m → K)
    (i : Fin n) (j : Fin m) :
    bzScale q a b (bzGen q i j) = (a i * b j) • bzGen q i j := by
  simp [bzScale, bzGen_eq]

/-- Rescalings compose by multiplying their scalars. -/
theorem bzScale_bzScale (q : K) {n m : ℕ} (a a' : Fin n → K) (b b' : Fin m → K)
    (x : BZExtAlg K q n m) :
    bzScale q a b (bzScale q a' b' x) = bzScale q (a * a') (b * b') x := by
  refine AlgHom.congr_fun (φ₁ := (bzScale q a b).comp (bzScale q a' b')) ?_ x
  refine bzExtAlg_algHom_ext fun i j ↦ ?_
  simp only [AlgHom.comp_apply, bzScale_bzGen, map_smul, smul_smul, Pi.mul_apply]
  congr 1; ring

/-- The rescaling by `1` is the identity. -/
theorem bzScale_one (q : K) {n m : ℕ} (x : BZExtAlg K q n m) : bzScale q 1 1 x = x := by
  refine AlgHom.congr_fun (φ₂ := AlgHom.id K _) ?_ x
  exact bzExtAlg_algHom_ext fun i j ↦ by simp

/-- Rescalings commute. -/
theorem bzScale_comm (q : K) {n m : ℕ} (a a' : Fin n → K) (b b' : Fin m → K)
    (x : BZExtAlg K q n m) :
    bzScale q a b (bzScale q a' b' x) = bzScale q a' b' (bzScale q a b x) := by
  rw [bzScale_bzScale, bzScale_bzScale, mul_comm a, mul_comm b]

/-- The transpose exchanges row and column rescalings. -/
theorem bzTransposeEquiv_bzScale (q : K) {n m : ℕ} (a : Fin n → K) (b : Fin m → K)
    (x : BZExtAlg K q n m) :
    bzTransposeEquiv q n m (bzScale q a b x) = bzScale q b a (bzTransposeEquiv q n m x) := by
  refine AlgHom.congr_fun (φ₁ := (bzTransposeEquiv q n m).toAlgHom.comp (bzScale q a b))
    (φ₂ := (bzScale q b a).comp (bzTransposeEquiv q n m).toAlgHom) ?_ x
  refine bzExtAlg_algHom_ext fun i j ↦ ?_
  simp [mul_comm]

/-- The rescaling `bzScale q a b` as an algebra automorphism, when no `a i` or `b j` vanishes. -/
def bzScaleEquiv (q : K) {n m : ℕ} (a : Fin n → K) (b : Fin m → K) (ha : ∀ i, a i ≠ 0)
    (hb : ∀ j, b j ≠ 0) : BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  AlgEquiv.ofAlgHom (bzScale q a b) (bzScale q a⁻¹ b⁻¹)
    (by
      ext x
      have ha' : a * a⁻¹ = 1 := funext fun i ↦ mul_inv_cancel₀ (ha i)
      have hb' : b * b⁻¹ = 1 := funext fun j ↦ mul_inv_cancel₀ (hb j)
      simp [bzScale_bzScale, ha', hb', bzScale_one])
    (by
      ext x
      have ha' : a⁻¹ * a = 1 := funext fun i ↦ inv_mul_cancel₀ (ha i)
      have hb' : b⁻¹ * b = 1 := funext fun j ↦ inv_mul_cancel₀ (hb j)
      simp [bzScale_bzScale, ha', hb', bzScale_one])

/-- The linear anti-involution of `BZExtAlg K q n m` reversing rows, columns and the order of
products, as an algebra homomorphism to the opposite algebra. -/
private def bzRevHom (q : K) (n m : ℕ) : BZExtAlg K q n m →ₐ[K] (BZExtAlg K q n m)ᵐᵒᵖ :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K fun p : Fin n × Fin m ↦
      MulOpposite.op (bzGen q p.fst.rev p.snd.rev), by
    intro x y hr
    cases hr with
    | sq_zero i j =>
      simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, ← MulOpposite.op_mul,
        bzGen_sq_zero, MulOpposite.op_zero]
    | @same_col i l hil j =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, ← MulOpposite.op_mul,
        ← MulOpposite.op_smul]
      rw [bzGen_same_col q (Fin.rev_lt_rev.mpr hil)]
    | @same_row i j p hjp =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, ← MulOpposite.op_mul,
        ← MulOpposite.op_smul]
      rw [bzGen_same_row q _ (Fin.rev_lt_rev.mpr hjp)]
    | @lt_lt i l j p hil hjp =>
      simp only [map_mul, map_neg, FreeAlgebra.lift_ι_apply, ← MulOpposite.op_mul,
        ← MulOpposite.op_neg]
      rw [bzGen_lt_lt q (Fin.rev_lt_rev.mpr hil) (Fin.rev_lt_rev.mpr hjp)]
    | @lt_gt i l j p hil hjp =>
      simp only [map_add, map_neg, map_mul, map_smul, FreeAlgebra.lift_ι_apply,
        ← MulOpposite.op_mul, ← MulOpposite.op_smul, ← MulOpposite.op_neg, ← MulOpposite.op_add]
      rw [bzGen_lt_gt q (Fin.rev_lt_rev.mpr hil) (Fin.rev_lt_rev.mpr hjp)]⟩

/-- The linear anti-involution of `BZExtAlg K q n m` with $z_{i,j} \mapsto z_{n+1-i,m+1-j}$ and
reversing the order of products. It exchanges the operators $E_p$ and $F_{m-p}$. -/
def bzRev (q : K) {n m : ℕ} : Module.End K (BZExtAlg K q n m) :=
  (MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ (bzRevHom q n m).toLinearMap

/-- The anti-involution `bzRev` reverses the row and column of a generator. -/
@[simp] theorem bzRev_bzGen (q : K) {n m : ℕ} (i : Fin n) (j : Fin m) :
    bzRev q (bzGen q i j) = bzGen q i.rev j.rev := by
  simp [bzRev, bzRevHom, bzGen_eq]

/-- The anti-involution `bzRev` fixes `1`. -/
@[simp] theorem bzRev_one (q : K) {n m : ℕ} : bzRev q (1 : BZExtAlg K q n m) = 1 := by
  simp [bzRev]

/-- The anti-involution `bzRev` reverses products. -/
theorem bzRev_mul (q : K) {n m : ℕ} (x y : BZExtAlg K q n m) :
    bzRev q (x * y) = bzRev q y * bzRev q x := by
  simp [bzRev]

/-- `bzRev` is an involution. -/
@[simp] theorem bzRev_bzRev (q : K) {n m : ℕ} (x : BZExtAlg K q n m) :
    bzRev q (bzRev q x) = x := by
  induction x using bzExtAlg_induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | gen i j => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [bzRev_mul, hx, hy]

/-- Conjugating a rescaling by `bzRev` reverses its scalars. -/
theorem bzRev_bzScale (q : K) {n m : ℕ} (a : Fin n → K) (b : Fin m → K)
    (x : BZExtAlg K q n m) :
    bzRev q (bzScale q a b x) = bzScale q (a ∘ Fin.rev) (b ∘ Fin.rev) (bzRev q x) := by
  induction x using bzExtAlg_induction with
  | algebraMap c => simp [Algebra.algebraMap_eq_smul_one]
  | gen i j => simp
  | add x y hx hy => simp [hx, hy]
  | mul x y hx hy => simp [bzRev_mul, hx, hy]

/-- The anti-involution `bzRev` reverses products of lists. -/
theorem bzRev_list_prod (q : K) {n m : ℕ} (L : List (BZExtAlg K q n m)) :
    bzRev q L.prod = (L.reverse.map (bzRev q)).prod := by
  induction L with
  | nil => simp
  | cons x L ih => simp [bzRev_mul, ih]

/-- Reversing a finite subset of `Fin n` reverses its sorted list. -/
private theorem map_rev_reverse_sort {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≥ ·)).reverse.map Fin.rev = (S.image Fin.rev).sort (· ≥ ·) := by
  refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) ?_ (Finset.pairwise_sort _ _) ?_
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (Finset.pairwise_sort S (· ≥ ·)).imp fun h ↦ Fin.rev_le_rev.mpr h
  · refine (List.perm_ext_iff_of_nodup ?_ (Finset.sort_nodup _ _)).mpr fun a ↦ ?_
    · exact (List.nodup_reverse.mpr (Finset.sort_nodup _ _)).map Fin.rev_injective
    · simp

/-- The anti-involution `bzRev` sends the column monomial of `S` in column `j` to the column
monomial of the reversed set in the reversed column. -/
theorem bzRev_bzCol (q : K) {n m : ℕ} (S : Finset (Fin n)) (j : Fin m) :
    bzRev q (bzCol q S j) = bzCol q (S.image Fin.rev) j.rev := by
  rw [bzCol_eq, bzCol_eq, bzRev_list_prod, ← map_rev_reverse_sort, ← List.map_reverse,
    List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ bzRev_bzGen q i j)

/-- The anti-involution `bzRev` sends the monomial of a tuple of subsets to the monomial of the
tuple with columns and subsets reversed. -/
theorem bzRev_bzTuple (q : K) {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    bzRev q (bzTuple q S) = bzTuple q fun j ↦ (S j.rev).image Fin.rev := by
  rw [bzTuple_eq, bzTuple_eq, bzRev_list_prod, ← List.map_reverse, List.finRange_reverse,
    List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
  simp only [Function.comp_apply, bzRev_bzCol, Fin.rev_rev]

end Scale

/-! ### The operators $L_c$, $K_p$, $E_p$, $F_p$ and the relations of $U_q(\mathfrak{gl}_m)$ -/

section TwistedDerivations

variable {K : Type u} [Field K]

/-- Algebra automorphism $L_c$ of `BZExtAlg K q n m`, multiplying the generators $z_{i,c}$ of
column `c` by $q$ and fixing the other generators. -/
def bzActL (q : K) (hq : q ≠ 0) {n m : ℕ} (c : Fin m) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  bzScaleEquiv q 1 (fun j ↦ if j = c then q else 1) (fun _ ↦ one_ne_zero)
    (fun j ↦ by split_ifs <;> simp [hq])

/-- $L_c$ multiplies $z_{i,c}$ by $q$ and fixes $z_{i,j}$ for $j \ne c$. -/
@[simp] theorem bzActL_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (c : Fin m)
    (i : Fin n) (j : Fin m) :
    bzActL q hq c (bzGen q i j) = (if j = c then q else 1) • bzGen q i j := by
  simp [bzActL, bzScaleEquiv]

/-- The column operator $L_c$ is the rescaling of column `c` by $q$. -/
theorem bzActL_apply (q : K) (hq : q ≠ 0) {n m : ℕ} (c : Fin m) (x : BZExtAlg K q n m) :
    bzActL q hq c x = bzScale q 1 (fun j ↦ if j = c then q else 1) x := by
  rfl

/-- Scalar by which $K_p = L_p L_{p+1}^{-1}$ multiplies the generators of column `j`: $q$ for
$j = p$, $q^{-1}$ for $j = p + 1$ and $1$ otherwise. -/
def bzKScale (q : K) {m : ℕ} (p : Fin (m - 1)) (j : Fin m) : K :=
  if j.val = p.val then q else if j.val = p.val + 1 then q⁻¹ else 1

/-- Unfolding of `bzKScale`. -/
theorem bzKScale_eq (q : K) {m : ℕ} (p : Fin (m - 1)) (j : Fin m) :
    bzKScale q p j = if j.val = p.val then q else if j.val = p.val + 1 then q⁻¹ else 1 := by rfl

/-- The scalar of $K_p$ on column $p$ is $q$. -/
@[simp] theorem bzKScale_left (q : K) {m : ℕ} (p : Fin (m - 1)) :
    bzKScale q p ⟨p.val, by omega⟩ = q := by
  simp [bzKScale]

/-- The scalar of $K_p$ on column $p + 1$ is $q^{-1}$. -/
@[simp] theorem bzKScale_right (q : K) {m : ℕ} (p : Fin (m - 1)) :
    bzKScale q p ⟨p.val + 1, by omega⟩ = q⁻¹ := by
  simp [bzKScale]

/-- The scalar of $K_p$ on columns other than $p$, $p + 1$ is $1$. -/
theorem bzKScale_other (q : K) {m : ℕ} (p : Fin (m - 1)) (j : Fin m)
    (h0 : j.val ≠ p.val) (h1 : j.val ≠ p.val + 1) :
    bzKScale q p j = 1 := by
  simp [bzKScale, h0, h1]

/-- The scalars of $K_p$ are nonzero. -/
theorem bzKScale_ne_zero {q : K} (hq : q ≠ 0) {m : ℕ} (p : Fin (m - 1)) (j : Fin m) :
    bzKScale q p j ≠ 0 := by
  unfold bzKScale
  split_ifs <;> simp [hq]

/-- The scalars of $K_r$ on the two columns moved by $E_p$ have ratio $q^{a_{rp}}$, where
$a_{rp}$ is the entry of the Cartan matrix. -/
theorem bzKScale_div (q : K) {m : ℕ} (r p : Fin (m - 1)) :
    bzKScale q r ⟨p.val, by omega⟩ / bzKScale q r ⟨p.val + 1, by omega⟩ =
      q ^ cartanEntry r p := by
  by_cases hrp : r = p
  · subst hrp
    simp [div_eq_mul_inv, pow_two]
  · have hne : r.val ≠ p.val := Fin.val_ne_of_ne hrp
    by_cases hadj : r.val + 1 = p.val ∨ p.val + 1 = r.val
    · rw [cartanEntry_of_adj hadj, zpow_neg_one]
      simp only [bzKScale]
      rcases hadj with h | h <;> split_ifs <;> first | omega | simp
    · rw [cartanEntry_of_dist (by omega), zpow_zero]
      simp only [bzKScale]
      split_ifs <;> first | omega | simp

/-- Reversing the columns inverts the scalars of $K_p$. -/
theorem bzKScale_rev (q : K) {m : ℕ} (p : Fin (m - 1)) (j : Fin m) :
    bzKScale q p.rev j.rev = (bzKScale q p j)⁻¹ := by
  have := p.isLt
  have := j.isLt
  simp only [bzKScale, Fin.val_rev]
  split_ifs <;> first | omega | simp

/-- Algebra automorphism $K_p = L_p L_{p+1}^{-1}$ on `BZExtAlg K q n m`. -/
def bzActK (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  bzScaleEquiv q 1 (bzKScale q p) (fun _ ↦ one_ne_zero) (bzKScale_ne_zero hq p)

/-- Inverse Cartan automorphism $K_p^{-1}$ on `BZExtAlg K q n m`. -/
def bzActKInv (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  (bzActK q hq p).symm

/-- $K_p$ is the rescaling of columns by `bzKScale q p`. -/
theorem bzActK_apply (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (x : BZExtAlg K q n m) :
    bzActK q hq p x = bzScale q 1 (bzKScale q p) x := by
  rfl

/-- $K_p^{-1}$ is the rescaling of columns by the inverse of `bzKScale q p`. -/
theorem bzActKInv_apply (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActKInv q hq p x = bzScale q 1 (bzKScale q p)⁻¹ x := by
  simp [bzActKInv, bzActK, bzScaleEquiv]

/-- $K_p$ multiplies $z_{i,j}$ by `bzKScale q p j`. -/
theorem bzActK_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (i : Fin n) (j : Fin m) :
    bzActK q hq p (bzGen q i j) = bzKScale q p j • bzGen q i j := by
  simp [bzActK_apply]

/-- $K_p^{-1}$ multiplies $z_{i,j}$ by the inverse of `bzKScale q p j`. -/
theorem bzActKInv_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (i : Fin n) (j : Fin m) :
    bzActKInv q hq p (bzGen q i j) = (bzKScale q p j)⁻¹ • bzGen q i j := by
  simp [bzActKInv_apply]

/-- The twisted derivation of the free algebra underlying $E_p$, for columns `p0`, `p1` and
column scalars `kGen`: it sends $z_{i,p_1}$ to $z_{i,p_0}$ and the other generators to zero, and
satisfies $D(xy) = x D(y) + D(x) K(y)$ where $K$ rescales column $j$ by `kGen j`. -/
private abbrev bzPreActE (q : K) (n : ℕ) {m : ℕ} (p0 p1 : Fin m) (kGen : Fin m → K) :
    FreeAlgebra K (Fin n × Fin m) →ₗ[K] BZExtAlg K q n m :=
  freeTwistedDeriv ((AlgHom.id K _).comp (RingQuot.mkAlgHom K (BZRel K q n m)))
    ((bzScale q 1 kGen).comp (RingQuot.mkAlgHom K (BZRel K q n m)))
    (fun ij ↦ if ij.snd = p1 then bzGen q ij.fst p0 else 0)

section PreActE

variable (q : K) (hq : q ≠ 0) {n m : ℕ} {p0 p1 : Fin m} (hp : p1.val = p0.val + 1)
  (kGen : Fin m → K) (hk_p0 : kGen p0 = q) (hk_p1 : kGen p1 = q⁻¹)
  (hk_other : ∀ j : Fin m, j ≠ p0 → j ≠ p1 → kGen j = 1)

/-- The twisted derivation on a product of two generators. -/
private theorem bzPreActE_ι_mul_ι (i l : Fin n) (j r : Fin m) :
    bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (l, r)) =
      bzGen q i j * (if r = p1 then bzGen q l p0 else 0) +
        kGen r • ((if j = p1 then bzGen q i p0 else 0) * bzGen q l r) := by
  simp only [bzPreActE, freeTwistedDeriv_mul, freeTwistedDeriv_ι, AlgHom.comp_apply,
    AlgHom.id_apply, ← bzGen_eq, bzScale_bzGen, Pi.one_apply, one_mul, mul_smul_comm]

private theorem lt_of_lt_of_ne_of_val_eq_succ {j : Fin m} (hp : p1.val = p0.val + 1)
    (hj : j < p1) (hj0 : j ≠ p0) : j < p0 := by
  have h1 := Fin.lt_def.mp hj
  have h2 := Fin.val_ne_of_ne hj0
  exact Fin.lt_def.mpr (by omega)

include hq hp hk_p1 in
/-- The twisted derivation kills $z_{i,j}^2$. -/
private theorem bzPreActE_sq_zero (i : Fin n) (j : Fin m) :
    bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (i, j)) = 0 := by
  have hp01 : p0 < p1 := Fin.lt_def.mpr (by omega)
  rw [bzPreActE_ι_mul_ι]
  by_cases hj : j = p1
  · subst j
    simp only [↓reduceIte, hk_p1]
    have hsr := bzGen_same_row (K := K) q i hp01
    calc bzGen q i p1 * bzGen q i p0 + q⁻¹ • (bzGen q i p0 * bzGen q i p1)
        = bzGen q i p1 * bzGen q i p0 + q⁻¹ • ((-q) • (bzGen q i p1 * bzGen q i p0)) := by
          rw [hsr]
      _ = bzGen q i p1 * bzGen q i p0 + (-1 : K) • (bzGen q i p1 * bzGen q i p0) := by
          rw [smul_smul]; congr 2; field_simp [hq]
      _ = 0 := by simp
  · simp [hj]

include hq hp hk_p1 in
/-- The twisted derivation respects $z_{i,j} z_{l,j} = -q z_{l,j} z_{i,j}$ for $i < l$. -/
private theorem bzPreActE_same_col {i l : Fin n} (hil : i < l) (j : Fin m) :
    bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (l, j)) =
      (-q) • bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (l, j) * FreeAlgebra.ι K (i, j)) := by
  have hp01 : p0 < p1 := Fin.lt_def.mpr (by omega)
  rw [bzPreActE_ι_mul_ι, bzPreActE_ι_mul_ι]
  by_cases hj : j = p1
  · subst j
    simp only [↓reduceIte, hk_p1, smul_add, smul_smul]
    rw [bzGen_lt_gt q hil hp01, bzGen_lt_lt q hil hp01]
    have hq1 : (-q) * q⁻¹ = -1 := by field_simp [hq]
    rw [hq1, neg_one_smul]
    calc -(bzGen (K := K) q l p0 * bzGen q i p1) +
          (q - q⁻¹) • -(bzGen q l p1 * bzGen q i p0) +
          q⁻¹ • -(bzGen q l p1 * bzGen q i p0)
        = -(bzGen q l p0 * bzGen q i p1) +
          ((q - q⁻¹) + q⁻¹) • -(bzGen q l p1 * bzGen q i p0) := by
          rw [add_assoc, ← add_smul]
      _ = (-q) • (bzGen q l p1 * bzGen q i p0) + -(bzGen q l p0 * bzGen q i p1) := by
          rw [show (q - q⁻¹) + q⁻¹ = q by ring, smul_neg, ← neg_smul]; abel
  · simp [hj]

include hp hk_p0 hk_other in
/-- The twisted derivation respects $z_{i,j} z_{i,r} = -q z_{i,r} z_{i,j}$ for $j < r$. -/
private theorem bzPreActE_same_row (i : Fin n) {j r : Fin m} (hjr : j < r) :
    bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (i, r)) =
      (-q) • bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (i, r) * FreeAlgebra.ι K (i, j)) := by
  have hp01 : p0 < p1 := Fin.lt_def.mpr (by omega)
  rw [bzPreActE_ι_mul_ι, bzPreActE_ι_mul_ι]
  by_cases hj : j = p1
  · subst j
    have hrne : r ≠ p1 := ne_of_gt hjr
    have hrne0 : r ≠ p0 := ne_of_gt (lt_trans hp01 hjr)
    have hkr : kGen r = 1 := hk_other r hrne0 hrne
    simp only [↓reduceIte, hrne, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
      hkr, one_smul]
    exact bzGen_same_row q i (lt_trans hp01 hjr)
  · by_cases hr : r = p1
    · subst r
      by_cases hj0 : j = p0
      · subst j
        simp only [hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero,
          hk_p0, bzGen_sq_zero]
      · have hkj : kGen j = 1 := hk_other j hj0 hj
        have hjlt0 : j < p0 := by
          have h1 := Fin.lt_def.mp hjr
          have h2 := Fin.val_ne_of_ne hj0
          exact Fin.lt_def.mpr (by omega)
        simp only [hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
          hkj, one_smul]
        exact bzGen_same_row q i hjlt0
    · simp [hj, hr]

include hp hk_p0 hk_other in
/-- The twisted derivation respects $z_{i,j} z_{l,r} = -z_{l,r} z_{i,j}$ for $i < l$, $j < r$. -/
private theorem bzPreActE_lt_lt {i l : Fin n} {j r : Fin m} (hil : i < l) (hjr : j < r) :
    bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (l, r)) =
      -bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (l, r) * FreeAlgebra.ι K (i, j)) := by
  have hp01 : p0 < p1 := Fin.lt_def.mpr (by omega)
  rw [bzPreActE_ι_mul_ι, bzPreActE_ι_mul_ι]
  by_cases hj : j = p1
  · subst j
    have hrne : r ≠ p1 := ne_of_gt hjr
    have hrne0 : r ≠ p0 := ne_of_gt (lt_trans hp01 hjr)
    have hkr : kGen r = 1 := hk_other r hrne0 hrne
    simp only [↓reduceIte, hrne, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
      hkr, one_smul]
    exact bzGen_lt_lt q hil (lt_trans hp01 hjr)
  · by_cases hr : r = p1
    · subst r
      by_cases hj0 : j = p0
      · subst j
        simp only [hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
          hk_p0, ← neg_smul]
        exact bzGen_same_col q hil p0
      · have hkj : kGen j = 1 := hk_other j hj0 hj
        have hjlt0 : j < p0 := by
          have h1 := Fin.lt_def.mp hjr
          have h2 := Fin.val_ne_of_ne hj0
          exact Fin.lt_def.mpr (by omega)
        simp only [hj, ↓reduceIte, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
          hkj, one_smul]
        exact bzGen_lt_lt q hil hjlt0
    · simp [hj, hr]

include hq hp hk_p0 hk_other in
/-- The twisted derivation respects
$z_{i,j} z_{l,r} = -z_{l,r} z_{i,j} + (q - q^{-1}) z_{i,r} z_{l,j}$ for $i < l$, $r < j$. -/
private theorem bzPreActE_lt_gt {i l : Fin n} {j r : Fin m} (hil : i < l) (hjr : r < j) :
    bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (i, j) * FreeAlgebra.ι K (l, r)) =
      -bzPreActE q n p0 p1 kGen (FreeAlgebra.ι K (l, r) * FreeAlgebra.ι K (i, j)) +
        (q - q⁻¹) • bzPreActE q n p0 p1 kGen
          (FreeAlgebra.ι K (i, r) * FreeAlgebra.ι K (l, j)) := by
  have hp01 : p0 < p1 := Fin.lt_def.mpr (by omega)
  rw [bzPreActE_ι_mul_ι, bzPreActE_ι_mul_ι, bzPreActE_ι_mul_ι]
  by_cases hr : r = p1
  · subst r
    have hjne : j ≠ p1 := ne_of_gt hjr
    have hjne0 : j ≠ p0 := ne_of_gt (lt_trans hp01 hjr)
    have hkj : kGen j = 1 := hk_other j hjne0 hjne
    simp only [↓reduceIte, hjne, mul_zero, zero_mul, smul_zero, add_zero, zero_add,
      hkj, one_smul]
    exact bzGen_lt_gt q hil (lt_trans hp01 hjr)
  · by_cases hj : j = p1
    · subst j
      by_cases hr0 : r = p0
      · subst r
        simp only [hr, ↓reduceIte, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
          hk_p0]
        have hsc := bzGen_same_col (K := K) q hil p0
        have hrev : -(bzGen (K := K) q l p0 * bzGen q i p0) =
            q⁻¹ • (bzGen q i p0 * bzGen q l p0) := by
          rw [hsc, smul_smul]
          have h1 : q⁻¹ * (-q) = -1 := by field_simp [hq]
          rw [h1, neg_one_smul]
        rw [hrev, ← add_smul]
        congr 1; ring
      · have hkr : kGen r = 1 := hk_other r hr0 hr
        have hrlt0 : r < p0 := by
          have h1 := Fin.lt_def.mp hjr
          have h2 := Fin.val_ne_of_ne hr0
          exact Fin.lt_def.mpr (by omega)
        simp only [hr, ↓reduceIte, mul_zero, zero_mul, smul_zero, zero_add, add_zero,
          hkr, one_smul]
        exact bzGen_lt_gt q hil hrlt0
    · simp [hj, hr]

include hq hp hk_p0 hk_p1 hk_other in
/-- The twisted derivation `bzPreActE` respects the relations of `BZExtAlg K q n m`, for adjacent
columns $p_0 < p_1$ and the column scalars of $K_p$. -/
private theorem bzActE_rel ⦃a b : FreeAlgebra K (Fin n × Fin m)⦄ (hr : BZRel K q n m a b) :
    bzPreActE q n p0 p1 kGen a = bzPreActE q n p0 p1 kGen b := by
  cases hr with
  | sq_zero i j => rw [bzPreActE_sq_zero q hq hp kGen hk_p1, map_zero]
  | same_col hil j => rw [bzPreActE_same_col q hq hp kGen hk_p1 hil, map_smul]
  | same_row i hjr => rw [bzPreActE_same_row q hp kGen hk_p0 hk_other i hjr, map_smul]
  | lt_lt hil hjr => rw [bzPreActE_lt_lt q hp kGen hk_p0 hk_other hil hjr, map_neg]
  | lt_gt hil hjr =>
    rw [bzPreActE_lt_gt q hq hp kGen hk_p0 hk_other hil hjr, map_add, map_neg, map_smul]

end PreActE

/-- Raising operator $E_p \in U_q(\mathfrak{gl}_m)$ on `BZExtAlg K q n m`: the linear map with
$E_p(z_{i,p+1}) = z_{i,p}$, $E_p(z_{i,j}) = 0$ for $j \ne p + 1$, and
$E_p(xy) = E_p(x) K_p(y) + x E_p(y)$. -/
def bzActE (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    Module.End K (BZExtAlg K q n m) :=
  ringQuotTwistedDeriv (AlgHom.id K _) (bzScale q 1 (bzKScale q p))
    (fun ij ↦ if ij.snd = ⟨p.val + 1, by omega⟩ then bzGen q ij.fst ⟨p.val, by omega⟩ else 0)
    (bzActE_rel q hq (n := n) (m := m) (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl _
      (bzKScale_left q p) (bzKScale_right q p)
      fun j h0 h1 ↦ bzKScale_other q p j (Fin.val_ne_of_ne h0) (Fin.val_ne_of_ne h1))

/-- $E_p(z_{i,p+1}) = z_{i,p}$, and $E_p(z_{i,j}) = 0$ for $j \ne p + 1$. -/
@[simp] theorem bzActE_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (i : Fin n) (j : Fin m) :
    bzActE q hq p (bzGen q i j) =
      if j = ⟨p.val + 1, by omega⟩ then bzGen q i ⟨p.val, by omega⟩ else 0 := by
  rw [bzGen_eq, bzActE, ringQuotTwistedDeriv_mkAlgHom, freeTwistedDeriv_ι]

/-- $E_p(1) = 0$. -/
@[simp] theorem bzActE_one (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    bzActE q hq p (1 : BZExtAlg K q n m) = 0 :=
  ringQuotTwistedDeriv_one _ _ _ _

/-- Twisted Leibniz rule $E_p(xy) = E_p(x) K_p(y) + x E_p(y)$. -/
theorem bzActE_mul (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (x y : BZExtAlg K q n m) :
    bzActE q hq p (x * y) = bzActE q hq p x * bzActK q hq p y + x * bzActE q hq p y := by
  rw [bzActE, ringQuotTwistedDeriv_mul, add_comm]
  rfl

/-- Lowering operator $F_p \in U_q(\mathfrak{gl}_m)$ on `BZExtAlg K q n m`: the linear map with
$F_p(z_{i,p}) = z_{i,p+1}$, $F_p(z_{i,j}) = 0$ for $j \ne p$, and
$F_p(xy) = F_p(x) y + K_p^{-1}(x) F_p(y)$. It is the conjugate of the raising operator for the
reversed column by the anti-involution `bzRev`. -/
def bzActF (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    Module.End K (BZExtAlg K q n m) :=
  bzRev q ∘ₗ bzActE q hq p.rev ∘ₗ bzRev q

/-- $F_p$ is the conjugate of $E$ for the reversed column by the anti-involution `bzRev`. -/
theorem bzActF_apply (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (x : BZExtAlg K q n m) :
    bzActF q hq p x = bzRev q (bzActE q hq p.rev (bzRev q x)) := by
  rfl

/-- Reversal exchanges column $p + 1$ of the reversed index with column $p$. -/
theorem rev_rev_succ {m : ℕ} (p : Fin (m - 1)) :
    Fin.rev (⟨p.rev.val + 1, by omega⟩ : Fin m) = ⟨p.val, by omega⟩ := by
  have := p.isLt
  exact Fin.ext (by simp only [Fin.val_rev]; omega)

/-- Reversal exchanges column $p$ of the reversed index with column $p + 1$. -/
theorem rev_rev_castSucc {m : ℕ} (p : Fin (m - 1)) :
    Fin.rev (⟨p.rev.val, by omega⟩ : Fin m) = ⟨p.val + 1, by omega⟩ := by
  have := p.isLt
  exact Fin.ext (by simp only [Fin.val_rev]; omega)

/-- $F_p(z_{i,p}) = z_{i,p+1}$, and $F_p(z_{i,j}) = 0$ for $j \ne p$. -/
@[simp] theorem bzActF_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (i : Fin n) (j : Fin m) :
    bzActF q hq p (bzGen q i j) =
      if j = ⟨p.val, by omega⟩ then bzGen q i ⟨p.val + 1, by omega⟩ else 0 := by
  have h : j.rev = ⟨p.rev.val + 1, by omega⟩ ↔ j = ⟨p.val, by omega⟩ := by
    have := p.isLt
    simp only [Fin.ext_iff, Fin.val_rev]
    omega
  simp only [bzActF_apply, bzRev_bzGen, bzActE_bzGen, h]
  split_ifs
  · rw [bzRev_bzGen, Fin.rev_rev, rev_rev_castSucc]
  · exact map_zero _

/-- $F_p(1) = 0$. -/
@[simp] theorem bzActF_one (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) :
    bzActF q hq p (1 : BZExtAlg K q n m) = 0 := by
  simp [bzActF_apply]

/-- Twisted Leibniz rule $F_p(xy) = F_p(x) y + K_p^{-1}(x) F_p(y)$. -/
theorem bzActF_mul (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (x y : BZExtAlg K q n m) :
    bzActF q hq p (x * y) = bzActF q hq p x * y + bzActKInv q hq p x * bzActF q hq p y := by
  have hK : (1 : Fin n → K) ∘ Fin.rev = 1 := rfl
  have hk : bzKScale q p.rev ∘ Fin.rev = (bzKScale q p)⁻¹ := funext fun j ↦ bzKScale_rev q p j
  simp only [bzActF_apply, bzRev_mul, bzActE_mul, map_add, bzRev_bzRev, bzActK_apply,
    bzRev_bzScale, bzActKInv_apply, hK, hk]
  exact add_comm _ _

/-- A rescaling commutes with $E_p$ up to the ratio of its scalars on columns $p$ and $p + 1$. -/
theorem bzScale_bzActE (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (a : Fin n → K)
    (b : Fin m → K) (hb : b ⟨p.val + 1, by omega⟩ ≠ 0) (x : BZExtAlg K q n m) :
    bzScale q a b (bzActE q hq p x) =
      (b ⟨p.val, by omega⟩ / b ⟨p.val + 1, by omega⟩) • bzActE q hq p (bzScale q a b x) := by
  rw [← sub_eq_zero]
  refine LinearMap.congr_fun (bzExtAlg_twistedDeriv_eq_zero
    ((bzScale q a b).toLinearMap ∘ₗ bzActE q hq p -
      (b ⟨p.val, by omega⟩ / b ⟨p.val + 1, by omega⟩) • (bzActE q hq p ∘ₗ
        (bzScale q a b).toLinearMap))
    (bzScale q a b) ((bzScale q a b).comp (bzActK q hq p).toAlgHom) ?_ (by simp) ?_) x
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, bzActE_mul, map_add,
      map_mul, bzActK_apply, bzScale_comm q 1 a (bzKScale q p) b, smul_add, smul_mul_assoc,
      mul_smul_comm, sub_mul, mul_sub]
    abel
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, bzActE_bzGen, bzScale_bzGen, map_smul]
    split_ifs with hj
    · subst hj
      rw [bzScale_bzGen, smul_smul, sub_eq_zero]
      congr 1
      field_simp
    · simp

/-- A rescaling commutes with $F_p$ up to the ratio of its scalars on columns $p + 1$ and $p$. -/
theorem bzScale_bzActF (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (a : Fin n → K)
    (b : Fin m → K) (hb : b ⟨p.val, by omega⟩ ≠ 0) (x : BZExtAlg K q n m) :
    bzScale q a b (bzActF q hq p x) =
      (b ⟨p.val + 1, by omega⟩ / b ⟨p.val, by omega⟩) • bzActF q hq p (bzScale q a b x) := by
  have h := bzScale_bzActE q hq p.rev (a ∘ Fin.rev) (b ∘ Fin.rev)
    (by simpa only [Function.comp_apply, rev_rev_succ] using hb) (bzRev q x)
  simp only [Function.comp_apply, rev_rev_succ, rev_rev_castSucc] at h
  have h' := congrArg (bzRev q) h
  rw [bzRev_bzScale, map_smul, ← bzRev_bzScale q a b x] at h'
  simpa only [bzActF_apply, Function.comp_def, Fin.rev_rev, bzRev_bzRev] using h'

/-- `K_r E_p = q ^ a_{rp} E_p K_r`. -/
theorem bzActK_bzActE (q : K) (hq : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActK q hq r (bzActE q hq p x) = q ^ cartanEntry r p • bzActE q hq p (bzActK q hq r x) := by
  rw [bzActK_apply, bzActK_apply, bzScale_bzActE q hq p _ _ (bzKScale_ne_zero hq r _),
    bzKScale_div]

/-- `K_r⁻¹ E_p = q ^ (-a_{rp}) E_p K_r⁻¹`. -/
theorem bzActKInv_bzActE (q : K) (hq : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActKInv q hq r (bzActE q hq p x) =
      q ^ (-cartanEntry r p) • bzActE q hq p (bzActKInv q hq r x) := by
  rw [bzActKInv_apply, bzActKInv_apply, bzScale_bzActE q hq p _ _
    (inv_ne_zero (bzKScale_ne_zero hq r _)), Pi.inv_apply, Pi.inv_apply, inv_div_inv,
    ← inv_div, bzKScale_div, zpow_neg]

/-- `K_r F_p = q ^ (-a_{rp}) F_p K_r`. -/
theorem bzActK_bzActF (q : K) (hq : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActK q hq r (bzActF q hq p x) =
      q ^ (-cartanEntry r p) • bzActF q hq p (bzActK q hq r x) := by
  rw [bzActK_apply, bzActK_apply, bzScale_bzActF q hq p _ _ (bzKScale_ne_zero hq r _),
    ← inv_div, bzKScale_div, zpow_neg]

/-- `K_r⁻¹ F_p = q ^ a_{rp} F_p K_r⁻¹`. -/
theorem bzActKInv_bzActF (q : K) (hq : q ≠ 0) {n m : ℕ} (r p : Fin (m - 1))
    (x : BZExtAlg K q n m) :
    bzActKInv q hq r (bzActF q hq p x) =
      q ^ cartanEntry r p • bzActF q hq p (bzActKInv q hq r x) := by
  rw [bzActKInv_apply, bzActKInv_apply, bzScale_bzActF q hq p _ _
    (inv_ne_zero (bzKScale_ne_zero hq r _)), Pi.inv_apply, Pi.inv_apply, inv_div_inv,
    bzKScale_div]

/-- Commutator relation `[E_p, F_r] = δ_{p, r} (q - q⁻¹)⁻¹ (K_p - K_p⁻¹)` on `BZExtAlg K q n m`. -/
theorem bzActE_comm_bzActF (q : K) (hq0 : q ≠ 0) (hq : q - q⁻¹ ≠ 0) {n m : ℕ}
    (p r : Fin (m - 1)) :
    bzActE (n := n) q hq0 p ∘ₗ bzActF q hq0 r - bzActF q hq0 r ∘ₗ bzActE q hq0 p =
      if p = r then
        (q - q⁻¹)⁻¹ • ((bzActK q hq0 p).toLinearMap - (bzActKInv q hq0 p).toLinearMap)
      else 0 := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (bzActKInv q hq0 r).toAlgHom (bzActK q hq0 p).toAlgHom
    ?_ ?_ ?_
  · intro x y
    have h1 : bzActE q hq0 p (bzActKInv q hq0 r x) * bzActK q hq0 p (bzActF q hq0 r y) =
        bzActKInv q hq0 r (bzActE q hq0 p x) * bzActF q hq0 r (bzActK q hq0 p y) := by
      rw [bzActKInv_bzActE, bzActK_bzActF, cartanEntry_symm r p, smul_mul_assoc, mul_smul_comm]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_mul, bzActF_mul,
      map_add, AlgEquiv.coe_toAlgHom]
    split_ifs with hpr
    · subst hpr
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
        map_mul, smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
      rw [h1]; abel
    · simp only [LinearMap.zero_apply, sub_zero, sub_mul, mul_sub]
      rw [h1]; abel
  · split_ifs <;> simp
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_bzGen, bzActF_bzGen]
    by_cases hpr : p = r
    · subst hpr
      simp only [↓reduceIte, LinearMap.smul_apply, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
        bzActK_bzGen, bzActKInv_bzGen, bzKScale]
      by_cases hj0 : j.val = p.val
      · have hEq0 : j = ⟨p.val, by omega⟩ := Fin.ext hj0
        have hNe1 : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp only; omega)
        simp only [hEq0, ↓reduceIte, hNe1, map_zero, bzActE_bzGen, sub_zero,
          ← sub_smul, smul_smul, sub_eq_zero]
        have h1 : (q - q⁻¹)⁻¹ * (q - q⁻¹) = 1 := inv_mul_cancel₀ hq
        rw [h1, one_smul]
      · by_cases hj1 : j.val = p.val + 1
        · have hEq1 : j = ⟨p.val + 1, by omega⟩ := Fin.ext hj1
          have hNe0 : (⟨p.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp only; omega)
          have hne_val : p.val + 1 ≠ p.val := by omega
          simp only [hEq1, ↓reduceIte, hNe0, map_zero, bzActF_bzGen, zero_sub, hne_val,
            inv_inv, ← sub_smul, smul_smul, sub_eq_zero]
          have h1 : (q - q⁻¹)⁻¹ * (q⁻¹ - q) = -1 := by
            rw [show q⁻¹ - q = -(q - q⁻¹) by ring, mul_neg, inv_mul_cancel₀ hq]
          rw [h1, neg_one_smul]
        · have hNe0 : j ≠ ⟨p.val, by omega⟩ := fun h ↦ hj0 (congrArg Fin.val h)
          have hNe1 : j ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ hj1 (congrArg Fin.val h)
          simp [hNe0, hNe1, hj0, hj1]
    · simp only [hpr, ↓reduceIte, LinearMap.zero_apply, sub_zero]
      by_cases hjr : j = ⟨r.val, by omega⟩
      · subst hjr
        have hne1 : (⟨r.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦
          hpr (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        by_cases h2 : (⟨r.val, by omega⟩ : Fin m) = ⟨p.val + 1, by omega⟩
        · simp [hne1, h2]
        · simp [hne1, h2]
      · by_cases hjp : j = ⟨p.val + 1, by omega⟩
        · subst hjp
          have hne_p0 : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨r.val, by omega⟩ := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; exact hpr (Fin.ext hv)
          simp [hjr, hne_p0]
        · simp [hjr, hjp]

/-- Distant `E` generators commute on `BZExtAlg K q n m`. -/
theorem bzActE_comm_of_far (q : K) (hq : q ≠ 0) {n m : ℕ} {p r : Fin (m - 1)}
    (hfar : p.val + 1 < r.val ∨ r.val + 1 < p.val) :
    bzActE (n := n) q hq p ∘ₗ bzActE q hq r = bzActE q hq r ∘ₗ bzActE q hq p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ _ _ (commutator_twistedDeriv_mul _ _
    (AlgHom.id K _) (bzActK q hq p).toAlgHom (AlgHom.id K _) (bzActK q hq r).toAlgHom
    (bzActE_mul q hq p) (bzActE_mul q hq r) (fun _ ↦ rfl)
    (fun x ↦ by simpa [cartanEntry_of_dist hfar] using bzActK_bzActE q hq p r x) (fun _ ↦ rfl)
    (fun x ↦ by simpa [cartanEntry_of_dist hfar.symm] using bzActK_bzActE q hq r p x)
    (fun _ ↦ rfl) (fun x ↦ bzScale_comm q 1 1 _ _ x)) (by simp) ?_
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_bzGen]
    have hne1 : (⟨r.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    have hne2 : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨r.val + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    split_ifs <;> simp [hne1, hne2]

/-- Distant `F` generators commute on `BZExtAlg K q n m`. -/
theorem bzActF_comm_of_far (q : K) (hq : q ≠ 0) {n m : ℕ} {p r : Fin (m - 1)}
    (hfar : p.val + 1 < r.val ∨ r.val + 1 < p.val) :
    bzActF (n := n) q hq p ∘ₗ bzActF q hq r = bzActF q hq r ∘ₗ bzActF q hq p := by
  have hp := p.isLt
  have hr := r.isLt
  ext x
  have h := LinearMap.congr_fun (bzActE_comm_of_far (n := n) q hq (p := p.rev) (r := r.rev)
    (by simp only [Fin.val_rev]; omega)) (bzRev q x)
  simpa only [LinearMap.comp_apply, bzActF_apply, bzRev_bzRev] using congrArg (bzRev q) h

/-- Quantum Serre relation for adjacent `E` generators on `BZExtAlg K q n m`. -/
theorem bzActE_serre (q : K) (hq : q ≠ 0) {n m : ℕ} {p r : Fin (m - 1)}
    (hadj : p.val + 1 = r.val ∨ r.val + 1 = p.val) :
    bzActE (n := n) q hq p ∘ₗ bzActE q hq p ∘ₗ bzActE q hq r +
        bzActE q hq r ∘ₗ bzActE q hq p ∘ₗ bzActE q hq p =
      (q + q⁻¹) • (bzActE q hq p ∘ₗ bzActE q hq r ∘ₗ bzActE q hq p) := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ (AlgHom.id K _)
    (((bzActK q hq p).toAlgHom.comp (bzActK q hq p).toAlgHom).comp
      (bzActK q hq r).toAlgHom) ?_ ?_ ?_
  · intro x y
    have hKcomm : ∀ z : BZExtAlg K q n m, bzActK q hq p (bzActK q hq r z) =
        bzActK q hq r (bzActK q hq p z) := fun z ↦ bzScale_comm q 1 1 _ _ z
    have hEK : ∀ (s t : Fin (m - 1)) (z : BZExtAlg K q n m), bzActE q hq s (bzActK q hq t z) =
        q ^ (-cartanEntry t s) • bzActK q hq t (bzActE q hq s z) := fun s t z ↦ by
      rw [bzActK_bzActE, smul_smul, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_smul]
    have hEpKp : ∀ z, bzActE q hq p (bzActK q hq p z) =
        (q⁻¹ ^ 2) • bzActK q hq p (bzActE q hq p z) := fun z ↦ by
      rw [hEK, cartanEntry_self, zpow_neg, zpow_ofNat, inv_pow]
    have hEpKr : ∀ z, bzActE q hq p (bzActK q hq r z) =
        q • bzActK q hq r (bzActE q hq p z) := fun z ↦ by
      rw [hEK, cartanEntry_of_adj hadj.symm, neg_neg, zpow_one]
    have hErKp : ∀ z, bzActE q hq r (bzActK q hq p z) =
        q • bzActK q hq p (bzActE q hq r z) := fun z ↦ by
      rw [hEK, cartanEntry_of_adj hadj, neg_neg, zpow_one]
    have hq_c : q * q⁻¹ ^ 2 = q⁻¹ := by field_simp [hq]
    have hq_c' : q⁻¹ ^ 2 * q = q⁻¹ := by field_simp [hq]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, AlgHom.id_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      bzActE_mul, map_add, map_smul, hEpKp, hEpKr, hErKp, hKcomm, add_mul, mul_add, sub_mul,
      mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, add_smul, smul_smul, hq_c, hq_c',
      mul_inv_cancel₀ hq, inv_mul_cancel₀ hq]
    module
  · simp
  · intro i j
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, bzActE_bzGen]
    have hne_pp : (⟨p.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    by_cases hjr : j = ⟨r.val + 1, by omega⟩
    · subst hjr
      have hne_rp : (⟨r.val + 1, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ :=
        Fin.ne_of_val_ne (by dsimp only; omega)
      simp only [hne_rp, ↓reduceIte, map_zero, bzActE_bzGen, smul_zero, add_zero, sub_zero]
      by_cases h1 : (⟨r.val, by omega⟩ : Fin m) = ⟨p.val + 1, by omega⟩
      · simp [h1, hne_pp]
      · simp [h1]
    · by_cases hjp : j = ⟨p.val + 1, by omega⟩
      · subst hjp
        simp only [hjr, ↓reduceIte, map_zero, bzActE_bzGen, hne_pp, add_zero, zero_sub,
          neg_eq_zero]
        by_cases h1 : (⟨p.val, by omega⟩ : Fin m) = ⟨r.val + 1, by omega⟩
        · have h1v := congrArg Fin.val h1; dsimp at h1v
          have hne_r0 : (⟨r.val, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp only; omega)
          simp [h1, hne_r0]
        · simp [h1]
      · simp [hjr, hjp]

/-- Quantum Serre relation for adjacent `F` generators on `BZExtAlg K q n m`. -/
theorem bzActF_serre (q : K) (hq : q ≠ 0) {n m : ℕ} {p r : Fin (m - 1)}
    (hadj : p.val + 1 = r.val ∨ r.val + 1 = p.val) :
    bzActF (n := n) q hq p ∘ₗ bzActF q hq p ∘ₗ bzActF q hq r +
        bzActF q hq r ∘ₗ bzActF q hq p ∘ₗ bzActF q hq p =
      (q + q⁻¹) • (bzActF q hq p ∘ₗ bzActF q hq r ∘ₗ bzActF q hq p) := by
  have hp := p.isLt
  have hr := r.isLt
  ext x
  have h := LinearMap.congr_fun (bzActE_serre (n := n) q hq (p := p.rev) (r := r.rev)
    (by simp only [Fin.val_rev]; omega)) (bzRev q x)
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, bzActF_apply,
    bzRev_bzRev, map_add, map_smul] using congrArg (bzRev q) h

end TwistedDerivations

/-! ### The row operators of $U_q(\mathfrak{gl}_n)$; they commute with the column operators -/

section DualAction

variable {K : Type u} [Field K]

/-- Dual Cartan automorphism $K_i^{\mathfrak{sl}_n}$ on `BZExtAlg K q n m` via transpose. -/
def bzDualK (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  ((bzTransposeEquiv q n m).trans (bzActK q hq i)).trans (bzTransposeEquiv q n m).symm

/-- Inverse dual Cartan automorphism $(K_i^{\mathfrak{sl}_n})^{-1}$. -/
def bzDualKInv (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    BZExtAlg K q n m ≃ₐ[K] BZExtAlg K q n m :=
  (bzDualK q hq i).symm

/-- Dual raising operator $E_i^{\mathfrak{sl}_n}$ on `BZExtAlg K q n m` via `bzTransposeEquiv`. -/
def bzDualE (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    Module.End K (BZExtAlg K q n m) :=
  (bzTransposeEquiv q n m).symm.toLinearMap ∘ₗ bzActE q hq i ∘ₗ
    (bzTransposeEquiv q n m).toLinearMap

/-- Dual lowering operator $F_i^{\mathfrak{sl}_n}$ on `BZExtAlg K q n m` via `bzTransposeEquiv`. -/
def bzDualF (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    Module.End K (BZExtAlg K q n m) :=
  (bzTransposeEquiv q n m).symm.toLinearMap ∘ₗ bzActF q hq i ∘ₗ
    (bzTransposeEquiv q n m).toLinearMap

/-- The row operator $K_i$ multiplies $z_{a,b}$ by `bzKScale q i a`. -/
@[simp] theorem bzDualK_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (a : Fin n) (b : Fin m) :
    bzDualK q hq i (bzGen q a b) = bzKScale q i a • bzGen q a b := by
  simp [bzDualK, bzActK_bzGen]

/-- The row operator $K_i^{-1}$ multiplies $z_{a,b}$ by the inverse of `bzKScale q i a`. -/
@[simp] theorem bzDualKInv_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (a : Fin n) (b : Fin m) :
    bzDualKInv q hq i (bzGen q a b) = (bzKScale q i a)⁻¹ • bzGen q a b := by
  simp only [bzDualKInv, bzDualK, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm,
    bzTransposeEquiv_bzGen]
  rw [show (bzActK q hq i).symm = bzActKInv q hq i from rfl, bzActKInv_bzGen, map_smul,
    bzTransposeEquiv_symm_bzGen]

/-- The row operator $E_i$ sends $z_{i+1,b}$ to $z_{i,b}$ and kills the other generators. -/
@[simp] theorem bzDualE_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (a : Fin n) (b : Fin m) :
    bzDualE q hq i (bzGen q a b) =
      if a = ⟨i.val + 1, by omega⟩ then bzGen q ⟨i.val, by omega⟩ b else 0 := by
  simp only [bzDualE, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bzTransposeEquiv_bzGen,
    bzActE_bzGen]
  split_ifs <;> simp

/-- The row operator $F_i$ sends $z_{i,b}$ to $z_{i+1,b}$ and kills the other generators. -/
@[simp] theorem bzDualF_bzGen (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (a : Fin n) (b : Fin m) :
    bzDualF q hq i (bzGen q a b) =
      if a = ⟨i.val, by omega⟩ then bzGen q ⟨i.val + 1, by omega⟩ b else 0 := by
  simp only [bzDualF, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, bzTransposeEquiv_bzGen,
    bzActF_bzGen]
  split_ifs <;> simp

/-- The row operator $E_i$ kills `1`. -/
@[simp] theorem bzDualE_one (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    bzDualE (K := K) (n := n) (m := m) q hq i 1 = 0 := by
  simp [bzDualE]

/-- The row operator $F_i$ kills `1`. -/
@[simp] theorem bzDualF_one (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) :
    bzDualF (K := K) (n := n) (m := m) q hq i 1 = 0 := by
  simp [bzDualF]

/-- The row operator $E_i$ is the conjugate of the column operator $E_i$ by the transpose. -/
theorem bzDualE_eq (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzDualE q hq i x =
      (bzTransposeEquiv q n m).symm (bzActE q hq i (bzTransposeEquiv q n m x)) := by rfl

/-- The row operator $F_i$ is the conjugate of the column operator $F_i$ by the transpose. -/
theorem bzDualF_eq (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzDualF q hq i x =
      (bzTransposeEquiv q n m).symm (bzActF q hq i (bzTransposeEquiv q n m x)) := by rfl

/-- Twisted Leibniz rule for the row operator $E_i$. -/
theorem bzDualE_mul (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x y : BZExtAlg K q n m) :
    bzDualE q hq i (x * y) =
      bzDualE q hq i x * bzDualK q hq i y + x * bzDualE q hq i y := by
  simp only [bzDualE, bzDualK, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.trans_apply, map_mul, bzActE_mul, map_add, AlgEquiv.symm_apply_apply]

/-- Twisted Leibniz rule for the row operator $F_i$. -/
theorem bzDualF_mul (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x y : BZExtAlg K q n m) :
    bzDualF q hq i (x * y) =
      bzDualF q hq i x * y + bzDualKInv q hq i x * bzDualF q hq i y := by
  simp only [bzDualF, bzDualKInv, bzDualK, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm, map_mul, bzActF_mul,
    map_add, AlgEquiv.symm_apply_apply]
  rfl
/-- The row operator $K_i$ is the rescaling of rows by `bzKScale q i`. -/
theorem bzDualK_apply (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) (x : BZExtAlg K q n m) :
    bzDualK q hq i x = bzScale q (bzKScale q i) 1 x := by
  have h := bzTransposeEquiv_bzScale q (bzKScale q i) 1 x
  simp only [bzDualK, AlgEquiv.trans_apply, bzActK_apply, ← h, AlgEquiv.symm_apply_apply]

/-- The row operator $K_i^{-1}$ is the rescaling of rows by the inverse of `bzKScale q i`. -/
theorem bzDualKInv_apply (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (x : BZExtAlg K q n m) :
    bzDualKInv q hq i x = bzScale q (bzKScale q i)⁻¹ 1 x := by
  have h := bzTransposeEquiv_bzScale q (bzKScale q i)⁻¹ 1 x
  simp only [bzDualKInv, bzDualK, AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm]
  rw [show (bzActK q hq i).symm = bzActKInv q hq i from rfl, bzActKInv_apply, ← h,
    AlgEquiv.symm_apply_apply]

/-- A rescaling commutes with $E_i^{\mathfrak{sl}_n}$ up to the ratio of its scalars on rows $i$
and $i + 1$. -/
theorem bzScale_bzDualE (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) (a : Fin n → K)
    (b : Fin m → K) (ha : a ⟨i.val + 1, by omega⟩ ≠ 0) (x : BZExtAlg K q n m) :
    bzScale q a b (bzDualE q hq i x) =
      (a ⟨i.val, by omega⟩ / a ⟨i.val + 1, by omega⟩) • bzDualE q hq i (bzScale q a b x) := by
  have h := congrArg (bzTransposeEquiv q m n)
    (bzScale_bzActE q hq i b a ha (bzTransposeEquiv q n m x))
  rw [bzTransposeEquiv_bzScale, map_smul, ← bzTransposeEquiv_bzScale q a b x] at h
  simpa only [bzDualE_eq, bzDualF_eq, bzTransposeEquiv_symm] using h

/-- A rescaling commutes with $F_i^{\mathfrak{sl}_n}$ up to the ratio of its scalars on rows
$i + 1$ and $i$. -/
theorem bzScale_bzDualF (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1)) (a : Fin n → K)
    (b : Fin m → K) (ha : a ⟨i.val, by omega⟩ ≠ 0) (x : BZExtAlg K q n m) :
    bzScale q a b (bzDualF q hq i x) =
      (a ⟨i.val + 1, by omega⟩ / a ⟨i.val, by omega⟩) • bzDualF q hq i (bzScale q a b x) := by
  have h := congrArg (bzTransposeEquiv q m n)
    (bzScale_bzActF q hq i b a ha (bzTransposeEquiv q n m x))
  rw [bzTransposeEquiv_bzScale, map_smul, ← bzTransposeEquiv_bzScale q a b x] at h
  simpa only [bzDualE_eq, bzDualF_eq, bzTransposeEquiv_symm] using h

/-- Column rescalings commute with the row operators $E_i^{\mathfrak{sl}_n}$. -/
private theorem bzScale_col_bzDualE (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (b : Fin m → K) (x : BZExtAlg K q n m) :
    bzScale q 1 b (bzDualE q hq i x) = bzDualE q hq i (bzScale q 1 b x) := by
  simpa using bzScale_bzDualE q hq i 1 b one_ne_zero x

/-- Column rescalings commute with the row operators $F_i^{\mathfrak{sl}_n}$. -/
private theorem bzScale_col_bzDualF (q : K) (hq : q ≠ 0) {n m : ℕ} (i : Fin (n - 1))
    (b : Fin m → K) (x : BZExtAlg K q n m) :
    bzScale q 1 b (bzDualF q hq i x) = bzDualF q hq i (bzScale q 1 b x) := by
  simpa using bzScale_bzDualF q hq i 1 b one_ne_zero x

/-- Row rescalings commute with the column operators $E_p$. -/
private theorem bzScale_row_bzActE (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (a : Fin n → K) (x : BZExtAlg K q n m) :
    bzScale q a 1 (bzActE q hq p x) = bzActE q hq p (bzScale q a 1 x) := by
  simpa using bzScale_bzActE q hq p a 1 one_ne_zero x

/-- Row rescalings commute with the column operators $F_p$. -/
private theorem bzScale_row_bzActF (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (a : Fin n → K) (x : BZExtAlg K q n m) :
    bzScale q a 1 (bzActF q hq p x) = bzActF q hq p (bzScale q a 1 x) := by
  simpa using bzScale_bzActF q hq p a 1 one_ne_zero x

/-- Exact commutativity `[E_p^{\mathfrak{gl}_m}, E_i^{\mathfrak{sl}_n}] = 0`. -/
theorem bzActE_comm_dualE (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActE (n := n) (m := m) q hq p ∘ₗ bzDualE q hq i = bzDualE q hq i ∘ₗ bzActE q hq p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ _ _ (commutator_twistedDeriv_mul _ _
    (AlgHom.id K _) (bzActK q hq p).toAlgHom (AlgHom.id K _) (bzDualK q hq i).toAlgHom
    (bzActE_mul q hq p) (bzDualE_mul q hq i) (fun _ ↦ rfl)
    (fun x ↦ bzScale_col_bzDualE q hq i _ x) (fun _ ↦ rfl)
    (fun x ↦ by
      simpa only [AlgEquiv.coe_toAlgHom, bzDualK_apply]
        using bzScale_row_bzActE q hq p _ x) (fun _ ↦ rfl)
    (fun x ↦ by
      simpa only [AlgEquiv.coe_toAlgHom, bzDualK_apply, bzActK_apply]
        using bzScale_comm q _ 1 1 _ x)) (by simp) ?_
  intro a b
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_bzGen, bzDualE_bzGen]
  split_ifs <;> simp [*, bzActE_bzGen, bzDualE_bzGen]

/-- Exact commutativity `[E_p^{\mathfrak{gl}_m}, F_i^{\mathfrak{sl}_n}] = 0`. -/
theorem bzActE_comm_dualF (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActE (n := n) (m := m) q hq p ∘ₗ bzDualF q hq i = bzDualF q hq i ∘ₗ bzActE q hq p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ _ _ (commutator_twistedDeriv_mul _ _
    (AlgHom.id K _) (bzActK q hq p).toAlgHom (bzDualKInv q hq i).toAlgHom (AlgHom.id K _)
    (bzActE_mul q hq p) (bzDualF_mul q hq i) (fun _ ↦ rfl)
    (fun x ↦ bzScale_col_bzDualF q hq i _ x)
    (fun x ↦ by
      simpa only [AlgEquiv.coe_toAlgHom, bzDualKInv_apply]
        using bzScale_row_bzActE q hq p _ x)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)) (by simp) ?_
  intro a b
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActE_bzGen, bzDualF_bzGen]
  split_ifs <;> simp [*, bzActE_bzGen, bzDualF_bzGen]

/-- Exact commutativity `[F_p^{\mathfrak{gl}_m}, E_i^{\mathfrak{sl}_n}] = 0`. -/
theorem bzActF_comm_dualE (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActF (n := n) (m := m) q hq p ∘ₗ bzDualE q hq i = bzDualE q hq i ∘ₗ bzActF q hq p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ _ _ (commutator_twistedDeriv_mul _ _
    (bzActKInv q hq p).toAlgHom (AlgHom.id K _) (AlgHom.id K _) (bzDualK q hq i).toAlgHom
    (bzActF_mul q hq p) (bzDualE_mul q hq i)
    (fun x ↦ by
      simpa only [AlgEquiv.coe_toAlgHom, bzActKInv_apply]
        using bzScale_col_bzDualE q hq i _ x)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x ↦ by
      simpa only [AlgEquiv.coe_toAlgHom, bzDualK_apply]
        using bzScale_row_bzActF q hq p _ x)
    (fun _ ↦ rfl) (fun _ ↦ rfl)) (by simp) ?_
  intro a b
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActF_bzGen, bzDualE_bzGen]
  split_ifs <;> simp [*, bzActF_bzGen, bzDualE_bzGen]

/-- Exact commutativity `[F_p^{\mathfrak{gl}_m}, F_i^{\mathfrak{sl}_n}] = 0`. -/
theorem bzActF_comm_dualF (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) (i : Fin (n - 1)) :
    bzActF (n := n) (m := m) q hq p ∘ₗ bzDualF q hq i = bzDualF q hq i ∘ₗ bzActF q hq p := by
  rw [← sub_eq_zero]
  refine bzExtAlg_twistedDeriv_eq_zero _ _ _ (commutator_twistedDeriv_mul _ _
    (bzActKInv q hq p).toAlgHom (AlgHom.id K _) (bzDualKInv q hq i).toAlgHom (AlgHom.id K _)
    (bzActF_mul q hq p) (bzDualF_mul q hq i)
    (fun x ↦ by
      simpa only [AlgEquiv.coe_toAlgHom, bzActKInv_apply]
        using bzScale_col_bzDualF q hq i _ x)
    (fun _ ↦ rfl)
    (fun x ↦ by
      simpa only [AlgEquiv.coe_toAlgHom, bzDualKInv_apply]
        using bzScale_row_bzActF q hq p _ x)
    (fun _ ↦ rfl)
    (fun x ↦ by
      simpa only [AlgEquiv.coe_toAlgHom, bzDualKInv_apply, bzActKInv_apply]
        using bzScale_comm q _ 1 1 _ x)
    (fun _ ↦ rfl)) (by simp) ?_
  intro a b
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, bzActF_bzGen, bzDualF_bzGen]
  split_ifs <;> simp [*, bzActF_bzGen, bzDualF_bzGen]

end DualAction

end Papers.arxiv_1210_6437
