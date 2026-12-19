/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basis

import Mathlib.Tactic.Abel
import TauCeti.Algebra.Lie.Matrix.Single

/-!
# Chevalley Generators of $\mathfrak{gl}_m$ and Homomorphisms out of $\mathfrak{gl}_m$

The existence half of Serre's presentation of $\mathfrak{gl}_m$ over a field `K` of
characteristic different from $2$. This file is independent of the rest of the formalization.

A *Chevalley system* in a Lie algebra `L` (`IsGlChevalleySystem K m h e f`) consists of elements
$h_j$, $e_i$, $f_i$ satisfying the relations of the diagonal matrix units $E_{jj}$ and of the
adjacent matrix units $E_{i,i+1}$, $E_{i+1,i}$ of $\mathfrak{gl}_m$. The families are indexed by
all natural numbers, so that no statement contains index arithmetic in a type; only the relation
$[e_i, f_i] = h_i - h_{i+1}$ refers to the bound $m$.

* `rootVector e a b` is the iterated bracket $[\dots[e_a, e_{a+1}], \dots, e_{b-1}]$ for $a < b$
  and zero otherwise, and `glRootVector h e f a b` is the image of the matrix unit $E_{ab}$.
* `IsGlChevalleySystem.lie_glRootVector_glRootVector`:
  $[E_{ab}, E_{cd}] = \delta_{bc} E_{ad} - \delta_{da} E_{cb}$.
* `IsGlChevalleySystem.lieHom`: the Lie algebra homomorphism $\mathfrak{gl}_m(K) \to L$.
* `map_lie_of_forall_single`: a linear map out of a matrix algebra is a Lie algebra homomorphism
  as soon as it preserves the brackets of matrix units.

If $(h, e, f)$ is a Chevalley system then so is $(-h, -f, -e)$
(`IsGlChevalleySystem.neg_swap`), which corresponds to composing with the Chevalley involution
$X \mapsto -X^{\mathsf T}$ of $\mathfrak{gl}_m$. Every statement about lowering operators is
obtained from the corresponding statement about raising operators in this way.
-/

public noncomputable section

namespace Papers.arxiv_1210_6437

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-! ### Auxiliary identities in a Lie ring -/

private theorem lie_lie_right (x y z : L) : ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ := by
  rw [lie_lie, ← lie_skew y ⁅x, z⁆, sub_neg_eq_add, add_comm]

private theorem lie_lie_self_right (x y : L) : ⁅⁅x, y⁆, y⁆ = ⁅y, ⁅y, x⁆⁆ := by
  rw [← lie_skew ⁅x, y⁆ y, ← lie_skew x y, lie_neg, neg_neg]

private theorem ite_lie (p : Prop) [Decidable p] (x y z : L) :
    ⁅if p then x else y, z⁆ = if p then ⁅x, z⁆ else ⁅y, z⁆ := by
  split_ifs <;> rfl

private theorem lie_ite (p : Prop) [Decidable p] (x y z : L) :
    ⁅x, if p then y else z⁆ = if p then ⁅x, y⁆ else ⁅x, z⁆ := by
  split_ifs <;> rfl

/-- A linear map from a matrix algebra to a Lie algebra that preserves the brackets of matrix
units is a homomorphism of Lie algebras. -/
theorem map_lie_of_forall_single {n K L : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    [LieRing L] [LieAlgebra K L] (f : Matrix n n K →ₗ[K] L)
    (h : ∀ a b c d, f ⁅Matrix.single a b (1 : K), Matrix.single c d (1 : K)⁆ =
      ⁅f (Matrix.single a b 1), f (Matrix.single c d 1)⁆) (M N : Matrix n n K) :
    f ⁅M, N⁆ = ⁅f M, f N⁆ := by
  have hs : ∀ (a b : n) (x : K), Matrix.single a b x = x • Matrix.single a b (1 : K) :=
    fun a b x ↦ by rw [Matrix.smul_single, smul_eq_mul, mul_one]
  induction M using Matrix.induction_on' with
  | h_zero => rw [zero_lie, map_zero, zero_lie]
  | h_add M M' hM hM' => rw [add_lie, map_add, map_add, add_lie, hM, hM']
  | h_std_basis a b x =>
    induction N using Matrix.induction_on' with
    | h_zero => rw [lie_zero, map_zero, lie_zero]
    | h_add N N' hN hN' => rw [lie_add, map_add, map_add, lie_add, hN, hN']
    | h_std_basis c d y =>
      rw [hs a b x, hs c d y, smul_lie, lie_smul, map_smul, map_smul, map_smul, map_smul, h,
        smul_lie, lie_smul]

/-! ### Chevalley systems -/

/-- The relations satisfied in $\mathfrak{gl}_m$ by $h_j = E_{jj}$, $e_i = E_{i,i+1}$ and
$f_i = E_{i+1,i}$: the Chevalley–Serre relations of type $A_{m-1}$ together with the action of
the diagonal matrix units. -/
structure IsGlChevalleySystem (K : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (m : ℕ) (h e f : ℕ → L) : Prop where
  /-- The $h_j$ commute. -/
  lie_h_h (j k : ℕ) : ⁅h j, h k⁆ = 0
  /-- $[h_j, e_i] = (\delta_{ji} - \delta_{j,i+1}) e_i$. -/
  lie_h_e (j i : ℕ) :
    ⁅h j, e i⁆ = ((if j = i then (1 : K) else 0) - if j = i + 1 then 1 else 0) • e i
  /-- $[h_j, f_i] = (\delta_{j,i+1} - \delta_{ji}) f_i$. -/
  lie_h_f (j i : ℕ) :
    ⁅h j, f i⁆ = ((if j = i + 1 then (1 : K) else 0) - if j = i then 1 else 0) • f i
  /-- $[e_i, f_i] = h_i - h_{i+1}$ for $i + 1 < m$. -/
  lie_e_f_self (i : ℕ) (hi : i + 1 < m) : ⁅e i, f i⁆ = h i - h (i + 1)
  /-- $[e_i, f_j] = 0$ for $i \ne j$. -/
  lie_e_f_of_ne (i j : ℕ) (hij : i ≠ j) : ⁅e i, f j⁆ = 0
  /-- $[e_i, e_j] = 0$ for $i + 1 < j$. -/
  lie_e_e_of_lt (i j : ℕ) (hij : i + 1 < j) : ⁅e i, e j⁆ = 0
  /-- $[f_i, f_j] = 0$ for $i + 1 < j$. -/
  lie_f_f_of_lt (i j : ℕ) (hij : i + 1 < j) : ⁅f i, f j⁆ = 0
  /-- The Serre relation $[e_i, [e_i, e_j]] = 0$ for $|i - j| = 1$. -/
  lie_e_lie_e_e (i j : ℕ) (hij : i + 1 = j ∨ j + 1 = i) : ⁅e i, ⁅e i, e j⁆⁆ = 0
  /-- The Serre relation $[f_i, [f_i, f_j]] = 0$ for $|i - j| = 1$. -/
  lie_f_lie_f_f (i j : ℕ) (hij : i + 1 = j ∨ j + 1 = i) : ⁅f i, ⁅f i, f j⁆⁆ = 0

/-- The iterated bracket $[\dots[e_a, e_{a+1}], \dots, e_{b-1}]$, the image of the matrix unit
$E_{ab}$ for $a < b$. It is zero for $b \le a$. -/
def rootVector (e : ℕ → L) (a : ℕ) : ℕ → L
  | 0 => 0
  | b + 1 => if b = a then e a else ⁅rootVector e a b, e b⁆

/-- The image of the matrix unit $E_{ab}$: an iterated bracket of the $e_i$ for $a < b$, of the
$f_i$ for $b < a$, and $h_a$ for $a = b$. -/
def glRootVector (h e f : ℕ → L) (a b : ℕ) : L :=
  if a < b then rootVector e a b else if b < a then -rootVector (-f) b a else h a

section RootVector

variable {e : ℕ → L} {a b : ℕ}

/-- $E_{a,a+1} = e_a$. -/
@[simp]
theorem rootVector_self_succ (e : ℕ → L) (a : ℕ) : rootVector e a (a + 1) = e a := by
  simp [rootVector]

/-- $E_{a,b+1} = [E_{ab}, e_b]$ for $a < b$. -/
theorem rootVector_succ (e : ℕ → L) (hab : a < b) :
    rootVector e a (b + 1) = ⁅rootVector e a b, e b⁆ := by
  simp [rootVector, hab.ne']

/-- `rootVector e a b` vanishes unless $a < b$. -/
theorem rootVector_of_le (e : ℕ → L) (hab : b ≤ a) : rootVector e a b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [rootVector, ih (by omega), show b ≠ a by omega]

/-- The vectors `rootVector e a b` lie in every Lie subalgebra containing the $e_i$. -/
theorem rootVector_mem {N : LieSubalgebra K L} (he : ∀ i, e i ∈ N) (a b : ℕ) :
    rootVector e a b ∈ N := by
  induction b with
  | zero => exact N.zero_mem
  | succ b ih =>
    rw [rootVector]
    split_ifs
    · exact he a
    · exact N.lie_mem ih (he b)

variable {h f : ℕ → L}

/-- `glRootVector h e f a b` is `rootVector e a b` for $a < b$. -/
theorem glRootVector_of_lt (h e f : ℕ → L) (hab : a < b) :
    glRootVector h e f a b = rootVector e a b := by
  simp [glRootVector, hab]

/-- `glRootVector h e f a a` is $h_a$. -/
@[simp]
theorem glRootVector_self (h e f : ℕ → L) (a : ℕ) : glRootVector h e f a a = h a := by
  simp [glRootVector]

/-- $E_{a,a+1} = e_a$. -/
@[simp]
theorem glRootVector_self_succ (h e f : ℕ → L) (a : ℕ) : glRootVector h e f a (a + 1) = e a := by
  simp [glRootVector]

/-- $E_{a+1,a} = f_a$. -/
@[simp]
theorem glRootVector_succ_self (h e f : ℕ → L) (a : ℕ) : glRootVector h e f (a + 1) a = f a := by
  simp [glRootVector]

/-- Passing to the system $(-h, -f, -e)$ sends $E_{ab}$ to $-E_{ba}$. -/
theorem glRootVector_neg_swap (h e f : ℕ → L) (a b : ℕ) :
    glRootVector (-h) (-f) (-e) a b = -glRootVector h e f b a := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · simp [glRootVector, hab, hab.not_gt]
  · simp
  · simp [glRootVector, hab, hab.not_gt]

/-- The linear map $\mathfrak{gl}_m(K) \to L$ sending $E_{ab}$ to `glRootVector h e f a b`. -/
private def glLinearMap (h e f : ℕ → L) (m : ℕ) : Matrix (Fin m) (Fin m) K →ₗ[K] L where
  toFun M := ∑ a : Fin m, ∑ b : Fin m, M a b • glRootVector h e f a b
  map_add' M N := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private theorem glLinearMap_single (h e f : ℕ → L) {m : ℕ} (a b : Fin m) (r : K) :
    glLinearMap h e f m (Matrix.single a b r) = r • glRootVector h e f a b := by
  simp [glLinearMap, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

end RootVector

namespace IsGlChevalleySystem

variable {m : ℕ} {h e f : ℕ → L} {a b i j : ℕ}

/-- If $(h, e, f)$ is a Chevalley system then so is $(-h, -f, -e)$: the Chevalley involution. -/
theorem neg_swap (c : IsGlChevalleySystem K m h e f) : IsGlChevalleySystem K m (-h) (-f) (-e) where
  lie_h_h j k := by simp [c.lie_h_h]
  lie_h_e j i := by simp [c.lie_h_f, ← neg_smul]
  lie_h_f j i := by simp [c.lie_h_e, ← neg_smul]
  lie_e_f_self i hi := by
    rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, neg_lie, lie_neg, neg_neg,
      ← lie_skew, c.lie_e_f_self i hi]
    abel
  lie_e_f_of_ne i j hij := by
    rw [Pi.neg_apply, Pi.neg_apply, neg_lie, lie_neg, neg_neg, ← lie_skew,
      c.lie_e_f_of_ne j i hij.symm, neg_zero]
  lie_e_e_of_lt i j hij := by simp [c.lie_f_f_of_lt i j hij]
  lie_f_f_of_lt i j hij := by simp [c.lie_e_e_of_lt i j hij]
  lie_e_lie_e_e i j hij := by simp [c.lie_f_lie_f_f i j hij]
  lie_f_lie_f_f i j hij := by simp [c.lie_e_lie_e_e i j hij]

variable (c : IsGlChevalleySystem K m h e f)
include c

/-! ### Brackets of root vectors with the generators -/

/-- $[e_i, e_j] = 0$ for $|i - j| > 1$. -/
theorem lie_e_e_of_far (hij : i + 1 < j ∨ j + 1 < i) : ⁅e i, e j⁆ = 0 := by
  rcases hij with hij | hij
  · exact c.lie_e_e_of_lt i j hij
  · rw [← lie_skew, c.lie_e_e_of_lt j i hij, neg_zero]

/-- $[h_j, E_{ab}] = (\delta_{ja} - \delta_{jb}) E_{ab}$. -/
theorem lie_h_rootVector (j a b : ℕ) :
    ⁅h j, rootVector e a b⁆ =
      ((if j = a then (1 : K) else 0) - if j = b then 1 else 0) • rootVector e a b := by
  rcases Nat.lt_or_ge a b with hab | hab
  swap
  · rw [rootVector_of_le e hab, lie_zero, smul_zero]
  induction b, hab using Nat.le_induction with
  | base => rw [rootVector_self_succ, c.lie_h_e]
  | succ b hab ih =>
    rw [rootVector_succ e hab, leibniz_lie, ih, c.lie_h_e, smul_lie, lie_smul, ← add_smul,
      sub_add_sub_cancel]

/-- $[E_{ab}, e_i] = 0$ when $i$ is not adjacent to the interval $[a, b)$. -/
theorem lie_rootVector_e_of_far (hi : i + 1 < a ∨ b < i) : ⁅rootVector e a b, e i⁆ = 0 := by
  rcases Nat.lt_or_ge a b with hab | hab
  swap
  · rw [rootVector_of_le e hab, zero_lie]
  induction b, hab using Nat.le_induction with
  | base => rw [rootVector_self_succ]; exact c.lie_e_e_of_far (by omega)
  | succ b hab ih =>
    rw [rootVector_succ e hab, lie_lie_right, ih (by omega), c.lie_e_e_of_far (by omega),
      zero_lie, lie_zero, add_zero]

/-- $[E_{a+1,b}, e_a] = -E_{ab}$. -/
theorem lie_rootVector_succ_e (hab : a + 1 < b) :
    ⁅rootVector e (a + 1) b, e a⁆ = -rootVector e a b := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [rootVector_self_succ, rootVector_succ e (Nat.lt_succ_self a), rootVector_self_succ,
      lie_skew]
  | succ b hab ih =>
    rw [rootVector_succ e hab, lie_lie_right, ih, c.lie_e_e_of_far (Or.inr hab), lie_zero,
      add_zero, neg_lie, rootVector_succ e (by omega)]

/-- $[E_{a,b+1}, e_b] = 0$ for $a < b$. -/
theorem lie_rootVector_succ_e_self (hab : a < b) : ⁅rootVector e a (b + 1), e b⁆ = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hab'
  · rw [rootVector_succ e hab, rootVector_self_succ, lie_lie_self_right]
    exact c.lie_e_lie_e_e _ _ (Or.inr rfl)
  · have hfar : ⁅rootVector e a b, e (b + 1)⁆ = 0 := c.lie_rootVector_e_of_far (Or.inr (by omega))
    rw [rootVector_succ e hab, rootVector_succ e hab', lie_lie_right _ (e b), hfar, zero_lie,
      zero_add, lie_lie_right, hfar, zero_lie, zero_add, lie_lie_self_right,
      c.lie_e_lie_e_e _ _ (Or.inr rfl), lie_zero]

/-- $[E_{ab}, f_i] = 0$ when $i$ lies outside the interval $[a, b)$. -/
theorem lie_rootVector_f_of_notMem (hi : i < a ∨ b ≤ i) : ⁅rootVector e a b, f i⁆ = 0 := by
  rcases Nat.lt_or_ge a b with hab | hab
  swap
  · rw [rootVector_of_le e hab, zero_lie]
  induction b, hab using Nat.le_induction with
  | base => rw [rootVector_self_succ]; exact c.lie_e_f_of_ne _ _ (by omega)
  | succ b hab ih =>
    rw [rootVector_succ e hab, lie_lie_right, ih (by omega), c.lie_e_f_of_ne _ _ (by omega),
      zero_lie, lie_zero, add_zero]

/-- $[E_{a,b+1}, f_b] = E_{ab}$ for $a < b$. -/
theorem lie_rootVector_succ_f_self (hab : a < b) (hb : b + 1 < m) :
    ⁅rootVector e a (b + 1), f b⁆ = rootVector e a b := by
  rw [rootVector_succ e hab, lie_lie_right, c.lie_rootVector_f_of_notMem (Or.inr le_rfl),
    zero_lie, zero_add, c.lie_e_f_self b hb, lie_sub, ← lie_skew, ← lie_skew _ (h (b + 1)),
    c.lie_h_rootVector, c.lie_h_rootVector]
  simp [show b ≠ a by omega, show b + 1 ≠ a by omega]

/-- $[E_{ab}, f_a] = -E_{a+1,b}$ for $a + 1 < b$. -/
theorem lie_rootVector_f_self (hab : a + 1 < b) (ha : a + 1 < m) :
    ⁅rootVector e a b, f a⁆ = -rootVector e (a + 1) b := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [rootVector_succ e (Nat.lt_succ_self a), rootVector_self_succ, rootVector_self_succ,
      lie_lie_right, c.lie_e_f_self a ha, c.lie_e_f_of_ne _ _ (by omega), lie_zero, add_zero,
      sub_lie, c.lie_h_e, c.lie_h_e]
    simp [show a ≠ a + 1 + 1 by omega]
  | succ b hab ih =>
    rw [rootVector_succ e (by omega), lie_lie_right, ih, c.lie_e_f_of_ne _ _ (by omega),
      lie_zero, add_zero, neg_lie, rootVector_succ e hab]

/-- $[E_{ab}, f_i] = 0$ for $a < i$ and $i + 1 < b$. -/
theorem lie_rootVector_f_of_mem (hai : a < i) (hib : i + 1 < b) (hi : i + 1 < m) :
    ⁅rootVector e a b, f i⁆ = 0 := by
  induction b, hib using Nat.le_induction with
  | base =>
    rw [rootVector_succ e (by omega), lie_lie_right, c.lie_rootVector_succ_f_self hai hi,
      c.lie_e_f_of_ne _ _ (by omega), lie_zero, add_zero]
    exact c.lie_rootVector_e_of_far (Or.inr (by omega))
  | succ b hib ih =>
    rw [rootVector_succ e (by omega), lie_lie_right, ih, c.lie_e_f_of_ne _ _ (by omega),
      zero_lie, lie_zero, add_zero]

/-- $[E_{ab}, E_{i+1,i}] = \delta_{b,i+1} E_{ai} - \delta_{ia} E_{i+1,b}$ for $a < b$. -/
theorem lie_rootVector_f (hab : a < b) (hi : i + 1 < m) :
    ⁅rootVector e a b, f i⁆ =
      (if b = i + 1 then glRootVector h e f a i else 0) -
        if i = a then glRootVector h e f (i + 1) b else 0 := by
  by_cases h1 : b = i + 1
  · subst h1
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hai
    · simp [c.lie_e_f_self a hi]
    · simp [c.lie_rootVector_succ_f_self hai hi, glRootVector_of_lt h e f hai,
        show i ≠ a by omega]
  by_cases h2 : i = a
  · subst h2
    simp [c.lie_rootVector_f_self (show i + 1 < b by omega) hi, h1,
      glRootVector_of_lt h e f (show i + 1 < b by omega)]
  simp only [h1, h2, ↓reduceIte, sub_zero]
  by_cases h3 : i < a ∨ b ≤ i
  · exact c.lie_rootVector_f_of_notMem h3
  · exact c.lie_rootVector_f_of_mem (by omega) (by omega) hi

/-! ### The action of the diagonal on the images of matrix units -/

private theorem lie_glRootVector_h_of_lt (hab : a < b) :
    ⁅glRootVector h e f a b, h j⁆ =
      ((if j = b then (1 : K) else 0) - if j = a then 1 else 0) • glRootVector h e f a b := by
  rw [glRootVector_of_lt h e f hab, ← lie_skew, c.lie_h_rootVector, ← neg_smul, neg_sub]

/-- $[E_{ab}, E_{jj}] = (\delta_{jb} - \delta_{ja}) E_{ab}$. -/
theorem lie_glRootVector_h (a b j : ℕ) :
    ⁅glRootVector h e f a b, h j⁆ =
      ((if j = b then (1 : K) else 0) - if j = a then 1 else 0) • glRootVector h e f a b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact c.lie_glRootVector_h_of_lt hab
  · rw [glRootVector_self, c.lie_h_h, sub_self, zero_smul]
  · have := c.neg_swap.lie_glRootVector_h_of_lt (j := j) hab
    rw [glRootVector_neg_swap, Pi.neg_apply, neg_lie, lie_neg, neg_neg, smul_neg] at this
    rw [this, ← neg_smul, neg_sub]

/-! ### The Serre relation and the remaining brackets with the $e_i$ -/

variable [NeZero (2 : K)]

/-- $[E_{a,i+2}, e_i] = 0$ for $a \le i$. For $a < i$ this is the one step that divides
by $2$. -/
private theorem lie_rootVector_add_two_e (hai : a ≤ i) : ⁅rootVector e a (i + 1 + 1), e i⁆ = 0 := by
  rcases Nat.eq_or_lt_of_le hai with rfl | hai
  · rw [rootVector_succ e (Nat.lt_succ_self a), rootVector_self_succ, ← lie_skew,
      c.lie_e_lie_e_e _ _ (Or.inl rfl), neg_zero]
  rw [rootVector_succ e (by omega), rootVector_succ e hai]
  set A := rootVector e a i
  set B := e i
  set C := e (i + 1)
  have hAC : ⁅A, C⁆ = 0 := c.lie_rootVector_e_of_far (Or.inr (by omega))
  have hABB : ⁅⁅A, B⁆, B⁆ = 0 := by
    have := c.lie_rootVector_succ_e_self hai
    rwa [rootVector_succ e hai] at this
  have hBCB : ⁅B, ⁅C, B⁆⁆ = 0 := by
    rw [← lie_skew C B, lie_neg, c.lie_e_lie_e_e _ _ (Or.inl rfl), neg_zero]
  have hACB : ⁅A, ⁅C, B⁆⁆ = -⁅⁅A, B⁆, C⁆ := by
    rw [leibniz_lie, hAC, zero_lie, zero_add, lie_skew]
  have hneg : ⁅⁅⁅A, B⁆, C⁆, B⁆ = -⁅⁅⁅A, B⁆, C⁆, B⁆ := by
    calc ⁅⁅⁅A, B⁆, C⁆, B⁆ = ⁅⁅A, B⁆, ⁅C, B⁆⁆ := by
          rw [lie_lie_right, hABB, zero_lie, zero_add]
      _ = -⁅⁅⁅A, B⁆, C⁆, B⁆ := by
          rw [lie_lie, hBCB, lie_zero, zero_sub, hACB, lie_neg, neg_neg, lie_skew]
  have h2 : (2 : K) • ⁅⁅⁅A, B⁆, C⁆, B⁆ = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- $[E_{ab}, e_i] = 0$ for $a \le i$ and $i + 1 < b$. -/
theorem lie_rootVector_e_of_mem (hai : a ≤ i) (hib : i + 1 < b) : ⁅rootVector e a b, e i⁆ = 0 := by
  induction b, hib using Nat.le_induction with
  | base => exact c.lie_rootVector_add_two_e hai
  | succ b hib ih =>
    rw [rootVector_succ e (by omega), lie_lie_right, ih, c.lie_e_e_of_far (Or.inr hib),
      zero_lie, lie_zero, add_zero]

/-- $[E_{ab}, E_{i,i+1}] = \delta_{bi} E_{a,i+1} - \delta_{i+1,a} E_{ib}$ for $a < b$. -/
theorem lie_rootVector_e (hab : a < b) :
    ⁅rootVector e a b, e i⁆ =
      (if b = i then rootVector e a (i + 1) else 0) -
        if i + 1 = a then rootVector e i b else 0 := by
  by_cases h1 : b = i
  · subst h1
    simp [rootVector_succ e hab, show b + 1 ≠ a by omega]
  by_cases h2 : i + 1 = a
  · subst h2
    simp [c.lie_rootVector_succ_e hab, h1]
  simp only [h1, h2, ↓reduceIte, sub_zero]
  by_cases h3 : i + 1 < a ∨ b < i
  · exact c.lie_rootVector_e_of_far h3
  by_cases h4 : i + 1 < b
  · exact c.lie_rootVector_e_of_mem (by omega) h4
  obtain rfl : b = i + 1 := by omega
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hai
  · rw [rootVector_self_succ, lie_self]
  · exact c.lie_rootVector_succ_e_self hai

/-! ### Brackets of the images of matrix units -/

/-- $[E_{ab}, E_{i,i+1}] = \delta_{bi} E_{a,i+1} - \delta_{i+1,a} E_{ib}$. -/
theorem lie_glRootVector_e (a b : ℕ) (hi : i + 1 < m) :
    ⁅glRootVector h e f a b, e i⁆ =
      (if b = i then glRootVector h e f a (i + 1) else 0) -
        if i + 1 = a then glRootVector h e f i b else 0 := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [glRootVector_of_lt h e f hab, c.lie_rootVector_e hab]
    congr 1
    · split_ifs with hbi
      · rw [glRootVector_of_lt h e f (by omega)]
      · rfl
    · split_ifs with hia
      · rw [glRootVector_of_lt h e f (by omega)]
      · rfl
  · rw [glRootVector_self, c.lie_h_e]
    rcases eq_or_ne a i with rfl | h1
    · simp
    rcases eq_or_ne (i + 1) a with rfl | h2
    · simp
    · simp [h1, h2, h2.symm]
  · have := c.neg_swap.lie_rootVector_f (i := i) hab hi
    rw [← glRootVector_of_lt (-h) (-f) (-e) hab] at this
    simp only [glRootVector_neg_swap, Pi.neg_apply, neg_lie, lie_neg, neg_neg] at this
    rw [this]
    simp only [eq_comm (a := a) (b := i + 1), eq_comm (a := i) (b := b)]
    split_ifs <;> abel

/-- $[E_{ab}, E_{i+1,i}] = \delta_{i+1,b} E_{ai} - \delta_{ai} E_{i+1,b}$. -/
theorem lie_glRootVector_f (a b : ℕ) (hi : i + 1 < m) :
    ⁅glRootVector h e f a b, f i⁆ =
      (if i + 1 = b then glRootVector h e f a i else 0) -
        if a = i then glRootVector h e f (i + 1) b else 0 := by
  have := c.neg_swap.lie_glRootVector_e b a hi
  simp only [glRootVector_neg_swap, Pi.neg_apply, neg_lie, lie_neg, neg_neg] at this
  rw [this]
  split_ifs <;> abel

private theorem lie_glRootVector_glRootVector_of_lt {c' d : ℕ} (hcd : c' < d) (hd : d < m)
    (a b : ℕ) :
    ⁅glRootVector h e f a b, glRootVector h e f c' d⁆ =
      (if b = c' then glRootVector h e f a d else 0) -
        if d = a then glRootVector h e f c' b else 0 := by
  induction d, hcd using Nat.le_induction generalizing a b with
  | base => rw [glRootVector_self_succ, c.lie_glRootVector_e a b hd]
  | succ d hcd ih =>
    have hd' : d + 1 < m := hd
    have hstep : glRootVector h e f c' (d + 1) = ⁅glRootVector h e f c' d, e d⁆ := by
      rw [glRootVector_of_lt h e f (by omega), glRootVector_of_lt h e f hcd,
        rootVector_succ e hcd]
    have hP := c.lie_glRootVector_e (i := d) a d hd'
    have hQ := c.lie_glRootVector_e (i := d) c' b hd'
    have hR : ⁅glRootVector h e f c' d, glRootVector h e f a (d + 1)⁆ =
        if d = a then glRootVector h e f c' (d + 1) else 0 := by
      rw [← lie_skew, ih (by omega)]
      simp [show d + 1 ≠ c' by omega]
    have hT : ⁅glRootVector h e f c' d, glRootVector h e f d b⁆ =
        glRootVector h e f c' b - if b = c' then glRootVector h e f d d else 0 := by
      rw [← lie_skew, ih (by omega)]
      simp
    simp only [↓reduceIte] at hP
    simp only [show d + 1 ≠ c' by omega, ↓reduceIte, sub_zero] at hQ
    rw [hstep, leibniz_lie, ih (by omega), c.lie_glRootVector_e a b hd']
    simp only [sub_lie, lie_sub, ite_lie, lie_ite, zero_lie, lie_zero, hP, hQ, hR, hT]
    split_ifs <;> abel

/-- The images of the matrix units satisfy
$[E_{ab}, E_{cd}] = \delta_{bc} E_{ad} - \delta_{da} E_{cb}$. -/
theorem lie_glRootVector_glRootVector {c' d : ℕ} (hc : c' < m) (hd : d < m) (a b : ℕ) :
    ⁅glRootVector h e f a b, glRootVector h e f c' d⁆ =
      (if b = c' then glRootVector h e f a d else 0) -
        if d = a then glRootVector h e f c' b else 0 := by
  rcases lt_trichotomy c' d with hcd | rfl | hcd
  · exact c.lie_glRootVector_glRootVector_of_lt hcd hd a b
  · rw [glRootVector_self, c.lie_glRootVector_h]
    rcases eq_or_ne b c' with h1 | h1 <;> rcases eq_or_ne c' a with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · subst h2
      simp [h1, h1.symm]
    · simp [h1, h2, h1.symm]
  · have := c.neg_swap.lie_glRootVector_glRootVector_of_lt hcd hc b a
    simp only [glRootVector_neg_swap, neg_lie, lie_neg, neg_neg] at this
    rw [this]
    simp only [eq_comm (a := a) (b := d), eq_comm (a := c') (b := b)]
    split_ifs <;> abel

/-! ### The homomorphism out of $\mathfrak{gl}_m$ -/

private theorem glLinearMap_lie (M N : Matrix (Fin m) (Fin m) K) :
    glLinearMap h e f m ⁅M, N⁆ = ⁅glLinearMap h e f m M, glLinearMap h e f m N⁆ := by
  refine map_lie_of_forall_single _ (fun a b c' d ↦ ?_) M N
  rw [Matrix.lie_single_single, map_sub, glLinearMap_single, glLinearMap_single, one_smul,
    one_smul, c.lie_glRootVector_glRootVector c'.isLt d.isLt]
  simp only [Fin.val_inj]
  split_ifs <;> simp [glLinearMap_single]

/-- **Serre's presentation of $\mathfrak{gl}_m$, existence of homomorphisms**: a Chevalley
system $(h, e, f)$ in a Lie algebra `L` determines a Lie algebra homomorphism
$\mathfrak{gl}_m(K) \to L$ with $E_{jj} \mapsto h_j$, $E_{i,i+1} \mapsto e_i$ and
$E_{i+1,i} \mapsto f_i$. -/
def lieHom : Matrix (Fin m) (Fin m) K →ₗ⁅K⁆ L :=
  { glLinearMap h e f m with map_lie' := fun {M N} ↦ c.glLinearMap_lie M N }

/-- `lieHom` sends the matrix unit $E_{ab}$ to `glRootVector h e f a b`. -/
theorem lieHom_single (a b : Fin m) (r : K) :
    c.lieHom (Matrix.single a b r) = r • glRootVector h e f a b :=
  glLinearMap_single h e f a b r

end IsGlChevalleySystem

end Papers.arxiv_1210_6437
