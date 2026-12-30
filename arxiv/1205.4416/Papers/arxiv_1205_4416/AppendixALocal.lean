/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Appendix A: Local Unipotent Generation in $\mathrm{SL}_2(\mathbb{Z}[i]/(p^m))$

- Formalizes the algebraic and $p$-adic lifting steps of Péter P. Varjú's **Appendix A**
  (`arXiv:1205.4416v2`, lines 4940–4969 and **Lemma A.8 / Eq. (A.10)** `eq:unip`,
  lines 5224–5315):
- Conjugation and diagonal isomorphism transforming the Apollonian spin-cover generators
  `(eq_generators1)` into $\gamma_1, \gamma_2, \gamma_3$ `(eq_generators2)`,
- The ring `ZiMod q` $\cong \mathbb{Z}[i]/(q)$ and the subgroup product sets $A_k(p^m)$,
- Varjú's 5-factor matrix identity producing
  $\begin{pmatrix} 1 & 0 \\ -3 i a^2 / 2 & 1 \end{pmatrix}$,
- Representation of every residue in $\mathbb{Z}/p^m\mathbb{Z}$ ($p \ge 3$, $m \ge 1$) as a sum of
  $k \le 4$ unit squares via Lagrange's four-square theorem and Hensel lifting,
- **Eq. (A.10)** (`eq_A_5_unip`): $\begin{pmatrix} 1 & 0 \\ a i & 1 \end{pmatrix} \in A_{12}(p^m)$
  for all $p \ge 5$, $m \ge 1$, $a \in \mathbb{Z}/p^m\mathbb{Z}$, and the Bruhat unipotent
  factorization (`bruhat_unip_factor`).
-/

public section

namespace Papers.arxiv_1205_4416

/-- The quotient ring $\mathbb{Z}[i]/(q)$ represented as pairs `(re, im) : ZMod q × ZMod q`. -/
@[ext] structure ZiMod (q : ℕ) where
  /-- Real part modulo `q`. -/
  re : ZMod q
  /-- Imaginary part modulo `q`. -/
  im : ZMod q
  deriving DecidableEq

namespace ZiMod

instance (q : ℕ) : Zero (ZiMod q) := ⟨⟨0, 0⟩⟩
instance (q : ℕ) : One (ZiMod q) := ⟨⟨1, 0⟩⟩
instance (q : ℕ) : Add (ZiMod q) := ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
instance (q : ℕ) : Neg (ZiMod q) := ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩
instance (q : ℕ) : Sub (ZiMod q) := ⟨fun x y ↦ ⟨x.re - y.re, x.im - y.im⟩⟩
instance (q : ℕ) : Mul (ZiMod q) :=
  ⟨fun x y ↦ ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance (q : ℕ) : NatCast (ZiMod q) := ⟨fun n ↦ ⟨n, 0⟩⟩
instance (q : ℕ) : IntCast (ZiMod q) := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp] theorem zero_re (q : ℕ) : (0 : ZiMod q).re = 0 := rfl
@[simp] theorem zero_im (q : ℕ) : (0 : ZiMod q).im = 0 := rfl
@[simp] theorem one_re (q : ℕ) : (1 : ZiMod q).re = 1 := rfl
@[simp] theorem one_im (q : ℕ) : (1 : ZiMod q).im = 0 := rfl
@[simp] theorem add_re {q : ℕ} (x y : ZiMod q) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im {q : ℕ} (x y : ZiMod q) : (x + y).im = x.im + y.im := rfl
@[simp] theorem neg_re {q : ℕ} (x : ZiMod q) : (-x).re = -x.re := rfl
@[simp] theorem neg_im {q : ℕ} (x : ZiMod q) : (-x).im = -x.im := rfl
@[simp] theorem sub_re {q : ℕ} (x y : ZiMod q) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im {q : ℕ} (x y : ZiMod q) : (x - y).im = x.im - y.im := rfl
@[simp] theorem mul_re {q : ℕ} (x y : ZiMod q) :
    (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im {q : ℕ} (x y : ZiMod q) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem natCast_re (q n : ℕ) : (n : ZiMod q).re = n := rfl
@[simp] theorem natCast_im (q n : ℕ) : (n : ZiMod q).im = 0 := rfl
@[simp] theorem intCast_re (q : ℕ) (n : ℤ) : (n : ZiMod q).re = n := rfl
@[simp] theorem intCast_im (q : ℕ) (n : ℤ) : (n : ZiMod q).im = 0 := rfl

instance (q : ℕ) : CommRing (ZiMod q) where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

/-- The imaginary unit $i \in \mathbb{Z}[i]/(q)$. -/
@[expose] def I (q : ℕ) : ZiMod q := ⟨0, 1⟩

/-- Embedding $\mathbb{Z}/q\mathbb{Z} \hookrightarrow \mathbb{Z}[i]/(q)$. -/
@[expose] def ofZMod {q : ℕ} (a : ZMod q) : ZiMod q := ⟨a, 0⟩

@[simp] theorem I_re (q : ℕ) : (I q).re = 0 := rfl
@[simp] theorem I_im (q : ℕ) : (I q).im = 1 := rfl
@[simp] theorem ofZMod_re {q : ℕ} (a : ZMod q) : (ofZMod a).re = a := rfl
@[simp] theorem ofZMod_im {q : ℕ} (a : ZMod q) : (ofZMod a).im = 0 := rfl

@[simp] theorem I_sq (q : ℕ) : I q * I q = -1 := by
  ext <;> simp

@[simp] theorem ofZMod_add {q : ℕ} (a b : ZMod q) :
    ofZMod (a + b) = ofZMod a + ofZMod b := by
  ext <;> simp

@[simp] theorem ofZMod_mul {q : ℕ} (a b : ZMod q) :
    ofZMod (a * b) = ofZMod a * ofZMod b := by
  ext <;> simp

@[simp] theorem ofZMod_zero (q : ℕ) : ofZMod (0 : ZMod q) = 0 := rfl

@[simp] theorem ofZMod_one (q : ℕ) : ofZMod (1 : ZMod q) = 1 := rfl

theorem ofZMod_natCast {q : ℕ} (n : ℕ) : ofZMod (n : ZMod q) = (n : ZiMod q) := rfl

end ZiMod

open Matrix

/-- Varjú's isomorphism `(eq_generators1)` $\to$ `(eq_generators2)` over any commutative ring
containing $i$ with $i^2 = -1$: conjugating by $A = \begin{pmatrix} 1 & i \\ 0 & 1 \end{pmatrix}$
and then by $\mathrm{diag}(1, i)$ sends the three generators of $\tilde\Gamma$ to
$\gamma_1, \gamma_2, \gamma_3$. -/
theorem generators_iso {R : Type*} [CommRing R] (i : R) (hi : i ^ 2 = -1) :
    let A : Matrix (Fin 2) (Fin 2) R := !![1, i; 0, 1]
    let Ainv : Matrix (Fin 2) (Fin 2) R := !![1, -i; 0, 1]
    let D : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, i]
    let Dinv : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -i]
    D * (Ainv * !![1, 4 * i; 0, 1] * A) * Dinv = !![1, 4; 0, 1] ∧
    D * (Ainv * !![2, -i; -i, 0] * A) * Dinv = !![1, 0; 1, 1] ∧
    D * (Ainv * !![2 + 2 * i, 4 + 3 * i; -i, -2 * i] * A) * Dinv =
      !![1 + 2 * i, 4; 1, 1 - 2 * i] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine Matrix.ext fun r c ↦ ?_
    have hi2 : i ^ 2 = -1 := hi
    have hi3 : i ^ 3 = -i := by linear_combination i * hi
    have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
    fin_cases r <;> fin_cases c
    all_goals
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    all_goals ring_nf
    all_goals simp only [hi2, hi3, hi4]
    all_goals ring

/-- Varjú's first generator $\gamma_1 \in \mathrm{SL}_2(\mathbb{Z}[i]/(q))$. -/
@[expose] def varjuG1 (q : ℕ) : SpecialLinearGroup (Fin 2) (ZiMod q) :=
  ⟨!![1, 4; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Varjú's second generator $\gamma_2 \in \mathrm{SL}_2(\mathbb{Z}[i]/(q))$. -/
@[expose] def varjuG2 (q : ℕ) : SpecialLinearGroup (Fin 2) (ZiMod q) :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- Varjú's third generator $\gamma_3 \in \mathrm{SL}_2(\mathbb{Z}[i]/(q))$. -/
@[expose] def varjuG3 (q : ℕ) : SpecialLinearGroup (Fin 2) (ZiMod q) :=
  ⟨!![1 + 2 * ZiMod.I q, 4; 1, 1 - 2 * ZiMod.I q], by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
    linear_combination -4 * hi⟩

/-- Subgroup $\Gamma_1(q)$ generated by $\gamma_1, \gamma_2$ (which for $2 \nmid q$ equals
$\mathrm{SL}_2(\mathbb{Z}/q\mathbb{Z})$ inside $\mathrm{SL}_2(\mathbb{Z}[i]/(q))$). -/
@[expose] def isGamma1 {q : ℕ} (g : SpecialLinearGroup (Fin 2) (ZiMod q)) : Prop :=
  g.val 0 0 = ZiMod.ofZMod (g.val 0 0).re ∧
  g.val 0 1 = ZiMod.ofZMod (g.val 0 1).re ∧
  g.val 1 0 = ZiMod.ofZMod (g.val 1 0).re ∧
  g.val 1 1 = ZiMod.ofZMod (g.val 1 1).re

/-- The alternating product set $A_k(q)$ of products $g_1 h_1 \cdots g_k h_k$ with
$g_j \in \Gamma_1(q)$ and $h_j \in \langle \gamma_3 \rangle$. -/
@[expose] def inVarjuAk (q : ℕ) : ℕ → SpecialLinearGroup (Fin 2) (ZiMod q) → Prop
  | 0, g => g = 1
  | k + 1, g => ∃ g₀ : SpecialLinearGroup (Fin 2) (ZiMod q),
      ∃ m : ℤ, ∃ rest : SpecialLinearGroup (Fin 2) (ZiMod q),
      isGamma1 g₀ ∧ inVarjuAk q k rest ∧ g = g₀ * (varjuG3 q) ^ m * rest

private lemma isGamma1_one (q : ℕ) : isGamma1 (1 : SpecialLinearGroup (Fin 2) (ZiMod q)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rfl

private lemma isGamma1_mul {q : ℕ} {g h : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (hg : isGamma1 g) (hh : isGamma1 h) : isGamma1 (g * h) := by
  rcases hg with ⟨g00, g01, g10, g11⟩
  rcases hh with ⟨h00, h01, h10, h11⟩
  have hre : ∀ a b c d : ZMod q,
      ZiMod.ofZMod a * ZiMod.ofZMod b + ZiMod.ofZMod c * ZiMod.ofZMod d =
        ZiMod.ofZMod (ZiMod.ofZMod a * ZiMod.ofZMod b + ZiMod.ofZMod c * ZiMod.ofZMod d).re := by
    intro a b c d
    ext <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [g00, h00, g01, h10]; exact hre _ _ _ _
  · simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [g00, h01, g01, h11]; exact hre _ _ _ _
  · simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [g10, h00, g11, h10]; exact hre _ _ _ _
  · simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    rw [g10, h01, g11, h11]; exact hre _ _ _ _

private lemma inVarjuAk_mono {q k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod q)} (hg : inVarjuAk q k₁ g) :
    inVarjuAk q k₂ g := by
  induction hk with
  | refl => exact hg
  | step _ ih =>
    refine ⟨1, 0, g, isGamma1_one q, ih, by simp⟩

private lemma inVarjuAk_mul {q k₁ k₂ : ℕ} {g₁ g₂ : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (hg₁ : inVarjuAk q k₁ g₁) (hg₂ : inVarjuAk q k₂ g₂) :
    inVarjuAk q (k₁ + k₂) (g₁ * g₂) := by
  induction k₁ generalizing g₁ with
  | zero =>
    rw [inVarjuAk] at hg₁
    subst hg₁
    simpa using hg₂
  | succ k₁ ih =>
    rcases hg₁ with ⟨g₀, m, rest, hg₀, hrest, rfl⟩
    rw [Nat.succ_add]
    refine ⟨g₀, m, rest * g₂, hg₀, ih hrest, ?_⟩
    group

private lemma inVarjuAk_mul_gamma1_left {q k : ℕ} (hk : 1 ≤ k)
    {h g : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (hh : isGamma1 h) (hg : inVarjuAk q k g) :
    inVarjuAk q k (h * g) := by
  cases k with
  | zero => omega
  | succ k =>
    rcases hg with ⟨g₀, m, rest, hg₀, hrest, rfl⟩
    refine ⟨h * g₀, m, rest, isGamma1_mul hh hg₀, hrest, ?_⟩
    group

private lemma varju_unip_matrix_id {R : Type*} [CommRing R] (i a ainv inv2 inv8 : R)
    (hi : i ^ 2 = -1) (ha : a * ainv = 1) (h2 : 2 * inv2 = 1) (h8 : 8 * inv8 = 1) :
    let g3 : Matrix (Fin 2) (Fin 2) R := !![1 + 2 * i, 4; 1, 1 - 2 * i]
    let g3inv : Matrix (Fin 2) (Fin 2) R := !![1 - 2 * i, -4; -1, 1 + 2 * i]
    let g1 : Matrix (Fin 2) (Fin 2) R := !![ainv * inv2, 0; a * (-inv8), a * 2]
    let g2 : Matrix (Fin 2) (Fin 2) R := !![1, 0; inv8, 1]
    let g4 : Matrix (Fin 2) (Fin 2) R := !![a, 0; 0, ainv]
    g1 * (g3 * g3) * g2 * g3inv * g4 = !![1, 0; -3 * a ^ 2 * inv2 * i, 1] := by
  intro g3 g3inv g1 g2 g4
  ext r c
  fin_cases r <;> fin_cases c <;> dsimp
  · simp only [g1, g2, g3, g3inv, g4, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    calc _ = (a * ainv) * inv2 * ((1 + 4 * i + 4 * i ^ 2 + 4) * (1 - 2 * i) +
            8 * inv8 * (1 - 2 * i) - 8) := by ring
      _ = 1 * inv2 * ((1 + 4 * i + 4 * (-1) + 4) * (1 - 2 * i) +
            1 * (1 - 2 * i) - 8) := by rw [ha, hi, h8]
      _ = inv2 * (2 - 8 * i ^ 2 - 8) := by ring
      _ = inv2 * 2 := by rw [hi]; ring
      _ = 1 := by rw [mul_comm, h2]
  · simp only [g1, g2, g3, g3inv, g4, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    calc _ = ainv ^ 2 * inv2 * ((-4) * (1 + 4 * i + 4 * i ^ 2 + 4) -
            32 * inv8 + 8 * (1 + 2 * i)) := by ring
      _ = ainv ^ 2 * inv2 * ((-4) * (1 + 4 * i + 4 * (-1) + 4) - 4 * (8 * inv8) +
            8 * (1 + 2 * i)) := by rw [hi]; ring
      _ = ainv ^ 2 * inv2 * ((-4) * (1 + 4 * i) - 4 * 1 + 8 + 16 * i) := by rw [h8]; ring
      _ = 0 := by ring
  · simp only [g1, g2, g3, g3inv, g4, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
    calc _ = a ^ 2 * ((-inv8 * (5 + 4 * i + 4 * i ^ 2) + 4 +
            (-8 * inv8 + 2 * (5 - 4 * i + 4 * i ^ 2)) * inv8) * (1 - 2 * i) -
            (-8 * inv8 + 2 * (5 - 4 * i + 4 * i ^ 2))) := by ring
      _ = a ^ 2 * ((-inv8 * (1 + 4 * i) + 4 +
            (-(8 * inv8) + 2 * (1 - 4 * i)) * inv8) * (1 - 2 * i) -
            (-(8 * inv8) + 2 * (1 - 4 * i))) := by rw [hi]; ring
      _ = a ^ 2 * ((inv8 * (-12 * i) + 4) * (1 - 2 * i) - (1 - 8 * i)) := by
          rw [h8]; ring
      _ = a ^ 2 * (3 + 24 * inv8 * i ^ 2 - 12 * inv8 * i) := by ring
      _ = a ^ 2 * (3 - 3 * (8 * inv8) - 12 * inv8 * i) := by rw [hi]; ring
      _ = a ^ 2 * (-3 * (4 * inv8) * i) := by rw [h8]; ring
      _ = -3 * a ^ 2 * inv2 * i := by
          have h48 : (4 : R) * inv8 = inv2 := by
            calc (4 : R) * inv8 = (2 * inv2) * (4 * inv8) := by rw [h2, one_mul]
              _ = inv2 * (8 * inv8) := by ring
              _ = inv2 := by rw [h8, mul_one]
          rw [h48]
          ring
  · simp only [g1, g2, g3, g3inv, g4, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, zero_add]
    calc _ = (a * ainv) * ((-inv8 * (5 + 4 * i + 4 * i ^ 2) + 4 +
            (-8 * inv8 + 2 * (5 - 4 * i + 4 * i ^ 2)) * inv8) * (-4) +
            (-8 * inv8 + 2 * (5 - 4 * i + 4 * i ^ 2)) * (1 + 2 * i)) := by ring
      _ = 1 * ((-inv8 * (1 + 4 * i) + 4 + (-8 * inv8 + 2 * (1 - 4 * i)) * inv8) * (-4) +
            (-8 * inv8 + 2 * (1 - 4 * i)) * (1 + 2 * i)) := by rw [ha, hi]; ring
      _ = (-inv8 * (1 + 4 * i) + 4 + (-(8 * inv8) + 2 * (1 - 4 * i)) * inv8) * (-4) +
            (-(8 * inv8) + 2 * (1 - 4 * i)) * (1 + 2 * i) := by ring
      _ = (-inv8 * (1 + 4 * i) + 4 + (-1 + 2 - 8 * i) * inv8) * (-4) +
            (-1 + 2 - 8 * i) * (1 + 2 * i) := by rw [h8]; ring
      _ = (4 - 12 * inv8 * i) * (-4) + (1 - 6 * i - 16 * i ^ 2) := by ring
      _ = -16 + 48 * inv8 * i + (17 - 6 * i) := by rw [hi]; ring
      _ = 1 + 6 * (8 * inv8) * i - 6 * i := by ring
      _ = 1 := by rw [h8]; ring

/-- Varjú's 5-factor matrix identity (`Apoll19.tex:5234-5237`) in $\mathrm{SL}_2(\mathbb{Z}[i]/(q))$
when $2$ and $a$ are invertible in $\mathbb{Z}/q\mathbb{Z}$:
$$\begin{pmatrix} 1 & 0 \\ -3 i a^2 / 2 & 1 \end{pmatrix} \in A_3(q).$$ -/
theorem varju_unip_identity {q : ℕ} (hq : Nat.Coprime 2 q) (a : ZMod q) (ha : IsUnit a) :
    let inv2 : ZMod q := (2 : ZMod q)⁻¹
    let x : ZiMod q := ZiMod.ofZMod (-3 * a ^ 2 * inv2) * ZiMod.I q
    let U : SpecialLinearGroup (Fin 2) (ZiMod q) :=
      ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩
    inVarjuAk q 3 U := by
  intro inv2 x U
  have : NeZero q := ⟨by
    intro h0
    subst h0
    simp at hq⟩
  let inv8 : ZMod q := (8 : ZMod q)⁻¹
  have h2_unit : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hq
  have h2_inv : (2 : ZMod q) * inv2 = 1 := ZMod.mul_inv_of_unit 2 h2_unit
  have h8_unit : IsUnit (8 : ZMod q) := by
    have h8 : (8 : ZMod q) = 2 ^ 3 := by norm_num
    rw [h8]
    exact h2_unit.pow 3
  have h8_inv : (8 : ZMod q) * inv8 = 1 := ZMod.mul_inv_of_unit 8 h8_unit
  rcases ha with ⟨ua, hua⟩
  let ainv : ZMod q := (ua⁻¹ : (ZMod q)ˣ)
  have ha_inv : a * ainv = 1 := by rw [← hua]; exact ua.mul_inv
  let gDiagInv : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![ZiMod.ofZMod ainv, 0; 0, ZiMod.ofZMod a], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, ← ZiMod.ofZMod_mul]
      rw [mul_comm ainv a, ha_inv, ZiMod.ofZMod_one]⟩
  let gDiag : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![ZiMod.ofZMod a, 0; 0, ZiMod.ofZMod ainv], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, ← ZiMod.ofZMod_mul,
        ha_inv, ZiMod.ofZMod_one]⟩
  let gHalf : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![ZiMod.ofZMod inv2, 0; ZiMod.ofZMod (-inv8), ZiMod.ofZMod 2], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, sub_zero, ← ZiMod.ofZMod_mul]
      rw [mul_comm inv2 2, h2_inv, ZiMod.ofZMod_one]⟩
  let gEight : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![1, 0; ZiMod.ofZMod inv8, 1], by simp [Matrix.det_fin_two]⟩
  have hG1_1 : isGamma1 (gDiagInv * gHalf) := by
    refine isGamma1_mul ⟨?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_⟩ <;> simp [gDiagInv, gHalf]
  have hG1_2 : isGamma1 gEight := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gEight]
  have hG1_3 : isGamma1 gDiag := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [gDiag]
  let g3inv : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![1 - 2 * ZiMod.I q, -4; -1, 1 + 2 * ZiMod.I q], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
      linear_combination -4 * hi⟩
  have hG3inv : (varjuG3 q)⁻¹ = g3inv := by
    refine inv_eq_of_mul_eq_one_right ?_
    refine Subtype.ext ?_
    have hmul_coe : ((varjuG3 q * g3inv : SpecialLinearGroup (Fin 2) (ZiMod q)) :
        Matrix (Fin 2) (Fin 2) (ZiMod q)) =
        (varjuG3 q : Matrix (Fin 2) (Fin 2) (ZiMod q)) *
          (g3inv : Matrix (Fin 2) (Fin 2) (ZiMod q)) :=
      SpecialLinearGroup.coe_mul _ _
    rw [hmul_coe, SpecialLinearGroup.coe_one]
    refine Matrix.ext fun r c ↦ ?_
    have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, varjuG3, g3inv, Matrix.one_apply, ↓reduceIte,
        Fin.reduceEq]
    · linear_combination -4 * hi
    · ring
    · ring
    · linear_combination -4 * hi
  have hprod : U = (gDiagInv * gHalf) * (varjuG3 q) ^ (2 : ℤ) *
      (gEight * (varjuG3 q) ^ (-1 : ℤ) * (gDiag * (varjuG3 q) ^ (0 : ℤ) * 1)) := by
    have h2_c : (2 : ZiMod q) * ZiMod.ofZMod inv2 = 1 := by
      have h2eq : (2 : ZiMod q) = ZiMod.ofZMod 2 := by
        have h2 : (2 : ZiMod q) = 1 + 1 := by ring
        ext <;> simp [h2]; ring
      rw [h2eq, ← ZiMod.ofZMod_mul, h2_inv, ZiMod.ofZMod_one]
    have h8_c : (8 : ZiMod q) * ZiMod.ofZMod inv8 = 1 := by
      have h8eq : (8 : ZiMod q) = ZiMod.ofZMod 8 := by
        have h8 : (8 : ZiMod q) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
        ext <;> simp [h8]; ring
      rw [h8eq, ← ZiMod.ofZMod_mul, h8_inv, ZiMod.ofZMod_one]
    have ha_c : ZiMod.ofZMod a * ZiMod.ofZMod ainv = 1 := by
      rw [← ZiMod.ofZMod_mul, ha_inv, ZiMod.ofZMod_one]
    have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
    have hmat := varju_unip_matrix_id (ZiMod.I q) (ZiMod.ofZMod a) (ZiMod.ofZMod ainv)
      (ZiMod.ofZMod inv2) (ZiMod.ofZMod inv8) hi ha_c h2_c h8_c
    dsimp only at hmat
    apply Subtype.ext
    rw [zpow_zero, mul_one, zpow_neg_one, zpow_two]
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, Matrix.mul_one]
    rw [hG3inv]
    have hg1_eq : (gDiagInv * gHalf).val =
        !![ZiMod.ofZMod ainv * ZiMod.ofZMod inv2, 0;
           ZiMod.ofZMod a * (-ZiMod.ofZMod inv8), ZiMod.ofZMod a * 2] := by
      refine Matrix.ext fun r c ↦ ?_
      have hneg8 : ZiMod.ofZMod (-inv8) = -ZiMod.ofZMod inv8 := by ext <;> simp
      have h2eq : ZiMod.ofZMod (2 : ZMod q) = (2 : ZiMod q) := by
        have h2 : (2 : ZiMod q) = 1 + 1 := by ring
        ext <;> simp [h2]; ring
      fin_cases r <;> fin_cases c <;> dsimp <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, gDiagInv, gHalf, mul_zero, zero_mul, add_zero, zero_add,
          hneg8, h2eq]
    have hx_eq : x = -3 * ZiMod.ofZMod a ^ 2 * ZiMod.ofZMod inv2 * ZiMod.I q := by
      dsimp only [x]
      have h3z : ZiMod.ofZMod (-3 : ZMod q) = (-3 : ZiMod q) := by
        have h3eq : (3 : ZiMod q) = 1 + 1 + 1 := by ring
        ext <;> simp [h3eq]; ring
      rw [ZiMod.ofZMod_mul, ZiMod.ofZMod_mul, sq, ZiMod.ofZMod_mul, ← sq, h3z]
    calc U.val = !![1, 0; -3 * ZiMod.ofZMod a ^ 2 * ZiMod.ofZMod inv2 * ZiMod.I q, 1] := by
          dsimp only [U]; rw [hx_eq]
      _ = (gDiagInv * gHalf).val * ((varjuG3 q).val * (varjuG3 q).val) * gEight.val *
            (g3inv : Matrix (Fin 2) (Fin 2) (ZiMod q)) * gDiag.val := by
          rw [← hmat, hg1_eq]
          rfl
      _ = _ := by
          rw [SpecialLinearGroup.coe_mul]
          simp only [Matrix.mul_assoc]
  refine ⟨gDiagInv * gHalf, 2,
    gEight * (varjuG3 q) ^ (-1 : ℤ) * (gDiag * (varjuG3 q) ^ (0 : ℤ) * 1),
    hG1_1, ⟨gEight, -1, gDiag * (varjuG3 q) ^ (0 : ℤ) * 1, hG1_2,
      ⟨gDiag, 0, 1, hG1_3, rfl, rfl⟩, rfl⟩, hprod⟩

private lemma varju_upper_unip_identity {q : ℕ} (hq : Nat.Coprime 2 q) (a : ZMod q)
    (ha : IsUnit a) :
    let inv2 : ZMod q := 2⁻¹
    let x : ZiMod q := ZiMod.ofZMod (3 * a ^ 2 * inv2) * ZiMod.I q
    let U : SpecialLinearGroup (Fin 2) (ZiMod q) :=
      ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩
    inVarjuAk q 3 U := by
  intro inv2 x U
  have : NeZero q := ⟨by intro h0; subst h0; simp at hq⟩
  let w : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
  let winv : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  have hw_g1 : isGamma1 w := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [w]
  have hwinv_g1 : isGamma1 winv := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [winv]
  have h2_unit : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hq
  have h8_unit : IsUnit (8 : ZMod q) := by
    rw [show (8 : ZMod q) = 2 ^ 3 by norm_num]
    exact h2_unit.pow 3
  let inv8 : ZMod q := 8⁻¹
  have h2_inv : (2 : ZMod q) * inv2 = 1 := ZMod.mul_inv_of_unit 2 h2_unit
  have h8_inv : (8 : ZMod q) * inv8 = 1 := ZMod.mul_inv_of_unit 8 h8_unit
  rcases ha with ⟨ua, hua⟩
  let ainv : ZMod q := (ua⁻¹ : (ZMod q)ˣ)
  have ha_inv : a * ainv = 1 := by rw [← hua]; exact ua.mul_inv
  let gDiagInv : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![ZiMod.ofZMod ainv, 0; 0, ZiMod.ofZMod a], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, ← ZiMod.ofZMod_mul]
      rw [mul_comm, ha_inv, ZiMod.ofZMod_one]⟩
  let gDiag : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![ZiMod.ofZMod a, 0; 0, ZiMod.ofZMod ainv], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero, ← ZiMod.ofZMod_mul]
      rw [ha_inv, ZiMod.ofZMod_one]⟩
  let gHalf : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![ZiMod.ofZMod inv2, 0; ZiMod.ofZMod (-inv8), ZiMod.ofZMod 2], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ← ZiMod.ofZMod_mul]
      rw [mul_comm, h2_inv, ZiMod.ofZMod_one]
      ring⟩
  let gEight : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![1, 0; ZiMod.ofZMod inv8, 1], by simp [Matrix.det_fin_two]⟩
  let g3inv : SpecialLinearGroup (Fin 2) (ZiMod q) :=
    ⟨!![1 - 2 * ZiMod.I q, -4; -1, 1 + 2 * ZiMod.I q], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
      linear_combination -4 * hi⟩
  have hG3inv : (varjuG3 q)⁻¹ = g3inv := by
    refine inv_eq_of_mul_eq_one_right ?_
    refine Subtype.ext ?_
    have hmul_coe : ((varjuG3 q * g3inv : SpecialLinearGroup (Fin 2) (ZiMod q)) :
        Matrix (Fin 2) (Fin 2) (ZiMod q)) =
        (varjuG3 q : Matrix (Fin 2) (Fin 2) (ZiMod q)) *
          (g3inv : Matrix (Fin 2) (Fin 2) (ZiMod q)) :=
      SpecialLinearGroup.coe_mul _ _
    rw [hmul_coe, SpecialLinearGroup.coe_one]
    refine Matrix.ext fun r c ↦ ?_
    have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, varjuG3, g3inv, Matrix.one_apply, ↓reduceIte,
        Fin.reduceEq]
    · linear_combination -4 * hi
    · ring
    · ring
    · linear_combination -4 * hi
  have hG1_1 : isGamma1 (w * (gDiagInv * gHalf)) := by
    refine isGamma1_mul hw_g1 (isGamma1_mul ?_ ?_)
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [gDiagInv]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [gHalf]
  have hG1_2 : isGamma1 gEight := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [gEight]
  have hG1_3 : isGamma1 (gDiag * winv) := by
    refine isGamma1_mul ?_ hwinv_g1
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [gDiag]
  have hprod : U = (w * (gDiagInv * gHalf)) * (varjuG3 q) ^ (2 : ℤ) *
      (gEight * (varjuG3 q) ^ (-1 : ℤ) * ((gDiag * winv) * (varjuG3 q) ^ (0 : ℤ) * 1)) := by
    have h2_c : (2 : ZiMod q) * ZiMod.ofZMod inv2 = 1 := by
      have h2eq : (2 : ZiMod q) = ZiMod.ofZMod 2 := by
        have h2 : (2 : ZiMod q) = 1 + 1 := by ring
        ext <;> simp [h2]; ring
      rw [h2eq, ← ZiMod.ofZMod_mul, h2_inv, ZiMod.ofZMod_one]
    have h8_c : (8 : ZiMod q) * ZiMod.ofZMod inv8 = 1 := by
      have h8eq : (8 : ZiMod q) = ZiMod.ofZMod 8 := by
        have h8 : (8 : ZiMod q) = 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
        ext <;> simp [h8]; ring
      rw [h8eq, ← ZiMod.ofZMod_mul, h8_inv, ZiMod.ofZMod_one]
    have ha_c : ZiMod.ofZMod a * ZiMod.ofZMod ainv = 1 := by
      rw [← ZiMod.ofZMod_mul, ha_inv, ZiMod.ofZMod_one]
    have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
    have hmat := varju_unip_matrix_id (ZiMod.I q) (ZiMod.ofZMod a) (ZiMod.ofZMod ainv)
      (ZiMod.ofZMod inv2) (ZiMod.ofZMod inv8) hi ha_c h2_c h8_c
    dsimp only at hmat
    have hg1_eq : (gDiagInv * gHalf).val =
        !![ZiMod.ofZMod ainv * ZiMod.ofZMod inv2, 0;
           ZiMod.ofZMod a * (-ZiMod.ofZMod inv8), ZiMod.ofZMod a * 2] := by
      refine Matrix.ext fun r c ↦ ?_
      have hneg8 : ZiMod.ofZMod (-inv8) = -ZiMod.ofZMod inv8 := by ext <;> simp
      have h2eq : ZiMod.ofZMod (2 : ZMod q) = (2 : ZiMod q) := by
        have h2 : (2 : ZiMod q) = 1 + 1 := by ring
        ext <;> simp [h2]; ring
      fin_cases r <;> fin_cases c <;> dsimp <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, gDiagInv, gHalf, mul_zero, zero_mul, add_zero, zero_add,
          hneg8, h2eq]
    have hx_eq : x = 3 * ZiMod.ofZMod a ^ 2 * ZiMod.ofZMod inv2 * ZiMod.I q := by
      dsimp only [x]
      have h3z : ZiMod.ofZMod (3 : ZMod q) = (3 : ZiMod q) := by
        have h3eq : (3 : ZiMod q) = 1 + 1 + 1 := by ring
        ext <;> simp [h3eq]; ring
      rw [ZiMod.ofZMod_mul, ZiMod.ofZMod_mul, sq, ZiMod.ofZMod_mul, ← sq, h3z]
    have hconj : w.val * !![1, 0; -x, 1] * winv.val = U.val := by
      refine Matrix.ext fun r c ↦ ?_
      fin_cases r <;> fin_cases c <;>
        simp [U, w, winv, Matrix.mul_apply, Fin.sum_univ_two]
    apply Subtype.ext
    rw [zpow_zero, mul_one, zpow_neg_one, zpow_two]
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_one, Matrix.mul_one]
    rw [hG3inv, ← hconj]
    have hnegx : !![(1 : ZiMod q), 0; -x, 1] =
        (gDiagInv * gHalf).val * ((varjuG3 q).val * (varjuG3 q).val) * gEight.val *
          (g3inv : Matrix (Fin 2) (Fin 2) (ZiMod q)) * gDiag.val := by
      dsimp only [varjuG3, gEight, g3inv, gDiag]
      rw [hx_eq, hg1_eq]
      have hneg_mul : -(3 * ZiMod.ofZMod a ^ 2 * ZiMod.ofZMod inv2 * ZiMod.I q) =
          -3 * ZiMod.ofZMod a ^ 2 * ZiMod.ofZMod inv2 * ZiMod.I q := by ring
      rw [hneg_mul, ← hmat]
    rw [hnegx]
    rw [SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨w * (gDiagInv * gHalf), 2,
    gEight * (varjuG3 q) ^ (-1 : ℤ) * ((gDiag * winv) * (varjuG3 q) ^ (0 : ℤ) * 1),
    hG1_1, ⟨gEight, -1, (gDiag * winv) * (varjuG3 q) ^ (0 : ℤ) * 1, hG1_2,
      ⟨gDiag * winv, 0, 1, hG1_3, rfl, rfl⟩, rfl⟩, hprod⟩

/-- Every residue in $\mathbb{Z}/p^m\mathbb{Z}$ ($p \ge 3$ prime, $m \ge 1$) is a sum of
$1 \le k \le 4$ squares of units (`Apoll19.tex:5269-5285`). -/
theorem sum_four_unit_squares_mod_prime_pow {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (m : ℕ) (hm : 1 ≤ m) (x : ZMod (p ^ m)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ ∃ a : Fin k → ZMod (p ^ m),
      (∀ j, IsUnit (a j)) ∧ x = ∑ j, a j ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    revert x
    rw [pow_one]
    intro x
    have : Fact p.Prime := ⟨hp⟩
    let n : ℕ := if x.val = 0 then p else x.val
    have hn_pos : 0 < n := by
      dsimp only [n]
      split_ifs with h0
      · exact hp.pos
      · exact Nat.pos_of_ne_zero h0
    have hn_le : n ≤ p := by
      dsimp only [n]
      split_ifs
      · exact le_rfl
      · exact (ZMod.val_lt x).le
    have hx_eq_n : (n : ZMod p) = x := by
      dsimp only [n]
      split_ifs with h0
      · rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]
      · exact ZMod.natCast_zmod_val x
    rcases Nat.sum_four_squares n with ⟨c₀, c₁, c₂, c₃, hsum⟩
    let L : List ℕ := ([c₀, c₁, c₂, c₃].filter (· ≠ 0))
    have hL_len : L.length ≤ 4 :=
      (List.length_filter_le _ _).trans (by norm_num)
    have hL_sum : (L.map (· ^ 2)).sum = n := by
      have hfilt : (L.map (· ^ 2)).sum = c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
        dsimp only [L]
        by_cases h0 : c₀ = 0 <;> by_cases h1 : c₁ = 0 <;>
          by_cases h2 : c₂ = 0 <;> by_cases h3 : c₃ = 0 <;>
          simp [h0, h1, h2, h3, add_assoc]
      exact hfilt.trans hsum
    have hL_ne : L ≠ [] := by
      intro hnil
      rw [hnil, List.map_nil, List.sum_nil] at hL_sum
      omega
    have hL_pos : 1 ≤ L.length := List.length_pos_of_ne_nil hL_ne
    have hL_mem : ∀ c ∈ L, 0 < c ∧ c < p := by
      intro c hc
      have hc0 : c ≠ 0 := by
        dsimp only [L] at hc
        simpa using (List.mem_filter.mp hc).2
      have hc_le_n : c ^ 2 ≤ n := by
        have hc_mem : c ^ 2 ∈ L.map (· ^ 2) := List.mem_map_of_mem hc
        exact (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hc_mem).trans hL_sum.le
      have hc_lt_p : c < p := by
        by_contra hge
        push Not at hge
        have hp2 : p ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hge 2
        have hp_lt_p2 : p < p ^ 2 := by nlinarith [hp3]
        omega
      exact ⟨Nat.pos_of_ne_zero hc0, hc_lt_p⟩
    refine ⟨L.length, hL_pos, hL_len, fun j ↦ (L[j] : ZMod p), ?_, ?_⟩
    · intro j
      have hj := hL_mem L[j] (List.getElem_mem j.isLt)
      have hcop : Nat.Coprime L[j] p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj.1 hj.2)).symm
      exact (ZMod.isUnit_iff_coprime L[j] p).mpr hcop
    · have hsum_fin : ∀ M : List ℕ, (∑ j : Fin M.length, (M[j] : ZMod p) ^ 2) =
          (((M.map (· ^ 2)).sum : ℕ) : ZMod p) := by
        intro M
        induction M with
        | nil => simp
        | cons a as ihas =>
          calc (∑ j : Fin (a :: as).length, ((a :: as)[j] : ZMod p) ^ 2)
              = ((a :: as)[0] : ZMod p) ^ 2 +
                  ∑ j : Fin as.length, ((a :: as)[j.succ] : ZMod p) ^ 2 :=
                Fin.sum_univ_succ _
            _ = (a : ZMod p) ^ 2 + (((as.map (· ^ 2)).sum : ℕ) : ZMod p) := by
                rw [← ihas]; rfl
            _ = (((List.map (· ^ 2) (a :: as)).sum : ℕ) : ZMod p) := by
                simp [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow]
      rw [hsum_fin L, hL_sum, hx_eq_n]
  | succ m hm_le ih =>
    have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
    have : NeZero (p ^ (m + 1)) := ⟨(pow_pos hp.pos (m + 1)).ne'⟩
    let castHom : ZMod (p ^ (m + 1)) →+* ZMod (p ^ m) :=
      ZMod.castHom (pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))
    rcases ih (castHom x) with ⟨k, hk1, hk4, b, hb_unit, hb_sum⟩
    let lift : Fin k → ZMod (p ^ (m + 1)) := fun j ↦ ((b j).val : ZMod (p ^ (m + 1)))
    have hlift_cast : ∀ j, castHom (lift j) = b j := by
      intro j
      simp only [lift, map_natCast, ZMod.natCast_zmod_val]
    have hlift_unit : ∀ j, IsUnit (lift j) := by
      intro j
      have hcop_pm : Nat.Coprime (b j).val (p ^ m) :=
        (ZMod.isUnit_iff_coprime (b j).val (p ^ m)).mp (by simpa using hb_unit j)
      have hnot_dvd : ¬ p ∣ (b j).val := by
        intro hdiv
        have hp_pm : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
        exact hp.not_dvd_one (hcop_pm ▸ Nat.dvd_gcd hdiv hp_pm)
      have hcop_pm1 : Nat.Coprime (b j).val (p ^ (m + 1)) :=
        (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right (m + 1)
      exact (ZMod.isUnit_iff_coprime (b j).val (p ^ (m + 1))).mpr hcop_pm1
    let j0 : Fin k := ⟨0, hk1⟩
    let δ : ZMod (p ^ (m + 1)) := x - ∑ j, lift j ^ 2
    have hδ_cast : castHom δ = 0 := by
      simp only [δ, map_sub, map_sum, map_pow, hlift_cast, ← hb_sum, sub_self]
    have hδ_dvd : p ^ m ∣ δ.val := by
      have h0 : (δ.val : ZMod (p ^ m)) = 0 := by
        simpa [castHom] using hδ_cast
      exact (ZMod.natCast_eq_zero_iff δ.val (p ^ m)).mp h0
    rcases hδ_dvd with ⟨t, ht⟩
    have hδ_eq : δ = (p ^ m : ZMod (p ^ (m + 1))) * (t : ZMod (p ^ (m + 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val δ, ht]
      push_cast
      rfl
    have h2_unit : IsUnit (2 : ZMod (p ^ (m + 1))) := by
      refine (ZMod.isUnit_iff_coprime 2 (p ^ (m + 1))).mpr ?_
      exact ((hp.coprime_iff_not_dvd.mpr
        (@Nat.not_dvd_of_pos_of_lt 2 p (by norm_num) (by omega))).symm).pow_right (m + 1)
    have h2b_unit : IsUnit (2 * lift j0) := h2_unit.mul (hlift_unit j0)
    rcases h2b_unit with ⟨u2b, hu2b⟩
    let u : ZMod (p ^ (m + 1)) := (u2b⁻¹ : (ZMod (p ^ (m + 1)))ˣ)
    have hu_mul : (2 * lift j0) * u = 1 := by
      rw [← hu2b]; exact u2b.mul_inv
    let a0 : ZMod (p ^ (m + 1)) :=
      lift j0 + (p ^ m : ZMod (p ^ (m + 1))) * (t : ZMod (p ^ (m + 1))) * u
    have ha0_unit : IsUnit a0 := by
      have ha0_cast : castHom a0 = b j0 := by
        simp only [a0, map_add, map_mul, map_pow, map_natCast, hlift_cast]
        have hpm0 : (p : ZMod (p ^ m)) ^ m = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_self]
        rw [hpm0, zero_mul, zero_mul, add_zero]
      have hcop_pm : Nat.Coprime a0.val (p ^ m) := by
        have hcast_val : (a0.val : ZMod (p ^ m)) = b j0 := by
          simpa [castHom] using ha0_cast
        have hunit_cast : IsUnit (a0.val : ZMod (p ^ m)) := hcast_val ▸ hb_unit j0
        exact (ZMod.isUnit_iff_coprime a0.val (p ^ m)).mp hunit_cast
      have hnot_dvd : ¬ p ∣ a0.val := by
        intro hdiv
        exact hp.not_dvd_one (hcop_pm ▸ Nat.dvd_gcd hdiv (dvd_pow_self p (by omega : m ≠ 0)))
      have hcop_pm1 : Nat.Coprime a0.val (p ^ (m + 1)) :=
        (hp.coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right (m + 1)
      simpa only [ZMod.natCast_zmod_val] using
        (ZMod.isUnit_iff_coprime a0.val (p ^ (m + 1))).mpr hcop_pm1
    have hpm_sq : (p ^ m : ZMod (p ^ (m + 1))) ^ 2 = 0 := by
      have hdvd : p ^ (m + 1) ∣ (p ^ m) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_dvd_pow p (by omega)
      exact_mod_cast (ZMod.natCast_eq_zero_iff ((p ^ m) ^ 2) (p ^ (m + 1))).mpr hdvd
    have ha0_sq : a0 ^ 2 = lift j0 ^ 2 + δ := by
      calc a0 ^ 2
          = lift j0 ^ 2 + (2 * lift j0 * u) *
              ((p ^ m : ZMod (p ^ (m + 1))) * (t : ZMod (p ^ (m + 1)))) +
              (p ^ m : ZMod (p ^ (m + 1))) ^ 2 * ((t : ZMod (p ^ (m + 1))) * u) ^ 2 := by
            dsimp only [a0]; ring
        _ = lift j0 ^ 2 + 1 * δ + 0 * ((t : ZMod (p ^ (m + 1))) * u) ^ 2 := by
            rw [hu_mul, ← hδ_eq, hpm_sq]
        _ = lift j0 ^ 2 + δ := by ring
    let a : Fin k → ZMod (p ^ (m + 1)) := fun j ↦ if j = j0 then a0 else lift j
    refine ⟨k, hk1, hk4, a, ?_, ?_⟩
    · intro j
      by_cases hj : j = j0
      · subst hj; simpa [a] using ha0_unit
      · simpa [a, hj] using hlift_unit j
    · have hsum_diff : ∑ j, a j ^ 2 - ∑ j, lift j ^ 2 = a0 ^ 2 - lift j0 ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_single j0 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j0) h)
        simp [a, hj]
      rw [ha0_sq] at hsum_diff
      have hfinal : ∑ j, a j ^ 2 = ∑ j, lift j ^ 2 + δ := by linear_combination hsum_diff
      rw [hfinal]
      dsimp only [δ]
      ring

/-- **Eq. (A.10)** (`eq:unip`): for any prime $p \ge 5$, $m \ge 1$, and
$a \in \mathbb{Z}/p^m\mathbb{Z}$,
$$\begin{pmatrix} 1 & 0 \\ a i & 1 \end{pmatrix} \in A_{12}(p^m).$$ -/
theorem eq_A_5_unip {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (a : ZMod (p ^ m)) :
    let U : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
      ⟨!![1, 0; ZiMod.ofZMod a * ZiMod.I (p ^ m), 1], by simp [Matrix.det_fin_two]⟩
    inVarjuAk (p ^ m) 12 U := by
  intro U
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hcop2 : Nat.Coprime 2 (p ^ m) :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd (by norm_num) h; omega).symm.pow_right m
  have hcop3 : Nat.Coprime 3 (p ^ m) :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd (by norm_num) h; omega).symm.pow_right m
  have h3_unit : IsUnit (3 : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime 3 (p ^ m)).mpr hcop3
  rcases h3_unit with ⟨u3, hu3⟩
  let inv3 : ZMod (p ^ m) := (u3⁻¹ : (ZMod (p ^ m))ˣ)
  have h3_inv : (3 : ZMod (p ^ m)) * inv3 = 1 := by rw [← hu3]; exact u3.mul_inv
  have h2_unit : IsUnit (2 : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime 2 (p ^ m)).mpr hcop2
  let inv2 : ZMod (p ^ m) := (2 : ZMod (p ^ m))⁻¹
  have h2_inv : (2 : ZMod (p ^ m)) * inv2 = 1 := ZMod.mul_inv_of_unit 2 h2_unit
  let x : ZMod (p ^ m) := -2 * inv3 * a
  rcases sum_four_unit_squares_mod_prime_pow hp (by omega) m hm x with
    ⟨k, hk1, hk4, c, hc_unit, hc_sum⟩
  let piece : ZMod (p ^ m) → SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) := fun b ↦
    ⟨!![1, 0; ZiMod.ofZMod (-3 * b ^ 2 * inv2) * ZiMod.I (p ^ m), 1], by
      simp [Matrix.det_fin_two]⟩
  have hpiece : ∀ j : Fin k, inVarjuAk (p ^ m) 3 (piece (c j)) :=
    fun j ↦ varju_unip_identity hcop2 (c j) (hc_unit j)
  have hprod_fin : ∀ (t : ℕ) (f : Fin t → ZMod (p ^ m)),
      (∀ j, inVarjuAk (p ^ m) 3 (piece (f j))) →
      inVarjuAk (p ^ m) (3 * t)
        ⟨!![1, 0; ZiMod.ofZMod (-3 * (∑ j, f j ^ 2) * inv2) * ZiMod.I (p ^ m), 1], by
          simp [Matrix.det_fin_two]⟩ := by
    intro t f hf
    induction t with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_mul,
        ZiMod.ofZMod_zero, inVarjuAk]
      refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
      fin_cases r <;> fin_cases c <;> simp
    | succ t ih =>
      have hsplit : (∑ j : Fin (t + 1), f j ^ 2) =
          f 0 ^ 2 + ∑ j : Fin t, f j.succ ^ 2 := Fin.sum_univ_succ _
      let mkL (z : ZMod (p ^ m)) : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
        ⟨!![1, 0; ZiMod.ofZMod z * ZiMod.I (p ^ m), 1], by simp [Matrix.det_fin_two]⟩
      have hmul_mat :
          mkL (-3 * (f 0 ^ 2 + ∑ j : Fin t, f j.succ ^ 2) * inv2) =
            piece (f 0) * mkL (-3 * (∑ j : Fin t, f j.succ ^ 2) * inv2) := by
        refine Subtype.ext ?_
        have hcoe :
            ((piece (f 0) * mkL (-3 * (∑ j : Fin t, f j.succ ^ 2) * inv2) :
              SpecialLinearGroup (Fin 2) (ZiMod (p ^ m))) :
              Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) =
            (piece (f 0) : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) *
              (mkL (-3 * (∑ j : Fin t, f j.succ ^ 2) * inv2) :
                Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) :=
          SpecialLinearGroup.coe_mul _ _
        rw [hcoe]
        refine Matrix.ext fun r c ↦ ?_
        fin_cases r <;> fin_cases c <;>
          simp only [piece, mkL, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
            Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
            one_mul, mul_one]
        rw [← add_mul, ← ZiMod.ofZMod_add]
        congr 2
        ring
      rw [hsplit]
      change inVarjuAk (p ^ m) (3 * (t + 1))
        (mkL (-3 * (f 0 ^ 2 + ∑ j : Fin t, f j.succ ^ 2) * inv2))
      rw [hmul_mat, Nat.mul_succ, Nat.add_comm (3 * t) 3]
      exact inVarjuAk_mul (hf 0) (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ))
  have ha_eq : a = -3 * (-2 * inv3 * a) * inv2 := by
    calc a = (3 * inv3) * (2 * inv2) * a := by rw [h3_inv, h2_inv, one_mul, one_mul]
      _ = -3 * (-2 * inv3 * a) * inv2 := by ring
  have hcoeff : a = (-3 * ∑ j, c j ^ 2) * inv2 := by
    rw [← hc_sum]
    dsimp only [x]
    calc a = -3 * (-2 * inv3 * a) * inv2 := ha_eq
      _ = (-3 * (-2 * inv3 * a)) * inv2 := by ring
  have hU_eq : U =
      ⟨!![1, 0; ZiMod.ofZMod (-3 * (∑ j, c j ^ 2) * inv2) * ZiMod.I (p ^ m), 1], by
        simp [Matrix.det_fin_two]⟩ := by
    refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
    fin_cases r <;> fin_cases c <;> simp [U, hcoeff]
  rw [hU_eq]
  exact inVarjuAk_mono (by omega : 3 * k ≤ 12) (hprod_fin k c hpiece)

/-- Bruhat unipotent factorization (`Apoll19.tex:5300-5301`): over any commutative ring $R$,
$$\begin{pmatrix} 1 & a \\ 0 & 1 \end{pmatrix}
  \begin{pmatrix} 1 & 0 \\ b & 1 \end{pmatrix}
  \begin{pmatrix} 1 & c \\ 0 & 1 \end{pmatrix}
  = \begin{pmatrix} 1 + a b & a + c + a b c \\ b & 1 + b c \end{pmatrix}.$$ -/
theorem bruhat_unip_factor {R : Type*} [CommRing R] (a b c : R) :
    !![1, a; 0, 1] * !![1, 0; b, 1] * !![1, c; 0, 1] =
      !![1 + a * b, a + c + a * b * c; b, 1 + b * c] := by
  ext r col
  fin_cases r <;> fin_cases col
  all_goals
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_assoc, add_assoc, add_comm,
      add_left_comm]

/-- Upper-triangular imaginary unipotent generation (`Apoll19.tex:5294`):
$\begin{pmatrix} 1 & a i \\ 0 & 1 \end{pmatrix} \in A_{12}(p^m)$ for all $p \ge 5$, $m \ge 1$,
and $a \in \mathbb{Z}/p^m\mathbb{Z}$. -/
theorem eq_A_5_upper_unip {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (a : ZMod (p ^ m)) :
    let U : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
      ⟨!![1, ZiMod.ofZMod a * ZiMod.I (p ^ m); 0, 1], by simp [Matrix.det_fin_two]⟩
    inVarjuAk (p ^ m) 12 U := by
  intro U
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hcop2 : Nat.Coprime 2 (p ^ m) :=
    (hp.coprime_iff_not_dvd.mpr
      (@Nat.not_dvd_of_pos_of_lt 2 p (by norm_num) (by omega))).symm.pow_right m
  have hcop3 : Nat.Coprime 3 (p ^ m) :=
    (hp.coprime_iff_not_dvd.mpr
      (@Nat.not_dvd_of_pos_of_lt 3 p (by norm_num) (by omega))).symm.pow_right m
  have h3_unit : IsUnit (3 : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime 3 (p ^ m)).mpr hcop3
  rcases h3_unit with ⟨u3, hu3⟩
  let inv3 : ZMod (p ^ m) := (u3⁻¹ : (ZMod (p ^ m))ˣ)
  have h3_inv : (3 : ZMod (p ^ m)) * inv3 = 1 := by rw [← hu3]; exact u3.mul_inv
  have h2_unit : IsUnit (2 : ZMod (p ^ m)) := (ZMod.isUnit_iff_coprime 2 (p ^ m)).mpr hcop2
  let inv2 : ZMod (p ^ m) := 2⁻¹
  have h2_inv : (2 : ZMod (p ^ m)) * inv2 = 1 := ZMod.mul_inv_of_unit 2 h2_unit
  let x : ZMod (p ^ m) := 2 * inv3 * a
  rcases sum_four_unit_squares_mod_prime_pow hp (by omega) m hm x with
    ⟨k, hk1, hk4, c, hc_unit, hc_sum⟩
  let piece (b : ZMod (p ^ m)) : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
    ⟨!![1, ZiMod.ofZMod (3 * b ^ 2 * inv2) * ZiMod.I (p ^ m); 0, 1], by
      simp [Matrix.det_fin_two]⟩
  have hpiece : ∀ j : Fin k, inVarjuAk (p ^ m) 3 (piece (c j)) := by
    intro j
    simpa [piece, inv2] using varju_upper_unip_identity hcop2 (c j) (hc_unit j)
  have hprod_fin : ∀ (t : ℕ) (f : Fin t → ZMod (p ^ m)),
      (∀ j, inVarjuAk (p ^ m) 3 (piece (f j))) →
      inVarjuAk (p ^ m) (3 * t)
        ⟨!![1, ZiMod.ofZMod (3 * (∑ j, f j ^ 2) * inv2) * ZiMod.I (p ^ m); 0, 1], by
          simp [Matrix.det_fin_two]⟩ := by
    intro t f hf
    induction t with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_mul,
        ZiMod.ofZMod_zero, inVarjuAk]
      refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
      fin_cases r <;> fin_cases c <;> simp
    | succ t ih =>
      have hsplit : (∑ j : Fin (t + 1), f j ^ 2) =
          f 0 ^ 2 + ∑ j : Fin t, f j.succ ^ 2 := Fin.sum_univ_succ _
      let mkU (z : ZMod (p ^ m)) : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
        ⟨!![1, ZiMod.ofZMod z * ZiMod.I (p ^ m); 0, 1], by simp [Matrix.det_fin_two]⟩
      have hmul_mat :
          mkU (3 * (f 0 ^ 2 + ∑ j : Fin t, f j.succ ^ 2) * inv2) =
            piece (f 0) * mkU (3 * (∑ j : Fin t, f j.succ ^ 2) * inv2) := by
        refine Subtype.ext ?_
        have hcoe :
            ((piece (f 0) * mkU (3 * (∑ j : Fin t, f j.succ ^ 2) * inv2) :
              SpecialLinearGroup (Fin 2) (ZiMod (p ^ m))) :
              Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) =
            (piece (f 0) : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) *
              (mkU (3 * (∑ j : Fin t, f j.succ ^ 2) * inv2) :
                Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) :=
          SpecialLinearGroup.coe_mul _ _
        rw [hcoe]
        refine Matrix.ext fun r c ↦ ?_
        fin_cases r <;> fin_cases c <;>
          simp only [piece, mkU, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
            Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
            one_mul, mul_one]
        rw [← add_mul, ← ZiMod.ofZMod_add]
        congr 2
        ring
      rw [hsplit]
      change inVarjuAk (p ^ m) (3 * (t + 1))
        (mkU (3 * (f 0 ^ 2 + ∑ j : Fin t, f j.succ ^ 2) * inv2))
      rw [hmul_mat, Nat.mul_succ, Nat.add_comm (3 * t) 3]
      exact inVarjuAk_mul (hf 0) (ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ))
  have ha_eq : a = 3 * (2 * inv3 * a) * inv2 := by
    calc a = (3 * inv3) * (2 * inv2) * a := by rw [h3_inv, h2_inv, one_mul, one_mul]
      _ = 3 * (2 * inv3 * a) * inv2 := by ring
  have hcoeff : a = (3 * ∑ j, c j ^ 2) * inv2 := by
    rw [← hc_sum]
    dsimp only [x]
    calc a = 3 * (2 * inv3 * a) * inv2 := ha_eq
      _ = (3 * (2 * inv3 * a)) * inv2 := by ring
  have hU_eq : U =
      ⟨!![1, ZiMod.ofZMod (3 * (∑ j, c j ^ 2) * inv2) * ZiMod.I (p ^ m); 0, 1], by
        simp [Matrix.det_fin_two]⟩ := by
    refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
    fin_cases r <;> fin_cases c <;> simp [U, hcoeff]
  rw [hU_eq]
  exact inVarjuAk_mono (by omega : 3 * k ≤ 12) (hprod_fin k c hpiece)

/-- Full lower-triangular unipotent generation (`Apoll19.tex:5291`):
$\begin{pmatrix} 1 & 0 \\ z & 1 \end{pmatrix} \in A_{12}(p^m)$ for all
$z \in \mathbb{Z}[i]/(p^m)$. -/
theorem lowerUnip_inVarjuAk_12 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (z : ZiMod (p ^ m)) :
    inVarjuAk (p ^ m) 12
      ⟨!![1, 0; z, 1], by simp [Matrix.det_fin_two]⟩ := by
  let h : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
    ⟨!![1, 0; ZiMod.ofZMod z.re, 1], by simp [Matrix.det_fin_two]⟩
  have hh : isGamma1 h := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [h]
  let u : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
    ⟨!![1, 0; ZiMod.ofZMod z.im * ZiMod.I (p ^ m), 1], by simp [Matrix.det_fin_two]⟩
  have hu : inVarjuAk (p ^ m) 12 u := eq_A_5_unip hp hp5 m hm z.im
  have hmul :
      (⟨!![1, 0; z, 1], by simp [Matrix.det_fin_two]⟩ :
        SpecialLinearGroup (Fin 2) (ZiMod (p ^ m))) = h * u := by
    refine Subtype.ext ?_
    rw [SpecialLinearGroup.coe_mul]
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;>
      simp only [h, u, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    ext <;> simp
  rw [hmul]
  exact inVarjuAk_mul_gamma1_left (by norm_num) hh hu

/-- Full upper-triangular unipotent generation (`Apoll19.tex:5294`):
$\begin{pmatrix} 1 & z \\ 0 & 1 \end{pmatrix} \in A_{12}(p^m)$ for all
$z \in \mathbb{Z}[i]/(p^m)$. -/
theorem upperUnip_inVarjuAk_12 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (z : ZiMod (p ^ m)) :
    inVarjuAk (p ^ m) 12
      ⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two]⟩ := by
  let h : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
    ⟨!![1, ZiMod.ofZMod z.re; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hh : isGamma1 h := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [h]
  let u : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
    ⟨!![1, ZiMod.ofZMod z.im * ZiMod.I (p ^ m); 0, 1], by simp [Matrix.det_fin_two]⟩
  have hu : inVarjuAk (p ^ m) 12 u := eq_A_5_upper_unip hp hp5 m hm z.im
  have hmul :
      (⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two]⟩ :
        SpecialLinearGroup (Fin 2) (ZiMod (p ^ m))) = h * u := by
    refine Subtype.ext ?_
    rw [SpecialLinearGroup.coe_mul]
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;>
      simp only [h, u, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    ext <;> simp
  rw [hmul]
  exact inVarjuAk_mul_gamma1_left (by norm_num) hh hu

/-- **Lemma A.8 (`p ≥ 5` Bruhat coverage in $A_{36}(p^m)$)** (`Apoll19.tex:5305-5308`):
every $g = \begin{pmatrix} a' & b' \\ c' & d' \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z}[i]/(p^m))$
with $c' \in (\mathbb{Z}[i]/(p^m))^\times$ belongs to $A_{36}(p^m)$. -/
theorem lemma_A_4_unit_c_in_A36 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m))) (hc : IsUnit (g.val 1 0)) :
    inVarjuAk (p ^ m) 36 g := by
  rcases hc with ⟨uc, huc⟩
  let cinv : ZiMod (p ^ m) := (uc⁻¹ : (ZiMod (p ^ m))ˣ)
  have hc_inv : g.val 1 0 * cinv = 1 := by rw [← huc]; exact uc.mul_inv
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.property
  let a : ZiMod (p ^ m) := (g.val 0 0 - 1) * cinv
  let b : ZiMod (p ^ m) := g.val 1 0
  let c : ZiMod (p ^ m) := (g.val 1 1 - 1) * cinv
  let gU1 : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
    ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩
  let gL : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
    ⟨!![1, 0; b, 1], by simp [Matrix.det_fin_two]⟩
  let gU2 : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m)) :=
    ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hg_eq : g = gU1 * gL * gU2 := by
    refine Subtype.ext ?_
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    change g.val = !![1, a; 0, 1] * !![1, 0; b, 1] * !![1, c; 0, 1]
    rw [bruhat_unip_factor a b c]
    refine Matrix.ext fun r col ↦ ?_
    fin_cases r <;> fin_cases col
    · dsimp
      calc g.val 0 0 = 1 + (g.val 0 0 - 1) * (g.val 1 0 * cinv) := by rw [hc_inv, mul_one]; ring
        _ = 1 + a * b := by dsimp only [a, b]; ring
    · dsimp
      calc g.val 0 1 = (g.val 0 1 * g.val 1 0) * cinv := by
            rw [mul_assoc, hc_inv, mul_one]
        _ = (g.val 0 0 * g.val 1 1 - 1) * cinv := by
            have hbc : g.val 0 1 * g.val 1 0 = g.val 0 0 * g.val 1 1 - 1 := by
              linear_combination -hdet
            rw [hbc]
        _ = a + c + a * b * c := by
            have h1 : a + c + a * b * c =
                ((g.val 0 0 - 1) + (g.val 1 1 - 1) +
                  (g.val 0 0 - 1) * (g.val 1 0 * cinv) * (g.val 1 1 - 1)) * cinv := by
              dsimp only [a, b, c]; ring
            rw [h1, hc_inv, mul_one]
            congr 1
            ring
    · rfl
    · dsimp
      calc g.val 1 1 = 1 + (g.val 1 0 * cinv) * (g.val 1 1 - 1) := by rw [hc_inv, one_mul]; ring
        _ = 1 + b * c := by dsimp only [b, c]; ring
  rw [hg_eq, show (36 : ℕ) = 12 + 12 + 12 by norm_num]
  exact inVarjuAk_mul
    (inVarjuAk_mul (upperUnip_inVarjuAk_12 hp hp5 m hm a)
      (lowerUnip_inVarjuAk_12 hp hp5 m hm b))
    (upperUnip_inVarjuAk_12 hp hp5 m hm c)

private lemma ziMod_isUnit_of_norm_isUnit {q : ℕ} (z : ZiMod q)
    (h : IsUnit (z.re ^ 2 + z.im ^ 2)) : IsUnit z := by
  rcases h with ⟨u, hu⟩
  let invN : ZMod q := (u⁻¹ : (ZMod q)ˣ)
  have hN : (z.re ^ 2 + z.im ^ 2) * invN = 1 := by rw [← hu]; exact u.mul_inv
  let zinv : ZiMod q := ⟨z.re * invN, -z.im * invN⟩
  refine ⟨⟨z, zinv, ?_, ?_⟩, rfl⟩ <;>
  · ext
    · simp only [ZiMod.mul_re, ZiMod.one_re, zinv]
      linear_combination hN
    · simp only [ZiMod.mul_im, ZiMod.one_im, zinv]
      ring

private lemma ziMod_norm_cast_ne_zero_of_sl2 {p m : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hm : 1 ≤ m) (g : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m))) :
    let castZ : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
    let a1 := castZ (g.val 0 0).re
    let a2 := castZ (g.val 0 0).im
    let c1 := castZ (g.val 1 0).re
    let c2 := castZ (g.val 1 0).im
    (Finset.filter (fun t : Fin 5 ↦
      ((t : ZMod p) * a1 + c1) ^ 2 + ((t : ZMod p) * a2 + c2) ^ 2 = 0) Finset.univ).card ≤ 2 := by
  intro castZ a1 a2 c1 c2
  have : Fact p.Prime := ⟨hp⟩
  let S := Finset.filter (fun t : Fin 5 ↦
    ((t : ZMod p) * a1 + c1) ^ 2 + ((t : ZMod p) * a2 + c2) ^ 2 = 0) Finset.univ
  by_contra hgt
  push Not at hgt
  have hcard3 : 3 ≤ S.card := hgt
  rw [Finset.two_lt_card_iff] at hgt
  rcases hgt with ⟨t1, t2, t3, ht1, ht2, ht3, h12, h13, h23⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2 ht3
  have hcast_inj : ∀ x y : Fin 5, x ≠ y → (x : ZMod p) ≠ (y : ZMod p) := by
    intro x y hxy hEq
    have hx_lt : (x : ℕ) < p := lt_of_lt_of_le x.isLt hp5
    have hy_lt : (y : ℕ) < p := lt_of_lt_of_le y.isLt hp5
    have hval := congrArg ZMod.val hEq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at hval
    exact hxy (Fin.ext hval)
  let u : ZMod p := a1 ^ 2 + a2 ^ 2
  let v : ZMod p := 2 * (a1 * c1 + a2 * c2)
  let w : ZMod p := c1 ^ 2 + c2 ^ 2
  have hpoly : ∀ t : Fin 5,
      ((t : ZMod p) * a1 + c1) ^ 2 + ((t : ZMod p) * a2 + c2) ^ 2 =
        u * (t : ZMod p) ^ 2 + v * (t : ZMod p) + w := by
    intro t; dsimp only [u, v, w]; ring
  rw [hpoly] at ht1 ht2 ht3
  have hd12 : (t1 : ZMod p) - (t2 : ZMod p) ≠ 0 := sub_ne_zero.mpr (hcast_inj t1 t2 h12)
  have hd13 : (t1 : ZMod p) - (t3 : ZMod p) ≠ 0 := sub_ne_zero.mpr (hcast_inj t1 t3 h13)
  have hd23 : (t2 : ZMod p) - (t3 : ZMod p) ≠ 0 := sub_ne_zero.mpr (hcast_inj t2 t3 h23)
  have hlin12 : u * ((t1 : ZMod p) + (t2 : ZMod p)) + v = 0 := by
    have hmul :
        ((t1 : ZMod p) - (t2 : ZMod p)) * (u * ((t1 : ZMod p) + (t2 : ZMod p)) + v) = 0 := by
      linear_combination ht1 - ht2
    exact (mul_eq_zero.mp hmul).resolve_left hd12
  have hlin13 : u * ((t1 : ZMod p) + (t3 : ZMod p)) + v = 0 := by
    have hmul :
        ((t1 : ZMod p) - (t3 : ZMod p)) * (u * ((t1 : ZMod p) + (t3 : ZMod p)) + v) = 0 := by
      linear_combination ht1 - ht3
    exact (mul_eq_zero.mp hmul).resolve_left hd13
  have hu0 : u = 0 := by
    have hmul : u * ((t2 : ZMod p) - (t3 : ZMod p)) = 0 := by linear_combination hlin12 - hlin13
    exact (mul_eq_zero.mp hmul).resolve_right hd23
  have hv0 : v = 0 := by linear_combination hlin12 - ((t1 : ZMod p) + (t2 : ZMod p)) * hu0
  have hw0 : w = 0 := by linear_combination ht1 - (t1 : ZMod p) ^ 2 * hu0 - (t1 : ZMod p) * hv0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
    exact @Nat.not_dvd_of_pos_of_lt 2 p (by norm_num) (by omega)
  have hdot : a1 * c1 + a2 * c2 = 0 := (mul_eq_zero.mp hv0).resolve_left h2ne
  have hcross_sq : (a2 * c1 - a1 * c2) ^ 2 = 0 := by
    calc (a2 * c1 - a1 * c2) ^ 2 = u * w - (a1 * c1 + a2 * c2) ^ 2 := by
          dsimp only [u, w]; ring
      _ = 0 := by rw [hu0, hw0, hdot]; ring
  have hcross : a2 * c1 - a1 * c2 = 0 := sq_eq_zero_iff.mp hcross_sq
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.property
  let castZi : ZiMod (p ^ m) →+* ZiMod p := {
    toFun := fun z ↦ ⟨castZ z.re, castZ z.im⟩
    map_one' := by ext <;> simp
    map_mul' := fun x y ↦ by ext <;> simp [map_mul, map_add, map_sub]
    map_zero' := by ext <;> simp
    map_add' := fun x y ↦ by ext <;> simp [map_add] }
  have hdet_p : castZi (g.val 0 0) * castZi (g.val 1 1) -
      castZi (g.val 0 1) * castZi (g.val 1 0) = 1 := by
    have h := congrArg castZi hdet
    simpa only [map_sub, map_mul, map_one] using h
  let abar : ZiMod p := ⟨a1, -a2⟩
  let cbar : ZiMod p := ⟨c1, -c2⟩
  have haa : abar * castZi (g.val 0 0) = 0 := by
    ext
    · change a1 * a1 - (-a2) * a2 = 0; linear_combination hu0
    · change a1 * a2 + (-a2) * a1 = 0; ring
  have hac : abar * castZi (g.val 1 0) = 0 := by
    ext
    · change a1 * c1 - (-a2) * c2 = 0; linear_combination hdot
    · change a1 * c2 + (-a2) * c1 = 0; linear_combination -hcross
  have hca : cbar * castZi (g.val 0 0) = 0 := by
    ext
    · change c1 * a1 - (-c2) * a2 = 0; linear_combination hdot
    · change c1 * a2 + (-c2) * a1 = 0; linear_combination hcross
  have hcc : cbar * castZi (g.val 1 0) = 0 := by
    ext
    · change c1 * c1 - (-c2) * c2 = 0; linear_combination hw0
    · change c1 * c2 + (-c2) * c1 = 0; ring
  have habar0 : abar = 0 := by
    have h := congrArg (abar * ·) hdet_p
    rw [mul_one] at h
    calc abar = abar * (castZi (g.val 0 0) * castZi (g.val 1 1) -
            castZi (g.val 0 1) * castZi (g.val 1 0)) := h.symm
      _ = (abar * castZi (g.val 0 0)) * castZi (g.val 1 1) -
            castZi (g.val 0 1) * (abar * castZi (g.val 1 0)) := by ring
      _ = 0 := by rw [haa, hac]; ring
  have hcbar0 : cbar = 0 := by
    have h := congrArg (cbar * ·) hdet_p
    rw [mul_one] at h
    calc cbar = cbar * (castZi (g.val 0 0) * castZi (g.val 1 1) -
            castZi (g.val 0 1) * castZi (g.val 1 0)) := h.symm
      _ = (cbar * castZi (g.val 0 0)) * castZi (g.val 1 1) -
            castZi (g.val 0 1) * (cbar * castZi (g.val 1 0)) := by ring
      _ = 0 := by rw [hca, hcc]; ring
  have ha1_0 : a1 = 0 := congrArg ZiMod.re habar0
  have ha2_0 : a2 = 0 := neg_eq_zero.mp (congrArg ZiMod.im habar0)
  have hc1_0 : c1 = 0 := congrArg ZiMod.re hcbar0
  have hc2_0 : c2 = 0 := neg_eq_zero.mp (congrArg ZiMod.im hcbar0)
  have ha0 : castZi (g.val 0 0) = 0 := ZiMod.ext ha1_0 ha2_0
  have hc0 : castZi (g.val 1 0) = 0 := ZiMod.ext hc1_0 hc2_0
  rw [ha0, hc0, zero_mul, mul_zero, sub_zero] at hdet_p
  have h10 : (1 : ZiMod p) ≠ 0 := by
    intro h0
    have hre := congrArg ZiMod.re h0
    simp only [ZiMod.one_re, ZiMod.zero_re] at hre
    exact one_ne_zero hre
  exact h10 hdet_p.symm

/-- **Lemma A.8 (`p ≥ 5` full generation)** (`Apoll19.tex:5310-5314`):
for every prime $p \ge 5$ and $m \ge 1$, $A_{72}(p^m) = \mathrm{SL}_2(\mathbb{Z}[i]/(p^m))$. -/
theorem lemma_A_4 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (p ^ m))) :
    inVarjuAk (p ^ m) 72 g := by
  classical
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let G := SpecialLinearGroup (Fin 2) (ZiMod (p ^ m))
  let : Fintype (ZiMod (p ^ m)) :=
    Fintype.ofEquiv (ZMod (p ^ m) × ZMod (p ^ m))
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun z ↦ (z.re, z.im)
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  let : Fintype G := Fintype.ofFinite G
  let good : Finset G := Finset.univ.filter (fun x ↦ IsUnit (x.val 1 0))
  let bad : Finset G := Finset.univ.filter (fun x ↦ ¬ IsUnit (x.val 1 0))
  have hsplit : good.card + bad.card = Fintype.card G := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [good, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      exact hx2 hx1
  let castZ : ZMod (p ^ m) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have hcast_unit : ∀ x : ZMod (p ^ m), castZ x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    have hndvd : ¬ p ∣ x.val := by
      intro hdiv
      apply hx
      have hx0 : (x.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x.val p).mpr hdiv
      simpa [castZ] using hx0
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right m
  let mkL : Fin 5 → G := fun t ↦
    ⟨!![1, 0; ((t : ℕ) : ZiMod (p ^ m)), 1], by simp [Matrix.det_fin_two]⟩
  let pairs := (Finset.univ : Finset (Fin 5 × G)).filter (fun p ↦ mkL p.1 * p.2 ∈ bad)
  have hpairs_eq : pairs.card = 5 * bad.card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hconst : ∀ t : Fin 5,
        (∑ x : G, if mkL t * x ∈ bad then 1 else 0) = bad.card := by
      intro t
      have heq : (∑ x : G, if mkL t * x ∈ bad then 1 else 0) =
          ∑ y : G, if y ∈ bad then 1 else 0 :=
        Fintype.sum_equiv (Equiv.mulLeft (mkL t)) _ _ (fun x ↦ rfl)
      rw [heq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpairs_le : pairs.card ≤ 2 * Fintype.card G := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    have hle_each : ∀ x : G, (∑ t : Fin 5, if mkL t * x ∈ bad then 1 else 0) ≤ 2 := by
      intro x
      have hsub : (Finset.univ.filter (fun t : Fin 5 ↦ mkL t * x ∈ bad)).card ≤
          (Finset.univ.filter (fun t : Fin 5 ↦
            ((t : ZMod p) * castZ (x.val 0 0).re + castZ (x.val 1 0).re) ^ 2 +
            ((t : ZMod p) * castZ (x.val 0 0).im + castZ (x.val 1 0).im) ^ 2 = 0)).card := by
        refine Finset.card_le_card fun t ht ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad] at ht ⊢
        by_contra hne
        apply ht
        refine ziMod_isUnit_of_norm_isUnit _ (hcast_unit _ ?_)
        have hre : ((mkL t * x).val 1 0).re =
            (t : ZMod (p ^ m)) * (x.val 0 0).re + (x.val 1 0).re := by
          have hmul_coe : ((mkL t * x : G) : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) =
              (mkL t : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) *
                (x : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) :=
            SpecialLinearGroup.coe_mul _ _
          rw [hmul_coe]
          simp [mkL, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.add_re, ZiMod.mul_re]
        have him : ((mkL t * x).val 1 0).im =
            (t : ZMod (p ^ m)) * (x.val 0 0).im + (x.val 1 0).im := by
          have hmul_coe : ((mkL t * x : G) : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) =
              (mkL t : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) *
                (x : Matrix (Fin 2) (Fin 2) (ZiMod (p ^ m))) :=
            SpecialLinearGroup.coe_mul _ _
          rw [hmul_coe]
          simp [mkL, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.add_im, ZiMod.mul_im]
        rw [hre, him]
        simpa [map_add, map_mul, map_pow, map_natCast] using hne
      have h2 := ziMod_norm_cast_ne_zero_of_sl2 hp hp5 hm x
      rw [← Finset.card_filter]
      exact hsub.trans h2
    calc (∑ x : G, ∑ t : Fin 5, if mkL t * x ∈ bad then 1 else 0)
        ≤ ∑ _x : G, 2 := Finset.sum_le_sum (fun x _ ↦ hle_each x)
      _ = 2 * Fintype.card G := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have hgood_maj : Fintype.card G < 2 * good.card := by omega
  let goodInv : Finset G := good.image (fun s ↦ g * s⁻¹)
  have hgoodInv_card : goodInv.card = good.card := by
    refine Finset.card_image_of_injective good ?_
    intro s1 s2 hs
    exact inv_injective (mul_left_cancel hs)
  have hnot_disj : ¬ Disjoint good goodInv := by
    intro hdisj
    have hle := Finset.card_le_univ (good ∪ goodInv)
    rw [Finset.card_union_of_disjoint hdisj, hgoodInv_card] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨s1, hs1, hs1_inv⟩
  rw [Finset.mem_image] at hs1_inv
  rcases hs1_inv with ⟨s2, hs2, hs2_eq⟩
  have hg_eq : g = s1 * s2 := by rw [← hs2_eq]; group
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
  rw [hg_eq, show (72 : ℕ) = 36 + 36 by norm_num]
  exact inVarjuAk_mul (lemma_A_4_unit_c_in_A36 hp hp5 m hm s1 hs1)
    (lemma_A_4_unit_c_in_A36 hp hp5 m hm s2 hs2)

end Papers.arxiv_1205_4416

