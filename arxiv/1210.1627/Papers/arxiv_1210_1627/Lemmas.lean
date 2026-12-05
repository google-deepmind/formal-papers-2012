module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fapeng Du and Yifeng Xue, "The perturbation of the group inverse under the stable perturbation
in a unital ring", arXiv:1210.1627v1 (2012-10-05), https://arxiv.org/abs/1210.1627v1. Original
paper copyright (c) 2012 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE
import TauCeti.Algebra.Ring.Units

/-!
# Preliminary Ring-Theoretic Lemmas and Stable Perturbations

Formalizes Section 2 of Du and Xue, "The perturbation of the group inverse under the stable
perturbation in a unital ring" (`arXiv:1210.1627v1`), together with $2 \times 2$ matrix
constructors and group-inverse helpers over an arbitrary unital associative ring $R$. All
declarations reside inside `namespace Papers.arxiv_1210_1627`.

1. **Jacobson's lemma and left-invertibility symmetry**: `Ring.isUnit_one_add_mul_comm_iff`,
   `Ring.ringInverse_one_add_mul`, `Ring.ringInverse_one_add_mul_left`,
   `Ring.mul_ringInverse_one_add_mul`, `Ring.ringInverse_one_add_mul_eq`, and
   `Ring.isLeftUnit_one_add_mul_of_isLeftUnit`.
2. **Group invertibility from $\{1, 2\}$-inverses and anti-diagonal $2 \times 2$ block matrices**:
   `Ring.isGroupInvertible_of_isSemigroupInverse_of_isUnit`,
   `Ring.drazinInverse_eq_of_isSemigroupInverse_of_isUnit`, `Matrix.twoByTwo`,
   `Matrix.isGroupInvertible_antiDiag`, `Matrix.drazinInverse_antiDiag`,
   `Matrix.isGroupInvertible_antiDiag_of_idem_comm`, and
   `Matrix.drazinInverse_antiDiag_of_idem_comm`.
3. **Peirce upper- and lower-triangular block group inverses**:
   `Ring.isGroupInvertible_peirceUpper_of_isGroupInvertible`, `Ring.drazinInverse_peirceUpper`,
   `Ring.isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceUpper`, and their lower-corner
   duals `Ring.isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceLower` and
   `Ring.drazinInverse_peirceLower`.
4. **Stable perturbations and six-way characterization**: `Ring.IsStablePerturbation` and
   `Ring.stablePerturbation_tfae`, with concrete witnesses on $M_2(\mathbb{Q})$.

## Main declarations

All declarations below live inside `namespace Papers.arxiv_1210_1627`.

- `Matrix.twoByTwo`, `Matrix.twoByTwo_mul`, `Matrix.isGroupInvertible_antiDiag`,
  `Matrix.drazinInverse_antiDiag`, `Matrix.drazinInverse_antiDiag_of_idem_comm`.
- `Ring.isUnit_one_add_mul_comm_iff`, `Ring.ringInverse_one_add_mul`,
  `Ring.ringInverse_one_add_mul_left`, `Ring.mul_ringInverse_one_add_mul`,
  `Ring.ringInverse_one_add_mul_eq`, `Ring.isLeftUnit_one_add_mul_of_isLeftUnit`.
- `Ring.isGroupInvertible_of_isSemigroupInverse_of_isUnit`,
  `Ring.drazinInverse_eq_of_isSemigroupInverse_of_isUnit`.
- `Ring.isGroupInvertible_peirceUpper_of_isGroupInvertible`, `Ring.drazinInverse_peirceUpper`,
  `Ring.isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceUpper`,
  `Ring.isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceLower`,
  `Ring.drazinInverse_peirceLower`.
- `Ring.IsStablePerturbation`, `Ring.stablePerturbation_tfae`.
- `Matrix.ratWitnessGroupInv`, `Matrix.ratWitnessPertStable`.

## Source correspondence

- Section 2:
  - Lemma 2.1: `Ring.isUnit_one_add_mul_comm_iff`, `Ring.ringInverse_one_add_mul`,
    `Ring.ringInverse_one_add_mul_left`, `Ring.mul_ringInverse_one_add_mul`,
    `Ring.ringInverse_one_add_mul_eq`.
  - Lemma 2.2: `Ring.exists_mul_one_add_mul_eq_one`,
    `Ring.isLeftUnit_one_add_mul_of_isLeftUnit`.
  - Lemma 2.3 (generalized without the unused $a \neq 0$ assumption):
    `Ring.isDrazinInverseOf_one_of_isSemigroupInverse`,
    `Ring.isGroupInvertible_of_isSemigroupInverse_of_isUnit`,
    `Ring.drazinInverse_eq_of_isSemigroupInverse_of_isUnit`.
  - Corollary 2.4: `Matrix.isGroupInvertible_antiDiag`, `Matrix.drazinInverse_antiDiag`,
    `Matrix.isGroupInvertible_antiDiag_of_idem_comm`,
    `Matrix.drazinInverse_antiDiag_of_idem_comm`.
  - Lemma 2.5 (generalized to any idempotent $p$ without $p \neq 0, 1$):
    `Ring.isGroupInvertible_peirceUpper_of_isGroupInvertible`, `Ring.drazinInverse_peirceUpper`,
    `Ring.isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceUpper`.
  - Definition 2.6: `Ring.IsStablePerturbation`,
    `Ring.isStablePerturbation_def`, `Ring.isStablePerturbation_iff`.
  - Proposition 2.7: `Ring.stablePerturbation_tfae` and its pairwise equivalence projections.
-/

@[expose] public section

namespace Papers.arxiv_1210_1627

namespace Matrix

section TwoByTwoAPI

/-- Construct a $2 \times 2$ matrix in `Matrix (Fin 2) (Fin 2) R` from its four entries. -/
def twoByTwo {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Definitional unfolding of `Matrix.twoByTwo`. -/
theorem twoByTwo_def {R : Type*} (a b c d : R) :
    twoByTwo a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := rfl

/-- The $(0, 0)$ entry of `twoByTwo a b c d` is `a`. -/
@[simp, grind =] theorem twoByTwo_apply_zero_zero {R : Type*} (a b c d : R) :
    twoByTwo a b c d 0 0 = a := rfl

/-- The $(0, 1)$ entry of `twoByTwo a b c d` is `b`. -/
@[simp, grind =] theorem twoByTwo_apply_zero_one {R : Type*} (a b c d : R) :
    twoByTwo a b c d 0 1 = b := rfl

/-- The $(1, 0)$ entry of `twoByTwo a b c d` is `c`. -/
@[simp, grind =] theorem twoByTwo_apply_one_zero {R : Type*} (a b c d : R) :
    twoByTwo a b c d 1 0 = c := rfl

/-- The $(1, 1)$ entry of `twoByTwo a b c d` is `d`. -/
@[simp, grind =] theorem twoByTwo_apply_one_one {R : Type*} (a b c d : R) :
    twoByTwo a b c d 1 1 = d := rfl

/-- Every $2 \times 2$ matrix equals `twoByTwo` of its four entries. -/
theorem eq_twoByTwo {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) :
    M = twoByTwo (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Injectivity characterization of `Matrix.twoByTwo`. -/
@[simp, grind =] theorem twoByTwo_inj {R : Type*} {a b c d a' b' c' d' : R} :
    twoByTwo a b c d = twoByTwo a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨fun h ↦ ⟨congrFun₂ h 0 0, congrFun₂ h 0 1, congrFun₂ h 1 0, congrFun₂ h 1 1⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- The zero $2 \times 2$ matrix as `twoByTwo 0 0 0 0`. -/
@[simp, grind =] theorem twoByTwo_zero {R : Type*} [Zero R] :
    twoByTwo (0 : R) 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The identity $2 \times 2$ matrix as `twoByTwo 1 0 0 1`. -/
@[simp, grind =] theorem twoByTwo_one {R : Type*} [Zero R] [One R] :
    twoByTwo (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Addition of `twoByTwo` matrices. -/
@[simp, grind =] theorem twoByTwo_add {R : Type*} [Add R] (a b c d a' b' c' d' : R) :
    twoByTwo a b c d + twoByTwo a' b' c' d' =
      twoByTwo (a + a') (b + b') (c + c') (d + d') := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Negation of a `twoByTwo` matrix. -/
@[simp, grind =] theorem twoByTwo_neg {R : Type*} [Neg R] (a b c d : R) :
    -twoByTwo a b c d = twoByTwo (-a) (-b) (-c) (-d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Subtraction of `twoByTwo` matrices. -/
@[simp, grind =] theorem twoByTwo_sub {R : Type*} [Sub R] (a b c d a' b' c' d' : R) :
    twoByTwo a b c d - twoByTwo a' b' c' d' =
      twoByTwo (a - a') (b - b') (c - c') (d - d') := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Multiplication of `twoByTwo` matrices over a noncommutative semiring. -/
@[simp, grind =] theorem twoByTwo_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (a b c d a' b' c' d' : R) :
    twoByTwo a b c d * twoByTwo a' b' c' d' =
      twoByTwo (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end TwoByTwoAPI

end Matrix

section GroupInverseHelpers

variable {R : Type*} [Ring R]

/-- A group-invertible element $a$ has `drazinInverse a` as its index-$1$ Drazin inverse. -/
theorem IsGroupInvertible.isDrazinInverseOf_one {a : R} (ha : IsGroupInvertible a) :
    IsDrazinInverseOf a (drazinInverse a) 1 := by
  rcases isGroupInvertible_iff.mp ha with ⟨x, hx⟩
  exact hx.eq_drazinInverse ▸ hx

/-- For group-invertible $a$, $a \cdot a^\# \cdot a = a$. -/
theorem IsGroupInvertible.mul_drazinInverse_mul {a : R} (ha : IsGroupInvertible a) :
    a * drazinInverse a * a = a :=
  ha.isInnerInverse_drazinInverse.eq

/-- For group-invertible $a$, $a \cdot a^\pi = 0$. -/
@[simp] theorem IsGroupInvertible.mul_drazinSpectralIdempotent {a : R}
    (ha : IsGroupInvertible a) : a * drazinSpectralIdempotent a = 0 := by
  rw [drazinSpectralIdempotent_def, mul_sub, mul_one, (commute_drazinInverse a).eq,
    ← mul_assoc, IsGroupInvertible.mul_drazinInverse_mul ha, sub_self]

/-- For group-invertible $a$, $a^\pi \cdot a = 0$. -/
@[simp] theorem IsGroupInvertible.drazinSpectralIdempotent_mul {a : R}
    (ha : IsGroupInvertible a) : drazinSpectralIdempotent a * a = 0 := by
  rw [← (commute_drazinSpectralIdempotent a).eq,
    IsGroupInvertible.mul_drazinSpectralIdempotent ha]

end GroupInverseHelpers

namespace Ring

section SpectralAndJacobson

variable {R : Type*} [Ring R]

/-- Alternate form of `drazinSpectralIdempotent`: $a^\pi = 1 - a^\# a$. -/
theorem drazinSpectralIdempotent_eq_one_sub_mul_left (a : R) :
    drazinSpectralIdempotent a = 1 - drazinInverse a * a := by
  rw [drazinSpectralIdempotent_def, (commute_drazinInverse a).eq]

/-- **Jacobson's unit symmetry**: $1 + a b$ is a unit in $R$ if and only if $1 + b a$ is a
unit in $R$. -/
theorem isUnit_one_add_mul_comm_iff (a b : R) : IsUnit (1 + a * b) ↔ IsUnit (1 + b * a) := by
  simpa only using TauCeti.isUnit_one_add_mul_comm (a := a) (b := b)

/-- Explicit inverse formula in Jacobson's lemma: if $1 + b a$ is a unit, then
$(1 + a b)^{-1} = 1 - a (1 + b a)^{-1} b$. -/
theorem ringInverse_one_add_mul {a b : R} (hb : IsUnit (1 + b * a)) :
    Ring.inverse (1 + a * b) = 1 - a * Ring.inverse (1 + b * a) * b := by
  have ha : IsUnit (1 + a * b) := (isUnit_one_add_mul_comm_iff a b).mpr hb
  have hmul : (1 + a * b) * (1 - a * Ring.inverse (1 + b * a) * b) = 1 := by
    calc (1 + a * b) * (1 - a * Ring.inverse (1 + b * a) * b)
        = 1 + a * b - (a + a * (b * a)) * Ring.inverse (1 + b * a) * b := by noncomm_ring
      _ = 1 + a * b - a * ((1 + b * a) * Ring.inverse (1 + b * a)) * b := by noncomm_ring
      _ = 1 + a * b - a * 1 * b := by rw [Ring.mul_inverse_cancel _ hb]
      _ = 1 := by noncomm_ring
  calc Ring.inverse (1 + a * b)
      = Ring.inverse (1 + a * b) * ((1 + a * b) * (1 - a * Ring.inverse (1 + b * a) * b)) := by
        rw [hmul, mul_one]
    _ = (Ring.inverse (1 + a * b) * (1 + a * b)) * (1 - a * Ring.inverse (1 + b * a) * b) := by
        simp only [mul_assoc]
    _ = 1 - a * Ring.inverse (1 + b * a) * b := by
        rw [Ring.inverse_mul_cancel _ ha, one_mul]

/-- Shift identity $(1 + a b)^{-1} a = a (1 + b a)^{-1}$ whenever $1 + b a$ is a unit. -/
theorem ringInverse_one_add_mul_left {a b : R} (hb : IsUnit (1 + b * a)) :
    Ring.inverse (1 + a * b) * a = a * Ring.inverse (1 + b * a) := by
  have ha : IsUnit (1 + a * b) := (isUnit_one_add_mul_comm_iff a b).mpr hb
  calc Ring.inverse (1 + a * b) * a
      = Ring.inverse (1 + a * b) * (a * (1 + b * a)) * Ring.inverse (1 + b * a) := by
        rw [mul_assoc (Ring.inverse (1 + a * b)), mul_assoc a, Ring.mul_inverse_cancel _ hb,
          mul_one]
    _ = Ring.inverse (1 + a * b) * ((1 + a * b) * a) * Ring.inverse (1 + b * a) := by
        have h : a * (1 + b * a) = (1 + a * b) * a := by noncomm_ring
        rw [h]
    _ = (Ring.inverse (1 + a * b) * (1 + a * b)) * a * Ring.inverse (1 + b * a) := by
        simp only [mul_assoc]
    _ = a * Ring.inverse (1 + b * a) := by rw [Ring.inverse_mul_cancel _ ha, one_mul]

/-- Shift identity $b (1 + a b)^{-1} = (1 + b a)^{-1} b$ whenever $1 + b a$ is a unit. -/
theorem mul_ringInverse_one_add_mul {a b : R} (hb : IsUnit (1 + b * a)) :
    b * Ring.inverse (1 + a * b) = Ring.inverse (1 + b * a) * b :=
  (ringInverse_one_add_mul_left ((isUnit_one_add_mul_comm_iff a b).mpr hb)).symm

/-- Bundled form of Jacobson's lemma: $1 + a b$ is a unit iff $1 + b a$ is a unit, with
$(1 + a b)^{-1} = 1 - a (1 + b a)^{-1} b$, $(1 + a b)^{-1} a = a (1 + b a)^{-1}$, and
$b (1 + a b)^{-1} = (1 + b a)^{-1} b$. -/
theorem ringInverse_one_add_mul_eq {a b : R} (hb : IsUnit (1 + b * a)) :
    IsUnit (1 + a * b) ∧
      Ring.inverse (1 + a * b) = 1 - a * Ring.inverse (1 + b * a) * b ∧
      Ring.inverse (1 + a * b) * a = a * Ring.inverse (1 + b * a) ∧
      b * Ring.inverse (1 + a * b) = Ring.inverse (1 + b * a) * b :=
  ⟨(isUnit_one_add_mul_comm_iff a b).mpr hb, ringInverse_one_add_mul hb,
    ringInverse_one_add_mul_left hb, mul_ringInverse_one_add_mul hb⟩

/-- Explicit left inverse of $1 + b a$: if $c (1 + a b) = 1$, then $(1 - b c a)(1 + b a) = 1$. -/
theorem exists_mul_one_add_mul_eq_one {a b c : R} (hc : c * (1 + a * b) = 1) :
    (1 - b * c * a) * (1 + b * a) = 1 := by
  calc (1 - b * c * a) * (1 + b * a)
      = 1 + b * a - b * (c * (1 + a * b)) * a := by noncomm_ring
    _ = 1 + b * a - b * 1 * a := by rw [hc]
    _ = 1 := by noncomm_ring

/-- Symmetry of left-invertibility: if $1 + a b$ is left-invertible, then so is $1 + b a$. -/
theorem isLeftUnit_one_add_mul_of_isLeftUnit {a b : R} (h : ∃ c : R, c * (1 + a * b) = 1) :
    ∃ d : R, d * (1 + b * a) = 1 :=
  let ⟨c, hc⟩ := h; ⟨1 - b * c * a, exists_mul_one_add_mul_eq_one hc⟩

end SpectralAndJacobson

section GroupInverseFromSemigroupInverse

variable {R : Type*} [Ring R]

/-- If $a^+$ is a $\{1, 2\}$-inverse of $a$ and $s = a^+ a + a a^+ - 1$ is a unit, then
$a^+ s^{-1} + (1 - a^+ a) s^{-1} a^+ s^{-1}$ is an index-$1$ Drazin (group) inverse of $a$. -/
theorem isDrazinInverseOf_one_of_isSemigroupInverse {a aPlus : R}
    (haPlus : IsSemigroupInverse a aPlus) (hs : IsUnit (aPlus * a + a * aPlus - 1)) :
    let sInv := Ring.inverse (aPlus * a + a * aPlus - 1)
    IsDrazinInverseOf a (aPlus * sInv + (1 - aPlus * a) * sInv * aPlus * sInv) 1 := by
  set p := aPlus * a
  set q := a * aPlus
  set s := p + q - 1
  set sInv := Ring.inverse s
  have h1 : a * aPlus * a = a := haPlus.isInnerInverse_left.eq
  have h2 : aPlus * a * aPlus = aPlus := haPlus.isInnerInverse_right.eq
  have hp : p * p = p := haPlus.isInnerInverse_left.isIdempotentElem_mul_left.eq
  have hpa : p * aPlus = aPlus := by simp only [p, h2]
  have hap : a * p = a := by simp only [p, ← mul_assoc, h1]
  have hps : p * s = p * q := by
    calc p * (p + q - 1) = p * p + p * q - p := by noncomm_ring
      _ = p * q := by rw [hp, add_sub_cancel_left]
  have hsq : s * q = p * q := by
    have hq : q * q = q := haPlus.isInnerInverse_left.isIdempotentElem_mul_right.eq
    calc (p + q - 1) * q = p * q + q * q - q := by noncomm_ring
      _ = p * q := by rw [hq, add_sub_cancel_right]
  have hsinv_p : sInv * p = q * sInv := by
    calc sInv * p = sInv * (p * s) * sInv := by
          rw [mul_assoc sInv, mul_assoc p, Ring.mul_inverse_cancel _ hs, mul_one]
      _ = sInv * (s * q) * sInv := by rw [hps, hsq]
      _ = (sInv * s) * q * sInv := by simp only [mul_assoc]
      _ = q * sInv := by rw [Ring.inverse_mul_cancel _ hs, one_mul]
  have hsa : s * a = aPlus * (a * a) := by
    calc (p + q - 1) * a = aPlus * a * a + a * aPlus * a - a := by simp only [p, q]; noncomm_ring
      _ = aPlus * (a * a) := by rw [h1, add_sub_cancel_right, mul_assoc]
  set y := aPlus * sInv
  have hyp : y * p = y := by
    calc aPlus * sInv * p = aPlus * (q * sInv) := by rw [mul_assoc, hsinv_p]
      _ = (aPlus * a * aPlus) * sInv := by simp only [q, mul_assoc]
      _ = y := by rw [h2]
  have hpy : p * y = y := by simp only [y, ← mul_assoc, hpa]
  have hpay : p * a * y = p := by
    calc p * a * (aPlus * sInv) = (p * q) * sInv := by simp only [p, q, mul_assoc]
      _ = (p * s) * sInv := by rw [hps]
      _ = p := by rw [mul_assoc, Ring.mul_inverse_cancel _ hs, mul_one]
  have hypa : y * (p * a) = p := by
    calc aPlus * sInv * (aPlus * a * a) = aPlus * (sInv * (aPlus * (a * a))) := by
          simp only [mul_assoc]
      _ = aPlus * (sInv * (s * a)) := by rw [← hsa]
      _ = aPlus * ((sInv * s) * a) := by simp only [mul_assoc]
      _ = p := by rw [Ring.inverse_mul_cancel _ hs, one_mul]
  have hxy_eq : (1 - p) * sInv * aPlus * sInv = (1 - p) * a * (y * y) := by
    calc (1 - p) * sInv * aPlus * sInv
        = (1 - p) * (sInv * (p * aPlus)) * sInv := by rw [hpa]; simp only [mul_assoc]
      _ = (1 - p) * ((sInv * p) * aPlus) * sInv := by simp only [mul_assoc]
      _ = (1 - p) * (q * sInv) * aPlus * sInv := by rw [hsinv_p]; simp only [mul_assoc]
      _ = (1 - p) * a * (y * y) := by simp only [q, y, mul_assoc]
  set a1 := p * a
  set a2 := (1 - p) * a
  have ha12 : a = a1 + a2 := by simp only [a1, a2]; noncomm_ring
  have ha_1p : a * (1 - p) = 0 := by rw [mul_sub, mul_one, hap, sub_self]
  have ha1_a2 : a1 * a2 = 0 := by
    calc (p * a) * ((1 - p) * a) = p * (a * (1 - p)) * a := by simp only [mul_assoc]
      _ = 0 := by rw [ha_1p, mul_zero, zero_mul]
  have hy_a2 : y * a2 = 0 := by
    calc y * ((1 - p) * a) = (y * p) * ((1 - p) * a) := by rw [hyp]
      _ = y * (p * (1 - p)) * a := by simp only [mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, hp, sub_self, mul_zero, zero_mul]
  have ha2_sq : a2 * a2 = 0 := by
    calc ((1 - p) * a) * ((1 - p) * a) = (1 - p) * (a * (1 - p)) * a := by simp only [mul_assoc]
      _ = 0 := by rw [ha_1p, mul_zero, zero_mul]
  have ha2_p : a2 * p = a2 := by simp only [a2, mul_assoc, hap]
  have hp_a2 : p * a2 = 0 := by
    calc p * ((1 - p) * a) = (p - p * p) * a := by noncomm_ring
      _ = 0 := by rw [hp, sub_self, zero_mul]
  set x := y + a2 * (y * y)
  have hax : a * x = p + a2 * y := by
    calc a * x = (a1 + a2) * (y + a2 * (y * y)) := by rw [ha12]
      _ = a1 * y + (a1 * a2) * (y * y) + a2 * y + (a2 * a2) * (y * y) := by noncomm_ring
      _ = p + a2 * y := by rw [hpay, ha1_a2, ha2_sq]; noncomm_ring
  have hxa : x * a = p + a2 * y := by
    calc x * a = (y + a2 * (y * y)) * (a1 + a2) := by rw [ha12]
      _ = y * a1 + y * a2 + a2 * y * (y * a1) + a2 * y * (y * a2) := by noncomm_ring
      _ = p + a2 * y := by rw [hypa, mul_assoc a2 y p, hyp, hy_a2]; noncomm_ring
  have hcomm : Commute a x := hax.trans hxa.symm
  have hxax : x * a * x = x := by
    calc x * a * x = (p + a2 * y) * (y + a2 * (y * y)) := by rw [hxa]
      _ = p * y + p * a2 * (y * y) + a2 * y * y + a2 * (y * a2) * (y * y) := by noncomm_ring
      _ = y + a2 * (y * y) := by rw [hpy, hp_a2, hy_a2]; noncomm_ring
  have haxa : a * x * a = a := by
    calc a * x * a = (p + a2 * y) * (a1 + a2) := by rw [hax, ← ha12]
      _ = p * (p * a) + p * a2 + a2 * (y * a1) + a2 * (y * a2) := by noncomm_ring
      _ = a1 + a2 := by rw [← mul_assoc p p a, hp, hp_a2, hypa, ha2_p, hy_a2]; noncomm_ring
      _ = a := ha12.symm
  change IsDrazinInverseOf a (aPlus * sInv + (1 - p) * sInv * aPlus * sInv) 1
  rw [hxy_eq, isDrazinInverseOf_iff, pow_one]
  exact ⟨hcomm, hxax, haxa⟩

/-- If $a^+$ is a $\{1, 2\}$-inverse of $a$ and $a^+ a + a a^+ - 1$ is a unit, then $a$ is
group invertible. -/
theorem isGroupInvertible_of_isSemigroupInverse_of_isUnit {a aPlus : R}
    (haPlus : IsSemigroupInverse a aPlus) (hs : IsUnit (aPlus * a + a * aPlus - 1)) :
    IsGroupInvertible a :=
  ⟨_, isDrazinInverseOf_one_of_isSemigroupInverse haPlus hs⟩

/-- Explicit group inverse formula when $a^+$ is a $\{1, 2\}$-inverse of $a$ and
$s = a^+ a + a a^+ - 1$ is a unit: $a^\# = a^+ s^{-1} + (1 - a^+ a) s^{-1} a^+ s^{-1}$. -/
theorem drazinInverse_eq_of_isSemigroupInverse_of_isUnit {a aPlus : R}
    (haPlus : IsSemigroupInverse a aPlus) (hs : IsUnit (aPlus * a + a * aPlus - 1)) :
    let sInv := Ring.inverse (aPlus * a + a * aPlus - 1)
    drazinInverse a = aPlus * sInv + (1 - aPlus * a) * sInv * aPlus * sInv :=
  (isDrazinInverseOf_one_of_isSemigroupInverse haPlus hs).eq_drazinInverse.symm

end GroupInverseFromSemigroupInverse

end Ring

namespace Matrix

section AntiDiagCorollary

variable {R : Type*} [Ring R]

private lemma isSemigroupInverse_antiDiag {b c : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c) :
    IsSemigroupInverse (twoByTwo 0 b c 0) (twoByTwo 0 (drazinInverse c) (drazinInverse b) 0) := by
  rw [isSemigroupInverse_iff]
  refine ⟨?_, ?_⟩
  · simp only [twoByTwo_mul, zero_mul, add_zero, mul_zero, zero_add]
    rw [IsGroupInvertible.mul_drazinInverse_mul hb, IsGroupInvertible.mul_drazinInverse_mul hc]
  · simp only [twoByTwo_mul, zero_mul, add_zero, mul_zero, zero_add]
    rw [drazinInverse_mul_self, drazinInverse_mul_self]

private lemma twoByTwo_diag_unit {k : R} (hk : IsUnit k) :
    IsUnit (twoByTwo k 0 0 k) ∧
      Ring.inverse (twoByTwo k 0 0 k) = twoByTwo (Ring.inverse k) 0 0 (Ring.inverse k) := by
  have h1 : twoByTwo k 0 0 k * twoByTwo (Ring.inverse k) 0 0 (Ring.inverse k) = 1 := by
    simp only [twoByTwo_mul, mul_zero, add_zero, zero_mul, zero_add, Ring.mul_inverse_cancel _ hk,
      twoByTwo_one]
  have h2 : twoByTwo (Ring.inverse k) 0 0 (Ring.inverse k) * twoByTwo k 0 0 k = 1 := by
    simp only [twoByTwo_mul, mul_zero, add_zero, zero_mul, zero_add, Ring.inverse_mul_cancel _ hk,
      twoByTwo_one]
  have hu : IsUnit (twoByTwo k 0 0 k) :=
    ⟨⟨twoByTwo k 0 0 k, twoByTwo (Ring.inverse k) 0 0 (Ring.inverse k), h1, h2⟩, rfl⟩
  refine ⟨hu, ?_⟩
  calc Ring.inverse (twoByTwo k 0 0 k)
      = Ring.inverse (twoByTwo k 0 0 k) *
          (twoByTwo k 0 0 k * twoByTwo (Ring.inverse k) 0 0 (Ring.inverse k)) := by
        rw [h1, mul_one]
    _ = twoByTwo (Ring.inverse k) 0 0 (Ring.inverse k) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- Group-inverse existence for the anti-diagonal $2 \times 2$ matrix
$\begin{bmatrix} 0 & b \\ c & 0 \end{bmatrix}$ when $b^\#, c^\#$ exist and
$k = b^\# b + c^\# c - 1$ is invertible. -/
theorem isGroupInvertible_antiDiag {b c : R} (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1)) :
    IsGroupInvertible (twoByTwo 0 b c 0) := by
  set a := twoByTwo 0 b c 0
  set aPlus := twoByTwo 0 (drazinInverse c) (drazinInverse b) 0
  have haPlus := isSemigroupInverse_antiDiag hb hc
  have hs_eq : aPlus * a + a * aPlus - 1 =
      twoByTwo (drazinInverse b * b + drazinInverse c * c - 1) 0 0
        (drazinInverse b * b + drazinInverse c * c - 1) := by
    simp only [a, aPlus, twoByTwo_mul, ← twoByTwo_one, twoByTwo_add, twoByTwo_sub, zero_mul,
      mul_zero, add_zero, zero_add, sub_zero]
    rw [(commute_drazinInverse b).eq, (commute_drazinInverse c).eq,
      add_comm (drazinInverse c * c) (drazinInverse b * b)]
  have hs : IsUnit (aPlus * a + a * aPlus - 1) := hs_eq ▸ (twoByTwo_diag_unit hk).1
  exact Ring.isGroupInvertible_of_isSemigroupInverse_of_isUnit haPlus hs

/-- Explicit group inverse formula for $\begin{bmatrix} 0 & b \\ c & 0 \end{bmatrix}$:
$\begin{bmatrix} 0 & b \\ c & 0 \end{bmatrix}^\# =
\begin{bmatrix} 0 & k^{-1} c^\# k^{-1} \\ k^{-1} b^\# k^{-1} & 0 \end{bmatrix}$
with $k = b^\# b + c^\# c - 1$. -/
theorem drazinInverse_antiDiag {b c : R} (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1)) :
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    drazinInverse (twoByTwo 0 b c 0) = twoByTwo 0 (kInv * drazinInverse c * kInv)
      (kInv * drazinInverse b * kInv) 0 := by
  set k := drazinInverse b * b + drazinInverse c * c - 1
  set kInv := Ring.inverse k
  set a := twoByTwo 0 b c 0
  set aPlus := twoByTwo 0 (drazinInverse c) (drazinInverse b) 0
  have haPlus := isSemigroupInverse_antiDiag hb hc
  have hs_eq : aPlus * a + a * aPlus - 1 = twoByTwo k 0 0 k := by
    simp only [a, aPlus, k, twoByTwo_mul, ← twoByTwo_one, twoByTwo_add, twoByTwo_sub, zero_mul,
      mul_zero, add_zero, zero_add, sub_zero]
    rw [(commute_drazinInverse b).eq, (commute_drazinInverse c).eq,
      add_comm (drazinInverse c * c) (drazinInverse b * b)]
  have hs : IsUnit (aPlus * a + a * aPlus - 1) := hs_eq ▸ (twoByTwo_diag_unit hk).1
  have hsInv : Ring.inverse (aPlus * a + a * aPlus - 1) = twoByTwo kInv 0 0 kInv := by
    rw [hs_eq]; exact (twoByTwo_diag_unit hk).2
  have hk_mul_c : k * drazinInverse c = drazinInverse b * b * drazinInverse c := by
    calc (drazinInverse b * b + drazinInverse c * c - 1) * drazinInverse c
        = drazinInverse b * b * drazinInverse c + drazinInverse c * c * drazinInverse c -
            drazinInverse c := by noncomm_ring
      _ = drazinInverse b * b * drazinInverse c := by
          rw [drazinInverse_mul_self, add_sub_cancel_right]
  have hk_mul_one_sub_c : k * (1 - drazinInverse c * c) =
      (1 - drazinInverse b * b) * k := by
    have hp : IsIdempotentElem (drazinInverse b * b) :=
      hb.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left
    have hq : IsIdempotentElem (drazinInverse c * c) :=
      hc.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left
    calc (drazinInverse b * b + drazinInverse c * c - 1) * (1 - drazinInverse c * c)
        = drazinInverse b * b - drazinInverse b * b * (drazinInverse c * c) +
            drazinInverse c * c - drazinInverse c * c * (drazinInverse c * c) -
            1 + drazinInverse c * c := by noncomm_ring
      _ = drazinInverse b * b - drazinInverse b * b * (drazinInverse c * c) - 1 +
            drazinInverse c * c := by rw [hq.eq]; noncomm_ring
      _ = (1 - drazinInverse b * b) * (drazinInverse b * b + drazinInverse c * c - 1) := by
          calc drazinInverse b * b - drazinInverse b * b * (drazinInverse c * c) - 1 +
                drazinInverse c * c
              = drazinInverse b * b + drazinInverse c * c - 1 -
                  (drazinInverse b * b * (drazinInverse b * b) +
                    drazinInverse b * b * (drazinInverse c * c) - drazinInverse b * b) := by
                  rw [hp.eq]; noncomm_ring
            _ = (1 - drazinInverse b * b) * (drazinInverse b * b + drazinInverse c * c - 1) := by
                  noncomm_ring
  have h12 : drazinInverse c * kInv + (1 - drazinInverse c * c) * kInv * drazinInverse c * kInv =
      kInv * drazinInverse c * kInv := by
    have hmid : k * (drazinInverse c * kInv + (1 - drazinInverse c * c) * kInv * drazinInverse c *
        kInv) = drazinInverse c * kInv := by
      calc k * (drazinInverse c * kInv + (1 - drazinInverse c * c) * kInv * drazinInverse c * kInv)
          = (k * drazinInverse c) * kInv +
              (k * (1 - drazinInverse c * c)) * kInv * drazinInverse c * kInv := by noncomm_ring
        _ = drazinInverse b * b * drazinInverse c * kInv +
              (1 - drazinInverse b * b) * (k * kInv) * drazinInverse c * kInv := by
            rw [hk_mul_c, hk_mul_one_sub_c]; simp only [mul_assoc]
        _ = drazinInverse c * kInv := by rw [Ring.mul_inverse_cancel _ hk]; noncomm_ring
    calc drazinInverse c * kInv + (1 - drazinInverse c * c) * kInv * drazinInverse c * kInv
        = (kInv * k) * (drazinInverse c * kInv +
            (1 - drazinInverse c * c) * kInv * drazinInverse c * kInv) := by
          rw [Ring.inverse_mul_cancel _ hk, one_mul]
      _ = kInv * drazinInverse c * kInv := by rw [mul_assoc kInv k _, hmid, mul_assoc]
  have h21 : drazinInverse b * kInv + (1 - drazinInverse b * b) * kInv * drazinInverse b * kInv =
      kInv * drazinInverse b * kInv := by
    have hk_mul_b : k * drazinInverse b = drazinInverse c * c * drazinInverse b := by
      calc (drazinInverse b * b + drazinInverse c * c - 1) * drazinInverse b
          = drazinInverse b * b * drazinInverse b + drazinInverse c * c * drazinInverse b -
              drazinInverse b := by noncomm_ring
        _ = drazinInverse c * c * drazinInverse b := by
            rw [drazinInverse_mul_self]; noncomm_ring
    have hk_mul_one_sub_b : k * (1 - drazinInverse b * b) =
        (1 - drazinInverse c * c) * k := by
      have hp : IsIdempotentElem (drazinInverse b * b) :=
        hb.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left
      have hq : IsIdempotentElem (drazinInverse c * c) :=
        hc.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left
      calc (drazinInverse b * b + drazinInverse c * c - 1) * (1 - drazinInverse b * b)
          = drazinInverse b * b - drazinInverse b * b * (drazinInverse b * b) +
              drazinInverse c * c - drazinInverse c * c * (drazinInverse b * b) -
              1 + drazinInverse b * b := by noncomm_ring
        _ = drazinInverse c * c - drazinInverse c * c * (drazinInverse b * b) - 1 +
              drazinInverse b * b := by rw [hp.eq]; noncomm_ring
        _ = (1 - drazinInverse c * c) * (drazinInverse b * b + drazinInverse c * c - 1) := by
            calc drazinInverse c * c - drazinInverse c * c * (drazinInverse b * b) - 1 +
                  drazinInverse b * b
                = drazinInverse b * b + drazinInverse c * c - 1 -
                    (drazinInverse c * c * (drazinInverse b * b) +
                      drazinInverse c * c * (drazinInverse c * c) - drazinInverse c * c) := by
                    rw [hq.eq]; noncomm_ring
              _ = (1 - drazinInverse c * c) *
                    (drazinInverse b * b + drazinInverse c * c - 1) := by noncomm_ring
    have hmid : k * (drazinInverse b * kInv + (1 - drazinInverse b * b) * kInv * drazinInverse b *
        kInv) = drazinInverse b * kInv := by
      calc k * (drazinInverse b * kInv + (1 - drazinInverse b * b) * kInv * drazinInverse b * kInv)
          = (k * drazinInverse b) * kInv +
              (k * (1 - drazinInverse b * b)) * kInv * drazinInverse b * kInv := by noncomm_ring
        _ = drazinInverse c * c * drazinInverse b * kInv +
              (1 - drazinInverse c * c) * (k * kInv) * drazinInverse b * kInv := by
            rw [hk_mul_b, hk_mul_one_sub_b]; simp only [mul_assoc]
        _ = drazinInverse b * kInv := by rw [Ring.mul_inverse_cancel _ hk]; noncomm_ring
    calc drazinInverse b * kInv + (1 - drazinInverse b * b) * kInv * drazinInverse b * kInv
        = (kInv * k) * (drazinInverse b * kInv +
            (1 - drazinInverse b * b) * kInv * drazinInverse b * kInv) := by
          rw [Ring.inverse_mul_cancel _ hk, one_mul]
      _ = kInv * drazinInverse b * kInv := by rw [mul_assoc kInv k _, hmid, mul_assoc]
  rw [Ring.drazinInverse_eq_of_isSemigroupInverse_of_isUnit haPlus hs, hsInv]
  simp only [← twoByTwo_one, twoByTwo_mul, twoByTwo_sub, twoByTwo_add,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, h12, h21]

/-- When $b^\# b c^\# c = b^\# b$ and $c^\# c b^\# b = c^\# c$, $(b^\# b + c^\# c - 1)^2 = 1$,
so $k$ is automatically invertible and $\begin{bmatrix} 0 & b \\ c & 0 \end{bmatrix}$ is group
invertible. -/
theorem isGroupInvertible_antiDiag_of_idem_comm {b c : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hbc : drazinInverse b * b * (drazinInverse c * c) = drazinInverse b * b)
    (hcb : drazinInverse c * c * (drazinInverse b * b) = drazinInverse c * c) :
    IsGroupInvertible (twoByTwo 0 b c 0) := by
  set k := drazinInverse b * b + drazinInverse c * c - 1
  have hp : IsIdempotentElem (drazinInverse b * b) :=
    hb.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left
  have hq : IsIdempotentElem (drazinInverse c * c) :=
    hc.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left
  have hk_sq : k * k = 1 := by
    calc (drazinInverse b * b + drazinInverse c * c - 1) *
            (drazinInverse b * b + drazinInverse c * c - 1)
        = (drazinInverse b * b) * (drazinInverse b * b) +
            (drazinInverse b * b) * (drazinInverse c * c) - drazinInverse b * b +
            (drazinInverse c * c) * (drazinInverse b * b) +
            (drazinInverse c * c) * (drazinInverse c * c) - drazinInverse c * c -
            drazinInverse b * b - drazinInverse c * c + 1 := by noncomm_ring
      _ = 1 := by rw [hp.eq, hq.eq, hbc, hcb]; noncomm_ring
  exact isGroupInvertible_antiDiag hb hc ⟨⟨k, k, hk_sq, hk_sq⟩, rfl⟩

/-- Specialization of `drazinInverse_antiDiag` when $b^\# b c^\# c = b^\# b$ and
$c^\# c b^\# b = c^\# c$:
$\begin{bmatrix} 0 & b \\ c & 0 \end{bmatrix}^\# =
\begin{bmatrix} 0 & b^\# b c^\# \\ c^\# c b^\# & 0 \end{bmatrix}$. -/
theorem drazinInverse_antiDiag_of_idem_comm {b c : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hbc : drazinInverse b * b * (drazinInverse c * c) = drazinInverse b * b)
    (hcb : drazinInverse c * c * (drazinInverse b * b) = drazinInverse c * c) :
    drazinInverse (twoByTwo 0 b c 0) =
      twoByTwo 0 (drazinInverse b * b * drazinInverse c)
        (drazinInverse c * c * drazinInverse b) 0 := by
  set k := drazinInverse b * b + drazinInverse c * c - 1
  have hp : IsIdempotentElem (drazinInverse b * b) :=
    hb.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left
  have hq : IsIdempotentElem (drazinInverse c * c) :=
    hc.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left
  have hk_sq : k * k = 1 := by
    calc (drazinInverse b * b + drazinInverse c * c - 1) *
            (drazinInverse b * b + drazinInverse c * c - 1)
        = (drazinInverse b * b) * (drazinInverse b * b) +
            (drazinInverse b * b) * (drazinInverse c * c) - drazinInverse b * b +
            (drazinInverse c * c) * (drazinInverse b * b) +
            (drazinInverse c * c) * (drazinInverse c * c) - drazinInverse c * c -
            drazinInverse b * b - drazinInverse c * c + 1 := by noncomm_ring
      _ = 1 := by rw [hp.eq, hq.eq, hbc, hcb]; noncomm_ring
  have hk : IsUnit k := ⟨⟨k, k, hk_sq, hk_sq⟩, rfl⟩
  have hkInv : Ring.inverse k = k := by
    calc Ring.inverse k = Ring.inverse k * (k * k) := by rw [hk_sq, mul_one]
      _ = k := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hk, one_mul]
  have hc_self : drazinInverse c * (drazinInverse c * c) = drazinInverse c := by
    rw [← (commute_drazinInverse c).eq, ← mul_assoc, drazinInverse_mul_self]
  have hb_self : drazinInverse b * (drazinInverse b * b) = drazinInverse b := by
    rw [← (commute_drazinInverse b).eq, ← mul_assoc, drazinInverse_mul_self]
  have h12 : k * drazinInverse c * k = drazinInverse b * b * drazinInverse c := by
    have hck : drazinInverse c * k = drazinInverse c * (drazinInverse b * b) := by
      calc drazinInverse c * (drazinInverse b * b + drazinInverse c * c - 1)
          = drazinInverse c * (drazinInverse b * b) + drazinInverse c * (drazinInverse c * c) -
              drazinInverse c := by noncomm_ring
        _ = drazinInverse c * (drazinInverse b * b) := by rw [hc_self, add_sub_cancel_right]
    have hkc : k * drazinInverse c = drazinInverse b * b * drazinInverse c := by
      calc (drazinInverse b * b + drazinInverse c * c - 1) * drazinInverse c
          = drazinInverse b * b * drazinInverse c + drazinInverse c * c * drazinInverse c -
              drazinInverse c := by noncomm_ring
        _ = drazinInverse b * b * drazinInverse c := by
            rw [drazinInverse_mul_self, add_sub_cancel_right]
    have hcb_c : drazinInverse c * (drazinInverse b * b) = drazinInverse c := by
      calc drazinInverse c * (drazinInverse b * b)
          = (drazinInverse c * (drazinInverse c * c)) * (drazinInverse b * b) := by rw [hc_self]
        _ = drazinInverse c * ((drazinInverse c * c) * (drazinInverse b * b)) := by
            simp only [mul_assoc]
        _ = drazinInverse c := by rw [hcb, hc_self]
    rw [hkc, mul_assoc, hck, hcb_c]
  have h21 : k * drazinInverse b * k = drazinInverse c * c * drazinInverse b := by
    have hbk : drazinInverse b * k = drazinInverse b * (drazinInverse c * c) := by
      calc drazinInverse b * (drazinInverse b * b + drazinInverse c * c - 1)
          = drazinInverse b * (drazinInverse b * b) + drazinInverse b * (drazinInverse c * c) -
              drazinInverse b := by noncomm_ring
        _ = drazinInverse b * (drazinInverse c * c) := by rw [hb_self]; noncomm_ring
    have hkb : k * drazinInverse b = drazinInverse c * c * drazinInverse b := by
      calc (drazinInverse b * b + drazinInverse c * c - 1) * drazinInverse b
          = drazinInverse b * b * drazinInverse b + drazinInverse c * c * drazinInverse b -
              drazinInverse b := by noncomm_ring
        _ = drazinInverse c * c * drazinInverse b := by rw [drazinInverse_mul_self]; noncomm_ring
    have hbc_b : drazinInverse b * (drazinInverse c * c) = drazinInverse b := by
      calc drazinInverse b * (drazinInverse c * c)
          = (drazinInverse b * (drazinInverse b * b)) * (drazinInverse c * c) := by rw [hb_self]
        _ = drazinInverse b * ((drazinInverse b * b) * (drazinInverse c * c)) := by
            simp only [mul_assoc]
        _ = drazinInverse b := by rw [hbc, hb_self]
    rw [hkb, mul_assoc, hbk, hbc_b]
  rw [drazinInverse_antiDiag hb hc hk, hkInv, h12, h21]

end AntiDiagCorollary

end Matrix

namespace Ring

section PeirceBlockGroupInverse

variable {R : Type*} [Ring R]

/-- For an idempotent $p$, the Drazin inverse $(p a p)^\#$ satisfies
$p (p a p)^\# = (p a p)^\#$ and $(p a p)^\# p = (p a p)^\#$. -/
theorem mul_drazinInverse_corner_eq {a p : R} (hp : IsIdempotentElem p) :
    p * drazinInverse (p * a * p) = drazinInverse (p * a * p) ∧
      drazinInverse (p * a * p) * p = drazinInverse (p * a * p) := by
  set y := drazinInverse (p * a * p)
  have hcomm : (p * a * p) * y = y * (p * a * p) := (commute_drazinInverse (p * a * p)).eq
  have hy_l : p * y = y := by
    calc p * y = p * ((y * (p * a * p)) * y) := by rw [drazinInverse_mul_self]
      _ = p * (((p * a * p) * y) * y) := by rw [← hcomm]
      _ = (((p * p) * a * p) * y) * y := by simp only [mul_assoc]
      _ = ((p * a * p) * y) * y := by rw [hp.eq]
      _ = y := by rw [hcomm, drazinInverse_mul_self]
  have hy_r : y * p = y := by
    calc y * p = (y * (p * a * p) * y) * p := by rw [drazinInverse_mul_self]
      _ = (y * (y * (p * a * p))) * p := by rw [mul_assoc y (p * a * p) y, hcomm]
      _ = y * y * (p * a * (p * p)) := by simp only [mul_assoc]
      _ = y * y * (p * a * p) := by rw [hp.eq]
      _ = y * ((p * a * p) * y) := by rw [mul_assoc y y _, ← hcomm]
      _ = y := by rw [← mul_assoc, drazinInverse_mul_self]
  exact ⟨hy_l, hy_r⟩

/-- If $p$ is idempotent, $p a p$ is group invertible, and
$(p a p)(p a p)^\# b (1 - p) = p b (1 - p)$, then $(p a p)^\# + [(p a p)^\#]^2 p b (1 - p)$ is
the group inverse of $p a p + p b (1 - p)$. -/
theorem isDrazinInverseOf_peirceUpper {a b p : R} (hp : IsIdempotentElem p)
    (hpap : IsGroupInvertible (p * a * p))
    (hcond : (p * a * p) * drazinInverse (p * a * p) * b * (1 - p) = p * b * (1 - p)) :
    IsDrazinInverseOf (p * a * p + p * b * (1 - p))
      (drazinInverse (p * a * p) + drazinInverse (p * a * p) ^ 2 * p * b * (1 - p)) 1 := by
  set y := drazinInverse (p * a * p)
  set x := p * a * p + p * b * (1 - p)
  set z := y + y ^ 2 * p * b * (1 - p)
  obtain ⟨hpy, hyp⟩ := mul_drazinInverse_corner_eq hp
  have h1py : (1 - p) * y = 0 := by rw [sub_mul, one_mul, hpy, sub_self]
  have h1p_p : (1 - p) * p = 0 := hp.one_sub_mul_self
  have hcomm_y : (p * a * p) * y = y * (p * a * p) := (commute_drazinInverse (p * a * p)).eq
  have hyay : y * (p * a * p) * y = y := drazinInverse_mul_self (p * a * p)
  have haya : (p * a * p) * y * (p * a * p) = p * a * p :=
    IsGroupInvertible.mul_drazinInverse_mul hpap
  have h_mid : (p * a * p) * (y ^ 2 * p * b * (1 - p)) = y * p * b * (1 - p) := by
    calc (p * a * p) * (y ^ 2 * p * b * (1 - p))
        = ((p * a * p) * y) * y * p * b * (1 - p) := by rw [sq]; simp only [mul_assoc]
      _ = (y * (p * a * p) * y) * p * b * (1 - p) := by rw [hcomm_y]
      _ = y * p * b * (1 - p) := by rw [hyay]
  have h_y_mid : (p * a * p) * y * p * b * (1 - p) = p * b * (1 - p) := by
    rw [mul_assoc (p * a * p) y p, hyp]; exact hcond
  have hxz : x * z = (p * a * p) * y + y * p * b * (1 - p) := by
    calc (p * a * p + p * b * (1 - p)) * (y + y ^ 2 * p * b * (1 - p))
        = (p * a * p) * y + (p * a * p) * (y ^ 2 * p * b * (1 - p)) +
            p * b * ((1 - p) * y) +
            p * b * ((1 - p) * y) * y * p * b * (1 - p) := by rw [sq]; noncomm_ring
      _ = (p * a * p) * y + y * p * b * (1 - p) := by rw [h_mid, h1py]; noncomm_ring
  have hzx : z * x = (p * a * p) * y + y * p * b * (1 - p) := by
    calc (y + y ^ 2 * p * b * (1 - p)) * (p * a * p + p * b * (1 - p))
        = y * (p * a * p) + y * p * b * (1 - p) +
            y ^ 2 * p * b * ((1 - p) * p) * a * p +
            y ^ 2 * p * b * ((1 - p) * p) * b * (1 - p) := by noncomm_ring
      _ = (p * a * p) * y + y * p * b * (1 - p) := by rw [← hcomm_y, h1p_p]; noncomm_ring
  have hzxz : z * x * z = z := by
    calc (z * x) * z
        = ((p * a * p) * y + y * p * b * (1 - p)) * (y + y ^ 2 * p * b * (1 - p)) := by rw [hzx]
      _ = y * (p * a * p) * y + y * ((p * a * p) * (y ^ 2 * p * b * (1 - p))) +
            y * p * b * ((1 - p) * y) +
            y * p * b * ((1 - p) * y) * y * p * b * (1 - p) := by
          rw [hcomm_y, sq]; noncomm_ring
      _ = y + y ^ 2 * p * b * (1 - p) := by rw [hyay, h_mid, h1py, sq]; noncomm_ring
  have hxzx : x * z * x = x := by
    calc (x * z) * x
        = ((p * a * p) * y + y * p * b * (1 - p)) * (p * a * p + p * b * (1 - p)) := by rw [hxz]
      _ = (p * a * p) * y * (p * a * p) + (p * a * p) * y * p * b * (1 - p) +
            y * p * b * ((1 - p) * p) * a * p +
            y * p * b * ((1 - p) * p) * b * (1 - p) := by noncomm_ring
      _ = p * a * p + p * b * (1 - p) := by rw [haya, h_y_mid, h1p_p]; noncomm_ring
  rw [isDrazinInverseOf_iff, pow_one]
  exact ⟨hxz.trans hzx.symm, hzxz, hxzx⟩

/-- Group-inverse existence for Peirce upper-triangular blocks $x = p a p + p b (1 - p)$. -/
theorem isGroupInvertible_peirceUpper_of_isGroupInvertible {a b p : R} (hp : IsIdempotentElem p)
    (hpap : IsGroupInvertible (p * a * p))
    (hcond : (p * a * p) * drazinInverse (p * a * p) * b * (1 - p) = p * b * (1 - p)) :
    IsGroupInvertible (p * a * p + p * b * (1 - p)) :=
  ⟨_, isDrazinInverseOf_peirceUpper hp hpap hcond⟩

/-- Explicit group inverse for Peirce upper-triangular blocks $x = p a p + p b (1 - p)$. -/
theorem drazinInverse_peirceUpper {a b p : R} (hp : IsIdempotentElem p)
    (hpap : IsGroupInvertible (p * a * p))
    (hcond : (p * a * p) * drazinInverse (p * a * p) * b * (1 - p) = p * b * (1 - p)) :
    drazinInverse (p * a * p + p * b * (1 - p)) =
      drazinInverse (p * a * p) + drazinInverse (p * a * p) ^ 2 * p * b * (1 - p) :=
  (isDrazinInverseOf_peirceUpper hp hpap hcond).eq_drazinInverse.symm

/-- Converse of `isGroupInvertible_peirceUpper_of_isGroupInvertible`: if $x = p a p + p b (1 - p)$
is group invertible, then $p a p$ is group invertible (with $(p a p)^\# = p x^\# p$) and
$(p a p)(p a p)^\# b (1 - p) = p b (1 - p)$. -/
theorem isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceUpper {a b p : R}
    (hp : IsIdempotentElem p) (hx : IsGroupInvertible (p * a * p + p * b * (1 - p))) :
    IsGroupInvertible (p * a * p) ∧
      (p * a * p) * drazinInverse (p * a * p) * b * (1 - p) = p * b * (1 - p) := by
  set x := p * a * p + p * b * (1 - p)
  set xInv := drazinInverse x
  set y1 := p * xInv * p
  set y2 := p * xInv * (1 - p)
  have hpx : p * x = x := by
    calc p * (p * a * p + p * b * (1 - p)) = (p * p) * a * p + (p * p) * b * (1 - p) := by
          noncomm_ring
      _ = x := by rw [hp.eq]
  have h1px : (1 - p) * x = 0 := by rw [sub_mul, one_mul, hpx, sub_self]
  have hxp : x * p = p * a * p := by
    calc (p * a * p + p * b * (1 - p)) * p = p * a * (p * p) + p * b * ((1 - p) * p) := by
          noncomm_ring
      _ = p * a * p := by rw [hp.eq, hp.one_sub_mul_self, mul_zero, add_zero]
  have hx1p : x * (1 - p) = p * b * (1 - p) := by
    calc (p * a * p + p * b * (1 - p)) * (1 - p)
        = p * a * (p * (1 - p)) + p * b * ((1 - p) * (1 - p)) := by noncomm_ring
      _ = p * b * (1 - p) := by rw [hp.mul_one_sub_self, hp.one_sub.eq, mul_zero, zero_add]
  have hcomm_x : x * xInv = xInv * x := (commute_drazinInverse x).eq
  have hxInv_eq : xInv = x * (xInv * xInv) := by
    calc xInv = (xInv * x) * xInv := (drazinInverse_mul_self x).symm
      _ = (x * xInv) * xInv := by rw [hcomm_x]
      _ = x * (xInv * xInv) := mul_assoc x xInv xInv
  have h1pxInv : (1 - p) * xInv = 0 := by
    calc (1 - p) * xInv = (1 - p) * (x * (xInv * xInv)) := by rw [← hxInv_eq]
      _ = ((1 - p) * x) * (xInv * xInv) := by simp only [mul_assoc]
      _ = 0 := by rw [h1px, zero_mul]
  have hpxInv : p * xInv = xInv := by
    have h0 : xInv - p * xInv = 0 := by rwa [← one_sub_mul]
    exact (sub_eq_zero.mp h0).symm
  have hy12 : xInv = y1 + y2 := by
    calc xInv = p * xInv * (p + (1 - p)) := by rw [add_sub_cancel, mul_one, hpxInv]
      _ = y1 + y2 := by simp only [y1, y2, mul_add]
  have hy1_pap : y1 * (p * a * p) = p * (xInv * x) * p := by
    calc (p * xInv * p) * (p * a * p)
        = p * xInv * ((p * p) * a * p) := by simp only [mul_assoc]
      _ = p * xInv * (x * p) := by rw [hp.eq, hxp]
      _ = p * (xInv * x) * p := by simp only [mul_assoc]
  have hpap_y1 : (p * a * p) * y1 = p * (x * xInv) * p := by
    calc (p * a * p) * (p * xInv * p)
        = (p * a * (p * p)) * xInv * p := by simp only [mul_assoc]
      _ = (x * p) * xInv * p := by rw [hp.eq, hxp]
      _ = (p * (x * p)) * xInv * p := by rw [← mul_assoc p x p, hpx]
      _ = p * (x * (p * xInv)) * p := by simp only [mul_assoc]
      _ = p * (x * xInv) * p := by rw [hpxInv]
  have hy1_comm : Commute (p * a * p) y1 := by
    rw [Commute, SemiconjBy, hpap_y1, hy1_pap, hcomm_x]
  have hy1_inner : y1 * (p * a * p) * y1 = y1 := by
    calc y1 * (p * a * p) * y1 = (p * (xInv * x) * p) * (p * xInv * p) := by rw [hy1_pap]
      _ = p * (xInv * x) * ((p * p) * xInv) * p := by simp only [mul_assoc]
      _ = p * (xInv * x * xInv) * p := by rw [hp.eq, hpxInv]; simp only [mul_assoc]
      _ = y1 := by rw [drazinInverse_mul_self]
  have hpap_inner : (p * a * p) * y1 * (p * a * p) = p * a * p := by
    calc (p * a * p) * y1 * (p * a * p)
        = (p * (x * xInv) * p) * (p * a * p) := by rw [hpap_y1]
      _ = p * (x * xInv) * ((p * p) * a * p) := by simp only [mul_assoc]
      _ = p * (x * xInv * (x * p)) := by rw [hp.eq, hxp]; simp only [mul_assoc]
      _ = p * (x * xInv * x) * p := by simp only [mul_assoc]
      _ = p * x * p := by rw [IsGroupInvertible.mul_drazinInverse_mul hx]
      _ = p * a * p := by rw [hpx, hxp]
  have hy1_drazin : IsDrazinInverseOf (p * a * p) y1 1 :=
    isDrazinInverseOf_iff.mpr ⟨hy1_comm, hy1_inner, by rw [pow_one]; exact hpap_inner⟩
  have hy1_eq : drazinInverse (p * a * p) = y1 := hy1_drazin.eq_drazinInverse.symm
  have hy2_x : y2 * x = 0 := by
    calc p * xInv * (1 - p) * x = p * xInv * ((1 - p) * x) := mul_assoc _ _ _
      _ = 0 := by rw [h1px, mul_zero]
  have hxInv_x_eq : xInv * x = y1 * x := by
    calc xInv * x = (y1 + y2) * x := by rw [hy12]
      _ = y1 * x := by rw [add_mul, hy2_x, add_zero]
  have hx_y1 : x * y1 = (p * a * p) * y1 := by
    calc x * (p * xInv * p) = (x * p) * xInv * p := by simp only [mul_assoc]
      _ = (p * a * p) * xInv * p := by rw [hxp]
      _ = (p * a * (p * p)) * xInv * p := by rw [hp.eq]
      _ = (p * a * p) * y1 := by simp only [y1, mul_assoc]
  have hy1_p : y1 * p = y1 := by simp only [y1, mul_assoc, hp.eq]
  have hcond : (p * a * p) * drazinInverse (p * a * p) * b * (1 - p) = p * b * (1 - p) := by
    calc (p * a * p) * drazinInverse (p * a * p) * b * (1 - p)
        = ((p * a * p) * (y1 * p)) * (b * (1 - p)) := by
          rw [hy1_eq, hy1_p]; simp only [mul_assoc]
      _ = ((p * a * p) * y1) * (p * b * (1 - p)) := by simp only [mul_assoc]
      _ = (x * y1) * (x * (1 - p)) := by rw [hx_y1, hx1p]
      _ = x * (y1 * x) * (1 - p) := by simp only [mul_assoc]
      _ = (x * xInv * x) * (1 - p) := by rw [← hxInv_x_eq]; simp only [mul_assoc]
      _ = p * b * (1 - p) := by rw [IsGroupInvertible.mul_drazinInverse_mul hx, hx1p]
  exact ⟨⟨y1, hy1_drazin⟩, hcond⟩

/-- Dual of `isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceUpper` for lower
Peirce-triangular blocks $x = p a p + (1 - p) b p$: $p a p$ is group invertible,
$(1 - p) b p (p a p)^\# (p a p) = (1 - p) b p$, and
$x^\# = (p a p)^\# + (1 - p) b p ((p a p)^\#)^2$. -/
theorem isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceLower {a b p : R}
    (hp : IsIdempotentElem p) (hx : IsGroupInvertible (p * a * p + (1 - p) * b * p)) :
    IsGroupInvertible (p * a * p) ∧
      (1 - p) * b * p * drazinInverse (p * a * p) * (p * a * p) = (1 - p) * b * p ∧
      drazinInverse (p * a * p + (1 - p) * b * p) =
        drazinInverse (p * a * p) + (1 - p) * b * p * drazinInverse (p * a * p) ^ 2 := by
  set x := p * a * p + (1 - p) * b * p
  set xInv := drazinInverse x
  set y1 := p * xInv * p
  set y3 := (1 - p) * xInv * p
  have hxp : x * p = x := by
    calc (p * a * p + (1 - p) * b * p) * p
        = p * a * (p * p) + (1 - p) * b * (p * p) := by noncomm_ring
      _ = x := by rw [hp.eq]
  have hx1p : x * (1 - p) = 0 := by rw [mul_sub, mul_one, hxp, sub_self]
  have hpx : p * x = p * a * p := by
    calc p * (p * a * p + (1 - p) * b * p) = (p * p) * a * p + (p * (1 - p)) * b * p := by
          noncomm_ring
      _ = p * a * p := by rw [hp.eq, hp.mul_one_sub_self, zero_mul, zero_mul, add_zero]
  have h1px : (1 - p) * x = (1 - p) * b * p := by
    calc (1 - p) * (p * a * p + (1 - p) * b * p)
        = ((1 - p) * p) * a * p + ((1 - p) * (1 - p)) * b * p := by noncomm_ring
      _ = (1 - p) * b * p := by
          rw [hp.one_sub_mul_self, hp.one_sub.eq, zero_mul, zero_mul, zero_add]
  have hcomm_x : x * xInv = xInv * x := (commute_drazinInverse x).eq
  have hxInv_eq : xInv = (xInv * xInv) * x := by
    calc xInv = xInv * x * xInv := (drazinInverse_mul_self x).symm
      _ = xInv * (x * xInv) := mul_assoc _ _ _
      _ = xInv * (xInv * x) := by rw [hcomm_x]
      _ = (xInv * xInv) * x := (mul_assoc xInv xInv x).symm
  have hxInv1p : xInv * (1 - p) = 0 := by
    calc xInv * (1 - p) = ((xInv * xInv) * x) * (1 - p) := by rw [← hxInv_eq]
      _ = (xInv * xInv) * (x * (1 - p)) := mul_assoc _ _ _
      _ = 0 := by rw [hx1p, mul_zero]
  have hxInvp : xInv * p = xInv := by
    have h0 : xInv - xInv * p = 0 := by rw [← mul_one_sub, hxInv1p]
    exact (sub_eq_zero.mp h0).symm
  have hy13 : xInv = y1 + y3 := by
    calc xInv = (p + (1 - p)) * xInv * p := by rw [add_sub_cancel, one_mul, hxInvp]
      _ = y1 + y3 := by simp only [y1, y3, add_mul]
  have hpap_y1 : (p * a * p) * y1 = p * (x * xInv) * p := by
    calc (p * a * p) * (p * xInv * p)
        = (p * a * (p * p)) * xInv * p := by simp only [mul_assoc]
      _ = (p * x) * xInv * p := by rw [hp.eq, hpx]
      _ = p * (x * xInv) * p := by simp only [mul_assoc]
  have hy1_pap : y1 * (p * a * p) = p * (xInv * x) * p := by
    calc (p * xInv * p) * (p * a * p)
        = (p * xInv * p) * (p * x) := by rw [hpx]
      _ = p * ((xInv * p) * (p * x)) := by simp only [mul_assoc]
      _ = p * (xInv * (p * x)) := by rw [hxInvp]
      _ = p * ((xInv * p) * x) := by simp only [mul_assoc]
      _ = p * (xInv * (x * p)) := by rw [hxInvp, hxp]
      _ = p * (xInv * x) * p := by simp only [mul_assoc]
  have hy1_comm : Commute (p * a * p) y1 := by
    rw [Commute, SemiconjBy, hpap_y1, hy1_pap, hcomm_x]
  have hy1_inner : y1 * (p * a * p) * y1 = y1 := by
    calc y1 * (p * a * p) * y1 = (p * (xInv * x) * p) * (p * xInv * p) := by rw [hy1_pap]
      _ = p * (xInv * x) * ((p * p) * xInv) * p := by simp only [mul_assoc]
      _ = p * ((xInv * x) * (p * xInv)) * p := by rw [hp.eq]; simp only [mul_assoc]
      _ = p * ((xInv * (x * p)) * xInv) * p := by simp only [mul_assoc]
      _ = p * (xInv * x * xInv) * p := by rw [hxp]
      _ = y1 := by rw [drazinInverse_mul_self]
  have hpap_inner : (p * a * p) * y1 * (p * a * p) = p * a * p := by
    calc (p * a * p) * y1 * (p * a * p)
        = (p * (x * xInv) * p) * (p * a * p) := by rw [hpap_y1]
      _ = p * (x * xInv) * ((p * p) * a * p) := by simp only [mul_assoc]
      _ = p * (x * xInv * (p * x)) := by rw [hp.eq, hpx]; simp only [mul_assoc]
      _ = p * (x * ((xInv * p) * x)) := by simp only [mul_assoc]
      _ = p * (x * xInv * x) := by rw [hxInvp]; simp only [mul_assoc]
      _ = p * x := by rw [IsGroupInvertible.mul_drazinInverse_mul hx]
      _ = p * a * p := hpx
  have hy1_drazin : IsDrazinInverseOf (p * a * p) y1 1 :=
    isDrazinInverseOf_iff.mpr ⟨hy1_comm, hy1_inner, by rw [pow_one]; exact hpap_inner⟩
  have hy1_eq : drazinInverse (p * a * p) = y1 := hy1_drazin.eq_drazinInverse.symm
  have hx_y3 : x * y3 = 0 := by
    calc x * ((1 - p) * xInv * p) = (x * (1 - p)) * xInv * p := by simp only [mul_assoc]
      _ = 0 := by rw [hx1p, zero_mul, zero_mul]
  have hx_xInv_eq : x * xInv = x * y1 := by
    calc x * xInv = x * (y1 + y3) := by rw [hy13]
      _ = x * y1 := by rw [mul_add, hx_y3, add_zero]
  have hy1_x : y1 * x = y1 * (p * a * p) := by
    calc (p * xInv * p) * x = p * xInv * (p * x) := by simp only [mul_assoc]
      _ = p * xInv * ((p * p) * a * p) := by rw [hpx, hp.eq]
      _ = y1 * (p * a * p) := by simp only [y1, mul_assoc]
  have hcond : (1 - p) * b * p * drazinInverse (p * a * p) * (p * a * p) = (1 - p) * b * p := by
    calc (1 - p) * b * p * drazinInverse (p * a * p) * (p * a * p)
        = ((1 - p) * b * p) * (y1 * (p * a * p)) := by rw [hy1_eq]; simp only [mul_assoc]
      _ = ((1 - p) * x) * (y1 * x) := by rw [h1px, hy1_x]
      _ = (1 - p) * (x * y1 * x) := by simp only [mul_assoc]
      _ = (1 - p) * (x * xInv * x) := by rw [← hx_xInv_eq]
      _ = (1 - p) * b * p := by rw [IsGroupInvertible.mul_drazinInverse_mul hx, h1px]
  have hy3_eq : y3 = (1 - p) * b * p * y1 ^ 2 := by
    calc y3 = (1 - p) * xInv * p := rfl
      _ = (1 - p) * (xInv * x * xInv) * p := by rw [drazinInverse_mul_self]
      _ = (1 - p) * ((xInv * x) * (xInv * p)) := by simp only [mul_assoc]
      _ = (1 - p) * ((x * xInv) * xInv) := by rw [hxInvp, ← hcomm_x]
      _ = (1 - p) * (x * y1) * xInv := by rw [hx_xInv_eq]; simp only [mul_assoc]
      _ = (1 - p) * b * p * y1 * (y1 + y3) := by
          rw [← hy13, ← mul_assoc (1 - p) x y1, h1px]
      _ = (1 - p) * b * p * y1 ^ 2 := by
          have hzero : y1 * y3 = 0 := by
            calc (p * xInv * p) * ((1 - p) * xInv * p)
                = p * xInv * (p * (1 - p)) * xInv * p := by simp only [mul_assoc]
              _ = 0 := by rw [hp.mul_one_sub_self, mul_zero, zero_mul, zero_mul]
          rw [mul_add, mul_assoc _ y1 y3, hzero, mul_zero, add_zero, sq, mul_assoc]
  refine ⟨⟨y1, hy1_drazin⟩, hcond, ?_⟩
  rw [hy1_eq, hy13, hy3_eq]

/-- Explicit group inverse for lower Peirce-triangular blocks $x = p a p + (1 - p) b p$
whenever $x$ is group invertible. -/
theorem drazinInverse_peirceLower {a b p : R} (hp : IsIdempotentElem p)
    (hx : IsGroupInvertible (p * a * p + (1 - p) * b * p)) :
    drazinInverse (p * a * p + (1 - p) * b * p) =
      drazinInverse (p * a * p) + (1 - p) * b * p * drazinInverse (p * a * p) ^ 2 :=
  (isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceLower hp hx).2.2

end PeirceBlockGroupInverse

section StablePerturbation

variable {R : Type*} [Ring R]

/-- A perturbed element $\bar{a}$ is a *stable perturbation* of $a$ with respect to a
$\{1, 2\}$-inverse $a^+$ if $\bar{a} R \cap (1 - a a^+) R = \{0\}$. -/
def IsStablePerturbation (a aPlus barA : R) : Prop :=
  Disjoint (Submodule.span Rᵐᵒᵖ ({barA} : Set R))
    (Submodule.span Rᵐᵒᵖ ({1 - a * aPlus} : Set R))

/-- Definitional unfolding of `Ring.IsStablePerturbation`. -/
theorem isStablePerturbation_def (a aPlus barA : R) :
    IsStablePerturbation a aPlus barA =
      Disjoint (Submodule.span Rᵐᵒᵖ ({barA} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - a * aPlus} : Set R)) := rfl

/-- Unfolding equivalence for `Ring.IsStablePerturbation`. -/
@[simp, grind =] theorem isStablePerturbation_iff {a aPlus barA : R} :
    IsStablePerturbation a aPlus barA ↔
      Disjoint (Submodule.span Rᵐᵒᵖ ({barA} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - a * aPlus} : Set R)) := Iff.rfl

private lemma mem_disjoint_span_right_iff {x y : R} :
    Disjoint (Submodule.span Rᵐᵒᵖ ({x} : Set R)) (Submodule.span Rᵐᵒᵖ ({y} : Set R)) ↔
      ∀ z : R, (∃ r : R, x * r = z) → (∃ s : R, y * s = z) → z = 0 := by
  simp only [Submodule.disjoint_def, mem_span_singleton_right_iff]

private lemma mem_disjoint_span_left_iff {x y : R} :
    Disjoint (Submodule.span R ({x} : Set R)) (Submodule.span R ({y} : Set R)) ↔
      ∀ z : R, (∃ r : R, r * x = z) → (∃ s : R, s * y = z) → z = 0 := by
  simp only [Submodule.disjoint_def, mem_span_singleton_left_iff]

private lemma add_mul_inverse_one_sub_eq_corner {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa)) :
    let uInv := Ring.inverse (1 + aPlus * δa)
    (a + δa) * uInv * (1 - aPlus * a) = (1 - a * aPlus) * δa * uInv * (1 - aPlus * a) := by
  set uInv := Ring.inverse (1 + aPlus * δa)
  have h1 : a * aPlus * a = a := haPlus.isInnerInverse_left.eq
  have hsplit : a + δa = a * (1 + aPlus * δa) + (1 - a * aPlus) * δa := by noncomm_ring
  calc (a + δa) * uInv * (1 - aPlus * a)
      = (a * (1 + aPlus * δa) * uInv + (1 - a * aPlus) * δa * uInv) * (1 - aPlus * a) := by
        conv_lhs => rw [hsplit, add_mul]
    _ = (a + (1 - a * aPlus) * δa * uInv) * (1 - aPlus * a) := by
        rw [mul_assoc a, Ring.mul_inverse_cancel _ hu, mul_one]
    _ = a * (1 - aPlus * a) + (1 - a * aPlus) * δa * uInv * (1 - aPlus * a) := add_mul _ _ _
    _ = (1 - a * aPlus) * δa * uInv * (1 - aPlus * a) := by
        have ha0 : a * (1 - aPlus * a) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, h1, sub_self]
        rw [ha0, zero_add]

private lemma one_sub_mul_inverse_add_eq_corner {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa)) :
    let uInv := Ring.inverse (1 + aPlus * δa)
    let vInv := Ring.inverse (1 + δa * aPlus)
    (1 - a * aPlus) * vInv * (a + δa) = (1 - a * aPlus) * δa * uInv * (1 - aPlus * a) := by
  have hv : IsUnit (1 + δa * aPlus) := (isUnit_one_add_mul_comm_iff δa aPlus).mpr hu
  set uInv := Ring.inverse (1 + aPlus * δa)
  set vInv := Ring.inverse (1 + δa * aPlus)
  have h1 : a * aPlus * a = a := haPlus.isInnerInverse_left.eq
  have hsplit : a + δa = (1 + δa * aPlus) * a + δa * (1 - aPlus * a) := by noncomm_ring
  have hshift : vInv * δa = δa * uInv := (mul_ringInverse_one_add_mul hv).symm
  calc (1 - a * aPlus) * vInv * (a + δa)
      = (1 - a * aPlus) * (vInv * ((1 + δa * aPlus) * a) + vInv * (δa * (1 - aPlus * a))) := by
        conv_lhs => rw [hsplit, mul_assoc, mul_add]
    _ = (1 - a * aPlus) * (a + δa * uInv * (1 - aPlus * a)) := by
        rw [← mul_assoc vInv, Ring.inverse_mul_cancel _ hv, one_mul, ← mul_assoc vInv, hshift]
    _ = (1 - a * aPlus) * a + (1 - a * aPlus) * δa * uInv * (1 - aPlus * a) := by
        rw [mul_add]; simp only [mul_assoc]
    _ = (1 - a * aPlus) * δa * uInv * (1 - aPlus * a) := by
        have ha0 : (1 - a * aPlus) * a = 0 := by rw [sub_mul, one_mul, h1, sub_self]
        rw [ha0, zero_add]

private lemma one_sub_mul_inverse_add_eq_zero_of_disjoint_left {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa))
    (hleft : Disjoint (Submodule.span R ({a + δa} : Set R))
      (Submodule.span R ({1 - aPlus * a} : Set R))) :
    (1 - a * aPlus) * Ring.inverse (1 + δa * aPlus) * (a + δa) = 0 := by
  have hv : IsUnit (1 + δa * aPlus) := (isUnit_one_add_mul_comm_iff δa aPlus).mpr hu
  set vInv := Ring.inverse (1 + δa * aPlus)
  have h1 : a * aPlus * a = a := haPlus.isInnerInverse_left.eq
  rw [mem_disjoint_span_left_iff] at hleft
  set z := (1 - a * aPlus) * vInv * (a + δa)
  have hza : z * (aPlus * a) = 0 := by
    have hbar_aplus : (a + δa) * aPlus * a = (1 + δa * aPlus) * a := by
      calc (a + δa) * aPlus * a = a * aPlus * a + δa * aPlus * a := by noncomm_ring
        _ = (1 + δa * aPlus) * a := by rw [h1]; noncomm_ring
    calc (1 - a * aPlus) * vInv * (a + δa) * (aPlus * a)
        = (1 - a * aPlus) * (vInv * ((a + δa) * aPlus * a)) := by simp only [mul_assoc]
      _ = (1 - a * aPlus) * (vInv * (1 + δa * aPlus) * a) := by rw [hbar_aplus, mul_assoc vInv]
      _ = (1 - a * aPlus) * a := by rw [Ring.inverse_mul_cancel _ hv, one_mul]
      _ = 0 := by rw [sub_mul, one_mul, h1, sub_self]
  refine hleft z ⟨(1 - a * aPlus) * vInv, rfl⟩ ⟨z, ?_⟩
  rw [mul_sub, mul_one, hza, sub_zero]

private lemma disjoint_left_span_of_isSemigroupInverse_perturbed {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa))
    (hy_inv : IsSemigroupInverse (a + δa) (Ring.inverse (1 + aPlus * δa) * aPlus)) :
    Disjoint (Submodule.span R ({a + δa} : Set R))
      (Submodule.span R ({1 - aPlus * a} : Set R)) := by
  set uInv := Ring.inverse (1 + aPlus * δa)
  set y := uInv * aPlus
  have h2 : aPlus * a * aPlus = aPlus := haPlus.isInnerInverse_right.eq
  rw [mem_disjoint_span_left_iff]
  rintro z ⟨r, rfl⟩ ⟨s, hs⟩
  have hu_fix : (1 - aPlus * a) * (1 + aPlus * δa) = 1 - aPlus * a := by
    calc (1 - aPlus * a) * (1 + aPlus * δa)
        = 1 - aPlus * a + (aPlus - aPlus * a * aPlus) * δa := by noncomm_ring
      _ = 1 - aPlus * a := by rw [h2, sub_self, zero_mul, add_zero]
  have huinv_fix : (1 - aPlus * a) * uInv = 1 - aPlus * a := by
    calc (1 - aPlus * a) * uInv = ((1 - aPlus * a) * (1 + aPlus * δa)) * uInv := by rw [hu_fix]
      _ = 1 - aPlus * a := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  have hz_y : r * (a + δa) * y = 0 := by
    calc r * (a + δa) * (uInv * aPlus)
        = (s * (1 - aPlus * a) * uInv) * aPlus := by rw [← hs]; simp only [mul_assoc]
      _ = s * ((1 - aPlus * a) * aPlus) := by rw [mul_assoc s, huinv_fix, mul_assoc]
      _ = s * (aPlus - aPlus * a * aPlus) := by noncomm_ring
      _ = 0 := by rw [h2, sub_self, mul_zero]
  calc r * (a + δa) = r * ((a + δa) * y * (a + δa)) := by rw [hy_inv.isInnerInverse_left.eq]
    _ = (r * (a + δa) * y) * (a + δa) := by simp only [mul_assoc]
    _ = 0 := by rw [hz_y, zero_mul]

/-- **Six-way characterization of stable perturbations**: if $a^+$ is a $\{1, 2\}$-inverse of $a$
and $1 + a^+ \delta a$ is a unit (so $1 + \delta a \, a^+$ is also a unit), then for $\bar{a} =
a + \delta a$ the following are equivalent:
1. $(1 + a^+ \delta a)^{-1} a^+$ is a $\{1, 2\}$-inverse of $\bar{a}$;
2. $\bar{a} R \cap (1 - a a^+) R = \{0\}$ (stable perturbation);
3. $\bar{a} (1 + a^+ \delta a)^{-1} (1 - a^+ a) = 0$;
4. $(1 - a a^+) (1 + \delta a \, a^+)^{-1} \bar{a} = 0$;
5. $(1 - a a^+) \delta a (1 - a^+ a) =
   (1 - a a^+) \delta a (1 + a^+ \delta a)^{-1} a^+ \delta a (1 - a^+ a)$;
6. $R \bar{a} \cap R (1 - a^+ a) = \{0\}$. -/
theorem stablePerturbation_tfae {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa)) :
    [IsSemigroupInverse (a + δa) (Ring.inverse (1 + aPlus * δa) * aPlus),
      IsStablePerturbation a aPlus (a + δa),
      (a + δa) * Ring.inverse (1 + aPlus * δa) * (1 - aPlus * a) = 0,
      (1 - a * aPlus) * Ring.inverse (1 + δa * aPlus) * (a + δa) = 0,
      (1 - a * aPlus) * δa * (1 - aPlus * a) =
        (1 - a * aPlus) * δa * Ring.inverse (1 + aPlus * δa) * aPlus * δa * (1 - aPlus * a),
      Disjoint (Submodule.span R ({a + δa} : Set R))
        (Submodule.span R ({1 - aPlus * a} : Set R))].TFAE := by
  have hv : IsUnit (1 + δa * aPlus) := (isUnit_one_add_mul_comm_iff δa aPlus).mpr hu
  set uInv := Ring.inverse (1 + aPlus * δa)
  set vInv := Ring.inverse (1 + δa * aPlus)
  set y := uInv * aPlus
  have h1 : a * aPlus * a = a := haPlus.isInnerInverse_left.eq
  have h2 : aPlus * a * aPlus = aPlus := haPlus.isInnerInverse_right.eq
  have hy_alt : y = aPlus * vInv := by
    simp only [y, uInv, vInv, mul_ringInverse_one_add_mul hu]
  have hy_mul_bar : y * (a + δa) = uInv * (aPlus * a) * (1 + aPlus * δa) := by
    have hpa : aPlus * (a + δa) = aPlus * a * (1 + aPlus * δa) := by
      calc aPlus * (a + δa) = aPlus * a + aPlus * δa := mul_add _ _ _
        _ = aPlus * a + aPlus * a * aPlus * δa := by rw [h2]
        _ = aPlus * a * (1 + aPlus * δa) := by noncomm_ring
    calc uInv * aPlus * (a + δa) = uInv * (aPlus * (a + δa)) := mul_assoc _ _ _
      _ = uInv * (aPlus * a * (1 + aPlus * δa)) := by rw [hpa]
      _ = uInv * (aPlus * a) * (1 + aPlus * δa) := by simp only [mul_assoc]
  have hy_outer : y * (a + δa) * y = y := by
    calc y * (a + δa) * y
        = uInv * (aPlus * a) * ((1 + aPlus * δa) * uInv) * aPlus := by
          rw [hy_mul_bar]; simp only [y, mul_assoc]
      _ = uInv * (aPlus * a * aPlus) := by
          rw [Ring.mul_inverse_cancel _ hu, mul_one]; simp only [mul_assoc]
      _ = y := by rw [h2]
  have hfac_id : (a + δa) - (a + δa) * y * (a + δa) =
      ((a + δa) * uInv * (1 - aPlus * a)) * (1 + aPlus * δa) := by
    calc (a + δa) - (a + δa) * y * (a + δa)
        = (a + δa) - (a + δa) * (y * (a + δa)) := by rw [mul_assoc (a + δa) y]
      _ = (a + δa) * (uInv * (1 + aPlus * δa)) -
            (a + δa) * (uInv * (aPlus * a) * (1 + aPlus * δa)) := by
          rw [Ring.inverse_mul_cancel _ hu, mul_one, hy_mul_bar]
      _ = (a + δa) * uInv * (1 - aPlus * a) * (1 + aPlus * δa) := by noncomm_ring
  tfae_have 1 ↔ 3 := by
    rw [isSemigroupInverse_iff]
    refine ⟨fun ⟨haxa, _⟩ ↦ ?_, fun h3 ↦ ⟨?_, hy_outer⟩⟩
    · have hsub : (a + δa) - (a + δa) * y * (a + δa) = 0 := by rw [haxa, sub_self]
      rw [hfac_id] at hsub
      calc (a + δa) * uInv * (1 - aPlus * a)
          = ((a + δa) * uInv * (1 - aPlus * a) * (1 + aPlus * δa)) * uInv := by
            rw [mul_assoc _ (1 + aPlus * δa), Ring.mul_inverse_cancel _ hu, mul_one]
        _ = 0 := by rw [hsub, zero_mul]
    · have hzero := hfac_id
      rw [h3, zero_mul] at hzero
      exact (sub_eq_zero.mp hzero).symm
  tfae_have 2 → 3 := by
    intro hstab
    rw [isStablePerturbation_iff, mem_disjoint_span_right_iff] at hstab
    set z := (a + δa) * uInv * (1 - aPlus * a)
    have hza : a * aPlus * z = 0 := by
      have haplus_bar : aPlus * (a + δa) * uInv = aPlus * a := by
        calc aPlus * (a + δa) * uInv
            = (aPlus * a + aPlus * a * aPlus * δa) * uInv := by rw [h2]; noncomm_ring
          _ = aPlus * a * ((1 + aPlus * δa) * uInv) := by noncomm_ring
          _ = aPlus * a := by rw [Ring.mul_inverse_cancel _ hu, mul_one]
      calc a * aPlus * ((a + δa) * uInv * (1 - aPlus * a))
          = a * (aPlus * (a + δa) * uInv) * (1 - aPlus * a) := by simp only [mul_assoc]
        _ = (a * aPlus * a) * (1 - aPlus * a) := by rw [haplus_bar]; simp only [mul_assoc]
        _ = a * (1 - aPlus * a) := by rw [h1]
        _ = 0 := by rw [mul_sub, mul_one, ← mul_assoc, h1, sub_self]
    refine hstab z ⟨uInv * (1 - aPlus * a), by simp only [z, mul_assoc]⟩ ⟨z, ?_⟩
    rw [sub_mul, one_mul, hza, sub_zero]
  tfae_have 1 → 2 := by
    intro hy_inv
    rw [isStablePerturbation_iff, mem_disjoint_span_right_iff]
    rintro z ⟨r, rfl⟩ ⟨s, hs⟩
    have hv_fix : (1 + δa * aPlus) * (1 - a * aPlus) = 1 - a * aPlus := by
      calc (1 + δa * aPlus) * (1 - a * aPlus)
          = 1 - a * aPlus + δa * (aPlus - aPlus * a * aPlus) := by noncomm_ring
        _ = 1 - a * aPlus := by rw [h2, sub_self, mul_zero, add_zero]
    have hvinv_fix : vInv * (1 - a * aPlus) = 1 - a * aPlus := by
      calc vInv * (1 - a * aPlus) = vInv * ((1 + δa * aPlus) * (1 - a * aPlus)) := by rw [hv_fix]
        _ = 1 - a * aPlus := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hv, one_mul]
    have hy_z : y * ((a + δa) * r) = 0 := by
      calc y * ((a + δa) * r) = aPlus * (vInv * ((1 - a * aPlus) * s)) := by
            rw [← hs, hy_alt, mul_assoc]
        _ = (aPlus * (1 - a * aPlus)) * s := by rw [← mul_assoc vInv, hvinv_fix, mul_assoc]
        _ = (aPlus - aPlus * a * aPlus) * s := by noncomm_ring
        _ = 0 := by rw [h2, sub_self, zero_mul]
    calc (a + δa) * r = ((a + δa) * y * (a + δa)) * r := by rw [hy_inv.isInnerInverse_left.eq]
      _ = (a + δa) * (y * ((a + δa) * r)) := by simp only [mul_assoc]
      _ = 0 := by rw [hy_z, mul_zero]
  tfae_have 3 ↔ 4 := by
    rw [add_mul_inverse_one_sub_eq_corner haPlus hu, one_sub_mul_inverse_add_eq_corner haPlus hu]
  tfae_have 3 ↔ 5 := by
    have hu_eq : uInv = 1 - uInv * (aPlus * δa) := by
      have hmul : uInv * (1 + aPlus * δa) = 1 := Ring.inverse_mul_cancel _ hu
      calc uInv = uInv * (1 + aPlus * δa) - uInv * (aPlus * δa) := by noncomm_ring
        _ = 1 - uInv * (aPlus * δa) := by rw [hmul]
    rw [add_mul_inverse_one_sub_eq_corner haPlus hu]
    calc (1 - a * aPlus) * δa * uInv * (1 - aPlus * a) = 0
        ↔ (1 - a * aPlus) * δa * (1 - uInv * (aPlus * δa)) * (1 - aPlus * a) = 0 := by
          rw [← hu_eq]
      _ ↔ (1 - a * aPlus) * δa * (1 - aPlus * a) -
            (1 - a * aPlus) * δa * uInv * aPlus * δa * (1 - aPlus * a) = 0 := by
          have hsub : (1 - a * aPlus) * δa * (1 - uInv * (aPlus * δa)) * (1 - aPlus * a) =
              (1 - a * aPlus) * δa * (1 - aPlus * a) -
                (1 - a * aPlus) * δa * uInv * aPlus * δa * (1 - aPlus * a) := by noncomm_ring
          rw [hsub]
      _ ↔ (1 - a * aPlus) * δa * (1 - aPlus * a) =
            (1 - a * aPlus) * δa * uInv * aPlus * δa * (1 - aPlus * a) := sub_eq_zero
  tfae_have 6 → 4 := one_sub_mul_inverse_add_eq_zero_of_disjoint_left haPlus hu
  tfae_have 1 → 6 := disjoint_left_span_of_isSemigroupInverse_perturbed haPlus hu
  tfae_finish

/-- Equivalence between stable perturbation $\bar{a} R \cap (1 - a a^+) R = \{0\}$ and
$(1 + a^+ \delta a)^{-1} a^+$ being a $\{1, 2\}$-inverse of $\bar{a} = a + \delta a$. -/
theorem isSemigroupInverse_perturbed_iff_isStablePerturbation {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa)) :
    IsSemigroupInverse (a + δa) (Ring.inverse (1 + aPlus * δa) * aPlus) ↔
      IsStablePerturbation a aPlus (a + δa) :=
  (stablePerturbation_tfae haPlus hu).out 1 2

/-- Under a stable perturbation, $(1 - a a^+)(1 + \delta a \, a^+)^{-1}(a + \delta a) = 0$. -/
theorem one_sub_mul_inverse_add_eq_zero_of_isStablePerturbation {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa))
    (hstab : IsStablePerturbation a aPlus (a + δa)) :
    (1 - a * aPlus) * Ring.inverse (1 + δa * aPlus) * (a + δa) = 0 :=
  ((stablePerturbation_tfae haPlus hu).out 2 4).mp hstab

/-- Equivalence between `IsStablePerturbation a aPlus (a + δa)` and
$(1 - a a^+)(1 + \delta a \, a^+)^{-1}(a + \delta a) = 0$. -/
theorem isStablePerturbation_iff_one_sub_mul_inverse_add_eq_zero {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa)) :
    IsStablePerturbation a aPlus (a + δa) ↔
      (1 - a * aPlus) * Ring.inverse (1 + δa * aPlus) * (a + δa) = 0 :=
  (stablePerturbation_tfae haPlus hu).out 2 4

/-- Under a stable perturbation, $(a + \delta a)(1 + a^+ \delta a)^{-1}(1 - a^+ a) = 0$. -/
theorem add_mul_inverse_one_sub_eq_zero_of_isStablePerturbation {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa))
    (hstab : IsStablePerturbation a aPlus (a + δa)) :
    (a + δa) * Ring.inverse (1 + aPlus * δa) * (1 - aPlus * a) = 0 :=
  ((stablePerturbation_tfae haPlus hu).out 2 3).mp hstab

/-- Equivalence between `IsStablePerturbation a aPlus (a + δa)` and
$(a + \delta a)(1 + a^+ \delta a)^{-1}(1 - a^+ a) = 0$. -/
theorem isStablePerturbation_iff_add_mul_inverse_one_sub_eq_zero {a aPlus δa : R}
    (haPlus : IsSemigroupInverse a aPlus) (hu : IsUnit (1 + aPlus * δa)) :
    IsStablePerturbation a aPlus (a + δa) ↔
      (a + δa) * Ring.inverse (1 + aPlus * δa) * (1 - aPlus * a) = 0 :=
  (stablePerturbation_tfae haPlus hu).out 2 3

end StablePerturbation

end Ring

namespace Matrix

section ConcreteWitnesses

/-- Non-degenerate intended-domain witness in $M_2(\mathbb{Q})$: $a$ and $a^+$ are non-commuting,
non-unit, non-zero matrices with `IsSemigroupInverse a aPlus` and $s = a^+ a + a a^+ - 1$
invertible, yielding `IsGroupInvertible a`. -/
theorem ratWitnessGroupInv :
    let a : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 1 0 0 0
    let aPlus : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 1 2 3 6
    a ≠ 0 ∧ ¬ IsUnit a ∧ aPlus ≠ a ∧
      IsSemigroupInverse a aPlus ∧ IsUnit (aPlus * a + a * aPlus - 1) ∧
      IsGroupInvertible a := by
  set a : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 1 0 0 0
  set aPlus : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 1 2 3 6
  have ha0 : a ≠ 0 := by
    intro h; have h0 := congrFun₂ h 0 0; simp [a] at h0
  have hnu : ¬ IsUnit a := by
    rintro ⟨u, hu⟩
    have hmul : a * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by rw [← hu]; exact u.mul_inv
    have h11 := congrFun₂ hmul 1 1
    simp only [a, twoByTwo_apply_one_zero, twoByTwo_apply_one_one, Matrix.mul_apply,
      Fin.sum_univ_two, zero_mul, add_zero, Matrix.one_apply_eq] at h11
    norm_num at h11
  have hne : aPlus ≠ a := by
    intro h; have h01 := congrFun₂ h 0 1; simp [a, aPlus] at h01
  have haPlus : IsSemigroupInverse a aPlus := by
    rw [isSemigroupInverse_iff]
    refine ⟨?_, ?_⟩ <;>
      · simp only [a, aPlus, twoByTwo_mul, twoByTwo_inj]
        norm_num
  have hs : IsUnit (aPlus * a + a * aPlus - 1) := by
    have hmul : (aPlus * a + a * aPlus - 1) *
        twoByTwo (1 / 7 : ℚ) (2 / 7) (3 / 7) (-1 / 7) = 1 := by
      simp only [a, aPlus, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_sub, twoByTwo_inj]
      norm_num
    have hmul' : twoByTwo (1 / 7 : ℚ) (2 / 7) (3 / 7) (-1 / 7) *
        (aPlus * a + a * aPlus - 1) = 1 := by
      simp only [a, aPlus, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_sub, twoByTwo_inj]
      norm_num
    exact ⟨⟨aPlus * a + a * aPlus - 1,
      twoByTwo (1 / 7 : ℚ) (2 / 7) (3 / 7) (-1 / 7), hmul, hmul'⟩, rfl⟩
  exact ⟨ha0, hnu, hne, haPlus, hs,
    Ring.isGroupInvertible_of_isSemigroupInverse_of_isUnit haPlus hs⟩

/-- Non-degenerate intended-domain witness in $M_2(\mathbb{Q})$: non-commuting `a`, `δa` with
`IsGroupInvertible a`, `IsUnit (1 + drazinInverse a * δa)`, and
`IsStablePerturbation a (drazinInverse a) (a + δa)`, together with a negative witness showing
`δaBad` violates stability despite `1 + drazinInverse a * δaBad` being a unit. -/
theorem ratWitnessPertStable :
    let a : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 1 0 0 0
    let δa : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 2 15 4 20
    let δaBad : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 0 0 0 1
    IsGroupInvertible a ∧ IsUnit (1 + drazinInverse a * δa) ∧
      Ring.IsStablePerturbation a (drazinInverse a) (a + δa) ∧
      (IsUnit (1 + drazinInverse a * δaBad) ∧
        ¬ Ring.IsStablePerturbation a (drazinInverse a) (a + δaBad)) := by
  set a : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 1 0 0 0
  set δa : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 2 15 4 20
  set δaBad : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 0 0 0 1
  have ha_idem : IsIdempotentElem a := by
    rw [IsIdempotentElem]; simp only [a, twoByTwo_mul, twoByTwo_inj]; norm_num
  have ha : IsGroupInvertible a := ha_idem.isGroupInvertible
  have haInv : drazinInverse a = a := ha_idem.drazinInverse_eq_self
  have hu : IsUnit (1 + drazinInverse a * δa) := by
    rw [haInv]
    have h1 : (1 + a * δa) * twoByTwo (1 / 3 : ℚ) (-5) 0 1 = 1 := by
      simp only [a, δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]; norm_num
    have h2 : twoByTwo (1 / 3 : ℚ) (-5) 0 1 * (1 + a * δa) = 1 := by
      simp only [a, δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]; norm_num
    exact ⟨⟨1 + a * δa, twoByTwo (1 / 3 : ℚ) (-5) 0 1, h1, h2⟩, rfl⟩
  have hstab : Ring.IsStablePerturbation a (drazinInverse a) (a + δa) := by
    rw [Ring.isStablePerturbation_iff_one_sub_mul_inverse_add_eq_zero
      ha.isSemigroupInverse_drazinInverse hu]
    have hv : IsUnit (1 + δa * drazinInverse a) :=
      (Ring.isUnit_one_add_mul_comm_iff δa (drazinInverse a)).mpr hu
    have hvInv : Ring.inverse (1 + δa * drazinInverse a) = twoByTwo (1 / 3 : ℚ) 0 (-4 / 3) 1 := by
      have h1 : (1 + δa * drazinInverse a) * twoByTwo (1 / 3 : ℚ) 0 (-4 / 3) 1 = 1 := by
        rw [haInv]; simp only [a, δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]
        norm_num
      calc Ring.inverse (1 + δa * drazinInverse a)
          = Ring.inverse (1 + δa * drazinInverse a) *
              ((1 + δa * drazinInverse a) * twoByTwo (1 / 3 : ℚ) 0 (-4 / 3) 1) := by
            rw [h1, mul_one]
        _ = twoByTwo (1 / 3 : ℚ) 0 (-4 / 3) 1 := by
            rw [← mul_assoc, Ring.inverse_mul_cancel _ hv, one_mul]
    rw [hvInv, haInv]
    simp only [a, δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_sub, twoByTwo_add]
    norm_num
  have huBad : IsUnit (1 + drazinInverse a * δaBad) := by
    have h1 : 1 + drazinInverse a * δaBad = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [haInv]; simp only [a, δaBad, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]
      norm_num
    rw [h1]; exact isUnit_one
  have hnotStab : ¬ Ring.IsStablePerturbation a (drazinInverse a) (a + δaBad) := by
    rw [Ring.isStablePerturbation_iff_one_sub_mul_inverse_add_eq_zero
      ha.isSemigroupInverse_drazinInverse huBad]
    have hvBad : 1 + δaBad * drazinInverse a = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      rw [haInv]; simp only [a, δaBad, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]
      norm_num
    rw [hvBad, Ring.inverse_one, mul_one, haInv]
    intro hzero
    have h11 := congrFun₂ hzero 1 1
    simp [a, δaBad] at h11
  exact ⟨ha, hu, hstab, huBad, hnotStab⟩

end ConcreteWitnesses

end Matrix

end Papers.arxiv_1210_1627
