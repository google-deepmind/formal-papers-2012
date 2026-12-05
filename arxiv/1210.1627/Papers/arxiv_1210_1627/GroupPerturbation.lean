module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fapeng Du and Yifeng Xue, "The perturbation of the group inverse under the stable perturbation
in a unital ring", arXiv:1210.1627v1 (2012-10-05), https://arxiv.org/abs/1210.1627v1. Original
paper copyright (c) 2012 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1210_1627.Lemmas

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.TFAE

/-!
# Stable Perturbations of Group Inverses

Formalizes the first part of Section 3 of Du and Xue, "The perturbation of the group inverse under
the stable perturbation in a unital ring" (`arXiv:1210.1627v1`). All declarations reside inside
`namespace Papers.arxiv_1210_1627`:

1. **Auxiliary perturbation elements**: `Ring.pertPhi`, `Ring.pertB`, `Ring.pertC`, `Ring.pertD`,
   and `Ring.pertK`, together with inversion and similarity identities.
2. **Forward group-inverse perturbation**: `Ring.isDrazinInverseOf_pertB_mul`,
   `Ring.isGroupInvertible_pertB_mul`, `Ring.drazinInverse_pertB_mul` (Lemma 3.1),
   `Ring.isDrazinInverseOf_perturbation`, `Ring.isGroupInvertible_of_isStablePerturbation`, and
   `Ring.drazinInverse_of_isStablePerturbation` (Theorem 3.2).
3. **Projective and stable-perturbation equivalence**: `Ring.perturbation_tfae` (Proposition 3.3)
   and `Ring.isUnit_pertK_iff_isStablePerturbation_and_isUnit`, with an explicit $M_2(\mathbb{Q})$
   witness `Matrix.ratWitnessGroupPerturbation`.

## Main declarations

All declarations below live inside `namespace Papers.arxiv_1210_1627`.

- `Ring.pertPhi`, `Ring.pertB`, `Ring.pertC`, `Ring.pertD`, `Ring.pertK`.
- `Ring.isDrazinInverseOf_pertB_mul`, `Ring.isGroupInvertible_pertB_mul`,
  `Ring.drazinInverse_pertB_mul`.
- `Ring.isDrazinInverseOf_perturbation`, `Ring.isGroupInvertible_of_isStablePerturbation`,
  `Ring.drazinInverse_of_isStablePerturbation`.
- `Ring.perturbation_tfae`, `Ring.isUnit_pertK_iff_isStablePerturbation_and_isUnit`.
- `Matrix.ratWitnessGroupPerturbation`.

## Source correspondence

- Section 3:
  - Auxiliary operators: `Ring.pertPhi`, `Ring.pertB`, `Ring.pertC`, `Ring.pertD`, `Ring.pertK`.
  - Lemma 3.1: `Ring.isDrazinInverseOf_pertB_mul`, `Ring.isGroupInvertible_pertB_mul`,
    `Ring.drazinInverse_pertB_mul`.
  - Theorem 3.2: `Ring.isDrazinInverseOf_perturbation`,
    `Ring.isGroupInvertible_of_isStablePerturbation`, `Ring.drazinInverse_of_isStablePerturbation`.
  - Proposition 3.3: `Ring.perturbation_tfae`,
    `Ring.isUnit_pertK_iff_isStablePerturbation_and_isUnit`.
-/

@[expose] public section

namespace Papers.arxiv_1210_1627

namespace Ring

section PerturbationDefs

variable {R : Type*} [Ring R]

/-- Auxiliary perturbation operator
$\Phi(a) = 1 + \delta a \, a^\pi \delta a ((1 + a^\# \delta a)^{-1} a^\#)^2$. -/
noncomputable def pertPhi (a δa : R) : R :=
  1 + δa * drazinSpectralIdempotent a * δa *
    (Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) ^ 2

/-- Definitional unfolding of `Ring.pertPhi`. -/
theorem pertPhi_def (a δa : R) :
    pertPhi a δa = 1 + δa * drazinSpectralIdempotent a * δa *
      (Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) ^ 2 := rfl

/-- Auxiliary perturbation operator $B = \Phi(a)(1 + \delta a \, a^\#)$. -/
noncomputable def pertB (a δa : R) : R :=
  pertPhi a δa * (1 + δa * drazinInverse a)

/-- Definitional unfolding of `Ring.pertB`. -/
theorem pertB_def (a δa : R) :
    pertB a δa = pertPhi a δa * (1 + δa * drazinInverse a) := rfl

/-- Similarity generator $C(a) = a^\pi \delta a (1 + a^\# \delta a)^{-1} a^\#$. -/
noncomputable def pertC (a δa : R) : R :=
  drazinSpectralIdempotent a * δa * Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a

/-- Definitional unfolding of `Ring.pertC`. -/
theorem pertC_def (a δa : R) :
    pertC a δa = drazinSpectralIdempotent a * δa *
      Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a := rfl

/-- Auxiliary operator $D(a) = (1 + a^\# \delta a)^{-1} a^\# \Phi(a)^{-1}$. -/
noncomputable def pertD (a δa : R) : R :=
  Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a * Ring.inverse (pertPhi a δa)

/-- Definitional unfolding of `Ring.pertD`. -/
theorem pertD_def (a δa : R) :
    pertD a δa = Ring.inverse (1 + drazinInverse a * δa) *
      drazinInverse a * Ring.inverse (pertPhi a δa) := rfl

/-- Projection mismatch operator $K(a, \bar{a}) = \bar{a} \bar{a}^\# + a a^\# - 1$. -/
noncomputable def pertK (a barA : R) : R :=
  barA * drazinInverse barA + a * drazinInverse a - 1

/-- Definitional unfolding of `Ring.pertK`. -/
theorem pertK_def (a barA : R) :
    pertK a barA = barA * drazinInverse barA + a * drazinInverse a - 1 := rfl

end PerturbationDefs

section SharedAlgebraHelpers

variable {R : Type*} [Ring R]

/-- An element admitting both a left inverse and a right inverse in a ring is a unit. -/
theorem isUnit_of_left_of_right_inv {x l r : R} (hl : l * x = 1) (hr : x * r = 1) : IsUnit x := by
  have hrl : r = l := by
    calc r = (l * x) * r := by rw [hl, one_mul]
      _ = l * (x * r) := mul_assoc _ _ _
      _ = l := by rw [hr, mul_one]
  exact ⟨⟨x, l, hrl ▸ hr, hl⟩, rfl⟩

/-- Multiplicative anti-distributivity of `Ring.inverse` for units: $(x y)^{-1} = y^{-1} x^{-1}$. -/
theorem ringInverse_mul {x y : R} (hx : IsUnit x) (hy : IsUnit y) :
    Ring.inverse (x * y) = Ring.inverse y * Ring.inverse x := by
  calc Ring.inverse (x * y)
      = Ring.inverse (x * y) * ((x * y) * (Ring.inverse y * Ring.inverse x)) := by
        rw [mul_assoc x, ← mul_assoc y, Ring.mul_inverse_cancel y hy, one_mul,
          Ring.mul_inverse_cancel x hx, mul_one]
    _ = Ring.inverse y * Ring.inverse x := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ (hx.mul hy), one_mul]

private lemma drazinInverse_mul_drazinInverse_eq {a : R} :
    drazinInverse a * drazinInverse a * a = drazinInverse a := by
  rw [mul_assoc, (commute_drazinInverse a).symm.eq, ← mul_assoc, drazinInverse_mul_self]

private lemma drazinInverse_mul_idemp_eq {a : R} :
    drazinInverse a * (a * drazinInverse a) = drazinInverse a := by
  rw [← mul_assoc, drazinInverse_mul_self]

private lemma idemp_mul_drazinInverse_eq {a : R} :
    (a * drazinInverse a) * drazinInverse a = drazinInverse a := by
  rw [(commute_drazinInverse a).eq, drazinInverse_mul_self]

private lemma isIdempotentElem_mul_drazinInverse {a : R} (ha : IsGroupInvertible a) :
    IsIdempotentElem (a * drazinInverse a) :=
  ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right

private lemma idemp_mul_idemp_eq {a : R} (ha : IsGroupInvertible a) :
    (a * drazinInverse a) * (a * drazinInverse a) = a * drazinInverse a :=
  (isIdempotentElem_mul_drazinInverse ha).eq

private lemma idemp_mul_eq {a : R} (ha : IsGroupInvertible a) :
    (a * drazinInverse a) * a = a :=
  IsGroupInvertible.mul_drazinInverse_mul ha

private lemma mul_idemp_eq {a : R} (ha : IsGroupInvertible a) :
    a * (a * drazinInverse a) = a := by
  calc a * (a * drazinInverse a) = a * (drazinInverse a * a) := by
        rw [(commute_drazinInverse a).eq]
    _ = a := by rw [← mul_assoc, IsGroupInvertible.mul_drazinInverse_mul ha]

/-- $\Phi(a) a^\pi = a^\pi$ unconditionally. -/
theorem pertPhi_mul_drazinSpectralIdempotent (a δa : R) :
    pertPhi a δa * drazinSpectralIdempotent a = drazinSpectralIdempotent a := by
  rw [pertPhi_def, add_mul, one_mul, sq]
  simp only [mul_assoc, drazinInverse_mul_drazinSpectralIdempotent, mul_zero, add_zero]

/-- $a^\pi C(a) = C(a)$ unconditionally. -/
theorem drazinSpectralIdempotent_mul_pertC (a δa : R) :
    drazinSpectralIdempotent a * pertC a δa = pertC a δa := by
  rw [pertC_def]
  simp only [← mul_assoc, (isIdempotentElem_drazinSpectralIdempotent a).eq]

/-- $C(a) a^\pi = 0$ unconditionally. -/
theorem pertC_mul_drazinSpectralIdempotent (a δa : R) :
    pertC a δa * drazinSpectralIdempotent a = 0 := by
  rw [pertC_def, mul_assoc _ (drazinInverse a), drazinInverse_mul_drazinSpectralIdempotent,
    mul_zero]

/-- $C(a)^2 = 0$ unconditionally. -/
theorem pertC_sq_eq_zero (a δa : R) : pertC a δa * pertC a δa = 0 := by
  calc pertC a δa * pertC a δa
      = pertC a δa * (drazinSpectralIdempotent a * pertC a δa) := by
        rw [drazinSpectralIdempotent_mul_pertC]
    _ = 0 := by rw [← mul_assoc, pertC_mul_drazinSpectralIdempotent, zero_mul]

/-- $(1 + C(a))(1 - C(a)) = 1$ unconditionally. -/
theorem one_add_pertC_mul_one_sub_pertC (a δa : R) :
    (1 + pertC a δa) * (1 - pertC a δa) = 1 := by
  calc (1 + pertC a δa) * (1 - pertC a δa) = 1 - pertC a δa * pertC a δa := by noncomm_ring
    _ = 1 := by rw [pertC_sq_eq_zero, sub_zero]

/-- $(1 - C(a))(1 + C(a)) = 1$ unconditionally. -/
theorem one_sub_pertC_mul_one_add_pertC (a δa : R) :
    (1 - pertC a δa) * (1 + pertC a δa) = 1 := by
  calc (1 - pertC a δa) * (1 + pertC a δa) = 1 - pertC a δa * pertC a δa := by noncomm_ring
    _ = 1 := by rw [pertC_sq_eq_zero, sub_zero]

/-- Conjugation by inverse pair $u, v$ ($u v = v u = 1$) transfers index-$1$ Drazin inverses. -/
theorem isDrazinInverseOf_conj_one {x y u v : R}
    (huv : u * v = 1) (hvu : v * u = 1) (hy : IsDrazinInverseOf (v * x * u) y 1) :
    IsDrazinInverseOf x (u * y * v) 1 := by
  rw [isDrazinInverseOf_iff, pow_one] at hy ⊢
  have h1 : x * (u * y * v) = u * ((v * x * u) * y) * v := by
    calc x * (u * y * v) = (u * v) * x * (u * y * v) := by rw [huv, one_mul]
      _ = u * ((v * x * u) * y) * v := by simp only [mul_assoc]
  have h2 : (u * y * v) * x = u * (y * (v * x * u)) * v := by
    calc (u * y * v) * x = (u * y * v) * x * (u * v) := by rw [huv, mul_one]
      _ = u * (y * (v * x * u)) * v := by simp only [mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy, h1, h2, hy.1.eq]
  · calc (u * y * v) * x * (u * y * v)
        = (u * (y * (v * x * u)) * v) * (u * y * v) := by rw [h2]
      _ = u * (y * (v * x * u) * ((v * u) * y)) * v := by simp only [mul_assoc]
      _ = u * (y * (v * x * u) * y) * v := by rw [hvu, one_mul]
      _ = u * y * v := by rw [hy.2.1]
  · calc x * (u * y * v) * x
        = (u * ((v * x * u) * y) * v) * x := by rw [h1]
      _ = (u * ((v * x * u) * y) * v) * (x * (u * v)) := by rw [huv, mul_one]
      _ = u * ((v * x * u) * y * (v * x * u)) * v := by simp only [mul_assoc]
      _ = u * (v * x * u) * v := by rw [hy.2.2]
      _ = x := by
          calc u * (v * x * u) * v = (u * v) * x * (u * v) := by simp only [mul_assoc]
            _ = x := by rw [huv, one_mul, mul_one]

/-- Inverse conjugation by $u, v$ ($u v = v u = 1$) transfers index-$1$ Drazin inverses. -/
theorem isDrazinInverseOf_unconj_one {x y u v : R}
    (huv : u * v = 1) (hvu : v * u = 1) (hy : IsDrazinInverseOf x y 1) :
    IsDrazinInverseOf (v * x * u) (v * y * u) 1 := by
  have huxv : u * (v * x * u) * v = x := by
    calc u * (v * x * u) * v = (u * v) * x * (u * v) := by simp only [mul_assoc]
      _ = x := by rw [huv, one_mul, mul_one]
  exact isDrazinInverseOf_conj_one hvu huv (huxv.symm ▸ hy)

private lemma pertB_mul_spectral (a δa : R) :
    pertB a δa * drazinSpectralIdempotent a = drazinSpectralIdempotent a := by
  rw [pertB_def, mul_assoc, add_mul, one_mul, mul_assoc δa,
    drazinInverse_mul_drazinSpectralIdempotent, mul_zero, add_zero,
    pertPhi_mul_drazinSpectralIdempotent]

private lemma isUnit_pertB {a δa : R}
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa)) :
    IsUnit (pertB a δa) := by
  rw [pertB_def]
  exact hphi.mul ((isUnit_one_add_mul_comm_iff δa (drazinInverse a)).mpr hu)

private lemma ringInverse_pertB_mul_spectral {a δa : R}
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa)) :
    Ring.inverse (pertB a δa) * drazinSpectralIdempotent a = drazinSpectralIdempotent a := by
  have hb := isUnit_pertB hu hphi
  calc Ring.inverse (pertB a δa) * drazinSpectralIdempotent a
      = Ring.inverse (pertB a δa) * (pertB a δa * drazinSpectralIdempotent a) := by
        rw [pertB_mul_spectral]
    _ = drazinSpectralIdempotent a := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hb, one_mul]

private lemma drazinInverse_mul_ringInverse_pertB_mul_idemp {a δa : R}
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa)) :
    drazinInverse a * Ring.inverse (pertB a δa) * (a * drazinInverse a) =
      drazinInverse a * Ring.inverse (pertB a δa) := by
  rw [← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse, mul_sub, mul_one, mul_assoc,
    ringInverse_pertB_mul_spectral hu hphi, drazinInverse_mul_drazinSpectralIdempotent, sub_zero]

private lemma one_sub_pertC_eq_peirce {a δa : R}
    (hu : IsUnit (1 + drazinInverse a * δa)) :
    1 - pertC a δa = a * drazinInverse a +
      drazinSpectralIdempotent a * Ring.inverse (1 + δa * drazinInverse a) := by
  have hvinv : Ring.inverse (1 + δa * drazinInverse a) =
      1 - δa * Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a :=
    ringInverse_one_add_mul hu
  rw [pertC_def, ← one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse, hvinv]
  noncomm_ring

/-- Peirce upper-triangular reduction of $\bar{a}$ under similarity $1 + C(a)$:
$(1 - C(a)) \bar{a} (1 + C(a)) = P (B a) P + P \delta a (1 - P)$ for $P = a a^\#$. -/
theorem one_sub_pertC_conj_add_eq {a δa : R} (ha : IsGroupInvertible a)
    (hu : IsUnit (1 + drazinInverse a * δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    (1 - pertC a δa) * (a + δa) * (1 + pertC a δa) =
      (a * drazinInverse a) * (pertB a δa * a) * (a * drazinInverse a) +
        (a * drazinInverse a) * δa * (1 - a * drazinInverse a) := by
  set p := a * drazinInverse a
  have h1 : a * drazinInverse a * a = a := IsGroupInvertible.mul_drazinInverse_mul ha
  have hp_idem : p * p = p :=
    (ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right).eq
  have ha_p : a * p = a := by
    calc a * (a * drazinInverse a) = a * (drazinInverse a * a) := by
          rw [(commute_drazinInverse a).eq]
      _ = a := by rw [← mul_assoc, h1]
  have hdraz_p : drazinInverse a * p = drazinInverse a := drazinInverse_mul_idemp_eq
  have hv0 : (1 - a * drazinInverse a) * Ring.inverse (1 + δa * drazinInverse a) * (a + δa) = 0 :=
    one_sub_mul_inverse_add_eq_zero_of_isStablePerturbation ha.isSemigroupInverse_drazinInverse hu
      hstab
  have hleft : (1 - pertC a δa) * (a + δa) = p * (a + δa) := by
    rw [one_sub_pertC_eq_peirce hu, add_mul, drazinSpectralIdempotent_def, mul_assoc, hv0,
      add_zero]
  have hpa_bar : p * (a + δa) * Ring.inverse (1 + drazinInverse a * δa) = a := by
    set uInv := Ring.inverse (1 + drazinInverse a * δa)
    have hsum : drazinInverse a * a + drazinInverse a * δa =
        (1 + drazinInverse a * δa) - drazinSpectralIdempotent a := by
      rw [drazinSpectralIdempotent_eq_one_sub_mul_left]; noncomm_ring
    calc p * (a + δa) * uInv
        = a * (drazinInverse a * a + drazinInverse a * δa) * uInv := by
          simp only [p]; noncomm_ring
      _ = a * ((1 + drazinInverse a * δa) - drazinSpectralIdempotent a) * uInv := by rw [hsum]
      _ = a * ((1 + drazinInverse a * δa) * uInv) -
            (a * drazinSpectralIdempotent a) * uInv := by noncomm_ring
      _ = a := by
          rw [Ring.mul_inverse_cancel _ hu, mul_one,
            IsGroupInvertible.mul_drazinSpectralIdempotent ha, zero_mul, sub_zero]
  have hshift : (1 + drazinInverse a * δa) * p =
      drazinInverse a * (1 + δa * drazinInverse a) * a := by
    calc (1 + drazinInverse a * δa) * (a * drazinInverse a)
        = (1 + drazinInverse a * δa) * (drazinInverse a * a) := by
          rw [(commute_drazinInverse a).eq]
      _ = drazinInverse a * (1 + δa * drazinInverse a) * a := by noncomm_ring
  calc (1 - pertC a δa) * (a + δa) * (1 + pertC a δa)
      = p * (a + δa) * (1 + pertC a δa) := by rw [hleft]
    _ = p * (a + δa) + p * ((a + δa) * drazinSpectralIdempotent a) * δa *
          Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a := by
        rw [mul_add, mul_one, pertC_def]; simp only [mul_assoc]
    _ = p * (a + δa) + p * δa * drazinSpectralIdempotent a * δa *
          Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a := by
        have hbar_pi : (a + δa) * drazinSpectralIdempotent a = δa * drazinSpectralIdempotent a := by
          rw [add_mul, IsGroupInvertible.mul_drazinSpectralIdempotent ha, zero_add]
        rw [hbar_pi]; simp only [mul_assoc]
    _ = p * δa * (1 - p) +
          p * ((a + δa) + δa * drazinSpectralIdempotent a * δa *
            Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) * p := by
        have hpa_idem : p * (a + δa) = p * (a * p) + p * δa * (1 - p + p) := by
          rw [ha_p, sub_add_cancel, mul_one, mul_add]
        calc p * (a + δa) + p * δa * drazinSpectralIdempotent a * δa *
                Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a
            = p * (a * p) + p * δa * (1 - p + p) + p * δa * drazinSpectralIdempotent a * δa *
                Ring.inverse (1 + drazinInverse a * δa) * (drazinInverse a * p) := by
              rw [hpa_idem, hdraz_p]
          _ = p * δa * (1 - p) + p * ((a + δa) + δa * drazinSpectralIdempotent a * δa *
                Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) * p := by
              noncomm_ring
    _ = p * δa * (1 - p) +
          p * (p * (a + δa) * Ring.inverse (1 + drazinInverse a * δa) +
            δa * drazinSpectralIdempotent a * δa * Ring.inverse (1 + drazinInverse a * δa) *
              drazinInverse a * Ring.inverse (1 + drazinInverse a * δa)) *
            ((1 + drazinInverse a * δa) * p) := by
        have hpa_sum : p * ((a + δa) + δa * drazinSpectralIdempotent a * δa *
              Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) =
            p * (p * (a + δa) + δa * drazinSpectralIdempotent a * δa *
              Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) := by
          rw [mul_add, mul_add (p : R) (p * (a + δa)), ← mul_assoc p p, hp_idem]
        calc p * δa * (1 - p) + p * ((a + δa) + δa * drazinSpectralIdempotent a * δa *
                Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) * p
            = p * δa * (1 - p) + p * (p * (a + δa) + δa * drazinSpectralIdempotent a * δa *
                  Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) *
                (Ring.inverse (1 + drazinInverse a * δa) * (1 + drazinInverse a * δa)) * p := by
              rw [Ring.inverse_mul_cancel _ hu, mul_one, hpa_sum]
          _ = p * δa * (1 - p) +
                p * (p * (a + δa) * Ring.inverse (1 + drazinInverse a * δa) +
                  δa * drazinSpectralIdempotent a * δa * Ring.inverse (1 + drazinInverse a * δa) *
                    drazinInverse a * Ring.inverse (1 + drazinInverse a * δa)) *
                  ((1 + drazinInverse a * δa) * p) := by noncomm_ring
    _ = p * δa * (1 - p) + p * pertPhi a δa * (1 + δa * drazinInverse a) * a := by
        rw [hpa_bar, hshift]
        have ha_draz : a * drazinInverse a = p := rfl
        have hstep : p * (a + δa * drazinSpectralIdempotent a * δa *
              Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a *
              Ring.inverse (1 + drazinInverse a * δa)) *
            (drazinInverse a * (1 + δa * drazinInverse a) * a) =
            p * pertPhi a δa * (1 + δa * drazinInverse a) * a := by
          calc p * (a + δa * drazinSpectralIdempotent a * δa *
                  Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a *
                  Ring.inverse (1 + drazinInverse a * δa)) *
                (drazinInverse a * (1 + δa * drazinInverse a) * a)
              = p * a * drazinInverse a * (1 + δa * drazinInverse a) * a +
                  p * (δa * drazinSpectralIdempotent a * δa *
                    (Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) ^ 2) *
                    (1 + δa * drazinInverse a) * a := by
                  rw [sq]; noncomm_ring
            _ = p * (1 + δa * drazinSpectralIdempotent a * δa *
                    (Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) ^ 2) *
                  (1 + δa * drazinInverse a) * a := by
                  rw [mul_assoc p a (drazinInverse a), ha_draz, hp_idem]; noncomm_ring
            _ = p * pertPhi a δa * (1 + δa * drazinInverse a) * a := by rw [← pertPhi_def]
        rw [hstep]
    _ = p * (pertB a δa * a) * p + p * δa * (1 - p) := by
        rw [pertB_def, add_comm]
        have hright : p * (pertPhi a δa * (1 + δa * drazinInverse a) * a) * p =
            p * pertPhi a δa * (1 + δa * drazinInverse a) * a := by
          calc p * (pertPhi a δa * (1 + δa * drazinInverse a) * a) * p
              = (p * (pertPhi a δa * (1 + δa * drazinInverse a))) * (a * p) := by
                simp only [mul_assoc]
            _ = p * pertPhi a δa * (1 + δa * drazinInverse a) * a := by
                rw [ha_p]; simp only [mul_assoc]
        rw [hright]

end SharedAlgebraHelpers

section PerturbationForward

variable {R : Type*} [Ring R]

/-- Explicit index-$1$ Drazin (group) inverse certificate for $B a$: if $a^\#$,
$(1 + a^\# \delta a)^{-1}$, and $\Phi(a)^{-1}$ exist, then
$B a a^\# B^{-1} a^\# B^{-1}$ is an index-$1$ Drazin inverse of $B a$
($B = \mathrm{pertB}\ a\ \delta a$). -/
theorem isDrazinInverseOf_pertB_mul {a δa : R} (ha : IsGroupInvertible a)
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa)) :
    let b := pertB a δa
    IsDrazinInverseOf (b * a)
      (b * a * drazinInverse a * Ring.inverse b * drazinInverse a * Ring.inverse b) 1 := by
  set b := pertB a δa
  set bInv := Ring.inverse b
  set p := a * drazinInverse a
  set x := b * a * drazinInverse a * bInv * drazinInverse a * bInv
  have hb : IsUnit b := isUnit_pertB hu hphi
  have hbbInv : b * bInv = 1 := Ring.mul_inverse_cancel b hb
  have hbInvb : bInv * b = 1 := Ring.inverse_mul_cancel b hb
  have hp_idem : IsIdempotentElem p := isIdempotentElem_mul_drazinInverse ha
  have hp_a : p * a = a := idemp_mul_eq ha
  have ha_p : a * p = a := mul_idemp_eq ha
  have hb_one_sub : b * (1 - p) = 1 - p := by
    rw [← drazinSpectralIdempotent_def]; exact pertB_mul_spectral a δa
  have hbInv_one_sub : bInv * (1 - p) = 1 - p := by
    calc bInv * (1 - p) = bInv * (b * (1 - p)) := by rw [hb_one_sub]
      _ = 1 - p := by rw [← mul_assoc, hbInvb, one_mul]
  have hp_b_p : p * b * p = p * b := by
    calc p * b * p = p * b - p * (b * (1 - p)) := by noncomm_ring
      _ = p * b := by rw [hb_one_sub, mul_sub, mul_one, hp_idem.eq, sub_self, sub_zero]
  have hp_bInv_p : p * bInv * p = p * bInv := by
    calc p * bInv * p = p * bInv - p * (bInv * (1 - p)) := by noncomm_ring
      _ = p * bInv := by rw [hbInv_one_sub, mul_sub, mul_one, hp_idem.eq, sub_self, sub_zero]
  have hba_x : (b * a) * x = b * p * bInv := by
    have hmid : a * b * p * bInv = a := by
      calc a * b * p * bInv = (a * p) * b * p * bInv := by rw [ha_p]
        _ = a * (p * b * p) * bInv := by simp only [mul_assoc]
        _ = a * p * (b * bInv) := by rw [hp_b_p]; simp only [mul_assoc]
        _ = a := by rw [hbbInv, mul_one, ha_p]
    calc (b * a) * (b * a * drazinInverse a * bInv * drazinInverse a * bInv)
        = b * (a * b * p * bInv) * drazinInverse a * bInv := by simp only [p, mul_assoc]
      _ = b * p * bInv := by rw [hmid]; simp only [p, mul_assoc]
  have hx_ba : x * (b * a) = b * p * bInv := by
    calc (b * a * drazinInverse a * bInv * drazinInverse a * bInv) * (b * a)
        = b * p * bInv * (drazinInverse a * (bInv * b) * a) := by simp only [p, mul_assoc]
      _ = b * p * bInv * p := by
          rw [hbInvb, mul_one, (commute_drazinInverse a).symm.eq]
      _ = b * (p * bInv * p) := by simp only [mul_assoc]
      _ = b * p * bInv := by rw [hp_bInv_p]; simp only [mul_assoc]
  rw [isDrazinInverseOf_iff, pow_one]
  refine ⟨hba_x.trans hx_ba.symm, ?_, ?_⟩
  · calc x * (b * a) * x
        = (b * p * bInv) * (b * a * drazinInverse a * bInv * drazinInverse a * bInv) := by
          rw [hx_ba]
      _ = b * (p * (bInv * b) * p) * bInv * drazinInverse a * bInv := by simp only [p, mul_assoc]
      _ = b * p * bInv * drazinInverse a * bInv := by
          rw [hbInvb, mul_one, hp_idem.eq]
      _ = x := by simp only [x, p, mul_assoc]
  · calc (b * a) * x * (b * a)
        = b * p * (bInv * b) * a := by rw [hba_x]; simp only [mul_assoc]
      _ = b * a := by rw [hbInvb, mul_one, mul_assoc b p a, hp_a]

/-- If $a^\#$, $(1 + a^\# \delta a)^{-1}$, and $\Phi(a)^{-1}$ exist in $R$, then $B a$ is
group invertible for $B = \Phi(a)(1 + \delta a \, a^\#)$. -/
theorem isGroupInvertible_pertB_mul {a δa : R} (ha : IsGroupInvertible a)
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa)) :
    IsGroupInvertible (pertB a δa * a) :=
  ⟨_, isDrazinInverseOf_pertB_mul ha hu hphi⟩

/-- If $a^\#$, $(1 + a^\# \delta a)^{-1}$, and $\Phi(a)^{-1}$ exist in $R$, then
$(B a)^\# = B a a^\# B^{-1} a^\# B^{-1}$ for $B = \Phi(a)(1 + \delta a \, a^\#)$. -/
theorem drazinInverse_pertB_mul {a δa : R} (ha : IsGroupInvertible a)
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa)) :
    let b := pertB a δa
    drazinInverse (b * a) =
      b * a * drazinInverse a * Ring.inverse b * drazinInverse a * Ring.inverse b :=
  (isDrazinInverseOf_pertB_mul ha hu hphi).eq_drazinInverse.symm

private lemma isDrazinInverseOf_peirceCorner_pertB_mul {a δa : R}
    (ha : IsGroupInvertible a) (hu : IsUnit (1 + drazinInverse a * δa))
    (hphi : IsUnit (pertPhi a δa)) :
    let p := a * drazinInverse a
    IsDrazinInverseOf (p * (pertB a δa * a) * p) (pertD a δa) 1 ∧
      (p * (pertB a δa * a) * p) * pertD a δa * δa * (1 - p) = p * δa * (1 - p) := by
  set p := a * drazinInverse a
  set b := pertB a δa
  set bInv := Ring.inverse b
  set y := drazinInverse a * bInv
  have hb : IsUnit b := isUnit_pertB hu hphi
  have hbbInv : b * bInv = 1 := Ring.mul_inverse_cancel b hb
  have hbInvb : bInv * b = 1 := Ring.inverse_mul_cancel b hb
  have hp_idem : IsIdempotentElem p := isIdempotentElem_mul_drazinInverse ha
  have hp_a : p * a = a := idemp_mul_eq ha
  have ha_p : a * p = a := mul_idemp_eq ha
  have hb_one_sub : b * (1 - p) = 1 - p := by
    rw [← drazinSpectralIdempotent_def]; exact pertB_mul_spectral a δa
  have hp_b_p : p * b * p = p * b := by
    calc p * b * p = p * b - p * (b * (1 - p)) := by noncomm_ring
      _ = p * b := by rw [hb_one_sub, mul_sub, mul_one, hp_idem.eq, sub_self, sub_zero]
  have hy_eq : pertD a δa = y := by
    have hv : IsUnit (1 + δa * drazinInverse a) :=
      (isUnit_one_add_mul_comm_iff (drazinInverse a) δa).mp hu
    rw [pertD_def, ringInverse_one_add_mul_left hv]
    simp only [y, bInv, b, pertB_def, ringInverse_mul hphi hv, mul_assoc]
  have hy_p : y * p = y := drazinInverse_mul_ringInverse_pertB_mul_idemp hu hphi
  have hp_y : p * y = y := by
    simp only [y, p, ← mul_assoc, idemp_mul_drazinInverse_eq]
  have hxy : (p * (b * a) * p) * y = p := by
    calc (p * (b * a) * p) * (drazinInverse a * bInv)
        = (p * b) * (a * (p * drazinInverse a)) * bInv := by simp only [mul_assoc]
      _ = p * (b * p) * bInv := by
          rw [idemp_mul_drazinInverse_eq]; simp only [p, mul_assoc]
      _ = (p * b * p) * bInv := by simp only [mul_assoc]
      _ = p * (b * bInv) := by rw [hp_b_p, mul_assoc]
      _ = p := by rw [hbbInv, mul_one]
  have hyx : y * (p * (b * a) * p) = p := by
    calc y * (p * (b * a) * p)
        = (y * p) * (b * (a * p)) := by simp only [mul_assoc]
      _ = (drazinInverse a * bInv) * (b * a) := by rw [hy_p, ha_p]
      _ = drazinInverse a * (bInv * b) * a := by simp only [mul_assoc]
      _ = p := by rw [hbInvb, mul_one, (commute_drazinInverse a).symm.eq]
  rw [hy_eq]
  refine ⟨isDrazinInverseOf_iff.mpr ⟨hxy.trans hyx.symm, ?_, ?_⟩, ?_⟩
  · calc y * (p * (b * a) * p) * y = p * y := by rw [hyx]
      _ = y := hp_y
  · rw [pow_one]
    calc (p * (b * a) * p) * y * (p * (b * a) * p) = p * (p * (b * a) * p) := by rw [hxy]
      _ = p * (b * a) * p := by simp only [← mul_assoc, hp_idem.eq]
  · calc (p * (b * a) * p) * y * δa * (1 - p) = p * δa * (1 - p) := by rw [hxy]

/-- Explicit index-$1$ Drazin (group) inverse certificate for $\bar{a} = a + \delta a$ under
stable perturbation $\bar{a} R \cap (1 - a a^\#) R = \{0\}$ when $a^\#$,
$(1 + a^\# \delta a)^{-1}$, and $\Phi(a)^{-1}$ exist. -/
theorem isDrazinInverseOf_perturbation {a δa : R} (ha : IsGroupInvertible a)
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    IsDrazinInverseOf (a + δa)
      ((1 + pertC a δa) * (pertD a δa + pertD a δa ^ 2 * δa * drazinSpectralIdempotent a) *
        (1 - pertC a δa)) 1 := by
  set p := a * drazinInverse a
  set x := p * (pertB a δa * a) * p + p * δa * (1 - p)
  have hp_idem : IsIdempotentElem p :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  obtain ⟨hcorner, _⟩ := isDrazinInverseOf_peirceCorner_pertB_mul ha hu hphi
  have hd_eq : drazinInverse (p * (pertB a δa * a) * p) = pertD a δa :=
    hcorner.eq_drazinInverse.symm
  have hcond' : (p * (pertB a δa * a) * p) *
      drazinInverse (p * (pertB a δa * a) * p) * δa * (1 - p) = p * δa * (1 - p) := by
    rw [hd_eq]; exact (isDrazinInverseOf_peirceCorner_pertB_mul ha hu hphi).2
  have hx_inv : IsDrazinInverseOf x
      (pertD a δa + pertD a δa ^ 2 * δa * drazinSpectralIdempotent a) 1 := by
    have hpeirce := isDrazinInverseOf_peirceUpper (a := pertB a δa * a) (b := δa) hp_idem
      ⟨_, hcorner⟩ hcond'
    have hsq : pertD a δa ^ 2 * p * δa * (1 - p) =
        pertD a δa ^ 2 * δa * drazinSpectralIdempotent a := by
      have hdp : pertD a δa * p = pertD a δa :=
        hd_eq ▸ (mul_drazinInverse_corner_eq hp_idem).2
      calc pertD a δa ^ 2 * p * δa * (1 - p)
          = pertD a δa * (pertD a δa * p) * δa * (1 - p) := by rw [sq]; simp only [mul_assoc]
        _ = pertD a δa ^ 2 * δa * drazinSpectralIdempotent a := by
            rw [hdp, sq, ← drazinSpectralIdempotent_def]
    rwa [hd_eq, hsq] at hpeirce
  have hconj : (1 - pertC a δa) * (a + δa) * (1 + pertC a δa) = x :=
    one_sub_pertC_conj_add_eq ha hu hstab
  exact isDrazinInverseOf_conj_one (one_add_pertC_mul_one_sub_pertC a δa)
    (one_sub_pertC_mul_one_add_pertC a δa) (hconj.symm ▸ hx_inv)

/-- Group-inverse existence for $\bar{a} = a + \delta a$ under stable perturbation
$\bar{a} R \cap (1 - a a^\#) R = \{0\}$ when $a^\#$, $(1 + a^\# \delta a)^{-1}$, and
$\Phi(a)^{-1}$ exist. -/
theorem isGroupInvertible_of_isStablePerturbation {a δa : R} (ha : IsGroupInvertible a)
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    IsGroupInvertible (a + δa) :=
  ⟨_, isDrazinInverseOf_perturbation ha hu hphi hstab⟩

/-- Under stable perturbation $\bar{a} R \cap (1 - a a^\#) R = \{0\}$ with $a^\#$,
$(1 + a^\# \delta a)^{-1}$, and $\Phi(a)^{-1}$ existing, $\bar{a}^\#$ equals
$(1 + C(a))(D(a) + D^2(a) \delta a \, a^\pi)(1 - C(a))$. -/
theorem drazinInverse_of_isStablePerturbation {a δa : R} (ha : IsGroupInvertible a)
    (hu : IsUnit (1 + drazinInverse a * δa)) (hphi : IsUnit (pertPhi a δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    drazinInverse (a + δa) =
      (1 + pertC a δa) * (pertD a δa + pertD a δa ^ 2 * δa * drazinSpectralIdempotent a) *
        (1 - pertC a δa) :=
  (isDrazinInverseOf_perturbation ha hu hphi hstab).eq_drazinInverse.symm

end PerturbationForward

section PerturbationEquivalence

variable {R : Type*} [Ring R]

private lemma isCompl_right_iff_disjoint_and_one_mem {M N : Submodule Rᵐᵒᵖ R} :
    IsCompl M N ↔ Disjoint M N ∧ (1 : R) ∈ M ⊔ N := by
  refine ⟨fun h ↦ ⟨h.disjoint, codisjoint_iff_le_sup.mp h.codisjoint trivial⟩,
    fun ⟨hd, h1⟩ ↦ ⟨hd, codisjoint_iff_le_sup.mpr fun r _ ↦ ?_⟩⟩
  obtain ⟨m, hm, n, hn, hmn⟩ := Submodule.mem_sup.mp h1
  have hdecomp : MulOpposite.op r • m + MulOpposite.op r • n = r := by
    rw [← smul_add, hmn, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
  exact hdecomp ▸ Submodule.add_mem_sup (M.smul_mem _ hm) (N.smul_mem _ hn)

private lemma isCompl_left_iff_disjoint_and_one_mem {M N : Submodule R R} :
    IsCompl M N ↔ Disjoint M N ∧ (1 : R) ∈ M ⊔ N := by
  refine ⟨fun h ↦ ⟨h.disjoint, codisjoint_iff_le_sup.mp h.codisjoint trivial⟩,
    fun ⟨hd, h1⟩ ↦ ⟨hd, codisjoint_iff_le_sup.mpr fun r _ ↦ ?_⟩⟩
  obtain ⟨m, hm, n, hn, hmn⟩ := Submodule.mem_sup.mp h1
  have hdecomp : r • m + r • n = r := by rw [← smul_add, hmn, smul_eq_mul, mul_one]
  exact hdecomp ▸ Submodule.add_mem_sup (M.smul_mem _ hm) (N.smul_mem _ hn)

private lemma isUnit_pertK_of_compl_spans {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa))
    (hc1 : IsCompl (Submodule.span Rᵐᵒᵖ ({a + δa} : Set R))
      (Submodule.span Rᵐᵒᵖ ({1 - a * drazinInverse a} : Set R)))
    (hc2 : IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R))
      (Submodule.span Rᵐᵒᵖ ({1 - (a + δa) * drazinInverse (a + δa)} : Set R)))
    (hc3 : IsCompl (Submodule.span R ({a + δa} : Set R))
      (Submodule.span R ({1 - a * drazinInverse a} : Set R)))
    (hc4 : IsCompl (Submodule.span R ({a} : Set R))
      (Submodule.span R ({1 - (a + δa) * drazinInverse (a + δa)} : Set R))) :
    IsUnit (pertK a (a + δa)) := by
  set barA := a + δa
  set k := pertK a barA
  set p := a * drazinInverse a
  set q := barA * drazinInverse barA
  have hp_idem : p * p = p := idemp_mul_idemp_eq ha
  have hq_idem : q * q = q := idemp_mul_idemp_eq hbar
  have hp_a : p * a = a := idemp_mul_eq ha
  have ha_p : a * p = a := mul_idemp_eq ha
  have hq_bar : q * barA = barA := idemp_mul_eq hbar
  have hbar_q : barA * q = barA := mul_idemp_eq hbar
  have hp1p : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp_idem, sub_self]
  have h1pp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp_idem, sub_self]
  obtain ⟨y1, hy1, y2, hy2, hy12⟩ :=
    Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp hc2.codisjoint trivial : (1 : R) ∈ _)
  obtain ⟨u1, hu1⟩ := mem_span_singleton_right_iff.mp hy1
  obtain ⟨u2, hu2⟩ := mem_span_singleton_right_iff.mp hy2
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ :=
    Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp hc1.codisjoint trivial : (1 : R) ∈ _)
  obtain ⟨v2, hv2⟩ := mem_span_singleton_right_iff.mp hw2
  have hq_eq : q = q * (p * (a * u1)) := by
    calc q = q * 1 := (mul_one q).symm
      _ = q * (y1 + y2) := by rw [hy12]
      _ = q * (a * u1 + (1 - q) * u2) := by rw [hu1, hu2]
      _ = q * (a * u1) + (q - q * q) * u2 := by noncomm_ring
      _ = q * (p * (a * u1)) := by
          rw [hq_idem, sub_self, zero_mul, add_zero]
          nth_rw 1 [← hp_a]; simp only [mul_assoc]
  have h1q_eq : 1 - q = (1 - q) * ((1 - p) * v2) := by
    obtain ⟨v1, hv1⟩ := mem_span_singleton_right_iff.mp hw1
    calc 1 - q = (1 - q) * 1 := (mul_one _).symm
      _ = (1 - q) * (w1 + w2) := by rw [hw12]
      _ = (1 - q) * (barA * v1 + (1 - p) * v2) := by rw [hv1, hv2]
      _ = ((1 - q) * barA) * v1 + (1 - q) * ((1 - p) * v2) := by noncomm_ring
      _ = (1 - q) * ((1 - p) * v2) := by
          have hz : (1 - q) * barA = 0 := by rw [sub_mul, one_mul, hq_bar, sub_self]
          rw [hz, zero_mul, zero_add]
  have hkz : k * (p * (a * u1) - (1 - p) * v2) = 1 := by
    have hk_p : k * p = q * p := by
      calc (barA * drazinInverse barA + a * drazinInverse a - 1) * (a * drazinInverse a)
          = q * p + p * p - p := by simp only [q, p]; noncomm_ring
        _ = q * p := by rw [hp_idem, add_sub_cancel_right]
    have hk_1p : k * (1 - p) = -(1 - q) * (1 - p) := by
      calc k * (1 - p) = q * (1 - p) + p * (1 - p) - (1 - p) := by
            simp only [k, pertK_def, q, p]; noncomm_ring
        _ = -(1 - q) * (1 - p) := by rw [hp1p]; noncomm_ring
    calc k * (p * (a * u1) - (1 - p) * v2) = (k * p) * (a * u1) - (k * (1 - p)) * v2 := by
          rw [mul_sub]; simp only [mul_assoc]
      _ = q * (p * (a * u1)) + (1 - q) * ((1 - p) * v2) := by rw [hk_p, hk_1p]; noncomm_ring
      _ = 1 := by rw [← hq_eq, ← h1q_eq, add_sub_cancel]
  obtain ⟨y1', hy1', y2', hy2', hy12'⟩ :=
    Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp hc4.codisjoint trivial : (1 : R) ∈ _)
  obtain ⟨u1', hu1'⟩ := mem_span_singleton_left_iff.mp hy1'
  obtain ⟨u2', hu2'⟩ := mem_span_singleton_left_iff.mp hy2'
  obtain ⟨w1', hw1', w2', hw2', hw12'⟩ :=
    Submodule.mem_sup.mp (codisjoint_iff_le_sup.mp hc3.codisjoint trivial : (1 : R) ∈ _)
  obtain ⟨v1', hv1'⟩ := mem_span_singleton_left_iff.mp hw1'
  obtain ⟨v2', hv2'⟩ := mem_span_singleton_left_iff.mp hw2'
  have hq_eqL : q = (u1' * a * p) * q := by
    calc q = 1 * q := (one_mul q).symm
      _ = (y1' + y2') * q := by rw [hy12']
      _ = (u1' * a + u2' * (1 - q)) * q := by rw [hu1', hu2']
      _ = (u1' * a) * q + u2' * (q - q * q) := by noncomm_ring
      _ = (u1' * a * p) * q := by
          rw [hq_idem, sub_self, mul_zero, add_zero, mul_assoc u1' a p, ha_p]
  have h1q_eqL : 1 - q = (v2' * (1 - p)) * (1 - q) := by
    calc 1 - q = 1 * (1 - q) := (one_mul _).symm
      _ = (w1' + w2') * (1 - q) := by rw [hw12']
      _ = (v1' * barA + v2' * (1 - p)) * (1 - q) := by rw [hv1', hv2']
      _ = v1' * (barA * (1 - q)) + (v2' * (1 - p)) * (1 - q) := by noncomm_ring
      _ = (v2' * (1 - p)) * (1 - q) := by
          have hz : barA * (1 - q) = 0 := by rw [mul_sub, mul_one, hbar_q, sub_self]
          rw [hz, mul_zero, zero_add]
  have hzk : (u1' * a * p - v2' * (1 - p)) * k = 1 := by
    have hp_k : p * k = p * q := by
      calc p * k = p * q + p * p - p := by simp only [k, pertK_def, q, p]; noncomm_ring
        _ = p * q := by rw [hp_idem, add_sub_cancel_right]
    have h1p_k : (1 - p) * k = -(1 - p) * (1 - q) := by
      calc (1 - p) * k = (1 - p) * q + (1 - p) * p - (1 - p) := by
            simp only [k, pertK_def, q, p]; noncomm_ring
        _ = -(1 - p) * (1 - q) := by rw [h1pp]; noncomm_ring
    calc (u1' * a * p - v2' * (1 - p)) * k
        = (u1' * a) * (p * k) - v2' * ((1 - p) * k) := by noncomm_ring
      _ = (u1' * a * p) * q + (v2' * (1 - p)) * (1 - q) := by rw [hp_k, h1p_k]; noncomm_ring
      _ = 1 := by rw [← hq_eqL, ← h1q_eqL, add_sub_cancel]
  exact isUnit_of_left_of_right_inv hzk hkz

private lemma isStablePerturbation_and_isUnit_of_isUnit_pertK {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa))
    (hk : IsUnit (pertK a (a + δa))) :
    IsStablePerturbation a (drazinInverse a) (a + δa) ∧
      Disjoint (Submodule.span R ({a + δa} : Set R))
        (Submodule.span R ({1 - a * drazinInverse a} : Set R)) ∧
      IsUnit (1 + δa * drazinInverse a) := by
  set barA := a + δa
  set k := pertK a barA
  set p := a * drazinInverse a
  set q := barA * drazinInverse barA
  set kInv := Ring.inverse k
  have hp_idem : p * p = p := idemp_mul_idemp_eq ha
  have hp_a : p * a = a := idemp_mul_eq ha
  have ha_p : a * p = a := mul_idemp_eq ha
  have hq_bar : q * barA = barA := idemp_mul_eq hbar
  have hbar_q : barA * q = barA := mul_idemp_eq hbar
  have hp1p : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp_idem, sub_self]
  have h1pp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp_idem, sub_self]
  have hk_kInv : k * kInv = 1 := Ring.mul_inverse_cancel k hk
  have hkInv_k : kInv * k = 1 := Ring.inverse_mul_cancel k hk
  have hstab : IsStablePerturbation a (drazinInverse a) barA := by
    rw [isStablePerturbation_iff, Submodule.disjoint_def]
    intro y hy1 hy2
    obtain ⟨r, hr⟩ := mem_span_singleton_right_iff.mp hy1
    obtain ⟨s, hs⟩ := mem_span_singleton_right_iff.mp hy2
    have hqy : q * y = y := by rw [← hr, ← mul_assoc, hq_bar]
    have hpy : p * y = 0 := by rw [← hs, ← mul_assoc, hp1p, zero_mul]
    have hky : k * y = 0 := by
      calc k * y = q * y + p * y - y := by simp only [k, pertK_def, q, p]; noncomm_ring
        _ = 0 := by rw [hqy, hpy, add_zero, sub_self]
    calc y = (kInv * k) * y := by rw [hkInv_k, one_mul]
      _ = 0 := by rw [mul_assoc, hky, mul_zero]
  have hdisjL : Disjoint (Submodule.span R ({barA} : Set R))
      (Submodule.span R ({1 - a * drazinInverse a} : Set R)) := by
    rw [Submodule.disjoint_def]
    intro y hy1 hy2
    obtain ⟨r, hr⟩ := mem_span_singleton_left_iff.mp hy1
    obtain ⟨s, hs⟩ := mem_span_singleton_left_iff.mp hy2
    have hyq : y * q = y := by rw [← hr, mul_assoc, hbar_q]
    have hyp : y * p = 0 := by rw [← hs, mul_assoc, h1pp, mul_zero]
    have hyk : y * k = 0 := by
      calc y * k = y * q + y * p - y := by simp only [k, pertK_def, q, p]; noncomm_ring
        _ = 0 := by rw [hyq, hyp, add_zero, sub_self]
    calc y = y * (k * kInv) := by rw [hk_kInv, mul_one]
      _ = 0 := by rw [← mul_assoc, hyk, zero_mul]
  have hbar_p_kinv : barA * p * kInv = barA := by
    have hbk : barA * k = barA * p := by
      calc barA * k = barA * q + barA * p - barA := by
            simp only [k, pertK_def, q, p]; noncomm_ring
        _ = barA * p := by rw [hbar_q, add_sub_cancel_left]
    calc barA * p * kInv = barA * k * kInv := by rw [hbk]
      _ = barA := by rw [mul_assoc, hk_kInv, mul_one]
  have hkinv_p_bar : kInv * p * barA = barA := by
    have hkb : k * barA = p * barA := by
      calc k * barA = q * barA + p * barA - barA := by
            simp only [k, pertK_def, q, p]; noncomm_ring
        _ = p * barA := by rw [hq_bar, add_sub_cancel_left]
    calc kInv * p * barA = kInv * (p * barA) := mul_assoc _ _ _
      _ = kInv * (k * barA) := by rw [← hkb]
      _ = barA := by rw [← mul_assoc, hkInv_k, one_mul]
  have hR : (1 + δa * drazinInverse a) *
      ((a * kInv * drazinInverse barA - (1 - p)) * kInv) = 1 := by
    have h1a : (1 + δa * drazinInverse a) * a = barA * p := by
      calc (1 + δa * drazinInverse a) * a = a + δa * (drazinInverse a * a) := by noncomm_ring
        _ = a * p + δa * p := by
            rw [← (commute_drazinInverse a).eq]; nth_rw 1 [← ha_p]
        _ = barA * p := (add_mul a δa p).symm
    have h1_1p : (1 + δa * drazinInverse a) * (1 - p) = 1 - p := by
      have hdp : drazinInverse a * (1 - p) = 0 := by
        rw [← drazinSpectralIdempotent_def]; exact drazinInverse_mul_drazinSpectralIdempotent a
      rw [add_mul, one_mul, mul_assoc δa, hdp, mul_zero, add_zero]
    calc (1 + δa * drazinInverse a) *
            ((a * kInv * drazinInverse barA - (1 - p)) * kInv)
        = (((1 + δa * drazinInverse a) * a) * kInv * drazinInverse barA -
            (1 + δa * drazinInverse a) * (1 - p)) * kInv := by noncomm_ring
      _ = (q - (1 - p)) * kInv := by rw [h1a, hbar_p_kinv, h1_1p]
      _ = k * kInv := by simp only [k, pertK_def, q, p]; noncomm_ring
      _ = 1 := hk_kInv
  have hL_left : (kInv * (drazinInverse barA * kInv * a - (1 - p))) *
      (1 + drazinInverse a * δa) = 1 := by
    have ha1 : a * (1 + drazinInverse a * δa) = p * barA := by
      calc a * (1 + drazinInverse a * δa) = a + p * δa := by
            simp only [p, mul_add, mul_one, mul_assoc]
        _ = p * a + p * δa := by rw [hp_a]
        _ = p * barA := (mul_add p a δa).symm
    have h1p_1 : (1 - p) * (1 + drazinInverse a * δa) = 1 - p := by
      rw [mul_add, mul_one, ← drazinSpectralIdempotent_def, ← mul_assoc,
        drazinSpectralIdempotent_mul_drazinInverse, zero_mul, add_zero]
    calc (kInv * (drazinInverse barA * kInv * a - (1 - p))) *
            (1 + drazinInverse a * δa)
        = kInv * (drazinInverse barA * (kInv * (a * (1 + drazinInverse a * δa))) -
            (1 - p) * (1 + drazinInverse a * δa)) := by noncomm_ring
      _ = kInv * (q - (1 - p)) := by
          rw [ha1, ← mul_assoc kInv p barA, hkinv_p_bar, h1p_1,
            (commute_drazinInverse barA).symm.eq]
      _ = kInv * k := by simp only [k, pertK_def, q, p]; noncomm_ring
      _ = 1 := hkInv_k
  obtain ⟨wL, hwL⟩ := isLeftUnit_one_add_mul_of_isLeftUnit ⟨_, hL_left⟩
  exact ⟨hstab, hdisjL, isUnit_of_left_of_right_inv hwL hR⟩

private lemma isCompl_a_one_sub_mul_drazinInverse_perturbed {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa))
    (hv : IsUnit (1 + δa * drazinInverse a)) :
    IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - (a + δa) * drazinInverse (a + δa)} : Set R)) ∧
      IsCompl (Submodule.span R ({a} : Set R))
        (Submodule.span R ({1 - (a + δa) * drazinInverse (a + δa)} : Set R)) := by
  set barA := a + δa
  set p := a * drazinInverse a
  set q := barA * drazinInverse barA
  have hp_a : p * a = a := idemp_mul_eq ha
  have ha_p : a * p = a := mul_idemp_eq ha
  have hq_bar : q * barA = barA := idemp_mul_eq hbar
  have hbar_q : barA * q = barA := mul_idemp_eq hbar
  have hu : IsUnit (1 + drazinInverse a * δa) :=
    (isUnit_one_add_mul_comm_iff (drazinInverse a) δa).mpr hv
  set uInv := Ring.inverse (1 + drazinInverse a * δa)
  set vInv := Ring.inverse (1 + δa * drazinInverse a)
  set barAPlus := uInv * drazinInverse a
  have hplus : IsSemigroupInverse barA barAPlus :=
    (isSemigroupInverse_perturbed_iff_isStablePerturbation
      ha.isSemigroupInverse_drazinInverse hu).mpr hstab
  have hdisj2 : Disjoint (Submodule.span Rᵐᵒᵖ ({a} : Set R))
      (Submodule.span Rᵐᵒᵖ ({1 - q} : Set R)) := by
    rw [Submodule.disjoint_def]
    intro y hy1 hy2
    obtain ⟨_, hr⟩ := mem_span_singleton_right_iff.mp hy1
    obtain ⟨_, hs⟩ := mem_span_singleton_right_iff.mp hy2
    have hpay : drazinInverse a * a * y = y := by
      rw [← hr, ← mul_assoc, (commute_drazinInverse a).symm.eq, hp_a]
    have hbary : barA * y = 0 := by
      rw [← hs, ← mul_assoc, mul_sub, mul_one, hbar_q, sub_self, zero_mul]
    have huy : (1 + drazinInverse a * δa) * y = 0 := by
      calc (1 + drazinInverse a * δa) * y = y + drazinInverse a * ((barA - a) * y) := by
            simp only [barA]; noncomm_ring
        _ = y + drazinInverse a * (barA * y) - drazinInverse a * a * y := by noncomm_ring
        _ = 0 := by rw [hbary, mul_zero, add_zero, hpay, sub_self]
    calc y = uInv * ((1 + drazinInverse a * δa) * y) := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
      _ = 0 := by rw [huy, mul_zero]
  have hdisj4 : Disjoint (Submodule.span R ({a} : Set R))
      (Submodule.span R ({1 - q} : Set R)) := by
    rw [Submodule.disjoint_def]
    intro y hy1 hy2
    obtain ⟨_, hr⟩ := mem_span_singleton_left_iff.mp hy1
    obtain ⟨_, hs⟩ := mem_span_singleton_left_iff.mp hy2
    have hypa : y * (a * drazinInverse a) = y := by rw [← hr, mul_assoc, ha_p]
    have hybar : y * barA = 0 := by
      rw [← hs, mul_assoc, sub_mul, one_mul, hq_bar, sub_self, mul_zero]
    have hyv : y * (1 + δa * drazinInverse a) = 0 := by
      calc y * (1 + δa * drazinInverse a) = y + y * (barA - a) * drazinInverse a := by
            simp only [barA]; noncomm_ring
        _ = y + (y * barA) * drazinInverse a - y * (a * drazinInverse a) := by noncomm_ring
        _ = 0 := by rw [hybar, zero_mul, add_zero, hypa, sub_self]
    calc y = (y * (1 + δa * drazinInverse a)) * vInv := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hv, mul_one]
      _ = 0 := by rw [hyv, zero_mul]
  have hq_absorb1 : (1 - q) * (1 - barAPlus * barA) = 1 - barAPlus * barA := by
    have hbar_zero : barA * (1 - barAPlus * barA) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hplus.isInnerInverse_left.eq, sub_self]
    calc (1 - q) * (1 - barAPlus * barA)
        = 1 - barAPlus * barA - drazinInverse barA * (barA * (1 - barAPlus * barA)) := by
          simp only [q]; rw [(commute_drazinInverse barA).eq]; noncomm_ring
      _ = 1 - barAPlus * barA := by rw [hbar_zero, mul_zero, sub_zero]
  have hu_comp : uInv * (1 - p) = 1 - barAPlus * barA := by
    have hid : 1 - p = (1 + drazinInverse a * δa) - drazinInverse a * barA := by
      simp only [barA, p]; rw [mul_add, (commute_drazinInverse a).eq]; noncomm_ring
    calc uInv * (1 - p) = uInv * (1 + drazinInverse a * δa) - uInv * (drazinInverse a * barA) := by
          rw [hid, mul_sub]
      _ = 1 - barAPlus * barA := by
          rw [Ring.inverse_mul_cancel _ hu]; simp only [barAPlus, mul_assoc]
  have hsplit2 : (1 : R) =
      a * (drazinInverse a ^ 2 * vInv * a * (1 + drazinInverse a * δa)) +
        (1 - q) * (1 - barAPlus * barA) := by
    have ha_draz : a * (drazinInverse a ^ 2 * vInv * a) = uInv * (drazinInverse a * a) := by
      calc a * (drazinInverse a ^ 2 * vInv * a)
          = (a * drazinInverse a * drazinInverse a) * vInv * a := by rw [sq]; simp only [mul_assoc]
        _ = (drazinInverse a * vInv) * a := by rw [idemp_mul_drazinInverse_eq]
        _ = uInv * (drazinInverse a * a) := by
            rw [← ringInverse_one_add_mul_left hv, mul_assoc]
    have h1p_u : (1 - p) * (1 + drazinInverse a * δa) = 1 - p := by
      rw [mul_add, mul_one, ← drazinSpectralIdempotent_def, ← mul_assoc,
        drazinSpectralIdempotent_mul_drazinInverse, zero_mul, add_zero]
    calc (1 : R) = uInv * ((drazinInverse a * a + (1 - p)) * (1 + drazinInverse a * δa)) := by
          rw [(commute_drazinInverse a).symm.eq, add_sub_cancel, one_mul,
            Ring.inverse_mul_cancel _ hu]
      _ = uInv * (drazinInverse a * a) * (1 + drazinInverse a * δa) +
            uInv * ((1 - p) * (1 + drazinInverse a * δa)) := by noncomm_ring
      _ = a * (drazinInverse a ^ 2 * vInv * a * (1 + drazinInverse a * δa)) +
            (1 - q) * (1 - barAPlus * barA) := by
          rw [← ha_draz, h1p_u, hu_comp, hq_absorb1]; simp only [mul_assoc]
  have hq_absorb2 : (1 - barA * barAPlus) * (1 - q) = 1 - barA * barAPlus := by
    have hbar_zero : (1 - barA * barAPlus) * barA = 0 := by
      rw [sub_mul, one_mul, hplus.isInnerInverse_left.eq, sub_self]
    calc (1 - barA * barAPlus) * (1 - q)
        = 1 - barA * barAPlus - ((1 - barA * barAPlus) * barA) * drazinInverse barA := by
          simp only [q]; noncomm_ring
      _ = 1 - barA * barAPlus := by rw [hbar_zero, zero_mul, sub_zero]
  have hv_comp : (1 - p) * vInv = 1 - barA * barAPlus := by
    have hid : 1 - p = (1 + δa * drazinInverse a) - barA * drazinInverse a := by
      simp only [p]; rw [add_mul]; noncomm_ring
    calc (1 - p) * vInv = (1 + δa * drazinInverse a) * vInv - (barA * drazinInverse a) * vInv := by
          rw [hid, sub_mul]
      _ = 1 - barA * barAPlus := by
          rw [Ring.mul_inverse_cancel _ hv, mul_assoc barA, ← ringInverse_one_add_mul_left hv]
  have hsplit4 : (1 : R) =
      ((1 + δa * drazinInverse a) * (a * uInv * drazinInverse a ^ 2)) * a +
        (1 - barA * barAPlus) * (1 - q) := by
    have hdraz_a : a * uInv * drazinInverse a ^ 2 * a = p * vInv := by
      calc a * uInv * drazinInverse a ^ 2 * a
          = a * (uInv * (drazinInverse a * drazinInverse a * a)) := by rw [sq]; noncomm_ring
        _ = a * (uInv * drazinInverse a) := by rw [drazinInverse_mul_drazinInverse_eq]
        _ = p * vInv := by rw [ringInverse_one_add_mul_left hv]; simp only [p, vInv, mul_assoc]
    have hv_1p : (1 + δa * drazinInverse a) * (1 - p) = 1 - p := by
      rw [add_mul, one_mul, mul_assoc δa, ← drazinSpectralIdempotent_def,
        drazinInverse_mul_drazinSpectralIdempotent, mul_zero, add_zero]
    calc (1 : R) = (1 + δa * drazinInverse a) * (p + (1 - p)) * vInv := by
          rw [add_sub_cancel, mul_one, Ring.mul_inverse_cancel _ hv]
      _ = (1 + δa * drazinInverse a) * (p * vInv) +
            ((1 + δa * drazinInverse a) * (1 - p)) * vInv := by noncomm_ring
      _ = ((1 + δa * drazinInverse a) * (a * uInv * drazinInverse a ^ 2)) * a +
            (1 - barA * barAPlus) * (1 - q) := by
          rw [← hdraz_a, hv_1p, hv_comp, hq_absorb2]; simp only [mul_assoc]
  refine ⟨isCompl_right_iff_disjoint_and_one_mem.mpr ⟨hdisj2, ?_⟩,
      isCompl_left_iff_disjoint_and_one_mem.mpr ⟨hdisj4, ?_⟩⟩
  · have hm := Submodule.add_mem_sup
      (mul_right_mem_span_singleton_right a
        (drazinInverse a ^ 2 * vInv * a * (1 + drazinInverse a * δa)))
      (mul_right_mem_span_singleton_right (1 - q) (1 - barAPlus * barA))
    rwa [← hsplit2] at hm
  · have hm := Submodule.add_mem_sup
      (mul_left_mem_span_singleton_left
        ((1 + δa * drazinInverse a) * (a * uInv * drazinInverse a ^ 2)) a)
      (mul_left_mem_span_singleton_left (1 - barA * barAPlus) (1 - q))
    rwa [← hsplit4] at hm

/-- **Three-way direct-sum and projection equivalence**: when $a^\#$ and $\bar{a}^\#$ exist for
$\bar{a} = a + \delta a$, the following three conditions are equivalent:
1. $R = \bar{a} R \dotplus (1 - a a^\#) R = a R \dotplus (1 - \bar{a} \bar{a}^\#) R =
   R \bar{a} \dotplus R (1 - a a^\#) = R a \dotplus R (1 - \bar{a} \bar{a}^\#)$;
2. $K(a, \bar{a}) = \bar{a} \bar{a}^\# + a a^\# - 1$ is invertible;
3. $\bar{a} R \cap (1 - a a^\#) R = \{0\}$, $R \bar{a} \cap R (1 - a a^\#) = \{0\}$, and
   $1 + \delta a \, a^\#$ is invertible. -/
theorem perturbation_tfae {a δa : R} (ha : IsGroupInvertible a)
    (hbar : IsGroupInvertible (a + δa)) :
    [IsCompl (Submodule.span Rᵐᵒᵖ ({a + δa} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - a * drazinInverse a} : Set R)) ∧
      IsCompl (Submodule.span Rᵐᵒᵖ ({a} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - (a + δa) * drazinInverse (a + δa)} : Set R)) ∧
      IsCompl (Submodule.span R ({a + δa} : Set R))
        (Submodule.span R ({1 - a * drazinInverse a} : Set R)) ∧
      IsCompl (Submodule.span R ({a} : Set R))
        (Submodule.span R ({1 - (a + δa) * drazinInverse (a + δa)} : Set R)),
      IsUnit (pertK a (a + δa)),
      IsStablePerturbation a (drazinInverse a) (a + δa) ∧
        Disjoint (Submodule.span R ({a + δa} : Set R))
          (Submodule.span R ({1 - a * drazinInverse a} : Set R)) ∧
        IsUnit (1 + δa * drazinInverse a)].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨hc1, hc2, hc3, hc4⟩
    exact isUnit_pertK_of_compl_spans ha hbar hc1 hc2 hc3 hc4
  tfae_have 2 → 3 := isStablePerturbation_and_isUnit_of_isUnit_pertK ha hbar
  tfae_have 3 → 1 := by
    rintro ⟨hstab, hdisjL, hv⟩
    change IsUnit (1 + δa * drazinInverse a) at hv
    have hu : IsUnit (1 + drazinInverse a * δa) :=
      (isUnit_one_add_mul_comm_iff (drazinInverse a) δa).mpr hv
    set p := a * drazinInverse a
    set uInv := Ring.inverse (1 + drazinInverse a * δa)
    set vInv := Ring.inverse (1 + δa * drazinInverse a)
    have hsplitR : (1 : R) = (a + δa) * (drazinInverse a * vInv) + (1 - p) * vInv := by
      have hid : 1 + δa * drazinInverse a = (a + δa) * drazinInverse a + (1 - p) := by
        rw [add_mul]; noncomm_ring
      calc (1 : R) = (1 + δa * drazinInverse a) * vInv := (Ring.mul_inverse_cancel _ hv).symm
        _ = ((a + δa) * drazinInverse a + (1 - p)) * vInv := by rw [hid]
        _ = (a + δa) * (drazinInverse a * vInv) + (1 - p) * vInv := by noncomm_ring
    have hc1 : IsCompl (Submodule.span Rᵐᵒᵖ ({a + δa} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - p} : Set R)) := by
      refine isCompl_right_iff_disjoint_and_one_mem.mpr ⟨?_, ?_⟩
      · simpa only [isStablePerturbation_iff] using hstab
      · have hm := Submodule.add_mem_sup
          (mul_right_mem_span_singleton_right (a + δa) (drazinInverse a * vInv))
          (mul_right_mem_span_singleton_right (1 - p) vInv)
        rwa [← hsplitR] at hm
    have hsplitL : (1 : R) = (uInv * drazinInverse a) * (a + δa) + uInv * (1 - p) := by
      have hid : 1 + drazinInverse a * δa = drazinInverse a * (a + δa) + (1 - p) := by
        simp only [p]; rw [mul_add, (commute_drazinInverse a).eq]; noncomm_ring
      calc (1 : R) = uInv * (1 + drazinInverse a * δa) := (Ring.inverse_mul_cancel _ hu).symm
        _ = uInv * (drazinInverse a * (a + δa) + (1 - p)) := by rw [hid]
        _ = (uInv * drazinInverse a) * (a + δa) + uInv * (1 - p) := by noncomm_ring
    have hc3 : IsCompl (Submodule.span R ({a + δa} : Set R))
        (Submodule.span R ({1 - p} : Set R)) := by
      refine isCompl_left_iff_disjoint_and_one_mem.mpr ⟨hdisjL, ?_⟩
      have hm := Submodule.add_mem_sup
        (mul_left_mem_span_singleton_left (uInv * drazinInverse a) (a + δa))
        (mul_left_mem_span_singleton_left uInv (1 - p))
      rwa [← hsplitL] at hm
    obtain ⟨hc2, hc4⟩ := isCompl_a_one_sub_mul_drazinInverse_perturbed ha hbar hstab hv
    exact ⟨hc1, hc2, hc3, hc4⟩
  tfae_finish

/-- Equivalence between invertibility of $K(a, \bar{a})$ and two-sided stable perturbation with
$1 + \delta a \, a^\#$ invertible, when $a^\#$ and $\bar{a}^\#$ exist. -/
theorem isUnit_pertK_iff_isStablePerturbation_and_isUnit {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa)) :
    IsUnit (pertK a (a + δa)) ↔
      IsStablePerturbation a (drazinInverse a) (a + δa) ∧
        Disjoint (Submodule.span R ({a + δa} : Set R))
          (Submodule.span R ({1 - a * drazinInverse a} : Set R)) ∧
        IsUnit (1 + δa * drazinInverse a) :=
  (perturbation_tfae ha hbar).out 2 3

end PerturbationEquivalence

end Ring

namespace Matrix

section ConcreteWitnesses

/-- Non-degenerate intended-domain witness in $M_2(\mathbb{Q})$ jointly satisfying the
group-inverse perturbation hypotheses with $\Phi(a) \neq 1$, $C(a) \neq 0$, non-commuting
$a$ and $\delta a$, and invertible $K(a, a + \delta a)$. -/
theorem ratWitnessGroupPerturbation :
    let a : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 1 0 0 0
    let δa : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 2 15 4 20
    IsGroupInvertible a ∧ IsUnit (1 + drazinInverse a * δa) ∧
      Ring.pertPhi a δa ≠ 1 ∧ IsUnit (Ring.pertPhi a δa) ∧
      Ring.IsStablePerturbation a (drazinInverse a) (a + δa) ∧
      IsGroupInvertible (a + δa) ∧ IsUnit (Ring.pertK a (a + δa)) := by
  set a : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 1 0 0 0
  set δa : Matrix (Fin 2) (Fin 2) ℚ := twoByTwo 2 15 4 20
  have ha_idem : IsIdempotentElem a := by
    rw [IsIdempotentElem]; simp only [a, twoByTwo_mul, twoByTwo_inj]; norm_num
  have ha : IsGroupInvertible a := ha_idem.isGroupInvertible
  have haInv : drazinInverse a = a := ha_idem.drazinInverse_eq_self
  have haPi : drazinSpectralIdempotent a = twoByTwo (0 : ℚ) 0 0 1 := by
    rw [drazinSpectralIdempotent_def, haInv, ha_idem.eq]
    simp only [a, ← twoByTwo_one, twoByTwo_sub]
    norm_num
  have hu : IsUnit (1 + drazinInverse a * δa) := by
    rw [haInv]
    have h1 : (1 + a * δa) * twoByTwo (1 / 3 : ℚ) (-5) 0 1 = 1 := by
      simp only [a, δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]; norm_num
    have h2 : twoByTwo (1 / 3 : ℚ) (-5) 0 1 * (1 + a * δa) = 1 := by
      simp only [a, δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]; norm_num
    exact ⟨⟨1 + a * δa, twoByTwo (1 / 3 : ℚ) (-5) 0 1, h1, h2⟩, rfl⟩
  have huInv : Ring.inverse (1 + drazinInverse a * δa) = twoByTwo (1 / 3 : ℚ) (-5) 0 1 := by
    have h1 : (1 + drazinInverse a * δa) * twoByTwo (1 / 3 : ℚ) (-5) 0 1 = 1 := by
      rw [haInv]; simp only [a, δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]
      norm_num
    calc Ring.inverse (1 + drazinInverse a * δa)
        = Ring.inverse (1 + drazinInverse a * δa) *
            ((1 + drazinInverse a * δa) * twoByTwo (1 / 3 : ℚ) (-5) 0 1) := by rw [h1, mul_one]
      _ = twoByTwo (1 / 3 : ℚ) (-5) 0 1 := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have hphi_eq : Ring.pertPhi a δa = twoByTwo (23 / 3 : ℚ) 0 (80 / 9) 1 := by
    rw [Ring.pertPhi_def, haPi, huInv, haInv, sq]
    simp only [a, δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]
    norm_num
  have hphi_ne : Ring.pertPhi a δa ≠ 1 := by
    rw [hphi_eq]; intro h
    have h00 := congrFun₂ h 0 0; simp at h00; norm_num at h00
  have hphi : IsUnit (Ring.pertPhi a δa) := by
    rw [hphi_eq]
    have h1 : twoByTwo (23 / 3 : ℚ) 0 (80 / 9) 1 *
        twoByTwo (3 / 23 : ℚ) 0 (-80 / 69) 1 = 1 := by
      simp only [← twoByTwo_one, twoByTwo_mul, twoByTwo_inj]; norm_num
    have h2 : twoByTwo (3 / 23 : ℚ) 0 (-80 / 69) 1 *
        twoByTwo (23 / 3 : ℚ) 0 (80 / 9) 1 = 1 := by
      simp only [← twoByTwo_one, twoByTwo_mul, twoByTwo_inj]; norm_num
    exact ⟨⟨twoByTwo (23 / 3 : ℚ) 0 (80 / 9) 1,
      twoByTwo (3 / 23 : ℚ) 0 (-80 / 69) 1, h1, h2⟩, rfl⟩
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
  have hbar : IsGroupInvertible (a + δa) :=
    Ring.isGroupInvertible_of_isStablePerturbation ha hu hphi hstab
  have hbarInv : drazinInverse (a + δa) =
      twoByTwo (3 / 529 : ℚ) (15 / 529) (4 / 529) (20 / 529) := by
    have hcert : IsDrazinInverseOf (a + δa)
        (twoByTwo (3 / 529 : ℚ) (15 / 529) (4 / 529) (20 / 529)) 1 := by
      rw [isDrazinInverseOf_iff, pow_one, Commute, SemiconjBy]
      refine ⟨?_, ?_, ?_⟩ <;>
        · simp only [a, δa, twoByTwo_add, twoByTwo_mul, twoByTwo_inj]; norm_num
    exact hcert.eq_drazinInverse.symm
  have hK : IsUnit (Ring.pertK a (a + δa)) := by
    rw [Ring.pertK_def, haInv, hbarInv]
    have hK_eq : (a + δa) * twoByTwo (3 / 529 : ℚ) (15 / 529) (4 / 529) (20 / 529) +
        a * a - 1 = twoByTwo (3 / 23 : ℚ) (15 / 23) (4 / 23) (-3 / 23) := by
      simp only [a, δa, ← twoByTwo_one, twoByTwo_add, twoByTwo_mul, twoByTwo_sub, twoByTwo_inj]
      norm_num
    rw [hK_eq]
    have h1 : twoByTwo (3 / 23 : ℚ) (15 / 23) (4 / 23) (-3 / 23) *
        twoByTwo (1 : ℚ) 5 (4 / 3) (-1) = 1 := by
      simp only [← twoByTwo_one, twoByTwo_mul, twoByTwo_inj]; norm_num
    have h2 : twoByTwo (1 : ℚ) 5 (4 / 3) (-1) *
        twoByTwo (3 / 23 : ℚ) (15 / 23) (4 / 23) (-3 / 23) = 1 := by
      simp only [← twoByTwo_one, twoByTwo_mul, twoByTwo_inj]; norm_num
    exact ⟨⟨twoByTwo (3 / 23 : ℚ) (15 / 23) (4 / 23) (-3 / 23),
      twoByTwo (1 : ℚ) 5 (4 / 3) (-1), h1, h2⟩, rfl⟩
  exact ⟨ha, hu, hphi_ne, hphi, hstab, hbar, hK⟩

end ConcreteWitnesses

end Matrix

end Papers.arxiv_1210_1627
