module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fapeng Du and Yifeng Xue, "The perturbation of the group inverse under the stable perturbation
in a unital ring", arXiv:1210.1627v1 (2012-10-05), https://arxiv.org/abs/1210.1627v1. Original
paper copyright (c) 2012 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.CoreInverse.StarPenrose
public import Papers.arxiv_1210_1627.GroupPerturbation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Converse Group-Inverse Perturbation and Drazin Perturbation Formulas

Formalizes Theorem 3.4 and Corollary 3.5 of Section 3 of Du and Xue, "The perturbation of the
group inverse under the stable perturbation in a unital ring" (`arXiv:1210.1627v1`). All
declarations reside inside `namespace Papers.arxiv_1210_1627`:

1. **Converse invertibility of $\Phi(a)$**:
   `Ring.isUnit_one_add_drazinInverse_mul_and_pertPhi_of_isUnit_pertK` and
   `Ring.isUnit_pertPhi_of_isUnit_pertK` (Theorem 3.4).
2. **Drazin perturbation corollary**: `Ring.drazinInverse_perturbation_of_drazinIndex_le` and
   `Ring.drazinInverse_perturbation` (Corollary 3.5).
3. **Non-degenerate $3 \times 3$ matrix witness**: `Matrix.threeByThree` API and
   `Matrix.ratWitnessDrazinPerturbation` on $M_3(\mathbb{Q})$.

## Main declarations

All declarations below live inside `namespace Papers.arxiv_1210_1627`.

- `Ring.isUnit_one_add_drazinInverse_mul_and_pertPhi_of_isUnit_pertK`,
  `Ring.isUnit_pertPhi_of_isUnit_pertK`.
- `Ring.drazinInverse_perturbation_of_drazinIndex_le`, `Ring.drazinInverse_perturbation`.
- `Matrix.threeByThree`, `Matrix.threeByThree_mul`, `Matrix.ratWitnessDrazinPerturbation`.

## Source correspondence

- Section 3:
  - Theorem 3.4: `Ring.isUnit_one_add_drazinInverse_mul_and_pertPhi_of_isUnit_pertK`,
    `Ring.isUnit_pertPhi_of_isUnit_pertK`.
  - Corollary 3.5 (generalized without unused $a \neq 0, b \neq 0$):
    `Ring.drazinInverse_perturbation_of_drazinIndex_le`, `Ring.drazinInverse_perturbation`.
-/

@[expose] public section

namespace Papers.arxiv_1210_1627

namespace Ring

section ConverseTheorem

variable {R : Type*} [Ring R]

private lemma one_sub_pertC_conj_proj_and_pertK_eq {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa))
    (hu : IsUnit (1 + drazinInverse a * δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    let barA := a + δa
    let p := a * drazinInverse a
    let cOp := pertC a δa
    let X := pertB a δa * a
    (1 - cOp) * pertK a barA * (1 + cOp) =
      (p * X * p) * drazinInverse (p * X * p) + drazinInverse (p * X * p) * δa * (1 - p) -
        (1 - p) - cOp := by
  set barA := a + δa
  set p := a * drazinInverse a
  set cOp := pertC a δa
  set X := pertB a δa * a
  have hp_idem : IsIdempotentElem p :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  have hc_1p : cOp * (1 - p) = 0 := by
    rw [← drazinSpectralIdempotent_def]; exact pertC_mul_drazinSpectralIdempotent a δa
  have h1p_c : (1 - p) * cOp = cOp := by
    rw [← drazinSpectralIdempotent_def]; exact drazinSpectralIdempotent_mul_pertC a δa
  have hconj : (1 - cOp) * barA * (1 + cOp) = p * X * p + p * δa * (1 - p) :=
    one_sub_pertC_conj_add_eq ha hu hstab
  have hconj_group : IsGroupInvertible (p * X * p + p * δa * (1 - p)) := by
    rcases isGroupInvertible_iff.mp hbar with ⟨w, hw⟩
    exact ⟨(1 - cOp) * w * (1 + cOp),
      hconj ▸ isDrazinInverseOf_unconj_one (one_add_pertC_mul_one_sub_pertC a δa)
        (one_sub_pertC_mul_one_add_pertC a δa) hw⟩
  obtain ⟨hpxp, hcondR⟩ := isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceUpper
    hp_idem hconj_group
  set y := drazinInverse (p * X * p)
  have h1py : (1 - p) * y = 0 := by
    rw [sub_mul, one_mul, (mul_drazinInverse_corner_eq hp_idem).1, sub_self]
  have hyp : y * p = y := (mul_drazinInverse_corner_eq hp_idem).2
  have hd_peirce : drazinInverse (p * X * p + p * δa * (1 - p)) =
      y + y ^ 2 * p * δa * (1 - p) :=
    drazinInverse_peirceUpper hp_idem hpxp hcondR
  have hd_conj : drazinInverse (p * X * p + p * δa * (1 - p)) =
      (1 - cOp) * drazinInverse barA * (1 + cOp) := by
    rcases isGroupInvertible_iff.mp hbar with ⟨w, hw⟩
    have huc := isDrazinInverseOf_unconj_one (one_add_pertC_mul_one_sub_pertC a δa)
      (one_sub_pertC_mul_one_add_pertC a δa) hw
    rw [hconj, hw.eq_drazinInverse] at huc
    exact huc.eq_drazinInverse.symm
  have hbar_proj : (1 - cOp) * (barA * drazinInverse barA) * (1 + cOp) =
      (p * X * p) * y + y * δa * (1 - p) := by
    have hprod : (p * X * p + p * δa * (1 - p)) * (y + y ^ 2 * p * δa * (1 - p)) =
        (1 - cOp) * (barA * drazinInverse barA) * (1 + cOp) := by
      rw [← hconj, ← hd_peirce, hd_conj]
      calc ((1 - cOp) * barA * (1 + cOp)) * ((1 - cOp) * drazinInverse barA * (1 + cOp))
          = (1 - cOp) * barA * ((1 + cOp) * (1 - cOp)) * drazinInverse barA * (1 + cOp) := by
            simp only [mul_assoc]
        _ = (1 - cOp) * (barA * drazinInverse barA) * (1 + cOp) := by
            rw [one_add_pertC_mul_one_sub_pertC, mul_one]; simp only [mul_assoc]
    have hy_sq_p : (p * X * p) * (y ^ 2 * p * δa * (1 - p)) = y * δa * (1 - p) := by
      calc (p * X * p) * (y ^ 2 * p * δa * (1 - p))
          = ((p * X * p) * y) * (y * p) * δa * (1 - p) := by rw [sq]; simp only [mul_assoc]
        _ = (y * (p * X * p) * y) * δa * (1 - p) := by
            rw [hyp, (commute_drazinInverse (p * X * p)).eq]
        _ = y * δa * (1 - p) := by rw [drazinInverse_mul_self]
    rw [← hprod]
    calc (p * X * p + p * δa * (1 - p)) * (y + y ^ 2 * p * δa * (1 - p))
        = (p * X * p) * y + (p * X * p) * (y ^ 2 * p * δa * (1 - p)) +
            p * δa * ((1 - p) * y) +
            p * δa * ((1 - p) * y) * (y * p) * δa * (1 - p) := by noncomm_ring
      _ = (p * X * p) * y + y * δa * (1 - p) := by rw [hy_sq_p, h1py]; noncomm_ring
  have h1p_conj : (1 - cOp) * (1 - p) * (1 + cOp) = (1 - p) + cOp := by
    calc (1 - cOp) * (1 - p) * (1 + cOp)
        = (1 - p - cOp * (1 - p)) * (1 + cOp) := by noncomm_ring
      _ = (1 - p) * (1 + cOp) := by rw [hc_1p, sub_zero]
      _ = (1 - p) + (1 - p) * cOp := by rw [mul_add, mul_one]
      _ = (1 - p) + cOp := by rw [h1p_c]
  have hK_split : pertK a barA = barA * drazinInverse barA - (1 - p) := by
    rw [pertK_def]; noncomm_ring
  calc (1 - cOp) * pertK a barA * (1 + cOp)
      = (1 - cOp) * (barA * drazinInverse barA - (1 - p)) * (1 + cOp) := by rw [hK_split]
    _ = (1 - cOp) * (barA * drazinInverse barA) * (1 + cOp) -
          (1 - cOp) * (1 - p) * (1 + cOp) := by noncomm_ring
    _ = (p * X * p) * y + y * δa * (1 - p) - (1 - p) - cOp := by
        rw [hbar_proj, h1p_conj]; noncomm_ring

private lemma isRightUnit_pertPhi_of_isUnit_pertK {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa))
    (hK : IsUnit (pertK a (a + δa))) (hu : IsUnit (1 + drazinInverse a * δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    ∃ r : R, pertPhi a δa * r = 1 := by
  set barA := a + δa
  set p := a * drazinInverse a
  set phi := pertPhi a δa
  set cOp := pertC a δa
  set X := pertB a δa * a
  set y := drazinInverse (p * X * p)
  set m := (1 - cOp) * pertK a barA * (1 + cOp)
  set mInv := (1 - cOp) * Ring.inverse (pertK a barA) * (1 + cOp)
  have hp_idem : IsIdempotentElem p :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  have hp1p : p * (1 - p) = 0 := hp_idem.mul_one_sub_self
  have h1pp : (1 - p) * p = 0 := hp_idem.one_sub_mul_self
  have h1p_c : (1 - p) * cOp = cOp := by
    rw [← drazinSpectralIdempotent_def]; exact drazinSpectralIdempotent_mul_pertC a δa
  have hc_p : cOp * p = cOp := by
    have hc_1p : cOp * (1 - p) = 0 := by
      rw [← drazinSpectralIdempotent_def]; exact pertC_mul_drazinSpectralIdempotent a δa
    have h0 : cOp - cOp * p = 0 := by rwa [← mul_one_sub]
    exact (sub_eq_zero.mp h0).symm
  have hp_c : p * cOp = 0 := by
    calc p * cOp = (p * (1 - p)) * cOp := by nth_rw 1 [← h1p_c]; simp only [mul_assoc]
      _ = 0 := by rw [hp1p, zero_mul]
  have hphi_1p : phi * (1 - p) = 1 - p := by
    rw [← drazinSpectralIdempotent_def]; exact pertPhi_mul_drazinSpectralIdempotent a δa
  have hpy : p * y = y := (mul_drazinInverse_corner_eq hp_idem).1
  have h1py : (1 - p) * y = 0 := by rw [sub_mul, one_mul, hpy, sub_self]
  have hy1p : y * (1 - p) = 0 := by
    rw [mul_sub, mul_one, (mul_drazinInverse_corner_eq hp_idem).2, sub_self]
  have hm_eq : m = (p * X * p) * y + y * δa * (1 - p) - (1 - p) - cOp :=
    one_sub_pertC_conj_proj_and_pertK_eq ha hbar hu hstab
  have hm_inv : m * mInv = 1 := by
    calc m * mInv = (1 - cOp) * pertK a barA * ((1 + cOp) * (1 - cOp)) *
            Ring.inverse (pertK a barA) * (1 + cOp) := by simp only [m, mInv, mul_assoc]
      _ = (1 - cOp) * (pertK a barA * Ring.inverse (pertK a barA)) * (1 + cOp) := by
          rw [one_add_pertC_mul_one_sub_pertC, mul_one]; simp only [mul_assoc]
      _ = 1 := by
          rw [Ring.mul_inverse_cancel _ hK, mul_one, one_sub_pertC_mul_one_add_pertC]
  have hmInv_bot : (1 - p) * mInv * p = -cOp * (p * mInv * p) := by
    have h0 : (1 - p) * (m * mInv) * p = 0 := by rw [hm_inv, mul_one, h1pp]
    have h1p_m : (1 - p) * m = -(1 - p) - cOp := by
      have h1p_pX : (1 - p) * (p * X * p) * y = 0 := by
        calc (1 - p) * (p * X * p) * y = ((1 - p) * p) * X * p * y := by noncomm_ring
          _ = 0 := by rw [h1pp]; noncomm_ring
      calc (1 - p) * m = (1 - p) * (p * X * p) * y + ((1 - p) * y) * δa * (1 - p) -
              (1 - p) * (1 - p) - (1 - p) * cOp := by rw [hm_eq]; noncomm_ring
        _ = -(1 - p) - cOp := by rw [h1p_pX, h1py, hp_idem.one_sub.eq, h1p_c]; noncomm_ring
    have hlin : (-(1 - p) - cOp) * mInv * p = 0 := by
      calc (-(1 - p) - cOp) * mInv * p = (1 - p) * (m * mInv) * p := by
            rw [← h1p_m]; simp only [mul_assoc]
        _ = 0 := h0
    calc (1 - p) * mInv * p
        = -((-(1 - p) - cOp) * mInv * p) - (cOp * p) * mInv * p := by rw [hc_p]; noncomm_ring
      _ = -cOp * (p * mInv * p) := by rw [hlin]; noncomm_ring
  have hp_id : p = ((p * X * p) * y - y * δa * cOp) * (p * mInv * p) := by
    have hp_m : p * m = (p * X * p) * y + y * δa * (1 - p) := by
      calc p * m = (p * p) * X * p * y + (p * y) * δa * (1 - p) - p * (1 - p) - p * cOp := by
            rw [hm_eq]; noncomm_ring
        _ = (p * X * p) * y + y * δa * (1 - p) := by
            rw [hp_idem.eq, hpy, hp1p, hp_c]; noncomm_ring
    have hleft1 : ((p * X * p) * y) * ((1 - p) * mInv * p) = 0 := by
      calc ((p * X * p) * y) * ((1 - p) * mInv * p)
          = (p * X * p) * (y * (1 - p)) * mInv * p := by simp only [mul_assoc]
        _ = 0 := by rw [hy1p, mul_zero, zero_mul, zero_mul]
    have hright1 : (y * δa * (1 - p)) * (p * mInv * p) = 0 := by
      calc (y * δa * (1 - p)) * (p * mInv * p)
          = y * δa * ((1 - p) * p) * mInv * p := by simp only [mul_assoc]
        _ = 0 := by rw [h1pp, mul_zero, zero_mul, zero_mul]
    have hid1p : y * δa * (1 - p) * ((1 - p) * mInv * p) = y * δa * ((1 - p) * mInv * p) := by
      calc y * δa * (1 - p) * ((1 - p) * mInv * p)
          = y * δa * ((1 - p) * (1 - p)) * mInv * p := by simp only [mul_assoc]
        _ = y * δa * ((1 - p) * mInv * p) := by rw [hp_idem.one_sub.eq]; simp only [mul_assoc]
    calc p = p * (m * mInv) * p := by rw [hm_inv, mul_one, hp_idem.eq]
      _ = (p * m) * (p + (1 - p)) * mInv * p := by
          rw [add_sub_cancel, mul_one]; simp only [mul_assoc]
      _ = (((p * X * p) * y) * (p * mInv * p) + (y * δa * (1 - p)) * (p * mInv * p)) +
            (((p * X * p) * y) * ((1 - p) * mInv * p) +
              y * δa * (1 - p) * ((1 - p) * mInv * p)) := by rw [hp_m]; noncomm_ring
      _ = ((p * X * p) * y) * (p * mInv * p) + y * δa * ((1 - p) * mInv * p) := by
          rw [hright1, add_zero, hleft1, zero_add, hid1p]
      _ = ((p * X * p) * y - y * δa * cOp) * (p * mInv * p) := by rw [hmInv_bot]; noncomm_ring
  have hfac : (p * X * p) * y - y * δa * cOp = (p * X * p) * y ^ 2 * (p * X * p - δa * cOp) := by
    have hcomm_y : (p * X * p) * y = y * (p * X * p) := (commute_drazinInverse (p * X * p)).eq
    have hy_left : (p * X * p) * y ^ 2 = y := by
      calc (p * X * p) * y ^ 2 = ((p * X * p) * y) * y := by rw [sq]; simp only [mul_assoc]
        _ = y * (p * X * p) * y := by rw [hcomm_y]
        _ = y := drazinInverse_mul_self (p * X * p)
    calc (p * X * p) * y - y * δa * cOp
        = ((p * X * p) * y ^ 2) * (p * X * p) - ((p * X * p) * y ^ 2) * (δa * cOp) := by
          rw [hy_left, hcomm_y]; noncomm_ring
      _ = (p * X * p) * y ^ 2 * (p * X * p - δa * cOp) := by noncomm_ring
  have hpxp_eq : p * X * p = (p * phi * p) * (p * (1 + δa * drazinInverse a) * a * p) := by
    have hp_phi_p : p * phi * p = p * phi := by
      calc p * phi * p = p * phi - p * (phi * (1 - p)) := by noncomm_ring
        _ = p * phi := by rw [hphi_1p, hp1p, sub_zero]
    calc p * X * p = p * phi * ((1 + δa * drazinInverse a) * a * p) := by
          simp only [X, pertB_def, phi, mul_assoc]
      _ = (p * phi * p) * ((1 + δa * drazinInverse a) * a * p) := by rw [hp_phi_p]
      _ = (p * phi * (p * p)) * ((1 + δa * drazinInverse a) * a * p) := by rw [hp_idem.eq]
      _ = (p * phi * p) * (p * (1 + δa * drazinInverse a) * a * p) := by simp only [mul_assoc]
  set r := p * (1 + δa * drazinInverse a) * a * p * y ^ 2 * (p * X * p - δa * cOp) *
    (p * mInv * p)
  have hpr : p * r = r := by simp only [r, ← mul_assoc, hp_idem.eq]
  have hphi_r : (p * phi * p) * r = p := by
    calc (p * phi * p) * r
        = ((p * phi * p) * (p * (1 + δa * drazinInverse a) * a * p)) *
            y ^ 2 * (p * X * p - δa * cOp) * (p * mInv * p) := by simp only [r, mul_assoc]
      _ = p := by rw [← hpxp_eq, ← hfac, ← hp_id]
  refine ⟨r + (1 - p) - (1 - p) * phi * r, ?_⟩
  calc phi * (r + (1 - p) - (1 - p) * phi * r)
      = (p + (1 - p)) * phi * (p * r) + phi * (1 - p) -
          (phi * (1 - p)) * phi * r := by
        rw [add_sub_cancel, one_mul, hpr]; noncomm_ring
    _ = (p * phi * p) * r + (1 - p) * phi * (p * r) + (1 - p) - (1 - p) * phi * r := by
        rw [hphi_1p]; noncomm_ring
    _ = 1 := by rw [hpr, hphi_r]; noncomm_ring

private noncomputable def conjE (a δa : R) : R :=
  drazinInverse a * Ring.inverse (1 + δa * drazinInverse a) * δa * (1 - a * drazinInverse a)

private noncomputable def conjPsi (a δa : R) : R :=
  1 + (Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) ^ 2 * δa *
    (1 - a * drazinInverse a) * δa

private noncomputable def conjR (a δa : R) : R :=
  (1 + drazinInverse a * δa) * conjPsi a δa

private lemma conjE_sq_eq_zero (a δa : R) : conjE a δa * conjE a δa = 0 := by
  have h0 : (1 - a * drazinInverse a) * drazinInverse a = 0 := by
    rw [← drazinSpectralIdempotent_def]; exact drazinSpectralIdempotent_mul_drazinInverse a
  simp only [conjE, mul_assoc]
  rw [← mul_assoc (1 - a * drazinInverse a) (drazinInverse a), h0, zero_mul, mul_zero,
    mul_zero, mul_zero]

private lemma one_add_conjE_mul_one_sub_conjE (a δa : R) :
    (1 + conjE a δa) * (1 - conjE a δa) = 1 := by
  calc (1 + conjE a δa) * (1 - conjE a δa) = 1 - conjE a δa * conjE a δa := by noncomm_ring
    _ = 1 := by rw [conjE_sq_eq_zero, sub_zero]

private lemma one_sub_conjE_mul_one_add_conjE (a δa : R) :
    (1 - conjE a δa) * (1 + conjE a δa) = 1 := by
  calc (1 - conjE a δa) * (1 + conjE a δa) = 1 - conjE a δa * conjE a δa := by noncomm_ring
    _ = 1 := by rw [conjE_sq_eq_zero, sub_zero]

private lemma one_sub_mul_conjE (a δa : R) :
    (1 - a * drazinInverse a) * conjE a δa = 0 := by
  have h0 : (1 - a * drazinInverse a) * drazinInverse a = 0 := by
    rw [← drazinSpectralIdempotent_def]; exact drazinSpectralIdempotent_mul_drazinInverse a
  simp only [conjE, ← mul_assoc, h0, zero_mul]

private lemma proj_mul_conjE (a δa : R) :
    (a * drazinInverse a) * conjE a δa = conjE a δa := by
  have h1 := one_sub_mul_conjE a δa
  have h0 : conjE a δa - (a * drazinInverse a) * conjE a δa = 0 := by rwa [← one_sub_mul]
  exact (sub_eq_zero.mp h0).symm

private lemma conjE_mul_one_sub {a : R} (ha : IsGroupInvertible a) (δa : R) :
    conjE a δa * (1 - a * drazinInverse a) = conjE a δa := by
  have hp : IsIdempotentElem (a * drazinInverse a) :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  simp only [conjE, mul_assoc, hp.one_sub.eq]

private lemma conjE_mul_proj {a : R} (ha : IsGroupInvertible a) (δa : R) :
    conjE a δa * (a * drazinInverse a) = 0 := by
  have hp : IsIdempotentElem (a * drazinInverse a) :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  simp only [conjE, mul_assoc, hp.one_sub_mul_self, mul_zero]

private lemma one_sub_mul_conjPsi {a δa : R} (hv : IsUnit (1 + δa * drazinInverse a)) :
    (1 - a * drazinInverse a) * conjPsi a δa = 1 - a * drazinInverse a := by
  have h0 : (1 - a * drazinInverse a) *
      (Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) = 0 := by
    have h1 : (1 - a * drazinInverse a) * drazinInverse a = 0 := by
      rw [← drazinSpectralIdempotent_def]; exact drazinSpectralIdempotent_mul_drazinInverse a
    rw [ringInverse_one_add_mul_left hv, ← mul_assoc, h1, zero_mul]
  simp only [conjPsi, mul_add, mul_one, sq, ← mul_assoc, h0, zero_mul, add_zero]

private lemma one_add_eOp_conj_add_eq {a δa : R} (ha : IsGroupInvertible a)
    (hv : IsUnit (1 + δa * drazinInverse a)) (hu : IsUnit (1 + drazinInverse a * δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    let p := a * drazinInverse a
    (1 + conjE a δa) * (a + δa) * (1 - conjE a δa) =
      p * (a * conjR a δa) * p + (1 - p) * δa * p := by
  set barA := a + δa
  set p := a * drazinInverse a
  set uInv := Ring.inverse (1 + drazinInverse a * δa)
  set vInv := Ring.inverse (1 + δa * drazinInverse a)
  have hp_idem : IsIdempotentElem p :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  have hp_a : p * a = a := IsGroupInvertible.mul_drazinInverse_mul ha
  have h1pp : (1 - p) * p = 0 := hp_idem.one_sub_mul_self
  have h1me_eq : 1 - conjE a δa = p + uInv * (1 - p) := by
    simp only [conjE, p, uInv, ringInverse_one_add_mul hv]; noncomm_ring
  have hbar_uinv0 : barA * uInv * (1 - p) = 0 := by
    simp only [barA, uInv, p, (commute_drazinInverse a).eq]
    exact add_mul_inverse_one_sub_eq_zero_of_isStablePerturbation
      ha.isSemigroupInverse_drazinInverse hu hstab
  have he_bar : drazinInverse a * vInv * barA = 1 - uInv * (1 - p) := by
    have hshift : drazinInverse a * vInv = uInv * drazinInverse a :=
      (ringInverse_one_add_mul_left hv).symm
    have hid : drazinInverse a * barA = (1 + drazinInverse a * δa) - (1 - p) := by
      simp only [barA, p]; rw [mul_add, (commute_drazinInverse a).eq]; noncomm_ring
    rw [hshift, mul_assoc, hid, mul_sub, Ring.inverse_mul_cancel _ hu]
  have h1pa : (1 - p) * a = 0 := by rw [sub_mul, one_mul, hp_a, sub_self]
  have hmid1 : (1 + conjE a δa) * barA * (1 - conjE a δa) = (1 + conjE a δa) * barA * p := by
    have hkill : (1 + conjE a δa) * barA * (uInv * (1 - p)) = 0 := by
      calc (1 + conjE a δa) * barA * (uInv * (1 - p))
          = (1 + conjE a δa) * (barA * uInv * (1 - p)) := by noncomm_ring
        _ = 0 := by rw [hbar_uinv0, mul_zero]
    rw [h1me_eq, mul_add, hkill, add_zero]
  have hp_vinv_eq : p * (1 + δa * drazinInverse a) =
      p * a * (1 + drazinInverse a * δa) * drazinInverse a := by
    have hpa_draz : p * a * drazinInverse a = p := by rw [hp_a]
    calc p * (1 + δa * drazinInverse a) = p + p * δa * drazinInverse a := by noncomm_ring
      _ = p * a * drazinInverse a +
            (p * a * drazinInverse a) * δa * drazinInverse a := by rw [hpa_draz]
      _ = p * a * (1 + drazinInverse a * δa) * drazinInverse a := by noncomm_ring
  have h1p_bar : (1 - p) * barA = (1 - p) * δa := by
    simp only [barA, mul_add, h1pa, zero_add]
  have hp_draz : p * drazinInverse a = drazinInverse a := by
    simp only [p, (commute_drazinInverse a).eq, drazinInverse_mul_self]
  have hshift2 : drazinInverse a * vInv * drazinInverse a * vInv =
      (uInv * drazinInverse a) ^ 2 := by
    simp only [uInv, vInv]; rw [ringInverse_one_add_mul_left hv, sq]; simp only [mul_assoc]
  have hrem : (1 - uInv * (1 - p)) * p = p := by
    rw [sub_mul, one_mul, mul_assoc uInv (1 - p) p, h1pp, mul_zero, sub_zero]
  calc (1 + conjE a δa) * barA * (1 - conjE a δa) = (1 + conjE a δa) * barA * p := hmid1
    _ = barA * p + drazinInverse a * vInv * δa * ((1 - p) * barA) * p := by
        simp only [conjE, p, vInv]; noncomm_ring
    _ = (1 - p) * δa * p +
          p * (barA + drazinInverse a * vInv * δa * (1 - p) * δa) * p := by
        have hp_bar : (p + (1 - p)) * barA * p = (1 - p) * δa * p + p * barA * p := by
          calc (p + (1 - p)) * barA * p = ((1 - p) * barA) * p + p * barA * p := by noncomm_ring
            _ = (1 - p) * δa * p + p * barA * p := by rw [h1p_bar]
        calc barA * p + drazinInverse a * vInv * δa * ((1 - p) * barA) * p
            = (p + (1 - p)) * barA * p +
                (p * drazinInverse a) * vInv * δa * ((1 - p) * δa) * p := by
              rw [add_sub_cancel, one_mul, h1p_bar, hp_draz]
          _ = _ := by rw [hp_bar]; noncomm_ring
    _ = (1 - p) * δa * p + p * ((1 + δa * drazinInverse a) * vInv *
          (barA + drazinInverse a * vInv * δa * (1 - p) * δa)) * p := by
        rw [Ring.mul_inverse_cancel _ hv, one_mul]
    _ = (1 - p) * δa * p + p * a * (1 + drazinInverse a * δa) *
          (drazinInverse a * vInv * barA +
            (drazinInverse a * vInv * drazinInverse a * vInv) * δa * (1 - p) * δa) * p := by
        have hpull : p * ((1 + δa * drazinInverse a) * vInv *
              (barA + drazinInverse a * vInv * δa * (1 - p) * δa)) * p =
            p * a * (1 + drazinInverse a * δa) *
              (drazinInverse a * vInv * barA +
                (drazinInverse a * vInv * drazinInverse a * vInv) *
                  δa * (1 - p) * δa) * p := by
          calc p * ((1 + δa * drazinInverse a) * vInv *
                  (barA + drazinInverse a * vInv * δa * (1 - p) * δa)) * p
              = (p * (1 + δa * drazinInverse a)) *
                  (vInv * barA + vInv * drazinInverse a * vInv * δa * (1 - p) * δa) * p := by
                noncomm_ring
            _ = _ := by rw [hp_vinv_eq]; noncomm_ring
        rw [hpull]
    _ = (1 - p) * δa * p + p * a * (1 + drazinInverse a * δa) *
          ((1 - uInv * (1 - p)) * p +
            (uInv * drazinInverse a) ^ 2 * δa * (1 - p) * δa * p) := by
        rw [hshift2, he_bar]; noncomm_ring
    _ = p * (a * conjR a δa) * p + (1 - p) * δa * p := by
        rw [hrem]; simp only [conjR, conjPsi, uInv, p]; noncomm_ring

private lemma one_add_eOp_conj_proj_and_pertK_eq {a δa : R} (ha : IsGroupInvertible a)
    (hbar : IsGroupInvertible (a + δa)) (hv : IsUnit (1 + δa * drazinInverse a))
    (hu : IsUnit (1 + drazinInverse a * δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    let barA := a + δa
    let p := a * drazinInverse a
    let z := drazinInverse (p * (a * conjR a δa) * p)
    (1 + conjE a δa) * pertK a barA * (1 - conjE a δa) =
      (p * (a * conjR a δa) * p) * z + (1 - p) * δa * z - (1 - p) - conjE a δa := by
  set barA := a + δa
  set p := a * drazinInverse a
  set z := drazinInverse (p * (a * conjR a δa) * p)
  have hp_idem : IsIdempotentElem p :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  have hp1p : p * (1 - p) = 0 := hp_idem.mul_one_sub_self
  have h1me_1pe : (1 - conjE a δa) * (1 + conjE a δa) = 1 :=
    one_sub_conjE_mul_one_add_conjE a δa
  have hconjL : (1 + conjE a δa) * barA * (1 - conjE a δa) =
      p * (a * conjR a δa) * p + (1 - p) * δa * p :=
    one_add_eOp_conj_add_eq ha hv hu hstab
  have hconjL_group : IsGroupInvertible (p * (a * conjR a δa) * p + (1 - p) * δa * p) := by
    rcases isGroupInvertible_iff.mp hbar with ⟨w, hw⟩
    exact ⟨(1 + conjE a δa) * w * (1 - conjE a δa),
      hconjL ▸ isDrazinInverseOf_unconj_one h1me_1pe (one_add_conjE_mul_one_sub_conjE a δa) hw⟩
  obtain ⟨_, _, hd_L⟩ :=
    isGroupInvertible_peirceCorner_of_isGroupInvertible_peirceLower hp_idem hconjL_group
  have hpz : p * z = z := (mul_drazinInverse_corner_eq hp_idem).1
  have hbar_projL : (1 + conjE a δa) * (barA * drazinInverse barA) * (1 - conjE a δa) =
      (p * (a * conjR a δa) * p) * z + (1 - p) * δa * z := by
    have hd_conj : drazinInverse (p * (a * conjR a δa) * p + (1 - p) * δa * p) =
        (1 + conjE a δa) * drazinInverse barA * (1 - conjE a δa) := by
      rcases isGroupInvertible_iff.mp hbar with ⟨w, hw⟩
      have huc := isDrazinInverseOf_unconj_one h1me_1pe (one_add_conjE_mul_one_sub_conjE a δa) hw
      rw [hconjL, hw.eq_drazinInverse] at huc
      exact huc.eq_drazinInverse.symm
    have hprod : (p * (a * conjR a δa) * p + (1 - p) * δa * p) *
          (z + (1 - p) * δa * p * z ^ 2) =
        (1 + conjE a δa) * (barA * drazinInverse barA) * (1 - conjE a δa) := by
      rw [← hconjL, ← hd_L, hd_conj]
      calc ((1 + conjE a δa) * barA * (1 - conjE a δa)) *
              ((1 + conjE a δa) * drazinInverse barA * (1 - conjE a δa))
          = (1 + conjE a δa) * barA * ((1 - conjE a δa) * (1 + conjE a δa)) *
              drazinInverse barA * (1 - conjE a δa) := by simp only [mul_assoc]
        _ = (1 + conjE a δa) * (barA * drazinInverse barA) * (1 - conjE a δa) := by
            rw [h1me_1pe, mul_one]; simp only [mul_assoc]
    have h1p_z : (1 - p) * δa * p * z = (1 - p) * δa * z := by rw [mul_assoc _ p z, hpz]
    have hkill1 : (p * (a * conjR a δa)) * (p * (1 - p)) * δa * p * z ^ 2 = 0 := by
      rw [hp1p, mul_zero, zero_mul, zero_mul, zero_mul]
    have hkill2 : (1 - p) * δa * p * ((1 - p) * δa * p * z ^ 2) = 0 := by
      have hp1p' : ((1 - p) * δa * p) * (1 - p) = 0 := by rw [mul_assoc _ p (1 - p), hp1p, mul_zero]
      calc (1 - p) * δa * p * ((1 - p) * δa * p * z ^ 2)
          = (((1 - p) * δa * p) * (1 - p)) * (δa * p * z ^ 2) := by simp only [mul_assoc]
        _ = 0 := by rw [hp1p', zero_mul]
    rw [← hprod]
    calc (p * (a * conjR a δa) * p + (1 - p) * δa * p) * (z + (1 - p) * δa * p * z ^ 2)
        = (p * (a * conjR a δa) * p) * z +
            (p * (a * conjR a δa)) * (p * (1 - p)) * δa * p * z ^ 2 +
            (1 - p) * δa * p * z +
            (1 - p) * δa * p * ((1 - p) * δa * p * z ^ 2) := by noncomm_ring
      _ = (p * (a * conjR a δa) * p) * z + (1 - p) * δa * z := by
          rw [hkill1, hkill2, add_zero, add_zero, h1p_z]
  have h1p_conjL : (1 + conjE a δa) * (1 - p) * (1 - conjE a δa) = (1 - p) + conjE a δa := by
    calc (1 + conjE a δa) * (1 - p) * (1 - conjE a δa)
        = ((1 - p) + conjE a δa) * (1 - conjE a δa) := by
          rw [add_mul, one_mul, conjE_mul_one_sub ha δa]
      _ = (1 - p) + conjE a δa - (1 - p) * conjE a δa - conjE a δa * conjE a δa := by noncomm_ring
      _ = (1 - p) + conjE a δa := by
          rw [one_sub_mul_conjE, conjE_sq_eq_zero, sub_zero, sub_zero]
  have hK_split : pertK a barA = barA * drazinInverse barA - (1 - p) := by
    rw [pertK_def]; noncomm_ring
  calc (1 + conjE a δa) * pertK a barA * (1 - conjE a δa)
      = (1 + conjE a δa) * (barA * drazinInverse barA - (1 - p)) * (1 - conjE a δa) := by
        rw [hK_split]
    _ = (1 + conjE a δa) * (barA * drazinInverse barA) * (1 - conjE a δa) -
          (1 + conjE a δa) * (1 - p) * (1 - conjE a δa) := by noncomm_ring
    _ = (p * (a * conjR a δa) * p) * z + (1 - p) * δa * z - (1 - p) - conjE a δa := by
        rw [hbar_projL, h1p_conjL]; noncomm_ring

private lemma left_corner_mul_conj_pertK_eq {a δa : R} (ha : IsGroupInvertible a)
    (hbar : IsGroupInvertible (a + δa)) (hK : IsUnit (pertK a (a + δa)))
    (hv : IsUnit (1 + δa * drazinInverse a)) (hu : IsUnit (1 + drazinInverse a * δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    let barA := a + δa
    let p := a * drazinInverse a
    let z := drazinInverse (p * (a * conjR a δa) * p)
    let nInv := (1 + conjE a δa) * Ring.inverse (pertK a barA) * (1 - conjE a δa)
    p = (p * nInv * p) * ((p * (a * conjR a δa) * p) * z - conjE a δa * δa * z) := by
  set barA := a + δa
  set p := a * drazinInverse a
  set eOp := conjE a δa
  set z := drazinInverse (p * (a * conjR a δa) * p)
  set n := (1 + eOp) * pertK a barA * (1 - eOp)
  set nInv := (1 + eOp) * Ring.inverse (pertK a barA) * (1 - eOp)
  have hp_idem : IsIdempotentElem p :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  have hp1p : p * (1 - p) = 0 := hp_idem.mul_one_sub_self
  have h1pp : (1 - p) * p = 0 := hp_idem.one_sub_mul_self
  have hzp : z * p = z := (mul_drazinInverse_corner_eq hp_idem).2
  have hz1p : z * (1 - p) = 0 := by rw [mul_sub, mul_one, hzp, sub_self]
  have hn_inv : nInv * n = 1 := by
    calc nInv * n = (1 + eOp) * Ring.inverse (pertK a barA) * ((1 - eOp) * (1 + eOp)) *
            pertK a barA * (1 - eOp) := by simp only [n, nInv, mul_assoc]
      _ = (1 + eOp) * (Ring.inverse (pertK a barA) * pertK a barA) * (1 - eOp) := by
          rw [one_sub_conjE_mul_one_add_conjE, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [Ring.inverse_mul_cancel _ hK, mul_one, one_add_conjE_mul_one_sub_conjE]
  have hn_eq : n = (p * (a * conjR a δa) * p) * z + (1 - p) * δa * z - (1 - p) - eOp :=
    one_add_eOp_conj_proj_and_pertK_eq ha hbar hv hu hstab
  have hnInv_top : p * nInv * (1 - p) = -(p * nInv * p) * eOp := by
    have h0 : p * (nInv * n) * (1 - p) = 0 := by rw [hn_inv, mul_one, hp1p]
    have hn_1p : n * (1 - p) = -(1 - p) - eOp := by
      calc n * (1 - p) = (p * (a * conjR a δa) * p) * (z * (1 - p)) +
              (1 - p) * δa * (z * (1 - p)) - (1 - p) * (1 - p) - eOp * (1 - p) := by
            rw [hn_eq]; noncomm_ring
        _ = -(1 - p) - eOp := by
            rw [hz1p, mul_zero, mul_zero, hp_idem.one_sub.eq, conjE_mul_one_sub ha δa]
            noncomm_ring
    have hlin : p * nInv * (-(1 - p) - eOp) = 0 := by
      calc p * nInv * (-(1 - p) - eOp) = p * (nInv * n) * (1 - p) := by
            rw [← hn_1p]; simp only [mul_assoc]
        _ = 0 := h0
    calc p * nInv * (1 - p)
        = -(p * nInv * (-(1 - p) - eOp)) - p * nInv * (p * eOp) := by
          rw [proj_mul_conjE]; noncomm_ring
      _ = -(p * nInv * p) * eOp := by rw [hlin, neg_zero, zero_sub]; noncomm_ring
  have hn_p : n * p = (p * (a * conjR a δa) * p) * z + (1 - p) * δa * z := by
    calc n * p = (p * (a * conjR a δa) * p) * (z * p) + (1 - p) * δa * (z * p) -
            (1 - p) * p - eOp * p := by rw [hn_eq]; noncomm_ring
      _ = (p * (a * conjR a δa) * p) * z + (1 - p) * δa * z := by
          rw [hzp, h1pp, conjE_mul_proj ha δa, sub_zero, sub_zero]
  have h1 : (p * nInv * p) * ((1 - p) * δa * z) = 0 := by
    calc (p * nInv * p) * ((1 - p) * δa * z)
        = p * nInv * (p * (1 - p)) * δa * z := by simp only [mul_assoc]
      _ = 0 := by rw [hp1p, mul_zero, zero_mul, zero_mul]
  have h2 : (p * nInv * (1 - p)) * ((p * (a * conjR a δa) * p) * z) = 0 := by
    calc (p * nInv * (1 - p)) * ((p * (a * conjR a δa) * p) * z)
        = p * nInv * ((1 - p) * p) * (a * conjR a δa) * p * z := by simp only [mul_assoc]
      _ = 0 := by rw [h1pp, mul_zero, zero_mul, zero_mul, zero_mul]
  have he_split : (p * nInv * (1 - p)) * ((1 - p) * δa * z) =
      -(p * nInv * p) * (eOp * δa * z) := by
    rw [hnInv_top]
    calc (-(p * nInv * p) * eOp) * ((1 - p) * δa * z)
        = -(p * nInv * p) * ((eOp * (1 - p)) * δa * z) := by noncomm_ring
      _ = -(p * nInv * p) * (eOp * δa * z) := by rw [conjE_mul_one_sub ha δa]
  calc p = p * (nInv * n) * p := by rw [hn_inv, mul_one, hp_idem.eq]
    _ = p * nInv * (p + (1 - p)) * (n * p) := by
        rw [add_sub_cancel, mul_one]; simp only [mul_assoc]
    _ = (p * nInv * p) * ((p * (a * conjR a δa) * p) * z + (1 - p) * δa * z) +
          (p * nInv * (1 - p)) * ((p * (a * conjR a δa) * p) * z + (1 - p) * δa * z) := by
        rw [hn_p]; noncomm_ring
    _ = (p * nInv * p) * ((p * (a * conjR a δa) * p) * z) +
          (p * nInv * (1 - p)) * ((1 - p) * δa * z) := by
        rw [mul_add (p * nInv * p), h1, add_zero, mul_add (p * nInv * (1 - p)), h2, zero_add]
    _ = (p * nInv * p) * ((p * (a * conjR a δa) * p) * z - eOp * δa * z) := by
        rw [he_split]; noncomm_ring

private lemma isLeftUnit_pertPhi_of_isUnit_pertK {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa))
    (hK : IsUnit (pertK a (a + δa))) (hv : IsUnit (1 + δa * drazinInverse a))
    (hu : IsUnit (1 + drazinInverse a * δa))
    (hstab : IsStablePerturbation a (drazinInverse a) (a + δa)) :
    ∃ l : R, l * pertPhi a δa = 1 := by
  set p := a * drazinInverse a
  set z := drazinInverse (p * (a * conjR a δa) * p)
  set nInv := (1 + conjE a δa) * Ring.inverse (pertK a (a + δa)) * (1 - conjE a δa)
  have hp_idem : IsIdempotentElem p :=
    ha.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_right
  have h1p_psi : (1 - p) * conjPsi a δa = 1 - p := one_sub_mul_conjPsi hv
  have hp_idL : p = (p * nInv * p) * ((p * (a * conjR a δa) * p) * z - conjE a δa * δa * z) :=
    left_corner_mul_conj_pertK_eq ha hbar hK hv hu hstab
  have hfacL : (p * (a * conjR a δa) * p) * z - conjE a δa * δa * z =
      (p * (a * conjR a δa) * p - conjE a δa * δa) * z ^ 2 * (p * (a * conjR a δa) * p) := by
    have hcomm_z : (p * (a * conjR a δa) * p) * z = z * (p * (a * conjR a δa) * p) :=
      (commute_drazinInverse (p * (a * conjR a δa) * p)).eq
    have hz_right : z ^ 2 * (p * (a * conjR a δa) * p) = z := by
      calc z ^ 2 * (p * (a * conjR a δa) * p) = z * (z * (p * (a * conjR a δa) * p)) := by
            rw [sq, mul_assoc]
        _ = z * ((p * (a * conjR a δa) * p) * z) := by rw [← hcomm_z]
        _ = z * (p * (a * conjR a δa) * p) * z := by simp only [mul_assoc]
        _ = z := drazinInverse_mul_self (p * (a * conjR a δa) * p)
    calc (p * (a * conjR a δa) * p) * z - conjE a δa * δa * z
        = (p * (a * conjR a δa) * p) * (z ^ 2 * (p * (a * conjR a δa) * p)) -
            conjE a δa * δa * (z ^ 2 * (p * (a * conjR a δa) * p)) := by rw [hz_right]
      _ = (p * (a * conjR a δa) * p - conjE a δa * δa) * z ^ 2 * (p * (a * conjR a δa) * p) := by
          noncomm_ring
  have har_eq : p * (a * conjR a δa) * p =
      p * a * (1 + drazinInverse a * δa) * (p * conjPsi a δa * p) := by
    have hp_psi_p : p * conjPsi a δa * p = conjPsi a δa * p := by
      calc p * conjPsi a δa * p = conjPsi a δa * p - ((1 - p) * conjPsi a δa) * p := by noncomm_ring
        _ = conjPsi a δa * p := by rw [h1p_psi, hp_idem.one_sub_mul_self, sub_zero]
    simp only [conjR, mul_assoc, hp_psi_p]
  set l0 := p * (p * nInv * p) * (p * (a * conjR a δa) * p - conjE a δa * δa) * z ^ 2 *
    p * a * (1 + drazinInverse a * δa) * p
  have hl0_p : l0 * p = l0 := by simp only [l0, mul_assoc, hp_idem.eq]
  have hl0_psi : l0 * (p * conjPsi a δa * p) = p := by
    have hp_p_ninv : p * (p * nInv * p) = p * nInv * p := by
      calc p * (p * nInv * p) = (p * p) * nInv * p := by simp only [mul_assoc]
        _ = p * nInv * p := by rw [hp_idem.eq]
    have hl0_simp : l0 = (p * nInv * p) * ((p * (a * conjR a δa) * p - conjE a δa * δa) * z ^ 2 *
        (p * a * (1 + drazinInverse a * δa))) * p := by
      calc l0 = (p * (p * nInv * p)) * (p * (a * conjR a δa) * p - conjE a δa * δa) * z ^ 2 *
              p * a * (1 + drazinInverse a * δa) * p := rfl
        _ = _ := by rw [hp_p_ninv]; simp only [mul_assoc]
    calc l0 * (p * conjPsi a δa * p)
        = (p * nInv * p) * ((p * (a * conjR a δa) * p - conjE a δa * δa) * z ^ 2 *
            (p * a * (1 + drazinInverse a * δa) * ((p * p) * conjPsi a δa * p))) := by
          rw [hl0_simp]; simp only [mul_assoc]
      _ = (p * nInv * p) * ((p * (a * conjR a δa) * p - conjE a δa * δa) * z ^ 2 *
            (p * (a * conjR a δa) * p)) := by rw [hp_idem.eq, ← har_eq]
      _ = p := by rw [← hfacL, ← hp_idL]
  obtain ⟨w, hw⟩ : ∃ l : R, l * conjPsi a δa = 1 := by
    refine ⟨l0 + (1 - p) - l0 * conjPsi a δa * (1 - p), ?_⟩
    calc (l0 + (1 - p) - l0 * conjPsi a δa * (1 - p)) * conjPsi a δa
        = (l0 * p) * conjPsi a δa + (1 - p) * conjPsi a δa -
            l0 * conjPsi a δa * ((1 - p) * conjPsi a δa) := by rw [hl0_p]; noncomm_ring
      _ = l0 * (p * conjPsi a δa * (p + (1 - p))) + (1 - p) -
            l0 * conjPsi a δa * (1 - p) := by
          rw [add_sub_cancel, mul_one, h1p_psi, mul_assoc l0 p]
      _ = l0 * (p * conjPsi a δa * p) + (l0 * p) * conjPsi a δa * (1 - p) + (1 - p) -
            l0 * conjPsi a δa * (1 - p) := by
          rw [mul_add (p * conjPsi a δa), mul_add l0]; simp only [mul_assoc]
      _ = 1 := by rw [hl0_psi, hl0_p]; noncomm_ring
  have hphi_left := isLeftUnit_one_add_mul_of_isLeftUnit
    (a := (Ring.inverse (1 + drazinInverse a * δa) * drazinInverse a) ^ 2)
    (b := δa * (1 - p) * δa)
    ⟨w, by simpa only [conjPsi, mul_assoc] using hw⟩
  simpa only [pertPhi_def, drazinSpectralIdempotent_def, ← mul_assoc] using hphi_left

/-- If $a^\#$, $\bar{a}^\#$, and $K(a, \bar{a})^{-1}$ exist for $\bar{a} = a + \delta a$, then
$1 + a^\# \delta a$ and $\Phi(a)$ are invertible in $R$. -/
theorem isUnit_one_add_drazinInverse_mul_and_pertPhi_of_isUnit_pertK {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa))
    (hK : IsUnit (pertK a (a + δa))) :
    IsUnit (1 + drazinInverse a * δa) ∧ IsUnit (pertPhi a δa) := by
  obtain ⟨hstab, _, hv⟩ := (isUnit_pertK_iff_isStablePerturbation_and_isUnit ha hbar).mp hK
  have hu : IsUnit (1 + drazinInverse a * δa) :=
    (isUnit_one_add_mul_comm_iff (drazinInverse a) δa).mpr hv
  obtain ⟨r, hr⟩ := isRightUnit_pertPhi_of_isUnit_pertK ha hbar hK hu hstab
  obtain ⟨l, hl⟩ := isLeftUnit_pertPhi_of_isUnit_pertK ha hbar hK hv hu hstab
  exact ⟨hu, isUnit_of_left_of_right_inv hl hr⟩

/-- If $a^\#$, $\bar{a}^\#$, and $K(a, \bar{a})^{-1}$ exist for $\bar{a} = a + \delta a$, then
$\Phi(a)$ is invertible in $R$. -/
theorem isUnit_pertPhi_of_isUnit_pertK {a δa : R}
    (ha : IsGroupInvertible a) (hbar : IsGroupInvertible (a + δa))
    (hK : IsUnit (pertK a (a + δa))) : IsUnit (pertPhi a δa) :=
  (isUnit_one_add_drazinInverse_mul_and_pertPhi_of_isUnit_pertK ha hbar hK).2

end ConverseTheorem

section DrazinPerturbationCorollary

variable {R : Type*} [Ring R]

private lemma isGroupInvertible_pow_of_drazinIndex_le {a : R} {l : ℕ}
    (ha : IsDrazinInvertible a) (hl : drazinIndex a ≤ l) :
    IsGroupInvertible (a ^ l) := by
  refine ⟨drazinInverse a ^ l, isDrazinInverseOf_iff.mpr ⟨(commute_drazinInverse a).pow_pow l l,
    ?_, ?_⟩⟩
  · exact (ha.isDrazinInverseOf_drazinInverse.pow l).mul_self
  · rcases l with _ | m
    · simp
    · have hcomm_ap : Commute (a ^ (m + 1)) (a * drazinInverse a) :=
        ((Commute.refl a).mul_right (commute_drazinInverse a)).pow_left (m + 1)
      rw [pow_one]
      calc a ^ (m + 1) * drazinInverse a ^ (m + 1) * a ^ (m + 1)
          = (a * drazinInverse a) * a ^ (m + 1) := by
            rw [pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse a)
              (drazinInverse_mul_self a) (Nat.succ_pos m)]
        _ = a ^ (m + 1) * (a * drazinInverse a) := hcomm_ap.symm.eq
        _ = a ^ (m + 1 + 1) * drazinInverse a := by rw [← mul_assoc, ← pow_succ]
        _ = a ^ (m + 1) := ha.isDrazinInverseOf_drazinInverse.pow_succ_mul_eq_pow hl

private lemma pow_mul_drazinInverse_pow_eq {a : R} {l : ℕ}
    (ha : IsDrazinInvertible a) (hl : drazinIndex a ≤ l) :
    a ^ l * drazinInverse (a ^ l) = a * drazinInverse a := by
  rw [drazinInverse_pow]
  rcases l with _ | m
  · have hu : IsUnit a := ha.drazinIndex_eq_zero_iff_isUnit.mp (Nat.eq_zero_of_le_zero hl)
    rw [pow_zero, pow_zero, mul_one, drazinInverse_of_isUnit hu, hu.mul_val_inv]
  · exact pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse a)
      (drazinInverse_mul_self a) (Nat.succ_pos m)

private lemma drazinInverse_pow_mul_pow_sub_one {b : R} {k : ℕ}
    (hb : IsDrazinInvertible b) (hk : drazinIndex b ≤ k) (hk1 : 1 ≤ k) :
    drazinInverse (b ^ k) * b ^ (k - 1) = drazinInverse b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
  have h1 := hb.isDrazinInverseOf_drazinInverse.mono hk
  rw [Nat.succ_sub_one, drazinInverse_pow]
  rcases m with _ | n
  · simp
  · have hcomm : Commute (drazinInverse b) (b ^ (n + 1)) :=
      (commute_drazinInverse b).symm.pow_right (n + 1)
    calc drazinInverse b ^ (n + 1 + 1) * b ^ (n + 1)
        = drazinInverse b ^ (n + 1) * (drazinInverse b * b ^ (n + 1)) := by
          rw [pow_succ, mul_assoc]
      _ = drazinInverse b ^ (n + 1) * (b ^ (n + 1) * drazinInverse b) := by rw [hcomm.eq]
      _ = (drazinInverse b ^ (n + 1) * b ^ (n + 1)) * drazinInverse b := by
          rw [← mul_assoc]
      _ = (b * drazinInverse b) * drazinInverse b := by
          rw [((commute_drazinInverse b).symm.pow_pow (n + 1) (n + 1)).eq,
            pow_mul_pow_eq_mul_of_commute_of_mul_self (commute_drazinInverse b)
              (drazinInverse_mul_self b) (Nat.succ_pos n)]
      _ = drazinInverse b := by
          rw [(commute_drazinInverse b).eq, drazinInverse_mul_self]

/-- Explicit Drazin-inverse perturbation formula (with `drazinIndex` bounds and $1 \le k$): if
$a^D$, $b^D$, and $K(a, b)^{-1}$ exist, then for all $l \ge \mathrm{ind}(a)$ and
$k \ge \max(\mathrm{ind}(b), 1)$, setting $E_{k,l} = b^k - a^l$,
$Z_{k,l} = a^\pi E_{k,l} (a^D)^l (1 + E_{k,l} (a^D)^l)^{-1}$,
$W_{k,l} = 1 + E_{k,l} Z_{k,l} (1 + (a^D)^l E_{k,l})^{-1} (a^D)^l$, and
$H_{k,l} = (1 + (a^D)^l E_{k,l})^{-1} (a^D)^l W_{k,l}^{-1}$, we have:
$1 + (a^D)^l E_{k,l}$ is invertible, $b^k R \cap (1 - a^D a) R = \{0\}$, $W_{k,l}$ is invertible,
and $b^D = (1 + Z_{k,l}) (H_{k,l} + H_{k,l}^2 E_{k,l} a^\pi) (1 - Z_{k,l}) b^{k-1}$. -/
theorem drazinInverse_perturbation_of_drazinIndex_le {a b : R} {k l : ℕ}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b)
    (hK : IsUnit (pertK a b)) (hl : drazinIndex a ≤ l) (hk : drazinIndex b ≤ k)
    (hk1 : 1 ≤ k) :
    let e := b ^ k - a ^ l
    let z := drazinSpectralIdempotent a * e * drazinInverse a ^ l *
      Ring.inverse (1 + e * drazinInverse a ^ l)
    let w := 1 + e * z * Ring.inverse (1 + drazinInverse a ^ l * e) * drazinInverse a ^ l
    let h := Ring.inverse (1 + drazinInverse a ^ l * e) * drazinInverse a ^ l * Ring.inverse w
    IsUnit (1 + drazinInverse a ^ l * e) ∧
      Disjoint (Submodule.span Rᵐᵒᵖ ({b ^ k} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - drazinInverse a * a} : Set R)) ∧
      IsUnit w ∧
      drazinInverse b = (1 + z) * (h + h ^ 2 * e * drazinSpectralIdempotent a) *
        (1 - z) * b ^ (k - 1) := by
  set e := b ^ k - a ^ l
  set z := drazinSpectralIdempotent a * e * drazinInverse a ^ l *
    Ring.inverse (1 + e * drazinInverse a ^ l)
  set w := 1 + e * z * Ring.inverse (1 + drazinInverse a ^ l * e) * drazinInverse a ^ l
  set h := Ring.inverse (1 + drazinInverse a ^ l * e) * drazinInverse a ^ l * Ring.inverse w
  have hal : IsGroupInvertible (a ^ l) := isGroupInvertible_pow_of_drazinIndex_le ha hl
  have hbk : IsGroupInvertible (b ^ k) := isGroupInvertible_pow_of_drazinIndex_le hb hk
  have hsum : a ^ l + e = b ^ k := add_sub_cancel _ _
  have hal_pi : drazinSpectralIdempotent (a ^ l) = drazinSpectralIdempotent a := by
    rw [drazinSpectralIdempotent_def, pow_mul_drazinInverse_pow_eq ha hl,
      drazinSpectralIdempotent_def]
  have hK_pow : pertK (a ^ l) (a ^ l + e) = pertK a b := by
    rw [hsum, pertK_def, pertK_def, pow_mul_drazinInverse_pow_eq ha hl,
      pow_mul_drazinInverse_pow_eq hb hk]
  have hK_unit : IsUnit (pertK (a ^ l) (a ^ l + e)) := hK_pow ▸ hK
  obtain ⟨hu, hphi⟩ :=
    isUnit_one_add_drazinInverse_mul_and_pertPhi_of_isUnit_pertK hal (hsum ▸ hbk) hK_unit
  obtain ⟨hstab, _, _⟩ :=
    (isUnit_pertK_iff_isStablePerturbation_and_isUnit hal (hsum ▸ hbk)).mp hK_unit
  rw [drazinInverse_pow] at hu
  have hz_eq : z = pertC (a ^ l) e := by
    dsimp only [z]
    rw [pertC_def, hal_pi, drazinInverse_pow, mul_assoc (drazinSpectralIdempotent a * e),
      mul_ringInverse_one_add_mul hu]
    simp only [mul_assoc]
  have hw_eq : w = pertPhi (a ^ l) e := by
    dsimp only [w]
    rw [hz_eq, pertC_def, hal_pi, drazinInverse_pow, pertPhi_def, hal_pi, drazinInverse_pow, sq]
    simp only [mul_assoc]
  have hh_eq : h = pertD (a ^ l) e := by
    dsimp only [h]
    rw [hw_eq, pertD_def, drazinInverse_pow]
  have hdisj : Disjoint (Submodule.span Rᵐᵒᵖ ({b ^ k} : Set R))
      (Submodule.span Rᵐᵒᵖ ({1 - drazinInverse a * a} : Set R)) := by
    rw [isStablePerturbation_iff, hsum, pow_mul_drazinInverse_pow_eq ha hl,
      (commute_drazinInverse a).eq] at hstab
    exact hstab
  have ht1 := drazinInverse_of_isStablePerturbation hal (by rwa [drazinInverse_pow]) hphi hstab
  rw [hsum] at ht1
  refine ⟨hu, hdisj, ?_, ?_⟩
  · change IsUnit w
    rw [hw_eq]
    exact hphi
  · calc drazinInverse b = drazinInverse (b ^ k) * b ^ (k - 1) :=
          (drazinInverse_pow_mul_pow_sub_one hb hk hk1).symm
      _ = (1 + z) * (h + h ^ 2 * e * drazinSpectralIdempotent a) * (1 - z) * b ^ (k - 1) := by
          rw [ht1, hz_eq, hh_eq, ← hal_pi]

/-- Explicit Drazin-inverse perturbation formula under positive Drazin index bounds
$l \ge i(a)$ and $k \ge i(b)$ (where $i(\cdot) = \max(\mathrm{ind}(\cdot), 1)$ is
`posDrazinIndex`): if $a^D$, $b^D$, and $K(a, b)^{-1}$ exist, then $1 + (a^D)^l (b^k - a^l)$
is invertible, $b^k R \cap (1 - a^D a) R = \{0\}$, $W_{k,l}$ is invertible, and
$b^D = (1 + Z_{k,l}) (H_{k,l} + H_{k,l}^2 E_{k,l} a^\pi) (1 - Z_{k,l}) b^{k-1}$. -/
theorem drazinInverse_perturbation {a b : R} {k l : ℕ}
    (ha : IsDrazinInvertible a) (hb : IsDrazinInvertible b)
    (hK : IsUnit (pertK a b)) (hl : posDrazinIndex a ≤ l) (hk : posDrazinIndex b ≤ k) :
    let e := b ^ k - a ^ l
    let z := drazinSpectralIdempotent a * e * drazinInverse a ^ l *
      Ring.inverse (1 + e * drazinInverse a ^ l)
    let w := 1 + e * z * Ring.inverse (1 + drazinInverse a ^ l * e) * drazinInverse a ^ l
    let h := Ring.inverse (1 + drazinInverse a ^ l * e) * drazinInverse a ^ l * Ring.inverse w
    IsUnit (1 + drazinInverse a ^ l * e) ∧
      Disjoint (Submodule.span Rᵐᵒᵖ ({b ^ k} : Set R))
        (Submodule.span Rᵐᵒᵖ ({1 - drazinInverse a * a} : Set R)) ∧
      IsUnit w ∧
      drazinInverse b = (1 + z) * (h + h ^ 2 * e * drazinSpectralIdempotent a) *
        (1 - z) * b ^ (k - 1) := by
  rw [ha.posDrazinIndex_eq_max_drazinIndex_one] at hl
  rw [hb.posDrazinIndex_eq_max_drazinIndex_one] at hk
  exact drazinInverse_perturbation_of_drazinIndex_le ha hb hK
    ((le_max_left _ _).trans hl) ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)

end DrazinPerturbationCorollary

end Ring

namespace Matrix

section ThreeByThreeAPI

/-- Construct a $3 \times 3$ matrix in `Matrix (Fin 3) (Fin 3) R` from its nine entries. -/
def threeByThree {R : Type*} (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂
    | 1, 0 => a₁₀ | 1, 1 => a₁₁ | 1, 2 => a₁₂
    | 2, 0 => a₂₀ | 2, 1 => a₂₁ | 2, 2 => a₂₂

/-- Definitional unfolding of `Matrix.threeByThree`. -/
theorem threeByThree_def {R : Type*} (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂
        | 1, 0 => a₁₀ | 1, 1 => a₁₁ | 1, 2 => a₁₂
        | 2, 0 => a₂₀ | 2, 1 => a₂₁ | 2, 2 => a₂₂ := rfl

/-- The $(0, 0)$ entry of `threeByThree` is `a₀₀`. -/
@[simp, grind =] theorem threeByThree_apply_zero_zero {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 0 0 = a₀₀ := rfl

/-- The $(0, 1)$ entry of `threeByThree` is `a₀₁`. -/
@[simp, grind =] theorem threeByThree_apply_zero_one {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 0 1 = a₀₁ := rfl

/-- The $(0, 2)$ entry of `threeByThree` is `a₀₂`. -/
@[simp, grind =] theorem threeByThree_apply_zero_two {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 0 2 = a₀₂ := rfl

/-- The $(1, 0)$ entry of `threeByThree` is `a₁₀`. -/
@[simp, grind =] theorem threeByThree_apply_one_zero {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 1 0 = a₁₀ := rfl

/-- The $(1, 1)$ entry of `threeByThree` is `a₁₁`. -/
@[simp, grind =] theorem threeByThree_apply_one_one {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 1 1 = a₁₁ := rfl

/-- The $(1, 2)$ entry of `threeByThree` is `a₁₂`. -/
@[simp, grind =] theorem threeByThree_apply_one_two {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 1 2 = a₁₂ := rfl

/-- The $(2, 0)$ entry of `threeByThree` is `a₂₀`. -/
@[simp, grind =] theorem threeByThree_apply_two_zero {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 2 0 = a₂₀ := rfl

/-- The $(2, 1)$ entry of `threeByThree` is `a₂₁`. -/
@[simp, grind =] theorem threeByThree_apply_two_one {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 2 1 = a₂₁ := rfl

/-- The $(2, 2)$ entry of `threeByThree` is `a₂₂`. -/
@[simp, grind =] theorem threeByThree_apply_two_two {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ 2 2 = a₂₂ := rfl

/-- Every $3 \times 3$ matrix equals `threeByThree` of its nine entries. -/
theorem eq_threeByThree {R : Type*} (M : Matrix (Fin 3) (Fin 3) R) :
    M = threeByThree (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2)
      (M 2 0) (M 2 1) (M 2 2) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Injectivity characterization of `Matrix.threeByThree`. -/
@[simp, grind =] theorem threeByThree_inj {R : Type*}
    {a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ : R} :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ =
        threeByThree b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ ↔
      a₀₀ = b₀₀ ∧ a₀₁ = b₀₁ ∧ a₀₂ = b₀₂ ∧ a₁₀ = b₁₀ ∧ a₁₁ = b₁₁ ∧ a₁₂ = b₁₂ ∧
        a₂₀ = b₂₀ ∧ a₂₁ = b₂₁ ∧ a₂₂ = b₂₂ := by
  refine ⟨fun h ↦ ⟨congrFun₂ h 0 0, congrFun₂ h 0 1, congrFun₂ h 0 2, congrFun₂ h 1 0,
    congrFun₂ h 1 1, congrFun₂ h 1 2, congrFun₂ h 2 0, congrFun₂ h 2 1, congrFun₂ h 2 2⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- The zero $3 \times 3$ matrix as `threeByThree 0 0 0 0 0 0 0 0 0`. -/
@[simp, grind =] theorem threeByThree_zero {R : Type*} [Zero R] :
    threeByThree (0 : R) 0 0 0 0 0 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The $3 \times 3$ identity matrix as `threeByThree`. -/
@[simp, grind =] theorem threeByThree_one {R : Type*} [Zero R] [One R] :
    threeByThree (1 : R) 0 0 0 1 0 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [threeByThree]

/-- Addition of `threeByThree` matrices. -/
@[simp, grind =] theorem threeByThree_add {R : Type*} [Add R]
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ +
        threeByThree b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ =
      threeByThree (a₀₀ + b₀₀) (a₀₁ + b₀₁) (a₀₂ + b₀₂) (a₁₀ + b₁₀) (a₁₁ + b₁₁) (a₁₂ + b₁₂)
        (a₂₀ + b₂₀) (a₂₁ + b₂₁) (a₂₂ + b₂₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Negation of a `threeByThree` matrix. -/
@[simp, grind =] theorem threeByThree_neg {R : Type*} [Neg R]
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : R) :
    -threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ =
      threeByThree (-a₀₀) (-a₀₁) (-a₀₂) (-a₁₀) (-a₁₁) (-a₁₂) (-a₂₀) (-a₂₁) (-a₂₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Subtraction of `threeByThree` matrices. -/
@[simp, grind =] theorem threeByThree_sub {R : Type*} [Sub R]
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ -
        threeByThree b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ =
      threeByThree (a₀₀ - b₀₀) (a₀₁ - b₀₁) (a₀₂ - b₀₂) (a₁₀ - b₁₀) (a₁₁ - b₁₁) (a₁₂ - b₁₂)
        (a₂₀ - b₂₀) (a₂₁ - b₂₁) (a₂₂ - b₂₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Multiplication of `threeByThree` matrices. -/
@[simp, grind =] theorem threeByThree_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ : R) :
    threeByThree a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ *
        threeByThree b₀₀ b₀₁ b₀₂ b₁₀ b₁₁ b₁₂ b₂₀ b₂₁ b₂₂ =
      threeByThree
        (a₀₀ * b₀₀ + a₀₁ * b₁₀ + a₀₂ * b₂₀) (a₀₀ * b₀₁ + a₀₁ * b₁₁ + a₀₂ * b₂₁)
          (a₀₀ * b₀₂ + a₀₁ * b₁₂ + a₀₂ * b₂₂)
        (a₁₀ * b₀₀ + a₁₁ * b₁₀ + a₁₂ * b₂₀) (a₁₀ * b₀₁ + a₁₁ * b₁₁ + a₁₂ * b₂₁)
          (a₁₀ * b₀₂ + a₁₁ * b₁₂ + a₁₂ * b₂₂)
        (a₂₀ * b₀₀ + a₂₁ * b₁₀ + a₂₂ * b₂₀) (a₂₀ * b₀₁ + a₂₁ * b₁₁ + a₂₂ * b₂₁)
          (a₂₀ * b₀₂ + a₂₁ * b₁₂ + a₂₂ * b₂₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [threeByThree, Matrix.mul_apply, Fin.sum_univ_three, add_assoc]

end ThreeByThreeAPI

section ConcreteWitnesses

/-- Non-degenerate intended-domain witness in $M_3(\mathbb{Q})$ jointly satisfying the
Drazin-inverse perturbation hypotheses (`Ring.drazinInverse_perturbation`) for non-commuting
index-$2$ elements $a, b$ with invertible $K(a, b)$ ($K(a, b)^2 \neq 1$). -/
theorem ratWitnessDrazinPerturbation :
    let a : Matrix (Fin 3) (Fin 3) ℚ := threeByThree 1 0 0 0 0 1 0 0 0
    let b : Matrix (Fin 3) (Fin 3) ℚ := threeByThree 4 (-2) 1 4 (-2) 2 0 0 0
    IsDrazinInvertible a ∧ IsDrazinInvertible b ∧
      posDrazinIndex a = 2 ∧ posDrazinIndex b = 2 ∧ IsUnit (Ring.pertK a b) := by
  set a : Matrix (Fin 3) (Fin 3) ℚ := threeByThree 1 0 0 0 0 1 0 0 0
  set aD : Matrix (Fin 3) (Fin 3) ℚ := threeByThree 1 0 0 0 0 0 0 0 0
  set b : Matrix (Fin 3) (Fin 3) ℚ := threeByThree 4 (-2) 1 4 (-2) 2 0 0 0
  set bD : Matrix (Fin 3) (Fin 3) ℚ := threeByThree 1 (-1 / 2) 0 1 (-1 / 2) 0 0 0 0
  have ha_draz : IsDrazinInverseOf a aD 2 := by
    rw [isDrazinInverseOf_iff, sq, Commute, SemiconjBy]
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [a, aD, threeByThree_mul, threeByThree_inj]; norm_num
  have hb_draz : IsDrazinInverseOf b bD 2 := by
    rw [isDrazinInverseOf_iff, sq, Commute, SemiconjBy]
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [b, bD, threeByThree_mul, threeByThree_inj]; norm_num
  have ha : IsDrazinInvertible a := ⟨aD, 2, ha_draz⟩
  have hb : IsDrazinInvertible b := ⟨bD, 2, hb_draz⟩
  have ha_idx : posDrazinIndex a = 2 := by
    refine le_antisymm (ha_draz.posDrazinIndex_le (by omega)) ?_
    by_contra hlt
    have h1 : posDrazinIndex a = 1 := by
      have hpos := ha.one_le_posDrazinIndex
      omega
    have hgrp : IsGroupInvertible a :=
      isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mpr ⟨ha, h1⟩
    have haxa : a * aD * a = a := by
      rw [ha_draz.eq_drazinInverse]; exact IsGroupInvertible.mul_drazinInverse_mul hgrp
    have h12 := congrFun₂ haxa 1 2
    simp only [a, aD, threeByThree_mul, threeByThree_apply_one_two] at h12
    norm_num at h12
  have hb_idx : posDrazinIndex b = 2 := by
    refine le_antisymm (hb_draz.posDrazinIndex_le (by omega)) ?_
    by_contra hlt
    have h1 : posDrazinIndex b = 1 := by
      have hpos := hb.one_le_posDrazinIndex
      omega
    have hgrp : IsGroupInvertible b :=
      isGroupInvertible_iff_isDrazinInvertible_and_posDrazinIndex_eq_one.mpr ⟨hb, h1⟩
    have bxb : b * bD * b = b := by
      rw [hb_draz.eq_drazinInverse]; exact IsGroupInvertible.mul_drazinInverse_mul hgrp
    have h02 := congrFun₂ bxb 0 2
    simp only [b, bD, threeByThree_mul, threeByThree_apply_zero_two] at h02
    norm_num at h02
  have hK : IsUnit (Ring.pertK a b) := by
    rw [Ring.pertK_def, ← ha_draz.eq_drazinInverse, ← hb_draz.eq_drazinInverse]
    have hK_eq : b * bD + a * aD - 1 = threeByThree (2 : ℚ) (-1) 0 2 (-2) 0 0 0 (-1) := by
      simp only [a, aD, b, bD, ← threeByThree_one, threeByThree_mul, threeByThree_add,
        threeByThree_sub, threeByThree_inj]
      norm_num
    rw [hK_eq]
    have h1 : threeByThree (2 : ℚ) (-1) 0 2 (-2) 0 0 0 (-1) *
        threeByThree (1 : ℚ) (-1 / 2) 0 1 (-1) 0 0 0 (-1) = 1 := by
      simp only [← threeByThree_one, threeByThree_mul, threeByThree_inj]; norm_num
    have h2 : threeByThree (1 : ℚ) (-1 / 2) 0 1 (-1) 0 0 0 (-1) *
        threeByThree (2 : ℚ) (-1) 0 2 (-2) 0 0 0 (-1) = 1 := by
      simp only [← threeByThree_one, threeByThree_mul, threeByThree_inj]; norm_num
    exact ⟨⟨threeByThree (2 : ℚ) (-1) 0 2 (-2) 0 0 0 (-1),
      threeByThree (1 : ℚ) (-1 / 2) 0 1 (-1) 0 0 0 (-1), h1, h2⟩, rfl⟩
  exact ⟨ha, hb, ha_idx, hb_idx, hK⟩

end ConcreteWitnesses

end Matrix

end Papers.arxiv_1210_1627
