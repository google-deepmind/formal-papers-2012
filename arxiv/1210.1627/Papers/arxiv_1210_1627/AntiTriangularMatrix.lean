module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fapeng Du and Yifeng Xue, "The perturbation of the group inverse under the stable perturbation
in a unital ring", arXiv:1210.1627v1 (2012-10-05), https://arxiv.org/abs/1210.1627v1. Original
paper copyright (c) 2012 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6,
https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_1210_1627.GroupPerturbation

import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Group Inverses of Anti-Triangular Block Matrices

Formalizes Section 4 of Du and Xue, "The perturbation of the group inverse under the stable
perturbation in a unital ring" (`arXiv:1210.1627v1`), giving explicit formulas for the group
inverse of $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix} \in M_2(R)$ over an arbitrary unital
ring $R$ and an involution ring (`[StarRing R]`). All declarations reside inside
`namespace Papers.arxiv_1210_1627`:

1. **General $k = b^\# b + c^\# c - 1$ case**: `Matrix.isGroupInvertible_antiTriangular`,
   `Matrix.drazinInverse_antiTriangular_of_spectral_mul_eq_zero`, and
   `Matrix.drazinInverse_antiTriangular_of_mul_spectral_eq_zero` (Proposition 4.1, with the repaired
   $(1,2)$ entry in the $d c^\pi = 0$ branch).
2. **Idempotent-absorption and $*$-ring specializations**:
   `Matrix.isGroupInvertible_antiTriangular_of_idem_comm`,
   `Matrix.drazinInverse_antiTriangular_of_idem_comm_of_spectral_mul_eq_zero`,
   `Matrix.drazinInverse_antiTriangular_of_idem_comm_of_mul_spectral_eq_zero` (Corollary 4.2),
   and `Matrix.drazinInverse_antiTriangular_mul_star` /
   `Matrix.drazinInverse_antiTriangular_star_mul` (Corollary 4.3).
3. **Witnesses and counterexample**: `Matrix.not_isDrazinInverseOf_antiTriangular_unrepaired`
   (refuting the printed $(1,2)$ block in the $d c^\pi = 0$ case of Proposition 4.1) and
   non-commuting $M_2(\mathbb{Z})$ witnesses `Matrix.intWitnessAntiTriangular`,
   `Matrix.intWitnessAntiTriangularStar`.

## Main declarations

All declarations below live inside `namespace Papers.arxiv_1210_1627`.

- `Matrix.isGroupInvertible_antiTriangular`,
  `Matrix.drazinInverse_antiTriangular_of_spectral_mul_eq_zero`,
  `Matrix.drazinInverse_antiTriangular_of_mul_spectral_eq_zero`.
- `Matrix.isGroupInvertible_antiTriangular_of_idem_comm`,
  `Matrix.drazinInverse_antiTriangular_of_idem_comm_of_spectral_mul_eq_zero`,
  `Matrix.drazinInverse_antiTriangular_of_idem_comm_of_mul_spectral_eq_zero`.
- `Matrix.isGroupInvertible_antiTriangular_mul_star`,
  `Matrix.drazinInverse_antiTriangular_mul_star`,
  `Matrix.isGroupInvertible_antiTriangular_star_mul`,
  `Matrix.drazinInverse_antiTriangular_star_mul`.
- `Matrix.not_isDrazinInverseOf_antiTriangular_unrepaired`,
  `Matrix.intWitnessAntiTriangular`, `Matrix.intWitnessAntiTriangularStar`.

## Source correspondence

- Section 4:
  - Proposition 4.1: `Matrix.isGroupInvertible_antiTriangular`,
    `Matrix.drazinInverse_antiTriangular_of_spectral_mul_eq_zero`,
    `Matrix.drazinInverse_antiTriangular_of_mul_spectral_eq_zero` (with the $(1,2)$ block of the
    $d c^\pi = 0$ branch repaired; see `Papers/arxiv_1210_1627/README.md`).
  - Corollary 4.2: `Matrix.isGroupInvertible_antiTriangular_of_idem_comm`,
    `Matrix.drazinInverse_antiTriangular_of_idem_comm_of_spectral_mul_eq_zero`,
    `Matrix.drazinInverse_antiTriangular_of_idem_comm_of_mul_spectral_eq_zero`.
  - Corollary 4.3 (generalized without unused $p \neq 0$):
    `Matrix.isGroupInvertible_antiTriangular_mul_star`,
    `Matrix.drazinInverse_antiTriangular_mul_star`,
    `Matrix.isGroupInvertible_antiTriangular_star_mul`,
    `Matrix.drazinInverse_antiTriangular_star_mul`.
-/

@[expose] public section

namespace Papers.arxiv_1210_1627

namespace Matrix

section AntiTriangularSetup

variable {R : Type*} [Ring R]

private lemma k_mul_drazinInverse_left {b c : R} :
    (drazinInverse b * b + drazinInverse c * c - 1) * drazinInverse c =
      drazinInverse b * b * drazinInverse c := by
  calc (drazinInverse b * b + drazinInverse c * c - 1) * drazinInverse c
      = drazinInverse b * b * drazinInverse c + drazinInverse c * c * drazinInverse c -
          drazinInverse c := by noncomm_ring
    _ = drazinInverse b * b * drazinInverse c := by
        rw [drazinInverse_mul_self, add_sub_cancel_right]

private lemma k_mul_idemp_comm {b c : R} (hb : IsGroupInvertible b)
    (hc : IsGroupInvertible c) :
    (drazinInverse b * b + drazinInverse c * c - 1) * (drazinInverse b * b) =
      (drazinInverse c * c) * (drazinInverse b * b + drazinInverse c * c - 1) := by
  have hp : drazinInverse b * b * (drazinInverse b * b) = drazinInverse b * b :=
    (hb.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left).eq
  have hq : drazinInverse c * c * (drazinInverse c * c) = drazinInverse c * c :=
    (hc.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left).eq
  calc (drazinInverse b * b + drazinInverse c * c - 1) * (drazinInverse b * b)
      = drazinInverse b * b * (drazinInverse b * b) +
          drazinInverse c * c * (drazinInverse b * b) - drazinInverse b * b := by noncomm_ring
    _ = drazinInverse c * c * (drazinInverse b * b) := by rw [hp, add_sub_cancel_left]
    _ = drazinInverse c * c * (drazinInverse b * b) +
          drazinInverse c * c * (drazinInverse c * c) - drazinInverse c * c := by
        rw [hq, add_sub_cancel_right]
    _ = (drazinInverse c * c) * (drazinInverse b * b + drazinInverse c * c - 1) := by
        noncomm_ring

private lemma kInv_mul_idemp_comm {b c : R} (hb : IsGroupInvertible b)
    (hc : IsGroupInvertible c) (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1)) :
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    (drazinInverse b * b) * kInv = kInv * (drazinInverse c * c) := by
  set k := drazinInverse b * b + drazinInverse c * c - 1
  set kInv := Ring.inverse k
  have hk_comm : k * (drazinInverse b * b) = (drazinInverse c * c) * k := k_mul_idemp_comm hb hc
  calc (drazinInverse b * b) * kInv
      = (kInv * k) * (drazinInverse b * b) * kInv := by
        rw [Ring.inverse_mul_cancel _ hk, one_mul]
    _ = kInv * (k * (drazinInverse b * b)) * kInv := by simp only [mul_assoc]
    _ = kInv * ((drazinInverse c * c) * (k * kInv)) := by rw [hk_comm]; simp only [mul_assoc]
    _ = kInv * (drazinInverse c * c) := by rw [Ring.mul_inverse_cancel _ hk, mul_one]

private lemma mul_kInv_drazinInverse_kInv {b c : R} (hb : IsGroupInvertible b)
    (hc : IsGroupInvertible c) (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1)) :
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    b * (kInv * drazinInverse b * kInv) = b * drazinInverse b * kInv := by
  set k := drazinInverse b * b + drazinInverse c * c - 1
  set kInv := Ring.inverse k
  have h1 : b * (drazinInverse b * b) = b := by
    rw [← mul_assoc, IsGroupInvertible.mul_drazinInverse_mul hb]
  have hk_b : k * drazinInverse b = drazinInverse c * c * drazinInverse b := by
    simpa only [k, add_comm (drazinInverse b * b)] using k_mul_drazinInverse_left (b := c) (c := b)
  have hcomm : (drazinInverse b * b) * kInv = kInv * (drazinInverse c * c) :=
    kInv_mul_idemp_comm hb hc hk
  calc b * (kInv * drazinInverse b * kInv)
      = (b * (drazinInverse b * b)) * kInv * drazinInverse b * kInv := by
        rw [h1]; simp only [mul_assoc]
    _ = b * ((drazinInverse b * b) * kInv) * drazinInverse b * kInv := by simp only [mul_assoc]
    _ = b * (kInv * (drazinInverse c * c * drazinInverse b)) * kInv := by
        rw [hcomm]; simp only [mul_assoc]
    _ = b * ((kInv * k) * drazinInverse b) * kInv := by rw [← hk_b]; simp only [mul_assoc]
    _ = b * drazinInverse b * kInv := by rw [Ring.inverse_mul_cancel _ hk, one_mul]

private lemma drazinInverse_kInv_sq_drazinInverse {b c : R} (hb : IsGroupInvertible b)
    (hc : IsGroupInvertible c) (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1)) :
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    drazinInverse c * kInv * kInv * drazinInverse b =
      drazinInverse c * kInv * drazinInverse b := by
  set k := drazinInverse b * b + drazinInverse c * c - 1
  set kInv := Ring.inverse k
  have hcc : drazinInverse c * (drazinInverse c * c) = drazinInverse c := by
    rw [← (commute_drazinInverse c).eq, ← mul_assoc, drazinInverse_mul_self]
  have hk_sym : (drazinInverse b * b) * kInv = kInv * (drazinInverse c * c) :=
    kInv_mul_idemp_comm hb hc hk
  have hk_sym' : (drazinInverse c * c) * kInv = kInv * (drazinInverse b * b) := by
    simpa only [kInv, k, add_comm (drazinInverse c * c)] using kInv_mul_idemp_comm hc hb
      (by rwa [add_comm (drazinInverse c * c)])
  have hcomm_sq : (drazinInverse c * c) * kInv * kInv = kInv * kInv * (drazinInverse c * c) := by
    calc (drazinInverse c * c) * kInv * kInv
        = kInv * ((drazinInverse b * b) * kInv) := by rw [hk_sym', mul_assoc]
      _ = kInv * kInv * (drazinInverse c * c) := by rw [hk_sym, ← mul_assoc]
  have hk_b : k * drazinInverse b = drazinInverse c * c * drazinInverse b := by
    simpa only [k, add_comm (drazinInverse b * b)] using k_mul_drazinInverse_left (b := c) (c := b)
  calc drazinInverse c * kInv * kInv * drazinInverse b
      = (drazinInverse c * (drazinInverse c * c)) * kInv * kInv * drazinInverse b := by
        rw [hcc]
    _ = drazinInverse c * ((drazinInverse c * c) * kInv * kInv) * drazinInverse b := by
        simp only [mul_assoc]
    _ = drazinInverse c * kInv * kInv * (drazinInverse c * c * drazinInverse b) := by
        rw [hcomm_sq]; simp only [mul_assoc]
    _ = drazinInverse c * kInv * ((kInv * k) * drazinInverse b) := by
        rw [← hk_b]; simp only [mul_assoc]
    _ = drazinInverse c * kInv * drazinInverse b := by
        rw [Ring.inverse_mul_cancel _ hk, one_mul]

private lemma one_sub_mul_kInv_eq {b c : R} (hb : IsGroupInvertible b)
    (hc : IsGroupInvertible c) (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1)) :
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    1 - b * drazinInverse b * kInv = -drazinSpectralIdempotent c * kInv ∧
      drazinSpectralIdempotent c * kInv = kInv * drazinSpectralIdempotent b := by
  set k := drazinInverse b * b + drazinInverse c * c - 1
  set kInv := Ring.inverse k
  have hk_sub : k - b * drazinInverse b = -(1 - c * drazinInverse c) := by
    rw [(commute_drazinInverse b).eq, (commute_drazinInverse c).eq]
    simp only [k]; noncomm_ring
  have h1 : 1 - b * drazinInverse b * kInv = -drazinSpectralIdempotent c * kInv := by
    calc 1 - b * drazinInverse b * kInv
        = k * kInv - b * drazinInverse b * kInv := by rw [Ring.mul_inverse_cancel _ hk]
      _ = (k - b * drazinInverse b) * kInv := (sub_mul _ _ _).symm
      _ = -drazinSpectralIdempotent c * kInv := by rw [hk_sub, drazinSpectralIdempotent_def]
  have hk_sym' : (drazinInverse c * c) * kInv = kInv * (drazinInverse b * b) := by
    simpa only [kInv, k, add_comm (drazinInverse c * c)] using kInv_mul_idemp_comm hc hb
      (by rwa [add_comm (drazinInverse c * c)])
  have h2 : drazinSpectralIdempotent c * kInv = kInv * drazinSpectralIdempotent b := by
    rw [Ring.drazinSpectralIdempotent_eq_one_sub_mul_left,
      Ring.drazinSpectralIdempotent_eq_one_sub_mul_left,
      sub_mul, mul_sub, one_mul, mul_one, hk_sym']
  exact ⟨h1, h2⟩

private lemma antiTriangular_pert_setup {b c d : R} (hb : IsGroupInvertible b)
    (hc : IsGroupInvertible c) (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1))
    (hcond : drazinSpectralIdempotent b * d = 0 ∨ d * drazinSpectralIdempotent c = 0) :
    let a : Matrix (Fin 2) (Fin 2) R := twoByTwo 0 b c 0
    let δa : Matrix (Fin 2) (Fin 2) R := twoByTwo d 0 0 0
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    IsGroupInvertible a ∧
      IsUnit (1 + drazinInverse a * δa) ∧
      Ring.inverse (1 + drazinInverse a * δa) =
        twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1 ∧
      Ring.pertPhi a δa = 1 ∧
      Ring.IsStablePerturbation a (drazinInverse a) (a + δa) ∧
      drazinSpectralIdempotent a =
        twoByTwo (-drazinSpectralIdempotent c * kInv) 0 0 (-drazinSpectralIdempotent b * kInv) := by
  set a : Matrix (Fin 2) (Fin 2) R := twoByTwo 0 b c 0
  set δa : Matrix (Fin 2) (Fin 2) R := twoByTwo d 0 0 0
  set k := drazinInverse b * b + drazinInverse c * c - 1
  set kInv := Ring.inverse k
  have hk' : IsUnit (drazinInverse c * c + drazinInverse b * b - 1) := by
    rwa [add_comm (drazinInverse c * c)]
  have ha : IsGroupInvertible a := isGroupInvertible_antiDiag hb hc hk
  have haInv : drazinInverse a =
      twoByTwo 0 (kInv * drazinInverse c * kInv) (kInv * drazinInverse b * kInv) 0 :=
    drazinInverse_antiDiag hb hc hk
  have hu_mul1 : (1 + drazinInverse a * δa) *
      twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1 = 1 := by
    rw [haInv]
    simp only [δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]
    refine ⟨by noncomm_ring, by noncomm_ring, by noncomm_ring, by noncomm_ring⟩
  have hu_mul2 : twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1 *
      (1 + drazinInverse a * δa) = 1 := by
    rw [haInv]
    simp only [δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_inj]
    refine ⟨by noncomm_ring, by noncomm_ring, by noncomm_ring, by noncomm_ring⟩
  have hu : IsUnit (1 + drazinInverse a * δa) :=
    ⟨⟨1 + drazinInverse a * δa,
      twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1, hu_mul1, hu_mul2⟩, rfl⟩
  have huInv : Ring.inverse (1 + drazinInverse a * δa) =
      twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1 := by
    calc Ring.inverse (1 + drazinInverse a * δa)
        = Ring.inverse (1 + drazinInverse a * δa) *
            ((1 + drazinInverse a * δa) *
              twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1) := by rw [hu_mul1, mul_one]
      _ = twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1 := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have hb_k : b * (kInv * drazinInverse b * kInv) = b * drazinInverse b * kInv :=
    mul_kInv_drazinInverse_kInv hb hc hk
  have hc_k : c * (kInv * drazinInverse c * kInv) = c * drazinInverse c * kInv := by
    simpa only [kInv, k, add_comm (drazinInverse c * c)] using mul_kInv_drazinInverse_kInv hc hb hk'
  have hpair1 := one_sub_mul_kInv_eq hb hc hk
  have hpi_11 : 1 - b * drazinInverse b * kInv = -drazinSpectralIdempotent c * kInv := hpair1.1
  have hpi_swap : drazinSpectralIdempotent c * kInv = kInv * drazinSpectralIdempotent b :=
    hpair1.2
  have hpi_22 : 1 - c * drazinInverse c * kInv = -drazinSpectralIdempotent b * kInv := by
    simpa only [kInv, k, add_comm (drazinInverse c * c)] using (one_sub_mul_kInv_eq hc hb hk').1
  have haPi : drazinSpectralIdempotent a =
      twoByTwo (-drazinSpectralIdempotent c * kInv) 0 0 (-drazinSpectralIdempotent b * kInv) := by
    rw [drazinSpectralIdempotent_def, haInv]
    simp only [a, ← twoByTwo_one, twoByTwo_mul, twoByTwo_sub, zero_mul, mul_zero, add_zero,
      zero_add, sub_zero, hb_k, hc_k, hpi_11, hpi_22]
  have h0_11 : (-drazinSpectralIdempotent c * kInv) * d * (-drazinSpectralIdempotent c * kInv) =
      0 := by
    rcases hcond with hbd | hdc
    · calc (-drazinSpectralIdempotent c * kInv) * d * (-drazinSpectralIdempotent c * kInv)
          = -(drazinSpectralIdempotent c * kInv) * d * (-drazinSpectralIdempotent c * kInv) := by
            noncomm_ring
        _ = -(kInv * (drazinSpectralIdempotent b * d)) *
              (-drazinSpectralIdempotent c * kInv) := by rw [hpi_swap]; noncomm_ring
        _ = 0 := by rw [hbd, mul_zero, neg_zero, zero_mul]
    · calc (-drazinSpectralIdempotent c * kInv) * d * (-drazinSpectralIdempotent c * kInv)
          = (drazinSpectralIdempotent c * kInv) * (d * drazinSpectralIdempotent c) * kInv := by
            noncomm_ring
        _ = 0 := by rw [hdc, mul_zero, zero_mul]
  have h0_d : d * (-drazinSpectralIdempotent c * kInv) * d = 0 := by
    rcases hcond with hbd | hdc
    · calc d * (-drazinSpectralIdempotent c * kInv) * d
          = -d * (drazinSpectralIdempotent c * kInv) * d := by noncomm_ring
        _ = -d * kInv * (drazinSpectralIdempotent b * d) := by rw [hpi_swap]; noncomm_ring
        _ = 0 := by rw [hbd, mul_zero]
    · calc d * (-drazinSpectralIdempotent c * kInv) * d
          = -(d * drazinSpectralIdempotent c) * kInv * d := by noncomm_ring
        _ = 0 := by rw [hdc]; noncomm_ring
  have hphi : Ring.pertPhi a δa = 1 := by
    rw [Ring.pertPhi_def, haPi, huInv, haInv, sq]
    simp only [δa, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, zero_mul, mul_zero, add_zero,
      zero_add, h0_d]
  have hstab : Ring.IsStablePerturbation a (drazinInverse a) (a + δa) := by
    rw [Ring.isStablePerturbation_iff_add_mul_inverse_one_sub_eq_zero
      ha.isSemigroupInverse_drazinInverse hu, ← Ring.drazinSpectralIdempotent_eq_one_sub_mul_left,
      haPi, huInv]
    have hmul_entry : (d - b * (kInv * drazinInverse b * kInv * d)) *
        (-drazinSpectralIdempotent c * kInv) = 0 := by
      have h1 : d - b * (kInv * drazinInverse b * kInv * d) =
          (-drazinSpectralIdempotent c * kInv) * d := by
        calc d - b * (kInv * drazinInverse b * kInv * d)
            = d - (b * (kInv * drazinInverse b * kInv)) * d := by simp only [mul_assoc]
          _ = (1 - b * drazinInverse b * kInv) * d := by rw [hb_k]; noncomm_ring
          _ = (-drazinSpectralIdempotent c * kInv) * d := by rw [hpi_11]
      rw [h1, h0_11]
    have hc_pi : c * (-drazinSpectralIdempotent c * kInv) = 0 := by
      rw [← mul_assoc, mul_neg, IsGroupInvertible.mul_drazinSpectralIdempotent hc,
        neg_zero, zero_mul]
    have hb_pi : b * (-drazinSpectralIdempotent b * kInv) = 0 := by
      rw [← mul_assoc, mul_neg, IsGroupInvertible.mul_drazinSpectralIdempotent hb,
        neg_zero, zero_mul]
    simp only [a, δa, twoByTwo_add, twoByTwo_mul, zero_mul, mul_zero, add_zero, zero_add,
      mul_one, ← twoByTwo_zero, twoByTwo_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (d + b * (-kInv * drazinInverse b * kInv * d)) *
              (-drazinSpectralIdempotent c * kInv)
          = (d - b * (kInv * drazinInverse b * kInv * d)) *
              (-drazinSpectralIdempotent c * kInv) := by noncomm_ring
        _ = 0 := hmul_entry
    · exact hb_pi
    · exact hc_pi
    · noncomm_ring
  exact ⟨ha, hu, huInv, hphi, hstab, haPi⟩

end AntiTriangularSetup

section AntiTriangularGroupInverse

variable {R : Type*} [Ring R]

/-- If $b^\#$, $c^\#$, and $k^{-1} = (b^\# b + c^\# c - 1)^{-1}$ exist and either
$b^\pi d = 0$ or $d c^\pi = 0$, then $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix}$ is group
invertible. -/
theorem isGroupInvertible_antiTriangular {b c d : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1))
    (hcond : drazinSpectralIdempotent b * d = 0 ∨ d * drazinSpectralIdempotent c = 0) :
    IsGroupInvertible (twoByTwo d b c 0) := by
  obtain ⟨ha, hu, _, hphi, hstab, _⟩ := antiTriangular_pert_setup hb hc hk hcond
  have hsum : twoByTwo 0 b c 0 + twoByTwo d 0 0 0 = twoByTwo d b c 0 := by
    simp only [twoByTwo_add, zero_add, add_zero]
  rw [← hsum]
  exact Ring.isGroupInvertible_of_isStablePerturbation ha hu (hphi ▸ isUnit_one) hstab

/-- Explicit group inverse formula for $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix}$ when
$b^\#$, $c^\#$, and $k^{-1} = (b^\# b + c^\# c - 1)^{-1}$ exist and $b^\pi d = 0$: the blocks are
$(1, 1) = -k^{-1} c^\# k^{-1} b^\# k^{-1} d c^\pi k^{-1}$, $(1, 2) = k^{-1} c^\# k^{-1}$,
$(2, 1) = k^{-1} b^\# k^{-1}(1 + d k^{-1} c^\# k^{-1} b^\# k^{-1} d c^\pi k^{-1})$, and
$(2, 2) = -k^{-1} b^\# k^{-1} d k^{-1} c^\# k^{-1}$. -/
theorem drazinInverse_antiTriangular_of_spectral_mul_eq_zero {b c d : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1))
    (hbd : drazinSpectralIdempotent b * d = 0) :
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    drazinInverse (twoByTwo d b c 0) =
      twoByTwo
        (-kInv * drazinInverse c * kInv * drazinInverse b * kInv * d *
          drazinSpectralIdempotent c * kInv)
        (kInv * drazinInverse c * kInv)
        (kInv * drazinInverse b * kInv * (1 + d * kInv * drazinInverse c * kInv *
          drazinInverse b * kInv * d * drazinSpectralIdempotent c * kInv))
        (-kInv * drazinInverse b * kInv * d * kInv * drazinInverse c * kInv) := by
  set a : Matrix (Fin 2) (Fin 2) R := twoByTwo 0 b c 0
  set δa : Matrix (Fin 2) (Fin 2) R := twoByTwo d 0 0 0
  set k := drazinInverse b * b + drazinInverse c * c - 1
  set kInv := Ring.inverse k
  obtain ⟨ha, hu, huInv, hphi, hstab, haPi⟩ :=
    antiTriangular_pert_setup hb hc hk (Or.inl hbd)
  change IsGroupInvertible a at ha
  change IsUnit (1 + drazinInverse a * δa) at hu
  change Ring.inverse (1 + drazinInverse a * δa) =
    twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1 at huInv
  change Ring.pertPhi a δa = 1 at hphi
  change Ring.IsStablePerturbation a (drazinInverse a) (a + δa) at hstab
  change drazinSpectralIdempotent a =
    twoByTwo (-drazinSpectralIdempotent c * kInv) 0 0 (-drazinSpectralIdempotent b * kInv) at haPi
  have haInv : drazinInverse a =
      twoByTwo 0 (kInv * drazinInverse c * kInv) (kInv * drazinInverse b * kInv) 0 :=
    drazinInverse_antiDiag hb hc hk
  have ht1 : drazinInverse (a + δa) =
      (1 + Ring.pertC a δa) * (Ring.pertD a δa + Ring.pertD a δa ^ 2 * δa *
        drazinSpectralIdempotent a) * (1 - Ring.pertC a δa) :=
    Ring.drazinInverse_of_isStablePerturbation ha hu (hphi ▸ isUnit_one) hstab
  have hsum : a + δa = twoByTwo d b c 0 := by
    simp only [a, δa, twoByTwo_add, zero_add, add_zero]
  have hd_eq : Ring.pertD a δa = twoByTwo 0 (kInv * drazinInverse c * kInv)
      (kInv * drazinInverse b * kInv)
      (-kInv * drazinInverse b * kInv * d * kInv * drazinInverse c * kInv) := by
    rw [Ring.pertD_def, hphi, Ring.inverse_one, mul_one, huInv, haInv]
    simp only [twoByTwo_mul, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    rw [twoByTwo_inj]
    refine ⟨rfl, rfl, rfl, by noncomm_ring⟩
  have hc_eq : Ring.pertC a δa = 0 := by
    have hpi_swap : drazinSpectralIdempotent c * kInv = kInv * drazinSpectralIdempotent b :=
      (one_sub_mul_kInv_eq hb hc hk).2
    have h0 : (-drazinSpectralIdempotent c * kInv) * d = 0 := by
      rw [neg_mul, hpi_swap, ← neg_mul, mul_assoc (-kInv) (drazinSpectralIdempotent b) d, hbd,
        mul_zero]
    rw [Ring.pertC_def, haPi, huInv, haInv]
    simp only [δa, twoByTwo_mul, zero_mul, mul_zero, add_zero, h0, ← twoByTwo_zero]
  have hsq_k : drazinInverse c * kInv * kInv * drazinInverse b =
      drazinInverse c * kInv * drazinInverse b :=
    drazinInverse_kInv_sq_drazinInverse hb hc hk
  rw [← hsum, ht1, hc_eq, hd_eq, haPi, add_zero, sub_zero, one_mul, mul_one, sq]
  simp only [δa, twoByTwo_mul, twoByTwo_add, zero_mul, mul_zero, add_zero, zero_add]
  rw [twoByTwo_inj]
  refine ⟨?_, rfl, ?_, rfl⟩
  · calc _ = -kInv * (drazinInverse c * kInv * kInv * drazinInverse b) * kInv * d *
          drazinSpectralIdempotent c * kInv := by noncomm_ring
      _ = _ := by rw [hsq_k]; noncomm_ring
  · calc _ = kInv * drazinInverse b * kInv +
          kInv * drazinInverse b * kInv * d * kInv *
            (drazinInverse c * kInv * kInv * drazinInverse b) * kInv * d *
            (drazinSpectralIdempotent c * kInv) := by noncomm_ring
      _ = _ := by rw [hsq_k]; noncomm_ring

/-- Explicit group inverse formula for $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix}$ when
$b^\#$, $c^\#$, and $k^{-1} = (b^\# b + c^\# c - 1)^{-1}$ exist and $d c^\pi = 0$: the blocks are
$(1, 1) = -k^{-1} b^\pi d k^{-1} c^\# k^{-1} b^\# k^{-1}$,
$(1, 2) = (1 + k^{-1} b^\pi d k^{-1} c^\# k^{-1} b^\# k^{-1} d) k^{-1} c^\# k^{-1}$,
$(2, 1) = k^{-1} b^\# k^{-1}$, and $(2, 2) = -k^{-1} b^\# k^{-1} d k^{-1} c^\# k^{-1}$. -/
theorem drazinInverse_antiTriangular_of_mul_spectral_eq_zero {b c d : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1))
    (hdc : d * drazinSpectralIdempotent c = 0) :
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    drazinInverse (twoByTwo d b c 0) =
      twoByTwo
        (-kInv * drazinSpectralIdempotent b * d * kInv * drazinInverse c * kInv *
          drazinInverse b * kInv)
        ((1 + kInv * drazinSpectralIdempotent b * d * kInv * drazinInverse c * kInv *
          drazinInverse b * kInv * d) * kInv * drazinInverse c * kInv)
        (kInv * drazinInverse b * kInv)
        (-kInv * drazinInverse b * kInv * d * kInv * drazinInverse c * kInv) := by
  set a : Matrix (Fin 2) (Fin 2) R := twoByTwo 0 b c 0
  set δa : Matrix (Fin 2) (Fin 2) R := twoByTwo d 0 0 0
  set k := drazinInverse b * b + drazinInverse c * c - 1
  set kInv := Ring.inverse k
  obtain ⟨ha, hu, huInv, hphi, hstab, haPi⟩ :=
    antiTriangular_pert_setup hb hc hk (Or.inr hdc)
  change IsGroupInvertible a at ha
  change IsUnit (1 + drazinInverse a * δa) at hu
  change Ring.inverse (1 + drazinInverse a * δa) =
    twoByTwo 1 0 (-kInv * drazinInverse b * kInv * d) 1 at huInv
  change Ring.pertPhi a δa = 1 at hphi
  change Ring.IsStablePerturbation a (drazinInverse a) (a + δa) at hstab
  change drazinSpectralIdempotent a =
    twoByTwo (-drazinSpectralIdempotent c * kInv) 0 0 (-drazinSpectralIdempotent b * kInv) at haPi
  have haInv : drazinInverse a =
      twoByTwo 0 (kInv * drazinInverse c * kInv) (kInv * drazinInverse b * kInv) 0 :=
    drazinInverse_antiDiag hb hc hk
  have ht1 : drazinInverse (a + δa) =
      (1 + Ring.pertC a δa) * (Ring.pertD a δa + Ring.pertD a δa ^ 2 * δa *
        drazinSpectralIdempotent a) * (1 - Ring.pertC a δa) :=
    Ring.drazinInverse_of_isStablePerturbation ha hu (hphi ▸ isUnit_one) hstab
  have hsum : a + δa = twoByTwo d b c 0 := by
    simp only [a, δa, twoByTwo_add, zero_add, add_zero]
  have hd_eq : Ring.pertD a δa = twoByTwo 0 (kInv * drazinInverse c * kInv)
      (kInv * drazinInverse b * kInv)
      (-kInv * drazinInverse b * kInv * d * kInv * drazinInverse c * kInv) := by
    rw [Ring.pertD_def, hphi, Ring.inverse_one, mul_one, huInv, haInv]
    simp only [twoByTwo_mul, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    rw [twoByTwo_inj]
    refine ⟨rfl, rfl, rfl, by noncomm_ring⟩
  have hpi_swap : drazinSpectralIdempotent c * kInv = kInv * drazinSpectralIdempotent b :=
    (one_sub_mul_kInv_eq hb hc hk).2
  have hc_eq : Ring.pertC a δa =
      twoByTwo 0 (-kInv * drazinSpectralIdempotent b * d * kInv * drazinInverse c * kInv) 0 0 := by
    rw [Ring.pertC_def, haPi, huInv, haInv]
    simp only [δa, twoByTwo_mul, zero_mul, mul_zero, add_zero]
    rw [twoByTwo_inj]
    refine ⟨rfl, ?_, rfl, rfl⟩
    calc -drazinSpectralIdempotent c * kInv * d * 1 * (kInv * drazinInverse c * kInv)
        = -(drazinSpectralIdempotent c * kInv) * d * (kInv * drazinInverse c * kInv) := by
          noncomm_ring
      _ = -kInv * drazinSpectralIdempotent b * d * kInv * drazinInverse c * kInv := by
          rw [hpi_swap]; noncomm_ring
  have hdelta_pi : δa * drazinSpectralIdempotent a = 0 := by
    rw [haPi]
    simp only [δa, twoByTwo_mul, zero_mul, mul_zero, add_zero, ← twoByTwo_zero]
    rw [twoByTwo_inj]
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [← mul_assoc, mul_neg, hdc, neg_zero, zero_mul]
  have hdelta_pi' : Ring.pertD a δa ^ 2 * δa * drazinSpectralIdempotent a = 0 := by
    rw [mul_assoc _ δa, hdelta_pi, mul_zero]
  have hsq_k : drazinInverse c * kInv * kInv * drazinInverse b =
      drazinInverse c * kInv * drazinInverse b :=
    drazinInverse_kInv_sq_drazinInverse hb hc hk
  have hb_k_pi : drazinInverse b * kInv * kInv * drazinSpectralIdempotent b = 0 := by
    have hb_idem : drazinInverse b * (drazinInverse b * b) = drazinInverse b := by
      rw [← (commute_drazinInverse b).eq, ← mul_assoc, drazinInverse_mul_self]
    have hc_pi : (drazinInverse c * c) * drazinSpectralIdempotent c = 0 := by
      rw [← (commute_drazinInverse c).eq, mul_assoc, drazinInverse_mul_drazinSpectralIdempotent,
        mul_zero]
    calc drazinInverse b * kInv * kInv * drazinSpectralIdempotent b
        = drazinInverse b * (drazinInverse b * b) * kInv *
            (kInv * drazinSpectralIdempotent b) := by rw [hb_idem]; simp only [mul_assoc]
      _ = drazinInverse b * ((drazinInverse b * b) * kInv) *
            (drazinSpectralIdempotent c * kInv) := by rw [← hpi_swap]; simp only [mul_assoc]
      _ = drazinInverse b * (kInv * (drazinInverse c * c)) *
            (drazinSpectralIdempotent c * kInv) := by rw [kInv_mul_idemp_comm hb hc hk]
      _ = drazinInverse b * kInv * ((drazinInverse c * c) *
            drazinSpectralIdempotent c) * kInv := by simp only [mul_assoc]
      _ = 0 := by rw [hc_pi, mul_zero, zero_mul]
  rw [← hsum, ht1, hdelta_pi', add_zero, hd_eq, hc_eq]
  simp only [← twoByTwo_one, twoByTwo_add, twoByTwo_sub, twoByTwo_mul, zero_mul, mul_zero,
    add_zero, zero_add, sub_zero, one_mul, mul_one]
  rw [twoByTwo_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · calc _ = -kInv * drazinSpectralIdempotent b * d * kInv *
          (drazinInverse c * kInv * kInv * drazinInverse b) * kInv := by noncomm_ring
      _ = _ := by rw [hsq_k]; noncomm_ring
  · calc _ = -kInv * drazinSpectralIdempotent b * d * kInv * drazinInverse c * kInv *
          kInv * (drazinInverse b * kInv * kInv * drazinSpectralIdempotent b) * d * kInv *
            drazinInverse c * kInv +
          (kInv * drazinInverse c * kInv + kInv * drazinSpectralIdempotent b * d * kInv *
            (drazinInverse c * kInv * kInv * drazinInverse b) * kInv * d * kInv *
            drazinInverse c * kInv) := by noncomm_ring
      _ = _ := by rw [hb_k_pi, hsq_k]; noncomm_ring
  · calc _ = kInv * (drazinInverse b * kInv * kInv * drazinSpectralIdempotent b) * d * kInv *
          drazinInverse c * kInv -
          kInv * drazinInverse b * kInv * d * kInv * drazinInverse c * kInv := by noncomm_ring
      _ = _ := by rw [hb_k_pi]; noncomm_ring

end AntiTriangularGroupInverse

section IdempotentAbsorptionAndStarRing

variable {R : Type*} [Ring R]

private lemma idem_comm_k_rels {b c : R} (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hbc : drazinInverse b * b * (drazinInverse c * c) = drazinInverse b * b)
    (hcb : drazinInverse c * c * (drazinInverse b * b) = drazinInverse c * c) :
    let k := drazinInverse b * b + drazinInverse c * c - 1
    IsUnit k ∧ Ring.inverse k = k ∧
      k * drazinInverse c * k = drazinInverse b * b * drazinInverse c ∧
      k * drazinInverse b * k = drazinInverse c * c * drazinInverse b ∧
      drazinInverse c * k = drazinInverse c ∧
      drazinInverse b * k = drazinInverse b ∧
      drazinSpectralIdempotent c * k = -drazinSpectralIdempotent b ∧
      k * drazinSpectralIdempotent b = -drazinSpectralIdempotent b := by
  set k := drazinInverse b * b + drazinInverse c * c - 1
  have hp : (drazinInverse b * b) * (drazinInverse b * b) = drazinInverse b * b :=
    (hb.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left).eq
  have hq : (drazinInverse c * c) * (drazinInverse c * c) = drazinInverse c * c :=
    (hc.isSemigroupInverse_drazinInverse.isInnerInverse_left.isIdempotentElem_mul_left).eq
  have hk_sq : k * k = 1 := by
    calc (drazinInverse b * b + drazinInverse c * c - 1) *
            (drazinInverse b * b + drazinInverse c * c - 1)
        = (drazinInverse b * b) * (drazinInverse b * b) +
            (drazinInverse b * b) * (drazinInverse c * c) - drazinInverse b * b +
            (drazinInverse c * c) * (drazinInverse b * b) +
            (drazinInverse c * c) * (drazinInverse c * c) - drazinInverse c * c -
            drazinInverse b * b - drazinInverse c * c + 1 := by noncomm_ring
      _ = 1 := by rw [hp, hq, hbc, hcb]; noncomm_ring
  have hk : IsUnit k := ⟨⟨k, k, hk_sq, hk_sq⟩, rfl⟩
  have hkInv : Ring.inverse k = k := by
    calc Ring.inverse k = Ring.inverse k * (k * k) := by rw [hk_sq, mul_one]
      _ = k := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hk, one_mul]
  have hc_self : drazinInverse c * (drazinInverse c * c) = drazinInverse c := by
    rw [← (commute_drazinInverse c).eq, ← mul_assoc, drazinInverse_mul_self]
  have hb_self : drazinInverse b * (drazinInverse b * b) = drazinInverse b := by
    rw [← (commute_drazinInverse b).eq, ← mul_assoc, drazinInverse_mul_self]
  have hck : drazinInverse c * k = drazinInverse c := by
    calc drazinInverse c * k
        = drazinInverse c * (drazinInverse c * c) * (drazinInverse b * b) +
            drazinInverse c * (drazinInverse c * c) - drazinInverse c := by
          simp only [k, mul_sub, mul_add, mul_one, hc_self]
      _ = drazinInverse c := by rw [mul_assoc, hcb, hc_self]; noncomm_ring
  have hbk : drazinInverse b * k = drazinInverse b := by
    calc drazinInverse b * k
        = drazinInverse b * (drazinInverse b * b) +
            drazinInverse b * (drazinInverse b * b) * (drazinInverse c * c) -
            drazinInverse b := by
          simp only [k, mul_sub, mul_add, mul_one, hb_self]
      _ = drazinInverse b := by rw [mul_assoc, hbc, hb_self]; noncomm_ring
  have hkc : k * drazinInverse c = drazinInverse b * b * drazinInverse c :=
    k_mul_drazinInverse_left
  have hkb : k * drazinInverse b = drazinInverse c * c * drazinInverse b := by
    simpa only [k, add_comm (drazinInverse b * b)] using k_mul_drazinInverse_left (b := c) (c := b)
  have hcpi : drazinSpectralIdempotent c * k = -drazinSpectralIdempotent b := by
    rw [Ring.drazinSpectralIdempotent_eq_one_sub_mul_left,
      Ring.drazinSpectralIdempotent_eq_one_sub_mul_left]
    calc (1 - drazinInverse c * c) * (drazinInverse b * b + drazinInverse c * c - 1)
        = drazinInverse b * b + drazinInverse c * c - 1 -
            drazinInverse c * c * (drazinInverse b * b) -
            drazinInverse c * c * (drazinInverse c * c) + drazinInverse c * c := by noncomm_ring
      _ = -(1 - drazinInverse b * b) := by rw [hcb, hq]; noncomm_ring
  have hkbpi : k * drazinSpectralIdempotent b = -drazinSpectralIdempotent b := by
    rw [Ring.drazinSpectralIdempotent_eq_one_sub_mul_left]
    calc (drazinInverse b * b + drazinInverse c * c - 1) * (1 - drazinInverse b * b)
        = drazinInverse b * b - drazinInverse b * b * (drazinInverse b * b) +
            drazinInverse c * c - drazinInverse c * c * (drazinInverse b * b) -
            1 + drazinInverse b * b := by noncomm_ring
      _ = -(1 - drazinInverse b * b) := by rw [hp, hcb]; noncomm_ring
  exact ⟨hk, hkInv, by rw [hkc, mul_assoc, hck], by rw [hkb, mul_assoc, hbk],
    hck, hbk, hcpi, hkbpi⟩

/-- If $b^\#, c^\#$ exist with $b^\# b c^\# c = b^\# b$, $c^\# c b^\# b = c^\# c$, and either
$b^\pi d = 0$ or $d c^\pi = 0$, then $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix}$ is group
invertible. -/
theorem isGroupInvertible_antiTriangular_of_idem_comm {b c d : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hbc : drazinInverse b * b * (drazinInverse c * c) = drazinInverse b * b)
    (hcb : drazinInverse c * c * (drazinInverse b * b) = drazinInverse c * c)
    (hcond : drazinSpectralIdempotent b * d = 0 ∨ d * drazinSpectralIdempotent c = 0) :
    IsGroupInvertible (twoByTwo d b c 0) :=
  isGroupInvertible_antiTriangular hb hc (idem_comm_k_rels hb hc hbc hcb).1 hcond

/-- Explicit group inverse formula for $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix}$ when
$b^\#, c^\#$ exist, $b^\# b c^\# c = b^\# b$, $c^\# c b^\# b = c^\# c$, and $b^\pi d = 0$. -/
theorem drazinInverse_antiTriangular_of_idem_comm_of_spectral_mul_eq_zero {b c d : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hbc : drazinInverse b * b * (drazinInverse c * c) = drazinInverse b * b)
    (hcb : drazinInverse c * c * (drazinInverse b * b) = drazinInverse c * c)
    (hbd : drazinSpectralIdempotent b * d = 0) :
    drazinInverse (twoByTwo d b c 0) =
      twoByTwo
        (drazinInverse b * b * drazinInverse c * drazinInverse b * d * drazinSpectralIdempotent b)
        (drazinInverse b * b * drazinInverse c)
        (drazinInverse c * c * drazinInverse b * (1 - d * drazinInverse b * b * drazinInverse c *
          drazinInverse b * d * drazinSpectralIdempotent b))
        (-drazinInverse c * c * drazinInverse b * d * drazinInverse b * b * drazinInverse c) := by
  obtain ⟨hk, hkInv, hkck, hkbk, hck, hbk, hcpi, _⟩ := idem_comm_k_rels hb hc hbc hcb
  rw [drazinInverse_antiTriangular_of_spectral_mul_eq_zero hb hc hk hbd, hkInv]
  set k := drazinInverse b * b + drazinInverse c * c - 1
  have h1 : k * drazinInverse c * k * drazinInverse b * k =
      drazinInverse b * b * drazinInverse c * drazinInverse b := by
    calc (k * drazinInverse c * k) * drazinInverse b * k
        = (drazinInverse b * b * drazinInverse c) * (drazinInverse b * k) := by
          rw [hkck]; simp only [mul_assoc]
      _ = drazinInverse b * b * drazinInverse c * drazinInverse b := by rw [hbk]
  have h2 : -k * drazinInverse c * k * drazinInverse b * k * d *
      drazinSpectralIdempotent c * k =
      drazinInverse b * b * drazinInverse c * drazinInverse b * d * drazinSpectralIdempotent b := by
    calc -k * drazinInverse c * k * drazinInverse b * k * d *
            drazinSpectralIdempotent c * k
        = -(k * drazinInverse c * k * drazinInverse b * k) * d *
            (drazinSpectralIdempotent c * k) := by noncomm_ring
      _ = -(drazinInverse b * b * drazinInverse c * drazinInverse b) * d *
            (-drazinSpectralIdempotent b) := by rw [h1, hcpi]
      _ = drazinInverse b * b * drazinInverse c * drazinInverse b * d *
            drazinSpectralIdempotent b := by noncomm_ring
  simp only [twoByTwo_inj]
  refine ⟨h2, hkck, ?_, ?_⟩
  · have hsub : 1 + d * k * drazinInverse c * k * drazinInverse b * k * d *
        drazinSpectralIdempotent c * k =
        1 - d * drazinInverse b * b * drazinInverse c * drazinInverse b * d *
          drazinSpectralIdempotent b := by
      calc 1 + d * k * drazinInverse c * k * drazinInverse b * k * d *
              drazinSpectralIdempotent c * k
          = 1 + d * (k * drazinInverse c * k * drazinInverse b * k) * d *
              (drazinSpectralIdempotent c * k) := by noncomm_ring
        _ = 1 + d * (drazinInverse b * b * drazinInverse c * drazinInverse b) * d *
              (-drazinSpectralIdempotent b) := by rw [h1, hcpi]
        _ = 1 - d * drazinInverse b * b * drazinInverse c * drazinInverse b * d *
              drazinSpectralIdempotent b := by noncomm_ring
    rw [hkbk, hsub]
  · calc -k * drazinInverse b * k * d * k * drazinInverse c * k
        = -(k * drazinInverse b * k) * d * (k * drazinInverse c * k) := by noncomm_ring
      _ = -(drazinInverse c * c * drazinInverse b) * d *
            (drazinInverse b * b * drazinInverse c) := by rw [hkbk, hkck]
      _ = -drazinInverse c * c * drazinInverse b * d * drazinInverse b * b * drazinInverse c := by
          noncomm_ring

/-- Explicit group inverse formula for $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix}$ when
$b^\#, c^\#$ exist, $b^\# b c^\# c = b^\# b$, $c^\# c b^\# b = c^\# c$, and $d c^\pi = 0$. -/
theorem drazinInverse_antiTriangular_of_idem_comm_of_mul_spectral_eq_zero {b c d : R}
    (hb : IsGroupInvertible b) (hc : IsGroupInvertible c)
    (hbc : drazinInverse b * b * (drazinInverse c * c) = drazinInverse b * b)
    (hcb : drazinInverse c * c * (drazinInverse b * b) = drazinInverse c * c)
    (hdc : d * drazinSpectralIdempotent c = 0) :
    drazinInverse (twoByTwo d b c 0) =
      twoByTwo
        (drazinSpectralIdempotent b * d * drazinInverse b * b * drazinInverse c * drazinInverse b)
        ((1 - drazinSpectralIdempotent b * d * drazinInverse b * b * drazinInverse c *
          drazinInverse b * d) * drazinInverse b * b * drazinInverse c)
        (drazinInverse c * c * drazinInverse b)
        (-drazinInverse c * c * drazinInverse b * d * drazinInverse b * b * drazinInverse c) := by
  obtain ⟨hk, hkInv, hkck, hkbk, _, hbk, _, hkbpi⟩ := idem_comm_k_rels hb hc hbc hcb
  rw [drazinInverse_antiTriangular_of_mul_spectral_eq_zero hb hc hk hdc, hkInv]
  set k := drazinInverse b * b + drazinInverse c * c - 1
  have h1 : k * drazinInverse c * k * drazinInverse b * k =
      drazinInverse b * b * drazinInverse c * drazinInverse b := by
    calc (k * drazinInverse c * k) * drazinInverse b * k
        = (drazinInverse b * b * drazinInverse c) * (drazinInverse b * k) := by
          rw [hkck]; simp only [mul_assoc]
      _ = drazinInverse b * b * drazinInverse c * drazinInverse b := by rw [hbk]
  have hprod : -k * drazinSpectralIdempotent b * d * k * drazinInverse c * k *
      drazinInverse b * k =
      drazinSpectralIdempotent b * d * drazinInverse b * b * drazinInverse c * drazinInverse b := by
    calc -k * drazinSpectralIdempotent b * d * k * drazinInverse c * k *
            drazinInverse b * k
        = -(k * drazinSpectralIdempotent b) * d *
            (k * drazinInverse c * k * drazinInverse b * k) := by noncomm_ring
      _ = -(-drazinSpectralIdempotent b) * d *
            (drazinInverse b * b * drazinInverse c * drazinInverse b) := by rw [hkbpi, h1]
      _ = drazinSpectralIdempotent b * d * drazinInverse b * b * drazinInverse c *
            drazinInverse b := by noncomm_ring
  simp only [twoByTwo_inj]
  refine ⟨hprod, ?_, hkbk, ?_⟩
  · have hsub : 1 + k * drazinSpectralIdempotent b * d * k * drazinInverse c * k *
        drazinInverse b * k * d =
        1 - drazinSpectralIdempotent b * d * drazinInverse b * b * drazinInverse c *
          drazinInverse b * d := by
      calc 1 + k * drazinSpectralIdempotent b * d * k * drazinInverse c * k *
              drazinInverse b * k * d
          = 1 + (k * drazinSpectralIdempotent b) * d *
              (k * drazinInverse c * k * drazinInverse b * k) * d := by noncomm_ring
        _ = 1 + (-drazinSpectralIdempotent b) * d *
              (drazinInverse b * b * drazinInverse c * drazinInverse b) * d := by rw [hkbpi, h1]
        _ = 1 - drazinSpectralIdempotent b * d * drazinInverse b * b * drazinInverse c *
              drazinInverse b * d := by noncomm_ring
    calc (1 + k * drazinSpectralIdempotent b * d * k * drazinInverse c * k *
            drazinInverse b * k * d) * k * drazinInverse c * k
        = (1 + k * drazinSpectralIdempotent b * d * k * drazinInverse c * k *
            drazinInverse b * k * d) * (k * drazinInverse c * k) := by simp only [mul_assoc]
      _ = (1 - drazinSpectralIdempotent b * d * drazinInverse b * b * drazinInverse c *
            drazinInverse b * d) * drazinInverse b * b * drazinInverse c := by
          rw [hsub, hkck]; simp only [mul_assoc]
  · calc -k * drazinInverse b * k * d * k * drazinInverse c * k
        = -(k * drazinInverse b * k) * d * (k * drazinInverse c * k) := by noncomm_ring
      _ = -(drazinInverse c * c * drazinInverse b) * d *
            (drazinInverse b * b * drazinInverse c) := by rw [hkbk, hkck]
      _ = -drazinInverse c * c * drazinInverse b * d * drazinInverse b * b * drazinInverse c := by
          noncomm_ring

section StarRingCorollaries

variable [StarRing R]

/-- Group-inverse existence for $\begin{bmatrix} p p^* & p \\ p & 0 \end{bmatrix}$ in a
`$*$-ring` for any idempotent $p$ (generalized without unused $p \neq 0$). -/
theorem isGroupInvertible_antiTriangular_mul_star {p : R} (hp : IsIdempotentElem p) :
    IsGroupInvertible (twoByTwo (p * star p) p p 0) := by
  have hpi : drazinSpectralIdempotent p * (p * star p) = 0 := by
    rw [drazinSpectralIdempotent_def, hp.drazinInverse_eq_self, hp.eq]
    calc (1 - p) * (p * star p) = (p - p * p) * star p := by noncomm_ring
      _ = 0 := by rw [hp.eq, sub_self, zero_mul]
  have hpp : drazinInverse p * p * (drazinInverse p * p) = drazinInverse p * p := by
    rw [hp.drazinInverse_eq_self]; simp only [hp.eq]
  exact isGroupInvertible_antiTriangular_of_idem_comm hp.isGroupInvertible hp.isGroupInvertible
    hpp hpp (Or.inl hpi)

/-- In a unital `$*$-ring`, for any idempotent $p$,
$\begin{bmatrix} p p^* & p \\ p & 0 \end{bmatrix}^\# =
\begin{bmatrix} p p^* (1 - p) & p \\ p - (p p^*)^2 (1 - p) & -p p^* p \end{bmatrix}$. -/
theorem drazinInverse_antiTriangular_mul_star {p : R} (hp : IsIdempotentElem p) :
    drazinInverse (twoByTwo (p * star p) p p 0) =
      twoByTwo (p * star p * (1 - p)) p (p - (p * star p) ^ 2 * (1 - p)) (-p * star p * p) := by
  have hpi : drazinSpectralIdempotent p * (p * star p) = 0 := by
    rw [drazinSpectralIdempotent_def, hp.drazinInverse_eq_self, hp.eq]
    calc (1 - p) * (p * star p) = (p - p * p) * star p := by noncomm_ring
      _ = 0 := by rw [hp.eq, sub_self, zero_mul]
  have hpp : drazinInverse p * p * (drazinInverse p * p) = drazinInverse p * p := by
    rw [hp.drazinInverse_eq_self]; simp only [hp.eq]
  rw [drazinInverse_antiTriangular_of_idem_comm_of_spectral_mul_eq_zero hp.isGroupInvertible
    hp.isGroupInvertible hpp hpp hpi, hp.drazinInverse_eq_self,
    hp.drazinSpectralIdempotent_eq_one_sub]
  simp only [twoByTwo_inj]
  have h1 : p * p = p := hp.eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc p * p * p * p * (p * star p) * (1 - p) = (p * p * p * p * p) * star p * (1 - p) := by
          noncomm_ring
      _ = p * star p * (1 - p) := by simp only [h1]
  · simp only [h1]
  · calc p * p * p * (1 - (p * star p) * p * p * p * p * (p * star p) * (1 - p))
        = (p * p * p) - ((p * p * p * p) * star p) * ((p * p * p * p * p) * star p) *
            (1 - p) := by noncomm_ring
      _ = p - (p * star p) ^ 2 * (1 - p) := by simp only [h1, sq]
  · calc -p * p * p * (p * star p) * p * p * p = -(p * p * p * p) * star p * (p * p * p) := by
          noncomm_ring
      _ = -p * star p * p := by simp only [h1]

/-- Group-inverse existence for $\begin{bmatrix} p^* p & p \\ p & 0 \end{bmatrix}$ in a
`$*$-ring` for any idempotent $p$ (generalized without unused $p \neq 0$). -/
theorem isGroupInvertible_antiTriangular_star_mul {p : R} (hp : IsIdempotentElem p) :
    IsGroupInvertible (twoByTwo (star p * p) p p 0) := by
  have hpi : (star p * p) * drazinSpectralIdempotent p = 0 := by
    rw [hp.drazinSpectralIdempotent_eq_one_sub]
    calc (star p * p) * (1 - p) = star p * (p - p * p) := by noncomm_ring
      _ = 0 := by rw [hp.eq, sub_self, mul_zero]
  have hpp : drazinInverse p * p * (drazinInverse p * p) = drazinInverse p * p := by
    rw [hp.drazinInverse_eq_self]; simp only [hp.eq]
  exact isGroupInvertible_antiTriangular_of_idem_comm hp.isGroupInvertible hp.isGroupInvertible
    hpp hpp (Or.inr hpi)

/-- In a unital `$*$-ring`, for any idempotent $p$,
$\begin{bmatrix} p^* p & p \\ p & 0 \end{bmatrix}^\# =
\begin{bmatrix} (1 - p) p^* p & p - (1 - p) (p^* p)^2 \\ p & -p p^* p \end{bmatrix}$. -/
theorem drazinInverse_antiTriangular_star_mul {p : R} (hp : IsIdempotentElem p) :
    drazinInverse (twoByTwo (star p * p) p p 0) =
      twoByTwo ((1 - p) * star p * p) (p - (1 - p) * (star p * p) ^ 2) p (-p * star p * p) := by
  have hpi : (star p * p) * drazinSpectralIdempotent p = 0 := by
    rw [hp.drazinSpectralIdempotent_eq_one_sub]
    calc (star p * p) * (1 - p) = star p * (p - p * p) := by noncomm_ring
      _ = 0 := by rw [hp.eq, sub_self, mul_zero]
  have hpp : drazinInverse p * p * (drazinInverse p * p) = drazinInverse p * p := by
    rw [hp.drazinInverse_eq_self]; simp only [hp.eq]
  rw [drazinInverse_antiTriangular_of_idem_comm_of_mul_spectral_eq_zero hp.isGroupInvertible
    hp.isGroupInvertible hpp hpp hpi, hp.drazinInverse_eq_self,
    hp.drazinSpectralIdempotent_eq_one_sub]
  simp only [twoByTwo_inj]
  have h1 : p * p = p := hp.eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (1 - p) * (star p * p) * p * p * p * p = (1 - p) * star p * (p * p * p * p * p) := by
          noncomm_ring
      _ = (1 - p) * star p * p := by simp only [h1]
  · calc (1 - (1 - p) * (star p * p) * p * p * p * p * (star p * p)) * p * p * p
        = p * p * p - (1 - p) * (star p * (p * p * p * p * p)) * (star p * (p * p * p * p)) := by
          noncomm_ring
      _ = p - (1 - p) * (star p * p) ^ 2 := by simp only [h1, sq]; noncomm_ring
  · simp only [h1]
  · calc -p * p * p * (star p * p) * p * p * p = -(p * p * p) * star p * (p * p * p * p) := by
          noncomm_ring
      _ = -p * star p * p := by simp only [h1]

end StarRingCorollaries

end IdempotentAbsorptionAndStarRing

section CounterexampleAndWitnesses

/-- Counterexample showing the inner $k^{-1}$ factor in the $(1, 2)$ block entry when
$d c^\pi = 0$ is necessary: in $M_2(\mathbb{Z})$, with idempotents
$b = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ and
$c = \begin{bmatrix} -1 & 1 \\ -2 & 2 \end{bmatrix}$, $k = b^\# b + c^\# c - 1$ is a unit and
$d = \begin{bmatrix} 0 & 0 \\ -1 & 1 \end{bmatrix}$ satisfies $d c^\pi = 0$, yet the block
formula without $k^{-1}$ between $b^\#$ and $d$ fails $M X = X M$ and hence is not an
index-$1$ Drazin inverse of $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix}$. -/
theorem not_isDrazinInverseOf_antiTriangular_unrepaired :
    let b : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 0 0 0
    let c : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo (-1) 1 (-2) 2
    let d : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 0 0 (-1) 1
    let kInv := Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
    let xPrinted : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℤ) :=
      twoByTwo
        (-kInv * drazinSpectralIdempotent b * d * kInv * drazinInverse c * kInv *
          drazinInverse b * kInv)
        ((1 + kInv * drazinSpectralIdempotent b * d * kInv * drazinInverse c * kInv *
          drazinInverse b * d) * kInv * drazinInverse c * kInv)
        (kInv * drazinInverse b * kInv)
        (-kInv * drazinInverse b * kInv * d * kInv * drazinInverse c * kInv)
    IsGroupInvertible b ∧ IsGroupInvertible c ∧
      IsUnit (drazinInverse b * b + drazinInverse c * c - 1) ∧
      d * drazinSpectralIdempotent c = 0 ∧
      ¬ IsDrazinInverseOf (twoByTwo d b c 0) xPrinted 1 := by
  set b : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 0 0 0
  set c : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo (-1) 1 (-2) 2
  set d : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 0 0 (-1) 1
  have hb_idem : IsIdempotentElem b := by
    rw [IsIdempotentElem]; simp only [b, twoByTwo_mul, twoByTwo_inj]; norm_num
  have hc_idem : IsIdempotentElem c := by
    rw [IsIdempotentElem]; simp only [c, twoByTwo_mul, twoByTwo_inj]; norm_num
  have hb : IsGroupInvertible b := hb_idem.isGroupInvertible
  have hc : IsGroupInvertible c := hc_idem.isGroupInvertible
  have hbInv : drazinInverse b = b := hb_idem.drazinInverse_eq_self
  have hcInv : drazinInverse c = c := hc_idem.drazinInverse_eq_self
  have hbPi : drazinSpectralIdempotent b = twoByTwo (0 : ℤ) 0 0 1 := by
    rw [drazinSpectralIdempotent_def, hbInv, hb_idem.eq]
    simp only [b, ← twoByTwo_one, twoByTwo_sub]; norm_num
  have hcPi : drazinSpectralIdempotent c = twoByTwo (2 : ℤ) (-1) 2 (-1) := by
    rw [drazinSpectralIdempotent_def, hcInv, hc_idem.eq]
    simp only [c, ← twoByTwo_one, twoByTwo_sub]; norm_num
  have hk_eq : drazinInverse b * b + drazinInverse c * c - 1 = twoByTwo (-1 : ℤ) 1 (-2) 1 := by
    rw [hbInv, hcInv, hb_idem.eq, hc_idem.eq]
    simp only [b, c, ← twoByTwo_one, twoByTwo_add, twoByTwo_sub]; norm_num
  have hk : IsUnit (drazinInverse b * b + drazinInverse c * c - 1) := by
    rw [hk_eq]
    have h1 : twoByTwo (-1 : ℤ) 1 (-2) 1 * twoByTwo 1 (-1) 2 (-1) = 1 := by
      simp only [← twoByTwo_one, twoByTwo_mul, twoByTwo_inj]; norm_num
    have h2 : twoByTwo 1 (-1) 2 (-1) * twoByTwo (-1 : ℤ) 1 (-2) 1 = 1 := by
      simp only [← twoByTwo_one, twoByTwo_mul, twoByTwo_inj]; norm_num
    exact ⟨⟨twoByTwo (-1 : ℤ) 1 (-2) 1, twoByTwo 1 (-1) 2 (-1), h1, h2⟩, rfl⟩
  have hkInv : Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1) =
      twoByTwo 1 (-1) 2 (-1) := by
    have h1 : (drazinInverse b * b + drazinInverse c * c - 1) * twoByTwo 1 (-1) 2 (-1) = 1 := by
      rw [hk_eq]; simp only [← twoByTwo_one, twoByTwo_mul, twoByTwo_inj]; norm_num
    calc Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1)
        = Ring.inverse (drazinInverse b * b + drazinInverse c * c - 1) *
            ((drazinInverse b * b + drazinInverse c * c - 1) * twoByTwo 1 (-1) 2 (-1)) := by
          rw [h1, mul_one]
      _ = twoByTwo 1 (-1) 2 (-1) := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hk, one_mul]
  have hdc : d * drazinSpectralIdempotent c = 0 := by
    rw [hcPi]; simp only [d, ← twoByTwo_zero, twoByTwo_mul, twoByTwo_inj]; norm_num
  refine ⟨hb, hc, hk, hdc, ?_⟩
  intro hx
  have hcomm := hx.commute.eq
  have h00 := congrFun₂ hcomm 0 0
  simp only [twoByTwo_mul, twoByTwo_apply_zero_zero, zero_mul, add_zero] at h00
  rw [hkInv, hbInv, hcInv, hbPi] at h00
  have h00_00 := congrFun₂ h00 0 0
  simp only [b, c, d, ← twoByTwo_one, twoByTwo_mul, twoByTwo_add, twoByTwo_neg,
    twoByTwo_apply_zero_zero] at h00_00
  norm_num at h00_00

/-- Non-degenerate intended-domain witness in $M_2(\mathbb{Z})$ with non-commuting $b, c, d$,
$b^\# b c^\# c = b^\# b$, $c^\# c b^\# b = c^\# c$, $b^\# b \neq c^\# c$, and $b^\pi d = 0$,
yielding group invertibility of $\begin{bmatrix} d & b \\ c & 0 \end{bmatrix}$. -/
theorem intWitnessAntiTriangular :
    let b : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 0 1 0
    let c : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 0 0 0
    let d : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 4 1 4
    IsGroupInvertible b ∧ IsGroupInvertible c ∧
      drazinInverse b * b * (drazinInverse c * c) = drazinInverse b * b ∧
      drazinInverse c * c * (drazinInverse b * b) = drazinInverse c * c ∧
      drazinSpectralIdempotent b * d = 0 ∧
      IsGroupInvertible (twoByTwo d b c 0) := by
  set b : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 0 1 0
  set c : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 0 0 0
  set d : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 4 1 4
  have hb_idem : IsIdempotentElem b := by
    rw [IsIdempotentElem]; simp only [b, twoByTwo_mul, twoByTwo_inj]; norm_num
  have hc_idem : IsIdempotentElem c := by
    rw [IsIdempotentElem]; simp only [c, twoByTwo_mul, twoByTwo_inj]; norm_num
  have hb : IsGroupInvertible b := hb_idem.isGroupInvertible
  have hc : IsGroupInvertible c := hc_idem.isGroupInvertible
  have hbc : drazinInverse b * b * (drazinInverse c * c) = drazinInverse b * b := by
    rw [hb_idem.drazinInverse_eq_self, hc_idem.drazinInverse_eq_self, hb_idem.eq, hc_idem.eq]
    simp only [b, c, twoByTwo_mul, twoByTwo_inj]; norm_num
  have hcb : drazinInverse c * c * (drazinInverse b * b) = drazinInverse c * c := by
    rw [hb_idem.drazinInverse_eq_self, hc_idem.drazinInverse_eq_self, hb_idem.eq, hc_idem.eq]
    simp only [b, c, twoByTwo_mul, twoByTwo_inj]; norm_num
  have hbd : drazinSpectralIdempotent b * d = 0 := by
    rw [hb_idem.drazinSpectralIdempotent_eq_one_sub]
    simp only [b, d, ← twoByTwo_one, ← twoByTwo_zero, twoByTwo_sub, twoByTwo_mul, twoByTwo_inj]
    norm_num
  exact ⟨hb, hc, hbc, hcb, hbd,
    isGroupInvertible_antiTriangular_of_idem_comm hb hc hbc hcb (Or.inl hbd)⟩

/-- Non-degenerate intended-domain witness in $M_2(\mathbb{Z})$ (with matrix transpose
involution) for the non-self-adjoint idempotent
$p = \begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix}$ and group invertibility of the associated
`$*$-ring` anti-triangular block matrices. -/
theorem intWitnessAntiTriangularStar :
    let p : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 1 0 0
    IsIdempotentElem p ∧ p ≠ 0 ∧ p ≠ 1 ∧ star p ≠ p ∧
      IsGroupInvertible (twoByTwo (p * star p) p p 0) ∧
      IsGroupInvertible (twoByTwo (star p * p) p p 0) := by
  set p : Matrix (Fin 2) (Fin 2) ℤ := twoByTwo 1 1 0 0
  have hp : IsIdempotentElem p := by
    rw [IsIdempotentElem]; simp only [p, twoByTwo_mul, twoByTwo_inj]; norm_num
  have hp0 : p ≠ 0 := by
    intro h; have h0 := congrFun₂ h 0 0; simp [p] at h0
  have hp1 : p ≠ 1 := by
    intro h; have h01 := congrFun₂ h 0 1; simp [p] at h01
  have hstar : star p ≠ p := by
    intro h
    have h10 := congrFun₂ h 1 0
    simp [p, Matrix.star_apply] at h10
  exact ⟨hp, hp0, hp1, hstar,
    isGroupInvertible_antiTriangular_mul_star hp,
    isGroupInvertible_antiTriangular_star_mul hp⟩

end CounterexampleAndWitnesses

end Matrix

end Papers.arxiv_1210_1627
