module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav S. Zub, "Orbitron. Part I. Stable
   orbital motion of magnetic dipole in the field of permanent magnets", arXiv:1205.4203 (v1),
   https://arxiv.org/abs/1205.4203. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic
public import Papers.arxiv_1205_4203.PhaseSpace
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orbitron Non-Canonical Poisson Bracket, Jacobi Identity, and Motion Integrals

This module formalizes equations `(2)`, `(26)`, and the Casimir invariants of Section 2 (`Hamilton`,
L201-210) and Section 4.3 (`Stability1`, L515-524) of Stanislav S. Zub, *"Orbitron. Part I. Stable
orbital motion of magnetic dipole in the field of permanent magnets"* (`arXiv:1205.4203v1`).

## Main results
- `orbitronPoissonMatrix`: the $12 \times 12$ Poisson operator matrix $J(u)$ encoding eq. `(2)`.
- `isSkewSymmetric_orbitronPoissonMatrix`, `satisfiesJacobiIdentity_orbitron`, and
  `isPoissonOperatorField_orbitron`: proof that `J` is a valid non-canonical Poisson tensor.
- `casimirOne`, `casimirTwo`, `isCasimirInvariant_casimirOne`, `isCasimirInvariant_casimirTwo`:
  Casimir invariants $C_1 = \frac{1}{2}|\vec{\nu}|^2$ and $C_2 = \vec{\nu} \cdot \vec{n}$.
- `angularMomZ`, `noncanonicalHamiltonianVec_angularMomZ`, `angularMomZ_rotZPhase`: total
  angular momentum $j_3 = x_1 p_2 - x_2 p_1 + n_3$ (`(26)`), its Hamiltonian flow generator `(18)`,
  and its `Circle`-invariance.
-/

namespace Papers.arxiv_1205_4203

public section

open PaperLib
open scoped Matrix

/-- The $12 \times 12$ non-canonical Poisson operator matrix $J(u)$ encoding equations `(2)`:
$\{x_i, p_j\} = \delta_{ij}$, $\{n_i, \nu_j\} = \varepsilon_{ijk} \nu_k$,
$\{n_i, n_j\} = \varepsilon_{ijk} n_k$. -/
@[expose] def orbitronPoissonMatrix (u : Fin 12 → ℝ) : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun a b ↦
    if ha0 : a.1 < 3 then
      if hb1 : 3 ≤ b.1 ∧ b.1 < 6 then
        if a.1 + 3 = b.1 then 1 else 0
      else 0
    else if ha1 : a.1 < 6 then
      if hb0 : b.1 < 3 then
        if b.1 + 3 = a.1 then -1 else 0
      else 0
    else if ha2 : a.1 < 9 then
      if hb3 : 9 ≤ b.1 then
        -(TauCeti.crossProductMatrix ℝ (nuCoord u) ⟨a.1 - 6, by omega⟩ ⟨b.1 - 9, by omega⟩)
      else 0
    else
      if hb2 : 6 ≤ b.1 ∧ b.1 < 9 then
        -(TauCeti.crossProductMatrix ℝ (nuCoord u) ⟨a.1 - 9, by omega⟩ ⟨b.1 - 6, by omega⟩)
      else if hb3 : 9 ≤ b.1 then
        -(TauCeti.crossProductMatrix ℝ (nCoord u) ⟨a.1 - 9, by omega⟩ ⟨b.1 - 9, by omega⟩)
      else 0

theorem orbitronPoissonMatrix_def (u : Fin 12 → ℝ) :
    orbitronPoissonMatrix u =
      Matrix.of fun a b ↦
        if ha0 : a.1 < 3 then
          if hb1 : 3 ≤ b.1 ∧ b.1 < 6 then
            if a.1 + 3 = b.1 then 1 else 0
          else 0
        else if ha1 : a.1 < 6 then
          if hb0 : b.1 < 3 then
            if b.1 + 3 = a.1 then -1 else 0
          else 0
        else if ha2 : a.1 < 9 then
          if hb3 : 9 ≤ b.1 then
            -(TauCeti.crossProductMatrix ℝ (nuCoord u) ⟨a.1 - 6, by omega⟩ ⟨b.1 - 9, by omega⟩)
          else 0
        else
          if hb2 : 6 ≤ b.1 ∧ b.1 < 9 then
            -(TauCeti.crossProductMatrix ℝ (nuCoord u) ⟨a.1 - 9, by omega⟩ ⟨b.1 - 6, by omega⟩)
          else if hb3 : 9 ≤ b.1 then
            -(TauCeti.crossProductMatrix ℝ (nCoord u) ⟨a.1 - 9, by omega⟩ ⟨b.1 - 9, by omega⟩)
          else 0 := rfl

@[simp] theorem orbitronPoissonMatrix_x_p (u : Fin 12 → ℝ) (i j : Fin 3) :
    orbitronPoissonMatrix u (xIdx i) (pIdx j) = if i = j then 1 else 0 := by
  have hi : i.1 < 3 := i.isLt
  have hj : 3 ≤ 3 + j.1 ∧ 3 + j.1 < 6 := ⟨by omega, by omega⟩
  have hcond : (i.1 + 3 = 3 + j.1) ↔ i = j :=
    ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; ring⟩
  simp [orbitronPoissonMatrix, hi, hj, hcond]

@[simp] theorem orbitronPoissonMatrix_p_x (u : Fin 12 → ℝ) (i j : Fin 3) :
    orbitronPoissonMatrix u (pIdx i) (xIdx j) = if i = j then -1 else 0 := by
  have hi0 : ¬ (3 + i.1 < 3) := by omega
  have hi1 : 3 + i.1 < 6 := by omega
  have hj : j.1 < 3 := j.isLt
  have hcond : (j.1 + 3 = 3 + i.1) ↔ i = j :=
    ⟨fun h ↦ Fin.ext (by omega), fun h ↦ by subst h; ring⟩
  simp [orbitronPoissonMatrix, hi0, hi1, hj, hcond]

@[simp] theorem orbitronPoissonMatrix_nu_n (u : Fin 12 → ℝ) (i j : Fin 3) :
    orbitronPoissonMatrix u (nuIdx i) (nIdx j) =
      -(TauCeti.crossProductMatrix ℝ (nuCoord u) i j) := by
  have ha0 : ¬ (6 + i.1 < 3) := by omega
  have ha1 : ¬ (6 + i.1 < 6) := by omega
  have ha2 : 6 + i.1 < 9 := by omega
  have hb3 : 9 ≤ 9 + j.1 := by omega
  simp [orbitronPoissonMatrix, ha0, ha1, ha2, hb3]

@[simp] theorem orbitronPoissonMatrix_n_nu (u : Fin 12 → ℝ) (i j : Fin 3) :
    orbitronPoissonMatrix u (nIdx i) (nuIdx j) =
      -(TauCeti.crossProductMatrix ℝ (nuCoord u) i j) := by
  have ha0 : ¬ (9 + i.1 < 3) := by omega
  have ha1 : ¬ (9 + i.1 < 6) := by omega
  have ha2 : ¬ (9 + i.1 < 9) := by omega
  have hb2 : 6 ≤ 6 + j.1 ∧ 6 + j.1 < 9 := ⟨by omega, by omega⟩
  simp [orbitronPoissonMatrix, ha0, ha1, ha2, hb2]

@[simp] theorem orbitronPoissonMatrix_n_n (u : Fin 12 → ℝ) (i j : Fin 3) :
    orbitronPoissonMatrix u (nIdx i) (nIdx j) =
      -(TauCeti.crossProductMatrix ℝ (nCoord u) i j) := by
  have ha0 : ¬ (9 + i.1 < 3) := by omega
  have ha1 : ¬ (9 + i.1 < 6) := by omega
  have ha2 : ¬ (9 + i.1 < 9) := by omega
  have hb3 : 9 ≤ 9 + j.1 := by omega
  simp [orbitronPoissonMatrix, ha0, ha1, ha2, hb3]

private lemma orbitronPoissonMatrix_zero_blocks (u : Fin 12 → ℝ) (i j : Fin 3) :
    orbitronPoissonMatrix u (xIdx i) (xIdx j) = 0 ∧
    orbitronPoissonMatrix u (xIdx i) (nuIdx j) = 0 ∧
    orbitronPoissonMatrix u (xIdx i) (nIdx j) = 0 ∧
    orbitronPoissonMatrix u (pIdx i) (pIdx j) = 0 ∧
    orbitronPoissonMatrix u (pIdx i) (nuIdx j) = 0 ∧
    orbitronPoissonMatrix u (pIdx i) (nIdx j) = 0 ∧
    orbitronPoissonMatrix u (nuIdx i) (xIdx j) = 0 ∧
    orbitronPoissonMatrix u (nuIdx i) (pIdx j) = 0 ∧
    orbitronPoissonMatrix u (nuIdx i) (nuIdx j) = 0 ∧
    orbitronPoissonMatrix u (nIdx i) (xIdx j) = 0 ∧
    orbitronPoissonMatrix u (nIdx i) (pIdx j) = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hxi := xIdx_val i
  have hpi := pIdx_val i
  have hnui := nuIdx_val i
  have hni := nIdx_val i
  have hxj := xIdx_val j
  have hpj := pIdx_val j
  have hnuj := nuIdx_val j
  have hnj := nIdx_val j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [orbitronPoissonMatrix_def, Matrix.of_apply]
    split_ifs <;> first | rfl | omega

theorem orbitronPoissonMatrix_mulVec_blocks (u w : Fin 12 → ℝ) :
    xCoord (orbitronPoissonMatrix u *ᵥ w) = pCoord w ∧
    pCoord (orbitronPoissonMatrix u *ᵥ w) = -(xCoord w) ∧
    nuCoord (orbitronPoissonMatrix u *ᵥ w) = -(nuCoord u ⨯₃ nCoord w) ∧
    nCoord (orbitronPoissonMatrix u *ᵥ w) =
      -(nuCoord u ⨯₃ nuCoord w) - (nCoord u ⨯₃ nCoord w) := by
  have hzero := orbitronPoissonMatrix_zero_blocks u
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · simp only [xCoord_apply, Matrix.mulVec, dotProduct, sum_fin12_blocks, pCoord_apply]
    simp only [fun j ↦ (hzero i j).1, fun j ↦ (hzero i j).2.1, fun j ↦ (hzero i j).2.2.1,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, orbitronPoissonMatrix_x_p,
      ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · simp only [pCoord_apply, Matrix.mulVec, dotProduct, sum_fin12_blocks, Pi.neg_apply,
      xCoord_apply]
    simp only [fun j ↦ (hzero i j).2.2.2.1, fun j ↦ (hzero i j).2.2.2.2.1,
      fun j ↦ (hzero i j).2.2.2.2.2.1, zero_mul, Finset.sum_const_zero, add_zero,
      orbitronPoissonMatrix_p_x, ite_mul, neg_one_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  · simp only [nuCoord_apply, Matrix.mulVec, dotProduct, sum_fin12_blocks, Pi.neg_apply]
    simp only [fun j ↦ (hzero i j).2.2.2.2.2.2.1, fun j ↦ (hzero i j).2.2.2.2.2.2.2.1,
      fun j ↦ (hzero i j).2.2.2.2.2.2.2.2.1, zero_mul, Finset.sum_const_zero, zero_add,
      orbitronPoissonMatrix_nu_n, neg_mul, Finset.sum_neg_distrib]
    congr 1
    exact congrFun (TauCeti.crossProductMatrix_mulVec (nuCoord u) (nCoord w)) i
  · simp only [nCoord_apply, Matrix.mulVec, dotProduct, sum_fin12_blocks, Pi.sub_apply,
      Pi.neg_apply]
    simp only [fun j ↦ (hzero i j).2.2.2.2.2.2.2.2.2.1, fun j ↦ (hzero i j).2.2.2.2.2.2.2.2.2.2,
      zero_mul, Finset.sum_const_zero, zero_add, orbitronPoissonMatrix_n_nu,
      orbitronPoissonMatrix_n_n, neg_mul, Finset.sum_neg_distrib]
    have h1 := congrFun (TauCeti.crossProductMatrix_mulVec (nuCoord u) (nuCoord w)) i
    have h2 := congrFun (TauCeti.crossProductMatrix_mulVec (nCoord u) (nCoord w)) i
    dsimp [Matrix.mulVec, dotProduct] at h1 h2
    rw [h1, h2]; ring

/-- `orbitronPoissonMatrix` is everywhere skew-symmetric: $J(u)^\top = -J(u)$. -/
theorem isSkewSymmetric_orbitronPoissonMatrix :
    Dynamics.IsSkewSymmetricOperatorField orbitronPoissonMatrix := by
  intro u
  have hskew_nu : ∀ i j : Fin 3,
      TauCeti.crossProductMatrix ℝ (nuCoord u) j i =
        -TauCeti.crossProductMatrix ℝ (nuCoord u) i j := fun i j ↦ by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun (TauCeti.transpose_crossProductMatrix (nuCoord u)) i) j
  have hskew_n : ∀ i j : Fin 3,
      TauCeti.crossProductMatrix ℝ (nCoord u) j i =
        -TauCeti.crossProductMatrix ℝ (nCoord u) i j := fun i j ↦ by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using
      congrFun (congrFun (TauCeti.transpose_crossProductMatrix (nCoord u)) i) j
  have hzero := orbitronPoissonMatrix_zero_blocks u
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  rcases fin12_eq_block_cases a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases fin12_eq_block_cases b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [(hzero i j).1, (hzero j i).1]
  · simp only [orbitronPoissonMatrix_p_x, orbitronPoissonMatrix_x_p, eq_comm]
    split_ifs <;> ring
  · simp [(hzero j i).2.2.2.2.2.2.1, (hzero i j).2.1]
  · simp [(hzero j i).2.2.2.2.2.2.2.2.2.1, (hzero i j).2.2.1]
  · simp only [orbitronPoissonMatrix_x_p, orbitronPoissonMatrix_p_x, eq_comm]
    split_ifs <;> ring
  · simp [(hzero i j).2.2.2.1, (hzero j i).2.2.2.1]
  · simp [(hzero j i).2.2.2.2.2.2.2.1, (hzero i j).2.2.2.2.1]
  · simp [(hzero j i).2.2.2.2.2.2.2.2.2.2, (hzero i j).2.2.2.2.2.1]
  · simp [(hzero j i).2.1, (hzero i j).2.2.2.2.2.2.1]
  · simp [(hzero j i).2.2.2.2.1, (hzero i j).2.2.2.2.2.2.2.1]
  · simp [(hzero i j).2.2.2.2.2.2.2.2.1, (hzero j i).2.2.2.2.2.2.2.2.1]
  · rw [orbitronPoissonMatrix_n_nu, orbitronPoissonMatrix_nu_n, hskew_nu, neg_neg]
  · simp [(hzero j i).2.2.1, (hzero i j).2.2.2.2.2.2.2.2.2.1]
  · simp [(hzero j i).2.2.2.2.2.1, (hzero i j).2.2.2.2.2.2.2.2.2.2]
  · rw [orbitronPoissonMatrix_nu_n, orbitronPoissonMatrix_n_nu, hskew_nu, neg_neg]
  · rw [orbitronPoissonMatrix_n_n, orbitronPoissonMatrix_n_n, hskew_n, neg_neg]

private lemma jacobiator_eq_derivJ_of_skew {m : ℕ}
    (J : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hJ_skew : Dynamics.IsSkewSymmetricOperatorField J)
    (hJ_diff : ∀ i j, Differentiable ℝ (fun y ↦ J y i j))
    {f g h : (Fin m → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h) (x : Fin m → ℝ) :
    Dynamics.jacobiator J f g h x =
      (∑ p, ∑ k, ∑ i, ∑ j,
        J x p k * Dynamics.partialDeriv k (fun y ↦ J y i j) x *
          Dynamics.partialDeriv p f x * Dynamics.partialDeriv i g x *
          Dynamics.partialDeriv j h x) +
      (∑ p, ∑ k, ∑ i, ∑ j,
        J x p k * Dynamics.partialDeriv k (fun y ↦ J y i j) x *
          Dynamics.partialDeriv p g x * Dynamics.partialDeriv i h x *
          Dynamics.partialDeriv j f x) +
      (∑ p, ∑ k, ∑ i, ∑ j,
        J x p k * Dynamics.partialDeriv k (fun y ↦ J y i j) x *
          Dynamics.partialDeriv p h x * Dynamics.partialDeriv i f x *
          Dynamics.partialDeriv j g x) := by
  have hexp : ∀ a b c : (Fin m → ℝ) → ℝ, ContDiff ℝ 2 b → ContDiff ℝ 2 c →
      Dynamics.noncanonicalBracket J a (Dynamics.noncanonicalBracket J b c) x =
        (∑ p, ∑ k, ∑ i, ∑ j,
          J x p k * Dynamics.partialDeriv k (fun y ↦ J y i j) x *
            Dynamics.partialDeriv p a x * Dynamics.partialDeriv i b x *
            Dynamics.partialDeriv j c x) +
        (∑ p, ∑ k, ∑ i, ∑ j,
          J x p k * J x i j * Dynamics.partialDeriv p a x *
            Dynamics.partialDeriv k (Dynamics.partialDeriv i b) x *
            Dynamics.partialDeriv j c x) +
        (∑ p, ∑ k, ∑ i, ∑ j,
          J x p k * J x i j * Dynamics.partialDeriv p a x *
            Dynamics.partialDeriv i b x *
            Dynamics.partialDeriv k (Dynamics.partialDeriv j c) x) := fun a b c hb hc ↦ by
    have hfn : Dynamics.noncanonicalBracket J b c =
        fun y ↦ ∑ i, ∑ j, J y i j * (Dynamics.partialDeriv i b y * Dynamics.partialDeriv j c y) :=
      funext fun y ↦ by
        simp only [Dynamics.noncanonicalBracket_apply, dotProduct, Matrix.mulVec,
          Dynamics.grad_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm : ∀ i j, DifferentiableAt ℝ
        (fun y ↦ J y i j * (Dynamics.partialDeriv i b y * Dynamics.partialDeriv j c y)) x :=
      fun i j ↦ (hJ_diff i j x).fun_mul
        ((Dynamics.differentiableAt_partialDeriv hb.contDiffAt i).fun_mul
          (Dynamics.differentiableAt_partialDeriv hc.contDiffAt j))
    have hpd : ∀ k, Dynamics.partialDeriv k (Dynamics.noncanonicalBracket J b c) x =
        ∑ i, ∑ j, (Dynamics.partialDeriv k (fun y ↦ J y i j) x *
            Dynamics.partialDeriv i b x * Dynamics.partialDeriv j c x +
          J x i j * Dynamics.partialDeriv k (Dynamics.partialDeriv i b) x *
            Dynamics.partialDeriv j c x +
          J x i j * Dynamics.partialDeriv i b x *
            Dynamics.partialDeriv k (Dynamics.partialDeriv j c) x) := fun k ↦ by
      rw [hfn, Dynamics.partialDeriv_finset_sum Finset.univ k fun i _ ↦
        DifferentiableAt.fun_sum fun j _ ↦ hterm i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Dynamics.partialDeriv_finset_sum Finset.univ k fun j _ ↦ hterm i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Dynamics.partialDeriv_mul k (hJ_diff i j x)
          ((Dynamics.differentiableAt_partialDeriv hb.contDiffAt i).fun_mul
            (Dynamics.differentiableAt_partialDeriv hc.contDiffAt j)),
        Dynamics.partialDeriv_mul k (Dynamics.differentiableAt_partialDeriv hb.contDiffAt i)
          (Dynamics.differentiableAt_partialDeriv hc.contDiffAt j)]
      ring
    rw [Dynamics.noncanonicalBracket_apply, dotProduct, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Dynamics.grad_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Dynamics.grad_apply, hpd k]
    simp_rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcancel : ∀ (u v w : (Fin m → ℝ) → ℝ), ContDiffAt ℝ 2 v x →
      (∑ p, ∑ k, ∑ i, ∑ j, J x p k * J x i j * Dynamics.partialDeriv p u x *
          Dynamics.partialDeriv k (Dynamics.partialDeriv i v) x * Dynamics.partialDeriv j w x) +
        (∑ p, ∑ k, ∑ i, ∑ j, J x p k * J x i j * Dynamics.partialDeriv p w x *
          Dynamics.partialDeriv i u x * Dynamics.partialDeriv k (Dynamics.partialDeriv j v) x) =
        0 := fun u v w hv ↦ by
    have hanti : ∀ a b : Fin m, J x b a = -J x a b := fun a b ↦ by
      simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
        congrFun (congrFun (hJ_skew x) a) b
    have hrot : ∀ q : Fin m → Fin m → Fin m → Fin m → ℝ,
        (∑ p, ∑ k, ∑ i, ∑ j, q p k i j) = ∑ i, ∑ j, ∑ k, ∑ p, q p k i j := fun q ↦ by
      calc _ = ∑ p, ∑ i, ∑ k, ∑ j, q p k i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ p, ∑ k, ∑ j, q p k i j := Finset.sum_comm
        _ = ∑ i, ∑ p, ∑ j, ∑ k, q p k i j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ p, ∑ k, q p k i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ k, ∑ p, q p k i j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hrot (fun p k i j ↦ J x p k * J x i j * Dynamics.partialDeriv p w x *
      Dynamics.partialDeriv i u x * Dynamics.partialDeriv k (Dynamics.partialDeriv j v) x)]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun k _ ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hanti i j, Dynamics.partialDeriv_comm hv i k]; ring
  rw [Dynamics.jacobiator_apply, hexp f g h hg hh, hexp g h f hh hf, hexp h f g hf hg]
  have h1 := hcancel f g h hg.contDiffAt
  have h2 := hcancel g h f hh.contDiffAt
  have h3 := hcancel h f g hf.contDiffAt
  linarith

private lemma differentiable_neg_crossProductMatrix
    (L : (Fin 12 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (i j : Fin 3) :
    Differentiable ℝ (fun y ↦ -(TauCeti.crossProductMatrix ℝ (L y) i j)) := by
  have h0 : ∀ m : Fin 3, Differentiable ℝ (fun y ↦ L y m) :=
    fun m ↦ ((ContinuousLinearMap.proj (R := ℝ) m).comp L).differentiable
  have hfin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a ↦ by
    rcases a with ⟨_ | _ | _ | _, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega
  rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
    simp [TauCeti.crossProductMatrix_apply, h0, differentiable_const]

private lemma orbitronPoissonMatrix_entry_diff (a b : Fin 12) :
    Differentiable ℝ (fun y ↦ orbitronPoissonMatrix y a b) := by
  rcases fin12_eq_block_cases a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases fin12_eq_block_cases b with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).1, differentiable_const]
  · simp [orbitronPoissonMatrix_x_p, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.1, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.1, differentiable_const]
  · simp [orbitronPoissonMatrix_p_x, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.2.1, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.2.2.1, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.2.2.2.1, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.2.2.2.2.1, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.2.2.2.2.2.1, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.2.2.2.2.2.2.1, differentiable_const]
  · simp only [orbitronPoissonMatrix_nu_n]
    exact differentiable_neg_crossProductMatrix nuCoord i j
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.2.2.2.2.2.2.2.1, differentiable_const]
  · simp [(orbitronPoissonMatrix_zero_blocks _ i j).2.2.2.2.2.2.2.2.2.2, differentiable_const]
  · simp only [orbitronPoissonMatrix_n_nu]
    exact differentiable_neg_crossProductMatrix nuCoord i j
  · simp only [orbitronPoissonMatrix_n_n]
    exact differentiable_neg_crossProductMatrix nCoord i j

private lemma orbitronPoissonMatrix_derivJ_sum
    (a b c : Fin 12 → ℝ) (u : Fin 12 → ℝ) :
    (∑ p, ∑ k, ∑ i, ∑ j,
      orbitronPoissonMatrix u p k *
        Dynamics.partialDeriv k (fun y ↦ orbitronPoissonMatrix y i j) u * a p * b i * c j) =
      ((nuCoord u ⨯₃ nCoord a) ⬝ᵥ ((nuCoord b ⨯₃ nCoord c) - (nuCoord c ⨯₃ nCoord b))) +
        ((nuCoord u ⨯₃ nuCoord a + nCoord u ⨯₃ nCoord a) ⬝ᵥ (nCoord b ⨯₃ nCoord c)) := by
  have hrow : ∀ k : Fin 12,
      (∑ i, ∑ j, Dynamics.partialDeriv k (fun y ↦ orbitronPoissonMatrix y i j) u * b i * c j) =
        if hk0 : k.1 < 6 then 0
        else if hk1 : k.1 < 9 then
          ((nuCoord b ⨯₃ nCoord c) - (nuCoord c ⨯₃ nCoord b)) ⟨k.1 - 6, by omega⟩
        else (nCoord b ⨯₃ nCoord c) ⟨k.1 - 9, by omega⟩ := fun k ↦ by
    have hfun : (fun y ↦ ∑ i, ∑ j, orbitronPoissonMatrix y i j * b i * c j) =
        fun y ↦
          (xCoord b ⬝ᵥ pCoord c - pCoord b ⬝ᵥ xCoord c) +
          (nuCoord y ⬝ᵥ ((nuCoord b ⨯₃ nCoord c) - (nuCoord c ⨯₃ nCoord b))) +
          (nCoord y ⬝ᵥ (nCoord b ⨯₃ nCoord c)) := funext fun y ↦ by
      have hvec : (∑ i : Fin 12, b i * (orbitronPoissonMatrix y *ᵥ c) i) =
          ∑ i, ∑ j, orbitronPoissonMatrix y i j * b i * c j := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← hvec]
      change b ⬝ᵥ (orbitronPoissonMatrix y *ᵥ c) = _
      have hm := orbitronPoissonMatrix_mulVec_blocks y c
      rw [show (b ⬝ᵥ (orbitronPoissonMatrix y *ᵥ c)) =
          xCoord b ⬝ᵥ xCoord (orbitronPoissonMatrix y *ᵥ c) +
          pCoord b ⬝ᵥ pCoord (orbitronPoissonMatrix y *ᵥ c) +
          nuCoord b ⬝ᵥ nuCoord (orbitronPoissonMatrix y *ᵥ c) +
          nCoord b ⬝ᵥ nCoord (orbitronPoissonMatrix y *ᵥ c) from by
        simp only [dotProduct, sum_fin12_blocks, xCoord_apply, pCoord_apply, nuCoord_apply,
          nCoord_apply]]
      rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
      simp [dotProduct, cross_apply, Fin.sum_univ_three]
      ring
    have hsum_pd : (∑ i, ∑ j,
        Dynamics.partialDeriv k (fun y ↦ orbitronPoissonMatrix y i j) u * b i * c j) =
        Dynamics.partialDeriv k (fun y ↦ ∑ i, ∑ j, orbitronPoissonMatrix y i j * b i * c j) u := by
      have hterm : ∀ i j, DifferentiableAt ℝ (fun y ↦ orbitronPoissonMatrix y i j * b i * c j) u :=
        fun i j ↦ ((orbitronPoissonMatrix_entry_diff i j u).mul_const _).mul_const _
      rw [Dynamics.partialDeriv_finset_sum Finset.univ k fun i _ ↦
        DifferentiableAt.fun_sum fun j _ ↦ hterm i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Dynamics.partialDeriv_finset_sum Finset.univ k fun j _ ↦ hterm i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : (fun y ↦ orbitronPoissonMatrix y i j * b i * c j) =
          fun y ↦ (b i * c j) * orbitronPoissonMatrix y i j := funext fun y ↦ by ring
      rw [h1, Dynamics.partialDeriv_const_mul]
      ring
    rw [hsum_pd, hfun]
    have hderiv_rhs : Dynamics.partialDeriv k
        (fun y ↦ (xCoord b ⬝ᵥ pCoord c - pCoord b ⬝ᵥ xCoord c) +
          (nuCoord y ⬝ᵥ ((nuCoord b ⨯₃ nCoord c) - (nuCoord c ⨯₃ nCoord b))) +
          (nCoord y ⬝ᵥ (nCoord b ⨯₃ nCoord c))) u =
        (if hk0 : k.1 < 6 then 0
        else if hk1 : k.1 < 9 then
          ((nuCoord b ⨯₃ nCoord c) - (nuCoord c ⨯₃ nCoord b)) ⟨k.1 - 6, by omega⟩
        else (nCoord b ⨯₃ nCoord c) ⟨k.1 - 9, by omega⟩) := by
      rw [Dynamics.partialDeriv_add k
          ((differentiableAt_const _).fun_add
            (differentiableAt_dotProduct nuCoord.differentiableAt (differentiableAt_const _)))
          (differentiableAt_dotProduct nCoord.differentiableAt (differentiableAt_const _)),
        Dynamics.partialDeriv_add k (differentiableAt_const _)
          (differentiableAt_dotProduct nuCoord.differentiableAt (differentiableAt_const _)),
        Dynamics.partialDeriv_const, zero_add]
      have hnu_pd : Dynamics.partialDeriv k
          (fun y ↦ nuCoord y ⬝ᵥ ((nuCoord b ⨯₃ nCoord c) - (nuCoord c ⨯₃ nCoord b))) u =
          if hk : 6 ≤ k.1 ∧ k.1 < 9 then
            ((nuCoord b ⨯₃ nCoord c) - (nuCoord c ⨯₃ nCoord b)) ⟨k.1 - 6, by omega⟩
          else 0 := by
        rw [Dynamics.partialDeriv_apply,
          hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt (hasFDerivAt_const _ u)]
        simp only [zero_apply, dotProduct]
        rw [Fin.sum_univ_three]
        rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have hi := i.isLt
          simp only [xIdx_val, show ¬ (6 ≤ i.1 ∧ i.1 < 9) by omega, ↓reduceDIte]
          simp
        · have hi := i.isLt
          simp only [pIdx_val, show ¬ (6 ≤ 3 + i.1 ∧ 3 + i.1 < 9) by omega, ↓reduceDIte]
          simp
        · simp only [nuIdx_val, nuCoord_apply, Pi.single_apply, nuIdx_inj]
          fin_cases i <;> simp
        · simp only [nIdx_val, show ¬ (6 ≤ 9 + i.1 ∧ 9 + i.1 < 9) by omega, ↓reduceDIte]
          simp
      have hn_pd : Dynamics.partialDeriv k (fun y ↦ nCoord y ⬝ᵥ (nCoord b ⨯₃ nCoord c)) u =
          if hk : 9 ≤ k.1 then (nCoord b ⨯₃ nCoord c) ⟨k.1 - 9, by omega⟩ else 0 := by
        rw [Dynamics.partialDeriv_apply,
          hasFDerivAt_dotProduct_apply nCoord.hasFDerivAt (hasFDerivAt_const _ u)]
        simp only [zero_apply, dotProduct]
        rw [Fin.sum_univ_three]
        rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · have hi := i.isLt
          simp only [xIdx_val, show ¬ (9 ≤ i.1) by omega, ↓reduceDIte]
          simp
        · have hi := i.isLt
          simp only [pIdx_val, show ¬ (9 ≤ 3 + i.1) by omega, ↓reduceDIte]
          simp
        · have hi := i.isLt
          simp only [nuIdx_val, show ¬ (9 ≤ 6 + i.1) by omega, ↓reduceDIte]
          simp
        · simp only [nIdx_val, nCoord_apply, Pi.single_apply, nIdx_inj]
          fin_cases i <;> simp
      rw [hnu_pd, hn_pd]
      rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hi := i.isLt
        have hx := xIdx_val i
        split_ifs <;> first | exact add_zero _ | omega
      · have hi := i.isLt
        have hp := pIdx_val i
        split_ifs <;> first | exact add_zero _ | omega
      · have hi := i.isLt
        have hnu := nuIdx_val i
        split_ifs <;> first | exact add_zero _ | omega
      · have hi := i.isLt
        have hn := nIdx_val i
        split_ifs <;> first | exact zero_add _ | omega
    exact hderiv_rhs
  have hinner : (∑ p, ∑ k, ∑ i, ∑ j,
      orbitronPoissonMatrix u p k *
        Dynamics.partialDeriv k (fun y ↦ orbitronPoissonMatrix y i j) u * a p * b i * c j) =
      ∑ k : Fin 12, (-(orbitronPoissonMatrix u *ᵥ a) k) * (∑ i, ∑ j,
        Dynamics.partialDeriv k (fun y ↦ orbitronPoissonMatrix y i j) u * b i * c j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsk : ∀ p, orbitronPoissonMatrix u p k = -(orbitronPoissonMatrix u k p) := fun p ↦ by
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using
        congrFun (congrFun (isSkewSymmetric_orbitronPoissonMatrix u) k) p
    calc (∑ p, ∑ i, ∑ j, orbitronPoissonMatrix u p k *
            Dynamics.partialDeriv k (fun y ↦ orbitronPoissonMatrix y i j) u * a p * b i * c j)
        = ∑ p, (-(orbitronPoissonMatrix u k p * a p)) *
            (∑ i, ∑ j, Dynamics.partialDeriv k (fun y ↦ orbitronPoissonMatrix y i j) u *
              b i * c j) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [hsk p, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (-(∑ p, orbitronPoissonMatrix u k p * a p)) *
            (∑ i, ∑ j, Dynamics.partialDeriv k (fun y ↦ orbitronPoissonMatrix y i j) u *
              b i * c j) := by
          rw [← Finset.sum_mul, Finset.sum_neg_distrib]
      _ = (-(orbitronPoissonMatrix u *ᵥ a) k) * _ := rfl
  rw [hinner]
  simp only [hrow]
  rw [sum_fin12_blocks]
  have hx0 : ∀ i : Fin 3, (xIdx i).1 < 6 := fun i ↦ by simp; omega
  have hp0 : ∀ i : Fin 3, (pIdx i).1 < 6 := fun i ↦ by simp; omega
  have hnu0 : ∀ i : Fin 3, ¬ (nuIdx i).1 < 6 := fun i ↦ by simp
  have hnu1 : ∀ i : Fin 3, (nuIdx i).1 < 9 := fun i ↦ by simp; omega
  have hn0 : ∀ i : Fin 3, ¬ (nIdx i).1 < 6 := fun i ↦ by simp; omega
  have hn1 : ∀ i : Fin 3, ¬ (nIdx i).1 < 9 := fun i ↦ by simp only [nIdx_val]; omega
  have hidx_nu : ∀ i : Fin 3, (⟨(nuIdx i).1 - 6, by simp [nuIdx_val, i.isLt]⟩ : Fin 3) = i :=
    fun i ↦ Fin.ext (by simp [nuIdx_val])
  have hidx_n : ∀ i : Fin 3, (⟨(nIdx i).1 - 9, by simp [nIdx_val, i.isLt]⟩ : Fin 3) = i :=
    fun i ↦ Fin.ext (by simp [nIdx_val])
  have hm := orbitronPoissonMatrix_mulVec_blocks u a
  simp only [hx0, hp0, hnu0, hnu1, hn0, hn1, hidx_nu, hidx_n, ↓reduceDIte, mul_zero,
    Finset.sum_const_zero, zero_add]
  change (∑ i : Fin 3, -nuCoord (orbitronPoissonMatrix u *ᵥ a) i *
      ((nuCoord b ⨯₃ nCoord c) - (nuCoord c ⨯₃ nCoord b)) i) +
      (∑ i : Fin 3, -nCoord (orbitronPoissonMatrix u *ᵥ a) i * (nCoord b ⨯₃ nCoord c) i) = _
  rw [hm.2.2.1, hm.2.2.2]
  simp [dotProduct, cross_apply, Fin.sum_univ_three]
  ring

/-- `orbitronPoissonMatrix` satisfies the Jacobi identity on all $C^2$ observables. -/
theorem satisfiesJacobiIdentity_orbitron :
    Dynamics.SatisfiesJacobiIdentity orbitronPoissonMatrix := by
  intro f g h hf hg hh u
  rw [jacobiator_eq_derivJ_of_skew orbitronPoissonMatrix isSkewSymmetric_orbitronPoissonMatrix
    orbitronPoissonMatrix_entry_diff hf hg hh u]
  simp_rw [← Dynamics.grad_apply f u, ← Dynamics.grad_apply g u, ← Dynamics.grad_apply h u]
  rw [orbitronPoissonMatrix_derivJ_sum
      (Dynamics.grad f u) (Dynamics.grad g u) (Dynamics.grad h u) u,
    orbitronPoissonMatrix_derivJ_sum
      (Dynamics.grad g u) (Dynamics.grad h u) (Dynamics.grad f u) u,
    orbitronPoissonMatrix_derivJ_sum
      (Dynamics.grad h u) (Dynamics.grad f u) (Dynamics.grad g u) u]
  simp [dotProduct, cross_apply, Fin.sum_univ_three]
  ring

/-- `orbitronPoissonMatrix` is a Poisson operator field (eq. `(2)`). -/
theorem isPoissonOperatorField_orbitron :
    Dynamics.IsPoissonOperatorField orbitronPoissonMatrix :=
  ⟨isSkewSymmetric_orbitronPoissonMatrix, satisfiesJacobiIdentity_orbitron⟩

/-- Coordinate Poisson bracket identity $\{u_a, u_b\} = J_{ab}(u)$ on `Fin 12 → ℝ`. -/
theorem noncanonicalBracket_coord (u : Fin 12 → ℝ) (a b : Fin 12) :
    Dynamics.noncanonicalBracket orbitronPoissonMatrix (fun y ↦ y a) (fun y ↦ y b) u =
      orbitronPoissonMatrix u a b := by
  rw [Dynamics.noncanonicalBracket_apply, Dynamics.grad_coord, Dynamics.grad_coord,
    dotProduct_comm, dotProduct_single, mul_one, Matrix.mulVec, dotProduct_single, mul_one]

/-- Equation `(2)` orbital bracket: $\{x_i, p_j\} = \delta_{ij}$. -/
theorem noncanonicalBracket_xCoord_pCoord (u : Fin 12 → ℝ) (i j : Fin 3) :
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ xCoord y i) (fun y ↦ pCoord y j) u = if i = j then 1 else 0 := by
  change Dynamics.noncanonicalBracket orbitronPoissonMatrix
    (fun y ↦ y (xIdx i)) (fun y ↦ y (pIdx j)) u = _
  rw [noncanonicalBracket_coord, orbitronPoissonMatrix_x_p]

/-- Equation `(2)` spin–axis bracket: $\{n_i, \nu_j\} = \varepsilon_{ijk} \nu_k =
(\vec{e}_i \times \vec{e}_j) \cdot \vec{\nu}$. -/
theorem noncanonicalBracket_nCoord_nuCoord (u : Fin 12 → ℝ) (i j : Fin 3) :
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ nCoord y i) (fun y ↦ nuCoord y j) u =
      (Pi.single i 1 ⨯₃ Pi.single j 1) ⬝ᵥ nuCoord u := by
  change Dynamics.noncanonicalBracket orbitronPoissonMatrix
    (fun y ↦ y (nIdx i)) (fun y ↦ y (nuIdx j)) u = _
  rw [noncanonicalBracket_coord, orbitronPoissonMatrix_n_nu]
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.crossProductMatrix_apply, cross_apply, dotProduct, Fin.sum_univ_three]

/-- Equation `(2)` spin–spin bracket: $\{n_i, n_j\} = \varepsilon_{ijk} n_k =
(\vec{e}_i \times \vec{e}_j) \cdot \vec{n}$. -/
theorem noncanonicalBracket_nCoord_nCoord (u : Fin 12 → ℝ) (i j : Fin 3) :
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ nCoord y i) (fun y ↦ nCoord y j) u =
      (Pi.single i 1 ⨯₃ Pi.single j 1) ⬝ᵥ nCoord u := by
  change Dynamics.noncanonicalBracket orbitronPoissonMatrix
    (fun y ↦ y (nIdx i)) (fun y ↦ y (nIdx j)) u = _
  rw [noncanonicalBracket_coord, orbitronPoissonMatrix_n_n]
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.crossProductMatrix_apply, cross_apply, dotProduct, Fin.sum_univ_three]

/-- Equation `(2)`: all other generator Poisson brackets vanish identically. -/
theorem noncanonicalBracket_generators_zero (u : Fin 12 → ℝ) (i j : Fin 3) :
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ xCoord y i) (fun y ↦ xCoord y j) u = 0 ∧
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ xCoord y i) (fun y ↦ nuCoord y j) u = 0 ∧
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ xCoord y i) (fun y ↦ nCoord y j) u = 0 ∧
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ pCoord y i) (fun y ↦ pCoord y j) u = 0 ∧
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ pCoord y i) (fun y ↦ nuCoord y j) u = 0 ∧
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ pCoord y i) (fun y ↦ nCoord y j) u = 0 ∧
    Dynamics.noncanonicalBracket orbitronPoissonMatrix
      (fun y ↦ nuCoord y i) (fun y ↦ nuCoord y j) u = 0 := by
  have hz := orbitronPoissonMatrix_zero_blocks u i j
  simp only [xCoord_apply, pCoord_apply, nuCoord_apply, nCoord_apply, noncanonicalBracket_coord]
  exact ⟨hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.1,
    hz.2.2.2.2.2.2.2.2.1⟩

/-- First Casimir invariant $C_1(z) = \frac{1}{2}|\vec{\nu}|^2$
(Section 2, L209; normalized `(26)`). -/
@[expose] noncomputable def casimirOne (u : Fin 12 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (nuCoord u ⬝ᵥ nuCoord u)
theorem casimirOne_def (u : Fin 12 → ℝ) :
    casimirOne u = (1 / 2 : ℝ) * (nuCoord u ⬝ᵥ nuCoord u) := rfl

/-- Second Casimir invariant $C_2(z) = \vec{\nu} \cdot \vec{n}$
(Section 2, L209; normalized `(26)`). -/
@[expose] def casimirTwo (u : Fin 12 → ℝ) : ℝ := nuCoord u ⬝ᵥ nCoord u
theorem casimirTwo_def (u : Fin 12 → ℝ) : casimirTwo u = nuCoord u ⬝ᵥ nCoord u := rfl

theorem contDiff_casimirOne (n : WithTop ℕ∞) : ContDiff ℝ n casimirOne :=
  contDiff_const.mul (contDiff_dotProduct nuCoord.contDiff nuCoord.contDiff)

theorem contDiff_casimirTwo (n : WithTop ℕ∞) : ContDiff ℝ n casimirTwo :=
  contDiff_dotProduct nuCoord.contDiff nCoord.contDiff

theorem grad_casimirOne (u : Fin 12 → ℝ) :
    Dynamics.grad casimirOne u = mkCoord12 0 0 (nuCoord u) 0 := by
  have hdiff : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ nuCoord y ⬝ᵥ nuCoord y) u :=
    differentiableAt_dotProduct nuCoord.differentiableAt nuCoord.differentiableAt
  have hfun : casimirOne = fun y : Fin 12 → ℝ ↦ (1 / 2 : ℝ) * (nuCoord y ⬝ᵥ nuCoord y) :=
    funext casimirOne_def
  ext k
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hfun,
    fderiv_const_mul hdiff, smul_apply, smul_eq_mul,
    hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt nuCoord.hasFDerivAt]
  rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [dotProduct]
  · simp [dotProduct]
  · simp only [mkCoord12_apply_nu, dotProduct, Fin.sum_univ_three, nuCoord_apply,
      Pi.single_apply, nuIdx_inj]
    fin_cases i <;> simp <;> ring
  · simp [dotProduct]

theorem grad_casimirTwo (u : Fin 12 → ℝ) :
    Dynamics.grad casimirTwo u = mkCoord12 0 0 (nCoord u) (nuCoord u) := by
  have hfun : casimirTwo = fun y : Fin 12 → ℝ ↦ nuCoord y ⬝ᵥ nCoord y :=
    funext casimirTwo_def
  have hne : ∀ a b : Fin 3, nIdx a ≠ nuIdx b := fun a b ↦ (nuIdx_ne_nIdx b a).symm
  ext k
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hfun,
    hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt nCoord.hasFDerivAt]
  rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [dotProduct]
  · simp [dotProduct]
  · simp only [mkCoord12_apply_nu, dotProduct, Fin.sum_univ_three, nuCoord_apply, nCoord_apply,
      Pi.single_apply, nuIdx_inj, hne]
    fin_cases i <;> simp
  · simp only [mkCoord12_apply_n, dotProduct, Fin.sum_univ_three, nuCoord_apply, nCoord_apply,
      Pi.single_apply, nIdx_inj, nuIdx_ne_nIdx]
    fin_cases i <;> simp

theorem isKernelField_grad_casimirOne :
    Dynamics.IsKernelField orbitronPoissonMatrix (Dynamics.grad casimirOne) := fun u ↦ by
  have hm := orbitronPoissonMatrix_mulVec_blocks u (Dynamics.grad casimirOne u)
  rw [grad_casimirOne] at hm ⊢
  simp only [xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12, nCoord_mkCoord12,
    LinearMap.map_zero, cross_self, neg_zero] at hm
  rw [← mkCoord12_eta (orbitronPoissonMatrix u *ᵥ mkCoord12 0 0 (nuCoord u) 0),
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, sub_self, ← mkCoord12_eta 0]
  rfl

theorem isKernelField_grad_casimirTwo :
    Dynamics.IsKernelField orbitronPoissonMatrix (Dynamics.grad casimirTwo) := fun u ↦ by
  have hm := orbitronPoissonMatrix_mulVec_blocks u (Dynamics.grad casimirTwo u)
  rw [grad_casimirTwo] at hm ⊢
  simp only [xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12, nCoord_mkCoord12,
    cross_self, neg_zero] at hm
  have hcancel : -(nuCoord u ⨯₃ nCoord u) - (nCoord u ⨯₃ nuCoord u) = 0 := by
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  rw [← mkCoord12_eta (orbitronPoissonMatrix u *ᵥ mkCoord12 0 0 (nCoord u) (nuCoord u)),
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hcancel, ← mkCoord12_eta 0]
  rfl

/-- `casimirOne` is a Casimir invariant of `orbitronPoissonMatrix`. -/
theorem isCasimirInvariant_casimirOne :
    Dynamics.IsCasimirInvariant orbitronPoissonMatrix casimirOne :=
  isSkewSymmetric_orbitronPoissonMatrix.isCasimirInvariant_of_grad_isKernelField
    isKernelField_grad_casimirOne

/-- Section 2 (L209): $\vec{\nu}^2 = \vec{\nu} \cdot \vec{\nu}$ is a Casimir invariant of
`orbitronPoissonMatrix`. -/
theorem isCasimirInvariant_nuNormSq :
    Dynamics.IsCasimirInvariant orbitronPoissonMatrix (fun u ↦ nuCoord u ⬝ᵥ nuCoord u) := by
  intro H u
  have heq : (fun u : Fin 12 → ℝ ↦ nuCoord u ⬝ᵥ nuCoord u) = fun u ↦ 2 * casimirOne u := by
    ext y; simp [casimirOne_def]
  rw [heq, Dynamics.noncanonicalBracket_apply, Dynamics.grad_const_smul, smul_dotProduct,
    smul_eq_mul, ← Dynamics.noncanonicalBracket_apply, isCasimirInvariant_casimirOne H u, mul_zero]

theorem casimirOne_rotZPhase (g : Circle) (z : PhaseSpace) :
    casimirOne (EuclideanSpace.equiv (Fin 12) ℝ (rotZPhase g z)) =
      casimirOne (EuclideanSpace.equiv (Fin 12) ℝ z) := by
  change (1 / 2 : ℝ) * (nuVec (rotZPhase g z) ⬝ᵥ nuVec (rotZPhase g z)) =
    (1 / 2 : ℝ) * (nuVec z ⬝ᵥ nuVec z)
  rw [nuVec_rotZPhase, rotZ_dotProduct]

/-- `casimirTwo` is a Casimir invariant of `orbitronPoissonMatrix`. -/
theorem isCasimirInvariant_casimirTwo :
    Dynamics.IsCasimirInvariant orbitronPoissonMatrix casimirTwo :=
  isSkewSymmetric_orbitronPoissonMatrix.isCasimirInvariant_of_grad_isKernelField
    isKernelField_grad_casimirTwo

theorem casimirTwo_rotZPhase (g : Circle) (z : PhaseSpace) :
    casimirTwo (EuclideanSpace.equiv (Fin 12) ℝ (rotZPhase g z)) =
      casimirTwo (EuclideanSpace.equiv (Fin 12) ℝ z) := by
  change nuVec (rotZPhase g z) ⬝ᵥ nVec (rotZPhase g z) = nuVec z ⬝ᵥ nVec z
  rw [nuVec_rotZPhase, nVec_rotZPhase, rotZ_dotProduct]

/-- Conserved vertical angular momentum $j_3 = x_1 p_2 - x_2 p_1 + n_3$ (eq. `(26)`). -/
@[expose] def angularMomZ (u : Fin 12 → ℝ) : ℝ :=
  xCoord u 0 * pCoord u 1 - xCoord u 1 * pCoord u 0 + nCoord u 2
theorem angularMomZ_def (u : Fin 12 → ℝ) :
    angularMomZ u = xCoord u 0 * pCoord u 1 - xCoord u 1 * pCoord u 0 + nCoord u 2 := rfl

theorem contDiff_angularMomZ (n : WithTop ℕ∞) : ContDiff ℝ n angularMomZ :=
  (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp xCoord).contDiff.mul
      (((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp pCoord).contDiff)).sub
    ((((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp xCoord).contDiff).mul
      (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp pCoord).contDiff))
    |>.add (((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp nCoord).contDiff)

theorem noncanonicalHamiltonianVec_angularMomZ (u : Fin 12 → ℝ) :
    Dynamics.noncanonicalHamiltonianVec orbitronPoissonMatrix angularMomZ u = infGenEz12 u := by
  have hgrad : Dynamics.grad angularMomZ u =
      mkCoord12 ![pCoord u 1, -pCoord u 0, 0] ![-xCoord u 1, xCoord u 0, 0] 0 e3 := by
    have hx0 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ xCoord y 0)
        (ContinuousLinearMap.proj 0 |>.comp xCoord) u :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) |>.comp xCoord).hasFDerivAt
    have hx1 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ xCoord y 1)
        (ContinuousLinearMap.proj 1 |>.comp xCoord) u :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) |>.comp xCoord).hasFDerivAt
    have hp0 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ pCoord y 0)
        (ContinuousLinearMap.proj 0 |>.comp pCoord) u :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3) |>.comp pCoord).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ pCoord y 1)
        (ContinuousLinearMap.proj 1 |>.comp pCoord) u :=
      (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3) |>.comp pCoord).hasFDerivAt
    have hn2 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ nCoord y 2)
        (ContinuousLinearMap.proj 2 |>.comp nCoord) u :=
      (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3) |>.comp nCoord).hasFDerivAt
    have hfd := ((hx0.fun_mul hp1).fun_sub (hx1.fun_mul hp0)).fun_add hn2
    have hfun : angularMomZ =
        fun y ↦ xCoord y 0 * pCoord y 1 - xCoord y 1 * pCoord y 0 + nCoord y 2 :=
      funext angularMomZ_def
    have hpx : ∀ a b : Fin 3, pIdx a ≠ xIdx b := fun a b ↦ (xIdx_ne_pIdx b a).symm
    have hnx : ∀ a b : Fin 3, nIdx a ≠ xIdx b := fun a b ↦ (xIdx_ne_nIdx b a).symm
    have hnp : ∀ a b : Fin 3, nIdx a ≠ pIdx b := fun a b ↦ (pIdx_ne_nIdx b a).symm
    ext k
    rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hfun, hfd.fderiv]
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, xCoord_apply, pCoord_apply, nCoord_apply,
        mkCoord12_apply_x, Pi.single_apply, xIdx_inj, hpx, hnx, smul_eq_mul]
      fin_cases i <;> simp
    · simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, xCoord_apply, pCoord_apply, nCoord_apply,
        mkCoord12_apply_p, Pi.single_apply, pIdx_inj, xIdx_ne_pIdx, hnp, smul_eq_mul]
      fin_cases i <;> simp
    · simp
    · simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, xCoord_apply, pCoord_apply, nCoord_apply,
        mkCoord12_apply_n, Pi.single_apply, nIdx_inj, xIdx_ne_nIdx, pIdx_ne_nIdx, smul_eq_mul]
      fin_cases i <;> simp
  have hm := orbitronPoissonMatrix_mulVec_blocks u (Dynamics.grad angularMomZ u)
  rw [hgrad] at hm
  rw [Dynamics.noncanonicalHamiltonianVec_def, hgrad]
  simp only [xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12, nCoord_mkCoord12,
    LinearMap.map_zero, neg_zero] at hm
  rw [← mkCoord12_eta
      (orbitronPoissonMatrix u *ᵥ
        mkCoord12 ![pCoord u 1, -pCoord u 0, 0] ![-xCoord u 1, xCoord u 0, 0] 0 e3),
    hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, infGenEz12_def]
  congr 1 <;> ext i <;> fin_cases i <;> simp [cross_apply, e3_apply]

theorem angularMomZ_rotZPhase (g : Circle) (z : PhaseSpace) :
    angularMomZ (EuclideanSpace.equiv (Fin 12) ℝ (rotZPhase g z)) =
      angularMomZ (EuclideanSpace.equiv (Fin 12) ℝ z) := by
  have h1 : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using g.normSq_coe
  change xVec (rotZPhase g z) 0 * pVec (rotZPhase g z) 1 -
      xVec (rotZPhase g z) 1 * pVec (rotZPhase g z) 0 + nVec (rotZPhase g z) 2 =
    xVec z 0 * pVec z 1 - xVec z 1 * pVec z 0 + nVec z 2
  simp only [xVec_rotZPhase, pVec_rotZPhase, nVec_rotZPhase,
    rotZ_apply_zero, rotZ_apply_one, rotZ_apply_two]
  calc ((g : ℂ).re * xVec z 0 - (g : ℂ).im * xVec z 1) *
          ((g : ℂ).im * pVec z 0 + (g : ℂ).re * pVec z 1) -
        ((g : ℂ).im * xVec z 0 + (g : ℂ).re * xVec z 1) *
          ((g : ℂ).re * pVec z 0 - (g : ℂ).im * pVec z 1) + nVec z 2
      = ((g : ℂ).re ^ 2 + (g : ℂ).im ^ 2) *
          (xVec z 0 * pVec z 1 - xVec z 1 * pVec z 0) + nVec z 2 := by ring
    _ = xVec z 0 * pVec z 1 - xVec z 1 * pVec z 0 + nVec z 2 := by rw [h1, one_mul]

end

end Papers.arxiv_1205_4203
