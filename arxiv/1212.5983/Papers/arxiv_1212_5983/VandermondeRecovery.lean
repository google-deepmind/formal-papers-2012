module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Song, Zhihui Li, "An ideal multi-secret
   sharing scheme based on minimal privileged coalitions", arXiv:1212.5983v1,
   https://arxiv.org/abs/1212.5983v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1212_5983.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Vieta
import Papers.arxiv_1212_5983.PrivilegedCoalitions

/-!
# Generalized Vandermonde Identity, Lemma 2 of Spiez et al., and Cramer Recovery

Formalizes the algebraic machinery of Section 4 (`main.tex:348-373`) of Yun Song and Zhihui Li,
*"An ideal multi-secret sharing scheme based on minimal privileged coalitions"* (`arXiv:1212.5983`).

## Main results

- `Papers.arxiv_1212_5983.genVandermondeDet_skip`: the Schur / generalized Vandermonde identity
  `V_{(0, ..., ĵ, ..., n)}(z) = V(z) · τ_{n - j}(z)` over any commutative ring (`main.tex:349-350`,
  `367-370`).
- `Papers.arxiv_1212_5983.esymm_zero_iff_concat_remove_esymm_zero`: Lemma 2 of Spiez et al. [20]
  (equation `(1')`, `main.tex:356-358`): `τ_ω(L) = 0` for all `ω ∈ {r - j, ..., t - 1 - j}` iff
  `τ_{t - 1 - j}(L ‖ û_m) = 0` for all `m`.
- `Papers.arxiv_1212_5983.cramer_coeff_recovery` and
  `Papers.arxiv_1212_5983.cramer_coeff_recovery_split`: Cramer's rule explicit formula for
  coefficient `a_j` (equation `(2')`, `main.tex:365-371`).
- `Papers.arxiv_1212_5983.cramer_privileged_recovery`: when `L` is a `(t, j)`-privileged
  coalition, the second sum in `(2')` vanishes by `(1')`, yielding an explicit closed-form
  reconstruction of `a_j` from `L`'s shares alone (`main.tex:372`).
-/

public section

namespace Papers.arxiv_1212_5983

open Polynomial

/-! ### Generalized Vandermonde Determinant with One Omitted Exponent -/

section GenVandermondeSkip

variable {F : Type*} [CommRing F]

/-- Over any commutative ring `F`, the generalized Vandermonde determinant obtained by omitting
exponent `j` from `(0, 1, ..., n)` equals `V(z) · τ_{n - j}(z)` (`main.tex:349-350, 367-370`). -/
theorem genVandermondeDet_skip {n : ℕ} (z : Fin n → F) (j : Fin (n + 1)) :
    genVandermondeDet (fun ν : Fin n ↦ (j.succAbove ν : ℕ)) z =
      (Matrix.vandermonde z).det * trackEsymm z (n - (j : ℕ)) := by
  let v : Fin (n + 1) → F[X] := Fin.snoc (fun i : Fin n ↦ C (z i)) X
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) F[X] := Matrix.vandermonde v
  -- Way 1: compute `M.det` via `Matrix.det_vandermonde`.
  have hWay1 : M.det = C (Matrix.vandermonde z).det * ∏ i : Fin n, (X - C (z i)) := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, map_prod]
    rw [Fin.prod_univ_castSucc]
    have hlast : ∏ k ∈ Finset.Ioi (Fin.last n), (v k - v (Fin.last n)) = 1 := by
      have hempty : Finset.Ioi (Fin.last n) = ∅ := by
        ext k
        simp [Fin.le_last k]
      rw [hempty, Finset.prod_empty]
    rw [hlast, mul_one]
    have hsplit : ∀ i : Fin n,
        ∏ k ∈ Finset.Ioi i.castSucc, (v k - v i.castSucc) =
          (∏ k ∈ Finset.Ioi i, (C (z k) - C (z i))) * (X - C (z i)) := by
      intro i
      have hIoi : Finset.Ioi i.castSucc =
          insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
        ext k
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        cases k using Fin.lastCases with
        | last =>
          simp [Fin.castSucc_lt_last]
        | cast m =>
          simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, false_or]
          constructor
          · intro hm
            exact ⟨m, hm, rfl⟩
          · rintro ⟨a, ha, hEq⟩
            exact (Fin.castSucc_injective n hEq) ▸ ha
      have hnotmem : Fin.last n ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
        simp
      rw [hIoi, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp [v]
      · simp [v]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp
  -- Way 2: expand `M.det` along the last row `Fin.last n`.
  have hWay2 : M.det = ∑ k : Fin (n + 1),
      (-1 : F[X]) ^ (n + (k : ℕ)) * X ^ (k : ℕ) *
        C (genVandermondeDet (fun ν : Fin n ↦ (k.succAbove ν : ℕ)) z) := by
    rw [Matrix.det_succ_row M (Fin.last n)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hval : ((Fin.last n : Fin (n + 1)) : ℕ) = n := Fin.val_last n
    have hentry : M (Fin.last n) k = X ^ (k : ℕ) := by
      simp [M, v, Matrix.vandermonde_apply]
    have hsub : M.submatrix (Fin.last n).succAbove k.succAbove =
        C.mapMatrix (genVandermonde (fun ν : Fin n ↦ (k.succAbove ν : ℕ)) z) := by
      ext μ ν
      simp [M, v, Matrix.vandermonde_apply, Fin.succAbove_last]
    rw [hval, hentry, hsub, ← RingHom.map_det, ← genVandermondeDet_eq_det]
  -- Compare the coefficient of `X^j` in Way 1 and Way 2.
  have hcoeff1 : M.det.coeff (j : ℕ) =
      (Matrix.vandermonde z).det * ((-1 : F) ^ (n - (j : ℕ)) * trackEsymm z (n - (j : ℕ))) := by
    rw [hWay1, Polynomial.coeff_C_mul]
    congr 1
    have hprod : (∏ i : Fin n, (X - C (z i))) =
        (((Finset.univ : Finset (Fin n)).val.map z).map fun a ↦ X - C a).prod := by
      simp [Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [hprod]
    have hcard : ((Finset.univ : Finset (Fin n)).val.map z).card = n := by simp
    have hjle : (j : ℕ) ≤ ((Finset.univ : Finset (Fin n)).val.map z).card := by
      rw [hcard]; exact Nat.le_of_lt_succ j.2
    simpa only [hcard, trackEsymm_eq_esymm] using
      Multiset.prod_X_sub_C_coeff ((Finset.univ : Finset (Fin n)).val.map z) hjle
  have hcoeff2 : M.det.coeff (j : ℕ) =
      (-1 : F) ^ (n + (j : ℕ)) *
        genVandermondeDet (fun ν : Fin n ↦ (j.succAbove ν : ℕ)) z := by
    rw [hWay2, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single j]
    · have hsign : (-1 : F[X]) ^ (n + (j : ℕ)) = C ((-1 : F) ^ (n + (j : ℕ))) := by
        rw [map_pow, map_neg, map_one]
      rw [hsign, mul_assoc, mul_comm (X ^ (j : ℕ)), ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro k _ hne
      have hsign : (-1 : F[X]) ^ (n + (k : ℕ)) = C ((-1 : F) ^ (n + (k : ℕ))) := by
        rw [map_pow, map_neg, map_one]
      rw [hsign, mul_assoc, mul_comm (X ^ (k : ℕ)), ← mul_assoc, ← map_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne' : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hne (Fin.ext h.symm)
      simp [hne']
    · intro habs
      exact absurd (Finset.mem_univ j) habs
  have hEq : (-1 : F) ^ (n + (j : ℕ)) *
      genVandermondeDet (fun ν : Fin n ↦ (j.succAbove ν : ℕ)) z =
      (-1 : F) ^ (n - (j : ℕ)) * ((Matrix.vandermonde z).det * trackEsymm z (n - (j : ℕ))) := by
    rw [← hcoeff2, hcoeff1]
    ring
  have hmul := congrArg ((-1 : F) ^ (n + (j : ℕ)) * ·) hEq
  have hsq1 : (-1 : F) ^ (n + (j : ℕ)) * (-1 : F) ^ (n + (j : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsq2 : (-1 : F) ^ (n + (j : ℕ)) * (-1 : F) ^ (n - (j : ℕ)) = 1 := by
    rw [← pow_add]
    have h2n : (n + (j : ℕ)) + (n - (j : ℕ)) = 2 * n := by
      have hjle : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.2
      omega
    rw [h2n, pow_mul]
    norm_num
  calc
    genVandermondeDet (fun ν : Fin n ↦ (j.succAbove ν : ℕ)) z
        = ((-1 : F) ^ (n + (j : ℕ)) * (-1 : F) ^ (n + (j : ℕ))) *
            genVandermondeDet (fun ν : Fin n ↦ (j.succAbove ν : ℕ)) z := by rw [hsq1, one_mul]
    _ = (-1 : F) ^ (n + (j : ℕ)) *
          ((-1 : F) ^ (n + (j : ℕ)) *
            genVandermondeDet (fun ν : Fin n ↦ (j.succAbove ν : ℕ)) z) := by rw [mul_assoc]
    _ = (-1 : F) ^ (n + (j : ℕ)) *
          ((-1 : F) ^ (n - (j : ℕ)) *
            ((Matrix.vandermonde z).det * trackEsymm z (n - (j : ℕ)))) := hmul
    _ = ((-1 : F) ^ (n + (j : ℕ)) * (-1 : F) ^ (n - (j : ℕ))) *
          ((Matrix.vandermonde z).det * trackEsymm z (n - (j : ℕ))) := by rw [← mul_assoc]
    _ = (Matrix.vandermonde z).det * trackEsymm z (n - (j : ℕ)) := by rw [hsq2, one_mul]

end GenVandermondeSkip

/-! ### Lemma 2 of Spiez et al. [20] (Equation `(1')`) -/

section Lemma2Spiez

variable {F : Type*} [Field F]

private theorem trackEsymm_append_eq_coeff_mul {r m : ℕ} (L : Fin r → F) (v : Fin m → F)
    {d : ℕ} (hd : d ≤ r + m) :
    trackEsymm (Fin.append L v) (r + m - d) =
      ((∏ i : Fin r, (X + C (L i))) * (∏ k : Fin m, (X + C (v k)))).coeff d := by
  have hprod : (∏ i : Fin r, (X + C (L i))) * (∏ k : Fin m, (X + C (v k))) =
      ∏ i : Fin (r + m), (X + C (Fin.append L v i)) := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [Fin.append_right]
  rw [hprod]
  have hm : (∏ i : Fin (r + m), (X + C (Fin.append L v i))) =
      (((Finset.univ : Finset (Fin (r + m))).val.map (Fin.append L v)).map
        fun a ↦ X + C a).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hm]
  have hcard : ((Finset.univ : Finset (Fin (r + m))).val.map (Fin.append L v)).card = r + m := by
    simp
  have hd' : d ≤ ((Finset.univ : Finset (Fin (r + m))).val.map (Fin.append L v)).card := by
    rwa [hcard]
  simpa only [hcard, trackEsymm_eq_esymm] using
    (Multiset.prod_X_add_C_coeff
      ((Finset.univ : Finset (Fin (r + m))).val.map (Fin.append L v)) hd').symm

private theorem coeff_prod_X_add_C_fin {r : ℕ} (L : Fin r → F) {d : ℕ} (hd : d ≤ r) :
    (∏ i : Fin r, (X + C (L i))).coeff d = trackEsymm L (r - d) := by
  have hm : (∏ i : Fin r, (X + C (L i))) =
      (((Finset.univ : Finset (Fin r)).val.map L).map fun a ↦ X + C a).prod := by
    simp [Finset.prod_eq_multiset_prod, Function.comp_def]
  rw [hm]
  have hcard : ((Finset.univ : Finset (Fin r)).val.map L).card = r := by simp
  have hd' : d ≤ ((Finset.univ : Finset (Fin r)).val.map L).card := by rwa [hcard]
  simpa only [hcard, trackEsymm_eq_esymm] using
    Multiset.prod_X_add_C_coeff ((Finset.univ : Finset (Fin r)).val.map L) hd'

/-- **Lemma 2 of Spiez et al. [20] / Equation `(1')`** (`main.tex:356-358`):
For `t = r + (s + 1)`, `0 < j < r + s`, `j < r`, `L : Fin r → F`, and any injective track
`u : Fin (s + 1) → F`, we have `τ_ω(L) = 0` for all `ω ∈ {r - j, ..., r + s - j}` if and only if
`τ_{r + s - j}(L ‖ û_m) = 0` for every `m : Fin (s + 1)`. -/
theorem esymm_zero_iff_concat_remove_esymm_zero {r s : ℕ} {j : Fin (r + (s + 1))}
    (hjr : (j : ℕ) < r) (L : Fin r → F) {u : Fin (s + 1) → F} (hu : IsTrack u) :
    (∀ ω ∈ Finset.Icc (r - (j : ℕ)) (r + s - (j : ℕ)), trackEsymm L ω = 0) ↔
      ∀ m : Fin (s + 1),
        trackEsymm (Fin.append L (u ∘ m.succAbove)) (r + s - (j : ℕ)) = 0 := by
  classical
  set P : F[X] := ∏ i : Fin r, (X + C (L i))
  let Q : Fin (s + 1) → F[X] := fun m ↦ ∏ k : Fin s, (X + C (u (m.succAbove k)))
  have hjle : (j : ℕ) ≤ r + s := by omega
  have hQ_coeff : ∀ m : Fin (s + 1),
      trackEsymm (Fin.append L (u ∘ m.succAbove)) (r + s - (j : ℕ)) = (P * Q m).coeff (j : ℕ) :=
    fun m ↦ trackEsymm_append_eq_coeff_mul L (u ∘ m.succAbove) hjle
  have hQ_deg : ∀ m : Fin (s + 1), (Q m).degree ≤ s := by
    intro m
    have hmon : (Q m).Monic := by
      dsimp only [Q]
      exact Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_add_C _
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero]
    have hnat : (Q m).natDegree = s := by
      dsimp only [Q]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun k _ ↦ Polynomial.monic_X_add_C _)]
      simp
    simp [hnat]
  constructor
  · intro hesymm m
    rw [hQ_coeff m, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx2 : s < x.2
    · have hq0 : (Q m).coeff x.2 = 0 := by
        refine Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt (hQ_deg m) ?_)
        exact_mod_cast hx2
      simp [hq0]
    · push Not at hx2
      have hx1_le : x.1 ≤ r := by omega
      rw [coeff_prod_X_add_C_fin L hx1_le]
      have hmem : r - x.1 ∈ Finset.Icc (r - (j : ℕ)) (r + s - (j : ℕ)) := by
        rw [Finset.mem_Icc]
        omega
      simp [hesymm (r - x.1) hmem]
  · intro hconcat ω hω
    rw [Finset.mem_Icc] at hω
    by_cases hωr : r < ω
    · exact trackEsymm_eq_zero_of_gt L hωr
    · push Not at hωr
      set k := ω - (r - (j : ℕ))
      have hk_lt : k < s + 1 := by omega
      have hk_le_j : k ≤ (j : ℕ) := by omega
      -- Express `X^k` as a linear combination of the `Q m` via Lagrange interpolation at `-u`.
      let negU : Fin (s + 1) → F := fun i ↦ -u i
      have hnegU_inj : Set.InjOn negU (Finset.univ : Finset (Fin (s + 1))) := by
        intro a _ b _ hEq
        exact hu.injective (neg_injective hEq)
      have hXk_deg : (X ^ k : F[X]).degree < (Finset.univ : Finset (Fin (s + 1))).card := by
        rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hk_lt
      have hInterp := Lagrange.eq_interpolate (v := negU) (s := Finset.univ) hnegU_inj hXk_deg
      -- Each `Lagrange.basis univ negU m` is a scalar multiple of `Q m`.
      have hbasis_eq : ∀ m : Fin (s + 1),
          Lagrange.basis Finset.univ negU m =
            C (Lagrange.nodalWeight Finset.univ negU m) * Q m := by
        intro m
        rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ m),
          ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ m), Lagrange.nodal_eq]
        congr 1
        dsimp only [Q]
        have herase : (Finset.univ : Finset (Fin (s + 1))).erase m =
            (Finset.univ : Finset (Fin s)).map m.succAboveEmb := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
            Fin.succAboveEmb_apply, true_and]
          exact ⟨fun hne ↦ Fin.exists_succAbove_eq hne,
            fun ⟨a, ha⟩ ↦ ha ▸ m.succAbove_ne a⟩
        rw [herase, Finset.prod_map]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp [negU, sub_neg_eq_add]
      -- Multiply by `P` and extract the `j`-th coefficient.
      have hPXk_zero : (P * X ^ k).coeff (j : ℕ) = 0 := by
        rw [hInterp, Lagrange.interpolate_apply, Finset.mul_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [hbasis_eq m]
        have hmul :
            P * (C (eval (negU m) (X ^ k)) *
                (C (Lagrange.nodalWeight Finset.univ negU m) * Q m)) =
              C (eval (negU m) (X ^ k) * Lagrange.nodalWeight Finset.univ negU m) *
                (P * Q m) := by
          rw [map_mul]
          ring
        have hm0 : (P * Q m).coeff (j : ℕ) = 0 := by
          rw [← hQ_coeff m]
          exact hconcat m
        rw [hmul, Polynomial.coeff_C_mul, hm0, mul_zero]
      rw [mul_comm P (X ^ k), Polynomial.coeff_X_pow_mul'] at hPXk_zero
      simp only [hk_le_j, ↓reduceIte] at hPXk_zero
      have hd_le : (j : ℕ) - k ≤ r := by omega
      rw [coeff_prod_X_add_C_fin L hd_le] at hPXk_zero
      have hsub : r - ((j : ℕ) - k) = ω := by omega
      rwa [hsub] at hPXk_zero

end Lemma2Spiez

/-! ### Cramer's Rule Explicit Recovery Formula (Equation `(2')`) -/

section CramerRecovery

variable {F : Type*} [Field F]

/-- **Equation `(2')` (general form)** (`main.tex:365-371`): for any track `x : Fin (n + 1) → F`
over a field `F`, any coefficient vector `a : Fin (n + 1) → F`, and shares
`y = (Matrix.vandermonde x).mulVec a`, Cramer's rule gives
`a j = V(x)⁻¹ · ∑ k, (-1)^{k + j} · V(x̂_k) · τ_{n - j}(x̂_k) · y_k`. -/
theorem cramer_coeff_recovery {n : ℕ} {x : Fin (n + 1) → F} (hx : IsTrack x)
    (a : Fin (n + 1) → F) (j : Fin (n + 1)) :
    a j = (Matrix.vandermonde x).det⁻¹ *
      ∑ k : Fin (n + 1),
        (-1 : F) ^ ((k : ℕ) + (j : ℕ)) *
          (Matrix.vandermonde (x ∘ k.succAbove)).det *
          trackEsymm (x ∘ k.succAbove) (n - (j : ℕ)) *
          ((Matrix.vandermonde x).mulVec a k) := by
  set V := Matrix.vandermonde x
  set y := V.mulVec a
  have hdet_ne : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx.injective
  -- Step 1: `V.det * a j = (V.updateCol j y).det` via Cramer's rule.
  have hcramer : V.det * a j = (V.updateCol j y).det := by
    have hmul : V.mulVec (V.cramer y - V.det • a) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_cramer, Matrix.mulVec_smul, sub_self]
    have hzero : V.cramer y - V.det • a = 0 := by
      by_contra hne
      exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hmul⟩)
    have hEq : V.cramer y = V.det • a := sub_eq_zero.mp hzero
    have hj := congrFun hEq j
    simpa only [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] using hj.symm
  -- Step 2: expand `(V.updateCol j y).det` along column `j` and apply `genVandermondeDet_skip`.
  have hexpand : (V.updateCol j y).det =
      ∑ k : Fin (n + 1),
        (-1 : F) ^ ((k : ℕ) + (j : ℕ)) *
          (Matrix.vandermonde (x ∘ k.succAbove)).det *
          trackEsymm (x ∘ k.succAbove) (n - (j : ℕ)) * y k := by
    rw [Matrix.det_succ_column (V.updateCol j y) j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hentry : (V.updateCol j y) k j = y k := by simp
    have hminor : ((V.updateCol j y).submatrix k.succAbove j.succAbove) =
        genVandermonde (fun ν : Fin n ↦ (j.succAbove ν : ℕ)) (x ∘ k.succAbove) := by
      ext μ ν
      have hne : j.succAbove ν ≠ j := j.succAbove_ne ν
      simp [V, hne, Matrix.vandermonde_apply]
    rw [hentry, hminor, ← genVandermondeDet_eq_det, genVandermondeDet_skip]
    ring
  rw [← hexpand, ← hcramer, inv_mul_cancel_left₀ hdet_ne]

omit [Field F] in
/-- Auxiliary reindexing lemma: removing entry `Fin.natAdd r m` from `Fin.append L u` yields
`Fin.append L (u ∘ m.succAbove)`. -/
private theorem append_comp_succAbove_natAdd {r s : ℕ} (L : Fin r → F) (u : Fin (s + 1) → F)
    (m : Fin (s + 1)) :
    (Fin.append L u) ∘ (Fin.natAdd r m).succAbove =
      Fin.append L (u ∘ m.succAbove) := by
  ext k
  simp only [Function.comp_apply]
  by_cases hk : k.1 < r
  · have hlt : k.castSucc < Fin.natAdd r m := by
      change k.1 < r + m.1
      omega
    have hsa : (Fin.natAdd r m).succAbove k = Fin.castAdd (s + 1) ⟨k.1, hk⟩ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      exact Fin.ext rfl
    rw [hsa, Fin.append_left]
    have hkeq : k = Fin.castAdd s ⟨k.1, hk⟩ := Fin.ext rfl
    conv_rhs => rw [hkeq]
    rw [Fin.append_left]
  · push Not at hk
    have hkr : k.1 - r < s := by
      have hklt : k.1 < r + s := k.2
      omega
    set k' : Fin s := ⟨k.1 - r, hkr⟩
    have hkeq : k = Fin.natAdd r k' := by
      apply Fin.ext
      change k.1 = r + (k.1 - r)
      omega
    rw [hkeq, Fin.append_right]
    have hsa : (Fin.natAdd r m).succAbove (Fin.natAdd r k') = Fin.natAdd r (m.succAbove k') := by
      by_cases hkm : k'.1 < m.1
      · have hlt1 : (Fin.natAdd r k').castSucc < Fin.natAdd r m := by
          change r + k'.1 < r + m.1
          omega
        have hlt2 : k'.castSucc < m := hkm
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt1, Fin.succAbove_of_castSucc_lt _ _ hlt2]
        exact Fin.ext rfl
      · push Not at hkm
        have hle1 : Fin.natAdd r m ≤ (Fin.natAdd r k').castSucc := by
          change r + m.1 ≤ r + k'.1
          omega
        have hle2 : m ≤ k'.castSucc := hkm
        rw [Fin.succAbove_of_le_castSucc _ _ hle1, Fin.succAbove_of_le_castSucc _ _ hle2]
        apply Fin.ext
        change r + k'.1 + 1 = r + (k'.1 + 1)
        omega
    rw [hsa, Fin.append_right]
    rfl

/-- **Equation `(2')` (split form)** (`main.tex:367-370`): decomposing `x = L ‖ u` into a
coalition track `L : Fin r → F` and a disjoint completion `u : Fin (s + 1) → F` splits the
Cramer recovery sum into the `r` terms from `L` and the `s + 1` terms from `u`. -/
theorem cramer_coeff_recovery_split {r s : ℕ} {L : Fin r → F} {u : Fin (s + 1) → F}
    (hx : IsTrack (Fin.append L u)) (a : Fin (r + (s + 1)) → F) (j : Fin (r + (s + 1))) :
    a j = (Matrix.vandermonde (Fin.append L u)).det⁻¹ *
      (∑ k : Fin r,
          (-1 : F) ^ ((k : ℕ) + (j : ℕ)) *
            (Matrix.vandermonde ((Fin.append L u) ∘ (Fin.castAdd (s + 1) k).succAbove)).det *
            trackEsymm ((Fin.append L u) ∘ (Fin.castAdd (s + 1) k).succAbove) (r + s - (j : ℕ)) *
            ((trackMatrix L (r + (s + 1))).mulVec a k) +
        ∑ m : Fin (s + 1),
          (-1 : F) ^ ((r + (m : ℕ)) + (j : ℕ)) *
            (Matrix.vandermonde ((Fin.append L u) ∘ (Fin.natAdd r m).succAbove)).det *
            trackEsymm (Fin.append L (u ∘ m.succAbove)) (r + s - (j : ℕ)) *
            ((trackMatrix u (r + (s + 1))).mulVec a m)) := by
  have hrec := cramer_coeff_recovery (n := r + s) hx a j
  rw [hrec]
  congr 1
  change ∑ k : Fin (r + (s + 1)),
      (-1 : F) ^ ((k : ℕ) + (j : ℕ)) *
        (Matrix.vandermonde ((Fin.append L u) ∘ k.succAbove)).det *
        trackEsymm ((Fin.append L u) ∘ k.succAbove) (r + s - (j : ℕ)) *
        ((Matrix.vandermonde (Fin.append L u)).mulVec a k) = _
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hy : (Matrix.vandermonde (Fin.append L u)).mulVec a (Fin.castAdd (s + 1) k) =
        (trackMatrix L (r + (s + 1))).mulVec a k := by
      rw [← trackMatrix_eq_vandermonde, trackMatrix_mulVec_apply, trackMatrix_mulVec_apply,
        Fin.append_left]
    simp only [Fin.val_castAdd, hy]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hy : (Matrix.vandermonde (Fin.append L u)).mulVec a (Fin.natAdd r m) =
        (trackMatrix u (r + (s + 1))).mulVec a m := by
      rw [← trackMatrix_eq_vandermonde, trackMatrix_mulVec_apply, trackMatrix_mulVec_apply,
        Fin.append_right]
    simp only [Fin.val_natAdd, hy, append_comp_succAbove_natAdd L u m]

/-- **Explicit Cramer reconstruction for privileged coalitions** (`main.tex:372`):
if `L : Fin r → F` is a `(r + (s + 1), j)`-privileged coalition and `u : Fin (s + 1) → F` is any
disjoint completion (`IsTrack (Fin.append L u)`), then the second sum in `(2')` vanishes by `(1')`,
and `a j` is reconstructed explicitly from the `r` shares of `L` alone. -/
theorem cramer_privileged_recovery {r s : ℕ} {L : Fin r → F} {u : Fin (s + 1) → F}
    (hx : IsTrack (Fin.append L u)) {j : Fin (r + (s + 1))}
    (hPriv : IsPrivilegedCoalition (r + (s + 1)) r j L) (a : Fin (r + (s + 1)) → F) :
    a j = (Matrix.vandermonde (Fin.append L u)).det⁻¹ *
      ∑ k : Fin r,
        (-1 : F) ^ ((k : ℕ) + (j : ℕ)) *
          (Matrix.vandermonde ((Fin.append L u) ∘ (Fin.castAdd (s + 1) k).succAbove)).det *
          trackEsymm ((Fin.append L u) ∘ (Fin.castAdd (s + 1) k).succAbove) (r + s - (j : ℕ)) *
          ((trackMatrix L (r + (s + 1))).mulVec a k) := by
  have hPriv' := (isPrivilegedCoalition_iff (r + (s + 1)) r j L).mp hPriv
  obtain ⟨_, hj0, hjt, hLtrack, hRec⟩ := hPriv'
  have hjr : (j : ℕ) < r := by
    by_contra hle
    exact not_canReconstructCoeff_of_le hLtrack (Nat.le_of_not_lt hle) hRec
  have hu : IsTrack u := by
    rw [isTrack_iff]
    intro m₁ m₂ hEq
    have h := hx.injective (show Fin.append L u (Fin.natAdd r m₁) =
        Fin.append L u (Fin.natAdd r m₂) by simpa [Fin.append_right] using hEq)
    exact Fin.ext (by
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, add_right_inj] at hv
      exact hv)
  have hesymm : ∀ ω ∈ Finset.Icc (r - (j : ℕ)) (r + s - (j : ℕ)), trackEsymm L ω = 0 := by
    have h := (privilegedCoalition_iff_esymm_zero (t := r + (s + 1)) hj0 hjt hjr
      (by omega) hLtrack).mp hPriv
    simpa [Nat.add_sub_cancel] using h
  have hvanish := (esymm_zero_iff_concat_remove_esymm_zero hjr L hu).mp hesymm
  rw [cramer_coeff_recovery_split hx a j]
  have hsum0 : ∑ m : Fin (s + 1),
      (-1 : F) ^ ((r + (m : ℕ)) + (j : ℕ)) *
        (Matrix.vandermonde ((Fin.append L u) ∘ (Fin.natAdd r m).succAbove)).det *
        trackEsymm (Fin.append L (u ∘ m.succAbove)) (r + s - (j : ℕ)) *
        ((trackMatrix u (r + (s + 1))).mulVec a m) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp [hvanish m]
  rw [hsum0, add_zero]

end CramerRecovery

end Papers.arxiv_1212_5983

end
