/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeriesFull
public import Papers.arxiv_1205_4416.ParabolicQuadraticForms
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6 Uniform Local Density Bound for Arbitrary (Non-Coprime) `(x, y) ∈ ℤ × ℤ`

Constructs an explicit matrix `noncopSpinMat x y ∈ SL₂(ℤ[i])`, sign `noncopSpinSign x y ∈ {1, -1}`,
and coordinate `noncopSpinCoord x y : Fin 4` for **every** `(x, y) ∈ ℤ × ℤ` (coprime or not)
satisfying:
$$4 \cdot (\mathrm{parabolicQuad}\ v\ x\ y - v\ 0)
  = (\mathrm{spinIota4Int}\ (\mathrm{noncopSpinMat}\ x\ y) *ᵥ
      (\mathrm{noncopSpinSign}\ x\ y \cdot v))_{\mathrm{noncopSpinCoord}\ x\ y}.$$

Using this universal spin identity together with:
- `varjuGammaBarCRTEquivAll` (CRT multiplicativity across `2 ^ a * 3 ^ b * q₆`),
- `varjuGammaBar_eq_top_of_coprime_six` (exact identification with `apollonianLocalDensity0` for
  `Nat.Coprime q 6`),
- normality of the congruence kernels `lemma_A_4_p3_ker` (for `3 ^ b`, `b ≥ 2`) and
  `sl2ZiProj_ker_mem_varjuGammaBar_pow_two` (for `2 ^ a`, `a ≥ 12`), and
- `apollonian_coprime_six_diff_bound` (applied with `Q₁ = 1`),

we prove `noncoprime_localDensity_sum_norm_le`: for every `ε > 0`, there exists `C_σ > 0` such that
for every `n ≥ 1`, `Q₀ ≥ 1`, primitive Descartes quadruple `v₀`, and **every** `(x, y) ∈ ℤ × ℤ`,
$$\left\|\sum_{1 \le q < Q_0} \sigma_q(v_0, x, y, n)\right\| \le C_\sigma \cdot n^\varepsilon.$$
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix

/-! ### 1. Universal Explicit `SL₂(ℤ[i])` Matrix for Arbitrary `(x, y) ∈ ℤ × ℤ` -/

/-- Case 1 (`y = 2 * k`): explicit matrix in `M₂(ℤ[i])` sending `-v 0` to
`parabolicQuad v x (2 * k) - v 0`. -/
private def noncopMatEven (x k : ℤ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![⟨-4 * k ^ 2 + x ^ 2 + 1, -4 * k ^ 2 - 6 * k * x - x ^ 2⟩,
     ⟨-16 * k ^ 2 - 8 * k * x, -8 * k * x - 2 * x ^ 2⟩;
     ⟨-2 * k * x - x ^ 2, 2 * k ^ 2 + 2 * k * x⟩,
     ⟨4 * k ^ 2 - x ^ 2 + 1, 4 * k ^ 2 + 6 * k * x + x ^ 2⟩]

/-- Case 2 (`x = 2 * m`, `y = 2 * k + 1`): explicit matrix in `M₂(ℤ[i])` sending `v 2` to
`parabolicQuad v (2 * m) (2 * k + 1) - v 0`. -/
private def noncopMatEO (m k : ℤ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![⟨-4 * k ^ 2 - 4 * k * m - 4 * k - 4 * m ^ 2 - 2 * m + 1,
      -4 * k ^ 2 - 8 * k * m - 4 * k - 4 * m ^ 2 - 4 * m⟩,
     ⟨-16 * k ^ 2 - 16 * k * m - 16 * k - 8 * m ^ 2 - 8 * m, 0⟩;
     ⟨-2 * k * m - 2 * m ^ 2 - m,
      2 * k ^ 2 + 4 * k * m + 2 * k + 2 * m ^ 2 + 2 * m⟩,
     ⟨4 * k ^ 2 + 4 * k * m + 4 * k + 2 * m + 1,
      4 * k ^ 2 + 8 * k * m + 4 * k + 4 * m ^ 2 + 4 * m⟩]

/-- Case 3 (`x = 2 * m + 1`, `y = 2 * k + 1`): explicit matrix in `M₂(ℤ[i])` sending `v 3` to
`parabolicQuad v (2 * m + 1) (2 * k + 1) - v 0`. -/
private def noncopMatOO (m k : ℤ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![⟨-4 * k ^ 2 - 4 * k * m - 6 * k - 2 * m - 1, -4 * k * m - 2 * k - 2 * m - 2⟩,
     ⟨-8 * k ^ 2 - 8 * k * m - 12 * k - 4 * m - 4, 8 * k ^ 2 + 8 * k⟩;
     ⟨-2 * k * m - k - 2 * m ^ 2 - 3 * m - 1, -2 * m ^ 2 - 2 * m⟩,
     ⟨-4 * k * m - 2 * k - 4 * m ^ 2 - 6 * m - 1, 4 * k * m + 2 * k + 2 * m + 2⟩]

private lemma noncopMatEven_det (x k : ℤ) : (noncopMatEven x k).det = 1 := by
  rw [Matrix.det_fin_two]
  ext <;> simp [noncopMatEven] <;> ring

private lemma noncopMatEO_det (m k : ℤ) : (noncopMatEO m k).det = 1 := by
  rw [Matrix.det_fin_two]
  ext <;> simp [noncopMatEO] <;> ring

private lemma noncopMatOO_det (m k : ℤ) : (noncopMatOO m k).det = 1 := by
  rw [Matrix.det_fin_two]
  ext <;> simp [noncopMatOO] <;> ring

/-- Universal `SL₂(ℤ[i])` matrix associated to any `(x, y) ∈ ℤ × ℤ`. -/
def noncopSpinMat (x y : ℤ) : SpecialLinearGroup (Fin 2) GaussianInt :=
  if y % 2 = 0 then
    ⟨noncopMatEven x (y / 2), noncopMatEven_det x (y / 2)⟩
  else if x % 2 = 0 then
    ⟨noncopMatEO (x / 2) ((y - 1) / 2), noncopMatEO_det (x / 2) ((y - 1) / 2)⟩
  else
    ⟨noncopMatOO ((x - 1) / 2) ((y - 1) / 2), noncopMatOO_det ((x - 1) / 2) ((y - 1) / 2)⟩

/-- Sign `±1` associated to `(x, y) ∈ ℤ × ℤ` (`-1` when `2 ∣ y`, `+1` when `y` is odd). -/
@[expose] def noncopSpinSign (_x y : ℤ) : ℤ :=
  if y % 2 = 0 then -1 else 1

/-- Curvature coordinate in `Fin 4` associated to `(x, y) ∈ ℤ × ℤ`. -/
@[expose] def noncopSpinCoord (x y : ℤ) : Fin 4 :=
  if y % 2 = 0 then 0 else if x % 2 = 0 then 2 else 3

private lemma spinIota4Int_noncopMatEven_row0 (x k : ℤ) {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    (spinIota4Int (noncopMatEven x k) *ᵥ ((-1 : ℤ) • v)) 0 =
      4 * (parabolicQuad v x (2 * k) - v 0) := by
  have hrow : ∀ c : Fin 4,
      spinIota4Int (noncopMatEven x k) 0 c =
        ![-(4 * (x ^ 2 + x * (2 * k) + (2 * k) ^ 2 - 1)),
          -(4 * (x ^ 2 + x * (2 * k))),
          -(4 * ((2 * k) ^ 2 + x * (2 * k))),
          4 * (x * (2 * k))] c := by
    intro c; fin_cases c <;>
      simp [spinIota4Int, spinIota0Int, varjuConjU, varjuConjUInv, spinConjJ, spinConjJInv4,
        noncopMatEven, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;>
      ring
  have hB := two_mul_parabolicB hv
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hrow, Pi.smul_apply, smul_eq_mul,
    parabolicQuad, parabolicA, parabolicC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (-4 * x * (2 * k)) * hB

private lemma spinIota4Int_noncopMatEO_row2 (m k : ℤ) {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    (spinIota4Int (noncopMatEO m k) *ᵥ v) 2 =
      4 * (parabolicQuad v (2 * m) (2 * k + 1) - v 0) := by
  have hrow : ∀ c : Fin 4,
      spinIota4Int (noncopMatEO m k) 2 c =
        ![4 * ((2 * m) ^ 2 + (2 * m) * (2 * k + 1) + (2 * k + 1) ^ 2 - 1),
          4 * ((2 * m) ^ 2 + (2 * m) * (2 * k + 1)),
          4 * ((2 * k + 1) ^ 2 + (2 * m) * (2 * k + 1)),
          -(4 * ((2 * m) * (2 * k + 1)))] c := by
    intro c; fin_cases c <;>
      simp [spinIota4Int, spinIota0Int, varjuConjU, varjuConjUInv, spinConjJ, spinConjJInv4,
        noncopMatEO, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;>
      ring
  have hB := two_mul_parabolicB hv
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hrow,
    parabolicQuad, parabolicA, parabolicC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (-4 * (2 * m) * (2 * k + 1)) * hB

private lemma spinIota4Int_noncopMatOO_row3 (m k : ℤ) {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    (spinIota4Int (noncopMatOO m k) *ᵥ v) 3 =
      4 * (parabolicQuad v (2 * m + 1) (2 * k + 1) - v 0) := by
  have hrow : ∀ c : Fin 4,
      spinIota4Int (noncopMatOO m k) 3 c =
        ![4 * ((2 * m + 1) ^ 2 + (2 * m + 1) * (2 * k + 1) + (2 * k + 1) ^ 2 - 1),
          4 * ((2 * m + 1) ^ 2 + (2 * m + 1) * (2 * k + 1)),
          4 * ((2 * k + 1) ^ 2 + (2 * m + 1) * (2 * k + 1)),
          -(4 * ((2 * m + 1) * (2 * k + 1)))] c := by
    intro c; fin_cases c <;>
      simp [spinIota4Int, spinIota0Int, varjuConjU, varjuConjUInv, spinConjJ, spinConjJInv4,
        noncopMatOO, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;>
      ring
  have hB := two_mul_parabolicB hv
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hrow,
    parabolicQuad, parabolicA, parabolicC, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (-4 * (2 * m + 1) * (2 * k + 1)) * hB

/-- **Universal Non-Coprime Spin Identity**: for **every** `(x, y) ∈ ℤ × ℤ` and every
Descartes quadruple `v : Fin 4 → ℤ`,
`4 * (parabolicQuad v x y - v 0) =
  (spinIota4Int (noncopSpinMat x y).1 *ᵥ (noncopSpinSign x y • v)) (noncopSpinCoord x y)`. -/
theorem spinIota4Int_noncopSpinMat_mulVec (x y : ℤ) {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    (spinIota4Int (noncopSpinMat x y).val *ᵥ (noncopSpinSign x y • v)) (noncopSpinCoord x y) =
      4 * (parabolicQuad v x y - v 0) := by
  by_cases hy : y % 2 = 0
  · have hmat : (noncopSpinMat x y).val = noncopMatEven x (y / 2) := by
      simp [noncopSpinMat, hy]
    have hsign : noncopSpinSign x y = -1 := by simp [noncopSpinSign, hy]
    have hcoord : noncopSpinCoord x y = 0 := by simp [noncopSpinCoord, hy]
    rw [hmat, hsign, hcoord]
    have hy2 : y = 2 * (y / 2) := by omega
    conv_rhs => rw [hy2]
    exact spinIota4Int_noncopMatEven_row0 x (y / 2) hv
  · by_cases hx : x % 2 = 0
    · have hmat : (noncopSpinMat x y).val = noncopMatEO (x / 2) ((y - 1) / 2) := by
        simp [noncopSpinMat, hy, hx]
      have hsign : noncopSpinSign x y = 1 := by simp [noncopSpinSign, hy]
      have hcoord : noncopSpinCoord x y = 2 := by simp [noncopSpinCoord, hy, hx]
      rw [hmat, hsign, one_smul, hcoord]
      have hx2 : x = 2 * (x / 2) := by omega
      have hy2 : y = 2 * ((y - 1) / 2) + 1 := by omega
      conv_rhs => rw [hx2, hy2]
      exact spinIota4Int_noncopMatEO_row2 (x / 2) ((y - 1) / 2) hv
    · have hmat : (noncopSpinMat x y).val = noncopMatOO ((x - 1) / 2) ((y - 1) / 2) := by
        simp [noncopSpinMat, hy, hx]
      have hsign : noncopSpinSign x y = 1 := by simp [noncopSpinSign, hy]
      have hcoord : noncopSpinCoord x y = 3 := by simp [noncopSpinCoord, hy, hx]
      rw [hmat, hsign, one_smul, hcoord]
      have hx2 : x = 2 * ((x - 1) / 2) + 1 := by omega
      have hy2 : y = 2 * ((y - 1) / 2) + 1 := by omega
      conv_rhs => rw [hx2, hy2]
      exact spinIota4Int_noncopMatOO_row3 ((x - 1) / 2) ((y - 1) / 2) hv

/-- For **every** `M ∈ SL₂(ℤ[i])` whose upper-right entry `M 0 1` has even real and imaginary
parts, all 16 entries of `spinIota4Int M` are divisible by `4`. -/
private lemma four_dvd_spinIota4Int_of_even01 (M : SpecialLinearGroup (Fin 2) GaussianInt)
    (h01r : (2 : ℤ) ∣ (M.val 0 1).re) (h01i : (2 : ℤ) ∣ (M.val 0 1).im) (r c : Fin 4) :
    (4 : ℤ) ∣ spinIota4Int M.val r c := by
  obtain ⟨b, hb⟩ := h01r
  obtain ⟨be, hbe⟩ := h01i
  have hdet := M.property
  rw [Matrix.det_fin_two] at hdet
  have him : (M.val 0 0 * M.val 1 1 - M.val 0 1 * M.val 1 0).im = 0 := congrArg Zsqrtd.im hdet
  simp only [Zsqrtd.im_sub, Zsqrtd.im_mul, hb, hbe] at him
  have had_even : (2 : ℤ) ∣ (M.val 0 0).re * (M.val 1 1).im + (M.val 0 0).im * (M.val 1 1).re := by
    refine ⟨b * (M.val 1 0).im + be * (M.val 1 0).re, ?_⟩; linarith
  obtain ⟨qad, hqad⟩ := had_even
  have hM : M.val = !![⟨(M.val 0 0).re, (M.val 0 0).im⟩, ⟨2 * b, 2 * be⟩;
      ⟨(M.val 1 0).re, (M.val 1 0).im⟩, ⟨(M.val 1 1).re, (M.val 1 1).im⟩] := by
    ext i j
    · fin_cases i <;> fin_cases j <;> simp [hb]
    · fin_cases i <;> fin_cases j <;> simp [hbe]
  rw [hM]
  set a := (M.val 0 0).re
  set al := (M.val 0 0).im
  set c0 := (M.val 1 0).re
  set ga := (M.val 1 0).im
  set d := (M.val 1 1).re
  set de := (M.val 1 1).im
  fin_cases r <;> fin_cases c <;>
    (simp [spinIota4Int, spinIota0Int, varjuConjU, varjuConjUInv, spinConjJ, spinConjJInv4,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two];
     ring_nf; omega)

private lemma noncopSpinMat_even01 (x y : ℤ) :
    (2 : ℤ) ∣ ((noncopSpinMat x y).val 0 1).re ∧ (2 : ℤ) ∣ ((noncopSpinMat x y).val 0 1).im := by
  by_cases hy : y % 2 = 0
  · have hmat : (noncopSpinMat x y).val = noncopMatEven x (y / 2) := by
      simp [noncopSpinMat, hy]
    rw [hmat]
    simp only [noncopMatEven, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨⟨-8 * (y / 2) ^ 2 - 4 * (y / 2) * x, by ring⟩,
      ⟨-4 * (y / 2) * x - x ^ 2, by ring⟩⟩
  · by_cases hx : x % 2 = 0
    · have hmat : (noncopSpinMat x y).val = noncopMatEO (x / 2) ((y - 1) / 2) := by
        simp [noncopSpinMat, hy, hx]
      rw [hmat]
      simp only [noncopMatEO, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact ⟨⟨-8 * ((y - 1) / 2) ^ 2 - 8 * ((y - 1) / 2) * (x / 2) - 8 * ((y - 1) / 2) -
        4 * (x / 2) ^ 2 - 4 * (x / 2), by ring⟩, dvd_zero 2⟩
    · have hmat : (noncopSpinMat x y).val = noncopMatOO ((x - 1) / 2) ((y - 1) / 2) := by
        simp [noncopSpinMat, hy, hx]
      rw [hmat]
      simp only [noncopMatOO, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact ⟨⟨-4 * ((y - 1) / 2) ^ 2 - 4 * ((y - 1) / 2) * ((x - 1) / 2) -
        6 * ((y - 1) / 2) - 2 * ((x - 1) / 2) - 2, by ring⟩,
        ⟨4 * ((y - 1) / 2) ^ 2 + 4 * ((y - 1) / 2), by ring⟩⟩

/-- Exact integer `4 × 4` matrix `noncopSpinSO x y = spinIota4Int (noncopSpinMat x y) / 4`. -/
def noncopSpinSO (x y : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun r c ↦ spinIota4Int (noncopSpinMat x y).val r c / 4

private lemma four_dvd_spinIota4Int_noncopSpinMat (x y : ℤ) (r c : Fin 4) :
    (4 : ℤ) ∣ spinIota4Int (noncopSpinMat x y).val r c :=
  four_dvd_spinIota4Int_of_even01 (noncopSpinMat x y)
    (noncopSpinMat_even01 x y).1 (noncopSpinMat_even01 x y).2 r c

lemma four_smul_noncopSpinSO (x y : ℤ) :
    (4 : ℤ) • noncopSpinSO x y = spinIota4Int (noncopSpinMat x y).val := by
  ext r c
  simp only [Matrix.smul_apply, smul_eq_mul, noncopSpinSO, Matrix.of_apply]
  exact Int.mul_ediv_cancel' (four_dvd_spinIota4Int_noncopSpinMat x y r c)

/-- Integer curvature identity:
`(noncopSpinSO x y *ᵥ (noncopSpinSign x y • v)) (noncopSpinCoord x y) =
  parabolicQuad v x y - v 0`. -/
theorem noncopSpinSO_mulVec_coord (x y : ℤ) {v : Fin 4 → ℤ} (hv : descartesForm v = 0) :
    (noncopSpinSO x y *ᵥ (noncopSpinSign x y • v)) (noncopSpinCoord x y) =
      parabolicQuad v x y - v 0 := by
  have h := spinIota4Int_noncopSpinMat_mulVec x y hv
  rw [← four_smul_noncopSpinSO x y, Matrix.smul_mulVec] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  omega

private lemma descartesForm_spinConjJ (w : Fin 4 → ℤ) :
    descartesForm (spinConjJ *ᵥ w) = 4 * (w 1 ^ 2 + w 2 ^ 2 + 4 * w 0 * w 3) := by
  simp [descartesForm, spinConjJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private lemma minkowskiForm_spinConjJInv4 (v : Fin 4 → ℤ) :
    let w := spinConjJInv4 *ᵥ v
    w 1 ^ 2 + w 2 ^ 2 + 4 * w 0 * w 3 = 4 * descartesForm v := by
  simp [descartesForm, spinConjJInv4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private def hermMat (w : Fin 4 → ℤ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  !![⟨2 * w 0, 0⟩, ⟨w 1, w 2⟩; ⟨w 1, -w 2⟩, ⟨-2 * w 3, 0⟩]

private def gaussianConj (z : GaussianInt) : GaussianInt := ⟨z.re, -z.im⟩

private def matConjTranspose (N : Matrix (Fin 2) (Fin 2) GaussianInt) :
    Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of fun i j ↦ gaussianConj (N j i)

private lemma hermMat_spinIota0Int (N : Matrix (Fin 2) (Fin 2) GaussianInt) (w : Fin 4 → ℤ) :
    hermMat (spinIota0Int N *ᵥ w) = N * hermMat w * matConjTranspose N := by
  ext i j
  · fin_cases i <;> fin_cases j <;>
      (simp [hermMat, matConjTranspose, gaussianConj, spinIota0Int, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]; ring)
  · fin_cases i <;> fin_cases j <;>
      (simp [hermMat, matConjTranspose, gaussianConj, spinIota0Int, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]; ring)

private lemma minkowskiForm_spinIota0Int (N : Matrix (Fin 2) (Fin 2) GaussianInt) (w : Fin 4 → ℤ) :
    (spinIota0Int N *ᵥ w) 1 ^ 2 + (spinIota0Int N *ᵥ w) 2 ^ 2 +
      4 * (spinIota0Int N *ᵥ w) 0 * (spinIota0Int N *ᵥ w) 3 =
      ((N.det.re) ^ 2 + (N.det.im) ^ 2) * (w 1 ^ 2 + w 2 ^ 2 + 4 * w 0 * w 3) := by
  have hdet := congrArg Matrix.det (hermMat_spinIota0Int N w)
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hdet_herm : ∀ u : Fin 4 → ℤ,
      (hermMat u).det = ⟨-(u 1 ^ 2 + u 2 ^ 2 + 4 * u 0 * u 3), 0⟩ := by
    intro u
    rw [Matrix.det_fin_two]
    ext <;> simp [hermMat] <;> ring
  have hdet_conj : (matConjTranspose N).det = gaussianConj N.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    ext <;> simp [matConjTranspose, gaussianConj] <;> ring
  rw [hdet_herm, hdet_herm, hdet_conj] at hdet
  have hre := congrArg Zsqrtd.re hdet
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, gaussianConj] at hre
  linarith

/-- For every `g ∈ SL₂(ℤ[i])`, `descartesForm (spinIota4Int g *ᵥ v) = 16 * descartesForm v`. -/
private lemma descartesForm_spinIota4Int (g : SpecialLinearGroup (Fin 2) GaussianInt)
    (v : Fin 4 → ℤ) :
    descartesForm (spinIota4Int g.val *ᵥ v) = 16 * descartesForm v := by
  dsimp only [spinIota4Int]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [descartesForm_spinConjJ, minkowskiForm_spinIota0Int, minkowskiForm_spinConjJInv4]
  have hdetN : (varjuConjU * g.val * varjuConjUInv).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, g.property, mul_one, mul_comm, ← Matrix.det_mul,
      varjuConjUInv_mul, Matrix.det_one]
  rw [hdetN]
  simp only [Zsqrtd.re_one, Zsqrtd.im_one]
  ring

/-- `noncopSpinSO x y` preserves `descartesForm`. -/
lemma descartesForm_noncopSpinSO (x y : ℤ) (v : Fin 4 → ℤ) :
    descartesForm (noncopSpinSO x y *ᵥ v) = descartesForm v := by
  have h := descartesForm_spinIota4Int (noncopSpinMat x y) v
  rw [← four_smul_noncopSpinSO x y, Matrix.smul_mulVec] at h
  have h16 : descartesForm ((4 : ℤ) • (noncopSpinSO x y *ᵥ v)) =
      16 * descartesForm (noncopSpinSO x y *ᵥ v) := by
    simp only [descartesForm, Pi.smul_apply, smul_eq_mul]; ring
  omega

/-- `noncopSpinSO x y` is invertible over `ℤ` (its inverse is `spinIota4Int (M⁻¹) / 4`), so it
preserves primitivity at every prime `p`. -/
private lemma four_dvd_spinIota4Int_noncopSpinMat_inv (x y : ℤ) (r c : Fin 4) :
    (4 : ℤ) ∣ spinIota4Int (noncopSpinMat x y)⁻¹.val r c := by
  have h01 : (noncopSpinMat x y)⁻¹.val 0 1 = -(noncopSpinMat x y).val 0 1 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  refine four_dvd_spinIota4Int_of_even01 (noncopSpinMat x y)⁻¹ ?_ ?_ r c
  · rw [h01, Zsqrtd.re_neg]; exact dvd_neg.mpr (noncopSpinMat_even01 x y).1
  · rw [h01, Zsqrtd.im_neg]; exact dvd_neg.mpr (noncopSpinMat_even01 x y).2

lemma noncopSpinSO_preserves_prim (x y : ℤ) {p : ℕ} {v : Fin 4 → ℤ}
    (hprim : ∃ j : Fin 4, ¬ (p : ℤ) ∣ v j) :
    ∃ j : Fin 4, ¬ (p : ℤ) ∣ (noncopSpinSO x y *ᵥ v) j := by
  let B : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of fun r c ↦ spinIota4Int (noncopSpinMat x y)⁻¹.val r c / 4
  have h4B : (4 : ℤ) • B = spinIota4Int (noncopSpinMat x y)⁻¹.val := by
    ext r c
    simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    exact Int.mul_ediv_cancel' (four_dvd_spinIota4Int_noncopSpinMat_inv x y r c)
  have hBA : B * noncopSpinSO x y = 1 := by
    have h16 : (16 : ℤ) • (B * noncopSpinSO x y) = (16 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
      calc (16 : ℤ) • (B * noncopSpinSO x y)
          = ((4 : ℤ) • B) * ((4 : ℤ) • noncopSpinSO x y) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
        _ = spinIota4Int (noncopSpinMat x y)⁻¹.val * spinIota4Int (noncopSpinMat x y).val := by
            rw [h4B, four_smul_noncopSpinSO]
        _ = (4 : ℤ) • spinIota4Int ((noncopSpinMat x y)⁻¹.val * (noncopSpinMat x y).val) :=
            (spinIota4Int_mul _ _).symm
        _ = (4 : ℤ) • spinIota4Int (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
            have : (noncopSpinMat x y)⁻¹.val * (noncopSpinMat x y).val = 1 := by
              change ((noncopSpinMat x y)⁻¹ * noncopSpinMat x y).val = 1
              rw [inv_mul_cancel]; rfl
            rw [this]
        _ = (16 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
            rw [spinIota4Int_one, smul_smul]; norm_num
    ext r c
    have hrc := congrFun (congrFun h16 r) c
    simp only [Matrix.smul_apply, smul_eq_mul] at hrc
    omega
  by_contra hall
  push Not at hall
  obtain ⟨j, hj⟩ := hprim
  apply hj
  have hv : v = B *ᵥ (noncopSpinSO x y *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  rw [hv]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hall k) _

/-! ### 2. Full-Modulus Non-Coprime Local Density & CRT Multiplicativity -/

/-- Canonical all-modulus phase function for `parabolicQuad (g *ᵥ v₀) x y - (g *ᵥ v₀) 0` on
`varjuGammaBar (4 * q)`: its residue mod `q` is independent of the chosen lift in
`apollonianSpinGroup`. -/
@[expose] noncomputable def apollonianNoncopPhaseFull (v₀ : Fin 4 → ℤ) (x y : ℤ) (q : ℕ)
    (γ₀ : varjuGammaBar (4 * q)) : ℤ :=
  let v := apollonianSpinToSO (apollonianSpinMod_surjective (4 * q) γ₀).choose *ᵥ v₀
  parabolicQuad v x y - v 0

lemma parabolicQuad_sub_modEq_of_curv_modEq {q : ℕ} {v v' : Fin 4 → ℤ}
    (hv : descartesForm v = 0) (hv' : descartesForm v' = 0)
    (hmod : ∀ i : Fin 4, v i ≡ v' i [ZMOD q]) (x y : ℤ) :
    parabolicQuad v x y - v 0 ≡ parabolicQuad v' x y - v' 0 [ZMOD q] := by
  have hB : 2 * parabolicB v = v 0 + v 1 + v 2 - v 3 := two_mul_parabolicB hv
  have hB' : 2 * parabolicB v' = v' 0 + v' 1 + v' 2 - v' 3 := two_mul_parabolicB hv'
  have h0 : v 0 ≡ v' 0 [ZMOD q] := hmod 0
  have h1 : v 1 ≡ v' 1 [ZMOD q] := hmod 1
  have h2 : v 2 ≡ v' 2 [ZMOD q] := hmod 2
  have h3 : v 3 ≡ v' 3 [ZMOD q] := hmod 3
  have hA : parabolicA v ≡ parabolicA v' [ZMOD q] := h0.add h1
  have hC : parabolicC v ≡ parabolicC v' [ZMOD q] := h0.add h2
  have h2B : 2 * parabolicB v ≡ 2 * parabolicB v' [ZMOD q] := by
    rw [hB, hB']; exact ((h0.add h1).add h2).sub h3
  have hqA : parabolicA v * x ^ 2 ≡ parabolicA v' * x ^ 2 [ZMOD q] := hA.mul_right (x ^ 2)
  have hqB : 2 * parabolicB v * (x * y) ≡ 2 * parabolicB v' * (x * y) [ZMOD q] :=
    h2B.mul_right (x * y)
  have hqC : parabolicC v * y ^ 2 ≡ parabolicC v' * y ^ 2 [ZMOD q] := hC.mul_right (y ^ 2)
  have hsum : parabolicA v * x ^ 2 + 2 * parabolicB v * (x * y) + parabolicC v * y ^ 2 - v 0 ≡
      parabolicA v' * x ^ 2 + 2 * parabolicB v' * (x * y) + parabolicC v' * y ^ 2 - v' 0 [ZMOD q] :=
    ((hqA.add hqB).add hqC).sub h0
  simpa only [parabolicQuad, mul_assoc] using hsum

lemma apollonianNoncopPhaseFull_modEq {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (x y : ℤ) (q : ℕ) (g : apollonianSpinGroup) :
    parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y - (apollonianSpinToSO g *ᵥ v₀) 0 ≡
      apollonianNoncopPhaseFull v₀ x y q (apollonianSpinMod (4 * q) g) [ZMOD q] := by
  let g' := (apollonianSpinMod_surjective (4 * q) (apollonianSpinMod (4 * q) g)).choose
  have hg'_spec : apollonianSpinMod (4 * q) g' = apollonianSpinMod (4 * q) g :=
    (apollonianSpinMod_surjective (4 * q) (apollonianSpinMod (4 * q) g)).choose_spec
  have hmod : sl2GaussianMod (4 * q) g.val = sl2GaussianMod (4 * q) g'.val :=
    (congrArg Subtype.val hg'_spec).symm
  have hv1 : descartesForm (apollonianSpinToSO g *ᵥ v₀) = 0 := by
    rw [apollonianMonoid_preserves_descartesForm_loc (apollonianSpinToSO_mem_apollonianMonoid g),
      hdesc]
  have hv2 : descartesForm (apollonianSpinToSO g' *ᵥ v₀) = 0 := by
    rw [apollonianMonoid_preserves_descartesForm_loc (apollonianSpinToSO_mem_apollonianMonoid g'),
      hdesc]
  exact parabolicQuad_sub_modEq_of_curv_modEq hv1 hv2
    (fun i ↦ apollonianSpinToSO_curv_modEq_four q v₀ g g' hmod i) x y
where
  apollonianMonoid_preserves_descartesForm_loc {γ : Matrix (Fin 4) (Fin 4) ℤ}
      (hγ : γ ∈ apollonianMonoid) (v : Fin 4 → ℤ) :
      descartesForm (γ *ᵥ v) = descartesForm v := by
    induction hγ using Submonoid.closure_induction generalizing v with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact S1_preserves_descartesForm v
      · exact S2_preserves_descartesForm v
      · exact S3_preserves_descartesForm v
      · exact S4_preserves_descartesForm v
    | one => simp
    | mul x y _ _ ihx ihy => rw [← Matrix.mulVec_mulVec, ihx, ihy]

/-- All-modulus non-coprime local modular density at modulus `q` for arbitrary `(x, y) ∈ ℤ × ℤ`. -/
@[expose] noncomputable def apollonianNoncopLocalDensity (v₀ : Fin 4 → ℤ) (x y n : ℤ) (q : ℕ)
    [Fintype (varjuGammaBar (4 * q))] : ℂ :=
  ((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) *
    ∑ γ₀ : varjuGammaBar (4 * q),
      ramanujanSum q (apollonianNoncopPhaseFull v₀ x y q γ₀ - n)

/-- Instance-free all-modulus non-coprime local modular density at modulus `q`. -/
noncomputable def apollonianNoncopLocalDensity0 (v₀ : Fin 4 → ℤ) (x y n : ℤ) (q : ℕ) : ℂ :=
  if h : q = 0 then 0
  else
    haveI : NeZero (4 * q) := ⟨by omega⟩
    haveI : Finite (varjuGammaBar (4 * q)) := finite_varjuGammaBar_of_neZero (4 * q)
    @apollonianNoncopLocalDensity v₀ x y n q (Fintype.ofFinite _)

lemma apollonianNoncopLocalDensity0_eq (v₀ : Fin 4 → ℤ) (x y n : ℤ) {q : ℕ} (hq : q ≠ 0)
    [inst : Fintype (varjuGammaBar (4 * q))] :
    apollonianNoncopLocalDensity0 v₀ x y n q = apollonianNoncopLocalDensity v₀ x y n q := by
  simp only [apollonianNoncopLocalDensity0, hq, ↓reduceDIte]
  congr 1; exact Subsingleton.elim _ _

/-- For any lift `rep : varjuGammaBar (4 * q) → apollonianSpinGroup`, the average appearing in
`section6_per_xy_equidist` equals `apollonianNoncopLocalDensity0 v₀ x y n q`. -/
theorem apollonianNoncopLocalDensity0_eq_rep {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    {q : ℕ} (hq : 1 ≤ q) [Fintype (varjuGammaBar (4 * q))] (x y n : ℤ)
    (rep : varjuGammaBar (4 * q) → apollonianSpinGroup)
    (hrep : ∀ γ : varjuGammaBar (4 * q), apollonianSpinMod (4 * q) (rep γ) = γ) :
    ((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) : ℝ) : ℂ) *
      ∑ γ₀ : varjuGammaBar (4 * q),
        ramanujanSum q (parabolicQuad (apollonianSpinToSO (rep γ₀) *ᵥ v₀) x y -
          (apollonianSpinToSO (rep γ₀) *ᵥ v₀) 0 - n) =
      apollonianNoncopLocalDensity0 v₀ x y n q := by
  rw [apollonianNoncopLocalDensity0_eq v₀ x y n (by omega)]
  unfold apollonianNoncopLocalDensity
  refine congrArg _ (Finset.sum_congr rfl fun γ₀ _ ↦ ?_)
  have hmod := apollonianNoncopPhaseFull_modEq hdesc x y q (rep γ₀)
  rw [hrep γ₀] at hmod
  exact ramanujanSum_modEq hq (hmod.sub_right n)

lemma apollonianNoncopLocalDensity0_norm_le (v₀ : Fin 4 → ℤ) (x y n : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ‖apollonianNoncopLocalDensity0 v₀ x y n q‖ ≤ (q : ℝ) := by
  have : NeZero (4 * q) := ⟨by omega⟩
  have : Finite (varjuGammaBar (4 * q)) := finite_varjuGammaBar_of_neZero (4 * q)
  let : Fintype (varjuGammaBar (4 * q)) := Fintype.ofFinite _
  rw [apollonianNoncopLocalDensity0_eq v₀ x y n (by omega)]
  unfold apollonianNoncopLocalDensity
  have hcard_pos : (0 : ℝ) < (Fintype.card (varjuGammaBar (4 * q)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := varjuGammaBar (4 * q))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ)) *
        ‖∑ γ₀ : varjuGammaBar (4 * q),
          ramanujanSum q (apollonianNoncopPhaseFull v₀ x y q γ₀ - n)‖
      ≤ (1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ)) *
        ∑ _γ₀ : varjuGammaBar (4 * q), (q : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₀ _ ↦
          (ramanujanSum_norm_le q _).trans (by exact_mod_cast Nat.totient_le q))
    _ = (q : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp

lemma sl2GaussianMod_reduce_nc {d q : ℕ} (hd : d ∣ q)
    (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    sl2ZiReduce hd (sl2GaussianMod q g) = sl2GaussianMod d g := by
  apply Subtype.ext
  ext i j <;> simp [sl2ZiReduce, sl2GaussianMod, ziModReduce, gaussianToZiMod, ZMod.cast_intCast hd]

private lemma apollonianSpinMod_cast_nc {m n : ℕ} (h : m = n) (g : apollonianSpinGroup) :
    Equiv.cast (congrArg (fun k ↦ (varjuGammaBar k : Type)) h) (apollonianSpinMod m g) =
      apollonianSpinMod n g := by
  subst h; rfl

private lemma apollonianSpinToSO_curv_modEq_odd_nc {q : ℕ} (hodd : Odd q) (v₀ : Fin 4 → ℤ)
    (g₁ g₂ : apollonianSpinGroup)
    (hmod : sl2GaussianMod q g₁.val = sl2GaussianMod q g₂.val) (i : Fin 4) :
    (apollonianSpinToSO g₁ *ᵥ v₀) i ≡ (apollonianSpinToSO g₂ *ᵥ v₀) i [ZMOD q] := by
  have hmat := apollonianSpinToSO_modEq_of_sl2GaussianMod_eq q hodd g₁ g₂ hmod
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact ((((hmat i 0).mul_right (v₀ 0)).add ((hmat i 1).mul_right (v₀ 1))).add
    ((hmat i 2).mul_right (v₀ 2))).add ((hmat i 3).mul_right (v₀ 3))

/-- **Odd-Modulus Phase Reduction**: for odd `q`, `apollonianNoncopLocalDensity0 v₀ x y n q`
equals the average over `varjuGammaBar q` (rather than `varjuGammaBar (4 * q)`). -/
private lemma apollonianNoncopLocalDensity0_odd_eq {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (x y n : ℤ) {q : ℕ} (hq : 1 ≤ q) (hodd : Odd q) [Fintype (varjuGammaBar q)] :
    apollonianNoncopLocalDensity0 v₀ x y n q =
      ((1 / (Fintype.card (varjuGammaBar q) : ℝ) : ℝ) : ℂ) *
        ∑ γ₀ : varjuGammaBar q,
          let g := (apollonianSpinMod_surjective q γ₀).choose
          ramanujanSum q (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
            (apollonianSpinToSO g *ᵥ v₀) 0 - n) := by
  have : NeZero (4 * q) := ⟨by omega⟩
  have : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have : Finite (varjuGammaBar (4 * q)) := finite_varjuGammaBar_of_neZero (4 * q)
  have : Finite (varjuGammaBar 4) := finite_varjuGammaBar_of_neZero 4
  let : Fintype (varjuGammaBar (4 * q)) := Fintype.ofFinite _
  let : Fintype (varjuGammaBar 4) := Fintype.ofFinite _
  rw [apollonianNoncopLocalDensity0_eq v₀ x y n (by omega)]
  unfold apollonianNoncopLocalDensity
  have hcop : Nat.Coprime 4 q := Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hodd)
  let e := varjuGammaBarCRTEquivAll hcop
  have hcard : Fintype.card (varjuGammaBar (4 * q)) =
      Fintype.card (varjuGammaBar 4) * Fintype.card (varjuGammaBar q) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hsum : ∑ γ₀ : varjuGammaBar (4 * q),
      ramanujanSum q (apollonianNoncopPhaseFull v₀ x y q γ₀ - n) =
      (Fintype.card (varjuGammaBar 4) : ℂ) *
        ∑ γ₂ : varjuGammaBar q,
          let g := (apollonianSpinMod_surjective q γ₂).choose
          ramanujanSum q (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
            (apollonianSpinToSO g *ᵥ v₀) 0 - n) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hconst : ∀ (γ₁ : varjuGammaBar 4) (γ₂ : varjuGammaBar q),
        ramanujanSum q (apollonianNoncopPhaseFull v₀ x y q (e.symm (γ₁, γ₂)) - n) =
          let g := (apollonianSpinMod_surjective q γ₂).choose
          ramanujanSum q (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
            (apollonianSpinToSO g *ᵥ v₀) 0 - n) := by
      intro γ₁ γ₂
      let g4 := (apollonianSpinMod_surjective (4 * q) (e.symm (γ₁, γ₂))).choose
      have hg4 : apollonianSpinMod (4 * q) g4 = e.symm (γ₁, γ₂) :=
        (apollonianSpinMod_surjective (4 * q) (e.symm (γ₁, γ₂))).choose_spec
      let gq := (apollonianSpinMod_surjective q γ₂).choose
      have hgq : apollonianSpinMod q gq = γ₂ :=
        (apollonianSpinMod_surjective q γ₂).choose_spec
      have hmodq : sl2GaussianMod q g4.val = sl2GaussianMod q gq.val := by
        have h1 : sl2ZiReduce (dvd_mul_left q 4) (e.symm (γ₁, γ₂)).val = γ₂.val := by
          have := congrArg (fun p ↦ p.2.val) (e.right_inv (γ₁, γ₂))
          simpa [e, varjuGammaBarCRTEquivAll, sl2ZiCRTEquiv] using this
        have h2 : sl2GaussianMod q g4.val =
            sl2ZiReduce (dvd_mul_left q 4) (e.symm (γ₁, γ₂)).val := by
          rw [← sl2GaussianMod_reduce_nc (dvd_mul_left q 4) g4.val]
          exact congrArg (sl2ZiReduce (dvd_mul_left q 4)) (congrArg Subtype.val hg4)
        rw [h2, h1, ← congrArg Subtype.val hgq]; rfl
      have hdesc1 : descartesForm (apollonianSpinToSO g4 *ᵥ v₀) = 0 := by
        have hmem := apollonianSpinToSO_mem_apollonianMonoid g4
        exact (apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
          hmem v₀).trans hdesc
      have hdesc2 : descartesForm (apollonianSpinToSO gq *ᵥ v₀) = 0 := by
        have hmem := apollonianSpinToSO_mem_apollonianMonoid gq
        exact (apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
          hmem v₀).trans hdesc
      exact ramanujanSum_modEq hq
        ((parabolicQuad_sub_modEq_of_curv_modEq hdesc1 hdesc2
          (fun i ↦ apollonianSpinToSO_curv_modEq_odd_nc hodd v₀ g4 gq hmodq i) x y).sub_right n)
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, hcard]
  have hc4 : (Fintype.card (varjuGammaBar 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := varjuGammaBar 4)).ne'
  have hcq : (Fintype.card (varjuGammaBar q) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := varjuGammaBar q)).ne'
  push_cast
  field_simp

/-- **CRT Multiplicativity of `apollonianNoncopLocalDensity0`**: for coprime `q₁, q₂ ≥ 1` with
`Odd q₂`, `apollonianNoncopLocalDensity0 v₀ x y n (q₁ * q₂) =
  apollonianNoncopLocalDensity0 v₀ x y n q₁ * apollonianNoncopLocalDensity0 v₀ x y n q₂`. -/
theorem apollonianNoncopLocalDensity0_mul {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (x y n : ℤ) {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (hodd₂ : Odd q₂) :
    apollonianNoncopLocalDensity0 v₀ x y n (q₁ * q₂) =
      apollonianNoncopLocalDensity0 v₀ x y n q₁ * apollonianNoncopLocalDensity0 v₀ x y n q₂ := by
  have : NeZero (4 * (q₁ * q₂)) := ⟨by positivity⟩
  have : NeZero (4 * q₁) := ⟨by positivity⟩
  have : NeZero q₂ := ⟨by omega⟩
  have : Finite (varjuGammaBar (4 * (q₁ * q₂))) := finite_varjuGammaBar_of_neZero _
  have : Finite (varjuGammaBar (4 * q₁)) := finite_varjuGammaBar_of_neZero _
  have : Finite (varjuGammaBar q₂) := finite_varjuGammaBar_of_neZero _
  let : Fintype (varjuGammaBar (4 * (q₁ * q₂))) := Fintype.ofFinite _
  let : Fintype (varjuGammaBar (4 * q₁)) := Fintype.ofFinite _
  let : Fintype (varjuGammaBar q₂) := Fintype.ofFinite _
  rw [apollonianNoncopLocalDensity0_eq v₀ x y n (by positivity),
    apollonianNoncopLocalDensity0_eq v₀ x y n (by omega),
    apollonianNoncopLocalDensity0_odd_eq hdesc x y n hq₂ hodd₂]
  unfold apollonianNoncopLocalDensity
  have hcop4 : Nat.Coprime (4 * q₁) q₂ :=
    (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hodd₂)).mul_left hcop
  have hassoc : 4 * (q₁ * q₂) = (4 * q₁) * q₂ := by ring
  let eCast : varjuGammaBar (4 * (q₁ * q₂)) ≃ varjuGammaBar ((4 * q₁) * q₂) :=
    Equiv.cast (congrArg (fun m ↦ (varjuGammaBar m : Type)) hassoc)
  let e : varjuGammaBar (4 * (q₁ * q₂)) ≃ varjuGammaBar (4 * q₁) × varjuGammaBar q₂ :=
    eCast.trans (varjuGammaBarCRTEquivAll hcop4)
  have hcard : Fintype.card (varjuGammaBar (4 * (q₁ * q₂))) =
      Fintype.card (varjuGammaBar (4 * q₁)) * Fintype.card (varjuGammaBar q₂) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hsum : ∑ γ₀ : varjuGammaBar (4 * (q₁ * q₂)),
      ramanujanSum (q₁ * q₂) (apollonianNoncopPhaseFull v₀ x y (q₁ * q₂) γ₀ - n) =
      (∑ γ₁ : varjuGammaBar (4 * q₁),
        ramanujanSum q₁ (apollonianNoncopPhaseFull v₀ x y q₁ γ₁ - n)) *
      (∑ γ₂ : varjuGammaBar q₂,
        let g := (apollonianSpinMod_surjective q₂ γ₂).choose
        ramanujanSum q₂ (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
          (apollonianSpinToSO g *ᵥ v₀) 0 - n)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    let g12 := (apollonianSpinMod_surjective (4 * (q₁ * q₂)) (e.symm (γ₁, γ₂))).choose
    have hg12 : apollonianSpinMod (4 * (q₁ * q₂)) g12 = e.symm (γ₁, γ₂) :=
      (apollonianSpinMod_surjective (4 * (q₁ * q₂)) (e.symm (γ₁, γ₂))).choose_spec
    let g1 := (apollonianSpinMod_surjective (4 * q₁) γ₁).choose
    have hg1 : apollonianSpinMod (4 * q₁) g1 = γ₁ :=
      (apollonianSpinMod_surjective (4 * q₁) γ₁).choose_spec
    let g2 := (apollonianSpinMod_surjective q₂ γ₂).choose
    have hg2 : apollonianSpinMod q₂ g2 = γ₂ :=
      (apollonianSpinMod_surjective q₂ γ₂).choose_spec
    have hdesc12 : descartesForm (apollonianSpinToSO g12 *ᵥ v₀) = 0 :=
      (apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
        (apollonianSpinToSO_mem_apollonianMonoid g12) v₀).trans hdesc
    have hdesc1 : descartesForm (apollonianSpinToSO g1 *ᵥ v₀) = 0 :=
      (apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
        (apollonianSpinToSO_mem_apollonianMonoid g1) v₀).trans hdesc
    have hdesc2 : descartesForm (apollonianSpinToSO g2 *ᵥ v₀) = 0 :=
      (apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
        (apollonianSpinToSO_mem_apollonianMonoid g2) v₀).trans hdesc
    have hcast_mod : apollonianSpinMod ((4 * q₁) * q₂) g12 =
        (varjuGammaBarCRTEquivAll hcop4).symm (γ₁, γ₂) := by
      have h1 : e (apollonianSpinMod (4 * (q₁ * q₂)) g12) = (γ₁, γ₂) := by
        rw [hg12, e.apply_symm_apply]
      have h2 : eCast (apollonianSpinMod (4 * (q₁ * q₂)) g12) =
          apollonianSpinMod ((4 * q₁) * q₂) g12 :=
        apollonianSpinMod_cast_nc hassoc g12
      have h3 : (varjuGammaBarCRTEquivAll hcop4) (apollonianSpinMod ((4 * q₁) * q₂) g12) =
          (γ₁, γ₂) := by
        rw [← h2]; exact h1
      exact (Equiv.eq_symm_apply _).mpr h3
    have hmod1 : sl2GaussianMod (4 * q₁) g12.val = sl2GaussianMod (4 * q₁) g1.val := by
      have h1 : sl2ZiReduce (dvd_mul_right (4 * q₁) q₂)
          ((varjuGammaBarCRTEquivAll hcop4).symm (γ₁, γ₂)).val = γ₁.val := by
        have := congrArg (fun p ↦ p.1.val) ((varjuGammaBarCRTEquivAll hcop4).right_inv (γ₁, γ₂))
        simpa [varjuGammaBarCRTEquivAll, sl2ZiCRTEquiv] using this
      rw [← sl2GaussianMod_reduce_nc (dvd_mul_right (4 * q₁) q₂) g12.val,
        show sl2GaussianMod ((4 * q₁) * q₂) g12.val =
          ((varjuGammaBarCRTEquivAll hcop4).symm (γ₁, γ₂)).val from congrArg Subtype.val hcast_mod,
        h1, ← congrArg Subtype.val hg1]; rfl
    have hmod2 : sl2GaussianMod q₂ g12.val = sl2GaussianMod q₂ g2.val := by
      have h1 : sl2ZiReduce (dvd_mul_left q₂ (4 * q₁))
          ((varjuGammaBarCRTEquivAll hcop4).symm (γ₁, γ₂)).val = γ₂.val := by
        have := congrArg (fun p ↦ p.2.val) ((varjuGammaBarCRTEquivAll hcop4).right_inv (γ₁, γ₂))
        simpa [varjuGammaBarCRTEquivAll, sl2ZiCRTEquiv] using this
      rw [← sl2GaussianMod_reduce_nc (dvd_mul_left q₂ (4 * q₁)) g12.val,
        show sl2GaussianMod ((4 * q₁) * q₂) g12.val =
          ((varjuGammaBarCRTEquivAll hcop4).symm (γ₁, γ₂)).val from congrArg Subtype.val hcast_mod,
        h1, ← congrArg Subtype.val hg2]; rfl
    rw [ramanujanSum_mul_coprime hq₁ hq₂ hcop]
    exact congrArg₂ (· * ·)
      (ramanujanSum_modEq hq₁
        ((parabolicQuad_sub_modEq_of_curv_modEq hdesc12 hdesc1
          (fun i ↦ apollonianSpinToSO_curv_modEq_four q₁ v₀ g12 g1 hmod1 i) x y).sub_right n))
      (ramanujanSum_modEq hq₂
        ((parabolicQuad_sub_modEq_of_curv_modEq hdesc12 hdesc2
          (fun i ↦ apollonianSpinToSO_curv_modEq_odd_nc hodd₂ v₀ g12 g2 hmod2 i) x y).sub_right n))
  rw [hsum, hcard]
  push_cast
  ring

/-! ### 3. Coprime-to-6 Identification with `apollonianLocalDensity0` -/

lemma spinIota4Int_modEq_of_sl2GaussianMod_eq {q : ℕ}
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) GaussianInt)
    (hmod : g₁.map (gaussianToZiMod q) = g₂.map (gaussianToZiMod q)) (r c : Fin 4) :
    spinIota4Int g₁ r c ≡ spinIota4Int g₂ r c [ZMOD q] := by
  have hent : ∀ i j : Fin 2,
      (g₁ i j).re ≡ (g₂ i j).re [ZMOD q] ∧ (g₁ i j).im ≡ (g₂ i j).im [ZMOD q] := by
    intro i j
    have hij := congrFun (congrFun hmod i) j
    simp only [Matrix.map_apply, gaussianToZiMod] at hij
    exact ⟨(ZMod.intCast_eq_intCast_iff _ _ q).mp (congrArg ZiMod.re hij),
      (ZMod.intCast_eq_intCast_iff _ _ q).mp (congrArg ZiMod.im hij)⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  have hcast : ∀ i j : Fin 2,
      ((g₁ i j).re : ZMod q) = ((g₂ i j).re : ZMod q) ∧
      ((g₁ i j).im : ZMod q) = ((g₂ i j).im : ZMod q) := fun i j ↦
    ⟨(ZMod.intCast_eq_intCast_iff _ _ q).mpr (hent i j).1,
     (ZMod.intCast_eq_intCast_iff _ _ q).mpr (hent i j).2⟩
  fin_cases r <;> fin_cases c <;>
    (simp only [spinIota4Int, spinIota0Int, varjuConjU, varjuConjUInv, spinConjJ, spinConjJInv4,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_zero, Zsqrtd.im_zero, Zsqrtd.re_one, Zsqrtd.im_one];
     push_cast;
     simp only [(hcast 0 0).1, (hcast 0 0).2, (hcast 0 1).1, (hcast 0 1).2,
       (hcast 1 0).1, (hcast 1 0).2, (hcast 1 1).1, (hcast 1 1).2])

/-- **Coprime-to-6 Exact Identification**: for every `q ≥ 1` with `Nat.Coprime q 6` and every
`(x, y) ∈ ℤ × ℤ`,
`apollonianNoncopLocalDensity0 v₀ x y n q =
  apollonianLocalDensity0 (noncopSpinSign x y • v₀) (noncopSpinCoord x y) n q`. -/
theorem apollonianNoncopLocalDensity0_coprime_six_eq {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (x y n : ℤ) {q : ℕ} (hq : 1 ≤ q) (hcop6 : Nat.Coprime q 6) :
    apollonianNoncopLocalDensity0 v₀ x y n q =
      apollonianLocalDensity0 (noncopSpinSign x y • v₀) (noncopSpinCoord x y) n q := by
  have hodd : Odd q := Nat.coprime_two_left.mp (hcop6.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm
  have : NeZero q := ⟨by omega⟩
  have : Finite (varjuGammaBar q) := finite_varjuGammaBar_of_neZero q
  let : Fintype (varjuGammaBar q) := Fintype.ofFinite _
  rw [apollonianNoncopLocalDensity0_odd_eq hdesc x y n hq hodd,
    apollonianLocalDensity0_eq _ _ n (by omega)]
  unfold apollonianLocalDensity localModularDensity
  rw [Finset.card_univ]
  have htop : varjuGammaBar q = ⊤ := varjuGammaBar_eq_top_of_coprime_six hq hcop6
  let m_q : varjuGammaBar q :=
    ⟨sl2GaussianMod q (noncopSpinMat x y), by rw [htop]; trivial⟩
  have hbij : (∑ γ₀ : varjuGammaBar q,
      let g := (apollonianSpinMod_surjective q γ₀).choose
      ramanujanSum q (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
        (apollonianSpinToSO g *ᵥ v₀) 0 - n)) =
      ∑ γ₀ : varjuGammaBar q,
        ramanujanSum q (apollonianSpinPhase (noncopSpinSign x y • v₀) (noncopSpinCoord x y) q
          (m_q * γ₀) - n) := by
    refine Finset.sum_congr rfl fun γ₀ _ ↦ ?_
    let g := (apollonianSpinMod_surjective q γ₀).choose
    have hg : apollonianSpinMod q g = γ₀ := (apollonianSpinMod_surjective q γ₀).choose_spec
    let g' := (apollonianSpinMod_surjective q (m_q * γ₀)).choose
    have hg' : apollonianSpinMod q g' = m_q * γ₀ :=
      (apollonianSpinMod_surjective q (m_q * γ₀)).choose_spec
    have hdesc_g : descartesForm (apollonianSpinToSO g *ᵥ v₀) = 0 :=
      (apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
        (apollonianSpinToSO_mem_apollonianMonoid g) v₀).trans hdesc
    have h4_lhs : 4 * (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
        (apollonianSpinToSO g *ᵥ v₀) 0) =
        (spinIota4Int ((noncopSpinMat x y).val * g.val.val) *ᵥ (noncopSpinSign x y • v₀))
          (noncopSpinCoord x y) := by
      have h1 := spinIota4Int_noncopSpinMat_mulVec x y hdesc_g
      have h2 : (4 : ℤ) • apollonianSpinToSO g = spinIota4Int g.val.val :=
        four_smul_apollonianSpinToSO g
      have h3 : 4 * (spinIota4Int (noncopSpinMat x y).val *ᵥ
          (noncopSpinSign x y • (apollonianSpinToSO g *ᵥ v₀))) (noncopSpinCoord x y) =
          4 * (spinIota4Int ((noncopSpinMat x y).val * g.val.val) *ᵥ (noncopSpinSign x y • v₀))
            (noncopSpinCoord x y) := by
        rw [← Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        have h4s : (4 : ℤ) • (spinIota4Int (noncopSpinMat x y).val * apollonianSpinToSO g) =
            (4 : ℤ) • spinIota4Int ((noncopSpinMat x y).val * g.val.val) := by
          rw [← Matrix.mul_smul, h2, ← spinIota4Int_mul]
        have hmul := congrArg (fun M ↦ (M *ᵥ (noncopSpinSign x y • v₀)) (noncopSpinCoord x y)) h4s
        simpa only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] using hmul
      omega
    have h4_rhs : 4 * apollonianSpinPhase (noncopSpinSign x y • v₀) (noncopSpinCoord x y) q
        (m_q * γ₀) =
        (spinIota4Int g'.val.val *ᵥ (noncopSpinSign x y • v₀)) (noncopSpinCoord x y) := by
      change 4 * (apollonianSpinToSO g' *ᵥ (noncopSpinSign x y • v₀)) (noncopSpinCoord x y) = _
      have h2 : (4 : ℤ) • apollonianSpinToSO g' = spinIota4Int g'.val.val :=
        four_smul_apollonianSpinToSO g'
      have := congrArg (fun M ↦ (M *ᵥ (noncopSpinSign x y • v₀)) (noncopSpinCoord x y)) h2
      simpa only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] using this
    have hmod_mat : ((noncopSpinMat x y).val * g.val.val).map (gaussianToZiMod q) =
        g'.val.val.map (gaussianToZiMod q) := by
      have h1 : sl2GaussianMod q (noncopSpinMat x y * g.val) = sl2GaussianMod q g'.val := by
        rw [map_mul]
        have hg_val : sl2GaussianMod q g.val = γ₀.val := congrArg Subtype.val hg
        have hg'_val : sl2GaussianMod q g'.val = m_q.val * γ₀.val := congrArg Subtype.val hg'
        rw [hg_val, hg'_val]
      simpa [sl2GaussianMod] using congrArg Subtype.val h1
    have h4_congr : 4 * (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
        (apollonianSpinToSO g *ᵥ v₀) 0) ≡
        4 * apollonianSpinPhase (noncopSpinSign x y • v₀) (noncopSpinCoord x y) q
          (m_q * γ₀) [ZMOD q] := by
      rw [h4_lhs, h4_rhs]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hent := fun c ↦ spinIota4Int_modEq_of_sl2GaussianMod_eq _ _ hmod_mat
        (noncopSpinCoord x y) c
      exact ((((hent 0).mul_right _).add ((hent 1).mul_right _)).add
        ((hent 2).mul_right _)).add ((hent 3).mul_right _)
    have hcop4q : IsCoprime (4 : ℤ) (q : ℤ) := by
      exact_mod_cast (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr hodd)).isCoprime
    have hcongr : parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
        (apollonianSpinToSO g *ᵥ v₀) 0 ≡
        apollonianSpinPhase (noncopSpinSign x y • v₀) (noncopSpinCoord x y) q
          (m_q * γ₀) [ZMOD q] := by
      rw [Int.modEq_iff_dvd] at h4_congr ⊢
      have h4_sub : (q : ℤ) ∣ 4 * (apollonianSpinPhase (noncopSpinSign x y • v₀)
          (noncopSpinCoord x y) q (m_q * γ₀) -
          (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
            (apollonianSpinToSO g *ᵥ v₀) 0)) := by
        simpa only [mul_sub] using h4_congr
      exact hcop4q.symm.dvd_of_dvd_mul_left h4_sub
    exact ramanujanSum_modEq hq (hcongr.sub_right n)
  have hshift := Equiv.sum_comp (Equiv.mulLeft m_q)
    (fun γ₀ : varjuGammaBar q ↦ ramanujanSum q
      (apollonianSpinPhase (noncopSpinSign x y • v₀) (noncopSpinCoord x y) q γ₀ - n))
  rw [hbij]
  push_cast
  exact congrArg _ hshift

/-! ### 4. 3-Adic and 2-Adic Prime-Power Vanishing via Congruence Kernel Normality -/

/-- The 6 basis matrices of $\mathfrak{sl}_2(\mathbb{Z}[i])$. -/
@[expose] def ncSl2Basis : Fin 6 → Matrix (Fin 2) (Fin 2) GaussianInt
  | 0 => !![1, 0; 0, -1]
  | 1 => !![⟨0, 1⟩, 0; 0, ⟨0, -1⟩]
  | 2 => !![0, 1; 0, 0]
  | 3 => !![0, ⟨0, 1⟩; 0, 0]
  | 4 => !![0, 0; 1, 0]
  | 5 => !![0, 0; ⟨0, 1⟩, 0]

/-- The 6 exact Lie-algebra derivative matrices
$J \cdot D_{X_m} \cdot (4 J^{-1}) \in M_4(\mathbb{Z})$ for `spinIota4Int`. -/
@[expose] def ncLieMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![4, 4, -4, 4; 4, 4, -4, 4; 0, 0, -8, -8; 0, 0, 0, 0]
  | 1 => !![-4, 4, 0, -8; -4, 4, 0, 8; -4, 4, 0, 0; 4, -4, 0, 0]
  | 2 => !![0, 0, 2, -2; 0, 0, 2, -2; 0, 0, 2, 2; 0, 0, -2, -2]
  | 3 => !![2, -2, 2, 2; 2, -2, -2, -2; 0, 0, 0, 0; 0, 0, 0, 0]
  | 4 => !![4, 4, -2, 2; 4, 4, -2, 2; 4, 4, -2, -10; -4, -4, 2, -6]
  | 5 => !![-6, -2, 2, -6; 2, 6, -2, 6; -8, 8, 0, 0; 0, 0, 0, 0]

private def ncSpinD : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -2]
  | 1 => !![0, 0, 0, 0; 0, 0, -2, 0; 0, 2, 0, 0; 0, 0, 0, 0]
  | 2 => !![0, 1, 0, 0; 0, 0, 0, -2; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3 => !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, -2; 0, 0, 0, 0]
  | 4 => !![0, 0, 0, 0; 2, 0, 0, 0; 0, 0, 0, 0; 0, -1, 0, 0]
  | 5 => !![0, 0, 0, 0; 0, 0, 0, 0; -2, 0, 0, 0; 0, 0, 1, 0]

private lemma spinConjJ_mul_ncSpinD_mul_inv4 (m : Fin 6) :
    spinConjJ * ncSpinD m * spinConjJInv4 = ncLieMat m := by
  fin_cases m <;> decide

private lemma spinIota0Int_ncBasis_linear (m : Fin 6) (t : ℤ) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℤ,
      spinIota0Int (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) =
        1 + t • ncSpinD m + (t ^ 2) • Q := by
  have h0 : ∀ m' : Fin 6, ∃ Q : Matrix (Fin 4) (Fin 4) ℤ,
      ∀ t' : ℤ, spinIota0Int (1 + (⟨t', 0⟩ : GaussianInt) • ncSl2Basis m') =
        1 + t' • ncSpinD m' + (t' ^ 2) • Q := by
    intro m'
    fin_cases m'
    · refine ⟨!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1], fun t' ↦ ?_⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [spinIota0Int, ncSl2Basis, ncSpinD, Matrix.add_apply] <;> ring
    · refine ⟨!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1], fun t' ↦ ?_⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [spinIota0Int, ncSl2Basis, ncSpinD, Matrix.add_apply] <;> ring
    · refine ⟨!![0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], fun t' ↦ ?_⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [spinIota0Int, ncSl2Basis, ncSpinD, Matrix.add_apply] <;> ring
    · refine ⟨!![0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], fun t' ↦ ?_⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [spinIota0Int, ncSl2Basis, ncSpinD, Matrix.add_apply] <;> ring
    · refine ⟨!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0], fun t' ↦ ?_⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [spinIota0Int, ncSl2Basis, ncSpinD, Matrix.add_apply] <;> ring
    · refine ⟨!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0], fun t' ↦ ?_⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [spinIota0Int, ncSl2Basis, ncSpinD, Matrix.add_apply] <;> ring
  obtain ⟨Q, hQ⟩ := h0 m
  exact ⟨Q, hQ t⟩

/-- For every nonzero isotropic vector `v mod 3` and every coordinate `i`, at least one of the 6
Lie-algebra derivatives `(ncLieMat m *ᵥ v) i` is not divisible by `3`. -/
private lemma descartes_p3_ncLie_not_dvd (v : Fin 4 → ℤ) (hdesc : descartesForm v = 0)
    (hprim : ∃ j : Fin 4, ¬ (3 : ℤ) ∣ v j) (i : Fin 4) :
    ∃ m : Fin 6, ¬ (3 : ℤ) ∣ (ncLieMat m *ᵥ v) i := by
  have hfin : ∀ (a0 a1 a2 a3 : ZMod 3) (i0 : Fin 4),
      (a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) →
      2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2) - (a0 + a1 + a2 + a3) ^ 2 = 0 →
      ∃ m : Fin 6,
        ((ncLieMat m i0 0 : ZMod 3) * a0 + (ncLieMat m i0 1 : ZMod 3) * a1 +
         (ncLieMat m i0 2 : ZMod 3) * a2 + (ncLieMat m i0 3 : ZMod 3) * a3) ≠ 0 := by
    decide
  have hnz : (v 0 : ZMod 3) ≠ 0 ∨ (v 1 : ZMod 3) ≠ 0 ∨ (v 2 : ZMod 3) ≠ 0 ∨ (v 3 : ZMod 3) ≠ 0 := by
    obtain ⟨j, hj⟩ := hprim
    have hjz : (v j : ZMod 3) ≠ 0 := fun h ↦ hj ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
    fin_cases j
    · exact Or.inl hjz
    · exact Or.inr (Or.inl hjz)
    · exact Or.inr (Or.inr (Or.inl hjz))
    · exact Or.inr (Or.inr (Or.inr hjz))
  have hd3 : 2 * ((v 0 : ZMod 3) ^ 2 + (v 1 : ZMod 3) ^ 2 + (v 2 : ZMod 3) ^ 2 +
      (v 3 : ZMod 3) ^ 2) - ((v 0 : ZMod 3) + (v 1 : ZMod 3) + (v 2 : ZMod 3) +
      (v 3 : ZMod 3)) ^ 2 = 0 := by
    have h0 : ((descartesForm v : ℤ) : ZMod 3) = 0 := by rw [hdesc]; simp
    simpa only [descartesForm, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
      Int.cast_ofNat] using h0
  obtain ⟨m, hm⟩ := hfin (v 0 : ZMod 3) (v 1 : ZMod 3) (v 2 : ZMod 3) (v 3 : ZMod 3) i hnz hd3
  refine ⟨m, fun hdvd ↦ hm ?_⟩
  have hz : (((ncLieMat m *ᵥ v) i : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hdvd
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Int.cast_add, Int.cast_mul] using hz

/-- Infinitesimal shift matrix `U⁻¹ * (1 + t • X_m) * U` reduced mod `N`. -/
@[expose] def ncShiftMat (N : ℕ) (t : ℤ) (m : Fin 6) : Matrix (Fin 2) (Fin 2) (ZiMod N) :=
  (varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) * varjuConjU).map
    (gaussianToZiMod N)

lemma ncShiftMat_det (N : ℕ) (t : ℤ) (ht2 : (N : ℤ) ∣ t ^ 2) (m : Fin 6) :
    (ncShiftMat N t m).det = 1 := by
  have hdet_int : (varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) * varjuConjU).det =
      1 + (⟨t ^ 2, 0⟩ : GaussianInt) * (ncSl2Basis m).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (varjuConjUInv.det), mul_assoc,
      ← Matrix.det_mul, varjuConjUInv_mul, Matrix.det_one, mul_one]
    fin_cases m
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]; ext <;> simp [ncSl2Basis]; ring
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]; ext <;> simp [ncSl2Basis]; ring
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]; ext <;> simp [ncSl2Basis]
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]; ext <;> simp [ncSl2Basis]
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]; ext <;> simp [ncSl2Basis]
    · rw [Matrix.det_fin_two, Matrix.det_fin_two]; ext <;> simp [ncSl2Basis]
  have hdet_map : (ncShiftMat N t m).det =
      gaussianToZiMod N
        (varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) * varjuConjU).det := by
    unfold ncShiftMat; exact (RingHom.map_det (gaussianToZiMod N) _).symm
  rw [hdet_map, hdet_int, map_add, map_one, map_mul]
  have ht2z : gaussianToZiMod N ⟨t ^ 2, 0⟩ = 0 := by
    ext
    · simp only [gaussianToZiMod, ZiMod.zero_re]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (t ^ 2) N).mpr ht2
    · simp [gaussianToZiMod]
  rw [ht2z, zero_mul, add_zero]

lemma ncShiftMat_red {d N : ℕ} (hd : d ∣ N) (t : ℤ) (htd : (d : ℤ) ∣ t) (m : Fin 6) :
    (ncShiftMat N t m).map (ziModReduce hd) = 1 := by
  have hzero : gaussianToZiMod d ⟨t, 0⟩ = 0 := by
    ext
    · simp only [gaussianToZiMod, ZiMod.zero_re]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd t d).mpr htd
    · simp [gaussianToZiMod]
  have hcomp : ∀ A : Matrix (Fin 2) (Fin 2) GaussianInt,
      (A.map (gaussianToZiMod N)).map (ziModReduce hd) = A.map (gaussianToZiMod d) := by
    intro A
    ext r c <;> simp [ziModReduce, gaussianToZiMod, ZMod.cast_intCast hd]
  have hmid : (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m).map (gaussianToZiMod d) = 1 := by
    ext r c
    · simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
        map_mul, hzero, zero_mul, add_zero]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc]
    · simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
        map_mul, hzero, zero_mul, add_zero]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc]
  unfold ncShiftMat
  rw [hcomp, Matrix.map_mul, Matrix.map_mul, hmid, Matrix.mul_one, ← Matrix.map_mul,
    varjuConjUInv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Linearized `spinIota4Int` expansion for left-multiplication by `U⁻¹ (1 + t X_m) U`:
`spinIota4Int (U⁻¹ (1 + t X_m) U * A)` equals
`4 • A + t • (ncLieMat m * A) + t ^ 2 • Q'`. -/
lemma spinIota4Int_ncShift_mulVec (m : Fin 6) (t : ℤ)
    (A : Matrix (Fin 4) (Fin 4) ℤ) (g : Matrix (Fin 2) (Fin 2) GaussianInt)
    (hA : (4 : ℤ) • A = spinIota4Int g) (v : Fin 4 → ℤ) :
    ∃ w₂ : Fin 4 → ℤ,
      spinIota4Int ((varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) *
          varjuConjU) * g) *ᵥ v =
        (4 : ℤ) • (A *ᵥ v) + t • (ncLieMat m *ᵥ (A *ᵥ v)) + (t ^ 2) • w₂ := by
  obtain ⟨Q, hQ⟩ := spinIota0Int_ncBasis_linear m t
  refine ⟨(spinConjJ * Q * spinConjJInv4) *ᵥ (A *ᵥ v), ?_⟩
  have hmat : spinIota4Int ((varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) *
      varjuConjU) * g) =
      (4 : ℤ) • A + t • (ncLieMat m * A) + (t ^ 2) • ((spinConjJ * Q * spinConjJInv4) * A) := by
    have h4mul : (4 : ℤ) • spinIota4Int ((varjuConjUInv *
        (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) * varjuConjU) * g) =
        spinIota4Int (varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) * varjuConjU) *
          spinIota4Int g := spinIota4Int_mul _ _
    have hconj : varjuConjU * (varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) *
        varjuConjU) * varjuConjUInv = 1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m := by
      calc varjuConjU * (varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) *
            varjuConjU) * varjuConjUInv
          = (varjuConjU * varjuConjUInv) * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) *
            (varjuConjU * varjuConjUInv) := by simp only [Matrix.mul_assoc]
        _ = 1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m := by
            rw [varjuConjU_mul_inv, Matrix.one_mul, Matrix.mul_one]
    have hshift : spinIota4Int (varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) *
        varjuConjU) =
        (4 : ℤ) • 1 + t • ncLieMat m + (t ^ 2) • (spinConjJ * Q * spinConjJInv4) := by
      unfold spinIota4Int
      rw [hconj, hQ, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_one, spinConjJ_mul_inv4, Matrix.mul_smul, Matrix.smul_mul,
        spinConjJ_mul_ncSpinD_mul_inv4, Matrix.mul_smul, Matrix.smul_mul]
    rw [hshift, ← hA, Matrix.mul_smul] at h4mul
    ext r c
    have hrc := congrFun (congrFun h4mul r) c
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, smul_eq_mul] at hrc ⊢
    omega
  rw [hmat, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private lemma sl2ZiProj3_one_eq_reduce {k : ℕ} (hk : 1 ≤ k)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (3 ^ k))) :
    sl2ZiProj3 hk g = sl2ZiReduce (dvd_pow_self 3 (by omega : k ≠ 0)) g := by
  apply Subtype.ext
  ext r c
  · exact RingHom.congr_fun (Subsingleton.elim _ _) (g.val r c).re
  · exact RingHom.congr_fun (Subsingleton.elim _ _) (g.val r c).im

private def ncShiftElem3S0 {k : ℕ} (hk : 2 ≤ k) (m : Fin 6) (b : ℕ) :
    SpecialLinearGroup (Fin 2) (ZiMod (3 ^ k)) :=
  let t : ℤ := (b : ℤ) * ((3 ^ (k - 1) : ℕ) : ℤ)
  have ht2 : ((3 ^ k : ℕ) : ℤ) ∣ t ^ 2 := by
    dsimp only [t]; rw [mul_pow]
    refine dvd_mul_of_dvd_right ?_ _
    exact_mod_cast (show 3 ^ k ∣ (3 ^ (k - 1)) ^ 2 by
      rw [← pow_mul]; exact pow_dvd_pow 3 (by omega))
  ⟨ncShiftMat (3 ^ k) t m, ncShiftMat_det (3 ^ k) t ht2 m⟩

private lemma ncShiftElem3S0_proj {k : ℕ} (hk : 2 ≤ k) (m : Fin 6) (b : ℕ) :
    sl2ZiProj3 (by omega : 1 ≤ k) (ncShiftElem3S0 hk m b) = 1 := by
  have hdvd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  rw [sl2ZiProj3_one_eq_reduce (by omega : 1 ≤ k)]
  exact Subtype.ext (ncShiftMat_red hdvd3 _ (dvd_mul_of_dvd_right
    (by exact_mod_cast (dvd_pow_self 3 (by omega : k - 1 ≠ 0))) _) m)

/-- Conjugated 3-adic infinitesimal shift element in `varjuGammaBar (3 ^ k)`. -/
private def ncShiftElem3 {k : ℕ} (hk : 2 ≤ k) (x y : ℤ) (m : Fin 6) (b : ℕ) :
    varjuGammaBar (3 ^ k) :=
  let h3k_odd : Odd (3 ^ k) := (by decide : Odd 3).pow
  let Mq : SpecialLinearGroup (Fin 2) (ZiMod (3 ^ k)) :=
    sl2GaussianMod (3 ^ k) (noncopSpinMat x y)
  let s_conj : SpecialLinearGroup (Fin 2) (ZiMod (3 ^ k)) :=
    Mq⁻¹ * ncShiftElem3S0 hk m b * Mq
  have hred_conj : sl2ZiProj3 (by omega : 1 ≤ k) s_conj = 1 := by
    dsimp only [s_conj]
    rw [map_mul, map_mul, map_inv, ncShiftElem3S0_proj, mul_one, inv_mul_cancel]
  ⟨s_conj, inVarjuAk_mem_varjuGammaBar_of_odd h3k_odd 3 s_conj
    (lemma_A_4_p3_ker k (by omega) s_conj hred_conj)⟩

private lemma ncShiftElem3_red {k : ℕ} (hk : 2 ≤ k) (x y : ℤ) (m : Fin 6) (b : ℕ) :
    sl2ZiReduce (dvd_pow_self 3 (by omega : k ≠ 0)) (ncShiftElem3 hk x y m b).val = 1 := by
  rw [← sl2ZiProj3_one_eq_reduce (by omega : 1 ≤ k)]
  change sl2ZiProj3 (by omega : 1 ≤ k)
    ((sl2GaussianMod (3 ^ k) (noncopSpinMat x y))⁻¹ * ncShiftElem3S0 hk m b *
      sl2GaussianMod (3 ^ k) (noncopSpinMat x y)) = 1
  rw [map_mul, map_mul, map_inv, ncShiftElem3S0_proj, mul_one, inv_mul_cancel]

lemma four_smul_noncopSpinSO_mul_apollonianSpinToSO (x y : ℤ) (γ : apollonianSpinGroup) :
    (4 : ℤ) • (noncopSpinSO x y * apollonianSpinToSO γ) =
      spinIota4Int ((noncopSpinMat x y).val * γ.val.val) := by
  have h1 : (16 : ℤ) • (noncopSpinSO x y * apollonianSpinToSO γ) =
      (4 : ℤ) • spinIota4Int ((noncopSpinMat x y).val * γ.val.val) := by
    calc (16 : ℤ) • (noncopSpinSO x y * apollonianSpinToSO γ)
        = ((4 : ℤ) • noncopSpinSO x y) * ((4 : ℤ) • apollonianSpinToSO γ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
      _ = spinIota4Int (noncopSpinMat x y).val * spinIota4Int γ.val.val := by
          rw [four_smul_noncopSpinSO, four_smul_apollonianSpinToSO]
      _ = (4 : ℤ) • spinIota4Int ((noncopSpinMat x y).val * γ.val.val) :=
          (spinIota4Int_mul _ _).symm
  ext r c
  have hrc := congrFun (congrFun h1 r) c
  simp only [Matrix.smul_apply, smul_eq_mul] at hrc ⊢
  omega

private lemma nc_pow_three_phase_shift {k : ℕ} (hk : 2 ≤ k)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0) (x y : ℤ) (m : Fin 6)
    (g0 g : varjuGammaBar (3 ^ k))
    (hfib : sl2ZiReduce (dvd_pow_self 3 (by omega : k ≠ 0)) g.val =
      sl2ZiReduce (dvd_pow_self 3 (by omega : k ≠ 0)) g0.val)
    {inv4 : ℤ} (hinv4 : 4 * inv4 ≡ 1 [ZMOD (3 ^ k : ℕ)]) (b : ℕ) :
    let lift0 := (apollonianSpinMod_surjective (3 ^ k) g0).choose
    let v0g := noncopSpinSO x y *ᵥ (apollonianSpinToSO lift0 *ᵥ (noncopSpinSign x y • v₀))
    let c3 := (ncLieMat m *ᵥ v0g) (noncopSpinCoord x y)
    let liftg := (apollonianSpinMod_surjective (3 ^ k) g).choose
    let lifts := (apollonianSpinMod_surjective (3 ^ k) (ncShiftElem3 hk x y m b * g)).choose
    parabolicQuad (apollonianSpinToSO lifts *ᵥ v₀) x y - (apollonianSpinToSO lifts *ᵥ v₀) 0 ≡
      (parabolicQuad (apollonianSpinToSO liftg *ᵥ v₀) x y - (apollonianSpinToSO liftg *ᵥ v₀) 0) +
        (b : ℤ) * (inv4 * c3) * ((3 ^ (k - 1) : ℕ) : ℤ) [ZMOD (3 ^ k : ℕ)] := by
  dsimp only
  have h3k_odd : Odd (3 ^ k) := (by decide : Odd 3).pow
  have hdvd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hcop4_3k : IsCoprime (4 : ℤ) ((3 ^ k : ℕ) : ℤ) := by
    exact_mod_cast (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr h3k_odd)).isCoprime
  let s : ℤ := noncopSpinSign x y
  let i₀ : Fin 4 := noncopSpinCoord x y
  let lift0 := (apollonianSpinMod_surjective (3 ^ k) g0).choose
  have hlift0 : apollonianSpinMod (3 ^ k) lift0 = g0 :=
    (apollonianSpinMod_surjective (3 ^ k) g0).choose_spec
  let v0g : Fin 4 → ℤ := noncopSpinSO x y *ᵥ (apollonianSpinToSO lift0 *ᵥ (s • v₀))
  let c3 : ℤ := (ncLieMat m *ᵥ v0g) i₀
  let liftg := (apollonianSpinMod_surjective (3 ^ k) g).choose
  have hlg : apollonianSpinMod (3 ^ k) liftg = g :=
    (apollonianSpinMod_surjective (3 ^ k) g).choose_spec
  let lifts := (apollonianSpinMod_surjective (3 ^ k) (ncShiftElem3 hk x y m b * g)).choose
  have hls : apollonianSpinMod (3 ^ k) lifts = ncShiftElem3 hk x y m b * g :=
    (apollonianSpinMod_surjective (3 ^ k) (ncShiftElem3 hk x y m b * g)).choose_spec
  let Mq : SpecialLinearGroup (Fin 2) (ZiMod (3 ^ k)) :=
    sl2GaussianMod (3 ^ k) (noncopSpinMat x y)
  let t : ℤ := (b : ℤ) * ((3 ^ (k - 1) : ℕ) : ℤ)
  let S_int : Matrix (Fin 2) (Fin 2) GaussianInt :=
    varjuConjUInv * (1 + (⟨t, 0⟩ : GaussianInt) • ncSl2Basis m) * varjuConjU
  have hmod_mat : ((noncopSpinMat x y).val * lifts.val.val).map (gaussianToZiMod (3 ^ k)) =
      (S_int * ((noncopSpinMat x y).val * liftg.val.val)).map (gaussianToZiMod (3 ^ k)) := by
    have h1 : ((noncopSpinMat x y).val * lifts.val.val).map (gaussianToZiMod (3 ^ k)) =
        (noncopSpinMat x y).val.map (gaussianToZiMod (3 ^ k)) *
          lifts.val.val.map (gaussianToZiMod (3 ^ k)) := Matrix.map_mul
    have h2 : (S_int * ((noncopSpinMat x y).val * liftg.val.val)).map (gaussianToZiMod (3 ^ k)) =
        S_int.map (gaussianToZiMod (3 ^ k)) *
          ((noncopSpinMat x y).val.map (gaussianToZiMod (3 ^ k)) *
            liftg.val.val.map (gaussianToZiMod (3 ^ k))) := by
      have ha : (S_int * ((noncopSpinMat x y).val * liftg.val.val)).map (gaussianToZiMod (3 ^ k)) =
          S_int.map (gaussianToZiMod (3 ^ k)) *
            ((noncopSpinMat x y).val * liftg.val.val).map (gaussianToZiMod (3 ^ k)) :=
          Matrix.map_mul
      have hb : ((noncopSpinMat x y).val * liftg.val.val).map (gaussianToZiMod (3 ^ k)) =
          (noncopSpinMat x y).val.map (gaussianToZiMod (3 ^ k)) *
            liftg.val.val.map (gaussianToZiMod (3 ^ k)) := Matrix.map_mul
      rw [ha, hb]
    rw [h1, h2]
    have hl_val : lifts.val.val.map (gaussianToZiMod (3 ^ k)) =
        (ncShiftElem3 hk x y m b).val.val * g.val.val := by
      have := congrArg (fun z : varjuGammaBar (3 ^ k) ↦ z.val.val) hls
      simpa [apollonianSpinMod, sl2GaussianMod] using this
    have hg_val : liftg.val.val.map (gaussianToZiMod (3 ^ k)) = g.val.val := by
      have := congrArg (fun z : varjuGammaBar (3 ^ k) ↦ z.val.val) hlg
      simpa [apollonianSpinMod, sl2GaussianMod] using this
    have hM_val : (noncopSpinMat x y).val.map (gaussianToZiMod (3 ^ k)) = Mq.val := rfl
    have hS_val : S_int.map (gaussianToZiMod (3 ^ k)) = ncShiftMat (3 ^ k) t m := rfl
    rw [hl_val, hg_val, hM_val, hS_val]
    have hshift_val : (ncShiftElem3 hk x y m b).val.val =
        Mq⁻¹.val * ncShiftMat (3 ^ k) t m * Mq.val := rfl
    rw [hshift_val]
    have hMM : Mq.val * Mq⁻¹.val = 1 := by
      change (Mq * Mq⁻¹).val = 1; rw [mul_inv_cancel]; rfl
    calc Mq.val * (Mq⁻¹.val * ncShiftMat (3 ^ k) t m * Mq.val * g.val.val)
        = (Mq.val * Mq⁻¹.val) * ncShiftMat (3 ^ k) t m * (Mq.val * g.val.val) := by
          simp only [Matrix.mul_assoc]
      _ = ncShiftMat (3 ^ k) t m * (Mq.val * g.val.val) := by rw [hMM, Matrix.one_mul]
  have hdesc_s : descartesForm (apollonianSpinToSO lifts *ᵥ v₀) = 0 :=
    (apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
      (apollonianSpinToSO_mem_apollonianMonoid lifts) v₀).trans hdesc
  have hdesc_g : descartesForm (apollonianSpinToSO liftg *ᵥ v₀) = 0 :=
    (apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
      (apollonianSpinToSO_mem_apollonianMonoid liftg) v₀).trans hdesc
  obtain ⟨w₂, hw₂⟩ := spinIota4Int_ncShift_mulVec m t
    (noncopSpinSO x y * apollonianSpinToSO liftg)
    ((noncopSpinMat x y).val * liftg.val.val)
    (four_smul_noncopSpinSO_mul_apollonianSpinToSO x y liftg) (s • v₀)
  have h4_lhs : 4 * (parabolicQuad (apollonianSpinToSO lifts *ᵥ v₀) x y -
      (apollonianSpinToSO lifts *ᵥ v₀) 0) =
      (spinIota4Int ((noncopSpinMat x y).val * lifts.val.val) *ᵥ (s • v₀)) i₀ := by
    rw [← noncopSpinSO_mulVec_coord x y hdesc_s, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      ← four_smul_noncopSpinSO_mul_apollonianSpinToSO x y lifts, Matrix.smul_mulVec]; rfl
  have h4_g : 4 * (parabolicQuad (apollonianSpinToSO liftg *ᵥ v₀) x y -
      (apollonianSpinToSO liftg *ᵥ v₀) 0) =
      (4 : ℤ) * ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)) i₀ := by
    rw [← noncopSpinSO_mulVec_coord x y hdesc_g, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have h4_congr : 4 * (parabolicQuad (apollonianSpinToSO lifts *ᵥ v₀) x y -
      (apollonianSpinToSO lifts *ᵥ v₀) 0) ≡
      4 * (parabolicQuad (apollonianSpinToSO liftg *ᵥ v₀) x y -
        (apollonianSpinToSO liftg *ᵥ v₀) 0) +
        t * (ncLieMat m *ᵥ ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀))) i₀
        [ZMOD (3 ^ k : ℕ)] := by
    rw [h4_lhs]
    have hmod_vec : (spinIota4Int ((noncopSpinMat x y).val * lifts.val.val) *ᵥ (s • v₀)) i₀ ≡
        (spinIota4Int (S_int * ((noncopSpinMat x y).val * liftg.val.val)) *ᵥ (s • v₀)) i₀
          [ZMOD (3 ^ k : ℕ)] := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hent := fun c ↦ spinIota4Int_modEq_of_sl2GaussianMod_eq _ _ hmod_mat i₀ c
      exact ((((hent 0).mul_right _).add ((hent 1).mul_right _)).add
        ((hent 2).mul_right _)).add ((hent 3).mul_right _)
    refine hmod_vec.trans ?_
    have hval := congrFun hw₂ i₀
    dsimp only [S_int]
    rw [hval, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, ← h4_g]
    have ht2_dvd : ((3 ^ k : ℕ) : ℤ) ∣ t ^ 2 * w₂ i₀ := by
      refine dvd_mul_of_dvd_left ?_ _
      dsimp only [t]; rw [mul_pow]; refine dvd_mul_of_dvd_right ?_ _
      exact_mod_cast (show 3 ^ k ∣ (3 ^ (k - 1)) ^ 2 by
        rw [← pow_mul]; exact pow_dvd_pow 3 (by omega))
    exact Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr ht2_dvd)
  have hmod3_g0 : sl2GaussianMod 3 liftg.val = sl2GaussianMod 3 lift0.val := by
    rw [← sl2GaussianMod_reduce_nc hdvd3 liftg.val, ← sl2GaussianMod_reduce_nc hdvd3 lift0.val]
    have hlg_v : sl2GaussianMod (3 ^ k) liftg.val = g.val := congrArg Subtype.val hlg
    have hl0_v : sl2GaussianMod (3 ^ k) lift0.val = g0.val := congrArg Subtype.val hlift0
    rw [hlg_v, hl0_v, hfib]
  have hc3_congr : (ncLieMat m *ᵥ ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)))
      i₀ ≡ c3 [ZMOD 3] := by
    have hcurv : ∀ l : Fin 4,
        ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)) l ≡ v0g l [ZMOD 3] := by
      intro l
      dsimp only [v0g]
      rw [← Matrix.mulVec_mulVec (s • v₀) (noncopSpinSO x y) (apollonianSpinToSO liftg)]
      have hso : ∀ j : Fin 4, (apollonianSpinToSO liftg *ᵥ (s • v₀)) j ≡
          (apollonianSpinToSO lift0 *ᵥ (s • v₀)) j [ZMOD 3] :=
        fun j ↦ apollonianSpinToSO_curv_modEq_odd_nc (by decide : Odd 3) (s • v₀)
          liftg lift0 hmod3_g0 j
      change (∑ j : Fin 4, noncopSpinSO x y l j * (apollonianSpinToSO liftg *ᵥ (s • v₀)) j) ≡
          (∑ j : Fin 4, noncopSpinSO x y l j * (apollonianSpinToSO lift0 *ᵥ (s • v₀)) j) [ZMOD 3]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      exact ((((hso 0).mul_left _).add ((hso 1).mul_left _)).add
        ((hso 2).mul_left _)).add ((hso 3).mul_left _)
    change (∑ j : Fin 4, ncLieMat m i₀ j *
        ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)) j) ≡
        (∑ j : Fin 4, ncLieMat m i₀ j * v0g j) [ZMOD 3]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    exact ((((hcurv 0).mul_left _).add ((hcurv 1).mul_left _)).add
      ((hcurv 2).mul_left _)).add ((hcurv 3).mul_left _)
  have ht_c3 : t * (ncLieMat m *ᵥ ((noncopSpinSO x y * apollonianSpinToSO liftg) *ᵥ (s • v₀)))
      i₀ ≡ t * c3 [ZMOD (3 ^ k : ℕ)] := by
    rw [Int.modEq_iff_dvd] at hc3_congr ⊢
    obtain ⟨r, hr⟩ := hc3_congr
    refine ⟨(b : ℤ) * r, ?_⟩
    dsimp only [t]
    have h3k_eq : ((3 ^ k : ℕ) : ℤ) = 3 * ((3 ^ (k - 1) : ℕ) : ℤ) := by
      have : 3 ^ k = 3 * 3 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [h3k_eq]
    linear_combination ((b : ℤ) * ((3 ^ (k - 1) : ℕ) : ℤ)) * hr
  have h4_rhs_congr : t * c3 ≡ 4 * ((b : ℤ) * (inv4 * c3) * ((3 ^ (k - 1) : ℕ) : ℤ))
      [ZMOD (3 ^ k : ℕ)] := by
    have h1 := hinv4.symm.mul_right ((b : ℤ) * c3 * ((3 ^ (k - 1) : ℕ) : ℤ))
    rw [show 1 * ((b : ℤ) * c3 * ((3 ^ (k - 1) : ℕ) : ℤ)) = t * c3 by dsimp only [t]; ring,
      show 4 * inv4 * ((b : ℤ) * c3 * ((3 ^ (k - 1) : ℕ) : ℤ)) =
        4 * ((b : ℤ) * (inv4 * c3) * ((3 ^ (k - 1) : ℕ) : ℤ)) by ring] at h1
    exact h1
  have h4_all := h4_congr.trans (Int.ModEq.add_left _ (ht_c3.trans h4_rhs_congr))
  rw [← mul_add] at h4_all
  rw [Int.modEq_iff_dvd] at h4_all ⊢
  exact hcop4_3k.symm.dvd_of_dvd_mul_left (by simpa only [mul_sub] using h4_all)

/-- **3-Adic Prime-Power Vanishing for Arbitrary `(x, y) ∈ ℤ × ℤ`**:
for every `k ≥ 2`, primitive Descartes quadruple `v₀` at `3`, and arbitrary `(x, y) ∈ ℤ × ℤ`,
`apollonianNoncopLocalDensity0 v₀ x y n (3 ^ k) = 0`. -/
theorem apollonianNoncopLocalDensity0_pow_three_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (3 : ℤ) ∣ v₀ j) (x y n : ℤ) :
    apollonianNoncopLocalDensity0 v₀ x y n (3 ^ k) = 0 := by
  classical
  have h3k_pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
  have h3k_odd : Odd (3 ^ k) := (by decide : Odd 3).pow
  have : NeZero (3 ^ k) := ⟨by omega⟩
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩
  have : Finite (varjuGammaBar (3 ^ k)) := finite_varjuGammaBar_of_neZero (3 ^ k)
  have : Finite (varjuGammaBar 3) := finite_varjuGammaBar_of_neZero 3
  let : Fintype (varjuGammaBar (3 ^ k)) := Fintype.ofFinite _
  let : Fintype (varjuGammaBar 3) := Fintype.ofFinite _
  rw [apollonianNoncopLocalDensity0_odd_eq hdesc x y n h3k_pos h3k_odd]
  suffices hsum0 : (∑ γ₀ : varjuGammaBar (3 ^ k),
      let g := (apollonianSpinMod_surjective (3 ^ k) γ₀).choose
      ramanujanSum (3 ^ k) (parabolicQuad (apollonianSpinToSO g *ᵥ v₀) x y -
        (apollonianSpinToSO g *ᵥ v₀) 0 - n)) = 0 by
    rw [hsum0, mul_zero]
  have hdvd3 : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  let red3 : varjuGammaBar (3 ^ k) → varjuGammaBar 3 := fun g ↦
    ⟨sl2ZiReduce hdvd3 g.val, sl2ZiReduce_mem_varjuGammaBar hdvd3 g.property⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := red3)
    (t := (Finset.univ : Finset (varjuGammaBar 3))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun gbar _ ↦ ?_
  let fib := Finset.univ.filter (fun g : varjuGammaBar (3 ^ k) ↦ red3 g = gbar)
  by_cases hne : fib.Nonempty
  · obtain ⟨g0, hg0⟩ := hne
    have hg0_eq : red3 g0 = gbar := (Finset.mem_filter.mp hg0).2
    let lift0 := (apollonianSpinMod_surjective (3 ^ k) g0).choose
    let s : ℤ := noncopSpinSign x y
    let i₀ : Fin 4 := noncopSpinCoord x y
    let v0g : Fin 4 → ℤ := noncopSpinSO x y *ᵥ (apollonianSpinToSO lift0 *ᵥ (s • v₀))
    have hs_unit : s = 1 ∨ s = -1 := by
      dsimp only [s, noncopSpinSign]; split_ifs <;> simp
    have hv0g_desc : descartesForm v0g = 0 := by
      dsimp only [v0g]
      rw [descartesForm_noncopSpinSO,
        apollonianNoncopPhaseFull_modEq.apollonianMonoid_preserves_descartesForm_loc
          (apollonianSpinToSO_mem_apollonianMonoid lift0)]
      have hds : descartesForm (s • v₀) = s ^ 2 * descartesForm v₀ := by
        simp only [descartesForm, Pi.smul_apply, smul_eq_mul]; ring
      rw [hds, hdesc, mul_zero]
    have hv0g_prim : ∃ j : Fin 4, ¬ (3 : ℤ) ∣ v0g j := by
      apply noncopSpinSO_preserves_prim x y
      have hprim_s : ∃ j : Fin 4, ¬ (3 : ℤ) ∣ (s • v₀) j := by
        obtain ⟨j, hj⟩ := hprim
        refine ⟨j, fun hd ↦ hj ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul] at hd
        rcases hs_unit with hs1 | hs1 <;> rw [hs1] at hd
        · simpa using hd
        · exact dvd_neg.mp (by simpa using hd)
      by_contra hall
      push Not at hall
      obtain ⟨j, hj⟩ := hprim_s
      apply hj
      have hinv : apollonianSpinToSO lift0⁻¹ * apollonianSpinToSO lift0 = 1 := by
        rw [← apollonianSpinToSO_mul, inv_mul_cancel, apollonianSpinToSO_one]
      have hv_eq : s • v₀ =
          apollonianSpinToSO lift0⁻¹ *ᵥ (apollonianSpinToSO lift0 *ᵥ (s • v₀)) := by
        rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      rw [hv_eq]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (hall l) _
    obtain ⟨m, hm⟩ := descartes_p3_ncLie_not_dvd v0g hv0g_desc hv0g_prim i₀
    let c3 : ℤ := (ncLieMat m *ᵥ v0g) i₀
    have hcop4_3k : IsCoprime (4 : ℤ) ((3 ^ k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr h3k_odd)).isCoprime
    obtain ⟨inv4, b4, hinv4_eq⟩ := hcop4_3k
    have hinv4 : 4 * inv4 ≡ 1 [ZMOD (3 ^ k : ℕ)] :=
      Int.modEq_iff_dvd.mpr ⟨b4, by linarith⟩
    have hc3'_ndvd : ¬ (3 : ℤ) ∣ (inv4 * c3) := by
      intro hd
      have h4_inv4 : 4 * inv4 ≡ 1 [ZMOD 3] := hinv4.of_dvd (by exact_mod_cast hdvd3)
      have h3_dvd_c3 : (3 : ℤ) ∣ 4 * (inv4 * c3) := dvd_mul_of_dvd_right hd 4
      have hcongr : 4 * (inv4 * c3) ≡ c3 [ZMOD 3] := by
        have := h4_inv4.mul_right c3
        simpa [mul_assoc] using this
      exact hm (hcongr.dvd_iff.mp h3_dvd_c3)
    set f : varjuGammaBar (3 ^ k) → ℂ := fun g ↦
      let liftg := (apollonianSpinMod_surjective (3 ^ k) g).choose
      ramanujanSum (3 ^ k) (parabolicQuad (apollonianSpinToSO liftg *ᵥ v₀) x y -
        (apollonianSpinToSO liftg *ᵥ v₀) 0 - n)
    set se : ℕ → varjuGammaBar (3 ^ k) := ncShiftElem3 hk x y m
    have hred_shift : ∀ b : ℕ, red3 (se b) = 1 := fun b ↦
      Subtype.ext (ncShiftElem3_red hk x y m b)
    have hbij_b : ∀ b ∈ Finset.range 3, ∑ g ∈ fib, f (se b * g) = ∑ g ∈ fib, f g := by
      intro b _
      refine Finset.sum_bij (fun g _ ↦ se b * g) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro g hg
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hr : red3 (se b * g) = red3 (se b) * red3 g := by
          apply Subtype.ext; exact map_mul (sl2ZiReduce hdvd3) _ _
        rw [hr, hred_shift b, one_mul, hg.2]
      · intro g₁ _ g₂ _ h; exact mul_left_cancel h
      · intro g hg
        refine ⟨(se b)⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hr : red3 ((se b)⁻¹ * g) = (red3 (se b))⁻¹ * red3 g := by
          apply Subtype.ext
          change sl2ZiReduce hdvd3 ((se b).val⁻¹ * g.val) = (sl2ZiReduce hdvd3 (se b).val)⁻¹ * _
          rw [map_mul, map_inv]
        rw [hr, hred_shift b, inv_one, one_mul, hg.2]
    have h3sum : (3 : ℂ) * ∑ g ∈ fib, f g = 0 := by
      calc (3 : ℂ) * ∑ g ∈ fib, f g
          = ∑ b ∈ Finset.range 3, ∑ g ∈ fib, f (se b * g) := by
            rw [Finset.sum_congr rfl fun b hb ↦ hbij_b b hb, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]; norm_cast
        _ = ∑ g ∈ fib, ∑ b ∈ Finset.range 3, f (se b * g) := Finset.sum_comm
        _ = ∑ g ∈ fib, (0 : ℂ) := by
            refine Finset.sum_congr rfl fun g hg ↦ ?_
            have hfib : sl2ZiReduce hdvd3 g.val = sl2ZiReduce hdvd3 g0.val :=
              congrArg Subtype.val ((Finset.mem_filter.mp hg).2.trans hg0_eq.symm)
            have hcongr_b : ∑ b ∈ Finset.range 3, f (se b * g) =
                ∑ b ∈ Finset.range 3,
                  let liftg := (apollonianSpinMod_surjective (3 ^ k) g).choose
                  ramanujanSum (3 ^ k) ((parabolicQuad (apollonianSpinToSO liftg *ᵥ v₀) x y -
                    (apollonianSpinToSO liftg *ᵥ v₀) 0 - n) +
                    (b : ℤ) * (inv4 * c3) * ((3 ^ (k - 1) : ℕ) : ℤ)) := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              refine ramanujanSum_modEq h3k_pos ?_
              have hp := (nc_pow_three_phase_shift hk hdesc x y m g0 g hfib hinv4 b).sub_right n
              have heq : parabolicQuad (apollonianSpinToSO
                    (apollonianSpinMod_surjective (3 ^ k) g).choose *ᵥ v₀) x y -
                  (apollonianSpinToSO (apollonianSpinMod_surjective (3 ^ k) g).choose *ᵥ v₀) 0 +
                  (b : ℤ) * (inv4 * c3) * ((3 ^ (k - 1) : ℕ) : ℤ) - n =
                  (parabolicQuad (apollonianSpinToSO
                    (apollonianSpinMod_surjective (3 ^ k) g).choose *ᵥ v₀) x y -
                  (apollonianSpinToSO (apollonianSpinMod_surjective (3 ^ k) g).choose *ᵥ v₀) 0 -
                  n) + (b : ℤ) * (inv4 * c3) * ((3 ^ (k - 1) : ℕ) : ℤ) := by ring
              rw [heq] at hp
              exact hp
            rw [hcongr_b]
            exact ramanujanSum_prime_pow_shift_sum_eq_zero (p := 3) (k := k)
              (by decide) hk _ (inv4 * c3) hc3'_ndvd
        _ = 0 := Finset.sum_const_zero
    exact (mul_eq_zero.mp h3sum).resolve_left (by norm_num)
  · have hfib_empty : fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change (∑ g ∈ fib, _) = 0
    rw [hfib_empty, Finset.sum_empty]

end Papers.arxiv_1205_4416
