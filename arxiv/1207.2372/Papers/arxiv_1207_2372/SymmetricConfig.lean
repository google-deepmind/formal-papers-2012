module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunhua Deng, Shiqing Zhang, "Planar
   Symmetric Concave Central Configurations in Four-body Problem", arXiv:1207.2372 (v1),
   https://arxiv.org/abs/1207.2372v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NBodyGeometry.PlanarConcave
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Planar Symmetric Concave Four-Body Configurations and Reduced Equations

Formalizes the canonical planar symmetric concave four-body configuration, the Section 2 symmetry
reduction of the central-configuration equations, and the Section 4 auxiliary functions and sign
characterizations from Deng–Zhang (arXiv:1207.2372v1), under standard Lean axioms.

## Main definitions and results

1. **Canonical configuration (`Section 1`)**: `symConfig`, pairwise distances,
   `isCollisionFree_symConfig_iff`, `symConfig_isConcaveFourBodyAt`,
   `symConfig_isConcaveFourBodyConfig`, `barycenter_symConfig_apply_zero`,
   `barycenter_symConfig_apply_one`.
2. **Section 2 coordinate reduction (`Eqs. (1.5), (2.1)–(2.3)`)**: `CoordSystem`,
   `isCentralConfigWith_symConfig_iff_system`, `ReducedSystem`,
   `mass_zero_eq_mass_one_of_isCentralConfigWith`,
   `barycenter_symConfig_apply_zero_of_isCentralConfigWith`,
   `isCentralConfigWith_symConfig_iff_reduced`, `barycenter_symConfig_apply_one_of_reducedSystem`,
   `isCentralConfigWith_symConfig_of_reducedSystem`,
   `isCentralConfigWith_symConfig_iff_exists_reduced`.
3. **Section 4 auxiliary functions and sign criteria (`Eqs. (1.6)–(1.8), (4.4), (4.8)–(4.13)`)**:
   `p1`–`p5`, `cyFormula`, `mass1Formula`, `mass3Formula`, `mass4Formula`, `p5_pos`,
   `p5_mul_sub_cyFormula_eq`, `sub_cyFormula_pos` (proving `t - c_y > 0` directly for `0 < s < t`
   without assuming positive masses), `cyFormula_sub_eq`, `cyFormula_eq_self_iff`, and exact sign
   characterizations `p1_*_iff`, `p2_*_iff`, `p3_*_iff`, `p4_*_iff`.
-/

public section

namespace Papers.arxiv_1207_2372

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.NBodyGeometry

/-! ### Canonical symmetric concave configuration -/

section SymConfig

/-- The canonical planar symmetric four-body configuration with vertices `(-1, 0)`, `(1, 0)`,
`(0, t)`, and `(0, s)` in `EuclideanSpace ℝ (Fin 2)`. -/
def symConfig (s t : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![0, t], WithLp.toLp 2 ![0, s]]

/-- Definitional unfolding of `symConfig`. -/
theorem symConfig_def (s t : ℝ) :
    symConfig s t =
      ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![0, t], WithLp.toLp 2 ![0, s]] := by rfl
/-- First vertex of `symConfig`. -/
@[simp] theorem symConfig_zero (s t : ℝ) : symConfig s t 0 = WithLp.toLp 2 ![-1, 0] := by rfl
/-- Second vertex of `symConfig`. -/
@[simp] theorem symConfig_one (s t : ℝ) : symConfig s t 1 = WithLp.toLp 2 ![1, 0] := by rfl
/-- Third vertex of `symConfig`. -/
@[simp] theorem symConfig_two (s t : ℝ) : symConfig s t 2 = WithLp.toLp 2 ![0, t] := by rfl
/-- Fourth vertex of `symConfig`. -/
@[simp] theorem symConfig_three (s t : ℝ) : symConfig s t 3 = WithLp.toLp 2 ![0, s] := by rfl
/-- First coordinates of the four vertices of `symConfig`. -/
theorem symConfig_apply_zero (s t : ℝ) :
    symConfig s t 0 0 = -1 ∧ symConfig s t 1 0 = 1 ∧
      symConfig s t 2 0 = 0 ∧ symConfig s t 3 0 = 0 := by simp
/-- Second coordinates of the four vertices of `symConfig`. -/
theorem symConfig_apply_one (s t : ℝ) :
    symConfig s t 0 1 = 0 ∧ symConfig s t 1 1 = 0 ∧
      symConfig s t 2 1 = t ∧ symConfig s t 3 1 = s := by simp

private lemma euclidean2_norm_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Distance between vertices `0` and `1` of `symConfig`. -/
theorem norm_symConfig_zero_sub_one (s t : ℝ) : ‖symConfig s t 0 - symConfig s t 1‖ = 2 := by
  rw [euclidean2_norm_sub]; norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
/-- Distance between vertices `1` and `0` of `symConfig`. -/
theorem norm_symConfig_one_sub_zero (s t : ℝ) : ‖symConfig s t 1 - symConfig s t 0‖ = 2 := by
  rw [norm_sub_rev, norm_symConfig_zero_sub_one]
/-- Distance between vertices `0` and `2` of `symConfig`. -/
theorem norm_symConfig_zero_sub_two (s t : ℝ) :
    ‖symConfig s t 0 - symConfig s t 2‖ = Real.sqrt (1 + t ^ 2) := by
  rw [euclidean2_norm_sub]; simp
/-- Distance between vertices `2` and `0` of `symConfig`. -/
theorem norm_symConfig_two_sub_zero (s t : ℝ) :
    ‖symConfig s t 2 - symConfig s t 0‖ = Real.sqrt (1 + t ^ 2) := by
  rw [norm_sub_rev, norm_symConfig_zero_sub_two]
/-- Distance between vertices `1` and `2` of `symConfig`. -/
theorem norm_symConfig_one_sub_two (s t : ℝ) :
    ‖symConfig s t 1 - symConfig s t 2‖ = Real.sqrt (1 + t ^ 2) := by
  rw [euclidean2_norm_sub]; simp
/-- Distance between vertices `2` and `1` of `symConfig`. -/
theorem norm_symConfig_two_sub_one (s t : ℝ) :
    ‖symConfig s t 2 - symConfig s t 1‖ = Real.sqrt (1 + t ^ 2) := by
  rw [norm_sub_rev, norm_symConfig_one_sub_two]
/-- Distance between vertices `0` and `3` of `symConfig`. -/
theorem norm_symConfig_zero_sub_three (s t : ℝ) :
    ‖symConfig s t 0 - symConfig s t 3‖ = Real.sqrt (1 + s ^ 2) := by
  rw [euclidean2_norm_sub]; simp
/-- Distance between vertices `3` and `0` of `symConfig`. -/
theorem norm_symConfig_three_sub_zero (s t : ℝ) :
    ‖symConfig s t 3 - symConfig s t 0‖ = Real.sqrt (1 + s ^ 2) := by
  rw [norm_sub_rev, norm_symConfig_zero_sub_three]
/-- Distance between vertices `1` and `3` of `symConfig`. -/
theorem norm_symConfig_one_sub_three (s t : ℝ) :
    ‖symConfig s t 1 - symConfig s t 3‖ = Real.sqrt (1 + s ^ 2) := by
  rw [euclidean2_norm_sub]; simp
/-- Distance between vertices `3` and `1` of `symConfig`. -/
theorem norm_symConfig_three_sub_one (s t : ℝ) :
    ‖symConfig s t 3 - symConfig s t 1‖ = Real.sqrt (1 + s ^ 2) := by
  rw [norm_sub_rev, norm_symConfig_one_sub_three]
/-- Distance between vertices `2` and `3` of `symConfig`. -/
theorem norm_symConfig_two_sub_three (s t : ℝ) : ‖symConfig s t 2 - symConfig s t 3‖ = |t - s| := by
  rw [euclidean2_norm_sub]; simp [Real.sqrt_sq_eq_abs]
/-- Distance between vertices `3` and `2` of `symConfig`. -/
theorem norm_symConfig_three_sub_two (s t : ℝ) : ‖symConfig s t 3 - symConfig s t 2‖ = |t - s| := by
  rw [norm_sub_rev, norm_symConfig_two_sub_three]
/-- Distance between vertices `2` and `3` of `symConfig` when `s ≤ t`. -/
theorem norm_symConfig_two_sub_three_of_le {s t : ℝ} (hst : s ≤ t) :
    ‖symConfig s t 2 - symConfig s t 3‖ = t - s := by
  rw [norm_symConfig_two_sub_three, abs_of_nonneg (sub_nonneg.mpr hst)]
/-- Distance between vertices `3` and `2` of `symConfig` when `s ≤ t`. -/
theorem norm_symConfig_three_sub_two_of_le {s t : ℝ} (hst : s ≤ t) :
    ‖symConfig s t 3 - symConfig s t 2‖ = t - s := by
  rw [norm_sub_rev, norm_symConfig_two_sub_three_of_le hst]

/-- `symConfig s t` is collision-free if and only if `s ≠ t`. -/
theorem isCollisionFree_symConfig_iff (s t : ℝ) :
    IsCollisionFree (symConfig s t) ↔ s ≠ t := by
  rw [isCollisionFree_iff]
  constructor
  · intro h hst; exact h 2 3 (by decide) (by ext i; fin_cases i <;> simp [hst])
  · intro hst i j hij heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    have hq0 := symConfig_apply_zero s t
    have hq1 := symConfig_apply_one s t
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact hij rfl
    | 0, 1 => rw [hq0.1, hq0.2.1] at h0; norm_num at h0
    | 0, 2 => rw [hq0.1, hq0.2.2.1] at h0; norm_num at h0
    | 0, 3 => rw [hq0.1, hq0.2.2.2] at h0; norm_num at h0
    | 1, 0 => rw [hq0.2.1, hq0.1] at h0; norm_num at h0
    | 1, 2 => rw [hq0.2.1, hq0.2.2.1] at h0; norm_num at h0
    | 1, 3 => rw [hq0.2.1, hq0.2.2.2] at h0; norm_num at h0
    | 2, 0 => rw [hq0.2.2.1, hq0.1] at h0; norm_num at h0
    | 2, 1 => rw [hq0.2.2.1, hq0.2.1] at h0; norm_num at h0
    | 2, 3 => rw [hq1.2.2.1, hq1.2.2.2] at h1; exact hst h1.symm
    | 3, 0 => rw [hq0.2.2.2, hq0.1] at h0; norm_num at h0
    | 3, 1 => rw [hq0.2.2.2, hq0.2.1] at h0; norm_num at h0
    | 3, 2 => rw [hq1.2.2.2, hq1.2.2.1] at h1; exact hst h1

/-- `symConfig s t` is collision-free whenever `s < t`. -/
theorem symConfig_isCollisionFree {s t : ℝ} (hst : s < t) :
    IsCollisionFree (symConfig s t) :=
  (isCollisionFree_symConfig_iff s t).mpr hst.ne

/-- For `0 < s < t`, `symConfig s t` is concave at vertex `3` (the interior axis vertex `(0, s)`).
-/
theorem symConfig_isConcaveFourBodyAt {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    IsConcaveFourBodyAt (symConfig s t) 3 := by
  have ht : 0 < t := hs.trans hst
  rw [isConcaveFourBodyAt_iff_weights]
  refine ⟨?_, ![(1 - s / t) / 2, (1 - s / t) / 2, s / t, 0], rfl, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff]
    intro S w hw_sum hw_v i hi
    let v : Fin 3 → ℝ := fun k ↦ if k ∈ S then w k else 0
    have hv_sum : v 0 + v 1 + v 2 = 0 := by rw [← Fin.sum_univ_three]; simpa [v] using hw_sum
    have hv_lin : ∑ k : Fin 3, v k • (symConfig s t ∘ (3 : Fin 4).succAbove) k = 0 := by
      simpa [v, ite_smul, zero_smul] using hw_v
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hv_lin
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hv_lin
    rw [Fin.sum_univ_three] at h0 h1
    have hs0 : (3 : Fin 4).succAbove 0 = 0 := by decide
    have hs1 : (3 : Fin 4).succAbove 1 = 1 := by decide
    have hs2 : (3 : Fin 4).succAbove 2 = 2 := by decide
    simp only [Function.comp_apply, hs0, hs1, hs2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply, symConfig_zero, symConfig_one, symConfig_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (by linarith : v 2 * t = 0)).resolve_right ht.ne'
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by linarith
    have hvi : v i = 0 := by fin_cases i <;> assumption
    simpa [v, hi] using hvi
  · intro j hj
    have hst1 : s / t < 1 := (div_lt_one ht).mpr hst
    fin_cases j
    · change 0 < (1 - s / t) / 2; linarith
    · change 0 < (1 - s / t) / 2; linarith
    · change 0 < s / t; exact div_pos hs ht
    · exact absurd rfl hj
  · rw [Fin.sum_univ_four]
    change (1 - s / t) / 2 + (1 - s / t) / 2 + s / t + 0 = 1; ring
  · ext k
    rw [Fin.sum_univ_four]
    fin_cases k
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, symConfig_zero, symConfig_one,
        symConfig_two, symConfig_three]
      change (1 - s / t) / 2 * (-1) + (1 - s / t) / 2 * 1 + s / t * 0 + 0 * 0 = 0; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, symConfig_zero, symConfig_one,
        symConfig_two, symConfig_three]
      change (1 - s / t) / 2 * 0 + (1 - s / t) / 2 * 0 + s / t * t + 0 * s = s
      field_simp [ht.ne']; ring

/-- For `0 < s < t`, `symConfig s t` is a concave four-body configuration. -/
theorem symConfig_isConcaveFourBodyConfig {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    IsConcaveFourBodyConfig (symConfig s t) :=
  (symConfig_isConcaveFourBodyAt hs hst).isConcaveFourBodyConfig

/-- First coordinate of the barycenter of `symConfig s t`. -/
theorem barycenter_symConfig_apply_zero (m : Fin 4 → ℝ) (s t : ℝ) :
    barycenter m (symConfig s t) 0 = (m 1 - m 0) / totalMass m := by
  rw [barycenter_def, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, symConfig_zero, symConfig_one,
    symConfig_two, symConfig_three, Matrix.cons_val_zero]; ring

/-- Second coordinate of the barycenter of `symConfig s t`. -/
theorem barycenter_symConfig_apply_one (m : Fin 4 → ℝ) (s t : ℝ) :
    barycenter m (symConfig s t) 1 = (t * m 2 + s * m 3) / totalMass m := by
  rw [barycenter_def, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, symConfig_zero, symConfig_one,
    symConfig_two, symConfig_three, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

end SymConfig

/-! ### Coordinate system and symmetry reduction -/

section SymmetryReduction

/-- The full coordinate system for the four-body central-configuration equations of `symConfig s t`
with center of mass `(cx, cy)`. -/
def CoordSystem (m : Fin 4 → ℝ) (s t lam cx cy : ℝ) : Prop :=
  (2 / (2 : ℝ) ^ 3) * m 1 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
      (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * (1 + cx) ∧
    (-2 / (2 : ℝ) ^ 3) * m 0 + (-1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
      (-1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = -lam * (1 - cx) ∧
    (-1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 0 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 = lam * cx ∧
    (-1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 0 + (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 = lam * cx ∧
    (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * cy ∧
    (-t / Real.sqrt (1 + t ^ 2) ^ 3) * m 0 + (-t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 +
      ((s - t) / (t - s) ^ 3) * m 3 = -lam * (t - cy) ∧
    (-s / Real.sqrt (1 + s ^ 2) ^ 3) * m 0 + (-s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 +
      ((t - s) / (t - s) ^ 3) * m 2 = -lam * (s - cy)

/-- Definitional unfolding of `CoordSystem`. -/
theorem coordSystem_def (m : Fin 4 → ℝ) (s t lam cx cy : ℝ) :
    CoordSystem m s t lam cx cy =
      ((2 / (2 : ℝ) ^ 3) * m 1 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
          (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * (1 + cx) ∧
        (-2 / (2 : ℝ) ^ 3) * m 0 + (-1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
          (-1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = -lam * (1 - cx) ∧
        (-1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 0 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 = lam * cx ∧
        (-1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 0 + (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 = lam * cx ∧
        (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * cy ∧
        (-t / Real.sqrt (1 + t ^ 2) ^ 3) * m 0 + (-t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 +
          ((s - t) / (t - s) ^ 3) * m 3 = -lam * (t - cy) ∧
        (-s / Real.sqrt (1 + s ^ 2) ^ 3) * m 0 + (-s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 +
          ((t - s) / (t - s) ^ 3) * m 2 = -lam * (s - cy)) := by rfl
/-- Characterization of `CoordSystem`. -/
@[simp] theorem coordSystem_iff {m : Fin 4 → ℝ} {s t lam cx cy : ℝ} :
    CoordSystem m s t lam cx cy ↔
      (2 / (2 : ℝ) ^ 3) * m 1 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
          (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * (1 + cx) ∧
        (-2 / (2 : ℝ) ^ 3) * m 0 + (-1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
          (-1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = -lam * (1 - cx) ∧
        (-1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 0 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 = lam * cx ∧
        (-1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 0 + (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 = lam * cx ∧
        (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * cy ∧
        (-t / Real.sqrt (1 + t ^ 2) ^ 3) * m 0 + (-t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 +
          ((s - t) / (t - s) ^ 3) * m 3 = -lam * (t - cy) ∧
        (-s / Real.sqrt (1 + s ^ 2) ^ 3) * m 0 + (-s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 +
          ((t - s) / (t - s) ^ 3) * m 2 = -lam * (s - cy) := by rfl

/-- The reduced four-equation central-configuration system for `symConfig s t` after imposing
reflection symmetry `m 0 = m 1` and `c_x = 0`. -/
def ReducedSystem (m : Fin 4 → ℝ) (s t lam cy : ℝ) : Prop :=
  (2 / (2 : ℝ) ^ 3) * m 1 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
      (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam ∧
    (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * cy ∧
    (-2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 + ((s - t) / (t - s) ^ 3) * m 3 =
      -lam * (t - cy) ∧
    (-2 * s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 + ((t - s) / (t - s) ^ 3) * m 2 =
      -lam * (s - cy)
/-- Definitional unfolding of `ReducedSystem`. -/
theorem reducedSystem_def (m : Fin 4 → ℝ) (s t lam cy : ℝ) :
    ReducedSystem m s t lam cy =
      ((2 / (2 : ℝ) ^ 3) * m 1 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
          (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam ∧
        (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * cy ∧
        (-2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 + ((s - t) / (t - s) ^ 3) * m 3 =
          -lam * (t - cy) ∧
        (-2 * s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 + ((t - s) / (t - s) ^ 3) * m 2 =
          -lam * (s - cy)) := by rfl
/-- Characterization of `ReducedSystem`. -/
@[simp] theorem reducedSystem_iff {m : Fin 4 → ℝ} {s t lam cy : ℝ} :
    ReducedSystem m s t lam cy ↔
      (2 / (2 : ℝ) ^ 3) * m 1 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
          (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam ∧
        (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * cy ∧
        (-2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 + ((s - t) / (t - s) ^ 3) * m 3 =
          -lam * (t - cy) ∧
        (-2 * s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 + ((t - s) / (t - s) ^ 3) * m 2 =
          -lam * (s - cy) := by rfl

private lemma newtonianGrad_symConfig_apply_zero (m : Fin 4 → ℝ) (s t : ℝ) :
    newtonianGrad m (symConfig s t) 0 0 =
        (2 / (2 : ℝ) ^ 3) * m 1 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
          (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 ∧
      newtonianGrad m (symConfig s t) 0 1 =
        (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 := by
  constructor <;> (
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four,
      norm_symConfig_zero_sub_one, norm_symConfig_zero_sub_two, norm_symConfig_zero_sub_three]
    simp; ring)

private lemma newtonianGrad_symConfig_apply_one (m : Fin 4 → ℝ) (s t : ℝ) :
    newtonianGrad m (symConfig s t) 1 0 =
        (-2 / (2 : ℝ) ^ 3) * m 0 + (-1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 +
          (-1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 ∧
      newtonianGrad m (symConfig s t) 1 1 =
        (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 := by
  constructor <;> (
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four,
      norm_symConfig_one_sub_zero, norm_symConfig_one_sub_two, norm_symConfig_one_sub_three]
    simp; ring)

private lemma newtonianGrad_symConfig_apply_two (m : Fin 4 → ℝ) {s t : ℝ} (hst : s ≤ t) :
    newtonianGrad m (symConfig s t) 2 0 =
        (-1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 0 + (1 / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 ∧
      newtonianGrad m (symConfig s t) 2 1 =
        (-t / Real.sqrt (1 + t ^ 2) ^ 3) * m 0 + (-t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 +
          ((s - t) / (t - s) ^ 3) * m 3 := by
  constructor <;> (
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four,
      norm_symConfig_two_sub_zero, norm_symConfig_two_sub_one,
      norm_symConfig_two_sub_three_of_le hst]
    simp; ring)

private lemma newtonianGrad_symConfig_apply_three (m : Fin 4 → ℝ) {s t : ℝ} (hst : s ≤ t) :
    newtonianGrad m (symConfig s t) 3 0 =
        (-1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 0 + (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 ∧
      newtonianGrad m (symConfig s t) 3 1 =
        (-s / Real.sqrt (1 + s ^ 2) ^ 3) * m 0 + (-s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 +
          ((t - s) / (t - s) ^ 3) * m 2 := by
  constructor <;> (
    rw [newtonianGrad_apply_eq_sum_univ, Fin.sum_univ_four,
      norm_symConfig_three_sub_zero, norm_symConfig_three_sub_one,
      norm_symConfig_three_sub_two_of_le hst]
    simp; ring)

private lemma grad_eq_iff_coordSystem {m : Fin 4 → ℝ} {s t lam : ℝ} (hst : s ≤ t)
    (c : EuclideanSpace ℝ (Fin 2)) :
    (∀ k : Fin 4, newtonianGrad m (symConfig s t) k + lam • (symConfig s t k - c) = 0) ↔
      CoordSystem m s t lam (c 0) (c 1) := by
  have hvec : ∀ k : Fin 4,
      (newtonianGrad m (symConfig s t) k + lam • (symConfig s t k - c) = 0) ↔
        newtonianGrad m (symConfig s t) k 0 + lam * (symConfig s t k 0 - c 0) = 0 ∧
          newtonianGrad m (symConfig s t) k 1 + lam * (symConfig s t k 1 - c 1) = 0 := by
    intro k; constructor
    · intro h
      refine ⟨?_, ?_⟩
      · simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      · simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    · rintro ⟨h0, h1⟩; ext j; fin_cases j
      · simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] using h0
      · simpa [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] using h1
  have h0g := newtonianGrad_symConfig_apply_zero m s t
  have h1g := newtonianGrad_symConfig_apply_one m s t
  have h2g := newtonianGrad_symConfig_apply_two m hst
  have h3g := newtonianGrad_symConfig_apply_three m hst
  have hq0 := symConfig_apply_zero s t
  have hq1 := symConfig_apply_one s t
  rw [coordSystem_iff]
  constructor
  · intro h
    have k0 := (hvec 0).mp (h 0); have k1 := (hvec 1).mp (h 1)
    have k2 := (hvec 2).mp (h 2); have k3 := (hvec 3).mp (h 3)
    rw [h0g.1, h0g.2, hq0.1, hq1.1] at k0
    rw [h1g.1, h1g.2, hq0.2.1, hq1.2.1] at k1
    rw [h2g.1, h2g.2, hq0.2.2.1, hq1.2.2.1] at k2
    rw [h3g.1, h3g.2, hq0.2.2.2, hq1.2.2.2] at k3
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7⟩ k
    rw [hvec k]
    match k with
    | 0 => rw [h0g.1, h0g.2, hq0.1, hq1.1]; exact ⟨by linarith, by linarith⟩
    | 1 => rw [h1g.1, h1g.2, hq0.2.1, hq1.2.1]; exact ⟨by linarith, by linarith⟩
    | 2 => rw [h2g.1, h2g.2, hq0.2.2.1, hq1.2.2.1]; exact ⟨by linarith, by linarith⟩
    | 3 => rw [h3g.1, h3g.2, hq0.2.2.2, hq1.2.2.2]; exact ⟨by linarith, by linarith⟩

/-- For `s < t`, `symConfig s t` is a central configuration with multiplier `lam` if and only if
the coordinate system `CoordSystem` holds at the barycenter. -/
theorem isCentralConfigWith_symConfig_iff_system {m : Fin 4 → ℝ} {s t lam : ℝ} (hst : s < t) :
    IsCentralConfigWith m (symConfig s t) lam ↔
      CoordSystem m s t lam (barycenter m (symConfig s t) 0) (barycenter m (symConfig s t) 1) := by
  rw [isCentralConfigWith_iff, and_iff_right (symConfig_isCollisionFree hst)]
  exact grad_eq_iff_coordSystem hst.le (barycenter m (symConfig s t))

/-- Any solution of the coordinate system for `0 < s < t` satisfies `m 0 = m 1`. -/
theorem mass_zero_eq_mass_one_of_coordSystem {m : Fin 4 → ℝ} {s t lam cx cy : ℝ}
    (hs : 0 < s) (hst : s < t) (hsys : CoordSystem m s t lam cx cy) : m 0 = m 1 := by
  rcases coordSystem_iff.mp hsys with ⟨_, _, h3, h4, _, _, _⟩
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hlt : Real.sqrt (1 + s ^ 2) ^ 3 < Real.sqrt (1 + t ^ 2) ^ 3 :=
    pow_lt_pow_left₀ (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)) hrs.le (by decide : 3 ≠ 0)
  have hne : 1 / Real.sqrt (1 + t ^ 2) ^ 3 - 1 / Real.sqrt (1 + s ^ 2) ^ 3 ≠ 0 := by
    linarith [one_div_lt_one_div_of_lt (pow_pos hrs 3) hlt]
  have hprod : (1 / Real.sqrt (1 + t ^ 2) ^ 3 - 1 / Real.sqrt (1 + s ^ 2) ^ 3) *
      (m 1 - m 0) = 0 := by linear_combination h3 - h4
  linarith [(mul_eq_zero.mp hprod).resolve_left hne]

/-- Any solution of the coordinate system with `0 < s < t` and `lam ≠ 0` has `cx = 0`. -/
theorem cx_eq_zero_of_coordSystem {m : Fin 4 → ℝ} {s t lam cx cy : ℝ}
    (hs : 0 < s) (hst : s < t) (hlam : lam ≠ 0) (hsys : CoordSystem m s t lam cx cy) :
    cx = 0 := by
  have hm01 := mass_zero_eq_mass_one_of_coordSystem hs hst hsys
  rcases coordSystem_iff.mp hsys with ⟨_, _, h3, _, _, _, _⟩
  have h0 : lam * cx = 0 := by rw [hm01] at h3; linear_combination -h3
  exact (mul_eq_zero.mp h0).resolve_left hlam

/-- Any central configuration of `symConfig s t` with `0 < s < t` has equal outer base masses
`m 0 = m 1`. -/
theorem mass_zero_eq_mass_one_of_isCentralConfigWith {m : Fin 4 → ℝ} {s t lam : ℝ}
    (hs : 0 < s) (hst : s < t) (hcc : IsCentralConfigWith m (symConfig s t) lam) : m 0 = m 1 :=
  mass_zero_eq_mass_one_of_coordSystem hs hst
    ((isCentralConfigWith_symConfig_iff_system hst).mp hcc)

/-- Any central configuration of `symConfig s t` with `0 < s < t` has barycenter on the axis of
symmetry (`c_x = 0`). -/
theorem barycenter_symConfig_apply_zero_of_isCentralConfigWith {m : Fin 4 → ℝ} {s t lam : ℝ}
    (hs : 0 < s) (hst : s < t) (hcc : IsCentralConfigWith m (symConfig s t) lam) :
    barycenter m (symConfig s t) 0 = 0 := by
  rw [barycenter_symConfig_apply_zero, mass_zero_eq_mass_one_of_isCentralConfigWith hs hst hcc,
    sub_self, zero_div]

private lemma coordSystem_zero_iff_reduced {m : Fin 4 → ℝ} {s t lam cy : ℝ} (hm01 : m 0 = m 1) :
    CoordSystem m s t lam 0 cy ↔ ReducedSystem m s t lam cy := by
  rw [coordSystem_iff, reducedSystem_iff, hm01]
  constructor
  · rintro ⟨h1, _, _, _, h5, h6, h7⟩
    exact ⟨by linear_combination h1, h5, by linear_combination h6, by linear_combination h7⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linear_combination h1, by linear_combination -h1, by ring, by ring, h2,
      by linear_combination h3, by linear_combination h4⟩

/-- Equivalence between `IsCentralConfigWith m (symConfig s t) lam` and the reduced system with
equal base masses `m 0 = m 1` and `cy = barycenter m (symConfig s t) 1`. -/
theorem isCentralConfigWith_symConfig_iff_reduced {m : Fin 4 → ℝ} {s t lam : ℝ}
    (hs : 0 < s) (hst : s < t) :
    IsCentralConfigWith m (symConfig s t) lam ↔
      m 0 = m 1 ∧ ReducedSystem m s t lam (barycenter m (symConfig s t) 1) := by
  rw [isCentralConfigWith_symConfig_iff_system hst]
  constructor
  · intro hsys
    have hm01 := mass_zero_eq_mass_one_of_coordSystem hs hst hsys
    have hcx : barycenter m (symConfig s t) 0 = 0 := by
      rw [barycenter_symConfig_apply_zero, hm01, sub_self, zero_div]
    rw [hcx] at hsys
    exact ⟨hm01, (coordSystem_zero_iff_reduced hm01).mp hsys⟩
  · rintro ⟨hm01, hred⟩
    have hcx : barycenter m (symConfig s t) 0 = 0 := by
      rw [barycenter_symConfig_apply_zero, hm01, sub_self, zero_div]
    rw [hcx]; exact (coordSystem_zero_iff_reduced hm01).mpr hred

/-- Any solution of `ReducedSystem m s t lam cy` with `s < t`, `totalMass m ≠ 0`, `lam ≠ 0`, and
`m 0 = m 1` automatically forces `cy` to equal the second coordinate of the barycenter. -/
theorem barycenter_symConfig_apply_one_of_reducedSystem {m : Fin 4 → ℝ} {s t lam cy : ℝ}
    (hst : s < t) (hM : totalMass m ≠ 0) (hlam : lam ≠ 0) (hm01 : m 0 = m 1)
    (hred : ReducedSystem m s t lam cy) :
    barycenter m (symConfig s t) 1 = cy := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, cy]
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = cy := by simp [c]
  have hgrad : ∀ k : Fin 4,
      newtonianGrad m (symConfig s t) k + lam • (symConfig s t k - c) = 0 := by
    rw [grad_eq_iff_coordSystem hst.le c, hc0, hc1]
    exact (coordSystem_zero_iff_reduced hm01).mpr hred
  have hsum : ∑ k : Fin 4, m k • (lam • (symConfig s t k - c)) = 0 := by
    have h0 : ∑ k : Fin 4,
        m k • (newtonianGrad m (symConfig s t) k + lam • (symConfig s t k - c)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hgrad k, smul_zero]
    simp_rw [smul_add] at h0
    rwa [Finset.sum_add_distrib, sum_smul_newtonianGrad, zero_add] at h0
  have hsum' : lam • (∑ k : Fin 4, m k • symConfig s t k - totalMass m • c) = 0 := by
    rw [← hsum, smul_sub, Finset.smul_sum, totalMass_def, Finset.sum_smul, Finset.smul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_sub, smul_sub, smul_comm lam (m k), smul_comm lam (m k)]
  have heq : ∑ k : Fin 4, m k • symConfig s t k = totalMass m • c :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsum').resolve_left hlam)
  have hb : barycenter m (symConfig s t) = c := by rw [barycenter_def, heq, inv_smul_smul₀ hM]
  rw [hb, hc1]

/-- Sufficient criterion for `symConfig s t` to be a central configuration from `ReducedSystem`
with an arbitrary parameter `cy`. -/
theorem isCentralConfigWith_symConfig_of_reducedSystem {m : Fin 4 → ℝ} {s t lam cy : ℝ}
    (hs : 0 < s) (hst : s < t) (hM : totalMass m ≠ 0) (hlam : lam ≠ 0) (hm01 : m 0 = m 1)
    (hred : ReducedSystem m s t lam cy) :
    IsCentralConfigWith m (symConfig s t) lam := by
  rw [isCentralConfigWith_symConfig_iff_reduced hs hst]
  refine ⟨hm01, ?_⟩
  rwa [barycenter_symConfig_apply_one_of_reducedSystem hst hM hlam hm01 hred]

/-- Bidirectional equivalence between `IsCentralConfigWith m (symConfig s t) lam` and existence of
`cy` satisfying `ReducedSystem m s t lam cy` when `0 < s < t`, `totalMass m ≠ 0`, `lam ≠ 0`. -/
theorem isCentralConfigWith_symConfig_iff_exists_reduced {m : Fin 4 → ℝ} {s t lam : ℝ}
    (hs : 0 < s) (hst : s < t) (hM : totalMass m ≠ 0) (hlam : lam ≠ 0) :
    IsCentralConfigWith m (symConfig s t) lam ↔
      m 0 = m 1 ∧ ∃ cy : ℝ, ReducedSystem m s t lam cy := by
  constructor
  · intro hcc
    obtain ⟨hm01, hred⟩ := (isCentralConfigWith_symConfig_iff_reduced hs hst).mp hcc
    exact ⟨hm01, _, hred⟩
  · rintro ⟨hm01, cy, hred⟩
    exact isCentralConfigWith_symConfig_of_reducedSystem hs hst hM hlam hm01 hred

end SymmetryReduction

/-! ### Auxiliary functions, center-of-mass formula, and sign characterizations -/

noncomputable section AuxiliaryFunctions

/-- First auxiliary sign factor `2 ^ 3 - (√(1 + t ^ 2)) ^ 3`. -/
def p1 (t : ℝ) : ℝ := 2 ^ 3 - Real.sqrt (1 + t ^ 2) ^ 3
/-- Definitional unfolding of `p1`. -/
theorem p1_def : p1 = fun t ↦ 2 ^ 3 - Real.sqrt (1 + t ^ 2) ^ 3 := by rfl
/-- Evaluation formula for `p1`. -/
@[simp] theorem p1_apply (t : ℝ) : p1 t = 2 ^ 3 - Real.sqrt (1 + t ^ 2) ^ 3 := by rfl

/-- Second auxiliary sign factor `(2 / √(1 + s ^ 2)) ^ 3 - (√(1 + t ^ 2) / (t - s)) ^ 3`. -/
def p2 (s t : ℝ) : ℝ :=
  (2 / Real.sqrt (1 + s ^ 2)) ^ 3 - (Real.sqrt (1 + t ^ 2) / (t - s)) ^ 3
/-- Definitional unfolding of `p2`. -/
theorem p2_def :
    p2 = fun s t ↦ (2 / Real.sqrt (1 + s ^ 2)) ^ 3 - (Real.sqrt (1 + t ^ 2) / (t - s)) ^ 3 := by
  rfl
/-- Evaluation formula for `p2`. -/
@[simp] theorem p2_apply (s t : ℝ) :
    p2 s t = (2 / Real.sqrt (1 + s ^ 2)) ^ 3 - (Real.sqrt (1 + t ^ 2) / (t - s)) ^ 3 := by rfl

/-- Third auxiliary sign factor `(√(1 + s ^ 2)) ^ 3 - 2 ^ 3`. -/
def p3 (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2) ^ 3 - 2 ^ 3
/-- Definitional unfolding of `p3`. -/
theorem p3_def : p3 = fun s ↦ Real.sqrt (1 + s ^ 2) ^ 3 - 2 ^ 3 := by rfl
/-- Evaluation formula for `p3`. -/
@[simp] theorem p3_apply (s : ℝ) : p3 s = Real.sqrt (1 + s ^ 2) ^ 3 - 2 ^ 3 := by rfl

/-- Fourth auxiliary sign factor `(√(1 + s ^ 2)) ^ 3 - (t - s) ^ 3`. -/
def p4 (s t : ℝ) : ℝ := Real.sqrt (1 + s ^ 2) ^ 3 - (t - s) ^ 3
/-- Definitional unfolding of `p4`. -/
theorem p4_def : p4 = fun s t ↦ Real.sqrt (1 + s ^ 2) ^ 3 - (t - s) ^ 3 := by rfl
/-- Evaluation formula for `p4`. -/
@[simp] theorem p4_apply (s t : ℝ) : p4 s t = Real.sqrt (1 + s ^ 2) ^ 3 - (t - s) ^ 3 := by rfl

/-- Fifth auxiliary factor
`(t - s) / (t - s) ^ 3 + s / (√(1 + s ^ 2)) ^ 3 - t / (√(1 + t ^ 2)) ^ 3`,
serving as the denominator in the explicit formula for `c_y`. -/
def p5 (s t : ℝ) : ℝ :=
  (t - s) / (t - s) ^ 3 + s / Real.sqrt (1 + s ^ 2) ^ 3 - t / Real.sqrt (1 + t ^ 2) ^ 3
/-- Definitional unfolding of `p5`. -/
theorem p5_def :
    p5 = fun s t ↦
      (t - s) / (t - s) ^ 3 + s / Real.sqrt (1 + s ^ 2) ^ 3 - t / Real.sqrt (1 + t ^ 2) ^ 3 := by
  rfl
/-- Evaluation formula for `p5`. -/
@[simp] theorem p5_apply (s t : ℝ) :
    p5 s t =
      (t - s) / (t - s) ^ 3 + s / Real.sqrt (1 + s ^ 2) ^ 3 - t / Real.sqrt (1 + t ^ 2) ^ 3 := by
  rfl

/-- Explicit vertical barycenter coordinate `c_y` determined by the reduced system when `c ≠ q₃`.
-/
def cyFormula (s t : ℝ) : ℝ :=
  (t * s / Real.sqrt (1 + s ^ 2) ^ 3 - t * s / Real.sqrt (1 + t ^ 2) ^ 3) / p5 s t
/-- Definitional unfolding of `cyFormula`. -/
theorem cyFormula_def :
    cyFormula = fun s t ↦
      (t * s / Real.sqrt (1 + s ^ 2) ^ 3 - t * s / Real.sqrt (1 + t ^ 2) ^ 3) / p5 s t := by rfl
/-- Evaluation formula for `cyFormula`. -/
@[simp] theorem cyFormula_apply (s t : ℝ) :
    cyFormula s t =
      (t * s / Real.sqrt (1 + s ^ 2) ^ 3 - t * s / Real.sqrt (1 + t ^ 2) ^ 3) / p5 s t := by rfl

/-- Explicit mass formula for the symmetric outer vertices `q₀` and `q₁`. -/
def mass1Formula (lam s t : ℝ) : ℝ :=
  lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
    (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) *
    (((t - s) ^ 3 - Real.sqrt (1 + s ^ 2) ^ 3) / p2 s t)
/-- Definitional unfolding of `mass1Formula`. -/
theorem mass1Formula_def :
    mass1Formula = fun lam s t ↦
      lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
        (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) *
        (((t - s) ^ 3 - Real.sqrt (1 + s ^ 2) ^ 3) / p2 s t) := by rfl
/-- Evaluation formula for `mass1Formula`. -/
@[simp] theorem mass1Formula_apply (lam s t : ℝ) :
    mass1Formula lam s t =
      lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
        (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) *
        (((t - s) ^ 3 - Real.sqrt (1 + s ^ 2) ^ 3) / p2 s t) := by rfl
/-- Rewriting `mass1Formula` in terms of `-p4 / p2`. -/
theorem mass1Formula_eq_neg_p4 (lam s t : ℝ) :
    mass1Formula lam s t =
      -lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
        (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) * (p4 s t / p2 s t) := by
  rw [mass1Formula_apply, p4_apply]; ring

/-- Explicit mass formula for the top axis vertex `q₂ = (0, t)`. -/
def mass3Formula (lam s t : ℝ) : ℝ :=
  (lam * s * Real.sqrt (1 + t ^ 2) ^ 3 / (Real.sqrt (1 + s ^ 2) ^ 6 * (t - s) ^ 3)) *
    ((p3 s * p4 s t) / (p5 s t * p2 s t))
/-- Definitional unfolding of `mass3Formula`. -/
theorem mass3Formula_def :
    mass3Formula = fun lam s t ↦
      (lam * s * Real.sqrt (1 + t ^ 2) ^ 3 / (Real.sqrt (1 + s ^ 2) ^ 6 * (t - s) ^ 3)) *
        ((p3 s * p4 s t) / (p5 s t * p2 s t)) := by rfl
/-- Evaluation formula for `mass3Formula`. -/
@[simp] theorem mass3Formula_apply (lam s t : ℝ) :
    mass3Formula lam s t =
      (lam * s * Real.sqrt (1 + t ^ 2) ^ 3 / (Real.sqrt (1 + s ^ 2) ^ 6 * (t - s) ^ 3)) *
        ((p3 s * p4 s t) / (p5 s t * p2 s t)) := by rfl

/-- Explicit mass formula for the interior axis vertex `q₃ = (0, s)`. -/
def mass4Formula (lam s t : ℝ) : ℝ :=
  (lam * (t - cyFormula s t) / (t - s)) * (p1 t / p2 s t)
/-- Definitional unfolding of `mass4Formula`. -/
theorem mass4Formula_def :
    mass4Formula = fun lam s t ↦
      (lam * (t - cyFormula s t) / (t - s)) * (p1 t / p2 s t) := by rfl
/-- Evaluation formula for `mass4Formula`. -/
@[simp] theorem mass4Formula_apply (lam s t : ℝ) :
    mass4Formula lam s t =
      (lam * (t - cyFormula s t) / (t - s)) * (p1 t / p2 s t) := by rfl

/-- For all `0 < s < t`, the denominator factor `p5 s t` is strictly positive. -/
theorem p5_pos {s t : ℝ} (hs : 0 < s) (hst : s < t) : 0 < p5 s t := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hts_lt_rt : t - s < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq hts.le]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hinv1 : 0 < 1 / (t - s) ^ 3 - 1 / Real.sqrt (1 + t ^ 2) ^ 3 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos hts 3)
      (pow_lt_pow_left₀ hts_lt_rt hts.le (by decide : 3 ≠ 0)))
  have hinv2 : 0 < 1 / Real.sqrt (1 + s ^ 2) ^ 3 - 1 / Real.sqrt (1 + t ^ 2) ^ 3 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos hrs 3)
      (pow_lt_pow_left₀ (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)) hrs.le
        (by decide : 3 ≠ 0)))
  have hdecomp : p5 s t = t * (1 / (t - s) ^ 3 - 1 / Real.sqrt (1 + t ^ 2) ^ 3) +
      s * (1 / Real.sqrt (1 + s ^ 2) ^ 3 - 1 / (t - s) ^ 3) := by rw [p5_apply]; ring
  rw [hdecomp]; linarith [mul_lt_mul_of_pos_right hst hinv1, mul_pos hs hinv2]

/-- Algebraic identity for `p5 s t * (t - cyFormula s t)`. -/
theorem p5_mul_sub_cyFormula_eq {s t : ℝ} (hp5 : p5 s t ≠ 0) :
    p5 s t * (t - cyFormula s t) =
      t * (t - s) * (1 / (t - s) ^ 3 - 1 / Real.sqrt (1 + t ^ 2) ^ 3) := by
  rw [cyFormula_apply, mul_sub, mul_div_cancel₀ _ hp5, p5_apply]; ring

/-- For all `0 < s < t`, `cyFormula s t < t`, i.e., `0 < t - cyFormula s t`, proved directly
without circularly assuming positivity of the masses. -/
theorem sub_cyFormula_pos {s t : ℝ} (hs : 0 < s) (hst : s < t) : 0 < t - cyFormula s t := by
  have hp5 : 0 < p5 s t := p5_pos hs hst
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hts_lt_rt : t - s < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq hts.le]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hinv : 0 < 1 / (t - s) ^ 3 - 1 / Real.sqrt (1 + t ^ 2) ^ 3 :=
    sub_pos.mpr (one_div_lt_one_div_of_lt (pow_pos hts 3)
      (pow_lt_pow_left₀ hts_lt_rt hts.le (by decide : 3 ≠ 0)))
  have hprod : 0 < p5 s t * (t - cyFormula s t) := by
    rw [p5_mul_sub_cyFormula_eq hp5.ne']; exact mul_pos (mul_pos ht hts) hinv
  exact pos_of_mul_pos_right hprod hp5.le

/-- Algebraic identity relating `cyFormula s t - s` to `p4 s t`. -/
theorem cyFormula_sub_eq {s t : ℝ} (hst : s < t) (hp5 : p5 s t ≠ 0) :
    p5 s t * (cyFormula s t - s) =
      -s * p4 s t / ((t - s) ^ 2 * Real.sqrt (1 + s ^ 2) ^ 3) := by
  have hts : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  have hrs : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [cyFormula_apply, mul_sub, mul_div_cancel₀ _ hp5, p5_apply, p4_apply]
  field_simp [hts, hrs]; ring

/-- For `0 < s < t`, `cyFormula s t = s` if and only if `p4 s t = 0`. -/
theorem cyFormula_eq_self_iff {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    cyFormula s t = s ↔ p4 s t = 0 := by
  have hp5 : 0 < p5 s t := p5_pos hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hden : (t - s) ^ 2 * Real.sqrt (1 + s ^ 2) ^ 3 ≠ 0 := by positivity
  have hid := cyFormula_sub_eq hst hp5.ne'
  constructor
  · intro h; rw [h, sub_self, mul_zero] at hid
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hid.symm).resolve_right hden)).resolve_left
      (neg_ne_zero.mpr hs.ne')
  · intro h; rw [h, mul_zero, zero_div] at hid
    exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hp5.ne')

private lemma cube_lt_cube_iff {a b : ℝ} : a ^ 3 < b ^ 3 ↔ a < b := by
  constructor
  · intro h; by_contra hle; push Not at hle
    have hsq : 0 ≤ a ^ 2 + a * b + b ^ 2 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hsq]
  · intro h
    have hsq : 0 < b ^ 2 + b * a + a ^ 2 := by
      rcases eq_or_ne a 0 with rfl | ha
      · positivity
      · nlinarith [sq_nonneg (b + a / 2), sq_pos_of_ne_zero ha]
    nlinarith [mul_pos (sub_pos.mpr h) hsq]

private lemma cube_eq_cube_iff {a b : ℝ} : a ^ 3 = b ^ 3 ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (cube_lt_cube_iff.mpr hlt).ne
  · exact heq
  · exact absurd h (cube_lt_cube_iff.mpr hgt).ne'

/-- Sign characterization: for `0 < t`, `p1 t > 0` if and only if `t < √3`. -/
theorem p1_pos_iff {t : ℝ} (ht : 0 < t) : 0 < p1 t ↔ t < Real.sqrt 3 := by
  rw [p1_apply, sub_pos, cube_lt_cube_iff]
  have h1 : Real.sqrt (1 + t ^ 2) < 2 ↔ 1 + t ^ 2 < 4 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; norm_num
  rw [h1, Real.lt_sqrt ht.le]; constructor <;> intro h <;> linarith
/-- Sign characterization: for `0 < t`, `p1 t < 0` if and only if `√3 < t`. -/
theorem p1_neg_iff {t : ℝ} (ht : 0 < t) : p1 t < 0 ↔ Real.sqrt 3 < t := by
  rw [p1_apply, sub_neg, cube_lt_cube_iff]
  have h1 : 2 < Real.sqrt (1 + t ^ 2) ↔ 4 < 1 + t ^ 2 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h1, Real.sqrt_lt' ht]; constructor <;> intro h <;> linarith
/-- Zero characterization: for `0 < t`, `p1 t = 0` if and only if `t = √3`. -/
theorem p1_eq_zero_iff {t : ℝ} (ht : 0 < t) : p1 t = 0 ↔ t = Real.sqrt 3 := by
  rw [p1_apply, sub_eq_zero, eq_comm, cube_eq_cube_iff]
  have h1 : Real.sqrt (1 + t ^ 2) = 2 ↔ 1 + t ^ 2 = 4 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]; norm_num
  have h2 : t = Real.sqrt 3 ↔ t ^ 2 = 3 := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num) ht.le, eq_comm]
  rw [h1, h2]; constructor <;> intro h <;> linarith

/-- Sign characterization: for `0 < s`, `p3 s > 0` if and only if `√3 < s`. -/
theorem p3_pos_iff {s : ℝ} (hs : 0 < s) : 0 < p3 s ↔ Real.sqrt 3 < s := by
  rw [show p3 s = -p1 s by rw [p3_apply, p1_apply]; ring, Left.neg_pos_iff, p1_neg_iff hs]
/-- Sign characterization: for `0 < s`, `p3 s < 0` if and only if `s < √3`. -/
theorem p3_neg_iff {s : ℝ} (hs : 0 < s) : p3 s < 0 ↔ s < Real.sqrt 3 := by
  rw [show p3 s = -p1 s by rw [p3_apply, p1_apply]; ring, neg_lt_zero, p1_pos_iff hs]
/-- Zero characterization: for `0 < s`, `p3 s = 0` if and only if `s = √3`. -/
theorem p3_eq_zero_iff {s : ℝ} (hs : 0 < s) : p3 s = 0 ↔ s = Real.sqrt 3 := by
  rw [show p3 s = -p1 s by rw [p3_apply, p1_apply]; ring, neg_eq_zero, p1_eq_zero_iff hs]

/-- Sign characterization: `p4 s t > 0` if and only if `t < s + √(1 + s ^ 2)`. -/
theorem p4_pos_iff (s t : ℝ) : 0 < p4 s t ↔ t < s + Real.sqrt (1 + s ^ 2) := by
  rw [p4_apply, sub_pos, cube_lt_cube_iff]; constructor <;> intro h <;> linarith
/-- Sign characterization: `p4 s t < 0` if and only if `s + √(1 + s ^ 2) < t`. -/
theorem p4_neg_iff (s t : ℝ) : p4 s t < 0 ↔ s + Real.sqrt (1 + s ^ 2) < t := by
  rw [p4_apply, sub_neg, cube_lt_cube_iff]; constructor <;> intro h <;> linarith
/-- Zero characterization: `p4 s t = 0` if and only if `t = s + √(1 + s ^ 2)`. -/
theorem p4_eq_zero_iff (s t : ℝ) : p4 s t = 0 ↔ t = s + Real.sqrt (1 + s ^ 2) := by
  rw [p4_apply, sub_eq_zero, eq_comm, cube_eq_cube_iff]; constructor <;> intro h <;> linarith

/-- Sign characterization: for `s < t`, `p2 s t > 0` if and only if
`√(1 + s ^ 2) * √(1 + t ^ 2) < 2 * (t - s)`. -/
theorem p2_pos_iff {s t : ℝ} (hst : s < t) :
    0 < p2 s t ↔ Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) < 2 * (t - s) := by
  rw [p2_apply, sub_pos, cube_lt_cube_iff,
    div_lt_div_iff₀ (sub_pos.mpr hst) (Real.sqrt_pos.mpr (by positivity)), mul_comm]
/-- Sign characterization: for `s < t`, `p2 s t < 0` if and only if
`2 * (t - s) < √(1 + s ^ 2) * √(1 + t ^ 2)`. -/
theorem p2_neg_iff {s t : ℝ} (hst : s < t) :
    p2 s t < 0 ↔ 2 * (t - s) < Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) := by
  rw [p2_apply, sub_neg, cube_lt_cube_iff,
    div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (sub_pos.mpr hst),
    mul_comm (Real.sqrt (1 + t ^ 2))]
/-- Zero characterization: for `s < t`, `p2 s t = 0` if and only if
`√(1 + s ^ 2) * √(1 + t ^ 2) = 2 * (t - s)`. -/
theorem p2_eq_zero_iff {s t : ℝ} (hst : s < t) :
    p2 s t = 0 ↔ Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) = 2 * (t - s) := by
  rw [p2_apply, sub_eq_zero, eq_comm, cube_eq_cube_iff,
    div_eq_div_iff (sub_pos.mpr hst).ne' (Real.sqrt_pos.mpr (by positivity)).ne', mul_comm]

end AuxiliaryFunctions

end Papers.arxiv_1207_2372
