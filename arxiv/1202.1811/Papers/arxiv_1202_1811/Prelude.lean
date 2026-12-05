module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, "Fourier expansions for a
   logarithmic fundamental solution of the polyharmonic equation", arXiv:1202.1811v1,
   https://arxiv.org/abs/1202.1811. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.PolyharmonicFundamental
public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.AzimuthalFourier
public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss

/-!
# Polyharmonic Fundamental Solutions and Non-Logarithmic Azimuthal Fourier Series

This module formalizes the foundational setup of Howard S. Cohl's paper *"Fourier expansions for a
logarithmic fundamental solution of the polyharmonic equation"* (`arXiv:1202.1811v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `polyharmonic_fundamental_solution_distributional`,
  `polyharmonic_fundamental_solution_integral`, `polyharmonic_fundamental_solution_off_diag`:
  the normalized fundamental solution $\mathcal{G}_k^d(x, x')$ of $(-\Delta)^k$ on
  `EuclideanSpace ℝ (Fin d)` for $d \ge 1$ and $k \ge 1$.
* `rotInvPoint`, `cylRadius`, `toroidalChi`, `toroidalChiRot`: separable rotationally-invariant
  coordinates $(R \cos\phi, R \sin\phi, z_1, \dots, z_{d-2})$ on $\mathbb{R}^d$ ($d \ge 2$) and
  the toroidal parameter $\chi > 1$ (incorporating the squared radial term $R^2 + R'^2$), with
  the Euclidean distance formulas `norm_sub_sq_rotInvPoint` and `norm_sub_rotInvPoint`, strict
  inequality `one_lt_toroidalChiRot`, and off-diagonal separation
  `rotInvPoint_ne_of_one_lt_toroidalChiRot`.
* `toroidalChi_missing_square_counterexample`: concrete disproof at $d = 2$ showing that omitting
  the square on $R$ in the numerator of $\chi$ violates both $\chi > 1$ and the Euclidean distance
  identity.
* `logFundSol`, `powFundSol`: the unnormalized logarithmic fundamental solution $\mathfrak{l}_k^d$
  ($d$ even, $k \ge d/2$) and power-law fundamental solution $\mathfrak{h}_k^d$ ($d$ even,
  $k < d/2$), their proportionality to $\mathcal{G}_k^d$ and unnormalized fundamental-solution
  pairing identities, and their rotationally-invariant decompositions `logFundSol_rotInv` and
  `powFundSol_rotInv` (with repaired positive exponent $q = d/2 - k$).
* `powFundSol_exponent_typo_counterexample`: concrete disproof at $d = 4, k = 1$ showing that
  setting $q = 2k - d$ instead of $q = d/2 - k$ in $(2RR')^{-q}(\chi - \cos(\phi - \phi'))^{-q}$
  disagrees with $\|x - x'\|^{2k - d}$.
* `azimPow`, `azimLog`, `azimInvPow`: the three azimuthal separation kernels
  $f_\chi(\psi) = (\chi - \cos\psi)^p$,
  $g_\chi(\psi) = (\chi - \cos\psi)^p \log(\chi - \cos\psi)$, and
  $h_\chi(\psi) = (\chi - \cos\psi)^{-q}$, the Gauss hypergeometric representation
  `assocLegendreFirst_hypergeom` for $P_\nu^\mu(z)$ on $(1, 3)$, the azimuthal Fourier cosine
  series `azimPow_fourier` and `azimInvPow_fourier`, and the resulting azimuthal Fourier expansion
  `powFundSol_fourier_expansion` of $\mathfrak{h}_k^d$.
-/

public section

noncomputable section

namespace Papers.arxiv_1202_1811

open Finset MeasureTheory Polynomial TopologicalSpace
open scoped ContDiff Distributions RealInnerProductSpace Topology

/-! ### 1. Normalized Fundamental Solution of the Polyharmonic Equation -/

/-- Distributional fundamental-solution equation $(-\Delta)^k \mathcal{G}_k^d(\cdot, x') =
\delta_{x'}$ on $\mathbb{R}^d$ for all dimensions `1 ≤ d`, orders `1 ≤ k`, and poles `x'`. -/
theorem polyharmonic_fundamental_solution_distributional {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x' : EuclideanSpace ℝ (Fin d)) :
    (-1 : ℝ) ^ k •
        (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin d))
          𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))^[k]
          (Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
            (fun y ↦ InnerProductSpace.polyharmonicFundamental d k y x')
            MeasureTheory.volume ⊤) =
      Distribution.delta x' :=
  InnerProductSpace.polyharmonicFundamental_distribution_eq hd hk x'

/-- Integral pairing form of the normalized fundamental solution property: for `1 ≤ d`, `1 ≤ k`,
any pole `x'`, and any compactly supported `C^{2k}` function `φ` on `EuclideanSpace ℝ (Fin d)`,
integrating `((-1)^k Δ^k φ) * G_k^d(·, x')` recovers `φ x'`. -/
theorem polyharmonic_fundamental_solution_integral {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x' : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (2 * k : ℕ) φ) (hc : HasCompactSupport φ) :
    ∫ x, ((-1 : ℝ) ^ k * InnerProductSpace.iteratedLaplacian k φ x) *
        InnerProductSpace.polyharmonicFundamental d k x x' = φ x' :=
  InnerProductSpace.integral_iteratedLaplacian_mul_polyharmonicFundamental hd hk x' hφ hc

/-- Away from the pole `x'`, the normalized fundamental solution `y ↦ G_k^d(y, x')` is smooth and
satisfies the homogeneous `k`-polyharmonic equation `Δ^k u = 0` on `{x'}ᶜ`. -/
theorem polyharmonic_fundamental_solution_off_diag {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x' : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.PolyharmonicOnNhd k
      (fun y ↦ InnerProductSpace.polyharmonicFundamental d k y x') {x'}ᶜ :=
  InnerProductSpace.polyharmonicOnNhd_polyharmonicFundamental hd hk x'

/-! ### 2. Rotationally-Invariant Coordinates and the Toroidal Parameter $\chi$ -/

/-- Point in `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`) given in rotationally-invariant cylindrical
coordinates `(R * cos φ, R * sin φ, z_0, ..., z_{d - 3})`. -/
def rotInvPoint {d : ℕ} (hd : 2 ≤ d) (R φ : ℝ) (z : Fin (d - 2) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if h0 : i = ⟨0, by omega⟩ then R * Real.cos φ
    else if h1 : i = ⟨1, by omega⟩ then R * Real.sin φ
    else z ⟨i.1 - 2, by
      have hi0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have hi1 : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
      omega⟩

/-- Explicit coordinatewise formula for `rotInvPoint`. -/
theorem rotInvPoint_def {d : ℕ} (hd : 2 ≤ d) (R φ : ℝ) (z : Fin (d - 2) → ℝ) :
    rotInvPoint hd R φ z =
      WithLp.toLp 2 fun i : Fin d ↦
        if h0 : i = ⟨0, by omega⟩ then R * Real.cos φ
        else if h1 : i = ⟨1, by omega⟩ then R * Real.sin φ
        else z ⟨i.1 - 2, by
          have hi0 : i.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
          have hi1 : i.1 ≠ 1 := fun h ↦ h1 (Fin.ext h)
          omega⟩ := by
  rw [rotInvPoint]

@[simp, grind =]
theorem rotInvPoint_zero {d : ℕ} (hd : 2 ≤ d) (R φ : ℝ) (z : Fin (d - 2) → ℝ) {h0 : 0 < d} :
    rotInvPoint hd R φ z ⟨0, h0⟩ = R * Real.cos φ := by
  simp [rotInvPoint_def]

@[simp, grind =]
theorem rotInvPoint_one {d : ℕ} (hd : 2 ≤ d) (R φ : ℝ) (z : Fin (d - 2) → ℝ) {h1 : 1 < d} :
    rotInvPoint hd R φ z ⟨1, h1⟩ = R * Real.sin φ := by
  have hne : (⟨1, h1⟩ : Fin d) ≠ ⟨0, by omega⟩ := by intro h; cases h
  simp [rotInvPoint_def, hne]

@[simp, grind =]
theorem rotInvPoint_of_two_le {d : ℕ} (hd : 2 ≤ d) (R φ : ℝ) (z : Fin (d - 2) → ℝ)
    (i : Fin d) (hi : 2 ≤ i.1) :
    rotInvPoint hd R φ z i = z ⟨i.1 - 2, by omega⟩ := by
  have h0 : i ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have h1 : i ≠ ⟨1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  simp [rotInvPoint_def, h0, h1]

/-- Evaluation of `rotInvPoint` at shifted coordinate index `j + 2`. -/
theorem rotInvPoint_add_two {d : ℕ} (hd : 2 ≤ d) (R φ : ℝ) (z : Fin (d - 2) → ℝ)
    (j : Fin (d - 2)) :
    rotInvPoint hd R φ z ⟨j.1 + 2, by omega⟩ = z j := by
  rw [rotInvPoint_of_two_le hd R φ z ⟨j.1 + 2, by omega⟩ (by dsimp; omega)]
  congr 1

/-- Cylindrical radial coordinate $R(x) = \sqrt{x_0^2 + x_1^2}$ on `EuclideanSpace ℝ (Fin d)`
for `2 ≤ d`. -/
def cylRadius {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2)

/-- Explicit formula for `cylRadius`. -/
theorem cylRadius_def {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    cylRadius hd x = Real.sqrt (x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2) := by
  rw [cylRadius]

/-- The cylindrical radius is always nonnegative. -/
theorem cylRadius_nonneg {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cylRadius hd x := by
  rw [cylRadius_def]; exact Real.sqrt_nonneg _

/-- Squared cylindrical radius $R(x)^2 = x_0^2 + x_1^2$. -/
theorem cylRadius_sq {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    cylRadius hd x ^ 2 = x ⟨0, by omega⟩ ^ 2 + x ⟨1, by omega⟩ ^ 2 := by
  rw [cylRadius_def]; exact Real.sq_sqrt (by positivity)

@[simp]
theorem cylRadius_rotInvPoint_abs {d : ℕ} (hd : 2 ≤ d) (R φ : ℝ) (z : Fin (d - 2) → ℝ) :
    cylRadius hd (rotInvPoint hd R φ z) = |R| := by
  rw [cylRadius_def, rotInvPoint_zero, rotInvPoint_one]
  have htrig : (R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2 = R ^ 2 := by
    calc (R * Real.cos φ) ^ 2 + (R * Real.sin φ) ^ 2
        = R ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [htrig, Real.sqrt_sq_eq_abs]

/-- For `0 ≤ R`, the cylindrical radius of `rotInvPoint hd R φ z` equals `R`. -/
theorem cylRadius_rotInvPoint {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 ≤ R) (φ : ℝ)
    (z : Fin (d - 2) → ℝ) :
    cylRadius hd (rotInvPoint hd R φ z) = R := by
  rw [cylRadius_rotInvPoint_abs, abs_of_nonneg hR]

/-- Coordinate-independent toroidal parameter
$\chi(x, x') = \frac{R(x)^2 + R(x')^2 + \sum_{i=2}^{d-1} (x_i - x'_i)^2}{2 R(x) R(x')}$
on `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`). -/
def toroidalChi {d : ℕ} (hd : 2 ≤ d) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (cylRadius hd x ^ 2 + cylRadius hd x' ^ 2 +
      ∑ i : Fin d, if 2 ≤ i.1 then (x i - x' i) ^ 2 else 0) /
    (2 * cylRadius hd x * cylRadius hd x')

/-- Explicit formula for `toroidalChi`. -/
theorem toroidalChi_def {d : ℕ} (hd : 2 ≤ d) (x x' : EuclideanSpace ℝ (Fin d)) :
    toroidalChi hd x x' =
      (cylRadius hd x ^ 2 + cylRadius hd x' ^ 2 +
          ∑ i : Fin d, if 2 ≤ i.1 then (x i - x' i) ^ 2 else 0) /
        (2 * cylRadius hd x * cylRadius hd x') := by
  rw [toroidalChi]

/-- Symmetry of `toroidalChi` in `x` and `x'`. -/
theorem toroidalChi_comm {d : ℕ} (hd : 2 ≤ d) (x x' : EuclideanSpace ℝ (Fin d)) :
    toroidalChi hd x x' = toroidalChi hd x' x := by
  rw [toroidalChi_def, toroidalChi_def]
  have hsum : (∑ i : Fin d, if 2 ≤ i.1 then (x i - x' i) ^ 2 else 0) =
      ∑ i : Fin d, if 2 ≤ i.1 then (x' i - x i) ^ 2 else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hsum]; ring

/-- Toroidal parameter $\chi = \frac{R^2 + R'^2 + \sum_{j=0}^{d-3} (z_j - z'_j)^2}{2 R R'}$
expressed directly in rotationally-invariant coordinates `(R, z)` and `(R', z')`. -/
def toroidalChiRot {d : ℕ} (R R' : ℝ) (z z' : Fin (d - 2) → ℝ) : ℝ :=
  (R ^ 2 + R' ^ 2 + ∑ j : Fin (d - 2), (z j - z' j) ^ 2) / (2 * R * R')

/-- Explicit formula for `toroidalChiRot`. -/
theorem toroidalChiRot_def {d : ℕ} (R R' : ℝ) (z z' : Fin (d - 2) → ℝ) :
    toroidalChiRot (d := d) R R' z z' =
      (R ^ 2 + R' ^ 2 + ∑ j : Fin (d - 2), (z j - z' j) ^ 2) / (2 * R * R') := by
  rw [toroidalChiRot]

/-- Symmetry of `toroidalChiRot` under exchanging `(R, z)` and `(R', z')`. -/
theorem toroidalChiRot_comm {d : ℕ} (R R' : ℝ) (z z' : Fin (d - 2) → ℝ) :
    toroidalChiRot (d := d) R R' z z' = toroidalChiRot (d := d) R' R z' z := by
  rw [toroidalChiRot_def, toroidalChiRot_def]
  have hsum : (∑ j : Fin (d - 2), (z j - z' j) ^ 2) =
      ∑ j : Fin (d - 2), (z' j - z j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

private lemma sum_fin_split_two {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    (∑ i : Fin d, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ j : Fin (d - 2), f ⟨j.1 + 2, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  have h0 : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := rfl
  have h1 : (0 : Fin (m + 1)).succ = ⟨1, by omega⟩ := rfl
  rw [h0, h1]; congr 1

private lemma sum_ite_two_le_eq {d : ℕ} (hd : 2 ≤ d) (f : Fin d → ℝ) :
    (∑ i : Fin d, if 2 ≤ i.1 then f i else 0) =
      ∑ j : Fin (d - 2), f ⟨j.1 + 2, by omega⟩ := by
  rw [sum_fin_split_two hd (fun i ↦ if 2 ≤ i.1 then f i else 0)]
  have h0 : ¬ (2 ≤ (⟨0, by omega⟩ : Fin d).1) := by dsimp; omega
  have h1 : ¬ (2 ≤ (⟨1, by omega⟩ : Fin d).1) := by dsimp; omega
  simp only [h0, h1, ↓reduceIte, add_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : 2 ≤ (⟨j.1 + 2, by omega⟩ : Fin d).1 := by dsimp; omega
  simp [hj]

/-- Agreement of the intrinsic toroidal parameter `toroidalChi` on `rotInvPoint` with the
coordinate formula `toroidalChiRot` whenever `0 ≤ R` and `0 ≤ R'`. -/
theorem toroidalChi_rotInvPoint {d : ℕ} (hd : 2 ≤ d) {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (φ φ' : ℝ) (z z' : Fin (d - 2) → ℝ) :
    toroidalChi hd (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      toroidalChiRot (d := d) R R' z z' := by
  rw [toroidalChi_def, toroidalChiRot_def, cylRadius_rotInvPoint hd hR,
    cylRadius_rotInvPoint hd hR', sum_ite_two_le_eq hd]
  simp only [rotInvPoint_add_two]

/-- Polynomial expansion of the squared Euclidean distance between two points in
rotationally-invariant coordinates, valid unconditionally for all real `R, R'`. -/
theorem norm_sub_sq_rotInvPoint_unexpanded {d : ℕ} (hd : 2 ≤ d) (R R' φ φ' : ℝ)
    (z z' : Fin (d - 2) → ℝ) :
    ‖rotInvPoint hd R φ z - rotInvPoint hd R' φ' z'‖ ^ 2 =
      R ^ 2 + R' ^ 2 - 2 * R * R' * Real.cos (φ - φ') +
        ∑ j : Fin (d - 2), (z j - z' j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    sum_fin_split_two hd]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, rotInvPoint_zero, rotInvPoint_one,
    rotInvPoint_add_two, Real.cos_sub]
  linear_combination R ^ 2 * Real.cos_sq_add_sin_sq φ + R' ^ 2 * Real.cos_sq_add_sin_sq φ'

/-- Squared Euclidean distance in rotationally-invariant coordinates in terms of the toroidal
parameter: $\|x - x'\|^2 = 2 R R' (\chi - \cos(\phi - \phi'))$ for nonzero `R` and `R'`. -/
theorem norm_sub_sq_rotInvPoint {d : ℕ} (hd : 2 ≤ d) {R R' : ℝ} (hR : R ≠ 0) (hR' : R' ≠ 0)
    (φ φ' : ℝ) (z z' : Fin (d - 2) → ℝ) :
    ‖rotInvPoint hd R φ z - rotInvPoint hd R' φ' z'‖ ^ 2 =
      2 * R * R' * (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) := by
  rw [norm_sub_sq_rotInvPoint_unexpanded, toroidalChiRot_def]
  field_simp [hR, hR']; ring

/-- Euclidean distance in rotationally-invariant coordinates for `0 < R` and `0 < R'`:
$\|x - x'\| = \sqrt{2 R R'} \sqrt{\chi - \cos(\phi - \phi')}$. -/
theorem norm_sub_rotInvPoint {d : ℕ} (hd : 2 ≤ d) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (φ φ' : ℝ) (z z' : Fin (d - 2) → ℝ) :
    ‖rotInvPoint hd R φ z - rotInvPoint hd R' φ' z'‖ =
      Real.sqrt (2 * R * R') *
        Real.sqrt (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_rotInvPoint hd hR.ne' hR'.ne',
    Real.sqrt_mul (by positivity)]

/-- Excess of the toroidal parameter over `1` as a sum of squares divided by `2 R R'`. -/
theorem toroidalChiRot_sub_one {d : ℕ} {R R' : ℝ} (hR : R ≠ 0) (hR' : R' ≠ 0)
    (z z' : Fin (d - 2) → ℝ) :
    toroidalChiRot (d := d) R R' z z' - 1 =
      ((R - R') ^ 2 + ∑ j : Fin (d - 2), (z j - z' j) ^ 2) / (2 * R * R') := by
  rw [toroidalChiRot_def]; field_simp [hR, hR']; ring

/-- For `0 < R` and `0 < R'`, the toroidal parameter satisfies `1 ≤ χ`. -/
theorem one_le_toroidalChiRot {d : ℕ} {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (z z' : Fin (d - 2) → ℝ) :
    1 ≤ toroidalChiRot (d := d) R R' z z' := by
  suffices h : 0 ≤ toroidalChiRot (d := d) R R' z z' - 1 by linarith
  rw [toroidalChiRot_sub_one hR.ne' hR'.ne']
  exact div_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (by positivity)

/-- Whenever `0 < R`, `0 < R'`, and `(R, z) ≠ (R', z')` (i.e. `R ≠ R' ∨ z ≠ z'`), the toroidal
parameter satisfies the strict inequality `1 < χ`. -/
theorem one_lt_toroidalChiRot {d : ℕ} {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    {z z' : Fin (d - 2) → ℝ} (hne : R ≠ R' ∨ z ≠ z') :
    1 < toroidalChiRot (d := d) R R' z z' := by
  suffices hpos : 0 < toroidalChiRot (d := d) R R' z z' - 1 by linarith
  rw [toroidalChiRot_sub_one hR.ne' hR'.ne']
  refine div_pos ?_ (by positivity)
  rcases hne with hRR' | hzz'
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hRR'))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hzz'
    exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j,
        sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩)

/-- Characterization of `1 < toroidalChiRot` for `0 < R` and `0 < R'`. -/
theorem one_lt_toroidalChiRot_iff {d : ℕ} {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (z z' : Fin (d - 2) → ℝ) :
    1 < toroidalChiRot (d := d) R R' z z' ↔ R ≠ R' ∨ z ≠ z' := by
  refine ⟨fun hlt ↦ ?_, one_lt_toroidalChiRot hR hR'⟩
  by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩
  have h0 : toroidalChiRot (d := d) R R z z - 1 = 0 := by
    rw [toroidalChiRot_sub_one hR.ne' hR.ne']; simp
  linarith

/-- When `1 < χ`, `χ - cos ψ` is strictly positive for all angles `ψ`. -/
theorem toroidalChiRot_sub_cos_pos {d : ℕ} {R R' : ℝ} {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') (ψ : ℝ) :
    0 < toroidalChiRot (d := d) R R' z z' - Real.cos ψ := by
  linarith [Real.cos_le_one ψ]

/-- Points in rotationally-invariant coordinates with `0 < R`, `0 < R'`, and `1 < χ` are strictly
distinct (`x ≠ x'`). -/
theorem rotInvPoint_ne_of_one_lt_toroidalChiRot {d : ℕ} (hd : 2 ≤ d) {R R' : ℝ}
    (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    rotInvPoint hd R φ z ≠ rotInvPoint hd R' φ' z' := by
  intro heq
  have hsq := norm_sub_sq_rotInvPoint hd hR.ne' hR'.ne' φ φ' z z'
  rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [mul_pos (by positivity : 0 < 2 * R * R') (toroidalChiRot_sub_cos_pos hχ (φ - φ'))]

/-- Counterexample witnessing the missing exponent on $R$ in the printed definition
$\chi_{\mathrm{typo}} = (R + R'^2 + \sum_{i=3}^d (x_i - x'_i)^2) / (2 R R')$: at `d = 2`,
`R = 2`, `R' = 1`, `φ = φ' = 0`, the un-squared formula gives `3 / 4 < 1` and fails the squared
Euclidean distance identity $\|x - x'\|^2 = 2 R R' (\chi - \cos(\phi - \phi'))$. -/
theorem toroidalChi_missing_square_counterexample :
    let hd : 2 ≤ 2 := le_rfl
    let x := rotInvPoint hd 2 0 Fin.elim0
    let x' := rotInvPoint hd 1 0 Fin.elim0
    let χ_typo : ℝ := ((2 : ℝ) + (1 : ℝ) ^ 2) / (2 * 2 * 1)
    χ_typo < 1 ∧ ‖x - x'‖ ^ 2 ≠ 2 * 2 * 1 * (χ_typo - Real.cos (0 - 0)) := by
  dsimp only; rw [norm_sub_sq_rotInvPoint_unexpanded]; norm_num

/-! ### 3. Unnormalized Fundamental Solutions $\mathfrak{l}_k^d$ and $\mathfrak{h}_k^d$ -/

/-- Unnormalized logarithmic fundamental solution
$\mathfrak{l}_k^d(x, x') = \|x - x'\|^{2k - d} (\log\|x - x'\| - \beta_{k - d/2, d})$ on
`EuclideanSpace ℝ (Fin d)`, guarded by `0` on the diagonal `x = x'`. -/
def logFundSol {d : ℕ} (k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = x' then 0
  else ‖x - x'‖ ^ (2 * k - d) * (Real.log ‖x - x'‖ - Real.polyharmonicBeta (k - d / 2) d)

/-- Explicit formula for `logFundSol`. -/
theorem logFundSol_def {d : ℕ} (k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) :
    logFundSol k x x' =
      if x = x' then 0
      else ‖x - x'‖ ^ (2 * k - d) *
        (Real.log ‖x - x'‖ - Real.polyharmonicBeta (k - d / 2) d) := by
  rw [logFundSol]

@[simp, grind =]
theorem logFundSol_self {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    logFundSol k x x = 0 := by
  simp [logFundSol_def]

/-- Off-diagonal evaluation of `logFundSol`. -/
theorem logFundSol_of_ne {d : ℕ} (k : ℕ) {x x' : EuclideanSpace ℝ (Fin d)} (hxx' : x ≠ x') :
    logFundSol k x x' =
      ‖x - x'‖ ^ (2 * k - d) * (Real.log ‖x - x'‖ - Real.polyharmonicBeta (k - d / 2) d) := by
  rw [logFundSol_def, ite_eq_right_iff.mpr fun h ↦ (hxx' h).elim]

/-- Symmetry of `logFundSol` in `x` and `x'`. -/
theorem logFundSol_comm {d : ℕ} (k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) :
    logFundSol k x x' = logFundSol k x' x := by
  by_cases h : x = x'
  · subst h; rfl
  · rw [logFundSol_of_ne k h, logFundSol_of_ne k (Ne.symm h), norm_sub_rev]

/-- Proportionality between the normalized fundamental solution $\mathcal{G}_k^d$ and the
unnormalized logarithmic kernel $\mathfrak{l}_k^d$ when `Even d` and `d / 2 ≤ k`. -/
theorem polyharmonicFundamental_eq_const_mul_logFundSol {d k : ℕ} (hd : Even d) (hdk : d / 2 ≤ k)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.polyharmonicFundamental d k x x' =
      (-1 : ℝ) ^ (k + d / 2 + 1) /
        ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - d / 2) : ℝ) * (2 : ℝ) ^ (2 * k - 1) *
          Real.pi ^ ((d : ℝ) / 2)) *
        logFundSol k x x' := by
  by_cases hxx' : x = x'
  · subst hxx'; simp
  · rw [InnerProductSpace.polyharmonicFundamental_of_ne_even_ge hd hdk hxx',
      logFundSol_of_ne k hxx']
    ring

/-- The unnormalized kernel $\mathfrak{l}_k^d$ satisfies the unnormalized polyharmonic
fundamental-solution identity $(-\Delta)^k \mathfrak{l}_k^d(\cdot, x') = c\,\delta_{x'}$ with
nonzero constant $c = (-1)^{k + d/2 + 1} (k - 1)! (k - d/2)! 2^{2k - 1} \pi^{d/2}$. -/
theorem integral_iteratedLaplacian_mul_logFundSol {d k : ℕ} (hd : 1 ≤ d) (heven : Even d)
    (hdk : d / 2 ≤ k) (x' : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (2 * k : ℕ) φ) (hc : HasCompactSupport φ) :
    ∫ x, ((-1 : ℝ) ^ k * InnerProductSpace.iteratedLaplacian k φ x) * logFundSol k x x' =
      (-1 : ℝ) ^ (k + d / 2 + 1) * ((Nat.factorial (k - 1) : ℝ) *
        (Nat.factorial (k - d / 2) : ℝ) * (2 : ℝ) ^ (2 * k - 1) *
        Real.pi ^ ((d : ℝ) / 2)) * φ x' := by
  obtain ⟨m, rfl⟩ := heven
  have hk1 : 1 ≤ k := by omega
  let D : ℝ := (Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - (m + m) / 2) : ℝ) *
    (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (((m + m : ℕ) : ℝ) / 2)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) (by positivity))
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  set s : ℝ := (-1 : ℝ) ^ (k + (m + m) / 2 + 1)
  have hsign : s * s = 1 := by
    dsimp [s]; rw [← pow_add, ← two_mul]; exact Even.neg_one_pow ⟨_, two_mul _⟩
  have hpt (x : EuclideanSpace ℝ (Fin (m + m))) :
      logFundSol k x x' = s * D * InnerProductSpace.polyharmonicFundamental (m + m) k x x' := by
    rw [polyharmonicFundamental_eq_const_mul_logFundSol ⟨m, rfl⟩ hdk x x']
    change logFundSol k x x' = s * D * (s / D * logFundSol k x x')
    calc logFundSol k x x'
        = (s * s) * (D / D) * logFundSol k x x' := by rw [hsign, div_self hD]; ring
      _ = s * D * (s / D * logFundSol k x x') := by ring
  have hint :
      (fun x ↦ ((-1 : ℝ) ^ k * InnerProductSpace.iteratedLaplacian k φ x) * logFundSol k x x') =
        fun x ↦ (s * D) * (((-1 : ℝ) ^ k * InnerProductSpace.iteratedLaplacian k φ x) *
          InnerProductSpace.polyharmonicFundamental (m + m) k x x') := by
    funext x; rw [hpt x]; ring
  rw [hint, integral_const_mul, polyharmonic_fundamental_solution_integral hd hk1 x' hφ hc]

/-- Rotationally-invariant decomposition of the unnormalized logarithmic fundamental solution
$\mathfrak{l}_k^d(x, x')$ for `2 ≤ d`, `Even d`, `d / 2 ≤ k`, `0 < R`, `0 < R'`, and `1 < χ`,
with `p = k - d / 2`. -/
theorem logFundSol_rotInv {d k : ℕ} (hd : 2 ≤ d) (heven : Even d) (hdk : d / 2 ≤ k)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      (2 * R * R') ^ (k - d / 2) *
          ((1 / 2 : ℝ) * Real.log (2 * R * R') - Real.polyharmonicBeta (k - d / 2) d) *
          (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) ^ (k - d / 2) +
        (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) *
          (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) ^ (k - d / 2) *
          Real.log (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) := by
  rw [logFundSol_of_ne k (rotInvPoint_ne_of_one_lt_toroidalChiRot hd hR hR' φ φ' hχ)]
  have hexp : 2 * k - d = 2 * (k - d / 2) := by obtain ⟨m, rfl⟩ := heven; omega
  have h2RR' : 0 < 2 * R * R' := by positivity
  have hsub : 0 < toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ') :=
    toroidalChiRot_sub_cos_pos hχ (φ - φ')
  have hpow : ‖rotInvPoint hd R φ z - rotInvPoint hd R' φ' z'‖ ^ (2 * k - d) =
      (2 * R * R') ^ (k - d / 2) *
        (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) ^ (k - d / 2) := by
    rw [hexp, pow_mul, norm_sub_sq_rotInvPoint hd hR.ne' hR'.ne', mul_pow]
  have hlog : Real.log ‖rotInvPoint hd R φ z - rotInvPoint hd R' φ' z'‖ =
      (1 / 2 : ℝ) * Real.log (2 * R * R') +
        (1 / 2 : ℝ) * Real.log (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) := by
    rw [norm_sub_rotInvPoint hd hR hR',
      Real.log_mul (Real.sqrt_pos.mpr h2RR').ne' (Real.sqrt_pos.mpr hsub).ne',
      Real.log_sqrt h2RR'.le, Real.log_sqrt hsub.le]
    ring
  rw [hpow, hlog]; ring

/-- Unnormalized power-law fundamental solution $\mathfrak{h}_k^d(x, x') = \|x - x'\|^{2k - d}$
on `EuclideanSpace ℝ (Fin d)`, guarded by `0` on the diagonal `x = x'`. -/
def powFundSol {d : ℕ} (k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = x' then 0 else ‖x - x'‖ ^ ((2 * k : ℤ) - (d : ℤ))

/-- Explicit formula for `powFundSol`. -/
theorem powFundSol_def {d : ℕ} (k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) :
    powFundSol k x x' = if x = x' then 0 else ‖x - x'‖ ^ ((2 * k : ℤ) - (d : ℤ)) := by
  rw [powFundSol]

@[simp, grind =]
theorem powFundSol_self {d : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    powFundSol k x x = 0 := by
  simp [powFundSol_def]

/-- Off-diagonal evaluation of `powFundSol`. -/
theorem powFundSol_of_ne {d : ℕ} (k : ℕ) {x x' : EuclideanSpace ℝ (Fin d)} (hxx' : x ≠ x') :
    powFundSol k x x' = ‖x - x'‖ ^ ((2 * k : ℤ) - (d : ℤ)) := by
  rw [powFundSol_def, ite_eq_right_iff.mpr fun h ↦ (hxx' h).elim]

/-- Symmetry of `powFundSol` in `x` and `x'`. -/
theorem powFundSol_comm {d : ℕ} (k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) :
    powFundSol k x x' = powFundSol k x' x := by
  by_cases h : x = x'
  · subst h; rfl
  · rw [powFundSol_of_ne k h, powFundSol_of_ne k (Ne.symm h), norm_sub_rev]

/-- General proportionality between $\mathcal{G}_k^d$ and $\mathfrak{h}_k^d$ in the entire
non-logarithmic regime `¬ (Even d ∧ d / 2 ≤ k)`. -/
theorem polyharmonicFundamental_of_not_even_ge_eq_const_mul_powFundSol {d k : ℕ}
    (h : ¬ (Even d ∧ d / 2 ≤ k)) (x x' : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.polyharmonicFundamental d k x x' =
      (Real.Gamma ((d : ℝ) / 2 - (k : ℝ)) /
        ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2))) *
        powFundSol k x x' := by
  by_cases hxx' : x = x'
  · subst hxx'; simp
  · rw [InnerProductSpace.polyharmonicFundamental_of_ne_not_even_ge h hxx',
      powFundSol_of_ne k hxx']
    ring

/-- Proportionality between the normalized fundamental solution $\mathcal{G}_k^d$ and the
unnormalized power-law kernel $\mathfrak{h}_k^d$ in even dimensions `Even d` with `k < d / 2`. -/
theorem polyharmonicFundamental_eq_const_mul_powFundSol {d k : ℕ} (heven : Even d)
    (hklt : k < d / 2) (x x' : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.polyharmonicFundamental d k x x' =
      ((Nat.factorial (d / 2 - k - 1) : ℝ) /
        ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2))) *
        powFundSol k x x' := by
  have hnot : ¬ (Even d ∧ d / 2 ≤ k) := fun ⟨_, hle⟩ ↦ by omega
  rw [polyharmonicFundamental_of_not_even_ge_eq_const_mul_powFundSol hnot]
  have hgamma : Real.Gamma ((d : ℝ) / 2 - (k : ℝ)) = (Nat.factorial (d / 2 - k - 1) : ℝ) := by
    obtain ⟨m, rfl⟩ := heven
    have hm : (m + m) / 2 = m := by omega
    have harg : (((m + m : ℕ) : ℝ) / 2 - (k : ℝ)) = (((m - k - 1 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m - k), Nat.cast_sub (by omega : k ≤ m)]
      push_cast; ring
    rw [hm, harg, Real.Gamma_nat_eq_factorial]
  rw [hgamma]

/-- The unnormalized power-law kernel $\mathfrak{h}_k^d$ satisfies the unnormalized polyharmonic
fundamental-solution identity $(-\Delta)^k \mathfrak{h}_k^d(\cdot, x') = c\,\delta_{x'}$ in even
dimensions for `1 ≤ k` and `k < d / 2`, with positive constant
$c = (k - 1)! 2^{2k} \pi^{d/2} / (d/2 - k - 1)!$. -/
theorem integral_iteratedLaplacian_mul_powFundSol {d k : ℕ} (heven : Even d) (hk1 : 1 ≤ k)
    (hklt : k < d / 2) (x' : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (2 * k : ℕ) φ) (hc : HasCompactSupport φ) :
    ∫ x, ((-1 : ℝ) ^ k * InnerProductSpace.iteratedLaplacian k φ x) * powFundSol k x x' =
      ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2)) /
        (Nat.factorial (d / 2 - k - 1) : ℝ) * φ x' := by
  have hd1 : 1 ≤ d := by omega
  have hnum : (Nat.factorial (d / 2 - k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden : ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (by positivity))
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      powFundSol k x x' =
        (((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2)) /
          (Nat.factorial (d / 2 - k - 1) : ℝ)) *
          InnerProductSpace.polyharmonicFundamental d k x x' := by
    rw [polyharmonicFundamental_eq_const_mul_powFundSol heven hklt x x']; field_simp [hnum, hden]
  have hint :
      (fun x ↦ ((-1 : ℝ) ^ k * InnerProductSpace.iteratedLaplacian k φ x) * powFundSol k x x') =
        fun x ↦ (((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2)) /
            (Nat.factorial (d / 2 - k - 1) : ℝ)) *
          (((-1 : ℝ) ^ k * InnerProductSpace.iteratedLaplacian k φ x) *
            InnerProductSpace.polyharmonicFundamental d k x x') := by
    funext x; rw [hpt x]; ring
  rw [hint, integral_const_mul, polyharmonic_fundamental_solution_integral hd1 hk1 x' hφ hc]

/-- Rotationally-invariant decomposition of the unnormalized power-law fundamental solution
$\mathfrak{h}_k^d(x, x') = (2 R R')^{-q} (\chi - \cos(\phi - \phi'))^{-q}$ for `2 ≤ d`, `Even d`,
`k < d / 2`, `0 < R`, `0 < R'`, and `1 < χ`, with positive integer exponent `q = d / 2 - k`. -/
theorem powFundSol_rotInv {d k : ℕ} (hd : 2 ≤ d) (heven : Even d) (hklt : k < d / 2)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    powFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      (2 * R * R') ^ (-((d / 2 - k : ℕ) : ℤ)) *
        (toroidalChiRot (d := d) R R' z z' - Real.cos (φ - φ')) ^ (-((d / 2 - k : ℕ) : ℤ)) := by
  rw [powFundSol_of_ne k (rotInvPoint_ne_of_one_lt_toroidalChiRot hd hR hR' φ φ' hχ)]
  have hexp : (2 * k : ℤ) - (d : ℤ) = ((2 : ℕ) : ℤ) * (-((d / 2 - k : ℕ) : ℤ)) := by
    obtain ⟨m, rfl⟩ := heven; omega
  rw [hexp, zpow_mul, zpow_natCast, norm_sub_sq_rotInvPoint hd hR.ne' hR'.ne', mul_zpow]

/-- Counterexample witnessing the exponent typo $q = 2k - d$ (in place of $q = d / 2 - k$) in
$(2 R R')^{-q} (\chi - \cos(\phi - \phi'))^{-q}$: at `d = 4`, `k = 1`, `R = 3`, `R' = 1`,
`φ = φ' = 0`, `z = z' = 0`, we have $\mathfrak{h}_1^4(x, x') = 1 / 4$, whereas setting
$q_{\mathrm{typo}} = 2 \cdot 1 - 4 = -2$ yields $16 \ne 1 / 4$. -/
theorem powFundSol_exponent_typo_counterexample :
    let hd : 2 ≤ 4 := by decide
    let x := rotInvPoint hd 3 0 0
    let x' := rotInvPoint hd 1 0 0
    let χ := toroidalChiRot (d := 4) 3 1 0 0
    let q_typo : ℤ := 2 * 1 - 4
    1 < χ ∧ powFundSol 1 x x' = 1 / 4 ∧
      (2 * (3 : ℝ) * 1) ^ (-q_typo) * (χ - Real.cos (0 - 0)) ^ (-q_typo) = 16 ∧
      powFundSol 1 x x' ≠
        (2 * (3 : ℝ) * 1) ^ (-q_typo) * (χ - Real.cos (0 - 0)) ^ (-q_typo) := by
  dsimp only
  have hχ_eq : toroidalChiRot (d := 4) 3 1 0 0 = 5 / 3 := by
    rw [toroidalChiRot_def]; norm_num [Fin.sum_univ_two]
  have hpow : powFundSol 1 (rotInvPoint (by decide : 2 ≤ 4) 3 0 0)
      (rotInvPoint (by decide : 2 ≤ 4) 1 0 0) = 1 / 4 := by
    rw [powFundSol_rotInv (by decide) (by decide) (by decide) (by norm_num) (by norm_num) 0 0
      (by linarith), hχ_eq]
    norm_num
  rw [hpow, hχ_eq]; norm_num

/-! ### 4. The Three Azimuthal Kernels and Their Fourier Cosine Series -/

/-- Nonnegative integer power azimuthal kernel $f_\chi(\psi) = (\chi - \cos\psi)^p$. -/
def azimPow (p : ℕ) (χ ψ : ℝ) : ℝ :=
  (χ - Real.cos ψ) ^ p

/-- Unapplied definitional unfolding of `azimPow`. -/
theorem azimPow_def : azimPow = fun p χ ψ ↦ (χ - Real.cos ψ) ^ p := by
  funext p χ ψ; rw [azimPow]

@[simp, grind =]
theorem azimPow_apply (p : ℕ) (χ ψ : ℝ) : azimPow p χ ψ = (χ - Real.cos ψ) ^ p := by
  rw [azimPow]

/-- Logarithmic azimuthal kernel $g_\chi(\psi) = (\chi - \cos\psi)^p \log(\chi - \cos\psi)$. -/
def azimLog (p : ℕ) (χ ψ : ℝ) : ℝ :=
  (χ - Real.cos ψ) ^ p * Real.log (χ - Real.cos ψ)

/-- Unapplied definitional unfolding of `azimLog`. -/
theorem azimLog_def :
    azimLog = fun p χ ψ ↦ (χ - Real.cos ψ) ^ p * Real.log (χ - Real.cos ψ) := by
  funext p χ ψ; rw [azimLog]

@[simp, grind =]
theorem azimLog_apply (p : ℕ) (χ ψ : ℝ) :
    azimLog p χ ψ = (χ - Real.cos ψ) ^ p * Real.log (χ - Real.cos ψ) := by
  rw [azimLog]

/-- Reciprocal integer power azimuthal kernel $h_\chi(\psi) = (\chi - \cos\psi)^{-q}$. -/
def azimInvPow (q : ℕ) (χ ψ : ℝ) : ℝ :=
  1 / (χ - Real.cos ψ) ^ q

/-- Unapplied definitional unfolding of `azimInvPow`. -/
theorem azimInvPow_def : azimInvPow = fun q χ ψ ↦ 1 / (χ - Real.cos ψ) ^ q := by
  funext q χ ψ; rw [azimInvPow]

@[simp, grind =]
theorem azimInvPow_apply (q : ℕ) (χ ψ : ℝ) : azimInvPow q χ ψ = 1 / (χ - Real.cos ψ) ^ q := by
  rw [azimInvPow]

/-- For `1 < χ`, `azimPow p χ` takes strictly positive values on `ℝ`. -/
theorem azimPow_pos (p : ℕ) {χ : ℝ} (hχ : 1 < χ) (ψ : ℝ) : 0 < azimPow p χ ψ := by
  rw [azimPow_apply]; exact pow_pos (by linarith [Real.cos_le_one ψ]) p

/-- For `1 < χ`, `azimInvPow q χ` takes strictly positive values on `ℝ`. -/
theorem azimInvPow_pos (q : ℕ) {χ : ℝ} (hχ : 1 < χ) (ψ : ℝ) : 0 < azimInvPow q χ ψ := by
  rw [azimInvPow_apply]; exact one_div_pos.mpr (pow_pos (by linarith [Real.cos_le_one ψ]) q)

/-- Evenness of `azimPow p χ` in the azimuthal separation angle `ψ`. -/
theorem azimPow_neg (p : ℕ) (χ ψ : ℝ) : azimPow p χ (-ψ) = azimPow p χ ψ := by
  simp [Real.cos_neg]

/-- Evenness of `azimLog p χ` in the azimuthal separation angle `ψ`. -/
theorem azimLog_neg (p : ℕ) (χ ψ : ℝ) : azimLog p χ (-ψ) = azimLog p χ ψ := by
  simp [Real.cos_neg]

/-- Evenness of `azimInvPow q χ` in the azimuthal separation angle `ψ`. -/
theorem azimInvPow_neg (q : ℕ) (χ ψ : ℝ) : azimInvPow q χ (-ψ) = azimInvPow q χ ψ := by
  simp [Real.cos_neg]

/-- `2π`-periodicity of `azimPow p χ`. -/
theorem azimPow_periodic (p : ℕ) (χ : ℝ) : Function.Periodic (azimPow p χ) (2 * Real.pi) :=
  fun ψ ↦ by simp [Real.cos_add_two_pi]

/-- `2π`-periodicity of `azimLog p χ`. -/
theorem azimLog_periodic (p : ℕ) (χ : ℝ) : Function.Periodic (azimLog p χ) (2 * Real.pi) :=
  fun ψ ↦ by simp [Real.cos_add_two_pi]

/-- `2π`-periodicity of `azimInvPow q χ`. -/
theorem azimInvPow_periodic (q : ℕ) (χ : ℝ) : Function.Periodic (azimInvPow q χ) (2 * Real.pi) :=
  fun ψ ↦ by simp [Real.cos_add_two_pi]

/-- Decomposition of $\mathfrak{l}_k^d$ in rotationally-invariant coordinates in terms of the two
azimuthal kernels `azimPow` ($f_\chi$) and `azimLog` ($g_\chi$) with `p = k - d / 2`. -/
theorem logFundSol_rotInv_azim {d k : ℕ} (hd : 2 ≤ d) (heven : Even d) (hdk : d / 2 ≤ k)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    logFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      (2 * R * R') ^ (k - d / 2) *
          ((1 / 2 : ℝ) * Real.log (2 * R * R') - Real.polyharmonicBeta (k - d / 2) d) *
          azimPow (k - d / 2) (toroidalChiRot (d := d) R R' z z') (φ - φ') +
        (1 / 2 : ℝ) * (2 * R * R') ^ (k - d / 2) *
          azimLog (k - d / 2) (toroidalChiRot (d := d) R R' z z') (φ - φ') := by
  rw [logFundSol_rotInv hd heven hdk hR hR' φ φ' hχ, azimPow_apply, azimLog_apply]; ring

/-- Decomposition of $\mathfrak{h}_k^d$ in rotationally-invariant coordinates in terms of the
reciprocal azimuthal kernel `azimInvPow` ($h_\chi$) with `q = d / 2 - k`. -/
theorem powFundSol_rotInv_azim {d k : ℕ} (hd : 2 ≤ d) (heven : Even d) (hklt : k < d / 2)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    powFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      (2 * R * R') ^ (-((d / 2 - k : ℕ) : ℤ)) *
        azimInvPow (d / 2 - k) (toroidalChiRot (d := d) R R' z z') (φ - φ') := by
  rw [powFundSol_rotInv hd heven hklt hR hR' φ φ' hχ]
  simp only [azimInvPow_apply, zpow_neg, zpow_natCast, one_div]

/-- Finite azimuthal Fourier cosine series for $f_z(\psi) = (z - \cos\psi)^p$ (`1 < z`):
$$(z - \cos\psi)^p = (z^2 - 1)^{p/2} \sum_{n=0}^p \varepsilon_n \cos(n\psi)
  \frac{(-p)_n (p - n)!}{(p + n)!} P_p^n\!\left(\frac{z}{\sqrt{z^2 - 1}}\right).$$ -/
theorem azimPow_fourier (p : ℕ) {z : ℝ} (hz : 1 < z) (ψ : ℝ) :
    azimPow p z ψ =
      (z ^ 2 - 1) ^ ((p : ℝ) / 2) * ∑ n ∈ Finset.range (p + 1),
        Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) *
          ((ascPochhammer ℝ n).eval (-(p : ℝ)) * (Nat.factorial (p - n) : ℝ) /
            (Nat.factorial (p + n) : ℝ)) *
          Real.assocLegendreFirst (p : ℝ) (n : ℝ) (z / Real.sqrt (z ^ 2 - 1)) := by
  rw [azimPow_apply]; exact Real.sub_cos_pow p hz ψ

/-- Convergent power-series representation of the Gauss hypergeometric function
${}_2F_1(a, b; c; z) = \sum_{n=0}^\infty \frac{(a)_n (b)_n}{n! (c)_n} z^n$ on the open unit disk
`‖z‖ < 1`. -/
theorem hasSum_gaussHypergeometric_series {𝕂 : Type*} [RCLike 𝕂]
    (a b c : 𝕂) {z : 𝕂} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ ((ascPochhammer 𝕂 n).eval a * (ascPochhammer 𝕂 n).eval b) /
        ((Nat.factorial n : 𝕂) * (ascPochhammer 𝕂 n).eval c) * z ^ n)
      (ordinaryHypergeometric a b c z) := by
  refine (hasSum_ordinaryHypergeometric a b c hz).congr_fun fun n ↦ ?_
  dsimp [ordinaryHypergeometricCoefficient]; ring

private lemma ascPochhammer_complex_ofReal (n : ℕ) (x : ℝ) :
    (ascPochhammer ℂ n).eval (x : ℂ) = (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) := by
  induction n with
  | zero => simp [ascPochhammer_zero]
  | succ n ih => simp [ascPochhammer_succ_right, ih]

/-- Gauss hypergeometric representation of the associated Legendre function of the first kind
$P_\nu^\mu(z) = \frac{1}{\Gamma(1 - \mu)} \left(\frac{z + 1}{z - 1}\right)^{\mu/2}
{}_2F_1\!\left(-\nu, \nu + 1; 1 - \mu; \frac{1 - z}{2}\right)$ for `1 < z < 3` and
`∀ k : ℕ, 1 - μ ≠ -k`. -/
theorem assocLegendreFirst_hypergeom (ν : ℝ) {μ : ℝ} (hμ : ∀ k : ℕ, 1 - μ ≠ -k)
    {z : ℝ} (hz1 : 1 < z) (hz3 : z < 3) :
    Real.assocLegendreFirst ν μ z =
      (Real.Gamma (1 - μ))⁻¹ * ((z + 1) / (z - 1)) ^ (μ / 2) *
        ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) ((1 - z) / 2) := by
  rw [Real.assocLegendreFirst_eq_ordinaryHypergeometric ν hμ hz1 hz3]
  congr 1
  have hw : ‖((1 - z) / 2 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have hwC : ‖(((1 - z) / 2 : ℝ) : ℂ)‖ < 1 := by rwa [Complex.norm_real]
  have hR := hasSum_ordinaryHypergeometric (-ν) (ν + 1) (1 - μ) hw
  have hC := hasSum_ordinaryHypergeometric (-(ν : ℂ)) ((ν : ℂ) + 1) (1 - (μ : ℂ)) hwC
  have hre := (Complex.hasSum_re hC).congr_fun fun n ↦ by
    have hterm :
        ordinaryHypergeometricCoefficient (-(ν : ℂ)) ((ν : ℂ) + 1) (1 - (μ : ℂ)) n *
            (((1 - z) / 2 : ℝ) : ℂ) ^ n =
          ((ordinaryHypergeometricCoefficient (-ν) (ν + 1) (1 - μ) n *
            ((1 - z) / 2) ^ n : ℝ) : ℂ) := by
      dsimp [ordinaryHypergeometricCoefficient]
      rw [← Complex.ofReal_neg, ascPochhammer_complex_ofReal,
        show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, ascPochhammer_complex_ofReal,
        show (1 : ℂ) - (μ : ℂ) = ((1 - μ : ℝ) : ℂ) by push_cast; rfl,
        ascPochhammer_complex_ofReal]
      push_cast; rfl
    rw [hterm, Complex.ofReal_re]
  exact hre.unique hR

/-- Azimuthal Fourier cosine series (`HasSum` form) for $h_z(\psi) = (z - \cos\psi)^{-q}$ with
`1 ≤ q` and `1 < z`:
$$\sum_{n=0}^\infty \frac{(z^2 - 1)^{-q/2}}{(q - 1)!} \varepsilon_n \cos(n\psi) (n + q - 1)!\,
  P_{q - 1}^{-n}\!\left(\frac{z}{\sqrt{z^2 - 1}}\right) = \frac{1}{(z - \cos\psi)^q}.$$ -/
theorem azimInvPow_fourier {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 1 < z) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ (z ^ 2 - 1) ^ (-(q : ℝ) / 2) / (Nat.factorial (q - 1) : ℝ) *
        (Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) * (Nat.factorial (n + q - 1) : ℝ) *
          Real.assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (z / Real.sqrt (z ^ 2 - 1))))
      (azimInvPow q z ψ) := by
  rw [azimInvPow_apply]; exact Real.hasSum_inv_sub_cos_pow hq hz ψ

/-- Factored `tsum` form of the azimuthal Fourier cosine series for
$h_z(\psi) = (z - \cos\psi)^{-q}$ with `1 ≤ q` and `1 < z`. -/
theorem azimInvPow_eq_tsum {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 1 < z) (ψ : ℝ) :
    azimInvPow q z ψ =
      (z ^ 2 - 1) ^ (-(q : ℝ) / 2) / (Nat.factorial (q - 1) : ℝ) *
        ∑' n : ℕ, Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) *
          (Nat.factorial (n + q - 1) : ℝ) *
          Real.assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (z / Real.sqrt (z ^ 2 - 1)) := by
  have h := azimInvPow_fourier hq hz ψ
  set c : ℝ := (z ^ 2 - 1) ^ (-(q : ℝ) / 2) / (Nat.factorial (q - 1) : ℝ)
  have hc : c ≠ 0 := div_ne_zero (Real.rpow_pos_of_pos (by nlinarith) _).ne'
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hinner :
      HasSum (fun n : ℕ ↦ Real.neumannFactor n * Real.cos ((n : ℝ) * ψ) *
          (Nat.factorial (n + q - 1) : ℝ) *
          Real.assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (z / Real.sqrt (z ^ 2 - 1)))
        (c⁻¹ * azimInvPow q z ψ) :=
    (h.mul_left c⁻¹).congr_fun fun n ↦ (inv_mul_cancel_left₀ hc _).symm
  rw [hinner.tsum_eq, mul_inv_cancel_left₀ hc]

/-- Azimuthal Fourier cosine series (`HasSum` form) for the unnormalized power-law polyharmonic
fundamental solution $\mathfrak{h}_k^d(x, x')$ in rotationally-invariant coordinates for even
dimension `2 ≤ d`, `k < d / 2`, `0 < R`, `0 < R'`, and `1 < χ`. -/
theorem powFundSol_fourier_hasSum {d k : ℕ} (hd : 2 ≤ d) (heven : Even d) (hklt : k < d / 2)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let χ := toroidalChiRot (d := d) R R' z z'
    let q := d / 2 - k
    HasSum (fun n : ℕ ↦
        (2 * R * R') ^ (-(q : ℤ)) * ((χ ^ 2 - 1) ^ (-(q : ℝ) / 2) /
          (Nat.factorial (q - 1) : ℝ)) *
          (Real.neumannFactor n * Real.cos ((n : ℝ) * (φ - φ')) *
            (Nat.factorial (n + q - 1) : ℝ) *
            Real.assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ))
              (χ / Real.sqrt (χ ^ 2 - 1))))
      (powFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z')) := by
  dsimp only
  rw [powFundSol_rotInv_azim hd heven hklt hR hR' φ φ' hχ]
  refine ((azimInvPow_fourier (by omega : 1 ≤ d / 2 - k) hχ (φ - φ')).mul_left
    ((2 * R * R') ^ (-((d / 2 - k : ℕ) : ℤ)))).congr_fun fun n ↦ ?_
  ring

/-- Azimuthal Fourier cosine expansion of the unnormalized power-law polyharmonic fundamental
solution $\mathfrak{h}_k^d(x, x')$ in rotationally-invariant coordinates for even dimension
`2 ≤ d`, `k < d / 2`, `0 < R`, `0 < R'`, and `1 < χ`, combining `powFundSol_rotInv` and
`azimInvPow_fourier` with `q = d / 2 - k`. -/
theorem powFundSol_fourier_expansion {d k : ℕ} (hd : 2 ≤ d) (heven : Even d) (hklt : k < d / 2)
    {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (φ φ' : ℝ) {z z' : Fin (d - 2) → ℝ}
    (hχ : 1 < toroidalChiRot (d := d) R R' z z') :
    let χ := toroidalChiRot (d := d) R R' z z'
    let q := d / 2 - k
    powFundSol k (rotInvPoint hd R φ z) (rotInvPoint hd R' φ' z') =
      (2 * R * R') ^ (-(q : ℤ)) * ((χ ^ 2 - 1) ^ (-(q : ℝ) / 2) /
        (Nat.factorial (q - 1) : ℝ)) *
        ∑' n : ℕ, Real.neumannFactor n * Real.cos ((n : ℝ) * (φ - φ')) *
          (Nat.factorial (n + q - 1) : ℝ) *
          Real.assocLegendreFirst ((q - 1 : ℕ) : ℝ) (-(n : ℝ)) (χ / Real.sqrt (χ ^ 2 - 1)) := by
  dsimp only
  rw [powFundSol_rotInv_azim hd heven hklt hR hR' φ φ' hχ,
    azimInvPow_eq_tsum (by omega : 1 ≤ d / 2 - k) hχ (φ - φ')]
  ring

end Papers.arxiv_1202_1811
