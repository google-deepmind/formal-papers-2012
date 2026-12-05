module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Averaging operators over
   nondegenerate quadratic surfaces in finite fields", arXiv:1209.1220v2,
   https://arxiv.org/abs/1209.1220v2. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_1220.DimFour
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sharp `L^p → L^r` Averaging Bounds over Split Even-Dimensional Quadratic Surfaces

This module combines the endpoint averaging estimates for `d = 4` and even `d ≥ 6` with Riesz–Thorin
interpolation, `L^p` duality, and the three necessary test-function constructions (point mass at the
origin, indicator of the quadric surface, and indicator of a `d / 2`-dimensional totally isotropic
subspace) to prove the complete necessary and sufficient `L^p → L^r` averaging characterization in
even dimensions `d ≥ 4`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1209_1220.lpNorm_averagingOp_endpoint_even_le`: unified strong-type endpoint
  averaging bound `‖A_S f‖_{L^{d-1}(dx)} ≤ C_d ‖f‖_{L^{d(d-1)/(d^2-2d+2)}(dx)}` for even `d ≥ 4`.
* `Papers.arxiv_1209_1220.lpNorm_averagingOp_pentagon_le`: uniform `L^p → L^r` sufficiency across
  all odd-characteristic finite fields and nondegenerate diagonal quadrics whenever `(1/p, 1/r)`
  lies in `averagingExponentPentagon d`.
* `Papers.arxiv_1209_1220.mem_averagingExponentPentagon_of_unbounded_splitQuadric`: necessity of
  the five-vertex exponent pentagon from uniform boundedness over arbitrarily large
  odd-characteristic finite fields carrying split quadrics.
* `Papers.arxiv_1209_1220.splitQuadricAveragingBounded_iff_mem_pentagon`,
  `Papers.arxiv_1209_1220.quadricFormAveragingBounded_iff_mem_pentagon`,
  `Papers.arxiv_1209_1220.diagQuadricAveragingBounded_iff_mem_pentagon`: the main necessary and
  sufficient `L^p → L^r` averaging theorems in class-uniform diagonal, general nondegenerate
  `QuadraticForm`, and base-field extension forms.
* `Papers.arxiv_1209_1220.alternating_diagQuadric_averagingBounded_endpoint`,
  `Papers.arxiv_1209_1220.not_splitQuadricAveragingBounded_spherical_endpoint`: intended-domain
  non-vacuity witness on alternating split quadrics and sharpness witness at the spherical
  Stein–Tomas exponent `(d/(d+1), 1/(d+1))`.

## Source correspondence

* Section 1 (lines 121–152, Theorem 1.2 `\label{mainthm}`, equation `\label{imnec}`, Remark 1.3,
  Remark 1.4 `\label{remgo}`, equation `\label{rema}`): all declarations in this module.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1209_1220

/-! ### 1. Unified Even-Dimension Endpoint Estimate and Sufficiency on the Pentagon -/

/-- Unified strong-type endpoint averaging inequality in all even dimensions `4 ≤ d`:
`‖averagingOp (diagQuadric a) f‖_{L^{d-1}(dx)} ≤ C_d ‖f‖_{L^{d(d-1)/(d^2-2d+2)}(dx)}` with `C_d > 0`
independent of the odd-characteristic finite field `F`, weights `a`, and function `f`. -/
theorem lpNorm_averagingOp_endpoint_even_le {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (a : Fin d → F), (∀ i, a i ≠ 0) →
        ∀ (f : (Fin d → F) → ℂ),
          MeasureTheory.lpNorm (averagingOp (diagQuadric a) f) ((d : ℝ≥0∞) - 1)
              (normCountMeasure F d) ≤
            C * MeasureTheory.lpNorm f
              (ENNReal.ofReal (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)))
              (normCountMeasure F d) := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hd
  rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
  · obtain ⟨C, hC, h4⟩ := lpNorm_averagingOp_endpoint_dim4_le
    refine ⟨C, hC, fun F _ _ hF a ha f ↦ ?_⟩
    have hr : (((2 * 2 : ℕ) : ℝ≥0∞) - 1) = 3 := by
      have h4' : ((2 * 2 : ℕ) : ℝ≥0∞) = 4 := by norm_num
      rw [h4']
      have h31 : (3 : ℝ≥0∞) + 1 = 4 := by norm_num
      rw [← h31, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
    have hp : ((((2 * 2 : ℕ) : ℝ) ^ 2 - (2 * 2 : ℕ)) /
        (((2 * 2 : ℕ) : ℝ) ^ 2 - 2 * (2 * 2 : ℕ) + 2)) = (6 / 5 : ℝ) := by norm_num
    rw [hr, hp]
    exact h4 F hF a ha f
  · exact lpNorm_averagingOp_endpoint_dim_ge_six_le (even_two_mul k) (by omega)

private noncomputable def expOfRecip (x : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal x)⁻¹

private lemma expOfRecip_inv {x : ℝ} :
    (expOfRecip x)⁻¹ = ENNReal.ofReal x :=
  inv_inv _

private lemma one_le_expOfRecip {x : ℝ} (hx1 : x ≤ 1) :
    1 ≤ expOfRecip x := by
  dsimp [expOfRecip]
  rw [ENNReal.one_le_inv]
  calc ENNReal.ofReal x ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hx1
    _ = 1 := ENNReal.ofReal_one

private lemma expOfRecip_toReal_inv {s : ℝ≥0∞} (hs : 1 ≤ s) :
    expOfRecip (s⁻¹).toReal = s := by
  have hinv_le : s⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hs
  have hne_top : s⁻¹ ≠ ∞ := (lt_of_le_of_lt hinv_le ENNReal.one_lt_top).ne
  dsimp [expOfRecip]
  rw [ENNReal.ofReal_toReal hne_top, inv_inv]

/-- Sufficiency of `averagingExponentPentagon d`: for every even `4 ≤ d` and every exponent pair
`1 ≤ p, r ≤ ∞` with `((p⁻¹).toReal, (r⁻¹).toReal) ∈ averagingExponentPentagon d`, the averaging
operator `averagingOp (diagQuadric a)` is `L^p → L^r` bounded uniformly across all
odd-characteristic finite fields `F` and nondegenerate diagonal weight tuples `a : Fin d → F`. -/
theorem lpNorm_averagingOp_pentagon_le {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hmem : ((p⁻¹).toReal, (r⁻¹).toReal) ∈ averagingExponentPentagon d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F], ringChar F ≠ 2 →
      ∀ (a : Fin d → F), (∀ i, a i ≠ 0) →
        ∀ (f : (Fin d → F) → ℂ),
          MeasureTheory.lpNorm (averagingOp (diagQuadric a) f) r (normCountMeasure F d) ≤
            C * MeasureTheory.lpNorm f p (normCountMeasure F d) := by
  obtain ⟨C₀, hC₀_pos, hend⟩ := lpNorm_averagingOp_endpoint_even_le hd hd4
  let M : ℝ := max C₀ 1
  have hM_ge_one : 1 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hM_ge_C₀ : C₀ ≤ M := le_max_left _ _
  refine ⟨M, hM_pos, fun F _ _ hF a ha f ↦ ?_⟩
  let S : Set (ℝ × ℝ) := {xy | 0 ≤ xy.1 ∧ xy.1 ≤ 1 ∧ 0 ≤ xy.2 ∧ xy.2 ≤ 1 ∧
    ∀ g : (Fin d → F) → ℂ,
      MeasureTheory.lpNorm (averagingOp (diagQuadric a) g) (expOfRecip xy.2)
          (normCountMeasure F d) ≤
        M * MeasureTheory.lpNorm g (expOfRecip xy.1) (normCountMeasure F d)}
  have hconv : Convex ℝ S := by
    rintro ⟨x₀, y₀⟩ ⟨hx₀0, hx₀1, hy₀0, hy₀1, hb₀⟩ ⟨x₁, y₁⟩ ⟨hx₁0, hx₁1, hy₁0, hy₁1, hb₁⟩
      w₀ w₁ hw₀ hw₁ hwsum
    dsimp [S] at hb₀ hb₁ ⊢
    refine ⟨by positivity, ?_, by positivity, ?_, fun g ↦ ?_⟩
    · calc w₀ * x₀ + w₁ * x₁ ≤ w₀ * 1 + w₁ * 1 := by gcongr
        _ = 1 := by linarith
    · calc w₀ * y₀ + w₁ * y₁ ≤ w₀ * 1 + w₁ * 1 := by gcongr
        _ = 1 := by linarith
    · rcases hw₀.eq_or_lt with rfl | hw₀_pos
      · have hw₁1 : w₁ = 1 := by linarith
        simpa [hw₁1] using hb₁ g
      · rcases hw₁.eq_or_lt with rfl | hw₁_pos
        · have hw₀1 : w₀ = 1 := by linarith
          simpa [hw₀1] using hb₀ g
        · have hw₀_eq : w₀ = 1 - w₁ := by linarith
          have hθ : w₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw₁_pos, by linarith⟩
          have hp_interp : (expOfRecip (w₀ * x₀ + w₁ * x₁))⁻¹ =
              ENNReal.ofReal (1 - w₁) * (expOfRecip x₀)⁻¹ +
                ENNReal.ofReal w₁ * (expOfRecip x₁)⁻¹ := by
            rw [expOfRecip_inv, expOfRecip_inv, expOfRecip_inv, ← hw₀_eq,
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul hw₀, ENNReal.ofReal_mul hw₁]
          have hq_interp : (expOfRecip (w₀ * y₀ + w₁ * y₁))⁻¹ =
              ENNReal.ofReal (1 - w₁) * (expOfRecip y₀)⁻¹ +
                ENNReal.ofReal w₁ * (expOfRecip y₁)⁻¹ := by
            rw [expOfRecip_inv, expOfRecip_inv, expOfRecip_inv, ← hw₀_eq,
              ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul hw₀, ENNReal.ofReal_mul hw₁]
          have hrt := rieszThorin_normCountMeasure (averagingOpLinearMap (diagQuadric a))
            (one_le_expOfRecip hy₀1) (one_le_expOfRecip hy₁1) hθ hp_interp hq_interp
            hM_pos.le hM_pos.le
            (fun u ↦ by simpa only [averagingOpLinearMap_apply] using hb₀ u)
            (fun u ↦ by simpa only [averagingOpLinearMap_apply] using hb₁ u) g
          have hMpow : M ^ (1 - w₁) * M ^ w₁ = M := by
            rw [← Real.rpow_add hM_pos, sub_add_cancel, Real.rpow_one]
          simpa [hMpow, averagingOpLinearMap_apply] using hrt
  have hd_real : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  let x₃ : ℝ := ((d : ℝ) ^ 2 - 2 * d + 2) / (d * (d - 1))
  let y₃ : ℝ := 1 / ((d : ℝ) - 1)
  have hx₃0 : 0 < x₃ := by
    dsimp [x₃]; exact div_pos (by nlinarith) (mul_pos hd0 hd1)
  have hx₃1 : x₃ ≤ 1 := by
    dsimp [x₃]; rw [div_le_one (mul_pos hd0 hd1)]; nlinarith
  have hy₃0 : 0 < y₃ := by dsimp [y₃]; positivity
  have hy₃1 : y₃ ≤ 1 := by dsimp [y₃]; rw [div_le_one hd1]; linarith
  have hxp₃ : expOfRecip x₃ =
      ENNReal.ofReal (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2)) := by
    dsimp [expOfRecip, x₃]
    rw [← ENNReal.ofReal_inv_of_pos hx₃0]
    congr 1
    rw [inv_div]
    ring
  have hyp₃ : expOfRecip y₃ = (d : ℝ≥0∞) - 1 := by
    dsimp [expOfRecip, y₃]
    rw [← ENNReal.ofReal_inv_of_pos hy₃0, inv_div, div_one,
      ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hV3_mem : (x₃, y₃) ∈ S := by
    refine ⟨hx₃0.le, hx₃1, hy₃0.le, hy₃1, fun g ↦ ?_⟩
    rw [hxp₃, hyp₃]
    exact (hend F hF a ha g).trans
      (mul_le_mul_of_nonneg_right hM_ge_C₀ MeasureTheory.lpNorm_nonneg)
  have hverts : averagingExponentVertices d ⊆ S := by
    intro xy hxy
    rw [averagingExponentVertices_def] at hxy
    rcases hxy with rfl | rfl | rfl | rfl | rfl
    · refine ⟨le_rfl, zero_le_one, le_rfl, zero_le_one, fun g ↦ ?_⟩
      have h0 : expOfRecip 0 = ∞ := by simp [expOfRecip]
      rw [h0]
      calc MeasureTheory.lpNorm (averagingOp (diagQuadric a) g) ∞ (normCountMeasure F d)
          ≤ 1 * MeasureTheory.lpNorm g ∞ (normCountMeasure F d) := by
            rw [one_mul]; exact lpNorm_averagingOp_top_le (diagQuadric a) g
        _ ≤ M * MeasureTheory.lpNorm g ∞ (normCountMeasure F d) :=
            mul_le_mul_of_nonneg_right hM_ge_one MeasureTheory.lpNorm_nonneg
    · refine ⟨le_rfl, zero_le_one, zero_le_one, le_rfl, fun g ↦ ?_⟩
      have h0 : expOfRecip 0 = ∞ := by simp [expOfRecip]
      have h1 : expOfRecip 1 = 1 := by simp [expOfRecip]
      rw [h0, h1]
      calc MeasureTheory.lpNorm (averagingOp (diagQuadric a) g) 1 (normCountMeasure F d)
          ≤ 1 * MeasureTheory.lpNorm g ∞ (normCountMeasure F d) := by
            rw [one_mul]; exact lpNorm_averagingOp_le_of_le (diagQuadric a) g le_rfl le_top
        _ ≤ M * MeasureTheory.lpNorm g ∞ (normCountMeasure F d) :=
            mul_le_mul_of_nonneg_right hM_ge_one MeasureTheory.lpNorm_nonneg
    · refine ⟨zero_le_one, le_rfl, zero_le_one, le_rfl, fun g ↦ ?_⟩
      have h1 : expOfRecip 1 = 1 := by simp [expOfRecip]
      rw [h1]
      calc MeasureTheory.lpNorm (averagingOp (diagQuadric a) g) 1 (normCountMeasure F d)
          ≤ 1 * MeasureTheory.lpNorm g 1 (normCountMeasure F d) := by
            rw [one_mul]; exact lpNorm_averagingOp_one_le (diagQuadric a) g
        _ ≤ M * MeasureTheory.lpNorm g 1 (normCountMeasure F d) :=
            mul_le_mul_of_nonneg_right hM_ge_one MeasureTheory.lpNorm_nonneg
    · exact hV3_mem
    · let x₄ : ℝ := ((d : ℝ) - 2) / (d - 1)
      let y₄ : ℝ := ((d : ℝ) - 2) / (d * (d - 1))
      have hx₄_eq : x₄ = 1 - y₃ := by dsimp [x₄, y₃]; field_simp; ring
      have hy₄_eq : y₄ = 1 - x₃ := by dsimp [y₄, x₃]; field_simp; ring
      have hx₄0 : 0 ≤ x₄ := by rw [hx₄_eq]; linarith
      have hx₄1 : x₄ ≤ 1 := by rw [hx₄_eq]; linarith
      have hy₄0 : 0 ≤ y₄ := by rw [hy₄_eq]; linarith
      have hy₄1 : y₄ ≤ 1 := by rw [hy₄_eq]; linarith
      refine ⟨hx₄0, hx₄1, hy₄0, hy₄1, fun g ↦ ?_⟩
      have hconj_p : (expOfRecip x₃).HolderConjugate (expOfRecip y₄) := by
        rw [ENNReal.holderConjugate_iff, expOfRecip_inv, expOfRecip_inv,
          ← ENNReal.ofReal_add hx₃0.le hy₄0, hy₄_eq, add_sub_cancel, ENNReal.ofReal_one]
      have hconj_r : (expOfRecip y₃).HolderConjugate (expOfRecip x₄) := by
        rw [ENNReal.holderConjugate_iff, expOfRecip_inv, expOfRecip_inv,
          ← ENNReal.ofReal_add hy₃0.le hx₄0, hx₄_eq, add_sub_cancel, ENNReal.ofReal_one]
      exact @lpNorm_averagingOp_dual_of_neg_mem F _ _ d (diagQuadric a)
        (fun _ ↦ neg_mem_diagQuadric) (expOfRecip x₃) (expOfRecip y₄)
        (expOfRecip y₃) (expOfRecip x₄) hconj_p hconj_r M hM_pos.le hV3_mem.2.2.2.2 g
  rw [averagingExponentPentagon_def] at hmem
  have hxyS : ((p⁻¹).toReal, (r⁻¹).toReal) ∈ S :=
    convexHull_min hverts hconv hmem
  have hp_eq := expOfRecip_toReal_inv hp
  have hr_eq := expOfRecip_toReal_inv hr
  simpa only [hp_eq, hr_eq] using hxyS.2.2.2.2 f

/-! ### 2. Necessary Test-Function Bounds and Pentagon Necessity -/

private lemma lpNorm_indicator_one_rpow {F : Type*} [Fintype F] {d : ℕ}
    {A : Set (Fin d → F)} (hA : A.Nonempty) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    MeasureTheory.lpNorm (A.indicator (1 : (Fin d → F) → ℂ)) s (normCountMeasure F d) =
      (((Fintype.card F : ℝ) ^ d)⁻¹ * (A.ncard : ℝ)) ^ (s⁻¹).toReal := by
  rcases eq_or_ne s ∞ with rfl | hstop
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
    apply le_antisymm
    · rw [lpNorm_normCountMeasure_top_le_iff _ zero_le_one]
      intro x
      by_cases hx : x ∈ A <;> simp [hx]
    · obtain ⟨x₀, hx₀⟩ := hA
      have hle := norm_le_lpNorm_normCountMeasure_top (A.indicator (1 : (Fin d → F) → ℂ)) x₀
      simpa [hx₀] using hle
  · have hs0 : s ≠ 0 := (lt_of_lt_of_le zero_lt_one hs).ne'
    rw [lpNorm_normCountMeasure_indicator_one A hs0 hstop, ENNReal.toReal_inv]

private lemma le_zero_of_unbounded_rpow_le {α B : ℝ} (hB : 0 < B)
    (h : ∀ N : ℕ, ∃ q : ℕ, N ≤ q ∧ 3 ≤ q ∧ (q : ℝ) ^ α ≤ B) : α ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨N, hN⟩ := exists_nat_gt ((max B 1) ^ α⁻¹)
  obtain ⟨q, hNq, hq3, hqB⟩ := h N
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hgt : (max B 1) ^ α⁻¹ < (q : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hNq)
  have hrpow : ((max B 1) ^ α⁻¹) ^ α < (q : ℝ) ^ α :=
    Real.rpow_lt_rpow (by positivity) hgt hpos
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hpos.ne', Real.rpow_one] at hrpow
  linarith [le_max_left B 1]

/-- Necessity of `averagingExponentPentagon d`: if a single constant `C > 0` bounds
`averagingOp (diagQuadric a)` from `L^p(dx)` to `L^r(dx)` (`1 ≤ p, r ≤ ∞`) across arbitrarily large
odd-characteristic finite fields `E` carrying a nondegenerate diagonal quadric `diagQuadric a` with
`ContainsHalfDimSubspace (diagQuadric a)`, then `((p⁻¹).toReal, (r⁻¹).toReal)` lies in
`averagingExponentPentagon d`. -/
theorem mem_averagingExponentPentagon_of_unbounded_splitQuadric {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) {C : ℝ} (hC : 0 < C)
    (hunif : ∀ N : ℕ, ∃ (E : Type) (_ : Field E) (_ : Fintype E),
      N ≤ Fintype.card E ∧ ringChar E ≠ 2 ∧
        ∃ a : Fin d → E, (∀ i, a i ≠ 0) ∧ ContainsHalfDimSubspace (diagQuadric a) ∧
          ∀ f : (Fin d → E) → ℂ,
            MeasureTheory.lpNorm (averagingOp (diagQuadric a) f) r (normCountMeasure E d) ≤
              C * MeasureTheory.lpNorm f p (normCountMeasure E d)) :
    ((p⁻¹).toReal, (r⁻¹).toReal) ∈ averagingExponentPentagon d := by
  let x : ℝ := (p⁻¹).toReal
  let y : ℝ := (r⁻¹).toReal
  have hx0 : 0 ≤ x := ENNReal.toReal_nonneg
  have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
  have hx1 : x ≤ 1 := by
    have hinv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top hinv
    simpa [x] using hle
  have hy1 : y ≤ 1 := by
    have hinv : r⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hr
    have hle := ENNReal.toReal_mono ENNReal.one_ne_top hinv
    simpa [y] using hle
  rw [mem_averagingExponentPentagon_iff (by omega : 3 ≤ d)]
  refine ⟨hx0, hy1, ?_, ?_, ?_⟩
  · -- Surface-indicator test function `f = 1_S` evaluated at `0`: proves `x ≤ d * y`.
    have hα : x - (d : ℝ) * y ≤ 0 := by
      refine le_zero_of_unbounded_rpow_le (B := 2 * C) (by positivity) fun N ↦ ?_
      obtain ⟨E, _, _, hNE, hchar, a, ha, _, hbdd⟩ := hunif (max N 3)
      let q : ℝ := Fintype.card E
      have hq3_nat : 3 ≤ Fintype.card E := le_trans (le_max_right N 3) hNE
      have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < Fintype.card E)
      let S := diagQuadric a
      have hS_bounds := card_diagQuadric_bounds hchar hd hd4 ha
      have hS_pos_nat : 0 < S.ncard := ncard_diagQuadric_pos a
      have hS_pos : 0 < (S.ncard : ℝ) := by exact_mod_cast hS_pos_nat
      have havg0 : averagingOp S (S.indicator (1 : (Fin d → E) → ℂ)) 0 = 1 := by
        rw [averagingOp_def]
        have hsum : (∑ w : Fin d → E,
            S.indicator (fun w ↦ S.indicator (1 : (Fin d → E) → ℂ) (0 - w)) w) =
            (S.ncard : ℂ) := by
          have hpt : ∀ w : Fin d → E,
              S.indicator (fun w ↦ S.indicator (1 : (Fin d → E) → ℂ) (0 - w)) w =
                ((S.indicator (fun _ ↦ (1 : ℝ)) w : ℝ) : ℂ) := by
            intro w
            by_cases hw : w ∈ S
            · have hnw : (0 : Fin d → E) - w ∈ S := by
                rw [zero_sub]; exact neg_mem_diagQuadric hw
              rw [Set.indicator_of_mem hw, Set.indicator_of_mem hnw, Set.indicator_of_mem hw]
              simp
            · simp [hw]
          simp_rw [hpt, ← Complex.ofReal_sum]
          congr 1
          classical
          have h1 : (∑ w : Fin d → E, S.indicator (fun _ ↦ (1 : ℝ)) w) =
              ∑ w : Fin d → E, if w ∈ S then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun w _ ↦ by by_cases hw : w ∈ S <;> simp [hw]
          rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_one,
            ← Set.ncard_coe_finset (Finset.univ.filter (· ∈ S))]
          congr 2
          ext w
          simp
        rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hS_pos_nat.ne')]
      have hdom : MeasureTheory.lpNorm (({0} : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ))
            r (normCountMeasure E d) ≤
          MeasureTheory.lpNorm (averagingOp S (S.indicator (1 : (Fin d → E) → ℂ)))
            r (normCountMeasure E d) := by
        refine lpNorm_normCountMeasure_mono r fun z ↦ ?_
        by_cases hz : z = 0
        · subst hz; simp [havg0]
        · simp [hz]
      have hL : MeasureTheory.lpNorm (({0} : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ))
          r (normCountMeasure E d) = q ^ (-(d : ℝ) * y) := by
        rw [lpNorm_indicator_one_rpow (Set.singleton_nonempty 0) hr, Set.ncard_singleton,
          Nat.cast_one, mul_one, ← Real.rpow_natCast q d, ← Real.rpow_neg hq_pos.le,
          ← Real.rpow_mul hq_pos.le]
      have hR : MeasureTheory.lpNorm (S.indicator (1 : (Fin d → E) → ℂ))
          p (normCountMeasure E d) ≤ 2 * q ^ (-x) := by
        rw [lpNorm_indicator_one_rpow (diagQuadric_nonempty a) hp]
        have hfrac : (q ^ d)⁻¹ * (S.ncard : ℝ) ≤ 2 * q ^ (-1 : ℝ) := by
          have hd_pow : q ^ d = q ^ (d - 1) * q := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
          calc (q ^ d)⁻¹ * (S.ncard : ℝ)
              ≤ (q ^ d)⁻¹ * (2 * q ^ (d - 1)) :=
                mul_le_mul_of_nonneg_left hS_bounds.2 (by positivity)
            _ = 2 * q⁻¹ := by
                rw [hd_pow, mul_inv]
                have hne : q ^ (d - 1) ≠ 0 := pow_ne_zero _ hq_pos.ne'
                field_simp
            _ = 2 * q ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        calc ((q ^ d)⁻¹ * (S.ncard : ℝ)) ^ x
            ≤ (2 * q ^ (-1 : ℝ)) ^ x := Real.rpow_le_rpow (by positivity) hfrac hx0
          _ = (2 : ℝ) ^ x * q ^ (-x) := by
              rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hq_pos.le _),
                ← Real.rpow_mul hq_pos.le, neg_one_mul]
          _ ≤ 2 * q ^ (-x) := by
              have h2x : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hx1
              rw [Real.rpow_one] at h2x
              exact mul_le_mul_of_nonneg_right h2x (Real.rpow_nonneg hq_pos.le _)
      have hineq : q ^ (-(d : ℝ) * y) ≤ C * (2 * q ^ (-x)) :=
        (hL ▸ hdom).trans ((hbdd _).trans (mul_le_mul_of_nonneg_left hR hC.le))
      refine ⟨Fintype.card E, le_trans (le_max_left N 3) hNE, hq3_nat, ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hineq (Real.rpow_nonneg hq_pos.le x)
      have hL2 : q ^ (-(d : ℝ) * y) * q ^ x = q ^ (x - (d : ℝ) * y) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      have hR2 : C * (2 * q ^ (-x)) * q ^ x = 2 * C := by
        calc C * (2 * q ^ (-x)) * q ^ x = 2 * C * (q ^ (-x) * q ^ x) := by ring
          _ = 2 * C := by rw [← Real.rpow_add hq_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      linarith
    linarith
  · -- Point-mass test function `f = 1_{0}`: proves `d * x - y ≤ d - 1`.
    have hα : (d : ℝ) * x - y - ((d : ℝ) - 1) ≤ 0 := by
      refine le_zero_of_unbounded_rpow_le (B := 4 * C) (by positivity) fun N ↦ ?_
      obtain ⟨E, _, _, hNE, hchar, a, ha, _, hbdd⟩ := hunif (max N 3)
      let q : ℝ := Fintype.card E
      have hq3_nat : 3 ≤ Fintype.card E := le_trans (le_max_right N 3) hNE
      have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < Fintype.card E)
      let S := diagQuadric a
      have hS_bounds := card_diagQuadric_bounds hchar hd hd4 ha
      have havg_eq : averagingOp S (({0} : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ)) =
          (((S.ncard : ℝ)⁻¹ : ℝ) : ℂ) • S.indicator (1 : (Fin d → E) → ℂ) := by
        ext z
        rw [averagingOp_def, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem hz, Pi.one_apply, mul_one, Finset.sum_eq_single z]
          · simp [hz]
          · intro w _ hwz
            have hne : z - w ≠ 0 := sub_ne_zero.2 (Ne.symm hwz)
            by_cases hw : w ∈ S <;> simp [hw, hne]
          · intro hmem; exact absurd (Finset.mem_univ z) hmem
        · rw [Set.indicator_of_notMem hz, mul_zero]
          have hsum0 : (∑ w : Fin d → E,
              S.indicator (fun w ↦ ({0} : Set (Fin d → E)).indicator
                (1 : (Fin d → E) → ℂ) (z - w)) w) = 0 := by
            refine Finset.sum_eq_zero fun w _ ↦ ?_
            by_cases hw : w ∈ S
            · have hne : z - w ≠ 0 := fun h0 ↦ hz (sub_eq_zero.1 h0 ▸ hw)
              simp [hw, hne]
            · simp [hw]
          rw [hsum0, mul_zero]
      have hL : (4 : ℝ)⁻¹ * q ^ (-((d : ℝ) - 1) - y) ≤
          MeasureTheory.lpNorm
            (averagingOp S (({0} : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ)))
            r (normCountMeasure E d) := by
        rw [havg_eq, lpNorm_normCountMeasure_const_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity),
          lpNorm_indicator_one_rpow (diagQuadric_nonempty a) hr]
        have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        have hinvS : (2 : ℝ)⁻¹ * q ^ (-((d : ℝ) - 1)) ≤ (S.ncard : ℝ)⁻¹ := by
          have hS_pos : 0 < (S.ncard : ℝ) := by exact_mod_cast ncard_diagQuadric_pos a
          rw [← hd_sub, Real.rpow_neg hq_pos.le, Real.rpow_natCast, ← mul_inv,
            inv_le_inv₀ (by positivity) hS_pos]
          exact hS_bounds.2
        have hfrac : (2 : ℝ)⁻¹ * q ^ (-1 : ℝ) ≤ (q ^ d)⁻¹ * (S.ncard : ℝ) := by
          have hd_pow : q ^ d = q ^ (d - 1) * q := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
          calc (2 : ℝ)⁻¹ * q ^ (-1 : ℝ)
              = (q ^ d)⁻¹ * (q ^ (d - 1) / 2) := by
                rw [hd_pow, Real.rpow_neg_one]
                have hne : q ^ (d - 1) ≠ 0 := pow_ne_zero _ hq_pos.ne'
                field_simp
            _ ≤ (q ^ d)⁻¹ * (S.ncard : ℝ) :=
                mul_le_mul_of_nonneg_left hS_bounds.1 (by positivity)
        have hpow_y : (2 : ℝ)⁻¹ * q ^ (-y) ≤ ((q ^ d)⁻¹ * (S.ncard : ℝ)) ^ y := by
          have h2y : (2 : ℝ)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ y := by
            have h1 : (2 : ℝ)⁻¹ = ((2 : ℝ)⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
            nth_rw 1 [h1]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hy1
          calc (2 : ℝ)⁻¹ * q ^ (-y)
              ≤ ((2 : ℝ)⁻¹) ^ y * (q ^ (-1 : ℝ)) ^ y := by
                rw [← Real.rpow_mul hq_pos.le, neg_one_mul]
                exact mul_le_mul_of_nonneg_right h2y (Real.rpow_nonneg hq_pos.le _)
            _ = ((2 : ℝ)⁻¹ * q ^ (-1 : ℝ)) ^ y :=
                (Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq_pos.le _)).symm
            _ ≤ ((q ^ d)⁻¹ * (S.ncard : ℝ)) ^ y :=
                Real.rpow_le_rpow (by positivity) hfrac hy0
        calc (4 : ℝ)⁻¹ * q ^ (-((d : ℝ) - 1) - y)
            = ((2 : ℝ)⁻¹ * q ^ (-((d : ℝ) - 1))) * ((2 : ℝ)⁻¹ * q ^ (-y)) := by
              rw [show -((d : ℝ) - 1) - y = -((d : ℝ) - 1) + -y by ring, Real.rpow_add hq_pos]
              ring
          _ ≤ (S.ncard : ℝ)⁻¹ * (((q ^ d)⁻¹ * (S.ncard : ℝ)) ^ y) :=
              mul_le_mul hinvS hpow_y (by positivity) (by positivity)
      have hR : MeasureTheory.lpNorm
          (({0} : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ)) p (normCountMeasure E d) =
          q ^ (-(d : ℝ) * x) := by
        rw [lpNorm_indicator_one_rpow (Set.singleton_nonempty 0) hp, Set.ncard_singleton,
          Nat.cast_one, mul_one, ← Real.rpow_natCast q d, ← Real.rpow_neg hq_pos.le,
          ← Real.rpow_mul hq_pos.le]
      have hineq : (4 : ℝ)⁻¹ * q ^ (-((d : ℝ) - 1) - y) ≤ C * q ^ (-(d : ℝ) * x) :=
        hL.trans (hR ▸ hbdd _)
      refine ⟨Fintype.card E, le_trans (le_max_left N 3) hNE, hq3_nat, ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hineq (Real.rpow_nonneg hq_pos.le ((d : ℝ) * x))
      have hL2 : (4 : ℝ)⁻¹ * q ^ (-((d : ℝ) - 1) - y) * q ^ ((d : ℝ) * x) =
          (4 : ℝ)⁻¹ * q ^ ((d : ℝ) * x - y - ((d : ℝ) - 1)) := by
        rw [mul_assoc, ← Real.rpow_add hq_pos]; congr 2; ring
      have hR2 : C * q ^ (-(d : ℝ) * x) * q ^ ((d : ℝ) * x) = C := by
        rw [mul_assoc, ← Real.rpow_add hq_pos,
          show -(d : ℝ) * x + (d : ℝ) * x = 0 by ring, Real.rpow_zero, mul_one]
      linarith
    linarith
  · -- Subspace-indicator test function `f = 1_H`: proves `d * (x - y) ≤ d - 2`.
    have hα : ((d : ℝ) * (x - y) - ((d : ℝ) - 2)) / 2 ≤ 0 := by
      refine le_zero_of_unbounded_rpow_le (B := 2 * C) (by positivity) fun N ↦ ?_
      obtain ⟨E, _, _, hNE, hchar, a, ha, hH, hbdd⟩ := hunif (max N 3)
      rw [containsHalfDimSubspace_def] at hH
      obtain ⟨H, hH_dim, hH_sub⟩ := hH
      let q : ℝ := Fintype.card E
      have hq3_nat : 3 ≤ Fintype.card E := le_trans (le_max_right N 3) hNE
      have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast (by omega : 0 < Fintype.card E)
      let S := diagQuadric a
      have hS_bounds := card_diagQuadric_bounds hchar hd hd4 ha
      have hH_ncard : ((H : Set (Fin d → E)).ncard : ℝ) = q ^ (d / 2) := by
        have h2 : Nat.card H = Nat.card E ^ Module.finrank E H := Module.natCard_eq_pow_finrank
        have h3 : (H : Set (Fin d → E)).ncard = Nat.card H := by
          change Nat.card (H : Set (Fin d → E)) = Nat.card H
          rfl
        rw [h3, h2, hH_dim, Nat.card_eq_fintype_card, Nat.cast_pow]
      have hd_half : ((d / 2 : ℕ) : ℝ) = (d : ℝ) / 2 := by
        obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hd
        rw [Nat.mul_div_right _ zero_lt_two]; push_cast; ring
      have hH_frac : (q ^ d)⁻¹ * ((H : Set (Fin d → E)).ncard : ℝ) = q ^ (-((d : ℝ) / 2)) := by
        rw [hH_ncard, ← Real.rpow_natCast q d, ← Real.rpow_neg hq_pos.le,
          ← Real.rpow_natCast q (d / 2), hd_half, ← Real.rpow_add hq_pos]
        congr 1; ring
      have hH_nonempty : (H : Set (Fin d → E)).Nonempty := ⟨0, H.zero_mem⟩
      have hR : MeasureTheory.lpNorm ((H : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ))
          p (normCountMeasure E d) = q ^ (-(d : ℝ) * x / 2) := by
        rw [lpNorm_indicator_one_rpow hH_nonempty hp, hH_frac, ← Real.rpow_mul hq_pos.le]
        congr 1; ring
      have hpt_H : ∀ z ∈ H, (2 : ℝ)⁻¹ * q ^ (1 - (d : ℝ) / 2) ≤
          ‖averagingOp S ((H : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ)) z‖ := by
        intro z hz
        have hsum_real : averagingOp S
            ((H : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ)) z =
            (((S.ncard : ℝ)⁻¹ * ∑ w : Fin d → E,
              S.indicator (fun w ↦ (H : Set (Fin d → E)).indicator (fun _ ↦ (1 : ℝ)) (z - w)) w :
                ℝ) : ℂ) := by
          rw [averagingOp_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
            Complex.ofReal_sum]
          congr 1
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : w ∈ S <;> by_cases hzw : z - w ∈ H <;> simp [hw, hzw]
        rw [hsum_real, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun w _ ↦ by
            by_cases hw : w ∈ S <;> by_cases hzw : z - w ∈ H <;> simp [hw, hzw]))]
        have hsum_ge : ((H : Set (Fin d → E)).ncard : ℝ) ≤
            ∑ w : Fin d → E, S.indicator
              (fun w ↦ (H : Set (Fin d → E)).indicator (fun _ ↦ (1 : ℝ)) (z - w)) w := by
          classical
          have hcard_H : ((H : Set (Fin d → E)).ncard : ℝ) =
              ∑ w : Fin d → E, (H : Set (Fin d → E)).indicator (fun _ ↦ (1 : ℝ)) w := by
            have h1 : (∑ w : Fin d → E, (H : Set (Fin d → E)).indicator (fun _ ↦ (1 : ℝ)) w) =
                ∑ w : Fin d → E, if w ∈ H then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun w _ ↦ by by_cases hw : w ∈ H <;> simp [hw]
            rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_one,
              ← Set.ncard_coe_finset (Finset.univ.filter (· ∈ H))]
            congr 1; symm; congr 1; ext w; simp
          rw [hcard_H]
          refine Finset.sum_le_sum fun w _ ↦ ?_
          by_cases hwH : w ∈ H
          · have hwS : w ∈ S := hH_sub hwH
            have hzwH : z - w ∈ (H : Set (Fin d → E)) := H.sub_mem hz hwH
            rw [Set.indicator_of_mem hwH, Set.indicator_of_mem hwS, Set.indicator_of_mem hzwH]
          · have hwH' : w ∉ (H : Set (Fin d → E)) := hwH
            rw [Set.indicator_of_notMem hwH']
            by_cases hwS : w ∈ S <;> by_cases hzw : z - w ∈ H <;> simp [hwS, hzw]
        have hS_pos : 0 < (S.ncard : ℝ) := by exact_mod_cast ncard_diagQuadric_pos a
        have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        calc (2 : ℝ)⁻¹ * q ^ (1 - (d : ℝ) / 2)
            = (2 * q ^ (d - 1))⁻¹ * q ^ (d / 2) := by
              rw [mul_inv, ← Real.rpow_natCast q (d - 1), hd_sub, ← Real.rpow_neg hq_pos.le,
                ← Real.rpow_natCast q (d / 2), hd_half, mul_assoc, ← Real.rpow_add hq_pos]
              congr 2; ring
          _ ≤ (S.ncard : ℝ)⁻¹ * ((H : Set (Fin d → E)).ncard : ℝ) := by
              rw [← hH_ncard]
              exact mul_le_mul_of_nonneg_right
                ((inv_le_inv₀ (by positivity) hS_pos).2 hS_bounds.2) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have hL : (2 : ℝ)⁻¹ * q ^ (1 - (d : ℝ) / 2 - (d : ℝ) * y / 2) ≤
          MeasureTheory.lpNorm
            (averagingOp S ((H : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ)))
            r (normCountMeasure E d) := by
        have hdom : MeasureTheory.lpNorm
              ((((2 : ℝ)⁻¹ * q ^ (1 - (d : ℝ) / 2) : ℝ) : ℂ) •
                (H : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ))
              r (normCountMeasure E d) ≤
            MeasureTheory.lpNorm
              (averagingOp S ((H : Set (Fin d → E)).indicator (1 : (Fin d → E) → ℂ)))
              r (normCountMeasure E d) := by
          refine lpNorm_normCountMeasure_mono r fun z ↦ ?_
          by_cases hz : z ∈ H
          · have hz' : z ∈ (H : Set (Fin d → E)) := hz
            rw [Pi.smul_apply, Set.indicator_of_mem hz', Pi.one_apply, smul_eq_mul, mul_one,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            exact hpt_H z hz
          · have hz' : z ∉ (H : Set (Fin d → E)) := hz
            simp [hz']
        refine le_trans ?_ hdom
        rw [lpNorm_normCountMeasure_const_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), lpNorm_indicator_one_rpow hH_nonempty hr,
          hH_frac, ← Real.rpow_mul hq_pos.le, mul_assoc, ← Real.rpow_add hq_pos]
        have hy_eq : (r⁻¹).toReal = y := rfl
        have hexp : 1 - (d : ℝ) / 2 + -((d : ℝ) / 2) * y =
            1 - (d : ℝ) / 2 - (d : ℝ) * y / 2 := by ring
        rw [hy_eq, hexp]
      have hineq : (2 : ℝ)⁻¹ * q ^ (1 - (d : ℝ) / 2 - (d : ℝ) * y / 2) ≤
          C * q ^ (-(d : ℝ) * x / 2) :=
        hL.trans (hR ▸ hbdd _)
      refine ⟨Fintype.card E, le_trans (le_max_left N 3) hNE, hq3_nat, ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hineq
        (Real.rpow_nonneg hq_pos.le ((d : ℝ) * x / 2))
      have hL2 : (2 : ℝ)⁻¹ * q ^ (1 - (d : ℝ) / 2 - (d : ℝ) * y / 2) * q ^ ((d : ℝ) * x / 2) =
          (2 : ℝ)⁻¹ * q ^ (((d : ℝ) * (x - y) - ((d : ℝ) - 2)) / 2) := by
        rw [mul_assoc, ← Real.rpow_add hq_pos]; congr 2; ring
      have hR2 : C * q ^ (-(d : ℝ) * x / 2) * q ^ ((d : ℝ) * x / 2) = C := by
        rw [mul_assoc, ← Real.rpow_add hq_pos,
          show -(d : ℝ) * x / 2 + (d : ℝ) * x / 2 = 0 by ring, Real.rpow_zero, mul_one]
      linarith
    linarith

/-! ### 3. Base-Change Preservation of Half-Dimensional Isotropic Subspaces -/

private lemma containsHalfDimSubspace_algebraMap {F E : Type*} [Field F] [Field E] [Algebra F E]
    (hF : ringChar F ≠ 2) {d : ℕ} {a : Fin d → F}
    (hH : ContainsHalfDimSubspace (diagQuadric a)) :
    ContainsHalfDimSubspace (diagQuadric (fun i ↦ algebraMap F E (a i))) := by
  classical
  rw [containsHalfDimSubspace_def] at hH ⊢
  obtain ⟨H, hdim, hsub⟩ := hH
  let bH : Module.Basis (Fin (d / 2)) F H :=
    (Module.finBasis F H).reindex (finCongr hdim)
  let φF : (Fin (d / 2) → F) →ₗ[F] (Fin d → F) :=
    { toFun := fun c i ↦ ∑ s : Fin (d / 2), c s * (bH s : Fin d → F) i
      map_add' := fun c₁ c₂ ↦ by
        ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i; simp [mul_assoc, Finset.mul_sum] }
  have hφF_eq : ∀ c : Fin (d / 2) → F, φF c = ((bH.equivFun.symm c : H) : Fin d → F) := by
    intro c
    ext i
    rw [Module.Basis.equivFun_symm_apply]
    change ∑ s : Fin (d / 2), c s * (bH s : Fin d → F) i =
      ((∑ s : Fin (d / 2), c s • bH s : H) : Fin d → F) i
    rw [Submodule.coe_sum]
    simp [Finset.sum_apply]
  have hφF_inj : Function.Injective φF := by
    intro c₁ c₂ h
    rw [hφF_eq, hφF_eq] at h
    exact bH.equivFun.symm.injective (Subtype.ext h)
  obtain ⟨ψF, hψφ⟩ := LinearMap.exists_leftInverse_of_injective φF
    (LinearMap.ker_eq_bot.2 hφF_inj)
  let eD : Fin d → Fin d → F := fun j i ↦ if i = j then 1 else 0
  let B : Fin (d / 2) → Fin d → F := fun t i ↦ ψF (eD i) t
  have hB_ortho : ∀ s t : Fin (d / 2),
      ∑ i : Fin d, (bH s : Fin d → F) i * B t i = if s = t then 1 else 0 := by
    intro s t
    let e_s : Fin (d / 2) → F := fun u ↦ if u = s then 1 else 0
    have hv_eq : φF e_s = ∑ i : Fin d, (bH s : Fin d → F) i • eD i := by
      ext i
      simp only [φF, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hL : (∑ u : Fin (d / 2), e_s u * (bH u : Fin d → F) i) =
          (bH s : Fin d → F) i := by
        rw [Finset.sum_eq_single s]
        · simp [e_s]
        · intro u _ hus; simp [e_s, hus]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      have hR : (∑ j : Fin d, (bH s : Fin d → F) j * eD j i) =
          (bH s : Fin d → F) i := by
        rw [Finset.sum_eq_single i]
        · simp [eD]
        · intro j _ hji; simp [eD, Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hL, hR]
    have hid : ψF (φF e_s) t = e_s t := congr_fun (LinearMap.congr_fun hψφ e_s) t
    have hid' : ∑ i : Fin d, (bH s : Fin d → F) i * B t i = e_s t := by
      calc ∑ i : Fin d, (bH s : Fin d → F) i * B t i
          = (∑ i : Fin d, (bH s : Fin d → F) i • ψF (eD i)) t := by
            simp [Finset.sum_apply, B]
        _ = ψF (φF e_s) t := by rw [hv_eq, map_sum]; simp
        _ = e_s t := hid
    rw [hid']
    dsimp [e_s]
    simp [eq_comm]
  let φE : (Fin (d / 2) → E) →ₗ[E] (Fin d → E) :=
    { toFun := fun c i ↦ ∑ s : Fin (d / 2), c s * algebraMap F E ((bH s : Fin d → F) i)
      map_add' := fun c₁ c₂ ↦ by
        ext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext i; simp [mul_assoc, Finset.mul_sum] }
  have hφE_leftInv : ∀ (c : Fin (d / 2) → E) (t : Fin (d / 2)),
      ∑ i : Fin d, φE c i * algebraMap F E (B t i) = c t := by
    intro c t
    calc ∑ i : Fin d, (∑ s : Fin (d / 2), c s * algebraMap F E ((bH s : Fin d → F) i)) *
            algebraMap F E (B t i)
        = ∑ i : Fin d, ∑ s : Fin (d / 2),
            c s * (algebraMap F E ((bH s : Fin d → F) i) * algebraMap F E (B t i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ mul_assoc _ _ _
      _ = ∑ s : Fin (d / 2), c s *
            algebraMap F E (∑ i : Fin d, (bH s : Fin d → F) i * B t i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.mul_sum, map_sum]
          simp [map_mul]
      _ = ∑ s : Fin (d / 2), c s * algebraMap F E (if s = t then 1 else 0) := by
          simp_rw [hB_ortho]
      _ = c t := by
          rw [Finset.sum_eq_single t]
          · simp
          · intro s _ hst; simp [hst]
          · intro ht; exact absurd (Finset.mem_univ t) ht
  have hφE_inj : Function.Injective φE := by
    intro c₁ c₂ h
    ext t
    rw [← hφE_leftInv c₁ t, ← hφE_leftInv c₂ t, h]
  have hpolar : ∀ s t : Fin (d / 2),
      ∑ i : Fin d, a i * (bH s : Fin d → F) i * (bH t : Fin d → F) i = 0 := by
    intro s t
    have hs : (bH s : Fin d → F) ∈ diagQuadric a := hsub (bH s).2
    have ht : (bH t : Fin d → F) ∈ diagQuadric a := hsub (bH t).2
    have hst : ((bH s + bH t : H) : Fin d → F) ∈ diagQuadric a := hsub (bH s + bH t).2
    rw [mem_diagQuadric] at hs ht hst
    have h2sum : (2 : F) * ∑ i : Fin d, a i * (bH s : Fin d → F) i * (bH t : Fin d → F) i = 0 := by
      calc (2 : F) * ∑ i : Fin d, a i * (bH s : Fin d → F) i * (bH t : Fin d → F) i
          = (∑ i : Fin d, a i * ((bH s : Fin d → F) i + (bH t : Fin d → F) i) ^ 2) -
              (∑ i : Fin d, a i * (bH s : Fin d → F) i ^ 2) -
              (∑ i : Fin d, a i * (bH t : Fin d → F) i ^ 2) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = 0 := by
            have hadd : (∑ i : Fin d, a i * ((bH s : Fin d → F) i + (bH t : Fin d → F) i) ^ 2) =
                ∑ i : Fin d, a i * ((bH s + bH t : H) : Fin d → F) i ^ 2 := rfl
            rw [hadd, hst, hs, ht, sub_zero, sub_zero]
    exact (mul_eq_zero.1 h2sum).resolve_left (Ring.two_ne_zero hF)
  refine ⟨LinearMap.range φE, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hφE_inj, Module.finrank_fin_fun]
  · rintro y ⟨c, rfl⟩
    rw [mem_diagQuadric]
    have hexpand : ∀ i : Fin d,
        algebraMap F E (a i) * (φE c i) ^ 2 =
          ∑ s : Fin (d / 2), ∑ t : Fin (d / 2),
            c s * c t * algebraMap F E (a i * (bH s : Fin d → F) i * (bH t : Fin d → F) i) := by
      intro i
      dsimp [φE]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [map_mul]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← Finset.mul_sum, ← map_sum, hpolar s t, map_zero, mul_zero]

/-! ### 4. Main Necessary and Sufficient Averaging Characterizations and Sharpness Witnesses -/

/-- Necessary and sufficient `L^p → L^r` boundedness criterion for `SplitQuadricAveragingBounded`
in even dimension `4 ≤ d`: uniform boundedness across odd-characteristic finite fields and split
nondegenerate diagonal quadrics holds if and only if `((p⁻¹).toReal, (r⁻¹).toReal)` lies in
`averagingExponentPentagon d`. -/
theorem splitQuadricAveragingBounded_iff_mem_pentagon {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    SplitQuadricAveragingBounded d p r ↔
      ((p⁻¹).toReal, (r⁻¹).toReal) ∈ averagingExponentPentagon d := by
  rw [splitQuadricAveragingBounded_def]
  constructor
  · rintro ⟨C, hC, hsplit⟩
    refine mem_averagingExponentPentagon_of_unbounded_splitQuadric hd hd4 hp hr hC fun N ↦ ?_
    obtain ⟨q₀, hq₀_ge, hq₀_prime⟩ := Nat.exists_infinite_primes (max N 3)
    have _ : Fact q₀.Prime := ⟨hq₀_prime⟩
    have hq₀_ne2 : ringChar (ZMod q₀) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n q₀]
      have : 3 ≤ q₀ := le_trans (le_max_right N 3) hq₀_ge
      omega
    let a : Fin d → ZMod q₀ := fun i ↦ (-1 : ZMod q₀) ^ (i : ℕ)
    have ha : ∀ i, a i ≠ 0 := fun i ↦ pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    have hH : ContainsHalfDimSubspace (diagQuadric a) :=
      containsHalfDimSubspace_alternating_diagQuadric hd
    refine ⟨ZMod q₀, inferInstance, inferInstance, ?_, hq₀_ne2, a, ha, hH,
      hsplit (ZMod q₀) hq₀_ne2 a ha hH⟩
    rw [ZMod.card q₀]
    exact le_trans (le_max_left N 3) hq₀_ge
  · intro hmem
    obtain ⟨C, hC, hpent⟩ := lpNorm_averagingOp_pentagon_le hd hd4 hp hr hmem
    exact ⟨C, hC, fun F _ _ hF a ha _ f ↦ hpent F hF a ha f⟩

/-- Necessary and sufficient `L^p → L^r` boundedness criterion for `QuadricFormAveragingBounded`
in even dimension `4 ≤ d`: uniform boundedness across odd-characteristic finite fields and
nondegenerate quadratic forms `Q : QuadraticForm F (Fin d → F)` whose zero locus contains a
`d / 2`-dimensional subspace holds if and only if `((p⁻¹).toReal, (r⁻¹).toReal)` lies in
`averagingExponentPentagon d`. -/
theorem quadricFormAveragingBounded_iff_mem_pentagon {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    QuadricFormAveragingBounded d p r ↔
      ((p⁻¹).toReal, (r⁻¹).toReal) ∈ averagingExponentPentagon d := by
  rw [quadricFormAveragingBounded_iff_splitQuadricAveragingBounded,
    splitQuadricAveragingBounded_iff_mem_pentagon hd hd4 hp hr]

/-- Necessary and sufficient `L^p → L^r` boundedness criterion for `DiagQuadricAveragingBounded`
over all finite field extensions `E / F` for a fixed odd-characteristic finite field `F` and a
nondegenerate diagonal quadric `diagQuadric a` containing a `d / 2`-dimensional subspace. -/
theorem diagQuadricAveragingBounded_iff_mem_pentagon {F : Type} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) {a : Fin d → F}
    (ha : ∀ i, a i ≠ 0) (hH : ContainsHalfDimSubspace (diagQuadric a))
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    DiagQuadricAveragingBounded a p r ↔
      ((p⁻¹).toReal, (r⁻¹).toReal) ∈ averagingExponentPentagon d := by
  have _ : Fintype F := Fintype.ofFinite F
  rw [diagQuadricAveragingBounded_def]
  constructor
  · rintro ⟨C, hC, hbdd⟩
    refine mem_averagingExponentPentagon_of_unbounded_splitQuadric hd hd4 hp hr hC fun N ↦ ?_
    let p₀ : ℕ := ringChar F
    have _ : Fact p₀.Prime := ⟨CharP.char_is_prime F p₀⟩
    let n : ℕ := N + 1
    have _ : NeZero n := ⟨Nat.succ_ne_zero N⟩
    let E : Type := FiniteField.Extension F p₀ n
    let _ : Fintype E := Fintype.ofFinite E
    have htwoE : (2 : E) ≠ 0 := by
      have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hF
      have hmap : algebraMap F E (2 : F) = (2 : E) := map_ofNat (algebraMap F E) 2
      rw [← hmap]
      exact (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).2 h2F
    have hcharE : ringChar E ≠ 2 := by
      intro h2
      have h0 : ((ringChar E : ℕ) : E) = 0 := CharP.cast_eq_zero E (ringChar E)
      rw [h2, Nat.cast_ofNat] at h0
      exact htwoE h0
    let aE : Fin d → E := fun i ↦ algebraMap F E (a i)
    have haE : ∀ i, aE i ≠ 0 := fun i ↦
      (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).2 (ha i)
    have hHE : ContainsHalfDimSubspace (diagQuadric aE) :=
      containsHalfDimSubspace_algebraMap hF hH
    have hcardE : N ≤ Fintype.card E := by
      rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension F p₀ n,
        Nat.card_eq_fintype_card]
      have hcardF : 2 ≤ Fintype.card F := Fintype.one_lt_card
      calc N ≤ 2 ^ n := (Nat.lt_two_pow_self (n := N)).le.trans
            (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ N))
        _ ≤ (Fintype.card F) ^ n := Nat.pow_le_pow_left hcardF n
    exact ⟨E, inferInstance, inferInstance, hcardE, hcharE, aE, haE, hHE, hbdd E⟩
  · intro hmem
    obtain ⟨C, hC, hpent⟩ := lpNorm_averagingOp_pentagon_le hd hd4 hp hr hmem
    refine ⟨C, hC, fun E _ _ _ f ↦ ?_⟩
    have htwoE : (2 : E) ≠ 0 := by
      have hmap : algebraMap F E (2 : F) = (2 : E) := map_ofNat (algebraMap F E) 2
      rw [← hmap]
      exact (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).2 (Ring.two_ne_zero hF)
    have hcharE : ringChar E ≠ 2 := by
      intro h2
      have h0 : ((ringChar E : ℕ) : E) = 0 := CharP.cast_eq_zero E (ringChar E)
      rw [h2, Nat.cast_ofNat] at h0
      exact htwoE h0
    have haE : ∀ i, algebraMap F E (a i) ≠ 0 := fun i ↦
      (map_ne_zero_iff (algebraMap F E) (RingHom.injective _)).2 (ha i)
    exact hpent E hcharE _ haE f

/-- Non-vacuity witness on a genuine nondegenerate split quadric: over `F = ZMod 5` and any even
dimension `4 ≤ d` (e.g. `d = 4` or `d = 6`), the alternating diagonal quadric
`∑ i, (-1)^i x_i^2 = 0` satisfies all hypotheses of `diagQuadricAveragingBounded_iff_mem_pentagon`
and achieves uniform `L^p → L^r` boundedness at the nontrivial critical endpoint
`p = d(d - 1)/(d^2 - 2d + 2)`, `r = d - 1`. -/
theorem alternating_diagQuadric_averagingBounded_endpoint {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let a : Fin d → ZMod 5 := fun i ↦ (-1 : ZMod 5) ^ (i : ℕ)
    let p : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2))
    let r : ℝ≥0∞ := (d : ℝ≥0∞) - 1
    ringChar (ZMod 5) ≠ 2 ∧ (∀ i, a i ≠ 0) ∧ ContainsHalfDimSubspace (diagQuadric a) ∧
      DiagQuadricAveragingBounded a p r := by
  intro _ a p r
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n 5]; decide
  have ha : ∀ i, a i ≠ 0 := fun i ↦ pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have hH : ContainsHalfDimSubspace (diagQuadric a) :=
    containsHalfDimSubspace_alternating_diagQuadric hd
  have hd_real : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hden_pos : 0 < (d : ℝ) ^ 2 - 2 * d + 2 := by nlinarith
  have hp_gt : 1 < ((d : ℝ) ^ 2 - d) / ((d : ℝ) ^ 2 - 2 * d + 2) := by
    rw [one_lt_div hden_pos]; nlinarith
  have hp1 : 1 ≤ p := by
    dsimp [p]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_gt.le
  have hr_eq : r = ENNReal.ofReal ((d : ℝ) - 1) := by
    dsimp [r]
    rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hr1 : 1 ≤ r := by
    rw [hr_eq, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hchar, ha, hH, (diagQuadricAveragingBounded_iff_mem_pentagon hchar hd hd4 ha hH hp1
    hr1).2 ?_⟩
  have hx : (p⁻¹).toReal = ((d : ℝ) ^ 2 - 2 * d + 2) / (d * (d - 1)) := by
    dsimp [p]
    rw [← ENNReal.ofReal_inv_of_pos (lt_trans zero_lt_one hp_gt),
      ENNReal.toReal_ofReal (by positivity)]
    rw [inv_div]
    ring
  have hy : (r⁻¹).toReal = 1 / ((d : ℝ) - 1) := by
    rw [hr_eq, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith)), one_div]
  rw [hx, hy, averagingExponentPentagon_def]
  exact subset_convexHull ℝ (averagingExponentVertices d) (by simp [averagingExponentVertices_def])

/-- Sharpness witness outside the pentagon: in every even dimension `4 ≤ d`, the odd-dimensional
Stein–Tomas / spherical averaging vertex `(d / (d + 1), 1 / (d + 1))` violates
`d * (1 / p - 1 / r) ≤ d - 2`, so `SplitQuadricAveragingBounded` fails at
`p = (d + 1) / d`, `r = d + 1`. -/
theorem not_splitQuadricAveragingBounded_spherical_endpoint {d : ℕ} (hd : Even d) (hd4 : 4 ≤ d) :
    ¬ SplitQuadricAveragingBounded d (ENNReal.ofReal (((d : ℝ) + 1) / d)) ((d : ℝ≥0∞) + 1) := by
  have hd_real : (4 : ℝ) ≤ d := by exact_mod_cast hd4
  have hd_pos : (0 : ℝ) < d := by linarith
  let p : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 1) / d)
  let r : ℝ≥0∞ := (d : ℝ≥0∞) + 1
  have hp_gt : 1 < ((d : ℝ) + 1) / d := by rw [one_lt_div hd_pos]; linarith
  have hp1 : 1 ≤ p := by
    dsimp [p]; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp_gt.le
  have hr_eq : r = ENNReal.ofReal ((d : ℝ) + 1) := by
    dsimp [r]; rw [ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have hr1 : 1 ≤ r := by
    rw [hr_eq, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [splitQuadricAveragingBounded_iff_mem_pentagon hd hd4 hp1 hr1,
    mem_averagingExponentPentagon_iff (by omega : 3 ≤ d)]
  have hx : (p⁻¹).toReal = (d : ℝ) / ((d : ℝ) + 1) := by
    dsimp [p]
    rw [← ENNReal.ofReal_inv_of_pos (lt_trans zero_lt_one hp_gt),
      ENNReal.toReal_ofReal (by positivity), inv_div]
  have hy : (r⁻¹).toReal = 1 / ((d : ℝ) + 1) := by
    rw [hr_eq, ← ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.toReal_ofReal (by positivity),
      one_div]
  rw [hx, hy]
  rintro ⟨_, _, _, _, hdiff⟩
  have hstrict : (d : ℝ) - 2 < (d : ℝ) * ((d : ℝ) / ((d : ℝ) + 1) - 1 / ((d : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have heq : (d : ℝ) * ((d : ℝ) / ((d : ℝ) + 1) - 1 / ((d : ℝ) + 1)) =
        ((d : ℝ) ^ 2 - d) / ((d : ℝ) + 1) := by field_simp
    rw [heq, lt_div_iff₀ hpos]
    nlinarith
  linarith

end Papers.arxiv_1209_1220

