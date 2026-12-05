module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Yin, Hehu Xie, "Metric tensors for
   the interpolation error and its gradient in $L^p$ norm", arXiv:1201.1632 (v1),
   https://arxiv.org/abs/1201.1632. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1632.ClassicalErrorBounds
public import Papers.arxiv_1201_1632.QuadraticInterpolation

/-!
# D'Azevedo–Simpson Fixed-Area Equilateral Optimality (Section 2)

This module formalizes D'Azevedo and Simpson's fixed-area equilateral optimality theorem discussed
in Section 2 of Yin–Xie (`arXiv:1201.1632v1`): among all triangles `T` of a fixed area and
stretched metric `(λ₁, λ₂ > 0)`, the sharp lower bound `(4 / (3 √3)) √(λ₁ λ₂) |T|` for the
stretched circumradius squared holds universally (`dazevedoSimpson_equilateral_lower_bound`) and
is achieved when the stretched triangle is equilateral (`dazevedoSimpson_equilateral_optimal`).

## Main declarations

* `dazevedoSimpson_equilateral_lower_bound`
* `dazevedoSimpson_equilateral_optimal`

## Source correspondence

* `Metric_tensors_for_the_interpolation_error_and_its_gradient_in_Lp_norm.tex`
  (`arXiv:1201.1632v1`), Section 2, lines 201–210.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1201_1632

open Finset MeasureTheory Set WithLp
open scoped ENNReal InnerProductSpace Matrix

/-! ### Fixed-Area Equilateral Optimality for `‖u - u_I‖_{L^∞(T)}` -/

section EquilateralOptimality

private lemma sum_cube_sub_three_mul_nonneg {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    3 * (s * t * r) ≤ s ^ 3 + t ^ 3 + r ^ 3 := by
  have hid : s ^ 3 + t ^ 3 + r ^ 3 - 3 * (s * t * r) =
      (1 / 2 : ℝ) * (s + t + r) * ((s - t) ^ 2 + (t - r) ^ 2 + (r - s) ^ 2) := by ring
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (s + t + r) * ((s - t) ^ 2 + (t - r) ^ 2 + (r - s) ^ 2)
    by positivity]

private lemma geom_three_poly_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z) ^ 3 := by
  set s := x ^ (1 / 3 : ℝ)
  set t := y ^ (1 / 3 : ℝ)
  set r := z ^ (1 / 3 : ℝ)
  have hs3 : s ^ 3 = x := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]; norm_num
  have ht3 : t ^ 3 = y := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hy]; norm_num
  have hr3 : r ^ 3 = z := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hz]; norm_num
  have h1 : 3 * (s * t * r) ≤ x + y + z := by
    rw [← hs3, ← ht3, ← hr3]
    exact sum_cube_sub_three_mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
      (Real.rpow_nonneg hz _)
  have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ 3 * (s * t * r)) h1 3
  calc 27 * x * y * z = 27 * (s ^ 3 * t ^ 3 * r ^ 3) := by rw [hs3, ht3, hr3]; ring
    _ = (3 * (s * t * r)) ^ 3 := by ring
    _ ≤ (x + y + z) ^ 3 := h3

private lemma ravi_uvw_ineq {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let S := u + v + w
    let Q := u * v * w
    4096 * (S * Q) ^ 3 ≤ 27 * ((v + w) * (w + u) * (u + v)) ^ 4 ∧
      (¬ (u = v ∧ v = w) → 4096 * (S * Q) ^ 3 < 27 * ((v + w) * (w + u) * (u + v)) ^ 4) := by
  intro S Q
  let P := u * v + v * w + w * u
  have hS : 0 < S := by dsimp [S]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have h1 : 8 * S * P ≤ 9 * ((v + w) * (w + u) * (u + v)) := by
    have hdiff : 9 * ((v + w) * (w + u) * (u + v)) - 8 * S * P =
        u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by dsimp [S, P]; ring
    have hnn : 0 ≤ u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by positivity
    linarith only [hdiff, hnn]
  have h2 : 9 * Q ≤ S * P := by
    have hdiff : S * P - 9 * Q =
        u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by dsimp [S, P, Q]; ring
    have hnn : 0 ≤ u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by positivity
    linarith only [hdiff, hnn]
  have h3 : 27 * Q ^ 2 ≤ P ^ 3 := by
    simpa [P, Q, mul_assoc, mul_left_comm, mul_comm, sq] using
      geom_three_poly_le (mul_nonneg hu.le hv.le) (mul_nonneg hv.le hw.le) (mul_nonneg hw.le hu.le)
  have hSP4 : 243 * S ^ 3 * Q ^ 3 ≤ (S * P) ^ 4 := by
    calc 243 * S ^ 3 * Q ^ 3 = (9 * Q) * (S ^ 3 * (27 * Q ^ 2)) := by ring
      _ ≤ (S * P) * (S ^ 3 * P ^ 3) := mul_le_mul h2
          (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by positivity)
      _ = (S * P) ^ 4 := by ring
  have h1pow := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * S * P) h1 4
  have hpow_div : (8 * S * P) ^ 4 / 6561 ≤ (9 * ((v + w) * (w + u) * (u + v))) ^ 4 / 6561 :=
    div_le_div_of_nonneg_right h1pow (by norm_num)
  have hle : 4096 * (S * Q) ^ 3 ≤ 27 * ((v + w) * (w + u) * (u + v)) ^ 4 := by
    calc 4096 * (S * Q) ^ 3 = (4096 / 243 : ℝ) * (243 * S ^ 3 * Q ^ 3) := by ring
      _ ≤ (4096 / 243 : ℝ) * (S * P) ^ 4 := mul_le_mul_of_nonneg_left hSP4 (by positivity)
      _ = (27 : ℝ) * ((8 * S * P) ^ 4 / 6561) := by ring
      _ ≤ (27 : ℝ) * ((9 * ((v + w) * (w + u) * (u + v))) ^ 4 / 6561) :=
          mul_le_mul_of_nonneg_left hpow_div (by positivity)
      _ = 27 * ((v + w) * (w + u) * (u + v)) ^ 4 := by ring
  refine ⟨hle, fun hne ↦ ?_⟩
  have hsos_pos : 0 < u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by
    by_cases hvw : v = w
    · have huv : u ≠ v := fun h ↦ hne ⟨h, hvw⟩
      have h1p : 0 < w * (u - v) ^ 2 := mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
      have hnn1 : 0 ≤ u * (v - w) ^ 2 := by positivity
      have hnn2 : 0 ≤ v * (w - u) ^ 2 := by positivity
      linarith only [h1p, hnn1, hnn2]
    · have h1p : 0 < u * (v - w) ^ 2 := mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr hvw))
      have hnn1 : 0 ≤ v * (w - u) ^ 2 := by positivity
      have hnn2 : 0 ≤ w * (u - v) ^ 2 := by positivity
      linarith only [h1p, hnn1, hnn2]
  have h2_lt : 9 * Q < S * P := by
    have hdiff : S * P - 9 * Q =
        u * (v - w) ^ 2 + v * (w - u) ^ 2 + w * (u - v) ^ 2 := by dsimp [S, P, Q]; ring
    linarith only [hsos_pos, hdiff]
  have hSP4_lt : 243 * S ^ 3 * Q ^ 3 < (S * P) ^ 4 := by
    calc 243 * S ^ 3 * Q ^ 3 = (9 * Q) * (S ^ 3 * (27 * Q ^ 2)) := by ring
      _ < (S * P) * (S ^ 3 * (27 * Q ^ 2)) := mul_lt_mul_of_pos_right h2_lt (by positivity)
      _ ≤ (S * P) * (S ^ 3 * P ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
      _ = (S * P) ^ 4 := by ring
  calc 4096 * (S * Q) ^ 3 = (4096 / 243 : ℝ) * (243 * S ^ 3 * Q ^ 3) := by ring
    _ < (4096 / 243 : ℝ) * (S * P) ^ 4 := mul_lt_mul_of_pos_left hSP4_lt (by positivity)
    _ = (27 : ℝ) * ((8 * S * P) ^ 4 / 6561) := by ring
    _ ≤ (27 : ℝ) * ((9 * ((v + w) * (w + u) * (u + v))) ^ 4 / 6561) :=
        mul_le_mul_of_nonneg_left hpow_div (by positivity)
    _ = 27 * ((v + w) * (w + u) * (u + v)) ^ 4 := by ring

/-- Algebraic triangle product-area lower bound (`27 (a b c)⁴ ≥ 4096 A⁶`, equality iff
`a = b = c`). -/
private lemma side_prod_area_ineq {a b c A : ℝ}
    (hbc : a < b + c) (hca : b < c + a) (hab : c < a + b)
    (hHeron : 16 * A ^ 2 = (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b)) :
    (4096 : ℝ) * A ^ 6 ≤ 27 * (a * b * c) ^ 4 ∧
      (4096 * A ^ 6 = 27 * (a * b * c) ^ 4 ↔ a = b ∧ b = c) := by
  let u := (b + c - a) / 2
  let v := (c + a - b) / 2
  let w := (a + b - c) / 2
  have hu : 0 < u := by dsimp [u]; linarith only [hbc]
  have hv : 0 < v := by dsimp [v]; linarith only [hca]
  have hw : 0 < w := by dsimp [w]; linarith only [hab]
  have ha_eq : a = v + w := by dsimp [v, w]; ring
  have hb_eq : b = w + u := by dsimp [w, u]; ring
  have hc_eq : c = u + v := by dsimp [u, v]; ring
  have hA2 : A ^ 2 = (u + v + w) * (u * v * w) := by
    have hs : a + b + c = 2 * (u + v + w) := by dsimp [u, v, w]; ring
    have hc1 : a + b - c = 2 * w := by dsimp [w]; ring
    have ha1 : b + c - a = 2 * u := by dsimp [u]; ring
    have hb1 : c + a - b = 2 * v := by dsimp [v]; ring
    rw [hs, hc1, ha1, hb1] at hHeron
    linarith only [hHeron]
  have hA6 : A ^ 6 = ((u + v + w) * (u * v * w)) ^ 3 := by
    calc A ^ 6 = (A ^ 2) ^ 3 := by ring
      _ = ((u + v + w) * (u * v * w)) ^ 3 := by rw [hA2]
  have hr := ravi_uvw_ineq hu hv hw
  dsimp at hr
  refine ⟨?_, ⟨fun heq ↦ ?_, fun ⟨hab_eq, hbc_eq⟩ ↦ ?_⟩⟩
  · rw [hA6, ha_eq, hb_eq, hc_eq]
    exact hr.1
  · have hu_eq : u = v ∧ v = w := by
      by_contra hne
      have hlt := hr.2 hne
      rw [← hA6, ← ha_eq, ← hb_eq, ← hc_eq] at hlt
      linarith only [heq, hlt]
    rw [ha_eq, hb_eq, hc_eq, hu_eq.1, hu_eq.2]
    exact ⟨rfl, rfl⟩
  · have hA_eq : A ^ 2 = (3 / 16 : ℝ) * a ^ 4 := by
      rw [← hbc_eq, ← hab_eq] at hHeron
      have h16 : 16 * A ^ 2 = 3 * a ^ 4 := by rw [hHeron]; ring
      linarith only [h16]
    rw [← hbc_eq, ← hab_eq]
    calc 4096 * A ^ 6 = 4096 * (A ^ 2) ^ 3 := by ring
      _ = 4096 * ((3 / 16 : ℝ) * a ^ 4) ^ 3 := by rw [hA_eq]
      _ = 27 * (a * a * a) ^ 4 := by ring

/-- **D'Azevedo–Simpson fixed-area lower bound**: for any triangle `T` and positive eigenvalues
`λ₁, λ₂ > 0`, the stretched circumradius squared satisfies
`D₀₀ D₁₁ D₂₂ / (16 λ₁ λ₂ |T|²) ≥ (4 / (3 √3)) √(λ₁ λ₂) |T|`. -/
theorem dazevedoSimpson_equilateral_lower_bound
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    (4 / (3 * Real.sqrt 3)) * Real.sqrt (lam₁ * lam₂) * FiniteElement.triArea T ≤
      D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
        (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) := by
  let a := ‖stretchMap lam₁ lam₂ (triEdge T 0)‖
  let b := ‖stretchMap lam₁ lam₂ (triEdge T 1)‖
  let c := ‖stretchMap lam₁ lam₂ (triEdge T 2)‖
  let A := Real.sqrt (lam₁ * lam₂) * FiniteElement.triArea T
  have hst_add : ∀ x y, stretchMap lam₁ lam₂ (x + y) =
      stretchMap lam₁ lam₂ x + stretchMap lam₁ lam₂ y := fun x y ↦ by
    ext k; fin_cases k <;> simp <;> ring
  have hst_sum : stretchMap lam₁ lam₂ (triEdge T 0) + stretchMap lam₁ lam₂ (triEdge T 1) +
      stretchMap lam₁ lam₂ (triEdge T 2) = 0 := by
    have h0 := sum_triEdge T
    rw [Fin.sum_univ_three] at h0
    have hz : stretchMap lam₁ lam₂ 0 = 0 := by ext k; fin_cases k <;> simp
    rw [← hst_add, ← hst_add, h0, hz]
  have ha_sq : a ^ 2 = D_entry T lam₁ lam₂ 0 0 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two, D_entry_apply]
    simp only [stretchMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.mul_self_sqrt hlam₁.le; have h2 := Real.mul_self_sqrt hlam₂.le
    calc (Real.sqrt lam₁ * triEdge T 0 0) * (Real.sqrt lam₁ * triEdge T 0 0) +
          (Real.sqrt lam₂ * triEdge T 0 1) * (Real.sqrt lam₂ * triEdge T 0 1)
        = (Real.sqrt lam₁ * Real.sqrt lam₁) * triEdge T 0 0 * triEdge T 0 0 +
            (Real.sqrt lam₂ * Real.sqrt lam₂) * triEdge T 0 1 * triEdge T 0 1 := by ring
      _ = _ := by rw [h1, h2]
  have hb_sq : b ^ 2 = D_entry T lam₁ lam₂ 1 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two, D_entry_apply]
    simp only [stretchMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.mul_self_sqrt hlam₁.le; have h2 := Real.mul_self_sqrt hlam₂.le
    calc (Real.sqrt lam₁ * triEdge T 1 0) * (Real.sqrt lam₁ * triEdge T 1 0) +
          (Real.sqrt lam₂ * triEdge T 1 1) * (Real.sqrt lam₂ * triEdge T 1 1)
        = (Real.sqrt lam₁ * Real.sqrt lam₁) * triEdge T 1 0 * triEdge T 1 0 +
            (Real.sqrt lam₂ * Real.sqrt lam₂) * triEdge T 1 1 * triEdge T 1 1 := by ring
      _ = _ := by rw [h1, h2]
  have hc_sq : c ^ 2 = D_entry T lam₁ lam₂ 2 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two, D_entry_apply]
    simp only [stretchMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.mul_self_sqrt hlam₁.le; have h2 := Real.mul_self_sqrt hlam₂.le
    calc (Real.sqrt lam₁ * triEdge T 2 0) * (Real.sqrt lam₁ * triEdge T 2 0) +
          (Real.sqrt lam₂ * triEdge T 2 1) * (Real.sqrt lam₂ * triEdge T 2 1)
        = (Real.sqrt lam₁ * Real.sqrt lam₁) * triEdge T 2 0 * triEdge T 2 0 +
            (Real.sqrt lam₂ * Real.sqrt lam₂) * triEdge T 2 1 * triEdge T 2 1 := by ring
      _ = _ := by rw [h1, h2]
  have h12 : ⟪stretchMap lam₁ lam₂ (triEdge T 1), stretchMap lam₁ lam₂ (triEdge T 2)⟫_ℝ =
      D_entry T lam₁ lam₂ 1 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, D_entry_apply]
    simp only [stretchMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 := Real.mul_self_sqrt hlam₁.le; have h2 := Real.mul_self_sqrt hlam₂.le
    calc (Real.sqrt lam₁ * triEdge T 2 0) * (Real.sqrt lam₁ * triEdge T 1 0) +
          (Real.sqrt lam₂ * triEdge T 2 1) * (Real.sqrt lam₂ * triEdge T 1 1)
        = (Real.sqrt lam₁ * Real.sqrt lam₁) * triEdge T 1 0 * triEdge T 2 0 +
            (Real.sqrt lam₂ * Real.sqrt lam₂) * triEdge T 1 1 * triEdge T 2 1 := by ring
      _ = _ := by rw [h1, h2]
  have hdet := D_entry_det_eq T lam₁ lam₂
  have hA_pos : 0 < A :=
    mul_pos (Real.sqrt_pos.mpr (mul_pos hlam₁ hlam₂)) (FiniteElement.triArea_pos T)
  have hA2 : 4 * A ^ 2 = b ^ 2 * c ^ 2 - D_entry T lam₁ lam₂ 1 2 ^ 2 := by
    have hsq : A ^ 2 = lam₁ * lam₂ * FiniteElement.triArea T ^ 2 := by
      dsimp [A]; rw [mul_pow, Real.sq_sqrt (mul_pos hlam₁ hlam₂).le]
    rw [hsq, hb_sq, hc_sq]; linarith
  have ha_sum : a ^ 2 = b ^ 2 + 2 * D_entry T lam₁ lam₂ 1 2 + c ^ 2 := by
    have h0 : stretchMap lam₁ lam₂ (triEdge T 0) =
        -(stretchMap lam₁ lam₂ (triEdge T 1) + stretchMap lam₁ lam₂ (triEdge T 2)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hst_sum]; abel)
    calc a ^ 2 = ‖stretchMap lam₁ lam₂ (triEdge T 1) + stretchMap lam₁ lam₂ (triEdge T 2)‖ ^ 2 := by
          dsimp [a]; rw [h0, norm_neg]
      _ = b ^ 2 + 2 * ⟪stretchMap lam₁ lam₂ (triEdge T 1),
            stretchMap lam₁ lam₂ (triEdge T 2)⟫_ℝ + c ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            real_inner_comm (stretchMap lam₁ lam₂ (triEdge T 2)) _,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      _ = b ^ 2 + 2 * D_entry T lam₁ lam₂ 1 2 + c ^ 2 := by rw [h12]
  have hHeron : 16 * A ^ 2 = (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b) := by
    have h2d : 2 * D_entry T lam₁ lam₂ 1 2 = a ^ 2 - b ^ 2 - c ^ 2 := by linarith
    calc 16 * A ^ 2 = 4 * b ^ 2 * c ^ 2 - (2 * D_entry T lam₁ lam₂ 1 2) ^ 2 := by linarith
      _ = 4 * b ^ 2 * c ^ 2 - (a ^ 2 - b ^ 2 - c ^ 2) ^ 2 := by rw [h2d]
      _ = (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b) := by ring
  have ha_le : a ≤ b + c := by
    have h0 : stretchMap lam₁ lam₂ (triEdge T 0) =
        -(stretchMap lam₁ lam₂ (triEdge T 1) + stretchMap lam₁ lam₂ (triEdge T 2)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hst_sum]; abel)
    calc a = ‖stretchMap lam₁ lam₂ (triEdge T 1) + stretchMap lam₁ lam₂ (triEdge T 2)‖ := by
          dsimp [a]; rw [h0, norm_neg]
      _ ≤ b + c := norm_add_le _ _
  have hb_le : b ≤ c + a := by
    have h0 : stretchMap lam₁ lam₂ (triEdge T 1) =
        -(stretchMap lam₁ lam₂ (triEdge T 2) + stretchMap lam₁ lam₂ (triEdge T 0)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hst_sum]; abel)
    calc b = ‖stretchMap lam₁ lam₂ (triEdge T 2) + stretchMap lam₁ lam₂ (triEdge T 0)‖ := by
          dsimp [b]; rw [h0, norm_neg]
      _ ≤ c + a := norm_add_le _ _
  have hc_le : c ≤ a + b := by
    have h0 : stretchMap lam₁ lam₂ (triEdge T 2) =
        -(stretchMap lam₁ lam₂ (triEdge T 0) + stretchMap lam₁ lam₂ (triEdge T 1)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hst_sum]; abel)
    calc c = ‖stretchMap lam₁ lam₂ (triEdge T 0) + stretchMap lam₁ lam₂ (triEdge T 1)‖ := by
          dsimp [c]; rw [h0, norm_neg]
      _ ≤ a + b := norm_add_le _ _
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [ha0] at hHeron
    have hneg : 16 * A ^ 2 = -(b + c) ^ 2 * (b - c) ^ 2 := by linarith [show
      (0 + b + c) * (0 + b - c) * (b + c - 0) * (c + 0 - b) = -(b + c) ^ 2 * (b - c) ^ 2 by ring]
    nlinarith [sq_nonneg ((b + c) * (b - c)), sq_pos_of_pos hA_pos]
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hb0] at hHeron
    have hneg : 16 * A ^ 2 = -(c + a) ^ 2 * (c - a) ^ 2 := by linarith [show
      (a + 0 + c) * (a + 0 - c) * (0 + c - a) * (c + a - 0) = -(c + a) ^ 2 * (c - a) ^ 2 by ring]
    nlinarith [sq_nonneg ((c + a) * (c - a)), sq_pos_of_pos hA_pos]
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hc0] at hHeron
    have hneg : 16 * A ^ 2 = -(a + b) ^ 2 * (a - b) ^ 2 := by linarith [show
      (a + b + 0) * (a + b - 0) * (b + 0 - a) * (0 + a - b) = -(a + b) ^ 2 * (a - b) ^ 2 by ring]
    nlinarith [sq_nonneg ((a + b) * (a - b)), sq_pos_of_pos hA_pos]
  have hbc_lt : a < b + c := lt_of_le_of_ne ha_le fun heq ↦ by
    rw [heq] at hHeron
    have hzero : 16 * A ^ 2 = 0 := by linarith [show
      (b + c + b + c) * (b + c + b - c) * (b + c - (b + c)) * (c + (b + c) - b) = 0 by ring]
    linarith [sq_pos_of_pos hA_pos]
  have hca_lt : b < c + a := lt_of_le_of_ne hb_le fun heq ↦ by
    rw [heq] at hHeron
    have hzero : 16 * A ^ 2 = 0 := by linarith [show
      (a + (c + a) + c) * (a + (c + a) - c) * (c + a + c - a) * (c + a - (c + a)) = 0 by ring]
    linarith [sq_pos_of_pos hA_pos]
  have hab_lt : c < a + b := lt_of_le_of_ne hc_le fun heq ↦ by
    rw [heq] at hHeron
    have hzero : 16 * A ^ 2 = 0 := by linarith [show
      (a + b + (a + b)) * (a + b - (a + b)) * (b + (a + b) - a) * (a + b + a - b) = 0 by ring]
    linarith [sq_pos_of_pos hA_pos]
  have hineq := (side_prod_area_ineq hbc_lt hca_lt hab_lt hHeron).1
  have hR_eq : D_entry T lam₁ lam₂ 0 0 * D_entry T lam₁ lam₂ 1 1 * D_entry T lam₁ lam₂ 2 2 /
      (16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2) = (a * b * c) ^ 2 / (16 * A ^ 2) := by
    rw [← ha_sq, ← hb_sq, ← hc_sq]
    have hA_sq : A ^ 2 = lam₁ * lam₂ * FiniteElement.triArea T ^ 2 := by
      dsimp [A]; rw [mul_pow, Real.sq_sqrt (mul_pos hlam₁ hlam₂).le]
    rw [hA_sq]; ring
  rw [hR_eq]
  have hsq_le : ((4 / (3 * Real.sqrt 3)) * A) ^ 2 ≤ ((a * b * c) ^ 2 / (16 * A ^ 2)) ^ 2 := by
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlhs : ((4 / (3 * Real.sqrt 3)) * A) ^ 2 = 16 * A ^ 2 / 27 := by
      rw [mul_pow, div_pow, mul_pow, hs3]; ring
    rw [hlhs, div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
    calc 16 * A ^ 2 * (16 * A ^ 2) ^ 2 = 4096 * A ^ 6 := by ring
      _ ≤ 27 * (a * b * c) ^ 4 := hineq
      _ = ((a * b * c) ^ 2) ^ 2 * 27 := by ring
  dsimp [A] at hsq_le
  have hTA_nn : 0 ≤ FiniteElement.triArea T := (FiniteElement.triArea_pos T).le
  have hgoal_nn : 0 ≤ (4 / (3 * Real.sqrt 3)) * Real.sqrt (lam₁ * lam₂) *
      FiniteElement.triArea T := by positivity
  have hrhs_nn : 0 ≤ (a * b * c) ^ 2 / (16 * A ^ 2) := by positivity
  simpa [mul_assoc] using (sq_le_sq₀ hgoal_nn hrhs_nn).mp (by simpa [mul_assoc] using hsq_le)

/-- **D'Azevedo–Simpson equilateral optimality**: if the stretched triangle is equilateral with
edge length `L`, then it is stretched non-obtuse and achieves the sharp lower bound
`(4 / (3 √3)) √(λ₁ λ₂) |T|` for `‖u - u_I‖_{L^∞(T)}`. -/
theorem dazevedoSimpson_equilateral_optimal
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {lam₁ lam₂ L : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hL : 0 < L)
    (hstretch : ∀ i : Fin 3, ‖stretchMap lam₁ lam₂ (triEdge T i)‖ = L) :
    (∀ i j : Fin 3, i ≠ j → D_entry T lam₁ lam₂ i j ≤ 0) ∧
      (MeasureTheory.eLpNorm (interpError T (quadDiagFun lam₁ lam₂)) ⊤
        (volume.restrict T.closedSimplex)).toReal =
        (4 / (3 * Real.sqrt 3)) * Real.sqrt (lam₁ * lam₂) * FiniteElement.triArea T := by
  have hst_add : ∀ x y, stretchMap lam₁ lam₂ (x + y) =
      stretchMap lam₁ lam₂ x + stretchMap lam₁ lam₂ y := fun x y ↦ by
    ext k; fin_cases k <;> simp <;> ring
  have hst_sum : stretchMap lam₁ lam₂ (triEdge T 0) + stretchMap lam₁ lam₂ (triEdge T 1) +
      stretchMap lam₁ lam₂ (triEdge T 2) = 0 := by
    have h0 := sum_triEdge T
    rw [Fin.sum_univ_three] at h0
    have hz : stretchMap lam₁ lam₂ 0 = 0 := by ext k; fin_cases k <;> simp
    rw [← hst_add, ← hst_add, h0, hz]
  have hd_diag : ∀ i : Fin 3, D_entry T lam₁ lam₂ i i = L ^ 2 := fun i ↦ by
    have hsq : ‖stretchMap lam₁ lam₂ (triEdge T i)‖ ^ 2 = D_entry T lam₁ lam₂ i i := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two, D_entry_apply]
      simp only [stretchMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := Real.mul_self_sqrt hlam₁.le; have h2 := Real.mul_self_sqrt hlam₂.le
      calc (Real.sqrt lam₁ * triEdge T i 0) * (Real.sqrt lam₁ * triEdge T i 0) +
            (Real.sqrt lam₂ * triEdge T i 1) * (Real.sqrt lam₂ * triEdge T i 1)
          = (Real.sqrt lam₁ * Real.sqrt lam₁) * triEdge T i 0 * triEdge T i 0 +
              (Real.sqrt lam₂ * Real.sqrt lam₂) * triEdge T i 1 * triEdge T i 1 := by ring
        _ = _ := by rw [h1, h2]
    rw [← hsq, hstretch i]
  have hd12 : D_entry T lam₁ lam₂ 1 2 = -(1 / 2 : ℝ) * L ^ 2 := by
    have h0 : stretchMap lam₁ lam₂ (triEdge T 0) =
        -(stretchMap lam₁ lam₂ (triEdge T 1) + stretchMap lam₁ lam₂ (triEdge T 2)) :=
      eq_neg_of_add_eq_zero_left (by rw [← hst_sum]; abel)
    have h12 : ⟪stretchMap lam₁ lam₂ (triEdge T 1), stretchMap lam₁ lam₂ (triEdge T 2)⟫_ℝ =
        D_entry T lam₁ lam₂ 1 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, D_entry_apply]
      simp only [stretchMap_apply, RCLike.inner_apply, conj_trivial, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 := Real.mul_self_sqrt hlam₁.le; have h2 := Real.mul_self_sqrt hlam₂.le
      calc (Real.sqrt lam₁ * triEdge T 2 0) * (Real.sqrt lam₁ * triEdge T 1 0) +
            (Real.sqrt lam₂ * triEdge T 2 1) * (Real.sqrt lam₂ * triEdge T 1 1)
          = (Real.sqrt lam₁ * Real.sqrt lam₁) * triEdge T 1 0 * triEdge T 2 0 +
              (Real.sqrt lam₂ * Real.sqrt lam₂) * triEdge T 1 1 * triEdge T 2 1 := by ring
        _ = _ := by rw [h1, h2]
    have hsq : L ^ 2 = L ^ 2 + 2 * D_entry T lam₁ lam₂ 1 2 + L ^ 2 := by
      calc L ^ 2 = ‖stretchMap lam₁ lam₂ (triEdge T 0)‖ ^ 2 := (congrArg (· ^ 2) (hstretch 0)).symm
        _ = ‖stretchMap lam₁ lam₂ (triEdge T 1) + stretchMap lam₁ lam₂ (triEdge T 2)‖ ^ 2 := by
            rw [h0, norm_neg]
        _ = ‖stretchMap lam₁ lam₂ (triEdge T 1)‖ ^ 2 +
              2 * ⟪stretchMap lam₁ lam₂ (triEdge T 1), stretchMap lam₁ lam₂ (triEdge T 2)⟫_ℝ +
              ‖stretchMap lam₁ lam₂ (triEdge T 2)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
              real_inner_comm (stretchMap lam₁ lam₂ (triEdge T 2)) _,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
        _ = L ^ 2 + 2 * D_entry T lam₁ lam₂ 1 2 + L ^ 2 := by
            rw [hstretch 1, hstretch 2, h12]
    linarith
  have hd01 : D_entry T lam₁ lam₂ 0 1 = -(1 / 2 : ℝ) * L ^ 2 := by
    have hsum : triEdge T 0 = -(triEdge T 1 + triEdge T 2) := by
      have h := sum_triEdge T; rw [Fin.sum_univ_three] at h
      exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
    have h01 : D_entry T lam₁ lam₂ 0 1 = -(D_entry T lam₁ lam₂ 1 1 + D_entry T lam₁ lam₂ 1 2) := by
      rw [D_entry_apply, D_entry_apply, D_entry_apply, hsum]
      simp only [PiLp.neg_apply, PiLp.add_apply]; ring
    rw [h01, hd_diag 1, hd12]; ring
  have hd20 : D_entry T lam₁ lam₂ 2 0 = -(1 / 2 : ℝ) * L ^ 2 := by
    have hsum : triEdge T 0 = -(triEdge T 1 + triEdge T 2) := by
      have h := sum_triEdge T; rw [Fin.sum_univ_three] at h
      exact eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
    have h20 : D_entry T lam₁ lam₂ 2 0 = -(D_entry T lam₁ lam₂ 1 2 + D_entry T lam₁ lam₂ 2 2) := by
      rw [D_entry_apply, D_entry_apply, D_entry_apply, hsum]
      simp only [PiLp.neg_apply, PiLp.add_apply]; ring
    rw [h20, hd12, hd_diag 2]; ring
  have hnonobt : ∀ i j : Fin 3, i ≠ j → D_entry T lam₁ lam₂ i j ≤ 0 := by
    intro i j hij
    have hoff : D_entry T lam₁ lam₂ i j = -(1 / 2 : ℝ) * L ^ 2 := by
      fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
      · exact hd01
      · rw [D_entry_symm]; exact hd20
      · rw [D_entry_symm]; exact hd01
      · exact hd12
      · exact hd20
      · rw [D_entry_symm]; exact hd12
    rw [hoff]; nlinarith [sq_nonneg L]
  refine ⟨hnonobt, ?_⟩
  rw [dazevedoSimpson_Linf_error T hlam₁ hlam₂ hnonobt, hd_diag 0, hd_diag 1, hd_diag 2]
  have hdet := D_entry_det_eq T lam₁ lam₂
  rw [hd_diag 1, hd_diag 2, hd12] at hdet
  have hA2 : 4 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2 = (3 / 4 : ℝ) * L ^ 4 := by linarith
  have hA_eq : 2 * Real.sqrt (lam₁ * lam₂) * FiniteElement.triArea T = Real.sqrt 3 / 2 * L ^ 2 := by
    have hsq : (2 * Real.sqrt (lam₁ * lam₂) * FiniteElement.triArea T) ^ 2 =
        (Real.sqrt 3 / 2 * L ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hlam₁ hlam₂).le, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith
    have hTA_nn : 0 ≤ FiniteElement.triArea T := (FiniteElement.triArea_pos T).le
    have hlhs_nn : 0 ≤ 2 * Real.sqrt (lam₁ * lam₂) * FiniteElement.triArea T := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt 3 / 2 * L ^ 2 := by positivity
    exact (sq_eq_sq₀ hlhs_nn hrhs_nn).mp hsq
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hden : 16 * lam₁ * lam₂ * FiniteElement.triArea T ^ 2 = 3 * L ^ 4 := by linarith
  rw [hden]
  calc L ^ 2 * L ^ 2 * L ^ 2 / (3 * L ^ 4) = L ^ 2 / 3 := by field_simp [hL.ne']
    _ = (4 / (3 * Real.sqrt 3)) * (Real.sqrt 3 / 4 * L ^ 2) := by field_simp [hs3]
    _ = (4 / (3 * Real.sqrt 3)) * Real.sqrt (lam₁ * lam₂) * FiniteElement.triArea T := by
        have hhalf : Real.sqrt 3 / 4 * L ^ 2 =
            Real.sqrt (lam₁ * lam₂) * FiniteElement.triArea T := by linarith
        rw [hhalf]; ring

end EquilateralOptimality

end Papers.arxiv_1201_1632
