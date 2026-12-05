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

public import Papers.arxiv_1207_2372.CenterOfMassEqVertex
public import Papers.arxiv_1207_2372.CurveAnalysis

/-!
# Main Theorems and Compiled-Source Discrepancies for Deng–Zhang (`arXiv:1207.2372v1`)

Formalizes Lemma 1.1 (Long–Sun symmetry on `ℝ²`), the Section 4 algebraic equivalence and
Theorem 1.2, the combined classification of positive-mass planar symmetric concave four-body
central configurations (Theorems 1.1 and 1.2), and counterexamples for compiled-source
discrepancies,
all under standard Lean axioms.

## Main results

1. **Lemma 1.1 (`concave.tex:83–91`)**: `lemma_1_1` and `lemma_1_1_of_mem_convexHull`
   (planar specialization of `Dynamics.NBodyGeometry.longSun_concave_symmetry`).
2. **Section 4 algebra (`Eqs. (4.1)–(4.11)`)**: `reducedSystem_of_massFormulas`,
   `eq_massFormulas_of_reducedSystem`.
3. **Theorem 1.2 (`concave.tex:119–138`)**: `theorem_1_2_regions`, `theorem_1_2`,
   `theorem_1_2_mass_formulas`, `theorem_1_2_iff`, and the combined classification
   `symConfig_centralConfig_iff`.
4. **Compiled-source discrepancies**: `erratum_triple_intersection_not_three`,
`erratum_p4_curve_typo`,
   `erratum_eq_4_2_sign`, and `erratum_lemma_4_2_counterexample`.
-/

public section

namespace Papers.arxiv_1207_2372

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.NBodyGeometry

private lemma sqrt_three_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma sqrt_one_add_sq_ne_zero (x : ℝ) : Real.sqrt (1 + x ^ 2) ≠ 0 :=
  (sqrt_one_add_sq_pos x).ne'

private lemma sqrt_one_add_sq_at_sqrt_three_div_three :
    Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) = 2 * Real.sqrt 3 / 3 := by
  have h : (1 : ℝ) + (Real.sqrt 3 / 3) ^ 2 = (2 * Real.sqrt 3 / 3) ^ 2 := by
    calc (1 : ℝ) + (Real.sqrt 3 / 3) ^ 2
        = 1 + Real.sqrt 3 ^ 2 / 9 := by ring
      _ = 1 + 3 / 9 := by rw [sqrt_three_sq]
      _ = 4 * 3 / 9 := by norm_num
      _ = 4 * Real.sqrt 3 ^ 2 / 9 := by rw [sqrt_three_sq]
      _ = (2 * Real.sqrt 3 / 3) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]

/-! ### Lemma 1.1: Long–Sun planar concave symmetry theorem -/

section Lemma11

/-- **Lemma 1.1 (Long–Sun symmetry in `ℝ²`)**: Any planar concave four-body central configuration
`q : Fin 4 → EuclideanSpace ℝ (Fin 2)` with masses `(β, α, β, β)` (`α, β > 0`) and interior body
`q 1` inside the triangle formed by `q 0, q 2, q 3` is either equilateral with `q 1` at the
centroid, or isosceles with `q 1` on the symmetry axis. -/
theorem lemma_1_1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : Fin 4 → ℝ}
    (hm1 : m 1 = α) (hm0 : m 0 = β) (hm2 : m 2 = β) (hm3 : m 3 = β)
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hcc : IsCentralConfig m q)
    (hconc : IsConcaveFourBodyAt q 1) :
    (‖q 0 - q 2‖ = ‖q 0 - q 3‖ ∧ ‖q 0 - q 2‖ = ‖q 2 - q 3‖ ∧
      q 1 = (1 / 3 : ℝ) • (q 0 + q 2 + q 3) ∧
      ‖q 1 - q 0‖ = ‖q 1 - q 2‖ ∧ ‖q 1 - q 0‖ = ‖q 1 - q 3‖) ∨
    (∃ a b c : Fin 4, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ‖q a - q c‖ = ‖q b - q c‖ ∧ ‖q 1 - q a‖ = ‖q 1 - q b‖ ∧
      q 1 ∈ openSegment ℝ (q c) ((1 / 2 : ℝ) • (q a + q b)) ∧
      ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        R (q 1 - q c) = q 1 - q c ∧ R (q a - q c) = q b - q c ∧
        R (q b - q c) = q a - q c ∧ Function.Involutive R) :=
  longSun_concave_symmetry hα hβ hm1 hm0 hm2 hm3 hcc hconc

/-- **Lemma 1.1 (Convex-hull form)**: Non-collinearity together with
`q 1 ∈ convexHull ℝ {q 0, q 2, q 3}` implies the same equilateral-or-isosceles symmetry
conclusion. -/
theorem lemma_1_1_of_mem_convexHull {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {m : Fin 4 → ℝ}
    (hm1 : m 1 = α) (hm0 : m 0 = β) (hm2 : m 2 = β) (hm3 : m 3 = β)
    {q : Fin 4 → EuclideanSpace ℝ (Fin 2)} (hcc : IsCentralConfig m q)
    (hnc : ¬ Collinear ℝ (Set.range q))
    (hmem : q 1 ∈ convexHull ℝ ({q 0, q 2, q 3} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (‖q 0 - q 2‖ = ‖q 0 - q 3‖ ∧ ‖q 0 - q 2‖ = ‖q 2 - q 3‖ ∧
      q 1 = (1 / 3 : ℝ) • (q 0 + q 2 + q 3) ∧
      ‖q 1 - q 0‖ = ‖q 1 - q 2‖ ∧ ‖q 1 - q 0‖ = ‖q 1 - q 3‖) ∨
    (∃ a b c : Fin 4, a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ‖q a - q c‖ = ‖q b - q c‖ ∧ ‖q 1 - q a‖ = ‖q 1 - q b‖ ∧
      q 1 ∈ openSegment ℝ (q c) ((1 / 2 : ℝ) • (q a + q b)) ∧
      ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
        R (q 1 - q c) = q 1 - q c ∧ R (q a - q c) = q b - q c ∧
        R (q b - q c) = q a - q c ∧ Function.Involutive R) :=
  longSun_concave_symmetry_of_mem_convexHull hα hβ hm1 hm0 hm2 hm3 hcc hnc hmem

end Lemma11

/-! ### Section 4 algebra, `Theorem 1.2`, and full classification -/

section AlgebraAndTheorem12

/-- For `0 < s < t`, `0 < lam`, and `p₂(s, t) ≠ 0`, the explicit formulas `(mass1Formula,
mass3Formula, mass4Formula, cyFormula)` satisfy `ReducedSystem`. -/
theorem reducedSystem_of_massFormulas {lam s t : ℝ} (hs : 0 < s) (hst : s < t) (hlam : 0 < lam)
    (hp2 : p2 s t ≠ 0) :
    ReducedSystem
      ![mass1Formula lam s t, mass1Formula lam s t, mass3Formula lam s t, mass4Formula lam s t]
      s t lam (cyFormula s t) := by
  have ht : t ≠ 0 := (hs.trans hst).ne'
  have hd : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  have hrs : Real.sqrt (1 + s ^ 2) ≠ 0 := sqrt_one_add_sq_ne_zero s
  have hrt : Real.sqrt (1 + t ^ 2) ≠ 0 := sqrt_one_add_sq_ne_zero t
  have hp5 : p5 s t ≠ 0 := (p5_pos hs hst).ne'
  rw [reducedSystem_iff]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [mass1Formula_apply, mass3Formula_apply, mass4Formula_apply]
  have heq3 : (-2 * t / Real.sqrt (1 + t ^ 2) ^ 3) *
        (lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
          (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) *
          (((t - s) ^ 3 - Real.sqrt (1 + s ^ 2) ^ 3) / p2 s t)) +
      ((s - t) / (t - s) ^ 3) * (lam * (t - cyFormula s t) / (t - s) * (p1 t / p2 s t)) =
      -lam * (t - cyFormula s t) := by
    field_simp [ht, hd, hrs, hrt, hp2]
    rw [p1_apply, p2_apply]
    field_simp [ht, hd, hrs, hrt]
    ring
  have heq2 : (t / Real.sqrt (1 + t ^ 2) ^ 3) *
        (lam * s * Real.sqrt (1 + t ^ 2) ^ 3 / (Real.sqrt (1 + s ^ 2) ^ 6 * (t - s) ^ 3) *
          (p3 s * p4 s t / (p5 s t * p2 s t))) +
      (s / Real.sqrt (1 + s ^ 2) ^ 3) *
        (lam * (t - cyFormula s t) / (t - s) * (p1 t / p2 s t)) = lam * cyFormula s t := by
    rw [cyFormula_apply]
    field_simp [ht, hd, hrs, hrt, hp2, hp5]
    rw [p1_apply, p2_apply, p3_apply, p4_apply, p5_apply]
    field_simp [ht, hd, hrs, hrt]
    ring
  have heq1 : (2 / (2 : ℝ) ^ 3) *
        (lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
          (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) *
          (((t - s) ^ 3 - Real.sqrt (1 + s ^ 2) ^ 3) / p2 s t)) +
      (1 / Real.sqrt (1 + t ^ 2) ^ 3) *
        (lam * s * Real.sqrt (1 + t ^ 2) ^ 3 / (Real.sqrt (1 + s ^ 2) ^ 6 * (t - s) ^ 3) *
          (p3 s * p4 s t / (p5 s t * p2 s t))) +
      (1 / Real.sqrt (1 + s ^ 2) ^ 3) *
        (lam * (t - cyFormula s t) / (t - s) * (p1 t / p2 s t)) = lam := by
    rw [cyFormula_apply]
    field_simp [ht, hd, hrs, hrt, hp2, hp5]
    rw [p1_apply, p2_apply, p3_apply, p4_apply, p5_apply]
    field_simp [ht, hd, hrs, hrt]
    ring
  have heq4 : (-2 * s / Real.sqrt (1 + s ^ 2) ^ 3) *
        (lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
          (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) *
          (((t - s) ^ 3 - Real.sqrt (1 + s ^ 2) ^ 3) / p2 s t)) +
      ((t - s) / (t - s) ^ 3) *
        (lam * s * Real.sqrt (1 + t ^ 2) ^ 3 / (Real.sqrt (1 + s ^ 2) ^ 6 * (t - s) ^ 3) *
          (p3 s * p4 s t / (p5 s t * p2 s t))) = -lam * (s - cyFormula s t) := by
    rw [cyFormula_apply]
    field_simp [ht, hd, hrs, hrt, hp2, hp5]
    rw [p2_apply, p3_apply, p4_apply, p5_apply]
    field_simp [ht, hd, hrs, hrt]
    ring
  exact ⟨heq1, heq2, heq3, heq4⟩

private lemma eq_cyFormula_of_reducedSystem {m : Fin 4 → ℝ} {s t lam cy : ℝ}
    (hs : 0 < s) (hst : s < t) (hlam : 0 < lam) (hred : ReducedSystem m s t lam cy) :
    cy = cyFormula s t := by
  have hp5 : p5 s t ≠ 0 := (p5_pos hs hst).ne'
  rcases reducedSystem_iff.mp hred with ⟨_, heq2, heq3, heq4⟩
  have h41 : (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 +
      (t / Real.sqrt (1 + t ^ 2) ^ 3) * ((s - t) / (t - s) ^ 3) * m 2 =
      lam * (((s - t) / (t - s) ^ 3 - s / Real.sqrt (1 + s ^ 2) ^ 3) * cy +
        t * s / Real.sqrt (1 + s ^ 2) ^ 3) := by
    linear_combination -(((t - s) / (t - s) ^ 3) * heq2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * heq3)
  have h42 : (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 +
      (t / Real.sqrt (1 + t ^ 2) ^ 3) * ((s - t) / (t - s) ^ 3) * m 2 =
      lam * (s - cy) * (t / Real.sqrt (1 + t ^ 2) ^ 3) := by
    linear_combination -(t / Real.sqrt (1 + t ^ 2) ^ 3) * heq4
  have h43 : (((s - t) / (t - s) ^ 3 - s / Real.sqrt (1 + s ^ 2) ^ 3) * cy +
      t * s / Real.sqrt (1 + s ^ 2) ^ 3) = (s - cy) * (t / Real.sqrt (1 + t ^ 2) ^ 3) := by
    apply mul_left_cancel₀ hlam.ne'
    linarith
  have hp5_cy : p5 s t * cy =
      t * s / Real.sqrt (1 + s ^ 2) ^ 3 - t * s / Real.sqrt (1 + t ^ 2) ^ 3 := by
    rw [p5_apply]
    linear_combination -h43
  rw [cyFormula_apply]
  exact eq_div_of_mul_eq hp5 (by rw [mul_comm]; exact hp5_cy)

/-- Uniqueness of mass formulas (Eqs. `(4.4)`, `(4.8)`–`(4.11)`) from `ReducedSystem` when
`cy ≠ s`. -/
theorem eq_massFormulas_of_reducedSystem {m : Fin 4 → ℝ} {s t lam cy : ℝ}
    (hs : 0 < s) (hst : s < t) (hlam : 0 < lam) (hm : ∀ i, 0 < m i) (hm01 : m 0 = m 1)
    (hcy_ne : cy ≠ s) (hred : ReducedSystem m s t lam cy) :
    cy = cyFormula s t ∧ p2 s t ≠ 0 ∧
      m 1 = mass1Formula lam s t ∧ m 2 = mass3Formula lam s t ∧ m 3 = mass4Formula lam s t := by
  have ht : 0 < t := hs.trans hst
  have hd : t - s ≠ 0 := (sub_pos.mpr hst).ne'
  have hrs : Real.sqrt (1 + s ^ 2) ≠ 0 := sqrt_one_add_sq_ne_zero s
  have hrt : Real.sqrt (1 + t ^ 2) ≠ 0 := sqrt_one_add_sq_ne_zero t
  have hp5 : p5 s t ≠ 0 := (p5_pos hs hst).ne'
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have hbc1 : barycenter m (symConfig s t) 1 = cy :=
    barycenter_symConfig_apply_one_of_reducedSystem hst hM hlam.ne' hm01 hred
  have hsub_cy_pos : 0 < t - cy := by
    rw [← hbc1, barycenter_symConfig_apply_one, totalMass_def, Fin.sum_univ_four]
    have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2; have hm3 := hm 3
    have hnum : 0 < t * (m 0 + m 1 + m 2 + m 3) - (t * m 2 + s * m 3) := by nlinarith
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  have hcy : cy = cyFormula s t := eq_cyFormula_of_reducedSystem hs hst hlam hred
  rcases reducedSystem_iff.mp hred with ⟨heq1, heq2, heq3, _⟩
  have hm2_eq : m 2 = (Real.sqrt (1 + t ^ 2) ^ 3 / t) *
      (lam * cy - (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3) := by
    have h : (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 =
        lam * cy - (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 := by linarith
    field_simp [ht.ne', hrt] at h ⊢
    linear_combination h
  have hm1_eq : m 1 = (Real.sqrt (1 + t ^ 2) ^ 3 / (2 * t)) *
      (lam * (t - cy) - ((t - s) / (t - s) ^ 3) * m 3) := by
    have h : (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 =
        lam * (t - cy) - ((t - s) / (t - s) ^ 3) * m 3 := by
      linear_combination -heq3
    field_simp [ht.ne', hrt] at h ⊢
    linear_combination h
  have hm3_rel : (t - s) * p2 s t * m 3 = lam * (t - cy) * p1 t := by
    rw [hm1_eq, hm2_eq] at heq1
    rw [p1_apply, p2_apply]
    have hdiff : (t - s) * ((2 / Real.sqrt (1 + s ^ 2)) ^ 3 -
          (Real.sqrt (1 + t ^ 2) / (t - s)) ^ 3) * m 3 -
        lam * (t - cy) * (2 ^ 3 - Real.sqrt (1 + t ^ 2) ^ 3) =
        8 * t * ((2 / (2 : ℝ) ^ 3) *
            ((Real.sqrt (1 + t ^ 2) ^ 3 / (2 * t)) *
              (lam * (t - cy) - (t - s) / (t - s) ^ 3 * m 3)) +
          (1 / Real.sqrt (1 + t ^ 2) ^ 3) *
            ((Real.sqrt (1 + t ^ 2) ^ 3 / t) * (lam * cy - s / Real.sqrt (1 + s ^ 2) ^ 3 * m 3)) +
          (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 - lam) := by
      field_simp [ht.ne', hd, hrs, hrt]
      ring
    rw [heq1, sub_self, mul_zero] at hdiff
    linarith
  have hp2_ne : p2 s t ≠ 0 := by
    intro hp2
    rw [hp2, mul_zero, zero_mul] at hm3_rel
    have hp1 : p1 t = 0 := by
      rcases mul_eq_zero.mp hm3_rel.symm with h0 | h1
      · exact absurd h0 (mul_pos hlam hsub_cy_pos).ne'
      · exact h1
    have ht3 : t = Real.sqrt 3 := (p1_eq_zero_iff ht).mp hp1
    have hs3 : s = Real.sqrt 3 / 3 := by
      rcases (p2_eq_zero_iff_eq_p2CurveT hs hst).mp hp2 with ⟨hs_lt, hcurve⟩
      rw [ht3] at hcurve
      have hp2c : p2CurveT s = p2CurveT (Real.sqrt 3 / 3) := by
        rw [← hcurve, p2CurveT_sqrt_three_div_three]
      exact strictMonoOn_p2CurveT.injOn ⟨hs.le, hs_lt⟩
        ⟨by positivity, by linarith [sqrt_three_pos]⟩ hp2c
    have hp4 : p4 s t = 0 := by
      rw [hs3, ht3, p4_eq_zero_iff_eq_p4CurveT, p4CurveT_sqrt_three_div_three]
    exact hcy_ne (hcy.trans ((cyFormula_eq_self_iff hs hst).mpr hp4))
  have hm3_eq : m 3 = mass4Formula lam s t := by
    rw [hcy] at hm3_rel
    rw [mass4Formula_apply]
    field_simp [hd, hp2_ne]
    linear_combination hm3_rel
  have hm2_eq' : m 2 = mass3Formula lam s t := by
    rw [hm2_eq, hm3_eq, mass3Formula_apply, mass4Formula_apply, hcy, cyFormula_apply]
    field_simp [ht.ne', hd, hrs, hrt, hp2_ne, hp5]
    rw [p1_apply, p2_apply, p3_apply, p4_apply, p5_apply]
    field_simp [ht.ne', hd, hrs, hrt]
    ring
  have hm1_eq' : m 1 = mass1Formula lam s t := by
    rw [hm1_eq, hm3_eq, mass1Formula_apply, mass4Formula_apply, hcy]
    field_simp [ht.ne', hd, hrs, hrt, hp2_ne]
    rw [p1_apply, p2_apply]
    field_simp [ht.ne', hd, hrs, hrt]
    ring
  exact ⟨hcy, hp2_ne, hm1_eq', hm2_eq', hm3_eq⟩

/-- Topological summary of the two regions `C` and `D` in **Theorem 1.2**: both `regionC` and
`regionD` are open, bounded, nonempty, and mutually disjoint subsets of `{(s, t) | 0 < s < t}`. -/
theorem theorem_1_2_regions :
    IsOpen regionC ∧ Bornology.IsBounded regionC ∧ regionC.Nonempty ∧
      IsOpen regionD ∧ Bornology.IsBounded regionD ∧ regionD.Nonempty ∧
      Disjoint regionC regionD :=
  ⟨isOpen_regionC, isBounded_regionC, regionC_nonempty,
    isOpen_regionD, isBounded_regionD, regionD_nonempty, disjoint_regionC_regionD⟩

/-- **Theorem 1.2 (Existence and formulas on `C ∪ D`)**: For any `(s, t) ∈ regionC ∪ regionD` and
any `lam > 0`, the explicit masses `mass1Formula`, `mass3Formula`, `mass4Formula` are all
strictly positive and realize `symConfig s t` as a central configuration with multiplier `lam` and
center of mass `c ≠ q₃` having vertical coordinate `cyFormula s t`. -/
theorem theorem_1_2 {lam s t : ℝ} (hCD : (s, t) ∈ regionC ∪ regionD) (hlam : 0 < lam) :
    let m : Fin 4 → ℝ :=
      ![mass1Formula lam s t, mass1Formula lam s t, mass3Formula lam s t, mass4Formula lam s t]
    (∀ i, 0 < m i) ∧ IsCentralConfigWith m (symConfig s t) lam ∧
      barycenter m (symConfig s t) ≠ symConfig s t 3 ∧
      barycenter m (symConfig s t) 1 = cyFormula s t := by
  intro m
  have hst_pair : 0 < s ∧ s < t ∧ p2 s t ≠ 0 ∧ p4 s t ≠ 0 := by
    rcases hCD with hC | hD
    · rcases mem_regionC_iff.mp hC with ⟨hs, hst, _, hp4⟩
      exact ⟨hs, hst, (p2_pos_of_mem_regionC hC).ne', hp4.ne⟩
    · rcases mem_regionD_iff.mp hD with ⟨hs, hst, _, _, hp4⟩
      exact ⟨hs, hst, (p2_neg_of_mem_regionD hD).ne, hp4.ne'⟩
  rcases hst_pair with ⟨hs, hst, hp2, hp4⟩
  have ⟨hm1, hm3, hm4⟩ := (lemma_4_3 hs hst hlam).mpr hCD
  have hm_pos : ∀ i : Fin 4, 0 < m i := by
    intro i; fin_cases i <;> assumption
  have hred : ReducedSystem m s t lam (cyFormula s t) :=
    reducedSystem_of_massFormulas hs hst hlam hp2
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm_pos
  have hm01 : m 0 = m 1 := by simp [m]
  have hcc : IsCentralConfigWith m (symConfig s t) lam :=
    isCentralConfigWith_symConfig_of_reducedSystem hs hst hM hlam.ne' hm01 hred
  have hbc1 : barycenter m (symConfig s t) 1 = cyFormula s t :=
    barycenter_symConfig_apply_one_of_reducedSystem hst hM hlam.ne' hm01 hred
  have hbc_ne : barycenter m (symConfig s t) ≠ symConfig s t 3 := by
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    rw [hbc1, symConfig_three] at h1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact hp4 ((cyFormula_eq_self_iff hs hst).mp h1)
  exact ⟨hm_pos, hcc, hbc_ne, hbc1⟩

/-- **Theorem 1.2 (Necessary mass formulas)**: Any positive-mass central configuration of
`symConfig s t` (`0 < s < t`) with `barycenter m (symConfig s t) ≠ symConfig s t 3` has `lam > 0`,
`(s, t) ∈ regionC ∪ regionD`, `p₂(s, t) ≠ 0`, and masses uniquely given by `mass1Formula`,
`mass3Formula`, `mass4Formula`. -/
theorem theorem_1_2_mass_formulas {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s) (hst : s < t)
    (hm : ∀ i, 0 < m i) (hcc : IsCentralConfigWith m (symConfig s t) lam)
    (hbc : barycenter m (symConfig s t) ≠ symConfig s t 3) :
    0 < lam ∧ (s, t) ∈ regionC ∪ regionD ∧ p2 s t ≠ 0 ∧
      m 0 = mass1Formula lam s t ∧ m 1 = mass1Formula lam s t ∧
      m 2 = mass3Formula lam s t ∧ m 3 = mass4Formula lam s t ∧
      barycenter m (symConfig s t) 1 = cyFormula s t := by
  have hlam : 0 < lam := hcc.lam_pos hm (by decide)
  obtain ⟨hm01, hred⟩ := (isCentralConfigWith_symConfig_iff_reduced hs hst).mp hcc
  have hbc0 : barycenter m (symConfig s t) 0 = 0 :=
    barycenter_symConfig_apply_zero_of_isCentralConfigWith hs hst hcc
  have hbc1_ne : barycenter m (symConfig s t) 1 ≠ s := by
    intro h1
    apply hbc
    ext j; fin_cases j
    · simp [hbc0]
    · simp [h1]
  rcases eq_massFormulas_of_reducedSystem hs hst hlam hm hm01 hbc1_ne hred with
    ⟨hcy, hp2, hm1, hm2, hm3⟩
  have hpos : 0 < mass1Formula lam s t ∧ 0 < mass3Formula lam s t ∧ 0 < mass4Formula lam s t :=
    ⟨hm1 ▸ hm 1, hm2 ▸ hm 2, hm3 ▸ hm 3⟩
  have hCD : (s, t) ∈ regionC ∪ regionD := (lemma_4_3 hs hst hlam).mp hpos
  exact ⟨hlam, hCD, hp2, hm01.trans hm1, hm1, hm2, hm3, hcy⟩

/-- **Theorem 1.2 (Full characterization)**: For `0 < s < t`, `symConfig s t` admits positive
masses making it a central configuration with `c ≠ q₃` if and only if `(s, t) ∈ regionC ∪ regionD`.
-/
theorem theorem_1_2_iff {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (∃ m : Fin 4 → ℝ, (∀ i, 0 < m i) ∧ IsCentralConfig m (symConfig s t) ∧
      barycenter m (symConfig s t) ≠ symConfig s t 3) ↔ (s, t) ∈ regionC ∪ regionD := by
  constructor
  · rintro ⟨m, hm, hcc, hbc⟩
    rcases isCentralConfig_iff.mp hcc with ⟨lam, hccw⟩
    exact (theorem_1_2_mass_formulas hs hst hm hccw hbc).2.1
  · intro hCD
    rcases theorem_1_2 hCD (by norm_num : (0 : ℝ) < 1) with ⟨hm, hccw, hbc, _⟩
    exact ⟨_, hm, hccw.isCentralConfig, hbc⟩

/-- **Combined Classification (Theorems 1.1 and 1.2)**: For `0 < s < t`, `symConfig s t` is a
central configuration for some positive masses if and only if either `(s, t) ∈ regionC ∪ regionD`
(the case `c ≠ q₃`) or `(s, t) = (√3 / 3, √3)` (the case `c = q₃`). -/
theorem symConfig_centralConfig_iff {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (∃ m : Fin 4 → ℝ, (∀ i, 0 < m i) ∧ IsCentralConfig m (symConfig s t)) ↔
      (s, t) ∈ regionC ∪ regionD ∨ (s = Real.sqrt 3 / 3 ∧ t = Real.sqrt 3) := by
  constructor
  · rintro ⟨m, hm, hcc⟩
    by_cases hbc : barycenter m (symConfig s t) = symConfig s t 3
    · have ⟨ht_eq, hs_eq, _, _⟩ := (theorem_1_1 hs hst hm).mp ⟨hbc, hcc⟩
      exact Or.inr ⟨hs_eq, ht_eq⟩
    · exact Or.inl ((theorem_1_2_iff hs hst).mp ⟨m, hm, hcc, hbc⟩)
  · rintro (hCD | ⟨rfl, rfl⟩)
    · rcases (theorem_1_2_iff hs hst).mpr hCD with ⟨m, hm, hcc, _⟩
      exact ⟨m, hm, hcc⟩
    · let m : Fin 4 → ℝ := ![1, 1, 1, 1]
      have hm : ∀ i : Fin 4, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
      exact ⟨m, hm, ((theorem_1_1 hs hst hm).mpr ⟨rfl, rfl, rfl, rfl⟩).2⟩

end AlgebraAndTheorem12

/-! ### Compiled-source discrepancies and discrepancy counterexamples -/

section Errata

/-- Refutes the paper's stated triple intersection point `(√3 / 3, 3)` (in the proof of Lemma 4.2,
`concave.tex:416`): neither `p₁(3)` nor `p₄(√3 / 3, 3)` vanishes. -/
theorem erratum_triple_intersection_not_three :
    p1 3 ≠ 0 ∧ p4 (Real.sqrt 3 / 3) 3 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have h : p1 3 < 0 := (p1_neg_iff (by norm_num : (0 : ℝ) < 3)).mpr
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)
    exact h.ne
  · have h : p4 (Real.sqrt 3 / 3) 3 < 0 := by
      rw [p4_neg_iff, sqrt_one_add_sq_at_sqrt_three_div_three]
      have h3 : Real.sqrt 3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    exact h.ne

/-- Refutes the typographical curve formula `t = s + √(1 + t²)` for `p₄ = 0` (in the proof of
Lemma 4.2, `concave.tex:413`) at the interior point `(3 / 4, 2)` (`0 < s < t`): `(3 / 4, 2)`
satisfies `p₄(3 / 4, 2) = 0`, yet `2 ≠ 3 / 4 + √(1 + 2²)`. -/
theorem erratum_p4_curve_typo :
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) < 2 ∧ p4 (3 / 4) 2 = 0 ∧
      (2 : ℝ) ≠ 3 / 4 + Real.sqrt (1 + 2 ^ 2) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [p4_eq_zero_iff]
    have hsqrt : Real.sqrt (1 + (3 / 4 : ℝ) ^ 2) = 5 / 4 := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      norm_num
    linarith
  · intro h
    have h1 : (5 / 4 : ℝ) = Real.sqrt 5 := by
      have : (5 / 4 : ℝ) = Real.sqrt (1 + 2 ^ 2) := by linarith
      norm_num at this
      exact this
    have hsq : (5 / 4 : ℝ) ^ 2 = Real.sqrt 5 ^ 2 := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- Refutes the sign typo `(c_y - s)` in the right-hand side of Eqs. `(4.2)` and `(4.3)`
(`concave.tex:261, 265`) at the concrete central configuration `(s, t) = (1, 2) ∈ regionD` with
`λ = 1`: the true identity holds with `(s - c_y)`, whereas both `(4.2)` and `(4.3)` with
`(c_y - s)` fail. -/
theorem erratum_eq_4_2_sign :
    let m : Fin 4 → ℝ :=
      ![mass1Formula 1 1 2, mass1Formula 1 1 2, mass3Formula 1 1 2, mass4Formula 1 1 2]
    let cy := barycenter m (symConfig 1 2) 1
    (1, 2) ∈ regionD ∧ (∀ i, 0 < m i) ∧ IsCentralConfigWith m (symConfig 1 2) 1 ∧
      (2 * 2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * (1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * m 1 +
          (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * ((1 - 2) / (2 - 1) ^ 3) * m 2 =
        1 * (1 - cy) * (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) ∧
      (2 * 2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * (1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * m 1 +
          (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * ((1 - 2) / (2 - 1) ^ 3) * m 2 ≠
        1 * (cy - 1) * (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) ∧
      ((1 - 2) / (2 - 1) ^ 3 - 1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * cy +
          2 * 1 / Real.sqrt (1 + 1 ^ 2) ^ 3 ≠
        (cy - 1) * (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) := by
  intro m cy
  have hD : ((1 : ℝ), (2 : ℝ)) ∈ regionD := mem_regionD_witness
  rcases theorem_1_2 (Or.inr hD) (by norm_num : (0 : ℝ) < 1) with ⟨hm, hcc, _, hbc1⟩
  have hred := ((isCentralConfigWith_symConfig_iff_reduced (by norm_num) (by norm_num)).mp hcc).2
  rcases reducedSystem_iff.mp hred with ⟨_, heq2, heq3, heq4⟩
  have htrue42 :
      (2 * 2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * (1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * m 1 +
          (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * ((1 - 2) / (2 - 1) ^ 3) * m 2 =
        1 * (1 - cy) * (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) := by
    have h : -(2 / Real.sqrt (1 + 2 ^ 2) ^ 3) *
        ((-2 * 1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * m 1 + ((2 - 1) / (2 - 1) ^ 3) * m 2) =
        -(2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * (-1 * (1 - cy)) :=
      congrArg (-(2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * ·) heq4
    linear_combination h
  have htrue43 :
      ((1 - 2) / (2 - 1) ^ 3 - 1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * cy +
          2 * 1 / Real.sqrt (1 + 1 ^ 2) ^ 3 =
        (1 - cy) * (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) := by
    have h41 : (2 * 2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * (1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * m 1 +
        (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) * ((1 - 2) / (2 - 1) ^ 3) * m 2 =
        ((1 - 2) / (2 - 1) ^ 3 - 1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * cy +
          2 * 1 / Real.sqrt (1 + 1 ^ 2) ^ 3 := by
      linear_combination -(((2 - 1) / (2 - 1) ^ 3) * heq2 +
        (1 / Real.sqrt (1 + 1 ^ 2) ^ 3) * heq3)
    linarith
  have hcy_ne : cy ≠ 1 := by
    intro h1
    have hp4 : p4 1 2 = 0 :=
      (cyFormula_eq_self_iff (by norm_num) (by norm_num)).mp (hbc1.symm.trans h1)
    exact (mem_regionD_iff.mp hD).2.2.2.2.ne' hp4
  have hdiff_ne : (1 - cy) * (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) ≠
      (cy - 1) * (2 / Real.sqrt (1 + 2 ^ 2) ^ 3) := by
    intro heq
    have hne0 : (2 / Real.sqrt (1 + 2 ^ 2) ^ 3 : ℝ) ≠ 0 := by positivity
    have h1cy : 1 - cy = cy - 1 := mul_right_cancel₀ hne0 heq
    exact hcy_ne (by linarith)
  refine ⟨hD, hm, hcc, htrue42, ?_, ?_⟩
  · intro hbad; apply hdiff_ne; linarith
  · intro hbad; apply hdiff_ne; linarith

/-- Refutes the converse direction of the paper's Lemma 4.2 (`concave.tex:379-380`) at
`(s, t, λ) = (2, 5, 1)`: both `mass4Formula` and `mass3Formula` are strictly positive, yet
`(2, 5) ∉ regionC ∪ regionD` (it lies in the omitted third region `regionE`, where
`mass1Formula < 0`). -/
theorem erratum_lemma_4_2_counterexample :
    (0 : ℝ) < 2 ∧ (2 : ℝ) < 5 ∧ (0 : ℝ) < 1 ∧
      0 < mass4Formula 1 2 5 ∧ 0 < mass3Formula 1 2 5 ∧
      (2, 5) ∉ regionC ∪ regionD ∧ (2, 5) ∈ regionE ∧ mass1Formula 1 2 5 < 0 := by
  have hE : ((2 : ℝ), (5 : ℝ)) ∈ regionE := mem_regionE_witness
  have hm := (lemma_4_2_iff (lam := 1) (by norm_num) (by norm_num) (by norm_num)).mpr (Or.inr hE)
  have hnotCD : ((2 : ℝ), (5 : ℝ)) ∉ regionC ∪ regionD := by
    rintro (hC | hD)
    · exact Set.disjoint_left.mp disjoint_regionC_regionE hC hE
    · exact Set.disjoint_left.mp disjoint_regionD_regionE hD hE
  have hm1 : mass1Formula 1 2 5 < 0 := by
    have hts : (0 : ℝ) < 5 - 2 := by norm_num
    have hrs : 0 < Real.sqrt (1 + (2 : ℝ) ^ 2) := sqrt_one_add_sq_pos 2
    have hrt : 0 < Real.sqrt (1 + (5 : ℝ) ^ 2) := sqrt_one_add_sq_pos 5
    have hcy : 0 < 5 - cyFormula 2 5 := sub_cyFormula_pos (by norm_num) (by norm_num)
    have hp4 : p4 2 5 < 0 := (mem_regionE_iff.mp hE).2.2.2.2
    have hp2 : p2 2 5 < 0 := p2_neg_of_mem_regionE hE
    have hpref : 0 < (1 : ℝ) * (2 ^ 3 * Real.sqrt (1 + (5 : ℝ) ^ 2) ^ 3 * (5 - cyFormula 2 5) /
        (2 * 5 * Real.sqrt (1 + (2 : ℝ) ^ 2) ^ 3 * (5 - 2) ^ 3)) := by positivity
    rw [mass1Formula_eq_neg_p4, neg_mul]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hpref) (div_pos_of_neg_of_neg hp4 hp2)
  exact ⟨by norm_num, by norm_num, by norm_num, hm.1, hm.2, hnotCD, hE, hm1⟩

end Errata

end Papers.arxiv_1207_2372
