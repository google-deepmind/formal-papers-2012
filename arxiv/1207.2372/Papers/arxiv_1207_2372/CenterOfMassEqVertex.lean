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

public import Papers.arxiv_1207_2372.SymmetricConfig

/-!
# Center of Mass at the Interior Vertex: Section 3 and Theorem 1.1

Formalizes Section 3 and Theorem 1.1 of Deng–Zhang (`arXiv:1207.2372v1`), characterizing when
the symmetric concave four-body configuration `symConfig s t` (`0 < s < t`) with positive masses
can be a central configuration whose center of mass coincides with the interior axis vertex `q₃`,
under standard Lean axioms.

## Main results

1. **Centered reduced system (`Eq. (3.1)`)**: `barycenter_eq_symConfig_three_iff`,
   `isCentralConfigWith_and_barycenter_eq_three_iff_reduced`.
2. **Algebraic reduction (`Eqs. (3.2)–(3.7)`)**: `mass_one_eq_of_reducedSystem_self`,
   `reducedSystem_self_elim_mass_one`, `sub_eq_sqrt_of_reducedSystem_self`,
   `reducedSystem_self_last_three_iff`, `reducedSystem_self_forces`, `reducedSystem_self_iff`,
   `isCentralConfigWith_barycenter_three_forces`.
3. **Theorem 1.1 and witnesses**: `theorem_1_1_with_lam`, `theorem_1_1`,
   `exists_theorem_1_1_witness`, `not_theorem_1_1_of_ne_sqrt_three`,
   `exists_not_theorem_1_1_witness`.
-/

public section

namespace Papers.arxiv_1207_2372

open Dynamics PaperLib.Dynamics PaperLib.Dynamics.NBodyGeometry

private lemma eq_of_cube_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 3 = b ^ 3) :
    a = b := by
  have hfac : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hab | hq
  · exact sub_eq_zero.mp hab
  · have ha0 : a = 0 := by nlinarith [mul_nonneg ha hb, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [mul_nonneg ha hb, sq_nonneg a]
    rw [ha0, hb0]

private lemma sqrt_one_add_sq_three : Real.sqrt (1 + Real.sqrt 3 ^ 2) = 2 := by
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

private lemma sqrt_one_add_sq_third :
    Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) = 2 * Real.sqrt 3 / 3 := by
  have hpos : 0 ≤ 2 * Real.sqrt 3 / 3 := by positivity
  rw [Real.sqrt_eq_iff_eq_sq (by positivity) hpos]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc 1 + (Real.sqrt 3 / 3) ^ 2 = 1 + Real.sqrt 3 ^ 2 / 9 := by ring
    _ = 4 / 3 := by rw [h3]; norm_num
    _ = 4 * Real.sqrt 3 ^ 2 / 9 := by rw [h3]; norm_num
    _ = (2 * Real.sqrt 3 / 3) ^ 2 := by ring

private lemma sqrt_one_add_sq_third_cube :
    Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) ^ 3 = (8 / 9) * Real.sqrt 3 := by
  rw [sqrt_one_add_sq_third]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (2 * Real.sqrt 3 / 3) ^ 3 = 8 * (Real.sqrt 3 ^ 2 * Real.sqrt 3) / 27 := by ring
    _ = (8 / 9) * Real.sqrt 3 := by rw [h3]; ring

private lemma mass3_coeff_at_sqrt_three :
    (2 * Real.sqrt 3 / Real.sqrt (1 + Real.sqrt 3 ^ 2) ^ 3) *
      (Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) ^ 3 / (Real.sqrt 3 - Real.sqrt 3 / 3)) =
      Real.sqrt 3 / 3 := by
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [sqrt_one_add_sq_three, sqrt_one_add_sq_third_cube]
  have hdiff : Real.sqrt 3 - Real.sqrt 3 / 3 = 2 * Real.sqrt 3 / 3 := by ring
  rw [hdiff]; field_simp [h3pos.ne']; ring

/-! ### Center of mass at the interior vertex -/

section CenteredReduction

/-- The barycenter of `symConfig s t` equals the interior vertex `q₃` if and only if
`m 0 = m 1` and the vertical barycenter coordinate equals `s`. -/
theorem barycenter_eq_symConfig_three_iff {m : Fin 4 → ℝ} (hM : totalMass m ≠ 0) (s t : ℝ) :
    barycenter m (symConfig s t) = symConfig s t 3 ↔
      m 0 = m 1 ∧ barycenter m (symConfig s t) 1 = s := by
  have hq0 := (symConfig_apply_zero s t).2.2.2
  have hq1 := (symConfig_apply_one s t).2.2.2
  constructor
  · intro hb
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hb
    rw [barycenter_symConfig_apply_zero, hq0, div_eq_zero_iff] at h0
    rw [hq1] at h1
    exact ⟨by linarith [h0.resolve_right hM], h1⟩
  · rintro ⟨hm01, h1⟩
    ext k; fin_cases k
    · dsimp; rw [barycenter_symConfig_apply_zero, hm01, sub_self, zero_div, hq0]
    · dsimp; rw [h1, hq1]

/-- For `0 < s < t`, `totalMass m ≠ 0`, and `lam ≠ 0`, the configuration `symConfig s t` has
center of mass at `q₃` and is a central configuration with multiplier `lam` if and only if
`m 0 = m 1` and `ReducedSystem m s t lam s` holds. -/
theorem isCentralConfigWith_and_barycenter_eq_three_iff_reduced {m : Fin 4 → ℝ} {s t lam : ℝ}
    (hs : 0 < s) (hst : s < t) (hM : totalMass m ≠ 0) (hlam : lam ≠ 0) :
    (barycenter m (symConfig s t) = symConfig s t 3 ∧
        IsCentralConfigWith m (symConfig s t) lam) ↔
      m 0 = m 1 ∧ ReducedSystem m s t lam s := by
  rw [barycenter_eq_symConfig_three_iff hM, isCentralConfigWith_symConfig_iff_reduced hs hst]
  constructor
  · rintro ⟨⟨hm01, h1⟩, _, hred⟩
    rw [h1] at hred
    exact ⟨hm01, hred⟩
  · rintro ⟨hm01, hred⟩
    have h1 := barycenter_symConfig_apply_one_of_reducedSystem hst hM hlam hm01 hred
    exact ⟨⟨hm01, h1⟩, hm01, by rwa [h1]⟩

end CenteredReduction

/-! ### Algebraic reduction of the centered equations -/

section AlgebraicReduction

private lemma mass_one_eq_of_eq4 {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s)
    (h4 : (-2 * s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 + ((t - s) / (t - s) ^ 3) * m 2 =
      -lam * (s - s)) :
    m 1 = ((t - s) / (t - s) ^ 3) * (Real.sqrt (1 + s ^ 2) ^ 3 / (2 * s)) * m 2 := by
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hmul : (2 * s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 = ((t - s) / (t - s) ^ 3) * m 2 := by
    linear_combination -h4
  calc m 1 = (Real.sqrt (1 + s ^ 2) ^ 3 / (2 * s)) *
        ((2 * s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1) := by field_simp [hs.ne', hrs.ne']
    _ = (Real.sqrt (1 + s ^ 2) ^ 3 / (2 * s)) * (((t - s) / (t - s) ^ 3) * m 2) := by
        rw [hmul]
    _ = ((t - s) / (t - s) ^ 3) * (Real.sqrt (1 + s ^ 2) ^ 3 / (2 * s)) * m 2 := by ring

/-- Solving the fourth equation of `ReducedSystem m s t lam s` for `m 1` when `0 < s`. -/
theorem mass_one_eq_of_reducedSystem_self {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s)
    (hred : ReducedSystem m s t lam s) :
    m 1 = ((t - s) / (t - s) ^ 3) * (Real.sqrt (1 + s ^ 2) ^ 3 / (2 * s)) * m 2 :=
  mass_one_eq_of_eq4 hs (reducedSystem_iff.mp hred).2.2.2

private lemma elim_mass_one_of_eq3_eq4 {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s) (hst : s < t)
    (h3 : (-2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 + ((s - t) / (t - s) ^ 3) * m 3 =
      -lam * (t - s))
    (h4 : (-2 * s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 + ((t - s) / (t - s) ^ 3) * m 2 =
      -lam * (s - s)) :
    (t / Real.sqrt (1 + t ^ 2) ^ 3) * (1 / (t - s) ^ 3) *
        (Real.sqrt (1 + s ^ 2) ^ 3 / s) * m 2 +
      (1 / (t - s) ^ 3) * m 3 = lam := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrt : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [mass_one_eq_of_eq4 hs h4] at h3
  have h3' : -((t / Real.sqrt (1 + t ^ 2) ^ 3) * (1 / (t - s) ^ 3) *
        (Real.sqrt (1 + s ^ 2) ^ 3 / s) * m 2 + (1 / (t - s) ^ 3) * m 3) * (t - s) =
      -lam * (t - s) := by
    calc _ = (-2 * t / Real.sqrt (1 + t ^ 2) ^ 3) *
          (((t - s) / (t - s) ^ 3) * (Real.sqrt (1 + s ^ 2) ^ 3 / (2 * s)) * m 2) +
        ((s - t) / (t - s) ^ 3) * m 3 := by field_simp [hs.ne', hts.ne', hrt.ne']; ring
      _ = -lam * (t - s) := h3
  exact neg_inj.mp (mul_right_cancel₀ hts.ne' h3')

/-- Eliminating `m 1` between the third and fourth equations of `ReducedSystem m s t lam s` when
`0 < s < t`. -/
theorem reducedSystem_self_elim_mass_one {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s)
    (hst : s < t) (hred : ReducedSystem m s t lam s) :
    (t / Real.sqrt (1 + t ^ 2) ^ 3) * (1 / (t - s) ^ 3) *
        (Real.sqrt (1 + s ^ 2) ^ 3 / s) * m 2 +
      (1 / (t - s) ^ 3) * m 3 = lam := by
  rcases reducedSystem_iff.mp hred with ⟨_, _, h3, h4⟩
  exact elim_mass_one_of_eq3_eq4 hs hst h3 h4

private lemma sub_eq_sqrt_of_eq2_and_elim {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s)
    (hst : s < t) (hlam : lam ≠ 0)
    (h2 : (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 =
      lam * s)
    (h34 : (t / Real.sqrt (1 + t ^ 2) ^ 3) * (1 / (t - s) ^ 3) *
        (Real.sqrt (1 + s ^ 2) ^ 3 / s) * m 2 + (1 / (t - s) ^ 3) * m 3 = lam) :
    t - s = Real.sqrt (1 + s ^ 2) := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2_div : (t / Real.sqrt (1 + t ^ 2) ^ 3) * (1 / s) * m 2 +
      (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam := by
    apply mul_right_cancel₀ hs.ne'
    calc ((t / Real.sqrt (1 + t ^ 2) ^ 3) * (1 / s) * m 2 +
          (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3) * s
        = (t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 := by
            field_simp [hs.ne', hrs.ne', hrt.ne']
      _ = lam * s := h2
  have hscale : (Real.sqrt (1 + s ^ 2) ^ 3 / (t - s) ^ 3) * lam = 1 * lam := by
    calc (Real.sqrt (1 + s ^ 2) ^ 3 / (t - s) ^ 3) * lam
        = (Real.sqrt (1 + s ^ 2) ^ 3 / (t - s) ^ 3) *
            ((t / Real.sqrt (1 + t ^ 2) ^ 3) * (1 / s) * m 2 +
              (1 / Real.sqrt (1 + s ^ 2) ^ 3) * m 3) := by rw [h2_div]
      _ = (t / Real.sqrt (1 + t ^ 2) ^ 3) * (1 / (t - s) ^ 3) *
            (Real.sqrt (1 + s ^ 2) ^ 3 / s) * m 2 + (1 / (t - s) ^ 3) * m 3 := by
            field_simp [hs.ne', hts.ne', hrs.ne', hrt.ne']
      _ = 1 * lam := by rw [h34, one_mul]
  have hratio : Real.sqrt (1 + s ^ 2) ^ 3 / (t - s) ^ 3 = 1 := mul_right_cancel₀ hlam hscale
  have hcube : (t - s) ^ 3 = Real.sqrt (1 + s ^ 2) ^ 3 := by
    have hmul := congrArg (· * (t - s) ^ 3) hratio
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hts.ne'), one_mul] at hmul
    exact hmul.symm
  exact eq_of_cube_eq hts.le hrs.le hcube

/-- Comparing the eliminated equation with the second equation of `ReducedSystem m s t lam s`
using positivity of `t`, `s`, `m 2`, and `m 3` yields `t - s = √(1 + s ^ 2)`. -/
theorem sub_eq_sqrt_of_reducedSystem_self {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s)
    (hst : s < t) (hm2 : 0 < m 2) (hm3 : 0 < m 3) (hred : ReducedSystem m s t lam s) :
    t - s = Real.sqrt (1 + s ^ 2) := by
  have ht : 0 < t := hs.trans hst
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 := (reducedSystem_iff.mp hred).2.1
  have hlam_s : 0 < lam * s := by
    rw [← h2]; positivity
  have hlam : lam ≠ 0 := (pos_of_mul_pos_left hlam_s hs.le).ne'
  exact sub_eq_sqrt_of_eq2_and_elim hs hst hlam h2 (reducedSystem_self_elim_mass_one hs hst hred)

/-- Equivalence between the last three equations of `ReducedSystem m s t lam s` and the solved
expressions for `t - s`, `m 3`, and `m 2` when `0 < s < t` and `0 < lam`. -/
theorem reducedSystem_self_last_three_iff {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s)
    (hst : s < t) (hlam : 0 < lam) :
    ((t / Real.sqrt (1 + t ^ 2) ^ 3) * m 2 + (s / Real.sqrt (1 + s ^ 2) ^ 3) * m 3 = lam * s ∧
        (-2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 + ((s - t) / (t - s) ^ 3) * m 3 =
          -lam * (t - s) ∧
        (-2 * s / Real.sqrt (1 + s ^ 2) ^ 3) * m 1 + ((t - s) / (t - s) ^ 3) * m 2 =
          -lam * (s - s)) ↔
      t - s = Real.sqrt (1 + s ^ 2) ∧
        m 3 = lam * Real.sqrt (1 + s ^ 2) ^ 3 -
          (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) *
            (Real.sqrt (1 + s ^ 2) ^ 3 / (t - s)) * m 1 ∧
        m 2 = (2 * s / (t - s)) * m 1 := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrt : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · rintro ⟨h2, h3, h4⟩
    have hts_eq : t - s = Real.sqrt (1 + s ^ 2) :=
      sub_eq_sqrt_of_eq2_and_elim hs hst hlam.ne' h2 (elim_mass_one_of_eq3_eq4 hs hst h3 h4)
    have hcube : Real.sqrt (1 + s ^ 2) ^ 3 = (t - s) ^ 3 := by rw [hts_eq]
    have hm2_eq : m 2 = (2 * s / (t - s)) * m 1 := by
      rw [hcube] at h4
      have hs1 := congrArg (· * (t - s) ^ 3) h4
      have hl : ((-2 * s / (t - s) ^ 3) * m 1 + ((t - s) / (t - s) ^ 3) * m 2) * (t - s) ^ 3 =
          -2 * s * m 1 + (t - s) * m 2 := by field_simp [hts.ne']
      have hr : -lam * (s - s) * (t - s) ^ 3 = 0 := by ring
      rw [hl, hr] at hs1
      have hts_m2 : (t - s) * m 2 = 2 * s * m 1 := by linarith
      calc m 2 = ((t - s) * m 2) / (t - s) := by field_simp [hts.ne']
        _ = (2 * s * m 1) / (t - s) := by rw [hts_m2]
        _ = (2 * s / (t - s)) * m 1 := by ring
    have hm3_eq : m 3 = lam * Real.sqrt (1 + s ^ 2) ^ 3 -
        (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * (Real.sqrt (1 + s ^ 2) ^ 3 / (t - s)) * m 1 := by
      have h3' : ((t - s) / (t - s) ^ 3) * m 3 =
          lam * (t - s) - (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 := by
        linear_combination -h3
      have hs1 := congrArg (· * (t - s) ^ 2) h3'
      have hl : ((t - s) / (t - s) ^ 3) * m 3 * (t - s) ^ 2 = m 3 := by field_simp [hts.ne']
      have hr : (lam * (t - s) - (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * m 1) * (t - s) ^ 2 =
          lam * (t - s) ^ 3 -
            (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * ((t - s) ^ 3 / (t - s)) * m 1 := by
        field_simp [hts.ne', hrt.ne']
      rw [hl, hr] at hs1
      rwa [← hcube] at hs1
    exact ⟨hts_eq, hm3_eq, hm2_eq⟩
  · rintro ⟨hts_eq, hm3_eq, hm2_eq⟩
    have hcube : Real.sqrt (1 + s ^ 2) ^ 3 = (t - s) ^ 3 := by rw [hts_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [hm2_eq, hm3_eq, hcube]; field_simp [hts.ne', hrt.ne']; ring
    · rw [hm3_eq, hcube]; field_simp [hts.ne', hrt.ne']; ring
    · rw [hm2_eq, hcube]; field_simp [hts.ne']; ring

/-- Substituting the solved last three equations into the first equation of
`ReducedSystem m s t lam s` uniquely forces `t = √3`, `s = √3 / 3`, `m 1 = m 2`, and the
exact affine relation for `m 3` in terms of `lam` and `m 1`. -/
theorem reducedSystem_self_forces {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s) (hst : s < t)
    (hm1 : 0 < m 1) (hlam : 0 < lam) (hred : ReducedSystem m s t lam s) :
    t = Real.sqrt 3 ∧ s = Real.sqrt 3 / 3 ∧ m 1 = m 2 ∧
      m 3 = (8 / 9) * Real.sqrt 3 * lam - (Real.sqrt 3 / 3) * m 1 := by
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrt : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rcases reducedSystem_iff.mp hred with ⟨h1, h234⟩
  obtain ⟨hts_eq, hm3_eq, hm2_eq⟩ := (reducedSystem_self_last_three_iff hs hst hlam).mp h234
  have hcube : Real.sqrt (1 + s ^ 2) ^ 3 = (t - s) ^ 3 := by rw [hts_eq]
  have hfactor : (1 / 4 - 2 / Real.sqrt (1 + t ^ 2) ^ 3) * m 1 = 0 := by
    rw [hm2_eq, hm3_eq, hcube] at h1
    calc (1 / 4 - 2 / Real.sqrt (1 + t ^ 2) ^ 3) * m 1
        = ((2 / (2 : ℝ) ^ 3) * m 1 +
            (1 / Real.sqrt (1 + t ^ 2) ^ 3) * ((2 * s / (t - s)) * m 1) +
            (1 / (t - s) ^ 3) * (lam * (t - s) ^ 3 -
              (2 * t / Real.sqrt (1 + t ^ 2) ^ 3) * ((t - s) ^ 3 / (t - s)) * m 1)) - lam := by
          field_simp [hts.ne', hrt.ne']; ring
      _ = lam - lam := by rw [h1]
      _ = 0 := sub_self lam
  have hcoeff0 : 1 / 4 - 2 / Real.sqrt (1 + t ^ 2) ^ 3 = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hm1.ne'
  have hrt_cube : Real.sqrt (1 + t ^ 2) ^ 3 = 2 ^ 3 := by
    have hmul := congrArg (· * (4 * Real.sqrt (1 + t ^ 2) ^ 3)) hcoeff0
    have hl : (1 / 4 - 2 / Real.sqrt (1 + t ^ 2) ^ 3) * (4 * Real.sqrt (1 + t ^ 2) ^ 3) =
        Real.sqrt (1 + t ^ 2) ^ 3 - 8 := by field_simp [hrt.ne']; ring
    rw [hl, zero_mul] at hmul; linarith
  have hrt_eq : Real.sqrt (1 + t ^ 2) = 2 := eq_of_cube_eq hrt.le (by norm_num) hrt_cube
  have ht_sq : t ^ 2 = 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)] at hrt_eq; linarith
  have ht_eq : t = Real.sqrt 3 :=
    ((Real.sqrt_eq_iff_eq_sq (by norm_num) ht.le).mpr ht_sq.symm).symm
  have hs_eq : s = Real.sqrt 3 / 3 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : (Real.sqrt 3 - s) ^ 2 = 1 + s ^ 2 := by
      calc (Real.sqrt 3 - s) ^ 2 = (t - s) ^ 2 := by rw [ht_eq]
        _ = Real.sqrt (1 + s ^ 2) ^ 2 := by rw [hts_eq]
        _ = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    have hmul : 2 * Real.sqrt 3 * s = 2 := by linarith [h3, hsq]
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    calc s = (2 * Real.sqrt 3 * s) * (Real.sqrt 3 / 6) := by
          field_simp [h3pos.ne']; rw [h3]; ring
      _ = 2 * (Real.sqrt 3 / 6) := by rw [hmul]
      _ = Real.sqrt 3 / 3 := by ring
  have hm12 : m 1 = m 2 := by
    rw [hm2_eq, ht_eq, hs_eq]
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [h3pos.ne']; ring
  have hm3_final : m 3 = (8 / 9) * Real.sqrt 3 * lam - (Real.sqrt 3 / 3) * m 1 := by
    rw [hm3_eq, ht_eq, hs_eq, mass3_coeff_at_sqrt_three, sqrt_one_add_sq_third_cube]; ring
  exact ⟨ht_eq, hs_eq, hm12, hm3_final⟩

/-- Complete equivalence for `ReducedSystem m s t lam s` when `0 < s < t`, `0 < m 1`, and
`0 < lam`. -/
theorem reducedSystem_self_iff {m : Fin 4 → ℝ} {s t lam : ℝ} (hs : 0 < s) (hst : s < t)
    (hm1 : 0 < m 1) (hlam : 0 < lam) :
    ReducedSystem m s t lam s ↔
      t = Real.sqrt 3 ∧ s = Real.sqrt 3 / 3 ∧ m 1 = m 2 ∧
        m 3 = (8 / 9) * Real.sqrt 3 * lam - (Real.sqrt 3 / 3) * m 1 := by
  constructor
  · exact reducedSystem_self_forces hs hst hm1 hlam
  · rintro ⟨rfl, rfl, hm12, hm3_eq⟩
    have hrt3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hts_eq : Real.sqrt 3 - Real.sqrt 3 / 3 = Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) := by
      rw [sqrt_one_add_sq_third]; ring
    have hm2_eq : m 2 = (2 * (Real.sqrt 3 / 3) / (Real.sqrt 3 - Real.sqrt 3 / 3)) * m 1 := by
      rw [← hm12]; field_simp [hrt3.ne']; ring
    have hm3_eq' : m 3 = lam * Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) ^ 3 -
        (2 * Real.sqrt 3 / Real.sqrt (1 + Real.sqrt 3 ^ 2) ^ 3) *
          (Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) ^ 3 /
            (Real.sqrt 3 - Real.sqrt 3 / 3)) * m 1 := by
      rw [hm3_eq, mass3_coeff_at_sqrt_three, sqrt_one_add_sq_third_cube]; ring
    obtain ⟨e2, e3, e4⟩ :=
      (reducedSystem_self_last_three_iff hs hst hlam).mpr ⟨hts_eq, hm3_eq', hm2_eq⟩
    rw [reducedSystem_iff]
    refine ⟨?_, e2, e3, e4⟩
    rw [← hm12, hm3_eq, sqrt_one_add_sq_three, sqrt_one_add_sq_third_cube]
    field_simp [hrt3.ne']
    have hid : 2 * Real.sqrt 3 ^ 2 * lam + 9 * Real.sqrt 3 * m 1 - 3 * Real.sqrt 3 ^ 2 * m 1 =
        2 * 3 * lam + 9 * Real.sqrt 3 * m 1 - 3 * 3 * m 1 := by rw [h3]
    linarith

end AlgebraicReduction

/-! ### Main characterization and witnesses -/

section MainTheorem

/-- Explicit central-configuration construction for `t = √3`, `s = √3 / 3`, and positive masses
with `m 0 = m 1 = m 2`, giving the unique multiplier `lam > 0` explicitly. -/
theorem theorem_1_1_with_lam {s t : ℝ} {m : Fin 4 → ℝ} (ht : t = Real.sqrt 3)
    (hs : s = Real.sqrt 3 / 3) (hm01 : m 0 = m 1) (hm12 : m 1 = m 2) (hm : ∀ i, 0 < m i) :
    let lam : ℝ := (9 / (8 * Real.sqrt 3)) * (m 3 + (Real.sqrt 3 / 3) * m 1)
    0 < lam ∧ m 3 = (8 / 9) * Real.sqrt 3 * lam - (Real.sqrt 3 / 3) * m 1 ∧
      barycenter m (symConfig s t) = symConfig s t 3 ∧
      IsCentralConfigWith m (symConfig s t) lam := by
  intro lam
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_pos : 0 < s := by rw [hs]; positivity
  have hst : s < t := by rw [hs, ht]; linarith
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have hlam_pos : 0 < lam := by
    dsimp [lam]; exact mul_pos (by positivity) (add_pos (hm 3) (mul_pos (by positivity) (hm 1)))
  have hm3_eq : m 3 = (8 / 9) * Real.sqrt 3 * lam - (Real.sqrt 3 / 3) * m 1 := by
    dsimp [lam]; field_simp [h3pos.ne']; ring
  have hred : ReducedSystem m s t lam s :=
    (reducedSystem_self_iff hs_pos hst (hm 1) hlam_pos).mpr ⟨ht, hs, hm12, hm3_eq⟩
  obtain ⟨hbar, hccw⟩ :=
    (isCentralConfigWith_and_barycenter_eq_three_iff_reduced hs_pos hst hM hlam_pos.ne').mpr
      ⟨hm01, hred⟩
  exact ⟨hlam_pos, hm3_eq, hbar, hccw⟩

/-- Combining `barycenter m (symConfig s t) = symConfig s t 3` with
`IsCentralConfigWith m (symConfig s t) lam` for `0 < s < t` and positive masses forces
`t = √3`, `s = √3 / 3`, `m 0 = m 1`, `m 1 = m 2`, and the affine relation for `m 3`. -/
theorem isCentralConfigWith_barycenter_three_forces {m : Fin 4 → ℝ} {s t lam : ℝ}
    (hs : 0 < s) (hst : s < t) (hm : ∀ i, 0 < m i)
    (hbar : barycenter m (symConfig s t) = symConfig s t 3)
    (hccw : IsCentralConfigWith m (symConfig s t) lam) :
    t = Real.sqrt 3 ∧ s = Real.sqrt 3 / 3 ∧ m 0 = m 1 ∧ m 1 = m 2 ∧
      m 3 = (8 / 9) * Real.sqrt 3 * lam - (Real.sqrt 3 / 3) * m 1 := by
  have hM : totalMass m ≠ 0 := totalMass_ne_zero (by decide) hm
  have hlam : 0 < lam := hccw.lam_pos hm (by decide)
  obtain ⟨hm01, hred⟩ :=
    (isCentralConfigWith_and_barycenter_eq_three_iff_reduced hs hst hM hlam.ne').mp ⟨hbar, hccw⟩
  obtain ⟨ht_eq, hs_eq, hm12, hm3_eq⟩ := reducedSystem_self_forces hs hst (hm 1) hlam hred
  exact ⟨ht_eq, hs_eq, hm01, hm12, hm3_eq⟩

/-- Characterization of symmetric concave central configurations with center of mass at the
interior vertex `q₃`: for `0 < s < t` and strictly positive masses `m`, `symConfig s t` is a
central configuration with barycenter `q₃` if and only if `t = √3`, `s = √3 / 3`, and
`m 0 = m 1 = m 2` (leaving `m 3 > 0` arbitrary). -/
theorem theorem_1_1 {s t : ℝ} (hs : 0 < s) (hst : s < t) {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    (barycenter m (symConfig s t) = symConfig s t 3 ∧ IsCentralConfig m (symConfig s t)) ↔
      t = Real.sqrt 3 ∧ s = Real.sqrt 3 / 3 ∧ m 0 = m 1 ∧ m 1 = m 2 := by
  constructor
  · rintro ⟨hbar, hcc⟩
    obtain ⟨lam, hccw⟩ := isCentralConfig_iff.mp hcc
    obtain ⟨ht_eq, hs_eq, hm01, hm12, _⟩ :=
      isCentralConfigWith_barycenter_three_forces hs hst hm hbar hccw
    exact ⟨ht_eq, hs_eq, hm01, hm12⟩
  · rintro ⟨ht_eq, hs_eq, hm01, hm12⟩
    obtain ⟨_, _, hbar, hccw⟩ := theorem_1_1_with_lam ht_eq hs_eq hm01 hm12 hm
    exact ⟨hbar, hccw.isCentralConfig⟩

/-- Non-vacuity witness: taking `s = √3 / 3`, `t = √3`, and `m = ![1, 1, 1, 2]` gives a valid
central configuration with center of mass at the interior vertex `q₃`. -/
theorem exists_theorem_1_1_witness :
    ∃ (s t : ℝ) (m : Fin 4 → ℝ), 0 < s ∧ s < t ∧ (∀ i, 0 < m i) ∧
      barycenter m (symConfig s t) = symConfig s t 3 ∧ IsCentralConfig m (symConfig s t) := by
  let s : ℝ := Real.sqrt 3 / 3
  let t : ℝ := Real.sqrt 3
  let m : Fin 4 → ℝ := ![1, 1, 1, 2]
  have hs : 0 < s := by dsimp [s]; positivity
  have hst : s < t := by dsimp [s, t]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  exact ⟨s, t, m, hs, hst, hm, (theorem_1_1 hs hst hm).mpr ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Sharpness: if `t ≠ √3`, then `symConfig s t` with `0 < s < t` and positive masses cannot
simultaneously be a central configuration and have center of mass at `q₃`. -/
theorem not_theorem_1_1_of_ne_sqrt_three {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≠ Real.sqrt 3) {m : Fin 4 → ℝ} (hm : ∀ i, 0 < m i) :
    ¬ (barycenter m (symConfig s t) = symConfig s t 3 ∧ IsCentralConfig m (symConfig s t)) :=
  fun h ↦ ht ((theorem_1_1 hs hst hm).mp h).1

/-- Concrete negative witness: for `s = 1`, `t = 2`, and `m = ![1, 1, 1, 1]`, the configuration
cannot simultaneously be a central configuration and have center of mass at `q₃`. -/
theorem exists_not_theorem_1_1_witness :
    ∃ (s t : ℝ) (m : Fin 4 → ℝ), 0 < s ∧ s < t ∧ (∀ i, 0 < m i) ∧
      ¬ (barycenter m (symConfig s t) = symConfig s t 3 ∧ IsCentralConfig m (symConfig s t)) := by
  let m : Fin 4 → ℝ := ![1, 1, 1, 1]
  have hm : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hne : (2 : ℝ) ≠ Real.sqrt 3 := fun h ↦ by
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  exact ⟨1, 2, m, by norm_num, by norm_num, hm,
    not_theorem_1_1_of_ne_sqrt_three (by norm_num) (by norm_num) hne hm⟩

end MainTheorem

end Papers.arxiv_1207_2372
