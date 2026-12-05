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

public import Papers.arxiv_1207_2372.Regions
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Implicit Curve Analysis and Sign Lemmas 4.1–4.3

Formalizes the geometry of the boundary curves `p₂ = 0` and `p₄ = 0`, their monotonicity,
implicit ODE, asymptotes, unique triple intersection `(√3 / 3, √3)`, and Lemmas 4.1, 4.2
(both forward inclusion and repaired full equivalence), and 4.3 from Section 4 of Deng–Zhang
(`arXiv:1207.2372v1`), under standard Lean axioms.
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

private lemma abs_lt_sqrt_one_add_sq (x : ℝ) : |x| < Real.sqrt (1 + x ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)

private lemma lt_sqrt_one_add_sq (x : ℝ) : x < Real.sqrt (1 + x ^ 2) :=
  lt_of_le_of_lt (le_abs_self x) (abs_lt_sqrt_one_add_sq x)

private lemma neg_lt_sqrt_one_add_sq (x : ℝ) : -x < Real.sqrt (1 + x ^ 2) :=
  lt_of_le_of_lt (neg_le_abs x) (abs_lt_sqrt_one_add_sq x)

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

/-! ### Curve analysis for `p₂ = 0` and `p₄ = 0` -/

noncomputable section CurveAnalysis

/-- Explicit curve parameterization `t = p2CurveT s` solving `p₂(s, t) = 0` for `0 ≤ s < √3`. -/
def p2CurveT (s : ℝ) : ℝ :=
  (4 * s + Real.sqrt 3 * (s ^ 2 + 1)) / (3 - s ^ 2)
/-- Definitional unfolding of `p2CurveT`. -/
theorem p2CurveT_def :
    p2CurveT = fun s ↦ (4 * s + Real.sqrt 3 * (s ^ 2 + 1)) / (3 - s ^ 2) := by rfl
/-- Evaluation formula for `p2CurveT`. -/
@[simp] theorem p2CurveT_apply (s : ℝ) :
    p2CurveT s = (4 * s + Real.sqrt 3 * (s ^ 2 + 1)) / (3 - s ^ 2) := by rfl

/-- Explicit inverse curve parameterization `s = p2CurveS t` solving `p₂(s, t) = 0` for
`√3 / 3 < t`. -/
def p2CurveS (t : ℝ) : ℝ :=
  (Real.sqrt 3 * t - 1) / (t + Real.sqrt 3)
/-- Definitional unfolding of `p2CurveS`. -/
theorem p2CurveS_def :
    p2CurveS = fun t ↦ (Real.sqrt 3 * t - 1) / (t + Real.sqrt 3) := by rfl
/-- Evaluation formula for `p2CurveS`. -/
@[simp] theorem p2CurveS_apply (t : ℝ) :
    p2CurveS t = (Real.sqrt 3 * t - 1) / (t + Real.sqrt 3) := by rfl

/-- Explicit curve parameterization `t = p4CurveT s` solving `p₄(s, t) = 0`. -/
def p4CurveT (s : ℝ) : ℝ :=
  s + Real.sqrt (1 + s ^ 2)
/-- Definitional unfolding of `p4CurveT`. -/
theorem p4CurveT_def :
    p4CurveT = fun s ↦ s + Real.sqrt (1 + s ^ 2) := by rfl
/-- Evaluation formula for `p4CurveT`. -/
@[simp] theorem p4CurveT_apply (s : ℝ) :
    p4CurveT s = s + Real.sqrt (1 + s ^ 2) := by rfl

/-- Simplified Möbius-transformation representation of `p2CurveT` away from `±√3`. -/
theorem p2CurveT_eq_mobius {s : ℝ} (hs1 : s ≠ Real.sqrt 3) (hs2 : s ≠ -Real.sqrt 3) :
    p2CurveT s = (1 + Real.sqrt 3 * s) / (Real.sqrt 3 - s) := by
  have hne1 : Real.sqrt 3 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hne2 : Real.sqrt 3 + s ≠ 0 := fun h ↦ hs2 (by linarith)
  have h3 : (3 : ℝ) - s ^ 2 = (Real.sqrt 3 - s) * (Real.sqrt 3 + s) := by
    nlinarith [sqrt_three_sq]
  have hnum : 4 * s + Real.sqrt 3 * (s ^ 2 + 1) =
      (1 + Real.sqrt 3 * s) * (Real.sqrt 3 + s) := by
    calc 4 * s + Real.sqrt 3 * (s ^ 2 + 1)
        = s + 3 * s + Real.sqrt 3 * s ^ 2 + Real.sqrt 3 := by ring
      _ = s + Real.sqrt 3 ^ 2 * s + Real.sqrt 3 * s ^ 2 + Real.sqrt 3 := by
        rw [sqrt_three_sq]
      _ = (1 + Real.sqrt 3 * s) * (Real.sqrt 3 + s) := by ring
  rw [p2CurveT_apply, hnum, h3, mul_div_mul_right _ _ hne2]

/-- Alternate pole-centered representation `-√3 + 4 / (√3 - s)` of `p2CurveT`. -/
theorem p2CurveT_eq_pole {s : ℝ} (hs1 : s ≠ Real.sqrt 3) (hs2 : s ≠ -Real.sqrt 3) :
    p2CurveT s = -Real.sqrt 3 + 4 / (Real.sqrt 3 - s) := by
  rw [p2CurveT_eq_mobius hs1 hs2]
  have hne : Real.sqrt 3 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hne]
  nlinarith [sqrt_three_sq]

/-- On `[0, √3)`, `p2CurveT s` lies strictly above `s`. -/
theorem lt_p2CurveT {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < Real.sqrt 3) : s < p2CurveT s := by
  have hne1 : s ≠ Real.sqrt 3 := hs3.ne
  have hne2 : s ≠ -Real.sqrt 3 := by linarith [sqrt_three_pos]
  rw [p2CurveT_eq_mobius hne1 hne2, lt_div_iff₀ (sub_pos.mpr hs3)]
  nlinarith [sqrt_three_sq]

private lemma one_add_p2CurveT_sq {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < Real.sqrt 3) :
    1 + p2CurveT s ^ 2 = (2 * Real.sqrt (1 + s ^ 2) / (Real.sqrt 3 - s)) ^ 2 := by
  have hne1 : s ≠ Real.sqrt 3 := hs3.ne
  have hne2 : s ≠ -Real.sqrt 3 := by linarith [sqrt_three_pos]
  have hd : Real.sqrt 3 - s ≠ 0 := (sub_pos.mpr hs3).ne'
  rw [p2CurveT_eq_mobius hne1 hne2]
  field_simp [hd]
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [sqrt_three_sq]

private lemma sqrt_one_add_p2CurveT_sq {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < Real.sqrt 3) :
    Real.sqrt (1 + p2CurveT s ^ 2) = 2 * Real.sqrt (1 + s ^ 2) / (Real.sqrt 3 - s) := by
  rw [one_add_p2CurveT_sq hs0 hs3, Real.sqrt_sq]
  exact div_nonneg (by positivity) (sub_pos.mpr hs3).le

/-- The curve `t = p2CurveT s` solves `p₂(s, t) = 0` for `0 ≤ s < √3`. -/
theorem p2_p2CurveT_eq_zero {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < Real.sqrt 3) :
    p2 s (p2CurveT s) = 0 := by
  have hlt := lt_p2CurveT hs0 hs3
  rw [p2_eq_zero_iff hlt, sqrt_one_add_p2CurveT_sq hs0 hs3]
  have hne1 : s ≠ Real.sqrt 3 := hs3.ne
  have hne2 : s ≠ -Real.sqrt 3 := by linarith [sqrt_three_pos]
  have hd : Real.sqrt 3 - s ≠ 0 := (sub_pos.mpr hs3).ne'
  rw [p2CurveT_eq_mobius hne1 hne2]
  have hrs : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  field_simp [hd]
  nlinarith [sqrt_three_sq, hrs]

/-- Every solution `(s, t)` of `p₂(s, t) = 0` with `0 < s < t` satisfies `s < √3`. -/
theorem lt_sqrt_three_of_p2_eq_zero {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hp2 : p2 s t = 0) : s < Real.sqrt 3 := by
  have heq := (p2_eq_zero_iff hst).mp hp2
  have ht : 0 < t := hs.trans hst
  have h1 : Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) < 2 * t := by linarith
  have h2 : t < Real.sqrt (1 + t ^ 2) := lt_sqrt_one_add_sq t
  have h3 : Real.sqrt (1 + s ^ 2) < 2 := by
    have hmul : Real.sqrt (1 + s ^ 2) * t < 2 * t := by
      have := mul_lt_mul_of_pos_left h2 (sqrt_one_add_sq_pos s)
      linarith
    exact lt_of_mul_lt_mul_right hmul ht.le
  have hsq : 1 + s ^ 2 < 4 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)] at h3
    norm_num at h3; exact h3
  have hsq3 : s ^ 2 < Real.sqrt 3 ^ 2 := by rw [sqrt_three_sq]; linarith
  nlinarith [hs, sqrt_three_pos]

/-- Complete characterization of `p₂(s, t) = 0` on `0 < s < t`: `p₂(s, t) = 0` if and only if
`s < √3` and `t = p2CurveT s`. -/
theorem p2_eq_zero_iff_eq_p2CurveT {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    p2 s t = 0 ↔ s < Real.sqrt 3 ∧ t = p2CurveT s := by
  constructor
  · intro hp2
    have hs3 : s < Real.sqrt 3 := lt_sqrt_three_of_p2_eq_zero hs hst hp2
    refine ⟨hs3, ?_⟩
    have heq := (p2_eq_zero_iff hst).mp hp2
    have hsq : (1 + s ^ 2) * (1 + t ^ 2) = 4 * (t - s) ^ 2 := by
      have h := congrArg (fun x : ℝ ↦ x ^ 2) heq
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h
      nlinarith
    have hne1 : s ≠ Real.sqrt 3 := hs3.ne
    have hne2 : s ≠ -Real.sqrt 3 := by linarith [sqrt_three_pos]
    have hneg_root : (Real.sqrt 3 * s - 1) / (Real.sqrt 3 + s) < s := by
      rw [div_lt_iff₀ (by linarith [sqrt_three_pos])]
      nlinarith [sqrt_three_sq]
    have hpos_den : 0 < t - (Real.sqrt 3 * s - 1) / (Real.sqrt 3 + s) := by linarith
    have hd1 : Real.sqrt 3 - s ≠ 0 := (sub_pos.mpr hs3).ne'
    have hd2 : Real.sqrt 3 + s ≠ 0 := by linarith [sqrt_three_pos]
    have hfac : 4 * (t - s) ^ 2 - (1 + s ^ 2) * (1 + t ^ 2) =
        (3 - s ^ 2) * (t - p2CurveT s) * (t - (Real.sqrt 3 * s - 1) / (Real.sqrt 3 + s)) := by
      rw [p2CurveT_eq_mobius hne1 hne2]
      field_simp [hd1, hd2]
      ring_nf
      rw [sqrt_three_sq]
      ring
    have hzero : (3 - s ^ 2) * (t - p2CurveT s) *
        (t - (Real.sqrt 3 * s - 1) / (Real.sqrt 3 + s)) = 0 := by
      rw [← hfac]; linarith
    have h3s : (0 : ℝ) < 3 - s ^ 2 := by
      have : s ^ 2 < 3 := by
        have := mul_self_lt_mul_self hs.le hs3
        nlinarith [sqrt_three_sq]
      linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · have ht0 : t - p2CurveT s = 0 := (mul_eq_zero.mp h1).resolve_left h3s.ne'
      linarith
    · exact absurd h2 hpos_den.ne'
  · rintro ⟨hs3, rfl⟩
    exact p2_p2CurveT_eq_zero hs.le hs3

/-- Derivative formula for `p2CurveT` on `[0, √3)`. -/
theorem hasDerivAt_p2CurveT {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < Real.sqrt 3) :
    HasDerivAt p2CurveT (4 / (Real.sqrt 3 - s) ^ 2) s := by
  have hd : Real.sqrt 3 - s ≠ 0 := (sub_pos.mpr hs3).ne'
  have hderiv : HasDerivAt (fun x ↦ -Real.sqrt 3 + 4 / (Real.sqrt 3 - x))
      (4 / (Real.sqrt 3 - s) ^ 2) s := by
    have hsub : HasDerivAt (fun x : ℝ ↦ Real.sqrt 3 - x) (-1) s :=
      (hasDerivAt_id' s).const_sub (Real.sqrt 3)
    have hinv : HasDerivAt (fun x : ℝ ↦ (Real.sqrt 3 - x)⁻¹)
        (-(-1) / (Real.sqrt 3 - s) ^ 2) s := hsub.inv hd
    have hmul : HasDerivAt (fun x : ℝ ↦ 4 * (Real.sqrt 3 - x)⁻¹)
        (4 * (-(-1) / (Real.sqrt 3 - s) ^ 2)) s := hinv.const_mul 4
    have hadd := (hasDerivAt_const s (-Real.sqrt 3)).add hmul
    convert hadd using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  refine hderiv.congr_of_eventuallyEq ?_
  have hlt : Set.Ioo (-Real.sqrt 3) (Real.sqrt 3) ∈ nhds s :=
    Ioo_mem_nhds (by linarith [sqrt_three_pos]) hs3
  filter_upwards [hlt] with x hx
  exact p2CurveT_eq_pole hx.2.ne hx.1.ne'

/-- The derivative of `p2CurveT` is strictly positive on `[0, √3)`. -/
theorem deriv_p2CurveT_pos {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < Real.sqrt 3) :
    0 < deriv p2CurveT s := by
  rw [(hasDerivAt_p2CurveT hs0 hs3).deriv]
  exact div_pos (by norm_num) (sq_pos_of_ne_zero (sub_pos.mpr hs3).ne')

/-- `p2CurveT` is strictly monotone increasing on `[0, √3)`. -/
theorem strictMonoOn_p2CurveT : StrictMonoOn p2CurveT (Set.Ico 0 (Real.sqrt 3)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.sqrt 3)) ?_ ?_
  · intro s hs
    exact (hasDerivAt_p2CurveT hs.1 hs.2).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ico] at hs
    exact deriv_p2CurveT_pos hs.1.le hs.2

/-- On `p₂(s, t) = 0` with `0 < s < t`, the implicit ODE coefficient
`2 - t * √(1 + s²) / √(1 + t²)` is strictly positive. -/
theorem p2CurveT_ode_coeff_pos {s t : ℝ} (hs : 0 < s) (hst : s < t) (hp2 : p2 s t = 0) :
    0 < 2 - t * Real.sqrt (1 + s ^ 2) / Real.sqrt (1 + t ^ 2) := by
  have hs3 : s < Real.sqrt 3 := lt_sqrt_three_of_p2_eq_zero hs hst hp2
  have hrs : Real.sqrt (1 + s ^ 2) < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    have : s ^ 2 < 3 := by
      have := mul_self_lt_mul_self hs.le hs3
      nlinarith [sqrt_three_sq]
    linarith
  have ht : 0 < t := hs.trans hst
  have hrt : t < Real.sqrt (1 + t ^ 2) := lt_sqrt_one_add_sq t
  have h1 : t * Real.sqrt (1 + s ^ 2) < 2 * Real.sqrt (1 + t ^ 2) := by
    have ha := mul_lt_mul_of_pos_left hrs ht
    have hb := mul_lt_mul_of_pos_left hrt (by norm_num : (0 : ℝ) < 2)
    linarith
  have h2 : t * Real.sqrt (1 + s ^ 2) / Real.sqrt (1 + t ^ 2) < 2 :=
    (div_lt_iff₀ (sqrt_one_add_sq_pos t)).mpr h1
  linarith

/-- Explicit verification that `t = p2CurveT s` satisfies the paper's implicit ODE along
`p₂(s, t) = 0` on `(0, √3)`. -/
theorem p2CurveT_satisfies_ode {s : ℝ} (hs : 0 < s) (hs3 : s < Real.sqrt 3) :
    let t := p2CurveT s
    (2 - t * Real.sqrt (1 + s ^ 2) / Real.sqrt (1 + t ^ 2)) * deriv p2CurveT s =
      2 + s * Real.sqrt (1 + t ^ 2) / Real.sqrt (1 + s ^ 2) := by
  intro t
  have hne1 : s ≠ Real.sqrt 3 := hs3.ne
  have hne2 : s ≠ -Real.sqrt 3 := by linarith [sqrt_three_pos]
  have hd : Real.sqrt 3 - s ≠ 0 := (sub_pos.mpr hs3).ne'
  have hrs_ne : Real.sqrt (1 + s ^ 2) ≠ 0 := sqrt_one_add_sq_ne_zero s
  have hrt : Real.sqrt (1 + t ^ 2) = 2 * Real.sqrt (1 + s ^ 2) / (Real.sqrt 3 - s) :=
    sqrt_one_add_p2CurveT_sq hs.le hs3
  have hderiv : deriv p2CurveT s = 4 / (Real.sqrt 3 - s) ^ 2 :=
    (hasDerivAt_p2CurveT hs.le hs3).deriv
  have ht_eq : t = (1 + Real.sqrt 3 * s) / (Real.sqrt 3 - s) := p2CurveT_eq_mobius hne1 hne2
  rw [hderiv, hrt, ht_eq]
  field_simp [hd, hrs_ne]
  nlinarith [sqrt_three_sq]

/-- Value of `p2CurveT` at `√3 / 3`. -/
theorem p2CurveT_sqrt_three_div_three : p2CurveT (Real.sqrt 3 / 3) = Real.sqrt 3 := by
  have hne1 : Real.sqrt 3 / 3 ≠ Real.sqrt 3 := by linarith [sqrt_three_pos]
  have hne2 : Real.sqrt 3 / 3 ≠ -Real.sqrt 3 := by linarith [sqrt_three_pos]
  rw [p2CurveT_eq_mobius hne1 hne2]
  have hd : Real.sqrt 3 - Real.sqrt 3 / 3 ≠ 0 := by linarith [sqrt_three_pos]
  field_simp [hd]
  nlinarith [sqrt_three_sq]

/-- Inversion identity `p2CurveS (p2CurveT s) = s` for `0 ≤ s < √3`. -/
theorem p2CurveS_p2CurveT {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s < Real.sqrt 3) :
    p2CurveS (p2CurveT s) = s := by
  have hne1 : s ≠ Real.sqrt 3 := hs3.ne
  have hne2 : s ≠ -Real.sqrt 3 := by linarith [sqrt_three_pos]
  have hd : Real.sqrt 3 - s ≠ 0 := (sub_pos.mpr hs3).ne'
  have hden : p2CurveT s + Real.sqrt 3 ≠ 0 := by
    have := lt_p2CurveT hs0 hs3
    linarith [sqrt_three_pos]
  rw [p2CurveT_eq_mobius hne1 hne2] at hden
  rw [p2CurveS_apply, p2CurveT_eq_mobius hne1 hne2]
  field_simp [hd, hden]
  nlinarith [sqrt_three_sq]

/-- Along any net where `0 < s < t`, `p₂(s, t) = 0`, and `t → +∞`, we have `s → √3`. -/
theorem tendsto_fst_nhds_sqrt_three_of_p2_eq_zero {α : Type*} {F : Filter α} {s t : α → ℝ}
    (hp2 : ∀ᶠ a in F, 0 < s a ∧ s a < t a ∧ p2 (s a) (t a) = 0)
    (ht : Filter.Tendsto t F Filter.atTop) :
    Filter.Tendsto s F (nhds (Real.sqrt 3)) := by
  have hlimS : Filter.Tendsto (fun a ↦ p2CurveS (t a)) F (nhds (Real.sqrt 3)) := by
    have hinv : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt 3 - 4 / (x + Real.sqrt 3))
        Filter.atTop (nhds (Real.sqrt 3 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hadd : Filter.Tendsto (fun x : ℝ ↦ x + Real.sqrt 3) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (Real.sqrt 3) Filter.tendsto_id
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hadd)
    rw [sub_zero] at hinv
    have hcomp := hinv.comp ht
    refine hcomp.congr' ?_
    filter_upwards [ht (Filter.Ioi_mem_atTop 0)] with a ha
    have hne : t a + Real.sqrt 3 ≠ 0 := by linarith [sqrt_three_pos, Set.mem_Ioi.mp ha]
    dsimp only [Function.comp_apply]
    rw [p2CurveS_apply]
    field_simp [hne]
    nlinarith [sqrt_three_sq]
  refine hlimS.congr' ?_
  filter_upwards [hp2] with a ⟨hs, hst, ha2⟩
  rcases (p2_eq_zero_iff_eq_p2CurveT hs hst).mp ha2 with ⟨hs3, ht_eq⟩
  rw [ht_eq]
  exact p2CurveS_p2CurveT hs.le hs3

/-- As `s → √3⁻`, the curve `p2CurveT s → +∞`. -/
theorem tendsto_p2CurveT_nhdsWithin_Iio :
    Filter.Tendsto p2CurveT (nhdsWithin (Real.sqrt 3) (Set.Iio (Real.sqrt 3))) Filter.atTop := by
  have hlim : Filter.Tendsto (fun s : ℝ ↦ -Real.sqrt 3 + 4 / (Real.sqrt 3 - s))
      (nhdsWithin (Real.sqrt 3) (Set.Iio (Real.sqrt 3))) Filter.atTop := by
    have hsub : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt 3 - s)
        (nhdsWithin (Real.sqrt 3) (Set.Iio (Real.sqrt 3))) (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun s : ℝ ↦ Real.sqrt 3 - s) := continuous_const.sub continuous_id
        have hct : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt 3 - s)
            (nhdsWithin (Real.sqrt 3) (Set.Iio (Real.sqrt 3)))
            (nhds (Real.sqrt 3 - Real.sqrt 3)) :=
          hc.continuousAt.continuousWithinAt
        rwa [sub_self] at hct
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.mpr hs
    have hinv : Filter.Tendsto (fun s : ℝ ↦ 4 * (Real.sqrt 3 - s)⁻¹)
        (nhdsWithin (Real.sqrt 3) (Set.Iio (Real.sqrt 3))) Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hsub)
    simpa [div_eq_mul_inv] using
      Filter.tendsto_atTop_add_const_left _ (-Real.sqrt 3) hinv
  refine hlim.congr' ?_
  have hIoo : Set.Ioo (-Real.sqrt 3) (Real.sqrt 3 + 1) ∈ nhds (Real.sqrt 3) :=
    Ioo_mem_nhds (by linarith [sqrt_three_pos]) (by linarith)
  have hmem : Set.Iio (Real.sqrt 3) ∩ Set.Ioo (-Real.sqrt 3) (Real.sqrt 3 + 1) ∈
      nhdsWithin (Real.sqrt 3) (Set.Iio (Real.sqrt 3)) :=
    inter_mem_nhdsWithin _ hIoo
  filter_upwards [hmem] with s ⟨hs_hi, hs_lo, _⟩
  exact (p2CurveT_eq_pole hs_hi.ne hs_lo.ne').symm

/-- Zero characterization for `p₄` via `p4CurveT`. -/
theorem p4_eq_zero_iff_eq_p4CurveT (s t : ℝ) : p4 s t = 0 ↔ t = p4CurveT s := by
  rw [p4_eq_zero_iff, p4CurveT_apply]

/-- Derivative formula for `p4CurveT`. -/
theorem hasDerivAt_p4CurveT (s : ℝ) :
    HasDerivAt p4CurveT (1 + s / Real.sqrt (1 + s ^ 2)) s := by
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
    have h1 := hasDerivAt_const s (1 : ℝ)
    have h2 := hasDerivAt_pow 2 s
    convert h1.add h2 using 1
    ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2))
      ((1 / (2 * Real.sqrt (1 + s ^ 2))) * (2 * s)) s :=
    (Real.hasDerivAt_sqrt (by positivity)).comp s hsq
  have hsum := (hasDerivAt_id' s).add hsqrt
  rw [p4CurveT_def]
  convert hsum using 1
  have hrs : Real.sqrt (1 + s ^ 2) ≠ 0 := sqrt_one_add_sq_ne_zero s
  field_simp [hrs]

/-- The derivative of `p4CurveT` is everywhere strictly positive. -/
theorem deriv_p4CurveT_pos (s : ℝ) : 0 < deriv p4CurveT s := by
  rw [(hasDerivAt_p4CurveT s).deriv]
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := sqrt_one_add_sq_pos s
  rw [one_add_div hrs.ne', div_pos_iff_of_pos_right hrs]
  linarith [neg_lt_sqrt_one_add_sq s]

/-- `p4CurveT` is strictly monotone increasing on all of `ℝ`. -/
theorem strictMono_p4CurveT : StrictMono p4CurveT :=
  strictMono_of_deriv_pos deriv_p4CurveT_pos

/-- Value of `p4CurveT` at `√3 / 3`. -/
theorem p4CurveT_sqrt_three_div_three : p4CurveT (Real.sqrt 3 / 3) = Real.sqrt 3 := by
  rw [p4CurveT_apply, sqrt_one_add_sq_at_sqrt_three_div_three]; ring

/-- Unique triple intersection of `p₁ = 0`, `p₂ = 0`, and `p₄ = 0` in `0 < s < t` occurs at
`(√3 / 3, √3)`. -/
theorem triple_intersection_unique {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (p1 t = 0 ∧ p2 s t = 0 ∧ p4 s t = 0) ↔ s = Real.sqrt 3 / 3 ∧ t = Real.sqrt 3 := by
  constructor
  · rintro ⟨hp1, _, hp4⟩
    have ht3 : t = Real.sqrt 3 := (p1_eq_zero_iff (hs.trans hst)).mp hp1
    rw [ht3, p4_eq_zero_iff_eq_p4CurveT] at hp4
    have hinj : p4CurveT s = p4CurveT (Real.sqrt 3 / 3) := by
      rw [← hp4, p4CurveT_sqrt_three_div_three]
    exact ⟨strictMono_p4CurveT.injective hinj, ht3⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨(p1_eq_zero_iff sqrt_three_pos).mpr rfl, ?_, ?_⟩
    · simpa only [p2CurveT_sqrt_three_div_three] using
        p2_p2CurveT_eq_zero (s := Real.sqrt 3 / 3) (by positivity) (by linarith [sqrt_three_pos])
    · rw [p4_eq_zero_iff_eq_p4CurveT, p4CurveT_sqrt_three_div_three]

end CurveAnalysis

/-! ### Lemmas 4.1, 4.2, and 4.3 -/

section SignLemmas

/-- **Lemma 4.1**: For `0 < s < t` and `0 < lam`, `mass4Formula lam s t > 0` if and only if
`(s, t) ∈ regionA ∪ regionB`. -/
theorem lemma_4_1 {lam s t : ℝ} (hs : 0 < s) (hst : s < t) (hlam : 0 < lam) :
    0 < mass4Formula lam s t ↔ (s, t) ∈ regionA ∪ regionB := by
  have hpref : 0 < lam * (t - cyFormula s t) / (t - s) :=
    div_pos (mul_pos hlam (sub_cyFormula_pos hs hst)) (sub_pos.mpr hst)
  rw [mass4Formula_apply, mul_pos_iff_of_pos_left hpref, div_pos_iff]
  have ht : 0 < t := hs.trans hst
  rw [p1_pos_iff ht, p1_neg_iff ht]
  constructor
  · rintro (⟨ht3, hp2⟩ | ⟨ht3, hp2⟩)
    · exact Or.inl ((mem_regionA_iff).mpr ⟨hs, hst, ht3, hp2⟩)
    · exact Or.inr ((mem_regionB_iff).mpr ⟨hs, hst, ht3, hp2⟩)
  · rintro (hA | hB)
    · rcases mem_regionA_iff.mp hA with ⟨_, _, ht3, hp2⟩
      exact Or.inl ⟨ht3, hp2⟩
    · rcases mem_regionB_iff.mp hB with ⟨_, _, ht3, hp2⟩
      exact Or.inr ⟨ht3, hp2⟩

private lemma mass3Formula_pos_iff {lam s t : ℝ} (hs : 0 < s) (hst : s < t) (hlam : 0 < lam) :
    0 < mass3Formula lam s t ↔ 0 < (p3 s * p4 s t) / p2 s t := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := sqrt_one_add_sq_pos s
  have hrt : 0 < Real.sqrt (1 + t ^ 2) := sqrt_one_add_sq_pos t
  have hp5 : 0 < p5 s t := p5_pos hs hst
  have hpref : 0 < lam * s * Real.sqrt (1 + t ^ 2) ^ 3 /
      (Real.sqrt (1 + s ^ 2) ^ 6 * (t - s) ^ 3) := by positivity
  rw [mass3Formula_apply, mul_pos_iff_of_pos_left hpref]
  have heq : (p3 s * p4 s t) / (p5 s t * p2 s t) = ((p3 s * p4 s t) / p2 s t) / p5 s t := by
    ring
  rw [heq, div_pos_iff_of_pos_right hp5]

private lemma mass1Formula_pos_iff {lam s t : ℝ} (hs : 0 < s) (hst : s < t) (hlam : 0 < lam) :
    0 < mass1Formula lam s t ↔ p4 s t / p2 s t < 0 := by
  have hts : 0 < t - s := sub_pos.mpr hst
  have hrs : 0 < Real.sqrt (1 + s ^ 2) := sqrt_one_add_sq_pos s
  have hrt : 0 < Real.sqrt (1 + t ^ 2) := sqrt_one_add_sq_pos t
  have ht : 0 < t := hs.trans hst
  have hcy : 0 < t - cyFormula s t := sub_cyFormula_pos hs hst
  have hpref : 0 < lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
      (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) := by positivity
  rw [mass1Formula_eq_neg_p4]
  have heq : -lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
      (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3)) * (p4 s t / p2 s t) =
      (lam * (2 ^ 3 * Real.sqrt (1 + t ^ 2) ^ 3 * (t - cyFormula s t) /
        (2 * t * Real.sqrt (1 + s ^ 2) ^ 3 * (t - s) ^ 3))) * (-(p4 s t / p2 s t)) := by ring
  rw [heq, mul_pos_iff_of_pos_left hpref, neg_pos]

/-- Forward inclusion for Lemma 4.2: on `regionC ∪ regionD`, both `mass4Formula` and
`mass3Formula` are strictly positive. -/
theorem lemma_4_2_of_mem {lam s t : ℝ} (hlam : 0 < lam) (hmem : (s, t) ∈ regionC ∪ regionD) :
    0 < mass4Formula lam s t ∧ 0 < mass3Formula lam s t := by
  rcases hmem with hC | hD
  · have hA : (s, t) ∈ regionA := regionC_subset_regionA hC
    rcases mem_regionC_iff.mp hC with ⟨hs, hst, _, hp4⟩
    have hp2 : 0 < p2 s t := p2_pos_of_mem_regionC hC
    have hp3 : p3 s < 0 := p3_neg_of_mem_regionC hC
    refine ⟨(lemma_4_1 hs hst hlam).mpr (Or.inl hA), ?_⟩
    rw [mass3Formula_pos_iff hs hst hlam, div_pos_iff_of_pos_right hp2]
    exact mul_pos_of_neg_of_neg hp3 hp4
  · have hB : (s, t) ∈ regionB := regionD_subset_regionB hD
    rcases mem_regionD_iff.mp hD with ⟨hs, hst, _, hp3, hp4⟩
    have hp2 : p2 s t < 0 := p2_neg_of_mem_regionD hD
    refine ⟨(lemma_4_1 hs hst hlam).mpr (Or.inr hB), ?_⟩
    rw [mass3Formula_pos_iff hs hst hlam]
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hp3 hp4) hp2

/-- Repaired **Lemma 4.2**: for `0 < s < t` and `0 < lam`, `mass4Formula lam s t > 0` and
`mass3Formula lam s t > 0` hold simultaneously if and only if `(s, t) ∈ regionC ∪ regionD ∪ regionE`
(note that `regionE` was omitted in the paper's statement of Lemma 4.2). -/
theorem lemma_4_2_iff {lam s t : ℝ} (hs : 0 < s) (hst : s < t) (hlam : 0 < lam) :
    0 < mass4Formula lam s t ∧ 0 < mass3Formula lam s t ↔
      (s, t) ∈ regionC ∪ regionD ∪ regionE := by
  constructor
  · rintro ⟨hm4, hm3⟩
    have hm3' := (mass3Formula_pos_iff hs hst hlam).mp hm3
    rcases (lemma_4_1 hs hst hlam).mp hm4 with hA | hB
    · rcases mem_regionA_iff.mp hA with ⟨_, _, ht3, hp2⟩
      have hp3 : p3 s < 0 := (p3_neg_iff hs).mpr (hst.trans ht3)
      have hmul : 0 < p3 s * p4 s t := (div_pos_iff_of_pos_right hp2).mp hm3'
      have hp4 : p4 s t < 0 := neg_of_mul_pos_right hmul hp3.le
      exact Or.inl (Or.inl ((mem_regionC_iff).mpr ⟨hs, hst, ht3, hp4⟩))
    · rcases mem_regionB_iff.mp hB with ⟨_, _, ht3, hp2⟩
      have hmul : p3 s * p4 s t < 0 := by
        rcases div_pos_iff.mp hm3' with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h hp2.not_gt
        · exact h
      rcases mul_neg_iff.mp hmul with ⟨hp3, hp4⟩ | ⟨hp3, hp4⟩
      · exact Or.inr ((mem_regionE_iff).mpr ⟨hs, hst, ht3, hp3, hp4⟩)
      · exact Or.inl (Or.inr ((mem_regionD_iff).mpr ⟨hs, hst, ht3, hp3, hp4⟩))
  · rintro ((hC | hD) | hE)
    · exact lemma_4_2_of_mem hlam (Or.inl hC)
    · exact lemma_4_2_of_mem hlam (Or.inr hD)
    · have hB : (s, t) ∈ regionB := regionE_subset_regionB hE
      rcases mem_regionE_iff.mp hE with ⟨hs', hst', _, hp3, hp4⟩
      have hp2 : p2 s t < 0 := p2_neg_of_mem_regionE hE
      refine ⟨(lemma_4_1 hs' hst' hlam).mpr (Or.inr hB), ?_⟩
      rw [mass3Formula_pos_iff hs' hst' hlam]
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hp3 hp4) hp2

/-- **Lemma 4.3**: For `0 < s < t` and `0 < lam`, all four masses given by `mass1Formula`,
`mass3Formula`, and `mass4Formula` are strictly positive if and only if
`(s, t) ∈ regionC ∪ regionD`. -/
theorem lemma_4_3 {lam s t : ℝ} (hs : 0 < s) (hst : s < t) (hlam : 0 < lam) :
    0 < mass1Formula lam s t ∧ 0 < mass3Formula lam s t ∧ 0 < mass4Formula lam s t ↔
      (s, t) ∈ regionC ∪ regionD := by
  constructor
  · rintro ⟨hm1, hm3, hm4⟩
    have hm1' : p4 s t / p2 s t < 0 := (mass1Formula_pos_iff hs hst hlam).mp hm1
    rcases (lemma_4_2_iff hs hst hlam).mp ⟨hm4, hm3⟩ with (hC | hD) | hE
    · exact Or.inl hC
    · exact Or.inr hD
    · exfalso
      have hp2 : p2 s t < 0 := p2_neg_of_mem_regionE hE
      have hp4 : p4 s t < 0 := (mem_regionE_iff.mp hE).2.2.2.2
      exact absurd (div_pos_of_neg_of_neg hp4 hp2) hm1'.not_gt
  · intro hCD
    have ⟨hm4, hm3⟩ := lemma_4_2_of_mem hlam hCD
    refine ⟨(mass1Formula_pos_iff hs hst hlam).mpr ?_, hm3, hm4⟩
    rcases hCD with hC | hD
    · exact div_neg_of_neg_of_pos (mem_regionC_iff.mp hC).2.2.2 (p2_pos_of_mem_regionC hC)
    · exact div_neg_of_pos_of_neg (mem_regionD_iff.mp hD).2.2.2.2 (p2_neg_of_mem_regionD hD)

end SignLemmas

end Papers.arxiv_1207_2372
