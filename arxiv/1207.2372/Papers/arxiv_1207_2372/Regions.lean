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
public import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Positivity Regions in the `(s, t)`-Plane for Symmetric Concave Configurations

Defines the Section 4 open regions `regionA`, `regionB`, `regionC`, `regionD` (and the
supplementary region `regionE` omitted in the paper's Lemma 4.2) from Deng–Zhang
(`arXiv:1207.2372v1`), together with explicit boundary characterizations, sign properties,
inclusions, openness, boundedness, nonemptiness witnesses, and disjointness, under standard
Lean axioms.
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

/-! ### Section 4 regions `A`, `B`, `C`, `D` (and supplementary `E`) -/

section Regions

/-- Open region `A` in the `(s, t)`-plane where `0 < s < t < √3` and `p₂(s, t) > 0`. -/
def regionA : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < Real.sqrt 3 ∧ 0 < p2 p.1 p.2 }
/-- Definitional unfolding of `regionA`. -/
theorem regionA_def :
    regionA = { p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < Real.sqrt 3 ∧ 0 < p2 p.1 p.2 } := by
  rfl
/-- Membership characterization for `regionA`. -/
@[simp] theorem mem_regionA_iff {p : ℝ × ℝ} :
    p ∈ regionA ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < Real.sqrt 3 ∧ 0 < p2 p.1 p.2 := by
  rfl

/-- Open region `B` in the `(s, t)`-plane where `0 < s < t`, `√3 < t`, and `p₂(s, t) < 0`. -/
def regionB : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ p2 p.1 p.2 < 0 }
/-- Definitional unfolding of `regionB`. -/
theorem regionB_def :
    regionB = { p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ p2 p.1 p.2 < 0 } := by
  rfl
/-- Membership characterization for `regionB`. -/
@[simp] theorem mem_regionB_iff {p : ℝ × ℝ} :
    p ∈ regionB ↔ 0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ p2 p.1 p.2 < 0 := by
  rfl

/-- Open region `C` in the `(s, t)`-plane where `0 < s < t < √3` and `p₄(s, t) < 0`. -/
def regionC : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < Real.sqrt 3 ∧ p4 p.1 p.2 < 0 }
/-- Definitional unfolding of `regionC`. -/
theorem regionC_def :
    regionC = { p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < Real.sqrt 3 ∧ p4 p.1 p.2 < 0 } := by
  rfl
/-- Membership characterization for `regionC`. -/
@[simp] theorem mem_regionC_iff {p : ℝ × ℝ} :
    p ∈ regionC ↔ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < Real.sqrt 3 ∧ p4 p.1 p.2 < 0 := by
  rfl

/-- Open region `D` in the `(s, t)`-plane where `0 < s < t`, `√3 < t`, `p₃(s) < 0`, and
`0 < p₄(s, t)`. -/
def regionD : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ p3 p.1 < 0 ∧ 0 < p4 p.1 p.2 }
/-- Definitional unfolding of `regionD`. -/
theorem regionD_def :
    regionD =
      { p : ℝ × ℝ |
        0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ p3 p.1 < 0 ∧ 0 < p4 p.1 p.2 } := by
  rfl
/-- Membership characterization for `regionD`. -/
@[simp] theorem mem_regionD_iff {p : ℝ × ℝ} :
    p ∈ regionD ↔
      0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ p3 p.1 < 0 ∧ 0 < p4 p.1 p.2 := by
  rfl

/-- Supplementary open region `E` in the `(s, t)`-plane where `0 < s < t`, `√3 < t`, `0 < p₃(s)`,
and `p₄(s, t) < 0` (where `m₄ > 0` and `m₃ > 0`, while `m₁ = m₂ < 0`). -/
def regionE : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ 0 < p3 p.1 ∧ p4 p.1 p.2 < 0 }
/-- Definitional unfolding of `regionE`. -/
theorem regionE_def :
    regionE =
      { p : ℝ × ℝ |
        0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ 0 < p3 p.1 ∧ p4 p.1 p.2 < 0 } := by
  rfl
/-- Membership characterization for `regionE`. -/
@[simp] theorem mem_regionE_iff {p : ℝ × ℝ} :
    p ∈ regionE ↔
      0 < p.1 ∧ p.1 < p.2 ∧ Real.sqrt 3 < p.2 ∧ 0 < p3 p.1 ∧ p4 p.1 p.2 < 0 := by
  rfl

/-- Explicit boundary characterization of `regionC`. -/
theorem mem_regionC_iff_explicit {s t : ℝ} :
    (s, t) ∈ regionC ↔ 0 < s ∧ s + Real.sqrt (1 + s ^ 2) < t ∧ t < Real.sqrt 3 := by
  rw [mem_regionC_iff, p4_neg_iff]
  constructor
  · rintro ⟨hs, _, ht, hp4⟩; exact ⟨hs, hp4, ht⟩
  · rintro ⟨hs, hst, ht⟩
    exact ⟨hs, by linarith [sqrt_one_add_sq_pos s], ht, hst⟩

/-- Explicit boundary characterization of `regionD`. -/
theorem mem_regionD_iff_explicit {s t : ℝ} :
    (s, t) ∈ regionD ↔
      0 < s ∧ s < t ∧ Real.sqrt 3 < t ∧ s < Real.sqrt 3 ∧ t < s + Real.sqrt (1 + s ^ 2) := by
  rw [mem_regionD_iff]
  constructor
  · rintro ⟨hs, hst, ht, hp3, hp4⟩
    exact ⟨hs, hst, ht, (p3_neg_iff hs).mp hp3, (p4_pos_iff s t).mp hp4⟩
  · rintro ⟨hs, hst, ht, hs3, htp4⟩
    exact ⟨hs, hst, ht, (p3_neg_iff hs).mpr hs3, (p4_pos_iff s t).mpr htp4⟩

/-- Explicit boundary characterization of `regionE`. -/
theorem mem_regionE_iff_explicit {s t : ℝ} :
    (s, t) ∈ regionE ↔ Real.sqrt 3 < s ∧ s + Real.sqrt (1 + s ^ 2) < t := by
  rw [mem_regionE_iff, p4_neg_iff]
  constructor
  · rintro ⟨hs, _, _, hp3, hp4⟩
    exact ⟨(p3_pos_iff hs).mp hp3, hp4⟩
  · rintro ⟨hs3, hp4⟩
    have hs : 0 < s := sqrt_three_pos.trans hs3
    have hst : s < t := by linarith [sqrt_one_add_sq_pos s]
    exact ⟨hs, hst, hs3.trans hst, (p3_pos_iff hs).mpr hs3, hp4⟩

/-- On `regionC`, we have `p₂(s, t) > 0`. -/
theorem p2_pos_of_mem_regionC {s t : ℝ} (hC : (s, t) ∈ regionC) : 0 < p2 s t := by
  rcases mem_regionC_iff_explicit.mp hC with ⟨hs, hst, ht3⟩
  have hts : s < t := by linarith [sqrt_one_add_sq_pos s]
  have ht0 : 0 < t := hs.trans hts
  have hrt : Real.sqrt (1 + t ^ 2) < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    have : t ^ 2 < 3 := by
      have := mul_self_lt_mul_self ht0.le ht3
      nlinarith [sqrt_three_sq]
    linarith
  have hrs : Real.sqrt (1 + s ^ 2) < t - s := by linarith
  have hmul : Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) < 2 * (t - s) := by
    have h1 := mul_lt_mul_of_pos_right hrs (sqrt_one_add_sq_pos t)
    have h2 := mul_lt_mul_of_pos_left hrt (sub_pos.mpr hts)
    linarith
  exact (p2_pos_iff hts).mpr hmul

/-- On `regionC`, we have `p₃(s) < 0`. -/
theorem p3_neg_of_mem_regionC {s t : ℝ} (hC : (s, t) ∈ regionC) : p3 s < 0 := by
  rcases mem_regionC_iff.mp hC with ⟨hs, hst, ht3, _⟩
  exact (p3_neg_iff hs).mpr (hst.trans ht3)

/-- On `regionC`, the interior parameter satisfies `s < √3 / 3`. -/
theorem lt_sqrt_three_div_three_of_mem_regionC {s t : ℝ} (hC : (s, t) ∈ regionC) :
    s < Real.sqrt 3 / 3 := by
  rcases mem_regionC_iff_explicit.mp hC with ⟨hs, hst, ht3⟩
  have hlt : Real.sqrt (1 + s ^ 2) < Real.sqrt 3 - s := by linarith
  have hsq : 1 + s ^ 2 < (Real.sqrt 3 - s) ^ 2 := by
    have h := mul_self_lt_mul_self (sqrt_one_add_sq_pos s).le hlt
    have hself : Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) = 1 + s ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    nlinarith
  have h2s : 2 * Real.sqrt 3 * s < 2 := by nlinarith [sqrt_three_sq]
  have h3 : 3 * s < Real.sqrt 3 := by nlinarith [sqrt_three_sq, sqrt_three_pos]
  linarith

/-- Region `C` is a subset of region `A`. -/
theorem regionC_subset_regionA : regionC ⊆ regionA := by
  rintro ⟨s, t⟩ hC
  have hp2 := p2_pos_of_mem_regionC hC
  rcases mem_regionC_iff.mp hC with ⟨hs, hst, ht3, _⟩
  exact (mem_regionA_iff).mpr ⟨hs, hst, ht3, hp2⟩

/-- On `regionD`, we have `p₂(s, t) < 0`. -/
theorem p2_neg_of_mem_regionD {s t : ℝ} (hD : (s, t) ∈ regionD) : p2 s t < 0 := by
  rcases mem_regionD_iff_explicit.mp hD with ⟨_, hst, ht3, _, htp4⟩
  have hrt : 2 < Real.sqrt (1 + t ^ 2) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : 3 < t ^ 2 := by
      have := mul_self_lt_mul_self sqrt_three_pos.le ht3
      nlinarith [sqrt_three_sq]
    linarith
  have hts : t - s < Real.sqrt (1 + s ^ 2) := by linarith
  have hmul : 2 * (t - s) < Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) := by
    have h1 := mul_lt_mul_of_pos_left hrt (sub_pos.mpr hst)
    have h2 := mul_lt_mul_of_pos_right hts (sqrt_one_add_sq_pos t)
    linarith
  exact (p2_neg_iff hst).mpr hmul

/-- On `regionD`, the interior parameter satisfies `√3 / 3 < s`. -/
theorem sqrt_three_div_three_lt_of_mem_regionD {s t : ℝ} (hD : (s, t) ∈ regionD) :
    Real.sqrt 3 / 3 < s := by
  rcases mem_regionD_iff_explicit.mp hD with ⟨hs, _, ht3, _, htp4⟩
  by_contra hle
  push Not at hle
  have h1 : Real.sqrt (1 + s ^ 2) ≤ Real.sqrt (1 + (Real.sqrt 3 / 3) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : s + Real.sqrt (1 + s ^ 2) ≤ Real.sqrt 3 := by
    rw [sqrt_one_add_sq_at_sqrt_three_div_three] at h1
    linarith
  linarith

/-- Region `D` is a subset of region `B`. -/
theorem regionD_subset_regionB : regionD ⊆ regionB := by
  rintro ⟨s, t⟩ hD
  have hp2 := p2_neg_of_mem_regionD hD
  rcases mem_regionD_iff.mp hD with ⟨hs, hst, ht3, _, _⟩
  exact (mem_regionB_iff).mpr ⟨hs, hst, ht3, hp2⟩

/-- On `regionE`, we have `p₂(s, t) < 0`. -/
theorem p2_neg_of_mem_regionE {s t : ℝ} (hE : (s, t) ∈ regionE) : p2 s t < 0 := by
  rcases mem_regionE_iff_explicit.mp hE with ⟨hs3, hp4⟩
  have hs : 0 < s := sqrt_three_pos.trans hs3
  have hst : s < t := by linarith [sqrt_one_add_sq_pos s]
  have hrs : 2 < Real.sqrt (1 + s ^ 2) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : 3 < s ^ 2 := by
      have := mul_self_lt_mul_self sqrt_three_pos.le hs3
      nlinarith [sqrt_three_sq]
    linarith
  have hts_lt : t - s < Real.sqrt (1 + t ^ 2) := by
    have hpos : 0 < t - s := sub_pos.mpr hst
    rw [← Real.sqrt_sq hpos.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hmul : 2 * (t - s) < Real.sqrt (1 + s ^ 2) * Real.sqrt (1 + t ^ 2) := by
    have h1 := mul_lt_mul_of_pos_right hrs (sub_pos.mpr hst)
    have h2 := mul_lt_mul_of_pos_left hts_lt (sqrt_one_add_sq_pos s)
    linarith
  exact (p2_neg_iff hst).mpr hmul

/-- Region `E` is a subset of region `B`. -/
theorem regionE_subset_regionB : regionE ⊆ regionB := by
  rintro ⟨s, t⟩ hE
  have hp2 := p2_neg_of_mem_regionE hE
  rcases mem_regionE_iff.mp hE with ⟨hs, hst, ht3, _, _⟩
  exact (mem_regionB_iff).mpr ⟨hs, hst, ht3, hp2⟩

private lemma continuousAt_p2 {s t : ℝ} (hst : s < t) :
    ContinuousAt (fun p : ℝ × ℝ ↦ p2 p.1 p.2) (s, t) := by
  simp_rw [p2_apply]
  have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ (2 / Real.sqrt (1 + p.1 ^ 2)) ^ 3) (s, t) := by
    refine ContinuousAt.pow ?_ 3
    refine ContinuousAt.div continuousAt_const ?_ (sqrt_one_add_sq_ne_zero s)
    exact Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.add (continuousAt_fst.pow 2))
  have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ (Real.sqrt (1 + p.2 ^ 2) / (p.2 - p.1)) ^ 3) (s, t) := by
    refine ContinuousAt.pow ?_ 3
    refine ContinuousAt.div ?_ (continuousAt_snd.sub continuousAt_fst) (sub_pos.mpr hst).ne'
    exact Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.add (continuousAt_snd.pow 2))
  exact h1.sub h2

private lemma continuous_p3_fst : Continuous (fun p : ℝ × ℝ ↦ p3 p.1) := by
  simp_rw [p3_apply]
  exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.pow 2))).pow 3).sub
    continuous_const

private lemma continuous_p4 : Continuous (fun p : ℝ × ℝ ↦ p4 p.1 p.2) := by
  simp_rw [p4_apply]
  exact ((Real.continuous_sqrt.comp (continuous_const.add (continuous_fst.pow 2))).pow 3).sub
    ((continuous_snd.sub continuous_fst).pow 3)

/-- `regionA` is open in `ℝ × ℝ`. -/
theorem isOpen_regionA : IsOpen regionA := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s, t⟩ hA
  rcases mem_regionA_iff.mp hA with ⟨hs, hst, ht3, hp2⟩
  have h1 : { p : ℝ × ℝ | 0 < p.1 } ∈ nhds (s, t) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hs
  have h2 : { p : ℝ × ℝ | p.1 < p.2 } ∈ nhds (s, t) :=
    (isOpen_lt continuous_fst continuous_snd).mem_nhds hst
  have h3 : { p : ℝ × ℝ | p.2 < Real.sqrt 3 } ∈ nhds (s, t) :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds ht3
  have h4 : { p : ℝ × ℝ | 0 < p2 p.1 p.2 } ∈ nhds (s, t) :=
    (continuousAt_p2 hst).preimage_mem_nhds (Ioi_mem_nhds hp2)
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4)))
    (fun p hp ↦ (mem_regionA_iff).mpr ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩)

/-- `regionB` is open in `ℝ × ℝ`. -/
theorem isOpen_regionB : IsOpen regionB := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨s, t⟩ hB
  rcases mem_regionB_iff.mp hB with ⟨hs, hst, ht3, hp2⟩
  have h1 : { p : ℝ × ℝ | 0 < p.1 } ∈ nhds (s, t) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hs
  have h2 : { p : ℝ × ℝ | p.1 < p.2 } ∈ nhds (s, t) :=
    (isOpen_lt continuous_fst continuous_snd).mem_nhds hst
  have h3 : { p : ℝ × ℝ | Real.sqrt 3 < p.2 } ∈ nhds (s, t) :=
    (isOpen_lt continuous_const continuous_snd).mem_nhds ht3
  have h4 : { p : ℝ × ℝ | p2 p.1 p.2 < 0 } ∈ nhds (s, t) :=
    (continuousAt_p2 hst).preimage_mem_nhds (Iio_mem_nhds hp2)
  exact Filter.mem_of_superset (Filter.inter_mem h1 (Filter.inter_mem h2 (Filter.inter_mem h3 h4)))
    (fun p hp ↦ (mem_regionB_iff).mpr ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩)

/-- `regionC` is open in `ℝ × ℝ`. -/
theorem isOpen_regionC : IsOpen regionC := by
  rw [regionC_def]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_p4 continuous_const)))

/-- `regionD` is open in `ℝ × ℝ`. -/
theorem isOpen_regionD : IsOpen regionD := by
  rw [regionD_def]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_p3_fst continuous_const).inter
          (isOpen_lt continuous_const continuous_p4))))

/-- `regionE` is open in `ℝ × ℝ`. -/
theorem isOpen_regionE : IsOpen regionE := by
  rw [regionE_def]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_const continuous_p3_fst).inter
          (isOpen_lt continuous_p4 continuous_const))))

private lemma isBounded_of_coord_bounds {S : Set (ℝ × ℝ)} {R : ℝ}
    (hS : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ R ∧ 0 ≤ p.2 ∧ p.2 ≤ R) : Bornology.IsBounded S := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R)).subset ?_
  intro p hp
  rcases hS p hp with ⟨hp1, hp1R, hp2, hp2R⟩
  rw [Metric.mem_closedBall, Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg hp1, abs_of_nonneg hp2]
  exact max_le hp1R hp2R

/-- `regionA` is bounded in `ℝ × ℝ`. -/
theorem isBounded_regionA : Bornology.IsBounded regionA := by
  refine isBounded_of_coord_bounds (R := Real.sqrt 3) ?_
  rintro ⟨s, t⟩ hA
  rcases mem_regionA_iff.mp hA with ⟨hs, hst, ht3, _⟩
  exact ⟨hs.le, (hst.trans ht3).le, (hs.trans hst).le, ht3.le⟩

/-- `regionC` is bounded in `ℝ × ℝ`. -/
theorem isBounded_regionC : Bornology.IsBounded regionC :=
  isBounded_regionA.subset regionC_subset_regionA

/-- `regionD` is bounded in `ℝ × ℝ`. -/
theorem isBounded_regionD : Bornology.IsBounded regionD := by
  refine isBounded_of_coord_bounds (R := Real.sqrt 3 + 2) ?_
  rintro ⟨s, t⟩ hD
  rcases mem_regionD_iff_explicit.mp hD with ⟨hs, hst, _, hs3, htp4⟩
  have hrs : Real.sqrt (1 + s ^ 2) < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    have : s ^ 2 < 3 := by
      have := mul_self_lt_mul_self hs.le hs3
      nlinarith [sqrt_three_sq]
    linarith
  exact ⟨hs.le, by linarith, (hs.trans hst).le, by linarith⟩

/-- Explicit witness `(1 / 10, 1) ∈ regionA`. -/
theorem mem_regionA_witness : ((1 / 10 : ℝ), (1 : ℝ)) ∈ regionA := by
  rw [mem_regionA_iff, p2_pos_iff (by norm_num : (1 / 10 : ℝ) < 1)]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [← Real.sqrt_mul (by positivity), Real.sqrt_lt' (by norm_num)]
    norm_num

/-- `regionA` is nonempty. -/
theorem regionA_nonempty : regionA.Nonempty := ⟨(1 / 10, 1), mem_regionA_witness⟩

/-- Explicit witness `(1, 2) ∈ regionB`. -/
theorem mem_regionB_witness : ((1 : ℝ), (2 : ℝ)) ∈ regionB := by
  rw [mem_regionB_iff, p2_neg_iff (by norm_num : (1 : ℝ) < 2)]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [← Real.sqrt_mul (by positivity), Real.lt_sqrt (by norm_num)]
    norm_num

/-- `regionB` is nonempty. -/
theorem regionB_nonempty : regionB.Nonempty := ⟨(1, 2), mem_regionB_witness⟩

/-- Explicit witness `(1 / 4, 3 / 2) ∈ regionC`. -/
theorem mem_regionC_witness : ((1 / 4 : ℝ), (3 / 2 : ℝ)) ∈ regionC := by
  rw [mem_regionC_iff_explicit]
  refine ⟨by norm_num, ?_, ?_⟩
  · have h : Real.sqrt (1 + (1 / 4 : ℝ) ^ 2) < 5 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- `regionC` is nonempty. -/
theorem regionC_nonempty : regionC.Nonempty := ⟨(1 / 4, 3 / 2), mem_regionC_witness⟩

/-- Explicit witness `(1, 2) ∈ regionD`. -/
theorem mem_regionD_witness : ((1 : ℝ), (2 : ℝ)) ∈ regionD := by
  rw [mem_regionD_iff_explicit]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · have h : (1 : ℝ) < Real.sqrt (1 + (1 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

/-- `regionD` is nonempty. -/
theorem regionD_nonempty : regionD.Nonempty := ⟨(1, 2), mem_regionD_witness⟩

/-- Explicit witness `(2, 5) ∈ regionE`. -/
theorem mem_regionE_witness : ((2 : ℝ), (5 : ℝ)) ∈ regionE := by
  rw [mem_regionE_iff_explicit]
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · have h : Real.sqrt (1 + (2 : ℝ) ^ 2) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- `regionE` is nonempty. -/
theorem regionE_nonempty : regionE.Nonempty := ⟨(2, 5), mem_regionE_witness⟩

/-- `regionA` and `regionB` are disjoint. -/
theorem disjoint_regionA_regionB : Disjoint regionA regionB := by
  rw [Set.disjoint_left]
  rintro ⟨s, t⟩ hA hB
  exact absurd ((mem_regionA_iff.mp hA).2.2.1.trans (mem_regionB_iff.mp hB).2.2.1) (lt_irrefl _)

/-- `regionC` and `regionD` are disjoint. -/
theorem disjoint_regionC_regionD : Disjoint regionC regionD :=
  disjoint_regionA_regionB.mono regionC_subset_regionA regionD_subset_regionB

/-- `regionC` and `regionE` are disjoint. -/
theorem disjoint_regionC_regionE : Disjoint regionC regionE :=
  disjoint_regionA_regionB.mono regionC_subset_regionA regionE_subset_regionB

/-- `regionD` and `regionE` are disjoint. -/
theorem disjoint_regionD_regionE : Disjoint regionD regionE := by
  rw [Set.disjoint_left]
  rintro ⟨s, t⟩ hD hE
  exact absurd ((mem_regionD_iff.mp hD).2.2.2.1.trans (mem_regionE_iff.mp hE).2.2.2.1) (lt_irrefl _)

end Regions

end Papers.arxiv_1207_2372
