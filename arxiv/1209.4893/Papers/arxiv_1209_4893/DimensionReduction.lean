module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasturi Varadarajan, Xin Xiao, "On the
   Sensitivity of Shape Fitting Problems", arXiv:1209.4893, https://arxiv.org/abs/1209.4893.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1209_4893.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.Compact

/-!
# Bounding Total Sensitivity via Dimension Reduction (Section 3)

This module formalizes Section 3 of Varadarajan and Xiao, *On the Sensitivity of Shape Fitting
Problems* (`arXiv:1209.4893`):

- **Theorem 3** (`thm:tsprojectedpoints`, `main.tex:281-288`): bounding pointwise and total
  sensitivity of $P$ by those of its projection $P' = \mathrm{proj}(P, F^*)$ onto an optimal shape
  $F^*$ under the relaxed triangle inequality (`sensitivity_eq_of_proj_cost_zero`,
  `sensitivity_le_of_proj_cost_pos`, `totalSensitivity_le_of_proj`), together with an approximate-
  projection generalization (`sensitivity_le_of_approxProj`) used for coordinate rounding in
  Section 7.
- **Remark 1** (`main.tex:355-357`): relaxed triangle inequality constants for
  $\mathrm{dist}(p, q) = \|p - q\|_2^z$ ($\alpha = 1$ for $0 < z < 1$ and $\alpha = 2^{z-1}$ for
  $z \ge 1$).
- **Theorem 4** (`thm:dimensionreduction`, `main.tex:387-394`): exact invariance of pointwise and
  total sensitivities of a point set $P'$ contained in an $m_1$-dimensional subspace of
  $\mathbb{R}^d$ under passing to coordinates in $\mathbb{R}^{\min(m_1 + k(j+1), d)}$
  (`sensitivity_eq_coord_projective`, `exists_coord_subspace_projective`).
- **Existence of an optimal $(j, k)$-projective shape** (`exists_optimal_projectiveShape`) via
  compactness of the Stiefel manifold and bounded offset ball.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1209_4893

/-! ### Theorem 3: Bounding Total Sensitivity via Projection onto an Optimal Shape -/

section ProjectionBound

variable {d : ℕ} (prob : ShapeFittingProblem d)

private lemma multiset_map_sum_le_sum {α : Type*} (P : Multiset α) (f g : α → ℝ)
    (h : ∀ x ∈ P, f x ≤ g x) : (P.map f).sum ≤ (P.map g).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    linarith

private lemma multiset_map_sum_add {α : Type*} (P : Multiset α) (f g : α → ℝ) :
    (P.map fun x ↦ f x + g x).sum = (P.map f).sum + (P.map g).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma multiset_map_sum_mul_left {α : Type*} (P : Multiset α) (c : ℝ) (f : α → ℝ) :
    (P.map fun x ↦ c * f x).sum = c * (P.map f).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]

/-- General approximate-projection sensitivity bound: if `f` maps `P` to `P' = P.map f` with
total movement `∑_{p ∈ P} dist(p, f p) ≤ c * opt` where `0 < opt ≤ dist(P, F)` for all shapes `F`,
then pointwise and total sensitivities of `P` are bounded in terms of `P'`. -/
theorem sensitivity_le_of_approxProj {α c opt : ℝ}
    (hα : prob.SatisfiesRelaxedTriangle α) (hc : 0 ≤ c) (hopt_pos : 0 < opt)
    (P : Multiset (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hopt : ∀ F ∈ prob.shapes, opt ≤ prob.multisetCost P F)
    (hmove : (P.map fun p ↦ prob.dist p (f p)).sum ≤ c * opt) :
    (∀ p ∈ P, prob.multisetSensitivity P p ≤
      α * (prob.dist p (f p) / opt) +
        α ^ 2 * (1 + c) * prob.multisetSensitivity (P.map f) (f p)) ∧
    prob.multisetTotalSensitivity P ≤
      α ^ 2 * (1 + c) * prob.multisetTotalSensitivity (P.map f) + α * c := by
  have hα1 : 1 ≤ α := (prob.satisfiesRelaxedTriangle_iff.mp hα).1
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hcost_proj : ∀ F ∈ prob.shapes,
      prob.multisetCost (P.map f) F ≤ α * (1 + c) * prob.multisetCost P F := by
    intro F hF
    have hFne : F.Nonempty := prob.shapes_nonempty F hF
    have h1 : prob.multisetCost (P.map f) F ≤
        (P.map fun p ↦ α * (prob.dist (f p) p + prob.pointShapeDist p F)).sum := by
      rw [prob.multisetCost_eq_sum, Multiset.map_map]
      exact multiset_map_sum_le_sum P _ _ fun p _ ↦
        prob.pointShapeDist_le_relaxedTriangle hα (f p) p hFne
    have h2 : (P.map fun p ↦ α * (prob.dist (f p) p + prob.pointShapeDist p F)).sum =
        α * ((P.map fun p ↦ prob.dist p (f p)).sum + prob.multisetCost P F) := by
      rw [multiset_map_sum_mul_left, multiset_map_sum_add, prob.multisetCost_eq_sum]
      congr 1; congr 1
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun p _ ↦ prob.dist_symm (f p) p)
    have h3 : opt ≤ prob.multisetCost P F := hopt F hF
    calc prob.multisetCost (P.map f) F
        ≤ α * ((P.map fun p ↦ prob.dist p (f p)).sum + prob.multisetCost P F) := h2 ▸ h1
      _ ≤ α * (c * opt + prob.multisetCost P F) := by nlinarith
      _ ≤ α * (c * prob.multisetCost P F + prob.multisetCost P F) := by
          have : c * opt ≤ c * prob.multisetCost P F := mul_le_mul_of_nonneg_left h3 hc
          nlinarith
      _ = α * (1 + c) * prob.multisetCost P F := by ring
  have hpt : ∀ p ∈ P, prob.multisetSensitivity P p ≤
      α * (prob.dist p (f p) / opt) +
        α ^ 2 * (1 + c) * prob.multisetSensitivity (P.map f) (f p) := by
    intro p hp
    have hfp : f p ∈ P.map f := Multiset.mem_map.mpr ⟨p, hp, rfl⟩
    have hβ_nonneg : 0 ≤ α * (prob.dist p (f p) / opt) +
        α ^ 2 * (1 + c) * prob.multisetSensitivity (P.map f) (f p) := by
      have h1 : 0 ≤ prob.dist p (f p) / opt := div_nonneg (prob.dist_nonneg p (f p)) hopt_pos.le
      have h2 : 0 ≤ prob.multisetSensitivity (P.map f) (f p) :=
        prob.multisetSensitivity_nonneg (P.map f) (f p)
      have h3 : 0 ≤ α ^ 2 * (1 + c) := mul_nonneg (sq_nonneg α) (by linarith)
      nlinarith
    refine prob.multisetSensitivity_le hβ_nonneg fun F hF ↦ ?_
    have hFne : F.Nonempty := prob.shapes_nonempty F hF
    have h1 := prob.pointShapeDist_le_relaxedTriangle hα p (f p) hFne
    have h2 := prob.pointShapeDist_le_multisetSensitivity_mul hfp hF
    have h3 := hcost_proj F hF
    have h4 : prob.dist p (f p) ≤ prob.dist p (f p) / opt * prob.multisetCost P F := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hopt_pos]
      exact mul_le_mul_of_nonneg_left (hopt F hF) (prob.dist_nonneg p (f p))
    have hσ_nonneg := prob.multisetSensitivity_nonneg (P.map f) (f p)
    calc prob.pointShapeDist p F
        ≤ α * (prob.dist p (f p) + prob.pointShapeDist (f p) F) := h1
      _ ≤ α * (prob.dist p (f p) +
            prob.multisetSensitivity (P.map f) (f p) * prob.multisetCost (P.map f) F) := by
          nlinarith
      _ ≤ α * (prob.dist p (f p) + prob.multisetSensitivity (P.map f) (f p) *
            (α * (1 + c) * prob.multisetCost P F)) := by
          have := mul_le_mul_of_nonneg_left h3 hσ_nonneg
          nlinarith
      _ ≤ α * (prob.dist p (f p) / opt * prob.multisetCost P F +
            prob.multisetSensitivity (P.map f) (f p) *
              (α * (1 + c) * prob.multisetCost P F)) := by
          nlinarith
      _ = (α * (prob.dist p (f p) / opt) +
            α ^ 2 * (1 + c) * prob.multisetSensitivity (P.map f) (f p)) *
            prob.multisetCost P F := by ring
  refine ⟨hpt, ?_⟩
  have hsum : prob.multisetTotalSensitivity P ≤
      (P.map fun p ↦ α * (prob.dist p (f p) / opt) +
        α ^ 2 * (1 + c) * prob.multisetSensitivity (P.map f) (f p)).sum := by
    rw [prob.multisetTotalSensitivity_eq_sum]
    exact multiset_map_sum_le_sum P _ _ hpt
  rw [multiset_map_sum_add, multiset_map_sum_mul_left, multiset_map_sum_mul_left] at hsum
  have hdiv : (P.map fun p ↦ prob.dist p (f p) / opt).sum =
      (P.map fun p ↦ prob.dist p (f p)).sum / opt := by
    have heq : (P.map fun p ↦ prob.dist p (f p) / opt) =
        P.map fun p ↦ opt⁻¹ * prob.dist p (f p) :=
      Multiset.map_congr rfl fun p _ ↦ by rw [div_eq_mul_inv, mul_comm]
    rw [heq, multiset_map_sum_mul_left, div_eq_mul_inv, mul_comm]
  have hts : (P.map fun p ↦ prob.multisetSensitivity (P.map f) (f p)).sum =
      prob.multisetTotalSensitivity (P.map f) := by
    rw [prob.multisetTotalSensitivity_eq_sum, Multiset.map_map]
    rfl
  rw [hdiv, hts] at hsum
  have hdiv_le : (P.map fun p ↦ prob.dist p (f p)).sum / opt ≤ c :=
    (div_le_iff₀ hopt_pos).mpr hmove
  nlinarith

/-- **Theorem 3, Part (2a)** (`thm:tsprojectedpoints`, `main.tex:286`): if $\mathrm{dist}(P, F^*)
= 0$, then $P' = P$ and $\sigma_P(p) = \sigma_{P'}(p')$ for every $p \in P$. -/
theorem sensitivity_eq_of_proj_cost_zero {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {Fstar : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : prob.IsProjection Fstar proj) (hzero : prob.multisetCost P Fstar = 0) :
    (∀ p ∈ P, proj p = p) ∧ ShapeFittingProblem.projectMultiset proj P = P ∧
      ∀ p ∈ P, prob.multisetSensitivity P p =
        prob.multisetSensitivity (ShapeFittingProblem.projectMultiset proj P) (proj p) := by
  have hproj' := prob.isProjection_iff.mp hproj
  have hpeq : ∀ p ∈ P, proj p = p := by
    intro p hp
    have hd0 : prob.pointShapeDist p Fstar = 0 :=
      le_antisymm (hzero ▸ prob.pointShapeDist_le_multisetCost hp Fstar)
        (prob.pointShapeDist_nonneg p Fstar)
    have hdist0 : prob.dist p (proj p) = 0 := (hproj' p).2.trans hd0
    exact ((prob.dist_eq_zero_iff p (proj p)).mp hdist0).symm
  have hPeq : ShapeFittingProblem.projectMultiset proj P = P := by
    rw [ShapeFittingProblem.projectMultiset_eq_map]
    simpa only [Multiset.map_id'] using Multiset.map_congr rfl hpeq
  refine ⟨hpeq, hPeq, fun p hp ↦ ?_⟩
  rw [hPeq, hpeq p hp]

/-- **Theorem 3, Part (2b)** (`thm:tsprojectedpoints`, `main.tex:286`): if $\mathrm{dist}(P, F^*)
> 0$, then for every $p \in P$,
$\sigma_P(p) \le \alpha \frac{\mathrm{dist}(p, p')}{\mathrm{dist}(P, F^*)} +
2\alpha^2 \sigma_{P'}(p')$. -/
theorem sensitivity_le_of_proj_cost_pos {α : ℝ} (hα : prob.SatisfiesRelaxedTriangle α)
    {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {Fstar : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hopt : ∀ F ∈ prob.shapes, prob.multisetCost P Fstar ≤ prob.multisetCost P F)
    (hproj : prob.IsProjection Fstar proj) (hpos : 0 < prob.multisetCost P Fstar)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) :
    prob.multisetSensitivity P p ≤
      α * (prob.dist p (proj p) / prob.multisetCost P Fstar) +
        2 * α ^ 2 *
          prob.multisetSensitivity (ShapeFittingProblem.projectMultiset proj P) (proj p) := by
  have hproj' := prob.isProjection_iff.mp hproj
  have hmove : (P.map fun q ↦ prob.dist q (proj q)).sum ≤ 1 * prob.multisetCost P Fstar := by
    rw [one_mul, prob.multisetCost_eq_sum]
    exact le_of_eq (congrArg Multiset.sum (Multiset.map_congr rfl fun q _ ↦ (hproj' q).2))
  have h := (sensitivity_le_of_approxProj prob hα zero_le_one hpos P proj hopt hmove).1 p hp
  rw [ShapeFittingProblem.projectMultiset_eq_map]
  have heq : α ^ 2 * (1 + 1) = 2 * α ^ 2 := by ring
  rw [heq] at h
  exact h

/-- **Theorem 3, Part (1)** (`thm:tsprojectedpoints`, `main.tex:285`):
for any instance $P$ and optimal shape $F^*$ under the relaxed triangle inequality with constant
$\alpha \ge 1$, $\mathfrak{S}_P \le 2\alpha^2 \mathfrak{S}_{P'} + \alpha$. -/
theorem totalSensitivity_le_of_proj {α : ℝ} (hα : prob.SatisfiesRelaxedTriangle α)
    {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {Fstar : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hopt : ∀ F ∈ prob.shapes, prob.multisetCost P Fstar ≤ prob.multisetCost P F)
    (hproj : prob.IsProjection Fstar proj) :
    prob.multisetTotalSensitivity P ≤
      2 * α ^ 2 *
        prob.multisetTotalSensitivity (ShapeFittingProblem.projectMultiset proj P) + α := by
  rcases eq_or_lt_of_le (prob.multisetCost_nonneg P Fstar) with h0 | hpos
  · have hPeq := (sensitivity_eq_of_proj_cost_zero prob hproj h0.symm).2.1
    rw [hPeq]
    have hts_nonneg := prob.multisetTotalSensitivity_nonneg P
    have hα1 : 1 ≤ α := (prob.satisfiesRelaxedTriangle_iff.mp hα).1
    nlinarith [sq_nonneg (α - 1)]
  · have hproj' := prob.isProjection_iff.mp hproj
    have hmove : (P.map fun q ↦ prob.dist q (proj q)).sum ≤ 1 * prob.multisetCost P Fstar := by
      rw [one_mul, prob.multisetCost_eq_sum]
      exact le_of_eq (congrArg Multiset.sum (Multiset.map_congr rfl fun q _ ↦ (hproj' q).2))
    have h := (sensitivity_le_of_approxProj prob hα zero_le_one hpos P proj hopt hmove).2
    rw [ShapeFittingProblem.projectMultiset_eq_map]
    linarith

end ProjectionBound

/-! ### Remark 1: Relaxed Triangle Inequality for $z$-th Power of Euclidean Distance -/

/-- Auxiliary subadditivity inequality: $(a + b)^z \le a^z + b^z$ for $a, b \ge 0$ and
$0 < z \le 1$. -/
lemma rpow_add_le_add_rpow {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (a + b) ^ z ≤ a ^ z + b ^ z := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hz0.ne']
  · have hda_nonneg : 0 ≤ a / (a + b) := div_nonneg ha hpos.le
    have hda_le : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hdb_nonneg : 0 ≤ b / (a + b) := div_nonneg hb hpos.le
    have hdb_le : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1 : a / (a + b) ≤ (a / (a + b)) ^ z := by
      conv_lhs => rw [← Real.rpow_one (a / (a + b))]
      exact Real.rpow_le_rpow_of_exponent_ge' hda_nonneg hda_le hz0.le hz1
    have h2 : b / (a + b) ≤ (b / (a + b)) ^ z := by
      conv_lhs => rw [← Real.rpow_one (b / (a + b))]
      exact Real.rpow_le_rpow_of_exponent_ge' hdb_nonneg hdb_le hz0.le hz1
    rw [Real.div_rpow ha hpos.le] at h1
    rw [Real.div_rpow hb hpos.le] at h2
    have hsum : 1 ≤ a ^ z / (a + b) ^ z + b ^ z / (a + b) ^ z := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
      linarith
    rw [← add_div, one_le_div (Real.rpow_pos_of_pos hpos z)] at hsum
    exact hsum

/-- Auxiliary convexity inequality: $(a + b)^z \le 2^{z - 1} (a^z + b^z)$ for $a, b \ge 0$ and
$1 \le z$. -/
lemma rpow_add_le_two_rpow_mul_add_rpow {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 1 ≤ z) :
    (a + b) ^ z ≤ 2 ^ (z - 1) * (a ^ z + b ^ z) := by
  have hconv := (convexOn_rpow hz).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmul : (a + b) ^ z = 2 ^ z * (1 / 2 * a + 1 / 2 * b) ^ z := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
    congr 1; ring
  have h2pow : 2 ^ z * (1 / 2 : ℝ) = 2 ^ (z - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  calc (a + b) ^ z
      = 2 ^ z * (1 / 2 * a + 1 / 2 * b) ^ z := hmul
    _ ≤ 2 ^ z * (1 / 2 * a ^ z + 1 / 2 * b ^ z) :=
        mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num) z)
    _ = (2 ^ z * (1 / 2)) * (a ^ z + b ^ z) := by ring
    _ = 2 ^ (z - 1) * (a ^ z + b ^ z) := by rw [h2pow]

/-- **Remark 1 (case $0 < z \le 1$)** (`main.tex:355-357`): when $\mathrm{dist}(p, q) =
\|p - q\|_2^z$ with $z \in (0, 1]$, the relaxed triangle inequality holds with $\alpha = 1$. -/
theorem powEuclideanDist_relaxedTriangle_lt_one {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z ≤ 1) :
    (projectiveClusteringProblem d j k hk z hz0).SatisfiesRelaxedTriangle 1 := by
  rw [ShapeFittingProblem.satisfiesRelaxedTriangle_iff]
  refine ⟨le_rfl, fun p q r ↦ ?_⟩
  simp only [projectiveClusteringProblem_dist, powEuclideanDist_apply, one_mul]
  calc dist p q ^ z
      ≤ (dist p r + dist r q) ^ z :=
        Real.rpow_le_rpow dist_nonneg (dist_triangle p r q) hz0.le
    _ ≤ dist p r ^ z + dist r q ^ z :=
        rpow_add_le_add_rpow dist_nonneg dist_nonneg hz0 hz1

/-- **Remark 1 (case $z \ge 1$)** (`main.tex:355-357`): when $\mathrm{dist}(p, q) =
\|p - q\|_2^z$ with $z \ge 1$, the relaxed triangle inequality holds with $\alpha = 2^{z - 1}$. -/
theorem powEuclideanDist_relaxedTriangle_one_le {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ}
    (hz : 1 ≤ z) :
    (projectiveClusteringProblem d j k hk z
      (lt_of_lt_of_le zero_lt_one hz)).SatisfiesRelaxedTriangle (2 ^ (z - 1)) := by
  rw [ShapeFittingProblem.satisfiesRelaxedTriangle_iff]
  refine ⟨Real.one_le_rpow (by norm_num) (by linarith), fun p q r ↦ ?_⟩
  simp only [projectiveClusteringProblem_dist, powEuclideanDist_apply]
  calc dist p q ^ z
      ≤ (dist p r + dist r q) ^ z :=
        Real.rpow_le_rpow dist_nonneg (dist_triangle p r q) (by linarith)
    _ ≤ 2 ^ (z - 1) * (dist p r ^ z + dist r q ^ z) :=
        rpow_add_le_two_rpow_mul_add_rpow dist_nonneg dist_nonneg hz

/-- Unified relaxed triangle inequality constant $\alpha(z) = \max(1, 2^{z - 1})$ for all
$z > 0$. -/
noncomputable def relaxedTriangleConst (z : ℝ) : ℝ :=
  if z < 1 then 1 else 2 ^ (z - 1)

/-- `projectiveClusteringProblem` always satisfies the relaxed triangle inequality with constant
`relaxedTriangleConst z`. -/
theorem powEuclideanDist_relaxedTriangle {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z) :
    (projectiveClusteringProblem d j k hk z hz).SatisfiesRelaxedTriangle
      (relaxedTriangleConst z) := by
  unfold relaxedTriangleConst
  split_ifs with h
  · exact powEuclideanDist_relaxedTriangle_lt_one hk hz h.le
  · exact powEuclideanDist_relaxedTriangle_one_le hk (not_lt.mp h)

/-! ### Theorem 4: Sensitivity of a Lower-Dimensional Point Set in a High-Dimensional Space -/

section SubspaceInvariance

/-- Every union of $k$ affine $j$-flats in $\mathbb{R}^d$ is contained in a linear subspace of
dimension at most $k(j + 1)$ (`main.tex:150, 390`). -/
theorem exists_subspace_containing_projectiveShape {d j k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ∈ projectiveShapes d j k) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin d)),
      F ⊆ (U : Set (EuclideanSpace ℝ (Fin d))) ∧ Module.finrank ℝ U ≤ k * (j + 1) := by
  rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
  choose a ha using fun i ↦ (hH i).nonempty
  let U_i : Fin k → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ (ℝ ∙ a i) ⊔ (H i).direction
  refine ⟨⨆ i : Fin k, U_i i, ?_, ?_⟩
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    have hsub : x - a i ∈ (H i).direction := by
      simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxi (ha i)
    have hxU : x ∈ U_i i := by
      have : x = a i + (x - a i) := by abel
      rw [this]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self (a i)) hsub
    exact SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem i hxU)
  · have hU_i : ∀ i : Fin k, Module.finrank ℝ (U_i i) ≤ j + 1 := fun i ↦ by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ a i) (H i).direction
      have h2 : Module.finrank ℝ (ℝ ∙ a i) ≤ 1 := by
        by_cases ha0 : a i = 0
        · rw [ha0, Submodule.span_zero_singleton, finrank_bot]
          exact Nat.zero_le 1
        · rw [finrank_span_singleton ha0]
      have h3 : Module.finrank ℝ (H i).direction = j := (hH i).finrank_direction
      dsimp only [U_i]
      omega
    have hsup : ∀ s : Finset (Fin k),
        Module.finrank ℝ ↥(s.sup U_i) ≤ s.card * (j + 1) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sup_insert, Finset.card_insert_of_notMem ha]
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U_i a) (s.sup U_i)
        have h2 := hU_i a
        have h3 : (s.card + 1) * (j + 1) = s.card * (j + 1) + (j + 1) := by ring
        omega
    have heq : (⨆ i : Fin k, U_i i) = (Finset.univ : Finset (Fin k)).sup U_i := by
      rw [Finset.sup_eq_iSup]
      simp
    rw [heq]
    simpa only [Finset.card_univ, Fintype.card_fin] using hsup Finset.univ

/-- Coordinate zero-padding linear isometry from `ℝ^{n₁}` into `ℝ^{n₂}` when `n₁ ≤ n₂`. -/
private noncomputable def finCastLEIsometry {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    EuclideanSpace ℝ (Fin n₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₂) where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 fun i : Fin n₂ ↦
        if hi : i.val < n₁ then v ⟨i.val, hi⟩ else 0
      map_add' := fun x y ↦ by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c x ↦ by ext i; dsimp; split_ifs <;> simp }
  norm_map' := fun v ↦ by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
    have hsub : Finset.univ.image (Fin.castLE h) =
        Finset.univ.filter fun i : Fin n₂ ↦ i.val < n₁ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨j, rfl⟩; exact j.isLt
      · intro hi; exact ⟨⟨i.val, hi⟩, by ext; rfl⟩
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n₂ ↦ i.val < n₁)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n₂ ↦ ¬ i.val < n₁),
        ‖(if hi : i.val < n₁ then v ⟨i.val, hi⟩ else 0)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hni : ¬ i.val < n₁ := (Finset.mem_filter.mp hi).2
      simp [hni]
    rw [hzero, add_zero, ← hsub, Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective h hab)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.castLE, j.isLt]

/-- Any linear subspace `V` containing `W₀` with `finrank V ≤ finrank G` (where `W₀ ≤ G`) admits a
linear isometry `Φ : V →ₗᵢ[ℝ] G` fixing `W₀` pointwise. -/
private lemma exists_linearIsometry_fixing_subspace {d : ℕ}
    {W₀ V G : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hW₀V : W₀ ≤ V) (hW₀G : W₀ ≤ G) (hdim : Module.finrank ℝ V ≤ Module.finrank ℝ G) :
    ∃ Φ : V →ₗᵢ[ℝ] G, ∀ x : V, (x : EuclideanSpace ℝ (Fin d)) ∈ W₀ →
      ((Φ x : G) : EuclideanSpace ℝ (Fin d)) = (x : EuclideanSpace ℝ (Fin d)) := by
  let W_V : Submodule ℝ V := W₀.comap V.subtype
  let W_G : Submodule ℝ G := W₀.comap G.subtype
  have hdim_WV : Module.finrank ℝ W_V = Module.finrank ℝ W₀ :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hW₀V y.2⟩, y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hdim_WG : Module.finrank ℝ W_G = Module.finrank ℝ W₀ :=
    LinearEquiv.finrank_eq
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hW₀G y.2⟩, y.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hVsum := W_V.finrank_add_finrank_orthogonal
  have hGsum := W_G.finrank_add_finrank_orthogonal
  have hperp_le : Module.finrank ℝ (W_Vᗮ : Submodule ℝ V) ≤
      Module.finrank ℝ (W_Gᗮ : Submodule ℝ G) := by omega
  let bV := stdOrthonormalBasis ℝ (W_Vᗮ : Submodule ℝ V)
  let bG := stdOrthonormalBasis ℝ (W_Gᗮ : Submodule ℝ G)
  let ψ : (W_Vᗮ : Submodule ℝ V) →ₗᵢ[ℝ] (W_Gᗮ : Submodule ℝ G) :=
    bG.repr.symm.toLinearIsometry.comp ((finCastLEIsometry hperp_le).comp bV.repr.toLinearIsometry)
  let mapWV : W_V →ₗ[ℝ] G :=
    { toFun := fun x ↦ ⟨x.1.1, hW₀G x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Φlin : V →ₗ[ℝ] G :=
    mapWV.comp W_V.orthogonalProjectionOnto.toLinearMap +
      W_Gᗮ.subtype.comp (ψ.toLinearMap.comp W_Vᗮ.orthogonalProjectionOnto.toLinearMap)
  have hΦ_norm : ∀ x : V, ‖Φlin x‖ = ‖x‖ := by
    intro x
    set x₁ : W_V := W_V.orthogonalProjectionOnto x
    set x₂ : (W_Vᗮ : Submodule ℝ V) := W_Vᗮ.orthogonalProjectionOnto x
    have hx_eq : x = (x₁ : V) + (x₂ : V) :=
      (Submodule.starProjection_add_starProjection_orthogonal (K := W_V) x).symm
    have horth_V : ⟪(x₁ : V), (x₂ : V)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal x₁.2 x₂.2
    have hmem_WG : mapWV x₁ ∈ W_G := x₁.2
    have horth_G : ⟪mapWV x₁, (ψ x₂ : G)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem_WG (ψ x₂).2
    have hnorm1 : ‖mapWV x₁‖ = ‖(x₁ : V)‖ := rfl
    have hnorm2 : ‖(ψ x₂ : G)‖ = ‖(x₂ : V)‖ := ψ.norm_map x₂
    have hsq : ‖Φlin x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hΦx : Φlin x = mapWV x₁ + (ψ x₂ : G) := rfl
      rw [hΦx, norm_add_sq_real, horth_G, mul_zero, add_zero, hnorm1, hnorm2]
      conv_rhs => rw [hx_eq]
      rw [norm_add_sq_real, horth_V, mul_zero, add_zero]
    nlinarith [norm_nonneg (Φlin x), norm_nonneg x]
  refine ⟨⟨Φlin, hΦ_norm⟩, fun x hx ↦ ?_⟩
  have hxWV : x ∈ W_V := hx
  have hproj1 : W_V.orthogonalProjectionOnto x = ⟨x, hxWV⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxWV⟩
  have hproj2 : W_Vᗮ.orthogonalProjectionOnto x = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hxWV
  change ((mapWV (W_V.orthogonalProjectionOnto x) +
    (ψ (W_Vᗮ.orthogonalProjectionOnto x) : G) : G) : EuclideanSpace ℝ (Fin d)) = x.1
  rw [hproj1, hproj2, map_zero, ZeroMemClass.coe_zero, add_zero]
  rfl

private lemma linearIsometry_infDist_image {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (φ : E₁ →ₗᵢ[ℝ] E₂) (x : E₁) (S : Set E₁) :
    Metric.infDist (φ x) (φ '' S) = Metric.infDist x S := by
  by_cases hS : S.Nonempty
  · have hSne : (φ '' S).Nonempty := hS.image φ
    have : Nonempty S := ⟨⟨hS.some, hS.some_mem⟩⟩
    have : Nonempty (φ '' S) := ⟨⟨φ hS.some, hS.some, hS.some_mem, rfl⟩⟩
    rw [Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
    apply le_antisymm
    · refine le_ciInf fun y ↦ ?_
      have hmem : φ y.1 ∈ φ '' S := ⟨y.1, y.2, rfl⟩
      have hbdd : BddBelow (Set.range fun z : φ '' S ↦ dist (φ x) z.1) :=
        ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
      calc ⨅ z : φ '' S, dist (φ x) z.1
          ≤ dist (φ x) (φ y.1) := ciInf_le hbdd ⟨φ y.1, hmem⟩
        _ = dist x y.1 := φ.isometry.dist_eq x y.1
    · refine le_ciInf fun z ↦ ?_
      rcases z.2 with ⟨y, hy, hyz⟩
      have hbdd : BddBelow (Set.range fun w : S ↦ dist x w.1) :=
        ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
      calc ⨅ w : S, dist x w.1
          ≤ dist x y := ciInf_le hbdd ⟨y, hy⟩
        _ = dist (φ x) (φ y) := (φ.isometry.dist_eq x y).symm
        _ = dist (φ x) z.1 := by rw [hyz]
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.image_empty, Metric.infDist_empty,
      Metric.infDist_empty]

private lemma linearIsometry_map_isKFlat {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {j : ℕ} (φ : E₁ →ₗᵢ[ℝ] E₂) (H : AffineSubspace ℝ E₁) (hH : H.IsKFlat j) :
    (H.map φ.toLinearMap.toAffineMap).IsKFlat j := by
  rw [AffineSubspace.isKFlat_iff_finrank] at hH ⊢
  refine ⟨hH.1.image _, ?_⟩
  rw [AffineSubspace.map_direction]
  have hfin' : Module.finrank ℝ (H.direction.map φ.toLinearMap) =
      Module.finrank ℝ H.direction :=
    (LinearEquiv.finrank_eq
      (LinearEquiv.ofBijective
        (LinearMap.codRestrict (H.direction.map φ.toLinearMap)
          (φ.toLinearMap.comp H.direction.subtype) fun x ↦ ⟨x.1, x.2, rfl⟩)
        ⟨fun x y hxy ↦ Subtype.ext (φ.injective (congrArg Subtype.val hxy)),
         fun y ↦ by
           rcases y.2 with ⟨x, hx, hxy⟩
           exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)).symm
  change Module.finrank ℝ (H.direction.map φ.toLinearMap) = j
  rw [hfin']
  exact hH.2

/-- **Theorem 4** (`thm:dimensionreduction`, `main.tex:387-394`):
Let $P'$ be an instance of $(j, k)$-projective clustering in $\mathbb{R}^d$ contained in a subspace
$W$ of dimension $\le m_1$, and let $G$ be any subspace of dimension $m = \min(m_1 + k(j+1), d)$
containing $P'$ with orthonormal basis $b$. Letting $P''$ be the coordinate representation of $P'$
in $\mathbb{R}^m$ via $b$, we have $\sigma_{P'}(p') = \sigma_{P''}(p'')$ for every $p' \in P'$ and
$\mathfrak{S}_{P'} = \mathfrak{S}_{P''}$. -/
theorem sensitivity_eq_coord_projective {d j k m₁ : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (P' : Multiset (EuclideanSpace ℝ (Fin d)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hPW : ∀ p' ∈ P', p' ∈ W) (hWdim : Module.finrank ℝ W ≤ m₁)
    (G : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hPG : ∀ p' ∈ P', p' ∈ G)
    (hGdim : Module.finrank ℝ G = min (m₁ + k * (j + 1)) d)
    (b : OrthonormalBasis (Fin (min (m₁ + k * (j + 1)) d)) ℝ G) :
    let m := min (m₁ + k * (j + 1)) d
    let coord : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ b.repr (G.orthogonalProjectionOnto x)
    let P'' := P'.map coord
    (∀ p' ∈ P',
      (projectiveClusteringProblem d j k hk z hz).multisetSensitivity P' p' =
        (projectiveClusteringProblem m j k hk z hz).multisetSensitivity P'' (coord p')) ∧
    (projectiveClusteringProblem d j k hk z hz).multisetTotalSensitivity P' =
      (projectiveClusteringProblem m j k hk z hz).multisetTotalSensitivity P'' := by
  intro m coord P''
  set prob_d := projectiveClusteringProblem d j k hk z hz
  set prob_m := projectiveClusteringProblem m j k hk z hz
  let ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    G.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have hcoord_left : ∀ p' ∈ P', ι (coord p') = p' := fun p' hp' ↦ by
    have hmem : p' ∈ G := hPG p' hp'
    change ((b.repr.symm (b.repr (G.orthogonalProjectionOnto p')) : G) :
      EuclideanSpace ℝ (Fin d)) = p'
    rw [b.repr.symm_apply_apply]
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨p', hmem⟩)
  have hlift : ∀ F_m ∈ projectiveShapes m j k, ∃ F_d ∈ projectiveShapes d j k,
      ∀ p' ∈ P', prob_d.pointShapeDist p' F_d = prob_m.pointShapeDist (coord p') F_m := by
    intro F_m hFm
    rcases mem_projectiveShapes_iff.mp hFm with ⟨H, hH, rfl⟩
    have hmem_d : (⋃ i : Fin k, ((H i).map ι.toLinearMap.toAffineMap : Set _)) ∈
        projectiveShapes d j k :=
      mem_projectiveShapes_iff.mpr
        ⟨fun i ↦ (H i).map ι.toLinearMap.toAffineMap,
          fun i ↦ linearIsometry_map_isKFlat ι (H i) (hH i), rfl⟩
    refine ⟨⋃ i : Fin k, ((H i).map ι.toLinearMap.toAffineMap : Set _), hmem_d, ?_⟩
    intro p' hp'
    have hmem_m : (⋃ i : Fin k, (H i : Set _)) ∈ projectiveShapes m j k :=
      mem_projectiveShapes_iff.mpr ⟨H, hH, rfl⟩
    rw [pointShapeDist_projectiveClustering_eq hk hz p' hmem_d,
      pointShapeDist_projectiveClustering_eq hk hz (coord p') hmem_m]
    congr 1
    have himg : (⋃ i : Fin k, ((H i).map ι.toLinearMap.toAffineMap : Set _)) =
        ι '' (⋃ i : Fin k, (H i : Set _)) := by
      ext y
      simp only [Set.mem_iUnion, SetLike.mem_coe, AffineSubspace.mem_map, Set.mem_image]
      constructor
      · rintro ⟨i, x, hx, rfl⟩; exact ⟨x, ⟨i, hx⟩, rfl⟩
      · rintro ⟨x, ⟨i, hx⟩, rfl⟩; exact ⟨i, x, hx, rfl⟩
    conv_lhs => rw [himg, ← hcoord_left p' hp', linearIsometry_infDist_image ι (coord p')]
  have hproj_shape : ∀ F_d ∈ projectiveShapes d j k, ∃ F_m ∈ projectiveShapes m j k,
      ∀ p' ∈ P', prob_m.pointShapeDist (coord p') F_m = prob_d.pointShapeDist p' F_d := by
    intro F_d hF_d
    obtain ⟨U, hFU, hUdim⟩ := exists_subspace_containing_projectiveShape hF_d
    rcases mem_projectiveShapes_iff.mp hF_d with ⟨H, hH, rfl⟩
    let W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W ⊓ G
    let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W₀ ⊔ U
    have hPW₀ : ∀ p' ∈ P', p' ∈ W₀ := fun p' hp' ↦ ⟨hPW p' hp', hPG p' hp'⟩
    have hVdim : Module.finrank ℝ V ≤ Module.finrank ℝ G := by
      rw [hGdim, le_min_iff]
      refine ⟨?_, by simpa using Submodule.finrank_le V⟩
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀ U
      have h2 : Module.finrank ℝ W₀ ≤ Module.finrank ℝ W := Submodule.finrank_mono inf_le_left
      change Module.finrank ℝ ↥(W₀ ⊔ U) ≤ m₁ + k * (j + 1)
      omega
    obtain ⟨Φ, hΦfix⟩ := exists_linearIsometry_fixing_subspace le_sup_left inf_le_right hVdim
    let ψ : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := b.repr.toLinearIsometry.comp Φ
    have hHiV : ∀ i : Fin k, (H i : Set (EuclideanSpace ℝ (Fin d))) ⊆ (V : Set _) := fun i x hx ↦
      (le_sup_right : U ≤ V) (hFU (Set.mem_iUnion.mpr ⟨i, hx⟩))
    let HV : Fin k → AffineSubspace ℝ V := fun i ↦ (H i).comap V.subtype.toAffineMap
    have hHV_flat : ∀ i : Fin k, (HV i).IsKFlat j := fun i ↦ by
      rw [AffineSubspace.isKFlat_iff_finrank]
      obtain ⟨x₀, hx₀⟩ := (hH i).nonempty
      have hx₀V : (⟨x₀, hHiV i hx₀⟩ : V) ∈ HV i := hx₀
      refine ⟨⟨⟨x₀, hHiV i hx₀⟩, hx₀V⟩, ?_⟩
      have hdir : (HV i).direction = (H i).direction.comap V.subtype := by
        ext v
        rw [Submodule.mem_comap, ← AffineSubspace.vadd_mem_iff_mem_direction _ hx₀V,
          ← AffineSubspace.vadd_mem_iff_mem_direction _ hx₀]
        rfl
      rw [hdir]
      have hsub_le : (H i).direction ≤ V := by
        intro v hv
        have hx1 : v + x₀ ∈ H i := by
          simpa only [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv hx₀
        have : v = (v + x₀) - x₀ := by abel
        rw [this]
        exact V.sub_mem (hHiV i hx1) (hHiV i hx₀)
      have hfin : Module.finrank ℝ ((H i).direction.comap V.subtype) =
          Module.finrank ℝ (H i).direction :=
        LinearEquiv.finrank_eq
          { toFun := fun y ↦ ⟨y.1.1, y.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hsub_le y.2⟩, y.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hfin]
      exact (hH i).finrank_direction
    let Hm : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin m)) :=
      fun i ↦ (HV i).map ψ.toLinearMap.toAffineMap
    have hHm_flat : ∀ i : Fin k, (Hm i).IsKFlat j :=
      fun i ↦ linearIsometry_map_isKFlat ψ (HV i) (hHV_flat i)
    have hmem_m : (⋃ i : Fin k, (Hm i : Set _)) ∈ projectiveShapes m j k :=
      mem_projectiveShapes_iff.mpr ⟨Hm, hHm_flat, rfl⟩
    refine ⟨⋃ i : Fin k, (Hm i : Set _), hmem_m, ?_⟩
    intro p' hp'
    have hmem_d : (⋃ i : Fin k, (H i : Set _)) ∈ projectiveShapes d j k :=
      mem_projectiveShapes_iff.mpr ⟨H, hH, rfl⟩
    rw [pointShapeDist_projectiveClustering_eq hk hz (coord p') hmem_m,
      pointShapeDist_projectiveClustering_eq hk hz p' hmem_d]
    congr 1
    let pV : V := ⟨p', (le_sup_left : W₀ ≤ V) (hPW₀ p' hp')⟩
    have hψpV : ψ pV = coord p' := by
      change b.repr (Φ pV) = b.repr (G.orthogonalProjectionOnto p')
      congr 1
      apply Subtype.ext
      rw [hΦfix pV (hPW₀ p' hp')]
      exact (congrArg Subtype.val
        (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨p', hPG p' hp'⟩)).symm
    have himg_m : (⋃ i : Fin k, (Hm i : Set _)) = ψ '' (⋃ i : Fin k, (HV i : Set V)) := by
      ext y
      simp only [Hm, Set.mem_iUnion, SetLike.mem_coe, AffineSubspace.mem_map, Set.mem_image]
      constructor
      · rintro ⟨i, x, hx, rfl⟩; exact ⟨x, ⟨i, hx⟩, rfl⟩
      · rintro ⟨x, ⟨i, hx⟩, rfl⟩; exact ⟨i, x, hx, rfl⟩
    have himg_d : (⋃ i : Fin k, (H i : Set _)) = V.subtypeₗᵢ '' (⋃ i : Fin k, (HV i : Set V)) := by
      ext y
      simp only [HV, Set.mem_iUnion, SetLike.mem_coe, AffineSubspace.mem_comap, Set.mem_image]
      constructor
      · rintro ⟨i, hy⟩; exact ⟨⟨y, hHiV i hy⟩, ⟨i, hy⟩, rfl⟩
      · rintro ⟨x, ⟨i, hx⟩, rfl⟩; exact ⟨i, hx⟩
    rw [himg_m, ← hψpV, linearIsometry_infDist_image ψ pV, himg_d]
    exact (linearIsometry_infDist_image V.subtypeₗᵢ pV _).symm
  have hpt : ∀ p' ∈ P', prob_d.multisetSensitivity P' p' =
      prob_m.multisetSensitivity P'' (coord p') := by
    intro p' hp'
    have hp'' : coord p' ∈ P'' := Multiset.mem_map.mpr ⟨p', hp', rfl⟩
    apply le_antisymm
    · refine prob_d.multisetSensitivity_le (prob_m.multisetSensitivity_nonneg P'' (coord p'))
        fun F_d hF_d ↦ ?_
      rw [projectiveClusteringProblem_shapes] at hF_d
      obtain ⟨F_m, hF_m, hFeq⟩ := hproj_shape F_d hF_d
      have hcost_eq : prob_m.multisetCost P'' F_m = prob_d.multisetCost P' F_d := by
        rw [prob_m.multisetCost_eq_sum, prob_d.multisetCost_eq_sum]
        dsimp only [P'']
        rw [Multiset.map_map]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun q hq ↦ hFeq q hq)
      rw [← hFeq p' hp', ← hcost_eq]
      exact prob_m.pointShapeDist_le_multisetSensitivity_mul hp''
        (by rw [projectiveClusteringProblem_shapes]; exact hF_m)
    · refine prob_m.multisetSensitivity_le (prob_d.multisetSensitivity_nonneg P' p')
        fun F_m hF_m ↦ ?_
      rw [projectiveClusteringProblem_shapes] at hF_m
      obtain ⟨F_d, hF_d, hFeq⟩ := hlift F_m hF_m
      have hcost_eq : prob_d.multisetCost P' F_d = prob_m.multisetCost P'' F_m := by
        rw [prob_d.multisetCost_eq_sum, prob_m.multisetCost_eq_sum]
        dsimp only [P'']
        rw [Multiset.map_map]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun q hq ↦ hFeq q hq)
      rw [← hFeq p' hp', ← hcost_eq]
      exact prob_d.pointShapeDist_le_multisetSensitivity_mul hp'
        (by rw [projectiveClusteringProblem_shapes]; exact hF_d)
  refine ⟨hpt, ?_⟩
  rw [prob_d.multisetTotalSensitivity_eq_sum, prob_m.multisetTotalSensitivity_eq_sum]
  dsimp only [P'']
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl hpt)

/-- Corollary of Theorem 4: any point multiset `P'` in an `m₁`-dimensional subspace of `ℝ^d`
admits a coordinate copy `P''` in `ℝ^(min (m₁ + k * (j + 1)) d)` with identical sensitivities. -/
theorem exists_coord_subspace_projective {d j k m₁ : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (P' : Multiset (EuclideanSpace ℝ (Fin d)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hPW : ∀ p' ∈ P', p' ∈ W) (hWdim : Module.finrank ℝ W ≤ m₁) :
    ∃ (G : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (b : OrthonormalBasis (Fin (min (m₁ + k * (j + 1)) d)) ℝ G),
      (∀ p' ∈ P', p' ∈ G) ∧
      (∀ p' ∈ P',
        (projectiveClusteringProblem d j k hk z hz).multisetSensitivity P' p' =
          (projectiveClusteringProblem
              (min (m₁ + k * (j + 1)) d) j k hk z hz).multisetSensitivity
            (P'.map fun x ↦ b.repr (G.orthogonalProjectionOnto x))
            (b.repr (G.orthogonalProjectionOnto p'))) ∧
      (projectiveClusteringProblem d j k hk z hz).multisetTotalSensitivity P' =
        (projectiveClusteringProblem
            (min (m₁ + k * (j + 1)) d) j k hk z hz).multisetTotalSensitivity
          (P'.map fun x ↦ b.repr (G.orthogonalProjectionOnto x)) := by
  set m := min (m₁ + k * (j + 1)) d
  have hWle_d : Module.finrank ℝ W ≤ d := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le W
  have hWm : Module.finrank ℝ W ≤ m := le_min (by omega) hWle_d
  have hsum := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  set r := m - Module.finrank ℝ W
  have hr_le : r ≤ Module.finrank ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by omega
  let bPerp := stdOrthonormalBasis ℝ (Wᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
  let E_ext : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ (Set.range fun i : Fin r ↦
      (bPerp (Fin.castLE hr_le i) : EuclideanSpace ℝ (Fin d)))
  let G : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W ⊔ E_ext
  have hE_le : E_ext ≤ Wᗮ := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact (bPerp (Fin.castLE hr_le i)).2)
  have hdisj : W ⊓ E_ext = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxW, hxE⟩
    have h1 := Submodule.inner_right_of_mem_orthogonal hxW (hE_le hxE)
    exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp h1)
  have hli : LinearIndependent ℝ
      (fun i : Fin r ↦ (bPerp (Fin.castLE hr_le i) : EuclideanSpace ℝ (Fin d))) := by
    have horth : Orthonormal ℝ
        (fun i : Fin r ↦ (bPerp (Fin.castLE hr_le i) : EuclideanSpace ℝ (Fin d))) :=
      bPerp.orthonormal.comp (Fin.castLE hr_le) (Fin.castLE_injective hr_le)
    exact horth.linearIndependent
  have hEdim : Module.finrank ℝ E_ext = r := by
    simpa only [E_ext, Fintype.card_fin] using finrank_span_eq_card hli
  have hGdim : Module.finrank ℝ G = m := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W E_ext
    rw [hdisj, finrank_bot ℝ, add_zero, hEdim] at h1
    change Module.finrank ℝ ↥(W ⊔ E_ext) = m
    omega
  let b : OrthonormalBasis (Fin m) ℝ G :=
    (stdOrthonormalBasis ℝ G).reindex (finCongr hGdim)
  have hPG : ∀ p' ∈ P', p' ∈ G := fun p' hp' ↦ (le_sup_left : W ≤ G) (hPW p' hp')
  have hthm := sensitivity_eq_coord_projective hk hz P' W hPW hWdim G hPG hGdim b
  exact ⟨G, b, hPG, hthm.1, hthm.2⟩

end SubspaceInvariance

/-! ### Existence of an Optimal $(j, k)$-Projective Clustering Shape -/

section OptimalShape

/-- Euclidean distance from `p` to the affine `j`-flat `mk' a (span U)` for an orthonormal
`j`-frame `U`. -/
lemma infDist_mk'_span_orthonormal {d j : ℕ}
    {U : Fin j → EuclideanSpace ℝ (Fin d)} (hU : Orthonormal ℝ U)
    (a p : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist p (AffineSubspace.mk' a (Submodule.span ℝ (Set.range U)) :
        Set (EuclideanSpace ℝ (Fin d))) =
      ‖(p - a) - ∑ r : Fin j, ⟪U r, p - a⟫_ℝ • U r‖ := by
  set S := Submodule.span ℝ (Set.range U)
  set H := AffineSubspace.mk' a S
  set w := ∑ r : Fin j, ⟪U r, p - a⟫_ℝ • U r
  have hwS : w ∈ S :=
    Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have ha_w : a + w ∈ H := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact hwS
  have horth : ∀ v ∈ S, ⟪(p - a) - w, v⟫_ℝ = 0 := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, rfl⟩
      rw [inner_sub_left, sum_inner]
      have hsum : ∑ i : Fin j, ⟪⟪U i, p - a⟫_ℝ • U i, U r⟫_ℝ = ⟪p - a, U r⟫_ℝ := by
        simp_rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp hU, mul_ite, mul_one,
          mul_zero]
        simp [real_inner_comm]
      rw [hsum, sub_self]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
  apply le_antisymm
  · calc Metric.infDist p (H : Set _)
        ≤ dist p (a + w) := Metric.infDist_le_dist_of_mem ha_w
      _ = ‖(p - a) - w‖ := by rw [dist_eq_norm]; congr 1; abel
  · have : Nonempty (H : Set _) := ⟨⟨a, AffineSubspace.self_mem_mk' a S⟩⟩
    rw [Metric.infDist_eq_iInf]
    refine le_ciInf fun q ↦ ?_
    have hqS : q.1 - a ∈ S := by
      simpa only [vsub_eq_sub] using AffineSubspace.mem_mk'.mp q.2
    have hdiffS : w - (q.1 - a) ∈ S := S.sub_mem hwS hqS
    have hdecomp : p - q.1 = ((p - a) - w) + (w - (q.1 - a)) := by abel
    have hsq : ‖(p - a) - w‖ ^ 2 ≤ ‖p - q.1‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real, horth _ hdiffS, mul_zero, add_zero]
      linarith [sq_nonneg ‖w - (q.1 - a)‖]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((p - a) - w), norm_nonneg (p - q.1)]

private lemma continuous_multiset_map_sum {α β : Type*} [TopologicalSpace α]
    (P : Multiset β) (f : β → α → ℝ) (hf : ∀ b, Continuous (f b)) :
    Continuous fun x ↦ (P.map fun b ↦ f b x).sum := by
  induction P using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a).add ih

/-- Every finite multiset `P` in `ℝ^d` admits an optimal $(j, k)$-projective clustering shape
`Fstar ∈ projectiveShapes d j k` minimizing `multisetCost P F` (for `j ≤ d`, `1 ≤ k`, `z > 0`). -/
theorem exists_optimal_projectiveShape {d j k : ℕ} (hjd : j ≤ d) (hk : 1 ≤ k) {z : ℝ}
    (hz : 0 < z) (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    ∃ Fstar ∈ projectiveShapes d j k,
      ∀ F ∈ projectiveShapes d j k,
        (projectiveClusteringProblem d j k hk z hz).multisetCost P Fstar ≤
          (projectiveClusteringProblem d j k hk z hz).multisetCost P F := by
  set prob := projectiveClusteringProblem d j k hk z hz
  let R : ℝ := (P.map fun p ↦ ‖p‖).sum + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ (P.map fun p ↦ ‖p‖).sum := Multiset.sum_nonneg fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩; exact norm_nonneg p
    linarith
  have hp_le_R : ∀ p ∈ P, ‖p‖ ≤ R := fun p hp ↦ by
    have hmem : ‖p‖ ∈ P.map fun q ↦ ‖q‖ := Multiset.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
    have ht_nonneg : 0 ≤ t.sum := Multiset.sum_nonneg fun x hx ↦ by
      have hx' : x ∈ P.map fun q ↦ ‖q‖ := ht ▸ Multiset.mem_cons_of_mem hx
      rcases Multiset.mem_map.mp hx' with ⟨q, _, rfl⟩
      exact norm_nonneg q
    have : (P.map fun q ↦ ‖q‖).sum = ‖p‖ + t.sum := by rw [ht, Multiset.sum_cons]
    linarith
  let K : Set ((Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    {x | Orthonormal ℝ x.1 ∧ ‖x.2‖ ≤ 2 * R}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {U : Fin j → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ U} := by
      have heq : {U : Fin j → EuclideanSpace ℝ (Fin d) | Orthonormal ℝ U} =
          (⋂ r : Fin j, {U | ‖U r‖ = 1}) ∩
            (⋂ r : Fin j, ⋂ s : Fin j, ⋂ (_ : r ≠ s), {U | ⟪U r, U s⟫_ℝ = 0}) := by
        ext U
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, orthonormal_iff_ite]
        constructor
        · intro h
          refine ⟨fun r ↦ ?_, fun r s hrs ↦ by simpa [hrs] using h r s⟩
          have hrr := h r r
          simp only [↓reduceIte, real_inner_self_eq_norm_sq] at hrr
          nlinarith [norm_nonneg (U r)]
        · rintro ⟨h1, h2⟩ r s
          split_ifs with hrs
          · subst hrs; rw [real_inner_self_eq_norm_sq, h1 r, one_pow]
          · exact h2 r s hrs
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun r ↦ isClosed_eq (continuous_apply r).norm continuous_const)
        (isClosed_iInter fun r ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
          isClosed_eq ((continuous_apply r).inner (continuous_apply s)) continuous_const)
    have h2 : IsClosed {a : EuclideanSpace ℝ (Fin d) | ‖a‖ ≤ 2 * R} :=
      isClosed_le continuous_norm continuous_const
    exact (h1.preimage continuous_fst).inter (h2.preimage continuous_snd)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max 1 (2 * R), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, le_trans hx.2 (le_max_right _ _)⟩
    rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
    intro r
    rw [hx.1.1 r]
    exact le_max_left _ _
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_ne : K.Nonempty := by
    refine ⟨(fun r : Fin j ↦ EuclideanSpace.basisFun (Fin d) ℝ ⟨r.val, lt_of_lt_of_le r.isLt hjd⟩,
      0), ?_, by simp; linarith⟩
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp
      (fun r : Fin j ↦ (⟨r.val, lt_of_lt_of_le r.isLt hjd⟩ : Fin d))
      (fun r s h ↦ Fin.ext (congrArg (Fin.val (n := d)) h))
  let Kk : Set (Fin k → (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    Set.pi Set.univ fun _ ↦ K
  have hKk_compact : IsCompact Kk := isCompact_univ_pi fun _ ↦ hK_compact
  have hKk_ne : Kk.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    exact ⟨fun _ ↦ x₀, fun _ _ ↦ hx₀⟩
  let flatDist (x : (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ‖(p - x.2) - ∑ r : Fin j, ⟪x.1 r, p - x.2⟫_ℝ • x.1 r‖ ^ z
  have hflatDist_cont : ∀ p, Continuous (fun x ↦ flatDist x p) := fun p ↦ by
    refine Continuous.rpow ?_ continuous_const (fun _ ↦ Or.inr hz)
    refine Continuous.norm ((continuous_const.sub continuous_snd).sub ?_)
    have hsum : ∀ s : Finset (Fin j), Continuous fun
        x : (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        ∑ r ∈ s, ⟪x.1 r, p - x.2⟫_ℝ • x.1 r := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        have h1 : Continuous fun x :
            (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
            ⟪x.1 a, p - x.2⟫_ℝ • x.1 a := by
          have ha_cont : Continuous fun x :
              (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ x.1 a :=
            (continuous_apply a).comp continuous_fst
          have hp_cont : Continuous fun x :
              (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ p - x.2 :=
            continuous_const.sub continuous_snd
          have hinn : Continuous fun x :
              (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
              ⟪x.1 a, p - x.2⟫_ℝ := ha_cont.inner hp_cont
          exact hinn.smul ha_cont
        exact h1.add ih
    exact hsum Finset.univ
  have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  let obj (X : Fin k → (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
    (P.map fun p ↦ Finset.univ.inf' hne_k fun i : Fin k ↦ flatDist (X i) p).sum
  have hobj_cont : Continuous obj := by
    have hpt_cont : ∀ p, Continuous (fun X : Fin k → _ ↦
        Finset.univ.inf' hne_k fun i : Fin k ↦ flatDist (X i) p) := fun p ↦ by
      have hterm : ∀ i : Fin k, Continuous (fun X : Fin k → _ ↦ flatDist (X i) p) := fun i ↦
        (hflatDist_cont p).comp (continuous_apply i)
      have hgen : ∀ (s : Finset (Fin k)) (hs : s.Nonempty),
          Continuous (fun X : Fin k → _ ↦ s.inf' hs fun i ↦ flatDist (X i) p) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
        | insert a t ha ih =>
          intro _
          by_cases ht : t.Nonempty
          · have : (fun X : Fin k → _ ↦ (insert a t).inf' (Finset.insert_nonempty a t)
                fun i ↦ flatDist (X i) p) =
                fun X ↦ min (flatDist (X a) p) (t.inf' ht fun i ↦ flatDist (X i) p) := by
              ext X; exact Finset.inf'_insert (f := fun i ↦ flatDist (X i) p) ht
            rw [this]
            exact (hterm a).min (ih ht)
          · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
            subst hte
            have hsing : (fun X : Fin k → _ ↦
                (insert a (∅ : Finset (Fin k))).inf' (Finset.insert_nonempty a ∅)
                  fun i ↦ flatDist (X i) p) = fun X ↦ flatDist (X a) p := by
              ext X
              exact Finset.inf'_singleton (b := a) (f := fun i ↦ flatDist (X i) p)
            rw [hsing]
            exact hterm a
      exact hgen Finset.univ hne_k
    exact continuous_multiset_map_sum P _ hpt_cont
  obtain ⟨Xstar, hXstarK, hXstarMin⟩ := hKk_compact.exists_isMinOn hKk_ne hobj_cont.continuousOn
  let mkFlat (x : (Fin j → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
      AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    AffineSubspace.mk' x.2 (Submodule.span ℝ (Set.range x.1))
  have hmkFlat_isKFlat : ∀ x ∈ K, (mkFlat x).IsKFlat j := fun x hx ↦ by
    rw [AffineSubspace.isKFlat_iff_finrank]
    refine ⟨AffineSubspace.mk'_nonempty _ _, ?_⟩
    rw [AffineSubspace.direction_mk']
    simpa only [Fintype.card_fin] using finrank_span_eq_card hx.1.linearIndependent
  have hobj_eq_cost : ∀ X ∈ Kk,
      obj X = prob.multisetCost P (⋃ i : Fin k, (mkFlat (X i) : Set _)) := by
    intro X hXK
    rw [prob.multisetCost_eq_sum]
    dsimp only [obj]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p _ ↦ ?_)
    rw [pointShapeDist_projectiveShapes_eq_inf' hk hz p (fun i ↦ mkFlat (X i))
      (fun i ↦ hmkFlat_isKFlat (X i) (hXK i (Set.mem_univ i)))]
    refine Finset.inf'_congr hne_k rfl fun i _ ↦ ?_
    rw [infDist_mk'_span_orthonormal (hXK i (Set.mem_univ i)).1]
  have hFstar_mem : (⋃ i : Fin k, (mkFlat (Xstar i) : Set _)) ∈ projectiveShapes d j k :=
    mem_projectiveShapes_iff.mpr
      ⟨fun i ↦ mkFlat (Xstar i), fun i ↦ hmkFlat_isKFlat (Xstar i) (hXstarK i (Set.mem_univ i)),
        rfl⟩
  refine ⟨⋃ i : Fin k, (mkFlat (Xstar i) : Set _), hFstar_mem, ?_⟩
  intro F hF
  rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
  rw [← hobj_eq_cost Xstar hXstarK]
  have hrep : ∀ i : Fin k, ∃ x ∈ K, ∀ p ∈ P,
      flatDist x p ≤ (Metric.infDist p (H i : Set (EuclideanSpace ℝ (Fin d)))) ^ z := by
    intro i
    let b_i := (stdOrthonormalBasis ℝ (H i).direction).reindex (finCongr (hH i).finrank_direction)
    let U_i : Fin j → EuclideanSpace ℝ (Fin d) := fun r ↦ (b_i r : EuclideanSpace ℝ (Fin d))
    have hU_i : Orthonormal ℝ U_i := b_i.orthonormal.comp id Function.injective_id
    have hspan_i : Submodule.span ℝ (Set.range U_i) = (H i).direction := by
      have h1 : Submodule.span ℝ (Set.range (fun r ↦ b_i r)) = ⊤ := b_i.toBasis.span_eq
      apply le_antisymm
      · exact Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact (b_i r).2)
      · intro v hv
        have hv' : (⟨v, hv⟩ : (H i).direction) ∈ Submodule.span ℝ (Set.range fun r ↦ b_i r) := by
          rw [h1]; trivial
        have hmap := Submodule.apply_mem_span_image_of_mem_span (H i).direction.subtype hv'
        have himg : (H i).direction.subtype '' Set.range (fun r ↦ b_i r) = Set.range U_i := by
          ext y; simp [U_i]
        rwa [himg] at hmap
    obtain ⟨a₀, ha₀H, _, ha₀_dist⟩ := exists_nearest_powEuclideanDist hz
      (0 : EuclideanSpace ℝ (Fin d)) (hH i).nonempty
      (AffineSubspace.isClosed_of_finiteDimensional (H i))
    have hHi_eq : H i = AffineSubspace.mk' a₀ (Submodule.span ℝ (Set.range U_i)) := by
      rw [hspan_i]
      exact (AffineSubspace.mk'_eq ha₀H).symm
    by_cases ha₀_le : ‖a₀‖ ≤ 2 * R
    · refine ⟨(U_i, a₀), ⟨hU_i, ha₀_le⟩, fun p _ ↦ le_of_eq ?_⟩
      rw [hHi_eq, infDist_mk'_span_orthonormal hU_i]
    · refine ⟨(U_i, 0), ⟨hU_i, by simp; linarith⟩, fun p hp ↦ ?_⟩
      apply Real.rpow_le_rpow (norm_nonneg _) _ hz.le
      rw [hHi_eq, infDist_mk'_span_orthonormal hU_i]
      have hproj_a₀ : ∑ r : Fin j, ⟪U_i r, a₀⟫_ℝ • U_i r = 0 := by
        have ha₀_orth : ∀ r : Fin j, ⟪U_i r, a₀⟫_ℝ = 0 := fun r ↦ by
          by_contra hne
          set t := -⟪U_i r, a₀⟫_ℝ
          have hmem : a₀ + t • U_i r ∈ H i := by
            rw [hHi_eq, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
          have hle : dist (0 : EuclideanSpace ℝ (Fin d)) a₀ ≤ dist 0 (a₀ + t • U_i r) := by
            rw [ha₀_dist]
            exact Metric.infDist_le_dist_of_mem hmem
          rw [dist_zero_left, dist_zero_left] at hle
          have hsq : ‖a₀ + t • U_i r‖ ^ 2 = ‖a₀‖ ^ 2 - ⟪U_i r, a₀⟫_ℝ ^ 2 := by
            rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hU_i.1 r, mul_one,
              inner_smul_right, sq_abs]
            dsimp only [t]
            rw [real_inner_comm a₀ (U_i r)]
            ring
          have hpos_sq : 0 < ⟪U_i r, a₀⟫_ℝ ^ 2 := sq_pos_of_ne_zero hne
          nlinarith [norm_nonneg a₀, norm_nonneg (a₀ + t • U_i r)]
        simp [ha₀_orth]
      have hdecomp : (p - a₀) - ∑ r : Fin j, ⟪U_i r, p - a₀⟫_ℝ • U_i r =
          ((p - 0) - ∑ r : Fin j, ⟪U_i r, p - 0⟫_ℝ • U_i r) - a₀ := by
        have hlin : ∑ r : Fin j, ⟪U_i r, p - a₀⟫_ℝ • U_i r =
            (∑ r : Fin j, ⟪U_i r, p⟫_ℝ • U_i r) - ∑ r : Fin j, ⟪U_i r, a₀⟫_ℝ • U_i r := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [inner_sub_right, sub_smul]
        rw [hlin, hproj_a₀, sub_zero, sub_zero]
        abel
      have hnorm_p0 : ‖(p - 0) - ∑ r : Fin j, ⟪U_i r, p - 0⟫_ℝ • U_i r‖ ≤ ‖p‖ := by
        have h1 : ‖p - ∑ r : Fin j, ⟪U_i r, p⟫_ℝ • U_i r‖ ^ 2 ≤ ‖p‖ ^ 2 := by
          have hsum_orth : ⟪p - ∑ r : Fin j, ⟪U_i r, p⟫_ℝ • U_i r,
              ∑ r : Fin j, ⟪U_i r, p⟫_ℝ • U_i r⟫_ℝ = 0 := by
            rw [inner_sum]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            rw [inner_smul_right, inner_sub_left, sum_inner]
            have : ∑ s : Fin j, ⟪⟪U_i s, p⟫_ℝ • U_i s, U_i r⟫_ℝ = ⟪p, U_i r⟫_ℝ := by
              simp_rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp hU_i,
                mul_ite, mul_one, mul_zero]
              simp [real_inner_comm]
            rw [this, sub_self, mul_zero]
          have hp_eq : p = (p - ∑ r : Fin j, ⟪U_i r, p⟫_ℝ • U_i r) +
              ∑ r : Fin j, ⟪U_i r, p⟫_ℝ • U_i r := by abel
          conv_rhs => rw [hp_eq]
          rw [norm_add_sq_real, hsum_orth, mul_zero, add_zero]
          linarith [sq_nonneg ‖∑ r : Fin j, ⟪U_i r, p⟫_ℝ • U_i r‖]
        simp only [sub_zero]
        nlinarith [norm_nonneg (p - ∑ r : Fin j, ⟪U_i r, p⟫_ℝ • U_i r), norm_nonneg p]
      have htri := norm_sub_norm_le a₀ ((p - 0) - ∑ r : Fin j, ⟪U_i r, p - 0⟫_ℝ • U_i r)
      rw [norm_sub_rev a₀] at htri
      dsimp only
      rw [hdecomp]
      have ha₀_gt : 2 * R < ‖a₀‖ := not_le.mp ha₀_le
      have hpR := hp_le_R p hp
      linarith
  choose X hXK hXle using hrep
  have hXKk : X ∈ Kk := fun i _ ↦ hXK i
  calc obj Xstar
      ≤ obj X := hXstarMin hXKk
    _ ≤ prob.multisetCost P (⋃ i : Fin k, (H i : Set _)) := by
        rw [prob.multisetCost_eq_sum]
        dsimp only [obj]
        refine multiset_map_sum_le_sum P _ _ fun p hp ↦ ?_
        rw [pointShapeDist_projectiveShapes_eq_inf' hk hz p H hH]
        rw [Finset.le_inf'_iff]
        intro i _
        exact le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (hXle i p hp)

end OptimalShape

end Papers.arxiv_1209_4893
