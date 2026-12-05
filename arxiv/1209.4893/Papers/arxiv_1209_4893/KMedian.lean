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

import CslibFrontier.MachineLearning.PACLearning.AgnosticVCSharp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_1209_4893.CoresetSensitivity
import Papers.arxiv_1209_4893.DimensionReduction
import Papers.arxiv_1209_4893.WarrenShattering

/-!
# Total Sensitivity and Coresets for $k$-Median / $k$-Means Clustering (Section 5)

This module formalizes Section 5 of Varadarajan and Xiao, *On the Sensitivity of Shape Fitting
Problems* (`arXiv:1209.4893`, `main.tex:397-419`):

1. **Theorem 5** (`thm:kmediants`, `main.tex:399-407`): for $(0, k)$-projective clustering with
   the $z$-th power of Euclidean distance, the total sensitivity satisfies
   $\mathfrak{S}_n \le 2^{2 z - 1} k + 2^{z - 1}$ for $z \ge 1$ and $\mathfrak{S}_n \le 2 k + 1$
   for $0 < z < 1$ (in particular, $\le 2 k + 1$ for $k$-median at $z = 1$ and $\le 8 k + 2$ for
   $k$-means at $z = 2$).
2. **Theorem 6** (`main.tex:414-416`): for every $z > 0$, there exists a constant $C(z) > 0$
   such that every finite instance $P \subset \mathbb{R}^d$ ($d \ge 1, k \ge 1$) and every
   $\epsilon > 0$ admits a positively-weighted $\epsilon$-coreset $(S, w)$ of size at most
   $C(z) \cdot k^3 d \epsilon^{-2}$ (with **no** $\log k$ factor, achieved by decomposing each
   optimal cluster into an inner ball of radius $\Theta((\ln(4k) \cdot r_i)^{1/z})$ and an outer
   ring of total sensitivity $O_z(k / \ln(4k))$).
-/

namespace Papers.arxiv_1209_4893

public section

open MeasureTheory Cslib.MachineLearning.PACLearning
open scoped ENNReal

/-! ### Theorem 5: Total Sensitivity of $(0, k)$-Projective Clustering -/

section Theorem5

/-- Grouping a multiset sum over its support finset with multiplicities. -/
private lemma multiset_map_sum_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (P : Multiset α) (f : α → ℝ) :
    (P.map f).sum = ∑ q ∈ P.toFinset, (P.count q : ℝ) * f q := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases ha : a ∈ s
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp [Multiset.mem_toFinset, ha]
      rw [hto]
      have ha_fin : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.add_sum_erase _ _ ha_fin, ← Finset.add_sum_erase _ _ ha_fin]
      have hrest : ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℝ) * f x =
          ∑ x ∈ s.toFinset.erase a, (s.count x : ℝ) * f x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self]
      push_cast
      ring
    · have ha_not : a ∉ s.toFinset := by simpa [Multiset.mem_toFinset] using ha
      have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp [Multiset.mem_toFinset]
      rw [hto, Finset.sum_insert ha_not, Multiset.count_cons_self,
        Multiset.count_eq_zero_of_notMem ha]
      have hrest : ∑ x ∈ s.toFinset, ((a ::ₘ s).count x : ℝ) * f x =
          ∑ x ∈ s.toFinset, (s.count x : ℝ) * f x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ ha_not (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [hrest]
      push_cast
      ring

/-- Total sensitivity of any multiset is bounded by the number of distinct points in its support. -/
private lemma multisetTotalSensitivity_le_card_support {d : ℕ} (prob : ShapeFittingProblem d)
    (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    prob.multisetTotalSensitivity P ≤ (P.toFinset.card : ℝ) := by
  classical
  rw [prob.multisetTotalSensitivity_eq_sum, multiset_map_sum_eq_toFinset_sum]
  have hterm : ∀ q ∈ P.toFinset, (P.count q : ℝ) * prob.multisetSensitivity P q ≤ 1 := by
    intro q hq
    have hqP : q ∈ P := Multiset.mem_toFinset.mp hq
    have hcnt_pos : (0 : ℝ) < (P.count q : ℝ) :=
      Nat.cast_pos.mpr (Multiset.count_pos.mpr hqP)
    have hsens : prob.multisetSensitivity P q ≤ (P.count q : ℝ)⁻¹ := by
      refine prob.multisetSensitivity_le (inv_nonneg.mpr hcnt_pos.le) fun F _ ↦ ?_
      rw [prob.multisetCost_eq_sum, multiset_map_sum_eq_toFinset_sum]
      have hsingle : (P.count q : ℝ) * prob.pointShapeDist q F ≤
          ∑ x ∈ P.toFinset, (P.count x : ℝ) * prob.pointShapeDist x F :=
        Finset.single_le_sum (f := fun x ↦ (P.count x : ℝ) * prob.pointShapeDist x F)
          (fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (prob.pointShapeDist_nonneg x F)) hq
      exact (le_inv_mul_iff₀ hcnt_pos).mpr hsingle
    calc (P.count q : ℝ) * prob.multisetSensitivity P q
        ≤ (P.count q : ℝ) * (P.count q : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hsens hcnt_pos.le
      _ = 1 := mul_inv_cancel₀ hcnt_pos.ne'
  calc ∑ q ∈ P.toFinset, (P.count q : ℝ) * prob.multisetSensitivity P q
      ≤ ∑ _q ∈ P.toFinset, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = (P.toFinset.card : ℝ) := by simp

/-- Projected multiset onto a $k$-point shape has total sensitivity at most $k$. -/
private lemma multisetTotalSensitivity_proj_kCenters_le {d k : ℕ} (hk : 1 ≤ k) {z : ℝ}
    (hz : 0 < z) (P : Multiset (EuclideanSpace ℝ (Fin d)))
    {Fstar : Set (EuclideanSpace ℝ (Fin d))} (hFstar : Fstar ∈ projectiveShapes d 0 k)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : (projectiveClusteringProblem d 0 k hk z hz).IsProjection Fstar proj) :
    (projectiveClusteringProblem d 0 k hk z hz).multisetTotalSensitivity
      (ShapeFittingProblem.projectMultiset proj P) ≤ (k : ℝ) := by
  classical
  set prob := projectiveClusteringProblem d 0 k hk z hz
  rcases mem_projectiveShapes_iff.mp hFstar with ⟨H, hH, hFstar_eq⟩
  have hcenter : ∀ i : Fin k, ∃ c : EuclideanSpace ℝ (Fin d), (H i : Set _) = {c} := fun i ↦
    AffineSubspace.isKFlat_zero_iff.mp (hH i)
  choose c hc using hcenter
  let C : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image c
  have hsub : (ShapeFittingProblem.projectMultiset proj P).toFinset ⊆ C := by
    intro q hq
    rw [Multiset.mem_toFinset, ShapeFittingProblem.projectMultiset_eq_map] at hq
    rcases Multiset.mem_map.mp hq with ⟨p, _, rfl⟩
    have hmem : proj p ∈ Fstar := (prob.isProjection_iff.mp hproj p).1
    rw [hFstar_eq, Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, hi⟩
    rw [hc i, Set.mem_singleton_iff] at hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
  have hcard : (ShapeFittingProblem.projectMultiset proj P).toFinset.card ≤ k := by
    calc (ShapeFittingProblem.projectMultiset proj P).toFinset.card
        ≤ C.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
  exact (multisetTotalSensitivity_le_card_support prob _).trans (Nat.cast_le.mpr hcard)

/-- **Theorem 5** (`thm:kmediants`, `main.tex:399-407`, $z \ge 1$, multiset form):
total sensitivity for $(0, k)$-projective clustering is at most $2^{2 z - 1} k + 2^{z - 1}$. -/
theorem multisetTotalSensitivity_kMedian_of_ge_one {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 1 ≤ z)
    (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d 0 k hk z
      (lt_of_lt_of_le zero_lt_one hz)).multisetTotalSensitivity P ≤
      (2 : ℝ) ^ (2 * z - 1) * (k : ℝ) + (2 : ℝ) ^ (z - 1) := by
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  set prob := projectiveClusteringProblem d 0 k hk z hzpos
  obtain ⟨Fstar, hFstar_mem, hFstar_opt⟩ :=
    exists_optimal_projectiveShape (Nat.zero_le d) hk hzpos P
  obtain ⟨proj, hproj⟩ := exists_isProjection_projectiveClustering hk hzpos hFstar_mem
  have htri : prob.SatisfiesRelaxedTriangle ((2 : ℝ) ^ (z - 1)) :=
    powEuclideanDist_relaxedTriangle_one_le hk hz
  have hthm3 := totalSensitivity_le_of_proj prob htri
    (fun F hF ↦ hFstar_opt F (by rwa [projectiveClusteringProblem_shapes] at hF)) hproj
  have hproj_le := multisetTotalSensitivity_proj_kCenters_le hk hzpos P hFstar_mem hproj
  have htwo : 2 * ((2 : ℝ) ^ (z - 1)) ^ 2 = (2 : ℝ) ^ (2 * z - 1) := by
    have hsq : ((2 : ℝ) ^ (z - 1)) ^ 2 = (2 : ℝ) ^ (2 * (z - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    rw [hsq, show (2 : ℝ) * (2 : ℝ) ^ (2 * (z - 1)) =
      (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * (z - 1)) by rw [Real.rpow_one],
      ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [htwo] at hthm3
  have hmul := mul_le_mul_of_nonneg_left hproj_le
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * z - 1))
  linarith

/-- **Theorem 5** (`thm:kmediants`, `main.tex:399-407`, $0 < z \le 1$, multiset form):
total sensitivity for $(0, k)$-projective clustering is at most $2 k + 1$. -/
theorem multisetTotalSensitivity_kMedian_of_lt_one {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z ≤ 1) (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d 0 k hk z hz0).multisetTotalSensitivity P ≤ 2 * (k : ℝ) + 1 := by
  set prob := projectiveClusteringProblem d 0 k hk z hz0
  obtain ⟨Fstar, hFstar_mem, hFstar_opt⟩ :=
    exists_optimal_projectiveShape (Nat.zero_le d) hk hz0 P
  obtain ⟨proj, hproj⟩ := exists_isProjection_projectiveClustering hk hz0 hFstar_mem
  have htri : prob.SatisfiesRelaxedTriangle 1 :=
    powEuclideanDist_relaxedTriangle_lt_one hk hz0 hz1
  have hthm3 := totalSensitivity_le_of_proj prob htri
    (fun F hF ↦ hFstar_opt F (by rwa [projectiveClusteringProblem_shapes] at hF)) hproj
  have hproj_le := multisetTotalSensitivity_proj_kCenters_le hk hz0 P hFstar_mem hproj
  linarith

/-- **Theorem 5** (`thm:kmediants`, `main.tex:399-407`, $z \ge 1$, `Finset` form). -/
theorem totalSensitivity_kMedian_of_ge_one {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 1 ≤ z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d 0 k hk z (lt_of_lt_of_le zero_lt_one hz)).totalSensitivity P ≤
      (2 : ℝ) ^ (2 * z - 1) * (k : ℝ) + (2 : ℝ) ^ (z - 1) := by
  simpa only [ShapeFittingProblem.totalSensitivity_eq_multisetTotalSensitivity] using
    multisetTotalSensitivity_kMedian_of_ge_one hk hz P.val

/-- **Theorem 5** (`thm:kmediants`, `main.tex:399-407`, $0 < z \le 1$, `Finset` form). -/
theorem totalSensitivity_kMedian_of_lt_one {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z ≤ 1) (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d 0 k hk z hz0).totalSensitivity P ≤ 2 * (k : ℝ) + 1 := by
  simpa only [ShapeFittingProblem.totalSensitivity_eq_multisetTotalSensitivity] using
    multisetTotalSensitivity_kMedian_of_lt_one hk hz0 hz1 P.val

/-- **Theorem 5** (`main.tex:406`, $k$-median at $z = 1$):
total sensitivity is at most $2 k + 1$. -/
theorem totalSensitivity_kMedian_one {d k : ℕ} (hk : 1 ≤ k)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d 0 k hk 1 zero_lt_one).totalSensitivity P ≤ 2 * (k : ℝ) + 1 :=
  totalSensitivity_kMedian_of_lt_one hk zero_lt_one le_rfl P

/-- **Theorem 5** (`main.tex:406`, $k$-means at $z = 2$): total sensitivity is at most $8 k + 2$. -/
theorem totalSensitivity_kMeans {d k : ℕ} (hk : 1 ≤ k)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d 0 k hk 2 (by norm_num)).totalSensitivity P ≤
      8 * (k : ℝ) + 2 := by
  have h := totalSensitivity_kMedian_of_ge_one hk (by norm_num : (1 : ℝ) ≤ 2) P
  have h23 : (2 : ℝ) ^ (2 * (2 : ℝ) - 1) = 8 := by norm_num
  have h21 : (2 : ℝ) ^ ((2 : ℝ) - 1) = 2 := by norm_num
  rw [h23, h21] at h
  exact h

/-- **Theorem 5** (`thm:kmediants`, `main.tex:403`, $z \ge 1$, `totalSensitivityFn` form). -/
theorem totalSensitivityFn_kMedian_of_ge_one {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 1 ≤ z)
    (n : ℕ) :
    (projectiveClusteringProblem d 0 k hk z (lt_of_lt_of_le zero_lt_one hz)).totalSensitivityFn n ≤
      (2 : ℝ) ^ (2 * z - 1) * (k : ℝ) + (2 : ℝ) ^ (z - 1) :=
  ShapeFittingProblem.totalSensitivityFn_le _ (by positivity) fun P _ ↦
    totalSensitivity_kMedian_of_ge_one hk hz P

/-- **Theorem 5** (`thm:kmediants`, `main.tex:404`, $0 < z \le 1$, `totalSensitivityFn` form). -/
theorem totalSensitivityFn_kMedian_of_lt_one {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz0 : 0 < z)
    (hz1 : z ≤ 1) (n : ℕ) :
    (projectiveClusteringProblem d 0 k hk z hz0).totalSensitivityFn n ≤ 2 * (k : ℝ) + 1 :=
  ShapeFittingProblem.totalSensitivityFn_le _ (by positivity) fun P _ ↦
    totalSensitivity_kMedian_of_lt_one hk hz0 hz1 P

/-- **Theorem 5** (`main.tex:406`, $k$-median `totalSensitivityFn` form). -/
theorem totalSensitivityFn_kMedian_one {d k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (projectiveClusteringProblem d 0 k hk 1 zero_lt_one).totalSensitivityFn n ≤ 2 * (k : ℝ) + 1 :=
  totalSensitivityFn_kMedian_of_lt_one hk zero_lt_one le_rfl n

/-- **Theorem 5** (`main.tex:406`, $k$-means `totalSensitivityFn` form). -/
theorem totalSensitivityFn_kMeans {d k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (projectiveClusteringProblem d 0 k hk 2 (by norm_num)).totalSensitivityFn n ≤
      8 * (k : ℝ) + 2 :=
  ShapeFittingProblem.totalSensitivityFn_le _ (by positivity) fun P _ ↦
    totalSensitivity_kMeans hk P

end Theorem5

/-! ### Theorem 6: Exact $O_z(k^3 d \epsilon^{-2})$ $\epsilon$-Coreset for $(0, k)$-Clustering -/

section Theorem6

/-- For every $k \ge 1$, $1 < \ln(4 k)$. -/
private lemma one_lt_log_four_mul {k : ℕ} (hk : 1 ≤ k) : 1 < Real.log (4 * (k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hexp : Real.exp 1 < 4 * (k : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (4 * (k : ℝ)) := Real.log_lt_log (Real.exp_pos 1) hexp

/-- For every $k \ge 1$, $(\ln(4 k))^3 \le 108 k$. -/
private lemma log_four_mul_cube_le {k : ℕ} (hk : 1 ≤ k) :
    (Real.log (4 * (k : ℝ))) ^ 3 ≤ 108 * (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let u : ℝ := (4 * (k : ℝ)) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u ^ 3 = 4 * (k : ℝ) := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlog_eq : Real.log (4 * (k : ℝ)) = 3 * Real.log u := by
    rw [← hu3, Real.log_pow]
    push_cast
    rfl
  have hlog_le : Real.log (4 * (k : ℝ)) ≤ 3 * u := by
    rw [hlog_eq]
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hlog_nn : 0 ≤ Real.log (4 * (k : ℝ)) := (one_lt_log_four_mul hk).le.trans' zero_le_one
  calc (Real.log (4 * (k : ℝ))) ^ 3
      ≤ (3 * u) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_le 3
    _ = 27 * u ^ 3 := by ring
    _ = 27 * (4 * (k : ℝ)) := by rw [hu3]
    _ = 108 * (k : ℝ) := by ring

/-- Mean value bound on $t \mapsto t^z$ for $z \ge 1$ and $0 \le a \le b$:
$b^z - a^z \le z b^{z - 1} (b - a)$. -/
private lemma rpow_sub_rpow_le_of_ge_one {a b z : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hz : 1 ≤ z) :
    b ^ z - a ^ z ≤ z * b ^ (z - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ z) (Set.Icc a b) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
    have hderiv : ∀ c ∈ Set.Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ z) (z * c ^ (z - 1)) c := by
      intro c hc
      have hcpos : 0 < c := lt_of_le_of_lt ha hc.1
      exact Real.hasDerivAt_rpow_const (Or.inl hcpos.ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ z)
      (fun t ↦ z * t ^ (z - 1)) hlt hcont hderiv
    have hc_nn : 0 ≤ c := ha.trans hc.1.le
    have hpow_le : c ^ (z - 1) ≤ b ^ (z - 1) :=
      Real.rpow_le_rpow hc_nn hc.2.le (by linarith)
    have hsub_pos : 0 < b - a := sub_pos.mpr hlt
    have heq : b ^ z - a ^ z = z * c ^ (z - 1) * (b - a) := by
      have h1 := (eq_div_iff hsub_pos.ne').mp hslope
      linarith
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (by linarith)) hsub_pos.le

/-- Elementary Young-type inequality for $x, y \ge 0$ and $z \ge 1$:
$x y^{z - 1} \le x^z + y^z$. -/
private lemma mul_rpow_pred_le_rpow_add {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z) :
    x * y ^ (z - 1) ≤ x ^ z + y ^ z := by
  have hzpos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  by_cases hxy : x ≤ y
  · rcases eq_or_lt_of_le hy with rfl | hypos
    · have hx0 : x = 0 := le_antisymm hxy hx
      rw [hx0, zero_mul]
      positivity
    · have hy_mul : y * y ^ (z - 1) = y ^ z := by
        conv_lhs => arg 1; rw [← Real.rpow_one y]
        rw [← Real.rpow_add hypos]
        congr 1; ring
      calc x * y ^ (z - 1)
          ≤ y * y ^ (z - 1) :=
            mul_le_mul_of_nonneg_right hxy (Real.rpow_nonneg hy (z - 1))
        _ = y ^ z := hy_mul
        _ ≤ x ^ z + y ^ z := le_add_of_nonneg_left (Real.rpow_nonneg hx z)
  · have hyx : y ≤ x := (not_le.mp hxy).le
    have hxpos : 0 < x := lt_of_le_of_lt hy (not_le.mp hxy)
    have hx_mul : x * x ^ (z - 1) = x ^ z := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hxpos]
      congr 1; ring
    have hpow_le : y ^ (z - 1) ≤ x ^ (z - 1) := Real.rpow_le_rpow hy hyx (by linarith)
    calc x * y ^ (z - 1)
        ≤ x * x ^ (z - 1) := mul_le_mul_of_nonneg_left hpow_le hx
      _ = x ^ z := hx_mul
      _ ≤ x ^ z + y ^ z := le_add_of_nonneg_right (Real.rpow_nonneg hy z)

/-- Importance-sampling additive approximation on any subset $Q$ given a pointwise upper bound
$\mathrm{dist}(p, F) \le s(p) \cdot M(F)$ and a weighted-range VC-dimension bound $v$. -/
private lemma exists_weighted_approx_of_bound {d : ℕ} (prob : ShapeFittingProblem d)
    (Q : Finset (EuclideanSpace ℝ (Fin d)))
    (s : EuclideanSpace ℝ (Fin d) → ℝ) (hs_nonneg : ∀ p ∈ Q, 0 ≤ s p)
    (M : Set (EuclideanSpace ℝ (Fin d)) → ℝ) (hM_nonneg : ∀ F ∈ prob.shapes, 0 ≤ M F)
    (hs_bound : ∀ p ∈ Q, ∀ F ∈ prob.shapes, prob.pointShapeDist p F ≤ s p * M F)
    {v : ℕ}
    (hv : ∀ W : Finset Q, SetShatters
      (prob.rangeConceptClass Q (fun p ↦ if s p = 0 then 0 else (s p)⁻¹)) ↑W → W.card ≤ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      S ⊆ Q ∧ (∀ p ∈ S, 0 ≤ w p) ∧
      (S.card : ℝ) ≤ (16384 * (v : ℝ) + 96) * ((∑ p ∈ Q, s p) / ε) ^ 2 + 1 ∧
      ∀ F ∈ prob.shapes, |prob.weightedCost S w F - prob.setCost Q F| ≤ ε * M F := by
  classical
  set T : ℝ := ∑ p ∈ Q, s p
  have hT_nonneg : 0 ≤ T := Finset.sum_nonneg hs_nonneg
  rcases eq_or_lt_of_le hT_nonneg with hT0 | hTpos
  · have hs0 : ∀ p ∈ Q, s p = 0 := fun p hp ↦
      (Finset.sum_eq_zero_iff_of_nonneg hs_nonneg).mp hT0.symm p hp
    refine ⟨∅, fun _ ↦ 0, Finset.empty_subset Q,
      fun _ h ↦ absurd h (Finset.notMem_empty _),
      by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity, fun F hF ↦ ?_⟩
    have hcost0 : prob.setCost Q F = 0 := by
      rw [prob.setCost_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ le_antisymm ?_ (prob.pointShapeDist_nonneg p F)
      have h1 := hs_bound p hp F hF
      rw [hs0 p hp, zero_mul] at h1
      exact h1
    rw [prob.weightedCost_eq_sum, Finset.sum_empty, hcost0, sub_self, abs_zero]
    exact mul_nonneg hε.le (hM_nonneg F hF)
  · let w₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ if s p = 0 then 0 else (s p)⁻¹
    let q : Q → ℝ := fun p ↦ s p.1 / T
    have hq_nonneg : ∀ p : Q, 0 ≤ q p := fun p ↦ div_nonneg (hs_nonneg p.1 p.2) hTpos.le
    have hq_sum : ∑ p : Q, q p = 1 := by
      simp only [q, ← Finset.sum_div]
      rw [Finset.sum_coe_sort Q s, div_self hTpos.ne']
    have hq_enn_sum : ∑ p : Q, ENNReal.ofReal (q p) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hq_nonneg p), hq_sum, ENNReal.ofReal_one]
    let _ : MeasurableSpace Q := ⊤
    have _ : MeasurableSingletonClass Q := ⟨fun _ ↦ trivial⟩
    let μ : Measure Q := (PMF.ofFintype (fun p : Q ↦ ENNReal.ofReal (q p)) hq_enn_sum).toMeasure
    have _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
    let m : ℕ := Nat.ceil ((16384 * (v : ℝ) + 96) * (T / ε) ^ 2)
    have htarget_pos : 0 < (16384 * (v : ℝ) + 96) * (T / ε) ^ 2 := by positivity
    have hm_pos : 0 < m := Nat.ceil_pos.mpr htarget_pos
    have hm_ge : (16384 * (v : ℝ) + 96) * (T / ε) ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le : (m : ℝ) ≤ (16384 * (v : ℝ) + 96) * (T / ε) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one htarget_pos.le).le
    have hεT_pos : 0 < ε / T := div_pos hε hTpos
    have hm_cond : 16384 * (v : ℝ) + 96 ≤ (m : ℝ) * (ε / T) ^ 2 := by
      have h1 : (16384 * (v : ℝ) + 96) =
          ((16384 * (v : ℝ) + 96) * (T / ε) ^ 2) * (ε / T) ^ 2 := by
        field_simp [hTpos.ne', hε.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right hm_ge (sq_nonneg _)
    obtain ⟨sample, hsample⟩ := exists_isEpsApprox_sharp μ hv hεT_pos hm_cond
    let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (fun i : Fin m ↦ (sample i).1)
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      (T / (m : ℝ)) * w₀ p * ((Finset.univ.filter fun i : Fin m ↦ (sample i).1 = p).card : ℝ)
    have hS_sub : S ⊆ Q := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact (sample i).2
    have hw_nonneg : ∀ p ∈ S, 0 ≤ w p := fun p hp ↦ by
      have hw0 : 0 ≤ w₀ p := by
        dsimp only [w₀]; split_ifs
        · exact le_rfl
        · exact inv_nonneg.mpr (hs_nonneg p (hS_sub hp))
      positivity
    have hS_card : (S.card : ℝ) ≤ (16384 * (v : ℝ) + 96) * (T / ε) ^ 2 + 1 :=
      le_trans (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))) hm_le
    refine ⟨S, w, hS_sub, hw_nonneg, hS_card, fun F hF ↦ ?_⟩
    let g : Q → ℝ := fun p ↦ w₀ p.1 * prob.pointShapeDist p.1 F
    have hg_bounds : ∀ p : Q, 0 ≤ g p ∧ g p ≤ M F := fun p ↦ by
      dsimp only [g, w₀]
      split_ifs with hs0
      · exact ⟨by simp, by simpa using hM_nonneg F hF⟩
      · have hspos : 0 < s p.1 := lt_of_le_of_ne (hs_nonneg p.1 p.2) (Ne.symm hs0)
        refine ⟨mul_nonneg (inv_nonneg.mpr hspos.le) (prob.pointShapeDist_nonneg p.1 F), ?_⟩
        rw [inv_mul_le_iff₀ hspos]
        exact hs_bound p.1 p.2 F hF
    have hμ_eval : ∀ r : ℝ,
        (μ {p : Q | g p ≤ r}).toReal = ∑ p : Q, if g p ≤ r then q p else 0 := by
      intro r
      rw [PMF.toMeasure_apply_fintype]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.ofFintype_apply]
      have hcast : ∑ p : Q, (if g p ≤ r then ENNReal.ofReal (q p) else 0) =
          ∑ p : Q, ENNReal.ofReal (if g p ≤ r then q p else 0) :=
        Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      rw [hcast, ← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by
        split_ifs
        · exact hq_nonneg p
        · exact le_rfl)]
      exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ ↦ by
        split_ifs
        · exact hq_nonneg p
        · exact le_rfl)
    have happrox : ∀ r : ℝ, 0 ≤ r →
        |((Finset.univ.filter fun i : Fin m ↦ g (sample i) ≤ r).card : ℝ) / m -
          ∑ p : Q, if g p ≤ r then q p else 0| ≤ ε / T := by
      intro r hr
      let c : Q → Bool := fun p ↦ decide (g p ≤ r)
      have hc_mem : c ∈ prob.rangeConceptClass Q w₀ :=
        (prob.mem_rangeConceptClass_iff).mpr ⟨F, hF, r, hr, fun p ↦ by simp [c, g]⟩
      have h1 := (hsample c hc_mem).le
      have hset : {z : Q | c z = true} = {p : Q | g p ≤ r} := by ext p; simp [c]
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ c (sample i) = true) =
          (Finset.univ.filter fun i : Fin m ↦ g (sample i) ≤ r) := by ext i; simp [c]
      rw [hset, hfilt, hμ_eval r] at h1
      exact h1
    have hlc :=
      discrete_layer_cake_bound q hq_sum g (hM_nonneg F hF) hg_bounds hm_pos sample happrox
    rw [sub_zero] at hlc
    have hexp_eq : ∑ p : Q, q p * g p = prob.setCost Q F / T := by
      rw [prob.setCost_eq_sum, ← Finset.sum_coe_sort Q (fun p ↦ prob.pointShapeDist p F),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [q, g, w₀]
      split_ifs with hs0
      · have hd0 : prob.pointShapeDist p.1 F = 0 := by
          refine le_antisymm ?_ (prob.pointShapeDist_nonneg p.1 F)
          have h1 := hs_bound p.1 p.2 F hF
          rw [hs0, zero_mul] at h1
          exact h1
        rw [hd0, mul_zero, mul_zero, zero_div]
      · field_simp [hs0, hTpos.ne']
    have hsample_eq : (∑ i : Fin m, g (sample i)) / m = prob.weightedCost S w F / T := by
      rw [prob.weightedCost_eq_sum]
      have hgroup : ∑ p ∈ S, w p * prob.pointShapeDist p F =
          (T / (m : ℝ)) * ∑ i : Fin m, g (sample i) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
          (t := S) (g := fun i : Fin m ↦ (sample i).1)
          (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (f := fun i : Fin m ↦ g (sample i))
        rw [← hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (sample i).1 = p), g (sample i) =
            ((Finset.univ.filter fun i : Fin m ↦ (sample i).1 = p).card : ℝ) *
              (w₀ p * prob.pointShapeDist p F) := by
          have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (sample i).1 = p), g (sample i) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ (sample i).1 = p),
                (w₀ p * prob.pointShapeDist p F) :=
            Finset.sum_congr rfl fun i hi ↦ by
              dsimp only [g]; rw [(Finset.mem_filter.mp hi).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        dsimp only [w]
        ring
      rw [hgroup]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hTpos.ne', hmR]
    rw [hsample_eq, hexp_eq, ← sub_div, abs_div, abs_of_pos hTpos] at hlc
    have hmul := mul_le_mul_of_nonneg_right hlc hTpos.le
    rw [div_mul_cancel₀ _ hTpos.ne'] at hmul
    calc |prob.weightedCost S w F - prob.setCost Q F|
        ≤ ε / T * M F * T := hmul
      _ = ε * M F := by field_simp [hTpos.ne']

/-- Uniform $\eta$-approximation on a finite set $B$: for every shape $F$ whose distances on $B$
lie in $[L, M]$ ($L \ge 0$), the weighted sample approximates `setCost B F` within
$\eta |B| (M - L)$. -/
private lemma exists_uniform_approx_on_ball {d : ℕ} (prob : ShapeFittingProblem d)
    (B : Finset (EuclideanSpace ℝ (Fin d))) {v : ℕ}
    (hv : ∀ W : Finset B, SetShatters (prob.rangeConceptClass B (fun _ ↦ 1)) ↑W → W.card ≤ v)
    {η : ℝ} (hη : 0 < η) :
    ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
      S ⊆ B ∧ (∀ p ∈ S, 0 ≤ w p) ∧
      (S.card : ℝ) ≤ (16384 * (v : ℝ) + 96) / η ^ 2 + 1 ∧
      ∀ F ∈ prob.shapes, ∀ L M : ℝ, 0 ≤ L → L ≤ M →
        (∀ p ∈ B, L ≤ prob.pointShapeDist p F ∧ prob.pointShapeDist p F ≤ M) →
          |prob.weightedCost S w F - prob.setCost B F| ≤ η * (B.card : ℝ) * (M - L) := by
  classical
  by_cases hB : B = ∅
  · subst hB
    refine ⟨∅, fun _ ↦ 0, Finset.empty_subset _, fun _ h ↦ absurd h (Finset.notMem_empty _),
      by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity, fun F _ L M _ _ _ ↦ ?_⟩
    simp [prob.weightedCost_eq_sum, prob.setCost_eq_sum]
  · have hBpos : (0 : ℝ) < (B.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB))
    let q : B → ℝ := fun _ ↦ (B.card : ℝ)⁻¹
    have hq_nonneg : ∀ p : B, 0 ≤ q p := fun _ ↦ inv_nonneg.mpr hBpos.le
    have hq_sum : ∑ p : B, q p = 1 := by
      simp only [q, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_inv_cancel₀ hBpos.ne'
    have hq_enn_sum : ∑ p : B, ENNReal.ofReal (q p) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hq_nonneg p), hq_sum, ENNReal.ofReal_one]
    let _ : MeasurableSpace B := ⊤
    have _ : MeasurableSingletonClass B := ⟨fun _ ↦ trivial⟩
    let μ : Measure B := (PMF.ofFintype (fun p : B ↦ ENNReal.ofReal (q p)) hq_enn_sum).toMeasure
    have _ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
    let m : ℕ := Nat.ceil ((16384 * (v : ℝ) + 96) / η ^ 2)
    have htarget_pos : 0 < (16384 * (v : ℝ) + 96) / η ^ 2 := by positivity
    have hm_pos : 0 < m := Nat.ceil_pos.mpr htarget_pos
    have hm_ge : (16384 * (v : ℝ) + 96) / η ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have hm_le : (m : ℝ) ≤ (16384 * (v : ℝ) + 96) / η ^ 2 + 1 :=
      (Nat.ceil_lt_add_one htarget_pos.le).le
    have hm_cond : 16384 * (v : ℝ) + 96 ≤ (m : ℝ) * η ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hη)).mp hm_ge
    obtain ⟨sample, hsample⟩ := exists_isEpsApprox_sharp μ hv hη hm_cond
    let S : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (fun i : Fin m ↦ (sample i).1)
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      ((B.card : ℝ) / (m : ℝ)) *
        ((Finset.univ.filter fun i : Fin m ↦ (sample i).1 = p).card : ℝ)
    have hS_sub : S ⊆ B := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact (sample i).2
    have hw_nonneg : ∀ p ∈ S, 0 ≤ w p := fun _ _ ↦ by dsimp only [w]; positivity
    have hS_card : (S.card : ℝ) ≤ (16384 * (v : ℝ) + 96) / η ^ 2 + 1 :=
      le_trans (Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))) hm_le
    refine ⟨S, w, hS_sub, hw_nonneg, hS_card, fun F hF L M hL hLM hbounds ↦ ?_⟩
    let g : B → ℝ := fun p ↦ prob.pointShapeDist p.1 F
    have hμ_eval : ∀ r : ℝ,
        (μ {p : B | g p ≤ r}).toReal = ∑ p : B, if g p ≤ r then q p else 0 := by
      intro r
      rw [PMF.toMeasure_apply_fintype]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, PMF.ofFintype_apply]
      have hcast : ∑ p : B, (if g p ≤ r then ENNReal.ofReal (q p) else 0) =
          ∑ p : B, ENNReal.ofReal (if g p ≤ r then q p else 0) :=
        Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      rw [hcast, ← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ by
        split_ifs
        · exact hq_nonneg p
        · exact le_rfl)]
      exact ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ ↦ by
        split_ifs
        · exact hq_nonneg p
        · exact le_rfl)
    have happrox : ∀ r : ℝ, L ≤ r →
        |((Finset.univ.filter fun i : Fin m ↦ g (sample i) ≤ r).card : ℝ) / m -
          ∑ p : B, if g p ≤ r then q p else 0| ≤ η := by
      intro r hrL
      have hr0 : 0 ≤ r := hL.trans hrL
      let c : B → Bool := fun p ↦ decide (g p ≤ r)
      have hc_mem : c ∈ prob.rangeConceptClass B (fun _ ↦ 1) :=
        (prob.mem_rangeConceptClass_iff).mpr ⟨F, hF, r, hr0, fun p ↦ by simp [c, g]⟩
      have h1 := (hsample c hc_mem).le
      have hset : {z : B | c z = true} = {p : B | g p ≤ r} := by ext p; simp [c]
      have hfilt : (Finset.univ.filter fun i : Fin m ↦ c (sample i) = true) =
          (Finset.univ.filter fun i : Fin m ↦ g (sample i) ≤ r) := by ext i; simp [c]
      rw [hset, hfilt, hμ_eval r] at h1
      exact h1
    have hlc := discrete_layer_cake_bound q hq_sum g hLM (fun p ↦ hbounds p.1 p.2) hm_pos sample
      happrox
    have hexp_eq : ∑ p : B, q p * g p = prob.setCost B F / (B.card : ℝ) := by
      rw [prob.setCost_eq_sum, ← Finset.sum_coe_sort B (fun p ↦ prob.pointShapeDist p F),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ ↦ by dsimp only [q, g]; rw [inv_mul_eq_div]
    have hsample_eq : (∑ i : Fin m, g (sample i)) / m =
        prob.weightedCost S w F / (B.card : ℝ) := by
      rw [prob.weightedCost_eq_sum]
      have hgroup : ∑ p ∈ S, w p * prob.pointShapeDist p F =
          ((B.card : ℝ) / (m : ℝ)) * ∑ i : Fin m, g (sample i) := by
        have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
          (t := S) (g := fun i : Fin m ↦ (sample i).1)
          (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (f := fun i : Fin m ↦ g (sample i))
        rw [← hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hconst : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (sample i).1 = p), g (sample i) =
            ((Finset.univ.filter fun i : Fin m ↦ (sample i).1 = p).card : ℝ) *
              prob.pointShapeDist p F := by
          have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (sample i).1 = p), g (sample i) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ (sample i).1 = p),
                prob.pointShapeDist p F :=
            Finset.sum_congr rfl fun i hi ↦ by
              dsimp only [g]; rw [(Finset.mem_filter.mp hi).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        dsimp only [w]
        ring
      rw [hgroup]
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      field_simp [hBpos.ne', hmR]
    rw [hsample_eq, hexp_eq, ← sub_div, abs_div, abs_of_pos hBpos] at hlc
    have hmul := mul_le_mul_of_nonneg_right hlc hBpos.le
    rw [div_mul_cancel₀ _ hBpos.ne'] at hmul
    linarith

/-- Inner-ball oscillation bound: for a cluster $B \subseteq P_i$ with every $p \in B$ satisfying
$\mathrm{dist}(p, c)^z \le T r$ ($T \ge 1, r \ge 0$), letting $K_z = 8$ if $z \le 1$ and
$K_z = 4 (3^z + 2 z 4^z)$ if $z > 1$, there exist $0 \le L \le M$ bracketing
`pointShapeDist · F` on $B$ such that
$\frac{\epsilon}{K_z T} |B| (M - L) \le \frac{\epsilon}{4} (|B| r + \mathrm{cost}(B, F))$. -/
private lemma inner_ball_oscillation_bound {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (c : EuclideanSpace ℝ (Fin d)) {T r ε : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hε : 0 < ε)
    (B : Finset (EuclideanSpace ℝ (Fin d)))
    (hB : ∀ p ∈ B, powEuclideanDist z p c ≤ T * r)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ∈ projectiveShapes d 0 k) :
    let prob := projectiveClusteringProblem d 0 k hk z hz
    let Kz : ℝ := if z ≤ 1 then 8 else 4 * ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z)
    ∃ L M : ℝ, 0 ≤ L ∧ L ≤ M ∧
      (∀ p ∈ B, L ≤ prob.pointShapeDist p F ∧ prob.pointShapeDist p F ≤ M) ∧
      (ε / (Kz * T)) * (B.card : ℝ) * (M - L) ≤
        (ε / 4) * ((B.card : ℝ) * r + prob.setCost B F) := by
  intro prob Kz
  let ρ : ℝ := (T * r) ^ (1 / z)
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hT) hr) _
  have hρz : ρ ^ z = T * r := by
    dsimp only [ρ]
    rw [← Real.rpow_mul (mul_nonneg (zero_le_one.trans hT) hr), one_div_mul_cancel hz.ne',
      Real.rpow_one]
  have hp_dist : ∀ p ∈ B, dist p c ≤ ρ := fun p hp ↦ by
    have h1 : (dist p c) ^ z ≤ ρ ^ z := by
      rw [hρz]; simpa only [powEuclideanDist_apply] using hB p hp
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg z) h1 (by positivity : 0 ≤ 1 / z)
    rw [← Real.rpow_mul dist_nonneg, ← Real.rpow_mul hρ_nn,
      mul_one_div_cancel hz.ne', Real.rpow_one, Real.rpow_one] at h2
    exact h2
  let A : ℝ := Metric.infDist c F
  have hA_nn : 0 ≤ A := Metric.infDist_nonneg
  have hFne : F.Nonempty :=
    prob.shapes_nonempty F (by rw [projectiveClusteringProblem_shapes]; exact hF)
  have hinf_bounds :
      ∀ p ∈ B, max (A - ρ) 0 ≤ Metric.infDist p F ∧ Metric.infDist p F ≤ A + ρ := by
    intro p hp
    have hpc := hp_dist p hp
    have htri1 := Metric.infDist_le_infDist_add_dist (x := p) (y := c) (s := F)
    have htri2 := Metric.infDist_le_infDist_add_dist (x := c) (y := p) (s := F)
    rw [dist_comm c p] at htri2
    exact ⟨max_le (by linarith) Metric.infDist_nonneg, by linarith⟩
  let L : ℝ := (max (A - ρ) 0) ^ z
  let M : ℝ := (A + ρ) ^ z
  have hL_nn : 0 ≤ L := Real.rpow_nonneg (le_max_right _ _) z
  have hLM_base : max (A - ρ) 0 ≤ A + ρ := max_le (by linarith) (by linarith)
  have hLM : L ≤ M := Real.rpow_le_rpow (le_max_right _ _) hLM_base hz.le
  have hbounds : ∀ p ∈ B, L ≤ prob.pointShapeDist p F ∧ prob.pointShapeDist p F ≤ M := fun p hp ↦ by
    rw [pointShapeDist_projectiveClustering_eq hk hz p hF]
    exact ⟨Real.rpow_le_rpow (le_max_right _ _) (hinf_bounds p hp).1 hz.le,
      Real.rpow_le_rpow Metric.infDist_nonneg (hinf_bounds p hp).2 hz.le⟩
  refine ⟨L, M, hL_nn, hLM, hbounds, ?_⟩
  by_cases hz1 : z ≤ 1
  · have hKz : Kz = 8 := ite_eq_left hz1
    rw [hKz]
    have hML : M - L ≤ 2 * (T * r) := by
      have h2z : (2 : ℝ) ^ z ≤ 2 := by
        conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hz1
      have hdiff : (A + ρ) ^ z - (max (A - ρ) 0) ^ z ≤ (2 * ρ) ^ z := by
        by_cases hAρ : A ≤ ρ
        · have hmax0 : max (A - ρ) 0 = 0 := max_eq_right (by linarith)
          rw [hmax0, Real.zero_rpow hz.ne', sub_zero]
          exact Real.rpow_le_rpow (by linarith) (by linarith) hz.le
        · have hmax : max (A - ρ) 0 = A - ρ := max_eq_left (by linarith)
          rw [hmax]
          have hsub := rpow_add_le_add_rpow (by linarith : 0 ≤ A - ρ) (by linarith : 0 ≤ 2 * ρ)
            hz hz1
          have hsum : (A - ρ) + 2 * ρ = A + ρ := by ring
          rw [hsum] at hsub
          linarith
      calc M - L ≤ (2 * ρ) ^ z := hdiff
        _ = (2 : ℝ) ^ z * ρ ^ z := Real.mul_rpow (by norm_num) hρ_nn
        _ = (2 : ℝ) ^ z * (T * r) := by rw [hρz]
        _ ≤ 2 * (T * r) := mul_le_mul_of_nonneg_right h2z (mul_nonneg (zero_le_one.trans hT) hr)
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    calc (ε / (8 * T)) * (B.card : ℝ) * (M - L)
        ≤ (ε / (8 * T)) * (B.card : ℝ) * (2 * (T * r)) :=
          mul_le_mul_of_nonneg_left hML (by positivity)
      _ = (ε / 4) * ((B.card : ℝ) * r) := by field_simp [hTpos.ne']; ring
      _ ≤ (ε / 4) * ((B.card : ℝ) * r + prob.setCost B F) :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (prob.setCost_nonneg B F)) (by positivity)
  · have hzgt : 1 < z := not_le.mp hz1
    have hKz : Kz = 4 * ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z) := ite_eq_right hz1
    rw [hKz]
    have hKz_pos : 0 < 4 * ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z) := by positivity
    have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT
    by_cases hA_small : A ≤ 2 * ρ
    · have hML : M - L ≤ (3 : ℝ) ^ z * (T * r) := by
        calc M - L ≤ M := sub_le_self M hL_nn
          _ = (A + ρ) ^ z := rfl
          _ ≤ (3 * ρ) ^ z := Real.rpow_le_rpow (by linarith) (by linarith) hz.le
          _ = (3 : ℝ) ^ z * ρ ^ z := Real.mul_rpow (by norm_num) hρ_nn
          _ = (3 : ℝ) ^ z * (T * r) := by rw [hρz]
      have hratio : (3 : ℝ) ^ z / ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [show 0 ≤ 2 * z * (4 : ℝ) ^ z by positivity]
      calc (ε / (4 * ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z) * T)) * (B.card : ℝ) * (M - L)
          ≤ (ε / (4 * ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z) * T)) * (B.card : ℝ) *
              ((3 : ℝ) ^ z * (T * r)) :=
            mul_le_mul_of_nonneg_left hML (by positivity)
        _ = ((3 : ℝ) ^ z / ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z)) *
              ((ε / 4) * ((B.card : ℝ) * r)) := by
            field_simp [hTpos.ne', (show (3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z ≠ 0 by positivity)]
        _ ≤ 1 * ((ε / 4) * ((B.card : ℝ) * r)) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (ε / 4) * ((B.card : ℝ) * r) := one_mul _
        _ ≤ (ε / 4) * ((B.card : ℝ) * r + prob.setCost B F) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (prob.setCost_nonneg B F))
              (by positivity)
    · have hA_big : 2 * ρ < A := not_le.mp hA_small
      have hmax : max (A - ρ) 0 = A - ρ := max_eq_left (by linarith)
      have hML_mvt : M - L ≤ 2 * z * (2 * A) ^ (z - 1) * ρ := by
        dsimp only [M, L]
        rw [hmax]
        have h1 := rpow_sub_rpow_le_of_ge_one (by linarith : 0 ≤ A - ρ)
          (by linarith : A - ρ ≤ A + ρ) hzgt.le
        have h2 : (A + ρ) ^ (z - 1) ≤ (2 * A) ^ (z - 1) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
        have hsub : (A + ρ) - (A - ρ) = 2 * ρ := by ring
        rw [hsub] at h1
        calc (A + ρ) ^ z - (A - ρ) ^ z
            ≤ z * (A + ρ) ^ (z - 1) * (2 * ρ) := h1
          _ ≤ z * (2 * A) ^ (z - 1) * (2 * ρ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hz.le) (by linarith)
          _ = 2 * z * (2 * A) ^ (z - 1) * ρ := by ring
      have hρ_le_T : ρ ≤ T * r ^ (1 / z) := by
        dsimp only [ρ]
        rw [Real.mul_rpow (zero_le_one.trans hT) hr]
        have hTpow : T ^ (1 / z) ≤ T := by
          conv_rhs => rw [← Real.rpow_one T]
          exact Real.rpow_le_rpow_of_exponent_le hT ((div_le_one hz).mpr hzgt.le)
        exact mul_le_mul_of_nonneg_right hTpow (Real.rpow_nonneg hr _)
      have hcost_ge : (B.card : ℝ) * (A / 2) ^ z ≤ prob.setCost B F := by
        rw [prob.setCost_eq_sum]
        calc (B.card : ℝ) * (A / 2) ^ z
            = ∑ _p ∈ B, (A / 2) ^ z := by simp
          _ ≤ ∑ p ∈ B, prob.pointShapeDist p F := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hle := (hbounds p hp).1
              dsimp only [L] at hle
              rw [hmax] at hle
              exact (Real.rpow_le_rpow (by linarith) (by linarith : A / 2 ≤ A - ρ) hz.le).trans hle
      have hyoung : r ^ (1 / z) * (A / 2) ^ (z - 1) ≤ r + (A / 2) ^ z := by
        have h1 := mul_rpow_pred_le_rpow_add (Real.rpow_nonneg hr (1 / z))
          (by linarith : 0 ≤ A / 2) hzgt.le
        rw [← Real.rpow_mul hr, one_div_mul_cancel hz.ne', Real.rpow_one] at h1
        exact h1
      have h2A_eq : (2 * A) ^ (z - 1) = (4 : ℝ) ^ (z - 1) * (A / 2) ^ (z - 1) := by
        rw [← Real.mul_rpow (by norm_num) (by linarith)]
        congr 1; ring
      have h4le : (4 : ℝ) ^ (z - 1) ≤ (4 : ℝ) ^ z :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hML_bound : M - L ≤ (2 * z * (4 : ℝ) ^ z * T) * (r + (A / 2) ^ z) := by
        calc M - L ≤ 2 * z * (2 * A) ^ (z - 1) * ρ := hML_mvt
          _ ≤ 2 * z * (2 * A) ^ (z - 1) * (T * r ^ (1 / z)) :=
              mul_le_mul_of_nonneg_left hρ_le_T (by positivity)
          _ = (2 * z * (4 : ℝ) ^ (z - 1) * T) * (r ^ (1 / z) * (A / 2) ^ (z - 1)) := by
              rw [h2A_eq]; ring
          _ ≤ (2 * z * (4 : ℝ) ^ z * T) * (r + (A / 2) ^ z) := by
              have h1 := mul_le_mul_of_nonneg_left hyoung (by positivity :
                0 ≤ 2 * z * (4 : ℝ) ^ (z - 1) * T)
              have h2 : 2 * z * (4 : ℝ) ^ (z - 1) * T ≤ 2 * z * (4 : ℝ) ^ z * T := by
                nlinarith [show 0 ≤ 2 * z * T by positivity]
              exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have hratio : (2 * z * (4 : ℝ) ^ z) / ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [show 0 ≤ (3 : ℝ) ^ z by positivity]
      calc (ε / (4 * ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z) * T)) * (B.card : ℝ) * (M - L)
          ≤ (ε / (4 * ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z) * T)) * (B.card : ℝ) *
              ((2 * z * (4 : ℝ) ^ z * T) * (r + (A / 2) ^ z)) :=
            mul_le_mul_of_nonneg_left hML_bound (by positivity)
        _ = ((2 * z * (4 : ℝ) ^ z) / ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z)) *
              ((ε / 4) * ((B.card : ℝ) * r + (B.card : ℝ) * (A / 2) ^ z)) := by
            field_simp [hTpos.ne', (show (3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z ≠ 0 by positivity)]
        _ ≤ 1 * ((ε / 4) * ((B.card : ℝ) * r + (B.card : ℝ) * (A / 2) ^ z)) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = (ε / 4) * ((B.card : ℝ) * r + (B.card : ℝ) * (A / 2) ^ z) := one_mul _
        _ ≤ (ε / 4) * ((B.card : ℝ) * r + prob.setCost B F) :=
            mul_le_mul_of_nonneg_left (add_le_add le_rfl hcost_ge) (by positivity)

/-- Pure arithmetic helper combining the outer-ring and inner-ball sample size bounds in
Theorem 6 into the `O_z(k^3 d ε^{-2})` coreset size bound. -/
private lemma kMedian_coreset_size_algebra {k : ℕ} {d_r α Kz T ε sumO cardSO : ℝ}
    (hk1 : (1 : ℝ) ≤ (k : ℝ)) (hd1 : 1 ≤ d_r) (hα1 : 1 ≤ α) (hKz : 0 < Kz)
    (hT1 : 1 < T) (hT3 : T ^ 3 ≤ 108 * (k : ℝ)) (hε : 0 < ε) (hεlt1 : ε < 1)
    (hsumO_nn : 0 ≤ sumO) (hsumO_le : sumO ≤ 110 * α ^ 2 * (k : ℝ) / T)
    (hcardSO : cardSO ≤ (262240 * (k : ℝ) * d_r * T) * (sumO / (ε / 2)) ^ 2 + 1)
    {cardSi : Fin k → ℝ}
    (hcardSi : ∀ i : Fin k,
      cardSi i ≤ (262240 * (k : ℝ) * d_r * T) / (ε / (Kz * T)) ^ 2 + 1) :
    cardSO + ∑ i : Fin k, cardSi i ≤
      (262240 * 48400 * α ^ 4 + 262240 * 108 * Kz ^ 2 + 4) * (k : ℝ) ^ 3 * d_r / ε ^ 2 := by
  have hTpos : 0 < T := lt_trans zero_lt_one hT1
  have hSO_bound : cardSO ≤ (262240 * 48400 * α ^ 4 + 1) * (k : ℝ) ^ 3 * d_r / ε ^ 2 := by
    have hsq_le : (sumO / (ε / 2)) ^ 2 ≤ (220 * α ^ 2 * (k : ℝ) / (T * ε)) ^ 2 := by
      have h1 : sumO / (ε / 2) ≤ 220 * α ^ 2 * (k : ℝ) / (T * ε) := by
        calc sumO / (ε / 2)
            ≤ (110 * α ^ 2 * (k : ℝ) / T) / (ε / 2) :=
              div_le_div_of_nonneg_right hsumO_le (by positivity)
          _ = 220 * α ^ 2 * (k : ℝ) / (T * ε) := by field_simp [hTpos.ne', hε.ne']; ring
      exact pow_le_pow_left₀ (div_nonneg hsumO_nn (by positivity)) h1 2
    have hmain : (262240 * (k : ℝ) * d_r * T) * (sumO / (ε / 2)) ^ 2 ≤
        262240 * 48400 * α ^ 4 * (k : ℝ) ^ 3 * d_r / ε ^ 2 := by
      calc (262240 * (k : ℝ) * d_r * T) * (sumO / (ε / 2)) ^ 2
          ≤ (262240 * (k : ℝ) * d_r * T) * (220 * α ^ 2 * (k : ℝ) / (T * ε)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = (262240 * 48400 * α ^ 4 * (k : ℝ) ^ 3 * d_r / ε ^ 2) / T := by
            field_simp [hTpos.ne', hε.ne']; ring
        _ ≤ 262240 * 48400 * α ^ 4 * (k : ℝ) ^ 3 * d_r / ε ^ 2 :=
            div_le_self (by positivity) hT1.le
    have hone_le : (1 : ℝ) ≤ (k : ℝ) ^ 3 * d_r / ε ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hε)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
      nlinarith
    calc cardSO
        ≤ (262240 * (k : ℝ) * d_r * T) * (sumO / (ε / 2)) ^ 2 + 1 := hcardSO
      _ ≤ 262240 * 48400 * α ^ 4 * (k : ℝ) ^ 3 * d_r / ε ^ 2 +
            (k : ℝ) ^ 3 * d_r / ε ^ 2 := add_le_add hmain hone_le
      _ = (262240 * 48400 * α ^ 4 + 1) * (k : ℝ) ^ 3 * d_r / ε ^ 2 := by ring
  have hSi_sum_bound : ∑ i : Fin k, cardSi i ≤
      (262240 * 108 * Kz ^ 2 + 1) * (k : ℝ) ^ 3 * d_r / ε ^ 2 := by
    have hterm : ∀ i : Fin k, cardSi i ≤
        262240 * Kz ^ 2 * (k : ℝ) * d_r * T ^ 3 / ε ^ 2 + 1 := fun i ↦ by
      calc cardSi i
          ≤ (262240 * (k : ℝ) * d_r * T) / (ε / (Kz * T)) ^ 2 + 1 := hcardSi i
        _ = 262240 * Kz ^ 2 * (k : ℝ) * d_r * T ^ 3 / ε ^ 2 + 1 := by
            field_simp [hε.ne', hKz.ne', hTpos.ne']
    have hsum_le : ∑ i : Fin k, cardSi i ≤
        262240 * Kz ^ 2 * (k : ℝ) ^ 2 * d_r * T ^ 3 / ε ^ 2 + (k : ℝ) := by
      calc ∑ i : Fin k, cardSi i
          ≤ ∑ _i : Fin k, (262240 * Kz ^ 2 * (k : ℝ) * d_r * T ^ 3 / ε ^ 2 + 1) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (k : ℝ) * (262240 * Kz ^ 2 * (k : ℝ) * d_r * T ^ 3 / ε ^ 2 + 1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 262240 * Kz ^ 2 * (k : ℝ) ^ 2 * d_r * T ^ 3 / ε ^ 2 + (k : ℝ) := by ring
    have hmain : 262240 * Kz ^ 2 * (k : ℝ) ^ 2 * d_r * T ^ 3 / ε ^ 2 ≤
        262240 * 108 * Kz ^ 2 * (k : ℝ) ^ 3 * d_r / ε ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hT3
        (by positivity : 0 ≤ 262240 * Kz ^ 2 * (k : ℝ) ^ 2 * d_r / ε ^ 2)
      have hl : 262240 * Kz ^ 2 * (k : ℝ) ^ 2 * d_r / ε ^ 2 * T ^ 3 =
          262240 * Kz ^ 2 * (k : ℝ) ^ 2 * d_r * T ^ 3 / ε ^ 2 := by ring
      have hr : 262240 * Kz ^ 2 * (k : ℝ) ^ 2 * d_r / ε ^ 2 * (108 * (k : ℝ)) =
          262240 * 108 * Kz ^ 2 * (k : ℝ) ^ 3 * d_r / ε ^ 2 := by ring
      linarith
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 3 * d_r / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith
      have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
        have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
        nlinarith
      have hkd : (k : ℝ) ≤ (k : ℝ) ^ 3 * d_r := by nlinarith
      nlinarith
    calc ∑ i : Fin k, cardSi i
        ≤ 262240 * Kz ^ 2 * (k : ℝ) ^ 2 * d_r * T ^ 3 / ε ^ 2 + (k : ℝ) := hsum_le
      _ ≤ 262240 * 108 * Kz ^ 2 * (k : ℝ) ^ 3 * d_r / ε ^ 2 +
            (k : ℝ) ^ 3 * d_r / ε ^ 2 := add_le_add hmain hk_le
      _ = (262240 * 108 * Kz ^ 2 + 1) * (k : ℝ) ^ 3 * d_r / ε ^ 2 := by ring
  have hnn : 0 ≤ (k : ℝ) ^ 3 * d_r / ε ^ 2 := by positivity
  have hdiff : (262240 * 48400 * α ^ 4 + 262240 * 108 * Kz ^ 2 + 4) * (k : ℝ) ^ 3 * d_r / ε ^ 2 -
      ((262240 * 48400 * α ^ 4 + 1) * (k : ℝ) ^ 3 * d_r / ε ^ 2 +
        (262240 * 108 * Kz ^ 2 + 1) * (k : ℝ) ^ 3 * d_r / ε ^ 2) =
      2 * ((k : ℝ) ^ 3 * d_r / ε ^ 2) := by ring
  linarith

/-- **Theorem 6** (`main.tex:414-416`, exact $O_z(k^3 d \epsilon^{-2})$ $\epsilon$-coreset for
$(0, k)$-projective clustering, without any $\log k$ factor):
for every $z > 0$, there exists a constant $C > 0$ depending only on $z$ such that for all
$d \ge 1, k \ge 1$, every finite point set $P \subset \mathbb{R}^d$, and every $\epsilon > 0$,
there exists a positively-weighted $\epsilon$-coreset $(S, w)$ of $P$ of size at most
$C \cdot k^3 d \epsilon^{-2}$. -/
theorem exists_epsCoreset_kMedian {z : ℝ} (hz : 0 < z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d k : ℕ}, 1 ≤ d → ∀ (hk : 1 ≤ k)
      (P : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ}, 0 < ε →
      ∃ (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
        (projectiveClusteringProblem d 0 k hk z hz).IsEpsCoreset P ε S w ∧
          (S.card : ℝ) ≤ C * (k : ℝ) ^ 3 * (d : ℝ) / ε ^ 2 := by
  classical
  let α : ℝ := if z ≤ 1 then 1 else (2 : ℝ) ^ (z - 1)
  have hα1 : 1 ≤ α := by
    dsimp only [α]
    split_ifs with h
    · exact le_rfl
    · exact Real.one_le_rpow (by norm_num) (by linarith)
  let Kz : ℝ := if z ≤ 1 then 8 else 4 * ((3 : ℝ) ^ z + 2 * z * (4 : ℝ) ^ z)
  have hKz_pos : 0 < Kz := by dsimp only [Kz]; split_ifs <;> positivity
  let C : ℝ := 262240 * 48400 * α ^ 4 + 262240 * 108 * Kz ^ 2 + 4
  refine ⟨C, by positivity, fun {d k} hd hk P {ε} hε ↦ ?_⟩
  set prob := projectiveClusteringProblem d 0 k hk z hz
  -- Case `1 ≤ ε`: the empty coreset has size `0` and relative error `1 ≤ ε`.
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, fun _ ↦ 0, (prob.isEpsCoreset_iff).mpr
      ⟨Finset.empty_subset P, fun _ h ↦ absurd h (Finset.notMem_empty _), fun F _ ↦ ?_⟩,
      by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity⟩
    rw [prob.weightedCost_eq_sum, Finset.sum_empty, sub_zero,
      abs_of_nonneg (prob.setCost_nonneg P F)]
    nlinarith [prob.setCost_nonneg P F]
  have hεlt1 : ε < 1 := not_le.mp hε1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  -- Step 1: Optimal `k`-center `Fstar = {c 0, ..., c (k - 1)}` and cluster partition `P_i`.
  obtain ⟨Fstar, hFstar_mem, hFstar_opt⟩ :=
    exists_optimal_projectiveShape (Nat.zero_le d) hk hz P.val
  obtain ⟨proj, hproj⟩ := exists_isProjection_projectiveClustering hk hz hFstar_mem
  rcases mem_projectiveShapes_iff.mp hFstar_mem with ⟨H, hH, hFstar_eq⟩
  have hcenter : ∀ i : Fin k, ∃ c : EuclideanSpace ℝ (Fin d), (H i : Set _) = {c} := fun i ↦
    AffineSubspace.isKFlat_zero_iff.mp (hH i)
  choose c hc using hcenter
  have hidx_ex : ∀ p : EuclideanSpace ℝ (Fin d), ∃ i : Fin k, proj p = c i := fun p ↦ by
    have hmem : proj p ∈ Fstar := (prob.isProjection_iff.mp hproj p).1
    rw [hFstar_eq, Set.mem_iUnion] at hmem
    rcases hmem with ⟨i, hi⟩
    rw [hc i, Set.mem_singleton_iff] at hi
    exact ⟨i, hi⟩
  choose idx hidx using hidx_ex
  let Pi_cl (i : Fin k) : Finset (EuclideanSpace ℝ (Fin d)) := P.filter fun p ↦ idx p = i
  let OPTi (i : Fin k) : ℝ := ∑ p ∈ Pi_cl i, powEuclideanDist z p (c i)
  let OPT : ℝ := prob.setCost P Fstar
  have hOPT_eq : OPT = ∑ i : Fin k, OPTi i := by
    dsimp only [OPT, OPTi, Pi_cl]
    rw [prob.setCost_eq_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := P) (t := (Finset.univ : Finset (Fin k)))
      (g := idx) (fun _ _ ↦ Finset.mem_univ _) (f := fun p ↦ prob.pointShapeDist p Fstar)
    rw [← hfib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    have hdist_eq : prob.pointShapeDist p Fstar = powEuclideanDist z p (proj p) := by
      have h1 := ((prob.isProjection_iff.mp hproj p).2).symm
      simpa only [prob, projectiveClusteringProblem_dist] using h1
    rw [hdist_eq, hidx p, (Finset.mem_filter.mp hp).2]
  have hOPT_le : ∀ F ∈ prob.shapes, OPT ≤ prob.setCost P F := fun F hF ↦ by
    simpa only [OPT, ShapeFittingProblem.setCost_eq_multisetCost] using
      hFstar_opt F (by rwa [projectiveClusteringProblem_shapes] at hF)
  -- Step 2: Threshold `T = ln(4k)`, cluster radius `r_i`, inner balls `B_i`, outer ring `O`.
  let T : ℝ := Real.log (4 * (k : ℝ))
  have hT1 : 1 < T := one_lt_log_four_mul hk
  have hT3 : T ^ 3 ≤ 108 * (k : ℝ) := log_four_mul_cube_le hk
  have hT_le : T ≤ 108 * (k : ℝ) := by
    have hT2 : T ≤ T ^ 2 := by nlinarith
    have hT_le_T3 : T ^ 2 ≤ T ^ 3 := by nlinarith
    linarith
  let r_i (i : Fin k) : ℝ := if (Pi_cl i).card = 0 then 0 else OPTi i / ((Pi_cl i).card : ℝ)
  have hr_nn : ∀ i : Fin k, 0 ≤ r_i i := fun i ↦ by
    dsimp only [r_i]; split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun p _ ↦ powEuclideanDist_nonneg z p (c i))
        (Nat.cast_nonneg _)
  have hcard_mul_r : ∀ i : Fin k, ((Pi_cl i).card : ℝ) * r_i i = OPTi i := fun i ↦ by
    dsimp only [r_i]
    split_ifs with h0
    · have hempty : Pi_cl i = ∅ := Finset.card_eq_zero.mp h0
      simp [OPTi, hempty]
    · have hne : ((Pi_cl i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      exact mul_div_cancel₀ _ hne
  let Bi (i : Fin k) : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Pi_cl i).filter fun p ↦ powEuclideanDist z p (c i) ≤ T * r_i i
  let Oi (i : Fin k) : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Pi_cl i).filter fun p ↦ T * r_i i < powEuclideanDist z p (c i)
  let O : Finset (EuclideanSpace ℝ (Fin d)) :=
    P.filter fun p ↦ T * r_i (idx p) < powEuclideanDist z p (c (idx p))
  -- Step 3: Relaxed triangle inequality and VC-dimension bound helper for any subset `Q`.
  have htri : prob.SatisfiesRelaxedTriangle α := by
    dsimp only [α]
    split_ifs with hz1
    · exact powEuclideanDist_relaxedTriangle_lt_one hk hz hz1
    · exact powEuclideanDist_relaxedTriangle_one_le hk (not_le.mp hz1).le
  have hvc_bound : ∀ (Q : Finset (EuclideanSpace ℝ (Fin d))),
      16384 * (prob.rangeVCDim Q : ℝ) + 96 ≤ 262240 * (k : ℝ) * (d : ℝ) * T := fun Q ↦ by
    have hv := rangeVCDim_kMedian_le hk hz Q
    have hd3 : ((d + 3 : ℕ) : ℝ) ≤ 4 * (d : ℝ) := by push_cast; linarith
    have hv16 : (prob.rangeVCDim Q : ℝ) ≤ 16 * (k : ℝ) * (d : ℝ) * T := by
      have h1 : 4 * (k : ℝ) * ((d + 3 : ℕ) : ℝ) * T ≤ 4 * (k : ℝ) * (4 * (d : ℝ)) * T :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd3 (by positivity)) (by linarith)
      linarith
    have hkd : 1 ≤ (k : ℝ) * (d : ℝ) := by nlinarith
    have hkdT : 1 ≤ (k : ℝ) * (d : ℝ) * T := by nlinarith
    linarith
  -- Step 4: Outer-ring coreset `(S_O, w_O)` via importance sampling with error `(ε / 2) cost`.
  let sO (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (if OPT = 0 then 0 else α * powEuclideanDist z p (c (idx p)) / OPT) +
      if (Pi_cl (idx p)).card = 0 then 0 else 2 * α ^ 2 / ((Pi_cl (idx p)).card : ℝ)
  have hsO_nn : ∀ p ∈ O, 0 ≤ sO p := fun p _ ↦ by
    dsimp only [sO]
    refine add_nonneg ?_ ?_
    · split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (zero_le_one.trans hα1) (powEuclideanDist_nonneg _ _ _))
          (prob.setCost_nonneg P Fstar)
    · split_ifs <;> positivity
  have hsO_bound : ∀ p ∈ O, ∀ F ∈ prob.shapes,
      prob.pointShapeDist p F ≤ sO p * prob.setCost P F := by
    intro p hpO F hF
    have hpP : p ∈ P := (Finset.mem_filter.mp hpO).1
    let i := idx p
    have hpPi : p ∈ Pi_cl i := Finset.mem_filter.mpr ⟨hpP, rfl⟩
    have hcard_pos : (0 : ℝ) < ((Pi_cl i).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, hpPi⟩)
    have hFne : F.Nonempty := prob.shapes_nonempty F hF
    -- Average `dist(c i, F) ≤ α (dist(c i, q) + dist(q, F))` over `q ∈ Pi_cl i`.
    have hci_bound : prob.pointShapeDist (c i) F ≤
        (α / ((Pi_cl i).card : ℝ)) * (OPTi i + prob.setCost (Pi_cl i) F) := by
      have hsum : ∑ _q ∈ Pi_cl i, prob.pointShapeDist (c i) F ≤
          ∑ q ∈ Pi_cl i, α * (powEuclideanDist z q (c i) + prob.pointShapeDist q F) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have h1 := prob.pointShapeDist_le_relaxedTriangle htri (c i) q hFne
        have hsym : prob.dist (c i) q = powEuclideanDist z q (c i) := by
          rw [prob.dist_symm, projectiveClusteringProblem_dist]
        rw [hsym] at h1
        exact h1
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← prob.setCost_eq_sum] at hsum
      have hdiv := (le_div_iff₀' hcard_pos).mpr hsum
      calc prob.pointShapeDist (c i) F
          ≤ α * (OPTi i + prob.setCost (Pi_cl i) F) / ((Pi_cl i).card : ℝ) := hdiv
        _ = (α / ((Pi_cl i).card : ℝ)) * (OPTi i + prob.setCost (Pi_cl i) F) := by ring
    have hOPTi_le_OPT : OPTi i ≤ OPT := by
      rw [hOPT_eq]
      exact Finset.single_le_sum (f := OPTi)
        (fun j _ ↦ Finset.sum_nonneg fun q _ ↦ powEuclideanDist_nonneg _ _ _) (Finset.mem_univ i)
    have hcostPi_le : prob.setCost (Pi_cl i) F ≤ prob.setCost P F := by
      rw [prob.setCost_eq_sum, prob.setCost_eq_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P)
        fun q _ _ ↦ prob.pointShapeDist_nonneg q F
    have hp_tri : prob.pointShapeDist p F ≤
        α * (powEuclideanDist z p (c i) + prob.pointShapeDist (c i) F) := by
      have h1 := prob.pointShapeDist_le_relaxedTriangle htri p (c i) hFne
      simpa only [prob, projectiveClusteringProblem_dist] using h1
    have hcost_ge_OPT : OPT ≤ prob.setCost P F := hOPT_le F hF
    have hterm1 : α * powEuclideanDist z p (c i) ≤
        (if OPT = 0 then 0 else α * powEuclideanDist z p (c i) / OPT) * prob.setCost P F := by
      split_ifs with hOPT0
      · have hOPTi0 : OPTi i = 0 := le_antisymm (hOPT0 ▸ hOPTi_le_OPT)
          (Finset.sum_nonneg fun q _ ↦ powEuclideanDist_nonneg _ _ _)
        have hp0 : powEuclideanDist z p (c i) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ powEuclideanDist_nonneg z q (c i)).mp hOPTi0
            p hpPi
        rw [hp0, mul_zero, zero_mul]
      · have hOPTpos : 0 < OPT := lt_of_le_of_ne (prob.setCost_nonneg P Fstar) (Ne.symm hOPT0)
        calc α * powEuclideanDist z p (c i)
            = (α * powEuclideanDist z p (c i) / OPT) * OPT := by field_simp [hOPTpos.ne']
          _ ≤ (α * powEuclideanDist z p (c i) / OPT) * prob.setCost P F :=
              mul_le_mul_of_nonneg_left hcost_ge_OPT
                (div_nonneg (mul_nonneg (zero_le_one.trans hα1) (powEuclideanDist_nonneg _ _ _))
                  hOPTpos.le)
    have hterm2 : α * prob.pointShapeDist (c i) F ≤
        (if (Pi_cl i).card = 0 then 0
          else 2 * α ^ 2 / ((Pi_cl i).card : ℝ)) * prob.setCost P F := by
      rw [ite_eq_right (Nat.cast_ne_zero.mp hcard_pos.ne')]
      have hα_nn : 0 ≤ α := zero_le_one.trans hα1
      calc α * prob.pointShapeDist (c i) F
          ≤ α * ((α / ((Pi_cl i).card : ℝ)) * (OPTi i + prob.setCost (Pi_cl i) F)) :=
            mul_le_mul_of_nonneg_left hci_bound hα_nn
        _ ≤ α * ((α / ((Pi_cl i).card : ℝ)) * (prob.setCost P F + prob.setCost P F)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (add_le_add (hOPTi_le_OPT.trans hcost_ge_OPT) hcostPi_le)
              (div_nonneg hα_nn hcard_pos.le)) hα_nn
        _ = (2 * α ^ 2 / ((Pi_cl i).card : ℝ)) * prob.setCost P F := by ring
    dsimp only [sO]
    rw [add_mul]
    exact hp_tri.trans (by rw [mul_add]; exact add_le_add hterm1 hterm2)
  have hsO_sum : ∑ p ∈ O, sO p ≤ 110 * α ^ 2 * (k : ℝ) / T := by
    have hsum1 : ∑ p ∈ O,
        (if OPT = 0 then 0 else α * powEuclideanDist z p (c (idx p)) / OPT) ≤ α := by
      split_ifs with hOPT0
      · simp; linarith
      · have hOPTpos : 0 < OPT := lt_of_le_of_ne (prob.setCost_nonneg P Fstar) (Ne.symm hOPT0)
        calc ∑ p ∈ O, α * powEuclideanDist z p (c (idx p)) / OPT
            ≤ ∑ p ∈ P, α * powEuclideanDist z p (c (idx p)) / OPT :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ P) fun p _ _ ↦
                div_nonneg (mul_nonneg (zero_le_one.trans hα1) (powEuclideanDist_nonneg _ _ _))
                  hOPTpos.le
          _ = (α / OPT) * ∑ p ∈ P, powEuclideanDist z p (c (idx p)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
          _ = (α / OPT) * OPT := by
              congr 1
              rw [hOPT_eq]
              have hfib := Finset.sum_fiberwise_of_maps_to (s := P)
                (t := (Finset.univ : Finset (Fin k))) (g := idx)
                (fun _ _ ↦ Finset.mem_univ _) (f := fun p ↦ powEuclideanDist z p (c (idx p)))
              rw [← hfib]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p hp ↦ by
                rw [(Finset.mem_filter.mp hp).2]
          _ = α := div_mul_cancel₀ α hOPTpos.ne'
    have hsum2 : ∑ p ∈ O, (if (Pi_cl (idx p)).card = 0 then 0
        else 2 * α ^ 2 / ((Pi_cl (idx p)).card : ℝ)) ≤ 2 * α ^ 2 * (k : ℝ) / T := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := O) (t := (Finset.univ : Finset (Fin k)))
        (g := idx) (fun _ _ ↦ Finset.mem_univ _)
        (f := fun p ↦ if (Pi_cl (idx p)).card = 0 then 0
          else 2 * α ^ 2 / ((Pi_cl (idx p)).card : ℝ))
      rw [← hfib]
      have hcluster : ∀ i : Fin k,
          ∑ p ∈ O.filter (fun q ↦ idx q = i), (if (Pi_cl (idx p)).card = 0 then 0
            else 2 * α ^ 2 / ((Pi_cl (idx p)).card : ℝ)) ≤ 2 * α ^ 2 / T := by
        intro i
        have hfilt_eq : O.filter (fun q ↦ idx q = i) = Oi i := by
          ext q
          simp only [O, Oi, Pi_cl, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hqP, hgt⟩, hqi⟩
            exact ⟨⟨hqP, hqi⟩, hqi ▸ hgt⟩
          · rintro ⟨⟨hqP, hqi⟩, hgt⟩
            exact ⟨⟨hqP, hqi.symm ▸ hgt⟩, hqi⟩
        rw [hfilt_eq]
        by_cases h0 : (Pi_cl i).card = 0
        · have hempty : Oi i = ∅ := by
            have hsub : Oi i ⊆ Pi_cl i := Finset.filter_subset _ _
            exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_le_card hsub))
          rw [hempty, Finset.sum_empty]
          positivity
        · have hPi_pos : (0 : ℝ) < ((Pi_cl i).card : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          have hmarkov : ((Oi i).card : ℝ) / ((Pi_cl i).card : ℝ) ≤ 1 / T := by
            by_cases hri0 : r_i i = 0
            · have hOPTi0 : OPTi i = 0 := by rw [← hcard_mul_r i, hri0, mul_zero]
              have hOi0 : Oi i = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro p hp
                have hpPi : p ∈ Pi_cl i := (Finset.mem_filter.mp hp).1
                have hgt : T * r_i i < powEuclideanDist z p (c i) := (Finset.mem_filter.mp hp).2
                have hp0 : powEuclideanDist z p (c i) = 0 :=
                  (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ powEuclideanDist_nonneg z q (c i)).mp
                    hOPTi0 p hpPi
                rw [hri0, mul_zero, hp0] at hgt
                exact lt_irrefl 0 hgt
              rw [hOi0, Finset.card_empty, Nat.cast_zero, zero_div]
              positivity
            · have hri_pos : 0 < r_i i := lt_of_le_of_ne (hr_nn i) (Ne.symm hri0)
              have hsum_Oi : ((Oi i).card : ℝ) * (T * r_i i) ≤ OPTi i := by
                calc ((Oi i).card : ℝ) * (T * r_i i)
                    = ∑ _p ∈ Oi i, (T * r_i i) := by simp
                  _ ≤ ∑ p ∈ Oi i, powEuclideanDist z p (c i) :=
                      Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2.le
                  _ ≤ ∑ p ∈ Pi_cl i, powEuclideanDist z p (c i) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                        fun q _ _ ↦ powEuclideanDist_nonneg z q (c i)
              rw [← hcard_mul_r i] at hsum_Oi
              have hdiv := (div_le_div_iff₀ hPi_pos (by linarith : 0 < T)).mpr
                (by nlinarith : ((Oi i).card : ℝ) * T ≤ 1 * ((Pi_cl i).card : ℝ))
              exact hdiv
          have hconst : ∑ p ∈ Oi i, (if (Pi_cl (idx p)).card = 0 then 0
              else 2 * α ^ 2 / ((Pi_cl (idx p)).card : ℝ)) =
              ((Oi i).card : ℝ) * (2 * α ^ 2 / ((Pi_cl i).card : ℝ)) := by
            have hcongr : ∑ p ∈ Oi i, (if (Pi_cl (idx p)).card = 0 then 0
                else 2 * α ^ 2 / ((Pi_cl (idx p)).card : ℝ)) =
                ∑ _p ∈ Oi i, (2 * α ^ 2 / ((Pi_cl i).card : ℝ)) :=
              Finset.sum_congr rfl fun p hp ↦ by
                have hpi : idx p = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                rw [hpi, ite_eq_right h0]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          calc ((Oi i).card : ℝ) * (2 * α ^ 2 / ((Pi_cl i).card : ℝ))
              = (2 * α ^ 2) * (((Oi i).card : ℝ) / ((Pi_cl i).card : ℝ)) := by ring
            _ ≤ (2 * α ^ 2) * (1 / T) := mul_le_mul_of_nonneg_left hmarkov (by positivity)
            _ = 2 * α ^ 2 / T := by ring
      calc ∑ i : Fin k, ∑ p ∈ O.filter (fun q ↦ idx q = i),
              (if (Pi_cl (idx p)).card = 0 then 0 else 2 * α ^ 2 / ((Pi_cl (idx p)).card : ℝ))
          ≤ ∑ _i : Fin k, (2 * α ^ 2 / T) := Finset.sum_le_sum fun i _ ↦ hcluster i
        _ = 2 * α ^ 2 * (k : ℝ) / T := by simp; ring
    rw [Finset.sum_add_distrib]
    have hα_le : α ≤ 108 * α ^ 2 * (k : ℝ) / T := by
      rw [le_div_iff₀ (by linarith : 0 < T)]
      have hαsq : α ≤ α ^ 2 := by nlinarith
      nlinarith
    have hcomb : 108 * α ^ 2 * (k : ℝ) / T + 2 * α ^ 2 * (k : ℝ) / T =
        110 * α ^ 2 * (k : ℝ) / T := by ring
    linarith
  obtain ⟨S_O, w_O, hSO_sub, hwO_nn, hSO_card, hSO_err⟩ :=
    exists_weighted_approx_of_bound prob O sO hsO_nn (fun F ↦ prob.setCost P F)
      (fun F _ ↦ prob.setCost_nonneg P F) hsO_bound
      (fun W hW ↦ prob.card_le_rangeVCDim_of_setShatters O (fun p hp ↦ by
        split_ifs
        · exact le_rfl
        · exact inv_nonneg.mpr (hsO_nn p hp)) hW)
      (by positivity : 0 < ε / 2)
  -- Step 5: Inner-ball uniform approximations `(S_i, w_i)` for each cluster `i : Fin k`.
  have hinner_ex : ∀ i : Fin k,
      ∃ (Si : Finset (EuclideanSpace ℝ (Fin d))) (wi : EuclideanSpace ℝ (Fin d) → ℝ),
        Si ⊆ Bi i ∧ (∀ p ∈ Si, 0 ≤ wi p) ∧
        (Si.card : ℝ) ≤ (16384 * (prob.rangeVCDim (Bi i) : ℝ) + 96) / (ε / (Kz * T)) ^ 2 + 1 ∧
        ∀ F ∈ prob.shapes, |prob.weightedCost Si wi F - prob.setCost (Bi i) F| ≤
          (ε / 4) * (OPTi i + prob.setCost (Bi i) F) := by
    intro i
    obtain ⟨Si, wi, hSi_sub, hwi_nn, hSi_card, hSi_err⟩ :=
      exists_uniform_approx_on_ball prob (Bi i)
        (fun W hW ↦ prob.card_le_rangeVCDim_of_setShatters (Bi i) (fun _ _ ↦ zero_le_one) hW)
        (by positivity : 0 < ε / (Kz * T))
    refine ⟨Si, wi, hSi_sub, hwi_nn, hSi_card, fun F hF ↦ ?_⟩
    have hF_proj : F ∈ projectiveShapes d 0 k := by rwa [projectiveClusteringProblem_shapes] at hF
    obtain ⟨L, M, hL, hLM, hbounds, hosc⟩ :=
      inner_ball_oscillation_bound hk hz (c i) hT1.le (hr_nn i) hε (Bi i)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) hF_proj
    have hBi_le : ((Bi i).card : ℝ) * r_i i ≤ OPTi i := by
      rw [← hcard_mul_r i]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (hr_nn i)
    calc |prob.weightedCost Si wi F - prob.setCost (Bi i) F|
        ≤ (ε / (Kz * T)) * ((Bi i).card : ℝ) * (M - L) := hSi_err F hF L M hL hLM hbounds
      _ ≤ (ε / 4) * (((Bi i).card : ℝ) * r_i i + prob.setCost (Bi i) F) := hosc
      _ ≤ (ε / 4) * (OPTi i + prob.setCost (Bi i) F) :=
          mul_le_mul_of_nonneg_left (add_le_add hBi_le le_rfl) (by linarith)
  choose S_i w_i hSi_sub hwi_nn hSi_card hSi_err using hinner_ex
  -- Step 6: Combine `S_O` and `⋃ i, S_i` (disjoint subsets of `O` and `Bi i`).
  have hO_Bi_disj : ∀ i : Fin k, Disjoint O (Bi i) := fun i ↦ by
    rw [Finset.disjoint_left]
    intro p hpO hpB
    have hgt := (Finset.mem_filter.mp hpO).2
    have hpi : idx p = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hpB).1).2
    have hle := (Finset.mem_filter.mp hpB).2
    rw [hpi] at hgt
    linarith
  have hBi_disj : Pairwise fun i j : Fin k ↦ Disjoint (Bi i) (Bi j) := fun i j hij ↦ by
    dsimp only
    rw [Finset.disjoint_left]
    intro p hpi hpj
    have hi : idx p = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hpi).1).2
    have hj : idx p = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hpj).1).2
    exact hij (hi.symm.trans hj)
  have hS_union_eq : O ∪ Finset.univ.biUnion Bi = P := by
    ext p
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, O, Bi, Pi_cl,
      Finset.mem_filter]
    constructor
    · rintro (⟨hpP, _⟩ | ⟨_, ⟨hpP, _⟩, _⟩) <;> exact hpP
    · intro hpP
      by_cases hgt : T * r_i (idx p) < powEuclideanDist z p (c (idx p))
      · exact Or.inl ⟨hpP, hgt⟩
      · exact Or.inr ⟨idx p, ⟨hpP, rfl⟩, not_lt.mp hgt⟩
  let S : Finset (EuclideanSpace ℝ (Fin d)) := S_O ∪ Finset.univ.biUnion S_i
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    (if p ∈ S_O then w_O p else 0) + ∑ i : Fin k, if p ∈ S_i i then w_i i p else 0
  have hS_sub : S ⊆ P := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpO | hpB
    · exact (Finset.mem_filter.mp (hSO_sub hpO)).1
    · rcases Finset.mem_biUnion.mp hpB with ⟨i, _, hpi⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hSi_sub i hpi)).1).1
  have hw_nn : ∀ p ∈ S, 0 ≤ w p := fun p _ ↦ by
    refine add_nonneg ?_ (Finset.sum_nonneg fun i _ ↦ ?_)
    · split_ifs with h
      · exact hwO_nn p h
      · exact le_rfl
    · split_ifs with h
      · exact hwi_nn i p h
      · exact le_rfl
  refine ⟨S, w, (prob.isEpsCoreset_iff).mpr ⟨hS_sub, hw_nn, fun F hF ↦ ?_⟩, ?_⟩
  · -- Verify relative error `≤ ε * prob.setCost P F`.
    have hSO_Si_disj : ∀ i : Fin k, Disjoint S_O (S_i i) := fun i ↦
      (hO_Bi_disj i).mono hSO_sub (hSi_sub i)
    have hSi_disj : Pairwise fun i j : Fin k ↦ Disjoint (S_i i) (S_i j) := fun i j hij ↦
      (hBi_disj hij).mono (hSi_sub i) (hSi_sub j)
    have hS_disj_union : Disjoint S_O (Finset.univ.biUnion S_i) :=
      Finset.disjoint_left.mpr fun p hpO hpU ↦ by
        rcases Finset.mem_biUnion.mp hpU with ⟨i, _, hpi⟩
        exact Finset.disjoint_left.mp (hSO_Si_disj i) hpO hpi
    have hw_cost : prob.weightedCost S w F =
        prob.weightedCost S_O w_O F + ∑ i : Fin k, prob.weightedCost (S_i i) (w_i i) F := by
      rw [prob.weightedCost_eq_sum, Finset.sum_union hS_disj_union,
        Finset.sum_biUnion (fun i _ j _ hij ↦ hSi_disj hij)]
      congr 1
      · rw [prob.weightedCost_eq_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hzero : ∑ i : Fin k, (if p ∈ S_i i then w_i i p else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦
            ite_eq_right (Finset.disjoint_left.mp (hSO_Si_disj i) hp)
        simp only [w, ite_eq_left hp, hzero, add_zero]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [prob.weightedCost_eq_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hnotO : p ∉ S_O := Finset.disjoint_right.mp (hSO_Si_disj i) hp
        have hsum_i : ∑ j : Fin k, (if p ∈ S_i j then w_i j p else 0) = w_i i p := by
          rw [Finset.sum_eq_single i]
          · exact ite_eq_left hp
          · intro j _ hji
            exact ite_eq_right (Finset.disjoint_left.mp (hSi_disj hji.symm) hp)
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp only [w, ite_eq_right hnotO, zero_add, hsum_i]
    have hP_cost : prob.setCost P F =
        prob.setCost O F + ∑ i : Fin k, prob.setCost (Bi i) F := by
      have hO_BiU : Disjoint O (Finset.univ.biUnion Bi) :=
        Finset.disjoint_left.mpr fun p hpO hpU ↦ by
          rcases Finset.mem_biUnion.mp hpU with ⟨i, _, hpi⟩
          exact Finset.disjoint_left.mp (hO_Bi_disj i) hpO hpi
      rw [← hS_union_eq, prob.setCost_eq_sum,
        Finset.sum_union hO_BiU,
        Finset.sum_biUnion (fun i _ j _ hij ↦ hBi_disj hij)]
      simp only [prob.setCost_eq_sum]
    have hsum_Bi_le : ∑ i : Fin k, prob.setCost (Bi i) F ≤ prob.setCost P F := by
      linarith [prob.setCost_nonneg O F]
    conv_lhs => rw [abs_sub_comm, hw_cost, hP_cost]
    have hsplit : prob.weightedCost S_O w_O F +
          (∑ i : Fin k, prob.weightedCost (S_i i) (w_i i) F) -
          (prob.setCost O F + ∑ i : Fin k, prob.setCost (Bi i) F) =
        (prob.weightedCost S_O w_O F - prob.setCost O F) +
          ∑ i : Fin k, (prob.weightedCost (S_i i) (w_i i) F - prob.setCost (Bi i) F) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    calc |(prob.weightedCost S_O w_O F - prob.setCost O F) +
            ∑ i : Fin k, (prob.weightedCost (S_i i) (w_i i) F - prob.setCost (Bi i) F)|
        ≤ |prob.weightedCost S_O w_O F - prob.setCost O F| +
            |∑ i : Fin k, (prob.weightedCost (S_i i) (w_i i) F - prob.setCost (Bi i) F)| :=
          abs_add_le _ _
      _ ≤ |prob.weightedCost S_O w_O F - prob.setCost O F| +
            ∑ i : Fin k, |prob.weightedCost (S_i i) (w_i i) F - prob.setCost (Bi i) F| :=
          add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (ε / 2) * prob.setCost P F +
            ∑ i : Fin k, (ε / 4) * (OPTi i + prob.setCost (Bi i) F) :=
          add_le_add (hSO_err F hF) (Finset.sum_le_sum fun i _ ↦ hSi_err i F hF)
      _ = (ε / 2) * prob.setCost P F +
            (ε / 4) * (OPT + ∑ i : Fin k, prob.setCost (Bi i) F) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hOPT_eq]
      _ ≤ (ε / 2) * prob.setCost P F + (ε / 4) * (prob.setCost P F + prob.setCost P F) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (add_le_add (hOPT_le F hF) hsum_Bi_le) (by linarith))
      _ = ε * prob.setCost P F := by ring
  · -- Verify size bound `S.card ≤ C * k^3 * d / ε^2`.
    have hcard_nat : S.card ≤ S_O.card + ∑ i : Fin k, (S_i i).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hcard_r : (S.card : ℝ) ≤ (S_O.card : ℝ) + ∑ i : Fin k, ((S_i i).card : ℝ) := by
      exact_mod_cast hcard_nat
    have hSO_le : (S_O.card : ℝ) ≤
        (262240 * (k : ℝ) * (d : ℝ) * T) * ((∑ p ∈ O, sO p) / (ε / 2)) ^ 2 + 1 :=
      hSO_card.trans (add_le_add
        (mul_le_mul_of_nonneg_right (hvc_bound O) (sq_nonneg _)) le_rfl)
    have hSi_le : ∀ i : Fin k, ((S_i i).card : ℝ) ≤
        (262240 * (k : ℝ) * (d : ℝ) * T) / (ε / (Kz * T)) ^ 2 + 1 := fun i ↦
      (hSi_card i).trans (add_le_add
        (div_le_div_of_nonneg_right (hvc_bound (Bi i)) (sq_nonneg _)) le_rfl)
    exact hcard_r.trans (kMedian_coreset_size_algebra hk1 hd1 hα1 hKz_pos hT1 hT3 hε hεlt1
      (Finset.sum_nonneg hsO_nn) hsO_sum hSO_le hSi_le)

end Theorem6

end

end Papers.arxiv_1209_4893
