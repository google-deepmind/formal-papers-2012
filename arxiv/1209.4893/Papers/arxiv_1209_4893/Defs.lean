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

public import Cslib.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Geometry.Euclidean.AffineFlat

import CslibFrontier.MachineLearning.PACLearning.VCDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions for Shape Fitting Problems, Sensitivity, and Coresets

This module formalizes the foundational definitions of Varadarajan and Xiao,
*On the Sensitivity of Shape Fitting Problems* (`arXiv:1209.4893`), Sections 1–3:

- Shape fitting problems $(\mathbb{R}^d, \mathcal{F}, \mathrm{dist})$ (`ShapeFittingProblem`),
  point-to-shape distances (`pointShapeDist`), and instance costs on multisets and finite sets
  (`multisetCost`, `setCost`).
- $\epsilon$-coresets (`IsEpsCoreset`, Definition `defn: epsiloncoreset`, `main.tex:202-207`).
- Point sensitivity, total sensitivity, and total sensitivity function (`multisetSensitivity`,
  `sensitivity`, `multisetTotalSensitivity`, `totalSensitivity`, `totalSensitivityFn`,
  Definition `defn:sensitivity`, `main.tex:211-228`).
- Weighted range spaces, shattering dimension, and weighted VC dimension (`weightedRange`,
  `shatteringDim`, `rangeConceptClass`, `rangeVCDim`, Definition `defn:shatteringdim`,
  `main.tex:232-236`).
- Nearest-point projections onto shapes (`IsProjection`, `projectMultiset`, Section 3,
  `main.tex:276-279`).
- $(j, k)$-projective clustering with $z$-th power of Euclidean distance (`powEuclideanDist`,
  `projectiveShapes`, `projectiveClusteringProblem`, Section 1, `main.tex:101-102`).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_1209_4893

/-- A shape fitting problem $(\mathbb{R}^d, \mathcal{F}, \mathrm{dist})$ as in Section 1 of
`arXiv:1209.4893` (`main.tex:95-97`). -/
@[ext]
structure ShapeFittingProblem (d : ℕ) where
  /-- The family $\mathcal{F}$ of shapes in $\mathbb{R}^d$. -/
  shapes : Set (Set (EuclideanSpace ℝ (Fin d)))
  /-- The continuous symmetric distance function $\mathrm{dist} : \mathbb{R}^d \times \mathbb{R}^d
  \to \mathbb{R}_{\ge 0}$. -/
  dist : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Every shape in $\mathcal{F}$ is nonempty. -/
  shapes_nonempty : ∀ F ∈ shapes, F.Nonempty
  /-- Every shape in $\mathcal{F}$ is closed in $\mathbb{R}^d$. -/
  shapes_closed : ∀ F ∈ shapes, IsClosed F
  /-- Continuity of $\mathrm{dist}$ on $\mathbb{R}^d \times \mathbb{R}^d$. -/
  dist_continuous : Continuous (Function.uncurry dist)
  /-- Nonnegativity of $\mathrm{dist}$. -/
  dist_nonneg : ∀ p q, 0 ≤ dist p q
  /-- Identity of indiscernibles: $\mathrm{dist}(p, q) = 0 \iff p = q$. -/
  dist_eq_zero_iff : ∀ p q, dist p q = 0 ↔ p = q
  /-- Symmetry: $\mathrm{dist}(p, q) = \mathrm{dist}(q, p)$. -/
  dist_symm : ∀ p q, dist p q = dist q p

namespace ShapeFittingProblem

variable {d : ℕ} (prob : ShapeFittingProblem d)

/-- Distance from a point `p` to a shape `F`: $\mathrm{dist}(p, F) = \inf_{q \in F}
\mathrm{dist}(p, q)$ (`main.tex:97`). -/
noncomputable def pointShapeDist (p : EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf (prob.dist p '' F)

/-- Nonnegativity of `pointShapeDist`. -/
lemma pointShapeDist_nonneg (p : EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ prob.pointShapeDist p F := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨q, _, rfl⟩
  exact prob.dist_nonneg p q

/-- `prob.dist p '' F` is bounded below by `0`. -/
lemma bddBelow_image_dist (p : EuclideanSpace ℝ (Fin d))
    (F : Set (EuclideanSpace ℝ (Fin d))) : BddBelow (prob.dist p '' F) :=
  ⟨0, by rintro _ ⟨q, _, rfl⟩; exact prob.dist_nonneg p q⟩

/-- Point-to-shape distance is bounded above by the distance to any point of `F`. -/
lemma pointShapeDist_le_dist (p : EuclideanSpace ℝ (Fin d))
    {F : Set (EuclideanSpace ℝ (Fin d))} {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ F) :
    prob.pointShapeDist p F ≤ prob.dist p q :=
  csInf_le (prob.bddBelow_image_dist p F) ⟨q, hq, rfl⟩

/-- If `F₁ ⊆ F₂` and `F₁` is nonempty, then `dist(p, F₂) ≤ dist(p, F₁)`. -/
lemma pointShapeDist_anti (p : EuclideanSpace ℝ (Fin d))
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))} (h₁ : F₁.Nonempty) (hsub : F₁ ⊆ F₂) :
    prob.pointShapeDist p F₂ ≤ prob.pointShapeDist p F₁ :=
  csInf_le_csInf (prob.bddBelow_image_dist p F₂) (h₁.image _) (Set.image_mono hsub)

/-- Distance from a point `p` to a singleton shape `{q}` equals `prob.dist p q`. -/
lemma pointShapeDist_singleton (p q : EuclideanSpace ℝ (Fin d)) :
    prob.pointShapeDist p {q} = prob.dist p q := by
  simp only [pointShapeDist, Set.image_singleton, csInf_singleton]

/-- Distance from a point `p ∈ F` to `F` is zero. -/
lemma pointShapeDist_eq_zero_of_mem {p : EuclideanSpace ℝ (Fin d)}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hp : p ∈ F) :
    prob.pointShapeDist p F = 0 := by
  refine le_antisymm ?_ (prob.pointShapeDist_nonneg p F)
  calc prob.pointShapeDist p F ≤ prob.dist p p := prob.pointShapeDist_le_dist p hp
    _ = 0 := (prob.dist_eq_zero_iff p p).mpr rfl

/-- Total cost of a shape `F` on a multiset `P` of points:
$\mathrm{dist}(P, F) = \sum_{p \in P} \mathrm{dist}(p, F)$. -/
noncomputable def multisetCost (P : Multiset (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (P.map (fun p ↦ prob.pointShapeDist p F)).sum

/-- Total cost of a shape `F` on a finite point set `P`:
$\mathrm{dist}(P, F) = \sum_{p \in P} \mathrm{dist}(p, F)$ (`main.tex:97, 205`). -/
noncomputable def setCost (P : Finset (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ p ∈ P, prob.pointShapeDist p F

/-- Weighted cost of a shape `F` on a weighted finite point set `(S, w)`:
$\mathrm{dist}(S, F) = \sum_{p \in S} w(p) \mathrm{dist}(p, F)$ (`main.tex:205`). -/
noncomputable def weightedCost (S : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ p ∈ S, w p * prob.pointShapeDist p F

/-- Evaluation of `multisetCost` as the sum of mapped point-to-shape distances. -/
lemma multisetCost_eq_sum (P : Multiset (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    prob.multisetCost P F = (P.map (fun p ↦ prob.pointShapeDist p F)).sum := by
  rfl

/-- Evaluation of `setCost` as a finite sum over `P`. -/
lemma setCost_eq_sum (P : Finset (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    prob.setCost P F = ∑ p ∈ P, prob.pointShapeDist p F := by
  rfl

/-- Evaluation of `weightedCost` as a weighted finite sum over `S`. -/
lemma weightedCost_eq_sum (S : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) :
    prob.weightedCost S w F = ∑ p ∈ S, w p * prob.pointShapeDist p F := by
  rfl

/-- Agreement between `setCost` and `multisetCost` on `P.val`. -/
lemma setCost_eq_multisetCost (P : Finset (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    prob.setCost P F = prob.multisetCost P.val F := by
  rfl

/-- Nonnegativity of `multisetCost`. -/
lemma multisetCost_nonneg (P : Multiset (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ prob.multisetCost P F :=
  Multiset.sum_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩
    exact prob.pointShapeDist_nonneg p F

/-- Nonnegativity of `setCost`. -/
lemma setCost_nonneg (P : Finset (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ prob.setCost P F :=
  Finset.sum_nonneg fun p _ ↦ prob.pointShapeDist_nonneg p F

/-- Pointwise bound: if `p ∈ P`, then `dist(p, F) ≤ dist(P, F)`. -/
lemma pointShapeDist_le_multisetCost {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) (F : Set (EuclideanSpace ℝ (Fin d))) :
    prob.pointShapeDist p F ≤ prob.multisetCost P F := by
  classical
  have hmem : prob.pointShapeDist p F ∈ P.map (fun q ↦ prob.pointShapeDist q F) :=
    Multiset.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hmem
  rw [multisetCost, ht, Multiset.sum_cons]
  have ht_nonneg : 0 ≤ t.sum := Multiset.sum_nonneg fun x hx ↦ by
    have hx' : x ∈ P.map (fun q ↦ prob.pointShapeDist q F) := ht ▸ Multiset.mem_cons_of_mem hx
    rcases Multiset.mem_map.mp hx' with ⟨q, _, rfl⟩
    exact prob.pointShapeDist_nonneg q F
  linarith

/-- Pointwise bound on a finite set: if `p ∈ P`, then `dist(p, F) ≤ dist(P, F)`. -/
lemma pointShapeDist_le_setCost {P : Finset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) (F : Set (EuclideanSpace ℝ (Fin d))) :
    prob.pointShapeDist p F ≤ prob.setCost P F :=
  prob.pointShapeDist_le_multisetCost hp F

/-- Additivity of `multisetCost`. -/
lemma multisetCost_add (P Q : Multiset (EuclideanSpace ℝ (Fin d)))
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    prob.multisetCost (P + Q) F = prob.multisetCost P F + prob.multisetCost Q F := by
  simp only [multisetCost, Multiset.map_add, Multiset.sum_add]

/-- Cost of the empty multiset is zero. -/
@[simp]
lemma multisetCost_zero (F : Set (EuclideanSpace ℝ (Fin d))) :
    prob.multisetCost 0 F = 0 := by
  simp [multisetCost]

/-- **Definition 1** ($\epsilon$-coreset, `defn: epsiloncoreset`, `main.tex:202-207`):
a positively-weighted subset `(S, w)` of `P` approximating `dist(P, F)` within `(1 ± ε)`
for every shape `F ∈ prob.shapes`. -/
def IsEpsCoreset (P : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  S ⊆ P ∧ (∀ p ∈ S, 0 ≤ w p) ∧
    ∀ F ∈ prob.shapes, |prob.setCost P F - prob.weightedCost S w F| ≤ ε * prob.setCost P F

/-- Characterization of `IsEpsCoreset`. -/
lemma isEpsCoreset_iff {P : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {w : EuclideanSpace ℝ (Fin d) → ℝ} :
    prob.IsEpsCoreset P ε S w ↔
      S ⊆ P ∧ (∀ p ∈ S, 0 ≤ w p) ∧
        ∀ F ∈ prob.shapes, |prob.setCost P F - prob.weightedCost S w F| ≤ ε * prob.setCost P F := by
  rfl

/-- **Definition 2** (Sensitivity on a multiset, `defn:sensitivity`, `main.tex:211-217`):
$\sigma_P(p) := \inf\{\beta \ge 0 \mid \forall F \in \mathcal{F},\; \mathrm{dist}(p, F) \le
\beta\,\mathrm{dist}(P, F)\}$. -/
noncomputable def multisetSensitivity (P : Multiset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∀ F ∈ prob.shapes, prob.pointShapeDist p F ≤ β * prob.multisetCost P F}

/-- Point sensitivity on a finite point set `P` (`defn:sensitivity`, `main.tex:214`). -/
noncomputable def sensitivity (P : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  prob.multisetSensitivity P.val p

/-- Agreement between `sensitivity` and `multisetSensitivity` on `P.val`. -/
lemma sensitivity_eq_multisetSensitivity (P : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) :
    prob.sensitivity P p = prob.multisetSensitivity P.val p := by
  rfl

/-- Total sensitivity of a multiset `P`: $\mathfrak{S}_P = \sum_{p \in P} \sigma_P(p)$. -/
noncomputable def multisetTotalSensitivity (P : Multiset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (P.map (fun p ↦ prob.multisetSensitivity P p)).sum

/-- Total sensitivity of a finite point set `P`: $\mathfrak{S}_P = \sum_{p \in P} \sigma_P(p)$
(`defn:sensitivity`, `main.tex:219`). -/
noncomputable def totalSensitivity (P : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ p ∈ P, prob.sensitivity P p

/-- Evaluation of `multisetTotalSensitivity` as the sum of pointwise sensitivities. -/
lemma multisetTotalSensitivity_eq_sum (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    prob.multisetTotalSensitivity P = (P.map (fun p ↦ prob.multisetSensitivity P p)).sum := by
  rfl

/-- Evaluation of `totalSensitivity` as a finite sum over `P`. -/
lemma totalSensitivity_eq_sum (P : Finset (EuclideanSpace ℝ (Fin d))) :
    prob.totalSensitivity P = ∑ p ∈ P, prob.sensitivity P p := by
  rfl

/-- Agreement between `totalSensitivity` and `multisetTotalSensitivity` on `P.val`. -/
lemma totalSensitivity_eq_multisetTotalSensitivity (P : Finset (EuclideanSpace ℝ (Fin d))) :
    prob.totalSensitivity P = prob.multisetTotalSensitivity P.val := by
  rfl

/-- Total sensitivity function $\mathfrak{S}_n = \sup_{|P| = n} \mathfrak{S}_P$
(`defn:sensitivity`, `main.tex:220`). -/
noncomputable def totalSensitivityFn (n : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n ∧ s = prob.totalSensitivity P}

/-- Nonnegativity of `multisetSensitivity`. -/
lemma multisetSensitivity_nonneg (P : Multiset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : 0 ≤ prob.multisetSensitivity P p :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Nonnegativity of `sensitivity`. -/
lemma sensitivity_nonneg (P : Finset (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : 0 ≤ prob.sensitivity P p :=
  prob.multisetSensitivity_nonneg P.val p

/-- `1` is always a valid sensitivity bound when `p ∈ P`. -/
lemma multisetSensitivity_le_one {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) : prob.multisetSensitivity P p ≤ 1 := by
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, fun F _ ↦ ?_⟩
  simpa only [one_mul] using prob.pointShapeDist_le_multisetCost hp F

/-- Upper bound criterion for `multisetSensitivity`. -/
lemma multisetSensitivity_le {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ F ∈ prob.shapes, prob.pointShapeDist p F ≤ β * prob.multisetCost P F) :
    prob.multisetSensitivity P p ≤ β :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hβ, h⟩

/-- Fundamental defining inequality of sensitivity: for any `p ∈ P` and `F ∈ prob.shapes`,
$\mathrm{dist}(p, F) \le \sigma_P(p) \cdot \mathrm{dist}(P, F)$. -/
lemma pointShapeDist_le_multisetSensitivity_mul {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ prob.shapes) :
    prob.pointShapeDist p F ≤ prob.multisetSensitivity P p * prob.multisetCost P F := by
  set S := {β : ℝ | 0 ≤ β ∧ ∀ G ∈ prob.shapes, prob.pointShapeDist p G ≤ β * prob.multisetCost P G}
  have hSne : S.Nonempty := ⟨1, zero_le_one, fun G _ ↦ by
    simpa only [one_mul] using prob.pointShapeDist_le_multisetCost hp G⟩
  have hSbdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
  rcases eq_or_lt_of_le (prob.multisetCost_nonneg P F) with h0 | hpos
  · have hp0 : prob.pointShapeDist p F = 0 :=
      le_antisymm (h0 ▸ prob.pointShapeDist_le_multisetCost hp F) (prob.pointShapeDist_nonneg p F)
    rw [hp0, ← h0, mul_zero]
  · rw [← div_le_iff₀ hpos]
    exact le_csInf hSne fun β hβ ↦ (div_le_iff₀ hpos).mpr (hβ.2 F hF)

/-- Ratio lower bound on `multisetSensitivity` (matching the equivalent supremum formulation in
`defn:sensitivity`, `main.tex:216-217`). -/
lemma div_multisetCost_le_multisetSensitivity {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ prob.shapes) :
    prob.pointShapeDist p F / prob.multisetCost P F ≤ prob.multisetSensitivity P p := by
  rcases eq_or_lt_of_le (prob.multisetCost_nonneg P F) with h0 | hpos
  · rw [← h0, div_zero]
    exact prob.multisetSensitivity_nonneg P p
  · exact (div_le_iff₀ hpos).mpr (prob.pointShapeDist_le_multisetSensitivity_mul hp hF)

/-- Equivalence between the infimum and supremum definitions of sensitivity (`main.tex:214-217`,
taking `0 / 0 = 0`, which matches Lean's `div_zero`). -/
theorem multisetSensitivity_eq_sSup_div {P : Multiset (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) :
    prob.multisetSensitivity P p =
      sSup (insert (0 : ℝ) {r : ℝ | ∃ F ∈ prob.shapes,
        r = prob.pointShapeDist p F / prob.multisetCost P F}) := by
  set T := insert (0 : ℝ) {r : ℝ | ∃ F ∈ prob.shapes,
    r = prob.pointShapeDist p F / prob.multisetCost P F}
  have hTne : T.Nonempty := ⟨0, Set.mem_insert 0 _⟩
  have hTbdd : BddAbove T := ⟨1, by
    rintro r (rfl | ⟨F, _, rfl⟩)
    · exact zero_le_one
    · rcases eq_or_lt_of_le (prob.multisetCost_nonneg P F) with h0 | hpos
      · rw [← h0, div_zero]; exact zero_le_one
      · exact (div_le_one hpos).mpr (prob.pointShapeDist_le_multisetCost hp F)⟩
  apply le_antisymm
  · refine prob.multisetSensitivity_le (le_csSup hTbdd (Set.mem_insert 0 _)) fun F hF ↦ ?_
    rcases eq_or_lt_of_le (prob.multisetCost_nonneg P F) with h0 | hpos
    · have hp0 : prob.pointShapeDist p F = 0 :=
        le_antisymm (h0 ▸ prob.pointShapeDist_le_multisetCost hp F) (prob.pointShapeDist_nonneg p F)
      rw [hp0, ← h0, mul_zero]
    · rw [← div_le_iff₀ hpos]
      exact le_csSup hTbdd (Set.mem_insert_of_mem 0 ⟨F, hF, rfl⟩)
  · refine csSup_le hTne ?_
    rintro r (rfl | ⟨F, hF, rfl⟩)
    · exact prob.multisetSensitivity_nonneg P p
    · exact prob.div_multisetCost_le_multisetSensitivity hp hF

/-- Nonnegativity of `multisetTotalSensitivity`. -/
lemma multisetTotalSensitivity_nonneg (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    0 ≤ prob.multisetTotalSensitivity P :=
  Multiset.sum_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨p, _, rfl⟩
    exact prob.multisetSensitivity_nonneg P p

private lemma multiset_map_sum_le_card_mul {α : Type*} (P : Multiset α) (f : α → ℝ) (B : ℝ)
    (hf : ∀ x ∈ P, f x ≤ B) : (P.map f).sum ≤ (P.card : ℝ) * B := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    have ha : f a ≤ B := hf a (Multiset.mem_cons_self a s)
    have hs : (s.map f).sum ≤ (s.card : ℝ) * B :=
      ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)
    linarith

/-- Total sensitivity of any multiset `P` is at most `P.card`. -/
lemma multisetTotalSensitivity_le_card (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    prob.multisetTotalSensitivity P ≤ (P.card : ℝ) := by
  have h := multiset_map_sum_le_card_mul P (fun p ↦ prob.multisetSensitivity P p) 1
    (fun p hp ↦ prob.multisetSensitivity_le_one hp)
  simpa only [multisetTotalSensitivity, mul_one] using h

/-- Total sensitivity of any finite point set `P` is at most `P.card`. -/
lemma totalSensitivity_le_card (P : Finset (EuclideanSpace ℝ (Fin d))) :
    prob.totalSensitivity P ≤ (P.card : ℝ) :=
  prob.multisetTotalSensitivity_le_card P.val

/-- Upper bound on `totalSensitivityFn` when every `n`-point instance has total
sensitivity `≤ B`. -/
lemma totalSensitivityFn_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ P : Finset (EuclideanSpace ℝ (Fin d)), P.card = n → prob.totalSensitivity P ≤ B) :
    prob.totalSensitivityFn n ≤ B := by
  unfold totalSensitivityFn
  by_cases hne : {s : ℝ | ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = n ∧ s = prob.totalSensitivity P}.Nonempty
  · exact csSup_le hne fun s ⟨P, hcard, hs⟩ ↦ hs ▸ h P hcard
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hB

/-- `totalSensitivity P ≤ totalSensitivityFn P.card` for every finite point set `P`. -/
lemma totalSensitivity_le_totalSensitivityFn (P : Finset (EuclideanSpace ℝ (Fin d))) :
    prob.totalSensitivity P ≤ prob.totalSensitivityFn P.card := by
  refine le_csSup ?_ ⟨P, rfl, rfl⟩
  exact ⟨P.card, fun s ⟨Q, hQ, hs⟩ ↦ hs ▸ hQ ▸ prob.totalSensitivity_le_card Q⟩

/-- Monotonicity of sensitivity in the shape family: enlarging `shapes` increases sensitivity. -/
lemma multisetSensitivity_mono_shapes {prob₁ prob₂ : ShapeFittingProblem d}
    (hdist : prob₁.dist = prob₂.dist) (hshapes : prob₁.shapes ⊆ prob₂.shapes)
    (P : Multiset (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d))
    (hp : p ∈ P) :
    prob₁.multisetSensitivity P p ≤ prob₂.multisetSensitivity P p := by
  have hcost : ∀ q F, prob₁.pointShapeDist q F = prob₂.pointShapeDist q F := fun q F ↦ by
    simp only [pointShapeDist, hdist]
  have hmcost : ∀ F, prob₁.multisetCost P F = prob₂.multisetCost P F := fun F ↦ by
    simp only [multisetCost, hcost]
  refine prob₁.multisetSensitivity_le (prob₂.multisetSensitivity_nonneg P p) fun F hF ↦ ?_
  rw [hcost, hmcost]
  exact prob₂.pointShapeDist_le_multisetSensitivity_mul hp (hshapes hF)

/-- Weighted range $R_{F, r} = \{p \in P \mid w(p) \cdot \mathrm{dist}(p, F) \le r\}$
(`defn:shatteringdim`, `main.tex:234`). -/
noncomputable def weightedRange (P : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact P.filter (fun p ↦ w p * prob.pointShapeDist p F ≤ r)

/-- Membership characterization for `weightedRange`. -/
lemma mem_weightedRange_iff {P : Finset (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {F : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ prob.weightedRange P w F r ↔ p ∈ P ∧ w p * prob.pointShapeDist p F ≤ r := by
  classical
  simp [weightedRange]

/-- **Definition 3** (Dimension / shattering dimension of a shape fitting instance,
`defn:shatteringdim`, `main.tex:232-236`): the smallest $m \in \mathbb{N}$ such that for every
nonnegative weight function $w$ and every $A \subseteq P$ of size $a \ge 2$,
$|\{A \cap R_{F, r} \mid F \in \mathcal{F},\, r \ge 0\}| \le a^m$. -/
noncomputable def shatteringDim (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sInf {m : ℕ | ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ), (∀ p ∈ P, 0 ≤ w p) →
    ∀ A ⊆ P, 2 ≤ A.card →
      Set.ncard {S : Finset (EuclideanSpace ℝ (Fin d)) |
        ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} ≤ A.card ^ m}

/-- The defining property of `shatteringDim` always holds (the infimum is attained in `ℕ`). -/
theorem shatteringDim_spec (P : Finset (EuclideanSpace ℝ (Fin d))) :
    ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ), (∀ p ∈ P, 0 ≤ w p) →
      ∀ A ⊆ P, 2 ≤ A.card →
        Set.ncard {S : Finset (EuclideanSpace ℝ (Fin d)) |
          ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} ≤
          A.card ^ prob.shatteringDim P := by
  classical
  have hmem : P.card ∈ {m : ℕ | ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ), (∀ p ∈ P, 0 ≤ w p) →
      ∀ A ⊆ P, 2 ≤ A.card →
        Set.ncard {S : Finset (EuclideanSpace ℝ (Fin d)) |
          ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} ≤
          A.card ^ m} := by
    intro w _ A hAP hA2
    have hsub : {S : Finset (EuclideanSpace ℝ (Fin d)) |
        ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} ⊆
        (A.powerset : Set (Finset (EuclideanSpace ℝ (Fin d)))) := by
      rintro S ⟨F, _, r, _, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr Finset.inter_subset_left)
    calc Set.ncard _
        ≤ Set.ncard (A.powerset : Set (Finset (EuclideanSpace ℝ (Fin d)))) :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = A.powerset.card := Set.ncard_coe_finset _
      _ = 2 ^ A.card := Finset.card_powerset A
      _ ≤ A.card ^ A.card := Nat.pow_le_pow_left hA2 A.card
      _ ≤ A.card ^ P.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hAP)
  exact Nat.sInf_mem ⟨P.card, hmem⟩

/-- Upper bound criterion for `shatteringDim`. -/
lemma shatteringDim_le (P : Finset (EuclideanSpace ℝ (Fin d))) {m : ℕ}
    (hm : ∀ (w : EuclideanSpace ℝ (Fin d) → ℝ), (∀ p ∈ P, 0 ≤ w p) →
      ∀ A ⊆ P, 2 ≤ A.card →
        Set.ncard {S : Finset (EuclideanSpace ℝ (Fin d)) |
          ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} ≤ A.card ^ m) :
    prob.shatteringDim P ≤ m :=
  Nat.sInf_le hm

/-- Boolean concept class of weighted threshold ranges on the finite domain `P`. -/
noncomputable def rangeConceptClass (P : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    Cslib.MachineLearning.PACLearning.ConceptClass P Bool := by
  classical
  exact {c : P → Bool | ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧
    ∀ p : P, c p = decide (w p.1 * prob.pointShapeDist p.1 F ≤ r)}

/-- Membership characterization for `rangeConceptClass`. -/
lemma mem_rangeConceptClass_iff {P : Finset (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} {c : P → Bool} :
    c ∈ prob.rangeConceptClass P w ↔
      ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧
        ∀ p : P, c p = true ↔ w p.1 * prob.pointShapeDist p.1 F ≤ r := by
  classical
  simp only [rangeConceptClass, Set.mem_ofPred_eq]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦
    exists_congr fun r ↦ and_congr_right fun _ ↦ ?_
  refine forall_congr' fun p ↦ ?_
  constructor
  · intro h; rw [h, decide_eq_true_iff]
  · intro h; cases hc : c p <;> simp_all

/-- Worst-case VC dimension over all nonnegative weight functions `w` on `P`. -/
noncomputable def rangeVCDim (P : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup {v : ℕ | ∃ w : EuclideanSpace ℝ (Fin d) → ℝ, (∀ p ∈ P, 0 ≤ w p) ∧
    v = Cslib.MachineLearning.PACLearning.vcDim (prob.rangeConceptClass P w)}

/-- For every nonnegative weight function `w` on `P`, the VC dimension of `rangeConceptClass`
is bounded above by `rangeVCDim prob P`. -/
lemma vcDim_rangeConceptClass_le (P : Finset (EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) :
    Cslib.MachineLearning.PACLearning.vcDim (prob.rangeConceptClass P w) ≤
      prob.rangeVCDim P := by
  refine le_csSup ?_ ⟨w, hw, rfl⟩
  refine ⟨P.card, ?_⟩
  rintro v ⟨w', _, rfl⟩
  have hfin := Cslib.MachineLearning.PACLearning.hasFiniteVCDim_of_finite
    (prob.rangeConceptClass P w')
  exact csSup_le' fun n ⟨W, hWcard, _⟩ ↦ by
    subst hWcard
    simpa only [Fintype.card_coe] using W.card_le_univ

/-- Any subset `W ⊆ P` shattered by `rangeConceptClass P w` (for `w ≥ 0` on `P`) has size at most
`rangeVCDim prob P`. -/
lemma card_le_rangeVCDim_of_setShatters (P : Finset (EuclideanSpace ℝ (Fin d)))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    {W : Finset P}
    (hW : Cslib.MachineLearning.PACLearning.SetShatters (prob.rangeConceptClass P w) ↑W) :
    W.card ≤ prob.rangeVCDim P := by
  have hfin := Cslib.MachineLearning.PACLearning.hasFiniteVCDim_of_finite
    (prob.rangeConceptClass P w)
  exact (hW.card_le_vcDim hfin).trans (prob.vcDim_rangeConceptClass_le P hw)

/-- Upper bound criterion for `rangeVCDim`. -/
lemma rangeVCDim_le (P : Finset (EuclideanSpace ℝ (Fin d))) {v : ℕ}
    (hv : ∀ w : EuclideanSpace ℝ (Fin d) → ℝ, (∀ p ∈ P, 0 ≤ w p) →
      ∀ W : Finset P,
        Cslib.MachineLearning.PACLearning.SetShatters (prob.rangeConceptClass P w) ↑W →
          W.card ≤ v) :
    prob.rangeVCDim P ≤ v := by
  refine csSup_le' ?_
  rintro n ⟨w, hw, rfl⟩
  exact csSup_le' fun m ⟨W, hWcard, hsh⟩ ↦ hWcard ▸ hv w hw W hsh

/-- **Definition 4** (Projection of a point onto a shape, Section 3, `main.tex:276-279`):
`proj` assigns to each point `p` a nearest point `proj p ∈ F` attaining `pointShapeDist p F`. -/
def IsProjection (F : Set (EuclideanSpace ℝ (Fin d)))
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ p, proj p ∈ F ∧ prob.dist p (proj p) = prob.pointShapeDist p F

/-- Characterization of `IsProjection`. -/
lemma isProjection_iff {F : Set (EuclideanSpace ℝ (Fin d))}
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    prob.IsProjection F proj ↔
      ∀ p, proj p ∈ F ∧ prob.dist p (proj p) = prob.pointShapeDist p F := by
  rfl

/-- Projected multiset $\mathrm{proj}(P, F) = \{\mathrm{proj}(p, F) \mid p \in P\}$
(`main.tex:278`). -/
def projectMultiset (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Multiset (EuclideanSpace ℝ (Fin d))) : Multiset (EuclideanSpace ℝ (Fin d)) :=
  P.map proj

/-- Evaluation of `projectMultiset` as `Multiset.map`. -/
lemma projectMultiset_eq_map (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Multiset (EuclideanSpace ℝ (Fin d))) :
    projectMultiset proj P = P.map proj := by
  rfl

/-- Relaxed triangle inequality with constant `α ≥ 1` (`main.tex:283`). -/
def SatisfiesRelaxedTriangle (α : ℝ) : Prop :=
  1 ≤ α ∧ ∀ p q r, prob.dist p q ≤ α * (prob.dist p r + prob.dist r q)

/-- Characterization of `SatisfiesRelaxedTriangle`. -/
lemma satisfiesRelaxedTriangle_iff {α : ℝ} :
    prob.SatisfiesRelaxedTriangle α ↔
      1 ≤ α ∧ ∀ p q r, prob.dist p q ≤ α * (prob.dist p r + prob.dist r q) := by
  rfl

/-- Point-to-shape version of the relaxed triangle inequality: for any `p, q` and nonempty `F`,
$\mathrm{dist}(p, F) \le \alpha (\mathrm{dist}(p, q) + \mathrm{dist}(q, F))$. -/
lemma pointShapeDist_le_relaxedTriangle {α : ℝ} (hα : prob.SatisfiesRelaxedTriangle α)
    (p q : EuclideanSpace ℝ (Fin d)) {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F.Nonempty) :
    prob.pointShapeDist p F ≤ α * (prob.dist p q + prob.pointShapeDist q F) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα.1
  have hle : ∀ y ∈ F, prob.pointShapeDist p F - α * prob.dist p q ≤ α * prob.dist q y := by
    intro y hy
    have h1 := prob.pointShapeDist_le_dist p hy
    have h2 := hα.2 p y q
    linarith
  have hinf : (prob.pointShapeDist p F - α * prob.dist p q) / α ≤ prob.pointShapeDist q F := by
    refine le_csInf (hF.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (div_le_iff₀ hα_pos).mpr (by linarith [hle y hy])
  have := (div_le_iff₀ hα_pos).mp hinf
  linarith

end ShapeFittingProblem

/-! ### $(j, k)$-Projective Clustering with $z$-th Power of Euclidean Distance -/

/-- The $z$-th power of Euclidean distance on $\mathbb{R}^d$:
$\mathrm{dist}_z(p, q) = \|p - q\|_2^z$ (`main.tex:101, 265, 355`). -/
noncomputable def powEuclideanDist {d : ℕ} (z : ℝ)
    (p q : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (dist p q) ^ z

/-- Formula for `powEuclideanDist`. -/
lemma powEuclideanDist_apply {d : ℕ} (z : ℝ) (p q : EuclideanSpace ℝ (Fin d)) :
    powEuclideanDist z p q = (dist p q) ^ z := by
  rfl

/-- Continuity of `powEuclideanDist z` for `0 < z`. -/
lemma continuous_powEuclideanDist {d : ℕ} {z : ℝ} (hz : 0 < z) :
    Continuous (Function.uncurry (powEuclideanDist (d := d) z)) :=
  continuous_dist.rpow continuous_const fun _ ↦ Or.inr hz

/-- Nonnegativity of `powEuclideanDist z`. -/
lemma powEuclideanDist_nonneg {d : ℕ} (z : ℝ) (p q : EuclideanSpace ℝ (Fin d)) :
    0 ≤ powEuclideanDist z p q :=
  Real.rpow_nonneg dist_nonneg z

/-- `powEuclideanDist z p q = 0 ↔ p = q` when `0 < z`. -/
lemma powEuclideanDist_eq_zero_iff {d : ℕ} {z : ℝ} (hz : 0 < z)
    (p q : EuclideanSpace ℝ (Fin d)) :
    powEuclideanDist z p q = 0 ↔ p = q := by
  rw [powEuclideanDist, Real.rpow_eq_zero dist_nonneg hz.ne', dist_eq_zero]

/-- Symmetry of `powEuclideanDist z`. -/
lemma powEuclideanDist_symm {d : ℕ} (z : ℝ) (p q : EuclideanSpace ℝ (Fin d)) :
    powEuclideanDist z p q = powEuclideanDist z q p := by
  simp only [powEuclideanDist, dist_comm]

/-- For any nonempty closed set `F ⊆ ℝ^d` and `z > 0`, `powEuclideanDist z p` attains its minimum
on `F`, and the minimum equals `(Metric.infDist p F) ^ z`. -/
theorem exists_nearest_powEuclideanDist {d : ℕ} {z : ℝ} (hz : 0 < z)
    (p : EuclideanSpace ℝ (Fin d)) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hFne : F.Nonempty) (hFcl : IsClosed F) :
    ∃ q ∈ F, powEuclideanDist z p q = sInf (powEuclideanDist z p '' F) ∧
      dist p q = Metric.infDist p F := by
  obtain ⟨q₀, hq₀⟩ := hFne
  set K := F ∩ Metric.closedBall p (dist p q₀)
  have hKcomp : IsCompact K := (isCompact_closedBall p (dist p q₀)).inter_left hFcl
  have hKne : K.Nonempty := ⟨q₀, hq₀, Metric.mem_closedBall.mpr (by rw [dist_comm])⟩
  obtain ⟨q, hqK, hqmin⟩ :=
    hKcomp.exists_isMinOn hKne (continuous_const.dist continuous_id).continuousOn
  have hqF : q ∈ F := hqK.1
  have hq_le_all : ∀ y ∈ F, dist p q ≤ dist p y := fun y hy ↦ by
    by_cases hyK : dist p y ≤ dist p q₀
    · exact hqmin ⟨hy, by simpa [Metric.mem_closedBall, dist_comm] using hyK⟩
    · exact le_trans (by simpa [Metric.mem_closedBall, dist_comm] using hqK.2) (le_of_not_ge hyK)
  have hinfDist : dist p q = Metric.infDist p F := by
    have : Nonempty F := ⟨⟨q₀, hq₀⟩⟩
    refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem hqF)
    rw [Metric.infDist_eq_iInf]
    exact le_ciInf fun y ↦ hq_le_all y.1 y.2
  have hsInf : powEuclideanDist z p q = sInf (powEuclideanDist z p '' F) := by
    refine le_antisymm ?_
      (csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact powEuclideanDist_nonneg z p y⟩ ⟨q, hqF, rfl⟩)
    refine le_csInf ⟨powEuclideanDist z p q₀, q₀, hq₀, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact Real.rpow_le_rpow dist_nonneg (hq_le_all y hy) hz.le
  exact ⟨q, hqF, hsInf, hinfDist⟩

/-- The family of shapes for the $(j, k)$-projective clustering problem in $\mathbb{R}^d$:
all unions of $k$ affine $j$-flats (`main.tex:101`). -/
def projectiveShapes (d j k : ℕ) : Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {F | ∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
    (∀ i, (H i).IsKFlat j) ∧ F = ⋃ i : Fin k, (H i : Set (EuclideanSpace ℝ (Fin d)))}

/-- Membership characterization of `projectiveShapes`. -/
lemma mem_projectiveShapes_iff {d j k : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))} :
    F ∈ projectiveShapes d j k ↔
      ∃ H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        (∀ i, (H i).IsKFlat j) ∧ F = ⋃ i : Fin k, (H i : Set (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- Every shape in `projectiveShapes d j k` is nonempty when `1 ≤ k`. -/
lemma nonempty_of_mem_projectiveShapes {d j k : ℕ} (hk : 1 ≤ k)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ∈ projectiveShapes d j k) : F.Nonempty := by
  rcases hF with ⟨H, hH, rfl⟩
  obtain ⟨x, hx⟩ := (hH ⟨0, hk⟩).nonempty
  exact ⟨x, Set.mem_iUnion.mpr ⟨⟨0, hk⟩, hx⟩⟩

/-- Every shape in `projectiveShapes d j k` is closed. -/
lemma isClosed_of_mem_projectiveShapes {d j k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ∈ projectiveShapes d j k) : IsClosed F := by
  rcases hF with ⟨H, _, rfl⟩
  exact isClosed_iUnion_of_finite fun i ↦ AffineSubspace.isClosed_of_finiteDimensional (H i)

/-- The $(j, k)$-projective clustering shape fitting problem $(\mathbb{R}^d, \mathcal{F}_{j,k},
\|\cdot\|_2^z)$ for $1 \le k$ and $z > 0$ (`main.tex:101-102`). -/
noncomputable def projectiveClusteringProblem (d j k : ℕ) (hk : 1 ≤ k) (z : ℝ) (hz : 0 < z) :
    ShapeFittingProblem d where
  shapes := projectiveShapes d j k
  dist := powEuclideanDist z
  shapes_nonempty := fun _ hF ↦ nonempty_of_mem_projectiveShapes hk hF
  shapes_closed := fun _ hF ↦ isClosed_of_mem_projectiveShapes hF
  dist_continuous := continuous_powEuclideanDist hz
  dist_nonneg := powEuclideanDist_nonneg z
  dist_eq_zero_iff := powEuclideanDist_eq_zero_iff hz
  dist_symm := powEuclideanDist_symm z

/-- The shapes of `projectiveClusteringProblem` are `projectiveShapes d j k`. -/
@[simp]
lemma projectiveClusteringProblem_shapes {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z) :
    (projectiveClusteringProblem d j k hk z hz).shapes = projectiveShapes d j k := by
  rfl

/-- The distance function of `projectiveClusteringProblem` is `powEuclideanDist z`. -/
@[simp]
lemma projectiveClusteringProblem_dist {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z) :
    (projectiveClusteringProblem d j k hk z hz).dist = powEuclideanDist z := by
  rfl

/-- On `projectiveClusteringProblem`, every shape admits a nearest-point projection. -/
theorem exists_isProjection_projectiveClustering {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : F ∈ projectiveShapes d j k) :
    ∃ proj, (projectiveClusteringProblem d j k hk z hz).IsProjection F proj := by
  have hne := nonempty_of_mem_projectiveShapes hk hF
  have hcl := isClosed_of_mem_projectiveShapes hF
  choose proj hproj using fun p ↦ exists_nearest_powEuclideanDist hz p hne hcl
  exact ⟨proj, fun p ↦ ⟨(hproj p).1, (hproj p).2.1⟩⟩

/-- On `projectiveClusteringProblem`, `pointShapeDist p F = (Metric.infDist p F) ^ z`. -/
lemma pointShapeDist_projectiveClustering_eq {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (p : EuclideanSpace ℝ (Fin d)) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : F ∈ projectiveShapes d j k) :
    (projectiveClusteringProblem d j k hk z hz).pointShapeDist p F =
      (Metric.infDist p F) ^ z := by
  obtain ⟨q, _, hq1, hq2⟩ := exists_nearest_powEuclideanDist hz p
    (nonempty_of_mem_projectiveShapes hk hF) (isClosed_of_mem_projectiveShapes hF)
  rw [ShapeFittingProblem.pointShapeDist, projectiveClusteringProblem, ← hq1, powEuclideanDist, hq2]

/-- On a union of $k$ $j$-flats, `pointShapeDist p (⋃ i, H i)` equals the minimum over `i : Fin k`
of `(Metric.infDist p (H i)) ^ z`. -/
lemma pointShapeDist_projectiveShapes_eq_inf' {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (p : EuclideanSpace ℝ (Fin d)) (H : Fin k → AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (hH : ∀ i, (H i).IsKFlat j) :
    (projectiveClusteringProblem d j k hk z hz).pointShapeDist p
        (⋃ i : Fin k, (H i : Set (EuclideanSpace ℝ (Fin d)))) =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun i : Fin k ↦ (Metric.infDist p (H i : Set (EuclideanSpace ℝ (Fin d)))) ^ z) := by
  have hmem : (⋃ i : Fin k, (H i : Set (EuclideanSpace ℝ (Fin d)))) ∈ projectiveShapes d j k :=
    ⟨H, hH, rfl⟩
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  rw [pointShapeDist_projectiveClustering_eq hk hz p hmem]
  obtain ⟨q, hqU, _, hqdist⟩ := exists_nearest_powEuclideanDist hz p
    (nonempty_of_mem_projectiveShapes hk hmem) (isClosed_of_mem_projectiveShapes hmem)
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    exact Real.rpow_le_rpow Metric.infDist_nonneg
      (Metric.infDist_le_infDist_of_subset
        (Set.subset_iUnion (fun r : Fin k ↦ (H r : Set (EuclideanSpace ℝ (Fin d)))) i)
        (hH i).nonempty) hz.le
  · rcases Set.mem_iUnion.mp hqU with ⟨i, hqi⟩
    calc Finset.univ.inf' hne
            (fun r : Fin k ↦ (Metric.infDist p (H r : Set (EuclideanSpace ℝ (Fin d)))) ^ z)
        ≤ (Metric.infDist p (H i : Set (EuclideanSpace ℝ (Fin d)))) ^ z :=
          Finset.inf'_le _ (Finset.mem_univ i)
      _ ≤ (dist p q) ^ z :=
          Real.rpow_le_rpow Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hqi) hz.le
      _ = (Metric.infDist p (⋃ r : Fin k, (H r : Set (EuclideanSpace ℝ (Fin d))))) ^ z := by
          rw [hqdist]

/-- Exact characterization of `(0, k)`-projective shapes: unions of `k` $0$-flats are precisely the
ranges of `k`-tuples of points (nonempty finite subsets of size `≤ k`). -/
theorem mem_projectiveShapes_zero_iff {d k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} :
    F ∈ projectiveShapes d 0 k ↔ ∃ c : Fin k → EuclideanSpace ℝ (Fin d), F = Set.range c := by
  constructor
  · rintro ⟨H, hH, rfl⟩
    choose c hc using fun i ↦ AffineSubspace.isKFlat_zero_iff.mp (hH i)
    refine ⟨c, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_iUnion, Set.mem_range, hc, Set.mem_singleton_iff, eq_comm]
  · rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ AffineSubspace.mk' (c i) ⊥, fun i ↦ ?_, Set.ext fun x ↦ ?_⟩
    · rw [AffineSubspace.isKFlat_zero_iff]
      exact ⟨c i, Set.ext fun y ↦ by simp [vsub_eq_sub, sub_eq_zero]⟩
    · simp only [Set.mem_range, Set.mem_iUnion, SetLike.mem_coe, AffineSubspace.mem_mk',
        Submodule.mem_bot, vsub_eq_sub, sub_eq_zero, eq_comm]

/-- Positive scalar scaling invariance of sensitivity for `projectiveClusteringProblem`:
scaling every point in `P` by `t > 0` leaves all sensitivities unchanged. -/
theorem multisetSensitivity_smul_projectiveClustering {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ}
    (hz : 0 < z) {t : ℝ} (ht : 0 < t) (P : Multiset (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ P) :
    (projectiveClusteringProblem d j k hk z hz).multisetSensitivity (P.map (t • ·)) (t • p) =
      (projectiveClusteringProblem d j k hk z hz).multisetSensitivity P p := by
  set prob := projectiveClusteringProblem d j k hk z hz
  have hsmul_flat : ∀ (s : ℝ), s ≠ 0 → ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      H.IsKFlat j → (H.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) s)).IsKFlat j := by
    intro s hs H hH
    rw [AffineSubspace.isKFlat_iff_finrank] at hH ⊢
    refine ⟨hH.1.image _, ?_⟩
    have hdir : (H.map (AffineMap.homothety (0 : EuclideanSpace ℝ (Fin d)) s)).direction =
        H.direction.map
          (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin d)) s hs).toLinearMap := by
      rw [AffineSubspace.map_direction]
      congr 1
      ext x
      simp [AffineMap.homothety_linear]
    rw [hdir, LinearEquiv.finrank_map_eq]
    exact hH.2
  have hsmul_shape : ∀ (s : ℝ), s ≠ 0 → ∀ F ∈ projectiveShapes d j k,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ s • x) '' F ∈ projectiveShapes d j k := by
    rintro s hs F ⟨H, hH, rfl⟩
    refine ⟨fun i ↦ (H i).map (AffineMap.homothety 0 s), fun i ↦ hsmul_flat s hs (H i) (hH i), ?_⟩
    ext x
    simp only [Set.mem_image, Set.mem_iUnion, SetLike.mem_coe, AffineSubspace.mem_map,
      AffineMap.homothety_apply, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
    constructor
    · rintro ⟨y, ⟨i, hy⟩, rfl⟩; exact ⟨i, y, hy, rfl⟩
    · rintro ⟨i, y, hy, rfl⟩; exact ⟨y, ⟨i, hy⟩, rfl⟩
  have hdist_scale : ∀ (s : ℝ), 0 < s → ∀ (q : EuclideanSpace ℝ (Fin d))
      (F : Set (EuclideanSpace ℝ (Fin d))), F.Nonempty →
      prob.pointShapeDist (s • q) ((fun x ↦ s • x) '' F) = s ^ z * prob.pointShapeDist q F := by
    intro s hs q F _
    change sInf ((fun y ↦ dist (s • q) y ^ z) '' ((fun x ↦ s • x) '' F)) =
      s ^ z * sInf ((fun y ↦ dist q y ^ z) '' F)
    have hset : (fun y ↦ dist (s • q) y ^ z) '' ((fun x ↦ s • x) '' F) =
        (fun r ↦ s ^ z * r) '' ((fun y ↦ dist q y ^ z) '' F) := by
      ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨dist q y ^ z, ⟨y, hy, rfl⟩, ?_⟩
        rw [dist_smul₀, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le dist_nonneg]
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨s • y, ⟨y, hy, rfl⟩, ?_⟩
        rw [dist_smul₀, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le dist_nonneg]
    rw [hset, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (Real.rpow_nonneg hs.le z)]
    rfl
  have hcost_scale : ∀ (s : ℝ), 0 < s → ∀ (Q : Multiset (EuclideanSpace ℝ (Fin d)))
      (F : Set (EuclideanSpace ℝ (Fin d))), F.Nonempty →
      prob.multisetCost (Q.map (s • ·)) ((fun x ↦ s • x) '' F) = s ^ z * prob.multisetCost Q F := by
    intro s hs Q F hF
    simp only [ShapeFittingProblem.multisetCost, Multiset.map_map, Function.comp_def]
    have heq : (Q.map fun x ↦ prob.pointShapeDist (s • x) ((fun y ↦ s • y) '' F)) =
        (Q.map fun x ↦ s ^ z * prob.pointShapeDist x F) :=
      Multiset.map_congr rfl fun x _ ↦ hdist_scale s hs x F hF
    rw [heq]
    clear heq
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons a Q ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]
  have hp' : t • p ∈ P.map (t • ·) := Multiset.mem_map.mpr ⟨p, hp, rfl⟩
  have htz : 0 < t ^ z := Real.rpow_pos_of_pos ht z
  apply le_antisymm
  · refine prob.multisetSensitivity_le (prob.multisetSensitivity_nonneg P p) fun F hF ↦ ?_
    set F₀ := (fun x : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • x) '' F
    have hF₀ : F₀ ∈ projectiveShapes d j k := hsmul_shape t⁻¹ (inv_ne_zero ht.ne') F hF
    have hF₀ne : F₀.Nonempty := nonempty_of_mem_projectiveShapes hk hF₀
    have hF_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) '' F₀ = F := by
      ext x
      simp only [F₀, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rwa [smul_inv_smul₀ ht.ne']
      · intro hx
        exact ⟨t⁻¹ • x, ⟨x, hx, rfl⟩, smul_inv_smul₀ ht.ne' x⟩
    have h1 := prob.pointShapeDist_le_multisetSensitivity_mul hp hF₀
    rw [← hF_eq, hdist_scale t ht p F₀ hF₀ne, hcost_scale t ht P F₀ hF₀ne]
    nlinarith
  · refine prob.multisetSensitivity_le (prob.multisetSensitivity_nonneg (P.map (t • ·)) (t • p))
      fun F hF ↦ ?_
    have hFt : (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x) '' F ∈ projectiveShapes d j k :=
      hsmul_shape t ht.ne' F hF
    have hFne : F.Nonempty := nonempty_of_mem_projectiveShapes hk hF
    have h1 := prob.pointShapeDist_le_multisetSensitivity_mul hp' hFt
    rw [hdist_scale t ht p F hFne, hcost_scale t ht P F hFne] at h1
    nlinarith

end Papers.arxiv_1209_4893
