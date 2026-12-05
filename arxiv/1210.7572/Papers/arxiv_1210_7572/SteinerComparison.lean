module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lily Briggs and Mukkai Krishnamoorthy,
   "Exploration of Network Scaling: Variations on Optimal Channel Networks", arXiv:1210.7572,
   https://arxiv.org/abs/1210.7572 (DOI: 10.1073/pnas.1313866110). Original preprint copyright
   (c) 2012 Lily Briggs and Mukkai Krishnamoorthy (retained under CC BY 3.0), licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties.
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_1210_7572.ChannelTree
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Steiner Tree Comparison and Exact 2x2 Crossover Analysis

This module formalizes the terminal-weighted Euclidean channel energy and the exact `2 × 2`
comparison between Euclidean Steiner trees and realistic-length Optimal Channel Networks (OCNs)
from Section 5 (`Alternative_Models.tex`) of Briggs and
Krishnamoorthy, *Exploration of Network Scaling: Variations on Optimal Channel Networks*
(`arXiv:1210.7572`):

1. **Terminal-weighted directed Euclidean tree energy**:
   `terminalArea D T x` counts terminal nodes `y ∈ T` reaching `x` in `D`, specializing to
   `area D x` when `T = Finset.univ` (`terminalArea_eq_area_of_eq_univ`), satisfying the recursive
   out-forest identity `terminalArea_eq_sum_children_add_ite`, and staying positive whenever all
   upstream sources belong to `T` (`one_le_terminalArea_of_forall_leaf_mem`). The Euclidean energy
   `euclideanEnergy pos T γ D r` weights each non-outlet link by `(terminalArea D T x : ℝ) ^ γ`
   times Euclidean distance `dist (pos x) (pos (parent D r x))`, reducing to `energy` on
   `T = Finset.univ` (`euclideanEnergy_univ_eq_energy`) and to `totalEuclideanLength pos D r` at
   `γ = 0` (`euclideanEnergy_zero_eq_totalLength`, `euclideanEnergy_zero_le_of_minLength`).
2. **Exact `2 × 2` realistic-length OCN (`ocnStar2x2`)**:
   using `pt2` and `gridCorner2x2` on `EuclideanSpace ℝ (Fin 2)`, `ocnStar2x2` directs
   `1, 2, 3 → 0` over both `⊤ : SimpleGraph (Fin 4)` and the `2 × 2` 8-neighbor grid graph
   `grid8Neighbor2x2`, with areas `[4, 1, 1, 1]`, Euclidean link lengths `1, 1, √2`, constant
   energy `euclideanEnergy_ocnStar2x2`: `2 + √2`, and global optimality on `grid8Neighbor2x2` for
   all `1 / 2 ≤ γ` (`isOptimalChannelNetwork_ocnStar2x2_of_half_le`, and at `γ = 1 / 2` in
   `isOptimalChannelNetwork_ocnStar2x2_half`).
3. **Exact `2 × 2` Steiner tree (`steinerPos2x2`, `steiner2x2`)**:
   with Steiner points `4 = (1 / (2 * √3), 1 / 2)` and `5 = (1 - 1 / (2 * √3), 1 / 2)` and
   directed arcs `1, 3 → 5 → 4 → 0` and `2 → 4`, `steiner2x2` is a valid channel network on
   `⊤ : SimpleGraph (Fin 6)` with terminal areas `[4, 1, 1, 1, 3, 2]`, edge lengths
   `1 / √3, 1 / √3, 1 / √3, 1 / √3, 1 - 1 / √3`, total length `1 + √3`, and exact energy
   `euclideanEnergy_steiner2x2`: `√3 + (1 - 1 / √3) * 2 ^ γ + (1 / √3) * 3 ^ γ`.
4. **Unique crossover and rational enclosure**:
   strict monotonicity and continuity yield a unique crossover `γ* ∈ (0, 1)`
   (`existsUnique_crossover_2x2`, `crossover2x2`), below which the Steiner tree has strictly
   smaller energy and above which `ocnStar2x2` has strictly smaller energy, together with the
   certified rational enclosure `41 / 74 < γ* < 56 / 101` (implying `0.554 < γ* < 0.5545`,
   matching Table 3's `0.55433153188825812933`).

## Main declarations

- `Papers.arxiv_1210_7572.terminalArea`, `Papers.arxiv_1210_7572.terminalArea_def`,
  `Papers.arxiv_1210_7572.terminalArea_eq_area_of_eq_univ`,
  `Papers.arxiv_1210_7572.terminalArea_eq_sum_children_add_ite`,
  `Papers.arxiv_1210_7572.one_le_terminalArea_of_mem_T`,
  `Papers.arxiv_1210_7572.one_le_terminalArea_of_forall_leaf_mem`,
  `Papers.arxiv_1210_7572.two_le_terminalArea_of_steinerBranch`
- `Papers.arxiv_1210_7572.euclideanEnergy`,
  `Papers.arxiv_1210_7572.totalEuclideanLength`,
  `Papers.arxiv_1210_7572.euclideanEnergy_univ_eq_energy`,
  `Papers.arxiv_1210_7572.euclideanEnergy_zero_eq_totalLength`,
  `Papers.arxiv_1210_7572.euclideanEnergy_zero_le_of_minLength`
- `Papers.arxiv_1210_7572.pt2`, `Papers.arxiv_1210_7572.dist_pt2`,
  `Papers.arxiv_1210_7572.gridCorner2x2`,
  `Papers.arxiv_1210_7572.grid8Neighbor2x2`, `Papers.arxiv_1210_7572.ocnStar2x2`,
  `Papers.arxiv_1210_7572.isChannelNetwork_ocnStar2x2`,
  `Papers.arxiv_1210_7572.isChannelNetwork_grid8Neighbor2x2_ocnStar2x2`,
  `Papers.arxiv_1210_7572.euclideanEnergy_ocnStar2x2`,
  `Papers.arxiv_1210_7572.isOptimalChannelNetwork_ocnStar2x2_of_half_le`,
  `Papers.arxiv_1210_7572.isOptimalChannelNetwork_ocnStar2x2_half`
- `Papers.arxiv_1210_7572.steinerPos2x2`, `Papers.arxiv_1210_7572.steiner2x2`,
  `Papers.arxiv_1210_7572.isChannelNetwork_steiner2x2`,
  `Papers.arxiv_1210_7572.terminalArea_steiner2x2`,
  `Papers.arxiv_1210_7572.dist_steinerPos2x2`,
  `Papers.arxiv_1210_7572.euclideanEnergy_steiner2x2`,
  `Papers.arxiv_1210_7572.totalEuclideanLength_steiner2x2`
- `Papers.arxiv_1210_7572.euclideanEnergy_steiner2x2_zero_lt`,
  `Papers.arxiv_1210_7572.euclideanEnergy_ocnStar2x2_one_lt`,
  `Papers.arxiv_1210_7572.strictMono_euclideanEnergy_steiner2x2`,
  `Papers.arxiv_1210_7572.existsUnique_crossover_2x2`,
  `Papers.arxiv_1210_7572.crossover2x2`,
  `Papers.arxiv_1210_7572.crossover2x2_rational_enclosure`,
  `Papers.arxiv_1210_7572.crossover2x2_enclosure`

## Source correspondence

- `Alternative_Models.tex`:
  - Terminal-node area, Euclidean energy, and `γ = 0` minimum-length comparison: `terminalArea`,
    `euclideanEnergy`, `totalEuclideanLength`, `euclideanEnergy_univ_eq_energy`,
    `euclideanEnergy_zero_eq_totalLength`, `euclideanEnergy_zero_le_of_minLength`.
  - Figure `\label{fig:2x2pics}` (`2 × 2` Steiner tree and realistic-length OCN):
    `gridCorner2x2`, `grid8Neighbor2x2`, `ocnStar2x2`, `euclideanEnergy_ocnStar2x2`,
    `isOptimalChannelNetwork_ocnStar2x2_of_half_le`, `isOptimalChannelNetwork_ocnStar2x2_half`,
    `steinerPos2x2`, `steiner2x2`, `euclideanEnergy_steiner2x2`.
  - Figure `\label{fig:2x2graph}` and Table `\label{tab:crossovers}` (`2 × 2` crossover
    `0.55433153188825812933`): `euclideanEnergy_steiner2x2_zero_lt`,
    `euclideanEnergy_ocnStar2x2_one_lt`, `strictMono_euclideanEnergy_steiner2x2`,
    `existsUnique_crossover_2x2`, `crossover2x2`, `crossover2x2_rational_enclosure`,
    `crossover2x2_enclosure`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1210_7572

section TerminalAreaAndEuclideanEnergy
variable {V : Type*} [Fintype V]

/-- The terminal drainage area of node `x` in `D` with respect to terminal set `T`: the number of
terminal nodes `y ∈ T` whose directed paths reach `x`. -/
noncomputable def terminalArea (D : Digraph V) (T : Finset V) (x : V) : ℕ :=
  (@Finset.filter V (fun y ↦ y ∈ T ∧ Relation.ReflTransGen D.Adj y x)
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `terminalArea`. -/
lemma terminalArea_def (D : Digraph V) (T : Finset V) (x : V) :
    terminalArea D T x =
      (@Finset.filter V (fun y ↦ y ∈ T ∧ Relation.ReflTransGen D.Adj y x)
        (Classical.decPred _) Finset.univ).card := rfl

private noncomputable def terminalCone (D : Digraph V) (T : Finset V) (z : V) : Finset V :=
  @Finset.filter V (fun y ↦ y ∈ T ∧ ReflTransGen D.Adj y z) (Classical.decPred _) Finset.univ

private lemma mem_terminalCone_iff {D : Digraph V} {T : Finset V} {y z : V} :
    y ∈ terminalCone D T z ↔ y ∈ T ∧ ReflTransGen D.Adj y z := by
  classical simp [terminalCone]

private lemma card_terminalCone_eq_terminalArea (D : Digraph V) (T : Finset V) (z : V) :
    (terminalCone D T z).card = terminalArea D T z := rfl

/-- When `T = Finset.univ`, `terminalArea D Finset.univ x` equals `area D x`. -/
@[simp] theorem terminalArea_univ (D : Digraph V) (x : V) :
    terminalArea D Finset.univ x = area D x := by
  classical
  rw [terminalArea_def, area_def]
  exact congrArg Finset.card (by ext y; simp)

/-- When all vertices are terminals (`T = Finset.univ`), `terminalArea D T x` equals `area D x`. -/
theorem terminalArea_eq_area_of_eq_univ {D : Digraph V} {T : Finset V} (hT : T = Finset.univ)
    (x : V) : terminalArea D T x = area D x :=
  hT ▸ terminalArea_univ D x

/-- Terminal area never exceeds full node area. -/
theorem terminalArea_le_area (D : Digraph V) (T : Finset V) (x : V) :
    terminalArea D T x ≤ area D x := by
  rw [terminalArea_def, area_def]
  exact Finset.card_le_card fun y hy ↦
    (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_univ y, ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hy).2.2⟩

/-- Terminal area at any node is at most `T.card`. -/
theorem terminalArea_le_card (D : Digraph V) (T : Finset V) (x : V) :
    terminalArea D T x ≤ T.card := by
  classical
  rw [← card_terminalCone_eq_terminalArea]
  exact Finset.card_le_card fun y hy ↦ (mem_terminalCone_iff.mp hy).1

/-- Every terminal node `x ∈ T` has `terminalArea D T x ≥ 1`. -/
theorem one_le_terminalArea_of_mem_T (D : Digraph V) {T : Finset V} {x : V} (hx : x ∈ T) :
    1 ≤ terminalArea D T x := by
  rw [← card_terminalCone_eq_terminalArea]
  exact Finset.card_pos.mpr ⟨x, mem_terminalCone_iff.mpr ⟨hx, .refl⟩⟩

/-- Every terminal node `x ∈ T` has positive terminal area. -/
theorem terminalArea_pos_of_mem_T (D : Digraph V) {T : Finset V} {x : V} (hx : x ∈ T) :
    0 < terminalArea D T x :=
  one_le_terminalArea_of_mem_T D hx

/-- In a channel network, the outlet `r` has terminal area equal to `T.card`. -/
theorem terminalArea_root {G : SimpleGraph V} {r : V} {D : Digraph V}
    (h : IsChannelNetwork G r D) (T : Finset V) : terminalArea D T r = T.card := by
  classical
  rw [← card_terminalCone_eq_terminalArea]
  have heq : terminalCone D T r = T := by
    ext y
    simp only [mem_terminalCone_iff, and_iff_left_iff_imp]
    intro _
    exact h.reflTransGen_root y
  rw [heq]

private lemma terminalCone_disjoint {D : Digraph V} (h : D.reverse.IsOutForest) (T : Finset V)
    {c₁ c₂ x : V} (hc₁ : D.Adj c₁ x) (hc₂ : D.Adj c₂ x) (hne : c₁ ≠ c₂) :
    Disjoint (terminalCone D T c₁) (terminalCone D T c₂) := by
  refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  have hy₁' := Digraph.reflTransGen_reverse_iff.mpr (mem_terminalCone_iff.mp hy₁).2
  have hy₂' := Digraph.reflTransGen_reverse_iff.mpr (mem_terminalCone_iff.mp hy₂).2
  rcases h.comparable_of_reflTransGen_right hy₁' hy₂' with h12 | h21
  · cases Digraph.reflTransGen_reverse_iff.mp h12 using
        Relation.ReflTransGen.head_induction_on with
    | refl => exact hne rfl
    | head h₂z hzc₁ _ =>
      rw [h.eq_of_adj_right h₂z hc₂] at hzc₁
      exact h.isAcyclic x (Digraph.transGen_reverse_iff.mpr (TransGen.tail' hzc₁ hc₁))
  · cases Digraph.reflTransGen_reverse_iff.mp h21 using
        Relation.ReflTransGen.head_induction_on with
    | refl => exact hne rfl
    | head h₁z hzc₂ _ =>
      rw [h.eq_of_adj_right h₁z hc₁] at hzc₂
      exact h.isAcyclic x (Digraph.transGen_reverse_iff.mpr (TransGen.tail' hzc₂ hc₂))

/-- Recursive terminal-area identity: when `D.reverse` is an out-forest, `terminalArea D T x`
equals the sum of `terminalArea D T y` over `y ∈ children D x` plus `1` if `x ∈ T`. -/
theorem terminalArea_eq_sum_children_add_ite {D : Digraph V} (h : D.reverse.IsOutForest)
    (T : Finset V) (x : V) :
    terminalArea D T x =
      (∑ y ∈ children D x, terminalArea D T y) +
        @ite ℕ (x ∈ T) (Classical.propDecidable _) 1 0 := by
  classical
  have hdisj : ((children D x : Set V)).PairwiseDisjoint (terminalCone D T) :=
    fun c₁ hc₁ c₂ hc₂ hne ↦ terminalCone_disjoint h T
      (mem_children_iff.mp hc₁) (mem_children_iff.mp hc₂) hne
  have hx_not : x ∉ (children D x).biUnion (terminalCone D T) := by
    intro hx
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
    exact h.isAcyclic x (Digraph.transGen_reverse_iff.mpr
      (TransGen.tail' (mem_terminalCone_iff.mp hxc).2 (mem_children_iff.mp hc)))
  simp_rw [← card_terminalCone_eq_terminalArea D T]
  by_cases hxT : x ∈ T
  · have hunion : terminalCone D T x = insert x ((children D x).biUnion (terminalCone D T)) := by
      ext y
      simp only [mem_terminalCone_iff, Finset.mem_insert, Finset.mem_biUnion, mem_children_iff]
      constructor
      · rintro ⟨hyT, hyx⟩
        rcases Relation.ReflTransGen.cases_tail hyx with rfl | ⟨c, hyc, hcx⟩
        · exact .inl rfl
        · exact .inr ⟨c, hcx, hyT, hyc⟩
      · rintro (rfl | ⟨c, hcx, hyT, hyc⟩)
        exacts [⟨hxT, .refl⟩, ⟨hyT, hyc.tail hcx⟩]
    split_ifs
    rw [hunion, Finset.card_insert_of_notMem hx_not, Finset.card_biUnion hdisj]
  · have hunion : terminalCone D T x = (children D x).biUnion (terminalCone D T) := by
      ext y
      simp only [mem_terminalCone_iff, Finset.mem_biUnion, mem_children_iff]
      constructor
      · rintro ⟨hyT, hyx⟩
        rcases Relation.ReflTransGen.cases_tail hyx with rfl | ⟨c, hyc, hcx⟩
        · exact (hxT hyT).elim
        · exact ⟨c, hcx, hyT, hyc⟩
      · rintro ⟨c, hcx, hyT, hyc⟩
        exact ⟨hyT, hyc.tail hcx⟩
    split_ifs
    rw [add_zero, hunion, Finset.card_biUnion hdisj]

/-- Channel-network specialization of `terminalArea_eq_sum_children_add_ite`. -/
theorem IsChannelNetwork.terminalArea_eq_sum_children_add_ite {G : SimpleGraph V} {r : V}
    {D : Digraph V} (h : IsChannelNetwork G r D) (T : Finset V) (x : V) :
    terminalArea D T x =
      (∑ y ∈ children D x, terminalArea D T y) +
        @ite ℕ (x ∈ T) (Classical.propDecidable _) 1 0 :=
  _root_.Papers.arxiv_1210_7572.terminalArea_eq_sum_children_add_ite h.isOutForest_reverse T x

/-- When `D.reverse` is an out-forest and `x ∈ T`, `terminalArea D T x` equals the sum of
`terminalArea D T y` over `y ∈ children D x` plus `1`. -/
theorem terminalArea_eq_sum_children_add_one_of_mem {D : Digraph V} (h : D.reverse.IsOutForest)
    {T : Finset V} {x : V} (hx : x ∈ T) :
    terminalArea D T x = (∑ y ∈ children D x, terminalArea D T y) + 1 := by
  rw [terminalArea_eq_sum_children_add_ite h T x]
  split_ifs
  rfl

/-- When `D.reverse` is an out-forest and `x ∉ T`, `terminalArea D T x` equals the sum of
`terminalArea D T y` over `y ∈ children D x`. -/
theorem terminalArea_eq_sum_children_of_notMem {D : Digraph V} (h : D.reverse.IsOutForest)
    {T : Finset V} {x : V} (hx : x ∉ T) :
    terminalArea D T x = ∑ y ∈ children D x, terminalArea D T y := by
  rw [terminalArea_eq_sum_children_add_ite h T x]
  split_ifs
  rfl

/-- In a finite acyclic digraph where every upstream leaf (source) belongs to `T`, every node
has terminal area at least `1`. -/
theorem one_le_terminalArea_of_forall_leaf_mem {D : Digraph V} (hacyc : D.IsAcyclic)
    {T : Finset V} (hleaf : ∀ s : V, D.IsSource s → s ∈ T) (x : V) :
    1 ≤ terminalArea D T x := by
  obtain ⟨s, hs, hsx⟩ := hacyc.exists_isSource_reflTransGen x
  rw [← card_terminalCone_eq_terminalArea]
  exact Finset.card_pos.mpr ⟨s, mem_terminalCone_iff.mpr ⟨hleaf s hs, hsx⟩⟩

/-- In a reverse out-forest whose upstream leaves lie in `T`, any branching node `x` with at
least two direct children has terminal area at least `2`. -/
theorem two_le_terminalArea_of_steinerBranch {D : Digraph V} (h : D.reverse.IsOutForest)
    {T : Finset V} (hleaf : ∀ s : V, D.IsSource s → s ∈ T) {x : V}
    (hdeg : 2 ≤ (children D x).card) : 2 ≤ terminalArea D T x := by
  have hacyc : D.IsAcyclic := Digraph.isAcyclic_reverse_iff.mp h.isAcyclic
  rw [terminalArea_eq_sum_children_add_ite h T x]
  have hsum : (children D x).card ≤ ∑ y ∈ children D x, terminalArea D T y := by
    calc (children D x).card = ∑ _y ∈ children D x, 1 := by simp
      _ ≤ ∑ y ∈ children D x, terminalArea D T y :=
        Finset.sum_le_sum fun y _ ↦ one_le_terminalArea_of_forall_leaf_mem hacyc hleaf y
  omega

/-- Terminal-weighted Euclidean channel energy `H_γ(D)` for a network embedded via `pos` in `ℝ²`
with terminal set `T`, exponent `γ`, and outlet `r`:
`∑ x ∈ univ.erase r, (terminalArea D T x : ℝ) ^ γ * dist (pos x) (pos (parent D r x))`. -/
noncomputable def euclideanEnergy (pos : V → EuclideanSpace ℝ (Fin 2)) (T : Finset V) (γ : ℝ)
    (D : Digraph V) (r : V) : ℝ :=
  ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r,
    ((terminalArea D T x : ℝ) ^ γ) * dist (pos x) (pos (parent D r x))

/-- Definitional unfolding of `euclideanEnergy`. -/
lemma euclideanEnergy_def (pos : V → EuclideanSpace ℝ (Fin 2)) (T : Finset V) (γ : ℝ)
    (D : Digraph V) (r : V) :
    euclideanEnergy pos T γ D r =
      ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r,
        ((terminalArea D T x : ℝ) ^ γ) * dist (pos x) (pos (parent D r x)) := rfl

/-- Total Euclidean link length of the directed tree `D` with outlet `r` and node positions
`pos`. -/
noncomputable def totalEuclideanLength (pos : V → EuclideanSpace ℝ (Fin 2)) (D : Digraph V)
    (r : V) : ℝ :=
  ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r, dist (pos x) (pos (parent D r x))

/-- Definitional unfolding of `totalEuclideanLength`. -/
lemma totalEuclideanLength_def (pos : V → EuclideanSpace ℝ (Fin 2)) (D : Digraph V) (r : V) :
    totalEuclideanLength pos D r =
      ∑ x ∈ @Finset.erase V (Classical.decEq V) Finset.univ r,
        dist (pos x) (pos (parent D r x)) := rfl

/-- Total Euclidean link length is always nonnegative. -/
theorem totalEuclideanLength_nonneg (pos : V → EuclideanSpace ℝ (Fin 2)) (D : Digraph V)
    (r : V) : 0 ≤ totalEuclideanLength pos D r := by
  rw [totalEuclideanLength_def]
  exact Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Terminal-weighted Euclidean channel energy is always nonnegative. -/
theorem euclideanEnergy_nonneg (pos : V → EuclideanSpace ℝ (Fin 2)) (T : Finset V) (γ : ℝ)
    (D : Digraph V) (r : V) : 0 ≤ euclideanEnergy pos T γ D r := by
  rw [euclideanEnergy_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) γ) dist_nonneg

/-- When `T = Finset.univ`, `euclideanEnergy` coincides with `energy` using Euclidean link
lengths `fun u v ↦ dist (pos u) (pos v)`. -/
theorem euclideanEnergy_univ_eq_energy (pos : V → EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (D : Digraph V) (r : V) :
    euclideanEnergy pos Finset.univ γ D r = energy (fun u v ↦ dist (pos u) (pos v)) γ D r := by
  rw [euclideanEnergy_def, energy_def]
  simp_rw [terminalArea_univ]

/-- At `γ = 0`, `euclideanEnergy` reduces to `totalEuclideanLength`. -/
@[simp] theorem euclideanEnergy_zero_eq_totalLength (pos : V → EuclideanSpace ℝ (Fin 2))
    (T : Finset V) (D : Digraph V) (r : V) :
    euclideanEnergy pos T 0 D r = totalEuclideanLength pos D r := by
  simp [euclideanEnergy_def, totalEuclideanLength_def]

/-- At `γ = 0`, any tree `(D, r)` with smaller or equal total Euclidean length than `(D', r')`
achieves smaller or equal `euclideanEnergy` regardless of Steiner terminals. -/
theorem euclideanEnergy_zero_le_of_minLength {W : Type*} [Fintype W]
    {pos : V → EuclideanSpace ℝ (Fin 2)} {T : Finset V} {D : Digraph V} {r : V}
    {pos' : W → EuclideanSpace ℝ (Fin 2)} {T' : Finset W} {D' : Digraph W} {r' : W}
    (hmin : totalEuclideanLength pos D r ≤ totalEuclideanLength pos' D' r') :
    euclideanEnergy pos T 0 D r ≤ euclideanEnergy pos' T' 0 D' r' := by
  simpa only [euclideanEnergy_zero_eq_totalLength] using hmin

/-- Same-graph specialization of `euclideanEnergy_zero_le_of_minLength`: any channel network
minimizing `totalEuclideanLength` on `(G, r)` minimizes `euclideanEnergy pos T 0`. -/
theorem euclideanEnergy_zero_le_of_isMinLengthOn {G : SimpleGraph V} {r : V}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {T : Finset V} {D : Digraph V}
    (hmin : ∀ D' : Digraph V, IsChannelNetwork G r D' →
      totalEuclideanLength pos D r ≤ totalEuclideanLength pos D' r)
    {D' : Digraph V} (hD' : IsChannelNetwork G r D') :
    euclideanEnergy pos T 0 D r ≤ euclideanEnergy pos T 0 D' r :=
  euclideanEnergy_zero_le_of_minLength (hmin D' hD')

end TerminalAreaAndEuclideanEnergy

section TwoByTwoGeometryAndOCN

/-- Planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Definitional unfolding of `pt2`. -/
lemma pt2_def (x y : ℝ) : pt2 x y = !₂[x, y] := rfl

@[simp] theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl

@[simp] theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

/-- Euclidean distance formula between two points `pt2 x₁ y₁` and `pt2 x₂ y₂`. -/
theorem dist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt2_zero, pt2_zero, pt2_one, pt2_one,
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Corner coordinates of the unit `2 × 2` grid: `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (0, 1)`,
`3 ↦ (1, 1)`. -/
def gridCorner2x2 : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 0 0
  | 1 => pt2 1 0
  | 2 => pt2 0 1
  | 3 => pt2 1 1

/-- Definitional unfolding of `gridCorner2x2`. -/
lemma gridCorner2x2_def (i : Fin 4) :
    gridCorner2x2 i = match i with
      | 0 => pt2 0 0
      | 1 => pt2 1 0
      | 2 => pt2 0 1
      | 3 => pt2 1 1 := by
  fin_cases i <;> rfl

@[simp] theorem gridCorner2x2_zero : gridCorner2x2 0 = pt2 0 0 := rfl
@[simp] theorem gridCorner2x2_one : gridCorner2x2 1 = pt2 1 0 := rfl
@[simp] theorem gridCorner2x2_two : gridCorner2x2 2 = pt2 0 1 := rfl
@[simp] theorem gridCorner2x2_three : gridCorner2x2 3 = pt2 1 1 := rfl

/-- The `2 × 2` 8-neighbor (orthogonal and diagonal) grid graph on `Fin 4`, where `0 ↦ (0, 0)`,
`1 ↦ (1, 0)`, `2 ↦ (0, 1)`, `3 ↦ (1, 1)` and distinct vertices at Chebyshev distance `≤ 1` are
adjacent. -/
def grid8Neighbor2x2 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧
    |(u.val % 2 : ℤ) - (v.val % 2 : ℤ)| ≤ 1 ∧
    |(u.val / 2 : ℤ) - (v.val / 2 : ℤ)| ≤ 1
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2.1, by rw [abs_sub_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `grid8Neighbor2x2`. -/
lemma grid8Neighbor2x2_adj (u v : Fin 4) :
    grid8Neighbor2x2.Adj u v ↔
      u ≠ v ∧ |(u.val % 2 : ℤ) - (v.val % 2 : ℤ)| ≤ 1 ∧
        |(u.val / 2 : ℤ) - (v.val / 2 : ℤ)| ≤ 1 := .rfl

/-- On a `2 × 2` grid, the 8-neighbor graph equals the complete graph `⊤ : SimpleGraph (Fin 4)`. -/
@[simp] theorem grid8Neighbor2x2_eq_top : grid8Neighbor2x2 = (⊤ : SimpleGraph (Fin 4)) := by
  ext u v
  rw [grid8Neighbor2x2_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_, ?_⟩⟩ <;>
    · fin_cases u <;> fin_cases v <;> norm_num

/-- The `2 × 2` realistic-length optimal channel network star directing `1, 2, 3 → 0`. -/
def ocnStar2x2 : Digraph (Fin 4) := Digraph.inStar 3

/-- Definitional unfolding of `ocnStar2x2`. -/
lemma ocnStar2x2_def : ocnStar2x2 = Digraph.inStar 3 := rfl

@[simp] theorem ocnStar2x2_adj (u v : Fin 4) : ocnStar2x2.Adj u v ↔ u ≠ 0 ∧ v = 0 := by
  rw [ocnStar2x2_def, Digraph.inStar_adj]

/-- `ocnStar2x2` is a channel network on `⊤ : SimpleGraph (Fin 4)` with outlet `0`. -/
theorem isChannelNetwork_ocnStar2x2 :
    IsChannelNetwork (⊤ : SimpleGraph (Fin 4)) 0 ocnStar2x2 := by
  refine ⟨?_, fun w hw ↦ by rw [ocnStar2x2_adj] at hw; exact hw.1 rfl, fun _ _ h ↦ h.1⟩
  rw [ocnStar2x2_def, ← Digraph.reverse_outStar 3, Digraph.reverse_reverse]
  exact Digraph.isRootedTree_outStar 3

/-- `ocnStar2x2` is a channel network on the `2 × 2` 8-neighbor grid graph `grid8Neighbor2x2`
with outlet `0`. -/
theorem isChannelNetwork_grid8Neighbor2x2_ocnStar2x2 :
    IsChannelNetwork grid8Neighbor2x2 0 ocnStar2x2 := by
  rw [grid8Neighbor2x2_eq_top]
  exact isChannelNetwork_ocnStar2x2

/-- Exact node areas of `ocnStar2x2`: `0 ↦ 4` and `1, 2, 3 ↦ 1`. -/
theorem area_ocnStar2x2 :
    area ocnStar2x2 0 = 4 ∧ area ocnStar2x2 1 = 1 ∧
      area ocnStar2x2 2 = 1 ∧ area ocnStar2x2 3 = 1 := by
  have h0 : area ocnStar2x2 0 = 4 := by
    simpa only [Fintype.card_fin] using area_root isChannelNetwork_ocnStar2x2
  have hleaf : ∀ x : Fin 4, x ≠ 0 → area ocnStar2x2 x = 1 := fun x hx ↦
    (area_eq_one_iff_isSource isChannelNetwork_ocnStar2x2.isLoopless x).mpr fun u hu ↦ by
      rw [ocnStar2x2_adj] at hu
      exact hx hu.2
  exact ⟨h0, hleaf 1 (by decide), hleaf 2 (by decide), hleaf 3 (by decide)⟩

/-- Downstream parents in `ocnStar2x2`: every non-root vertex links directly to `0`. -/
theorem parent_ocnStar2x2 {x : Fin 4} (hx : x ≠ 0) : parent ocnStar2x2 0 x = 0 :=
  parent_eq_of_adj (isChannelNetwork_ocnStar2x2.outNeighborSet_subsingleton x)
    ((ocnStar2x2_adj x 0).mpr ⟨hx, rfl⟩)

/-- Exact Euclidean lengths of the three links in `ocnStar2x2`: `1`, `1`, and `√2`. -/
theorem dist_gridCorner2x2_ocnStar2x2 :
    dist (gridCorner2x2 1) (gridCorner2x2 0) = 1 ∧
      dist (gridCorner2x2 2) (gridCorner2x2 0) = 1 ∧
      dist (gridCorner2x2 3) (gridCorner2x2 0) = Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gridCorner2x2_one, gridCorner2x2_zero, dist_pt2]
    norm_num
  · rw [gridCorner2x2_two, gridCorner2x2_zero, dist_pt2]
    norm_num
  · rw [gridCorner2x2_three, gridCorner2x2_zero, dist_pt2]
    norm_num

/-- For every exponent `γ : ℝ`, the realistic-length `2 × 2` OCN `ocnStar2x2` has Euclidean
energy `2 + √2`. -/
theorem euclideanEnergy_ocnStar2x2 (γ : ℝ) :
    euclideanEnergy gridCorner2x2 Finset.univ γ ocnStar2x2 0 = 2 + Real.sqrt 2 := by
  classical
  rw [euclideanEnergy_univ_eq_energy, energy_def]
  have herase : @Finset.erase (Fin 4) (Classical.decEq (Fin 4)) Finset.univ 0 = {1, 2, 3} := by
    ext y
    fin_cases y <;> simp
  rw [herase, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    area_ocnStar2x2.2.1, area_ocnStar2x2.2.2.1, area_ocnStar2x2.2.2.2,
    parent_ocnStar2x2 (by decide), parent_ocnStar2x2 (by decide), parent_ocnStar2x2 (by decide),
    dist_gridCorner2x2_ocnStar2x2.1, dist_gridCorner2x2_ocnStar2x2.2.1,
    dist_gridCorner2x2_ocnStar2x2.2.2]
  simp only [Nat.cast_one, Real.one_rpow, one_mul]
  ring

/-- Total Euclidean length of `ocnStar2x2` is `2 + √2`. -/
theorem totalEuclideanLength_ocnStar2x2 :
    totalEuclideanLength gridCorner2x2 ocnStar2x2 0 = 2 + Real.sqrt 2 := by
  rw [← euclideanEnergy_zero_eq_totalLength _ Finset.univ]
  exact euclideanEnergy_ocnStar2x2 0

private lemma one_le_dist_gridCorner2x2 {u v : Fin 4} (huv : u ≠ v) :
    (1 : ℝ) ≤ dist (gridCorner2x2 u) (gridCorner2x2 v) := by
  fin_cases u <;> fin_cases v
  all_goals
    first
    | exact absurd rfl huv
    | (dsimp only [gridCorner2x2]; rw [dist_pt2]; exact Real.one_le_sqrt.mpr (by norm_num))

/-- For every `1 / 2 ≤ γ`, `ocnStar2x2` is globally optimal on `(grid8Neighbor2x2, 0)` with
realistic Euclidean link lengths `fun u v ↦ dist (gridCorner2x2 u) (gridCorner2x2 v)`. -/
theorem isOptimalChannelNetwork_ocnStar2x2_of_half_le {γ : ℝ} (hγ : 1 / 2 ≤ γ) :
    IsOptimalChannelNetwork grid8Neighbor2x2 0
      (fun u v ↦ dist (gridCorner2x2 u) (gridCorner2x2 v)) γ ocnStar2x2 := by
  classical
  refine ⟨isChannelNetwork_grid8Neighbor2x2_ocnStar2x2, fun D' hD' ↦ ?_⟩
  rw [← euclideanEnergy_univ_eq_energy, euclideanEnergy_ocnStar2x2, energy_def]
  have herase : @Finset.erase (Fin 4) (Classical.decEq (Fin 4)) Finset.univ 0 = {1, 2, 3} := by
    ext y; fin_cases y <;> simp
  have hterm_ge : ∀ x : Fin 4, x ≠ 0 →
      (1 : ℝ) ≤ (area D' x : ℝ) ^ γ * dist (gridCorner2x2 x) (gridCorner2x2 (parent D' 0 x)) := by
    intro x hx
    have harea1 : (1 : ℝ) ≤ (area D' x : ℝ) := by exact_mod_cast one_le_area D' x
    have hpow1 : (1 : ℝ) ≤ (area D' x : ℝ) ^ γ := Real.one_le_rpow harea1 (by linarith)
    have hne : x ≠ parent D' 0 x := hD'.isLoopless.ne_of_adj (adj_parent hD' hx)
    have hdist1 : (1 : ℝ) ≤ dist (gridCorner2x2 x) (gridCorner2x2 (parent D' 0 x)) :=
      one_le_dist_gridCorner2x2 hne
    nlinarith
  have ht1 := hterm_ge 1 (by decide)
  have ht2 := hterm_ge 2 (by decide)
  have ht3 := hterm_ge 3 (by decide)
  by_cases hp3 : parent D' 0 3 = 0
  · have hterm3 : Real.sqrt 2 ≤
        (area D' 3 : ℝ) ^ γ * dist (gridCorner2x2 3) (gridCorner2x2 (parent D' 0 3)) := by
      have harea3 : (1 : ℝ) ≤ (area D' 3 : ℝ) := by exact_mod_cast one_le_area D' 3
      have hpow3 : (1 : ℝ) ≤ (area D' 3 : ℝ) ^ γ := Real.one_le_rpow harea3 (by linarith)
      rw [hp3, dist_gridCorner2x2_ocnStar2x2.2.2]
      nlinarith [Real.sqrt_nonneg 2]
    rw [herase, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    linarith
  · have hadj3p : D'.Adj 3 (parent D' 0 3) := adj_parent hD' (by decide)
    have hlt_area : area D' 3 < area D' (parent D' 0 3) := area_lt_of_adj hD'.isAcyclic hadj3p
    have harea3_pos : 1 ≤ area D' 3 := one_le_area D' 3
    have harea_p : (2 : ℝ) ≤ (area D' (parent D' 0 3) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ area D' (parent D' 0 3))
    have hpow_p : Real.sqrt 2 ≤ (area D' (parent D' 0 3) : ℝ) ^ γ := by
      have h1 : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
      have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ γ :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ
      have h3 : (2 : ℝ) ^ γ ≤ (area D' (parent D' 0 3) : ℝ) ^ γ :=
        Real.rpow_le_rpow (by norm_num) harea_p (by linarith)
      linarith
    have hp_ne : parent D' 0 3 ≠ parent D' 0 (parent D' 0 3) :=
      hD'.isLoopless.ne_of_adj (adj_parent hD' hp3)
    have hp_dist :
        (1 : ℝ) ≤ dist (gridCorner2x2 (parent D' 0 3))
          (gridCorner2x2 (parent D' 0 (parent D' 0 3))) :=
      one_le_dist_gridCorner2x2 hp_ne
    have hterm_p : Real.sqrt 2 ≤
        (area D' (parent D' 0 3) : ℝ) ^ γ *
          dist (gridCorner2x2 (parent D' 0 3)) (gridCorner2x2 (parent D' 0 (parent D' 0 3))) := by
      nlinarith [Real.sqrt_nonneg 2]
    rw [herase, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have h3_ne : parent D' 0 3 ≠ 3 := (hD'.isLoopless.ne_of_adj hadj3p).symm
    have hp_val0 : (parent D' 0 3).val ≠ 0 := fun h ↦ hp3 (Fin.ext h)
    have hp_val3 : (parent D' 0 3).val ≠ 3 := fun h ↦ h3_ne (Fin.ext h)
    have hp_lt4 : (parent D' 0 3).val < 4 := (parent D' 0 3).isLt
    rcases show parent D' 0 3 = 1 ∨ parent D' 0 3 = 2 by
        by_cases h1 : (parent D' 0 3).val = 1
        · exact .inl (Fin.ext h1)
        · exact .inr (Fin.ext (by omega)) with hp1 | hp2
    · rw [hp1] at hterm_p; linarith
    · rw [hp2] at hterm_p; linarith

/-- At `γ = 1 / 2`, `ocnStar2x2` is globally optimal on `(grid8Neighbor2x2, 0)` with realistic
Euclidean link lengths. -/
theorem isOptimalChannelNetwork_ocnStar2x2_half :
    IsOptimalChannelNetwork grid8Neighbor2x2 0
      (fun u v ↦ dist (gridCorner2x2 u) (gridCorner2x2 v)) (1 / 2) ocnStar2x2 :=
  isOptimalChannelNetwork_ocnStar2x2_of_half_le le_rfl

end TwoByTwoGeometryAndOCN

section TwoByTwoSteinerTree

/-- Planar embedding of the `2 × 2` Euclidean Steiner tree on `Fin 6`: corners `0..3` match
`gridCorner2x2`, while `4` and `5` are the interior Steiner points `(1 / (2 * √3), 1 / 2)` and
`(1 - 1 / (2 * √3), 1 / 2)`. -/
noncomputable def steinerPos2x2 : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt2 0 0
  | 1 => pt2 1 0
  | 2 => pt2 0 1
  | 3 => pt2 1 1
  | 4 => pt2 (1 / (2 * Real.sqrt 3)) (1 / 2)
  | 5 => pt2 (1 - 1 / (2 * Real.sqrt 3)) (1 / 2)

/-- Definitional unfolding of `steinerPos2x2`. -/
lemma steinerPos2x2_def (i : Fin 6) :
    steinerPos2x2 i = match i with
      | 0 => pt2 0 0
      | 1 => pt2 1 0
      | 2 => pt2 0 1
      | 3 => pt2 1 1
      | 4 => pt2 (1 / (2 * Real.sqrt 3)) (1 / 2)
      | 5 => pt2 (1 - 1 / (2 * Real.sqrt 3)) (1 / 2) := by
  fin_cases i <;> rfl

@[simp] theorem steinerPos2x2_zero : steinerPos2x2 0 = pt2 0 0 := rfl
@[simp] theorem steinerPos2x2_one : steinerPos2x2 1 = pt2 1 0 := rfl
@[simp] theorem steinerPos2x2_two : steinerPos2x2 2 = pt2 0 1 := rfl
@[simp] theorem steinerPos2x2_three : steinerPos2x2 3 = pt2 1 1 := rfl
@[simp] theorem steinerPos2x2_four :
    steinerPos2x2 4 = pt2 (1 / (2 * Real.sqrt 3)) (1 / 2) := rfl
@[simp] theorem steinerPos2x2_five :
    steinerPos2x2 5 = pt2 (1 - 1 / (2 * Real.sqrt 3)) (1 / 2) := rfl

/-- The directed `2 × 2` Steiner tree on `Fin 6` with outlet `0` and arcs `2 → 4`, `4 → 0`,
`1 → 5`, `3 → 5`, `5 → 4`. -/
def steiner2x2 : Digraph (Fin 6) where
  Adj u v :=
    (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
    (u = 1 ∧ v = 5) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 4)

/-- Definitional unfolding of `steiner2x2`. -/
lemma steiner2x2_def :
    steiner2x2 =
      ⟨fun u v ↦
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
        (u = 1 ∧ v = 5) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 4)⟩ := rfl

@[simp] theorem steiner2x2_adj (u v : Fin 6) :
    steiner2x2.Adj u v ↔
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
      (u = 1 ∧ v = 5) ∨ (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 4) := .rfl

private lemma steiner2x2_reflTransGen_zero (x : Fin 6) :
    ReflTransGen steiner2x2.Adj x 0 := by
  have h40 : steiner2x2.Adj 4 0 := by simp
  have h24 : steiner2x2.Adj 2 4 := by simp
  have h54 : steiner2x2.Adj 5 4 := by simp
  have h15 : steiner2x2.Adj 1 5 := by simp
  have h35 : steiner2x2.Adj 3 5 := by simp
  fin_cases x
  · exact .refl
  · exact .head h15 (.head h54 (.single h40))
  · exact .head h24 (.single h40)
  · exact .head h35 (.head h54 (.single h40))
  · exact .single h40
  · exact .head h54 (.single h40)

/-- `steiner2x2` is a valid channel network on `⊤ : SimpleGraph (Fin 6)` with outlet `0`. -/
theorem isChannelNetwork_steiner2x2 :
    IsChannelNetwork (⊤ : SimpleGraph (Fin 6)) 0 steiner2x2 := by
  classical
  have horient : steiner2x2.IsOriented := by
    intro u v huv hvu
    fin_cases u <;> fin_cases v <;> simp_all
  have hrev_orient : steiner2x2.reverse.IsOriented :=
    Digraph.isOriented_reverse_iff.mpr horient
  have hsub : ∀ v : Fin 6, (steiner2x2.reverse.inNeighborSet v).Subsingleton := by
    intro v u₁ hu₁ u₂ hu₂
    rw [Digraph.mem_inNeighborSet_iff, Digraph.reverse_adj] at hu₁ hu₂
    fin_cases v <;> simp_all
  have hconn : steiner2x2.reverse.toSimpleGraphInclusive.Connected := by
    rw [Digraph.toSimpleGraphInclusive_reverse]
    exact ⟨fun u v ↦ (Digraph.reflTransGen_imp_reachable (steiner2x2_reflTransGen_zero u)).trans
      (Digraph.reflTransGen_imp_reachable (steiner2x2_reflTransGen_zero v)).symm⟩
  have hor : steiner2x2.IsOrientationOf steiner2x2.toSimpleGraphInclusive := ⟨horient, rfl⟩
  have harc : steiner2x2.arcCount = 5 := by
    rw [Digraph.arcCount_eq_card_filter]
    have hset : Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ steiner2x2.Adj p.1 p.2) =
        {(2, 4), (4, 0), (1, 5), (3, 5), (5, 4)} := by
      ext ⟨u, v⟩
      simp [Prod.ext_iff]
    rw [hset]
    decide
  have hcard : Nat.card steiner2x2.reverse.toSimpleGraphInclusive.edgeSet + 1 =
      Nat.card (Fin 6) := by
    rw [Digraph.toSimpleGraphInclusive_reverse, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, ← hor.arcCount_eq_card_edgeFinset,
      harc, Fintype.card_fin]
  have htree : steiner2x2.reverse.IsRootedTree := by
    rw [Digraph.isRootedTree_iff, Digraph.isOrientedTree_iff,
      SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨⟨hrev_orient, ⟨hconn, hcard⟩⟩, hsub⟩
  have hsink : steiner2x2.IsSink 0 := by
    intro w hw
    simp at hw
  exact ⟨htree, hsink, fun _ _ h ↦ h.1⟩

/-- Direct upstream children in `steiner2x2` at every vertex `0..5`. -/
theorem children_steiner2x2 :
    children steiner2x2 0 = {4} ∧
      children steiner2x2 1 = ∅ ∧
      children steiner2x2 2 = ∅ ∧
      children steiner2x2 3 = ∅ ∧
      children steiner2x2 4 = {2, 5} ∧
      children steiner2x2 5 = {1, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext y <;> fin_cases y <;> simp

/-- Terminal areas of `steiner2x2` with terminal corners `{0, 1, 2, 3}`:
`0 ↦ 4`, `1 ↦ 1`, `2 ↦ 1`, `3 ↦ 1`, `4 ↦ 3`, `5 ↦ 2`. -/
theorem terminalArea_steiner2x2 :
    terminalArea steiner2x2 {0, 1, 2, 3} 0 = 4 ∧
      terminalArea steiner2x2 {0, 1, 2, 3} 1 = 1 ∧
      terminalArea steiner2x2 {0, 1, 2, 3} 2 = 1 ∧
      terminalArea steiner2x2 {0, 1, 2, 3} 3 = 1 ∧
      terminalArea steiner2x2 {0, 1, 2, 3} 4 = 3 ∧
      terminalArea steiner2x2 {0, 1, 2, 3} 5 = 2 := by
  have hout := isChannelNetwork_steiner2x2.isOutForest_reverse
  have ha1 : terminalArea steiner2x2 {0, 1, 2, 3} 1 = 1 := by
    rw [terminalArea_eq_sum_children_add_one_of_mem hout (by decide),
      children_steiner2x2.2.1, Finset.sum_empty]
  have ha2 : terminalArea steiner2x2 {0, 1, 2, 3} 2 = 1 := by
    rw [terminalArea_eq_sum_children_add_one_of_mem hout (by decide),
      children_steiner2x2.2.2.1, Finset.sum_empty]
  have ha3 : terminalArea steiner2x2 {0, 1, 2, 3} 3 = 1 := by
    rw [terminalArea_eq_sum_children_add_one_of_mem hout (by decide),
      children_steiner2x2.2.2.2.1, Finset.sum_empty]
  have ha5 : terminalArea steiner2x2 {0, 1, 2, 3} 5 = 2 := by
    rw [terminalArea_eq_sum_children_of_notMem hout (by decide),
      children_steiner2x2.2.2.2.2.2, Finset.sum_pair (by decide), ha1, ha3]
  have ha4 : terminalArea steiner2x2 {0, 1, 2, 3} 4 = 3 := by
    rw [terminalArea_eq_sum_children_of_notMem hout (by decide),
      children_steiner2x2.2.2.2.2.1, Finset.sum_pair (by decide), ha2, ha5]
  have ha0 : terminalArea steiner2x2 {0, 1, 2, 3} 0 = 4 := by
    rw [terminalArea_eq_sum_children_add_one_of_mem hout (by decide),
      children_steiner2x2.1, Finset.sum_singleton, ha4]
  exact ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩

/-- Downstream parents in `steiner2x2`: `1, 3 ↦ 5`, `2, 5 ↦ 4`, `4 ↦ 0`. -/
theorem parent_steiner2x2 :
    parent steiner2x2 0 1 = 5 ∧
      parent steiner2x2 0 2 = 4 ∧
      parent steiner2x2 0 3 = 5 ∧
      parent steiner2x2 0 4 = 0 ∧
      parent steiner2x2 0 5 = 4 := by
  have hsub := isChannelNetwork_steiner2x2.outNeighborSet_subsingleton
  refine ⟨parent_eq_of_adj (hsub 1) (by simp), parent_eq_of_adj (hsub 2) (by simp),
    parent_eq_of_adj (hsub 3) (by simp), parent_eq_of_adj (hsub 4) (by simp),
    parent_eq_of_adj (hsub 5) (by simp)⟩

private lemma sqrt_leg_eq_one_div_sqrt_three {dx dy : ℝ}
    (hdx : dx ^ 2 = (1 / (2 * Real.sqrt 3)) ^ 2) (hdy : dy ^ 2 = (1 / 2) ^ 2) :
    Real.sqrt (dx ^ 2 + dy ^ 2) = 1 / Real.sqrt 3 := by
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : dx ^ 2 + dy ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
    rw [hdx, hdy]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Exact Euclidean lengths of the five edges in `steiner2x2`: four corner-to-Steiner edges of
length `1 / √3` and the central bridge `5 → 4` of length `1 - 1 / √3`. -/
theorem dist_steinerPos2x2 :
    dist (steinerPos2x2 4) (steinerPos2x2 0) = 1 / Real.sqrt 3 ∧
      dist (steinerPos2x2 2) (steinerPos2x2 4) = 1 / Real.sqrt 3 ∧
      dist (steinerPos2x2 1) (steinerPos2x2 5) = 1 / Real.sqrt 3 ∧
      dist (steinerPos2x2 3) (steinerPos2x2 5) = 1 / Real.sqrt 3 ∧
      dist (steinerPos2x2 5) (steinerPos2x2 4) = 1 - 1 / Real.sqrt 3 := by
  have h1_lt_s3 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h54_nonneg : 0 ≤ 1 - 1 / Real.sqrt 3 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    exact h1_lt_s3.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [steinerPos2x2_four, steinerPos2x2_zero, dist_pt2]
    exact sqrt_leg_eq_one_div_sqrt_three (by ring) (by ring)
  · rw [steinerPos2x2_two, steinerPos2x2_four, dist_pt2]
    exact sqrt_leg_eq_one_div_sqrt_three (by ring) (by ring)
  · rw [steinerPos2x2_one, steinerPos2x2_five, dist_pt2]
    exact sqrt_leg_eq_one_div_sqrt_three (by ring) (by ring)
  · rw [steinerPos2x2_three, steinerPos2x2_five, dist_pt2]
    exact sqrt_leg_eq_one_div_sqrt_three (by ring) (by ring)
  · rw [steinerPos2x2_five, steinerPos2x2_four, dist_pt2]
    have hsq : ((1 - 1 / (2 * Real.sqrt 3)) - 1 / (2 * Real.sqrt 3)) ^ 2 +
        ((1 / 2 : ℝ) - 1 / 2) ^ 2 = (1 - 1 / Real.sqrt 3) ^ 2 := by
      ring
    rw [hsq, Real.sqrt_sq h54_nonneg]

/-- Exact terminal-weighted Euclidean energy of `steiner2x2` for every `γ : ℝ`:
`√3 + (1 - 1 / √3) * 2 ^ γ + (1 / √3) * 3 ^ γ`. -/
theorem euclideanEnergy_steiner2x2 (γ : ℝ) :
    euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0 =
      Real.sqrt 3 + (1 - 1 / Real.sqrt 3) * (2 : ℝ) ^ γ + (1 / Real.sqrt 3) * (3 : ℝ) ^ γ := by
  classical
  rw [euclideanEnergy_def]
  have herase :
      @Finset.erase (Fin 6) (Classical.decEq (Fin 6)) Finset.univ 0 = {1, 2, 3, 4, 5} := by
    ext y
    fin_cases y <;> simp
  rw [herase, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    terminalArea_steiner2x2.2.1, terminalArea_steiner2x2.2.2.1, terminalArea_steiner2x2.2.2.2.1,
    terminalArea_steiner2x2.2.2.2.2.1, terminalArea_steiner2x2.2.2.2.2.2,
    parent_steiner2x2.1, parent_steiner2x2.2.1, parent_steiner2x2.2.2.1,
    parent_steiner2x2.2.2.2.1, parent_steiner2x2.2.2.2.2,
    dist_steinerPos2x2.2.2.1, dist_steinerPos2x2.2.1, dist_steinerPos2x2.2.2.2.1,
    dist_steinerPos2x2.1, dist_steinerPos2x2.2.2.2.2]
  simp only [Nat.cast_one, Real.one_rpow, one_mul, Nat.cast_ofNat]
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3_div : (3 : ℝ) / Real.sqrt 3 = Real.sqrt 3 := by
    rw [div_eq_iff hs3_ne, Real.mul_self_sqrt (by norm_num)]
  calc
    1 / Real.sqrt 3 + (1 / Real.sqrt 3 + (1 / Real.sqrt 3 +
      ((3 : ℝ) ^ γ * (1 / Real.sqrt 3) + (2 : ℝ) ^ γ * (1 - 1 / Real.sqrt 3))))
      = (3 : ℝ) / Real.sqrt 3 + (1 - 1 / Real.sqrt 3) * (2 : ℝ) ^ γ +
          (1 / Real.sqrt 3) * (3 : ℝ) ^ γ := by ring
    _ = Real.sqrt 3 + (1 - 1 / Real.sqrt 3) * (2 : ℝ) ^ γ + (1 / Real.sqrt 3) * (3 : ℝ) ^ γ := by
      rw [h3_div]

/-- Total Euclidean length of `steiner2x2` is `1 + √3`. -/
theorem totalEuclideanLength_steiner2x2 :
    totalEuclideanLength steinerPos2x2 steiner2x2 0 = 1 + Real.sqrt 3 := by
  rw [← euclideanEnergy_zero_eq_totalLength _ {0, 1, 2, 3}, euclideanEnergy_steiner2x2]
  simp only [Real.rpow_zero, mul_one]
  ring

end TwoByTwoSteinerTree

section CrossoverAnalysis

/-- At `γ = 0`, `steiner2x2` has strictly lower Euclidean energy (`1 + √3`) than `ocnStar2x2`
(`2 + √2`). -/
theorem euclideanEnergy_steiner2x2_zero_lt :
    euclideanEnergy steinerPos2x2 {0, 1, 2, 3} 0 steiner2x2 0 <
      euclideanEnergy gridCorner2x2 Finset.univ 0 ocnStar2x2 0 := by
  rw [euclideanEnergy_zero_eq_totalLength, totalEuclideanLength_steiner2x2,
    euclideanEnergy_ocnStar2x2]
  have hs3_lt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h1_lt_s2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  linarith

/-- At `γ = 1`, `ocnStar2x2` has strictly lower Euclidean energy (`2 + √2`) than `steiner2x2`
(`2 + √3 + 1 / √3`). -/
theorem euclideanEnergy_ocnStar2x2_one_lt :
    euclideanEnergy gridCorner2x2 Finset.univ 1 ocnStar2x2 0 <
      euclideanEnergy steinerPos2x2 {0, 1, 2, 3} 1 steiner2x2 0 := by
  rw [euclideanEnergy_ocnStar2x2, euclideanEnergy_steiner2x2]
  simp only [Real.rpow_one]
  have hs2_lt_s3 : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 3 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  linarith

/-- The Euclidean energy of `steiner2x2` is strictly increasing as a function of `γ : ℝ`. -/
theorem strictMono_euclideanEnergy_steiner2x2 :
    StrictMono (fun γ ↦ euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0) := by
  intro γ₁ γ₂ hγ
  dsimp only
  rw [euclideanEnergy_steiner2x2, euclideanEnergy_steiner2x2]
  have h1_lt_s3 : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc2 : 0 < 1 - 1 / Real.sqrt 3 := sub_pos.mpr ((div_lt_one (by positivity)).mpr h1_lt_s3)
  have hc3 : 0 < 1 / Real.sqrt 3 := div_pos zero_lt_one (by positivity)
  have h2 : (2 : ℝ) ^ γ₁ < (2 : ℝ) ^ γ₂ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hγ
  have h3 : (3 : ℝ) ^ γ₁ < (3 : ℝ) ^ γ₂ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hγ
  nlinarith

/-- The Euclidean energy of `steiner2x2` is continuous as a function of `γ : ℝ`. -/
theorem continuous_euclideanEnergy_steiner2x2 :
    Continuous (fun γ ↦ euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0) := by
  simp_rw [euclideanEnergy_steiner2x2]
  have hc2 : Continuous (fun γ : ℝ ↦ (2 : ℝ) ^ γ) := Real.continuous_const_rpow (by norm_num)
  have hc3 : Continuous (fun γ : ℝ ↦ (3 : ℝ) ^ γ) := Real.continuous_const_rpow (by norm_num)
  exact (continuous_const.add (continuous_const.mul hc2)).add (continuous_const.mul hc3)

private lemma crossover_comparison_of_eq {γ₀ : ℝ}
    (heq : euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ₀ steiner2x2 0 =
      euclideanEnergy gridCorner2x2 Finset.univ γ₀ ocnStar2x2 0) :
    (∀ γ', γ' < γ₀ →
      euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ' steiner2x2 0 <
        euclideanEnergy gridCorner2x2 Finset.univ γ' ocnStar2x2 0) ∧
    (∀ γ', γ₀ < γ' →
      euclideanEnergy gridCorner2x2 Finset.univ γ' ocnStar2x2 0 <
        euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ' steiner2x2 0) := by
  refine ⟨fun γ' hlt ↦ ?_, fun γ' hgt ↦ ?_⟩
  · rw [euclideanEnergy_ocnStar2x2] at heq ⊢
    exact (strictMono_euclideanEnergy_steiner2x2 hlt).trans_eq heq
  · rw [euclideanEnergy_ocnStar2x2] at heq ⊢
    exact heq.symm.trans_lt (strictMono_euclideanEnergy_steiner2x2 hgt)

/-- **Exact `2 × 2` crossover theorem**: there is a unique `γ* ∈ (0, 1)` where `steiner2x2` and
`ocnStar2x2` have equal Euclidean energy; for `γ < γ*` the Steiner tree has strictly lower energy,
and for `γ* < γ` the OCN star has strictly lower energy. -/
theorem existsUnique_crossover_2x2 :
    ∃! γ ∈ Set.Ioo (0 : ℝ) 1,
      euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0 =
        euclideanEnergy gridCorner2x2 Finset.univ γ ocnStar2x2 0 ∧
      (∀ γ', γ' < γ →
        euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ' steiner2x2 0 <
          euclideanEnergy gridCorner2x2 Finset.univ γ' ocnStar2x2 0) ∧
      (∀ γ', γ < γ' →
        euclideanEnergy gridCorner2x2 Finset.univ γ' ocnStar2x2 0 <
          euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ' steiner2x2 0) := by
  let f : ℝ → ℝ := fun γ ↦ euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0
  let c : ℝ := 2 + Real.sqrt 2
  have hc0 : f 0 < c := by
    dsimp only [f, c]
    rw [← euclideanEnergy_ocnStar2x2 0]
    exact euclideanEnergy_steiner2x2_zero_lt
  have hc1 : c < f 1 := by
    dsimp only [f, c]
    rw [← euclideanEnergy_ocnStar2x2 1]
    exact euclideanEnergy_ocnStar2x2_one_lt
  have hivt := intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1)
    continuous_euclideanEnergy_steiner2x2.continuousOn ⟨hc0, hc1⟩
  obtain ⟨γ₀, hγ_mem, hγ_eq⟩ := hivt
  have heq : euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ₀ steiner2x2 0 =
      euclideanEnergy gridCorner2x2 Finset.univ γ₀ ocnStar2x2 0 := by
    simpa only [f, c, euclideanEnergy_ocnStar2x2] using hγ_eq
  refine ⟨γ₀, ⟨hγ_mem, heq, crossover_comparison_of_eq heq⟩, ?_⟩
  rintro γ ⟨_, heq', -⟩
  rw [euclideanEnergy_ocnStar2x2] at heq heq'
  exact strictMono_euclideanEnergy_steiner2x2.injective (heq'.trans heq.symm)

/-- The unique crossover exponent `γ* ∈ (0, 1)` between `steiner2x2` and `ocnStar2x2`. -/
noncomputable def crossover2x2 : ℝ :=
  Classical.choose existsUnique_crossover_2x2.exists

/-- Membership of `crossover2x2` in `(0, 1)`. -/
theorem crossover2x2_mem_Ioo : crossover2x2 ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.choose_spec existsUnique_crossover_2x2.exists).1

/-- Energy equality at `crossover2x2`. -/
theorem crossover2x2_eq :
    euclideanEnergy steinerPos2x2 {0, 1, 2, 3} crossover2x2 steiner2x2 0 =
      euclideanEnergy gridCorner2x2 Finset.univ crossover2x2 ocnStar2x2 0 :=
  (Classical.choose_spec existsUnique_crossover_2x2.exists).2.1

/-- Uniqueness of `crossover2x2` among all crossover exponents in `(0, 1)` (and indeed on `ℝ`). -/
theorem crossover2x2_unique {γ : ℝ}
    (heq : euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0 =
      euclideanEnergy gridCorner2x2 Finset.univ γ ocnStar2x2 0) :
    γ = crossover2x2 := by
  have h' : euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0 =
      euclideanEnergy steinerPos2x2 {0, 1, 2, 3} crossover2x2 steiner2x2 0 := by
    rw [heq, crossover2x2_eq, euclideanEnergy_ocnStar2x2, euclideanEnergy_ocnStar2x2]
  exact strictMono_euclideanEnergy_steiner2x2.injective h'

/-- Below `crossover2x2`, `steiner2x2` has strictly smaller energy than `ocnStar2x2`. -/
theorem steiner2x2_lt_ocnStar2x2_of_lt {γ : ℝ} (hlt : γ < crossover2x2) :
    euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0 <
      euclideanEnergy gridCorner2x2 Finset.univ γ ocnStar2x2 0 :=
  (Classical.choose_spec existsUnique_crossover_2x2.exists).2.2.1 γ hlt

/-- Above `crossover2x2`, `ocnStar2x2` has strictly smaller energy than `steiner2x2`. -/
theorem ocnStar2x2_lt_steiner2x2_of_gt {γ : ℝ} (hgt : crossover2x2 < γ) :
    euclideanEnergy gridCorner2x2 Finset.univ γ ocnStar2x2 0 <
      euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ steiner2x2 0 :=
  (Classical.choose_spec existsUnique_crossover_2x2.exists).2.2.2 γ hgt

private lemma rpow_div_nat_lt_of_pow_lt {a : ℝ} (ha : 0 < a) {p q : ℕ} (hq : 0 < q)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hlt : a ^ p * v ^ q < u ^ q) :
    a ^ ((p : ℝ) / (q : ℝ)) < u / v := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpow : (a ^ ((p : ℝ) / (q : ℝ))) ^ q = a ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, div_mul_cancel₀ _ hq_pos.ne',
      Real.rpow_natCast]
  have hdiv : a ^ p < (u / v) ^ q := by
    rw [div_pow, lt_div_iff₀ (pow_pos hv q)]
    exact hlt
  exact lt_of_pow_lt_pow_left₀ q (div_nonneg hu.le hv.le) (hpow ▸ hdiv)

private lemma lt_rpow_div_nat_of_pow_lt {a : ℝ} (ha : 0 < a) {p q : ℕ} (hq : 0 < q)
    {u v : ℝ} (hv : 0 < v) (hlt : u ^ q < a ^ p * v ^ q) :
    u / v < a ^ ((p : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpow : (a ^ ((p : ℝ) / (q : ℝ))) ^ q = a ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, div_mul_cancel₀ _ hq_pos.ne',
      Real.rpow_natCast]
  have hdiv : (u / v) ^ q < a ^ p := by
    rw [div_pow, div_lt_iff₀ (pow_pos hv q)]
    exact hlt
  exact lt_of_pow_lt_pow_left₀ q (Real.rpow_nonneg ha.le _) (hdiv.trans_eq hpow.symm)

/-- Tight rational and decimal enclosure of any `2 × 2` crossover exponent equating
`euclideanEnergy` of `steiner2x2` and `ocnStar2x2`: `(41 / 74 : ℝ) < γ₀ < (56 / 101 : ℝ)` and
`0.554 < γ₀ < 0.5545`. -/
theorem crossover2x2_rational_enclosure {γ₀ : ℝ}
    (heq : euclideanEnergy steinerPos2x2 {0, 1, 2, 3} γ₀ steiner2x2 0 =
      euclideanEnergy gridCorner2x2 Finset.univ γ₀ ocnStar2x2 0) :
    ((41 / 74 : ℝ) < γ₀ ∧ γ₀ < (56 / 101 : ℝ)) ∧ ((0.554 : ℝ) < γ₀ ∧ γ₀ < 0.5545) := by
  have hs3_lo : (265 / 153 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1351 / 780 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hs2_lo : (239 / 169 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hs2_hi : Real.sqrt 2 < (577 / 408 : ℝ) :=
    Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_lo : (780 / 1351 : ℝ) < 1 / Real.sqrt 3 := by
    rw [lt_div_iff₀ hs3_pos]
    nlinarith
  have hinv_hi : 1 / Real.sqrt 3 < (153 / 265 : ℝ) := by
    rw [div_lt_iff₀ hs3_pos]
    nlinarith
  have h2_hi : (2 : ℝ) ^ (41 / 74 : ℝ) < (254 / 173 : ℝ) := by
    simpa only [Nat.cast_ofNat] using rpow_div_nat_lt_of_pow_lt (a := (2 : ℝ)) (by norm_num)
      (p := 41) (q := 74) (by norm_num) (u := (254 : ℝ)) (v := (173 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  have h3_hi : (3 : ℝ) ^ (41 / 74 : ℝ) < (261 / 142 : ℝ) := by
    simpa only [Nat.cast_ofNat] using rpow_div_nat_lt_of_pow_lt (a := (3 : ℝ)) (by norm_num)
      (p := 41) (q := 74) (by norm_num) (u := (261 : ℝ)) (v := (142 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  have h2_lo : (257 / 175 : ℝ) < (2 : ℝ) ^ (56 / 101 : ℝ) := by
    simpa only [Nat.cast_ofNat] using lt_rpow_div_nat_of_pow_lt (a := (2 : ℝ)) (by norm_num)
      (p := 56) (q := 101) (by norm_num) (u := (257 : ℝ)) (v := (175 : ℝ))
      (by norm_num) (by norm_num)
  have h3_lo : (57 / 31 : ℝ) < (3 : ℝ) ^ (56 / 101 : ℝ) := by
    simpa only [Nat.cast_ofNat] using lt_rpow_div_nat_of_pow_lt (a := (3 : ℝ)) (by norm_num)
      (p := 56) (q := 101) (by norm_num) (u := (57 : ℝ)) (v := (31 : ℝ))
      (by norm_num) (by norm_num)
  have h2_pos_41 : 0 < (2 : ℝ) ^ (41 / 74 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h3_pos_41 : 0 < (3 : ℝ) ^ (41 / 74 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2_lo : (112 / 265 : ℝ) < 1 - 1 / Real.sqrt 3 := by linarith
  have hc2_hi : 1 - 1 / Real.sqrt 3 < (571 / 1351 : ℝ) := by linarith
  have hlt_lo : euclideanEnergy steinerPos2x2 {0, 1, 2, 3} (41 / 74 : ℝ) steiner2x2 0 <
      euclideanEnergy gridCorner2x2 Finset.univ (41 / 74 : ℝ) ocnStar2x2 0 := by
    rw [euclideanEnergy_steiner2x2, euclideanEnergy_ocnStar2x2]
    have hm2 : (1 - 1 / Real.sqrt 3) * (2 : ℝ) ^ (41 / 74 : ℝ) <
        (571 / 1351 : ℝ) * (254 / 173 : ℝ) :=
      mul_lt_mul hc2_hi h2_hi.le h2_pos_41 (by norm_num)
    have hm3 : (1 / Real.sqrt 3) * (3 : ℝ) ^ (41 / 74 : ℝ) <
        (153 / 265 : ℝ) * (261 / 142 : ℝ) :=
      mul_lt_mul hinv_hi h3_hi.le h3_pos_41 (by norm_num)
    linarith
  have hlt_hi : euclideanEnergy gridCorner2x2 Finset.univ (56 / 101 : ℝ) ocnStar2x2 0 <
      euclideanEnergy steinerPos2x2 {0, 1, 2, 3} (56 / 101 : ℝ) steiner2x2 0 := by
    rw [euclideanEnergy_ocnStar2x2, euclideanEnergy_steiner2x2]
    have hm2 : (112 / 265 : ℝ) * (257 / 175 : ℝ) <
        (1 - 1 / Real.sqrt 3) * (2 : ℝ) ^ (56 / 101 : ℝ) :=
      mul_lt_mul hc2_lo h2_lo.le (by norm_num) (by linarith)
    have hm3 : (780 / 1351 : ℝ) * (57 / 31 : ℝ) <
        (1 / Real.sqrt 3) * (3 : ℝ) ^ (56 / 101 : ℝ) :=
      mul_lt_mul hinv_lo h3_lo.le (by norm_num) (by positivity)
    linarith
  have hlo : (41 / 74 : ℝ) < γ₀ := by
    rw [euclideanEnergy_ocnStar2x2] at heq hlt_lo
    exact strictMono_euclideanEnergy_steiner2x2.lt_iff_lt.mp (hlt_lo.trans_eq heq.symm)
  have hhi : γ₀ < (56 / 101 : ℝ) := by
    rw [euclideanEnergy_ocnStar2x2] at heq hlt_hi
    exact strictMono_euclideanEnergy_steiner2x2.lt_iff_lt.mp (heq.trans_lt hlt_hi)
  exact ⟨⟨hlo, hhi⟩, ⟨by linarith, by linarith⟩⟩

/-- Certified rational and decimal enclosure of `crossover2x2`. -/
theorem crossover2x2_enclosure :
    ((41 / 74 : ℝ) < crossover2x2 ∧ crossover2x2 < (56 / 101 : ℝ)) ∧
      ((0.554 : ℝ) < crossover2x2 ∧ crossover2x2 < 0.5545) :=
  crossover2x2_rational_enclosure crossover2x2_eq

end CrossoverAnalysis

end Papers.arxiv_1210_7572
