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

public import Papers.arxiv_1210_7572.GridNetworks

import Mathlib.Analysis.MeanInequalitiesPow
import Papers.arxiv_1210_7572.ConcaveMin

/-!
# Energy Lower Bounds for Eight-Neighbor Grid Channel Networks

This module formalizes the analytical energy lower bounds and optimality results on $n \times n$
eight-neighbor king's grids (`kingGridGraph n n`) from Section 3.1 (lines 35–90 of
`Analytical_Results.tex`) of Briggs and Krishnamoorthy,
*Exploration of Network Scaling: Variations on Optimal Channel Networks* (`arXiv:1210.7572`):

1. **Corner stripes and unit-exponent optimality**:
   Chebyshev distance shells `stripe n r k` partition the non-outlet cells around `(0, 0)` into
   `n - 1` stripes of cardinality `2 * k - 1`, giving the double-sum decomposition
   `unitEnergy_eq_sum_stripes_zero` and the stripe drainage bound `sum_area_stripe_ge_zero`.
   Grid-automorphism invariance extends `(4 * n ^ 3 - 3 * n ^ 2 - n) / 6 ≤ unitEnergy 1 D r`
   (`unitEnergy_one_ge_of_isCorner`) to every corner outlet `IsCorner n r` (`0 < n`), attained by
   `cornerShortestPathTree` (`isOptimalChannelNetwork_one_cornerShortestPathTree`). The non-corner
   witness `centerStar3` on `kingGridGraph 3 3` with outlet `(1, 1)` attains `unitEnergy 1 = 8 < 13`
   (`erratum_thm2_nonCorner_counterexample`).
2. **Corner-outlet general-exponent and sharp square-root bounds**:
   applying concave power-sum minimization (`finset_sum_rpow_ge_of_one_le_sum_ge`) stripewise
   (`stripe_rpow_sum_ge_zero`) and subadditivity of `x ↦ x ^ γ` for `0 ≤ γ ≤ 1` yields
   `unitEnergy_rpow_ge_of_isCorner`, its weakened variant `unitEnergy_rpow_ge_line87_of_isCorner`,
   and the sharp `γ = 1 / 2` corner bound
   `(3 / 2) * n ^ 2 - (5 / 2) * n + 1 ≤ unitEnergy (1 / 2) D r`
   (`unitEnergy_half_ge_sharp_of_isCorner`).
3. **Unconditional `γ = 1 / 2` lower bound (`theorem_3_half_lower_bound`)**:
   for every `0 < n`, every outlet `r : Fin n × Fin n` (corner or interior), and every channel
   network `D` on `(kingGridGraph n n, r)`,
   `(3 / 2) * n ^ 2 - (7 / 2) * n + 1 ≤ unitEnergy (1 / 2) D r`.
   For `n ≤ 6` this follows from `1 ≤ area D x`; for `7 ≤ n` it combines a non-leaf count
   `n ^ 2 - 1 ≤ 8 + 7 * K.card` (`card_nonLeaves_ge`), column drainage cuts, concave minimization
   with baseline `2`, and root-sum telescoping.
4. **Proof evaluation note (`erratum_thm3_proof_line89_counterexample`)**:
   explicit evaluation of `∑ k ∈ Finset.Icc 2 n, (k : ℝ) = ((n : ℝ) ^ 2 + n) / 2 - 1` and the
   `n = 2` discrepancy between `-2` and `0`.

## Main declarations

- `Papers.arxiv_1210_7572.stripe`, `Papers.arxiv_1210_7572.stripe_def`,
  `Papers.arxiv_1210_7572.mem_stripe_iff`,
  `Papers.arxiv_1210_7572.pairwiseDisjoint_stripe`,
  `Papers.arxiv_1210_7572.stripe_one_zero`,
  `Papers.arxiv_1210_7572.card_stripe_zero`,
  `Papers.arxiv_1210_7572.unitEnergy_eq_sum_stripes_zero`,
  `Papers.arxiv_1210_7572.sum_area_stripe_ge_zero`,
  `Papers.arxiv_1210_7572.sum_stripe_area_formula`,
  `Papers.arxiv_1210_7572.sum_stripe_area_formula_real`
- `Papers.arxiv_1210_7572.unitEnergy_one_ge_of_isCorner`,
  `Papers.arxiv_1210_7572.diagCornerParent`,
  `Papers.arxiv_1210_7572.diagCornerParent_def`,
  `Papers.arxiv_1210_7572.zeroShortestPathTree`,
  `Papers.arxiv_1210_7572.zeroShortestPathTree_def`,
  `Papers.arxiv_1210_7572.zeroShortestPathTree_adj`,
  `Papers.arxiv_1210_7572.cornerShortestPathTree`,
  `Papers.arxiv_1210_7572.cornerShortestPathTree_def`,
  `Papers.arxiv_1210_7572.isChannelNetwork_cornerShortestPathTree`,
  `Papers.arxiv_1210_7572.unitEnergy_one_cornerShortestPathTree`,
  `Papers.arxiv_1210_7572.isOptimalChannelNetwork_one_cornerShortestPathTree`,
  `Papers.arxiv_1210_7572.centerStar3`, `Papers.arxiv_1210_7572.centerStar3_def`,
  `Papers.arxiv_1210_7572.centerStar3_adj`,
  `Papers.arxiv_1210_7572.erratum_thm2_nonCorner_counterexample`
- `Papers.arxiv_1210_7572.stripe_rpow_sum_ge_zero`,
  `Papers.arxiv_1210_7572.unitEnergy_rpow_ge_of_isCorner`,
  `Papers.arxiv_1210_7572.unitEnergy_rpow_ge_line87_of_isCorner`,
  `Papers.arxiv_1210_7572.unitEnergy_half_ge_sharp_of_isCorner`
- `Papers.arxiv_1210_7572.card_nonLeaves_ge`,
  `Papers.arxiv_1210_7572.theorem_3_half_lower_bound`,
  `Papers.arxiv_1210_7572.erratum_thm3_proof_line89_counterexample`

## Source correspondence

- `Analytical_Results.tex` (Section 3.1, lines 35–90):
  - Stripes and `\label{eq:doublesum}`, `\label{qu:stripearea}`: `stripe`, `stripe_one_zero`,
    `card_stripe_zero`, `unitEnergy_eq_sum_stripes_zero`, `sum_area_stripe_ge_zero`.
  - Unit-exponent lower bound and shortest-path attainment (Theorem 2, lines 35–65):
    `sum_stripe_area_formula`, `unitEnergy_one_ge_of_isCorner`, `cornerShortestPathTree`,
    `unitEnergy_one_cornerShortestPathTree`, `isOptimalChannelNetwork_one_cornerShortestPathTree`.
  - Corner general-`\gamma` and `\gamma = 1 / 2` bounds (lines 71–87):
    `stripe_rpow_sum_ge_zero`, `unitEnergy_rpow_ge_of_isCorner`,
    `unitEnergy_rpow_ge_line87_of_isCorner`, `unitEnergy_half_ge_sharp_of_isCorner`.
  - Unconditional `\gamma = 1 / 2` bound (`\label{thm:main}`, line 68):
    `theorem_3_half_lower_bound`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_1210_7572

section Helpers

private lemma exists_reflTransGen_eq_of_step {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hstep : ∀ {x y : V}, D.Adj x y → f x ≤ f y + 1) {u v : V} (huv : ReflTransGen D.Adj u v) :
    ∀ {m : ℕ}, m ≤ f u → f v ≤ m → ∃ s : V, ReflTransGen D.Adj u s ∧ f s = m := by
  induction huv using Relation.ReflTransGen.head_induction_on with
  | refl => intro m hmu hvm; exact ⟨_, .refl, le_antisymm hvm hmu⟩
  | @head a b hab _ ih =>
    intro m hma hvm
    by_cases ham : f a = m
    · exact ⟨a, .refl, ham⟩
    · have hmb : m ≤ f b := by have := hstep hab; omega
      obtain ⟨s, hbs, hsm⟩ := ih hmb hvm
      exact ⟨s, .head hab hbs, hsm⟩

private lemma comparable_of_outNeighborSet_subsingleton {V : Type*} {D : Digraph V}
    (hsub : ∀ x : V, (D.outNeighborSet x).Subsingleton) {a b c : V}
    (hab : ReflTransGen D.Adj a b) (hac : ReflTransGen D.Adj a c) :
    ReflTransGen D.Adj b c ∨ ReflTransGen D.Adj c b := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl hac
  | @head a₁ x ha₁x _ ih =>
    cases hac using Relation.ReflTransGen.head_induction_on with
    | refl => exact .inr (.head ha₁x ‹_›)
    | head ha₁y hyc =>
      have hxy := hsub a₁ ha₁x ha₁y
      subst hxy; exact ih hyc

private lemma card_fin_lt (n m : ℕ) (hm : m ≤ n) :
    (Finset.univ.filter fun a : Fin n ↦ a.val < m).card = m := by
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_bij (fun (a : Fin n) _ ↦ a.val) (fun a ha ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha; exact Finset.mem_range.mpr ha
  · rw [Finset.mem_range] at hj
    exact ⟨⟨j, lt_of_lt_of_le hj hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩

private lemma two_mul_sum_Icc_one_int (m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 m, (k : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; push_cast; ring

private lemma six_mul_sum_sq_Icc_one_int (m : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 m, (k : ℤ) ^ 2 =
      (m : ℤ) * ((m : ℤ) + 1) * (2 * (m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; push_cast; ring

private lemma two_mul_sum_Icc_one_real (n : ℕ) :
    (2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
  have h := congrArg (Int.cast (R := ℝ)) (two_mul_sum_Icc_one_int n)
  push_cast at h; exact h

private lemma sum_Icc_two_real_aux {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (k : ℝ) = ((n : ℝ) ^ 2 + n) / 2 - 1 := by
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum := two_mul_sum_Icc_one_real n
  rw [hsplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n)] at hsum
  push_cast at hsum; linarith

end Helpers

section CornerStripesAndTheorem2

/-- The `k`-th Chebyshev-distance stripe around cell `r` in `Fin n × Fin n`, consisting of all
cells `i` at `kingDist i r = k - 1`. -/
def stripe (n : ℕ) (r : Fin n × Fin n) (k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun i ↦ kingDist i r = k - 1

/-- Definitional unfolding of `stripe`. -/
lemma stripe_def (n : ℕ) (r : Fin n × Fin n) (k : ℕ) :
    stripe n r k = Finset.univ.filter fun i ↦ kingDist i r = k - 1 := rfl

/-- Membership characterization for `stripe`. -/
@[simp, grind =] theorem mem_stripe_iff {n : ℕ} {r i : Fin n × Fin n} {k : ℕ} :
    i ∈ stripe n r k ↔ kingDist i r = k - 1 := by
  simp [stripe_def]

/-- Distinct stripes of index `k ≥ 1` around a fixed cell `r` are pairwise disjoint. -/
theorem pairwiseDisjoint_stripe (n : ℕ) (r : Fin n × Fin n) :
    (Set.Ici (1 : ℕ)).PairwiseDisjoint (stripe n r) := by
  intro k₁ hk₁ k₂ hk₂ _
  rw [Function.onFun, Finset.disjoint_left]; intro i hi₁ hi₂
  rw [mem_stripe_iff] at hi₁ hi₂; rw [Set.mem_Ici] at hk₁ hk₂; omega

/-- The first stripe around the origin `(0, 0)` is the singleton `{(0, 0)}`. -/
@[simp] theorem stripe_one_zero {n : ℕ} (hn : 0 < n) :
    stripe n (⟨0, hn⟩, ⟨0, hn⟩) 1 = {(⟨0, hn⟩, ⟨0, hn⟩)} := by
  ext i; simp [mem_stripe_iff, kingDist_eq_zero]

private lemma kingDist_zero_eq {n : ℕ} (hn : 0 < n) (i : Fin n × Fin n) :
    kingDist i (⟨0, hn⟩, ⟨0, hn⟩) = max i.1.val i.2.val := by
  rw [kingDist_def]; simp only [Nat.cast_zero, sub_zero, Int.natAbs_natCast]

/-- For `1 ≤ k ≤ n`, the `k`-th stripe around `(0, 0)` has cardinality `2 * k - 1`. -/
theorem card_stripe_zero {n : ℕ} (hn : 0 < n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card = 2 * k - 1 := by
  let A : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun i ↦ i.1.val = k - 1 ∧ i.2.val ≤ k - 1
  let B : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun i ↦ i.1.val < k - 1 ∧ i.2.val = k - 1
  have hunion : stripe n (⟨0, hn⟩, ⟨0, hn⟩) k = A ∪ B := by
    ext i; simp only [mem_stripe_iff, kingDist_zero_eq hn, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, A, B]; omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro i hiA hiB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hiA hiB; omega
  have hcardA : A.card = k := by
    conv_rhs => rw [← Finset.card_range k]
    refine Finset.card_bij (fun (i : Fin n × Fin n) _ ↦ i.2.val)
      (fun i hi ↦ Finset.mem_range.mpr
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hi₁ hi₂
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext h))
      (fun j hj ↦ by
        have hj' : j < k := Finset.mem_range.mp hj
        exact ⟨(⟨k - 1, by omega⟩, ⟨j, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, by dsimp only; omega⟩, rfl⟩)
  have hcardB : B.card = k - 1 := by
    conv_rhs => rw [← Finset.card_range (k - 1)]
    refine Finset.card_bij (fun (i : Fin n × Fin n) _ ↦ i.1.val)
      (fun i hi ↦ Finset.mem_range.mpr
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hi; exact hi.1))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hi₁ hi₂
        exact Prod.ext (Fin.ext h) (Fin.ext (by omega)))
      (fun j hj ↦ by
        have hj' : j < k - 1 := Finset.mem_range.mp hj
        exact ⟨(⟨j, by omega⟩, ⟨k - 1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj', rfl⟩, rfl⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]; omega

/-- Double-sum decomposition of `unitEnergy γ D (0, 0)` over the stripes `k = 2, ..., n`. -/
theorem unitEnergy_eq_sum_stripes_zero {n : ℕ} (hn : 0 < n) (γ : ℝ)
    (D : Digraph (Fin n × Fin n)) :
    unitEnergy γ D (⟨0, hn⟩, ⟨0, hn⟩) =
      ∑ k ∈ Finset.Icc 2 n, ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, (area D i : ℝ) ^ γ := by
  classical
  let r₀ : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  have hpart :
      (@Finset.erase (Fin n × Fin n) (Classical.decEq _) Finset.univ r₀) =
        (Finset.Icc 2 n).biUnion (stripe n r₀) := by
    ext i
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_biUnion,
      Finset.mem_Icc, mem_stripe_iff]
    constructor
    · intro hi
      have hpos : 0 < kingDist i r₀ := Nat.pos_of_ne_zero (fun h ↦ hi (kingDist_eq_zero.mp h))
      have hlt : kingDist i r₀ < n := by
        dsimp only [r₀]; rw [kingDist_zero_eq hn]; exact max_lt i.1.isLt i.2.isLt
      exact ⟨kingDist i r₀ + 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨k, ⟨hk2, _⟩, hdist⟩ rfl; rw [kingDist_self] at hdist; omega
  have hdisj : ((Finset.Icc 2 n : Set ℕ)).PairwiseDisjoint (stripe n r₀) :=
    (pairwiseDisjoint_stripe n r₀).subset fun _ hk ↦
      Set.mem_Ici.mpr (by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; omega)
  rw [unitEnergy_def, hpart, Finset.sum_biUnion hdisj]

private lemma card_outside_stripe_zero {n : ℕ} (hn : 0 < n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (Finset.univ.filter fun u : Fin n × Fin n ↦
      k - 1 ≤ kingDist u (⟨0, hn⟩, ⟨0, hn⟩)).card = n ^ 2 - (k - 1) ^ 2 := by
  let U : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun u ↦ k - 1 ≤ kingDist u (⟨0, hn⟩, ⟨0, hn⟩)
  let Vc : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun u ↦ kingDist u (⟨0, hn⟩, ⟨0, hn⟩) < k - 1
  have hdisj : Disjoint U Vc := by
    rw [Finset.disjoint_left]; intro u hu hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Vc] at hu hv; omega
  have hunion : U ∪ Vc = Finset.univ := by
    ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      U, Vc]
    exact le_or_gt (k - 1) (kingDist u (⟨0, hn⟩, ⟨0, hn⟩))
  have hVc_eq : Vc =
      (Finset.univ.filter fun a : Fin n ↦ a.val < k - 1) ×ˢ
        (Finset.univ.filter fun b : Fin n ↦ b.val < k - 1) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Vc]
    rw [kingDist_zero_eq hn, max_lt_iff]
  have hVc_card : Vc.card = (k - 1) ^ 2 := by
    rw [hVc_eq, Finset.card_product, card_fin_lt n (k - 1) (by omega), sq]
  have htot : U.card + Vc.card = n ^ 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  change U.card = n ^ 2 - (k - 1) ^ 2; omega

/-- Stripe drainage lower bound: for any channel network on `kingGridGraph n n` with outlet
`(0, 0)` and `2 ≤ k ≤ n`, the sum of node areas over stripe `k` is at least
`(stripe n (0, 0) k).card + (n ^ 2 - k ^ 2)`. -/
theorem sum_area_stripe_ge_zero {n : ℕ} (hn : 0 < n) {D : Digraph (Fin n × Fin n)}
    (hD : IsChannelNetwork (kingGridGraph n n) (⟨0, hn⟩, ⟨0, hn⟩) D)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    (stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card + (n ^ 2 - k ^ 2) ≤
      ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, area D i := by
  let r₀ : Fin n × Fin n := (⟨0, hn⟩, ⟨0, hn⟩)
  let U : Finset (Fin n × Fin n) := Finset.univ.filter fun u ↦ k - 1 ≤ kingDist u r₀
  have hcov : ∀ u ∈ U, ∃ s ∈ stripe n r₀ k, ReflTransGen D.Adj u s := by
    intro u hu; rw [Finset.mem_filter] at hu
    have hstep : ∀ {x y : Fin n × Fin n}, D.Adj x y → kingDist x r₀ ≤ kingDist y r₀ + 1 := by
      intro x y hxy
      have hG : kingDist x y = 1 := kingGridGraph_adj.mp (hD.adj_graph_of_adj hxy)
      exact (kingDist_triangle x y r₀).trans (by omega)
    obtain ⟨s, hus, hs⟩ := exists_reflTransGen_eq_of_step (fun x ↦ kingDist x r₀) hstep
      (hD.reflTransGen_root u) hu.2 (by rw [kingDist_self]; omega)
    exact ⟨s, mem_stripe_iff.mpr hs, hus⟩
  have hle := card_le_sum_area_of_forall_reflTransGen D (stripe n r₀ k) U hcov
  have hU_card := card_outside_stripe_zero hn (by omega) hkn
  have hS_card := card_stripe_zero hn (by omega) hkn
  have hsub_le : (k - 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hk_le : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hkn 2
  have heq : (stripe n r₀ k).card + (n ^ 2 - k ^ 2) = U.card := by
    rw [hU_card, hS_card]
    zify [hk2, hsub_le, hk_le, show 1 ≤ 2 * k by omega, show 1 ≤ k by omega]; ring
  rw [heq]; exact hle

/-- Closed-form integer identity for the stripe lower-bound sum (`6 * ∑ ... = 4n^3 - 3n^2 - n`). -/
theorem sum_stripe_area_formula (n : ℕ) :
    6 * ∑ k ∈ Finset.Icc 2 n, ((2 * (k : ℤ) - 1) + (n : ℤ) ^ 2 - (k : ℤ) ^ 2) =
      4 * (n : ℤ) ^ 3 - 3 * (n : ℤ) ^ 2 - n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 :
        ∑ k ∈ Finset.Icc 1 n, ((2 * (k : ℤ) - 1) + (n : ℤ) ^ 2 - (k : ℤ) ^ 2) =
          (2 * 1 - 1 + (n : ℤ) ^ 2 - 1 ^ 2) +
            ∑ k ∈ Finset.Icc 2 n, ((2 * (k : ℤ) - 1) + (n : ℤ) ^ 2 - (k : ℤ) ^ 2) := by
      rw [hsplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n)]; push_cast; rfl
    have hsum1 :
        ∑ k ∈ Finset.Icc 1 n, ((2 * (k : ℤ) - 1) + (n : ℤ) ^ 2 - (k : ℤ) ^ 2) =
          2 * (∑ k ∈ Finset.Icc 1 n, (k : ℤ)) +
            (∑ _k ∈ Finset.Icc 1 n, ((n : ℤ) ^ 2 - 1)) -
            ∑ k ∈ Finset.Icc 1 n, (k : ℤ) ^ 2 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]; ring
    have hconst : ∑ _k ∈ Finset.Icc 1 n, ((n : ℤ) ^ 2 - 1) = (n : ℤ) * ((n : ℤ) ^ 2 - 1) := by
      rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
    linarith [two_mul_sum_Icc_one_int n, six_mul_sum_sq_Icc_one_int n]

/-- Real-valued closed-form identity for the stripe lower-bound sum. -/
theorem sum_stripe_area_formula_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, ((2 * (k : ℝ) - 1) + (n : ℝ) ^ 2 - (k : ℝ) ^ 2) =
      (4 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 - n) / 6 := by
  have h := congrArg (Int.cast (R := ℝ)) (sum_stripe_area_formula n)
  push_cast at h; linarith

/-- Unit-exponent energy lower bound for any corner outlet `r` on a positive-size `n × n`
eight-neighbor grid (`0 < n`). -/
theorem unitEnergy_one_ge_of_isCorner {n : ℕ} (hn : 0 < n) {r : Fin n × Fin n}
    (hr : IsCorner n r) {D : Digraph (Fin n × Fin n)}
    (hD : IsChannelNetwork (kingGridGraph n n) r D) :
    (4 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 - n) / 6 ≤ unitEnergy 1 D r := by
  obtain ⟨φ, hφ⟩ := exists_iso_corner_to_zero hn hr
  let D₀ : Digraph (Fin n × Fin n) := D.mapEquiv φ.toEquiv
  have hD₀ : IsChannelNetwork (kingGridGraph n n) (⟨0, hn⟩, ⟨0, hn⟩) D₀ := by
    rw [← hφ]; exact (Iso.isChannelNetwork_iff φ).mpr hD
  have heq : unitEnergy 1 D r = unitEnergy 1 D₀ (⟨0, hn⟩, ⟨0, hn⟩) := by
    rw [← hφ]; exact (Iso.unitEnergy_eq φ 1 D r).symm
  rw [heq, unitEnergy_eq_sum_stripes_zero hn 1 D₀, ← sum_stripe_area_formula_real n]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hstripe := sum_area_stripe_ge_zero hn hD₀ hk.1 hk.2
  have hcard := card_stripe_zero hn (by omega) hk.2
  have h1 : 1 ≤ 2 * k := by omega
  have h2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk.2 2
  have hcast :
      (2 * (k : ℝ) - 1) + (n : ℝ) ^ 2 - (k : ℝ) ^ 2 =
        (((stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card + (n ^ 2 - k ^ 2) : ℕ) : ℝ) := by
    rw [hcard]; push_cast [Nat.cast_sub h1, Nat.cast_sub h2]; ring
  have hle_real :
      (((stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card + (n ^ 2 - k ^ 2) : ℕ) : ℝ) ≤
        ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, (area D₀ i : ℝ) ^ (1 : ℝ) := by
    have hnat : (((stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card + (n ^ 2 - k ^ 2) : ℕ) : ℝ) ≤
        ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, (area D₀ i : ℝ) := by exact_mod_cast hstripe
    simpa only [Real.rpow_one] using hnat
  linarith

/-- Parent map routing every cell `(u₁, u₂)` toward `(0, 0)` by decrementing each positive
coordinate by `1`. -/
def diagCornerParent (n : ℕ) (u : Fin n × Fin n) : Fin n × Fin n :=
  (⟨u.1.val - 1, by omega⟩, ⟨u.2.val - 1, by omega⟩)

/-- Definitional unfolding of `diagCornerParent`. -/
lemma diagCornerParent_def (n : ℕ) (u : Fin n × Fin n) :
    diagCornerParent n u = (⟨u.1.val - 1, by omega⟩, ⟨u.2.val - 1, by omega⟩) := rfl

/-- Shortest-path channel network on `kingGridGraph n n` rooted at `(0, 0)`, directing every
non-origin node along `diagCornerParent n`. -/
def zeroShortestPathTree (n : ℕ) (hn : 0 < n) : Digraph (Fin n × Fin n) :=
  digraphOfParent (⟨0, hn⟩, ⟨0, hn⟩) (diagCornerParent n)

/-- Definitional unfolding of `zeroShortestPathTree`. -/
lemma zeroShortestPathTree_def (n : ℕ) (hn : 0 < n) :
    zeroShortestPathTree n hn =
      digraphOfParent (⟨0, hn⟩, ⟨0, hn⟩) (diagCornerParent n) := rfl

/-- Adjacency characterization for `zeroShortestPathTree`. -/
@[simp, grind =] theorem zeroShortestPathTree_adj {n : ℕ} {hn : 0 < n} {u v : Fin n × Fin n} :
    (zeroShortestPathTree n hn).Adj u v ↔
      u ≠ (⟨0, hn⟩, ⟨0, hn⟩) ∧ diagCornerParent n u = v := by
  rw [zeroShortestPathTree_def, digraphOfParent_adj]

/-- Shortest-path channel network on `kingGridGraph n n` rooted at an arbitrary corner `r`,
obtained by transporting `zeroShortestPathTree` along a grid automorphism sending `r` to `(0, 0)`.
-/
noncomputable def cornerShortestPathTree (n : ℕ) (hn : 0 < n) (r : Fin n × Fin n)
    (hr : IsCorner n r) : Digraph (Fin n × Fin n) :=
  (zeroShortestPathTree n hn).mapEquiv (exists_iso_corner_to_zero hn hr).choose.symm.toEquiv

/-- Definitional unfolding of `cornerShortestPathTree`. -/
lemma cornerShortestPathTree_def (n : ℕ) (hn : 0 < n) (r : Fin n × Fin n) (hr : IsCorner n r) :
    cornerShortestPathTree n hn r hr =
      (zeroShortestPathTree n hn).mapEquiv
        (exists_iso_corner_to_zero hn hr).choose.symm.toEquiv := rfl

private theorem isChannelNetwork_zeroShortestPathTree {n : ℕ} (hn : 0 < n) :
    IsChannelNetwork (kingGridGraph n n) (⟨0, hn⟩, ⟨0, hn⟩) (zeroShortestPathTree n hn) := by
  rw [zeroShortestPathTree_def]
  refine isChannelNetwork_digraphOfParent (⟨0, hn⟩, ⟨0, hn⟩) (diagCornerParent n)
    (fun u ↦ kingDist u (⟨0, hn⟩, ⟨0, hn⟩)) ?_ ?_
  · intro x hx; rw [kingGridGraph_adj_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro heq; apply hx
      have h1 : x.1.val = x.1.val - 1 := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
      have h2 : x.2.val = x.2.val - 1 := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
      simp only [Prod.ext_iff, Fin.ext_iff]; omega
    · rw [diagCornerParent_def]; dsimp only; omega
    · rw [diagCornerParent_def]; dsimp only; omega
  · intro x hx
    rw [kingDist_zero_eq hn, kingDist_zero_eq hn, diagCornerParent_def]; dsimp only
    have hne : x.1.val ≠ 0 ∨ x.2.val ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hx (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2))
    omega

/-- `cornerShortestPathTree n hn r hr` is a valid channel network on `(kingGridGraph n n, r)`. -/
theorem isChannelNetwork_cornerShortestPathTree (n : ℕ) (hn : 0 < n) (r : Fin n × Fin n)
    (hr : IsCorner n r) :
    IsChannelNetwork (kingGridGraph n n) r (cornerShortestPathTree n hn r hr) := by
  let φ := (exists_iso_corner_to_zero hn hr).choose
  have hφ : φ r = (⟨0, hn⟩, ⟨0, hn⟩) := (exists_iso_corner_to_zero hn hr).choose_spec
  have hsymm : φ.symm (⟨0, hn⟩, ⟨0, hn⟩) = r := by rw [← hφ, φ.symm_apply_apply]
  have h := (Iso.isChannelNetwork_iff φ.symm).mpr (isChannelNetwork_zeroShortestPathTree hn)
  rwa [hsymm] at h

private lemma reflTransGen_zeroShortestPathTree_dist_le {n : ℕ} {hn : 0 < n}
    {a b : Fin n × Fin n} (hab : ReflTransGen (zeroShortestPathTree n hn).Adj a b) :
    kingDist b (⟨0, hn⟩, ⟨0, hn⟩) ≤ kingDist a (⟨0, hn⟩, ⟨0, hn⟩) := by
  induction hab with
  | refl => exact le_rfl
  | @tail c d _ hcd ih =>
    rw [zeroShortestPathTree_adj] at hcd; rcases hcd with ⟨_, rfl⟩
    rw [diagCornerParent_def, kingDist_zero_eq hn]; dsimp only
    rw [kingDist_zero_eq hn] at ih; omega

private lemma transGen_zeroShortestPathTree_dist_lt {n : ℕ} {hn : 0 < n}
    {a b : Fin n × Fin n} (hab : TransGen (zeroShortestPathTree n hn).Adj a b) :
    kingDist b (⟨0, hn⟩, ⟨0, hn⟩) < kingDist a (⟨0, hn⟩, ⟨0, hn⟩) := by
  induction hab with
  | single hadj =>
    rw [zeroShortestPathTree_adj] at hadj; rcases hadj with ⟨hne, rfl⟩
    rw [diagCornerParent_def, kingDist_zero_eq hn, kingDist_zero_eq hn]; dsimp only
    have hcoord : a.1.val ≠ 0 ∨ a.2.val ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hne (Prod.ext (Fin.ext hboth.1) (Fin.ext hboth.2))
    omega
  | @tail c d _ hcd ih =>
    rw [zeroShortestPathTree_adj] at hcd; rcases hcd with ⟨_, rfl⟩
    rw [diagCornerParent_def, kingDist_zero_eq hn]; dsimp only
    rw [kingDist_zero_eq hn] at ih; omega

private theorem unitEnergy_one_zeroShortestPathTree {n : ℕ} (hn : 0 < n) :
    unitEnergy 1 (zeroShortestPathTree n hn) (⟨0, hn⟩, ⟨0, hn⟩) =
      (4 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 - n) / 6 := by
  classical
  let D₀ := zeroShortestPathTree n hn
  have hD₀ := isChannelNetwork_zeroShortestPathTree hn
  have hstripe_eq : ∀ k ∈ Finset.Icc 2 n,
      ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, area D₀ i =
        (stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card + (n ^ 2 - k ^ 2) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    apply le_antisymm _ (sum_area_stripe_ge_zero hn hD₀ hk.1 hk.2)
    let U : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun u ↦ k - 1 ≤ kingDist u (⟨0, hn⟩, ⟨0, hn⟩)
    let cone (i : Fin n × Fin n) : Finset (Fin n × Fin n) :=
      @Finset.filter (Fin n × Fin n) (fun y ↦ ReflTransGen D₀.Adj y i)
        (Classical.decPred _) Finset.univ
    have harea_eq : ∀ i, area D₀ i = (cone i).card := fun i ↦ by rw [area_def]
    have hdisj :
        ((stripe n (⟨0, hn⟩, ⟨0, hn⟩) k : Set (Fin n × Fin n))).PairwiseDisjoint cone := by
      intro i₁ hi₁ i₂ hi₂ hne; rw [Function.onFun, Finset.disjoint_left]
      intro y hy₁ hy₂; rw [Finset.mem_coe, mem_stripe_iff] at hi₁ hi₂
      simp only [cone, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      rcases comparable_of_outNeighborSet_subsingleton hD₀.outNeighborSet_subsingleton hy₁ hy₂ with
          h12 | h21
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h12 with rfl | htr
        · exact hne rfl
        · have hlt := transGen_zeroShortestPathTree_dist_lt htr; omega
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h21 with rfl | htr
        · exact hne rfl
        · have hlt := transGen_zeroShortestPathTree_dist_lt htr; omega
    have hsub : (stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).biUnion cone ⊆ U := by
      intro y hy; rw [Finset.mem_biUnion] at hy; obtain ⟨i, hi, hyi⟩ := hy
      rw [mem_stripe_iff] at hi
      simp only [cone, Finset.mem_filter, Finset.mem_univ, true_and] at hyi
      have hle := reflTransGen_zeroShortestPathTree_dist_le hyi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hcard_le : ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, area D₀ i ≤ U.card := by
      simp_rw [harea_eq]; rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
    have hU_card := card_outside_stripe_zero hn (by omega) hk.2
    have hS_card := card_stripe_zero hn (by omega) hk.2
    have heq : (stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card + (n ^ 2 - k ^ 2) = U.card := by
      rw [hU_card, hS_card]
      zify [hk.1, Nat.pow_le_pow_left (by omega : k - 1 ≤ n) 2, Nat.pow_le_pow_left hk.2 2,
        show 1 ≤ 2 * k by omega, show 1 ≤ k by omega]; ring
    linarith
  rw [unitEnergy_eq_sum_stripes_zero hn 1 D₀, ← sum_stripe_area_formula_real n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hstripe := hstripe_eq k hk; rw [Finset.mem_Icc] at hk
  have hrhs : ((∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, area D₀ i : ℕ) : ℝ) =
      ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, (area D₀ i : ℝ) ^ (1 : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun i _ ↦ (Real.rpow_one _).symm
  have hcast : ((∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, area D₀ i : ℕ) : ℝ) =
      (((stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card + (n ^ 2 - k ^ 2) : ℕ) : ℝ) := by
    exact_mod_cast hstripe
  rw [← hrhs, hcast, card_stripe_zero hn (by omega) hk.2]
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub (Nat.pow_le_pow_left hk.2 2)]; ring

/-- `cornerShortestPathTree n hn r hr` attains the sharp unit-exponent energy lower bound
`(4 * n ^ 3 - 3 * n ^ 2 - n) / 6`. -/
theorem unitEnergy_one_cornerShortestPathTree (n : ℕ) (hn : 0 < n) (r : Fin n × Fin n)
    (hr : IsCorner n r) :
    unitEnergy 1 (cornerShortestPathTree n hn r hr) r =
      (4 * (n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 - n) / 6 := by
  let φ := (exists_iso_corner_to_zero hn hr).choose
  have hφ : φ r = (⟨0, hn⟩, ⟨0, hn⟩) := (exists_iso_corner_to_zero hn hr).choose_spec
  have hsymm : φ.symm (⟨0, hn⟩, ⟨0, hn⟩) = r := by rw [← hφ, φ.symm_apply_apply]
  have h := Iso.unitEnergy_eq φ.symm 1 (zeroShortestPathTree n hn) (⟨0, hn⟩, ⟨0, hn⟩)
  rw [hsymm] at h; rw [cornerShortestPathTree_def, h]
  exact unitEnergy_one_zeroShortestPathTree hn

/-- `cornerShortestPathTree n hn r hr` is a globally optimal channel network on
`(kingGridGraph n n, r)` for unit link weights and exponent `γ = 1`. -/
theorem isOptimalChannelNetwork_one_cornerShortestPathTree (n : ℕ) (hn : 0 < n)
    (r : Fin n × Fin n) (hr : IsCorner n r) :
    IsOptimalChannelNetwork (kingGridGraph n n) r (fun _ _ ↦ 1) 1
      (cornerShortestPathTree n hn r hr) := by
  rw [isOptimalChannelNetwork_iff]
  refine ⟨isChannelNetwork_cornerShortestPathTree n hn r hr, fun D' hD' ↦ ?_⟩
  rw [energy_unit_eq_unitEnergy, energy_unit_eq_unitEnergy,
    unitEnergy_one_cornerShortestPathTree n hn r hr]
  exact unitEnergy_one_ge_of_isCorner hn hr hD'

/-- Center-star digraph on the `3 × 3` grid routing every non-center cell directly to `(1, 1)`. -/
def centerStar3 : Digraph (Fin 3 × Fin 3) :=
  digraphOfParent ((1 : Fin 3), (1 : Fin 3)) (fun _ ↦ ((1 : Fin 3), (1 : Fin 3)))

/-- Definitional unfolding of `centerStar3`. -/
lemma centerStar3_def :
    centerStar3 =
      digraphOfParent ((1 : Fin 3), (1 : Fin 3)) (fun _ ↦ ((1 : Fin 3), (1 : Fin 3))) := rfl

/-- Adjacency characterization for `centerStar3`. -/
@[simp, grind =] theorem centerStar3_adj {u v : Fin 3 × Fin 3} :
    centerStar3.Adj u v ↔
      u ≠ ((1 : Fin 3), (1 : Fin 3)) ∧ v = ((1 : Fin 3), (1 : Fin 3)) := by
  rw [centerStar3_def, digraphOfParent_adj, eq_comm]

/-- Non-corner counterexample to the corner-free unit-exponent bound: `centerStar3` is a valid
channel network on `kingGridGraph 3 3` with non-corner center outlet `(1, 1)` and unit-exponent
energy `8 < 13 = (4 * 3 ^ 3 - 3 * 3 ^ 2 - 3) / 6`. -/
theorem erratum_thm2_nonCorner_counterexample :
    IsChannelNetwork (kingGridGraph 3 3) ((1 : Fin 3), (1 : Fin 3)) centerStar3 ∧
      ¬ IsCorner 3 ((1 : Fin 3), (1 : Fin 3)) ∧
      unitEnergy 1 centerStar3 ((1 : Fin 3), (1 : Fin 3)) = 8 ∧
      unitEnergy 1 centerStar3 ((1 : Fin 3), (1 : Fin 3)) <
        (4 * (3 : ℝ) ^ 3 - 3 * (3 : ℝ) ^ 2 - 3) / 6 := by
  classical
  let r : Fin 3 × Fin 3 := ((1 : Fin 3), (1 : Fin 3))
  have hD : IsChannelNetwork (kingGridGraph 3 3) r centerStar3 := by
    rw [centerStar3_def]
    refine isChannelNetwork_digraphOfParent r (fun _ ↦ r) (fun u ↦ if u = r then 0 else 1) ?_ ?_
    · intro x hx; rw [kingGridGraph_adj_iff]
      refine ⟨hx, ?_, ?_⟩ <;> dsimp only [r] <;> omega
    · intro x hx; simp [hx]
  have hnot : ¬ IsCorner 3 r := by rw [isCorner_iff]; decide
  have harea : ∀ x : Fin 3 × Fin 3, x ≠ r → area centerStar3 x = 1 := fun x hx ↦
    (area_eq_one_iff_isSource hD.isLoopless x).mpr fun y hy ↦ by
      rw [centerStar3_adj] at hy; exact hx hy.2
  have henergy : unitEnergy 1 centerStar3 r = 8 := by
    rw [unitEnergy_def]
    have herase :
        @Finset.erase (Fin 3 × Fin 3) (Classical.decEq _) Finset.univ r = Finset.univ.erase r := by
      ext x; simp
    rw [herase]
    have hsum :
        ∑ x ∈ Finset.univ.erase r, (area centerStar3 x : ℝ) ^ (1 : ℝ) =
          ∑ _x ∈ Finset.univ.erase r, (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [harea x (Finset.mem_erase.mp hx).1]; norm_num
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    norm_num
  exact ⟨hD, hnot, henergy, by rw [henergy]; norm_num⟩

end CornerStripesAndTheorem2

section GeneralGammaAndSharpCornerBounds

/-- Stripewise concave power-sum lower bound around `(0, 0)` for `0 ≤ γ ≤ 1` and `2 ≤ k ≤ n`. -/
theorem stripe_rpow_sum_ge_zero {n : ℕ} (hn : 0 < n) {D : Digraph (Fin n × Fin n)}
    (hD : IsChannelNetwork (kingGridGraph n n) (⟨0, hn⟩, ⟨0, hn⟩) D) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ((stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card : ℝ) - 1 + ((n : ℝ) ^ 2 - (k : ℝ) ^ 2 + 1) ^ γ ≤
      ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, (area D i : ℝ) ^ γ := by
  let S := stripe n (⟨0, hn⟩, ⟨0, hn⟩) k
  have hcard := card_stripe_zero hn (by omega) hkn
  have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  let s : ℝ := (S.card : ℝ) + ((n : ℝ) ^ 2 - (k : ℝ) ^ 2)
  have hns : (S.card : ℝ) ≤ s := by
    have hk_le : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    dsimp only [s]; linarith
  have hsum : s ≤ ∑ i ∈ S, (area D i : ℝ) := by
    have hle : ((S.card + (n ^ 2 - k ^ 2) : ℕ) : ℝ) ≤ ∑ i ∈ S, (area D i : ℝ) := by
      exact_mod_cast sum_area_stripe_ge_zero hn hD hk2 hkn
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left hkn 2)] at hle; exact hle
  have hmin := finset_sum_rpow_ge_of_one_le_sum_ge S hne hγ0 hγ1 hns
    (fun i _ ↦ by exact_mod_cast one_le_area D i) hsum
  have hrhs : s - ((S.card : ℝ) - 1) = (n : ℝ) ^ 2 - (k : ℝ) ^ 2 + 1 := by dsimp only [s]; ring
  rwa [hrhs] at hmin

private lemma sum_Icc_two_two_mul_sub_two (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, (2 * (k : ℝ) - 2) = (n : ℝ) ^ 2 - n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum1 : ∑ k ∈ Finset.Icc 1 n, (2 * (k : ℝ) - 2) =
        ∑ k ∈ Finset.Icc 2 n, (2 * (k : ℝ) - 2) := by
      rw [hsplit, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n)]; norm_num
    rw [← hsum1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
    have hcard : n + 1 - 1 = n := by omega
    rw [hcard, nsmul_eq_mul, two_mul_sum_Icc_one_real n]; ring

/-- General-exponent lower bound (`0 ≤ γ ≤ 1`) for any corner outlet `r` on a positive-size
`n × n` eight-neighbor grid (`0 < n`). -/
theorem unitEnergy_rpow_ge_of_isCorner {n : ℕ} (hn : 0 < n) {r : Fin n × Fin n}
    (hr : IsCorner n r) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {D : Digraph (Fin n × Fin n)} (hD : IsChannelNetwork (kingGridGraph n n) r D) :
    (n : ℝ) ^ 2 - n + (n : ℝ) ^ (2 * γ + 1) - (n : ℝ) ^ (2 * γ) -
      ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (2 * γ) ≤ unitEnergy γ D r := by
  obtain ⟨φ, hφ⟩ := exists_iso_corner_to_zero hn hr
  let D₀ : Digraph (Fin n × Fin n) := D.mapEquiv φ.toEquiv
  have hD₀ : IsChannelNetwork (kingGridGraph n n) (⟨0, hn⟩, ⟨0, hn⟩) D₀ := by
    rw [← hφ]; exact (Iso.isChannelNetwork_iff φ).mpr hD
  have heq : unitEnergy γ D r = unitEnergy γ D₀ (⟨0, hn⟩, ⟨0, hn⟩) := by
    rw [← hφ]; exact (Iso.unitEnergy_eq φ γ D r).symm
  rw [heq, unitEnergy_eq_sum_stripes_zero hn γ D₀]
  have hterm : ∀ k ∈ Finset.Icc 2 n,
      (2 * (k : ℝ) - 2) + ((n : ℝ) ^ (2 * γ) - (k : ℝ) ^ (2 * γ)) ≤
        ∑ i ∈ stripe n (⟨0, hn⟩, ⟨0, hn⟩) k, (area D₀ i : ℝ) ^ γ := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hstripe := stripe_rpow_sum_ge_zero hn hD₀ hγ0 hγ1 hk.1 hk.2
    have hcard := card_stripe_zero hn (by omega) hk.2
    have hcard_r : ((stripe n (⟨0, hn⟩, ⟨0, hn⟩) k).card : ℝ) - 1 = 2 * (k : ℝ) - 2 := by
      rw [hcard]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; ring
    have ha_nonneg : 0 ≤ (n : ℝ) ^ 2 - (k : ℝ) ^ 2 + 1 := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk.2
      nlinarith
    have hb_nonneg : 0 ≤ (k : ℝ) ^ 2 - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have hsubadd := Real.rpow_add_le_add_rpow ha_nonneg hb_nonneg hγ0 hγ1
    rw [show ((n : ℝ) ^ 2 - (k : ℝ) ^ 2 + 1) + ((k : ℝ) ^ 2 - 1) = (n : ℝ) ^ 2 by ring] at hsubadd
    have hpow_n : ((n : ℝ) ^ 2) ^ γ = (n : ℝ) ^ (2 * γ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    have hpow_k : ((k : ℝ) ^ 2) ^ γ = (k : ℝ) ^ (2 * γ) := by
      rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg k)]; norm_num
    have hk_mono := Real.rpow_le_rpow hb_nonneg (by linarith : (k : ℝ) ^ 2 - 1 ≤ (k : ℝ) ^ 2) hγ0
    rw [hcard_r] at hstripe; linarith
  have hsum_le := Finset.sum_le_sum hterm
  have hadd := Finset.sum_add_distrib (s := Finset.Icc 2 n)
    (f := fun k ↦ 2 * (k : ℝ) - 2) (g := fun k ↦ (n : ℝ) ^ (2 * γ) - (k : ℝ) ^ (2 * γ))
  rw [hadd, sum_Icc_two_two_mul_sub_two n, Finset.sum_sub_distrib] at hsum_le
  have hconst_n : ∑ _k ∈ Finset.Icc 2 n, (n : ℝ) ^ (2 * γ) =
      (n : ℝ) ^ (2 * γ + 1) - (n : ℝ) ^ (2 * γ) := by
    rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 2 = n - 1 by omega, nsmul_eq_mul,
      Nat.cast_sub hn, Nat.cast_one]
    linarith [Real.rpow_add_one' (Nat.cast_nonneg n) (by linarith : 2 * γ + 1 ≠ 0)]
  rw [hconst_n] at hsum_le; linarith

/-- Weakened form of `unitEnergy_rpow_ge_of_isCorner` with linear term `- 3 * n`. -/
theorem unitEnergy_rpow_ge_line87_of_isCorner {n : ℕ} (hn : 0 < n) {r : Fin n × Fin n}
    (hr : IsCorner n r) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {D : Digraph (Fin n × Fin n)} (hD : IsChannelNetwork (kingGridGraph n n) r D) :
    (n : ℝ) ^ 2 - 3 * n + (n : ℝ) ^ (2 * γ + 1) - (n : ℝ) ^ (2 * γ) -
      ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (2 * γ) ≤ unitEnergy γ D r := by
  have h := unitEnergy_rpow_ge_of_isCorner hn hr hγ0 hγ1 hD
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Sharp corner-outlet energy lower bound at `γ = 1 / 2`:
`(3 / 2) * n ^ 2 - (5 / 2) * n + 1 ≤ unitEnergy (1 / 2) D r` for `0 < n` and `IsCorner n r`. -/
theorem unitEnergy_half_ge_sharp_of_isCorner {n : ℕ} (hn : 0 < n) {r : Fin n × Fin n}
    (hr : IsCorner n r) {D : Digraph (Fin n × Fin n)}
    (hD : IsChannelNetwork (kingGridGraph n n) r D) :
    (3 / 2 : ℝ) * (n : ℝ) ^ 2 - (5 / 2 : ℝ) * n + 1 ≤ unitEnergy (1 / 2) D r := by
  have h := unitEnergy_rpow_ge_of_isCorner hn hr (γ := 1 / 2) (by norm_num) (by norm_num) hD
  have hn1 : (n : ℝ) ^ (2 * (1 / 2 : ℝ) + 1) = (n : ℝ) ^ 2 := by norm_num
  have hn2 : (n : ℝ) ^ (2 * (1 / 2 : ℝ)) = n := by norm_num
  have hsum : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (2 * (1 / 2 : ℝ)) = ((n : ℝ) ^ 2 + n) / 2 - 1 := by
    have hcongr : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (2 * (1 / 2 : ℝ)) =
        ∑ k ∈ Finset.Icc 2 n, (k : ℝ) := Finset.sum_congr rfl fun k _ ↦ by norm_num
    rw [hcongr, sum_Icc_two_real_aux hn]
  rw [hn1, hn2, hsum] at h; linarith

end GeneralGammaAndSharpCornerBounds

section UnconditionalTheorem3

/-- Non-leaf count lower bound on `kingGridGraph n n`: if `K` is the finset of non-outlet cells
with `2 ≤ area D v`, then `n ^ 2 - 1 ≤ 8 + 7 * K.card`. -/
theorem card_nonLeaves_ge {n : ℕ} {r : Fin n × Fin n} {D : Digraph (Fin n × Fin n)}
    (hD : IsChannelNetwork (kingGridGraph n n) r D) :
    n ^ 2 - 1 ≤
      8 + 7 * (((Finset.univ : Finset (Fin n × Fin n)).erase r).filter
        fun v ↦ 2 ≤ area D v).card := by
  classical
  let K : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).erase r).filter fun v ↦ 2 ≤ area D v
  have hr_not : r ∉ K := by
    simp only [K, Finset.mem_filter, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
      not_false_eq_true]
  have hcov :
      (Finset.univ : Finset (Fin n × Fin n)).erase r ⊆ (insert r K).biUnion (children D) := by
    intro u hu; rw [Finset.mem_erase] at hu
    have hadj : D.Adj u (parent D r u) := adj_parent hD hu.1
    refine Finset.mem_biUnion.mpr ⟨parent D r u, ?_, mem_children_iff.mpr hadj⟩
    rw [Finset.mem_insert]
    by_cases hp : parent D r u = r
    · exact .inl hp
    · refine .inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp, Finset.mem_univ _⟩, ?_⟩)
      have hlt := area_lt_of_adj hD.isAcyclic hadj; have h1 := one_le_area D u; omega
  have hr_deg : (children D r).card ≤ 8 := by
    have hsub : children D r ⊆ (kingGridGraph n n).neighborFinset r := fun u hu ↦
      (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hD.adj_graph_of_adj (mem_children_iff.mp hu)).symm
    calc (children D r).card
        ≤ ((kingGridGraph n n).neighborFinset r).card := Finset.card_le_card hsub
      _ = (kingGridGraph n n).degree r := SimpleGraph.card_neighborFinset_eq_degree _ _
      _ ≤ 8 := degree_kingGridGraph_le_eight n n r
  have hw_deg : ∀ w ∈ K, (children D w).card ≤ 7 := by
    intro w hw
    have hadj := adj_parent hD (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1
    have hmem_nbr : parent D r w ∈ (kingGridGraph n n).neighborFinset w :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (hD.adj_graph_of_adj hadj)
    have hnot_child : parent D r w ∉ children D w := fun hc ↦
      hD.isOriented hadj (mem_children_iff.mp hc)
    have hsub : children D w ⊆ ((kingGridGraph n n).neighborFinset w).erase (parent D r w) :=
      fun u hu ↦ Finset.mem_erase.mpr ⟨fun heq ↦ hnot_child (heq ▸ hu),
        (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (hD.adj_graph_of_adj (mem_children_iff.mp hu)).symm⟩
    calc (children D w).card
        ≤ (((kingGridGraph n n).neighborFinset w).erase (parent D r w)).card :=
          Finset.card_le_card hsub
      _ = ((kingGridGraph n n).neighborFinset w).card - 1 := Finset.card_erase_of_mem hmem_nbr
      _ = (kingGridGraph n n).degree w - 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ 8 - 1 := Nat.sub_le_sub_right (degree_kingGridGraph_le_eight n n w) 1
      _ = 7 := rfl
  have hcard_erase : ((Finset.univ : Finset (Fin n × Fin n)).erase r).card = n ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  calc n ^ 2 - 1
      = ((Finset.univ : Finset (Fin n × Fin n)).erase r).card := hcard_erase.symm
    _ ≤ ((insert r K).biUnion (children D)).card := Finset.card_le_card hcov
    _ ≤ ∑ w ∈ insert r K, (children D w).card := Finset.card_biUnion_le
    _ = (children D r).card + ∑ w ∈ K, (children D w).card := Finset.sum_insert hr_not
    _ ≤ 8 + ∑ _w ∈ K, 7 := add_le_add hr_deg (Finset.sum_le_sum hw_deg)
    _ = 8 + 7 * K.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = (Real.sqrt x) ^ 3 := by
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add_one' hx (by norm_num),
    ← Real.sqrt_eq_rpow]
  calc Real.sqrt x * x = Real.sqrt x * (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hx]
    _ = (Real.sqrt x) ^ 3 := by ring

private lemma sum_sqrt_Icc_ge (k : ℕ) :
    (2 / 3 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 k, Real.sqrt j := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]
    rw [Real.zero_rpow (by norm_num)]; norm_num
  | succ k ih =>
    have hle : 1 ≤ k + 1 := by omega
    rw [Finset.sum_Icc_succ_top hle]
    let a : ℝ := Real.sqrt k
    let b : ℝ := Real.sqrt (k + 1)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb1 : 1 ≤ b := Real.one_le_sqrt.mpr (by exact_mod_cast hle)
    have ha_sq : a ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
    have hb_sq : b ^ 2 = k + 1 := by
      dsimp only [b]; rw [Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ k + 1))]
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hrk := rpow_three_halves_eq_sqrt_cube (Nat.cast_nonneg k)
    have hrk1 := rpow_three_halves_eq_sqrt_cube (Nat.cast_nonneg (k + 1))
    have hdiff : (2 / 3 : ℝ) * (b ^ 3 - a ^ 3) ≤ b := by
      have hid : (2 * (b ^ 3 - a ^ 3)) * (b + a) = 2 * (b ^ 2 + a * b + a ^ 2) := by
        calc (2 * (b ^ 3 - a ^ 3)) * (b + a)
            = 2 * (b ^ 2 + a * b + a ^ 2) * (b ^ 2 - a ^ 2) := by ring
          _ = 2 * (b ^ 2 + a * b + a ^ 2) := by rw [show b ^ 2 - a ^ 2 = 1 by linarith, mul_one]
      have hmul : (2 * (b ^ 3 - a ^ 3)) * (b + a) ≤ (3 * b) * (b + a) := by
        linarith [mul_nonneg (by linarith : 0 ≤ b - a) (by linarith : 0 ≤ b + 2 * a)]
      linarith [le_of_mul_le_mul_right hmul (by linarith : 0 < b + a)]
    rw [hrk] at ih; rw [hrk1]; dsimp only [b] at hdiff ⊢; push_cast at hdiff ⊢; linarith

private lemma two_mul_half_pow_three_halves {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * ((a + b) / 2) ^ (3 / 2 : ℝ) ≤ a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ) := by
  let x : ℝ := Real.sqrt a; let y : ℝ := Real.sqrt b; let z : ℝ := Real.sqrt ((a + b) / 2)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _; have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  rw [rpow_three_halves_eq_sqrt_cube ha, rpow_three_halves_eq_sqrt_cube hb,
    rpow_three_halves_eq_sqrt_cube (by linarith)]
  have hsq_le : (2 * z ^ 3) ^ 2 ≤ (x ^ 3 + y ^ 3) ^ 2 := by
    have h2z2 : 2 * z ^ 2 = x ^ 2 + y ^ 2 := by
      dsimp only [x, y, z]; rw [Real.sq_sqrt (by linarith), Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
    have hfac : 0 ≤ (x - y) ^ 2 * (x ^ 4 + 2 * x ^ 3 * y + 2 * x * y ^ 3 + y ^ 4) := by
      positivity
    have hz6 : 8 * z ^ 6 = (x ^ 2 + y ^ 2) ^ 3 := by
      calc 8 * z ^ 6 = (2 * z ^ 2) ^ 3 := by ring
        _ = (x ^ 2 + y ^ 2) ^ 3 := by rw [h2z2]
    linarith
  rcases eq_or_lt_of_le (by positivity : 0 ≤ (x ^ 3 + y ^ 3) + 2 * z ^ 3) with h0 | hpos
  · have hz3 : z ^ 3 = 0 := by nlinarith [pow_nonneg hx0 3, pow_nonneg hy0 3, pow_nonneg hz0 3]
    linarith
  · have hge : 0 ≤ (x ^ 3 + y ^ 3) - 2 * z ^ 3 := by nlinarith
    linarith

private lemma card_col_slice (n : ℕ) (c : Fin n) :
    (Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c).card = n := by
  have heq : (Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c) =
      {c} ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton, and_true]
  rw [heq, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Fintype.card_fin]

private lemma col_cut_sum_area_ge {n : ℕ} {r : Fin n × Fin n} {D : Digraph (Fin n × Fin n)}
    (hD : IsChannelNetwork (kingGridGraph n n) r D) {c : Fin n} (hc : c ≠ r.1) :
    (if r.1 < c then n * (n - c.val) else n * (c.val + 1)) ≤
      ∑ v ∈ Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c, area D v := by
  let X : Finset (Fin n × Fin n) := Finset.univ.filter fun u ↦ u.1 = c
  have hprod_card : ∀ (P : Fin n → Prop) [DecidablePred P],
      (Finset.univ.filter fun u : Fin n × Fin n ↦ P u.1).card =
        (Finset.univ.filter P).card * n := fun P _ ↦ by
    have heq : (Finset.univ.filter fun u : Fin n × Fin n ↦ P u.1) =
        (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin n)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  split_ifs with hrc
  · let U : Finset (Fin n × Fin n) := Finset.univ.filter fun u ↦ c.val ≤ u.1.val
    have hcov : ∀ u ∈ U, ∃ s ∈ X, ReflTransGen D.Adj u s := fun u hu ↦ by
      rw [Finset.mem_filter] at hu
      have hstep : ∀ {x y : Fin n × Fin n}, D.Adj x y → x.1.val ≤ y.1.val + 1 := fun {x y} hxy ↦
        by have := kingGridGraph_adj_iff.mp (hD.adj_graph_of_adj hxy); omega
      obtain ⟨s, hus, hs⟩ := exists_reflTransGen_eq_of_step (fun x : Fin n × Fin n ↦ x.1.val)
        hstep (hD.reflTransGen_root u) (m := c.val) hu.2 (le_of_lt hrc)
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hs⟩, hus⟩
    have hcompl : (Finset.univ.filter fun a : Fin n ↦ c.val ≤ a.val) ∪
        (Finset.univ.filter fun a : Fin n ↦ a.val < c.val) = Finset.univ := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_or_gt c.val a.val
    have hdisj : Disjoint (Finset.univ.filter fun a : Fin n ↦ c.val ≤ a.val)
        (Finset.univ.filter fun a : Fin n ↦ a.val < c.val) := by
      rw [Finset.disjoint_left]; intro a ha hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; omega
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hcompl, Finset.card_univ, Fintype.card_fin, card_fin_lt n c.val (le_of_lt c.isLt)] at htot
    have hfst : (Finset.univ.filter fun a : Fin n ↦ c.val ≤ a.val).card = n - c.val := by omega
    have hU : U.card = n * (n - c.val) := by
      rw [show U.card = _ from hprod_card (fun a : Fin n ↦ c.val ≤ a.val), hfst, mul_comm]
    exact hU ▸ card_le_sum_area_of_forall_reflTransGen D X U hcov
  · have hcr : c < r.1 := lt_of_le_of_ne (Fin.not_lt.mp hrc) hc
    let U : Finset (Fin n × Fin n) := Finset.univ.filter fun u ↦ u.1.val ≤ c.val
    have hcov : ∀ u ∈ U, ∃ s ∈ X, ReflTransGen D.Adj u s := fun u hu ↦ by
      rw [Finset.mem_filter] at hu
      have hstep : ∀ {x y : Fin n × Fin n}, D.Adj x y → n - x.1.val ≤ (n - y.1.val) + 1 :=
        fun {x y} hxy ↦ by
          have := kingGridGraph_adj_iff.mp (hD.adj_graph_of_adj hxy)
          have hx := x.1.isLt; have hy := y.1.isLt; omega
      have hu_lt := u.1.isLt; have hr_lt := r.1.isLt; have hc_lt := c.isLt
      have huc : u.1.val ≤ c.val := hu.2; have hcv : c.val < r.1.val := hcr
      obtain ⟨s, hus, hs⟩ := exists_reflTransGen_eq_of_step (fun x : Fin n × Fin n ↦ n - x.1.val)
        hstep (hD.reflTransGen_root u) (m := n - c.val) (by omega) (by omega)
      have hs_lt := s.1.isLt
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by omega)⟩, hus⟩
    have heq : (Finset.univ.filter fun a : Fin n ↦ a.val ≤ c.val) =
        Finset.univ.filter fun a : Fin n ↦ a.val < c.val + 1 := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hU : U.card = n * (c.val + 1) := by
      rw [show U.card = _ from hprod_card (fun a : Fin n ↦ a.val ≤ c.val), heq,
        card_fin_lt n (c.val + 1) c.isLt, mul_comm]
    exact hU ▸ card_le_sum_area_of_forall_reflTransGen D X U hcov

private lemma col_energy_ge_of_slope {n : ℕ} {D : Digraph (Fin n × Fin n)}
    (S₀ K : Finset (Fin n × Fin n)) (m_len : ℕ) (hm_len : S₀.card = m_len)
    (hK_ge : ∀ v ∈ S₀ ∩ K, 2 ≤ area D v) :
    (m_len : ℝ) + ((S₀ ∩ K).card : ℝ) *
      ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) ≤
      ∑ v ∈ S₀, Real.sqrt (area D v) := by
  classical
  let cSlope : ℝ := (Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)
  have hcSlope_le : 1 + cSlope ≤ Real.sqrt 2 := by
    have hpos : 0 < 1 / (Real.sqrt (n + 1) + Real.sqrt 2) := by positivity
    dsimp only [cSlope]; linarith
  have hsplit : S₀ = (S₀ ∩ K) ∪ (S₀ \ K) := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj : Disjoint (S₀ ∩ K) (S₀ \ K) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have h1 : ((S₀ ∩ K).card : ℝ) * (1 + cSlope) ≤ ∑ v ∈ S₀ ∩ K, Real.sqrt (area D v) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun v hv ↦
      hcSlope_le.trans (Real.sqrt_le_sqrt (by exact_mod_cast hK_ge v hv))
  have h2 : ((S₀ \ K).card : ℝ) * 1 ≤ ∑ v ∈ S₀ \ K, Real.sqrt (area D v) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun v _ ↦ Real.one_le_sqrt.mpr (by exact_mod_cast one_le_area D v)
  have hsum_ge : ((S₀ ∩ K).card : ℝ) * (1 + cSlope) + ((S₀ \ K).card : ℝ) * 1 ≤
      ∑ v ∈ S₀, Real.sqrt (area D v) := by
    conv_rhs => rw [hsplit, Finset.sum_union hdisj]
    exact add_le_add h1 h2
  have hcards : ((S₀ ∩ K).card : ℝ) + ((S₀ \ K).card : ℝ) = m_len := by
    exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, hm_len] :
      (S₀ ∩ K).card + (S₀ \ K).card = m_len)
  nlinarith

private lemma col_energy_ge_inner {n : ℕ} {r : Fin n × Fin n} {D : Digraph (Fin n × Fin n)}
    {c : Fin n} (hc : c ≠ r.1)
    {M : ℕ} (hM_le : M ≤ ∑ v ∈ Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c, area D v)
    (h2n : 2 * n ≤ M) :
    ((n : ℝ) - 1) + Real.sqrt ((M - n + 1 : ℕ) : ℝ) +
      ((((Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c) ∩
        (((Finset.univ : Finset (Fin n × Fin n)).erase r).filter fun v ↦
          2 ≤ area D v)).card : ℝ) - 1) *
        ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) ≤
      ∑ v ∈ Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c, Real.sqrt (area D v) := by
  classical
  let X : Finset (Fin n × Fin n) := Finset.univ.filter fun u ↦ u.1 = c
  let K : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).erase r).filter fun v ↦ 2 ≤ area D v
  let S : Finset (Fin n × Fin n) := X ∩ K
  have hX_card : X.card = n := card_col_slice n c
  have hr_not_X : r ∉ X := fun h ↦ hc (Finset.mem_filter.mp h).2.symm
  have hsplit : X = S ∪ (X \ K) := by
    ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, S]; tauto
  have hdisj : Disjoint S (X \ K) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hrest_one : ∀ v ∈ X \ K, area D v = 1 := by
    intro v hv; rw [Finset.mem_sdiff] at hv
    have hv_ne : v ≠ r := fun heq ↦ hr_not_X (heq ▸ hv.1)
    have hv_lt : area D v < 2 := by
      by_contra hge; push Not at hge
      exact hv.2 (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_univ _⟩, hge⟩)
    have := one_le_area D v; omega
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : X ⊆ X \ K := fun v hvX ↦ Finset.mem_sdiff.mpr ⟨hvX, fun hvK ↦ by
      have hvS : v ∈ S := Finset.mem_inter.mpr ⟨hvX, hvK⟩
      rw [hemp] at hvS; exact Finset.notMem_empty v hvS⟩
    have hsum1 : ∑ v ∈ X, area D v = n := by
      rw [Finset.sum_congr rfl fun v hv ↦ hrest_one v (hsub hv), Finset.sum_const, smul_eq_mul,
        mul_one, hX_card]
    change M ≤ ∑ v ∈ X, area D v at hM_le; omega
  have hS_card_le : S.card ≤ n := (Finset.card_le_card Finset.inter_subset_left).trans_eq hX_card
  have hdiff_card : (X \ K).card = n - S.card := by
    have htot : S.card + (X \ K).card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, hX_card]
    omega
  have hdiff_one : ∑ v ∈ X \ K, area D v = n - S.card := by
    rw [Finset.sum_congr rfl hrest_one, Finset.sum_const, smul_eq_mul, mul_one, hdiff_card]
  have hsum_X_nat : ∑ v ∈ X, area D v = (∑ v ∈ S, area D v) + (n - S.card) := by
    conv_lhs => rw [hsplit, Finset.sum_union hdisj, hdiff_one]
  have hS_sum : (M : ℝ) - n + S.card ≤ ∑ v ∈ S, (area D v : ℝ) := by
    have h1 : (M : ℝ) ≤ ((∑ v ∈ S, area D v) + (n - S.card) : ℕ) :=
      by exact_mod_cast hM_le.trans_eq hsum_X_nat
    push_cast [Nat.cast_sub hS_card_le] at h1; linarith
  have h1_le : (S.card : ℝ) ≤ n := by exact_mod_cast hS_card_le
  have h2_le : 2 * (n : ℝ) ≤ M := by exact_mod_cast h2n
  have hmin := finset_sum_rpow_ge_of_ge_le_sum S hS_ne (b := 2) (s := (M : ℝ) - n + S.card)
    (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (fun v hv ↦ by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2) hS_sum
  simp only [← Real.sqrt_eq_rpow] at hmin
  let A : ℝ := ((M - n + 1 : ℕ) : ℝ)
  let B : ℝ := (M : ℝ) - n + S.card - ((S.card : ℝ) - 1) * 2
  have hA_eq : A = (M : ℝ) - n + 1 := by
    dsimp only [A]; push_cast [Nat.cast_sub (by omega : n ≤ M)]; ring
  have hB_eq : B = (M : ℝ) - n - S.card + 2 := by dsimp only [B]; ring
  have hden_pos : 0 < Real.sqrt (n + 1) + Real.sqrt 2 := by positivity
  have hden_le : Real.sqrt (n + 1) + Real.sqrt 2 ≤ Real.sqrt A + Real.sqrt B := by
    have := Real.sqrt_le_sqrt (by linarith : (n : ℝ) + 1 ≤ A)
    have := Real.sqrt_le_sqrt (by linarith : (2 : ℝ) ≤ B); linarith
  have hAB_mul : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = (S.card : ℝ) - 1 := by
    have hA0 : 0 ≤ A := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    have hB0 : 0 ≤ B := by linarith
    calc (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B)
        = (Real.sqrt A) ^ 2 - (Real.sqrt B) ^ 2 := by ring
      _ = A - B := by rw [Real.sq_sqrt hA0, Real.sq_sqrt hB0]
      _ = (S.card : ℝ) - 1 := by rw [hA_eq, hB_eq]; ring
  have hS_ge1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hS_ne.card_pos
  have hdiff_le :
      Real.sqrt A - Real.sqrt B ≤ ((S.card : ℝ) - 1) / (Real.sqrt (n + 1) + Real.sqrt 2) := by
    rw [le_div_iff₀ hden_pos]
    have hnonneg : 0 ≤ Real.sqrt A - Real.sqrt B :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by rw [hA_eq, hB_eq]; linarith))
    exact (mul_le_mul_of_nonneg_left hden_le hnonneg).trans_eq hAB_mul
  have hdiff_sum : ∑ v ∈ X \ K, Real.sqrt (area D v) = (n : ℝ) - S.card := by
    have hones : ∀ v ∈ X \ K, Real.sqrt (area D v) = 1 := fun v hv ↦ by
      rw [hrest_one v hv]; norm_num
    rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one, hdiff_card,
      Nat.cast_sub hS_card_le]
  have hX_sum : ∑ v ∈ X, Real.sqrt (area D v) =
      (∑ v ∈ S, Real.sqrt (area D v)) + ((n : ℝ) - S.card) := by
    conv_lhs => rw [hsplit, Finset.sum_union hdisj, hdiff_sum]
  have hdiv_eq : ((S.card : ℝ) - 1) / (Real.sqrt (n + 1) + Real.sqrt 2) =
      ((S.card : ℝ) - 1) * (1 / (Real.sqrt (n + 1) + Real.sqrt 2)) := div_eq_mul_one_div _ _
  rw [hX_sum]; dsimp only [A, B] at hmin hdiff_le hdiv_eq ⊢; linarith

private lemma sum_col_side_bound {n : ℕ} {r : Fin n × Fin n} {D : Digraph (Fin n × Fin n)}
    (X : Fin n → Finset (Fin n × Fin n)) (K : Finset (Fin n × Fin n))
    (hX : ∀ c, X c = Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c)
    (hK : K = ((Finset.univ : Finset (Fin n × Fin n)).erase r).filter fun v ↦ 2 ≤ area D v)
    (C : Finset (Fin n)) (k : ℕ) (f : ℕ → Fin n)
    (hf_mem : ∀ j ∈ Finset.Icc 1 k, f j ∈ C)
    (hf_inj : ∀ j₁ ∈ Finset.Icc 1 k, ∀ j₂ ∈ Finset.Icc 1 k, f j₁ = f j₂ → j₁ = j₂)
    (hf_surj : ∀ c ∈ C, ∃ j ∈ Finset.Icc 1 k, f j = c)
    (hf_ne : ∀ j ∈ Finset.Icc 1 k, f j ≠ r.1)
    (hf_cut : ∀ j ∈ Finset.Icc 1 k, n * j ≤ ∑ v ∈ X (f j), area D v) :
    (k : ℝ) * ((n : ℝ) - 1) + (if 1 ≤ k then (1 : ℝ) else 0) +
      (∑ j ∈ Finset.Icc 2 k, Real.sqrt n * Real.sqrt (j - 1 : ℕ)) +
      (∑ c ∈ C, ((X c ∩ K).card : ℝ)) *
        ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) -
      ((k - 1 : ℕ) : ℝ) * ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) ≤
      ∑ c ∈ C, ∑ v ∈ X c, Real.sqrt (area D v) := by
  let cSlope : ℝ := (Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)
  have hsurj' : ∀ c ∈ C, ∃ j, ∃ (_ : j ∈ Finset.Icc 1 k), f j = c := fun c hc ↦
    let ⟨j, hj, hfc⟩ := hf_surj c hc; ⟨j, hj, hfc⟩
  have hC_eq_m : ∑ c ∈ C, ((X c ∩ K).card : ℝ) =
      ∑ j ∈ Finset.Icc 1 k, ((X (f j) ∩ K).card : ℝ) :=
    (Finset.sum_bij (fun j _ ↦ f j) hf_mem hf_inj hsurj' (fun _ _ ↦ rfl)).symm
  have hC_eq_s : ∑ c ∈ C, ∑ v ∈ X c, Real.sqrt (area D v) =
      ∑ j ∈ Finset.Icc 1 k, ∑ v ∈ X (f j), Real.sqrt (area D v) :=
    (Finset.sum_bij (fun j _ ↦ f j) hf_mem hf_inj hsurj' (fun _ _ ↦ rfl)).symm
  rw [hC_eq_m, hC_eq_s]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
    rw [hsplit, Finset.sum_insert h1_not, Finset.sum_insert h1_not]
    have houter : (n : ℝ) + ((X (f 1) ∩ K).card : ℝ) * cSlope ≤
        ∑ v ∈ X (f 1), Real.sqrt (area D v) := by
      rw [hX (f 1), hK]
      exact col_energy_ge_of_slope _ _ n (card_col_slice n (f 1)) fun v hv ↦
        (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    have hinner : ∀ j ∈ Finset.Icc 2 k,
        ((n : ℝ) - 1) + Real.sqrt n * Real.sqrt (j - 1 : ℕ) +
          (((X (f j) ∩ K).card : ℝ) - 1) * cSlope ≤
          ∑ v ∈ X (f j), Real.sqrt (area D v) := by
      intro j hj; have hj' := Finset.mem_Icc.mp hj
      have hcut_j := hf_cut j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩)
      rw [hX (f j)] at hcut_j
      have h2n : 2 * n ≤ n * j := (Nat.mul_comm 2 n).le.trans (Nat.mul_le_mul_left n hj'.1)
      have hcol := col_energy_ge_inner (hf_ne j (Finset.mem_Icc.mpr ⟨by omega, hj'.2⟩))
        hcut_j h2n
      rw [← hX (f j), ← hK] at hcol
      have hsqrt_le : Real.sqrt n * Real.sqrt (j - 1 : ℕ) ≤
          Real.sqrt ((n * j - n + 1 : ℕ) : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
        apply Real.sqrt_le_sqrt
        have hnj : n ≤ n * j := Nat.le_mul_of_pos_right n (by omega)
        have hfactor : n * j - n = n * (j - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hfactor]; push_cast; linarith
      dsimp only [cSlope]; linarith
    have hsum_inner := Finset.sum_le_sum hinner
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, sub_mul, one_mul] at hsum_inner ⊢
    have hsub2 : k + 1 - 2 = k - 1 := by omega
    rw [hsub2] at hsum_inner
    have hk1 : 1 ≤ k := hkpos
    simp only [hk1, ↓reduceIte]
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hkpos, Nat.cast_one]
    rw [hk_cast] at hsum_inner ⊢
    have hmul_sum :
        ∑ x ∈ Finset.Icc 2 k, ((X (f x) ∩ K).card : ℝ) * cSlope =
          (∑ x ∈ Finset.Icc 2 k, ((X (f x) ∩ K).card : ℝ)) * cSlope :=
      (Finset.sum_mul _ _ _).symm
    rw [hmul_sum] at hsum_inner
    dsimp only [cSlope] at houter hsum_inner ⊢; linarith

private lemma cSlope_ge_of_bound {n : ℕ} {m_val s_lo inv_hi : ℝ}
    (hm : m_val ≤ (n : ℝ) + 1) (hs_lo : s_lo ^ 2 ≤ m_val) (hs0 : 0 ≤ s_lo)
    (hinv : 1 ≤ inv_hi * (s_lo + 1.4142)) :
    (0.4142 : ℝ) - inv_hi ≤ (Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2) := by
  have hs2_lo : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsnp1_lo : s_lo ≤ Real.sqrt (n + 1) :=
    Real.le_sqrt_of_sq_le (hs_lo.trans (by exact_mod_cast hm))
  have hden_pos : (0 : ℝ) < Real.sqrt (n + 1) + Real.sqrt 2 := by positivity
  have hinv_le : 1 / (Real.sqrt (n + 1) + Real.sqrt 2) ≤ inv_hi := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  linarith

private lemma sum_sqrt_Icc_shift (n a : ℕ) :
    ∑ j ∈ Finset.Icc 2 a, Real.sqrt n * Real.sqrt (j - 1 : ℕ) =
      Real.sqrt n * ∑ i ∈ Finset.Icc 1 (a - 1), Real.sqrt i := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Icc] at hj ⊢; omega
  · rw [Finset.mem_Icc] at hj₁ hj₂; omega
  · rw [Finset.mem_Icc] at hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma theorem_3_left_bound {n : ℕ} (hn : 0 < n) {r : Fin n × Fin n}
    {D : Digraph (Fin n × Fin n)} (hD : IsChannelNetwork (kingGridGraph n n) r D)
    (X : Fin n → Finset (Fin n × Fin n)) (K : Finset (Fin n × Fin n))
    (hX : ∀ c, X c = Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c)
    (hK : K = ((Finset.univ : Finset (Fin n × Fin n)).erase r).filter fun v ↦ 2 ≤ area D v) :
    (r.1.val : ℝ) * ((n : ℝ) - 1) + (if 1 ≤ r.1.val then (1 : ℝ) else 0) +
      (∑ j ∈ Finset.Icc 2 r.1.val, Real.sqrt n * Real.sqrt (j - 1 : ℕ)) +
      (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r.1), ((X c ∩ K).card : ℝ)) *
        ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) -
      ((r.1.val - 1 : ℕ) : ℝ) * ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) ≤
      ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r.1), ∑ v ∈ X c, Real.sqrt (area D v) := by
  let a : ℕ := r.1.val
  have ha_lt : a < n := r.1.isLt
  let fL : ℕ → Fin n := fun j ↦ ⟨(j - 1) % n, Nat.mod_lt _ hn⟩
  have hfL : ∀ {j : ℕ}, 1 ≤ j → j ≤ a → (fL j).val = j - 1 := fun hj1 hja ↦
    Nat.mod_eq_of_lt (by omega)
  refine sum_col_side_bound X K hX hK _ a fL
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun c hc ↦ ?_) (fun j hj heq ↦ ?_)
    (fun j hj ↦ ?_)
  · rw [Finset.mem_Icc] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def, hfL hj.1 hj.2]; omega⟩
  · rw [Finset.mem_Icc] at hj₁ hj₂
    have hv := congrArg Fin.val heq; rw [hfL hj₁.1 hj₁.2, hfL hj₂.1 hj₂.2] at hv; omega
  · rw [Finset.mem_filter] at hc
    refine ⟨c.val + 1, Finset.mem_Icc.mpr ⟨by omega, hc.2⟩, Fin.ext ?_⟩
    rw [hfL (by omega) hc.2]; omega
  · rw [Finset.mem_Icc] at hj
    have hv := congrArg Fin.val heq; rw [hfL hj.1 hj.2] at hv; omega
  · rw [Finset.mem_Icc] at hj
    have hne : fL j ≠ r.1 := fun heq ↦ by
      have hv := congrArg Fin.val heq; rw [hfL hj.1 hj.2] at hv; omega
    have hcut := col_cut_sum_area_ge hD hne
    have hnotlt : ¬ (r.1 < fL j) := by rw [Fin.lt_def, hfL hj.1 hj.2]; omega
    simp only [hnotlt, ↓reduceIte] at hcut
    have hj_eq : (fL j).val + 1 = j := by rw [hfL hj.1 hj.2]; omega
    rw [hX (fL j)]; rwa [hj_eq] at hcut

private lemma theorem_3_right_bound {n : ℕ} (hn : 0 < n) {r : Fin n × Fin n}
    {D : Digraph (Fin n × Fin n)} (hD : IsChannelNetwork (kingGridGraph n n) r D)
    (X : Fin n → Finset (Fin n × Fin n)) (K : Finset (Fin n × Fin n))
    (hX : ∀ c, X c = Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c)
    (hK : K = ((Finset.univ : Finset (Fin n × Fin n)).erase r).filter fun v ↦ 2 ≤ area D v) :
    ((n - 1 - r.1.val : ℕ) : ℝ) * ((n : ℝ) - 1) +
      (if 1 ≤ n - 1 - r.1.val then (1 : ℝ) else 0) +
      (∑ j ∈ Finset.Icc 2 (n - 1 - r.1.val), Real.sqrt n * Real.sqrt (j - 1 : ℕ)) +
      (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ r.1 < c), ((X c ∩ K).card : ℝ)) *
        ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) -
      (((n - 1 - r.1.val) - 1 : ℕ) : ℝ) *
        ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) ≤
      ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ r.1 < c), ∑ v ∈ X c, Real.sqrt (area D v) := by
  let b : ℕ := n - 1 - r.1.val
  have ha_lt : r.1.val < n := r.1.isLt
  let fR : ℕ → Fin n := fun j ↦ ⟨(n - j) % n, Nat.mod_lt _ hn⟩
  have hfR : ∀ {j : ℕ}, 1 ≤ j → j ≤ b → (fR j).val = n - j := fun hj1 hjb ↦
    Nat.mod_eq_of_lt (by omega)
  refine sum_col_side_bound X K hX hK _ b fR
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun c hc ↦ ?_) (fun j hj heq ↦ ?_)
    (fun j hj ↦ ?_)
  · rw [Finset.mem_Icc] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def, hfR hj.1 hj.2]; omega⟩
  · rw [Finset.mem_Icc] at hj₁ hj₂
    have hv := congrArg Fin.val heq; rw [hfR hj₁.1 hj₁.2, hfR hj₂.1 hj₂.2] at hv; omega
  · rw [Finset.mem_filter] at hc; have hcr : r.1.val < c.val := hc.2; have := c.isLt
    refine ⟨n - c.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Fin.ext ?_⟩
    rw [hfR (by omega) (by omega)]; omega
  · rw [Finset.mem_Icc] at hj
    have hv := congrArg Fin.val heq; rw [hfR hj.1 hj.2] at hv; omega
  · rw [Finset.mem_Icc] at hj
    have hne : fR j ≠ r.1 := fun heq ↦ by
      have hv := congrArg Fin.val heq; rw [hfR hj.1 hj.2] at hv; omega
    have hcut := col_cut_sum_area_ge hD hne
    have hlt : r.1 < fR j := by rw [Fin.lt_def, hfR hj.1 hj.2]; omega
    simp only [hlt, ↓reduceIte] at hcut
    have hj_eq : n - (fR j).val = j := by rw [hfR hj.1 hj.2]; omega
    rw [hX (fR j)]; rwa [hj_eq] at hcut

private lemma theorem_3_sqrt_comb {n a b : ℕ} (hn3 : 3 ≤ n) (hnab : n - 3 ≤ (a - 1) + (b - 1)) :
    (Real.sqrt 2 / 3) * ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 3)) ≤
      (∑ j ∈ Finset.Icc 2 a, Real.sqrt n * Real.sqrt (j - 1 : ℕ)) +
        (∑ j ∈ Finset.Icc 2 b, Real.sqrt n * Real.sqrt (j - 1 : ℕ)) := by
  rw [sum_sqrt_Icc_shift, sum_sqrt_Icc_shift, ← mul_add]
  have h1 : (2 / 3 : ℝ) * (((a - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) + ((b - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
      (∑ i ∈ Finset.Icc 1 (a - 1), Real.sqrt i) + (∑ i ∈ Finset.Icc 1 (b - 1), Real.sqrt i) := by
    linarith [sum_sqrt_Icc_ge (a - 1), sum_sqrt_Icc_ge (b - 1)]
  have h2 := two_mul_half_pow_three_halves (Nat.cast_nonneg (a - 1)) (Nat.cast_nonneg (b - 1))
  have hn3_nonneg : 0 ≤ (n : ℝ) - 3 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have h3_base : ((n : ℝ) - 3) / 2 ≤ (((a - 1 : ℕ) : ℝ) + ((b - 1 : ℕ) : ℝ)) / 2 := by
    have hrnat : ((n - 3 : ℕ) : ℝ) ≤ (((a - 1) + (b - 1) : ℕ) : ℝ) := by exact_mod_cast hnab
    push_cast [Nat.cast_sub hn3] at hrnat; linarith
  have h3 := Real.rpow_le_rpow (by linarith) h3_base (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hid_sqrt :
      (Real.sqrt 2 / 3) * ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 3)) =
        Real.sqrt n * ((2 / 3 : ℝ) * (2 * (((n : ℝ) - 3) / 2) ^ (3 / 2 : ℝ))) := by
    have hrpow_half : (((n : ℝ) - 3) / 2) ^ (3 / 2 : ℝ) =
        (((n : ℝ) - 3) / 2) * (Real.sqrt ((n : ℝ) - 3) / Real.sqrt 2) := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.rpow_add_one' (by linarith) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_div hn3_nonneg]
      ring
    rw [hrpow_half, Real.sqrt_mul (Nat.cast_nonneg n)]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    calc Real.sqrt 2 ^ 2 * ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) - 3)
        = 2 * ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) - 3) := by rw [hs2]
      _ = ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) - 3) * 2 := by ring
  rw [hid_sqrt]
  exact mul_le_mul_of_nonneg_left (h1.trans' (by linarith)) (Real.sqrt_nonneg n)

private lemma theorem_3_energy_split {n : ℕ} (r : Fin n × Fin n) (D : Digraph (Fin n × Fin n))
    (X : Fin n → Finset (Fin n × Fin n))
    (hX : ∀ c, X c = Finset.univ.filter fun u : Fin n × Fin n ↦ u.1 = c)
    (hX_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint X) :
    unitEnergy (1 / 2) D r =
      (∑ v ∈ (X r.1).erase r, Real.sqrt (area D v)) +
      (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c < r.1), ∑ v ∈ X c, Real.sqrt (area D v)) +
      (∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ r.1 < c), ∑ v ∈ X c, Real.sqrt (area D v)) := by
  classical
  let L : Finset (Fin n) := Finset.univ.filter fun c ↦ c < r.1
  let R : Finset (Fin n) := Finset.univ.filter fun c ↦ r.1 < c
  have hLR_disj : Disjoint L R := by
    rw [Finset.disjoint_left]; intro c hcL hcR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, R] at hcL hcR
    exact lt_asymm hcL hcR
  have hr_not_LR : r.1 ∉ L ∪ R := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L, R]
    exact fun h ↦ h.elim (lt_irrefl _) (lt_irrefl _)
  have herase : @Finset.erase (Fin n × Fin n) (Classical.decEq _) Finset.univ r =
      (X r.1).erase r ∪ ((L ∪ R).biUnion X) := by
    ext v; simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_filter, hX, L, R]
    constructor
    · intro hv; rcases lt_trichotomy v.1 r.1 with hlt | heq | hgt
      · exact .inr ⟨v.1, .inl ⟨trivial, hlt⟩, trivial, rfl⟩
      · exact .inl ⟨hv, trivial, heq⟩
      · exact .inr ⟨v.1, .inr ⟨trivial, hgt⟩, trivial, rfl⟩
    · rintro (⟨hv, _⟩ | ⟨c, ⟨_, hc⟩ | ⟨_, hc⟩, _, hvc⟩)
      · exact hv
      · intro hvr; subst hvr; rw [hvc] at hc; exact lt_irrefl _ hc
      · intro hvr; subst hvr; rw [hvc] at hc; exact lt_irrefl _ hc
  have hdisj_r : Disjoint ((X r.1).erase r) ((L ∪ R).biUnion X) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rw [Finset.mem_erase, hX, Finset.mem_filter] at hv1
    rw [Finset.mem_biUnion] at hv2; obtain ⟨c, hc, hvc⟩ := hv2
    rw [hX, Finset.mem_filter] at hvc; rw [hv1.2.2] at hvc; rw [← hvc.2] at hc; exact hr_not_LR hc
  rw [unitEnergy_def]
  have hcongr :
      ∑ x ∈ @Finset.erase (Fin n × Fin n) (Classical.decEq _) Finset.univ r,
        (area D x : ℝ) ^ (1 / 2 : ℝ) =
      ∑ x ∈ (X r.1).erase r ∪ ((L ∪ R).biUnion X), Real.sqrt (area D x) := by
    rw [herase]; exact Finset.sum_congr rfl fun x _ ↦ (Real.sqrt_eq_rpow _).symm
  rw [hcongr, Finset.sum_union hdisj_r,
    Finset.sum_biUnion (hX_disj.subset (Finset.subset_univ _)), Finset.sum_union hLR_disj,
    add_assoc]

private lemma theorem_3_energy_lb {n : ℕ} (hn7 : 7 ≤ n) {r : Fin n × Fin n}
    {D : Digraph (Fin n × Fin n)} (hD : IsChannelNetwork (kingGridGraph n n) r D) :
    ((n : ℝ) ^ 2 - n + 1) +
      (((n : ℝ) ^ 2 - 9) / 7 - ((n : ℝ) - 2)) *
        ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) +
      (Real.sqrt 2 / 3) * ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 3)) ≤
      unitEnergy (1 / 2) D r := by
  classical
  have hn : 0 < n := by omega
  let X : Fin n → Finset (Fin n × Fin n) := fun c ↦ Finset.univ.filter fun u ↦ u.1 = c
  let K : Finset (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).erase r).filter fun v ↦ 2 ≤ area D v
  let cSlope : ℝ := (Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)
  have hcSlope_nonneg : 0 ≤ cSlope :=
    le_trans (by norm_num) (cSlope_ge_of_bound (by exact_mod_cast (by omega : 8 ≤ n + 1))
      (by norm_num : (2.828 : ℝ) ^ 2 ≤ 8) (by norm_num) (by norm_num : 1 ≤ (0.2358 : ℝ) * _))
  have hX_disj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint X := by
    intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hK_sum : ∑ c : Fin n, (X c ∩ K).card = K.card := by
    have hpart : K = (Finset.univ : Finset (Fin n)).biUnion fun c ↦ X c ∩ K := by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
        Finset.mem_filter, X]
      exact ⟨fun hu ↦ ⟨u.1, rfl, hu⟩, fun ⟨_, _, hu⟩ ↦ hu⟩
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion fun c₁ hc₁ c₂ hc₂ hne ↦
      (hX_disj hc₁ hc₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left]
  let L : Finset (Fin n) := Finset.univ.filter fun c ↦ c < r.1
  let R : Finset (Fin n) := Finset.univ.filter fun c ↦ r.1 < c
  have hLR_disj : Disjoint L R := Finset.disjoint_left.mpr fun c hcL hcR ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, R] at hcL hcR
    exact lt_asymm hcL hcR
  have h_univ_split : (Finset.univ : Finset (Fin n)) = insert r.1 (L ∪ R) := by
    ext c; rcases lt_trichotomy c r.1 with h | h | h <;> simp [L, R, h, ne_of_lt, ne_of_gt]
  have hr_not_LR : r.1 ∉ L ∪ R := fun h ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, L, R] at h
    exact h.elim (lt_irrefl _) (lt_irrefl _)
  have henergy_split := theorem_3_energy_split r D X (fun _ ↦ rfl) hX_disj
  have hr_col_bound :
      ((n : ℝ) - 1) + ((X r.1 ∩ K).card : ℝ) * cSlope ≤
        ∑ v ∈ (X r.1).erase r, Real.sqrt (area D v) := by
    have hr_not_K : r ∉ K := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    let S0 := (X r.1).erase r
    have hS0K : S0 ∩ K = X r.1 ∩ K := by
      ext v; simp only [Finset.mem_inter, Finset.mem_erase, ne_eq, S0]
      exact ⟨fun ⟨⟨_, hvX⟩, hvK⟩ ↦ ⟨hvX, hvK⟩,
        fun ⟨hvX, hvK⟩ ↦ ⟨⟨fun h ↦ hr_not_K (h ▸ hvK), hvX⟩, hvK⟩⟩
    have hS0_card : S0.card = n - 1 := by
      have hr_mem : r ∈ X r.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      dsimp only [S0]; rw [Finset.card_erase_of_mem hr_mem, card_col_slice]
    have h := col_energy_ge_of_slope S0 K (n - 1) hS0_card fun v hv ↦
      (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
    rw [hS0K, Nat.cast_sub hn, Nat.cast_one] at h; exact h
  let a : ℕ := r.1.val; let b : ℕ := n - 1 - r.1.val
  have ha_lt : a < n := r.1.isLt
  have hab_sum : a + b = n - 1 := by omega
  have hL_bound := theorem_3_left_bound hn hD X K (fun _ ↦ rfl) rfl
  have hR_bound := theorem_3_right_bound hn hD X K (fun _ ↦ rfl) rfl
  have hm_tot : ((X r.1 ∩ K).card : ℝ) +
      (∑ c ∈ L, ((X c ∩ K).card : ℝ)) + (∑ c ∈ R, ((X c ∩ K).card : ℝ)) = K.card := by
    have htot : (∑ c : Fin n, ((X c ∩ K).card : ℝ)) = K.card := by exact_mod_cast hK_sum
    rw [← htot, h_univ_split, Finset.sum_insert hr_not_LR, Finset.sum_union hLR_disj]; ring
  have hK_ge : ((n : ℝ) ^ 2 - 9) / 7 ≤ K.card := by
    have hk_r : ((n ^ 2 - 1 : ℕ) : ℝ) ≤ ((8 + 7 * K.card : ℕ) : ℝ) := by
      exact_mod_cast card_nonLeaves_ge hD
    push_cast [Nat.cast_sub (Nat.one_le_pow 2 n hn)] at hk_r; linarith
  have hone_extra : (1 : ℝ) ≤ (if 1 ≤ a then (1 : ℝ) else 0) + (if 1 ≤ b then 1 else 0) := by
    by_cases ha0 : 1 ≤ a
    · simp only [ha0, ↓reduceIte]; split_ifs <;> norm_num
    · have hb1 : 1 ≤ b := by omega
      simp only [ha0, ↓reduceIte, hb1]; norm_num
  have hsqrt_comb := theorem_3_sqrt_comb (n := n) (a := a) (b := b) (by omega) (by omega)
  have hconst_tot :
      (n : ℝ) ^ 2 - n + 1 ≤
        ((n : ℝ) - 1) + ((a : ℝ) * ((n : ℝ) - 1) + (if 1 ≤ a then (1 : ℝ) else 0)) +
          ((b : ℝ) * ((n : ℝ) - 1) + (if 1 ≤ b then (1 : ℝ) else 0)) := by
    have hab_r : (a : ℝ) + (b : ℝ) = (n : ℝ) - 1 := by
      have h : ((a + b : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hab_sum
      push_cast [Nat.cast_sub hn] at h; exact h
    nlinarith
  have hK_slope : (((n : ℝ) ^ 2 - 9) / 7 - ((n : ℝ) - 2)) * cSlope ≤
      ((K.card : ℝ) - ((a - 1 : ℕ) : ℝ) - ((b - 1 : ℕ) : ℝ)) * cSlope := by
    apply mul_le_mul_of_nonneg_right _ hcSlope_nonneg
    have hrnat : (((a - 1) + (b - 1) : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (a - 1) + (b - 1) ≤ n - 2)
    push_cast [Nat.cast_sub (by omega : 2 ≤ n)] at hrnat; linarith
  have hslope_eq : ((X r.1 ∩ K).card : ℝ) * cSlope +
      (∑ c ∈ L, ((X c ∩ K).card : ℝ)) * cSlope +
      (∑ c ∈ R, ((X c ∩ K).card : ℝ)) * cSlope -
      ((a - 1 : ℕ) : ℝ) * cSlope - ((b - 1 : ℕ) : ℝ) * cSlope =
      ((K.card : ℝ) - ((a - 1 : ℕ) : ℝ) - ((b - 1 : ℕ) : ℝ)) * cSlope := by rw [← hm_tot]; ring
  change ((n : ℝ) ^ 2 - n + 1) + (((n : ℝ) ^ 2 - 9) / 7 - ((n : ℝ) - 2)) * cSlope +
    (Real.sqrt 2 / 3) * ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 3)) ≤
    unitEnergy (1 / 2) D r
  rw [henergy_split]
  linarith [hconst_tot, hr_col_bound, hL_bound, hR_bound, hslope_eq, hK_slope, hsqrt_comb]

private lemma theorem_3_quad_combine {n : ℕ} (hn7 : 7 ≤ n) {c_lo shift : ℝ}
    (hc_lo : c_lo ≤ (Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2))
    (hprod_lo : (n : ℝ) - shift ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) - 3)))
    (hprod_nonneg : 0 ≤ (n : ℝ) - shift)
    (hpoly : (3 / 2 : ℝ) * (n : ℝ) ^ 2 - (7 / 2 : ℝ) * n + 1 ≤
      ((n : ℝ) ^ 2 - n + 1) + (((n : ℝ) ^ 2 - 9) / 7 - ((n : ℝ) - 2)) * c_lo +
        ((1.4142 : ℝ) / 3) * ((n : ℝ) - 3) * ((n : ℝ) - shift)) :
    (3 / 2 : ℝ) * (n : ℝ) ^ 2 - (7 / 2 : ℝ) * n + 1 ≤
      ((n : ℝ) ^ 2 - n + 1) +
        (((n : ℝ) ^ 2 - 9) / 7 - ((n : ℝ) - 2)) *
          ((Real.sqrt 2 - 1) - 1 / (Real.sqrt (n + 1) + Real.sqrt 2)) +
        (Real.sqrt 2 / 3) * ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 3)) := by
  have hs2_lo : (1.4142 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hn7_r : (7 : ℝ) ≤ n := by exact_mod_cast hn7
  have hn3_nonneg : (0 : ℝ) ≤ (n : ℝ) - 3 := by linarith
  have hmul_c :=
    mul_le_mul_of_nonneg_left hc_lo (by nlinarith : 0 ≤ ((n : ℝ) ^ 2 - 9) / 7 - (n - 2))
  have h1 : (1.4142 : ℝ) / 3 * ((n : ℝ) - 3) ≤ Real.sqrt 2 / 3 * ((n : ℝ) - 3) :=
    mul_le_mul_of_nonneg_right (by linarith) hn3_nonneg
  have h2 := mul_le_mul_of_nonneg_right h1 hprod_nonneg
  have h3 : Real.sqrt 2 / 3 * ((n : ℝ) - 3) * ((n : ℝ) - shift) ≤
      Real.sqrt 2 / 3 * ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) * ((n : ℝ) - 3)) :=
    mul_le_mul_of_nonneg_left hprod_lo (mul_nonneg (by positivity) hn3_nonneg)
  linarith

/-- **Unconditional Square-Root Energy Lower Bound**: for every `0 < n`, every outlet
`r : Fin n × Fin n`, and every channel network `D` on `(kingGridGraph n n, r)`,
`(3 / 2) * n ^ 2 - (7 / 2) * n + 1 ≤ unitEnergy (1 / 2) D r`. -/
theorem theorem_3_half_lower_bound {n : ℕ} (hn : 0 < n) {r : Fin n × Fin n}
    {D : Digraph (Fin n × Fin n)} (hD : IsChannelNetwork (kingGridGraph n n) r D) :
    (3 / 2 : ℝ) * (n : ℝ) ^ 2 - (7 / 2 : ℝ) * n + 1 ≤ unitEnergy (1 / 2) D r := by
  classical
  by_cases hn6 : n ≤ 6
  · have hsum_one : (n : ℝ) ^ 2 - 1 ≤ unitEnergy (1 / 2) D r := by
      rw [unitEnergy_def]
      have herase :
          @Finset.erase (Fin n × Fin n) (Classical.decEq _) Finset.univ r = Finset.univ.erase r :=
        by ext x; simp
      rw [herase]
      have hterm : ∀ x ∈ Finset.univ.erase r, (1 : ℝ) ≤ (area D x : ℝ) ^ (1 / 2 : ℝ) :=
        fun x _ ↦ by
          rw [← Real.sqrt_eq_rpow]
          exact Real.one_le_sqrt.mpr (by exact_mod_cast one_le_area D x)
      have hle := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_sub (Nat.mul_pos hn hn), Nat.cast_mul, Nat.cast_one] at hle
      linarith
    have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn6_r : (n : ℝ) ≤ 6 := by exact_mod_cast hn6
    have hquad : 0 ≤ ((n : ℝ) - 1) * (6 - n) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have hn7 : 7 ≤ n := by omega
    have hlb := theorem_3_energy_lb hn7 hD
    have hn7_r : (7 : ℝ) ≤ n := by exact_mod_cast hn7
    by_cases hn16 : n ≤ 16
    · have hn16_r : (n : ℝ) ≤ 16 := by exact_mod_cast hn16
      have hquad : 0 ≤ ((n : ℝ) - 7) * (16 - n) := mul_nonneg (by linarith) (by linarith)
      have hc := cSlope_ge_of_bound (by exact_mod_cast (by omega : 8 ≤ n + 1))
        (by norm_num : (2.828 : ℝ) ^ 2 ≤ 8) (by norm_num) (by norm_num : 1 ≤ (0.2358 : ℝ) * _)
      have hcomb := theorem_3_quad_combine hn7 (by linarith : (0.178 : ℝ) ≤ _)
        (Real.le_sqrt_of_sq_le (by nlinarith : ((n : ℝ) - 1.75) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 3)))
        (by linarith) (by nlinarith)
      exact hcomb.trans hlb
    · have hn16 : 16 ≤ n := by omega
      have hn16_r : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      have hc := cSlope_ge_of_bound (by exact_mod_cast (by omega : 17 ≤ n + 1))
        (by norm_num : (4.123 : ℝ) ^ 2 ≤ 17) (by norm_num) (by norm_num : 1 ≤ (0.1806 : ℝ) * _)
      have hcomb := theorem_3_quad_combine hn7 (by linarith : (0.233 : ℝ) ≤ _)
        (Real.le_sqrt_of_sq_le (by nlinarith : ((n : ℝ) - 1.6) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 3)))
        (by linarith) (by nlinarith)
      exact hcomb.trans hlb

/-- Proof-step evaluation discrepancy at `γ = 1 / 2`: for every `2 ≤ n`, the sum
`∑ k ∈ Finset.Icc 2 n, (k : ℝ)` equals `((n : ℝ) ^ 2 + n) / 2 - 1` and strictly exceeds
`((n : ℝ) ^ 2 - n) / 2 - 1`; at `n = 2`, the intermediate lower bound evaluates to `-2` whereas
`(3 / 2) * 2 ^ 2 - (7 / 2) * 2 + 1 = 0`. -/
theorem erratum_thm3_proof_line89_counterexample :
    (∀ {n : ℕ}, 2 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, (k : ℝ) = ((n : ℝ) ^ 2 + n) / 2 - 1 ∧
        ((n : ℝ) ^ 2 - n) / 2 - 1 < ∑ k ∈ Finset.Icc 2 n, (k : ℝ)) ∧
      ((2 : ℝ) ^ 2 - 3 * 2 + (2 : ℝ) ^ (2 * (1 / 2 : ℝ) + 1) - (2 : ℝ) ^ (2 * (1 / 2 : ℝ)) -
          ∑ k ∈ Finset.Icc (2 : ℕ) 2, (k : ℝ) ^ (2 * (1 / 2 : ℝ)) = -2 ∧
        (3 / 2 : ℝ) * 2 ^ 2 - (7 / 2 : ℝ) * 2 + 1 = 0 ∧
        (2 : ℝ) ^ 2 - 3 * 2 + (2 : ℝ) ^ (2 * (1 / 2 : ℝ) + 1) - (2 : ℝ) ^ (2 * (1 / 2 : ℝ)) -
          ∑ k ∈ Finset.Icc (2 : ℕ) 2, (k : ℝ) ^ (2 * (1 / 2 : ℝ)) ≠
          (3 / 2 : ℝ) * 2 ^ 2 - (7 / 2 : ℝ) * 2 + 1) := by
  refine ⟨fun {n} hn ↦ ?_, ?_, ?_, ?_⟩
  · have hsum := sum_Icc_two_real_aux (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact ⟨hsum, by linarith⟩
  · norm_num
  · norm_num
  · norm_num

end UnconditionalTheorem3

end Papers.arxiv_1210_7572
