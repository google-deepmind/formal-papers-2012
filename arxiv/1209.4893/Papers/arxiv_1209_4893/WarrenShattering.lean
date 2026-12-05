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
public import Papers.arxiv_1209_4893.Defs

import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
import CslibFrontier.MachineLearning.PACLearning.Halfspaces
import CslibFrontier.MachineLearning.PACLearning.VCDimension
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.Geometry.Euclidean.AffineFlat
import Papers.arxiv_1209_4893.DimensionReduction
import Papers.arxiv_1209_4893.WarrenTheorem

/-!
# VC Dimension and Shattering Dimension Bounds for Projective Clustering

This module derives explicit, unconditional (standard Lean axioms) upper bounds on `rangeVCDim`
and `shatteringDim` for all shape fitting families studied in Varadarajan–Xiao (`arXiv:1209.4893`):

1. **`k`-fold union bounds (`card_le_of_setShatters_kFoldUnion`,
   `ncard_ranges_le_of_kFoldUnion`)**: using
   `CslibFrontier.MachineLearning.PACLearning.GrowthFunction` (`growthFunction_le_exp_mul_pow`
   and `growthFunction_le_add_one_pow`), if a base class $C_1$ has VC dimension at most $D$, then
   its $k$-fold union has VC dimension at most $4 k D \ln(4 k)$ and shattering dimension at most
   $2 k D$.
2. **`k`-median / `k`-means (`j = 0`)**: using
   `CslibFrontier.MachineLearning.PACLearning.Halfspaces`
   (`card_le_finrank_of_setShatters_positivityClass`), a single center has weighted-range VC
   dimension at most $d + 3$ (`rangeVCDim_singleCenter_le`), and $k$ centers have VC dimension at
   most $4 k (d + 3) \ln(4 k)$ (`rangeVCDim_kMedian_le`) and shattering dimension at most
   $2 k (d + 3)$ (`shatteringDim_kMedian_le`).
3. **Single $j$-flat (`k = 1`) and $(j, k)$-projective clustering**: parameterizing a $j$-flat by
   an orthonormal frame, base point, and projection scalars reduces weighted ranges to quadratic
   polynomials in $N = (j + 1) d + j + 1$ variables. Applying `card_le_of_shatters_quadratic_poly`
   (Warren's theorem from `WarrenTheorem.lean`) yields:
   - `rangeVCDim_singleFlat_le`: $\mathrm{vcDim}(P) \le 20 ((j + 1) d + j + 1) + 1 = O((j+1)(d+1))$
     (with **no** $\log j$ factor, needed for Theorem 11),
   - `rangeVCDim_projectiveClustering_le`: $O(k (j + 1) (d + 1) \log(4 k))$,
   - `shatteringDim_projectiveClustering_le`: $\le 2 k (20 ((j + 1) d + j + 1) + 1) = O(k j d)$.
-/

namespace Papers.arxiv_1209_4893

public section

open Cslib.MachineLearning.PACLearning
open scoped InnerProductSpace MvPolynomial

/-! ### General Non-Strict Linear & $k$-Fold Union Bounds -/

section UnionAndLinear

/-- Non-strict version of `card_le_finrank_of_setShatters_positivityClass`: if `V` contains a
vector `v₁` with `Φ v₁ x = 1` for all `x`, then shattering via `0 ≤ Φ v x` implies
`W.card ≤ Module.finrank ℝ V`. -/
private lemma card_le_finrank_of_setShatters_nonnegClass {V α : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Φ : V →ₗ[ℝ] α → ℝ) (v₁ : V) (hv₁ : ∀ x : α, Φ v₁ x = 1)
    {C : ConceptClass α Bool}
    (hC : ∀ c ∈ C, ∃ v : V, ∀ x : α, c x = decide (0 ≤ Φ v x))
    {W : Finset α} (hW : SetShatters C ↑W) :
    W.card ≤ Module.finrank ℝ V := by
  classical
  have hshat_pos : SetShatters (positivityClass Φ) ↑W := by
    intro T hTW
    obtain ⟨c, hcC, hc_eq⟩ := hW T hTW
    obtain ⟨v, hv⟩ := hC c hcC
    let negs := W.filter fun x ↦ Φ v x < 0
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ W, Φ v x < 0 → δ < -Φ v x := by
      by_cases hne : negs.Nonempty
      · let mv := negs.inf' hne fun x ↦ -Φ v x
        have hmv_pos : 0 < mv := (Finset.lt_inf'_iff hne).mpr fun x hx ↦
          neg_pos.mpr (Finset.mem_filter.mp hx).2
        refine ⟨mv / 2, by positivity, fun x hx hlt ↦ ?_⟩
        have hle : mv ≤ -Φ v x :=
          Finset.inf'_le (f := fun y : α ↦ -Φ v y) (Finset.mem_filter.mpr ⟨hx, hlt⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun x hx hlt ↦ ?_⟩
        exact False.elim (hne ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩)
    let v' : V := v + δ • v₁
    refine ⟨fun x ↦ decide (0 < Φ v' x), mem_positivityClass.mpr ⟨v', rfl⟩, ?_⟩
    rw [← hc_eq]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
      decide_eq_true_eq]
    refine and_congr_left fun hxW ↦ ?_
    have hΦv' : Φ v' x = Φ v x + δ := by
      simp [v', map_add, map_smul, hv₁ x]
    rw [hv x, decide_eq_true_eq, hΦv']
    constructor
    · intro hpos
      by_contra hlt
      push Not at hlt
      linarith [hδ_lt x hxW hlt]
    · intro hnn; linarith
  exact card_le_finrank_of_setShatters_positivityClass Φ hshat_pos

/-- Restriction cardinality of a $k$-fold union class is bounded by `(growthFunction C₁ m)^k`. -/
private lemma ncard_restriction_kFoldUnion_le {α : Type*}
    {C₁ Ck : ConceptClass α Bool} {k m : ℕ}
    (hCk : ∀ c ∈ Ck, ∃ f : Fin k → α → Bool,
      (∀ i, f i ∈ C₁) ∧ ∀ x, c x = decide (∃ i, f i x = true))
    (x : Fin m → α) :
    (restriction Ck x).ncard ≤ (growthFunction C₁ m) ^ k := by
  classical
  let R₁ : Finset (Fin m → Bool) := (restriction C₁ x).toFinset
  let Rk : Finset (Fin m → Bool) := (restriction Ck x).toFinset
  have hR₁_card : R₁.card = (restriction C₁ x).ncard := by
    rw [← Set.ncard_coe_finset R₁]; congr 1; ext v; simp [R₁]
  have hRk_card : Rk.card = (restriction Ck x).ncard := by
    rw [← Set.ncard_coe_finset Rk]; congr 1; ext v; simp [Rk]
  let combine : (Fin k → Fin m → Bool) → (Fin m → Bool) :=
    fun g t ↦ decide (∃ i : Fin k, g i t = true)
  let tupSet : Finset (Fin k → Fin m → Bool) := Fintype.piFinset fun _ : Fin k ↦ R₁
  have hsub : Rk ⊆ tupSet.image combine := by
    intro v hv
    rcases mem_restriction.mp (Set.mem_toFinset.mp hv) with ⟨c, hcCk, hcv⟩
    rcases hCk c hcCk with ⟨f, hfC₁, hcf⟩
    refine Finset.mem_image.mpr ⟨fun i t ↦ f i (x t), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact Set.mem_toFinset.mpr (mem_restriction.mpr ⟨f i, hfC₁ i, fun _ ↦ rfl⟩)
    · ext t
      rw [← hcv t, hcf (x t)]
  calc (restriction Ck x).ncard = Rk.card := hRk_card.symm
    _ ≤ (tupSet.image combine).card := Finset.card_le_card hsub
    _ ≤ tupSet.card := Finset.card_image_le
    _ = R₁.card ^ k := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (restriction C₁ x).ncard ^ k := by rw [hR₁_card]
    _ ≤ (growthFunction C₁ m) ^ k :=
        Nat.pow_le_pow_left (ncard_restriction_le_growthFunction C₁ x) k

/-- **$k$-Fold Union VC-Dimension Bound**: if $C_1$ shatters no finite set of size $> D$, then any
class $C_k$ of $k$-fold unions ($k \ge 1$) of concepts in $C_1$ shatters no finite set of size
$> 4 k D \ln(4 k)$. -/
theorem card_le_of_setShatters_kFoldUnion {α : Type*}
    {C₁ Ck : ConceptClass α Bool} {D k : ℕ} (hk : 1 ≤ k)
    (hC₁ : ∀ W : Finset α, SetShatters C₁ ↑W → W.card ≤ D)
    (hCk : ∀ c ∈ Ck, ∃ f : Fin k → α → Bool,
      (∀ i, f i ∈ C₁) ∧ ∀ x, c x = decide (∃ i, f i x = true))
    {W : Finset α} (hW : SetShatters Ck ↑W) :
    (W.card : ℝ) ≤ 4 * (k : ℝ) * (D : ℝ) * Real.log (4 * (k : ℝ)) := by
  classical
  have h4k_ge4 : (4 : ℝ) ≤ 4 * (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlog4k_nn : 0 ≤ Real.log (4 * (k : ℝ)) := Real.log_nonneg (by linarith)
  by_cases hW0 : W.card = 0
  · rw [hW0, Nat.cast_zero]; positivity
  · have h2pow : 2 ^ W.card ≤ (growthFunction C₁ W.card) ^ k := by
      have heq := growthFunction_eq_two_pow_of_setShatters hW
      have hle : growthFunction Ck W.card ≤ (growthFunction C₁ W.card) ^ k :=
        growthFunction_le fun x ↦ ncard_restriction_kFoldUnion_le hCk x
      omega
    have hreal : (2 : ℝ) ^ W.card ≤ ((growthFunction C₁ W.card : ℝ)) ^ k := by exact_mod_cast h2pow
    have hgf := growthFunction_le_exp_mul_pow (T := 4 * (k : ℝ)) hC₁ W.card (by linarith)
    have hcomb : (2 : ℝ) ^ W.card ≤
        Real.exp ((W.card : ℝ) / 4) * (4 * (k : ℝ)) ^ (k * D) := by
      calc (2 : ℝ) ^ W.card
          ≤ ((growthFunction C₁ W.card : ℝ)) ^ k := hreal
        _ ≤ (Real.exp ((W.card : ℝ) / (4 * (k : ℝ))) * (4 * (k : ℝ)) ^ D) ^ k :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hgf k
        _ = (Real.exp ((W.card : ℝ) / (4 * (k : ℝ)))) ^ k * ((4 * (k : ℝ)) ^ D) ^ k :=
            mul_pow _ _ k
        _ = Real.exp ((W.card : ℝ) / 4) * (4 * (k : ℝ)) ^ (k * D) := by
            rw [← Real.exp_nat_mul, ← pow_mul, mul_comm D k]
            congr 2
            have hk_ne : (k : ℝ) ≠ 0 := by positivity
            field_simp [hk_ne]
    have hlog := Real.log_le_log (by positivity) hcomb
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2) ≤ 2 := by
        have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have := Real.log_le_log (Real.exp_pos (1 / 2)) hexp
      rwa [Real.log_exp] at this
    have h1 : (W.card : ℝ) * (1 / 2) ≤ (W.card : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    have hcast : ((k * D : ℕ) : ℝ) = (k : ℝ) * (D : ℝ) := by push_cast; ring
    rw [hcast] at hlog
    linarith

/-- **$k$-Fold Union Shattering Bound**: if $C_1$ has VC dimension at most $D$, then for any
$A$ with $|A| \ge 2$, a $k$-fold union class $C_k$ induces at most $|A|^{2 k D}$ subsets of $A$. -/
theorem ncard_ranges_le_of_kFoldUnion {α : Type*}
    {C₁ Ck : ConceptClass α Bool} {D k : ℕ}
    (hC₁ : ∀ W : Finset α, SetShatters C₁ ↑W → W.card ≤ D)
    (hCk : ∀ c ∈ Ck, ∃ f : Fin k → α → Bool,
      (∀ i, f i ∈ C₁) ∧ ∀ x, c x = decide (∃ i, f i x = true))
    (A : Finset α) (hA : 2 ≤ A.card) :
    Set.ncard {S : Finset α | ∃ c ∈ Ck, S = A.filter fun x ↦ c x = true} ≤
      A.card ^ (2 * k * D) := by
  classical
  let eA : Fin A.card ≃ A :=
    (finCongr (Fintype.card_coe A)).symm.trans (Fintype.equivFin A).symm
  let x : Fin A.card → α := fun i ↦ (eA i).1
  let Rk : Finset (Fin A.card → Bool) := (restriction Ck x).toFinset
  have hfin : {S : Finset α | ∃ c ∈ Ck, S = A.filter fun a ↦ c a = true}.Finite :=
    (Finset.finite_toSet A.powerset).subset fun S ⟨_, _, hS⟩ ↦
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hS ▸ Finset.filter_subset _ A))
  let ranges : Finset (Finset α) := hfin.toFinset
  have hncard_ranges :
      Set.ncard {S : Finset α | ∃ c ∈ Ck, S = A.filter fun a ↦ c a = true} = ranges.card := by
    rw [← Set.ncard_coe_finset ranges]
    congr 1; ext S; simp [ranges]
  have hRk_card : Rk.card = (restriction Ck x).ncard := by
    rw [← Set.ncard_coe_finset Rk]; congr 1; ext v; simp [Rk]
  let toSub : (Fin A.card → Bool) → Finset α :=
    fun v ↦ (Finset.univ.filter fun i : Fin A.card ↦ v i = true).image x
  have hsub : ranges ⊆ Rk.image toSub := by
    intro S hS
    rcases hfin.mem_toFinset.mp hS with ⟨c, hcCk, rfl⟩
    refine Finset.mem_image.mpr ⟨fun i ↦ c (x i),
      Set.mem_toFinset.mpr (mem_restriction.mpr ⟨c, hcCk, fun _ ↦ rfl⟩), ?_⟩
    ext a
    simp only [toSub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hci, rfl⟩; exact ⟨(eA i).2, hci⟩
    · rintro ⟨haA, hca⟩
      refine ⟨eA.symm ⟨a, haA⟩, ?_, ?_⟩
      · simpa [x] using hca
      · simp [x]
  have hcard_le : ranges.card ≤ (growthFunction C₁ A.card) ^ k :=
    (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (hRk_card ▸ ncard_restriction_kFoldUnion_le hCk x))
  have hgf : growthFunction C₁ A.card ≤ (A.card + 1) ^ D :=
    growthFunction_le_add_one_pow hC₁ A.card
  have hsq : A.card + 1 ≤ A.card ^ 2 := by nlinarith
  rw [hncard_ranges]
  calc ranges.card ≤ (growthFunction C₁ A.card) ^ k := hcard_le
    _ ≤ ((A.card + 1) ^ D) ^ k := Nat.pow_le_pow_left hgf k
    _ = (A.card + 1) ^ (D * k) := (pow_mul _ D k).symm
    _ ≤ (A.card ^ 2) ^ (D * k) := Nat.pow_le_pow_left hsq _
    _ = A.card ^ (2 * k * D) := by rw [← pow_mul]; congr 1; ring

/-- Reduction of `(j, k)`-projective clustering ranges to `k`-fold unions of single `j`-flat
ranges. -/
private lemma projectiveClustering_rangeConceptClass_kFoldUnion {d j k : ℕ} (hk : 1 ≤ k)
    {z : ℝ} (hz : 0 < z) (P : Finset (EuclideanSpace ℝ (Fin d)))
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∀ c ∈ (projectiveClusteringProblem d j k hk z hz).rangeConceptClass P w,
      ∃ f : Fin k → P → Bool,
        (∀ i, f i ∈ (projectiveClusteringProblem d j 1 le_rfl z hz).rangeConceptClass P w) ∧
        ∀ p : P, c p = decide (∃ i : Fin k, f i p = true) := by
  classical
  intro c hc
  set probK := projectiveClusteringProblem d j k hk z hz
  set prob1 := projectiveClusteringProblem d j 1 le_rfl z hz
  rcases (probK.mem_rangeConceptClass_iff).mp hc with ⟨F, hF, r, hr, hcr⟩
  rw [projectiveClusteringProblem_shapes] at hF
  rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
  let f : Fin k → P → Bool := fun i p ↦
    decide (w p.1 * prob1.pointShapeDist p.1 (⋃ _ : Fin 1, (H i : Set _)) ≤ r)
  refine ⟨f, fun i ↦ ?_, fun p ↦ ?_⟩
  · rw [prob1.mem_rangeConceptClass_iff]
    refine ⟨⋃ _ : Fin 1, (H i : Set _), ?_, r, hr, fun p ↦ by simp [f]⟩
    rw [projectiveClusteringProblem_shapes]
    exact mem_projectiveShapes_iff.mpr ⟨fun _ ↦ H i, fun _ ↦ hH i, rfl⟩
  · have hne_k : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
    have hdistK : probK.pointShapeDist p.1 (⋃ i : Fin k, (H i : Set _)) =
        Finset.univ.inf' hne_k fun i : Fin k ↦ (Metric.infDist p.1 (H i : Set _)) ^ z :=
      pointShapeDist_projectiveShapes_eq_inf' hk hz p.1 H hH
    have hdist1 : ∀ i : Fin k,
        prob1.pointShapeDist p.1 (⋃ _ : Fin 1, (H i : Set _)) =
          (Metric.infDist p.1 (H i : Set _)) ^ z := fun i ↦ by
      have hmem1 : (⋃ _ : Fin 1, (H i : Set _)) ∈ projectiveShapes d j 1 :=
        mem_projectiveShapes_iff.mpr ⟨fun _ ↦ H i, fun _ ↦ hH i, rfl⟩
      rw [pointShapeDist_projectiveClustering_eq le_rfl hz p.1 hmem1]
      congr 2
      ext x; simp
    have hiff : c p = true ↔ ∃ i : Fin k, f i p = true := by
      rw [hcr p, hdistK]
      simp only [f, hdist1, decide_eq_true_eq]
      rcases eq_or_lt_of_le (hw p.1 p.2) with hw0 | hwpos
      · rw [← hw0]
        simp only [zero_mul]
        exact ⟨fun h ↦ ⟨⟨0, hk⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
      · rw [← le_div_iff₀' hwpos, Finset.inf'_le_iff]
        simp only [Finset.mem_univ, true_and, le_div_iff₀' hwpos]
    cases hc_val : c p
    · symm; rw [decide_eq_false_iff_not]; intro hex
      exact Bool.false_ne_true (hc_val ▸ hiff.mpr hex)
    · symm; rw [decide_eq_true_eq]; exact hiff.mp hc_val

/-- Points with weight `0` can never belong to a set shattered by `rangeConceptClass`. -/
private lemma weight_pos_of_mem_shattered {d : ℕ} (prob : ShapeFittingProblem d)
    {P : Finset (EuclideanSpace ℝ (Fin d))} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {W : Finset P}
    (hW : SetShatters (prob.rangeConceptClass P w) ↑W) {p : P} (hpW : p ∈ W) :
    0 < w p.1 := by
  refine lt_of_le_of_ne (hw p.1 p.2) ?_
  intro h0
  obtain ⟨c, hc_mem, hc_eq⟩ := hW ∅ (Set.empty_subset _)
  rcases (prob.mem_rangeConceptClass_iff).mp hc_mem with ⟨F, _, r, hr, hcr⟩
  have hcp : c p = true := (hcr p).mpr (by rw [← h0, zero_mul]; exact hr)
  have hmem : p ∈ c ⁻¹' {true} ∩ (W : Set P) := ⟨hcp, Finset.mem_coe.mpr hpW⟩
  rw [hc_eq] at hmem
  exact hmem

end UnionAndLinear

/-! ### VC Dimension and Shattering Dimension for $k$-Median / $k$-Means ($j = 0$) -/

section KMedianVC

/-- **Single-center weighted-range VC dimension (`j = 0, k = 1`)**: at most $d + 3$. -/
theorem card_le_of_setShatters_singleCenter {d : ℕ} {z : ℝ} (hz : 0 < z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {W : Finset P}
    (hW : SetShatters ((projectiveClusteringProblem d 0 1 le_rfl z hz).rangeConceptClass P w) ↑W) :
    W.card ≤ d + 3 := by
  classical
  set prob := projectiveClusteringProblem d 0 1 le_rfl z hz
  -- Restrict to the subtype `W` where every point has strictly positive weight `w p > 0`.
  let V := EuclideanSpace ℝ (Fin d) × ℝ × ℝ × ℝ
  let Φ : V →ₗ[ℝ] W → ℝ :=
    { toFun := fun v p ↦
        2 * ⟪v.1, p.1.1⟫_ℝ + v.2.1 + v.2.2.1 * (w p.1.1) ^ (-2 / z) + v.2.2.2 * ‖p.1.1‖ ^ 2
      map_add' := fun u v ↦ by
        ext p
        change 2 * ⟪u.1 + v.1, p.1.1⟫_ℝ + (u.2.1 + v.2.1) +
            (u.2.2.1 + v.2.2.1) * (w p.1.1) ^ (-2 / z) + (u.2.2.2 + v.2.2.2) * ‖p.1.1‖ ^ 2 =
          (2 * ⟪u.1, p.1.1⟫_ℝ + u.2.1 + u.2.2.1 * (w p.1.1) ^ (-2 / z) + u.2.2.2 * ‖p.1.1‖ ^ 2) +
          (2 * ⟪v.1, p.1.1⟫_ℝ + v.2.1 + v.2.2.1 * (w p.1.1) ^ (-2 / z) + v.2.2.2 * ‖p.1.1‖ ^ 2)
        rw [inner_add_left]
        ring
      map_smul' := fun c v ↦ by
        ext p
        change 2 * ⟪c • v.1, p.1.1⟫_ℝ + (c * v.2.1) +
            (c * v.2.2.1) * (w p.1.1) ^ (-2 / z) + (c * v.2.2.2) * ‖p.1.1‖ ^ 2 =
          c * (2 * ⟪v.1, p.1.1⟫_ℝ + v.2.1 + v.2.2.1 * (w p.1.1) ^ (-2 / z) + v.2.2.2 * ‖p.1.1‖ ^ 2)
        rw [inner_smul_left, RCLike.conj_to_real]
        ring }
  let CW : ConceptClass W Bool :=
    {c : W → Bool | ∃ c₀ ∈ prob.rangeConceptClass P w, ∀ p : W, c p = c₀ p.1}
  have hshatW : SetShatters CW ↑(Finset.univ : Finset W) := by
    intro T _
    let T' : Set P := {p : P | ∃ h : p ∈ W, (⟨p, h⟩ : W) ∈ T}
    have hT'W : T' ⊆ (W : Set P) := fun p ⟨h, _⟩ ↦ Finset.mem_coe.mpr h
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := hW T' hT'W
    refine ⟨fun p : W ↦ c₀ p.1, ⟨c₀, hc₀, fun _ ↦ rfl⟩, ?_⟩
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_univ,
      Set.mem_univ, and_true]
    have h1 : p.1 ∈ c₀ ⁻¹' {true} ∩ (W : Set P) ↔ p.1 ∈ T' := by rw [hc₀_eq]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
      p.2, and_true, T', Set.mem_ofPred_eq] at h1
    rw [h1]
    exact ⟨fun ⟨_, hpT⟩ ↦ hpT, fun hpT ↦ ⟨trivial, hpT⟩⟩
  have hCW_lin : ∀ c ∈ CW, ∃ v : V, ∀ p : W, c p = decide (0 ≤ Φ v p) := by
    rintro c ⟨c₀, hc₀, hcc₀⟩
    rcases (prob.mem_rangeConceptClass_iff).mp hc₀ with ⟨F, hF, r, hr, hcr⟩
    rw [projectiveClusteringProblem_shapes] at hF
    rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
    rcases AffineSubspace.isKFlat_zero_iff.mp (hH 0) with ⟨ctr, hctr⟩
    have hUnion : (⋃ _ : Fin 1, (H 0 : Set (EuclideanSpace ℝ (Fin d)))) = {ctr} := by
      rw [← hctr]; ext x; simp
    let v : V := (ctr, -(‖ctr‖ ^ 2), r ^ (2 / z), -1)
    refine ⟨v, fun p ↦ ?_⟩
    have hwp : 0 < w p.1.1 := weight_pos_of_mem_shattered prob hw hW p.2
    have hdist : prob.pointShapeDist p.1.1 (⋃ i : Fin 1, (H i : Set _)) = ‖p.1.1 - ctr‖ ^ z := by
      have hU : (⋃ i : Fin 1, (H i : Set _)) = {ctr} := by
        rw [← hctr]; ext x; simp [Fin.exists_fin_one]
      rw [pointShapeDist_projectiveClustering_eq le_rfl hz p.1.1 hF, hU, Metric.infDist_singleton,
        dist_eq_norm]
    have hΦ_eq : Φ v p = (r / w p.1.1) ^ (2 / z) - ‖p.1.1 - ctr‖ ^ 2 := by
      dsimp only [Φ, v, LinearMap.coe_mk, AddHom.coe_mk]
      have hdiv : r ^ (2 / z) * (w p.1.1) ^ (-2 / z) = (r / w p.1.1) ^ (2 / z) := by
        rw [Real.div_rpow hr hwp.le, show (-2 : ℝ) / z = -(2 / z) by ring, Real.rpow_neg hwp.le,
          ← div_eq_mul_inv]
      rw [hdiv, norm_sub_sq_real, real_inner_comm ctr p.1.1]
      ring
    have hiff : c p = true ↔ 0 ≤ Φ v p := by
      rw [hcc₀ p, hcr p.1, hdist, hΦ_eq, sub_nonneg]
      constructor
      · intro hle
        have h1 : ‖p.1.1 - ctr‖ ^ z ≤ r / w p.1.1 := (le_div_iff₀' hwp).mpr hle
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) z) h1
          (by positivity : 0 ≤ 2 / z)
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hz.ne',
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
        exact h2
      · intro hle
        have h1 := Real.rpow_le_rpow (sq_nonneg _) hle (by positivity : 0 ≤ z / 2)
        rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num,
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (div_nonneg hr hwp.le),
          show (2 : ℝ) * (z / 2) = z by ring,
          show (2 / z) * (z / 2) = 1 by field_simp [hz.ne'], Real.rpow_one] at h1
        exact (le_div_iff₀' hwp).mp h1
    cases hc_val : c p
    · symm; rw [decide_eq_false_iff_not]; intro h; exact Bool.false_ne_true (hc_val ▸ hiff.mpr h)
    · symm; rw [decide_eq_true_eq]; exact hiff.mp hc_val
  have hle := card_le_finrank_of_setShatters_nonnegClass Φ (0, 1, 0, 0)
    (fun _ ↦ by simp [Φ]) hCW_lin hshatW
  have hfinV : Module.finrank ℝ V = d + 3 := by
    simp only [V, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  simpa only [Finset.card_univ, Fintype.card_coe, hfinV] using hle

/-- Single-center `rangeVCDim` is at most $d + 3$. -/
theorem rangeVCDim_singleCenter_le {d : ℕ} {z : ℝ} (hz : 0 < z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d 0 1 le_rfl z hz).rangeVCDim P ≤ d + 3 :=
  (projectiveClusteringProblem d 0 1 le_rfl z hz).rangeVCDim_le P fun _ hw _ hW ↦
    card_le_of_setShatters_singleCenter hz P hw hW

/-- **`k`-median / `k`-means VC dimension (`j = 0, k ≥ 1`)**: at most
$4 k (d + 3) \ln(4 k)$. -/
theorem rangeVCDim_kMedian_le {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    ((projectiveClusteringProblem d 0 k hk z hz).rangeVCDim P : ℝ) ≤
      4 * (k : ℝ) * ((d + 3 : ℕ) : ℝ) * Real.log (4 * (k : ℝ)) := by
  have hnat : (projectiveClusteringProblem d 0 k hk z hz).rangeVCDim P ≤
      Nat.floor (4 * (k : ℝ) * ((d + 3 : ℕ) : ℝ) * Real.log (4 * (k : ℝ))) := by
    refine (projectiveClusteringProblem d 0 k hk z hz).rangeVCDim_le P fun w hw W hW ↦ ?_
    refine Nat.le_floor ?_
    exact card_le_of_setShatters_kFoldUnion hk
      (fun W' hW' ↦ card_le_of_setShatters_singleCenter hz P hw hW')
      (projectiveClustering_rangeConceptClass_kFoldUnion hk hz P w hw) hW
  have hnn : 0 ≤ 4 * (k : ℝ) * ((d + 3 : ℕ) : ℝ) * Real.log (4 * (k : ℝ)) := by
    have h4k : (1 : ℝ) ≤ 4 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have := Real.log_nonneg h4k
    positivity
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hnn)

/-- **`k`-median / `k`-means shattering dimension (`j = 0, k ≥ 1`)**: at most
$2 k (d + 3)$. -/
theorem shatteringDim_kMedian_le {d k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d 0 k hk z hz).shatteringDim P ≤ 2 * k * (d + 3) := by
  classical
  set prob := projectiveClusteringProblem d 0 k hk z hz
  refine prob.shatteringDim_le P fun w hw A hAP hA2 ↦ ?_
  let A' : Finset P := A.attach.map ⟨fun x : A ↦ (⟨x.1, hAP x.2⟩ : P), fun a b h ↦
    Subtype.ext (show a.1 = b.1 from congrArg (fun z : P ↦ z.1) h)⟩
  have hA'card : A'.card = A.card := by simp [A']
  have hbd := ncard_ranges_le_of_kFoldUnion
    (fun W' hW' ↦ card_le_of_setShatters_singleCenter hz P hw hW')
    (projectiveClustering_rangeConceptClass_kFoldUnion hk hz P w hw) A' (hA'card ▸ hA2)
  rw [hA'card] at hbd
  -- Biject `{A ∩ weightedRange P w F r}` with `{A'.filter (c · = true)}`.
  let φ : Finset P → Finset (EuclideanSpace ℝ (Fin d)) := fun S ↦ S.image Subtype.val
  have hsub : {S : Finset (EuclideanSpace ℝ (Fin d)) |
      ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} ⊆
      φ '' {T : Finset P | ∃ c ∈ prob.rangeConceptClass P w, T = A'.filter fun p ↦ c p = true} := by
    rintro S ⟨F, hF, r, hr, rfl⟩
    let c : P → Bool := fun p ↦ decide (w p.1 * prob.pointShapeDist p.1 F ≤ r)
    have hc : c ∈ prob.rangeConceptClass P w :=
      (prob.mem_rangeConceptClass_iff).mpr ⟨F, hF, r, hr, fun p ↦ by simp [c]⟩
    refine ⟨A'.filter fun p ↦ c p = true, ⟨c, hc, rfl⟩, ?_⟩
    ext x
    simp only [φ, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, prob.mem_weightedRange_iff,
      A', Finset.mem_map, Finset.mem_attach, true_and, c, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨y, hyP⟩, ⟨⟨⟨z, hzA⟩, hzEq⟩, hle⟩, rfl⟩
      have hzy : z = y := congrArg Subtype.val hzEq
      exact ⟨hzy ▸ hzA, hyP, hle⟩
    · rintro ⟨hxA, hxP, hle⟩
      exact ⟨⟨x, hxP⟩, ⟨⟨⟨x, hxA⟩, rfl⟩, hle⟩, rfl⟩
  have hfin : {T : Finset P |
      ∃ c ∈ prob.rangeConceptClass P w, T = A'.filter fun p ↦ c p = true}.Finite :=
    (Finset.finite_toSet A'.powerset).subset fun T ⟨_, _, hT⟩ ↦
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hT ▸ Finset.filter_subset _ A'))
  calc Set.ncard {S : Finset (EuclideanSpace ℝ (Fin d)) |
          ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r}
      ≤ Set.ncard (φ '' {T : Finset P |
          ∃ c ∈ prob.rangeConceptClass P w, T = A'.filter fun p ↦ c p = true}) :=
        Set.ncard_le_ncard hsub (hfin.image φ)
    _ ≤ Set.ncard {T : Finset P |
          ∃ c ∈ prob.rangeConceptClass P w, T = A'.filter fun p ↦ c p = true} :=
        Set.ncard_image_le hfin
    _ ≤ A.card ^ (2 * k * (d + 3)) := hbd

end KMedianVC

/-! ### VC Dimension and Shattering Dimension for General $(j, k)$-Projective Clustering -/

section ProjectiveVC

/-- Pythagoras identity for projection onto the span of an orthonormal `j`-frame. -/
private lemma norm_sub_sum_orthonormal_sq {d j : ℕ}
    {U : Fin j → EuclideanSpace ℝ (Fin d)} (hU : Orthonormal ℝ U)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v - ∑ r : Fin j, ⟪U r, v⟫_ℝ • U r‖ ^ 2 = ‖v‖ ^ 2 - ∑ r : Fin j, ⟪U r, v⟫_ℝ ^ 2 := by
  set w := ∑ r : Fin j, ⟪U r, v⟫_ℝ • U r
  have horth : ⟪v - w, w⟫_ℝ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [inner_smul_right, inner_sub_left, sum_inner]
    have hsum : ∑ i : Fin j, ⟪⟪U i, v⟫_ℝ • U i, U r⟫_ℝ = ⟪v, U r⟫_ℝ := by
      simp_rw [inner_smul_left, RCLike.conj_to_real, orthonormal_iff_ite.mp hU, mul_ite, mul_one,
        mul_zero]
      simp [real_inner_comm]
    rw [hsum, sub_self, mul_zero]
  have hw_sq : ‖w‖ ^ 2 = ∑ r : Fin j, ⟪U r, v⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
    have hsum : ∑ i : Fin j, ⟪U r, ⟪U i, v⟫_ℝ • U i⟫_ℝ = ⟪U r, v⟫_ℝ := by
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp hU, mul_ite, mul_one, mul_zero]
      simp
    rw [hsum, sq]
  have hv_eq : v = (v - w) + w := by abel
  have hpyth : ‖v‖ ^ 2 = ‖v - w‖ ^ 2 + ‖w‖ ^ 2 := by
    conv_lhs => rw [hv_eq]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  linarith

/-- **Single $j$-flat weighted-range VC dimension (`k = 1`, Theorem 11 pillar)**:
at most $20 ((j + 1) d + j + 1) + 1 = O((j + 1)(d + 1))$, with **no** $\log j$ factor. -/
theorem card_le_of_setShatters_singleFlat {d j : ℕ} {z : ℝ} (hz : 0 < z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) {W : Finset P}
    (hW : SetShatters ((projectiveClusteringProblem d j 1 le_rfl z hz).rangeConceptClass P w) ↑W) :
    W.card ≤ 20 * ((j + 1) * d + j + 1) + 1 := by
  classical
  set prob := projectiveClusteringProblem d j 1 le_rfl z hz
  let N : ℕ := (j + 1) * d + j + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  -- Index `Fin N` by `(a : Fin d, U : Fin j × Fin d, c : Fin j, t : Unit)`.
  let RawVar := (Fin d ⊕ (Fin j × Fin d)) ⊕ (Fin j ⊕ Unit)
  have hcard_raw : Fintype.card RawVar = N := by
    simp only [RawVar, N, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    ring
  let eVar : RawVar ≃ Fin N := (Fintype.equivFin RawVar).trans (finCongr hcard_raw)
  let xA (l : Fin d) : MvPolynomial (Fin N) ℝ := MvPolynomial.X (eVar (Sum.inl (Sum.inl l)))
  let xU (r : Fin j) (l : Fin d) : MvPolynomial (Fin N) ℝ :=
    MvPolynomial.X (eVar (Sum.inl (Sum.inr (r, l))))
  let xC (r : Fin j) : MvPolynomial (Fin N) ℝ := MvPolynomial.X (eVar (Sum.inr (Sum.inl r)))
  let xT : MvPolynomial (Fin N) ℝ := MvPolynomial.X (eVar (Sum.inr (Sum.inr ())))
  let eW : Fin W.card ≃ W :=
    (finCongr (Fintype.card_coe W)).symm.trans (Fintype.equivFin W).symm
  let poly (k : Fin W.card) : MvPolynomial (Fin N) ℝ :=
    let p := (eW k).1.1
    MvPolynomial.C (‖p‖ ^ 2) -
      (∑ l : Fin d, MvPolynomial.C (2 * p.ofLp l) * xA l) +
      (∑ l : Fin d, (xA l) ^ 2) -
      (∑ r : Fin j, ((∑ l : Fin d, MvPolynomial.C (p.ofLp l) * xU r l) - xC r) ^ 2) -
      MvPolynomial.C ((w p) ^ (-2 / z)) * xT
  have hdeg : ∀ k : Fin W.card, (poly k).totalDegree ≤ 2 := by
    intro k
    dsimp only [poly]
    have hneg_le : ∀ q : MvPolynomial (Fin N) ℝ, (-q).totalDegree ≤ q.totalDegree := fun q ↦ by
      rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
      refine Finset.sup_le fun s hs ↦ Finset.le_sup (f := fun e : Fin N →₀ ℕ ↦ e.sum fun _ n ↦ n) ?_
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro h0; exact hs (by change -(q.coeff s) = 0; rw [h0, neg_zero])
    have hsub_le : ∀ p q : MvPolynomial (Fin N) ℝ,
        (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := fun p q ↦ by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max le_rfl (hneg_le q))
    have hsum_le : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin N) ℝ),
        (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
      intro ι s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)
    have hX_le : ∀ idx : Fin N, (MvPolynomial.X idx : MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 :=
      fun idx ↦ (MvPolynomial.totalDegree_X idx).le
    have hCX_le : ∀ (c : ℝ) (idx : Fin N),
        (MvPolynomial.C c * MvPolynomial.X idx : MvPolynomial (Fin N) ℝ).totalDegree ≤ 1 :=
      fun c idx ↦ (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hX_le idx)
    have hsq_le : ∀ (q : MvPolynomial (Fin N) ℝ), q.totalDegree ≤ 1 → (q ^ 2).totalDegree ≤ 2 :=
      fun q hq ↦ by rw [sq]; exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have h1 : (MvPolynomial.C (‖(eW k).1.1‖ ^ 2) : MvPolynomial (Fin N) ℝ).totalDegree ≤ 2 := by
      rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 2
    have h2 : (∑ l : Fin d, MvPolynomial.C (2 * (eW k).1.1.ofLp l) * xA l).totalDegree ≤ 2 := by
      refine (hsum_le _ _).trans (Finset.sup_le fun l _ ↦ (hCX_le _ _).trans (by norm_num))
    have h3 : (∑ l : Fin d, (xA l) ^ 2).totalDegree ≤ 2 := by
      refine (hsum_le _ _).trans (Finset.sup_le fun l _ ↦ hsq_le _ (hX_le _))
    have h4 : (∑ r : Fin j,
        ((∑ l : Fin d, MvPolynomial.C ((eW k).1.1.ofLp l) * xU r l) - xC r) ^ 2).totalDegree
          ≤ 2 := by
      refine (hsum_le _ _).trans (Finset.sup_le fun r _ ↦ hsq_le _ ?_)
      refine (hsub_le _ _).trans (max_le ?_ (hX_le _))
      exact (hsum_le _ _).trans (Finset.sup_le fun l _ ↦ hCX_le _ _)
    have h5 : (MvPolynomial.C ((w (eW k).1.1) ^ (-2 / z)) * xT).totalDegree ≤ 2 :=
      (hCX_le _ _).trans (by norm_num)
    exact (hsub_le _ _).trans (max_le
      ((hsub_le _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le
          ((hsub_le _ _).trans (max_le h1 h2)) h3)) h4)) h5)
  have hshat_poly : ∀ σ : Fin W.card → Bool,
      ∃ x : Fin N → ℝ, ∀ k : Fin W.card, σ k = decide (MvPolynomial.eval x (poly k) ≤ 0) := by
    intro σ
    let T : Set P := {p : P | ∃ h : p ∈ W, σ (eW.symm ⟨p, h⟩) = true}
    have hTW : T ⊆ (W : Set P) := fun p ⟨h, _⟩ ↦ Finset.mem_coe.mpr h
    obtain ⟨c, hc_mem, hc_eq⟩ := hW T hTW
    rcases (prob.mem_rangeConceptClass_iff).mp hc_mem with ⟨F, hF, r_th, hr_th, hcr⟩
    rw [projectiveClusteringProblem_shapes] at hF
    rcases mem_projectiveShapes_iff.mp hF with ⟨H, hH, rfl⟩
    -- Extract base point `a ∈ H 0` and orthonormal basis `U` of `(H 0).direction`.
    obtain ⟨a, ha⟩ := (hH 0).nonempty
    let b := (stdOrthonormalBasis ℝ (H 0).direction).reindex (finCongr (hH 0).finrank_direction)
    let U : Fin j → EuclideanSpace ℝ (Fin d) := fun r ↦ (b r : EuclideanSpace ℝ (Fin d))
    have hU : Orthonormal ℝ U := b.orthonormal.comp id Function.injective_id
    have hspan : Submodule.span ℝ (Set.range U) = (H 0).direction := by
      have htop : Submodule.span ℝ (Set.range fun r ↦ b r) = ⊤ := b.toBasis.span_eq
      apply le_antisymm
      · exact Submodule.span_le.mpr (by rintro _ ⟨r, rfl⟩; exact (b r).2)
      · intro v hv
        have hv' : (⟨v, hv⟩ : (H 0).direction) ∈ Submodule.span ℝ (Set.range fun r ↦ b r) := by
          rw [htop]; trivial
        have hmap := Submodule.apply_mem_span_image_of_mem_span (H 0).direction.subtype hv'
        have himg : (H 0).direction.subtype '' Set.range (fun r ↦ b r) = Set.range U := by
          ext y; simp [U]
        rwa [himg] at hmap
    have hH0_eq : H 0 = AffineSubspace.mk' a (Submodule.span ℝ (Set.range U)) := by
      rw [hspan]; exact (AffineSubspace.mk'_eq ha).symm
    let xRaw : RawVar → ℝ := fun v ↦
      match v with
      | Sum.inl (Sum.inl l) => a.ofLp l
      | Sum.inl (Sum.inr (r, l)) => (U r).ofLp l
      | Sum.inr (Sum.inl r) => ⟪U r, a⟫_ℝ
      | Sum.inr (Sum.inr ()) => r_th ^ (2 / z)
    let x : Fin N → ℝ := fun idx ↦ xRaw (eVar.symm idx)
    refine ⟨x, fun k ↦ ?_⟩
    set pW : W := eW k
    have hwp : 0 < w pW.1.1 := weight_pos_of_mem_shattered prob hw hW pW.2
    have hdist : prob.pointShapeDist pW.1.1 (⋃ i : Fin 1, (H i : Set _)) =
        ‖(pW.1.1 - a) - ∑ r : Fin j, ⟪U r, pW.1.1 - a⟫_ℝ • U r‖ ^ z := by
      have hU1 : (⋃ i : Fin 1, (H i : Set (EuclideanSpace ℝ (Fin d)))) =
          (H 0 : Set (EuclideanSpace ℝ (Fin d))) := by
        ext y; simp [Fin.exists_fin_one]
      rw [pointShapeDist_projectiveClustering_eq le_rfl hz pW.1.1 hF, hU1, hH0_eq,
        infDist_mk'_span_orthonormal hU]
    have heval_eq : MvPolynomial.eval x (poly k) =
        ‖(pW.1.1 - a) - ∑ r : Fin j, ⟪U r, pW.1.1 - a⟫_ℝ • U r‖ ^ 2 -
          (r_th / w pW.1.1) ^ (2 / z) := by
      have hxa : ∀ l : Fin d, MvPolynomial.eval x (xA l) = a.ofLp l := fun l ↦ by
        simp [x, xA, xRaw]
      have hxu : ∀ (r : Fin j) (l : Fin d), MvPolynomial.eval x (xU r l) = (U r).ofLp l :=
        fun r l ↦ by simp [x, xU, xRaw]
      have hxc : ∀ r : Fin j, MvPolynomial.eval x (xC r) = ⟪U r, a⟫_ℝ := fun r ↦ by
        simp [x, xC, xRaw]
      have hxt : MvPolynomial.eval x xT = r_th ^ (2 / z) := by simp [x, xT, xRaw]
      have hpW_eq : eW k = pW := rfl
      simp only [poly, hpW_eq, map_sub, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
        hxa, hxu, hxc, hxt]
      have hnorm_a : ∑ l : Fin d, (a.ofLp l) ^ 2 = ‖a‖ ^ 2 := by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hinner_pa : ∑ l : Fin d, 2 * pW.1.1.ofLp l * a.ofLp l = 2 * ⟪pW.1.1, a⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by simp; ring
      have hinner_Up : ∀ r : Fin j,
          ∑ l : Fin d, pW.1.1.ofLp l * (U r).ofLp l = ⟪U r, pW.1.1⟫_ℝ := fun r ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun l _ ↦ by simp
      have hdiv : (w pW.1.1) ^ (-2 / z) * r_th ^ (2 / z) = (r_th / w pW.1.1) ^ (2 / z) := by
        rw [Real.div_rpow hr_th hwp.le, show (-2 : ℝ) / z = -(2 / z) by ring, Real.rpow_neg hwp.le,
          mul_comm, ← div_eq_mul_inv]
      have hsum_sq : ∑ r : Fin j, (∑ l : Fin d, pW.1.1.ofLp l * (U r).ofLp l - ⟪U r, a⟫_ℝ) ^ 2 =
          ∑ r : Fin j, ⟪U r, pW.1.1 - a⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hinner_Up r, ← inner_sub_right]
      rw [hsum_sq, hnorm_a, hinner_pa, hdiv, norm_sub_sum_orthonormal_sq hU, norm_sub_sq_real]
    have hσ_iff : σ k = true ↔ MvPolynomial.eval x (poly k) ≤ 0 := by
      have h1 : pW.1 ∈ c ⁻¹' {true} ∩ (W : Set P) ↔ pW.1 ∈ T := by rw [hc_eq]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe,
        pW.2, and_true, T, Set.mem_ofPred_eq] at h1
      have hσ_c : σ k = true ↔ c pW.1 = true := by
        rw [h1]
        constructor
        · intro hk_t; exact ⟨trivial, by simpa [pW] using hk_t⟩
        · rintro ⟨_, hk_t⟩; simpa [pW] using hk_t
      rw [hσ_c, hcr pW.1, hdist, heval_eq, sub_nonpos]
      set dist_val := ‖(pW.1.1 - a) - ∑ r : Fin j, ⟪U r, pW.1.1 - a⟫_ℝ • U r‖
      constructor
      · intro hle
        have h1' : dist_val ^ z ≤ r_th / w pW.1.1 := (le_div_iff₀' hwp).mpr hle
        have h2' := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) z) h1'
          (by positivity : 0 ≤ 2 / z)
        rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ 2 hz.ne',
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2'
        exact h2'
      · intro hle
        have h1' := Real.rpow_le_rpow (sq_nonneg _) hle (by positivity : 0 ≤ z / 2)
        rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num,
          ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (div_nonneg hr_th hwp.le),
          show (2 : ℝ) * (z / 2) = z by ring,
          show (2 / z) * (z / 2) = 1 by field_simp [hz.ne'], Real.rpow_one] at h1'
        exact (le_div_iff₀' hwp).mp h1'
    cases hσ_val : σ k
    · symm; rw [decide_eq_false_iff_not]; intro h; exact Bool.false_ne_true (hσ_val ▸ hσ_iff.mpr h)
    · symm; rw [decide_eq_true_eq]; exact hσ_iff.mp hσ_val
  exact card_le_of_shatters_quadratic_poly hN1 poly hdeg hshat_poly

/-- **Single $j$-flat `rangeVCDim`**: at most $20 ((j + 1) d + j + 1) + 1 = O((j + 1)(d + 1))$. -/
theorem rangeVCDim_singleFlat_le {d j : ℕ} {z : ℝ} (hz : 0 < z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d j 1 le_rfl z hz).rangeVCDim P ≤
      20 * ((j + 1) * d + j + 1) + 1 :=
  (projectiveClusteringProblem d j 1 le_rfl z hz).rangeVCDim_le P fun _ hw _ hW ↦
    card_le_of_setShatters_singleFlat hz P hw hW

/-- **General $(j, k)$-projective clustering VC dimension**: at most
$4 k (20 ((j + 1) d + j + 1) + 1) \ln(4 k)$. -/
theorem rangeVCDim_projectiveClustering_le {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    ((projectiveClusteringProblem d j k hk z hz).rangeVCDim P : ℝ) ≤
      4 * (k : ℝ) * ((20 * ((j + 1) * d + j + 1) + 1 : ℕ) : ℝ) * Real.log (4 * (k : ℝ)) := by
  have hnat : (projectiveClusteringProblem d j k hk z hz).rangeVCDim P ≤
      Nat.floor (4 * (k : ℝ) * ((20 * ((j + 1) * d + j + 1) + 1 : ℕ) : ℝ) *
        Real.log (4 * (k : ℝ))) := by
    refine (projectiveClusteringProblem d j k hk z hz).rangeVCDim_le P fun w hw W hW ↦ ?_
    refine Nat.le_floor ?_
    exact card_le_of_setShatters_kFoldUnion hk
      (fun W' hW' ↦ card_le_of_setShatters_singleFlat hz P hw hW')
      (projectiveClustering_rangeConceptClass_kFoldUnion hk hz P w hw) hW
  have hnn : 0 ≤ 4 * (k : ℝ) * ((20 * ((j + 1) * d + j + 1) + 1 : ℕ) : ℝ) *
      Real.log (4 * (k : ℝ)) := by
    have h4k : (1 : ℝ) ≤ 4 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have := Real.log_nonneg h4k
    positivity
  exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hnn)

/-- **General $(j, k)$-projective clustering shattering dimension**: at most
$2 k (20 ((j + 1) d + j + 1) + 1) = O(k (j + 1) (d + 1))$. -/
theorem shatteringDim_projectiveClustering_le {d j k : ℕ} (hk : 1 ≤ k) {z : ℝ} (hz : 0 < z)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    (projectiveClusteringProblem d j k hk z hz).shatteringDim P ≤
      2 * k * (20 * ((j + 1) * d + j + 1) + 1) := by
  classical
  set prob := projectiveClusteringProblem d j k hk z hz
  refine prob.shatteringDim_le P fun w hw A hAP hA2 ↦ ?_
  let A' : Finset P := A.attach.map ⟨fun x : A ↦ (⟨x.1, hAP x.2⟩ : P), fun a b h ↦
    Subtype.ext (show a.1 = b.1 from congrArg (fun z : P ↦ z.1) h)⟩
  have hA'card : A'.card = A.card := by simp [A']
  have hbd := ncard_ranges_le_of_kFoldUnion
    (fun W' hW' ↦ card_le_of_setShatters_singleFlat (j := j) hz P hw hW')
    (projectiveClustering_rangeConceptClass_kFoldUnion (j := j) hk hz P w hw) A' (hA'card ▸ hA2)
  rw [hA'card] at hbd
  let φ : Finset P → Finset (EuclideanSpace ℝ (Fin d)) := fun S ↦ S.image Subtype.val
  have hsub : {S : Finset (EuclideanSpace ℝ (Fin d)) |
      ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r} ⊆
      φ '' {T : Finset P | ∃ c ∈ prob.rangeConceptClass P w, T = A'.filter fun p ↦ c p = true} := by
    rintro S ⟨F, hF, r, hr, rfl⟩
    let c : P → Bool := fun p ↦ decide (w p.1 * prob.pointShapeDist p.1 F ≤ r)
    have hc : c ∈ prob.rangeConceptClass P w :=
      (prob.mem_rangeConceptClass_iff).mpr ⟨F, hF, r, hr, fun p ↦ by simp [c]⟩
    refine ⟨A'.filter fun p ↦ c p = true, ⟨c, hc, rfl⟩, ?_⟩
    ext x
    simp only [φ, Finset.mem_image, Finset.mem_filter, Finset.mem_inter, prob.mem_weightedRange_iff,
      A', Finset.mem_map, Finset.mem_attach, true_and, c, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨y, hyP⟩, ⟨⟨⟨z, hzA⟩, hzEq⟩, hle⟩, rfl⟩
      have hzy : z = y := congrArg Subtype.val hzEq
      exact ⟨hzy ▸ hzA, hyP, hle⟩
    · rintro ⟨hxA, hxP, hle⟩
      exact ⟨⟨x, hxP⟩, ⟨⟨⟨x, hxA⟩, rfl⟩, hle⟩, rfl⟩
  have hfin : {T : Finset P |
      ∃ c ∈ prob.rangeConceptClass P w, T = A'.filter fun p ↦ c p = true}.Finite :=
    (Finset.finite_toSet A'.powerset).subset fun T ⟨_, _, hT⟩ ↦
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hT ▸ Finset.filter_subset _ A'))
  calc Set.ncard {S : Finset (EuclideanSpace ℝ (Fin d)) |
          ∃ F ∈ prob.shapes, ∃ r : ℝ, 0 ≤ r ∧ S = A ∩ prob.weightedRange P w F r}
      ≤ Set.ncard (φ '' {T : Finset P |
          ∃ c ∈ prob.rangeConceptClass P w, T = A'.filter fun p ↦ c p = true}) :=
        Set.ncard_le_ncard hsub (hfin.image φ)
    _ ≤ Set.ncard {T : Finset P |
          ∃ c ∈ prob.rangeConceptClass P w, T = A'.filter fun p ↦ c p = true} :=
        Set.ncard_image_le hfin
    _ ≤ A.card ^ (2 * k * (20 * ((j + 1) * d + j + 1) + 1)) := hbd

end ProjectiveVC

end

end Papers.arxiv_1209_4893
