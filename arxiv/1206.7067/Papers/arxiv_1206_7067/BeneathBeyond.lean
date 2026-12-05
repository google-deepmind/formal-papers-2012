module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vissarion Fisikopoulos, Luis Peñaranda,
   "Faster Geometric Algorithms via Dynamic Determinant Computation", arXiv:1206.7067,
   https://arxiv.org/abs/1206.7067, DOI: https://doi.org/10.1016/j.comgeo.2015.12.001. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.Sort.Merge.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1206_7067.BeneathBeyondDefs
public import Papers.arxiv_1206_7067.GeometryDefs
import Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Papers.arxiv_1206_7067.BeneathBeyondStep

/-!
# Complete Algorithm 1 (`AlgBB`): Lexicographic Beneath-and-Beyond Convex Hull

This module assembles the complete Algorithm 1 (`algBB`, `main.tex:374-430`) from
`Cslib.Query.mergeSort` (lexicographic sorting in `≤ n ⌈log₂ n⌉` comparisons), `bbInit`
(initial `d`-simplex preprocessing), and `bbInsertStep` (dynamic-adjugate incremental insertion),
and proves its master correctness and non-asymptotic complexity theorem `algBB_correct`.
-/

public section

namespace Papers.arxiv_1206_7067

open Set Finset Cslib
open scoped Matrix

/-- Insert a list of points sequentially using `bbInsertStep`. -/
noncomputable def bbInsertList {d : ℕ} (st : BBState d) :
    List (EuclideanSpace ℝ (Fin d)) → BBState d
  | [] => st
  | a :: rest => bbInsertList (bbInsertStep st a) rest

/-- Lexicographic comparison oracle for `Cslib.Query.mergeSort`. -/
noncomputable def lexLeOracle (d : ℕ) :
    {ι : Type} → Cslib.Query.LEQuery (EuclideanSpace ℝ (Fin d)) ι → ι
  | _, .le x y => @decide (lexLe x y) (Classical.propDecidable _)

/-- Complete **Algorithm 1 (`AlgBB`, `main.tex:374-430`)**:
1. Sort the input points `pts` in increasing lexicographic order using `Cslib.Query.mergeSort`
   (`O(n log n)` comparison queries).
2. Initialize the triangulation with the first `d + 1` points via `bbInit` (`O(d³)` arithmetic
   operations for `A_0^{adj}` and `det A_0`).
3. Incrementally insert each remaining point `a_{d+2}, …, a_n` via `bbInsertStep`, computing all
   orientation predicates and new cell adjugates dynamically (`O(d²)` per predicate). -/
noncomputable def algBB {d : ℕ} (pts : List (EuclideanSpace ℝ (Fin d)))
    (hlen : d + 1 ≤ pts.length) : BBState d :=
  let sortProg := Cslib.Query.mergeSort pts
  let sorted := sortProg.eval (lexLeOracle d)
  let sortQ := sortProg.countQueries (lexLeOracle d)
  have hsorted_len : d + 1 ≤ sorted.length := by
    have hperm := Cslib.Query.mergeSort_perm (lexLeOracle d) pts
    rw [hperm.length_eq]; exact hlen
  let initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ sorted.get ⟨i.1, Nat.lt_of_lt_of_le i.isLt hsorted_len⟩
  bbInsertList (bbInit initVerts sortQ) (sorted.drop (d + 1))

private theorem bbInsertList_invariant {d : ℕ} (hd : 1 ≤ d)
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hgpA : IsGeneralPosition A)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d}
    (tail : List (EuclideanSpace ℝ (Fin d)))
    (hinv : BBInvariant S st)
    (hSA : S ⊆ A) (htailA : ∀ p ∈ tail, p ∈ A)
    (hlex_ST : ∀ a ∈ tail, ∀ p ∈ S, lexLt p a)
    (hpair : tail.Pairwise lexLt) :
    let stF := bbInsertList st tail
    BBInvariant (S ∪ tail.toFinset) stF ∧
    st.cells.length + tail.length ≤ stF.cells.length ∧
    stF.sortQueries = st.sortQueries ∧
    stF.preprocOps = st.preprocOps ∧
    stF.predicateCount ≤ st.predicateCount + tail.length * ((d + 1) * stF.cells.length) ∧
    stF.predicateOps ≤
      st.predicateOps + tail.length * ((d + 1) * stF.cells.length) * bbPredicateOpBound d ∧
    stF.maxPredicateOps ≤ max st.maxPredicateOps (bbPredicateOpBound d) := by
  classical
  induction tail generalizing S st with
  | nil =>
    simp only [bbInsertList, List.toFinset_nil, Finset.union_empty, List.length_nil, add_zero,
      zero_mul]
    exact ⟨hinv, le_refl _, trivial, trivial, le_refl _, le_refl _, le_max_left _ _⟩
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hpair with ⟨ha_rest, hrest_pair⟩
    have ha_gt_S : ∀ p ∈ S, lexLt p a := hlex_ST a (List.mem_cons_self ..)
    have haS : a ∉ S := fun ha ↦ lexLt_irrefl a (ha_gt_S a ha)
    have ha_out : a ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) :=
      notMem_convexHull_of_lexLt ha_gt_S
    have hinsA : insert a S ⊆ A :=
      Finset.insert_subset_iff.mpr ⟨htailA a (List.mem_cons_self ..), hSA⟩
    have hgp_ins : IsGeneralPosition (insert a S) := by
      rw [isGeneralPosition_iff_subset_card]
      intro T hT hTc
      exact (isGeneralPosition_iff_subset_card A).mp hgpA T (hT.trans hinsA) hTc
    obtain ⟨hinv1, hlen1, hops1, hcnt1, hmax1⟩ :=
      bbInsertStep_invariant hd hinv hgp_ins haS ha_out
    have hlex_next : ∀ b ∈ rest, ∀ p ∈ insert a S, lexLt p b := by
      intro b hb p hp
      rcases Finset.mem_insert.mp hp with rfl | hpS
      · exact ha_rest b hb
      · exact hlex_ST b (List.mem_cons_of_mem a hb) p hpS
    have hih := ih (S := insert a S) (st := bbInsertStep st a) hinv1 hinsA
      (fun p hp ↦ htailA p (List.mem_cons_of_mem a hp)) hlex_next hrest_pair
    rcases hih with ⟨hinvF, hlenF, hsortF, hpreF, hcntF, hopsF, hmaxF⟩
    have hunion_eq : insert a S ∪ rest.toFinset = S ∪ (a :: rest).toFinset := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    rw [hunion_eq] at hinvF
    set tF := (bbInsertList (bbInsertStep st a) rest).cells.length
    have hcells_mono : st.cells.length ≤ tF := by omega
    have hQ_le : st.hullFacets.card ≤ (d + 1) * tF :=
      le_trans hinv.card_hullFacets_le (Nat.mul_le_mul_left (d + 1) hcells_mono)
    have hsort1 : (bbInsertStep st a).sortQueries = st.sortQueries :=
      bbInsertStep_sortQueries st a
    have hpre1 : (bbInsertStep st a).preprocOps = st.preprocOps :=
      bbInsertStep_preprocOps st a
    refine ⟨hinvF, by simp only [bbInsertList, List.length_cons]; omega,
      hsortF.trans hsort1, hpreF.trans hpre1, ?_, ?_, ?_⟩
    · simp only [bbInsertList, List.length_cons]
      change (bbInsertList (bbInsertStep st a) rest).predicateCount ≤
        st.predicateCount + (rest.length + 1) * ((d + 1) * tF)
      have hmul : (rest.length + 1) * ((d + 1) * tF) =
          (d + 1) * tF + rest.length * ((d + 1) * tF) := by ring
      omega
    · simp only [bbInsertList, List.length_cons]
      change (bbInsertList (bbInsertStep st a) rest).predicateOps ≤
        st.predicateOps + (rest.length + 1) * ((d + 1) * tF) * bbPredicateOpBound d
      have hQmul : st.hullFacets.card * bbPredicateOpBound d ≤
          (d + 1) * tF * bbPredicateOpBound d :=
        Nat.mul_le_mul_right _ hQ_le
      have hmul : (rest.length + 1) * ((d + 1) * tF) * bbPredicateOpBound d =
          (d + 1) * tF * bbPredicateOpBound d +
          rest.length * ((d + 1) * tF) * bbPredicateOpBound d := by ring
      omega
    · simp only [bbInsertList]
      calc
        (bbInsertList (bbInsertStep st a) rest).maxPredicateOps
            ≤ max (bbInsertStep st a).maxPredicateOps (bbPredicateOpBound d) := hmaxF
        _ ≤ max (max st.maxPredicateOps (bbPredicateOpBound d)) (bbPredicateOpBound d) :=
            max_le_max_right _ hmax1
        _ = max st.maxPredicateOps (bbPredicateOpBound d) := by
            rw [max_assoc, max_self]

/-- **Master correctness and complexity theorem for Algorithm 1 (`algBB`, `main.tex:374-454`)**:
For any `d ≥ 1` and any duplicate-free list `pts` of `n ≥ d + 1` points in `ℝ^d` in general
position, `algBB pts hlen` produces a valid triangulation and convex hull `BBInvariant pts.toFinset`
with:
1. `n - d ≤ t` cells (`t = st.cells.length`),
2. `st.sortQueries ≤ n * Nat.clog 2 n` lexicographic comparison queries,
3. `st.preprocOps ≤ 4(d + 1)³ + 3(d + 1)² + 3(d + 1)` initial preprocessing operations,
4. `st.maxPredicateOps ≤ 6(d + 1)² + 3(d + 1) + 2` per post-init orientation predicate,
5. `st.predicateCount ≤ (n - (d + 1)) * ((d + 1) * t)`,
6. `st.predicateOps ≤ (n - (d + 1)) * ((d + 1) * t) * (6(d + 1)² + 3(d + 1) + 2)`, and
7. `st.storageScalars = t * ((d + 1)² + 1)`. -/
theorem algBB_correct {d : ℕ} (hd : 1 ≤ d)
    (pts : List (EuclideanSpace ℝ (Fin d)))
    (hnodup : pts.Nodup) (hlen : d + 1 ≤ pts.length)
    (hgp : IsGeneralPosition pts.toFinset) :
    let st := algBB pts hlen
    BBInvariant pts.toFinset st ∧
    pts.length - d ≤ st.cells.length ∧
    st.sortQueries ≤ pts.length * Nat.clog 2 pts.length ∧
    st.preprocOps ≤ 4 * (d + 1) ^ 3 + 3 * (d + 1) ^ 2 + 3 * (d + 1) ∧
    st.maxPredicateOps ≤ bbPredicateOpBound d ∧
    st.predicateCount ≤ (pts.length - (d + 1)) * ((d + 1) * st.cells.length) ∧
    st.predicateOps ≤
      (pts.length - (d + 1)) * ((d + 1) * st.cells.length) * bbPredicateOpBound d ∧
    st.storageScalars = st.cells.length * ((d + 1) ^ 2 + 1) := by
  classical
  set sortProg := Cslib.Query.mergeSort pts
  set sorted := sortProg.eval (lexLeOracle d)
  set sortQ := sortProg.countQueries (lexLeOracle d)
  have hperm : List.Perm sorted pts := Cslib.Query.mergeSort_perm (lexLeOracle d) pts
  have hsorted_len_eq : sorted.length = pts.length := hperm.length_eq
  have hsorted_len : d + 1 ≤ sorted.length := hsorted_len_eq ▸ hlen
  have hsorted_nd : sorted.Nodup := hperm.nodup_iff.mpr hnodup
  have hsorted_finset : sorted.toFinset = pts.toFinset := by
    ext x; simp [hperm.mem_iff]
  have : Std.Total (lexLe (d := d)) := lexLe_total
  have : IsTrans (EuclideanSpace ℝ (Fin d)) (lexLe (d := d)) := lexLe_trans
  have hsorted_le : sorted.Pairwise lexLe :=
    Cslib.Query.mergeSort_sorted lexLe (lexLeOracle d) (fun _ _ ↦ by simp [lexLeOracle]) pts
  have hsorted_lt : sorted.Pairwise lexLt := by
    have haux : ∀ l : List (EuclideanSpace ℝ (Fin d)),
        l.Nodup → l.Pairwise lexLe → l.Pairwise lexLt := by
      intro l
      induction l with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons x xs ih =>
        intro hnd hpw
        rcases List.nodup_cons.mp hnd with ⟨hx, hxs_nd⟩
        rcases List.pairwise_cons.mp hpw with ⟨hxle, hxs_le⟩
        refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih hxs_nd hxs_le⟩
        exact lexLt_of_lexLe_of_ne (hxle y hy) (fun h ↦ hx (h ▸ hy))
    exact haux sorted hsorted_nd hsorted_le
  let initVerts : Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ sorted.get ⟨i.1, Nat.lt_of_lt_of_le i.isLt hsorted_len⟩
  have hinit_inj : Function.Injective initVerts := by
    intro i j heq
    have hi_lt : i.1 < sorted.length := Nat.lt_of_lt_of_le i.isLt hsorted_len
    have hj_lt : j.1 < sorted.length := Nat.lt_of_lt_of_le j.isLt hsorted_len
    have heq' : sorted[i.1]'hi_lt = sorted[j.1]'hj_lt := by
      simpa [initVerts, List.get_eq_getElem] using heq
    have hfin : (⟨i.1, hi_lt⟩ : Fin sorted.length) = ⟨j.1, hj_lt⟩ :=
      (List.nodup_iff_injective_getElem.mp hsorted_nd) heq'
    exact Fin.ext (congrArg (fun k : Fin sorted.length ↦ k.1) hfin)
  have hinit_sub : Finset.univ.image initVerts ⊆ pts.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    rw [← hsorted_finset, List.mem_toFinset]
    exact List.get_mem _ _
  have hinit_card : (Finset.univ.image initVerts).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinit_inj, Finset.card_fin]
  have hinit_ind : AffineIndependent ℝ initVerts := by
    have hset_ind := (isGeneralPosition_iff_subset_card _).mp hgp
      (Finset.univ.image initVerts) hinit_sub hinit_card
    let emb : Fin (d + 1) ↪ Finset.univ.image initVerts :=
      ⟨fun i ↦ ⟨initVerts i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩,
       fun _ _ h ↦ hinit_inj (congrArg Subtype.val h)⟩
    exact hset_ind.comp_embedding emb
  have hinv0 := bbInit_invariant hd initVerts hinit_ind sortQ
  have htake_eq : (sorted.take (d + 1)).toFinset = Finset.univ.image initVerts := by
    ext y
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hy
      rcases List.mem_iff_getElem.mp hy with ⟨k, hk, hval⟩
      have hk_lt : k < d + 1 := by rw [List.length_take] at hk; omega
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      simpa [initVerts, List.get_eq_getElem] using hval
    · rintro ⟨i, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨i.1, by rw [List.length_take]; omega, by simp [initVerts]⟩
  have hpair_append : (sorted.take (d + 1) ++ sorted.drop (d + 1)).Pairwise lexLt := by
    rw [List.take_append_drop]; exact hsorted_lt
  rcases List.pairwise_append.mp hpair_append with ⟨_, hdrop_pair, hcross⟩
  have hlex_ST : ∀ a ∈ sorted.drop (d + 1), ∀ p ∈ Finset.univ.image initVerts, lexLt p a := by
    intro a ha p hp
    rw [← htake_eq, List.mem_toFinset] at hp
    exact hcross p hp a ha
  have hdrop_sub : ∀ p ∈ sorted.drop (d + 1), p ∈ pts.toFinset := fun p hp ↦ by
    rw [← hsorted_finset, List.mem_toFinset]
    exact List.mem_of_mem_drop hp
  have hres := bbInsertList_invariant hd hgp (sorted.drop (d + 1)) hinv0 hinit_sub hdrop_sub
    hlex_ST hdrop_pair
  rcases hres with ⟨hinvF, hlenF, hsortF, hpreF, hcntF, hopsF, hmaxF⟩
  have hunion_all :
      Finset.univ.image initVerts ∪ (sorted.drop (d + 1)).toFinset = pts.toFinset := by
    rw [← htake_eq, ← List.toFinset_append, List.take_append_drop, hsorted_finset]
  rw [hunion_all] at hinvF
  have hdrop_len : (sorted.drop (d + 1)).length = pts.length - (d + 1) := by
    rw [List.length_drop, hsorted_len_eq]
  have hinit_cells : (bbInit initVerts sortQ).cells.length = 1 :=
    bbInit_cells_length initVerts sortQ
  have hinit_sort : (bbInit initVerts sortQ).sortQueries = sortQ :=
    bbInit_sortQueries initVerts sortQ
  have hinit_pre : (bbInit initVerts sortQ).preprocOps ≤
      4 * (d + 1) ^ 3 + 3 * (d + 1) ^ 2 + 3 * (d + 1) :=
    bbInit_preprocOps_le initVerts sortQ
  have hinit_cnt : (bbInit initVerts sortQ).predicateCount = 0 :=
    bbInit_predicateCount initVerts sortQ
  have hinit_ops : (bbInit initVerts sortQ).predicateOps = 0 :=
    bbInit_predicateOps initVerts sortQ
  have hinit_max : (bbInit initVerts sortQ).maxPredicateOps = 0 :=
    bbInit_maxPredicateOps initVerts sortQ
  have hsort_le : sortQ ≤ pts.length * Nat.clog 2 pts.length :=
    Cslib.Query.mergeSort_countQueries_le (lexLeOracle d) pts
  refine ⟨hinvF, ?_, ?_, ?_, ?_, ?_, ?_, BBState.storageScalars_eq _⟩
  · change pts.length - d ≤
      (bbInsertList (bbInit initVerts sortQ) (sorted.drop (d + 1))).cells.length
    rw [hinit_cells, hdrop_len] at hlenF
    omega
  · change (bbInsertList (bbInit initVerts sortQ) (sorted.drop (d + 1))).sortQueries ≤ _
    rw [hsortF, hinit_sort]; exact hsort_le
  · change (bbInsertList (bbInit initVerts sortQ) (sorted.drop (d + 1))).preprocOps ≤ _
    rw [hpreF]; exact hinit_pre
  · change (bbInsertList (bbInit initVerts sortQ) (sorted.drop (d + 1))).maxPredicateOps ≤ _
    rw [hinit_max, Nat.zero_max] at hmaxF; exact hmaxF
  · change (bbInsertList (bbInit initVerts sortQ) (sorted.drop (d + 1))).predicateCount ≤ _
    rw [hinit_cnt, zero_add, hdrop_len] at hcntF; exact hcntF
  · change (bbInsertList (bbInit initVerts sortQ) (sorted.drop (d + 1))).predicateOps ≤ _
    rw [hinit_ops, zero_add, hdrop_len] at hopsF; exact hopsF

end Papers.arxiv_1206_7067
