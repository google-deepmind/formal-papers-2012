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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1206_7067.BeneathBeyond
public import Papers.arxiv_1206_7067.BeneathBeyondDefs
public import Papers.arxiv_1206_7067.DynamicDet
public import Papers.arxiv_1206_7067.GeometryDefs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results of Fisikopoulos–Peñaranda (`arXiv:1206.7067`)

This module states and proves the headline geometric complexity results of
*"Faster Geometric Algorithms via Dynamic Determinant Computation"* (`arXiv:1206.7067`),
building on Proposition 1 (`proposition_dynamic_det` in `DynamicDet.lean`) and Algorithm 1
(`algBB` and `algBB_correct` in `BeneathBeyond.lean`):

## Main results

* `theorem_incremental_convex_hull` (**Theorem 1**, `\label{thm:ch}`, `main.tex:433-438`):
  all post-initialization orientation predicates of `algBB` execute in `O(d²)` arithmetic
  operations and `O(d² t)` scalar storage (`t` = number of triangulation cells).
* `corollary_bb_complexity` (**Corollary 1**, `main.tex:450-454`):
  on `n` points in `ℝ^d` in general position (`d ≥ 1`, `n ≥ d + 1`), the total cost of `algBB`
  (lexicographic sort + initial preprocessing + all dynamic orientation predicates and adjugate
  updates) is `O(n log n + d³ n t)` — both in unit-cost point comparisons and (for `n ≥ 2 d`,
  capturing `n ≫ d`) in coordinate-level comparisons (`d` per point comparison).
* `corollary_bb_static_comparison` (`main.tex:456-457`):
  without dynamic determinants, evaluating each orientation predicate via a static `O(d^ω)` solver
  yields total complexity `O(n log n + d^{ω + 1} n t)`.
* `corollary_point_location` (**Corollary 2**, `\label{thm:point_location}`, `main.tex:478-483`):
  given a triangulation and cell-adjugate cache computed by `algBB`, every orientation predicate
  and simplex-membership test in any point-location algorithm is computed via `dynAdjDetQueryProg`
  in `O(d)` arithmetic operations (at most `2(d + 1)`, with zero divisions) and `O(d² t)` space.
-/

public section

namespace Papers.arxiv_1206_7067

open Set Finset Cslib Asymptotics Filter
open scoped Matrix

/-! ## 1. Auxiliary Asymptotic & Logarithmic Bounds -/

section Helpers

/-- For every `n ≥ 2`, `Nat.clog 2 n ≤ (2 / Real.log 2) * Real.log n`. -/
private theorem nat_clog_two_le_real_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
  have hk_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  have hnot_le : ¬ Nat.clog 2 n ≤ Nat.clog 2 n - 1 := by omega
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
    rw [Nat.clog_le_iff_le_pow (by omega)] at hnot_le
    omega
  have hpow_lt_r : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by
    exact_mod_cast hpow_lt
  have hlog_pow : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
    Real.log_lt_log (by positivity) hpow_lt_r
  rw [Real.log_pow] at hlog_pow
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  rw [hcast] at hlog_pow
  have hmul : (Nat.clog 2 n : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by linarith
  have hdiv := (le_div_iff₀ hlog2_pos).mpr hmul
  linarith [show 2 * Real.log (n : ℝ) / Real.log 2 = (2 / Real.log 2) * Real.log (n : ℝ) by ring]

/-- For every `n ≥ 1`, `Nat.clog 2 n ≤ n`. -/
private theorem nat_clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  refine Nat.clog_le_of_le_pow ?_
  exact Nat.le_of_lt (Nat.lt_two_pow_self)

private theorem bbPredicateOpBound_isBigO :
    (fun d : ℕ ↦ (bbPredicateOpBound d : ℝ)) =O[atTop] (fun d : ℕ ↦ (d : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨32, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    bbPredicateOpBound_eq]
  push_cast
  nlinarith

private theorem bbPredicateOpBound_le_mul_sq {d : ℕ} (hd : 1 ≤ d) :
    (bbPredicateOpBound d : ℝ) ≤ 32 * (d : ℝ) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  rw [bbPredicateOpBound_eq]
  push_cast
  nlinarith

private theorem scalarsPerCell_le_mul_sq {d : ℕ} (hd : 1 ≤ d) :
    (CellRecord.scalarsPerCell d : ℝ) ≤ 5 * (d : ℝ) ^ 2 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  rw [CellRecord.scalarsPerCell_eq]
  push_cast
  nlinarith

private theorem preproc_le_mul_cube {d : ℕ} (hd : 1 ≤ d) :
    ((4 * (d + 1) ^ 3 + 3 * (d + 1) ^ 2 + 3 * (d + 1) : ℕ) : ℝ) ≤ 50 * (d : ℝ) ^ 3 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  push_cast
  have hd2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hd3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
  nlinarith

end Helpers

/-! ## 2. Theorem 1 (`thm:ch`, `main.tex:433-438`) -/

section Theorem1

/-- **Theorem 1 (`thm:ch`, `main.tex:433-438`)**:
Given any `d`-dimensional pointset (`d ≥ 1`, `n ≥ d + 1`, general position), Algorithm 1 (`algBB`)
constructs a valid triangulation and convex hull of the pointset such that:
1. every orientation predicate after the initial `d`-simplex is computed in `O(d²)` arithmetic
   operations (`predOpBound d = O(d²)`), and
2. the algorithm stores `O(d² t)` scalars (`spaceBound d t ≤ 5 d² t`), where `t` is the number
   of cells of the constructed triangulation. -/
theorem theorem_incremental_convex_hull :
    ∃ (predOpBound : ℕ → ℕ) (spaceBound : ℕ → ℕ → ℕ),
      (fun d : ℕ ↦ (predOpBound d : ℝ)) =O[atTop] (fun d : ℕ ↦ (d : ℝ) ^ 2) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ d t : ℕ, 1 ≤ d → (spaceBound d t : ℝ) ≤ C * (d : ℝ) ^ 2 * (t : ℝ)) ∧
      (∀ {d : ℕ} (_ : 1 ≤ d) (pts : List (EuclideanSpace ℝ (Fin d)))
        (_ : pts.Nodup) (hlen : d + 1 ≤ pts.length) (_ : IsGeneralPosition pts.toFinset),
        let st := algBB pts hlen
        BBInvariant pts.toFinset st ∧
        st.maxPredicateOps ≤ predOpBound d ∧
        st.storageScalars ≤ spaceBound d st.cells.length) := by
  refine ⟨bbPredicateOpBound, fun d t ↦ t * CellRecord.scalarsPerCell d,
    bbPredicateOpBound_isBigO, ⟨5, by norm_num, fun d t hd ↦ ?_⟩, ?_⟩
  · have h1 := scalarsPerCell_le_mul_sq hd
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro d hd pts hnodup hlen hgp
    obtain ⟨hinv, _, _, _, hmax, _, _, hstor⟩ := algBB_correct hd pts hnodup hlen hgp
    exact ⟨hinv, hmax, by dsimp only; rw [hstor, CellRecord.scalarsPerCell_eq]⟩

end Theorem1

/-! ## 3. Corollary 1 (`main.tex:450-457`) -/

section Corollary1

/-- **Corollary 1 (`main.tex:450-454`)**:
Given `n` `d`-dimensional points in general position (`d ≥ 1`, `n ≥ d + 1`), the total complexity
of Algorithm 1 (`algBB`) is `O(n log n + d³ n t)`, where `t = st.cells.length` is the number of
cells of the constructed triangulation:
1. With unit-cost lexicographic point comparisons (`st.sortQueries + st.totalArithOps`), the
   `O(n log n + d³ n t)` bound holds unconditionally for every `d ≥ 1` and `n ≥ d + 1`.
2. With coordinate-level lexicographic comparisons (`d * st.sortQueries + st.totalArithOps`),
   the same `O(n log n + d³ n t)` bound holds whenever `2 * d ≤ n` (capturing `n ≫ d`, because
   lexicographic insertion guarantees `t ≥ n - d ≥ n / 2`). -/
theorem corollary_bb_complexity :
    ∃ C : ℝ, 0 < C ∧
      (∀ {d : ℕ} (_ : 1 ≤ d) (pts : List (EuclideanSpace ℝ (Fin d)))
        (_ : pts.Nodup) (hlen : d + 1 ≤ pts.length) (_ : IsGeneralPosition pts.toFinset),
        let st := algBB pts hlen
        let n : ℝ := (pts.length : ℝ)
        let t : ℝ := (st.cells.length : ℝ)
        BBInvariant pts.toFinset st ∧
        ((st.sortQueries + st.totalArithOps : ℕ) : ℝ) ≤
          C * (n * Real.log n + (d : ℝ) ^ 3 * n * t)) ∧
      (∀ {d : ℕ} (_ : 1 ≤ d) (pts : List (EuclideanSpace ℝ (Fin d)))
        (_ : pts.Nodup) (hlen : d + 1 ≤ pts.length) (_ : 2 * d ≤ pts.length)
        (_ : IsGeneralPosition pts.toFinset),
        let st := algBB pts hlen
        let n : ℝ := (pts.length : ℝ)
        let t : ℝ := (st.cells.length : ℝ)
        BBInvariant pts.toFinset st ∧
        ((d * st.sortQueries + st.totalArithOps : ℕ) : ℝ) ≤
          C * (n * Real.log n + (d : ℝ) ^ 3 * n * t)) := by
  let C : ℝ := max (2 / Real.log 2) 120
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 120) (le_max_right _ _)
  have hC_log : 2 / Real.log 2 ≤ C := le_max_left _ _
  have hC_120 : (120 : ℝ) ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, ?_, ?_⟩
  · intro d hd pts hnodup hlen hgp
    obtain ⟨hinv, ht_ge, hsort, hpre, _, _, hpred, _⟩ := algBB_correct hd pts hnodup hlen hgp
    set st := algBB pts hlen
    refine ⟨hinv, ?_⟩
    have hn2 : 2 ≤ pts.length := by omega
    have ht1 : 1 ≤ st.cells.length := by omega
    have hn_r : (2 : ℝ) ≤ (pts.length : ℝ) := by exact_mod_cast hn2
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have ht_r : (1 : ℝ) ≤ (st.cells.length : ℝ) := by exact_mod_cast ht1
    have hsort_r : (st.sortQueries : ℝ) ≤
        (2 / Real.log 2) * ((pts.length : ℝ) * Real.log (pts.length : ℝ)) := by
      calc
        (st.sortQueries : ℝ) ≤ ((pts.length * Nat.clog 2 pts.length : ℕ) : ℝ) := by
          exact_mod_cast hsort
        _ = (pts.length : ℝ) * (Nat.clog 2 pts.length : ℝ) := by push_cast; rfl
        _ ≤ (pts.length : ℝ) * ((2 / Real.log 2) * Real.log (pts.length : ℝ)) :=
          mul_le_mul_of_nonneg_left (nat_clog_two_le_real_log hn2) (by positivity)
        _ = (2 / Real.log 2) * ((pts.length : ℝ) * Real.log (pts.length : ℝ)) := by ring
    have hpre_r : (st.preprocOps : ℝ) ≤ 50 * (d : ℝ) ^ 3 :=
      le_trans (by exact_mod_cast hpre) (preproc_le_mul_cube hd)
    have hpre_dnt :
        (st.preprocOps : ℝ) ≤ 50 * ((d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ)) := by
      have hnt : (1 : ℝ) ≤ (pts.length : ℝ) * (st.cells.length : ℝ) := by nlinarith
      have hd3_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
      nlinarith
    have hpred_r : (st.predicateOps : ℝ) ≤
        64 * ((d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ)) := by
      have h1 : (st.predicateOps : ℝ) ≤
          ((pts.length - (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * (st.cells.length : ℝ) *
            (bbPredicateOpBound d : ℝ) := by
        have h' : (st.predicateOps : ℝ) ≤
            (((pts.length - (d + 1)) * ((d + 1) * st.cells.length) * bbPredicateOpBound d : ℕ) :
              ℝ) := by
          exact_mod_cast hpred
        simpa [Nat.cast_mul, mul_assoc] using h'
      have hsub_le : ((pts.length - (d + 1) : ℕ) : ℝ) ≤ (pts.length : ℝ) := by
        exact_mod_cast Nat.sub_le pts.length (d + 1)
      have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
      have hop_le := bbPredicateOpBound_le_mul_sq hd
      calc
        (st.predicateOps : ℝ)
            ≤ (pts.length : ℝ) * (2 * (d : ℝ)) * (st.cells.length : ℝ) * (32 * (d : ℝ) ^ 2) := by
              have hA : ((pts.length - (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ≤
                  (pts.length : ℝ) * (2 * (d : ℝ)) :=
                mul_le_mul hsub_le hd1_le (by positivity) (by positivity)
              have hB : ((pts.length - (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) *
                  (st.cells.length : ℝ) ≤
                  (pts.length : ℝ) * (2 * (d : ℝ)) * (st.cells.length : ℝ) :=
                mul_le_mul_of_nonneg_right hA (by positivity)
              exact le_trans h1 (mul_le_mul hB hop_le (by positivity) (by positivity))
        _ = 64 * ((d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ)) := by ring
    have hlog_nonneg : 0 ≤ (pts.length : ℝ) * Real.log (pts.length : ℝ) := by
      have : 0 ≤ Real.log (pts.length : ℝ) := Real.log_nonneg (by linarith)
      positivity
    have hdnt_nonneg : 0 ≤ (d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ) := by positivity
    rw [BBState.totalArithOps_eq]
    push_cast
    nlinarith
  · intro d hd pts hnodup hlen h2d hgp
    obtain ⟨hinv, ht_ge, hsort, hpre, _, _, hpred, _⟩ := algBB_correct hd pts hnodup hlen hgp
    set st := algBB pts hlen
    refine ⟨hinv, ?_⟩
    have hn2 : 2 ≤ pts.length := by omega
    have ht1 : 1 ≤ st.cells.length := by omega
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hn_r : (2 : ℝ) ≤ (pts.length : ℝ) := by exact_mod_cast hn2
    have ht_r : (1 : ℝ) ≤ (st.cells.length : ℝ) := by exact_mod_cast ht1
    -- Since `2 * d ≤ n` and `n - d ≤ t`, we have `n ≤ 2 * t`, so `d * n * clog₂ n ≤ 2 d³ n t`.
    have hn_le_2t : (pts.length : ℝ) ≤ 2 * (st.cells.length : ℝ) := by
      have : pts.length ≤ 2 * st.cells.length := by omega
      exact_mod_cast this
    have hdsort_r : ((d * st.sortQueries : ℕ) : ℝ) ≤
        2 * ((d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ)) := by
      have h1 : d * st.sortQueries ≤ d * (pts.length * pts.length) := by
        calc
          d * st.sortQueries ≤ d * (pts.length * Nat.clog 2 pts.length) :=
            Nat.mul_le_mul_left d hsort
          _ ≤ d * (pts.length * pts.length) :=
            Nat.mul_le_mul_left d (Nat.mul_le_mul_left pts.length (nat_clog_two_le_self pts.length))
      have h1_r :
          ((d * st.sortQueries : ℕ) : ℝ) ≤ (d : ℝ) * (pts.length : ℝ) * (pts.length : ℝ) := by
        have : ((d * st.sortQueries : ℕ) : ℝ) ≤ ((d * (pts.length * pts.length) : ℕ) : ℝ) := by
          exact_mod_cast h1
        simpa [Nat.cast_mul, mul_assoc] using this
      have hd_le_d3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
        have hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        nlinarith
      calc
        ((d * st.sortQueries : ℕ) : ℝ)
            ≤ (d : ℝ) * (pts.length : ℝ) * (pts.length : ℝ) := h1_r
        _ ≤ (d : ℝ) ^ 3 * (pts.length : ℝ) * (2 * (st.cells.length : ℝ)) := by
              have hA : (d : ℝ) * (pts.length : ℝ) ≤ (d : ℝ) ^ 3 * (pts.length : ℝ) :=
                mul_le_mul_of_nonneg_right hd_le_d3 (by positivity)
              exact mul_le_mul hA hn_le_2t (by positivity) (by positivity)
        _ = 2 * ((d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ)) := by ring
    have hpre_r : (st.preprocOps : ℝ) ≤ 50 * (d : ℝ) ^ 3 :=
      le_trans (by exact_mod_cast hpre) (preproc_le_mul_cube hd)
    have hpre_dnt :
        (st.preprocOps : ℝ) ≤ 50 * ((d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ)) := by
      have hnt : (1 : ℝ) ≤ (pts.length : ℝ) * (st.cells.length : ℝ) := by nlinarith
      have hd3_nonneg : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
      nlinarith
    have hpred_r : (st.predicateOps : ℝ) ≤
        64 * ((d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ)) := by
      have h1 : (st.predicateOps : ℝ) ≤
          ((pts.length - (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) * (st.cells.length : ℝ) *
            (bbPredicateOpBound d : ℝ) := by
        have h' : (st.predicateOps : ℝ) ≤
            (((pts.length - (d + 1)) * ((d + 1) * st.cells.length) * bbPredicateOpBound d : ℕ) :
              ℝ) := by
          exact_mod_cast hpred
        simpa [Nat.cast_mul, mul_assoc] using h'
      have hsub_le : ((pts.length - (d + 1) : ℕ) : ℝ) ≤ (pts.length : ℝ) := by
        exact_mod_cast Nat.sub_le pts.length (d + 1)
      have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
      have hop_le := bbPredicateOpBound_le_mul_sq hd
      calc
        (st.predicateOps : ℝ)
            ≤ (pts.length : ℝ) * (2 * (d : ℝ)) * (st.cells.length : ℝ) * (32 * (d : ℝ) ^ 2) := by
              have hA : ((pts.length - (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) ≤
                  (pts.length : ℝ) * (2 * (d : ℝ)) :=
                mul_le_mul hsub_le hd1_le (by positivity) (by positivity)
              have hB : ((pts.length - (d + 1) : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) *
                  (st.cells.length : ℝ) ≤
                  (pts.length : ℝ) * (2 * (d : ℝ)) * (st.cells.length : ℝ) :=
                mul_le_mul_of_nonneg_right hA (by positivity)
              exact le_trans h1 (mul_le_mul hB hop_le (by positivity) (by positivity))
        _ = 64 * ((d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ)) := by ring
    have hlog_nonneg : 0 ≤ (pts.length : ℝ) * Real.log (pts.length : ℝ) := by
      have : 0 ≤ Real.log (pts.length : ℝ) := Real.log_nonneg (by linarith)
      positivity
    have hdnt_nonneg : 0 ≤ (d : ℝ) ^ 3 * (pts.length : ℝ) * (st.cells.length : ℝ) := by positivity
    rw [BBState.totalArithOps_eq]
    push_cast at hdsort_r ⊢
    nlinarith

/-- **Static-determinant BB complexity comparison (`main.tex:456-457`)**:
Without dynamic determinants, if each of the `1 + st.predicateCount` orientation predicates of
Algorithm 1 is evaluated from scratch by a static `O(d^ω)` solver `S : StaticInvDetSolver ℝ ω`
(`ω ≥ 0`), the total complexity is bounded by `O(n log n + d^{ω + 1} n t)`. -/
theorem corollary_bb_static_comparison {ω : ℝ} (hω : 0 ≤ ω) (S : StaticInvDetSolver ℝ ω) :
    ∃ (C : ℝ) (D₀ : ℕ), 0 < C ∧ 1 ≤ D₀ ∧
      ∀ {d : ℕ} (_ : D₀ ≤ d) (pts : List (EuclideanSpace ℝ (Fin d)))
        (_ : pts.Nodup) (hlen : d + 1 ≤ pts.length) (_ : IsGeneralPosition pts.toFinset),
        let st := algBB pts hlen
        let n : ℝ := (pts.length : ℝ)
        let t : ℝ := (st.cells.length : ℝ)
        let staticCost : ℕ := st.sortQueries + (1 + st.predicateCount) * S.preprocBound (d + 1)
        (staticCost : ℝ) ≤ C * (n * Real.log n + (d : ℝ) ^ (ω + 1) * n * t) := by
  obtain ⟨K, hK_ev⟩ := Asymptotics.isBigO_iff.mp S.preprocBound_isBigO
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hK_ev
  let K' : ℝ := max K 1
  let D₀ : ℕ := max N₀ 1
  let C : ℝ := max (2 / Real.log 2) (4 * K' * (2 : ℝ) ^ ω)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK'_pos : 0 < K' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have h2ω_pos : 0 < (2 : ℝ) ^ ω := Real.rpow_pos_of_pos (by norm_num) ω
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, D₀, hC_pos, le_max_right _ _, ?_⟩
  intro d hdD pts hnodup hlen hgp
  have hd : 1 ≤ d := le_trans (le_max_right _ _) hdD
  obtain ⟨_, ht_ge, hsort, _, _, hcnt, _, _⟩ := algBB_correct hd pts hnodup hlen hgp
  set st := algBB pts hlen
  have hn2 : 2 ≤ pts.length := by omega
  have ht1 : 1 ≤ st.cells.length := by omega
  have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_r : (2 : ℝ) ≤ (pts.length : ℝ) := by exact_mod_cast hn2
  have ht_r : (1 : ℝ) ≤ (st.cells.length : ℝ) := by exact_mod_cast ht1
  have hd1_ge : N₀ ≤ d + 1 := by
    have : N₀ ≤ d := le_trans (le_max_left _ _) hdD
    omega
  have hpre_bound : (S.preprocBound (d + 1) : ℝ) ≤ K' * (2 : ℝ) ^ ω * (d : ℝ) ^ ω := by
    have hN := hN₀ (d + 1) hd1_ge
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) ω)] at hN
    have hK_le : K ≤ K' := le_max_left _ _
    have h1 : (S.preprocBound (d + 1) : ℝ) ≤ K' * ((d + 1 : ℕ) : ℝ) ^ ω :=
      le_trans hN (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (by positivity) ω))
    have h2 : ((d + 1 : ℕ) : ℝ) ^ ω ≤ (2 * (d : ℝ)) ^ ω :=
      Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hω
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
    calc
      (S.preprocBound (d + 1) : ℝ) ≤ K' * ((d + 1 : ℕ) : ℝ) ^ ω := h1
      _ ≤ K' * ((2 : ℝ) ^ ω * (d : ℝ) ^ ω) := mul_le_mul_of_nonneg_left h2 (le_of_lt hK'_pos)
      _ = K' * (2 : ℝ) ^ ω * (d : ℝ) ^ ω := by ring
  have hcnt_r : ((1 + st.predicateCount : ℕ) : ℝ) ≤
      4 * (d : ℝ) * (pts.length : ℝ) * (st.cells.length : ℝ) := by
    have h1 : 1 + st.predicateCount ≤ 1 + pts.length * ((d + 1) * st.cells.length) := by
      have hsub := Nat.sub_le pts.length (d + 1)
      have hmul := Nat.mul_le_mul_right ((d + 1) * st.cells.length) hsub
      omega
    have h1_r : ((1 + st.predicateCount : ℕ) : ℝ) ≤
        1 + (pts.length : ℝ) * (((d + 1 : ℕ) : ℝ) * (st.cells.length : ℝ)) := by
      have : ((1 + st.predicateCount : ℕ) : ℝ) ≤
          ((1 + pts.length * ((d + 1) * st.cells.length) : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by push_cast; linarith
    have hnt_ge : (1 : ℝ) ≤ (d : ℝ) * (pts.length : ℝ) * (st.cells.length : ℝ) := by
      have hdn : (1 : ℝ) ≤ (d : ℝ) * (pts.length : ℝ) := by nlinarith
      nlinarith
    have hmul_le : (pts.length : ℝ) * (((d + 1 : ℕ) : ℝ) * (st.cells.length : ℝ)) ≤
        2 * (d : ℝ) * (pts.length : ℝ) * (st.cells.length : ℝ) := by
      have := mul_le_mul_of_nonneg_right hd1_le (by positivity : (0 : ℝ) ≤ (st.cells.length : ℝ))
      have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (pts.length : ℝ))
      linarith
    linarith
  have hsort_r : (st.sortQueries : ℝ) ≤
      (2 / Real.log 2) * ((pts.length : ℝ) * Real.log (pts.length : ℝ)) := by
    calc
      (st.sortQueries : ℝ) ≤ ((pts.length * Nat.clog 2 pts.length : ℕ) : ℝ) := by
        exact_mod_cast hsort
      _ = (pts.length : ℝ) * (Nat.clog 2 pts.length : ℝ) := by push_cast; rfl
      _ ≤ (pts.length : ℝ) * ((2 / Real.log 2) * Real.log (pts.length : ℝ)) :=
        mul_le_mul_of_nonneg_left (nat_clog_two_le_real_log hn2) (by positivity)
      _ = (2 / Real.log 2) * ((pts.length : ℝ) * Real.log (pts.length : ℝ)) := by ring
  have hrpow_add : (d : ℝ) ^ (ω + 1) = (d : ℝ) ^ ω * (d : ℝ) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  have hterm2 : (((1 + st.predicateCount) * S.preprocBound (d + 1) : ℕ) : ℝ) ≤
      (4 * K' * (2 : ℝ) ^ ω) * ((d : ℝ) ^ (ω + 1) * (pts.length : ℝ) * (st.cells.length : ℝ)) := by
    push_cast
    calc
      ((1 : ℝ) + (st.predicateCount : ℝ)) * (S.preprocBound (d + 1) : ℝ)
          ≤ (4 * (d : ℝ) * (pts.length : ℝ) * (st.cells.length : ℝ)) *
              (K' * (2 : ℝ) ^ ω * (d : ℝ) ^ ω) := by
            have hc' : (1 : ℝ) + (st.predicateCount : ℝ) ≤
                4 * (d : ℝ) * (pts.length : ℝ) * (st.cells.length : ℝ) := by
              simpa [Nat.cast_add, Nat.cast_one] using hcnt_r
            exact mul_le_mul hc' hpre_bound (by positivity) (by positivity)
      _ = (4 * K' * (2 : ℝ) ^ ω) *
            (((d : ℝ) ^ ω * (d : ℝ)) * (pts.length : ℝ) * (st.cells.length : ℝ)) := by ring
      _ = (4 * K' * (2 : ℝ) ^ ω) *
            ((d : ℝ) ^ (ω + 1) * (pts.length : ℝ) * (st.cells.length : ℝ)) := by rw [hrpow_add]
  have hlog_nonneg : 0 ≤ (pts.length : ℝ) * Real.log (pts.length : ℝ) := by
    have : 0 ≤ Real.log (pts.length : ℝ) := Real.log_nonneg (by linarith)
    positivity
  have hmain_nonneg :
      0 ≤ (d : ℝ) ^ (ω + 1) * (pts.length : ℝ) * (st.cells.length : ℝ) := by positivity
  have hC1 : 2 / Real.log 2 ≤ C := le_max_left _ _
  have hC2 : 4 * K' * (2 : ℝ) ^ ω ≤ C := le_max_right _ _
  dsimp only
  push_cast
  have hterm2' : (1 + (st.predicateCount : ℝ)) * (S.preprocBound (d + 1) : ℝ) ≤
      (4 * K' * (2 : ℝ) ^ ω) * ((d : ℝ) ^ (ω + 1) * (pts.length : ℝ) * (st.cells.length : ℝ)) := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hterm2
  nlinarith

end Corollary1

/-! ## 4. Corollary 2 (`thm:point_location`, `main.tex:478-483`) -/

section Corollary2

/-- **Corollary 2 (`thm:point_location`, `main.tex:478-483`)**:
Given a triangulation and cell-adjugate cache `st := algBB pts hlen` of a `d`-dimensional
pointset (`d ≥ 1`, `n ≥ d + 1`, general position), with `t = st.cells.length` cells:
1. the cache occupies `O(d² t)` scalar space (`st.storageScalars = t * ((d + 1)² + 1)`),
2. every orientation predicate replacing vertex `i` of any cell `cell ∈ st.cells` by any query
   point `q ∈ ℝ^d` is evaluated exactly by `dynAdjDetQueryProg cell.adj i (homogVec q)` in
   `O(d)` arithmetic operations (`≤ 2(d + 1)`, with zero divisions), and
3. point-in-simplex membership `q ∈ conv(cell)` is decided identically by checking
   `0 ≤ (dynAdjDetQueryProg cell.adj i (homogVec q)).eval ArithDivQuery.honest * cell.det`
   across `i : Fin (d + 1)`. -/
theorem corollary_point_location :
    ∃ (queryOpBound : ℕ → ℕ) (spaceBound : ℕ → ℕ → ℕ),
      (fun d : ℕ ↦ (queryOpBound d : ℝ)) =O[atTop] (fun d : ℕ ↦ (d : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ d t : ℕ, 1 ≤ d → (spaceBound d t : ℝ) ≤ C * (d : ℝ) ^ 2 * (t : ℝ)) ∧
      (∀ {d : ℕ} (_ : 1 ≤ d) (pts : List (EuclideanSpace ℝ (Fin d)))
        (_ : pts.Nodup) (hlen : d + 1 ≤ pts.length) (_ : IsGeneralPosition pts.toFinset),
        let st := algBB pts hlen
        BBInvariant pts.toFinset st ∧
        st.storageScalars ≤ spaceBound d st.cells.length ∧
        ∀ cell ∈ st.cells, ∀ (q : EuclideanSpace ℝ (Fin d)),
          (∀ i : Fin (d + 1),
            let prog := dynAdjDetQueryProg cell.adj i (homogVec q)
            prog.eval ArithDivQuery.honest = orientationDet (Function.update cell.verts i q) ∧
            prog.countQueries ArithDivQuery.honest ≤ queryOpBound d) ∧
          (q ∈ convexHull ℝ (cell.vertexSet : Set (EuclideanSpace ℝ (Fin d))) ↔
            ∀ i : Fin (d + 1),
              0 ≤ (dynAdjDetQueryProg cell.adj i (homogVec q)).eval ArithDivQuery.honest *
                cell.det)) := by
  refine ⟨fun d ↦ 2 * (d + 1), fun d t ↦ t * CellRecord.scalarsPerCell d, ?_,
    ⟨5, by norm_num, fun d t hd ↦ ?_⟩, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ ?_⟩⟩
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith
  · have h1 := scalarsPerCell_le_mul_sq hd
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro d hd pts hnodup hlen hgp
    obtain ⟨hinv, _, _, _, _, _, _, hstor⟩ := algBB_correct hd pts hnodup hlen hgp
    refine ⟨hinv, by dsimp only; rw [hstor, CellRecord.scalarsPerCell_eq], ?_⟩
    intro cell hcell q
    rcases hinv.cells_cache cell hcell with ⟨hadj, hdet, _⟩
    have hpred : ∀ i : Fin (d + 1),
        (dynAdjDetQueryProg cell.adj i (homogVec q)).eval ArithDivQuery.honest =
          orientationDet (Function.update cell.verts i q) ∧
        (dynAdjDetQueryProg cell.adj i (homogVec q)).countQueries ArithDivQuery.honest ≤
          2 * (d + 1) := by
      intro i
      refine ⟨?_, countQueries_dynAdjDetQueryProg_le _ _ _ _⟩
      rw [hadj, eval_dynAdjDetQueryProg, ← orientationMatrix_update, det_orientationMatrix]
    refine ⟨hpred, ?_⟩
    rw [cell.coe_vertexSet,
      mem_convexHull_simplex_iff_orientationDet_mul_nonneg (hinv.cells_indep cell hcell)]
    refine forall_congr' fun i ↦ ?_
    rw [(hpred i).1, hdet]

end Corollary2

end Papers.arxiv_1206_7067
