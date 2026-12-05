module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Cardona, Arnau Mir, Francesc
   Rossello, "The expected value under the Yule model of the squared path-difference distance",
   arXiv:1203.2503 (v1), https://arxiv.org/abs/1203.2503v1. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1203_2503.TreeRecursions

import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Expected Squared Path-Difference Distance under the Yule Model

This module formalizes the main results of Cardona, Mir, and Rosselló (`arXiv:1203.2503v1`),
deriving Proposition `prop:EN2` relating $\mathbb{E}_Y[N_n^2]$ to $\mathbb{E}_Y[D_n^{(2)}]$
and $\mathbb{E}_Y[D_n]$, and Theorem `th:main` giving the closed-form Yule expectation of the
squared path-difference distance on phylogenetic trees with $N = n + 1$ leaves (`1 ≤ n`, i.e.,
$N \ge 2$). It also verifies exact evaluations on $N = 1, 2, 3$ leaves (including direct
enumeration on the three trees of `PhylogeneticTree 2`) and provides the counterexample for the
summation-index misprint in $S^{(2)}(T)$ in the appendix of the source preprint. All results
are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1203_2503

private theorem ratCast_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    ((∑ x ∈ s, f x : ℚ) : ℝ) = ∑ x ∈ s, (f x : ℝ) :=
  map_sum (Rat.castHom ℝ) f s

/-! ### 1. Expected Squared Path-Difference Distance and Expected Total Path Distance -/

/-- Exact rational squared path-difference distance
$d_\nu(T_1, T_2)^2 = \sum_{1 \le i < j \le n + 1} (d_{T_1}(i, j) - d_{T_2}(i, j))^2$
between two phylogenetic trees of order `n`. -/
@[expose] def pathDiffSqRat {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : ℚ :=
  ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
    ((T₁.leafDist i j : ℚ) - (T₂.leafDist i j : ℚ)) ^ 2

/-- Definitional unfolding of `pathDiffSqRat`. -/
theorem pathDiffSqRat_def {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    pathDiffSqRat T₁ T₂ =
      ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        ((T₁.leafDist i j : ℚ) - (T₂.leafDist i j : ℚ)) ^ 2 :=
  rfl

/-- Casting `pathDiffSqRat` to `ℝ` equals `PhylogeneticTree.pathDiffSq`. -/
theorem pathDiffSq_eq_cast {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    T₁.pathDiffSq T₂ = (pathDiffSqRat T₁ T₂ : ℝ) := by
  rw [PhylogeneticTree.pathDiffSq_def, pathDiffSqRat_def]
  simp only [ratCast_sum, Rat.cast_pow, Rat.cast_sub, Rat.cast_natCast]

/-- Exact rational expected squared path-difference distance $\mathbb{E}_Y[N_{n+1}^2]$ on
phylogenetic trees with $N = n + 1$ leaves under the Yule model. -/
@[expose] def expectedPathDiffSqRat (n : ℕ) : ℚ :=
  ∑ T₁ : PhylogeneticTree n, ∑ T₂ : PhylogeneticTree n,
    pathDiffSqRat T₁ T₂ * T₁.yuleProb * T₂.yuleProb

/-- Definitional unfolding of `expectedPathDiffSqRat`. -/
theorem expectedPathDiffSqRat_def (n : ℕ) :
    expectedPathDiffSqRat n =
      ∑ T₁ : PhylogeneticTree n, ∑ T₂ : PhylogeneticTree n,
        pathDiffSqRat T₁ T₂ * T₁.yuleProb * T₂.yuleProb :=
  rfl

/-- Expected squared path-difference distance $\mathbb{E}_Y[N_{n+1}^2]$ over `ℝ` on phylogenetic
trees with $N = n + 1$ leaves under the Yule model. -/
@[expose] def expectedPathDiffSq (n : ℕ) : ℝ :=
  ∑ T₁ : PhylogeneticTree n, ∑ T₂ : PhylogeneticTree n,
    T₁.pathDiffSq T₂ * (T₁.yuleProb : ℝ) * (T₂.yuleProb : ℝ)

/-- Definitional unfolding of `expectedPathDiffSq`. -/
theorem expectedPathDiffSq_def (n : ℕ) :
    expectedPathDiffSq n =
      ∑ T₁ : PhylogeneticTree n, ∑ T₂ : PhylogeneticTree n,
        T₁.pathDiffSq T₂ * (T₁.yuleProb : ℝ) * (T₂.yuleProb : ℝ) :=
  rfl

/-- Casting `expectedPathDiffSqRat` to `ℝ` equals `expectedPathDiffSq`. -/
theorem expectedPathDiffSq_eq_cast (n : ℕ) :
    expectedPathDiffSq n = (expectedPathDiffSqRat n : ℝ) := by
  rw [expectedPathDiffSq_def, expectedPathDiffSqRat_def]
  simp only [ratCast_sum, Rat.cast_mul, pathDiffSq_eq_cast]

/-- The expected squared path-difference distance is always nonnegative. -/
theorem expectedPathDiffSq_nonneg (n : ℕ) : 0 ≤ expectedPathDiffSq n := by
  rw [expectedPathDiffSq_def]
  refine Finset.sum_nonneg fun T₁ _ ↦ Finset.sum_nonneg fun T₂ _ ↦ ?_
  have h1 := PhylogeneticTree.pathDiffSq_nonneg T₁ T₂
  have h2 : (0 : ℝ) ≤ (T₁.yuleProb : ℝ) := Rat.cast_nonneg.mpr (le_of_lt T₁.yuleProb_pos)
  have h3 : (0 : ℝ) ≤ (T₂.yuleProb : ℝ) := Rat.cast_nonneg.mpr (le_of_lt T₂.yuleProb_pos)
  positivity

/-- Expected total pairwise path distance $\mathbb{E}_Y[D_{n+1}]$ on phylogenetic trees with
$N = n + 1$ leaves under the Yule model. -/
@[expose] def expectedTotalLeafDist (n : ℕ) : ℚ :=
  ∑ T : PhylogeneticTree n, (T.totalLeafDist : ℚ) * T.yuleProb

/-- Definitional unfolding of `expectedTotalLeafDist`. -/
theorem expectedTotalLeafDist_def (n : ℕ) :
    expectedTotalLeafDist n = ∑ T : PhylogeneticTree n, (T.totalLeafDist : ℚ) * T.yuleProb :=
  rfl

/-- Closed-form Yule expectation of $D_{n+1}$:
$\mathbb{E}_Y[D_N] = 2 N (N + 1) H_N - 4 N^2$ for $N = n + 1$. -/
theorem expectedTotalLeafDist_eq (n : ℕ) :
    expectedTotalLeafDist n =
      2 * ((n + 1 : ℚ)) * ((n + 2 : ℚ)) * harmonic (n + 1) - 4 * ((n + 1 : ℚ)) ^ 2 :=
  PhylogeneticTree.expectedTotalLeafDist n

/-- `ℝ`-cast formula for `expectedTotalLeafDist`. -/
theorem expectedTotalLeafDist_real_eq (n : ℕ) :
    ∑ T : PhylogeneticTree n, (T.totalLeafDist : ℝ) * (T.yuleProb : ℝ) =
      2 * ((n + 1 : ℝ)) * ((n + 2 : ℝ)) * (harmonic (n + 1) : ℝ) -
        4 * ((n + 1 : ℝ)) ^ 2 := by
  have h := congrArg (Rat.cast (K := ℝ)) (expectedTotalLeafDist_eq n)
  rw [expectedTotalLeafDist_def, ratCast_sum] at h
  push_cast at h
  exact h

/-! ### 2. Private Summation Helpers -/

private theorem sum_pairs_one_rat (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (n + 1), ∑ _j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·), (1 : ℚ) =
      (Nat.choose (n + 1) 2 : ℚ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 2 ∉ Finset.Icc 1 (m + 1) := by simp
    rw [hins, Finset.sum_insert hnot]
    have hempty : (insert (m + 2) (Finset.Icc 1 (m + 1))).filter (m + 2 < ·) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc, Finset.notMem_empty,
        iff_false]
      omega
    rw [hempty, Finset.sum_empty, zero_add]
    have hsub : ∑ i ∈ Finset.Icc 1 (m + 1),
        ∑ _j ∈ (insert (m + 2) (Finset.Icc 1 (m + 1))).filter (i < ·), (1 : ℚ) =
        ∑ i ∈ Finset.Icc 1 (m + 1),
          ((∑ _j ∈ (Finset.Icc 1 (m + 1)).filter (i < ·), (1 : ℚ)) + 1) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_Icc.mp hi
      have hf : (insert (m + 2) (Finset.Icc 1 (m + 1))).filter (i < ·) =
          insert (m + 2) ((Finset.Icc 1 (m + 1)).filter (i < ·)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnf : m + 2 ∉ (Finset.Icc 1 (m + 1)).filter (i < ·) := by simp
      rw [hf, Finset.sum_insert hnf, add_comm]
    rw [hsub, Finset.sum_add_distrib, ih, Finset.sum_const, Nat.card_Icc]
    have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub1, nsmul_eq_mul, mul_one, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
    push_cast
    ring

private theorem sum_pairs_const_rat (n : ℕ) (c : ℚ) :
    ∑ i ∈ Finset.Icc 1 (n + 1), ∑ _j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·), c =
      (Nat.choose (n + 1) 2 : ℚ) * c := by
  have h1 : ∀ i, ∑ _j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·), c =
      (∑ _j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·), (1 : ℚ)) * c := fun i ↦ by
    rw [Finset.sum_mul]
    simp
  simp_rw [h1, ← Finset.sum_mul, sum_pairs_one_rat]

private theorem sum_tree_pairs_swap {n : ℕ}
    (f : PhylogeneticTree n → PhylogeneticTree n → ℕ → ℕ → ℚ) :
    ∑ T₁ : PhylogeneticTree n, ∑ T₂ : PhylogeneticTree n,
      ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        f T₁ T₂ i j =
    ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
      ∑ T₁ : PhylogeneticTree n, ∑ T₂ : PhylogeneticTree n, f T₁ T₂ i j := by
  have h1 : ∀ T₁ : PhylogeneticTree n,
      ∑ T₂ : PhylogeneticTree n,
        ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
          f T₁ T₂ i j =
      ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        ∑ T₂ : PhylogeneticTree n, f T₁ T₂ i j := fun T₁ ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private theorem sum_tree_swap {n : ℕ} (f : PhylogeneticTree n → ℕ → ℕ → ℚ) :
    ∑ T : PhylogeneticTree n,
      ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        f T i j =
    ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
      ∑ T : PhylogeneticTree n, f T i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

private theorem expectedTotalLeafDist_eq_choose_mul_pair (n : ℕ) :
    expectedTotalLeafDist n =
      (Nat.choose (n + 1) 2 : ℚ) *
        ∑ T : PhylogeneticTree n, (T.leafDist 1 2 : ℚ) * T.yuleProb := by
  rw [expectedTotalLeafDist_def]
  have hrew : ∀ T : PhylogeneticTree n, (T.totalLeafDist : ℚ) * T.yuleProb =
      ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        (T.leafDist i j : ℚ) * T.yuleProb := fun T ↦ by
    rw [PhylogeneticTree.totalLeafDist_def, BinaryTreeShape.totalLeafDist_def,
      T.toFinset_leafLabels]
    simp only [Nat.cast_sum, Finset.sum_mul, PhylogeneticTree.leafDist_def]
  simp_rw [hrew]
  rw [sum_tree_swap]
  have hpair : ∀ i ∈ Finset.Icc 1 (n + 1),
      ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        ∑ T : PhylogeneticTree n, (T.leafDist i j : ℚ) * T.yuleProb =
      ∑ _j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        ∑ T : PhylogeneticTree n, (T.leafDist 1 2 : ℚ) * T.yuleProb := by
    intro i hi
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hjIcc := Finset.mem_Icc.mp hj'.1
    exact PhylogeneticTree.sum_leafDist_yuleProb_eq n hi'.1 hj'.2 hjIcc.2
  rw [Finset.sum_congr rfl hpair, sum_pairs_const_rat]

/-! ### 3. Proposition `prop:EN2` and Theorem `th:main` -/

/-- Exact rational form of Proposition `prop:EN2`: for $N = n + 1 \ge 2$ (`1 ≤ n`),
$\mathbb{E}_Y[N_N^2] = 2 \big(\mathbb{E}_Y[D_N^{(2)}] - \mathbb{E}_Y[D_N]^2 / \binom{N}{2}\big)$. -/
theorem expectedPathDiffSqRat_eq_sub_sq {n : ℕ} (hn : 1 ≤ n) :
    expectedPathDiffSqRat n =
      2 * (expectedTotalLeafDistSq n -
        expectedTotalLeafDist n ^ 2 / (Nat.choose (n + 1) 2 : ℚ)) := by
  rw [expectedPathDiffSqRat_def]
  have hpull : ∀ T₁ T₂ : PhylogeneticTree n,
      pathDiffSqRat T₁ T₂ * T₁.yuleProb * T₂.yuleProb =
        ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
          ((T₁.leafDist i j : ℚ) - (T₂.leafDist i j : ℚ)) ^ 2 *
            T₁.yuleProb * T₂.yuleProb := by
    intro T₁ T₂
    rw [pathDiffSqRat_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [hpull]
  rw [sum_tree_pairs_swap]
  let c : ℚ := ∑ T : PhylogeneticTree n, (T.leafDist 1 2 : ℚ) * T.yuleProb
  have hterm : ∀ i ∈ Finset.Icc 1 (n + 1),
      ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        ∑ T₁ : PhylogeneticTree n, ∑ T₂ : PhylogeneticTree n,
          ((T₁.leafDist i j : ℚ) - (T₂.leafDist i j : ℚ)) ^ 2 *
            T₁.yuleProb * T₂.yuleProb =
      ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        (2 * (∑ T : PhylogeneticTree n, (T.leafDist i j : ℚ) ^ 2 * T.yuleProb) -
          2 * c ^ 2) := by
    intro i hi
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hjIcc := Finset.mem_Icc.mp hj'.1
    have hexp : ∀ T₁ T₂ : PhylogeneticTree n,
        ((T₁.leafDist i j : ℚ) - (T₂.leafDist i j : ℚ)) ^ 2 * T₁.yuleProb * T₂.yuleProb =
          ((T₁.leafDist i j : ℚ) ^ 2 * T₁.yuleProb) * T₂.yuleProb +
            T₁.yuleProb * ((T₂.leafDist i j : ℚ) ^ 2 * T₂.yuleProb) -
            2 * ((T₁.leafDist i j : ℚ) * T₁.yuleProb) *
              ((T₂.leafDist i j : ℚ) * T₂.yuleProb) := fun _ _ ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, PhylogeneticTree.sum_yuleProb_eq_one, mul_one, one_mul]
    have hsym := PhylogeneticTree.sum_leafDist_yuleProb_eq n hi'.1 hj'.2 hjIcc.2
    rw [← Finset.mul_sum, hsym]
    change _ - 2 * c * c = _
    ring
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.sum_sub_distrib]
  have hD2 : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
      2 * ∑ T : PhylogeneticTree n, (T.leafDist i j : ℚ) ^ 2 * T.yuleProb =
      2 * expectedTotalLeafDistSq n := by
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [← sum_tree_swap, expectedTotalLeafDistSq_def]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [totalLeafDistSq_def, totalLeafDistSqShape_def, T.toFinset_leafLabels]
    simp only [Nat.cast_sum, Nat.cast_pow, Finset.sum_mul, PhylogeneticTree.leafDist_def]
  have hc_sum : ∑ i ∈ Finset.Icc 1 (n + 1), ∑ _j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
      (2 * c ^ 2) = 2 * (Nat.choose (n + 1) 2 : ℚ) * c ^ 2 := by
    rw [sum_pairs_const_rat]
    ring
  rw [hD2, hc_sum, expectedTotalLeafDist_eq_choose_mul_pair]
  have hch : (Nat.choose (n + 1) 2 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  field_simp [hch]
  ring

/-- Proposition `prop:EN2` over `ℝ` in terms of $\mathbb{E}_Y[D_N^{(2)}]$ and the raw
expectation $\mathbb{E}_Y[D_N]$ on $N = n + 1 \ge 2$ leaves (`1 ≤ n`). -/
theorem expectedPathDiffSq_eq_sub_sq_raw {n : ℕ} (hn : 1 ≤ n) :
    expectedPathDiffSq n =
      2 * ((expectedTotalLeafDistSq n : ℝ) -
        (∑ T : PhylogeneticTree n, (T.totalLeafDist : ℝ) * (T.yuleProb : ℝ)) ^ 2 /
          (Nat.choose (n + 1) 2 : ℝ)) := by
  have h := congrArg (Rat.cast (K := ℝ)) (expectedPathDiffSqRat_eq_sub_sq hn)
  rw [← expectedPathDiffSq_eq_cast, expectedTotalLeafDist_def] at h
  push_cast at h
  rw [ratCast_sum] at h
  push_cast at h
  exact h

/-- Proposition `prop:EN2` over `ℝ` with $\mathbb{E}_Y[D_N]$ evaluated in closed form on
$N = n + 1 \ge 2$ leaves (`1 ≤ n`). -/
theorem expectedPathDiffSq_eq_sub_sq {n : ℕ} (hn : 1 ≤ n) :
    expectedPathDiffSq n =
      2 * ((expectedTotalLeafDistSq n : ℝ) -
        ((2 * ((n + 1 : ℝ)) * ((n + 2 : ℝ)) * (harmonic (n + 1) : ℝ) -
          4 * ((n + 1 : ℝ)) ^ 2) ^ 2) / ((Nat.choose (n + 1) 2 : ℝ))) := by
  rw [expectedPathDiffSq_eq_sub_sq_raw hn, expectedTotalLeafDist_real_eq]

/-- Exact rational form of Theorem `th:main`: for $N = n + 1 \ge 2$ (`1 ≤ n`),
$\mathbb{E}_Y[N_N^2] = \frac{2N}{N - 1}\big(2(N^2 + 24N + 7)H_N + 13N^2 - 46N + 1 -
16(N + 1)H_N^2 - 8(N^2 - 1)H_N^{(2)}\big)$. -/
theorem expectedPathDiffSqRat_eq {n : ℕ} (hn : 1 ≤ n) :
    expectedPathDiffSqRat n =
      (2 * ((n + 1 : ℚ)) / (n : ℚ)) *
        (2 * (((n + 1 : ℚ)) ^ 2 + 24 * ((n + 1 : ℚ)) + 7) * harmonic (n + 1) +
          13 * ((n + 1 : ℚ)) ^ 2 - 46 * ((n + 1 : ℚ)) + 1 -
          16 * ((n + 1 : ℚ) + 1) * harmonic (n + 1) ^ 2 -
          8 * (((n + 1 : ℚ)) ^ 2 - 1) * harmonicSq (n + 1)) := by
  rw [expectedPathDiffSqRat_eq_sub_sq hn, expectedTotalLeafDistSq_eq n,
    expectedTotalLeafDist_eq n]
  have hch : (Nat.choose (n + 1) 2 : ℚ) = ((n + 1 : ℚ)) * (n : ℚ) / 2 := by
    have hnat : Nat.choose (n + 1) 2 * 2 = (n + 1) * n := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (n + 1)).two_dvd
    have hq : (Nat.choose (n + 1) 2 : ℚ) * 2 = ((n + 1 : ℚ)) * (n : ℚ) := by
      exact_mod_cast hnat
    linarith
  rw [hch]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℚ)) ≠ 0 := by positivity
  field_simp [hn0, hn1]
  ring

/-- Theorem `th:main` over `ℝ`: for $N = n + 1 \ge 2$ (`1 ≤ n`),
$\mathbb{E}_Y[N_N^2] = \frac{2N}{N - 1}\big(2(N^2 + 24N + 7)H_N + 13N^2 - 46N + 1 -
16(N + 1)H_N^2 - 8(N^2 - 1)H_N^{(2)}\big)$. -/
theorem expectedPathDiffSq_eq {n : ℕ} (hn : 1 ≤ n) :
    expectedPathDiffSq n =
      (2 * ((n + 1 : ℝ)) / (n : ℝ)) *
        (2 * (((n + 1 : ℝ)) ^ 2 + 24 * ((n + 1 : ℝ)) + 7) * (harmonic (n + 1) : ℝ) +
          13 * ((n + 1 : ℝ)) ^ 2 - 46 * ((n + 1 : ℝ)) + 1 -
          16 * ((n + 1 : ℝ) + 1) * (harmonic (n + 1) : ℝ) ^ 2 -
          8 * (((n + 1 : ℝ)) ^ 2 - 1) * (harmonicSq (n + 1) : ℝ)) := by
  have h := congrArg (Rat.cast (K := ℝ)) (expectedPathDiffSqRat_eq hn)
  rw [← expectedPathDiffSq_eq_cast] at h
  push_cast at h
  exact h

/-! ### 4. Boundary Case ($N = 1$) and Concrete Evaluations ($N = 2, 3$) -/

/-- On a single leaf ($N = 1$, `n = 0`), the expected squared path-difference distance is `0`. -/
@[simp]
theorem expectedPathDiffSqRat_zero : expectedPathDiffSqRat 0 = 0 := by
  rw [expectedPathDiffSqRat_def, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton, pathDiffSqRat_def]
  simp

/-- On a single leaf ($N = 1$, `n = 0`), the real-valued expected squared path-difference
distance is `0`. -/
@[simp]
theorem expectedPathDiffSq_zero : expectedPathDiffSq 0 = 0 := by
  rw [expectedPathDiffSq_eq_cast, expectedPathDiffSqRat_zero, Rat.cast_zero]

/-- On two leaves ($N = 2$, `n = 1`), the exact rational expected squared path-difference
distance is `0` directly from the definition on the unique two-leaf tree. -/
theorem expectedPathDiffSqRat_one : expectedPathDiffSqRat 1 = 0 := by
  rw [expectedPathDiffSqRat_def, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton, pathDiffSqRat_def]
  simp

/-- On two leaves ($N = 2$, `n = 1`), the closed-form Theorem `th:main` also evaluates to `0`. -/
theorem expectedPathDiffSqRat_one_from_formula : expectedPathDiffSqRat 1 = 0 := by
  rw [expectedPathDiffSqRat_eq (le_refl 1)]
  simp only [Nat.cast_one, harmonic_succ, harmonic_zero, harmonicSq_succ, harmonicSq_zero]
  norm_num

/-- On two leaves ($N = 2$, `n = 1`), the expected squared path-difference distance is `0`. -/
@[simp]
theorem expectedPathDiffSq_one : expectedPathDiffSq 1 = 0 := by
  rw [expectedPathDiffSq_eq_cast, expectedPathDiffSqRat_one, Rat.cast_zero]

/-- On three leaves ($N = 3$, `n = 2`), Theorem `th:main` evaluates to `4 / 3`. -/
theorem expectedPathDiffSqRat_two : expectedPathDiffSqRat 2 = 4 / 3 := by
  rw [expectedPathDiffSqRat_eq (by omega)]
  simp only [Nat.cast_ofNat, harmonic_succ, harmonic_zero, harmonicSq_succ, harmonicSq_zero]
  norm_num

/-- On three leaves ($N = 3$, `n = 2`), the real-valued expected squared path-difference
distance evaluates to `4 / 3`. -/
theorem expectedPathDiffSq_two : expectedPathDiffSq 2 = 4 / 3 := by
  rw [expectedPathDiffSq_eq_cast, expectedPathDiffSqRat_two]
  norm_num

private def treeThreeOne : PhylogeneticTree 2 :=
  ⟨.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3)), by decide⟩

private def treeThreeTwo : PhylogeneticTree 2 :=
  ⟨.branch (.branch (.leaf 1) (.leaf 3)) (.leaf 2), by decide⟩

private def treeThreeThree : PhylogeneticTree 2 :=
  ⟨.branch (.branch (.leaf 1) (.leaf 2)) (.leaf 3), by decide⟩

private theorem phylogeneticTree_two_eq_cases (T : PhylogeneticTree 2) :
    T = treeThreeOne ∨ T = treeThreeTwo ∨ T = treeThreeThree := by
  have hcan := T.isCanonical
  have hperm := T.leafLabels_perm
  have hbr := T.numBranches_eq
  cases hval : T.val with
  | leaf a =>
    rw [hval, BinaryTreeShape.numBranches_leaf] at hbr
    omega
  | branch l r =>
    rw [hval, BinaryTreeShape.numBranches_branch] at hbr
    rcases Nat.eq_zero_or_pos l.numBranches with hl0 | hlpos
    · rcases (BinaryTreeShape.numBranches_eq_zero_iff l).mp hl0 with ⟨a, rfl⟩
      have hr1 : r.numBranches = 1 := by omega
      cases r with
      | leaf _ =>
        rw [BinaryTreeShape.numBranches_leaf] at hr1
        omega
      | branch rl rr =>
        rw [BinaryTreeShape.numBranches_branch] at hr1
        rcases (BinaryTreeShape.numBranches_eq_zero_iff rl).mp (by omega) with ⟨b, rfl⟩
        rcases (BinaryTreeShape.numBranches_eq_zero_iff rr).mp (by omega) with ⟨c, rfl⟩
        rw [hval] at hcan hperm
        simp only [BinaryTreeShape.isCanonical_branch_iff, BinaryTreeShape.minLabel_leaf,
          BinaryTreeShape.minLabel_branch, BinaryTreeShape.isCanonical_leaf, and_true,
          true_and] at hcan
        simp only [BinaryTreeShape.leafLabels_branch, BinaryTreeShape.leafLabels_leaf,
          List.cons_append] at hperm
        have ha : a ∈ [1, 2, 3] := hperm.subset (by simp)
        have hb : b ∈ [1, 2, 3] := hperm.subset (by simp)
        have hc : c ∈ [1, 2, 3] := hperm.subset (by simp)
        have hlt_ab : a < b := lt_of_lt_of_le hcan.1 (min_le_left b c)
        have hlt_bc : b < c := hcan.2
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb hc
        obtain ⟨rfl, rfl, rfl⟩ : a = 1 ∧ b = 2 ∧ c = 3 := by omega
        left
        ext
        exact hval
    · have hl1 : l.numBranches = 1 := by omega
      rcases (BinaryTreeShape.numBranches_eq_zero_iff r).mp (by omega) with ⟨c, rfl⟩
      cases l with
      | leaf _ =>
        rw [BinaryTreeShape.numBranches_leaf] at hl1
        omega
      | branch ll lr =>
        rw [BinaryTreeShape.numBranches_branch] at hl1
        rcases (BinaryTreeShape.numBranches_eq_zero_iff ll).mp (by omega) with ⟨a, rfl⟩
        rcases (BinaryTreeShape.numBranches_eq_zero_iff lr).mp (by omega) with ⟨b, rfl⟩
        rw [hval] at hcan hperm
        simp only [BinaryTreeShape.isCanonical_branch_iff, BinaryTreeShape.minLabel_leaf,
          BinaryTreeShape.minLabel_branch, BinaryTreeShape.isCanonical_leaf, and_true] at hcan
        simp only [BinaryTreeShape.leafLabels_branch, BinaryTreeShape.leafLabels_leaf,
          List.cons_append] at hperm
        have ha : a ∈ [1, 2, 3] := hperm.subset (by simp)
        have hb : b ∈ [1, 2, 3] := hperm.subset (by simp)
        have hc : c ∈ [1, 2, 3] := hperm.subset (by simp)
        have hlt_ab : a < b := hcan.2
        rw [min_eq_left (le_of_lt hlt_ab)] at hcan
        have hlt_ac : a < c := hcan.1
        have hne_bc : b ≠ c := fun h ↦ by
          subst h
          have hnodup := hperm.nodup_iff.mpr (by decide : ([1, 2, 3] : List ℕ).Nodup)
          simp at hnodup
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb hc
        rcases (by omega : a = 1 ∧ ((b = 3 ∧ c = 2) ∨ (b = 2 ∧ c = 3))) with
          ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · right; left; ext; exact hval
        · right; right; ext; exact hval

/-- Direct-enumeration verification on the three phylogenetic trees of `PhylogeneticTree 2`
($N = 3$ leaves) confirming `expectedPathDiffSqRat 2 = 4 / 3` directly from the definition,
matching Theorem `th:main`. -/
theorem expectedPathDiffSqRat_two_direct :
    ∑ T₁ : PhylogeneticTree 2, ∑ T₂ : PhylogeneticTree 2,
      pathDiffSqRat T₁ T₂ * T₁.yuleProb * T₂.yuleProb = 4 / 3 := by
  have huniv : (Finset.univ : Finset (PhylogeneticTree 2)) =
      {treeThreeOne, treeThreeTwo, treeThreeThree} := by
    ext T
    simpa [Finset.mem_insert, Finset.mem_singleton] using phylogeneticTree_two_eq_cases T
  have h12 : treeThreeOne ≠ treeThreeTwo := by decide
  have h13 : treeThreeOne ≠ treeThreeThree := by decide
  have h23 : treeThreeTwo ≠ treeThreeThree := by decide
  have hsum_fn : ∀ f : PhylogeneticTree 2 → ℚ,
      ∑ T : PhylogeneticTree 2, f T =
        f treeThreeOne + f treeThreeTwo + f treeThreeThree := fun f ↦ by
    rw [huniv, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
    ring
  rw [hsum_fn]
  simp_rw [hsum_fn]
  have hp1 : treeThreeOne.val.yuleInternalProd = 2 := by decide
  have hp2 : treeThreeTwo.val.yuleInternalProd = 2 := by decide
  have hp3 : treeThreeThree.val.yuleInternalProd = 2 := by decide
  have hf3 : Nat.factorial 3 = 6 := rfl
  have hy1 : treeThreeOne.yuleProb = 1 / 3 := by
    rw [PhylogeneticTree.yuleProb_def, hp1, hf3]; norm_num
  have hy2 : treeThreeTwo.yuleProb = 1 / 3 := by
    rw [PhylogeneticTree.yuleProb_def, hp2, hf3]; norm_num
  have hy3 : treeThreeThree.yuleProb = 1 / 3 := by
    rw [PhylogeneticTree.yuleProb_def, hp3, hf3]; norm_num
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hp : ∀ T₁ T₂ : PhylogeneticTree 2,
      pathDiffSqRat T₁ T₂ =
        ((T₁.leafDist 1 2 : ℚ) - (T₂.leafDist 1 2 : ℚ)) ^ 2 +
          ((T₁.leafDist 1 3 : ℚ) - (T₂.leafDist 1 3 : ℚ)) ^ 2 +
          ((T₁.leafDist 2 3 : ℚ) - (T₂.leafDist 2 3 : ℚ)) ^ 2 := fun T₁ T₂ ↦ by
    rw [pathDiffSqRat_def, hIcc]
    simp [Finset.filter_insert, Finset.filter_singleton]
  simp_rw [hp]
  have d112 : treeThreeOne.leafDist 1 2 = 3 := by decide
  have d113 : treeThreeOne.leafDist 1 3 = 3 := by decide
  have d123 : treeThreeOne.leafDist 2 3 = 2 := by decide
  have d212 : treeThreeTwo.leafDist 1 2 = 3 := by decide
  have d213 : treeThreeTwo.leafDist 1 3 = 2 := by decide
  have d223 : treeThreeTwo.leafDist 2 3 = 3 := by decide
  have d312 : treeThreeThree.leafDist 1 2 = 2 := by decide
  have d313 : treeThreeThree.leafDist 1 3 = 3 := by decide
  have d323 : treeThreeThree.leafDist 2 3 = 3 := by decide
  rw [hy1, hy2, hy3, d112, d113, d123, d212, d213, d223, d312, d313, d323]
  norm_num

/-! ### 5. Erratum Counterexample for the Misprinted $S^{(2)}(T)$ Definition -/

/-- Literal formula printed in `main.tex` line 364, which
erroneously sums $\delta_T(i)^2$ over $1 \le i < j \le n + 1$ instead of $\sum_{i=1}^{n+1}
\delta_T(i)^2$. -/
@[expose] def sackinSqMisprint {n : ℕ} (T : PhylogeneticTree n) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (n + 1), ∑ _j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·), T.leafDepth i ^ 2

/-- Definitional unfolding of `sackinSqMisprint`. -/
theorem sackinSqMisprint_def {n : ℕ} (T : PhylogeneticTree n) :
    sackinSqMisprint T =
      ∑ i ∈ Finset.Icc 1 (n + 1),
        ∑ _j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·), T.leafDepth i ^ 2 :=
  rfl

/-- On the unique two-leaf tree `default : PhylogeneticTree 1`, the misprinted formula evaluates
to `1`, whereas `sackinSq` evaluates to `2`. -/
theorem sackinSqMisprint_default_one : sackinSqMisprint (default : PhylogeneticTree 1) = 1 := by
  rw [sackinSqMisprint_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  have h1 : (default : PhylogeneticTree 1).leafDepth 1 = 1 := by decide
  have h2 : (default : PhylogeneticTree 1).leafDepth 2 = 1 := by decide
  simp [Finset.filter_insert, Finset.filter_singleton, h1, h2]

/-- On the unique two-leaf tree `default : PhylogeneticTree 1`, the true squared Sackin index
is `2`. -/
theorem sackinSq_default_one : sackinSq (default : PhylogeneticTree 1) = 2 := by
  rw [sackinSq_def, sackinSqShape_def, PhylogeneticTree.val_default_one]
  decide

/-- Counterexample on `PhylogeneticTree 1` ($N = 2$ leaves) refuting the literal summation index
in `main.tex` line 364. -/
theorem sackinSqMisprint_counterexample_one :
    ∃ T : PhylogeneticTree 1, sackinSqMisprint T ≠ sackinSq T :=
  ⟨default, by rw [sackinSqMisprint_default_one, sackinSq_default_one]; decide⟩

/-- The Yule expectation of `sackinSqMisprint` on `PhylogeneticTree 1` is `1`, disagreeing with
`expectedSackinSq 1 = 2` from Proposition `EY:S2`. -/
theorem expected_sackinSqMisprint_one_ne :
    (∑ T : PhylogeneticTree 1, (sackinSqMisprint T : ℚ) * T.yuleProb) ≠ expectedSackinSq 1 := by
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hdef : (Inhabited.default : PhylogeneticTree 1) = default := rfl
  rw [hdef, PhylogeneticTree.yuleProb_one, sackinSqMisprint_default_one, expectedSackinSq_eq]
  simp only [Nat.cast_one, harmonic_succ, harmonic_zero, harmonicSq_succ, harmonicSq_zero]
  norm_num

/-- Counterexample on `PhylogeneticTree 2` ($N = 3$ leaves) where `sackinSqMisprint` evaluates
to `6` while `sackinSq` evaluates to `9`. -/
theorem sackinSqMisprint_counterexample_two :
    ∃ T : PhylogeneticTree 2, sackinSqMisprint T ≠ sackinSq T := by
  refine ⟨treeThreeOne, ?_⟩
  have hm : sackinSqMisprint treeThreeOne = 6 := by
    rw [sackinSqMisprint_def]
    have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
    have d1 : treeThreeOne.leafDepth 1 = 1 := by decide
    have d2 : treeThreeOne.leafDepth 2 = 2 := by decide
    have d3 : treeThreeOne.leafDepth 3 = 2 := by decide
    rw [hIcc]
    simp [Finset.filter_insert, Finset.filter_singleton, d1, d2, d3]
  have hs : sackinSq treeThreeOne = 9 := by
    rw [sackinSq_def, sackinSqShape_def]
    decide
  rw [hm, hs]
  decide

end Papers.arxiv_1203_2503
