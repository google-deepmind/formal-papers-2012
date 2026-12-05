module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, "Ascent sequences and
   3-nonnesting set partitions", arXiv:1208.1915, https://arxiv.org/abs/1208.1915. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1208_1915.TwoColExpansion

/-!
# Inverse Vacillating-to-Ascent Map `ψ'` (`arXiv:1208.1915`, Section 3.2)

This module formalizes the inverse map `ψ' : \mathcal{V}_n → A_{n+1}(210)` in Section 3.2 of
Sherry H. F. Yan, *"Ascent sequences and 3-nonnesting set partitions"* (`arXiv:1208.1915`, lines
644–671):

1. **Active step filtering**: `activeSteps n V` extracts the strictly increasing indices
   `j₀ < j₁ < … < j_{m-1} < n` where `(V(2j), V(2j+1), V(2j+2))` is non-constant, with endpoint
   profile `activeEndpoint n V` (`j_m = n`) and run lengths `psiPrimeRuns n V` summing to `n + 1`.
2. **Row-add lifting**: `psiPrimeRowAddSeq n V : RowAddBoundedSeq m 2` restores `λ^{2i+1}` via
   `addTwoColHorizStrip` whenever `V(2 j_i + 1) = V(2 j_{i+1})`, verifying properties
   `(i')`–`(iv')`.
3. **Inverse map `ψ'`**: `psiPrime n V` applies `(nSetEquivRowAddTwoColSeq m).symm`, `phiPrime m`,
   and `(ascentSequenceRunEquiv n).symm`, and `psiPrime_empty_apply` verifies the base branch
   `V = emptyVacillatingTwoColSeq n`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1208_1915.activeSteps`, `Papers.arxiv_1208_1915.activeEndpoint`,
  `Papers.arxiv_1208_1915.psiPrimeRuns`: active transition indices and recovered run lengths.
* `Papers.arxiv_1208_1915.psiPrimeRowAddSeqFun`,
  `Papers.arxiv_1208_1915.psiPrimeRowAddSeq`: lifted two-column row-add sequence `(υ^0, …,
  υ^{2m})`.
* `Papers.arxiv_1208_1915.psiPrime`, `Papers.arxiv_1208_1915.psiPrime_empty_apply`:
  well-defined inverse map `ψ' : \mathcal{V}_n → A_{n+1}(210)` and all-zeros empty-sequence case.

## Source correspondence

Source file: `main.tex` (`arXiv:1208.1915`), Section 3.2:

* Lines 644–671: `activeSteps`, `activeEndpoint`, `psiPrimeRuns`, `psiPrimeRowAddSeq`, `psiPrime`,
  `psiPrime_empty_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1208_1915

section BackwardMap

private def isActiveStepProp (n : ℕ) (V : VacillatingTwoColSeq n) (j : ℕ) : Prop :=
  ∃ _hj : j < n,
    ¬ (V.1.1 ⟨2 * j, by omega⟩ = V.1.1 ⟨2 * j + 1, by omega⟩ ∧
        V.1.1 ⟨2 * j + 1, by omega⟩ = V.1.1 ⟨2 * j + 2, by omega⟩)

/-- Increasing list of active step indices `j₀ < j₁ < … < j_{m-1} < n` where `(V(2j), V(2j+1),
V(2j+2))` is not constant (`main.tex:646–648`). -/
noncomputable def activeSteps (n : ℕ) (V : VacillatingTwoColSeq n) : List ℕ :=
  (List.range n).filter fun j ↦ @decide (isActiveStepProp n V j) (Classical.propDecidable _)

/-- Strict monotonicity of `activeSteps n V` as a `List.Pairwise (· < ·)` chain. -/
theorem activeSteps_pairwise_lt (n : ℕ) (V : VacillatingTwoColSeq n) :
    (activeSteps n V).Pairwise (· < ·) := by
  dsimp only [activeSteps]
  exact List.pairwise_lt_range.filter _

/-- Membership characterization for `activeSteps n V`. -/
theorem mem_activeSteps_iff {n : ℕ} {V : VacillatingTwoColSeq n} {j : ℕ} :
    j ∈ activeSteps n V ↔
      ∃ _hj : j < n,
        ¬ (V.1.1 ⟨2 * j, by omega⟩ = V.1.1 ⟨2 * j + 1, by omega⟩ ∧
            V.1.1 ⟨2 * j + 1, by omega⟩ = V.1.1 ⟨2 * j + 2, by omega⟩) := by
  dsimp only [activeSteps]
  rw [List.mem_filter, List.mem_range, @decide_eq_true_eq _ (Classical.propDecidable _)]
  dsimp only [isActiveStepProp]
  exact ⟨fun h ↦ h.2, fun ⟨hj, h⟩ ↦ ⟨hj, hj, h⟩⟩

/-- Augmented active endpoints `(j₀, …, j_{m-1}, j_m)` with `j_m = n` (`main.tex:648, 654`). -/
noncomputable def activeEndpoint (n : ℕ) (V : VacillatingTwoColSeq n)
    (i : Fin ((activeSteps n V).length + 1)) : ℕ :=
  if hi : i.1 < (activeSteps n V).length then (activeSteps n V)[i.1]'hi else n

/-- Evaluation of `activeEndpoint` at active index `i < (activeSteps n V).length`. -/
@[simp]
theorem activeEndpoint_of_lt {n : ℕ} (V : VacillatingTwoColSeq n)
    {i : Fin ((activeSteps n V).length + 1)} (hi : i.1 < (activeSteps n V).length) :
    activeEndpoint n V i = (activeSteps n V)[i.1]'hi := by
  simp [activeEndpoint, hi]

/-- Final endpoint `activeEndpoint n V (Fin.last m) = n` (`main.tex:654`). -/
@[simp]
theorem activeEndpoint_last {n : ℕ} (V : VacillatingTwoColSeq n) :
    activeEndpoint n V (Fin.last (activeSteps n V).length) = n := by
  simp [activeEndpoint]

/-- Every augmented endpoint lies in `[0, n]`. -/
theorem activeEndpoint_le_n {n : ℕ} (V : VacillatingTwoColSeq n)
    (i : Fin ((activeSteps n V).length + 1)) : activeEndpoint n V i ≤ n := by
  by_cases hi : i.1 < (activeSteps n V).length
  · rw [activeEndpoint_of_lt V hi]
    exact (mem_activeSteps_iff.mp (List.getElem_mem hi)).1.le
  · simp [activeEndpoint, hi]

/-- Every proper active endpoint `i < m` satisfies `activeEndpoint n V i < n`. -/
theorem activeEndpoint_lt_n {n : ℕ} (V : VacillatingTwoColSeq n)
    {i : Fin ((activeSteps n V).length + 1)} (hi : i.1 < (activeSteps n V).length) :
    activeEndpoint n V i < n := by
  rw [activeEndpoint_of_lt V hi]
  exact (mem_activeSteps_iff.mp (List.getElem_mem hi)).1

/-- Strict monotonicity `j₀ < j₁ < … < j_{m-1} < j_m = n`. -/
theorem strictMono_activeEndpoint (n : ℕ) (V : VacillatingTwoColSeq n) :
    StrictMono (activeEndpoint n V) := by
  intro a b hab
  have hlt : a.1 < b.1 := hab
  by_cases hb : b.1 < (activeSteps n V).length
  · have ha : a.1 < (activeSteps n V).length := hlt.trans hb
    rw [activeEndpoint_of_lt V ha, activeEndpoint_of_lt V hb]
    exact (List.pairwise_iff_getElem.mp (activeSteps_pairwise_lt n V)) a.1 b.1 ha hb hlt
  · have ha : a.1 < (activeSteps n V).length := by have := b.isLt; omega
    have hb_last : b = Fin.last (activeSteps n V).length :=
      Fin.ext (by have := b.isLt; simp only [Fin.val_last]; omega)
    rw [hb_last, activeEndpoint_last]
    exact activeEndpoint_lt_n V ha

/-- Run-length profile `c'₀ = j₀ + 1`, `c'_{i+1} = j_{i+1} - j_i` recovered from `V`
(`main.tex:652`). -/
noncomputable def psiPrimeRuns (n : ℕ) (V : VacillatingTwoColSeq n)
    (i : Fin ((activeSteps n V).length + 1)) : ℕ :=
  if _h0 : i.1 = 0 then
    activeEndpoint n V ⟨0, Nat.succ_pos _⟩ + 1
  else
    activeEndpoint n V i - activeEndpoint n V ⟨i.1 - 1, by omega⟩

/-- Initial run length `psiPrimeRuns n V 0 = activeEndpoint n V 0 + 1`. -/
@[simp]
theorem psiPrimeRuns_zero (n : ℕ) (V : VacillatingTwoColSeq n) :
    psiPrimeRuns n V 0 = activeEndpoint n V 0 + 1 := by
  dsimp only [psiPrimeRuns]
  rfl

/-- Subsequent run lengths `psiPrimeRuns n V i = j_i - j_{i-1}` for `i.1 ≠ 0`. -/
theorem psiPrimeRuns_of_ne_zero (n : ℕ) (V : VacillatingTwoColSeq n)
    {i : Fin ((activeSteps n V).length + 1)} (hi : i.1 ≠ 0) :
    psiPrimeRuns n V i = activeEndpoint n V i - activeEndpoint n V ⟨i.1 - 1, by omega⟩ := by
  dsimp only [psiPrimeRuns]
  exact dite_eq_right_iff.mpr fun h ↦ (hi h).elim

/-- Every recovered run length satisfies `1 ≤ psiPrimeRuns n V i`. -/
theorem one_le_psiPrimeRuns (n : ℕ) (V : VacillatingTwoColSeq n)
    (i : Fin ((activeSteps n V).length + 1)) : 1 ≤ psiPrimeRuns n V i := by
  dsimp only [psiPrimeRuns]
  split_ifs with h0
  · omega
  · have hlt : (⟨i.1 - 1, by omega⟩ : Fin ((activeSteps n V).length + 1)) < i := by
      change i.1 - 1 < i.1; omega
    have hsm := strictMono_activeEndpoint n V hlt
    omega

/-- Prefix sums of `psiPrimeRuns n V` equal `activeEndpoint n V i + 1`. -/
theorem runPrefixSum_psiPrimeRuns_succ (n : ℕ) (V : VacillatingTwoColSeq n)
    (i : Fin ((activeSteps n V).length + 1)) :
    runPrefixSum (psiPrimeRuns n V) (i.1 + 1) = activeEndpoint n V i + 1 := by
  rcases i with ⟨idx, hidx⟩
  induction idx with
  | zero =>
    rw [runPrefixSum_succ _ (Nat.succ_pos _), runPrefixSum_zero, Nat.zero_add]
    simp [psiPrimeRuns]
  | succ r ih =>
    rw [runPrefixSum_succ _ hidx, ih (Nat.lt_of_succ_lt hidx)]
    dsimp only [psiPrimeRuns]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
    have hlt : (⟨r, by omega⟩ : Fin ((activeSteps n V).length + 1)) < ⟨r + 1, hidx⟩ := by
      change r < r + 1; omega
    have hsm := strictMono_activeEndpoint n V hlt
    change activeEndpoint n V ⟨r, by omega⟩ + 1 +
        (activeEndpoint n V ⟨r + 1, hidx⟩ - activeEndpoint n V ⟨r, by omega⟩) =
      activeEndpoint n V ⟨r + 1, hidx⟩ + 1
    omega

/-- Total sum `∑ i, psiPrimeRuns n V i = n + 1` (`main.tex:655`). -/
theorem sum_psiPrimeRuns (n : ℕ) (V : VacillatingTwoColSeq n) :
    ∑ i, psiPrimeRuns n V i = n + 1 := by
  rw [← runPrefixSum_ge (psiPrimeRuns n V) (i := (activeSteps n V).length + 1) le_rfl]
  have h := runPrefixSum_psiPrimeRuns_succ n V (Fin.last (activeSteps n V).length)
  simp only [Fin.val_last, activeEndpoint_last] at h
  exact h

/-- Across any interval `[a, b)` with zero active steps, `V (2a) = V (2b)`. -/
theorem V_eq_of_forall_not_mem_activeSteps {n : ℕ} (V : VacillatingTwoColSeq n)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) (hnone : ∀ t, a ≤ t → t < b → t ∉ activeSteps n V) :
    V.1.1 ⟨2 * a, by omega⟩ = V.1.1 ⟨2 * b, by omega⟩ := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hak
    · rfl
    · have hih := ih (Nat.le_of_lt_succ hak) (Nat.le_of_lt hb) fun t ht1 ht2 ↦
        hnone t ht1 (Nat.lt_succ_of_lt ht2)
      have hk_not := hnone k (Nat.le_of_lt_succ hak) (Nat.lt_succ_self k)
      have hstep : V.1.1 ⟨2 * k, by omega⟩ = V.1.1 ⟨2 * k + 1, by omega⟩ ∧
          V.1.1 ⟨2 * k + 1, by omega⟩ = V.1.1 ⟨2 * k + 2, by omega⟩ := by
        by_contra hnot
        exact hk_not (mem_activeSteps_iff.mpr ⟨hb, hnot⟩)
      exact hih.trans (hstep.1.trans hstep.2)

/-- For any `a < b` with no active steps in `[a, b)`, `V (2a + 1) = V (2b)`. -/
theorem V_odd_eq_of_not_mem_activeSteps {n : ℕ} (V : VacillatingTwoColSeq n)
    {a b : ℕ} (hab : a < b) (hb : b ≤ n) (hnone : ∀ t, a ≤ t → t < b → t ∉ activeSteps n V) :
    V.1.1 ⟨2 * a + 1, by omega⟩ = V.1.1 ⟨2 * b, by omega⟩ := by
  have ha_not := hnone a le_rfl hab
  have hstep : V.1.1 ⟨2 * a, by omega⟩ = V.1.1 ⟨2 * a + 1, by omega⟩ ∧
      V.1.1 ⟨2 * a + 1, by omega⟩ = V.1.1 ⟨2 * a + 2, by omega⟩ := by
    by_contra hnot
    exact ha_not (mem_activeSteps_iff.mpr ⟨hab.trans_le hb, hnot⟩)
  have hrest := V_eq_of_forall_not_mem_activeSteps V (a := a + 1) (b := b) (by omega) hb
    fun t ht1 ht2 ↦ hnone t (by omega) ht2
  exact hstep.2.trans hrest

/-- Every index strictly between consecutive active endpoints is inactive. -/
theorem not_mem_activeSteps_between {n : ℕ} (V : VacillatingTwoColSeq n)
    (r : Fin ((activeSteps n V).length + 1)) {t : ℕ}
    (ht1 : runPrefixSum (psiPrimeRuns n V) r.1 ≤ t) (ht2 : t < activeEndpoint n V r) :
    t ∉ activeSteps n V := by
  intro hmem
  obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hmem
  rcases r with ⟨rval, hr_lt⟩
  rcases rval with _ | r'
  · have hlt_0 : 0 < (activeSteps n V).length := by omega
    have hle : (activeSteps n V)[0]'hlt_0 ≤ (activeSteps n V)[k]'hk_lt := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact le_rfl
      · exact ((List.pairwise_iff_getElem.mp (activeSteps_pairwise_lt n V))
          0 k hlt_0 hk_lt hk_pos).le
    have h0 : activeEndpoint n V ⟨0, hr_lt⟩ = (activeSteps n V)[0]'hlt_0 :=
      activeEndpoint_of_lt V hlt_0
    omega
  · have hr'_lt : r' < (activeSteps n V).length := by omega
    have hS : runPrefixSum (psiPrimeRuns n V) (r' + 1) =
        activeEndpoint n V ⟨r', by omega⟩ + 1 :=
      runPrefixSum_psiPrimeRuns_succ n V ⟨r', by omega⟩
    have hr'_eq : activeEndpoint n V ⟨r', by omega⟩ = (activeSteps n V)[r']'hr'_lt :=
      activeEndpoint_of_lt V hr'_lt
    dsimp only at ht1 ht2
    rw [hS, hr'_eq] at ht1
    rcases lt_or_ge r' k with hlt_k | hle_k
    · by_cases hr_succ : r' + 1 < (activeSteps n V).length
      · have hle : (activeSteps n V)[r' + 1]'hr_succ ≤ (activeSteps n V)[k]'hk_lt := by
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt_k) with heq | hlt2
          · subst heq; exact le_rfl
          · exact ((List.pairwise_iff_getElem.mp (activeSteps_pairwise_lt n V))
              (r' + 1) k hr_succ hk_lt hlt2).le
        have hs : activeEndpoint n V ⟨r' + 1, hr_lt⟩ = (activeSteps n V)[r' + 1]'hr_succ :=
          activeEndpoint_of_lt V hr_succ
        omega
      · omega
    · have hle : (activeSteps n V)[k]'hk_lt ≤ (activeSteps n V)[r']'hr'_lt := by
        rcases Nat.eq_or_lt_of_le hle_k with heq | hlt2
        · subst heq; exact le_rfl
        · exact ((List.pairwise_iff_getElem.mp (activeSteps_pairwise_lt n V))
            k r' hk_lt hr'_lt hlt2).le
      omega

/-- On every active step `j_i`, `V(2 j_i + 2) = V(2 j_{i+1})`. -/
theorem V_succ_even_eq_activeEndpoint_succ (n : ℕ) (V : VacillatingTwoColSeq n)
    (i : Fin (activeSteps n V).length) :
    V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 2, by
        have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩ =
      V.1.1 ⟨2 * activeEndpoint n V i.succ, by
        have := activeEndpoint_le_n V i.succ; omega⟩ := by
  have h1 : activeEndpoint n V i.castSucc + 1 =
      runPrefixSum (psiPrimeRuns n V) (i.1 + 1) :=
    (runPrefixSum_psiPrimeRuns_succ n V i.castSucc).symm
  have hle : activeEndpoint n V i.castSucc + 1 ≤ activeEndpoint n V i.succ := by
    have := strictMono_activeEndpoint n V (Fin.castSucc_lt_succ (i := i))
    omega
  have heq := V_eq_of_forall_not_mem_activeSteps V hle (activeEndpoint_le_n V i.succ)
    fun t ht1 ht2 ↦ not_mem_activeSteps_between V i.succ (by
      simp only [Fin.val_succ]
      rw [← h1]
      exact ht1) ht2
  convert heq using 2

/-- Underlying diagram sequence `(υ^0, …, υ^{2m})` of `psiPrime` (`main.tex:649–651`). -/
noncomputable def psiPrimeRowAddSeqFun (n : ℕ) (V : VacillatingTwoColSeq n)
    (t : Fin (2 * (activeSteps n V).length + 1)) : YoungDiagram :=
  have ht_lt := t.isLt
  if h : Even t.1 then
    let i : Fin ((activeSteps n V).length + 1) := ⟨t.1 / 2, by omega⟩
    V.1.1 ⟨2 * activeEndpoint n V i, by
      have := activeEndpoint_le_n V i; omega⟩
  else
    have hne : t.1 ≠ 2 * (activeSteps n V).length := fun he ↦ h ⟨_, by rw [he, two_mul]⟩
    let i : Fin (activeSteps n V).length := ⟨t.1 / 2, by omega⟩
    let j0 := activeEndpoint n V i.castSucc
    let j1 := activeEndpoint n V i.succ
    @ite _
      (V.1.1 ⟨2 * j0 + 1, by
          have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩ =
        V.1.1 ⟨2 * j1, by have := activeEndpoint_le_n V i.succ; omega⟩)
      (Classical.propDecidable _)
      (addTwoColHorizStrip (V.1.1 ⟨2 * j0, by
        have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩))
      (V.1.1 ⟨2 * j0 + 1, by
        have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩)

/-- Evaluation of `psiPrimeRowAddSeqFun` at even indices `2i`. -/
@[simp]
theorem psiPrimeRowAddSeqFun_even (n : ℕ) (V : VacillatingTwoColSeq n)
    (i : Fin ((activeSteps n V).length + 1)) :
    psiPrimeRowAddSeqFun n V ⟨2 * i.1, by omega⟩ =
      V.1.1 ⟨2 * activeEndpoint n V i, by have := activeEndpoint_le_n V i; omega⟩ := by
  dsimp only [psiPrimeRowAddSeqFun]
  have heven : Even (2 * i.1) := ⟨i.1, two_mul i.1⟩
  simp only [heven, ↓reduceDIte]
  exact congrArg V.1.1 (Fin.ext (by simp))

/-- Evaluation of `psiPrimeRowAddSeqFun` at odd indices `2i + 1` in the collapsed case
`V(2 j_i + 1) = V(2 j_{i+1})`. -/
theorem psiPrimeRowAddSeqFun_odd_of_eq (n : ℕ) (V : VacillatingTwoColSeq n)
    (i : Fin (activeSteps n V).length)
    (heq :
      V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 1, by
          have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩ =
        V.1.1 ⟨2 * activeEndpoint n V i.succ, by
          have := activeEndpoint_le_n V i.succ; omega⟩) :
    psiPrimeRowAddSeqFun n V ⟨2 * i.1 + 1, by omega⟩ =
      addTwoColHorizStrip (V.1.1 ⟨2 * activeEndpoint n V i.castSucc, by
        have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩) := by
  classical
  dsimp only [psiPrimeRowAddSeqFun]
  have hodd : ¬ Even (2 * i.1 + 1) := fun ⟨m, hm⟩ ↦ by omega
  simp only [hodd, ↓reduceDIte]
  have hid : (⟨(2 * i.1 + 1) / 2, by
      have := i.isLt; omega⟩ : Fin (activeSteps n V).length) = i :=
    Fin.ext (by dsimp only; omega)
  split_ifs with h
  · exact congrArg (fun k ↦ addTwoColHorizStrip (V.1.1 k)) (Fin.ext (by simp [hid]))
  · exfalso
    apply h
    convert heq using 2 <;> exact Fin.ext (by simp [hid])

/-- Evaluation of `psiPrimeRowAddSeqFun` at odd indices `2i + 1` in the uncollapsed case
`V(2 j_i + 1) ≠ V(2 j_{i+1})`. -/
theorem psiPrimeRowAddSeqFun_odd_of_ne (n : ℕ) (V : VacillatingTwoColSeq n)
    (i : Fin (activeSteps n V).length)
    (hne :
      V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 1, by
          have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩ ≠
        V.1.1 ⟨2 * activeEndpoint n V i.succ, by
          have := activeEndpoint_le_n V i.succ; omega⟩) :
    psiPrimeRowAddSeqFun n V ⟨2 * i.1 + 1, by omega⟩ =
      V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 1, by
        have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩ := by
  classical
  dsimp only [psiPrimeRowAddSeqFun]
  have hodd : ¬ Even (2 * i.1 + 1) := fun ⟨m, hm⟩ ↦ by omega
  simp only [hodd, ↓reduceDIte]
  have hid : (⟨(2 * i.1 + 1) / 2, by
      have := i.isLt; omega⟩ : Fin (activeSteps n V).length) = i :=
    Fin.ext (by dsimp only; omega)
  split_ifs with h
  · exfalso
    apply hne
    convert h using 2 <;> exact Fin.ext (by simp [hid])
  · exact congrArg V.1.1 (Fin.ext (by simp [hid]))

private lemma isRowAddSeq_psiPrimeRowAddSeqFun (n : ℕ) (V : VacillatingTwoColSeq n) :
    IsRowAddSeq (activeSteps n V).length (psiPrimeRowAddSeqFun n V) := by
  have hV := (YoungDiagram.isVacillatingSeq_iff n V.1.1).mp V.1.2
  refine isRowAddSeq_iff.mpr ⟨?_, ?_, fun i ↦ ?_⟩
  · have h0 : (0 : Fin (2 * (activeSteps n V).length + 1)) =
        ⟨2 * (0 : Fin ((activeSteps n V).length + 1)).1, by omega⟩ := Fin.ext rfl
    rw [h0, psiPrimeRowAddSeqFun_even]
    have hnone : ∀ t, 0 ≤ t → t < activeEndpoint n V 0 → t ∉ activeSteps n V :=
      fun t ht1 ht2 ↦ not_mem_activeSteps_between V 0 (by simp) ht2
    have heq := V_eq_of_forall_not_mem_activeSteps V (Nat.zero_le _)
      (activeEndpoint_le_n V 0) hnone
    rw [← heq]
    exact hV.1
  · have hlast : Fin.last (2 * (activeSteps n V).length) =
        ⟨2 * (Fin.last (activeSteps n V).length : Fin ((activeSteps n V).length + 1)).1,
          by omega⟩ := Fin.ext (by simp)
    rw [hlast, psiPrimeRowAddSeqFun_even]
    have hfin : (⟨2 * activeEndpoint n V (Fin.last (activeSteps n V).length),
        by have := activeEndpoint_le_n V (Fin.last (activeSteps n V).length); omega⟩ :
        Fin (2 * n + 1)) = Fin.last (2 * n) := by
      ext; simp [activeEndpoint_last]
    rw [hfin]
    exact hV.2.1
  · have h20 : (⟨2 * i.1, by omega⟩ : Fin (2 * (activeSteps n V).length + 1)) =
        ⟨2 * i.castSucc.1, by omega⟩ := Fin.ext rfl
    have h22 : (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * (activeSteps n V).length + 1)) =
        ⟨2 * i.succ.1, by simp only [Fin.val_succ]; omega⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [h20, h22, psiPrimeRowAddSeqFun_even, psiPrimeRowAddSeqFun_even]
    have hj_lt := activeEndpoint_lt_n V (i := i.castSucc) i.isLt
    have hj_mem : activeEndpoint n V i.castSucc ∈ activeSteps n V := by
      rw [activeEndpoint_of_lt V i.isLt]
      exact List.getElem_mem i.isLt
    have hj_act := (mem_activeSteps_iff.mp hj_mem).2
    have hlink := V_succ_even_eq_activeEndpoint_succ n V i
    have hvac := hV.2.2 ⟨activeEndpoint n V i.castSucc, hj_lt⟩
    dsimp only at hvac
    by_cases heq :
        V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 1, by omega⟩ =
          V.1.1 ⟨2 * activeEndpoint n V i.succ, by
            have := activeEndpoint_le_n V i.succ; omega⟩
    · rw [psiPrimeRowAddSeqFun_odd_of_eq n V i heq]
      have hneq : V.1.1 ⟨2 * activeEndpoint n V i.castSucc, by omega⟩ ≠
          V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 1, by omega⟩ := by
        intro hbad
        apply hj_act
        refine ⟨hbad, ?_⟩
        rw [heq, ← hlink]
      have hsingle : YoungDiagram.IsSingleSquareAdd
          (V.1.1 ⟨2 * activeEndpoint n V i.castSucc, by omega⟩)
          (V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 1, by omega⟩) := by
        rcases YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp hvac.1 with h1 | h1
        · exact (hneq h1.symm).elim
        · exact h1
      rw [← heq]
      refine ⟨interlacedBy_addTwoColHorizStrip (V.2 _), ?_⟩
      exact isSingleSquareAdd_addTwoColHorizStrip (V.2 _) (V.2 _) hsingle
    · rw [psiPrimeRowAddSeqFun_odd_of_ne n V i heq]
      refine ⟨hvac.1.interlacedBy, ?_⟩
      have hvac2 : YoungDiagram.IsAddAtMostOne
          (V.1.1 ⟨2 * activeEndpoint n V i.succ, by
            have := activeEndpoint_le_n V i.succ; omega⟩)
          (V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 1, by omega⟩) := by
        rw [← hlink]
        exact hvac.2
      rcases YoungDiagram.isAddAtMostOne_iff_eq_or_isSingleSquareAdd.mp hvac2 with h1 | h1
      · exact (heq h1).elim
      · exact h1

/-- Lifted two-column row-add sequence `(υ^0, …, υ^{2m}) : RowAddBoundedSeq m 2` associated to
`V : VacillatingTwoColSeq n`. -/
noncomputable def psiPrimeRowAddSeq (n : ℕ) (V : VacillatingTwoColSeq n) :
    RowAddBoundedSeq (activeSteps n V).length 2 :=
  ⟨⟨psiPrimeRowAddSeqFun n V, isRowAddSeq_psiPrimeRowAddSeqFun n V⟩, fun t ↦ by
    rcases Nat.even_or_odd' t.1 with ⟨r, hr | hr⟩
    · have hr_lt : r < (activeSteps n V).length + 1 := by have := t.isLt; omega
      have hfin : t = ⟨2 * (⟨r, hr_lt⟩ : Fin ((activeSteps n V).length + 1)).1,
          by omega⟩ := Fin.ext hr
      change (psiPrimeRowAddSeqFun n V t).rowLen 0 ≤ 2
      rw [hfin, psiPrimeRowAddSeqFun_even]
      exact V.2 _
    · have hr_lt : r < (activeSteps n V).length := by have := t.isLt; omega
      let i : Fin (activeSteps n V).length := ⟨r, hr_lt⟩
      have hfin : t = ⟨2 * i.1 + 1, by omega⟩ := Fin.ext hr
      change (psiPrimeRowAddSeqFun n V t).rowLen 0 ≤ 2
      rw [hfin]
      by_cases heq :
          V.1.1 ⟨2 * activeEndpoint n V i.castSucc + 1, by
              have := activeEndpoint_lt_n V (i := i.castSucc) i.isLt; omega⟩ =
            V.1.1 ⟨2 * activeEndpoint n V i.succ, by
              have := activeEndpoint_le_n V i.succ; omega⟩
      · rw [psiPrimeRowAddSeqFun_odd_of_eq n V i heq]
        exact rowLen_zero_addTwoColHorizStrip_le _
      · rw [psiPrimeRowAddSeqFun_odd_of_ne n V i heq]
        exact V.2 _⟩

/-- Underlying diagram function of `psiPrimeRowAddSeq n V`. -/
@[simp]
theorem psiPrimeRowAddSeq_apply_coe (n : ℕ) (V : VacillatingTwoColSeq n)
    (t : Fin (2 * (activeSteps n V).length + 1)) :
    (psiPrimeRowAddSeq n V).1.1 t = psiPrimeRowAddSeqFun n V t := by
  rfl

/-- Inverse map `ψ' : \mathcal{V}_n → A_{n+1}(210)` of Theorem 3.6. -/
noncomputable def psiPrime (n : ℕ) (V : VacillatingTwoColSeq n) :
    {x : Combinatorics.AscentSequence (n + 1) // x.Avoids210} :=
  let m := (activeSteps n V).length
  let prim := phiPrime m ((nSetEquivRowAddTwoColSeq m).symm (psiPrimeRowAddSeq n V))
  let x := (Combinatorics.ascentSequenceRunEquiv n).symm
    ⟨⟨m, prim.1, psiPrimeRuns n V⟩, one_le_psiPrimeRuns n V, sum_psiPrimeRuns n V⟩
  ⟨x, by
    rw [← Combinatorics.avoids210_ascentSequenceRunEquiv_iff, Equiv.apply_symm_apply]
    exact prim.2⟩

/-- Explicit run-expansion formula for `(psiPrime n V).1`. -/
theorem psiPrime_apply_coe (n : ℕ) (V : VacillatingTwoColSeq n) :
    (psiPrime n V).1 =
      (Combinatorics.ascentSequenceRunEquiv n).symm
        ⟨⟨(activeSteps n V).length,
          (phiPrime (activeSteps n V).length
            ((nSetEquivRowAddTwoColSeq (activeSteps n V).length).symm
              (psiPrimeRowAddSeq n V))).1,
          psiPrimeRuns n V⟩,
          one_le_psiPrimeRuns n V, sum_psiPrimeRuns n V⟩ := by
  rfl

/-- Run-length decomposition of `(psiPrime n V).1`. -/
@[simp]
theorem ascentSequenceRunEquiv_psiPrime (n : ℕ) (V : VacillatingTwoColSeq n) :
    Combinatorics.ascentSequenceRunEquiv n (psiPrime n V).1 =
      ⟨⟨(activeSteps n V).length,
        (phiPrime (activeSteps n V).length
          ((nSetEquivRowAddTwoColSeq (activeSteps n V).length).symm
            (psiPrimeRowAddSeq n V))).1,
        psiPrimeRuns n V⟩,
        one_le_psiPrimeRuns n V, sum_psiPrimeRuns n V⟩ :=
  (Combinatorics.ascentSequenceRunEquiv n).apply_symm_apply _

/-- When `V = emptyVacillatingTwoColSeq n`, `psiPrime n V` is the all-zeros ascent sequence
(`main.tex:645`). -/
theorem psiPrime_empty_apply (n : ℕ) (i : Fin (n + 1)) :
    (psiPrime n (emptyVacillatingTwoColSeq n)).1 i = 0 := by
  have hact : activeSteps n (emptyVacillatingTwoColSeq n) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro j hj
    obtain ⟨_, hnot⟩ := mem_activeSteps_iff.mp hj
    apply hnot
    simp [emptyVacillatingTwoColSeq_apply_coe]
  have hm : (activeSteps n (emptyVacillatingTwoColSeq n)).length = 0 := by rw [hact]; rfl
  let V := emptyVacillatingTwoColSeq n
  let m := (activeSteps n V).length
  let prim := phiPrime m ((nSetEquivRowAddTwoColSeq m).symm (psiPrimeRowAddSeq n V))
  have hx_list : (psiPrime n V).1.toList =
      Combinatorics.expandRunsFin prim.1 (psiPrimeRuns n V) :=
    Combinatorics.ascentSequenceRunEquiv_symm_toList n
      ⟨⟨m, prim.1, psiPrimeRuns n V⟩, one_le_psiPrimeRuns n V, sum_psiPrimeRuns n V⟩
  have hm0 : ∀ {k : ℕ} (hk : k = 0)
      (u : Combinatorics.PrimitiveAscentSequence (k + 1)) (c : Fin (k + 1) → ℕ)
      (hc : ∑ j, c j = n + 1),
      Combinatorics.expandRunsFin u c = List.replicate (n + 1) 0 := by
    intro k hk u c hc
    subst hk
    have h0 : u 0 = 0 := by
      rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
        Combinatorics.AscentSequence.apply_eq_getElem]
      exact u.isAscentSequence.getElem_zero (by rw [u.length_toList]; omega)
    have hc0 : c 0 = n + 1 := by simpa using hc
    rw [Combinatorics.expandRunsFin_def]
    simp [List.finRange_succ, h0, hc0]
  have hrep := hx_list.trans (hm0 hm prim.1 (psiPrimeRuns n V) (sum_psiPrimeRuns n V))
  rw [Combinatorics.AscentSequence.apply_eq_getElem (psiPrime n V).1 i]
  have hi_lt : i.1 < n + 1 := i.isLt
  have hget : (psiPrime n V).1.toList[i.1]'(by rw [(psiPrime n V).1.length_toList]; exact hi_lt) =
      (List.replicate (n + 1) 0)[i.1]'(by simp [hi_lt]) := by
    congr 1
  rw [hget, List.getElem_replicate]

end BackwardMap

end Papers.arxiv_1208_1915
