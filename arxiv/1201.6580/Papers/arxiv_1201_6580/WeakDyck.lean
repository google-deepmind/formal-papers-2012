module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Stackable and queueable
   permutations", arXiv:1201.6580, https://arxiv.org/abs/1201.6580v1. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics
public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Weak Dyck Paths, Peak Reductions, Peakless Bijection, and Permutation Set-Size Paths

Weak Dyck paths of order `n`, their canonical identification with grounded Motzkin paths of total
up-plus-level count `n`, height profiles, aggregate storage fees, local peak-replacement and
peak-swapping cost reductions, peakless weak Dyck paths and their Catalan-enumerated bijection
with standard Dyck words of semilength `n`, and the canonical peakless weak Dyck set-size path of
an arbitrary permutation together with its left-to-right maxima fiber characterization, formalized
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1201_6580.IsWeakDyckSteps`, `Papers.arxiv_1201_6580.WeakDyckPath`,
  `Papers.arxiv_1201_6580.weakDyckPathEquivMotzkinPath`,
  `Papers.arxiv_1201_6580.instFintypeWeakDyckPath`: weak Dyck paths of order `n` and their
  equivalence with grounded `Combinatorics.MotzkinPath` paths having `n` up-or-level steps.
- `Papers.arxiv_1201_6580.stepHeight`, `Papers.arxiv_1201_6580.WeakDyckPath.height`,
  `Papers.arxiv_1201_6580.stepStorageFee`, `Papers.arxiv_1201_6580.WeakDyckPath.storageFee`,
  `Papers.arxiv_1201_6580.isWeakDyckSteps_replace_peak_level`,
  `Papers.arxiv_1201_6580.stepStorageFee_replace_peak_level`,
  `Papers.arxiv_1201_6580.isWeakDyckSteps_swap_peak_of_pos_height`,
  `Papers.arxiv_1201_6580.stepStorageFee_swap_peak_of_pos_height`: height profiles, aggregate
  storage fees, and strict storage-fee reductions under peak collapse and positive-height peak
  inversion.
- `Papers.arxiv_1201_6580.IsPeaklessSteps`, `Papers.arxiv_1201_6580.WeakDyckPath.IsPeakless`,
  `Papers.arxiv_1201_6580.PeaklessWeakDyckPath`, `Papers.arxiv_1201_6580.dyckPeakCount`,
  `Papers.arxiv_1201_6580.dyckStepsCollapsePeaks`,
  `Papers.arxiv_1201_6580.motzkinStepsExpandLevel`,
  `Papers.arxiv_1201_6580.dyckWordEquivPeaklessWeakDyckPath`,
  `Papers.arxiv_1201_6580.card_peaklessWeakDyckPath`: peakless weak Dyck paths, peak collapse
  and level expansion between `{U, D}*` and `{up, level, down}*`, bijection with `DyckWord`s of
  semilength `n`, and enumeration by `catalan n`.
- `Papers.arxiv_1201_6580.setPathStepsAux`, `Papers.arxiv_1201_6580.setPathSteps`,
  `Papers.arxiv_1201_6580.setPath`, `Papers.arxiv_1201_6580.setWatermark`,
  `Papers.arxiv_1201_6580.count_level_setPathSteps`,
  `Papers.arxiv_1201_6580.SameLmaxData`,
  `Papers.arxiv_1201_6580.setPath_eq_iff_sameLmaxData`: canonical set-size peakless weak Dyck
  path of any permutation `σ : Equiv.Perm (Fin n)`, watermark characterization of left-to-right
  maxima, level-step count equal to `σ.lmax`, and equality of `setPath` iff two permutations share
  the same left-to-right maximum positions and values.

## Source correspondence

- `knuth.tex` (`arXiv:1201.6580v1`):
  - Section 3 ("One example") and Section 4 ("An exercise rated 'M28'"): Dyck paths of length
    `2n`, peak collapse replacing `(1, 1), (1, -1)` by `(1, 0)`, weak Dyck paths, peakless weak
    Dyck paths, and Catalan enumeration (`IsWeakDyckSteps`, `WeakDyckPath`, `IsPeaklessSteps`,
    `PeaklessWeakDyckPath`, `dyckStepsCollapsePeaks`, `motzkinStepsExpandLevel`,
    `dyckWordEquivPeaklessWeakDyckPath`, `card_peaklessWeakDyckPath`).
  - Section 5 ("An exercise rated '00'"): aggregate time in storage / storage fee minimization,
    local peak reductions, record-setting (left-to-right maximum) elements transferred directly,
    and the set-size record associating a unique peakless weak Dyck path to every permutation
    (`stepHeight`, `stepStorageFee`, `stepStorageFee_replace_peak_level`,
    `stepStorageFee_swap_peak_of_pos_height`, `setPath`, `count_level_setPathSteps`,
    `SameLmaxData`, `setPath_eq_iff_sameLmaxData`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_6580

/-! ### 1. Weak Dyck paths of order `n` and `MotzkinPath` bridge -/

@[simp] private lemma count_motzkinStep_cons (a x : Combinatorics.MotzkinStep)
    (t : List Combinatorics.MotzkinStep) :
    (a :: t).count x = (if a = x then 1 else 0) + t.count x := by
  cases a <;> cases x <;> simp <;> omega

private lemma take_append_add_len {α : Type*} (l₁ l₂ : List α) (k : ℕ) :
    (l₁ ++ l₂).take (l₁.length + k) = l₁ ++ l₂.take k := by
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma count_motzkinStep_sum (s : List Combinatorics.MotzkinStep) :
    s.count .up + s.count .level + s.count .down = s.length := by
  induction s with
  | nil => rfl
  | cons a t ih => cases a <;> simp <;> omega

private lemma forall_prefix_count_down_le_iff (s : List Combinatorics.MotzkinStep) :
    (∀ i : ℕ, (s.take i).count .down ≤ (s.take i).count .up) ↔
      ∀ i : Fin (s.length + 1), (s.take i.val).count .down ≤ (s.take i.val).count .up :=
  ⟨fun h i ↦ h i.val, fun h i ↦ if hi : i < s.length + 1 then h ⟨i, hi⟩ else by
    simpa [List.take_of_length_le (by omega : s.length ≤ i)] using
      h ⟨s.length, Nat.lt_succ_self _⟩⟩

/-- Predicate asserting that `s` is the step sequence of a weak Dyck path of order `n`: `s` has
equal total counts of `.up` and `.down` steps, every prefix of `s` has at least as many `.up`
steps as `.down` steps, and the total number of `.up` and `.level` steps equals `n`. -/
def IsWeakDyckSteps (n : ℕ) (s : List Combinatorics.MotzkinStep) : Prop :=
  s.count .up = s.count .down ∧
    (∀ i : ℕ, (s.take i).count .down ≤ (s.take i).count .up) ∧
    s.count .up + s.count .level = n

/-- Definitional unfolding of `IsWeakDyckSteps`. -/
theorem isWeakDyckSteps_def (n : ℕ) (s : List Combinatorics.MotzkinStep) :
    IsWeakDyckSteps n s =
      (s.count .up = s.count .down ∧
        (∀ i : ℕ, (s.take i).count .down ≤ (s.take i).count .up) ∧
        s.count .up + s.count .level = n) := rfl

/-- Characterization of `IsWeakDyckSteps` in terms of step counts and prefix dominance. -/
@[simp, grind =] theorem isWeakDyckSteps_iff (n : ℕ) (s : List Combinatorics.MotzkinStep) :
    IsWeakDyckSteps n s ↔
      s.count .up = s.count .down ∧
        (∀ i : ℕ, (s.take i).count .down ≤ (s.take i).count .up) ∧
        s.count .up + s.count .level = n := Iff.rfl

/-- Computable decidability of `IsWeakDyckSteps`. -/
instance instDecidableIsWeakDyckSteps (n : ℕ) (s : List Combinatorics.MotzkinStep) :
    Decidable (IsWeakDyckSteps n s) :=
  decidable_of_iff
    (s.count .up = s.count .down ∧
      (∀ i : Fin (s.length + 1), (s.take i.val).count .down ≤ (s.take i.val).count .up) ∧
      s.count .up + s.count .level = n)
    (by rw [isWeakDyckSteps_iff, forall_prefix_count_down_le_iff])

/-- The empty step list is a weak Dyck path of order `0`. -/
theorem isWeakDyckSteps_nil : IsWeakDyckSteps 0 [] := by simp

/-- A step list is a weak Dyck path of order `0` if and only if it is empty. -/
theorem isWeakDyckSteps_zero_iff (s : List Combinatorics.MotzkinStep) :
    IsWeakDyckSteps 0 s ↔ s = [] := by
  refine ⟨fun ⟨h1, _, h3⟩ ↦ List.eq_nil_of_length_eq_zero ?_, fun h ↦ h ▸ isWeakDyckSteps_nil⟩
  have hsum := count_motzkinStep_sum s; omega

/-- In a weak Dyck path of order `n`, the `.down` and `.level` counts sum to `n`. -/
theorem IsWeakDyckSteps.count_down_add_level {n : ℕ} {s : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n s) : s.count .down + s.count .level = n := h.1 ▸ h.2.2

/-- The length of a weak Dyck path of order `n` equals `n` plus its number of `.down` steps. -/
theorem IsWeakDyckSteps.length_eq {n : ℕ} {s : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n s) : s.length = n + s.count .down := by
  have hsum := count_motzkinStep_sum s; have hup := h.2.2; omega

/-- Every weak Dyck path of order `n` has length at least `n`. -/
theorem IsWeakDyckSteps.le_length {n : ℕ} {s : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n s) : n ≤ s.length := by have := h.length_eq; omega

/-- Every weak Dyck path of order `n` has length at most `2 * n`. -/
theorem IsWeakDyckSteps.length_le_two_mul {n : ℕ} {s : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n s) : s.length ≤ 2 * n := by
  have := h.length_eq; have := h.count_down_add_level; omega

/-- A weak Dyck path of order `n`, represented as a Motzkin step list satisfying
`IsWeakDyckSteps n`. -/
abbrev WeakDyckPath (n : ℕ) : Type :=
  { s : List Combinatorics.MotzkinStep // IsWeakDyckSteps n s }

/-- Build a `Combinatorics.MotzkinPath` from a Motzkin step list `s` starting at height `j` and
ending at height `l`. -/
def motzkinPathOfSteps :
    (s : List Combinatorics.MotzkinStep) → (j l : ℕ) →
    (∀ i : ℕ, (s.take i).count .down ≤ j + (s.take i).count .up) →
    j + s.count .up = l + s.count .down →
    Combinatorics.MotzkinPath s.length j l
  | [], j, l, _, hl => (by simpa using hl : j = l) ▸ Combinatorics.MotzkinPath.nil j
  | .up :: t, j, l, hpref, hl =>
    Combinatorics.MotzkinPath.cons .up (Combinatorics.MotzkinStep.nextHeight?_up j)
      (motzkinPathOfSteps t (j + 1) l
        (fun i ↦ by have h1 := hpref (i + 1); simp at h1; omega) (by simp at hl; omega))
  | .level :: t, j, l, hpref, hl =>
    Combinatorics.MotzkinPath.cons .level (Combinatorics.MotzkinStep.nextHeight?_level j)
      (motzkinPathOfSteps t j l
        (fun i ↦ by have h1 := hpref (i + 1); simp at h1; omega) (by simpa using hl))
  | .down :: _, 0, _, hpref, _ => False.elim (by have h1 := hpref 1; simp at h1)
  | .down :: t, j + 1, l, hpref, hl =>
    Combinatorics.MotzkinPath.cons .down (Combinatorics.MotzkinStep.nextHeight?_down_succ j)
      (motzkinPathOfSteps t j l
        (fun i ↦ by have h1 := hpref (i + 1); simp at h1; omega) (by simp at hl; omega))

private lemma ofFn_step_cons {p j k l : ℕ} (a : Combinatorics.MotzkinStep)
    (ha : a.nextHeight? j = some k) (tail : Combinatorics.MotzkinPath p k l) :
    List.ofFn (Combinatorics.MotzkinPath.cons a ha tail).step = a :: List.ofFn tail.step := by
  rw [List.ofFn_succ, Combinatorics.MotzkinPath.step_cons_zero]
  exact congrArg (a :: ·)
    (congrArg List.ofFn (funext fun i ↦ Combinatorics.MotzkinPath.step_cons_succ a ha tail i))

private lemma ofFn_step_motzkinPathOfSteps :
    ∀ (s : List Combinatorics.MotzkinStep) (j l : ℕ)
      (hpref : ∀ i : ℕ, (s.take i).count .down ≤ j + (s.take i).count .up)
      (hl : j + s.count .up = l + s.count .down),
      List.ofFn (motzkinPathOfSteps s j l hpref hl).step = s
  | [], _, _, _, _ => by simp [motzkinPathOfSteps]
  | .up :: t, j, l, hpref, hl => by
    rw [motzkinPathOfSteps, ofFn_step_cons, ofFn_step_motzkinPathOfSteps]
  | .level :: t, j, l, hpref, hl => by
    rw [motzkinPathOfSteps, ofFn_step_cons, ofFn_step_motzkinPathOfSteps]
  | .down :: _, 0, _, hpref, _ => False.elim (by have h1 := hpref 1; simp at h1)
  | .down :: t, j + 1, l, hpref, hl => by
    rw [motzkinPathOfSteps, ofFn_step_cons, ofFn_step_motzkinPathOfSteps]

private lemma motzkinPath_counts {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    (∀ i : ℕ, ((List.ofFn ω.step).take i).count .down ≤
        j + ((List.ofFn ω.step).take i).count .up) ∧
      j + (List.ofFn ω.step).count .up = l + (List.ofFn ω.step).count .down := by
  induction ω with
  | nil j => simp
  | @cons p j k l a ha tail ih =>
    rw [ofFn_step_cons]; rcases ih with ⟨ih_pref, ih_eq⟩
    cases a with
    | up =>
      obtain rfl : j + 1 = k := Option.some.inj ha
      refine ⟨fun i ↦ ?_, by simp only [count_motzkinStep_cons, ↓reduceIte, reduceCtorEq]; omega⟩
      cases i with
      | zero => simp
      | succ i' =>
        have := ih_pref i'
        simp only [List.take_succ_cons, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq]; omega
    | level =>
      obtain rfl : j = k := Option.some.inj ha
      refine ⟨fun i ↦ ?_, by simp only [count_motzkinStep_cons, reduceCtorEq, ↓reduceIte]; omega⟩
      cases i with
      | zero => simp
      | succ i' =>
        have := ih_pref i'
        simp only [List.take_succ_cons, count_motzkinStep_cons, reduceCtorEq, ↓reduceIte]; omega
    | down =>
      cases j with
      | zero => simp at ha
      | succ j' =>
        obtain rfl : j' = k := Option.some.inj ha
        refine ⟨fun i ↦ ?_, by simp only [count_motzkinStep_cons, ↓reduceIte, reduceCtorEq]; omega⟩
        cases i with
        | zero => simp
        | succ i' =>
          have := ih_pref i'
          simp only [List.take_succ_cons, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq]; omega

private lemma motzkinPath_heq_of_ofFn_eq {p q : ℕ} {ω₁ : Combinatorics.MotzkinPath p 0 0}
    {ω₂ : Combinatorics.MotzkinPath q 0 0} (h : List.ofFn ω₁.step = List.ofFn ω₂.step) :
    HEq ω₁ ω₂ := by
  have hpq : p = q := by simpa only [List.length_ofFn] using congrArg List.length h
  subst hpq; rw [heq_eq_eq]
  exact Combinatorics.MotzkinPath.step_injective (List.ofFn_injective h)

/-- Canonical equivalence between weak Dyck paths of order `n` and grounded Motzkin paths of
length at most `2 * n` from height `0` to height `0` whose `.up` and `.level` step counts sum
to `n`. -/
def weakDyckPathEquivMotzkinPath (n : ℕ) :
    WeakDyckPath n ≃
      { pm : Σ p : Fin (2 * n + 1), Combinatorics.MotzkinPath p.val 0 0 //
        (List.ofFn pm.2.step).count .up + (List.ofFn pm.2.step).count .level = n } where
  toFun w :=
    ⟨⟨⟨w.1.length, Nat.lt_succ_of_le w.2.length_le_two_mul⟩,
        motzkinPathOfSteps w.1 0 0 (fun i ↦ by simpa using w.2.2.1 i) (by simpa using w.2.1)⟩,
      by dsimp only; rw [ofFn_step_motzkinPathOfSteps]; exact w.2.2.2⟩
  invFun pm :=
    ⟨List.ofFn pm.1.2.step, by
      have hc := motzkinPath_counts pm.1.2
      exact ⟨by simpa using hc.2, fun i ↦ by simpa using hc.1 i, pm.2⟩⟩
  left_inv w := by exact Subtype.ext (ofFn_step_motzkinPathOfSteps _ _ _ _ _)
  right_inv pm := by
    exact Subtype.ext (Sigma.ext (Fin.ext List.length_ofFn)
      (motzkinPath_heq_of_ofFn_eq (ofFn_step_motzkinPathOfSteps _ _ _ _ _)))

/-- The length component of `weakDyckPathEquivMotzkinPath n w` equals `w.1.length`. -/
@[simp, grind =] theorem weakDyckPathEquivMotzkinPath_fst_val {n : ℕ} (w : WeakDyckPath n) :
    (weakDyckPathEquivMotzkinPath n w).1.1.val = w.1.length := rfl

/-- The step list of the Motzkin path `weakDyckPathEquivMotzkinPath n w` recovers `w.1`. -/
@[simp, grind =] theorem ofFn_step_weakDyckPathEquivMotzkinPath {n : ℕ} (w : WeakDyckPath n) :
    List.ofFn (weakDyckPathEquivMotzkinPath n w).1.2.step = w.1 := by
  exact ofFn_step_motzkinPathOfSteps _ _ _ _ _

/-- Applying `(weakDyckPathEquivMotzkinPath n).symm` extracts `List.ofFn pm.1.2.step`. -/
@[simp, grind =] theorem weakDyckPathEquivMotzkinPath_symm_coe {n : ℕ}
    (pm : { pm : Σ p : Fin (2 * n + 1), Combinatorics.MotzkinPath p.val 0 0 //
      (List.ofFn pm.2.step).count .up + (List.ofFn pm.2.step).count .level = n }) :
    ((weakDyckPathEquivMotzkinPath n).symm pm).1 = List.ofFn pm.1.2.step := rfl

/-- Computable `Fintype` instance on `WeakDyckPath n`, transported across
`weakDyckPathEquivMotzkinPath`. -/
instance instFintypeWeakDyckPath (n : ℕ) : Fintype (WeakDyckPath n) :=
  Fintype.ofEquiv _ (weakDyckPathEquivMotzkinPath n).symm

/-! ### 2. Height profile, aggregate storage fee, and local peak reductions -/

/-- Height at step index `t` of a Motzkin step list `s`, defined as the excess of `.up` steps over
`.down` steps in `s.take t`. -/
def stepHeight (s : List Combinatorics.MotzkinStep) (t : ℕ) : ℕ :=
  (s.take t).count .up - (s.take t).count .down

/-- Definitional unfolding of `stepHeight`. -/
theorem stepHeight_def (s : List Combinatorics.MotzkinStep) (t : ℕ) :
    stepHeight s t = (s.take t).count .up - (s.take t).count .down := rfl

/-- The height at time `0` of any step list is `0`. -/
@[simp, grind =] theorem stepHeight_zero (s : List Combinatorics.MotzkinStep) :
    stepHeight s 0 = 0 := by simp [stepHeight_def]

/-- The height of the empty step list at any time `t` is `0`. -/
@[simp, grind =] theorem stepHeight_nil (t : ℕ) : stepHeight [] t = 0 := by simp [stepHeight_def]

/-- Beyond `s.length`, `stepHeight s t` stabilizes at `s.count .up - s.count .down`. -/
theorem stepHeight_of_length_le (s : List Combinatorics.MotzkinStep) {t : ℕ} (ht : s.length ≤ t) :
    stepHeight s t = s.count .up - s.count .down := by
  rw [stepHeight_def, List.take_of_length_le ht]

/-- Stepping across `.up` at index `t < s.length` increases `stepHeight` by `1` whenever `.down`
does not exceed `.up` on `s.take t`. -/
theorem stepHeight_succ_of_getElem_up {s : List Combinatorics.MotzkinStep} {t : ℕ}
    (ht : t < s.length) (hdom : (s.take t).count .down ≤ (s.take t).count .up)
    (hs : s[t] = .up) : stepHeight s (t + 1) = stepHeight s t + 1 := by
  rw [stepHeight_def, stepHeight_def, List.take_add_one, List.getElem?_eq_getElem ht, hs]
  simp; omega

/-- Stepping across `.level` at index `t < s.length` leaves `stepHeight` unchanged. -/
theorem stepHeight_succ_of_getElem_level {s : List Combinatorics.MotzkinStep} {t : ℕ}
    (ht : t < s.length) (hs : s[t] = .level) : stepHeight s (t + 1) = stepHeight s t := by
  rw [stepHeight_def, stepHeight_def, List.take_add_one, List.getElem?_eq_getElem ht, hs]; simp

/-- Stepping across `.down` at index `t < s.length` subtracts `1` from `stepHeight`. -/
theorem stepHeight_succ_of_getElem_down {s : List Combinatorics.MotzkinStep} {t : ℕ}
    (ht : t < s.length) (hs : s[t] = .down) : stepHeight s (t + 1) = stepHeight s t - 1 := by
  rw [stepHeight_def, stepHeight_def, List.take_add_one, List.getElem?_eq_getElem ht, hs]
  simp; omega

/-- Stepping across `.down` at index `t < s.length` satisfies
`stepHeight s (t + 1) + 1 = stepHeight s t` when `s.take (t + 1)` has at least as many `.up`
steps as `.down` steps. -/
theorem stepHeight_succ_add_one_of_getElem_down {s : List Combinatorics.MotzkinStep} {t : ℕ}
    (ht : t < s.length) (hdom : (s.take (t + 1)).count .down ≤ (s.take (t + 1)).count .up)
    (hs : s[t] = .down) : stepHeight s (t + 1) + 1 = stepHeight s t := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, hs] at hdom; simp at hdom
  rw [stepHeight_succ_of_getElem_down ht hs, stepHeight_def]; omega

private lemma motzkinPath_height_eq_add_sub {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l)
    (t : Fin (p + 1)) :
    ω.height t =
      j + ((List.ofFn ω.step).take t.val).count .up -
        ((List.ofFn ω.step).take t.val).count .down := by
  induction ω with
  | nil j => rw [Combinatorics.MotzkinPath.height_nil]; simp
  | @cons p j k l a ha tail ih =>
    refine Fin.cases (by rw [Combinatorics.MotzkinPath.height_cons_zero]; simp) (fun i ↦ ?_) t
    rw [Combinatorics.MotzkinPath.height_cons_succ, ih i, ofFn_step_cons, Fin.val_succ,
      List.take_succ_cons]
    have hdom := (motzkinPath_counts tail).1 i.val
    cases a with
    | up => obtain rfl : j + 1 = k := Option.some.inj ha; simp; omega
    | level => obtain rfl : j = k := Option.some.inj ha; simp
    | down =>
      cases j with
      | zero => simp at ha
      | succ j' => obtain rfl : j' = k := Option.some.inj ha; simp; omega

/-- For any grounded Motzkin path `ω : Combinatorics.MotzkinPath p 0 0`, its `MotzkinPath.height`
at `t : Fin (p + 1)` equals `stepHeight (List.ofFn ω.step) t.val`. -/
theorem motzkinPath_height_eq_stepHeight {p : ℕ} (ω : Combinatorics.MotzkinPath p 0 0)
    (t : Fin (p + 1)) : ω.height t = stepHeight (List.ofFn ω.step) t.val := by
  rw [motzkinPath_height_eq_add_sub, zero_add, stepHeight_def]

/-- Height profile of a weak Dyck path `w` at time `t`. -/
def WeakDyckPath.height {n : ℕ} (w : WeakDyckPath n) (t : ℕ) : ℕ := stepHeight w.1 t

/-- Definitional unfolding of `WeakDyckPath.height`. -/
theorem WeakDyckPath.height_def {n : ℕ} (w : WeakDyckPath n) (t : ℕ) :
    w.height t = stepHeight w.1 t := rfl

/-- Every weak Dyck path starts at height `0`. -/
@[simp, grind =] theorem WeakDyckPath.height_zero {n : ℕ} (w : WeakDyckPath n) :
    w.height 0 = 0 := stepHeight_zero w.1

/-- Beyond `w.1.length`, a weak Dyck path has height `0`. -/
theorem WeakDyckPath.height_of_length_le {n : ℕ} (w : WeakDyckPath n) {t : ℕ}
    (ht : w.1.length ≤ t) : w.height t = 0 := by
  rw [WeakDyckPath.height_def, stepHeight_of_length_le w.1 ht, w.2.1, Nat.sub_self]

/-- Every weak Dyck path ends at height `0` at time `w.1.length`. -/
@[simp, grind =] theorem WeakDyckPath.height_length {n : ℕ} (w : WeakDyckPath n) :
    w.height w.1.length = 0 := w.height_of_length_le (le_refl _)

/-- Compatibility of `Combinatorics.MotzkinPath.height` with `WeakDyckPath.height` along
`weakDyckPathEquivMotzkinPath`. -/
theorem height_weakDyckPathEquivMotzkinPath {n : ℕ} (w : WeakDyckPath n)
    (t : Fin ((weakDyckPathEquivMotzkinPath n w).1.1.val + 1)) :
    (weakDyckPathEquivMotzkinPath n w).1.2.height t = w.height t.val := by
  rw [motzkinPath_height_eq_stepHeight, ofFn_step_weakDyckPathEquivMotzkinPath,
    WeakDyckPath.height_def]

/-- Aggregate storage fee (sum of heights across all `t ∈ {0, ..., s.length}`) of a Motzkin step
sequence `s`. -/
def stepStorageFee (s : List Combinatorics.MotzkinStep) : ℕ :=
  ((List.range (s.length + 1)).map (stepHeight s)).sum

/-- Definitional unfolding of `stepStorageFee`. -/
theorem stepStorageFee_def (s : List Combinatorics.MotzkinStep) :
    stepStorageFee s = ((List.range (s.length + 1)).map (stepHeight s)).sum := rfl

/-- The aggregate storage fee of the empty step list is `0`. -/
@[simp, grind =] theorem stepStorageFee_nil : stepStorageFee [] = 0 := rfl

/-- Aggregate storage fee of a weak Dyck path `w`. -/
def WeakDyckPath.storageFee {n : ℕ} (w : WeakDyckPath n) : ℕ := stepStorageFee w.1

/-- Definitional unfolding of `WeakDyckPath.storageFee`. -/
theorem WeakDyckPath.storageFee_def {n : ℕ} (w : WeakDyckPath n) :
    w.storageFee = stepStorageFee w.1 := rfl

private lemma take_three_append_left {α : Type*} (u m v : List α) {i : ℕ} (hi : i ≤ u.length) :
    (u ++ m ++ v).take i = u.take i := by
  rw [List.append_assoc, List.take_append_of_le_length hi]

private lemma take_three_append_right {α : Type*} (u m v : List α) (j : ℕ) :
    (u ++ m ++ v).take (u.length + m.length + j) = u ++ m ++ v.take j := by
  have h1 : u.length + m.length + j = (u ++ m).length + j := by simp
  rw [h1, take_append_add_len]

private lemma sum_range_split_mid (f : ℕ → ℕ) (a b : ℕ) :
    ((List.range (a + 1 + b)).map f).sum =
      ((List.range a).map f).sum + f a + ((List.range b).map (fun j ↦ f (a + 1 + j))).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.range_add, List.map_append,
    List.sum_append]
  simp [List.map_map, Function.comp_def, add_assoc]

/-- Replacing an adjacent peak `[.up, .down]` by `[.level]` preserves `IsWeakDyckSteps n`. -/
theorem isWeakDyckSteps_replace_peak_level {n : ℕ} {u v : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n (u ++ [.up, .down] ++ v)) :
    IsWeakDyckSteps n (u ++ [.level] ++ v) := by
  rcases h with ⟨hbal, hpref, htot⟩
  simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte,
    reduceCtorEq, List.count_nil] at hbal htot
  rw [isWeakDyckSteps_iff]
  simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq, List.count_nil]
  refine ⟨by omega, fun i ↦ ?_, by omega⟩
  by_cases hi : i ≤ u.length
  · rw [take_three_append_left u [.level] v hi]
    simpa only [take_three_append_left u [.up, .down] v hi] using hpref i
  · obtain ⟨j, rfl⟩ : ∃ j, i = u.length + 1 + j := ⟨i - (u.length + 1), by omega⟩
    have h1 := take_three_append_right u [.level] v j
    have h2 := take_three_append_right u [.up, .down] v j
    have h0 := hpref (u.length + 2 + j)
    simp only [List.length_cons, List.length_nil] at h1 h2
    rw [h1]; rw [h2] at h0
    simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq,
      List.count_nil] at h0 ⊢
    omega

/-- Replacing an adjacent peak `[.up, .down]` after prefix `u` by `[.level]` strictly decreases
`stepStorageFee` by `stepHeight u u.length + 1`. -/
theorem stepStorageFee_replace_peak_level {n : ℕ} {u v : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n (u ++ [.up, .down] ++ v)) :
    stepStorageFee (u ++ [.level] ++ v) + (stepHeight u u.length + 1) =
      stepStorageFee (u ++ [.up, .down] ++ v) := by
  let s₁ := u ++ [.up, .down] ++ v
  let s₂ := u ++ [.level] ++ v
  have hlen₁ : s₁.length + 1 = (u.length + 1) + 1 + (v.length + 1) := by simp [s₁]; omega
  have hlen₂ : s₂.length + 1 = (u.length + 1) + (v.length + 1) := by simp [s₂]; omega
  rw [stepStorageFee_def s₂, stepStorageFee_def s₁, hlen₂, hlen₁,
    List.range_add, List.map_append, List.sum_append,
    sum_range_split_mid (stepHeight s₁) (u.length + 1) (v.length + 1)]
  have hleft :
      (List.range (u.length + 1)).map (stepHeight s₂) =
        (List.range (u.length + 1)).map (stepHeight s₁) :=
    List.map_congr_left fun t ht ↦ by
      have htle : t ≤ u.length := by rw [List.mem_range] at ht; omega
      simp only [stepHeight_def, s₁, s₂, take_three_append_left _ _ _ htle]
  have hmid : stepHeight s₁ (u.length + 1) = stepHeight u u.length + 1 := by
    have htake : s₁.take (u.length + 1) = u ++ [.up] := by
      simpa [s₁, List.append_assoc] using
        take_append_add_len u ([Combinatorics.MotzkinStep.up, .down] ++ v) 1
    have hdom : u.count .down ≤ u.count .up := by
      simpa [s₁, take_three_append_left u [.up, .down] v (le_refl _)] using h.2.1 u.length
    rw [stepHeight_def, htake, stepHeight_of_length_le u (le_refl _)]
    simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq, List.count_nil]
    omega
  have hright :
      (List.range (v.length + 1)).map (stepHeight s₂ ∘ ((u.length + 1) + ·)) =
        (List.range (v.length + 1)).map (fun j ↦ stepHeight s₁ (u.length + 1 + 1 + j)) :=
    List.map_congr_left fun j _ ↦ by
      dsimp only [Function.comp_apply]
      have h1 := take_three_append_right u [.level] v j
      have h2 := take_three_append_right u [.up, .down] v j
      simp only [List.length_cons, List.length_nil] at h1 h2
      rw [stepHeight_def, stepHeight_def]
      change (s₂.take (u.length + 1 + j)).count .up - (s₂.take (u.length + 1 + j)).count .down =
        (s₁.take (u.length + 2 + j)).count .up - (s₁.take (u.length + 2 + j)).count .down
      rw [h1, h2]
      simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq,
        List.count_nil]
      omega
  rw [hleft, List.map_map, hright, hmid]; omega

/-- Inverting an adjacent peak `[.up, .down]` after prefix `u` into a valley `[.down, .up]`
preserves `IsWeakDyckSteps n` whenever `0 < stepHeight u u.length`. -/
theorem isWeakDyckSteps_swap_peak_of_pos_height {n : ℕ} {u v : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n (u ++ [.up, .down] ++ v)) (hpos : 0 < stepHeight u u.length) :
    IsWeakDyckSteps n (u ++ [.down, .up] ++ v) := by
  rcases h with ⟨hbal, hpref, htot⟩
  rw [stepHeight_of_length_le u (le_refl _)] at hpos
  simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq,
    List.count_nil] at hbal htot
  rw [isWeakDyckSteps_iff]
  simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq, List.count_nil]
  refine ⟨by omega, fun i ↦ ?_, by omega⟩
  by_cases hi : i ≤ u.length
  · rw [take_three_append_left u [.down, .up] v hi]
    simpa only [take_three_append_left u [.up, .down] v hi] using hpref i
  · by_cases hi1 : i = u.length + 1
    · subst hi1
      have htake : (u ++ [Combinatorics.MotzkinStep.down, .up] ++ v).take (u.length + 1) =
          u ++ [.down] := by
        simpa [List.append_assoc] using
          take_append_add_len u ([Combinatorics.MotzkinStep.down, .up] ++ v) 1
      rw [htake]
      simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq,
        List.count_nil]
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = u.length + 2 + j := ⟨i - (u.length + 2), by omega⟩
      have h1 := take_three_append_right u [.down, .up] v j
      have h2 := take_three_append_right u [.up, .down] v j
      have h0 := hpref (u.length + 2 + j)
      simp only [List.length_cons, List.length_nil] at h1 h2
      rw [h1]; rw [h2] at h0
      simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq,
        List.count_nil] at h0 ⊢
      omega

/-- Inverting an adjacent peak `[.up, .down]` at positive height `0 < stepHeight u u.length` into
`[.down, .up]` strictly decreases `stepStorageFee` by `2`. -/
theorem stepStorageFee_swap_peak_of_pos_height {u : List Combinatorics.MotzkinStep}
    (v : List Combinatorics.MotzkinStep) (hpos : 0 < stepHeight u u.length) :
    stepStorageFee (u ++ [.down, .up] ++ v) + 2 =
      stepStorageFee (u ++ [.up, .down] ++ v) := by
  rw [stepHeight_of_length_le u (le_refl _)] at hpos
  let s₁ := u ++ [.up, .down] ++ v
  let s₃ := u ++ [.down, .up] ++ v
  have hlen₁ : s₁.length + 1 = (u.length + 1) + 1 + (v.length + 1) := by simp [s₁]; omega
  have hlen₃ : s₃.length + 1 = (u.length + 1) + 1 + (v.length + 1) := by simp [s₃]; omega
  rw [stepStorageFee_def s₃, stepStorageFee_def s₁, hlen₃, hlen₁,
    sum_range_split_mid (stepHeight s₃) (u.length + 1) (v.length + 1),
    sum_range_split_mid (stepHeight s₁) (u.length + 1) (v.length + 1)]
  have hleft :
      (List.range (u.length + 1)).map (stepHeight s₃) =
        (List.range (u.length + 1)).map (stepHeight s₁) :=
    List.map_congr_left fun t ht ↦ by
      have htle : t ≤ u.length := by rw [List.mem_range] at ht; omega
      simp only [stepHeight_def, s₁, s₃, take_three_append_left _ _ _ htle]
  have hmid : stepHeight s₃ (u.length + 1) + 2 = stepHeight s₁ (u.length + 1) := by
    have ht₁ : s₁.take (u.length + 1) = u ++ [.up] := by
      simpa [s₁, List.append_assoc] using
        take_append_add_len u ([Combinatorics.MotzkinStep.up, .down] ++ v) 1
    have ht₃ : s₃.take (u.length + 1) = u ++ [.down] := by
      simpa [s₃, List.append_assoc] using
        take_append_add_len u ([Combinatorics.MotzkinStep.down, .up] ++ v) 1
    rw [stepHeight_def, stepHeight_def, ht₃, ht₁]
    simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq, List.count_nil]
    omega
  have hright :
      (List.range (v.length + 1)).map (fun j ↦ stepHeight s₃ (u.length + 1 + 1 + j)) =
        (List.range (v.length + 1)).map (fun j ↦ stepHeight s₁ (u.length + 1 + 1 + j)) :=
    List.map_congr_left fun j _ ↦ by
      have h1 := take_three_append_right u [.down, .up] v j
      have h2 := take_three_append_right u [.up, .down] v j
      simp only [List.length_cons, List.length_nil] at h1 h2
      rw [stepHeight_def, stepHeight_def]
      change (s₃.take (u.length + 2 + j)).count .up - (s₃.take (u.length + 2 + j)).count .down =
        (s₁.take (u.length + 2 + j)).count .up - (s₁.take (u.length + 2 + j)).count .down
      rw [h1, h2]
      simp only [List.count_append, count_motzkinStep_cons, ↓reduceIte, reduceCtorEq,
        List.count_nil]
  rw [hleft, hright, ← hmid]; omega

/-! ### 3. Peakless weak Dyck paths and bijection with standard `DyckWord`s -/

/-- Predicate asserting that a Motzkin step sequence contains no contiguous `[.up, .down]` peak. -/
def IsPeaklessSteps (s : List Combinatorics.MotzkinStep) : Prop := ¬ [.up, .down] <:+: s

/-- Definitional unfolding of `IsPeaklessSteps`. -/
theorem isPeaklessSteps_def (s : List Combinatorics.MotzkinStep) :
    IsPeaklessSteps s = ¬ [.up, .down] <:+: s := rfl

/-- Characterization of `IsPeaklessSteps` as absence of the infix `[.up, .down]`. -/
theorem isPeaklessSteps_iff (s : List Combinatorics.MotzkinStep) :
    IsPeaklessSteps s ↔ ¬ [.up, .down] <:+: s := Iff.rfl

/-- Computable decidability of `IsPeaklessSteps`. -/
instance instDecidableIsPeaklessSteps (s : List Combinatorics.MotzkinStep) :
    Decidable (IsPeaklessSteps s) := inferInstanceAs (Decidable (¬ [.up, .down] <:+: s))

/-- The empty Motzkin step list is peakless. -/
@[simp] theorem isPeaklessSteps_nil : IsPeaklessSteps [] := by rintro ⟨u, v, h⟩; simp at h

/-- Any singleton Motzkin step list is peakless. -/
@[simp] theorem isPeaklessSteps_singleton (a : Combinatorics.MotzkinStep) :
    IsPeaklessSteps [a] := by
  rintro ⟨u, v, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega

/-- Two-step recursive characterization of `IsPeaklessSteps` on `a :: b :: t`. -/
@[simp, grind =] theorem isPeaklessSteps_cons_cons
    (a b : Combinatorics.MotzkinStep) (t : List Combinatorics.MotzkinStep) :
    IsPeaklessSteps (a :: b :: t) ↔ ¬ (a = .up ∧ b = .down) ∧ IsPeaklessSteps (b :: t) := by
  rw [isPeaklessSteps_iff, isPeaklessSteps_iff, List.infix_cons_iff, not_or]
  refine and_congr_left' (not_congr ⟨fun ⟨r, h⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ ⟨t, rfl⟩⟩)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm⟩

/-- Prepending `.level` preserves `IsPeaklessSteps`. -/
@[simp, grind =] theorem isPeaklessSteps_cons_level (s : List Combinatorics.MotzkinStep) :
    IsPeaklessSteps (.level :: s) ↔ IsPeaklessSteps s := by cases s <;> simp

/-- Prepending `.down` preserves `IsPeaklessSteps`. -/
@[simp, grind =] theorem isPeaklessSteps_cons_down (s : List Combinatorics.MotzkinStep) :
    IsPeaklessSteps (.down :: s) ↔ IsPeaklessSteps s := by cases s <;> simp

/-- Every non-peakless step sequence splits around a contiguous `[.up, .down]` peak. -/
theorem exists_peak_split_of_not_isPeaklessSteps {s : List Combinatorics.MotzkinStep}
    (h : ¬ IsPeaklessSteps s) : ∃ u v, s = u ++ [.up, .down] ++ v := by
  rw [isPeaklessSteps_iff, Classical.not_not] at h
  rcases h with ⟨u, v, rfl⟩; exact ⟨u, v, rfl⟩

/-- Predicate asserting that a weak Dyck path `w` contains no contiguous `[.up, .down]` peak. -/
def WeakDyckPath.IsPeakless {n : ℕ} (w : WeakDyckPath n) : Prop := IsPeaklessSteps w.1

/-- Definitional unfolding of `WeakDyckPath.IsPeakless`. -/
theorem WeakDyckPath.isPeakless_def {n : ℕ} (w : WeakDyckPath n) :
    w.IsPeakless = IsPeaklessSteps w.1 := rfl

/-- Characterization of `WeakDyckPath.IsPeakless` via `IsPeaklessSteps`. -/
@[simp, grind =] theorem WeakDyckPath.isPeakless_iff {n : ℕ} (w : WeakDyckPath n) :
    w.IsPeakless ↔ IsPeaklessSteps w.1 := Iff.rfl

/-- Computable decidability of `WeakDyckPath.IsPeakless`. -/
instance WeakDyckPath.instDecidableIsPeakless {n : ℕ} (w : WeakDyckPath n) :
    Decidable w.IsPeakless := inferInstanceAs (Decidable (IsPeaklessSteps w.1))

/-- A peakless weak Dyck path of order `n`. -/
abbrev PeaklessWeakDyckPath (n : ℕ) : Type := { w : WeakDyckPath n // w.IsPeakless }

/-- Computable `Fintype` instance on `PeaklessWeakDyckPath n`. -/
instance instFintypePeaklessWeakDyckPath (n : ℕ) : Fintype (PeaklessWeakDyckPath n) :=
  inferInstance

/-- Number of contiguous `.U :: .D` peaks in a `DyckStep` list. Since `.U` and `.D` are distinct,
occurrences of `[.U, .D]` in `{U, D}*` are pairwise disjoint. -/
def dyckPeakCount : List DyckStep → ℕ
  | [] => 0
  | [.U] => 0
  | .U :: .D :: t => 1 + dyckPeakCount t
  | .U :: .U :: t => dyckPeakCount (.U :: t)
  | .D :: t => dyckPeakCount t

/-- `dyckPeakCount` on `[]`. -/
@[simp, grind =] theorem dyckPeakCount_nil : dyckPeakCount [] = 0 := rfl
/-- `dyckPeakCount` on `[.U]`. -/
@[simp, grind =] theorem dyckPeakCount_singleton_U : dyckPeakCount [.U] = 0 := rfl
/-- `dyckPeakCount` on `.U :: .D :: t`. -/
@[simp, grind =] theorem dyckPeakCount_cons_U_cons_D (t : List DyckStep) :
    dyckPeakCount (.U :: .D :: t) = 1 + dyckPeakCount t := rfl
/-- `dyckPeakCount` on `.U :: .U :: t`. -/
@[simp, grind =] theorem dyckPeakCount_cons_U_cons_U (t : List DyckStep) :
    dyckPeakCount (.U :: .U :: t) = dyckPeakCount (.U :: t) := rfl
/-- `dyckPeakCount` on `.D :: t`. -/
@[simp, grind =] theorem dyckPeakCount_cons_D (t : List DyckStep) :
    dyckPeakCount (.D :: t) = dyckPeakCount t := rfl

/-- Collapse every contiguous `.U :: .D` peak in a `DyckStep` list into `.level`, mapping remaining
`.U` steps to `.up` and `.D` steps to `.down`. -/
def dyckStepsCollapsePeaks : List DyckStep → List Combinatorics.MotzkinStep
  | [] => []
  | [.U] => [.up]
  | .U :: .D :: t => .level :: dyckStepsCollapsePeaks t
  | .U :: .U :: t => .up :: dyckStepsCollapsePeaks (.U :: t)
  | .D :: t => .down :: dyckStepsCollapsePeaks t

/-- `dyckStepsCollapsePeaks` on `[]`. -/
@[simp, grind =] theorem dyckStepsCollapsePeaks_nil : dyckStepsCollapsePeaks [] = [] := rfl
/-- `dyckStepsCollapsePeaks` on `[.U]`. -/
@[simp, grind =] theorem dyckStepsCollapsePeaks_singleton_U :
    dyckStepsCollapsePeaks [.U] = [.up] := rfl
/-- `dyckStepsCollapsePeaks` on `.U :: .D :: t`. -/
@[simp, grind =] theorem dyckStepsCollapsePeaks_cons_U_cons_D (t : List DyckStep) :
    dyckStepsCollapsePeaks (.U :: .D :: t) = .level :: dyckStepsCollapsePeaks t := rfl
/-- `dyckStepsCollapsePeaks` on `.U :: .U :: t`. -/
@[simp, grind =] theorem dyckStepsCollapsePeaks_cons_U_cons_U (t : List DyckStep) :
    dyckStepsCollapsePeaks (.U :: .U :: t) = .up :: dyckStepsCollapsePeaks (.U :: t) := rfl
/-- `dyckStepsCollapsePeaks` on `.D :: t`. -/
@[simp, grind =] theorem dyckStepsCollapsePeaks_cons_D (t : List DyckStep) :
    dyckStepsCollapsePeaks (.D :: t) = .down :: dyckStepsCollapsePeaks t := rfl

/-- Expand every `.level` step into `.U :: .D`, `.up` into `.U`, and `.down` into `.D`. -/
def motzkinStepsExpandLevel : List Combinatorics.MotzkinStep → List DyckStep
  | [] => []
  | .up :: t => .U :: motzkinStepsExpandLevel t
  | .level :: t => .U :: .D :: motzkinStepsExpandLevel t
  | .down :: t => .D :: motzkinStepsExpandLevel t

/-- `motzkinStepsExpandLevel` on `[]`. -/
@[simp, grind =] theorem motzkinStepsExpandLevel_nil : motzkinStepsExpandLevel [] = [] := rfl
/-- `motzkinStepsExpandLevel` on `.up :: t`. -/
@[simp, grind =] theorem motzkinStepsExpandLevel_cons_up (t : List Combinatorics.MotzkinStep) :
    motzkinStepsExpandLevel (.up :: t) = .U :: motzkinStepsExpandLevel t := rfl
/-- `motzkinStepsExpandLevel` on `.level :: t`. -/
@[simp, grind =] theorem motzkinStepsExpandLevel_cons_level (t : List Combinatorics.MotzkinStep) :
    motzkinStepsExpandLevel (.level :: t) = .U :: .D :: motzkinStepsExpandLevel t := rfl
/-- `motzkinStepsExpandLevel` on `.down :: t`. -/
@[simp, grind =] theorem motzkinStepsExpandLevel_cons_down (t : List Combinatorics.MotzkinStep) :
    motzkinStepsExpandLevel (.down :: t) = .D :: motzkinStepsExpandLevel t := rfl

private lemma dyckSteps_induct (P : List DyckStep → Prop)
    (hnil : P []) (hu : P [.U]) (hud : ∀ t, P t → P (.U :: .D :: t))
    (huu : ∀ t, P (.U :: t) → P (.U :: .U :: t)) (hd : ∀ t, P t → P (.D :: t)) : ∀ l, P l
  | [] => hnil
  | [.U] => hu
  | .U :: .D :: t => hud t (dyckSteps_induct P hnil hu hud huu hd t)
  | .U :: .U :: t => huu t (dyckSteps_induct P hnil hu hud huu hd (.U :: t))
  | .D :: t => hd t (dyckSteps_induct P hnil hu hud huu hd t)

/-- Collapsing peaks in `l : List DyckStep` shortens `l` by `dyckPeakCount l`. -/
theorem length_dyckStepsCollapsePeaks_add_dyckPeakCount (l : List DyckStep) :
    (dyckStepsCollapsePeaks l).length + dyckPeakCount l = l.length := by
  refine dyckSteps_induct (fun x ↦ (dyckStepsCollapsePeaks x).length + dyckPeakCount x = x.length)
    rfl rfl (fun _ ih ↦ ?_) (fun _ ih ↦ ?_) (fun _ ih ↦ ?_) l
  · simp only [dyckStepsCollapsePeaks_cons_U_cons_D, dyckPeakCount_cons_U_cons_D, List.length_cons]
    omega
  · simp only [dyckStepsCollapsePeaks_cons_U_cons_U, dyckPeakCount_cons_U_cons_U,
      List.length_cons] at ih ⊢; omega
  · simp only [dyckStepsCollapsePeaks_cons_D, dyckPeakCount_cons_D, List.length_cons]; omega

/-- Expanding level steps after collapsing peaks recovers any `DyckStep` sequence `l`. -/
@[simp] theorem motzkinStepsExpandLevel_dyckStepsCollapsePeaks (l : List DyckStep) :
    motzkinStepsExpandLevel (dyckStepsCollapsePeaks l) = l :=
  dyckSteps_induct (fun x ↦ motzkinStepsExpandLevel (dyckStepsCollapsePeaks x) = x)
    rfl rfl (fun _ ih ↦ by simp [ih]) (fun _ ih ↦ by simp [ih]) (fun _ ih ↦ by simp [ih]) l

/-- Collapsing peaks of any `DyckStep` sequence always yields a peakless Motzkin step sequence. -/
theorem isPeaklessSteps_dyckStepsCollapsePeaks (l : List DyckStep) :
    IsPeaklessSteps (dyckStepsCollapsePeaks l) := by
  refine dyckSteps_induct (fun x ↦ IsPeaklessSteps (dyckStepsCollapsePeaks x))
    isPeaklessSteps_nil (isPeaklessSteps_singleton .up)
    (fun _ ih ↦ by simpa using ih) (fun t ih ↦ ?_) (fun _ ih ↦ by simpa using ih) l
  rw [dyckStepsCollapsePeaks_cons_U_cons_U]
  cases t with
  | nil => simp
  | cons b r => cases b <;> simpa using ih

/-- Collapsing peaks after expanding `.level` steps recovers any peakless Motzkin step list `s`. -/
theorem dyckStepsCollapsePeaks_motzkinStepsExpandLevel {s : List Combinatorics.MotzkinStep}
    (hs : IsPeaklessSteps s) :
    dyckStepsCollapsePeaks (motzkinStepsExpandLevel s) = s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | level => rw [isPeaklessSteps_cons_level] at hs; simp [ih hs]
    | down => rw [isPeaklessSteps_cons_down] at hs; simp [ih hs]
    | up =>
      cases t with
      | nil => rfl
      | cons b r =>
        rw [isPeaklessSteps_cons_cons] at hs; rcases hs with ⟨hnot, hbr⟩
        cases b with
        | up => simpa using ih hbr
        | level => simpa using ih hbr
        | down => exact False.elim (hnot ⟨rfl, rfl⟩)

private lemma motzkinStepsExpandLevel_append (a b : List Combinatorics.MotzkinStep) :
    motzkinStepsExpandLevel (a ++ b) =
      motzkinStepsExpandLevel a ++ motzkinStepsExpandLevel b := by
  induction a with
  | nil => rfl
  | cons x t ih => cases x <;> simp [ih]

private lemma count_U_motzkinStepsExpandLevel (s : List Combinatorics.MotzkinStep) :
    (motzkinStepsExpandLevel s).count .U = s.count .up + s.count .level := by
  induction s with
  | nil => rfl
  | cons x t ih => cases x <;> simp [ih] <;> omega

private lemma count_D_motzkinStepsExpandLevel (s : List Combinatorics.MotzkinStep) :
    (motzkinStepsExpandLevel s).count .D = s.count .down + s.count .level := by
  induction s with
  | nil => rfl
  | cons x t ih => cases x <;> simp [ih] <;> omega

private lemma count_D_le_add_count_U_motzkinStepsExpandLevel :
    ∀ (s : List Combinatorics.MotzkinStep) (h i : ℕ),
      (∀ k : ℕ, (s.take k).count .down ≤ h + (s.take k).count .up) →
      ((motzkinStepsExpandLevel s).take i).count .D ≤
        h + ((motzkinStepsExpandLevel s).take i).count .U
  | [], _, _, _ => by simp
  | .up :: t, h, i, hpref => by
    cases i with
    | zero => simp
    | succ i' =>
      have ht : ∀ k : ℕ, (t.take k).count .down ≤ (h + 1) + (t.take k).count .up := fun k ↦ by
        have hk := hpref (k + 1); simp at hk; omega
      have ih := count_D_le_add_count_U_motzkinStepsExpandLevel t (h + 1) i' ht
      simp only [motzkinStepsExpandLevel_cons_up, List.take_succ_cons, List.count_cons_self,
        List.count_cons_of_ne (by decide : DyckStep.U ≠ .D)]; omega
  | .down :: t, h, i, hpref => by
    cases i with
    | zero => simp
    | succ i' =>
      have h1 : 1 ≤ h := by simpa using hpref 1
      have ht : ∀ k : ℕ, (t.take k).count .down ≤ (h - 1) + (t.take k).count .up := fun k ↦ by
        have hk := hpref (k + 1); simp at hk; omega
      have ih := count_D_le_add_count_U_motzkinStepsExpandLevel t (h - 1) i' ht
      simp only [motzkinStepsExpandLevel_cons_down, List.take_succ_cons, List.count_cons_self,
        List.count_cons_of_ne (by decide : DyckStep.D ≠ .U)]; omega
  | .level :: t, h, i, hpref => by
    cases i with
    | zero => simp
    | succ i₁ =>
      cases i₁ with
      | zero => simp
      | succ i' =>
        have ht : ∀ k : ℕ, (t.take k).count .down ≤ h + (t.take k).count .up := fun k ↦ by
          have hk := hpref (k + 1); simp at hk; omega
        have ih := count_D_le_add_count_U_motzkinStepsExpandLevel t h i' ht
        simp only [motzkinStepsExpandLevel_cons_level, List.take_succ_cons, List.count_cons_self,
          List.count_cons_of_ne (by decide : DyckStep.U ≠ .D),
          List.count_cons_of_ne (by decide : DyckStep.D ≠ .U)]; omega

/-- Collapsing peaks of a `DyckWord` of semilength `n` yields a weak Dyck path of order `n`. -/
theorem isWeakDyckSteps_dyckStepsCollapsePeaks {n : ℕ} (d : DyckWord)
    (hd : d.semilength = n) : IsWeakDyckSteps n (dyckStepsCollapsePeaks d.toList) := by
  have hexp := motzkinStepsExpandLevel_dyckStepsCollapsePeaks d.toList
  have hU : (dyckStepsCollapsePeaks d.toList).count .up +
      (dyckStepsCollapsePeaks d.toList).count .level = d.toList.count .U := by
    rw [← count_U_motzkinStepsExpandLevel, hexp]
  have hD : (dyckStepsCollapsePeaks d.toList).count .down +
      (dyckStepsCollapsePeaks d.toList).count .level = d.toList.count .D := by
    rw [← count_D_motzkinStepsExpandLevel, hexp]
  have hbal_d := d.count_U_eq_count_D
  have hsemi : d.toList.count .U = n := hd
  refine ⟨by omega, fun i ↦ ?_, by omega⟩
  have hsplit : d.toList =
      motzkinStepsExpandLevel ((dyckStepsCollapsePeaks d.toList).take i) ++
        motzkinStepsExpandLevel ((dyckStepsCollapsePeaks d.toList).drop i) := by
    rw [← motzkinStepsExpandLevel_append, List.take_append_drop, hexp]
  have htake : d.toList.take
      (motzkinStepsExpandLevel ((dyckStepsCollapsePeaks d.toList).take i)).length =
      motzkinStepsExpandLevel ((dyckStepsCollapsePeaks d.toList).take i) := by
    simpa only [List.take_left] using congrArg
      (List.take (motzkinStepsExpandLevel ((dyckStepsCollapsePeaks d.toList).take i)).length)
      hsplit
  have hdom := d.count_D_le_count_U
    (motzkinStepsExpandLevel ((dyckStepsCollapsePeaks d.toList).take i)).length
  rw [htake, count_D_motzkinStepsExpandLevel, count_U_motzkinStepsExpandLevel] at hdom; omega

/-- Explicit equivalence between standard `DyckWord`s of semilength `n` and peakless weak Dyck
paths of order `n`, given by collapsing `.U :: .D` peaks to `.level` and inversely expanding
`.level` steps to `.U :: .D`. -/
def dyckWordEquivPeaklessWeakDyckPath (n : ℕ) :
    { d : DyckWord // d.semilength = n } ≃ PeaklessWeakDyckPath n where
  toFun d :=
    ⟨⟨dyckStepsCollapsePeaks d.1.toList, isWeakDyckSteps_dyckStepsCollapsePeaks d.1 d.2⟩,
      isPeaklessSteps_dyckStepsCollapsePeaks d.1.toList⟩
  invFun w :=
    ⟨{ toList := motzkinStepsExpandLevel w.1.1
       count_U_eq_count_D := by
         rw [count_U_motzkinStepsExpandLevel, count_D_motzkinStepsExpandLevel, w.1.2.1]
       count_D_le_count_U := fun i ↦ by
         simpa using count_D_le_add_count_U_motzkinStepsExpandLevel w.1.1 0 i
           (fun k ↦ by simpa using w.1.2.2.1 k) },
      by
        change (motzkinStepsExpandLevel w.1.1).count .U = n
        rw [count_U_motzkinStepsExpandLevel]; exact w.1.2.2.2⟩
  left_inv d := Subtype.ext (DyckWord.ext (motzkinStepsExpandLevel_dyckStepsCollapsePeaks _))
  right_inv w := Subtype.ext (Subtype.ext (dyckStepsCollapsePeaks_motzkinStepsExpandLevel w.2))

/-- Applying `dyckWordEquivPeaklessWeakDyckPath` collapses contiguous `.U :: .D` peaks. -/
@[simp, grind =] theorem dyckWordEquivPeaklessWeakDyckPath_apply {n : ℕ}
    (d : { d : DyckWord // d.semilength = n }) :
    (dyckWordEquivPeaklessWeakDyckPath n d).1.1 = dyckStepsCollapsePeaks d.1.toList := rfl

/-- Applying `(dyckWordEquivPeaklessWeakDyckPath n).symm` expands `.level` steps into `.U :: .D`. -/
@[simp, grind =] theorem dyckWordEquivPeaklessWeakDyckPath_symm_apply {n : ℕ}
    (w : PeaklessWeakDyckPath n) :
    ((dyckWordEquivPeaklessWeakDyckPath n).symm w).1.toList = motzkinStepsExpandLevel w.1.1 := rfl

/-- The number of peakless weak Dyck paths of order `n` equals the `n`-th Catalan number
`catalan n`. -/
theorem card_peaklessWeakDyckPath (n : ℕ) :
    Fintype.card (PeaklessWeakDyckPath n) = catalan n := by
  rw [← Fintype.card_congr (dyckWordEquivPeaklessWeakDyckPath n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-! ### 4. Canonical set-size path `setPath` and left-to-right maxima characterization -/

/-- Auxiliary builder for the set-size Motzkin step sequence of a word over `Fin n` starting from
input watermark `wm`: a record entry `x` with `wm ≤ x.val` pushes `x.val - wm` items into storage
(`.up`), transfers `x` directly (`.level`), and advances the watermark to `x.val + 1`, while a
non-record entry `x.val < wm` retrieves `x` from storage (`.down`). -/
def setPathStepsAux {n : ℕ} : ℕ → List (Fin n) → List Combinatorics.MotzkinStep
  | _, [] => []
  | wm, x :: xs =>
    if wm ≤ x.val then
      List.replicate (x.val - wm) .up ++ [.level] ++ setPathStepsAux (x.val + 1) xs
    else
      .down :: setPathStepsAux wm xs

/-- `setPathStepsAux` on `[]`. -/
@[simp, grind =] theorem setPathStepsAux_nil {n : ℕ} (wm : ℕ) :
    setPathStepsAux (n := n) wm [] = [] := rfl

/-- `setPathStepsAux` on `x :: xs`. -/
@[simp, grind =] theorem setPathStepsAux_cons {n : ℕ} (wm : ℕ) (x : Fin n) (xs : List (Fin n)) :
    setPathStepsAux wm (x :: xs) =
      if wm ≤ x.val then
        List.replicate (x.val - wm) .up ++ [.level] ++ setPathStepsAux (x.val + 1) xs
      else
        .down :: setPathStepsAux wm xs := rfl

/-- Canonical Motzkin step sequence recording the set-size trajectory of a permutation
`σ : Equiv.Perm (Fin n)` under minimal-storage realization. -/
def setPathSteps {n : ℕ} (σ : Equiv.Perm (Fin n)) : List Combinatorics.MotzkinStep :=
  setPathStepsAux 0 ((List.finRange n).map σ)

/-- Definitional unfolding of `setPathSteps`. -/
theorem setPathSteps_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    setPathSteps σ = setPathStepsAux 0 ((List.finRange n).map σ) := rfl

/-- On `Fin 0`, `setPathSteps σ` is empty. -/
@[simp] theorem setPathSteps_zero (σ : Equiv.Perm (Fin 0)) : setPathSteps σ = [] := rfl

private def watermarkAux {n : ℕ} : ℕ → List (Fin n) → ℕ
  | wm, [] => wm
  | wm, x :: xs => watermarkAux (max wm (x.val + 1)) xs

private lemma watermarkAux_append {n : ℕ} (wm : ℕ) (xs ys : List (Fin n)) :
    watermarkAux wm (xs ++ ys) = watermarkAux (watermarkAux wm xs) ys := by
  induction xs generalizing wm with
  | nil => rfl
  | cons x xs ih => exact ih (max wm (x.val + 1))

private lemma watermarkAux_le_iff {n : ℕ} (wm : ℕ) (xs : List (Fin n)) (y : ℕ) :
    watermarkAux wm xs ≤ y ↔ wm ≤ y ∧ ∀ z ∈ xs, z.val < y := by
  induction xs generalizing wm with
  | nil => simp [watermarkAux]
  | cons x xs ih =>
    simp only [watermarkAux, ih, max_le_iff, List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩⟩

private lemma mem_lt_watermarkAux {n : ℕ} (wm : ℕ) {xs : List (Fin n)} {z : Fin n} (hz : z ∈ xs) :
    z.val < watermarkAux wm xs :=
  ((watermarkAux_le_iff wm xs (watermarkAux wm xs)).mp (le_refl _)).2 z hz

private lemma watermarkAux_le_n {n : ℕ} {wm : ℕ} (hwm : wm ≤ n) (xs : List (Fin n)) :
    watermarkAux wm xs ≤ n :=
  (watermarkAux_le_iff wm xs n).mpr ⟨hwm, fun z _ ↦ z.isLt⟩

private lemma length_le_watermarkAux_of_nodup {n : ℕ} (wm : ℕ) {xs : List (Fin n)}
    (hnd : xs.Nodup) : xs.length ≤ watermarkAux wm xs := by
  let M := watermarkAux wm xs
  let l : List (Fin M) := xs.attach.map fun z ↦ ⟨z.1.val, mem_lt_watermarkAux wm z.2⟩
  have hl_nd : l.Nodup := hnd.attach.map fun a b hab ↦
    Subtype.ext (Fin.ext (by simpa using congrArg Fin.val hab))
  simpa [l, M] using hl_nd.length_le_card

private lemma setPathStepsAux_append {n : ℕ} (wm : ℕ) (xs ys : List (Fin n)) :
    setPathStepsAux wm (xs ++ ys) =
      setPathStepsAux wm xs ++ setPathStepsAux (watermarkAux wm xs) ys := by
  induction xs generalizing wm with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, setPathStepsAux_cons, watermarkAux]
    split_ifs with hle
    · rw [Nat.max_eq_right (by omega), ih (x.val + 1)]; simp only [List.append_assoc]
    · rw [Nat.max_eq_left (by omega), ih wm, List.cons_append]

private lemma count_up_add_level_setPathStepsAux {n : ℕ} (wm : ℕ) (xs : List (Fin n)) :
    wm + (setPathStepsAux wm xs).count .up + (setPathStepsAux wm xs).count .level =
      watermarkAux wm xs := by
  induction xs generalizing wm with
  | nil => simp [watermarkAux]
  | cons x xs ih =>
    simp only [setPathStepsAux_cons, watermarkAux]
    split_ifs with hle
    · rw [Nat.max_eq_right (by omega), ← ih (x.val + 1)]
      simp only [List.count_append, List.count_replicate, count_motzkinStep_cons, ↓reduceIte,
        reduceCtorEq, List.count_nil, beq_self_eq_true]
      have h0 : (Combinatorics.MotzkinStep.up == .level) = false := rfl
      rw [h0]; simp; omega
    · rw [Nat.max_eq_left (by omega), ← ih wm]; simp

private lemma count_level_add_down_setPathStepsAux {n : ℕ} (wm : ℕ) (xs : List (Fin n)) :
    (setPathStepsAux wm xs).count .level + (setPathStepsAux wm xs).count .down = xs.length := by
  induction xs generalizing wm with
  | nil => simp
  | cons x xs ih =>
    simp only [setPathStepsAux_cons, List.length_cons]
    split_ifs with hle
    · have h := ih (x.val + 1)
      have h1 : (Combinatorics.MotzkinStep.up == .level) = false := rfl
      have h2 : (Combinatorics.MotzkinStep.up == .down) = false := rfl
      simp only [List.count_append, List.count_replicate, h1, h2, Bool.false_eq_true, ↓reduceIte,
        count_motzkinStep_cons, reduceCtorEq, List.count_nil]; omega
    · have h := ih wm; simp; omega

private lemma count_down_le_count_up_setPathStepsAux_zero {n : ℕ} {xs : List (Fin n)}
    (hnd : xs.Nodup) :
    (setPathStepsAux 0 xs).count .down ≤ (setPathStepsAux 0 xs).count .up := by
  have h1 := count_up_add_level_setPathStepsAux 0 xs
  have h2 := count_level_add_down_setPathStepsAux 0 xs
  have h3 := length_le_watermarkAux_of_nodup 0 hnd; omega

private lemma count_down_replicate_up_append_level_take (m r : ℕ) :
    (((List.replicate m Combinatorics.MotzkinStep.up) ++
      [Combinatorics.MotzkinStep.level]).take r).count Combinatorics.MotzkinStep.down = 0 := by
  rw [List.count_eq_zero]; intro ha
  have hmem := List.mem_of_mem_take ha
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hmem
  rcases hmem with ⟨_, h⟩ | h <;> cases h

private lemma prefix_dom_setPathStepsAux_step {n : ℕ} (pref rest : List (Fin n))
    (hnd : (pref ++ rest).Nodup)
    (hp : ∀ j ≤ (setPathStepsAux 0 pref).length,
      ((setPathStepsAux 0 pref).take j).count .down ≤
        ((setPathStepsAux 0 pref).take j).count .up) :
    ∀ i : ℕ,
      ((setPathStepsAux 0 (pref ++ rest)).take i).count .down ≤
        ((setPathStepsAux 0 (pref ++ rest)).take i).count .up := by
  induction rest generalizing pref with
  | nil =>
    intro i; rw [List.append_nil]
    by_cases hi : i ≤ (setPathStepsAux 0 pref).length
    · exact hp i hi
    · rw [List.take_of_length_le (by omega)]
      simpa using hp (setPathStepsAux 0 pref).length (le_refl _)
  | cons x rest ih =>
    have heq : pref ++ (x :: rest) = (pref ++ [x]) ++ rest := by simp
    rw [heq]; refine ih (pref ++ [x]) (heq ▸ hnd) fun j hj ↦ ?_
    have hpq := setPathStepsAux_append 0 pref [x]
    rw [hpq] at hj ⊢
    by_cases hjp : j ≤ (setPathStepsAux 0 pref).length
    · rw [List.take_append_of_le_length hjp]; exact hp j hjp
    · obtain ⟨r, rfl⟩ : ∃ r, j = (setPathStepsAux 0 pref).length + r :=
        ⟨j - (setPathStepsAux 0 pref).length, by omega⟩
      rw [take_append_add_len]
      have hp_end : (setPathStepsAux 0 pref).count .down ≤ (setPathStepsAux 0 pref).count .up := by
        simpa using hp (setPathStepsAux 0 pref).length (le_refl _)
      rw [setPathStepsAux_cons, setPathStepsAux_nil] at hj ⊢
      split_ifs at hj ⊢ with hle
      · rw [List.append_nil, List.count_append, List.count_append,
          count_down_replicate_up_append_level_take]; omega
      · rw [setPathStepsAux_nil] at hj
        simp only [List.length_append, List.length_cons, List.length_nil] at hj
        obtain rfl : r = 1 := by omega
        have hpx := count_down_le_count_up_setPathStepsAux_zero (List.nodup_append.mp (heq ▸ hnd)).1
        rw [hpq, setPathStepsAux_cons, setPathStepsAux_nil] at hpx
        split_ifs at hpx; simpa [setPathStepsAux_nil] using hpx

/-- For every permutation `σ : Equiv.Perm (Fin n)`, `setPathSteps σ` is a weak Dyck step sequence
of order `n`. -/
theorem isWeakDyckSteps_setPathSteps {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsWeakDyckSteps n (setPathSteps σ) := by
  rw [setPathSteps_def, isWeakDyckSteps_iff]
  have hnd : ((List.finRange n).map σ).Nodup := (List.nodup_finRange n).map σ.injective
  have hlen : ((List.finRange n).map σ).length = n := by simp
  have hwm : watermarkAux 0 ((List.finRange n).map σ) = n :=
    le_antisymm (watermarkAux_le_n (Nat.zero_le n) _)
      (hlen.symm.trans_le (length_le_watermarkAux_of_nodup 0 hnd))
  have h1 := count_up_add_level_setPathStepsAux 0 ((List.finRange n).map σ)
  have h2 := count_level_add_down_setPathStepsAux 0 ((List.finRange n).map σ)
  rw [zero_add, hwm] at h1; rw [hlen] at h2
  refine ⟨by omega, ?_, h1⟩
  simpa using prefix_dom_setPathStepsAux_step [] ((List.finRange n).map σ) (by simpa using hnd)
    (by simp)

private lemma isPeaklessSteps_replicate_up_cons_level :
    ∀ (m : ℕ) {s : List Combinatorics.MotzkinStep},
      IsPeaklessSteps s → IsPeaklessSteps (List.replicate m .up ++ (.level :: s))
  | 0, _, hs => (isPeaklessSteps_cons_level _).mpr hs
  | m + 1, _, hs => by
    have ih := isPeaklessSteps_replicate_up_cons_level m hs
    rw [List.replicate_succ, List.cons_append]
    cases m with
    | zero =>
      rw [List.replicate_zero, List.nil_append, isPeaklessSteps_cons_cons]
      exact ⟨by decide, (isPeaklessSteps_cons_level _).mpr hs⟩
    | succ m' =>
      rw [List.replicate_succ, List.cons_append, isPeaklessSteps_cons_cons]
      exact ⟨by decide, ih⟩

private lemma isPeaklessSteps_setPathStepsAux {n : ℕ} :
    ∀ (wm : ℕ) (xs : List (Fin n)), IsPeaklessSteps (setPathStepsAux wm xs)
  | _, [] => isPeaklessSteps_nil
  | wm, x :: xs => by
    rw [setPathStepsAux_cons]
    split_ifs with hle
    · rw [List.append_assoc]
      exact isPeaklessSteps_replicate_up_cons_level (x.val - wm)
        (isPeaklessSteps_setPathStepsAux (x.val + 1) xs)
    · exact (isPeaklessSteps_cons_down _).mpr (isPeaklessSteps_setPathStepsAux wm xs)

/-- For every permutation `σ : Equiv.Perm (Fin n)`, `setPathSteps σ` contains no `[.up, .down]`
peaks. -/
theorem isPeaklessSteps_setPathSteps {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsPeaklessSteps (setPathSteps σ) :=
  isPeaklessSteps_setPathStepsAux 0 ((List.finRange n).map σ)

/-- Canonical set-size peakless weak Dyck path of order `n` associated to any permutation
`σ : Equiv.Perm (Fin n)`. -/
def setPath {n : ℕ} (σ : Equiv.Perm (Fin n)) : PeaklessWeakDyckPath n :=
  ⟨⟨setPathSteps σ, isWeakDyckSteps_setPathSteps σ⟩, isPeaklessSteps_setPathSteps σ⟩

/-- Definitional unfolding of `setPath`. -/
theorem setPath_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    setPath σ =
      ⟨⟨setPathSteps σ, isWeakDyckSteps_setPathSteps σ⟩, isPeaklessSteps_setPathSteps σ⟩ := rfl

/-- The underlying Motzkin step list of `setPath σ` is `setPathSteps σ`. -/
@[simp, grind =] theorem setPath_coe_steps {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (setPath σ).1.1 = setPathSteps σ := rfl

/-- Running input watermark `max_{j < k} ((σ j).val + 1)` before step `k` of `σ` (`0` at `k = 0`).
-/
def setWatermark {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  (((List.finRange n).take k).map σ).foldl (fun wm x ↦ max wm (x.val + 1)) 0

/-- Definitional unfolding of `setWatermark`. -/
theorem setWatermark_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    setWatermark σ k =
      (((List.finRange n).take k).map σ).foldl (fun wm x ↦ max wm (x.val + 1)) 0 := rfl

private lemma foldl_watermark_eq_watermarkAux {n : ℕ} :
    ∀ (wm : ℕ) (xs : List (Fin n)),
      xs.foldl (fun acc (x : Fin n) ↦ max acc (x.val + 1)) wm = watermarkAux wm xs
  | _, [] => rfl
  | wm, x :: xs => foldl_watermark_eq_watermarkAux (max wm (x.val + 1)) xs

/-- Initial watermark `setWatermark σ 0 = 0`. -/
@[simp, grind =] theorem setWatermark_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    setWatermark σ 0 = 0 := rfl

/-- One-step recurrence for `setWatermark` at `i : Fin n`. -/
theorem setWatermark_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    setWatermark σ (i.val + 1) = max (setWatermark σ i.val) ((σ i).val + 1) := by
  rw [setWatermark_def, setWatermark_def, List.take_add_one, List.getElem?_eq_getElem (by simp)]
  simp

/-- `setWatermark σ k ≤ y` holds iff every entry `σ j` with `j.val < k` satisfies `(σ j).val < y`.
-/
theorem setWatermark_le_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (k y : ℕ) :
    setWatermark σ k ≤ y ↔ ∀ j : Fin n, j.val < k → (σ j).val < y := by
  rw [setWatermark_def, foldl_watermark_eq_watermarkAux, watermarkAux_le_iff]
  simp only [Nat.zero_le, true_and, List.mem_map]
  refine ⟨fun h j hj ↦ h (σ j) ⟨j, List.mem_take_iff_getElem.mpr
    ⟨j.val, by simp; omega, by simp⟩, rfl⟩, ?_⟩
  rintro h z ⟨j, hj, rfl⟩
  rcases List.mem_take_iff_getElem.mp hj with ⟨m, hm, hjm⟩
  have hm_lt : m < k ∧ m < n := by simpa [List.length_take, List.length_finRange] using hm
  simp only [List.getElem_finRange] at hjm; subst hjm
  exact h ⟨m, hm_lt.2⟩ hm_lt.1

/-- At index `i : Fin n`, the watermark `setWatermark σ i.val` does not exceed `(σ i).val` if and
only if `i` is a left-to-right maximum of `σ`. -/
theorem setWatermark_le_apply_iff_isLeftToRightMaxAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    setWatermark σ i.val ≤ (σ i).val ↔ σ.IsLeftToRightMaxAt i := by
  rw [setWatermark_le_iff, Equiv.Perm.isLeftToRightMaxAt_iff]
  exact forall_congr' fun _ ↦ imp_congr Fin.lt_def.symm Fin.lt_def.symm

/-- After all `n` entries, `setWatermark σ n = n`. -/
@[simp, grind =] theorem setWatermark_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    setWatermark σ n = n := by
  rw [setWatermark_def, foldl_watermark_eq_watermarkAux, List.take_of_length_le (by simp)]
  have hlen : ((List.finRange n).map σ).length = n := by simp
  exact le_antisymm (watermarkAux_le_n (Nat.zero_le n) _)
    (hlen.symm.trans_le (length_le_watermarkAux_of_nodup 0
      ((List.nodup_finRange n).map σ.injective)))

private lemma count_level_setPathSteps_prefix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ k ≤ n,
      (setPathStepsAux 0 (((List.finRange n).take k).map σ)).count .level =
        (Finset.univ.filter (fun i : Fin n ↦ i.val < k ∧ σ.IsLeftToRightMaxAt i)).card
  | 0, _ => by simp
  | k + 1, hk => by
    have hlt : k < n := Nat.lt_of_succ_le hk
    let idx : Fin n := ⟨k, hlt⟩
    have htake : ((List.finRange n).take (k + 1)).map σ =
        ((List.finRange n).take k).map σ ++ [σ idx] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hlt)]; simp [idx]
    rw [htake, setPathStepsAux_append, List.count_append,
      count_level_setPathSteps_prefix σ k (Nat.le_of_lt hlt), ← foldl_watermark_eq_watermarkAux,
      ← setWatermark_def σ k, setPathStepsAux_cons, setPathStepsAux_nil]
    split_ifs with hwm
    · have hlmax : σ.IsLeftToRightMaxAt idx :=
        (setWatermark_le_apply_iff_isLeftToRightMaxAt σ idx).mp hwm
      have h1 : (Combinatorics.MotzkinStep.up == .level) = false := rfl
      simp only [List.append_nil, List.count_append, List.count_replicate, h1, Bool.false_eq_true,
        ↓reduceIte, zero_add, List.count_singleton_self]
      have hset :
          Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1 ∧ σ.IsLeftToRightMaxAt i) =
            insert idx
              (Finset.univ.filter (fun i : Fin n ↦ i.val < k ∧ σ.IsLeftToRightMaxAt i)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun ⟨hj, hjm⟩ ↦ if hjk : j.val = k then Or.inl (Fin.ext hjk)
          else Or.inr ⟨by omega, hjm⟩,
          fun h ↦ h.elim (fun hji ↦ hji ▸ ⟨Nat.lt_succ_self k, hlmax⟩)
            fun ⟨hj, hjm⟩ ↦ ⟨Nat.lt_succ_of_lt hj, hjm⟩⟩
      rw [hset, Finset.card_insert_of_notMem]; simp [idx]
    · have hlmax : ¬ σ.IsLeftToRightMaxAt idx := fun h ↦
        hwm ((setWatermark_le_apply_iff_isLeftToRightMaxAt σ idx).mpr h)
      simp only [setPathStepsAux_nil, count_motzkinStep_cons, reduceCtorEq, ↓reduceIte,
        List.count_nil, add_zero]
      refine congrArg Finset.card ?_
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hj, hjm⟩ ↦ ⟨Nat.lt_succ_of_lt hj, hjm⟩, fun ⟨hj, hjm⟩ ↦ ⟨?_, hjm⟩⟩
      by_cases hjk : j.val = k
      · have hji : j = idx := Fin.ext hjk
        exact False.elim (hlmax (hji ▸ hjm))
      · omega

/-- The number of `.level` steps in `setPathSteps σ` equals `σ.lmax`, the number of left-to-right
maxima of `σ`. -/
theorem count_level_setPathSteps {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (setPathSteps σ).count .level = σ.lmax := by
  have h := count_level_setPathSteps_prefix σ n (le_refl n)
  rw [List.take_of_length_le (by simp), ← setPathSteps_def] at h
  rw [h, Equiv.Perm.lmax_def]; congr 1; ext i; simp [Equiv.Perm.mem_lmaxSet_iff]

/-- Equivalence relation on `Equiv.Perm (Fin n)` asserting that `σ` and `τ` have the exact same
left-to-right maximum positions and take identical values at all such positions. -/
def SameLmaxData {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n,
    (σ.IsLeftToRightMaxAt i ↔ τ.IsLeftToRightMaxAt i) ∧
      (σ.IsLeftToRightMaxAt i → σ i = τ i)

/-- Definitional unfolding of `SameLmaxData`. -/
theorem sameLmaxData_def {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    SameLmaxData σ τ =
      ∀ i : Fin n,
        (σ.IsLeftToRightMaxAt i ↔ τ.IsLeftToRightMaxAt i) ∧
          (σ.IsLeftToRightMaxAt i → σ i = τ i) := rfl

/-- Characterization of `SameLmaxData` at every position `i : Fin n`. -/
@[simp, grind =] theorem sameLmaxData_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    SameLmaxData σ τ ↔
      ∀ i : Fin n,
        (σ.IsLeftToRightMaxAt i ↔ τ.IsLeftToRightMaxAt i) ∧
          (σ.IsLeftToRightMaxAt i → σ i = τ i) := Iff.rfl

/-- Computable decidability of `SameLmaxData`. -/
instance instDecidableSameLmaxData {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    Decidable (SameLmaxData σ τ) :=
  inferInstanceAs
    (Decidable (∀ i : Fin n,
      (σ.IsLeftToRightMaxAt i ↔ τ.IsLeftToRightMaxAt i) ∧
        (σ.IsLeftToRightMaxAt i → σ i = τ i)))

/-- Reflexivity of `SameLmaxData`. -/
@[refl] theorem SameLmaxData.refl {n : ℕ} (σ : Equiv.Perm (Fin n)) : SameLmaxData σ σ :=
  fun _ ↦ ⟨Iff.rfl, fun _ ↦ rfl⟩

/-- Symmetry of `SameLmaxData`. -/
@[symm] theorem SameLmaxData.symm {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : SameLmaxData σ τ) :
    SameLmaxData τ σ := fun i ↦
  ⟨(h i).1.symm, fun hi ↦ ((h i).2 ((h i).1.mpr hi)).symm⟩

/-- Transitivity of `SameLmaxData`. -/
@[trans] theorem SameLmaxData.trans {n : ℕ} {σ τ ρ : Equiv.Perm (Fin n)}
    (h1 : SameLmaxData σ τ) (h2 : SameLmaxData τ ρ) : SameLmaxData σ ρ := fun i ↦
  ⟨(h1 i).1.trans (h2 i).1, fun hi ↦ ((h1 i).2 hi).trans ((h2 i).2 ((h1 i).1.mp hi))⟩

/-- Permutations with `SameLmaxData` have equal `lmaxSet`. -/
theorem SameLmaxData.lmaxSet_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : SameLmaxData σ τ) :
    σ.lmaxSet = τ.lmaxSet := by
  ext i; rw [Equiv.Perm.mem_lmaxSet_iff, Equiv.Perm.mem_lmaxSet_iff]; exact (h i).1

/-- Permutations with `SameLmaxData` have equal `lmax` count. -/
theorem SameLmaxData.lmax_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : SameLmaxData σ τ) :
    σ.lmax = τ.lmax := by rw [Equiv.Perm.lmax_def, Equiv.Perm.lmax_def, h.lmaxSet_eq]

private lemma replicate_up_append_level_inj :
    ∀ {a b : ℕ} {u v : List Combinatorics.MotzkinStep},
      List.replicate a .up ++ (.level :: u) = List.replicate b .up ++ (.level :: v) →
        a = b ∧ u = v
  | 0, 0, _, _, h => ⟨rfl, by simpa using h⟩
  | 0, b + 1, _, _, h => by rw [List.replicate_succ] at h; simp at h
  | a + 1, 0, _, _, h => by rw [List.replicate_succ] at h; simp at h
  | a + 1, b + 1, u, v, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
    rcases replicate_up_append_level_inj h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

private lemma replicate_up_append_level_ne_down_cons (a : ℕ)
    (u v : List Combinatorics.MotzkinStep) :
    List.replicate a .up ++ (.level :: u) ≠ .down :: v := by
  cases a with | zero => simp | succ _ => rw [List.replicate_succ]; simp

private lemma setPathStepsAux_ne_nil {n : ℕ} (wm : ℕ) (x : Fin n) (xs : List (Fin n)) :
    setPathStepsAux wm (x :: xs) ≠ [] := by
  rw [setPathStepsAux_cons]; split_ifs <;> simp

private lemma setPathStepsAux_eq_iff {n : ℕ} :
    ∀ (wm : ℕ) (xs ys : List (Fin n)),
      setPathStepsAux wm xs = setPathStepsAux wm ys ↔
        xs.length = ys.length ∧
          ∀ (k : ℕ) (hx : k < xs.length) (hy : k < ys.length),
            (watermarkAux wm (xs.take k) ≤ xs[k].val ↔
              watermarkAux wm (ys.take k) ≤ ys[k].val) ∧
              (watermarkAux wm (xs.take k) ≤ xs[k].val → xs[k] = ys[k])
  | wm, [], [] => by simp
  | wm, [], y :: ys =>
    ⟨fun h ↦ absurd h.symm (setPathStepsAux_ne_nil wm y ys), fun ⟨h, _⟩ ↦ by simp at h⟩
  | wm, x :: xs, [] =>
    ⟨fun h ↦ absurd h (setPathStepsAux_ne_nil wm x xs), fun ⟨h, _⟩ ↦ by simp at h⟩
  | wm, x :: xs, y :: ys => by
    constructor
    · intro h
      rw [setPathStepsAux_cons, setPathStepsAux_cons] at h
      split_ifs at h with hx hy hy
      · rw [List.append_assoc, List.append_assoc] at h
        rcases replicate_up_append_level_inj h with ⟨hsub, htail⟩
        obtain rfl : x = y := Fin.ext (by omega)
        rcases (setPathStepsAux_eq_iff (x.val + 1) xs ys).mp htail with ⟨hlen, hrest⟩
        refine ⟨by simp [hlen], fun k hk₁ hk₂ ↦ ?_⟩
        cases k with
        | zero => simp [watermarkAux, hx]
        | succ k' =>
          simpa [watermarkAux, Nat.max_eq_right (by omega : wm ≤ x.val + 1)] using
            hrest k' (Nat.lt_of_succ_lt_succ hk₁) (Nat.lt_of_succ_lt_succ hk₂)
      · rw [List.append_assoc] at h
        exact False.elim (replicate_up_append_level_ne_down_cons _ _ _ h)
      · rw [List.append_assoc] at h
        exact False.elim (replicate_up_append_level_ne_down_cons _ _ _ h.symm)
      · rw [List.cons.injEq] at h
        rcases (setPathStepsAux_eq_iff wm xs ys).mp h.2 with ⟨hlen, hrest⟩
        refine ⟨by simp [hlen], fun k hk₁ hk₂ ↦ ?_⟩
        cases k with
        | zero => simp [watermarkAux, hx, hy]
        | succ k' =>
          simpa [watermarkAux, Nat.max_eq_left (by omega : x.val + 1 ≤ wm),
            Nat.max_eq_left (by omega : y.val + 1 ≤ wm)] using
              hrest k' (Nat.lt_of_succ_lt_succ hk₁) (Nat.lt_of_succ_lt_succ hk₂)
    · rintro ⟨hlen, hcond⟩
      have h0 := hcond 0 (Nat.succ_pos _) (Nat.succ_pos _)
      simp only [List.take_zero, watermarkAux, List.getElem_cons_zero] at h0
      rw [setPathStepsAux_cons, setPathStepsAux_cons]
      split_ifs with hx hy hy
      · obtain rfl : x = y := h0.2 hx
        congr 1
        refine (setPathStepsAux_eq_iff (x.val + 1) xs ys).mpr
          ⟨by simpa using hlen, fun k h₁ h₂ ↦ ?_⟩
        simpa [watermarkAux, Nat.max_eq_right (by omega : wm ≤ x.val + 1)] using
          hcond (k + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
      · exact absurd (h0.1.mp hx) hy
      · exact absurd (h0.1.mpr hy) hx
      · congr 1
        refine (setPathStepsAux_eq_iff wm xs ys).mpr ⟨by simpa using hlen, fun k h₁ h₂ ↦ ?_⟩
        simpa [watermarkAux, Nat.max_eq_left (by omega : x.val + 1 ≤ wm),
          Nat.max_eq_left (by omega : y.val + 1 ≤ wm)] using
            hcond (k + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)

/-- Two permutations `σ, τ : Equiv.Perm (Fin n)` have the same `setPathSteps` if and only if they
share the same left-to-right maximum positions and values (`SameLmaxData σ τ`). -/
theorem setPathSteps_eq_iff_sameLmaxData {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    setPathSteps σ = setPathSteps τ ↔ SameLmaxData σ τ := by
  rw [setPathSteps_def, setPathSteps_def, setPathStepsAux_eq_iff, sameLmaxData_iff]
  simp only [List.length_map, List.length_finRange, true_and]
  constructor
  · intro h i
    have hi := h i.val (by simp) (by simp)
    simp only [← List.map_take, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] at hi
    rwa [← foldl_watermark_eq_watermarkAux, ← foldl_watermark_eq_watermarkAux,
      ← setWatermark_def, ← setWatermark_def, setWatermark_le_apply_iff_isLeftToRightMaxAt,
      setWatermark_le_apply_iff_isLeftToRightMaxAt] at hi
  · intro h k hk₁ _
    have hk : k < n := by simpa using hk₁
    have hi := h ⟨k, hk⟩
    rw [← setWatermark_le_apply_iff_isLeftToRightMaxAt,
      ← setWatermark_le_apply_iff_isLeftToRightMaxAt, setWatermark_def, setWatermark_def,
      foldl_watermark_eq_watermarkAux, foldl_watermark_eq_watermarkAux] at hi
    simpa [← List.map_take] using hi

/-- Two permutations `σ, τ : Equiv.Perm (Fin n)` have the same canonical peakless weak Dyck path
`setPath σ = setPath τ` if and only if they share the same left-to-right maximum positions and
values (`SameLmaxData σ τ`). -/
theorem setPath_eq_iff_sameLmaxData {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    setPath σ = setPath τ ↔ SameLmaxData σ τ := by
  rw [Subtype.ext_iff, Subtype.ext_iff, setPath_coe_steps, setPath_coe_steps,
    setPathSteps_eq_iff_sameLmaxData]

end Papers.arxiv_1201_6580
