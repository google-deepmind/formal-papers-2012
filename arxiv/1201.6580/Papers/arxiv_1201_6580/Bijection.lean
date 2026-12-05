module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Stackable and queueable
   permutations", arXiv:1201.6580, https://arxiv.org/abs/1201.6580v1. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1201_6580.Stackable
public import Papers.arxiv_1201_6580.Queueable

/-!
# The Natural Bijection, Set-Storage Minimization, `stackit`/`queueit`, and Worked Example

Unrestricted set-storage machine realizing every permutation of `Fin n`, strict global
minimization of the set-storage fee `stepStorageFee` uniquely by `setPath σ`, idempotent
projections `stackit` and `queueit` with their fiber and cross-absorption laws, the natural
bijection between stackable (`312`-avoiding) and queueable (`321`-avoiding) permutations, its
mistaken-container operational semantics, its equivalence with the Simion–Schmidt left-to-right
maxima correspondence and the Knuth–Richards `DyckWord` factorization, and the complete worked
seven-element example, formalized under standard Lean axioms.

## Main declarations

- `SetStorageState`, `setStorageInit`, `SetStorageStep`, `SetStorageTrace`, `IsSetObtainable`,
  `setStorageTrace_setPath`, `isSetObtainable_all`, `isWeakDyckSteps_of_setStorageTrace`,
  `exists_prefix_trace_storage_card_eq_stepHeight`, `setStorageTrace_peakless_iff_eq_setPath`,
  `stepStorageFee_setPath_le_of_setStorageTrace`,
  `stepStorageFee_eq_setPath_iff_of_setStorageTrace`.
- `stackit`, `queueit`, `isStackable_stackit`, `isQueueable_queueit`, `setPath_stackit`,
  `setPath_queueit`, `stackit_stackit`, `queueit_queueit`, `stackit_queueit`, `queueit_stackit`,
  `stackit_eq_iff_sameLmaxData`, `queueit_eq_iff_sameLmaxData`, `not_injective_setPath`,
  `not_injective_stackit`, `not_injective_queueit`.
- `stackableEquivQueueable`, `avoids312EquivAvoids321`, `queueTransferTrace_setPath_stackable`,
  `stackTransferTrace_setPath_queueable`, `existsUnique_avoidsPattern_perm321_sameLmaxData`,
  `existsUnique_avoidsPattern_perm312_sameLmaxData`, `avoids312EquivAvoids321_iff_sameLmaxData`,
  `richardsDyckWordEquivQueueable`, `stackableEquivQueueable_eq_knuth_richards`.
- `exampleStackPerm7`, `exampleQueuePerm7`, `example_fin7_correspondence`.

## Source correspondence

- `knuth.tex` (`arXiv:1201.6580v1`):
  - Abstract and Section 2 (lines 30–40, 70–110): natural bijection between `312`-avoiding
    (stackable) and `321`-avoiding (queueable) permutations and Simion–Schmidt equivalence.
  - Section 3 and Figure 1 (lines 112–283): worked seven-element stack/queue traces
    `(2, 1, 5, 7, 6, 4, 3)` and `(2, 1, 5, 7, 3, 4, 6)` sharing `doyleQueueExample7Path` with
    height profile `[0, 1, 1, 0, 1, 2, 2, 3, 3, 2, 1, 0]`.
  - Section 5 (lines 513–566): peakless-path bijection, Knuth–Richards factorization,
    mistaken-container semantics, unrestricted set storage with storage-fee minimization,
    many-to-one correspondence for `n ≥ 3`, and idempotent projections `stackit` and `queueit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_6580

/-! ### 1. Unrestricted set storage machine and minimal-cost realization -/

/-- Instantaneous configuration of an unrestricted set-storage machine on `Fin n`. -/
@[ext] structure SetStorageState (n : ℕ) where
  /-- Remaining unread elements in the input stream, ordered from front to back. -/
  input : List (Fin n)
  /-- Elements currently held in the unordered finite set storage. -/
  storage : Finset (Fin n)
  /-- Elements emitted so far to the output stream, ordered from first to most recent. -/
  output : List (Fin n)
  deriving DecidableEq

/-- Initial configuration of the unrestricted set-storage machine on `Fin n`. -/
def setStorageInit (n : ℕ) : SetStorageState n := ⟨List.finRange n, ∅, []⟩
/-- Definitional unfolding of `setStorageInit`. -/
theorem setStorageInit_def (n : ℕ) : setStorageInit n = ⟨List.finRange n, ∅, []⟩ := rfl
/-- The initial input stream of `setStorageInit n` is `List.finRange n`. -/
@[simp, grind =] theorem setStorageInit_input (n : ℕ) :
    (setStorageInit n).input = List.finRange n := rfl
/-- The initial storage of `setStorageInit n` is empty. -/
@[simp, grind =] theorem setStorageInit_storage (n : ℕ) : (setStorageInit n).storage = ∅ := rfl
/-- The initial output stream of `setStorageInit n` is empty. -/
@[simp, grind =] theorem setStorageInit_output (n : ℕ) : (setStorageInit n).output = [] := rfl

/-- Single-step operational semantics of an unrestricted set-storage machine with direct
input-to-output transfers, indexed by `Combinatorics.MotzkinStep`. -/
inductive SetStorageStep {n : ℕ} :
    Combinatorics.MotzkinStep → SetStorageState n → SetStorageState n → Prop
  /-- Move the head element `x` of the input stream into the finite set storage. -/
  | insert (x : Fin n) (inp : List (Fin n)) (st : Finset (Fin n)) (out : List (Fin n)) :
      SetStorageStep .up ⟨x :: inp, st, out⟩ ⟨inp, insert x st, out⟩
  /-- Transfer the head element `x` directly from the input stream to the end of the output. -/
  | transfer (x : Fin n) (inp : List (Fin n)) (st : Finset (Fin n)) (out : List (Fin n)) :
      SetStorageStep .level ⟨x :: inp, st, out⟩ ⟨inp, st, out ++ [x]⟩
  /-- Extract an arbitrary element `x ∈ st` from the set storage to the end of the output. -/
  | extract (x : Fin n) (inp : List (Fin n)) (st : Finset (Fin n)) (out : List (Fin n)) :
      x ∈ st → SetStorageStep .down ⟨inp, st, out⟩ ⟨inp, st.erase x, out ++ [x]⟩

/-- Multi-step execution trace of the unrestricted set-storage machine along a
`List Combinatorics.MotzkinStep`. -/
inductive SetStorageTrace {n : ℕ} :
    List Combinatorics.MotzkinStep → SetStorageState n → SetStorageState n → Prop
  /-- The empty operation sequence leaves every set-storage state unchanged. -/
  | nil (s : SetStorageState n) : SetStorageTrace [] s s
  /-- Execute one `SetStorageStep` followed by a remaining `SetStorageTrace`. -/
  | cons {op : Combinatorics.MotzkinStep} {ops : List Combinatorics.MotzkinStep}
      {s₁ s₂ s₃ : SetStorageState n} :
      SetStorageStep op s₁ s₂ → SetStorageTrace ops s₂ s₃ → SetStorageTrace (op :: ops) s₁ s₃

/-- Concatenation of two `SetStorageTrace` executions across an intermediate state. -/
theorem SetStorageTrace.append {n : ℕ} {ops₁ ops₂ : List Combinatorics.MotzkinStep}
    {s₁ s₂ s₃ : SetStorageState n}
    (h₁ : SetStorageTrace ops₁ s₁ s₂) (h₂ : SetStorageTrace ops₂ s₂ s₃) :
    SetStorageTrace (ops₁ ++ ops₂) s₁ s₃ := by
  induction h₁ with | nil _ => exact h₂ | cons hs _ ih => exact .cons hs (ih h₂)
/-- Inversion of `SetStorageTrace` on `[]`. -/
@[simp, grind =] theorem setStorageTrace_nil_iff {n : ℕ} (s₁ s₂ : SetStorageState n) :
    SetStorageTrace [] s₁ s₂ ↔ s₁ = s₂ := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil s₁⟩
/-- Inversion of `SetStorageTrace` on `op :: ops`. -/
@[simp, grind =] theorem setStorageTrace_cons_iff {n : ℕ} (op : Combinatorics.MotzkinStep)
    (ops : List Combinatorics.MotzkinStep) (s₁ s₃ : SetStorageState n) :
    SetStorageTrace (op :: ops) s₁ s₃ ↔
      ∃ s₂, SetStorageStep op s₁ s₂ ∧ SetStorageTrace ops s₂ s₃ :=
  ⟨fun h ↦ by cases h with | cons hs ht => exact ⟨_, hs, ht⟩, fun ⟨_, hs, ht⟩ ↦ .cons hs ht⟩
/-- Splitting equivalence for `SetStorageTrace` across list concatenation `ops₁ ++ ops₂`. -/
theorem setStorageTrace_append_iff {n : ℕ} (ops₁ ops₂ : List Combinatorics.MotzkinStep)
    (s₁ s₃ : SetStorageState n) :
    SetStorageTrace (ops₁ ++ ops₂) s₁ s₃ ↔
      ∃ s₂, SetStorageTrace ops₁ s₁ s₂ ∧ SetStorageTrace ops₂ s₂ s₃ := by
  induction ops₁ generalizing s₁ with
  | nil => simp
  | cons op ops ih =>
    simp only [List.cons_append, setStorageTrace_cons_iff, ih]
    exact ⟨fun ⟨s₂, hs, s₄, h₁, h₂⟩ ↦ ⟨s₄, ⟨s₂, hs, h₁⟩, h₂⟩,
      fun ⟨s₄, ⟨s₂, hs, h₁⟩, h₂⟩ ↦ ⟨s₂, hs, s₄, h₁, h₂⟩⟩

/-- A permutation `σ : Equiv.Perm (Fin n)` is obtainable using unrestricted set storage if some
`List Combinatorics.MotzkinStep` transforms `setStorageInit n` into
`⟨[], ∅, (List.finRange n).map σ⟩`. -/
def IsSetObtainable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ ops : List Combinatorics.MotzkinStep,
    SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩
/-- Definitional unfolding of `IsSetObtainable`. -/
theorem isSetObtainable_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsSetObtainable σ = (∃ ops : List Combinatorics.MotzkinStep,
      SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩) := rfl
/-- Existential trace characterization of `IsSetObtainable`. -/
@[simp, grind =] theorem isSetObtainable_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsSetObtainable σ ↔ ∃ ops : List Combinatorics.MotzkinStep,
      SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩ := Iff.rfl

private lemma count_motzkinStep_cons (a x : Combinatorics.MotzkinStep)
    (t : List Combinatorics.MotzkinStep) :
    (a :: t).count x = (if a = x then 1 else 0) + t.count x := by
  cases a <;> cases x <;> simp <;> omega
private lemma take_succ_finRange {n : ℕ} (x : Fin n) :
    (List.finRange n).take (x.val + 1) = (List.finRange n).take x.val ++ [x] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp)]
  exact congrArg ((List.finRange n).take x.val ++ [·]) (Fin.ext (by simp))
private lemma drop_finRange_cons {n b : ℕ} (hb : b < n) :
    (List.finRange n).drop b = ⟨b, hb⟩ :: (List.finRange n).drop (b + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hb)]
  exact congrArg (· :: (List.finRange n).drop (b + 1)) (Fin.ext (by simp))
private lemma finRange_drop_split_at {n a b : ℕ} (hab : a ≤ b) (hb : b < n) :
    (List.finRange n).drop a =
      ((List.finRange n).take b).drop a ++ (⟨b, hb⟩ :: (List.finRange n).drop (b + 1)) := by
  have hlen : ((List.finRange n).take b).length = b := by simp [Nat.le_of_lt hb]
  have hdrop : (List.finRange n).drop a =
      ((List.finRange n).take b).drop a ++ (List.finRange n).drop b := by
    conv_lhs => rw [← List.take_append_drop b (List.finRange n)]
    rw [List.drop_append_of_le_length (by omega)]
  rw [hdrop, drop_finRange_cons hb]
private lemma mem_drop_take_finRange_iff {n a b : ℕ} (hab : a ≤ b) (hb : b < n) (x : Fin n) :
    x ∈ ((List.finRange n).take b).drop a ↔ a ≤ x.val ∧ x.val < b := by
  constructor
  · intro hx; rcases List.mem_iff_getElem.mp hx with ⟨r, hr, hget⟩
    have hval := congrArg Fin.val hget
    simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast] at hval
    simp only [List.length_drop, List.length_take, List.length_finRange] at hr; omega
  · rintro ⟨hax, hxb⟩; refine List.mem_iff_getElem.mpr ⟨x.val - a, ?_, Fin.ext ?_⟩
    · simp only [List.length_drop, List.length_take, List.length_finRange]; omega
    · simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega
private lemma trace_insert_list {n : ℕ} :
    ∀ (xs inp : List (Fin n)) (st : Finset (Fin n)) (out : List (Fin n)),
      SetStorageTrace (List.replicate xs.length .up)
        ⟨xs ++ inp, st, out⟩ ⟨inp, st ∪ xs.toFinset, out⟩
  | [], _, _, _ => by simp
  | x :: xs, inp, st, out => by
    have hrest := trace_insert_list xs inp (insert x st) out
    have hst : insert x st ∪ xs.toFinset = st ∪ (x :: xs).toFinset := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    rw [hst] at hrest
    simpa [List.replicate_succ] using SetStorageTrace.cons (.insert x (xs ++ inp) st out) hrest
private def setStorageAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.val < setWatermark σ k ∧ k ≤ (σ.symm x).val
private def setStorageMachineState {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : SetStorageState n :=
  ⟨(List.finRange n).drop (setWatermark σ k), setStorageAt σ k, ((List.finRange n).take k).map σ⟩
private lemma symm_val_ne_of_val_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) {i x : Fin n}
    (hlt : x.val < (σ i).val) : (σ.symm x).val ≠ i.val := fun heq ↦ by
  have hx : x = σ i := by simpa using congrArg σ (Fin.ext heq : σ.symm x = i)
  rw [hx] at hlt; exact Nat.lt_irrefl _ hlt
private lemma setStorageAt_step_lmax {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hle : setWatermark σ i.val ≤ (σ i).val) :
    setStorageAt σ i.val ∪
        (((List.finRange n).take (σ i).val).drop (setWatermark σ i.val)).toFinset =
      setStorageAt σ (i.val + 1) := by
  have hwm_succ : setWatermark σ (i.val + 1) = (σ i).val + 1 := by rw [setWatermark_succ]; omega
  ext x
  simp only [Finset.mem_union, List.mem_toFinset, mem_drop_take_finRange_iff hle (σ i).isLt,
    setStorageAt, Finset.mem_filter, Finset.mem_univ, true_and, hwm_succ]
  refine ⟨?_, ?_⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := symm_val_ne_of_val_lt σ (by omega : x.val < (σ i).val); exact ⟨by omega, by omega⟩
    · have hge : i.val ≤ (σ.symm x).val := by
        by_contra hlt_idx
        have hwm := (setWatermark_le_iff σ i.val (setWatermark σ i.val)).mp (le_refl _)
          (σ.symm x) (by omega)
        rw [σ.apply_symm_apply] at hwm; omega
      have := symm_val_ne_of_val_lt σ h2; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    have hne : x ≠ σ i := fun hx ↦ by
      have heq := congrArg (fun t ↦ (σ.symm t).val) hx; simp at heq; omega
    have hlt_v : x.val < (σ i).val := lt_of_le_of_ne (by omega) (fun hv ↦ hne (Fin.ext hv))
    by_cases hwm : x.val < setWatermark σ i.val
    · exact Or.inl ⟨hwm, by omega⟩
    · exact Or.inr ⟨by omega, hlt_v⟩
private lemma setStorageAt_step_nonLmax {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hlt : (σ i).val < setWatermark σ i.val) :
    σ i ∈ setStorageAt σ i.val ∧
      (setStorageAt σ i.val).erase (σ i) = setStorageAt σ (i.val + 1) := by
  have hwm_succ : setWatermark σ (i.val + 1) = setWatermark σ i.val := by
    rw [setWatermark_succ]; omega
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, by simp⟩, ?_⟩
  ext x
  simp only [Finset.mem_erase, setStorageAt, Finset.mem_filter, Finset.mem_univ, true_and, hwm_succ]
  exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨h1, by
      have hne_idx : (σ.symm x).val ≠ i.val := fun heq ↦
        hne (by simpa using congrArg σ (Fin.ext heq : σ.symm x = i))
      omega⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun hx ↦ by
      have heq := congrArg (fun t ↦ (σ.symm t).val) hx; simp at heq; omega, h1, by omega⟩⟩
private lemma setStorageTrace_setPathSteps_from {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∀ d k : ℕ, k + d = n →
      SetStorageTrace (setPathStepsAux (setWatermark σ k) (((List.finRange n).drop k).map σ))
        (setStorageMachineState σ k) ⟨[], ∅, (List.finRange n).map σ⟩
  | 0, k, hkd => by
    obtain rfl : k = n := by omega
    have hst_empty : setStorageAt σ k = ∅ := by
      ext x; simp only [setStorageAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and, not_le]; intro _; exact (σ.symm x).isLt
    have hst : setStorageMachineState σ k = ⟨[], ∅, (List.finRange k).map σ⟩ := by
      simp [setStorageMachineState, hst_empty]
    rw [List.drop_of_length_le (by simp), List.map_nil, setPathStepsAux_nil, hst]; exact .nil _
  | d + 1, k, hkd => by
    have hk : k < n := by omega
    let i : Fin n := ⟨k, hk⟩
    have hdrop : ((List.finRange n).drop k).map σ = σ i :: ((List.finRange n).drop (k + 1)).map σ :=
      by rw [drop_finRange_cons hk, List.map_cons]
    have hih := setStorageTrace_setPathSteps_from σ d (k + 1) (by omega)
    have hout_next : ((List.finRange n).take k).map σ ++ [σ i] =
        ((List.finRange n).take (k + 1)).map σ := by
      change ((List.finRange n).take i.val).map σ ++ [σ i] =
        ((List.finRange n).take (i.val + 1)).map σ
      rw [take_succ_finRange i, List.map_append, List.map_singleton]
    rw [hdrop, setPathStepsAux_cons]; split_ifs with hle
    · let mid := ((List.finRange n).take (σ i).val).drop (setWatermark σ i.val)
      have hmid_len : mid.length = (σ i).val - setWatermark σ i.val := by
        simp [mid, Nat.le_of_lt (σ i).isLt]
      have hinp_eq : (List.finRange n).drop (setWatermark σ k) =
          mid ++ (σ i :: (List.finRange n).drop ((σ i).val + 1)) := by
        simpa [mid, i] using finRange_drop_split_at hle (σ i).isLt
      have hwm_next : setWatermark σ (k + 1) = (σ i).val + 1 := by
        simpa [i, Nat.max_eq_right (by omega : setWatermark σ k ≤ (σ i).val + 1)] using
          setWatermark_succ σ i
      have hst_next : setStorageAt σ k ∪ mid.toFinset = setStorageAt σ (k + 1) :=
        setStorageAt_step_lmax σ i hle
      have h1 : SetStorageTrace (List.replicate ((σ i).val - setWatermark σ k) .up)
          (setStorageMachineState σ k) ⟨σ i :: (List.finRange n).drop ((σ i).val + 1),
            setStorageAt σ k ∪ mid.toFinset, ((List.finRange n).take k).map σ⟩ := by
        simpa only [setStorageMachineState, hinp_eq, hmid_len] using trace_insert_list mid
          (σ i :: (List.finRange n).drop ((σ i).val + 1)) (setStorageAt σ k)
          (((List.finRange n).take k).map σ)
      have hst : (⟨(List.finRange n).drop ((σ i).val + 1), setStorageAt σ k ∪ mid.toFinset,
          ((List.finRange n).take k).map σ ++ [σ i]⟩ : SetStorageState n) =
          setStorageMachineState σ (k + 1) := by
        simp only [setStorageMachineState, hwm_next, hst_next, hout_next]
      have h2 : SetStorageTrace [.level] ⟨σ i :: (List.finRange n).drop ((σ i).val + 1),
          setStorageAt σ k ∪ mid.toFinset, ((List.finRange n).take k).map σ⟩
          (setStorageMachineState σ (k + 1)) :=
        .cons (hst ▸ .transfer (σ i) ((List.finRange n).drop ((σ i).val + 1))
          (setStorageAt σ k ∪ mid.toFinset) (((List.finRange n).take k).map σ)) (.nil _)
      rw [← hwm_next]; exact (h1.append h2).append hih
    · have hwm_next : setWatermark σ (k + 1) = setWatermark σ k := by
        simpa [i, Nat.max_eq_left (by omega : (σ i).val + 1 ≤ setWatermark σ k)] using
          setWatermark_succ σ i
      rcases setStorageAt_step_nonLmax σ i (not_le.mp hle) with ⟨hmem, herase⟩
      have herase' : (setStorageAt σ k).erase (σ i) = setStorageAt σ (k + 1) := herase
      have hst₂ : (⟨(List.finRange n).drop (setWatermark σ k), (setStorageAt σ k).erase (σ i),
          ((List.finRange n).take k).map σ ++ [σ i]⟩ : SetStorageState n) =
          setStorageMachineState σ (k + 1) := by
        simp only [setStorageMachineState, hwm_next, herase', hout_next]
      rw [← hwm_next]
      exact .cons (hst₂ ▸ .extract (σ i) ((List.finRange n).drop (setWatermark σ k))
        (setStorageAt σ k) (((List.finRange n).take k).map σ) hmem) hih

/-- Every permutation `σ : Equiv.Perm (Fin n)` can be realized on the unrestricted set-storage
machine along its canonical peakless weak Dyck path `(setPath σ).1.1`. -/
theorem setStorageTrace_setPath {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SetStorageTrace (setPath σ).1.1 (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩ := by
  have htr := setStorageTrace_setPathSteps_from σ n 0 (zero_add n)
  have hinit : setStorageMachineState σ 0 = setStorageInit n := by
    simp [setStorageMachineState, setStorageAt, setStorageInit_def]
  rw [setWatermark_zero, List.drop_zero, ← setPathSteps_def, hinit] at htr
  simpa only [setPath_coe_steps] using htr
/-- Every permutation `σ : Equiv.Perm (Fin n)` is obtainable using unrestricted set storage. -/
theorem isSetObtainable_all {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsSetObtainable σ :=
  ⟨(setPath σ).1.1, setStorageTrace_setPath σ⟩

private def SetStorageInv {n : ℕ} (s : SetStorageState n) : Prop :=
  Multiset.ofList s.input + s.storage.val + Multiset.ofList s.output =
    Multiset.ofList (List.finRange n)
private lemma setStorageInv_init (n : ℕ) : SetStorageInv (setStorageInit n) := by
  simp [SetStorageInv, setStorageInit_def]
private lemma not_mem_storage_of_inv {n : ℕ} {x : Fin n} {inp out : List (Fin n)}
    {st : Finset (Fin n)} (hinv : SetStorageInv ⟨x :: inp, st, out⟩) : x ∉ st := by
  have hnd : (Multiset.ofList (x :: inp) + st.val + Multiset.ofList out).Nodup := by
    rw [SetStorageInv] at hinv; rw [hinv]; exact Multiset.coe_nodup.mpr (List.nodup_finRange n)
  have hnd' : (x ::ₘ (Multiset.ofList inp + st.val + Multiset.ofList out)).Nodup := by
    rw [← Multiset.cons_add, ← Multiset.cons_add]; exact hnd
  intro hx; exact (Multiset.nodup_cons.mp hnd').1
    (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hx))))
private lemma multiset_ofList_append_singleton {α : Type*} (l : List α) (x : α) :
    Multiset.ofList (l ++ [x]) = {x} + Multiset.ofList l := by
  rw [Multiset.singleton_add]; exact Multiset.coe_eq_coe.mpr (List.perm_append_singleton x l)
private lemma setStorageStep_invariants {n : ℕ} {op : Combinatorics.MotzkinStep}
    {s₁ s₂ : SetStorageState n} (hs : SetStorageStep op s₁ s₂) (hinv : SetStorageInv s₁) :
    SetStorageInv s₂ ∧
      s₂.input.length + [op].count .up + [op].count .level = s₁.input.length ∧
      s₁.storage.card + [op].count .up = s₂.storage.card + [op].count .down := by
  cases hs with
  | insert x inp st out =>
    have hx_not := not_mem_storage_of_inv hinv
    have h0 : ({x} : Multiset (Fin n)) + Multiset.ofList inp = Multiset.ofList (x :: inp) :=
      Multiset.singleton_add x _
    have hinv₂ : SetStorageInv ⟨inp, insert x st, out⟩ := by
      rw [SetStorageInv] at hinv ⊢; dsimp only at hinv ⊢
      rw [Finset.insert_val, Multiset.ndinsert_of_notMem hx_not, ← Multiset.singleton_add,
        ← hinv, ← h0]; ac_rfl
    exact ⟨hinv₂, by simp, by simp [Finset.card_insert_of_notMem hx_not]⟩
  | transfer x inp st out =>
    have h0 : ({x} : Multiset (Fin n)) + Multiset.ofList inp = Multiset.ofList (x :: inp) :=
      Multiset.singleton_add x _
    have hinv₂ : SetStorageInv ⟨inp, st, out ++ [x]⟩ := by
      rw [SetStorageInv] at hinv ⊢; dsimp only at hinv ⊢
      rw [multiset_ofList_append_singleton, ← hinv, ← h0]; ac_rfl
    exact ⟨hinv₂, by simp, by simp⟩
  | extract x inp st out hx =>
    have hce : ({x} : Multiset (Fin n)) + st.val.erase x = st.val := by
      rw [Multiset.singleton_add]; exact Multiset.cons_erase hx
    have hinv₂ : SetStorageInv ⟨inp, st.erase x, out ++ [x]⟩ := by
      rw [SetStorageInv] at hinv ⊢; dsimp only at hinv ⊢
      rw [Finset.erase_val, multiset_ofList_append_singleton, ← hinv]
      conv_rhs => rw [← hce]
      ac_rfl
    exact ⟨hinv₂, by simp, by simp [Finset.card_erase_add_one hx]⟩

private lemma setStorageTrace_invariants {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : SetStorageState n} (h : SetStorageTrace ops s₁ s₂) (hinv : SetStorageInv s₁) :
    SetStorageInv s₂ ∧
      s₂.input.length + ops.count .up + ops.count .level = s₁.input.length ∧
      s₁.storage.card + ops.count .up = s₂.storage.card + ops.count .down := by
  induction h with
  | nil _ => exact ⟨hinv, by simp, by simp⟩
  | @cons op ops s₁ s₂ s₃ hs _ ih =>
    rcases setStorageStep_invariants hs hinv with ⟨hinv₂, hinp₁, hst₁⟩
    rcases ih hinv₂ with ⟨hinv₃, hinp₂, hst₂⟩
    simp only [count_motzkinStep_cons, List.count_nil, add_zero] at hinp₁ hst₁ ⊢
    exact ⟨hinv₃, by omega, by omega⟩

/-- Every complete `SetStorageTrace` from `setStorageInit n` to
`⟨[], ∅, (List.finRange n).map σ⟩` satisfies `IsWeakDyckSteps n ops`. -/
theorem isWeakDyckSteps_of_setStorageTrace {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {σ : Equiv.Perm (Fin n)}
    (h : SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩) :
    IsWeakDyckSteps n ops := by
  rcases setStorageTrace_invariants h (setStorageInv_init n) with ⟨_, hinp, hst⟩
  simp only [setStorageInit_input, setStorageInit_storage, List.length_finRange,
    List.length_nil, Finset.card_empty, zero_add] at hinp hst
  rw [isWeakDyckSteps_iff]; refine ⟨hst, fun t ↦ ?_, by omega⟩
  have hsplit : SetStorageTrace (ops.take t ++ ops.drop t) (setStorageInit n)
      ⟨[], ∅, (List.finRange n).map σ⟩ := by rwa [List.take_append_drop]
  rcases (setStorageTrace_append_iff _ _ _ _).mp hsplit with ⟨_, hpref, _⟩
  have hst' := (setStorageTrace_invariants hpref (setStorageInv_init n)).2.2
  simp only [setStorageInit_storage, Finset.card_empty, zero_add] at hst'; omega

/-- At every step index `t : ℕ` along a complete `SetStorageTrace` realizing `σ`, the prefix
reaches an intermediate state `s` with `s.storage.card = stepHeight ops t`. -/
theorem exists_prefix_trace_storage_card_eq_stepHeight {n : ℕ}
    {ops : List Combinatorics.MotzkinStep} {σ : Equiv.Perm (Fin n)}
    (h : SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩) (t : ℕ) :
    ∃ s : SetStorageState n,
      SetStorageTrace (ops.take t) (setStorageInit n) s ∧
        SetStorageTrace (ops.drop t) s ⟨[], ∅, (List.finRange n).map σ⟩ ∧
        s.storage.card = stepHeight ops t := by
  have hsplit : SetStorageTrace (ops.take t ++ ops.drop t) (setStorageInit n)
      ⟨[], ∅, (List.finRange n).map σ⟩ := by rwa [List.take_append_drop]
  rcases (setStorageTrace_append_iff _ _ _ _).mp hsplit with ⟨s, h₁, h₂⟩
  have hst' := (setStorageTrace_invariants h₁ (setStorageInv_init n)).2.2
  simp only [setStorageInit_storage, Finset.card_empty, zero_add] at hst'
  rw [stepHeight_def]; exact ⟨s, h₁, h₂, by omega⟩

private lemma isPeaklessSteps_suffix {u v : List Combinatorics.MotzkinStep}
    (h : IsPeaklessSteps (u ++ v)) : IsPeaklessSteps v := by
  rw [isPeaklessSteps_iff] at h ⊢; rintro ⟨a, b, rfl⟩; exact h ⟨u ++ a, b, by simp⟩

private lemma peakless_decomposition :
    ∀ s : List Combinatorics.MotzkinStep, IsPeaklessSteps s →
      s = [] ∨ (∃ m : ℕ, s = List.replicate (m + 1) .up) ∨
        (∃ t : List Combinatorics.MotzkinStep, s = .down :: t) ∨
        (∃ (m : ℕ) (t : List Combinatorics.MotzkinStep), s = List.replicate m .up ++ (.level :: t))
  | [], _ => Or.inl rfl
  | .down :: t, _ => Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
  | .level :: t, _ => Or.inr (Or.inr (Or.inr ⟨0, t, rfl⟩))
  | .up :: t, hs => by
    rcases peakless_decomposition t (isPeaklessSteps_suffix (u := [.up]) hs) with
      rfl | ⟨m, rfl⟩ | ⟨t', rfl⟩ | ⟨m, t', rfl⟩
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inr (Or.inl ⟨m + 1, by simp [List.replicate_succ]⟩)
    · rw [isPeaklessSteps_cons_cons] at hs; exact False.elim (hs.1 ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨m + 1, t', by simp [List.replicate_succ]⟩))

private lemma cons_eq_drop_finRange {n wm : ℕ} {x : Fin n} {inp' : List (Fin n)}
    (hinp : x :: inp' = (List.finRange n).drop wm) :
    ∃ hlt : wm < n, x = ⟨wm, hlt⟩ ∧ inp' = (List.finRange n).drop (wm + 1) := by
  have hlt : wm < n := by
    by_contra hge; rw [List.drop_of_length_le (by simp; omega)] at hinp; cases hinp
  rw [drop_finRange_cons hlt, List.cons.injEq] at hinp; exact ⟨hlt, hinp.1, hinp.2⟩

private lemma inv_set_step_up_drop {n wm : ℕ} {st : Finset (Fin n)} {out : List (Fin n)}
    {s₂ : SetStorageState n} (hs : SetStorageStep .up ⟨(List.finRange n).drop wm, st, out⟩ s₂) :
    ∃ hlt : wm < n, s₂ = ⟨(List.finRange n).drop (wm + 1), insert ⟨wm, hlt⟩ st, out⟩ := by
  generalize hs₁ : (⟨(List.finRange n).drop wm, st, out⟩ : SetStorageState n) = s₁ at hs
  cases hs with | insert x inp' _ _ =>
    rcases SetStorageState.mk.inj hs₁.symm with ⟨hinp, rfl, rfl⟩
    rcases cons_eq_drop_finRange hinp with ⟨hlt, rfl, rfl⟩; exact ⟨hlt, rfl⟩

private lemma inv_set_step_level_drop {n wm : ℕ} {st : Finset (Fin n)} {out : List (Fin n)}
    {s₂ : SetStorageState n}
    (hs : SetStorageStep .level ⟨(List.finRange n).drop wm, st, out⟩ s₂) :
    ∃ hlt : wm < n, s₂ = ⟨(List.finRange n).drop (wm + 1), st, out ++ [⟨wm, hlt⟩]⟩ := by
  generalize hs₁ : (⟨(List.finRange n).drop wm, st, out⟩ : SetStorageState n) = s₁ at hs
  cases hs with | transfer x inp' _ _ =>
    rcases SetStorageState.mk.inj hs₁.symm with ⟨hinp, rfl, rfl⟩
    rcases cons_eq_drop_finRange hinp with ⟨hlt, rfl, rfl⟩; exact ⟨hlt, rfl⟩

private lemma inv_set_step_down_state {n : ℕ} {inp : List (Fin n)} {st : Finset (Fin n)}
    {out : List (Fin n)} {s₂ : SetStorageState n}
    (hs : SetStorageStep .down ⟨inp, st, out⟩ s₂) :
    ∃ x ∈ st, s₂ = ⟨inp, st.erase x, out ++ [x]⟩ := by
  generalize hs₁ : (⟨inp, st, out⟩ : SetStorageState n) = s₁ at hs
  cases hs with | extract x _ _ _ hx =>
    rcases SetStorageState.mk.inj hs₁.symm with ⟨rfl, rfl, rfl⟩; exact ⟨x, hx, rfl⟩

private lemma storage_nonempty_of_trace_replicate_up_succ {n : ℕ} :
    ∀ (m : ℕ) (s₁ s₂ : SetStorageState n),
      SetStorageTrace (List.replicate (m + 1) .up) s₁ s₂ → s₂.storage.Nonempty
  | 0, _, _, htr => by
    rw [List.replicate_succ, List.replicate_zero] at htr
    cases htr with | cons hs hnil =>
      cases hnil; cases hs with | insert x _ _ _ => exact ⟨x, Finset.mem_insert_self _ _⟩
  | m + 1, _, _, htr => by
    rw [List.replicate_succ] at htr
    cases htr with | cons _ hrest => exact storage_nonempty_of_trace_replicate_up_succ m _ _ hrest

private lemma inv_set_trace_replicate_up {n : ℕ} :
    ∀ (m wm : ℕ) (st : Finset (Fin n)) (out fullOut : List (Fin n))
      (rest : List Combinatorics.MotzkinStep), (∀ y ∈ st, y.val < wm) →
      SetStorageTrace (List.replicate m .up ++ (.level :: rest))
        ⟨(List.finRange n).drop wm, st, out⟩ ⟨[], ∅, fullOut⟩ →
      ∃ (hlt : wm + m < n) (st' : Finset (Fin n)), (∀ y ∈ st', y.val < wm + m + 1) ∧
        SetStorageTrace rest ⟨(List.finRange n).drop (wm + m + 1), st', out ++ [⟨wm + m, hlt⟩]⟩
          ⟨[], ∅, fullOut⟩
  | 0, wm, st, out, fullOut, rest, hst, htr => by
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero] at htr ⊢
    cases htr with | cons hs hrest =>
      rcases inv_set_step_level_drop hs with ⟨hlt, rfl⟩
      exact ⟨hlt, st, fun y hy ↦ Nat.lt_succ_of_lt (hst y hy), hrest⟩
  | m + 1, wm, st, out, fullOut, rest, hst, htr => by
    rw [List.replicate_succ, List.cons_append] at htr
    cases htr with | cons hs hrest =>
      rcases inv_set_step_up_drop hs with ⟨hlt₀, rfl⟩
      have hst₁ : ∀ y ∈ insert (⟨wm, hlt₀⟩ : Fin n) st, y.val < wm + 1 := fun y hy ↦
        (Finset.mem_insert.mp hy).elim (· ▸ Nat.lt_succ_self wm)
          (fun hyst ↦ Nat.lt_succ_of_lt (hst y hyst))
      rcases inv_set_trace_replicate_up m (wm + 1) (insert ⟨wm, hlt₀⟩ st)
        out fullOut rest hst₁ hrest with ⟨hlt, st', hst', htr'⟩
      have hadd : wm + 1 + m = wm + (m + 1) := by omega
      exact ⟨hadd ▸ hlt, st', fun y hy ↦ by have := hst' y hy; omega, by simpa [hadd] using htr'⟩

private lemma peakless_set_trace_eq_setPathStepsAux {n : ℕ} :
    ∀ (k : ℕ) (ops : List Combinatorics.MotzkinStep), ops.length = k → IsPeaklessSteps ops →
      ∀ (wm : ℕ) (st : Finset (Fin n)) (out fullOut : List (Fin n)), (∀ y ∈ st, y.val < wm) →
        SetStorageTrace ops ⟨(List.finRange n).drop wm, st, out⟩ ⟨[], ∅, fullOut⟩ →
        ∃ restOut : List (Fin n), fullOut = out ++ restOut ∧ setPathStepsAux wm restOut = ops := by
  intro k; refine Nat.strong_induction_on k fun len ih ops hlen hpkl wm st out fullOut hst htr ↦ ?_
  rcases peakless_decomposition ops hpkl with rfl | ⟨m, rfl⟩ | ⟨t, rfl⟩ | ⟨m, t, rfl⟩
  · generalize hs₁ : (⟨(List.finRange n).drop wm, st, out⟩ : SetStorageState n) = s₁ at htr
    generalize hs₂ : (⟨[], ∅, fullOut⟩ : SetStorageState n) = s₂ at htr
    cases htr; rcases SetStorageState.mk.inj (hs₁.trans hs₂.symm) with ⟨_, _, rfl⟩
    exact ⟨[], by simp, rfl⟩
  · exact False.elim
      (Finset.not_nonempty_empty (storage_nonempty_of_trace_replicate_up_succ m _ _ htr))
  · cases htr with | cons hs hrest =>
      rcases inv_set_step_down_state hs with ⟨x, hxst, rfl⟩
      rcases ih t.length (by simp [← hlen]) t rfl ((isPeaklessSteps_cons_down t).mp hpkl)
        wm (st.erase x) (out ++ [x]) fullOut
        (fun y hy ↦ hst y (Finset.erase_subset x st hy)) hrest with ⟨restOut', hfull, hsteps⟩
      refine ⟨x :: restOut', by simpa [List.append_assoc] using hfull, ?_⟩
      rw [setPathStepsAux_cons, ite_eq_right (not_le.mpr (hst x hxst)), hsteps]
  · rcases inv_set_trace_replicate_up m wm st out fullOut t hst htr with ⟨hlt, st', hst', htr'⟩
    have ht_pkl := (isPeaklessSteps_cons_level t).mp (isPeaklessSteps_suffix hpkl)
    rcases ih t.length (by simp [← hlen]; omega) t rfl ht_pkl (wm + m + 1) st'
      (out ++ [⟨wm + m, hlt⟩]) fullOut hst' htr' with ⟨restOut', hfull, hsteps⟩
    refine ⟨⟨wm + m, hlt⟩ :: restOut', by simpa [List.append_assoc] using hfull, ?_⟩
    rw [setPathStepsAux_cons, ite_eq_left (Nat.le_add_right wm m)]
    simpa [Nat.add_sub_cancel_left, List.append_assoc] using
      congrArg (fun l ↦ List.replicate m Combinatorics.MotzkinStep.up ++ (.level :: l)) hsteps

/-- Among all `SetStorageTrace` realizations of `σ`, an operation sequence `ops` is peakless if
and only if `ops = (setPath σ).1.1`. -/
theorem setStorageTrace_peakless_iff_eq_setPath {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {σ : Equiv.Perm (Fin n)}
    (h : SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩) :
    IsPeaklessSteps ops ↔ ops = (setPath σ).1.1 := by
  refine ⟨fun hpkl ↦ ?_, fun heq ↦ heq ▸ (setPath σ).2⟩
  have htr : SetStorageTrace ops ⟨(List.finRange n).drop 0, ∅, []⟩
      ⟨[], ∅, (List.finRange n).map σ⟩ := by simpa [setStorageInit_def] using h
  rcases peakless_set_trace_eq_setPathStepsAux ops.length ops rfl hpkl 0 ∅ []
    ((List.finRange n).map σ) (by simp) htr with ⟨restOut, hfull, hsteps⟩
  rw [List.nil_append] at hfull; subst hfull; rw [setPath_coe_steps, setPathSteps_def, hsteps]

private lemma setStorageTrace_peak_reduction {n : ℕ} {u v : List Combinatorics.MotzkinStep}
    {σ : Equiv.Perm (Fin n)} (h : SetStorageTrace (u ++ [.up, .down] ++ v)
      (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩) :
    ∃ ops' : List Combinatorics.MotzkinStep,
      SetStorageTrace ops' (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩ ∧
        stepStorageFee ops' < stepStorageFee (u ++ [.up, .down] ++ v) := by
  have hwd : IsWeakDyckSteps n (u ++ [.up, .down] ++ v) := isWeakDyckSteps_of_setStorageTrace h
  have hsplit₁ : SetStorageTrace (u ++ ([.up, .down] ++ v)) (setStorageInit n)
      ⟨[], ∅, (List.finRange n).map σ⟩ := by simpa [List.append_assoc] using h
  rcases (setStorageTrace_append_iff _ _ _ _).mp hsplit₁ with ⟨s₁, hu, hrest⟩
  rcases setStorageTrace_invariants hu (setStorageInv_init n) with ⟨hinv₁, _, hcard₁⟩
  simp only [setStorageInit_storage, Finset.card_empty, zero_add] at hcard₁
  have hu_dom : u.count .down ≤ u.count .up := by
    have hpref := ((isWeakDyckSteps_iff n _).mp hwd).2.1 u.length
    have htake : (u ++ [Combinatorics.MotzkinStep.up, .down] ++ v).take u.length = u := by
      rw [List.append_assoc, List.take_left]
    rwa [htake] at hpref
  have hheight : s₁.storage.card = stepHeight u u.length := by
    rw [stepHeight_of_length_le u (le_refl _)]; omega
  rcases (setStorageTrace_cons_iff _ _ _ _).mp hrest with ⟨s₂, hs_up, hrest'⟩
  rcases (setStorageTrace_cons_iff _ _ _ _).mp hrest' with ⟨s₃, hs_down, hv⟩
  cases hs_up with
  | insert x inp st out =>
    have hx_not := not_mem_storage_of_inv hinv₁
    cases hs_down with
    | extract y _ _ _ hy =>
      by_cases hyx : y = x
      · rcases hyx with rfl; rw [Finset.erase_insert hx_not] at hv
        refine ⟨u ++ [.level] ++ v, ?_, ?_⟩
        · simpa [List.append_assoc] using hu.append (.cons (.transfer y inp st out) hv)
        · have hred := stepStorageFee_replace_peak_level hwd; omega
      · have hy_st : y ∈ st := (Finset.mem_insert.mp hy).resolve_left hyx
        have hpos : 0 < stepHeight u u.length := by
          rw [← hheight]; exact Finset.card_pos.mpr ⟨y, hy_st⟩
        have herase_ins : (insert x st).erase y = insert x (st.erase y) := by
          ext z; simp only [Finset.mem_erase, Finset.mem_insert]
          exact ⟨fun ⟨hzy, hzx⟩ ↦ hzx.elim Or.inl (fun hz ↦ Or.inr ⟨hzy, hz⟩), fun hzx ↦
            hzx.elim (fun heq ↦ ⟨heq ▸ Ne.symm hyx, Or.inl heq⟩) fun ⟨hzy, hz⟩ ↦ ⟨hzy, Or.inr hz⟩⟩
        rw [herase_ins] at hv; refine ⟨u ++ [.down, .up] ++ v, ?_, ?_⟩
        · simpa [List.append_assoc] using hu.append (.cons (.extract y (x :: inp) st out hy_st)
            (.cons (.insert x inp (st.erase y) (out ++ [y])) hv))
        · have hred := stepStorageFee_swap_peak_of_pos_height v hpos; omega

private lemma setStorageTrace_optimality_aux {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    ∀ (fee : ℕ) (ops : List Combinatorics.MotzkinStep), stepStorageFee ops = fee →
      SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩ →
      (setPath σ).1.storageFee ≤ stepStorageFee ops ∧
        (ops ≠ (setPath σ).1.1 → (setPath σ).1.storageFee < stepStorageFee ops) := by
  intro fee; refine Nat.strong_induction_on fee fun k ih ops hfee htr ↦ ?_
  by_cases hpkl : IsPeaklessSteps ops
  · have heq := (setStorageTrace_peakless_iff_eq_setPath htr).mp hpkl
    exact ⟨le_of_eq (by rw [WeakDyckPath.storageFee_def, ← heq]), fun hne ↦ absurd heq hne⟩
  · rcases exists_peak_split_of_not_isPeaklessSteps hpkl with ⟨u, v, rfl⟩
    rcases setStorageTrace_peak_reduction htr with ⟨ops', htr', hlt⟩
    rcases ih (stepStorageFee ops') (hfee ▸ hlt) ops' rfl htr' with ⟨hle', _⟩
    exact ⟨hle'.trans hlt.le, fun _ ↦ lt_of_le_of_lt hle' hlt⟩

/-- Among all `SetStorageTrace` realizations of `σ`, the canonical peakless path `(setPath σ).1`
minimizes the aggregate storage fee `stepStorageFee ops`. -/
theorem stepStorageFee_setPath_le_of_setStorageTrace {n : ℕ}
    {ops : List Combinatorics.MotzkinStep} {σ : Equiv.Perm (Fin n)}
    (h : SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩) :
    (setPath σ).1.storageFee ≤ stepStorageFee ops :=
  (setStorageTrace_optimality_aux (stepStorageFee ops) ops rfl h).1

/-- Among all `SetStorageTrace` realizations of `σ`, `ops` achieves the minimum aggregate storage
fee `(setPath σ).1.storageFee` if and only if `ops = (setPath σ).1.1`. -/
theorem stepStorageFee_eq_setPath_iff_of_setStorageTrace {n : ℕ}
    {ops : List Combinatorics.MotzkinStep} {σ : Equiv.Perm (Fin n)}
    (h : SetStorageTrace ops (setStorageInit n) ⟨[], ∅, (List.finRange n).map σ⟩) :
    stepStorageFee ops = (setPath σ).1.storageFee ↔ ops = (setPath σ).1.1 := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [WeakDyckPath.storageFee_def, heq]⟩
  by_contra hne; exact absurd heq.symm
    (ne_of_lt ((setStorageTrace_optimality_aux (stepStorageFee ops) ops rfl h).2 hne))

/-! ### 2. Idempotent projections `stackit` and `queueit` -/

/-- Idempotent projection sending `σ` to the stackable permutation sharing `setPath σ`. -/
def stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  stackPermOfWeakDyck (setPath σ).1
/-- Definitional unfolding of `stackit`. -/
theorem stackit_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stackit σ = stackPermOfWeakDyck (setPath σ).1 := rfl
/-- Idempotent projection sending `σ` to the queueable permutation sharing `setPath σ`. -/
def queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  queuePermOfWeakDyck (setPath σ).1
/-- Definitional unfolding of `queueit`. -/
theorem queueit_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    queueit σ = queuePermOfWeakDyck (setPath σ).1 := rfl

/-- For every permutation `σ`, `stackit σ` avoids the pattern `312`. -/
theorem avoidsPattern_perm312_stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (stackit σ).AvoidsPattern PatternPerm.perm312 := by
  rw [stackit_def]; exact avoidsPattern_perm312_stackPermOfWeakDyck (setPath σ).1
/-- For every permutation `σ`, `stackit σ` is stackable. -/
theorem isStackable_stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsStackable (stackit σ) :=
  (isStackable_iff_avoidsPattern_perm312 _).mpr (avoidsPattern_perm312_stackit σ)
/-- For every permutation `σ`, `queueit σ` avoids the pattern `321`. -/
theorem avoidsPattern_perm321_queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (queueit σ).AvoidsPattern PatternPerm.perm321 := by
  rw [queueit_def]; exact avoidsPattern_perm321_queuePermOfWeakDyck (setPath σ).1
/-- For every permutation `σ`, `queueit σ` is queueable. -/
theorem isQueueable_queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsQueueable (queueit σ) :=
  (isQueueable_iff_avoidsPattern_perm321 _).mpr (avoidsPattern_perm321_queueit σ)
/-- Applying `setPath` after `stackit` recovers `setPath σ`. -/
@[simp] theorem setPath_stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    setPath (stackit σ) = setPath σ := by
  rw [stackit_def]; exact setPath_stackPermOfWeakDyck (setPath σ)
/-- Applying `setPath` after `queueit` recovers `setPath σ`. -/
@[simp] theorem setPath_queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    setPath (queueit σ) = setPath σ := by
  rw [queueit_def]; exact setPath_queuePermOfWeakDyck (setPath σ)
/-- `stackit σ` has the same left-to-right maximum positions and values as `σ`. -/
theorem sameLmaxData_stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) : SameLmaxData (stackit σ) σ :=
  (setPath_eq_iff_sameLmaxData (stackit σ) σ).mp (setPath_stackit σ)
/-- `queueit σ` has the same left-to-right maximum positions and values as `σ`. -/
theorem sameLmaxData_queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) : SameLmaxData (queueit σ) σ :=
  (setPath_eq_iff_sameLmaxData (queueit σ) σ).mp (setPath_queueit σ)

/-- `stackit σ = σ` holds if and only if `σ` avoids `312`. -/
theorem stackit_eq_self_iff_avoidsPattern_perm312 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stackit σ = σ ↔ σ.AvoidsPattern PatternPerm.perm312 :=
  ⟨fun h ↦ h ▸ avoidsPattern_perm312_stackit σ, fun h ↦ by
    rw [stackit_def]; exact stackPermOfWeakDyck_setPath_of_avoidsPattern_perm312 h⟩
/-- `stackit σ = σ` holds if and only if `σ` is stackable. -/
theorem stackit_eq_self_iff_isStackable {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stackit σ = σ ↔ IsStackable σ :=
  (stackit_eq_self_iff_avoidsPattern_perm312 σ).trans (isStackable_iff_avoidsPattern_perm312 σ).symm
/-- `queueit σ = σ` holds if and only if `σ` avoids `321`. -/
theorem queueit_eq_self_iff_avoidsPattern_perm321 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    queueit σ = σ ↔ σ.AvoidsPattern PatternPerm.perm321 :=
  ⟨fun h ↦ h ▸ avoidsPattern_perm321_queueit σ, fun h ↦ by
    rw [queueit_def]; exact queuePermOfWeakDyck_setPath_of_avoidsPattern_perm321 h⟩
/-- `queueit σ = σ` holds if and only if `σ` is queueable. -/
theorem queueit_eq_self_iff_isQueueable {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    queueit σ = σ ↔ IsQueueable σ :=
  (queueit_eq_self_iff_avoidsPattern_perm321 σ).trans (isQueueable_iff_avoidsPattern_perm321 σ).symm

/-- Pointwise idempotence of `stackit`. -/
@[simp] theorem stackit_stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stackit (stackit σ) = stackit σ :=
  (stackit_eq_self_iff_avoidsPattern_perm312 (stackit σ)).mpr (avoidsPattern_perm312_stackit σ)
/-- Functional idempotence `stackit ∘ stackit = stackit`. -/
theorem stackit_comp_stackit (n : ℕ) : (stackit (n := n)) ∘ stackit = stackit :=
  funext stackit_stackit
/-- Pointwise idempotence of `queueit`. -/
@[simp] theorem queueit_queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    queueit (queueit σ) = queueit σ :=
  (queueit_eq_self_iff_avoidsPattern_perm321 (queueit σ)).mpr (avoidsPattern_perm321_queueit σ)
/-- Functional idempotence `queueit ∘ queueit = queueit`. -/
theorem queueit_comp_queueit (n : ℕ) : (queueit (n := n)) ∘ queueit = queueit :=
  funext queueit_queueit
/-- Cross-absorption law `stackit (queueit σ) = stackit σ`. -/
@[simp] theorem stackit_queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stackit (queueit σ) = stackit σ := by rw [stackit_def, stackit_def, setPath_queueit]
/-- Cross-absorption law `queueit (stackit σ) = queueit σ`. -/
@[simp] theorem queueit_stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    queueit (stackit σ) = queueit σ := by rw [queueit_def, queueit_def, setPath_stackit]

/-- Fiber characterization of `stackit`: `stackit σ = stackit τ ↔ SameLmaxData σ τ`. -/
theorem stackit_eq_iff_sameLmaxData {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    stackit σ = stackit τ ↔ SameLmaxData σ τ := by
  rw [← setPath_eq_iff_sameLmaxData]
  exact ⟨fun h ↦ by simpa using congrArg setPath h, fun h ↦ by rw [stackit_def, stackit_def, h]⟩
/-- Fiber characterization of `queueit`: `queueit σ = queueit τ ↔ SameLmaxData σ τ`. -/
theorem queueit_eq_iff_sameLmaxData {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    queueit σ = queueit τ ↔ SameLmaxData σ τ := by
  rw [← setPath_eq_iff_sameLmaxData]
  exact ⟨fun h ↦ by simpa using congrArg setPath h, fun h ↦ by rw [queueit_def, queueit_def, h]⟩

private lemma sameLmaxData_of_apply_zero_eq_last {n : ℕ} (hn : 0 < n)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (h₁ : σ₁ ⟨0, hn⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (h₂ : σ₂ ⟨0, hn⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) : SameLmaxData σ₁ σ₂ := by
  have hchar : ∀ (π : Equiv.Perm (Fin n)), π ⟨0, hn⟩ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ →
      ∀ i : Fin n, π.IsLeftToRightMaxAt i ↔ i = ⟨0, hn⟩ := by
    intro π hπ i
    refine ⟨fun hi ↦ ?_, fun h0 ↦ (Equiv.Perm.isLeftToRightMaxAt_iff π _).mpr
      fun j hj ↦ absurd (Fin.lt_def.mp hj) (by subst h0; exact Nat.not_lt_zero _)⟩
    by_contra hne
    have hpos : (⟨0, hn⟩ : Fin n) < i := Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne))
    have hlt := (Equiv.Perm.isLeftToRightMaxAt_iff π i).mp hi ⟨0, hn⟩ hpos
    rw [hπ, Fin.lt_def] at hlt; have his := (π i).isLt; dsimp only at hlt; omega
  rw [sameLmaxData_iff]; intro i; rw [hchar σ₁ h₁ i, hchar σ₂ h₂ i]
  exact ⟨Iff.rfl, fun h0 ↦ h0 ▸ h₁.trans h₂.symm⟩

private lemma exists_distinct_sameLmaxData_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ∃ σ₁ σ₂ : Equiv.Perm (Fin n), σ₁ ≠ σ₂ ∧ SameLmaxData σ₁ σ₂ := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩; let ilast : Fin n := ⟨n - 1, by omega⟩
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i0 ilast
  let σ₂ : Equiv.Perm (Fin n) := σ₁ * Equiv.swap i1 i2
  have hne : σ₁ ≠ σ₂ := fun h ↦ by
    have hτ : Equiv.swap i1 i2 = 1 := by simpa [σ₂] using congrArg (σ₁⁻¹ * ·) h.symm
    have h12 : i2 = i1 := by
      simpa [Equiv.swap_apply_left] using congrArg (fun p : Equiv.Perm (Fin n) ↦ p i1) hτ
    have hv : i2.val = i1.val := congrArg Fin.val h12; dsimp [i1, i2] at hv; omega
  have h₁ : σ₁ i0 = ilast := Equiv.swap_apply_left i0 ilast
  have h₂ : σ₂ i0 = ilast := by
    have h01 : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
    have h02 : i0 ≠ i2 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i0, i2] at hv; omega
    change σ₁ (Equiv.swap i1 i2 i0) = ilast; rw [Equiv.swap_apply_of_ne_of_ne h01 h02, h₁]
  exact ⟨σ₁, σ₂, hne, sameLmaxData_of_apply_zero_eq_last (by omega) h₁ h₂⟩

private lemma not_injective_of_sameLmaxData {n : ℕ} {β : Type*} (hn : 3 ≤ n)
    (f : Equiv.Perm (Fin n) → β) (hf : ∀ σ₁ σ₂, SameLmaxData σ₁ σ₂ → f σ₁ = f σ₂) :
    ¬ Function.Injective f := fun hinj ↦ by
  rcases exists_distinct_sameLmaxData_of_three_le hn with ⟨σ₁, σ₂, hne, hl⟩
  exact hne (hinj (hf σ₁ σ₂ hl))

/-- For `n ≥ 3`, `setPath` is many-to-one (not injective). -/
theorem not_injective_setPath {n : ℕ} (hn : 3 ≤ n) : ¬ Function.Injective (setPath (n := n)) :=
  not_injective_of_sameLmaxData hn setPath fun σ₁ σ₂ h ↦ (setPath_eq_iff_sameLmaxData σ₁ σ₂).mpr h
/-- For `n ≥ 3`, `stackit` is many-to-one (not injective). -/
theorem not_injective_stackit {n : ℕ} (hn : 3 ≤ n) : ¬ Function.Injective (stackit (n := n)) :=
  not_injective_of_sameLmaxData hn stackit fun σ₁ σ₂ h ↦ (stackit_eq_iff_sameLmaxData σ₁ σ₂).mpr h
/-- For `n ≥ 3`, `queueit` is many-to-one (not injective). -/
theorem not_injective_queueit {n : ℕ} (hn : 3 ≤ n) : ¬ Function.Injective (queueit (n := n)) :=
  not_injective_of_sameLmaxData hn queueit fun σ₁ σ₂ h ↦ (queueit_eq_iff_sameLmaxData σ₁ σ₂).mpr h

/-! ### 3. Natural bijection, mistaken-container semantics, and Simion–Schmidt / Knuth–Richards -/

/-- Natural bijection between stackable and queueable permutations of `Fin n`, factoring through
`PeaklessWeakDyckPath n`. -/
def stackableEquivQueueable (n : ℕ) :
    { σ : Equiv.Perm (Fin n) // IsStackable σ } ≃ { τ : Equiv.Perm (Fin n) // IsQueueable τ } :=
  (stackableEquivPeaklessWeakDyckPath n).trans (queueableEquivPeaklessWeakDyckPath n).symm
/-- Factorization of `stackableEquivQueueable n` through `PeaklessWeakDyckPath n`. -/
theorem stackableEquivQueueable_eq_trans_peakless (n : ℕ) :
    stackableEquivQueueable n =
      (stackableEquivPeaklessWeakDyckPath n).trans (queueableEquivPeaklessWeakDyckPath n).symm :=
  rfl
/-- Forward action of `stackableEquivQueueable n` coincides with `queueit`. -/
@[simp] theorem stackableEquivQueueable_apply {n : ℕ}
    (σ : { σ : Equiv.Perm (Fin n) // IsStackable σ }) :
    ((stackableEquivQueueable n σ) : Equiv.Perm (Fin n)) = queueit σ.1 := by
  rw [stackableEquivQueueable_eq_trans_peakless, Equiv.trans_apply,
    stackableEquivPeaklessWeakDyckPath_apply, queueableEquivPeaklessWeakDyckPath_symm_apply,
    queueit_def]
/-- Inverse action of `stackableEquivQueueable n` coincides with `stackit`. -/
@[simp] theorem stackableEquivQueueable_symm_apply {n : ℕ}
    (τ : { τ : Equiv.Perm (Fin n) // IsQueueable τ }) :
    (((stackableEquivQueueable n).symm τ) : Equiv.Perm (Fin n)) = stackit τ.1 := by
  rw [stackableEquivQueueable_eq_trans_peakless, Equiv.symm_trans_apply, Equiv.symm_symm,
    stackableEquivPeaklessWeakDyckPath_symm_apply, queueableEquivPeaklessWeakDyckPath_apply,
    stackit_def]

/-- Explicit bijection between `312`-avoiding and `321`-avoiding permutations of `Fin n`, given
by `queueit` and `stackit`. -/
def avoids312EquivAvoids321 (n : ℕ) :
    Equiv.Perm.avoidsFinset n PatternPerm.perm312 ≃
      Equiv.Perm.avoidsFinset n PatternPerm.perm321 where
  toFun σ := ⟨queueit σ.1, Equiv.Perm.mem_avoidsFinset.mpr (avoidsPattern_perm321_queueit σ.1)⟩
  invFun τ := ⟨stackit τ.1, Equiv.Perm.mem_avoidsFinset.mpr (avoidsPattern_perm312_stackit τ.1)⟩
  left_inv σ := Subtype.ext <| by
    dsimp only; rw [stackit_queueit]
    exact (stackit_eq_self_iff_avoidsPattern_perm312 σ.1).mpr (Equiv.Perm.mem_avoidsFinset.mp σ.2)
  right_inv τ := Subtype.ext <| by
    dsimp only; rw [queueit_stackit]
    exact (queueit_eq_self_iff_avoidsPattern_perm321 τ.1).mpr (Equiv.Perm.mem_avoidsFinset.mp τ.2)
/-- Forward evaluation of `avoids312EquivAvoids321 n` as `queueit`. -/
@[simp] theorem avoids312EquivAvoids321_apply {n : ℕ}
    (σ : Equiv.Perm.avoidsFinset n PatternPerm.perm312) :
    ((avoids312EquivAvoids321 n σ) : Equiv.Perm (Fin n)) = queueit σ.1 := rfl
/-- Inverse evaluation of `avoids312EquivAvoids321 n` as `stackit`. -/
@[simp] theorem avoids312EquivAvoids321_symm_apply {n : ℕ}
    (τ : Equiv.Perm.avoidsFinset n PatternPerm.perm321) :
    (((avoids312EquivAvoids321 n).symm τ) : Equiv.Perm (Fin n)) = stackit τ.1 := rfl

/-- Mistaken-container theorem (stack to queue): if `σ` is stackable, executing its canonical
stack operation sequence `(setPath σ).1.1` on a queue produces `queueit σ`. -/
theorem queueTransferTrace_setPath_stackable {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : IsStackable σ) :
    QueueTransferTrace (setPath σ).1.1 (queueTransferInit n)
      ⟨[], [], (List.finRange n).map (queueit σ)⟩ := by
  have h := queueTransferTrace_queuePermOfWeakDyck (stackableEquivPeaklessWeakDyckPath n ⟨σ, hσ⟩).1
  simpa [stackableEquivPeaklessWeakDyckPath_apply, queueit_def] using h
/-- Mistaken-container theorem (queue to stack): if `τ` is queueable, executing its canonical
queue operation sequence `(setPath τ).1.1` on a stack produces `stackit τ`. -/
theorem stackTransferTrace_setPath_queueable {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (hτ : IsQueueable τ) :
    StackTransferTrace (setPath τ).1.1 (stackInit n)
      ⟨[], [], (List.finRange n).map (stackit τ)⟩ := by
  have h := stackTransferTrace_stackPermOfWeakDyck (queueableEquivPeaklessWeakDyckPath n ⟨τ, hτ⟩).1
  simpa [queueableEquivPeaklessWeakDyckPath_apply, stackit_def] using h

/-- Simion–Schmidt uniqueness (`321`-avoiding side): `queueit σ` is the unique `321`-avoiding
permutation sharing `σ`'s left-to-right maximum positions and values. -/
theorem existsUnique_avoidsPattern_perm321_sameLmaxData {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃! τ : Equiv.Perm (Fin n), τ.AvoidsPattern PatternPerm.perm321 ∧ SameLmaxData σ τ := by
  refine ⟨queueit σ, ⟨avoidsPattern_perm321_queueit σ, (sameLmaxData_queueit σ).symm⟩, ?_⟩
  rintro τ ⟨hτ321, hτlmax⟩
  exact eq_of_avoidsPattern_perm321_of_sameLmaxData hτ321 (avoidsPattern_perm321_queueit σ)
    (hτlmax.symm.trans (sameLmaxData_queueit σ).symm)
/-- Simion–Schmidt uniqueness (`312`-avoiding side): `stackit τ` is the unique `312`-avoiding
permutation sharing `τ`'s left-to-right maximum positions and values. -/
theorem existsUnique_avoidsPattern_perm312_sameLmaxData {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    ∃! σ : Equiv.Perm (Fin n), σ.AvoidsPattern PatternPerm.perm312 ∧ SameLmaxData τ σ := by
  refine ⟨stackit τ, ⟨avoidsPattern_perm312_stackit τ, (sameLmaxData_stackit τ).symm⟩, ?_⟩
  rintro σ ⟨hσ312, hσlmax⟩
  exact eq_of_avoidsPattern_perm312_of_sameLmaxData hσ312 (avoidsPattern_perm312_stackit τ)
    (hσlmax.symm.trans (sameLmaxData_stackit τ).symm)

/-- A `312`-avoiding permutation `σ` and a `321`-avoiding permutation `τ` correspond under
`avoids312EquivAvoids321 n` if and only if `SameLmaxData σ.1 τ.1`. -/
theorem avoids312EquivAvoids321_iff_sameLmaxData {n : ℕ}
    (σ : Equiv.Perm.avoidsFinset n PatternPerm.perm312)
    (τ : Equiv.Perm.avoidsFinset n PatternPerm.perm321) :
    avoids312EquivAvoids321 n σ = τ ↔ SameLmaxData σ.1 τ.1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext ?_⟩
  · have hq : queueit σ.1 = τ.1 := congrArg Subtype.val h
    exact hq ▸ (sameLmaxData_queueit σ.1).symm
  · exact eq_of_avoidsPattern_perm321_of_sameLmaxData (avoidsPattern_perm321_queueit σ.1)
      (Equiv.Perm.mem_avoidsFinset.mp τ.2) ((sameLmaxData_queueit σ.1).trans h)

/-- `stackit` preserves the finset `lmaxSet` of left-to-right maximum positions. -/
@[simp] theorem lmaxSet_stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (stackit σ).lmaxSet = σ.lmaxSet := (sameLmaxData_stackit σ).lmaxSet_eq
/-- `stackit` preserves the count `lmax` of left-to-right maxima. -/
@[simp] theorem lmax_stackit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (stackit σ).lmax = σ.lmax := (sameLmaxData_stackit σ).lmax_eq
/-- `queueit` preserves the finset `lmaxSet` of left-to-right maximum positions. -/
@[simp] theorem lmaxSet_queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (queueit σ).lmaxSet = σ.lmaxSet := (sameLmaxData_queueit σ).lmaxSet_eq
/-- `queueit` preserves the count `lmax` of left-to-right maxima. -/
@[simp] theorem lmax_queueit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (queueit σ).lmax = σ.lmax := (sameLmaxData_queueit σ).lmax_eq

/-- Richards's bijection from standard `DyckWord`s of semilength `n` to queueable permutations of
`Fin n`, factored through `PeaklessWeakDyckPath n`. -/
def richardsDyckWordEquivQueueable (n : ℕ) :
    { d : DyckWord // d.semilength = n } ≃ { τ : Equiv.Perm (Fin n) // IsQueueable τ } :=
  (dyckWordEquivPeaklessWeakDyckPath n).trans (queueableEquivPeaklessWeakDyckPath n).symm
/-- Forward evaluation of `richardsDyckWordEquivQueueable` via `queuePermOfWeakDyck`. -/
@[simp] theorem richardsDyckWordEquivQueueable_apply {n : ℕ}
    (d : { d : DyckWord // d.semilength = n }) :
    ((richardsDyckWordEquivQueueable n d) : Equiv.Perm (Fin n)) =
      queuePermOfWeakDyck (dyckWordEquivPeaklessWeakDyckPath n d).1 := rfl
/-- Inverse evaluation of `richardsDyckWordEquivQueueable` via
`(dyckWordEquivPeaklessWeakDyckPath n).symm`. -/
@[simp] theorem richardsDyckWordEquivQueueable_symm_apply {n : ℕ}
    (τ : { τ : Equiv.Perm (Fin n) // IsQueueable τ }) :
    (richardsDyckWordEquivQueueable n).symm τ =
      (dyckWordEquivPeaklessWeakDyckPath n).symm (setPath τ.1) := rfl
/-- The natural bijection `stackableEquivQueueable n` coincides with the Knuth–Richards
composition `(stackableEquivDyckWord n).trans (richardsDyckWordEquivQueueable n)`. -/
theorem stackableEquivQueueable_eq_knuth_richards (n : ℕ) :
    stackableEquivQueueable n =
      (stackableEquivDyckWord n).trans (richardsDyckWordEquivQueueable n) := by
  refine Equiv.ext fun σ ↦ Subtype.ext ?_
  rw [Equiv.trans_apply, stackableEquivQueueable_apply, richardsDyckWordEquivQueueable_apply,
    stackableEquivDyckWord_apply, (dyckWordEquivPeaklessWeakDyckPath n).apply_symm_apply,
    queueit_def]

/-! ### 4. Section 3 worked seven-element example -/

/-- Stackable permutation `[2, 1, 5, 7, 6, 4, 3]` in `1`-indexed notation (`[1, 0, 4, 6, 5, 3, 2]`
in `Fin 7`) from the worked example. -/
def exampleStackPerm7 : Equiv.Perm (Fin 7) :=
  Equiv.Perm.ofWord [1, 0, 4, 6, 5, 3, 2] (by decide)
/-- Queueable permutation `[2, 1, 5, 7, 3, 4, 6]` in `1`-indexed notation (`[1, 0, 4, 6, 2, 3, 5]`
in `Fin 7`) from the worked example. -/
def exampleQueuePerm7 : Equiv.Perm (Fin 7) :=
  Equiv.Perm.ofWord [1, 0, 4, 6, 2, 3, 5] (by decide)

/-- `exampleStackPerm7` is stackable. -/
theorem isStackable_exampleStackPerm7 : IsStackable exampleStackPerm7 := by decide
/-- `exampleStackPerm7` is not queueable (separating stackable from queueable at `n = 7`). -/
theorem not_isQueueable_exampleStackPerm7 : ¬ IsQueueable exampleStackPerm7 := by decide
/-- `exampleQueuePerm7` is queueable. -/
theorem isQueueable_exampleQueuePerm7 : IsQueueable exampleQueuePerm7 := by decide
/-- `exampleQueuePerm7` is not stackable. -/
theorem not_isStackable_exampleQueuePerm7 : ¬ IsStackable exampleQueuePerm7 := by decide
/-- The canonical set-size path of `exampleStackPerm7` is `doyleQueueExample7Path`. -/
theorem setPath_exampleStackPerm7 : setPath exampleStackPerm7 = doyleQueueExample7Path := by decide
/-- The canonical set-size path of `exampleQueuePerm7` is `doyleQueueExample7Path`. -/
theorem setPath_exampleQueuePerm7 : setPath exampleQueuePerm7 = doyleQueueExample7Path := by decide
/-- The twelve-point height profile of `doyleQueueExample7Path` equals
`[0, 1, 1, 0, 1, 2, 2, 3, 3, 2, 1, 0]`. -/
theorem height_profile_doyleQueueExample7Path :
    (List.range 12).map doyleQueueExample7Path.1.height =
      [0, 1, 1, 0, 1, 2, 2, 3, 3, 2, 1, 0] := by decide
/-- `queueit` maps `exampleStackPerm7` to `exampleQueuePerm7`. -/
theorem queueit_exampleStackPerm7 : queueit exampleStackPerm7 = exampleQueuePerm7 := by decide
/-- `stackit` maps `exampleQueuePerm7` to `exampleStackPerm7`. -/
theorem stackit_exampleQueuePerm7 : stackit exampleQueuePerm7 = exampleStackPerm7 := by decide

/-- End-to-end verification of the worked seven-element example: stackability/queueability
separation, common peakless weak Dyck path `doyleQueueExample7Path`, height profile matching all
twelve table rows, and mutual correspondence under `queueit` and `stackit`. -/
theorem example_fin7_correspondence :
    IsStackable exampleStackPerm7 ∧ ¬ IsQueueable exampleStackPerm7 ∧
      IsQueueable exampleQueuePerm7 ∧ ¬ IsStackable exampleQueuePerm7 ∧
      setPath exampleStackPerm7 = doyleQueueExample7Path ∧
      setPath exampleQueuePerm7 = doyleQueueExample7Path ∧
      (List.range 12).map doyleQueueExample7Path.1.height =
        [0, 1, 1, 0, 1, 2, 2, 3, 3, 2, 1, 0] ∧
      queueit exampleStackPerm7 = exampleQueuePerm7 ∧
      stackit exampleQueuePerm7 = exampleStackPerm7 := by decide

end Papers.arxiv_1201_6580
