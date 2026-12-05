module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Stackable and queueable
   permutations", arXiv:1201.6580, https://arxiv.org/abs/1201.6580v1. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1201_6580.WeakDyck
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Queueable Permutations, Four-Way `321`-Avoidance Equivalence, and Peakless Bijection

FIFO queue machine with direct input-to-output transfers, deterministic correspondence between weak
Dyck paths of order `n` and queue executions, the four-way characterization of queueable
permutations (queue obtainability, interleaving of two increasing subsequences, `321`-avoidance,
and strict monotonicity on non-left-to-right-maximum positions), local queue peak reductions at
zero and positive queue length, the Catalan-enumerated bijection with peakless weak Dyck paths, and
unique minimization of aggregate queue storage fee contrasted with non-unique minimization of
operation count, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1201_6580.QueueTransferState`, `queueTransferInit`, `QueueTransferStep`,
  `QueueTransferTrace`, `IsQueueable`, `queueExecSteps`, `queuePermOfWeakDyck`: FIFO queue machine
  with direct transfers, weak Dyck trajectory and height invariants, and deterministic execution.
- `Papers.arxiv_1201_6580.IsTwoIncreasingInterleaving`, `strictMonoOn_lmaxSet`,
  `NonLmaxIncreasing`, `isQueueable_iff_isTwoIncreasingInterleaving`,
  `isTwoIncreasingInterleaving_iff_avoidsPattern_perm321`,
  `avoidsPattern_perm321_iff_nonLmaxIncreasing`, `isQueueable_iff_avoidsPattern_perm321`,
  `isQueueable_iff_nonLmaxIncreasing`: four-way characterization of queueable permutations.
- `Papers.arxiv_1201_6580.queuePermOfWeakDyck_replace_peak_level_of_height_zero`,
  `queuePermOfWeakDyck_swap_peak_of_pos_height`, `setPath_queuePermOfWeakDyck`,
  `eq_of_avoidsPattern_perm321_of_sameLmaxData`, `queueableEquivPeaklessWeakDyckPath`,
  `card_queueable`, `card_avoidsFinset_perm321`,
  `storageFee_setPath_le_of_queuePermOfWeakDyck_eq`,
  `storageFee_eq_setPath_iff_of_queuePermOfWeakDyck_eq`,
  `length_setPath_le_of_queuePermOfWeakDyck_eq`,
  `exists_queueWeakDyck_same_length_ne_setPath`: peak reductions, peakless bijection, Catalan
  counts, unique storage-fee minimization, and non-unique operation-count witness.

## Source correspondence

- `knuth.tex` (`arXiv:1201.6580v1`):
  - Section 2 (lines 82–96): Catalan count `C_n` of `321`-avoiding permutations
    (`card_avoidsFinset_perm321`, `card_queueable`).
  - Section 3 (lines 201–283): seven-element queue trace realizing `(2, 1, 5, 7, 3, 4, 6)`
    (`doyleQueueExample7Path`, `queuePermOfWeakDyck_doyleQueueExample7`).
  - Section 5 (lines 428–512): queue with direct transfers, four-way `321`-avoidance and record
    complement characterization, weak Dyck queue-length records, peak reductions, peakless
    bijection, and storage-fee minimization (`QueueTransferState`..`IsQueueable`,
    `IsTwoIncreasingInterleaving`..`isQueueable_iff_nonLmaxIncreasing`,
    `queuePermOfWeakDyck`..`exists_queueWeakDyck_same_length_ne_setPath`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_6580

/-! ### 1. Queue machine with direct transfers and weak Dyck path execution -/

/-- Configuration of a FIFO queue machine with direct input-to-output transfers on `n` elements. -/
@[ext]
structure QueueTransferState (n : ℕ) where
  /-- Remaining unread elements in the input stream, ordered from front to back. -/
  input : List (Fin n)
  /-- Elements stored in the FIFO queue, ordered from front (output end) to back (input end). -/
  queue : List (Fin n)
  /-- Elements emitted so far to the output stream, ordered from first emitted to last emitted. -/
  output : List (Fin n)
  deriving DecidableEq, Repr

/-- Initial configuration of the queue-with-transfers machine on `n` elements. -/
def queueTransferInit (n : ℕ) : QueueTransferState n := ⟨List.finRange n, [], []⟩

/-- Definitional unfolding of `queueTransferInit`. -/
theorem queueTransferInit_def (n : ℕ) : queueTransferInit n = ⟨List.finRange n, [], []⟩ := rfl
/-- The initial input stream of `queueTransferInit n` is `List.finRange n`. -/
@[simp, grind =] theorem queueTransferInit_input (n : ℕ) :
    (queueTransferInit n).input = List.finRange n := rfl
/-- The initial queue of `queueTransferInit n` is empty. -/
@[simp, grind =] theorem queueTransferInit_queue (n : ℕ) : (queueTransferInit n).queue = [] := rfl
/-- The initial output stream of `queueTransferInit n` is empty. -/
@[simp, grind =] theorem queueTransferInit_output (n : ℕ) :
    (queueTransferInit n).output = [] := rfl

/-- Single-step operational semantics of a FIFO queue with direct transfers: `.up` enqueues,
`.level` transfers directly from input to output, and `.down` dequeues to output. -/
inductive QueueTransferStep {n : ℕ} :
    Combinatorics.MotzkinStep → QueueTransferState n → QueueTransferState n → Prop
  /-- Move the next element `x` from the head of `inp` to the back of `q`. -/
  | enqueue (x : Fin n) (inp q out : List (Fin n)) :
      QueueTransferStep .up ⟨x :: inp, q, out⟩ ⟨inp, q ++ [x], out⟩
  /-- Transfer the next element `x` directly from the head of `inp` to the end of `out`. -/
  | transfer (x : Fin n) (inp q out : List (Fin n)) :
      QueueTransferStep .level ⟨x :: inp, q, out⟩ ⟨inp, q, out ++ [x]⟩
  /-- Move the front element `x` from the head of `q` to the end of `out`. -/
  | dequeue (x : Fin n) (inp q out : List (Fin n)) :
      QueueTransferStep .down ⟨inp, x :: q, out⟩ ⟨inp, q, out ++ [x]⟩

/-- Multi-step execution trace of the FIFO queue with direct transfers. -/
inductive QueueTransferTrace {n : ℕ} :
    List Combinatorics.MotzkinStep → QueueTransferState n → QueueTransferState n → Prop
  /-- The empty step sequence leaves every configuration unchanged. -/
  | nil (s : QueueTransferState n) : QueueTransferTrace [] s s
  /-- Execute one `QueueTransferStep` followed by a remaining trace. -/
  | cons {op : Combinatorics.MotzkinStep} {ops : List Combinatorics.MotzkinStep}
      {s₁ s₂ s₃ : QueueTransferState n} :
      QueueTransferStep op s₁ s₂ → QueueTransferTrace ops s₂ s₃ →
      QueueTransferTrace (op :: ops) s₁ s₃

/-- Concatenation of two `QueueTransferTrace` executions. -/
theorem QueueTransferTrace.append {n : ℕ} {ops₁ ops₂ : List Combinatorics.MotzkinStep}
    {s₁ s₂ s₃ : QueueTransferState n}
    (h₁ : QueueTransferTrace ops₁ s₁ s₂) (h₂ : QueueTransferTrace ops₂ s₂ s₃) :
    QueueTransferTrace (ops₁ ++ ops₂) s₁ s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Splitting characterization of `QueueTransferTrace` across list concatenation `ops₁ ++ ops₂`. -/
theorem QueueTransferTrace.split_append {n : ℕ} {ops₁ ops₂ : List Combinatorics.MotzkinStep}
    {s₁ s₃ : QueueTransferState n} :
    QueueTransferTrace (ops₁ ++ ops₂) s₁ s₃ ↔
      ∃ s₂ : QueueTransferState n,
        QueueTransferTrace ops₁ s₁ s₂ ∧ QueueTransferTrace ops₂ s₂ s₃ := by
  induction ops₁ generalizing s₁ with
  | nil => exact ⟨fun h ↦ ⟨s₁, .nil s₁, h⟩, fun ⟨_, h₁, h₂⟩ ↦ by cases h₁; exact h₂⟩
  | cons op ops ih =>
    refine ⟨fun h ↦ ?_, fun ⟨s₂, h₁, h₂⟩ ↦ ?_⟩
    · cases h with | cons hs hr => rcases ih.mp hr with ⟨s₂, h₁, h₂⟩; exact ⟨s₂, .cons hs h₁, h₂⟩
    · cases h₁ with | cons hs hr => exact .cons hs (ih.mpr ⟨s₂, hr, h₂⟩)

/-- Every fixed `Combinatorics.MotzkinStep` acts deterministically on `QueueTransferState n`. -/
theorem QueueTransferStep.deterministic {n : ℕ} {op : Combinatorics.MotzkinStep}
    {s s₁ s₂ : QueueTransferState n}
    (h₁ : QueueTransferStep op s s₁) (h₂ : QueueTransferStep op s s₂) : s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> rfl

/-- Every fixed operation list `ops` acts deterministically on `QueueTransferState n`. -/
theorem QueueTransferTrace.deterministic {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s s₁ s₂ : QueueTransferState n}
    (h₁ : QueueTransferTrace ops s s₁) (h₂ : QueueTransferTrace ops s s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | nil _ => cases h₂; rfl
  | cons hs₁ _ ih => cases h₂ with | cons hs₂ hrest₂ => exact ih (hs₁.deterministic hs₂ ▸ hrest₂)

/-- A permutation `σ : Equiv.Perm (Fin n)` is queueable if some sequence of `.up`, `.level`, and
`.down` operations transforms `queueTransferInit n` into `⟨[], [], (List.finRange n).map σ⟩`. -/
def IsQueueable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ ops : List Combinatorics.MotzkinStep,
    QueueTransferTrace ops (queueTransferInit n) ⟨[], [], (List.finRange n).map σ⟩

/-- Definitional unfolding of `IsQueueable`. -/
theorem isQueueable_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsQueueable σ = (∃ ops : List Combinatorics.MotzkinStep,
      QueueTransferTrace ops (queueTransferInit n) ⟨[], [], (List.finRange n).map σ⟩) := rfl

/-- Existential trace characterization of `IsQueueable`. -/
@[simp, grind =] theorem isQueueable_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsQueueable σ ↔ ∃ ops : List Combinatorics.MotzkinStep,
      QueueTransferTrace ops (queueTransferInit n) ⟨[], [], (List.finRange n).map σ⟩ := Iff.rfl

private lemma count_motzkinStep_cons' (a x : Combinatorics.MotzkinStep)
    (t : List Combinatorics.MotzkinStep) :
    (a :: t).count x = (if a = x then 1 else 0) + t.count x := by
  cases a <;> cases x <;> simp <;> omega

private lemma queueTransferStep_cards_perm {n : ℕ} {op : Combinatorics.MotzkinStep}
    {s₁ s₂ : QueueTransferState n} (h : QueueTransferStep op s₁ s₂) :
    (s₂.output ++ s₂.queue ++ s₂.input).Perm (s₁.output ++ s₁.queue ++ s₁.input) := by
  cases h with
  | enqueue x inp q out => simp [List.append_assoc]
  | transfer x inp q out =>
    simp only [List.append_assoc, List.singleton_append]
    exact List.Perm.append_left out List.perm_middle.symm
  | dequeue x inp q out => simp [List.append_assoc]

private lemma queueTransferTrace_cards_perm {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : QueueTransferState n} (h : QueueTransferTrace ops s₁ s₂) :
    (s₂.output ++ s₂.queue ++ s₂.input).Perm (s₁.output ++ s₁.queue ++ s₁.input) := by
  induction h with
  | nil _ => exact List.Perm.refl _
  | cons hs _ ih => exact ih.trans (queueTransferStep_cards_perm hs)

private lemma queueTransferTrace_counts {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : QueueTransferState n} (h : QueueTransferTrace ops s₁ s₂) :
    s₂.input.length + (ops.count .up + ops.count .level) = s₁.input.length ∧
      s₁.queue.length + ops.count .up = s₂.queue.length + ops.count .down ∧
      ∀ i : ℕ, (ops.take i).count .down ≤ s₁.queue.length + (ops.take i).count .up := by
  induction h with
  | nil _ => simp
  | cons hs _ ih =>
    rcases ih with ⟨hinp, hq, hpref⟩
    cases hs with
    | enqueue x inp q out =>
      dsimp only at hinp hq hpref ⊢
      simp only [List.length_cons, List.length_append, List.length_nil,
        count_motzkinStep_cons', ↓reduceIte, reduceCtorEq] at hinp hq ⊢
      refine ⟨by omega, by omega, fun i ↦ ?_⟩
      cases i with | zero => simp | succ i' =>
        have hi := hpref i'
        simp only [List.length_append, List.length_cons, List.length_nil, List.take_succ_cons,
          count_motzkinStep_cons', reduceCtorEq, ↓reduceIte] at hi ⊢; omega
    | transfer x inp q out =>
      dsimp only at hinp hq hpref ⊢
      simp only [List.length_cons, count_motzkinStep_cons', reduceCtorEq, ↓reduceIte] at hinp hq ⊢
      refine ⟨by omega, by omega, fun i ↦ ?_⟩
      cases i with | zero => simp | succ i' =>
        have hi := hpref i'
        simp only [List.take_succ_cons, count_motzkinStep_cons', reduceCtorEq, ↓reduceIte]; omega
    | dequeue x inp q out =>
      dsimp only at hinp hq hpref ⊢
      simp only [List.length_cons, count_motzkinStep_cons', reduceCtorEq, ↓reduceIte] at hinp hq ⊢
      refine ⟨by omega, by omega, fun i ↦ ?_⟩
      cases i with | zero => simp | succ i' =>
        have hi := hpref i'
        simp only [List.take_succ_cons, count_motzkinStep_cons', reduceCtorEq, ↓reduceIte]; omega

/-- Every complete queue-transfer trace from `queueTransferInit n` to
`⟨[], [], (List.finRange n).map σ⟩` satisfies `IsWeakDyckSteps n`. -/
theorem isWeakDyckSteps_of_queueTransferTrace {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {σ : Equiv.Perm (Fin n)}
    (h : QueueTransferTrace ops (queueTransferInit n) ⟨[], [], (List.finRange n).map σ⟩) :
    IsWeakDyckSteps n ops := by
  rcases queueTransferTrace_counts h with ⟨hinp, hq, hpref⟩
  simp only [queueTransferInit_input, queueTransferInit_queue, List.length_finRange,
    List.length_nil, zero_add] at hinp hq hpref
  exact (isWeakDyckSteps_iff n ops).mpr ⟨hq, hpref, hinp⟩

/-- After executing any prefix `ops.take t` from `queueTransferInit n` to state `s`, the queue
length `s.queue.length` equals `stepHeight ops t`. -/
theorem queue_length_eq_stepHeight_of_trace_take {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {t : ℕ} {s : QueueTransferState n}
    (h : QueueTransferTrace (ops.take t) (queueTransferInit n) s) :
    s.queue.length = stepHeight ops t := by
  rcases queueTransferTrace_counts h with ⟨_, hq, hpref⟩
  have hdom := hpref (ops.take t).length
  simp only [queueTransferInit_queue, List.length_nil, zero_add, List.take_length] at hq hdom
  rw [stepHeight_def]; omega

/-- At every step index `t : ℕ` along a queue-transfer trace from `queueTransferInit n`, the
intermediate state `s` after `ops.take t` satisfies `s.queue.length = stepHeight ops t`. -/
theorem exists_prefix_trace_queue_length_eq_stepHeight {n : ℕ}
    {ops : List Combinatorics.MotzkinStep} {σ : Equiv.Perm (Fin n)}
    (h : QueueTransferTrace ops (queueTransferInit n) ⟨[], [], (List.finRange n).map σ⟩)
    (t : ℕ) :
    ∃ s : QueueTransferState n,
      QueueTransferTrace (ops.take t) (queueTransferInit n) s ∧
        QueueTransferTrace (ops.drop t) s ⟨[], [], (List.finRange n).map σ⟩ ∧
        s.queue.length = stepHeight ops t := by
  have hsplit : QueueTransferTrace (ops.take t ++ ops.drop t) (queueTransferInit n)
      ⟨[], [], (List.finRange n).map σ⟩ := by rwa [List.take_append_drop]
  rcases QueueTransferTrace.split_append.mp hsplit with ⟨s, h₁, h₂⟩
  exact ⟨s, h₁, h₂, queue_length_eq_stepHeight_of_trace_take h₁⟩

/-- Total multi-step execution of a list of `Combinatorics.MotzkinStep` operations on
`QueueTransferState n`. -/
def queueExecSteps {n : ℕ} :
    List Combinatorics.MotzkinStep → QueueTransferState n → QueueTransferState n
  | [], s => s
  | .up :: ops, ⟨x :: inp, q, out⟩ => queueExecSteps ops ⟨inp, q ++ [x], out⟩
  | .level :: ops, ⟨x :: inp, q, out⟩ => queueExecSteps ops ⟨inp, q, out ++ [x]⟩
  | .down :: ops, ⟨inp, x :: q, out⟩ => queueExecSteps ops ⟨inp, q, out ++ [x]⟩
  | _ :: ops, s => queueExecSteps ops s

private lemma queueTransferTrace_queueExecSteps {n : ℕ} :
    ∀ (ops : List Combinatorics.MotzkinStep) (s : QueueTransferState n),
      ops.count .up + ops.count .level ≤ s.input.length →
      (∀ i : ℕ, (ops.take i).count .down ≤ s.queue.length + (ops.take i).count .up) →
      QueueTransferTrace ops s (queueExecSteps ops s)
  | [], s, _, _ => .nil s
  | .up :: ops, ⟨inp, q, out⟩, hinp, hpref => by
    cases inp with | nil => simp at hinp | cons x inp' =>
      refine .cons (.enqueue x inp' q out)
        (queueTransferTrace_queueExecSteps ops ⟨inp', q ++ [x], out⟩ ?_ fun i ↦ ?_)
      · simp only [count_motzkinStep_cons', ↓reduceIte, reduceCtorEq, List.length_cons] at hinp ⊢
        omega
      · have hi := hpref (i + 1)
        simp only [List.take_succ_cons, count_motzkinStep_cons', reduceCtorEq, ↓reduceIte,
          List.length_append, List.length_cons, List.length_nil] at hi ⊢; omega
  | .level :: ops, ⟨inp, q, out⟩, hinp, hpref => by
    cases inp with | nil => simp at hinp | cons x inp' =>
      refine .cons (.transfer x inp' q out)
        (queueTransferTrace_queueExecSteps ops ⟨inp', q, out ++ [x]⟩ ?_ fun i ↦ ?_)
      · simp only [count_motzkinStep_cons', reduceCtorEq, ↓reduceIte, List.length_cons] at hinp ⊢
        omega
      · have hi := hpref (i + 1)
        simp only [List.take_succ_cons, count_motzkinStep_cons', reduceCtorEq, ↓reduceIte] at hi ⊢
        omega
  | .down :: ops, ⟨inp, q, out⟩, hinp, hpref => by
    cases q with | nil => have h1 := hpref 1; simp at h1 | cons x q' =>
      refine .cons (.dequeue x inp q' out)
        (queueTransferTrace_queueExecSteps ops ⟨inp, q', out ++ [x]⟩ ?_ fun i ↦ ?_)
      · simp only [count_motzkinStep_cons', reduceCtorEq, ↓reduceIte] at hinp ⊢; omega
      · have hi := hpref (i + 1)
        simp only [List.take_succ_cons, count_motzkinStep_cons', reduceCtorEq, ↓reduceIte,
          List.length_cons] at hi ⊢; omega

private lemma queueExecSteps_weakDyck_state {n : ℕ} (w : WeakDyckPath n) :
    QueueTransferTrace w.1 (queueTransferInit n) (queueExecSteps w.1 (queueTransferInit n)) ∧
      (queueExecSteps w.1 (queueTransferInit n)).input = [] ∧
      (queueExecSteps w.1 (queueTransferInit n)).queue = [] ∧
      (queueExecSteps w.1 (queueTransferInit n)).output.Perm (List.finRange n) := by
  rcases (isWeakDyckSteps_iff n w.1).mp w.2 with ⟨hbal, hpref, htot⟩
  have htr := queueTransferTrace_queueExecSteps w.1 (queueTransferInit n)
    (by simp [htot]) (fun i ↦ by simpa using hpref i)
  rcases queueTransferTrace_counts htr with ⟨hinp, hq, _⟩
  simp only [queueTransferInit_input, queueTransferInit_queue, List.length_finRange,
    List.length_nil, zero_add] at hinp hq
  have hi_nil : (queueExecSteps w.1 (queueTransferInit n)).input = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have hq_nil : (queueExecSteps w.1 (queueTransferInit n)).queue = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  have hp := queueTransferTrace_cards_perm htr
  rw [hi_nil, hq_nil, List.append_nil, List.append_nil, queueTransferInit_output,
    queueTransferInit_queue, queueTransferInit_input, List.nil_append, List.nil_append] at hp
  exact ⟨htr, hi_nil, hq_nil, hp⟩

/-- Output permutation deterministically produced by executing a weak Dyck path `w : WeakDyckPath n`
on the queue-with-transfers machine from `queueTransferInit n`. -/
def queuePermOfWeakDyck {n : ℕ} (w : WeakDyckPath n) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofWord (queueExecSteps w.1 (queueTransferInit n)).output
    (by exact (queueExecSteps_weakDyck_state w).2.2.2)

/-- Every weak Dyck path `w : WeakDyckPath n` executes deterministically from `queueTransferInit n`
to `⟨[], [], (List.finRange n).map (queuePermOfWeakDyck w)⟩`. -/
theorem queueTransferTrace_queuePermOfWeakDyck {n : ℕ} (w : WeakDyckPath n) :
    QueueTransferTrace w.1 (queueTransferInit n)
      ⟨[], [], (List.finRange n).map (queuePermOfWeakDyck w)⟩ := by
  rcases queueExecSteps_weakDyck_state w with ⟨htr, hi_nil, hq_nil, _⟩
  have hout : (List.finRange n).map (queuePermOfWeakDyck w) =
      (queueExecSteps w.1 (queueTransferInit n)).output := by
    rw [← Equiv.Perm.toWord_def, queuePermOfWeakDyck, Equiv.Perm.toWord_ofWord]
  have hst : queueExecSteps w.1 (queueTransferInit n) =
      ⟨[], [], (List.finRange n).map (queuePermOfWeakDyck w)⟩ := by
    ext <;> simp [hi_nil, hq_nil, hout]
  exact hst ▸ htr

/-- A fixed operation sequence `ops` determines at most one output permutation from
`queueTransferInit n`. -/
theorem eq_of_queueTransferTrace {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {σ τ : Equiv.Perm (Fin n)}
    (hσ : QueueTransferTrace ops (queueTransferInit n) ⟨[], [], (List.finRange n).map σ⟩)
    (hτ : QueueTransferTrace ops (queueTransferInit n) ⟨[], [], (List.finRange n).map τ⟩) :
    σ = τ := by
  have heq := (QueueTransferState.mk.inj (hσ.deterministic hτ)).2.2
  apply Equiv.Perm.toWord_injective
  rw [Equiv.Perm.toWord_def, Equiv.Perm.toWord_def, heq]

/-- A weak Dyck path `w` traces `queueTransferInit n` to `⟨[], [], (List.finRange n).map σ⟩` if and
only if `queuePermOfWeakDyck w = σ`. -/
theorem queueTransferTrace_iff_queuePermOfWeakDyck_eq {n : ℕ} (w : WeakDyckPath n)
    (σ : Equiv.Perm (Fin n)) :
    QueueTransferTrace w.1 (queueTransferInit n) ⟨[], [], (List.finRange n).map σ⟩ ↔
      queuePermOfWeakDyck w = σ :=
  ⟨fun h ↦ eq_of_queueTransferTrace (queueTransferTrace_queuePermOfWeakDyck w) h,
    fun h ↦ h ▸ queueTransferTrace_queuePermOfWeakDyck w⟩

/-- A permutation `σ : Equiv.Perm (Fin n)` is queueable if and only if `σ = queuePermOfWeakDyck w`
for some weak Dyck path `w : WeakDyckPath n`. -/
theorem isQueueable_iff_exists_weakDyckPath {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsQueueable σ ↔ ∃ w : WeakDyckPath n, queuePermOfWeakDyck w = σ := by
  rw [isQueueable_iff]
  refine ⟨fun ⟨ops, htr⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨w.1, hw ▸ queueTransferTrace_queuePermOfWeakDyck w⟩⟩
  let w : WeakDyckPath n := ⟨ops, isWeakDyckSteps_of_queueTransferTrace htr⟩
  exact ⟨w, (queueTransferTrace_iff_queuePermOfWeakDyck_eq w σ).mp htr⟩

/-! ### 2. Four-way characterization of queueable permutations -/

/-- A permutation `σ : Equiv.Perm (Fin n)` is an interleaving of (at most) two increasing
subsequences if `Fin n` partitions into `S` and `Sᶜ` on each of which `σ` is strictly increasing. -/
def IsTwoIncreasingInterleaving {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ S : Set (Fin n), StrictMonoOn σ S ∧ StrictMonoOn σ Sᶜ

/-- Definitional unfolding of `IsTwoIncreasingInterleaving`. -/
theorem isTwoIncreasingInterleaving_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsTwoIncreasingInterleaving σ = ∃ S : Set (Fin n), StrictMonoOn σ S ∧ StrictMonoOn σ Sᶜ := rfl

/-- Partition characterization of `IsTwoIncreasingInterleaving`. -/
theorem isTwoIncreasingInterleaving_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsTwoIncreasingInterleaving σ ↔ ∃ S : Set (Fin n), StrictMonoOn σ S ∧ StrictMonoOn σ Sᶜ :=
  Iff.rfl

/-- Since `σ : Equiv.Perm (Fin n)` is injective, `StrictMonoOn` and `MonotoneOn` on `S` and `Sᶜ`
define the same two-subsequence interleaving condition. -/
theorem isTwoIncreasingInterleaving_iff_monotoneOn {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsTwoIncreasingInterleaving σ ↔ ∃ S : Set (Fin n), MonotoneOn σ S ∧ MonotoneOn σ Sᶜ := by
  rw [isTwoIncreasingInterleaving_iff]
  refine exists_congr fun S ↦ and_congr
    ⟨StrictMonoOn.monotoneOn, fun h i hi j hj hij ↦
      lt_of_le_of_ne (h hi hj hij.le) (σ.injective.ne hij.ne)⟩
    ⟨StrictMonoOn.monotoneOn, fun h i hi j hj hij ↦
      lt_of_le_of_ne (h hi hj hij.le) (σ.injective.ne hij.ne)⟩

/-- For every permutation `σ : Equiv.Perm (Fin n)`, `σ` is strictly increasing on its set of
left-to-right maximum positions `{ i : Fin n | σ.IsLeftToRightMaxAt i }`. -/
theorem strictMonoOn_lmaxSet {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    StrictMonoOn σ { i : Fin n | σ.IsLeftToRightMaxAt i } :=
  fun i _ j hj hij ↦ (Equiv.Perm.isLeftToRightMaxAt_iff σ j).mp hj i hij

/-- Predicate asserting that `σ : Equiv.Perm (Fin n)` is strictly increasing on the complement
`{ i : Fin n | ¬ σ.IsLeftToRightMaxAt i }` of its left-to-right maximum positions. -/
def NonLmaxIncreasing {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  StrictMonoOn σ { i : Fin n | ¬ σ.IsLeftToRightMaxAt i }

/-- Definitional unfolding of `NonLmaxIncreasing`. -/
theorem nonLmaxIncreasing_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    NonLmaxIncreasing σ = StrictMonoOn σ { i : Fin n | ¬ σ.IsLeftToRightMaxAt i } := rfl

/-- Characterization of `NonLmaxIncreasing` as `StrictMonoOn` on non-left-to-right-maxima. -/
@[simp, grind =] theorem nonLmaxIncreasing_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    NonLmaxIncreasing σ ↔ StrictMonoOn σ { i : Fin n | ¬ σ.IsLeftToRightMaxAt i } := Iff.rfl

/-- Computable decidability of `NonLmaxIncreasing`. -/
instance instDecidableNonLmaxIncreasing {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Decidable (NonLmaxIncreasing σ) :=
  decidable_of_iff
    (∀ i j : Fin n, ¬ σ.IsLeftToRightMaxAt i → ¬ σ.IsLeftToRightMaxAt j → i < j → σ i < σ j)
    ⟨fun h i hi j hj hij ↦ h i j hi hj hij, fun h _ _ hi hj hij ↦ h hi hj hij⟩

private def queueTwoSeqInv {n : ℕ} (s : QueueTransferState n) : Prop :=
  s.input.Pairwise (· < ·) ∧ s.queue.Pairwise (· < ·) ∧
    (∀ x ∈ s.queue, ∀ y ∈ s.input, x < y) ∧ (∀ x ∈ s.output, ∀ y ∈ s.input, x < y) ∧
    ∃ T : ℕ → Prop,
      (∀ i j : ℕ, (hij : i < j) → (hj : j < s.output.length) → T i → T j →
        s.output[i]'(hij.trans hj) < s.output[j]'hj) ∧
      (∀ i j : ℕ, (hij : i < j) → (hj : j < s.output.length) → ¬ T i → ¬ T j →
        s.output[i]'(hij.trans hj) < s.output[j]'hj) ∧
      (∀ (i : ℕ) (hi : i < s.output.length), ¬ T i → ∀ y ∈ s.queue, s.output[i]'hi < y)

private lemma queueTwoSeqInv_init (n : ℕ) : queueTwoSeqInv (queueTransferInit n) := by
  refine ⟨List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa [Fin.lt_def] using hij,
    List.Pairwise.nil, by simp, by simp, fun _ ↦ False, ?_, ?_, ?_⟩ <;> simp

private lemma queueTwoSeqInv_step {n : ℕ} {op : Combinatorics.MotzkinStep}
    {s₁ s₂ : QueueTransferState n} (hs : QueueTransferStep op s₁ s₂)
    (hinv : queueTwoSeqInv s₁) : queueTwoSeqInv s₂ := by
  rcases hinv with ⟨hinp, hq, hqi, hoi, T, hTT, hTc, hTcq⟩
  cases hs with
  | enqueue x inp q out =>
    dsimp only at hinp hq hqi hoi hTT hTc hTcq ⊢
    rcases List.pairwise_cons.mp hinp with ⟨hx_inp, hinp'⟩
    refine ⟨hinp', List.pairwise_append.mpr ⟨hq, List.pairwise_singleton _ _,
      fun a ha b hb ↦ by rw [List.mem_singleton.mp hb]; exact hqi a ha x List.mem_cons_self⟩,
      fun a ha y hy ↦ ?_, fun a ha y hy ↦ hoi a ha y (List.mem_cons_of_mem x hy),
      T, hTT, hTc, fun i hi hiT y hy ↦ ?_⟩
    · rcases List.mem_append.mp ha with haq | hax
      · exact hqi a haq y (List.mem_cons_of_mem x hy)
      · rw [List.mem_singleton.mp hax]; exact hx_inp y hy
    · rcases List.mem_append.mp hy with hyq | hyx
      · exact hTcq i hi hiT y hyq
      · rw [List.mem_singleton.mp hyx]; exact hoi (out[i]'hi) (List.getElem_mem hi) x (by simp)
  | transfer x inp q out =>
    dsimp only at hinp hq hqi hoi hTT hTc hTcq ⊢
    rcases List.pairwise_cons.mp hinp with ⟨hx_inp, hinp'⟩
    refine ⟨hinp', hq, fun a ha y hy ↦ hqi a ha y (List.mem_cons_of_mem x hy),
      fun a ha y hy ↦ ?_, fun k ↦ T k ∨ k = out.length, ?_, ?_, ?_⟩
    · rcases List.mem_append.mp ha with hao | hax
      · exact hoi a hao y (List.mem_cons_of_mem x hy)
      · rw [List.mem_singleton.mp hax]; exact hx_inp y hy
    · intro i j hij hj hiT hjT
      dsimp only at hj; simp only [List.length_append, List.length_singleton] at hj
      have hiT' : T i := hiT.resolve_right (by omega)
      by_cases hjo : j < out.length
      · simpa [List.getElem_append_left (hij.trans hjo), List.getElem_append_left hjo] using
          hTT i j hij hjo hiT' (hjT.resolve_right (by omega))
      · have hjeq : j = out.length := by omega
        subst hjeq
        simpa [List.getElem_append_left hij] using
          hoi (out[i]'hij) (List.getElem_mem hij) x List.mem_cons_self
    · intro i j hij hj hiT hjT
      dsimp only at hj; simp only [List.length_append, List.length_singleton] at hj
      have hjo : j < out.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) (fun h ↦ hjT (.inr h))
      simpa [List.getElem_append_left (hij.trans hjo), List.getElem_append_left hjo] using
        hTc i j hij hjo (fun h ↦ hiT (.inl h)) (fun h ↦ hjT (.inl h))
    · intro i hi hiT y hy
      dsimp only at hi; simp only [List.length_append, List.length_singleton] at hi
      have hio : i < out.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun h ↦ hiT (.inr h))
      simpa [List.getElem_append_left hio] using hTcq i hio (fun h ↦ hiT (.inl h)) y hy
  | dequeue x inp q out =>
    dsimp only at hinp hq hqi hoi hTT hTc hTcq ⊢
    rcases List.pairwise_cons.mp hq with ⟨hx_q, hq'⟩
    refine ⟨hinp, hq', fun a ha y hy ↦ hqi a (List.mem_cons_of_mem x ha) y hy,
      fun a ha y hy ↦ ?_, fun k ↦ T k ∧ k ≠ out.length, ?_, ?_, ?_⟩
    · rcases List.mem_append.mp ha with hao | hax
      · exact hoi a hao y hy
      · rw [List.mem_singleton.mp hax]; exact hqi x List.mem_cons_self y hy
    · intro i j hij hj hiT hjT
      dsimp only at hj; simp only [List.length_append, List.length_singleton] at hj
      have hjo : j < out.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjT.2
      simpa [List.getElem_append_left (hij.trans hjo), List.getElem_append_left hjo] using
        hTT i j hij hjo hiT.1 hjT.1
    · intro i j hij hj hiT hjT
      dsimp only at hj; simp only [List.length_append, List.length_singleton] at hj
      have hiT' : ¬ T i := fun h ↦ hiT ⟨h, by omega⟩
      by_cases hjo : j < out.length
      · simpa [List.getElem_append_left (hij.trans hjo), List.getElem_append_left hjo] using
          hTc i j hij hjo hiT' (fun h ↦ hjT ⟨h, by omega⟩)
      · have hjeq : j = out.length := by omega
        subst hjeq; simpa [List.getElem_append_left hij] using hTcq i hij hiT' x List.mem_cons_self
    · intro i hi hiT y hy
      dsimp only at hi; simp only [List.length_append, List.length_singleton] at hi
      by_cases hio : i < out.length
      · simpa [List.getElem_append_left hio] using
          hTcq i hio (fun h ↦ hiT ⟨h, by omega⟩) y (List.mem_cons_of_mem x hy)
      · have hieq : i = out.length := by omega
        subst hieq; simpa using hx_q y hy

private lemma queueTwoSeqInv_trace {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : QueueTransferState n} (htr : QueueTransferTrace ops s₁ s₂)
    (h₀ : queueTwoSeqInv s₁) : queueTwoSeqInv s₂ := by
  induction htr with
  | nil _ => exact h₀
  | cons hs _ ih => exact ih (queueTwoSeqInv_step hs h₀)

private lemma isTwoIncreasingInterleaving_of_isQueueable {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsQueueable σ) : IsTwoIncreasingInterleaving σ := by
  rcases h with ⟨ops, htr⟩
  rcases queueTwoSeqInv_trace htr (queueTwoSeqInv_init n) with ⟨_, _, _, _, T, hTT, hTc, _⟩
  refine ⟨{ a : Fin n | T a.val }, ?_, ?_⟩
  · exact fun a ha b hb hab ↦ by simpa using hTT a.val b.val hab (by simp) ha hb
  · exact fun a ha b hb hab ↦ by simpa using hTc a.val b.val hab (by simp) ha hb

private lemma avoidsPattern_perm321_of_isTwoIncreasingInterleaving {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : IsTwoIncreasingInterleaving σ) :
    σ.AvoidsPattern PatternPerm.perm321 := by
  rcases h with ⟨S, hS, hSc⟩
  rw [Equiv.Perm.avoidsPattern_perm321_iff]
  intro i j k hij hjk ⟨hkj, hji⟩
  have hik : i < k := hij.trans hjk
  have hki : σ k < σ i := hkj.trans hji
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;>
    first
    | exact (lt_asymm (hS hi hj hij) hji).elim
    | exact (lt_asymm (hS hi hk hik) hki).elim
    | exact (lt_asymm (hS hj hk hjk) hkj).elim
    | exact (lt_asymm (hSc hi hj hij) hji).elim
    | exact (lt_asymm (hSc hi hk hik) hki).elim
    | exact (lt_asymm (hSc hj hk hjk) hkj).elim

private lemma nonLmaxIncreasing_of_avoidsPattern_perm321 {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ.AvoidsPattern PatternPerm.perm321) : NonLmaxIncreasing σ := by
  rw [nonLmaxIncreasing_iff]
  intro j hj k _ hjk
  have hj' : ¬ ∀ i : Fin n, i < j → σ i < σ j := fun h ↦
    hj ((Equiv.Perm.isLeftToRightMaxAt_iff σ j).mpr h)
  push Not at hj'
  rcases hj' with ⟨i, hij, hji_le⟩
  have hji : σ j < σ i := lt_of_le_of_ne hji_le (σ.injective.ne hij.ne')
  by_contra hnot
  have hkj : σ k < σ j := lt_of_le_of_ne (not_lt.mp hnot) (σ.injective.ne hjk.ne')
  exact (Equiv.Perm.avoidsPattern_perm321_iff σ).mp hσ i j k hij hjk ⟨hkj, hji⟩

private lemma trace_enqueue_list {n : ℕ} :
    ∀ (xs inp q out : List (Fin n)),
      QueueTransferTrace (List.replicate xs.length .up) ⟨xs ++ inp, q, out⟩ ⟨inp, q ++ xs, out⟩
  | [], _, _, _ => by simpa using .nil _
  | x :: xs, inp, q, out => by
    simpa [List.replicate_succ, List.append_assoc] using
      QueueTransferTrace.cons (.enqueue x (xs ++ inp) q out)
        (trace_enqueue_list xs inp (q ++ [x]) out)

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
  have h1 : List.finRange n = (List.finRange n).take b ++ (List.finRange n).drop b :=
    (List.take_append_drop b (List.finRange n)).symm
  have hlen : ((List.finRange n).take b).length = b := by simp [Nat.le_of_lt hb]
  have hdrop : (List.finRange n).drop a =
      ((List.finRange n).take b).drop a ++ (List.finRange n).drop b := by
    conv_lhs => rw [h1]
    rw [List.drop_append_of_le_length (by omega)]
  rw [hdrop, drop_finRange_cons hb]

private lemma mem_take_finRange_lt {n a : ℕ} {x : Fin n} (hx : x ∈ (List.finRange n).take a) :
    x.val < a := by
  rcases List.mem_take_iff_getElem.mp hx with ⟨m, hm, hget⟩
  have hval := congrArg Fin.val hget
  simp only [List.getElem_finRange, Fin.val_cast] at hval
  have := List.length_take (i := a) (l := List.finRange n); omega

private lemma mem_drop_take_finRange_bounds {n a b : ℕ} {x : Fin n}
    (hx : x ∈ ((List.finRange n).take b).drop a) : a ≤ x.val ∧ x.val < b := by
  rcases List.mem_iff_getElem.mp hx with ⟨r, hr, hget⟩
  have hval := congrArg Fin.val hget
  simp only [List.getElem_drop, List.getElem_take, List.getElem_finRange, Fin.val_cast] at hval
  simp only [List.length_drop, List.length_take, List.length_finRange] at hr; omega

private def setQueueAt {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : List (Fin n) :=
  ((List.finRange n).take (setWatermark σ k)).filter (fun x ↦ decide (k ≤ (σ.symm x).val))

private def setMachineState {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) : QueueTransferState n :=
  ⟨(List.finRange n).drop (setWatermark σ k), setQueueAt σ k, ((List.finRange n).take k).map σ⟩

private lemma setQueueAt_step_lmax {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hle : setWatermark σ i.val ≤ (σ i).val) :
    setQueueAt σ i.val ++ ((List.finRange n).take (σ i).val).drop (setWatermark σ i.val) =
      setQueueAt σ (i.val + 1) := by
  have hwm_succ : setWatermark σ (i.val + 1) = (σ i).val + 1 := by rw [setWatermark_succ]; omega
  have hsplit : (List.finRange n).take ((σ i).val + 1) =
      (List.finRange n).take (setWatermark σ i.val) ++
        ((List.finRange n).take (σ i).val).drop (setWatermark σ i.val) ++ [σ i] := by
    have h1 : (List.finRange n).take (σ i).val =
        (List.finRange n).take (setWatermark σ i.val) ++
          ((List.finRange n).take (σ i).val).drop (setWatermark σ i.val) := by
      conv_lhs =>
        rw [← List.take_append_drop (setWatermark σ i.val) ((List.finRange n).take (σ i).val)]
      rw [List.take_take, Nat.min_eq_left hle]
    rw [take_succ_finRange (σ i), ← h1]
  rw [setQueueAt, setQueueAt, hwm_succ, hsplit, List.filter_append, List.filter_append]
  have hp1 : ((List.finRange n).take (setWatermark σ i.val)).filter
      (fun x ↦ decide (i.val + 1 ≤ (σ.symm x).val)) =
      ((List.finRange n).take (setWatermark σ i.val)).filter
        (fun x ↦ decide (i.val ≤ (σ.symm x).val)) := List.filter_congr fun x hx ↦ by
    have hlt := mem_take_finRange_lt hx
    have hne : (σ.symm x).val ≠ i.val := fun heq ↦ by
      have hx_eq : x = σ i := by simpa using congrArg σ (Fin.ext heq : σ.symm x = i)
      rw [hx_eq] at hlt; omega
    simp only [decide_eq_decide]; omega
  have hp2 : (((List.finRange n).take (σ i).val).drop (setWatermark σ i.val)).filter
      (fun x ↦ decide (i.val + 1 ≤ (σ.symm x).val)) =
      ((List.finRange n).take (σ i).val).drop (setWatermark σ i.val) :=
    List.filter_eq_self.mpr fun x hx ↦ by
      rcases mem_drop_take_finRange_bounds hx with ⟨hx_ge, hx_lt⟩
      simp only [decide_eq_true_eq]; by_contra hlt_idx
      by_cases heq_idx : (σ.symm x).val = i.val
      · have hx_eq : x = σ i := by simpa using congrArg σ (Fin.ext heq_idx : σ.symm x = i)
        rw [hx_eq] at hx_lt; omega
      · have hwm := (setWatermark_le_iff σ i.val (setWatermark σ i.val)).mp (le_refl _)
          (σ.symm x) (by omega)
        rw [σ.apply_symm_apply] at hwm; omega
  have hp3 : ([σ i] : List (Fin n)).filter (fun x ↦ decide (i.val + 1 ≤ (σ.symm x).val)) = [] := by
    simp
  rw [hp1, hp2, hp3, List.append_nil]

private lemma setQueueAt_step_nonLmax {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hnon : NonLmaxIncreasing σ) (i : Fin n) (hlt : (σ i).val < setWatermark σ i.val) :
    setQueueAt σ i.val = σ i :: setQueueAt σ (i.val + 1) := by
  have hwm_succ : setWatermark σ (i.val + 1) = setWatermark σ i.val := by
    rw [setWatermark_succ]; omega
  have hsplit : (List.finRange n).take (setWatermark σ i.val) =
      (List.finRange n).take (σ i).val ++ [σ i] ++
        (((List.finRange n).take (setWatermark σ i.val)).drop ((σ i).val + 1)) := by
    have h1 : (List.finRange n).take (setWatermark σ i.val) =
        (List.finRange n).take ((σ i).val + 1) ++
          (((List.finRange n).take (setWatermark σ i.val)).drop ((σ i).val + 1)) := by
      conv_lhs =>
        rw [← List.take_append_drop ((σ i).val + 1)
          ((List.finRange n).take (setWatermark σ i.val))]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    conv_lhs => rw [h1, take_succ_finRange (σ i)]
  have hall_lt : ∀ x ∈ (List.finRange n).take (σ i).val, (σ.symm x).val < i.val := fun x hx ↦ by
    have hlt_x : σ (σ.symm x) < σ i := by
      rw [σ.apply_symm_apply, Fin.lt_def]; exact mem_take_finRange_lt hx
    by_contra hge
    have hne : σ.symm x ≠ i := fun hmi ↦ lt_irrefl (σ i) (hmi ▸ hlt_x)
    have him : i < σ.symm x := Fin.lt_def.mpr (by omega)
    have hni : ¬ σ.IsLeftToRightMaxAt i := fun hi_lmax ↦
      not_le.mpr hlt ((setWatermark_le_apply_iff_isLeftToRightMaxAt σ i).mpr hi_lmax)
    have hnm : ¬ σ.IsLeftToRightMaxAt (σ.symm x) := fun hm_lmax ↦
      lt_asymm hlt_x ((Equiv.Perm.isLeftToRightMaxAt_iff σ (σ.symm x)).mp hm_lmax i him)
    exact lt_asymm hlt_x (hnon hni hnm him)
  rw [setQueueAt, setQueueAt, hwm_succ, hsplit, List.filter_append, List.filter_append,
    List.filter_append, List.filter_append]
  have hp1_l : ((List.finRange n).take (σ i).val).filter
      (fun x ↦ decide (i.val ≤ (σ.symm x).val)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by have := hall_lt x hx; simp; omega
  have hp1_r : ((List.finRange n).take (σ i).val).filter
      (fun x ↦ decide (i.val + 1 ≤ (σ.symm x).val)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx ↦ by have := hall_lt x hx; simp; omega
  have hp3 : (((List.finRange n).take (setWatermark σ i.val)).drop ((σ i).val + 1)).filter
      (fun x ↦ decide (i.val ≤ (σ.symm x).val)) =
      (((List.finRange n).take (setWatermark σ i.val)).drop ((σ i).val + 1)).filter
        (fun x ↦ decide (i.val + 1 ≤ (σ.symm x).val)) := List.filter_congr fun x hx ↦ by
    rcases mem_drop_take_finRange_bounds hx with ⟨hx_ge, _⟩
    have hne : (σ.symm x).val ≠ i.val := fun heq ↦ by
      have hx_eq : x = σ i := by simpa using congrArg σ (Fin.ext heq : σ.symm x = i)
      rw [hx_eq] at hx_ge; omega
    simp only [decide_eq_decide]; omega
  rw [hp1_l, hp1_r, hp3]; simp

private lemma trace_setPathSteps_from {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hnon : NonLmaxIncreasing σ) :
    ∀ d k : ℕ, k + d = n →
      QueueTransferTrace
        (setPathStepsAux (setWatermark σ k) (((List.finRange n).drop k).map σ))
        (setMachineState σ k) ⟨[], [], (List.finRange n).map σ⟩
  | 0, k, hkd => by
    have hkn : k = n := by omega
    subst hkn
    have hq_end : setQueueAt σ k = [] := List.filter_eq_nil_iff.mpr fun _ _ ↦ by simp
    have hst : setMachineState σ k = ⟨[], [], (List.finRange k).map σ⟩ := by
      simp [setMachineState, hq_end]
    rw [List.drop_of_length_le (by simp), List.map_nil, setPathStepsAux_nil, hst]; exact .nil _
  | d + 1, k, hkd => by
    have hk : k < n := by omega
    let i : Fin n := ⟨k, hk⟩
    have hdrop : ((List.finRange n).drop k).map σ = σ i :: ((List.finRange n).drop (k + 1)).map σ :=
      by rw [drop_finRange_cons hk, List.map_cons]
    have hih := trace_setPathSteps_from hnon d (k + 1) (by omega)
    have hout_next : ((List.finRange n).take k).map σ ++ [σ i] =
        ((List.finRange n).take (k + 1)).map σ := by
      change ((List.finRange n).take i.val).map σ ++ [σ i] =
        ((List.finRange n).take (i.val + 1)).map σ
      rw [take_succ_finRange i, List.map_append, List.map_singleton]
    rw [hdrop, setPathStepsAux_cons]
    split_ifs with hle
    · let mid := ((List.finRange n).take (σ i).val).drop (setWatermark σ i.val)
      have hmid_len : mid.length = (σ i).val - setWatermark σ i.val := by
        simp [mid, Nat.le_of_lt (σ i).isLt]
      have hinp_eq : (List.finRange n).drop (setWatermark σ k) =
          mid ++ (σ i :: (List.finRange n).drop ((σ i).val + 1)) := by
        simpa [mid, i] using finRange_drop_split_at hle (σ i).isLt
      have hwm_next : setWatermark σ (k + 1) = (σ i).val + 1 := by
        simpa [i, Nat.max_eq_right (by omega : setWatermark σ k ≤ (σ i).val + 1)] using
          setWatermark_succ σ i
      have hq_next : setQueueAt σ k ++ mid = setQueueAt σ (k + 1) := setQueueAt_step_lmax σ i hle
      have h1 : QueueTransferTrace (List.replicate ((σ i).val - setWatermark σ k) .up)
          (setMachineState σ k)
          ⟨σ i :: (List.finRange n).drop ((σ i).val + 1), setQueueAt σ k ++ mid,
            ((List.finRange n).take k).map σ⟩ := by
        simpa only [setMachineState, hinp_eq, hmid_len] using
          trace_enqueue_list mid (σ i :: (List.finRange n).drop ((σ i).val + 1))
            (setQueueAt σ k) (((List.finRange n).take k).map σ)
      have h2 : QueueTransferTrace [.level]
          ⟨σ i :: (List.finRange n).drop ((σ i).val + 1), setQueueAt σ k ++ mid,
            ((List.finRange n).take k).map σ⟩ (setMachineState σ (k + 1)) := by
        have hstep := QueueTransferStep.transfer (σ i) ((List.finRange n).drop ((σ i).val + 1))
          (setQueueAt σ k ++ mid) (((List.finRange n).take k).map σ)
        have hst : (⟨(List.finRange n).drop ((σ i).val + 1), setQueueAt σ k ++ mid,
            ((List.finRange n).take k).map σ ++ [σ i]⟩ : QueueTransferState n) =
            setMachineState σ (k + 1) := by
          simp only [setMachineState, hwm_next, hq_next, hout_next]
        exact .cons (hst ▸ hstep) (.nil _)
      rw [← hwm_next]; exact (h1.append h2).append hih
    · have hlt : (σ i).val < setWatermark σ k := not_le.mp hle
      have hwm_next : setWatermark σ (k + 1) = setWatermark σ k := by
        simpa [i, Nat.max_eq_left (by omega : (σ i).val + 1 ≤ setWatermark σ k)] using
          setWatermark_succ σ i
      have hq_eq : setQueueAt σ k = σ i :: setQueueAt σ (k + 1) :=
        setQueueAt_step_nonLmax hnon i hlt
      have hstep : QueueTransferStep .down (setMachineState σ k) (setMachineState σ (k + 1)) := by
        have hs := QueueTransferStep.dequeue (σ i) ((List.finRange n).drop (setWatermark σ k))
          (setQueueAt σ (k + 1)) (((List.finRange n).take k).map σ)
        have hst₁ : (⟨(List.finRange n).drop (setWatermark σ k), σ i :: setQueueAt σ (k + 1),
            ((List.finRange n).take k).map σ⟩ : QueueTransferState n) =
            setMachineState σ k := by simp only [setMachineState, hq_eq]
        have hst₂ : (⟨(List.finRange n).drop (setWatermark σ k), setQueueAt σ (k + 1),
            ((List.finRange n).take k).map σ ++ [σ i]⟩ : QueueTransferState n) =
            setMachineState σ (k + 1) := by simp only [setMachineState, hwm_next, hout_next]
        exact hst₁ ▸ hst₂ ▸ hs
      rw [← hwm_next]; exact .cons hstep hih

private lemma queuePermOfWeakDyck_setPath_of_nonLmaxIncreasing {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hnon : NonLmaxIncreasing σ) : queuePermOfWeakDyck (setPath σ).1 = σ := by
  refine (queueTransferTrace_iff_queuePermOfWeakDyck_eq (setPath σ).1 σ).mp ?_
  have htr := trace_setPathSteps_from hnon n 0 (zero_add n)
  have hinit : setMachineState σ 0 = queueTransferInit n := by
    simp [setMachineState, setQueueAt, queueTransferInit_def]
  rw [setWatermark_zero, List.drop_zero, ← setPathSteps_def, hinit] at htr
  simpa only [setPath_coe_steps] using htr

/-- For every `321`-avoiding permutation `σ : Equiv.Perm (Fin n)`, executing its canonical set-size
weak Dyck path `(setPath σ).1` on the queue machine recovers `σ`. -/
theorem queuePermOfWeakDyck_setPath_of_avoidsPattern_perm321 {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ.AvoidsPattern PatternPerm.perm321) : queuePermOfWeakDyck (setPath σ).1 = σ :=
  queuePermOfWeakDyck_setPath_of_nonLmaxIncreasing (nonLmaxIncreasing_of_avoidsPattern_perm321 hσ)

/-- For every weak Dyck path `w : WeakDyckPath n`, `queuePermOfWeakDyck w` avoids `321`. -/
theorem avoidsPattern_perm321_queuePermOfWeakDyck {n : ℕ} (w : WeakDyckPath n) :
    (queuePermOfWeakDyck w).AvoidsPattern PatternPerm.perm321 :=
  avoidsPattern_perm321_of_isTwoIncreasingInterleaving
    (isTwoIncreasingInterleaving_of_isQueueable ⟨w.1, queueTransferTrace_queuePermOfWeakDyck w⟩)

/-- A permutation is queueable if and only if it is an interleaving of at most two increasing
subsequences. -/
theorem isQueueable_iff_isTwoIncreasingInterleaving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsQueueable σ ↔ IsTwoIncreasingInterleaving σ :=
  ⟨isTwoIncreasingInterleaving_of_isQueueable, fun h ↦
    (isQueueable_iff_exists_weakDyckPath σ).mpr ⟨(setPath σ).1,
      queuePermOfWeakDyck_setPath_of_avoidsPattern_perm321
        (avoidsPattern_perm321_of_isTwoIncreasingInterleaving h)⟩⟩

/-- A permutation is an interleaving of at most two increasing subsequences if and only if it
avoids `321`. -/
theorem isTwoIncreasingInterleaving_iff_avoidsPattern_perm321 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsTwoIncreasingInterleaving σ ↔ σ.AvoidsPattern PatternPerm.perm321 :=
  ⟨avoidsPattern_perm321_of_isTwoIncreasingInterleaving, fun h321 ↦
    ⟨{ i : Fin n | σ.IsLeftToRightMaxAt i }, strictMonoOn_lmaxSet σ,
      nonLmaxIncreasing_of_avoidsPattern_perm321 h321⟩⟩

/-- A permutation avoids `321` if and only if it is strictly increasing on the complement of its
left-to-right maximum positions. -/
theorem avoidsPattern_perm321_iff_nonLmaxIncreasing {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.AvoidsPattern PatternPerm.perm321 ↔ NonLmaxIncreasing σ :=
  ⟨nonLmaxIncreasing_of_avoidsPattern_perm321, fun hnon ↦
    avoidsPattern_perm321_of_isTwoIncreasingInterleaving
      ⟨{ i : Fin n | σ.IsLeftToRightMaxAt i }, strictMonoOn_lmaxSet σ, hnon⟩⟩

/-- A permutation is queueable if and only if it avoids `321`. -/
theorem isQueueable_iff_avoidsPattern_perm321 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsQueueable σ ↔ σ.AvoidsPattern PatternPerm.perm321 :=
  (isQueueable_iff_isTwoIncreasingInterleaving σ).trans
    (isTwoIncreasingInterleaving_iff_avoidsPattern_perm321 σ)

/-- A permutation is queueable if and only if its non-left-to-right-maximum subsequence is strictly
increasing. -/
theorem isQueueable_iff_nonLmaxIncreasing {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsQueueable σ ↔ NonLmaxIncreasing σ :=
  (isQueueable_iff_avoidsPattern_perm321 σ).trans (avoidsPattern_perm321_iff_nonLmaxIncreasing σ)

/-- Computable decidability of `IsQueueable`. -/
instance instDecidableIsQueueable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (IsQueueable σ) :=
  decidable_of_iff (σ.AvoidsPattern PatternPerm.perm321)
    (isQueueable_iff_avoidsPattern_perm321 σ).symm

/-- Computable `Fintype` instance on the subtype of queueable permutations of `Fin n`. -/
instance instFintypeQueueable (n : ℕ) : Fintype { σ : Equiv.Perm (Fin n) // IsQueueable σ } :=
  inferInstance

/-! ### 3. Peak reductions, peakless bijection, Catalan count, and storage-fee minimization -/

/-- Collapsing an adjacent `[.up, .down]` peak to `[.level]` at height `0` (`stepHeight u u.length
= 0`, so the queue is empty before the peak) preserves `queuePermOfWeakDyck`. -/
theorem queuePermOfWeakDyck_replace_peak_level_of_height_zero {n : ℕ}
    {u v : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n (u ++ [.up, .down] ++ v)) (h0 : stepHeight u u.length = 0) :
    queuePermOfWeakDyck ⟨u ++ [.level] ++ v, isWeakDyckSteps_replace_peak_level h⟩ =
      queuePermOfWeakDyck ⟨u ++ [.up, .down] ++ v, h⟩ := by
  let w₁ : WeakDyckPath n := ⟨u ++ [.up, .down] ++ v, h⟩
  let w₂ : WeakDyckPath n := ⟨u ++ [.level] ++ v, isWeakDyckSteps_replace_peak_level h⟩
  refine (queueTransferTrace_iff_queuePermOfWeakDyck_eq w₂ (queuePermOfWeakDyck w₁)).mp ?_
  rcases QueueTransferTrace.split_append.mp (queueTransferTrace_queuePermOfWeakDyck w₁) with
    ⟨s₂, hu_mid, hv⟩
  rcases QueueTransferTrace.split_append.mp hu_mid with ⟨⟨inp₁, q₁, out₁⟩, hu, hmid⟩
  have hqlen : q₁.length = 0 := by
    have ht : QueueTransferTrace (u.take u.length) (queueTransferInit n) ⟨inp₁, q₁, out₁⟩ := by
      simpa using hu
    simpa [h0] using queue_length_eq_stepHeight_of_trace_take ht
  obtain rfl : q₁ = [] := List.eq_nil_of_length_eq_zero hqlen
  cases hmid with | cons hs_up hrest => cases hs_up with | enqueue x inp' _ _ =>
    cases hrest with | cons hs_down hnil => cases hs_down with | dequeue _ _ _ _ =>
      cases hnil; exact (hu.append (.cons (.transfer x inp' [] out₁) (.nil _))).append hv

/-- Inverting an adjacent `[.up, .down]` peak into `[.down, .up]` at positive height
(`0 < stepHeight u u.length`, so the queue is nonempty before the peak) preserves
`queuePermOfWeakDyck`. -/
theorem queuePermOfWeakDyck_swap_peak_of_pos_height {n : ℕ}
    {u v : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n (u ++ [.up, .down] ++ v)) (hpos : 0 < stepHeight u u.length) :
    queuePermOfWeakDyck
        ⟨u ++ [.down, .up] ++ v, isWeakDyckSteps_swap_peak_of_pos_height h hpos⟩ =
      queuePermOfWeakDyck ⟨u ++ [.up, .down] ++ v, h⟩ := by
  let w₁ : WeakDyckPath n := ⟨u ++ [.up, .down] ++ v, h⟩
  let w₂ : WeakDyckPath n :=
    ⟨u ++ [.down, .up] ++ v, isWeakDyckSteps_swap_peak_of_pos_height h hpos⟩
  refine (queueTransferTrace_iff_queuePermOfWeakDyck_eq w₂ (queuePermOfWeakDyck w₁)).mp ?_
  rcases QueueTransferTrace.split_append.mp (queueTransferTrace_queuePermOfWeakDyck w₁) with
    ⟨s₂, hu_mid, hv⟩
  rcases QueueTransferTrace.split_append.mp hu_mid with ⟨⟨inp₁, q₁, out₁⟩, hu, hmid⟩
  have hqpos : 0 < q₁.length := by
    have ht : QueueTransferTrace (u.take u.length) (queueTransferInit n) ⟨inp₁, q₁, out₁⟩ := by
      simpa using hu
    simpa [queue_length_eq_stepHeight_of_trace_take ht] using hpos
  cases q₁ with
  | nil => simp at hqpos
  | cons y q' =>
    cases hmid with | cons hs_up hrest => cases hs_up with | enqueue x inp' _ _ =>
      cases hrest with | cons hs_down hnil => cases hs_down with | dequeue _ _ _ _ =>
        cases hnil
        exact (hu.append (.cons (.dequeue y (x :: inp') q' out₁)
          (.cons (.enqueue x inp' q' (out₁ ++ [y])) (.nil _)))).append hv

private lemma isPeaklessSteps_suffix {u v : List Combinatorics.MotzkinStep}
    (h : IsPeaklessSteps (u ++ v)) : IsPeaklessSteps v := by
  rw [isPeaklessSteps_iff] at h ⊢; rintro ⟨a, b, rfl⟩; exact h ⟨u ++ a, b, by simp⟩

private lemma peakless_decomposition :
    ∀ s : List Combinatorics.MotzkinStep, IsPeaklessSteps s →
      s = [] ∨ (∃ m : ℕ, s = List.replicate (m + 1) .up) ∨
        (∃ t : List Combinatorics.MotzkinStep, s = .down :: t) ∨
        (∃ (m : ℕ) (t : List Combinatorics.MotzkinStep),
          s = List.replicate m .up ++ (.level :: t))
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

private lemma inv_step_up_drop {n wm : ℕ} {q out : List (Fin n)} {s₂ : QueueTransferState n}
    (hs : QueueTransferStep .up ⟨(List.finRange n).drop wm, q, out⟩ s₂) :
    ∃ hlt : wm < n, s₂ = ⟨(List.finRange n).drop (wm + 1), q ++ [⟨wm, hlt⟩], out⟩ := by
  generalize hs₁ : (⟨(List.finRange n).drop wm, q, out⟩ : QueueTransferState n) = s₁ at hs
  cases hs with | enqueue x inp' _ _ =>
    rcases QueueTransferState.mk.inj hs₁.symm with ⟨hinp, rfl, rfl⟩
    rcases cons_eq_drop_finRange hinp with ⟨hlt, rfl, rfl⟩; exact ⟨hlt, rfl⟩

private lemma inv_step_level_drop {n wm : ℕ} {q out : List (Fin n)} {s₂ : QueueTransferState n}
    (hs : QueueTransferStep .level ⟨(List.finRange n).drop wm, q, out⟩ s₂) :
    ∃ hlt : wm < n, s₂ = ⟨(List.finRange n).drop (wm + 1), q, out ++ [⟨wm, hlt⟩]⟩ := by
  generalize hs₁ : (⟨(List.finRange n).drop wm, q, out⟩ : QueueTransferState n) = s₁ at hs
  cases hs with | transfer x inp' _ _ =>
    rcases QueueTransferState.mk.inj hs₁.symm with ⟨hinp, rfl, rfl⟩
    rcases cons_eq_drop_finRange hinp with ⟨hlt, rfl, rfl⟩; exact ⟨hlt, rfl⟩

private lemma inv_step_down_state {n : ℕ} {inp q out : List (Fin n)} {s₂ : QueueTransferState n}
    (hs : QueueTransferStep .down ⟨inp, q, out⟩ s₂) :
    ∃ (x : Fin n) (q' : List (Fin n)), q = x :: q' ∧ s₂ = ⟨inp, q', out ++ [x]⟩ := by
  generalize hs₁ : (⟨inp, q, out⟩ : QueueTransferState n) = s₁ at hs
  cases hs with | dequeue x _ q' _ =>
    rcases QueueTransferState.mk.inj hs₁.symm with ⟨rfl, rfl, rfl⟩; exact ⟨x, q', rfl, rfl⟩

private lemma inv_trace_replicate_up {n : ℕ} :
    ∀ (m wm : ℕ) (q out fullOut : List (Fin n)) (rest : List Combinatorics.MotzkinStep),
      (∀ y ∈ q, y.val < wm) →
      QueueTransferTrace (List.replicate m .up ++ (.level :: rest))
        ⟨(List.finRange n).drop wm, q, out⟩ ⟨[], [], fullOut⟩ →
      ∃ (hlt : wm + m < n) (q' : List (Fin n)), (∀ y ∈ q', y.val < wm + m + 1) ∧
        QueueTransferTrace rest ⟨(List.finRange n).drop (wm + m + 1), q', out ++ [⟨wm + m, hlt⟩]⟩
          ⟨[], [], fullOut⟩
  | 0, wm, q, out, fullOut, rest, hq, htr => by
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero] at htr ⊢
    cases htr with | cons hs hrest =>
      rcases inv_step_level_drop hs with ⟨hlt, rfl⟩
      exact ⟨hlt, q, fun y hy ↦ Nat.lt_succ_of_lt (hq y hy), hrest⟩
  | m + 1, wm, q, out, fullOut, rest, hq, htr => by
    rw [List.replicate_succ, List.cons_append] at htr
    cases htr with | cons hs hrest =>
      rcases inv_step_up_drop hs with ⟨hlt₀, rfl⟩
      have hq₁ : ∀ y ∈ q ++ [⟨wm, hlt₀⟩], y.val < wm + 1 := fun y hy ↦ by
        rcases List.mem_append.mp hy with hyq | hyx
        · exact Nat.lt_succ_of_lt (hq y hyq)
        · rw [List.mem_singleton.mp hyx]; exact Nat.lt_succ_self wm
      rcases inv_trace_replicate_up m (wm + 1) (q ++ [⟨wm, hlt₀⟩]) out fullOut rest hq₁ hrest
        with ⟨hlt, q', hq', htr'⟩
      have hadd : wm + 1 + m = wm + (m + 1) := by omega
      exact ⟨hadd ▸ hlt, q', fun y hy ↦ by have := hq' y hy; omega, by simpa [hadd] using htr'⟩

private lemma peakless_trace_eq_setPathStepsAux {n : ℕ} :
    ∀ (k : ℕ) (ops : List Combinatorics.MotzkinStep), ops.length = k → IsPeaklessSteps ops →
      ∀ (wm : ℕ) (q out fullOut : List (Fin n)), (∀ y ∈ q, y.val < wm) →
        QueueTransferTrace ops ⟨(List.finRange n).drop wm, q, out⟩ ⟨[], [], fullOut⟩ →
        ∃ restOut : List (Fin n), fullOut = out ++ restOut ∧ setPathStepsAux wm restOut = ops := by
  intro k; refine Nat.strong_induction_on k fun len ih ops hlen hpkl wm q out fullOut hq htr ↦ ?_
  rcases peakless_decomposition ops hpkl with rfl | ⟨m, rfl⟩ | ⟨t, rfl⟩ | ⟨m, t, rfl⟩
  · generalize hs₁ : (⟨(List.finRange n).drop wm, q, out⟩ : QueueTransferState n) = s₁ at htr
    generalize hs₂ : (⟨[], [], fullOut⟩ : QueueTransferState n) = s₂ at htr
    cases htr; rcases QueueTransferState.mk.inj (hs₁.trans hs₂.symm) with ⟨_, _, rfl⟩
    exact ⟨[], by simp, rfl⟩
  · exfalso; have hc := (queueTransferTrace_counts htr).2.1
    have h1 : (Combinatorics.MotzkinStep.up == .down) = false := rfl
    simp [List.count_replicate, h1] at hc
  · cases htr with | cons hs hrest =>
      rcases inv_step_down_state hs with ⟨x, q', rfl, rfl⟩
      have hx : x.val < wm := hq x List.mem_cons_self
      have hq' : ∀ y ∈ q', y.val < wm := fun y hy ↦ hq y (List.mem_cons_of_mem x hy)
      rcases ih t.length (by simp [← hlen]) t rfl ((isPeaklessSteps_cons_down t).mp hpkl)
        wm q' (out ++ [x]) fullOut hq' hrest with ⟨restOut', hfull, hsteps⟩
      refine ⟨x :: restOut', by simpa [List.append_assoc] using hfull, ?_⟩
      rw [setPathStepsAux_cons, ite_eq_right (not_le.mpr hx), hsteps]
  · rcases inv_trace_replicate_up m wm q out fullOut t hq htr with ⟨hlt, q', hq', htr'⟩
    have ht_pkl := (isPeaklessSteps_cons_level t).mp (isPeaklessSteps_suffix hpkl)
    rcases ih t.length (by simp [← hlen]; omega) t rfl ht_pkl (wm + m + 1) q'
      (out ++ [⟨wm + m, hlt⟩]) fullOut hq' htr' with ⟨restOut', hfull, hsteps⟩
    refine ⟨⟨wm + m, hlt⟩ :: restOut', by simpa [List.append_assoc] using hfull, ?_⟩
    rw [setPathStepsAux_cons, ite_eq_left (Nat.le_add_right wm m)]
    simpa [Nat.add_sub_cancel_left, List.append_assoc] using
      congrArg (fun l ↦ List.replicate m Combinatorics.MotzkinStep.up ++ (.level :: l)) hsteps

/-- Left-inverse law on `PeaklessWeakDyckPath n`: for every peakless weak Dyck path `p`, the
canonical set-size path `setPath (queuePermOfWeakDyck p.1)` equals `p`. -/
theorem setPath_queuePermOfWeakDyck {n : ℕ} (p : PeaklessWeakDyckPath n) :
    setPath (queuePermOfWeakDyck p.1) = p := by
  have hpkl : IsPeaklessSteps p.1.1 := (WeakDyckPath.isPeakless_iff p.1).mp p.2
  have htr : QueueTransferTrace p.1.1 ⟨(List.finRange n).drop 0, [], []⟩
      ⟨[], [], (List.finRange n).map (queuePermOfWeakDyck p.1)⟩ := by
    simpa [queueTransferInit_def] using queueTransferTrace_queuePermOfWeakDyck p.1
  rcases peakless_trace_eq_setPathStepsAux p.1.1.length p.1.1 rfl hpkl 0 [] []
    ((List.finRange n).map (queuePermOfWeakDyck p.1)) (by simp) htr with ⟨restOut, hfull, hsteps⟩
  rw [List.nil_append] at hfull; subst hfull
  apply Subtype.ext; apply Subtype.ext; rw [setPath_coe_steps, setPathSteps_def, hsteps]

/-- Two `321`-avoiding permutations `σ, τ : Equiv.Perm (Fin n)` with the same left-to-right maximum
positions and values (`SameLmaxData σ τ`) are equal. -/
theorem eq_of_avoidsPattern_perm321_of_sameLmaxData {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : σ.AvoidsPattern PatternPerm.perm321) (hτ : τ.AvoidsPattern PatternPerm.perm321)
    (hlmax : SameLmaxData σ τ) : σ = τ := by
  have hpath : setPath σ = setPath τ := (setPath_eq_iff_sameLmaxData σ τ).mpr hlmax
  rw [← queuePermOfWeakDyck_setPath_of_avoidsPattern_perm321 hσ,
    ← queuePermOfWeakDyck_setPath_of_avoidsPattern_perm321 hτ, hpath]

/-- Explicit bijection between queueable permutations of `Fin n` and peakless weak Dyck paths of
order `n`, sending `σ` to `setPath σ.1` and `p` to `queuePermOfWeakDyck p.1`. -/
def queueableEquivPeaklessWeakDyckPath (n : ℕ) :
    { σ : Equiv.Perm (Fin n) // IsQueueable σ } ≃ PeaklessWeakDyckPath n where
  toFun σ := setPath σ.1
  invFun p := ⟨queuePermOfWeakDyck p.1,
    (isQueueable_iff_avoidsPattern_perm321 _).mpr (avoidsPattern_perm321_queuePermOfWeakDyck p.1)⟩
  left_inv σ := Subtype.ext (queuePermOfWeakDyck_setPath_of_avoidsPattern_perm321
    ((isQueueable_iff_avoidsPattern_perm321 σ.1).mp σ.2))
  right_inv p := setPath_queuePermOfWeakDyck p

/-- Applying `queueableEquivPeaklessWeakDyckPath n` evaluates `setPath`. -/
@[simp, grind =] theorem queueableEquivPeaklessWeakDyckPath_apply {n : ℕ}
    (σ : { σ : Equiv.Perm (Fin n) // IsQueueable σ }) :
    queueableEquivPeaklessWeakDyckPath n σ = setPath σ.1 := rfl

/-- Applying `(queueableEquivPeaklessWeakDyckPath n).symm` evaluates `queuePermOfWeakDyck`. -/
@[simp, grind =] theorem queueableEquivPeaklessWeakDyckPath_symm_apply {n : ℕ}
    (p : PeaklessWeakDyckPath n) :
    ((queueableEquivPeaklessWeakDyckPath n).symm p).1 = queuePermOfWeakDyck p.1 := rfl

/-- The number of queueable permutations of `Fin n` equals the `n`-th Catalan number `catalan n`. -/
theorem card_queueable (n : ℕ) :
    Fintype.card { σ : Equiv.Perm (Fin n) // IsQueueable σ } = catalan n := by
  rw [Fintype.card_congr (queueableEquivPeaklessWeakDyckPath n), card_peaklessWeakDyckPath]

/-- The number of `321`-avoiding permutations of `Fin n` equals `catalan n`. -/
theorem card_avoidsFinset_perm321 (n : ℕ) :
    (Equiv.Perm.avoidsFinset n PatternPerm.perm321).card = catalan n := by
  have heq : Equiv.Perm.avoidsFinset n PatternPerm.perm321 ≃
      { σ : Equiv.Perm (Fin n) // IsQueueable σ } :=
    Equiv.subtypeEquivRight fun σ ↦
      Equiv.Perm.mem_avoidsFinset.trans (isQueueable_iff_avoidsPattern_perm321 σ).symm
  rw [← Fintype.card_coe, Fintype.card_congr heq, card_queueable]

private lemma setPath_optimality_aux {n : ℕ} :
    ∀ (fee : ℕ) (w : WeakDyckPath n), w.storageFee = fee →
      (setPath (queuePermOfWeakDyck w)).1.storageFee ≤ w.storageFee ∧
        (w ≠ (setPath (queuePermOfWeakDyck w)).1 →
          (setPath (queuePermOfWeakDyck w)).1.storageFee < w.storageFee) ∧
        (setPath (queuePermOfWeakDyck w)).1.1.length ≤ w.1.length := by
  intro fee; refine Nat.strong_induction_on fee fun k ih w hfee ↦ ?_
  by_cases hpkl : IsPeaklessSteps w.1
  · let hp : PeaklessWeakDyckPath n := ⟨w, (WeakDyckPath.isPeakless_iff w).mpr hpkl⟩
    have heq : (setPath (queuePermOfWeakDyck w)).1 = w :=
      congrArg Subtype.val (setPath_queuePermOfWeakDyck hp)
    exact ⟨by rw [heq], fun hne ↦ absurd heq.symm hne, by rw [heq]⟩
  · rcases exists_peak_split_of_not_isPeaklessSteps hpkl with ⟨u, v, hw_eq⟩
    have hwd : IsWeakDyckSteps n (u ++ [.up, .down] ++ v) := hw_eq ▸ w.2
    have hw_sub : w = ⟨u ++ [.up, .down] ++ v, hwd⟩ := Subtype.ext hw_eq
    rcases Nat.eq_zero_or_pos (stepHeight u u.length) with h0 | hpos
    · let w' : WeakDyckPath n := ⟨u ++ [.level] ++ v, isWeakDyckSteps_replace_peak_level hwd⟩
      have hperm : queuePermOfWeakDyck w' = queuePermOfWeakDyck w := by
        rw [hw_sub]; exact queuePermOfWeakDyck_replace_peak_level_of_height_zero hwd h0
      have hfee_lt : w'.storageFee < w.storageFee := by
        have hred := stepStorageFee_replace_peak_level hwd
        rw [WeakDyckPath.storageFee_def, WeakDyckPath.storageFee_def, hw_eq]
        change stepStorageFee (u ++ [.level] ++ v) < stepStorageFee (u ++ [.up, .down] ++ v); omega
      have hlen_le : w'.1.length ≤ w.1.length := by dsimp only [w']; rw [hw_eq]; simp
      rcases ih w'.storageFee (hfee ▸ hfee_lt) w' rfl with ⟨hle', _, hlen'⟩
      rw [hperm] at hle' hlen'
      exact ⟨hle'.trans hfee_lt.le, fun _ ↦ lt_of_le_of_lt hle' hfee_lt, hlen'.trans hlen_le⟩
    · let w' : WeakDyckPath n :=
        ⟨u ++ [.down, .up] ++ v, isWeakDyckSteps_swap_peak_of_pos_height hwd hpos⟩
      have hperm : queuePermOfWeakDyck w' = queuePermOfWeakDyck w := by
        rw [hw_sub]; exact queuePermOfWeakDyck_swap_peak_of_pos_height hwd hpos
      have hfee_lt : w'.storageFee < w.storageFee := by
        have hred := stepStorageFee_swap_peak_of_pos_height v hpos
        rw [WeakDyckPath.storageFee_def, WeakDyckPath.storageFee_def, hw_eq]
        change stepStorageFee (u ++ [.down, .up] ++ v) < stepStorageFee (u ++ [.up, .down] ++ v)
        omega
      have hlen_eq : w'.1.length = w.1.length := by dsimp only [w']; rw [hw_eq]; simp
      rcases ih w'.storageFee (hfee ▸ hfee_lt) w' rfl with ⟨hle', _, hlen'⟩
      rw [hperm] at hle' hlen'
      exact ⟨hle'.trans hfee_lt.le, fun _ ↦ lt_of_le_of_lt hle' hfee_lt, hlen'.trans_eq hlen_eq⟩

/-- Among all weak Dyck paths `w` realizing a queueable permutation `σ`, the canonical peakless
weak Dyck path `(setPath σ).1` minimizes the aggregate queue storage fee `w.storageFee`. -/
theorem storageFee_setPath_le_of_queuePermOfWeakDyck_eq {n : ℕ} {w : WeakDyckPath n}
    {σ : Equiv.Perm (Fin n)} (hw : queuePermOfWeakDyck w = σ) :
    (setPath σ).1.storageFee ≤ w.storageFee := by
  subst hw; exact (setPath_optimality_aux w.storageFee w rfl).1

/-- Among all weak Dyck paths `w` realizing `σ`, `(setPath σ).1` is the unique minimizer of the
aggregate queue storage fee: `w.storageFee = (setPath σ).1.storageFee` holds if and only if
`w = (setPath σ).1`. -/
theorem storageFee_eq_setPath_iff_of_queuePermOfWeakDyck_eq {n : ℕ} {w : WeakDyckPath n}
    {σ : Equiv.Perm (Fin n)} (hw : queuePermOfWeakDyck w = σ) :
    w.storageFee = (setPath σ).1.storageFee ↔ w = (setPath σ).1 := by
  subst hw; refine ⟨fun heq ↦ ?_, fun h ↦ congrArg WeakDyckPath.storageFee h⟩
  by_contra hne; exact (ne_of_lt ((setPath_optimality_aux w.storageFee w rfl).2.1 hne)) heq.symm

/-- Every weak Dyck path `w` realizing `σ` uses at least `(setPath σ).1.1.length` operations. -/
theorem length_setPath_le_of_queuePermOfWeakDyck_eq {n : ℕ} {w : WeakDyckPath n}
    {σ : Equiv.Perm (Fin n)} (hw : queuePermOfWeakDyck w = σ) :
    (setPath σ).1.1.length ≤ w.1.length := by
  subst hw; exact (setPath_optimality_aux w.storageFee w rfl).2.2

/-- Moving an item to the queue early can preserve the minimum operation count while strictly
increasing the storage fee: for `2143` on `Fin 4`, `w_early = [.up, .level, .up, .down, .level,
.down]` is distinct from `(setPath σ).1 = [.up, .level, .down, .up, .level, .down]`, yet realizes
the same queueable permutation in the same minimum length `6` with strictly larger storage fee
(`6 > 4`). -/
theorem exists_queueWeakDyck_same_length_ne_setPath :
    ∃ (σ : Equiv.Perm (Fin 4)) (w : WeakDyckPath 4),
      queuePermOfWeakDyck w = σ ∧ w ≠ (setPath σ).1 ∧
        w.1.length = (setPath σ).1.1.length ∧ (setPath σ).1.storageFee < w.storageFee := by
  let σ : Equiv.Perm (Fin 4) := PatternPerm.perm2143.perm
  let w : WeakDyckPath 4 := ⟨[.up, .level, .up, .down, .level, .down], by decide⟩
  refine ⟨σ, w, Equiv.ext fun i ↦ by fin_cases i <;> decide, ?_, by decide, by decide⟩
  intro heq; have h1 : w.1 = (setPath σ).1.1 := congrArg Subtype.val heq; revert h1; decide

/-! ### 4. Seven-element queue execution example -/

/-- The `11`-step peakless weak Dyck path of order `7` from the worked queue table for
`(2, 1, 5, 7, 3, 4, 6)` (zero-indexed `[1, 0, 4, 6, 2, 3, 5]`). -/
def doyleQueueExample7Path : PeaklessWeakDyckPath 7 :=
  ⟨⟨[.up, .level, .down, .up, .up, .level, .up, .level, .down, .down, .down], by decide⟩, by decide⟩

/-- Executing `doyleQueueExample7Path` on the queue machine yields `[1, 0, 4, 6, 2, 3, 5]`. -/
theorem queuePermOfWeakDyck_doyleQueueExample7 :
    (List.finRange 7).map (queuePermOfWeakDyck doyleQueueExample7Path.1) =
      [1, 0, 4, 6, 2, 3, 5] := by decide

end Papers.arxiv_1201_6580
