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
# Stackable Permutations, Weak Dyck Executions, `312`-Avoidance, and Storage Minimization

Operational semantics of standard push/pop stacks (`DyckStep`) and stacks with direct
input-to-output transfers (`Combinatorics.MotzkinStep`) on `Fin n`, deterministic execution of
standard Dyck words and weak Dyck paths, peak-collapse invariance, equivalence of stackability with
and without direct transfers, Knuth's characterization of stackable permutations as `312`-avoiding
permutations, bijections with peakless weak Dyck paths (`setPath`) and standard Dyck words of
semilength `n`, Catalan enumeration, uniqueness of `312`-avoiding permutations with prescribed
left-to-right maxima, and strict global minimization of operation count and aggregate storage fee
by `setPath`, formalized under standard Lean axioms.

## Main declarations

- `StackState`, `stackInit`, `StackStep`, `StackTrace`, `IsStackable`, `isStackable_one`,
  `isStackable_revPerm`, `stackExecStep`, `stackExec`, `dyckWordToStackPerm`,
  `length_stack_stackExec_take_dyckWord`, `count_and_prefix_of_stackTrace`, `dyckWordOfStackTrace`.
- `StackTransferStep`, `StackTransferTrace`, `IsStackObtainableWithTransfer`,
  `stackTransferExecStep`, `stackTransferExec`, `stackPermOfWeakDyck`,
  `stackPermOfWeakDyck_replace_peak_level`, `isStackObtainableWithTransfer_iff_isStackable`.
- `avoidsPattern_perm312_stackPermOfWeakDyck`, `setPath_stackPermOfWeakDyck`,
  `stackPermOfWeakDyck_setPath_of_avoidsPattern_perm312`,
  `eq_of_avoidsPattern_perm312_of_sameLmaxData`, `isStackable_iff_avoidsPattern_perm312`,
  `stackableEquivPeaklessWeakDyckPath`, `stackableEquivDyckWord`, `card_stackable`.
- `length_setPath_le_of_stackPermOfWeakDyck_eq`, `length_eq_setPath_iff_of_stackPermOfWeakDyck_eq`,
  `storageFee_setPath_le_of_stackPermOfWeakDyck_eq`,
  `storageFee_eq_setPath_iff_of_stackPermOfWeakDyck_eq`, `stackPermOfWeakDyck_example_fin7`.

## Source correspondence

- `knuth.tex` (`arXiv:1201.6580v1`):
  - Sections 2 & 4 (Exercise 2.2.1-5, lines 297–359): push/pop stack sorting, identity and
    reversing examples, `312`-avoidance theorem, Dyck-path bijection, and Catalan count.
  - Sections 3 & 4 (lines 360–380): direct input-to-output transfers, weak Dyck height records,
    peak collapse, bijection with peakless weak Dyck paths, and `n = 7` example.
  - Sections 4 & 5 (lines 369–372, 477–478, 492–497, 542–566): unique minimization of operation
    count and aggregate storage fee by `setPath σ`, and `SameLmaxData` uniqueness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_6580

private lemma count_motzkinStep_cons (a x : Combinatorics.MotzkinStep)
    (t : List Combinatorics.MotzkinStep) :
    (a :: t).count x = (if a = x then 1 else 0) + t.count x := by
  cases a <;> cases x <;> simp <;> omega

/-! ### 1. Machine state and standard push/pop stack semantics -/

/-- Instantaneous state of a stack machine on `Fin n`, consisting of remaining `input`, `stack`
(top at head), and emitted `output`. -/
@[ext] structure StackState (n : ℕ) where
  /-- Remaining input elements waiting to enter the machine. -/
  input : List (Fin n)
  /-- Elements currently held on the stack, ordered from top to bottom. -/
  stack : List (Fin n)
  /-- Elements emitted so far, ordered from first output to most recent output. -/
  output : List (Fin n)
  deriving DecidableEq, Repr

/-- Initial state of the stack machine on `Fin n` (`List.finRange n` input, empty stack/output). -/
def stackInit (n : ℕ) : StackState n := ⟨List.finRange n, [], []⟩
/-- Definitional unfolding of `stackInit`. -/
theorem stackInit_def (n : ℕ) : stackInit n = ⟨List.finRange n, [], []⟩ := rfl
/-- The initial input stream of `stackInit n` is `List.finRange n`. -/
@[simp, grind =] theorem stackInit_input (n : ℕ) : (stackInit n).input = List.finRange n := rfl
/-- The initial stack of `stackInit n` is empty. -/
@[simp, grind =] theorem stackInit_stack (n : ℕ) : (stackInit n).stack = [] := rfl
/-- The initial output stream of `stackInit n` is empty. -/
@[simp, grind =] theorem stackInit_output (n : ℕ) : (stackInit n).output = [] := rfl

/-- Single-step transition relation of a standard push/pop stack machine on `Fin n`. -/
inductive StackStep {n : ℕ} : DyckStep → StackState n → StackState n → Prop
  /-- Push the head element `x` of the input stream onto the top of the stack. -/
  | push (x : Fin n) (inp stk out : List (Fin n)) :
      StackStep .U ⟨x :: inp, stk, out⟩ ⟨inp, x :: stk, out⟩
  /-- Pop the top element `x` of the stack and append it to the output stream. -/
  | pop (x : Fin n) (inp stk out : List (Fin n)) :
      StackStep .D ⟨inp, x :: stk, out⟩ ⟨inp, stk, out ++ [x]⟩

/-- Multi-step execution trace of a standard push/pop stack machine along a `List DyckStep`. -/
inductive StackTrace {n : ℕ} : List DyckStep → StackState n → StackState n → Prop
  /-- Empty operation sequence leaves the machine state unchanged. -/
  | nil (s : StackState n) : StackTrace [] s s
  /-- Execute one `StackStep` followed by a remaining `StackTrace`. -/
  | cons {op : DyckStep} {ops : List DyckStep} {s₁ s₂ s₃ : StackState n} :
      StackStep op s₁ s₂ → StackTrace ops s₂ s₃ → StackTrace (op :: ops) s₁ s₃

/-- Concatenate two standard push/pop `StackTrace`s across an intermediate state `s₂`. -/
theorem StackTrace.append {n : ℕ} {ops₁ ops₂ : List DyckStep} {s₁ s₂ s₃ : StackState n}
    (h₁ : StackTrace ops₁ s₁ s₂) (h₂ : StackTrace ops₂ s₂ s₃) :
    StackTrace (ops₁ ++ ops₂) s₁ s₃ := by
  induction h₁ with | nil _ => exact h₂ | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Inversion of `StackTrace` on `[]`. -/
@[simp, grind =] theorem stackTrace_nil_iff {n : ℕ} (s₁ s₂ : StackState n) :
    StackTrace [] s₁ s₂ ↔ s₁ = s₂ := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil s₁⟩
/-- Inversion of `StackTrace` on `op :: ops`. -/
@[simp, grind =] theorem stackTrace_cons_iff {n : ℕ} (op : DyckStep) (ops : List DyckStep)
    (s₁ s₃ : StackState n) :
    StackTrace (op :: ops) s₁ s₃ ↔ ∃ s₂, StackStep op s₁ s₂ ∧ StackTrace ops s₂ s₃ :=
  ⟨fun h ↦ by cases h with | cons hs ht => exact ⟨_, hs, ht⟩, fun ⟨_, hs, ht⟩ ↦ .cons hs ht⟩

/-- Splitting equivalence for `StackTrace` across list concatenation `ops₁ ++ ops₂`. -/
theorem stackTrace_append_iff {n : ℕ} (ops₁ ops₂ : List DyckStep) (s₁ s₃ : StackState n) :
    StackTrace (ops₁ ++ ops₂) s₁ s₃ ↔ ∃ s₂, StackTrace ops₁ s₁ s₂ ∧ StackTrace ops₂ s₂ s₃ := by
  induction ops₁ generalizing s₁ with
  | nil => simp
  | cons op ops ih =>
    simp only [List.cons_append, stackTrace_cons_iff, ih]
    exact ⟨fun ⟨s₂, hs, s₄, h₁, h₂⟩ ↦ ⟨s₄, ⟨s₂, hs, h₁⟩, h₂⟩,
      fun ⟨s₄, ⟨s₂, hs, h₁⟩, h₂⟩ ↦ ⟨s₂, hs, s₄, h₁, h₂⟩⟩

/-- `StackStep` is deterministic for a fixed `DyckStep` and starting state. -/
theorem StackStep.deterministic {n : ℕ} {op : DyckStep} {s s₁ s₂ : StackState n}
    (h₁ : StackStep op s s₁) (h₂ : StackStep op s s₂) : s₁ = s₂ := by cases h₁ <;> cases h₂ <;> rfl
/-- `StackTrace` is deterministic for a fixed `List DyckStep` and starting state. -/
theorem StackTrace.deterministic {n : ℕ} {ops : List DyckStep} {s s₁ s₂ : StackState n}
    (h₁ : StackTrace ops s s₁) (h₂ : StackTrace ops s s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | nil _ => cases h₂; rfl
  | cons hs₁ _ ih => cases h₂ with | cons hs₂ ht₂ => exact ih (hs₁.deterministic hs₂ ▸ ht₂)

/-- A permutation `σ : Equiv.Perm (Fin n)` is stackable if some `List DyckStep` push/pop sequence
transforms `stackInit n` into `⟨[], [], (List.finRange n).map σ⟩`. -/
def IsStackable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ ops : List DyckStep, StackTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩
/-- Definitional unfolding of `IsStackable`. -/
theorem isStackable_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStackable σ =
      ∃ ops : List DyckStep, StackTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩ := rfl
/-- Characterization of `IsStackable` via existence of a `StackTrace` from `stackInit n`. -/
@[simp, grind =] theorem isStackable_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStackable σ ↔
      ∃ ops : List DyckStep, StackTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩ :=
  Iff.rfl

private lemma stackTrace_alternating_aux {n : ℕ} :
    ∀ (inp out : List (Fin n)),
      StackTrace (List.flatten (List.replicate inp.length [DyckStep.U, .D]))
        ⟨inp, [], out⟩ ⟨[], [], out ++ inp⟩
  | [], _ => by simp
  | x :: xs, out => by
    simp only [List.length_cons, List.replicate_succ, List.flatten_cons, List.cons_append,
      List.nil_append]
    refine .cons (.push x xs [] out) (.cons (.pop x xs [] out) ?_)
    simpa only [List.append_assoc, List.singleton_append] using
      stackTrace_alternating_aux xs (out ++ [x])

/-- Alternating `n` push-pop pairs `[DyckStep.U, .D]` transforms `stackInit n` into the output of
the identity permutation `1 : Equiv.Perm (Fin n)`. -/
theorem stackTrace_alternating_one (n : ℕ) :
    StackTrace (List.flatten (List.replicate n [DyckStep.U, .D]))
      (stackInit n) ⟨[], [], (List.finRange n).map (1 : Equiv.Perm (Fin n))⟩ := by
  simpa [stackInit_def] using stackTrace_alternating_aux (List.finRange n) []
/-- The identity permutation `1 : Equiv.Perm (Fin n)` is stackable for every `n : ℕ`. -/
theorem isStackable_one (n : ℕ) : IsStackable (1 : Equiv.Perm (Fin n)) :=
  ⟨_, stackTrace_alternating_one n⟩

private lemma stackTrace_replicate_push {n : ℕ} :
    ∀ (inp stk out : List (Fin n)),
      StackTrace (List.replicate inp.length .U) ⟨inp, stk, out⟩ ⟨[], inp.reverse ++ stk, out⟩
  | [], _, _ => by simp
  | x :: xs, stk, out => by
    simp only [List.length_cons, List.replicate_succ, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact .cons (.push x xs stk out) (stackTrace_replicate_push xs (x :: stk) out)

private lemma stackTrace_replicate_pop {n : ℕ} :
    ∀ (inp stk out : List (Fin n)),
      StackTrace (List.replicate stk.length .D) ⟨inp, stk, out⟩ ⟨inp, [], out ++ stk⟩
  | _, [], _ => by simp
  | inp, x :: xs, out => by
    simp only [List.length_cons, List.replicate_succ]
    refine .cons (.pop x inp xs out) ?_
    simpa only [List.append_assoc, List.singleton_append] using
      stackTrace_replicate_pop inp xs (out ++ [x])

private lemma map_revPerm_finRange (n : ℕ) :
    (List.finRange n).map (Fin.revPerm : Equiv.Perm (Fin n)) = (List.finRange n).reverse := by
  have h := Equiv.Perm.toWord_mul_revPerm (1 : Equiv.Perm (Fin n))
  rwa [one_mul, Equiv.Perm.toWord_def, Equiv.Perm.toWord_def, Equiv.Perm.coe_one, List.map_id] at h

/-- Executing `n` pushes followed by `n` pops transforms `stackInit n` into the output of
`Fin.revPerm : Equiv.Perm (Fin n)`. -/
theorem stackTrace_replicate_revPerm (n : ℕ) :
    StackTrace (List.replicate n DyckStep.U ++ List.replicate n .D)
      (stackInit n) ⟨[], [], (List.finRange n).map (Fin.revPerm : Equiv.Perm (Fin n))⟩ := by
  rw [map_revPerm_finRange, stackInit_def]
  have h₁ := stackTrace_replicate_push (List.finRange n) [] []
  have h₂ := stackTrace_replicate_pop ([] : List (Fin n)) (List.finRange n).reverse []
  simp only [List.length_finRange, List.append_nil, List.length_reverse, List.nil_append] at h₁ h₂
  exact h₁.append h₂
/-- The reversing permutation `Fin.revPerm : Equiv.Perm (Fin n)` is stackable for every `n : ℕ`. -/
theorem isStackable_revPerm (n : ℕ) : IsStackable (Fin.revPerm : Equiv.Perm (Fin n)) :=
  ⟨_, stackTrace_replicate_revPerm n⟩

/-! ### 2. Stack machine with direct transfers and total execution functions -/

/-- Single-step transition relation of a stack machine on `Fin n` with direct input-to-output
transfers, indexed by `Combinatorics.MotzkinStep` (`.up` push, `.level` transfer, `.down` pop). -/
inductive StackTransferStep {n : ℕ} :
    Combinatorics.MotzkinStep → StackState n → StackState n → Prop
  /-- Push the head element `x` of the input stream onto the top of the stack. -/
  | push (x : Fin n) (inp stk out : List (Fin n)) :
      StackTransferStep .up ⟨x :: inp, stk, out⟩ ⟨inp, x :: stk, out⟩
  /-- Transfer the head element `x` of the input stream directly to the output stream. -/
  | transfer (x : Fin n) (inp stk out : List (Fin n)) :
      StackTransferStep .level ⟨x :: inp, stk, out⟩ ⟨inp, stk, out ++ [x]⟩
  /-- Pop the top element `x` of the stack and append it to the output stream. -/
  | pop (x : Fin n) (inp stk out : List (Fin n)) :
      StackTransferStep .down ⟨inp, x :: stk, out⟩ ⟨inp, stk, out ++ [x]⟩

/-- Multi-step execution trace of a stack machine with direct transfers along a
`List Combinatorics.MotzkinStep`. -/
inductive StackTransferTrace {n : ℕ} :
    List Combinatorics.MotzkinStep → StackState n → StackState n → Prop
  /-- Empty operation sequence leaves the machine state unchanged. -/
  | nil (s : StackState n) : StackTransferTrace [] s s
  /-- Execute one `StackTransferStep` followed by a remaining `StackTransferTrace`. -/
  | cons {op : Combinatorics.MotzkinStep} {ops : List Combinatorics.MotzkinStep}
      {s₁ s₂ s₃ : StackState n} :
      StackTransferStep op s₁ s₂ → StackTransferTrace ops s₂ s₃ →
        StackTransferTrace (op :: ops) s₁ s₃

/-- Concatenate two `StackTransferTrace`s across an intermediate state `s₂`. -/
theorem StackTransferTrace.append {n : ℕ} {ops₁ ops₂ : List Combinatorics.MotzkinStep}
    {s₁ s₂ s₃ : StackState n}
    (h₁ : StackTransferTrace ops₁ s₁ s₂) (h₂ : StackTransferTrace ops₂ s₂ s₃) :
    StackTransferTrace (ops₁ ++ ops₂) s₁ s₃ := by
  induction h₁ with | nil _ => exact h₂ | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Inversion of `StackTransferTrace` on `[]`. -/
@[simp, grind =] theorem stackTransferTrace_nil_iff {n : ℕ} (s₁ s₂ : StackState n) :
    StackTransferTrace [] s₁ s₂ ↔ s₁ = s₂ := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil s₁⟩
/-- Inversion of `StackTransferTrace` on `op :: ops`. -/
@[simp, grind =] theorem stackTransferTrace_cons_iff {n : ℕ} (op : Combinatorics.MotzkinStep)
    (ops : List Combinatorics.MotzkinStep) (s₁ s₃ : StackState n) :
    StackTransferTrace (op :: ops) s₁ s₃ ↔
      ∃ s₂, StackTransferStep op s₁ s₂ ∧ StackTransferTrace ops s₂ s₃ :=
  ⟨fun h ↦ by cases h with | cons hs ht => exact ⟨_, hs, ht⟩, fun ⟨_, hs, ht⟩ ↦ .cons hs ht⟩

/-- Splitting equivalence for `StackTransferTrace` across list concatenation `ops₁ ++ ops₂`. -/
theorem stackTransferTrace_append_iff {n : ℕ} (ops₁ ops₂ : List Combinatorics.MotzkinStep)
    (s₁ s₃ : StackState n) :
    StackTransferTrace (ops₁ ++ ops₂) s₁ s₃ ↔
      ∃ s₂, StackTransferTrace ops₁ s₁ s₂ ∧ StackTransferTrace ops₂ s₂ s₃ := by
  induction ops₁ generalizing s₁ with
  | nil => simp
  | cons op ops ih =>
    simp only [List.cons_append, stackTransferTrace_cons_iff, ih]
    exact ⟨fun ⟨s₂, hs, s₄, h₁, h₂⟩ ↦ ⟨s₄, ⟨s₂, hs, h₁⟩, h₂⟩,
      fun ⟨s₄, ⟨s₂, hs, h₁⟩, h₂⟩ ↦ ⟨s₂, hs, s₄, h₁, h₂⟩⟩

/-- `StackTransferStep` is deterministic for a fixed `MotzkinStep` and starting state. -/
theorem StackTransferStep.deterministic {n : ℕ} {op : Combinatorics.MotzkinStep}
    {s s₁ s₂ : StackState n} (h₁ : StackTransferStep op s s₁) (h₂ : StackTransferStep op s s₂) :
    s₁ = s₂ := by cases h₁ <;> cases h₂ <;> rfl
/-- `StackTransferTrace` is deterministic for a fixed `List MotzkinStep` and starting state. -/
theorem StackTransferTrace.deterministic {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s s₁ s₂ : StackState n} (h₁ : StackTransferTrace ops s s₁) (h₂ : StackTransferTrace ops s s₂) :
    s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | nil _ => cases h₂; rfl
  | cons hs₁ _ ih => cases h₂ with | cons hs₂ ht₂ => exact ih (hs₁.deterministic hs₂ ▸ ht₂)

/-- A permutation `σ : Equiv.Perm (Fin n)` is obtainable using a stack with direct transfers if
some `List Combinatorics.MotzkinStep` transforms `stackInit n` into
`⟨[], [], (List.finRange n).map σ⟩`. -/
def IsStackObtainableWithTransfer {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ ops : List Combinatorics.MotzkinStep,
    StackTransferTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩
/-- Definitional unfolding of `IsStackObtainableWithTransfer`. -/
theorem isStackObtainableWithTransfer_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStackObtainableWithTransfer σ =
      ∃ ops : List Combinatorics.MotzkinStep,
        StackTransferTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩ := rfl
/-- Characterization of `IsStackObtainableWithTransfer` via `StackTransferTrace`. -/
@[simp, grind =] theorem isStackObtainableWithTransfer_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStackObtainableWithTransfer σ ↔
      ∃ ops : List Combinatorics.MotzkinStep,
        StackTransferTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩ := Iff.rfl

/-- Total single-step execution of a `DyckStep` on `StackState n`. -/
def stackExecStep {n : ℕ} (op : DyckStep) (s : StackState n) : StackState n :=
  match op with
  | .U => match s.input with | [] => s | x :: inp => ⟨inp, x :: s.stack, s.output⟩
  | .D => match s.stack with | [] => s | x :: stk => ⟨s.input, stk, s.output ++ [x]⟩
/-- `stackExecStep` on `.U` with nonempty input. -/
@[simp, grind =] theorem stackExecStep_U_cons {n : ℕ} (x : Fin n) (inp stk out : List (Fin n)) :
    stackExecStep .U ⟨x :: inp, stk, out⟩ = ⟨inp, x :: stk, out⟩ := rfl
/-- `stackExecStep` on `.D` with nonempty stack. -/
@[simp, grind =] theorem stackExecStep_D_cons {n : ℕ} (x : Fin n) (inp stk out : List (Fin n)) :
    stackExecStep .D ⟨inp, x :: stk, out⟩ = ⟨inp, stk, out ++ [x]⟩ := rfl

/-- Total multi-step execution of a `List DyckStep` from an initial `StackState n`. -/
def stackExec {n : ℕ} : List DyckStep → StackState n → StackState n
  | [], s => s
  | op :: ops, s => stackExec ops (stackExecStep op s)
/-- `stackExec` on `[]` is the identity. -/
@[simp, grind =] theorem stackExec_nil {n : ℕ} (s : StackState n) : stackExec [] s = s := rfl
/-- `stackExec` on `op :: ops` steps once via `stackExecStep` and continues along `ops`. -/
@[simp, grind =] theorem stackExec_cons {n : ℕ} (op : DyckStep) (ops : List DyckStep)
    (s : StackState n) : stackExec (op :: ops) s = stackExec ops (stackExecStep op s) := rfl
/-- `stackExec` across `ops₁ ++ ops₂` composes `stackExec ops₁` and `stackExec ops₂`. -/
theorem stackExec_append {n : ℕ} (ops₁ ops₂ : List DyckStep) (s : StackState n) :
    stackExec (ops₁ ++ ops₂) s = stackExec ops₂ (stackExec ops₁ s) := by
  induction ops₁ generalizing s with | nil => rfl | cons _ _ ih => exact ih _

/-- Total single-step execution of a `Combinatorics.MotzkinStep` on `StackState n`. -/
def stackTransferExecStep {n : ℕ} (op : Combinatorics.MotzkinStep) (s : StackState n) :
    StackState n :=
  match op with
  | .up => match s.input with | [] => s | x :: inp => ⟨inp, x :: s.stack, s.output⟩
  | .level => match s.input with | [] => s | x :: inp => ⟨inp, s.stack, s.output ++ [x]⟩
  | .down => match s.stack with | [] => s | x :: stk => ⟨s.input, stk, s.output ++ [x]⟩
/-- `stackTransferExecStep` on `.up` with nonempty input. -/
@[simp, grind =] theorem stackTransferExecStep_up_cons {n : ℕ} (x : Fin n)
    (inp stk out : List (Fin n)) :
    stackTransferExecStep .up ⟨x :: inp, stk, out⟩ = ⟨inp, x :: stk, out⟩ := rfl
/-- `stackTransferExecStep` on `.level` with nonempty input. -/
@[simp, grind =] theorem stackTransferExecStep_level_cons {n : ℕ} (x : Fin n)
    (inp stk out : List (Fin n)) :
    stackTransferExecStep .level ⟨x :: inp, stk, out⟩ = ⟨inp, stk, out ++ [x]⟩ := rfl
/-- `stackTransferExecStep` on `.down` with nonempty stack. -/
@[simp, grind =] theorem stackTransferExecStep_down_cons {n : ℕ} (x : Fin n)
    (inp stk out : List (Fin n)) :
    stackTransferExecStep .down ⟨inp, x :: stk, out⟩ = ⟨inp, stk, out ++ [x]⟩ := rfl

/-- Total multi-step execution of a `List Combinatorics.MotzkinStep` from an initial `StackState n`.
-/
def stackTransferExec {n : ℕ} : List Combinatorics.MotzkinStep → StackState n → StackState n
  | [], s => s
  | op :: ops, s => stackTransferExec ops (stackTransferExecStep op s)
/-- `stackTransferExec` on `[]` is the identity. -/
@[simp, grind =] theorem stackTransferExec_nil {n : ℕ} (s : StackState n) :
    stackTransferExec [] s = s := rfl
/-- `stackTransferExec` on `op :: ops` steps once via `stackTransferExecStep` and continues. -/
@[simp, grind =] theorem stackTransferExec_cons {n : ℕ} (op : Combinatorics.MotzkinStep)
    (ops : List Combinatorics.MotzkinStep) (s : StackState n) :
    stackTransferExec (op :: ops) s = stackTransferExec ops (stackTransferExecStep op s) := rfl
/-- `stackTransferExec` across `ops₁ ++ ops₂` composes executions. -/
theorem stackTransferExec_append {n : ℕ} (ops₁ ops₂ : List Combinatorics.MotzkinStep)
    (s : StackState n) :
    stackTransferExec (ops₁ ++ ops₂) s = stackTransferExec ops₂ (stackTransferExec ops₁ s) := by
  induction ops₁ generalizing s with | nil => rfl | cons _ _ ih => exact ih _

private def dyckToMotzkin : DyckStep → Combinatorics.MotzkinStep | .U => .up | .D => .down
private lemma stackStep_iff_transfer {n : ℕ} (op : DyckStep) (s₁ s₂ : StackState n) :
    StackStep op s₁ s₂ ↔ StackTransferStep (dyckToMotzkin op) s₁ s₂ := by
  cases op <;> exact ⟨fun h ↦ by cases h; constructor, fun h ↦ by cases h; constructor⟩
private lemma stackTrace_iff_transfer_map {n : ℕ} (ops : List DyckStep) (s₁ s₂ : StackState n) :
    StackTrace ops s₁ s₂ ↔ StackTransferTrace (ops.map dyckToMotzkin) s₁ s₂ := by
  induction ops generalizing s₁ with
  | nil => simp
  | cons _ _ ih => simp [stackStep_iff_transfer, ih]
private lemma stackExec_eq_transfer_map {n : ℕ} (ops : List DyckStep) (s : StackState n) :
    stackExec ops s = stackTransferExec (ops.map dyckToMotzkin) s := by
  induction ops generalizing s with | nil => rfl | cons op _ ih => cases op <;> exact ih _
private lemma count_map_dyckToMotzkin (ops : List DyckStep) :
    (ops.map dyckToMotzkin).count .up = ops.count .U ∧
      (ops.map dyckToMotzkin).count .down = ops.count .D ∧
      (ops.map dyckToMotzkin).count .level = 0 := by
  induction ops with | nil => simp | cons op _ ih => cases op <;> simp [dyckToMotzkin, ih]

/-! ### 3. Deterministic executions of `WeakDyckPath` and `DyckWord` -/

private lemma stackTransferStep_eq_execStep {n : ℕ} {op : Combinatorics.MotzkinStep}
    {s₁ s₂ : StackState n} (h : StackTransferStep op s₁ s₂) :
    stackTransferExecStep op s₁ = s₂ := by cases h <;> rfl
/-- Any valid `StackTransferTrace ops s₁ s₂` agrees with `stackTransferExec ops s₁ = s₂`. -/
theorem StackTransferTrace.stackTransferExec_eq {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : StackState n} (h : StackTransferTrace ops s₁ s₂) :
    stackTransferExec ops s₁ = s₂ := by
  induction h with
  | nil _ => rfl
  | cons hs _ ih => rw [stackTransferExec_cons, stackTransferStep_eq_execStep hs, ih]
/-- Any valid `StackTrace ops s₁ s₂` agrees with total execution `stackExec ops s₁ = s₂`. -/
theorem StackTrace.stackExec_eq {n : ℕ} {ops : List DyckStep} {s₁ s₂ : StackState n}
    (h : StackTrace ops s₁ s₂) : stackExec ops s₁ = s₂ := by
  rw [stackExec_eq_transfer_map]
  exact ((stackTrace_iff_transfer_map ops s₁ s₂).mp h).stackTransferExec_eq

private lemma stackTransferStep_counts_and_perm {n : ℕ} {op : Combinatorics.MotzkinStep}
    {s₁ s₂ : StackState n} (h : StackTransferStep op s₁ s₂) :
    s₂.input.length + [op].count .up + [op].count .level = s₁.input.length ∧
      s₂.stack.length + [op].count .down = s₁.stack.length + [op].count .up ∧
      (s₂.input ++ s₂.stack ++ s₂.output).Perm (s₁.input ++ s₁.stack ++ s₁.output) := by
  cases h with
  | push x inp stk out => refine ⟨by simp, by simp, by simp [List.append_assoc]⟩
  | transfer x inp stk out =>
    exact ⟨by simp, by simp,
      by simpa [List.append_assoc] using List.perm_append_singleton x (inp ++ stk ++ out)⟩
  | pop x inp stk out =>
    refine ⟨by simp, by simp, ?_⟩
    have hp : (stk ++ (out ++ [x])).Perm (x :: (stk ++ out)) := by
      simpa [List.append_assoc] using List.perm_append_singleton x (stk ++ out)
    simpa [List.append_assoc] using hp.append_left inp
private lemma stackTransferTrace_invariants {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : StackState n} (h : StackTransferTrace ops s₁ s₂) :
    s₂.input.length + ops.count .up + ops.count .level = s₁.input.length ∧
      s₂.stack.length + ops.count .down = s₁.stack.length + ops.count .up ∧
      (s₂.input ++ s₂.stack ++ s₂.output).Perm (s₁.input ++ s₁.stack ++ s₁.output) := by
  induction h with
  | nil _ => simp
  | @cons op tail _ _ _ hs _ ih =>
    rcases stackTransferStep_counts_and_perm hs with ⟨hi₁, hst₁, hp₁⟩
    rcases ih with ⟨hi₂, hst₂, hp₂⟩
    simp only [count_motzkinStep_cons, List.count_nil, add_zero] at hi₁ hst₁ ⊢
    exact ⟨by omega, by omega, hp₂.trans hp₁⟩
/-- Every `StackTransferTrace` from `stackInit n` to `⟨[], [], (List.finRange n).map σ⟩` satisfies
`IsWeakDyckSteps n ops`. -/
theorem isWeakDyckSteps_of_stackTransferTrace {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {σ : Equiv.Perm (Fin n)}
    (h : StackTransferTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩) :
    IsWeakDyckSteps n ops := by
  rcases stackTransferTrace_invariants h with ⟨hi, hst, _⟩
  simp only [stackInit_input, stackInit_stack, List.length_finRange, List.length_nil] at hi hst
  rw [isWeakDyckSteps_iff]; refine ⟨by omega, fun t ↦ ?_, by omega⟩
  have hsplit : StackTransferTrace (ops.take t ++ ops.drop t) (stackInit n)
      ⟨[], [], (List.finRange n).map σ⟩ := by rwa [List.take_append_drop]
  rcases (stackTransferTrace_append_iff _ _ _ _).mp hsplit with ⟨smid, hpref, _⟩
  have hp := (stackTransferTrace_invariants hpref).2.1
  simp only [stackInit_stack, List.length_nil, zero_add] at hp; omega
/-- Along any `StackTransferTrace` from `stackInit n`, the stack length after `t` steps equals
`stepHeight ops t`. -/
theorem length_stack_stackTransferExec_take_of_trace {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s_end : StackState n} (h : StackTransferTrace ops (stackInit n) s_end) (t : ℕ) :
    (stackTransferExec (ops.take t) (stackInit n)).stack.length = stepHeight ops t := by
  have hsplit : StackTransferTrace (ops.take t ++ ops.drop t) (stackInit n) s_end := by
    rwa [List.take_append_drop]
  rcases (stackTransferTrace_append_iff _ _ _ _).mp hsplit with ⟨smid, hpref, _⟩
  have hp := (stackTransferTrace_invariants hpref).2.1
  rw [← hpref.stackTransferExec_eq, stackInit_stack, List.length_nil, zero_add] at hp
  rw [stepHeight_def]; omega

private lemma stackTransferTrace_of_valid_motzkin {n : ℕ} :
    ∀ (ops : List Combinatorics.MotzkinStep) (s : StackState n),
      ops.count .up + ops.count .level ≤ s.input.length →
      (∀ t : ℕ, (ops.take t).count .down ≤ s.stack.length + (ops.take t).count .up) →
      StackTransferTrace ops s (stackTransferExec ops s)
  | [], s, _, _ => .nil s
  | .up :: _, ⟨[], _, _⟩, hUL, _ => by simp at hUL
  | .up :: ops, ⟨x :: inp, stk, out⟩, hUL, hdom =>
    .cons (.push x inp stk out) (stackTransferTrace_of_valid_motzkin ops ⟨inp, x :: stk, out⟩
      (by simp at hUL ⊢; omega) fun t ↦ by have ht := hdom (t + 1); simp at ht ⊢; omega)
  | .level :: _, ⟨[], _, _⟩, hUL, _ => by simp at hUL
  | .level :: ops, ⟨x :: inp, stk, out⟩, hUL, hdom =>
    .cons (.transfer x inp stk out) (stackTransferTrace_of_valid_motzkin ops
      ⟨inp, stk, out ++ [x]⟩ (by simp at hUL ⊢; omega)
      fun t ↦ by have ht := hdom (t + 1); simp at ht ⊢; omega)
  | .down :: _, ⟨_, [], _⟩, _, hdom => by have h1 := hdom 1; simp at h1
  | .down :: ops, ⟨inp, x :: stk, out⟩, hUL, hdom =>
    .cons (.pop x inp stk out) (stackTransferTrace_of_valid_motzkin ops ⟨inp, stk, out ++ [x]⟩
      (by simp at hUL ⊢; omega) fun t ↦ by have ht := hdom (t + 1); simp at ht ⊢; omega)

private lemma stackTransferTrace_exec_weakDyck {n : ℕ} (w : WeakDyckPath n) :
    StackTransferTrace w.1 (stackInit n) (stackTransferExec w.1 (stackInit n)) := by
  have hw := (isWeakDyckSteps_iff n w.1).mp w.2
  exact stackTransferTrace_of_valid_motzkin w.1 (stackInit n)
    (by simp [hw.2.2]) (fun t ↦ by simpa using hw.2.1 t)

private lemma stackTransferExec_weakDyck_end_shape {n : ℕ} (w : WeakDyckPath n) :
    (stackTransferExec w.1 (stackInit n)).input = [] ∧
      (stackTransferExec w.1 (stackInit n)).stack = [] ∧
      (stackTransferExec w.1 (stackInit n)).output.Perm (List.finRange n) := by
  rcases stackTransferTrace_invariants (stackTransferTrace_exec_weakDyck w) with ⟨hi, hst, hp⟩
  rcases (isWeakDyckSteps_iff n w.1).mp w.2 with ⟨hbal, _, htot⟩
  simp only [stackInit_input, stackInit_stack, stackInit_output, List.length_finRange,
    List.length_nil, List.append_nil] at hi hst hp
  have hinp := List.eq_nil_of_length_eq_zero (l := (stackTransferExec w.1 (stackInit n)).input)
    (by omega)
  have hstk := List.eq_nil_of_length_eq_zero (l := (stackTransferExec w.1 (stackInit n)).stack)
    (by omega)
  rw [hinp, hstk, List.nil_append, List.nil_append] at hp
  exact ⟨hinp, hstk, hp⟩

/-- Executing a weak Dyck path `w : WeakDyckPath n` from `stackInit n` produces an output list
that is a permutation of `List.finRange n`. -/
theorem output_stackTransferExec_weakDyck_perm {n : ℕ} (w : WeakDyckPath n) :
    (stackTransferExec w.1 (stackInit n)).output.Perm (List.finRange n) :=
  (stackTransferExec_weakDyck_end_shape w).2.2

/-- Deterministic permutation produced on the output stream by executing `w : WeakDyckPath n` on
`stackInit n` with direct input-to-output transfers. -/
def stackPermOfWeakDyck {n : ℕ} (w : WeakDyckPath n) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofWord (stackTransferExec w.1 (stackInit n)).output
    (output_stackTransferExec_weakDyck_perm w)
/-- Definitional unfolding of `stackPermOfWeakDyck`. -/
theorem stackPermOfWeakDyck_def {n : ℕ} (w : WeakDyckPath n) :
    stackPermOfWeakDyck w =
      Equiv.Perm.ofWord (stackTransferExec w.1 (stackInit n)).output
        (output_stackTransferExec_weakDyck_perm w) := rfl

/-- Every `w : WeakDyckPath n` executes deterministically from `stackInit n` to
`⟨[], [], (List.finRange n).map (stackPermOfWeakDyck w)⟩`. -/
theorem stackTransferTrace_stackPermOfWeakDyck {n : ℕ} (w : WeakDyckPath n) :
    StackTransferTrace w.1 (stackInit n)
      ⟨[], [], (List.finRange n).map (stackPermOfWeakDyck w)⟩ := by
  have htr := stackTransferTrace_exec_weakDyck w
  rcases stackTransferExec_weakDyck_end_shape w with ⟨hinp, hstk, _⟩
  have hout : (List.finRange n).map (stackPermOfWeakDyck w) =
      (stackTransferExec w.1 (stackInit n)).output := by
    rw [← Equiv.Perm.toWord_def, stackPermOfWeakDyck_def, Equiv.Perm.toWord_ofWord]
  have heq : stackTransferExec w.1 (stackInit n) =
      ⟨[], [], (List.finRange n).map (stackPermOfWeakDyck w)⟩ := by ext <;> simp [hinp, hstk, hout]
  exact heq ▸ htr

/-- Uniqueness of the output permutation of a `StackTransferTrace` for a fixed `w`. -/
theorem eq_stackPermOfWeakDyck_of_stackTransferTrace {n : ℕ} (w : WeakDyckPath n)
    {σ : Equiv.Perm (Fin n)}
    (h : StackTransferTrace w.1 (stackInit n) ⟨[], [], (List.finRange n).map σ⟩) :
    σ = stackPermOfWeakDyck w :=
  Equiv.Perm.toWord_injective
    (congrArg StackState.output (h.deterministic (stackTransferTrace_stackPermOfWeakDyck w)))
/-- Along `w : WeakDyckPath n`, the stack height after `t` steps equals `w.height t`. -/
theorem length_stack_stackTransferExec_weakDyck {n : ℕ} (w : WeakDyckPath n) (t : ℕ) :
    (stackTransferExec (w.1.take t) (stackInit n)).stack.length = w.height t := by
  rw [WeakDyckPath.height_def]
  exact length_stack_stackTransferExec_take_of_trace (stackTransferTrace_stackPermOfWeakDyck w) t

private lemma isWeakDyckSteps_map_dyckToMotzkin {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    IsWeakDyckSteps n (d.1.toList.map dyckToMotzkin) := by
  have hsemi : d.1.toList.count .U = n := d.2
  have hbal := d.1.count_U_eq_count_D
  rcases count_map_dyckToMotzkin d.1.toList with ⟨hU, hD, hL⟩
  rw [isWeakDyckSteps_iff]; refine ⟨by omega, fun t ↦ ?_, by omega⟩
  rw [← List.map_take]
  rcases count_map_dyckToMotzkin (d.1.toList.take t) with ⟨hUt, hDt, _⟩
  have hdom := d.1.count_D_le_count_U t; omega

/-- Executing a `DyckWord` of semilength `n` from `stackInit n` produces a permutation of
`List.finRange n`. -/
theorem output_stackExec_dyckWord_perm {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    (stackExec d.1.toList (stackInit n)).output.Perm (List.finRange n) := by
  rw [stackExec_eq_transfer_map]
  exact output_stackTransferExec_weakDyck_perm ⟨_, isWeakDyckSteps_map_dyckToMotzkin d⟩
/-- Deterministic permutation produced on the output stream by executing `d` on `stackInit n`. -/
def dyckWordToStackPerm {n : ℕ} (d : { d : DyckWord // d.semilength = n }) : Equiv.Perm (Fin n) :=
  Equiv.Perm.ofWord (stackExec d.1.toList (stackInit n)).output (output_stackExec_dyckWord_perm d)
/-- Definitional unfolding of `dyckWordToStackPerm`. -/
theorem dyckWordToStackPerm_def {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    dyckWordToStackPerm d =
      Equiv.Perm.ofWord (stackExec d.1.toList (stackInit n)).output
        (output_stackExec_dyckWord_perm d) := rfl
/-- Executing `d.1.toList` on `stackInit n` yields a valid `StackTrace` for `dyckWordToStackPerm`.
-/
theorem stackTrace_dyckWordToStackPerm {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    StackTrace d.1.toList (stackInit n)
      ⟨[], [], (List.finRange n).map (dyckWordToStackPerm d)⟩ := by
  let w : WeakDyckPath n := ⟨d.1.toList.map dyckToMotzkin, isWeakDyckSteps_map_dyckToMotzkin d⟩
  have heq : dyckWordToStackPerm d = stackPermOfWeakDyck w := by
    apply Equiv.Perm.toWord_injective
    rw [dyckWordToStackPerm_def, stackPermOfWeakDyck_def, Equiv.Perm.toWord_ofWord,
      Equiv.Perm.toWord_ofWord, stackExec_eq_transfer_map]
  rw [heq, stackTrace_iff_transfer_map]; exact stackTransferTrace_stackPermOfWeakDyck w
/-- Every `DyckWord` of semilength `n` produces a stackable permutation via `dyckWordToStackPerm`.
-/
theorem isStackable_dyckWordToStackPerm {n : ℕ} (d : { d : DyckWord // d.semilength = n }) :
    IsStackable (dyckWordToStackPerm d) := ⟨d.1.toList, stackTrace_dyckWordToStackPerm d⟩
/-- After `t` steps of executing `d`, the stack height equals
`(d.1.toList.take t).count .U - (d.1.toList.take t).count .D`. -/
theorem length_stack_stackExec_take_dyckWord {n : ℕ} (d : { d : DyckWord // d.semilength = n })
    (t : ℕ) :
    (stackExec (d.1.toList.take t) (stackInit n)).stack.length =
      (d.1.toList.take t).count .U - (d.1.toList.take t).count .D := by
  let w : WeakDyckPath n := ⟨d.1.toList.map dyckToMotzkin, isWeakDyckSteps_map_dyckToMotzkin d⟩
  have h1 :=
    length_stack_stackTransferExec_take_of_trace (stackTransferTrace_stackPermOfWeakDyck w) t
  rw [stepHeight_def] at h1
  rcases count_map_dyckToMotzkin (d.1.toList.take t) with ⟨hU, hD, _⟩
  simp only [w, ← List.map_take, hU, hD] at h1; rwa [stackExec_eq_transfer_map]
/-- Every push/pop `StackTrace` from `stackInit n` to `⟨[], [], (List.finRange n).map σ⟩` has `n`
pushes, `n` pops, and prefix `.D`-count bounded by prefix `.U`-count at every step `t`. -/
theorem count_and_prefix_of_stackTrace {n : ℕ} {ops : List DyckStep} {σ : Equiv.Perm (Fin n)}
    (h : StackTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩) :
    ops.count .U = n ∧ ops.count .D = n ∧
      ∀ t : ℕ, (ops.take t).count .D ≤ (ops.take t).count .U := by
  have hw := isWeakDyckSteps_of_stackTransferTrace ((stackTrace_iff_transfer_map _ _ _).mp h)
  rw [isWeakDyckSteps_iff] at hw
  rcases count_map_dyckToMotzkin ops with ⟨hU, hD, hL⟩
  refine ⟨by omega, by omega, fun t ↦ ?_⟩
  have ht := hw.2.1 t; rw [← List.map_take] at ht
  rcases count_map_dyckToMotzkin (ops.take t) with ⟨hUt, hDt, _⟩; omega
/-- Package any valid push/pop `StackTrace` from `stackInit n` to
`⟨[], [], (List.finRange n).map σ⟩` as a `DyckWord` of semilength `n`. -/
def dyckWordOfStackTrace {n : ℕ} {ops : List DyckStep} {σ : Equiv.Perm (Fin n)}
    (h : StackTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩) :
    { d : DyckWord // d.semilength = n } :=
  have hc := count_and_prefix_of_stackTrace h
  ⟨⟨ops, hc.1.trans hc.2.1.symm, hc.2.2⟩, hc.1⟩
/-- The underlying step list of `dyckWordOfStackTrace h` is `ops`. -/
@[simp, grind =] theorem dyckWordOfStackTrace_toList {n : ℕ} {ops : List DyckStep}
    {σ : Equiv.Perm (Fin n)}
    (h : StackTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩) :
    (dyckWordOfStackTrace h).1.toList = ops := rfl
/-- Executing `dyckWordOfStackTrace h` via `dyckWordToStackPerm` recovers `σ`. -/
@[simp] theorem dyckWordToStackPerm_dyckWordOfStackTrace {n : ℕ} {ops : List DyckStep}
    {σ : Equiv.Perm (Fin n)}
    (h : StackTrace ops (stackInit n) ⟨[], [], (List.finRange n).map σ⟩) :
    dyckWordToStackPerm (dyckWordOfStackTrace h) = σ := by
  have htr := stackTrace_dyckWordToStackPerm (dyckWordOfStackTrace h)
  rw [dyckWordOfStackTrace_toList] at htr
  exact Equiv.Perm.toWord_injective (congrArg StackState.output (htr.deterministic h))

/-! ### 4. Peak collapse and invariance under direct transfers -/

/-- Equivalence between `StackTransferTrace ops` and `StackTrace (motzkinStepsExpandLevel ops)`. -/
theorem stackTransferTrace_iff_stackTrace_motzkinStepsExpandLevel {n : ℕ}
    (ops : List Combinatorics.MotzkinStep) (s₁ s₂ : StackState n) :
    StackTransferTrace ops s₁ s₂ ↔ StackTrace (motzkinStepsExpandLevel ops) s₁ s₂ := by
  induction ops generalizing s₁ with
  | nil => simp
  | cons op tail ih =>
    cases op with
    | up =>
      simp only [motzkinStepsExpandLevel_cons_up, stackTransferTrace_cons_iff, stackTrace_cons_iff]
      exact exists_congr fun smid ↦ and_congr
        ⟨fun h ↦ by cases h; constructor, fun h ↦ by cases h; constructor⟩ (ih smid)
    | down =>
      simp only [motzkinStepsExpandLevel_cons_down, stackTransferTrace_cons_iff,
        stackTrace_cons_iff]
      exact exists_congr fun smid ↦ and_congr
        ⟨fun h ↦ by cases h; constructor, fun h ↦ by cases h; constructor⟩ (ih smid)
    | level =>
      simp only [motzkinStepsExpandLevel_cons_level, stackTransferTrace_cons_iff,
        stackTrace_cons_iff]
      refine ⟨fun ⟨_, hs, htr⟩ ↦ ?_, fun ⟨_, hp₁, _, hp₂, htr⟩ ↦ ?_⟩
      · cases hs with
        | transfer x inp stk out =>
          exact ⟨⟨inp, x :: stk, out⟩, .push x inp stk out, ⟨_, .pop x inp stk out, (ih _).mp htr⟩⟩
      · cases hp₁ with
        | push x inp stk out =>
          cases hp₂ with | pop => exact ⟨_, .transfer x inp stk out, (ih _).mpr htr⟩
/-- Collapsing `.U :: .D` peaks via `dyckStepsCollapsePeaks` preserves the transition relation. -/
theorem stackTransferTrace_dyckStepsCollapsePeaks_iff {n : ℕ} (ops : List DyckStep)
    (s₁ s₂ : StackState n) :
    StackTransferTrace (dyckStepsCollapsePeaks ops) s₁ s₂ ↔ StackTrace ops s₁ s₂ := by
  rw [stackTransferTrace_iff_stackTrace_motzkinStepsExpandLevel,
    motzkinStepsExpandLevel_dyckStepsCollapsePeaks]

private lemma motzkinStepsExpandLevel_append_local (a b : List Combinatorics.MotzkinStep) :
    motzkinStepsExpandLevel (a ++ b) =
      motzkinStepsExpandLevel a ++ motzkinStepsExpandLevel b := by
  induction a with | nil => rfl | cons x _ ih => cases x <;> simp [ih]

/-- Replacing `[.up, .down]` by `[.level]` leaves `stackPermOfWeakDyck` unchanged. -/
theorem stackPermOfWeakDyck_replace_peak_level {n : ℕ} {u v : List Combinatorics.MotzkinStep}
    (h : IsWeakDyckSteps n (u ++ [.up, .down] ++ v)) :
    stackPermOfWeakDyck ⟨u ++ [.level] ++ v, isWeakDyckSteps_replace_peak_level h⟩ =
      stackPermOfWeakDyck ⟨u ++ [.up, .down] ++ v, h⟩ := by
  let w₁ : WeakDyckPath n := ⟨u ++ [.level] ++ v, isWeakDyckSteps_replace_peak_level h⟩
  let w₂ : WeakDyckPath n := ⟨u ++ [.up, .down] ++ v, h⟩
  have hexp : motzkinStepsExpandLevel w₁.1 = motzkinStepsExpandLevel w₂.1 := by
    simp [w₁, w₂, motzkinStepsExpandLevel_append_local]
  have htr : StackTransferTrace w₂.1 (stackInit n)
      ⟨[], [], (List.finRange n).map (stackPermOfWeakDyck w₁)⟩ := by
    rw [stackTransferTrace_iff_stackTrace_motzkinStepsExpandLevel, ← hexp,
      ← stackTransferTrace_iff_stackTrace_motzkinStepsExpandLevel]
    exact stackTransferTrace_stackPermOfWeakDyck w₁
  exact eq_stackPermOfWeakDyck_of_stackTransferTrace w₂ htr
/-- Compatibility of `stackPermOfWeakDyck` and `dyckWordToStackPerm` across
`dyckWordEquivPeaklessWeakDyckPath`. -/
@[simp] theorem stackPermOfWeakDyck_dyckWordEquivPeaklessWeakDyckPath {n : ℕ}
    (d : { d : DyckWord // d.semilength = n }) :
    stackPermOfWeakDyck (dyckWordEquivPeaklessWeakDyckPath n d).1 = dyckWordToStackPerm d := by
  symm
  refine eq_stackPermOfWeakDyck_of_stackTransferTrace (dyckWordEquivPeaklessWeakDyckPath n d).1 ?_
  rw [dyckWordEquivPeaklessWeakDyckPath_apply, stackTransferTrace_dyckStepsCollapsePeaks_iff]
  exact stackTrace_dyckWordToStackPerm d
/-- Compatibility of `dyckWordToStackPerm` and `stackPermOfWeakDyck` across
`(dyckWordEquivPeaklessWeakDyckPath n).symm`. -/
@[simp] theorem dyckWordToStackPerm_dyckWordEquivPeaklessWeakDyckPath_symm {n : ℕ}
    (p : PeaklessWeakDyckPath n) :
    dyckWordToStackPerm ((dyckWordEquivPeaklessWeakDyckPath n).symm p) =
      stackPermOfWeakDyck p.1 := by
  have h := stackPermOfWeakDyck_dyckWordEquivPeaklessWeakDyckPath
    ((dyckWordEquivPeaklessWeakDyckPath n).symm p)
  rw [(dyckWordEquivPeaklessWeakDyckPath n).apply_symm_apply] at h; exact h.symm
/-- Allowing direct transfers does not change the class of stack-obtainable permutations. -/
theorem isStackObtainableWithTransfer_iff_isStackable {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStackObtainableWithTransfer σ ↔ IsStackable σ := by
  rw [isStackObtainableWithTransfer_iff, isStackable_iff]
  exact ⟨fun ⟨ops, h⟩ ↦ ⟨motzkinStepsExpandLevel ops,
      (stackTransferTrace_iff_stackTrace_motzkinStepsExpandLevel ops _ _).mp h⟩,
    fun ⟨ops, h⟩ ↦ ⟨dyckStepsCollapsePeaks ops,
      (stackTransferTrace_dyckStepsCollapsePeaks_iff ops _ _).mpr h⟩⟩

/-! ### 5. Knuth's `312`-avoidance theorem, `setPath` inversion, and Catalan equivalences -/

private def StackOrderInv {n : ℕ} (s : StackState n) : Prop :=
  s.input.Pairwise (· < ·) ∧
    s.stack.Pairwise (· > ·) ∧
    (∀ y ∈ s.stack, ∀ z ∈ s.input, y < z) ∧
    (∀ y ∈ s.output, ∀ z ∈ s.input, y < z) ∧
    (∀ (i j : ℕ) (hij : i < j) (hj : j < s.output.length),
      ∀ c ∈ s.stack, ¬ (s.output[j] < c ∧ c < s.output[i]'(Nat.lt_trans hij hj))) ∧
    (∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < s.output.length),
      ¬ (s.output[j]'(Nat.lt_trans hjk hk) < s.output[k] ∧
        s.output[k] < s.output[i]'(Nat.lt_trans hij (Nat.lt_trans hjk hk))))

private lemma output_append_no312 {n : ℕ} {out stk : List (Fin n)} {x : Fin n}
    (hos : ∀ (i j : ℕ) (hij : i < j) (hj : j < out.length),
      ∀ c ∈ stk, ¬ (out[j] < c ∧ c < out[i]'(Nat.lt_trans hij hj)))
    (hoo : ∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < out.length),
      ¬ (out[j]'(Nat.lt_trans hjk hk) < out[k] ∧
        out[k] < out[i]'(Nat.lt_trans hij (Nat.lt_trans hjk hk))))
    (hxc : ∀ c ∈ stk, c < x)
    (hx_last : ∀ (i j : ℕ) (hij : i < j) (hj : j < out.length),
      ¬ (out[j] < x ∧ x < out[i]'(Nat.lt_trans hij hj))) :
    (∀ (i j : ℕ) (hij : i < j) (hj : j < (out ++ [x]).length),
      ∀ c ∈ stk, ¬ ((out ++ [x])[j] < c ∧ c < (out ++ [x])[i]'(Nat.lt_trans hij hj))) ∧
    (∀ (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k < (out ++ [x]).length),
      ¬ ((out ++ [x])[j]'(Nat.lt_trans hjk hk) < (out ++ [x])[k] ∧
        (out ++ [x])[k] < (out ++ [x])[i]'(Nat.lt_trans hij (Nat.lt_trans hjk hk)))) := by
  refine ⟨fun i j hij hj c hc ⟨hjc, hci⟩ ↦ ?_, fun i j k hij hjk hk ⟨hjk_val, hki_val⟩ ↦ ?_⟩
  · simp only [List.length_append, List.length_singleton] at hj
    have hi : i < out.length := by omega
    rw [List.getElem_append_left hi] at hci
    by_cases hjo : j < out.length
    · rw [List.getElem_append_left hjo] at hjc; exact hos i j hij hjo c hc ⟨hjc, hci⟩
    · obtain rfl : j = out.length := by omega
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at hjc
      exact not_lt_of_gt (hxc c hc) hjc
  · simp only [List.length_append, List.length_singleton] at hk
    have hj : j < out.length := by omega
    have hi : i < out.length := by omega
    rw [List.getElem_append_left hj] at hjk_val; rw [List.getElem_append_left hi] at hki_val
    by_cases hko : k < out.length
    · rw [List.getElem_append_left hko] at hjk_val hki_val
      exact hoo i j k hij hjk hko ⟨hjk_val, hki_val⟩
    · obtain rfl : k = out.length := by omega
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_singleton] at hjk_val hki_val
      exact hx_last i j hij hj ⟨hjk_val, hki_val⟩

private lemma stackOrderInv_step {n : ℕ} {op : Combinatorics.MotzkinStep} {s₁ s₂ : StackState n}
    (hstep : StackTransferStep op s₁ s₂) (hinv : StackOrderInv s₁) : StackOrderInv s₂ := by
  rcases hinv with ⟨hinp, hstk, hsi, hoi, hos, hoo⟩
  cases hstep with
  | push x inp stk out =>
    rcases List.pairwise_cons.mp hinp with ⟨hx_inp, hinp'⟩
    refine ⟨hinp', List.pairwise_cons.mpr ⟨fun y hy ↦ hsi y hy x List.mem_cons_self, hstk⟩,
      fun y hy z hz ↦ ?_, fun y hy z hz ↦ hoi y hy z (List.mem_cons_of_mem x hz),
      fun i j hij hj c hc ⟨hjc, hci⟩ ↦ ?_, hoo⟩
    · exact (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hx_inp z hz)
        fun hy' ↦ hsi y hy' z (List.mem_cons_of_mem x hz)
    · have hi : i < out.length := Nat.lt_trans hij hj
      rcases List.mem_cons.mp hc with hcx | hc'
      · subst hcx
        exact absurd hci (not_lt_of_gt (hoi (out[i]'hi) (List.getElem_mem _) c List.mem_cons_self))
      · exact hos i j hij hj c hc' ⟨hjc, hci⟩
  | transfer x inp stk out =>
    rcases List.pairwise_cons.mp hinp with ⟨hx_inp, hinp'⟩
    have hno := output_append_no312 hos hoo (fun c hc ↦ hsi c hc x List.mem_cons_self)
      fun i j hij hj ⟨_, hxi⟩ ↦
        not_lt_of_gt (hoi (out[i]'(Nat.lt_trans hij hj)) (List.getElem_mem _) x List.mem_cons_self)
          hxi
    refine ⟨hinp', hstk, fun y hy z hz ↦ hsi y hy z (List.mem_cons_of_mem x hz),
      fun y hy z hz ↦ (List.mem_append.mp hy).elim
        (fun hy' ↦ hoi y hy' z (List.mem_cons_of_mem x hz))
        fun hy' ↦ List.mem_singleton.mp hy' ▸ hx_inp z hz, hno.1, hno.2⟩
  | pop x inp stk out =>
    rcases List.pairwise_cons.mp hstk with ⟨hx_stk, hstk'⟩
    have hno := output_append_no312
      (fun i j hij hj c hc ↦ hos i j hij hj c (List.mem_cons_of_mem x hc)) hoo hx_stk
      fun i j hij hj ↦ hos i j hij hj x List.mem_cons_self
    refine ⟨hinp, hstk', fun y hy z hz ↦ hsi y (List.mem_cons_of_mem x hy) z hz,
      fun y hy z hz ↦ (List.mem_append.mp hy).elim (fun hy' ↦ hoi y hy' z hz)
        fun hy' ↦ List.mem_singleton.mp hy' ▸ hsi x List.mem_cons_self z hz, hno.1, hno.2⟩

private lemma stackOrderInv_trace {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : StackState n} (htr : StackTransferTrace ops s₁ s₂) (hinv : StackOrderInv s₁) :
    StackOrderInv s₂ := by
  induction htr with | nil _ => exact hinv | cons hs _ ih => exact ih (stackOrderInv_step hs hinv)

/-- Every permutation `stackPermOfWeakDyck w` produced by executing a weak Dyck path `w` on a stack
with direct transfers avoids the pattern `312`. -/
theorem avoidsPattern_perm312_stackPermOfWeakDyck {n : ℕ} (w : WeakDyckPath n) :
    (stackPermOfWeakDyck w).AvoidsPattern PatternPerm.perm312 := by
  have hinv := stackOrderInv_trace (stackTransferTrace_stackPermOfWeakDyck w)
    ⟨List.pairwise_lt_finRange n, List.Pairwise.nil, by simp, by simp, by simp, by simp⟩
  rw [Equiv.Perm.avoidsPattern_perm312_iff]
  intro i j k hij hjk ⟨hjk_val, hki_val⟩
  have hk : k.val < ((List.finRange n).map (stackPermOfWeakDyck w)).length := by simp
  refine hinv.2.2.2.2.2 i.val j.val k.val hij hjk hk ?_
  simpa only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta] using
    And.intro hjk_val hki_val

private lemma stackTransferTrace_prepend_output {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : StackState n} (h : StackTransferTrace ops s₁ s₂) (p : List (Fin n)) :
    StackTransferTrace ops
      ⟨s₁.input, s₁.stack, p ++ s₁.output⟩ ⟨s₂.input, s₂.stack, p ++ s₂.output⟩ := by
  induction h with
  | nil _ => exact .nil _
  | cons hs _ ih =>
    cases hs with
    | push x inp stk out => exact .cons (.push x inp stk (p ++ out)) ih
    | transfer x inp stk out =>
      dsimp only at ih; rw [← List.append_assoc] at ih
      exact .cons (.transfer x inp stk (p ++ out)) ih
    | pop x inp stk out =>
      dsimp only at ih; rw [← List.append_assoc] at ih
      exact .cons (.pop x inp stk (p ++ out)) ih

private lemma stackTransferTrace_reset_output {n : ℕ} {ops : List Combinatorics.MotzkinStep}
    {s₁ s₂ : StackState n} (h : StackTransferTrace ops s₁ s₂) :
    ∃ xs, s₂.output = s₁.output ++ xs ∧
      StackTransferTrace ops ⟨s₁.input, s₁.stack, []⟩ ⟨s₂.input, s₂.stack, xs⟩ := by
  induction h with
  | nil _ => exact ⟨[], by simp, .nil _⟩
  | cons hs _ ih =>
    rcases ih with ⟨xs, hxs, htr₀⟩
    cases hs with
    | push x inp stk out => exact ⟨xs, hxs, .cons (.push x inp stk []) htr₀⟩
    | transfer x inp stk out =>
      exact ⟨x :: xs, by simpa [List.append_assoc] using hxs,
        .cons (.transfer x inp stk []) (by simpa using stackTransferTrace_prepend_output htr₀ [x])⟩
    | pop x inp stk out =>
      exact ⟨x :: xs, by simpa [List.append_assoc] using hxs,
        .cons (.pop x inp stk []) (by simpa using stackTransferTrace_prepend_output htr₀ [x])⟩

private def spanUp : List Combinatorics.MotzkinStep → ℕ × List Combinatorics.MotzkinStep
  | .up :: t => let p := spanUp t; (p.1 + 1, p.2)
  | s => (0, s)

private lemma spanUp_spec (s : List Combinatorics.MotzkinStep) :
    s = List.replicate (spanUp s).1 .up ++ (spanUp s).2 := by
  induction s with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | up => simp only [spanUp, List.replicate_succ, List.cons_append]; exact congrArg _ ih
    | level | down => rfl
private lemma spanUp_snd_ne_up (s : List Combinatorics.MotzkinStep) :
    ∀ t', (spanUp s).2 ≠ .up :: t' := by
  induction s with | nil => simp [spanUp] | cons a _ ih => cases a <;> simp [spanUp, ih]
private lemma isPeaklessSteps_of_append_right {u v : List Combinatorics.MotzkinStep}
    (h : IsPeaklessSteps (u ++ v)) : IsPeaklessSteps v := by
  rw [isPeaklessSteps_iff] at h ⊢
  rintro ⟨a, b, rfl⟩; exact h ⟨u ++ a, b, by simp [List.append_assoc]⟩
private lemma spanUp_snd_ne_down_of_pos {s : List Combinatorics.MotzkinStep}
    (hs : IsPeaklessSteps s) (hpos : 0 < (spanUp s).1) : ∀ t', (spanUp s).2 ≠ .down :: t' := by
  intro t' hr; obtain ⟨m, hm⟩ : ∃ m, (spanUp s).1 = m + 1 := ⟨(spanUp s).1 - 1, by omega⟩
  have hseq := spanUp_spec s; rw [hm, hr, List.replicate_succ', List.append_assoc] at hseq
  exact (isPeaklessSteps_iff s).mp hs
    ⟨List.replicate m .up, t', by simpa [List.append_assoc] using hseq.symm⟩
private lemma drop_finRange_cons {n wm : ℕ} (h : wm < n) :
    (List.finRange n).drop wm = ⟨wm, h⟩ :: (List.finRange n).drop (wm + 1) := by
  have hlen : wm < (List.finRange n).length := by simpa using h
  rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange]; rfl
private lemma stackTransferTrace_replicate_up_drop {n : ℕ} :
    ∀ (m wm : ℕ), wm + m ≤ n → ∀ (stk : List (Fin n)),
      ∃ stk' : List (Fin n),
        StackTransferTrace (List.replicate m .up) ⟨(List.finRange n).drop wm, stk, []⟩
          ⟨(List.finRange n).drop (wm + m), stk', []⟩ ∧ ∀ z ∈ stk', z ∈ stk ∨ z.val < wm + m
  | 0, _, _, stk => ⟨stk, by simp, fun _ hz ↦ Or.inl hz⟩
  | m + 1, wm, hwm, stk => by
    have hlt : wm < n := by omega
    rcases stackTransferTrace_replicate_up_drop m (wm + 1) (by omega) (⟨wm, hlt⟩ :: stk) with
      ⟨stk', htr, hmem⟩
    have heq : (wm + 1) + m = wm + (m + 1) := by omega
    rw [heq] at htr hmem
    have htr' : StackTransferTrace (List.replicate (m + 1) .up)
        ⟨(List.finRange n).drop wm, stk, []⟩ ⟨(List.finRange n).drop (wm + (m + 1)), stk', []⟩ := by
      rw [List.replicate_succ, drop_finRange_cons hlt]; exact .cons (.push ⟨wm, hlt⟩ _ stk []) htr
    refine ⟨stk', htr', fun z hz ↦ (hmem z hz).elim
      (fun hz' ↦ (List.mem_cons.mp hz').elim (fun h ↦ Or.inr (by subst h; dsimp; omega)) Or.inl)
      Or.inr⟩

private lemma setPathStepsAux_eq_of_peakless_trace {n : ℕ} :
    ∀ (s : List Combinatorics.MotzkinStep) (wm : ℕ), wm ≤ n → ∀ (stk xs : List (Fin n)),
      IsPeaklessSteps s → (∀ y ∈ stk, y.val < wm) →
      StackTransferTrace s ⟨(List.finRange n).drop wm, stk, []⟩ ⟨[], [], xs⟩ →
      setPathStepsAux wm xs = s := by
  suffices ∀ (k : ℕ) (s : List Combinatorics.MotzkinStep), s.length = k →
      ∀ (wm : ℕ), wm ≤ n → ∀ (stk xs : List (Fin n)),
        IsPeaklessSteps s → (∀ y ∈ stk, y.val < wm) →
        StackTransferTrace s ⟨(List.finRange n).drop wm, stk, []⟩ ⟨[], [], xs⟩ →
        setPathStepsAux wm xs = s from fun s ↦ this s.length s rfl
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hlen wm hwm stk xs hpeak hstk htr
    have hseq := spanUp_spec s; rcases hsp : spanUp s with ⟨m, r⟩; rw [hsp] at hseq
    cases r with
    | nil =>
      rw [List.append_nil] at hseq
      cases m with
      | zero =>
        rw [List.replicate_zero] at hseq; subst hseq
        have hxs := (StackState.ext_iff.mp ((stackTransferTrace_nil_iff _ _).mp htr)).2.2
        dsimp only at hxs; subst hxs; simp
      | succ m' =>
        rw [hseq] at htr; have hst := (stackTransferTrace_invariants htr).2.1
        have hcd : (List.replicate (m' + 1) Combinatorics.MotzkinStep.up).count .down = 0 := by
          rw [List.count_replicate]; rfl
        have hcu : (List.replicate (m' + 1) Combinatorics.MotzkinStep.up).count .up = m' + 1 := by
          rw [List.count_replicate]; simp
        rw [hcd, hcu] at hst; simp only [List.length_nil] at hst; omega
    | cons a s' =>
      have hr' : (spanUp s).2 = a :: s' := by rw [hsp]
      cases a with
      | up => exact False.elim (spanUp_snd_ne_up s s' hr')
      | down =>
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
          spanUp_snd_ne_down_of_pos hpeak (by rw [hsp]; exact hpos) s' hr'
        rw [hm0, List.replicate_zero, List.nil_append] at hseq; subst hseq
        rcases (stackTransferTrace_cons_iff _ _ _ _).mp htr with ⟨_, hstep, htr'⟩
        cases hstep with
        | pop y _ stk' =>
          rcases stackTransferTrace_reset_output htr' with ⟨xs', hxs', htr''⟩
          simp only [List.nil_append, List.singleton_append] at hxs'; subst hxs'
          have ih' := ih s'.length (by subst hlen; simp) s' rfl wm hwm stk' xs'
            ((isPeaklessSteps_cons_down s').mp hpeak)
            (fun z hz ↦ hstk z (List.mem_cons_of_mem y hz)) htr''
          simp [setPathStepsAux_cons, not_le_of_gt (hstk y List.mem_cons_self), ih']
      | level =>
        have htr_split : StackTransferTrace (List.replicate m .up ++ (.level :: s'))
            ⟨(List.finRange n).drop wm, stk, []⟩ ⟨[], [], xs⟩ := hseq ▸ htr
        have hinv_in := (stackTransferTrace_invariants htr_split).1
        simp only [List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte,
          count_motzkinStep_cons, reduceCtorEq, List.length_nil, List.length_drop,
          List.length_finRange] at hinv_in
        have hwm_lt : wm + m < n := by omega
        rcases (stackTransferTrace_append_iff _ _ _ _).mp htr_split with ⟨smid, hup_tr, hlev_tr⟩
        rcases stackTransferTrace_replicate_up_drop m wm (Nat.le_of_lt hwm_lt) stk with
          ⟨stk', hup_tr', hstk'⟩
        rw [hup_tr.deterministic hup_tr'] at hlev_tr
        rcases (stackTransferTrace_cons_iff _ _ _ _).mp hlev_tr with ⟨_, hstep, htr'⟩
        rw [drop_finRange_cons hwm_lt] at hstep
        cases hstep with
        | transfer =>
          rcases stackTransferTrace_reset_output htr' with ⟨xs', hxs', htr''⟩
          simp only [List.nil_append, List.singleton_append] at hxs'; subst hxs'
          have hpeak' : IsPeaklessSteps s' :=
            (isPeaklessSteps_cons_level s').mp (isPeaklessSteps_of_append_right (hseq ▸ hpeak))
          have ih' := ih s'.length (by rw [← hlen, hseq]; simp; omega) s' rfl (wm + m + 1)
            (by omega) stk' xs' hpeak'
            (fun z hz ↦ (hstk' z hz).elim (fun ho ↦ by have := hstk z ho; omega) (by omega)) htr''
          have hle : wm ≤ (⟨wm + m, hwm_lt⟩ : Fin n).val := by dsimp; omega
          have hsub : (⟨wm + m, hwm_lt⟩ : Fin n).val - wm = m := by dsimp; omega
          simp only [setPathStepsAux_cons, hle, ↓reduceIte, hsub]
          rw [ih', hseq, List.append_assoc, List.singleton_append]

/-- Left-inverse law: the canonical peakless set-size path `setPath` of `stackPermOfWeakDyck p.1`
recovers any peakless weak Dyck path `p : PeaklessWeakDyckPath n`. -/
@[simp] theorem setPath_stackPermOfWeakDyck {n : ℕ} (p : PeaklessWeakDyckPath n) :
    setPath (stackPermOfWeakDyck p.1) = p := by
  refine Subtype.ext (Subtype.ext ?_); rw [setPath_coe_steps, setPathSteps_def]
  have htr := stackTransferTrace_stackPermOfWeakDyck p.1; rw [stackInit_def] at htr
  exact setPathStepsAux_eq_of_peakless_trace p.1.1 0 (Nat.zero_le n) []
    ((List.finRange n).map (stackPermOfWeakDyck p.1))
    ((WeakDyckPath.isPeakless_iff p.1).mp p.2) (by simp) (by simpa using htr)

/-- Right-inverse law: executing the canonical peakless path `(setPath σ).1` on a stack with direct
transfers recovers `σ` whenever `σ` avoids `312`. -/
theorem stackPermOfWeakDyck_setPath_of_avoidsPattern_perm312 {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ.AvoidsPattern PatternPerm.perm312) : stackPermOfWeakDyck (setPath σ).1 = σ := by
  let f : PeaklessWeakDyckPath n → Equiv.Perm.avoidsFinset n PatternPerm.perm312 := fun p ↦
    ⟨stackPermOfWeakDyck p.1,
      Equiv.Perm.mem_avoidsFinset.mpr (avoidsPattern_perm312_stackPermOfWeakDyck p.1)⟩
  have hinj : Function.Injective f := fun p₁ p₂ h ↦ by
    have hval : stackPermOfWeakDyck p₁.1 = stackPermOfWeakDyck p₂.1 := congrArg Subtype.val h
    rw [← setPath_stackPermOfWeakDyck p₁, ← setPath_stackPermOfWeakDyck p₂, hval]
  have hcard : Fintype.card (PeaklessWeakDyckPath n) =
      Fintype.card (Equiv.Perm.avoidsFinset n PatternPerm.perm312) := by
    rw [card_peaklessWeakDyckPath, Fintype.card_coe, Equiv.Perm.card_avoidsFinset_perm312]
  obtain ⟨p, hp⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
    ⟨σ, Equiv.Perm.mem_avoidsFinset.mpr hσ⟩
  have hp' : stackPermOfWeakDyck p.1 = σ := congrArg Subtype.val hp
  have hsp : setPath σ = p := hp' ▸ setPath_stackPermOfWeakDyck p
  rw [hsp, hp']

/-- Any two `312`-avoiding permutations sharing the same left-to-right maximum positions and values
(`SameLmaxData`) are equal. -/
theorem eq_of_avoidsPattern_perm312_of_sameLmaxData {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (hσ : σ.AvoidsPattern PatternPerm.perm312) (hτ : τ.AvoidsPattern PatternPerm.perm312)
    (hlmax : SameLmaxData σ τ) : σ = τ := by
  rw [← stackPermOfWeakDyck_setPath_of_avoidsPattern_perm312 hσ,
    ← stackPermOfWeakDyck_setPath_of_avoidsPattern_perm312 hτ,
    (setPath_eq_iff_sameLmaxData σ τ).mpr hlmax]

/-- A permutation `σ : Equiv.Perm (Fin n)` is stackable if and only if `σ` avoids the pattern `312`.
-/
theorem isStackable_iff_avoidsPattern_perm312 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStackable σ ↔ σ.AvoidsPattern PatternPerm.perm312 := by
  rw [← isStackObtainableWithTransfer_iff_isStackable]
  refine ⟨fun ⟨ops, htr⟩ ↦ ?_, fun hσ ↦ ?_⟩
  · let w : WeakDyckPath n := ⟨ops, isWeakDyckSteps_of_stackTransferTrace htr⟩
    rw [eq_stackPermOfWeakDyck_of_stackTransferTrace w htr]
    exact avoidsPattern_perm312_stackPermOfWeakDyck w
  · rw [← stackPermOfWeakDyck_setPath_of_avoidsPattern_perm312 hσ]
    exact ⟨(setPath σ).1.1, stackTransferTrace_stackPermOfWeakDyck (setPath σ).1⟩

/-- Explicit equivalence between stackable permutations of `Fin n` and peakless weak Dyck paths of
order `n`, given by `σ ↦ setPath σ.1` and `p ↦ stackPermOfWeakDyck p.1`. -/
def stackableEquivPeaklessWeakDyckPath (n : ℕ) :
    { σ : Equiv.Perm (Fin n) // IsStackable σ } ≃ PeaklessWeakDyckPath n where
  toFun σ := setPath σ.1
  invFun p := ⟨stackPermOfWeakDyck p.1,
    (isStackable_iff_avoidsPattern_perm312 _).mpr (avoidsPattern_perm312_stackPermOfWeakDyck p.1)⟩
  left_inv σ := Subtype.ext (stackPermOfWeakDyck_setPath_of_avoidsPattern_perm312
    ((isStackable_iff_avoidsPattern_perm312 σ.1).mp σ.2))
  right_inv p := setPath_stackPermOfWeakDyck p
/-- Forward evaluation of `stackableEquivPeaklessWeakDyckPath` as `setPath`. -/
@[simp, grind =] theorem stackableEquivPeaklessWeakDyckPath_apply {n : ℕ}
    (σ : { σ : Equiv.Perm (Fin n) // IsStackable σ }) :
    stackableEquivPeaklessWeakDyckPath n σ = setPath σ.1 := rfl
/-- Inverse evaluation of `stackableEquivPeaklessWeakDyckPath` as `stackPermOfWeakDyck`. -/
@[simp, grind =] theorem stackableEquivPeaklessWeakDyckPath_symm_apply {n : ℕ}
    (p : PeaklessWeakDyckPath n) :
    ((stackableEquivPeaklessWeakDyckPath n).symm p).1 = stackPermOfWeakDyck p.1 := rfl

/-- Explicit equivalence between stackable permutations of `Fin n` and standard `DyckWord`s of
semilength `n`. -/
def stackableEquivDyckWord (n : ℕ) :
    { σ : Equiv.Perm (Fin n) // IsStackable σ } ≃ { d : DyckWord // d.semilength = n } :=
  (stackableEquivPeaklessWeakDyckPath n).trans (dyckWordEquivPeaklessWeakDyckPath n).symm
/-- Forward evaluation of `stackableEquivDyckWord` via `(dyckWordEquivPeaklessWeakDyckPath n).symm`
on `setPath σ.1`. -/
@[simp, grind =] theorem stackableEquivDyckWord_apply {n : ℕ}
    (σ : { σ : Equiv.Perm (Fin n) // IsStackable σ }) :
    stackableEquivDyckWord n σ = (dyckWordEquivPeaklessWeakDyckPath n).symm (setPath σ.1) := rfl
/-- Inverse evaluation of `stackableEquivDyckWord` agrees with `dyckWordToStackPerm`. -/
@[simp, grind =] theorem stackableEquivDyckWord_symm_apply {n : ℕ}
    (d : { d : DyckWord // d.semilength = n }) :
    ((stackableEquivDyckWord n).symm d).1 = dyckWordToStackPerm d :=
  stackPermOfWeakDyck_dyckWordEquivPeaklessWeakDyckPath d

/-- Computable decidability of `IsStackable` via `312`-avoidance. -/
instance instDecidableIsStackable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (IsStackable σ) :=
  decidable_of_iff (σ.AvoidsPattern PatternPerm.perm312)
    (isStackable_iff_avoidsPattern_perm312 σ).symm
/-- Computable `Fintype` instance on `{ σ : Equiv.Perm (Fin n) // IsStackable σ }`. -/
instance instFintypeStackable (n : ℕ) : Fintype { σ : Equiv.Perm (Fin n) // IsStackable σ } :=
  inferInstance
/-- The number of stackable permutations of `Fin n` equals the `n`-th Catalan number `catalan n`. -/
theorem card_stackable (n : ℕ) :
    Fintype.card { σ : Equiv.Perm (Fin n) // IsStackable σ } = catalan n := by
  rw [Fintype.card_congr (stackableEquivPeaklessWeakDyckPath n), card_peaklessWeakDyckPath]

/-! ### 6. Strict global minimization of operation count and aggregate storage fee -/

private lemma peak_collapse_to_setPath {n : ℕ} (w : WeakDyckPath n) :
    (w.IsPeakless ∧ w = (setPath (stackPermOfWeakDyck w)).1) ∨
      ((setPath (stackPermOfWeakDyck w)).1.1.length < w.1.length ∧
        (setPath (stackPermOfWeakDyck w)).1.storageFee < w.storageFee) := by
  suffices ∀ (L : ℕ) (v : WeakDyckPath n), v.1.length ≤ L →
      (v.IsPeakless ∧ v = (setPath (stackPermOfWeakDyck v)).1) ∨
        ((setPath (stackPermOfWeakDyck v)).1.1.length < v.1.length ∧
          (setPath (stackPermOfWeakDyck v)).1.storageFee < v.storageFee) from
    this w.1.length w (le_refl _)
  intro L; induction L with
  | zero =>
    intro v hv
    have hnil : v.1 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hv)
    have hp : v.IsPeakless := (WeakDyckPath.isPeakless_iff v).mpr (hnil ▸ isPeaklessSteps_nil)
    exact Or.inl ⟨hp, (congrArg Subtype.val (setPath_stackPermOfWeakDyck ⟨v, hp⟩)).symm⟩
  | succ L' ih =>
    intro v hv
    by_cases hp : v.IsPeakless
    · exact Or.inl ⟨hp, (congrArg Subtype.val (setPath_stackPermOfWeakDyck ⟨v, hp⟩)).symm⟩
    · rcases exists_peak_split_of_not_isPeaklessSteps ((WeakDyckPath.isPeakless_iff v).not.mp hp)
        with ⟨a, b, hab⟩
      have hv_steps : IsWeakDyckSteps n (a ++ [.up, .down] ++ b) := hab ▸ v.2
      let v' : WeakDyckPath n := ⟨a ++ [.level] ++ b, isWeakDyckSteps_replace_peak_level hv_steps⟩
      have hperm : stackPermOfWeakDyck v' = stackPermOfWeakDyck v :=
        (stackPermOfWeakDyck_replace_peak_level hv_steps).trans
          (congrArg stackPermOfWeakDyck (Subtype.ext hab.symm))
      have hlen : v'.1.length + 1 = v.1.length := by rw [hab]; simp [v']; omega
      have hfee : v'.storageFee + (stepHeight a a.length + 1) = v.storageFee := by
        rw [WeakDyckPath.storageFee_def, WeakDyckPath.storageFee_def, hab]
        exact stepStorageFee_replace_peak_level hv_steps
      rcases ih v' (by omega) with ⟨_, heq⟩ | ⟨hlt_len, hlt_fee⟩
      · right; rw [← hperm, ← heq]; omega
      · right; rw [← hperm]; omega

/-- Among all weak Dyck paths `w` realizing `σ` on a stack with direct transfers, the canonical
peakless path `(setPath σ).1` minimizes the total number of operations `w.1.length`. -/
theorem length_setPath_le_of_stackPermOfWeakDyck_eq {n : ℕ} {w : WeakDyckPath n}
    {σ : Equiv.Perm (Fin n)} (hw : stackPermOfWeakDyck w = σ) :
    (setPath σ).1.1.length ≤ w.1.length := by
  subst hw
  exact (peak_collapse_to_setPath w).elim (fun ⟨_, h⟩ ↦ by rw [← h]) fun ⟨hlt, _⟩ ↦ Nat.le_of_lt hlt

/-- A weak Dyck path `w` realizing `σ` achieves the minimum operation count `(setPath σ).1.1.length`
if and only if `w = (setPath σ).1`. -/
theorem length_eq_setPath_iff_of_stackPermOfWeakDyck_eq {n : ℕ} {w : WeakDyckPath n}
    {σ : Equiv.Perm (Fin n)} (hw : stackPermOfWeakDyck w = σ) :
    w.1.length = (setPath σ).1.1.length ↔ w = (setPath σ).1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (fun v : WeakDyckPath n ↦ v.1.length) h⟩
  subst hw; exact (peak_collapse_to_setPath w).elim And.right fun ⟨hlt, _⟩ ↦ by omega

/-- Among all weak Dyck paths `w` realizing `σ` on a stack with direct transfers, the canonical
peakless path `(setPath σ).1` minimizes the aggregate storage fee `w.storageFee`. -/
theorem storageFee_setPath_le_of_stackPermOfWeakDyck_eq {n : ℕ} {w : WeakDyckPath n}
    {σ : Equiv.Perm (Fin n)} (hw : stackPermOfWeakDyck w = σ) :
    (setPath σ).1.storageFee ≤ w.storageFee := by
  subst hw
  exact (peak_collapse_to_setPath w).elim (fun ⟨_, h⟩ ↦ by rw [← h]) fun ⟨_, hlt⟩ ↦ Nat.le_of_lt hlt

/-- A weak Dyck path `w` realizing `σ` achieves the minimum aggregate storage fee
`(setPath σ).1.storageFee` if and only if `w = (setPath σ).1`. -/
theorem storageFee_eq_setPath_iff_of_stackPermOfWeakDyck_eq {n : ℕ} {w : WeakDyckPath n}
    {σ : Equiv.Perm (Fin n)} (hw : stackPermOfWeakDyck w = σ) :
    w.storageFee = (setPath σ).1.storageFee ↔ w = (setPath σ).1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg WeakDyckPath.storageFee h⟩
  subst hw; exact (peak_collapse_to_setPath w).elim And.right fun ⟨_, hlt⟩ ↦ by omega

/-! ### 7. Concrete benchmark evaluation on `Fin 7` -/

/-- Verification of the worked `7`-element stack trace with direct transfers
(`[2, 1, 5, 7, 6, 4, 3]` in `1`-indexed notation, i.e. `[1, 0, 4, 6, 5, 3, 2]` in `Fin 7`) along
the `11`-step peakless weak Dyck path
`[.up, .level, .down, .up, .up, .level, .up, .level, .down, .down, .down]`. -/
theorem stackPermOfWeakDyck_example_fin7 :
    let steps : List Combinatorics.MotzkinStep :=
      [.up, .level, .down, .up, .up, .level, .up, .level, .down, .down, .down]
    have hw : IsWeakDyckSteps 7 steps := by decide
    ((List.finRange 7).map (stackPermOfWeakDyck ⟨steps, hw⟩)).map Fin.val =
      [1, 0, 4, 6, 5, 3, 2] := by decide

end Papers.arxiv_1201_6580
