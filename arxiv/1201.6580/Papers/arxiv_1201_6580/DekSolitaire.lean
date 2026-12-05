module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Stackable and queueable
   permutations", arXiv:1201.6580, https://arxiv.org/abs/1201.6580v1. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics
public import Mathlib.Logic.Relation

/-!
# Double-Ended Knuth (`DEK`) Solitaire and Strict vs. Recycled Queue Permutations

Formalization under standard Lean axioms of the Double-Ended Knuth (`DEK`) solitaire game and the
two boundary interpretations of queue-obtainable permutations from Peter G. Doyle, *Stackable and
queueable permutations* (`arXiv:1201.6580v1`):

1. **Double-Ended Knuth (`DEK`) solitaire**: configuration space `DekState n` (face-down `deck`,
   face-up board `deque`, and ascending target `pile`), exact move relation `DekStep` with priority
   for moving the next required card to the pile from the deck top or either end of the deque and
   fallback moves from the deck top to either end of the deque when no pile move is available,
   strict termination potential `dekPotential`, card-multiset conservation and pile-prefix order
   invariants, characterization of empty-board reachable states as `dekGoal n`, and explicit
   winnability proofs for both the identity shuffle and the reversing shuffle `Fin.revPerm` (which
   populates and drains the deque for every `n ≥ 2`), including the 13-card and 10-card decks.
2. **Strict FIFO queue without direct input-to-output transfers**: operational semantics
   `StrictQueueStep` and `StrictQueueTrace`, the concatenation invariant
   `s.output ++ s.queue ++ s.input = List.finRange n`, and the characterization
   `isStrictQueueObtainable_iff_eq_one` showing that only the identity permutation can be obtained.
3. **Recycled (rotating) FIFO queue**: operational semantics `RecycledQueueStep` and
   `RecycledQueueTrace` allowing elements at the output (front) end of the queue to be transferred
   back to the input (back) end of the queue, card conservation, embedding of strict-queue traces,
   and `isRecycledQueueObtainable_all` proving that every permutation of `Fin n` can be obtained.

## Main declarations

- `Papers.arxiv_1201_6580.DekState`, `dekInit`, `dekGoal`, `dekNextCard`, `DekCanMoveToPile`,
  `DekStep`, `IsDekWinnable`: state space, move availability predicate, legal transition relation,
  and winnability predicate for Double-Ended Knuth solitaire.
- `Papers.arxiv_1201_6580.dekPotential`, `DekStep.potential_lt`, `DekStep.cards_perm`,
  `dekReachable_cards_perm_finRange`, `DekStep.pile_eq_take_finRange`,
  `dekReachable_pile_eq_take_finRange`, `eq_dekGoal_of_reachable_of_empty`: termination potential,
  card-conservation invariant, pile-order invariant, and winning-state characterization.
- `Papers.arxiv_1201_6580.isDekWinnable_one`, `isDekWinnable_revPerm`, `exists_dekWinnable`,
  `exists_dekWinnable_thirteen`, `exists_dekWinnable_ten`: explicit winning strategies on `Fin n`
  (including `n = 13` and `n = 10`).
- `Papers.arxiv_1201_6580.StrictQueueOp`, `StrictQueueState`, `strictQueueInit`,
  `StrictQueueStep`, `StrictQueueTrace`, `IsStrictQueueObtainable`,
  `isStrictQueueObtainable_iff_eq_one`: strict FIFO queue machine without direct transfers and proof
  that the identity permutation is the unique obtainable permutation.
- `Papers.arxiv_1201_6580.RecycledQueueOp`, `RecycledQueueStep`, `RecycledQueueTrace`,
  `IsRecycledQueueObtainable`, `IsStrictQueueObtainable.isRecycledQueueObtainable`,
  `isRecycledQueueObtainable_all`: FIFO queue machine with front-to-back recycling and proof that
  every permutation of `Fin n` is obtainable.

## Source correspondence

- `knuth.tex` (`arXiv:1201.6580v1`), Section 1 ("Warm-up", lines
  42–69): rules of Double-Ended Knuth (`DEK`) solitaire on an `n`-card one-suit deck (`n = 13`
  hearts and `n = 10` pip cards) and winnability (`DekState`, `DekStep`, `IsDekWinnable`,
  `isDekWinnable_one`, `isDekWinnable_revPerm`, `exists_dekWinnable`,
  `exists_dekWinnable_thirteen`, `exists_dekWinnable_ten`).
- `knuth.tex` (`arXiv:1201.6580v1`), Section 5 ("An exercise rated
  ``00''", lines 414–426): ungenerous strict-queue interpretation of Knuth's Exercise 2.2.1-6 in
  which only the identity permutation is obtainable (`StrictQueueStep`, `IsStrictQueueObtainable`,
  `isStrictQueueObtainable_iff_eq_one`).
- `knuth.tex` (`arXiv:1201.6580v1`), Section 5 ("One more thing",
  lines 579–586): queue-recycling interpretation in which transferring cards from the output end of
  the queue back to the input end obtains every permutation (`RecycledQueueStep`,
  `IsRecycledQueueObtainable`, `isRecycledQueueObtainable_all`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_6580

/-! ### Double-Ended Knuth (`DEK`) solitaire -/

/-- Game configuration for Double-Ended Knuth (`DEK`) solitaire on an `n`-card one-suit deck,
consisting of the face-down `deck` (head = top card), the face-up `deque` spread out on the board
(head = front/left end, last = back/right end), and the face-up target `pile` accumulating cards in
ascending order `0, 1, ..., n - 1`. -/
@[ext]
structure DekState (n : ℕ) where
  /-- Face-down deck of remaining cards, ordered from top (`head?`) to bottom. -/
  deck : List (Fin n)
  /-- Face-up line of cards on the board, ordered from front/left (`head?`) to back/right
  (`getLast?`). -/
  deque : List (Fin n)
  /-- Face-up target pile accumulating cards in ascending order from `0` to `n - 1`. -/
  pile : List (Fin n)
  deriving DecidableEq, Repr

/-- Initial `DEK` configuration for a shuffled `n`-card deck given by `σ : Equiv.Perm (Fin n)`:
the face-down deck has cards `(List.finRange n).map σ` from top to bottom, while the deque and pile
are initially empty. -/
def dekInit {n : ℕ} (σ : Equiv.Perm (Fin n)) : DekState n := ⟨(List.finRange n).map σ, [], []⟩

/-- Unfolding equation for `dekInit`. -/
theorem dekInit_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    dekInit σ = ⟨(List.finRange n).map σ, [], []⟩ := rfl
/-- The initial `DEK` deck equals `(List.finRange n).map σ`. -/
@[simp, grind =] theorem dekInit_deck {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (dekInit σ).deck = (List.finRange n).map σ := rfl
/-- The initial `DEK` deque is empty. -/
@[simp, grind =] theorem dekInit_deque {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (dekInit σ).deque = [] := rfl
/-- The initial `DEK` pile is empty. -/
@[simp, grind =] theorem dekInit_pile {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (dekInit σ).pile = [] := rfl

/-- The initial `DEK` deck coincides with the one-line word `σ.toWord`. -/
theorem dekInit_deck_eq_toWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (dekInit σ).deck = σ.toWord := by rw [dekInit_deck, Equiv.Perm.toWord_def]

/-- Winning target `DEK` configuration on `n` cards: the deck and deque are empty, and the face-up
pile holds `0, 1, ..., n - 1` in ascending order (`List.finRange n`). -/
def dekGoal (n : ℕ) : DekState n := ⟨[], [], List.finRange n⟩

/-- Unfolding equation for `dekGoal`. -/
theorem dekGoal_def (n : ℕ) : dekGoal n = ⟨[], [], List.finRange n⟩ := rfl
/-- The winning `DEK` configuration has an empty deck. -/
@[simp, grind =] theorem dekGoal_deck (n : ℕ) : (dekGoal n).deck = [] := rfl
/-- The winning `DEK` configuration has an empty deque. -/
@[simp, grind =] theorem dekGoal_deque (n : ℕ) : (dekGoal n).deque = [] := rfl
/-- The winning `DEK` configuration has `List.finRange n` as its pile. -/
@[simp, grind =] theorem dekGoal_pile (n : ℕ) : (dekGoal n).pile = List.finRange n := rfl

/-- The next card needed for the face-up `pile` in state `s` (`some ⟨s.pile.length, h⟩` while fewer
than `n` cards have been placed on the pile, and `none` once `s.pile.length ≥ n`). -/
def dekNextCard {n : ℕ} (s : DekState n) : Option (Fin n) :=
  if h : s.pile.length < n then some ⟨s.pile.length, h⟩ else none

/-- Unfolding equation for `dekNextCard`. -/
theorem dekNextCard_def {n : ℕ} (s : DekState n) :
    dekNextCard s = if h : s.pile.length < n then some ⟨s.pile.length, h⟩ else none := rfl

/-- `dekNextCard s` equals `some c` if and only if `s.pile.length = c.val`. -/
@[simp, grind =] theorem dekNextCard_eq_some_iff {n : ℕ} (s : DekState n) (c : Fin n) :
    dekNextCard s = some c ↔ s.pile.length = c.val := by
  rw [dekNextCard_def]
  split_ifs with h
  · simp [Fin.ext_iff]
  · exact ⟨False.elim, fun hlen ↦ h (hlen ▸ c.isLt)⟩

/-- `dekNextCard s` equals `none` if and only if `n ≤ s.pile.length`. -/
@[simp, grind =] theorem dekNextCard_eq_none_iff {n : ℕ} (s : DekState n) :
    dekNextCard s = none ↔ n ≤ s.pile.length := by
  rw [dekNextCard_def]; split_ifs with h <;> simp [Nat.not_lt.mp, h]

/-- At `dekGoal n`, no further card is needed for the pile. -/
@[simp, grind =] theorem dekNextCard_dekGoal (n : ℕ) : dekNextCard (dekGoal n) = none := by simp

/-- Predicate asserting that the next card needed for the pile in `s` is currently available as the
top card of the deck or at either end of the deque. -/
def DekCanMoveToPile {n : ℕ} (s : DekState n) : Prop :=
  ∃ c : Fin n, dekNextCard s = some c ∧
    (s.deck.head? = some c ∨ s.deque.head? = some c ∨ s.deque.getLast? = some c)

/-- Unfolding equation for `DekCanMoveToPile`. -/
theorem dekCanMoveToPile_def {n : ℕ} (s : DekState n) :
    DekCanMoveToPile s =
      (∃ c : Fin n, dekNextCard s = some c ∧
        (s.deck.head? = some c ∨ s.deque.head? = some c ∨ s.deque.getLast? = some c)) := rfl

/-- Characterization of `DekCanMoveToPile s`. -/
@[simp, grind =] theorem dekCanMoveToPile_iff {n : ℕ} (s : DekState n) :
    DekCanMoveToPile s ↔
      ∃ c : Fin n, dekNextCard s = some c ∧
        (s.deck.head? = some c ∨ s.deque.head? = some c ∨ s.deque.getLast? = some c) := Iff.rfl

/-- Computable decidability of `DekCanMoveToPile s`. -/
instance instDecidableDekCanMoveToPile {n : ℕ} (s : DekState n) : Decidable (DekCanMoveToPile s) :=
  match h : dekNextCard s with
  | none => isFalse fun ⟨_, hc, _⟩ ↦ by rw [h] at hc; cases hc
  | some c =>
    if hor : s.deck.head? = some c ∨ s.deque.head? = some c ∨ s.deque.getLast? = some c then
      isTrue ⟨c, h, hor⟩
    else
      isFalse fun ⟨_, hc', hor'⟩ ↦ by rw [h, Option.some.injEq] at hc'; subst hc'; exact hor hor'

/-- Single legal move in Double-Ended Knuth (`DEK`) solitaire: if the next card needed for the pile
is available as the top card of the deck or at either end of the deque, it may be moved up to the
pile; otherwise, the top card of the deck may be moved to either end of the deque. -/
inductive DekStep {n : ℕ} : DekState n → DekState n → Prop
  /-- Move the top card `c` of the deck to the pile when `c` is the next card needed. -/
  | deckToPile {s : DekState n} {c : Fin n} {d : List (Fin n)} :
      s.deck = c :: d → dekNextCard s = some c → DekStep s ⟨d, s.deque, s.pile ++ [c]⟩
  /-- Move the front (left) card `c` of the deque to the pile when `c` is the next card needed. -/
  | dequeFrontToPile {s : DekState n} {c : Fin n} {q : List (Fin n)} :
      s.deque = c :: q → dekNextCard s = some c → DekStep s ⟨s.deck, q, s.pile ++ [c]⟩
  /-- Move the back (right) card `c` of the deque to the pile when `c` is the next card needed. -/
  | dequeBackToPile {s : DekState n} {c : Fin n} {q : List (Fin n)} :
      s.deque = q ++ [c] → dekNextCard s = some c → DekStep s ⟨s.deck, q, s.pile ++ [c]⟩
  /-- When no card can be moved to the pile, move the top card `x` of the deck to the front (left)
  end of the deque. -/
  | deckToDequeFront {s : DekState n} {x : Fin n} {d : List (Fin n)} :
      ¬ DekCanMoveToPile s → s.deck = x :: d → DekStep s ⟨d, x :: s.deque, s.pile⟩
  /-- When no card can be moved to the pile, move the top card `x` of the deck to the back (right)
  end of the deque. -/
  | deckToDequeBack {s : DekState n} {x : Fin n} {d : List (Fin n)} :
      ¬ DekCanMoveToPile s → s.deck = x :: d → DekStep s ⟨d, s.deque ++ [x], s.pile⟩

/-- The winning configuration `dekGoal n` admits no outgoing `DekStep` move. -/
theorem not_dekStep_dekGoal {n : ℕ} (t : DekState n) : ¬ DekStep (dekGoal n) t := by
  intro h; cases h <;> simp at *

/-- Termination potential `2 * s.deck.length + s.deque.length` for `DEK` solitaire, measuring the
weighted number of cards not yet placed on the target pile. -/
def dekPotential {n : ℕ} (s : DekState n) : ℕ := 2 * s.deck.length + s.deque.length

/-- Unfolding equation for `dekPotential`. -/
theorem dekPotential_def {n : ℕ} (s : DekState n) :
    dekPotential s = 2 * s.deck.length + s.deque.length := rfl

/-- Every legal `DekStep` strictly decreases `dekPotential`. -/
theorem DekStep.potential_lt {n : ℕ} {s t : DekState n} (h : DekStep s t) :
    dekPotential t < dekPotential s := by
  cases h with
  | deckToPile hd _ => simp only [dekPotential_def, hd, List.length_cons]; omega
  | dequeFrontToPile hq _ => simp only [dekPotential_def, hq, List.length_cons]; omega
  | dequeBackToPile hq _ =>
    simp only [dekPotential_def, hq, List.length_append, List.length_cons, List.length_nil]; omega
  | deckToDequeFront _ hd => simp only [dekPotential_def, hd, List.length_cons]; omega
  | deckToDequeBack _ hd =>
    simp only [dekPotential_def, hd, List.length_append, List.length_cons, List.length_nil]; omega

private theorem perm_append_singleton_cons {α : Type*} (l : List α) (x : α) :
    (l ++ [x]).Perm (x :: l) := by
  simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := l) (l₂ := [x]))

/-- Every single `DekStep` preserves the multiset of all cards across `deck`, `deque`, and `pile`.
-/
theorem DekStep.cards_perm {n : ℕ} {s t : DekState n} (h : DekStep s t) :
    (t.deck ++ t.deque ++ t.pile).Perm (s.deck ++ s.deque ++ s.pile) := by
  cases h with
  | @deckToPile c d hd _ =>
    rw [hd, ← List.append_assoc, List.cons_append, List.cons_append]
    exact perm_append_singleton_cons (d ++ s.deque ++ s.pile) c
  | @dequeFrontToPile c q hq _ =>
    rw [hq]; simp only [List.append_assoc, List.cons_append]
    exact List.Perm.append_left s.deck
      (by simpa only [← List.append_assoc] using perm_append_singleton_cons (q ++ s.pile) c)
  | dequeBackToPile hq _ =>
    rw [hq]; simp only [List.append_assoc]
    exact List.Perm.append_left s.deck (List.Perm.append_left _ List.perm_append_comm)
  | deckToDequeFront _ hd =>
    rw [hd]; exact List.Perm.append_right s.pile List.perm_middle
  | @deckToDequeBack x d _ hd =>
    rw [hd]; refine List.Perm.append_right s.pile ?_
    simpa only [← List.append_assoc, List.cons_append] using
      perm_append_singleton_cons (d ++ s.deque) x

/-- Multi-step `DEK` play preserves the multiset of all cards across `deck`, `deque`, and `pile`. -/
theorem dekStep_reflTransGen_cards_perm {n : ℕ} {s t : DekState n}
    (h : Relation.ReflTransGen DekStep s t) :
    (t.deck ++ t.deque ++ t.pile).Perm (s.deck ++ s.deque ++ s.pile) := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hstep ih => exact hstep.cards_perm.trans ih

/-- In the initial state `dekInit σ`, the combined cards form a permutation of `List.finRange n`. -/
theorem dekInit_cards_perm_finRange {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((dekInit σ).deck ++ (dekInit σ).deque ++ (dekInit σ).pile).Perm (List.finRange n) := by
  rw [dekInit_deck_eq_toWord, dekInit_deque, dekInit_pile, List.append_nil, List.append_nil]
  exact σ.perm_toWord_finRange

/-- Card conservation for `DEK`: every configuration `s` reachable from `dekInit σ` contains each
card of `Fin n` exactly once across `s.deck ++ s.deque ++ s.pile`. -/
theorem dekReachable_cards_perm_finRange {n : ℕ} (σ : Equiv.Perm (Fin n)) {s : DekState n}
    (h : Relation.ReflTransGen DekStep (dekInit σ) s) :
    (s.deck ++ s.deque ++ s.pile).Perm (List.finRange n) :=
  (dekStep_reflTransGen_cards_perm h).trans (dekInit_cards_perm_finRange σ)

/-- Pile-order invariant under a single `DekStep`: if `s.pile` is the length-`s.pile.length` prefix
of `List.finRange n`, then the same holds for `t.pile`. -/
theorem DekStep.pile_eq_take_finRange {n : ℕ} {s t : DekState n} (h : DekStep s t)
    (hp : s.pile = (List.finRange n).take s.pile.length) :
    t.pile = (List.finRange n).take t.pile.length := by
  have append_next : ∀ {c : Fin n}, dekNextCard s = some c →
      s.pile ++ [c] = (List.finRange n).take (s.pile ++ [c]).length := by
    intro c hc
    have hlen : s.pile.length = c.val := (dekNextCard_eq_some_iff s c).mp hc
    have hlt : s.pile.length < (List.finRange n).length := by
      rw [List.length_finRange, hlen]
      exact c.isLt
    rw [List.length_append, List.length_singleton, List.take_add_one, List.getElem?_eq_getElem hlt,
      Option.toList_some, ← hp]
    congr 2
    exact Fin.ext (by simp [hlen])
  cases h with
  | deckToPile _ hc => exact append_next hc
  | dequeFrontToPile _ hc => exact append_next hc
  | dequeBackToPile _ hc => exact append_next hc
  | deckToDequeFront _ _ => exact hp
  | deckToDequeBack _ _ => exact hp

/-- Multi-step preservation of the pile-prefix invariant along `Relation.ReflTransGen DekStep`. -/
theorem dekStep_reflTransGen_pile_eq_take_finRange {n : ℕ} {s t : DekState n}
    (h : Relation.ReflTransGen DekStep s t)
    (hp : s.pile = (List.finRange n).take s.pile.length) :
    t.pile = (List.finRange n).take t.pile.length := by
  induction h with
  | refl => exact hp
  | tail _ hstep ih => exact hstep.pile_eq_take_finRange ih

/-- Pile-order invariant for `DEK`: in every state `s` reachable from `dekInit σ`, the face-up
`pile` equals `(List.finRange n).take s.pile.length`. -/
theorem dekReachable_pile_eq_take_finRange {n : ℕ} (σ : Equiv.Perm (Fin n)) {s : DekState n}
    (h : Relation.ReflTransGen DekStep (dekInit σ) s) :
    s.pile = (List.finRange n).take s.pile.length :=
  dekStep_reflTransGen_pile_eq_take_finRange h (by simp)

/-- Any state reachable from `dekInit σ` in which both the deck and the deque have been emptied
is necessarily the winning configuration `dekGoal n`. -/
theorem eq_dekGoal_of_reachable_of_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) {s : DekState n}
    (h : Relation.ReflTransGen DekStep (dekInit σ) s) (hdeck : s.deck = [])
    (hdeque : s.deque = []) : s = dekGoal n := by
  have hperm := dekReachable_cards_perm_finRange σ h
  rw [hdeck, hdeque, List.nil_append, List.nil_append] at hperm
  have hlen : s.pile.length = n := hperm.length_eq.trans List.length_finRange
  have hpile : s.pile = List.finRange n := by
    rw [dekReachable_pile_eq_take_finRange σ h, hlen, List.take_of_length_le (by simp)]
  ext <;> simp [hdeck, hdeque, hpile]

/-- A shuffled deck `σ : Equiv.Perm (Fin n)` is winnable in Double-Ended Knuth (`DEK`) solitaire if
the winning configuration `dekGoal n` is reachable from `dekInit σ` by a sequence of legal
`DekStep` moves. -/
def IsDekWinnable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  Relation.ReflTransGen DekStep (dekInit σ) (dekGoal n)

/-- Unfolding equation for `IsDekWinnable`. -/
theorem isDekWinnable_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsDekWinnable σ = Relation.ReflTransGen DekStep (dekInit σ) (dekGoal n) := rfl

/-- Characterization of `IsDekWinnable σ`. -/
@[simp, grind =] theorem isDekWinnable_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsDekWinnable σ ↔ Relation.ReflTransGen DekStep (dekInit σ) (dekGoal n) := Iff.rfl

private theorem dekStep_deckToPile_finRange (n : ℕ) :
    ∀ k ≤ n, Relation.ReflTransGen DekStep
      ⟨List.finRange n, [], []⟩
      ⟨(List.finRange n).drop k, [], (List.finRange n).take k⟩
  | 0, _ => Relation.ReflTransGen.refl
  | k + 1, hk => by
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hk_len : k < (List.finRange n).length := by simpa using hk_lt
    refine (dekStep_deckToPile_finRange n k (Nat.le_of_lt hk_lt)).tail ?_
    have hdrop : (List.finRange n).drop k = ⟨k, hk_lt⟩ :: (List.finRange n).drop (k + 1) := by
      simpa using List.drop_eq_getElem_cons hk_len
    have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk_lt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_len, Option.toList_some,
        List.getElem_finRange]
      exact congrArg ((List.finRange n).take k ++ [·]) (Fin.ext rfl)
    have hnext : dekNextCard ⟨(List.finRange n).drop k, [], (List.finRange n).take k⟩ =
        some ⟨k, hk_lt⟩ := by
      rw [dekNextCard_eq_some_iff]; simp [Nat.le_of_lt hk_lt]
    rw [htake]; exact DekStep.deckToPile hdrop hnext

/-- The identity permutation `1 : Equiv.Perm (Fin n)` is winnable in `DEK` solitaire for every `n`
by moving cards directly from the top of the deck to the pile. -/
theorem isDekWinnable_one (n : ℕ) : IsDekWinnable (1 : Equiv.Perm (Fin n)) := by
  rw [isDekWinnable_iff]
  have h := dekStep_deckToPile_finRange n n (Nat.le_refl n)
  have hdrop : (List.finRange n).drop n = [] := List.drop_of_length_le (by simp)
  have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  rw [hdrop, htake] at h
  simpa [dekInit_def, dekGoal_def] using h

private theorem dekStep_pushAllToFront {m : ℕ} :
    ∀ (u d q : List (Fin (m + 1))),
      (∀ x ∈ u, x ≠ ⟨0, Nat.zero_lt_succ m⟩) →
      (∀ x ∈ q, x ≠ ⟨0, Nat.zero_lt_succ m⟩) →
      Relation.ReflTransGen DekStep ⟨u ++ d, q, []⟩ ⟨d, u.reverse ++ q, []⟩
  | [], d, q, _, _ => by
    simpa only [List.nil_append, List.reverse_nil] using Relation.ReflTransGen.refl
  | x :: u, d, q, hu, hq => by
    have hx0 : x ≠ ⟨0, Nat.zero_lt_succ m⟩ := hu x List.mem_cons_self
    have hnot : ¬ DekCanMoveToPile ⟨(x :: u) ++ d, q, []⟩ := by
      rintro ⟨c, hc, havail⟩
      have hc0 : c = ⟨0, Nat.zero_lt_succ m⟩ := by
        ext; simpa using ((dekNextCard_eq_some_iff _ c).mp hc).symm
      subst hc0
      rcases havail with hhead | hqhead | hqlast
      · simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhead; exact hx0 hhead
      · exact hq _ (List.mem_of_head? hqhead) rfl
      · exact hq _ (List.mem_of_getLast? hqlast) rfl
    have hstep : DekStep ⟨(x :: u) ++ d, q, []⟩ ⟨u ++ d, x :: q, []⟩ :=
      DekStep.deckToDequeFront hnot rfl
    have ih := dekStep_pushAllToFront u d (x :: q)
      (fun y hy ↦ hu y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ by rcases List.mem_cons.mp hy with rfl | hyq; exacts [hx0, hq y hyq])
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      Relation.ReflTransGen.head hstep ih

private theorem dekStep_drainDequeFront (n : ℕ) :
    ∀ k ≤ n, Relation.ReflTransGen DekStep
      ⟨[], (List.finRange n).drop k, (List.finRange n).take k⟩ (dekGoal n)
  | k, hk => by
    by_cases hkn : k = n
    · subst hkn
      have hdrop : (List.finRange k).drop k = [] := List.drop_of_length_le (by simp)
      have htake : (List.finRange k).take k = List.finRange k := List.take_of_length_le (by simp)
      rw [hdrop, htake, dekGoal_def]
    · have hk_lt : k < n := Nat.lt_of_le_of_ne hk hkn
      have hk_len : k < (List.finRange n).length := by simpa using hk_lt
      have hdrop : (List.finRange n).drop k = ⟨k, hk_lt⟩ :: (List.finRange n).drop (k + 1) := by
        simpa using List.drop_eq_getElem_cons hk_len
      have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_len, Option.toList_some,
          List.getElem_finRange]
        exact congrArg ((List.finRange n).take k ++ [·]) (Fin.ext rfl)
      have hnext : dekNextCard ⟨[], (List.finRange n).drop k, (List.finRange n).take k⟩ =
          some ⟨k, hk_lt⟩ := by
        rw [dekNextCard_eq_some_iff]; simp [Nat.le_of_lt hk_lt]
      have hstep : DekStep ⟨[], (List.finRange n).drop k, (List.finRange n).take k⟩
          ⟨[], (List.finRange n).drop (k + 1), (List.finRange n).take (k + 1)⟩ := by
        rw [htake]; exact DekStep.dequeFrontToPile hdrop hnext
      exact Relation.ReflTransGen.head hstep (dekStep_drainDequeFront n (k + 1) hk_lt)
termination_by k => n - k

/-- The reversing permutation `Fin.revPerm : Equiv.Perm (Fin n)` is winnable in `DEK` solitaire for
every `n`: for `n ≥ 2`, the top `n - 1` cards are pushed in reverse onto the front of the deque,
card `0` moves from the deck to the pile, and all `n - 1` cards on the deque are then moved in
ascending order from the front of the deque to the pile. -/
theorem isDekWinnable_revPerm (n : ℕ) : IsDekWinnable (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [isDekWinnable_iff]
  cases n with
  | zero =>
    simpa [dekInit_def, dekGoal_def] using
      (Relation.ReflTransGen.refl : Relation.ReflTransGen DekStep (dekGoal 0) (dekGoal 0))
  | succ m =>
    have hdeck : (dekInit (Fin.revPerm : Equiv.Perm (Fin (m + 1)))).deck =
        (List.finRange (m + 1)).reverse := by
      have hw := Equiv.Perm.toWord_mul_revPerm (1 : Equiv.Perm (Fin (m + 1)))
      rw [one_mul] at hw
      rw [dekInit_deck_eq_toWord, hw, Equiv.Perm.toWord_def]; simp
    let z : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let tail := (List.finRange (m + 1)).drop 1
    have hfin : List.finRange (m + 1) = z :: tail := by
      simpa [z, tail] using
        (List.drop_eq_getElem_cons (l := List.finRange (m + 1)) (i := 0) (by simp))
    have hrev : (List.finRange (m + 1)).reverse = tail.reverse ++ [z] := by
      rw [hfin, List.reverse_cons]
    have htail_ne : ∀ x ∈ tail.reverse, x ≠ z := by
      intro x hx hxz
      rw [List.mem_reverse, hxz] at hx
      have hnd : (List.finRange (m + 1)).Nodup := List.nodup_finRange (m + 1)
      rw [hfin, List.nodup_cons] at hnd
      exact hnd.1 hx
    have hinit : dekInit (Fin.revPerm : Equiv.Perm (Fin (m + 1))) = ⟨tail.reverse ++ [z], [], []⟩ :=
      DekState.ext (hdeck.trans hrev) rfl rfl
    rw [hinit]
    have h1 := dekStep_pushAllToFront tail.reverse [z] [] htail_ne (by simp)
    simp only [List.reverse_reverse, List.append_nil] at h1
    have h2 : DekStep ⟨[z], tail, []⟩ ⟨[], tail, [z]⟩ := DekStep.deckToPile rfl (by simp [z])
    have htake1 : (List.finRange (m + 1)).take 1 = [z] := by
      rw [hfin, List.take_succ_cons, List.take_zero]
    have h3 : Relation.ReflTransGen DekStep ⟨[], tail, [z]⟩ (dekGoal (m + 1)) := by
      rw [← htake1]
      exact dekStep_drainDequeFront (m + 1) 1 (Nat.succ_le_succ (Nat.zero_le m))
    exact (h1.tail h2).trans h3

/-- For every deck size `n`, Double-Ended Knuth (`DEK`) solitaire admits a winnable initial shuffle.
-/
theorem exists_dekWinnable (n : ℕ) : ∃ σ : Equiv.Perm (Fin n), IsDekWinnable σ :=
  ⟨Fin.revPerm, isDekWinnable_revPerm n⟩

/-- Double-Ended Knuth (`DEK`) solitaire on a standard 13-card single-suit deck (`Fin 13`) is
winnable. -/
theorem exists_dekWinnable_thirteen : ∃ σ : Equiv.Perm (Fin 13), IsDekWinnable σ :=
  exists_dekWinnable 13

/-- Double-Ended Knuth (`DEK`) solitaire on a 10-card pip deck (`Fin 10`) is winnable. -/
theorem exists_dekWinnable_ten : ∃ σ : Equiv.Perm (Fin 10), IsDekWinnable σ :=
  exists_dekWinnable 10

/-! ### Strict FIFO queue without direct input-to-output transfer -/

/-- Elementary operations on a strict FIFO queue without direct input-to-output transfers:
`enqueue` moves the next item from the input stream to the back of the queue, and `dequeue` moves
the front item of the queue to the output stream. -/
inductive StrictQueueOp : Type
  /-- Move the head of the input stream to the back of the queue. -/
  | enqueue
  /-- Move the front of the queue to the end of the output stream. -/
  | dequeue
  deriving DecidableEq, Repr

/-- Configuration of a single-queue machine processing `Fin n`, consisting of the remaining `input`
stream, the internal FIFO `queue` (front = `head?`, back = `getLast?`), and the accumulated
`output` stream. -/
@[ext]
structure StrictQueueState (n : ℕ) where
  /-- Remaining unread elements in the input stream, ordered from front to back. -/
  input : List (Fin n)
  /-- Elements currently stored in the FIFO queue, ordered from front (output end) to back (input
  end). -/
  queue : List (Fin n)
  /-- Elements emitted so far to the output stream, ordered from first emitted to last emitted. -/
  output : List (Fin n)
  deriving DecidableEq, Repr

/-- Initial strict-queue configuration on `n` elements: `input = List.finRange n`, with empty
`queue` and `output`. -/
def strictQueueInit (n : ℕ) : StrictQueueState n := ⟨List.finRange n, [], []⟩

/-- Unfolding equation for `strictQueueInit`. -/
theorem strictQueueInit_def (n : ℕ) : strictQueueInit n = ⟨List.finRange n, [], []⟩ := rfl
/-- The initial strict-queue `input` stream is `List.finRange n`. -/
@[simp, grind =] theorem strictQueueInit_input (n : ℕ) :
    (strictQueueInit n).input = List.finRange n := rfl
/-- The initial strict-queue `queue` is empty. -/
@[simp, grind =] theorem strictQueueInit_queue (n : ℕ) : (strictQueueInit n).queue = [] := rfl
/-- The initial strict-queue `output` stream is empty. -/
@[simp, grind =] theorem strictQueueInit_output (n : ℕ) : (strictQueueInit n).output = [] := rfl

/-- Single-step operational semantics for a strict FIFO queue without direct input-to-output
transfer. -/
inductive StrictQueueStep {n : ℕ} :
    StrictQueueOp → StrictQueueState n → StrictQueueState n → Prop
  /-- Transfer the next element `x` from the head of `inp` to the back of `q`. -/
  | enqueue (x : Fin n) (inp q out : List (Fin n)) :
      StrictQueueStep .enqueue ⟨x :: inp, q, out⟩ ⟨inp, q ++ [x], out⟩
  /-- Transfer the front element `x` from the head of `q` to the end of `out`. -/
  | dequeue (x : Fin n) (inp q out : List (Fin n)) :
      StrictQueueStep .dequeue ⟨inp, x :: q, out⟩ ⟨inp, q, out ++ [x]⟩

/-- Multi-step execution trace of a list of `StrictQueueOp` operations. -/
inductive StrictQueueTrace {n : ℕ} :
    List StrictQueueOp → StrictQueueState n → StrictQueueState n → Prop
  /-- The empty operation sequence leaves any state unchanged. -/
  | nil (s : StrictQueueState n) : StrictQueueTrace [] s s
  /-- Execute a single `StrictQueueStep` followed by a remaining trace. -/
  | cons {op : StrictQueueOp} {ops : List StrictQueueOp} {s₁ s₂ s₃ : StrictQueueState n} :
      StrictQueueStep op s₁ s₂ → StrictQueueTrace ops s₂ s₃ →
      StrictQueueTrace (op :: ops) s₁ s₃

/-- Concatenation of valid `StrictQueueTrace` executions. -/
theorem StrictQueueTrace.append {n : ℕ} {ops₁ ops₂ : List StrictQueueOp}
    {s₁ s₂ s₃ : StrictQueueState n}
    (h₁ : StrictQueueTrace ops₁ s₁ s₂) (h₂ : StrictQueueTrace ops₂ s₂ s₃) :
    StrictQueueTrace (ops₁ ++ ops₂) s₁ s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Every `StrictQueueStep` preserves the exact concatenation `s.output ++ s.queue ++ s.input`. -/
theorem StrictQueueStep.output_append_queue_append_input {n : ℕ} {op : StrictQueueOp}
    {s₁ s₂ : StrictQueueState n} (h : StrictQueueStep op s₁ s₂) :
    s₂.output ++ s₂.queue ++ s₂.input = s₁.output ++ s₁.queue ++ s₁.input := by
  cases h <;> simp [List.append_assoc]

/-- Every `StrictQueueTrace` preserves the exact concatenation `s.output ++ s.queue ++ s.input`. -/
theorem StrictQueueTrace.output_append_queue_append_input {n : ℕ} {ops : List StrictQueueOp}
    {s₁ s₂ : StrictQueueState n} (h : StrictQueueTrace ops s₁ s₂) :
    s₂.output ++ s₂.queue ++ s₂.input = s₁.output ++ s₁.queue ++ s₁.input := by
  induction h with
  | nil _ => rfl
  | cons hstep _ ih => exact ih.trans hstep.output_append_queue_append_input

/-- A permutation `σ : Equiv.Perm (Fin n)` is obtainable using a strict FIFO queue (without direct
input-to-output transfers) if some sequence of `enqueue` and `dequeue` operations transforms
`strictQueueInit n` into `⟨[], [], (List.finRange n).map σ⟩`. -/
def IsStrictQueueObtainable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ ops : List StrictQueueOp,
    StrictQueueTrace ops (strictQueueInit n) ⟨[], [], (List.finRange n).map σ⟩

/-- Unfolding equation for `IsStrictQueueObtainable`. -/
theorem isStrictQueueObtainable_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStrictQueueObtainable σ =
      (∃ ops : List StrictQueueOp,
        StrictQueueTrace ops (strictQueueInit n) ⟨[], [], (List.finRange n).map σ⟩) := rfl

/-- Characterization of `IsStrictQueueObtainable σ`. -/
@[simp, grind =] theorem isStrictQueueObtainable_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStrictQueueObtainable σ ↔
      ∃ ops : List StrictQueueOp,
        StrictQueueTrace ops (strictQueueInit n) ⟨[], [], (List.finRange n).map σ⟩ := Iff.rfl

private theorem strictQueueTrace_enqueueAll {n : ℕ} :
    ∀ (inp q out : List (Fin n)),
      StrictQueueTrace (List.replicate inp.length .enqueue) ⟨inp, q, out⟩ ⟨[], q ++ inp, out⟩
  | [], q, out => by
    simpa only [List.length_nil, List.replicate_zero, List.append_nil] using .nil _
  | x :: inp, q, out => by
    simpa only [List.length_cons, List.replicate_succ, List.append_assoc, List.singleton_append]
      using StrictQueueTrace.cons (.enqueue x inp q out)
        (strictQueueTrace_enqueueAll inp (q ++ [x]) out)

private theorem strictQueueTrace_dequeueAll {n : ℕ} :
    ∀ (inp q out : List (Fin n)),
      StrictQueueTrace (List.replicate q.length .dequeue) ⟨inp, q, out⟩ ⟨inp, [], out ++ q⟩
  | inp, [], out => by
    simpa only [List.length_nil, List.replicate_zero, List.append_nil] using .nil _
  | inp, x :: q, out => by
    simpa only [List.length_cons, List.replicate_succ, List.append_assoc, List.singleton_append]
      using StrictQueueTrace.cons (.dequeue x inp q out)
        (strictQueueTrace_dequeueAll inp q (out ++ [x]))

/-- With a strict FIFO queue lacking direct input-to-output transfers, a permutation `σ` of `Fin n`
is obtainable if and only if `σ` is the identity permutation `1`. -/
theorem isStrictQueueObtainable_iff_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsStrictQueueObtainable σ ↔ σ = 1 := by
  refine ⟨fun ⟨ops, htr⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hinv := htr.output_append_queue_append_input
    simp only [strictQueueInit_output, strictQueueInit_queue, strictQueueInit_input,
      List.append_nil, List.nil_append] at hinv
    apply Equiv.Perm.toWord_injective
    rw [Equiv.Perm.toWord_def, Equiv.Perm.toWord_def]
    simpa using hinv
  · subst h
    refine ⟨List.replicate n .enqueue ++ List.replicate n .dequeue, ?_⟩
    have h1 := strictQueueTrace_enqueueAll (List.finRange n) [] []
    have h2 := strictQueueTrace_dequeueAll ([] : List (Fin n)) (List.finRange n) []
    simpa [strictQueueInit_def] using h1.append h2

/-- The identity permutation `1 : Equiv.Perm (Fin n)` is obtainable using a strict FIFO queue. -/
theorem isStrictQueueObtainable_one (n : ℕ) :
    IsStrictQueueObtainable (1 : Equiv.Perm (Fin n)) :=
  (isStrictQueueObtainable_iff_eq_one 1).mpr rfl

/-! ### Recycled (rotating) FIFO queue -/

/-- Elementary operations on a FIFO queue with recycling: in addition to `enqueue` and `dequeue`,
`recycle` transfers the front element at the output end of the queue back to the input (back) end of
the queue. -/
inductive RecycledQueueOp : Type
  /-- Move the head of the input stream to the back of the queue. -/
  | enqueue
  /-- Move the front of the queue to the end of the output stream. -/
  | dequeue
  /-- Transfer the front (output-end) element of the queue back to the back (input-end) of the
  queue. -/
  | recycle
  deriving DecidableEq, Repr

/-- Single-step operational semantics for a FIFO queue with front-to-back recycling. -/
inductive RecycledQueueStep {n : ℕ} :
    RecycledQueueOp → StrictQueueState n → StrictQueueState n → Prop
  /-- Transfer the next element `x` from the head of `inp` to the back of `q`. -/
  | enqueue (x : Fin n) (inp q out : List (Fin n)) :
      RecycledQueueStep .enqueue ⟨x :: inp, q, out⟩ ⟨inp, q ++ [x], out⟩
  /-- Transfer the front element `x` from the head of `q` to the end of `out`. -/
  | dequeue (x : Fin n) (inp q out : List (Fin n)) :
      RecycledQueueStep .dequeue ⟨inp, x :: q, out⟩ ⟨inp, q, out ++ [x]⟩
  /-- Recycle the front element `x` from the output end of `q` back to the input end of `q`. -/
  | recycle (x : Fin n) (inp q out : List (Fin n)) :
      RecycledQueueStep .recycle ⟨inp, x :: q, out⟩ ⟨inp, q ++ [x], out⟩

/-- Multi-step execution trace of a list of `RecycledQueueOp` operations. -/
inductive RecycledQueueTrace {n : ℕ} :
    List RecycledQueueOp → StrictQueueState n → StrictQueueState n → Prop
  /-- The empty operation sequence leaves any state unchanged. -/
  | nil (s : StrictQueueState n) : RecycledQueueTrace [] s s
  /-- Execute a single `RecycledQueueStep` followed by a remaining trace. -/
  | cons {op : RecycledQueueOp} {ops : List RecycledQueueOp} {s₁ s₂ s₃ : StrictQueueState n} :
      RecycledQueueStep op s₁ s₂ → RecycledQueueTrace ops s₂ s₃ →
      RecycledQueueTrace (op :: ops) s₁ s₃

/-- Concatenation of valid `RecycledQueueTrace` executions. -/
theorem RecycledQueueTrace.append {n : ℕ} {ops₁ ops₂ : List RecycledQueueOp}
    {s₁ s₂ s₃ : StrictQueueState n}
    (h₁ : RecycledQueueTrace ops₁ s₁ s₂) (h₂ : RecycledQueueTrace ops₂ s₂ s₃) :
    RecycledQueueTrace (ops₁ ++ ops₂) s₁ s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- Every `RecycledQueueStep` preserves the multiset of elements across `input`, `queue`, and
`output`. -/
theorem RecycledQueueStep.cards_perm {n : ℕ} {op : RecycledQueueOp}
    {s₁ s₂ : StrictQueueState n} (h : RecycledQueueStep op s₁ s₂) :
    (s₂.input ++ s₂.queue ++ s₂.output).Perm (s₁.input ++ s₁.queue ++ s₁.output) := by
  cases h with
  | enqueue x inp q out =>
    refine List.Perm.append_right out ?_
    simpa only [← List.append_assoc, List.cons_append] using
      perm_append_singleton_cons (inp ++ q) x
  | dequeue x inp q out =>
    simp only [List.append_assoc, List.cons_append]
    exact List.Perm.append_left inp
      (by simpa only [← List.append_assoc] using perm_append_singleton_cons (q ++ out) x)
  | recycle x inp q out =>
    simpa only [List.append_assoc, List.cons_append] using
      List.Perm.append_left inp (List.Perm.append_right out (perm_append_singleton_cons q x))

/-- Every `RecycledQueueTrace` preserves the multiset of elements across `input`, `queue`, and
`output`. -/
theorem RecycledQueueTrace.cards_perm {n : ℕ} {ops : List RecycledQueueOp}
    {s₁ s₂ : StrictQueueState n} (h : RecycledQueueTrace ops s₁ s₂) :
    (s₂.input ++ s₂.queue ++ s₂.output).Perm (s₁.input ++ s₁.queue ++ s₁.output) := by
  induction h with
  | nil _ => exact List.Perm.refl _
  | cons hstep _ ih => exact ih.trans hstep.cards_perm

/-- Canonical inclusion of `StrictQueueOp` into `RecycledQueueOp`. -/
def StrictQueueOp.toRecycledQueueOp : StrictQueueOp → RecycledQueueOp
  | .enqueue => .enqueue
  | .dequeue => .dequeue

/-- Every `StrictQueueStep` embeds as a `RecycledQueueStep`. -/
theorem StrictQueueStep.toRecycledQueueStep {n : ℕ} {op : StrictQueueOp}
    {s₁ s₂ : StrictQueueState n} (h : StrictQueueStep op s₁ s₂) :
    RecycledQueueStep op.toRecycledQueueOp s₁ s₂ := by
  cases h with
  | enqueue x inp q out => exact .enqueue x inp q out
  | dequeue x inp q out => exact .dequeue x inp q out

/-- Every `StrictQueueTrace` embeds as a `RecycledQueueTrace`. -/
theorem StrictQueueTrace.toRecycledQueueTrace {n : ℕ} {ops : List StrictQueueOp}
    {s₁ s₂ : StrictQueueState n} (h : StrictQueueTrace ops s₁ s₂) :
    RecycledQueueTrace (ops.map StrictQueueOp.toRecycledQueueOp) s₁ s₂ := by
  induction h with
  | nil s => exact .nil s
  | cons hstep _ ih => exact .cons hstep.toRecycledQueueStep ih

/-- A permutation `σ : Equiv.Perm (Fin n)` is obtainable using a recycled FIFO queue if some
sequence of `enqueue`, `dequeue`, and `recycle` operations transforms `strictQueueInit n` into
`⟨[], [], (List.finRange n).map σ⟩`. -/
def IsRecycledQueueObtainable {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ ops : List RecycledQueueOp,
    RecycledQueueTrace ops (strictQueueInit n) ⟨[], [], (List.finRange n).map σ⟩

/-- Unfolding equation for `IsRecycledQueueObtainable`. -/
theorem isRecycledQueueObtainable_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRecycledQueueObtainable σ =
      (∃ ops : List RecycledQueueOp,
        RecycledQueueTrace ops (strictQueueInit n) ⟨[], [], (List.finRange n).map σ⟩) := rfl

/-- Characterization of `IsRecycledQueueObtainable σ`. -/
@[simp, grind =] theorem isRecycledQueueObtainable_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRecycledQueueObtainable σ ↔
      ∃ ops : List RecycledQueueOp,
        RecycledQueueTrace ops (strictQueueInit n) ⟨[], [], (List.finRange n).map σ⟩ := Iff.rfl

/-- Every permutation obtainable by a strict queue is obtainable by a recycled queue. -/
theorem IsStrictQueueObtainable.isRecycledQueueObtainable {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : IsStrictQueueObtainable σ) : IsRecycledQueueObtainable σ := by
  rcases h with ⟨ops, htr⟩
  exact ⟨ops.map StrictQueueOp.toRecycledQueueOp, htr.toRecycledQueueTrace⟩

private theorem recycledQueueTrace_rotate {n : ℕ} :
    ∀ (q₁ q₂ out : List (Fin n)),
      RecycledQueueTrace (List.replicate q₁.length .recycle) ⟨[], q₁ ++ q₂, out⟩ ⟨[], q₂ ++ q₁, out⟩
  | [], q₂, out => by
    simpa only [List.length_nil, List.replicate_zero, List.nil_append, List.append_nil] using .nil _
  | x :: q₁, q₂, out => by
    have hstep : RecycledQueueStep .recycle ⟨[], x :: (q₁ ++ q₂), out⟩
        ⟨[], q₁ ++ (q₂ ++ [x]), out⟩ := by
      simpa only [List.append_assoc] using RecycledQueueStep.recycle x [] (q₁ ++ q₂) out
    have ih := recycledQueueTrace_rotate q₁ (q₂ ++ [x]) out
    simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.append_assoc,
      List.singleton_append, List.nil_append] using RecycledQueueTrace.cons hstep ih

private theorem recycledQueueTrace_emitPerm {n : ℕ} :
    ∀ (target q out : List (Fin n)), q.Perm target →
      ∃ ops : List RecycledQueueOp, RecycledQueueTrace ops ⟨[], q, out⟩ ⟨[], [], out ++ target⟩
  | [], q, out, hperm => by
    rw [← hperm.symm.nil_eq, List.append_nil]
    exact ⟨[], .nil _⟩
  | x :: target, q, out, hperm => by
    have hx : x ∈ q := hperm.mem_iff.mpr List.mem_cons_self
    rcases List.append_of_mem hx with ⟨q₁, q₂, rfl⟩
    have hrot := recycledQueueTrace_rotate q₁ (x :: q₂) out
    have hdeq : RecycledQueueStep .dequeue ⟨[], (x :: q₂) ++ q₁, out⟩
        ⟨[], q₂ ++ q₁, out ++ [x]⟩ :=
      RecycledQueueStep.dequeue x [] (q₂ ++ q₁) out
    have hperm' : (q₂ ++ q₁).Perm target :=
      ((List.perm_append_comm (l₁ := x :: q₂) (l₂ := q₁)).trans hperm).cons_inv
    rcases recycledQueueTrace_emitPerm target (q₂ ++ q₁) (out ++ [x]) hperm' with ⟨ops, hrest⟩
    refine ⟨List.replicate q₁.length .recycle ++ (.dequeue :: ops), ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using
      hrot.append (RecycledQueueTrace.cons hdeq hrest)

/-- With a FIFO queue that permits recycling elements from the output (front) end back to the input
(back) end, every permutation `σ : Equiv.Perm (Fin n)` is obtainable. -/
theorem isRecycledQueueObtainable_all {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsRecycledQueueObtainable σ := by
  have henq := (strictQueueTrace_enqueueAll (List.finRange n) [] []).toRecycledQueueTrace
  simp only [List.nil_append] at henq
  have hperm : (List.finRange n).Perm ((List.finRange n).map σ) := by
    rw [← Equiv.Perm.toWord_def]
    exact σ.perm_toWord_finRange.symm
  rcases recycledQueueTrace_emitPerm ((List.finRange n).map σ) (List.finRange n) [] hperm with
    ⟨ops, hemit⟩
  exact ⟨(List.replicate n StrictQueueOp.enqueue).map StrictQueueOp.toRecycledQueueOp ++ ops,
    by simpa [strictQueueInit_def] using henq.append hemit⟩

end Papers.arxiv_1201_6580
