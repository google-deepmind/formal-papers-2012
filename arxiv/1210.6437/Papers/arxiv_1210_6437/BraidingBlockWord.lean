/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# The Block Permutation and its Standard Reduced Word

§6.1 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`)
defines the braiding $\beta_{\underline{k}, \underline{l}} = T_w \mathbf{1}_{\underline{k}\,
\underline{l}}$ through a reduced word of the permutation $w$ exchanging a block of $m$ letters
with a block of $p$ letters. This file contains the combinatorics of that permutation in the
symmetric group, as the Coxeter group `TauCeti.permCoxeterSystem` of type $A$; nothing here
refers to the categories of the paper.

- `DotUqGlBullet.blockPerm m p`: the block permutation of `Fin (p + m)`, sending $j < p$ to
  $j + m$ and $j \ge p$ to $j - p$.
- `DotUqGlBullet.blockWord m p`: its standard word, as a list of natural numbers, and
  `DotUqGlBullet.blockWordFin m p`, the same word as a list of simple reflections.
- `DotUqGlBullet.wordProd_blockWordFin`: the product of the word is the block permutation.
- `DotUqGlBullet.card_inversions_blockPerm`, `DotUqGlBullet.length_blockPerm`: the block
  permutation has $mp$ inversions, hence Coxeter length $mp$.
- `DotUqGlBullet.isReduced_blockWordFin`: the standard word is reduced.
-/

public section

open TauCeti TauCeti.BraidGroup

namespace Papers.arxiv_1210_6437

/-! ### Words in adjacent transpositions, evaluated on natural numbers -/

/-- The value at `x` of the product $s_{i_1} s_{i_2} \cdots s_{i_r}$ of the adjacent
transpositions $s_i = (i\ i+1)$ of the natural numbers along a word $(i_1, \dots, i_r)$. -/
private def adjSwapWordApply (w : List ℕ) (x : ℕ) : ℕ :=
  w.foldr (fun i y ↦ Equiv.swap i (i + 1) y) x

private theorem adjSwapWordApply_nil (x : ℕ) : adjSwapWordApply [] x = x :=
  rfl

private theorem adjSwapWordApply_cons (i : ℕ) (w : List ℕ) (x : ℕ) :
    adjSwapWordApply (i :: w) x = Equiv.swap i (i + 1) (adjSwapWordApply w x) :=
  rfl

private theorem adjSwapWordApply_append (w w' : List ℕ) (x : ℕ) :
    adjSwapWordApply (w ++ w') x = adjSwapWordApply w (adjSwapWordApply w' x) :=
  List.foldr_append

/-- A product of adjacent transpositions of `Fin n` is computed on the underlying natural
numbers. -/
private theorem val_prod_map_transposition_apply {n : ℕ} (ω : List (Fin (n - 1))) (x : Fin n) :
    ((ω.map transposition).prod x : ℕ) = adjSwapWordApply (ω.map Fin.val) x := by
  induction ω with
  | nil => rfl
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, val_transposition_apply, ih,
      List.map_cons, adjSwapWordApply_cons, Equiv.swap_apply_def]

/-- Shifting every letter of a word by one conjugates its product by the shift: the shifted
word fixes $0$. -/
private theorem adjSwapWordApply_map_succ_zero (w : List ℕ) :
    adjSwapWordApply (w.map (1 + ·)) 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, adjSwapWordApply_cons, ih, Equiv.swap_apply_def]
    have h₁ : ¬ 0 = 1 + i := by omega
    have h₂ : ¬ 0 = 1 + i + 1 := by omega
    simp only [h₁, h₂, ↓reduceIte]

/-- Shifting every letter of a word by one conjugates its product by the shift. -/
private theorem adjSwapWordApply_map_succ (w : List ℕ) (x : ℕ) :
    adjSwapWordApply (w.map (1 + ·)) (1 + x) = 1 + adjSwapWordApply w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, adjSwapWordApply_cons, ih, adjSwapWordApply_cons, Equiv.swap_apply_def,
      Equiv.swap_apply_def]
    split_ifs <;> omega

/-- The product $s_0 s_1 \cdots s_{p-1}$ is the cycle $(0\ 1\ \cdots\ p)$. -/
private theorem adjSwapWordApply_range (p x : ℕ) :
    adjSwapWordApply (List.range p) x = if x < p then x + 1 else if x = p then 0 else x := by
  induction p generalizing x with
  | zero =>
    rw [List.range_zero, adjSwapWordApply_nil]
    split_ifs <;> omega
  | succ p ih =>
    rw [List.range_succ, adjSwapWordApply_append, ih, adjSwapWordApply_cons,
      adjSwapWordApply_nil, Equiv.swap_apply_def]
    split_ifs <;> omega

namespace DotUqGlBullet

/-! ### The block permutation -/

/-- The block permutation of $p + m$ letters: it sends $j < p$ to $j + m$ and $j \ge p$ to
$j - p$. Acting on sequences by $\underline{k} \mapsto \underline{k} \circ w$ it moves the last
$p$ entries in front of the first $m$. -/
def blockPerm (m p : ℕ) : Equiv.Perm (Fin (p + m)) :=
  (finAddFlip (m := p) (n := m)).trans (finCongr (Nat.add_comm m p))

/-- The values of the block permutation. -/
theorem val_blockPerm_apply (m p : ℕ) (x : Fin (p + m)) :
    (blockPerm m p x : ℕ) = if (x : ℕ) < p then x + m else x - p := by
  obtain ⟨x, hx⟩ := x
  rw [blockPerm, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Nat.add_comm m x
  · rw [finAddFlip_apply_mk_right (Nat.le_of_not_lt h)]

/-- The block permutation has $mp$ inversions: the pairs $(x, y)$ with $x < p \le y$. -/
theorem card_inversions_blockPerm (m p : ℕ) :
    (Finset.univ.filter fun x : Fin (p + m) × Fin (p + m) =>
      x.fst < x.snd ∧ blockPerm m p x.snd < blockPerm m p x.fst).card = m * p := by
  have h : (Finset.univ.filter fun x : Fin (p + m) × Fin (p + m) =>
      x.fst < x.snd ∧ blockPerm m p x.snd < blockPerm m p x.fst) =
      (Finset.univ.filter fun x : Fin (p + m) => (x : ℕ) < p) ×ˢ
        (Finset.univ.filter fun x : Fin (p + m) => ¬ (x : ℕ) < p) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Fin.lt_def,
      val_blockPerm_apply]
    split_ifs <;> omega
  rw [h, Finset.card_product, Finset.filter_not,
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Fin.card_filter_val_lt,
    Finset.card_univ, Fintype.card_fin, Nat.min_eq_right (by omega), Nat.add_sub_cancel_left,
    Nat.mul_comm]

/-- The block permutation has Coxeter length $mp$. -/
theorem length_blockPerm (m p : ℕ) :
    (permCoxeterSystem (p + m)).length (blockPerm m p) = m * p :=
  (permCoxeterSystem_length_eq_card_inversion _).trans (card_inversions_blockPerm m p)

/-! ### The standard reduced word -/

/-- The standard reduced word of the permutation $w \in S_{m+p}$ moving a block of $m$ strands
past a block of $p$ strands, in indices counted from zero and with the first letter acting first:
the last strand of the first block moves past the second block by $s_m s_{m+1} \cdots
s_{m+p-1}$, then the strand before it by $s_{m-1} s_m \cdots s_{m+p-2}$, and so on, the first
strand moving last by $s_1 s_2 \cdots s_p$ (in the paper's indices, counted from one). -/
@[expose] def blockWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, p => (blockWord m p).map (1 + ·) ++ List.range p

/-- The word `blockWord m p` has length $mp$, the length of the block permutation. -/
theorem length_blockWord (m p : ℕ) : (blockWord m p).length = m * p := by
  induction m with
  | zero => rw [blockWord, List.length_nil, Nat.zero_mul]
  | succ m ih =>
    rw [blockWord, List.length_append, List.length_map, ih, List.length_range, Nat.succ_mul]

/-- Every letter of `blockWord m p` is an index of a weight of length $m + p$. -/
theorem lt_of_mem_blockWord {m p i : ℕ} (hi : i ∈ blockWord m p) : i + 1 < m + p := by
  induction m generalizing i with
  | zero => simp [blockWord] at hi
  | succ m ih =>
    rw [blockWord, List.mem_append, List.mem_map, List.mem_range] at hi
    obtain ⟨j, hj, rfl⟩ | hi := hi
    · have := ih hj
      omega
    · omega

/-- The product of the adjacent transpositions of the natural numbers along `blockWord m p`
sends $x < p$ to $x + m$, $p \le x < p + m$ to $x - p$, and fixes $x \ge p + m$. -/
private theorem adjSwapWordApply_blockWord (m p x : ℕ) :
    adjSwapWordApply (blockWord m p) x =
      if x < p then x + m else if x < p + m then x - p else x := by
  induction m generalizing x with
  | zero =>
    rw [blockWord, adjSwapWordApply_nil]
    split_ifs <;> omega
  | succ m ih =>
    rw [blockWord, adjSwapWordApply_append, adjSwapWordApply_range]
    obtain hx | rfl | hx := Nat.lt_trichotomy x p
    · rw [show (if x < p then x + 1 else if x = p then 0 else x) = 1 + x by
        simp only [hx, ↓reduceIte, Nat.add_comm], adjSwapWordApply_map_succ, ih]
      simp only [hx, ↓reduceIte]
      omega
    · rw [show (if x < x then x + 1 else if x = x then 0 else x) = 0 by simp,
        adjSwapWordApply_map_succ_zero]
      simp
    · obtain ⟨y, rfl⟩ : ∃ y, x = 1 + y := ⟨x - 1, by omega⟩
      rw [show (if 1 + y < p then 1 + y + 1 else if 1 + y = p then 0 else 1 + y) = 1 + y by
        split_ifs <;> omega, adjSwapWordApply_map_succ, ih]
      split_ifs <;> omega

/-- The word `blockWord m p` as a word in the simple reflections of the Coxeter system
`TauCeti.permCoxeterSystem (p + m)` of type $A_{p + m - 1}$. -/
def blockWordFin (m p : ℕ) : List (Fin (p + m - 1)) :=
  (blockWord m p).pmap (fun i hi ↦ ⟨i, hi⟩) fun _ hi ↦ by
    have := lt_of_mem_blockWord hi
    omega

/-- The letters of `blockWordFin m p` are those of `blockWord m p`. -/
@[simp]
theorem map_val_blockWordFin (m p : ℕ) : (blockWordFin m p).map Fin.val = blockWord m p := by
  rw [blockWordFin, List.map_pmap, List.pmap_eq_map, List.map_id']

/-- The word `blockWordFin m p` has length $mp$. -/
@[simp]
theorem length_blockWordFin (m p : ℕ) : (blockWordFin m p).length = m * p := by
  rw [blockWordFin, List.length_pmap, length_blockWord]

/-- The word `blockWord m p` is a word of the block permutation: the product of the adjacent
transpositions along it is `blockPerm m p`. -/
theorem wordProd_blockWordFin (m p : ℕ) :
    (permCoxeterSystem (p + m)).wordProd (blockWordFin m p) = blockPerm m p := by
  ext x
  rw [permCoxeterSystem_wordProd, val_prod_map_transposition_apply, map_val_blockWordFin,
    adjSwapWordApply_blockWord, val_blockPerm_apply]
  split_ifs <;> omega

/-- The word `blockWord m p` is a reduced word of the block permutation in the symmetric group
$S_{p+m}$: its length $mp$ is the number of inversions of the block permutation. -/
theorem isReduced_blockWordFin (m p : ℕ) :
    (permCoxeterSystem (p + m)).IsReduced (blockWordFin m p) := by
  rw [CoxeterSystem.IsReduced, wordProd_blockWordFin, length_blockPerm, length_blockWordFin]

end DotUqGlBullet

end Papers.arxiv_1210_6437
