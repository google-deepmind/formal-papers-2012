# Stackable and Queueable Permutations (`arXiv:1201.6580v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter G. Doyle, *"Stackable and queueable permutations"*
(`arXiv:1201.6580v1`, Version 1.0 dated 30 January 2012), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems or open-conjecture
assumptions.

## Formalization Notes

The notes below record one minor phrasing discrepancy encountered while formalizing Peter G. Doyle,
*"Stackable and queueable permutations"* (`arXiv:1201.6580v1`, Version 1.0 dated 30 January 2012,
`knuth.tex`). All primary definitions, characterizations,
enumerations, and bijections in the paper hold without modification.

---

### 1. Section 4, Cycle Lemma Sketch (`knuth.tex`, lines 354–356, `arXiv:1201.6580v1`)

#### Source text

In the parenthetical derivation of the Catalan formula
$C_n = \frac{1}{2n+1}\binom{2n+1}{n+1}$ for Dyck paths of length $2n$ (`knuth.tex`, lines 352–356
of `arXiv:1201.6580v1`), the paper writes:

> *(Pick a sequence consisting of $n+1$ $1$'s and $n$ $-1$'s; take the unique rotation for which
> all partial sums are non-negative; discard the initial $1$; convert to a Dyck path.)*

#### Note

For every integer $n \ge 1$, requiring all partial sums (whether including or excluding the empty
prefix) to be *non-negative* ($\ge 0$) rather than requiring all *nonempty* partial sums to be
*strictly positive* ($> 0$, equivalently $\ge 1$):

1. **Does not pick out a unique cyclic rotation**: for $n = 1$, the sequence $w = (1, 1, -1)$ has
   both the identity rotation $r_1 = 0$ giving $(1, 1, -1)$ (nonempty partial sums $1, 2, 1 \ge 0$)
   and the one-step left rotation $r_2 = 1$ giving $(1, -1, 1)$ (nonempty partial sums
   $1, 0, 1 \ge 0$, empty prefix sum $0 \ge 0$), both starting with $1$.
2. **Does not guarantee a valid Dyck path after discarding the initial $1$**: discarding the
   initial $1$ shifts every subsequent partial sum down by $1$, so a rotation whose prefix sum hits
   $0$ at an intermediate step $1 \le k \le 2n$ produces a tail with prefix sum $-1 < 0$ (below the
   $x$-axis). On $(1, -1, 1)$, discarding the initial $1$ yields $(-1, 1)$, whose first step goes
   to $(1, -1)$.

The standard Raney Cycle Lemma condition intended by the sketch is that all *nonempty* partial sums
($1 \le k \le 2n + 1$) be *strictly positive* ($> 0$). Since the entries are integers, a strictly
positive nonempty partial sum is at least $1$, so subtracting the initial $1$ leaves all prefix
sums of the length-$2n$ tail non-negative ($\ge 0$).

#### Formalized counterexamples and amended statement

In `Papers.arxiv_1201_6580.CycleLemma` (`Papers/arxiv_1201_6580/CycleLemma.lean`):

- **Counterexamples under non-negativity**:
  - `Papers.arxiv_1201_6580.cycleSeq_nonneg_not_unique_one` exhibits $w = [1, 1, -1] \in
    \mathrm{CycleSeq}\ 1$ and distinct rotations $r_1 = 0 \ne 1 = r_2$ in $\mathrm{Fin}\ 3$, both
    satisfying `HasNonnegPartialSums` and `HasNonnegNonemptyPartialSums` with initial entry $1$,
    while the tail $[-1, 1]$ of the $r_2$-rotation has first partial sum $-1 < 0$.
  - `Papers.arxiv_1201_6580.cycleSeq_nonneg_not_unique_of_pos` generalizes this witness to every
    $n > 0$ via $w = 1^{n+1} (-1)^n \in \mathrm{CycleSeq}\ n$ with rotations $r_1 = 0$ and
    $r_2 = 1$ (where the rotated sequence $1^n (-1)^n 1$ has all partial sums $\ge 0$, while its
    tail $1^{n-1} (-1)^n 1$ has $(2n - 1)$-st partial sum $-1 < 0$).
- **Amended Cycle Lemma and Catalan enumeration**:
  - `Papers.arxiv_1201_6580.existsUnique_rotate_hasPosNonemptyPartialSums` proves that every
    $w \in \mathrm{CycleSeq}\ n$ admits a unique rotation $r \in \mathrm{Fin}\ (2n + 1)$ satisfying
    `HasPosNonemptyPartialSums (w.1.rotate r.val)` (attained at the last minimum of the prefix-sum
    profile).
  - `Papers.arxiv_1201_6580.cycleSeqEquivDyckProdFin` packages the resulting bijection
    $\mathrm{CycleSeq}\ n \simeq \{d: \mathrm{DyckWord} \mid d.\mathrm{semilength} = n\} \times
    \mathrm{Fin}\ (2n + 1)$, from which
    `Papers.arxiv_1201_6580.card_dyckWord_mul_two_mul_add_one` derives
    $|\{d : \mathrm{DyckWord} \mid d.\mathrm{semilength} = n\}| \cdot (2n + 1) = \binom{2n+1}{n+1}$.

## Source & Attribution

- **Title**: *Stackable and queueable permutations*
- **Author(s)**: Peter G. Doyle
- **Copyright**: Dedicated to the public domain by the author ("No Copyright: The authors hereby
  waive all copyright and related or neighboring rights to this work, and dedicate it to the public
  domain. This applies worldwide.") and under Creative Commons Public Domain Dedication and
  Certification.
- **Source**: https://arxiv.org/abs/1201.6580 (`arXiv:1201.6580v1`); arXiv math.CO (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification
  (https://creativecommons.org/licenses/publicdomain/, legal code:
  https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see
  https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, operational machine semantics, worked examples, characterizations,
enumerations, cost-minimization arguments, and bijections in Sections 1–5 of `arXiv:1201.6580v1`
are formalized unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_1201_6580`. Section 6 ("Conclusion") is non-mathematical commentary on
pedagogical exercise ratings, and Section 7 ("Problems") poses four open-ended reader questions
with bibliographic pointers and no stated answers or proofs.

One minor phrasing discrepancy in the parenthetical Cycle Lemma sketch of Section 4 (`knuth.tex`,
lines 354–356 of `arXiv:1201.6580v1` — non-negative partial sums vs. strictly positive nonempty
partial sums) is documented with compiling counterexamples and the sharp amended statement in
`## Formalization Notes` and `Papers/arxiv_1201_6580/CycleLemma.lean`.

## Section-to-Module Mapping

| Paper Section (`arXiv:1201.6580v1`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| §1 Warm-up (`DEK` solitaire) & §5 strict / recycled queue variants | `Papers/arxiv_1201_6580/DekSolitaire.lean` | `DekState`, `DekStep`, card & pile invariants, `isDekWinnable_one`, `isDekWinnable_revPerm`, `exists_dekWinnable` (`n = 13`, `n = 10`), `isStrictQueueObtainable_iff_eq_one`, `isRecycledQueueObtainable_all` |
| §2 & §4 Catalan `(2n + 1)` binomial formula and Raney Cycle Lemma | `Papers/arxiv_1201_6580/CycleLemma.lean` | `catalan_mul_two_mul_add_one`, `catalan_eq_choose_div_two_mul_add_one`, `CycleSeq`, `card_cycleSeq`, `cycleSeq_nonneg_not_unique_one`, `cycleSeq_nonneg_not_unique_of_pos`, `existsUnique_rotate_hasPosNonemptyPartialSums`, `cycleSeqEquivDyckProdFin`, `card_dyckWord_mul_two_mul_add_one` |
| §3, §4 & §5 Weak Dyck paths, peak reductions, peakless Catalan bijection & `setPath` | `Papers/arxiv_1201_6580/WeakDyck.lean` | `WeakDyckPath`, `weakDyckPathEquivMotzkinPath`, `stepHeight`, `stepStorageFee`, `stepStorageFee_replace_peak_level`, `stepStorageFee_swap_peak_of_pos_height`, `PeaklessWeakDyckPath`, `dyckWordEquivPeaklessWeakDyckPath`, `card_peaklessWeakDyckPath`, `setPath`, `count_level_setPathSteps`, `SameLmaxData`, `setPath_eq_iff_sameLmaxData` |
| §4 Exercise 2.2.1-5 `[M28]` — Stackable permutations & `312`-avoidance | `Papers/arxiv_1201_6580/Stackable.lean` | `StackStep`, `StackTransferStep`, `isStackable_one`, `isStackable_revPerm`, `isStackObtainableWithTransfer_iff_isStackable`, `isStackable_iff_avoidsPattern_perm312`, `stackableEquivPeaklessWeakDyckPath`, `stackableEquivDyckWord`, `card_stackable`, `length_eq_setPath_iff_of_stackPermOfWeakDyck_eq`, `storageFee_eq_setPath_iff_of_stackPermOfWeakDyck_eq` |
| §5 Exercise 2.2.1-6 `[00]` — Queueable permutations & `321`-avoidance | `Papers/arxiv_1201_6580/Queueable.lean` | `QueueTransferStep`, `IsQueueable`, `strictMonoOn_lmaxSet`, 4-way equivalence (`IsQueueable ↔ IsTwoIncreasingInterleaving ↔ AvoidsPattern perm321 ↔ NonLmaxIncreasing`), `queueableEquivPeaklessWeakDyckPath`, `card_queueable`, `card_avoidsFinset_perm321`, `storageFee_eq_setPath_iff_of_queuePermOfWeakDyck_eq`, `exists_queueWeakDyck_same_length_ne_setPath` |
| Abstract, §3 & §5 Natural bijection, set storage, `stackit`/`queueit`, Simion–Schmidt & Knuth–Richards | `Papers/arxiv_1201_6580/Bijection.lean` | `SetStorageStep`, `isSetObtainable_all`, `stepStorageFee_eq_setPath_iff_of_setStorageTrace`, `stackit`, `queueit`, `stackit_comp_stackit`, `queueit_comp_queueit`, `not_injective_setPath`, `stackableEquivQueueable`, `avoids312EquivAvoids321`, `queueTransferTrace_setPath_stackable`, `stackTransferTrace_setPath_queueable`, `avoids312EquivAvoids321_iff_sameLmaxData`, `stackableEquivQueueable_eq_knuth_richards`, `example_fin7_correspondence` |
| Paper umbrella | `Papers/arxiv_1201_6580.lean` | Re-exports all six submodules of `Papers.arxiv_1201_6580` |
