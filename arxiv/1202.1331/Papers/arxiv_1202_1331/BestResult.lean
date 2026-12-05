module

public import Papers.arxiv_1202_1331.Basic
public import Papers.arxiv_1202_1331.Exceptions
public import Papers.arxiv_1202_1331.Triangular

import Papers.arxiv_1202_1331.DirectRecurrences
import Papers.arxiv_1202_1331.GoodRecurrences
import Papers.arxiv_1202_1331.HelperRecurrences
import Papers.arxiv_1202_1331.UpperBounds

/-!
# Main Theorem: Exact Mutual Recurrences and Classification of Exceptions

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of `Theorem \ref{bestResult}`
across all `n : ℕ` from Patrick Devlin, *"Integer Subsets with High Volume and Low Perimeter"*,
`arXiv:1202.1331` (`2012-02-06`, unversioned source metadata, Public Domain;
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`,
lines 90–102 and 506–522).

## Main declarations

* `Papers.arxiv_1202_1331.pq_eq_predPQ`: exact identity
  `minPer n = predP n ∧ minComplPer n = predQ n` for all `n : ℕ`.
* `Papers.arxiv_1202_1331.bestResult`: if `n ∉ exceptionSet`, then
  `minPer n = triCeil n + minComplPer (triDeficit n)` and
  `minComplPer n = 1 + triCeil n + minPer (triDeficit n)`.
* `Papers.arxiv_1202_1331.bestResult_gt_149894`: exact mutual recurrences for all `n > 149894`.
* `Papers.arxiv_1202_1331.bestResult_iff`: sharp equivalence showing that `exceptionSet`
  consists precisely of the `177` counterexamples to the mutual recurrence system.
* `Papers.arxiv_1202_1331.table_exceptions_exact`: exactness of all `177` entries
  `(n, P(n), Q(n))` tabulated in Table `\ref{table:exceptions}`.
* `Papers.arxiv_1202_1331.smallest_triCeil_triDeficit`: explicit `⌊√(2n) + 1/2⌋` and
  `round(√(2n))` formulas for `triCeil n` and minimality of `(triCeil n, triDeficit n)` among
  nonnegative integer solutions to `[1 + 2 + ⋯ + k] - r = n`.

## Source correspondence

Anchored strictly to compiled text before `\end{document}` in
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`):

* Section 1 & Section 7, `Theorem \ref{bestResult}` (lines 91–102, 507–522):
  `bestResult`, `bestResult_gt_149894`, `bestResult_iff`, `smallest_triCeil_triDeficit`.
* Appendix, `Table \ref{table:exceptions}` (lines 673–876): `table_exceptions_exact`.

## Formalization Notes

None for the theorem statements formalized here (the table erratum on row `n = 0` is documented
in `Exceptions.lean` and `README.md#formalization-notes`).
-/

namespace Papers.arxiv_1202_1331

public section

/-! ### 1. Kernel Verification Tables for `30 ≤ n` and `triDeficit n ≤ 866` -/

private def triNum (k : ℕ) : ℕ :=
  k * (k + 1) / 2

private def fStart (r : ℕ) : ℕ :=
  max (r + 1) (fastTriCeil (30 + r))

private def fThresh (r : ℕ) : ℕ :=
  max (fStart r)
    (max (predQ r + 2)
      (max (triNum (predP r - 2) - r) (triNum (predQ r - 3) - r)))

private def activeChunk1 : List (ℕ × ℕ × ℕ) :=
  [(11, 12, 17), (13, 14, 15), (16, 17, 29), (17, 18, 28), (23, 24, 32), (24, 25, 42), (29, 30,
  49), (31, 32, 35), (32, 33, 46), (37, 38, 68), (38, 39, 67), (41, 42, 50), (46, 47, 59), (47,
  48, 73)]
private def activeChunk2 : List (ℕ × ℕ × ℕ) :=
  [(48, 49, 72), (51, 52, 54), (57, 58, 63), (58, 59, 78), (59, 60, 77), (67, 68, 143), (70, 71,
  83), (71, 72, 82), (79, 80, 111)]
private def activeChunk3 : List (ℕ × ℕ × ℕ) :=
  [(80, 81, 151), (83, 84, 88), (84, 85, 87), (92, 93, 118), (93, 94, 117), (94, 95, 159)]
private def activeChunk4 : List (ℕ × ℕ × ℕ) :=
  [(107, 108, 146), (108, 109, 123), (109, 110, 167), (123, 124, 153), (124, 125, 129), (125,
  126, 151)]
private def activeChunk5 : List (ℕ × ℕ × ℕ) :=
  [(137, 138, 241), (140, 141, 160), (142, 143, 183)]
private def activeChunk6 : List (ℕ × ℕ × ℕ) :=
  [(154, 155, 197), (155, 156, 223), (158, 159, 167), (160, 161, 191), (172, 173, 179)]
private def activeChunk7 : List (ℕ × ℕ × ℕ) :=
  [(173, 174, 233), (174, 175, 204), (179, 180, 199), (191, 192, 215), (193, 194, 242)]
private def activeChunk8 : List (ℕ × ℕ × ℕ) :=
  [(194, 195, 271), (199, 200, 207), (212, 213, 223), (214, 215, 251), (215, 216, 281)]
private def activeChunk9 : List (ℕ × ℕ × ℕ) :=
  [(236, 237, 260), (237, 238, 291), (254, 255, 274), (259, 260, 269), (260, 261, 301)]
private def activeChunk10 : List (ℕ × ℕ × ℕ) :=
  [(277, 278, 353), (278, 279, 283), (284, 285, 311), (301, 302, 365)]
private def activeChunk11 : List (ℕ × ℕ × ℕ) :=
  [(302, 303, 364), (309, 310, 321), (327, 328, 376), (328, 329, 375)]
private def activeChunk12 : List (ℕ × ℕ × ℕ) :=
  [(354, 355, 387), (355, 356, 386), (382, 383, 398), (383, 384, 397), (436, 437, 510)]
private def activeChunk13 : List (ℕ × ℕ × ℕ) :=
  [(467, 468, 523), (499, 500, 536), (532, 533, 549)]

private def activeIntervals : List (ℕ × ℕ × ℕ) :=
  activeChunk1 ++ activeChunk2 ++ activeChunk3 ++ activeChunk4 ++ activeChunk5 ++
    activeChunk6 ++ activeChunk7 ++ activeChunk8 ++ activeChunk9 ++ activeChunk10 ++
    activeChunk11 ++ activeChunk12 ++ activeChunk13

private def checkRange866 (r : ℕ) : Bool :=
  (fThresh r ≤ fStart r) || activeIntervals.any (fun t ↦ t == (r, fStart r, fThresh r))

private def checkExcRow (row : ℕ × ℕ × ℕ) : Bool :=
  let n := row.1
  let p := row.2.1
  let q := row.2.2
  if n < 30 then true
  else
    let fn := fastTriCeil n
    let r := fastTriDeficit n
    let r1 := r + fn + 1
    (fn < fThresh r) &&
      (p ≤ fn + predQ r) &&
      (q ≤ 1 + fn + predP r) &&
      (p ≤ 2 * fn - 2) &&
      ((p == fn + predQ r) || (predQ r1 ≤ fn && p == fn + 1 + predQ r1)) &&
      ((q == 1 + fn + predP r) || (predP r1 ≤ fn && q == 1 + fn + 1 + predP r1))

private def checkActivePair (r f : ℕ) : Bool :=
  let n := f * (f + 1) / 2 - r
  let r1 := r + f + 1
  let r2 := r + 2 * f + 3
  (predP n ≤ f + predQ r) &&
    (predQ n ≤ 1 + f + predP r) &&
    (predP n ≤ 2 * f - 2) &&
    (predP n ≤ f + 1 + predQ r1) &&
    (predQ n ≤ 1 + (f + 1) + predP r1) &&
    (predP n ≤ f + 2 + fastTriCeil r2 + 1) &&
    (predQ n ≤ 1 + (f + 2 + fastTriCeil r2))

private def chunkPairs (c : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  c.flatMap fun t ↦ (List.range' t.2.1 (t.2.2 - t.2.1)).map fun f ↦ (t.1, f)

private lemma mem_range'_iff {a len n : ℕ} :
    n ∈ List.range' a len ↔ a ≤ n ∧ n < a + len := by
  induction len generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.mem_cons, ih]
    omega

private lemma tableRows_not_both_rec :
    tableRows.all (fun row ↦
      let n := row.1
      let p := row.2.1
      let q := row.2.2
      let fn := fastTriCeil n
      let r := fastTriDeficit n
      !(p == fn + predQ r && q == 1 + fn + predP r)) = true := by
  decide +kernel

private lemma excRows_ok : tableRows.all checkExcRow = true := by
  decide +kernel

private abbrev chunkOk (c : List (ℕ × ℕ × ℕ)) : Prop :=
  (chunkPairs c).all (fun p ↦ checkActivePair p.1 p.2) = true

private lemma range866_chunk1 : (List.range' 0 220).all checkRange866 = true := by decide +kernel
private lemma range866_chunk2 : (List.range' 220 220).all checkRange866 = true := by decide +kernel
private lemma range866_chunk3 : (List.range' 440 220).all checkRange866 = true := by decide +kernel
private lemma range866_chunk4 : (List.range' 660 207).all checkRange866 = true := by decide +kernel

private lemma activeChunk1_ok : chunkOk activeChunk1 := by decide +kernel
private lemma activeChunk2_ok : chunkOk activeChunk2 := by decide +kernel
private lemma activeChunk3_ok : chunkOk activeChunk3 := by decide +kernel
private lemma activeChunk4_ok : chunkOk activeChunk4 := by decide +kernel
private lemma activeChunk5_ok : chunkOk activeChunk5 := by decide +kernel
private lemma activeChunk6_ok : chunkOk activeChunk6 := by decide +kernel
private lemma activeChunk7_ok : chunkOk activeChunk7 := by decide +kernel
private lemma activeChunk8_ok : chunkOk activeChunk8 := by decide +kernel
private lemma activeChunk9_ok : chunkOk activeChunk9 := by decide +kernel
private lemma activeChunk10_ok : chunkOk activeChunk10 := by decide +kernel
private lemma activeChunk11_ok : chunkOk activeChunk11 := by decide +kernel
private lemma activeChunk12_ok : chunkOk activeChunk12 := by decide +kernel
private lemma activeChunk13_ok : chunkOk activeChunk13 := by decide +kernel

private lemma checkRange866_valid {r : ℕ} (hr : r ≤ 866) : checkRange866 r = true := by
  by_cases h1 : r < 220
  · exact of_decide_eq_true
      (List.all_eq_true.mp range866_chunk1 r (mem_range'_iff.mpr ⟨by omega, h1⟩))
  · by_cases h2 : r < 440
    · exact of_decide_eq_true
        (List.all_eq_true.mp range866_chunk2 r (mem_range'_iff.mpr ⟨by omega, h2⟩))
    · by_cases h3 : r < 660
      · exact of_decide_eq_true
          (List.all_eq_true.mp range866_chunk3 r (mem_range'_iff.mpr ⟨by omega, h3⟩))
      · exact of_decide_eq_true
          (List.all_eq_true.mp range866_chunk4 r (mem_range'_iff.mpr ⟨by omega, by omega⟩))

private lemma checkActivePair_of_mem_chunk {c : List (ℕ × ℕ × ℕ)} (hc : chunkOk c)
    {r fs ft f : ℕ} (ht : (r, fs, ft) ∈ c) (hfs : fs ≤ f) (hft : f < ft) :
    checkActivePair r f = true := by
  have hmem : (r, f) ∈ chunkPairs c := List.mem_flatMap.mpr
    ⟨(r, fs, ft), ht, List.mem_map.mpr ⟨f, mem_range'_iff.mpr ⟨hfs, by dsimp; omega⟩, rfl⟩⟩
  exact of_decide_eq_true (List.all_eq_true.mp hc (r, f) hmem)

private lemma checkActivePair_of_active {r f : ℕ} (hr : r ≤ 866) (hfs : fStart r ≤ f)
    (hft : f < fThresh r) : checkActivePair r f = true := by
  have hchk := checkRange866_valid hr
  have hnot : ¬ fThresh r ≤ fStart r := by omega
  dsimp only [checkRange866] at hchk
  simp only [hnot, decide_false, Bool.false_or, List.any_eq_true, beq_iff_eq] at hchk
  obtain ⟨t, ht_mem, ht_eq⟩ := hchk
  subst ht_eq
  dsimp only [activeIntervals] at ht_mem
  simp only [List.mem_append] at ht_mem
  rcases ht_mem with
      ((((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11) | h12) | h13)
  · exact checkActivePair_of_mem_chunk activeChunk1_ok h1 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk2_ok h2 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk3_ok h3 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk4_ok h4 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk5_ok h5 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk6_ok h6 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk7_ok h7 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk8_ok h8 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk9_ok h9 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk10_ok h10 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk11_ok h11 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk12_ok h12 hfs hft
  · exact checkActivePair_of_mem_chunk activeChunk13_ok h13 hfs hft

/-! ### 2. Auxiliary Algebraic and Bounded-Perimeter Lemmas -/

private lemma eight_le_triCeil_of_thirty_le {n : ℕ} (hn : 30 ≤ n) : 8 ≤ triCeil n := by
  have : 7 < triCeil n := lt_triCeil_iff.mpr (by omega)
  omega

private lemma fStart_le_triCeil_of_thirty_le {n : ℕ} (hn : 30 ≤ n) :
    fStart (triDeficit n) ≤ triCeil n := by
  rw [fStart, fastTriCeil_eq]
  refine max_le (triDeficit_lt_triCeil (by omega)) ?_
  rw [triCeil_le_iff]
  have hdef := add_triDeficit n
  omega

private lemma r1_lt_self_of_thirty_le {n : ℕ} (hn : 30 ≤ n) :
    triDeficit n + triCeil n + 1 < n := by
  have hf8 : 8 ≤ triCeil n := eight_le_triCeil_of_thirty_le hn
  have hrf : triDeficit n < triCeil n := triDeficit_lt_triCeil (by omega)
  rcases eq_or_lt_of_le hf8 with hf_eq | hf9
  · omega
  · have hpred : (triCeil n - 1) * triCeil n / 2 < n := triangular_pred_lt (by omega)
    have hmul : 8 * triCeil n ≤ (triCeil n - 1) * triCeil n :=
      Nat.mul_le_mul_right (triCeil n) (by omega)
    omega

private lemma triangular_even_aux (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma triangular_natCast_aux (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) := by
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' (triangular_even_aux m)
  have hz : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast h2
  omega

private lemma sub_tri_cast_aux (m n : ℕ) (h : triCeil n ≤ m) :
    ((m * (m + 1) / 2 - n : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) - n := by
  have hle : n ≤ m * (m + 1) / 2 :=
    (le_triangular_triCeil n).trans (Nat.div_le_div_right (Nat.mul_le_mul h (by omega)))
  rw [← triangular_natCast_aux m]
  omega

private lemma boundedMinComplPer_eq_top_of_neg_aux {n k : ℤ} (hn : n < 0) :
    boundedMinComplPer n k = ⊤ := by
  rw [boundedMinComplPer_def, eq_top_iff]
  exact le_iInf₂ fun _ _ ↦ le_iInf fun hvol ↦ absurd hvol (not_volEqInt_of_neg hn)

private lemma tri_succ_eq (k : ℕ) :
    (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h1 := Nat.mul_div_cancel' (triangular_even_aux k)
  have h2 := Nat.mul_div_cancel' (triangular_even_aux (k + 1))
  have h3 : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
  omega

private lemma sub_tri_succ_eq (n : ℕ) :
    (triCeil n + 1) * (triCeil n + 2) / 2 - n = triDeficit n + triCeil n + 1 := by
  have h1 := tri_succ_eq (triCeil n)
  have h2 := add_triDeficit n
  omega

private lemma sub_tri_ge_two_step {n m : ℕ} (hm : triCeil n + 2 ≤ m) :
    triDeficit n + 2 * triCeil n + 3 ≤ m * (m + 1) / 2 - n := by
  have h3 : (triCeil n + 2) * (triCeil n + 3) / 2 ≤ m * (m + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hm (by omega))
  have hdef := add_triDeficit n
  calc
    triDeficit n + 2 * triCeil n + 3
      = (n + triDeficit n) + (triCeil n + 1) + (triCeil n + 2) - n := by omega
    _ = triCeil n * (triCeil n + 1) / 2 + (triCeil n + 1) + (triCeil n + 2) - n := by
      rw [hdef]
    _ = (triCeil n + 1) * (triCeil n + 2) / 2 + (triCeil n + 2) - n := by
      rw [tri_succ_eq]
    _ = (triCeil n + 2) * (triCeil n + 3) / 2 - n := by
      rw [show triCeil n + 2 = (triCeil n + 1) + 1 by ring,
        show (triCeil n + 1) + 1 + 1 = (triCeil n + 1) + 2 by ring,
        tri_succ_eq (triCeil n + 1)]
    _ ≤ m * (m + 1) / 2 - n := Nat.sub_le_sub_right h3 n

private lemma sub_tri_ge_one_step {n m : ℕ} (hm : triCeil n + 1 ≤ m) :
    triDeficit n + triCeil n + 1 ≤ m * (m + 1) / 2 - n := by
  have h1 := tri_succ_eq (triCeil n)
  have h2 : (triCeil n + 1) * (triCeil n + 2) / 2 ≤ m * (m + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hm (by omega))
  have hdef := add_triDeficit n
  omega

private lemma isGreatest_of_vol_eq_nat {A : Set ℕ} {n : ℕ} (hn : 1 ≤ n) (hvol : vol A = n) :
    ∃ m : ℕ, IsGreatest A m := by
  classical
  have hfin : A.Finite :=
    vol_lt_top_iff_finite.mp (by rw [hvol]; exact ENat.natCast_lt_top n)
  have hne : A.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, vol_empty] at hvol
    have h0 : 0 = n := Nat.cast_injective hvol
    omega
  let s := hfin.toFinset
  have hsne : s.Nonempty := hfin.toFinset_nonempty.mpr hne
  exact ⟨s.max' hsne, hfin.mem_toFinset.mp (Finset.max'_mem s hsne),
    fun z hz ↦ Finset.le_max' s z (hfin.mem_toFinset.mpr hz)⟩

private lemma boundedMinPer_le_of_minPer_le {r k : ℕ} (hr : 1 ≤ r) (hk : minPer r ≤ k) :
    boundedMinPer (r : ℤ) (k : ℤ) ≤ (minPer r : ℕ∞) := by
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_eq r
  obtain ⟨m, hm⟩ := isGreatest_of_vol_eq_nat hr hvol
  have hm_per := (max_le_per_le_vol_le_triangular hm).1
  rw [hper, Nat.cast_le] at hm_per
  have hle : ∀ z ∈ A, (z : ℤ) ≤ (k : ℤ) := fun z hz ↦ by
    have := hm.2 hz
    omega
  rw [boundedMinPer_def, ← hper]
  exact iInf_le_of_le A (iInf_le_of_le hle (iInf_le_of_le ((volEqInt_natCast A r).mpr hvol) le_rfl))

private lemma boundedMinComplPer_le_of_minComplPer_le {r k : ℕ} (hr : 1 ≤ r)
    (hk : minComplPer r ≤ k + 1) :
    boundedMinComplPer (r : ℤ) (k : ℤ) ≤ (minComplPer r : ℕ∞) := by
  obtain ⟨A, hvol, hper⟩ := exists_vol_eq_per_compl_eq r
  obtain ⟨m, hm⟩ := isGreatest_of_vol_eq_nat hr hvol
  have hm_per := max_add_one_le_per_compl hm
  rw [hper] at hm_per
  have hm_nat : m + 1 ≤ minComplPer r := by exact_mod_cast hm_per
  have hle : ∀ z ∈ A, (z : ℤ) ≤ (k : ℤ) := fun z hz ↦ by
    have := hm.2 hz
    omega
  rw [boundedMinComplPer_def, ← hper]
  exact iInf_le_of_le A (iInf_le_of_le hle (iInf_le_of_le ((volEqInt_natCast A r).mpr hvol) le_rfl))

private lemma le_one_add_iInf_minComplPer {n p : ℕ} (hn : 2 ≤ n)
    (h : ∀ m : ℕ, 1 ≤ m → (p : ℕ∞) ≤
      1 + ((m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1))) :
    p ≤ minComplPer n := by
  rw [← Nat.cast_le (α := ℕ∞), minComplPer_eq_iInf_goodRec hn]
  let M := {m : ℕ // 1 ≤ m}
  have hM : Nonempty M := ⟨⟨1, le_rfl⟩⟩
  obtain ⟨⟨m0, hm0⟩, hm0_eq⟩ := ENat.exists_eq_iInf (fun m : M ↦
    ((m.1 : ℕ∞) + boundedMinPer ((m.1 * (m.1 + 1) / 2 : ℤ) - n) ((m.1 : ℤ) - 1)))
  have houter :
      (⨅ (m : ℕ) (_ : 1 ≤ m),
        ((m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1))) =
        (m0 : ℕ∞) + boundedMinPer ((m0 * (m0 + 1) / 2 : ℤ) - n) ((m0 : ℤ) - 1) := by
    refine le_antisymm (iInf₂_le m0 hm0) (le_iInf₂ fun k hk ↦ ?_)
    exact hm0_eq ▸ iInf_le (fun x : M ↦
      ((x.1 : ℕ∞) + boundedMinPer ((x.1 * (x.1 + 1) / 2 : ℤ) - n) ((x.1 : ℤ) - 1))) ⟨k, hk⟩
  rw [houter]
  exact h m0 hm0

private lemma excRow_unpack {n : ℕ} (hn30 : 30 ≤ n) (hexc : n ∈ exceptionSet) :
    triCeil n < fThresh (triDeficit n) ∧
      (predP n = triCeil n + predQ (triDeficit n) ∨
        (predQ (triDeficit n + triCeil n + 1) ≤ triCeil n ∧
          predP n = triCeil n + 1 + predQ (triDeficit n + triCeil n + 1))) ∧
      (predQ n = 1 + triCeil n + predP (triDeficit n) ∨
        (predP (triDeficit n + triCeil n + 1) ≤ triCeil n ∧
          predQ n = 1 + triCeil n + 1 + predP (triDeficit n + triCeil n + 1))) := by
  rw [exceptionSet_def, List.mem_toFinset, List.mem_map] at hexc
  obtain ⟨row, hrow, hrow_n⟩ := hexc
  have hchk := List.all_eq_true.mp excRows_ok row hrow
  have hnot30 : ¬ row.1 < 30 := by omega
  dsimp only [checkExcRow] at hchk
  simp only [hnot30, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, fastTriCeil_eq, fastTriDeficit_eq] at hchk
  rw [← hrow_n, predP_of_mem_tableRows hrow, predQ_of_mem_tableRows hrow]
  exact ⟨hchk.1.1.1.1.1, hchk.1.2, hchk.2⟩

/-! ### 3. Case Analysis for `30 ≤ n` -/

private lemma not_mem_exceptionSet_of_ge_867_deficit {n : ℕ} (hr : 867 ≤ triDeficit n) :
    n ∉ exceptionSet := by
  intro hexc
  have hle : n ≤ 149894 := le_of_mem_exceptionSet hexc
  have hf548 : triCeil n ≤ 548 := triCeil_le_iff.mpr (by omega)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at hr
  · have hlt := triDeficit_lt_triCeil (Nat.pos_of_ne_zero hn0)
    omega

private lemma pq_eq_predPQ_of_ge_867_deficit {n : ℕ} (hn : 30 ≤ n) (hr : 867 ≤ triDeficit n)
    (ih : ∀ k < n, minPer k = predP k ∧ minComplPer k = predQ k) :
    minPer n = predP n ∧ minComplPer n = predQ n := by
  have hnot : n ∉ exceptionSet := not_mem_exceptionSet_of_ge_867_deficit hr
  have hpredP : predP n = triCeil n + predQ (triDeficit n) := predP_of_not_mem hnot
  have hpredQ : predQ n = 1 + triCeil n + predP (triDeficit n) := predQ_of_not_mem hnot
  have hg_lt_n : triDeficit n < n := triDeficit_lt_self (by omega)
  have hg_lt_f : triDeficit n < triCeil n := triDeficit_lt_triCeil (by omega)
  have hih_g := ih (triDeficit n) hg_lt_n
  have hlow := goodLowerBounds (by omega : 2 ≤ n)
  have hup := goodUpperBounds n
  have hp_sq := minPer_le_two_mul_sqrt_of_867_le hr
  have hq_sq := minComplPer_le_two_mul_sqrt_of_867_le hr
  have h4_le : 4 * (triDeficit n : ℝ) ≤ 2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ) := by
    have hlt_r : (triDeficit n : ℝ) + 1 ≤ (triCeil n : ℝ) := by exact_mod_cast hg_lt_f
    push_cast
    linarith
  have hsqrt_mono := Real.sqrt_le_sqrt h4_le
  have hp_le : (minPer (triDeficit n) : ℝ) ≤
      Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 1 / 2 := by linarith
  have hq_le1 : (minComplPer (triDeficit n) : ℝ) ≤
      Real.sqrt (2 * ((triDeficit n + triCeil n + 1 : ℕ) : ℝ)) + 3 / 2 := by linarith
  have hq_le2 : (minComplPer (triDeficit n) : ℝ) ≤ (triCeil n : ℝ) - 2 := by
    have hsq_r : (minComplPer (triDeficit n) : ℝ) ^ 2 ≤ 4 * (triDeficit n : ℝ) := by
      have h1 : (minComplPer (triDeficit n) : ℝ) ^ 2 ≤
          (Real.sqrt (4 * (triDeficit n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hq_sq 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have h2 : (triDeficit n : ℝ) + 1 ≤ (triCeil n : ℝ) := by exact_mod_cast hg_lt_f
    have h3 : (868 : ℝ) ≤ (triCeil n : ℝ) := by exact_mod_cast (by omega : 868 ≤ triCeil n)
    have hsq_le : (minComplPer (triDeficit n) : ℝ) ^ 2 ≤ ((triCeil n : ℝ) - 2) ^ 2 := by
      nlinarith
    exact le_of_sq_le_sq hsq_le (by linarith)
  rw [min_eq_left (le_min hq_le1 hq_le2)] at hlow
  rw [min_eq_left hp_le] at hlow
  have hp_nat : triCeil n + minComplPer (triDeficit n) ≤ minPer n := by exact_mod_cast hlow.1
  have hq_nat : 1 + triCeil n + minPer (triDeficit n) ≤ minComplPer n := by exact_mod_cast hlow.2
  rw [hpredP, hpredQ, ← hih_g.1, ← hih_g.2]
  exact ⟨le_antisymm hup.1 hp_nat, le_antisymm hup.2 hq_nat⟩

private lemma pq_eq_predPQ_of_ge_fThresh {n : ℕ} (hn : 30 ≤ n)
    (hf : fThresh (triDeficit n) ≤ triCeil n)
    (ih : ∀ k < n, minPer k = predP k ∧ minComplPer k = predQ k) :
    minPer n = predP n ∧ minComplPer n = predQ n := by
  set r := triDeficit n
  set f := triCeil n
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hf8 : 8 ≤ f := eight_le_triCeil_of_thirty_le hn
  have hr_lt_n : r < n := triDeficit_lt_self hn1
  have hih_r := ih r hr_lt_n
  have hnot : n ∉ exceptionSet := fun hexc ↦ by
    have hlt : f < fThresh r := (excRow_unpack hn hexc).1
    omega
  have hpredP : predP n = f + predQ r := predP_of_not_mem hnot
  have hpredQ : predQ n = 1 + f + predP r := predQ_of_not_mem hnot
  have hup := goodUpperBounds n
  have h_q2 : predQ r + 2 ≤ f := le_trans (le_max_left _ _) ((le_max_right _ _).trans hf)
  have h_tp : triNum (predP r - 2) - r ≤ f :=
    le_trans (le_max_left _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
  have h_tq : triNum (predQ r - 3) - r ≤ f :=
    le_trans (le_max_right _ _) ((le_max_right _ _).trans ((le_max_right _ _).trans hf))
  have h_tri_q : predQ r ≤ 2 + triCeil (r + f + 1) := by
    by_cases hq2 : predQ r ≤ 2
    · omega
    · have hk_lt : predQ r - 3 < triCeil (r + f + 1) := by
        rw [lt_triCeil_iff]
        have h1 : triNum (predQ r - 3) = (predQ r - 3) * (predQ r - 2) / 2 := by
          dsimp [triNum]
          rw [show predQ r - 3 + 1 = predQ r - 2 by omega]
        rw [show predQ r - 3 + 1 = predQ r - 2 by omega]
        omega
      omega
  have h_tri_p : predP r ≤ 1 + triCeil (r + f + 1) := by
    by_cases hp1 : predP r ≤ 1
    · omega
    · have hk_lt : predP r - 2 < triCeil (r + f + 1) := by
        rw [lt_triCeil_iff]
        have h1 : triNum (predP r - 2) = (predP r - 2) * (predP r - 1) / 2 := by
          dsimp [triNum]
          rw [show predP r - 2 + 1 = predP r - 1 by omega]
        rw [show predP r - 2 + 1 = predP r - 1 by omega]
        omega
      omega
  have hlowP : predP n ≤ minPer n := by
    rw [← Nat.cast_le (α := ℕ∞), minPer_eq_iInf_goodRec hn2]
    refine le_iInf₂ fun m _ ↦ ?_
    by_cases hlt_f : m < f
    · have hneg : (m * (m + 1) / 2 : ℤ) - n < 0 := by
        rw [← triangular_natCast_aux m]
        have := lt_triCeil_iff.mp hlt_f
        omega
      rw [boundedMinComplPer_eq_top_of_neg_aux hneg, boundedMinComplPerMax_eq_top_of_neg hneg,
        add_top, min_self]
      exact le_top
    · have hfm : f ≤ m := Nat.le_of_not_lt hlt_f
      refine le_min ?_ ?_
      · rcases eq_or_lt_of_le hfm with rfl | hm_gt
        · rw [← sub_tri_cast_aux f n le_rfl]
          have hsub : f * (f + 1) / 2 - n = r := rfl
          rw [hsub, hpredP, ← hih_r.2]
          push_cast
          exact add_le_add_right (minComplPer_le_boundedMinComplPer r _) _
        · have hrm : r + f + 1 ≤ m * (m + 1) / 2 - n := sub_tri_ge_one_step hm_gt
          have htc : triCeil (r + f + 1) ≤ triCeil (m * (m + 1) / 2 - n) :=
            triCeil_monotone hrm
          have hle : predP n ≤ m + triCeil (m * (m + 1) / 2 - n) + 1 := by omega
          exact (Nat.cast_le.mpr hle).trans (helperBound_q_nat hn1 hm_gt)
      · have h2f : predP n ≤ 2 * f - 2 := by omega
        exact (Nat.cast_le.mpr h2f).trans (piBound hn1 hfm)
  have hlowQ : predQ n ≤ minComplPer n := by
    refine le_one_add_iInf_minComplPer hn2 fun m0 _ ↦ ?_
    by_cases hlt_f : m0 < f
    · have hneg : (m0 * (m0 + 1) / 2 : ℤ) - n < 0 := by
        rw [← triangular_natCast_aux m0]
        have := lt_triCeil_iff.mp hlt_f
        omega
      rw [boundedMinPer_eq_top_of_neg hneg, add_top, add_top]
      exact le_top
    · have hfm : f ≤ m0 := Nat.le_of_not_lt hlt_f
      rcases eq_or_lt_of_le hfm with rfl | hm_gt
      · rw [← sub_tri_cast_aux f n le_rfl]
        have hsub : f * (f + 1) / 2 - n = r := rfl
        rw [hsub, hpredQ, ← hih_r.1]
        have hmin := minPer_le_boundedMinPer r ((f : ℤ) - 1)
        push_cast
        rw [add_assoc]
        gcongr
      · have hrm : r + f + 1 ≤ m0 * (m0 + 1) / 2 - n := sub_tri_ge_one_step hm_gt
        have htc : triCeil (r + f + 1) ≤ triCeil (m0 * (m0 + 1) / 2 - n) :=
          triCeil_monotone hrm
        have hle : predQ n ≤ 1 + (m0 + triCeil (m0 * (m0 + 1) / 2 - n)) := by omega
        have h1 : (predQ n : ℕ∞) ≤ 1 + ((m0 + triCeil (m0 * (m0 + 1) / 2 - n) : ℕ) : ℕ∞) := by
          exact_mod_cast hle
        exact h1.trans (add_le_add_right (helperBound_p_nat hn1 hm_gt) _)
  have hp_up : minPer n ≤ predP n := by rw [hpredP, ← hih_r.2]; exact hup.1
  have hq_up : minComplPer n ≤ predQ n := by rw [hpredQ, ← hih_r.1]; exact hup.2
  exact ⟨le_antisymm hp_up hlowP, le_antisymm hq_up hlowQ⟩

private lemma pq_eq_predPQ_of_active {n : ℕ} (hn : 30 ≤ n) (hr : triDeficit n ≤ 866)
    (hf : triCeil n < fThresh (triDeficit n))
    (ih : ∀ k < n, minPer k = predP k ∧ minComplPer k = predQ k) :
    minPer n = predP n ∧ minComplPer n = predQ n := by
  set r := triDeficit n
  set f := triCeil n
  set r1 := r + f + 1
  set r2 := r + 2 * f + 3
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hf8 : 8 ≤ f := eight_le_triCeil_of_thirty_le hn
  have hfs : fStart r ≤ f := fStart_le_triCeil_of_thirty_le hn
  have hr_lt_n : r < n := triDeficit_lt_self hn1
  have hr1_lt_n : r1 < n := r1_lt_self_of_thirty_le hn
  have hih_r := ih r hr_lt_n
  have hih_r1 := ih r1 hr1_lt_n
  have hn_eq : n = f * (f + 1) / 2 - r := by
    have h : n + r = f * (f + 1) / 2 := add_triDeficit n
    omega
  have hchk := checkActivePair_of_active hr hfs hf
  dsimp only [checkActivePair] at hchk
  rw [← hn_eq] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, fastTriCeil_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  change predP n ≤ f + predQ r at h1
  change predQ n ≤ 1 + f + predP r at h2
  change predP n ≤ 2 * f - 2 at h3
  change predP n ≤ f + 1 + predQ r1 at h4
  change predQ n ≤ 1 + (f + 1) + predP r1 at h5
  change predP n ≤ f + 2 + triCeil r2 + 1 at h6
  change predQ n ≤ 1 + (f + 2 + triCeil r2) at h7
  have hup := goodUpperBounds n
  have hnat_succ : (f + 1) * (f + 1 + 1) / 2 - n = r1 := sub_tri_succ_eq n
  have hp_up : minPer n ≤ predP n := by
    by_cases hexc : n ∈ exceptionSet
    · rcases (excRow_unpack hn hexc).2.1 with h_eq | ⟨hq_le, h_eq⟩
      · change predP n = f + predQ r at h_eq
        rw [h_eq, ← hih_r.2]
        exact hup.1
      · change predQ r1 ≤ f at hq_le
        change predP n = f + 1 + predQ r1 at h_eq
        have hbd := boundedMinComplPer_le_of_minComplPer_le (k := f - 1) (by omega : 1 ≤ r1)
          (by rw [hih_r1.2]; omega)
        have hrec := (minPer_eq_iInf_goodRec hn2).le.trans (iInf₂_le (f + 1) (by omega))
        have hmin := hrec.trans (min_le_left _ _)
        have hcast_n :
            (((f + 1 : ℕ) : ℤ) * (((f + 1 : ℕ) : ℤ) + 1) / 2 - (n : ℤ)) = (r1 : ℤ) := by
          rw [← sub_tri_cast_aux (f + 1) n (by omega), hnat_succ]
        have hcast_k : (((f + 1 : ℕ) : ℤ) - 2) = ((f - 1 : ℕ) : ℤ) := by omega
        rw [hcast_n, hcast_k] at hmin
        have htot : (minPer n : ℕ∞) ≤ ((f + 1 + minComplPer r1 : ℕ) : ℕ∞) := by
          push_cast
          exact hmin.trans (add_le_add_right hbd _)
        rw [Nat.cast_le, hih_r1.2] at htot
        omega
    · rw [predP_of_not_mem hexc, ← hih_r.2]
      exact hup.1
  have hq_up : minComplPer n ≤ predQ n := by
    by_cases hexc : n ∈ exceptionSet
    · rcases (excRow_unpack hn hexc).2.2 with h_eq | ⟨hp_le, h_eq⟩
      · change predQ n = 1 + f + predP r at h_eq
        rw [h_eq, ← hih_r.1]
        exact hup.2
      · change predP r1 ≤ f at hp_le
        change predQ n = 1 + f + 1 + predP r1 at h_eq
        have hbd := boundedMinPer_le_of_minPer_le (k := f) (by omega : 1 ≤ r1)
          (by rw [hih_r1.1]; exact hp_le)
        have hrec := (minComplPer_eq_iInf_goodRec hn2).le.trans
          (add_le_add_right (iInf₂_le (f + 1) (by omega)) 1)
        have hcast_n :
            (((f + 1 : ℕ) : ℤ) * (((f + 1 : ℕ) : ℤ) + 1) / 2 - (n : ℤ)) = (r1 : ℤ) := by
          rw [← sub_tri_cast_aux (f + 1) n (by omega), hnat_succ]
        have hcast_k : (((f + 1 : ℕ) : ℤ) - 1) = (f : ℤ) := by omega
        rw [hcast_n, hcast_k] at hrec
        have htot : (minComplPer n : ℕ∞) ≤ ((1 + (f + 1 + minPer r1) : ℕ) : ℕ∞) := by
          push_cast
          exact hrec.trans (add_le_add_right (add_le_add_right hbd _) 1)
        rw [Nat.cast_le, hih_r1.1] at htot
        omega
    · rw [predQ_of_not_mem hexc, ← hih_r.1]
      exact hup.2
  have hlowP : predP n ≤ minPer n := by
    rw [← Nat.cast_le (α := ℕ∞), minPer_eq_iInf_goodRec hn2]
    refine le_iInf₂ fun m _ ↦ ?_
    by_cases hlt_f : m < f
    · have hneg : (m * (m + 1) / 2 : ℤ) - n < 0 := by
        rw [← triangular_natCast_aux m]
        have := lt_triCeil_iff.mp hlt_f
        omega
      rw [boundedMinComplPer_eq_top_of_neg_aux hneg, boundedMinComplPerMax_eq_top_of_neg hneg,
        add_top, min_self]
      exact le_top
    · have hfm : f ≤ m := Nat.le_of_not_lt hlt_f
      refine le_min ?_ ((Nat.cast_le.mpr h3).trans (piBound hn1 hfm))
      rcases eq_or_lt_of_le hfm with rfl | hm_gt
      · rw [← sub_tri_cast_aux f n le_rfl]
        have hsub : f * (f + 1) / 2 - n = r := rfl
        rw [hsub]
        have hmin := minComplPer_le_boundedMinComplPer r ((f : ℤ) - 2)
        have hle_m : (predP n : ℕ∞) ≤ (f : ℕ∞) + (minComplPer r : ℕ∞) := by
          rw [hih_r.2]
          exact_mod_cast h1
        exact hle_m.trans (add_le_add_right hmin _)
      · by_cases hm1 : m = f + 1
        · subst hm1
          rw [← sub_tri_cast_aux (f + 1) n (by omega), hnat_succ]
          have hmin := minComplPer_le_boundedMinComplPer r1 ((((f + 1 : ℕ) : ℤ)) - 2)
          have hle_m : (predP n : ℕ∞) ≤ ((f + 1 : ℕ) : ℕ∞) + (minComplPer r1 : ℕ∞) := by
            rw [hih_r1.2]
            exact_mod_cast h4
          exact hle_m.trans (add_le_add_right hmin _)
        · have hm2 : f + 2 ≤ m := by omega
          have hrm : r2 ≤ m * (m + 1) / 2 - n := sub_tri_ge_two_step hm2
          have htc : triCeil r2 ≤ triCeil (m * (m + 1) / 2 - n) := triCeil_monotone hrm
          have hle : predP n ≤ m + triCeil (m * (m + 1) / 2 - n) + 1 := by omega
          exact (Nat.cast_le.mpr hle).trans (helperBound_q_nat hn1 hm_gt)
  have hlowQ : predQ n ≤ minComplPer n := by
    refine le_one_add_iInf_minComplPer hn2 fun m0 _ ↦ ?_
    by_cases hlt_f : m0 < f
    · have hneg : (m0 * (m0 + 1) / 2 : ℤ) - n < 0 := by
        rw [← triangular_natCast_aux m0]
        have := lt_triCeil_iff.mp hlt_f
        omega
      rw [boundedMinPer_eq_top_of_neg hneg, add_top, add_top]
      exact le_top
    · have hfm : f ≤ m0 := Nat.le_of_not_lt hlt_f
      rcases eq_or_lt_of_le hfm with rfl | hm_gt
      · rw [← sub_tri_cast_aux f n le_rfl]
        have hsub : f * (f + 1) / 2 - n = r := rfl
        rw [hsub]
        have hmin := minPer_le_boundedMinPer r ((f : ℤ) - 1)
        have hle_m : (predQ n : ℕ∞) ≤ 1 + ((f : ℕ∞) + (minPer r : ℕ∞)) := by
          rw [hih_r.1]
          exact_mod_cast (by omega : predQ n ≤ 1 + (f + predP r))
        exact hle_m.trans (add_le_add_right (add_le_add_right hmin _) _)
      · by_cases hm1 : m0 = f + 1
        · subst hm1
          rw [← sub_tri_cast_aux (f + 1) n (by omega), hnat_succ]
          have hmin := minPer_le_boundedMinPer r1 ((((f + 1 : ℕ) : ℤ)) - 1)
          have hle_m : (predQ n : ℕ∞) ≤ 1 + (((f + 1 : ℕ) : ℕ∞) + (minPer r1 : ℕ∞)) := by
            rw [hih_r1.1]
            exact_mod_cast (by omega : predQ n ≤ 1 + ((f + 1) + predP r1))
          exact hle_m.trans (add_le_add_right (add_le_add_right hmin _) _)
        · have hm2 : f + 2 ≤ m0 := by omega
          have hrm : r2 ≤ m0 * (m0 + 1) / 2 - n := sub_tri_ge_two_step hm2
          have htc : triCeil r2 ≤ triCeil (m0 * (m0 + 1) / 2 - n) := triCeil_monotone hrm
          have hle : predQ n ≤ 1 + (m0 + triCeil (m0 * (m0 + 1) / 2 - n)) := by omega
          have h1 : (predQ n : ℕ∞) ≤ 1 + ((m0 + triCeil (m0 * (m0 + 1) / 2 - n) : ℕ) : ℕ∞) := by
            exact_mod_cast hle
          exact h1.trans (add_le_add_right (helperBound_p_nat hn1 hm_gt) _)
  exact ⟨le_antisymm hp_up hlowP, le_antisymm hq_up hlowQ⟩

/-! ### 4. Main Theorems (`Theorem \ref{bestResult}` and `Table \ref{table:exceptions}`) -/

/-- Global exactness of the predicted mutual-recurrence values `(predP n, predQ n)` for all
`n : ℕ`. -/
theorem pq_eq_predPQ : ∀ n : ℕ, minPer n = predP n ∧ minComplPer n = predQ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn29 : n ≤ 29
    · exact pq_eq_predPQ_of_le_29 hn29
    · have hn30 : 30 ≤ n := by omega
      by_cases hr866 : triDeficit n ≤ 866
      · by_cases hf_ge : fThresh (triDeficit n) ≤ triCeil n
        · exact pq_eq_predPQ_of_ge_fThresh hn30 hf_ge ih
        · exact pq_eq_predPQ_of_active hn30 hr866 (Nat.lt_of_not_le hf_ge) ih
      · exact pq_eq_predPQ_of_ge_867_deficit hn30 (by omega) ih

/-- Main mutual-recurrence theorem: for every `n ∉ exceptionSet` (outside the `177` tabulated
exceptions), `minPer n = triCeil n + minComplPer (triDeficit n)` and
`minComplPer n = 1 + triCeil n + minPer (triDeficit n)`. -/
theorem bestResult {n : ℕ} (hn : n ∉ exceptionSet) :
    minPer n = triCeil n + minComplPer (triDeficit n) ∧
      minComplPer n = 1 + triCeil n + minPer (triDeficit n) := by
  rw [(pq_eq_predPQ n).1, (pq_eq_predPQ n).2,
    (pq_eq_predPQ (triDeficit n)).1, (pq_eq_predPQ (triDeficit n)).2]
  exact ⟨predP_of_not_mem hn, predQ_of_not_mem hn⟩

/-- Unconditional mutual recurrence for all `n > 149894`. -/
theorem bestResult_gt_149894 {n : ℕ} (hn : 149894 < n) :
    minPer n = triCeil n + minComplPer (triDeficit n) ∧
      minComplPer n = 1 + triCeil n + minPer (triDeficit n) :=
  bestResult fun hexc ↦ absurd (le_of_mem_exceptionSet hexc) (by omega)

/-- Exactness of all `177` tabulated values `(n, minPer n, minComplPer n)` in `tableRows`. -/
theorem table_exceptions_exact :
    ∀ row ∈ tableRows, minPer row.1 = row.2.1 ∧ minComplPer row.1 = row.2.2 := by
  intro ⟨n, p, q⟩ hrow
  rw [(pq_eq_predPQ n).1, (pq_eq_predPQ n).2]
  exact ⟨predP_of_mem_tableRows hrow, predQ_of_mem_tableRows hrow⟩

/-- Exact row-`0` recurrence check on `minPer` and `minComplPer`: `P(0) = f(0) + Q(g(0))` holds,
whereas `Q(0) ≠ 1 + f(0) + P(g(0))`. -/
theorem minPer_zero_rec_eq :
    minPer 0 = triCeil 0 + minComplPer (triDeficit 0) ∧
      minComplPer 0 ≠ 1 + triCeil 0 + minPer (triDeficit 0) := by
  simp

/-- Sharp equivalence characterizing when the mutual recurrences hold simultaneously at `n`:
both hold if and only if `n ∉ exceptionSet`. -/
theorem bestResult_iff (n : ℕ) :
    (minPer n = triCeil n + minComplPer (triDeficit n) ∧
      minComplPer n = 1 + triCeil n + minPer (triDeficit n)) ↔ n ∉ exceptionSet := by
  refine ⟨fun h hexc ↦ ?_, bestResult⟩
  rw [exceptionSet_def, List.mem_toFinset, List.mem_map] at hexc
  obtain ⟨row, hrow, rfl⟩ := hexc
  obtain ⟨hp, hq⟩ := table_exceptions_exact row hrow
  have hcheck := List.all_eq_true.mp tableRows_not_both_rec row hrow
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    fastTriCeil_eq, fastTriDeficit_eq] at hcheck
  rw [(pq_eq_predPQ (triDeficit row.1)).1, (pq_eq_predPQ (triDeficit row.1)).2] at h
  omega

/-- Explicit square-root formulas and componentwise minimality of `(triCeil n, triDeficit n)` among
all nonnegative integer solutions `(k, r)` to `[1 + 2 + ⋯ + k] - r = n`. -/
theorem smallest_triCeil_triDeficit (n : ℕ) :
    (triCeil n : ℤ) = ⌊Real.sqrt (2 * (n : ℝ)) + 1 / 2⌋ ∧
      (triCeil n : ℤ) = round (Real.sqrt (2 * (n : ℝ))) ∧
      triDeficit n = triCeil n * (triCeil n + 1) / 2 - n ∧
      (∀ k r : ℕ, r ≤ k * (k + 1) / 2 → k * (k + 1) / 2 - r = n →
        triCeil n ≤ k ∧ triDeficit n ≤ r) := by
  refine ⟨?_, triCeil_eq_round_sqrt n, triDeficit_def n, ?_⟩
  · rw [triCeil_eq_round_sqrt, round_sqrt_eq_floor_add_half]
  · intro k r hr hk
    have htri : n ≤ k * (k + 1) / 2 := by omega
    have hfk : triCeil n ≤ k := triCeil_le_iff.mpr htri
    have hmono : triCeil n * (triCeil n + 1) / 2 ≤ k * (k + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hfk (by omega))
    have hdef := add_triDeficit n
    exact ⟨hfk, by omega⟩

end

end Papers.arxiv_1202_1331
