module

public import Papers.arxiv_1202_1331.Basic
public import Papers.arxiv_1202_1331.DirectRecurrences
public import Papers.arxiv_1202_1331.HelperRecurrences
public import Papers.arxiv_1202_1331.Triangular
public import Papers.arxiv_1202_1331.UpperBounds

/-!
# Appendix Exception Table, Computable Predicted Functions, and Base Range `0 ≤ n ≤ 29`

Lean 4 (`v4.36.0-rc2`, standard Lean axioms) formalization of Table 1 (`\ref{table:exceptions}`),
the mutually recursive predicted functions `predP` and `predQ`, the `σ`-complement perimeter
lower bound for `m < n`, and verification of `(P(n), Q(n)) = (predP n, predQ n)` for all
`0 ≤ n ≤ 29` from Patrick Devlin, *"Integer Subsets with High Volume and Low Perimeter"*,
`arXiv:1202.1331` (`2012-02-06`, unversioned source metadata, Public Domain;
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`).

## Main declarations

* **Exception table and fast BST lookup**:
  `Papers.arxiv_1202_1331.tableRows` (all 177 rows of Table 1),
  `Papers.arxiv_1202_1331.ExcTree`, `Papers.arxiv_1202_1331.excTree`,
  `Papers.arxiv_1202_1331.exceptionSet`, `exceptionSet_card`,
  `le_of_mem_exceptionSet`, `excTree_lookup_eq_some_iff`, and `mem_exceptionSet_iff_lookup`.
* **Kernel-reducible triangular functions and predicted recurrences**:
  `Papers.arxiv_1202_1331.fastTriCeil`, `Papers.arxiv_1202_1331.fastTriDeficit`,
  `Papers.arxiv_1202_1331.predPQ`, `Papers.arxiv_1202_1331.predP`,
  `Papers.arxiv_1202_1331.predQ`, `predP_of_not_mem`, `predQ_of_not_mem`, and
  `tableRows_zero_p_eq`.
* **Complementary `σ` lower bound and base verification `0 ≤ n ≤ 29`**:
  `Papers.arxiv_1202_1331.triCeil_add_le_boundedMinComplPerMax`,
  `Papers.arxiv_1202_1331.le_boundedMinComplPerMax_of_ge`, and
  `Papers.arxiv_1202_1331.pq_eq_predPQ_of_le_29`.

## Source correspondence

Anchored strictly to compiled text before `\end{document}` in
`Integer_Subsets_with_High_Volume_and_Low_Perimeter.tex`
(`arXiv:1202.1331`):

* Section 7 & Appendix Table `\ref{table:exceptions}` (lines 507–522, 673–876):
  `tableRows`, `exceptionSet`, `predPQ`, `predP`, `predQ`.
* Section 7 proof (`0 ≤ n ≤ 29` small-value verification, line 521): `pq_eq_predPQ_of_le_29`.

## Formalization Notes

* **Appendix Table `\ref{table:exceptions}`, row `n = 0` (`arXiv:1202.1331`, line 681)**:
  the table writes `0 & 0 & 0` without `\uc{}` around `P(0) = 0`, even though
  `f(0) + Q(g(0)) = 0 + Q(0) = 0 = P(0)` holds (`tableRows_zero_p_eq`). Only `Q(0) = 0 ≠ 1`
  violates the mutual recurrence at `n = 0`, so `0` remains a counterexample to the conjunction.
-/

namespace Papers.arxiv_1202_1331

section ComputableCore

@[expose] public section

/-- Complete sorted `177`-row list of exceptional triples `(n, P(n), Q(n))` where the mutual
recurrences `P(n) = f(n) + Q(g(n))` and `Q(n) = 1 + f(n) + P(g(n))` do not both hold. -/
def tableRows : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (2, 2, 4), (4, 4, 6), (7, 6, 7), (8, 7, 7), (11, 8, 10), (16, 10, 12), (17, 11, 11),
   (29, 14, 15), (92, 22, 23), (125, 25, 25), (154, 28, 28), (155, 29, 29), (174, 29, 29),
   (361, 38, 38), (390, 39, 39), (441, 42, 42), (473, 43, 43), (529, 46, 46), (564, 47, 47),
   (601, 49, 50), (637, 49, 49), (704, 54, 55), (742, 53, 53), (743, 54, 55), (783, 54, 54),
   (837, 53, 54), (1003, 58, 59), (1147, 62, 62), (1184, 63, 64), (1340, 67, 67), (1341, 68, 69),
   (1380, 68, 69), (1394, 68, 68), (1548, 72, 72), (1549, 73, 74), (1606, 73, 73), (1665, 74, 74),
   (1771, 77, 77), (1772, 78, 79), (1833, 78, 78), (1896, 79, 79), (2173, 82, 82), (2241, 83, 83),
   (2279, 86, 86), (2508, 88, 88), (2581, 89, 89), (2867, 94, 94), (2945, 95, 95),
   (3250, 100, 100), (3333, 101, 101), (3336, 103, 104), (3503, 104, 105), (3588, 104, 104),
   (3657, 106, 106), (3745, 107, 107), (3748, 109, 110), (3925, 110, 111), (4015, 110, 110),
   (4016, 111, 112), (4107, 111, 111), (4466, 116, 116), (4467, 117, 118), (4563, 117, 117),
   (4564, 118, 119), (4661, 118, 118), (5186, 123, 124), (5289, 123, 123), (5806, 130, 131),
   (5915, 130, 130), (6026, 131, 131), (6461, 137, 138), (6576, 137, 137), (6693, 138, 138),
   (6811, 139, 139), (7151, 144, 145), (7272, 144, 144), (7395, 145, 145), (7396, 146, 146),
   (7436, 143, 143), (7519, 146, 146), (8003, 151, 151), (8132, 152, 152), (8133, 153, 153),
   (8262, 153, 153), (8305, 151, 151), (9222, 159, 159), (9454, 163, 163), (10086, 163, 164),
   (10187, 167, 167), (10478, 169, 169), (11200, 175, 175), (11245, 172, 173), (11505, 177, 177),
   (12261, 183, 183), (12467, 181, 182), (12580, 185, 185), (12583, 187, 188), (12904, 188, 189),
   (13066, 188, 188), (13370, 191, 191), (13703, 193, 193), (13752, 190, 191), (14041, 196, 197),
   (14210, 196, 196), (14381, 197, 197), (15052, 204, 205), (15227, 205, 206), (15402, 204, 204),
   (15403, 205, 206), (15580, 205, 205), (15759, 206, 206), (16511, 208, 209), (17254, 214, 215),
   (17441, 214, 214), (17985, 217, 218), (18955, 223, 223), (19152, 224, 224), (19522, 226, 227),
   (20532, 232, 232), (20533, 233, 234), (20737, 233, 233), (21122, 235, 236), (21961, 241, 242),
   (22172, 241, 241), (22173, 242, 243), (22385, 242, 242), (22654, 241, 241), (22814, 244, 244),
   (23656, 250, 251), (23875, 250, 250), (23876, 251, 252), (24096, 251, 251), (24541, 253, 253),
   (24598, 251, 251), (26855, 262, 262), (28726, 271, 271), (28783, 268, 269), (28968, 272, 272),
   (30910, 281, 281), (31161, 282, 282), (33174, 291, 291), (33434, 292, 292), (35518, 301, 301),
   (35787, 302, 302), (36391, 301, 302), (37147, 307, 307), (39125, 312, 313), (39625, 317, 317),
   (39626, 318, 319), (39909, 318, 318), (41958, 323, 324), (44890, 334, 335), (47921, 345, 346),
   (50126, 353, 353), (51051, 356, 357), (53326, 364, 364), (53327, 365, 365), (53655, 365, 365),
   (56625, 375, 375), (56626, 376, 376), (56964, 376, 376), (61851, 389, 389), (65764, 401, 401),
   (66129, 402, 402), (69797, 413, 413), (70173, 414, 414), (73950, 425, 425), (74337, 426, 426),
   (78223, 437, 437), (78621, 438, 438), (108375, 510, 510), (114014, 523, 523),
   (129359, 554, 554), (136036, 568, 568), (142881, 582, 582), (149894, 596, 596)]

/-- Binary search tree storing `(n, P(n), Q(n))` exception entries for fast logarithmic lookup. -/
inductive ExcTree : Type
  | leaf
  | node (n p q : ℕ) (left right : ExcTree)
  deriving DecidableEq, Repr

/-- Logarithmic-time lookup in an `ExcTree`. -/
def ExcTree.lookup : ExcTree → ℕ → Option (ℕ × ℕ)
  | .leaf, _ => none
  | .node n p q l r, x =>
    if x < n then l.lookup x else if x = n then some (p, q) else r.lookup x

/-- In-order list flattening of an `ExcTree`. -/
def ExcTree.toList : ExcTree → List (ℕ × ℕ × ℕ)
  | .leaf => []
  | .node n p q l r => l.toList ++ [(n, p, q)] ++ r.toList

/-- Balanced BST of the 177 exception entries in `tableRows`. -/
def excTree : ExcTree :=
  (.node 10086 163 164 (.node 2279 86 86 (.node 704 54 55 (.node 154 28 28 (.node 11 8 10 (.node 4
  4 6 (.node 2 2 4 (.node 0 0 0 .leaf .leaf) .leaf) (.node 8 7 7 (.node 7 6 7 .leaf .leaf) .leaf))
  (.node 29 14 15 (.node 17 11 11 (.node 16 10 12 .leaf .leaf) .leaf) (.node 125 25 25 (.node 92
  22 23 .leaf .leaf) .leaf))) (.node 473 43 43 (.node 361 38 38 (.node 174 29 29 (.node 155 29 29
  .leaf .leaf) .leaf) (.node 441 42 42 (.node 390 39 39 .leaf .leaf) .leaf)) (.node 601 49 50
  (.node 564 47 47 (.node 529 46 46 .leaf .leaf) .leaf) (.node 637 49 49 .leaf .leaf)))) (.node
  1394 68 68 (.node 1147 62 62 (.node 783 54 54 (.node 743 54 55 (.node 742 53 53 .leaf .leaf)
  .leaf) (.node 1003 58 59 (.node 837 53 54 .leaf .leaf) .leaf)) (.node 1341 68 69 (.node 1340 67
  67 (.node 1184 63 64 .leaf .leaf) .leaf) (.node 1380 68 69 .leaf .leaf))) (.node 1772 78 79
  (.node 1606 73 73 (.node 1549 73 74 (.node 1548 72 72 .leaf .leaf) .leaf) (.node 1771 77 77
  (.node 1665 74 74 .leaf .leaf) .leaf)) (.node 2173 82 82 (.node 1896 79 79 (.node 1833 78 78
  .leaf .leaf) .leaf) (.node 2241 83 83 .leaf .leaf))))) (.node 5186 123 124 (.node 3745 107 107
  (.node 3333 101 101 (.node 2867 94 94 (.node 2581 89 89 (.node 2508 88 88 .leaf .leaf) .leaf)
  (.node 3250 100 100 (.node 2945 95 95 .leaf .leaf) .leaf)) (.node 3588 104 104 (.node 3503 104
  105 (.node 3336 103 104 .leaf .leaf) .leaf) (.node 3657 106 106 .leaf .leaf))) (.node 4466 116
  116 (.node 4015 110 110 (.node 3925 110 111 (.node 3748 109 110 .leaf .leaf) .leaf) (.node 4107
  111 111 (.node 4016 111 112 .leaf .leaf) .leaf)) (.node 4564 118 119 (.node 4563 117 117 (.node
  4467 117 118 .leaf .leaf) .leaf) (.node 4661 118 118 .leaf .leaf)))) (.node 7395 145 145 (.node
  6576 137 137 (.node 5915 130 130 (.node 5806 130 131 (.node 5289 123 123 .leaf .leaf) .leaf)
  (.node 6461 137 138 (.node 6026 131 131 .leaf .leaf) .leaf)) (.node 7151 144 145 (.node 6811 139
  139 (.node 6693 138 138 .leaf .leaf) .leaf) (.node 7272 144 144 .leaf .leaf))) (.node 8133 153
  153 (.node 7519 146 146 (.node 7436 143 143 (.node 7396 146 146 .leaf .leaf) .leaf) (.node 8132
  152 152 (.node 8003 151 151 .leaf .leaf) .leaf)) (.node 9222 159 159 (.node 8305 151 151 (.node
  8262 153 153 .leaf .leaf) .leaf) (.node 9454 163 163 .leaf .leaf)))))) (.node 24541 253 253
  (.node 15759 206 206 (.node 13370 191 191 (.node 12261 183 183 (.node 11200 175 175 (.node 10478
  169 169 (.node 10187 167 167 .leaf .leaf) .leaf) (.node 11505 177 177 (.node 11245 172 173 .leaf
  .leaf) .leaf)) (.node 12583 187 188 (.node 12580 185 185 (.node 12467 181 182 .leaf .leaf)
  .leaf) (.node 13066 188 188 (.node 12904 188 189 .leaf .leaf) .leaf))) (.node 15052 204 205
  (.node 14041 196 197 (.node 13752 190 191 (.node 13703 193 193 .leaf .leaf) .leaf) (.node 14381
  197 197 (.node 14210 196 196 .leaf .leaf) .leaf)) (.node 15403 205 206 (.node 15402 204 204
  (.node 15227 205 206 .leaf .leaf) .leaf) (.node 15580 205 205 .leaf .leaf)))) (.node 21122 235
  236 (.node 19152 224 224 (.node 17441 214 214 (.node 17254 214 215 (.node 16511 208 209 .leaf
  .leaf) .leaf) (.node 18955 223 223 (.node 17985 217 218 .leaf .leaf) .leaf)) (.node 20533 233
  234 (.node 20532 232 232 (.node 19522 226 227 .leaf .leaf) .leaf) (.node 20737 233 233 .leaf
  .leaf))) (.node 22814 244 244 (.node 22173 242 243 (.node 22172 241 241 (.node 21961 241 242
  .leaf .leaf) .leaf) (.node 22654 241 241 (.node 22385 242 242 .leaf .leaf) .leaf)) (.node 23876
  251 252 (.node 23875 250 250 (.node 23656 250 251 .leaf .leaf) .leaf) (.node 24096 251 251 .leaf
  .leaf))))) (.node 51051 356 357 (.node 35787 302 302 (.node 30910 281 281 (.node 28726 271 271
  (.node 26855 262 262 (.node 24598 251 251 .leaf .leaf) .leaf) (.node 28968 272 272 (.node 28783
  268 269 .leaf .leaf) .leaf)) (.node 33434 292 292 (.node 33174 291 291 (.node 31161 282 282
  .leaf .leaf) .leaf) (.node 35518 301 301 .leaf .leaf))) (.node 39909 318 318 (.node 39125 312
  313 (.node 37147 307 307 (.node 36391 301 302 .leaf .leaf) .leaf) (.node 39626 318 319 (.node
  39625 317 317 .leaf .leaf) .leaf)) (.node 47921 345 346 (.node 44890 334 335 (.node 41958 323
  324 .leaf .leaf) .leaf) (.node 50126 353 353 .leaf .leaf)))) (.node 70173 414 414 (.node 56964
  376 376 (.node 53655 365 365 (.node 53327 365 365 (.node 53326 364 364 .leaf .leaf) .leaf)
  (.node 56626 376 376 (.node 56625 375 375 .leaf .leaf) .leaf)) (.node 66129 402 402 (.node 65764
  401 401 (.node 61851 389 389 .leaf .leaf) .leaf) (.node 69797 413 413 .leaf .leaf))) (.node
  114014 523 523 (.node 78223 437 437 (.node 74337 426 426 (.node 73950 425 425 .leaf .leaf)
  .leaf) (.node 108375 510 510 (.node 78621 438 438 .leaf .leaf) .leaf)) (.node 142881 582 582
  (.node 136036 568 568 (.node 129359 554 554 .leaf .leaf) .leaf) (.node 149894 596 596 .leaf
  .leaf)))))))

/-- Bisection loop computing `triCeil n` in O(log n) structural steps, avoiding kernel reduction
of `Nat.sqrt`. -/
def fastTriCeilLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => triCeil n
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then hi
    else
      let mid := (lo + hi) / 2
      if 2 * n ≤ mid * (mid + 1) then fastTriCeilLoop n fuel lo mid
      else fastTriCeilLoop n fuel mid hi

/-- Kernel-reducible computation of `triCeil n`. -/
def fastTriCeil (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let hi := if 2 * n ≤ 1024 * 1025 then 1024 else n
    fastTriCeilLoop n 15 0 hi

/-- Kernel-reducible computation of `triDeficit n`. -/
def fastTriDeficit (n : ℕ) : ℕ :=
  fastTriCeil n * (fastTriCeil n + 1) / 2 - n

/-- Fuelled recursion computing the candidate `(P(n), Q(n))` pair from the lookup tree `excTree`
and the mutual recurrences `P(n) = f(n) + Q(g(n))` and `Q(n) = 1 + f(n) + P(g(n))`. -/
def predPQFuel : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | fuel + 1, n =>
    match excTree.lookup n with
    | some pq => pq
    | none =>
      if n = 0 then (0, 0)
      else
        let r := fastTriDeficit n
        let f := fastTriCeil n
        let sub := predPQFuel fuel r
        (f + sub.2, 1 + f + sub.1)

/-- Candidate pair `(predP n, predQ n)` defined by lookup in `excTree` and the mutual recurrences
`P(n) = f(n) + Q(g(n))` and `Q(n) = 1 + f(n) + P(g(n))`. -/
def predPQ (n : ℕ) : ℕ × ℕ :=
  predPQFuel n n

/-- Candidate value `predP n` for `minPer n` defined by `excTree` and the mutual recurrence. -/
def predP (n : ℕ) : ℕ :=
  (predPQ n).1

/-- Candidate value `predQ n` for `minComplPer n` defined by `excTree` and the mutual recurrence. -/
def predQ (n : ℕ) : ℕ :=
  (predPQ n).2

/-- The finite set of the `177` exceptional volumes `n` listed as keys of `tableRows`. -/
def exceptionSet : Finset ℕ :=
  (tableRows.map Prod.fst).toFinset

end

end ComputableCore

public section

/-- Definitional equality for `exceptionSet`. -/
theorem exceptionSet_def : exceptionSet = (tableRows.map Prod.fst).toFinset :=
  rfl

/-- Definitional equality for `predPQ`. -/
theorem predPQ_def (n : ℕ) : predPQ n = predPQFuel n n :=
  rfl

/-- Definitional equality for `predP`. -/
theorem predP_def (n : ℕ) : predP n = (predPQ n).1 :=
  rfl

/-- Definitional equality for `predQ`. -/
theorem predQ_def (n : ℕ) : predQ n = (predPQ n).2 :=
  rfl

/-- The exception table `tableRows` has length `177`. -/
@[simp]
theorem tableRows_length : tableRows.length = 177 := by
  decide +kernel

/-- The keys `n` in `tableRows` are strictly increasing. -/
theorem tableRows_sorted : tableRows.Pairwise (fun a b ↦ a.1 < b.1) := by
  decide +kernel

/-- `exceptionSet` has cardinality 177. -/
@[simp]
theorem exceptionSet_card : exceptionSet.card = 177 := by
  decide +kernel

/-- Every element of `exceptionSet` is at most `149894`. -/
theorem le_of_mem_exceptionSet {n : ℕ} (hn : n ∈ exceptionSet) : n ≤ 149894 := by
  have h : tableRows.all (fun r ↦ r.1 ≤ 149894) = true := by decide +kernel
  rw [exceptionSet_def, List.mem_toFinset, List.mem_map] at hn
  obtain ⟨r, hr, rfl⟩ := hn
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- `0` is in `exceptionSet`. -/
@[simp]
theorem zero_mem_exceptionSet : 0 ∈ exceptionSet := by
  decide +kernel

/-- `149894` is in `exceptionSet`. -/
@[simp]
theorem max_mem_exceptionSet : 149894 ∈ exceptionSet := by
  decide +kernel

/-- In-order flattening of `excTree` reproduces `tableRows`. -/
theorem excTree_toList : excTree.toList = tableRows := by
  decide +kernel

private lemma mem_toList_lt_of_sorted :
    ∀ {t : ExcTree}, t.toList.Pairwise (fun a b ↦ a.1 < b.1) →
      match t with
      | .leaf => True
      | .node n _p _q l r =>
        (∀ x ∈ l.toList, x.1 < n) ∧ (∀ x ∈ r.toList, n < x.1) ∧
          l.toList.Pairwise (fun a b ↦ a.1 < b.1) ∧ r.toList.Pairwise (fun a b ↦ a.1 < b.1)
  | .leaf, _ => trivial
  | .node n _p _q l r, h => by
    simp only [ExcTree.toList, List.pairwise_append] at h
    rcases h with ⟨⟨hl, _, h_rel⟩, hr, hlr_rel⟩
    refine ⟨?_, ?_, hl, hr⟩
    · intro x hx
      exact h_rel x hx (n, _p, _q) (List.mem_singleton_self _)
    · intro y hy
      exact hlr_rel (n, _p, _q) (List.mem_append_right l.toList (List.mem_singleton_self _)) y hy

private lemma excTree_lookup_eq_some_iff_aux :
    ∀ (t : ExcTree), t.toList.Pairwise (fun a b ↦ a.1 < b.1) →
      ∀ (x : ℕ) (v : ℕ × ℕ), t.lookup x = some v ↔ (x, v.1, v.2) ∈ t.toList
  | .leaf, _, _, _ => by
    simp [ExcTree.lookup, ExcTree.toList]
  | .node n p q l r, hsorted, x, v => by
    obtain ⟨hl_lt, hr_gt, hl_pw, hr_pw⟩ := mem_toList_lt_of_sorted hsorted
    have ihl := excTree_lookup_eq_some_iff_aux l hl_pw x v
    have ihr := excTree_lookup_eq_some_iff_aux r hr_pw x v
    simp only [ExcTree.lookup, ExcTree.toList, List.mem_append, List.mem_singleton]
    by_cases hlt : x < n
    · simp only [hlt, ↓reduceIte, ihl]
      constructor
      · exact fun hx ↦ Or.inl (Or.inl hx)
      · rintro ((hx | hx) | hx)
        · exact hx
        · have : x = n := (Prod.mk.inj hx).1
          omega
        · have := hr_gt _ hx
          omega
    · by_cases heq : x = n
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact Or.inl (Or.inr rfl)
        · rintro ((hx | hx) | hx)
          · have := hl_lt _ hx
            omega
          · rcases Prod.mk.inj hx with ⟨_, hpq⟩
            rcases Prod.mk.inj hpq with ⟨h1, h2⟩
            exact Prod.ext h1.symm h2.symm
          · have := hr_gt _ hx
            omega
      · have hgt : n < x := by omega
        simp only [hlt, heq, ↓reduceIte, ihr]
        constructor
        · exact fun hx ↦ Or.inr hx
        · rintro ((hx | hx) | hx)
          · have := hl_lt _ hx
            omega
          · have : x = n := (Prod.mk.inj hx).1
            omega
          · exact hx

/-- Exact characterization of `excTree.lookup n = some (p, q)` via membership in `tableRows`. -/
theorem excTree_lookup_eq_some_iff {n p q : ℕ} :
    excTree.lookup n = some (p, q) ↔ (n, p, q) ∈ tableRows := by
  rw [← excTree_toList]
  have hsorted : excTree.toList.Pairwise (fun a b ↦ a.1 < b.1) := by
    rw [excTree_toList]
    exact tableRows_sorted
  exact excTree_lookup_eq_some_iff_aux excTree hsorted n (p, q)

/-- `n ∈ exceptionSet` holds if and only if `excTree.lookup n` succeeds. -/
theorem mem_exceptionSet_iff_lookup {n : ℕ} :
    n ∈ exceptionSet ↔ (excTree.lookup n).isSome := by
  rw [exceptionSet_def, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨k, p, q⟩, hmem, rfl⟩
    rw [excTree_lookup_eq_some_iff.mpr hmem]
    rfl
  · cases h : excTree.lookup n with
    | none => simp
    | some pq =>
      intro _
      exact ⟨(n, pq.1, pq.2), excTree_lookup_eq_some_iff.mp h, rfl⟩

/-- `excTree.lookup n = none` holds if and only if `n ∉ exceptionSet`. -/
theorem excTree_lookup_eq_none_iff {n : ℕ} :
    excTree.lookup n = none ↔ n ∉ exceptionSet := by
  rw [mem_exceptionSet_iff_lookup]
  cases excTree.lookup n <;> simp

private lemma triangular_even' (k : ℕ) : 2 ∣ k * (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma fastTriCeilLoop_eq (n : ℕ) (hn : 1 ≤ n) :
    ∀ fuel lo hi : ℕ, lo * (lo + 1) < 2 * n → 2 * n ≤ hi * (hi + 1) →
      fastTriCeilLoop n fuel lo hi = triCeil n
  | 0, _, _, _, _ => rfl
  | fuel + 1, lo, hi, hlo, hhi => by
    simp only [fastTriCeilLoop]
    by_cases hstop : hi ≤ lo + 1
    · simp only [hstop, ↓reduceIte]
      have hlo_lt_hi : lo < hi := by
        by_contra hle
        push Not at hle
        have := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
        omega
      have hhi_eq : hi = lo + 1 := by omega
      have hpos : 1 ≤ hi := by omega
      have h1 : (hi - 1) * hi < 2 * n := by
        simpa [hhi_eq] using hlo
      have h2 : (hi - 1) * hi / 2 < n := by
        have hev := Nat.mul_div_cancel' (triangular_even' (hi - 1))
        omega
      have h3 : n ≤ hi * (hi + 1) / 2 := by
        have hev := Nat.mul_div_cancel' (triangular_even' hi)
        omega
      exact ((triCeil_eq_iff hpos).mpr ⟨h2, h3⟩).symm
    · simp only [hstop, ↓reduceIte]
      set mid := (lo + hi) / 2
      by_cases hmid : 2 * n ≤ mid * (mid + 1)
      · simp only [hmid, ↓reduceIte]
        exact fastTriCeilLoop_eq n hn fuel lo mid hlo hmid
      · simp only [hmid, ↓reduceIte]
        exact fastTriCeilLoop_eq n hn fuel mid hi (by omega) hhi

/-- Equivalence `fastTriCeil n = triCeil n` for all `n : ℕ`. -/
theorem fastTriCeil_eq (n : ℕ) : fastTriCeil n = triCeil n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fastTriCeil]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    simp only [fastTriCeil, hn, ↓reduceIte]
    split_ifs with h1024
    · exact fastTriCeilLoop_eq n hn1 15 0 1024 (by omega) h1024
    · have htri : 2 * n ≤ n * (n + 1) := by
        cases n with
        | zero => omega
        | succ m => nlinarith
      exact fastTriCeilLoop_eq n hn1 15 0 n (by omega) htri

/-- Equivalence `fastTriDeficit n = triDeficit n` for all `n : ℕ`. -/
theorem fastTriDeficit_eq (n : ℕ) : fastTriDeficit n = triDeficit n := by
  rw [fastTriDeficit, triDeficit_def, fastTriCeil_eq]

private lemma predPQFuel_eq_of_le :
    ∀ n fuel : ℕ, n ≤ fuel → predPQFuel fuel n = predPQ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro fuel hle
    rcases eq_or_ne n 0 with rfl | hn
    · cases fuel with
      | zero => rfl
      | succ f =>
        have h0 : excTree.lookup 0 = some (0, 0) := by decide
        have hpred0 : predPQ 0 = (0, 0) := rfl
        rw [hpred0]
        simp [predPQFuel, h0]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have hpred : n = (n - 1) + 1 := by omega
      have hlt : triDeficit n < n := triDeficit_lt_self hn1
      have h1 : predPQFuel f (triDeficit n) = predPQ (triDeficit n) :=
        ih (triDeficit n) hlt f (by omega)
      have h2 : predPQFuel (n - 1) (triDeficit n) = predPQ (triDeficit n) :=
        ih (triDeficit n) hlt (n - 1) (by omega)
      rw [predPQ_def]
      conv_rhs => arg 1; rw [hpred]
      simp only [predPQFuel, hn, ↓reduceIte, fastTriDeficit_eq, fastTriCeil_eq]
      rw [h1, h2]

/-- Unfolding equation for `predPQ n` when `n` is in `tableRows`. -/
theorem predPQ_of_mem_tableRows {n p q : ℕ} (h : (n, p, q) ∈ tableRows) :
    predPQ n = (p, q) := by
  have hlook : excTree.lookup n = some (p, q) := excTree_lookup_eq_some_iff.mpr h
  rw [← predPQFuel_eq_of_le n (n + 1) (Nat.le_succ n)]
  simp [predPQFuel, hlook]

/-- Unfolding equation for `predP n` when `(n, p, q) ∈ tableRows`. -/
theorem predP_of_mem_tableRows {n p q : ℕ} (h : (n, p, q) ∈ tableRows) :
    predP n = p := by
  rw [predP_def, predPQ_of_mem_tableRows h]

/-- Unfolding equation for `predQ n` when `(n, p, q) ∈ tableRows`. -/
theorem predQ_of_mem_tableRows {n p q : ℕ} (h : (n, p, q) ∈ tableRows) :
    predQ n = q := by
  rw [predQ_def, predPQ_of_mem_tableRows h]

/-- Unfolding equation for `predPQ n` when `n ∉ exceptionSet`. -/
theorem predPQ_of_not_mem {n : ℕ} (hn : n ∉ exceptionSet) :
    predPQ n = (triCeil n + predQ (triDeficit n), 1 + triCeil n + predP (triDeficit n)) := by
  have hne0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ zero_mem_exceptionSet)
  have hlook : excTree.lookup n = none := excTree_lookup_eq_none_iff.mpr hn
  have h1 : predPQFuel n (triDeficit n) = predPQ (triDeficit n) :=
    predPQFuel_eq_of_le (triDeficit n) n (triDeficit_lt_self (Nat.pos_of_ne_zero hne0)).le
  rw [← predPQFuel_eq_of_le n (n + 1) (Nat.le_succ n)]
  simp only [predPQFuel, hlook, hne0, ↓reduceIte, fastTriDeficit_eq, fastTriCeil_eq, h1]
  rfl

/-- Recurrence equation `predP n = triCeil n + predQ (triDeficit n)` when `n ∉ exceptionSet`. -/
theorem predP_of_not_mem {n : ℕ} (hn : n ∉ exceptionSet) :
    predP n = triCeil n + predQ (triDeficit n) := by
  rw [predP_def, predPQ_of_not_mem hn]

/-- Recurrence equation `predQ n = 1 + triCeil n + predP (triDeficit n)` when `n ∉ exceptionSet`.
-/
theorem predQ_of_not_mem {n : ℕ} (hn : n ∉ exceptionSet) :
    predQ n = 1 + triCeil n + predP (triDeficit n) := by
  rw [predQ_def, predPQ_of_not_mem hn]

@[simp]
theorem predP_zero : predP 0 = 0 :=
  predP_of_mem_tableRows (p := 0) (q := 0) (by decide +kernel)

@[simp]
theorem predQ_zero : predQ 0 = 0 :=
  predQ_of_mem_tableRows (p := 0) (q := 0) (by decide +kernel)

@[simp]
theorem predP_one : predP 1 = 1 := by
  have h1 : 1 ∉ exceptionSet := by decide +kernel
  simp [predP_of_not_mem h1]

@[simp]
theorem predQ_one : predQ 1 = 2 := by
  have h1 : 1 ∉ exceptionSet := by decide +kernel
  simp [predQ_of_not_mem h1]

/-- Evaluation at `n = 0` for the predictors `predP` and `predQ`: `predP 0` satisfies
`predP 0 = triCeil 0 + predQ (triDeficit 0)`, whereas
`predQ 0 ≠ 1 + triCeil 0 + predP (triDeficit 0)`. -/
theorem tableRows_zero_p_eq :
    predP 0 = triCeil 0 + predQ (triDeficit 0) ∧
      predQ 0 ≠ 1 + triCeil 0 + predP (triDeficit 0) := by
  simp

/-! ### Complementary `σ` Lower Bound -/

private lemma triangular_natCast'' (m : ℕ) :
    ((m * (m + 1) / 2 : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) := by
  have h2 : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' (triangular_even' m)
  have hz : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
    exact_mod_cast h2
  omega

private lemma finite_of_le' {m : ℕ} {B : Set ℕ} (hB : ∀ z ∈ B, z ≤ m) : B.Finite :=
  (Finset.finite_toSet (Finset.range (m + 1))).subset fun z hz ↦ by
    simpa [Finset.mem_range, Nat.lt_succ_iff] using hB z hz

private lemma vol_insert_eq_add_of_not_mem' {S : Set ℕ} (hfin : S.Finite) {a : ℕ}
    (ha : a ∉ S) : vol (insert a S) = (a : ℕ∞) + vol S := by
  classical
  let s := hfin.toFinset
  have has : a ∉ s := fun h ↦ ha (hfin.mem_toFinset.mp h)
  have hcoe : ((insert a s : Finset ℕ) : Set ℕ) = insert a S := by
    rw [Finset.coe_insert, hfin.coe_toFinset]
  rw [← hcoe, vol_coe_finset, ← hfin.coe_toFinset, vol_coe_finset, Finset.sum_insert has]
  push_cast
  rfl

private lemma vol_erase_zero_eq {S : Set ℕ} : vol (S \ {0}) = vol S := by
  classical
  rw [vol_def, vol_def]
  refine le_antisymm (iSup₂_le fun s hs ↦ le_iSup₂_of_le s (hs.trans Set.sdiff_subset) le_rfl) ?_
  refine iSup₂_le fun s hs ↦ ?_
  have hs' : ((s.erase 0 : Finset ℕ) : Set ℕ) ⊆ S \ {0} := by
    intro z hz
    rw [Finset.mem_coe, Finset.mem_erase] at hz
    exact ⟨hs hz.2, Set.mem_singleton_iff.not.mpr hz.1⟩
  have hsum : ∑ z ∈ s, z = ∑ z ∈ s.erase 0, z := by
    by_cases h0 : 0 ∈ s
    · rw [← Finset.add_sum_erase s (fun z ↦ z) h0, zero_add]
    · rw [Finset.erase_eq_self.mpr h0]
  rw [hsum]
  exact le_iSup₂_of_le (s.erase 0) hs' le_rfl

/-- Complementary `σ` lower bound: for `2 ≤ m < n`,
`m + triCeil (n - m) ≤ σ(m(m+1)/2 - n; m - 1)`. -/
theorem triCeil_add_le_boundedMinComplPerMax {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    ((m + triCeil (n - m) : ℕ) : ℕ∞) ≤
      boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) := by
  classical
  by_cases hneg : (m * (m + 1) / 2 : ℤ) - n < 0
  · rw [boundedMinComplPerMax_eq_top_of_neg hneg]
    exact le_top
  · rw [boundedMinComplPerMax_def]
    refine le_iInf₂ fun A hle ↦ le_iInf₂ fun hkA hvol ↦ ?_
    set k : ℕ := m - 1
    have hk_cast : ((m : ℤ) - 1) = (k : ℤ) := by omega
    have hk_mem : k ∈ A := by
      rcases hkA with ⟨a, ha, hak⟩
      have : a = k := by omega
      rwa [← this]
    have hA_le : ∀ z ∈ A, z ≤ k := fun z hz ↦ by
      have := hle z hz
      omega
    have hle_tri : n ≤ m * (m + 1) / 2 := by
      rw [← triangular_natCast'' m] at hneg
      omega
    have hvol_cast : ((m * (m + 1) / 2 - n : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) - n := by
      rw [← triangular_natCast'' m]
      omega
    rw [← hvol_cast, volEqInt_natCast] at hvol
    have hk_le_vol : k ≤ m * (m + 1) / 2 - n := by
      have hsing := vol_mono (Set.singleton_subset_iff.mpr hk_mem)
      rw [vol_singleton, hvol, Nat.cast_le] at hsing
      exact hsing
    have hm3 : 3 ≤ m := by
      by_contra hlt
      have hm2 : m = 2 := by omega
      subst hm2
      simp [k] at hk_le_vol
      omega
    have hk2 : 2 ≤ k := by omega
    let B : Set ℕ := {z : ℕ | z ≤ k ∧ z ∉ A}
    have hB_le : ∀ z ∈ B, z ≤ k - 1 := by
      intro z hz
      rcases eq_or_ne z k with rfl | hne
      · exact absurd hk_mem hz.2
      · have := hz.1
        omega
    have hfinA : A.Finite := finite_of_le' hA_le
    have hfinB : B.Finite := finite_of_le' hB_le
    have hsB_sub : hfinB.toFinset ⊆ Finset.range (k + 1) := fun z hz ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (hfinB.mem_toFinset.mp hz).1
    have hsA_eq : Finset.range (k + 1) \ hfinB.toFinset = hfinA.toFinset := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_range, hfinB.mem_toFinset, hfinA.mem_toFinset, B,
        Set.mem_ofPred_eq, not_and, not_not]
      exact ⟨fun ⟨hzk, hz⟩ ↦ hz (Nat.lt_succ_iff.mp hzk),
        fun hz ↦ ⟨Nat.lt_succ_iff.mpr (hA_le z hz), fun _ ↦ hz⟩⟩
    have hsum_add : ∑ z ∈ hfinA.toFinset, z + ∑ z ∈ hfinB.toFinset, z = k * (k + 1) / 2 := by
      rw [← hsA_eq, Finset.sum_sdiff hsB_sub, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
    have hvolA_sum : ∑ z ∈ hfinA.toFinset, z = m * (m + 1) / 2 - n := by
      have h1 : ((m * (m + 1) / 2 - n : ℕ) : ℕ∞) = ((∑ z ∈ hfinA.toFinset, z : ℕ) : ℕ∞) := by
        calc
          ((m * (m + 1) / 2 - n : ℕ) : ℕ∞) = vol A := hvol.symm
          _ = vol (hfinA.toFinset : Set ℕ) := by rw [hfinA.coe_toFinset]
          _ = ((∑ z ∈ hfinA.toFinset, z : ℕ) : ℕ∞) := vol_coe_finset _
      exact (Nat.cast_injective h1).symm
    have htri_diff : k * (k + 1) / 2 + m = m * (m + 1) / 2 := by
      have hk1 : k + 1 = m := by omega
      have hev1 := Nat.mul_div_cancel' (triangular_even' k)
      have hev2 := Nat.mul_div_cancel' (triangular_even' m)
      have hmul : k * (k + 1) + 2 * m = m * (m + 1) := by
        rw [hk1]
        zify [show 1 ≤ m by omega]
        linear_combination (m : ℤ) * (by omega : (k : ℤ) + 1 = m)
      omega
    have hvolB_nat : ∑ z ∈ hfinB.toFinset, z = n - m := by omega
    have hvolB : vol B = ((n - m : ℕ) : ℕ∞) := by
      rw [← hfinB.coe_toFinset, vol_coe_finset, hvolB_nat]
    have hbd_sub : insert (k + 1) (boundary B \ {0}) ⊆ boundary Aᶜ := by
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | ⟨hzB, hz0⟩
      · refine ⟨fun hmem ↦ ?_, Or.inr (Or.inl ?_)⟩
        · have := hA_le (k + 1) hmem
          omega
        · simpa [Set.mem_compl_iff] using hk_mem
      · have hzpos : 1 ≤ z := Nat.pos_of_ne_zero (Set.mem_singleton_iff.not.mp hz0)
        rw [mem_boundary_iff] at hzB ⊢
        rcases hzB with ⟨⟨hzk, hznotA⟩, h0 | hpred | hsucc⟩
        · exact absurd h0 (Set.mem_singleton_iff.not.mp hz0)
        · refine ⟨hznotA, Or.inr (Or.inl ?_)⟩
          simp only [Set.mem_compl_iff, not_not]
          by_contra hnotA
          exact hpred ⟨(z - 1).le_of_eq rfl |>.trans (by omega), hnotA⟩
        · refine ⟨hznotA, Or.inr (Or.inr ?_)⟩
          simp only [Set.mem_compl_iff, not_not]
          by_contra hnotA
          have hzk1 : z ≤ k - 1 := hB_le z ⟨hzk, hznotA⟩
          exact hsucc ⟨by omega, hnotA⟩
    have hk1_not : k + 1 ∉ boundary B \ {0} := by
      rintro ⟨hmem, -⟩
      have := hB_le (k + 1) (boundary_subset B hmem)
      omega
    have hfin_bdB : (boundary B \ {0}).Finite := (hfinB.subset (boundary_subset B)).sdiff
    have hper_le : (m : ℕ∞) + per B ≤ per Aᶜ := by
      calc
        (m : ℕ∞) + per B = ((k + 1 : ℕ) : ℕ∞) + vol (boundary B \ {0}) := by
          rw [show k + 1 = m by omega, per_def, vol_erase_zero_eq]
        _ = vol (insert (k + 1) (boundary B \ {0})) :=
          (vol_insert_eq_add_of_not_mem' hfin_bdB hk1_not).symm
        _ ≤ per Aᶜ := vol_mono hbd_sub
    have hperB_ge : ((triCeil (n - m) : ℕ) : ℕ∞) ≤ per B := by
      have hmin := minPer_le_per hvolB
      have htri := triCeil_le_minPer (show 1 ≤ n - m by omega)
      exact (Nat.cast_le.mpr htri).trans hmin
    calc
      ((m + triCeil (n - m) : ℕ) : ℕ∞) = (m : ℕ∞) + ((triCeil (n - m) : ℕ) : ℕ∞) := by
        push_cast; rfl
      _ ≤ (m : ℕ∞) + per B := add_le_add_right hperB_ge _
      _ ≤ per Aᶜ := hper_le

/-- Lower bound `m ≤ σ(m(m+1)/2 - n; m - 1)` when `2 ≤ n ≤ m`. -/
theorem le_boundedMinComplPerMax_of_ge {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    (m : ℕ∞) ≤ boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) := by
  have hm2 : 2 ≤ m := hn.trans hnm
  have htri_ge : m + 1 ≤ m * (m + 1) / 2 := by
    have h2 : 2 * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) hm2
    exact (Nat.le_div_iff_mul_le Nat.zero_lt_two).mpr (by linarith)
  have hdiff_pos : 1 ≤ m * (m + 1) / 2 - n := by omega
  have hcast_diff : ((m * (m + 1) / 2 - n : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) - n := by
    rw [← triangular_natCast'' m]
    omega
  have hcast_k : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  have hpos := le_boundedMinComplPerMax_of_pos hdiff_pos (show 1 ≤ m - 1 by omega)
  rw [hcast_diff, hcast_k] at hpos
  have hm_eq : (m - 1 : ℕ∞) + 1 = (m : ℕ∞) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
  rwa [show ((m - 1 : ℕ) : ℕ∞) + 1 = (m : ℕ∞) from hm_eq] at hpos

/-- Lower bound `m ≤ σ(m(m+1)/2 - n; m - 1)` for all `n ≥ 2` and `m ≥ 2`. -/
theorem le_boundedMinComplPerMax_of_two_le {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (m : ℕ∞) ≤ boundedMinComplPerMax ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1) := by
  by_cases hmn : m < n
  · have hle : (m : ℕ∞) ≤ ((m + triCeil (n - m) : ℕ) : ℕ∞) := by
      exact_mod_cast Nat.le_add_right m _
    exact hle.trans (triCeil_add_le_boundedMinComplPerMax hm hmn)
  · exact le_boundedMinComplPerMax_of_ge hn (Nat.le_of_not_lt hmn)

/-! ### Base Verification for `0 ≤ n ≤ 29` -/

private lemma boundedMinComplPer_eq_top_of_neg' {n k : ℤ} (hn : n < 0) :
    boundedMinComplPer n k = ⊤ := by
  rw [boundedMinComplPer_def, eq_top_iff]
  exact le_iInf₂ fun _ _ ↦ le_iInf fun hvol ↦ absurd hvol (not_volEqInt_of_neg hn)

private lemma mem_range'_one {a len n : ℕ} :
    n ∈ List.range' a len ↔ a ≤ n ∧ n < a + len := by
  induction len generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.mem_cons, ih]
    omega

private lemma minPer_le_finset (A : Finset ℕ) {n b : ℕ} (hvol : ∑ z ∈ A, z = n)
    (hper : ∑ z ∈ finBoundary A, z ≤ b) : minPer n ≤ b := by
  have h1 : (minPer n : ℕ∞) ≤ (b : ℕ∞) := by
    calc
      (minPer n : ℕ∞) ≤ per (A : Set ℕ) := minPer_le_per (by rw [vol_coe_finset, hvol])
      _ = ((∑ z ∈ finBoundary A, z : ℕ) : ℕ∞) := per_coe_finset A
      _ ≤ (b : ℕ∞) := Nat.cast_le.mpr hper
  exact Nat.cast_le.mp h1

private lemma predQ_small_eq :
    (List.range' 2 28).all (fun n ↦ predQ n == 1 + fastTriCeil n + predP (fastTriDeficit n)) =
      true := by
  decide +kernel

private lemma predPQ_le_15_small :
    (List.range 30).all (fun n ↦ predP n ≤ 14 && predQ n ≤ 15) = true := by
  decide +kernel

private lemma exc_le_29_list :
    (tableRows.filter (fun r ↦ r.1 ≤ 29)).map Prod.fst = [0, 2, 4, 7, 8, 11, 16, 17, 29] := by
  decide +kernel

private def checkSmallStep (n m : ℕ) : Bool :=
  let r := m * (m + 1) / 2 - n
  let fn := fastTriCeil n
  if m < fn then true
  else
    let sigOk :=
      if m < n then predP n ≤ m + fastTriCeil (n - m)
      else predP n ≤ m
    let qOk :=
      if r == 0 then predP n ≤ m
      else if r < n then predP n ≤ m + predQ r
      else predP n ≤ m + fastTriCeil r + 1
    let pOk :=
      if r == 0 then predQ n ≤ 1 + m
      else if r < n then predQ n ≤ 1 + m + predP r
      else predQ n ≤ 1 + m + fastTriCeil r
    sigOk && qOk && pOk

private lemma checkSmallStep_chunk1 :
    ((List.range' 2 14).flatMap fun n ↦
      (List.range 15).map fun m ↦ (n, m)).all (fun p ↦ checkSmallStep p.1 p.2) = true := by
  decide +kernel

private lemma checkSmallStep_chunk2 :
    ((List.range' 16 14).flatMap fun n ↦
      (List.range 15).map fun m ↦ (n, m)).all (fun p ↦ checkSmallStep p.1 p.2) = true := by
  decide +kernel

private lemma checkSmallStep_valid {n m : ℕ} (hn2 : 2 ≤ n) (hn29 : n ≤ 29) (hm14 : m ≤ 14) :
    checkSmallStep n m = true := by
  by_cases hn16 : n < 16
  · have hmem : (n, m) ∈ (List.range' 2 14).flatMap fun n ↦ (List.range 15).map fun m ↦ (n, m) :=
      List.mem_flatMap.mpr ⟨n, mem_range'_one.mpr ⟨hn2, by omega⟩,
        List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩⟩
    exact of_decide_eq_true (List.all_eq_true.mp checkSmallStep_chunk1 (n, m) hmem)
  · have hmem : (n, m) ∈ (List.range' 16 14).flatMap fun n ↦ (List.range 15).map fun m ↦ (n, m) :=
      List.mem_flatMap.mpr ⟨n, mem_range'_one.mpr ⟨by omega, by omega⟩,
        List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩⟩
    exact of_decide_eq_true (List.all_eq_true.mp checkSmallStep_chunk2 (n, m) hmem)

private lemma checkSmallStep_unpack {n m : ℕ} (hn2 : 2 ≤ n) (hn29 : n ≤ 29)
    (hm14 : m ≤ 14) (hfm : triCeil n ≤ m) :
    ((m < n → predP n ≤ m + triCeil (n - m)) ∧ (n ≤ m → predP n ≤ m)) ∧
      ((m * (m + 1) / 2 - n = 0 → predP n ≤ m) ∧
        (1 ≤ m * (m + 1) / 2 - n → m * (m + 1) / 2 - n < n →
          predP n ≤ m + predQ (m * (m + 1) / 2 - n)) ∧
        (n ≤ m * (m + 1) / 2 - n → predP n ≤ m + triCeil (m * (m + 1) / 2 - n) + 1)) ∧
      ((m * (m + 1) / 2 - n = 0 → predQ n ≤ 1 + m) ∧
        (1 ≤ m * (m + 1) / 2 - n → m * (m + 1) / 2 - n < n →
          predQ n ≤ 1 + m + predP (m * (m + 1) / 2 - n)) ∧
        (n ≤ m * (m + 1) / 2 - n → predQ n ≤ 1 + m + triCeil (m * (m + 1) / 2 - n))) := by
  have hchk := checkSmallStep_valid hn2 hn29 hm14
  have hnotlt : ¬ m < triCeil n := Nat.not_lt.mpr hfm
  dsimp only [checkSmallStep] at hchk
  simp only [fastTriCeil_eq, hnotlt, ↓reduceIte, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hsig, hq⟩, hp⟩
  refine ⟨⟨fun hmn ↦ ?_, fun hnm ↦ ?_⟩,
    ⟨fun hr0 ↦ ?_, fun _ hrn ↦ ?_, fun hnr ↦ ?_⟩,
    ⟨fun hr0 ↦ ?_, fun _ hrn ↦ ?_, fun hnr ↦ ?_⟩⟩
  · simp only [hmn, ↓reduceIte, decide_eq_true_eq] at hsig
    exact hsig
  · simp only [Nat.not_lt.mpr hnm, ↓reduceIte, decide_eq_true_eq] at hsig
    exact hsig
  · simp only [hr0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hq
    exact hq
  · have hb : (m * (m + 1) / 2 - n == 0) = false := beq_false_of_ne (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hrn, decide_eq_true_eq] at hq
    exact hq
  · have hb : (m * (m + 1) / 2 - n == 0) = false := beq_false_of_ne (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.not_lt.mpr hnr, decide_eq_true_eq] at hq
    exact hq
  · simp only [hr0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hp
    exact hp
  · have hb : (m * (m + 1) / 2 - n == 0) = false := beq_false_of_ne (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hrn, decide_eq_true_eq] at hp
    exact hp
  · have hb : (m * (m + 1) / 2 - n == 0) = false := beq_false_of_ne (by omega)
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.not_lt.mpr hnr, decide_eq_true_eq] at hp
    exact hp

private lemma minPer_le_predP_of_le_29 {n : ℕ} (hn2 : 2 ≤ n) (hn29 : n ≤ 29)
    (ih : ∀ k < n, minPer k = predP k ∧ minComplPer k = predQ k) :
    minPer n ≤ predP n := by
  by_cases hexc : n ∈ exceptionSet
  · rcases eq_or_ne n 2 with rfl | hne2
    · rw [predP_of_mem_tableRows (p := 2) (q := 4) (by decide +kernel)]
      exact minPer_le_self 2
    · rcases eq_or_ne n 4 with rfl | hne4
      · rw [predP_of_mem_tableRows (p := 4) (q := 6) (by decide +kernel)]
        exact minPer_le_self 4
      · rcases eq_or_ne n 7 with rfl | hne7
        · rw [predP_of_mem_tableRows (p := 6) (q := 7) (by decide +kernel)]
          exact minPer_le_finset ({0, 1, 2, 4} : Finset ℕ) (by decide) (by decide)
        · rcases eq_or_ne n 8 with rfl | hne8
          · rw [predP_of_mem_tableRows (p := 7) (q := 7) (by decide +kernel)]
            exact minPer_le_finset ({0, 1, 2, 5} : Finset ℕ) (by decide) (by decide)
          · rcases eq_or_ne n 11 with rfl | hne11
            · rw [predP_of_mem_tableRows (p := 8) (q := 10) (by decide +kernel)]
              exact minPer_le_finset ({0, 1, 2, 3, 5} : Finset ℕ) (by decide) (by decide)
            · rcases eq_or_ne n 16 with rfl | hne16
              · rw [predP_of_mem_tableRows (p := 10) (q := 12) (by decide +kernel)]
                exact minPer_le_finset ({0, 1, 2, 3, 4, 6} : Finset ℕ) (by decide) (by decide)
              · rcases eq_or_ne n 17 with rfl | hne17
                · rw [predP_of_mem_tableRows (p := 11) (q := 11) (by decide +kernel)]
                  exact minPer_le_finset ({0, 1, 2, 3, 4, 7} : Finset ℕ) (by decide) (by decide)
                · have hn29' : n = 29 := by
                    rw [exceptionSet_def, List.mem_toFinset, List.mem_map] at hexc
                    obtain ⟨r, hr, rfl⟩ := hexc
                    have hmem : r.1 ∈ (tableRows.filter (fun r ↦ r.1 ≤ 29)).map Prod.fst :=
                      List.mem_map.mpr
                        ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true (by omega)⟩, rfl⟩
                    rw [exc_le_29_list] at hmem
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                    omega
                  subst hn29'
                  rw [predP_of_mem_tableRows (p := 14) (q := 15) (by decide +kernel)]
                  exact minPer_le_finset ({0, 1, 2, 3, 4, 5, 6, 8} : Finset ℕ)
                    (by decide) (by decide)
  · rw [predP_of_not_mem hexc, ← (ih (triDeficit n) (triDeficit_lt_self (by omega))).2]
    exact minPer_le_triCeil_add_minComplPer_triDeficit n

private lemma minComplPer_le_predQ_of_le_29 {n : ℕ} (hn2 : 2 ≤ n) (hn29 : n ≤ 29)
    (ih : ∀ k < n, minPer k = predP k ∧ minComplPer k = predQ k) :
    minComplPer n ≤ predQ n := by
  have hmem : n ∈ List.range' 2 28 := mem_range'_one.mpr ⟨hn2, by omega⟩
  have hq : predQ n = 1 + triCeil n + predP (triDeficit n) := by
    have h := of_decide_eq_true (List.all_eq_true.mp predQ_small_eq n hmem)
    simpa [fastTriCeil_eq, fastTriDeficit_eq] using h
  rw [hq, ← (ih (triDeficit n) (triDeficit_lt_self (by omega))).1]
  exact minComplPer_le_one_add_triCeil_add_minPer_triDeficit n

private lemma enat_sub_tri_cast (m n : ℕ) (h : triCeil n ≤ m) :
    ((m * (m + 1) / 2 - n : ℕ) : ℤ) = (m * (m + 1) / 2 : ℤ) - n := by
  have hle : n ≤ m * (m + 1) / 2 :=
    (le_triangular_triCeil n).trans (Nat.div_le_div_right (Nat.mul_le_mul h (by omega)))
  rw [← triangular_natCast'' m]
  omega

/-- Exactness `(P(n), Q(n)) = (predP n, predQ n)` for all `0 ≤ n ≤ 29`. -/
theorem pq_eq_predPQ_of_le_29 {n : ℕ} (hn : n ≤ 29) :
    minPer n = predP n ∧ minComplPer n = predQ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hne0
    · simp
    · rcases eq_or_ne n 1 with rfl | hne1
      · simp
      · have hn2 : 2 ≤ n := by omega
        have hn1 : 1 ≤ n := by omega
        have ih' : ∀ k < n, minPer k = predP k ∧ minComplPer k = predQ k :=
          fun k hk ↦ ih k hk (by omega)
        have hupP : minPer n ≤ predP n := minPer_le_predP_of_le_29 hn2 hn ih'
        have hupQ : minComplPer n ≤ predQ n := minComplPer_le_predQ_of_le_29 hn2 hn ih'
        have hle15 : predP n ≤ 14 ∧ predQ n ≤ 15 := by
          have hmem : n ∈ List.range 30 := List.mem_range.mpr (by omega)
          have h := List.all_eq_true.mp predPQ_le_15_small n hmem
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact h
        have hlowP : predP n ≤ minPer n := by
          rw [← Nat.cast_le (α := ℕ∞), minPer_eq_iInf_goodRec hn2]
          refine le_iInf₂ fun m hm1 ↦ ?_
          by_cases hlt_f : m < triCeil n
          · have hneg : (m * (m + 1) / 2 : ℤ) - n < 0 := by
              rw [← triangular_natCast'' m]
              have := lt_triCeil_iff.mp hlt_f
              omega
            rw [boundedMinComplPer_eq_top_of_neg' hneg, boundedMinComplPerMax_eq_top_of_neg hneg,
              add_top, min_self]
            exact le_top
          · have hfm : triCeil n ≤ m := Nat.le_of_not_lt hlt_f
            by_cases hm15 : 15 ≤ m
            · have hle_m : (predP n : ℕ∞) ≤ (m : ℕ∞) :=
                Nat.cast_le.mpr (hle15.1.trans (by omega : 14 ≤ m))
              refine le_min (hle_m.trans le_self_add) ?_
              exact hle_m.trans (le_boundedMinComplPerMax_of_two_le hn2 (by omega))
            · have hm14 : m ≤ 14 := by omega
              obtain ⟨hsig, hq, _⟩ := checkSmallStep_unpack hn2 hn hm14 hfm
              refine le_min ?_ ?_
              · set r := m * (m + 1) / 2 - n
                by_cases hr0 : r = 0
                · exact (Nat.cast_le.mpr (hq.1 hr0)).trans le_self_add
                · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
                  by_cases hrn : r < n
                  · have h1 : ((predP n : ℕ) : ℕ∞) ≤ (m : ℕ∞) + (minComplPer r : ℕ∞) := by
                      rw [(ih' r hrn).2]
                      exact Nat.cast_le.mpr (hq.2.1 hr1 hrn)
                    have hmin : (minComplPer r : ℕ∞) ≤
                        boundedMinComplPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 2) := by
                      rw [← enat_sub_tri_cast m n hfm]
                      exact minComplPer_le_boundedMinComplPer r ((m : ℤ) - 2)
                    exact h1.trans (add_le_add_right hmin _)
                  · have hnr : n ≤ r := Nat.le_of_not_lt hrn
                    have hm_lt : triCeil n < m := by
                      rcases eq_or_lt_of_le hfm with rfl | hgt
                      · have : r = triDeficit n := rfl
                        have := triDeficit_lt_triCeil hn1
                        have := triCeil_le_self n
                        omega
                      · exact hgt
                    exact (Nat.cast_le.mpr (hq.2.2 hnr)).trans (helperBound_q_nat hn1 hm_lt)
              · by_cases hmn : m < n
                · have hm2 : 2 ≤ m := by
                    by_contra hlt2
                    have hm1' : m = 1 := by omega
                    have htri1 : n ≤ 1 * 2 / 2 := triCeil_le_iff.mp (hm1' ▸ hfm)
                    omega
                  exact (Nat.cast_le.mpr (hsig.1 hmn)).trans
                    (triCeil_add_le_boundedMinComplPerMax hm2 hmn)
                · exact (Nat.cast_le.mpr (hsig.2 (Nat.le_of_not_lt hmn))).trans
                    (le_boundedMinComplPerMax_of_ge hn2 (by omega))
        have hlowQ : predQ n ≤ minComplPer n := by
          rw [← Nat.cast_le (α := ℕ∞), minComplPer_eq_iInf_goodRec hn2]
          let M := {m : ℕ // 1 ≤ m}
          have hM : Nonempty M := ⟨⟨1, le_rfl⟩⟩
          obtain ⟨⟨m0, hm0⟩, hm0_eq⟩ := ENat.exists_eq_iInf (fun m : M ↦
            ((m.1 : ℕ∞) + boundedMinPer ((m.1 * (m.1 + 1) / 2 : ℤ) - n) ((m.1 : ℤ) - 1)))
          have houter :
              (⨅ (m : ℕ) (_ : 1 ≤ m),
                ((m : ℕ∞) + boundedMinPer ((m * (m + 1) / 2 : ℤ) - n) ((m : ℤ) - 1))) =
                (m0 : ℕ∞) +
                  boundedMinPer ((m0 * (m0 + 1) / 2 : ℤ) - n) ((m0 : ℤ) - 1) := by
            refine le_antisymm (iInf₂_le m0 hm0) (le_iInf₂ fun k hk ↦ ?_)
            exact hm0_eq ▸ iInf_le (fun x : M ↦
              ((x.1 : ℕ∞) +
                boundedMinPer ((x.1 * (x.1 + 1) / 2 : ℤ) - n) ((x.1 : ℤ) - 1))) ⟨k, hk⟩
          rw [houter]
          by_cases hlt_f : m0 < triCeil n
          · have hneg : (m0 * (m0 + 1) / 2 : ℤ) - n < 0 := by
              rw [← triangular_natCast'' m0]
              have := lt_triCeil_iff.mp hlt_f
              omega
            rw [boundedMinPer_eq_top_of_neg hneg, add_top, add_top]
            exact le_top
          · have hfm : triCeil n ≤ m0 := Nat.le_of_not_lt hlt_f
            by_cases hm15 : 15 ≤ m0
            · have hle_m : (predQ n : ℕ∞) ≤ 1 + (m0 : ℕ∞) := by
                exact_mod_cast (by omega : predQ n ≤ 1 + m0)
              have hstep : 1 + (m0 : ℕ∞) ≤
                  1 + ((m0 : ℕ∞) +
                    boundedMinPer ((m0 * (m0 + 1) / 2 : ℤ) - n) ((m0 : ℤ) - 1)) :=
                add_le_add_right le_self_add _
              exact hle_m.trans hstep
            · have hm14 : m0 ≤ 14 := by omega
              obtain ⟨_, _, hp⟩ := checkSmallStep_unpack hn2 hn hm14 hfm
              set r := m0 * (m0 + 1) / 2 - n
              by_cases hr0 : r = 0
              · have hle_m : (predQ n : ℕ∞) ≤ 1 + (m0 : ℕ∞) := by
                  exact_mod_cast hp.1 hr0
                have hstep : 1 + (m0 : ℕ∞) ≤
                    1 + ((m0 : ℕ∞) +
                      boundedMinPer ((m0 * (m0 + 1) / 2 : ℤ) - n) ((m0 : ℤ) - 1)) :=
                  add_le_add_right le_self_add _
                exact hle_m.trans hstep
              · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
                by_cases hrn : r < n
                · have hle_p : (predQ n : ℕ∞) ≤ 1 + ((m0 : ℕ∞) + (minPer r : ℕ∞)) := by
                    rw [(ih' r hrn).1]
                    exact_mod_cast (by have := hp.2.1 hr1 hrn; omega : predQ n ≤ 1 + (m0 + predP r))
                  have hmin : (minPer r : ℕ∞) ≤
                      boundedMinPer ((m0 * (m0 + 1) / 2 : ℤ) - n) ((m0 : ℤ) - 1) := by
                    rw [← enat_sub_tri_cast m0 n hfm]
                    exact minPer_le_boundedMinPer r ((m0 : ℤ) - 1)
                  exact hle_p.trans (add_le_add_right (add_le_add_right hmin _) _)
                · have hnr : n ≤ r := Nat.le_of_not_lt hrn
                  have hm_lt : triCeil n < m0 := by
                    rcases eq_or_lt_of_le hfm with rfl | hgt
                    · have : r = triDeficit n := rfl
                      have := triDeficit_lt_triCeil hn1
                      have := triCeil_le_self n
                      omega
                    · exact hgt
                  have h1 : (predQ n : ℕ∞) ≤ 1 + ((m0 + triCeil r : ℕ) : ℕ∞) := by
                    exact_mod_cast (by have := hp.2.2 hnr; omega : predQ n ≤ 1 + (m0 + triCeil r))
                  exact h1.trans (add_le_add_right (helperBound_p_nat hn1 hm_lt) _)
        exact ⟨le_antisymm hupP hlowP, le_antisymm hupQ hlowQ⟩

end

end Papers.arxiv_1202_1331
