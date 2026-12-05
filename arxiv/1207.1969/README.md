# On the Existence of 3-Way *k*-Homogeneous Latin Trades (`arXiv:1207.1969v1`)

Lean 4 formalization of every compiled definition, algorithm, lemma, proposition, theorem,
corollary, figure construction, and example of `arXiv:1207.1969v1`, proved completely under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms or
megatheorems.

## Formalization Notes

The notes below record two statement discrepancies encountered when formalizing the compiled TeX source
`main.tex` of Behrooz Bagheri Gh., Diane Donovan, and E. S. Mahmoodian,
*On the existence of 3-way k-homogeneous Latin trades*, `arXiv:1207.1969v1`
(https://arxiv.org/abs/1207.1969, submitted 2012-07-09; CC BY 3.0), together with the corresponding
repaired Lean 4 statements and counterexamples on canonical carriers satisfying all standing
assumptions of the paper.

---

### 1. Algorithm 1 (`\label{base-algorithm}`, `main.tex` lines 219–231, `arXiv:1207.1969v1`)

- **Source statement**: For a candidate base row
  $B = \{(a_1, a_2, \ldots, a_\mu)_{c_l} \mid 1 \le l \le k\}$ with entries in $\{1, \ldots, m\}$,
  Algorithm 1 defines the symbol sets
  $\mathcal{R}_{T_r}^1 = \{a_r \mid (a_1, \ldots, a_\mu)_{c_l} \in B\}$ and
  $\mathcal{C}_{T_r}^m = \{a_r - c_l \pmod m \mid (a_1, \ldots, a_\mu)_{c_l} \in B\}$ and states
  that conditions (i) columnwise distinctness of $a_1, \ldots, a_\mu$, (ii) distinctness of the
  column offsets $c_l$, (iii) $\mathcal{R}_{T_1}^1 = \cdots = \mathcal{R}_{T_\mu}^1$, and
  (iv) $\mathcal{C}_{T_1}^m = \cdots = \mathcal{C}_{T_\mu}^m$ suffice for $B$ to generate a
  circulant $(\mu, k, m)$ Latin trade.
- **Note**: Because $\mathcal{R}_{T_r}^1$ and $\mathcal{C}_{T_r}^m$ are set-valued rather
  than multiset-valued, equality of these sets across $1 \le r \le \mu$ does not force
  $|\mathcal{R}_{T_1}^1| = k$ or $|\mathcal{C}_{T_1}^m| = k$. Without injectivity of
  $l \mapsto a_{1, l}$ and $l \mapsto a_{1, l} - c_l \pmod m$ in at least one component, repeated
  symbols can occur in the same row or column of $T_r$, violating the partial Latin square axiom.
  Every concrete base row used later in the paper satisfies both injectivity conditions.
- **Counterexample (`1 ≤ μ ≤ k ≤ m`)**: For $\mu = 2$, $k = 4$, $m = 4$ (`ZMod 4`),
  `col = ![0, 1, 2, 3]` and `sym = ![![0, 2, 1, 0], ![1, 0, 2, 2]]` satisfy conditions (i)–(iv)
  (with common row symbol set $\{0, 1, 2\}$ and common difference set $\{0, 1, 3\}$), yet
  `circulantTrade col sym 0` repeats symbol `0` in row `0` (at columns `0` and `3`) and is neither
  a partial Latin square nor a Latin trade; proved in
  `Papers.arxiv_1207_1969.algorithmOne_without_inj_counterexample`
  (`Papers/arxiv_1207_1969/CirculantBaseRows.lean`).
- **Formalized statement**: `Papers.arxiv_1207_1969.baseAlgorithm_suff` includes
  `Function.Injective (sym r₀)` and `Function.Injective fun l ↦ sym r₀ l - col l` for a reference
  component `r₀ : Fin μ`.

---

### 2. Theorem 1 (`\label{main}`, `main.tex` lines 282–300, bullets 6 and 7, `arXiv:1207.1969v1`)

- **Source statement**: Theorem 1 states *"All $(3, k, m)$ Latin trades $(m \ge k \ge 3)$ exist,
  for ..."*, where the sixth bullet reads *"$m$ a multiple of $5$, except possibly for $m = 30$"*
  and the seventh bullet reads *"$m$ a multiple of $7$, except possibly for $m = 42$ and
  $(3, 4, 7)$"*.
- **Note**: The opening quantifier $m \ge k \ge 3$ includes $k = 3$ in both bullets, whereas
  the section theorems establishing those two families — Theorem 13 (`\label{5m}`, lines 1047–1050)
  and Theorem 14 (`\label{7m}`, lines 1093–1096) — explicitly assume $4 \le k \le m$ and
  $5 \le k \le m$, respectively (with $k = 4$, $m = 7l$, $l \ge 2$, $l \ne 6$ covered by
  Proposition 1). By Corollary 1 (`\label{khom}`, lines 363–366), a $(3, 3, m)$ Latin trade exists
  if and only if $3 \mid m$; hence when $k = 3$ and $3 \nmid m$, no $(3, 3, m)$ Latin trade exists.
- **Counterexamples (`3 = μ ≤ k ≤ m`)**: For $(k, m) = (3, 5)$ and $(k, m) = (3, 7)$, all hypotheses
  of bullets 6 and 7 under $m \ge k \ge 3$ hold ($5$ is a multiple of $5$ distinct from $30$; $7$ is
  a multiple of $7$ distinct from $42$ and $(3, 7) \ne (4, 7)$), yet neither $(3, 3, 5)$ nor
  $(3, 3, 7)$ exists because $3 \nmid 5$ and $3 \nmid 7$; proved in
  `Papers.arxiv_1207_1969.not_exists_trade_three_three_five` and
  `Papers.arxiv_1207_1969.not_exists_trade_three_three_seven`
  (`Papers/arxiv_1207_1969/GeneralCases.lean`).
- **Formalized statement**: `Papers.arxiv_1207_1969.main_theorem` adds the minimal boundary guard
  `(k = 3 → 3 ∣ m)` to the multiple-of-$5$ and multiple-of-$7$ clauses, covering both $k = 3$ when
  $3 \mid m$ (via Corollary 1) and every $4 \le k \le m$ (via Theorem 13, Proposition 1, and
  Theorem 14).

## Source & Attribution

- **Title**: *On the existence of 3-way k-homogeneous Latin trades*
- **Author(s)**: Behrooz Bagheri Gh., Diane Donovan, E. S. Mahmoodian
- **Copyright**: Copyright © 2012 Behrooz Bagheri Gh., Diane Donovan, E. S. Mahmoodian (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1207.1969 (`arXiv:1207.1969v1`, submitted 2012-07-09); arXiv math.CO (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All declarations in this formalization live inside `namespace Papers.arxiv_1207_1969` and are
stated on the canonical shared Latin square and Latin trade carriers in
`PaperLib.Combinatorics.LatinSquare` (`LatinSquare`, `IsPartialLatinSquare`, `LatinTrade.IsLatinTrade`,
`LatinTrade.IsHomogeneousLatinTrade`, `LatinTrade.ExistsHomogeneousLatinTrade`,
`LatinTrade.circulantTrade`, `LatinTrade.HasIntercalatePartition`, `LatinSquare.ExistsMols`,
`LatinSquare.ExistsIdempotentMols`).

- **Axiomatic foundation**: Proved unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`), with all cited background results — existence of two
  orthogonal Latin squares of every order $l \notin \{2, 6\}$ (`exists_orthogonal_latinSquare_of_ne_two_ne_six`),
  existence of `(3, k, k + 1)` trades from `3`-orthomorphisms for odd $k \ge 9$
  (`existsHomogeneousLatinTrade_three_pred_odd`), and existence of $k$-homogeneous Latin bitrades
  (`existsHomogeneousLatinTrade_two_of_le`, `existsHomogeneousLatinTrade_two_two_of_even`) — proved
  constructively in `PaperLib/Combinatorics/LatinSquare/`.
- **Self-contained proof of Proposition 3 (`¬ ExistsHomogeneousLatinTrade 3 4 7`)**: Whereas the
  source paper reduces Proposition 3 to an external computer depth-first search over $36 \times 3$
  configurations (and tacitly assumes all four cells of the missing-$1$ transversal $\tau$ are
  empty), `NonExistenceFourSixSeven.lean` (built on `NonExistenceSetup.lean`) gives a complete,
  search-free combinatorial proof handling both permissible counts $t \in \{0, 1\}$ of filled cells
  along $\tau$.
- **Standing Section 1 conventions & statement repairs**: Section 1's standing conventions for a
  $\mu$-way $k$-homogeneous Latin trade ($1 \le \mu$ and $\mu \le k$, `main.tex` lines 136–154) are
  made explicit as `0 < μ` / `1 ≤ μ` in Theorem 5 and Corollary 1 and `μ ≤ k` in Theorem 8. In
  Theorem 9 (`k = 10` and `k = 12`), the proof also supplies the `l = k + 1` base cases (`l = 11`
  and `l = 13`) needed by Theorem 8 via Theorems 3 and 4. Two statement discrepancies (Algorithm 1's
  set-equality conditions and Theorem 1's $k = 3$ boundary in bullets 6 and 7) are documented with
  counterexamples in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_1207_1969.lean`](Papers/arxiv_1207_1969/): Umbrella module re-exporting all paper modules.
- [`Papers/arxiv_1207_1969/CirculantBaseRows.lean`](Papers/arxiv_1207_1969/CirculantBaseRows.lean): Section 1 —
  Figure 1 `(3, 5, 7)` circulant trade, repaired Algorithm 1 and counterexample, boolean-verified
  3-way circulant base-row checkers (`checkBaseRowMod`, `checkBaseRowUnbounded`), Lemma 1, and
  Figure 2 `3`-intercalate.
- [`Papers/arxiv_1207_1969/IntercalatePartition.lean`](Papers/arxiv_1207_1969/IntercalatePartition.lean): Section 2 —
  Theorem 5 (`isHomogeneousLatinTrade_hasIntercalatePartition`, `exists_intercalate_partition`,
  `hasIntercalatePartition_figTwoIntercalate`) and Corollary 1 (`exists_trade_mu_mu_m_iff`).
- [`Papers/arxiv_1207_1969/GeneralConstructions.lean`](Papers/arxiv_1207_1969/GeneralConstructions.lean): Section 2 —
  re-exports `CirculantBaseRows` and `IntercalatePartition`, and proves Theorems 2–4 and 6–8 with
  Corollaries 2–4.
- [`Papers/arxiv_1207_1969/NonExistenceSetup.lean`](Papers/arxiv_1207_1969/NonExistenceSetup.lean): Section 3.1
  normalization, transposition, and block-counting helpers supporting Propositions 2 and 3.
- [`Papers/arxiv_1207_1969/NonExistenceFourSixSeven.lean`](Papers/arxiv_1207_1969/NonExistenceFourSixSeven.lean):
  Section 3.1 non-existence proofs — Propositions 2 and 3 showing that neither a `(3, 4, 6)` nor a
  `(3, 4, 7)` homogeneous Latin trade exists.
- [`Papers/arxiv_1207_1969/SmallEvenOrders.lean`](Papers/arxiv_1207_1969/SmallEvenOrders.lean): Section 3.1 existence
  proofs — Proposition 1 (`k = 4`) and Theorem 9 (`k ∈ {6, 8, 10, 12}`).
- [`Papers/arxiv_1207_1969/SmallOddOrders.lean`](Papers/arxiv_1207_1969/SmallOddOrders.lean): Section 3.2 existence
  proofs — Proposition 4 (`k = 5`), Theorem 10 (`k ∈ {7, 9, 11, 13}`), and Theorem 11 (`k = 15`).
- [`Papers/arxiv_1207_1969/GeneralCases.lean`](Papers/arxiv_1207_1969/GeneralCases.lean): Section 3.3 general families and
  Main Theorem — Theorem 12 (`(3, m - 2, m)` for `m ≡ 1 (mod 6)`, `m ≥ 7`), Example 1
  (`(3, 11, 13)`), Theorem 13 (`m = 5l`), Theorem 14 (`m = 7l`), amended Theorem 1
  (`main_theorem`), and `(3, 3, 5)` / `(3, 3, 7)` non-existence counterexamples.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_1207_1969` | Module |
|:--- |:--- |:--- |
| Figure 1 (`\label{circulant}`, L161–214) | `figOneCol`, `figOneSym`, `figOneTrade`, `figOneTrade_eq_figureOne`, `isHomogeneousLatinTrade_figOneTrade`, `exists_trade_three_five_seven_figOne` | `CirculantBaseRows` |
| Algorithm 1 (`\label{base-algorithm}`, L219–231) | `baseAlgorithm_suff`, `algorithmOne_without_inj_counterexample` | `CirculantBaseRows` |
| Lemma 1 (`\label{k,k}`, L234–241) | `exists_trade_k_k` | `CirculantBaseRows` |
| Figure 2 (`\label{3x3}`, L251–266) | `figTwoIntercalate`, `isHomogeneousLatinTrade_figTwoIntercalate`, `exists_trade_three_three_three_figTwo` | `CirculantBaseRows` |
| Theorem 1 (`\label{main}`, L282–300) | `main_theorem`, `not_exists_trade_three_three_five`, `not_exists_trade_three_three_seven` | `GeneralCases` |
| Theorem 2 (`\label{sum}`, L305–320) | `exists_trade_sum` | `GeneralConstructions` |
| Theorem 3 (`\label{k(k+1)}`, L322–331) | `exists_trade_k_k_add_one_of_mols` | `GeneralConstructions` |
| Theorem 4 (`\label{k+1}`, L339–341) | `exists_trade_three_k_k_add_one` | `GeneralConstructions` |
| Theorem 5 (`\label{intercalate}`, L343–360) | `isHomogeneousLatinTrade_hasIntercalatePartition`, `exists_intercalate_partition`, `hasIntercalatePartition_figTwoIntercalate` | `IntercalatePartition` |
| Corollary 1 (`\label{khom}`, L363–366) | `exists_trade_mu_mu_m_iff` | `IntercalatePartition` |
| Theorem 6 (`\label{m_1m_2}`, L370–392) | `exists_trade_kronecker` | `GeneralConstructions` |
| Corollary 2 (`\label{4-way}`, L394–405) | `exists_trade_four_way` | `GeneralConstructions` |
| Theorem 7 (`\label{k(rm+sn)}`, L407–437) | `exists_trade_add`, `exists_trade_mul_add_mul` | `GeneralConstructions` |
| Corollary 3 (`\label{k^2}`, L440–448) | `exists_trade_sq_le_of_mols` | `GeneralConstructions` |
| Corollary 4 (L454–457) | `exists_trade_three_sq_le` | `GeneralConstructions` |
| Theorem 8 (`\label{2k-1}`, L462–471) | `exists_trade_of_range` | `GeneralConstructions` |
| Proposition 1 (L489–501) | `exists_trade_three_four` | `SmallEvenOrders` |
| Proposition 2 (`\label{(3,4,6)}`, L503–641) | `not_exists_trade_three_four_six` | `NonExistenceFourSixSeven` |
| Proposition 3 (`\label{(3,4,7)}`, L643–806) | `not_exists_trade_three_four_seven` | `NonExistenceFourSixSeven` |
| Theorem 9 (`\label{6,8,9,10,12}`, L812–913) | `exists_trade_three_even_small` | `SmallEvenOrders` |
| Proposition 4 (`\label{5}`, L919–947) | `exists_trade_three_five` | `SmallOddOrders` |
| Theorem 10 (`\label{7,9,11,13}`, L948–989) | `exists_trade_three_odd_small` | `SmallOddOrders` |
| Theorem 11 (`\label{15}`, L991–1013) | `exists_trade_three_fifteen` | `SmallOddOrders` |
| Theorem 12 (`\label{m-2}`, L1019–1034) | `exists_trade_three_sub_two` | `GeneralCases` |
| Example 1 (L1037–1044) | `exOneBaseRow`, `exists_trade_three_eleven_thirteen_ex` | `GeneralCases` |
| Theorem 13 (`\label{5m}`, L1047–1089) | `exists_trade_three_five_mul` | `GeneralCases` |
| Theorem 14 (`\label{7m}`, L1093–1142) | `exists_trade_three_seven_mul` | `GeneralCases` |
