# A New Fixed Point Theorem for Non-expansive Mappings and Its Application (`arXiv:1208.0979v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chunyan Yang, *A New Fixed Point Theorem for Non-expansive Mappings and Its Application* (`arXiv:1208.0979v1`, submitted 2012-08-05), proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

## Scope

- **Formalized source**: `main.tex` (`arXiv:1208.0979v1`).
- **Namespace**: All declarations live inside `namespace Papers.arxiv_1208_0979` across the five concrete modules under `Papers/arxiv_1208_0979/` (no umbrella module).

## Module Overview

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_1208_0979/ContractionAndContinuousFredholm.lean` | Theorems 1.1, 1.2 | `banach_fixed_point`, `continuous_fredholm_integral_eq_existsUnique`, `continuous_fredholm_intervalIntegral_existsUnique`, `continuous_fredholm_intervalIntegral_ambient_existsUnique` |
| `Papers/arxiv_1208_0979/KKMAndMonotone.lean` | Definitions 2.1–2.3, Theorems 2.1, 2.2 | `IsKKMMap`, `kkm_simplex_theorem`, `fkkm_weakCompact`, `IsSemiContinuousAt`, `IsSemiContinuousOn`, `IsMonotoneOn`, `isMonotoneOn_iff_isDualMonotone_extend` |
| `Papers/arxiv_1208_0979/NonexpansiveFixedPoint.lean` | Lemmas 3.1–3.3, Section 4, Theorem 1.3 | `minty_ineq_iff`, `isKKMMapOn_mintyMonotoneSet`, `exists_minty_variational_solution`, `hilbert_nonexpansive_fixed_point`, `hilbert_nonexpansive_fixed_point_mapsTo` |
| `Papers/arxiv_1208_0979/L2IntegralEquation.lean` | Section 5, Theorem 1.4 | `norm_fredholmAffineL2_sub_le`, `mapsTo_closedBall_fredholmAffineL2_of_eq_zero`, `mapsTo_closedBall_fredholmAffineL2_of_ne_zero`, `l2_fredholm_integral_eq_exists_lp`, `l2_fredholm_integral_eq_exists`, `l2_fredholm_integral_eq_exists_pointwise` |
| `Papers/arxiv_1208_0979/ErrataCounterexamples.lean` | Counterexamples for `## Formalization Notes` | `erratum_thm1_1_empty_space`, `erratum_lem3_3_empty_subset`, `erratum_thm1_3_empty_subset`, `erratum_thm1_4_missing_sqrt_nonzero_f`, `erratum_thm1_4_missing_sqrt_zero_f`, `erratum_def2_1_index_start_one`, `erratum_thm2_2_non_separating_dual` |

## Statement Mapping

All 12 numbered definitions, lemmas, and theorems in `main.tex` (formatted in the source manuscript as bold paragraph blocks without theorem environments or label tags) correspond 1-to-1 to the declarations below:

| Source Item | Compiled Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Theorem 1.1 (Banach fixed-point theorem) | `main.tex:71–75` | `Papers.arxiv_1208_0979.banach_fixed_point` |
| Theorem 1.2 (Continuous linear Fredholm equation) | `main.tex:79–91` | `Papers.arxiv_1208_0979.continuous_fredholm_integral_eq_existsUnique`, `Papers.arxiv_1208_0979.continuous_fredholm_intervalIntegral_existsUnique`, `Papers.arxiv_1208_0979.continuous_fredholm_intervalIntegral_ambient_existsUnique` |
| Theorem 1.3 (Hilbert-space non-expansive fixed point) | `main.tex:94–96` | `Papers.arxiv_1208_0979.hilbert_nonexpansive_fixed_point`, `Papers.arxiv_1208_0979.hilbert_nonexpansive_fixed_point_mapsTo` |
| Theorem 1.4 ($L^2[a,b]$ linear Fredholm equation) | `main.tex:103–115` | `Papers.arxiv_1208_0979.l2_fredholm_integral_eq_exists`, `Papers.arxiv_1208_0979.l2_fredholm_integral_eq_exists_lp`, `Papers.arxiv_1208_0979.l2_fredholm_integral_eq_exists_pointwise` |
| Definition 2.1 (KKM mapping) | `main.tex:121–123` | `Papers.arxiv_1208_0979.IsKKMMap` |
| Theorem 2.1 (Finite-dimensional KKM theorem) | `main.tex:124–129` | `Papers.arxiv_1208_0979.kkm_simplex_theorem`, `Papers.arxiv_1208_0979.kkm_simplex_theorem_nonempty`, `Papers.arxiv_1208_0979.kkm_simplex_theorem_pi`, `Papers.arxiv_1208_0979.kkm_simplex_theorem_pi_nonempty` |
| Theorem 2.2 (Fan–KKM weak-compactness theorem) | `main.tex:131` | `Papers.arxiv_1208_0979.fkkm_weakCompact`, `Papers.arxiv_1208_0979.fkkm_weakCompact_of_isKKMMap`, `Papers.arxiv_1208_0979.fkkm_weakClosed_one_weakCompact` |
| Definition 2.2 (Ray semicontinuity / hemicontinuity) | `main.tex:132` | `Papers.arxiv_1208_0979.IsSemiContinuousOn`, `Papers.arxiv_1208_0979.IsSemiContinuousAt`, `Papers.arxiv_1208_0979.IsWeakSemiContinuousOn`, `Papers.arxiv_1208_0979.IsWeakSemiContinuousAt` |
| Definition 2.3 (Monotonicity) | `main.tex:133` | `Papers.arxiv_1208_0979.IsMonotoneOn`, `Papers.arxiv_1208_0979.isDualMonotone_iff_paper` |
| Lemma 3.1 (Minty variational equivalence) | `main.tex:138–140` | `Papers.arxiv_1208_0979.minty_ineq_iff`, `Papers.arxiv_1208_0979.minty_ineq_iff_total` |
| Lemma 3.2 (KKM property of Minty sets) | `main.tex:157–158` | `Papers.arxiv_1208_0979.isKKMMapOn_mintyMonotoneSet`, `Papers.arxiv_1208_0979.isKKMMap_mintyMonotoneSet` |
| Lemma 3.3 (Minty variational solution existence) | `main.tex:173` | `Papers.arxiv_1208_0979.exists_minty_variational_solution` |

## Mathematical Summary & Source Repairs

The formalization follows the paper's KKM–Minty proof strategy step by step:

1. **KKM and Fan–KKM Intersection Theorems**: Connects closed-convex-hull KKM coverings (`IsKKMMap`) to `IsKKMMapOn`, proves the simplex KKM theorem (`kkm_simplex_theorem`), and establishes the Fan–KKM weak-compactness intersection theorem (`fkkm_weakCompact`) on Hausdorff locally convex spaces with separating continuous dual.
2. **Minty Variational Inequalities**: Proves Minty's equivalence between strong and weak variational inequalities for monotone hemicontinuous operators on convex sets (`minty_ineq_iff`, Lemma 3.1), shows the Minty sets form a KKM correspondence (`isKKMMapOn_mintyMonotoneSet`, Lemma 3.2), and applies weak compactness of closed bounded convex subsets of a Hilbert space together with Fan–KKM to obtain a variational solution (`exists_minty_variational_solution`, Lemma 3.3).
3. **Non-expansive Fixed Points in Hilbert Spaces**: Applies Lemma 3.3 to $L = I - A$ to prove that every non-expansive self-map $A : M \to M$ on a nonempty bounded closed convex subset $M$ of a real Hilbert space $H$ has a fixed point (`hilbert_nonexpansive_fixed_point`, Theorem 1.3).
4. **Linear Fredholm Equations in $L^2([a, b])$**: Bounds the affine Hilbert–Schmidt integral operator $A(u)(x) = \lambda \int_a^b K(x, y) u(y)\,dy + f(x)$ on $L^2([a, b], \mathbb{R})$ by $|\lambda| \|K\|_{L^2}$, constructs an invariant closed ball $M = \overline{B}(0, r)$, and applies Theorem 1.3 to obtain an $L^2([a, b])$ solution (`l2_fredholm_integral_eq_exists`; and, under Theorem 1.4(2)'s pointwise slice regularity $K(x, \cdot) \in L^2([a, b])$ for every $x \in [a, b]$, an interval-integrable everywhere-pointwise representative `l2_fredholm_integral_eq_exists_pointwise`).

Several omitted hypotheses and formula typos in `arXiv:1208.0979v1` (nonemptiness of $X$ and $M$, dual separation in Theorem 2.2, the lower index $i = 0$ in Definition 2.1, and the square root on $\int_a^b \int_a^b |K(x, y)|^2\,dx\,dy$ in Theorem 1.4(3)) are amended in the main statements and accompanied by formal counterexamples in `Papers/arxiv_1208_0979/ErrataCounterexamples.lean`; see `## Formalization Notes` for details.

## Formalization Notes

The notes below record mathematical hypotheses and typographical discrepancies identified while formalizing Chunyan Yang, *A New Fixed Point Theorem for Non-expansive Mappings and Its Application* (`arXiv:1208.0979v1`, compiled source `main.tex`), together with the corresponding repairs and machine-checked counterexamples in `Papers/arxiv_1208_0979/ErrataCounterexamples.lean`.

### 1. Omitted Nonemptiness Hypothesis in Theorem 1.1 (`main.tex:71–75`)

- **Compiled source statement**: Theorem 1.1 states that if $(X, d)$ is a complete metric space and $A : X \to X$ is a contraction ($d(Ax, Ay) \le k d(x, y)$ with $0 \le k < 1$), then there is a unique fixed point $x^* \in X$.
- **Note**: When $X = \varnothing$, $(X, d)$ is vacuously a complete metric space and the empty map satisfies the contraction inequality, yet no fixed point exists.
- **Counterexample and formalization**: `erratum_thm1_1_empty_space` exhibits $X = \varnothing \subseteq \mathbb{R}$ as a complete metric space where `id` is a $\frac{1}{2}$-contraction with no fixed point. Theorem 1.1 (`banach_fixed_point`) includes `[Nonempty X]`.

### 2. Omitted Nonemptiness Hypothesis in Lemma 3.3 and Theorem 1.3 (`main.tex:94–96, 173`)

- **Compiled source statement**: Theorem 1.3 and Lemma 3.3 assume "$M$ be a bounded closed convex subset of Hilbert space $H$" without requiring $M \neq \varnothing$.
- **Note**: The empty set $M = \varnothing \subseteq H$ is bounded, closed, and convex in every Hilbert space $H$, and the empty map $A : \varnothing \to \varnothing$ is non-expansive, yet $M$ contains neither a variational inequality solution nor a fixed point.
- **Counterexample and formalization**: `erratum_lem3_3_empty_subset` and `erratum_thm1_3_empty_subset` verify that $M = \varnothing$ satisfies all hypotheses except nonemptiness while the conclusions fail. Both `exists_minty_variational_solution` and `hilbert_nonexpansive_fixed_point` include `hM_ne : M.Nonempty`.

### 3. Missing Square Root on the Hilbert–Schmidt Integral in Theorem 1.4(3) (`main.tex:112–114`)

- **Compiled source statement**: Hypothesis (3) of Theorem 1.4 writes:
  $$|\lambda| \int_a^b \int_a^b |K(x, y)|^2\,dx\,dy \le 1 \quad\text{if } f \equiv 0; \qquad |\lambda| \int_a^b \int_a^b |K(x, y)|^2\,dx\,dy < 1 \quad\text{if } f \neq 0.$$
- **Note**: In Section 5 (`main.tex:227–231, 248–257`), the proof derives $\|Au - Av\|_{L^2}^2 \le \left[\lambda^2 \int_a^b \int_a^b |K(x, y)|^2\,dx\,dy\right] \|u - v\|_{L^2}^2$ and explicitly uses the square-rooted condition $|\lambda| \left[\int_a^b \int_a^b |K(x, y)|^2\,dx\,dy\right]^{1/2} \le 1$ (and $< 1$ when $f \neq 0$). Omitting the exponent $1/2$ in Theorem 1.4(3) weakens the condition whenever $\int_a^b \int_a^b |K(x, y)|^2\,dx\,dy < 1$, allowing counterexamples to both solvability for $f \neq 0$ and non-expansiveness for $f \equiv 0$.
- **Counterexample and formalization**:
  - `erratum_thm1_4_missing_sqrt_nonzero_f`: On $[0, 1]$ with $K(x, y) \equiv \frac{1}{2}$, $\lambda = 2$, and $f(x) \equiv 1$, we have $|\lambda| \int_0^1 \int_0^1 |K|^2 = 2 \cdot \frac{1}{4} = \frac{1}{2} < 1$, whereas $u(x) = 2 \int_0^1 \frac{1}{2} u(y)\,dy + 1$ has no $L^2([0, 1])$ solution (integrating over $[0, 1]$ yields $\int_0^1 u = \int_0^1 u + 1$).
  - `erratum_thm1_4_missing_sqrt_zero_f`: On $[0, 1]$ with $K(x, y) \equiv \frac{1}{2}$, $\lambda = 4$, and $f \equiv 0$, we have $|\lambda| \int_0^1 \int_0^1 |K|^2 = 4 \cdot \frac{1}{4} = 1 \le 1$, whereas $\|A(\mathbf{1})\|_{L^2} = 2 > 1 = \|\mathbf{1}\|_{L^2}$, so $A$ is not non-expansive.
  - Theorem 1.4 (`l2_fredholm_integral_eq_exists_lp`, `l2_fredholm_integral_eq_exists`, `l2_fredholm_integral_eq_exists_pointwise`) uses the square-rooted norm $|\lambda| \left(\int_a^b \int_a^b |K(x, y)|^2\,dy\,dx\right)^{1/2}$ matching Section 5. (In addition, Theorem 1.2 implicitly assumes $a \le b$ so that $[a, b]$ is nonempty and $b - a \ge 0$.)

### 4. Lower-Index Typo in Definition 2.1 (`main.tex:122`)

- **Compiled source statement**: Definition 2.1 writes $\operatorname{Co}(\{x_0, \dots, x_n\}) \subset \bigcup_{i=1}^n G(x_i)$, starting the union at $i = 1$ rather than $i = 0$ (whereas Theorem 2.1 at `main.tex:129` and Lemma 3.2 at `main.tex:162` start at $0$).
- **Note**: For $n = 0$, the union $\bigcup_{i=1}^0 G(x_i)$ is empty while $\operatorname{Co}(\{x_0\}) = \{x_0\}$ is nonempty.
- **Counterexample and formalization**: `erratum_def2_1_index_start_one` verifies this at $n = 0$, and `IsKKMMap` indexes the union over all $i \in \mathrm{Fin}(m + 1)$ (i.e. $0 \le i \le m$).

### 5. Omitted Dual-Separation / Local-Convexity Hypothesis in Theorem 2.2 (`main.tex:131`)

- **Compiled source statement**: Theorem 2.2 (Fan–KKM) states the intersection theorem for any "Hausdorff linear topological space" $F^n$ without assuming local convexity or a separating continuous dual.
- **Note**: In a general Hausdorff real topological vector space whose continuous dual is trivial ($E^* = \{0\}$, as in classical $L^p([0, 1])$ spaces for $0 < p < 1$), the weak topology is indiscrete, so every subset is weakly compact and need not be weakly closed.
- **Counterexample and formalization**: `erratum_thm2_2_non_separating_dual` constructs a KKM mapping with weakly compact values and empty intersection on a compact convex segment in any nontrivial Hausdorff real topological vector space with `Subsingleton (StrongDual ℝ E)`. Theorem 2.2 (`fkkm_weakCompact`, `fkkm_weakCompact_of_isKKMMap`) assumes `[SeparatingDual ℝ E]` (which holds in every Hausdorff locally convex space, and in particular every normed or Hilbert space).

### 6. Minor Typographical Notes in Section 4 (`main.tex:207, 216`)

- At `main.tex:207`, the intermediate Cauchy–Schwarz line prints $\|Ax - Ay\|^2 \cdot \|x - y\|^2$ instead of $\|Ax - Ay\| \cdot \|x - y\|$; the proof of `nonexpansive_sub_isMonotoneOn` uses the true Cauchy–Schwarz inequality $\langle Ax - Ay, x - y \rangle \le \|Ax - Ay\| \|x - y\| \le \|x - y\|^2$.
- At `main.tex:216`, $\langle x_0 - A(x_0), x_0 - A(x_0) \rangle \le 0$ is summarized as $\|x_0 - A(x_0)\| \le 0$ rather than $\|x_0 - A(x_0)\|^2 \le 0$; `hilbert_nonexpansive_fixed_point` deduces $\|x_0 - A(x_0)\| = 0$ from $\|x_0 - A(x_0)\|^2 \le 0$.

## Source & Attribution

- **Title**: *A New Fixed Point Theorem for Non-expansive Mappings and Its Application*
- **Author(s)**: Chunyan Yang
- **Copyright**: Copyright © 2012 Chunyan Yang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1208.0979 (`arXiv:1208.0979v1`); arXiv math.FA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
