# Cauchy's Residue Theorem for a Class of Real Valued Functions (`arXiv:1203.2322v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Branko Sarić,
*Cauchy's residue theorem for a class of real valued functions*
(`arXiv:1203.2322v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) over `Mathlib.Analysis.BoxIntegral`
and `TauCeti.Analysis.BoxIntegral`.

## Formalization Notes

The items below document three places where the literal compiled phrasing in
`main.tex` (`arXiv:1203.2322v1`, lines 1–450 ending at
`\end{document}` on line 449) omits an intended hypothesis or convention that is implicit
in the paper's proofs and examples. Each item gives the compiled location, explains the
mathematical discrepancy, points to a machine-checked Lean counterexample in
`Papers/arxiv_1203_2322/ExamplesAndErrata.lean`, and states the repaired formalization in
`Papers/arxiv_1203_2322/{Defs,MainTheorems}.lean`.

---

### 1. Definition 1 Non-Uniqueness and Unbound $\Phi$ in Lemma 1 (`main.tex:170-186`, `main.tex:228-282`)

- **Source location**: `main.tex` (`arXiv:1203.2322v1`),
  Definition 1 (`main.tex:170-186`) and Lemma 1 (`main.tex:228-238`, proof `main.tex:240-282`).
- **Note**: Definition 1 existentially quantifies an arbitrary nontrivial
  interval function $\Phi : \mathcal{I}([a, b]) \to \mathbb{R}$ when defining
  $\mathcal{KH\text{-}}vt\int_a^b f = \Im$, whereas Lemma 1 takes a separate interval function
  $\Phi$ that is basically summable ($\mathrm{BS}_{\delta_\varepsilon}$) to $\mathfrak{R}$ on
  $E$ without explicitly tying the $\Phi$ in Definition 2 to the witnessing $\Phi$ from
  Definition 1. Because Definition 1 places no uniqueness restriction on $\Phi$ (in fact, even for
  $f \equiv 0$ on $[-1, 1]$ with $E = \{0\}$, taking $\Phi$ to be the associated interval function
  of $x \mapsto \mathbf{1}_{x > 0} \cdot c$ yields $\mathcal{KH\text{-}}vt\int_{-1}^1 0 = c$ for
  every $c \neq 0$), the literal statement of Lemma 1 does not hold when Definition 1 and
  Definition 2 are instantiated with different interval functions. (Notably, inside the proof at
  `main.tex:243-254`, the author immediately fixes the witness $\Phi$ from Definition 1 and passes
  that same $\Phi$ into Definition 2.)
- **Lean counterexample**:
  - `Papers.arxiv_1203_2322.hasTotalKHIntegral_zero_arbitrary` (`ExamplesAndErrata.lean`): proves that for
    every $c \neq 0$, `HasTotalKHIntegral (fun _ ↦ 0) (by norm_num : (-1 : ℝ) < 1) {0} c` holds
    on $[-1, 1]$ with $E = \{0\}$.
  - `Papers.arxiv_1203_2322.not_lemma1_unbound_phi` (`ExamplesAndErrata.lean`): exhibits
    $f \equiv 0$, $\Phi \equiv 0$, $\Im = 1$, $\mathfrak{R} = 0$ satisfying `HasTotalKHIntegral`
    and `IsBasicallySummable`, while `¬ HasHenstockIntervalIntegral f (-1) 1 (1 - 0)`.
- **Amended formalization**: `Papers.arxiv_1203_2322.HasTotalKHIntegralWith` (`Defs.lean`) makes the
  witnessing interval function $\Phi$ explicit, and
  `Papers.arxiv_1203_2322.hasHenstockIntervalIntegral_sub_of_hasTotalKHIntegralWith` (`MainTheorems.lean`)
  proves Eq. (3.4) whenever the *same* $\Phi$ witnesses both `HasTotalKHIntegralWith` and
  `IsBasicallySummable`.

---

### 2. Theorem 1 Requires $E$ to Be Closed in $\mathbb{R}$ (`main.tex:206-224`, `main.tex:286-327`)

- **Source location**: `main.tex` (`arXiv:1203.2322v1`),
  Theorem 1 (`main.tex:206-224`, proof `main.tex:286-327`).
- **Note**: Theorem 1 is stated for an arbitrary non-empty subset $E \subseteq [a, b]$
  (with $a, b \notin E$ from `main.tex:92-93`), without assuming $E$ is closed. In
  `main.tex:290-293`, the proof requires that at each $x \in [a, b] \setminus E$ there exists
  $\delta_\varepsilon(x) > 0$ such that the endpoints $u, v$ of any $\delta_\varepsilon$-fine
  subinterval $[u, v]$ tagged at $x$ also lie outside $E$ (so that
  $F_{ex}(v) - F_{ex}(u) = F(v) - F(u)$). If $E$ is not closed, a point
  $x \in [a, b] \setminus E$ can lie in the closure of $E$, forcing every gauge interval $[x, v]$
  of length $\le \delta_\varepsilon(x)$ to admit endpoints $v \in E$ where $F_{ex}(v) = 0$ rather
  than $F(v)$.
- **Lean counterexample**:
  - `Papers.arxiv_1203_2322.exists_nonclosed_theorem1_counterexample` (`ExamplesAndErrata.lean`): on
    $[0, 2]$ with $F \equiv 1$, $f \equiv 0$, and $E = \{1 + 1/(n+2) \mid n \in \mathbb{N}\}$
    ($0, 2 \notin E$, $F$ differentiable on $[0, 2] \setminus E$ with derivative $0$), every
    gauge $\delta$ admits a $\delta$-fine partition containing $[1, 1 + 1/(n+2)]$ tagged at $1 \notin E$,
    causing the non-exceptional interval sum $\Sigma_{F_{ex}}(P|_{[0,2]\setminus E})$ to equal $-1$
    rather than $0$.
- **Amended formalization**: `Papers.arxiv_1203_2322.hasTotalKHIntegralWith_extDeriv`,
  `Papers.arxiv_1203_2322.hasTotalKHIntegral_extDeriv`, and
  `Papers.arxiv_1203_2322.extFun_sub_eq_of_isBasicallySummable` (`MainTheorems.lean`) add the sharp
  hypothesis `hE_closed : IsClosed E` (alongside `haE : a ∉ E`, `hbE : b ∉ E`). (In
  `hasTotalKHIntegral_extDeriv`, the edge case where `assocIntervalFun (extFun F E)` vanishes
  identically on subintervals of `[a, b]` is also handled by supplying a nontrivial auxiliary box
  function vanishing on sufficiently fine partitions.)

---

### 3. Definition 3 Residual Approximation at Interior Jump Discontinuities (`main.tex:333-341`, `main.tex:385-408`)

- **Source location**: `main.tex` (`arXiv:1203.2322v1`),
  Definition 3 (`main.tex:333-341`) and Section 4 Example 1 (`main.tex:385-408`).
- **Note**: Literal Definition 3 requires
  $|F(b_i) - F(a_i) - \mathcal{R}(x_i)| < \varepsilon$ for *every* subinterval $[a_i, b_i]$ with
  tag $x_i \in [a_i, b_i]$ of any $\delta_\varepsilon$-fine partition $P[a, b]$. Under standard
  Henstock-Kurzweil partitions (which allow tags to lie at endpoints $x_i = a_i$ or $x_i = b_i$),
  a one-sided subinterval $[0, d]$ tagged at $0$ gives $F(d) - F(0) = 1$, while $[c, 0]$ tagged at
  $0$ gives $F(0) - F(0) = 0$. For the Heaviside step function (Eq. (4.1) on $[a, b]$ with
  $a < 0 < b$), no function $\mathcal{R} : [a, b] \to \mathbb{R}$ can simultaneously approximate
  both $1$ and $0$ within $1/4$ at $\mathcal{R}(0)$, even though Section 4 concludes $\mathcal{R}(0) = 1$.
- **Lean counterexample**:
  - `Papers.arxiv_1203_2322.not_exists_isResidualFunction_heaviside` (`ExamplesAndErrata.lean`): proves that
    for any $a < 0 < b$, there is no `R : ℝ → ℝ` satisfying `IsResidualFunction heavisideStep (ha.trans hb) R`.
- **Amended formalization**: `Papers.arxiv_1203_2322.IsStraddlingResidualFunction` (`Defs.lean`, using
  `IsStraddlingBox`) restricts the residual bound at interior tags to straddling intervals
  $x_i \in (a_i, b_i)$ (together with endpoint-anchored boxes at $a$ and $b$), matching the
  intended bilateral jump $F(0^+) - F(0^-) = 1$. Combined with
  `Papers.arxiv_1203_2322.isBasicallySummable_extFun_iff` (`MainTheorems.lean`), Eqs. (3.5)–(3.6)
  (`Papers.arxiv_1203_2322.extFun_sub_eq_of_isStraddlingBSResidual`,
  `Papers.arxiv_1203_2322.extFun_sub_eq_residual_of_deriv_eq_zero`) operate directly on
  `IsStraddlingBSResidual F` and instantiate immediately on both `heavisideStep`
  (`Papers.arxiv_1203_2322.heaviside_sub_eq_residual`) and the continuous Cantor function
  (`Papers.arxiv_1203_2322.cantorFunction_sub_eq_residual`). Notice that every literal
  `IsResidualFunction` (such as $R \equiv 0$ for the continuous Cantor function) automatically
  satisfies `IsStraddlingResidualFunction` (`IsResidualFunction.isStraddlingResidualFunction`).

## Source & Attribution

- **Title**: *Cauchy's residue theorem for a class of real valued functions*
- **Author**: Branko Sarić
- **Source**: [https://arxiv.org/abs/1203.2322](https://arxiv.org/abs/1203.2322)
  (`arXiv:1203.2322v1`, submitted 2012-03-11; published in *Czechoslovak
  Mathematical Journal*, 2010, Vol. 60, No. 4, pp. 1043–1048,
  DOI `10.1007/s10587-010-0068-5`)
- **Copyright**: Copyright © 2012 Branko Sarić, retained under the source license.
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) —
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/)
  (legal code: [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of warranties**: The source work and this formalization are provided
  as-is without warranties of any kind (see CC BY 3.0 Section 5).
- **Modifications / Adaptation**: This Lean 4 formalization and the accompanying
  `README.md` documentation are an AI-generated adapted work derived
  from the compiled LaTeX source (`main.tex`).
- **Non-endorsement**: The original author does not endorse this adaptation.

## Scope

- **Exact version**: `arXiv:1203.2322v1` (`main.tex`,
  lines 1–450 ending at `\end{document}` on line 449).
- **Coverage & amended hypotheses**: All definitions (Definitions 1–4), theorems
  and lemmas (Theorem 1, Lemma 1, Eq. (1.1), Eqs. (3.1)–(3.6), and Eqs. (4.1)–(4.3)),
  and illustrative examples (Heaviside step function, $1/x$ on $[a, b]$ with $a < 0 < b$,
  and the Cantor function) are formalized. Three literal statements in `arXiv:1203.2322v1` are
  formalized in sharp amended form matching the paper's intended proofs (see
  `## Formalization Notes` for details and Lean counterexamples):
  1. **Lemma 1 (`HasTotalKHIntegralWith`)**: shares the witnessing interval function
     $\Phi$ between Definition 1 and Definition 2.
  2. **Theorem 1 (`IsClosed E`)**: explicitly requires `E` to be closed in $\mathbb{R}$
     with `a ∉ E` and `b ∉ E` (`main.tex` relies on complements of `E` being open
     around points of `[a, b] \ E`).
  3. **Definition 3 (`IsStraddlingResidualFunction`)**: applies the residual
     approximation bound to straddling tagged intervals (or endpoint-anchored
     subintervals) rather than one-sided subintervals tagged at an interior jump.

## Section-to-Module Mapping

| Source section / item (`main.tex`) | Module (`Papers/arxiv_1203_2322/*.lean`) | Key Lean declarations |
|:--- |:--- |:--- |
| Section 1, Eq. (1.1) (`main.tex:98-113`) | `Defs.lean` | `extFun`, `extDeriv` |
| Sections 2–3, Eq. (3.1) (`main.tex:115-166`) | `Defs.lean` | `assocIntervalFun`, `assocIntervalBoxAdditive`, `riemannSum`, `intervalSum`, `restrictTags`, `hasHenstockIntervalIntegral_iff_riemannSum` |
| Section 3, Definition 1 (`main.tex:170-186`) | `Defs.lean` | `HasTotalKHIntegralWith`, `HasTotalKHIntegral` |
| Section 3, Definition 2 (`main.tex:188-202`) | `Defs.lean` | `IsBasicallySummable`, `IsBasicallySummableG` |
| Section 3, Definition 3 (`main.tex:333-341`) | `Defs.lean` | `IsResidualFunction`, `IsStraddlingBox`, `IsStraddlingResidualFunction` |
| Section 3, Definition 4 (`main.tex:343-353`) | `Defs.lean` | `IsBSResidual`, `IsBSGResidual`, `IsStraddlingBSResidual` |
| Section 3, Theorem 1 & Eqs. (3.2)–(3.3) (`main.tex:206-224`, proof `main.tex:286-327`) | `MainTheorems.lean` | `hasTotalKHIntegralWith_extDeriv`, `hasTotalKHIntegral_extDeriv`, `extFun_sub_eq_of_isBasicallySummable` |
| Section 3, Lemma 1 & Eq. (3.4) (`main.tex:228-238`, proof `main.tex:240-282`) | `MainTheorems.lean` | `hasHenstockIntervalIntegral_sub_of_hasTotalKHIntegralWith` |
| Section 3, negligible-variation remark (`main.tex:329-331`) | `MainTheorems.lean` | `hasHenstockIntervalIntegral_extDeriv_of_isBasicallySummable_zero` |
| Section 3, Eqs. (3.5)–(3.6) (`main.tex:369-379`) | `MainTheorems.lean` | `isBasicallySummable_extFun_iff`, `extFun_sub_eq_of_isStraddlingBSResidual`, `extFun_sub_eq_residual_of_deriv_eq_zero` |
| Section 3, Cantor function example (`main.tex:364-368`) | `ExamplesAndErrata.lean` | `isBasicallySummable_cantorFunction`, `hasTotalKHIntegralWith_cantorFunction`, `hasTotalKHIntegral_cantorFunction`, `isResidualFunction_cantorFunction`, `isStraddlingResidualFunction_cantorFunction`, `isStraddlingBSResidual_cantorFunction`, `hasHenstockIntervalIntegral_cantorFunction_deriv`, `hasHenstockIntervalIntegral_cantorFunction_extDeriv_eq`, `cantorFunction_sub_eq_residual` |
| Section 4, Example 1, Eqs. (4.1)–(4.2) (`main.tex:385-408`) | `ExamplesAndErrata.lean` | `heavisideStep`, `hasTotalKHIntegralWith_heaviside`, `hasTotalKHIntegral_heaviside`, `hasHenstockIntervalIntegral_heaviside_deriv`, `isBasicallySummable_heaviside`, `isStraddlingResidualFunction_heaviside`, `isStraddlingBSResidual_heaviside`, `heaviside_sub_eq_residual` |
| Section 4, Example 2, Eq. (4.3) (`main.tex:409-429`) | `ExamplesAndErrata.lean` | `hasTotalKHIntegralWith_inv`, `hasTotalKHIntegral_inv`, `not_henstockIntervalIntegrable_invDeriv`, `not_exists_isStraddlingResidualFunction_inv` |
| Compiled-source discrepancy witnesses | `ExamplesAndErrata.lean` | `hasTotalKHIntegral_zero_arbitrary`, `not_lemma1_unbound_phi`, `exists_nonclosed_theorem1_counterexample`, `not_exists_isResidualFunction_heaviside` |
