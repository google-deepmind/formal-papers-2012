# Formalization of `arXiv:1207.1543v1`: Inextensible Flows of Curves in $E^n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) of:

> Önder Gökmen Yıldız, Murat Tosun, Sıddıka Özkaldı Karakuş,
> **A note on inextensible flows of curves in $E^n$**, `arXiv:1207.1543v1`,
> *International Electronic Journal of Geometry*, 2013, Vol. 6, Issue 2, pp. 118–124.

All declarations reside strictly inside `namespace Papers.arxiv_1207_1543` over Mathlib's canonical `EuclideanSpace ℝ (Fin n)`, `Orthonormal ℝ`, `Matrix`, `HasDerivAt`/`ContDiffAt`, and `intervalIntegral` APIs.

## Formalization Notes

The notes below record the mathematical discrepancies identified while formalizing Önder Gökmen Yıldız, Murat Tosun, and Sıddıka Özkaldı Karakuş, *A note on inextensible flows of curves in $E^n$*, `arXiv:1207.1543v1` (`main.tex`). Every statement discrepancy is accompanied by a verified counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_1207_1543/ErrataAndWitnesses.lean`](Papers/arxiv_1207_1543/ErrataAndWitnesses.lean) and a proved amended theorem in [`Papers/arxiv_1207_1543/InextensibleFlow.lean`](Papers/arxiv_1207_1543/InextensibleFlow.lean) or [`Papers/arxiv_1207_1543/CurvatureEvolution.lean`](Papers/arxiv_1207_1543/CurvatureEvolution.lean).

Notation below uses the source paper's $1$-based indices $\{V_1, \dots, V_n\}$, $k_1, \dots, k_{n-1}$, $f_1, \dots, f_n$, and $\Psi_{pq}$ when quoting `main.tex`, alongside Lean's $0$-based indices ($V_0, \dots, V_{n-1}$, $k_0, \dots, k_{n-2}$, $f_0, \dots, f_{n-1}$).

### 1. Lemma 3.3 (`main.tex`, lines 241–252, Eq. (3.3))

- **Source statement**: *"The flow is inextensible if and only if $\frac{\partial v}{\partial t} = \frac{\partial f_1}{\partial u} - f_2 v k_1$."*
- **Note**: The differential identity $\frac{\partial v}{\partial t} = \frac{\partial f_1}{\partial u} - f_2 v k_1$ holds unconditionally for every regular smooth curve flow, whereas inextensibility ($\frac{\partial v}{\partial t} = 0$) is equivalent to $\frac{\partial f_1}{\partial u} = f_2 v k_1$.
- **Amended formalization**:
  - Unconditional speed-evolution identity: `Papers.arxiv_1207_1543.partialT_curveSpeed_eq`.
  - Necessary and sufficient inextensibility criterion: `Papers.arxiv_1207_1543.isInextensibleFlow_iff_partialU_eq`.
- **Counterexample (`Papers.arxiv_1207_1543.lemma3_3_literal_iff_false`)**: The expanding circle $\alpha(u, t) = e^t(\cos u, \sin u)$ in $E^2$ (`expandingCircleCurve` on $[0, 1] \times [0, 1)$) is $C^\infty$, regular ($v = e^t > 0$), and non-degenerate ($k_0 = e^{-t} \neq 0$), satisfies $\partial_t v = \partial_u f_0 - f_1 v k_0$ everywhere, and yet has $\partial_t v = e^t \neq 0$.

### 2. Theorem 3.6, Equation 1 (`main.tex`, lines 460–463 and 519–522)

- **Source statement (`main.tex`, lines 460–463)**:
  $$\frac{\partial k_1}{\partial t} = f_2 k_1^2 + f_1 \frac{\partial k_1}{\partial s} + \frac{\partial^2 f_2}{\partial s^2} - 2 \frac{\partial f_2}{\partial s} k_2 - f_3 \frac{\partial k_2}{\partial s} - f_2 k_2^2 - f_4 k_3 k_2.$$
- **Proof formula (`main.tex`, lines 519–522)**: Replaces $-2\frac{\partial f_2}{\partial s}k_2$ by $-2\frac{\partial f_3}{\partial s}k_2$, while still writing $-f_4 k_3 k_2$.
- **Note**: For $n \ge 4$, compatibility $\partial_s \partial_t V_1 = \partial_t \partial_s V_1$ yields $-2\frac{\partial f_3}{\partial s}k_2 + f_4 k_3 k_2$: in $1$-based notation $\Psi_{3,1} = \langle \partial_t V_1, V_3 \rangle = +A_3$ and $F_{3,2} = -k_2$, so the compatibility sum $\sum_r \Psi_{r,1} F_{r,2}$ contributes $\Psi_{3,1} F_{3,2} = -\Psi_{3,1} k_2 = \Psi_{1,3} k_2 = -A_3 k_2 = -(f_2 k_2 + \partial_s f_3 - f_4 k_3) k_2$, whose last term is $+f_4 k_3 k_2$. The statement contains both the index slip $f_2 \mapsto f_3$ in $-2(\partial_s f_3)k_2$ and the sign discrepancy $-f_4 k_3 k_2$, while the proof retains the sign discrepancy $-f_4 k_3 k_2$.
- **Amended formalization**: `Papers.arxiv_1207_1543.partialT_curvature_zero` and `Papers.arxiv_1207_1543.partialT_curvature_zero_arcLength` for $n \ge 4$, plus the low-dimensional specializations `partialT_curvature_zero_three` ($n = 3$) and `partialT_curvature_zero_two` ($n = 2$).
- **Counterexamples (`Papers.arxiv_1207_1543.theorem3_6_eq1_statement_false`, `Papers.arxiv_1207_1543.theorem3_6_eq1_proof_false`)**: Evaluated on `shiftedHelix4Curve` (a unit-speed, inextensible, non-degenerate rotating double helix in $E^4$ with $k_0 = 17/5$, $k_1 = 252/85$, $k_2 = 50/17$) at $(s, t) = (\frac{1}{2}, \frac{1}{2}) \in (0, 1) \times (0, 1)$, where $f_3 = -5/17$, $\partial_u f_1 = 0$, and $\partial_u f_2 = -93/125$, giving nonzero $\mathrm{True} - \mathrm{Claimed}$ residuals for both the statement ($\frac{46872}{10625} - \frac{25200}{4913} = -\frac{2203992}{3070625} \neq 0$) and the proof formula ($2 f_3 k_2 k_1 = -\frac{25200}{4913} \neq 0$).

### 3. Theorem 3.6, Equation 2 (`main.tex`, lines 464–465 and 559–560)

- **Source statement and proof (`main.tex`, lines 464–465 and 559–560)**:
  $$\frac{\partial k_{i-1}}{\partial t} = -\frac{\partial \Psi_{(i-1)i}}{\partial s} - \Psi_{(i-2)i} k_{i-2} \quad (1 < i < n).$$
- **Note**: In the compatibility identity $\partial_s \partial_t V_i = \partial_t \partial_s V_i$, comparing the $V_{i-1}$ coefficients omits the term $+k_i \Psi_{(i-1)(i+1)}$ coming from $\sum_r \Psi_{r, i-1} F_{r, i} = \Psi_{i+1, i-1}(-k_i) = +k_i \Psi_{(i-1)(i+1)}$ when $1 < i < n$ (note also that at $i = 2$ in $1$-based indexing, i.e., $0$-based $i = 1$, there is no $k_{i-2}$ term).
- **Amended formalization**: `Papers.arxiv_1207_1543.partialT_curvature_pred`, `Papers.arxiv_1207_1543.partialT_curvature_pred_arcLength`, and the $0$-based $i = 1$ specialization `partialT_curvature_zero_of_pred`.
- **Counterexample (`Papers.arxiv_1207_1543.theorem3_6_eq2_false`)**: Evaluated on `shiftedHelix4Curve` in $E^4$ at $i = 2$ ($0$-based, corresponding to $i = 3$ in $1$-based indexing) and $(s, t) = (\frac{1}{2}, \frac{1}{2})$, where $k_2 \Psi_{1,3} = \frac{50}{17} \cdot (-1) = -\frac{50}{17} \neq 0$.

### 4. Theorem 3.6, Equation 3 (`main.tex`, lines 466–467 and 564–565)

- **Source statement (`main.tex`, lines 466–467)**:
  $$\frac{\partial k_i}{\partial t} = \frac{\partial \Psi_{(i-1)i}}{\partial s} - \Psi_{(i+2)i} k_{i+2}.$$
- **Proof formula (`main.tex`, lines 564–565)**: Replaces $\Psi_{(i-1)i}$ and $k_{i+2}$ by $\Psi_{(i+1)i}$ and $k_{i+1}$:
  $$\frac{\partial k_i}{\partial t} = \frac{\partial \Psi_{(i+1)i}}{\partial s} - \Psi_{(i+2)i} k_{i+1}.$$
- **Note**: Comparing the $V_{i+1}$ coefficients in $\partial_s \partial_t V_i = \partial_t \partial_s V_i$ produces $\frac{\partial \Psi_{(i+1)i}}{\partial s} - \Psi_{(i+2)i} k_{i+1} + k_{i-1} \Psi_{(i+1)(i-1)}$ for $1 < i < n - 1$ (and $\frac{\partial \Psi_{n, n-1}}{\partial s} + k_{n-2}\Psi_{n, n-2}$ at the penultimate index $i = n - 1$, where $k_n = 0$). The statement has two index slips ($\Psi_{(i-1)i}$ for $\Psi_{(i+1)i}$ and $k_{i+2}$ for $k_{i+1}$) and omits $+k_{i-1}\Psi_{(i+1)(i-1)}$, while the proof fixes the two index slips but still omits $+k_{i-1}\Psi_{(i+1)(i-1)}$.
- **Amended formalization**: `Papers.arxiv_1207_1543.partialT_curvature_succ`, `Papers.arxiv_1207_1543.partialT_curvature_succ_arcLength`, and `Papers.arxiv_1207_1543.partialT_curvature_penultimate`.
- **Counterexamples (`Papers.arxiv_1207_1543.theorem3_6_eq3_statement_false`, `Papers.arxiv_1207_1543.theorem3_6_eq3_proof_false`)**: Evaluated on `shiftedHelix4Curve` in $E^4$ at $i = 1$ ($0$-based, corresponding to $i = 2$ in $1$-based indexing) and $(s, t) = (\frac{1}{2}, \frac{1}{2})$, where $\partial_t k_1 = 0$, the statement RHS evaluates to $-\frac{252}{85} \neq 0$, and the missing proof term equals $k_0 \Psi_{2,0} = \frac{17}{5} \cdot 1 = \frac{17}{5} \neq 0$.

### 5. Minor Typographical Notes

- `main.tex`, line 118: writes $\|X\| = \sqrt{\langle X, Y \rangle}$ for $\sqrt{\langle X, X \rangle}$ (`norm_euclidean_eq_sqrt_inner`).
- `main.tex`, lines 161 and 163: writes $k_i\ (i = 1, \dots, n)$ for the $n - 1$ curvatures $i = 1, \dots, n - 1$ (`IsMovingFrenetFrameOn`, `IsNonDegenerateCurveOn`).
- `main.tex`, line 359: prints dummy summation index $k \neq i$ in the statement of Lemma 3.5 for $\partial_t V_j$ ($1 < j < n$), where the proof (line 432) uses $k \neq j$ (`partialT_frenet_middle`).

## Source & Attribution

- **Title**: *A note on inextensible flows of curves in $E^n$*
- **Author(s)**: Önder Gökmen Yıldız, Murat Tosun, Sıddıka Özkaldı Karakuş
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1207.1543 (`arXiv:1207.1543v1`); International Electronic Journal of Geometry, 2013, Volume 6, Issue 2, pp 118-124
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

All definitions, intermediate lemmas, propositions, and theorems in `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four statement/proof discrepancies in the source preprint (affecting the literal equivalence in Lemma 3.3 and signs/indices/omitted coupling terms in Theorem 3.6 equations 1–3) are shown not to hold as stated by explicit differential-geometric counterexamples in `ErrataAndWitnesses.lean` and formalized in their exact amended forms in `InextensibleFlow.lean` and `CurvatureEvolution.lean`. See `## Formalization Notes` for exact line-by-line documentation.

## Indexing Convention

In the source paper, moving Frenet frame vectors are $1$-indexed as $\{V_1, \dots, V_n\}$ and curvatures as $k_1, \dots, k_{n-1}$. In Lean, frame and flow indices use `i : Fin n` ($0 \le i < n$, where Lean's $V_i$ corresponds to $V_{i+1}$ and $f_i$ to $f_{i+1}$) and curvatures use `m : ℕ` (where Lean's `k m` corresponds to $k_{m+1}$ for $m + 1 < n$, with $k_m = 0$ for $n - 1 \le m$).

## Module Map

| File | Scope | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_1207_1543/FrenetFrame.lean`](Papers/arxiv_1207_1543/FrenetFrame.lean) | Section 2: Euclidean space & Frenet frames | `IsUnitSpeedOn`, `frenetMatrix`, `transpose_frenetMatrix`, `IsMovingFrenetFrameOn`, `IsNonDegenerateCurveOn` |
| [`Papers/arxiv_1207_1543/InextensibleFlow.lean`](Papers/arxiv_1207_1543/InextensibleFlow.lean) | Section 3 (Part 1): Arclength variation & Theorem 3.4 | `arcLengthDeriv`, `IsReparamFrenetFrameOn`, `IsCurveFlowDecomposition`, `PreservesArcLengthVariation`, `IsInextensibleFlow`, `partialT_arcLengthVariation_eq_integral`, `isInextensibleFlow_iff_preservesArcLengthVariation`, `partialT_curveSpeed_eq`, `isInextensibleFlow_iff_partialU_eq`, `isInextensibleFlow_iff_arcLengthDeriv_eq` |
| [`Papers/arxiv_1207_1543/FrameEvolution.lean`](Papers/arxiv_1207_1543/FrameEvolution.lean) | Section 3 (Part 2): Lemma 3.5 | `frenetFlowCoeff`, `frameRotationCoeff`, `frameRotationCoeff_skew`, `partialT_frenet_zero_eq`, `partialT_frenet_middle_eq`, `partialT_frenet_last_eq` |
| [`Papers/arxiv_1207_1543/CurvatureEvolution.lean`](Papers/arxiv_1207_1543/CurvatureEvolution.lean) | Section 3 (Part 3): Theorem 3.6 | `partialT_frenetMatrix_eq`, `partialT_curvature_eq_compatibility`, `partialT_curvature_zero`, `partialT_curvature_zero_three`, `partialT_curvature_zero_two`, `partialT_curvature_pred`, `partialT_curvature_zero_of_pred`, `partialT_curvature_succ`, `partialT_curvature_penultimate`, `partialT_curvature_last`, `partialT_curvature_last_two` |
| [`Papers/arxiv_1207_1543/ErrataAndWitnesses.lean`](Papers/arxiv_1207_1543/ErrataAndWitnesses.lean) | Non-vacuity witness & counterexamples | `nonvacuous_rotatingHelix4`, `lemma3_3_literal_iff_false`, `theorem3_6_eq1_statement_false`, `theorem3_6_eq1_proof_false`, `theorem3_6_eq2_false`, `theorem3_6_eq3_statement_false`, `theorem3_6_eq3_proof_false` |

## Source Correspondence

| Source Location (`main.tex`) | Formalized Declarations | Status |
|:--- |:--- |:--- |
| Sec. 2 (L94–165): inner product, norm, unit speed, Frenet matrix & equations | `inner_euclidean_eq_sum`, `norm_euclidean_eq_sqrt_inner`, `IsUnitSpeedOn`, `frenetMatrix`, `IsMovingFrenetFrameOn`, `IsNonDegenerateCurveOn` | Formalized |
| Sec. 3, Eq. (3.1) (L191–195) | `curveSpeed`, `arcLengthDeriv` | Formalized |
| Sec. 3, Def. 3.1 & Eq. (3.2) (L197–229) | `IsCurveFlowDecomposition`, `arcLengthVariation`, `PreservesArcLengthVariation`, `partialT_arcLengthVariation_eq_integral` | Formalized |
| Sec. 3, Def. 3.2 (L231–237) | `IsInextensibleFlow`, `isInextensibleFlow_iff_preservesArcLengthVariation` | Formalized |
| Sec. 3, Lemma 3.3 & Eq. (3.3) (L241–295) | `partialT_curveSpeed_eq`, `isInextensibleFlow_iff_partialU_eq`, `lemma3_3_literal_iff_false` | Repaired (see `## Formalization Notes`) |
| Sec. 3, Theorem 3.4 & Eq. (3.4) (L298–339) | `isInextensibleFlow_iff_arcLengthDeriv_eq`, `preservesArcLengthVariation_iff_arcLengthDeriv_eq` | Formalized |
| Sec. 3, Lemma 3.5 & Eq. (3.5) (L344–450) | `frenetFlowCoeff`, `frameRotationCoeff`, `partialT_frenet_zero_eq`, `partialT_frenet_middle_eq`, `partialT_frenet_last_eq` | Formalized (dummy index fixed) |
| Sec. 3, Theorem 3.6 (L451–575) | `partialT_curvature_eq_compatibility`, `partialT_curvature_zero` (+ `three`, `two`), `partialT_curvature_pred` (+ `zero_of_pred`), `partialT_curvature_succ` (+ `penultimate`), `partialT_curvature_last` (+ `two`), and counterexamples `theorem3_6_eq{1,2,3}*_false` | Repaired (see `## Formalization Notes`) |

## Non-Vacuity & Verification

`Papers.arxiv_1207_1543.nonvacuous_rotatingHelix4` proves under standard Lean axioms that the rotating double helix in $E^4$ (`rotatingHelix4Curve`) simultaneously satisfies smooth regularity ($C^\infty$), unit speed ($v = 1$), inextensibility (`IsInextensibleFlow` and `PreservesArcLengthVariation`), the moving Frenet equations (`IsMovingFrenetFrameOn`), non-degeneracy ($k_0 = 17/5$, $k_1 = 252/85$, $k_2 = 50/17$), and flow decomposition (`IsCurveFlowDecomposition`), with simultaneously nonvanishing $f_3(0,0)$, $\partial_u f_2(0,0)$, $\Psi_{0,2}(0,0)$, and $\Psi_{2,0}(0,0)$.

```bash
lake build --no-ansi -q Papers_arxiv_1207_1543
```
