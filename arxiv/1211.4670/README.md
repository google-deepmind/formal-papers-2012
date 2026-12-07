# Doubly Nonnegative Relaxation Method for Solving Multiple Objective Quadratic Programming Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yan-Qin Bai and Chuan-Hao Guo, *Doubly nonnegative relaxation method for solving multiple objective quadratic programming problems* (`arXiv:1211.4670v1`, November 2012).

## Source & Attribution

- **Title**: *Doubly nonnegative relaxation method for solving multiple objective quadratic programming problems*
- **Author(s)**: Yan-Qin Bai, Chuan-Hao Guo
- **Copyright**: Copyright © 2012 Yan-Qin Bai, Chuan-Hao Guo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1211.4670 (`arXiv:1211.4670v1`); arXiv math.OC (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, propositions, theorems, remarks, and symbolic examples from Sections 1–5 of `arXiv:1211.4670v1` are formalized completely without `sorry` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The CVX numerical experiments for the randomly generated 5-variable test problem (Example 4, Tables 4–7) and the 10-variable portfolio selection problem (Example 5, Tables 8–10) in Section 5 are empirical solver experiments rather than mathematical theorems and are out of scope.
- For the symbolic four-objective test problem of Section 5 (Example 3, Tables 1–3), the problem data, nonconvexity of $Q_1, \dots, Q_4$, and exact single-objective global minimizers (Tables 1–2) are proved in exact rational arithmetic; for Table 3, rather than reproducing the nine rounded MATLAB decimal weights, an exact rational rank-one `(DNNP)` optimality certificate (`ex3_dnnp_rankOne_paretoOptimal`) is proved end-to-end via Theorem 4.5 and Remark 2.

## Module Overview

- **`Papers.arxiv_1211_4670`** (`Papers/arxiv_1211_4670.lean`): Root entry point re-exporting the paper modules.
- **`Papers.arxiv_1211_4670.Defs`** (`Papers/arxiv_1211_4670/Defs.lean`):
  - *Section 1 & Subsection 1.1*: Entrywise Hadamard product (`hadamardVec`), Frobenius inner product (`frobInner`), and the lifted $(1 + n) \times (1 + n)$ symmetric block matrix (`liftedBlockMatrix`).
  - *Section 2*: Multi-objective quadratic program `(MOQP)` (`moqpFeasibleSet`, `moqpQuadObj`, `moqpObjVec`), Pareto optimality (Definition 2.1, `IsParetoOptimal`), weak Pareto optimality (Definition 2.2, `IsWeaklyParetoOptimal`), Remark 1 (`IsParetoOptimal.isWeaklyParetoOptimal`), and weighted-sum scalarization `(SOQP)` (`IsNormalizedWeight`, `soqpObj`).
  - *Section 3*: Sufficiency of `(SOQP)` optimality for Pareto optimality when $\lambda > 0$ and weak Pareto optimality when $\lambda \ge 0, \lambda \ne 0$ (Theorem 3.1, `isParetoOptimal_of_isSOQPOptimal_of_pos`, `isWeaklyParetoOptimal_of_isSOQPOptimal_of_nonneg_ne_zero`), the convex inclusion condition (Definition 3.2, `SatisfiesConvexInclusionCondition`), necessity of weighted-sum optimality for weakly Pareto optimal solutions via the Geometric Hahn–Banach theorem (Theorem 3.3, `exists_weight_isSOQPOptimal_of_isWeaklyParetoOptimal`), and the convex `(MOQP)` corollary (`exists_weight_isSOQPOptimal_of_convex_moqp`).
- **`Papers.arxiv_1211_4670.Reformulation`** (`Papers/arxiv_1211_4670/Reformulation.lean`):
  - *Subsection 4.1*: Completely positive reformulation `(CP)` (`cpObj`, `IsCPFeasible`, `IsCPOptimal`, `soqpERealVal`, `cpERealVal`, `soqpOptVal`, `cpOptVal`), Burer's exact equivalence $\mathrm{Opt}(\mathrm{SOQP}) = \mathrm{Opt}(\mathrm{CP})$ (`soqpERealVal_eq_cpERealVal`, `soqpOptVal_eq_cpOptVal`), and convex-hull recovery of `(SOQP)` optimal solutions from `(CP)` optimal solutions (`mem_convexHull_soqpOptimalSet_of_isCPOptimal`, Theorem 4.2).
  - *Subsection 4.2*: Doubly nonnegative relaxation `(DNNP)` (`IsDNNPFeasible`, `IsDNNPOptimal`, `dnnpERealVal`, `dnnpOptVal`), lower-bound inequalities $\mathrm{Opt}(\mathrm{DNNP}) \le \mathrm{Opt}(\mathrm{CP})$ (`dnnpERealVal_le_cpERealVal`, `dnnpOptVal_le_cpOptVal`), and rank-one exactness $X^* = x^* (x^*)^T$ certifying `(CP)`, `(SOQP)`, Pareto, and weak Pareto optimality (Theorem 4.5 and Remark 2: `isCPOptimal_of_isDNNPOptimal_of_eq_vecMulVec`, `dnnpOptVal_eq_cpOptVal_of_eq_vecMulVec`, `isSOQPOptimal_of_isDNNPOptimal_of_eq_vecMulVec`, `isParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`, `isWeaklyParetoOptimal_of_isDNNPOptimal_of_eq_vecMulVec`).
- **`Papers.arxiv_1211_4670.Examples`** (`Papers/arxiv_1211_4670/Examples.lean`):
  - *Subsection 2.1*: Complete characterizations of the Pareto optimal set $[0, 1]$ and weakly Pareto optimal set $[0, 2]$ in Example 1 (`ex1_paretoOptimal_iff`, `ex1_weaklyParetoOptimal_iff`), and of $[0, 2]$ in Example 2 (`ex2_paretoOptimal_iff`, `ex2_weaklyParetoOptimal_iff`).
  - *Subsection 4.2*: Diananda's $5 \times 5$ doubly nonnegative matrix that is not completely positive (`ex_diananda_dnn_not_cp`).
  - *Section 5*: Exact rational formalization of the four-objective nonconvex `(MOQP)` (`ex3Q`, `ex3c`, `ex3A`, `ex3b`), nonconvexity of $Q_1, \dots, Q_4$ (`ex3_not_posSemidef`), global single-objective minimizers (`ex3_single_min_F1`–`ex3_single_min_F4`), and a rank-one `(DNNP)` optimality certificate proving Pareto optimality of $(0, 1)^T$ (`ex3_dnnp_rankOne_paretoOptimal`).
- **Reusable Matrix Theory (`PaperLib.LinearAlgebra.Matrix.*`)**:
  - `PaperLib.LinearAlgebra.Matrix.CompletelyPositive`: Doubly nonnegative matrices (`Matrix.IsDoublyNonnegative`), completely positive matrices (`Matrix.IsCompletelyPositiveMatrix`), CP-rank (`Matrix.completelyPositiveRank`), and cone closure properties.
  - `PaperLib.LinearAlgebra.Matrix.Diananda`: Low-dimensional equivalence of complete positivity and double nonnegativity for orders $n \le 4$ (`Matrix.isCompletelyPositiveMatrix_iff_isDoublyNonnegative_of_card_le_four`, Theorem 4.4(1)).
  - `PaperLib.LinearAlgebra.Matrix.DianandaCounterexample`: Diananda's $5 \times 5$ counterexample (`Matrix.dianandaMatrix`) and the exact dimensional characterization (`Matrix.forall_isCompletelyPositiveMatrix_iff_isDoublyNonnegative_iff_card_le_four`, Theorem 4.4(2)).
