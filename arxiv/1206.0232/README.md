# Non-Termination Sets of Simple Linear Loops (`arXiv:1206.0232v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Liyun Dai and Bican Xia, *Non-Termination Sets of Simple
Linear Loops* (`arXiv:1206.0232v1`). All definitions and theorems are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, using
canonical carriers from `Mathlib`, `TauCeti`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Non-Termination Sets of Simple Linear Loops*
- **Author(s)**: Liyun Dai, Bican Xia
- **Copyright**: Copyright © 2012 Liyun Dai, Bican Xia (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1206.0232v1 (`arXiv:1206.0232v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_1206_0232` and are re-exported by
`Papers/arxiv_1206_0232.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_1206_0232/Defs.lean` | General loops `P1` (`SimpleLinearLoop`), homogeneous loops `P2` (`SimpleLinearLoop.homogeneous`), Definition 1 (`nonTerminationSet`, `homogNT`, `weakHomogNT`), multi-guard intersection decomposition (`nonTerminationSet_homogeneous_eq_iInter`), eigenvalue predicate (`HasPosRealEigenvalue`), and planar rays/sectors (`openRay`, `closedRay`, `openSector`, `halfClosedSector`, `IsSectorBetween`). |
| `Papers/arxiv_1206_0232/Prelims.lean` | Proposition 1: convexity of `NT(P1)` (`convex_nonTerminationSet`), counterexample to the literal inhomogeneous eigenvalue-necessity statement (`prop1_item2_inhomogeneous_counterexample`), and the repaired general-dimension homogeneous positive-eigenvalue necessity theorem (`homogNT_eq_empty_of_no_pos_eigenvalue`, `nonTerminationSet_homogeneous_eq_empty_of_no_pos_eigenvalue`). |
| `Papers/arxiv_1206_0232/TwoVarGeometry.lean` | Planar basis homeomorphism, frontier formulas (`frontier_openRay`, `frontier_openHalfPlane`, `IsSectorBetween.frontier_eq`), Proposition 2 (`prop2_nt_classification`), and Lemmas 1–3 (`lemma1_frontier_mulVec`, `lemma2_mulVec_mem_nt`, `lemma3_frontier_ray_on_guard`). |
| `Papers/arxiv_1206_0232/TwoVarAlgorithm.lean` | Lemmas 4–10 (`lemma4_eigenvector_in_ker_pos` through `lemma10_pos_neg_eigenvalues_dom_neg`), Algorithm 1 (`nonTerminationAlg`), Theorem 1 (`nonTerminationAlg_correct`), Example 1 (`example1_nt`), and a joint non-vacuity witness (`nonvacuity_two_var_sector_witness`). |
| `Papers/arxiv_1206_0232/ThreeVarNonSemialgebraic.lean` | Section 4: three-variable loop `P3` (`p3A`, `p3B`, `p3NT`), Lemmas 11–15 (`lemma31_cone_subset_p3NT` through `lemma35_mvPolynomial_eventually_ne_zero`), Proposition 3 (`prop3_p3NT_not_isSemialgebraic`), strict-guard variant (`p3StrictNT_not_isSemialgebraic`), Theorem 2 (`theorem1_weak_not_semialgebraic`, `theorem1_strict_not_semialgebraic`), and the Remark 1 Tarski-formula corollary (`formula_solutionSet_isSemialgebraic`, `p3NT_ne_formula_solutionSet`, `p3StrictNT_ne_formula_solutionSet`). |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1206_0232.*`) |
| :--- | :--- |
| Definition 1 (L98–103), `P1`/`P2` (L95–122) | `SimpleLinearLoop`, `SimpleLinearLoop.nonTerminationSet`, `SimpleLinearLoop.homogeneous`, `homogNT`, `nonTerminationSet_homogeneous_eq_iInter` |
| Proposition 1 (L107–114) | `convex_nonTerminationSet`, `prop1_item2_inhomogeneous_counterexample`, `homogNT_eq_empty_of_no_pos_eigenvalue`, `nonTerminationSet_homogeneous_eq_empty_of_no_pos_eigenvalue` |
| Proposition 2 (L150–159) | `prop2_nt_classification`, `IsSectorBetween.frontier_eq` |
| Algorithm 1 (`NonTermination`, L161–184) | `nonTerminationAlg`, `disc2`, `eig1`, `eig2`, `kerVec`, `eigVecFor` |
| Lemma 1 (L193–202) | `lemma1_frontier_mulVec` |
| Lemma 2 (L213–267) | `lemma2_mulVec_mem_nt` |
| Lemma 3 (L277–294) | `lemma3_frontier_ray_on_guard` |
| Lemma 4 (L300–309) | `lemma4_eigenvector_in_ker_pos` |
| Lemma 5 (L312–318) | `lemma5_eigenvector_in_ker_nonpos` |
| Lemma 6 (L320–328) | `lemma6_pos_and_zero_eigenvalues` |
| Lemma 7 (L330–337) | `lemma7_two_distinct_pos_eigenvalues` |
| Lemma 8 (L339–359) | `lemma8_repeated_pos_eigenvalue` |
| Lemma 9 (L362–377) | `lemma9_pos_neg_eigenvalues_dom_pos` |
| Lemma 10 (L379–397) | `lemma10_pos_neg_eigenvalues_dom_neg` |
| Theorem 1 (Correctness of `NonTermination`, L405–414) | `nonTerminationAlg_correct` |
| Example 1 (L417–468) | `example1_nt` |
| Theorem 2 (L474–475) & Remark 1 (L477–479) | `theorem1_weak_not_semialgebraic`, `theorem1_strict_not_semialgebraic`, `formula_solutionSet_isSemialgebraic`, `p3NT_ne_formula_solutionSet`, `p3StrictNT_ne_formula_solutionSet` |
| Proposition 3 (`P3`, L487–514) | `prop3_p3NT_not_isSemialgebraic`, `p3StrictNT_not_isSemialgebraic` |
| Lemma 11 (L519–527) | `lemma31_cone_subset_p3NT` |
| Lemma 12 (L529–534) | `isClosed_p3NT`, `lemma32_frontier_subset_p3NT` |
| Lemma 13 (L537–548) | `lemma33_mem_frontier_of_mulVec_mem_frontier` |
| Lemma 14 (L550–566) | `lemma34_seq_subset_frontier` |
| Lemma 15 (L569–589) | `lemma35_mvPolynomial_eventually_ne_zero` |

## Formalization Notes

- **Proposition 1, Item 2 (`main.tex:107-114`, `arXiv:1206.0232v1`)**: In Section 2,
  the cited background Proposition 1 is stated for general inhomogeneous loops `P1`
  (`while (B x > b) { x := A x + c }`), including the second item asserting that `NT(P1)` is empty
  whenever `A` has no positive real eigenvalues. For inhomogeneous loops this literal statement
  does not hold: the 1-variable loop `while (x > 0) { x := 0 * x + 1 }` has update matrix `A = 0`
  (no positive eigenvalues), yet `x = 1` does not terminate, as formally witnessed by
  `Papers.arxiv_1206_0232.prop1_item2_inhomogeneous_counterexample`. The paper applies this
  criterion exclusively to homogeneous loops `P2` (`b = 0, c = 0`, `main.tex:169`), for which we
  prove the repaired theorem in every dimension `n : ℕ` via exponential-polynomial decomposition
  of linear recurrences and Cesàro averages (`homogNT_eq_empty_of_no_pos_eigenvalue` and
  `nonTerminationSet_homogeneous_eq_empty_of_no_pos_eigenvalue` for `m ≥ 1` guards). Note that
  Proposition 1, Item 1 (general-dimension decidability of termination of `P1`, cited from
  Tiwari 2004) is a cited background remark not proved in this paper; in two variables for
  homogeneous loops, Algorithm 1 (`nonTerminationAlg_correct`, Theorem 1) yields an explicit
  closed-form computation of `NT(P2)`.
- **Non-strict vs. strict guards in Section 4 (`P3`, `main.tex:489-514`, `arXiv:1206.0232v1`)**:
  Whereas Sections 2–3 define simple linear loops with strict inequalities (`B x > b`), Section 4
  presents the 3-variable counterexample `P3` with the non-strict guard `x₁ + 2 x₂ + x₃ ≥ 0`.
  We formalize `P3` verbatim via `weakHomogNT` (`prop3_p3NT_not_isSemialgebraic`,
  `theorem1_weak_not_semialgebraic`) and additionally prove that the strict-guard loop
  `while (x₁ + 2 x₂ + x₃ > 0) { x := diag(2, 3, 5) x }` has the same boundary sequence
  `p3Seq` on its frontier and hence is also not semialgebraic (`p3StrictNT_not_isSemialgebraic`,
  `theorem1_strict_not_semialgebraic`).
- **Canonical upstream carriers**: Semialgebraicity is stated directly using
  `TauCeti.IsSemialgebraic` (`TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic`), and Remark 1
  (`main.tex:477-479`) connecting Tarski formulae to semialgebraic sets is verified
  against `Cslib.Logic.RealArithmetic.Formula` (`CslibFrontier.Logics.RealArithmetic.Basic`).
  Eigenvalues are expressed via `Mathlib`'s `Module.End.HasEigenvalue (Matrix.toLin' A)`.
