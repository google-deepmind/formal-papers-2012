# About the Bound of the $C^*$ Exponential Length (`arXiv:1212.6809`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qingfei Pan and Kun Wang, *"About the bound of the $C^*$ exponential
length"* (`arXiv:1212.6809`), establishing counterexamples to N. C. Phillips's conjectured $\pi$
upper bound on the $C^*$ exponential length $\mathrm{cel}(u)$ for determinant-$1$ unitaries in
$U_0(M_n(C([0,1], \mathbb{C})))$ and for elements of the norm-closed commutator subgroup $CU(A)$
in unital simple AH-type inductive limit $C^*$-algebras.

All declarations in `Papers.arxiv_1212_6809` and its supporting `PaperLib` modules are
proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external axioms. Every compiled definition, lemma, proposition, remark, example,
theorem, and corollary in `main.tex` is formalized in full.

## Source & Attribution

- **Title**: *About the bound of the $C^*$ exponential length*
- **Author(s)**: Qingfei Pan, Kun Wang
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification (CC-PDDC).
- **Source**: https://arxiv.org/abs/1212.6809 (`arXiv:1212.6809v3`); arXiv math.OA (first posted Dec. 2012; revised preprint citing Lin 2014)
- **Source Paper License**: CC-PDDC — Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

| Source item | Lean 4 declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Definition 2.1: $\det(u)$ | `detMap`, `detMap_apply`, `detMap_one`, `detMap_mul` | `Defs.lean` |
| §2 Definition 2.2 & Remark 2.3: $\mathrm{cel}(u)$ & Ringrose characterization | `CStarAlgebra.eExpLength`, `CStarAlgebra.expLength`, `CStarAlgebra.eExpLength_eq_iInf_unitaryPathLength`, `CStarAlgebra.expLength_eq_sInf_pathLength` | `PaperLib.Analysis.CStarAlgebra.ExponentialLength` |
| §2 Lemma 2.4: $\mathrm{cel}(e^{it\alpha})$ | `expLinearUnitary_cel_formula`, `expLength_expLinearUnitary_eq_abs`, `expLength_expLinearUnitary_eq_iInf_max`, `exists_expLength_expLinearUnitary_eq_max` | `CircleLength.lean` |
| §3 Lemma 3.1: smooth simple-spectrum $C^\infty$ perturbation | `exists_skewHerm_exp_noRepeated`, `lemma_deri_of_one_le`, `lemma_deri_infty`, `lemma_deri` | `AvoidRepeatedEigenvalues.lean` |
| §3 Corollary 3.3: arc-length-preserving approximation (+ endpoint-preserving `Moreover`) | `exists_contDiffOn_approx_leng`, `corollary_leng`, `corollary_leng_of_noRepeated_one` | `PathApproximation.lean` |
| §3 Definition 3.4 & Lemma 3.5: $P^k Y$ metric & covering map | `distinctTupleSet`, `distinctSymSet`, `symBottleneckDist_ofFn_eq_inf'_sup`, `isCoveringMap_symOfFn_distinct` | `EigenvalueLifting.lean` |
| §3 Lemma 3.6: 2D symmetric-power lifting | `exists_continuous_path_lift_of_mem_distinctSymSet`, `exists_continuous_homotopy_lift_of_mem_distinctSymSet` | `EigenvalueLifting.lean` |
| §3 Remark 3.7: continuous unitary diagonalization | `remark_simple_unitary_diag` | `SpectralVariation.lean` |
| §3 Proposition 3.8: Bhatia–Davis inequality | `prop_we_sym`, `bhatiaDavis_unitary_sym`, `prop_we_inf'_sup`, `prop_we` | `SpectralVariation.lean` |
| §3 Lemma 3.9: path-length eigenvalue bound | `lemma_ca`, `lemma_ca_circle`, `lemma_ca_sup` | `SpectralVariation.lean` |
| §3 Example 3.10: $10 \times 10$ counterexample unitary | `ex1Unitary`, `detMap_ex1Unitary`, `ex1Unitary_mem_pathComponentOne`, `ex1Unitary_mem_unitaryCommutatorClosure`, `example_ex1_summary` | `Defs.lean`, `SimpleInductiveLimit.lean`, `MatrixCounterexample.lean` |
| §3 Theorem 3.11 & Abstract/Introduction | `theorem_3_11`, `expLength_ex1Unitary_ge`, `pi_lt_expLength_ex1Unitary` | `MatrixCounterexample.lean` |
| §3 Example 3.12: Goodearl-type simple inductive limit | `ex2Algebra`, `ex2StepMap`, `ex2Connect`, `ex2Limit`, `ex2Embed`, `Ex2ProdHyp`, `isSimpleCStarAlgebra_ex2Limit`, `exists_ex2_witness` | `Defs.lean`, `SimpleInductiveLimit.lean` |
| §3 Lemma 3.13: ordered-tuple isometry $P^L \mathbb{R} \to \mathbb{R}^L$ | `sortTuple`, `sortSym`, `dist_sortSym_eq_bottleneckDist`, `isometry_sortSym` | `SimpleInductiveLimit.lean` |
| §3 Theorem 3.14: stage lower bound for $u_\varepsilon$ (incl. Thomsen equivalence) | `thomsen_diag_approx_unitary_equiv`, `theorem_th2` | `SimpleInductiveLimit.lean`, `InductiveLimitCounterexample.lean` |
| §3 Corollary 3.15 & $CU(A)$ criterion | `detMap_eq_one_of_mem_unitaryCommutatorClosure`, `ex2Embed_ex1Unitary_mem_unitaryCommutatorClosure`, `corollary_co3` | `SimpleInductiveLimit.lean`, `InductiveLimitCounterexample.lean` |
| §3 Remark 3.16 & simple AH $2\pi - \varepsilon$ bound | `ex2RemarkUnitary`, `ex2RemarkUnitary_mem_pathComponentOne`, `ex2Embed_ex2RemarkUnitary_mem_unitaryCommutatorClosure`, `remark_3_16`, `exists_simpleCStarAlgebra_commutator_expLength_ge_two_pi_sub` | `Defs.lean`, `SimpleInductiveLimit.lean`, `InductiveLimitCounterexample.lean` |

## Indexing Convention for Example 3.12

In `Defs.lean` and downstream modules, stages of the sequential inductive system are indexed by
`ℕ` starting at `0` rather than `1`:
- `ex2Algebra k 0` equals $M_{10}(C([0,1], \mathbb{C}))$, corresponding to $A_1$ in the paper;
  `ex2Algebra k (n + 1) = M_{10 ^ k n}(ex2Algebra k n)` corresponds to $A_{n+2}$.
- Consequently, `k 0` corresponds to $k_2$, `x 0` corresponds to $x_1$, and `ex2Embed x k 0`
  corresponds to $\varphi_{1, \infty}$.
- For Remark 3.16, `ex2RemarkUnitary k i : unitary (ex2Algebra k (i + 1))` lives at stage
  `i + 1` (block matrix size $10^{k_i} \times 10^{k_i}$ over `ex2Algebra k i`), directly matching
  the paper's $10^{k_i} \times 10^{k_i}$ block unitary embedded into `ex2Limit x k` via
  `ex2Embed x k (i + 1)`.

## Module Architecture

- `Papers/arxiv_1212_6809.lean`: Root export re-exporting all 10 paper modules.
- `Papers/arxiv_1212_6809/Defs.lean`: Core matrix/continuous-function equivalences, pointwise
  determinants, `HasNoRepeatedEigenvalues`, `expLinearUnitary`, `diagAffineUnitary`, `ex1Unitary`,
  `uEps`, and the inductive system `ex2Algebra`, `ex2StepMap`, `ex2Limit`, `ex2FlatEquiv`, and
  `ex2RemarkUnitary`.
- `Papers/arxiv_1212_6809/EigenvalueLifting.lean`: Distinct configuration spaces on `Sym`,
  bottleneck metric characterization, covering-space lifting (Lemmas 3.5 and 3.6), and spectral
  continuity of `U(k)`.
- `Papers/arxiv_1212_6809/CircleLength.lean`: Continuous square phase-lift bounds, Lemma 2.4,
  and `arccos` endpoint-perturbation lower bounds on `U(C([0,1], ℂ))`.
- `Papers/arxiv_1212_6809/AvoidRepeatedEigenvalues.lean`: Real subspace dimension counts for
  skew-Hermitian/Hermitian matrices, Sard-transversal avoidance of repeated eigenvalues, and
  Lemma 3.1.
- `Papers/arxiv_1212_6809/SimpleInductiveLimit.lean`: Goodearl-style simplicity and witness
  construction for `ex2Limit` (Example 3.12), Lemma 3.13, Thomsen's approximate unitary
  equivalence for diagonal unitaries, and $CU(A)$ commutator-closure results.
- `Papers/arxiv_1212_6809/SpectralVariation.lean`: Bhatia–Davis unitary spectral variation
  (Proposition 3.8), global continuous diagonalization (Remark 3.7), and Lemma 3.9.
- `Papers/arxiv_1212_6809/SmoothMatrixPath.lean`: Local matrix unitary logarithm, rectifiable
  partition selection, smooth 1D approximation, and 2D smooth arc-length stability estimates.
- `Papers/arxiv_1212_6809/PathApproximation.lean`: Smooth 2D interpolation and both parts of
  Corollary 3.3.
- `Papers/arxiv_1212_6809/MatrixCounterexample.lean`: Example 3.10, Theorem 3.11, and
  $\pi < \mathrm{cel}(\mathrm{ex1Unitary})$.
- `Papers/arxiv_1212_6809/InductiveLimitCounterexample.lean`: Sorted-branch counting induction,
  Theorem 3.14, Corollary 3.15, Remark 3.16, and existence of simple $C^*$-algebras with
  elements of $CU(A) \cap \mathcal{U}_0(A)$ having exponential length arbitrarily close to $2\pi$.

### Supporting Library Modules

- `PaperLib/Analysis/CStarAlgebra/SeqInductiveLimit.lean`: Universe-polymorphic sequential
  inductive limits of unital complex $C^*$-algebras, connecting homomorphisms, universal property,
  and closed-ideal lifting.
- `PaperLib/Analysis/CStarAlgebra/ExponentialLength.lean`: Ringrose's $C^*$ exponential
  length, coincidence with the infimum of unitary path arc lengths (Ringrose 1983, Theorem 2.6),
  inductive-limit formula for `expLength`, norm-closed unitary commutator subgroup
  `unitaryCommutatorClosure`, and concrete $\mathbb{C}$ witnesses.

## Building

```bash
lake build
```

## Formalization Notes

All definitions, lemmas, propositions, remarks, examples, theorems, and corollaries in
`arXiv:1212.6809` (Qingfei Pan and Kun Wang, *About the bound of the $C^*$ exponential length*)
are formalized faithfully under standard Lean axioms. The following minor formalization
conventions are made explicit:

- **Explicit rectifiability hypothesis in Corollary 3.3 (`corollary_leng`,
  `exists_contDiffOn_approx_leng`, `corollary_leng_of_noRepeated_one`)**: The Lean statements
  explicitly assume `hrect : CStarAlgebra.unitaryPathLength F_tilde < ⊤`, i.e., that the input
  path $\widetilde{F}$ is rectifiable. This assumption is implicit in the paper's proof and in
  the finite length-difference conclusion $|\mathrm{length}(\widetilde{F}) - \mathrm{length}(F)| < \varepsilon$.
- **Regularity variants for Lemma 3.1**: `lemma_deri_infty` formalizes the paper's $C^\infty$
  smooth statement (`ContDiffOn ℝ ∞`), while `lemma_deri_of_one_le` covers all regularity orders
  `1 ≤ m : ℕ∞ω` and `lemma_deri` specializes to real-analytic (`ContDiffOn ℝ ⊤`) families.
- **Zero-based stage indexing in Example 3.12**: As described in the indexing convention section
  above, the sequential inductive system `ex2Algebra` is indexed starting at `0` rather than `1`.
