# Completeness of $n$-Tuples of Projections in $C^*$-Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Shanwen Hu and Yifeng Xue, *"Completeness of $n$--tuple of projections in $C^*$--algebras"*
([arXiv:1210.4670v1](https://arxiv.org/abs/1210.4670)).

## Formalization Notes

All citations below refer to the compiled LaTeX source
`main.tex` of
Shanwen Hu and Yifeng Xue, *Completeness of $n$--tuple of projections in $C^*$--algebras*
(`arXiv:1210.4670v1`, 2012-10-17). Each entry documents a literal statement discrepancy under the
paper's standing assumptions, together with a compiling Lean counterexample on canonical carriers
under standard Lean axioms and the corresponding repaired theorem.

---

### 1. Corollary 3.2(2) (`main.tex` line 494)

- **Printed statement**: Let $a \in \mathcal{A}_+$. Then
  $\beta(c) \ge \|c\|^{-1}$ when $a c a = a$ for some $c \in \mathcal{A}_+ \setminus \{0\}$.
- **Discrepancy**: The left-hand side of the conclusion prints $\beta(c)$ instead of $\beta(a)$.
  Under $a c a = a$ with $a \in \mathcal{A}_+$ and $c \in \mathcal{A}_+ \setminus \{0\}$, applying
  Lemma 3.1(5) in a faithful representation yields $\beta(a) \ge \|c\|^{-1}$,
  whereas $\beta(c) = \inf (\sigma(c) \setminus \{0\})$ can be strictly smaller than $\|c\|^{-1}$
  whenever $c$ has multiple distinct nonzero spectral values.
- **Counterexample (`BlockOperators.lean`)**:
  `Papers.arxiv_1210_4670.counterexample_coro4a0_literal_target` constructs
  $a = \mathrm{diag}(1, 0) \in \mathcal{A}_+$ and
  $c = \mathrm{diag}(1, 1/2) \in \mathcal{A}_+ \setminus \{0\}$ in $\mathcal{A} =
  \mathrm{M}_2(\mathbb{C})$ (`CStarMatrix (Fin 2) (Fin 2) ℂ`), verifying $a c a = a$ while
  $\beta(c) = 1/2 < 1 = \|c\|^{-1}$ and $\beta(a) = 1 \ge \|c\|^{-1}$.
- **Repaired statement (`BlockOperators.lean`)**:
  `Papers.arxiv_1210_4670.spectralLowerBound_ge_inv_norm_of_mul_mul_eq` establishes
  `(ENNReal.ofReal ‖c‖)⁻¹ ≤ spectralLowerBound a` (and `‖c‖⁻¹ ≤ (spectralLowerBound a).toReal`
  when `a ≠ 0`).

---

### 2. Proposition 3.5(1) (`main.tex` lines 567 and 603)

- **Printed statement**: Let $T_1, \dots, T_n \in \mathcal{A}_+$ with
  $\gamma = \min\{\beta(T_1), \dots, \beta(T_n)\} > 0$ and $\rho \in (0, \gamma]$ such that
  $\eta = \max_{i \neq j} \|T_i T_j\| < (n - 1)^{-1} \rho^2$. Then for any
  $\delta \in [\eta, (n - 1)^{-1}\rho^2)$, part (1) states
  $\sigma\big(\sum_{i=1}^n T_i^2\big) \setminus \{0\} \subset [\rho^2 - (n - 1)\delta,
  \rho^2 + (n - 1)\delta]$.
- **Discrepancy**: The lower endpoint $\rho^2 - (n - 1)\delta$, as well as parts (2) and (3), hold
  under the stated hypotheses. However, the upper endpoint $\rho^2 + (n - 1)\delta$ requires an
  upper norm bound $\|T_i\| \le \rho$ (or $\le M$ yielding $M^2 + (n - 1)\delta$), because $\rho$
  bounds $\beta(T_i)$ from below while $\|T_i\|$ can be arbitrarily large. (In downstream
  applications to projections in Corollaries 3.6 and 3.8, $T_i = P_i$ satisfies
  $\beta(P_i) = \|P_i\| = 1$, so $\|T_i\| \le \rho = 1$ holds.)
- **Counterexample (`BlockOperators.lean`)**:
  `Papers.arxiv_1210_4670.counterexample_prop4a_literal_upper_bound` constructs nonzero orthogonal
  positive matrices $T_1 = \mathrm{diag}(2, 0)$ and $T_2 = \mathrm{diag}(0, 1)$ in
  $\mathrm{M}_2(\mathbb{C})$ (`CStarMatrix (Fin 2) (Fin 2) ℂ`) with $\beta(T_1) = 2$,
  $\beta(T_2) = 1$, $\gamma = \min\{\beta(T_1), \beta(T_2)\} = 1 > 0$, and $\eta = 0$, verifying
  all stated hypotheses of Proposition 3.5 while
  $4 \in \sigma_{\mathbb{R}}(T_1^2 + T_2^2) \setminus \{0\}$ lies outside
  $[\rho^2 - \delta, \rho^2 + \delta]$ for **every** $\rho \in (0, \gamma] = (0, 1]$ and
  $\delta \in [\eta, (2 - 1)^{-1}\rho^2) = [0, \rho^2)$.
- **Repaired statement (`BlockOperators.lean`)**:
  `Papers.arxiv_1210_4670.spectrum_sum_sq_subset_and_directSum_of_offDiag_lt` proves the
  unconditional lower bound $\rho^2 - (n - 1)\delta \le \lambda$, the general upper bound
  $M^2 + (n - 1)\delta$ under `∀ i, ‖T i‖ ≤ M`, the interval
  $[\rho^2 - (n - 1)\delta, \rho^2 + (n - 1)\delta]$ under `∀ i, ‖T i‖ ≤ ρ`, and parts (2) and
  (3) unconditionally.

---

### 3. Corollary 3.9(2) (`main.tex` line 708)

- **Printed statement**: Let $(\alpha_1, \dots, \alpha_n)$ be linearly independent unit vectors in
  $H$ and $\varepsilon \in (0, 1)$. If
  $|\langle \alpha_i, \alpha_j \rangle| < \frac{\varepsilon}{2(n - 1)}$ for $1 \le i < j \le n$,
  then there exists an $n$-tuple of mutually orthogonal unit vectors $(\beta_1, \dots, \beta_n)$ in
  $H$ such that $\|\alpha_i - \beta_j\| < 2\varepsilon$, $i = 1, \dots, n$.
- **Discrepancy**: The subscript $\beta_j$ in $\|\alpha_i - \beta_j\| < 2\varepsilon$ is a
  typographic slip for $\beta_i$ (as confirmed in line 727 of the proof, which bounds
  $\|\alpha_i - \beta_i\| < 2\varepsilon$). Reading $j$ as universally quantified makes the claim
  false even for an orthonormal pair $\alpha_0, \alpha_1$, since
  $\|\alpha_0 - \beta_0\| < 1/2$ and $\|\alpha_0 - \beta_1\| < 1/2$ would imply
  $\sqrt{2} = \|\beta_0 - \beta_1\| < 1$.
- **Counterexample (`Perturbations.lean`)**:
  `Papers.arxiv_1210_4670.counterexample_coro4d_literal_target` instantiates $H = \mathbb{C}^2$
  (`EuclideanSpace ℂ (Fin 2)`), the standard basis $\alpha_0 = e_0, \alpha_1 = e_1$, and
  $\varepsilon = 1/4$, proving all hypotheses hold while no orthonormal pair $(\beta_0, \beta_1)$
  satisfies $\forall i\, j, \|\alpha_i - \beta_j\| < 2\varepsilon$.
- **Repaired statement (`Perturbations.lean`)**:
  `Papers.arxiv_1210_4670.exists_orthonormal_norm_sub_lt_of_inner_lt` proves the intended bound
  $\|\alpha_i - \beta_i\| < 2\varepsilon$ for all $i$. (Moreover, linear independence of $\alpha$
  is not needed for part (2) under $|\langle \alpha_i, \alpha_j\rangle| <
  \varepsilon / (2(n - 1))$ because it already follows from the near-orthogonality inequality.)

## Source & Attribution

- **Title**: Completeness of $n$--tuple of projections in $C^*$--algebras
- **Authors / Creators**: Shanwen Hu and Yifeng Xue
- **Source**: [https://arxiv.org/abs/1210.4670](https://arxiv.org/abs/1210.4670)
  (`arXiv:1210.4670v1`, 2012-10-17)
- **Copyright**: Copyright © 2012 Shanwen Hu and Yifeng Xue (retained under the Creative Commons
  Attribution 3.0 Unported license; no separate verbatim copyright string appears in the source
  LaTeX).
- **License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
  [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) and
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode).
- **Disclaimer of Warranties**: The underlying source and this derivative work are distributed
  without warranties (Sections 5–6 of CC BY 3.0; see
  [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1210_4670/` and
  `Papers/arxiv_1210_4670.lean`, together with this `README.md` (including
  [Formalization Notes](#formalization-notes)), are an AI-generated formalization adapted from the
  source preprint.
- **Non-Endorsement**: Provided without endorsement by the original authors or arXiv.

## Scope

- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and
  examples across Sections 0–4 of
  `main.tex`
  (`arXiv:1210.4670v1`) are formalized faithfully inside `namespace Papers.arxiv_1210_4670`
  (building on reusable $C^*$-algebra prerequisites in
  [`PaperLib/Analysis/CStarAlgebra/ReducedModulus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CStarAlgebra/ReducedModulus.lean)
  and
  [`PaperLib/Analysis/CStarAlgebra/ProjectionLift.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CStarAlgebra/ProjectionLift.lean)):
  - In **Example 4.7**, the source states *"Let $H$ be a separable complex Hilbert space"* while
    taking projections $R_1, \dots, R_n \notin \mathcal{K}(H)$ so that $\mathcal{Q}(H) =
    \mathcal{B}(H)/\mathcal{K}(H)$ is nontrivial and $\mathbf{PC}_n(\mathcal{Q}(H))$ is nonempty;
    since tuples in $\mathbf{P}_n$ require $n \ge 2$ and $\mathcal{Q}(H) \neq \{0\}$ requires
    $\dim_\mathbb{C} H = \infty$, the formalized theorem
    `Papers.arxiv_1210_4670.pathConnectedSpace_completeProjectionSet_calkinAlgebra` carries the
    standing hypotheses `(hH : ¬ FiniteDimensional ℂ H)` and `(hn : 2 ≤ n)` (and is instantiated
    concretely on $\ell^2(\mathbb{N}, \mathbb{C})$ in
    `Papers.arxiv_1210_4670.witness_calkin_lp_nat_two_path_complete`).
  - Three minor statement discrepancies in `arXiv:1210.4670v1` (Corollary 3.2(2), Proposition
    3.5(1) upper endpoint, and Corollary 3.9(2)) are disproved by compiling counterexamples and
    accompanied by sharp repaired statements documented in [Formalization Notes](#formalization-notes).

## Modules

All paper declarations below reside in `namespace Papers.arxiv_1210_4670`:

- [`Defs.lean`](Papers/arxiv_1210_4670/Defs.lean): Nontrivial projections (`IsNontrivialProjection`), $n$-tuples
  $\mathbf{P}_n(\mathcal{A})$ (`IsProjectionTuple`, `projectionTupleSet`), right ideals
  $a \mathcal{A}$ (`rightIdealSubmodule`), completeness $\mathbf{PC}_n(\mathcal{A})$
  (`IsComplete`, `completeProjectionSet`), invertible-sum tuples $\mathbf{PI}_n(\mathcal{A})$
  (`HasInvertibleSum`, `invertibleSumSet`), orthogonal resolutions $\mathbf{PO}_n(\mathcal{A})$
  (`IsOrthogonalResolution`, `orthogonalResolutionSet`), and concrete non-orthogonal witnesses in
  $\mathrm{M}_2(\mathbb{C})$ and $\mathrm{M}_3(\mathbb{C})$.
- [`PositivePencils.lean`](Papers/arxiv_1210_4670/PositivePencils.lean): Positive-element pencil decompositions and
  characterizations (Lemmas 1.3–1.4), order-unit / corner-inverse utilities, and spectral-ray
  invertibility (Remark 1.5(2)).
- [`EquivalenceCriteria.lean`](Papers/arxiv_1210_4670/EquivalenceCriteria.lean): Eight-way characterization of
  completeness (Theorem 1.2), faithful Hilbert-space representation criteria, $4 \times 4$ operator
  counterexample (Remark 1.5(1)), and Buckholtz's two-projection theorem in $\mathcal{B}(H)$
  (Corollary 1.6).
- [`JoinRepresentations.lean`](Papers/arxiv_1210_4670/JoinRepresentations.lean): Commuting Moore–Penrose inverse and
  Kaplansky orthogonalization (Lemmas 2.1–2.3, Remark 2.2), canonical idempotent partitions and
  orthogonal resolutions $C^*(P_1, \dots, P_n) = C^*(E_1, \dots, E_n)$, weighted-sum inverse
  (Proposition 2.4), and projection joins $P_{i_1} \vee \cdots \vee P_{i_k}$ (Proposition 2.5).
- [`BlockOperators.lean`](Papers/arxiv_1210_4670/BlockOperators.lean): Reduced minimum modulus $\gamma(C)$ in
  $\mathcal{B}(H)$ (Lemma 3.1), spectral lower bound $\beta(a)$ in $\mathcal{A}_+$ (Corollary 3.2,
  with counterexample and repair), block range compression $\hat{T}$ (Lemma 3.3), Hermitian
  Lévy–Desplanques theorem (Lemma 3.4), and spectral/direct-sum estimates for nearly orthogonal
  positive tuples (Proposition 3.5, with counterexample and repair).
- [`Perturbations.lean`](Papers/arxiv_1210_4670/Perturbations.lean): Completeness near $1$ (Corollaries 3.6–3.7),
  quantitative Glimm–Lin orthogonalization (Corollary 3.8), Gram/orthonormal approximation of unit
  vectors (Corollary 3.9, with counterexample and repair), off-diagonal criterion (Theorem 3.10),
  and perturbation openness radius for $\mathbf{PC}_n(\mathcal{A})$ (Corollary 3.11).
- [`ProjectionEquivalence.lean`](Papers/arxiv_1210_4670/ProjectionEquivalence.lean): Continuous unitary path lifting for
  projection paths, equivalence relations $\sim$, $\sim_u$, $\sim_h$ on $\mathbf{PC}_n(\mathcal{A})$
  (Definition 4.1), congruence homotopy (Lemma 4.2, Corollary 4.3), and invertible-congruence
  equivalence criterion (Theorem 4.4).
- [`TopologicalProperties.lean`](Papers/arxiv_1210_4670/TopologicalProperties.lean): Openness of $\mathbf{PI}_n(\mathcal{A})$
  in $\mathbf{P}_n(\mathcal{A})$, clopenness of $\mathbf{PC}_n(\mathcal{A})$ in
  $\mathbf{PI}_n(\mathcal{A})$, strong deformation retraction onto $\mathbf{PO}_n(\mathcal{A})$,
  local path-connectedness of $\mathbf{PC}_n(\mathcal{A})$, and $\mathrm{GL}_0(\mathcal{A})$
  characterization of connected components (Proposition 4.5).
- [`ConnectedComponentExamples.lean`](Papers/arxiv_1210_4670/ConnectedComponentExamples.lean): Connected-component trace
  invariant $\rho$ and connectedness vs. disconnectedness on $\mathrm{M}_k(\mathbb{C})$
  (Example 4.6), and path-connectedness of $\mathbf{PC}_n(\mathcal{Q}(H))$ for separable
  infinite-dimensional Hilbert spaces instantiated on $\ell^2(\mathbb{N}, \mathbb{C})$
  (Example 4.7).

## Source-to-Lean Correspondence (`arXiv:1210.4670v1`)

All declarations listed below are in `namespace Papers.arxiv_1210_4670`:

| Source Result (`main.tex`) | Lines | Lean Declaration(s) (`Papers.arxiv_1210_4670.*`) | Module |
| :--- | :--- | :--- | :--- |
| $\mathbf{P}_n(\mathcal{A}), \mathbf{PC}_n(\mathcal{A})$, Def. 1.1 | L93–96, L120–123 | `IsProjectionTuple`, `projectionTupleSet`, `IsDirectSumDecomposition`, `IsComplete`, `completeProjectionSet` | `Defs` |
| Theorem 1.2 | L125–142 | `isComplete_tfae`, `isComplete_iff_of_injective_starAlgHom`, `isComplete_iff_directSum_range`, `isComplete_iff_directSum_range_of_injective` | `EquivalenceCriteria` |
| Lemma 1.3 | L148–166 | `exists_nontrivialProjection_conj_sqrt_of_forall_real_isUnit` | `PositivePencils` |
| Lemma 1.4 | L168–214 | `positive_pair_invertible_pencil_tfae` | `PositivePencils` |
| Remark 1.5(1) | L297–309 | `exists_finThree_sub_other_isUnit_not_isComplete`, `exists_finThree_sub_other_isUnit_not_isComplete_clm` | `EquivalenceCriteria` |
| Remark 1.5(2) | L311–313 | `isUnit_sum_other_sub_smul_of_hasInvertibleSum` | `PositivePencils` |
| Corollary 1.6 | L316–326 | `directSum_range_finTwo_iff_isUnit_sub` | `EquivalenceCriteria` |
| Lemma 2.1, Remark 2.2 | L332–346 | `existsUnique_moorePenrose_of_isolated`, `moorePenrose_eq_inv_of_zero_notMem_spectrum` | `JoinRepresentations` |
| Lemma 2.3 | L349–356 | `idempotent_orthogonalize_existsUnique` | `JoinRepresentations` |
| Eq. (2.1), $C^*(P_i)=C^*(E_i)$ | L358–371 | `IsComplete.completeIdempotent`, `IsComplete.completeOrthogProj`, `IsComplete.topologicalClosure_adjoin_eq_completeIdempotent`, `IsComplete.isOrthogonalResolution_completeOrthogProj` | `JoinRepresentations` |
| Proposition 2.4 | L373–382 | `IsComplete.inv_weighted_sum_eq` | `JoinRepresentations` |
| Projection join, Prop. 2.5, Eqs. (2.2)–(2.3) | L384–466 | `IsComplete.subtupleJoin`, `IsComplete.isStarProjection_subtupleJoin`, `IsComplete.le_subtupleJoin`, `IsComplete.subtupleJoin_le`, `IsComplete.subtupleJoin_eq_corner_inv`, `IsComplete.subtupleJoin_eq_sq_add_compl_inv` | `JoinRepresentations` |
| Lemma 3.1 | L477–486 | `reducedMinModulus_properties` | `BlockOperators` |
| Corollary 3.2 | L490–496 | `spectralLowerBound_pos_iff_zero_isolated`, `spectralLowerBound_ge_inv_norm_of_mul_mul_eq` (repaired), `counterexample_coro4a0_literal_target` | `BlockOperators` |
| Lemma 3.3, Eq. (3.1) | L498–550 | `blockGramMatrix`, `blockRangeCompression`, `blockRangeCompression_isUnit_properties` | `BlockOperators` |
| Lemma 3.4 | L553–556 | `isUnit_and_posDef_of_isHermitian_strictDiagDom` | `BlockOperators` |
| Proposition 3.5 | L558–625 | `spectrum_sum_sq_subset_and_directSum_of_offDiag_lt` (repaired), `counterexample_prop4a_literal_upper_bound` | `BlockOperators` |
| Corollaries 3.6 & 3.7 | L630–654 | `IsProjectionTuple.isComplete_of_norm_sum_sub_one_lt`, `directSum_range_of_norm_sum_sub_one_lt` | `Perturbations` |
| Corollary 3.8 | L666–697 | `exists_orthogonal_projectionTuple_norm_sub_lt` | `Perturbations` |
| Corollary 3.9 | L701–730 | `exists_pos_isUnit_orthonormal_of_linearIndependent`, `exists_orthonormal_norm_sub_lt_of_inner_lt` (repaired), `counterexample_coro4d_literal_target` | `Perturbations` |
| Theorem 3.10 | L734–754 | `isComplete_iff_exists_unit_sum_and_norm_mul_inv_mul_lt` | `Perturbations` |
| Corollary 3.11 | L756–774 | `IsComplete.isComplete_of_norm_sub_lt` | `Perturbations` |
| $\mathbf{PI}_n(\mathcal{A}), \mathbf{PO}_n(\mathcal{A})$ | L784–785 | `HasInvertibleSum`, `invertibleSumSet`, `IsOrthogonalResolution`, `orthogonalResolutionSet` | `Defs` |
| Definition 4.1 | L788–809 | `IsTupleEquiv`, `IsTupleUnitaryEquiv`, `IsTupleHomotopic`, `IsTupleHomotopic.isTupleEquiv`, `IsTupleUnitaryEquiv.isTupleHomotopic` | `ProjectionEquivalence` |
| Lemma 4.2 | L811–834 | `IsComplete.congruence_isComplete_and_isTupleHomotopic` | `ProjectionEquivalence` |
| Corollary 4.3 | L839–842 | `IsComplete.isTupleHomotopic_completeOrthogProj` | `ProjectionEquivalence` |
| Theorem 4.4 | L844–880 | `isTupleEquiv_tfae_of_isComplete` | `ProjectionEquivalence` |
| Proposition 4.5(1)–(5) | L882–957 | `isOpen_invertibleSumSet_in_projectionTupleSet`, `isClopen_completeProjectionSet_in_invertibleSumSet`, `exists_strongDeformationRetraction_completeProjectionSet_orthogonalResolutionSet`, `instLocallyPathConnectedSpaceCompleteProjectionSet`, `locallyConnectedSpace_completeProjectionSet`, `connectedComponent_eq_iff_exists_mem_connectedComponent_one` | `TopologicalProperties` |
| Example 4.6 | L961–977 | `pathConnectedSpace_unitary_cstarMatrix`, `matrixTraceTupleInvariant`, `coe_matrixTraceTupleInvariant_eq_trace`, `matrixCompleteTuple_trace_properties`, `connectedComponent_cstarMatrix_eq_iff`, `pathConnectedSpace_completeProjectionSet_cstarMatrix_self`, `connectedSpace_completeProjectionSet_cstarMatrix_self`, `not_connectedSpace_completeProjectionSet_cstarMatrix` | `ConnectedComponentExamples` |
| Example 4.7 | L979–999 | `pathConnectedSpace_completeProjectionSet_calkinAlgebra`, `witness_calkin_lp_nat_two_path_complete` | `ConnectedComponentExamples` |

## Statement Discrepancies

See [Formalization Notes](#formalization-notes) for the three compiled-source discrepancies in `arXiv:1210.4670v1`
(`Corollary 3.2(2)`, `Proposition 3.5(1)`, and `Corollary 3.9(2)`), together with their compiling
counterexamples and repaired theorems.
