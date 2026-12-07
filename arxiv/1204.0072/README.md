# Formalization of *Generalized fuzzy rough sets based on fuzzy coverings* (`arXiv:1204.0072v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of
*Generalized fuzzy rough sets based on fuzzy coverings* by Guangming Lang, Qingguo Li, and Lankun Guo
(`arXiv:1204.0072v2`, `main.tex`), together with the corresponding
compiling counterexamples and amended statements in `Papers/arxiv_1204_0072/`.

### 1. Substantive Statement Discrepancies (with Compiling Counterexamples and Repairs)

1. **Corollary 3.33 (`main.tex:1236–1241`)**:
   - *Claim in source*: If $\mathscr{C}_1, \mathscr{C}_2$ are irreducible fuzzy coverings of $U$ with
     $\overline{X}_{\mathscr{C}_1} = \overline{X}_{\mathscr{C}_2}$ for all $X \subseteq U$, then
     $\mathscr{C}_1 = \mathscr{C}_2$.
   - *Discrepancy*: Unlike the lower approximation operator (Theorem 3.32), upper approximations do
     not distinguish distinct irreducible fuzzy coverings, because an intermediate fuzzy set $C_M$
     already expressible via intersections can still fail to be a supremum of elements of
     $\mathscr{C}_2$ while preserving all upper approximations.
   - *Witness and repairs*: `cor3_33_counterexample` (`Papers/arxiv_1204_0072/Reducibility.lean`)
     exhibits two distinct finite irreducible fuzzy coverings on `Fin 2` with identical upper
     approximations for every fuzzy set. Repaired via lower approximations on members in
     `cor3_33_repaired`, and via cross-covering lower-approximation support positivity in
     `cor3_33_repaired_of_upperApprox`.

2. **Corollary 3.36 (`main.tex:1289–1295`)**:
   - *Claim in source*: For $\mathscr{C}_1, \mathscr{C}_2 \in C(U)$,
     $\overline{X}_{\mathscr{C}_1} = \overline{X}_{\mathscr{C}_2}$ for all $X$ if and only if
     $RED(\mathscr{C}_1) = RED(\mathscr{C}_2)$.
   - *Discrepancy*: The backward direction holds for finite fuzzy coverings (`cor3_36_backward`),
     while the forward direction fails for the same reason as Corollary 3.33.
   - *Witness and repairs*: `cor3_36_counterexample` (`Papers/arxiv_1204_0072/Reducibility.lean`)
     refutes the forward direction on `Fin 2`. `cor3_36_backward` proves the backward implication
     for finite coverings, and `cor3_36_repaired_iff` establishes the sharp equivalence under
     cross-covering lower-approximation support positivity.

3. **Proposition 3.56 (`main.tex:1660–1668`)**:
   - *Claim in source*: $(C(U), \cap, \cup)$ is a lattice.
   - *Discrepancy*: Under the covering operations of Definitions 3.47, 3.50, and 3.53,
     `coveringInter` fails idempotence ($\mathscr{C} \cap \mathscr{C} \neq \mathscr{C}$), both
     absorption laws fail ($\mathscr{C}_1 \cup (\mathscr{C}_1 \cap \mathscr{C}_2) \neq
     \mathscr{C}_1$ and $\mathscr{C}_1 \cap (\mathscr{C}_1 \cup \mathscr{C}_2) \neq \mathscr{C}_1$),
     and `coveringCoarser` ($\leq$) fails antisymmetry (it is only a preorder).
   - *Witness and repairs*: `prop3_56_counterexample` (`Papers/arxiv_1204_0072/CoveringAlgebra.lean`)
     witnesses all three failures on `Fin 2`. Repaired algebraic structure is proved in
     `prop3_56_repaired` (preorder with `coveringUnion` as least upper bound, `topFuzzyCovering` as
     greatest element, and `coveringInter` closed, idempotent, commutative, and associative on induced
     coverings) and bundled in `inducedCoveringSemilattice` (`SemilatticeInf` on finite induced
     coverings over a finite universe).

4. **Proposition 3.58 (`main.tex:1689–1695`)**:
   - *Claim in source*: $(U, C(U) \cup \{\emptyset\})$ is a topological space.
   - *Discrepancy*: $C(U)$ consists of *families* of fuzzy sets on $U$, whereas a topology on $U$ is
     a family of *subsets* of $U$ (or, under Chang's fuzzy topology, a collection of fuzzy sets on $U$
     containing $\bot$ and $\top$ and closed under finite meets and arbitrary joins). Neither
     reading satisfies the topology axioms: (a) as subsets of $[0, 1]^U$, `Set.univ` is absent and
     binary intersections fail; (b) taking $\bigcup_{\mathscr{C} \in C(U)} \mathscr{C}$ omits
     $\bot$ and fails binary meets; (c) taking $\mathscr{C} \cup \{\bot\}$ for a given
     $\mathscr{C}$ omits $\top$ and fails binary joins.
   - *Witness*: `prop3_58_counterexample` (`Papers/arxiv_1204_0072/CoveringAlgebra.lean`) verifies
     all three failures on `Fin 2`.

5. **Corollary 4.4(2) and (4) (`main.tex:1850–1864`)**:
   - *Claim in source*: Setting $R(x, y) := C_x(y)$ for a fuzzy covering $\mathscr{C}$ and
     $\alpha := \min_{x \in U_1} C_x(x)$, (2) $R$ is symmetric if $C_x(x) = C_y(y)$ for all
     $x, y \in U_1$, and (4) $R$ is a fuzzy equivalence relation if $\alpha = 1$.
   - *Discrepancy*: Equal diagonal values $C_x(x) = C_y(y)$ (even $C_x(x) = 1$ everywhere, so
     $\alpha = 1$) do not force $C_x(y) = C_y(x)$ for $x \neq y$.
   - *Witness and repairs*: `cor4_4_counterexample` (`Papers/arxiv_1204_0072/ConsistentMaps.lean`)
     exhibits a two-element fuzzy covering on `Fin 2` with $C_x(x) = 1$ for every $x$ yet
     $C_0(1) = 1 \neq 0 = C_1(0)$. Repaired under neighborhood support symmetry
     (`0 < C_x(y) → 0 < C_y(x)`) in `cor4_4_2_repaired` and `cor4_4_4_repaired_iff`.

6. **Theorem 4.18(1) (`main.tex:2112–2118`)**:
   - *Claim in source*: For any mapping $f : U_1 \to U_2$ and $\mathscr{C}_1, \mathscr{C}_2 \in
     C(U_1)$, $f(\mathscr{C}_1 \cap \mathscr{C}_2) \subseteq f(\mathscr{C}_1) \cap
     f(\mathscr{C}_2)$.
   - *Discrepancy*: Without consistency of $f$, Zadeh's pushforward $\hat{f}$ only satisfies
     $\hat{f}(A \cap B) \subseteq \hat{f}(A) \cap \hat{f}(B)$ rather than equality, and point
     neighborhoods in $f(\mathscr{C}_i)$ need not be the pushforwards of neighborhoods in
     $\mathscr{C}_i$. Consequently, $f(\mathscr{C}_1 \cap \mathscr{C}_2) \subseteq
     f(\mathscr{C}_1) \cap f(\mathscr{C}_2)$ can fail even when $f$ is surjective.
   - *Witness and repair*: `thm4_18_1_counterexample` (`Papers/arxiv_1204_0072/ConsistentMaps.lean`)
     exhibits a surjection `Fin 2 → Fin 1` violating the inclusion; equality under consistency is
     proved in `coveringPushforward_coveringInter_of_isConsistent`.

7. **Algorithm 5.7 (`main.tex:2331–2358`)**:
   - *Claim in source*: Defining equivalence classes $U_1 / R_{\mathscr{C}_i}$ via equality of point
     neighborhoods ($R_{\mathscr{C}_i} = \{(x, y) \mid C_{ix} = C_{iy}\}$, Definition 5.6) and
     forming the quotient projection $f : U_1 \to U_1 / \Delta_1$ always yields a homomorphism
     preserving reducts via Theorem 5.4.
   - *Discrepancy*: Equality of point neighborhoods $C_{ix} = C_{iy}$ is strictly coarser than
     equality of all covering member values $C(x) = C(y)$ for all $C \in \mathscr{C}_i$. As a
     result, the quotient map by `systemSetoid Δ₁` need not satisfy `IsConsistent` (and thus fails
     `IsHomomorphism`), and a reduct of the quotient system can fail to correspond to a reduct of
     the original system.
   - *Witness and repairs*: `alg5_7_counterexample` (`Papers/arxiv_1204_0072/Compression.lean`)
     exhibits a two-covering system `alg5_7_Delta` on `Fin 2` where the quotient map by
     `systemSetoid alg5_7_Delta` fails `IsHomomorphism` and `{q(alg5_7_C1)}` is a reduct of
     `q(alg5_7_Delta)` even though `{alg5_7_C1}` is not a reduct of `alg5_7_Delta`. Repaired
     conditionally under fiber consistency on `systemSetoid`-classes (`alg5_7_repaired_of_fiber_consistent`)
     and unconditionally via `consistentSystemSetoid` (`alg5_7_repaired_universal`,
     `consistentSystemSetoid_universal_factorization`).

### 2. Minor Exposition and Typographical Notes

- **Definition 3.53 inequality direction (`main.tex:1615`)**: The prose restatement writes
  $C^{\ast}(x) \le C(x)$ instead of $C(x) \le C^{\ast}(x)$, whereas the definition (`main.tex:1609`),
  Example 3.54, and Proposition 3.55 all use $C \subseteq C^{\ast}$.
- **Example 3.51 lower approximation entry (`main.tex:1586`)**: The $x_3$-coefficient of
  $\underline{X}_{\mathscr{C}_1}$ is printed as $0.4$ instead of $0.5$ (from $C_{21}(x_3) = 0.5$);
  the non-inclusion assertions in Example 3.51 remain true and are proved in `interUpperApprox_not_le`.
- **Relational vs. covering consistency remark (`main.tex:1810–1816`)**: The prose restates
  Definition 2.7 with constancy in only the second argument of $R$; without symmetry of $R$,
  covering consistency with respect to $\{R_x \mid x \in U_1\}$ is strictly weaker than relational
  consistency (`IsFuzzyRelConsistent`), as shown in `exists_isConsistent_not_isFuzzyRelConsistent`
  and reconciled under symmetry in `isFuzzyRelConsistent_iff_isConsistent_of_isFuzzySymmetric`
  (`Papers/arxiv_1204_0072/ConsistentMaps.lean`).
- **Domain guards for infinite sets and division by zero**: The paper implicitly assumes finite
  coverings when forming neighborhoods `𝒞.neighborhood x` (`pos_neighborhood_self`) and implicitly
  guards denominators in $\mu_{\mathscr{C}}(X)$ (Definition 3.59) and $\mu^{\alpha\beta}_{\mathscr{C}}(X)$
  (Definition 3.60); in Lean these finiteness and positivity assumptions are made explicit where
  needed (`roughnessMeasure_bounds`, `alphaBetaRoughness_bounds`).

## Source & Attribution

- **Title**: *Generalized fuzzy rough sets based on fuzzy coverings*
- **Author(s)**: Guangming Lang, Qingguo Li, Lankun Guo
- **Copyright**: Copyright © 2012 Guangming Lang, Qingguo Li, Lankun Guo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1204.0072 (`arXiv:1204.0072v2`); arXiv cs.IT (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every compiled definition, proposition, theorem, corollary, algorithm, remark, and concrete example/table** in `main.tex` (`arXiv:1204.0072v2`, lines 1–2945 up to `\end{document}`), formalized strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Seven mathematical claims in the paper do not hold as stated; for each of these, the formalization supplies a compiling counterexample under all standing paper assumptions together with proved adjusted formulations, documented in `## Formalization Notes`.

### Canonical Shared Carriers

- `unitInterval` (`Mathlib.Topology.UnitInterval`), `Setoid.IsPartition` / `Setoid.classes` (`Mathlib.Order.Setoid.Partition`)
- `FuzzySet.IsNonNullFuzzySet`, `FuzzySet.IsCrispFuzzySet`, `FuzzySet.fuzzyCompl`, `FuzzySet.crispFuzzySet` (`PaperLib.Logic.ManyValued.CompositionalInference`)
- `FuzzySet.ClassicalCovering`, `FuzzySet.FuzzyCovering`, `FuzzySet.IsAlphaReflexive`, `FuzzySet.IsFuzzyReflexive`, `FuzzySet.IsFuzzySymmetric`, `FuzzySet.IsFuzzyTransitive`, `FuzzySet.IsFuzzySimilarity`, `FuzzySet.IsFuzzyEquivalence` (`PaperLib.Logic.ManyValued.FuzzyCovering`)

## Module Map

| File | Scope (`main.tex` / `arXiv:1204.0072v2`) | Key Declarations |
|:--- |:--- |:--- |
| `PaperLib/Logic/ManyValued/FuzzyCovering.lean` | Paper-independent classical & fuzzy coverings, neighborhoods, induced coverings, fuzzy relation classes | `FuzzySet.ClassicalCovering`, `FuzzySet.FuzzyCovering`, `FuzzySet.FuzzyCovering.neighborhood`, `FuzzySet.FuzzyCovering.inducedCovering`, `FuzzySet.IsFuzzyEquivalence`, `FuzzySet.FuzzyCovering.ofAlphaReflexive` |
| `Papers/arxiv_1204_0072/Basic.lean` | Paper-specific operators across §§2–5 | `familyNeighborhood`, `familyInducedCovering`, `lowerApprox`, `upperApprox`, `fuzzySubcoverings`, `IsReducibleElem`, `IsIntersectionalElem`, `coveringUnion`, `coveringInter`, `coveringCoarser`, `roughnessMeasure`, `alphaBetaRoughness`, `IsConsistent`, `fuzzyPushforward`, `fuzzyPullback`, `IsHomomorphism`, `IsReduct`, `systemCore`, `coveringSetoid`, `systemSetoid` |
| `Papers/arxiv_1204_0072/Approximations.lean` | §§3.1–3.2 neighborhoods, approximations, and fuzzy subcoverings | `neighborhood_le_of_pos`, `neighborhood_eq_of_pos`, `lowerApprox_*` / `upperApprox_*` (Prop 3.9(1)–(8)), `not_*` refutations (Prop 3.10(1)–(8)), `lowerApprox_eq_iff_isUnionOfCovering`, `iSup_neighborhood_le_upperApprox`, `upperApprox_eq_of_lowerApprox_eq`, `lowerApprox_eq_iff_lowerApprox_mem_eq`, `upperApprox_le_sInf_subcoverings`, `not_sInf_subcoverings_le_upperApprox`, `sInf_subcoverings_sdiff_self` |
| `Papers/arxiv_1204_0072/Reducibility.lean` | §3.3 reducibility, `RED(𝒞)`, uniqueness, union closure, Cor 3.33 & 3.36 formalization notes | `removeReducible`, `isReducibleElem_removeReducible_iff`, `lowerApprox_removeReducible`, `upperApprox_removeReducible`, `irreducibleCore`, `eq_of_isIrreducibleCovering_of_lowerApprox_eq`, `cor3_33_counterexample`, `cor3_33_repaired`, `cor3_33_repaired_of_upperApprox`, `lowerApprox_eq_iff_irreducibleSet_eq`, `ex3_35_*`, `cor3_36_counterexample`, `cor3_36_backward`, `cor3_36_repaired_iff`, `unionClosure`, `neighborhood_irreducibleCore` |
| `Papers/arxiv_1204_0072/CoveringOperations.lean` | §2 partition remarks, Ex 2.4–2.5 (Table 1), Ex 2.9, Ex 3.5, Ex 3.7, §3.4 intersectionality (3.42–3.46) | `exists_classicalCovering_of_isPartition`, `classicalFamilyInducedCovering_isPartition`, `ex2_4_Delta`, `ex2_5_Delta`, `ex2_9_Delta`, `ex3_5_neighborhoods`, `ex3_7_familyNeighborhoods`, `removeIntersectional`, `neighborhood_removeIntersectional`, `nonIntersectionalCore`, `nonIntersectionalCore_idem`, `ex3_43_*`, `ex3_45_*` |
| `Papers/arxiv_1204_0072/CoveringAlgebra.lean` | §3.4 union/intersection, coarsening, Prop 3.56 & 3.58 formalization notes, roughness measures (3.47–3.61) | `coveringUnion_neighborhood`, `coveringInter_eq_inducedCovering_union`, `coveringInter_neighborhood`, `prop3_56_counterexample`, `topFuzzyCovering`, `inducedCoveringSemilattice`, `prop3_56_repaired`, `iInf_exSeqCovering_neighborhood_eq_bot`, `prop3_58_counterexample`, `roughnessMeasure_bounds`, `alphaBetaRoughness_bounds`, `roughness_exBaseCovering` |
| `Papers/arxiv_1204_0072/ConsistentMaps.lean` | §4 consistent functions, relation bridges, Zadeh extensions, Cor 4.4 & Thm 4.18(1) formalization notes | `isConsistent_toFuzzyCovering_iff`, `isFuzzyRelConsistent_iff_isConsistent_of_isFuzzySymmetric`, `exists_isConsistent_not_isFuzzyRelConsistent`, `cor4_4_counterexample`, `cor4_4_2_repaired`, `cor4_4_4_repaired_iff`, `fuzzyPushforward_inf_eq_of_isConsistent`, `fuzzyPullback_fuzzyPushforward_of_isConsistent`, `coveringPullback_coveringPushforward_of_isConsistent`, `thm4_18_1_counterexample`, `coveringPushforward_coveringInter_of_isConsistent` |
| `Papers/arxiv_1204_0072/Compression.lean` | §5.1 homomorphisms, reduct/core preservation, Table 2, Alg 5.7 formalization note & repairs | `isReduct_systemPushforward_iff`, `isReduct_of_systemPushforward_reduct`, `systemCore_systemPushforward`, `systemSetoid_class_eq_iInter`, `alg5_7_counterexample`, `alg5_7_repaired_of_fiber_consistent`, `consistentCoveringSetoid`, `consistentSystemSetoid`, `alg5_7_repaired_universal`, `consistentSystemSetoid_universal_factorization` |
| `Papers/arxiv_1204_0072/CompressionExamples.lean` | §5.1 eight-car evaluation system (Example 5.8 and Table 3) | `ex5_8_Delta`, `ex5_8_table3_partitions`, `ex5_8_f`, `ex5_8_isHomomorphism`, `ex5_8_pushforward_carriers`, `ex5_8_appearance_superfluous`, `ex5_8_reduct` |
| `Papers/arxiv_1204_0072/DynamicCompression.lean` | §5.2 dynamic insertion & deletion compression (Tables 4–5) | `systemSetoid_insert`, `systemSetoid_union`, `consistentSystemSetoid_union`, `dynamicAddProj`, `isHomomorphism_dynamicAddProj`, `dynamic_add_compression`, `dynamic_insert_compression`, `dynamicDeleteProj`, `isHomomorphism_dynamicDeleteProj`, `dynamic_delete_compression` |
