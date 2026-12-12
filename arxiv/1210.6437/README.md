# Formalization of *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`)

A complete, `sorry`-free Lean 4 formalization of Sabin Cautis, Joel Kamnitzer, and Scott Morrison, *Webs and quantum skew Howe duality*, [`arXiv:1210.6437v4`](https://arxiv.org/abs/1210.6437) (*Mathematische Annalen* 360 (2014), 351–390, DOI [`10.1007/s00208-013-0984-4`](https://doi.org/10.1007/s00208-013-0984-4)), built on Mathlib, TauCeti, and PaperLib under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Source:** Sabin Cautis, Joel Kamnitzer, and Scott Morrison, *Webs and quantum skew Howe duality*, `arXiv:1210.6437v4` (<https://arxiv.org/abs/1210.6437>), published in *Mathematische Annalen* 360 (2014), 351–390 (<https://doi.org/10.1007/s00208-013-0984-4>).
- **Source license & authorization:** Distributed on arXiv under the arXiv.org perpetual, non-exclusive license (`LicenseRef-arXiv-nonexclusive-distrib-1.0`). Contributed with participation and endorsement of Kim (Scott) Morrison and consent of the co-authors.
- **Formalization license:** Apache-2.0.

## Main Results

All numbered quantum definitions, lemmas, propositions, theorems, and corollaries from §§2–6 of `arXiv:1210.6437v4` are formalized under `namespace Papers.arxiv_1210_6437` (Theorem 4.2.1 is recalled classical skew Howe duality background):

| Paper Reference | Description | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| §2.1–2.2 | Free spider $\mathcal{F}\mathcal{S}p(\mathrm{SL}_n)$ and spider category $\mathcal{S}p(\mathrm{SL}_n)$ | `FreeSpider`, `Spider`, `toSpider`, `Spider.lift` | `FreeSpider.lean`, `Spider.lean` |
| Lemma 2.2.1 (`lem:consequences`) | Consequences of spider relations, Eqs. (2.11)–(2.13): circle evaluation, tag cancellation, and quantum Serre relation | `Spider.loop_eq_qBinom`, `Spider.cancel_tags`, `Spider.serre_web` | `Spider.lean`, `SpiderSerre.lean` |
| §3.1 | Fundamental representations $\bigwedge_q^k \mathbb{C}_q^n$ and $\mathcal{R}ep(\mathrm{SL}_n)$ | `QExtMod`, `fundObj`, `RepSLn`, `repSLnPivotalCategory` | `QuantumExterior.lean`, `RepSLn.lean` |
| Lemma 3.1.1 (`lem:slnmaps`), Lemma 3.1.2 (`le:coalg`) | Multiplication, comultiplication, duality maps, coalgebra structure, associativity, and coassociativity | `qExtMul`, `qExtComul`, `qExtDual`, `qExtDualIso`, `qExtCoalgebra`, `qExtMul_assoc`, `qExtComul_coassoc` | `QuantumExterior.lean`, `QuantumExteriorMul.lean`, `QuantumExteriorMaps.lean`, `GammaRelations2.lean` |
| Theorem 3.2.1 (`thm:gamma`) | $K$-linear strong monoidal pivotal functor $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$ | `gammaFunctor`, `gammaFunctor_linear`, `gammaFunctorMonoidal`, `gammaFunctor_isPivotal` | `GammaFunctor.lean` |
| Lemma 3.2.2 (`lem:binom`) | Subset-inversion formula for quantum binomial coefficients | `qBinom_eq_sum_invCount`, `qBinom_eq_sum_invCount_neg` | `QuantumBinomial.lean` |
| **Theorem 3.3.1 (`thm:main`)** | **Equivalence $\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \xrightarrow{\sim} \mathcal{R}ep(\mathrm{SL}_n)$** | `gammaFunctor_isEquivalence`, `spiderEquivRepSLn`, `main_theorem_equivalence` | `MainEquivalence.lean`, `Main.lean` |
| §4.1 | Idempotent quantum group $\dot{U}(\mathfrak{gl}_m)$ and $n$-bounded quotient $\dot{U}^n(\mathfrak{gl}_m)$ | `DotUqGl`, `DotUqGlTrunc`, `DotUqGlNBounded` | `IdempotentUqGl.lean`, `LadderCategoryDef.lean` |
| Theorem 4.2.2 (`th:qSkewHowe`) | Quantum skew Howe duality: (1) flatness, (2) double centralizer, (3) bimodule decomposition, (4) tensor-product weight spaces | `finrank_bzExtAlgDeg`, `quantumSkewHoweDoubleCentralizerA`, `quantumSkewHoweDoubleCentralizerUqSl`, `exists_quantumSkewHowe_bimodule_equiv`, `qExtTensorWeightEquiv` | `QuantumSkewHoweBasis.lean`, `QuantumSkewHoweBimodule.lean`, `QuantumSkewHoweTensor.lean` |
| Lemma 4.2.3 (`lem:Eaction`) | Action of $E_p, F_p$ on tensor-product weight spaces matches ladder operators | `bzActE_bzTuple`, `bzActF_bzTuple`, `phiTruncFunctor_map_eDiv_one`, `phiTruncFunctor_map_fDiv_one` | `QuantumSkewHoweAction.lean`, `QuantumSkewHowe.lean`, `QuantumSkewHoweLadder.lean` |
| **Theorem 4.4.1 (`th:functorfullyfaithful`)** | Faithfulness and blockwise fullness of $\Phi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathcal{R}ep(\mathrm{SL}_n)$ (plus sharpness counterexample) | `phiTruncFunctor_faithful`, `phiTruncFunctor_map_bijective_of_weightSum_eq`, `phiTruncFunctor_not_full_of_sum_ne` | `QuantumSkewHowe.lean` |
| Lemma 4.4.2 | Doty's theorem: split semisimplicity of $\dot{U}^n(\mathfrak{gl}_m)$ and its highest-weight quotients | `dotyTheoremDotAlgQuot`, `dotyTheoremDotAlgTrunc` | `DotyTheorem.lean` |
| Proposition 5.1.2 (`prop:LaddertoU`) | Presentation of $\dot{U}^n(\mathfrak{gl}_m)$ as quotient of the ladder category $\mathrm{Lad}_m^n$ | `ladderQuotEquivDotNBounded` | `LadderCategory.lean` |
| Proposition 5.2.1 | $K$-linear functor $\Psi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathcal{S}p(\mathrm{SL}_n)$ | `psiFunctor` | `PsiFunctor.lean` |
| Proposition 5.2.2 | Commutativity $\Gamma_n \circ \Psi_m^n \cong \Phi_m^n$ | `psiCompGammaIsoPhi` | `Ladders.lean` |
| **Theorem 5.3.1** | **Laddering theorem**: every web is a linear combination of ladders | `laddering_theorem`, `laddering_theorem_psi` | `Laddering.lean` |
| Lemma 6.1.1 (`le:singlesum`) | Single-sum formula for Lusztig's braiding element $T''_{i,-1}$ | `lusztigT''_eq_single_sum`, `lusztigT''_eq_single_sum_FE` | `BraidingDotGen.lean` |
| Lemma 6.1.2 (`le:braid`) | Invertibility, braid relations, and distant commutation for $T_i$ in $\dot{U}^n(\mathfrak{gl}_m)$ | `isIso_braidGenT`, `braidGenT_braid_rel`, `braidGenT_comm` | `BraidingDotPhi.lean` |
| Lemma 6.1.3 (`le:natural`) | Naturality of the braiding on $\dot{U}^n(\mathfrak{gl}_\bullet)$ | `dotBulletBraiding_naturality_left`, `dotBulletBraiding_naturality_right` | `BraidingDot.lean` |
| **Theorem 6.1.4** | Braided monoidal category structure on $\dot{U}^n(\mathfrak{gl}_\bullet)$ | `dotUqGlBulletBraidedCategory` | `BraidingDot.lean` |
| **Theorem 6.2.1 (`th:braiding`)** | $\Phi_\bullet^n : \dot{U}^n(\mathfrak{gl}_\bullet) \to \mathcal{R}ep(\mathrm{SL}_n)$ is a braided strong monoidal functor | `phiBulletBraided`, `phiBullet_map_dotBulletBraiding` | `BraidingDot.lean` |
| Lemma 6.2.2 (`le:standardbraid`) | Comparison on $\mathbb{C}_q^n \otimes \mathbb{C}_q^n$: $\Phi_2^n(T_0 \mathbf{1}_{(1,1)}) = \beta_{\mathbb{C}_q^n, \mathbb{C}_q^n}$ | `fundBraidSum_one_one` | `BraidingDotSum.lean` |
| **Corollary 6.2.3** | Braided monoidal structure on $\mathcal{S}p(\mathrm{SL}_n)$ making $\Gamma_n$ braided, and explicit single-sum ladder formula for $\beta_{k^+, l^+}$ | `spiderBraidedCategory`, `gammaFunctorBraided`, `spider_braiding_eq_ladder_sum` | `Braiding.lean` |

Unconditional non-vacuity witnesses instantiating the main theorems over $\mathbb{C}(q) = \mathrm{RatFunc}\,\mathbb{C}$ (and $\mathbb{C}(q^{1/n})$ for §6) are verified in `Papers/arxiv_1210_6437/Main.lean`.

## Formalization Notes

During formalization, four minor typos / scope details in `arXiv:1210.6437v4` were identified and handled sharply:

1. **Pivotal element $K_{2\rho}$ (§3.2, proof of Theorem 3.2.1):** The manuscript writes $K_{2\rho} = \prod_{j=1}^{n-1} K_j^{n-j}$; the true exponent of $K_j$ in $2\rho = \sum_{\alpha > 0} \alpha = \sum_{j=1}^{n-1} j(n-j)\alpha_j$ is $j(n-j)$, so $K_{2\rho} = \prod_{j=1}^{n-1} K_j^{j(n-j)}$ (which gives the correct pivotal evaluation $\mathrm{qdim}(\bigwedge_q^k \mathbb{C}_q^n) = \begin{bmatrix} n \\ k \end{bmatrix}_q$ and agrees with the manuscript's own computation of the pivotal traces).
2. **Subset-commutator identity (§3.2, Eq. (3.7)):** For non-disjoint index subsets $S, T \subseteq \{1, \dots, n\}$, the index ranges in the alternating sum are over $S \setminus T$ and $T \setminus S$ rather than $S$ and $T$.
3. **Fullness scope in Theorem 4.4.1 (`th:functorfullyfaithful`):** The functor $\Phi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathcal{R}ep(\mathrm{SL}_n)$ is faithful on all objects (`phiTruncFunctor_faithful`) and induces a bijection on $\mathrm{Hom}(\underline{k}, \underline{l})$ whenever $\sum_j k_j = \sum_j l_j$ or either weight is not $n$-bounded (`phiTruncFunctor_map_bijective_of_weightSum_eq`). When $\sum_j k_j \neq \sum_j l_j$ differ by a nonzero multiple of $n$, $\mathrm{Hom}_{\dot{U}^n(\mathfrak{gl}_m)}(\underline{k}, \underline{l}) = 0$ because $\mathfrak{gl}_m$-morphisms preserve total weight, whereas $\mathrm{Hom}_{U_q(\mathfrak{sl}_n)}(\Phi_m^n(\underline{k}), \Phi_m^n(\underline{l}))$ can be nonzero—for instance, for $m = 1, n \ge 1$, $\underline{k} = (0)$, $\underline{l} = (n)$, both map to the trivial representation $\mathbb{C}_q$ (`phiTruncFunctor_not_full_of_sum_ne`). In the proof of Theorem 3.3.1 (`thm:main`), this is cleanly accommodated by padding weights with $0$- and $n$-strands so that source and target share the same weight sum (`SpiderPadding.lean`, `MainEquivalence.lean`).
4. **Parameters and empty object in §6:** The braided monoidal structures on $\mathcal{R}ep(\mathrm{SL}_n)$, $\dot{U}^n(\mathfrak{gl}_\bullet)$, and $\mathcal{S}p(\mathrm{SL}_n)$ are stated over an arbitrary characteristic-zero field $K$ with a transcendental unit $u \in K^\times$ and a chosen $n$-th root $v \in K^\times$ satisfying $v^n = u$ (playing the role of $q^{1/n}$), and $\dot{U}^n(\mathfrak{gl}_\bullet)$ includes length $m = 0$ (the empty tuple) as the monoidal unit $\mathbf{1}$.
