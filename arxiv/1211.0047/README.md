# Aggregate Preferred Correspondence and the Existence of a MREE

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Aggregate Preferred Correspondence and the Existence of a MREE* (`arXiv:1211.0047v1`) by Anuj Bhowmik, Jiling Cao, and Nicholas C. Yannelis.

## Source & Attribution

- **Title**: *Aggregate Preferred Correspondence and the Existence of a MREE*
- **Author(s)**: Anuj Bhowmik, Jiling Cao, Nicholas C. Yannelis
- **Copyright**: Copyright © 2012 Anuj Bhowmik, Jiling Cao, Nicholas C. Yannelis (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1211.0047 (`arXiv:1211.0047v1`, version `arXiv:1211.0047v1`, submitted 2012-10-31); arXiv math.FA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, theorem, and corollary in `arXiv:1211.0047v1` is formalized and proved unconditionally in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axiom declarations and zero source discrepancies.

In particular:
- The space of agents $(T, \Sigma, \mu)$ is an arbitrary finite measure space (`[IsFiniteMeasure E.μ]`, requiring neither atomlessness nor countably generated $\Sigma$).
- The space of states of nature $(\Omega, \mathscr{F}, \nu)$ is an arbitrary complete probability measure space (`[IsProbabilityMeasure E.ν]`, `[E.ν.IsComplete]`).
- All cited analytical and measure-theoretic prerequisites — including deterministic Walrasian equilibrium existence in state slices (`IsDeterministicWalrasianEquilibrium`), compactness and Kuratowski dominated convergence of Aumann integrals on arbitrary finite measure spaces, Carathéodory joint measurability, and Sainte-Beuve–Aumann measurable selection — are proved from first principles in Lean with standard axioms.

## Module Structure & Source Mapping

| Source section | Lean module | Main formalized objects and theorems |
| :--- | :--- | :--- |
| Section 2 & Proposition 2.1 | `Papers/arxiv_1211_0047/Model.lean` | `CommoditySpace`, `ConsumptionSet`, `StrictlyPositive`, `PriceSimplex`, `minPrice`, `DifferentialInfoEconomy`, `IsAllocation`, `IsFeasibleAllocation`, `AssumptionA1`–`AssumptionA4`, `budgetSet`, `truncationBox`, `upperContourBudgetSet`, `preferredSet`, `demandSet`, Hausdorff continuity of $X(t, \omega, \cdot)$ (`tendsto_hausdorffDist_truncationBox`, `continuous_truncationBoxCompacts`), and Proposition 2.1 (`inner_endowment_le_of_mem_preferredSet`). |
| Section 2 deterministic slice equilibrium (Hildenbrand 1974, p. 151, Theorem 2) | `Papers/arxiv_1211_0047/WalrasianSlice.lean` | Effros measurability and sequential upper hemicontinuity of individual Walrasian demand (`isEffrosMeasurable_demandSet`, `seqSetLimsup_demandSet_subset`), Kakutani fixed-point approximations on truncated price simplices, Fatou boundary blow-up estimates, and deterministic Walrasian equilibrium existence (`exists_deterministicWalrasianEquilibrium`, `exists_priceSimplex_integral_endowment_mem_aeAumannIntegral_preferredSet`). |
| Section 3: Propositions 3.1–3.2, Theorems 3.3–3.4, Corollary 3.5 | `Papers/arxiv_1211_0047/AggregatePreferred.lean` | `aggregatePreferredSet`, `aggregatePreferredCompacts`, `aggregatePreferredConsumptionCompacts`; Proposition 3.1 (`isEffrosMeasurable_budgetSet`, `isEffrosMeasurable_truncationBox`); Proposition 3.2 (`aggregatePreferredSet_nonempty`, `isCompact_aggregatePreferredSet`); Theorem 3.3 (`tendsto_hausdorffDist_aggregatePreferredSet`, `continuous_aggregatePreferredCompacts_right`, `continuous_aggregatePreferredConsumptionCompacts_right`); Theorem 3.4 (`isEffrosMeasurable_aggregatePreferredSet`, `isEffrosMeasurable_aggregatePreferredSet_consumptionSet`); Corollary 3.5 (`measurable_aggregatePreferredConsumptionCompacts`, `measurable_aggregatePreferredCompacts`). |
| Section 4: Definition 4.1 & Theorem 4.2 | `Papers/arxiv_1211_0047/Existence.lean` | `IsPriceSystem`, `priceInfo`, `combinedInfo`, `infoAtom` (`\mathscr{G}_t(\omega)` with `infoAtom_eq_privateEvent_inter`, `measurableSet_infoAtom`, and `isLeast_infoAtom`), `reeBudgetSet`, `EReal`-valued `maximinUtility` (with bounded-below `sInf` bridge `maximinUtility_eq_coe_sInf_of_bddBelow`), Definition 4.1 (`IsMaximinREE`, `maximinREEAllocations`), Theorem 4.2 (`maximinREEAllocations_nonempty`, `exists_isMaximinREE_everywhere_demand`), and concrete continuum witness `continuumEconomy` (`continuumEconomy_maximinREEAllocations_nonempty`). |
| Umbrella | `Papers/arxiv_1211_0047.lean` | Public re-export of all four modules above under `namespace Papers.arxiv_1211_0047`. |

## Mathematical Notes on Formalization Details

- **Minimal measurable information events $\mathscr{G}_t(\omega)$**: `infoAtom` is defined directly as $\bigcap \{A \in \mathscr{G}_t \mid \omega \in A\}$, and `isLeast_infoAtom` proves via a saturation $\sigma$-algebra argument that $\mathscr{G}_t(\omega) = \mathscr{F}_t(\omega) \cap \{\omega' \in \Omega \mid \pi(\omega') = \pi(\omega)\}$ belongs to $\mathscr{G}_t = \mathscr{F}_t \vee \sigma(\pi)$ without any countability assumption on $\Omega$.
- **Extended-real maximin utility**: `maximinUtility` takes values in `EReal` (`⨅ ω' ∈ E.infoAtom t π ω, (E.utility t ω' (g ω') : EReal)`) so that infima over infinite events behave faithfully whether or not a candidate consumption plan is bounded below in utility, agreeing with real `sInf` whenever bounded below (`maximinUtility_eq_coe_sInf_of_bddBelow`).
- **Statewise Effros measurability on general product measurable spaces**: Theorem 3.4 (`isEffrosMeasurable_aggregatePreferredSet`) is proved for arbitrary $(T, \Sigma, \mu)$ and $(\Omega, \mathscr{F}, \nu)$ by constructing an explicit jointly $(\Sigma \otimes \mathscr{F})$-measurable Castaing sequence for $C^X(\cdot, \cdot, p)$, passing to a countably generated sub-$\sigma$-algebra $\Sigma_0 \subseteq \Sigma$ making that Castaing sequence $(\Sigma_0 \otimes \mathscr{F})$-measurable, and selecting a countable family of measurable $\Sigma$-partitions whose $\Sigma_0$-conditional expectations are dense in separable $L^1(\mu|_{\Sigma_0})$.
- **Continuum intended-domain witness**: `continuumEconomy` instantiates `DifferentialInfoEconomy` on $T = [0, 1]$ with Lebesgue measure, $\Omega = \mathrm{NullMeasurableSpace}\;[0, 1]\;\mathrm{volume}$ with completed Lebesgue probability measure, $\ell = 2$ commodities, strictly concave state- and agent-dependent utilities, and pairwise distinct private information partitions (`continuumEconomy_privatePartition_injective`), verifying joint consistency of $({\bf A}_1)$–$({\bf A}_4)$ (`continuumEconomy_maximinREEAllocations_nonempty`).
