# Weighted Composition Operators on Weak Vector-Valued Weighted Bergman Spaces and Hardy Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Weighted composition operators on weak vector-valued weighted Bergman spaces and Hardy spaces* (`arXiv:1211.6399v1`).

## Source & Attribution

- **Title**: Weighted composition operators on weak vector-valued weighted Bergman spaces and Hardy spaces
- **Authors / Creators**: Mostafa Hassanlou and Hamid Vaezi
- **Copyright**: Copyright © 2012 Mostafa Hassanlou and Hamid Vaezi (retained under the license)
- **Source**: [https://arxiv.org/abs/1211.6399](https://arxiv.org/abs/1211.6399) (`arXiv:1211.6399v1`, 2012-11-27; arXiv math.FA (2012))
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) — [https://creativecommons.org/licenses/by/3.0/](https://creativecommons.org/licenses/by/3.0/) ([legalcode](https://creativecommons.org/licenses/by/3.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties of any kind (see Sections 5–6 of CC BY 3.0 at [https://creativecommons.org/licenses/by/3.0/legalcode](https://creativecommons.org/licenses/by/3.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint (`arXiv:1211.6399v1`). Mathematical definitions, statements, and proofs have been translated and formalized in Lean 4, including the radial-supremum refinement of Theorem 2.4 ((2.5)) documented below under `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Section 1 & Main Theorems**: Section 1 (weighted Bergman spaces $A_v^p(X)$, $wA_v^p(X)$ and weighted Hardy spaces $H_v^p(X)$, $wH_v^p(X)$ for continuous strictly positive bounded disc weights $v$ and $1 \le p < \infty$), Proposition 2.1 ((2.1) and (2.2)), Lemma 2.2 ((2.3)), and Theorem 2.3 ((2.4)) are formalized directly as stated.
- **Theorem 2.4 ((2.5))**: Formalized in its radial-supremum form (`Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv`, `Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv_iSup_rpow`, `Papers.arxiv_1211_6399.weightedCompHardy_bounded_iff`), as detailed in `## Formalization Notes` below.

## Formalization Notes

### Theorem 2.4 ((2.5)): Boundary Integral vs. Radial Supremum

- **Source location**: `main.tex` (`arXiv:1211.6399v1`), Section 2, lines 186–192 (Theorem 2.4, (2.5)) and proof lines 221–227.
- **Printed statement**:
  $$\|uC_{\varphi}: wH_v^p(X) \longrightarrow H_{v'}^p(X)\| \approx \left( \int_{\mathbb{T}} \frac{|u(\zeta)|^p v'(\zeta)}{(1-|\varphi(\zeta)|^2) v(\varphi(\zeta))} \, dm(\zeta) \right)^{1/p}.$$
- **Formalization note**:
  1. In Proposition 2.1 ((2.2), lines 112–114) and in the interior proof of Theorem 2.4 (lines 194, 219–220), the norm is bounded via the radial means $\int_{\mathbb{T}} \frac{|u(r\zeta)|^p v'(r\zeta)}{(1-|\varphi(r\zeta)|^2) v(\varphi(r\zeta))}\, dm(\zeta)$ for $0 < r < 1$.
  2. Passing from $r < 1$ to the boundary integral in lines 221–227 does not establish either an upper bound on $\|uC_\varphi\|$ or boundedness sufficiency from finiteness of the boundary integral:
     - **Upper bound counterexample (`Papers.arxiv_1211_6399.erratum_r5_upper_bound_counterexample`)**: Take $X = \ell^2(\mathbb{N}, \mathbb{C})$, $p = 2$, $v \equiv 1$, $v'(z) = 1 - |z|$, $u \equiv 1$, and $\varphi \equiv 0$. All standing assumptions hold ($v'$ is continuous, strictly positive, and bounded on $\mathbb{D}$), and $uC_\varphi : wH_1^2(X) \to H_{v'}^2(X)$ is bounded with $\|uC_\varphi\| > 0$. Yet for every $\zeta \in \mathbb{T}$, the radial limit as $r \to 1^-$ of the integrand $\frac{|u(r\zeta)|^2 v'(r\zeta)}{(1-|\varphi(r\zeta)|^2) v(\varphi(r\zeta))} = 1 - r$ is $0$, so the boundary integral vanishes and no constant $C \in \mathbb{R}$ satisfies $\|uC_\varphi\| \le C (\int_{\mathbb{T}} 0\, dm)^{1/2}$.
     - **Boundedness sufficiency counterexample (`Papers.arxiv_1211_6399.erratum_r5_unbounded_counterexample`)**: Take $X = \ell^2(\mathbb{N}, \mathbb{C})$, $p = 2$, $v = v' \equiv 1$, $\varphi \equiv 0$, and $u(z) = \exp((1+z)/(1-z))$. All standing assumptions hold, and for every $\zeta \in \mathbb{T} \setminus \{1\}$ (almost everywhere on $\mathbb{T}$) the radial boundary limit satisfies $|u(\zeta)|^2 = 1$, so the boundary integral equals $1 < \infty$. However, the radial means grow at least like $(16\pi (1 - r))^{-1}$ as $r \to 1^-$ and are unbounded on $(0, 1)$, so no bounded linear operator $T : wH_1^2(X) \to H_1^2(X)$ can realize $uC_\varphi$.
- **Sharp formulation formalized in Lean**: Replacing the $\mathbb{T}$-boundary integral by the radial supremum $\sup_{0 < r < 1} \left(\int_{\mathbb{T}} \frac{|u(r\zeta)|^p v'(r\zeta)}{(1-|\varphi(r\zeta)|^2) v(\varphi(r\zeta))}\, dm(\zeta)\right)^{1/p}$ yields a sharp two-sided norm equivalence and boundedness characterization (`Papers.arxiv_1211_6399.bddAbove_hardyWeightedCompMean_of_realizes`, `Papers.arxiv_1211_6399.lower_le_norm_weightedCompHardy_of_realizes`, `Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv`, `Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv_iSup_rpow`, `Papers.arxiv_1211_6399.weightedCompHardy_bounded_iff` in `HardyNormEquivalence.lean`).

## Module Overview

- [Papers/arxiv_1211_6399.lean](Papers/arxiv_1211_6399/): top-level module exporting the paper's formalization.
- [Weights.lean](Papers/arxiv_1211_6399/Weights.lean): continuous strictly positive bounded disc weights (`Papers.arxiv_1211_6399.IsDiskWeight`, `Papers.arxiv_1211_6399.DiskWeight`), weighted area measures `v.areaMeasure`, holomorphic logarithm branches and fractional powers (`Papers.arxiv_1211_6399.analyticLog`, `Papers.arxiv_1211_6399.analyticPowerRoot`), and analytic modulus factors (`Papers.arxiv_1211_6399.HasAnalyticModulus`).
- [Dvoretzky.lean](Papers/arxiv_1211_6399/Dvoretzky.lean): normalized complex Dvoretzky embeddings (`Papers.arxiv_1211_6399.exists_almost_euclidean_embedding_norm_le_one`), dual square-summability (`Papers.arxiv_1211_6399.sum_norm_dual_apply_sq_le_one`), and infinite dimensionality of $\ell^2(\mathbb{N}, \mathbb{C})$.
- [BergmanSpaces.lean](Papers/arxiv_1211_6399/BergmanSpaces.lean): vector-valued weighted Bergman spaces $A_v^p(X)$ (`Papers.arxiv_1211_6399.WeightedBergmanSpace`) and weak spaces $wA_v^p(X)$ (`Papers.arxiv_1211_6399.WeakWeightedBergmanSpace`), completeness of $A_v^p(X)$, and sharp interior point-evaluation bounds when $v = |\mu|$.
- [HardySpaces.lean](Papers/arxiv_1211_6399/HardySpaces.lean): weighted radial $L^p$ means (`Papers.arxiv_1211_6399.weightedRadialMean`), vector-valued weighted Hardy spaces $H_v^p(X)$ (`Papers.arxiv_1211_6399.WeightedHardySpace`) and weak spaces $wH_v^p(X)$ (`Papers.arxiv_1211_6399.WeakWeightedHardySpace`), sharp point-evaluation bounds, and Dvoretzky polynomial test functions.
- [WeightedComposition.lean](Papers/arxiv_1211_6399/WeightedComposition.lean): weighted composition operators $uC_\varphi$ and upper norm bounds (Proposition 2.1, (2.1) and (2.2)).
- [BergmanNormEquivalence.lean](Papers/arxiv_1211_6399/BergmanNormEquivalence.lean): Bergman Dvoretzky test polynomials and Theorem 2.3 ((2.4)) giving automatic kernel integrability, two-sided norm equivalence, and boundedness characterization.
- [HardyNormEquivalence.lean](Papers/arxiv_1211_6399/HardyNormEquivalence.lean): repaired radial-supremum Theorem 2.4 (cf. (2.5)) giving automatic uniform boundedness of radial kernel means, two-sided norm equivalence, and boundedness characterization.
- [ErrataAndWitnesses.lean](Papers/arxiv_1211_6399/ErrataAndWitnesses.lean): compiling counterexamples refuting the printed boundary-integral form (2.5), together with non-degenerate intended-domain witnesses (`X = lp (fun _ : ℕ ↦ ℂ) 2`, `p = 3`, `v = v' = Papers.arxiv_1211_6399.DiskWeight.twoAddNorm`, `u(z) = 1 + z`, `φ(z) = z / 2`) for Theorem 2.3 and repaired Theorem 2.4.

## Source Correspondence

| Source (`main.tex`, `arXiv:1211.6399v1`) | Lean Declarations |
| :--- | :--- |
| Section 1: Weights, $A_v^p(X)$, $wA_v^p(X)$, $H_v^p(X)$, $wH_v^p(X)$ | `Papers.arxiv_1211_6399.DiskWeight`, `Papers.arxiv_1211_6399.WeightedBergmanSpace`, `Papers.arxiv_1211_6399.WeakWeightedBergmanSpace`, `Papers.arxiv_1211_6399.WeightedHardySpace`, `Papers.arxiv_1211_6399.WeakWeightedHardySpace` |
| Section 2, Prop. 2.1 ((2.1)) | `Papers.arxiv_1211_6399.weightedCompBergmanCLM`, `Papers.arxiv_1211_6399.norm_weightedCompBergmanCLM_le`, `Papers.arxiv_1211_6399.norm_weightedCompBergmanCLM_le_of_realizes` |
| Section 2, Prop. 2.1 ((2.2)) | `Papers.arxiv_1211_6399.weightedCompHardyCLM`, `Papers.arxiv_1211_6399.norm_weightedCompHardyCLM_le`, `Papers.arxiv_1211_6399.norm_weightedCompHardyCLM_le_iSup_rpow`, `Papers.arxiv_1211_6399.norm_weightedCompHardyCLM_le_of_realizes` |
| Section 2, Lem. 2.2 ((2.3)) | `Papers.arxiv_1211_6399.exists_almost_euclidean_embedding_norm_le_one`, `Papers.arxiv_1211_6399.sum_norm_dual_apply_sq_le_one` |
| Section 2, Thm. 2.3 ((2.4)) | `Papers.arxiv_1211_6399.integrable_bergmanWeightedCompIntegrand_of_realizes`, `Papers.arxiv_1211_6399.lower_le_norm_weightedCompBergman_of_realizes`, `Papers.arxiv_1211_6399.weightedCompBergman_norm_equiv`, `Papers.arxiv_1211_6399.weightedCompBergman_bounded_iff` |
| Section 2, Thm. 2.4 (repaired radial-supremum form of (2.5)) | `Papers.arxiv_1211_6399.bddAbove_hardyWeightedCompMean_of_realizes`, `Papers.arxiv_1211_6399.lower_le_norm_weightedCompHardy_of_realizes`, `Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv`, `Papers.arxiv_1211_6399.weightedCompHardy_norm_equiv_iSup_rpow`, `Papers.arxiv_1211_6399.weightedCompHardy_bounded_iff` |
