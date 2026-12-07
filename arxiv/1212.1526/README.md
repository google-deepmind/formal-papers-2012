# Formalization of `arXiv:1212.1526`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern `main.tex` (`arXiv:1212.1526`, 2012-12-06).

### 1. Theorem 3(a): Missing Decay-at-Infinity Hypothesis (lines 214–221, 254–260)

- **Source statement**: Theorem 3(a) asserts that if $g \in H^\infty(\Pi_+) \cap B_\infty(\Pi_+)$, $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is bounded, and
  $$\lim_{r \to 0^+} \sup_{\mathrm{Im}\, z < r,\, z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0,$$
  then $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is compact.
- **Note**: In lines 254–260 of the proof, Lemma 2 (strip decay for a fixed $f \in H^2(\Pi_+)$) is applied uniformly across an entire sequence $\{f_n\}$ with a single cutoff $M_3$ independent of $n$. Because horizontal translations leave $H^2(\Pi_+)$ norms invariant, $\sup_{\mathrm{Im}\, z < r}$ vanishing alone does not force compactness of $J_g$.
- **Counterexample (`ErrataCounterexamples.lean`)**: For every basepoint $z_0 \in \Pi_+$, `erratum_theorem3a_counterexample` proves that $g(z) = \exp(i z)$ satisfies every stated hypothesis of Theorem 3(a) ($g \in H^\infty(\Pi_+)$, $J_g$ bounded, $g \in B_\infty(\Pi_+)$, and boundary vanishing as $\mathrm{Im}\, z \to 0^+$), whereas along the sequence $f_n(z) = (z - n + i)^{-1} \in H^2(\Pi_+)$ ($\|f_n\|_{H^2(\Pi_+)} = \sqrt{\pi}$, $f_n \to 0$ locally uniformly on $\Pi_+$), $\|J_g f_n\|_{B_\infty(\Pi_+)} \ge (2 e)^{-1}$ for all $n \in \mathbb{N}$, so $J_g$ is not compact.
- **Amended statement (`Compactness.lean`)**: `theorem3a_repaired` proves that $J_g : H^2(\Pi_+) \to B_\infty(\Pi_+)$ is compact if and only if both
  $$\lim_{r \to 0} \sup_{\mathrm{Im}\, z < r,\, z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0 \qquad \text{and} \qquad \lim_{R \to \infty} \sup_{|z| > R,\, z \in \Pi_+} (\mathrm{Im}\, z)^{1/2} |g'(z)| = 0.$$
  `theorem3a_repaired_nonvacuous_witness` verifies that $g(z) = (z + i)^{-1}$ satisfies all conditions and induces a nonzero compact operator $J_g$.

### 2. Segment-Integral Endpoint-Difference Bounds (lines 134, 155, 270)

- **Source proof step**: Line 134 (and line 270) claims
  $$\left|\int_{z_0}^i f(\zeta) g'(\zeta)\,d\zeta\right| \le \max_{|z_0| \le |\zeta| \le 1,\, \zeta \in \Pi_+} |f(\zeta)|\, |g(i) - g(z_0)|,$$
  and line 155 claims analogously
  $$\left|\int_{z_0}^i f'(\zeta) g(\zeta)\,d\zeta\right| \le |f(i) - f(z_0)| \max_{|z_0| \le |\zeta| \le 1,\, \zeta \in \Pi_+} |g(\zeta)|.$$
- **Note**: First, for $|z_0| > 1$ (e.g. $z_0 = 2 i \in \Pi_+$), the set $\{\zeta \in \Pi_+ : |z_0| \le |\zeta| \le 1\}$ is empty (`erratum_line134_empty_annulus`). Second, even when $|f|$ (respectively $|g|$) is maximized over the full segment $[z_0, i] \subset \Pi_+$, the endpoint difference $g(i) - g(z_0)$ (respectively $f(i) - f(z_0)$) can vanish while the integral remains nonzero.
- **Counterexamples (`ErrataCounterexamples.lean`)**:
  - `erratum_line134_segment_bound_false`: with $z_0 = 2 i$, $g(z) = \frac{(z - i)(z - 2 i)}{(z + i)(z + 2 i)} \in H^\infty(\Pi_+)$, and $f(z) = (z + i)^{-1} \in H^2(\Pi_+)$, we have $g(i) - g(z_0) = 0$ while $|J_g f(i)| = \int_0^1 \frac{(1 - t) t}{(3 - t)^3 (4 - t)}\,dt > 0$.
  - `erratum_line155_segment_bound_false`: with $z_0 = 2 i$, $g(z) = (z + i)^{-1} \in H^\infty(\Pi_+)$, and $f(z) = \frac{(z - i)(z - 2 i)}{(z + i)^3} \in H^2(\Pi_+)$, we have $f(i) - f(z_0) = 0$ while $|I_g f(i)| = \int_0^1 \frac{(1 - t) t}{(3 - t)^5}\,dt > 0$.
- **Amended estimate**: Bounding $|f(\zeta) g'(\zeta)|$ pointwise along the segment $[z_0, i]$ via $|f(\zeta)| \le (2 / \sqrt{\pi}) (\mathrm{Im}\, \zeta)^{-1/2} \|f\|_{H^2(\Pi_+)}$ and $\mathrm{Im}\, \zeta \ge \min(1, \mathrm{Im}\, z_0) > 0$ yields the valid bound on $|J_g f(i)|$ proved in `Boundedness.lean` (`theorem1a_opNorm_bounds`) and `Compactness.lean` (`theorem3a_repaired`).

### 3. Reproducing Test-Kernel Norm and Evaluation Constants (lines 144, 195)

- **Source proof step**: For $f_w(z) = \frac{(\mathrm{Im}\, w)^{3/2}}{\pi^{1/2} (z - \overline{w})^2}$, line 144 states $\|f_w\|_{H^2(\Pi_+)} = 1$, and line 195 writes $\mathrm{Im}\, w_n |f_n(w_n) g'(w_n)| = \frac{1}{\sqrt{\pi}} (\mathrm{Im}\, w_n)^{1/2} |g'(w_n)|$.
- **Note**: Direct integration gives $\int_{-\infty}^\infty (t^2 + 1)^{-2}\,dt = \pi / 2$, so $\|f_w\|_{H^2(\Pi_+)} = 2^{-1/2} \ne 1$ (`erratum_line144_testFun_norm_ne_one`), and $|w - \overline{w}|^2 = 4 (\mathrm{Im}\, w)^2$ gives $\mathrm{Im}\, w\,|f_w(w)| = (4\sqrt{\pi})^{-1} (\mathrm{Im}\, w)^{1/2} \ne \pi^{-1/2} (\mathrm{Im}\, w)^{1/2}$ (`erratum_line195_self_eval_factor`), matching the factor $4$ already appearing in lines 147 and 164.
- **Impact**: Theorem 1(a)–(b) and Theorem 2(a)–(b) remain valid up to constant rescaling; the sharp two-sided operator norm constants are proved in `Boundedness.lean` (`theorem1a_opNorm_bounds`).

## Source & Attribution

- **Title**: Integral-type operators from Hardy space to Bloch space on the upper half-plane
- **Author**: Ning Xu (listed in arXiv metadata as Xu Ning)
- **Copyright**: Copyright © 2012 the author (retained under the Creative Commons Attribution 3.0 Unported license)
- **Source**: https://arxiv.org/abs/1212.1526 (`arXiv:1212.1526v1`, submitted 2012-12-06; TeX source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0), https://creativecommons.org/licenses/by/3.0/ (legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Sections 5–6 of the CC BY 3.0 license at https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint. Mathematical definitions, statements, and proofs are translated and formalized in Lean 4, with repaired compactness hypotheses recorded in `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

This formalization is verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using the Hardy space $H^2(\Pi_+)$ (`Complex.HalfPlaneHardyTwoSpace`), the upper half-plane Bloch space $B_\infty(\Pi_+)$ (`Complex.HalfPlaneBlochSpace`), bounded holomorphic functions $H^\infty(\Pi_+)$ (`Complex.IsBoundedHolomorphicOn UpperHalfPlane.upperHalfPlaneSet`), and the Volterra-type integral operators `Complex.uhpVolterraJ` ($J_g$) and `Complex.uhpVolterraI` ($I_g$) from `PaperLib.Analysis.Complex.HalfPlaneSpace`.

- **Faithful scope**: Spaces, integration-by-parts identity (`operator_ibp_identity`), Section 2 auxiliary results (`lemma1_J`, `lemma1_I`, `lemma2`, `lemma3`), boundedness characterizations (`theorem1a`, `theorem1b`), necessary compactness conditions (`theorem2a`, `theorem2b`), and compactness of $I_g$ (`theorem3b`) are proved faithfully on the paper's actual function spaces.
- **Amended Theorem 3(a)**: As stated in `main.tex` (lines 214–221), the sufficiency criterion for compactness of $J_g$ omits decay at infinity in $\Pi_+$. A counterexample $g(z) = \exp(i z)$ satisfying every original hypothesis of Theorem 3(a) while failing compactness is proved in `ErrataCounterexamples.lean`, and the sharp necessary and sufficient criterion is proved in `Compactness.lean` (`theorem3a_repaired`).
- **Routine notation and proof notes**:
  - Line 49 writes $\|f\|_{B_\infty(\Pi_+)}^2 = |f(i)| + B(f)$ while all subsequent norm expressions (lines 132, 146, 153, 163, 195, 208, 274) use $\|f\|_{B_\infty(\Pi_+)} = |f(i)| + B(f)$ without the square.
  - Line 53 writes $x_0 \in \Pi_+$ in prose for the basepoint denoted $z_0 \in \Pi_+$ throughout equations (1)–(2) and all proofs.
  - Line 77 omits the factor $K$ on the right-hand side of the metric boundedness inequality (`d_Y(Tf, 0) ≤ K d_X(f, 0)`).
  - Line 98 writes `n ∈ ℂ` instead of `n ∈ ℕ` and line 192 cites Lemma 2 where Lemma 1 is applied; line 103 includes an unused parameter `0 < p < ∞` in Lemma 2 for $f \in H^2(\Pi_+)$, which is omitted in `lemma2`.
  - Line 156 writes $|g'(z)|$ in place of $|g(z)|$ in the intermediate bound for $I_g f$.

## Module Mapping

| Source section / result (`main.tex`) | Lean file | Main declarations |
|:--- |:--- |:--- |
| §1 Spaces, $J_g$, $I_g$, $M_g$, IBP identity (lines 36–83) | `Defs.lean` | `IsMetricallyBounded`, `IsMetricallyCompact`, `operator_ibp_identity` |
| §2 Lemma 1, Lemma 2, Lemma 3, test kernels (lines 95–112, 141) | `Auxiliary.lean` | `lemma1_J`, `lemma1_I`, `lemma2`, `lemma3`, `testFun_properties` |
| §3 Theorem 1(a), Theorem 1(b) (lines 118–167) | `Boundedness.lean` | `theorem1a`, `theorem1a_opNorm_bounds`, `theorem1b`, `theorem1b_eq_zero` |
| §3 Theorem 2(a)–(b), amended Theorem 3(a), Theorem 3(b) (lines 168–226) | `Compactness.lean` | `theorem2a`, `theorem2b`, `theorem3a_repaired`, `theorem3b` |
| Statement and proof-step counterexamples | `ErrataCounterexamples.lean` | `erratum_theorem3a_counterexample`, `erratum_line134_segment_bound_false`, `erratum_line155_segment_bound_false`, `erratum_line144_testFun_norm_ne_one` |
| Umbrella re-export | `../arxiv-1212.1526.lean` | Exports all five submodules |
