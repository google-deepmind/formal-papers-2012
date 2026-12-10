# arXiv:1209.5072 — The Real and Complex Techniques in Harmonic Analysis from the Point of View of Covariant Transform

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir V. Kisil, *The Real and Complex Techniques in Harmonic Analysis
from the Point of View of Covariant Transform*, *Eurasian Mathematical Journal*, vol. 5, no. 1,
pp. 95–121, 2014 (`arXiv:1209.5072`).

## Source & Attribution

- **Title**: *The Real and Complex Techniques in Harmonic Analysis from the Point of View of Covariant Transform*
- **Author(s)**: Vladimir V. Kisil
- **Copyright**: Copyright © 2012 Vladimir V. Kisil (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1209.5072 (`arXiv:1209.5072v4`); Eurasian Math. J., v.5, no.1, pp.95--121, 2014
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and concrete examples in Sections 2–8
of `epal-real-complex-tech.tex` (`arXiv:1209.5072v4`) are formalized in `namespace
Papers.arxiv_1209_5072` using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with Examples 3.3 and 8.3 formalized in the Hilbert-space ($p = 2$) setting (see item 10 of
[Formalization Notes](#formalization-notes); the upper-half-plane norm `hardyUpperHalfPlaneNorm`
and its left-invariance hold for general $p$). Section 9 and Table 1 summarize the correspondence
developed in Sections 2–8 without introducing additional mathematical statements.

Minor algebraic sign, domain, hypothesis, normalization, and complex-conjugation discrepancies
encountered when checking the source displays in Lean 4 (notably in Section 3.3, Examples 4.5–4.7,
5.4–5.6, 6.11, 7.4, and 7.7, Corollary 6.8, and Proposition 7.11) are documented in
[Formalization Notes](#formalization-notes) alongside both formulations and explicit witnesses.

## Module Structure

| Module | Paper Section(s) & Items | Main Formalized Content |
| :--- | :--- | :--- |
| `Papers/arxiv_1209_5072/AffineGroup.lean` | §2, §3.1–3.2 (Eqs. (2.1)–(2.6), (3.1)–(3.6), (3.8)–(3.9), Remark 3.5) | Cauchy integral (`cauchyIntegral`), Cauchy principal-value Hilbert transform relation (`cauchyPrincipalValue_eq_hilbertTransformPV`), Cauchy–Riemann and Laplace operators, maximal functions, `AffGroup`, left/right Haar measures, non-unimodularity (`AffGroup.leftHaar_ne_smul_rightHaar`), and homogeneous/co-adjoint $L^p$ representations. |
| `Papers/arxiv_1209_5072/HardyDecomposition.lean` | §3.3 (Definition 3.2, Eqs. (3.7)–(3.10), Proposition 3.6) | Generalized Hardy spaces (`IsIrreducibleHardySubspace`, `IsPrimaryHardySubspace`), $L^2(0, \infty)$, $L^2(-\infty, 0)$, $H^2(\mathbb{R})$, $(H^2(\mathbb{R}))^\perp$, topological irreducibility, unitary non-equivalence (`intertwiner_hardy_antiHardy_eq_zero`), and Fourier spatial decomposition (`fourier_maps_hardy_decomposition`). |
| `Papers/arxiv_1209_5072/CovariantTransform.lean` | §4.1–4.3 (Definition 4.1, Remark 4.2, Examples 4.4–4.5, Eqs. (4.1)–(4.5)) | General fiducial covariant transform (`covariantTransform`, `covariantTransformLinear`), positive homogeneity, group wavelet transform (`waveletTransform`, `IsAdmissibleWavelet`), Calderón admissibility (`calderonPosConst`, `calderonNegConst`, `lintegral_waveletTransform_affQuasiRegL2_eq`), zero-mean sufficiency (`calderonConsts_lt_top_of_integral_eq_zero`), and the Mexican hat wavelet (`mexicanHatL2`, `isAdmissible_mexicanHatL2`). |
| `Papers/arxiv_1209_5072/BeyondAdmissibility.lean` | §4.4–4.5 (Examples 4.6–4.8, Remark 4.9, Eqs. (4.6)–(4.12)) | Inadmissible Cauchy, Poisson, and conjugate-Poisson fiducial functionals and mother wavelets (`cauchyWaveletL2`, `fourier_cauchyWaveletL2_and_inadmissible`), nonlinear modulus-averaging fiducial functional (`modulusAvgFiducial`, `covariantTransform_modulusAvgFiducial_eq`), hyperbolic linearization (`hyperbolicFiducial`, `iSup_hyperbolicFiducial_eq_modulusAvgFiducial`), and grand-maximal envelope (`grandIsometrySubgroup`). |
| `Papers/arxiv_1209_5072/ContravariantTransform.lean` | §5 (Definition 5.2, Examples 5.3–5.6, Definitions 5.7–5.8, Example 5.9) | Left-invariant pairings (`IsLeftInvariantPairing`), `contravariantTransform`, `haarPairing`, `inverseWaveletBochner`, `hardyPairingAff`, `supPairing`, vertical and non-tangential maximal functions (`contravariantTransform_supPairing_vertical`, `contravariantTransform_supPairing_nontangential`), boundary upper limits (`hardySupPairingAffNN`, `hardySupSupportPairingAff`, `hardySupSupportPairingAff_vertical_eq`, `hardySupSupportPairingAff_nontangential_eq`, `hardySupPairingAffNN_indicator_eq_hardySupSupportPairingAff`), `extendedContravariantTransform`, `IsNucleus`, `IsHardyAtom`, and `atomicDecomposition_summable`. |
| `Papers/arxiv_1209_5072/Intertwining.lean` | §6 (Theorem 6.1, Corollaries 6.2–6.3, Proposition 6.4, Corollary 6.5, Remark 6.6, Proposition 6.7, Corollary 6.8, Examples 6.9–6.11) | Left and right intertwining properties, relative and group convolutions (`groupLeftConvolution_covariantTransform`), derived fiducial actions, fiducial and mother-wavelet forms of Corollary 6.8 (`sum_smul_leftInvariantDeriv_covariantTransform_eq_zero`, `sum_conj_smul_leftInvariantDeriv_waveletTransform_eq_zero`) plus `counterexample_literal_conj_cauchyRiemann_fiducial`, Cauchy–Riemann and Laplace null equations, and dyadic subdivision (`covariantTransform_modulusAvg_dyadic_sum`). |
| `Papers/arxiv_1209_5072/Composition.lean` | §7.1–7.4 (Corollary 7.1, Lemma 7.2, Example 7.4, Corollary 7.5, Example 7.6) | Composition intertwining (`contravariant_comp_covariant_commutes`), unitary Schur's lemma (`schur_lemma_unitary_irreducible`), closed-graph $L^2(G, \mu)$ wavelet transform and adjoint inverse (`waveletTransformCLM`, `inverseWaveletL2`, `inverseWaveletL2_comp_waveletTransformCLM`), $H^2 \oplus (H^2)^\perp$ scalar characterization of $\rho_2$-intertwiners (`intertwining_affQuasiRegL2_eq_hardy_antiHardy_smul`), and the uncentered Hardy–Littlewood maximal function (`nontangentialMaximal_covariant_modulusAvg_eq`). |
| `Papers/arxiv_1209_5072/BoundaryHilbert.lean` | §7.5–7.6 (Example 7.7, Proposition 7.8, Example 7.9, Proposition 7.11, Lemma 7.12, Remark 7.13) | Symmetry characterization of `MeasureTheory.hilbertTransform` (`eq_smul_hilbertTransform_iff`), Dirac–Hilbert truncated principal-value slices (`hardyPairingAff_slice_dirac_hilbertReconVec`), $L^2$ convergence of conjugate-Poisson boundary slices (`tendsto_conjPoissonSliceL2_hilbertTransform`), and non-tangential boundary convergence on $\mathcal{B}(\mathbb{R})$ (`tendsto_nontangential_covariantTransform_BUC`, `tendsto_nontangential_l1FiducialBUC`, `tendsto_nontangential_poissonKernel_BUC`). |
| `Papers/arxiv_1209_5072/TransportedNorms.lean` | §8 (Proposition 8.1, Examples 8.2–8.3, Proposition 8.4, Examples 8.5–8.7, Proposition 8.8, Corollaries 8.9–8.10) | Covariant and contravariant transported norms and seminorms (`covariantTransportedNorm`, `contravariantSeminorm`, `contravariantSeminorm_add_covariant`), normalized wavelet isometries (`waveletTransformIsometry`, `lintegral_waveletTransform_symmetricBandlimitedWaveletL2`), upper-half-plane Hardy $H^2$-norm identities (`hardyUpperHalfPlaneNorm2_poissonWaveletL2`, `hardyUpperHalfPlaneNorm2_conjPoissonWaveletL2`), Carleson squares and measure norms (`carlesonMeasureNorm`, `lintegral_planarAffQuasiRegOne_unitSquare`), the wavelet orthogonality relation (`wavelet_orthogonality_relation`, `waveletOrthogonalityConst_sesquilinear`), and unconditional non-vacuity theorems. |

## Formalization Notes

This document records minor algebraic sign, domain, hypothesis, normalization, and
complex-conjugation discrepancies encountered when formalizing `epal-real-complex-tech.tex`
(`arXiv:1209.5072v4`) in Lean 4, together with explicit scope notes for $p = 2$ specializations.
None of these items invalidates the downstream theory; in each case, the repaired identity (and,
where applicable, an explicit comparison witness) is proved in `namespace Papers.arxiv_1209_5072`.

1. **Corollary 6.8 (`epal-real-complex-tech.tex:1896-1909`) — Conjugation in fiducial vs.
   mother-wavelet annihilation**:
   - In Corollary 6.8, differentiating Proposition 6.7
     ($R(\exp(t X_j))(\mathcal{W}_F f)(g) = (\rho_B(\exp(t X_j)) F)(\rho(g^{-1}) f)$) at $t = 0$
     yields $(\mathfrak{L}_{X_j}(\mathcal{W}_F f))(g) = (d\rho_B^{X_j} F)(\rho(g^{-1}) f)$
     (`Papers.arxiv_1209_5072.leftInvariantDeriv_covariantTransform`), which is $\mathbb{C}$-linear
     in $F$. Consequently, $(\sum_j a_j d\rho_B^{X_j}) F = 0$ implies
     $(\sum_j a_j \mathfrak{L}_{X_j})(\mathcal{W}_F f) = 0$ with unconjugated scalars $a_j$
     (`Papers.arxiv_1209_5072.sum_smul_leftInvariantDeriv_covariantTransform_eq_zero`), whereas the
     printed display writes $D = \sum_j \bar{a}_j \mathfrak{L}^{X_j}$.
   - Complex conjugation $\bar{a}_j$ arises when the null condition $(\sum_j a_j d\rho^{X_j}) v_0 =
     0$ is placed on a mother wavelet $v_0$ inside the conjugate-linear inner product
     $F_{v_0}(v) = \langle v_0, v \rangle_{\mathbb{C}}$, as used immediately afterward in
     Example 6.9. Both statements are formalized
     (`Papers.arxiv_1209_5072.sum_conj_smul_leftInvariantDeriv_waveletTransform_eq_zero`), together
     with an explicit counterexample on `AffGroup` and $L^1(\mathbb{R})$ to literal conjugation on
     linear fiducial functionals
     (`Papers.arxiv_1209_5072.counterexample_literal_conj_cauchyRiemann_fiducial`).

2. **Example 4.6, Eqs. (4.7)–(4.8) (`epal-real-complex-tech.tex:1228-1261`) — Fourier transform /
   Hardy-space membership of $c$ and sign conventions in $F_\pm$ combinations**:
   - Under the paper's Fourier convention $\hat{f}(\lambda) = \int_{\mathbb{R}} f(x) e^{-2\pi i x
     \lambda}\,dx$ (Eq. (3.10)), the Cauchy kernel $c(x) = \frac{1}{\pi i (i + x)}$ has pole at
     $x = -i$ in the lower half-plane and Fourier transform $\hat{c}(\lambda) = -2 \chi_{(0,
     \infty)}(\lambda) e^{-2\pi \lambda}$, so $c \in H^2(\mathbb{R})$ while $\bar{c}(x) =
     \frac{1}{\pi i (i - x)} \in (H^2(\mathbb{R}))^\perp$ has Fourier transform $2 \chi_{(-\infty,
     0)}(\lambda) e^{2\pi \lambda}$ (`Papers.arxiv_1209_5072.fourier_cauchyWaveletL2_and_inadmissible`).
   - With $F_\pm(f) = \frac{1}{\pi i} \int_{\mathbb{R}} \frac{f(x)\,dx}{i \mp x}$
     (Eq. (4.6)), one has $\frac{1}{i - x} + \frac{1}{i + x} = \frac{2 i}{i^2 - x^2} =
     -\frac{2 i}{1 + x^2}$ and $\frac{1}{i - x} - \frac{1}{i + x} = \frac{2 x}{i^2 - x^2} =
     -\frac{2 x}{1 + x^2}$. Thus the positive Poisson kernel $p(x) = \frac{1}{\pi(1 + x^2)}$ equals
     $-\frac{1}{2}(F_+ + F_-)$ (printed as $\frac{1}{2}(F_+ + F_-)$ in prose and $\frac{1}{2}(F_+
     - F_-)$ in the kernel display) and the conjugate Poisson kernel $q(x) = -\frac{x}{\pi(1 +
     x^2)}$ equals $\frac{i}{2}(F_+ - F_-)$, verified in
     `Papers.arxiv_1209_5072.poissonKernelFun_eq_cauchyDiff`.

3. **Example 4.7, Eq. (4.10) (`epal-real-complex-tech.tex:1305-1310`) — Group inverse and
   $L^p$ scaling exponent**:
   - Under $(a, b)^{-1} = (a^{-1}, -b / a)$ (printed inline as $(1 / a, -1 / b)$) and the
     homogeneous action $(\rho_p(g^{-1}) f)(x) = a^{1 / p} f(a x + b)$ with $dx = a^{-1}\,dy$, the
     modulus-averaging covariant transform satisfies
     $(\mathcal{W}_{F_m}^{\rho_p} f)(a, b) = \frac{a^{-1 / q}}{2} \int_{b - a}^{b + a} |f(y)|\,dy$
     for $\frac{1}{p} + \frac{1}{q} = 1$
     (`Papers.arxiv_1209_5072.covariantTransform_modulusAvgFiducial_eq`), coinciding with the
     displayed prefactor $\frac{1}{2}$ at $p = 1, q = \infty$ and with the Hardy–Littlewood average
     $\frac{1}{2 a} \int_{b - a}^{b + a} |f(y)|\,dy$ at $p = \infty, q = 1$.

4. **Example 5.6, Eqs. (5.11)–(5.13) (`epal-real-complex-tech.tex:1684-1704`) — Non-negative vs.
   support-masked upper-limit pairing**:
   - Literal multiplication by the `{0, 1}`-valued indicator $v_0^+$ or $v_0^*$ outside the
     ray/cone maps strictly negative values of $f(a, b)$ to $0$, clamping $\sup_b (f_1(a, b)
     f_2(a, b))$ at $\ge 0$ unless $f_1 \ge 0$ (`Papers.arxiv_1209_5072.hardySupPairingAffNN`) or
     the indicator restricts the domain of the supremum
     (`Papers.arxiv_1209_5072.hardySupSupportPairingAff`). Both formulations, the normal and
     non-tangential upper-limit realizations
     (`Papers.arxiv_1209_5072.hardySupSupportPairingAff_vertical_eq`,
     `Papers.arxiv_1209_5072.hardySupSupportPairingAff_nontangential_eq`), and their coincidence on
     non-negative functions (`Papers.arxiv_1209_5072.hardySupPairingAffNN_indicator_eq_hardySupSupportPairingAff`)
     are formalized in `ContravariantTransform.lean`.

5. **Example 6.11 (`epal-real-complex-tech.tex:1959-1974`) — Dyadic subdivision under $\rho_1$
   vs. $\rho_\infty$**:
   - Consistent with item 3, the unweighted dyadic sum $u(a, b) = u(a / 2, b + a / 2) +
     u(a / 2, b - a / 2)$ holds for $\rho_1$, whereas $\rho_\infty$ satisfies the dyadic average
     relation $u_\infty(a, b) = \frac{1}{2}(u_\infty(a / 2, b + a / 2) +
     u_\infty(a / 2, b - a / 2))$; both identities are proved in
     `Papers.arxiv_1209_5072.covariantTransform_modulusAvg_dyadic_sum`.

6. **Proposition 7.11 (`epal-real-complex-tech.tex:2276-2339`) — Boundedness and linearity on
   $\mathcal{B}(\mathbb{R})$**:
   - The source statement omits explicit linearity and boundedness assumptions on the functional
     $F : \mathcal{B}(\mathbb{R}) \to \mathbb{R}$ while assuming translation continuity of
     $b \mapsto F(\rho_\infty(1, b) f)$; however, the source proof implicitly uses both linearity and
     boundedness (`epal-real-complex-tech.tex:2295, 2318, 2321`). Without linearity, the literal
     statement fails (for instance, $F(f) = (f(0))^2$ satisfies Eq. (7.5) and translation continuity
     on $\mathcal{B}(\mathbb{R})$, yet has boundary limit $(f(t))^2 \neq F(1) \cdot f(t)$).
   - Consequently, `Papers.arxiv_1209_5072.tendsto_nontangential_covariantTransform_BUC` assumes
     a continuous linear functional `F : BUCReal →L[ℝ] ℝ`, from which translation continuity of
     $b \mapsto F(\rho_\infty(1, b) f)$ follows automatically (established as its first conjunct).

7. **Section 3.3 (`epal-real-complex-tech.tex:1004, 1018–1022, 1052–1053`) — Fourier–reflection
   commutation and co-adjoint intertwining**:
   - The source text states twice that spatial reflection $(J f)(\lambda) = f(-\lambda)$
     anticommutes with the Fourier transform ($\mathcal{F} J = -J \mathcal{F}$). Under Eq. (3.10),
     $\int_{\mathbb{R}} f(-x) e^{-2\pi i \lambda x}\,dx = \int_{\mathbb{R}} f(y) e^{-2\pi i
     (-\lambda) y}\,dy$, so $\mathcal{F}$ commutes with $J$
     (`Papers.arxiv_1209_5072.fourier_reflectionL2`: $\mathcal{F} J = J \mathcal{F}$).
   - At `epal-real-complex-tech.tex:1004`, the display writes $\mathcal{F}\rho_2(a, b) =
     \hat{\rho}_2(1, b)\mathcal{F}$ instead of $\hat{\rho}_2(a, b)\mathcal{F}$;
     `Papers.arxiv_1209_5072.fourier_affQuasiRegL2` formalizes the exact intertwining
     $\mathcal{F}(\rho_2(g) f) = \hat{\rho}_2(g)(\mathcal{F} f)$.

8. **Example 4.5, Eq. (4.4) (`epal-real-complex-tech.tex:1182–1186`) — Two-sided Calderón
   admissibility**:
   - Eq. (4.4) writes only the positive-frequency Calderón integral
     $\int_0^\infty |\hat{v}_0(\lambda)|^2\,\frac{d\lambda}{\lambda} < \infty$, which suffices on
     $H^2(\mathbb{R})$ or for wavelets with $|\hat{v}_0(-\lambda)| = |\hat{v}_0(\lambda)|$. For
     general complex $v_0 \in L^2(\mathbb{R})$, admissibility requires finiteness of both
     `calderonPosConst v₀` and `calderonNegConst v₀`
     (`Papers.arxiv_1209_5072.lintegral_waveletTransform_affQuasiRegL2_eq`).

9. **Additional source-formula harmonizations (Examples 4.6, 5.4, 5.5, 7.4, and 7.7)**:
   - *Cauchy-integral normalization* (`epal-real-complex-tech.tex:1224, 1594–1598`): Because Eq. (4.6)
     uses $(\pi i)^{-1}$ whereas Eq. (2.1) uses $(2\pi i)^{-1}$, the Cauchy covariant and boundary
     slices recover $-2$ times the Cauchy integral rather than $-1$
     (`Papers.arxiv_1209_5072.covariantTransform_cauchyFiducialPos_eq`,
     `Papers.arxiv_1209_5072.hardyPairingAff_slice_cauchyWavelet`).
   - *Open cone interval* (`epal-real-complex-tech.tex:1640–1645` vs. `1662–1666`):
     `Papers.arxiv_1209_5072.nontangentialReconVec` uses the open interval `(-1, 1)` rather than
     `[-1, 1]` in Eq. (5.8) so that the maximal pairing matches the strict non-tangential cone
     $|b - t| < a$ in Eqs. (5.10), (5.13), and (7.2).
   - *Duflo–Moore constant in Example 7.4* (`epal-real-complex-tech.tex:2081–2083`): By Schur's lemma,
     $\mathcal{M}_{w_0} \circ \mathcal{W}_{v_0} = k I$ holds for any admissible pair $v_0, w_0 \in H$
     (where $k$ can vanish if $v_0$ and $w_0$ are orthogonal in the Duflo–Moore inner product), and
     $k = \alpha(v_0) \neq 0$ holds specifically when $w_0 = v_0$
     (`Papers.arxiv_1209_5072.inverseWaveletL2_comp_waveletTransformCLM`).
   - *Shifted Hilbert truncation domain* (`epal-real-complex-tech.tex:2172–2173`): Eq. (7.3) prints
     the truncation domain as $|b| > a$ instead of $|t - b| > a$;
     `Papers.arxiv_1209_5072.hardyPairingAff_slice_dirac_hilbertReconVec` formalizes the shifted
     truncation domain $|t - b| > a$.

10. **Examples 3.3 and 8.3 (`epal-real-complex-tech.tex:887–895, 2461–2477`) — Hilbert-space
    ($p = 2$) specialization**:
    - Both the classical Hardy-space example (`Papers.arxiv_1209_5072.isIrreducibleHardySubspace_hardySpaceL2`,
      Example 3.3) and the transported-norm equality for the Poisson covariant transform
      (`Papers.arxiv_1209_5072.hardyUpperHalfPlaneNorm2_poissonWaveletL2`, Example 8.3, Eq. (8.2))
      are formalized in the Hilbert-space setting $p = 2$ (alongside Corollary 8.10), whereas the
      upper-half-plane Hardy norm `Papers.arxiv_1209_5072.hardyUpperHalfPlaneNorm` and its
      left-invariance `Papers.arxiv_1209_5072.hardyUpperHalfPlaneNorm_leftRegularFun` are
      formalized for general $p$.
