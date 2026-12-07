# Spinor Frenet Equations in Three-Dimensional Lie Groups (`arXiv:1212.6560v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Sign Omission in Display Equation (3.2)

- **Source location**: `main.tex`, Section 3, display equation (3.2) (lines 341–344) of `arXiv:1212.6560v1` (O. Zeki Okuyucu, Ö. Gökmen Yıldız, and Murat Tosun, *Spinor Frenet equations in three dimensional Lie groups*).
- **Note**: In Section 2, display equation (2.5) (lines 216–218) defines the correspondence between a two-component complex spinor $\phi \in \mathbb{C}^2$ and an oriented orthogonal triad $(a, b, c)$ in $\mathbb{R}^3$ via
  $$a + i b = \phi^t \sigma \phi, \qquad c = -\widehat{\phi^t} \sigma \phi.$$
  When specializing $(a, b, c) = (N, B, T)$ in Section 3, display equation (3.2) writes
  $$N + i B = \phi^t \sigma \phi, \qquad T = \widehat{\phi^t} \sigma \phi,$$
  omitting the minus sign in the second equation. The subsequent derivation following (3.4) (`2g(N + iB) - 2h(T)`) and Theorem 3.1 in fact rely on the signed relation $T = -\widehat{\phi^t} \sigma \phi$ from (2.5); with the unsigned relation $T = +\widehat{\phi^t} \sigma \phi$, differentiating $N + iB = \phi^t \sigma \phi$ yields $+2hT$ instead of $-2hT$, which would negate the $\frac{\kappa}{2}\widehat{\phi}$ term.
- **Counterexample and formalization**: For every right-handed orthonormal frame $(T, N, B)$ in $\mathbb{R}^3$ (and in the Lie algebra $T_1 G$ of any three-dimensional Lie group $G$), the unsigned system $N + i B = \phi^\top \sigma \phi$ and $T = \widehat{\phi}^\top \sigma \phi$ has no solution $\phi \in \mathbb{C}^2$ whatsoever:
  - `Papers.arxiv_1212_6560.not_exists_spinor_pos_mate_of_isRightHandedFrame3` (in `Papers/arxiv_1212_6560/SpinorTriad.lean`),
  - `Papers.arxiv_1212_6560.not_exists_unsigned_spinor_of_orthonormal_lieCross` (in `Papers/arxiv_1212_6560/SpinorFrenet.lean`), and
  - `Papers.arxiv_1212_6560.not_exists_unsigned_spinor_euclideanHelix` (in `Papers/arxiv_1212_6560/SpinorFrenet.lean`), which gives a counterexample to the unsigned equations at every parameter $s \in \mathbb{R}$ along a smooth unit-speed circular helix in $\mathbb{R}^3$.
- **Amended formalization**: Using the signed convention $T = -\widehat{\phi}^\top \sigma \phi$ of `(2.5)` (`Papers.arxiv_1212_6560.SpinorRepresentsTriad` and `Papers.arxiv_1212_6560.SpinorRepresentsLieTriad`), smooth unit spinor lifts exist locally along every $C^m$ right-handed moving frame (`Papers.arxiv_1212_6560.exists_contDiffAt_spinorRepresentsTriad`) and globally along the circular helix (`Papers.arxiv_1212_6560.euclideanHelixSpinor`), and Theorem `3.1` holds verbatim (`Papers.arxiv_1212_6560.frenet_deriv_iff_spinor_deriv`, `Papers.arxiv_1212_6560.lie_frenet_iff_spinor_deriv`, and `Papers.arxiv_1212_6560.covariant_frenet_iff_spinor_deriv`).

## Source & Attribution

- **Title**: *Spinor Frenet Equations in Three Dimensional Lie Groups*
- **Author(s)**: O. Zeki Okuyucu, Ö. Gökmen Yıldız, Murat Tosun
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1212.6560 (`arXiv:1212.6560v1`); DOI: https://doi.org/10.1007/s00006-016-0651-4; Advances in Applied Clifford Algebras, December 2016, Volume 26, Issue 4, pp 1341-1348
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sections 2 and 3 of Okuyucu, Yıldız, and Tosun (`arXiv:1212.6560v1`), formulating the Frenet–Serret equations of unit-speed curves in three-dimensional Lie groups equipped with a bi-invariant Riemannian metric in terms of two-component complex spinors $\phi \in \mathbb{C}^2$.

Every declaration in `Papers/arxiv-1212.6560/` lives inside `namespace Papers.arxiv_1212_6560` and is exported through `Papers/arxiv-1212.6560.lean`. In addition to proving all main theorems and corollaries of the paper, the formalization provides:

- Local $C^m$ unit spinor lifts along right-handed moving frames (`exists_contDiffAt_spinorRepresentsTriad` and `exists_contDiffAt_spinor_frenet_of_arcLength_curve`).
- Explicit non-degenerate curved unit-speed curve witnesses on all three classes of three-dimensional Lie groups treated in Section 3:
  1. A circular helix on the abelian Lie group $\mathbb{R}^3$ (`euclideanHelix`, curvature $\kappa = 3/5$, torsion $\tau = 4/5$, Lie-group torsion $\tau_G = 0$, together with an explicit global $C^\infty$ unit spinor solution `euclideanHelixSpinor`).
  2. A tilted composite rotation curve on $SO(3)$ (`so3TiltedRotationCurve`, curvature $\kappa = 12/25$, Lie-group torsion $\tau_G = 1/2$).
  3. A latitude circle on $S^3 \subset \mathbb{H}$ (`s3LatitudeCurve`, curvature $\kappa = 4/3$, Lie-group torsion $\tau_G = 1$).
- A compiling refutation of the sign omission in display equation `(3.2)` (`not_exists_spinor_pos_mate_of_isRightHandedFrame3` and `not_exists_unsigned_spinor_euclideanHelix`), documented in `## Formalization Notes`.

## Module Map & Source Correspondence

| Module | Paper Section & Labels | Key Lean Declarations (`Papers.arxiv_1212_6560.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_1212_6560/SpinorTriad.lean` | Sec. 2 Eqs. (2.5)–(2.6); Sec. 3 Eqs. (3.2)–(3.4), Thm. 3.1 | `complexify3`, `spinorMate`, `spinorSigma`, `spinorSigmaPairing`, `spinorNormSq`, `spinorVecA`, `spinorVecB`, `spinorVecC`, `SpinorRepresentsTriad`, `spinorRepresentsTriad_eq_or_eq_neg`, `exists_spinorRepresentsTriad`, `exists_spinorRepresentsTriad_cyclic`, `linearIndependent_spinor_spinorMate`, `existsUnique_smul_add_smul_spinorMate`, `frenet_hasDerivAt_iff_spinor_hasDerivAt`, `frenet_deriv_iff_spinor_deriv`, `exists_contDiffAt_spinorRepresentsTriad`, `not_exists_spinor_pos_mate_of_isRightHandedFrame3` |
| `Papers/arxiv_1212_6560/BiInvariantMetric.lean` | Sec. 2 Eqs. (2.1)–(2.3), Def. 2.1, Prop. 2.2 | `inner_lie_eq_inner_lie`, `leviCivitaConnection_mulInvariantVectorField`, `leftTrivialize`, `lieCurveVelocity`, `alongCurve_leviCivita_mulInvariantVectorField`, `lieCross`, `lieGroupTorsion`, `lieGroupTorsion_eq_of_isRightHandedFrame3`, `lie_tangent_normal_eq_two_lieGroupTorsion`, `lie_tangent_binormal_eq_neg_two_lieGroupTorsion` |
| `Papers/arxiv_1212_6560/BiInvariantFrenet.lean` | Sec. 2 Def. 2.1 / Eq. (2.4) (Çiftçi identity); Sec. 3 Eq. (3.1) | `lieTangent`, `lieCurvature`, `lieNormal`, `lieBinormal`, `lieTorsion`, `curveLieGroupTorsion`, `covariant_frenet_iff_lie_frenet`, `lie_frenet_equations`, `lie_frenet_matrix_form`, `covariant_lie_frenet_equations`, `curveLieGroupTorsion_eq_ciftci` |
| `Papers/arxiv_1212_6560/SpinorFrenet.lean` | Sec. 3 Thm. 3.1, Rem. 3.2(i), Cor. 3.3 | `SpinorRepresentsLieTriad`, `lie_frenet_iff_spinor_deriv`, `covariant_frenet_iff_spinor_deriv`, `spinor_frenet_of_arcLength_curve`, `exists_contDiffAt_spinor_frenet_of_arcLength_curve`, `lieGroupTorsion_eq_zero_of_commGroup`, `lie_frenet_iff_spinor_deriv_commGroup`, `covariant_frenet_iff_spinor_deriv_commGroup`, `spinor_frenet_of_arcLength_curve_commGroup`, `euclideanHelix`, `euclideanHelixSpinor`, `exists_contDiff_spinor_frenet_euclideanHelix`, `not_exists_unsigned_spinor_euclideanHelix` |
| `Papers/arxiv_1212_6560/SpecialOrthogonalThree.lean` | Sec. 3 Rem. 3.2(ii), Cor. 3.4 | `SO3Group`, `so3BiInvariantMetric`, `so3OrthonormalBasis`, `lieGroupTorsion_so3OrthonormalBasis`, `lie_frenet_so3_iff_spinor_deriv`, `covariant_frenet_so3_iff_spinor_deriv`, `spinor_frenet_so3`, `exists_contDiffAt_spinor_frenet_so3`, `so3TiltedRotationCurve`, `exists_contDiffAt_spinor_frenet_so3TiltedRotationCurve` |
| `Papers/arxiv_1212_6560/ThreeSphere.lean` | Sec. 3 Rem. 3.2(iii), Cor. 3.5 | `S3Group`, `s3BiInvariantMetric`, `s3OrthonormalBasis`, `lieGroupTorsion_s3OrthonormalBasis`, `lie_frenet_s3_iff_spinor_deriv`, `covariant_frenet_s3_iff_spinor_deriv`, `spinor_frenet_s3`, `exists_contDiffAt_spinor_frenet_s3`, `s3LatitudeCurve`, `exists_contDiffAt_spinor_frenet_s3LatitudeCurve` |
