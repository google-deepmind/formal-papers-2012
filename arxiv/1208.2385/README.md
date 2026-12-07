# A proof of the main theorem on Bezoutians

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Branko Ćurgus, Aad Dijksma
- **Title**: *A proof of the main theorem on Bezoutians*
- **Source**: `arXiv:1208.2385v2` (https://arxiv.org/abs/1208.2385)

## Overview & Scope

This formalization provides a complete, self-contained proof of every definition, matrix identity,
nullity theorem, and final remark in `main.tex` inside
`namespace Papers.arxiv_1208_2385`, built on canonical shared carriers (`Polynomial`,
`Polynomial.bezoutianMatrix`, `Polynomial.degreeLT`, `Polynomial.homogenize`,
`EuclideanDomain.gcd`, `Matrix`, and `Module.finrank`).

Rather than appealing to an external proof of the Bezoutian rank formula, the formalization
follows Ćurgus and Dijksma's exact four-section argument and Section 5 remarks:

1. Defining the reverse identity $Z$, nilpotent Jordan block $N$, Hankel matrix $H_f$, Toeplitz
   matrix $T_f$, Vandermonde vector $V_n(z)$, and resultant matrix $R$, and establishing
   $T_f^\top = Z T_f Z$ and the Toeplitz/Hankel commutativity relations.
2. Comparing two bivariate representations of $(z^n - w^n) b(z, w)$ to obtain the symplectic
   identity $R^\top \begin{bmatrix} 0 & Z \\ -Z & 0 \end{bmatrix} R = \begin{bmatrix} 0 & -B \\ B & 0 \end{bmatrix}$
   and the explicit formula $B = H_f T_g - H_g T_f = B^\top$.
3. Establishing the block-matrix factorization connecting $R$ and $\begin{bmatrix} B & 0 \\ 0 & I \end{bmatrix}$
   to prove $\dim \ker R = \dim \ker B$ when $n = \max\{\deg f, \deg g\}$.
4. Characterizing $\ker M$ for the multiplication operator
   $M : K^2[z]_{<n} \to K[z]_{<2n}$, identifying the matrix of $M$ in the standard monomial bases
   as $R^\top$, and concluding $\dim \ker B = \dim \ker R = \deg \gcd(f, g)$ (and over $\mathbb{C}$,
   the number of common zeros counted with multiplicities).
5. Extending the formula to arbitrary degree bounds $n \ge m = \max\{\deg f, \deg g\}$, proving
   $\dim \ker B_n = \dim \ker R_{2n} = n - m + \deg \gcd(f, g) = \deg \gcd(\bar{f}, \bar{g})$
   for the degree-$n$ homogenizations $\bar{f}, \bar{g}$ (with $y = 0$ a common zero of exact
   multiplicity $n - m$), and verifying concrete complex non-vacuity witnesses.

## Module Map

| Module | Sections | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_1208_2385/NotationAndMatrices.lean` | Sections 1–2 | `reverseIdentity`, `nilpotentJordan`, `hankelMatrix`, `toeplitzMatrix`, `toeplitzMatrix_transpose`, `toeplitzMatrix_mul_comm`, `hankelMatrix_mul_reverseIdentity_mul_comm`, `vandermondeVec`, `resultantBlockMatrix`, `resultantMatrix`, `resultantMatrix_mulVec_vandermonde`, `bezoutianBilinear`, `resultantBlockMatrix_symplectic_eq_bezoutian`, `resultantMatrix_symplectic_eq_bezoutian`, `bezoutianMatrix_eq_hankel_mul_toeplitz_sub_and_transpose` |
| `Papers/arxiv_1208_2385/NullityAndMainTheorem.lean` | Sections 3–4 | `matrixNullity`, `eqaad_block_factorization`, `isUnit_hankelMatrix`, `matrixNullity_resultant_eq_bezoutian`, `multiplicationOp`, `mem_ker_multiplicationOp_iff`, `finrank_ker_multiplicationOp`, `toMatrix_multiplicationOp`, `main_theorem_bezoutian`, `main_theorem_bezoutian_complex` |
| `Papers/arxiv_1208_2385/GeneralizedAndHomogenization.lean` | Section 5 | `bezoutianMatrix_eq_pad_zero`, `matrixNullity_bezoutian_shift`, `matrixNullity_resultant_shift`, `generalized_main_theorem_bezoutian`, `zero_at_infinity_multiplicity`, `homogenize_gcd_isGreatestCommonDivisor`, `generalized_main_theorem_homogenization`, `generalized_main_theorem_homogenization_gcd`, `generalized_main_theorem_bezoutian_complex`, `complex_quadratic_nonvacuity_witness`, `complex_unequal_degree_nonvacuity_witness` |
| `Papers/arxiv-1208.2385.lean` | Umbrella | Re-exports all three submodules |

## Source Correspondence

| Paper Location (`main.tex`) | Formal Declaration (`Papers.arxiv_1208_2385.*`) |
| --- | --- |
| Eq. (1) (`main.tex:93`), Section 4 (`main.tex:382`) | `main_theorem_bezoutian`, `matrixNullity_bezoutian_eq_natDegree_gcd`, `matrixNullity_resultant_eq_natDegree_gcd`, `main_theorem_bezoutian_complex` |
| Section 1 matrices $Z, N, H_f, T_f$ (`main.tex:106–156`) | `reverseIdentity`, `nilpotentJordan`, `hankelMatrix`, `toeplitzMatrix` |
| Eq. (2) (`main.tex:159`) | `toeplitzMatrix_transpose` |
| Eq. (3) (`main.tex:164`) | `toeplitzMatrix_mul_comm`, `reverseIdentity_mul_hankelMatrix_mul_comm`, `hankelMatrix_mul_reverseIdentity_mul_comm` |
| Eq. (4) (`main.tex:184–187`) | `resultantBlockMatrix`, `resultantMatrix` |
| Eq. (5) (`main.tex:192–194`) | `resultantBlockMatrix_mulVec_vandermonde`, `resultantMatrix_mulVec_vandermonde` |
| Eq. (6) (`main.tex:203`) | `bezoutianBilinear`, `sub_mul_bezoutianBilinear` (on `Polynomial.bezoutianMatrix`) |
| Eq. (7) (`main.tex:272–280`) | `resultantBlockMatrix_symplectic_eq_bezoutian`, `resultantMatrix_symplectic_eq_bezoutian` |
| Eq. (8) (`main.tex:320`) | `bezoutianMatrix_eq_hankel_mul_toeplitz_sub`, `bezoutianMatrix_eq_hankel_mul_toeplitz_sub_and_transpose` |
| Eq. (9) (`main.tex:328–336`) | `eqaad_block_factorization` |
| Eq. (10) (`main.tex:341`) | `matrixNullity_resultant_eq_bezoutian_of_coeff_ne_zero`, `matrixNullity_resultant_eq_bezoutian` |
| Eq. (11) (`main.tex:356–357`) | `mem_ker_multiplicationOp_iff_general`, `mem_ker_multiplicationOp_iff`, `kerMultiplicationOpEquiv`, `finrank_ker_multiplicationOp` |
| Section 4 matrix of $M$ is $R^\top$ (`main.tex:380`) | `toMatrix_multiplicationOp`, `matrixNullity_resultant_eq_finrank_ker_multiplicationOp` |
| Section 5 block padding & shifts (`main.tex:392–397`) | `bezoutianMatrix_eq_pad_zero`, `matrixNullity_bezoutian_shift`, `matrixNullity_resultant_shift` |
| Eq. (12) (`main.tex:388`) | `generalized_main_theorem_bezoutian` |
| Section 5 homogenization & zero at infinity (`main.tex:401–407`) | `zero_at_infinity_multiplicity`, `homogenize_gcd_isGreatestCommonDivisor`, `generalized_main_theorem_homogenization`, `generalized_main_theorem_homogenization_gcd`, `generalized_main_theorem_bezoutian_complex` |

## Formalization Notes

- **Algebraic generality beyond $\mathbb{C}$**: While `main.tex:104` (`arXiv:1208.2385`) states the paper over $\mathbb{C}[z]$, Sections 1–2 (`NotationAndMatrices.lean`, together with `eqaad_block_factorization` and `bezoutianMatrix_eq_pad_zero`) are formalized over an arbitrary commutative ring `[CommRing R]` (with `matrix_eq_of_vandermonde_bilinear_eq` proved over any `[CommRing K] [IsDomain K] [Infinite K]` and Eq. (7) `resultantBlockMatrix_symplectic_eq_bezoutian` lifted to `R[X][X]` to hold for any commutative ring `R`), and Sections 3–5 (`NullityAndMainTheorem.lean`, `GeneralizedAndHomogenization.lean`) are formalized over an arbitrary field `[Field K]` (plus `[IsAlgClosed K]` in `natDegree_gcd_eq_card_roots_inter`), alongside the explicit complex specializations `main_theorem_bezoutian_complex` and `generalized_main_theorem_bezoutian_complex` over `ℂ[X]`.
- **Non-degeneracy guards for totalized `natDegree` and `roots`**:
  - `f ≠ 0 ∨ g ≠ 0` (`hne`) is included in `mem_ker_multiplicationOp_iff_general`, `mem_ker_multiplicationOp_iff`, `kerMultiplicationOpEquiv`, `finrank_ker_multiplicationOp_general`, `finrank_ker_multiplicationOp`, `main_theorem_bezoutian`, `matrixNullity_bezoutian_eq_natDegree_gcd`, `matrixNullity_resultant_eq_natDegree_gcd`, `matrixNullity_resultant_shift`, `generalized_main_theorem_bezoutian`, `zero_at_infinity_multiplicity`, `homogenize_gcd_isGreatestCommonDivisor`, `totalDegree_eq_of_isGreatestCommonDivisor_homogenize`, `generalized_main_theorem_homogenization`, and `generalized_main_theorem_homogenization_gcd`. Under Lean's totalized conventions, `(0 : K[X]).natDegree = 0` and `EuclideanDomain.gcd 0 0 = 0`, whereas when $f = g = 0$ and $n > 0$ we have $\ker M = K^2[z]_{<n}$ of dimension $2n \ne n$; classically $\deg 0 = -\infty$ is excluded.
  - `f ≠ 0 ∧ g ≠ 0` (`hf0`, `hg0`) is included in `natDegree_gcd_eq_card_roots_inter`, `main_theorem_bezoutian_complex`, and `generalized_main_theorem_bezoutian_complex` because `(0 : K[X]).roots = 0` in Mathlib, so `(f.roots ∩ g.roots).card` matches `(EuclideanDomain.gcd f g).natDegree` precisely when both `f` and `g` are nonzero.
  - `n = 0 ∨ f.coeff n ≠ 0` (`hcoeff`) is included in `isUnit_reverseIdentity_mul_hankelMatrix`, `isUnit_hankelMatrix`, and `matrixNullity_resultant_eq_bezoutian_of_coeff_ne_zero`, capturing the Section 3 hypothesis $n = \deg f$ (`main.tex:339`) while also covering the $0 \times 0$ case $n = 0$.
- **Section 5 notation normalization (`main.tex:401`)**: At `main.tex:401` (`arXiv:1208.2385`), the displayed formula prints $\dim \ker B_n = \dim \ker R_n = \deg \gcd(\bar{f}, \bar{g})$, using $R_n$ where the $2n \times 2n$ resultant matrix $R_{2n}$ of degree bound $n$ (as in Eq. (12) at `main.tex:388` and `main.tex:394`) is intended. In `GeneralizedAndHomogenization.lean`, `generalized_main_theorem_homogenization` and `generalized_main_theorem_homogenization_gcd` use `resultantMatrix n f g` (size `2 * n`), matching $R_{2n}$.
- **Source identifier**: `arXiv:1208.2385` is cited without a version suffix since no specific arXiv version tag is recorded in the accompanying source metadata.

## Source & Attribution

- **Title**: *A proof of the main theorem on Bezoutians*
- **Author(s)**: Branko Ćurgus, Aad Dijksma
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1208.2385 (`arXiv:1208.2385`); arXiv math.RA (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
