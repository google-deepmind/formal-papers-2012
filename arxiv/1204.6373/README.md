# Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lamei Yuan and Hong You, *"Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras"* (`arXiv:1204.6373v1`).

## Formalization Notes

The notes below record four minor statement discrepancies encountered while formalizing Lamei Yuan and Hong You, *"Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras"*, `arXiv:1204.6373v1` (`main.tex`). Each item pairs a compiling complex counterexample (satisfying the paper's characteristic-zero base-field convention) with the corresponding structural and repaired Lean 4 theorems.

---

### 1. Multiplicativity of $\alpha$ in Theorem 3.6 (`\label{twist}`, `main.tex:577-583`)

- **Source location (`arXiv:1204.6373v1`)**: Definition 2.4 (`main.tex:293-298`), Definition 2.6 (`main.tex:318-330`), and Theorem 3.6 (`\label{twist}`, `main.tex:577-583`).
- **Note**: Definition 2.6 defines a Hom-Novikov algebra $(\mathcal{A}, \mu, \alpha)$ with $\alpha$ required to be an algebra homomorphism ($\alpha(xy) = \alpha(x)\alpha(y)$), whereas Definition 2.4 defines a Hom-associative algebra $(\mathcal{A}, \mu, \alpha)$ assuming only that $\alpha$ is linear. Theorem 3.6 assumes $(\mathcal{A}, \mu, \alpha)$ is a commutative Hom-associative algebra with a linear map $\partial$ satisfying $\partial(x\partial(y)) = \partial(x)\partial(y)$ and $\partial \circ \alpha = \alpha \circ \partial$, and concludes that $(\mathcal{A}, \star, \alpha)$ with $x \star y = x\partial(y)$ is a Hom-Novikov algebra. The calculation in `main.tex:535-575` establishes the two Hom-Novikov identities $(x \star y) \star \alpha(z) = (x \star z) \star \alpha(y)$ and $(x \star y) \star \alpha(z) - \alpha(x) \star (y \star z) = (y \star x) \star \alpha(z) - \alpha(y) \star (x \star z)$, but $\alpha$ need not be multiplicative for $\star$ unless $\alpha$ is multiplicative for $\mu$: on $\mathcal{A} = \mathbb{C}$ with usual multiplication, $\alpha = 2\,\mathrm{id}$, and $\partial = \mathrm{id}$, every hypothesis of Theorem 3.6 holds while $\alpha(1 \star 1) = 2 \neq 4 = \alpha(1) \star \alpha(1)$.
- **Counterexample (`Papers/arxiv_1204_6373/HomNovikov.lean`)**: `Papers.arxiv_1204_6373.rightOpMul_complex_two_smul_counterexample`.
- **Formalized statements (`Papers/arxiv_1204_6373/HomNovikov.lean`)**:
  - `Papers.arxiv_1204_6373.isHomNovikov_rightOpMul_of_commHomAssoc` (proving `HomAlgebra.IsHomNovikov` under the exact hypotheses of Theorem 3.6).
  - `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_rightOpMul_of_commHomAssoc` (proving `HomAlgebra.IsMultiplicativeHomNovikov` with the additional hypothesis `HomAlgebra.IsMultiplicative μ α`).

---

### 2. Negative Exponents for $c \neq 0$ in Example 3.8 (`main.tex:620-656`)

- **Source location (`arXiv:1204.6373v1`)**: Example 3.8, second part (`main.tex:620-656`).
- **Note**: On the complex superalgebra $\mathcal{A} = \mathbb{C}[t, t^{-1}] \oplus \theta \mathbb{C}[t, t^{-1}]$, the first part of Example 3.8 (`main.tex:593-618`) defines $\partial(t^n + \theta t^m) = t^n$ and $(t^{n_1} + \theta t^{m_1}) \star_1 (t^{n_2} + \theta t^{m_2}) = t^{n_1 + n_2} + \theta t^{m_1 + n_2}$, which forms a Novikov algebra for all $n_1, n_2, m_1, m_2 \in \mathbb{Z}$. The second part (`main.tex:620-623`) defines an algebra endomorphism $\alpha$ on $\mathcal{A}$ by $\alpha(t^n + \theta t^m) = (t + c)^n$ for all $m, n \in \mathbb{Z}$ and fixed $c \in \mathbb{C}$. When $c \neq 0$, the element $t + c$ is not invertible in the Laurent polynomial ring $\mathbb{C}[t, t^{-1}]$ (every unit of $\mathbb{C}[t, t^{-1}]$ is a nonzero scalar multiple of a single monomial $t^k$), so $(t + c)^n \notin \mathbb{C}[t, t^{-1}]$ for $n < 0$ and no multiplicative endomorphism of $\mathbb{C}[t, t^{-1}] \oplus \theta \mathbb{C}[t, t^{-1}]$ sends $t + \theta t^m \mapsto t + c$.
- **Counterexamples (`Papers/arxiv_1204_6373/HomNovikov.lean`)**: `Papers.arxiv_1204_6373.not_isUnit_laurent_T_one_add_C` and `Papers.arxiv_1204_6373.not_exists_laurentSuper_multiplicative_shift`.
- **Formalized statements (`Papers/arxiv_1204_6373/HomNovikov.lean`)**:
  - `Papers.arxiv_1204_6373.isLeftNovikovBilin_laurentStar1` and `Papers.arxiv_1204_6373.laurentStar1_laurentSuperGen` (first part of Example 3.8 verbatim on `DualNumber (LaurentPolynomial ℂ)` for all $n_1, n_2, m_1, m_2 \in \mathbb{Z}$).
  - `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_polyStar2` and `Papers.arxiv_1204_6373.polyStar2_polySuperGen` (second part for all $c \in \mathbb{C}$ and $n_1, n_2, m_1, m_2 \in \mathbb{N}$ on `DualNumber (Polynomial ℂ)`).
  - `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_ratStar2` and `Papers.arxiv_1204_6373.ratStar2_ratSuperGen` (second part for all $c \in \mathbb{C}$ and all $n_1, n_2, m_1, m_2 \in \mathbb{Z}$ on the rational-function superalgebra `DualNumber (RatFunc ℂ)` = $\mathbb{C}(t) \oplus \theta \mathbb{C}(t)$).

---

### 3. Exponent of the Twisted Bilinear Form in Corollary 4.7 (`main.tex:811-817`)

- **Source location (`arXiv:1204.6373v1`)**: Proposition 4.6 (`main.tex:788-810`) and Corollary 4.7 (`main.tex:811-817`).
- **Note**: For a quadratic Hom-Novikov algebra $(\mathcal{A}, \mu, \alpha, B)$ whose automorphism $\alpha$ satisfies $B(\alpha(x), y) = B(x, \alpha(y))$, Proposition 4.6 proves that $(\mathcal{A}, \alpha \circ \mu, \alpha^2, B_{\alpha^2})$ is a quadratic Hom-Novikov algebra. Corollary 4.7 then states that $(\mathcal{A}, \alpha^n \circ \mu, \alpha^{n+1}, B_{\alpha^{n+1}})$ is a quadratic Hom-Novikov algebra for all $n > 0$. Because iterating the $B$-self-adjoint identity balances the twist exponents only up to an even power of $\alpha$, $B_{\alpha^{n+1}}$ is Hom-invariant when $n$ is odd, whereas for every positive even $n$ it can fail Hom-invariance: on $\mathcal{A} = \mathbb{C}^2$ with $\alpha(x_1, x_2) = (x_2, x_1)$, $\mu(x, y) = (x_2 y_2, x_1 y_1)$, and $B(x, y) = x_1 y_1 + x_2 y_2$, all hypotheses of Corollary 4.7 hold, yet at $n = 2$ (where $\star_2 = \alpha^2 \circ \mu = \mu$ and $\alpha^3 = \alpha$) one has
  $$B_{\alpha^3}\big(((1, 0) \star_2 (1, 0)),\, \alpha^3(0, 1)\big) = 1 \neq 0 = B_{\alpha^3}\big(\alpha^3(1, 0),\, ((1, 0) \star_2 (0, 1))\big).$$
  Using $B_{\alpha^{2n}}$ (which agrees with $B_{\alpha^2}$ in Proposition 4.6 when $n = 1$) restores Hom-invariance for all $n$.
- **Counterexamples (`Papers/arxiv_1204_6373/QuadraticHomNovikov.lean`)**: `Papers.arxiv_1204_6373.higherTwist_succ_complex_even_counterexample`, `Papers.arxiv_1204_6373.exists_pos_not_quadraticHomNovikov_higherTwist_succ_complex`, and `Papers.arxiv_1204_6373.higherTwist_succ_complex_two_counterexample`.
- **Formalized statements (`Papers/arxiv_1204_6373/QuadraticHomNovikov.lean`)**:
  - `Papers.arxiv_1204_6373.quadraticHomNovikov_higherTwist_succ_of_odd` (the literal form $B_{\alpha^{n+1}}$ for all odd $n$).
  - `Papers.arxiv_1204_6373.quadraticHomNovikov_higherTwist_two_mul_pow` (the amended form $B_{\alpha^{2n}}$ for all $n \in \mathbb{N}$).

---

### 4. Multiplicativity of $\alpha$ in Theorem 5.3 (`\label{theorem2}`, `main.tex:1010-1020`)

- **Source location (`arXiv:1204.6373v1`)**: Definition 2.4 (`main.tex:293-298`), Definition 2.8 (`\label{Hom-NP}`, `main.tex:346-359`), and Theorem 5.3 (`\label{theorem2}`, `main.tex:1010-1020`).
- **Note**: Parallel to Theorem 3.6, Definition 2.8 defines a Hom-Novikov-Poisson algebra $(\mathcal{A}, \cdot, \star, \alpha)$ with $\alpha$ required to be an algebra homomorphism preserving both $\cdot$ and $\star$, while Theorem 5.3 assumes only that $(\mathcal{A}, \cdot, \alpha)$ is a commutative Hom-associative algebra (Definition 2.4, where $\alpha$ is linear) and $\partial$ is a derivation commuting with $\alpha$. The proof in `main.tex:1021-1050` verifies all structural Hom-Novikov-Poisson identities for $x \star y = x \cdot \partial(y)$, but $\alpha$ need not preserve $\cdot$ or $\star$: on $\mathcal{A} = \mathbb{C}[t]$ with usual polynomial multiplication, $\alpha = 2\,\mathrm{id}$, and $\partial = \frac{d}{dt}$, every hypothesis of Theorem 5.3 holds while $\alpha(1 \cdot t) = 2t \neq 4t = \alpha(1) \cdot \alpha(t)$ and $\alpha(1 \star t) = 2 \neq 4 = \alpha(1) \star \alpha(t)$.
- **Counterexample (`Papers/arxiv_1204_6373/HomNovikovPoisson.lean`)**: `Papers.arxiv_1204_6373.rightOpMul_complex_polynomial_two_smul_counterexample`.
- **Formalized statements (`Papers/arxiv_1204_6373/HomNovikovPoisson.lean`)**:
  - `Papers.arxiv_1204_6373.isHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation` (proving `HomAlgebra.IsHomNovikovPoisson` under the exact hypotheses of Theorem 5.3).
  - `Papers.arxiv_1204_6373.isMultiplicativeHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation` (proving `HomAlgebra.IsMultiplicativeHomNovikovPoisson` with the additional hypothesis `HomAlgebra.IsMultiplicative cdot α`).

## Source & Attribution

- **Title**: *Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras*
- **Authors**: Lamei Yuan and Hong You
- **Copyright**: Copyright © 2012 Lamei Yuan and Hong You (retained under the license below)
- **Source**: https://arxiv.org/abs/1204.6373 (`arXiv:1204.6373v1`, submitted 2012-04-28, `math.RA`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (`CC BY 3.0`) — https://creativecommons.org/licenses/by/3.0/ (full Legal Code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed and provided without warranties of any kind, as set forth in Sections 5–6 of the CC BY 3.0 Legal Code (https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 formalization in `Papers/arxiv_1204_6373.lean` and `Papers/arxiv_1204_6373/*.lean`, together with `README.md`, is an AI-generated adaptation that translates and formalizes the mathematical definitions, theorems, proofs, and examples of `arXiv:1204.6373v1` in Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every definition, proposition, theorem, corollary, and concrete example in `arXiv:1204.6373v1` (Sections 2–5) is formalized in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero imported `megatheorem` axioms, and zero conditional open-conjecture assumptions.

- **General algebraic theory**: Although the paper fixes a base field $\mathbb{F}$ of characteristic zero, the structural theorems in Sections 2–5 are formalized coordinate-free over an arbitrary commutative ring $R$ without finite-dimensionality restrictions (with characteristic-zero Lie recovery explicitly bridged over `[Field F] [CharZero F]`).
- **Concrete complex models and intended-domain witnesses**:
  - Example 3.8 is formalized on the Grassmann dual-number superalgebras `DualNumber (LaurentPolynomial ℂ)` ($\mathbb{C}[t, t^{-1}] \oplus \theta \mathbb{C}[t, t^{-1}]$), `DualNumber (Polynomial ℂ)` ($\mathbb{C}[t] \oplus \theta \mathbb{C}[t]$), and `DualNumber (RatFunc ℂ)` ($\mathbb{C}(t) \oplus \theta \mathbb{C}(t)$).
  - Section 4's quadratic Hom-Novikov theory is instantiated on a 12-dimensional complex noncommutative regular involutive algebra `HomAlgebra.Q6 ℂ × HomAlgebra.Q6 ℂ` with non-identity twisting automorphism and nonzero derived subalgebra $[\mathrm{HLie}(\mathcal{A}), \mathrm{HLie}(\mathcal{A})] \neq 0$.
  - Example 5.6 is formalized for any additive subgroup $\Delta \le \mathbb{C}$, shift $q \in \Delta$, and additive homomorphism $f : \Delta \to^+ \mathbb{C}$ on the finitely supported group space $\Delta \to_0 \mathbb{C}$ twisted by `Complex.exp`, and instantiated on $\mathbb{Z} \subseteq \mathbb{C}$.
- **Formalization notes**: Four minor statement discrepancies in `arXiv:1204.6373v1` (concerning endomorphism multiplicativity in Theorems 3.6 and 5.3, negative-exponent Laurent shifts for $c \neq 0$ in Example 3.8, and even exponents in Corollary 4.7) are documented in `## Formalization Notes` alongside both structural/amended theorems and compiling counterexamples over $\mathbb{C}$.

## Module Mapping

| Paper Section (`arXiv:1204.6373v1`) | Paper Module | Reusable Infrastructure |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_1204_6373.lean` | `PaperLib/Algebra/HomAlgebra/HomNovikov.lean` |
| §2 Preliminaries (Defs 2.1–2.7, Props 2.5 & 2.7) & §3 Hom-Novikov Algebras (Prop 3.1, Cor 3.2, Def 3.3, Props 3.4–3.5, Thm 3.6, Cor 3.7, Ex 3.8) | `Papers/arxiv_1204_6373/HomNovikov.lean` | `PaperLib/Algebra/NonAssoc/NovikovPoisson.lean`, `PaperLib/Algebra/HomAlgebra/Basic.lean`, `PaperLib/Algebra/HomAlgebra/HomNovikov.lean` |
| §4 Quadratic Hom-Novikov Algebras (Defs 4.1–4.2, Prop 4.3, Cor 4.4, Props 4.5–4.6, Cor 4.7, Prop 4.8) | `Papers/arxiv_1204_6373/QuadraticHomNovikov.lean` | `PaperLib/Algebra/HomAlgebra/QuadraticHomNovikov.lean` |
| §2 Def 2.8 & §5 Hom-Novikov-Poisson Algebras (Prop 5.1, Thm 5.2, Thm 5.3, Prop 5.4, Exs 5.5–5.6) | `Papers/arxiv_1204_6373/HomNovikovPoisson.lean` | `PaperLib/Algebra/HomAlgebra/HomNovikovPoisson.lean` |

## Highlights of Main Declarations

- **Hom-Novikov & Sub-Adjacent Hom-Lie Theory (`Papers.arxiv_1204_6373` in `HomNovikov.lean`)**:
  - `commBilin_cyclic_identities_of_isMultiplicativeHomNovikov` and `subAdjacentHomLie_of_isMultiplicativeHomNovikov` (Proposition 3.1, Corollary 3.2).
  - `isLeftNovikovBilin_twistBilin_of_involutive`, `untwistedLieAlgebraOfRegular`, and `untwistedLieAlgebraOfInvolutive` (Propositions 3.4–3.5).
  - `isHomNovikov_rightOpMul_of_commHomAssoc`, `isMultiplicativeHomNovikov_rightOpMul_of_commHomAssoc`, and `isLeftNovikovBilin_rightOpMul_of_commAssoc` (Theorem 3.6, Corollary 3.7).
  - `isLeftNovikovBilin_laurentStar1`, `isMultiplicativeHomNovikov_polyStar2`, and `isMultiplicativeHomNovikov_ratStar2` (Example 3.8).
- **Quadratic Hom-Novikov Algebras (`Papers.arxiv_1204_6373` in `QuadraticHomNovikov.lean`)**:
  - `subAdjacentQuadraticHomLie_of_quadraticHomNovikov` and `quadraticHomLie_twist_subAdjacent_of_quadraticNovikov` (Proposition 4.3, Corollary 4.4).
  - `isQuadraticNovikovBilin_twistBilin_of_involutive` and `quadraticHomNovikov_twist_sq` (Propositions 4.5–4.6).
  - `quadraticHomNovikov_higherTwist_two_mul_pow` and `quadraticHomNovikov_higherTwist_succ_of_odd` (Corollary 4.7).
  - `derived_subAdjacentHomLie_le_novikovCenter` and `isStepNilpotentHomLie_two_subAdjacentHomLie` (Proposition 4.8).
- **Hom-Novikov-Poisson Algebras (`Papers.arxiv_1204_6373` in `HomNovikovPoisson.lean`)**:
  - `yauTwist_isMultiplicativeHomNovikovPoisson_of_novikovPoisson` (Proposition 5.1).
  - `tensor_yauTwist_isMultiplicativeHomNovikovPoisson` and `tensor_isMultiplicativeHomNovikovPoisson` (Theorem 5.2 and general Hom-Novikov-Poisson tensor products).
  - `isHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation` and `isMultiplicativeHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation` (Theorem 5.3).
  - `xuDerivation_isBilinDerivation` and `unitalNovikovPoisson_doubleTwist_isMultiplicativeHomNovikovPoisson` (Proposition 5.4, Example 5.5).
  - `isMultiplicativeHomNovikovPoisson_complexShifted`, `complexShiftedStar_basis`, `commBilin_complexShiftedStar_ne_zero`, and `intComplexShifted_witness` (Example 5.6).
