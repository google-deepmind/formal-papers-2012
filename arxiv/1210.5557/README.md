# Applications of Fixed Point Theorems in the Theory of Invariant Subspaces (`arXiv:1210.5557`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafa Espínola and Miguel Lacruz, *Applications of fixed point theorems in the theory of invariant subspaces* (`arXiv:1210.5557v1`).

## Formalization Notes

Statement and proof discrepancies identified while formalizing `espinola_lacruz.tex` (`arXiv:1210.5557v1`) in Lean 4.

### 1. Net-Limit Characterization of Upper Semicontinuity (Section 3, Line 259)

- **Source location**: `espinola_lacruz.tex`, Section 3, line 259.
- **Source claim**: On an arbitrary topological space $\Omega$, a set-valued map $\Phi \colon \Omega \to \mathcal{P}(\Omega)$ is upper semicontinuous if and only if for every $x \in \Omega$, every convergent net $(x_\alpha)$ with $x_\alpha \to x$, and every net $(y_\alpha)$ with $y_\alpha \in \Phi(x_\alpha)$ and $y_\alpha \to y \in \Omega$, one has $y \in \Phi(x)$.
- **Note**: Neither direction holds without further hypotheses:
  1. Without compactness of $\Omega$, closedness under net limits does not imply upper semicontinuity. On $\Omega = \mathbb{R}$, the map $\Phi(0) = \{0\}$, $\Phi(x) = \{x^{-1}\}$ ($x \ne 0$) has closed singleton values and satisfies the net-limit closure property everywhere, yet fails upper semicontinuity at $0$ for the open neighborhood $U = (-1, 1)$ (formalized in `Papers.arxiv_1210_5557.not_isUpperSemicontinuous_of_netLimits_real`).
  2. Without closedness of the values $\Phi(x)$, upper semicontinuity on a compact Hausdorff space does not imply closedness under net limits. On $\Omega = [0, 1]$, the constant map $\Phi(x) = (0, 1]$ is trivially upper semicontinuous, yet $x_n = y_n = 1/(n + 2) \to 0$ has $y_n \in \Phi(x_n)$ while $0 \notin \Phi(0)$ (formalized in `Papers.arxiv_1210_5557.not_netLimits_of_isUpperSemicontinuous_Icc`).
- **Formalization**: When $\Omega$ is compact Hausdorff, upper semicontinuity together with closedness of every value $\Phi(x)$ is equivalent to closedness under net limits (`Papers.arxiv_1210_5557.isUpperSemicontinuous_iff_netLimits`), which suffices for the application to the Ky Fan fixed-point theorem (`Papers.arxiv_1210_5557.kyFan_fixedPoint`).

### 2. Proof Step of Corollary 3.4 on Non-Reflexive Banach Spaces (Section 3, Lines 314–319)

- **Source location**: `espinola_lacruz.tex`, Section 3, Corollary 3.4, lines 314–319.
- **Source claim**: Given $T \in \mathcal{B}(E)$ such that $\{T\}'$ is strongly compact and $\{T^*\}'$ is localizing, the proof of Corollary 3.4 (line 319) argues that if $T^*$ has no nontrivial hyperinvariant subspace then $\{T^*\}'$ is transitive, "so that Theorem 3.3 applies".
- **Note**: Applying Theorem 3.3 requires a strongly compact subalgebra $\mathcal{R} \subseteq \mathcal{B}(E)$ with $T \in \mathcal{R}'$ whose adjoint algebra $\mathcal{R}^* = \{R^* : R \in \mathcal{R}\} \subseteq \mathcal{B}(E^*)$ is transitive, localizing, and weak-$*$ operator closed. Taking $\mathcal{R} = \{T\}'$, the proof step implicitly identifies $(\{T\}')^*$ with $\{T^*\}'$ and treats weak-$*$ operator closedness of $\mathcal{R}^*$ as automatic. On a general non-reflexive Banach space, $(\{T\}')^* \subseteq \{T^*\}'$ can be strict even when $\{T\}'$ is strongly compact and $\{T^*\}'$ is localizing: on $E = \ell^1(\mathbb{N}; \mathbb{C})$, the compact diagonal operator $T e_0 = 0$, $T e_{n+1} = 2^{-n} e_{n+1}$ has strongly compact $\{T\}'$ and localizing $\{T^*\}'$, yet $(\{T\}')^* \subsetneq \{T^*\}'$ strictly (formalized in `Papers.arxiv_1210_5557.cor_sclocal_adjoint_inclusion_strict_lp1`, constructing a rank-one operator in $\{T^*\}'$ vanishing on $\overline{\mathrm{span}\{e_k^*\}}$ via a Hahn–Banach functional separating the constant sequence $1$ from $c_0$).
- **Repairs**:
  1. **Reflexive Banach spaces (`Papers.arxiv_1210_5557.corollary_sclocal_reflexive`)**: When $E$ is reflexive, $(\{T\}')^* = \{T^*\}'$ (`Papers.arxiv_1210_5557.adjointAlgebra_commutant_eq_of_reflexive`) and $\{T^*\}'$ is weak-$*$ operator closed (`Subalgebra.isWStarOTClosed_centralizer_precomp`), restoring the stated reduction to Theorem 3.3. (The concluding remark at line 322 for compact operators with dense range holds unconditionally on any infinite-dimensional complex Banach space `E` without reflexivity; see `Papers.arxiv_1210_5557.remark_compact_denseRange_hypotheses`.)
  2. **General Banach spaces (`Papers.arxiv_1210_5557.corollary_sclocal_adjoint`)**: Without reflexivity, replacing the hypotheses on $\{T^*\}'$ by localizingness and weak-$*$ operator closedness of $(\{T\}')^*$ directly yields a nontrivial closed invariant subspace for $T^*$.

## Source & Attribution

- **Title**: *Applications of fixed point theorems in the theory of invariant subspaces*
- **Author(s)**: Rafa Espínola, Miguel Lacruz
- **Copyright**: Copyright © 2012 Rafa Espínola, Miguel Lacruz (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1210.5557v1 (`arXiv:1210.5557v1`); arXiv math.OA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All compiled definitions, propositions, theorems, corollaries, and proofs across Sections 1–5 of `espinola_lacruz.tex`, formalized inside `namespace Papers.arxiv_1210_5557` with zero `sorry`s and using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Open problem**: The Hilbert-space invariant subspace problem (`Papers.arxiv_1210_5557.InvariantSubspaceProblem`, bridged to `ContinuousLinearMap.HilbertSpaceISP`) is defined as an unassumed `Prop` predicate.
- **Routine hypotheses and generalizations**:
  - `proposition_key` (Proposition 2.1) records the routine nonemptiness hypothesis `C.Nonempty`.
  - `theorem_main` (Theorem 2.2) matches the literal text in `espinola_lacruz.tex`, which omits `x₁ ≠ 0` (so `theorem_main` is vacuously satisfiable by `R = 0`, `x₁ = 0`); `theorem_main_nonzero` proves the intended nontrivial conclusion (`x₁ ≠ 0`) used to deduce `corollary_lomonosov` (Corollary 2.3), and `theorem_main` is derived from it.
  - `kyFan_fixedPoint` (Theorem 3.1) makes the standard implicit hypotheses `C.Nonempty` and `[T2Space E]` explicit.
  - `proposition_translocal` (Proposition 3.2) omits the unused condition `0 ∉ B` (`r₀ < ‖x₀‖`) when `0 < r₀` and the localizing sequence condition holds on `B`; `proposition_translocal_of_isLocalizing` provides the version taking `IsLocalizing ℛ`.
  - `theorem_multi` (Theorem 3.3) adds the Section 1 standing assumption `¬ FiniteDimensional ℂ E` for the existence of a proper nonzero invariant subspace.
  - `theorem_burnside` (Theorem 4.1) and `theorem_burnside_nonUnital` omit the unused `[SeparableSpace H]` assumption, strictly generalizing the paper statement to arbitrary infinite-dimensional complex Hilbert spaces.
  - Section 5 theorems (Theorems 5.1–5.3) make explicit the standing `J`-selfadjointness of the Hamiltonian operator `T` (`line 385`) and `[Nontrivial H₁] [Nontrivial H₂]` where spectral separation distances or `‖R⁻¹‖` bounds require nonempty spectra and nonzero `R⁻¹`.
- **Formalization notes**: Two discrepancies in Section 3 (net-limit equivalence for upper semicontinuity without compactness/closed values, and the proof step of Corollary 3.4 identifying `({T}')*` with `{T*}'` without reflexivity) are documented with compiling counterexamples and repairs in `## Formalization Notes`.

## Module Map

| File | Section & Main Declarations |
|:--- |:--- |
| [Papers/arxiv_1210_5557.lean](Papers/arxiv_1210_5557/) | Public root module re-exporting Sections 1–5 |
| [Section1_Introduction.lean](Papers/arxiv_1210_5557/Section1_Introduction.lean) | `IsInvariantSubspace`, `IsSubalgebraInvariant`, `IsTransitiveAlgebra`, `isTransitiveAlgebra_iff_dense_orbit`, `commutant`, `IsHyperinvariantSubspace`, `InvariantSubspaceProblem`, `section1_lp2_witness` |
| [Section2_CompactAlgebras.lean](Papers/arxiv_1210_5557/Section2_CompactAlgebras.lean) | `mazur_isCompact_closure_convexHull`, `proposition_key`, `theorem_main_nonzero`, `theorem_main`, `corollary_lomonosov`, `section2_compact_witness` |
| [Section3_LocalizingAlgebras.lean](Papers/arxiv_1210_5557/Section3_LocalizingAlgebras.lean) | `IsUpperSemicontinuous`, `isUpperSemicontinuous_iff_netLimits`, `not_isUpperSemicontinuous_of_netLimits_real`, `not_netLimits_of_isUpperSemicontinuous_Icc`, `kyFan_fixedPoint`, `IsStronglyCompact`, `IsEssentiallyNormal`, `IsLocalizing`, `adjointAlgebra`, `IsWStarOTClosed`, `proposition_translocal`, `theorem_multi`, `cor_sclocal_adjoint_inclusion_strict_lp1`, `corollary_sclocal_adjoint`, `corollary_sclocal_reflexive`, `remark_compact_denseRange_hypotheses`, `section3_lp2_witness` |
| [Section4_Burnside.lean](Papers/arxiv_1210_5557/Section4_Burnside.lean) | `essentialNorm_eq_dist_compact`, `theorem_burnside`, `theorem_burnside_nonUnital`, `section4_burnside_witness` |
| [Section5_KreinRiccati.lean](Papers/arxiv_1210_5557/Section5_KreinRiccati.lean) | `fundamentalSymmetry`, `kreinInner`, `IsKreinNonnegVector`, `IsKreinNonnegSubspace`, `IsKreinMaxNonneg`, `kreinGraph`, `IsJSelfAdjoint`, `kreinRiccati`, `kreinRiccati_bijection`, `theorem_riccati_paper_proof`, `theorem_riccati`, `theorem_riccati_subspace`, `theorem_inverse`, `theorem_inverse_sep`, `theorem_universal_one_div_pi`, `theorem_universal`, `section5_krein_finTwo_witness` |

General paper-independent foundations added to `PaperLib/` and reused here live in `PaperLib.Analysis.InvariantSubspace.Localizing`, `PaperLib.Analysis.InvariantSubspace.ScottBrown`, `PaperLib.Analysis.InnerProductSpace.KreinGraph`, and `PaperLib.Analysis.Spectral.SylvesterNormBound`.
