# Formalization of *Schauder Bases and Operator Theory III: Schauder Spectrums*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yang Cao, Geng Tian, and Bingzhe Hou, *Schauder Bases and Operator Theory III: Schauder Spectrums* (`arXiv:1204.4232v1`).

## Formalization Notes

Source: Yang Cao, Geng Tian, Bingzhe Hou, *Schauder Bases and Operator Theory III: Schauder Spectrums*, [`arXiv:1204.4232v1`](https://arxiv.org/abs/1204.4232) (`main.tex`).

Every item below documents a discrepancy between a literal compiled statement in `main.tex` and the mathematically valid statement established in the formalization. All counterexamples and amended theorems are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical separable infinite-dimensional complex Hilbert space `l2Seq := lp (fun _ : ℕ ↦ ℂ) 2`.

---

### 1. Theorem 2.3 (`main.tex:167-169`)

- **Literal statement (`main.tex:168`)**:
  > `$\lambda \notin \sigma_{S}(T)$ if and only if $T$ is both injective and having a dense range in $\mathcal{H}$.`
- **Note**: The right-hand side omits the spectral shift `\lambda I - T` and refers to `T` instead of `\lambda I - T`. By Definition 2.2 (`main.tex:160-164`), `\lambda \notin \sigma_S(T)` means `\lambda I - T` is a Schauder operator, which by Theorem 2.1 (`main.tex:156-158`) is equivalent to `\lambda I - T` (not `T`) being injective with dense range.
- **Counterexample (`Papers.arxiv_1204_4232.basicPros_literal_counterexample`)**: Taking `T = 1` on `l2Seq` and `μ = 1`, `T` is injective and has dense range, whereas `1 • 1 - T = 0` is not a Schauder operator (`1 ∈ schauderSpectrum 1`).
- **Amended theorems (`Papers/arxiv_1204_4232/SchauderSpectrum.lean`)**:
  - `Papers.arxiv_1204_4232.not_mem_schauderSpectrum_iff_injective_and_denseRange`
  - `Papers.arxiv_1204_4232.mem_schauderResolventSet_iff_injective_and_denseRange`

---

### 2. Proposition 2.4 (`main.tex:172-174`)

- **Literal statement (`main.tex:173`)**:
  > `For a self-adjoint operator $A$, we have $\sigma_{S}(A)=\sigma(A)/\sigma_{p}(A)$.`
- **Note**: Using the characterization of Theorem 2.3 for `\lambda I - A` together with `(\lambda I - A)^* = \overline{\lambda} I - A`, a self-adjoint operator satisfies `DenseRange (\lambda I - A) ↔ \lambda \notin \sigma_p(A)` and `Function.Injective (\lambda I - A) ↔ \lambda \notin \sigma_p(A)`. Hence `\sigma_S(A) = \sigma_p(A)`, rather than `\sigma(A) \setminus \sigma_p(A)` (which agrees with Example 2.5 at `main.tex:176-179`, Example 2.6 at `main.tex:181-185`, and Theorem 2.9 at `main.tex:205-207`).
- **Counterexample (`Papers.arxiv_1204_4232.selfAdjoint_schauderSpectrum_sdiff_counterexample`)**: Taking `A = 1` on `l2Seq`, `A` is self-adjoint with `1 ∈ schauderSpectrum A` and `1 ∈ A.pointSpectrum ℂ`, so `schauderSpectrum A ≠ spectrum ℂ A \ A.pointSpectrum ℂ`.
- **Amended theorem (`Papers/arxiv_1204_4232/SchauderSpectrum.lean`)**:
  - `Papers.arxiv_1204_4232.schauderSpectrum_eq_pointSpectrum_of_isSelfAdjoint`

---

### 3. Corollary 3.21 (`main.tex:722-724`)

- **Literal statement (`main.tex:722-724`)**:
  > `If $T$ is a compact Schauder operator, then there is a unitary operator $U$ such that $\sigma_{S}(UT)=\{0\}$.`
- **Note**: If `T` is a Schauder operator and `U` is any unitary operator, then `U ∘L T` is again a Schauder operator (`IsSchauderOperator.comp_of_isUnit`), so `-(U ∘L T)` is a Schauder operator and `0 ∉ schauderSpectrum (U ∘L T)`. Thus `schauderSpectrum (U ∘L T) = {0}` never holds for a compact Schauder operator. Instead, applying Lemma 3.18 (`main.tex:567-575`) to `|T|` in the polar decomposition `T = W |T|` gives a unitary operator `U` such that `spectrum ℂ (U ∘L T) = {0}` and `schauderSpectrum (U ∘L T) = ∅`.
- **Counterexample and non-vacuity (`Papers/arxiv_1204_4232/ErrataCounterexamples.lean`)**:
  - `Papers.arxiv_1204_4232.compactSchauder_schauderSpectrum_eq_singleton_zero_false`: proves `schauderSpectrum (U ∘L T) ≠ {0}` for every Schauder operator `T` (in particular any compact Schauder operator) and unitary `U`.
  - `Papers.arxiv_1204_4232.compactSchauder_erratum_witness_exists`: witnesses non-vacuity using the compact injective bilateral weighted shift `cibwsOp` from Example 2.10 (`main.tex:209-234`) on `l2Seq`.
- **Amended theorem (`Papers/arxiv_1204_4232/DiscreteGeneral.lean`)**:
  - `Papers.arxiv_1204_4232.compactSchauder_exists_unitary_spectrum_singleton_zero`

---

### 4. Theorem 3.24 (`main.tex:837-848`)

- **Literal statement (`main.tex:837-848`)**:
  > Theorem 3.24 assumes `A` is self-adjoint with eigenvectors spanning `\mathcal{H}`, an accumulation point `t_0 ≠ 0` of `\sigma(A)`, and dense range `R(A)`, and concludes there exist unitary spreads `U, U_\sigma` and invertible `X` such that `X U A X^{-1} = \bigoplus_{k=1}^\infty t_0 U_\sigma`.
- **Note**: Because `t_0 • V` is invertible whenever `t_0 ≠ 0` and `V` is unitary, similarity of `U ∘L A` to `t_0 • V` forces `A` itself to be invertible (`0 ∉ σ(A)`). Dense range (`0 ∉ σ_p(A)`) alone permits `0` to be an accumulation point of eigenvalues alongside `t_0 ≠ 0`, in which case `A` is not invertible and no such similarity can exist.
- **Counterexample (`Papers.arxiv_1204_4232.similarity_without_isUnit_counterexample`)**: On `l2Seq`, the self-adjoint diagonal operator `A = diag(w_n)` with `w(2k) = 1 / (k + 1)` and `w(2k + 1) = 1 + 1 / (k + 1)` has eigenvectors spanning `l2Seq`, accumulation point `t_0 = 1 ≠ 0` of `spectrum ℂ A`, and dense range, yet `¬ IsUnit A` and `X ∘L (U ∘L A) ≠ (t_0 • V) ∘L X` for all unitary `U, V`, invertible `X`, and `t_0 ≠ 0`.
- **Amended theorem (`Papers/arxiv_1204_4232/DiscreteGeneral.lean`)**:
  - `Papers.arxiv_1204_4232.exists_unitarySpread_similarity_of_accPt_ne_zero` (with the explicit invertibility hypothesis `hA_unit : IsUnit A`).

---

### Formalization Note on Claim 3.5 (`main.tex:322-326`)

In Section 3.1 (`main.tex:322-326`), Claim 3.5 inside the proof of Theorem 3.4 refers to a self-adjoint operator `A` without repeating `0 ∉ σ_p(A)` in the local block, as `A = |T|` comes from the polar decomposition of a Schauder operator `T` (`main.tex:126-131`) and the immediately following line (`main.tex:327`) applies Theorem 3.3 (`main.tex:308-312`, which assumes `0 ∉ σ_p(A)`). Accordingly, `Papers.arxiv_1204_4232.mainTheorem_selfAdjoint_claim` makes `(0 : ℂ) ∉ A.pointSpectrum ℂ` explicit.

## Source & Attribution

- **Title**: *Schauder Bases and Operator Theory III: Schauder Spectrums*
- **Author(s)**: Yang Cao, Geng Tian, Bingzhe Hou
- **Copyright**: Copyright © 2012 Yang Cao, Geng Tian, Bingzhe Hou (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1204.4232 (`arXiv:1204.4232v1`); arXiv math.FA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, corollaries, examples, and counterexamples are proved in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SchauderBasis`, `UnconditionalSchauderBasis`, `HilbertBasis`, `lp`, `ContinuousLinearMap`, `realSpectralPVM`, `spectralPVM`, `borelCalculus`, `polarFactor`, `modulus`, and `IsCompactOperator`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Four literal statement discrepancies in the source preprint are shown not to hold as stated via counterexample on `l2Seq := lp (fun _ : ℕ ↦ ℂ) 2` and formalized in amended form; see [Formalization Notes](#formalization-notes). Open questions posed by the authors (Question 3.8 at `main.tex:364-366` and Question 3.10 at `main.tex:376-380`) are not claims to be proved and are omitted; Question 3.2 at `main.tex:300-303` is answered affirmatively by Theorem 3.3 and Theorem 3.4.

## Module Map

- [`Basic.lean`](Papers/arxiv_1204_4232/Basic.lean): Schauder operators (`IsSchauderOperator`), `schauderSpectrum` (`σ_S`), `schauderResolventSet` (`ρ_S`), `glOrbit`, `unitaryOrbit`, `IsEquivalentSchauderOp`, unitary polar decomposition of injective dense-range operators (`unitaryOrbit_eq_unitaryOrbit_modulus`), Gowers–Maurey spreads (`spreadCLM`), permutation unitaries (`permOp`), `IsUnitarySpread`, and `IsFiniteUnitarySpread`.
- [`SpectralHelpers.lean`](Papers/arxiv_1204_4232/SpectralHelpers.lean): Point-spectrum characterizations of injectivity and dense range, spectral PVM norm bounds, infinite-dimensionality of continuous spectral bands, Theorem 2.1 (`isSchauderOperator_iff_injective_and_denseRange`), and the empty Schauder spectrum criterion (`schauderSpectrum_eq_empty_of_pointSpectrum_empty`).
- [`SchauderSpectrum.lean`](Papers/arxiv_1204_4232/SchauderSpectrum.lean): Section 2 spectral theory — repaired Theorem 2.3, self-adjoint equality `σ_S(A) = σ_p(A)` (Proposition 2.4) and realness, Examples 2.5 and 2.6 (`schauderSpectrum_diagOp`, `schauderSpectrum_harmonicDiagOp`), `GL(H)` invariance of `0 ∈ σ_S(T)` (Proposition 2.7), Corollary 2.8, Theorem 2.9, compact injective bilateral weighted shift from Example 2.10 (`cibwsOp`, `spectrum_cibwsOp_eq_zero`, `schauderSpectrum_cibwsOp_eq_empty`), and the six-case compact operator classification (Theorem 2.11).
- [`UnitarySpreads.lean`](Papers/arxiv_1204_4232/UnitarySpreads.lean): Section 3.1 and Section 3.2 — unitary basis-constant invariance (`unitaryCompSchauderBasis`, `norm_unitaryCompSchauderBasis_proj_eq`), empty Schauder spectrum when no nontrivial closed invariant subspace exists (Remark 3.6), path-connectedness of `GL(H)` (`isPathConnected_units_clm`) and `glOrbit` (`isPathConnected_glOrbit`, Theorem 3.9), backward unilateral shift (Example 3.12, `backwardShift_eq_spreadCLM`), and bilateral shift spread representation (Example 3.13, `bilateralShiftOp_eq_add_spreadCLM`, `isFiniteUnitarySpread_bilateralShiftOp`, empty point spectra).
- [`OrthogonalBlockSpreads.lean`](Papers/arxiv_1204_4232/OrthogonalBlockSpreads.lean): Lemma 3.15 (`isUnitarySpread_permOp`) via a greedy strictly monotone partition of `ℕ`, and orthogonal direct-sum block gluing (`exists_permOp_of_orthogonal_blocks`, `isUnitarySpread_of_orthogonal_blocks`).
- [`BasisEquivalence.lean`](Papers/arxiv_1204_4232/BasisEquivalence.lean): Sequence spaces (`schauderSequenceSpace`), basis equivalence (`IsEquivalentSchauderBasis`), Arsove's theorem (`isEquivalentSchauderBasis_iff_exists_continuousLinearEquiv`), operator equivalence (`equivalence_isEquivalentSchauderOp`, `isEquivalentSchauderOp_iff_same_basis_equiv`), Proposition 3.1 unconditional projection-norm invariance (`unitaryCompUnconditionalSchauderBasis`), and injectivity, dense range, and Schauder property of `cibwsOp` (`isSchauderOperator_cibwsOp`, Example 2.10).
- [`ErrataCounterexamples.lean`](Papers/arxiv_1204_4232/ErrataCounterexamples.lean): Explicit counterexamples on `l2Seq` for all four statement discrepancies in [Formalization Notes](#formalization-notes).
- [`ZChainRecurrence.lean`](Papers/arxiv_1204_4232/ZChainRecurrence.lean): Two-sided `ℤ`-chain recurrence exclusion of eigenvalues for shifted diagonal blocks.
- [`DiscreteUniqueAcc.lean`](Papers/arxiv_1204_4232/DiscreteUniqueAcc.lean): Eigenspace splitting helpers, Lemma 3.16, Corollary 3.17, and Lemma 3.18 (`exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero`).
- [`DiscreteGeneral.lean`](Papers/arxiv_1204_4232/DiscreteGeneral.lean): Lemma 3.19 (`exists_unitarySpread_empty_pointSpectrum_of_finite_spectrum`), Claim 3.20, repaired Corollary 3.21 (`compactSchauder_exists_unitary_spectrum_singleton_zero`), Lemma 3.22 (`exists_unitarySpread_empty_pointSpectrum_of_accPt`), Claim 3.23, repaired Theorem 3.24 (`exists_unitarySpread_similarity_of_accPt_ne_zero`), and Theorem 3.25 (`discreteCase_main_permOp`, `discreteCase_main`).
- [`BilateralBlocks.lean`](Papers/arxiv_1204_4232/BilateralBlocks.lean): Claim 3.27 uniform product estimates (`claim1_prod_bounds`) and bilateral block-shift eigenvalue exclusion (`exists_permOp_of_bilateral_blocks_empty_pointSpectrum`).
- [`SpectralBands.lean`](Papers/arxiv_1204_4232/SpectralBands.lean): Spectral PVM subspace restrictions (`specSub`, `restrictSA`), infinite-dimensional band splitting (`exists_split_infDim_Ioo`), and orthogonal block gluing (`glue_orthogonal_blocks_empty_pointSpectrum`).
- [`ContinuousOnePoint.lean`](Papers/arxiv_1204_4232/ContinuousOnePoint.lean): Lemma 3.26 (`continuousCase_onePointSpectrum`, `continuousCase_onePointSpectrum_neg`).
- [`ContinuousMain.lean`](Papers/arxiv_1204_4232/ContinuousMain.lean): Theorem 3.28 (`continuousCase_main_permOp`, `continuousCase_main`).
- [`MainTheorem.lean`](Papers/arxiv_1204_4232/MainTheorem.lean): Theorem 3.3 (`maintheorem3_permOp`, `maintheorem3`), Claim 3.5 and empty Schauder spectrum (`mainTheorem_selfAdjoint_claim`, `mainTheorem_selfAdjoint_schauderSpectrum_empty`), Theorem 1.1 and Theorem 3.4 (`mainTheorem_thirdPaper`, `mainTheorem_thirdPaper_unitarySpread_polar`), Remark 3.6 invariant-subspace observation for `O_u(1)` (`unitaryOrbit_one_has_nontrivial_closed_invariant_subspace`), and concrete non-vacuity witnesses (`mainTheorem_nonvacuity_witness`).

## Main Theorems & Source Map

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_1204_4232` | Notes |
|:--- |:--- |:--- |
| Theorem 1.1 & Theorem 3.4 (`134-136, 317-319`) | `mainTheorem_thirdPaper`, `mainTheorem_thirdPaper_unitarySpread_polar` | Proved via polar decomposition and `maintheorem3` |
| Theorem 2.1 (`156-158`) | `isSchauderOperator_iff_injective_and_denseRange` | `T` Schauder ↔ injective + dense range |
| Theorem 2.3 (`167-169`) | `not_mem_schauderSpectrum_iff_injective_and_denseRange` | Repaired (`λ • 1 - T`); counterexample in `## Formalization Notes` |
| Proposition 2.4 (`172-174`) | `schauderSpectrum_eq_pointSpectrum_of_isSelfAdjoint` | Repaired (`σ_S(A) = σ_p(A)`); counterexample in `## Formalization Notes` |
| Examples 2.5 & 2.6 (`176-185`) | `schauderSpectrum_eq_empty_of_isSelfAdjoint_pointSpectrum_empty`, `schauderSpectrum_diagOp`, `schauderSpectrum_harmonicDiagOp` | Continuous-band and diagonal `diag(1/(n+1))` examples |
| Proposition 2.7, Corollary 2.8, Theorem 2.9 (`189-207`) | `zero_mem_schauderSpectrum_iff_comp_of_isUnit`, `sdiff_zero_spectrum_subset_schauderSpectrum_of_isCompactOperator`, `zero_mem_schauderSpectrum_iff_of_isCompactOperator`, `zero_mem_schauderSpectrum_iff_of_isCompactOperator_isSelfAdjoint` | `GL(H)` invariance and compact `0 ∈ σ_S(K)` characterizations |
| Example 2.10 (`209-234`) | `cibwsOp`, `isCompactOperator_cibwsOp`, `spectrum_cibwsOp_eq_zero`, `schauderSpectrum_cibwsOp_eq_empty`, `isSchauderOperator_cibwsOp` | Compact injective bilateral weighted shift |
| Theorem 2.11 (`239-250`) | `compactSchauderSpectrumCase`, `compact_schauderSpectrum_cases_disjoint`, `compact_schauderSpectrum_classification` | Six mutually exclusive compact spectral cases |
| Proposition 3.1 (`276-282`) | `isEquivalentSchauderBasis_unitaryComp`, `norm_unitaryCompSchauderBasis_proj_eq`, `unitaryCompUnconditionalSchauderBasis`, `norm_unitaryCompUnconditionalSchauderBasis_proj_eq`, `nnnormProjBound_unitaryCompUnconditionalSchauderBasis` | Unitary invariance of basis and unconditional projection norms |
| Theorem 3.3 (`308-312, 1094-1115`) | `maintheorem3_permOp`, `maintheorem3` | Self-adjoint `0 ∉ σ_p(A)` point-spectrum elimination |
| Claim 3.5 & Remark 3.6 (`322-350`) | `mainTheorem_selfAdjoint_claim`, `schauderSpectrum_eq_empty_of_no_nontrivial_closed_invariant_subspace`, `unitaryOrbit_one_has_nontrivial_closed_invariant_subspace` | Self-adjoint claim (`0 ∉ σ_p(A)`) and invariant-subspace remarks |
| Theorem 3.9 (`367-372`) | `isPathConnected_units_clm`, `isPathConnected_glOrbit` | Path-connectedness of `GL(H)` and `O_{gl}(T)` in operator norm |
| Examples 3.12 & 3.13, Lemma 3.15 (`390-421`) | `spreadCLM`, `backwardShift_eq_spreadCLM`, `bilateralShiftOp_eq_add_spreadCLM`, `IsUnitarySpread`, `IsFiniteUnitarySpread`, `isUnitarySpread_permOp` | Spread examples and bijection unitary spreads |
| Lemma 3.16, Corollary 3.17, Lemma 3.18 (`443-575`) | `exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero_finrank_one`, `exists_unitarySpread_denseRange_sub_smul_of_unique_accPt_zero_finrank_one`, `exists_unitarySpread_empty_pointSpectrum_of_unique_accPt_zero` | Unique accumulation point `0` |
| Lemma 3.19, Claim 3.20, Corollary 3.21 (`672-724`) | `exists_unitarySpread_empty_pointSpectrum_of_finite_spectrum`, `finite_spectrum_block_empty_pointSpectrum`, `compactSchauder_exists_unitary_spectrum_singleton_zero` | Corollary 3.21 repaired (`σ(U T) = {0}`); counterexample in `## Formalization Notes` |
| Lemma 3.22, Claim 3.23, Theorem 3.24, Theorem 3.25 (`726-861`) | `claim_partial_prod_bounds_of_summable`, `exists_unitarySpread_empty_pointSpectrum_of_accPt`, `exists_unitarySpread_similarity_of_accPt_ne_zero`, `discreteCase_main_permOp`, `discreteCase_main` | Theorem 3.24 repaired (`IsUnit A`); counterexample in `## Formalization Notes` |
| Lemma 3.26, Claim 3.27, Theorem 3.28 (`869-1092`) | `claim1_prod_bounds`, `continuousCase_onePointSpectrum`, `continuousCase_main_permOp`, `continuousCase_main` | Continuous-spectrum case |

## Verification

```bash
lake build Papers.arxiv_1204_4232.MainTheorem
lake exe runLinter --no-build Papers.arxiv_1204_4232.MainTheorem
lake exe module-system Papers.arxiv_1204_4232
lake exe axioms --module Papers.arxiv_1204_4232.MainTheorem
```
