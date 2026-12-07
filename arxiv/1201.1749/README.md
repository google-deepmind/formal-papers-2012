# Formalization of "Operator Covariant Transform and Local Principle" (`arXiv:1201.1749v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir V. Kisil, *Operator Covariant Transform and Local Principle*
(`arXiv:1201.1749v1`, DOI `10.1088/1751-8113/45/24/244022`, J. Phys. A: Math. Theor. 45 (2012)
244022), constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
All definitions and results in Sections 2–4 are formalized faithfully, except that general
inverse covariant synthesis `ℳ` for non-multiplication singular integrals (Section 4,
`localisation-covariant.tex:728–733`) is refuted by counterexample on the 1D Hilbert transform
(`hilbertOp1DEuclid`; see Note 8 under `## Formalization Notes` below), while synthesis `ℳ` and
its Riemann-sum approximation hold for continuous multiplication fields `Φ(g) • 1`.

## Source & Attribution

- **Title**: *Operator Covariant Transform and Local Principle*
- **Author(s)**: Vladimir V. Kisil
- **Copyright**: Copyright © 2012 Vladimir V. Kisil (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1201.1749 (`arXiv:1201.1749v1`); DOI: https://doi.org/10.1088/1751-8113/45/24/244022; J. Phys. A: Math. Theor. 45 (2012) 244022
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) sections are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Namespace Hygiene

- **Namespace isolation**: Every declaration in `Papers/arxiv_1201_1749/` resides inside
  `namespace Papers.arxiv_1201_1749` (sub-namespaces `SimonenkoLocal`, `CovariantTransform`,
  and `HomogeneousLocalization`).
- **Scope**: Formalizes all compiled mathematical definitions, examples, lemmas, propositions,
  theorems, and corollaries in Sections 2–4 of `localisation-covariant.tex`
  (up to `\end{document}`, excluding commented-out text and Section 5 outlook prose). Eight
  statement discrepancies identified during formalization are documented under
  `## Formalization Notes` below with explicit counterexamples on canonical carriers and sharp
  repaired or scoped statements, including a refutation of general singular-integral synthesis `ℳ`
  (`localisation-covariant.tex:728–733`) via
  `Papers.arxiv_1201_1749.HomogeneousLocalization.not_tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid`
  (zero downstream omitted results — terminal display of Section 4 — and zero conditional wrappers).

## Formalization Notes

All references below are to the compiled LaTeX source
`localisation-covariant.tex` (`arXiv:1201.1749v1`, Vladimir V. Kisil,
*Operator Covariant Transform and Local Principle*, DOI `10.1088/1751-8113/45/24/244022`). Each
item documents a discrepancy between the literal printed statement and what holds mathematically,
paired with an explicit Lean 4 counterexample on canonical `Mathlib`/`TauCeti`/`PaperLib`
carriers and the corresponding sharp repaired or scoped theorem.

### 1. Missing `a⁻¹` weight in the `ax + b` Hardy-type pairing

- **Source location**: Section 2.3, Example 8, Eq. (7) (lines 290–308).
- **Note**: Example 8, Eq. (7) defines the Hardy-type pairing on the `ax + b` group as
  `⟨f₁, f₂⟩ = lim_{a → 0} ∫_{-∞}^∞ f₁(a, b) \bar{f}_2(a, b) db`. Under the left regular action
  `Λ(a₀, b₀) f(a, b) = f(a₀⁻¹ a, a₀⁻¹(b - b₀))`, substituting `u = a₀⁻¹(b - b₀)` multiplies the
  horizontal Lebesgue integral by `a₀`, so `⟨Λ(a₀, b₀) f₁, Λ(a₀, b₀) f₂⟩ = a₀ · ⟨f₁, f₂⟩` rather
  than `⟨f₁, f₂⟩`.
- **Counterexample (`Papers/arxiv_1201_1749/AxPlusBPairing.lean`)**:
  `axPlusBHardyPairing_leftRegularAction` establishes the exact scaling factor `(g.fst.val : ℂ)`,
  and `not_isLeftInvariantPairing_axPlusBHardyPairing` witnesses `1 ≠ 2` on `hardyCounterexampleFun`
  and `hardyCounterexampleElem = (2, 0)`.
- **Repaired theorem**: Multiplying the slice integral by `a⁻¹` defines
  `axPlusBWeightedHardyPairing`, which is non-degenerate (`axPlusBWeightedHardyPairing_sample_self`)
  and left-invariant on `weightedHardyDomain × weightedHardyDomain`
  (`isLeftInvariantPairing_axPlusBWeightedHardyPairing`).

### 2. Sign error in the `Lᵖ(G)` dilation exponent (`+k/p` vs `-k/p`)

- **Source location**: Section 3, Eq. (12) (line 417).
- **Note**: The printed representation formula `[ρ(t, g) f](g') = t^{k/p} f(τ_{t⁻¹}(g⁻¹ g'))`
  (where `k = Q` is the homogeneous dimension) scales the `Lᵖ` norm by `t^{2k/p}` instead of `1`,
  because `dμ(τ_t u) = t^k dμ(u)` gives `‖f(τ_{t⁻¹}(g⁻¹ ·))‖_{Lᵖ} = t^{k/p} ‖f‖_{Lᵖ}`.
- **Counterexample (`Papers/arxiv_1201_1749/HomogeneousSemidirectErrata.lean`)**:
  `not_isometry_plus_exp_Gbar_rep` verifies that for `t = 2`, `k = 1`, `p = 2` on `L²(ℝ)`, the
  printed formula `rawPlusExpOp` doubles the norm of `unitIntervalFun`.
- **Repaired theorem (`Papers/arxiv_1201_1749/HomogeneousSemidirectDefs.lean`)**: Using `-k/p`
  defines `semidirectLpRep`, an isometric representation (`LinearIsometryEquiv`,
  `semidirectLpRepHom`) of `HomogeneousSemidirect G` on `Lp E p (haarMeasure G)`.

### 3. Inverted double operator representation order and presymbol bridge

- **Source location**: Section 3, Eq. (13) (line 426), Eq. (14) (line 438), and lines 520–522.
- **Note**:
  1. Eq. (13) (line 426) writes `ρ_d(t, g; t', g') A = ρ(t⁻¹, τ_{t⁻¹}(g⁻¹)) A ρ(t', g') = ρ(h⁻¹) A ρ(h')`,
     which is a right/anti-homomorphism under the left group law on `Ḡ × Ḡ` and maps `P_e` under
     `(h, h)` to `P_{h⁻¹ • F_e}` rather than `P_{h • F_e}` in Eq. (14) (line 438).
  2. Lines 520–522 write `Ŝ_A((t, g)⁻¹; (t', g')⁻¹) = ρ_d(t, g; t', g') S̃_A(t, g; t', g')`,
     which mismatches dilation/shift inversions on projectors.
- **Counterexamples (`Papers/arxiv_1201_1749/HomogeneousSemidirectErrata.lean`)**:
  `kisilRawDoubleOp_counterexample_proj`, `kisilRawDoubleOp_counterexample_mul_order`, and
  `not_kisil_presymbol_alt_relation`.
- **Repaired theorems (`HomogeneousSemidirectDefs.lean`, `HomogeneousSemidirect.lean`)**:
  Using `doubleOpRep h₁ h₂ A = ρ(h₁) ∘L A ∘L ρ(h₂⁻¹)` restores left action (`doubleOpRep_mul`),
  yields `doubleOpRep h h P_{F_e} = P_{h • F_e}` (`doubleOpRep_diag_indicatorProjLp`), and gives
  `Ŝ_A(h₁, h₂) = doubleOpRep h₁⁻¹ h₂⁻¹ (S̃_A(h₁, h₂))` (`simonenkoPresymbol_eq_doubleOpRep_alt`).

### 4. Compact remainder and covering-center locality in presymbol decomposition

- **Source location**: Section 3, Proposition 15, Eq. (17) (lines 534–547), proof (lines 585–586), Corollary 17 (lines 609–615), and Corollary 18 (lines 616–621).
- **Note**:
  1. Proposition 15, Eq. (17), Corollary 17, and Corollary 18 write exact operator equality
     in `B(Lᵖ(G))`, whereas disjoint blocks `P_{U_j} A P_{U_l}` of a local-type operator are only
     guaranteed to be compact, so all three conclusions hold modulo compact operators (in the Calkin
     algebra) or on compact subsets.
  2. Lines 544 and 585–586 assert that the covering centers `h_k` lie in `F_{(t₁, g₁)} ∪ F_{(t₂, g₂)}`,
     which can fail in Euclidean `ℝ²` (`F_e` the closed unit disk, `r = 2`).
- **Counterexamples (`Papers/arxiv_1201_1749/SymbolErrata.lean`)**:
  `not_presymbol_exact_sum_of_symbol`, `not_presymbol_determined_by_symbol`,
  `not_eq_of_forall_simonenkoSymbol_eq` (via nonzero rank-one compact `rankOneSeparatedOp`), and
  `euclidTwoBalls_coveringCenter_not_mem`.
- **Repaired theorems (`Papers/arxiv_1201_1749/SymbolLocalization.lean`)**:
  `simonenkoPresymbol_sub_finite_sum_isCompact`, `calkinMk_simonenkoPresymbol_eq_sum`,
  `calkinMk_simonenkoPresymbol_eq_of_calkinMk_symbol_eq`,
  `isCompactOperator_simonenkoPresymbol_sub_of_symbol_eq`,
  `locallyEquivAt_of_forall_simonenkoSymbol_eq`, and
  `isCompactOperator_sub_of_compactSupport_of_forall_simonenkoSymbol_eq`.

### 5. Implicit `[Nontrivial G]`, `p ≠ ∞`, and `F_e ∈ 𝓝 1` hypotheses in Section 4 uniqueness lemmas

- **Source location**: Section 4, Lemma 22 (lines 661–669) and Lemma 23 (lines 671–679).
- **Note**: Essential-norm rigidity `A ~^e B ⇒ A = B` and symbol uniqueness
  `S_A(t, e) = S_B(t, e) ⇒ A = B` for homogeneous (and homogeneous shift-invariant) operators
  require `[Nontrivial G]` (`0 < homDim G`), `p ≠ ∞`, and `F_e ∈ 𝓝 1`.
- **Counterexamples (`InvarianceAndUniqueness.lean`, `InvarianceSharpness.lean`)**:
  - `not_homogeneous_eq_of_simonenkoSymbol_eq_empty`: `F_e = ∅` on `L²(ℝ)` (`1 ≠ 0` have equal
    symbols `0`).
  - `not_homogeneous_eq_of_locallyEquivAtSymbol_trivial`: `G = Multiplicative (Fin 0 → ℝ)` with
    `F_e = Set.univ` (`1` and `0` are homogeneous, shift-invariant, and locally equivalent).
  - `not_homogeneous_eq_of_locallyEquivAt_top`: for `p = ∞` on `L^∞(ℝ)` with
    `F_e = euclidClosedUnitBall 1`, the ultrafilter logarithmic Cesàro rank-one operator
    `sharpnessOpLinf` is nonzero, compact, homogeneous, shift-invariant, locally equivalent to `0`
    everywhere, and has symbol `0` everywhere.
- **Repaired theorems (`InvarianceAndUniqueness.lean`)**: Under `[Nontrivial G]`,
  `[CompleteSpace E]`, `(hp : p ≠ ∞)`, and `(hF_nhds : F_e ∈ 𝓝 (1 : G))`,
  `homogeneous_eq_iff_simonenkoSymbol`, `homogeneous_shiftInvariant_eq_iff_simonenkoSymbol`,
  `homogeneous_eq_tfae_locallyEquivAt`, and `homogeneous_shiftInvariant_eq_tfae_locallyEquivAt`
  establish the full equivalences.

### 6. Unbounded disjoint closed sets in `IsLocalType` for the 1D Hilbert transform

- **Source location**: Section 2.1, Definition 1 (lines 170–173) and Section 4, Definition 24 (lines 684–686 and lines 698–703).
- **Note**: `IsLocalType` (Definition 1) requires `P_{F₁} A P_{F₂}` to be compact for *all* pairs of disjoint
  closed sets `F₁, F₂ ⊆ ℝ` (including unbounded half-lines), whereas the 1D Hilbert transform `H`
  on `L²(ℝ)` only has compact `P_{F₁} H P_{F₂}` for disjoint **compact** pairs (on half-lines
  `(-∞, -1]` and `[1, ∞)` it admits a non-compact dyadic sequence).
- **Counterexample & positive theorem (`Papers/arxiv_1201_1749/SingularIntegrals.lean`)**:
  `not_isLocalType_hilbertOp1D`, `not_isLocalType_hilbertOp1DEuclid`,
  `isCompactOperator_proj_comp_hilbertOp1D_comp_proj_of_isCompact`, and
  `isCompactGeneralizedSingularIntegral_hilbertOp1DEuclid`. Both literal
  `IsGeneralizedSingularIntegral` (Definition 24) and compact-pair `IsCompactGeneralizedSingularIntegral` are
  formalized.

### 7. Missing `t ^ (-Q)` weight and conjugation in Eq. (18), and missing normalization in synthesis `ℳ`

- **Source location**: Section 4, Eq. (18) (line 718) and lines 732–736.
- **Note**:
  1. Eq. (18) omits complex conjugation on `f₂` and the `t ^ (-Q)` weight
     (`Q = homDim G`); without `t ^ (-Q)`, left translation by `(t₀, g₀)` scales the pairing by
     `t₀ ^ Q`.
  2. Line 732 writes `ℳ A(t, g) = lim_{t → 0} ∫_G P_{(t, g)} A(t, g) P_{(t, g)} dμ(g)` without
     the compensating `t ^ (-Q) (μG F_e)⁻¹` factor, causing the constant field `A(t, g) = 1` to
     converge to `0` whenever `0 < Q`.
- **Counterexamples & repaired recovery (`InverseSynthesis.lean`, `InverseSynthesisRiemann.lean`)**:
  `not_isLeftInvariantPairing_hardyGroupPairing`, `tendsto_unweightedSynthesisSlice_const_one_zero`,
  `isLeftInvariantPairing_weightedHardyGroupPairing`, `normalizedSynthesisSlice_const_one`,
  `tendsto_normalizedSynthesisSlice_mulLp` (weak/matrix-element convergence for multiplication
  fields `Φ(g) • 1`), and `exists_normalizedRiemannSumSlice_sub_mulLp_lt` /
  `normalizedSynthesisSlice_riemann_sum`.

### 8. Failure of normalized synthesis `ℳ` on non-multiplication singular integrals (1D Hilbert transform)

- **Source location**: Section 4, `localisation-covariant.tex:728–733`,
  `arXiv:1201.1749v1` (`ℳ: A(t, g) ↦ lim_{t → 0} ∫_G P_{(t, g)} A(t, g) P_{(t, g)} dμ(g)`).
- **Note**: Even after supplying the `t ^ (-Q) (μG F_e)⁻¹` normalization, `ℳ` only reconstructs
  zero-order multiplication operators `Φ(g) • 1` in the weak topology and does **not** recover
  general homogeneous shift-invariant singular integrals `A(t, g) = A₀` from their compressed
  slices `P_{(t, g)} A₀ P_{(t, g)}`. For `A₀ = hilbertOp1DEuclid` on `ℝ` with `F_e = [-1, 1]` and
  disjoint `L²` indicators `f = 1_{[0, 1]}`, `ψ = 1_{[2, 3]}`, every compressed slice
  `⟨ψ, P_{[g-t, g+t]} H P_{[g-t, g+t]} f⟩` vanishes identically for `0 < t < 1/2`, so
  `normalizedSynthesisSlice` converges to `0` as `t → 0⁺`, whereas `⟨ψ, hilbertOp1DEuclid f⟩ > 0`.
- **Counterexample (`Papers/arxiv_1201_1749/InverseSynthesisErrata.lean`)**:
  `Papers.arxiv_1201_1749.HomogeneousLocalization.inner_fiducialAction_hilbertOp1DEuclid_eq_zero`,
  `Papers.arxiv_1201_1749.HomogeneousLocalization.normalizedSynthesisSlice_hilbertOp1DEuclid_eq_zero`,
  `Papers.arxiv_1201_1749.HomogeneousLocalization.tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid_zero`,
  `Papers.arxiv_1201_1749.HomogeneousLocalization.inner_hilbertOp1DEuclid_ne_zero`, and
  `Papers.arxiv_1201_1749.HomogeneousLocalization.not_tendsto_normalizedSynthesisSlice_hilbertOp1DEuclid`.

## Module Map

| Module | Source section | Mathematical contents |
| :--- | :--- | :--- |
| `LocalOperatorsDefs.lean` | §2.1 (Definitions 1–3, lines 145–201) | Indicator projections `indicatorProjLp`, `IsLocalType`, `LocallyEquivAt`, `IsEnvelope`, `envelopeApprox`. |
| `LocalOperators.lean` | §2.1 (lines 145–187) | Disjoint-sum `Lᵖ` estimates, inclusion-exclusion decompositions, permanence of `IsLocalType`. |
| `LocalOperatorsEnvelope.lean` | §2.1 (Definitions 2–3, Eq. (2), lines 175–201) | Composition of `LocallyEquivAt`, envelope reconstruction, essential-norm bounds on disjoint closed unions and Borel partitions, compact-domain `mulLp` envelope approximation, `L²(ℝ)` witnesses. |
| `CovariantTransform.lean` | §2.2–2.3 (Definition 4, Theorem 5, Corollary 6, Remark 7, Definition 9, Proposition 10, lines 203–337) | Left regular action `Λ`, covariant transform `W`, intertwining (Theorem 5), image invariance (Corollary 6), left-invariant pairings, Haar pairing, Bochner and weak inverse transforms (Proposition 10). |
| `AxPlusBGroup.lean` | §2.3, §3 (Example 8, Example 12) | `PosReal`, affine group `AxPlusB`, semidirect isomorphism, left Haar measure `(da db) / a²`. |
| `AxPlusBPairing.lean` | §2.3 (Example 8, Eqs. (6)–(7), lines 291–331) | Iterated `(da db) / a²` Haar pairing, unweighted Hardy scaling law and counterexample, `a⁻¹`-weighted repair on `weightedHardyDomain`, `AxPlusB` weak inverse witness. |
| `HomogeneousSemidirectDefs.lean` | §3 (Eqs. (12)–(14), lines 381–442) | Semidirect product `HomogeneousSemidirect G`, isometric `Lᵖ(G)` representation `semidirectLpRep`, double action `doubleOpRep`. |
| `HomogeneousSemidirect.lean` | §3 (Definitions 13–14, 16, Eqs. (15)–(16), lines 390–531, 600–608) | `AxPlusB` identification, `r`-self-covering, Euclidean `2`-self-covering sharpness, `fiducialProj`, `simonenkoPresymbol`, `altSimonenkoPresymbol`, `simonenkoSymbol`. |
| `HomogeneousSemidirectErrata.lean` | §3 (Eqs. (12)–(13), lines 417, 426, 520–522) | `L²(ℝ)` counterexamples for `+k/p` scaling, `kisilRawDoubleOp` order inversion, and the presymbol relation. |
| `KisilHeisenberg.lean` | §3 (Examples 11–12, Eq. (11)) | Kisil's `(s, x, y)` Heisenberg group `KisilHeisenberg n`, `SmoothHomogeneousGroup`, semidirect multiplication, Korányi `3`-self-covering. |
| `GradedNilpotentBCH.lean` | §3 (Eq. (9), Example 11, lines 341–389) | Graded nilpotent Lie algebra bridge, smooth `TauCeti.bchMul`/`bchInv` coordinates, `bchDilationMulEquiv`, bi-invariant Haar `SmoothHomogeneousGroup (GradedBCHGroup L)` with `Q = ∑ j dim V_j`, Heisenberg and `AbelianLie n` witnesses. |
| `SymbolEquivalence.lean` | §3 (Definition 19, lines 626–632) | `LocallyEquivAtSymbol`, equivalence relation laws, coincidence with `LocallyEquivAt`. |
| `SymbolLocalization.lean` | §3 (Proposition 15, Eq. (17), Corollaries 17–18, lines 532–625) | Repaired modulo-compact presymbol decomposition (Proposition 15, Eq. (17)), Calkin-algebra determination (Corollary 17), compact localization (Corollary 18). |
| `SymbolErrata.lean` | §3 (Proposition 15, Corollaries 17–18, lines 534–621) | Rank-one `L²(ℝ)` counterexamples for exact presymbol equality and planar `2`-ball covering-center counterexample. |
| `InvarianceAndUniqueness.lean` | §4 (Definition 20, Corollary 21, Lemmas 22–23, lines 645–679) | `IsHomogeneous`, `IsShiftInvariant`, symbol invariance/constancy (Corollary 21), essential-norm rigidity (`homogeneous_eq_of_locallyEquivAt`), Lemmas 22–23 (`homogeneous_eq_iff_simonenkoSymbol`, `homogeneous_shiftInvariant_eq_iff_simonenkoSymbol`), and `F_e = ∅` / trivial-`G` sharpness. |
| `InvarianceSharpness.lean` | §4 (Lemmas 22–23, lines 661–679) | `p = ∞` sharpness counterexample on `L^∞(ℝ)` via logarithmic Cesàro ultrafilter mean `logCesaroMean` and rank-one `sharpnessOpLinf`. |
| `HomogeneousConvolution.lean` | §4 (lines 681–684) | Shift-invariant right convolutions `rightHaarConvCLM` and `L¹`-kernel vanishing for homogeneous convolutions on nontrivial groups (`1 ≤ p ≤ ∞`). |
| `SingularIntegrals.lean` | §4 (Definition 24, lines 684–703) | 1D Hilbert transform `hilbertOp1D`, compact off-diagonal regularity vs non-compact half-line counterexample, canonical transport `hilbertOp1DEuclid` to `Multiplicative (Fin 1 → ℝ)`, `IsGeneralizedSingularIntegral` algebra, and `(scalarMulOp F).mulLp`. |
| `InverseSynthesis.lean` | §4 (Eq. (18), lines 705–733) | `hardyGroupPairing` scaling and `t ^ (-Q)` weighted repair, `fiducialAction`, normalized synthesis `normalizedSynthesisSlice` recovery on `1` and weak convergence on `(scalarMulOp Φ).mulLp`. |
| `InverseSynthesisRiemann.lean` | §4 (lines 734–736) | `envelopeApprox` matrix-element link, Haar-weighted `normalizedRiemannSumSlice`, continuity and cellwise discretization bounds, and joint Riemann-sum convergence to `normalizedSynthesisSlice` and `(scalarMulOp Φ).mulLp`. |
| `InverseSynthesisErrata.lean` | §4 (lines 728–733) | Intertwining of `normalizedSynthesisSlice` with `leftRegularAction` and `doubleOpRep`, and counterexample refuting `ℳ` on `hilbertOp1DEuclid`. |

## Verification

Verified on a clean checkout using Lean `v4.36.0` under default heartbeats (`200000`) and `-DwarningAsError=true` across all 21 modules under `Papers/arxiv_1201_1749/`, with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`/`admit`, and standard verification checks passing.
