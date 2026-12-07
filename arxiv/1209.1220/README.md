# Averaging Operators over Nondegenerate Quadratic Surfaces in Finite Fields

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Doowon Koh, *"Averaging operators over nondegenerate quadratic surfaces in finite fields"* (`arXiv:1209.1220v2`).

## Source & Attribution

- **Title**: *Averaging operators over nondegenerate quadratic surfaces in finite fields*
- **Author(s)**: Doowon Koh
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/1209.1220 (`arXiv:1209.1220v2`); arXiv math.AP (2012)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- **Complete formalization**: Every numbered definition, theorem, lemma, corollary, and remark in the compiled source (`CorrectionForumAverage.tex`, Sections 1–4) is formalized without `sorry`.
- **Intended-domain faithfulness**: Surface averaging is formalized on genuine finite-field vector spaces `(Fin d → F, normCountMeasure F d)` over odd-characteristic finite fields (`ringChar F ≠ 2`), for both diagonal quadrics `diagQuadric a` and general nondegenerate `QuadraticForm F (Fin d → F)` surfaces via diagonalization (`quadricFormAveragingBounded_iff_splitQuadricAveragingBounded`). Both the class-uniform formulation (`SplitQuadricAveragingBounded` / `QuadricFormAveragingBounded`) and the field-extension formulation for a fixed base quadric (`DiagQuadricAveragingBounded`) are proved equivalent to membership in the five-vertex exponent pentagon (`averagingExponentPentagon d`).
- **Formalization notes**: See `## Formalization Notes` (`None.`).

## Module Layout

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers.arxiv_1209_1220`](Papers/arxiv_1209_1220/) | Public umbrella | Re-exports all modules below |
| [`Defs.lean`](Papers/arxiv_1209_1220/Defs.lean) | Section 1 (Def 1.1, eqs. `(1.2)`–`(1.5)`, Rmk 1.3), Section 2 (Fourier setup) | `normCountMeasure`, `averagingOp`, `diagQuadric`, `quadricSurface`, `ContainsHalfDimSubspace`, `averagingExponentPentagon`, `SplitQuadricAveragingBounded`, `QuadricFormAveragingBounded`, `DiagQuadricAveragingBounded`, `rieszThorin_normCountMeasure` |
| [`Fourier.lean`](Papers/arxiv_1209_1220/Fourier.lean) | Section 2 (Fourier transform, Plancherel, Bochner–Riesz kernel `K`) | `physFourier`, `freqFourier`, `plancherel_physFourier`, `bochnerRieszKernel`, `averagingOp_eq_normConv_bochnerRiesz_add_one` |
| [`GaussDecay.lean`](Papers/arxiv_1209_1220/GaussDecay.lean) | Section 2 (Lemma 2.1, Corollary 2.2, Remark 2.3) | `quadGaussSum`, `surfaceInvFourier_diagQuadric`, `card_diagQuadric_eq`, `card_diagQuadric_bounds`, `norm_surfaceInvFourier_ne_zero_le`, `le_norm_surfaceInvFourier_ne_zero`, `norm_surfaceInvFourier_ne_zero_bounds` |
| [`KeyLemmas.lean`](Papers/arxiv_1209_1220/KeyLemmas.lean) | Section 2 (Lemma 2.4: `L^∞`, `L^2`, `L^{(d-1)/2}`, `L^6` bounds) | `lpNorm_indicator_bochnerRiesz_top_le`, `lpNorm_indicator_bochnerRiesz_two_piecewise_le`, `lpNorm_indicator_bochnerRiesz_half_sub_one_le`, `lpNorm_indicator_bochnerRiesz_six_dim4_le` |
| [`HigherDim.lean`](Papers/arxiv_1209_1220/HigherDim.lean) | Section 3 (Theorem 3.1 for even `d ≥ 6`) | `lpNorm_averagingOp_endpoint_dim_ge_six_le` |
| [`DimFour.lean`](Papers/arxiv_1209_1220/DimFour.lean) | Section 4 (Theorem 4.1 for `d = 4`, 9-region decomposition `I_1`–`I_9`) | `lpNorm_averagingOp_endpoint_dim4_le` |
| [`MainTheorem.lean`](Papers/arxiv_1209_1220/MainTheorem.lean) | Section 1 (Theorem 1.2, Remark 1.4, necessity & sharpness) | `lpNorm_averagingOp_endpoint_even_le`, `lpNorm_averagingOp_pentagon_le`, `mem_averagingExponentPentagon_of_unbounded_splitQuadric`, `splitQuadricAveragingBounded_iff_mem_pentagon`, `quadricFormAveragingBounded_iff_mem_pentagon`, `diagQuadricAveragingBounded_iff_mem_pentagon`, `alternating_diagQuadric_averagingBounded_endpoint`, `not_splitQuadricAveragingBounded_spherical_endpoint` |

## Fidelity Table

| Source Item | Lean Declaration | Carrier / Hypotheses / Conclusion Match |
| --- | --- | --- |
| Section 1, eq. `(1.2)`, Def 1.1 (`dx`, `dσ`, `Af`, `A(p → r) ≲ 1`) | `normCountMeasure`, `averagingOp`, `DiagQuadricAveragingBounded`, `SplitQuadricAveragingBounded`, `QuadricFormAveragingBounded` | Exact normalized counting measure on `Fin d → F`, normalized surface measure on `S`, and uniform `L^p → L^r` constant over odd-characteristic finite fields / field extensions |
| Section 1, eq. `(1.3)`, `S` & diagonalization | `diagQuadric`, `quadricSurface`, `quadricFormAveragingBounded_iff_splitQuadricAveragingBounded` | Every nondegenerate `QuadraticForm F (Fin d → F)` with a `d/2`-dimensional isotropic subspace is linearly equivalent to a nondegenerate `diagQuadric a` with `a i ≠ 0` |
| Section 1, eq. `(1.4)` & Theorem 1.2 | `averagingExponentPentagon`, `splitQuadricAveragingBounded_iff_mem_pentagon`, `quadricFormAveragingBounded_iff_mem_pentagon`, `diagQuadricAveragingBounded_iff_mem_pentagon` | Exact 5-vertex convex hull `(0,0), (0,1), (1,1), ((d^2-2d+2)/(d(d-1)), 1/(d-1)), ((d-2)/(d-1), (d-2)/(d(d-1)))`; necessary and sufficient iff for `d ≥ 4` even and `1 ≤ p, r ≤ ∞` |
| Section 1, Remark 1.3 (alternating split quadric) | `containsHalfDimSubspace_alternating_diagQuadric`, `alternating_diagQuadric_averagingBounded_endpoint` | Explicit `d/2`-dimensional subspace `{(t_1, t_1, ..., t_{d/2}, t_{d/2})}` inside `∑ (-1)^i x_i^2 = 0` for any even `d` |
| Section 1, Remark 1.4, eq. `(1.5)` | `lpNorm_averagingOp_endpoint_even_le`, `lpNorm_averagingOp_pentagon_le` | Duality (`lpNorm_averagingOp_dual_of_neg_mem`) + Young's `L^p → L^r` (`lpNorm_averagingOp_le_of_le`) + Riesz–Thorin (`rieszThorin_normCountMeasure`) reduce the pentagon to the critical endpoint |
| Section 2, Fourier & Plancherel & Bochner–Riesz `K` | `physFourier`, `freqFourier`, `plancherel_physFourier`, `bochnerRieszKernel`, `averagingOp_eq_normConv_bochnerRiesz_add_one` | Exact dual measures `dx` and `dm`, Plancherel identities, and `A_S f = f * K̂ + f * 1` |
| Section 2, Lemma 2.1, Cor 2.2, Rmk 2.3 | `surfaceInvFourier_diagQuadric`, `card_diagQuadric_eq`, `card_diagQuadric_bounds`, `norm_surfaceInvFourier_ne_zero_bounds`, `norm_surfaceInvFourier_ne_zero_le`, `le_norm_surfaceInvFourier_ne_zero` | Exact Gauss-sum formula for `(dσ)^∨(m)`, two-sided cardinality `q^{d-1}/2 ≤ |S| ≤ 2q^{d-1}`, and two-sided piecewise decay `(1/3)q^{-(d-2)/2} ≤ |(dσ)^∨(m)| ≤ 2q^{-(d-2)/2}` (`m ≠ 0`, `m ∈ dualDiagQuadric a`) and `(1/2)q^{-d/2} ≤ |(dσ)^∨(m)| ≤ 2q^{-d/2}` (`m ∉ dualDiagQuadric a`) for even `d ≥ 4` |
| Section 2, Lemma 2.4 | `lpNorm_indicator_bochnerRiesz_top_le`, `lpNorm_indicator_bochnerRiesz_two_piecewise_le`, `lpNorm_indicator_bochnerRiesz_half_sub_one_le`, `lpNorm_indicator_bochnerRiesz_six_dim4_le` | Exact `L^∞`, `L^2`, `L^{(d-1)/2}` (`d ≥ 6`), and `L^6` (`d = 4`) bounds for `1_E * K̂` across all three cardinality regimes |
| Section 3, Theorem 3.1 (`\label{res1}`, even `d ≥ 6`) | `lpNorm_averagingOp_endpoint_dim_ge_six_le` | Exact dyadic level-set reduction and geometric series bounds for `J_1, J_2, J_3` |
| Section 4, Theorem 4.1 (`\label{res2}`, `d = 4`) | `lpNorm_averagingOp_endpoint_dim4_le` | Exact 9-region dyadic decomposition `I_1`–`I_9` for `‖1_{E_k} * K̂‖_6 ‖1_{E_j} * K̂‖_2` |
