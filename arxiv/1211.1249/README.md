# New Existence Theorems about the Solutions of Some Stochastic Integral Equations (`arXiv:1211.1249v1`)

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing Xuemei Chen, Yingying Qi, and Chunyan Yang, *New Existence Theorems about the Solutions of Some Stochastic Integral Equations* (`arXiv:1211.1249v1`, submitted 2012-11-06; `main.tex`). Every discrepancy is paired with a formally verified counterexample and a repaired Lean 4 theorem in `namespace Papers.arxiv_1211_1249`.

### 1. Theorem 1.3(b): Missing Factor of `(b - a)` in the Fredholm Integral Bound

- **Source location**: `main.tex`, Section 1, Theorem 1.3(b), lines 100–104.
- **Note**: The source defines `(b - a) M := max_{(x, y, u) ∈ Q} |F(x, y, u)|` and assumes `|λ| M ≤ r`. Integrating `F(x, y, u(y))` over `y ∈ [a, b]` yields the supremum bound
  $$\|A u\|_\infty \le |\lambda| (b - a) \max_Q |F| = |\lambda| (b - a)^2 M,$$
  rather than `|\lambda| M`. When `a = 0`, `b = 2`, `r = 1`, `λ = 1`, and `F(x, y, u) = 1`, we have `M = 1/2` and `|λ| M = 1/2 ≤ 1`, yet every continuous function `u ∈ C([0, 2], ℝ)` satisfies `(A u)(x) = 2 > 1` and therefore admits no fixed point in `{u | ‖u‖ ≤ 1}`.
- **Counterexample and formalization**:
  - `fredholm_integral_eq_unamended_counterexample` (`FixedPointAndFredholm.lean`) constructs the explicit counterexample above.
  - `fredholm_integral_eq_existence` (`FixedPointAndFredholm.lean`) establishes existence under the corrected bound `|λ| * (b - a) * M_sup ≤ r`, where `M_sup` bounds `|F|` on `Q`.

### 2. Theorem 1.4: Undefined Ball `M` and Global vs. Ball-Constrained Solutions

- **Source location**: `main.tex`, Section 1, Theorem 1.4(d), lines 135–138.
- **Note**: Theorem 1.4 sets `X := C[a, b]` without defining a ball `M`, yet concludes a unique solution `u ∈ M`. Under global Lipschitz bounds `|F_u| ≤ L` and `(b - a)|λ| L < 1`, the Fredholm operator is a contraction on all of `C([a, b], ℝ)` and has a unique global solution, which need not lie inside `{u | ‖u‖ ≤ r}` for an arbitrary radius `r > 0`.
- **Counterexample and formalization**:
  - `fredholm_integral_eq_unique` (`FixedPointAndFredholm.lean`) proves unique global existence in `C([a, b], ℝ)`.
  - `fredholm_integral_eq_unique_not_in_ball` (`FixedPointAndFredholm.lean`) shows that for arbitrary `r > 0`, taking `a = 0`, `b = 1`, `λ = 1`, and `F(x, y, u) = r + 1`, all hypotheses of Theorem 1.4 hold (`(1 - 0) · 1 · 0 = 0 < 1`), while the unique solution `u ≡ r + 1` satisfies `‖u‖ = r + 1 > r` and therefore does not lie in the radius-`r` ball `{u | ‖u‖ ≤ r}`.

### 3. Lemma 2.2: Omission of Pointwise Relative Compactness in `L²(P)`

- **Source location**: `main.tex`, Section 2, Lemma 2.2, lines 258–270.
- **Note**: Lemma 2.2 states that any bounded and equicontinuous subset `M` of `L²_{ad}([a, b] × Ω)` is relatively compact. In an infinite-dimensional Hilbert space `L²(P)`, Arzelà–Ascoli for Banach-space-valued continuous curves `C([a, b], L²(P))` additionally requires that each evaluation slice `{X_t | X ∈ M}` be relatively compact in `L²(P)`. For example, the family `X_n(t, ω) = t * √2 * sin((n + 1) π ω)` on `[0, 1] × [0, 1]` is uniformly bounded (`‖X_n‖ ≤ 1`) and equicontinuous (`‖X_n(t₁) - X_n(t₂)‖_{L²(P)} = |t₁ - t₂|`), yet distinct modes have pairwise distance `√2` in `L2ContinuousAdapted` and `√(2/3)` in `L2Adapted`, so its closure is non-compact in both spaces.
- **Counterexample and formalization**:
  - `arzelaAscoli_adapted_counterexample` (`AdaptedAscoli.lean`) constructs the sine family `X_n(t, ω) = t * √2 * sin((n + 1) π ω)` on `[0, 1]` with pairwise distances `√2` in `L2ContinuousAdapted` and `√(2/3)` in `L2Adapted`, and proves its closure is non-compact in both spaces.
  - `arzelaAscoli_adapted_repaired` (`AdaptedAscoli.lean`) proves relative compactness in `L2ContinuousAdapted ℱ P a b` under equicontinuity together with pointwise relative compactness of `{X_t | X ∈ M}` in `Lp ℝ 2 P`.

### 4. Section 3, Step 2: Non-Compactness of `Q` and Global State Bound for Nemytskii Continuity

- **Source location**: `main.tex`, Section 1 (lines 186–190) and Section 3, Step 2 (lines 337–431).
- **Note**: Step 2(a) treats `Q = {(t, X_t) | t ∈ [a, b], ‖X_t‖_{L²(P)} ≤ r}` as compact and deduces uniform continuity of `f(s, X_s)` and `σ(s, X_s)` on `Q` via Lemma 2.1, then applies Lemma 2.2 without verifying pointwise relative compactness of `A(M)` in `L²(P)`. Moreover, a random variable `X_s` with `‖X_s‖_{L²(P)} ≤ r` can take arbitrarily large pointwise values on events of small probability, so continuity of `X ↦ f(·, X)` into `L²((a, b] × Ω)` requires a global bound on `ℝ` (or linear growth) rather than boundedness on `|x| ≤ r` alone.
- **Counterexample and formalization**:
  - `sdeBall_noncompact_counterexample` (`AdaptedAscoli.lean`) and `sdeOperator_image_noncompact_counterexample` (`SchauderExistence.lean`) prove non-compactness of closed balls in `Lp ℝ 2 P` and `L2ContinuousAdapted` for `P = volume.restrict (Set.Icc 0 1)`.
  - `continuous_nemytskiiL2_of_bound` (`NemytskiiOperators.lean`) and `continuous_sdeOperator_of_bound` (`SdeOperators.lean`) establish `L²`-continuity of the Nemytskii and SDE operators for predictable Carathéodory coefficients uniformly bounded on `(a, b] × Ω × ℝ`.
  - `theorem_1_5_schauder_repaired` (`SchauderExistence.lean`) establishes existence of an `IsSDESolution` in `sdeBall ℱ P a b r` under the repaired pointwise relative compactness hypothesis `hpt_comp` on `{sdeOperator ... X t | X ∈ sdeBall ℱ P a b r}`.
  - `theorem_1_5_non_lipschitz_witness` (`SchauderExistence.lean`) proves existence for a concrete non-Lipschitz bounded continuous drift on `[0, 1]` by restricting `sdeOperator` to the 1-dimensional deterministic closed convex subset `M_det ⊆ sdeBall ℱ P 0 1 1` and invoking `arzelaAscoli_adapted_repaired` and `schauder_fixed_point` directly (since `hpt_comp` does not hold on the full `sdeBall` in infinite-dimensional `L²(P)`).

### 5. Section 3, Step 3: Conflation of Pointwise `L²(P)` Norm with Product `L²((a, b] × Ω)` Norm

- **Source location**: `main.tex`, Section 3, Step 3, lines 434–451.
- **Note**: Step 3 uses the pointwise second-moment estimate `‖(A X)_t‖_{L²(P)}² ≤ r²` (`t ∈ [a, b]`) together with `∫_a^b ‖(A X)_t‖² dt < ∞` to conclude that `A X` belongs to `{Y ∈ L²_{ad}([a, b] × Ω) | ‖Y‖ ≤ r}`. When `b - a > 1`, a process satisfying `‖Y_t‖_{L²(P)} ≤ r` for all `t ∈ [a, b]` has `L2ContinuousAdapted` norm `sup_{t ∈ [a, b]} ‖Y_t‖_{L²(P)} ≤ r`, whereas its `L²((a, b] × Ω)` product norm `(∫_a^b E|Y_t|² dt)^{1/2}` can exceed `r`.
- **Counterexample and formalization**:
  - `step3_l2_product_norm_counterexample` (`SchauderExistence.lean`) takes `a = 0`, `b = 4`, `r = 1`, `d = 0`, `f = 0`, `σ = 0`, and constant `h₀ = 1/√3`: condition (6) holds (`3 · (1/3) + 0 = 1 ≤ 1`) and `sdeOperator ... 0 ∈ sdeBall ℱ P 0 4 1` (`mapsTo_sdeBall_of_bound` in `SdeOperators.lean`), yet `‖toL2Adapted (sdeOperator ... 0)‖² = 4/3 > 1 = r²`.

### 6. Theorem 1.6: Omission of Ball Invariance (`A(M) ⊆ M`)

- **Source location**: `main.tex`, Section 1, Theorem 1.6 (lines 220–243) and Section 4 (lines 457–482).
- **Note**: Theorem 1.6 restricts `A` to `M = {X | ‖X‖ ≤ r}` and verifies `k`-contractivity `‖A X - A Y‖ ≤ k ‖X - Y‖` with `k² = 2 c² (1 + b - a)(b - a) < 1`, omitting the ball-invariance requirement `A(M) ⊆ M` of Banach's fixed point theorem (Theorem 1.2). Even when `f = 0`, `σ = 0`, and `k₁ = k₂ = c = 0` (`k = 0 < 1`), choosing `h₀` with `‖h₀‖ > r` leaves `M` invariant-free and admits no solution in `M`.
- **Counterexample and formalization**:
  - `theorem_1_6_ball_invariance_counterexample` (`BanachUniqueness.lean`) sets `a = 0`, `b = 1/4`, `r = 1`, `f = σ = 0`, `c = 0`, and deterministic `h₀ = 2`, proving all hypotheses of unamended Theorem 1.6 hold while no `X ∈ sdeBall ℱ P 0 (1/4) 1` solves Equation (4).
  - `theorem_1_6_banach_ball` (`BanachUniqueness.lean`) adds the ball-invariance bound `‖A 0‖ + k r ≤ r` to obtain unique existence in `sdeBall ℱ P a b r`.
  - `theorem_1_6_banach_global` (`BanachUniqueness.lean`) removes both `r` and ball invariance by working on all of `L2ContinuousAdapted ℱ P a b`.
  - `picard_sde_global_unique` (`BanachUniqueness.lean`) removes the small-interval restriction `2 c² (1 + b - a)(b - a) < 1` entirely via an exponentially weighted norm `sup_{t ∈ [a, b]} exp(-(α/2)(t - a)) ‖X_t‖`, establishing global existence and uniqueness for arbitrary `a ≤ b` and `c ≥ 0`.

### 7. Section 5: Logical Incomparability of Conditions (6) and (9)

- **Source location**: `main.tex`, Section 5, lines 483–493.
- **Note**: Section 5 states without qualification that condition (6) (`3 E[h²] + 3(1 + b - a)(b - a) d² ≤ r²`) is weaker than condition (9) (`2 c²(1 + b - a)(b - a) < 1`). For fixed radius `r > 0`, neither inequality implies the other: condition (6) bounds the supremum magnitude `d` and initial second moment `E[h²]` relative to `r²`, whereas condition (9) bounds the Lipschitz constant `c` independently of `h₀` and `r`.
- **Counterexample**:
  - `section5_condition_incomparability` (`ComparisonAndExamples.lean`) exhibits `(a, b, r, E[h²], d, c) = (0, 1, 1, 0, 1/3, 1)` where (6) holds (`2/3 ≤ 1`) and (9) fails (`4 ≥ 1`), as well as `(0, 1, 1, 1, 0, 0)` where (9) holds (`0 < 1`) and (6) fails (`3 > 1`).

### 8. Section 6: Calibration Formula in Equation (15) and Initial Value in Equation (16)

- **Source location**: `main.tex`, Section 6, lines 494–524.
- **Note**:
  1. In applying Theorem 1.5 to the linear SDE (15), the source sets `d = sup E|X_s|²`, `c = max {f(s)², g(s)²}`, and `6 c d = r²`. In Theorem 1.5, `d` bounds `|f(s) x|` and `|g(s) x|` rather than `E|X_s|²`; on `|x| ≤ r` this gives `d = √c · r` and `3(1 + 1)(1) d² = 6 c r²`, which is `≤ r²` only when `6 c ≤ 1`.
  2. Both Equation (15) and the geometric Brownian motion Equation (16) have initial value `h₀ = 0`, so their unique solution in `L2ContinuousAdapted ℱ P 0 1` is identically zero. Non-trivial geometric Brownian motion `X_t = x₀ exp((u - σ²/2)t + σ W_t)` requires a non-zero initial datum `h₀ = x₀`.
- **Counterexample & formalization**:
  - `section6_calibration_counterexample` (`ComparisonAndExamples.lean`) verifies the bound discrepancy for `f(s) = g(s) = 1` on `[0, 1]` and `r = 1` (`6 > 1`).
  - `equation_15_linear_sde_unique_zero` and `equation_16_gbm_homogeneous_unique_zero` (`ComparisonAndExamples.lean`) prove that `0` is the unique `IsSDESolution` on `[0, 1]` when `h₀ = 0`.
  - `geometricBrownianMotion_isSDESolution_unique` (`ComparisonAndExamples.lean`) proves that `TauCeti.Probability.geometricBrownianMotion x₀ u σ W` solves the inhomogeneous geometric Brownian motion SDE with initial datum `h₀ = x₀` and is its unique solution in `L2ContinuousAdapted ℱ P 0 1`.

## Source & Attribution

- **Title**: *New Existence Theorems about the Solutions of Some Stochastic Integral Equations*
- **Author(s)**: Xuemei Chen, Yingying Qi, Chunyan Yang
- **Copyright**: Copyright © 2012 Xuemei Chen, Yingying Qi, Chunyan Yang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1211.1249v1 (`arXiv:1211.1249v1`, submitted 2012-11-06; `main.tex`); arXiv math.FA (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, fixed point theorems, deterministic Fredholm integral equation results, stochastic integral equation existence and uniqueness theorems, condition comparisons, and linear/geometric Brownian motion examples of `main.tex` inside `namespace Papers.arxiv_1211_1249`.

- **Statement discrepancies & repairs**: Where statements or proof steps in `main.tex` omit hypotheses needed for validity in general infinite-dimensional `L²` spaces or on closed balls, we formalize both an explicit counterexample to the unamended statement and the amended theorem. See `## Formalization Notes` for the complete item-by-item account.

## Module Structure

- [`Papers/arxiv_1211_1249.lean`](Papers/arxiv_1211_1249/): Umbrella module re-exporting all 11 formalization modules.
- [`FixedPointAndFredholm.lean`](Papers/arxiv_1211_1249/FixedPointAndFredholm.lean): Compact operators (`IsCompactOperatorOn`), Schauder and Banach fixed point theorems (`schauder_fixed_point`, `banach_fixed_point`), uniform continuity on compact subsets (`uniformContinuousOn_of_continuousOn_compact`), and deterministic nonlinear Fredholm integral equations (`fredholmMap`, `fredholm_integral_eq_existence`, `fredholm_integral_eq_unique`, plus counterexamples).
- [`StochasticSpaces.lean`](Papers/arxiv_1211_1249/StochasticSpaces.lean): Interval time and product measures (`timeIntervalMeasure`, `prodIntervalMeasure`) and adapted `L²` Banach spaces (`L2Adapted`, `L2ContinuousAdapted`).
- [`StochasticEmbeddings.lean`](Papers/arxiv_1211_1249/StochasticEmbeddings.lean): Continuous linear embedding `toL2Adapted : L2ContinuousAdapted ℱ P a b →L[ℝ] L2Adapted ℱ P a b`, operator norm bound `√(b - a)`, and weighted integral identities.
- [`StochasticIntegrals.lean`](Papers/arxiv_1211_1249/StochasticIntegrals.lean): Brownian Itô isometry on `[a, b]` (`ito_isometry`) and continuous linear Itô integral operator (`itoIntegralOn`, `itoIntegralCurve`, `itoIntegralCLM`).
- [`DriftIntegrals.lean`](Papers/arxiv_1211_1249/DriftIntegrals.lean): Bochner drift integral operator on `[a, b]` (`driftIntegralOn`, `driftIntegralCurve`, `driftIntegralCLM`).
- [`AdaptedAscoli.lean`](Papers/arxiv_1211_1249/AdaptedAscoli.lean): Repaired Arzelà–Ascoli compactness criterion (`arzelaAscoli_adapted_repaired`) and infinite-dimensional `L²` non-compactness counterexamples (`arzelaAscoli_adapted_counterexample`, `sdeBall_noncompact_counterexample`).
- [`NemytskiiOperators.lean`](Papers/arxiv_1211_1249/NemytskiiOperators.lean): Predictable Nemytskii composition operators (`nemytskiiL2`), square-integrability under boundedness and Lipschitz growth, and `L²`-continuity (`continuous_nemytskiiL2_of_bound`).
- [`SdeOperators.lean`](Papers/arxiv_1211_1249/SdeOperators.lean): Stochastic integral equation operator `sdeOperator`, solution equivalence (`IsSDESolution`, `isSDESolution_of_isFixedPt`, `isFixedPt_of_isSDESolution`), closed convex ball geometry (`sdeBall`), and energy/equicontinuity/Lipschitz estimates.
- [`SchauderExistence.lean`](Papers/arxiv_1211_1249/SchauderExistence.lean): Repaired Schauder SDE existence theorem (`theorem_1_5_schauder_repaired`), concrete non-Lipschitz witness (`theorem_1_5_non_lipschitz_witness`), and Section 3 counterexamples (`step3_l2_product_norm_counterexample`, `sdeOperator_image_noncompact_counterexample`).
- [`BanachUniqueness.lean`](Papers/arxiv_1211_1249/BanachUniqueness.lean): Ball-invariance counterexample (`theorem_1_6_ball_invariance_counterexample`), repaired ball-constrained and global Banach SDE uniqueness (`theorem_1_6_banach_ball`, `theorem_1_6_banach_global`), and unconditional exponentially weighted Picard existence and uniqueness (`picard_sde_global_unique`).
- [`ComparisonAndExamples.lean`](Papers/arxiv_1211_1249/ComparisonAndExamples.lean): Condition incomparability (`section5_condition_incomparability`), Section 6 calibration counterexample (`section6_calibration_counterexample`), homogeneous linear SDE and geometric Brownian motion uniqueness (`equation_15_linear_sde_unique_zero`, `equation_16_gbm_homogeneous_unique_zero`), and inhomogeneous geometric Brownian motion solution and uniqueness (`geometricBrownianMotion_isSDESolution_unique`).

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_1211_1249` | Status |
|:--- |:--- |:--- |
| Theorem 1.1 (Schauder fixed point theorem) | `schauder_fixed_point` | Faithful |
| Theorem 1.2 (Banach fixed point theorem) | `banach_fixed_point` | Faithful |
| Equation (1) & Theorem 1.3 (Fredholm existence) | `fredholmMap`, `fredholm_integral_eq_unamended_counterexample`, `fredholm_integral_eq_existence` | Repaired (see `## Formalization Notes` §1) |
| Theorem 1.4 (Fredholm uniqueness) | `fredholm_integral_eq_unique`, `fredholm_integral_eq_unique_not_in_ball` | Repaired (see `## Formalization Notes` §2) |
| Notation 2.1 (`L²_{ad}([a, b] × Ω)`) | `L2Adapted`, `L2ContinuousAdapted`, `toL2Adapted` | Faithful |
| Equation (4) & Theorem 1.5 (Schauder SDE existence) | `sdeOperator`, `IsSDESolution`, `theorem_1_5_schauder_repaired`, `theorem_1_5_non_lipschitz_witness` | Repaired (see `## Formalization Notes` §§4–5) |
| Theorem 1.6 (Banach SDE uniqueness) | `theorem_1_6_ball_invariance_counterexample`, `theorem_1_6_banach_ball`, `theorem_1_6_banach_global`, `picard_sde_global_unique` | Repaired & generalized (see `## Formalization Notes` §6) |
| Lemma 2.1 (Uniform continuity on compact sets) | `uniformContinuousOn_of_continuousOn_compact` | Faithful |
| Lemma 2.2 (Arzelà–Ascoli in `L²`) | `arzelaAscoli_adapted_repaired`, `arzelaAscoli_adapted_counterexample` | Repaired (see `## Formalization Notes` §3) |
| Definition 2.1 (Compact operator) | `IsCompactOperatorOn` | Faithful |
| Lemma 2.3 (Itô isometry) | `ito_isometry`, `integral_sq_itoIntegralOn` | Faithful |
| Section 3, Steps 1–3 (Proof of Theorem 1.5) | `isClosed_sdeBall`, `convex_sdeBall`, `continuous_sdeOperator_of_bound`, `norm_sdeOperator_apply_sq_le`, `mapsTo_sdeBall_of_bound`, `equicontinuous_sdeOperator_of_bound`, `step3_l2_product_norm_counterexample`, `sdeOperator_image_noncompact_counterexample` | Repaired (see `## Formalization Notes` §§4–5) |
| Section 4 (Proof of Theorem 1.6) | `norm_sdeOperator_apply_sub_sq_lip_le`, `norm_sdeOperator_sub_sq_lip_le`, `theorem_1_6_banach_ball`, `theorem_1_6_banach_global`, `picard_sde_global_unique` | Repaired & generalized (see `## Formalization Notes` §6) |
| Section 5 (Comparing Theorem 1.5 with Theorem 1.6) | `section5_condition_incomparability` | Repaired (see `## Formalization Notes` §7) |
| Section 6, Equations (15)–(16) (Linear & GBM SDEs) | `section6_calibration_counterexample`, `equation_15_linear_sde_unique_zero`, `equation_16_gbm_homogeneous_unique_zero`, `geometricBrownianMotion_isSDESolution_unique` | Repaired (see `## Formalization Notes` §8) |
