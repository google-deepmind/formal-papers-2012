# Formalization of `arXiv:1208.1243v1`

Lean 4 formalization of Bjørn Jensen, *"A novel isospectral deformation chain in supersymmetric quantum mechanics"* (`arXiv:1208.1243v1`), covering Sections 1–5, Equations (1)–(54), and Figure 1, proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A novel isospectral deformation chain in supersymmetric quantum mechanics*
- **Author(s)**: Bjørn Jensen
- **Copyright**: Copyright © 2012 Bjørn Jensen (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1208.1243 (`arXiv:1208.1243v1`); arXiv math-ph (2012)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Every compiled mathematical definition, ODE reduction, quadrature formula, recursive chain identity, Coulomb specialization, and diagram relationship in Sections 1–5 (`main.tex:40-343`, Eqs. (1)–(54), and Figure 1) is formalized. Section 6 (`main.tex:344-351`) consists solely of prose summary/conclusions with no additional mathematical claims.
- **Formalization notes & sharp repairs**: Source discrepancies and non-degeneracy conditions identified during formalization (the non-degeneracy guard on `main.tex:126` for $F_{j0} = 1$; the multi-level $Q_m$ shift, Eqs. (24)–(25) $\lambda_n$ misprints, and `main.tex:213` $P_m'$ vs. $Q_m'$ comparison; the Eq. (38) $H_0 \equiv 1$ characterization; and the Eq. (54) $P_1^{-1} P_2^{-1} e^{-2\int W} = (P_2 / P_1)^{-1} e^{-2\int \hat{W}_{10}}$ vs. $P_2^{-2} e^{-2\int W} = (P_2 / P_1)^{-2} e^{-2\int \hat{W}_{10}}$ integral and $C_{31} = 0$ regeneration) are documented in [Formalization Notes](#formalization-notes) with explicit standard-Lean-axioms counterexamples and sharp repairs.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [Basic.lean](Papers/arxiv_1208_1243/Basic.lean) | Eqs. (1)–(3), (11) | `plusPotential`, `minusPotential`, `IsIsospectralOn`, `antideriv`, `plusPotential_logDeriv_eq_iff_schrodingerOp`, `plusPotential_add_exp_div`, `eq_const_add_const_mul_integral_of_second_order` |
| [BaseDeformations.lean](Papers/arxiv_1208_1243/BaseDeformations.lean) | Sec. 2 (Eqs. (4)–(12)) | `IsBaseRiccatiSolOn`, `isBaseRiccatiSolOn_iff_isospectral`, `isBaseRiccatiSolOn_add_inv_iff`, `baseReciprocalExplicit`, `isIsospectralOn_baseReciprocalExplicit`, `tendsto_baseReciprocalExplicit_atTop`, `isBaseRiccatiSolOn_schrodingerSubstitution_iff`, `identityEigenfunction`, `minusPotential_baseReciprocalExplicit` |
| [SumChain.lean](Papers/arxiv_1208_1243/SumChain.lean) | Sec. 3.1 (Eqs. (13)–(28), Fig. 1) | `sumDeform`, `IsSumRiccatiStepOn`, `isSumRiccatiHierarchy_iff_isospectral`, `polyChain`, `polyChainFactor`, `sumChainW`, `isIsospectralOn_sumChainW`, `sumChainW_one_eq_baseReciprocalExplicit`, `shiftedSumW_one_not_isospectral`, `isIsospectralOn_topLevelShiftedSumW`, `logDeriv_shiftedQChain_eq_logDeriv_polyChain_add`, `deriv_shiftedQChain_one_ne_add_deriv`, `logDeriv_shiftedQChain_one_ne_add_general`, `isSumRiccatiStepOn_add_inv_iff`, `lam_mul_add_inv_sumReciprocalX_eq` |
| [ProductAndNonlinear.lean](Papers/arxiv_1208_1243/ProductAndNonlinear.lean) | Secs. 3.2 & 4 (Eqs. (29)–(42)) | `productDeform`, `isProductRiccatiHierarchy_iff_isospectral`, `isProductRiccatiStepOn_substitution_iff`, `polyDeform`, `realPowerDeform`, `isPolyRiccatiSolOn_substitution_iff`, `isRealPowerRiccatiSolOn_substitution_iff`, `functionalDeform`, `isFunctionalRiccatiSolOn_one_iff`, `functionalRiccati_one_ne_self_counterexample`, `functionalDeform_add_inv_Z0_substitution_eq` |
| [CoulombBase.lean](Papers/arxiv_1208_1243/CoulombBase.lean) | Sec. 5 (Eqs. (43)–(48)) | `coulombW`, `coulombVPlus`, `coulombVMinus`, `coulombWhittakerSol`, `schrodingerOp_coulombWhittakerSol`, `isBaseRiccatiSolOn_coulombWhittakerSol`, `coulombIdentityEigenfunction_properties`, `coulombP1`, `coulombW10`, `coulombW10_eq_sumChainW`, `isIsospectralOn_coulombW10` |
| [CoulombLowIterations.lean](Papers/arxiv_1208_1243/CoulombLowIterations.lean) | Sec. 5 (Eqs. (49)–(53)) | `coulombS1W10`, `coulombS1VMinus`, `coulombW10_sState_eq_coulombS1W10`, `coulombS1W10_eq_baseReciprocalExplicit`, `isIsospectralOn_coulombS1W10`, `coulombS1W10Zero`, `coulombS1VMinusZero`, `isIsospectralOn_coulombS1W10Zero`, `coulombS2W20`, `coulombS2VMinus`, `coulombS2W20_eq_sumChainW`, `isIsospectralOn_coulombS2W20`, `coulombS2W20_zero_left`, `minusPotential_coulombS2W20_zero_left` |
| [CoulombThirdIteration.lean](Papers/arxiv_1208_1243/CoulombThirdIteration.lean) | Sec. 5 (Eq. (54)) | `coulombS3W30Paper`, `plusPotential_coulombS3W30Paper_sub`, `coulombS3W30Paper_not_isospectral`, `coulombS3W30Paper_zero_ne_prev`, `coulombS3W30Repair`, `coulombS3W30Closed`, `coulombS3W30Repair_eq_closed`, `coulombS3W30Closed_eq_sumChainW`, `isIsospectralOn_coulombS3W30Repair`, `isIsospectralOn_coulombS3W30Closed`, `coulombS3W30Closed_zero_eq_coulombS1W10Zero`, `coulombS3W30Closed_eq_coulombS2W20`, `coulomb_chain_nonvacuity_witness` |

## Canonical Shared Carriers Reused

- `PaperLib.Analysis.ODE.Riccati` (`ODE.IsRiccatiSolOn`, `ODE.isRiccatiSolOn_add_inv_iff`)
- `PaperLib.Analysis.ODE.CrumDarboux` (`ODE.schrodingerOp`, `ODE.darbouxPotential`, `ODE.deriv_deriv_log_abs`)
- `PaperLib.Analysis.ODE.IntegratingFactor` (`ODE.forwardIntegratingFactor`, `ODE.hasDerivAt_forwardIntegratingFactor_of_mem_interior`, `ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt`)
- `PaperLib.Analysis.SpinTeukolskyEquations.ChandrasekharDarboux` (`TauCeti.riccatiPlusPotential`, `TauCeti.riccatiMinusPotential`)
- `PaperLib.Analysis.SpecialFunctions.Whittaker` (`Real.whittakerM`, `Real.whittakerW`, `Real.whittakerM_ode`, `Real.whittakerW_ode`)
- `Mathlib.Analysis.Calculus.LogDeriv` (`logDeriv`)

## Formalization Notes

All entries below refer strictly to the compiled source `main.tex`
(`arXiv:1208.1243v1`) and are paired with compiling standard-Lean-axioms counterexample and
sharp-repair theorems inside `namespace Papers.arxiv_1208_1243`.

---

### 1. Constant Unit Factor $F_{j0} = 1$ Non-Degeneracy Guard (Section 3.1, `main.tex:126`, Eq. (14))

- **Compiled source location**: `main.tex:124-127` (Eq. (14) and `main.tex:126`).
- **Discrepancy / Non-degeneracy guard**: After writing the coupled Riccati hierarchy in Eq. (14), the text states unconditionally that setting $F_{j0} = 1$ solves only the first equation (index $0$) and not any higher equation. Substituting $F_{(k+1)0} \equiv 1$ into Eq. (14) at index $k + 1$ yields the algebraic condition $(\ln W)'(x) + 2 \hat{W}_{k0}(x) + \lambda_{k+1} W(x) = 0$. Thus, proving `¬ IsSumRiccatiStepOn W lam F (k + 1) U` (`Papers.arxiv_1208_1243.not_isSumRiccatiStepOn_succ_one`, `Papers/arxiv_1208_1243/SumChain.lean`) requires the explicit pointwise non-degeneracy hypothesis `logDeriv W x + 2 * sumDeform W lam F k x + lam (k + 1) * W x ≠ 0` at some $x \in U$.
- **Degenerate counter-witness & non-degenerate witness**:
  - When that expression vanishes identically—specifically $W \equiv 1$, $F_{00} \equiv 1$ ($\lambda_0 = 1$), and $\lambda_1 = -2$, where $0 + 2(1) + (-2)(1) = 0$—$F_{10} \equiv 1$ *does* solve Eq. (14) at level $n = 1$ (`IsSumRiccatiStepOn (fun _ ↦ 1) (fun i ↦ if i = 0 then 1 else -2) (fun _ _ ↦ 1) 1 Set.univ`).
  - Under the generic non-degenerate data $W \equiv 1$, $\lambda \equiv 1$, `Papers.arxiv_1208_1243.not_isSumRiccatiStepOn_succ_one_witness` confirms that `F (k + 1) = 1` fails Eq. (14) for every positive level $k + 1$.

---

### 2. Simultaneous $Q_m$ Shift, Reciprocal ODE Indices, and $P_m'$ vs. $Q_m'$ (Section 3.1, `main.tex:185-214`, Eqs. (22)–(28))

- **Compiled source location**: `main.tex:185-214` (Eqs. (22)–(28) and line 213).
- **Discrepancies**:
  1. **Simultaneous shifting across levels fails for $m \ge 1$**: Eqs. (22)–(23) and (26)–(28) perform the reciprocal shift $F_{n0} \to F_{n0} + X_n^{-1}$ at every iteration level $0 \le n \le m$ simultaneously and define $\hat{W}_m(x) = \hat{W}_{m0}(x) + (\ln Q_m(x))'$, where $Q_m(x) = \prod_{i=0}^m (C_{i3} + \lambda_i \int_{x_0}^x e^{-2 \int_{x_0}^u \hat{W}_{i0}(t)\,dt}\,du)$. At $m = 0$ ($\lambda_0 = 1$), this reproduces Eq. (7) and preserves $V_+$ (`isIsospectralOn_shiftedSumW_zero`). For $m \ge 1$, however, shifting all lower levels simultaneously introduces uncancelled cross-terms between distinct levels, violating isospectrality even when every factor of $P_m$ and $Q_m$ is strictly positive.
  2. **Index and prefactor misprints in Eqs. (24)–(25)**: Eq. (24) (`main.tex:195`) prints $\lambda_m W(x)$ on the right-hand side instead of $\lambda_n W(x)$. Eq. (25) (`main.tex:199`) already includes $\lambda_n$ multiplying the integral inside the logarithmic term, and instead omits the prefactor $\lambda_n$ multiplying $F_{n0}(x) W(x)$ on both sides (compare Eq. (13) at `main.tex:112` and Eq. (23) at `main.tex:191`).
  3. **Comparison of $(P_m(x))'$ and $(Q_m(x))'$ (`main.tex:213`)**: Right after Eq. (28), the text asserts that $(P_m(x))'$ and $(Q_m(x))'$ *"differ by just the last term in $(Q_m(x))'$."* Literally for ordinary derivatives (`deriv P_m` vs. `deriv Q_m`), this fails even when $\lambda \equiv 1$ and integration constants match, because product-rule factors multiply each factor derivative. Even when read as comparing the logarithmic derivatives $(\ln P_m)'$ and $(\ln Q_m)'$ in Eq. (28) (with $\lambda \equiv 1$), it fails for general unmatched constants $C_{i3}$, holding sharply only when the lower-level constants match up to $x_0$-normalization: $C_{i3} = P_i(x_0)^2 C_{i+1,1} / C_{i+1,2}$ with $C_{i+1,2} \neq 0$ for all $i < m$.
- **Formalized counterexamples**:
  - `Papers.arxiv_1208_1243.shiftedSumW_one_not_isospectral` (`Papers/arxiv_1208_1243/SumChain.lean`) constructs an explicit smooth positive counterexample at $m = 1$ on $U = (-1/4, 1)$ with $W \equiv 1$, $\lambda_i \equiv 1$, $C_1 = (1, 2)$, and $C_{03} = C_{13} = 1$: `polyChainFactor 1`, `shiftedQFactor 0`, and `shiftedQFactor 1` are strictly positive everywhere on $U$, yet `plusPotential W_hat 0 = 7 ≠ 1 = plusPotential W 0`, so `¬ IsIsospectralOn U W W_hat`.
  - `Papers.arxiv_1208_1243.deriv_shiftedQChain_one_ne_add_deriv` constructs an explicit smooth positive counterexample at $m = 1$ on $U = (-1/2, \infty)$ with $W_{00} \equiv 0$, $\lambda \equiv 1$, $C_1 = (1, 1)$, and matched constants $C_{03} = C_{13} = 1$: all factors of $P_1$ and $Q_1$ are strictly positive on $U$, yet `deriv Q_1 1` differs from both `deriv P_1 1 + deriv (shiftedQFactor ... 1) 1` and `deriv P_1 1 + shiftedQFactor ... 0 1 * deriv (shiftedQFactor ... 1) 1`.
  - `Papers.arxiv_1208_1243.logDeriv_shiftedQChain_one_ne_add_general` constructs an explicit smooth positive counterexample on $U = (-1/2, \infty)$ with unmatched $C_{03} = 2$ ($C_1 = (1, 1)$, $C_{13} = 1$): all factors are strictly positive on $U$, yet `logDeriv Q_1 0 = 3 / 2 ≠ 2 = logDeriv P_1 0 + logDeriv (shiftedQFactor ... 1) 0`.
- **Sharp repairs**:
  - Shifting only the top-level ($i = m$) factor preserves isospectrality for every $m : \mathbb{N}$ on open convex sets where `polyChainFactor` ($1 \le j \le m$) and `shiftedQFactor m` are nonvanishing (`Papers.arxiv_1208_1243.topLevelShiftedSumW`, `Papers.arxiv_1208_1243.isIsospectralOn_topLevelShiftedSumW`).
  - With $\lambda_n$ restored on the right-hand side of Eq. (24) and multiplying $F_{n0}(x) W(x)$ on both sides of Eq. (25) (`IsSumReciprocalLinearSolOn`), the single-step reciprocal linearization equivalence (`isSumRiccatiStepOn_add_inv_iff`), explicit solution (`isSumReciprocalLinearSolOn_sumReciprocalX`), and shift identity (`lam_mul_add_inv_sumReciprocalX_eq`) hold for all $n : \mathbb{N}$.
  - For `main.tex:213`, under $\lambda \equiv 1$, nonvanishing `polyChainFactor` ($1 \le j \le m$) and `shiftedQFactor m`, and matched constants $C_{i3} = P_i(x_0)^2 C_{i+1,1} / C_{i+1,2}$ with $C_{i+1,2} \neq 0$ for all $i < m$, `Papers.arxiv_1208_1243.logDeriv_shiftedQChain_eq_logDeriv_polyChain_add` proves `logDeriv Q_m x = logDeriv P_m x + logDeriv (shiftedQFactor ... m) x` (via `shiftedQFactor_eq_const_mul_polyChainFactor`).

---

### 3. Constant Functional Multiplier $H_0(x) = 1$ (Section 4, `main.tex:274`, Eq. (38))

- **Compiled source location**: `main.tex:268-274` (Eqs. (37)–(38)).
- **Discrepancy**: After deriving the generalized Riccati equation (Eq. (38)) for $\hat{W}(x) = H_0(x)\mathcal{F}(W)$, the text asserts that $H_0(x) = 1$ does not solve Eq. (38) unless $\mathcal{F}(W) = W$. In fact, $H_0 \equiv 1$ yields $\mathcal{F}(W)' + \mathcal{F}(W)^2 = V_+(x)$, which is the condition that $\mathcal{F}(W)$ is isospectral to $W$ (`IsIsospectralOn U W G`), not pointwise equality $G = W$.
- **Formalized counterexample**: `Papers.arxiv_1208_1243.functionalRiccati_one_ne_self_counterexample` (`Papers/arxiv_1208_1243/ProductAndNonlinear.lean`) proves on $U = \mathbb{R}$ (`Set.univ`) that $W(x) \equiv 1$ and $G(x) \equiv -1$ are smooth, $G$ is everywhere nonvanishing with $G(x) \neq W(x)$ for every $x \in \mathbb{R}$, yet `IsIsospectralOn Set.univ W G` and `IsFunctionalRiccatiSolOn W G 1 Set.univ` both hold.
- **Sharp repair**: `Papers.arxiv_1208_1243.isFunctionalRiccatiSolOn_one_iff` proves on any open set $U$ (with $W, G$ differentiable and $G$ nonvanishing on $U$) that `IsFunctionalRiccatiSolOn W G 1 U ↔ IsIsospectralOn U W G`.

---

### 4. Third-Iteration $s$-State Coulomb Superpotential $\hat{W}_{30}$ (Section 5, `main.tex:338-343`, Eq. (54))

- **Compiled source location**: `main.tex:338-343` (Eq. (54)).
- **Discrepancies**:
  1. **Spurious $P_1^{-1} P_2^{-1} e^{-2\int W}$ integrand instead of $P_2^{-2} e^{-2\int W}$ in Eq. (54)**: Starting from Eq. (52) (`coulombS2W20`, where $P_1(x) \propto (x^2 + 2x + 2) e^{-x}$ and $P_2(x) = e^{-x}(C_{21}(x^2 + 2x + 2) + C_{22} e^x)$ up to $x_0$-dependent normalization, so the step-2 factor is $f_2(x) = P_2(x) / P_1(x) = C_{21} + C_{22} e^x / (x^2 + 2x + 2)$), Eq. (21) integrates $P_2(u)^{-2} e^{-2 \int W(t)\,dt} = (P_2(u) / P_1(u))^{-2} e^{-2 \int \hat{W}_{10}(t)\,dt} = \frac{u^2 e^u}{(C_{21}(u^2 + 2u + 2) + C_{22} e^u)^2}$ (equivalently $e^{-2\int \hat{W}_{20}(t)\,dt}$). Eq. (54) (`main.tex:340`) instead integrates the first power of the step-2 factor $f_2 = P_2 / P_1$ against $e^{-2\int \hat{W}_{10}}$, namely $P_1(u)^{-1} P_2(u)^{-1} e^{-2 \int W(t)\,dt} = (P_2(u) / P_1(u))^{-1} e^{-2 \int \hat{W}_{10}(t)\,dt} = \frac{u^2 e^u}{(u^2 + 2u + 2)(C_{21}(u^2 + 2u + 2) + C_{22} e^u)}$ (not $P_2^{-1} e^{-2\int W}$, which equals $\frac{u^2}{C_{21}(u^2 + 2u + 2) + C_{22} e^u}$ and does not yield the logarithm), yielding the logarithmic term $\frac{C_{32}}{C_{22}} \ln \left|\frac{C_{21}(x^2 + 2x + 2) + C_{22} e^x}{x^2 + 2x + 2}\right|$ in `coulombS3PaperDenom`. The resulting superpotential `coulombS3W30Paper` violates isospectrality identically whenever $C_{32} \neq 0$, and introduces a spurious logarithmic term away from the origin.
  2. **Non-regeneration remark at $C_{31} = 0$**: The text (`main.tex:342`) states that setting $C_{31} = 0$ in Eq. (54) does not regenerate a previous potential. That observation applies to the literal un-repaired logarithmic formula (`coulombS3W30Paper_zero_ne_prev`), whereas in the true level-3 recursive scheme `sumChainW` (`coulombS3W30Closed`), setting the absorbed constant $C_{31} = 0$ keeps all denominators nonvanishing and regenerates $\hat{W}_{10}|_{C_{11}=0}$ (`coulombS1W10Zero`) identically.
- **Formalized counterexamples**:
  - `Papers.arxiv_1208_1243.plusPotential_coulombS3W30Paper_sub` (`Papers/arxiv_1208_1243/CoulombThirdIteration.lean`) proves the exact excess formula $V_+(\hat{W}_{30}^{\mathrm{paper}})(x) - V_+(x) = (C_{32}/C_{22}) R_2(x)^2 / D_3^{\mathrm{paper}}(x)$.
  - `Papers.arxiv_1208_1243.coulombS3W30Paper_not_isospectral` exhibits the smooth everywhere-positive parameter choice $C_{21} = C_{22} = C_{31} = C_{32} = 1$ on $U = (0, \infty)$, proving strictly positive denominators and $V_+(W) < V_+(\hat{W}_{30}^{\mathrm{paper}})$ on all of $(0, \infty)$, so `¬ IsIsospectralOn (Ioi 0) (coulombW 1 0) (coulombS3W30Paper 1 1 1 1)`.
  - `Papers.arxiv_1208_1243.coulombS3W30Paper_zero_ne_prev` verifies at $C_{21} = C_{22} = C_{32} = 1$, $x = 1$ that the literal Eq. (54) formula with $C_{31} = 0$ differs from both `coulombS1W10Zero` and `coulombW 1 0`.
- **Sharp repair**:
  - Anchored integral repair `Papers.arxiv_1208_1243.coulombS3W30Repair` (integrating `t ^ 2 * Real.exp t / (C₂₁ * (t ^ 2 + 2 * t + 2) + C₂₂ * Real.exp t) ^ 2`) evaluates in elementary closed form with no logarithm: `Papers.arxiv_1208_1243.coulombS3W30Closed` (`coulombS3W30Repair_eq_closed`), coinciding directly with level $m = 3$ of `sumChainW` (`coulombS3W30Closed_eq_sumChainW`).
  - Both forms satisfy isospectrality (`isIsospectralOn_coulombS3W30Repair`, `isIsospectralOn_coulombS3W30Closed`), collapse to the 2-parameter family `coulombS2W20 (C₃₁ * C₂₁ - C₃₂ / C₂₂) (C₃₁ * C₂₂)` (`coulombS3W30Closed_eq_coulombS2W20`), and regenerate `coulombS1W10Zero` identically when $C_{31} = 0$ (`coulombS3W30Closed_zero_eq_coulombS1W10Zero`).
