/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.GaussianCircleMethodMain
public import Papers.arxiv_1205_4416.Section51Equidistribution

/-!
# Capstone Conditional Theorem 1.2 (`MainTheoremStatement v₀`) of Bourgain–Kontorovich

Proves **`MainTheoremStatement v₀`** (Theorem 1.2 of Bourgain–Kontorovich, `arXiv:1205.4416v2`,
for bounded primitive integral gaskets, with $\eta > 0$ existentially quantified rather than shown
effectively computable) conditional on three spectral and counting interfaces:
1. `BourgainVarjuSpectralGap`: uniform subgroup spectral gaps on $\Gamma_1 / \Gamma_1(q)$ and
   $\Gamma_2 / \Gamma_2(q)$ for all $q \ge 1$ (Selberg 1965 + Brooks 1986/2007, or
   Bourgain–Varjú 2012), used with all-modulus generation and transference
   in `th_sg_l2_gap_all` to discharge
   `HasUniformCombinatorialSpectralGap`,
2. `BgsKontorovichOhMixing`: given `HasUniformCombinatorialSpectralGap`, a uniform Lipschitz
   congruence-equidistribution interface (playing the role of v2 Lemmas 5.1 /
   `lem:spec0` and 5.24 / `lem:spec1`), and
3. `VinogradovBisectorCounting`: level-1 single-ball counting and a uniform-in-$w$ non-cusp
   sector-counting input motivated by v2 Theorem 4.14, fed through
   `Section51Equidistribution.twoScale_sectorCount_of_vinogradov`.

The circle-method, singular-series, exponential-sum, local-analysis, Gaussian-window Archimedean,
and Varjú Appendix A generation/transference arguments are formalized in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1205_4416

/-- **Capstone Theorem 1.2 of Bourgain–Kontorovich (`arXiv:1205.4416v2`)**:
proves **`MainTheoremStatement v₀`** (density-1 local-global theorem for bounded primitive
integral Apollonian gaskets with exceptional set $O(N^{1 - \eta})$, $\eta > 0$ existential)
conditional on the three spectral/counting interfaces `hBV`, `hMix`, and `hVin`. -/
theorem bourgain_kontorovich_thm_1_2 (v₀ : Fin 4 → ℤ)
    (hBV : BourgainVarjuSpectralGap)
    (hMix : BgsKontorovichOhMixing)
    (hVin : VinogradovBisectorCounting) :
    MainTheoremStatement v₀ :=
  gaussian_circle_method_main_theorem v₀
    (kontorovichOhBisectorCountingOfExternal hBV hMix hVin)

end Papers.arxiv_1205_4416
