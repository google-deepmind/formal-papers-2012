/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.AppendixAAllModuli
public import Papers.arxiv_1205_4416.ExternalSpectralInputs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1 Spectral Interfaces, $\eta$-Optimization & Two-Scale Sector Fibering

Connects three spectral/counting interfaces to `KontorovichOhBisectorCounting` (and hence to
`MainTheoremStatement v₀` in `BourgainKontorovichMain.lean`):

1. **All-modulus Varjú Appendix A (`BourgainVarjuSpectralGap.hasUniformCombinatorialSpectralGap`)**:
   wires `BourgainVarjuSpectralGap` (Selberg 1965 + Brooks 1986/2007, or Bourgain–Varjú 2012)
   through the all-modulus generation and transference argument in
   `th_sg_l2_gap_all` to produce a uniform combinatorial $L^2$ spectral gap on
   `varjuGammaBar q` for **all** $q \ge 1$ (odd and even).
2. **Uniform Lipschitz Congruence Equidistribution (`BgsKontorovichOhMixing`)**:
   given `HasUniformCombinatorialSpectralGap cGap`, asserts the existence of
   $\varepsilon \in (0, \delta - 1]$ and complex numbers `Hq, H1` satisfying the smoothed mixing
   and boundary-annulus bounds. Because `Hq, H1` are existentially quantified without being tied
   to an explicit smoothing operator, this interface is equivalent (given the ball count and
   combinatorial gap) to uniform Lipschitz congruence equidistribution, playing the role of
   v2 Lemmas 5.1 (`lem:spec0`) and 5.24 (`lem:spec1`). The lemma `lem_spec0_spec1_of_mixing`
   performs the algebraic $\eta$-optimization step.
3. **Vinogradov Single-Ball Counting Corollary (`VinogradovBisectorCounting`)**:
   level-1 single-ball counting and a uniform-in-$w$ non-cusp sector-counting input
   motivated by v2 Theorem 4.14 (one output cap and two separated input caps),
   from which **`twoScale_sectorCount_of_vinogradov`** proves the two-scale positive-cone sector
   count `hsector_count` by fibering over $\gamma_2$. (Our Gaussian-window circle method derives
   the Archimedean lower bound from `hsector_count` via elliptical-annulus counting in
   `Section6ParityArchimedean.lean`, rather than using v2 Lemma 5.26 / `lem:spec2`.)
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-! ### 1. Uniform Combinatorial Spectral Gap & Bourgain–Gamburd–Sarnak (2011) -/

/-- Uniform combinatorial $L^2$ spectral gap $c_{\mathrm{gap}} > 0$ on the congruence quotients
`varjuGammaBar q` for **all** moduli $q \ge 1$ (odd and even). -/
@[expose] def HasUniformCombinatorialSpectralGap (cGap : ℝ) : Prop :=
  0 < cGap ∧
    ∀ (q : ℕ) [NeZero q] [Fintype (varjuGammaBar q)] (f : varjuGammaBar q → ℝ),
      (∑ g : varjuGammaBar q, f g = 0) →
      cGap * ∑ g : varjuGammaBar q, f g ^ 2 ≤
        ∑ g : varjuGammaBar q, f g ^ 2 -
          (∑ s ∈ varjuCayleySet q, ∑ g : varjuGammaBar q, f (s * g) * f g) /
            ((varjuCayleySet q).card : ℝ)

/-- **Varjú's Appendix A (`th_sg`) for All Moduli $q \ge 1$**:
discharges `HasUniformCombinatorialSpectralGap` directly from `BourgainVarjuSpectralGap` via
`th_sg_l2_gap_all`. -/
theorem BourgainVarjuSpectralGap.hasUniformCombinatorialSpectralGap
    (hBV : BourgainVarjuSpectralGap) :
    HasUniformCombinatorialSpectralGap
      (min hBV.c₁ hBV.c₂ / (12 * (2 * ((72 + 768 ^ 8 : ℕ) : ℝ)) ^ 2)) := by
  refine ⟨?_, fun q _ _ f hf0 ↦ ?_⟩
  · have hmin : 0 < min hBV.c₁ hBV.c₂ := lt_min hBV.hc₁ hBV.hc₂
    positivity
  · exact th_sg_l2_gap_all q hBV.c₁ hBV.c₂ hBV.hc₁ hBV.hc₂
      (fun φ h0 hne ↦ hBV.hgap₁ q φ h0 hne)
      (fun φ h0 hne ↦ hBV.hgap₂ q φ h0 hne) f hf0

/-! ### 2. BGS (2011) + Kontorovich–Oh (2011) + Lax–Phillips (1982) Smoothed Mixing -/

/-- **Uniform Lipschitz Congruence-Equidistribution Interface**:
given `HasUniformCombinatorialSpectralGap cGap` on `varjuGammaBar q` across all moduli $q \ge 1$,
asserts the existence of $\varepsilon \in (0, \delta - 1]$ and constants
$C_{\mathrm{mix}}, C_{\mathrm{sm}} \ge 0$ such that for every $\eta \in (0, 1/10]$, $q \ge 1$,
$\gamma_0 \in \mathrm{varjuGammaBar}\ q$, $R \ge 0$, $L \ge 0$, and every bounded $L$-Lipschitz
observable $\varphi$ on `apollonianSpinBall R`, there exist complex numbers `Hq, H1` satisfying
the mixing and boundary-annulus inequalities below.

Note: because `Hq` and `H1` are existentially quantified complex numbers not tied to an explicit
smoothing operator, this interface is equivalent (given the ball count and combinatorial gap) to
uniform Lipschitz congruence equidistribution, playing the role of v2 Lemmas 5.1
(`lem:spec0`) and 5.24 (`lem:spec1`). -/
structure BgsKontorovichOhMixing where
  /-- Given `HasUniformCombinatorialSpectralGap cGap`, produces $\varepsilon \in (0, \delta - 1]$
  and the mixing / approximation inequalities for existentially quantified `Hq, H1 : ℂ`. -/
  smoothedMixing : ∀ (cGap : ℝ), HasUniformCombinatorialSpectralGap cGap →
    ∃ ε cMixSm cSmooth : ℝ,
      0 < ε ∧ ε ≤ apollonianCriticalExponent - 1 ∧ 0 ≤ cMixSm ∧ 0 ≤ cSmooth ∧
      ∀ (q : ℕ) [NeZero q] [Fintype (varjuGammaBar q)]
        (γ₀ : varjuGammaBar q) (R L η : ℝ),
        0 ≤ R → 0 ≤ L → 0 < η → η ≤ 1 / 10 →
        ∀ (φ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ),
          (∀ γ ∈ apollonianSpinBall R, ‖φ (sl2GaussianToComplex γ)‖ ≤ 1) →
          (∀ γ₁ ∈ apollonianSpinBall R, ∀ γ₂ ∈ apollonianSpinBall R,
            ‖φ (sl2GaussianToComplex γ₁) - φ (sl2GaussianToComplex γ₂)‖ ≤
              L * Real.exp (-R / 2) *
                ∑ i : Fin 2, ∑ j : Fin 2,
                  ‖(sl2GaussianToComplex γ₁).val i j - (sl2GaussianToComplex γ₂).val i j‖) →
          ∃ Hq H1 : ℂ,
            ‖Hq - ((1 / (Fintype.card (varjuGammaBar q) : ℝ) : ℝ) : ℂ) * H1‖ ≤
              cMixSm * η ^ (-10 : ℝ) *
                Real.exp ((apollonianCriticalExponent - ε) * R) ∧
            ‖(∑ γ ∈ (apollonianSpinBall R).attach.filter (fun γ ↦
                apollonianSpinMod q
                  ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ = γ₀),
                φ (sl2GaussianToComplex γ.val)) - Hq‖ ≤
              cSmooth * (η * (1 + L) * Real.exp (apollonianCriticalExponent * R) +
                Real.exp ((apollonianCriticalExponent - ε) * R)) ∧
            ‖(∑ γ ∈ apollonianSpinBall R, φ (sl2GaussianToComplex γ)) - H1‖ ≤
              cSmooth * (η * (1 + L) * Real.exp (apollonianCriticalExponent * R) +
                Real.exp ((apollonianCriticalExponent - ε) * R))

/-- **Section 5.1 Smoothing Optimization (`lem:spec0` / `lem:spec1`, `Apoll19.tex:1812, 2163`)**:
optimizes the smoothing parameter $\eta \in (0, 1/10]$ in `BgsKontorovichOhMixing` (given a
uniform combinatorial spectral gap `hComb`) to prove the uniform-in-$q$ Lipschitz congruence-coset
equidistribution bound with exponent $\Theta_0 = \delta - \varepsilon / 11 < \delta$. -/
theorem lem_spec0_spec1_of_mixing
    (cGap : ℝ) (hComb : HasUniformCombinatorialSpectralGap cGap)
    (hMix : BgsKontorovichOhMixing)
    (cBall : ℝ) (hcBall : 0 ≤ cBall)
    (hball_ub : ∀ R : ℝ, 0 ≤ R →
      ((apollonianSpinBall R).card : ℝ) ≤ cBall * Real.exp (apollonianCriticalExponent * R)) :
    ∃ ε cMix : ℝ, 0 < ε ∧ ε ≤ apollonianCriticalExponent - 1 ∧ 0 ≤ cMix ∧
      ∀ (q : ℕ) [NeZero q] [Fintype (varjuGammaBar q)]
        (γ₀ : varjuGammaBar q) (R L : ℝ), 0 ≤ R → 0 ≤ L →
        ∀ (φ : Matrix.SpecialLinearGroup (Fin 2) ℂ → ℂ),
          (∀ γ ∈ apollonianSpinBall R, ‖φ (sl2GaussianToComplex γ)‖ ≤ 1) →
          (∀ γ₁ ∈ apollonianSpinBall R, ∀ γ₂ ∈ apollonianSpinBall R,
            ‖φ (sl2GaussianToComplex γ₁) - φ (sl2GaussianToComplex γ₂)‖ ≤
              L * Real.exp (-R / 2) *
                ∑ i : Fin 2, ∑ j : Fin 2,
                  ‖(sl2GaussianToComplex γ₁).val i j - (sl2GaussianToComplex γ₂).val i j‖) →
          ‖(∑ γ ∈ (apollonianSpinBall R).attach.filter (fun γ ↦
              apollonianSpinMod q ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ = γ₀),
              φ (sl2GaussianToComplex γ.val)) -
            ((1 / (Fintype.card (varjuGammaBar q) : ℝ) : ℝ) : ℂ) *
              (∑ γ ∈ apollonianSpinBall R, φ (sl2GaussianToComplex γ))‖ ≤
            cMix * (1 + L) *
              Real.exp ((apollonianCriticalExponent - ε / 11) * R) := by
  obtain ⟨ε, cMixSm, cSmooth, hε_pos, hε_le, hcMixSm, hcSmooth, hsm⟩ :=
    hMix.smoothedMixing cGap hComb
  let cMix : ℝ := max (20 * cBall) (4 * cSmooth + cMixSm)
  refine ⟨ε, cMix, hε_pos, hε_le, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro q _ _ γ₀ R L hR hL φ hφ_ub hφ_lip
  set δ := apollonianCriticalExponent
  have h1L_ge : (1 : ℝ) ≤ 1 + L := by linarith
  have h1L_pos : (0 : ℝ) < 1 + L := by linarith
  have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card (varjuGammaBar q) : ℝ) := by
    have hpos : 0 < Fintype.card (varjuGammaBar q) := Fintype.card_pos_iff.mpr ⟨1⟩
    exact_mod_cast hpos
  have hinv_le1 : 1 / (Fintype.card (varjuGammaBar q) : ℝ) ≤ 1 :=
    div_le_one_of_le₀ hcard_ge1 (by linarith)
  have hinv_nn : 0 ≤ 1 / (Fintype.card (varjuGammaBar q) : ℝ) := by positivity
  set Nq : ℂ := ∑ γ ∈ (apollonianSpinBall R).attach.filter (fun γ ↦
    apollonianSpinMod q ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ = γ₀),
    φ (sl2GaussianToComplex γ.val)
  set N1 : ℂ := ∑ γ ∈ apollonianSpinBall R, φ (sl2GaussianToComplex γ)
  set invG : ℂ := ((1 / (Fintype.card (varjuGammaBar q) : ℝ) : ℝ) : ℂ)
  have hinvG_norm : ‖invG‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv_nn]; exact hinv_le1
  -- Case split on whether the optimal η = exp(-ε R / 11) * (1 + L)^(-1/11) lies in (0, 1/10].
  by_cases hlarge : (1 : ℝ) / 10 < Real.exp (-ε * R / 11) * (1 + L) ^ (-(1 : ℝ) / 11)
  · -- Trivial bound: ‖Nq - invG * N1‖ ≤ 2 * #(apollonianSpinBall R) ≤ 20 * cBall * (1+L) * exp(...)
    have hNq_le : ‖Nq‖ ≤ ((apollonianSpinBall R).card : ℝ) := by
      calc ‖Nq‖
          ≤ ∑ γ ∈ (apollonianSpinBall R).attach.filter (fun γ ↦
              apollonianSpinMod q ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ = γ₀),
              ‖φ (sl2GaussianToComplex γ.val)‖ := norm_sum_le _ _
        _ ≤ ∑ _γ ∈ (apollonianSpinBall R).attach.filter (fun γ ↦
              apollonianSpinMod q ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ = γ₀),
              (1 : ℝ) := Finset.sum_le_sum fun γ _ ↦ hφ_ub γ.val γ.property
        _ = (((apollonianSpinBall R).attach.filter (fun γ ↦
              apollonianSpinMod q
                ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ = γ₀)).card :
              ℝ) := by simp
        _ ≤ ((apollonianSpinBall R).attach.card : ℝ) := by
            exact_mod_cast Finset.card_filter_le _ _
        _ = ((apollonianSpinBall R).card : ℝ) := by simp
    have hN1_le : ‖N1‖ ≤ ((apollonianSpinBall R).card : ℝ) := by
      calc ‖N1‖
          ≤ ∑ γ ∈ apollonianSpinBall R, ‖φ (sl2GaussianToComplex γ)‖ := norm_sum_le _ _
        _ ≤ ∑ _γ ∈ apollonianSpinBall R, (1 : ℝ) := Finset.sum_le_sum fun γ hγ ↦ hφ_ub γ hγ
        _ = ((apollonianSpinBall R).card : ℝ) := by simp
    have htriv : ‖Nq - invG * N1‖ ≤ 2 * cBall * Real.exp (δ * R) := by
      calc ‖Nq - invG * N1‖
          ≤ ‖Nq‖ + ‖invG * N1‖ := norm_sub_le _ _
        _ = ‖Nq‖ + ‖invG‖ * ‖N1‖ := by rw [norm_mul]
        _ ≤ ((apollonianSpinBall R).card : ℝ) + 1 * ((apollonianSpinBall R).card : ℝ) := by
            gcongr
        _ = 2 * ((apollonianSpinBall R).card : ℝ) := by ring
        _ ≤ 2 * (cBall * Real.exp (δ * R)) := by gcongr; exact hball_ub R hR
        _ = 2 * cBall * Real.exp (δ * R) := by ring
    have h1L_pow_le : (1 + L) ^ (-(1 : ℝ) / 11) ≤ 1 + L := by
      calc (1 + L) ^ (-(1 : ℝ) / 11)
          ≤ (1 + L) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1L_ge (by norm_num)
        _ = 1 + L := Real.rpow_one _
    have h10 : 1 ≤ 10 * ((1 + L) * Real.exp (-ε * R / 11)) := by
      have h1 : (1 : ℝ) / 10 ≤ Real.exp (-ε * R / 11) * (1 + L) := by
        calc (1 : ℝ) / 10
            ≤ Real.exp (-ε * R / 11) * (1 + L) ^ (-(1 : ℝ) / 11) := hlarge.le
          _ ≤ Real.exp (-ε * R / 11) * (1 + L) := by gcongr
      linarith
    have hexp_eq : Real.exp (-ε * R / 11) * Real.exp (δ * R) =
        Real.exp ((δ - ε / 11) * R) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖Nq - invG * N1‖
        ≤ 2 * cBall * Real.exp (δ * R) := htriv
      _ = 2 * cBall * Real.exp (δ * R) * 1 := by ring
      _ ≤ 2 * cBall * Real.exp (δ * R) * (10 * ((1 + L) * Real.exp (-ε * R / 11))) := by
          gcongr
      _ = 20 * cBall * (1 + L) * (Real.exp (-ε * R / 11) * Real.exp (δ * R)) := by ring
      _ = 20 * cBall * (1 + L) * Real.exp ((δ - ε / 11) * R) := by rw [hexp_eq]
      _ ≤ cMix * (1 + L) * Real.exp ((δ - ε / 11) * R) := by
          gcongr; exact le_max_left _ _
  · -- Optimal smoothing scale η = exp(-ε R / 11) * (1 + L)^(-1/11) ∈ (0, 1/10]
    push Not at hlarge
    set η : ℝ := Real.exp (-ε * R / 11) * (1 + L) ^ (-(1 : ℝ) / 11)
    have hη_pos : 0 < η := by positivity
    obtain ⟨Hq, H1, hH_mix, hNq_sm, hN1_sm⟩ :=
      hsm q γ₀ R L η hR hL hη_pos hlarge φ hφ_ub hφ_lip
    have htri : ‖Nq - invG * N1‖ ≤
        ‖Nq - Hq‖ + ‖Hq - invG * H1‖ + ‖invG‖ * ‖H1 - N1‖ := by
      have hdecomp : Nq - invG * N1 = (Nq - Hq) + (Hq - invG * H1) + invG * (H1 - N1) := by ring
      rw [hdecomp]
      calc ‖(Nq - Hq) + (Hq - invG * H1) + invG * (H1 - N1)‖
          ≤ ‖(Nq - Hq) + (Hq - invG * H1)‖ + ‖invG * (H1 - N1)‖ := norm_add_le _ _
        _ ≤ ‖Nq - Hq‖ + ‖Hq - invG * H1‖ + ‖invG‖ * ‖H1 - N1‖ := by
            rw [norm_mul]; gcongr; exact norm_add_le _ _
    have hterm1 : η * (1 + L) * Real.exp (δ * R) ≤
        (1 + L) * Real.exp ((δ - ε / 11) * R) := by
      have hpow : (1 + L) ^ (-(1 : ℝ) / 11) * (1 + L) = (1 + L) ^ ((10 : ℝ) / 11) := by
        conv_lhs => rhs; rw [← Real.rpow_one (1 + L)]
        rw [← Real.rpow_add h1L_pos]; norm_num
      have hpow_le : (1 + L) ^ ((10 : ℝ) / 11) ≤ 1 + L := by
        calc (1 + L) ^ ((10 : ℝ) / 11)
            ≤ (1 + L) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1L_ge (by norm_num)
          _ = 1 + L := Real.rpow_one _
      have hexp : Real.exp (-ε * R / 11) * Real.exp (δ * R) = Real.exp ((δ - ε / 11) * R) := by
        rw [← Real.exp_add]; congr 1; ring
      calc η * (1 + L) * Real.exp (δ * R)
          = ((1 + L) ^ (-(1 : ℝ) / 11) * (1 + L)) *
              (Real.exp (-ε * R / 11) * Real.exp (δ * R)) := by simp only [η]; ring
        _ = (1 + L) ^ ((10 : ℝ) / 11) * Real.exp ((δ - ε / 11) * R) := by rw [hpow, hexp]
        _ ≤ (1 + L) * Real.exp ((δ - ε / 11) * R) := by gcongr
    have hterm2 : Real.exp ((δ - ε) * R) ≤ (1 + L) * Real.exp ((δ - ε / 11) * R) := by
      have hexp : Real.exp ((δ - ε) * R) ≤ Real.exp ((δ - ε / 11) * R) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      calc Real.exp ((δ - ε) * R)
          = 1 * Real.exp ((δ - ε) * R) := by ring
        _ ≤ (1 + L) * Real.exp ((δ - ε / 11) * R) := by gcongr
    have hterm3 : η ^ (-10 : ℝ) * Real.exp ((δ - ε) * R) ≤
        (1 + L) * Real.exp ((δ - ε / 11) * R) := by
      have hη_pow : η ^ (-10 : ℝ) =
          Real.exp (10 * ε * R / 11) * (1 + L) ^ ((10 : ℝ) / 11) := by
        simp only [η]
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_pos_of_pos h1L_pos _).le,
          ← Real.exp_mul, ← Real.rpow_mul h1L_pos.le]
        congr 1
        · congr 1; ring
        · congr 1; norm_num
      have hpow_le : (1 + L) ^ ((10 : ℝ) / 11) ≤ 1 + L := by
        calc (1 + L) ^ ((10 : ℝ) / 11)
            ≤ (1 + L) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1L_ge (by norm_num)
          _ = 1 + L := Real.rpow_one _
      have hexp : Real.exp (10 * ε * R / 11) * Real.exp ((δ - ε) * R) =
          Real.exp ((δ - ε / 11) * R) := by
        rw [← Real.exp_add]; congr 1; ring
      calc η ^ (-10 : ℝ) * Real.exp ((δ - ε) * R)
          = (1 + L) ^ ((10 : ℝ) / 11) *
              (Real.exp (10 * ε * R / 11) * Real.exp ((δ - ε) * R)) := by rw [hη_pow]; ring
        _ = (1 + L) ^ ((10 : ℝ) / 11) * Real.exp ((δ - ε / 11) * R) := by rw [hexp]
        _ ≤ (1 + L) * Real.exp ((δ - ε / 11) * R) := by gcongr
    have hH1_sub : ‖H1 - N1‖ ≤
        cSmooth * (η * (1 + L) * Real.exp (δ * R) + Real.exp ((δ - ε) * R)) := by
      rw [norm_sub_rev]; exact hN1_sm
    have hcomb : ‖Nq - invG * N1‖ ≤
        (4 * cSmooth + cMixSm) * (1 + L) * Real.exp ((δ - ε / 11) * R) := by
      have h1 : ‖Nq - Hq‖ ≤ 2 * cSmooth * (1 + L) * Real.exp ((δ - ε / 11) * R) := by
        calc ‖Nq - Hq‖
            ≤ cSmooth * (η * (1 + L) * Real.exp (δ * R) + Real.exp ((δ - ε) * R)) := hNq_sm
          _ ≤ cSmooth * ((1 + L) * Real.exp ((δ - ε / 11) * R) +
                (1 + L) * Real.exp ((δ - ε / 11) * R)) := by gcongr
          _ = 2 * cSmooth * (1 + L) * Real.exp ((δ - ε / 11) * R) := by ring
      have h2 : ‖invG‖ * ‖H1 - N1‖ ≤ 2 * cSmooth * (1 + L) * Real.exp ((δ - ε / 11) * R) := by
        calc ‖invG‖ * ‖H1 - N1‖
            ≤ 1 * (cSmooth * (η * (1 + L) * Real.exp (δ * R) + Real.exp ((δ - ε) * R))) := by
              gcongr
          _ ≤ 1 * (cSmooth * ((1 + L) * Real.exp ((δ - ε / 11) * R) +
                (1 + L) * Real.exp ((δ - ε / 11) * R))) := by gcongr
          _ = 2 * cSmooth * (1 + L) * Real.exp ((δ - ε / 11) * R) := by ring
      have h3 : ‖Hq - invG * H1‖ ≤ cMixSm * (1 + L) * Real.exp ((δ - ε / 11) * R) := by
        calc ‖Hq - invG * H1‖
            ≤ cMixSm * η ^ (-10 : ℝ) * Real.exp ((δ - ε) * R) := hH_mix
          _ = cMixSm * (η ^ (-10 : ℝ) * Real.exp ((δ - ε) * R)) := by ring
          _ ≤ cMixSm * ((1 + L) * Real.exp ((δ - ε / 11) * R)) := by gcongr
          _ = cMixSm * (1 + L) * Real.exp ((δ - ε / 11) * R) := by ring
      linarith
    exact hcomb.trans (by gcongr; exact le_max_right _ _)

/-! ### 3. Vinogradov (2014) Thm. 2.2 (`thm:Vin`) & Section 5.1 Fibering (`lem:spec2`) -/

/-- **Vinogradov (2014) Theorem 2.2 (`thm:Vin`, IMRN 2014, 3217–3262; `Apoll19.tex:1548-1598`)**:
level-1 single-ball effective bisector counting on `apollonianSpinBall R`:
1. Unweighted hyperbolic-ball counting with leading constant $C_{\mathrm{main}} > 0$ and
   power-saving remainder $O(e^{\Theta_V R})$ ($\Theta_V < \delta$), and
2. Uniform single-ball non-cusp sector counting: for every positive-cone Descartes-zero integer
   vector $w$ ($F(w) = 0$, $\sum w > 0$) and every $R \ge R_0$, at least
   $c_{\mathrm{cap}} e^{\delta R}$ elements $\gamma \in \mathrm{apollonianSpinBall}\ R$ satisfy
   $(\mathrm{apollonianSpinToSO}(\gamma) *ᵥ w)_0 \ge c_{\mathrm{ang}} e^R \sum w$, with
   constants $c_{\mathrm{cap}}, c_{\mathrm{ang}} > 0$, $R_0 \ge 0$ independent of $w$. -/
structure VinogradovBisectorCounting where
  /-- Level-1 remainder exponent $\Theta_V < \delta$. -/
  thetaV : ℝ
  /-- Leading ball counting constant $C_{\mathrm{main}} > 0$. -/
  cMain : ℝ
  /-- Ball counting error constant $C_{\mathrm{err}} \ge 0$. -/
  cErr : ℝ
  /-- Uniform non-cusp cap density constant $c_{\mathrm{cap}} > 0$. -/
  cCap : ℝ
  /-- Uniform non-cusp angular growth constant $c_{\mathrm{ang}} > 0$. -/
  cAng : ℝ
  /-- Radius threshold $R_0 \ge 0$. -/
  R₀ : ℝ
  /-- Nonnegativity of $\Theta_V$. -/
  hΘ_nn : 0 ≤ thetaV
  /-- Strict spectral gap $\Theta_V < \delta$. -/
  hΘ_lt : thetaV < apollonianCriticalExponent
  /-- Positivity of $C_{\mathrm{main}}$. -/
  hcMain : 0 < cMain
  /-- Nonnegativity of $C_{\mathrm{err}}$. -/
  hcErr : 0 ≤ cErr
  /-- Positivity of $c_{\mathrm{cap}}$. -/
  hcCap : 0 < cCap
  /-- Positivity of $c_{\mathrm{ang}}$. -/
  hcAng : 0 < cAng
  /-- Nonnegativity of $R_0$. -/
  hR₀_nn : 0 ≤ R₀
  /-- Level-1 unweighted hyperbolic-ball counting on `apollonianSpinBall R`. -/
  hball_count : ∀ R : ℝ, 0 ≤ R →
    |((apollonianSpinBall R).card : ℝ) -
        cMain * Real.exp (apollonianCriticalExponent * R)| ≤
      cErr * Real.exp (thetaV * R)
  /-- Level-1 uniform single-ball non-cusp sector counting on `apollonianSpinBall R`. -/
  hsingle_sector : ∀ (w : Fin 4 → ℤ),
    descartesForm w = 0 →
    0 < w 0 + w 1 + w 2 + w 3 →
    ∀ R : ℝ, R₀ ≤ R →
      cCap * Real.exp (apollonianCriticalExponent * R) ≤
        (((apollonianSpinBall R).attach.filter (fun γ ↦
          cAng * Real.exp R * ((w 0 + w 1 + w 2 + w 3 : ℤ) : ℝ) ≤
            ((apollonianSpinToSO
              ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ *ᵥ w) 0 : ℝ))).card : ℝ)

/-- Every generator $S_i$ preserves the positive Descartes light cone
$\{v : F(v) = 0 \wedge v_0 + v_1 + v_2 + v_3 > 0\}$. -/
private lemma apollonianMonoid_preserves_posCone {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) {v : Fin 4 → ℤ}
    (hdesc : descartesForm v = 0) (hpos : 0 < v 0 + v 1 + v 2 + v 3) :
    descartesForm (g *ᵥ v) = 0 ∧ 0 < (g *ᵥ v) 0 + (g *ᵥ v) 1 + (g *ᵥ v) 2 + (g *ᵥ v) 3 := by
  have hstep : ∀ (a b c d : ℤ),
      2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - (a + b + c + d) ^ 2 = 0 →
      0 < a + b + c + d →
      0 < (-a + 2 * b + 2 * c + 2 * d) + b + c + d := by
    intro a b c d hd hs
    have hcs : 0 ≤ (b - c) ^ 2 + (c - d) ^ 2 + (d - b) ^ 2 := by positivity
    -- 3(b^2+c^2+d^2) ≥ (b+c+d)^2 = (S-a)^2 and 2(a^2+b^2+c^2+d^2) = S^2
    -- ⇒ S^2 + 4 S a - 8 a^2 ≥ 0, which contradicts 3 S - 4 a ≤ 0 for S > 0.
    set S := a + b + c + d
    have hquad : 0 ≤ S ^ 2 + 4 * S * a - 8 * a ^ 2 := by
      have : 2 * ((b - c) ^ 2 + (c - d) ^ 2 + (d - b) ^ 2) =
          S ^ 2 + 4 * S * a - 8 * a ^ 2 + 3 * (2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - S ^ 2) := by
        simp only [S]; ring
      linarith
    by_contra hle
    push Not at hle
    have h4a : 3 * S ≤ 4 * a := by simp only [S] at hle ⊢; linarith
    have hneg : 16 * (S ^ 2 + 4 * S * a - 8 * a ^ 2) < 0 := by
      have h1 : 16 * (S ^ 2 + 4 * S * a - 8 * a ^ 2) =
          16 * S ^ 2 - (4 * a) * (8 * (4 * a) - 16 * S) := by ring
      have hS2 : 0 < S ^ 2 := sq_pos_of_pos hs
      nlinarith
    linarith
  have hdesc_all : ∀ {M : Matrix (Fin 4) (Fin 4) ℤ}, M ∈ apollonianMonoid →
      ∀ {w : Fin 4 → ℤ}, descartesForm w = 0 → descartesForm (M *ᵥ w) = 0 :=
    fun {_M} hM {w} hw ↦ by rw [(apollonianMonoid_preserves hM).right w, hw]
  induction hg using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨hdesc_all (Submonoid.subset_closure (Or.inl rfl)) hdesc, ?_⟩
      have hd : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
          (v 0 + v 1 + v 2 + v 3) ^ 2 = 0 := by
        simpa [descartesForm, Fin.sum_univ_four] using hdesc
      have := hstep (v 0) (v 1) (v 2) (v 3) hd hpos
      have hmul : (S1 *ᵥ v) 0 + (S1 *ᵥ v) 1 + (S1 *ᵥ v) 2 + (S1 *ᵥ v) 3 =
          (-v 0 + 2 * v 1 + 2 * v 2 + 2 * v 3) + v 1 + v 2 + v 3 := by
        simp [S1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      linarith
    · refine ⟨hdesc_all (Submonoid.subset_closure (Or.inr (Or.inl rfl))) hdesc, ?_⟩
      have hd : 2 * (v 1 ^ 2 + v 0 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
          (v 1 + v 0 + v 2 + v 3) ^ 2 = 0 := by
        have h0 : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
            (v 0 + v 1 + v 2 + v 3) ^ 2 = 0 := by
          simpa [descartesForm, Fin.sum_univ_four] using hdesc
        linarith
      have := hstep (v 1) (v 0) (v 2) (v 3) hd (by linarith)
      have hmul : (S2 *ᵥ v) 0 + (S2 *ᵥ v) 1 + (S2 *ᵥ v) 2 + (S2 *ᵥ v) 3 =
          (-v 1 + 2 * v 0 + 2 * v 2 + 2 * v 3) + v 0 + v 2 + v 3 := by
        simp [S2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      linarith
    · refine ⟨hdesc_all (Submonoid.subset_closure (Or.inr (Or.inr (Or.inl rfl)))) hdesc, ?_⟩
      have hd : 2 * (v 2 ^ 2 + v 0 ^ 2 + v 1 ^ 2 + v 3 ^ 2) -
          (v 2 + v 0 + v 1 + v 3) ^ 2 = 0 := by
        have h0 : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
            (v 0 + v 1 + v 2 + v 3) ^ 2 = 0 := by
          simpa [descartesForm, Fin.sum_univ_four] using hdesc
        linarith
      have := hstep (v 2) (v 0) (v 1) (v 3) hd (by linarith)
      have hmul : (S3 *ᵥ v) 0 + (S3 *ᵥ v) 1 + (S3 *ᵥ v) 2 + (S3 *ᵥ v) 3 =
          (-v 2 + 2 * v 0 + 2 * v 1 + 2 * v 3) + v 0 + v 1 + v 3 := by
        simp [S3, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      linarith
    · refine ⟨hdesc_all (Submonoid.subset_closure (Or.inr (Or.inr (Or.inr rfl)))) hdesc, ?_⟩
      have hd : 2 * (v 3 ^ 2 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) -
          (v 3 + v 0 + v 1 + v 2) ^ 2 = 0 := by
        have h0 : 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) -
            (v 0 + v 1 + v 2 + v 3) ^ 2 = 0 := by
          simpa [descartesForm, Fin.sum_univ_four] using hdesc
        linarith
      have := hstep (v 3) (v 0) (v 1) (v 2) hd (by linarith)
      have hmul : (S4 *ᵥ v) 0 + (S4 *ᵥ v) 1 + (S4 *ᵥ v) 2 + (S4 *ᵥ v) 3 =
          (-v 3 + 2 * v 0 + 2 * v 1 + 2 * v 2) + v 0 + v 1 + v 2 := by
        simp [S4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
      linarith
  | one =>
    simpa using ⟨hdesc, hpos⟩
  | mul x y _ _ ihx ihy =>
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨hd_y, hp_y⟩ := ihy hdesc hpos
    exact ihx hd_y hp_y

/-- On the positive Descartes light cone ($F(w) = 0$, $\sum w > 0$), $w_0 \le \sum w$. -/
private lemma coord0_le_sum_of_posCone {w : Fin 4 → ℤ}
    (hdesc : descartesForm w = 0) (hpos : 0 < w 0 + w 1 + w 2 + w 3) :
    (w 0 : ℝ) ≤ ((w 0 + w 1 + w 2 + w 3 : ℤ) : ℝ) := by
  have hd : 2 * ((w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 + (w 2 : ℝ) ^ 2 + (w 3 : ℝ) ^ 2) =
      ((w 0 : ℝ) + (w 1 : ℝ) + (w 2 : ℝ) + (w 3 : ℝ)) ^ 2 := by
    have h0 : 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) -
        (w 0 + w 1 + w 2 + w 3) ^ 2 = 0 := by simpa [descartesForm] using hdesc
    have h0' : ((2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) -
        (w 0 + w 1 + w 2 + w 3) ^ 2 : ℤ) : ℝ) = 0 := by exact_mod_cast h0
    push_cast at h0'
    linarith
  have hS_pos : (0 : ℝ) < (w 0 : ℝ) + (w 1 : ℝ) + (w 2 : ℝ) + (w 3 : ℝ) := by
    have : (0 : ℝ) < ((w 0 + w 1 + w 2 + w 3 : ℤ) : ℝ) := by exact_mod_cast hpos
    push_cast at this; exact this
  have hsq : (w 0 : ℝ) ^ 2 ≤ ((w 0 : ℝ) + (w 1 : ℝ) + (w 2 : ℝ) + (w 3 : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (w 0 : ℝ), sq_nonneg (w 1 : ℝ), sq_nonneg (w 2 : ℝ), sq_nonneg (w 3 : ℝ)]
  have hle : (w 0 : ℝ) ≤ (w 0 : ℝ) + (w 1 : ℝ) + (w 2 : ℝ) + (w 3 : ℝ) := by
    nlinarith
  push_cast; exact hle

/-- **Two-Scale Product-Ensemble Sector Counting**:
derives the two-scale product-ensemble non-cusp counting lower bound (`hsector_count`) directly
from level-1 single-ball `VinogradovBisectorCounting` by fibering over $\gamma_2$ and applying
positive-cone preservation of `apollonianSpinToSO`. (Note: this is not v2 Lemma 5.26 / `lem:spec2`;
our Gaussian-window proof obtains the Archimedean lower bound from `hsector_count` via
elliptical-annulus counting in `Section6ParityArchimedean.lean`.) -/
theorem twoScale_sectorCount_of_vinogradov (hVin : VinogradovBisectorCounting)
    (v₀ : Fin 4 → ℤ)
    (hdesc : descartesForm v₀ = 0)
    (hpos : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) :
    ∃ cSec cCurv R₀ : ℝ, 0 < cSec ∧ 0 < cCurv ∧ 0 ≤ R₀ ∧
      ∀ R₁ R₂ : ℝ, R₀ ≤ R₁ → R₀ ≤ R₂ →
        cSec * Real.exp (apollonianCriticalExponent * (R₁ + R₂)) ≤
          ((((apollonianSpinBall R₁).attach ×ˢ (apollonianSpinBall R₂).attach).filter
            (fun p ↦ cCurv * Real.exp (R₁ + R₂) ≤
              ((apollonianSpinToSO
                (⟨p.1.val, ((mem_apollonianSpinBall R₁ p.1.val).mp p.1.property).2⟩ *
                 ⟨p.2.val, ((mem_apollonianSpinBall R₂ p.2.val).mp p.2.property).2⟩) *ᵥ v₀) 0 :
                ℝ))).card : ℝ) := by
  refine ⟨hVin.cCap ^ 2, hVin.cAng ^ 2, hVin.R₀, sq_pos_of_pos hVin.hcCap,
    sq_pos_of_pos hVin.hcAng, hVin.hR₀_nn, ?_⟩
  intro R₁ R₂ hR₁ hR₂
  let G₂ := (apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
    hVin.cAng * Real.exp R₂ * ((v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3 : ℤ) : ℝ) ≤
      ((apollonianSpinToSO
        ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩ *ᵥ v₀) 0 : ℝ))
  have hG₂_card : hVin.cCap * Real.exp (apollonianCriticalExponent * R₂) ≤ (G₂.card : ℝ) :=
    hVin.hsingle_sector v₀ hdesc hpos R₂ hR₂
  let goodPairs := ((apollonianSpinBall R₁).attach ×ˢ (apollonianSpinBall R₂).attach).filter
    (fun p ↦ hVin.cAng ^ 2 * Real.exp (R₁ + R₂) ≤
      ((apollonianSpinToSO
        (⟨p.1.val, ((mem_apollonianSpinBall R₁ p.1.val).mp p.1.property).2⟩ *
         ⟨p.2.val, ((mem_apollonianSpinBall R₂ p.2.val).mp p.2.property).2⟩) *ᵥ v₀) 0 : ℝ))
  have hfiber : ∀ γ₂ ∈ G₂,
      hVin.cCap * Real.exp (apollonianCriticalExponent * R₁) ≤
        ((goodPairs.filter (fun p ↦ p.2 = γ₂)).card : ℝ) := by
    intro γ₂ hγ₂
    have hγ₂_cond : hVin.cAng * Real.exp R₂ * ((v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3 : ℤ) : ℝ) ≤
        ((apollonianSpinToSO
          ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩ *ᵥ v₀) 0 : ℝ) :=
      (Finset.mem_filter.mp hγ₂).2
    let g₂ : apollonianSpinGroup := ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩
    let w₂ : Fin 4 → ℤ := apollonianSpinToSO g₂ *ᵥ v₀
    obtain ⟨hw₂_desc, hw₂_pos⟩ := apollonianMonoid_preserves_posCone
      (apollonianSpinToSO_mem_apollonianMonoid g₂) hdesc hpos
    have h1_le_sum : (1 : ℝ) ≤ ((v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3 : ℤ) : ℝ) := by
      exact_mod_cast hpos
    have hw₂_sum_ge : hVin.cAng * Real.exp R₂ ≤ ((w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 : ℤ) : ℝ) := by
      calc hVin.cAng * Real.exp R₂
          = hVin.cAng * Real.exp R₂ * 1 := by ring
        _ ≤ hVin.cAng * Real.exp R₂ * ((v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3 : ℤ) : ℝ) := by
            gcongr; exact mul_nonneg hVin.hcAng.le (Real.exp_pos _).le
        _ ≤ (w₂ 0 : ℝ) := hγ₂_cond
        _ ≤ ((w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 : ℤ) : ℝ) :=
            coord0_le_sum_of_posCone hw₂_desc hw₂_pos
    let G₁ := (apollonianSpinBall R₁).attach.filter (fun γ₁ ↦
      hVin.cAng * Real.exp R₁ * ((w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 : ℤ) : ℝ) ≤
        ((apollonianSpinToSO
          ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ *ᵥ w₂) 0 : ℝ))
    have hG₁_card : hVin.cCap * Real.exp (apollonianCriticalExponent * R₁) ≤ (G₁.card : ℝ) :=
      hVin.hsingle_sector w₂ hw₂_desc hw₂_pos R₁ hR₁
    have hcard_le : G₁.card ≤ (goodPairs.filter (fun p ↦ p.2 = γ₂)).card := by
      refine Finset.card_le_card_of_injOn (fun γ₁ ↦ (γ₁, γ₂)) ?_ ?_
      · intro γ₁ hγ₁
        have hγ₁_cond := (Finset.mem_filter.mp (Finset.mem_coe.mp hγ₁)).2
        simp only [goodPairs, Finset.mem_coe, Finset.mem_filter]
        refine ⟨⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, ?_⟩,
          trivial⟩
        have hmul : (apollonianSpinToSO
            (⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ * g₂) *ᵥ v₀) 0 =
            (apollonianSpinToSO
              ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ *ᵥ w₂) 0 := by
          rw [apollonianSpinToSO_mul, Matrix.mulVec_mulVec]
        rw [hmul]
        calc hVin.cAng ^ 2 * Real.exp (R₁ + R₂)
            = hVin.cAng * Real.exp R₁ * (hVin.cAng * Real.exp R₂) := by
              rw [Real.exp_add]; ring
          _ ≤ hVin.cAng * Real.exp R₁ * ((w₂ 0 + w₂ 1 + w₂ 2 + w₂ 3 : ℤ) : ℝ) := by
              gcongr; exact mul_nonneg hVin.hcAng.le (Real.exp_pos _).le
          _ ≤ ((apollonianSpinToSO
                ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ *ᵥ w₂) 0 : ℝ) :=
                  hγ₁_cond
      · intro a _ b _ hab
        exact congr_arg Prod.fst hab
    exact hG₁_card.trans (by exact_mod_cast hcard_le)
  have hsum_le : ∑ γ₂ ∈ G₂, ((goodPairs.filter (fun p ↦ p.2 = γ₂)).card : ℝ) ≤
      (goodPairs.card : ℝ) := by
    have hnat : ∑ γ₂ ∈ G₂, (goodPairs.filter (fun p ↦ p.2 = γ₂)).card ≤ goodPairs.card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card fun p hp ↦ by
          rcases Finset.mem_biUnion.mp hp with ⟨_, _, hp'⟩
          exact (Finset.mem_filter.mp hp').1
      · intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpx hpy
        exact hxy ((Finset.mem_filter.mp hpx).2.symm.trans (Finset.mem_filter.mp hpy).2)
    exact_mod_cast hnat
  calc hVin.cCap ^ 2 * Real.exp (apollonianCriticalExponent * (R₁ + R₂))
      = (hVin.cCap * Real.exp (apollonianCriticalExponent * R₂)) *
          (hVin.cCap * Real.exp (apollonianCriticalExponent * R₁)) := by
        rw [mul_add, Real.exp_add]; ring
    _ ≤ (G₂.card : ℝ) * (hVin.cCap * Real.exp (apollonianCriticalExponent * R₁)) := by
        gcongr; exact mul_nonneg hVin.hcCap.le (Real.exp_pos _).le
    _ = ∑ _γ₂ ∈ G₂, hVin.cCap * Real.exp (apollonianCriticalExponent * R₁) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ γ₂ ∈ G₂, ((goodPairs.filter (fun p ↦ p.2 = γ₂)).card : ℝ) :=
        Finset.sum_le_sum hfiber
    _ ≤ (goodPairs.card : ℝ) := hsum_le

/-! ### 4. Complete Assembly of `KontorovichOhBisectorCounting` from the 3 External Interfaces -/

/-- **Assembly of `KontorovichOhBisectorCounting` from the Three Spectral/Counting Interfaces**:
constructs `KontorovichOhBisectorCounting` from:
1. `hBV : BourgainVarjuSpectralGap` (Selberg 1965 + Brooks 1986/2007, or Bourgain–Varjú 2012),
   fed through our all-modulus Appendix A generation and transference (`th_sg_l2_gap_all`),
2. `hMix : BgsKontorovichOhMixing` (which effectively assumes uniform Lipschitz congruence
   equidistribution, covering arXiv v2 Lemmas 5.1 / `lem:spec0` and 5.24 / `lem:spec1`), and
3. `hVin : VinogradovBisectorCounting` (level-1 single-ball counting and a uniform-in-$w$
   non-cusp sector-counting corollary of Vinogradov 2014 Thm. 2.2), fed through
   `twoScale_sectorCount_of_vinogradov`. -/
noncomputable def kontorovichOhBisectorCountingOfExternal
    (hBV : BourgainVarjuSpectralGap)
    (hMix : BgsKontorovichOhMixing)
    (hVin : VinogradovBisectorCounting) :
    KontorovichOhBisectorCounting := by
  let hComb := hBV.hasUniformCombinatorialSpectralGap
  have hball_ub : ∀ R : ℝ, 0 ≤ R →
      ((apollonianSpinBall R).card : ℝ) ≤
        (hVin.cMain + hVin.cErr) * Real.exp (apollonianCriticalExponent * R) := by
    intro R hR
    have h1 := (abs_le.mp (hVin.hball_count R hR)).2
    have hexp : Real.exp (hVin.thetaV * R) ≤ Real.exp (apollonianCriticalExponent * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hVin.hΘ_lt.le hR)
    have h2 : hVin.cErr * Real.exp (hVin.thetaV * R) ≤
        hVin.cErr * Real.exp (apollonianCriticalExponent * R) :=
      mul_le_mul_of_nonneg_left hexp hVin.hcErr
    linarith
  have hspec := lem_spec0_spec1_of_mixing _ hComb hMix (hVin.cMain + hVin.cErr)
    (add_nonneg hVin.hcMain.le hVin.hcErr) hball_ub
  let ε : ℝ := Classical.choose hspec
  have hε_spec := Classical.choose_spec hspec
  let cMix : ℝ := Classical.choose hε_spec
  have hcMix_spec := Classical.choose_spec hε_spec
  let Θ₀ : ℝ := max hVin.thetaV (apollonianCriticalExponent - ε / 11)
  have hΘ₀_nn : 0 ≤ Θ₀ := le_trans hVin.hΘ_nn (le_max_left _ _)
  have hΘ₀_lt : Θ₀ < apollonianCriticalExponent := by
    refine max_lt hVin.hΘ_lt ?_
    linarith [hcMix_spec.1]
  refine
    { Θ₀ := Θ₀
      cMain := hVin.cMain
      cErr := hVin.cErr
      cMix := cMix
      hΘ₀_nn := hΘ₀_nn
      hΘ₀_lt := hΘ₀_lt
      hcMain := hVin.hcMain
      hcErr := hVin.hcErr
      hcMix := hcMix_spec.2.2.1
      hball_count := fun R hR ↦ by
        refine (hVin.hball_count R hR).trans ?_
        gcongr
        · exact hVin.hcErr
        · exact le_max_left _ _
      hcoset_equidist_lipschitz := fun q _ _ γ₀ R L hR hL φ hφ_ub hφ_lip ↦ by
        refine (hcMix_spec.2.2.2 q γ₀ R L hR hL φ hφ_ub hφ_lip).trans ?_
        gcongr
        · exact mul_nonneg hcMix_spec.2.2.1 (by linarith)
        · exact le_max_right _ _
      hsector_count := fun v₀ hdesc _hprim hpos ↦
        twoScale_sectorCount_of_vinogradov hVin v₀ hdesc hpos }

end Papers.arxiv_1205_4416
