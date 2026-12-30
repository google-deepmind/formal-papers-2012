/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianOrbitEnsemble
public import Papers.arxiv_1205_4416.ApollonianSpectralEquidist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Input Interfaces (Appendix A Subgroup Gaps & Section 4–5 Counting / Equidistribution)

Defines the two spectral input interfaces used in this formalization of Bourgain–Kontorovich
(`arXiv:1205.4416v2`):

1. **`BourgainVarjuSpectralGap`** (used in Appendix A, Theorem A.1 / `th_sg`, where Varjú cites
   Selberg 1965 + Brooks 1986/2007 and notes Bourgain–Varjú 2012,
   *Expansion in $\mathrm{SL}_d(\mathbb{Z}/q\mathbb{Z})$, $q$ arbitrary*,
   Invent. Math. 188, 151–173 as an alternative):
   uniform congruence spectral gaps $c_1, c_2 > 0$ on the two finite-index subgroup quotients
   $\Gamma_1 / \Gamma_1(q)$ and $\Gamma_2 / \Gamma_2(q)$ across all moduli $q \ge 1$.
2. **`KontorovichOhBisectorCounting`** (encapsulating the Section 4–5 infinite-volume hyperbolic
   counting and uniform congruence-coset equidistribution inputs `lem:spec0`, `lem:spec1`, and
   `lem:spec2` / `thm:Vin`, which in `arXiv:1205.4416v2` combine Kontorovich–Oh 2011,
   Vinogradov 2014, Lax–Phillips 1982, Bourgain–Gamburd–Sarnak 2011, and Varjú's Appendix A):
   effective hyperbolic-ball counting, uniform-in-$q$ Lipschitz congruence-coset equidistribution,
   and two-scale product-ensemble sector counting on $\Gamma \backslash \mathbb{H}^3$ with
   critical exponent $\delta = \mathrm{apollonianCriticalExponent}$ and spectral remainder
   exponent $\Theta_0 < \delta$.

Immediately derives the consequences already proved in this package:
- `BourgainVarjuSpectralGap.varju_odd_spectral_gap`,
  `BourgainVarjuSpectralGap.varju_odd_pointwise_equidist`, and
  `BourgainVarjuSpectralGap.varju_odd_l2_contraction` (wiring Appendix A for odd moduli), and
- `KontorovichOhBisectorCounting.apollonianSpinBall_card_le`,
  `KontorovichOhBisectorCounting.apollonianOrbitFinset_card_le`, and
  `KontorovichOhBisectorCounting.apollonianSpinBall_card_ge`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-! ### 1. Bourgain–Varjú (2012) Uniform Congruence Spectral Gap -/

/-- **Uniform Congruence Spectral Gap on $\Gamma_1 / \Gamma_1(q)$ and $\Gamma_2 / \Gamma_2(q)$**
(Selberg 1965 + Brooks 1986/2007, or alternatively Bourgain–Varjú 2012, Invent. Math. 188,
151–173; used in Appendix A, Theorem A.1 / `th_sg` of `arXiv:1205.4416v2`):
there exist absolute constants $c_1, c_2 > 0$ such that for every modulus $q \ge 1$, the
Cayley operators on $\overline{\Gamma}_1(q)$ and $\overline{\Gamma}_2(q)$ induced by
`varjuCayleySet q` have $L^2$ spectral gaps at least $c_1$ and $c_2$, respectively. -/
structure BourgainVarjuSpectralGap where
  /-- Uniform spectral gap constant on $\Gamma_1 / \Gamma_1(q)$. -/
  c₁ : ℝ
  /-- Uniform spectral gap constant on $\Gamma_2 / \Gamma_2(q)$. -/
  c₂ : ℝ
  /-- Positivity of $c_1$. -/
  hc₁ : 0 < c₁
  /-- Positivity of $c_2$. -/
  hc₂ : 0 < c₂
  /-- Uniform $L^2$ spectral gap on `varjuGamma1Sub q` for all $q \ge 1$. -/
  hgap₁ : ∀ (q : ℕ) [NeZero q] [Fintype (varjuGamma1Sub q)]
    [DecidablePred (· ∈ varjuGamma1Sub q)],
    ∀ φ : varjuGamma1Sub q → ℝ, (∑ x : varjuGamma1Sub q, φ x = 0) →
    ((varjuCayleySet q).filter (· ∈ varjuGamma1Sub q)).Nonempty →
    c₁ * ∑ x : varjuGamma1Sub q, φ x ^ 2 ≤
      ∑ x : varjuGamma1Sub q, φ x ^ 2 -
        (∑ s : (varjuCayleySet q).filter (· ∈ varjuGamma1Sub q),
          ∑ x : varjuGamma1Sub q,
            φ ⟨s.val * x.val, (varjuGamma1Sub q).mul_mem
              (Finset.mem_filter.mp s.property).right x.property⟩ * φ x) /
          (((varjuCayleySet q).filter (· ∈ varjuGamma1Sub q)).card : ℝ)
  /-- Uniform $L^2$ spectral gap on `varjuGamma2Sub q` for all $q \ge 1$. -/
  hgap₂ : ∀ (q : ℕ) [NeZero q] [Fintype (varjuGamma2Sub q)]
    [DecidablePred (· ∈ varjuGamma2Sub q)],
    ∀ φ : varjuGamma2Sub q → ℝ, (∑ x : varjuGamma2Sub q, φ x = 0) →
    ((varjuCayleySet q).filter (· ∈ varjuGamma2Sub q)).Nonempty →
    c₂ * ∑ x : varjuGamma2Sub q, φ x ^ 2 ≤
      ∑ x : varjuGamma2Sub q, φ x ^ 2 -
        (∑ s : (varjuCayleySet q).filter (· ∈ varjuGamma2Sub q),
          ∑ x : varjuGamma2Sub q,
            φ ⟨s.val * x.val, (varjuGamma2Sub q).mul_mem
              (Finset.mem_filter.mp s.property).right x.property⟩ * φ x) /
          (((varjuCayleySet q).filter (· ∈ varjuGamma2Sub q)).card : ℝ)

/-- **Varjú's Appendix A Spectral Gap on the Full Apollonian Group (Odd Moduli)**:
deduces the uniform spectral gap on `varjuGammaBar q` directly from `BourgainVarjuSpectralGap`
via `th_sg_varju_bound_odd`. -/
theorem BourgainVarjuSpectralGap.varju_odd_spectral_gap
    (hBV : BourgainVarjuSpectralGap) (q : ℕ) [NeZero q] (hq_odd : Odd q)
    [Fintype (varjuGammaBar q)]
    (lam : ℝ) (f : varjuGammaBar q → ℝ)
    (hf_ne : ∃ g : varjuGammaBar q, f g ≠ 0)
    (hf0 : ∑ g : varjuGammaBar q, f g = 0)
    (heig : ∀ g : varjuGammaBar q, cayleyAvg (varjuCayleySet q) f g = lam * f g) :
    min hBV.c₁ hBV.c₂ / (12 * (2 * ((72 + 768 ^ 8 : ℕ) : ℝ)) ^ 2) ≤ 1 - lam :=
  th_sg_varju_bound_odd q hq_odd hBV.c₁ hBV.c₂ hBV.hc₁ hBV.hc₂
    (fun φ h0 hne ↦ hBV.hgap₁ q φ h0 hne)
    (fun φ h0 hne ↦ hBV.hgap₂ q φ h0 hne)
    lam f hf_ne hf0 heig

/-- **Varjú's Appendix A Exponential Lazy-Walk Equidistribution (Odd Moduli)**:
deduces pointwise exponential equidistribution on `varjuGammaBar q` from
`BourgainVarjuSpectralGap` via `th_sg_varju_pointwise_equidist_odd`. -/
theorem BourgainVarjuSpectralGap.varju_odd_pointwise_equidist
    (hBV : BourgainVarjuSpectralGap) (q : ℕ) [NeZero q] (hq_odd : Odd q)
    [Fintype (varjuGammaBar q)] (n : ℕ) (g₀ g : varjuGammaBar q) :
    let c_gap : ℝ := min hBV.c₁ hBV.c₂ / (12 * (2 * ((72 + 768 ^ 8 : ℕ) : ℝ)) ^ 2)
    |(lazyCayleyAvg (varjuCayleySet q))^[n] (fun x ↦ if x = g₀ then (1 : ℝ) else 0) g -
        1 / (Fintype.card (varjuGammaBar q) : ℝ)| ≤
      (Real.sqrt (1 - c_gap / 2)) ^ n :=
  th_sg_varju_pointwise_equidist_odd q hq_odd hBV.c₁ hBV.c₂ hBV.hc₁ hBV.hc₂
    (fun φ h0 hne ↦ hBV.hgap₁ q φ h0 hne)
    (fun φ h0 hne ↦ hBV.hgap₂ q φ h0 hne) n g₀ g

/-- **Uniform Odd-Modulus $L^2$ Contraction for `insert 1 (varjuCayleySet q)`**:
deduces the $L^2$ contraction required by `CongruenceMixing.walk_image_coset_h3Ball_equidist_full`
directly from `BourgainVarjuSpectralGap`. -/
theorem BourgainVarjuSpectralGap.varju_odd_l2_contraction
    (hBV : BourgainVarjuSpectralGap) (q : ℕ) [NeZero q] (hq_odd : Odd q)
    [Fintype (varjuGammaBar q)] (φ : varjuGammaBar q → ℝ)
    (hφ0 : ∑ g : varjuGammaBar q, φ g = 0) :
    let c_gap : ℝ := min hBV.c₁ hBV.c₂ / (12 * (2 * ((72 + 768 ^ 8 : ℕ) : ℝ)) ^ 2)
    ∑ g : varjuGammaBar q, (cayleyAvg (insert 1 (varjuCayleySet q)) φ g) ^ 2 ≤
      (1 - (12 / 49 : ℝ) * c_gap) * ∑ g : varjuGammaBar q, φ g ^ 2 :=
  varjuCayleySet_insert_one_l2_gap_odd q hq_odd hBV.c₁ hBV.c₂ hBV.hc₁ hBV.hc₂
    (fun φ' h0 hne ↦ hBV.hgap₁ q φ' h0 hne)
    (fun φ' h0 hne ↦ hBV.hgap₂ q φ' h0 hne) φ hφ0

/-! ### 2. Kontorovich–Oh (2011) / Vinogradov (2012) Effective Bisector Counting -/

/-- **Section 4–5 Infinite-Volume Hyperbolic Counting & Uniform Congruence Equidistribution**
(encapsulating `lem:spec0`, `lem:spec1`, and the two-scale product-ensemble sector count
`lem:spec2` / `thm:Vin` of `arXiv:1205.4416v2`, which in the paper combine Kontorovich–Oh 2011,
Vinogradov 2014, Lax–Phillips 1982, Bourgain–Gamburd–Sarnak 2011, and Varjú's Appendix A):
on the Apollonian spin group $\Gamma = \mathrm{apollonianSpinGroup} \le \mathrm{SL}_2(\mathbb{C})$
with critical exponent $\delta = \mathrm{apollonianCriticalExponent}$, there exist a spectral
remainder exponent $0 \le \Theta_0 < \delta$ and constants $C_{\mathrm{main}} > 0$,
$C_{\mathrm{err}} \ge 0$, $C_{\mathrm{mix}} \ge 0$ such that:
1. For every $R \ge 0$,
   $\bigl|\#(\mathrm{apollonianSpinBall}\ R) - C_{\mathrm{main}} e^{\delta R}\bigr|
     \le C_{\mathrm{err}} e^{\Theta_0 R}$,
2. Uniformly in $q \ge 1$, $\gamma_0 \in \mathrm{varjuGammaBar}\ q$, $R \ge 0$, and normalized
   $L$-Lipschitz observables $\phi$ on `apollonianSpinBall R`, congruence-coset averages
   equidistribute with error $\le C_{\mathrm{mix}} (1 + L) e^{\Theta_0 R}$, and
3. Two-scale product-ensemble non-cusp sector counting holds for every primitive positive-cone
   Descartes quadruple $v_0$. -/
structure KontorovichOhBisectorCounting where
  /-- Spectral remainder exponent $\Theta_0 < \delta$. -/
  Θ₀ : ℝ
  /-- Leading hyperbolic-ball counting constant $C_{\mathrm{main}} > 0$. -/
  cMain : ℝ
  /-- Unweighted counting error constant $C_{\mathrm{err}} \ge 0$. -/
  cErr : ℝ
  /-- Congruence-coset equidistribution error constant $C_{\mathrm{mix}} \ge 0$. -/
  cMix : ℝ
  /-- Nonnegativity of $\Theta_0$. -/
  hΘ₀_nn : 0 ≤ Θ₀
  /-- Strict spectral gap $\Theta_0 < \delta$. -/
  hΘ₀_lt : Θ₀ < apollonianCriticalExponent
  /-- Positivity of the leading counting constant. -/
  hcMain : 0 < cMain
  /-- Nonnegativity of $C_{\mathrm{err}}$. -/
  hcErr : 0 ≤ cErr
  /-- Nonnegativity of $C_{\mathrm{mix}}$. -/
  hcMix : 0 ≤ cMix
  /-- Effective unweighted hyperbolic-ball counting on `apollonianSpinBall R`. -/
  hball_count : ∀ R : ℝ, 0 ≤ R →
    |((apollonianSpinBall R).card : ℝ) -
        cMain * Real.exp (apollonianCriticalExponent * R)| ≤
      cErr * Real.exp (Θ₀ * R)
  /-- Effective congruence-coset equidistribution (`lem:spec0` / `lem:spec1`,
  Kontorovich–Oh 2011 Prop. 5.3 & Vinogradov 2014) on `apollonianSpinBall R` for any bounded
  observable $\phi : \mathrm{SL}_2(\mathbb{C}) \to \mathbb{C}$ with normalized Lipschitz constant
  $L \ge 0$ on `apollonianSpinBall R`. -/
  hcoset_equidist_lipschitz : ∀ (q : ℕ) [NeZero q] [Fintype (varjuGammaBar q)]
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
        cMix * (1 + L) * Real.exp (Θ₀ * R)
  /-- Effective non-cusp bisector product counting lower bound (Vinogradov 2014, Thm. 2.2 /
  `thm:Vin` applied to the two-scale product ensemble `eq:fFdef`): for every primitive positive-cone
  integral Descartes quadruple $v_0$ ($v_0(0) + v_0(1) + v_0(2) + v_0(3) > 0$), there exist
  $c_{\mathrm{sec}} > 0$, $c_{\mathrm{curv}} > 0$, and $R_0 \ge 0$ such that for all
  $R_1, R_2 \ge R_0$, at least $c_{\mathrm{sec}} e^{\delta (R_1 + R_2)}$ pairs
  $(\gamma_1, \gamma_2) \in \mathrm{apollonianSpinBall}\ R_1 \times
  \mathrm{apollonianSpinBall}\ R_2$
  satisfy $c_{\mathrm{curv}} e^{R_1 + R_2} \le
  (\mathrm{apollonianSpinToSO}(\gamma_1 \gamma_2) *ᵥ v_0)_0$. -/
  hsector_count : ∀ v₀ : Fin 4 → ℤ,
    descartesForm v₀ = 0 →
    Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1 →
    0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3 →
    ∃ cSec cCurv R₀ : ℝ, 0 < cSec ∧ 0 < cCurv ∧ 0 ≤ R₀ ∧
      ∀ R₁ R₂ : ℝ, R₀ ≤ R₁ → R₀ ≤ R₂ →
        cSec * Real.exp (apollonianCriticalExponent * (R₁ + R₂)) ≤
          ((((apollonianSpinBall R₁).attach ×ˢ (apollonianSpinBall R₂).attach).filter
            (fun p ↦ cCurv * Real.exp (R₁ + R₂) ≤
              ((apollonianSpinToSO
                (⟨p.1.val, ((mem_apollonianSpinBall R₁ p.1.val).mp p.1.property).2⟩ *
                 ⟨p.2.val, ((mem_apollonianSpinBall R₂ p.2.val).mp p.2.property).2⟩) *ᵥ v₀) 0 :
                ℝ))).card : ℝ)

/-- Effective unweighted congruence-coset equidistribution (`lem:spec0`) on
`apollonianSpinBall R`, derived from `hcoset_equidist_lipschitz` at $\phi \equiv 1$, $L = 0$. -/
theorem KontorovichOhBisectorCounting.hcoset_equidist
    (hKO : KontorovichOhBisectorCounting) (q : ℕ) [NeZero q] [Fintype (varjuGammaBar q)]
    (γ₀ : varjuGammaBar q) (R : ℝ) (hR : 0 ≤ R) :
    |(((apollonianSpinBall R).attach.filter (fun γ ↦
        apollonianSpinMod q
          ⟨γ.val, ((mem_apollonianSpinBall R γ.val).mp γ.property).2⟩ = γ₀)).card : ℝ) -
      (1 / (Fintype.card (varjuGammaBar q) : ℝ)) * ((apollonianSpinBall R).card : ℝ)| ≤
      hKO.cMix * Real.exp (hKO.Θ₀ * R) := by
  have h := hKO.hcoset_equidist_lipschitz q γ₀ R 0 hR le_rfl (fun _ ↦ 1)
    (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, add_zero] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast] using h

/-- Unweighted hyperbolic-ball upper bound `#(apollonianSpinBall R) ≤ (cMain + cErr) * exp(δ R)`
for all `R ≥ 0`. -/
theorem KontorovichOhBisectorCounting.apollonianSpinBall_card_le
    (hKO : KontorovichOhBisectorCounting) {R : ℝ} (hR : 0 ≤ R) :
    ((apollonianSpinBall R).card : ℝ) ≤
      (hKO.cMain + hKO.cErr) * Real.exp (apollonianCriticalExponent * R) := by
  have h1 := (abs_le.mp (hKO.hball_count R hR)).2
  have hexp : Real.exp (hKO.Θ₀ * R) ≤ Real.exp (apollonianCriticalExponent * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKO.hΘ₀_lt.le hR)
  have h2 : hKO.cErr * Real.exp (hKO.Θ₀ * R) ≤
      hKO.cErr * Real.exp (apollonianCriticalExponent * R) :=
    mul_le_mul_of_nonneg_left hexp hKO.hcErr
  linarith

/-- Orbit-ensemble cardinality upper bound `#(apollonianOrbitFinset R) ≤ (cMain + cErr) * T ^ δ`
at `R = Real.log T` (`1 ≤ T`), matching `hΩ_card` of `mainTheorem_of_bilinear_scaling`. -/
theorem KontorovichOhBisectorCounting.apollonianOrbitFinset_card_le
    (hKO : KontorovichOhBisectorCounting) {T : ℝ} (hT : 1 ≤ T) :
    ((apollonianOrbitFinset (Real.log T)).card : ℝ) ≤
      (hKO.cMain + hKO.cErr) * T ^ apollonianCriticalExponent := by
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hR : 0 ≤ Real.log T := Real.log_nonneg hT
  have hcard : ((apollonianOrbitFinset (Real.log T)).card : ℝ) ≤
      ((apollonianSpinBall (Real.log T)).card : ℝ) := by
    exact_mod_cast apollonianOrbitFinset_card_le_spinBall (Real.log T)
  have hball := hKO.apollonianSpinBall_card_le hR
  have hexp : Real.exp (apollonianCriticalExponent * Real.log T) =
      T ^ apollonianCriticalExponent := by
    rw [Real.rpow_def_of_pos hT_pos, mul_comm]
  rw [hexp] at hball
  exact hcard.trans hball

/-- Unweighted hyperbolic-ball lower bound
`cMain * exp(δ R) - cErr * exp(Θ₀ R) ≤ #(apollonianSpinBall R)` for all `R ≥ 0`. -/
theorem KontorovichOhBisectorCounting.apollonianSpinBall_card_ge
    (hKO : KontorovichOhBisectorCounting) {R : ℝ} (hR : 0 ≤ R) :
    hKO.cMain * Real.exp (apollonianCriticalExponent * R) -
        hKO.cErr * Real.exp (hKO.Θ₀ * R) ≤
      ((apollonianSpinBall R).card : ℝ) := by
  have h1 := (abs_le.mp (hKO.hball_count R hR)).1
  linarith

end Papers.arxiv_1205_4416
