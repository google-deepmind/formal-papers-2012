module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Ernie G. Kalnins,
   "Fundamental solution of the Laplacian in the hyperboloid model of hyperbolic geometry",
   arXiv:1201.4406 (v1), https://arxiv.org/abs/1201.4406. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1201_4406.FundamentalSolution
public import Papers.arxiv_1201_4406.LegendreHarmonics
public import Papers.arxiv_1201_4406.Uniqueness

/-!
# Unified Theorem 3.1, Proposition 4.1 Existence-Uniqueness, and Non-Vacuity Witnesses

Synthesis of Theorems 3.1 and Proposition 4.1 (`\label{thmh1d}`, `\label{propuniquelaplace}`) of
Howard S. Cohl and Ernie G. Kalnins, *"Fundamental solution of the Laplacian in the hyperboloid
model of hyperbolic geometry"* (`arXiv:1201.4406v1`), together with concrete joint-hypothesis
non-vacuity witnesses on non-degenerate `2`- and `3`-dimensional hyperboloid manifolds. All
declarations in this module are proved under standard Lean axioms.

## Main declarations

* `radialIntegral_representations`: all six equivalent closed-form expressions for
  `radialIntegral d ρ` (`2 ≤ d`, `0 < ρ`): even finite sum, odd `coth` and `sinh` finite sums,
  both Gauss `₂F₁` expressions, and `associatedLegendreQ (d/2 - 1) (d/2 - 1) (cosh ρ)`.
* `hyperboloidGreenKernel_theorem`: unified Theorem 3.1 combining smooth fundamental solution,
  positivity, symmetry, decay at infinity, and all six closed forms evaluated at `ρ = d(x, x')/R`.
* `existsUnique_smoothFundamentalSolution`: Proposition 4.1 (`2 ≤ d`, `0 < R`) establishing
  `∃! H : HyperboloidOffDiag d R hR → ℝ` solving `-Δ H_{x'} = δ_g(·, x')` and decaying at
  infinity.
* `hyperboloidGreenKernel_nonvacuity_dim2_and_dim3`: explicit non-vacuity instantiation on
  `HyperboloidModel 2 1 zero_lt_one` and `HyperboloidModel 3 2 two_pos` with exact closed forms.

## Source correspondence

* `arXiv:1201.4406v1` Section 3.2 (`\label{thmh1d}`): `radialIntegral_representations`,
  `hyperboloidGreenKernel_theorem`.
* `arXiv:1201.4406v1` Section 4 (`\label{propuniquelaplace}`, lines 1224–1266):
  `existsUnique_smoothFundamentalSolution`.

## Formalization notes

* Dimension `d ≥ 2` in `existsUnique_smoothFundamentalSolution` matches the sharp repair of
  Proposition 4.1 (`fundhypA_arXiv.tex`, lines 1224–1240; cf. `Uniqueness.lean`'s
  `not_exists_smoothFundamentalSolution_tendstoZeroAtInfDist_dim_one`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow

noncomputable section

namespace Papers.arxiv_1201_4406

local notation "Euc(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "Sph(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "HypM(" d ", " R ", " hR ")" => HyperboloidModel d R hR

/-- **Unified six-representation formula for `radialIntegral d ρ`** (`\label{thmh1d}`, `2 ≤ d`,
`0 < ρ`): finite sums in the even and odd cases (`coth` and `sinh`), both Gauss `₂F₁` formulas,
and the associated Legendre `Q_{d/2-1}^{d/2-1}(cosh ρ)` representation. -/
theorem radialIntegral_representations {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    (Even d → radialIntegral d ρ = (-1 : ℝ) ^ (d / 2 - 1) *
      ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ)) *
      (Real.log (Real.coth (ρ / 2)) + Real.cosh ρ * ∑ k ∈ Finset.Icc 1 (d / 2 - 1),
        (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
          ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh ρ ^ (2 * k)))) ∧
    (Odd d → radialIntegral d ρ = (-1 : ℝ) ^ ((d - 1) / 2) *
      ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ) +
        (((d - 3) / 2).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 ((d - 1) / 2),
          (-1 : ℝ) ^ k * Real.coth ρ ^ (2 * k - 1) /
            (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) *
              (((d - 2 * k - 1) / 2).factorial : ℝ)))) ∧
    (Odd d → radialIntegral d ρ = (-1 : ℝ) ^ ((d - 1) / 2) *
      ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ)) *
      (1 + Real.cosh ρ * ∑ k ∈ Finset.Icc 1 ((d - 1) / 2),
        (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
          ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * Real.sinh ρ ^ (2 * k - 1)))) ∧
    (radialIntegral d ρ = (((d - 1 : ℕ) : ℝ) * Real.cosh ρ ^ (d - 1))⁻¹ *
      ordinaryHypergeometric (((d : ℝ) - 1) / 2) ((d : ℝ) / 2) (((d : ℝ) + 1) / 2)
        ((Real.cosh ρ ^ 2)⁻¹)) ∧
    (radialIntegral d ρ =
      (((d - 1 : ℕ) : ℝ) * Real.cosh ρ * Real.sinh ρ ^ (d - 2))⁻¹ *
        ordinaryHypergeometric (1 / 2 : ℝ) 1 (((d : ℝ) + 1) / 2) ((Real.cosh ρ ^ 2)⁻¹)) ∧
    ((radialIntegral d ρ : ℂ) =
      Complex.exp (-Complex.I * Real.pi * ((d : ℂ) / 2 - 1)) /
        ((2 : ℂ) ^ ((d : ℂ) / 2 - 1) * Complex.Gamma ((d : ℂ) / 2) *
          (Real.sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1)) *
        Complex.associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1) (Real.cosh ρ)) :=
  ⟨fun heven ↦ radialIntegral_even_eq hd heven hρ,
   fun hodd ↦ radialIntegral_odd_coth_sum_eq hd hodd hρ,
   fun hodd ↦ radialIntegral_odd_sinh_sum_eq hd hodd hρ,
   radialIntegral_eq_gaussHypergeometric_cosh hd hρ,
   radialIntegral_eq_gaussHypergeometric_euler hd hρ,
   radialIntegral_eq_associatedLegendreQ hd hρ⟩

/-- **Unified Theorem 3.1 (`\label{thmh1d}`):** for all `2 ≤ d` and `0 < R`,
`hyperboloidGreenKernel d hR` is a smooth off-diagonal fundamental solution for `-Δ` on `H_R^d`,
everywhere strictly positive, symmetric, vanishing at infinity, and given by
`greenNormConst d / R ^ (d - 2) * radialIntegral d ρ` where `ρ = d(x, x') / R` satisfies all six
closed-form identities of `radialIntegral_representations`. -/
theorem hyperboloidGreenKernel_theorem {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    IsSmoothFundamentalSolution hR (hyperboloidGreenKernel d hR) ∧
      (∀ p : HyperboloidOffDiag d R hR, 0 < hyperboloidGreenKernel d hR p) ∧
      (∀ p : HyperboloidOffDiag d R hR,
        hyperboloidGreenKernel d hR ⟨(p.1.2, p.1.1), p.2.symm⟩ = hyperboloidGreenKernel d hR p) ∧
      (∀ x' : HypM(d, R, hR),
        TendstoZeroAtInfDist hR x' (extendByZeroDiag (hyperboloidGreenKernel d hR) x')) ∧
      (∀ p : HyperboloidOffDiag d R hR,
        let ρ := unitGeodesicDist (hyperboloidToUnit hR p.1.1) (hyperboloidToUnit hR p.1.2)
        0 < ρ ∧ hyperboloidGreenKernel d hR p = greenNormConst d / R ^ (d - 2) *
          radialIntegral d ρ) ∧
      (∀ ρ > 0, (Even d → radialIntegral d ρ = (-1 : ℝ) ^ (d / 2 - 1) *
        ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ)) *
        (Real.log (Real.coth (ρ / 2)) + Real.cosh ρ * ∑ k ∈ Finset.Icc 1 (d / 2 - 1),
          (Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * (-1 : ℝ) ^ k /
            ((Int.doubleFactorial (2 * (k : ℤ) - 1) : ℝ) * Real.sinh ρ ^ (2 * k)))) ∧
        (Odd d → radialIntegral d ρ = (-1 : ℝ) ^ ((d - 1) / 2) *
          ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ) +
            (((d - 3) / 2).factorial : ℝ) * ∑ k ∈ Finset.Icc 1 ((d - 1) / 2),
              (-1 : ℝ) ^ k * Real.coth ρ ^ (2 * k - 1) /
                (((2 * k - 1 : ℕ) : ℝ) * ((k - 1).factorial : ℝ) *
                  (((d - 2 * k - 1) / 2).factorial : ℝ)))) ∧
        (Odd d → radialIntegral d ρ = (-1 : ℝ) ^ ((d - 1) / 2) *
          ((Int.doubleFactorial ((d : ℤ) - 3) : ℝ) / (Int.doubleFactorial ((d : ℤ) - 2) : ℝ)) *
          (1 + Real.cosh ρ * ∑ k ∈ Finset.Icc 1 ((d - 1) / 2),
            (Int.doubleFactorial (2 * (k : ℤ) - 3) : ℝ) * (-1 : ℝ) ^ k /
              ((Int.doubleFactorial (2 * (k : ℤ) - 2) : ℝ) * Real.sinh ρ ^ (2 * k - 1)))) ∧
        radialIntegral d ρ = (((d - 1 : ℕ) : ℝ) * Real.cosh ρ ^ (d - 1))⁻¹ *
          ordinaryHypergeometric (((d : ℝ) - 1) / 2) ((d : ℝ) / 2) (((d : ℝ) + 1) / 2)
            ((Real.cosh ρ ^ 2)⁻¹) ∧
        radialIntegral d ρ =
          (((d - 1 : ℕ) : ℝ) * Real.cosh ρ * Real.sinh ρ ^ (d - 2))⁻¹ *
            ordinaryHypergeometric (1 / 2 : ℝ) 1 (((d : ℝ) + 1) / 2) ((Real.cosh ρ ^ 2)⁻¹) ∧
        (radialIntegral d ρ : ℂ) =
          Complex.exp (-Complex.I * Real.pi * ((d : ℂ) / 2 - 1)) /
            ((2 : ℂ) ^ ((d : ℂ) / 2 - 1) * Complex.Gamma ((d : ℂ) / 2) *
              (Real.sinh ρ : ℂ) ^ ((d : ℂ) / 2 - 1)) *
            Complex.associatedLegendreQ ((d : ℂ) / 2 - 1) ((d : ℂ) / 2 - 1) (Real.cosh ρ)) := by
  refine ⟨isSmoothFundamentalSolution_hyperboloidGreenKernel hd hR,
    hyperboloidGreenKernel_pos hd hR, hyperboloidGreenKernel_symm d hR,
    fun x' ↦ (tendstoZeroAtInfDist_iff _ _ _).mpr (tendsto_hyperboloidGreenKernel_atTop hd hR x'),
    fun p ↦ ?_, fun ρ hρ ↦ radialIntegral_representations hd hρ⟩
  refine ⟨?_, hyperboloidGreenKernel_def d hR p⟩
  rw [unitGeodesicDist_toUnit]
  exact div_pos ((hyperboloidDist_pos_iff hR).mpr p.2) hR

/-- **Proposition 4.1 (Existence and Uniqueness, `\label{propuniquelaplace}`):** for all `2 ≤ d`
and `0 < R`, there exists a unique smooth off-diagonal fundamental solution
`H : HyperboloidOffDiag d R hR → ℝ` on `H_R^d` satisfying `TendstoZeroAtInfDist`, namely
`hyperboloidGreenKernel d hR`. -/
theorem existsUnique_smoothFundamentalSolution {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃! H : HyperboloidOffDiag d R hR → ℝ,
      IsSmoothFundamentalSolution hR H ∧
        ∀ x' : HypM(d, R, hR), TendstoZeroAtInfDist hR x' (extendByZeroDiag H x') :=
  ⟨hyperboloidGreenKernel d hR,
    ⟨isSmoothFundamentalSolution_hyperboloidGreenKernel hd hR,
      fun x' ↦ (tendstoZeroAtInfDist_iff _ _ _).mpr
        (tendsto_hyperboloidGreenKernel_atTop hd hR x')⟩,
    fun _ ⟨hH, hdec⟩ ↦ smoothFundamentalSolution_unique_of_tendsto_zero (by omega) hR hH
      (isSmoothFundamentalSolution_hyperboloidGreenKernel hd hR) hdec
      fun x' ↦ (tendstoZeroAtInfDist_iff _ _ _).mpr
        (tendsto_hyperboloidGreenKernel_atTop hd hR x')⟩

/-- **Joint-hypothesis non-vacuity witness** on genuine non-degenerate hyperboloid manifolds
`H_1^2` (`d = 2, R = 1`) and `H_2^3` (`d = 3, R = 2`): exhibits distinct off-diagonal points,
joint validity of existence-uniqueness (`existsUnique_smoothFundamentalSolution`), constant
sectional curvatures `-1` and `-1 / 4`, strict positivity, and exact closed-form evaluations of
`hyperboloidGreenKernel`. -/
theorem hyperboloidGreenKernel_nonvacuity_dim2_and_dim3 :
    let u2 : Sph(2) := ⟨EuclideanSpace.single 0 1, by simp⟩
    let x₀ : HypM(2, 1, zero_lt_one) := hyperboloidOrigin 2 1 zero_lt_one
    let x₁ : HypM(2, 1, zero_lt_one) := geodesicPolarOrigin zero_lt_one 1 u2
    let u3 : Sph(3) := ⟨EuclideanSpace.single 0 1, by simp⟩
    let y₀ : HypM(3, 2, two_pos) := hyperboloidOrigin 3 2 two_pos
    let y₁ : HypM(3, 2, two_pos) := geodesicPolarOrigin two_pos 1 u3
    ∃ (hx : x₁ ≠ x₀) (hy : y₁ ≠ y₀),
      hyperboloidDist zero_lt_one x₀ x₁ = 1 ∧
      hyperboloidDist two_pos y₀ y₁ = 2 ∧
      0 < hyperboloidGreenKernel 2 zero_lt_one ⟨(x₁, x₀), hx⟩ ∧
      hyperboloidGreenKernel 2 zero_lt_one ⟨(x₁, x₀), hx⟩ =
        (2 * Real.pi)⁻¹ * Real.log (Real.coth (1 / 2)) ∧
      0 < hyperboloidGreenKernel 3 two_pos ⟨(y₁, y₀), hy⟩ ∧
      hyperboloidGreenKernel 3 two_pos ⟨(y₁, y₀), hy⟩ = (8 * Real.pi)⁻¹ * (Real.coth 1 - 1) ∧
      (∃! H : HyperboloidOffDiag 2 1 zero_lt_one → ℝ,
        IsSmoothFundamentalSolution zero_lt_one H ∧
          ∀ x', TendstoZeroAtInfDist zero_lt_one x' (extendByZeroDiag H x')) ∧
      (∃! H : HyperboloidOffDiag 3 2 two_pos → ℝ,
        IsSmoothFundamentalSolution two_pos H ∧
          ∀ x', TendstoZeroAtInfDist two_pos x' (extendByZeroDiag H x')) := by
  intro u2 x₀ x₁ u3 y₀ y₁
  have hdx : hyperboloidDist zero_lt_one x₀ x₁ = 1 := by simp [x₀, x₁]
  have hdy : hyperboloidDist two_pos y₀ y₁ = 2 := by simp [y₀, y₁]
  have hx : x₁ ≠ x₀ := fun heq ↦ by
    have h0 := hdx; rw [heq, hyperboloidDist_self] at h0; norm_num at h0
  have hy : y₁ ≠ y₀ := fun heq ↦ by
    have h0 := hdy; rw [heq, hyperboloidDist_self] at h0; norm_num at h0
  refine ⟨hx, hy, hdx, hdy, hyperboloidGreenKernel_pos (by decide) zero_lt_one ⟨(x₁, x₀), hx⟩,
    ?_, hyperboloidGreenKernel_pos (by decide) two_pos ⟨(y₁, y₀), hy⟩, ?_,
    existsUnique_smoothFundamentalSolution (by decide) zero_lt_one,
    existsUnique_smoothFundamentalSolution (by decide) two_pos⟩
  · rw [hyperboloidGreenKernel_eq_hyperboloidDist, hyperboloidDist_comm, hdx, div_one, Nat.sub_self,
      pow_zero, div_one, greenNormConst_two, radialIntegral_two zero_lt_one]
  · rw [hyperboloidGreenKernel_eq_hyperboloidDist, hyperboloidDist_comm, hdy, div_self two_pos.ne',
      radialIntegral_three zero_lt_one, greenNormConst_def]
    have hG : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add Real.pi_pos,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hG, hpi, show (3 - 2 : ℕ) = 1 by rfl, pow_one]
    congr 1; field_simp [Real.pi_ne_zero, hsq]; ring

end Papers.arxiv_1201_4406

end
