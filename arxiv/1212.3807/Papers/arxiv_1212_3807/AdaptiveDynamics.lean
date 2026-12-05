module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1212_3807.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Order.Field

/-!
# Adaptive Dynamics and Invasion Analysis for Punishment-Reward Models

This module formalizes the adaptive dynamics analysis of rare mutant invasion in the
heterogeneous consumer-resource system with punishment of over-consumers and reward of
under-consumers under standard Lean axioms.

## Main declarations

- `residentEquilibrium`, `invasionEigenvalue`, `residentMutantBoundaryJacobian`,
  `hasFDerivAt_residentMutantVF`: resident steady state, exact Fréchet Jacobian at the
  mutant-free boundary, row decoupling, and dominant invasion eigenvalue.
- `invasionFitness`, `tendsto_cesaroInvasionFitness`, `selectionGradient`: time-averaged
  Cesàro invasion fitness, selection gradient, and evolutionary / convergence stability.
- `c1Star`, `isSingularStrategy_c1Star`, `not_isLocallyEvolutionarilyStable_c1Star`,
  `isConvergenceUnstable_c1Star`, `invasionEigenvalue_punishModerate_pos_of_large_mutant`:
  singular strategy and unbounded mutant invasion for moderate punishment.
- `c2Minus`, `c2Plus`, `isLocallyEvolutionarilyStable_c2Plus`, `isConvergenceStable_c2Plus`,
  `invasionEigenvalue_punishSevere_neg_of_large_mutant`: global protection and bistability
  for severe punishment.
- `tendsto_invasionEigenvalue_punishSeparated_atTop`,
  `tendsto_invasionEigenvalue_punishSeparated_atBot`,
  `invasionEigenvalue_punishSeparated_pos_of_eq_lt_one`,
  `invasionEigenvalue_punishSeparated_neg_of_eq_gt_one`: asymptotic and equal-rate sign
  dichotomy for separated punishment and reward.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_1212_3807

/-! ## Resident equilibrium and two-type boundary Jacobian -/

/-- Non-trivial resident equilibrium population `x_res* = (k * z* / r) * (f(c_res) + r * c_res)`
for a fixed resource level `z*`. -/
noncomputable def residentEquilibrium (r k : ℝ) (f : ℝ → ℝ) (c_res z_star : ℝ) : ℝ :=
  (k * z_star / r) * (f c_res + r * c_res)

theorem residentEquilibrium_def (r k : ℝ) (f : ℝ → ℝ) (c_res z_star : ℝ) :
    residentEquilibrium r k f c_res z_star = (k * z_star / r) * (f c_res + r * c_res) := by
  rfl

@[simp]
theorem residentEquilibrium_apply (r k : ℝ) (f : ℝ → ℝ) (c_res z_star : ℝ) :
    residentEquilibrium r k f c_res z_star = (k * z_star / r) * (f c_res + r * c_res) := by
  rfl

/-- A nonzero resident density `x_res` annihilates the resident growth rate at resource level
`z_star` if and only if `x_res = residentEquilibrium r k f c_res z_star`. -/
theorem residentEquilibrium_iff {r k : ℝ} {f : ℝ → ℝ} {c_res z_star x_res : ℝ}
    (hx : x_res ≠ 0) (hr : r ≠ 0) (hk : k ≠ 0) (hz : z_star ≠ 0) :
    r * x_res * (c_res - x_res / (k * z_star)) + x_res * f c_res = 0 ↔
      x_res = residentEquilibrium r k f c_res z_star := by
  rw [residentEquilibrium_apply]
  have hkz : k * z_star ≠ 0 := mul_ne_zero hk hz
  have hfac : r * x_res * (c_res - x_res / (k * z_star)) + x_res * f c_res =
      x_res * (f c_res + r * c_res - r * x_res / (k * z_star)) := by
    ring
  rw [hfac, mul_eq_zero, or_iff_right hx, sub_eq_zero]
  constructor
  · intro h
    calc
      x_res = (k * z_star / r) * (r * x_res / (k * z_star)) := by
        field_simp [hr, hkz]
      _ = (k * z_star / r) * (f c_res + r * c_res) := by rw [← h]
  · intro h
    rw [h]
    field_simp [hr, hkz]

/-- At the mutant-free resident equilibrium `(residentEquilibrium r k f c_res z_star, 0, z_star)`,
the resident component of `residentMutantVF` vanishes. -/
theorem residentMutantVF_first_eq_zero_at_residentEquilibrium {r k γ e δ : ℝ} {f : ℝ → ℝ}
    {c_res c_m z_star : ℝ} (hr : r ≠ 0) (hk : k ≠ 0) (hz : z_star ≠ 0) :
    (residentMutantVF r k γ e δ f c_res c_m
      (residentEquilibrium r k f c_res z_star, 0, z_star)).1 = 0 := by
  rw [residentMutantVF_apply, residentEquilibrium_apply, zero_add]
  have hkz : k * z_star ≠ 0 := mul_ne_zero hk hz
  field_simp [hr, hkz]
  ring

/-- Invasion eigenvalue `λ(c_res, c_m) = r * (c_m - c_res) + f(c_m) - f(c_res)` governing
rare mutant invasion at the resident equilibrium. -/
noncomputable def invasionEigenvalue (r : ℝ) (f : ℝ → ℝ) (c_res c_m : ℝ) : ℝ :=
  r * (c_m - c_res) + f c_m - f c_res

theorem invasionEigenvalue_def (r : ℝ) (f : ℝ → ℝ) (c_res c_m : ℝ) :
    invasionEigenvalue r f c_res c_m = r * (c_m - c_res) + f c_m - f c_res := by
  rfl

@[simp]
theorem invasionEigenvalue_apply (r : ℝ) (f : ℝ → ℝ) (c_res c_m : ℝ) :
    invasionEigenvalue r f c_res c_m = r * (c_m - c_res) + f c_m - f c_res := by
  rfl

theorem invasionEigenvalue_self (r : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    invasionEigenvalue r f c c = 0 := by
  simp [invasionEigenvalue_apply]

private noncomputable def proj1 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private noncomputable def proj2 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private noncomputable def proj3 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private noncomputable def invResourceFDeriv (k z : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (-((k * z) ^ 2)⁻¹ * k) • proj3

private theorem invResourceFDeriv_def (k z : ℝ) :
    invResourceFDeriv k z = (-((k * z) ^ 2)⁻¹ * k) • proj3 := by
  rfl

private noncomputable def quotResourceFDeriv (k x_res z : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (k * z)⁻¹ • (proj2 + proj1) + x_res • invResourceFDeriv k z

private noncomputable def invTotalFDeriv (x_res z : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  (-((z + x_res) ^ 2)⁻¹) • (proj3 + proj2 + proj1)

private theorem invTotalFDeriv_def (x_res z : ℝ) :
    invTotalFDeriv x_res z = (-((z + x_res) ^ 2)⁻¹) • (proj3 + proj2 + proj1) := by
  rfl

/-- Exact Fréchet derivative of `residentMutantVF r k γ e δ f c_res c_m` at a mutant-free
boundary point `(x_res, 0, z)`. -/
noncomputable def residentMutantBoundaryJacobian (r k e δ : ℝ) (f : ℝ → ℝ)
    (c_res c_m x_res z : ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  let d1 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (r * x_res) • (-(quotResourceFDeriv k x_res z)) +
      (r * (c_res - x_res / (k * z)) + f c_res) • proj1
  let d2 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (r * (c_m - x_res / (k * z)) + f c_m) • proj2
  let d3 : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    e • ((x_res * (1 - c_res)) • invTotalFDeriv x_res z +
      (z + x_res)⁻¹ • ((1 - c_res) • proj1 + (1 - c_m) • proj2)) - δ • proj3
  d1.prod (d2.prod d3)

/-- The mutant coordinate of `residentMutantBoundaryJacobian` acts purely by scalar
multiplication on the mutant perturbation `h.2.1`. -/
theorem residentMutantBoundaryJacobian_mutant_coord (r k e δ : ℝ) (f : ℝ → ℝ)
    (c_res c_m x_res z : ℝ) (h : ℝ × ℝ × ℝ) :
    (residentMutantBoundaryJacobian r k e δ f c_res c_m x_res z h).2.1 =
      (r * (c_m - x_res / (k * z)) + f c_m) * h.2.1 := by
  simp [residentMutantBoundaryJacobian, proj2]

/-- The mutant row of the boundary Jacobian decouples from resident and resource perturbations:
its action on `(h₁, 0, h₃)` is zero. -/
theorem residentMutantBoundaryJacobian_decouples (r k e δ : ℝ) (f : ℝ → ℝ)
    (c_res c_m x_res z h₁ h₃ : ℝ) :
    (residentMutantBoundaryJacobian r k e δ f c_res c_m x_res z (h₁, 0, h₃)).2.1 = 0 := by
  simp [residentMutantBoundaryJacobian_mutant_coord]

/-- The diagonal mutant entry of the boundary Jacobian on `(0, 1, 0)` equals
`r * (c_m - x_res / (k * z)) + f c_m`. -/
theorem residentMutantBoundaryJacobian_mutant_diag (r k e δ : ℝ) (f : ℝ → ℝ)
    (c_res c_m x_res z : ℝ) :
    (residentMutantBoundaryJacobian r k e δ f c_res c_m x_res z (0, 1, 0)).2.1 =
      r * (c_m - x_res / (k * z)) + f c_m := by
  simp [residentMutantBoundaryJacobian_mutant_coord]

/-- At the resident equilibrium `x_res = residentEquilibrium r k f c_res z`, the diagonal mutant
entry of the boundary Jacobian equals `invasionEigenvalue r f c_res c_m`. -/
theorem residentMutantBoundaryJacobian_mutant_diag_at_equilibrium {r k e δ : ℝ} {f : ℝ → ℝ}
    {c_res c_m z : ℝ} (hr : r ≠ 0) (hk : k ≠ 0) (hz : z ≠ 0) :
    (residentMutantBoundaryJacobian r k e δ f c_res c_m
      (residentEquilibrium r k f c_res z) z (0, 1, 0)).2.1 =
      invasionEigenvalue r f c_res c_m := by
  rw [residentMutantBoundaryJacobian_mutant_diag, residentEquilibrium_apply,
    invasionEigenvalue_apply]
  have hkz : k * z ≠ 0 := mul_ne_zero hk hz
  field_simp [hr, hkz]
  ring

private theorem hasFDerivAt_proj1 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.1) proj1 p :=
  hasFDerivAt_fst

private theorem hasFDerivAt_proj2 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.1) proj2 p :=
  hasFDerivAt_fst.comp p hasFDerivAt_snd

private theorem hasFDerivAt_proj3 (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.2) proj3 p :=
  hasFDerivAt_snd.comp p hasFDerivAt_snd

private theorem hasFDerivAt_quotResource {k x_res z : ℝ} (hk : k ≠ 0) (hz : z ≠ 0) :
    HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ (u.2.1 + u.1) / (k * u.2.2))
      (quotResourceFDeriv k x_res z) (x_res, 0, z) := by
  set p : ℝ × ℝ × ℝ := (x_res, 0, z)
  have hkz : k * z ≠ 0 := mul_ne_zero hk hz
  have hnum : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.1 + u.1) (proj2 + proj1) p :=
    (hasFDerivAt_proj2 p).add (hasFDerivAt_proj1 p)
  have hden : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ k * u.2.2) (k • proj3) p :=
    (hasFDerivAt_proj3 p).const_mul k
  have hinv : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ (k * u.2.2)⁻¹)
      (invResourceFDeriv k z) p := by
    have hcomp := (hasDerivAt_inv hkz).comp_hasFDerivAt p hden
    convert hcomp using 1
    · rfl
    · rw [invResourceFDeriv_def]
      ext <;> simp [mul_assoc]
  have hmul := hnum.mul hinv
  convert hmul using 1
  · ext u
    simp [div_eq_mul_inv]
  · ext <;> simp [quotResourceFDeriv, p, add_comm]

/-- `residentMutantVF` is Fréchet differentiable at every mutant-free boundary point `(x_res, 0, z)`
with `k ≠ 0`, `z ≠ 0`, and `z + x_res ≠ 0`, with derivative `residentMutantBoundaryJacobian`. -/
theorem hasFDerivAt_residentMutantVF {r k γ e δ : ℝ} {f : ℝ → ℝ} {c_res c_m x_res z : ℝ}
    (hk : k ≠ 0) (hz : z ≠ 0) (hzx : z + x_res ≠ 0) :
    HasFDerivAt (residentMutantVF r k γ e δ f c_res c_m)
      (residentMutantBoundaryJacobian r k e δ f c_res c_m x_res z) (x_res, 0, z) := by
  set p : ℝ × ℝ × ℝ := (x_res, 0, z)
  have hq := hasFDerivAt_quotResource (x_res := x_res) hk hz
  have h1 : HasFDerivAt
      (fun u : ℝ × ℝ × ℝ ↦ r * u.1 * (c_res - (u.2.1 + u.1) / (k * u.2.2)) + u.1 * f c_res)
      ((r * x_res) • (-(quotResourceFDeriv k x_res z)) +
        (r * (c_res - x_res / (k * z)) + f c_res) • proj1) p := by
    have hrx : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ r * u.1) (r • proj1) p :=
      (hasFDerivAt_proj1 p).const_mul r
    have hdiff : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ c_res - (u.2.1 + u.1) / (k * u.2.2))
        (-(quotResourceFDeriv k x_res z)) p := by
      convert (hasFDerivAt_const c_res p).sub hq using 1
      ext <;> simp
    have hm1 := hrx.mul hdiff
    have hm2 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.1 * f c_res) ((f c_res) • proj1) p :=
      (hasFDerivAt_proj1 p).mul_const (f c_res)
    convert hm1.add hm2 using 1
    ext <;> simp [p] <;> ring
  have h2 : HasFDerivAt
      (fun u : ℝ × ℝ × ℝ ↦ r * u.2.1 * (c_m - (u.2.1 + u.1) / (k * u.2.2)) + u.2.1 * f c_m)
      ((r * (c_m - x_res / (k * z)) + f c_m) • proj2) p := by
    have hg : HasFDerivAt
        (fun u : ℝ × ℝ × ℝ ↦ r * (c_m - (u.2.1 + u.1) / (k * u.2.2)) + f c_m)
        (r • (-(quotResourceFDeriv k x_res z))) p := by
      convert (((hasFDerivAt_const c_m p).sub hq).const_mul r).add
        (hasFDerivAt_const (f c_m) p) using 1
      ext <;> simp
    have hm := (hasFDerivAt_proj2 p).mul hg
    convert hm using 1
    · ext u
      simp [mul_add]
      ring
    · ext <;> simp [p]
  have h3 : HasFDerivAt
      (fun u : ℝ × ℝ × ℝ ↦
        γ + e * (u.1 * (1 - c_res) + u.2.1 * (1 - c_m)) / (u.2.2 + u.2.1 + u.1) - δ * u.2.2)
      (e • ((x_res * (1 - c_res)) • invTotalFDeriv x_res z +
        (z + x_res)⁻¹ • ((1 - c_res) • proj1 + (1 - c_m) • proj2)) - δ • proj3) p := by
    have hnum : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.1 * (1 - c_res) + u.2.1 * (1 - c_m))
        ((1 - c_res) • proj1 + (1 - c_m) • proj2) p :=
      ((hasFDerivAt_proj1 p).mul_const (1 - c_res)).add
        ((hasFDerivAt_proj2 p).mul_const (1 - c_m))
    have hden : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.2 + u.2.1 + u.1)
        (proj3 + proj2 + proj1) p :=
      ((hasFDerivAt_proj3 p).add (hasFDerivAt_proj2 p)).add (hasFDerivAt_proj1 p)
    have hden_p : p.2.2 + p.2.1 + p.1 ≠ 0 := by
      simpa [p] using hzx
    have hinv : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ (u.2.2 + u.2.1 + u.1)⁻¹)
        (invTotalFDeriv x_res z) p := by
      have hcomp := (hasDerivAt_inv hden_p).comp_hasFDerivAt p hden
      convert hcomp using 1
      · rfl
      · rw [invTotalFDeriv_def]
        ext <;> simp [p]
    have hfrac : HasFDerivAt
        (fun u : ℝ × ℝ × ℝ ↦ e * ((u.1 * (1 - c_res) + u.2.1 * (1 - c_m)) *
          (u.2.2 + u.2.1 + u.1)⁻¹))
        (e • ((x_res * (1 - c_res)) • invTotalFDeriv x_res z +
          (z + x_res)⁻¹ • ((1 - c_res) • proj1 + (1 - c_m) • proj2))) p := by
      convert (hnum.mul hinv).const_mul e using 1
      ext <;> simp [p]
    have hdecay : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ δ * u.2.2) (δ • proj3) p :=
      (hasFDerivAt_proj3 p).const_mul δ
    convert ((hasFDerivAt_const γ p).add hfrac).sub hdecay using 1
    · ext u
      simp [div_eq_mul_inv, mul_assoc]
    · ext <;> simp
  have hprod := h1.prodMk (h2.prodMk h3)
  convert hprod using 1
  · funext ⟨u₁, u₂, u₃⟩
    rw [residentMutantVF_apply]
  · dsimp [residentMutantBoundaryJacobian]

/-! ## Time-averaged invasion fitness and selection gradient -/

/-- Time-averaged invasion fitness `r(c_m, E_res) = r * (c_m - E_res) + f(c_m)` of a rare mutant
`c_m` in a resident environment with Cesàro mean resource ratio `E_res`. -/
noncomputable def invasionFitness (r : ℝ) (f : ℝ → ℝ) (E_res c_m : ℝ) : ℝ :=
  r * (c_m - E_res) + f c_m

theorem invasionFitness_def (r : ℝ) (f : ℝ → ℝ) (E_res c_m : ℝ) :
    invasionFitness r f E_res c_m = r * (c_m - E_res) + f c_m := by
  rfl

@[simp]
theorem invasionFitness_apply (r : ℝ) (f : ℝ → ℝ) (E_res c_m : ℝ) :
    invasionFitness r f E_res c_m = r * (c_m - E_res) + f c_m := by
  rfl

/-- At a steady resident equilibrium `x_res* = residentEquilibrium r k f c_res z`, the invasion
fitness `invasionFitness r f (x_res* / (k * z)) c_m` coincides with `invasionEigenvalue`. -/
theorem invasionFitness_eq_invasionEigenvalue {r k : ℝ} {f : ℝ → ℝ} {c_res c_m z : ℝ}
    (hr : r ≠ 0) (hk : k ≠ 0) (hz : z ≠ 0) :
    invasionFitness r f (residentEquilibrium r k f c_res z / (k * z)) c_m =
      invasionEigenvalue r f c_res c_m := by
  rw [invasionFitness_apply, residentEquilibrium_apply, invasionEigenvalue_apply]
  have hkz : k * z ≠ 0 := mul_ne_zero hk hz
  field_simp [hr, hkz]
  ring

/-- Cesàro time-average convergence of the per-capita mutant growth rate to `invasionFitness`. -/
theorem tendsto_cesaroInvasionFitness {r k E_res c_m : ℝ} {f : ℝ → ℝ} {x_res z : ℝ → ℝ}
    (hint : ∀ᶠ T in atTop, IntervalIntegrable (fun t ↦ x_res t / (k * z t)) volume 0 T)
    (hlim : Tendsto (fun T ↦ (1 / T) * ∫ t in (0 : ℝ)..T, x_res t / (k * z t)) atTop (𝓝 E_res)) :
    Tendsto (fun T ↦ (1 / T) * ∫ t in (0 : ℝ)..T, (r * (c_m - x_res t / (k * z t)) + f c_m))
      atTop (𝓝 (invasionFitness r f E_res c_m)) := by
  have h_ev :
      (fun T ↦ (1 / T) * ∫ t in (0 : ℝ)..T, (r * (c_m - x_res t / (k * z t)) + f c_m)) =ᶠ[atTop]
        fun T ↦ (r * c_m + f c_m) - r * ((1 / T) * ∫ t in (0 : ℝ)..T, x_res t / (k * z t)) := by
    filter_upwards [hint, eventually_gt_atTop (0 : ℝ)] with T hT hTpos
    have hsplit : (fun t ↦ r * (c_m - x_res t / (k * z t)) + f c_m) =
        fun t ↦ (r * c_m + f c_m) - r * (x_res t / (k * z t)) := by
      ext t
      ring
    rw [hsplit, intervalIntegral.integral_sub intervalIntegrable_const
      (hT.const_mul r), intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp only [sub_zero, smul_eq_mul]
    field_simp [hTpos.ne']
  rw [tendsto_congr' h_ev, invasionFitness_apply]
  have hlim' : Tendsto
      (fun T ↦ (r * c_m + f c_m) - r * ((1 / T) * ∫ t in (0 : ℝ)..T, x_res t / (k * z t)))
      atTop (𝓝 ((r * c_m + f c_m) - r * E_res)) :=
    tendsto_const_nhds.sub (hlim.const_mul r)
  convert hlim' using 2
  ring

/-- Adaptive dynamics selection gradient `D(c) = r + f'(c)`. -/
noncomputable def selectionGradient (r : ℝ) (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  r + deriv f c

theorem selectionGradient_def (r : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    selectionGradient r f c = r + deriv f c := by
  rfl

@[simp]
theorem selectionGradient_apply (r : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    selectionGradient r f c = r + deriv f c := by
  rfl

/-- Derivative of `invasionFitness r f E_res` at `c` when `HasDerivAt f f' c`. -/
theorem hasDerivAt_invasionFitness (r : ℝ) {f : ℝ → ℝ} {f' c : ℝ} (E_res : ℝ)
    (hf : HasDerivAt f f' c) :
    HasDerivAt (invasionFitness r f E_res) (r + f') c := by
  have h1 : HasDerivAt (fun x ↦ r * (x - E_res)) r c := by
    simpa using ((hasDerivAt_id c).sub_const E_res).const_mul r
  convert h1.add hf using 1
  ext x
  simp [invasionFitness_apply]

/-- The derivative of `invasionFitness r f E_res` with respect to mutant trait `c` equals
`selectionGradient r f c` whenever `f` is differentiable at `c`. -/
theorem deriv_invasionFitness_eq_selectionGradient (r : ℝ) {f : ℝ → ℝ} {c : ℝ} (E_res : ℝ)
    (hf : DifferentiableAt ℝ f c) :
    deriv (invasionFitness r f E_res) c = selectionGradient r f c := by
  rw [(hasDerivAt_invasionFitness r E_res hf.hasDerivAt).deriv, selectionGradient_apply]

/-- Derivative of `invasionEigenvalue r f c_res` at `c` when `HasDerivAt f f' c`. -/
theorem hasDerivAt_invasionEigenvalue (r : ℝ) {f : ℝ → ℝ} {f' c : ℝ} (c_res : ℝ)
    (hf : HasDerivAt f f' c) :
    HasDerivAt (invasionEigenvalue r f c_res) (r + f') c := by
  have h1 : HasDerivAt (fun x ↦ r * (x - c_res)) r c := by
    simpa using ((hasDerivAt_id c).sub_const c_res).const_mul r
  convert (h1.add hf).sub_const (f c_res) using 1
  ext x
  simp [invasionEigenvalue_apply]

/-- The derivative of `invasionEigenvalue r f c_res` with respect to mutant trait `c` equals
`selectionGradient r f c` whenever `f` is differentiable at `c`. -/
theorem deriv_invasionEigenvalue_eq_selectionGradient (r : ℝ) {f : ℝ → ℝ} {c : ℝ} (c_res : ℝ)
    (hf : DifferentiableAt ℝ f c) :
    deriv (invasionEigenvalue r f c_res) c = selectionGradient r f c := by
  rw [(hasDerivAt_invasionEigenvalue r c_res hf.hasDerivAt).deriv, selectionGradient_apply]

/-- An evolutionarily singular strategy `cStar` satisfies `selectionGradient r f cStar = 0`. -/
def IsSingularStrategy (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) : Prop :=
  selectionGradient r f cStar = 0

theorem isSingularStrategy_def (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) :
    IsSingularStrategy r f cStar ↔ selectionGradient r f cStar = 0 := by
  rfl

@[simp]
theorem isSingularStrategy_iff (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) :
    IsSingularStrategy r f cStar ↔ selectionGradient r f cStar = 0 := by
  rfl

/-- Local evolutionary stability (ESS): no nearby mutant `c_m` has positive invasion eigenvalue
against resident `cStar`. -/
def IsLocallyEvolutionarilyStable (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) : Prop :=
  ∀ᶠ c_m in 𝓝 cStar, invasionEigenvalue r f cStar c_m ≤ 0

theorem isLocallyEvolutionarilyStable_def (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) :
    IsLocallyEvolutionarilyStable r f cStar ↔
      ∀ᶠ c_m in 𝓝 cStar, invasionEigenvalue r f cStar c_m ≤ 0 := by
  rfl

/-- Convergence stability: the selection gradient has strictly negative derivative at `cStar`. -/
def IsConvergenceStable (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) : Prop :=
  deriv (selectionGradient r f) cStar < 0

theorem isConvergenceStable_def (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) :
    IsConvergenceStable r f cStar ↔ deriv (selectionGradient r f) cStar < 0 := by
  rfl

@[simp]
theorem isConvergenceStable_iff (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) :
    IsConvergenceStable r f cStar ↔ deriv (selectionGradient r f) cStar < 0 := by
  rfl

/-- Convergence instability (repellor): the selection gradient has strictly positive derivative
at `cStar`. -/
def IsConvergenceUnstable (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) : Prop :=
  0 < deriv (selectionGradient r f) cStar

theorem isConvergenceUnstable_def (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) :
    IsConvergenceUnstable r f cStar ↔ 0 < deriv (selectionGradient r f) cStar := by
  rfl

@[simp]
theorem isConvergenceUnstable_iff (r : ℝ) (f : ℝ → ℝ) (cStar : ℝ) :
    IsConvergenceUnstable r f cStar ↔ 0 < deriv (selectionGradient r f) cStar := by
  rfl

/-! ## Case 1: Moderate punishment `punishModerate a` -/

/-- Explicit selection gradient `D₁(c) = r - 2 * a / (1 + c)^2` for moderate punishment. -/
theorem selectionGradient_punishModerate (r a : ℝ) {c : ℝ} (hc : 1 + c ≠ 0) :
    selectionGradient r (punishModerate a) c = r - 2 * a / (1 + c) ^ 2 := by
  rw [selectionGradient_apply, (hasDerivAt_punishModerate a hc).deriv]
  ring

/-- For `c ≥ 0`, `D₁(c) > 0` if and only if `a < (r / 2) * (1 + c)^2`. -/
theorem selectionGradient_punishModerate_pos_iff {r a c : ℝ} (hc : 0 ≤ c) :
    0 < selectionGradient r (punishModerate a) c ↔ a < (r / 2) * (1 + c) ^ 2 := by
  have h1c : 0 < 1 + c := by linarith
  have hsq : 0 < (1 + c) ^ 2 := sq_pos_of_pos h1c
  rw [selectionGradient_punishModerate r a h1c.ne', sub_pos, div_lt_iff₀ hsq]
  constructor <;> intro h <;> linarith

/-- Factored invasion eigenvalue for moderate punishment `punishModerate a`. -/
theorem invasionEigenvalue_punishModerate_eq (r a : ℝ) {c_res c_m : ℝ}
    (hm : 1 + c_m ≠ 0) (hr : 1 + c_res ≠ 0) :
    invasionEigenvalue r (punishModerate a) c_res c_m =
      (c_m - c_res) * (r - 2 * a / ((1 + c_m) * (1 + c_res))) := by
  rw [invasionEigenvalue_apply, punishModerate_apply, punishModerate_apply]
  field_simp [hm, hr]
  ring

/-- Singular strategy `c₁* = √(2 * a / r) - 1` for moderate punishment. -/
noncomputable def c1Star (a r : ℝ) : ℝ :=
  Real.sqrt (2 * a / r) - 1

theorem c1Star_def (a r : ℝ) :
    c1Star a r = Real.sqrt (2 * a / r) - 1 := by
  rfl

@[simp]
theorem c1Star_apply (a r : ℝ) :
    c1Star a r = Real.sqrt (2 * a / r) - 1 := by
  rfl

private theorem one_add_c1Star_sq {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    (1 + c1Star a r) ^ 2 = 2 * a / r := by
  rw [c1Star_apply]
  have harg : 0 ≤ 2 * a / r := div_nonneg (mul_nonneg (by norm_num) ha) hr.le
  have hsum : 1 + (Real.sqrt (2 * a / r) - 1) = Real.sqrt (2 * a / r) := by ring
  rw [hsum, Real.sq_sqrt harg]

private theorem one_add_c1Star_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < 1 + c1Star a r := by
  rw [c1Star_apply]
  have harg : 0 < 2 * a / r := div_pos (mul_pos (by norm_num) ha) hr
  have hsum : 1 + (Real.sqrt (2 * a / r) - 1) = Real.sqrt (2 * a / r) := by ring
  rw [hsum]
  exact Real.sqrt_pos.mpr harg

/-- For `r > 0`, the singular strategy `c1Star a r` is strictly positive if and only
if `r < 2 * a`. -/
theorem c1Star_pos_iff {a r : ℝ} (hr : 0 < r) :
    0 < c1Star a r ↔ r < 2 * a := by
  rw [c1Star_apply, sub_pos, Real.lt_sqrt (by norm_num), one_pow, lt_div_iff₀ hr, one_mul]

/-- `c1Star a r` is an evolutionarily singular strategy for moderate punishment when `a, r > 0`. -/
theorem isSingularStrategy_c1Star {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsSingularStrategy r (punishModerate a) (c1Star a r) := by
  have h1c := one_add_c1Star_pos ha hr
  rw [isSingularStrategy_iff, selectionGradient_punishModerate r a h1c.ne',
    one_add_c1Star_sq ha.le hr]
  field_simp [hr.ne', ha.ne']
  ring

/-- Exact quadratic numerator of `invasionEigenvalue` at the singular strategy `c1Star a r`. -/
theorem invasionEigenvalue_punishModerate_c1Star {a r c_m : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hm : 1 + c_m ≠ 0) :
    invasionEigenvalue r (punishModerate a) (c1Star a r) c_m =
      r * (c_m - c1Star a r) ^ 2 / (1 + c_m) := by
  have h1c := one_add_c1Star_pos ha hr
  have hsq := one_add_c1Star_sq ha.le hr
  rw [invasionEigenvalue_punishModerate_eq r a hm h1c.ne']
  have h2a : 2 * a = r * (1 + c1Star a r) ^ 2 := by
    rw [hsq]
    field_simp [hr.ne']
  rw [h2a]
  field_simp [hm, h1c.ne']
  ring

/-- Every distinct nonnegative mutant `c_m ≠ c1Star a r` strictly invades a resident at
`c1Star a r`. -/
theorem invasionEigenvalue_punishModerate_c1Star_pos {a r c_m : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hm : 0 ≤ c_m) (hne : c_m ≠ c1Star a r) :
    0 < invasionEigenvalue r (punishModerate a) (c1Star a r) c_m := by
  have h1m : 0 < 1 + c_m := by linarith
  rw [invasionEigenvalue_punishModerate_c1Star ha hr h1m.ne']
  exact div_pos (mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) h1m

/-- `c1Star a r` is not locally evolutionarily stable under moderate punishment. -/
theorem not_isLocallyEvolutionarilyStable_c1Star {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ¬ IsLocallyEvolutionarilyStable r (punishModerate a) (c1Star a r) := by
  intro hess
  have h1c := one_add_c1Star_pos ha hr
  rw [isLocallyEvolutionarilyStable_def, Metric.eventually_nhds_iff] at hess
  obtain ⟨δ, hδ, hball⟩ := hess
  set c_m := c1Star a r + δ / 2
  have hc_def : c_m = c1Star a r + δ / 2 := rfl
  have hdist : dist c_m (c1Star a r) < δ := by
    rw [Real.dist_eq, show c_m - c1Star a r = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    linarith
  have hne : c_m ≠ c1Star a r := by
    intro heq
    linarith
  have h1m : 0 < 1 + c_m := by linarith
  have hval : 0 < invasionEigenvalue r (punishModerate a) (c1Star a r) c_m := by
    rw [invasionEigenvalue_punishModerate_c1Star ha hr h1m.ne']
    exact div_pos (mul_pos hr (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) h1m
  linarith [hball hdist]

/-- For `0 ≤ c < c1Star a r`, the moderate-punishment selection gradient `D₁(c)` is negative. -/
theorem selectionGradient_punishModerate_neg_of_lt_c1Star {a r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc0 : 0 ≤ c) (hc1 : c < c1Star a r) :
    selectionGradient r (punishModerate a) c < 0 := by
  have h1c : 0 < 1 + c := by linarith
  have h1s : 1 + c < 1 + c1Star a r := by linarith
  have hsq_lt : (1 + c) ^ 2 < 2 * a / r := by
    rw [← one_add_c1Star_sq ha.le hr]
    exact sq_lt_sq.mpr (by rw [abs_of_pos h1c, abs_of_pos (one_add_c1Star_pos ha hr)]; exact h1s)
  rw [selectionGradient_punishModerate r a h1c.ne', sub_lt_zero, lt_div_iff₀ (sq_pos_of_pos h1c)]
  have hmul : r * (1 + c) ^ 2 < 2 * a := by
    have htmp := (lt_div_iff₀ hr).mp hsq_lt
    linarith
  linarith

/-- For `c > c1Star a r`, the moderate-punishment selection gradient `D₁(c)` is positive. -/
theorem selectionGradient_punishModerate_pos_of_gt_c1Star {a r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc1 : c1Star a r < c) :
    0 < selectionGradient r (punishModerate a) c := by
  have h1s := one_add_c1Star_pos ha hr
  have h1c : 0 < 1 + c := by linarith
  have hsq_gt : 2 * a / r < (1 + c) ^ 2 := by
    rw [← one_add_c1Star_sq ha.le hr]
    exact sq_lt_sq.mpr (by rw [abs_of_pos h1s, abs_of_pos h1c]; linarith)
  rw [selectionGradient_punishModerate r a h1c.ne', sub_pos, div_lt_iff₀ (sq_pos_of_pos h1c)]
  have hmul : 2 * a < r * (1 + c) ^ 2 := by
    have htmp := (div_lt_iff₀ hr).mp hsq_gt
    linarith
  linarith

/-- Derivative of the selection gradient `D₁(c)` away from `c = -1`. -/
theorem deriv_selectionGradient_punishModerate (r a : ℝ) {c : ℝ} (hc : 1 + c ≠ 0) :
    deriv (selectionGradient r (punishModerate a)) c = 4 * a / (1 + c) ^ 3 := by
  have hopen : ∀ᶠ x in 𝓝 c, 1 + x ≠ 0 :=
    (continuous_const.add continuous_id).isOpen_preimage _ isOpen_ne |>.mem_nhds hc
  have hev : selectionGradient r (punishModerate a) =ᶠ[𝓝 c] fun x ↦ r - 2 * a / (1 + x) ^ 2 := by
    filter_upwards [hopen] with x hx
    exact selectionGradient_punishModerate r a hx
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + c) ^ 1 * 1) c :=
    ((hasDerivAt_id c).const_add (1 : ℝ)).pow 2
  have hinv : HasDerivAt (fun x : ℝ ↦ r - 2 * a * ((1 + x) ^ 2)⁻¹)
      (4 * a / (1 + c) ^ 3) c := by
    have h1 := ((hden.inv (pow_ne_zero 2 hc)).const_mul (2 * a)).const_sub r
    convert h1 using 1
    field_simp [hc]
    ring
  have hd : HasDerivAt (selectionGradient r (punishModerate a)) (4 * a / (1 + c) ^ 3) c := by
    refine hinv.congr_of_eventuallyEq (hev.trans ?_)
    exact Filter.Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv]
  exact hd.deriv

/-- `c1Star a r` is convergence unstable (`0 < D₁'(c₁*)`) for all `a, r > 0`. -/
theorem isConvergenceUnstable_c1Star {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsConvergenceUnstable r (punishModerate a) (c1Star a r) := by
  have h1c := one_add_c1Star_pos ha hr
  rw [isConvergenceUnstable_iff, deriv_selectionGradient_punishModerate r a h1c.ne']
  exact div_pos (mul_pos (by norm_num) ha) (pow_pos h1c 3)

/-- Unbounded invasion under moderate punishment: for every nonnegative resident `c_res`,
sufficiently aggressive mutants `c_m > max c_res (2 * a / (r * (1 + c_res)) - 1)` always invade. -/
theorem invasionEigenvalue_punishModerate_pos_of_large_mutant {r a c_res : ℝ}
    (hc : 0 ≤ c_res) (hr : 0 < r) :
    ∀ c_m > max c_res (2 * a / (r * (1 + c_res)) - 1),
      0 < invasionEigenvalue r (punishModerate a) c_res c_m := by
  intro c_m hcm
  have hgt_res : c_res < c_m := lt_of_le_of_lt (le_max_left _ _) hcm
  have hgt_thr : 2 * a / (r * (1 + c_res)) - 1 < c_m := lt_of_le_of_lt (le_max_right _ _) hcm
  have h1r : 0 < 1 + c_res := by linarith
  have h1m : 0 < 1 + c_m := by linarith
  have hden : 0 < (1 + c_m) * (1 + c_res) := mul_pos h1m h1r
  have hr1r : 0 < r * (1 + c_res) := mul_pos hr h1r
  have hdiv : 2 * a / (r * (1 + c_res)) < 1 + c_m := by linarith
  have hmul : 2 * a < r * (1 + c_res) * (1 + c_m) := by
    have htmp := (div_lt_iff₀ hr1r).mp hdiv
    linarith
  have hfac : 0 < r - 2 * a / ((1 + c_m) * (1 + c_res)) := by
    rw [sub_pos, div_lt_iff₀ hden]
    linarith [mul_comm (1 + c_m) (1 + c_res), mul_assoc r (1 + c_res) (1 + c_m)]
  rw [invasionEigenvalue_punishModerate_eq r a h1m.ne' h1r.ne']
  exact mul_pos (sub_pos.mpr hgt_res) hfac

/-! ## Case 2: Severe punishment / generous reward `punishSevere a` -/

/-- Explicit selection gradient `D₂(c) = r - 3 * a * (1 - c)^2` for severe punishment. -/
theorem selectionGradient_punishSevere (r a c : ℝ) :
    selectionGradient r (punishSevere a) c = r - 3 * a * (1 - c) ^ 2 := by
  rw [selectionGradient_apply, (hasDerivAt_punishSevere a c).deriv]
  ring

/-- For `a > 0` and `r > 0`, `D₂(c) > 0` if and only if `c` lies strictly inside the open
interval `(1 - √(r / (3 * a)), 1 + √(r / (3 * a)))`. -/
theorem selectionGradient_punishSevere_pos_iff {r a c : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < selectionGradient r (punishSevere a) c ↔
      1 - Real.sqrt (r / (3 * a)) < c ∧ c < 1 + Real.sqrt (r / (3 * a)) := by
  set s := Real.sqrt (r / (3 * a))
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = r / (3 * a) := Real.sq_sqrt (div_nonneg hr.le h3a.le)
  rw [selectionGradient_punishSevere, sub_pos]
  have hiff : 3 * a * (1 - c) ^ 2 < r ↔ (1 - c) ^ 2 < s ^ 2 := by
    rw [hs_sq, lt_div_iff₀ h3a, mul_comm]
  rw [hiff, sq_lt_sq, abs_of_nonneg hs_nonneg, abs_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Factored invasion eigenvalue for severe punishment `punishSevere a`. -/
theorem invasionEigenvalue_punishSevere_eq (r a c_res c_m : ℝ) :
    invasionEigenvalue r (punishSevere a) c_res c_m =
      (c_m - c_res) * (r - a * ((1 - c_m) ^ 2 + (1 - c_m) * (1 - c_res) + (1 - c_res) ^ 2)) := by
  rw [invasionEigenvalue_apply, punishSevere_apply, punishSevere_apply]
  ring

/-- Global upper-bound protection under severe punishment: for any `a > 0`, `r > 0`, and any
resident `c_res`, all mutants `c_m > max c_res (1 + √(4 * r / (3 * a)))` fail to invade. -/
theorem invasionEigenvalue_punishSevere_neg_of_large_mutant {r a : ℝ} (ha : 0 < a) (hr : 0 < r)
    (c_res : ℝ) :
    ∀ c_m > max c_res (1 + Real.sqrt (4 * r / (3 * a))),
      invasionEigenvalue r (punishSevere a) c_res c_m < 0 := by
  intro c_m hcm
  have hgt_res : c_res < c_m := lt_of_le_of_lt (le_max_left _ _) hcm
  have hgt_thr : 1 + Real.sqrt (4 * r / (3 * a)) < c_m := lt_of_le_of_lt (le_max_right _ _) hcm
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  have hs_nonneg : 0 ≤ Real.sqrt (4 * r / (3 * a)) := Real.sqrt_nonneg _
  have hdiff : Real.sqrt (4 * r / (3 * a)) < c_m - 1 := by linarith
  have hsq_gt : 4 * r / (3 * a) < (c_m - 1) ^ 2 := by
    have hsq : Real.sqrt (4 * r / (3 * a)) ^ 2 < (c_m - 1) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hs_nonneg, abs_of_pos (by linarith)]; exact hdiff)
    rwa [Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) hr.le) h3a.le)] at hsq
  have hquad : (3 / 4 : ℝ) * (c_m - 1) ^ 2 ≤
      (1 - c_m) ^ 2 + (1 - c_m) * (1 - c_res) + (1 - c_res) ^ 2 := by
    nlinarith [sq_nonneg ((1 - c_m) / 2 + (1 - c_res))]
  have h4r : 4 * r < 3 * a * (c_m - 1) ^ 2 := by
    have htmp := (div_lt_iff₀ h3a).mp hsq_gt
    linarith
  have hfac : r - a * ((1 - c_m) ^ 2 + (1 - c_m) * (1 - c_res) + (1 - c_res) ^ 2) < 0 := by
    nlinarith
  rw [invasionEigenvalue_punishSevere_eq]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt_res) hfac

/-- Under severe punishment (`a > 0`), the invasion eigenvalue diverges to `-∞` as `c_m → ∞`. -/
theorem tendsto_invasionEigenvalue_punishSevere_atBot {r a : ℝ} (ha : 0 < a) (c_res : ℝ) :
    Tendsto (fun c_m ↦ invasionEigenvalue r (punishSevere a) c_res c_m) atTop atBot := by
  have h_eq : (fun c_m ↦ invasionEigenvalue r (punishSevere a) c_res c_m) =
      fun c_m ↦ (c_m - c_res) *
        (r - a * ((1 - c_m) ^ 2 + (1 - c_m) * (1 - c_res) + (1 - c_res) ^ 2)) := by
    ext c_m
    exact invasionEigenvalue_punishSevere_eq r a c_res c_m
  rw [h_eq]
  have h1 : Tendsto (fun c_m : ℝ ↦ c_m - c_res) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun c_m : ℝ ↦ (c_m - 1) ^ 2) atTop atTop := by
    have hsub : Tendsto (fun c_m : ℝ ↦ c_m - 1) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    simpa [sq] using hsub.atTop_mul_atTop₀ hsub
  have hquad_lim : Tendsto
      (fun c_m : ℝ ↦ (1 - c_m) ^ 2 + (1 - c_m) * (1 - c_res) + (1 - c_res) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun c_m ↦ ?_) (hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 4))
    nlinarith [sq_nonneg ((1 - c_m) / 2 + (1 - c_res))]
  have h2 : Tendsto
      (fun c_m : ℝ ↦ r - a * ((1 - c_m) ^ 2 + (1 - c_m) * (1 - c_res) + (1 - c_res) ^ 2))
      atTop atBot := by
    have hneg : Tendsto
        (fun c_m : ℝ ↦ (-a) * ((1 - c_m) ^ 2 + (1 - c_m) * (1 - c_res) + (1 - c_res) ^ 2))
        atTop atBot :=
      hquad_lim.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)
    have hadd : Tendsto
        (fun c_m : ℝ ↦ (-a) * ((1 - c_m) ^ 2 + (1 - c_m) * (1 - c_res) + (1 - c_res) ^ 2) + r)
        atTop atBot :=
      hneg.atBot_add tendsto_const_nhds
    convert hadd using 1
    ext c_m
    ring
  exact h1.atTop_mul_atBot₀ h2

/-- Lower singular strategy `c₂⁻ = 1 - √(r / (3 * a))` for severe punishment. -/
noncomputable def c2Minus (a r : ℝ) : ℝ :=
  1 - Real.sqrt (r / (3 * a))

theorem c2Minus_def (a r : ℝ) :
    c2Minus a r = 1 - Real.sqrt (r / (3 * a)) := by
  rfl

@[simp]
theorem c2Minus_apply (a r : ℝ) :
    c2Minus a r = 1 - Real.sqrt (r / (3 * a)) := by
  rfl

/-- Upper singular strategy `c₂⁺ = 1 + √(r / (3 * a))` for severe punishment. -/
noncomputable def c2Plus (a r : ℝ) : ℝ :=
  1 + Real.sqrt (r / (3 * a))

theorem c2Plus_def (a r : ℝ) :
    c2Plus a r = 1 + Real.sqrt (r / (3 * a)) := by
  rfl

@[simp]
theorem c2Plus_apply (a r : ℝ) :
    c2Plus a r = 1 + Real.sqrt (r / (3 * a)) := by
  rfl

/-- For `a > 0`, `c2Minus a r > 0` if and only if `r < 3 * a`. -/
theorem c2Minus_pos_iff {a r : ℝ} (ha : 0 < a) :
    0 < c2Minus a r ↔ r < 3 * a := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  rw [c2Minus_apply, sub_pos, Real.sqrt_lt' (by norm_num), one_pow, div_lt_iff₀ h3a, one_mul]

/-- `c2Plus a r` is always strictly positive for `a ≥ 0` and `r ≥ 0`. -/
theorem c2Plus_pos {a r : ℝ} :
    0 < c2Plus a r := by
  rw [c2Plus_apply]
  linarith [Real.sqrt_nonneg (r / (3 * a))]

/-- `c2Minus a r` is an evolutionarily singular strategy for severe punishment
(`a > 0`, `r ≥ 0`). -/
theorem isSingularStrategy_c2Minus {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    IsSingularStrategy r (punishSevere a) (c2Minus a r) := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  rw [isSingularStrategy_iff, selectionGradient_punishSevere, c2Minus_apply]
  have h1 : 1 - (1 - Real.sqrt (r / (3 * a))) = Real.sqrt (r / (3 * a)) := by ring
  rw [h1, Real.sq_sqrt (div_nonneg hr h3a.le)]
  field_simp [h3a.ne']
  ring

/-- `c2Plus a r` is an evolutionarily singular strategy for severe punishment
(`a > 0`, `r ≥ 0`). -/
theorem isSingularStrategy_c2Plus {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    IsSingularStrategy r (punishSevere a) (c2Plus a r) := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  rw [isSingularStrategy_iff, selectionGradient_punishSevere, c2Plus_apply]
  have h1 : 1 - (1 + Real.sqrt (r / (3 * a))) = -Real.sqrt (r / (3 * a)) := by ring
  rw [h1, neg_sq, Real.sq_sqrt (div_nonneg hr h3a.le)]
  field_simp [h3a.ne']
  ring

/-- Exact cubic factorization of `invasionEigenvalue` at the upper singular strategy
`c2Plus a r`. -/
theorem invasionEigenvalue_punishSevere_c2Plus {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (c_m : ℝ) :
    invasionEigenvalue r (punishSevere a) (c2Plus a r) c_m =
      -a * (c_m - c2Plus a r) ^ 2 * (c_m - (1 - 2 * Real.sqrt (r / (3 * a)))) := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  set s := Real.sqrt (r / (3 * a))
  have hs_sq : s ^ 2 = r / (3 * a) := Real.sq_sqrt (div_nonneg hr h3a.le)
  have hr_eq : r = 3 * a * s ^ 2 := by
    rw [hs_sq]
    field_simp [h3a.ne']
  rw [invasionEigenvalue_punishSevere_eq, c2Plus_apply]
  change (c_m - (1 + s)) *
    (r - a * ((1 - c_m) ^ 2 + (1 - c_m) * (1 - (1 + s)) + (1 - (1 + s)) ^ 2)) =
    -a * (c_m - (1 + s)) ^ 2 * (c_m - (1 - 2 * s))
  rw [hr_eq]
  ring

/-- For all `c_m ≥ 1 - 2 * √(r / (3 * a))`, no mutant invades a resident at `c2Plus a r`. -/
theorem invasionEigenvalue_punishSevere_c2Plus_nonpos {a r c_m : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hc : 1 - 2 * Real.sqrt (r / (3 * a)) ≤ c_m) :
    invasionEigenvalue r (punishSevere a) (c2Plus a r) c_m ≤ 0 := by
  rw [invasionEigenvalue_punishSevere_c2Plus ha hr]
  have hnonpos : -a * (c_m - c2Plus a r) ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg hnonpos (sub_nonneg.mpr hc)

/-- The upper singular strategy `c2Plus a r` is locally evolutionarily stable for `a, r > 0`. -/
theorem isLocallyEvolutionarilyStable_c2Plus {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsLocallyEvolutionarilyStable r (punishSevere a) (c2Plus a r) := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  have hs_pos : 0 < Real.sqrt (r / (3 * a)) := Real.sqrt_pos.mpr (div_pos hr h3a)
  have hlt : 1 - 2 * Real.sqrt (r / (3 * a)) < c2Plus a r := by
    rw [c2Plus_apply]
    linarith
  filter_upwards [eventually_gt_nhds hlt] with c_m hcm
  exact invasionEigenvalue_punishSevere_c2Plus_nonpos ha hr.le hcm.le

/-- Exact cubic factorization of `invasionEigenvalue` at the lower singular strategy
`c2Minus a r`. -/
theorem invasionEigenvalue_punishSevere_c2Minus {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (c_m : ℝ) :
    invasionEigenvalue r (punishSevere a) (c2Minus a r) c_m =
      -a * (c_m - c2Minus a r) ^ 2 * (c_m - (1 + 2 * Real.sqrt (r / (3 * a)))) := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  set s := Real.sqrt (r / (3 * a))
  have hs_sq : s ^ 2 = r / (3 * a) := Real.sq_sqrt (div_nonneg hr h3a.le)
  have hr_eq : r = 3 * a * s ^ 2 := by
    rw [hs_sq]
    field_simp [h3a.ne']
  rw [invasionEigenvalue_punishSevere_eq, c2Minus_apply]
  change (c_m - (1 - s)) *
    (r - a * ((1 - c_m) ^ 2 + (1 - c_m) * (1 - (1 - s)) + (1 - (1 - s)) ^ 2)) =
    -a * (c_m - (1 - s)) ^ 2 * (c_m - (1 + 2 * s))
  rw [hr_eq]
  ring

/-- The lower singular strategy `c2Minus a r` is locally evolutionarily unstable for `a, r > 0`. -/
theorem not_isLocallyEvolutionarilyStable_c2Minus {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ¬ IsLocallyEvolutionarilyStable r (punishSevere a) (c2Minus a r) := by
  intro hess
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  have hs_pos : 0 < Real.sqrt (r / (3 * a)) := Real.sqrt_pos.mpr (div_pos hr h3a)
  rw [isLocallyEvolutionarilyStable_def, Metric.eventually_nhds_iff] at hess
  obtain ⟨δ, hδ, hball⟩ := hess
  set ε := min (δ / 2) (Real.sqrt (r / (3 * a)))
  have hε_pos : 0 < ε := lt_min (half_pos hδ) hs_pos
  set c_m := c2Minus a r + ε
  have hdist : dist c_m (c2Minus a r) < δ := by
    rw [Real.dist_eq, show c_m - c2Minus a r = ε by ring, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hne : c_m ≠ c2Minus a r := by
    intro heq
    linarith
  have hc_ub : c_m < 1 + 2 * Real.sqrt (r / (3 * a)) := by
    have hε_le : ε ≤ Real.sqrt (r / (3 * a)) := min_le_right _ _
    have hdef : c2Minus a r = 1 - Real.sqrt (r / (3 * a)) := c2Minus_apply a r
    linarith
  have hval : 0 < invasionEigenvalue r (punishSevere a) (c2Minus a r) c_m := by
    rw [invasionEigenvalue_punishSevere_c2Minus ha hr.le]
    have hneg1 : -a * (c_m - c2Minus a r) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    exact mul_pos_of_neg_of_neg hneg1 (sub_neg.mpr hc_ub)
  linarith [hball hdist]

/-- Derivative of the severe-punishment selection gradient `D₂(c)`. -/
theorem deriv_selectionGradient_punishSevere (r a c : ℝ) :
    deriv (selectionGradient r (punishSevere a)) c = 6 * a * (1 - c) := by
  have h_eq : selectionGradient r (punishSevere a) = fun x ↦ r - 3 * a * (1 - x) ^ 2 := by
    ext x
    exact selectionGradient_punishSevere r a x
  rw [h_eq]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) c :=
    (hasDerivAt_id c).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - c) ^ 1 * (-1)) c :=
    h1.pow 2
  have hd : HasDerivAt (fun x : ℝ ↦ r - 3 * a * (1 - x) ^ 2) (6 * a * (1 - c)) c := by
    convert (h2.const_mul (3 * a)).const_sub r using 1
    ring
  exact hd.deriv

/-- The upper singular strategy `c2Plus a r` is convergence stable (`D₂'(c₂⁺) < 0`)
for `a, r > 0`. -/
theorem isConvergenceStable_c2Plus {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsConvergenceStable r (punishSevere a) (c2Plus a r) := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  have hs_pos : 0 < Real.sqrt (r / (3 * a)) := Real.sqrt_pos.mpr (div_pos hr h3a)
  rw [isConvergenceStable_iff, deriv_selectionGradient_punishSevere, c2Plus_apply]
  have h1 : 1 - (1 + Real.sqrt (r / (3 * a))) = -Real.sqrt (r / (3 * a)) := by ring
  rw [h1]
  nlinarith

/-- The lower singular strategy `c2Minus a r` is convergence unstable (`0 < D₂'(c₂⁻)`)
for `a, r > 0`. -/
theorem isConvergenceUnstable_c2Minus {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsConvergenceUnstable r (punishSevere a) (c2Minus a r) := by
  have h3a : 0 < 3 * a := mul_pos (by norm_num) ha
  have hs_pos : 0 < Real.sqrt (r / (3 * a)) := Real.sqrt_pos.mpr (div_pos hr h3a)
  rw [isConvergenceUnstable_iff, deriv_selectionGradient_punishSevere, c2Minus_apply]
  have h1 : 1 - (1 - Real.sqrt (r / (3 * a))) = Real.sqrt (r / (3 * a)) := by ring
  rw [h1]
  nlinarith

/-! ## Case 3: Separated punishment and reward `punishSeparated ρ η` -/

/-- Explicit selection gradient `D₃(c) = r - ρ * η * c^(η - 1)` for `c > 0`. -/
theorem selectionGradient_punishSeparated (r ρ η : ℝ) {c : ℝ} (hc : 0 < c) :
    selectionGradient r (punishSeparated ρ η) c = r - ρ * η * c ^ (η - 1) := by
  rw [selectionGradient_apply, (hasDerivAt_punishSeparated ρ η hc).deriv]
  ring

/-- Explicit invasion eigenvalue for separated punishment and reward `punishSeparated ρ η`. -/
theorem invasionEigenvalue_punishSeparated_eq (r ρ η c_res c_m : ℝ) :
    invasionEigenvalue r (punishSeparated ρ η) c_res c_m =
      r * (c_m - c_res) - ρ * (c_m ^ η - c_res ^ η) := by
  rw [invasionEigenvalue_apply, punishSeparated_apply, punishSeparated_apply]
  ring

/-- At the linear threshold `η = 1`, the invasion eigenvalue reduces to
`(r - ρ) * (c_m - c_res)`. -/
theorem invasionEigenvalue_punishSeparated_one (r ρ c_res c_m : ℝ) :
    invasionEigenvalue r (punishSeparated ρ 1) c_res c_m = (r - ρ) * (c_m - c_res) := by
  rw [invasionEigenvalue_punishSeparated_eq]
  simp only [Real.rpow_one]
  ring

/-- For `η < 1` and `r > 0`, the invasion eigenvalue tends to `+∞` as `c_m → ∞`. -/
theorem tendsto_invasionEigenvalue_punishSeparated_atTop {r ρ η : ℝ}
    (hr : 0 < r) (hη₁ : η < 1) (c_res : ℝ) :
    Tendsto (fun c_m ↦ invasionEigenvalue r (punishSeparated ρ η) c_res c_m) atTop atTop := by
  have h_ev : (fun c_m ↦ invasionEigenvalue r (punishSeparated ρ η) c_res c_m) =ᶠ[atTop]
      fun c_m ↦ c_m * (r - ρ * c_m ^ (η - 1)) + (ρ * c_res ^ η - r * c_res) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c_m hcm
    rw [invasionEigenvalue_punishSeparated_eq]
    have hsplit : c_m ^ η = c_m * c_m ^ (η - 1) := by
      conv_lhs => rw [show η = 1 + (η - 1) by ring, Real.rpow_add hcm, Real.rpow_one]
    rw [hsplit]
    ring
  rw [tendsto_congr' h_ev]
  have hexp : 0 < 1 - η := sub_pos.mpr hη₁
  have hpow_inv : Tendsto (fun c_m : ℝ ↦ (c_m ^ (1 - η))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hexp)
  have hpow : Tendsto (fun c_m : ℝ ↦ c_m ^ (η - 1)) atTop (𝓝 0) := by
    refine hpow_inv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c_m hcm
    rw [show η - 1 = -(1 - η) by ring, Real.rpow_neg hcm.le]
  have hcoef : Tendsto (fun c_m : ℝ ↦ r - ρ * c_m ^ (η - 1)) atTop (𝓝 r) := by
    simpa [mul_zero, sub_zero] using tendsto_const_nhds.sub (hpow.const_mul ρ)
  have hmul : Tendsto (fun c_m : ℝ ↦ c_m * (r - ρ * c_m ^ (η - 1))) atTop atTop :=
    tendsto_id.atTop_mul_pos hr hcoef
  exact hmul.atTop_add tendsto_const_nhds

/-- For `η < 1` and `r > 0`, sufficiently aggressive mutants always invade. -/
theorem invasionEigenvalue_punishSeparated_eventually_pos {r ρ η : ℝ}
    (hr : 0 < r) (hη₁ : η < 1) (c_res : ℝ) :
    ∃ C, ∀ c_m > C, 0 < invasionEigenvalue r (punishSeparated ρ η) c_res c_m := by
  have hev :=
    tendsto_atTop.mp (tendsto_invasionEigenvalue_punishSeparated_atTop (ρ := ρ) hr hη₁ c_res) 1
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp hev
  exact ⟨C, fun c_m hcm ↦ lt_of_lt_of_le zero_lt_one (hC c_m hcm.le)⟩

/-- For `1 < η` and `0 < ρ`, the invasion eigenvalue tends to `-∞` as `c_m → ∞`. -/
theorem tendsto_invasionEigenvalue_punishSeparated_atBot {r ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 1 < η) (c_res : ℝ) :
    Tendsto (fun c_m ↦ invasionEigenvalue r (punishSeparated ρ η) c_res c_m) atTop atBot := by
  have h_ev : (fun c_m ↦ invasionEigenvalue r (punishSeparated ρ η) c_res c_m) =ᶠ[atTop]
      fun c_m ↦ c_m * (r - ρ * c_m ^ (η - 1)) + (ρ * c_res ^ η - r * c_res) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c_m hcm
    rw [invasionEigenvalue_punishSeparated_eq]
    have hsplit : c_m ^ η = c_m * c_m ^ (η - 1) := by
      conv_lhs => rw [show η = 1 + (η - 1) by ring, Real.rpow_add hcm, Real.rpow_one]
    rw [hsplit]
    ring
  rw [tendsto_congr' h_ev]
  have hpow : Tendsto (fun c_m : ℝ ↦ c_m ^ (η - 1)) atTop atTop :=
    tendsto_rpow_atTop (sub_pos.mpr hη)
  have hcoef : Tendsto (fun c_m : ℝ ↦ r - ρ * c_m ^ (η - 1)) atTop atBot := by
    have hneg : Tendsto (fun c_m : ℝ ↦ (-ρ) * c_m ^ (η - 1)) atTop atBot :=
      hpow.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ)
    have hadd : Tendsto (fun c_m : ℝ ↦ (-ρ) * c_m ^ (η - 1) + r) atTop atBot :=
      hneg.atBot_add tendsto_const_nhds
    convert hadd using 1
    ext c_m
    ring
  exact (tendsto_id.atTop_mul_atBot₀ hcoef).atBot_add tendsto_const_nhds

/-- For `1 < η` and `0 < ρ`, sufficiently aggressive mutants always fail to invade. -/
theorem invasionEigenvalue_punishSeparated_eventually_neg {r ρ η : ℝ}
    (hρ : 0 < ρ) (hη : 1 < η) (c_res : ℝ) :
    ∃ C, ∀ c_m > C, invasionEigenvalue r (punishSeparated ρ η) c_res c_m < 0 := by
  have hev :=
    tendsto_atBot.mp (tendsto_invasionEigenvalue_punishSeparated_atBot (r := r) hρ hη c_res) (-1)
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp hev
  exact ⟨C, fun c_m hcm ↦ lt_of_le_of_lt (hC c_m hcm.le) (by norm_num)⟩

private theorem exists_rpow_slope {η c_res c_m : ℝ} (hc₀ : 0 < c_res) (hcm : c_res < c_m) :
    ∃ ξ ∈ Set.Ioo c_res c_m, η * ξ ^ (η - 1) = (c_m ^ η - c_res ^ η) / (c_m - c_res) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ η) (Set.Icc c_res c_m) := by
    intro x hx
    have hx_ne : x ≠ 0 := (lt_of_lt_of_le hc₀ hx.1).ne'
    exact (Real.continuousAt_rpow_const x η (Or.inl hx_ne)).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo c_res c_m, HasDerivAt (fun y : ℝ ↦ y ^ η) (η * x ^ (η - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans hc₀ hx.1).ne')
  exact exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ η) (fun x ↦ η * x ^ (η - 1)) hcm hcont hderiv

/-- When `r = ρ > 0`, `1 ≤ c_res < c_m`, and `0 < η < 1`, the mutant invades (`0 < λ`). -/
theorem invasionEigenvalue_punishSeparated_pos_of_eq_lt_one {r η c_res c_m : ℝ}
    (hr : 0 < r) (hc₁ : 1 ≤ c_res) (hcm : c_res < c_m) (hη₀ : 0 < η) (hη₁ : η < 1) :
    0 < invasionEigenvalue r (punishSeparated r η) c_res c_m := by
  have hc₀ : 0 < c_res := lt_of_lt_of_le zero_lt_one hc₁
  obtain ⟨ξ, ⟨hξ_lo, _⟩, hslope⟩ := exists_rpow_slope (η := η) hc₀ hcm
  have hξ_gt1 : 1 < ξ := lt_of_le_of_lt hc₁ hξ_lo
  have hpow_lt1 : ξ ^ (η - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hξ_gt1 (sub_neg.mpr hη₁)
  have hslope_lt1 : (c_m ^ η - c_res ^ η) / (c_m - c_res) < 1 := by
    rw [← hslope]
    nlinarith [Real.rpow_pos_of_pos (lt_trans zero_lt_one hξ_gt1) (η - 1)]
  have hdiff : c_m ^ η - c_res ^ η < c_m - c_res := (div_lt_one (sub_pos.mpr hcm)).mp hslope_lt1
  rw [invasionEigenvalue_punishSeparated_eq]
  nlinarith

/-- When `r = ρ > 0`, `1 ≤ c_res < c_m`, and `1 < η`, the mutant fails to invade (`λ < 0`). -/
theorem invasionEigenvalue_punishSeparated_neg_of_eq_gt_one {r η c_res c_m : ℝ}
    (hr : 0 < r) (hc₁ : 1 ≤ c_res) (hcm : c_res < c_m) (hη : 1 < η) :
    invasionEigenvalue r (punishSeparated r η) c_res c_m < 0 := by
  have hc₀ : 0 < c_res := lt_of_lt_of_le zero_lt_one hc₁
  obtain ⟨ξ, ⟨hξ_lo, _⟩, hslope⟩ := exists_rpow_slope (η := η) hc₀ hcm
  have hξ_gt1 : 1 < ξ := lt_of_le_of_lt hc₁ hξ_lo
  have hpow_gt1 : 1 < ξ ^ (η - 1) := Real.one_lt_rpow hξ_gt1 (sub_pos.mpr hη)
  have hslope_gt1 : 1 < (c_m ^ η - c_res ^ η) / (c_m - c_res) := by
    rw [← hslope]
    nlinarith
  have hdiff : c_m - c_res < c_m ^ η - c_res ^ η := (one_lt_div (sub_pos.mpr hcm)).mp hslope_gt1
  rw [invasionEigenvalue_punishSeparated_eq]
  nlinarith

end Papers.arxiv_1212_3807
