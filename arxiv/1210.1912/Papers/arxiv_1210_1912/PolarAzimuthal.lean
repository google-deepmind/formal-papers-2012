module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Yen, R. E. Taam, Ken H. C. Yeh, K. C.
   Chang (compiled TeX: K. C. Jea), "Self-gravitational force calculation of infinitesimally thin
   gaseous disks", arXiv:1210.1912 (v1), https://arxiv.org/abs/1210.1912, DOI:
   https://doi.org/10.1016/j.jcp.2012.08.003. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1210_1912.BenchmarkDisks
public import Papers.arxiv_1210_1912.Defs
public import Papers.arxiv_1210_1912.PolarMethod

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Total Discrete Polar Forces, Trapezoidal Shift Invariance, and Azimuthal Kernels

Completion of Section 4 (`manuscriptR2T2.tex`,
`\label{secPolar}`, lines 471–705) under standard Lean axioms:

* Exact `(i - i', j - j')` translation invariance of all three single-panel trapezoidal radial
  kernels (`polarKernelR0Trap_eq_of_sub_eq`, `polarKernelRRTrap_eq_of_sub_eq`,
  `polarKernelRThetaTrapRepaired_eq_of_sub_eq`).
* Attractive total discrete radial force `polarForceR` = `polarForceR0 + polarForceRR +
  polarForceRTheta`, cell-center sampled radial numerical force `polarMethodForceR`, and exact
  bridge to $\bar{r}\,\partial_r\mathcal{K}$, `forceXKernel`, and `d2RadialForce`
  (`radialIntegrand0_eq_mul_deriv_polarNewtonianKernel`,
  `radialIntegrand0Printed_ne_mul_deriv_polarNewtonianKernel`, `polarMethodForceR_innerDisk_neg`).
* Exact closed-form evaluations of `polarKernelTheta0Dimless` and `polarKernelThetaR` via the
  repaired mixed antiderivatives `antiTheta0Dimless` and `antiThetaRRepaired`
  (`polarKernelTheta0Dimless_eq_corner`, `polarKernelThetaR_eq_corner`).
* Shift-invariant dimensionless azimuthal slope kernels (`polarKernelThetaR`,
  `polarKernelThetaTheta`), origin-ring kernels (`polarKernelTheta0Inner`,
  `polarKernelThetaRInner`, `polarKernelThetaThetaInner`), discrete azimuthal force decompositions
  (`polarForceTheta0`, `polarForceThetaR`, `polarForceThetaTheta`, `polarForceTheta`,
  `polarMethodForceTheta`), and trapezoidal approximation `polarKernelThetaThetaTrap` with
  translation invariance (`polarKernelThetaR_eq_of_sub_eq`,
  `polarKernelThetaTheta_eq_of_sub_eq`, `polarKernelThetaThetaTrap_eq_of_sub_eq`).

## Source correspondence

* `manuscriptR2T2.tex` (`arXiv:1210.1912v1`, Section 4):
  - Lines 529–540 & 627–653: `polarKernelR0Trap_eq_of_sub_eq`, `polarKernelRRTrap_eq_of_sub_eq`,
    `polarKernelRThetaTrapRepaired_eq_of_sub_eq`, `polarForceR`, `polarMethodForceR`,
    `radialIntegrand0_eq_mul_deriv_polarNewtonianKernel`, `polarMethodForceR_innerDisk_neg`.
  - Lines 485–500 & 655–704: `polarKernelTheta0Dimless_eq_corner`, `polarKernelThetaR_eq_corner`,
    `polarKernelThetaR`, `polarKernelThetaTheta`, `polarKernelTheta0Inner`,
    `polarKernelThetaRInner`, `polarKernelThetaThetaInner`, `polarKernelThetaR_eq_of_sub_eq`,
    `polarKernelThetaTheta_eq_of_sub_eq`, `polarForceTheta0`, `polarForceThetaR`,
    `polarForceThetaTheta`, `polarForceTheta`, `polarMethodForceTheta`,
    `polarKernelThetaThetaTrap`, `polarKernelThetaThetaTrap_eq_of_sub_eq`.

## Formalization notes

* Section 4.1 (lines 508–653): lines 508–525, 546–562, and 583–621 drop the minus sign from
  $\partial_r \mathcal{K}$ (`radialIntegrand0Printed_ne_mul_deriv_polarNewtonianKernel`), whereas
  the attractive radial force $-\partial_r\Phi = \iint (\partial_r\mathcal{K})\sigma\bar r\,d\bar r
  d\bar\theta$ is negative for inner disks (`polarMethodForceR_innerDisk_neg`, matching
  `d2RadialForce`).
* Section 4.2 (lines 665–704): scaling the azimuthal kernels by $r_i$ breaks radial shift
  invariance, whereas factoring out $r_i$ in `polarForceTheta*` yields dimensionless kernels
  `polarKernelTheta0Dimless`, `polarKernelThetaR`, and `polarKernelThetaTheta` depending strictly
  on `(i - i', j - j')` (`polarKernelThetaR_eq_of_sub_eq`, `polarKernelThetaTheta_eq_of_sub_eq`);
  lines 679–690 omit the $(1 - r_{i'}/r_i)\mathcal{K}^{\theta,0}$ term in `polarKernelThetaR`
  repaired in `polarKernelThetaR_eq_corner`.
-/

public section

open Real (cos sin sqrt log pi)
open MeasureTheory
open intervalIntegral (trapezoidalRule trapezoidalRule_def)
open scoped BigOperators Interval

namespace Papers.arxiv_1210_1912

section PolarRadialCompleteness

variable (g : PolarGrid)

/-- Attractive total discrete radial force $F^r_{i,j} = F^{r,0}_{i,j} + F^{r,r}_{i,j} +
F^{r,\theta}_{i,j}$ including the inner origin ring $i' = 0$. -/
noncomputable def polarForceR (σ δr δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner δrInner δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  polarForceR0 g σ σInner i j + polarForceRR g δr δrInner i j +
    polarForceRTheta g δθ δθInner i j
theorem polarForceR_def (σ δr δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner δrInner δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    polarForceR g σ δr δθ σInner δrInner δθInner i j =
      polarForceR0 g σ σInner i j + polarForceRR g δr δrInner i j +
        polarForceRTheta g δθ δθInner i j := by rfl
@[simp, grind =] theorem polarForceR_apply (σ δr δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner δrInner δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    polarForceR g σ δr δθ σInner δrInner δθInner i j =
      polarForceR0 g σ σInner i j + polarForceRR g δr δrInner i j +
        polarForceRTheta g δθ δθInner i j := by rfl

/-- Attractive proposed polar numerical radial force for a surface density $\sigma(r, \theta)$
sampled at cell centers $(r_{i'}, \theta_{j'})$ and origin-ring centers
$(r_{1/2}/2, \theta_{j'})$. -/
noncomputable def polarMethodForceR (σ : ℝ → ℝ → ℝ) (i j : Fin g.numZones) : ℝ :=
  polarForceR g
    (fun i' j' ↦ σ (g.rCenter i') (g.thetaCenter j'))
    (fun i' j' ↦ deriv (fun r ↦ σ r (g.thetaCenter j')) (g.rCenter i'))
    (fun i' j' ↦ deriv (fun θ ↦ σ (g.rCenter i') θ) (g.thetaCenter j'))
    (fun j' ↦ σ (g.rEdge 0 / 2) (g.thetaCenter j'))
    (fun j' ↦ deriv (fun r ↦ σ r (g.thetaCenter j')) (g.rEdge 0 / 2))
    (fun j' ↦ deriv (fun θ ↦ σ (g.rEdge 0 / 2) θ) (g.thetaCenter j')) i j
theorem polarMethodForceR_def (σ : ℝ → ℝ → ℝ) (i j : Fin g.numZones) :
    polarMethodForceR g σ i j =
      polarForceR g
        (fun i' j' ↦ σ (g.rCenter i') (g.thetaCenter j'))
        (fun i' j' ↦ deriv (fun r ↦ σ r (g.thetaCenter j')) (g.rCenter i'))
        (fun i' j' ↦ deriv (fun θ ↦ σ (g.rCenter i') θ) (g.thetaCenter j'))
        (fun j' ↦ σ (g.rEdge 0 / 2) (g.thetaCenter j'))
        (fun j' ↦ deriv (fun r ↦ σ r (g.thetaCenter j')) (g.rEdge 0 / 2))
        (fun j' ↦ deriv (fun θ ↦ σ (g.rEdge 0 / 2) θ) (g.thetaCenter j')) i j := by rfl

private lemma trap_theta_endpoints_congr {j₁ j₁' j₂ j₂' : Fin g.numZones}
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) (f : ℝ → ℝ) :
    trapezoidalRule (fun tb ↦ f (tb - g.thetaCenter j₁))
        (g.thetaEdge j₁'.val) (g.thetaEdge (j₁'.val + 1)) =
      trapezoidalRule (fun tb ↦ f (tb - g.thetaCenter j₂))
        (g.thetaEdge j₂'.val) (g.thetaEdge (j₂'.val + 1)) := by
  rw [trapezoidalRule_def, trapezoidalRule_def]
  have hlen : g.thetaEdge (j₁'.val + 1) - g.thetaEdge j₁'.val =
      g.thetaEdge (j₂'.val + 1) - g.thetaEdge j₂'.val := by
    rw [g.thetaEdge_def, g.thetaEdge_def, g.thetaEdge_def, g.thetaEdge_def]; push_cast; ring
  have hlo : g.thetaEdge j₁'.val - g.thetaCenter j₁ = g.thetaEdge j₂'.val - g.thetaCenter j₂ := by
    rw [g.thetaEdge_sub_thetaCenter, g.thetaEdge_sub_thetaCenter,
      show (j₁'.val : ℤ) - (j₁.val : ℤ) = (j₂'.val : ℤ) - (j₂.val : ℤ) by omega]
  have hhi : g.thetaEdge (j₁'.val + 1) - g.thetaCenter j₁ =
      g.thetaEdge (j₂'.val + 1) - g.thetaCenter j₂ := by
    rw [g.thetaEdge_sub_thetaCenter, g.thetaEdge_sub_thetaCenter,
      show ((j₁'.val + 1 : ℕ) : ℤ) - (j₁.val : ℤ) =
        ((j₂'.val + 1 : ℕ) : ℤ) - (j₂.val : ℤ) by omega]
  rw [hlen, hlo, hhi]

/-- Exact `(i - i', j - j')` translation invariance of `polarKernelR0Trap`. -/
theorem polarKernelR0Trap_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelR0Trap g i₁ i₁' j₁ j₁' = polarKernelR0Trap g i₂ i₂' j₂ j₂' := by
  rw [polarKernelR0Trap_def, polarKernelR0Trap_def,
    g.rEdge_succ_div_rCenter i₁ i₁', g.rEdge_div_rCenter i₁ i₁',
    g.rEdge_succ_div_rCenter i₂ i₂', g.rEdge_div_rCenter i₂ i₂', hi]
  exact trap_theta_endpoints_congr g hj fun θ ↦
    polarH1 (2 * g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ)) / (1 + g.beta)) θ -
      polarH1 (2 * g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ) + 1) / (1 + g.beta)) θ

/-- Exact `(i - i', j - j')` translation invariance of `polarKernelRRTrap`. -/
theorem polarKernelRRTrap_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelRRTrap g i₁ i₁' j₁ j₁' = polarKernelRRTrap g i₂ i₂' j₂ j₂' := by
  rw [polarKernelRRTrap_def, polarKernelRRTrap_def,
    polarKernelR0Trap_eq_of_sub_eq g i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' hi hj,
    g.rCenter_div_rCenter i₁ i₁', g.rCenter_div_rCenter i₂ i₂',
    g.rEdge_succ_div_rCenter i₁ i₁', g.rEdge_div_rCenter i₁ i₁',
    g.rEdge_succ_div_rCenter i₂ i₂', g.rEdge_div_rCenter i₂ i₂', hi]
  congr 1
  exact trap_theta_endpoints_congr g hj fun θ ↦
    polarH2 (2 * g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ)) / (1 + g.beta)) θ -
      polarH2 (2 * g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ) + 1) / (1 + g.beta)) θ

/-- Exact `(i - i', j - j')` translation invariance of `polarKernelRThetaTrapRepaired`. -/
theorem polarKernelRThetaTrapRepaired_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelRThetaTrapRepaired g i₁ i₁' j₁ j₁' =
      polarKernelRThetaTrapRepaired g i₂ i₂' j₂ j₂' := by
  have h1 : ∀ i i' j j' : Fin g.numZones, polarKernelRThetaTrapRepaired g i i' j j' =
      trapezoidalRule (fun tb ↦
        ((tb - g.thetaCenter j) + ((j.val : ℤ) - (j'.val : ℤ) : ℤ) * g.dTheta) *
          (polarH1 (g.rEdge (i'.val + 1) / g.rCenter i) (tb - g.thetaCenter j) -
            polarH1 (g.rEdge i'.val / g.rCenter i) (tb - g.thetaCenter j)))
        (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)) := fun i i' j j' ↦ by
    rw [polarKernelRThetaTrapRepaired_def]
    congr 1; funext tb
    have hsub := g.thetaCenter_sub_thetaCenter j j'
    push_cast at hsub ⊢
    rw [show tb - g.thetaCenter j' = (tb - g.thetaCenter j) + (g.thetaCenter j - g.thetaCenter j')
      by ring, hsub]
  rw [h1 i₁ i₁' j₁ j₁', h1 i₂ i₂' j₂ j₂',
    g.rEdge_succ_div_rCenter i₁ i₁', g.rEdge_div_rCenter i₁ i₁',
    g.rEdge_succ_div_rCenter i₂ i₂', g.rEdge_div_rCenter i₂ i₂', hi, hj]
  exact trap_theta_endpoints_congr g hj fun θ ↦
    (θ + (((j₂.val : ℤ) - (j₂'.val : ℤ) : ℤ) : ℝ) * g.dTheta) *
      (polarH1 (2 * g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ)) / (1 + g.beta)) θ -
        polarH1 (2 * g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ) + 1) / (1 + g.beta)) θ)

end PolarRadialCompleteness

section PolarAzimuthalExactEval

private lemma azimuthal_radial_antideriv_pos {r rb θ : ℝ} (hr : 0 < r) (hrb : 0 ≤ rb)
    (hcos : cos θ < 1) :
    0 < 1 + (rb / r) ^ 2 - 2 * (rb / r) * cos θ := by
  rcases (div_nonneg hrb hr.le).eq_or_lt with h0 | hs
  · rw [← h0]; norm_num
  · linarith [sq_nonneg (1 - rb / r), mul_pos (mul_pos two_pos hs) (sub_pos.mpr hcos),
      show 1 + (rb / r) ^ 2 - 2 * (rb / r) * cos θ =
        (1 - rb / r) ^ 2 + 2 * (rb / r) * (1 - cos θ) by ring]

private lemma hasDerivAt_rb_antiTheta0Dimless_exact {r rb θ : ℝ} (hr : 0 < r) (hrb : 0 ≤ rb)
    (hcos : cos θ < 1) :
    HasDerivAt (fun u ↦ antiTheta0Dimless r u θ)
      (-(rb / r) / (r * polarDist (rb / r) θ)) rb := by
  have hQ := azimuthal_radial_antideriv_pos hr hrb hcos
  have hL := pos_neg_cos_add_add_polarDist (div_nonneg hrb hr.le) hcos
  have hFne := (Real.sqrt_pos.mpr hQ).ne'; rw [← polarDist_def] at hFne
  have hd : HasDerivAt (fun u : ℝ ↦ u / r) (1 / r) rb := by
    convert (hasDerivAt_id' rb).div_const r using 1
  have hrad : HasDerivAt (fun u ↦ polarDist (u / r) θ)
      (((rb / r - cos θ) / polarDist (rb / r) θ) * (1 / r)) rb := by
    have h1 : HasDerivAt (fun u ↦ 1 + (u / r) ^ 2 - 2 * (u / r) * cos θ)
        (2 * (rb / r) * (1 / r) - 2 * (1 / r) * cos θ) rb := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (u / r) ^ 2) (2 * (rb / r) * (1 / r)) rb := by
        simpa [Pi.pow_def] using hd.pow 2
      simpa only [zero_add] using ((hasDerivAt_const rb (1 : ℝ)).fun_add hsq).fun_sub
        ((hd.const_mul 2).mul_const (cos θ))
    refine ((Real.hasDerivAt_sqrt hQ.ne').comp rb h1).congr_deriv ?_
    rw [polarDist_def]; field_simp [(Real.sqrt_pos.mpr hQ).ne']
  have hlog : HasDerivAt (fun u ↦ log (-cos θ + u / r + polarDist (u / r) θ))
      ((1 / polarDist (rb / r) θ) * (1 / r)) rb := by
    have hin : HasDerivAt (fun u ↦ -cos θ + u / r + polarDist (u / r) θ)
        (1 / r + ((rb / r - cos θ) / polarDist (rb / r) θ) * (1 / r)) rb := by
      simpa only [zero_add] using ((hasDerivAt_const rb (-cos θ)).fun_add hd).fun_add hrad
    refine (hin.log hL.ne').congr_deriv ?_
    have hnum : 1 / r + (rb / r - cos θ) / polarDist (rb / r) θ * (1 / r) =
        (-cos θ + rb / r + polarDist (rb / r) θ) / (r * polarDist (rb / r) θ) := by
      field_simp [hr.ne', hFne]; ring
    rw [hnum, div_div, mul_comm (r * polarDist (rb / r) θ), ← div_div, div_self hL.ne']
    field_simp [hr.ne', hFne]
  refine (hrad.fun_add (hlog.const_mul (cos θ))).fun_neg.congr_deriv ?_
  field_simp [hr.ne', hFne]; ring

/-- Exact corner evaluation of `polarKernelTheta0Dimless` on any cell avoiding
$\bar{\theta} - \theta_j \in 2\pi\mathbb{Z}$ via the repaired mixed antiderivative
`antiTheta0Dimless`. -/
theorem polarKernelTheta0Dimless_eq_corner (g : PolarGrid) (i i' j j' : Fin g.numZones)
    (hcos : ∀ tb ∈ Set.uIcc (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)),
      cos (tb - g.thetaCenter j) < 1) :
    polarKernelTheta0Dimless g i i' j j' =
      (antiTheta0Dimless (g.rCenter i) (g.rEdge (i'.val + 1))
          (g.thetaEdge (j'.val + 1) - g.thetaCenter j) -
        antiTheta0Dimless (g.rCenter i) (g.rEdge i'.val)
          (g.thetaEdge (j'.val + 1) - g.thetaCenter j)) -
      (antiTheta0Dimless (g.rCenter i) (g.rEdge (i'.val + 1))
          (g.thetaEdge j'.val - g.thetaCenter j) -
        antiTheta0Dimless (g.rCenter i) (g.rEdge i'.val)
          (g.thetaEdge j'.val - g.thetaCenter j)) := by
  set r := g.rCenter i; set r0 := g.rEdge i'.val; set r1 := g.rEdge (i'.val + 1)
  set t0 := g.thetaEdge j'.val; set t1 := g.thetaEdge (j'.val + 1); set θj := g.thetaCenter j
  have hrc : 0 < r := g.rCenter_pos i
  have hr0 : 0 ≤ r0 := (g.rEdge_pos i'.val).le
  have hr_le : r0 ≤ r1 := (g.rEdge_strictMono (Nat.lt_succ_self _) i'.isLt).le
  have ht_le : t0 ≤ t1 := by
    change g.thetaEdge j'.val ≤ g.thetaEdge (j'.val + 1)
    rw [g.thetaEdge_def, g.thetaEdge_def]; push_cast; linarith [g.dTheta_pos]
  have hcos_Icc : ∀ tb ∈ Set.Icc t0 t1, cos (tb - θj) < 1 := by
    rw [Set.uIcc_of_le ht_le] at hcos; exact hcos
  have hcont_az : ContinuousOn (fun p : ℝ × ℝ ↦ azimuthalIntegrand0 r p.2 (p.1 - θj))
      (Set.Icc t0 t1 ×ˢ Set.Icc r0 r1) := by
    have hQ : ∀ p ∈ Set.Icc t0 t1 ×ˢ Set.Icc r0 r1,
        0 < p.2 ^ 2 + r ^ 2 - 2 * r * p.2 * cos (p.1 - θj) := by
      rintro ⟨tb, rb⟩ ⟨htb, hrb⟩
      have hposQ := azimuthal_radial_antideriv_pos hrc (hr0.trans hrb.1) (hcos_Icc tb htb)
      rw [show rb ^ 2 + r ^ 2 - 2 * r * rb * cos (tb - θj) =
        r ^ 2 * (1 + (rb / r) ^ 2 - 2 * (rb / r) * cos (tb - θj)) by field_simp [hrc.ne']; ring]
      exact mul_pos (sq_pos_of_pos hrc) hposQ
    simp_rw [azimuthalIntegrand0_apply]
    refine ContinuousOn.div (by fun_prop)
      (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (hQ x hx).ne')
      fun x hx ↦ (Real.rpow_pos_of_pos (hQ x hx) _).ne'
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ azimuthalIntegrand0 r p.2 (p.1 - θj))
      (Set.Ioc t0 t1 ×ˢ Set.Ioc r0 r1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hcont_az.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap : (∫ tb in t0..t1, ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj)) =
      ∫ rb in r0..r1, ∫ tb in t0..t1, azimuthalIntegrand0 r rb (tb - θj) := by
    simp only [intervalIntegral.integral_of_le ht_le, intervalIntegral.integral_of_le hr_le]
    have hp1 : Integrable (fun p : ℝ × ℝ ↦ azimuthalIntegrand0 r p.2 (p.1 - θj))
        ((volume.restrict (Set.Ioc t0 t1)).prod (volume.restrict (Set.Ioc r0 r1))) := by
      rwa [Measure.prod_restrict]
    exact integral_integral_swap hp1
  rw [polarKernelTheta0Dimless_def, hswap]
  have hinner : ∀ rb ∈ Set.uIcc r0 r1,
      (∫ tb in t0..t1, azimuthalIntegrand0 r rb (tb - θj)) =
        deriv (fun u ↦ antiTheta0Dimless r u (t1 - θj)) rb -
          deriv (fun u ↦ antiTheta0Dimless r u (t0 - θj)) rb := by
    intro rb hrb
    rw [Set.uIcc_of_le hr_le] at hrb
    have hrb0 : 0 ≤ rb := hr0.trans hrb.1
    have hd : ∀ tb ∈ Set.uIcc t0 t1,
        HasDerivAt (fun s ↦ deriv (fun u ↦ antiTheta0Dimless r u (s - θj)) rb)
          (azimuthalIntegrand0 r rb (tb - θj)) tb := by
      intro tb htb
      have hd0 := hasDerivAt_deriv_rb_antiTheta0Dimless hrc hrb0 (hcos tb htb)
      have hsub : HasDerivAt (fun s : ℝ ↦ s - θj) 1 tb := by
        simpa only [sub_eq_add_neg] using (hasDerivAt_id' tb).add_const (-θj)
      refine (hd0.comp tb hsub).congr_deriv (by ring)
    have hci : ContinuousOn (fun tb ↦ azimuthalIntegrand0 r rb (tb - θj)) (Set.uIcc t0 t1) := by
      rw [Set.uIcc_of_le ht_le]
      exact hcont_az.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
        fun tb htb ↦ ⟨htb, hrb⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable
  rw [intervalIntegral.integral_congr hinner]
  have hd_diff : ∀ rb ∈ Set.uIcc r0 r1,
      HasDerivAt (fun u ↦ antiTheta0Dimless r u (t1 - θj) - antiTheta0Dimless r u (t0 - θj))
        (deriv (fun u ↦ antiTheta0Dimless r u (t1 - θj)) rb -
          deriv (fun u ↦ antiTheta0Dimless r u (t0 - θj)) rb) rb := by
    intro rb hrb
    rw [Set.uIcc_of_le hr_le] at hrb
    have hrb0 : 0 ≤ rb := hr0.trans hrb.1
    have hd1 := hasDerivAt_rb_antiTheta0Dimless_exact hrc hrb0
      (hcos_Icc t1 ⟨ht_le, le_rfl⟩)
    have hd0 := hasDerivAt_rb_antiTheta0Dimless_exact hrc hrb0
      (hcos_Icc t0 ⟨le_rfl, ht_le⟩)
    refine (hd1.fun_sub hd0).congr_deriv ?_
    rw [hd1.deriv, hd0.deriv]
  have hcont_diff : ContinuousOn (fun rb ↦
      deriv (fun u ↦ antiTheta0Dimless r u (t1 - θj)) rb -
        deriv (fun u ↦ antiTheta0Dimless r u (t0 - θj)) rb) (Set.uIcc r0 r1) := by
    have h1 : ∀ c : ℝ, cos c < 1 → ContinuousOn (fun rb ↦
        deriv (fun u ↦ antiTheta0Dimless r u c) rb) (Set.Icc r0 r1) := fun c hc ↦ by
      have heq : Set.EqOn (fun rb ↦ deriv (fun u ↦ antiTheta0Dimless r u c) rb)
          (fun rb ↦ -(rb / r) / (r * polarDist (rb / r) c)) (Set.Icc r0 r1) :=
        fun rb hrb ↦ (hasDerivAt_rb_antiTheta0Dimless_exact hrc (hr0.trans hrb.1) hc).deriv
      refine ContinuousOn.congr ?_ heq
      refine (continuousOn_id.div_const r).neg.div (continuousOn_const.mul ?_) fun rb hrb ↦ ?_
      · simp_rw [polarDist_apply]; exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
      · exact mul_ne_zero hrc.ne'
          (Real.sqrt_pos.mpr (azimuthal_radial_antideriv_pos hrc (hr0.trans hrb.1) hc)).ne'
    rw [Set.uIcc_of_le hr_le]
    exact (h1 (t1 - θj) (hcos_Icc t1 ⟨ht_le, le_rfl⟩)).sub
      (h1 (t0 - θj) (hcos_Icc t0 ⟨le_rfl, ht_le⟩))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_diff hcont_diff.intervalIntegrable).trans
    (by ring)

end PolarAzimuthalExactEval

section PolarAzimuthalForces

variable (g : PolarGrid)

/-- Dimensionless radial-slope azimuthal kernel $\mathcal{K}^{\theta,r}_{i-i', j-j'}$
normalized by $1 / r_i$ so it depends strictly on `(i - i', j - j')`. -/
noncomputable def polarKernelThetaR (i i' j j' : Fin g.numZones) : ℝ :=
  (g.rCenter i)⁻¹ * ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
    ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
      azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rCenter i')
theorem polarKernelThetaR_def (i i' j j' : Fin g.numZones) : polarKernelThetaR g i i' j j' =
    (g.rCenter i)⁻¹ * ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
      ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rCenter i') := by rfl

/-- Dimensionless azimuthal-slope azimuthal kernel $\mathcal{K}^{\theta,\theta}_{i-i', j-j'}$. -/
noncomputable def polarKernelThetaTheta (i i' j j' : Fin g.numZones) : ℝ :=
  ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1), (tb - g.thetaCenter j') *
    ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
      azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j)
theorem polarKernelThetaTheta_def (i i' j j' : Fin g.numZones) :
    polarKernelThetaTheta g i i' j j' =
      ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1), (tb - g.thetaCenter j') *
        ∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
          azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := by rfl

/-- Inner origin-cell dimensionless zeroth-moment azimuthal kernel
$\bar{\mathcal{K}}^{\theta,0}_{i, j-j'}$. -/
noncomputable def polarKernelTheta0Inner (i j j' : Fin g.numZones) : ℝ :=
  ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
    ∫ rb in (0 : ℝ)..g.rEdge 0,
      azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j)
theorem polarKernelTheta0Inner_def (i j j' : Fin g.numZones) :
    polarKernelTheta0Inner g i j j' =
      ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
        ∫ rb in (0 : ℝ)..g.rEdge 0,
          azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := by rfl

/-- Inner origin-cell dimensionless radial-slope azimuthal kernel
$\bar{\mathcal{K}}^{\theta,r}_{i, j-j'}$ normalized by $1 / r_i$. -/
noncomputable def polarKernelThetaRInner (i j j' : Fin g.numZones) : ℝ :=
  (g.rCenter i)⁻¹ * ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
    ∫ rb in (0 : ℝ)..g.rEdge 0,
      azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rEdge 0 / 2)
theorem polarKernelThetaRInner_def (i j j' : Fin g.numZones) :
    polarKernelThetaRInner g i j j' =
      (g.rCenter i)⁻¹ * ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
        ∫ rb in (0 : ℝ)..g.rEdge 0,
          azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) * (rb - g.rEdge 0 / 2) := by
  rfl

/-- Inner origin-cell dimensionless azimuthal-slope azimuthal kernel
$\bar{\mathcal{K}}^{\theta,\theta}_{i, j-j'}$. -/
noncomputable def polarKernelThetaThetaInner (i j j' : Fin g.numZones) : ℝ :=
  ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1), (tb - g.thetaCenter j') *
    ∫ rb in (0 : ℝ)..g.rEdge 0,
      azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j)
theorem polarKernelThetaThetaInner_def (i j j' : Fin g.numZones) :
    polarKernelThetaThetaInner g i j j' =
      ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1), (tb - g.thetaCenter j') *
        ∫ rb in (0 : ℝ)..g.rEdge 0,
          azimuthalIntegrand0 (g.rCenter i) rb (tb - g.thetaCenter j) := by rfl

private noncomputable def sLoAz (d : ℤ) : ℝ := 2 * g.beta ^ (d + 1) / (1 + g.beta)
private noncomputable def sHiAz (d : ℤ) : ℝ := 2 * g.beta ^ d / (1 + g.beta)

private lemma azimuthal_denom_scale {r s θ : ℝ} (hr : 0 < r) :
    ((r * s) ^ 2 + r ^ 2 - 2 * r * (r * s) * cos θ) ^ ((3 : ℝ) / 2) =
      r ^ 3 * (s ^ 2 + 1 - 2 * s * cos θ) ^ ((3 : ℝ) / 2) := by
  have h0 : 0 ≤ s ^ 2 + 1 - 2 * s * cos θ := by
    nlinarith [Real.cos_sq_le_one θ, sq_nonneg (s - cos θ)]
  have hrpow : ∀ x : ℝ, 0 ≤ x → x ^ ((3 : ℝ) / 2) = x * sqrt x := fun x hx ↦ by
    rcases hx.eq_or_lt with rfl | hx'
    · norm_num
    · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx', Real.rpow_one,
        Real.sqrt_eq_rpow]
  rw [show (r * s) ^ 2 + r ^ 2 - 2 * r * (r * s) * cos θ = r ^ 2 * (s ^ 2 + 1 - 2 * s * cos θ)
      by ring, Real.mul_rpow (sq_nonneg r) h0, hrpow (r ^ 2) (sq_nonneg r), Real.sqrt_sq hr.le]
  ring

private lemma azimuthalIntegrand0_scale_eq {r s θ : ℝ} (hr : 0 < r) :
    azimuthalIntegrand0 r (r * s) θ = (1 / r) * azimuthalIntegrand0 1 s θ := by
  rw [azimuthalIntegrand0_def, azimuthalIntegrand0_def, azimuthal_denom_scale hr,
    show s ^ 2 + 1 ^ 2 - 2 * 1 * s * cos θ = s ^ 2 + 1 - 2 * s * cos θ by ring]
  by_cases h0 : (s ^ 2 + 1 - 2 * s * cos θ) ^ ((3 : ℝ) / 2) = 0
  · simp [h0]
  · field_simp [hr.ne', h0]

private lemma azimuthal_change_of_var_cell (i i' : Fin g.numZones) (f : ℝ → ℝ) :
    (g.rCenter i)⁻¹ * (∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1), f (rb / g.rCenter i)) =
      ∫ s in sLoAz g ((i.val : ℤ) - (i'.val : ℤ))..sHiAz g ((i.val : ℤ) - (i'.val : ℤ)),
        f s := by
  have hr := g.rCenter_pos i
  have hsub := intervalIntegral.integral_comp_mul_left (f := fun rb ↦ f (rb / g.rCenter i))
    (a := g.rEdge i'.val / g.rCenter i) (b := g.rEdge (i'.val + 1) / g.rCenter i) hr.ne'
  simp only [mul_div_cancel₀ _ hr.ne', smul_eq_mul, mul_div_cancel_left₀ _ hr.ne'] at hsub
  rw [← hsub, g.rEdge_div_rCenter i i', g.rEdge_succ_div_rCenter i i']; rfl

private lemma theta_shift_congr_az {j₁ j₁' j₂ j₂' : Fin g.numZones}
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) (f : ℝ → ℝ) :
    (∫ tb in g.thetaEdge j₁'.val..g.thetaEdge (j₁'.val + 1), f (tb - g.thetaCenter j₁)) =
      ∫ tb in g.thetaEdge j₂'.val..g.thetaEdge (j₂'.val + 1), f (tb - g.thetaCenter j₂) := by
  rw [intervalIntegral.integral_comp_sub_right f (g.thetaCenter j₁),
    intervalIntegral.integral_comp_sub_right f (g.thetaCenter j₂),
    g.thetaEdge_sub_thetaCenter j₁ j₁'.val, g.thetaEdge_sub_thetaCenter j₁ (j₁'.val + 1),
    g.thetaEdge_sub_thetaCenter j₂ j₂'.val, g.thetaEdge_sub_thetaCenter j₂ (j₂'.val + 1),
    show (j₁'.val : ℤ) - (j₁.val : ℤ) = (j₂'.val : ℤ) - (j₂.val : ℤ) by omega,
    show ((j₁'.val + 1 : ℕ) : ℤ) - (j₁.val : ℤ) = ((j₂'.val + 1 : ℕ) : ℤ) - (j₂.val : ℤ) by omega]

/-- Exact `(i - i', j - j')` translation invariance of `polarKernelThetaR`. -/
theorem polarKernelThetaR_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelThetaR g i₁ i₁' j₁ j₁' = polarKernelThetaR g i₂ i₂' j₂ j₂' := by
  have hrad : ∀ i i' : Fin g.numZones, ∀ θ, (g.rCenter i)⁻¹ *
      (∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1),
        azimuthalIntegrand0 (g.rCenter i) rb θ * (rb - g.rCenter i')) =
      ∫ s in sLoAz g ((i.val : ℤ) - (i'.val : ℤ))..sHiAz g ((i.val : ℤ) - (i'.val : ℤ)),
        azimuthalIntegrand0 1 s θ * (s - g.beta ^ ((i.val : ℤ) - (i'.val : ℤ))) := fun i i' θ ↦ by
    have hr := g.rCenter_pos i
    have hfn : ∀ rb, azimuthalIntegrand0 (g.rCenter i) rb θ * (rb - g.rCenter i') =
        azimuthalIntegrand0 1 (rb / g.rCenter i) θ *
          (rb / g.rCenter i - g.beta ^ ((i.val : ℤ) - (i'.val : ℤ))) := fun rb ↦ by
      have hs := azimuthalIntegrand0_scale_eq (r := g.rCenter i) (s := rb / g.rCenter i) (θ := θ) hr
      rw [mul_div_cancel₀ _ hr.ne'] at hs
      rw [hs, ← g.rCenter_div_rCenter i i']; field_simp [hr.ne']
    simp_rw [hfn]
    exact azimuthal_change_of_var_cell g i i'
      (fun s ↦ azimuthalIntegrand0 1 s θ * (s - g.beta ^ ((i.val : ℤ) - (i'.val : ℤ))))
  rw [polarKernelThetaR_def, polarKernelThetaR_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  simp_rw [hrad, hi]
  exact theta_shift_congr_az g hj (fun u ↦ ∫ s in _.._, azimuthalIntegrand0 1 s u *
    (s - g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ))))

/-- Exact `(i - i', j - j')` translation invariance of `polarKernelThetaTheta`. -/
theorem polarKernelThetaTheta_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelThetaTheta g i₁ i₁' j₁ j₁' = polarKernelThetaTheta g i₂ i₂' j₂ j₂' := by
  have hrad : ∀ i i' : Fin g.numZones, ∀ θ,
      (∫ rb in g.rEdge i'.val..g.rEdge (i'.val + 1), azimuthalIntegrand0 (g.rCenter i) rb θ) =
      ∫ s in sLoAz g ((i.val : ℤ) - (i'.val : ℤ))..sHiAz g ((i.val : ℤ) - (i'.val : ℤ)),
        azimuthalIntegrand0 1 s θ := fun i i' θ ↦ by
    have hr := g.rCenter_pos i
    have hfn : ∀ rb, azimuthalIntegrand0 (g.rCenter i) rb θ =
        (g.rCenter i)⁻¹ * azimuthalIntegrand0 1 (rb / g.rCenter i) θ := fun rb ↦ by
      have hs := azimuthalIntegrand0_scale_eq (r := g.rCenter i) (s := rb / g.rCenter i) (θ := θ) hr
      rw [mul_div_cancel₀ _ hr.ne'] at hs; simpa [one_div] using hs
    simp_rw [hfn, intervalIntegral.integral_const_mul]
    exact azimuthal_change_of_var_cell g i i' (fun s ↦ azimuthalIntegrand0 1 s θ)
  have hsh : ∀ j j' : Fin g.numZones, ∀ tb, tb - g.thetaCenter j' =
      (tb - g.thetaCenter j) + (((j.val : ℤ) - (j'.val : ℤ) : ℤ) : ℝ) * g.dTheta :=
    fun j j' tb ↦ by
      have hsub := g.thetaCenter_sub_thetaCenter j j'; push_cast at hsub ⊢; linarith
  rw [polarKernelThetaTheta_def, polarKernelThetaTheta_def]
  simp_rw [hrad, hsh j₁ j₁', hsh j₂ j₂', hi, hj]
  exact theta_shift_congr_az g hj (fun u ↦ (u + (((j₂.val : ℤ) - (j₂'.val : ℤ) : ℤ) : ℝ) *
    g.dTheta) * ∫ s in _.._, azimuthalIntegrand0 1 s u)

/-- Discrete zeroth-moment azimuthal force $F^{\theta,0}_{i,j}$. -/
noncomputable def polarForceTheta0 (σ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
      σ i' j' * polarKernelTheta0Dimless g i i' j j') +
    ∑ j' : Fin g.numZones, σInner j' * polarKernelTheta0Inner g i j j'
theorem polarForceTheta0_def (σ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    polarForceTheta0 g σ σInner i j =
      (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
          σ i' j' * polarKernelTheta0Dimless g i i' j j') +
        ∑ j' : Fin g.numZones, σInner j' * polarKernelTheta0Inner g i j j' := by rfl

/-- Discrete radial-slope azimuthal force $F^{\theta,r}_{i,j}$ factoring out $r_i$. -/
noncomputable def polarForceThetaR (δr : Fin g.numZones → Fin g.numZones → ℝ)
    (δrInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  g.rCenter i * (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
      δr i' j' * polarKernelThetaR g i i' j j') +
    g.rCenter i * ∑ j' : Fin g.numZones, δrInner j' * polarKernelThetaRInner g i j j'
theorem polarForceThetaR_def (δr : Fin g.numZones → Fin g.numZones → ℝ)
    (δrInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    polarForceThetaR g δr δrInner i j =
      g.rCenter i * (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
          δr i' j' * polarKernelThetaR g i i' j j') +
        g.rCenter i * ∑ j' : Fin g.numZones, δrInner j' * polarKernelThetaRInner g i j j' := by rfl

/-- Discrete azimuthal-slope azimuthal force $F^{\theta,\theta}_{i,j}$. -/
noncomputable def polarForceThetaTheta (δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
      δθ i' j' * polarKernelThetaTheta g i i' j j') +
    ∑ j' : Fin g.numZones, δθInner j' * polarKernelThetaThetaInner g i j j'
theorem polarForceThetaTheta_def (δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    polarForceThetaTheta g δθ δθInner i j =
      (∑ i' : Fin g.numZones, ∑ j' : Fin g.numZones,
          δθ i' j' * polarKernelThetaTheta g i i' j j') +
        ∑ j' : Fin g.numZones, δθInner j' * polarKernelThetaThetaInner g i j j' := by rfl

/-- Total discrete azimuthal force $F^\theta_{i,j} = F^{\theta,0}_{i,j} + F^{\theta,r}_{i,j} +
F^{\theta,\theta}_{i,j}$ (including the origin ring $i' = 0$). -/
noncomputable def polarForceTheta (σ δr δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner δrInner δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) : ℝ :=
  polarForceTheta0 g σ σInner i j + polarForceThetaR g δr δrInner i j +
    polarForceThetaTheta g δθ δθInner i j
theorem polarForceTheta_def (σ δr δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner δrInner δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    polarForceTheta g σ δr δθ σInner δrInner δθInner i j =
      polarForceTheta0 g σ σInner i j + polarForceThetaR g δr δrInner i j +
        polarForceThetaTheta g δθ δθInner i j := by rfl
@[simp, grind =] theorem polarForceTheta_apply (σ δr δθ : Fin g.numZones → Fin g.numZones → ℝ)
    (σInner δrInner δθInner : Fin g.numZones → ℝ) (i j : Fin g.numZones) :
    polarForceTheta g σ δr δθ σInner δrInner δθInner i j =
      polarForceTheta0 g σ σInner i j + polarForceThetaR g δr δrInner i j +
        polarForceThetaTheta g δθ δθInner i j := by rfl

/-- Proposed polar numerical azimuthal force for a surface density $\sigma(r, \theta)$ sampled at
cell centers $(r_{i'}, \theta_{j'})$ and origin-ring centers $(r_{1/2}/2, \theta_{j'})$. -/
noncomputable def polarMethodForceTheta (σ : ℝ → ℝ → ℝ) (i j : Fin g.numZones) : ℝ :=
  polarForceTheta g
    (fun i' j' ↦ σ (g.rCenter i') (g.thetaCenter j'))
    (fun i' j' ↦ deriv (fun r ↦ σ r (g.thetaCenter j')) (g.rCenter i'))
    (fun i' j' ↦ deriv (fun θ ↦ σ (g.rCenter i') θ) (g.thetaCenter j'))
    (fun j' ↦ σ (g.rEdge 0 / 2) (g.thetaCenter j'))
    (fun j' ↦ deriv (fun r ↦ σ r (g.thetaCenter j')) (g.rEdge 0 / 2))
    (fun j' ↦ deriv (fun θ ↦ σ (g.rEdge 0 / 2) θ) (g.thetaCenter j')) i j
theorem polarMethodForceTheta_def (σ : ℝ → ℝ → ℝ) (i j : Fin g.numZones) :
    polarMethodForceTheta g σ i j =
      polarForceTheta g
        (fun i' j' ↦ σ (g.rCenter i') (g.thetaCenter j'))
        (fun i' j' ↦ deriv (fun r ↦ σ r (g.thetaCenter j')) (g.rCenter i'))
        (fun i' j' ↦ deriv (fun θ ↦ σ (g.rCenter i') θ) (g.thetaCenter j'))
        (fun j' ↦ σ (g.rEdge 0 / 2) (g.thetaCenter j'))
        (fun j' ↦ deriv (fun r ↦ σ r (g.thetaCenter j')) (g.rEdge 0 / 2))
        (fun j' ↦ deriv (fun θ ↦ σ (g.rEdge 0 / 2) θ) (g.thetaCenter j')) i j := by rfl

/-- Single-panel trapezoidal approximation to `polarKernelThetaTheta` using the repaired radial
antiderivative `antiThetaThetaRadialRepaired` and the shifted linear factor
$(\bar{\theta} - \theta_{j'})$. -/
noncomputable def polarKernelThetaThetaTrap (i i' j j' : Fin g.numZones) : ℝ :=
  trapezoidalRule (fun tb ↦ (tb - g.thetaCenter j') * (g.rCenter i)⁻¹ *
      (antiThetaThetaRadialRepaired (g.rCenter i) (g.rEdge (i'.val + 1)) (tb - g.thetaCenter j) -
        antiThetaThetaRadialRepaired (g.rCenter i) (g.rEdge i'.val) (tb - g.thetaCenter j)))
    (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1))
theorem polarKernelThetaThetaTrap_def (i i' j j' : Fin g.numZones) :
    polarKernelThetaThetaTrap g i i' j j' =
      trapezoidalRule (fun tb ↦ (tb - g.thetaCenter j') * (g.rCenter i)⁻¹ *
          (antiThetaThetaRadialRepaired (g.rCenter i) (g.rEdge (i'.val + 1)) (tb - g.thetaCenter j)
            - antiThetaThetaRadialRepaired (g.rCenter i) (g.rEdge i'.val) (tb - g.thetaCenter j)))
        (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)) := by rfl

private lemma r_inv_mul_antiThetaThetaRadialRepaired (r rb θ : ℝ) (hr : 0 < r) :
    r⁻¹ * antiThetaThetaRadialRepaired r rb θ = antiThetaThetaRadialRepaired 1 (rb / r) θ := by
  rw [antiThetaThetaRadialRepaired_apply, antiThetaThetaRadialRepaired_apply]
  simp only [one_mul, div_one]
  have hr_ne : r ≠ 0 := hr.ne'; field_simp [hr_ne]

/-- Exact `(i - i', j - j')` translation invariance of `polarKernelThetaThetaTrap`. -/
theorem polarKernelThetaThetaTrap_eq_of_sub_eq (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin g.numZones)
    (hi : (i₁.val : ℤ) - (i₁'.val : ℤ) = (i₂.val : ℤ) - (i₂'.val : ℤ))
    (hj : (j₁.val : ℤ) - (j₁'.val : ℤ) = (j₂.val : ℤ) - (j₂'.val : ℤ)) :
    polarKernelThetaThetaTrap g i₁ i₁' j₁ j₁' =
      polarKernelThetaThetaTrap g i₂ i₂' j₂ j₂' := by
  have h1 : ∀ i i' j j' : Fin g.numZones, polarKernelThetaThetaTrap g i i' j j' =
      trapezoidalRule (fun tb ↦
        ((tb - g.thetaCenter j) + ((j.val : ℤ) - (j'.val : ℤ) : ℤ) * g.dTheta) *
          (antiThetaThetaRadialRepaired 1 (g.rEdge (i'.val + 1) / g.rCenter i)
              (tb - g.thetaCenter j) -
            antiThetaThetaRadialRepaired 1 (g.rEdge i'.val / g.rCenter i)
              (tb - g.thetaCenter j)))
        (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)) := fun i i' j j' ↦ by
    rw [polarKernelThetaThetaTrap_def]
    congr 1; funext tb
    have hsub := g.thetaCenter_sub_thetaCenter j j'
    push_cast at hsub ⊢
    rw [show tb - g.thetaCenter j' = (tb - g.thetaCenter j) + (g.thetaCenter j - g.thetaCenter j')
      by ring, hsub, mul_assoc, mul_sub,
      r_inv_mul_antiThetaThetaRadialRepaired _ _ _ (g.rCenter_pos i),
      r_inv_mul_antiThetaThetaRadialRepaired _ _ _ (g.rCenter_pos i)]
  rw [h1 i₁ i₁' j₁ j₁', h1 i₂ i₂' j₂ j₂',
    g.rEdge_succ_div_rCenter i₁ i₁', g.rEdge_div_rCenter i₁ i₁',
    g.rEdge_succ_div_rCenter i₂ i₂', g.rEdge_div_rCenter i₂ i₂', hi, hj]
  exact trap_theta_endpoints_congr g hj fun θ ↦
    (θ + (((j₂.val : ℤ) - (j₂'.val : ℤ) : ℤ) : ℝ) * g.dTheta) *
      (antiThetaThetaRadialRepaired 1 (2 * g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ)) / (1 + g.beta))
          θ -
        antiThetaThetaRadialRepaired 1
          (2 * g.beta ^ ((i₂.val : ℤ) - (i₂'.val : ℤ) + 1) / (1 + g.beta)) θ)

end PolarAzimuthalForces

section PolarRadialSignWitnessAndThetaRCorner

/-- Exact identification of the attractive radial integrand with
$\bar{r}\,\partial_r\mathcal{K}(\bar{r}, r, \theta, 0, 0)$. -/
theorem radialIntegrand0_eq_mul_deriv_polarNewtonianKernel {r rb θ : ℝ}
    (h : rb ^ 2 - 2 * rb * r * cos θ + r ^ 2 ≠ 0) :
    radialIntegrand0 r rb θ = rb * deriv (fun s ↦ polarNewtonianKernel rb s θ 0 0) r := by
  have h' : rb ^ 2 - 2 * rb * r * cos (θ - 0) + r ^ 2 + 0 ^ 2 ≠ 0 := by simpa using h
  have hrad : rb ^ 2 + r ^ 2 - 2 * r * rb * cos θ = rb ^ 2 - 2 * rb * r * cos θ + r ^ 2 := by ring
  rw [(hasDerivAt_polarNewtonianKernel_r h').deriv, radialIntegrand0_def, hrad]
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  ring

/-- Sign-consistency witness at $(r, \bar{r}, \theta) = (1, 1/8, 0)$: repaired
`radialIntegrand0` is strictly negative (attractive, agreeing with $\bar{r}\,\partial_r\mathcal{K}$,
`forceXKernel`, and `d2RadialForce`), whereas printed `radialIntegrand0Printed` has the opposite
repulsive sign. -/
theorem radialIntegrand0Printed_ne_mul_deriv_polarNewtonianKernel :
    radialIntegrand0 1 (1 / 8) 0 < 0 ∧
      0 < radialIntegrand0Printed 1 (1 / 8) 0 ∧
      radialIntegrand0Printed 1 (1 / 8) 0 ≠
        (1 / 8 : ℝ) * deriv (fun s ↦ polarNewtonianKernel (1 / 8) s 0 0 0) 1 ∧
      radialIntegrand0 1 (1 / 8) 0 = (1 / 8 : ℝ) * forceXKernel 1 0 (1 / 8) 0 ∧
      d2RadialForce 1 1 (1 / 4) (1 / 8) < 0 := by
  have hden_pos : (0 : ℝ) < ((1 / 8 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * (1 / 8) * cos 0) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by rw [Real.cos_zero]; norm_num) _
  have hneg : radialIntegrand0 1 (1 / 8) 0 < 0 := by
    rw [radialIntegrand0_def, Real.cos_zero]
    exact div_neg_of_neg_of_pos (by norm_num) (by rw [Real.cos_zero] at hden_pos; exact hden_pos)
  have hpos : 0 < radialIntegrand0Printed 1 (1 / 8) 0 := by
    rw [radialIntegrand0Printed_def, Real.cos_zero]
    exact div_pos (by norm_num) (by rw [Real.cos_zero] at hden_pos; exact hden_pos)
  have hker := radialIntegrand0_eq_mul_deriv_polarNewtonianKernel (r := 1) (rb := 1 / 8) (θ := 0)
    (by rw [Real.cos_zero]; norm_num)
  have hne : radialIntegrand0Printed 1 (1 / 8) 0 ≠
      (1 / 8 : ℝ) * deriv (fun s ↦ polarNewtonianKernel (1 / 8) s 0 0 0) 1 := by linarith
  have hx : radialIntegrand0 1 (1 / 8) 0 = (1 / 8 : ℝ) * forceXKernel 1 0 (1 / 8) 0 := by
    rw [radialIntegrand0_def, forceXKernel_apply, Real.cos_zero]
    have hpow : (1 / 8 : ℝ) ^ 2 + 1 ^ 2 - 2 * 1 * (1 / 8) * 1 =
        ((1 / 8 : ℝ) - 1) ^ 2 + (0 - 0) ^ 2 := by ring
    rw [hpow]; ring
  have hd2 : d2RadialForce 1 1 (1 / 4) (1 / 8) < 0 := by
    have hpi : (0 : ℝ) < pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [d2RadialForce_apply, ite_eq_left_iff.mpr fun h ↦ by linarith]
    norm_num; linarith
  exact ⟨hneg, hpos, hne, hx, hd2⟩

/-- For an inner-ring disk supported inside $[0, r_{1/2})$, the discrete attractive radial force
`polarMethodForceR` is strictly negative (inward), opposite to the repulsive printed sign. -/
theorem polarMethodForceR_innerDisk_neg (g : PolarGrid) (i j : Fin g.numZones) :
    let σ₀ : ℝ → ℝ → ℝ := fun r _ ↦ if r < g.rEdge 0 then 1 else 0
    polarMethodForceR g σ₀ i j < 0 ∧
      0 < ∑ j' : Fin g.numZones,
        ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
          ∫ rb in (0 : ℝ)..g.rEdge 0,
            radialIntegrand0Printed (g.rCenter i) rb (tb - g.thetaCenter j) := by
  intro σ₀
  have hr0_pos : 0 < g.rEdge 0 := g.rEdge_pos 0
  have hr_lt_center : ∀ k : Fin g.numZones, g.rEdge 0 < g.rCenter k := fun k ↦ by
    have h0 : g.rEdge 0 ≤ g.rEdge k.val := by
      rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
      · rw [hk0]
      · exact (g.rEdge_strictMono hkpos (by omega)).le
    have h1 : g.rEdge 0 < g.rEdge (k.val + 1) := g.rEdge_strictMono (Nat.succ_pos _) k.isLt
    rw [g.rCenter_def]; linarith
  have hσ_center : ∀ k j' : Fin g.numZones, σ₀ (g.rCenter k) (g.thetaCenter j') = 0 := fun k j' ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (hr_lt_center k).le)
  have hderiv_center : ∀ k j' : Fin g.numZones,
      deriv (fun r ↦ σ₀ r (g.thetaCenter j')) (g.rCenter k) = 0 := fun k j' ↦ by
    have hev : (fun r ↦ σ₀ r (g.thetaCenter j')) =ᶠ[nhds (g.rCenter k)] (fun _ ↦ 0) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds (hr_lt_center k)) fun r hr ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hr))
    rw [hev.deriv_eq, deriv_const]
  have hσ_inner : ∀ j' : Fin g.numZones, σ₀ (g.rEdge 0 / 2) (g.thetaCenter j') = 1 := fun j' ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : g.rEdge 0 / 2 < g.rEdge 0) h
  have hderiv_inner : ∀ j' : Fin g.numZones,
      deriv (fun r ↦ σ₀ r (g.thetaCenter j')) (g.rEdge 0 / 2) = 0 := fun j' ↦ by
    have hev : (fun r ↦ σ₀ r (g.thetaCenter j')) =ᶠ[nhds (g.rEdge 0 / 2)] (fun _ ↦ 1) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds (by linarith)) fun r hr ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hr h
    rw [hev.deriv_eq, deriv_const]
  have hderiv_theta : ∀ r θ : ℝ, deriv (fun t ↦ σ₀ r t) θ = 0 := fun r θ ↦ deriv_const θ _
  have hval : polarMethodForceR g σ₀ i j =
      ∑ j' : Fin g.numZones, polarKernelR0Inner g i j j' := by
    simp only [polarMethodForceR_def, polarForceR_apply, polarForceR0_def, polarForceRR_def,
      polarForceRTheta_def, hσ_center, hderiv_center, hσ_inner, hderiv_inner, hderiv_theta,
      zero_mul, one_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
  set r := g.rCenter i; set r0 := g.rEdge 0; set θj := g.thetaCenter j
  have hr0_lt : r0 < r := hr_lt_center i
  have hterm_neg : ∀ j' : Fin g.numZones, polarKernelR0Inner g i j j' < 0 := fun j' ↦ by
    set t0 := g.thetaEdge j'.val; set t1 := g.thetaEdge (j'.val + 1)
    have ht_le : t0 ≤ t1 := by
      change g.thetaEdge j'.val ≤ g.thetaEdge (j'.val + 1)
      rw [g.thetaEdge_def, g.thetaEdge_def]; push_cast; linarith [g.dTheta_pos]
    have ht_lt : t0 < t1 := by
      change g.thetaEdge j'.val < g.thetaEdge (j'.val + 1)
      rw [g.thetaEdge_def, g.thetaEdge_def]; push_cast; linarith [g.dTheta_pos]
    have hQ : ∀ p ∈ Set.Icc t0 t1 ×ˢ Set.Icc (0 : ℝ) r0,
        0 < p.2 ^ 2 + r ^ 2 - 2 * r * p.2 * cos (p.1 - θj) := by
      rintro ⟨tb, rb⟩ ⟨_, hrb⟩
      have hrb0 : 0 ≤ rb := hrb.1
      have hrb_lt : rb < r := hrb.2.trans_lt hr0_lt
      have hpos1 : 0 < (r - rb) ^ 2 := sq_pos_of_pos (sub_pos.mpr hrb_lt)
      have hpos2 : 0 ≤ 2 * r * rb * (1 - cos (tb - θj)) :=
        mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (hr0_pos.trans hr0_lt).le) hrb0)
          (sub_nonneg.mpr (Real.cos_le_one _))
      linarith [show rb ^ 2 + r ^ 2 - 2 * r * rb * cos (tb - θj) =
        (r - rb) ^ 2 + 2 * r * rb * (1 - cos (tb - θj)) by ring]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ -radialIntegrand0 r p.2 (p.1 - θj))
        (Set.Icc t0 t1 ×ˢ Set.Icc (0 : ℝ) r0) := by
      simp_rw [radialIntegrand0_apply, neg_div, neg_neg]
      exact ContinuousOn.div (by fun_prop)
        (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (hQ x hx).ne')
        fun x hx ↦ (Real.rpow_pos_of_pos (hQ x hx) _).ne'
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ -radialIntegrand0 r p.2 (p.1 - θj))
        ((volume.restrict (Set.Ioc t0 t1)).prod (volume.restrict (Set.Ioc (0 : ℝ) r0))) := by
      rw [Measure.prod_restrict]
      exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hint_outer : IntervalIntegrable
        (fun tb ↦ ∫ rb in (0 : ℝ)..r0, -radialIntegrand0 r rb (tb - θj)) volume t0 t1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_le]
      have h' := hint_prod.integral_prod_left
      simp only [← intervalIntegral.integral_of_le hr0_pos.le] at h'
      exact h'
    set c : ℝ := (r0 / 2) * (r - r0) / (r + r0) ^ 3
    have hc_pos : 0 < c := by
      have : 0 < r - r0 := sub_pos.mpr hr0_lt
      have : 0 < r + r0 := by linarith
      positivity
    have hmid_mem : r0 / 2 ∈ Set.uIcc (0 : ℝ) r0 := by
      rw [Set.uIcc_of_le hr0_pos.le]; constructor <;> linarith
    have hinner_lb : ∀ tb ∈ Set.Icc t0 t1,
        (r0 / 2) * c ≤ ∫ rb in (0 : ℝ)..r0, -radialIntegrand0 r rb (tb - θj) := fun tb htb ↦ by
      have hci : IntervalIntegrable (fun rb ↦ -radialIntegrand0 r rb (tb - θj)) volume 0 r0 :=
        (hcont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun rb hrb ↦ ⟨htb, by simpa [Set.uIcc_of_le hr0_pos.le] using hrb⟩).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hci.mono_set (Set.uIcc_subset_uIcc_left hmid_mem))
        (hci.mono_set (Set.uIcc_subset_uIcc_right hmid_mem))
      have hp1 : 0 ≤ ∫ rb in (0 : ℝ)..(r0 / 2), -radialIntegrand0 r rb (tb - θj) := by
        refine intervalIntegral.integral_nonneg (by linarith) fun rb hrb ↦ ?_
        have hqp := hQ (tb, rb) ⟨htb, hrb.1, by linarith [hrb.2]⟩
        rw [radialIntegrand0_def, neg_div, neg_neg]
        refine div_nonneg (mul_nonneg hrb.1 ?_) (Real.rpow_pos_of_pos hqp _).le
        have h1m : 0 ≤ rb * (1 - cos (tb - θj)) :=
          mul_nonneg hrb.1 (sub_nonneg.mpr (Real.cos_le_one _))
        linarith [hrb.2]
      have hp2 : (r0 / 2) * c ≤
          ∫ rb in (r0 / 2)..r0, -radialIntegrand0 r rb (tb - θj) := by
        have hconst : (r0 / 2) * c = ∫ _ in (r0 / 2)..r0, c := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const
          (hci.mono_set (Set.uIcc_subset_uIcc_right hmid_mem))
          fun rb hrb ↦ ?_
        have hqp := hQ (tb, rb) ⟨htb, by linarith [hrb.1], hrb.2⟩
        have hden_le : (rb ^ 2 + r ^ 2 - 2 * r * rb * cos (tb - θj)) ^ ((3 : ℝ) / 2) ≤
            (r + r0) ^ 3 := by
          have hrb_nonneg : 0 ≤ rb := by linarith [hrb.1, hr0_pos]
          have h1p : 0 ≤ 2 * r * rb * (1 + cos (tb - θj)) :=
            mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (hr0_pos.trans hr0_lt).le) hrb_nonneg)
              (by linarith [Real.neg_one_le_cos (tb - θj)])
          have hsq : rb ^ 2 + r ^ 2 - 2 * r * rb * cos (tb - θj) ≤ (r + r0) ^ 2 := by
            have hrb_sq : rb ^ 2 ≤ r0 ^ 2 := by nlinarith [hrb.2]
            have hcross : 2 * r * rb ≤ 2 * r * r0 := by nlinarith [hrb.2, hr0_lt]
            linarith [show rb ^ 2 + r ^ 2 - 2 * r * rb * cos (tb - θj) =
              rb ^ 2 + r ^ 2 + 2 * r * rb - 2 * r * rb * (1 + cos (tb - θj)) by ring,
              show (r + r0) ^ 2 = r0 ^ 2 + r ^ 2 + 2 * r * r0 by ring]
          calc
            (rb ^ 2 + r ^ 2 - 2 * r * rb * cos (tb - θj)) ^ ((3 : ℝ) / 2)
                ≤ ((r + r0) ^ 2) ^ ((3 : ℝ) / 2) :=
              Real.rpow_le_rpow hqp.le hsq (by norm_num)
            _ = (r + r0) ^ 3 := by
              rw [← Real.rpow_natCast (r + r0) 2, ← Real.rpow_mul (by linarith)]
              norm_num
        have hnum_ge : (r0 / 2) * (r - r0) ≤ rb * (r - rb * cos (tb - θj)) := by
          have hrb_nonneg : 0 ≤ rb := by linarith [hrb.1, hr0_pos]
          have h1m : 0 ≤ rb * (1 - cos (tb - θj)) :=
            mul_nonneg hrb_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
          have h1 : r - r0 ≤ r - rb * cos (tb - θj) := by linarith [hrb.2]
          nlinarith [hrb.1]
        rw [radialIntegrand0_def, neg_div, neg_neg]
        exact div_le_div₀ (by nlinarith [hrb.1]) hnum_ge (Real.rpow_pos_of_pos hqp _) hden_le
      linarith
    have htot_pos : 0 < -polarKernelR0Inner g i j j' := by
      have hneg_eq : -polarKernelR0Inner g i j j' =
          ∫ tb in t0..t1, ∫ rb in (0 : ℝ)..r0, -radialIntegrand0 r rb (tb - θj) := by
        rw [polarKernelR0Inner_def, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun tb _ ↦ ?_
        rw [intervalIntegral.integral_neg]
      rw [hneg_eq]
      have hconst_pos : 0 < (t1 - t0) * ((r0 / 2) * c) :=
        mul_pos (sub_pos.mpr ht_lt) (mul_pos (by linarith) hc_pos)
      have hmono := intervalIntegral.integral_mono_on ht_lt.le intervalIntegrable_const
        hint_outer hinner_lb
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    linarith
  have hsum_neg : polarMethodForceR g σ₀ i j < 0 := by
    rw [hval]
    exact Finset.sum_neg (fun j' _ ↦ hterm_neg j') ⟨⟨0, g.numZones_pos⟩, Finset.mem_univ _⟩
  have hsum_pos : 0 < ∑ j' : Fin g.numZones,
      ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
        ∫ rb in (0 : ℝ)..g.rEdge 0,
          radialIntegrand0Printed (g.rCenter i) rb (tb - g.thetaCenter j) := by
    have heq : (∑ j' : Fin g.numZones,
        ∫ tb in g.thetaEdge j'.val..g.thetaEdge (j'.val + 1),
          ∫ rb in (0 : ℝ)..g.rEdge 0,
            radialIntegrand0Printed (g.rCenter i) rb (tb - g.thetaCenter j)) =
        -polarMethodForceR g σ₀ i j := by
      rw [hval, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [polarKernelR0Inner_def, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun tb _ ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun rb _ ↦ ?_
      rw [radialIntegrand0_eq_neg_printed, neg_neg]
    rw [heq]; linarith
  exact ⟨hsum_neg, hsum_pos⟩

/-- Exact corner evaluation of `polarKernelThetaR` on any cell avoiding
$\bar{\theta} - \theta_j \in 2\pi\mathbb{Z}$ via `antiThetaRRepaired` and the splitting term
$(1 - r_{i'}/r_i)\,\mathcal{K}^{\theta,0,\mathrm{dimless}}$. -/
theorem polarKernelThetaR_eq_corner (g : PolarGrid) (i i' j j' : Fin g.numZones)
    (hcos : ∀ tb ∈ Set.uIcc (g.thetaEdge j'.val) (g.thetaEdge (j'.val + 1)),
      cos (tb - g.thetaCenter j) < 1) :
    polarKernelThetaR g i i' j j' =
      (g.rCenter i ^ 2)⁻¹ *
        ((antiThetaRRepaired (g.rCenter i) (g.rEdge (i'.val + 1))
            (g.thetaEdge (j'.val + 1) - g.thetaCenter j) -
          antiThetaRRepaired (g.rCenter i) (g.rEdge i'.val)
            (g.thetaEdge (j'.val + 1) - g.thetaCenter j)) -
         (antiThetaRRepaired (g.rCenter i) (g.rEdge (i'.val + 1))
            (g.thetaEdge j'.val - g.thetaCenter j) -
          antiThetaRRepaired (g.rCenter i) (g.rEdge i'.val)
            (g.thetaEdge j'.val - g.thetaCenter j))) +
      (1 - g.rCenter i' / g.rCenter i) * polarKernelTheta0Dimless g i i' j j' := by
  set r := g.rCenter i; set r' := g.rCenter i'
  set r0 := g.rEdge i'.val; set r1 := g.rEdge (i'.val + 1)
  set t0 := g.thetaEdge j'.val; set t1 := g.thetaEdge (j'.val + 1); set θj := g.thetaCenter j
  have hrc : 0 < r := g.rCenter_pos i
  have hr0 : 0 ≤ r0 := (g.rEdge_pos i'.val).le
  have hr_le : r0 ≤ r1 := (g.rEdge_strictMono (Nat.lt_succ_self _) i'.isLt).le
  have ht_le : t0 ≤ t1 := by
    change g.thetaEdge j'.val ≤ g.thetaEdge (j'.val + 1)
    rw [g.thetaEdge_def, g.thetaEdge_def]; push_cast; linarith [g.dTheta_pos]
  have hcos_Icc : ∀ tb ∈ Set.Icc t0 t1, cos (tb - θj) < 1 := by
    rw [Set.uIcc_of_le ht_le] at hcos; exact hcos
  have hQ : ∀ p ∈ Set.Icc t0 t1 ×ˢ Set.Icc r0 r1,
      0 < p.2 ^ 2 + r ^ 2 - 2 * r * p.2 * cos (p.1 - θj) := by
    rintro ⟨tb, rb⟩ ⟨htb, hrb⟩
    have hposQ := azimuthal_radial_antideriv_pos hrc (hr0.trans hrb.1) (hcos_Icc tb htb)
    rw [show rb ^ 2 + r ^ 2 - 2 * r * rb * cos (tb - θj) =
      r ^ 2 * (1 + (rb / r) ^ 2 - 2 * (rb / r) * cos (tb - θj)) by field_simp [hrc.ne']; ring]
    exact mul_pos (sq_pos_of_pos hrc) hposQ
  have hcont_az : ContinuousOn (fun p : ℝ × ℝ ↦ azimuthalIntegrand0 r p.2 (p.1 - θj))
      (Set.Icc t0 t1 ×ˢ Set.Icc r0 r1) := by
    simp_rw [azimuthalIntegrand0_apply]
    refine ContinuousOn.div (by fun_prop)
      (ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (hQ x hx).ne')
      fun x hx ↦ (Real.rpow_pos_of_pos (hQ x hx) _).ne'
  have hcont_az_r : ContinuousOn
      (fun p : ℝ × ℝ ↦ r * azimuthalIntegrand0 r p.2 (p.1 - θj) * (p.2 - r))
      (Set.Icc t0 t1 ×ˢ Set.Icc r0 r1) :=
    (continuousOn_const.mul hcont_az).mul (by fun_prop)
  have hint_prod0 : Integrable (fun p : ℝ × ℝ ↦ azimuthalIntegrand0 r p.2 (p.1 - θj))
      ((volume.restrict (Set.Ioc t0 t1)).prod (volume.restrict (Set.Ioc r0 r1))) := by
    rw [Measure.prod_restrict]
    exact (hcont_az.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_prod1 : Integrable
      (fun p : ℝ × ℝ ↦ r * azimuthalIntegrand0 r p.2 (p.1 - θj) * (p.2 - r))
      ((volume.restrict (Set.Ioc t0 t1)).prod (volume.restrict (Set.Ioc r0 r1))) := by
    rw [Measure.prod_restrict]
    exact (hcont_az_r.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_outer0 : IntervalIntegrable
      (fun tb ↦ ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj)) volume t0 t1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_le]
    have h' := hint_prod0.integral_prod_left
    simp only [← intervalIntegral.integral_of_le hr_le] at h'
    exact h'
  have hint_outer1 : IntervalIntegrable
      (fun tb ↦ ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) volume t0 t1 := by
    have hint' : IntervalIntegrable
        (fun tb ↦ ∫ rb in r0..r1, r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r))
        volume t0 t1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht_le]
      have h' := hint_prod1.integral_prod_left
      simp only [← intervalIntegral.integral_of_le hr_le] at h'
      exact h'
    have heq : (fun tb ↦ ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) =
        fun tb ↦ r⁻¹ * ∫ rb in r0..r1, r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r) := by
      ext tb; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun rb _ ↦ ?_
      field_simp [hrc.ne']
    rw [heq]; exact hint'.const_mul r⁻¹
  have hsplit : polarKernelThetaR g i i' j j' =
      (r ^ 2)⁻¹ * (∫ tb in t0..t1, ∫ rb in r0..r1,
        r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) +
      (1 - r' / r) * polarKernelTheta0Dimless g i i' j j' := by
    rw [polarKernelThetaR_def, polarKernelTheta0Dimless_def]
    have hinner_split : ∀ tb ∈ Set.uIcc t0 t1,
        (∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) * (rb - r')) =
          (∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) +
            (r - r') * ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) := fun tb htb ↦ by
      rw [Set.uIcc_of_le ht_le] at htb
      have hci0 : ContinuousOn (fun rb ↦ azimuthalIntegrand0 r rb (tb - θj)) (Set.uIcc r0 r1) := by
        rw [Set.uIcc_of_le hr_le]
        exact hcont_az.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun rb hrb ↦ ⟨htb, hrb⟩
      have hci1 : ContinuousOn (fun rb ↦ azimuthalIntegrand0 r rb (tb - θj) * (rb - r))
          (Set.uIcc r0 r1) := hci0.mul (by fun_prop)
      have hpt : ∀ rb, azimuthalIntegrand0 r rb (tb - θj) * (rb - r') =
          azimuthalIntegrand0 r rb (tb - θj) * (rb - r) +
            (r - r') * azimuthalIntegrand0 r rb (tb - θj) := fun rb ↦ by ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_add hci1.intervalIntegrable
          (hci0.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul]
    change r⁻¹ * (∫ tb in t0..t1, ∫ rb in r0..r1,
        azimuthalIntegrand0 r rb (tb - θj) * (rb - r')) = _
    rw [intervalIntegral.integral_congr hinner_split,
      intervalIntegral.integral_add hint_outer1 (hint_outer0.const_mul _),
      intervalIntegral.integral_const_mul]
    have hmul_r : (r ^ 2)⁻¹ * (∫ tb in t0..t1, ∫ rb in r0..r1,
        r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) =
        r⁻¹ * ∫ tb in t0..t1, ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) * (rb - r) := by
      have heq_in : ∀ tb, (∫ rb in r0..r1, r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) =
          r * ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) * (rb - r) := fun tb ↦ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun rb _ ↦ by ring
      simp_rw [heq_in, intervalIntegral.integral_const_mul]
      field_simp [hrc.ne']
    rw [hmul_r]
    change r⁻¹ * ((∫ tb in t0..t1, ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) +
        (r - r') * ∫ tb in t0..t1, ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj)) =
      r⁻¹ * (∫ tb in t0..t1, ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) +
        (1 - r' / r) * ∫ tb in t0..t1, ∫ rb in r0..r1, azimuthalIntegrand0 r rb (tb - θj)
    have hfrac : r⁻¹ * (r - r') = 1 - r' / r := by field_simp [hrc.ne']
    rw [mul_add, ← mul_assoc, hfrac]
  have hswap : (∫ tb in t0..t1, ∫ rb in r0..r1,
      r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) =
      ∫ rb in r0..r1, ∫ tb in t0..t1, r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r) := by
    simp only [intervalIntegral.integral_of_le ht_le, intervalIntegral.integral_of_le hr_le]
    exact integral_integral_swap hint_prod1
  have hinner : ∀ rb ∈ Set.uIcc r0 r1,
      (∫ tb in t0..t1, r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) =
        deriv (fun u ↦ antiThetaRRepaired r u (t1 - θj)) rb -
          deriv (fun u ↦ antiThetaRRepaired r u (t0 - θj)) rb := fun rb hrb ↦ by
    rw [Set.uIcc_of_le hr_le] at hrb
    have hrb0 : 0 ≤ rb := hr0.trans hrb.1
    have hd : ∀ tb ∈ Set.uIcc t0 t1,
        HasDerivAt (fun s ↦ deriv (fun u ↦ antiThetaRRepaired r u (s - θj)) rb)
          (r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) tb := fun tb htb ↦ by
      have hd0 := hasDerivAt_deriv_rb_antiThetaRRepaired hrc hrb0 (hcos tb htb)
      have hsub : HasDerivAt (fun s : ℝ ↦ s - θj) 1 tb := by
        simpa only [sub_eq_add_neg] using (hasDerivAt_id' tb).add_const (-θj)
      refine (hd0.comp tb hsub).congr_deriv ?_
      rw [azimuthalIntegrand0_apply]; ring
    have hci : ContinuousOn (fun tb ↦ r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r))
        (Set.uIcc t0 t1) := by
      rw [Set.uIcc_of_le ht_le]
      exact hcont_az_r.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
        fun tb htb ↦ ⟨htb, hrb⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable
  have hd_diff : ∀ rb ∈ Set.uIcc r0 r1,
      HasDerivAt (fun u ↦ antiThetaRRepaired r u (t1 - θj) - antiThetaRRepaired r u (t0 - θj))
        (deriv (fun u ↦ antiThetaRRepaired r u (t1 - θj)) rb -
          deriv (fun u ↦ antiThetaRRepaired r u (t0 - θj)) rb) rb := fun rb hrb ↦ by
    rw [Set.uIcc_of_le hr_le] at hrb
    have hrb0 : 0 ≤ rb := hr0.trans hrb.1
    have hd1 := hasDerivAt_rb_antiThetaRRepaired hrc hrb0 (hcos_Icc t1 ⟨ht_le, le_rfl⟩)
    have hd0 := hasDerivAt_rb_antiThetaRRepaired hrc hrb0 (hcos_Icc t0 ⟨le_rfl, ht_le⟩)
    refine (hd1.fun_sub hd0).congr_deriv ?_
    rw [hd1.deriv, hd0.deriv]
  have hcont_diff : ContinuousOn (fun rb ↦
      deriv (fun u ↦ antiThetaRRepaired r u (t1 - θj)) rb -
        deriv (fun u ↦ antiThetaRRepaired r u (t0 - θj)) rb) (Set.uIcc r0 r1) := by
    have h1 : ∀ c : ℝ, cos c < 1 → ContinuousOn (fun rb ↦
        deriv (fun u ↦ antiThetaRRepaired r u c) rb) (Set.Icc r0 r1) := fun c hc ↦ by
      have heq : Set.EqOn (fun rb ↦ deriv (fun u ↦ antiThetaRRepaired r u c) rb)
          (fun rb ↦ -(rb * (rb - r)) / (r * polarDist (rb / r) c)) (Set.Icc r0 r1) :=
        fun rb hrb ↦ (hasDerivAt_rb_antiThetaRRepaired hrc (hr0.trans hrb.1) hc).deriv
      refine ContinuousOn.congr ?_ heq
      refine (continuousOn_id.mul (continuousOn_id.sub continuousOn_const)).neg.div
        (continuousOn_const.mul ?_) fun rb hrb ↦ ?_
      · simp_rw [polarDist_apply]; exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
      · exact mul_ne_zero hrc.ne'
          (Real.sqrt_pos.mpr (azimuthal_radial_antideriv_pos hrc (hr0.trans hrb.1) hc)).ne'
    rw [Set.uIcc_of_le hr_le]
    exact (h1 (t1 - θj) (hcos_Icc t1 ⟨ht_le, le_rfl⟩)).sub
      (h1 (t0 - θj) (hcos_Icc t0 ⟨le_rfl, ht_le⟩))
  have heval_anti : (∫ rb in r0..r1, ∫ tb in t0..t1,
      r * azimuthalIntegrand0 r rb (tb - θj) * (rb - r)) =
      (antiThetaRRepaired r r1 (t1 - θj) - antiThetaRRepaired r r0 (t1 - θj)) -
        (antiThetaRRepaired r r1 (t0 - θj) - antiThetaRRepaired r r0 (t0 - θj)) := by
    rw [intervalIntegral.integral_congr hinner]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_diff
      hcont_diff.intervalIntegrable
    linarith [hftc]
  rw [hsplit, hswap, heval_anti]

end PolarRadialSignWitnessAndThetaRCorner

end Papers.arxiv_1210_1912
