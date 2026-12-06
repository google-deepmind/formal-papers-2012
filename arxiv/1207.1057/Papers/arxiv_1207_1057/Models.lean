module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Kitavtsev, "Coarsening rates for the
   dynamics of slipping droplets", arXiv:1207.1057, https://arxiv.org/abs/1207.1057, DOI:
   https://doi.org/10.1017/S0956792513000314. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lubrication PDE Models and Contact-Line Integral

This file formalizes Section 1, the droplet core and contact-line ODE analysis of Section 2, and
Appendix A of Georgy Kitavtsev, "Coarsening rates for the dynamics of slipping droplets"
(`arXiv:1207.1057`), under standard Lean axioms.

## Main declarations

* `intermolecularPotential`, `scaledPotential`, `disjoiningPressure`, `maxPressure`:
  van der Waals / Born potential $\mathcal{U}(H)$, rescaled potential $U_\varepsilon(h)$,
  repaired disjoining pressure $\Pi_\varepsilon(h) = \varepsilon^2 / h^3 - \varepsilon^3 / h^4$,
  minimum at $H = 1$, maximum of $\mathcal{U}'$ at $H^* = 4/3$, and $P_{\max}(\varepsilon)$.
* `IsStrongSlipSolution`, `IsFreeFilmSolution`, `IsWeakSlipSolution`, `IsNoSlipSolution`,
  `IsIntermediateSlipSolution`: classical solution predicates on $(0, L) \times (0, T)$ with
  `_iff` characterizations, zero-flux boundary conditions, steady flat-film witnesses, and mass
  conservation theorems.
* `dropletCoreProfile`, `dropletPressure`, `integral_dropletCoreProfile`: leading-order parabolic
  droplet core profile, contact-line slopes $\pm 1/\sqrt{3\sigma}$, constant curvature pressure,
  and cross-sectional volume $2 R^2 / (3\sqrt{3\sigma})$.
* `hasDerivAt_contactLineEnergy`, `contactLineEnergy_eq_of_tendsto`,
  `tendsto_sqrt_potential_diff_atTop`: first integral of the contact-line ODE and asymptotic
  matching slope $1/\sqrt{3\sigma}$ as $H \to +\infty$.
* `contactLineIntegral`, `contactLineIntegral_eq`, `integral_Ioi_contactLineHIntegrand`,
  `integral_univ_contactLineProfile`: exact evaluation $I = (3 + \sqrt{3})/35$ and equivalence
  with the improper $H$-integral on $(1, \infty)$ and contact-line $z$-integral on $\mathbb{R}$.

## Source correspondence

* Eq. (1.4), (1.3), (2.38): `intermolecularPotential`, `scaledPotential`,
  `disjoiningPressure`, `maxPressure`.
* Eq. (1.2), (1.9), (1.7), (1.1), (1.10), (1.6), (1.8): `IsStrongSlipSolution`,
  `IsFreeFilmSolution`, `IsWeakSlipSolution`, `IsNoSlipSolution`,
  `IsIntermediateSlipSolution`.
* Eq. (2.8), (2.9), (2.5a): `dropletCoreProfile`, `dropletPressure`,
  `contactLineEnergy_eq_of_tendsto`.
* Eq. (2.16) and Appendix A: `contactLineIntegral`, `contactLineIntegral_eq`,
  `integral_Ioi_contactLineHIntegrand`, `integral_univ_contactLineProfile`.

## Formalization Notes

* Eq. (1.3) writes $\Pi_\varepsilon(h) = \varepsilon^2 / h^3 - \varepsilon^2 / h^4$, missing
  a factor of $\varepsilon$ in the second numerator relative to $U_\varepsilon'(h)$. Here
  `disjoiningPressure` uses the repaired expression $\varepsilon^2 / h^3 - \varepsilon^3 / h^4$.
* Eq. (2.16) and Appendix A state $I = 1 / (35(3 + \sqrt{3}))$, whereas the exact integral
  evaluates to $(3 + \sqrt{3}) / 35$ (`contactLineIntegral_eq`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

open scoped Interval

namespace Papers.arxiv_1207_1057

/-! ### Section 1A: Intermolecular potential, disjoining pressure, and critical points -/

section Potential

/-- Dimensionless intermolecular potential $\mathcal{U}(H) = -1/(2 H^2) + 1/(3 H^3)$. -/
def intermolecularPotential (H : ℝ) : ℝ :=
  -1 / (2 * H ^ 2) + 1 / (3 * H ^ 3)

lemma intermolecularPotential_def (H : ℝ) :
    intermolecularPotential H = -1 / (2 * H ^ 2) + 1 / (3 * H ^ 3) := rfl

@[simp]
lemma intermolecularPotential_one : intermolecularPotential 1 = -1 / 6 := by
  rw [intermolecularPotential_def]
  norm_num

/-- Exact algebraic factorization of $\mathcal{U}(H) - \mathcal{U}(1)$ for $H \neq 0$. -/
theorem intermolecularPotential_sub_one {H : ℝ} (hH : H ≠ 0) :
    intermolecularPotential H - intermolecularPotential 1 =
      (H - 1) ^ 2 * (H + 2) / (6 * H ^ 3) := by
  rw [intermolecularPotential_def, intermolecularPotential_one]
  field_simp
  ring

/-- The intermolecular potential strictly exceeds $\mathcal{U}(1)$ for $H > 0$, $H \neq 1$. -/
theorem intermolecularPotential_one_lt {H : ℝ} (hH : 0 < H) (hne : H ≠ 1) :
    intermolecularPotential 1 < intermolecularPotential H := by
  rw [← sub_pos, intermolecularPotential_sub_one hH.ne']
  have hsq : 0 < (H - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  positivity

/-- $\mathcal{U}(H)$ attains its global minimum on $(0, \infty)$ at $H = 1$. -/
theorem isMinOn_intermolecularPotential :
    IsMinOn intermolecularPotential (Set.Ioi 0) 1 := by
  intro H hH
  rw [Set.mem_Ioi] at hH
  by_cases hne : H = 1
  · simp [hne]
  · exact (intermolecularPotential_one_lt hH hne).le

/-- Derivative of $\mathcal{U}(H)$ for $H \neq 0$: $\mathcal{U}'(H) = 1/H^3 - 1/H^4$. -/
theorem hasDerivAt_intermolecularPotential {H : ℝ} (hH : H ≠ 0) :
    HasDerivAt intermolecularPotential (1 / H ^ 3 - 1 / H ^ 4) H := by
  unfold intermolecularPotential
  have hd2 : HasDerivAt (fun x : ℝ => -1 / (2 * x ^ 2)) (1 / H ^ 3) H := by
    have hpow : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * H ^ 1)) H :=
      (hasDerivAt_pow 2 H).const_mul 2
    have hne : 2 * H ^ 2 ≠ 0 := by positivity [sq_pos_of_ne_zero hH]
    convert (hasDerivAt_const H (-1 : ℝ)).div hpow hne using 1
    field_simp
    ring
  have hd3 : HasDerivAt (fun x : ℝ => 1 / (3 * x ^ 3)) (-1 / H ^ 4) H := by
    have hpow : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * H ^ 2)) H :=
      (hasDerivAt_pow 3 H).const_mul 3
    have hne : 3 * H ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hH)
    convert (hasDerivAt_const H (1 : ℝ)).div hpow hne using 1
    field_simp
    ring
  convert hd2.add hd3 using 1
  ring

theorem deriv_intermolecularPotential {H : ℝ} (hH : H ≠ 0) :
    deriv intermolecularPotential H = 1 / H ^ 3 - 1 / H ^ 4 :=
  (hasDerivAt_intermolecularPotential hH).deriv

/-- Rescaled intermolecular potential $U_\varepsilon(h) = \mathcal{U}(h / \varepsilon)$. -/
def scaledPotential (ε h : ℝ) : ℝ :=
  intermolecularPotential (h / ε)

lemma scaledPotential_def (ε h : ℝ) :
    scaledPotential ε h = intermolecularPotential (h / ε) := rfl

/-- Repaired disjoining pressure $\Pi_\varepsilon(h) = \varepsilon^2 / h^3 - \varepsilon^3 / h^4$,
equal to the exact derivative $U_\varepsilon'(h)$. -/
def disjoiningPressure (ε h : ℝ) : ℝ :=
  ε ^ 2 / h ^ 3 - ε ^ 3 / h ^ 4

lemma disjoiningPressure_def (ε h : ℝ) :
    disjoiningPressure ε h = ε ^ 2 / h ^ 3 - ε ^ 3 / h ^ 4 := rfl

/-- Derivative of $U_\varepsilon(h)$ equals $\Pi_\varepsilon(h)$ for $\varepsilon \neq 0$,
$h \neq 0$. -/
theorem hasDerivAt_scaledPotential {ε h : ℝ} (hε : ε ≠ 0) (hh : h ≠ 0) :
    HasDerivAt (scaledPotential ε) (disjoiningPressure ε h) h := by
  have houter := hasDerivAt_intermolecularPotential (div_ne_zero hh hε)
  have hinner : HasDerivAt (fun x : ℝ => x / ε) (1 / ε) h := (hasDerivAt_id h).div_const ε
  have hcomp : HasDerivAt (scaledPotential ε)
      ((1 / (h / ε) ^ 3 - 1 / (h / ε) ^ 4) * (1 / ε)) h := houter.comp h hinner
  convert hcomp using 1
  rw [disjoiningPressure_def]
  field_simp

theorem deriv_scaledPotential {ε h : ℝ} (hε : ε ≠ 0) (hh : h ≠ 0) :
    deriv (scaledPotential ε) h = disjoiningPressure ε h :=
  (hasDerivAt_scaledPotential hε hh).deriv

/-- At $h = \varepsilon \neq 0$, the disjoining pressure vanishes. -/
theorem disjoiningPressure_eq_zero_at_eps {ε : ℝ} (hε : ε ≠ 0) :
    disjoiningPressure ε ε = 0 := by
  rw [disjoiningPressure_def]
  field_simp
  ring

/-- For $\varepsilon > 0$, $U_\varepsilon$ attains its global minimum on $(0, \infty)$ at
$h = \varepsilon$. -/
theorem isMinOn_scaledPotential {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (scaledPotential ε) (Set.Ioi 0) ε := by
  intro h hh
  rw [Set.mem_Ioi] at hh
  simpa [scaledPotential_def, div_self hε.ne'] using
    isMinOn_intermolecularPotential (div_pos hh hε)

/-- Critical pressure threshold $P_{\max}(\varepsilon) = 27 / (256 \varepsilon)$. -/
def maxPressure (ε : ℝ) : ℝ :=
  27 / (256 * ε)

lemma maxPressure_def (ε : ℝ) : maxPressure ε = 27 / (256 * ε) := rfl

private theorem deriv_intermolecularPotential_le {H : ℝ} (hH : 0 < H) :
    1 / H ^ 3 - 1 / H ^ 4 ≤ 27 / 256 := by
  rw [← sub_nonneg]
  have hdiff :
      27 / 256 - (1 / H ^ 3 - 1 / H ^ 4) =
        (3 * H - 4) ^ 2 * (3 * H ^ 2 + 8 * H + 16) / (256 * H ^ 4) := by
    field_simp
    ring
  rw [hdiff]
  positivity

private theorem deriv_intermolecularPotential_at_four_thirds :
    (1 : ℝ) / (4 / 3 : ℝ) ^ 3 - 1 / (4 / 3 : ℝ) ^ 4 = 27 / 256 := by norm_num

/-- At $H^* = 4/3$, $\mathcal{U}'(4/3) = 27/256$. -/
theorem deriv_intermolecularPotential_four_thirds :
    deriv intermolecularPotential (4 / 3) = 27 / 256 := by
  rw [deriv_intermolecularPotential (by norm_num), deriv_intermolecularPotential_at_four_thirds]

/-- $\mathcal{U}'(H) = 1/H^3 - 1/H^4$ attains its global maximum $27/256$ on $(0, \infty)$ at
$H^* = 4/3$. -/
theorem isMaxOn_deriv_intermolecularPotential :
    IsMaxOn (fun H : ℝ => 1 / H ^ 3 - 1 / H ^ 4) (Set.Ioi 0) (4 / 3) := by
  intro H hH
  rw [Set.mem_Ioi] at hH
  change 1 / H ^ 3 - 1 / H ^ 4 ≤ 1 / (4 / 3 : ℝ) ^ 3 - 1 / (4 / 3 : ℝ) ^ 4
  rw [deriv_intermolecularPotential_at_four_thirds]
  exact deriv_intermolecularPotential_le hH

/-- `deriv intermolecularPotential` attains its global maximum on $(0, \infty)$ at $H^* = 4/3$. -/
theorem isMaxOn_deriv_intermolecularPotential' :
    IsMaxOn (deriv intermolecularPotential) (Set.Ioi 0) (4 / 3) := by
  intro H hH
  rw [Set.mem_Ioi] at hH
  change deriv intermolecularPotential H ≤ deriv intermolecularPotential (4 / 3)
  rw [deriv_intermolecularPotential hH.ne', deriv_intermolecularPotential_four_thirds]
  exact deriv_intermolecularPotential_le hH

/-- At $h = (4/3)\varepsilon$, the disjoining pressure equals $P_{\max}(\varepsilon)$. -/
theorem disjoiningPressure_at_critical {ε : ℝ} (hε : ε ≠ 0) :
    disjoiningPressure ε (4 / 3 * ε) = maxPressure ε := by
  rw [disjoiningPressure_def, maxPressure_def]
  field_simp
  ring

/-- For $\varepsilon > 0$, $\Pi_\varepsilon$ attains its global maximum $P_{\max}(\varepsilon)$
on $(0, \infty)$ at $h^* = (4/3)\varepsilon$. -/
theorem isMaxOn_disjoiningPressure {ε : ℝ} (hε : 0 < ε) :
    IsMaxOn (disjoiningPressure ε) (Set.Ioi 0) (4 / 3 * ε) := by
  intro h hh
  rw [Set.mem_Ioi] at hh
  change disjoiningPressure ε h ≤ disjoiningPressure ε (4 / 3 * ε)
  have h1 : disjoiningPressure ε h = (1 / ε) * (1 / (h / ε) ^ 3 - 1 / (h / ε) ^ 4) := by
    rw [disjoiningPressure_def]
    field_simp
  rw [h1, disjoiningPressure_at_critical hε.ne']
  have hle : 1 / (h / ε) ^ 3 - 1 / (h / ε) ^ 4 ≤ 27 / 256 :=
    deriv_intermolecularPotential_le (div_pos hh hε)
  calc
    (1 / ε) * (1 / (h / ε) ^ 3 - 1 / (h / ε) ^ 4) ≤ (1 / ε) * (27 / 256) := by gcongr
    _ = maxPressure ε := by rw [maxPressure_def]; ring

end Potential

/-! ### Section 1B: Lubrication PDE predicates and mass conservation -/

section PDEModels

/-- Weak-slip mobility $M(h) = h^3 + b h^2$. -/
def weakSlipMobility (b h : ℝ) : ℝ := h ^ 3 + b * h ^ 2

lemma weakSlipMobility_def (b h : ℝ) : weakSlipMobility b h = h ^ 3 + b * h ^ 2 := rfl

/-- Classical solution predicate on $(0, L) \times (0, T)$ for the strong-slip lubrication system
with zero-flux boundary conditions $u = 0$ and $\partial_x h = 0$ at $x = 0, L$. -/
def IsStrongSlipSolution (Re ν σ ε β L T : ℝ) (h u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    0 < h x t ∧
    ∃ (ht jx hx hxx ux hu_t huu_x hux_x p_x : ℝ),
      HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t * u y t) jx x ∧
      HasDerivAt (fun y => h y t) hx x ∧
      HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
      HasDerivAt (fun y => u y t) ux x ∧ HasDerivAt (fun s => h x s * u x s) hu_t t ∧
      HasDerivAt (fun y => h y t * u y t ^ 2) huu_x x ∧
      HasDerivAt (fun y => h y t * deriv (fun z => u z t) y) hux_x x ∧
      HasDerivAt (fun y =>
        σ * deriv (fun z => deriv (fun w => h w t) z) y -
          disjoiningPressure ε (h y t)) p_x x ∧
      Re * (ε * hu_t + huu_x) = ν * hux_x + h x t * p_x - u x t / β ∧ ε * ht = -jx) ∧
  (∀ t ∈ Set.Ioo 0 T,
    u 0 t = 0 ∧ u L t = 0 ∧
    HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L)

/-- Classical solution predicate on $(0, L) \times (0, T)$ for the free-film lubrication system
with zero-flux boundary conditions $u = 0$ and $\partial_x h = 0$ at $x = 0, L$. -/
def IsFreeFilmSolution (Re ν σ ε L T : ℝ) (h u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    0 < h x t ∧
    ∃ (ht jx hx hxx ux hu_t huu_x hux_x p_x : ℝ),
      HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t * u y t) jx x ∧
      HasDerivAt (fun y => h y t) hx x ∧
      HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
      HasDerivAt (fun y => u y t) ux x ∧ HasDerivAt (fun s => h x s * u x s) hu_t t ∧
      HasDerivAt (fun y => h y t * u y t ^ 2) huu_x x ∧
      HasDerivAt (fun y => h y t * deriv (fun z => u z t) y) hux_x x ∧
      HasDerivAt (fun y =>
        σ * deriv (fun z => deriv (fun w => h w t) z) y -
          disjoiningPressure ε (h y t)) p_x x ∧
      Re * (ε * hu_t + huu_x) = ν * hux_x + h x t * p_x ∧ ε * ht = -jx) ∧
  (∀ t ∈ Set.Ioo 0 T,
    u 0 t = 0 ∧ u L t = 0 ∧
    HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L)

/-- Classical solution predicate on $(0, L) \times (0, T)$ for the weak-slip lubrication equation
with zero-flux boundary conditions $\partial_x h = 0$ and $\partial_{xxx} h = 0$ at $x = 0, L$. -/
def IsWeakSlipSolution (σ ε b L T : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    0 < h x t ∧
    ∃ (ht hx hxx p_x flux_x : ℝ),
      HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t) hx x ∧
      HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
      HasDerivAt (fun y =>
        σ * deriv (fun z => deriv (fun w => h w t) z) y -
          disjoiningPressure ε (h y t)) p_x x ∧
      HasDerivAt (fun y =>
        weakSlipMobility b (h y t) *
          deriv (fun z =>
            σ * deriv (fun w => deriv (fun r => h r t) w) z -
              disjoiningPressure ε (h z t)) y) flux_x x ∧ ht = -flux_x) ∧
  (∀ t ∈ Set.Ioo 0 T,
    HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L ∧
    HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 0 ∧
    HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 L)

/-- Classical solution predicate on $(0, L) \times (0, T)$ for the no-slip lubrication equation
with zero-flux boundary conditions $\partial_x h = 0$ and $\partial_{xxx} h = 0$ at $x = 0, L$. -/
def IsNoSlipSolution (ε L T : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    0 < h x t ∧
    ∃ (ht hx hxx p_x flux_x : ℝ),
      HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t) hx x ∧
      HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
      HasDerivAt (fun y =>
        deriv (fun z => deriv (fun w => h w t) z) y -
          disjoiningPressure ε (h y t)) p_x x ∧
      HasDerivAt (fun y =>
        (h y t) ^ 3 *
          deriv (fun z =>
            deriv (fun w => deriv (fun r => h r t) w) z -
              disjoiningPressure ε (h z t)) y) flux_x x ∧ ht = -flux_x) ∧
  (∀ t ∈ Set.Ioo 0 T,
    HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L ∧
    HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 0 ∧
    HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 L)

/-- Classical solution predicate on $(0, L) \times (0, T)$ for the intermediate-slip lubrication
equation with zero-flux boundary conditions $\partial_x h = 0$ and $\partial_{xxx} h = 0$ at
$x = 0, L$. -/
def IsIntermediateSlipSolution (ε L T : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
    0 < h x t ∧
    ∃ (ht hx hxx p_x flux_x : ℝ),
      HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t) hx x ∧
      HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
      HasDerivAt (fun y =>
        deriv (fun z => deriv (fun w => h w t) z) y -
          disjoiningPressure ε (h y t)) p_x x ∧
      HasDerivAt (fun y =>
        (h y t) ^ 2 *
          deriv (fun z =>
            deriv (fun w => deriv (fun r => h r t) w) z -
              disjoiningPressure ε (h z t)) y) flux_x x ∧ ht = -flux_x) ∧
  (∀ t ∈ Set.Ioo 0 T,
    HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L ∧
    HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 0 ∧
    HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 L)

/-- Unfolding characterization for `IsStrongSlipSolution`. -/
theorem isStrongSlipSolution_iff (Re ν σ ε β L T : ℝ) (h u : ℝ → ℝ → ℝ) :
    IsStrongSlipSolution Re ν σ ε β L T h u ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        0 < h x t ∧
        ∃ (ht jx hx hxx ux hu_t huu_x hux_x p_x : ℝ),
          HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t * u y t) jx x ∧
          HasDerivAt (fun y => h y t) hx x ∧
          HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
          HasDerivAt (fun y => u y t) ux x ∧ HasDerivAt (fun s => h x s * u x s) hu_t t ∧
          HasDerivAt (fun y => h y t * u y t ^ 2) huu_x x ∧
          HasDerivAt (fun y => h y t * deriv (fun z => u z t) y) hux_x x ∧
          HasDerivAt (fun y =>
            σ * deriv (fun z => deriv (fun w => h w t) z) y -
              disjoiningPressure ε (h y t)) p_x x ∧
          Re * (ε * hu_t + huu_x) = ν * hux_x + h x t * p_x - u x t / β ∧ ε * ht = -jx) ∧
      (∀ t ∈ Set.Ioo 0 T,
        u 0 t = 0 ∧ u L t = 0 ∧
        HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L) :=
  Iff.rfl

/-- Unfolding characterization for `IsFreeFilmSolution`. -/
theorem isFreeFilmSolution_iff (Re ν σ ε L T : ℝ) (h u : ℝ → ℝ → ℝ) :
    IsFreeFilmSolution Re ν σ ε L T h u ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        0 < h x t ∧
        ∃ (ht jx hx hxx ux hu_t huu_x hux_x p_x : ℝ),
          HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t * u y t) jx x ∧
          HasDerivAt (fun y => h y t) hx x ∧
          HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
          HasDerivAt (fun y => u y t) ux x ∧ HasDerivAt (fun s => h x s * u x s) hu_t t ∧
          HasDerivAt (fun y => h y t * u y t ^ 2) huu_x x ∧
          HasDerivAt (fun y => h y t * deriv (fun z => u z t) y) hux_x x ∧
          HasDerivAt (fun y =>
            σ * deriv (fun z => deriv (fun w => h w t) z) y -
              disjoiningPressure ε (h y t)) p_x x ∧
          Re * (ε * hu_t + huu_x) = ν * hux_x + h x t * p_x ∧ ε * ht = -jx) ∧
      (∀ t ∈ Set.Ioo 0 T,
        u 0 t = 0 ∧ u L t = 0 ∧
        HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L) :=
  Iff.rfl

/-- Unfolding characterization for `IsWeakSlipSolution`. -/
theorem isWeakSlipSolution_iff (σ ε b L T : ℝ) (h : ℝ → ℝ → ℝ) :
    IsWeakSlipSolution σ ε b L T h ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        0 < h x t ∧
        ∃ (ht hx hxx p_x flux_x : ℝ),
          HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t) hx x ∧
          HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
          HasDerivAt (fun y =>
            σ * deriv (fun z => deriv (fun w => h w t) z) y -
              disjoiningPressure ε (h y t)) p_x x ∧
          HasDerivAt (fun y =>
            weakSlipMobility b (h y t) *
              deriv (fun z =>
                σ * deriv (fun w => deriv (fun r => h r t) w) z -
                  disjoiningPressure ε (h z t)) y) flux_x x ∧ ht = -flux_x) ∧
      (∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L ∧
        HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 0 ∧
        HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 L) :=
  Iff.rfl

/-- Unfolding characterization for `IsNoSlipSolution`. -/
theorem isNoSlipSolution_iff (ε L T : ℝ) (h : ℝ → ℝ → ℝ) :
    IsNoSlipSolution ε L T h ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        0 < h x t ∧
        ∃ (ht hx hxx p_x flux_x : ℝ),
          HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t) hx x ∧
          HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
          HasDerivAt (fun y =>
            deriv (fun z => deriv (fun w => h w t) z) y -
              disjoiningPressure ε (h y t)) p_x x ∧
          HasDerivAt (fun y =>
            (h y t) ^ 3 *
              deriv (fun z =>
                deriv (fun w => deriv (fun r => h r t) w) z -
                  disjoiningPressure ε (h z t)) y) flux_x x ∧ ht = -flux_x) ∧
      (∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L ∧
        HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 0 ∧
        HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 L) :=
  Iff.rfl

/-- Unfolding characterization for `IsIntermediateSlipSolution`. -/
theorem isIntermediateSlipSolution_iff (ε L T : ℝ) (h : ℝ → ℝ → ℝ) :
    IsIntermediateSlipSolution ε L T h ↔
      (∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
        0 < h x t ∧
        ∃ (ht hx hxx p_x flux_x : ℝ),
          HasDerivAt (fun s => h x s) ht t ∧ HasDerivAt (fun y => h y t) hx x ∧
          HasDerivAt (fun y => deriv (fun z => h z t) y) hxx x ∧
          HasDerivAt (fun y =>
            deriv (fun z => deriv (fun w => h w t) z) y -
              disjoiningPressure ε (h y t)) p_x x ∧
          HasDerivAt (fun y =>
            (h y t) ^ 2 *
              deriv (fun z =>
                deriv (fun w => deriv (fun r => h r t) w) z -
                  disjoiningPressure ε (h z t)) y) flux_x x ∧ ht = -flux_x) ∧
      (∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (fun y => h y t) 0 0 ∧ HasDerivAt (fun y => h y t) 0 L ∧
        HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 0 ∧
        HasDerivAt (fun y => deriv (fun z => deriv (fun w => h w t) z) y) 0 L) :=
  Iff.rfl

/-- The no-slip model agrees with the weak-slip model at $\sigma = 1$ and $b = 0$. -/
theorem isWeakSlipSolution_zero_iff_isNoSlipSolution (ε L T : ℝ) (h : ℝ → ℝ → ℝ) :
    IsWeakSlipSolution 1 ε 0 L T h ↔ IsNoSlipSolution ε L T h := by
  rw [isWeakSlipSolution_iff, isNoSlipSolution_iff]
  simp only [weakSlipMobility_def, zero_mul, add_zero, one_mul]

/-- Non-degenerate steady flat-film equilibrium witness `(fun _ _ => ε, fun _ _ => 0)` for the
strong-slip PDE system. -/
theorem isStrongSlipSolution_const_flatFilm {Re ν σ ε β L T : ℝ} (hε : 0 < ε) :
    IsStrongSlipSolution Re ν σ ε β L T (fun _ _ => ε) (fun _ _ => 0) := by
  refine ⟨fun x _ t _ => ⟨hε, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩,
    fun t _ => ⟨rfl, rfl, hasDerivAt_const 0 ε, hasDerivAt_const L ε⟩⟩
  refine ⟨hasDerivAt_const t ε, ?_, hasDerivAt_const x ε, ?_, hasDerivAt_const x 0, ?_, ?_, ?_,
    ?_, by ring, by ring⟩ <;>
    simpa [deriv_const] using hasDerivAt_const _ _

/-- Non-degenerate steady flat-film equilibrium witness `(fun _ _ => ε, fun _ _ => 0)` for the
free-film PDE system. -/
theorem isFreeFilmSolution_const_flatFilm {Re ν σ ε L T : ℝ} (hε : 0 < ε) :
    IsFreeFilmSolution Re ν σ ε L T (fun _ _ => ε) (fun _ _ => 0) := by
  refine ⟨fun x _ t _ => ⟨hε, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩,
    fun t _ => ⟨rfl, rfl, hasDerivAt_const 0 ε, hasDerivAt_const L ε⟩⟩
  refine ⟨hasDerivAt_const t ε, ?_, hasDerivAt_const x ε, ?_, hasDerivAt_const x 0, ?_, ?_, ?_,
    ?_, by ring, by ring⟩ <;>
    simpa [deriv_const] using hasDerivAt_const _ _

/-- Steady flat-film witness `fun _ _ => ε` for the weak-slip model. -/
theorem isWeakSlipSolution_const_flatFilm {σ ε b L T : ℝ} (hε : 0 < ε) :
    IsWeakSlipSolution σ ε b L T (fun _ _ => ε) := by
  refine ⟨fun x _ t _ => ⟨hε, 0, 0, 0, 0, 0, ?_⟩, fun t _ => ?_⟩
  · refine ⟨hasDerivAt_const t ε, hasDerivAt_const x ε, ?_, ?_, ?_, by ring⟩ <;>
      simpa [deriv_const] using hasDerivAt_const x _
  · refine ⟨hasDerivAt_const 0 ε, hasDerivAt_const L ε, ?_, ?_⟩ <;>
      simpa [deriv_const] using hasDerivAt_const _ (0 : ℝ)

/-- Steady flat-film witness `fun _ _ => ε` for the no-slip model. -/
theorem isNoSlipSolution_const_flatFilm {ε L T : ℝ} (hε : 0 < ε) :
    IsNoSlipSolution ε L T (fun _ _ => ε) :=
  (isWeakSlipSolution_zero_iff_isNoSlipSolution ε L T _).1
    (isWeakSlipSolution_const_flatFilm hε)

/-- Steady flat-film witness `fun _ _ => ε` for the intermediate-slip model. -/
theorem isIntermediateSlipSolution_const_flatFilm {ε L T : ℝ} (hε : 0 < ε) :
    IsIntermediateSlipSolution ε L T (fun _ _ => ε) := by
  refine ⟨fun x _ t _ => ⟨hε, 0, 0, 0, 0, 0, ?_⟩, fun t _ => ?_⟩
  · refine ⟨hasDerivAt_const t ε, hasDerivAt_const x ε, ?_, ?_, ?_, by ring⟩ <;>
      simpa [deriv_const] using hasDerivAt_const x _
  · refine ⟨hasDerivAt_const 0 ε, hasDerivAt_const L ε, ?_, ?_⟩ <;>
      simpa [deriv_const] using hasDerivAt_const _ (0 : ℝ)

private lemma continuousOn_integral_of_continuousOn {L T : ℝ} (hL : 0 < L) {h : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun t => ∫ x in (0 : ℝ)..L, h x t) (Set.Icc 0 T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont
  have hcont_ioc : ContinuousOn (fun t => ∫ x in Set.Ioc 0 L, h x t) (Set.Icc 0 T) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ => C) (s := Set.Icc 0 T) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · intro t ht
      have hxt : ContinuousOn (fun x => h x t) (Set.Icc 0 L) :=
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, ht⟩)
      exact (hxt.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro t ht
      exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
        hC (x, t) ⟨Set.Ioc_subset_Icc_self hx, ht⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨Set.Ioc_subset_Icc_self hx, ht⟩)
  exact hcont_ioc.congr fun t _ => intervalIntegral.integral_of_le hL.le

private lemma integral_const_of_continuityEq {ε L T : ℝ} (hε : 0 < ε) (hL : 0 < L)
    {h u : ℝ → ℝ → ℝ}
    (hcont_eq : ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T,
      ∃ ht jx, HasDerivAt (fun s => h x s) ht t ∧
        HasDerivAt (fun y => h y t * u y t) jx x ∧ ε * ht = -jx)
    (hbc : ∀ t ∈ Set.Ioo 0 T, u 0 t = 0 ∧ u L t = 0)
    (hcont_h : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hcont_u : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x => u x t) (Set.Icc 0 L))
    (hbound : ∃ bound : ℝ → ℝ, IntervalIntegrable bound MeasureTheory.volume 0 L ∧
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, ‖deriv (fun s => h x s) t‖ ≤ bound x) :
    ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      (1 / L) * ∫ x in (0 : ℝ)..L, h x t₁ = (1 / L) * ∫ x in (0 : ℝ)..L, h x t₂ := by
  let M : ℝ → ℝ := fun t => (1 / L) * ∫ x in (0 : ℝ)..L, h x t
  have hM_cont : ContinuousOn M (Set.Icc 0 T) :=
    continuousOn_const.mul (continuousOn_integral_of_continuousOn hL hcont_h)
  have hslice : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x => h x t) (Set.Icc 0 L) := fun t ht =>
    hcont_h.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx, ht⟩)
  have h_ae_diff : ∀ᵐ x ∂volume, x ∈ Set.uIoc 0 L → x ∈ Set.Ioo 0 L := by
    rw [Set.uIoc_of_le hL.le]
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ L := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [hne] with x hx hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  have hM_deriv : ∀ t₀ ∈ Set.Ioo 0 T, HasDerivAt M 0 t₀ := by
    intro t₀ ht₀
    obtain ⟨bound, hbound_int, hbound_le⟩ := hbound
    have hs : Set.Ioo 0 T ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
    have hF_meas : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun x => h x t) (volume.restrict (Set.uIoc 0 L)) := by
      filter_upwards [hs] with t ht
      rw [Set.uIoc_of_le hL.le]
      have hxt := (hslice t (Set.Ioo_subset_Icc_self ht)).mono Set.Ioc_subset_Icc_self
      exact hxt.aestronglyMeasurable measurableSet_Ioc
    have hF_int : IntervalIntegrable (fun x => h x t₀) volume 0 L :=
      (hslice t₀ (Set.Ioo_subset_Icc_self ht₀)).intervalIntegrable_of_Icc hL.le
    have hF'_meas : AEStronglyMeasurable (fun x => deriv (fun s => h x s) t₀)
        (volume.restrict (Set.uIoc 0 L)) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (sub_pos.mpr ht₀.2)
      let g : ℕ → ℝ → ℝ := fun n x =>
        ((n + N₀ + 1 : ℕ) : ℝ) * (h x (t₀ + 1 / ((n + N₀ + 1 : ℕ) : ℝ)) - h x t₀)
      have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.uIoc 0 L)) := by
        intro n
        have hδ_pos : (0 : ℝ) < 1 / ((n + N₀ + 1 : ℕ) : ℝ) := by positivity
        have hδ_le : (1 : ℝ) / ((n + N₀ + 1 : ℕ) : ℝ) ≤ 1 / ((N₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        have ht1 : t₀ + 1 / ((n + N₀ + 1 : ℕ) : ℝ) ∈ Set.Icc 0 T :=
          ⟨by linarith [ht₀.1], by linarith [hδ_le, hN₀]⟩
        have hg_cont : ContinuousOn (g n) (Set.Icc 0 L) :=
          continuousOn_const.mul ((hslice _ ht1).sub (hslice t₀ (Set.Ioo_subset_Icc_self ht₀)))
        rw [Set.uIoc_of_le hL.le]
        exact (hg_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hg_meas ?_
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [h_ae_diff] with x hxm hmem
      obtain ⟨_, _, hht, _, _⟩ := hcont_eq x (hxm hmem) t₀ ht₀
      have hslope : Tendsto (fun δ : ℝ => δ⁻¹ * (h x (t₀ + δ) - h x t₀)) (𝓝[≠] 0)
          (𝓝 (deriv (fun s => h x s) t₀)) := by
        have hadd : Tendsto (fun δ : ℝ => t₀ + δ) (𝓝[≠] 0) (𝓝[≠] t₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h0 : Tendsto (fun δ : ℝ => t₀ + δ) (𝓝[≠] 0) (𝓝 (t₀ + 0)) :=
              (tendsto_const_nhds (x := t₀)).add (tendsto_id.mono_left nhdsWithin_le_nhds)
            simpa only [add_zero] using h0
          · filter_upwards [self_mem_nhdsWithin] with δ hδ
            exact add_ne_left.mpr hδ
        have hcomp := (hasDerivAt_iff_tendsto_slope.mp hht).comp hadd
        rw [hht.deriv]
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ _
        simp [slope_def_module, smul_eq_mul, add_sub_cancel_left]
      have hδ_tend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + N₀ + 1 : ℕ) : ℝ))
          Filter.atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n => ne_of_gt (by positivity))
        have h_add : Tendsto (fun n : ℕ => ((n + N₀ + 1 : ℕ) : ℝ))
            Filter.atTop Filter.atTop :=
          tendsto_atTop_mono (fun n => by push_cast; linarith) tendsto_natCast_atTop_atTop
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h_add
      refine (hslope.comp hδ_tend).congr fun n => ?_
      simp [g, one_div]
    have h_diff_int : IntervalIntegrable (fun x => deriv (fun s => h x s) t₀) volume 0 L ∧
        HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, h x t)
          (∫ x in (0 : ℝ)..L, deriv (fun s => h x s) t₀) t₀ :=
      intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t x => h x t) (F' := fun t x => deriv (fun s => h x s) t)
        hs hF_meas hF_int hF'_meas
        (h_ae_diff.mono fun x hx hmem t ht => hbound_le x (hx hmem) t ht) hbound_int
        (h_ae_diff.mono fun x hx hmem t ht => by
          obtain ⟨_, _, hht, _, _⟩ := hcont_eq x (hx hmem) t ht
          simpa [hht.deriv] using hht)
    have h_int_zero : ∫ x in (0 : ℝ)..L, deriv (fun s => h x s) t₀ = 0 := by
      have h_ftc : ∫ x in (0 : ℝ)..L, (-ε) * deriv (fun s => h x s) t₀ =
          h L t₀ * u L t₀ - h 0 t₀ * u 0 t₀ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := fun x => h x t₀ * u x t₀) (f' := fun x => (-ε) * deriv (fun s => h x s) t₀)
          hL.le ((hslice t₀ (Set.Ioo_subset_Icc_self ht₀)).mul (hcont_u t₀ ht₀))
          (fun x hx => by
            obtain ⟨_, jx, hht, hjx, heq⟩ := hcont_eq x hx t₀ ht₀
            have hderiv_eq : (-ε) * deriv (fun s => h x s) t₀ = jx := by
              rw [hht.deriv]
              linarith
            rwa [hderiv_eq])
          (h_diff_int.1.const_mul (-ε))
      rw [(hbc t₀ ht₀).1, (hbc t₀ ht₀).2] at h_ftc
      simp only [mul_zero, sub_self, intervalIntegral.integral_const_mul] at h_ftc
      exact (mul_eq_zero.mp h_ftc).resolve_left (neg_ne_zero.mpr hε.ne')
    have hderiv_M := h_diff_int.2.const_mul (1 / L)
    rw [h_int_zero, mul_zero] at hderiv_M
    exact hderiv_M
  intro t₁ ht₁ t₂ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ => 0) hlt
      (hM_cont.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2))
      (fun t ht => hM_deriv t ⟨lt_of_le_of_lt ht₁.1 ht.1, lt_of_lt_of_le ht.2 ht₂.2⟩)
    have hsub : M t₂ - M t₁ = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  · rfl
  · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope M (fun _ => 0) hgt
      (hM_cont.mono (Set.Icc_subset_Icc ht₂.1 ht₁.2))
      (fun t ht => hM_deriv t ⟨lt_of_le_of_lt ht₂.1 ht.1, lt_of_lt_of_le ht.2 ht₁.2⟩)
    have hsub : M t₁ - M t₂ = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
    linarith

/-- Conservation of total film mass $(1/L) \int_0^L h(x, t)\,dx$ for classical $C^1$-dominated
solutions of the strong-slip lubrication system. -/
theorem integral_const_of_isStrongSlipSolution {Re ν σ ε β L T : ℝ}
    (hε : 0 < ε) (hL : 0 < L) {h u : ℝ → ℝ → ℝ}
    (hsol : IsStrongSlipSolution Re ν σ ε β L T h u)
    (hcont_h : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hcont_u : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x => u x t) (Set.Icc 0 L))
    (hbound : ∃ bound : ℝ → ℝ, IntervalIntegrable bound MeasureTheory.volume 0 L ∧
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, ‖deriv (fun s => h x s) t‖ ≤ bound x) :
    ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      (1 / L) * ∫ x in (0 : ℝ)..L, h x t₁ = (1 / L) * ∫ x in (0 : ℝ)..L, h x t₂ := by
  obtain ⟨hInt, hBC⟩ := (isStrongSlipSolution_iff Re ν σ ε β L T h u).mp hsol
  refine integral_const_of_continuityEq hε hL ?_
    (fun t ht => ⟨(hBC t ht).1, (hBC t ht).2.1⟩) hcont_h hcont_u hbound
  intro x hx t ht
  obtain ⟨_, ht', jx, _, _, _, _, _, _, _, hht, hjx, _, _, _, _, _, _, _, _, heq⟩ :=
    hInt x hx t ht
  exact ⟨ht', jx, hht, hjx, heq⟩

/-- Conservation of total film mass $(1/L) \int_0^L h(x, t)\,dx$ for classical $C^1$-dominated
solutions of the free-film lubrication system. -/
theorem integral_const_of_isFreeFilmSolution {Re ν σ ε L T : ℝ}
    (hε : 0 < ε) (hL : 0 < L) {h u : ℝ → ℝ → ℝ}
    (hsol : IsFreeFilmSolution Re ν σ ε L T h u)
    (hcont_h : ContinuousOn (Function.uncurry h) (Set.Icc 0 L ×ˢ Set.Icc 0 T))
    (hcont_u : ∀ t ∈ Set.Ioo 0 T, ContinuousOn (fun x => u x t) (Set.Icc 0 L))
    (hbound : ∃ bound : ℝ → ℝ, IntervalIntegrable bound MeasureTheory.volume 0 L ∧
      ∀ x ∈ Set.Ioo 0 L, ∀ t ∈ Set.Ioo 0 T, ‖deriv (fun s => h x s) t‖ ≤ bound x) :
    ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      (1 / L) * ∫ x in (0 : ℝ)..L, h x t₁ = (1 / L) * ∫ x in (0 : ℝ)..L, h x t₂ := by
  obtain ⟨hInt, hBC⟩ := (isFreeFilmSolution_iff Re ν σ ε L T h u).mp hsol
  refine integral_const_of_continuityEq hε hL ?_
    (fun t ht => ⟨(hBC t ht).1, (hBC t ht).2.1⟩) hcont_h hcont_u hbound
  intro x hx t ht
  obtain ⟨_, ht', jx, _, _, _, _, _, _, _, hht, hjx, _, _, _, _, _, _, _, _, heq⟩ :=
    hInt x hx t ht
  exact ⟨ht', jx, hht, hjx, heq⟩

end PDEModels

/-! ### Section 2A: Droplet core profile and contact-line ODE first integral -/

section DropletCoreAndContactLine

/-- Leading-order parabolic droplet core profile
$h_0(x) = (R^2 - (x - X)^2) / (R \sqrt{12\sigma})$. -/
def dropletCoreProfile (σ R X x : ℝ) : ℝ :=
  (R ^ 2 - (x - X) ^ 2) / (R * Real.sqrt (12 * σ))

lemma dropletCoreProfile_def (σ R X x : ℝ) :
    dropletCoreProfile σ R X x = (R ^ 2 - (x - X) ^ 2) / (R * Real.sqrt (12 * σ)) := rfl

/-- Leading-order capillary pressure $p_0 = 1 / (R \sqrt{3\sigma})$ of a droplet. -/
def dropletPressure (σ R : ℝ) : ℝ := 1 / (R * Real.sqrt (3 * σ))

lemma dropletPressure_def (σ R : ℝ) : dropletPressure σ R = 1 / (R * Real.sqrt (3 * σ)) := rfl

@[simp]
theorem dropletCoreProfile_contact_line_left (σ R X : ℝ) :
    dropletCoreProfile σ R X (X - R) = 0 := by
  rw [dropletCoreProfile_def, show R ^ 2 - (X - R - X) ^ 2 = 0 by ring, zero_div]

@[simp]
theorem dropletCoreProfile_contact_line_right (σ R X : ℝ) :
    dropletCoreProfile σ R X (X + R) = 0 := by
  rw [dropletCoreProfile_def, show R ^ 2 - (X + R - X) ^ 2 = 0 by ring, zero_div]

/-- Spatial derivative of the droplet core profile at arbitrary $x \in \mathbb{R}$. -/
theorem hasDerivAt_dropletCoreProfile (σ R X x : ℝ) :
    HasDerivAt (dropletCoreProfile σ R X) (-2 * (x - X) / (R * Real.sqrt (12 * σ))) x := by
  unfold dropletCoreProfile
  have hsub : HasDerivAt (fun y : ℝ => y - X) 1 x := (hasDerivAt_id x).sub_const X
  have hsq : HasDerivAt (fun y : ℝ => (y - X) ^ 2) (2 * (x - X) ^ 1 * 1) x := hsub.pow 2
  have hnum : HasDerivAt (fun y : ℝ => R ^ 2 - (y - X) ^ 2) (-(2 * (x - X))) x := by
    convert (hasDerivAt_const x (R ^ 2)).sub hsq using 1
    ring
  convert hnum.div_const (R * Real.sqrt (12 * σ)) using 1
  ring

private lemma sqrt_twelve_mul (σ : ℝ) :
    Real.sqrt (12 * σ) = 2 * Real.sqrt (3 * σ) := by
  have h12 : (12 * σ : ℝ) = 2 ^ 2 * (3 * σ) := by ring
  rw [h12, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- Contact-line slope $+1 / \sqrt{3\sigma}$ at the left contact line $x = X - R$. -/
theorem hasDerivAt_dropletCoreProfile_left {σ R : ℝ} (X : ℝ) (hR : R ≠ 0) (hσ : 0 < σ) :
    HasDerivAt (dropletCoreProfile σ R X) (1 / Real.sqrt (3 * σ)) (X - R) := by
  have hsqrt : Real.sqrt (3 * σ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  convert hasDerivAt_dropletCoreProfile σ R X (X - R) using 1
  rw [sqrt_twelve_mul]
  field_simp
  ring

/-- Contact-line slope $-1 / \sqrt{3\sigma}$ at the right contact line $x = X + R$. -/
theorem hasDerivAt_dropletCoreProfile_right {σ R : ℝ} (X : ℝ) (hR : R ≠ 0) (hσ : 0 < σ) :
    HasDerivAt (dropletCoreProfile σ R X) (-1 / Real.sqrt (3 * σ)) (X + R) := by
  have hsqrt : Real.sqrt (3 * σ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  convert hasDerivAt_dropletCoreProfile σ R X (X + R) using 1
  rw [sqrt_twelve_mul]
  field_simp
  ring

/-- Constant second spatial derivative $-1 / (R \sqrt{3\sigma})$ of the droplet core profile. -/
theorem hasDerivAt_deriv_dropletCoreProfile {σ R : ℝ} (X x : ℝ)
    (hR : R ≠ 0) (hσ : 0 < σ) :
    HasDerivAt (deriv (dropletCoreProfile σ R X)) (-1 / (R * Real.sqrt (3 * σ))) x := by
  have hderiv_fun : deriv (dropletCoreProfile σ R X) =
      fun y : ℝ => -2 * (y - X) / (R * Real.sqrt (12 * σ)) := by
    ext y
    exact (hasDerivAt_dropletCoreProfile σ R X y).deriv
  rw [hderiv_fun]
  have hd : HasDerivAt (fun y : ℝ => -2 * (y - X) / (R * Real.sqrt (12 * σ)))
      (-2 * 1 / (R * Real.sqrt (12 * σ))) x :=
    (((hasDerivAt_id x).sub_const X).const_mul (-2)).div_const (R * Real.sqrt (12 * σ))
  have hsqrt : Real.sqrt (3 * σ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  convert hd using 1
  rw [sqrt_twelve_mul]
  field_simp

/-- Consistency of the droplet core second derivative with capillary pressure:
$\partial_{xx} h_0 = -p_0$. -/
theorem secondDeriv_dropletCoreProfile_eq_neg_pressure {σ R : ℝ} (X x : ℝ)
    (hR : R ≠ 0) (hσ : 0 < σ) :
    deriv (deriv (dropletCoreProfile σ R X)) x = -dropletPressure σ R := by
  rw [(hasDerivAt_deriv_dropletCoreProfile X x hR hσ).deriv, dropletPressure_def]
  ring

/-- Exact volume of a parabolic droplet core profile:
$\int_{X-R}^{X+R} h_0(x)\,dx = 2 R^2 / (3 \sqrt{3\sigma})$. -/
theorem integral_dropletCoreProfile {σ R : ℝ} (X : ℝ) (hR : 0 < R) (hσ : 0 < σ) :
    ∫ x in (X - R)..(X + R), dropletCoreProfile σ R X x =
      2 * R ^ 2 / (3 * Real.sqrt (3 * σ)) := by
  let F : ℝ → ℝ := fun x => (R ^ 2 * (x - X) - (x - X) ^ 3 / 3) / (R * Real.sqrt (12 * σ))
  have hderiv : ∀ x ∈ Set.uIcc (X - R) (X + R),
      HasDerivAt F (dropletCoreProfile σ R X x) x := by
    intro x _
    have hsub : HasDerivAt (fun y : ℝ => y - X) 1 x := (hasDerivAt_id x).sub_const X
    have h1 : HasDerivAt (fun y : ℝ => R ^ 2 * (y - X)) (R ^ 2 * 1) x := hsub.const_mul (R ^ 2)
    have h3 : HasDerivAt (fun y : ℝ => (y - X) ^ 3 / 3) ((3 * (x - X) ^ 2 * 1) / 3) x :=
      (hsub.pow 3).div_const 3
    convert (h1.sub h3).div_const (R * Real.sqrt (12 * σ)) using 1
    rw [dropletCoreProfile_def]
    ring
  have hcont : ContinuousOn (dropletCoreProfile σ R X) (Set.uIcc (X - R) (X + R)) := by
    unfold dropletCoreProfile
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hsqrt : Real.sqrt (3 * σ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hRne : R ≠ 0 := hR.ne'
  dsimp only [F]
  rw [sqrt_twelve_mul]
  field_simp
  ring

/-- Energy conservation along the contact-line ODE $\sigma H_1'' = \mathcal{U}'(H_1)$:
$(\sigma / 2) (H_1')^2 - \mathcal{U}(H_1)$ has vanishing derivative. -/
theorem hasDerivAt_contactLineEnergy {σ : ℝ} {H₁ : ℝ → ℝ} {H₁'' z : ℝ}
    (hpos : H₁ z ≠ 0) (hd1 : DifferentiableAt ℝ H₁ z)
    (hd2 : HasDerivAt (deriv H₁) H₁'' z)
    (hode : σ * H₁'' = deriv intermolecularPotential (H₁ z)) :
    HasDerivAt (fun w => (σ / 2) * (deriv H₁ w) ^ 2 - intermolecularPotential (H₁ w)) 0 z := by
  have hkin : HasDerivAt (fun w => (σ / 2) * (deriv H₁ w) ^ 2)
      ((σ / 2) * (2 * (deriv H₁ z) ^ 1 * H₁'')) z :=
    (hd2.pow 2).const_mul (σ / 2)
  have hpot : HasDerivAt (fun w => intermolecularPotential (H₁ w))
      ((1 / H₁ z ^ 3 - 1 / H₁ z ^ 4) * deriv H₁ z) z :=
    (hasDerivAt_intermolecularPotential hpos).comp z hd1.hasDerivAt
  convert hkin.sub hpot using 1
  rw [deriv_intermolecularPotential hpos] at hode
  calc
    0 = deriv H₁ z * (σ * H₁'' - (1 / H₁ z ^ 3 - 1 / H₁ z ^ 4)) := by
      rw [hode, sub_self, mul_zero]
    _ = (σ / 2) * (2 * (deriv H₁ z) ^ 1 * H₁'') -
          (1 / H₁ z ^ 3 - 1 / H₁ z ^ 4) * deriv H₁ z := by ring

/-- Exact integrated contact-line ODE $(\sigma / 2)(H_1')^2 = \mathcal{U}(H_1) - \mathcal{U}(1)$
under the matching conditions $H_1 \to 1$ and $H_1' \to 0$ as $z \to -\infty$. -/
theorem contactLineEnergy_eq_of_tendsto {σ : ℝ} {H₁ : ℝ → ℝ}
    (hpos : ∀ z, H₁ z ≠ 0) (hd1 : ∀ z, DifferentiableAt ℝ H₁ z)
    (hode : ∀ z, ∃ H₁'', HasDerivAt (deriv H₁) H₁'' z ∧
      σ * H₁'' = deriv intermolecularPotential (H₁ z))
    (hlimH : Tendsto H₁ atBot (𝓝 1)) (hlimD : Tendsto (deriv H₁) atBot (𝓝 0)) :
    ∀ z, (σ / 2) * (deriv H₁ z) ^ 2 =
      intermolecularPotential (H₁ z) - intermolecularPotential 1 := by
  let E : ℝ → ℝ := fun w => (σ / 2) * (deriv H₁ w) ^ 2 - intermolecularPotential (H₁ w)
  have hE_deriv : ∀ w : ℝ, HasDerivAt E 0 w := fun w => by
    obtain ⟨H₁'', hd2, heq⟩ := hode w
    exact hasDerivAt_contactLineEnergy (hpos w) (hd1 w) hd2 heq
  have hE_lt : ∀ {a b : ℝ}, a < b → E a = E b := fun {a b} hlt => by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope E (fun _ => 0) hlt
      (fun x _ => (hE_deriv x).continuousAt.continuousWithinAt) (fun x _ => hE_deriv x)
    have hsub : E b - E a = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    linarith
  have hE_const : ∀ z w : ℝ, E z = E w := fun z w => by
    rcases lt_trichotomy z w with hlt | rfl | hgt
    · exact hE_lt hlt
    · rfl
    · exact (hE_lt hgt).symm
  have hcont_U : ContinuousAt intermolecularPotential 1 :=
    (hasDerivAt_intermolecularPotential one_ne_zero).continuousAt
  have hE_lim : Tendsto E atBot (𝓝 (-intermolecularPotential 1)) := by
    have h1 : Tendsto (fun w => (σ / 2) * (deriv H₁ w) ^ 2) atBot (𝓝 ((σ / 2) * (0 : ℝ) ^ 2)) :=
      tendsto_const_nhds.mul (hlimD.pow 2)
    simpa [E] using h1.sub (hcont_U.tendsto.comp hlimH)
  intro z
  have hEq : E z = -intermolecularPotential 1 :=
    tendsto_nhds_unique tendsto_const_nhds (hE_lim.congr fun w => (hE_const z w).symm)
  dsimp only [E] at hEq
  linarith

/-- Asymptotic matching slope as $H \to +\infty$:
$\sqrt{2(\mathcal{U}(H) - \mathcal{U}(1)) / \sigma} \to 1 / \sqrt{3\sigma}$. -/
theorem tendsto_sqrt_potential_diff_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto
      (fun H : ℝ => Real.sqrt (2 * (intermolecularPotential H - intermolecularPotential 1) / σ))
      atTop (𝓝 (1 / Real.sqrt (3 * σ))) := by
  have h_eq : ∀ᶠ H : ℝ in atTop,
      2 * (intermolecularPotential H - intermolecularPotential 1) / σ =
        ((1 - 1 / H) ^ 2 * (1 + 2 / H)) / (3 * σ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    rw [intermolecularPotential_sub_one hH.ne']
    field_simp
    ring
  have h_lim : Tendsto (fun H : ℝ => ((1 - 1 / H) ^ 2 * (1 + 2 / H)) / (3 * σ))
      atTop (𝓝 (1 / (3 * σ))) := by
    have hinv : Tendsto (fun H : ℝ => 1 / H) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have h2inv : Tendsto (fun H : ℝ => 2 / H) atTop (𝓝 (2 * 0)) := by
      simpa [div_eq_mul_inv, one_div] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv
    have hnum : Tendsto (fun H : ℝ => (1 - 1 / H) ^ 2 * (1 + 2 / H)) atTop
        (𝓝 ((1 - 0) ^ 2 * (1 + 2 * 0))) :=
      ((tendsto_const_nhds.sub hinv).pow 2).mul (tendsto_const_nhds.add h2inv)
    simpa using hnum.div_const (3 * σ)
  have h_rad := h_lim.congr' (h_eq.mono fun _ hx => hx.symm)
  have h_sqrt := Real.continuous_sqrt.continuousAt.tendsto.comp h_rad
  simpa [Real.sqrt_div zero_le_one, Real.sqrt_one, Function.comp_def] using h_sqrt

end DropletCoreAndContactLine

/-! ### Appendix A: Exact evaluation of the contact-line integral `I` -/

section ContactLineIntegral

/-- Exact contact-line integral $I = \int_0^1 \frac{5 t^3 - t^2 - t}{\sqrt{6 t + 3}}\,dt$. -/
def contactLineIntegral : ℝ :=
  ∫ t in (0 : ℝ)..1, (5 * t ^ 3 - t ^ 2 - t) / Real.sqrt (6 * t + 3)

lemma contactLineIntegral_def :
    contactLineIntegral =
      ∫ t in (0 : ℝ)..1, (5 * t ^ 3 - t ^ 2 - t) / Real.sqrt (6 * t + 3) := rfl

private def contactLineAntideriv (t : ℝ) : ℝ :=
  ((25 * t ^ 3 - 22 * t ^ 2 + 3 * t - 3) / 105) * Real.sqrt (6 * t + 3)

private lemma hasDerivAt_contactLineAntideriv {t : ℝ} (ht : 0 < 6 * t + 3) :
    HasDerivAt contactLineAntideriv ((5 * t ^ 3 - t ^ 2 - t) / Real.sqrt (6 * t + 3)) t := by
  have hp : HasDerivAt (fun s : ℝ => (25 * s ^ 3 - 22 * s ^ 2 + 3 * s - 3) / 105)
      ((75 * t ^ 2 - 44 * t + 3) / 105) t := by
    have h3 := (hasDerivAt_pow 3 t).const_mul 25
    have h2 := (hasDerivAt_pow 2 t).const_mul 22
    have h1 : HasDerivAt (fun s : ℝ => 3 * s) 3 t := by
      simpa using (hasDerivAt_id t).const_mul 3
    have hp0 := (((h3.sub h2).add h1).sub_const 3).div_const 105
    change HasDerivAt (fun s : ℝ => (25 * s ^ 3 - 22 * s ^ 2 + 3 * s - 3) / 105) _ t at hp0
    exact hp0.congr_deriv (by ring)
  have hlin : HasDerivAt (fun s : ℝ => 6 * s + 3) 6 t := by
    simpa using ((hasDerivAt_id t).const_mul 6).add_const 3
  have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (6 * s + 3))
      (6 / (2 * Real.sqrt (6 * t + 3))) t := hlin.sqrt ht.ne'
  have hprod : HasDerivAt contactLineAntideriv
      (((75 * t ^ 2 - 44 * t + 3) / 105) * Real.sqrt (6 * t + 3) +
        ((25 * t ^ 3 - 22 * t ^ 2 + 3 * t - 3) / 105) *
          (6 / (2 * Real.sqrt (6 * t + 3)))) t := hp.mul hsq
  convert hprod using 1
  have hsqrt_ne : Real.sqrt (6 * t + 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  field_simp
  rw [show Real.sqrt (t * 6 + 3) ^ 2 = t * 6 + 3 from Real.sq_sqrt (by linarith)]
  ring

/-- Exact closed form for the Appendix A contact-line integral:
$I = (3 + \sqrt{3}) / 35$. -/
theorem contactLineIntegral_eq : contactLineIntegral = (3 + Real.sqrt 3) / 35 := by
  rw [contactLineIntegral_def]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt contactLineAntideriv ((5 * t ^ 3 - t ^ 2 - t) / Real.sqrt (6 * t + 3)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_contactLineAntideriv (by linarith [ht.1])
  have hcont : ContinuousOn (fun t : ℝ => (5 * t ^ 3 - t ^ 2 - t) / Real.sqrt (6 * t + 3))
      (Set.uIcc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [ht.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [contactLineAntideriv]
  have h9 : Real.sqrt (6 * 1 + 3) = 3 := by
    rw [show (6 * 1 + 3 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt (6 * 0 + 3) = Real.sqrt 3 := by ring_nf
  rw [h9, h3]
  ring

/-- $H$-variable integrand of the contact-line integral $I$ on $(1, +\infty)$. -/
def contactLineHIntegrand (H : ℝ) : ℝ :=
  (deriv intermolecularPotential H / H ^ 2 -
    2 * (intermolecularPotential H - intermolecularPotential 1) / H ^ 3) /
    Real.sqrt (2 * (intermolecularPotential H - intermolecularPotential 1))

lemma contactLineHIntegrand_def (H : ℝ) :
    contactLineHIntegrand H =
      (deriv intermolecularPotential H / H ^ 2 -
        2 * (intermolecularPotential H - intermolecularPotential 1) / H ^ 3) /
        Real.sqrt (2 * (intermolecularPotential H - intermolecularPotential 1)) := rfl

private lemma contactLineHIntegrand_eq_inv {H : ℝ} (hH : 1 < H) :
    contactLineHIntegrand H =
      (1 / H ^ 2) * ((5 * (1 / H) ^ 3 - (1 / H) ^ 2 - (1 / H)) /
        Real.sqrt (6 * (1 / H) + 3)) := by
  have hH0 : 0 < H := zero_lt_one.trans hH
  have hHm1 : 0 < H - 1 := sub_pos.mpr hH
  have h6H3 : 0 < 6 * (1 / H) + 3 := by positivity
  rw [contactLineHIntegrand_def, deriv_intermolecularPotential hH0.ne',
    intermolecularPotential_sub_one hH0.ne']
  have hrad_eq :
      2 * ((H - 1) ^ 2 * (H + 2) / (6 * H ^ 3)) =
        ((H - 1) / H) ^ 2 * ((6 * (1 / H) + 3) / 9) := by
    field_simp
    ring
  have hsqrt9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_div (by positivity), hsqrt9]
  have hsqrt_ne : Real.sqrt (6 * (1 / H) + 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h6H3)
  field_simp
  ring

private lemma hasDerivAt_neg_antideriv_inv {H : ℝ} (hH : 0 < H) :
    HasDerivAt (fun x : ℝ => -contactLineAntideriv (1 / x))
      ((1 / H ^ 2) * ((5 * (1 / H) ^ 3 - (1 / H) ^ 2 - (1 / H)) /
        Real.sqrt (6 * (1 / H) + 3))) H := by
  have houter := hasDerivAt_contactLineAntideriv (by positivity : 0 < 6 * (1 / H) + 3)
  have hinner : HasDerivAt (fun x : ℝ => 1 / x) (-1 / H ^ 2) H := by
    simpa [one_div, neg_div] using hasDerivAt_inv hH.ne'
  have hcomp : HasDerivAt (fun x : ℝ => -contactLineAntideriv (1 / x))
      (-((5 * (1 / H) ^ 3 - (1 / H) ^ 2 - (1 / H)) / Real.sqrt (6 * (1 / H) + 3) *
        (-1 / H ^ 2))) H := (houter.comp H hinner).neg
  convert hcomp using 1
  ring

private lemma abs_inv_integrand_le {H : ℝ} (hH : 1 < H) :
    |((5 * (1 / H) ^ 3 - (1 / H) ^ 2 - 1 / H) / Real.sqrt (6 * (1 / H) + 3))| ≤ 7 := by
  have hH0 : 0 < H := zero_lt_one.trans hH
  have ht0 : 0 < 1 / H := one_div_pos.mpr hH0
  have ht1 : 1 / H < 1 := (one_div_lt hH0 zero_lt_one).mpr (by simpa using hH)
  have h1 : |(1 / H) ^ 3| ≤ 1 :=
    (abs_of_nonneg (pow_nonneg ht0.le 3)).symm ▸ pow_le_one₀ ht0.le ht1.le
  have h2 : |(1 / H) ^ 2| ≤ 1 :=
    (abs_of_nonneg (pow_nonneg ht0.le 2)).symm ▸ pow_le_one₀ ht0.le ht1.le
  have h3 : |1 / H| ≤ 1 := (abs_of_nonneg ht0.le).symm ▸ ht1.le
  have hnum : |5 * (1 / H) ^ 3 - (1 / H) ^ 2 - 1 / H| ≤ 7 := calc
    |5 * (1 / H) ^ 3 - (1 / H) ^ 2 - 1 / H|
        ≤ |5 * (1 / H) ^ 3 - (1 / H) ^ 2| + |1 / H| := abs_sub _ _
    _ ≤ |5 * (1 / H) ^ 3| + |(1 / H) ^ 2| + |1 / H| := by gcongr; exact abs_sub _ _
    _ = 5 * |(1 / H) ^ 3| + |(1 / H) ^ 2| + |1 / H| := by rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 5 * 1 + 1 + 1 := by gcongr
    _ = 7 := by norm_num
  have hden : 1 ≤ Real.sqrt (6 * (1 / H) + 3) := Real.one_le_sqrt.mpr (by linarith)
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  calc
    |5 * (1 / H) ^ 3 - (1 / H) ^ 2 - 1 / H| / Real.sqrt (6 * (1 / H) + 3) ≤ 7 / 1 := by gcongr
    _ = 7 := div_one 7

private lemma integrableOn_contactLineHIntegrand :
    IntegrableOn contactLineHIntegrand (Set.Ioi (1 : ℝ)) := by
  have hint_dom : IntegrableOn (fun H : ℝ => 7 * H ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul 7
  have hcont : ContinuousOn
      (fun H : ℝ => (1 / H ^ 2) * ((5 * (1 / H) ^ 3 - (1 / H) ^ 2 - (1 / H)) /
        Real.sqrt (6 * (1 / H) + 3))) (Set.Ioi (1 : ℝ)) := by
    have hinv : ContinuousOn (fun H : ℝ => 1 / H) (Set.Ioi (1 : ℝ)) :=
      continuousOn_const.div continuousOn_id fun H hH => (zero_lt_one.trans hH).ne'
    refine ContinuousOn.mul (continuousOn_const.div (continuousOn_pow 2)
      (fun H hH => pow_ne_zero 2 (zero_lt_one.trans hH).ne')) (ContinuousOn.div
      ((((hinv.pow 3).const_mul 5).sub (hinv.pow 2)).sub hinv)
      (ContinuousOn.sqrt ((hinv.const_mul 6).add continuousOn_const))
      (fun H hH => by
        have hpos : 0 < 6 * (1 / H) + 3 := by
          have : 0 < H := zero_lt_one.trans hH
          positivity
        exact ne_of_gt (Real.sqrt_pos.mpr hpos)))
  have hmeas : AEStronglyMeasurable contactLineHIntegrand
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    (hcont.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_mem measurableSet_Ioi).mono fun H hH => (contactLineHIntegrand_eq_inv hH).symm)
  refine hint_dom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with H hH
  rw [Set.mem_Ioi] at hH
  rw [contactLineHIntegrand_eq_inv hH]
  have hH0 : 0 < H := zero_lt_one.trans hH
  have hpow : (1 / H ^ 2 : ℝ) = H ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hH0.le, ← Real.rpow_natCast H 2, one_div]
    norm_num
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / H ^ 2)]
  calc
    1 / H ^ 2 * |(5 * (1 / H) ^ 3 - (1 / H) ^ 2 - 1 / H) / Real.sqrt (6 * (1 / H) + 3)|
        ≤ 1 / H ^ 2 * 7 := by gcongr; exact abs_inv_integrand_le hH
    _ = 7 * H ^ (-2 : ℝ) := by rw [hpow]; ring

/-- Equivalence of the Appendix A integral $I$ with the improper $H$-integral on $(1, +\infty)$. -/
theorem integral_Ioi_contactLineHIntegrand :
    ∫ H in Set.Ioi (1 : ℝ), contactLineHIntegrand H = contactLineIntegral := by
  let G : ℝ → ℝ := fun H => -contactLineAntideriv (1 / H)
  have hG_cont : ContinuousWithinAt G (Set.Ici 1) 1 :=
    (hasDerivAt_neg_antideriv_inv zero_lt_one).continuousAt.continuousWithinAt
  have hG_deriv : ∀ H ∈ Set.Ioi (1 : ℝ), HasDerivAt G (contactLineHIntegrand H) H := by
    intro H hH
    rw [Set.mem_Ioi] at hH
    rw [contactLineHIntegrand_eq_inv hH]
    exact hasDerivAt_neg_antideriv_inv (zero_lt_one.trans hH)
  have hG_lim : Tendsto G atTop (𝓝 (Real.sqrt 3 / 35)) := by
    have hcont0 := (hasDerivAt_contactLineAntideriv (t := 0) (by norm_num)).continuousAt
    have hinv : Tendsto (fun H : ℝ => 1 / H) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have h0 : -contactLineAntideriv 0 = Real.sqrt 3 / 35 := by
      unfold contactLineAntideriv
      rw [show Real.sqrt (6 * 0 + 3) = Real.sqrt 3 by ring_nf]
      ring
    simpa [G, Function.comp_def, h0] using (hcont0.tendsto.comp hinv).neg
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv
    integrableOn_contactLineHIntegrand hG_lim, contactLineIntegral_eq]
  have h9 : Real.sqrt (6 * (1 / 1 : ℝ) + 3) = 3 := by
    rw [show (6 * (1 / 1 : ℝ) + 3) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [show G 1 = -contactLineAntideriv (1 / 1) from rfl]
  dsimp only [contactLineAntideriv]
  rw [h9]
  ring

private lemma contactLine_z_integrand_eq {σ : ℝ} (hσ : 0 < σ) {H₁ : ℝ → ℝ}
    (hH₁_gt : ∀ z, 1 < H₁ z) (hH₁_mono : ∀ z, 0 < deriv H₁ z)
    (hH₁_d1 : ∀ z, DifferentiableAt ℝ H₁ z)
    (hH₁_d2 : ∀ z, HasDerivAt (deriv H₁) (deriv intermolecularPotential (H₁ z) / σ) z)
    (henergy : ∀ z, (σ / 2) * (deriv H₁ z) ^ 2 =
      intermolecularPotential (H₁ z) - intermolecularPotential 1) (z : ℝ) :
    ((1 / (H₁ z) ^ 2) *
      ((5 * (1 / H₁ z) ^ 3 - (1 / H₁ z) ^ 2 - 1 / H₁ z) /
        Real.sqrt (6 * (1 / H₁ z) + 3)) * deriv H₁ z) / Real.sqrt σ =
      (1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z := by
  have hH₁_pos : 0 < H₁ z := zero_lt_one.trans (hH₁_gt z)
  have hU_pos : 0 < 2 * (intermolecularPotential (H₁ z) - intermolecularPotential 1) := by
    rw [intermolecularPotential_sub_one hH₁_pos.ne']
    have h1 : 0 < H₁ z - 1 := sub_pos.mpr (hH₁_gt z)
    positivity
  have hderiv_slope : deriv H₁ z =
      Real.sqrt (2 * (intermolecularPotential (H₁ z) - intermolecularPotential 1)) /
        Real.sqrt σ := by
    have hsq : (deriv H₁ z) ^ 2 =
        2 * (intermolecularPotential (H₁ z) - intermolecularPotential 1) / σ := by
      have he := henergy z
      field_simp at he ⊢
      linarith
    have hroot := congr_arg Real.sqrt hsq
    rwa [Real.sqrt_sq (hH₁_mono z).le, Real.sqrt_div (by positivity)] at hroot
  have hquot_d : HasDerivAt (fun w => deriv H₁ w / H₁ w)
      ((deriv intermolecularPotential (H₁ z) / σ * H₁ z - deriv H₁ z * deriv H₁ z) /
        (H₁ z) ^ 2) z :=
    (hH₁_d2 z).div (hH₁_d1 z).hasDerivAt hH₁_pos.ne'
  rw [hquot_d.deriv, ← contactLineHIntegrand_eq_inv (hH₁_gt z), contactLineHIntegrand_def,
    hderiv_slope]
  have hsqrt_u :
      Real.sqrt (2 * (intermolecularPotential (H₁ z) - intermolecularPotential 1)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hU_pos)
  have hsqrt_s : Real.sqrt σ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hσ)
  have hsq_u :
      Real.sqrt (2 * (intermolecularPotential (H₁ z) - intermolecularPotential 1)) ^ 2 =
        2 * (intermolecularPotential (H₁ z) - intermolecularPotential 1) :=
    Real.sq_sqrt hU_pos.le
  have hsq_s : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hHne : H₁ z ≠ 0 := hH₁_pos.ne'
  field_simp
  rw [hsq_s, hsq_u]
  ring

/-- Equivalence of the contact-line $z$-integral on $\mathbb{R}$ for any strictly increasing
solution $H_1$ of $\sigma H_1'' = \mathcal{U}'(H_1)$ matching $H_1 \to 1$ as $z \to -\infty$ and
$H_1 \to +\infty$ as $z \to +\infty$. -/
theorem integral_univ_contactLineProfile {σ : ℝ} (hσ : 0 < σ) {H₁ : ℝ → ℝ}
    (hH₁_gt : ∀ z, 1 < H₁ z) (hH₁_mono : ∀ z, 0 < deriv H₁ z)
    (hH₁_d1 : ∀ z, DifferentiableAt ℝ H₁ z)
    (hH₁_d2 : ∀ z, HasDerivAt (deriv H₁) (deriv intermolecularPotential (H₁ z) / σ) z)
    (hH₁_bot : Tendsto H₁ atBot (𝓝 1)) (hH₁_top : Tendsto H₁ atTop atTop)
    (hD_bot : Tendsto (deriv H₁) atBot (𝓝 0)) :
    ∫ z : ℝ, (1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z =
      contactLineIntegral / Real.sqrt σ := by
  have hH₁_pos : ∀ z, 0 < H₁ z := fun z => zero_lt_one.trans (hH₁_gt z)
  have henergy : ∀ z, (σ / 2) * (deriv H₁ z) ^ 2 =
      intermolecularPotential (H₁ z) - intermolecularPotential 1 :=
    contactLineEnergy_eq_of_tendsto (fun z => (hH₁_pos z).ne') hH₁_d1
      (fun z => ⟨_, hH₁_d2 z, by field_simp⟩) hH₁_bot hD_bot
  let Φ : ℝ → ℝ := fun z => -contactLineAntideriv (1 / H₁ z) / Real.sqrt σ
  have hΦ_deriv : ∀ z, HasDerivAt Φ
      ((1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z) z := fun z => by
    have hcomp := (hasDerivAt_neg_antideriv_inv (hH₁_pos z)).comp z (hH₁_d1 z).hasDerivAt
    have hΦ_d := hcomp.div_const (Real.sqrt σ)
    rwa [contactLine_z_integrand_eq hσ hH₁_gt hH₁_mono hH₁_d1 hH₁_d2 henergy z] at hΦ_d
  have hΦ_integrable :
      Integrable (fun z => (1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z) := by
    have h1 : Continuous (fun z => deriv H₁ z) :=
      continuous_iff_continuousAt.mpr fun z => (hH₁_d2 z).continuousAt
    have h2 : Continuous H₁ := continuous_iff_continuousAt.mpr fun z => (hH₁_d1 z).continuousAt
    let bound : ℝ → ℝ := fun z => (7 / Real.sqrt σ) * (deriv H₁ z / (H₁ z) ^ 2)
    have hbound_cont : Continuous bound :=
      continuous_const.mul (h1.div (h2.pow 2) (fun z => pow_ne_zero 2 (hH₁_pos z).ne'))
    have hbound_int : Integrable bound := by
      let B : ℝ → ℝ := fun z => -(7 / Real.sqrt σ) / H₁ z
      have hB_deriv : ∀ z, HasDerivAt B (bound z) z := fun z => by
        convert (hasDerivAt_const z (-(7 / Real.sqrt σ))).div (hH₁_d1 z).hasDerivAt
          (hH₁_pos z).ne' using 1
        dsimp only [bound]
        ring
      have hbound_nonneg : ∀ z, 0 ≤ bound z := fun z =>
        mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg σ))
          (div_nonneg (hH₁_mono z).le (sq_nonneg _))
      refine integrable_of_intervalIntegral_norm_bounded (7 / Real.sqrt σ)
        (a := fun n : ℕ => -(n : ℝ)) (b := fun n : ℕ => (n : ℝ))
        (fun n => (hbound_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
        tendsto_natCast_atTop_atTop ?_
      filter_upwards with n
      have h_int : ∫ x in (-(n : ℝ))..(n : ℝ), ‖bound x‖ = B (n : ℝ) - B (-(n : ℝ)) := by
        rw [intervalIntegral.integral_congr fun x _ => Real.norm_of_nonneg (hbound_nonneg x)]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hB_deriv x)
          hbound_cont.continuousOn.intervalIntegrable
      rw [h_int]
      have hBn : B (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg (by norm_num) (Real.sqrt_nonneg σ))) (hH₁_pos _).le
      have hBneg : -(7 / Real.sqrt σ) ≤ B (-(n : ℝ)) := by
        dsimp only [B]
        rw [neg_div, neg_le_neg_iff]
        exact div_le_self (div_nonneg (by norm_num) (Real.sqrt_nonneg σ)) (hH₁_gt _).le
      linarith
    have hcont_lhs : Continuous (fun z => ((1 / (H₁ z) ^ 2) *
        ((5 * (1 / H₁ z) ^ 3 - (1 / H₁ z) ^ 2 - 1 / H₁ z) /
          Real.sqrt (6 * (1 / H₁ z) + 3)) * deriv H₁ z) / Real.sqrt σ) := by
      have hinv : Continuous (fun z => 1 / H₁ z) :=
        continuous_const.div h2 (fun z => (hH₁_pos z).ne')
      refine (((((continuous_const.div (h2.pow 2) (fun z => pow_ne_zero 2 (hH₁_pos z).ne')).mul
        (((((hinv.pow 3).const_mul 5).sub (hinv.pow 2)).sub hinv).div
          (((hinv.const_mul 6).add continuous_const).sqrt)
          (fun z => by
            have hpos : 0 < 6 * (1 / H₁ z) + 3 := by linarith [one_div_pos.mpr (hH₁_pos z)]
            exact ne_of_gt (Real.sqrt_pos.mpr hpos)))).mul h1)).div_const (Real.sqrt σ))
    have hcont_deriv : Continuous (fun z => (1 / H₁ z) * deriv (fun w => deriv H₁ w / H₁ w) z) :=
      hcont_lhs.congr (contactLine_z_integrand_eq hσ hH₁_gt hH₁_mono hH₁_d1 hH₁_d2 henergy)
    refine hbound_int.mono' hcont_deriv.aestronglyMeasurable ?_
    filter_upwards with z
    have hHz : 0 < H₁ z := hH₁_pos z
    rw [← contactLine_z_integrand_eq hσ hH₁_gt hH₁_mono hH₁_d1 hH₁_d2 henergy z,
      Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hσ),
      abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (H₁ z) ^ 2),
      abs_of_pos (hH₁_mono z)]
    dsimp only [bound]
    calc
      1 / H₁ z ^ 2 *
          |(5 * (1 / H₁ z) ^ 3 - (1 / H₁ z) ^ 2 - 1 / H₁ z) /
            Real.sqrt (6 * (1 / H₁ z) + 3)| * deriv H₁ z / Real.sqrt σ
          ≤ 1 / H₁ z ^ 2 * 7 * deriv H₁ z / Real.sqrt σ := by
        gcongr
        · exact (hH₁_mono z).le
        · exact abs_inv_integrand_le (hH₁_gt z)
      _ = 7 / Real.sqrt σ * (deriv H₁ z / H₁ z ^ 2) := by ring
  have hΦ_bot : Tendsto Φ atBot (𝓝 (-contactLineAntideriv 1 / Real.sqrt σ)) := by
    have hcont1 := (hasDerivAt_contactLineAntideriv (t := 1) (by norm_num)).continuousAt
    have hinv : Tendsto (fun z => 1 / H₁ z) atBot (𝓝 1) := by
      simpa [one_div, Function.comp_def] using (tendsto_inv₀ one_ne_zero).comp hH₁_bot
    exact ((hcont1.tendsto.comp hinv).neg).div_const (Real.sqrt σ)
  have hΦ_top : Tendsto Φ atTop (𝓝 (-contactLineAntideriv 0 / Real.sqrt σ)) := by
    have hcont0 := (hasDerivAt_contactLineAntideriv (t := 0) (by norm_num)).continuousAt
    have hinv : Tendsto (fun z => 1 / H₁ z) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hH₁_top
    exact ((hcont0.tendsto.comp hinv).neg).div_const (Real.sqrt σ)
  rw [MeasureTheory.integral_of_hasDerivAt_of_tendsto hΦ_deriv hΦ_integrable hΦ_bot hΦ_top,
    contactLineIntegral_eq]
  dsimp only [contactLineAntideriv]
  have h9 : Real.sqrt (6 * 1 + 3) = 3 := by
    rw [show (6 * 1 + 3 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt (6 * 0 + 3) = Real.sqrt 3 := by ring_nf
  rw [h9, h3]
  ring

end ContactLineIntegral

end Papers.arxiv_1207_1057

end
