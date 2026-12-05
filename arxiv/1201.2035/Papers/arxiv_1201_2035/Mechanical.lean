module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiyue Ouyang, Vincent Andrieu, and
   Bayu Jayawardhana, "On the Characterization of the Duhem Hysteresis Operator with Clockwise
   Input-Output Dynamics", arXiv:1201.2035 (v2, 2012-07-19; Systems & Control Letters, 2013,
   DOI: 10.1016/j.sysconle.2012.11.022), https://arxiv.org/abs/1201.2035v2. Original paper copyright
   (c) 2012 Ruiyue Ouyang, Vincent Andrieu, and Bayu Jayawardhana, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_1201_2035.Dahl

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Stability and Passivity of Second-Order Mechanical Systems with Dahl Friction

Well-posedness, Lyapunov dissipation, state boundedness, largest zero-velocity invariant set,
asymptotic convergence, forced passivity, and parameter-independent proportional velocity feedback
for second-order mechanical systems with `r = 1` Dahl hysteretic friction from Ruiyue Ouyang,
Vincent Andrieu, and Bayu Jayawardhana, *On the Characterization of the Duhem Hysteresis Operator
with Clockwise Input-Output Dynamics* (`arXiv:1201.2035v2`, Systems & Control Letters, 2013),
formalized in Lean with standard axioms in `Papers.arxiv_1201_2035`.

## Main declarations

* **Unforced mechanical system & scalar ODE equivalence**: `IsDahlMechanicalSolution`,
  `IsDahlMechanicalSolution.isDuhemSolution_x3`,
  `IsDahlMechanicalSolution.eqOn_duhemOperator`,
  `IsDahlMechanicalSolution.scalar_ode`,
  `isDahlMechanicalSolution_iff_scalar_ode`,
  `isDahlMechanicalSolution_of_scalar_ode`.
* **Invariance, uniqueness & global existence**: `IsDahlMechanicalSolution.x3_mem_Ioo`,
  `eqOn_Ici_of_isDahlMechanicalSolution`, `exists_isDahlMechanicalSolution`.
* **Mechanical Lyapunov function & dissipation**: `dahlMechanicalLyapunov`,
  `dahlMechanicalLyapunov_eq_dahlStorage`, `le_dahlMechanicalLyapunov`,
  `dahlMechanicalLyapunov_nonneg`, `exists_le_dahlMechanicalLyapunov_of_norm_le`,
  `IsDahlMechanicalSolution.isC1OnNonneg_dahlMechanicalLyapunov`,
  `IsDahlMechanicalSolution.derivWithin_dahlMechanicalLyapunov_le`,
  `IsDahlMechanicalSolution.dahlMechanicalLyapunov_add_integral_le`.
* **Boundedness, invariant set & asymptotic convergence**:
  `isBounded_x1_x2_of_isDahlMechanicalSolution`,
  `isBounded_of_isDahlMechanicalSolution`,
  `dahlMechanicalInvariantSet`,
  `mem_dahlMechanicalInvariantSet_iff_exists_zero_velocity_solution`,
  `tendsto_x2_zero_of_isDahlMechanicalSolution`,
  `tendsto_restoring_plus_friction_zero_of_isDahlMechanicalSolution`,
  `tendsto_infDist_dahlMechanicalInvariantSet`,
  `exists_and_forall_mapClusterPt_mem_dahlMechanicalInvariantSet`.
* **Forced passivity & proportional velocity feedback**:
  `IsForcedDahlMechanicalSolution`, `dahlForcedLyapunov`,
  `ae_deriv_dahlForcedLyapunov_le`, `dahlForcedLyapunov_sub_le_integral`,
  `isForcedDahlMechanicalSolution_feedback_iff_isDahlMechanicalSolution_zero`,
  `exists_isForcedDahlMechanicalSolution_feedback`,
  `eqOn_Ici_of_isForcedDahlMechanicalSolution_feedback`,
  `derivWithin_dahlForcedLyapunov_feedback_le`,
  `tendsto_x2_zero_of_isForcedDahlMechanicalSolution_feedback`.

## Source correspondence

* Section 1 (forced mechanical system, passivity from force $F$ to velocity $x_2$, and proportional
  velocity feedback $F = -d x_2$) and Section 4.2 (second-order mechanical system
  $m \ddot{x} + d \dot{x} + k x + \Phi(x) = 0$ with Dahl friction, Lyapunov dissipation, state
  boundedness, and convergence to $\{(x_1, x_2, x_3) \mid k x_1 = -x_3,\, x_2 = 0\}$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1201_2035

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

/-! ### Section 1: State-space formulation and scalar second-order hysteretic ODE -/

section StateSpaceAndScalarODE

private lemma duhemSlope_dahl_one_eq (ρ Fc σ ξ v : ℝ) :
    duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) σ ξ v = ρ * v - (ρ / Fc) * σ * |v| := by
  rw [duhemSlope_def, dahlF1_one, dahlF2_one]
  calc ρ * (1 - σ / Fc) * max 0 v + ρ * (1 + σ / Fc) * min 0 v
      = ρ * (max 0 v + min 0 v) - (ρ / Fc) * σ * (max 0 v - min 0 v) := by ring
    _ = ρ * v - (ρ / Fc) * σ * |v| := by rw [max_zero_add_min_zero, max_zero_sub_min_zero]

private lemma eq_add_integral_derivWithin_of_isC1OnNonneg {f : ℝ → ℝ} (hf : IsC1OnNonneg f)
    {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 + ∫ s in (0 : ℝ)..t, derivWithin f (Set.Ici 0) s := by
  have hsub := hf.isACOnNonneg.integral_deriv_eq_sub le_rfl ht
  have hcongr : (∫ s in (0 : ℝ)..t, derivWithin f (Set.Ici 0) s) = ∫ s in (0 : ℝ)..t, deriv f s :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le ht] at hs; exact hf.derivWithin_eq_deriv hs.1)
  linarith

/-- State-space `C¹([0, ∞))` solution predicate for the unforced second-order mechanical system
`x₁' = x₂`, `x₂' = -(k / m) x₁ - (d / m) x₂ - x₃ / m`,
`x₃' = duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) x₃ x₁ x₂` with initial state `x(0) = x₀`. -/
def IsDahlMechanicalSolution (m d k ρ Fc : ℝ) (x₀ : ℝ × ℝ × ℝ) (x : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsC1OnNonneg (fun t ↦ (x t).1) ∧ IsC1OnNonneg (fun t ↦ (x t).2.1) ∧
  IsC1OnNonneg (fun t ↦ (x t).2.2) ∧ x 0 = x₀ ∧ ∀ t ≥ 0,
    derivWithin (fun s ↦ (x s).1) (Set.Ici 0) t = (x t).2.1 ∧
    derivWithin (fun s ↦ (x s).2.1) (Set.Ici 0) t =
      -(k / m) * (x t).1 - (d / m) * (x t).2.1 - (x t).2.2 / m ∧
    derivWithin (fun s ↦ (x s).2.2) (Set.Ici 0) t =
      duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1

theorem isDahlMechanicalSolution_def (m d k ρ Fc : ℝ) (x₀ : ℝ × ℝ × ℝ) (x : ℝ → ℝ × ℝ × ℝ) :
    IsDahlMechanicalSolution m d k ρ Fc x₀ x =
      (IsC1OnNonneg (fun t ↦ (x t).1) ∧ IsC1OnNonneg (fun t ↦ (x t).2.1) ∧
        IsC1OnNonneg (fun t ↦ (x t).2.2) ∧ x 0 = x₀ ∧ ∀ t ≥ 0,
          derivWithin (fun s ↦ (x s).1) (Set.Ici 0) t = (x t).2.1 ∧
          derivWithin (fun s ↦ (x s).2.1) (Set.Ici 0) t =
            -(k / m) * (x t).1 - (d / m) * (x t).2.1 - (x t).2.2 / m ∧
          derivWithin (fun s ↦ (x s).2.2) (Set.Ici 0) t =
            duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1) := rfl

@[simp, grind =]
theorem isDahlMechanicalSolution_iff (m d k ρ Fc : ℝ) (x₀ : ℝ × ℝ × ℝ) (x : ℝ → ℝ × ℝ × ℝ) :
    IsDahlMechanicalSolution m d k ρ Fc x₀ x ↔
      IsC1OnNonneg (fun t ↦ (x t).1) ∧ IsC1OnNonneg (fun t ↦ (x t).2.1) ∧
      IsC1OnNonneg (fun t ↦ (x t).2.2) ∧ x 0 = x₀ ∧ ∀ t ≥ 0,
        derivWithin (fun s ↦ (x s).1) (Set.Ici 0) t = (x t).2.1 ∧
        derivWithin (fun s ↦ (x s).2.1) (Set.Ici 0) t =
          -(k / m) * (x t).1 - (d / m) * (x t).2.1 - (x t).2.2 / m ∧
        derivWithin (fun s ↦ (x s).2.2) (Set.Ici 0) t =
          duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1 := Iff.rfl

private theorem IsDahlMechanicalSolution.isC1OnNonneg_x1 {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) :
    IsC1OnNonneg (fun t ↦ (x t).1) := hx.1
private theorem IsDahlMechanicalSolution.isC1OnNonneg_x2 {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) :
    IsC1OnNonneg (fun t ↦ (x t).2.1) := hx.2.1
private theorem IsDahlMechanicalSolution.isC1OnNonneg_x3 {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) :
    IsC1OnNonneg (fun t ↦ (x t).2.2) := hx.2.2.1
private theorem IsDahlMechanicalSolution.initial {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) :
    x 0 = x₀ := hx.2.2.2.1
private theorem IsDahlMechanicalSolution.derivWithin_x1 {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s ↦ (x s).1) (Set.Ici 0) t = (x t).2.1 := (hx.2.2.2.2 t ht).1
private theorem IsDahlMechanicalSolution.derivWithin_x2 {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s ↦ (x s).2.1) (Set.Ici 0) t =
      -(k / m) * (x t).1 - (d / m) * (x t).2.1 - (x t).2.2 / m := (hx.2.2.2.2 t ht).2.1
private theorem IsDahlMechanicalSolution.derivWithin_x3 {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s ↦ (x s).2.2) (Set.Ici 0) t =
      duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1 :=
  (hx.2.2.2.2 t ht).2.2

/-- The friction state component `t ↦ (x t).2.2` of any `IsDahlMechanicalSolution` is a
Carathéodory solution of the `r = 1` Dahl Duhem operator driven by displacement `t ↦ (x t).1`. -/
theorem IsDahlMechanicalSolution.isDuhemSolution_x3 {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) :
    IsDuhemSolution (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1)
      (fun t ↦ (x t).1) x₀.2.2 (fun t ↦ (x t).2.2) := by
  rw [isDuhemSolution_iff]
  refine ⟨hx.isC1OnNonneg_x3.isACOnNonneg, congrArg (fun p ↦ p.2.2) hx.initial, ?_⟩
  rw [ae_restrict_iff' measurableSet_Ici]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne0] with t ht0 ht
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hd3 := hx.isC1OnNonneg_x3.hasDerivAt ht_pos
  rw [← hx.isC1OnNonneg_x3.derivWithin_eq_deriv ht_pos, hx.derivWithin_x3 ht,
    ← hx.derivWithin_x1 ht, hx.isC1OnNonneg_x1.derivWithin_eq_deriv ht_pos] at hd3
  exact hd3

/-- Along any `IsDahlMechanicalSolution`, the friction force `(x t).2.2` agrees on `[0, ∞)` with
the `r = 1` Dahl Duhem operator applied to the displacement trajectory `t ↦ (x t).1`. -/
theorem IsDahlMechanicalSolution.eqOn_duhemOperator {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) :
    ∀ t ≥ 0, (x t).2.2 =
      duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun s ↦ (x s).1) x₀.2.2 t :=
  fun _ ht ↦ eqOn_duhemOperator_of_isDuhemSolution isOpen_univ
    (contDiff_dahlF1 le_rfl).contDiffOn (contDiff_dahlF2 le_rfl).contDiffOn
    hx.isC1OnNonneg_x1.isACOnNonneg hx.isDuhemSolution_x3 (fun _ _ ↦ trivial) ht

/-- Along any `IsDahlMechanicalSolution` with `0 < m`, the displacement `x₁(t) = (x t).1` has a
`C¹([0, ∞))` one-sided derivative and satisfies the scalar second-order hysteretic ODE
`m x₁'' + d x₁' + k x₁ + Φ(x₁, x₃₀) = 0` on `[0, ∞)`. -/
theorem IsDahlMechanicalSolution.scalar_ode {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x) :
    IsC1OnNonneg (derivWithin (fun s ↦ (x s).1) (Set.Ici 0)) ∧
      ∀ t ≥ 0,
        m * derivWithin (derivWithin (fun s ↦ (x s).1) (Set.Ici 0)) (Set.Ici 0) t +
          d * derivWithin (fun s ↦ (x s).1) (Set.Ici 0) t + k * (x t).1 +
          duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun s ↦ (x s).1) x₀.2.2 t = 0 := by
  have heq2 : EqOn (derivWithin (fun s ↦ (x s).1) (Set.Ici 0)) (fun s ↦ (x s).2.1) (Set.Ici 0) :=
    fun s hs ↦ hx.derivWithin_x1 hs
  refine ⟨(isC1OnNonneg_iff _).mpr (((isC1OnNonneg_iff _).mp hx.isC1OnNonneg_x2).congr heq2),
    fun t ht ↦ ?_⟩
  rw [derivWithin_congr heq2 (heq2 ht), hx.derivWithin_x2 ht, hx.derivWithin_x1 ht,
    ← hx.eqOn_duhemOperator t ht]
  field_simp [hm.ne']; ring

/-- Equivalence between the state-space `IsDahlMechanicalSolution` predicate and the scalar
second-order hysteretic differential equation `m x₁'' + d x₁' + k x₁ + Φ(x₁, x₃₀) = 0` on
`[0, ∞)` when `0 < m`, `0 < ρ`, and `0 < Fc`. -/
theorem isDahlMechanicalSolution_iff_scalar_ode {m d k ρ Fc : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hFc : 0 < Fc) (x₀ : ℝ × ℝ × ℝ) (x : ℝ → ℝ × ℝ × ℝ) :
    IsDahlMechanicalSolution m d k ρ Fc x₀ x ↔
      IsC1OnNonneg (fun t ↦ (x t).1) ∧ IsC1OnNonneg (derivWithin (fun t ↦ (x t).1) (Set.Ici 0)) ∧
      x 0 = x₀ ∧ (∀ t ≥ 0, (x t).2.1 = derivWithin (fun s ↦ (x s).1) (Set.Ici 0) t) ∧
      (∀ t ≥ 0, (x t).2.2 =
        duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun s ↦ (x s).1) x₀.2.2 t) ∧
      ∀ t ≥ 0,
        m * derivWithin (derivWithin (fun s ↦ (x s).1) (Set.Ici 0)) (Set.Ici 0) t +
          d * derivWithin (fun s ↦ (x s).1) (Set.Ici 0) t + k * (x t).1 +
          duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun s ↦ (x s).1) x₀.2.2 t = 0 := by
  constructor
  · intro hx; obtain ⟨hc2, hode⟩ := hx.scalar_ode hm
    exact ⟨hx.isC1OnNonneg_x1, hc2, hx.initial, fun _ ht ↦ (hx.derivWithin_x1 ht).symm,
      hx.eqOn_duhemOperator, hode⟩
  · rintro ⟨hx1, hdx1, hinit, heq2, heq3, hode⟩
    let y : ℝ → ℝ := duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun s ↦ (x s).1) x₀.2.2
    have hy_sol : IsDuhemSolution (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun s ↦ (x s).1) x₀.2.2 y :=
      (hasGlobalDuhemOperator_dahl hρ hFc le_rfl).isDuhemSolution_duhemOperator
        hx1.isACOnNonneg x₀.2.2
    have hy_c1 : IsC1OnNonneg y := hy_sol.isC1OnNonneg (D := Set.univ) hx1
      (contDiff_dahlF1 le_rfl).continuous.continuousOn
      (contDiff_dahlF2 le_rfl).continuous.continuousOn (fun _ _ ↦ trivial)
    have heq2_on : EqOn (fun t ↦ (x t).2.1)
        (derivWithin (fun s ↦ (x s).1) (Set.Ici 0)) (Set.Ici 0) := heq2
    have heq3_on : EqOn (fun t ↦ (x t).2.2) y (Set.Ici 0) := heq3
    refine (isDahlMechanicalSolution_iff _ _ _ _ _ _ _).mpr
      ⟨hx1, (isC1OnNonneg_iff _).mpr (((isC1OnNonneg_iff _).mp hdx1).congr heq2_on),
        (isC1OnNonneg_iff _).mpr (((isC1OnNonneg_iff _).mp hy_c1).congr heq3_on), hinit,
        fun t ht ↦ ⟨(heq2 t ht).symm, ?_, ?_⟩⟩
    · rw [derivWithin_congr heq2_on (heq2 t ht)]
      have ht_ode := hode t ht; rw [← heq2 t ht, ← heq3 t ht] at ht_ode
      rw [show derivWithin (derivWithin (fun s ↦ (x s).1) (Set.Ici 0)) (Set.Ici 0) t =
        (-k * (x t).1 - d * (x t).2.1 - (x t).2.2) / m by rw [eq_div_iff hm.ne']; linarith]; ring
    · rw [derivWithin_congr heq3_on (heq3 t ht)]
      have huniq := UniqueDiffWithinAt.eq_deriv (Set.Ici t) (uniqueDiffWithinAt_Ici t)
        (hy_c1.hasDerivWithinAt_Ici ht) (hy_sol.hasDerivWithinAt_Ici (D := Set.univ) hx1
          (contDiff_dahlF1 le_rfl).continuous.continuousOn
          (contDiff_dahlF2 le_rfl).continuous.continuousOn (fun _ _ ↦ trivial) ht)
      rwa [← heq3_on ht, ← heq2 t ht] at huniq

/-- Lifting a scalar solution `x₁` of `m x₁'' + d x₁' + k x₁ + Φ(x₁, x₃₀) = 0` on `[0, ∞)` to the
state-space trajectory `t ↦ (x₁ t, derivWithin x₁ (Set.Ici 0) t, Φ(x₁, x₃₀)(t))`. -/
theorem isDahlMechanicalSolution_of_scalar_ode {m d k ρ Fc : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hFc : 0 < Fc) {x₁ : ℝ → ℝ} (x₃₀ : ℝ) (hx₁ : IsC1OnNonneg x₁)
    (hdx₁ : IsC1OnNonneg (derivWithin x₁ (Set.Ici 0)))
    (hode : ∀ t ≥ 0,
      m * derivWithin (derivWithin x₁ (Set.Ici 0)) (Set.Ici 0) t +
        d * derivWithin x₁ (Set.Ici 0) t + k * x₁ t +
        duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) x₁ x₃₀ t = 0) :
    IsDahlMechanicalSolution m d k ρ Fc (x₁ 0, derivWithin x₁ (Set.Ici 0) 0, x₃₀)
      (fun t ↦ (x₁ t, derivWithin x₁ (Set.Ici 0) t,
        duhemOperator (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) x₁ x₃₀ t)) :=
  (isDahlMechanicalSolution_iff_scalar_ode hm hρ hFc _ _).mpr
    ⟨hx₁, hdx₁, Prod.ext rfl (Prod.ext rfl (duhemOperator_zero _ _ _ _)),
      fun _ _ ↦ rfl, fun _ _ ↦ rfl, hode⟩

end StateSpaceAndScalarODE

/-! ### Section 2: `(-F_c, F_c)` invariance, uniqueness, and global existence -/

section WellPosedness

/-- Forward invariance of `(-Fc, Fc)` for the friction component `(x t).2.2` of any
`IsDahlMechanicalSolution` with `0 < ρ`, `0 < Fc`, and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem IsDahlMechanicalSolution.x3_mem_Ioo {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hρ : 0 < ρ) (hFc : 0 < Fc) (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc)
    {t : ℝ} (ht : 0 ≤ t) :
    -Fc < (x t).2.2 ∧ (x t).2.2 < Fc :=
  isDuhemSolution_dahl_mem_Ioo hρ hFc hx.isC1OnNonneg_x1.isACOnNonneg hx.isDuhemSolution_x3
    hx₀_gt hx₀_lt ht

private noncomputable def dahlMechField (m d k ρ Fc : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.2.1,
   -(k / m) * p.1 - (d / m) * p.2.1 - p.2.2 / m,
   duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) p.2.2 p.1 p.2.1)

private lemma abs_mech_accel_sub_le (m d k : ℝ) (p q : ℝ × ℝ × ℝ) :
    |(-(k / m) * p.1 - (d / m) * p.2.1 - p.2.2 / m) -
      (-(k / m) * q.1 - (d / m) * q.2.1 - q.2.2 / m)| ≤
      (|k / m| + |d / m| + |1 / m|) * ‖p - q‖ := by
  rw [show (-(k / m) * p.1 - (d / m) * p.2.1 - p.2.2 / m) -
      (-(k / m) * q.1 - (d / m) * q.2.1 - q.2.2 / m) =
      -(k / m) * (p.1 - q.1) - (d / m) * (p.2.1 - q.2.1) - (1 / m) * (p.2.2 - q.2.2) by ring]
  have h1 := (abs_sub (-(k / m) * (p.1 - q.1) - (d / m) * (p.2.1 - q.2.1))
    ((1 / m) * (p.2.2 - q.2.2))).trans
    (add_le_add (abs_sub (-(k / m) * (p.1 - q.1)) ((d / m) * (p.2.1 - q.2.1))) le_rfl)
  rw [abs_mul, abs_neg, abs_mul, abs_mul] at h1
  have hd1 : |p.1 - q.1| ≤ ‖p - q‖ := le_max_left _ _
  have hd2 : |p.2.1 - q.2.1| ≤ ‖p - q‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : |p.2.2 - q.2.2| ≤ ‖p - q‖ := (le_max_right _ _).trans (le_max_right _ _)
  nlinarith [abs_nonneg (k / m), abs_nonneg (d / m), abs_nonneg (1 / m)]

private lemma norm_dahlMechField_sub_le (m d k ρ Fc : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {p q : ℝ × ℝ × ℝ} (hp2 : |p.2.1| ≤ M) (hq3 : |q.2.2| ≤ M) :
    ‖dahlMechField m d k ρ Fc p - dahlMechField m d k ρ Fc q‖ ≤
      (1 + |k / m| + |d / m| + |1 / m| + |ρ| + 2 * |ρ / Fc| * M) * ‖p - q‖ := by
  set L : ℝ := 1 + |k / m| + |d / m| + |1 / m| + |ρ| + 2 * |ρ / Fc| * M
  have hd2 : |p.2.1 - q.2.1| ≤ ‖p - q‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : |p.2.2 - q.2.2| ≤ ‖p - q‖ := (le_max_right _ _).trans (le_max_right _ _)
  refine max_le ?_ (max_le ?_ ?_)
  · rw [Prod.fst_sub, Real.norm_eq_abs]
    have h1 : 1 ≤ L := by
      dsimp only [L]
      linarith [abs_nonneg (k / m), abs_nonneg (d / m), abs_nonneg (1 / m), abs_nonneg ρ,
        mul_nonneg (abs_nonneg (ρ / Fc)) hM]
    exact hd2.trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (norm_nonneg (p - q)))
  · exact (abs_mech_accel_sub_le m d k p q).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [L]; linarith [abs_nonneg ρ, mul_nonneg (abs_nonneg (ρ / Fc)) hM])
      (norm_nonneg (p - q)))
  · change |(duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) p.2.2 p.1 p.2.1 -
      duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) q.2.2 q.1 q.2.1)| ≤ L * ‖p - q‖
    rw [duhemSlope_dahl_one_eq, duhemSlope_dahl_one_eq,
      show (ρ * p.2.1 - ρ / Fc * p.2.2 * |p.2.1|) - (ρ * q.2.1 - ρ / Fc * q.2.2 * |q.2.1|) =
        ρ * (p.2.1 - q.2.1) - (ρ / Fc) * ((p.2.2 - q.2.2) * |p.2.1| +
          q.2.2 * (|p.2.1| - |q.2.1|)) by ring]
    have hq1 : |((p.2.2 - q.2.2) * |p.2.1|)| ≤ M * ‖p - q‖ := by
      rw [abs_mul, abs_abs, mul_comm]; exact mul_le_mul hp2 hd3 (abs_nonneg _) hM
    have hq2 : |(q.2.2 * (|p.2.1| - |q.2.1|))| ≤ M * ‖p - q‖ := by
      rw [abs_mul]
      exact mul_le_mul hq3 ((abs_abs_sub_abs_le_abs_sub _ _).trans hd2) (abs_nonneg _) hM
    have htri : |ρ * (p.2.1 - q.2.1) - (ρ / Fc) * ((p.2.2 - q.2.2) * |p.2.1| +
        q.2.2 * (|p.2.1| - |q.2.1|))| ≤ (|ρ| + 2 * |ρ / Fc| * M) * ‖p - q‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul_of_nonneg_left hd2 (abs_nonneg ρ),
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hq1 hq2))
          (abs_nonneg (ρ / Fc))]
    exact htri.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [L]; linarith [abs_nonneg (k / m), abs_nonneg (d / m), abs_nonneg (1 / m)])
      (norm_nonneg (p - q)))

private lemma continuousOn_dahlMechField_comp (m d k ρ Fc : ℝ) {s : Set ℝ} {z : ℝ → ℝ × ℝ × ℝ}
    (hz : ContinuousOn z s) : ContinuousOn (fun t ↦ dahlMechField m d k ρ Fc (z t)) s := by
  have hz1 := continuous_fst.comp_continuousOn hz
  have hz2 := (continuous_fst.comp continuous_snd).comp_continuousOn hz
  have hz3 := (continuous_snd.comp continuous_snd).comp_continuousOn hz
  refine hz2.prodMk (ContinuousOn.prodMk
    (((continuousOn_const.mul hz1).sub (continuousOn_const.mul hz2)).sub (hz3.div_const m)) ?_)
  rw [show (fun t ↦ duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (z t).2.2 (z t).1 (z t).2.1) =
      fun t ↦ ρ * (z t).2.1 - (ρ / Fc) * (z t).2.2 * |(z t).2.1| from
    funext fun t ↦ duhemSlope_dahl_one_eq ρ Fc (z t).2.2 (z t).1 (z t).2.1]
  exact (continuousOn_const.mul hz2).sub ((continuousOn_const.mul hz3).mul hz2.abs)

/-- **Global uniqueness of `IsDahlMechanicalSolution` on `[0, ∞)`.** -/
theorem eqOn_Ici_of_isDahlMechanicalSolution {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x y : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hy : IsDahlMechanicalSolution m d k ρ Fc x₀ y) :
    EqOn x y (Set.Ici 0) := by
  intro T hT
  have hx_c : ContinuousOn x (Icc 0 T) := (hx.isC1OnNonneg_x1.continuousOn.prodMk
    (hx.isC1OnNonneg_x2.continuousOn.prodMk hx.isC1OnNonneg_x3.continuousOn)).mono
    Icc_subset_Ici_self
  have hy_c : ContinuousOn y (Icc 0 T) := (hy.isC1OnNonneg_x1.continuousOn.prodMk
    (hy.isC1OnNonneg_x2.continuousOn.prodMk hy.isC1OnNonneg_x3.continuousOn)).mono
    Icc_subset_Ici_self
  obtain ⟨Bx, hBx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_c
  obtain ⟨By, hBy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
  let M : ℝ := max (max Bx By) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let L : ℝ := 1 + |k / m| + |d / m| + |1 / m| + |ρ| + 2 * |ρ / Fc| * M
  have hL_nn : 0 ≤ L := by positivity
  let u : ℝ → ℝ := fun s ↦ ‖x s - y s‖
  have hu_c : ContinuousOn u (Icc 0 T) := (hx_c.sub hy_c).norm
  have h0 : x 0 = y 0 := hx.initial.trans hy.initial.symm
  have hint_sol {z : ℝ → ℝ × ℝ × ℝ} (hz : IsDahlMechanicalSolution m d k ρ Fc x₀ z)
      {t : ℝ} (ht : 0 ≤ t) :
      (z t).1 = (z 0).1 + (∫ s in (0 : ℝ)..t, (dahlMechField m d k ρ Fc (z s)).1) ∧
      (z t).2.1 = (z 0).2.1 + (∫ s in (0 : ℝ)..t, (dahlMechField m d k ρ Fc (z s)).2.1) ∧
      (z t).2.2 = (z 0).2.2 + (∫ s in (0 : ℝ)..t, (dahlMechField m d k ρ Fc (z s)).2.2) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [eq_add_integral_derivWithin_of_isC1OnNonneg hz.isC1OnNonneg_x1 ht]; congr 1
      exact intervalIntegral.integral_congr fun _ hs ↦ hz.derivWithin_x1 (uIcc_of_le ht ▸ hs).1
    · rw [eq_add_integral_derivWithin_of_isC1OnNonneg hz.isC1OnNonneg_x2 ht]; congr 1
      exact intervalIntegral.integral_congr fun _ hs ↦ hz.derivWithin_x2 (uIcc_of_le ht ▸ hs).1
    · rw [eq_add_integral_derivWithin_of_isC1OnNonneg hz.isC1OnNonneg_x3 ht]; congr 1
      exact intervalIntegral.integral_congr fun _ hs ↦ hz.derivWithin_x3 (uIcc_of_le ht ▸ hs).1
  have hgr : ∀ t ∈ Icc 0 T, u t ≤ 0 + ∫ s in (0 : ℝ)..t, L * u s := by
    intro t ht; rw [zero_add]
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hVx := (continuousOn_dahlMechField_comp m d k ρ Fc hx_c).mono (uIcc_of_le ht.1 ▸ hsub)
    have hVy := (continuousOn_dahlMechField_comp m d k ρ Fc hy_c).mono (uIcc_of_le ht.1 ▸ hsub)
    have hLu_ii : IntervalIntegrable (fun s ↦ L * u s) volume 0 t :=
      ((hu_c.mono (uIcc_of_le ht.1 ▸ hsub)).const_mul L).intervalIntegrable
    have hpt : ∀ s ∈ Ioc 0 t, ‖dahlMechField m d k ρ Fc (x s) - dahlMechField m d k ρ Fc (y s)‖ ≤
        L * u s := fun s hs ↦ norm_dahlMechField_sub_le m d k ρ Fc hM_nn
      (((le_max_left _ _).trans (le_max_right _ _)).trans
        ((hBx s ⟨hs.1.le, hs.2.trans ht.2⟩).trans ((le_max_left _ _).trans (le_max_left _ 0))))
      (((le_max_right _ _).trans (le_max_right _ _)).trans
        ((hBy s ⟨hs.1.le, hs.2.trans ht.2⟩).trans ((le_max_right _ _).trans (le_max_left _ 0))))
    have hcoord (π : ℝ × ℝ × ℝ → ℝ) (hπ_c : Continuous π)
        (hπ_sub : ∀ a b, π (a - b) = π a - π b) (hπ_le : ∀ a, ‖π a‖ ≤ ‖a‖)
        (hdiff : π (x t) - π (y t) = (∫ s in (0 : ℝ)..t, π (dahlMechField m d k ρ Fc (x s))) -
          ∫ s in (0 : ℝ)..t, π (dahlMechField m d k ρ Fc (y s))) :
        ‖π (x t - y t)‖ ≤ ∫ s in (0 : ℝ)..t, L * u s := by
      have hi_x : IntervalIntegrable (fun s ↦ π (dahlMechField m d k ρ Fc (x s))) volume 0 t :=
        (hπ_c.comp_continuousOn hVx).intervalIntegrable
      have hi_y : IntervalIntegrable (fun s ↦ π (dahlMechField m d k ρ Fc (y s))) volume 0 t :=
        (hπ_c.comp_continuousOn hVy).intervalIntegrable
      rw [hπ_sub, hdiff, ← intervalIntegral.integral_sub hi_x hi_y]
      exact intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s hs ↦ by rw [← hπ_sub]; exact (hπ_le _).trans (hpt s hs)) hLu_ii
    refine max_le (hcoord Prod.fst continuous_fst (fun _ _ ↦ rfl) (fun _ ↦ le_max_left _ _) ?_)
      (max_le (hcoord (fun p ↦ p.2.1) (continuous_fst.comp continuous_snd) (fun _ _ ↦ rfl)
          (fun _ ↦ (le_max_left _ _).trans (le_max_right _ _)) ?_)
        (hcoord (fun p ↦ p.2.2) (continuous_snd.comp continuous_snd) (fun _ _ ↦ rfl)
          (fun _ ↦ (le_max_right _ _).trans (le_max_right _ _)) ?_))
    · rw [(hint_sol hx ht.1).1, (hint_sol hy ht.1).1, h0, add_sub_add_left_eq_sub]
    · rw [(hint_sol hx ht.1).2.1, (hint_sol hy ht.1).2.1, h0, add_sub_add_left_eq_sub]
    · rw [(hint_sol hx ht.1).2.2, (hint_sol hy ht.1).2.2, h0, add_sub_add_left_eq_sub]
  have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_c
    (continuousOn_const.integrableOn_Icc) (Eventually.of_forall fun _ ↦ hL_nn) hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa only [zero_mul] using hle T (right_mem_Icc.mpr hT)))

private noncomputable def clampedDahlMechField (m d k ρ Fc R : ℝ) (p : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  (p.2.1, -(k / m) * p.1 - (d / m) * p.2.1 - p.2.2 / m,
   duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1)
     (max (-Fc) (min Fc p.2.2)) p.1 (max (-R) (min R p.2.1)))

private lemma lipschitzWith_clampedDahlMechField (m d k ρ Fc : ℝ) {R : ℝ}
    (hFc : 0 < Fc) (hR : 0 < R) :
    ∃ K : ℝ≥0, LipschitzWith K (clampedDahlMechField m d k ρ Fc R) := by
  let cl : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, max (-R) (min R p.2.1), max (-Fc) (min Fc p.2.2))
  have hcl_lip : ∀ p q, ‖cl p - cl q‖ ≤ ‖p - q‖ := fun p q ↦ by
    have h1 (B a b : ℝ) : |max (-B) (min B a) - max (-B) (min B b)| ≤ |a - b| := by
      have h : LipschitzWith (max 0 (max 0 1)) (fun v ↦ max (-B) (min B v)) :=
        (LipschitzWith.const (-B)).max ((LipschitzWith.const B).min LipschitzWith.id)
      simpa only [Real.dist_eq, max_eq_right zero_le_one, NNReal.coe_one, one_mul] using
        h.dist_le_mul a b
    exact max_le (le_max_left _ _) (max_le
      ((h1 R p.2.1 q.2.1).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((h1 Fc p.2.2 q.2.2).trans ((le_max_right _ _).trans (le_max_right _ _))))
  let M : ℝ := max R Fc
  have hM_nn : 0 ≤ M := le_trans hR.le (le_max_left R Fc)
  let C : ℝ := 1 + |k / m| + |d / m| + |1 / m| + |ρ| + 2 * |ρ / Fc| * M
  refine ⟨Real.toNNReal C, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [Real.coe_toNNReal C (by positivity), dist_eq_norm, dist_eq_norm]
  have hb2 : |(cl p).2.1| ≤ M :=
    (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans (le_max_left R Fc)
  have hb3 : |(cl q).2.2| ≤ M :=
    (abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans (le_max_right R Fc)
  have hcl_3 := (le_max_right _ _).trans ((le_max_right _ _).trans
    (norm_dahlMechField_sub_le m d k ρ Fc hM_nn hb2 hb3))
  have h1_pq : ‖p - q‖ ≤ C * ‖p - q‖ := by
    have h1C : 1 ≤ C := by
      dsimp only [C]
      linarith [abs_nonneg (k / m), abs_nonneg (d / m), abs_nonneg (1 / m), abs_nonneg ρ,
        mul_nonneg (abs_nonneg (ρ / Fc)) hM_nn]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1C (norm_nonneg (p - q))
  refine max_le (((le_max_left _ _).trans (le_max_right _ _)).trans h1_pq) (max_le ?_ ?_)
  · exact (abs_mech_accel_sub_le m d k p q).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [abs_nonneg ρ, mul_nonneg (abs_nonneg (ρ / Fc)) hM_nn])
      (norm_nonneg (p - q)))
  · exact hcl_3.trans (mul_le_mul_of_nonneg_left (hcl_lip p q) (by positivity))

private lemma dahlStorage_deriv_mul_duhemSlope_le {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc)
    (σ ξ v : ℝ) :
    (Fc / ρ) * (σ / (Fc + |σ|)) * duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) σ ξ v ≤ σ * v := by
  have hden : 0 < Fc + |σ| := add_pos_of_pos_of_nonneg hFc (abs_nonneg σ)
  rw [duhemSlope_dahl_one_eq]
  have hid : (Fc / ρ) * (σ / (Fc + |σ|)) * (ρ * v - (ρ / Fc) * σ * |v|) - σ * v =
      -(|σ| * (|σ * v| + σ * v)) / (Fc + |σ|) := by
    rw [abs_mul, mul_add, ← mul_assoc, ← sq, sq_abs]; field_simp [hρ.ne', hFc.ne', hden.ne']; ring
  have hnum : 0 ≤ |σ| * (|σ * v| + σ * v) :=
    mul_nonneg (abs_nonneg σ) (by linarith [neg_abs_le (σ * v)])
  linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le]

private lemma clamped_dahl_barrier_Ioo {ρ Fc : ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc) {x₁ w z : ℝ → ℝ}
    (hz_c : Continuous z) (hw_c : Continuous w) (hz0 : |z 0| < Fc)
    (hdz : ∀ t : ℝ, HasDerivAt z
      (duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (max (-Fc) (min Fc (z t))) (x₁ t) (w t)) t)
    {t : ℝ} (ht : 0 ≤ t) : -Fc < z t ∧ z t < Fc := by
  by_contra hnot
  have habs_ge : Fc ≤ |z t| := by
    rw [not_and_or, not_lt, not_lt] at hnot
    exact hnot.elim (fun h ↦ by rw [abs_of_neg (by linarith)]; linarith)
      fun h ↦ h.trans (le_abs_self _)
  let A : Set ℝ := {s ∈ Icc 0 t | Fc ≤ |z s|}
  have hA_ne : A.Nonempty := ⟨t, ⟨ht, le_rfl⟩, habs_ge⟩
  have hA_closed : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hz_c.abs)
  have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
  set t₁ : ℝ := sInf A
  have ht₁_mem : t₁ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by
    rw [← h0] at ht₁_mem; linarith [ht₁_mem.2]
  have hle_Ico : ∀ s ∈ Ico 0 t₁, |z s| < Fc := fun s hs ↦ by
    by_contra hs_ge
    linarith [csInf_le hA_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, le_of_not_gt hs_ge⟩, hs.2]
  have ht₁_le_Fc : |z t₁| ≤ Fc := by
    refine le_of_tendsto (hz_c.abs.continuousAt.continuousWithinAt (s := Iio t₁)) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds ht₁_pos] with s h1 h2 using (hle_Ico s ⟨h1.le, h2⟩).le
  have hcl₃_eq : ∀ s ∈ Icc 0 t₁, max (-Fc) (min Fc (z s)) = z s := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp
      (hs.2.eq_or_lt.elim (fun h ↦ h ▸ ht₁_le_Fc) (fun h ↦ (hle_Ico s ⟨hs.1, h⟩).le))
    rw [min_eq_right h2, max_eq_right h1]
  let q : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, (ρ / Fc) * |w r|
  have hq_d : ∀ s : ℝ, HasDerivAt q ((ρ / Fc) * |w s|) s := fun s ↦ by
    have hqc : Continuous fun r ↦ (ρ / Fc) * |w r| := continuous_const.mul hw_c.abs
    exact intervalIntegral.integral_hasDerivAt_right (hqc.intervalIntegrable _ _)
      (hqc.stronglyMeasurableAtFilter _ _) hqc.continuousAt
  have hmono (ε : ℝ) (hε : |ε| ≤ 1) :
      MonotoneOn (fun s ↦ (Fc - ε * z s) * Real.exp (q s)) (Icc 0 t₁) := by
    have hφ_d : ∀ s : ℝ, HasDerivAt (fun r ↦ (Fc - ε * z r) * Real.exp (q r))
        (((-ε * duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1)
          (max (-Fc) (min Fc (z s))) (x₁ s) (w s) +
          (ρ / Fc) * |w s| * (Fc - ε * z s))) * Real.exp (q s)) s := fun s ↦
      ((((hasDerivAt_const s Fc).sub ((hdz s).const_mul ε)).congr_deriv (zero_sub _)).mul
        (hq_d s).exp).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
      (fun s _ ↦ (hφ_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hφ_d s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hφ_d s).deriv, show -ε * duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1)
        (max (-Fc) (min Fc (z s))) (x₁ s) (w s) + (ρ / Fc) * |w s| * (Fc - ε * z s) =
      ρ * (|w s| - ε * w s) by
        rw [hcl₃_eq s (interior_subset hs), duhemSlope_dahl_one_eq]; field_simp [hFc.ne']; ring]
    have hew : ε * w s ≤ |w s| := (le_abs_self _).trans
      (by rw [abs_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hε (abs_nonneg _))
    exact mul_nonneg (mul_nonneg hρ.le (sub_nonneg.mpr hew)) (Real.exp_nonneg _)
  have hb1 := hmono 1 (by norm_num) ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
  have hb2 := hmono (-1) (by norm_num) ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
  dsimp only at hb1 hb2
  rw [show q 0 = 0 from intervalIntegral.integral_same, Real.exp_zero, mul_one] at hb1 hb2
  have hexp_pos : 0 < Real.exp (q t₁) := Real.exp_pos _
  obtain ⟨hz0_gt, hz0_lt⟩ := abs_lt.mp hz0
  linarith [abs_lt.mpr ⟨show -Fc < z t₁ by nlinarith, show z t₁ < Fc by nlinarith⟩, ht₁_mem.2]

private lemma exists_isDahlMechanicalSolution_of_nonneg {m d k ρ Fc : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hk : 0 ≤ k) (hρ : 0 < ρ) (hFc : 0 < Fc)
    {x₀ : ℝ × ℝ × ℝ} (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    ∃ x : ℝ → ℝ × ℝ × ℝ, IsDahlMechanicalSolution m d k ρ Fc x₀ x := by
  let V0 : ℝ := (1 / 2) * k * x₀.1 ^ 2 + (1 / 2) * m * x₀.2.1 ^ 2 +
    dahlStorage ρ Fc (x₀.2.2, x₀.1)
  have hst0_nn : 0 ≤ dahlStorage ρ Fc (x₀.2.2, x₀.1) :=
    dahlStorage_nonneg hρ (mem_dahlDomain_iff.mpr ⟨hx₀_gt, hx₀_lt⟩)
  have hV0_nn : 0 ≤ V0 := by positivity
  let R : ℝ := Real.sqrt ((2 / m) * V0) + Fc / d + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨K, hLip⟩ := lipschitzWith_clampedDahlMechField m d k ρ Fc hFc hR_pos
  let γ : ℝ → ℝ × ℝ × ℝ := ODE.globalSolution (clampedDahlMechField m d k ρ Fc R) hLip x₀
  have hγ0 : γ 0 = x₀ := ODE.globalSolution_zero _ hLip x₀
  have hγ_c : Continuous γ := ODE.continuous_globalSolution_apply _ hLip x₀
  have hγ_d : ∀ t : ℝ, HasDerivAt γ (clampedDahlMechField m d k ρ Fc R (γ t)) t :=
    ODE.hasDerivAt_globalSolution _ hLip x₀
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1) (γ t).2.1 t := fun t ↦ by
    simpa [clampedDahlMechField] using (hγ_d t).hasFDerivAt.fst.hasDerivAt
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).2.1)
      (-(k / m) * (γ t).1 - (d / m) * (γ t).2.1 - (γ t).2.2 / m) t := fun t ↦ by
    simpa [clampedDahlMechField] using (hγ_d t).hasFDerivAt.snd.fst.hasDerivAt
  let cl₂ : ℝ → ℝ := fun v ↦ max (-R) (min R v)
  let cl₃ : ℝ → ℝ := fun σ ↦ max (-Fc) (min Fc σ)
  let g₃ : ℝ → ℝ := fun t ↦
    duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (cl₃ (γ t).2.2) (γ t).1 (cl₂ (γ t).2.1)
  have hg₃_c : Continuous g₃ := by
    have heq : g₃ = fun t ↦ ρ * cl₂ (γ t).2.1 - (ρ / Fc) * cl₃ (γ t).2.2 * |cl₂ (γ t).2.1| :=
      funext fun t ↦ duhemSlope_dahl_one_eq _ _ _ _ _
    rw [heq]; dsimp only [cl₂, cl₃]; fun_prop
  have hd3 : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).2.2) (g₃ t) t := fun t ↦ by
    simpa [clampedDahlMechField, g₃, cl₂, cl₃] using (hγ_d t).hasFDerivAt.snd.snd.hasDerivAt
  have hx3_Ioo : ∀ t ≥ 0, -Fc < (γ t).2.2 ∧ (γ t).2.2 < Fc := fun t ht ↦
    clamped_dahl_barrier_Ioo (z := fun s ↦ (γ s).2.2) hρ hFc (by fun_prop)
      (by dsimp only [cl₂]; fun_prop) (by rw [hγ0]; exact abs_lt.mpr ⟨hx₀_gt, hx₀_lt⟩) hd3 ht
  let V : ℝ → ℝ := fun s ↦ (1 / 2) * k * (γ s).1 ^ 2 + (1 / 2) * m * (γ s).2.1 ^ 2 +
    dahlStorage ρ Fc ((γ s).2.2, (γ s).1)
  have hV_d : ∀ s ≥ 0, HasDerivAt V
      (-d * (γ s).2.1 ^ 2 - (γ s).2.1 * (γ s).2.2 +
        (Fc / ρ) * ((γ s).2.2 / (Fc + |(γ s).2.2|)) * g₃ s) s := fun s hs ↦ by
    obtain ⟨hgt, hlt⟩ := hx3_Ioo s hs
    have hfd := hasFDerivAt_dahlStorage (ρ := ρ) (Fc := Fc)
      (p := ((γ s).2.2, (γ s).1)) (mem_dahlDomain_iff.mpr ⟨hgt, hlt⟩)
    have hst : HasDerivAt (fun r ↦ dahlStorage ρ Fc ((γ r).2.2, (γ r).1))
        ((Fc / ρ) * ((γ s).2.2 / (Fc + |(γ s).2.2|)) * g₃ s) s := by
      refine ((hfd.comp s ((hd3 s).hasFDerivAt.prodMk (hd1 s).hasFDerivAt)).hasDerivAt).congr_deriv
        ?_; simp [smul_eq_mul, mul_assoc]
    exact (((((hd1 s).pow 2).const_mul ((1 / 2) * k)).add
      (((hd2 s).pow 2).const_mul ((1 / 2) * m))).congr_deriv (by field_simp [hm.ne']; ring)).add hst
  have hV_anti : AntitoneOn V (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s hs ↦ (hV_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hV_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs0 : 0 ≤ s := interior_subset hs
        rw [(hV_d s hs0).deriv]
        obtain ⟨hgt, hlt⟩ := hx3_Ioo s hs0
        have hd_st : (Fc / ρ) * ((γ s).2.2 / (Fc + |(γ s).2.2|)) * g₃ s ≤
            (γ s).2.2 * cl₂ (γ s).2.1 := by
          dsimp only [g₃, cl₃]; rw [min_eq_right hlt.le, max_eq_right hgt.le]
          exact dahlStorage_deriv_mul_duhemSlope_le hρ hFc (γ s).2.2 (γ s).1 (cl₂ (γ s).2.1)
        set v : ℝ := (γ s).2.1; set σ : ℝ := (γ s).2.2
        have hσ : |σ| ≤ Fc := (abs_lt.mpr ⟨hgt, hlt⟩).le
        have hFR : Fc / d ≤ R := by dsimp only [R]; linarith [Real.sqrt_nonneg ((2 / m) * V0)]
        rcases le_or_gt |v| R with hv | hv
        · obtain ⟨hv1, hv2⟩ := abs_le.mp hv
          have hcl₂_v : cl₂ v = v := by dsimp only [cl₂]; rw [min_eq_right hv2, max_eq_right hv1]
          rw [hcl₂_v] at hd_st; nlinarith [sq_nonneg v]
        · have hdiff : |cl₂ v - v| ≤ |v| := by
            rcases lt_abs.mp hv with hv_gt | hv_lt
            · dsimp only [cl₂]; rw [min_eq_left hv_gt.le, max_eq_right (by linarith),
                abs_of_nonpos (by linarith), abs_of_pos (hR_pos.trans hv_gt)]; linarith
            · have hv_lt' : v < -R := by linarith
              dsimp only [cl₂]; rw [min_eq_right (by linarith), max_eq_left hv_lt'.le,
                abs_of_nonneg (by linarith), abs_of_neg (by linarith)]; linarith
          have hprod : σ * (cl₂ v - v) ≤ Fc * |v| := (le_abs_self _).trans
            ((abs_mul _ _).le.trans (mul_le_mul hσ hdiff (abs_nonneg _) hFc.le))
          have hdv : Fc ≤ d * |v| := (div_le_iff₀' hd).mp (hFR.trans hv.le)
          rw [← sq_abs v]; nlinarith [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr hdv)]
  have hc1 : ContDiff ℝ 1 (fun s ↦ (γ s).1) := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hd1 s).differentiableAt, by
      rw [show deriv (fun s ↦ (γ s).1) = fun s ↦ (γ s).2.1 from funext fun s ↦ (hd1 s).deriv]
      exact (continuous_fst.comp continuous_snd).comp hγ_c⟩
  have hc2 : ContDiff ℝ 1 (fun s ↦ (γ s).2.1) := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hd2 s).differentiableAt, by
      rw [show deriv (fun s ↦ (γ s).2.1) =
        fun s ↦ -(k / m) * (γ s).1 - (d / m) * (γ s).2.1 - (γ s).2.2 / m from
        funext fun s ↦ (hd2 s).deriv]; fun_prop⟩
  have hc3 : ContDiff ℝ 1 (fun s ↦ (γ s).2.2) := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hd3 s).differentiableAt, by
      rw [show deriv (fun s ↦ (γ s).2.2) = g₃ from funext fun s ↦ (hd3 s).deriv]; exact hg₃_c⟩
  refine ⟨γ, (isDahlMechanicalSolution_iff _ _ _ _ _ _ _).mpr
    ⟨(isC1OnNonneg_iff _).mpr hc1.contDiffOn, (isC1OnNonneg_iff _).mpr hc2.contDiffOn,
      (isC1OnNonneg_iff _).mpr hc3.contDiffOn, hγ0, fun t ht ↦ ?_⟩⟩
  have hVt : V t ≤ V0 := by
    simpa only [V, V0, hγ0] using hV_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  obtain ⟨h3_gt, h3_lt⟩ := hx3_Ioo t ht
  have hst_nn : 0 ≤ dahlStorage ρ Fc ((γ t).2.2, (γ t).1) :=
    dahlStorage_nonneg hρ (mem_dahlDomain_iff.mpr ⟨h3_gt, h3_lt⟩)
  have hm_sq : (1 / 2) * m * (γ t).2.1 ^ 2 ≤ V0 := by
    dsimp only [V] at hVt; linarith [show 0 ≤ (1 / 2) * k * (γ t).1 ^ 2 by positivity]
  have hv_sq : (γ t).2.1 ^ 2 ≤ (2 / m) * V0 := by
    have hmul := mul_le_mul_of_nonneg_left hm_sq (div_pos zero_lt_two hm).le
    rwa [show (2 / m) * ((1 / 2) * m * (γ t).2.1 ^ 2) = (γ t).2.1 ^ 2 by
      field_simp [hm.ne']] at hmul
  have hv_lt : |(γ t).2.1| < R := by
    have hsq_lt : (γ t).2.1 ^ 2 < R ^ 2 := by
      dsimp only [R]
      nlinarith [Real.sq_sqrt (show 0 ≤ (2 / m) * V0 by positivity),
        Real.sqrt_nonneg ((2 / m) * V0), show 0 ≤ Fc / d by positivity]
    nlinarith [sq_abs ((γ t).2.1), abs_nonneg ((γ t).2.1)]
  obtain ⟨hv_gt, hv_lt'⟩ := abs_lt.mp hv_lt
  refine ⟨((hd1 t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht),
    ((hd2 t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht), ?_⟩
  rw [((hd3 t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  dsimp only [g₃, cl₂, cl₃]
  rw [min_eq_right h3_lt.le, max_eq_right h3_gt.le, min_eq_right hv_lt'.le, max_eq_right hv_gt.le]

/-- **Global existence of `C¹([0, ∞))` solutions on `[0, ∞)`** for the unforced second-order
mechanical system with `r = 1` Dahl hysteretic friction when `0 < m`, `0 < d`, `0 < k`, `0 < ρ`,
`0 < Fc`, and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem exists_isDahlMechanicalSolution {m d k ρ Fc : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k)
    (hρ : 0 < ρ) (hFc : 0 < Fc) {x₀ : ℝ × ℝ × ℝ}
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    ∃ x : ℝ → ℝ × ℝ × ℝ, IsDahlMechanicalSolution m d k ρ Fc x₀ x :=
  exists_isDahlMechanicalSolution_of_nonneg hm hd hk.le hρ hFc hx₀_gt hx₀_lt

end WellPosedness

/-! ### Section 3: Mechanical Lyapunov function and dissipation inequalities -/

section Lyapunov

/-- Mechanical energy-plus-hysteresis Lyapunov function
`V(x₁, x₂, x₃) = (1 / 2) k x₁² + (1 / 2) m x₂² + H_↻(x₃, x₁)` for the second-order mechanical
system with `r = 1` Dahl friction. -/
noncomputable def dahlMechanicalLyapunov (k m ρ Fc : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2) * k * x.1 ^ 2 + (1 / 2) * m * x.2.1 ^ 2 +
    clockwiseStorage (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) (dahlIntersecting ρ Fc)
      (x.2.2, x.1)

theorem dahlMechanicalLyapunov_def (k m ρ Fc : ℝ) (x : ℝ × ℝ × ℝ) :
    dahlMechanicalLyapunov k m ρ Fc x =
      (1 / 2) * k * x.1 ^ 2 + (1 / 2) * m * x.2.1 ^ 2 +
        clockwiseStorage (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) (dahlIntersecting ρ Fc)
          (x.2.2, x.1) := rfl

@[simp, grind =]
theorem dahlMechanicalLyapunov_apply (k m ρ Fc x₁ x₂ x₃ : ℝ) :
    dahlMechanicalLyapunov k m ρ Fc (x₁, x₂, x₃) =
      (1 / 2) * k * x₁ ^ 2 + (1 / 2) * m * x₂ ^ 2 +
        clockwiseStorage (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) (dahlIntersecting ρ Fc)
          (x₃, x₁) := rfl

/-- Identification of `dahlMechanicalLyapunov` with `(1 / 2) k x₁² + (1 / 2) m x₂² + dahlStorage`
whenever `0 < ρ` and `-Fc < x₃ < Fc`. -/
theorem dahlMechanicalLyapunov_eq_dahlStorage {k m ρ Fc : ℝ} (hρ : 0 < ρ) {x : ℝ × ℝ × ℝ}
    (hx_gt : -Fc < x.2.2) (hx_lt : x.2.2 < Fc) :
    dahlMechanicalLyapunov k m ρ Fc x =
      (1 / 2) * k * x.1 ^ 2 + (1 / 2) * m * x.2.1 ^ 2 + dahlStorage ρ Fc (x.2.2, x.1) := by
  have hFc : 0 < Fc := by linarith
  rw [dahlMechanicalLyapunov_def,
    clockwiseStorage_dahl_eq hρ hFc (mem_dahlDomain_iff.mpr ⟨hx_gt, hx_lt⟩)]

/-- Mechanical energy lower bound `(1 / 2) k x₁² + (1 / 2) m x₂² ≤ dahlMechanicalLyapunov` when
`0 < ρ` and `-Fc < x₃ < Fc`. -/
theorem le_dahlMechanicalLyapunov {k m ρ Fc : ℝ} (hρ : 0 < ρ) {x : ℝ × ℝ × ℝ}
    (hx_gt : -Fc < x.2.2) (hx_lt : x.2.2 < Fc) :
    (1 / 2) * k * x.1 ^ 2 + (1 / 2) * m * x.2.1 ^ 2 ≤ dahlMechanicalLyapunov k m ρ Fc x := by
  rw [dahlMechanicalLyapunov_eq_dahlStorage hρ hx_gt hx_lt]
  linarith [dahlStorage_nonneg hρ (p := (x.2.2, x.1)) (mem_dahlDomain_iff.mpr ⟨hx_gt, hx_lt⟩)]

/-- Nonnegativity of `dahlMechanicalLyapunov` for `0 ≤ k`, `0 ≤ m`, `0 < ρ`, and `-Fc < x₃ < Fc`. -/
theorem dahlMechanicalLyapunov_nonneg {k m ρ Fc : ℝ} (hk : 0 ≤ k) (hm : 0 ≤ m) (hρ : 0 < ρ)
    {x : ℝ × ℝ × ℝ} (hx_gt : -Fc < x.2.2) (hx_lt : x.2.2 < Fc) :
    0 ≤ dahlMechanicalLyapunov k m ρ Fc x :=
  le_trans (by positivity) (le_dahlMechanicalLyapunov hρ hx_gt hx_lt)

/-- Radial unboundedness of `dahlMechanicalLyapunov` in `(x₁, x₂)` uniformly over `x₃ ∈ (-Fc, Fc)`
when `0 < k`, `0 < m`, and `0 < ρ`. -/
theorem exists_le_dahlMechanicalLyapunov_of_norm_le {k m ρ Fc : ℝ} (hk : 0 < k) (hm : 0 < m)
    (hρ : 0 < ρ) (M : ℝ) :
    ∃ R > 0, ∀ x : ℝ × ℝ × ℝ, -Fc < x.2.2 → x.2.2 < Fc → R ≤ ‖(x.1, x.2.1)‖ →
      M ≤ dahlMechanicalLyapunov k m ρ Fc x := by
  let c : ℝ := (1 / 2) * min k m
  have hc_pos : 0 < c := mul_pos (by norm_num) (lt_min hk hm)
  let R : ℝ := Real.sqrt (max M 0 / c) + 1
  refine ⟨R, by positivity, fun x hx_gt hx_lt hR ↦ ?_⟩
  have hnorm_sq : ‖(x.1, x.2.1)‖ ^ 2 ≤ x.1 ^ 2 + x.2.1 ^ 2 := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (le_total |x.1| |x.2.1|).elim
      (fun hle ↦ by rw [max_eq_right hle, sq_abs]; linarith [sq_nonneg x.1])
      (fun hle ↦ by rw [max_eq_left hle, sq_abs]; linarith [sq_nonneg x.2.1])
  have hR_sq : max M 0 / c ≤ R ^ 2 := by
    dsimp only [R]; nlinarith [Real.sq_sqrt (div_nonneg (le_max_right M 0) hc_pos.le),
      Real.sqrt_nonneg (max M 0 / c)]
  have hM_le : M ≤ c * R ^ 2 := (le_max_left M 0).trans
    ((by field_simp [hc_pos.ne'] : max M 0 = c * (max M 0 / c)).le.trans
      (mul_le_mul_of_nonneg_left hR_sq hc_pos.le))
  calc M ≤ c * R ^ 2 := hM_le
    _ ≤ c * ‖(x.1, x.2.1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hR 2) hc_pos.le
    _ ≤ c * (x.1 ^ 2 + x.2.1 ^ 2) := mul_le_mul_of_nonneg_left hnorm_sq hc_pos.le
    _ ≤ (1 / 2) * k * x.1 ^ 2 + (1 / 2) * m * x.2.1 ^ 2 := by
      dsimp only [c]; nlinarith [min_le_left k m, min_le_right k m, sq_nonneg x.1, sq_nonneg x.2.1]
    _ ≤ dahlMechanicalLyapunov k m ρ Fc x := le_dahlMechanicalLyapunov hρ hx_gt hx_lt

private lemma hasDerivWithinAt_dahlMechanicalLyapunov_Ici {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ dahlMechanicalLyapunov k m ρ Fc (x s))
      (-d * (x t).2.1 ^ 2 - (x t).2.1 * (x t).2.2 +
        (Fc / ρ) * ((x t).2.2 / (Fc + |(x t).2.2|)) *
          duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1)
      (Set.Ici 0) t := by
  have heq : EqOn (fun s ↦ dahlMechanicalLyapunov k m ρ Fc (x s))
      (fun s ↦ (1 / 2) * k * (x s).1 ^ 2 + (1 / 2) * m * (x s).2.1 ^ 2 +
        dahlStorage ρ Fc ((x s).2.2, (x s).1)) (Set.Ici 0) := fun s hs ↦
    let ⟨h1, h2⟩ := hx.x3_mem_Ioo hρ hFc hx₀_gt hx₀_lt hs
    dahlMechanicalLyapunov_eq_dahlStorage hρ h1 h2
  have hd1 : HasDerivWithinAt (fun s ↦ (x s).1) ((x t).2.1) (Set.Ici 0) t :=
    hx.derivWithin_x1 ht ▸ (hx.isC1OnNonneg_x1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun s ↦ (x s).2.1)
      (-(k / m) * (x t).1 - (d / m) * (x t).2.1 - (x t).2.2 / m) (Set.Ici 0) t :=
    hx.derivWithin_x2 ht ▸ (hx.isC1OnNonneg_x2.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hd3 : HasDerivWithinAt (fun s ↦ (x s).2.2)
      (duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1) (Set.Ici 0) t :=
    hx.derivWithin_x3 ht ▸ (hx.isC1OnNonneg_x3.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  obtain ⟨ht_gt, ht_lt⟩ := hx.x3_mem_Ioo hρ hFc hx₀_gt hx₀_lt ht
  have hfderiv := hasFDerivAt_dahlStorage (ρ := ρ) (Fc := Fc)
    (p := ((x t).2.2, (x t).1)) (mem_dahlDomain_iff.mpr ⟨ht_gt, ht_lt⟩)
  have hd_st : HasDerivWithinAt (fun s ↦ dahlStorage ρ Fc ((x s).2.2, (x s).1))
      ((Fc / ρ) * ((x t).2.2 / (Fc + |(x t).2.2|)) *
        duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1) (Set.Ici 0) t := by
    refine ((hfderiv.comp_hasFDerivWithinAt t
      (hd3.hasFDerivWithinAt.prodMk hd1.hasFDerivWithinAt)).hasDerivWithinAt).congr_deriv ?_
    simp [smul_eq_mul, mul_assoc]
  exact (((((hd1.pow 2).const_mul ((1 / 2) * k)).add
    ((hd2.pow 2).const_mul ((1 / 2) * m))).congr_deriv
      (by field_simp [hm.ne']; ring)).add hd_st).congr heq (heq ht)

/-- `C¹([0, ∞))` smoothness of `t ↦ dahlMechanicalLyapunov k m ρ Fc (x t)` along any
`IsDahlMechanicalSolution` with `0 < ρ`, `0 < Fc`, and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem IsDahlMechanicalSolution.isC1OnNonneg_dahlMechanicalLyapunov {m d k ρ Fc : ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hρ : 0 < ρ) (hFc : 0 < Fc) (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    IsC1OnNonneg (fun t ↦ dahlMechanicalLyapunov k m ρ Fc (x t)) := by
  rw [isC1OnNonneg_iff]
  have hc1 := (isC1OnNonneg_iff _).mp hx.isC1OnNonneg_x1
  have hc2 := (isC1OnNonneg_iff _).mp hx.isC1OnNonneg_x2
  have hc3 := (isC1OnNonneg_iff _).mp hx.isC1OnNonneg_x3
  exact (((contDiffOn_const.mul (hc1.pow 2)).add (contDiffOn_const.mul (hc2.pow 2))).add
    ((contDiff_dahlStorage hFc).comp_contDiffOn (hc3.prodMk hc1))).congr fun s hs ↦
      let ⟨h1, h2⟩ := hx.x3_mem_Ioo hρ hFc hx₀_gt hx₀_lt hs
      dahlMechanicalLyapunov_eq_dahlStorage hρ h1 h2

/-- Pointwise Lyapunov dissipation inequality
`derivWithin (V ∘ x) (Set.Ici 0) t ≤ -d * (x t).2.1 ^ 2` along any `IsDahlMechanicalSolution`
with `0 < m`, `0 < ρ`, `0 < Fc`, and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem IsDahlMechanicalSolution.derivWithin_dahlMechanicalLyapunov_le {m d k ρ Fc : ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s ↦ dahlMechanicalLyapunov k m ρ Fc (x s)) (Set.Ici 0) t ≤
      -d * (x t).2.1 ^ 2 := by
  rw [(hasDerivWithinAt_dahlMechanicalLyapunov_Ici hm hρ hFc hx hx₀_gt hx₀_lt ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht)]
  linarith [dahlStorage_deriv_mul_duhemSlope_le hρ hFc (x t).2.2 (x t).1 (x t).2.1]

/-- Integral Lyapunov dissipation inequality
`V(x T) + d * ∫ t in 0..T, (x t).2.1 ^ 2 ≤ V(x₀)` along any `IsDahlMechanicalSolution` with
`0 < m`, `0 < ρ`, `0 < Fc`, and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem IsDahlMechanicalSolution.dahlMechanicalLyapunov_add_integral_le {m d k ρ Fc : ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) {T : ℝ} (hT : 0 ≤ T) :
    dahlMechanicalLyapunov k m ρ Fc (x T) + d * ∫ t in (0 : ℝ)..T, (x t).2.1 ^ 2 ≤
      dahlMechanicalLyapunov k m ρ Fc x₀ := by
  have hV_c1 := hx.isC1OnNonneg_dahlMechanicalLyapunov hρ hFc hx₀_gt hx₀_lt
  have hs_c : ContinuousOn (fun t ↦ -d * (x t).2.1 ^ 2) (Set.Ici 0) :=
    continuousOn_const.mul (hx.isC1OnNonneg_x2.continuousOn.pow 2)
  have hle := sub_le_integral_of_continuousOn_hasDerivWithinAt_Ici_le hV_c1.continuousOn hs_c
    (fun t ht ↦ ⟨_, hV_c1.hasDerivWithinAt_Ici ht,
      hx.derivWithin_dahlMechanicalLyapunov_le hm hρ hFc hx₀_gt hx₀_lt ht⟩) T hT
  rw [hx.initial, intervalIntegral.integral_const_mul] at hle
  linarith

end Lyapunov

/-! ### Section 4: State boundedness, largest invariant set, and asymptotic convergence -/

section AsymptoticStability

/-- Boundedness of the mechanical `(x₁, x₂)` state trajectory on `[0, ∞)` along any
`IsDahlMechanicalSolution` with `0 < m`, `0 < d`, `0 < k`, `0 < ρ`, `0 < Fc`, and
`x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem isBounded_x1_x2_of_isDahlMechanicalSolution {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    Bornology.IsBounded ((fun t ↦ ((x t).1, (x t).2.1)) '' Set.Ici 0) := by
  obtain ⟨R, _, hR⟩ := exists_le_dahlMechanicalLyapunov_of_norm_le hk hm hρ
    (dahlMechanicalLyapunov k m ρ Fc x₀ + 1)
  rw [isBounded_iff_forall_norm_le]; refine ⟨R, ?_⟩
  rintro _ ⟨t, ht, rfl⟩; by_contra hgt
  obtain ⟨ht_gt, ht_lt⟩ := hx.x3_mem_Ioo hρ hFc hx₀_gt hx₀_lt ht
  linarith [hR (x t) ht_gt ht_lt (le_of_not_ge hgt),
    hx.dahlMechanicalLyapunov_add_integral_le hm hρ hFc hx₀_gt hx₀_lt ht,
    show 0 ≤ d * ∫ s in (0 : ℝ)..t, (x s).2.1 ^ 2 from
      mul_nonneg hd.le (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)]

/-- Boundedness of the full `(x₁, x₂, x₃)` state trajectory on `[0, ∞)` along any
`IsDahlMechanicalSolution` with `0 < m`, `0 < d`, `0 < k`, `0 < ρ`, `0 < Fc`, and
`x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem isBounded_of_isDahlMechanicalSolution {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    Bornology.IsBounded (x '' Set.Ici 0) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_x1_x2_of_isDahlMechanicalSolution hm hd hk hρ hFc hx hx₀_gt hx₀_lt)
  rw [isBounded_iff_forall_norm_le]; refine ⟨max R Fc, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h12 : max ‖(x t).1‖ ‖(x t).2.1‖ ≤ R := hR _ ⟨t, ht, rfl⟩
  obtain ⟨ht_gt, ht_lt⟩ := hx.x3_mem_Ioo hρ hFc hx₀_gt hx₀_lt ht
  change max ‖(x t).1‖ (max ‖(x t).2.1‖ ‖(x t).2.2‖) ≤ max R Fc
  exact max_le (((le_max_left _ _).trans h12).trans (le_max_left R Fc))
    (max_le (((le_max_right _ _).trans h12).trans (le_max_left R Fc))
      ((Real.norm_eq_abs _ ▸ (abs_lt.mpr ⟨ht_gt, ht_lt⟩).le).trans (le_max_right R Fc)))

/-- Equilibrium invariant set `{(x₁, x₂, x₃) | k x₁ = -x₃ ∧ x₂ = 0}` of the unforced second-order
mechanical system with Dahl friction. -/
def dahlMechanicalInvariantSet (k : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | k * p.1 = -p.2.2 ∧ p.2.1 = 0}

theorem dahlMechanicalInvariantSet_def (k : ℝ) :
    dahlMechanicalInvariantSet k = {p | k * p.1 = -p.2.2 ∧ p.2.1 = 0} := rfl

@[simp, grind =]
theorem mem_dahlMechanicalInvariantSet_iff {k : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ dahlMechanicalInvariantSet k ↔ k * p.1 = -p.2.2 ∧ p.2.1 = 0 := Iff.rfl

/-- Characterization of `dahlMechanicalInvariantSet k` as the set of initial states admitting a
zero-velocity solution `(x t).2.1 = 0` on `[0, ∞)` (`0 < m`). -/
theorem mem_dahlMechanicalInvariantSet_iff_exists_zero_velocity_solution
    {m d k ρ Fc : ℝ} (hm : 0 < m) (x₀ : ℝ × ℝ × ℝ) :
    (∃ x, IsDahlMechanicalSolution m d k ρ Fc x₀ x ∧ ∀ t ≥ 0, (x t).2.1 = 0) ↔
      x₀ ∈ dahlMechanicalInvariantSet k := by
  rw [mem_dahlMechanicalInvariantSet_iff]
  constructor
  · rintro ⟨x, hx, hv0⟩
    have hx0_2 : x₀.2.1 = 0 := hx.initial ▸ hv0 0 le_rfl
    have heq0 : EqOn (fun s ↦ (x s).2.1) (fun _ ↦ (0 : ℝ)) (Set.Ici 0) := hv0
    have hd0 : derivWithin (fun s ↦ (x s).2.1) (Set.Ici 0) 0 = 0 := by
      rw [derivWithin_congr heq0 (hv0 0 le_rfl)]
      exact (hasDerivWithinAt_const 0 (Set.Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
    have hd_eq := hx.derivWithin_x2 le_rfl
    rw [hd0, hx.initial, hx0_2] at hd_eq
    have hm_mul : m * 0 = m * (-(k / m) * x₀.1 - d / m * 0 - x₀.2.2 / m) := congrArg (m * ·) hd_eq
    field_simp [hm.ne'] at hm_mul; exact ⟨by linarith, hx0_2⟩
  · rintro ⟨hkx, hv0⟩
    refine ⟨fun _ ↦ x₀, (isDahlMechanicalSolution_iff _ _ _ _ _ _ _).mpr
      ⟨(isC1OnNonneg_iff _).mpr contDiffOn_const, (isC1OnNonneg_iff _).mpr contDiffOn_const,
        (isC1OnNonneg_iff _).mpr contDiffOn_const, rfl, fun t ht ↦ ?_⟩, fun _ _ ↦ hv0⟩
    have hdc (c : ℝ) : derivWithin (fun _ : ℝ ↦ c) (Set.Ici 0) t = 0 :=
      (hasDerivWithinAt_const t (Set.Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hdc, hdc, hdc, hv0, duhemSlope_zero]
    exact ⟨rfl, by field_simp [hm.ne']; linarith, rfl⟩

private lemma tendsto_zero_of_nonneg_lipschitzOn_integral_le {f : ℝ → ℝ} {L B : ℝ}
    (hf_nn : ∀ t ≥ 0, 0 ≤ f t) (hL : 0 < L)
    (hf_lip : ∀ s ≥ 0, ∀ t ≥ 0, |f t - f s| ≤ L * |t - s|)
    (hf_int : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, f t ≤ B) :
    Tendsto f atTop (𝓝 0) := by
  have hf_cont : ContinuousOn f (Set.Ici 0) := Metric.continuousOn_iff.mpr fun s hs ε hε ↦
    ⟨ε / L, div_pos hε hL, fun t ht hdist ↦ by
      rw [Real.dist_eq] at hdist ⊢
      exact (hf_lip s hs t ht).trans_lt ((mul_lt_mul_of_pos_left hdist hL).trans_eq
        (by field_simp [hL.ne']))⟩
  have hf_ii : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable f volume a b := fun a b ha hb ↦
    (hf_cont.mono (by
      rw [← Icc_min_max]; exact fun _ hx ↦ (le_min ha hb).trans hx.1)).intervalIntegrable
  let I : ℝ → ℝ := fun T ↦ ∫ t in (0 : ℝ)..T, f t
  have h_ne : (I '' Set.Ici 0).Nonempty := ⟨I 0, 0, le_rfl, rfl⟩
  have h_bdd : BddAbove (I '' Set.Ici 0) := ⟨B, by rintro _ ⟨T, hT, rfl⟩; exact hf_int T hT⟩
  set S : ℝ := sSup (I '' Set.Ici 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (2 * L)
  have hδ_pos : 0 < δ := by positivity
  have hεδ_pos : 0 < ε * δ / 2 := by positivity
  obtain ⟨_, ⟨N, hN, rfl⟩, hIN⟩ := exists_lt_of_lt_csSup h_ne (by linarith : S - ε * δ / 2 < S)
  refine ⟨N, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hN.trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nn t ht0)]
  by_contra hge
  have hlow_on : ∀ s ∈ Icc t (t + δ), ε / 2 ≤ f s := fun s hs ↦ by
    have hlip := hf_lip t ht0 s (ht0.trans hs.1)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hlip
    have hLδ : L * (s - t) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith [hs.2] : s - t ≤ δ) hL.le).trans_eq
        (by dsimp only [δ]; field_simp [hL.ne'])
    linarith [(abs_le.mp hlip).1, le_of_not_gt hge]
  have hint_δ : ε * δ / 2 ≤ ∫ s in t..(t + δ), f s := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : t ≤ t + δ)
      intervalIntegrable_const (hf_ii t (t + δ) ht0 (by positivity)) hlow_on
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  have hint_Nt : 0 ≤ ∫ s in N..t, f s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ hf_nn s (hN.trans hs.1)
  have hsplit : I N + (∫ s in N..t, f s) + (∫ s in t..(t + δ), f s) = I (t + δ) := by
    dsimp only [I]
    rw [intervalIntegral.integral_add_adjacent_intervals (hf_ii 0 N le_rfl hN) (hf_ii N t hN ht0),
      intervalIntegral.integral_add_adjacent_intervals (hf_ii 0 t le_rfl ht0)
        (hf_ii t (t + δ) ht0 (by positivity))]
  linarith [le_csSup h_bdd ⟨t + δ, show 0 ≤ t + δ by positivity, rfl⟩]

private lemma tendsto_x2_zero_of_isDahlMechanicalSolution_of_nonneg {m d k ρ Fc : ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 ≤ k)
    (hρ : 0 < ρ) (hFc : 0 < Fc) (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    Tendsto (fun t ↦ (x t).2.1) atTop (𝓝 0) := by
  let V0 : ℝ := dahlMechanicalLyapunov k m ρ Fc x₀
  have hV0_nn : 0 ≤ V0 := dahlMechanicalLyapunov_nonneg hk hm.le hρ hx₀_gt hx₀_lt
  let B1 : ℝ := Real.sqrt (2 * k * V0); let B2 : ℝ := Real.sqrt ((2 / m) * V0)
  have h_bds : ∀ t ≥ 0, |k * (x t).1| ≤ B1 ∧ |(x t).2.1| ≤ B2 ∧ |(x t).2.2| ≤ Fc := fun t ht ↦ by
    obtain ⟨ht_gt, ht_lt⟩ := hx.x3_mem_Ioo hρ hFc hx₀_gt hx₀_lt ht
    have hdiss := hx.dahlMechanicalLyapunov_add_integral_le hm hρ hFc hx₀_gt hx₀_lt ht
    have hint_nn : 0 ≤ d * ∫ s in (0 : ℝ)..t, (x s).2.1 ^ 2 :=
      mul_nonneg hd.le (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)
    have hlow := le_dahlMechanicalLyapunov (k := k) (m := m) hρ (x := x t) ht_gt ht_lt
    have hk_sq : (k * (x t).1) ^ 2 ≤ B1 ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (by nlinarith : (1 / 2) * k * (x t).1 ^ 2 ≤ V0)
        (by positivity : 0 ≤ 2 * k)
      dsimp only [B1]; rw [Real.sq_sqrt (by positivity)]; linarith
    have hm_sq : (x t).2.1 ^ 2 ≤ B2 ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left (by nlinarith : (1 / 2) * m * (x t).2.1 ^ 2 ≤ V0)
        (div_pos zero_lt_two hm).le
      rw [show (2 / m) * ((1 / 2) * m * (x t).2.1 ^ 2) = (x t).2.1 ^ 2 by field_simp [hm.ne']] at h2
      dsimp only [B2]; rwa [Real.sq_sqrt (by positivity)]
    exact ⟨by nlinarith [sq_abs (k * (x t).1), abs_nonneg (k * (x t).1), show 0 ≤ B1 by positivity],
      by nlinarith [sq_abs ((x t).2.1), abs_nonneg ((x t).2.1), show 0 ≤ B2 by positivity],
      (abs_lt.mpr ⟨ht_gt, ht_lt⟩).le⟩
  let L : ℝ := 2 * B2 * ((B1 + d * B2 + Fc) / m) + 1
  have hL_pos : 0 < L := by positivity
  have hsq_lip : ∀ s ≥ 0, ∀ t ≥ 0, |(x t).2.1 ^ 2 - (x s).2.1 ^ 2| ≤ L * |t - s| := by
    intro s hs t ht
    have hd_le : ∀ r ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ (x u).2.1 ^ 2)
          (2 * (x r).2.1 * (-(k / m) * (x r).1 - (d / m) * (x r).2.1 - (x r).2.2 / m))
          (Set.Ici 0) r ∧
        ‖2 * (x r).2.1 * (-(k / m) * (x r).1 - (d / m) * (x r).2.1 - (x r).2.2 / m)‖ ≤ L := by
      intro r hr
      have hdr : HasDerivWithinAt (fun u ↦ (x u).2.1)
          (-(k / m) * (x r).1 - (d / m) * (x r).2.1 - (x r).2.2 / m) (Set.Ici 0) r :=
        hx.derivWithin_x2 hr ▸
          (hx.isC1OnNonneg_x2.differentiableOn one_ne_zero r hr).hasDerivWithinAt
      refine ⟨(hdr.pow 2).congr_deriv (by ring), ?_⟩
      obtain ⟨hb1, hb2, hb3⟩ := h_bds r hr
      rw [Real.norm_eq_abs, show -(k / m) * (x r).1 - (d / m) * (x r).2.1 - (x r).2.2 / m =
        (-(k * (x r).1) - d * (x r).2.1 - (x r).2.2) / m by ring,
        abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_div, abs_of_pos hm]
      have ha : |-(k * (x r).1) - d * (x r).2.1| ≤ B1 + d * B2 := by
        refine (abs_sub _ _).trans ?_; rw [abs_neg, abs_mul d, abs_of_pos hd]
        linarith [mul_le_mul_of_nonneg_left hb2 hd.le]
      have hdiv := div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ha hb3)) hm.le
      have hprod := mul_le_mul (show 2 * |(x r).2.1| ≤ 2 * B2 by linarith) hdiv
        (by positivity) (by positivity)
      dsimp only [L]; linarith
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ (hd_le r hr).1) (fun r hr ↦ (hd_le r hr).2) (convex_Ici 0) hs ht
  have hsq_int : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, (x t).2.1 ^ 2 ≤ V0 / d := fun T hT ↦ by
    obtain ⟨hT_gt, hT_lt⟩ := hx.x3_mem_Ioo hρ hFc hx₀_gt hx₀_lt hT
    rw [le_div_iff₀' hd]
    linarith [hx.dahlMechanicalLyapunov_add_integral_le hm hρ hFc hx₀_gt hx₀_lt hT,
      dahlMechanicalLyapunov_nonneg hk hm.le hρ (x := x T) hT_gt hT_lt]
  have hsq_tend := tendsto_zero_of_nonneg_lipschitzOn_integral_le
    (fun _ _ ↦ sq_nonneg _) hL_pos hsq_lip hsq_int
  have habs_tend : Tendsto (fun t ↦ |(x t).2.1|) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at hc; exact hc.congr fun t ↦ Real.sqrt_sq_eq_abs ((x t).2.1)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (habs_tend.congr fun _ ↦ (Real.norm_eq_abs _).symm)

/-- Asymptotic convergence of the velocity `(x t).2.1` to `0` as `t → ∞` along any
`IsDahlMechanicalSolution` with `0 < m`, `0 < d`, `0 < k`, `0 < ρ`, `0 < Fc`, and
`x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem tendsto_x2_zero_of_isDahlMechanicalSolution {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    Tendsto (fun t ↦ (x t).2.1) atTop (𝓝 0) :=
  tendsto_x2_zero_of_isDahlMechanicalSolution_of_nonneg hm hd hk.le hρ hFc hx hx₀_gt hx₀_lt

/-- Asymptotic convergence of the net restoring-plus-friction force `k x₁(t) + x₃(t)` to `0` as
`t → ∞` along any `IsDahlMechanicalSolution` with `0 < m`, `0 < d`, `0 < k`, `0 < ρ`, `0 < Fc`,
and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem tendsto_restoring_plus_friction_zero_of_isDahlMechanicalSolution {m d k ρ Fc : ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k) (hρ : 0 < ρ)
    (hFc : 0 < Fc) (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    Tendsto (fun t ↦ k * (x t).1 + (x t).2.2) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ k * (x t).1 + (x t).2.2
  have hg_c1 : IsC1OnNonneg g := (isC1OnNonneg_iff _).mpr
    ((contDiffOn_const.mul ((isC1OnNonneg_iff _).mp hx.isC1OnNonneg_x1)).add
      ((isC1OnNonneg_iff _).mp hx.isC1OnNonneg_x3))
  have hx2_tend := tendsto_x2_zero_of_isDahlMechanicalSolution hm hd hk hρ hFc hx hx₀_gt hx₀_lt
  rw [Metric.tendsto_atTop] at hx2_tend ⊢
  intro ε hε
  let C : ℝ := (k + 2 * ρ) + 2 * m + d
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  obtain ⟨N₀, hN₀⟩ := hx2_tend δ (by positivity)
  refine ⟨max N₀ 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right N₀ 0).trans ht
  have htN₀ : N₀ ≤ t := (le_max_left N₀ 0).trans ht
  have hv_bd : ∀ s ≥ t, |(x s).2.1| ≤ δ := fun s hs ↦ by
    simpa only [Real.dist_eq, sub_zero] using (hN₀ s (htN₀.trans hs)).le
  have hg_diff : ∀ s ∈ Icc t (t + 1), |g s - g t| ≤ (k + 2 * ρ) * δ := by
    intro s hs
    have hd_g : ∀ r ∈ Icc t (t + 1),
        HasDerivWithinAt g
          (k * (x r).2.1 + duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x r).2.2 (x r).1 (x r).2.1)
          (Set.Ici 0) r ∧
        ‖k * (x r).2.1 + duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1)
          (x r).2.2 (x r).1 (x r).2.1‖ ≤ (k + 2 * ρ) * δ := by
      intro r hr
      have hr0 : 0 ≤ r := ht0.trans hr.1
      have hd1 : HasDerivWithinAt (fun u ↦ (x u).1) ((x r).2.1) (Set.Ici 0) r :=
        hx.derivWithin_x1 hr0 ▸
          (hx.isC1OnNonneg_x1.differentiableOn one_ne_zero r hr0).hasDerivWithinAt
      have hd3 : HasDerivWithinAt (fun u ↦ (x u).2.2)
          (duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x r).2.2 (x r).1 (x r).2.1)
          (Set.Ici 0) r :=
        hx.derivWithin_x3 hr0 ▸
          (hx.isC1OnNonneg_x3.differentiableOn one_ne_zero r hr0).hasDerivWithinAt
      refine ⟨(hd1.const_mul k).add hd3, ?_⟩
      obtain ⟨hr_gt, hr_lt⟩ := hx.x3_mem_Ioo hρ hFc hx₀_gt hx₀_lt hr0
      rw [Real.norm_eq_abs, duhemSlope_dahl_one_eq]
      have hduh : |(ρ * (x r).2.1 - (ρ / Fc) * (x r).2.2 * |(x r).2.1|)| ≤ 2 * ρ * |(x r).2.1| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hρ, abs_mul, abs_mul, abs_div, abs_of_pos hρ, abs_of_pos hFc,
          abs_abs]
        have h3_le : (ρ / Fc) * |(x r).2.2| * |(x r).2.1| ≤ ρ * |(x r).2.1| :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_lt.mpr ⟨hr_gt, hr_lt⟩).le
            (div_nonneg hρ.le hFc.le)) (abs_nonneg _)).trans_eq (by field_simp [hFc.ne'])
        linarith
      have hkx2 : |k * (x r).2.1| = k * |(x r).2.1| := by rw [abs_mul, abs_of_pos hk]
      exact ((abs_add_le _ _).trans (by linarith)).trans
        (mul_le_mul_of_nonneg_left (hv_bd r hr.1) (by positivity))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc t (t + 1))
      (fun r hr ↦ (hd_g r hr).1.mono (fun u hu ↦ ht0.trans hu.1)) (fun r hr ↦ (hd_g r hr).2)
      (convex_Icc t (t + 1)) (left_mem_Icc.mpr (by linarith)) hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)] at hmvt
    exact hmvt.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (by linarith [hs.2] : s - t ≤ 1) (by positivity))
  have hx2_ftc : (x (t + 1)).2.1 - (x t).2.1 =
      ∫ s in t..(t + 1), (-g s / m - (d / m) * (x s).2.1) := by
    rw [← hx.isC1OnNonneg_x2.isACOnNonneg.integral_deriv_eq_sub ht0 (by linarith : 0 ≤ t + 1)]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le (by linarith : t ≤ t + 1)] at hs
      rw [← hx.isC1OnNonneg_x2.derivWithin_eq_deriv (lt_of_le_of_lt ht0 hs.1),
        hx.derivWithin_x2 (ht0.trans hs.1.le)]; dsimp only [g]; ring)
  have hg_ii : IntervalIntegrable g volume t (t + 1) := (hg_c1.continuousOn.mono
    (by rw [uIcc_of_le (by linarith)]; exact fun s hs ↦ ht0.trans hs.1)).intervalIntegrable
  have hx2_ii : IntervalIntegrable (fun s ↦ (x s).2.1) volume t (t + 1) :=
    (hx.isC1OnNonneg_x2.continuousOn.mono
      (by rw [uIcc_of_le (by linarith)]; exact fun s hs ↦ ht0.trans hs.1)).intervalIntegrable
  have hg_id : g t = (∫ s in t..(t + 1), (g t - g s)) -
      m * ((x (t + 1)).2.1 - (x t).2.1) - d * ∫ s in t..(t + 1), (x s).2.1 := by
    have h2 : ∫ s in t..(t + 1), (g t - g s) = g t - ∫ s in t..(t + 1), g s := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hg_ii]
      simp [intervalIntegral.integral_const]
    have h3 : ∫ s in t..(t + 1), (-g s / m - (d / m) * (x s).2.1) =
        -(1 / m) * (∫ s in t..(t + 1), g s) - (d / m) * ∫ s in t..(t + 1), (x s).2.1 := by
      rw [show (fun s ↦ -g s / m - (d / m) * (x s).2.1) =
          fun s ↦ (-(1 / m)) * g s - (d / m) * (x s).2.1 from funext fun _ ↦ by ring,
        intervalIntegral.integral_sub (hg_ii.const_mul _) (hx2_ii.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hx2_ftc, h3, h2]; field_simp [hm.ne']; ring
  have hb_int1 : |∫ s in t..(t + 1), (g t - g s)| ≤ (k + 2 * ρ) * δ := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + 1)
        (f := fun s ↦ g t - g s) (C := (k + 2 * ρ) * δ) fun s hs ↦ by
          rw [uIoc_of_le (by linarith : t ≤ t + 1)] at hs
          rw [Real.norm_eq_abs, abs_sub_comm]; exact hg_diff s ⟨hs.1.le, hs.2⟩
  have hb_int2 : |∫ s in t..(t + 1), (x s).2.1| ≤ δ := by
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t + 1)
        (f := fun s ↦ (x s).2.1) (C := δ) fun s hs ↦ by
          rw [uIoc_of_le (by linarith : t ≤ t + 1)] at hs
          exact Real.norm_eq_abs _ ▸ hv_bd s hs.1.le
  have hb_x2 : |m * ((x (t + 1)).2.1 - (x t).2.1)| ≤ 2 * m * δ := by
    rw [abs_mul, abs_of_pos hm]
    exact (mul_le_mul_of_nonneg_left (show |(x (t + 1)).2.1 - (x t).2.1| ≤ 2 * δ from
      (abs_sub _ _).trans (by linarith [hv_bd (t + 1) (by linarith), hv_bd t le_rfl]))
      hm.le).trans_eq (by ring)
  have hb_d : |d * ∫ s in t..(t + 1), (x s).2.1| ≤ d * δ :=
    (abs_mul d _).trans_le (by rw [abs_of_pos hd]; exact mul_le_mul_of_nonneg_left hb_int2 hd.le)
  rw [Real.dist_eq, sub_zero]; change |g t| < ε
  have hg_le : |g t| ≤ C * δ := by
    rw [hg_id]; dsimp only [C]
    linarith [abs_sub ((∫ s in t..(t + 1), (g t - g s)) - m * ((x (t + 1)).2.1 - (x t).2.1))
      (d * ∫ s in t..(t + 1), (x s).2.1),
      abs_sub (∫ s in t..(t + 1), (g t - g s)) (m * ((x (t + 1)).2.1 - (x t).2.1))]
  linarith [show C * δ = ε / 2 by dsimp only [δ]; field_simp [hC_pos.ne']]

/-- Convergence of the state trajectory `x(t)` to the equilibrium invariant set
`dahlMechanicalInvariantSet k` in `Metric.infDist` as `t → ∞`. -/
theorem tendsto_infDist_dahlMechanicalInvariantSet {m d k ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    Tendsto (fun t ↦ Metric.infDist (x t) (dahlMechanicalInvariantSet k)) atTop (𝓝 0) := by
  have hg_tend := tendsto_restoring_plus_friction_zero_of_isDahlMechanicalSolution
    hm hd hk hρ hFc hx hx₀_gt hx₀_lt
  have hv_tend := tendsto_x2_zero_of_isDahlMechanicalSolution hm hd hk hρ hFc hx hx₀_gt hx₀_lt
  let ub : ℝ → ℝ := fun t ↦ max (|k * (x t).1 + (x t).2.2| / k) |(x t).2.1|
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ ?_)
    (by simpa [ub] using ((hg_tend.abs.div_const k).max hv_tend.abs))
  let q : ℝ × ℝ × ℝ := ((x t).1 - (k * (x t).1 + (x t).2.2) / k, 0, (x t).2.2)
  have hq_mem : q ∈ dahlMechanicalInvariantSet k :=
    (mem_dahlMechanicalInvariantSet_iff).mpr ⟨by dsimp only [q]; field_simp [hk.ne']; ring, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hq_mem).trans ?_
  rw [Prod.dist_eq, Prod.dist_eq]; dsimp only [q, ub]
  rw [dist_self, Real.dist_eq, Real.dist_eq, sub_zero,
    show (x t).1 - ((x t).1 - (k * (x t).1 + (x t).2.2) / k) =
      (k * (x t).1 + (x t).2.2) / k by ring,
    abs_div, abs_of_pos hk, max_eq_left (abs_nonneg ((x t).2.1))]

/-- Existence of an `ω`-limit point and membership of all `ω`-limit points in
`dahlMechanicalInvariantSet k` along any `IsDahlMechanicalSolution` with `0 < m`, `0 < d`, `0 < k`,
`0 < ρ`, `0 < Fc`, and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem exists_and_forall_mapClusterPt_mem_dahlMechanicalInvariantSet {m d k ρ Fc : ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < k) (hρ : 0 < ρ)
    (hFc : 0 < Fc) (hx : IsDahlMechanicalSolution m d k ρ Fc x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    (∃ p, MapClusterPt p atTop x) ∧
      ∀ p, MapClusterPt p atTop x → p ∈ dahlMechanicalInvariantSet k := by
  constructor
  · have hK := (isBounded_of_isDahlMechanicalSolution hm hd hk hρ hFc hx
      hx₀_gt hx₀_lt).isCompact_closure
    obtain ⟨p, _, hp⟩ := hK (f := Filter.map x atTop) (Filter.le_principal_iff.mpr
      (eventually_atTop.mpr ⟨0, fun t ht ↦ subset_closure ⟨t, ht, rfl⟩⟩))
    exact ⟨p, hp⟩
  · intro p hp
    let Φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun q ↦ (k * q.1 + q.2.2, q.2.1)
    have hΦ_cont : Continuous Φ := by fun_prop
    have hΦ_tend : Tendsto (Φ ∘ x) atTop (𝓝 (0, 0)) :=
      (tendsto_restoring_plus_friction_zero_of_isDahlMechanicalSolution
        hm hd hk hρ hFc hx hx₀_gt hx₀_lt).prodMk_nhds
        (tendsto_x2_zero_of_isDahlMechanicalSolution hm hd hk hρ hFc hx hx₀_gt hx₀_lt)
    have hne : Filter.NeBot (𝓝 p ⊓ Filter.map x atTop) := hp
    have hmap_le : Filter.map Φ (𝓝 p ⊓ Filter.map x atTop) ≤ 𝓝 (Φ p) ⊓ 𝓝 (0, 0) :=
      le_inf (Filter.map_mono inf_le_left |>.trans hΦ_cont.continuousAt)
        ((Filter.map_mono inf_le_right).trans (by rwa [Filter.map_map]))
    have heq : Φ p = (0, 0) :=
      eq_of_nhds_neBot ((Filter.map_neBot (f := 𝓝 p ⊓ Filter.map x atTop)).mono hmap_le)
    exact mem_dahlMechanicalInvariantSet_iff.mpr
      ⟨by linarith [congrArg Prod.fst heq], congrArg Prod.snd heq⟩

end AsymptoticStability

/-! ### Section 5: Forced mechanical passivity and proportional velocity feedback -/

section ForcedPassivityAndFeedback

/-- Carathéodory solution predicate on `[0, ∞)` for the forced springless mechanical system
`x₁' = x₂`, `x₂' = (F(t) - x₃) / m`,
`x₃' = duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) x₃ x₁ x₂` with initial state `x(0) = x₀`. -/
def IsForcedDahlMechanicalSolution (m ρ Fc : ℝ) (F : ℝ → ℝ) (x₀ : ℝ × ℝ × ℝ)
    (x : ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsACOnNonneg (fun t ↦ (x t).1) ∧ IsACOnNonneg (fun t ↦ (x t).2.1) ∧
  IsACOnNonneg (fun t ↦ (x t).2.2) ∧ x 0 = x₀ ∧ ∀ᵐ t ∂volume.restrict (Set.Ici 0),
    HasDerivAt (fun s ↦ (x s).1) (x t).2.1 t ∧
    HasDerivAt (fun s ↦ (x s).2.1) ((F t - (x t).2.2) / m) t ∧
    HasDerivAt (fun s ↦ (x s).2.2)
      (duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1) t

theorem isForcedDahlMechanicalSolution_def (m ρ Fc : ℝ) (F : ℝ → ℝ) (x₀ : ℝ × ℝ × ℝ)
    (x : ℝ → ℝ × ℝ × ℝ) :
    IsForcedDahlMechanicalSolution m ρ Fc F x₀ x =
      (IsACOnNonneg (fun t ↦ (x t).1) ∧ IsACOnNonneg (fun t ↦ (x t).2.1) ∧
        IsACOnNonneg (fun t ↦ (x t).2.2) ∧ x 0 = x₀ ∧ ∀ᵐ t ∂volume.restrict (Set.Ici 0),
          HasDerivAt (fun s ↦ (x s).1) (x t).2.1 t ∧
          HasDerivAt (fun s ↦ (x s).2.1) ((F t - (x t).2.2) / m) t ∧
          HasDerivAt (fun s ↦ (x s).2.2)
            (duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1) t) := rfl

@[simp, grind =]
theorem isForcedDahlMechanicalSolution_iff (m ρ Fc : ℝ) (F : ℝ → ℝ) (x₀ : ℝ × ℝ × ℝ)
    (x : ℝ → ℝ × ℝ × ℝ) :
    IsForcedDahlMechanicalSolution m ρ Fc F x₀ x ↔
      IsACOnNonneg (fun t ↦ (x t).1) ∧ IsACOnNonneg (fun t ↦ (x t).2.1) ∧
      IsACOnNonneg (fun t ↦ (x t).2.2) ∧ x 0 = x₀ ∧ ∀ᵐ t ∂volume.restrict (Set.Ici 0),
        HasDerivAt (fun s ↦ (x s).1) (x t).2.1 t ∧
        HasDerivAt (fun s ↦ (x s).2.1) ((F t - (x t).2.2) / m) t ∧
        HasDerivAt (fun s ↦ (x s).2.2)
          (duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1) t := Iff.rfl

private lemma isDuhemSolution_x3_of_isForcedDahlMechanicalSolution {m ρ Fc : ℝ} {F : ℝ → ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hx : IsForcedDahlMechanicalSolution m ρ Fc F x₀ x) :
    IsDuhemSolution (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1)
      (fun t ↦ (x t).1) x₀.2.2 (fun t ↦ (x t).2.2) := by
  rw [isDuhemSolution_iff]
  refine ⟨hx.2.2.1, congrArg (fun p ↦ p.2.2) hx.2.2.2.1, ?_⟩
  filter_upwards [hx.2.2.2.2] with t ⟨hd1, _, hd3⟩
  rwa [hd1.deriv]

private lemma x3_mem_Ioo_of_isForcedDahlMechanicalSolution {m ρ Fc : ℝ} {F : ℝ → ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsForcedDahlMechanicalSolution m ρ Fc F x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) {t : ℝ} (ht : 0 ≤ t) :
    -Fc < (x t).2.2 ∧ (x t).2.2 < Fc :=
  isDuhemSolution_dahl_mem_Ioo hρ hFc hx.1 (isDuhemSolution_x3_of_isForcedDahlMechanicalSolution hx)
    hx₀_gt hx₀_lt ht

/-- Kinetic-plus-hysteresis storage function
`V_f(x₁, x₂, x₃) = (1 / 2) m x₂² + H_↻(x₃, x₁)` for the forced springless mechanical system with
`r = 1` Dahl friction. -/
noncomputable def dahlForcedLyapunov (m ρ Fc : ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2) * m * x.2.1 ^ 2 +
    clockwiseStorage (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) (dahlIntersecting ρ Fc)
      (x.2.2, x.1)

theorem dahlForcedLyapunov_def (m ρ Fc : ℝ) (x : ℝ × ℝ × ℝ) :
    dahlForcedLyapunov m ρ Fc x =
      (1 / 2) * m * x.2.1 ^ 2 +
        clockwiseStorage (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) (dahlIntersecting ρ Fc)
          (x.2.2, x.1) := rfl

@[simp, grind =]
theorem dahlForcedLyapunov_apply (m ρ Fc x₁ x₂ x₃ : ℝ) :
    dahlForcedLyapunov m ρ Fc (x₁, x₂, x₃) =
      (1 / 2) * m * x₂ ^ 2 +
        clockwiseStorage (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (fun _ ↦ 0) (dahlIntersecting ρ Fc)
          (x₃, x₁) := rfl

private lemma dahlForcedLyapunov_eq_dahlMechanicalLyapunov_zero (m ρ Fc : ℝ) (x : ℝ × ℝ × ℝ) :
    dahlForcedLyapunov m ρ Fc x = dahlMechanicalLyapunov 0 m ρ Fc x := by
  simp [dahlForcedLyapunov_def, dahlMechanicalLyapunov_def]

/-- Identification of `dahlForcedLyapunov` with `(1 / 2) m x₂² + dahlStorage` whenever `0 < ρ` and
`-Fc < x₃ < Fc`. -/
theorem dahlForcedLyapunov_eq_dahlStorage {m ρ Fc : ℝ} (hρ : 0 < ρ) {x : ℝ × ℝ × ℝ}
    (hx_gt : -Fc < x.2.2) (hx_lt : x.2.2 < Fc) :
    dahlForcedLyapunov m ρ Fc x =
      (1 / 2) * m * x.2.1 ^ 2 + dahlStorage ρ Fc (x.2.2, x.1) := by
  rw [dahlForcedLyapunov_eq_dahlMechanicalLyapunov_zero,
    dahlMechanicalLyapunov_eq_dahlStorage hρ hx_gt hx_lt]; ring

/-- Nonnegativity of `dahlForcedLyapunov` for `0 ≤ m`, `0 < ρ`, and `-Fc < x₃ < Fc`. -/
theorem dahlForcedLyapunov_nonneg {m ρ Fc : ℝ} (hm : 0 ≤ m) (hρ : 0 < ρ) {x : ℝ × ℝ × ℝ}
    (hx_gt : -Fc < x.2.2) (hx_lt : x.2.2 < Fc) :
    0 ≤ dahlForcedLyapunov m ρ Fc x := by
  rw [dahlForcedLyapunov_eq_dahlMechanicalLyapunov_zero]
  exact dahlMechanicalLyapunov_nonneg le_rfl hm hρ hx_gt hx_lt

/-- Almost-everywhere passivity dissipation inequality
`deriv (V_f ∘ x) t ≤ F(t) * (x t).2.1` on `[0, ∞)` from force `F` to velocity `x₂` along any
`IsForcedDahlMechanicalSolution` with `0 < m`, `0 < ρ`, `0 < Fc`, and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem ae_deriv_dahlForcedLyapunov_le {m ρ Fc : ℝ} {F : ℝ → ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsForcedDahlMechanicalSolution m ρ Fc F x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      deriv (fun s ↦ dahlForcedLyapunov m ρ Fc (x s)) t ≤ F t * (x t).2.1 := by
  have hne0 : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), t ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [hx.2.2.2.2, hne0, self_mem_ae_restrict measurableSet_Ici] with t
    ⟨hd1, hd2, hd3⟩ ht0 ht_mem
  have ht_pos : 0 < t := lt_of_le_of_ne ht_mem (Ne.symm ht0)
  have hev_eq : (fun s ↦ dahlForcedLyapunov m ρ Fc (x s)) =ᶠ[𝓝 t]
      fun s ↦ (1 / 2) * m * (x s).2.1 ^ 2 + dahlStorage ρ Fc ((x s).2.2, (x s).1) := by
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    obtain ⟨h1, h2⟩ := x3_mem_Ioo_of_isForcedDahlMechanicalSolution hρ hFc hx hx₀_gt hx₀_lt
      (le_of_lt hs)
    exact dahlForcedLyapunov_eq_dahlStorage hρ h1 h2
  obtain ⟨ht_gt, ht_lt⟩ :=
    x3_mem_Ioo_of_isForcedDahlMechanicalSolution hρ hFc hx hx₀_gt hx₀_lt ht_mem
  have hfd := hasFDerivAt_dahlStorage (ρ := ρ) (Fc := Fc)
    (p := ((x t).2.2, (x t).1)) (mem_dahlDomain_iff.mpr ⟨ht_gt, ht_lt⟩)
  have hst : HasDerivAt (fun s ↦ dahlStorage ρ Fc ((x s).2.2, (x s).1))
      ((Fc / ρ) * ((x t).2.2 / (Fc + |(x t).2.2|)) *
        duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1) t := by
    refine ((hfd.comp t (hd3.hasFDerivAt.prodMk hd1.hasFDerivAt)).hasDerivAt).congr_deriv ?_
    simp [smul_eq_mul, mul_assoc]
  have hkin : HasDerivAt (fun s ↦ (1 / 2) * m * (x s).2.1 ^ 2)
      ((F t - (x t).2.2) * (x t).2.1) t :=
    ((hd2.pow 2).const_mul ((1 / 2) * m)).congr_deriv (by field_simp [hm.ne']; ring)
  rw [((hkin.add hst).congr_of_eventuallyEq hev_eq).deriv]
  linarith [dahlStorage_deriv_mul_duhemSlope_le hρ hFc (x t).2.2 (x t).1 (x t).2.1]

/-- Integral passivity inequality
`V_f(x T) - V_f(x₀) ≤ ∫ t in 0..T, F(t) * (x t).2.1` on `[0, T]` along any
`IsForcedDahlMechanicalSolution` with locally integrable force `F`, `0 < m`, `0 < ρ`, `0 < Fc`,
and `x₀.2.2 ∈ (-Fc, Fc)`. -/
theorem dahlForcedLyapunov_sub_le_integral {m ρ Fc : ℝ} {F : ℝ → ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsForcedDahlMechanicalSolution m ρ Fc F x₀ x)
    (hF : ∀ T ≥ 0, IntegrableOn F (Set.Icc 0 T))
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) {T : ℝ} (hT : 0 ≤ T) :
    dahlForcedLyapunov m ρ Fc (x T) - dahlForcedLyapunov m ρ Fc x₀ ≤
      ∫ t in (0 : ℝ)..T, F t * (x t).2.1 := by
  have hV_ac : IsACOnNonneg (fun s ↦ dahlForcedLyapunov m ρ Fc (x s)) := by
    have hst_ac : IsACOnNonneg (fun s ↦ dahlStorage ρ Fc ((x s).2.2, (x s).1)) :=
      hx.2.2.1.comp_contDiffOn hx.1 isOpen_univ (contDiff_dahlStorage hFc).contDiffOn
        (fun _ _ ↦ trivial)
    intro b hb
    have hkin_ac : AbsolutelyContinuousOnInterval (fun s ↦ (1 / 2) * m * (x s).2.1 ^ 2) 0 b :=
      (((hx.2.1 b hb).mul (hx.2.1 b hb)).const_mul ((1 / 2) * m)).congr fun _ _ ↦ by simp [sq]
    refine (hkin_ac.add (hst_ac b hb)).congr fun s hs ↦ ?_
    rw [uIcc_of_le hb] at hs
    obtain ⟨h1, h2⟩ := x3_mem_Ioo_of_isForcedDahlMechanicalSolution hρ hFc hx hx₀_gt hx₀_lt hs.1
    exact (dahlForcedLyapunov_eq_dahlStorage hρ h1 h2).symm
  have hs_int : ∀ b ≥ 0, IntervalIntegrable (fun t ↦ F t * (x t).2.1) volume 0 b := fun b hb ↦ by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
    have hx2_c : ContinuousOn (fun t ↦ (x t).2.1) (Icc 0 b) :=
      uIcc_of_le hb ▸ (hx.2.1 b hb).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hx2_c
    refine ((hF b hb).norm.mul_const (max M 0)).mono'
      ((hF b hb).aestronglyMeasurable.mul (hx2_c.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)
  have hle := sub_le_integral_of_isACOnNonneg_ae_deriv_le hV_ac hs_int
    (ae_deriv_dahlForcedLyapunov_le hm hρ hFc hx hx₀_gt hx₀_lt) T hT
  rwa [hx.2.2.2.1] at hle

private lemma isC1OnNonneg_of_isACOnNonneg_ae_hasDerivAt {z g : ℝ → ℝ} (hz : IsACOnNonneg z)
    (hg : ContinuousOn g (Set.Ici 0))
    (hd : ∀ᵐ t ∂volume.restrict (Set.Ici 0), HasDerivAt z (g t) t) :
    IsC1OnNonneg z ∧ ∀ t ≥ 0, derivWithin z (Set.Ici 0) t = g t := by
  let G : ℝ → ℝ := fun r ↦ g (max 0 r)
  have hG_c : Continuous G :=
    hg.comp_continuous (continuous_const.max continuous_id) fun r ↦ le_max_left 0 r
  let Z : ℝ → ℝ := fun s ↦ z 0 + ∫ r in (0 : ℝ)..s, G r
  have hZ_d : ∀ s : ℝ, HasDerivAt Z (G s) s := fun s ↦
    ((hasDerivAt_const s (z 0)).add
      (intervalIntegral.integral_hasDerivAt_right (hG_c.intervalIntegrable 0 s)
        (hG_c.stronglyMeasurableAtFilter volume (𝓝 s)) hG_c.continuousAt)).congr_deriv (zero_add _)
  have hZ_c1 : ContDiff ℝ 1 Z := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hZ_d s).differentiableAt, by
      rw [show deriv Z = G from funext fun s ↦ (hZ_d s).deriv]; exact hG_c⟩
  have heq : EqOn z Z (Set.Ici 0) := fun t ht ↦ by
    have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht (hg.mono Icc_subset_Ici_self).integrableOn_Icc).mp
      ⟨hz t ht, ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hd⟩ t ⟨ht, le_rfl⟩
    rw [hftc]; dsimp only [Z, G]
    congr 1; exact intervalIntegral.integral_congr fun _ hr ↦ by
      rw [uIcc_of_le ht] at hr; rw [max_eq_right hr.1]
  refine ⟨(isC1OnNonneg_iff _).mpr (hZ_c1.contDiffOn.congr heq), fun t ht ↦ ?_⟩
  rw [derivWithin_congr heq (heq ht),
    ((hZ_d t).hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  dsimp only [G]; rw [max_eq_right ht]

/-- Equivalence between Carathéodory solutions of the forced mechanical system under proportional
velocity feedback `F(t) = -d * (x t).2.1` and `C¹([0, ∞))` solutions of the springless (`k = 0`)
damped mechanical system. -/
theorem isForcedDahlMechanicalSolution_feedback_iff_isDahlMechanicalSolution_zero
    (m d ρ Fc : ℝ) (x₀ : ℝ × ℝ × ℝ) (x : ℝ → ℝ × ℝ × ℝ) :
    IsForcedDahlMechanicalSolution m ρ Fc (fun t ↦ -d * (x t).2.1) x₀ x ↔
      IsDahlMechanicalSolution m d 0 ρ Fc x₀ x := by
  constructor
  · rintro ⟨hac1, hac2, hac3, hinit, hae⟩
    have hc2 := hac2.continuousOn; have hc3 := hac3.continuousOn
    have hg3_c : ContinuousOn
        (fun t ↦ duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1)
        (Set.Ici 0) := by
      rw [show (fun t ↦ duhemSlope (dahlF1 ρ Fc 1) (dahlF2 ρ Fc 1) (x t).2.2 (x t).1 (x t).2.1) =
          fun t ↦ ρ * (x t).2.1 - (ρ / Fc) * (x t).2.2 * |(x t).2.1| from
        funext fun t ↦ duhemSlope_dahl_one_eq ρ Fc (x t).2.2 (x t).1 (x t).2.1]
      exact (continuousOn_const.mul hc2).sub ((continuousOn_const.mul hc3).mul hc2.abs)
    obtain ⟨hx1_c1, hdx1⟩ := isC1OnNonneg_of_isACOnNonneg_ae_hasDerivAt hac1 hc2
      (hae.mono fun _ h ↦ h.1)
    obtain ⟨hx2_c1, hdx2⟩ := isC1OnNonneg_of_isACOnNonneg_ae_hasDerivAt
      (g := fun t ↦ (-d * (x t).2.1 - (x t).2.2) / m) hac2
      (((continuousOn_const.mul hc2).sub hc3).div_const m) (hae.mono fun _ h ↦ h.2.1)
    obtain ⟨hx3_c1, hdx3⟩ := isC1OnNonneg_of_isACOnNonneg_ae_hasDerivAt hac3 hg3_c
      (hae.mono fun _ h ↦ h.2.2)
    exact (isDahlMechanicalSolution_iff _ _ _ _ _ _ _).mpr ⟨hx1_c1, hx2_c1, hx3_c1, hinit,
      fun t ht ↦ ⟨hdx1 t ht, (hdx2 t ht).trans (by ring), hdx3 t ht⟩⟩
  · intro hx
    refine (isForcedDahlMechanicalSolution_iff _ _ _ _ _ _).mpr ⟨hx.isC1OnNonneg_x1.isACOnNonneg,
      hx.isC1OnNonneg_x2.isACOnNonneg, hx.isC1OnNonneg_x3.isACOnNonneg, hx.initial, ?_⟩
    have hne0 : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), t ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
    filter_upwards [hne0, self_mem_ae_restrict measurableSet_Ici] with t ht0 ht
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have h1 := hx.isC1OnNonneg_x1.hasDerivAt ht_pos
    rw [← hx.isC1OnNonneg_x1.derivWithin_eq_deriv ht_pos, hx.derivWithin_x1 ht] at h1
    have h2 := hx.isC1OnNonneg_x2.hasDerivAt ht_pos
    rw [← hx.isC1OnNonneg_x2.derivWithin_eq_deriv ht_pos, hx.derivWithin_x2 ht] at h2
    have h3 := hx.isC1OnNonneg_x3.hasDerivAt ht_pos
    rw [← hx.isC1OnNonneg_x3.derivWithin_eq_deriv ht_pos, hx.derivWithin_x3 ht] at h3
    exact ⟨h1, h2.congr_deriv (by ring), h3⟩

/-- Global existence of a `C¹([0, ∞))` closed-loop trajectory under parameter-independent
proportional velocity feedback `F(t) = -d * (x t).2.1` (`0 < m`, `0 < d`, `0 < ρ`, `0 < Fc`,
`x₀.2.2 ∈ (-Fc, Fc)`). -/
theorem exists_isForcedDahlMechanicalSolution_feedback {m d ρ Fc : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hρ : 0 < ρ) (hFc : 0 < Fc) {x₀ : ℝ × ℝ × ℝ}
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    ∃ x : ℝ → ℝ × ℝ × ℝ, IsC1OnNonneg (fun t ↦ (x t).1) ∧ IsC1OnNonneg (fun t ↦ (x t).2.1) ∧
      IsC1OnNonneg (fun t ↦ (x t).2.2) ∧
      IsForcedDahlMechanicalSolution m ρ Fc (fun t ↦ -d * (x t).2.1) x₀ x := by
  obtain ⟨x, hx⟩ := exists_isDahlMechanicalSolution_of_nonneg hm hd le_rfl hρ hFc hx₀_gt hx₀_lt
  exact ⟨x, hx.isC1OnNonneg_x1, hx.isC1OnNonneg_x2, hx.isC1OnNonneg_x3,
    (isForcedDahlMechanicalSolution_feedback_iff_isDahlMechanicalSolution_zero m d ρ Fc x₀ x).mpr
      hx⟩

/-- Global uniqueness on `[0, ∞)` of closed-loop solutions under proportional velocity feedback
`F(t) = -d * (x t).2.1`. -/
theorem eqOn_Ici_of_isForcedDahlMechanicalSolution_feedback {m d ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x y : ℝ → ℝ × ℝ × ℝ}
    (hx : IsForcedDahlMechanicalSolution m ρ Fc (fun t ↦ -d * (x t).2.1) x₀ x)
    (hy : IsForcedDahlMechanicalSolution m ρ Fc (fun t ↦ -d * (y t).2.1) x₀ y) :
    EqOn x y (Set.Ici 0) :=
  eqOn_Ici_of_isDahlMechanicalSolution
    ((isForcedDahlMechanicalSolution_feedback_iff_isDahlMechanicalSolution_zero m d ρ Fc x₀ x).mp
      hx)
    ((isForcedDahlMechanicalSolution_feedback_iff_isDahlMechanicalSolution_zero m d ρ Fc x₀ y).mp
      hy)

/-- Pointwise closed-loop dissipation inequality
`derivWithin (V_f ∘ x) (Set.Ici 0) t ≤ -d * (x t).2.1 ^ 2` under proportional velocity feedback
`F(t) = -d * (x t).2.1` (`0 < m`, `0 < ρ`, `0 < Fc`, `x₀.2.2 ∈ (-Fc, Fc)`). -/
theorem derivWithin_dahlForcedLyapunov_feedback_le {m d ρ Fc : ℝ} {x₀ : ℝ × ℝ × ℝ}
    {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsForcedDahlMechanicalSolution m ρ Fc (fun t ↦ -d * (x t).2.1) x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s ↦ dahlForcedLyapunov m ρ Fc (x s)) (Set.Ici 0) t ≤ -d * (x t).2.1 ^ 2 := by
  have hx0 :=
    (isForcedDahlMechanicalSolution_feedback_iff_isDahlMechanicalSolution_zero m d ρ Fc x₀ x).mp hx
  simpa only [dahlForcedLyapunov_eq_dahlMechanicalLyapunov_zero] using
    hx0.derivWithin_dahlMechanicalLyapunov_le hm hρ hFc hx₀_gt hx₀_lt ht

/-- **Parameter-independent asymptotic velocity regulation**: for any unknown positive mechanical
and Dahl parameters `0 < m`, `0 < ρ`, `0 < Fc` and any feedback gain `0 < d`, every closed-loop
solution under proportional velocity feedback `F(t) = -d * (x t).2.1` with `x₀.2.2 ∈ (-Fc, Fc)`
satisfies `(x t).2.1 → 0` as `t → ∞`. -/
theorem tendsto_x2_zero_of_isForcedDahlMechanicalSolution_feedback {m d ρ Fc : ℝ}
    {x₀ : ℝ × ℝ × ℝ} {x : ℝ → ℝ × ℝ × ℝ} (hm : 0 < m) (hd : 0 < d) (hρ : 0 < ρ) (hFc : 0 < Fc)
    (hx : IsForcedDahlMechanicalSolution m ρ Fc (fun t ↦ -d * (x t).2.1) x₀ x)
    (hx₀_gt : -Fc < x₀.2.2) (hx₀_lt : x₀.2.2 < Fc) :
    Tendsto (fun t ↦ (x t).2.1) atTop (𝓝 0) :=
  tendsto_x2_zero_of_isDahlMechanicalSolution_of_nonneg hm hd le_rfl hρ hFc
    ((isForcedDahlMechanicalSolution_feedback_iff_isDahlMechanicalSolution_zero m d ρ Fc x₀ x).mp
      hx)
    hx₀_gt hx₀_lt

end ForcedPassivityAndFeedback

end Papers.arxiv_1201_2035
