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

public import Papers.arxiv_1207_1057.Models

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduced Droplet ODE Hierarchy and Collision Recalibration

This file formalizes Section 2's precursor-layer flux closure equivalence, droplet collision volume
and pressure recalibration laws, and the reduced ODE hierarchy (strong-slip, $\beta \to \infty$
free-film, and $\beta \to 0$ intermediate-slip regimes) together with the $\beta \to \infty$
velocity limit from Georgy Kitavtsev, "Coarsening rates for the dynamics of slipping droplets"
(`arXiv:1207.1057`), under standard Lean axioms.

## Main declarations

* `fluxClosure_iff`: algebraic equivalence between the implicit and explicit precursor-layer flux
  closures.
* `collisionVolume_conservation`, `collisionPressure_recalibration`: droplet core volume additivity
  and leading-order capillary pressure recalibration after coalescence.
* `interDropletDist`, `scaledInterDropletDist`, `reducedODEXRHS`: inter-droplet distances and
  the strong-slip interior velocity right-hand side.
* `IsReducedODESolution`, `IsFreeFilmReducedODESolution`, `IsIntermediateSlipReducedODESolution`:
  classical ODE solution predicates on $(0, T)$ with `_iff` characterizations and equal-pressure
  equilibrium witnesses.
* `tendsto_reducedODEXRHS_atTop`, `freeFilmLinearRelation_iff`: exact $\beta \to \infty$ limit of
  `reducedODEXRHS` recovering the tridiagonal free-film velocity relation.

## Source correspondence

* Eq. (2.26), (2.28): `fluxClosure_iff`.
* Eq. (2.40): `collisionVolume_conservation`, `collisionPressure_recalibration`.
* Eq. (2.29), (2.30), (2.32), (2.33): `interDropletDist`,
  `scaledInterDropletDist`, `reducedODEXRHS`, `IsReducedODESolution`,
  `isReducedODESolution_const_eq_pressure`.
* Eq. (2.34), (2.35): `IsFreeFilmReducedODESolution`,
  `tendsto_reducedODEXRHS_atTop`, `freeFilmLinearRelation_iff`.
* Eq. (2.36), (2.37): `IsIntermediateSlipReducedODESolution`,
  `isIntermediateSlipReducedODESolution_const_eq_pressure`.

## Formalization Notes

* Eq. (2.33), (2.35), (2.37) mix 1-based and 0-based boundary droplet indices
  (and eq. (2.33) prints $\dot{X}_2$ in the $\dot{P}_N$ equation) while eq. (2.31) fixes
  droplets $0$ and $N$; the reduced ODE predicates uniformly index `Fin (N + 1)` with boundary
  droplets `0` and `N`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_1207_1057

/-! ### Section 2B: Reduced ODE closures, recalibration, and ODE models -/

section ReducedODEs

/-- Algebraic flux closure equivalence in the precursor layer for $d \neq 0$ and
$d + 2\nu I\beta \neq 0$. -/
theorem fluxClosure_iff {J β P' P ν cI v' v d : ℝ}
    (hd : d ≠ 0) (hdenom : d + 2 * ν * cI * β ≠ 0) :
    J = β * (P' - P - 2 * ν * cI * J - ν * cI * (v' + v)) / d ↔
      J = β * (P' - P - ν * cI * (v' + v)) / (d + 2 * ν * cI * β) := by
  constructor
  · intro h
    have h1 := congr_arg (d * ·) h
    rw [mul_div_cancel₀ _ hd] at h1
    exact eq_div_of_mul_eq hdenom (by linarith)
  · intro h
    have h1 := congr_arg ((d + 2 * ν * cI * β) * ·) h
    rw [mul_div_cancel₀ _ hdenom] at h1
    exact eq_div_of_mul_eq hd (by linarith)

/-- Droplet collision volume additivity: $R_{\text{new}} = \sqrt{R_1^2 + R_2^2}$ preserves
total droplet core volume. -/
theorem collisionVolume_conservation {σ R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hσ : 0 < σ) :
    ∫ x in (0 - Real.sqrt (R₁ ^ 2 + R₂ ^ 2))..(0 + Real.sqrt (R₁ ^ 2 + R₂ ^ 2)),
      dropletCoreProfile σ (Real.sqrt (R₁ ^ 2 + R₂ ^ 2)) 0 x =
    (∫ x in (0 - R₁)..(0 + R₁), dropletCoreProfile σ R₁ 0 x) +
      (∫ x in (0 - R₂)..(0 + R₂), dropletCoreProfile σ R₂ 0 x) := by
  have hRnew : 0 < Real.sqrt (R₁ ^ 2 + R₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [integral_dropletCoreProfile 0 hRnew hσ, integral_dropletCoreProfile 0 hR₁ hσ,
    integral_dropletCoreProfile 0 hR₂ hσ, Real.sq_sqrt (by positivity)]
  ring

/-- Collision pressure recalibration: if $R_{\text{new}} = \sqrt{R_1^2 + R_2^2}$ and
$P_k = 1 / (R_k \sqrt{3\sigma})$, then $P_{\text{new}} = (P_1^{-2} + P_2^{-2})^{-1/2}$. -/
theorem collisionPressure_recalibration {σ R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hσ : 0 < σ) :
    let R_new := Real.sqrt (R₁ ^ 2 + R₂ ^ 2)
    let P₁ := dropletPressure σ R₁
    let P₂ := dropletPressure σ R₂
    let P_new := dropletPressure σ R_new
    P_new = (P₁ ^ (-2 : ℝ) + P₂ ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  dsimp only
  have hsqrtσ : 0 < Real.sqrt (3 * σ) := Real.sqrt_pos.mpr (by positivity)
  have hrpow : ∀ {R : ℝ}, 0 < R →
      (dropletPressure σ R) ^ (-2 : ℝ) = (R * Real.sqrt (3 * σ)) ^ 2 := by
    intro R hR
    rw [dropletPressure_def, one_div, Real.inv_rpow (by positivity),
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by positivity), Real.rpow_natCast, inv_inv]
  have hsum :
      (dropletPressure σ R₁) ^ (-2 : ℝ) + (dropletPressure σ R₂) ^ (-2 : ℝ) =
        (R₁ ^ 2 + R₂ ^ 2) * (Real.sqrt (3 * σ)) ^ 2 := by
    rw [hrpow hR₁, hrpow hR₂]
    ring
  rw [hsum, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hsqrtσ.le, dropletPressure_def, one_div]

/-- Inter-droplet precursor-layer distance $d_{k+1} = X_{k+1} - X_k - R_{k+1} - R_k$
with $R_j = 1 / (P_j \sqrt{3\sigma})$. -/
def interDropletDist {N : ℕ} (σ : ℝ) (X P : Fin (N + 1) → ℝ) (k : Fin N) : ℝ :=
  X k.succ - X k.castSucc -
    1 / (P k.succ * Real.sqrt (3 * σ)) - 1 / (P k.castSucc * Real.sqrt (3 * σ))

lemma interDropletDist_def {N : ℕ} (σ : ℝ) (X P : Fin (N + 1) → ℝ) (k : Fin N) :
    interDropletDist σ X P k =
      X k.succ - X k.castSucc -
        1 / (P k.succ * Real.sqrt (3 * σ)) - 1 / (P k.castSucc * Real.sqrt (3 * σ)) := rfl

/-- Dimensionless rescaled inter-droplet distance $\widetilde{d}_{k+1} = d_{k+1} / (I \nu \beta)$.
-/
def scaledInterDropletDist {N : ℕ} (σ ν β cI : ℝ) (X P : Fin (N + 1) → ℝ) (k : Fin N) : ℝ :=
  interDropletDist σ X P k / (cI * ν * β)

lemma scaledInterDropletDist_def {N : ℕ} (σ ν β cI : ℝ) (X P : Fin (N + 1) → ℝ) (k : Fin N) :
    scaledInterDropletDist σ ν β cI X P k = interDropletDist σ X P k / (cI * ν * β) := rfl

/-- Right-hand side of the interior droplet velocity equation in the strong-slip reduced ODE. -/
def reducedODEXRHS (σ ν β cI dLeft dRight PLeft PCenter PRight vLeft vCenter vRight : ℝ) : ℝ :=
  -(PCenter / (2 / (Real.sqrt (3 * σ) * β) + 2 * cI * ν * PCenter)) *
    (((PRight - PCenter) - cI * ν * (vRight + vCenter)) / (dRight / (cI * ν * β) + 2) +
     ((PCenter - PLeft) - cI * ν * (vCenter + vLeft)) / (dLeft / (cI * ν * β) + 2))

lemma reducedODEXRHS_def (σ ν β cI dLeft dRight PLeft PCenter PRight vLeft vCenter vRight : ℝ) :
    reducedODEXRHS σ ν β cI dLeft dRight PLeft PCenter PRight vLeft vCenter vRight =
      -(PCenter / (2 / (Real.sqrt (3 * σ) * β) + 2 * cI * ν * PCenter)) *
        (((PRight - PCenter) - cI * ν * (vRight + vCenter)) / (dRight / (cI * ν * β) + 2) +
         ((PCenter - PLeft) - cI * ν * (vCenter + vLeft)) / (dLeft / (cI * ν * β) + 2)) := rfl

/-- Classical solution predicate on $(0, T)$ for the strong-slip reduced ODE system governing
$N + 1$ droplets with fixed boundary droplets $\dot{X}_0 = \dot{X}_N = 0$. -/
def IsReducedODESolution (N : ℕ) (σ ν β cI T : ℝ) (C : ℝ → ℝ)
    (X P : ℝ → Fin (N + 1) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ k : Fin (N + 1),
    DifferentiableAt ℝ (fun s => X s k) t ∧ DifferentiableAt ℝ (fun s => P s k) t) ∧
  (∀ t ∈ Set.Ioo 0 T,
    deriv (fun s => X s 0) t = 0 ∧ deriv (fun s => X s ⟨N, Nat.lt_succ_self N⟩) t = 0) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N),
    let iL : Fin (N + 1) := ⟨j - 1, by omega⟩
    let iC : Fin (N + 1) := ⟨j, by omega⟩
    let iR : Fin (N + 1) := ⟨j + 1, by omega⟩
    let dL := interDropletDist σ (X t) (P t) ⟨j - 1, by omega⟩
    let dR := interDropletDist σ (X t) (P t) ⟨j, hjN⟩
    let tdL := scaledInterDropletDist σ ν β cI (X t) (P t) ⟨j - 1, by omega⟩
    let tdR := scaledInterDropletDist σ ν β cI (X t) (P t) ⟨j, hjN⟩
    let vL := deriv (fun s => X s iL) t
    let vC := deriv (fun s => X s iC) t
    let vR := deriv (fun s => X s iR) t
    vC = reducedODEXRHS σ ν β cI dL dR (P t iL) (P t iC) (P t iR) vL vC vR ∧
    deriv (fun s => P s iC) t = (C (P t iC) / (cI * ν)) *
        ((P t iR - P t iC) / (tdR + 2) - (P t iC - P t iL) / (tdL + 2)) -
      C (P t iC) * ((vR - vC) / (tdR + 2) - (vC - vL) / (tdL + 2))) ∧
  (∀ hN : 0 < N, ∀ t ∈ Set.Ioo 0 T,
    let i0 : Fin (N + 1) := 0
    let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
    let iNm1 : Fin (N + 1) := ⟨N - 1, by omega⟩
    let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    let td1 := scaledInterDropletDist σ ν β cI (X t) (P t) ⟨0, hN⟩
    let tdN := scaledInterDropletDist σ ν β cI (X t) (P t) ⟨N - 1, by omega⟩
    deriv (fun s => P s i0) t + 2 * C (P t i0) * (deriv (fun s => X s i1) t / (td1 + 2)) =
      2 * (C (P t i0) / (cI * ν)) * ((P t i1 - P t i0) / (td1 + 2)) ∧
    deriv (fun s => P s iN) t - 2 * C (P t iN) * (deriv (fun s => X s iNm1) t / (tdN + 2)) =
      -2 * (C (P t iN) / (cI * ν)) * ((P t iN - P t iNm1) / (tdN + 2)))

/-- Unfolding characterization for `IsReducedODESolution`. -/
theorem isReducedODESolution_iff (N : ℕ) (σ ν β cI T : ℝ) (C : ℝ → ℝ)
    (X P : ℝ → Fin (N + 1) → ℝ) :
    IsReducedODESolution N σ ν β cI T C X P ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ k : Fin (N + 1),
        DifferentiableAt ℝ (fun s => X s k) t ∧ DifferentiableAt ℝ (fun s => P s k) t) ∧
      (∀ t ∈ Set.Ioo 0 T,
        deriv (fun s => X s 0) t = 0 ∧ deriv (fun s => X s ⟨N, Nat.lt_succ_self N⟩) t = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N),
        let iL : Fin (N + 1) := ⟨j - 1, by omega⟩
        let iC : Fin (N + 1) := ⟨j, by omega⟩
        let iR : Fin (N + 1) := ⟨j + 1, by omega⟩
        let dL := interDropletDist σ (X t) (P t) ⟨j - 1, by omega⟩
        let dR := interDropletDist σ (X t) (P t) ⟨j, hjN⟩
        let tdL := scaledInterDropletDist σ ν β cI (X t) (P t) ⟨j - 1, by omega⟩
        let tdR := scaledInterDropletDist σ ν β cI (X t) (P t) ⟨j, hjN⟩
        let vL := deriv (fun s => X s iL) t
        let vC := deriv (fun s => X s iC) t
        let vR := deriv (fun s => X s iR) t
        vC = reducedODEXRHS σ ν β cI dL dR (P t iL) (P t iC) (P t iR) vL vC vR ∧
        deriv (fun s => P s iC) t = (C (P t iC) / (cI * ν)) *
            ((P t iR - P t iC) / (tdR + 2) - (P t iC - P t iL) / (tdL + 2)) -
          C (P t iC) * ((vR - vC) / (tdR + 2) - (vC - vL) / (tdL + 2))) ∧
      (∀ hN : 0 < N, ∀ t ∈ Set.Ioo 0 T,
        let i0 : Fin (N + 1) := 0
        let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
        let iNm1 : Fin (N + 1) := ⟨N - 1, by omega⟩
        let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
        let td1 := scaledInterDropletDist σ ν β cI (X t) (P t) ⟨0, hN⟩
        let tdN := scaledInterDropletDist σ ν β cI (X t) (P t) ⟨N - 1, by omega⟩
        deriv (fun s => P s i0) t + 2 * C (P t i0) * (deriv (fun s => X s i1) t / (td1 + 2)) =
          2 * (C (P t i0) / (cI * ν)) * ((P t i1 - P t i0) / (td1 + 2)) ∧
        deriv (fun s => P s iN) t -
            2 * C (P t iN) * (deriv (fun s => X s iNm1) t / (tdN + 2)) =
          -2 * (C (P t iN) / (cI * ν)) * ((P t iN - P t iNm1) / (tdN + 2))) :=
  Iff.rfl

/-- Classical solution predicate on $(0, T)$ for the $\beta \to \infty$ free-film reduced ODE
system. -/
def IsFreeFilmReducedODESolution (N : ℕ) (ν cI T : ℝ) (C : ℝ → ℝ)
    (X P : ℝ → Fin (N + 1) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ k : Fin (N + 1),
    DifferentiableAt ℝ (fun s => X s k) t ∧ DifferentiableAt ℝ (fun s => P s k) t) ∧
  (∀ t ∈ Set.Ioo 0 T,
    deriv (fun s => X s 0) t = 0 ∧ deriv (fun s => X s ⟨N, Nat.lt_succ_self N⟩) t = 0) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N),
    let iL : Fin (N + 1) := ⟨j - 1, by omega⟩
    let iC : Fin (N + 1) := ⟨j, by omega⟩
    let iR : Fin (N + 1) := ⟨j + 1, by omega⟩
    let vL := deriv (fun s => X s iL) t
    let vC := deriv (fun s => X s iC) t
    let vR := deriv (fun s => X s iR) t
    deriv (fun s => P s iC) t + C (P t iC) * (vR - vL) =
      (C (P t iC) / (cI * ν)) * (P t iR - 2 * P t iC + P t iL) ∧
    vR - 2 * vC + vL = (P t iR - P t iL) / (ν * cI)) ∧
  (∀ hN : 0 < N, ∀ t ∈ Set.Ioo 0 T,
    let i0 : Fin (N + 1) := 0
    let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
    let iNm1 : Fin (N + 1) := ⟨N - 1, by omega⟩
    let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    deriv (fun s => P s i0) t + C (P t i0) * deriv (fun s => X s i1) t =
      (C (P t i0) / (cI * ν)) * (P t i1 - P t i0) ∧
    deriv (fun s => P s iN) t - C (P t iN) * deriv (fun s => X s iNm1) t =
      -(C (P t iN) / (cI * ν)) * (P t iN - P t iNm1))

/-- Unfolding characterization for `IsFreeFilmReducedODESolution`. -/
theorem isFreeFilmReducedODESolution_iff (N : ℕ) (ν cI T : ℝ) (C : ℝ → ℝ)
    (X P : ℝ → Fin (N + 1) → ℝ) :
    IsFreeFilmReducedODESolution N ν cI T C X P ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ k : Fin (N + 1),
        DifferentiableAt ℝ (fun s => X s k) t ∧ DifferentiableAt ℝ (fun s => P s k) t) ∧
      (∀ t ∈ Set.Ioo 0 T,
        deriv (fun s => X s 0) t = 0 ∧ deriv (fun s => X s ⟨N, Nat.lt_succ_self N⟩) t = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N),
        let iL : Fin (N + 1) := ⟨j - 1, by omega⟩
        let iC : Fin (N + 1) := ⟨j, by omega⟩
        let iR : Fin (N + 1) := ⟨j + 1, by omega⟩
        let vL := deriv (fun s => X s iL) t
        let vC := deriv (fun s => X s iC) t
        let vR := deriv (fun s => X s iR) t
        deriv (fun s => P s iC) t + C (P t iC) * (vR - vL) =
          (C (P t iC) / (cI * ν)) * (P t iR - 2 * P t iC + P t iL) ∧
        vR - 2 * vC + vL = (P t iR - P t iL) / (ν * cI)) ∧
      (∀ hN : 0 < N, ∀ t ∈ Set.Ioo 0 T,
        let i0 : Fin (N + 1) := 0
        let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
        let iNm1 : Fin (N + 1) := ⟨N - 1, by omega⟩
        let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
        deriv (fun s => P s i0) t + C (P t i0) * deriv (fun s => X s i1) t =
          (C (P t i0) / (cI * ν)) * (P t i1 - P t i0) ∧
        deriv (fun s => P s iN) t - C (P t iN) * deriv (fun s => X s iNm1) t =
          -(C (P t iN) / (cI * ν)) * (P t iN - P t iNm1)) :=
  Iff.rfl

/-- Classical solution predicate on $(0, T)$ for the $\beta \to 0$ intermediate-slip reduced
ODE system. -/
def IsIntermediateSlipReducedODESolution (N : ℕ) (σ cI T : ℝ) (C : ℝ → ℝ)
    (X P : ℝ → Fin (N + 1) → ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 T, ∀ k : Fin (N + 1),
    DifferentiableAt ℝ (fun s => X s k) t ∧ DifferentiableAt ℝ (fun s => P s k) t) ∧
  (∀ t ∈ Set.Ioo 0 T,
    deriv (fun s => X s 0) t = 0 ∧ deriv (fun s => X s ⟨N, Nat.lt_succ_self N⟩) t = 0) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N),
    let iL : Fin (N + 1) := ⟨j - 1, by omega⟩
    let iC : Fin (N + 1) := ⟨j, by omega⟩
    let iR : Fin (N + 1) := ⟨j + 1, by omega⟩
    let dL := interDropletDist σ (X t) (P t) ⟨j - 1, by omega⟩
    let dR := interDropletDist σ (X t) (P t) ⟨j, hjN⟩
    deriv (fun s => P s iC) t =
      C (P t iC) * ((P t iR - P t iC) / dR - (P t iC - P t iL) / dL) ∧
    deriv (fun s => X s iC) t = -(P t iC * Real.sqrt (3 * σ) * cI / 2) *
      ((P t iR - P t iC) / dR + (P t iC - P t iL) / dL)) ∧
  (∀ hN : 0 < N, ∀ t ∈ Set.Ioo 0 T,
    let i0 : Fin (N + 1) := 0
    let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
    let iNm1 : Fin (N + 1) := ⟨N - 1, by omega⟩
    let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    let d1 := interDropletDist σ (X t) (P t) ⟨0, hN⟩
    let dN := interDropletDist σ (X t) (P t) ⟨N - 1, by omega⟩
    deriv (fun s => P s i0) t = 2 * C (P t i0) * ((P t i1 - P t i0) / d1) ∧
    deriv (fun s => P s iN) t = -2 * C (P t iN) * ((P t iN - P t iNm1) / dN))

/-- Unfolding characterization for `IsIntermediateSlipReducedODESolution`. -/
theorem isIntermediateSlipReducedODESolution_iff (N : ℕ) (σ cI T : ℝ) (C : ℝ → ℝ)
    (X P : ℝ → Fin (N + 1) → ℝ) :
    IsIntermediateSlipReducedODESolution N σ cI T C X P ↔
      (∀ t ∈ Set.Ioo 0 T, ∀ k : Fin (N + 1),
        DifferentiableAt ℝ (fun s => X s k) t ∧ DifferentiableAt ℝ (fun s => P s k) t) ∧
      (∀ t ∈ Set.Ioo 0 T,
        deriv (fun s => X s 0) t = 0 ∧ deriv (fun s => X s ⟨N, Nat.lt_succ_self N⟩) t = 0) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjN : j < N),
        let iL : Fin (N + 1) := ⟨j - 1, by omega⟩
        let iC : Fin (N + 1) := ⟨j, by omega⟩
        let iR : Fin (N + 1) := ⟨j + 1, by omega⟩
        let dL := interDropletDist σ (X t) (P t) ⟨j - 1, by omega⟩
        let dR := interDropletDist σ (X t) (P t) ⟨j, hjN⟩
        deriv (fun s => P s iC) t =
          C (P t iC) * ((P t iR - P t iC) / dR - (P t iC - P t iL) / dL) ∧
        deriv (fun s => X s iC) t = -(P t iC * Real.sqrt (3 * σ) * cI / 2) *
          ((P t iR - P t iC) / dR + (P t iC - P t iL) / dL)) ∧
      (∀ hN : 0 < N, ∀ t ∈ Set.Ioo 0 T,
        let i0 : Fin (N + 1) := 0
        let i1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
        let iNm1 : Fin (N + 1) := ⟨N - 1, by omega⟩
        let iN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
        let d1 := interDropletDist σ (X t) (P t) ⟨0, hN⟩
        let dN := interDropletDist σ (X t) (P t) ⟨N - 1, by omega⟩
        deriv (fun s => P s i0) t = 2 * C (P t i0) * ((P t i1 - P t i0) / d1) ∧
        deriv (fun s => P s iN) t = -2 * C (P t iN) * ((P t iN - P t iNm1) / dN)) :=
  Iff.rfl

/-- Equal-pressure equilibrium witness for the strong-slip reduced ODE system. -/
theorem isReducedODESolution_const_eq_pressure {N : ℕ} {σ ν β cI T p : ℝ}
    {C : ℝ → ℝ} (X₀ : Fin (N + 1) → ℝ) :
    IsReducedODESolution N σ ν β cI T C (fun _ => X₀) (fun _ _ => p) := by
  rw [isReducedODESolution_iff]
  refine ⟨fun _ _ _ => ⟨differentiableAt_const _, differentiableAt_const _⟩,
    fun _ _ => ⟨deriv_const _ _, deriv_const _ _⟩, ?_, ?_⟩
  · intro _ _ j hj1 hjN
    simp [reducedODEXRHS_def, deriv_const]
  · intro _ _ _
    simp [deriv_const]

/-- Equal-pressure equilibrium witness for the free-film reduced ODE system. -/
theorem isFreeFilmReducedODESolution_const_eq_pressure {N : ℕ} {ν cI T p : ℝ}
    {C : ℝ → ℝ} (X₀ : Fin (N + 1) → ℝ) :
    IsFreeFilmReducedODESolution N ν cI T C (fun _ => X₀) (fun _ _ => p) := by
  rw [isFreeFilmReducedODESolution_iff]
  refine ⟨fun _ _ _ => ⟨differentiableAt_const _, differentiableAt_const _⟩,
    fun _ _ => ⟨deriv_const _ _, deriv_const _ _⟩, ?_, ?_⟩
  · intro _ _ j hj1 hjN
    simp only [deriv_const, sub_self, mul_zero, zero_add]
    constructor <;> ring
  · intro _ _ _
    simp [deriv_const]

/-- Equal-pressure equilibrium witness for the intermediate-slip reduced ODE system. -/
theorem isIntermediateSlipReducedODESolution_const_eq_pressure {N : ℕ} {σ cI T p : ℝ}
    {C : ℝ → ℝ} (X₀ : Fin (N + 1) → ℝ) :
    IsIntermediateSlipReducedODESolution N σ cI T C (fun _ => X₀) (fun _ _ => p) := by
  rw [isIntermediateSlipReducedODESolution_iff]
  refine ⟨fun _ _ _ => ⟨differentiableAt_const _, differentiableAt_const _⟩,
    fun _ _ => ⟨deriv_const _ _, deriv_const _ _⟩, ?_, ?_⟩
  · intro _ _ j hj1 hjN
    simp [deriv_const]
  · intro _ _ _
    simp [deriv_const]

/-- Exact $\beta \to +\infty$ limit of the strong-slip reduced ODE velocity right-hand side. -/
theorem tendsto_reducedODEXRHS_atTop
    {σ ν cI dLeft dRight PLeft PCenter PRight vLeft vCenter vRight : ℝ}
    (hσ : 0 < σ) (hν : ν ≠ 0) (hcI : cI ≠ 0) (hP : PCenter ≠ 0) :
    Tendsto
      (fun β => reducedODEXRHS σ ν β cI dLeft dRight PLeft PCenter PRight vLeft vCenter vRight)
      atTop
      (𝓝 (-(PRight - PLeft - cI * ν * (vRight + 2 * vCenter + vLeft)) / (4 * cI * ν))) := by
  have hsqrt : Real.sqrt (3 * σ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hpref : Tendsto
      (fun β => -(PCenter / (2 / (Real.sqrt (3 * σ) * β) + 2 * cI * ν * PCenter)))
      atTop (𝓝 (-(1 / (2 * cI * ν)))) := by
    have hinv1 : Tendsto (fun β : ℝ => 2 / (Real.sqrt (3 * σ) * β)) atTop (𝓝 0) := by
      have hmul : Tendsto (fun β : ℝ => Real.sqrt (3 * σ) * β) atTop atTop :=
        (tendsto_const_nhds_iff.mpr rfl).pos_mul_atTop (Real.sqrt_pos.mpr (by positivity))
          tendsto_id
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hmul
    have hden : Tendsto (fun β : ℝ => 2 / (Real.sqrt (3 * σ) * β) + 2 * cI * ν * PCenter)
        atTop (𝓝 (0 + 2 * cI * ν * PCenter)) := hinv1.add tendsto_const_nhds
    have hne : (0 + 2 * cI * ν * PCenter : ℝ) ≠ 0 := by
      rw [zero_add]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcI) hν) hP
    have hdiv := ((tendsto_const_nhds (x := PCenter)).div hden hne).neg
    convert hdiv using 2
    field_simp
    ring
  have hinv_d : ∀ d : ℝ, Tendsto (fun β : ℝ => d / (cI * ν * β) + 2) atTop (𝓝 2) := fun d => by
    have hzero : Tendsto (fun β : ℝ => d / (cI * ν * β)) atTop (𝓝 0) := by
      have hrewrite : (fun β : ℝ => d / (cI * ν * β)) = fun β : ℝ => (d / (cI * ν)) * β⁻¹ := by
        ext β
        ring
      rw [hrewrite]
      simpa using (tendsto_const_nhds (x := d / (cI * ν))).mul tendsto_inv_atTop_zero
    simpa using hzero.add tendsto_const_nhds
  have hsum : Tendsto
      (fun β =>
        ((PRight - PCenter) - cI * ν * (vRight + vCenter)) / (dRight / (cI * ν * β) + 2) +
        ((PCenter - PLeft) - cI * ν * (vCenter + vLeft)) / (dLeft / (cI * ν * β) + 2))
      atTop
      (𝓝 (((PRight - PCenter) - cI * ν * (vRight + vCenter)) / 2 +
        ((PCenter - PLeft) - cI * ν * (vCenter + vLeft)) / 2)) :=
    (tendsto_const_nhds.div (hinv_d dRight) two_ne_zero).add
      (tendsto_const_nhds.div (hinv_d dLeft) two_ne_zero)
  have hlim_eq :
      -(1 / (2 * cI * ν)) *
        (((PRight - PCenter) - cI * ν * (vRight + vCenter)) / 2 +
         ((PCenter - PLeft) - cI * ν * (vCenter + vLeft)) / 2) =
      -(PRight - PLeft - cI * ν * (vRight + 2 * vCenter + vLeft)) / (4 * cI * ν) := by
    field_simp
    ring
  rw [← hlim_eq]
  exact hpref.mul hsum

/-- Algebraic equivalence between the $\beta \to \infty$ fixed-point limit of `reducedODEXRHS` and
the tridiagonal free-film velocity relation
$v_{i+1} - 2 v_i + v_{i-1} = (P_{i+1} - P_{i-1}) / (\nu I)$. -/
theorem freeFilmLinearRelation_iff {ν cI PLeft PRight vLeft vCenter vRight : ℝ}
    (hν : ν ≠ 0) (hcI : cI ≠ 0) :
    vCenter = -(PRight - PLeft - cI * ν * (vRight + 2 * vCenter + vLeft)) / (4 * cI * ν) ↔
      vRight - 2 * vCenter + vLeft = (PRight - PLeft) / (ν * cI) := by
  have h4 : 4 * cI * ν ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcI) hν
  have hnc : ν * cI ≠ 0 := mul_ne_zero hν hcI
  constructor
  · intro h
    have hmul := congr_arg ((4 * cI * ν) * ·) h
    rw [mul_div_cancel₀ _ h4] at hmul
    exact eq_div_of_mul_eq hnc (by linarith)
  · intro h
    have hmul := congr_arg ((ν * cI) * ·) h
    rw [mul_div_cancel₀ _ hnc] at hmul
    exact eq_div_of_mul_eq h4 (by linarith)

end ReducedODEs

end Papers.arxiv_1207_1057

end
