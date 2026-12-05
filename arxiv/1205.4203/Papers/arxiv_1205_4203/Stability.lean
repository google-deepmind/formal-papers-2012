module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav S. Zub, "Orbitron. Part I. Stable
   orbital motion of magnetic dipole in the field of permanent magnets", arXiv:1205.4203 (v1),
   https://arxiv.org/abs/1205.4203. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1205_4203.QuadraticForm
public import PaperLib.Analysis.PDE.StabilityMultiSolitons.OrbitalStability
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Orbital Stability of the Orbitron Relative Equilibrium

This module completes the dynamical stability theory of Stanislav S. Zub,
*"Orbitron. Part I. Stable orbital motion of magnetic dipole in the field of permanent magnets"*
(`arXiv:1205.4203v1`, Subsections 4.2–4.7 and Section 5, `main.tex:506-902`) under standard Lean
axioms:

- **Energy–Casimir–Momentum Lyapunov functional**: `orbitronLyapunov12` and `orbitronLyapunov`
  augment the repaired efficiency function $\tilde{H}$ `(28)` with quadratic penalties in the
  conserved momentum and Casimir integrals $(j_3, C_1, C_2)$, preserving exact $SO(2)$
  (`Circle`) invariance and exact conservation along trajectories of `orbitronVec`.
- **Slice coercivity and tubular Lyapunov bounds**: combining the 9D integral-kernel decomposition
  `integralKernelVar_decomp`, symmetry-direction degeneracy
  `fderiv_snd_effHamiltonian_infGenEz12_eq_zero`, Hessian formula
  `fderiv_snd_effHamiltonian_allowableVarMap`, Finsler's lemma on the compact unit sphere of the
  11D orthogonal slice to $\xi_{e_z}(z_e)$, and Fermat stationarity of the `Circle` distance
  minimizer yields two-sided quadratic `Metric.infDist` bounds in a pole-free tube around
  `rotOrbit (suppPoint r0 p0 n0)` (`exists_orbitronLyapunov_tubular_bounds`).
- **Nonlinear orbital stability & global solutions**:
  - `orbitron_integralCurve_orbital_stability`: nonlinear two-sided orbital stability and pole
    avoidance for arbitrary integral curves of the unmodified `orbitronVec`.
  - `regOrbitronVec`, `exists_orbitron_orbitally_stable_flow`, and
    `exists_orbitron_global_stable_solution`: explicit `Real.smoothTransition` pole-and-ball
    regularization agreeing with `orbitronVec` on the `(h / 2)`-tube around the relative
    equilibrium orbit, generating a globally Lipschitz `Flow ℝ PhaseSpace` via
    `TauCeti.flowOfLipschitz` satisfying `Flow.IsTwoSidedSetOrbitallyStable` and
    `Flow.IsSetOrbitallyStable`, and producing global smooth solutions ($t \in \mathbb{R}$) of the
    unmodified `orbitronVec` for all nearby initial states.
  - `orbitron_orbital_stability_of_spin_bound` and `exists_stable_magnetic_orbital_motion`:
    direct instantiation from the geometric window `(49)` + spin lower bound `(60)` and physical
    realization on the Section 5 Nd-Fe-B permanent-magnet parameters.
-/

namespace Papers.arxiv_1205_4203

public section

open scoped Topology NNReal Matrix

/-! ### Augmented Energy–Casimir–Momentum Lyapunov functional -/

/-- Augmented Energy–Casimir–Momentum Lyapunov function on `Fin 12 → ℝ` around `suppPoint12`:
$$W_\mu(u) = (\tilde{H}(u) - \tilde{H}(z_e)) +
\frac{\mu}{2}\bigl((j_3(u) - j_3(z_e))^2 + (C_1(u) - C_1(z_e))^2 + (C_2(u) - C_2(z_e))^2\bigr).$$ -/
@[expose] noncomputable def orbitronLyapunov12
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) (u : Fin 12 → ℝ) : ℝ :=
  let ze := suppPoint12 r0 p0 n0
  (effHamiltonian M α h lam0 ω lam1 lam2 u - effHamiltonian M α h lam0 ω lam1 lam2 ze) +
    (μ / 2) * ((angularMomZ u - angularMomZ ze) ^ 2 +
      (casimirOne u - casimirOne ze) ^ 2 +
      (casimirTwo u - casimirTwo ze) ^ 2)

theorem orbitronLyapunov12_def
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) (u : Fin 12 → ℝ) :
    orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ u =
      (effHamiltonian M α h lam0 ω lam1 lam2 u -
          effHamiltonian M α h lam0 ω lam1 lam2 (suppPoint12 r0 p0 n0)) +
        (μ / 2) * ((angularMomZ u - angularMomZ (suppPoint12 r0 p0 n0)) ^ 2 +
          (casimirOne u - casimirOne (suppPoint12 r0 p0 n0)) ^ 2 +
          (casimirTwo u - casimirTwo (suppPoint12 r0 p0 n0)) ^ 2) := rfl

/-- Augmented Energy–Casimir–Momentum Lyapunov function on `PhaseSpace`. -/
@[expose] noncomputable def orbitronLyapunov
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) (z : PhaseSpace) : ℝ :=
  orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ
    (EuclideanSpace.equiv (Fin 12) ℝ z)

theorem orbitronLyapunov_def
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) (z : PhaseSpace) :
    orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ z =
      orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ
        (EuclideanSpace.equiv (Fin 12) ℝ z) := rfl

@[simp] theorem orbitronLyapunov12_suppPoint12
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) :
    orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ (suppPoint12 r0 p0 n0) = 0 := by
  simp [orbitronLyapunov12]

@[simp] theorem orbitronLyapunov_suppPoint
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) :
    orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ (suppPoint r0 p0 n0) = 0 := by
  simp [orbitronLyapunov]

theorem orbitronLyapunov_rotZPhase
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) (g : Circle) (z : PhaseSpace) :
    orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ (rotZPhase g z) =
      orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ z := by
  simp only [orbitronLyapunov_def, orbitronLyapunov12_def, effHamiltonian_rotZPhase,
    angularMomZ_rotZPhase, casimirOne_rotZPhase, casimirTwo_rotZPhase]

theorem orbitronLyapunov_eq_zero_of_mem_rotOrbit
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) {z : PhaseSpace}
    (hz : z ∈ rotOrbit (suppPoint r0 p0 n0)) :
    orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ z = 0 := by
  rcases hz with ⟨g, rfl⟩
  rw [orbitronLyapunov_rotZPhase, orbitronLyapunov_suppPoint]

theorem contDiffAt_orbitronLyapunov12
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) {u : Fin 12 → ℝ}
    (hu : AwayFromPoles h (xCoord u)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ) u := by
  let ze := suppPoint12 r0 p0 n0
  have heff := (contDiffAt_effHamiltonian M α h lam0 ω lam1 lam2 hu n).sub
    (contDiffAt_const (x := u) (c := effHamiltonian M α h lam0 ω lam1 lam2 ze))
  have hj := (((contDiff_angularMomZ n).contDiffAt (x := u)).sub
    (contDiffAt_const (x := u) (c := angularMomZ ze))).pow 2
  have hc1 := (((contDiff_casimirOne n).contDiffAt (x := u)).sub
    (contDiffAt_const (x := u) (c := casimirOne ze))).pow 2
  have hc2 := (((contDiff_casimirTwo n).contDiffAt (x := u)).sub
    (contDiffAt_const (x := u) (c := casimirTwo ze))).pow 2
  exact heff.add ((contDiffAt_const (x := u) (c := μ / 2)).mul ((hj.add hc1).add hc2))

theorem contDiffAt_orbitronLyapunov
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) {z : PhaseSpace}
    (hz : AwayFromPoles h (xVec z)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ) z := by
  have hu : AwayFromPoles h (xCoord (EuclideanSpace.equiv (Fin 12) ℝ z)) := hz
  exact (contDiffAt_orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ hu n).comp z
    (EuclideanSpace.equiv (Fin 12) ℝ).contDiff.contDiffAt

/-- Directional derivative of `orbitronLyapunov` along `orbitronVec` vanishes identically away from
the magnetic poles. -/
theorem fderiv_orbitronLyapunov_orbitronVec_eq_zero
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) {z : PhaseSpace}
    (hz : AwayFromPoles h (xVec z)) :
    fderiv ℝ (orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ) z
      (orbitronVec M α h lam0 z) = 0 := by
  let u := EuclideanSpace.equiv (Fin 12) ℝ z
  let v := orbitronVec12 M α h lam0 u
  have hu : AwayFromPoles h (xCoord u) := hz
  let γ : ℝ → Fin 12 → ℝ := fun s ↦ u + s • v
  have hγ0 : γ 0 = u := by simp [γ]
  have hγ_deriv : HasDerivAt γ (orbitronVec12 M α h lam0 (γ 0)) 0 := by
    rw [hγ0]
    exact ((hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv
      (by simp [v])
  have hreg0 : AwayFromPoles h (xCoord (γ 0)) := by rwa [hγ0]
  obtain ⟨hH, hC1, hC2, hj3⟩ := hasDerivAt_invariants_along_orbitron M α h lam0 hγ_deriv hreg0
  have heff : HasDerivAt (fun s ↦ effHamiltonian M α h lam0 ω lam1 lam2 (γ s) -
      effHamiltonian M α h lam0 ω lam1 lam2 (suppPoint12 r0 p0 n0)) 0 0 := by
    have h1 := ((hH.sub (hj3.const_mul ω)).add (hC1.const_mul lam1)).add (hC2.const_mul lam2)
    have h2 := h1.sub (hasDerivAt_const (0 : ℝ)
      (effHamiltonian M α h lam0 ω lam1 lam2 (suppPoint12 r0 p0 n0)))
    exact h2.congr_deriv (by ring)
  have hsq_j3 : HasDerivAt (fun s ↦ (angularMomZ (γ s) -
      angularMomZ (suppPoint12 r0 p0 n0)) ^ 2) 0 0 := by
    refine ((hj3.sub (hasDerivAt_const 0 _)).fun_pow 2).congr_deriv ?_
    ring
  have hsq_c1 : HasDerivAt (fun s ↦ (casimirOne (γ s) -
      casimirOne (suppPoint12 r0 p0 n0)) ^ 2) 0 0 := by
    refine ((hC1.sub (hasDerivAt_const 0 _)).fun_pow 2).congr_deriv ?_
    ring
  have hsq_c2 : HasDerivAt (fun s ↦ (casimirTwo (γ s) -
      casimirTwo (suppPoint12 r0 p0 n0)) ^ 2) 0 0 := by
    refine ((hC2.sub (hasDerivAt_const 0 _)).fun_pow 2).congr_deriv ?_
    ring
  have hW_γ : HasDerivAt
      (fun s ↦ orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ (γ s)) 0 0 := by
    refine (heff.add (((hsq_j3.add hsq_c1).add hsq_c2).const_mul (μ / 2))).congr_deriv ?_
    ring
  have hpath_z : HasDerivAt (fun s : ℝ ↦ z + s • orbitronVec M α h lam0 z)
      (orbitronVec M α h lam0 z) 0 :=
    ((hasDerivAt_const (0 : ℝ) z).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (orbitronVec M α h lam0 z))).congr_deriv (by simp)
  have hW_diff : DifferentiableAt ℝ
      (orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ)
      (z + (0 : ℝ) • orbitronVec M α h lam0 z) :=
    (contDiffAt_orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ
      (by simpa using hz) 1).differentiableAt one_ne_zero
  have hW_z := hW_diff.hasFDerivAt.comp_hasDerivAt 0 hpath_z
  simp only [zero_smul, add_zero] at hW_z
  change HasDerivAt (fun s ↦
    orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ (z + s • orbitronVec M α h lam0 z))
    _ 0 at hW_z
  have heq_fn : (fun s : ℝ ↦
      orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ (z + s • orbitronVec M α h lam0 z)) =
      fun s ↦ orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ (γ s) := by
    ext s
    rw [orbitronLyapunov_def, map_add, map_smul, orbitronVec_def,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [heq_fn] at hW_z
  exact hW_z.unique hW_γ

/-- Exact conservation of `orbitronLyapunov` along any `HasDerivAt` trajectory of `orbitronVec`
away from the magnetic poles. -/
theorem hasDerivAt_orbitronLyapunov_along_orbitron
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) {γ : ℝ → PhaseSpace} {t : ℝ}
    (hγ : HasDerivAt γ (orbitronVec M α h lam0 (γ t)) t)
    (hreg : AwayFromPoles h (xVec (γ t))) :
    HasDerivAt (fun s ↦ orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ (γ s)) 0 t := by
  have hdiff :=
    (contDiffAt_orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ hreg 1).differentiableAt
      one_ne_zero
  exact (hdiff.hasFDerivAt.comp_hasDerivAt t hγ).congr_deriv
    (fderiv_orbitronLyapunov_orbitronVec_eq_zero M α h lam0 ω lam1 lam2 r0 p0 n0 μ hreg)

/-! ### Tube geometry, `Circle` slice minimizer, and Finsler Hessian coercivity -/

/-- Every point on `rotOrbit (suppPoint r0 p0 n0)` lies in the symmetry plane $z = 0$ and has
norm equal to `‖suppPoint r0 p0 n0‖`. -/
private lemma xVec_two_eq_zero_of_mem_rotOrbit {r0 p0 n0 : ℝ} {w : PhaseSpace}
    (hw : w ∈ rotOrbit (suppPoint r0 p0 n0)) :
    xVec w 2 = 0 ∧ ‖w‖ = ‖suppPoint r0 p0 n0‖ := by
  rcases hw with ⟨g, rfl⟩
  refine ⟨?_, norm_rotZPhase g _⟩
  rw [xVec_rotZPhase, xVec_suppPoint]
  simp [e1_apply]

/-- Squared coordinate bound `|xVec z i|^2 ≤ ‖z‖^2` on `PhaseSpace`. -/
private lemma sq_xVec_le_norm_sq (z : PhaseSpace) (i : Fin 3) :
    xVec z i ^ 2 ≤ ‖z‖ ^ 2 := by
  have hx : xVec z ⬝ᵥ xVec z = xVec z 0 ^ 2 + xVec z 1 ^ 2 + xVec z 2 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]; ring
  rw [norm_sq_phaseSpace_eq, hx]
  have hp : 0 ≤ pVec z ⬝ᵥ pVec z := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (pVec z j)
  have hnu : 0 ≤ nuVec z ⬝ᵥ nuVec z := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (nuVec z j)
  have hn : 0 ≤ nVec z ⬝ᵥ nVec z := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (nVec z j)
  fin_cases i
  · change xVec z 0 ^ 2 ≤ _; nlinarith [sq_nonneg (xVec z 1), sq_nonneg (xVec z 2)]
  · change xVec z 1 ^ 2 ≤ _; nlinarith [sq_nonneg (xVec z 0), sq_nonneg (xVec z 2)]
  · change xVec z 2 ^ 2 ≤ _; nlinarith [sq_nonneg (xVec z 0), sq_nonneg (xVec z 1)]

/-- `Circle` slice lemma: for every `z : PhaseSpace`, there exists a group element `g : Circle`
minimizing distance to `suppPoint r0 p0 n0`, so that `‖rotZPhase g z - suppPoint r0 p0 n0‖`
equals `Metric.infDist z (rotOrbit (suppPoint r0 p0 n0))` and `rotZPhase g z - suppPoint r0 p0 n0`
is orthogonal to the symmetry tangent `infGenEz (suppPoint r0 p0 n0)`. -/
theorem exists_rotZPhase_slice_minimizer (r0 p0 n0 : ℝ) (z : PhaseSpace) :
    ∃ g : Circle,
      ‖rotZPhase g z - suppPoint r0 p0 n0‖ =
        Metric.infDist z (rotOrbit (suppPoint r0 p0 n0)) ∧
      inner ℝ (rotZPhase g z - suppPoint r0 p0 n0)
        (infGenEz (suppPoint r0 p0 n0)) = 0 := by
  let ze := suppPoint r0 p0 n0
  let f : Circle → ℝ := fun g ↦ ‖rotZPhase g z - ze‖
  have hf_cont : Continuous f := by
    refine continuous_norm.comp ?_
    exact (continuous_rotZPhase_uncurry.comp (continuous_id.prodMk continuous_const)).sub
      continuous_const
  obtain ⟨g₀, -, hg₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hdist_inv : ∀ g : Circle, ‖rotZPhase g z - ze‖ = dist z (rotZPhase g⁻¹ ze) := fun g ↦ by
    rw [← dist_eq_norm, ← dist_rotZPhase g⁻¹ (rotZPhase g z) ze, ← rotZPhase_mul,
      inv_mul_cancel, rotZPhase_one]
  have hinf_eq : ‖rotZPhase g₀ z - ze‖ = Metric.infDist z (rotOrbit ze) := by
    apply le_antisymm
    · refine (Metric.le_infDist ⟨ze, mem_rotOrbit_self ze⟩).mpr ?_
      rintro w ⟨k, rfl⟩
      calc ‖rotZPhase g₀ z - ze‖ = f g₀ := rfl
        _ ≤ f k⁻¹ := hg₀_min (Set.mem_univ k⁻¹)
        _ = dist z (rotZPhase (k⁻¹)⁻¹ ze) := hdist_inv k⁻¹
        _ = dist z (rotZPhase k ze) := by rw [inv_inv]
    · rw [hdist_inv g₀]
      exact Metric.infDist_le_dist_of_mem ⟨g₀⁻¹, rfl⟩
  let φ : ℝ → ℝ := fun θ ↦ ‖rotZPhase g₀ z - rotZPhase (Circle.exp θ) ze‖ ^ 2
  have hφ_min : IsLocalMin φ 0 := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    dsimp only [φ]
    rw [Circle.exp_zero, rotZPhase_one]
    have hle : ‖rotZPhase g₀ z - ze‖ ≤ ‖rotZPhase g₀ z - rotZPhase (Circle.exp θ) ze‖ := by
      have heq_norm : ‖rotZPhase g₀ z - rotZPhase (Circle.exp θ) ze‖ =
          f ((Circle.exp θ)⁻¹ * g₀) := by
        dsimp only [f]
        rw [← dist_eq_norm, ← dist_eq_norm,
          ← dist_rotZPhase (Circle.exp θ)⁻¹ (rotZPhase g₀ z) (rotZPhase (Circle.exp θ) ze),
          ← rotZPhase_mul, ← rotZPhase_mul, inv_mul_cancel, rotZPhase_one]
      rw [heq_norm]
      exact hg₀_min (Set.mem_univ _)
    nlinarith [norm_nonneg (rotZPhase g₀ z - ze),
      norm_nonneg (rotZPhase g₀ z - rotZPhase (Circle.exp θ) ze)]
  have hcurve_deriv : HasDerivAt (fun θ : ℝ ↦ rotZPhase g₀ z - rotZPhase (Circle.exp θ) ze)
      (-infGenEz ze) 0 := by
    have hp := (hasDerivAt_const (0 : ℝ) (rotZPhase g₀ z)).sub (hasDerivAt_rotZPhase_exp ze 0)
    exact hp.congr_deriv (by simp)
  have hφ_deriv : HasDerivAt φ (2 * inner ℝ (rotZPhase g₀ z - ze) (-infGenEz ze)) 0 := by
    have hd := hcurve_deriv.norm_sq
    simpa only [φ, Circle.exp_zero, rotZPhase_one] using hd
  have hzero := hφ_min.hasDerivAt_eq_zero hφ_deriv
  rw [inner_neg_right] at hzero
  exact ⟨g₀, hinf_eq, by linarith⟩

/-- On the closed `(h / 2)`-tube (`h > 0`) around `rotOrbit (suppPoint r0 p0 n0)`, every point `z`
has `|xVec z 2| ≤ h / 2`, squared distance at least `h^2 / 4` from both poles `± h • e3`,
`AwayFromPoles h (xVec z)`, and `‖z‖ ≤ ‖suppPoint r0 p0 n0‖ + h / 2`. -/
theorem tube_awayFromPoles_and_pole_dist
    {h : ℝ} (hh : 0 < h) (r0 p0 n0 : ℝ) {z : PhaseSpace}
    (hz : Metric.infDist z (rotOrbit (suppPoint r0 p0 n0)) ≤ h / 2) :
    (xVec z - h • e3) ⬝ᵥ (xVec z - h • e3) ≥ h ^ 2 / 4 ∧
    (xVec z - (-h) • e3) ⬝ᵥ (xVec z - (-h) • e3) ≥ h ^ 2 / 4 ∧
    AwayFromPoles h (xVec z) ∧
    ‖z‖ ≤ ‖suppPoint r0 p0 n0‖ + h / 2 := by
  obtain ⟨g, hg_norm, -⟩ := exists_rotZPhase_slice_minimizer r0 p0 n0 z
  let w := rotZPhase g⁻¹ (suppPoint r0 p0 n0)
  have hw_mem : w ∈ rotOrbit (suppPoint r0 p0 n0) := ⟨g⁻¹, rfl⟩
  have hw_props := xVec_two_eq_zero_of_mem_rotOrbit hw_mem
  have hdist_zw : ‖z - w‖ = Metric.infDist z (rotOrbit (suppPoint r0 p0 n0)) := by
    rw [← hg_norm, ← dist_eq_norm, ← dist_eq_norm,
      ← dist_rotZPhase g z w, show rotZPhase g w = suppPoint r0 p0 n0 by
        dsimp [w]; rw [← rotZPhase_mul, mul_inv_cancel, rotZPhase_one]]
  have hzw_le : ‖z - w‖ ≤ h / 2 := hdist_zw.trans_le hz
  have hx2_sq : xVec z 2 ^ 2 ≤ (h / 2) ^ 2 := by
    have h1 := sq_xVec_le_norm_sq (z - w) 2
    have hx_sub : xVec (z - w) 2 = xVec z 2 := by
      rw [map_sub, Pi.sub_apply, hw_props.1, sub_zero]
    rw [hx_sub] at h1
    have h2 : ‖z - w‖ ^ 2 ≤ (h / 2) ^ 2 := by
      nlinarith [norm_nonneg (z - w)]
    exact h1.trans h2
  have hx2_abs : |xVec z 2| ≤ h / 2 := by
    have h1 : |xVec z 2| ^ 2 ≤ (h / 2) ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (xVec z 2)]
  rw [abs_le] at hx2_abs
  have hd_pos : (xVec z - h • e3) ⬝ᵥ (xVec z - h • e3) ≥ h ^ 2 / 4 := by
    have hsum : (xVec z - h • e3) ⬝ᵥ (xVec z - h • e3) =
        xVec z 0 ^ 2 + xVec z 1 ^ 2 + (xVec z 2 - h) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e3_apply]
      norm_num; ring
    rw [hsum]
    have hsq_z : (h / 2) ^ 2 ≤ (xVec z 2 - h) ^ 2 := by nlinarith [hx2_abs.2]
    nlinarith [sq_nonneg (xVec z 0), sq_nonneg (xVec z 1)]
  have hd_neg : (xVec z - (-h) • e3) ⬝ᵥ (xVec z - (-h) • e3) ≥ h ^ 2 / 4 := by
    have hsum : (xVec z - (-h) • e3) ⬝ᵥ (xVec z - (-h) • e3) =
        xVec z 0 ^ 2 + xVec z 1 ^ 2 + (xVec z 2 + h) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e3_apply]
      norm_num; ring
    rw [hsum]
    have hsq_z : (h / 2) ^ 2 ≤ (xVec z 2 + h) ^ 2 := by nlinarith [hx2_abs.1]
    nlinarith [sq_nonneg (xVec z 0), sq_nonneg (xVec z 1)]
  have haway : AwayFromPoles h (xVec z) := by
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [h1] at hd_pos
      have : (0 : ℝ) ≥ h ^ 2 / 4 := by simpa using hd_pos
      nlinarith [sq_pos_of_pos hh]
    · rw [h2] at hd_neg
      have : (0 : ℝ) ≥ h ^ 2 / 4 := by simpa using hd_neg
      nlinarith [sq_pos_of_pos hh]
  have hnorm_le : ‖z‖ ≤ ‖suppPoint r0 p0 n0‖ + h / 2 := by
    calc ‖z‖ = ‖w + (z - w)‖ := by abel_nf
      _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le w (z - w)
      _ ≤ ‖suppPoint r0 p0 n0‖ + h / 2 := by linarith [hw_props.2]
  exact ⟨hd_pos, hd_neg, haway, hnorm_le⟩

private lemma snd_fderiv_self_phaseSpace
    {F : PhaseSpace → ℝ} {z0 : PhaseSpace}
    (hF_nhds : ∀ᶠ y in nhds z0, DifferentiableAt ℝ F y)
    (hF2 : ContDiffAt ℝ 2 F z0) (v : PhaseSpace) :
    fderiv ℝ (fderiv ℝ F) z0 v v = deriv (deriv (fun t : ℝ ↦ F (z0 + t • v))) 0 := by
  let γ : ℝ → PhaseSpace := fun t ↦ z0 + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = z0 := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦
    ((hasDerivAt_const t z0).add ((hasDerivAt_id t).smul_const v)).congr_deriv (by simp)
  have hev : deriv (fun t : ℝ ↦ F (γ t)) =ᶠ[nhds 0] fun t ↦ fderiv ℝ F (γ t) v := by
    have hmem : {t : ℝ | DifferentiableAt ℝ F (γ t)} ∈ nhds 0 := by
      have hc : ContinuousAt γ 0 := hγ_cont.continuousAt
      rw [ContinuousAt, hγ0] at hc
      exact hc hF_nhds
    exact Filter.eventually_of_mem hmem fun t ht ↦
      (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) z0 :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hF'_at : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z0) (γ 0) := by
    simpa only [hγ0] using hF'_diff.hasFDerivAt
  have heval_clm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ 0) hF'_at
  have h2 := (heval_clm.comp_hasDerivAt 0 (hγ_deriv 0)).congr_of_eventuallyEq hev
  exact h2.deriv.symm

private lemma deriv_deriv_sq_sub_self {I : (Fin 12 → ℝ) → ℝ}
    (hI : ContDiff ℝ 2 I) (ze w : Fin 12 → ℝ) :
    HasDerivAt (deriv (fun t : ℝ ↦ (I (ze + t • w) - I ze) ^ 2))
      (2 * (fderiv ℝ I ze w) ^ 2) 0 := by
  let φ : ℝ → ℝ := fun t ↦ I (ze + t • w) - I ze
  have hγ : ContDiff ℝ 2 (fun t : ℝ ↦ ze + t • w) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_c2 : ContDiff ℝ 2 φ := (hI.comp hγ).sub contDiff_const
  have hγ_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ze + s • w) w t := fun t ↦
    ((hasDerivAt_const t ze).add ((hasDerivAt_id t).smul_const w)).congr_deriv (by simp)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ I (ze + t • w) w) t := fun t ↦ by
    have hd := (hI.differentiable (by norm_num) (ze + t • w)).hasFDerivAt.comp_hasDerivAt t
      (hγ_deriv t)
    exact (hd.sub (hasDerivAt_const t (I ze))).congr_deriv (by ring)
  have hd_sq : deriv (fun t : ℝ ↦ φ t ^ 2) = fun t ↦ 2 * φ t * deriv φ t := by
    ext t
    have h1 := ((hφ_deriv t).fun_pow 2)
    rw [h1.deriv, (hφ_deriv t).deriv]
    ring
  rw [show (fun t : ℝ ↦ (I (ze + t • w) - I ze) ^ 2) = fun t ↦ φ t ^ 2 from rfl, hd_sq]
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) 0 := by
    have hφ_c2' : ContDiff ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) φ := by simpa using hφ_c2
    exact ((contDiff_succ_iff_deriv.mp hφ_c2').2.2).differentiable one_ne_zero 0
  have hprod := (((hφ_deriv 0).const_mul 2).fun_mul hφ'_diff.hasDerivAt)
  refine hprod.congr_deriv ?_
  have hφ0 : φ 0 = 0 := by simp [φ]
  rw [hφ0, (hφ_deriv 0).deriv, zero_smul, add_zero]
  ring

/-- First Fréchet derivative of `orbitronLyapunov` at `suppPoint r0 p0 n0` vanishes at any
critical relative equilibrium. -/
theorem fderiv_orbitronLyapunov_suppPoint_eq_zero
    {h : ℝ} (hh : h ≠ 0) (M α lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ)
    (hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0) :
    fderiv ℝ (orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ) (suppPoint r0 p0 n0) = 0 := by
  let ze := suppPoint12 r0 p0 n0
  have hze_reg : AwayFromPoles h (xCoord ze) := awayFromPoles_suppPoint12 hh r0 p0 n0
  have heff : HasFDerivAt
      (fun u ↦ effHamiltonian M α h lam0 ω lam1 lam2 u - effHamiltonian M α h lam0 ω lam1 lam2 ze)
      (0 : (Fin 12 → ℝ) →L[ℝ] ℝ) ze := by
    have hd := (contDiffAt_effHamiltonian M α h lam0 ω lam1 lam2 hze_reg 1).differentiableAt
      one_ne_zero
    exact (hd.hasFDerivAt.sub (hasFDerivAt_const
      (effHamiltonian M α h lam0 ω lam1 lam2 ze) ze)).congr_fderiv (by rw [hcrit, sub_zero])
  have hsq1 : HasFDerivAt (fun u ↦ (angularMomZ u - angularMomZ ze) ^ 2)
      (0 : (Fin 12 → ℝ) →L[ℝ] ℝ) ze := by
    have hd := ((contDiff_angularMomZ 1).differentiable one_ne_zero ze).hasFDerivAt.sub
      (hasFDerivAt_const (angularMomZ ze) ze)
    exact (hd.pow 2).congr_fderiv (by simp)
  have hsq2 : HasFDerivAt (fun u ↦ (casimirOne u - casimirOne ze) ^ 2)
      (0 : (Fin 12 → ℝ) →L[ℝ] ℝ) ze := by
    have hd := ((contDiff_casimirOne 1).differentiable one_ne_zero ze).hasFDerivAt.sub
      (hasFDerivAt_const (casimirOne ze) ze)
    exact (hd.pow 2).congr_fderiv (by simp)
  have hsq3 : HasFDerivAt (fun u ↦ (casimirTwo u - casimirTwo ze) ^ 2)
      (0 : (Fin 12 → ℝ) →L[ℝ] ℝ) ze := by
    have hd := ((contDiff_casimirTwo 1).differentiable one_ne_zero ze).hasFDerivAt.sub
      (hasFDerivAt_const (casimirTwo ze) ze)
    exact (hd.pow 2).congr_fderiv (by simp)
  have hW12 : HasFDerivAt (orbitronLyapunov12 M α h lam0 ω lam1 lam2 r0 p0 n0 μ)
      (0 : (Fin 12 → ℝ) →L[ℝ] ℝ) ze :=
    (heff.add (((hsq1.add hsq2).add hsq3).const_mul (μ / 2))).congr_fderiv (by simp)
  have hze_eq : EuclideanSpace.equiv (Fin 12) ℝ (suppPoint r0 p0 n0) = ze :=
    equiv_suppPoint r0 p0 n0
  have hW : HasFDerivAt (orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ)
      (0 : PhaseSpace →L[ℝ] ℝ) (suppPoint r0 p0 n0) :=
    ((hze_eq ▸ hW12).comp (suppPoint r0 p0 n0)
      (EuclideanSpace.equiv (Fin 12) ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.zero_comp _)
  exact hW.fderiv

/-- Explicit Hessian quadratic form of `orbitronLyapunov` at `suppPoint r0 p0 n0`. -/
theorem fderiv_snd_orbitronLyapunov_suppPoint_self
    {h : ℝ} (hh : h ≠ 0) (M α lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) (v : PhaseSpace) :
    let ze := suppPoint12 r0 p0 n0
    let w := EuclideanSpace.equiv (Fin 12) ℝ v
    fderiv ℝ (fderiv ℝ (orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ))
        (suppPoint r0 p0 n0) v v =
      fderiv ℝ (fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2)) ze w w +
        μ * ((fderiv ℝ angularMomZ ze w) ^ 2 +
          (fderiv ℝ casimirOne ze w) ^ 2 +
          (fderiv ℝ casimirTwo ze w) ^ 2) := by
  intro ze w
  let W := orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ
  let F := effHamiltonian M α h lam0 ω lam1 lam2
  have hopen_z : IsOpen {y : PhaseSpace | AwayFromPoles h (xVec y)} :=
    (isOpen_awayFromPoles h).preimage xVec.continuous
  have hz_reg : AwayFromPoles h (xVec (suppPoint r0 p0 n0)) :=
    awayFromPoles_suppPoint12 hh r0 p0 n0
  have hW_nhds : ∀ᶠ y in nhds (suppPoint r0 p0 n0), DifferentiableAt ℝ W y :=
    Filter.eventually_of_mem (hopen_z.mem_nhds hz_reg) fun y hy ↦
      (contDiffAt_orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ hy 1).differentiableAt
        one_ne_zero
  have hW2 : ContDiffAt ℝ 2 W (suppPoint r0 p0 n0) :=
    contDiffAt_orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ hz_reg 2
  rw [snd_fderiv_self_phaseSpace hW_nhds hW2 v]
  have hF_nhds : ∀ᶠ u in nhds ze, DifferentiableAt ℝ F u := by
    have hopen_u : IsOpen {u : Fin 12 → ℝ | AwayFromPoles h (xCoord u)} :=
      (isOpen_awayFromPoles h).preimage xCoord.continuous
    exact Filter.eventually_of_mem (hopen_u.mem_nhds (awayFromPoles_suppPoint12 hh r0 p0 n0))
      fun u hu ↦ (contDiffAt_effHamiltonian M α h lam0 ω lam1 lam2 hu 1).differentiableAt
        one_ne_zero
  have hF2 : ContDiffAt ℝ 2 F ze :=
    contDiffAt_effHamiltonian M α h lam0 ω lam1 lam2 (awayFromPoles_suppPoint12 hh r0 p0 n0) 2
  have hF_hd2 : HasDerivAt (deriv (fun t : ℝ ↦ F (ze + t • w) - F ze))
      (fderiv ℝ (fderiv ℝ F) ze w w) 0 := by
    let γ : ℝ → Fin 12 → ℝ := fun t ↦ ze + t • w
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = ze := by simp [γ]
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦
      ((hasDerivAt_const t ze).add ((hasDerivAt_id t).smul_const w)).congr_deriv (by simp)
    have hev : deriv (fun t : ℝ ↦ F (γ t) - F ze) =ᶠ[nhds 0] fun t ↦ fderiv ℝ F (γ t) w := by
      have hmem : {t : ℝ | DifferentiableAt ℝ F (γ t)} ∈ nhds 0 := by
        have hc : ContinuousAt γ 0 := hγ_cont.continuousAt
        rw [ContinuousAt, hγ0] at hc
        exact hc hF_nhds
      refine Filter.eventually_of_mem hmem fun t ht ↦ ?_
      have hd := (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).sub (hasDerivAt_const t (F ze))
      exact (hd.congr_deriv (sub_zero _)).deriv
    have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) ze :=
      (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hF'_at : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) ze) (γ 0) := by
      simpa only [hγ0] using hF'_diff.hasFDerivAt
    have heval_clm := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (γ 0) hF'_at
    exact (heval_clm.comp_hasDerivAt 0 (hγ_deriv 0)).congr_of_eventuallyEq hev
  have hj_hd2 := deriv_deriv_sq_sub_self (contDiff_angularMomZ 2) ze w
  have hc1_hd2 := deriv_deriv_sq_sub_self (contDiff_casimirOne 2) ze w
  have hc2_hd2 := deriv_deriv_sq_sub_self (contDiff_casimirTwo 2) ze w
  have hline : (fun t : ℝ ↦ W (suppPoint r0 p0 n0 + t • v)) =
      fun t ↦ (F (ze + t • w) - F ze) +
        (μ / 2) * ((angularMomZ (ze + t • w) - angularMomZ ze) ^ 2 +
          (casimirOne (ze + t • w) - casimirOne ze) ^ 2 +
          (casimirTwo (ze + t • w) - casimirTwo ze) ^ 2) := by
    ext t
    simp [W, orbitronLyapunov_def, orbitronLyapunov12_def, ze, w, F]
  rw [hline]
  have hd1_ev : deriv (fun t : ℝ ↦ (F (ze + t • w) - F ze) +
        (μ / 2) * ((angularMomZ (ze + t • w) - angularMomZ ze) ^ 2 +
          (casimirOne (ze + t • w) - casimirOne ze) ^ 2 +
          (casimirTwo (ze + t • w) - casimirTwo ze) ^ 2)) =ᶠ[nhds 0]
      fun t ↦ deriv (fun s ↦ F (ze + s • w) - F ze) t +
        (μ / 2) * (deriv (fun s ↦ (angularMomZ (ze + s • w) - angularMomZ ze) ^ 2) t +
          deriv (fun s ↦ (casimirOne (ze + s • w) - casimirOne ze) ^ 2) t +
          deriv (fun s ↦ (casimirTwo (ze + s • w) - casimirTwo ze) ^ 2) t) := by
    let γ : ℝ → Fin 12 → ℝ := fun t ↦ ze + t • w
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hmem : {t : ℝ | DifferentiableAt ℝ F (γ t)} ∈ nhds 0 := by
      have hc : ContinuousAt γ 0 := hγ_cont.continuousAt
      rw [ContinuousAt, show γ 0 = ze by simp [γ]] at hc
      exact hc hF_nhds
    refine Filter.eventually_of_mem hmem fun t ht ↦ ?_
    have hγ_d : DifferentiableAt ℝ γ t :=
      (differentiableAt_const ze).add (differentiableAt_id.smul_const w)
    have hdF : DifferentiableAt ℝ (fun s ↦ F (ze + s • w) - F ze) t :=
      (ht.comp t hγ_d).fun_sub (differentiableAt_const _)
    have hdj : DifferentiableAt ℝ (fun s ↦ (angularMomZ (ze + s • w) - angularMomZ ze) ^ 2) t :=
      ((((contDiff_angularMomZ 1).differentiable one_ne_zero _).comp t hγ_d).fun_sub
        (differentiableAt_const _)).fun_pow 2
    have hdc1 : DifferentiableAt ℝ (fun s ↦ (casimirOne (ze + s • w) - casimirOne ze) ^ 2) t :=
      ((((contDiff_casimirOne 1).differentiable one_ne_zero _).comp t hγ_d).fun_sub
        (differentiableAt_const _)).fun_pow 2
    have hdc2 : DifferentiableAt ℝ (fun s ↦ (casimirTwo (ze + s • w) - casimirTwo ze) ^ 2) t :=
      ((((contDiff_casimirTwo 1).differentiable one_ne_zero _).comp t hγ_d).fun_sub
        (differentiableAt_const _)).fun_pow 2
    exact (hdF.hasDerivAt.add
      (((hdj.hasDerivAt.add hdc1.hasDerivAt).add hdc2.hasDerivAt).const_mul (μ / 2))).deriv
  have hsum_hd2 := (hF_hd2.add (((hj_hd2.add hc1_hd2).add hc2_hd2).const_mul
    (μ / 2))).congr_of_eventuallyEq hd1_ev
  rw [hsum_hd2.deriv]
  ring

/-- **Tubular Quadratic Coercivity and Upper Bound Theorem**:
At any critical relative equilibrium (`dH̃|_{z_e} = 0`) with positive-definite basic quadratic form
`basicQuadMatrix`, there exist a penalty weight `μ > 0`, a pole-free tube radius
`0 < r_tube ≤ h / 2`, and constants `0 < c_low`, `0 < c_high` such that on the `r_tube`-tube around
`rotOrbit (suppPoint r0 p0 n0)`, `orbitronLyapunov` is smooth, avoids both poles, and satisfies
$$c_{\mathrm{low}} \, \mathrm{infDist}(z, \mathcal{O})^2 \le W_\mu(z) \le
c_{\mathrm{high}} \, \mathrm{infDist}(z, \mathcal{O})^2.$$ -/
theorem exists_orbitronLyapunov_tubular_bounds
    {M α h lam0 ω lam1 lam2 r0 p0 n0 : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hh : 0 < h) (hlam0 : 0 < lam0) (hr0 : 0 < r0)
    (hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0)
    (hPD : (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef) :
    ∃ (μ r_tube c_low c_high : ℝ),
      0 < μ ∧ 0 < r_tube ∧ r_tube ≤ h / 2 ∧ 0 < c_low ∧ 0 < c_high ∧
      ∀ z : PhaseSpace,
        Metric.infDist z (rotOrbit (suppPoint r0 p0 n0)) ≤ r_tube →
          AwayFromPoles h (xVec z) ∧
          c_low * Metric.infDist z (rotOrbit (suppPoint r0 p0 n0)) ^ 2 ≤
            orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ z ∧
          orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ z ≤
            c_high * Metric.infDist z (rotOrbit (suppPoint r0 p0 n0)) ^ 2 := by
  let _ := hα
  let ze12 := suppPoint12 r0 p0 n0
  let ze := suppPoint r0 p0 n0
  have hmult := (fderiv_effHamiltonian_eq_zero_iff hM.ne' hh.ne' hr0 α lam0 ω lam1 lam2 p0 n0).mp
    hcrit
  have hp0_eq : p0 = M * ω * r0 := by
    have h1 := hmult.1
    field_simp [hM.ne'] at h1
    linarith
  have h34 := (freq_sq_eq_of_lagrangeMultipliers hM.ne' hr0 hmult.1 hmult.2.1).2
  have hK_pos : 0 < dipoleCouplingK h lam0 r0 := dipoleCouplingK_pos hh hlam0 r0
  have hR_pos : 0 < suppPoleDist r0 h := suppPoleDist_pos (by positivity)
  have hω_ne : ω ≠ 0 := by
    intro hω0
    rw [hω0] at h34
    have : (0 : ℝ) < 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2 := by positivity
    linarith
  have hp0_ne : p0 ≠ 0 := by
    rw [hp0_eq]
    exact mul_ne_zero (mul_ne_zero hM.ne' hω_ne) hr0.ne'
  -- Step 1: Finsler's lemma on the compact unit sphere of the 11D orthogonal slice `S_⊥`
  let S_perp : Set PhaseSpace := {w : PhaseSpace | inner ℝ w (infGenEz ze) = 0}
  let K_sph : Set PhaseSpace := Metric.sphere (0 : PhaseSpace) 1 ∩ S_perp
  have hK_sph_compact : IsCompact K_sph := by
    refine (isCompact_sphere (0 : PhaseSpace) 1).inter_right ?_
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  let w_wit : PhaseSpace := mkPhaseSpace 0 0 e1 0
  have hw_wit_mem : w_wit ∈ K_sph := by
    refine ⟨?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      have hsq : ‖w_wit‖ ^ 2 = 1 := by
        rw [norm_sq_phaseSpace_eq]
        simp only [w_wit, xVec_mkPhaseSpace, pVec_mkPhaseSpace, nuVec_mkPhaseSpace,
          nVec_mkPhaseSpace, dotProduct, Fin.sum_univ_three, Pi.zero_apply, e1_apply,
          Fin.isValue, ↓reduceIte]
        norm_num
      nlinarith [norm_nonneg w_wit]
    · change inner ℝ w_wit (infGenEz ze) = 0
      rw [infGenEz_suppPoint, inner_phaseSpace_eq]
      simp only [w_wit, xVec_mkPhaseSpace, pVec_mkPhaseSpace, nuVec_mkPhaseSpace,
        nVec_mkPhaseSpace, dotProduct, Fin.sum_univ_three, Pi.zero_apply, mul_zero, zero_mul]
      norm_num
  let H2_eff := fderiv ℝ (fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2)) ze12
  let eqv := (EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap
  let A : PhaseSpace → ℝ := fun w ↦ H2_eff (eqv w) (eqv w)
  let B : PhaseSpace → ℝ := fun w ↦
    (fderiv ℝ angularMomZ ze12 (eqv w)) ^ 2 +
      (fderiv ℝ casimirOne ze12 (eqv w)) ^ 2 +
      (fderiv ℝ casimirTwo ze12 (eqv w)) ^ 2
  have hA_cont : Continuous A := by
    dsimp [A]
    exact (ContinuousLinearMap.apply ℝ ℝ (0 : Fin 12 → ℝ) |>.continuous |> fun _ ↦
      ((isBoundedBilinearMap_apply.continuous.comp
        ((H2_eff.continuous.comp eqv.continuous).prodMk eqv.continuous))))
  have hB_cont : Continuous B := by
    dsimp [B]
    have c1 := ((fderiv ℝ angularMomZ ze12).continuous.comp eqv.continuous).pow 2
    have c2 := ((fderiv ℝ casimirOne ze12).continuous.comp eqv.continuous).pow 2
    have c3 := ((fderiv ℝ casimirTwo ze12).continuous.comp eqv.continuous).pow 2
    exact (c1.add c2).add c3
  have hB_nonneg : ∀ w : PhaseSpace, 0 ≤ B w := fun w ↦ by dsimp [B]; positivity
  have hAB_pos_on_ker : ∀ w ∈ K_sph, B w = 0 → 0 < A w := fun w ⟨hw_norm, hw_orth⟩ hBw ↦ by
    rw [mem_sphere_zero_iff_norm] at hw_norm
    let jv := fderiv ℝ angularMomZ ze12 (eqv w)
    let c1v := fderiv ℝ casimirOne ze12 (eqv w)
    let c2v := fderiv ℝ casimirTwo ze12 (eqv w)
    change jv ^ 2 + c1v ^ 2 + c2v ^ 2 = 0 at hBw
    have hj0 : jv = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg jv, sq_nonneg c1v, sq_nonneg c2v])
    have hc1_0 : c1v = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg jv, sq_nonneg c1v, sq_nonneg c2v])
    have hc2_0 : c2v = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg jv, sq_nonneg c1v, sq_nonneg c2v])
    have hker : IsIntegralKernelVar r0 p0 (eqv w) :=
      (isIntegralKernelVar_iff_fderiv_eq_zero hr0.ne' p0 n0 (eqv w)).mp ⟨hj0, hc1_0, hc2_0⟩
    obtain ⟨⟨c, η⟩, hdecomp, -⟩ := integralKernelVar_decomp hr0.ne' hp0_ne n0 hker
    dsimp only at hdecomp
    have hη_ne : η ≠ 0 := by
      intro hη0
      rw [hη0, map_zero, add_zero] at hdecomp
      have hw_eq : w = c • infGenEz ze := by
        apply (EuclideanSpace.equiv (Fin 12) ℝ).injective
        change eqv w = eqv (c • infGenEz ze)
        rw [hdecomp, map_smul, infGenEz_suppPoint, infGenEz12_suppPoint12]
        rfl
      have horth_c : c * inner ℝ (infGenEz ze) (infGenEz ze) = 0 := by
        have h0 : inner ℝ w (infGenEz ze) = 0 := hw_orth
        rwa [hw_eq, real_inner_smul_left] at h0
      have hgen_pos : 0 < inner ℝ (infGenEz ze) (infGenEz ze) := by
        have hval : inner ℝ (infGenEz ze) (infGenEz ze) = r0 ^ 2 + p0 ^ 2 := by
          rw [real_inner_self_eq_norm_sq, infGenEz_suppPoint, norm_sq_phaseSpace_eq]
          simp only [xVec_mkPhaseSpace, pVec_mkPhaseSpace, nuVec_mkPhaseSpace, nVec_mkPhaseSpace,
            dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            e1_apply, e2_apply]
          norm_num; ring
        rw [hval]
        positivity
      have hc0 : c = 0 := (mul_eq_zero.mp horth_c).resolve_right hgen_pos.ne'
      rw [hc0, zero_smul] at hw_eq
      rw [hw_eq, norm_zero] at hw_norm
      norm_num at hw_norm
    have hA_eq : A w = star η ⬝ᵥ (basicQuadMatrix M α h lam0 ω lam1 lam2 r0 *ᵥ η) := by
      simp only [A, H2_eff, hdecomp, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      have hdeg1 := fderiv_snd_effHamiltonian_infGenEz12_eq_zero hh.ne' hr0
        M α lam0 ω lam1 lam2 p0 n0 hcrit (infGenEz12 ze12)
      have hdeg2 := fderiv_snd_effHamiltonian_infGenEz12_eq_zero hh.ne' hr0
        M α lam0 ω lam1 lam2 p0 n0 hcrit (allowableVarMap r0 p0 η)
      rw [hdeg1.1, hdeg2.1, hdeg2.2,
        fderiv_snd_effHamiltonian_allowableVarMap hM.ne' hh.ne' hr0 α lam0 ω lam1 lam2 p0 n0
          hp0_eq η η, star_trivial]
      ring
    rw [hA_eq]
    exact hPD.dotProduct_mulVec_pos hη_ne
  let K_bad : Set PhaseSpace := K_sph ∩ {w | A w ≤ 0}
  have hK_bad_compact : IsCompact K_bad :=
    hK_sph_compact.inter_right (isClosed_le hA_cont continuous_const)
  have hex_μ : ∃ μ > 0, ∀ w ∈ K_sph, 0 < A w + μ * B w := by
    rcases K_bad.eq_empty_or_nonempty with hempty | hne_bad
    · refine ⟨1, zero_lt_one, fun w hw ↦ ?_⟩
      have hA_pos : 0 < A w := by
        by_contra! hle
        have : w ∈ K_bad := ⟨hw, hle⟩
        rw [hempty] at this
        exact this
      linarith [hB_nonneg w]
    · obtain ⟨wB, hwB_mem, hwB_min⟩ := hK_bad_compact.exists_isMinOn hne_bad hB_cont.continuousOn
      obtain ⟨wA, hwA_mem, hwA_min⟩ := hK_bad_compact.exists_isMinOn hne_bad hA_cont.continuousOn
      have hb_pos : 0 < B wB := by
        rcases eq_or_lt_of_le (hB_nonneg wB) with hb0 | hlt
        · exact absurd (hAB_pos_on_ker wB hwB_mem.1 hb0.symm) (not_lt.mpr hwB_mem.2)
        · exact hlt
      let μ : ℝ := max 1 ((1 - A wA) / B wB)
      have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨μ, hμ_pos, fun w hw ↦ ?_⟩
      by_cases hAw : 0 < A w
      · nlinarith [hB_nonneg w]
      · push Not at hAw
        have hw_bad : w ∈ K_bad := ⟨hw, hAw⟩
        have hBw_ge : B wB ≤ B w := hwB_min hw_bad
        have hAw_ge : A wA ≤ A w := hwA_min hw_bad
        have hμ_ge : (1 - A wA) / B wB ≤ μ := le_max_right _ _
        have h1 : 1 - A wA ≤ μ * B wB := (div_le_iff₀ hb_pos).mp hμ_ge
        have h2 : μ * B wB ≤ μ * B w := mul_le_mul_of_nonneg_left hBw_ge hμ_pos.le
        linarith
  obtain ⟨μ, hμ_pos, hpos_sph⟩ := hex_μ
  have hq_cont : Continuous (fun w : PhaseSpace ↦ A w + μ * B w) :=
    hA_cont.add (continuous_const.mul hB_cont)
  obtain ⟨w_min, hw_min_mem, hw_min_le⟩ :=
    hK_sph_compact.exists_isMinOn ⟨w_wit, hw_wit_mem⟩ hq_cont.continuousOn
  let m0 : ℝ := A w_min + μ * B w_min
  have hm0_pos : 0 < m0 := hpos_sph w_min hw_min_mem
  let c0 : ℝ := m0 / 2
  have hc0_pos : 0 < c0 := half_pos hm0_pos
  let W := orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ
  let H2 := fderiv ℝ (fderiv ℝ W) ze
  have hH2_coer : ∀ v ∈ S_perp, 2 * c0 * ‖v‖ ^ 2 ≤ H2 v v := fun v hv ↦ by
    dsimp only [H2, W]
    rw [fderiv_snd_orbitronLyapunov_suppPoint_self hh.ne' M α lam0 ω lam1 lam2 r0 p0 n0 μ v]
    change 2 * c0 * ‖v‖ ^ 2 ≤ A v + μ * B v
    by_cases hv0 : v = 0
    · subst hv0
      simp [A, B]
    · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u := ‖v‖⁻¹ • v
      have hu_mem : u ∈ K_sph := by
        refine ⟨?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ hnv_pos.ne']
        · dsimp [S_perp, u]
          rw [real_inner_smul_left, hv, mul_zero]
      have hge : m0 ≤ A u + μ * B u := hw_min_le hu_mem
      have hhom : A u + μ * B u = ‖v‖⁻¹ ^ 2 * (A v + μ * B v) := by
        dsimp [A, B, u]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      rw [hhom] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (sq_nonneg ‖v‖)
      have hinv : ‖v‖ ^ 2 * (‖v‖⁻¹ ^ 2 * (A v + μ * B v)) = A v + μ * B v := by
        field_simp [hnv_pos.ne']
      rw [hinv] at hmul
      dsimp [c0]
      linarith
  -- Step 2: Second-order Taylor remainder around `ze = suppPoint r0 p0 n0`
  have hW_c2 : ContDiffAt ℝ 2 W ze :=
    contDiffAt_orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ
      (awayFromPoles_suppPoint12 hh.ne' r0 p0 n0) 2
  have hW'_at : HasFDerivAt (fderiv ℝ W) H2 ze :=
    ((hW_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hW'_ze : fderiv ℝ W ze = 0 :=
    fderiv_orbitronLyapunov_suppPoint_eq_zero hh.ne' M α lam0 ω lam1 lam2 r0 p0 n0 μ hcrit
  have hopen_reg : IsOpen {z : PhaseSpace | AwayFromPoles h (xVec z)} :=
    (isOpen_awayFromPoles h).preimage xVec.continuous
  have hdiff_nhds : ∀ᶠ y in nhds (0 : PhaseSpace), DifferentiableAt ℝ W (ze + y) := by
    have hcont_add : ContinuousAt (fun y : PhaseSpace ↦ ze + y) 0 :=
      (continuous_const.add continuous_id).continuousAt
    rw [ContinuousAt, add_zero] at hcont_add
    exact hcont_add (Filter.eventually_of_mem
      (hopen_reg.mem_nhds (awayFromPoles_suppPoint12 hh.ne' r0 p0 n0)) fun z hz ↦
        (contDiffAt_orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ hz 1).differentiableAt
          one_ne_zero)
  have hlo := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hW'_at)
    (half_pos hc0_pos)
  obtain ⟨r_ball, hr_ball_pos, hr_ball⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hdiff_nhds.and hlo)
  let r_tube : ℝ := min (h / 2) (r_ball / 2)
  have hr_tube_pos : 0 < r_tube := lt_min (half_pos hh) (half_pos hr_ball_pos)
  have hr_tube_le_h : r_tube ≤ h / 2 := min_le_left _ _
  have hr_tube_lt_ball : r_tube < r_ball :=
    (min_le_right _ _).trans_lt (half_lt_self hr_ball_pos)
  have htaylor : ∀ v : PhaseSpace, ‖v‖ ≤ r_tube →
      |W (ze + v) - (1 / 2) * H2 v v| ≤ (c0 / 2) * ‖v‖ ^ 2 := fun v hv ↦ by
    let ψ : ℝ → ℝ := fun t ↦ W (ze + t • v) - (1 / 2) * t ^ 2 * H2 v v
    have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ ((fderiv ℝ W (ze + t • v) - H2 (t • v)) v) (Set.Icc 0 1) t :=
      fun t ht ↦ by
        have htv_mem : t • v ∈ Metric.ball (0 : PhaseSpace) r_ball := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          calc t * ‖v‖ ≤ 1 * r_tube := mul_le_mul ht.2 hv (norm_nonneg v) zero_le_one
            _ < r_ball := by linarith
        have hW_diff_t : DifferentiableAt ℝ W (ze + t • v) := (hr_ball (t • v) htv_mem).1
        have hpath : HasDerivAt (fun s : ℝ ↦ ze + s • v) v t :=
          ((hasDerivAt_const t ze).add ((hasDerivAt_id t).smul_const v)).congr_deriv (by simp)
        have hd1 := hW_diff_t.hasFDerivAt.comp_hasDerivAt t hpath
        have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * s ^ 2 * H2 v v) (H2 (t • v) v) t := by
          have hp := (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (H2 v v))
          refine hp.congr_deriv ?_
          rw [map_smul, smul_apply, smul_eq_mul]
          ring
        exact ((hd1.sub hd2).congr_deriv (by simp)).hasDerivWithinAt
    have hψ_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖(fderiv ℝ W (ze + t • v) - H2 (t • v)) v‖ ≤ (c0 / 2) * ‖v‖ ^ 2 := fun t ht ↦ by
      have htv_mem : t • v ∈ Metric.ball (0 : PhaseSpace) r_ball := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t * ‖v‖ ≤ 1 * r_tube := mul_le_mul ht.2.le hv (norm_nonneg v) zero_le_one
          _ < r_ball := by linarith
      have hop_le := (hr_ball (t • v) htv_mem).2
      rw [hW'_ze, sub_zero] at hop_le
      have htv_norm : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2.le
      calc ‖(fderiv ℝ W (ze + t • v) - H2 (t • v)) v‖
          ≤ ‖fderiv ℝ W (ze + t • v) - H2 (t • v)‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
        _ ≤ ((c0 / 2) * ‖t • v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right hop_le (norm_nonneg v)
        _ ≤ ((c0 / 2) * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htv_norm (half_pos hc0_pos).le) (norm_nonneg v)
        _ = (c0 / 2) * ‖v‖ ^ 2 := by ring
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01' hψ_deriv hψ_bound
    have hψ0 : ψ 0 = 0 := by simp [ψ, W, ze]
    have hψ1 : ψ 1 = W (ze + v) - (1 / 2) * H2 v v := by simp [ψ]
    rw [hψ1, hψ0, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt
  let c_low : ℝ := c0 / 2
  let c_high : ℝ := (‖H2‖ + c0 + 1) / 2
  have hc_low_pos : 0 < c_low := half_pos hc0_pos
  have hc_high_pos : 0 < c_high := by dsimp [c_high]; positivity
  refine ⟨μ, r_tube, c_low, c_high, hμ_pos, hr_tube_pos, hr_tube_le_h, hc_low_pos, hc_high_pos,
    fun z hz ↦ ?_⟩
  have haway := (tube_awayFromPoles_and_pole_dist hh r0 p0 n0 (hz.trans hr_tube_le_h)).2.2.1
  obtain ⟨g, hg_norm, hg_orth⟩ := exists_rotZPhase_slice_minimizer r0 p0 n0 z
  let v := rotZPhase g z - ze
  have hv_norm : ‖v‖ = Metric.infDist z (rotOrbit ze) := hg_norm
  have hv_le : ‖v‖ ≤ r_tube := hv_norm.trans_le hz
  have hv_perp : v ∈ S_perp := hg_orth
  have hW_eq : W (ze + v) = W z := by
    have hz_add : ze + v = rotZPhase g z := add_sub_cancel ze (rotZPhase g z)
    rw [hz_add]
    exact orbitronLyapunov_rotZPhase M α h lam0 ω lam1 lam2 r0 p0 n0 μ g z
  have ht_v := htaylor v hv_le
  rw [hW_eq] at ht_v
  rw [abs_le] at ht_v
  have hlow : c_low * Metric.infDist z (rotOrbit ze) ^ 2 ≤ W z := by
    have hco := hH2_coer v hv_perp
    rw [← hv_norm]
    dsimp [c_low]
    linarith [ht_v.1]
  have hhigh : W z ≤ c_high * Metric.infDist z (rotOrbit ze) ^ 2 := by
    have hH2_ub : H2 v v ≤ ‖H2‖ * ‖v‖ ^ 2 := by
      calc H2 v v ≤ ‖H2 v v‖ := le_abs_self _
        _ ≤ ‖H2 v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm (H2 v) v
        _ ≤ (‖H2‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm H2 v) (norm_nonneg v)
        _ = ‖H2‖ * ‖v‖ ^ 2 := by ring
    rw [← hv_norm]
    dsimp [c_high]
    have hpos_v2 : 0 ≤ ‖v‖ ^ 2 := sq_nonneg ‖v‖
    linarith [ht_v.2]
  exact ⟨haway, hlow, hhigh⟩

/-! ### Connected-interval two-sided tubular bootstrap and integral-curve orbital stability -/

private lemma le_of_continuousOn_Icc_trap {f : ℝ → ℝ} {T r₁ r₀ : ℝ}
    (hT : 0 ≤ T) (hr : r₁ < r₀)
    (hcont : ContinuousOn f (Set.Icc 0 T))
    (hf0 : f 0 ≤ r₁)
    (htrap : ∀ s ∈ Set.Icc 0 T, (∀ τ ∈ Set.Icc 0 s, f τ ≤ r₀) → f s ≤ r₁) :
    f T ≤ r₁ := by
  by_contra! hgt
  let r₂ : ℝ := (r₁ + r₀) / 2
  have hr₁₂ : r₁ < r₂ := by dsimp [r₂]; linarith
  have hr₂₀ : r₂ < r₀ := by dsimp [r₂]; linarith
  let E : Set ℝ := Set.Icc 0 T ∩ {t | r₂ ≤ f t}
  have hE_ne : E.Nonempty := by
    by_contra hE_emp
    have htube : ∀ t ∈ Set.Icc 0 T, f t ≤ r₀ := fun t htI ↦ by
      by_contra! hft
      exact hE_emp ⟨t, htI, hr₂₀.le.trans hft.le⟩
    exact hgt.not_ge (htrap T ⟨hT, le_rfl⟩ htube)
  have hE_bdd : BddBelow E := ⟨0, fun t ht ↦ ht.1.1⟩
  have hE_closed : IsClosed E :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let s : ℝ := sInf E
  have hs_mem : s ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
  have hfs_le : f s ≤ r₂ := by
    by_contra! hfs_gt
    have hmem : r₂ ∈ Set.Icc (f 0) (f s) := ⟨hf0.trans hr₁₂.le, hfs_gt.le⟩
    obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc hs_mem.1.1
      (hcont.mono (Set.Icc_subset_Icc_right hs_mem.1.2)) hmem
    have hτ_lt : τ < s := lt_of_le_of_ne hτ.2 fun heq ↦ hfs_gt.ne (heq ▸ hfτ).symm
    exact hτ_lt.not_ge (csInf_le hE_bdd ⟨⟨hτ.1, hτ.2.trans hs_mem.1.2⟩, hfτ.ge⟩)
  have htube_s : ∀ τ ∈ Set.Icc 0 s, f τ ≤ r₀ := fun τ hτ ↦ by
    rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
    · exact hfs_le.trans hr₂₀.le
    · by_contra! hf_gt
      exact hτ_lt.not_ge
        (csInf_le hE_bdd ⟨⟨hτ.1, hτ_lt.le.trans hs_mem.1.2⟩, hr₂₀.le.trans hf_gt.le⟩)
  exact hr₁₂.not_ge (hs_mem.2.trans (htrap s hs_mem.1 htube_s))

private lemma le_of_continuousOn_uIcc_trap {f : ℝ → ℝ} {T r₁ r₀ : ℝ}
    (hr : r₁ < r₀)
    (hcont : ContinuousOn f (Set.uIcc 0 T))
    (hf0 : f 0 ≤ r₁)
    (htrap : ∀ s ∈ Set.uIcc 0 T, (∀ τ ∈ Set.uIcc 0 s, f τ ≤ r₀) → f s ≤ r₁) :
    f T ≤ r₁ := by
  rcases le_total 0 T with hT | hT
  · rw [Set.uIcc_of_le hT] at hcont htrap
    exact le_of_continuousOn_Icc_trap hT hr hcont hf0 fun s hs hsub ↦
      htrap s hs (by rwa [Set.uIcc_of_le hs.1])
  · let g : ℝ → ℝ := fun σ ↦ f (-σ)
    have hT' : 0 ≤ -T := neg_nonneg.mpr hT
    have hg_cont : ContinuousOn g (Set.Icc 0 (-T)) := by
      refine hcont.comp continuous_neg.continuousOn fun σ hσ ↦ ?_
      rw [Set.uIcc_of_ge hT]
      exact ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
    have hg0 : g 0 ≤ r₁ := by simpa [g] using hf0
    have hg_trap : ∀ s ∈ Set.Icc 0 (-T), (∀ σ ∈ Set.Icc 0 s, g σ ≤ r₀) → g s ≤ r₁ :=
      fun s hs hsub ↦ by
        have hns_mem : -s ∈ Set.uIcc 0 T := by
          rw [Set.uIcc_of_ge hT]
          exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        refine htrap (-s) hns_mem fun τ hτ ↦ ?_
        rw [Set.uIcc_of_ge (by linarith [hs.1] : -s ≤ 0)] at hτ
        have hneg_τ : -τ ∈ Set.Icc 0 s := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        simpa [g] using hsub (-τ) hneg_τ
    have hres := le_of_continuousOn_Icc_trap hT' hr hg_cont hg0 hg_trap
    simpa [g] using hres

private lemma orbitronLyapunov_const_on_uIcc
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ)
    {γ : ℝ → PhaseSpace} {s : Set ℝ} {T : ℝ}
    (hsub : Set.uIcc 0 T ⊆ s)
    (hreg : ∀ τ ∈ Set.uIcc 0 T, AwayFromPoles h (xVec (γ τ)))
    (hγ : ∀ τ ∈ Set.uIcc 0 T,
      HasDerivWithinAt γ (orbitronVec M α h lam0 (γ τ)) s τ) :
    orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ (γ T) =
      orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ (γ 0) := by
  let W := orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ
  have hderiv_zero : ∀ a b : ℝ, a ≤ b → Set.Icc a b = Set.uIcc 0 T →
      ∀ x ∈ Set.Icc a b, W (γ x) = W (γ a) := fun a b hab heq x hx ↦ by
    have hd : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt (W ∘ γ) 0 (Set.Icc a b) τ := fun τ hτ ↦ by
      have hτ_u : τ ∈ Set.uIcc 0 T := heq ▸ hτ
      have hW_diff : DifferentiableAt ℝ W (γ τ) :=
        (contDiffAt_orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ
          (hreg τ hτ_u) 1).differentiableAt one_ne_zero
      have hγ_Icc : HasDerivWithinAt γ (orbitronVec M α h lam0 (γ τ)) (Set.Icc a b) τ :=
        (hγ τ hτ_u).mono (heq.trans_subset hsub)
      have hcomp := hW_diff.hasFDerivAt.comp_hasDerivWithinAt τ hγ_Icc
      exact hcomp.congr_deriv
        (fderiv_orbitronLyapunov_orbitronVec_eq_zero M α h lam0 ω lam1 lam2 r0 p0 n0 μ
          (hreg τ hτ_u))
    have hnorm := norm_image_sub_le_of_norm_deriv_le_segment' hd
      (fun τ _ ↦ by simp : ∀ τ ∈ Set.Ico a b, ‖(0 : ℝ)‖ ≤ 0) x hx
    rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hnorm
    exact hnorm
  rcases le_total 0 T with hT | hT
  · exact hderiv_zero 0 T hT (Set.uIcc_of_le hT).symm T ⟨hT, le_rfl⟩
  · exact (hderiv_zero T 0 hT (Set.uIcc_of_ge hT).symm 0 ⟨hT, le_rfl⟩).symm

/-- **Main Nonlinear Orbital Stability Theorem for Integral Curves (`main.tex:506-861`)**:
Under physical parameters ($M > 0, \alpha > 0, h > 0, \lambda_0 > 0, r_0 > 0$), the relative
equilibrium stationarity condition $d\tilde{H}|_{z_e} = 0$ `(32)`, and positive definiteness of the
$8 \times 8$ basic quadratic form `basicQuadMatrix` `(58)`, the circular relative equilibrium orbit
$\mathcal{O} = \mathrm{rotOrbit}(\mathrm{suppPoint}\; r_0\; p_0\; n_0)$ is two-sided nonlinearly
orbitally stable for every continuous trajectory $\gamma$ satisfying the unmodified Orbitron
Hamiltonian ODE $\dot{\gamma} = X_H(\gamma)$ wherever it avoids the poles $\pm h \vec{e}_z$. -/
theorem orbitron_integralCurve_orbital_stability
    {M α h lam0 ω lam1 lam2 r0 p0 n0 : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hh : 0 < h) (hlam0 : 0 < lam0) (hr0 : 0 < r0)
    (hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0)
    (hPD : (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef) :
    ∀ ε > 0, ∃ δ > 0, ∀ (s : Set ℝ) (γ : ℝ → PhaseSpace),
      ContinuousOn γ s →
      (∀ τ ∈ s, AwayFromPoles h (xVec (γ τ)) →
        HasDerivWithinAt γ (orbitronVec M α h lam0 (γ τ)) s τ) →
      Metric.infDist (γ 0) (rotOrbit (suppPoint r0 p0 n0)) < δ →
      ∀ T : ℝ, Set.uIcc 0 T ⊆ s →
        AwayFromPoles h (xVec (γ T)) ∧
        Metric.infDist (γ T) (rotOrbit (suppPoint r0 p0 n0)) < ε := by
  obtain ⟨μ, r_tube, c_low, c_high, -, hr_tube_pos, -, hc_low_pos, hc_high_pos, hbounds⟩ :=
    exists_orbitronLyapunov_tubular_bounds hM hα hh hlam0 hr0 hcrit hPD
  let O := rotOrbit (suppPoint r0 p0 n0)
  let W := orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ
  intro ε hε
  let r₁ : ℝ := min ε r_tube / 2
  have hr₁_pos : 0 < r₁ := half_pos (lt_min hε hr_tube_pos)
  have hr₁_lt_tube : r₁ < r_tube :=
    (half_lt_self (lt_min hε hr_tube_pos)).trans_le (min_le_right ε r_tube)
  have hr₁_lt_ε : r₁ < ε :=
    (half_lt_self (lt_min hε hr_tube_pos)).trans_le (min_le_left ε r_tube)
  let δ : ℝ := min r₁ (Real.sqrt (c_low / c_high) * r₁)
  have hδ_pos : 0 < δ := lt_min hr₁_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hc_low_pos
    hc_high_pos)) hr₁_pos)
  refine ⟨δ, hδ_pos, fun s γ hγ_cont hγ_ode h0_lt T hsub ↦ ?_⟩
  have h0_le_r₁ : Metric.infDist (γ 0) O ≤ r₁ := (h0_lt.trans_le (min_le_left _ _)).le
  have h0_le_tube : Metric.infDist (γ 0) O ≤ r_tube := h0_le_r₁.trans hr₁_lt_tube.le
  have hW0_le : W (γ 0) ≤ c_low * r₁ ^ 2 := by
    have hlt_sc : Metric.infDist (γ 0) O < Real.sqrt (c_low / c_high) * r₁ :=
      h0_lt.trans_le (min_le_right _ _)
    have hsq_lt : Metric.infDist (γ 0) O ^ 2 ≤ (c_low / c_high) * r₁ ^ 2 := by
      have h1 : Metric.infDist (γ 0) O ^ 2 ≤ (Real.sqrt (c_low / c_high) * r₁) ^ 2 := by
        nlinarith [Metric.infDist_nonneg (x := γ 0) (s := O)]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hc_low_pos.le hc_high_pos.le)] at h1
      exact h1
    calc W (γ 0) ≤ c_high * Metric.infDist (γ 0) O ^ 2 := (hbounds (γ 0) h0_le_tube).2.2
      _ ≤ c_high * ((c_low / c_high) * r₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_lt hc_high_pos.le
      _ = c_low * r₁ ^ 2 := by field_simp [hc_high_pos.ne']
  let f : ℝ → ℝ := fun τ ↦ Metric.infDist (γ τ) O
  have hf_cont : ContinuousOn f (Set.uIcc 0 T) :=
    (Metric.continuous_infDist_pt O).comp_continuousOn (hγ_cont.mono hsub)
  have hf_le : f T ≤ r₁ := by
    refine le_of_continuousOn_uIcc_trap hr₁_lt_tube hf_cont h0_le_r₁ fun t₁ ht₁ htube ↦ ?_
    have hsub₁ : Set.uIcc 0 t₁ ⊆ s := (Set.uIcc_subset_uIcc_left ht₁).trans hsub
    have haway₁ : ∀ τ ∈ Set.uIcc 0 t₁, AwayFromPoles h (xVec (γ τ)) := fun τ hτ ↦
      (hbounds (γ τ) (htube τ hτ)).1
    have hW_eq := orbitronLyapunov_const_on_uIcc M α h lam0 ω lam1 lam2 r0 p0 n0 μ
      hsub₁ haway₁ (fun τ hτ ↦ hγ_ode τ (hsub₁ hτ) (haway₁ τ hτ))
    have hcoer₁ := (hbounds (γ t₁) (htube t₁ (Set.right_mem_uIcc))).2.1
    have hsq_le : c_low * f t₁ ^ 2 ≤ c_low * r₁ ^ 2 :=
      hcoer₁.trans (hW_eq.le.trans hW0_le)
    have hsq' : f t₁ ^ 2 ≤ r₁ ^ 2 := le_of_mul_le_mul_left hsq_le hc_low_pos
    exact (abs_le_of_sq_le_sq' hsq' hr₁_pos.le).2
  exact ⟨(hbounds (γ T) (hf_le.trans hr₁_lt_tube.le)).1, hf_le.trans_lt hr₁_lt_ε⟩

/-! ### Explicit smooth pole-and-ball cutoff, `Flow ℝ PhaseSpace`, and global ODE solutions -/

/-- Smooth `Circle`-invariant pole-avoidance cutoff equal to `1` when squared distances to both
poles $\pm h \vec{e}_z$ are at least $h^2 / 4$, and vanishing when either squared distance is at
most $h^2 / 8$. -/
@[expose] noncomputable def poleCutoff (h : ℝ) (z : PhaseSpace) : ℝ :=
  Real.smoothTransition ((8 / h ^ 2) * ((xVec z - h • e3) ⬝ᵥ (xVec z - h • e3)) - 1) *
    Real.smoothTransition ((8 / h ^ 2) * ((xVec z - (-h) • e3) ⬝ᵥ (xVec z - (-h) • e3)) - 1)

/-- Smooth `Circle`-invariant compact-support ball cutoff equal to `1` on
`‖z‖ ≤ ‖suppPoint r0 p0 n0‖ + h + 1` and vanishing for
`‖z‖^2 ≥ 2 * (‖suppPoint r0 p0 n0‖ + h + 1)^2`. -/
@[expose] noncomputable def ballCutoff (r0 p0 n0 h : ℝ) (z : PhaseSpace) : ℝ :=
  Real.smoothTransition (2 - ‖z‖ ^ 2 / (‖suppPoint r0 p0 n0‖ + h + 1) ^ 2)

/-- Globally smooth, compactly supported, `Circle`-equivariant regularization of `orbitronVec`
coinciding identically with `orbitronVec M α h lam0` on the `(h / 2)`-tube around
`rotOrbit (suppPoint r0 p0 n0)`. -/
@[expose] noncomputable def regOrbitronVec
    (M α h lam0 r0 p0 n0 : ℝ) (z : PhaseSpace) : PhaseSpace :=
  (poleCutoff h z * ballCutoff r0 p0 n0 h z) • orbitronVec M α h lam0 z

theorem regOrbitronVec_def (M α h lam0 r0 p0 n0 : ℝ) (z : PhaseSpace) :
    regOrbitronVec M α h lam0 r0 p0 n0 z =
      (poleCutoff h z * ballCutoff r0 p0 n0 h z) • orbitronVec M α h lam0 z := rfl

/-- On the `(h / 2)`-tube (`h > 0`) around `rotOrbit (suppPoint r0 p0 n0)`, both cutoffs equal `1`
and `regOrbitronVec` equals the unmodified `orbitronVec`. -/
theorem regOrbitronVec_eq_orbitronVec_of_infDist_le
    {h : ℝ} (hh : 0 < h) (M α lam0 r0 p0 n0 : ℝ) {z : PhaseSpace}
    (hz : Metric.infDist z (rotOrbit (suppPoint r0 p0 n0)) ≤ h / 2) :
    regOrbitronVec M α h lam0 r0 p0 n0 z = orbitronVec M α h lam0 z := by
  obtain ⟨hd_pos, hd_neg, -, hnorm⟩ := tube_awayFromPoles_and_pole_dist hh r0 p0 n0 hz
  have hp1 : Real.smoothTransition
      ((8 / h ^ 2) * ((xVec z - h • e3) ⬝ᵥ (xVec z - h • e3)) - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hmul := mul_le_mul_of_nonneg_left hd_pos (by positivity : (0 : ℝ) ≤ 8 / h ^ 2)
    have hval : (8 / h ^ 2) * (h ^ 2 / 4) = 2 := by field_simp [hh.ne']; ring
    linarith
  have hp2 : Real.smoothTransition
      ((8 / h ^ 2) * ((xVec z - (-h) • e3) ⬝ᵥ (xVec z - (-h) • e3)) - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hmul := mul_le_mul_of_nonneg_left hd_neg (by positivity : (0 : ℝ) ≤ 8 / h ^ 2)
    have hval : (8 / h ^ 2) * (h ^ 2 / 4) = 2 := by field_simp [hh.ne']; ring
    linarith
  have hb : ballCutoff r0 p0 n0 h z = 1 := by
    dsimp [ballCutoff]
    apply Real.smoothTransition.one_of_one_le
    let B := ‖suppPoint r0 p0 n0‖ + h + 1
    have hB_pos : 0 < B := by dsimp [B]; linarith [norm_nonneg (suppPoint r0 p0 n0)]
    have hz_le_B : ‖z‖ ≤ B := by dsimp [B]; linarith
    have hsq_le : ‖z‖ ^ 2 ≤ B ^ 2 := by nlinarith [norm_nonneg z]
    have hdiv_le : ‖z‖ ^ 2 / B ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hB_pos)).mpr hsq_le
    linarith
  rw [regOrbitronVec_def, poleCutoff, hp1, hp2, hb, one_mul, one_mul, one_smul]

private lemma contDiffAt_orbitronVec
    (M α h lam0 : ℝ) {z : PhaseSpace} (hz : AwayFromPoles h (xVec z)) (n : ℕ) :
    ContDiffAt ℝ n (orbitronVec M α h lam0) z := by
  let u0 := EuclideanSpace.equiv (Fin 12) ℝ z
  have hu0 : AwayFromPoles h (xCoord u0) := hz
  have hH_top : ContDiffAt ℝ (⊤ : ℕ∞) (orbitronHamiltonian M α h lam0) u0 :=
    contDiffAt_orbitronHamiltonian M α h lam0 hu0 (⊤ : ℕ∞)
  have hfd_n : ContDiffAt ℝ n (fderiv ℝ (orbitronHamiltonian M α h lam0)) u0 :=
    hH_top.fderiv_right (m := n) (by simp)
  have hgrad_n : ∀ l : Fin 12,
      ContDiffAt ℝ n (fun u ↦ PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u l) u0 :=
    fun l ↦ by
    have heq : (fun u ↦ PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u l) =
        fun u ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ)))
          (fderiv ℝ (orbitronHamiltonian M α h lam0) u) := rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single l (1 : ℝ))).contDiff.contDiffAt.comp u0 hfd_n
  have hgrad_cd : ContDiffAt ℝ n (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0)) u0 :=
    contDiffAt_pi.mpr hgrad_n
  have hcross_cd : ∀ {f g : (Fin 12 → ℝ) → (Fin 3 → ℝ)},
      ContDiffAt ℝ n f u0 → ContDiffAt ℝ n g u0 →
        ContDiffAt ℝ n (fun u ↦ f u ⨯₃ g u) u0 := fun {f g} hf hg ↦ by
    rw [contDiffAt_pi]
    intro i
    have hf_i : ∀ j, ContDiffAt ℝ n (fun u ↦ f u j) u0 := contDiffAt_pi.mp hf
    have hg_i : ∀ j, ContDiffAt ℝ n (fun u ↦ g u j) u0 := contDiffAt_pi.mp hg
    fin_cases i
    · change ContDiffAt ℝ n (fun u ↦ (f u ⨯₃ g u) 0) u0
      have heq : (fun u ↦ (f u ⨯₃ g u) 0) = fun u ↦ f u 1 * g u 2 - f u 2 * g u 1 :=
        funext fun u ↦ by simp [cross_apply]
      rw [heq]
      exact ((hf_i 1).mul (hg_i 2)).sub ((hf_i 2).mul (hg_i 1))
    · change ContDiffAt ℝ n (fun u ↦ (f u ⨯₃ g u) 1) u0
      have heq : (fun u ↦ (f u ⨯₃ g u) 1) = fun u ↦ f u 2 * g u 0 - f u 0 * g u 2 :=
        funext fun u ↦ by simp [cross_apply]
      rw [heq]
      exact ((hf_i 2).mul (hg_i 0)).sub ((hf_i 0).mul (hg_i 2))
    · change ContDiffAt ℝ n (fun u ↦ (f u ⨯₃ g u) 2) u0
      have heq : (fun u ↦ (f u ⨯₃ g u) 2) = fun u ↦ f u 0 * g u 1 - f u 1 * g u 0 :=
        funext fun u ↦ by simp [cross_apply]
      rw [heq]
      exact ((hf_i 0).mul (hg_i 1)).sub ((hf_i 1).mul (hg_i 0))
  have hx_v : ContDiffAt ℝ n
      (fun u ↦ pCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u)) u0 :=
    pCoord.contDiff.contDiffAt.comp u0 hgrad_cd
  have hp_v : ContDiffAt ℝ n
      (fun u ↦ -(xCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u))) u0 :=
    (xCoord.contDiff.contDiffAt.comp u0 hgrad_cd).neg
  have hnu_v : ContDiffAt ℝ n
      (fun u ↦ -(nuCoord u ⨯₃
        nCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u))) u0 :=
    (hcross_cd nuCoord.contDiff.contDiffAt (nCoord.contDiff.contDiffAt.comp u0 hgrad_cd)).neg
  have hn_v : ContDiffAt ℝ n
      (fun u ↦ -(nuCoord u ⨯₃
          nuCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u)) -
        (nCoord u ⨯₃ nCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u))) u0 :=
    (hcross_cd nuCoord.contDiff.contDiffAt (nuCoord.contDiff.contDiffAt.comp u0 hgrad_cd)).neg.sub
      (hcross_cd nCoord.contDiff.contDiffAt (nCoord.contDiff.contDiffAt.comp u0 hgrad_cd))
  have hvec12 : ContDiffAt ℝ n (orbitronVec12 M α h lam0) u0 := by
    rw [contDiffAt_pi]
    intro k
    have hbl : ∀ u, orbitronVec12 M α h lam0 u =
        mkCoord12
          (pCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u))
          (-(xCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u)))
          (-(nuCoord u ⨯₃ nCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u)))
          (-(nuCoord u ⨯₃ nuCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u)) -
            (nCoord u ⨯₃
              nCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u))) := fun u ↦ by
      have hm := orbitronPoissonMatrix_mulVec_blocks u
        (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u)
      rw [orbitronVec12_def, PaperLib.Dynamics.noncanonicalHamiltonianVec_def, ← mkCoord12_eta
        (orbitronPoissonMatrix u *ᵥ PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u),
        hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have heq : (fun u ↦ orbitronVec12 M α h lam0 u (xIdx i)) =
          fun u ↦ pCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u) i :=
        funext fun u ↦ by rw [hbl u, mkCoord12_apply_x]
      rw [heq]; exact (contDiffAt_pi.mp hx_v) i
    · have heq : (fun u ↦ orbitronVec12 M α h lam0 u (pIdx i)) =
          fun u ↦ (-(xCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u))) i :=
        funext fun u ↦ by rw [hbl u, mkCoord12_apply_p]
      rw [heq]; exact (contDiffAt_pi.mp hp_v) i
    · have heq : (fun u ↦ orbitronVec12 M α h lam0 u (nuIdx i)) =
          fun u ↦ (-(nuCoord u ⨯₃
            nCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u))) i :=
        funext fun u ↦ by rw [hbl u, mkCoord12_apply_nu]
      rw [heq]; exact (contDiffAt_pi.mp hnu_v) i
    · have heq : (fun u ↦ orbitronVec12 M α h lam0 u (nIdx i)) =
          fun u ↦ (-(nuCoord u ⨯₃
              nuCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u)) -
            (nCoord u ⨯₃
              nCoord (PaperLib.Dynamics.grad (orbitronHamiltonian M α h lam0) u))) i :=
        funext fun u ↦ by rw [hbl u, mkCoord12_apply_n]
      rw [heq]; exact (contDiffAt_pi.mp hn_v) i
  exact (EuclideanSpace.equiv (Fin 12) ℝ).symm.contDiff.contDiffAt.comp z
    (hvec12.comp z (EuclideanSpace.equiv (Fin 12) ℝ).contDiff.contDiffAt)

/-- Global $C^n$ smoothness of `regOrbitronVec` across all of `PhaseSpace` (including at $\pm h e_z$
where `poleCutoff` vanishes on an open neighborhood). -/
theorem contDiff_regOrbitronVec
    {h : ℝ} (hh : 0 < h) (M α lam0 r0 p0 n0 : ℝ) (n : ℕ) :
    ContDiff ℝ n (regOrbitronVec M α h lam0 r0 p0 n0) := by
  have hd_quad : ∀ c : Fin 3 → ℝ,
      ContDiff ℝ (n : ℕ∞) (fun z : PhaseSpace ↦ (xVec z - c) ⬝ᵥ (xVec z - c)) := fun c ↦ by
    have hxv : ContDiff ℝ (n : ℕ∞) xVec := xVec.contDiff
    have hsub : ∀ i : Fin 3, ContDiff ℝ (n : ℕ∞) (fun z : PhaseSpace ↦ xVec z i - c i) :=
      fun i ↦ (contDiff_pi.mp hxv i).sub (contDiff_const (c := c i))
    have heq : (fun z : PhaseSpace ↦ (xVec z - c) ⬝ᵥ (xVec z - c)) =
        fun z ↦ ∑ i : Fin 3, (xVec z i - c i) * (xVec z i - c i) := rfl
    rw [heq]
    exact ContDiff.sum fun i _ ↦ (hsub i).mul (hsub i)
  have hpole_cd : ContDiff ℝ (n : ℕ∞) (poleCutoff h) := by
    have h1 : ContDiff ℝ (n : ℕ∞) (fun z ↦ Real.smoothTransition
        ((8 / h ^ 2) * ((xVec z - h • e3) ⬝ᵥ (xVec z - h • e3)) - 1)) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_const (c := 8 / h ^ 2)).mul (hd_quad (h • e3))).sub (contDiff_const (c := 1)))
    have h2 : ContDiff ℝ (n : ℕ∞) (fun z ↦ Real.smoothTransition
        ((8 / h ^ 2) * ((xVec z - (-h) • e3) ⬝ᵥ (xVec z - (-h) • e3)) - 1)) :=
      Real.smoothTransition.contDiff.comp
        (((contDiff_const (c := 8 / h ^ 2)).mul (hd_quad ((-h) • e3))).sub
          (contDiff_const (c := 1)))
    exact h1.mul h2
  have hball_cd : ContDiff ℝ (n : ℕ∞) (ballCutoff r0 p0 n0 h) := by
    have hn_sq : ContDiff ℝ (n : ℕ∞) (fun z : PhaseSpace ↦ ‖z‖ ^ 2) := contDiff_norm_sq ℝ
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const (c := (2 : ℝ))).sub
        (hn_sq.div_const ((‖suppPoint r0 p0 n0‖ + h + 1) ^ 2)))
  have hcut_cd : ContDiff ℝ n (fun z ↦ poleCutoff h z * ballCutoff r0 p0 n0 h z) := by
    exact_mod_cast hpole_cd.mul hball_cd
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : AwayFromPoles h (xVec z)
  · exact hcut_cd.contDiffAt.smul (contDiffAt_orbitronVec M α h lam0 hz n)
  · have hcut0 : ∀ c : Fin 3 → ℝ, xVec z = c →
        ∀ᶠ w in nhds z,
          Real.smoothTransition ((8 / h ^ 2) * ((xVec w - c) ⬝ᵥ (xVec w - c)) - 1) = 0 :=
      fun c hzc ↦ by
        have hopen : IsOpen {w : PhaseSpace | (xVec w - c) ⬝ᵥ (xVec w - c) < h ^ 2 / 8} :=
          isOpen_lt (hd_quad c).continuous continuous_const
        have hmem : z ∈ {w : PhaseSpace | (xVec w - c) ⬝ᵥ (xVec w - c) < h ^ 2 / 8} := by
          change (xVec z - c) ⬝ᵥ (xVec z - c) < h ^ 2 / 8
          rw [hzc, sub_self, zero_dotProduct]
          positivity
        refine Filter.eventually_of_mem (hopen.mem_nhds hmem) fun w hw ↦ ?_
        apply Real.smoothTransition.zero_of_nonpos
        have hlt := mul_lt_mul_of_pos_left hw (by positivity : (0 : ℝ) < 8 / h ^ 2)
        have hval : (8 / h ^ 2) * (h ^ 2 / 8) = 1 := by field_simp [hh.ne']
        linarith
    rw [awayFromPoles_iff, sub_ne_zero, sub_ne_zero] at hz
    push Not at hz
    by_cases h1 : xVec z = h • e3
    · refine (contDiffAt_const (c := (0 : PhaseSpace))).congr_of_eventuallyEq
        ((hcut0 (h • e3) h1).mono fun w hw ↦ ?_)
      rw [regOrbitronVec_def, poleCutoff, hw, zero_mul, zero_mul, zero_smul]
    · refine (contDiffAt_const (c := (0 : PhaseSpace))).congr_of_eventuallyEq
        ((hcut0 ((-h) • e3) (hz h1)).mono fun w hw ↦ ?_)
      rw [regOrbitronVec_def, poleCutoff, hw, mul_zero, zero_mul, zero_smul]

/-- Global Lipschitz continuity of `regOrbitronVec` on `PhaseSpace`. -/
theorem exists_lipschitzWith_regOrbitronVec
    {h : ℝ} (hh : 0 < h) (M α lam0 r0 p0 n0 : ℝ) :
    ∃ K_lip : ℝ≥0, LipschitzWith K_lip (regOrbitronVec M α h lam0 r0 p0 n0) := by
  let V := regOrbitronVec M α h lam0 r0 p0 n0
  have hV_c1 : ContDiff ℝ 1 V := contDiff_regOrbitronVec hh M α lam0 r0 p0 n0 1
  have hV_diff : Differentiable ℝ V := hV_c1.differentiable one_ne_zero
  let B := ‖suppPoint r0 p0 n0‖ + h + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith [norm_nonneg (suppPoint r0 p0 n0)]
  let R_supp := Real.sqrt (2 * B ^ 2) + 1
  have hR_supp_nonneg : 0 ≤ R_supp := by dsimp [R_supp]; positivity
  let K_ball : Set PhaseSpace := Metric.closedBall 0 R_supp
  have hK_compact : IsCompact K_ball := isCompact_closedBall 0 R_supp
  have hK_ne : K_ball.Nonempty := ⟨0, Metric.mem_closedBall_self hR_supp_nonneg⟩
  have hcont_nnnorm : Continuous (fun z : PhaseSpace ↦ ‖fderiv ℝ V z‖₊) :=
    (hV_c1.continuous_fderiv one_ne_zero).nnNorm
  obtain ⟨z_max, -, hz_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont_nnnorm.continuousOn
  refine ⟨‖fderiv ℝ V z_max‖₊, lipschitzWith_of_nnNorm_fderiv_le hV_diff fun z ↦ ?_⟩
  by_cases hz_in : z ∈ K_ball
  · exact hz_max hz_in
  · have hz_gt : Real.sqrt (2 * B ^ 2) < ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz_in
      dsimp [R_supp] at hz_in
      linarith
    let U_out : Set PhaseSpace := {w : PhaseSpace | Real.sqrt (2 * B ^ 2) < ‖w‖}
    have hU_open : IsOpen U_out := isOpen_lt continuous_const continuous_norm
    have hev0 : V =ᶠ[nhds z] 0 := by
      refine Filter.eventually_of_mem (hU_open.mem_nhds hz_gt) fun w hw ↦ ?_
      dsimp [U_out] at hw
      have hsq_gt : 2 * B ^ 2 < ‖w‖ ^ 2 := by
        have h1 : Real.sqrt (2 * B ^ 2) ^ 2 < ‖w‖ ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * B ^ 2), norm_nonneg w]) hw
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hb0 : ballCutoff r0 p0 n0 h w = 0 := by
        dsimp [ballCutoff]
        apply Real.smoothTransition.zero_of_nonpos
        have hdiv : 2 < ‖w‖ ^ 2 / B ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hB_pos)).mpr hsq_gt
        linarith
      simp [V, regOrbitronVec_def, hb0]
    have hfd0 : fderiv ℝ V z = 0 :=
      ((hasFDerivAt_const (0 : PhaseSpace) z).congr_of_eventuallyEq hev0).fderiv
    rw [hfd0, nnNorm_zero]
    exact zero_le

private lemma regOrbitron_flow_tube_bound
    {M α h lam0 ω lam1 lam2 r0 p0 n0 : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hh : 0 < h) (hlam0 : 0 < lam0) (hr0 : 0 < r0)
    (hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0)
    (hPD : (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef)
    {K_lip : ℝ≥0} (hlip : LipschitzWith K_lip (regOrbitronVec M α h lam0 r0 p0 n0)) :
    let φ : Flow ℝ PhaseSpace :=
      TauCeti.flowOfLipschitz (regOrbitronVec M α h lam0 r0 p0 n0) hlip
    let O := rotOrbit (suppPoint r0 p0 n0)
    ∀ ε > 0, ∃ δ > 0, ∀ u₀ : PhaseSpace,
      Metric.infDist u₀ O < δ →
        ∀ t : ℝ,
          Metric.infDist (φ t u₀) O ≤ h / 2 ∧
          AwayFromPoles h (xVec (φ t u₀)) ∧
          Metric.infDist (φ t u₀) O < ε := by
  intro φ O ε hε
  let ε₁ : ℝ := min ε (h / 2) / 2
  have hε₁_pos : 0 < ε₁ := half_pos (lt_min hε (half_pos hh))
  have hε₁_lt_h2 : ε₁ < h / 2 :=
    (half_lt_self (lt_min hε (half_pos hh))).trans_le (min_le_right ε (h / 2))
  have hε₁_lt_ε : ε₁ < ε :=
    (half_lt_self (lt_min hε (half_pos hh))).trans_le (min_le_left ε (h / 2))
  obtain ⟨δ_ode, hδ_ode_pos, hode⟩ :=
    orbitron_integralCurve_orbital_stability hM hα hh hlam0 hr0 hcrit hPD ε₁ hε₁_pos
  let δ : ℝ := min δ_ode ε₁
  have hδ_pos : 0 < δ := lt_min hδ_ode_pos hε₁_pos
  refine ⟨δ, hδ_pos, fun u₀ hu₀ t ↦ ?_⟩
  let γ : ℝ → PhaseSpace := fun τ ↦ φ τ u₀
  have hγ_cont : Continuous γ := φ.continuous continuous_id continuous_const
  let f : ℝ → ℝ := fun τ ↦ Metric.infDist (γ τ) O
  have hf_cont : Continuous f := (Metric.continuous_infDist_pt O).comp hγ_cont
  have hf0_le : f 0 ≤ ε₁ := by
    have hlt : f 0 < ε₁ := by
      simpa [f, γ, Flow.map_zero_apply] using hu₀.trans_le (min_le_right δ_ode ε₁)
    exact hlt.le
  have hγ0_ode : Metric.infDist (γ 0) O < δ_ode := by
    simpa [γ, Flow.map_zero_apply] using hu₀.trans_le (min_le_left δ_ode ε₁)
  have hf_t : f t ≤ ε₁ := by
    refine le_of_continuousOn_uIcc_trap hε₁_lt_h2 hf_cont.continuousOn hf0_le
      fun s _ htube ↦ ?_
    have hγ_s_ode : ∀ τ ∈ Set.uIcc 0 s, AwayFromPoles h (xVec (γ τ)) →
        HasDerivWithinAt γ (orbitronVec M α h lam0 (γ τ)) (Set.uIcc 0 s) τ := fun τ hτ _ ↦ by
      have hd := TauCeti.hasDerivAt_flowOfLipschitz hlip u₀ τ
      have heq_vec : regOrbitronVec M α h lam0 r0 p0 n0 (γ τ) =
          orbitronVec M α h lam0 (γ τ) :=
        regOrbitronVec_eq_orbitronVec_of_infDist_le hh M α lam0 r0 p0 n0 (htube τ hτ)
      exact (heq_vec ▸ hd).hasDerivWithinAt
    exact (hode (Set.uIcc 0 s) γ hγ_cont.continuousOn hγ_s_ode hγ0_ode s Set.Subset.rfl).2.le
  have hle_h2 : f t ≤ h / 2 := hf_t.trans hε₁_lt_h2.le
  exact ⟨hle_h2, (tube_awayFromPoles_and_pole_dist hh r0 p0 n0 hle_h2).2.2.1,
    hf_t.trans_lt hε₁_lt_ε⟩

/-- **Canonical Flow Orbital Stability Theorem (`Flow.IsTwoSidedSetOrbitallyStable`)**:
Under `(32)` and `(58)`, the explicitly regularized vector field `regOrbitronVec` generates a
global smooth continuous flow `φ : Flow ℝ PhaseSpace` via `TauCeti.flowOfLipschitz` that:
1. solves the exact unmodified `orbitronVec` ODE on the `(h / 2)`-tube around
   `rotOrbit (suppPoint r0 p0 n0)`, and
2. makes `rotOrbit (suppPoint r0 p0 n0)` both two-sided (`Flow.IsTwoSidedSetOrbitallyStable`) and
   forward (`Flow.IsSetOrbitallyStable`) orbitally stable. -/
theorem exists_orbitron_orbitally_stable_flow
    {M α h lam0 ω lam1 lam2 r0 p0 n0 : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hh : 0 < h) (hlam0 : 0 < lam0) (hr0 : 0 < r0)
    (hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0)
    (hPD : (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef) :
    ∃ (K_lip : ℝ≥0) (hlip : LipschitzWith K_lip (regOrbitronVec M α h lam0 r0 p0 n0)),
      let φ : Flow ℝ PhaseSpace :=
        TauCeti.flowOfLipschitz (regOrbitronVec M α h lam0 r0 p0 n0) hlip
      PaperLib.Flow.IsTwoSidedSetOrbitallyStable φ (rotOrbit (suppPoint r0 p0 n0)) ∧
      PaperLib.Flow.IsSetOrbitallyStable φ (rotOrbit (suppPoint r0 p0 n0)) := by
  obtain ⟨K_lip, hlip⟩ := exists_lipschitzWith_regOrbitronVec hh M α lam0 r0 p0 n0
  have htrap := regOrbitron_flow_tube_bound hM hα hh hlam0 hr0 hcrit hPD hlip
  have htwo : PaperLib.Flow.IsTwoSidedSetOrbitallyStable
      (TauCeti.flowOfLipschitz (regOrbitronVec M α h lam0 r0 p0 n0) hlip)
      (rotOrbit (suppPoint r0 p0 n0)) := by
    rw [PaperLib.Flow.isTwoSidedSetOrbitallyStable_iff]
    refine ⟨⟨suppPoint r0 p0 n0, mem_rotOrbit_self _⟩, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hδ_prop⟩ := htrap ε hε
    exact ⟨δ, hδ, fun u₀ hu₀ t ↦ (hδ_prop u₀ hu₀ t).2.2⟩
  exact ⟨K_lip, hlip, htwo, htwo.isSetOrbitallyStable⟩

/-- **Global Smooth Solutions and Nonlinear Orbital Stability for Unmodified `orbitronVec`**:
Under `(32)` and `(58)`, for every `ε > 0` there exists `δ > 0` such that every initial state `z₀`
within distance `δ` of `rotOrbit (suppPoint r0 p0 n0)` admits a global-in-time ($t \in \mathbb{R}$)
smooth trajectory `γ : ℝ → PhaseSpace` of the **unmodified** Orbitron Hamiltonian system
`orbitronVec M α h lam0` that avoids both magnetic poles and stays within distance `ε` of
`rotOrbit (suppPoint r0 p0 n0)` for all $t \in \mathbb{R}$. -/
theorem exists_orbitron_global_stable_solution
    {M α h lam0 ω lam1 lam2 r0 p0 n0 : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hh : 0 < h) (hlam0 : 0 < lam0) (hr0 : 0 < r0)
    (hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0)
    (hPD : (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef) :
    ∀ ε > 0, ∃ δ > 0, ∀ z₀ : PhaseSpace,
      Metric.infDist z₀ (rotOrbit (suppPoint r0 p0 n0)) < δ →
        ∃ γ : ℝ → PhaseSpace,
          γ 0 = z₀ ∧
          (∀ t : ℝ, AwayFromPoles h (xVec (γ t))) ∧
          (∀ t : ℝ, HasDerivAt γ (orbitronVec M α h lam0 (γ t)) t) ∧
          (∀ t : ℝ, Metric.infDist (γ t) (rotOrbit (suppPoint r0 p0 n0)) < ε) := by
  obtain ⟨K_lip, hlip⟩ := exists_lipschitzWith_regOrbitronVec hh M α lam0 r0 p0 n0
  have htrap := regOrbitron_flow_tube_bound hM hα hh hlam0 hr0 hcrit hPD hlip
  let φ : Flow ℝ PhaseSpace := TauCeti.flowOfLipschitz (regOrbitronVec M α h lam0 r0 p0 n0) hlip
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := htrap ε hε
  refine ⟨δ, hδ, fun z₀ hz₀ ↦ ⟨fun t ↦ φ t z₀, Flow.map_zero_apply φ z₀,
    fun t ↦ (hδ_prop z₀ hz₀ t).2.1, fun t ↦ ?_, fun t ↦ (hδ_prop z₀ hz₀ t).2.2⟩⟩
  have hd := TauCeti.hasDerivAt_flowOfLipschitz hlip z₀ t
  have heq_vec := regOrbitronVec_eq_orbitronVec_of_infDist_le hh M α lam0 r0 p0 n0
    (hδ_prop z₀ hz₀ t).1
  exact heq_vec ▸ hd

/-- **Physical Stability Criterion Corollary (Subsections 4.6–4.7, `(49)` & `(60)`)**:
When $M, \alpha, h, \lambda_0, r_0, \omega > 0$, the Lagrange-multiplier equilibrium equations
`(32)` hold (`p₀ = M ω r₀`, `ω p₀ = 3 K r₀ / R²`, `λ₂ = α n₀ - ω`, `λ₁ = K + n₀ λ₂`), the radius
ratio lies in the geometric window $\sqrt{2/3} < r_0 / h < 2$ `(49)`, and the intrinsic spin
exceeds the lower bound $n_0 > \omega / \alpha + \mathrm{spinGeomFactor}(r_0, h)\,(\omega M r_0^2)$
`(60)`, the circular relative equilibrium `relEqOrbit ω r0 p0 n0` is an exact solution of
`orbitronVec` and its symmetry orbit `rotOrbit (suppPoint r0 p0 n0)` is nonlinearly orbitally
stable for all $t \in \mathbb{R}$. -/
theorem orbitron_orbital_stability_of_spin_bound
    {M α h lam0 ω r0 p0 n0 : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hh : 0 < h) (hlam0 : 0 < lam0) (hr0 : 0 < r0) (hω : 0 < ω)
    (hp0 : p0 = M * ω * r0)
    (hcent : ω * p0 = 3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2)
    (hgeom : Real.sqrt (2 / 3) < r0 / h ∧ r0 / h < 2)
    (hn0 : n0 > ω / α + spinGeomFactor r0 h * (ω * M * r0 ^ 2)) :
    (∀ t : ℝ, HasDerivAt (relEqOrbit ω r0 p0 n0)
      (orbitronVec M α h lam0 (relEqOrbit ω r0 p0 n0 t)) t) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ z₀ : PhaseSpace,
      Metric.infDist z₀ (rotOrbit (suppPoint r0 p0 n0)) < δ →
        ∃ γ : ℝ → PhaseSpace,
          γ 0 = z₀ ∧
          (∀ t : ℝ, AwayFromPoles h (xVec (γ t))) ∧
          (∀ t : ℝ, HasDerivAt γ (orbitronVec M α h lam0 (γ t)) t) ∧
          (∀ t : ℝ, Metric.infDist (γ t) (rotOrbit (suppPoint r0 p0 n0)) < ε)) := by
  have hrel_sol := (hasDerivAt_relEqOrbit_orbitronVec_iff hM hh hr0 α lam0 ω p0 n0).mpr
    ⟨hp0, hcent⟩
  have hp_div : p0 / M = ω * r0 := by rw [hp0]; field_simp [hM.ne']
  have h34 := (freq_sq_eq_of_lagrangeMultipliers hM.ne' hr0 hp_div hcent).2
  let lam2 := α * n0 - ω
  let lam1 := dipoleCouplingK h lam0 r0 + n0 * lam2
  have hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0 :=
    (fderiv_effHamiltonian_eq_zero_iff hM.ne' hh.ne' hr0 α lam0 ω lam1 lam2 p0 n0).mpr
      ⟨hp_div, hcent, rfl, rfl⟩
  have hspin58 := (spin_bound_iff hα hh hr0 hω h34 hgeom.1).mpr hn0
  have hPD : (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef :=
    (posDef_basicQuadMatrix_iff hM hα hh hlam0 hr0 h34).mpr ⟨hgeom, hspin58⟩
  exact ⟨hrel_sol, exists_orbitron_global_stable_solution hM hα hh hlam0 hr0 hcrit hPD⟩

/-- **Main Physical Existence & Stability Theorem (Section 5 Nd-Fe-B Realization)**:
There exist concrete positive physical parameters $(M, \alpha, h, \lambda_0, r_0, \omega, p_0, n_0)$
realized by Section 5's Nd-Fe-B permanent-magnet configuration such that `relEqOrbit ω r0 p0 n0` is
a non-degenerate circular relative equilibrium of the purely magnetostatic Orbitron Hamiltonian
system `orbitronVec M α h lam0` whose symmetry orbit `rotOrbit (suppPoint r0 p0 n0)` is two-sided
nonlinearly orbitally stable with global pole-free solutions for all nearby initial states. -/
theorem exists_stable_magnetic_orbital_motion :
    ∃ (M α h lam0 r0 ω p0 n0 : ℝ) (K_lip : ℝ≥0)
      (hlip : LipschitzWith K_lip (regOrbitronVec M α h lam0 r0 p0 n0)),
      0 < M ∧ 0 < α ∧ 0 < h ∧ 0 < lam0 ∧ 0 < r0 ∧ 0 < ω ∧
      (∀ t : ℝ, HasDerivAt (relEqOrbit ω r0 p0 n0)
        (orbitronVec M α h lam0 (relEqOrbit ω r0 p0 n0 t)) t) ∧
      PaperLib.Flow.IsTwoSidedSetOrbitallyStable
        (TauCeti.flowOfLipschitz (regOrbitronVec M α h lam0 r0 p0 n0) hlip)
        (rotOrbit (suppPoint r0 p0 n0)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ z₀ : PhaseSpace,
        Metric.infDist z₀ (rotOrbit (suppPoint r0 p0 n0)) < δ →
          ∃ γ : ℝ → PhaseSpace,
            γ 0 = z₀ ∧
            (∀ t : ℝ, AwayFromPoles h (xVec (γ t))) ∧
            (∀ t : ℝ, HasDerivAt γ (orbitronVec M α h lam0 (γ t)) t) ∧
            (∀ t : ℝ, Metric.infDist (γ t) (rotOrbit (suppPoint r0 p0 n0)) < ε)) := by
  obtain ⟨ω, p0, n0, lam1, lam2, hM, hα, hh, hlam0, hr0, hω, -, hcrit, hPD, -⟩ :=
    exists_ndfeb_orbitron_parameters
  let d : ℝ := 14 / 1000
  let l : ℝ := 6 / 1000
  let M : ℝ := 7400 * Real.pi * (d / 2) ^ 2 * l
  let α : ℝ := 1 / (M * (3 * (d / 2) ^ 2 + l ^ 2) / 12)
  let lam0 : ℝ := (4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ)) * (176 / 10) * (18 / 100)
  have hmult :=
    (fderiv_effHamiltonian_eq_zero_iff hM.ne' hh.ne' hr0 α lam0 ω lam1 lam2 p0 n0).mp hcrit
  have hp0_eq : p0 = M * ω * (3 / 40) := by
    rw [(div_eq_iff hM.ne').mp hmult.1]; ring
  have hrel_sol :=
    (hasDerivAt_relEqOrbit_orbitronVec_iff hM hh hr0 α lam0 ω p0 n0).mpr ⟨hp0_eq, hmult.2.1⟩
  obtain ⟨K_lip, hlip, htwo, -⟩ :=
    exists_orbitron_orbitally_stable_flow hM hα hh hlam0 hr0 hcrit hPD
  exact ⟨M, α, 1 / 20, lam0, 3 / 40, ω, p0, n0, K_lip, hlip, hM, hα, hh, hlam0, hr0, hω,
    hrel_sol, htwo, exists_orbitron_global_stable_solution hM hα hh hlam0 hr0 hcrit hPD⟩

end

end Papers.arxiv_1205_4203
