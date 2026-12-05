module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregg M. Gallatin, Ben McMorran,
   "Propagation of Vortex Electron Wave Functions in a Magnetic Field", arXiv:1202.5462 (v1),
   https://arxiv.org/abs/1202.5462v1, DOI: https://doi.org/10.1103/PhysRevA.86.012701. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.PDE.Schrodinger.Dispersive
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exact Magnetic Propagator and Rotating-Frame Lagrangian

This module formalizes Section 3 (Equations `(2.5)`–`(2.10)`) of Gallatin and McMorran,
*Propagation of Vortex Electron Wave Functions in a Magnetic Field*, using standard Lean axioms:

1. The 3D symmetric-gauge vector potential `symmGauge3 B` for a uniform axial magnetic field
   `(0, 0, B)`, together with its curl and divergence.
2. The classical magnetic Lagrangian `magneticLagrangian s m e A r v`, its transformation under
   the rotating frame `rotFrame` (`(2.7)`), its Legendre relation
   `H = ‖p - (s * e) • A r‖ ^ 2 / (2 * m)` for canonical momentum `p = m • v + (s * e) • A r`,
   and explicit counterexamples for the `(2.5)`/`(2.6)` sign discrepancy and the
   kinetic-vs-canonical momentum slip.
3. The exact magnetic propagator `magneticPropagator` (`(2.8)`), the free propagator
   `freePropagator` (`(2.10)`) identified with `TauCeti.schrodingerKernel`, the punctured
   zero-field limit `ω → 0`, and verification that `magneticPropagator` solves the symmetric-gauge
   Schrödinger equation while flipping the cross-phase sign fails the `+ω / 2` equation.
-/

public section

namespace Papers.arxiv_1202_5462

open scoped RealInnerProductSpace Topology
open Filter Laplacian

/-! ### 1. Spatial Carrier and Symmetric Gauge Vector Potential -/

/-- Three-dimensional Euclidean space with coordinates `r 0 = x`, `r 1 = y`, `r 2 = z`. -/
abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)

/-- Three-dimensional curl of a vector field on `Euclid3`, evaluated via Fréchet derivatives along
the standard coordinate unit vectors. -/
noncomputable def curl3 (A : Euclid3 → Euclid3) (r : Euclid3) : Fin 3 → ℝ :=
  ![fderiv ℝ A r (EuclideanSpace.single 1 1) 2 - fderiv ℝ A r (EuclideanSpace.single 2 1) 1,
    fderiv ℝ A r (EuclideanSpace.single 2 1) 0 - fderiv ℝ A r (EuclideanSpace.single 0 1) 2,
    fderiv ℝ A r (EuclideanSpace.single 0 1) 1 - fderiv ℝ A r (EuclideanSpace.single 1 1) 0]

/-- Unapplied definition of `curl3`. -/
theorem curl3_def :
    curl3 = fun (A : Euclid3 → Euclid3) (r : Euclid3) ↦
      ![fderiv ℝ A r (EuclideanSpace.single 1 1) 2 - fderiv ℝ A r (EuclideanSpace.single 2 1) 1,
        fderiv ℝ A r (EuclideanSpace.single 2 1) 0 - fderiv ℝ A r (EuclideanSpace.single 0 1) 2,
        fderiv ℝ A r (EuclideanSpace.single 0 1) 1 -
          fderiv ℝ A r (EuclideanSpace.single 1 1) 0] :=
  (rfl)

/-- Coordinate expression for `curl3`. -/
@[simp]
theorem curl3_apply (A : Euclid3 → Euclid3) (r : Euclid3) :
    curl3 A r =
      ![fderiv ℝ A r (EuclideanSpace.single 1 1) 2 - fderiv ℝ A r (EuclideanSpace.single 2 1) 1,
        fderiv ℝ A r (EuclideanSpace.single 2 1) 0 - fderiv ℝ A r (EuclideanSpace.single 0 1) 2,
        fderiv ℝ A r (EuclideanSpace.single 0 1) 1 -
          fderiv ℝ A r (EuclideanSpace.single 1 1) 0] :=
  (rfl)

/-- Three-dimensional divergence of a vector field on `Euclid3`. -/
noncomputable def div3 (A : Euclid3 → Euclid3) (r : Euclid3) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ A r (EuclideanSpace.single i 1) i

/-- Unapplied definition of `div3`. -/
theorem div3_def :
    div3 = fun (A : Euclid3 → Euclid3) (r : Euclid3) ↦
      ∑ i : Fin 3, fderiv ℝ A r (EuclideanSpace.single i 1) i :=
  (rfl)

/-- Evaluation formula for `div3`. -/
@[simp]
theorem div3_apply (A : Euclid3 → Euclid3) (r : Euclid3) :
    div3 A r = ∑ i : Fin 3, fderiv ℝ A r (EuclideanSpace.single i 1) i :=
  (rfl)

/-- Symmetric gauge vector potential `A(r) = (-(B / 2) y, (B / 2) x, 0)` for a uniform magnetic
field `(0, 0, B)` along the `z`-axis. -/
noncomputable def symmGauge3 (B : ℝ) (r : Euclid3) : Euclid3 :=
  !₂[-(B / 2) * r 1, (B / 2) * r 0, 0]

/-- Unapplied definition of `symmGauge3`. -/
theorem symmGauge3_def (B : ℝ) :
    symmGauge3 B = fun (r : Euclid3) ↦ !₂[-(B / 2) * r 1, (B / 2) * r 0, 0] :=
  (rfl)

/-- Evaluation formula for `symmGauge3`. -/
@[simp]
theorem symmGauge3_apply (B : ℝ) (r : Euclid3) :
    symmGauge3 B r = !₂[-(B / 2) * r 1, (B / 2) * r 0, 0] :=
  (rfl)

private noncomputable def symmGauge3CLM (B : ℝ) : Euclid3 →L[ℝ] Euclid3 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi
      ![-(B / 2) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1,
        (B / 2) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0,
        0])

private theorem symmGauge3CLM_apply (B : ℝ) (r : Euclid3) :
    symmGauge3CLM B r = symmGauge3 B r := by
  ext i
  fin_cases i <;> simp [symmGauge3CLM]

private theorem hasFDerivAt_symmGauge3 (B : ℝ) (r : Euclid3) :
    HasFDerivAt (symmGauge3 B) (symmGauge3CLM B) r := by
  simpa only [funext (symmGauge3CLM_apply B)] using (symmGauge3CLM B).hasFDerivAt

/-- `symmGauge3 B` is everywhere differentiable and its Fréchet derivative equals itself. -/
theorem fderiv_symmGauge3_apply (B : ℝ) (r v : Euclid3) :
    fderiv ℝ (symmGauge3 B) r v = symmGauge3 B v := by
  rw [(hasFDerivAt_symmGauge3 B r).fderiv, symmGauge3CLM_apply]

/-- The curl of `symmGauge3 B` is the uniform field `![0, 0, B]`. -/
theorem curl3_symmGauge3 (B : ℝ) (r : Euclid3) : curl3 (symmGauge3 B) r = ![0, 0, B] := by
  ext i
  fin_cases i <;> simp [curl3, fderiv_symmGauge3_apply]

/-- The symmetric gauge vector potential is divergence-free. -/
theorem div3_symmGauge3 (B : ℝ) (r : Euclid3) : div3 (symmGauge3 B) r = 0 := by
  simp [div3, Fin.sum_univ_three, fderiv_symmGauge3_apply]

/-! ### 2. Classical Magnetic Lagrangian, Rotating Frame, and Sign Consistency -/

/-- Classical magnetic Lagrangian `(1 / 2) * m * ‖v‖ ^ 2 + s * e * ⟪A r, v⟫`, parameterized by
the coupling sign `s` (`s = -1` for `-e A · v` and `s = 1` for `+e A · v`). -/
noncomputable def magneticLagrangian (s m e : ℝ) (A : Euclid3 → Euclid3) (r v : Euclid3) : ℝ :=
  (1 / 2) * m * ‖v‖ ^ 2 + s * e * ⟪A r, v⟫

/-- Unapplied definition of `magneticLagrangian`. -/
theorem magneticLagrangian_def (s m e : ℝ) (A : Euclid3 → Euclid3) :
    magneticLagrangian s m e A = fun (r v : Euclid3) ↦ (1 / 2) * m * ‖v‖ ^ 2 + s * e * ⟪A r, v⟫ :=
  (rfl)

/-- Evaluation formula for `magneticLagrangian`. -/
@[simp]
theorem magneticLagrangian_apply (s m e : ℝ) (A : Euclid3 → Euclid3) (r v : Euclid3) :
    magneticLagrangian s m e A r v = (1 / 2) * m * ‖v‖ ^ 2 + s * e * ⟪A r, v⟫ :=
  (rfl)

/-- Evaluation of `magneticLagrangian` in the symmetric gauge `symmGauge3 B`. -/
theorem magneticLagrangian_symmGauge3 (s m e B : ℝ) (r v : Euclid3) :
    magneticLagrangian s m e (symmGauge3 B) r v =
      (1 / 2) * m * ‖v‖ ^ 2 + s * (e * B / 2) * (r 0 * v 1 - r 1 * v 0) := by
  simp only [magneticLagrangian_apply, EuclideanSpace.inner_eq_star_dotProduct, symmGauge3_apply,
    star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Planar rotation `(cos θ X₀ + sin θ X₁, -sin θ X₀ + cos θ X₁, X₂)` defining a rotating
coordinate frame in the `xy`-plane. -/
noncomputable def rotFrame (θ : ℝ) (X : Euclid3) : Euclid3 :=
  !₂[Real.cos θ * X 0 + Real.sin θ * X 1,
     -Real.sin θ * X 0 + Real.cos θ * X 1,
     X 2]

/-- Unapplied definition of `rotFrame`. -/
theorem rotFrame_def (θ : ℝ) :
    rotFrame θ = fun (X : Euclid3) ↦
      !₂[Real.cos θ * X 0 + Real.sin θ * X 1,
         -Real.sin θ * X 0 + Real.cos θ * X 1,
         X 2] :=
  (rfl)

/-- Evaluation formula for `rotFrame`. -/
@[simp]
theorem rotFrame_apply (θ : ℝ) (X : Euclid3) :
    rotFrame θ X =
      !₂[Real.cos θ * X 0 + Real.sin θ * X 1,
         -Real.sin θ * X 0 + Real.cos θ * X 1,
         X 2] :=
  (rfl)

/-- `rotFrame θ` preserves the squared Euclidean norm. -/
theorem norm_sq_rotFrame (θ : ℝ) (X : Euclid3) : ‖rotFrame θ X‖ ^ 2 = ‖X‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, rotFrame_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination (X 0 ^ 2 + X 1 ^ 2) * hsc

private theorem hasDerivAt_euclid3 {f : ℝ → Euclid3} {v : Euclid3} {t : ℝ} :
    HasDerivAt f v t ↔ ∀ i : Fin 3, HasDerivAt (fun u ↦ f u i) (v i) t := by
  constructor
  · intro hf i
    exact (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hf
  · intro hi
    let f' : ℝ →L[ℝ] Euclid3 := ContinuousLinearMap.toSpanSingleton ℝ v
    suffices h : HasFDerivAt f f' t by
      simpa [f', hasDerivAt_iff_hasFDerivAt] using h
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    have hci := (hi i).hasFDerivAt.hasFDerivWithinAt (s := Set.univ)
    convert hci using 1
    ext
    simp [f', smul_eq_mul]

/-- Rotating-frame reduction: for `s ^ 2 = 1`, `m ≠ 0`, `α = e * B / (2 * m)`, and
`x u = rotFrame (s * α * u) (X u)`, the magnetic Lagrangian in `symmGauge3 B` reduces to the
harmonic oscillator Lagrangian in `X 0, X 1` and free kinetic energy in `X 2`. -/
theorem magneticLagrangian_rotFrame {s m e B : ℝ} (hs : s ^ 2 = 1) (hm : m ≠ 0)
    {X : ℝ → Euclid3} {t : ℝ} (hX : DifferentiableAt ℝ X t) :
    let α := e * B / (2 * m)
    let x := fun u ↦ rotFrame (s * α * u) (X u)
    magneticLagrangian s m e (symmGauge3 B) (x t) (deriv x t) =
      (1 / 2) * m * ‖deriv X t‖ ^ 2 -
        (1 / 2) * m * α ^ 2 * (X t 0 ^ 2 + X t 1 ^ 2) := by
  intro α x
  have hXi : ∀ i : Fin 3, HasDerivAt (fun u ↦ X u i) (deriv X t i) t :=
    fun i ↦ (hasDerivAt_euclid3.mp hX.hasDerivAt) i
  have hθ : HasDerivAt (fun u ↦ s * α * u) (s * α) t := by
    simpa using (hasDerivAt_id t).const_mul (s * α)
  have hcos : HasDerivAt (fun u ↦ Real.cos (s * α * u))
      (-Real.sin (s * α * t) * (s * α)) t :=
    (Real.hasDerivAt_cos (s * α * t)).comp t hθ
  have hsin : HasDerivAt (fun u ↦ Real.sin (s * α * u))
      (Real.cos (s * α * t) * (s * α)) t :=
    (Real.hasDerivAt_sin (s * α * t)).comp t hθ
  let θ := s * α * t
  let v0 : ℝ := Real.cos θ * deriv X t 0 + Real.sin θ * deriv X t 1 +
    s * α * (-Real.sin θ * X t 0 + Real.cos θ * X t 1)
  let v1 : ℝ := -Real.sin θ * deriv X t 0 + Real.cos θ * deriv X t 1 -
    s * α * (Real.cos θ * X t 0 + Real.sin θ * X t 1)
  let v : Euclid3 := !₂[v0, v1, deriv X t 2]
  have hx0 : HasDerivAt (fun u ↦ x u 0) (v 0) t := by
    have h0 := (hcos.mul (hXi 0)).add (hsin.mul (hXi 1))
    convert h0 using 1
    · ext u; simp [x]
    · simp only [v, v0, θ, Matrix.cons_val_zero]; ring
  have hx1 : HasDerivAt (fun u ↦ x u 1) (v 1) t := by
    have h1 := (hsin.neg.mul (hXi 0)).add (hcos.mul (hXi 1))
    convert h1 using 1
    · ext u; simp [x]
    · simp only [v, v1, θ, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.neg_apply]; ring
  have hx2 : HasDerivAt (fun u ↦ x u 2) (v 2) t := by
    simpa [x, v] using hXi 2
  have hdx : HasDerivAt x v t := by
    refine hasDerivAt_euclid3.mpr fun i ↦ ?_
    fin_cases i
    · exact hx0
    · exact hx1
    · exact hx2
  rw [hdx.deriv, magneticLagrangian_symmGauge3]
  have hnormx : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hnormX : ‖deriv X t‖ ^ 2 = deriv X t 0 ^ 2 + deriv X t 1 ^ 2 + deriv X t 2 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [hnormx, hnormX]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have heB : e * B / 2 = m * α := by
    dsimp [α]; field_simp [hm]
  simp only [x, v, v0, v1, rotFrame_apply, θ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [heB]
  have hid :
      (1 / 2) * m * ((Real.cos θ * deriv X t 0 + Real.sin θ * deriv X t 1 +
          s * α * (-Real.sin θ * X t 0 + Real.cos θ * X t 1)) ^ 2 +
        (-Real.sin θ * deriv X t 0 + Real.cos θ * deriv X t 1 -
          s * α * (Real.cos θ * X t 0 + Real.sin θ * X t 1)) ^ 2 +
        deriv X t 2 ^ 2) +
      s * (m * α) * ((Real.cos θ * X t 0 + Real.sin θ * X t 1) *
          (-Real.sin θ * deriv X t 0 + Real.cos θ * deriv X t 1 -
            s * α * (Real.cos θ * X t 0 + Real.sin θ * X t 1)) -
        (-Real.sin θ * X t 0 + Real.cos θ * X t 1) *
          (Real.cos θ * deriv X t 0 + Real.sin θ * deriv X t 1 +
            s * α * (-Real.sin θ * X t 0 + Real.cos θ * X t 1))) =
      (1 / 2) * m * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          (deriv X t 0 ^ 2 + deriv X t 1 ^ 2) + deriv X t 2 ^ 2) -
        (1 / 2) * m * (s ^ 2 * α ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          (X t 0 ^ 2 + X t 1 ^ 2) := by
    ring
  rw [hid, hsc, hs]
  ring

/-- Velocity derivative of `magneticLagrangian`, identifying canonical momentum
`p = m • v + (s * e) • A r`. -/
theorem hasFDerivAt_magneticLagrangian_vel (s m e : ℝ) (A : Euclid3 → Euclid3) (r v : Euclid3) :
    HasFDerivAt (fun w ↦ magneticLagrangian s m e A r w)
      (innerSL ℝ (m • v + (s * e) • A r)) v := by
  have h1 : HasFDerivAt (fun w : Euclid3 ↦ ((1 / 2) * m) * ‖w‖ ^ 2)
      (((1 / 2) * m) • (2 • innerSL ℝ v)) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul ((1 / 2) * m)
  have h2 : HasFDerivAt (fun w : Euclid3 ↦ (s * e) * ⟪A r, w⟫)
      ((s * e) • innerSL ℝ (A r)) v :=
    (innerSL ℝ (A r)).hasFDerivAt.const_mul (s * e)
  refine (h1.add h2).congr_fderiv ?_
  ext w
  simp [two_smul]
  ring

/-- Legendre transformation of `magneticLagrangian`: for canonical momentum
`p = m • v + (s * e) • A r` and `m ≠ 0`, `⟪p, v⟫ - L(r, v) = ‖p - (s * e) • A r‖ ^ 2 / (2 * m)`. -/
theorem legendre_magneticLagrangian (s : ℝ) {m : ℝ} (hm : m ≠ 0) (e : ℝ)
    (A : Euclid3 → Euclid3) (r v : Euclid3) :
    let p := m • v + (s * e) • A r
    ⟪p, v⟫ - magneticLagrangian s m e A r v = ‖p - (s * e) • A r‖ ^ 2 / (2 * m) := by
  intro p
  have hp : p - (s * e) • A r = m • v := by simp [p]
  rw [hp, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [p, magneticLagrangian_apply, inner_add_left, inner_smul_left, starRingEnd_apply,
    star_trivial, real_inner_self_eq_norm_sq]
  rw [eq_div_iff (mul_ne_zero two_ne_zero hm)]
  ring

/-- Sign-mismatch counterexample: when `e * B ≠ 0`, the `-e A · v` Lagrangian (`s = -1`) and
`+e A · v` Lagrangian (`s = +1`) disagree in `symmGauge3 B`. -/
theorem lagrangian_sign_mismatch_counterexample {m e B : ℝ} (heB : e * B ≠ 0) :
    ∃ r v : Euclid3,
      magneticLagrangian (-1) m e (symmGauge3 B) r v ≠
        magneticLagrangian 1 m e (symmGauge3 B) r v := by
  refine ⟨!₂[1, 0, 0], !₂[0, 1, 0], ?_⟩
  simp only [magneticLagrangian_symmGauge3, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro h
  apply heB
  linarith

/-- Kinetic-vs-canonical momentum counterexample: for `s ≠ 0` and `e * B ≠ 0`, the kinetic
momentum `m • v` differs from the canonical momentum `m • v + (s * e) • symmGauge3 B r`. -/
theorem canonical_momentum_slip_counterexample {s m e B : ℝ} (hs : s ≠ 0) (heB : e * B ≠ 0)
    (v : Euclid3) :
    ∃ r : Euclid3, m • v ≠ m • v + (s * e) • symmGauge3 B r := by
  refine ⟨!₂[1, 0, 0], ?_⟩
  intro h
  have h1 := congrArg (fun u : Euclid3 ↦ u 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, symmGauge3_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one] at h1
  have hzero : s * (e * B) = 0 := by linarith
  exact (mul_ne_zero hs heB) hzero

/-- Hamiltonian slip counterexample: substituting `p = m • v` (at `v = 0`) into
`‖p - (s * e) • A r‖ ^ 2 / (2 * m)` violates the Legendre identity when `s ≠ 0`, `m ≠ 0`,
and `e * B ≠ 0`. -/
theorem canonical_momentum_hamiltonian_slip_counterexample {s m e B : ℝ} (hs : s ≠ 0)
    (hm : m ≠ 0) (heB : e * B ≠ 0) :
    ∃ r v : Euclid3,
      ⟪m • v, v⟫ - magneticLagrangian s m e (symmGauge3 B) r v ≠
        ‖m • v - (s * e) • symmGauge3 B r‖ ^ 2 / (2 * m) := by
  refine ⟨!₂[1, 0, 0], 0, ?_⟩
  rw [smul_zero, inner_zero_left, zero_sub, magneticLagrangian_symmGauge3, norm_zero, zero_sub,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [symmGauge3_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    mul_one, add_zero, zero_add, sub_zero, neg_zero]
  intro h
  have hnum : (s * e) ^ 2 * (B / 2) ^ 2 = 0 :=
    (div_eq_zero_iff.mp h.symm).resolve_right (mul_ne_zero two_ne_zero hm)
  have hseB : s * (e * B) = 0 := by
    have hsq : (s * (e * B) / 2) ^ 2 = 0 := by linear_combination hnum
    linarith [sq_eq_zero_iff.mp hsq]
  exact (mul_ne_zero hs heB) hseB

/-! ### 3. Exact Magnetic Propagator (`(2.8)`), Free Limit (`(2.10)`), and PDE Check -/

/-- Exact magnetic propagator for a particle of mass `m`, cyclotron frequency `ω = e * B / m`, and
elapsed time `T = t - t'`. -/
noncomputable def magneticPropagator (m ω hbar : ℝ) (x x' : Euclid3) (T : ℝ) : ℂ :=
  ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
    ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T)) *
    Complex.exp ((Complex.I / (2 * hbar)) *
      ((m * (x 2 - x' 2) ^ 2 / T +
        (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
          ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
        m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ))

/-- Unapplied definition of `magneticPropagator`. -/
theorem magneticPropagator_def (m ω hbar : ℝ) :
    magneticPropagator m ω hbar = fun (x x' : Euclid3) (T : ℝ) ↦
      ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
        ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T)) *
        Complex.exp ((Complex.I / (2 * hbar)) *
          ((m * (x 2 - x' 2) ^ 2 / T +
            (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
            m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ)) :=
  (rfl)

/-- Evaluation formula for `magneticPropagator`. -/
theorem magneticPropagator_apply (m ω hbar : ℝ) (x x' : Euclid3) (T : ℝ) :
    magneticPropagator m ω hbar x x' T =
      ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
        ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T)) *
        Complex.exp ((Complex.I / (2 * hbar)) *
          ((m * (x 2 - x' 2) ^ 2 / T +
            (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
            m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ)) :=
  (rfl)

/-- Free-particle propagator with displacement `y = x - x'` and elapsed time `T`. -/
noncomputable def freePropagator (m hbar : ℝ) (y : Euclid3) (T : ℝ) : ℂ :=
  ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
    Complex.exp ((Complex.I / (2 * hbar)) * ((m * ‖y‖ ^ 2 / T : ℝ) : ℂ))

/-- Unapplied definition of `freePropagator`. -/
theorem freePropagator_def (m hbar : ℝ) :
    freePropagator m hbar = fun (y : Euclid3) (T : ℝ) ↦
      ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
        Complex.exp ((Complex.I / (2 * hbar)) * ((m * ‖y‖ ^ 2 / T : ℝ) : ℂ)) :=
  (rfl)

/-- Evaluation formula for `freePropagator`. -/
theorem freePropagator_apply (m hbar : ℝ) (y : Euclid3) (T : ℝ) :
    freePropagator m hbar y T =
      ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
        Complex.exp ((Complex.I / (2 * hbar)) * ((m * ‖y‖ ^ 2 / T : ℝ) : ℂ)) :=
  (rfl)

/-- Compatibility of `freePropagator` with `TauCeti.schrodingerKernel` at effective dispersion time
`hbar * T / (2 * m)`. -/
theorem freePropagator_eq_schrodingerKernel {m hbar T : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hT : 0 < T) (y : Euclid3) :
    freePropagator m hbar y T = TauCeti.schrodingerKernel (hbar * T / (2 * m)) y := by
  rw [freePropagator_apply, TauCeti.schrodingerKernel_apply, finrank_euclideanSpace_fin]
  have harg : ((2 * Real.pi * Complex.I * hbar * T / m : ℂ)).arg ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]
    have hz : (2 * Real.pi * Complex.I * hbar * T / (m : ℂ)) =
        ((2 * Real.pi * hbar * T / m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have him : (2 * Real.pi * Complex.I * hbar * T / (m : ℂ)).im =
        2 * Real.pi * hbar * T / m := by
      rw [hz]; simp
    intro ⟨_, him0⟩
    rw [him] at him0
    have hpos : 0 < 2 * Real.pi * hbar * T / m := by positivity
    linarith
  have hbase : ((4 : ℂ) * Real.pi * ((hbar * T / (2 * m) : ℝ) : ℂ) * Complex.I) =
      (2 * Real.pi * Complex.I * hbar * T / m : ℂ) := by
    push_cast
    field_simp [hm.ne']
    ring
  have hpow : (((4 : ℂ) * Real.pi * ((hbar * T / (2 * m) : ℝ) : ℂ) * Complex.I) ^
        (((3 : ℕ) : ℂ) / 2))⁻¹ =
      ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) := by
    rw [show (((3 : ℕ) : ℂ) / 2) = (3 / 2 : ℂ) by norm_num, hbase, ← Complex.inv_cpow _ _ harg]
    congr 1
    rw [inv_div]
  rw [hpow]
  congr 2
  push_cast
  field_simp [hm.ne', hhbar.ne', hT.ne']
  ring

private theorem freePropagator_ne_zero {m hbar T : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hT : T ≠ 0) (y : Euclid3) :
    freePropagator m hbar y T ≠ 0 := by
  have hbase : (m : ℂ) / (2 * Real.pi * Complex.I * hbar * T) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hhbar.ne')) (Complex.ofReal_ne_zero.mpr hT))
  rw [freePropagator_apply]
  exact mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hbase)
    (Complex.exp_ne_zero _)

/-- Zero-field limit: along the punctured neighborhood `ω ∈ 𝓝[≠] 0`,
`magneticPropagator m ω hbar x x' T` converges to `freePropagator m hbar (x - x') T`. -/
theorem tendsto_magneticPropagator_zero {m hbar T : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hT : T ≠ 0) (x x' : Euclid3) :
    Tendsto (fun ω ↦ magneticPropagator m ω hbar x x' T)
      (𝓝[≠] 0) (𝓝 (freePropagator m hbar (x - x') T)) := by
  have hfree_ne : freePropagator m hbar (x - x') T ≠ 0 :=
    freePropagator_ne_zero hm hhbar hT (x - x')
  have hmul : Tendsto (fun ω : ℝ ↦ ω / 2 * T) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun ω : ℝ ↦ ω / 2 * T) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun ω hω ↦ ?_)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hω ⊢
      exact mul_ne_zero (div_ne_zero hω two_ne_zero) hT
  have hsin_real : Tendsto (fun ω : ℝ ↦ (ω / 2 * T) / Real.sin (ω / 2 * T)) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ ↦ (Real.sin u / u)⁻¹) (𝓝[≠] 0) (𝓝 (1 : ℝ)⁻¹) :=
      Real.tendsto_sin_div_nhdsNE_zero.inv₀ one_ne_zero
    rw [inv_one] at h1
    refine (h1.comp hmul).congr (fun ω ↦ ?_)
    simp [inv_div]
  have hsin_complex :
      Tendsto (fun ω : ℝ ↦ ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T))) (𝓝[≠] 0) (𝓝 1) := by
    have hof : Tendsto (fun ω : ℝ ↦ (((ω / 2 * T) / Real.sin (ω / 2 * T) : ℝ) : ℂ))
        (𝓝[≠] 0) (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hsin_real
    refine hof.congr (fun ω ↦ ?_)
    rw [show (ω / 2 * T : ℂ) = ((ω / 2 * T : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    push_cast
    rfl
  have hcos : Tendsto (fun ω : ℝ ↦ Real.cos (ω / 2 * T)) (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun ω : ℝ ↦ Real.cos (ω / 2 * T)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcot_lim :
      Tendsto (fun ω : ℝ ↦ (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)))
        (𝓝[≠] 0) (𝓝 (m / T)) := by
    have hprod :
        Tendsto (fun ω : ℝ ↦ (m / T) * Real.cos (ω / 2 * T) *
          ((ω / 2 * T) / Real.sin (ω / 2 * T))) (𝓝[≠] 0) (𝓝 ((m / T) * 1 * 1)) :=
      ((tendsto_const_nhds.mul hcos).mul hsin_real)
    rw [mul_one, mul_one] at hprod
    refine hprod.congr (fun ω ↦ ?_)
    field_simp [hT]
  have hcross : Tendsto (fun ω : ℝ ↦ m * ω * (x 0 * x' 1 - x 1 * x' 0)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Continuous (fun ω : ℝ ↦ m * ω * (x 0 * x' 1 - x 1 * x' 0)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnorm : ‖x - x'‖ ^ 2 = (x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2 + (x 2 - x' 2) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hdiff_lim :
      Tendsto (fun ω : ℝ ↦
        ((m * (x 2 - x' 2) ^ 2 / T +
          (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
            ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
          m * ω * (x 0 * x' 1 - x 1 * x' 0)) - m * ‖x - x'‖ ^ 2 / T))
        (𝓝[≠] 0) (𝓝 0) := by
    have hlim :
        Tendsto (fun ω : ℝ ↦
          (m * (x 2 - x' 2) ^ 2 / T +
            (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
            m * ω * (x 0 * x' 1 - x 1 * x' 0)) - m * ‖x - x'‖ ^ 2 / T)
          (𝓝[≠] 0)
          (𝓝 ((m * (x 2 - x' 2) ^ 2 / T +
            (m / T) * ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) + 0) - m * ‖x - x'‖ ^ 2 / T)) :=
      ((tendsto_const_nhds.add (hcot_lim.mul tendsto_const_nhds)).add hcross).sub
        tendsto_const_nhds
    have heq : m * (x 2 - x' 2) ^ 2 / T +
        (m / T) * ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) + 0 - m * ‖x - x'‖ ^ 2 / T = 0 := by
      rw [hnorm]; ring
    rwa [heq] at hlim
  have hexp_ratio :
      Tendsto (fun ω : ℝ ↦
        Complex.exp ((Complex.I / (2 * hbar)) *
          (((m * (x 2 - x' 2) ^ 2 / T +
            (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
            m * ω * (x 0 * x' 1 - x 1 * x' 0)) - m * ‖x - x'‖ ^ 2 / T : ℝ) : ℂ)))
        (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp ((Complex.I / (2 * hbar)) * (r : ℂ))) := by
      fun_prop
    have h0 := (hcont.tendsto 0).comp hdiff_lim
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
    exact h0
  have hratio :
      Tendsto (fun ω ↦ magneticPropagator m ω hbar x x' T / freePropagator m hbar (x - x') T)
        (𝓝[≠] 0) (𝓝 (1 * 1)) := by
    refine (hsin_complex.mul hexp_ratio).congr (fun ω ↦ ?_)
    rw [magneticPropagator_apply, freePropagator_apply]
    have hdiff_split :
        ((m * (x 2 - x' 2) ^ 2 / T +
          (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
            ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
          m * ω * (x 0 * x' 1 - x 1 * x' 0) - m * ‖x - x'‖ ^ 2 / T : ℝ) : ℂ) =
        ((m * (x 2 - x' 2) ^ 2 / T +
          (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
            ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
          m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ) -
        ((m * ‖x - x'‖ ^ 2 / T : ℝ) : ℂ) := by push_cast; ring
    rw [hdiff_split, mul_sub, Complex.exp_sub]
    set C : ℂ := ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ)
    set E0 : ℂ := Complex.exp ((Complex.I / (2 * hbar)) * ((m * ‖x - x'‖ ^ 2 / T : ℝ) : ℂ))
    have hC0 : C ≠ 0 := by
      have hb : (m : ℂ) / (2 * Real.pi * Complex.I * hbar * T) ≠ 0 :=
        div_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne')
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
            (Complex.ofReal_ne_zero.mpr hhbar.ne')) (Complex.ofReal_ne_zero.mpr hT))
      exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hb
    have hexp0 : E0 ≠ 0 := Complex.exp_ne_zero _
    field_simp [hC0, hexp0]
  rw [mul_one] at hratio
  have hprod := hratio.mul_const (freePropagator m hbar (x - x') T)
  rw [one_mul] at hprod
  exact hprod.congr (fun ω ↦ div_mul_cancel₀ _ hfree_ne)

/-- Axial orbital angular momentum operator `L_z = -i ħ (x ∂_y - y ∂_x)` acting on complex
functions on `Euclid3`. -/
noncomputable def angMomZ (hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) : ℂ :=
  -Complex.I * hbar *
    ((r 0 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 1 1) -
      (r 1 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 0 1))

/-- Unapplied definition of `angMomZ`. -/
theorem angMomZ_def (hbar : ℝ) :
    angMomZ hbar = fun (f : Euclid3 → ℂ) (r : Euclid3) ↦
      -Complex.I * hbar *
        ((r 0 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 1 1) -
          (r 1 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 0 1)) :=
  (rfl)

/-- Evaluation formula for `angMomZ`. -/
@[simp]
theorem angMomZ_apply (hbar : ℝ) (f : Euclid3 → ℂ) (r : Euclid3) :
    angMomZ hbar f r =
      -Complex.I * hbar *
        ((r 0 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 1 1) -
          (r 1 : ℂ) * fderiv ℝ f r (EuclideanSpace.single 0 1)) :=
  (rfl)

/-- Magnetic propagator with flipped cross-phase sign `-m * ω * (x 0 * x' 1 - x 1 * x' 0)`,
corresponding to the opposite coupling `-(ω / 2) * L_z`. -/
noncomputable def magneticPropagatorOppositeCross (m ω hbar : ℝ) (x x' : Euclid3) (T : ℝ) : ℂ :=
  ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
    ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T)) *
    Complex.exp ((Complex.I / (2 * hbar)) *
      ((m * (x 2 - x' 2) ^ 2 / T +
        (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
          ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) -
        m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ))

/-- Unapplied definition of `magneticPropagatorOppositeCross`. -/
theorem magneticPropagatorOppositeCross_def (m ω hbar : ℝ) :
    magneticPropagatorOppositeCross m ω hbar = fun (x x' : Euclid3) (T : ℝ) ↦
      ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
        ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T)) *
        Complex.exp ((Complex.I / (2 * hbar)) *
          ((m * (x 2 - x' 2) ^ 2 / T +
            (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) -
            m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ)) :=
  (rfl)

/-- Evaluation formula for `magneticPropagatorOppositeCross`. -/
theorem magneticPropagatorOppositeCross_apply (m ω hbar : ℝ) (x x' : Euclid3) (T : ℝ) :
    magneticPropagatorOppositeCross m ω hbar x x' T =
      ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
        ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T)) *
        Complex.exp ((Complex.I / (2 * hbar)) *
          ((m * (x 2 - x' 2) ^ 2 / T +
            (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) -
            m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ)) :=
  (rfl)

private noncomputable def quadPhase (a0 a2 b0 b1 : ℝ) (x' y : Euclid3) : ℝ :=
  a0 * ((y 0 - x' 0) ^ 2 + (y 1 - x' 1) ^ 2) +
    a2 * (y 2 - x' 2) ^ 2 + b0 * y 0 + b1 * y 1

private noncomputable def coordProj (i : Fin 3) : Euclid3 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i

private theorem coordProj_apply (i : Fin 3) (x : Euclid3) : coordProj i x = x i :=
  rfl

private noncomputable def quadPhaseCLM (a0 a2 b0 b1 : ℝ) (x' y : Euclid3) : Euclid3 →L[ℝ] ℝ :=
  (2 * a0 * (y 0 - x' 0) + b0) • coordProj 0 +
    (2 * a0 * (y 1 - x' 1) + b1) • coordProj 1 +
    (2 * a2 * (y 2 - x' 2)) • coordProj 2

private theorem quadPhaseCLM_apply (a0 a2 b0 b1 : ℝ) (x' y w : Euclid3) :
    quadPhaseCLM a0 a2 b0 b1 x' y w =
      (2 * a0 * (y 0 - x' 0) + b0) * w 0 +
        (2 * a0 * (y 1 - x' 1) + b1) * w 1 +
        (2 * a2 * (y 2 - x' 2)) * w 2 := by
  simp [quadPhaseCLM, coordProj_apply, smul_eq_mul]

private theorem hasFDerivAt_quadPhase (a0 a2 b0 b1 : ℝ) (x' y : Euclid3) :
    HasFDerivAt (quadPhase a0 a2 b0 b1 x') (quadPhaseCLM a0 a2 b0 b1 x' y) y := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun z : Euclid3 ↦ z i) (coordProj i) y :=
    fun i ↦ (coordProj i).hasFDerivAt
  have h0 : HasFDerivAt (fun z : Euclid3 ↦ a0 * (z 0 - x' 0) ^ 2)
      ((2 * a0 * (y 0 - x' 0)) • coordProj 0) y := by
    convert (((hp 0).sub_const (x' 0)).pow 2).const_mul a0 using 1
    ext w; simp [coordProj_apply, smul_eq_mul]; ring
  have h1 : HasFDerivAt (fun z : Euclid3 ↦ a0 * (z 1 - x' 1) ^ 2)
      ((2 * a0 * (y 1 - x' 1)) • coordProj 1) y := by
    convert (((hp 1).sub_const (x' 1)).pow 2).const_mul a0 using 1
    ext w; simp [coordProj_apply, smul_eq_mul]; ring
  have h2 : HasFDerivAt (fun z : Euclid3 ↦ a2 * (z 2 - x' 2) ^ 2)
      ((2 * a2 * (y 2 - x' 2)) • coordProj 2) y := by
    convert (((hp 2).sub_const (x' 2)).pow 2).const_mul a2 using 1
    ext w; simp [coordProj_apply, smul_eq_mul]; ring
  convert (((h0.add h1).add h2).add ((hp 0).const_mul b0)).add ((hp 1).const_mul b1) using 1
  · ext z; simp [quadPhase]; ring
  · ext w; simp [quadPhaseCLM, coordProj_apply, smul_eq_mul]; ring

private theorem differentiable_quadPhaseCLM (a0 a2 b0 b1 : ℝ) (x' : Euclid3) :
    Differentiable ℝ (quadPhaseCLM a0 a2 b0 b1 x') := by
  have hp : ∀ i : Fin 3, Differentiable ℝ (fun z : Euclid3 ↦ z i) :=
    fun i ↦ (coordProj i).differentiable
  have hc0 : Differentiable ℝ (fun y : Euclid3 ↦ 2 * a0 * (y 0 - x' 0) + b0) :=
    (((hp 0).sub (differentiable_const _)).const_mul _).add (differentiable_const _)
  have hc1 : Differentiable ℝ (fun y : Euclid3 ↦ 2 * a0 * (y 1 - x' 1) + b1) :=
    (((hp 1).sub (differentiable_const _)).const_mul _).add (differentiable_const _)
  have hc2 : Differentiable ℝ (fun y : Euclid3 ↦ 2 * a2 * (y 2 - x' 2)) :=
    ((hp 2).sub (differentiable_const _)).const_mul _
  exact ((hc0.smul_const (coordProj 0)).add (hc1.smul_const (coordProj 1))).add
    (hc2.smul_const (coordProj 2))

private noncomputable def quadKernel (A : ℂ) (β : ℂ) (a0 a2 b0 b1 : ℝ) (x' y : Euclid3) : ℂ :=
  A * Complex.exp (β * (quadPhase a0 a2 b0 b1 x' y : ℂ))

private theorem hasFDerivAt_quadKernel (A β : ℂ) (a0 a2 b0 b1 : ℝ) (x' y : Euclid3) :
    HasFDerivAt (quadKernel A β a0 a2 b0 b1 x')
      ((quadPhaseCLM a0 a2 b0 b1 x' y).smulRight
        (β * quadKernel A β a0 a2 b0 b1 x' y)) y := by
  have hc : HasFDerivAt (fun z : Euclid3 ↦ β * (quadPhase a0 a2 b0 b1 x' z : ℂ))
      (β • (Complex.ofRealCLM.comp (quadPhaseCLM a0 a2 b0 b1 x' y))) y :=
    (Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_quadPhase a0 a2 b0 b1 x' y)).const_smul β
  have hexp := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp y hc
  refine (hexp.const_mul A).congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    Complex.ofRealCLM_apply, Complex.real_smul, smul_eq_mul, quadKernel]
  ring

private theorem fderiv_quadKernel_single (A β : ℂ) (a0 a2 b0 b1 : ℝ) (x' y : Euclid3)
    (i : Fin 3) :
    fderiv ℝ (quadKernel A β a0 a2 b0 b1 x') y (EuclideanSpace.single i 1) =
      (quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single i 1) : ℂ) *
        (β * quadKernel A β a0 a2 b0 b1 x' y) := by
  rw [(hasFDerivAt_quadKernel A β a0 a2 b0 b1 x' y).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

private theorem laplacian_quadKernel (A β : ℂ) (a0 a2 b0 b1 : ℝ) (x' x : Euclid3) :
    Δ (quadKernel A β a0 a2 b0 b1 x') x =
      (((2 * a0 + 2 * a0 + 2 * a2 : ℝ) : ℂ) * β +
        (((2 * a0 * (x 0 - x' 0) + b0 : ℝ) : ℂ) ^ 2 +
          ((2 * a0 * (x 1 - x' 1) + b1 : ℝ) : ℂ) ^ 2 +
          ((2 * a2 * (x 2 - x' 2) : ℝ) : ℂ) ^ 2) * β ^ 2) *
        quadKernel A β a0 a2 b0 b1 x' x := by
  let g := quadKernel A β a0 a2 b0 b1 x'
  have hg_diff : Differentiable ℝ g := fun y ↦
    (hasFDerivAt_quadKernel A β a0 a2 b0 b1 x' y).differentiableAt
  have hfg_eq : fderiv ℝ g = fun y ↦
      ContinuousLinearMap.smulRightL ℝ Euclid3 ℂ
        (quadPhaseCLM a0 a2 b0 b1 x' y) (β * g y) := by
    ext y w
    rw [(hasFDerivAt_quadKernel A β a0 a2 b0 b1 x' y).fderiv]
    simp [g]
  have hfg_diff : DifferentiableAt ℝ (fderiv ℝ g) x := by
    rw [hfg_eq]
    have hb := (ContinuousLinearMap.smulRightL ℝ Euclid3 ℂ).isBoundedBilinearMap.differentiableAt
      (quadPhaseCLM a0 a2 b0 b1 x' x, β * g x)
    exact hb.comp x ((differentiable_quadPhaseCLM a0 a2 b0 b1 x' x).prodMk
      ((hg_diff x).const_mul β))
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 3) ℝ) hfg_diff]
  simp only [EuclideanSpace.basisFun_apply, Fin.sum_univ_three]
  have hderiv_dir : ∀ i : Fin 3,
      fderiv ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
        ((fderiv ℝ (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) : ℝ) : ℂ) * (β * g x) +
          (quadPhaseCLM a0 a2 b0 b1 x' x (EuclideanSpace.single i 1) : ℂ) ^ 2 * β ^ 2 * g x := by
    intro i
    have heq : (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) =
        fun y ↦ ((quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single i 1) : ℝ) : ℂ) *
          (β * g y) := by
      ext y; exact fderiv_quadKernel_single A β a0 a2 b0 b1 x' y i
    rw [heq]
    have hL1_diff : DifferentiableAt ℝ
        (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single i 1)) x := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1) :
          (Euclid3 →L[ℝ] ℝ) →L[ℝ] ℝ).differentiableAt.comp x
          (differentiable_quadPhaseCLM a0 a2 b0 b1 x' x))
    have hL1C : HasFDerivAt
        (fun y ↦ ((quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single i 1) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp
          (fderiv ℝ (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single i 1)) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hL1_diff.hasFDerivAt
    have hg1 : HasFDerivAt (fun y ↦ β * g y)
        (β • ((quadPhaseCLM a0 a2 b0 b1 x' x).smulRight (β * g x))) x :=
      (hasFDerivAt_quadKernel A β a0 a2 b0 b1 x' x).const_smul β
    rw [(hL1C.fun_mul hg1).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.smulRight_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [hderiv_dir 0, hderiv_dir 1, hderiv_dir 2]
  have hp0 : fderiv ℝ (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single 0 1)) x
      (EuclideanSpace.single 0 1) = 2 * a0 := by
    have hlin : HasFDerivAt (fun y : Euclid3 ↦ 2 * a0 * (y 0 - x' 0) + b0)
        ((2 * a0) • coordProj 0) x := by
      have hp := ((coordProj 0).hasFDerivAt (x := x) |>.sub_const (x' 0)).const_mul (2 * a0)
      convert hp.add_const b0 using 1
      ext w; simp [coordProj_apply]
    have heqv : (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single 0 1)) =
        fun y ↦ 2 * a0 * (y 0 - x' 0) + b0 := by
      ext y; simp [quadPhaseCLM_apply]
    rw [heqv, hlin.fderiv]
    simp [coordProj_apply, smul_eq_mul]
  have hp1 : fderiv ℝ (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single 1 1)) x
      (EuclideanSpace.single 1 1) = 2 * a0 := by
    have hlin : HasFDerivAt (fun y : Euclid3 ↦ 2 * a0 * (y 1 - x' 1) + b1)
        ((2 * a0) • coordProj 1) x := by
      have hp := ((coordProj 1).hasFDerivAt (x := x) |>.sub_const (x' 1)).const_mul (2 * a0)
      convert hp.add_const b1 using 1
      ext w; simp [coordProj_apply]
    have heqv : (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single 1 1)) =
        fun y ↦ 2 * a0 * (y 1 - x' 1) + b1 := by
      ext y; simp [quadPhaseCLM_apply]
    rw [heqv, hlin.fderiv]
    simp [coordProj_apply, smul_eq_mul]
  have hp2 : fderiv ℝ (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single 2 1)) x
      (EuclideanSpace.single 2 1) = 2 * a2 := by
    have hlin : HasFDerivAt (fun y : Euclid3 ↦ 2 * a2 * (y 2 - x' 2))
        ((2 * a2) • coordProj 2) x :=
      ((coordProj 2).hasFDerivAt (x := x) |>.sub_const (x' 2)).const_mul (2 * a2)
    have heqv : (fun y ↦ quadPhaseCLM a0 a2 b0 b1 x' y (EuclideanSpace.single 2 1)) =
        fun y ↦ 2 * a2 * (y 2 - x' 2) := by
      ext y; simp [quadPhaseCLM_apply]
    rw [heqv, hlin.fderiv]
    simp [coordProj_apply, smul_eq_mul]
  rw [hp0, hp1, hp2]
  have hval0 : quadPhaseCLM a0 a2 b0 b1 x' x (EuclideanSpace.single 0 1) =
      2 * a0 * (x 0 - x' 0) + b0 := by
    simp [quadPhaseCLM_apply]
  have hval1 : quadPhaseCLM a0 a2 b0 b1 x' x (EuclideanSpace.single 1 1) =
      2 * a0 * (x 1 - x' 1) + b1 := by
    simp [quadPhaseCLM_apply]
  have hval2 : quadPhaseCLM a0 a2 b0 b1 x' x (EuclideanSpace.single 2 1) =
      2 * a2 * (x 2 - x' 2) := by
    simp [quadPhaseCLM_apply]
  rw [hval0, hval1, hval2]
  push_cast
  ring

private noncomputable def signedMagneticPropagator (s m ω hbar : ℝ) (x x' : Euclid3)
    (T : ℝ) : ℂ :=
  ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
    ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T)) *
    Complex.exp ((Complex.I / (2 * hbar)) *
      ((m * (x 2 - x' 2) ^ 2 / T +
        (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
          ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
        s * m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ))

private theorem signedMagneticPropagator_one (m ω hbar : ℝ) (y x' : Euclid3) (t : ℝ) :
    signedMagneticPropagator 1 m ω hbar y x' t = magneticPropagator m ω hbar y x' t := by
  simp [signedMagneticPropagator, magneticPropagator_apply]

private theorem signedMagneticPropagator_neg_one (m ω hbar : ℝ) (y x' : Euclid3) (t : ℝ) :
    signedMagneticPropagator (-1) m ω hbar y x' t =
      magneticPropagatorOppositeCross m ω hbar y x' t := by
  simp only [signedMagneticPropagator, magneticPropagatorOppositeCross_apply, neg_mul, one_mul]
  congr 3

private theorem hasDerivAt_propagator_time (m ω hbar : ℝ) (hm : 0 < m) (hhbar : 0 < hbar)
    {T : ℝ} (hT : T ≠ 0) (hsin : Real.sin (ω / 2 * T) ≠ 0) (x x' : Euclid3) (s : ℝ) :
    HasDerivAt (signedMagneticPropagator s m ω hbar x x')
      (((-(1 / (2 * (T : ℂ))) -
          ((ω / 2 : ℝ) : ℂ) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T))) +
        (Complex.I / (2 * hbar)) *
          ((-(m * (x 2 - x' 2) ^ 2 / T ^ 2) -
            (m * ω ^ 2 / 4) * (1 / Real.sin (ω / 2 * T) ^ 2) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) : ℝ) : ℂ)) *
        signedMagneticPropagator s m ω hbar x x' T) T := by
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  let g : ℂ → ℂ := fun t ↦ (m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)
  have hgT_slit : g (T : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    have hz : g (T : ℂ) = ((-m / (2 * Real.pi * hbar * T) : ℝ) : ℂ) * Complex.I := by
      dsimp [g]
      push_cast
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
      have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
      rw [Complex.I_sq]
      ring
    rw [hz]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, ne_eq]
    exact div_ne_zero (neg_ne_zero.mpr hm.ne')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hhbar.ne') hT)
  have hg_cderiv : HasDerivAt g (-(g T) / T) (T : ℂ) := by
    have hinv : HasDerivAt (fun t : ℂ ↦ t⁻¹) (-((T : ℂ) ^ 2)⁻¹) (T : ℂ) :=
      hasDerivAt_inv (Complex.ofReal_ne_zero.mpr hT)
    have hcm := hinv.const_mul ((m : ℂ) / (2 * Real.pi * Complex.I * hbar))
    refine (hcm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp [g]; ring
    · dsimp [g]; field_simp [Complex.ofReal_ne_zero.mpr hT]
  have hf1 : HasDerivAt (fun t : ℝ ↦ (g (t : ℂ)) ^ (3 / 2 : ℂ))
      (-(3 / 2 : ℂ) / T * (g (T : ℂ)) ^ (3 / 2 : ℂ)) T := by
    have hcp := (hg_cderiv.cpow_const (c := (3 / 2 : ℂ)) hgT_slit).comp_ofReal
    refine hcp.congr_deriv ?_
    have hg0 : g (T : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hgT_slit
    have hsplit : g (T : ℂ) ^ ((3 / 2 : ℂ) - 1) * g (T : ℂ) = g (T : ℂ) ^ (3 / 2 : ℂ) := by
      conv_rhs => rw [show (3 / 2 : ℂ) = ((3 / 2 : ℂ) - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hg0, Complex.cpow_one]
    calc
      (3 / 2 : ℂ) * g (T : ℂ) ^ ((3 / 2 : ℂ) - 1) * (-g (T : ℂ) / ↑T)
          = -((3 / 2 : ℂ) / ↑T) * (g (T : ℂ) ^ ((3 / 2 : ℂ) - 1) * g (T : ℂ)) := by ring
      _ = -(3 / 2 : ℂ) / ↑T * g (T : ℂ) ^ (3 / 2 : ℂ) := by rw [hsplit]; ring
  have hθ : HasDerivAt (fun t : ℝ ↦ ω / 2 * t) (ω / 2) T := by
    simpa using (hasDerivAt_id T).const_mul (ω / 2)
  have hsin_r : HasDerivAt (fun t : ℝ ↦ Real.sin (ω / 2 * t))
      (Real.cos (ω / 2 * T) * (ω / 2)) T :=
    (Real.hasDerivAt_sin (ω / 2 * T)).comp T hθ
  have hcos_r : HasDerivAt (fun t : ℝ ↦ Real.cos (ω / 2 * t))
      (-Real.sin (ω / 2 * T) * (ω / 2)) T :=
    (Real.hasDerivAt_cos (ω / 2 * T)).comp T hθ
  have hf2_r : HasDerivAt (fun t : ℝ ↦ (ω / 2 * t) / Real.sin (ω / 2 * t))
      ((1 / T - (ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T))) *
        ((ω / 2 * T) / Real.sin (ω / 2 * T))) T := by
    refine (hθ.div hsin_r hsin).congr_deriv ?_
    set S := Real.sin (ω / 2 * T)
    set C := Real.cos (ω / 2 * T)
    have hS : S ≠ 0 := hsin
    field_simp [hω, hT, hS]
  have hf2 : HasDerivAt (fun t : ℝ ↦ ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)))
      (((1 / (T : ℂ) - ((ω / 2 : ℝ) : ℂ) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)))) *
        ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T))) T := by
    have hof := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T hf2_r
    refine (hof.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp only [Function.comp_def, Complex.ofRealCLM_apply]
      rw [show (ω / 2 * t : ℂ) = ((ω / 2 * t : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
      push_cast; rfl
    · dsimp only [Complex.ofRealCLM_apply]
      rw [show (ω / 2 * T : ℂ) = ((ω / 2 * T : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
      push_cast; rfl
  have hpref : HasDerivAt
      (fun t : ℝ ↦ ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * t)) ^ (3 / 2 : ℂ) *
        ((ω / 2 * t : ℂ) / Complex.sin (ω / 2 * t)))
      ((-(1 / (2 * (T : ℂ))) -
          ((ω / 2 : ℝ) : ℂ) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T))) *
        (((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
          ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T)))) T := by
    refine ((hf1.mul hf2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp [g]
    · dsimp [g]; ring
  have hinv_t : HasDerivAt (fun t : ℝ ↦ m * (x 2 - x' 2) ^ 2 / t)
      (-(m * (x 2 - x' 2) ^ 2 / T ^ 2)) T := by
    have hi := ((hasDerivAt_inv hT).const_mul (m * (x 2 - x' 2) ^ 2))
    refine (hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hcot_t : HasDerivAt
      (fun t : ℝ ↦ (m * ω / 2) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) *
        ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2))
      (-(m * ω ^ 2 / 4) * (1 / Real.sin (ω / 2 * T) ^ 2) *
        ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2)) T := by
    have hq := ((hcos_r.div hsin_r hsin).const_mul (m * ω / 2)).mul_const
      ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2)
    refine hq.congr_deriv ?_
    set S := Real.sin (ω / 2 * T)
    set C := Real.cos (ω / 2 * T)
    have hS : S ≠ 0 := hsin
    have hS2 : S ^ 2 = 1 - C ^ 2 := by
      linear_combination Real.cos_sq_add_sin_sq (ω / 2 * T)
    field_simp [hS]
    rw [hS2]
    ring
  have hphase_r : HasDerivAt
      (fun t : ℝ ↦ m * (x 2 - x' 2) ^ 2 / t +
        (m * ω / 2) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) *
          ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
        s * m * ω * (x 0 * x' 1 - x 1 * x' 0))
      (-(m * (x 2 - x' 2) ^ 2 / T ^ 2) -
        (m * ω ^ 2 / 4) * (1 / Real.sin (ω / 2 * T) ^ 2) *
          ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2)) T := by
    simpa [sub_eq_add_neg] using
      (hinv_t.add hcot_t).add_const (s * m * ω * (x 0 * x' 1 - x 1 * x' 0))
  have hexp_t : HasDerivAt
      (fun t : ℝ ↦ Complex.exp ((Complex.I / (2 * hbar)) *
        ((m * (x 2 - x' 2) ^ 2 / t +
          (m * ω / 2) * (Real.cos (ω / 2 * t) / Real.sin (ω / 2 * t)) *
            ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
          s * m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ)))
      (((Complex.I / (2 * hbar)) *
          ((-(m * (x 2 - x' 2) ^ 2 / T ^ 2) -
            (m * ω ^ 2 / 4) * (1 / Real.sin (ω / 2 * T) ^ 2) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) : ℝ) : ℂ)) *
        Complex.exp ((Complex.I / (2 * hbar)) *
          ((m * (x 2 - x' 2) ^ 2 / T +
            (m * ω / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) +
            s * m * ω * (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ))) T := by
    have hof := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T hphase_r).const_mul
      (Complex.I / (2 * hbar))
    exact ((Complex.hasDerivAt_exp _).comp T hof).congr_deriv (by
      dsimp only [Function.comp_def, Complex.ofRealCLM_apply]; ring)
  exact ((hpref.mul hexp_t).congr_deriv (by dsimp [signedMagneticPropagator]; ring))

private theorem schrodinger_residual_eq (m ω hbar T : ℝ) (hm : 0 < m) (hhbar : 0 < hbar)
    (hT : T ≠ 0) (hsin : Real.sin (ω / 2 * T) ≠ 0) (x x' : Euclid3) (s : ℝ) :
    Complex.I * hbar * deriv (fun t ↦ signedMagneticPropagator s m ω hbar x x' t) T -
      (-(hbar ^ 2 / (2 * m) : ℂ) * Δ (fun y ↦ signedMagneticPropagator s m ω hbar y x' T) x +
        (ω / 2 : ℂ) * angMomZ hbar (fun y ↦ signedMagneticPropagator s m ω hbar y x' T) x +
        (1 / 8 * m * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2) : ℂ) *
          signedMagneticPropagator s m ω hbar x x' T) =
      ((-(s ^ 2 - 1 : ℝ) * (m * ω ^ 2 / 8) * (x' 0 ^ 2 + x' 1 ^ 2) +
        (s - 1 : ℝ) * (m * ω ^ 2 / 4) * (x 0 * x' 0 + x 1 * x' 1) -
        (s - 1 : ℝ) * (m * ω ^ 2 / 4) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
          (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ) *
        signedMagneticPropagator s m ω hbar x x' T := by
  let A : ℂ := ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) *
    ((ω / 2 * T : ℂ) / Complex.sin (ω / 2 * T))
  let β : ℂ := Complex.I / (2 * hbar)
  set S := Real.sin (ω / 2 * T)
  set C := Real.cos (ω / 2 * T)
  have hdt : deriv (fun t ↦ signedMagneticPropagator s m ω hbar x x' t) T =
      (((-(1 / (2 * (T : ℂ))) - ((ω / 2 : ℝ) : ℂ) * ((C : ℂ) / (S : ℂ))) +
        (Complex.I / (2 * hbar)) *
          ((-(m * (x 2 - x' 2) ^ 2 / T ^ 2) -
            (m * ω ^ 2 / 4) * (1 / S ^ 2) *
              ((x 0 - x' 0) ^ 2 + (x 1 - x' 1) ^ 2) : ℝ) : ℂ)) *
        signedMagneticPropagator s m ω hbar x x' T) :=
    (hasDerivAt_propagator_time m ω hbar hm hhbar hT hsin x x' s).deriv
  let a0 : ℝ := (m * ω / 2) * (C / S)
  let a2 : ℝ := m / T
  let b0 : ℝ := s * m * ω * x' 1
  let b1 : ℝ := -(s * m * ω * x' 0)
  have hK_eq : (fun y ↦ signedMagneticPropagator s m ω hbar y x' T) =
      quadKernel A β a0 a2 b0 b1 x' := by
    ext y
    simp only [signedMagneticPropagator, quadKernel, A, β, quadPhase, a0, a2, b0, b1, S, C]
    congr 2
    push_cast
    ring
  have hlap : Δ (fun y ↦ signedMagneticPropagator s m ω hbar y x' T) x =
      Δ (quadKernel A β a0 a2 b0 b1 x') x := by
    rw [hK_eq]
  have hang : angMomZ hbar (fun y ↦ signedMagneticPropagator s m ω hbar y x' T) x =
      -Complex.I * hbar *
        ((x 0 : ℂ) * ((quadPhaseCLM a0 a2 b0 b1 x' x (EuclideanSpace.single 1 1) : ℝ) : ℂ) -
          (x 1 : ℂ) * ((quadPhaseCLM a0 a2 b0 b1 x' x (EuclideanSpace.single 0 1) : ℝ) : ℂ)) *
        (β * signedMagneticPropagator s m ω hbar x x' T) := by
    rw [angMomZ_apply, hK_eq, fderiv_quadKernel_single A β a0 a2 b0 b1 x' x 1,
      fderiv_quadKernel_single A β a0 a2 b0 b1 x' x 0]
    have hkx : quadKernel A β a0 a2 b0 b1 x' x = signedMagneticPropagator s m ω hbar x x' T := by
      rw [← hK_eq]
    rw [hkx]
    ring
  rw [hdt, hlap, laplacian_quadKernel, hang]
  have hkx : quadKernel A β a0 a2 b0 b1 x' x = signedMagneticPropagator s m ω hbar x x' T := by
    rw [← hK_eq]
  rw [hkx]
  have hval0 : quadPhaseCLM a0 a2 b0 b1 x' x (EuclideanSpace.single 0 1) =
      2 * a0 * (x 0 - x' 0) + b0 := by
    simp [quadPhaseCLM_apply]
  have hval1 : quadPhaseCLM a0 a2 b0 b1 x' x (EuclideanSpace.single 1 1) =
      2 * a0 * (x 1 - x' 1) + b1 := by
    simp [quadPhaseCLM_apply]
  rw [hval0, hval1]
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar.ne'
  have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  have hsinC : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hcos2 : (C : ℂ) ^ 2 = 1 - (S : ℂ) ^ 2 := by
    exact_mod_cast Real.cos_sq' (ω / 2 * T)
  set K0 : ℂ := signedMagneticPropagator s m ω hbar x x' T
  dsimp only [β, a0, a2, b0, b1]
  push_cast
  field_simp [hmC, hhbarC, hTC, hsinC]
  ring_nf
  simp only [Complex.I_sq]
  rw [hcos2]
  ring

private theorem magneticPropagator_ne_zero {m ω hbar T : ℝ} (hm : 0 < m) (hhbar : 0 < hbar)
    (hT : T ≠ 0) (hsin : Real.sin (ω / 2 * T) ≠ 0) (x x' : Euclid3) :
    magneticPropagator m ω hbar x x' T ≠ 0 := by
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  have hbase : (m : ℂ) / (2 * Real.pi * Complex.I * hbar * T) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hhbar.ne')) (Complex.ofReal_ne_zero.mpr hT))
  have hpow : ((m : ℂ) / (2 * Real.pi * Complex.I * hbar * T)) ^ (3 / 2 : ℂ) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).mpr hbase
  have hsin_c : Complex.sin (ω / 2 * T : ℂ) ≠ 0 := by
    rw [show (ω / 2 * T : ℂ) = ((ω / 2 * T : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have hnum : (ω / 2 * T : ℂ) ≠ 0 :=
    mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr hω) two_ne_zero)
      (Complex.ofReal_ne_zero.mpr hT)
  rw [magneticPropagator_apply]
  exact mul_ne_zero (mul_ne_zero hpow (div_ne_zero hnum hsin_c)) (Complex.exp_ne_zero _)

/-- Exact magnetic propagator solves the symmetric-gauge Schrödinger equation
`i ħ ∂_T K = -(ħ² / (2m)) Δ_x K + (ω / 2) L_z K + (1/8) m ω² (x₀² + x₁²) K`. -/
theorem magneticPropagator_solves_schrodinger {m ω hbar T : ℝ} (hm : 0 < m)
    (hhbar : 0 < hbar) (hT : T ≠ 0) (hsin : Real.sin (ω / 2 * T) ≠ 0) (x x' : Euclid3) :
    Complex.I * hbar * deriv (fun t ↦ magneticPropagator m ω hbar x x' t) T =
      -(hbar ^ 2 / (2 * m) : ℂ) *
          Δ (fun y ↦ magneticPropagator m ω hbar y x' T) x +
        (ω / 2 : ℂ) * angMomZ hbar (fun y ↦ magneticPropagator m ω hbar y x' T) x +
        (1 / 8 * m * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2) : ℂ) *
          magneticPropagator m ω hbar x x' T := by
  have hres := schrodinger_residual_eq m ω hbar T hm hhbar hT hsin x x' 1
  simp_rw [signedMagneticPropagator_one] at hres
  have h0 : (1 - 1 : ℝ) = 0 := sub_self 1
  have h0sq : (1 ^ 2 - 1 : ℝ) = 0 := by norm_num
  rw [h0, h0sq] at hres
  simp only [neg_zero, zero_mul, add_zero, sub_zero, Complex.ofReal_zero] at hres
  exact sub_eq_zero.mp hres

private theorem magneticPropagatorOppositeCross_residual {m ω hbar T : ℝ} (hm : 0 < m)
    (hhbar : 0 < hbar) (hT : T ≠ 0) (hsin : Real.sin (ω / 2 * T) ≠ 0) (x x' : Euclid3) :
    Complex.I * hbar * deriv (fun t ↦ magneticPropagatorOppositeCross m ω hbar x x' t) T -
      (-(hbar ^ 2 / (2 * m) : ℂ) *
          Δ (fun y ↦ magneticPropagatorOppositeCross m ω hbar y x' T) x +
        (ω / 2 : ℂ) *
          angMomZ hbar (fun y ↦ magneticPropagatorOppositeCross m ω hbar y x' T) x +
        (1 / 8 * m * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2) : ℂ) *
          magneticPropagatorOppositeCross m ω hbar x x' T) =
      ((-((m * ω ^ 2 / 2 : ℝ)) * (x 0 * x' 0 + x 1 * x' 1) +
        (m * ω ^ 2 / 2) * (Real.cos (ω / 2 * T) / Real.sin (ω / 2 * T)) *
          (x 0 * x' 1 - x 1 * x' 0) : ℝ) : ℂ) *
        magneticPropagatorOppositeCross m ω hbar x x' T := by
  have hres := schrodinger_residual_eq m ω hbar T hm hhbar hT hsin x x' (-1)
  simp_rw [signedMagneticPropagator_neg_one] at hres
  rw [hres]
  congr 2
  ring

/-- Sign-consistency counterexample: flipping `+m * ω * (x 0 * x' 1 - x 1 * x' 0)` to
`-m * ω * (x 0 * x' 1 - x 1 * x' 0)` yields a propagator (`magneticPropagatorOppositeCross`) that
fails the `+ω / 2` Schrödinger equation at `(x, x') = (!₂[1, 0, 0], !₂[1, 0, 0])` for all
valid parameters (`0 < m`, `0 < hbar`, `T ≠ 0`, `Real.sin (ω / 2 * T) ≠ 0`). -/
theorem magneticPropagator_opposite_cross_counterexample {m ω hbar T : ℝ} (hm : 0 < m)
    (hhbar : 0 < hbar) (hT : T ≠ 0) (hsin : Real.sin (ω / 2 * T) ≠ 0) :
    ∃ x x' : Euclid3,
      Complex.I * hbar * deriv (fun t ↦ magneticPropagatorOppositeCross m ω hbar x x' t) T ≠
        -(hbar ^ 2 / (2 * m) : ℂ) *
            Δ (fun y ↦ magneticPropagatorOppositeCross m ω hbar y x' T) x +
          (ω / 2 : ℂ) *
            angMomZ hbar (fun y ↦ magneticPropagatorOppositeCross m ω hbar y x' T) x +
          (1 / 8 * m * ω ^ 2 * (x 0 ^ 2 + x 1 ^ 2) : ℂ) *
            magneticPropagatorOppositeCross m ω hbar x x' T := by
  refine ⟨!₂[1, 0, 0], !₂[1, 0, 0], ?_⟩
  have hω : ω ≠ 0 := fun h0 ↦ hsin (by simp [h0])
  have hres := magneticPropagatorOppositeCross_residual hm hhbar hT hsin !₂[1, 0, 0] !₂[1, 0, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, sub_self]
    at hres
  intro heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
  rw [sub_eq_zero.mpr heq] at hres
  have hKeq : magneticPropagatorOppositeCross m ω hbar !₂[1, 0, 0] !₂[1, 0, 0] T =
      magneticPropagator m ω hbar !₂[1, 0, 0] !₂[1, 0, 0] T := by
    simp [magneticPropagatorOppositeCross_apply, magneticPropagator_apply]
  have hKne : magneticPropagatorOppositeCross m ω hbar !₂[1, 0, 0] !₂[1, 0, 0] T ≠ 0 := by
    rw [hKeq]
    exact magneticPropagator_ne_zero hm hhbar hT hsin !₂[1, 0, 0] !₂[1, 0, 0]
  have hcne : ((-((m * ω ^ 2 / 2 : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, neg_ne_zero]
    exact div_ne_zero (mul_ne_zero hm.ne' (pow_ne_zero 2 hω)) two_ne_zero
  exact mul_ne_zero hcne hKne hres.symm

/-- Non-vacuity witness for the hypotheses of `magneticPropagator_solves_schrodinger` and
`magneticPropagator_opposite_cross_counterexample`. -/
theorem magneticPropagator_nonvacuous_witness :
    ∃ m ω hbar T : ℝ, 0 < m ∧ 0 < hbar ∧ T ≠ 0 ∧ Real.sin (ω / 2 * T) ≠ 0 := by
  refine ⟨1, 1, 1, 1, one_pos, one_pos, one_ne_zero, ?_⟩
  have h1 : (0 : ℝ) < 1 / 2 * 1 := by norm_num
  have h2 : (1 / 2 * 1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'

end Papers.arxiv_1202_5462
