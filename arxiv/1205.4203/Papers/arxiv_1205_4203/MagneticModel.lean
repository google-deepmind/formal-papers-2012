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

public import Papers.arxiv_1205_4203.PoissonStructure
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Orbitron Equations of Motion and Two-Pole Magnetic Field Model

This module formalizes:
- The axisymmetric Hamiltonian $H = T + U(r, c', c'', c''')$ `(3)`, dipole potential
  $U = -(\vec{\mu} \cdot \vec{B})$ `(4)`, axisymmetric field decomposition `(5)`, kinetic energy
  $T = \frac{1}{2M}|p|^2 + \frac{\alpha}{2}|n|^2$, Hamiltonian equations `(7)`, and classical
  force/torque representation `(8)-(10)`, `(7a)` including general external fields (Section 2,
  `Hamilton`, L211-324).
- The two-pole Coulomb magnetic field $\vec{B}(\vec{r})$ `(10)` and spherical-invariant potential
  $U(r, c', c'', c''')$ `(11)-(13)` together with its first partial derivatives `(14)-(17)`,
  smoothness away from the poles $\pm h \vec{e}_z$, $SO(2)$ invariance, and conservation of
  $(H, C_1, C_2, j_3)$ along trajectories (Section 3, `Model`, L361-403).
-/

namespace Papers.arxiv_1205_4203

public section

open PaperLib
open scoped Matrix

/-- Kinetic energy $T(p, n) = \frac{1}{2M} p^2 + \frac{\alpha}{2} n^2$ (Section 2, L232). -/
@[expose] noncomputable def kineticEnergy (M α : ℝ) (u : Fin 12 → ℝ) : ℝ :=
  (1 / (2 * M)) * (pCoord u ⬝ᵥ pCoord u) + (α / 2) * (nCoord u ⬝ᵥ nCoord u)

theorem kineticEnergy_def (M α : ℝ) (u : Fin 12 → ℝ) :
    kineticEnergy M α u =
      (1 / (2 * M)) * (pCoord u ⬝ᵥ pCoord u) + (α / 2) * (nCoord u ⬝ᵥ nCoord u) := rfl

theorem contDiff_kineticEnergy (M α : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (kineticEnergy M α) :=
  (contDiff_const.mul (contDiff_dotProduct pCoord.contDiff pCoord.contDiff)).add
    (contDiff_const.mul (contDiff_dotProduct nCoord.contDiff nCoord.contDiff))

theorem grad_kineticEnergy {M : ℝ} (hM : M ≠ 0) (α : ℝ) (u : Fin 12 → ℝ) :
    Dynamics.grad (kineticEnergy M α) u =
      mkCoord12 0 (M⁻¹ • pCoord u) 0 (α • nCoord u) := by
  have hpdiff : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ pCoord y ⬝ᵥ pCoord y) u :=
    differentiableAt_dotProduct pCoord.differentiableAt pCoord.differentiableAt
  have hndiff : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ nCoord y ⬝ᵥ nCoord y) u :=
    differentiableAt_dotProduct nCoord.differentiableAt nCoord.differentiableAt
  have hfun : kineticEnergy M α =
      (fun y : Fin 12 → ℝ ↦ (1 / (2 * M)) * (pCoord y ⬝ᵥ pCoord y)) +
        (fun y : Fin 12 → ℝ ↦ (α / 2) * (nCoord y ⬝ᵥ nCoord y)) := rfl
  ext k
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hfun,
    fderiv_add (hpdiff.const_mul _) (hndiff.const_mul _),
    fderiv_const_mul hpdiff, fderiv_const_mul hndiff]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hasFDerivAt_dotProduct_apply pCoord.hasFDerivAt pCoord.hasFDerivAt,
    hasFDerivAt_dotProduct_apply nCoord.hasFDerivAt nCoord.hasFDerivAt]
  have hnp : ∀ a b : Fin 3, nIdx a ≠ pIdx b := fun a b ↦ (pIdx_ne_nIdx b a).symm
  rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [dotProduct]
  · simp only [mkCoord12_apply_p, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
      pCoord_apply, nCoord_apply, Pi.single_apply, pIdx_inj, hnp]
    fin_cases i <;> simp <;> field_simp [hM] <;> ring
  · simp [dotProduct]
  · simp only [mkCoord12_apply_n, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three,
      pCoord_apply, nCoord_apply, Pi.single_apply, nIdx_inj, pIdx_ne_nIdx]
    fin_cases i <;> simp <;> ring

theorem kineticEnergy_rotZPhase (M α : ℝ) (g : Circle) (z : PhaseSpace) :
    kineticEnergy M α (EuclideanSpace.equiv (Fin 12) ℝ (rotZPhase g z)) =
      kineticEnergy M α (EuclideanSpace.equiv (Fin 12) ℝ z) := by
  change (1 / (2 * M)) * (pVec (rotZPhase g z) ⬝ᵥ pVec (rotZPhase g z)) +
      (α / 2) * (nVec (rotZPhase g z) ⬝ᵥ nVec (rotZPhase g z)) =
    (1 / (2 * M)) * (pVec z ⬝ᵥ pVec z) + (α / 2) * (nVec z ⬝ᵥ nVec z)
  rw [pVec_rotZPhase, nVec_rotZPhase, rotZ_dotProduct, rotZ_dotProduct]

/-- Regular locus in 3D configuration space avoiding the two poles $\pm h \vec{e}_z$ and the
origin (where spherical coordinates $(r, c')$ and both pole distances are $C^\infty$). -/
@[expose] def RegularPos (h : ℝ) (x : Fin 3 → ℝ) : Prop :=
  x ≠ 0 ∧ x - h • e3 ≠ 0 ∧ x - (-h) • e3 ≠ 0

theorem regularPos_iff (h : ℝ) (x : Fin 3 → ℝ) :
    RegularPos h x ↔ x ≠ 0 ∧ x - h • e3 ≠ 0 ∧ x - (-h) • e3 ≠ 0 := Iff.rfl

/-- Regular locus away from the two poles only (for global dipole energy $U$ and $\vec{B}$). -/
@[expose] def AwayFromPoles (h : ℝ) (x : Fin 3 → ℝ) : Prop :=
  x - h • e3 ≠ 0 ∧ x - (-h) • e3 ≠ 0

theorem awayFromPoles_iff (h : ℝ) (x : Fin 3 → ℝ) :
    AwayFromPoles h x ↔ x - h • e3 ≠ 0 ∧ x - (-h) • e3 ≠ 0 := Iff.rfl

/-- Single-pole Coulomb magnetic field $\vec{B}_\varepsilon(\vec{r}) =
\frac{\mu_0}{4\pi} \varepsilon \kappa \frac{\vec{r} - \varepsilon h \vec{e}_z}
{|\vec{r} - \varepsilon h \vec{e}_z|^3}$ (eq. `(10)`, `main.tex:364-366`). -/
@[expose] noncomputable def poleField (h μ₀ κ s : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ((μ₀ / (4 * Real.pi)) * s * κ) •
    ((rRadius (x - (s * h) • e3)) ^ 3)⁻¹ • (x - (s * h) • e3)

theorem poleField_def (h μ₀ κ s : ℝ) (x : Fin 3 → ℝ) :
    poleField h μ₀ κ s x =
      ((μ₀ / (4 * Real.pi)) * s * κ) •
        ((rRadius (x - (s * h) • e3)) ^ 3)⁻¹ • (x - (s * h) • e3) := rfl

/-- Total two-pole Coulomb magnetic field
$\vec{B}(\vec{r}) = \vec{B}_+(\vec{r}) + \vec{B}_-(\vec{r})$ (eq. `(10)`, `main.tex:362-366`). -/
@[expose] noncomputable def twoPoleField (h μ₀ κ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  poleField h μ₀ κ 1 x + poleField h μ₀ κ (-1) x

theorem twoPoleField_def (h μ₀ κ : ℝ) (x : Fin 3 → ℝ) :
    twoPoleField h μ₀ κ x =
      poleField h μ₀ κ 1 x + poleField h μ₀ κ (-1) x := rfl

/-- Pole distance $R_\varepsilon(r, c') = (r^2 - 2\varepsilon h r c' + h^2)^{1/2}$ (eq. `(13)`). -/
@[expose] noncomputable def poleDistInv (h s r c1 : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - 2 * s * h * r * c1 + h ^ 2)

theorem poleDistInv_def (h s r c1 : ℝ) :
    poleDistInv h s r c1 = Real.sqrt (r ^ 2 - 2 * s * h * r * c1 + h ^ 2) := rfl

/-- Single-pole reduced potential $U_\varepsilon(r, c', c'', c''') =
\frac{r c'' - \varepsilon h c'''}{R_\varepsilon(r, c')^3}$ (eq. `(12)`). -/
@[expose] noncomputable def polePotentialInv (h s r c1 c2 c3 : ℝ) : ℝ :=
  (r * c2 - s * h * c3) / (poleDistInv h s r c1) ^ 3

theorem polePotentialInv_def (h s r c1 c2 c3 : ℝ) :
    polePotentialInv h s r c1 c2 c3 =
      (r * c2 - s * h * c3) / (poleDistInv h s r c1) ^ 3 := rfl

/-- Total two-pole axisymmetric potential energy in invariant coordinates:
$U(r, c', c'', c''') = -\frac{\lambda_0}{4\pi}(U_+(r, c', c'', c''') - U_-(r, c', c'', c'''))$
(eq. `(11)`). -/
@[expose] noncomputable def potentialInv (h lam0 r c1 c2 c3 : ℝ) : ℝ :=
  -(lam0 / (4 * Real.pi)) *
    (polePotentialInv h 1 r c1 c2 c3 - polePotentialInv h (-1) r c1 c2 c3)

theorem potentialInv_def (h lam0 r c1 c2 c3 : ℝ) :
    potentialInv h lam0 r c1 c2 c3 =
      -(lam0 / (4 * Real.pi)) *
        (polePotentialInv h 1 r c1 c2 c3 - polePotentialInv h (-1) r c1 c2 c3) := rfl

theorem rRadius_pole_sq (h s : ℝ) (x : Fin 3 → ℝ) (hx : x ≠ 0) :
    rRadius (x - (s * h) • e3) ^ 2 =
      rRadius x ^ 2 - 2 * s * h * rRadius x * invCPrime x + (s * h) ^ 2 := by
  have hr : rRadius x ≠ 0 := rRadius_ne_zero_iff.mpr hx
  have he3 : e3 ⬝ᵥ e3 = 1 := by simp [dotProduct]
  have hdot : e3 ⬝ᵥ x = rRadius x * invCPrime x := by
    rw [invCPrime_eq_div, show e3 ⬝ᵥ x = x 2 from by simp [dotProduct]]
    field_simp [hr]
  rw [rRadius_sq, rRadius_sq, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, he3,
    show x ⬝ᵥ e3 = e3 ⬝ᵥ x from dotProduct_comm _ _, hdot]
  ring

theorem poleDistInv_eq_rRadius_pole {h s : ℝ} (hs : s = 1 ∨ s = -1)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    poleDistInv h s (rRadius x) (invCPrime x) = rRadius (x - (s * h) • e3) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have heq : rRadius x ^ 2 - 2 * s * h * rRadius x * invCPrime x + h ^ 2 =
      (x - (s * h) • e3) ⬝ᵥ (x - (s * h) • e3) := by
    rw [← rRadius_sq (x - (s * h) • e3), rRadius_pole_sq h s x hx]
    calc rRadius x ^ 2 - 2 * s * h * rRadius x * invCPrime x + h ^ 2
        = rRadius x ^ 2 - 2 * s * h * rRadius x * invCPrime x + s ^ 2 * h ^ 2 := by
            rw [hs2, one_mul]
      _ = rRadius x ^ 2 - 2 * s * h * rRadius x * invCPrime x + (s * h) ^ 2 := by ring
  rw [poleDistInv_def, heq, rRadius_def]

/-- Direct Cartesian form of the two-pole potential energy $U_{\mathrm{cart}}(x, \nu)$ on
`Fin 3 → ℝ × Fin 3 → ℝ` (regular everywhere away from $\pm h \vec{e}_z$, even at $x = 0$). -/
@[expose] noncomputable def potentialCart (h lam0 : ℝ) (x ν : Fin 3 → ℝ) : ℝ :=
  -(lam0 / (4 * Real.pi)) *
    ((ν ⬝ᵥ (x - h • e3)) / rRadius (x - h • e3) ^ 3 -
      (ν ⬝ᵥ (x - (-h) • e3)) / rRadius (x - (-h) • e3) ^ 3)

theorem potentialCart_def (h lam0 : ℝ) (x ν : Fin 3 → ℝ) :
    potentialCart h lam0 x ν =
      -(lam0 / (4 * Real.pi)) *
        ((ν ⬝ᵥ (x - h • e3)) / rRadius (x - h • e3) ^ 3 -
          (ν ⬝ᵥ (x - (-h) • e3)) / rRadius (x - (-h) • e3) ^ 3) := rfl

/-- Exact equivalence between $-\vec{\mu} \cdot \vec{B}(\vec{r})$ (`(4)`, `(10)`) and
`potentialCart` (`(11)`), with $\vec{\mu} = \mu \vec{\nu}$ and $\lambda_0 = \mu_0 \kappa \mu$. -/
theorem neg_dipole_dot_twoPoleField_eq_potentialCart
    (h μ₀ κ μ lam0 : ℝ) (hlam : lam0 = μ₀ * κ * μ) (x ν : Fin 3 → ℝ) :
    -((μ • ν) ⬝ᵥ twoPoleField h μ₀ κ x) = potentialCart h lam0 x ν := by
  simp only [twoPoleField_def, poleField_def, potentialCart_def, hlam,
    dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, div_eq_mul_inv,
    one_mul, neg_one_mul, mul_one, mul_neg]
  ring

/-- Equivalence between `potentialCart` and `potentialInv` evaluated at the spherical invariants
`(r, c', c'', c''')` (`(6)`, `(11)-(13)`) for all $x \ne 0$. -/
theorem potentialCart_eq_potentialInv (h lam0 : ℝ) {x ν : Fin 3 → ℝ} (hx : x ≠ 0) :
    potentialCart h lam0 x ν =
      potentialInv h lam0 (rRadius x) (invCPrime x) (invCDoublePrime x ν)
        (invCTriplePrime ν) := by
  have hr : rRadius x ≠ 0 := rRadius_ne_zero_iff.mpr hx
  have h1 : rRadius x * invCDoublePrime x ν - 1 * h * invCTriplePrime ν =
      ν ⬝ᵥ (x - h • e3) := by
    rw [invCDoublePrime_def, radialUnit_def, dotProduct_smul, smul_eq_mul,
      invCTriplePrime_def, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show e3 ⬝ᵥ ν = ν ⬝ᵥ e3 from dotProduct_comm _ _]
    field_simp [hr]
  have h2 : rRadius x * invCDoublePrime x ν - (-1) * h * invCTriplePrime ν =
      ν ⬝ᵥ (x - (-h) • e3) := by
    rw [invCDoublePrime_def, radialUnit_def, dotProduct_smul, smul_eq_mul,
      invCTriplePrime_def, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      show e3 ⬝ᵥ ν = ν ⬝ᵥ e3 from dotProduct_comm _ _]
    field_simp [hr]
  have hd1 := poleDistInv_eq_rRadius_pole (h := h) (s := 1) (Or.inl rfl) hx
  have hd2 := poleDistInv_eq_rRadius_pole (h := h) (s := -1) (Or.inr rfl) hx
  simp only [one_mul, neg_one_mul] at hd1 hd2
  simp only [potentialCart_def, potentialInv_def, polePotentialInv_def, hd1, hd2, h1, h2]

theorem poleDistInv_pos {h s r c1 : ℝ} (_hs : s = 1 ∨ s = -1)
    (hcond : r ^ 2 - 2 * s * h * r * c1 + h ^ 2 > 0) :
    0 < poleDistInv h s r c1 :=
  Real.sqrt_pos.mpr hcond

theorem poleDistInv_sq (h s r c1 : ℝ) (hcond : 0 ≤ r ^ 2 - 2 * s * h * r * c1 + h ^ 2) :
    poleDistInv h s r c1 ^ 2 = r ^ 2 - 2 * s * h * r * c1 + h ^ 2 :=
  Real.sq_sqrt hcond

/-- Partial derivatives `(14)-(17)` of $U_\varepsilon(r, c', c'', c''')$ with respect to
$r, c', c'', c'''$, verified directly from the definitions `(12)-(13)`. -/
theorem partialDeriv_polePotentialInv (h s r c1 c2 c3 : ℝ)
    (hpos : 0 < r ^ 2 - 2 * s * h * r * c1 + h ^ 2) :
    let R := poleDistInv h s r c1
    HasDerivAt (fun r' ↦ polePotentialInv h s r' c1 c2 c3)
      (c2 / R ^ 3 - 3 * (r * c2 - s * h * c3) * (r - s * h * c1) / R ^ 5) r ∧
    HasDerivAt (fun c1' ↦ polePotentialInv h s r c1' c2 c3)
      (3 * (r * c2 - s * h * c3) * s * h * r / R ^ 5) c1 ∧
    HasDerivAt (fun c2' ↦ polePotentialInv h s r c1 c2' c3) (r / R ^ 3) c2 ∧
    HasDerivAt (fun c3' ↦ polePotentialInv h s r c1 c2 c3') (-(s * h) / R ^ 3) c3 := by
  intro R
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hpos
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hR2 : R ^ 2 = r ^ 2 - 2 * s * h * r * c1 + h ^ 2 := Real.sq_sqrt hpos.le
  have h_r_inner : HasDerivAt (fun r' ↦ r' ^ 2 - 2 * s * h * r' * c1 + h ^ 2)
      (2 * r - 2 * s * h * c1) r := by
    have h1 := ((hasDerivAt_pow 2 r).fun_sub
      (((hasDerivAt_id r).const_mul (2 * s * h)).mul_const c1)).fun_add
      (hasDerivAt_const r (h ^ 2))
    refine h1.congr_deriv ?_
    ring
  have h_r_sqrt : HasDerivAt (fun r' ↦ poleDistInv h s r' c1)
      ((r - s * h * c1) / R) r := by
    have hs := (Real.hasDerivAt_sqrt hpos.ne').comp r h_r_inner
    refine hs.congr_deriv ?_
    rw [show Real.sqrt (r ^ 2 - 2 * s * h * r * c1 + h ^ 2) = R from rfl]
    field_simp [hR_ne]
  have h_r_pow : HasDerivAt (fun r' ↦ poleDistInv h s r' c1 ^ 3)
      (3 * R ^ 2 * ((r - s * h * c1) / R)) r := by
    refine (h_r_sqrt.pow 3).congr_deriv ?_
    dsimp [R]
  have h_r_num : HasDerivAt (fun r' ↦ r' * c2 - s * h * c3) c2 r := by
    refine (((hasDerivAt_id r).mul_const c2).fun_sub
      (hasDerivAt_const r (s * h * c3))).congr_deriv ?_
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hq := h_r_num.fun_div h_r_pow (pow_ne_zero 3 hR_ne)
    refine hq.congr_deriv ?_
    rw [show poleDistInv h s r c1 = R from rfl]
    field_simp [hR_ne]
  · have h_c1_inner : HasDerivAt (fun c1' ↦ r ^ 2 - 2 * s * h * r * c1' + h ^ 2)
        (-(2 * s * h * r)) c1 := by
      have h1 := ((hasDerivAt_const c1 (r ^ 2)).fun_sub
        ((hasDerivAt_id c1).const_mul (2 * s * h * r))).fun_add (hasDerivAt_const c1 (h ^ 2))
      refine h1.congr_deriv ?_
      ring
    have h_c1_sqrt : HasDerivAt (fun c1' ↦ poleDistInv h s r c1') (-(s * h * r) / R) c1 := by
      have hs := (Real.hasDerivAt_sqrt hpos.ne').comp c1 h_c1_inner
      refine hs.congr_deriv ?_
      rw [show Real.sqrt (r ^ 2 - 2 * s * h * r * c1 + h ^ 2) = R from rfl]
      field_simp [hR_ne]
    have h_c1_pow : HasDerivAt (fun c1' ↦ poleDistInv h s r c1' ^ 3)
        (3 * R ^ 2 * (-(s * h * r) / R)) c1 := by
      refine (h_c1_sqrt.pow 3).congr_deriv ?_
      dsimp [R]
    have hq := (hasDerivAt_const c1 (r * c2 - s * h * c3)).fun_div h_c1_pow
      (pow_ne_zero 3 hR_ne)
    refine hq.congr_deriv ?_
    rw [show poleDistInv h s r c1 = R from rfl]
    field_simp [hR_ne]; ring
  · have h_c2 : HasDerivAt (fun c2' ↦ r * c2' - s * h * c3) r c2 := by
      refine (((hasDerivAt_id c2).const_mul r).fun_sub
        (hasDerivAt_const c2 (s * h * c3))).congr_deriv ?_
      ring
    simpa only [polePotentialInv_def, R] using h_c2.div_const (R ^ 3)
  · have h_c3 : HasDerivAt (fun c3' ↦ r * c2 - s * h * c3') (-(s * h)) c3 := by
      refine ((hasDerivAt_const c3 (r * c2)).fun_sub
        ((hasDerivAt_id c3).const_mul (s * h))).congr_deriv ?_
      ring
    simpa only [polePotentialInv_def, R] using h_c3.div_const (R ^ 3)

/-- System Hamiltonian $H = T + U$ on `Fin 12 → ℝ` (eq. `(3)`, `(11)-(13)`). -/
@[expose] noncomputable def orbitronHamiltonian (M α h lam0 : ℝ) (u : Fin 12 → ℝ) : ℝ :=
  kineticEnergy M α u + potentialCart h lam0 (xCoord u) (nuCoord u)

theorem orbitronHamiltonian_def (M α h lam0 : ℝ) (u : Fin 12 → ℝ) :
    orbitronHamiltonian M α h lam0 u =
      kineticEnergy M α u + potentialCart h lam0 (xCoord u) (nuCoord u) := rfl

theorem potentialCart_rotZ (h lam0 : ℝ) (g : Circle) (x ν : Fin 3 → ℝ) :
    potentialCart h lam0 (rotZ g x) (rotZ g ν) = potentialCart h lam0 x ν := by
  have hpole : ∀ s : ℝ, rotZ g (x - s • e3) = rotZ g x - s • e3 := fun s ↦ by
    rw [rotZ_sub, rotZ_smul, rotZ_e3]
  have hd : ∀ s : ℝ, rotZ g ν ⬝ᵥ (rotZ g x - s • e3) = ν ⬝ᵥ (x - s • e3) := fun s ↦ by
    rw [← hpole s, rotZ_dotProduct]
  have hr : ∀ s : ℝ, rRadius (rotZ g x - s • e3) = rRadius (x - s • e3) := fun s ↦ by
    rw [← hpole s, rRadius_rotZ]
  simp only [potentialCart_def, hd, hr]

/-- The Orbitron Hamiltonian $H = T + U$ is $SO(2)$-invariant under `rotZPhase`. -/
theorem orbitronHamiltonian_rotZPhase (M α h lam0 : ℝ) (g : Circle) (z : PhaseSpace) :
    orbitronHamiltonian M α h lam0 (EuclideanSpace.equiv (Fin 12) ℝ (rotZPhase g z)) =
      orbitronHamiltonian M α h lam0 (EuclideanSpace.equiv (Fin 12) ℝ z) := by
  rw [orbitronHamiltonian_def, orbitronHamiltonian_def, kineticEnergy_rotZPhase]
  change _ + potentialCart h lam0 (xVec (rotZPhase g z)) (nuVec (rotZPhase g z)) =
    _ + potentialCart h lam0 (xVec z) (nuVec z)
  rw [xVec_rotZPhase, nuVec_rotZPhase, potentialCart_rotZ]

theorem isOpen_awayFromPoles (h : ℝ) : IsOpen {x : Fin 3 → ℝ | AwayFromPoles h x} := by
  have hs : {x : Fin 3 → ℝ | AwayFromPoles h x} =
      ({x : Fin 3 → ℝ | x ≠ h • e3} ∩ {x : Fin 3 → ℝ | x ≠ (-h) • e3}) := by
    ext x; simp only [AwayFromPoles, Set.mem_ofPred_eq, Set.mem_inter_iff, ne_eq, sub_eq_zero]
  rw [hs]
  exact isOpen_ne.inter isOpen_ne

theorem contDiffAt_potentialCart (h lam0 : ℝ) {u : Fin 12 → ℝ}
    (hu : AwayFromPoles h (xCoord u)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u := by
  have hp1 : xCoord u - h • e3 ≠ 0 := hu.1
  have hp2 : xCoord u - (-h) • e3 ≠ 0 := hu.2
  have hc1 : ContDiffAt ℝ n (fun y : Fin 12 → ℝ ↦ xCoord y - h • e3) u :=
    xCoord.contDiff.contDiffAt.sub contDiffAt_const
  have hc2 : ContDiffAt ℝ n (fun y : Fin 12 → ℝ ↦ xCoord y - (-h) • e3) u :=
    xCoord.contDiff.contDiffAt.sub contDiffAt_const
  have hr1 : ContDiffAt ℝ n (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - h • e3) ^ 3) u :=
    ((contDiffAt_rRadius hp1 n).comp u hc1).pow 3
  have hr2 : ContDiffAt ℝ n (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - (-h) • e3) ^ 3) u :=
    ((contDiffAt_rRadius hp2 n).comp u hc2).pow 3
  have hnum1 : ContDiffAt ℝ n (fun y : Fin 12 → ℝ ↦ nuCoord y ⬝ᵥ (xCoord y - h • e3)) u :=
    contDiffAt_dotProduct nuCoord.contDiff.contDiffAt hc1
  have hnum2 : ContDiffAt ℝ n (fun y : Fin 12 → ℝ ↦ nuCoord y ⬝ᵥ (xCoord y - (-h) • e3)) u :=
    contDiffAt_dotProduct nuCoord.contDiff.contDiffAt hc2
  have hne1 : rRadius (xCoord u - h • e3) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (rRadius_ne_zero_iff.mpr hp1)
  have hne2 : rRadius (xCoord u - (-h) • e3) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (rRadius_ne_zero_iff.mpr hp2)
  exact contDiffAt_const.mul ((hnum1.div hr1 hne1).sub (hnum2.div hr2 hne2))

theorem contDiffAt_orbitronHamiltonian (M α h lam0 : ℝ) {u : Fin 12 → ℝ}
    (hu : AwayFromPoles h (xCoord u)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (orbitronHamiltonian M α h lam0) u :=
  (contDiff_kineticEnergy M α n).contDiffAt.add (contDiffAt_potentialCart h lam0 hu n)

/-- Partial derivatives of the Cartesian two-pole potential `potentialCart` in closed form,
computed as $-(\lambda_0 / 4\pi) \nabla_{x, \nu} (\nu \cdot (\cdots))$. -/
theorem partialDeriv_potentialCart_blocks (h lam0 : ℝ) {u : Fin 12 → ℝ}
    (hu : AwayFromPoles h (xCoord u)) :
    (fun i : Fin 3 ↦
      Dynamics.partialDeriv (xIdx i)
        (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) =
      -(lam0 / (4 * Real.pi)) •
        (((rRadius (xCoord u - h • e3) ^ 3)⁻¹ • nuCoord u -
            (3 * (nuCoord u ⬝ᵥ (xCoord u - h • e3)) /
              rRadius (xCoord u - h • e3) ^ 5) • (xCoord u - h • e3)) -
          ((rRadius (xCoord u - (-h) • e3) ^ 3)⁻¹ • nuCoord u -
            (3 * (nuCoord u ⬝ᵥ (xCoord u - (-h) • e3)) /
              rRadius (xCoord u - (-h) • e3) ^ 5) • (xCoord u - (-h) • e3))) ∧
    (fun i : Fin 3 ↦
      Dynamics.partialDeriv (pIdx i)
        (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) = 0 ∧
    (fun i : Fin 3 ↦
      Dynamics.partialDeriv (nuIdx i)
        (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) =
      -(lam0 / (4 * Real.pi)) •
        ((rRadius (xCoord u - h • e3) ^ 3)⁻¹ • (xCoord u - h • e3) -
          (rRadius (xCoord u - (-h) • e3) ^ 3)⁻¹ • (xCoord u - (-h) • e3)) ∧
    (fun i : Fin 3 ↦
      Dynamics.partialDeriv (nIdx i)
        (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) = 0 := by
  have hterm : ∀ s : ℝ, ∀ hs : xCoord u - s • e3 ≠ 0,
      let f : (Fin 12 → ℝ) → ℝ :=
        fun y ↦ (nuCoord y ⬝ᵥ (xCoord y - s • e3)) / rRadius (xCoord y - s • e3) ^ 3
      (∀ i : Fin 3, Dynamics.partialDeriv (xIdx i) f u =
        ((rRadius (xCoord u - s • e3) ^ 3)⁻¹ • nuCoord u -
          (3 * (nuCoord u ⬝ᵥ (xCoord u - s • e3)) / rRadius (xCoord u - s • e3) ^ 5) •
            (xCoord u - s • e3)) i) ∧
      (∀ i : Fin 3, Dynamics.partialDeriv (pIdx i) f u = 0) ∧
      (∀ i : Fin 3, Dynamics.partialDeriv (nuIdx i) f u =
        ((rRadius (xCoord u - s • e3) ^ 3)⁻¹ • (xCoord u - s • e3)) i) ∧
      (∀ i : Fin 3, Dynamics.partialDeriv (nIdx i) f u = 0) := fun s hs ↦ by
    intro f
    set w := xCoord u - s • e3
    have hw_ne : w ≠ 0 := hs
    have hr_pos : 0 < rRadius w := rRadius_pos_iff.mpr hw_ne
    have hr_ne : rRadius w ≠ 0 := hr_pos.ne'
    have hdiff_sub : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ xCoord y - s • e3) u :=
      xCoord.differentiableAt.fun_sub (differentiableAt_const (s • e3))
    have hdiff_r : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - s • e3)) u :=
      DifferentiableAt.comp (g := rRadius) u
        ((contDiffAt_rRadius hw_ne 1).differentiableAt one_ne_zero) hdiff_sub
    have hdiff_r3 : DifferentiableAt ℝ
        (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - s • e3) ^ 3) u := hdiff_r.fun_pow 3
    have hdiff_num : DifferentiableAt ℝ
        (fun y : Fin 12 → ℝ ↦ nuCoord y ⬝ᵥ (xCoord y - s • e3)) u :=
      differentiableAt_dotProduct nuCoord.differentiableAt hdiff_sub
    have hpd_num : ∀ k : Fin 12,
        Dynamics.partialDeriv k (fun y : Fin 12 → ℝ ↦ nuCoord y ⬝ᵥ (xCoord y - s • e3)) u =
          nuCoord (Pi.single k 1) ⬝ᵥ w + nuCoord u ⬝ᵥ xCoord (Pi.single k 1) := fun k ↦ by
      rw [Dynamics.partialDeriv_apply,
        hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt
          (xCoord.hasFDerivAt.fun_sub (hasFDerivAt_const (s • e3) u))]
      simp only [sub_zero]
      ring
    have hpd_r : ∀ k : Fin 12,
        Dynamics.partialDeriv k (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - s • e3)) u =
          radialUnit w ⬝ᵥ xCoord (Pi.single k 1) := fun k ↦ by
      have hfd_in := xCoord.hasFDerivAt.fun_sub (hasFDerivAt_const (s • e3) u)
      have hdiff_rw : HasFDerivAt rRadius (fderiv ℝ rRadius w) w :=
        ((contDiffAt_rRadius hw_ne 1).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - s • e3))
          ((fderiv ℝ rRadius w).comp (xCoord - 0)) u :=
        HasFDerivAt.comp (g := rRadius) u hdiff_rw hfd_in
      rw [Dynamics.partialDeriv_apply, hcomp.fderiv]
      simp [Dynamics.fderiv_apply_eq_dotProduct_grad, grad_rRadius hw_ne]
    have hpd_r3 : ∀ k : Fin 12,
        Dynamics.partialDeriv k (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - s • e3) ^ 3) u =
          3 * rRadius w * (w ⬝ᵥ xCoord (Pi.single k 1)) := fun k ↦ by
      have hsq : (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - s • e3) ^ 3) =
          fun y ↦ rRadius (xCoord y - s • e3) *
            (rRadius (xCoord y - s • e3) * rRadius (xCoord y - s • e3)) :=
        funext fun y ↦ by ring
      rw [hsq, Dynamics.partialDeriv_mul k hdiff_r (hdiff_r.fun_mul hdiff_r),
        Dynamics.partialDeriv_mul k hdiff_r hdiff_r, hpd_r k, radialUnit_def, smul_dotProduct,
        smul_eq_mul, show xCoord u - s • e3 = w from rfl]
      have hmul : rRadius w * ((rRadius w)⁻¹ * (w ⬝ᵥ xCoord (Pi.single k 1))) =
          w ⬝ᵥ xCoord (Pi.single k 1) := by field_simp [hr_ne]
      calc _ = 3 * rRadius w * (rRadius w * ((rRadius w)⁻¹ * (w ⬝ᵥ xCoord (Pi.single k 1)))) := by
            ring
        _ = _ := by rw [hmul]
    have hx_single : ∀ i : Fin 3, xCoord (Pi.single (xIdx i) (1 : ℝ)) = Pi.single i 1 := fun i ↦ by
      ext j; by_cases hij : j = i <;> simp [xCoord_apply, hij]
    have hnu_single : ∀ i : Fin 3,
        nuCoord (Pi.single (nuIdx i) (1 : ℝ)) = Pi.single i 1 := fun i ↦ by
      ext j; by_cases hij : j = i <;> simp [nuCoord_apply, hij]
    have hpx_single : ∀ i : Fin 3, xCoord (Pi.single (pIdx i) (1 : ℝ)) = 0 := fun i ↦ by
      ext j; simp [xCoord_apply]
    have hnx_single : ∀ i : Fin 3, xCoord (Pi.single (nIdx i) (1 : ℝ)) = 0 := fun i ↦ by
      ext j; simp [xCoord_apply]
    have hpnu_single : ∀ i : Fin 3, nuCoord (Pi.single (pIdx i) (1 : ℝ)) = 0 := fun i ↦ by
      ext j; simp [nuCoord_apply]
    have hxnu_single : ∀ i : Fin 3, nuCoord (Pi.single (xIdx i) (1 : ℝ)) = 0 := fun i ↦ by
      ext j; simp [nuCoord_apply]
    have hnnu_single : ∀ i : Fin 3, nuCoord (Pi.single (nIdx i) (1 : ℝ)) = 0 := fun i ↦ by
      ext j; simp [nuCoord_apply]
    have hnux_single : ∀ i : Fin 3, xCoord (Pi.single (nuIdx i) (1 : ℝ)) = 0 := fun i ↦ by
      ext j; simp [xCoord_apply]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [Dynamics.partialDeriv_div (xIdx i) hdiff_num hdiff_r3 (pow_ne_zero 3 hr_ne),
        hpd_num, hpd_r3, hxnu_single, hx_single, zero_dotProduct, zero_add,
        dotProduct_single, mul_one, dotProduct_single, mul_one,
        show xCoord u - s • e3 = w from rfl]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hr_ne]
    · rw [Dynamics.partialDeriv_div (pIdx i) hdiff_num hdiff_r3 (pow_ne_zero 3 hr_ne),
        hpd_num, hpd_r3, hpnu_single, hpx_single]
      simp
    · rw [Dynamics.partialDeriv_div (nuIdx i) hdiff_num hdiff_r3 (pow_ne_zero 3 hr_ne),
        hpd_num, hpd_r3, hnu_single, hnux_single, show xCoord u - s • e3 = w from rfl]
      simp only [dotProduct_zero, add_zero, mul_zero, sub_zero,
        dotProduct_comm (Pi.single i (1 : ℝ)), dotProduct_single, mul_one,
        Pi.smul_apply, smul_eq_mul]
      field_simp [hr_ne]
    · rw [Dynamics.partialDeriv_div (nIdx i) hdiff_num hdiff_r3 (pow_ne_zero 3 hr_ne),
        hpd_num, hpd_r3, hnnu_single, hnx_single]
      simp
  have hp1 := hterm h hu.1
  have hp2 := hterm (-h) (by simpa [neg_smul] using hu.2)
  have hdiff1 : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ xCoord y - h • e3) u :=
    xCoord.differentiableAt.fun_sub (differentiableAt_const (h • e3))
  have hf1 : DifferentiableAt ℝ
      (fun y : Fin 12 → ℝ ↦
        (nuCoord y ⬝ᵥ (xCoord y - h • e3)) / rRadius (xCoord y - h • e3) ^ 3) u := by
    have hr : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - h • e3)) u :=
      DifferentiableAt.comp (g := rRadius) u
        ((contDiffAt_rRadius hu.1 1).differentiableAt one_ne_zero) hdiff1
    have hmul := (differentiableAt_dotProduct nuCoord.differentiableAt hdiff1).fun_mul
      ((hr.fun_pow 3).fun_inv (pow_ne_zero 3 (rRadius_ne_zero_iff.mpr hu.1)))
    simpa only [div_eq_mul_inv] using hmul
  have hdiff2 : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ xCoord y - (-h) • e3) u :=
    xCoord.differentiableAt.fun_sub (differentiableAt_const ((-h) • e3))
  have hf2 : DifferentiableAt ℝ
      (fun y : Fin 12 → ℝ ↦
        (nuCoord y ⬝ᵥ (xCoord y - (-h) • e3)) / rRadius (xCoord y - (-h) • e3) ^ 3) u := by
    have hr : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y - (-h) • e3)) u :=
      DifferentiableAt.comp (g := rRadius) u
        ((contDiffAt_rRadius hu.2 1).differentiableAt one_ne_zero) hdiff2
    have hmul := (differentiableAt_dotProduct nuCoord.differentiableAt hdiff2).fun_mul
      ((hr.fun_pow 3).fun_inv (pow_ne_zero 3 (rRadius_ne_zero_iff.mpr hu.2)))
    simpa only [div_eq_mul_inv] using hmul
  have heq : (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) =
      fun y ↦ -(lam0 / (4 * Real.pi)) *
        ((nuCoord y ⬝ᵥ (xCoord y - h • e3)) / rRadius (xCoord y - h • e3) ^ 3 -
          (nuCoord y ⬝ᵥ (xCoord y - (-h) • e3)) / rRadius (xCoord y - (-h) • e3) ^ 3) := rfl
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · rw [heq, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_sub (xIdx i) hf1 hf2,
      hp1.1 i, hp2.1 i]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_smul]
  · rw [heq, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_sub (pIdx i) hf1 hf2,
      hp1.2.1 i, hp2.2.1 i]
    simp
  · rw [heq, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_sub (nuIdx i) hf1 hf2,
      hp1.2.2.1 i, hp2.2.2.1 i]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_smul]
  · rw [heq, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_sub (nIdx i) hf1 hf2,
      hp1.2.2.2 i, hp2.2.2.2 i]
    simp

/-- The Orbitron Hamiltonian vector field $X_H(u) = J(u) \nabla H(u)$ on `Fin 12 → ℝ`
corresponding to systems `(7)` / `(7a)`. -/
@[expose] noncomputable def orbitronVec12 (M α h lam0 : ℝ) (u : Fin 12 → ℝ) : Fin 12 → ℝ :=
  Dynamics.noncanonicalHamiltonianVec orbitronPoissonMatrix (orbitronHamiltonian M α h lam0) u

theorem orbitronVec12_def (M α h lam0 : ℝ) (u : Fin 12 → ℝ) :
    orbitronVec12 M α h lam0 u =
      Dynamics.noncanonicalHamiltonianVec orbitronPoissonMatrix
        (orbitronHamiltonian M α h lam0) u := rfl

/-- The Orbitron Hamiltonian vector field lifted to `PhaseSpace`. -/
@[expose] noncomputable def orbitronVec (M α h lam0 : ℝ) (z : PhaseSpace) : PhaseSpace :=
  (EuclideanSpace.equiv (Fin 12) ℝ).symm
    (orbitronVec12 M α h lam0 (EuclideanSpace.equiv (Fin 12) ℝ z))

theorem orbitronVec_def (M α h lam0 : ℝ) (z : PhaseSpace) :
    orbitronVec M α h lam0 z =
      (EuclideanSpace.equiv (Fin 12) ℝ).symm
        (orbitronVec12 M α h lam0 (EuclideanSpace.equiv (Fin 12) ℝ z)) := rfl

/-- Explicit block decomposition of `orbitronVec12` recovering systems `(7)` / `(7a)`:
$\dot{\vec{r}} = \vec{p}/M$, $\dot{\vec{p}} = -\nabla_x U = \nabla(\vec{\mu} \cdot \vec{B})$,
$\dot{\vec{\nu}} = \alpha (\vec{n} \times \vec{\nu})$,
$\dot{\vec{n}} = -\vec{\nu} \times \nabla_\nu U = \vec{\mu} \times \vec{B}$. -/
theorem orbitronVec12_blocks {M : ℝ} (hM : M ≠ 0) (α h lam0 : ℝ) {u : Fin 12 → ℝ}
    (hu : AwayFromPoles h (xCoord u)) :
    xCoord (orbitronVec12 M α h lam0 u) = M⁻¹ • pCoord u ∧
    pCoord (orbitronVec12 M α h lam0 u) =
      -(fun i ↦ Dynamics.partialDeriv (xIdx i)
        (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) ∧
    nuCoord (orbitronVec12 M α h lam0 u) = α • (nCoord u ⨯₃ nuCoord u) ∧
    nCoord (orbitronVec12 M α h lam0 u) =
      -(nuCoord u ⨯₃ (fun i ↦ Dynamics.partialDeriv (nuIdx i)
        (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u)) := by
  have hgradU := partialDeriv_potentialCart_blocks h lam0 hu
  have hgradH : Dynamics.grad (orbitronHamiltonian M α h lam0) u =
      mkCoord12
        (fun i ↦ Dynamics.partialDeriv (xIdx i)
          (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u)
        (M⁻¹ • pCoord u)
        (fun i ↦ Dynamics.partialDeriv (nuIdx i)
          (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u)
        (α • nCoord u) := by
    have hT := (contDiff_kineticEnergy M α 1).differentiable one_ne_zero u
    have hU := (contDiffAt_potentialCart h lam0 hu 1).differentiableAt one_ne_zero
    have heqH : orbitronHamiltonian M α h lam0 =
        fun y ↦ kineticEnergy M α y + potentialCart h lam0 (xCoord y) (nuCoord y) :=
      funext (orbitronHamiltonian_def M α h lam0)
    ext k
    rw [Dynamics.grad_apply, heqH, Dynamics.partialDeriv_add k hT hU]
    have hTgrad := congrFun (grad_kineticEnergy hM α u) k
    rw [Dynamics.grad_apply] at hTgrad
    rw [hTgrad]
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp
    · have hpU : Dynamics.partialDeriv (pIdx i)
          (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u = 0 := congrFun hgradU.2.1 i
      rw [hpU, add_zero]; simp
    · simp
    · have hnU : Dynamics.partialDeriv (nIdx i)
          (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u = 0 := congrFun hgradU.2.2.2 i
      rw [hnU, add_zero]; simp
  have hm := orbitronPoissonMatrix_mulVec_blocks u
    (Dynamics.grad (orbitronHamiltonian M α h lam0) u)
  rw [hgradH] at hm
  simp only [xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12, nCoord_mkCoord12] at hm
  rw [orbitronVec12_def, Dynamics.noncanonicalHamiltonianVec_def, hgradH]
  have hcross_smul : ∀ (c : ℝ) (a b : Fin 3 → ℝ), a ⨯₃ (c • b) = c • (a ⨯₃ b) :=
    fun c a b ↦ by ext i; fin_cases i <;> simp [cross_apply]
  refine ⟨hm.1, hm.2.1, ?_, ?_⟩
  · rw [hm.2.2.1]
    ext i
    fin_cases i <;> simp [cross_apply] <;> ring
  · have hnn : nCoord u ⨯₃ (α • nCoord u) = 0 := by
      rw [hcross_smul, cross_self, smul_zero]
    rw [hm.2.2.2, hnn, sub_zero]

/-- Explicit conservation of Hamiltonian $H$, Casimirs $C_1, C_2$, and vertical angular momentum
$j_3$ along any integral curve of `orbitronVec12` away from $\pm h \vec{e}_z$. -/
theorem hasDerivAt_invariants_along_orbitron (M α h lam0 : ℝ)
    {γ : ℝ → Fin 12 → ℝ} {t : ℝ}
    (hγ : HasDerivAt γ (orbitronVec12 M α h lam0 (γ t)) t)
    (hreg : AwayFromPoles h (xCoord (γ t))) :
    HasDerivAt (fun s ↦ orbitronHamiltonian M α h lam0 (γ s)) 0 t ∧
    HasDerivAt (fun s ↦ casimirOne (γ s)) 0 t ∧
    HasDerivAt (fun s ↦ casimirTwo (γ s)) 0 t ∧
    HasDerivAt (fun s ↦ angularMomZ (γ s)) 0 t := by
  have hH_diff : DifferentiableAt ℝ (orbitronHamiltonian M α h lam0) (γ t) :=
    (contDiffAt_orbitronHamiltonian M α h lam0 hreg 1).differentiableAt one_ne_zero
  have hC1_diff : DifferentiableAt ℝ casimirOne (γ t) :=
    (contDiff_casimirOne 1).differentiable one_ne_zero (γ t)
  have hC2_diff : DifferentiableAt ℝ casimirTwo (γ t) :=
    (contDiff_casimirTwo 1).differentiable one_ne_zero (γ t)
  have hj3_diff : DifferentiableAt ℝ angularMomZ (γ t) :=
    (contDiff_angularMomZ 1).differentiable one_ne_zero (γ t)
  have dH := hH_diff.hasFDerivAt.comp_hasDerivAt t hγ
  have dC1 := hC1_diff.hasFDerivAt.comp_hasDerivAt t hγ
  have dC2 := hC2_diff.hasFDerivAt.comp_hasDerivAt t hγ
  have dj3 := hj3_diff.hasFDerivAt.comp_hasDerivAt t hγ
  have hH0 : fderiv ℝ (orbitronHamiltonian M α h lam0) (γ t)
      (orbitronVec12 M α h lam0 (γ t)) = 0 := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad, orbitronVec12_def,
      Dynamics.noncanonicalHamiltonianVec_def]
    exact Dynamics.dotProduct_mulVec_self_of_transpose_eq_neg
      (isSkewSymmetric_orbitronPoissonMatrix (γ t)) _
  have hC1_0 : fderiv ℝ casimirOne (γ t) (orbitronVec12 M α h lam0 (γ t)) = 0 := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad, orbitronVec12_def,
      Dynamics.noncanonicalHamiltonianVec_def]
    exact isCasimirInvariant_casimirOne (orbitronHamiltonian M α h lam0) (γ t)
  have hC2_0 : fderiv ℝ casimirTwo (γ t) (orbitronVec12 M α h lam0 (γ t)) = 0 := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad, orbitronVec12_def,
      Dynamics.noncanonicalHamiltonianVec_def]
    exact isCasimirInvariant_casimirTwo (orbitronHamiltonian M α h lam0) (γ t)
  have hj3_0 : fderiv ℝ angularMomZ (γ t) (orbitronVec12 M α h lam0 (γ t)) = 0 := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad, orbitronVec12_def,
      Dynamics.noncanonicalHamiltonianVec_def,
      Dynamics.dotProduct_mulVec_of_transpose_eq_neg
        (isSkewSymmetric_orbitronPoissonMatrix (γ t)),
      ← Dynamics.noncanonicalHamiltonianVec_def, noncanonicalHamiltonianVec_angularMomZ]
    have hinf_orth :
        Dynamics.grad (orbitronHamiltonian M α h lam0) (γ t) ⬝ᵥ infGenEz12 (γ t) = 0 := by
      have hrot_inv : ∀ θ : ℝ,
          orbitronHamiltonian M α h lam0
            (EuclideanSpace.equiv (Fin 12) ℝ
              (rotZPhase (Circle.exp θ) ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t)))) =
            orbitronHamiltonian M α h lam0 (γ t) := fun θ ↦ by
        rw [orbitronHamiltonian_rotZPhase, ContinuousLinearEquiv.apply_symm_apply]
      have hpath : HasDerivAt
          (fun θ ↦ EuclideanSpace.equiv (Fin 12) ℝ
            (rotZPhase (Circle.exp θ) ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t))))
          (infGenEz12 (γ t)) 0 := by
        have hp := hasDerivAt_rotZPhase_exp ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t)) 0
        have heq0 : EuclideanSpace.equiv (Fin 12) ℝ
            (infGenEz (rotZPhase (Circle.exp 0)
              ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t)))) = infGenEz12 (γ t) := by
          rw [Circle.exp_zero, rotZPhase_one, infGenEz_def, mkPhaseSpace_def,
            ContinuousLinearEquiv.apply_symm_apply, infGenEz12_def]
          have hx : xVec ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t)) = xCoord (γ t) := by
            ext i; simp [xVec_apply]
          have hp' : pVec ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t)) = pCoord (γ t) := by
            ext i; simp [pVec_apply]
          have hnu : nuVec ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t)) = nuCoord (γ t) := by
            ext i; simp [nuVec_apply]
          have hn : nVec ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t)) = nCoord (γ t) := by
            ext i; simp [nVec_apply]
          rw [hx, hp', hnu, hn]
        exact ((EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          0 hp).congr_deriv heq0
      have hH_at : HasFDerivAt (orbitronHamiltonian M α h lam0)
          (fderiv ℝ (orbitronHamiltonian M α h lam0) (γ t))
          (EuclideanSpace.equiv (Fin 12) ℝ
            (rotZPhase (Circle.exp 0) ((EuclideanSpace.equiv (Fin 12) ℝ).symm (γ t)))) := by
        simpa only [Circle.exp_zero, rotZPhase_one, ContinuousLinearEquiv.apply_symm_apply] using
          hH_diff.hasFDerivAt
      have hcomp := (hH_at.comp_hasDerivAt 0 hpath).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ ↦ (hrot_inv θ).symm)
      have hconst := hasDerivAt_const (0 : ℝ) (orbitronHamiltonian M α h lam0 (γ t))
      have heq0 := hcomp.unique hconst
      simpa only [Dynamics.fderiv_apply_eq_dotProduct_grad] using heq0
    rw [hinf_orth, neg_zero]
  exact ⟨dH.congr_deriv hH0, dC1.congr_deriv hC1_0, dC2.congr_deriv hC2_0,
    dj3.congr_deriv hj3_0⟩

/-! ### Section 2 equations `(5)`, `(7)`, `(8)`, `(8a)`, `(9)`, `(10)`, and `(7a)` -/

/-- Radial component $B_r(r, c')$ of the axisymmetric two-pole field in representation `(5)`. -/
@[expose] noncomputable def twoPoleRadialField (h μ₀ κ r c1 : ℝ) : ℝ :=
  ((μ₀ * κ) / (4 * Real.pi)) *
    (r / poleDistInv h 1 r c1 ^ 3 - r / poleDistInv h (-1) r c1 ^ 3)

theorem twoPoleRadialField_def (h μ₀ κ r c1 : ℝ) :
    twoPoleRadialField h μ₀ κ r c1 =
      ((μ₀ * κ) / (4 * Real.pi)) *
        (r / poleDistInv h 1 r c1 ^ 3 - r / poleDistInv h (-1) r c1 ^ 3) := rfl

/-- Axial component $B_z(r, c')$ of the axisymmetric two-pole field in representation `(5)`. -/
@[expose] noncomputable def twoPoleVerticalField (h μ₀ κ r c1 : ℝ) : ℝ :=
  -((μ₀ * κ) / (4 * Real.pi)) *
    (h / poleDistInv h 1 r c1 ^ 3 + h / poleDistInv h (-1) r c1 ^ 3)

theorem twoPoleVerticalField_def (h μ₀ κ r c1 : ℝ) :
    twoPoleVerticalField h μ₀ κ r c1 =
      -((μ₀ * κ) / (4 * Real.pi)) *
        (h / poleDistInv h 1 r c1 ^ 3 + h / poleDistInv h (-1) r c1 ^ 3) := rfl

/-- Equation `(5)` for the two-pole field `(10)`:
$\vec{B}(\vec{r}) = B_r(r, c') \vec{e}_r + B_z(r, c') \vec{e}_z$. -/
theorem twoPoleField_eq_axisymmetric (h μ₀ κ : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    twoPoleField h μ₀ κ x =
      twoPoleRadialField h μ₀ κ (rRadius x) (invCPrime x) • radialUnit x +
        twoPoleVerticalField h μ₀ κ (rRadius x) (invCPrime x) • e3 := by
  have hr : rRadius x ≠ 0 := rRadius_ne_zero_iff.mpr hx
  have hd1 := poleDistInv_eq_rRadius_pole (h := h) (s := 1) (Or.inl rfl) hx
  have hd2 := poleDistInv_eq_rRadius_pole (h := h) (s := -1) (Or.inr rfl) hx
  simp only [one_mul, neg_one_mul] at hd1 hd2
  ext i
  simp only [twoPoleField_def, poleField_def, twoPoleRadialField, twoPoleVerticalField,
    hd1, hd2, radialUnit_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    mul_one, mul_neg]
  field_simp [hr]
  ring

/-- Four spherical invariant coordinates $(r, c', c'', c''')$ of `(6)` on `Fin 12 → ℝ`. -/
@[expose] noncomputable def invMap4 (u : Fin 12 → ℝ) : Fin 4 → ℝ :=
  ![rRadius (xCoord u), invCPrime (xCoord u),
    invCDoublePrime (xCoord u) (nuCoord u), invCTriplePrime (nuCoord u)]

theorem invMap4_def (u : Fin 12 → ℝ) :
    invMap4 u =
      ![rRadius (xCoord u), invCPrime (xCoord u),
        invCDoublePrime (xCoord u) (nuCoord u), invCTriplePrime (nuCoord u)] := rfl

private lemma grad_pCoord_apply (u : Fin 12 → ℝ) (i : Fin 3) :
    Dynamics.grad (fun y : Fin 12 → ℝ ↦ pCoord y i) u =
      mkCoord12 0 (Pi.single i 1) 0 0 := by
  have hpi : (fun y : Fin 12 → ℝ ↦ pCoord y i) =
      ((ContinuousLinearMap.proj (R := ℝ) i).comp pCoord : _) := rfl
  ext k
  rw [Dynamics.grad_apply, Dynamics.partialDeriv_apply, hpi, ContinuousLinearMap.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, pCoord_apply]
  rcases fin12_eq_block_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp
  · simp [Pi.single_apply, eq_comm]
  · simp
  · simp

/-- Coordinate-momentum bracket identity $\{p_i, f\} = -\partial_{x_i} f$ underlying `(8)`. -/
theorem noncanonicalBracket_p_eq_neg_partialDeriv_x
    (f : (Fin 12 → ℝ) → ℝ) (u : Fin 12 → ℝ) (i : Fin 3) :
    Dynamics.noncanonicalBracket orbitronPoissonMatrix (fun y ↦ pCoord y i) f u =
      -Dynamics.partialDeriv (xIdx i) f u := by
  rw [Dynamics.noncanonicalBracket_apply, grad_pCoord_apply]
  have hm := orbitronPoissonMatrix_mulVec_blocks u (Dynamics.grad f u)
  rw [show mkCoord12 0 (Pi.single i (1 : ℝ)) 0 0 ⬝ᵥ
      (orbitronPoissonMatrix u *ᵥ Dynamics.grad f u) =
      0 ⬝ᵥ xCoord (orbitronPoissonMatrix u *ᵥ Dynamics.grad f u) +
        Pi.single i (1 : ℝ) ⬝ᵥ pCoord (orbitronPoissonMatrix u *ᵥ Dynamics.grad f u) +
        0 ⬝ᵥ nuCoord (orbitronPoissonMatrix u *ᵥ Dynamics.grad f u) +
        0 ⬝ᵥ nCoord (orbitronPoissonMatrix u *ᵥ Dynamics.grad f u) from by
    simp [dotProduct, sum_fin12_blocks]]
  simp [hm.2.1, Dynamics.grad_apply]

/-- Chain-rule partial derivatives of a general axisymmetric potential $U(r, c', c'', c''')$
with respect to $x, p, \nu, n$, giving equations `(7)` and `(8)` for `U4 ∘ invMap4`. -/
theorem partialDeriv_axisymmetricPotential_blocks
    (U4 : (Fin 4 → ℝ) → ℝ) {u : Fin 12 → ℝ} (hx : xCoord u ≠ 0)
    (hU : DifferentiableAt ℝ U4 (invMap4 u)) :
    (fun i : Fin 3 ↦ Dynamics.partialDeriv (xIdx i) (U4 ∘ invMap4) u) =
      Dynamics.partialDeriv 0 U4 (invMap4 u) • radialUnit (xCoord u) +
        (rRadius (xCoord u))⁻¹ •
          (Dynamics.partialDeriv 1 U4 (invMap4 u) • projPerp (radialUnit (xCoord u)) e3 +
            Dynamics.partialDeriv 2 U4 (invMap4 u) •
              projPerp (radialUnit (xCoord u)) (nuCoord u)) ∧
    (fun i : Fin 3 ↦ Dynamics.partialDeriv (pIdx i) (U4 ∘ invMap4) u) = 0 ∧
    (fun i : Fin 3 ↦ Dynamics.partialDeriv (nuIdx i) (U4 ∘ invMap4) u) =
      Dynamics.partialDeriv 2 U4 (invMap4 u) • radialUnit (xCoord u) +
        Dynamics.partialDeriv 3 U4 (invMap4 u) • e3 ∧
    (fun i : Fin 3 ↦ Dynamics.partialDeriv (nIdx i) (U4 ∘ invMap4) u) = 0 := by
  have hinv_diff : DifferentiableAt ℝ invMap4 u := by
    rw [differentiableAt_pi]
    intro k
    fin_cases k
    · exact ((contDiffAt_rRadius hx 1).differentiableAt one_ne_zero).comp u xCoord.differentiableAt
    · exact ((contDiffAt_invCPrime hx 1).differentiableAt one_ne_zero).comp u
        xCoord.differentiableAt
    · exact (contDiffAt_invCDoublePrime hx 1).differentiableAt one_ne_zero
    · exact (contDiff_invCTriplePrime 1).differentiable one_ne_zero u
  have hgrad := Dynamics.grad_comp_vec (g := U4) (φ := invMap4) hU hinv_diff
  have hr_x : ∀ i : Fin 3, Dynamics.partialDeriv (xIdx i) (fun y ↦ invMap4 y 0) u =
      radialUnit (xCoord u) i := fun i ↦ by
    have hr_fd := ((contDiffAt_rRadius hx 1).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y))
        ((fderiv ℝ rRadius (xCoord u)).comp xCoord) u :=
      HasFDerivAt.comp (g := rRadius) u hr_fd xCoord.hasFDerivAt
    rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 0) = fun y ↦ rRadius (xCoord y) from
      rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hx_single : xCoord (Pi.single (xIdx i) (1 : ℝ)) = Pi.single i 1 := by
      ext j; by_cases hij : j = i <;> simp [xCoord_apply, hij]
    rw [hx_single, Dynamics.fderiv_apply_eq_dotProduct_grad, grad_rRadius hx,
      dotProduct_single, mul_one]
  have hc1_x : ∀ i : Fin 3, Dynamics.partialDeriv (xIdx i) (fun y ↦ invMap4 y 1) u =
      (rRadius (xCoord u))⁻¹ * projPerp (radialUnit (xCoord u)) e3 i := fun i ↦ by
    have hc_fd := ((contDiffAt_invCPrime hx 1).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ invCPrime (xCoord y))
        ((fderiv ℝ invCPrime (xCoord u)).comp xCoord) u :=
      HasFDerivAt.comp (g := invCPrime) u hc_fd xCoord.hasFDerivAt
    rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 1) = fun y ↦ invCPrime (xCoord y) from
      rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hx_single : xCoord (Pi.single (xIdx i) (1 : ℝ)) = Pi.single i 1 := by
      ext j; by_cases hij : j = i <;> simp [xCoord_apply, hij]
    rw [hx_single, ← Dynamics.partialDeriv_apply, partialDeriv_invCPrime hx i]
  have hc2_x : ∀ i : Fin 3, Dynamics.partialDeriv (xIdx i) (fun y ↦ invMap4 y 2) u =
      (rRadius (xCoord u))⁻¹ * projPerp (radialUnit (xCoord u)) (nuCoord u) i :=
    fun i ↦ partialDeriv_invCDoublePrime_x hx i
  have hc3_x : ∀ i : Fin 3, Dynamics.partialDeriv (xIdx i) (fun y ↦ invMap4 y 3) u = 0 := fun i ↦ by
    rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 3) =
      fun y ↦ invCTriplePrime (nuCoord y) from rfl]
    have hfn : (fun y : Fin 12 → ℝ ↦ invCTriplePrime (nuCoord y)) =
        fun y ↦ e3 ⬝ᵥ nuCoord y := funext fun y ↦ invCTriplePrime_def _
    rw [hfn, hasFDerivAt_dotProduct_apply (hasFDerivAt_const e3 u) nuCoord.hasFDerivAt]
    have hnu_x : nuCoord (Pi.single (xIdx i) (1 : ℝ)) = 0 := by
      ext j; simp [nuCoord_apply, (xIdx_ne_nuIdx i j).symm]
    simp [hnu_x]
  have hr_nu : ∀ i : Fin 3, Dynamics.partialDeriv (nuIdx i) (fun y ↦ invMap4 y 0) u = 0 :=
    fun i ↦ by
      have hr_fd := ((contDiffAt_rRadius hx 1).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y))
          ((fderiv ℝ rRadius (xCoord u)).comp xCoord) u :=
        HasFDerivAt.comp (g := rRadius) u hr_fd xCoord.hasFDerivAt
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 0) =
        fun y ↦ rRadius (xCoord y) from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have hnx : xCoord (Pi.single (nuIdx i) (1 : ℝ)) = 0 := by ext j; simp [xCoord_apply]
      simp [hnx]
  have hc1_nu : ∀ i : Fin 3, Dynamics.partialDeriv (nuIdx i) (fun y ↦ invMap4 y 1) u = 0 :=
    fun i ↦ by
      have hc_fd := ((contDiffAt_invCPrime hx 1).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ invCPrime (xCoord y))
          ((fderiv ℝ invCPrime (xCoord u)).comp xCoord) u :=
        HasFDerivAt.comp (g := invCPrime) u hc_fd xCoord.hasFDerivAt
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 1) =
        fun y ↦ invCPrime (xCoord y) from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have hnx : xCoord (Pi.single (nuIdx i) (1 : ℝ)) = 0 := by ext j; simp [xCoord_apply]
      simp [hnx]
  have hc2_nu : ∀ i : Fin 3, Dynamics.partialDeriv (nuIdx i) (fun y ↦ invMap4 y 2) u =
      radialUnit (xCoord u) i := fun i ↦ by
    have hru : DifferentiableAt ℝ (radialUnit ∘ xCoord) u :=
      ((contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero).comp u xCoord.differentiableAt
    rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 2) =
      fun y ↦ nuCoord y ⬝ᵥ (radialUnit ∘ xCoord) y from rfl,
      hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt hru.hasFDerivAt]
    have hnx : xCoord (Pi.single (nuIdx i) (1 : ℝ)) = 0 := by ext j; simp [xCoord_apply]
    have hcomp_nu : fderiv ℝ (radialUnit ∘ xCoord) u (Pi.single (nuIdx i) 1) = 0 := by
      rw [fderiv_comp _ ((contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero)
        xCoord.differentiableAt, ContinuousLinearMap.comp_apply, xCoord.fderiv, hnx, map_zero]
    have hnu_nu : nuCoord (Pi.single (nuIdx i) (1 : ℝ)) = Pi.single i 1 := by
      ext j; by_cases hij : j = i <;> simp [nuCoord_apply, hij]
    rw [hcomp_nu, dotProduct_zero, zero_add, hnu_nu, dotProduct_comm (Pi.single i (1 : ℝ)),
      dotProduct_single, mul_one]
    rfl
  have hc3_nu : ∀ i : Fin 3, Dynamics.partialDeriv (nuIdx i) (fun y ↦ invMap4 y 3) u = e3 i :=
    fun i ↦ by
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 3) =
        fun y ↦ invCTriplePrime (nuCoord y) from rfl]
      have hfn : (fun y : Fin 12 → ℝ ↦ invCTriplePrime (nuCoord y)) =
          fun y ↦ e3 ⬝ᵥ nuCoord y := funext fun y ↦ invCTriplePrime_def _
      rw [hfn, hasFDerivAt_dotProduct_apply (hasFDerivAt_const e3 u) nuCoord.hasFDerivAt]
      have hnu_nu : nuCoord (Pi.single (nuIdx i) (1 : ℝ)) = Pi.single i 1 := by
        ext j; by_cases hij : j = i <;> simp [nuCoord_apply, hij]
      rw [zero_apply, zero_dotProduct, add_zero, hnu_nu, dotProduct_single, mul_one]
  have hp_inv : ∀ (k : Fin 4) (i : Fin 3),
      Dynamics.partialDeriv (pIdx i) (fun y ↦ invMap4 y k) u = 0 := fun k i ↦ by
    have hpx : xCoord (Pi.single (pIdx i) (1 : ℝ)) = 0 := by ext j; simp [xCoord_apply]
    have hpnu : nuCoord (Pi.single (pIdx i) (1 : ℝ)) = 0 := by ext j; simp [nuCoord_apply]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
      rfl | rfl | rfl | rfl
    · have hr_fd := ((contDiffAt_rRadius hx 1).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y))
          ((fderiv ℝ rRadius (xCoord u)).comp xCoord) u :=
        HasFDerivAt.comp (g := rRadius) u hr_fd xCoord.hasFDerivAt
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 0) =
        fun y ↦ rRadius (xCoord y) from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        hpx, map_zero]
    · have hc_fd := ((contDiffAt_invCPrime hx 1).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ invCPrime (xCoord y))
          ((fderiv ℝ invCPrime (xCoord u)).comp xCoord) u :=
        HasFDerivAt.comp (g := invCPrime) u hc_fd xCoord.hasFDerivAt
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 1) =
        fun y ↦ invCPrime (xCoord y) from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        hpx, map_zero]
    · have hru : DifferentiableAt ℝ (radialUnit ∘ xCoord) u :=
        ((contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero).comp u xCoord.differentiableAt
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 2) =
        fun y ↦ nuCoord y ⬝ᵥ (radialUnit ∘ xCoord) y from rfl,
        hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt hru.hasFDerivAt, hpnu, zero_dotProduct,
        add_zero, fderiv_comp _ ((contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero)
          xCoord.differentiableAt, ContinuousLinearMap.comp_apply, xCoord.fderiv, hpx, map_zero,
        dotProduct_zero]
    · rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 3) =
        fun y ↦ e3 ⬝ᵥ nuCoord y from funext fun y ↦ invCTriplePrime_def _,
        hasFDerivAt_dotProduct_apply (hasFDerivAt_const e3 u) nuCoord.hasFDerivAt, hpnu]
      simp
  have hn_inv : ∀ (k : Fin 4) (i : Fin 3),
      Dynamics.partialDeriv (nIdx i) (fun y ↦ invMap4 y k) u = 0 := fun k i ↦ by
    have hnx : xCoord (Pi.single (nIdx i) (1 : ℝ)) = 0 := by ext j; simp [xCoord_apply]
    have hnnu : nuCoord (Pi.single (nIdx i) (1 : ℝ)) = 0 := by ext j; simp [nuCoord_apply]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
      rfl | rfl | rfl | rfl
    · have hr_fd := ((contDiffAt_rRadius hx 1).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y))
          ((fderiv ℝ rRadius (xCoord u)).comp xCoord) u :=
        HasFDerivAt.comp (g := rRadius) u hr_fd xCoord.hasFDerivAt
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 0) =
        fun y ↦ rRadius (xCoord y) from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        hnx, map_zero]
    · have hc_fd := ((contDiffAt_invCPrime hx 1).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ invCPrime (xCoord y))
          ((fderiv ℝ invCPrime (xCoord u)).comp xCoord) u :=
        HasFDerivAt.comp (g := invCPrime) u hc_fd xCoord.hasFDerivAt
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 1) =
        fun y ↦ invCPrime (xCoord y) from rfl, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        hnx, map_zero]
    · have hru : DifferentiableAt ℝ (radialUnit ∘ xCoord) u :=
        ((contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero).comp u xCoord.differentiableAt
      rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 2) =
        fun y ↦ nuCoord y ⬝ᵥ (radialUnit ∘ xCoord) y from rfl,
        hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt hru.hasFDerivAt, hnnu, zero_dotProduct,
        add_zero, fderiv_comp _ ((contDiffAt_radialUnit hx 1).differentiableAt one_ne_zero)
          xCoord.differentiableAt, ContinuousLinearMap.comp_apply, xCoord.fderiv, hnx, map_zero,
        dotProduct_zero]
    · rw [Dynamics.partialDeriv_apply, show (fun y ↦ invMap4 y 3) =
        fun y ↦ e3 ⬝ᵥ nuCoord y from funext fun y ↦ invCTriplePrime_def _,
        hasFDerivAt_dotProduct_apply (hasFDerivAt_const e3 u) nuCoord.hasFDerivAt, hnnu]
      simp
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have hk := congrFun hgrad (xIdx i)
    rw [Dynamics.grad_apply] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Dynamics.grad_apply,
      Fin.sum_univ_four, Fin.isValue] at hk
    rw [hk, hr_x i, hc1_x i, hc2_x i, hc3_x i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
    ring
  · have hk := congrFun hgrad (pIdx i)
    rw [Dynamics.grad_apply] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Dynamics.grad_apply,
      Fin.sum_univ_four, Fin.isValue] at hk
    rw [hk, hp_inv 0 i, hp_inv 1 i, hp_inv 2 i, hp_inv 3 i]
    simp
  · have hk := congrFun hgrad (nuIdx i)
    rw [Dynamics.grad_apply] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Dynamics.grad_apply,
      Fin.sum_univ_four, Fin.isValue] at hk
    rw [hk, hr_nu i, hc1_nu i, hc2_nu i, hc3_nu i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_add]
  · have hk := congrFun hgrad (nIdx i)
    rw [Dynamics.grad_apply] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Dynamics.grad_apply,
      Fin.sum_univ_four, Fin.isValue] at hk
    rw [hk, hn_inv 0 i, hn_inv 1 i, hn_inv 2 i, hn_inv 3 i]
    simp

/-- General axisymmetric Hamiltonian system `(7)` (`main.tex:240-254`) for any differentiable
potential $U(r, c', c'', c''')$ and $H = T(p, n) + U(r, c', c'', c''')$. -/
theorem axisymmetricHamiltonianVec_blocks
    {M : ℝ} (hM : M ≠ 0) (α : ℝ) (U4 : (Fin 4 → ℝ) → ℝ) {u : Fin 12 → ℝ} (hx : xCoord u ≠ 0)
    (hU : DifferentiableAt ℝ U4 (invMap4 u)) :
    let H := fun y : Fin 12 → ℝ ↦ kineticEnergy M α y + (U4 ∘ invMap4) y
    let X := Dynamics.noncanonicalHamiltonianVec orbitronPoissonMatrix H u
    xCoord X = M⁻¹ • pCoord u ∧
    pCoord X =
      -(Dynamics.partialDeriv 0 U4 (invMap4 u) • radialUnit (xCoord u)) -
        (rRadius (xCoord u))⁻¹ •
          (Dynamics.partialDeriv 1 U4 (invMap4 u) • projPerp (radialUnit (xCoord u)) e3 +
            Dynamics.partialDeriv 2 U4 (invMap4 u) •
              projPerp (radialUnit (xCoord u)) (nuCoord u)) ∧
    nuCoord X = α • (nCoord u ⨯₃ nuCoord u) ∧
    nCoord X =
      -(nuCoord u ⨯₃
        (Dynamics.partialDeriv 2 U4 (invMap4 u) • radialUnit (xCoord u) +
          Dynamics.partialDeriv 3 U4 (invMap4 u) • e3)) := by
  intro H X
  have hblocks := partialDeriv_axisymmetricPotential_blocks U4 hx hU
  have hinv_diff : DifferentiableAt ℝ invMap4 u := by
    rw [differentiableAt_pi]
    intro k
    fin_cases k
    · exact ((contDiffAt_rRadius hx 1).differentiableAt one_ne_zero).comp u xCoord.differentiableAt
    · exact ((contDiffAt_invCPrime hx 1).differentiableAt one_ne_zero).comp u
        xCoord.differentiableAt
    · exact (contDiffAt_invCDoublePrime hx 1).differentiableAt one_ne_zero
    · exact (contDiff_invCTriplePrime 1).differentiable one_ne_zero u
  have hT := (contDiff_kineticEnergy M α 1).differentiable one_ne_zero u
  have hUcomp := hU.comp u hinv_diff
  have hgradH : Dynamics.grad H u =
      mkCoord12
        (fun i ↦ Dynamics.partialDeriv (xIdx i) (U4 ∘ invMap4) u)
        (M⁻¹ • pCoord u)
        (fun i ↦ Dynamics.partialDeriv (nuIdx i) (U4 ∘ invMap4) u)
        (α • nCoord u) := by
    ext k
    rw [Dynamics.grad_apply, Dynamics.partialDeriv_add k hT hUcomp]
    have hTgrad := congrFun (grad_kineticEnergy hM α u) k
    rw [Dynamics.grad_apply] at hTgrad
    rw [hTgrad]
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp
    · rw [congrFun hblocks.2.1 i, Pi.zero_apply, add_zero]; simp
    · simp
    · rw [congrFun hblocks.2.2.2 i, Pi.zero_apply, add_zero]; simp
  have hm := orbitronPoissonMatrix_mulVec_blocks u (Dynamics.grad H u)
  rw [hgradH] at hm
  simp only [xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12, nCoord_mkCoord12] at hm
  dsimp [X]
  rw [Dynamics.noncanonicalHamiltonianVec_def, hgradH]
  have hcross_smul : ∀ (c : ℝ) (a b : Fin 3 → ℝ), a ⨯₃ (c • b) = c • (a ⨯₃ b) :=
    fun c a b ↦ by ext i; fin_cases i <;> simp [cross_apply]
  refine ⟨hm.1, ?_, ?_, ?_⟩
  · rw [hm.2.1, hblocks.1, neg_add_rev, add_comm]
    rfl
  · rw [hm.2.2.1]
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  · have hnn : nCoord u ⨯₃ (α • nCoord u) = 0 := by
      rw [hcross_smul, cross_self, smul_zero]
    rw [hm.2.2.2, hblocks.2.2.1, hnn, sub_zero]

/-- Equation `(8)`: $\{p_i, U\} = \partial_r U \{p_i, r\} + \partial_{c'} U \{p_i, c'\} +
\partial_{c''} U \{p_i, c''\}$. -/
theorem noncanonicalBracket_p_axisymmetricPotential
    (U4 : (Fin 4 → ℝ) → ℝ) {u : Fin 12 → ℝ} (hx : xCoord u ≠ 0)
    (hU : DifferentiableAt ℝ U4 (invMap4 u)) (i : Fin 3) :
    Dynamics.noncanonicalBracket orbitronPoissonMatrix (fun y ↦ pCoord y i) (U4 ∘ invMap4) u =
      Dynamics.partialDeriv 0 U4 (invMap4 u) *
          Dynamics.noncanonicalBracket orbitronPoissonMatrix
            (fun y ↦ pCoord y i) (fun y ↦ rRadius (xCoord y)) u +
        Dynamics.partialDeriv 1 U4 (invMap4 u) *
          Dynamics.noncanonicalBracket orbitronPoissonMatrix
            (fun y ↦ pCoord y i) (fun y ↦ invCPrime (xCoord y)) u +
        Dynamics.partialDeriv 2 U4 (invMap4 u) *
          Dynamics.noncanonicalBracket orbitronPoissonMatrix
            (fun y ↦ pCoord y i) (fun y ↦ invCDoublePrime (xCoord y) (nuCoord y)) u := by
  have hblocks := partialDeriv_axisymmetricPotential_blocks U4 hx hU
  have hr_pd : Dynamics.partialDeriv (xIdx i) (fun y ↦ rRadius (xCoord y)) u =
      radialUnit (xCoord u) i := by
    have hr_fd := ((contDiffAt_rRadius hx 1).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ rRadius (xCoord y))
        ((fderiv ℝ rRadius (xCoord u)).comp xCoord) u :=
      HasFDerivAt.comp (g := rRadius) u hr_fd xCoord.hasFDerivAt
    rw [Dynamics.partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hx_single : xCoord (Pi.single (xIdx i) (1 : ℝ)) = Pi.single i 1 := by
      ext j; by_cases hij : j = i <;> simp [xCoord_apply, hij]
    rw [hx_single, Dynamics.fderiv_apply_eq_dotProduct_grad, grad_rRadius hx,
      dotProduct_single, mul_one]
  have hc1_pd : Dynamics.partialDeriv (xIdx i) (fun y ↦ invCPrime (xCoord y)) u =
      (rRadius (xCoord u))⁻¹ * projPerp (radialUnit (xCoord u)) e3 i := by
    have hc_fd := ((contDiffAt_invCPrime hx 1).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp : HasFDerivAt (fun y : Fin 12 → ℝ ↦ invCPrime (xCoord y))
        ((fderiv ℝ invCPrime (xCoord u)).comp xCoord) u :=
      HasFDerivAt.comp (g := invCPrime) u hc_fd xCoord.hasFDerivAt
    rw [Dynamics.partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hx_single : xCoord (Pi.single (xIdx i) (1 : ℝ)) = Pi.single i 1 := by
      ext j; by_cases hij : j = i <;> simp [xCoord_apply, hij]
    rw [hx_single, ← Dynamics.partialDeriv_apply, partialDeriv_invCPrime hx i]
  have hc2_pd := partialDeriv_invCDoublePrime_x hx i
  rw [noncanonicalBracket_p_eq_neg_partialDeriv_x (U4 ∘ invMap4) u i,
    noncanonicalBracket_p_eq_neg_partialDeriv_x (fun y ↦ rRadius (xCoord y)) u i,
    noncanonicalBracket_p_eq_neg_partialDeriv_x (fun y ↦ invCPrime (xCoord y)) u i,
    noncanonicalBracket_p_eq_neg_partialDeriv_x
      (fun y ↦ invCDoublePrime (xCoord y) (nuCoord y)) u i,
    congrFun hblocks.1 i, hr_pd, hc1_pd, hc2_pd]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- General classical equations `(8a)`, `(10)` (`main.tex:284`), and `(7a)` (`main.tex:289-295`,
Remark 3 at `main.tex:312-316`): for any external magnetic field $\vec{B}(\vec{r})$ differentiable
at $\vec{x}$ and dipole potential $U = -(\vec{\mu} \cdot \vec{B})$ (`(4)`), the Hamiltonian vector
field satisfies $\dot{\vec{r}} = \vec{p}/M$, $\dot{\vec{p}} = \nabla_x(\vec{\mu} \cdot \vec{B})$,
$\dot{\vec{\mu}} = (\vec{n} \times \vec{\mu}) / I_\perp$, and $\dot{\vec{n}} = \vec{\mu} \times
\vec{B}$. -/
theorem generalDipoleHamiltonianVec_blocks
    {M Iperp : ℝ} (hM : M ≠ 0) (μ : ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    {u : Fin 12 → ℝ} (hB : DifferentiableAt ℝ B (xCoord u)) :
    let H := fun y : Fin 12 → ℝ ↦
      kineticEnergy M Iperp⁻¹ y - ((μ • nuCoord y) ⬝ᵥ B (xCoord y))
    let X := Dynamics.noncanonicalHamiltonianVec orbitronPoissonMatrix H u
    xCoord X = M⁻¹ • pCoord u ∧
    pCoord X =
      (fun i ↦ Dynamics.partialDeriv (xIdx i)
        (fun y ↦ (μ • nuCoord y) ⬝ᵥ B (xCoord y)) u) ∧
    (μ • nuCoord X) = Iperp⁻¹ • (nCoord u ⨯₃ (μ • nuCoord u)) ∧
    nCoord X = (μ • nuCoord u) ⨯₃ B (xCoord u) := by
  intro H X
  have hBx : DifferentiableAt ℝ (B ∘ xCoord) u := hB.comp u xCoord.differentiableAt
  have hmunu : DifferentiableAt ℝ (fun y : Fin 12 → ℝ ↦ μ • nuCoord y) u :=
    nuCoord.differentiableAt.const_smul μ
  have hdot_diff : DifferentiableAt ℝ
      (fun y : Fin 12 → ℝ ↦ (μ • nuCoord y) ⬝ᵥ B (xCoord y)) u :=
    differentiableAt_dotProduct hmunu hBx
  have hT := (contDiff_kineticEnergy M Iperp⁻¹ 1).differentiable one_ne_zero u
  have hfn_dot : (fun y : Fin 12 → ℝ ↦ (μ • nuCoord y) ⬝ᵥ B (xCoord y)) =
      fun y ↦ μ * (nuCoord y ⬝ᵥ (B ∘ xCoord) y) :=
    funext fun y ↦ by rw [smul_dotProduct, smul_eq_mul]; rfl
  have hpd_p : ∀ i : Fin 3,
      Dynamics.partialDeriv (pIdx i) (fun y ↦ (μ • nuCoord y) ⬝ᵥ B (xCoord y)) u = 0 := fun i ↦ by
    have hpx : xCoord (Pi.single (pIdx i) (1 : ℝ)) = 0 := by ext j; simp [xCoord_apply]
    have hpnu : nuCoord (Pi.single (pIdx i) (1 : ℝ)) = 0 := by ext j; simp [nuCoord_apply]
    rw [hfn_dot, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_apply,
      hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt hBx.hasFDerivAt,
      fderiv_comp _ hB xCoord.differentiableAt, ContinuousLinearMap.comp_apply, xCoord.fderiv,
      hpx, map_zero, dotProduct_zero, zero_add]
    simp [hpnu]
  have hpd_nu : ∀ i : Fin 3,
      Dynamics.partialDeriv (nuIdx i) (fun y ↦ (μ • nuCoord y) ⬝ᵥ B (xCoord y)) u =
        (μ • B (xCoord u)) i := fun i ↦ by
    have hnx : xCoord (Pi.single (nuIdx i) (1 : ℝ)) = 0 := by ext j; simp [xCoord_apply]
    have hnu_nu : nuCoord (Pi.single (nuIdx i) (1 : ℝ)) = Pi.single i 1 := by
      ext j; by_cases hij : j = i <;> simp [nuCoord_apply, hij]
    rw [hfn_dot, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_apply,
      hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt hBx.hasFDerivAt,
      fderiv_comp _ hB xCoord.differentiableAt, ContinuousLinearMap.comp_apply, xCoord.fderiv,
      hnx, map_zero, dotProduct_zero, zero_add]
    change μ * (nuCoord (Pi.single (nuIdx i) 1) ⬝ᵥ B (xCoord u)) = (μ • B (xCoord u)) i
    rw [hnu_nu, dotProduct_comm, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul]
  have hpd_n : ∀ i : Fin 3,
      Dynamics.partialDeriv (nIdx i) (fun y ↦ (μ • nuCoord y) ⬝ᵥ B (xCoord y)) u = 0 := fun i ↦ by
    have hnx : xCoord (Pi.single (nIdx i) (1 : ℝ)) = 0 := by ext j; simp [xCoord_apply]
    have hnnu : nuCoord (Pi.single (nIdx i) (1 : ℝ)) = 0 := by ext j; simp [nuCoord_apply]
    rw [hfn_dot, Dynamics.partialDeriv_const_mul, Dynamics.partialDeriv_apply,
      hasFDerivAt_dotProduct_apply nuCoord.hasFDerivAt hBx.hasFDerivAt,
      fderiv_comp _ hB xCoord.differentiableAt, ContinuousLinearMap.comp_apply, xCoord.fderiv,
      hnx, map_zero, dotProduct_zero, zero_add]
    simp [hnnu]
  have hgradH : Dynamics.grad H u =
      mkCoord12
        (-(fun i ↦ Dynamics.partialDeriv (xIdx i) (fun y ↦ (μ • nuCoord y) ⬝ᵥ B (xCoord y)) u))
        (M⁻¹ • pCoord u)
        (-(μ • B (xCoord u)))
        (Iperp⁻¹ • nCoord u) := by
    ext k
    rw [Dynamics.grad_apply, Dynamics.partialDeriv_sub k hT hdot_diff]
    have hTgrad := congrFun (grad_kineticEnergy hM Iperp⁻¹ u) k
    rw [Dynamics.grad_apply] at hTgrad
    rw [hTgrad]
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp
    · rw [hpd_p i, sub_zero]; simp
    · rw [hpd_nu i]; simp
    · rw [hpd_n i, sub_zero]; simp
  have hm := orbitronPoissonMatrix_mulVec_blocks u (Dynamics.grad H u)
  rw [hgradH] at hm
  simp only [xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12, nCoord_mkCoord12] at hm
  dsimp [X]
  rw [Dynamics.noncanonicalHamiltonianVec_def, hgradH]
  refine ⟨hm.1, ?_, ?_, ?_⟩
  · rw [hm.2.1, neg_neg]
  · rw [hm.2.2.1]
    ext i; fin_cases i <;> simp [cross_apply] <;> ring
  · rw [hm.2.2.2]
    ext i; fin_cases i <;> simp [cross_apply] <;> ring

/-- Equations `(9)`, `(10)`, `(8a)`, and `(7a)` specialized to the two-pole field `(10)`:
$(\vec{e}_r \partial_{c''} + \vec{e}_z \partial_{c'''}) U = -\mu \vec{B}$,
$\dot{\vec{p}} = \nabla_x(\vec{\mu} \cdot \vec{B})$, and $\dot{\vec{n}} = \vec{\mu} \times
\vec{B}$. -/
theorem axisymmetricDipole_torque_and_orbitronVec12_dipole_form
    {M : ℝ} (hM : M ≠ 0) (α h μ₀ κ μ lam0 : ℝ) (hlam : lam0 = μ₀ * κ * μ)
    {u : Fin 12 → ℝ} (hu : AwayFromPoles h (xCoord u)) (hx : xCoord u ≠ 0) :
    ((Dynamics.partialDeriv 2
        (fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)) (invMap4 u)) •
        radialUnit (xCoord u) +
      (Dynamics.partialDeriv 3
        (fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)) (invMap4 u)) • e3 =
      -(μ • twoPoleField h μ₀ κ (xCoord u))) ∧
    pCoord (orbitronVec12 M α h lam0 u) =
      (fun i : Fin 3 ↦
        Dynamics.partialDeriv (xIdx i)
          (fun y ↦ (μ • nuCoord y) ⬝ᵥ twoPoleField h μ₀ κ (xCoord y)) u) ∧
    nCoord (orbitronVec12 M α h lam0 u) =
      (μ • nuCoord u) ⨯₃ twoPoleField h μ₀ κ (xCoord u) := by
  have hblocks := orbitronVec12_blocks hM α h lam0 hu
  have hpot : (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) =ᶠ[nhds u]
      ((fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)) ∘ invMap4) := by
    have hopen : IsOpen {y : Fin 12 → ℝ | xCoord y ≠ 0} :=
      isOpen_ne.preimage xCoord.continuous
    refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy ↦ ?_
    exact potentialCart_eq_potentialInv h lam0 hy
  have hU4_diff : DifferentiableAt ℝ
      (fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)) (invMap4 u) := by
    have hp1 : 0 < rRadius (xCoord u) ^ 2 - 2 * 1 * h * rRadius (xCoord u) * invCPrime (xCoord u) +
        h ^ 2 := by
      have hsq : rRadius (xCoord u) ^ 2 - 2 * 1 * h * rRadius (xCoord u) * invCPrime (xCoord u) +
          h ^ 2 = rRadius (xCoord u - h • e3) ^ 2 := by
        simpa using (rRadius_pole_sq h 1 (xCoord u) hx).symm
      rw [hsq]
      exact sq_pos_of_pos (rRadius_pos_iff.mpr hu.1)
    have hp2 : 0 < rRadius (xCoord u) ^ 2 - 2 * (-1) * h * rRadius (xCoord u) *
        invCPrime (xCoord u) + h ^ 2 := by
      have hsq : rRadius (xCoord u) ^ 2 - 2 * (-1) * h * rRadius (xCoord u) *
          invCPrime (xCoord u) + h ^ 2 = rRadius (xCoord u - (-h) • e3) ^ 2 := by
        simpa [neg_smul] using (rRadius_pole_sq h (-1) (xCoord u) hx).symm
      rw [hsq]
      exact sq_pos_of_pos (rRadius_pos_iff.mpr hu.2)
    have hR1_pos := poleDistInv_pos (h := h) (s := 1) (Or.inl rfl) hp1
    have hR2_pos := poleDistInv_pos (h := h) (s := -1) (Or.inr rfl) hp2
    have hcont1 : DifferentiableAt ℝ
        (fun q : Fin 4 → ℝ ↦ polePotentialInv h 1 (q 0) (q 1) (q 2) (q 3)) (invMap4 u) := by
      have hnum : DifferentiableAt ℝ (fun q : Fin 4 → ℝ ↦ q 0 * q 2 - 1 * h * q 3)
          (invMap4 u) :=
        ((differentiableAt_pi.mp differentiableAt_id 0).mul
          (differentiableAt_pi.mp differentiableAt_id 2)).sub
          ((differentiableAt_const _).mul (differentiableAt_pi.mp differentiableAt_id 3))
      have hrad : DifferentiableAt ℝ
          (fun q : Fin 4 → ℝ ↦ q 0 ^ 2 - 2 * 1 * h * q 0 * q 1 + h ^ 2) (invMap4 u) :=
        (((differentiableAt_pi.mp differentiableAt_id 0).pow 2).sub
          (((differentiableAt_const _).mul
            (differentiableAt_pi.mp differentiableAt_id 0)).mul
            (differentiableAt_pi.mp differentiableAt_id 1))).add (differentiableAt_const _)
      have hR : DifferentiableAt ℝ
          (fun q : Fin 4 → ℝ ↦ poleDistInv h 1 (q 0) (q 1)) (invMap4 u) :=
        (Real.hasDerivAt_sqrt hp1.ne').differentiableAt.comp (invMap4 u) hrad
      exact (hnum.fun_mul ((hR.pow 3).fun_inv (pow_ne_zero 3 hR1_pos.ne'))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp [polePotentialInv_def, div_eq_mul_inv])
    have hcont2 : DifferentiableAt ℝ
        (fun q : Fin 4 → ℝ ↦ polePotentialInv h (-1) (q 0) (q 1) (q 2) (q 3)) (invMap4 u) := by
      have hnum : DifferentiableAt ℝ (fun q : Fin 4 → ℝ ↦ q 0 * q 2 - (-1) * h * q 3)
          (invMap4 u) :=
        ((differentiableAt_pi.mp differentiableAt_id 0).mul
          (differentiableAt_pi.mp differentiableAt_id 2)).sub
          ((differentiableAt_const _).mul (differentiableAt_pi.mp differentiableAt_id 3))
      have hrad : DifferentiableAt ℝ
          (fun q : Fin 4 → ℝ ↦ q 0 ^ 2 - 2 * (-1) * h * q 0 * q 1 + h ^ 2) (invMap4 u) :=
        (((differentiableAt_pi.mp differentiableAt_id 0).pow 2).sub
          (((differentiableAt_const _).mul
            (differentiableAt_pi.mp differentiableAt_id 0)).mul
            (differentiableAt_pi.mp differentiableAt_id 1))).add (differentiableAt_const _)
      have hR : DifferentiableAt ℝ
          (fun q : Fin 4 → ℝ ↦ poleDistInv h (-1) (q 0) (q 1)) (invMap4 u) :=
        (Real.hasDerivAt_sqrt hp2.ne').differentiableAt.comp (invMap4 u) hrad
      exact (hnum.fun_mul ((hR.pow 3).fun_inv (pow_ne_zero 3 hR2_pos.ne'))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by simp [polePotentialInv_def, div_eq_mul_inv])
    exact (hcont1.sub hcont2).const_mul _
  have hnu_chain := (partialDeriv_axisymmetricPotential_blocks
    (fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)) hx hU4_diff).2.2.1
  have hnu_eq : (fun i : Fin 3 ↦
      Dynamics.partialDeriv (nuIdx i)
        (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) =
      (fun i : Fin 3 ↦
        Dynamics.partialDeriv (nuIdx i)
          ((fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)) ∘ invMap4) u) := by
    ext i
    simp only [Dynamics.partialDeriv_apply, hpot.fderiv_eq]
  have hgradU_nu := (partialDeriv_potentialCart_blocks h lam0 hu).2.2.1
  have hB_eq : (fun i : Fin 3 ↦
      Dynamics.partialDeriv (nuIdx i)
        (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) =
      -(μ • twoPoleField h μ₀ κ (xCoord u)) := by
    rw [hgradU_nu]
    ext i
    simp only [twoPoleField_def, poleField_def, hlam, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul, mul_one, mul_neg, div_eq_mul_inv]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← hnu_chain, ← hnu_eq, hB_eq]
  · rw [hblocks.2.1]
    have hpot_dot : (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) =
        fun y ↦ -((μ • nuCoord y) ⬝ᵥ twoPoleField h μ₀ κ (xCoord y)) :=
      funext fun y ↦ (neg_dipole_dot_twoPoleField_eq_potentialCart h μ₀ κ μ lam0 hlam
        (xCoord y) (nuCoord y)).symm
    ext i
    rw [Pi.neg_apply, hpot_dot, Dynamics.partialDeriv_neg, neg_neg]
  · rw [hblocks.2.2.2, hB_eq]
    ext i
    fin_cases i <;> simp [cross_apply] <;> ring

end

end Papers.arxiv_1205_4203
