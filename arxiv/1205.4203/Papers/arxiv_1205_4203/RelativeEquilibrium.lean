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

public import Papers.arxiv_1205_4203.MagneticModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative Equilibrium, Supporting Point, and Lagrange Multipliers

This module formalizes Subsections 4.1–4.3 (`main.tex:414-580`) of Stanislav S. Zub,
*"Orbitron. Part I. Stable orbital motion of magnetic dipole in the field of permanent magnets"*
(`arXiv:1205.4203v1`):

- **Subsection 4.2 (`Point`, L468-509)**: supporting point $z_e$ `(21)`, invariant evaluations
  `(23)-(24)`, pole-potential derivatives `(25)`, and cancellation `(22)`.
- **Subsection 4.1 (`RE`, L414-467)**: relative equilibrium equations `(18)-(20)`, circular orbit
  solutions in the $z = 0$ plane with $\vec{\nu} \parallel \vec{e}_z$ and
  $\vec{n} \parallel \vec{e}_z$, plus the localized discrepancy counterexample and sharp repair for
  $\partial_{c'''} U|_{z_e} = K \ne 0$ (`main.tex:443`).
- **Subsection 4.3 (`Stability1`, L511-580)**: conserved integral differentials `(27)`, the
  localized discrepancy counterexample and sharp repair for double-counted $\lambda_1, \lambda_2$
  scaling between `(26)` and `(28)` (`main.tex:518-535`), differentials `(29)-(31)` of $U$, $T$,
  and the efficiency function $\tilde{H}$, and the necessary stationarity condition
  $d\tilde{H}|_{z_e} = 0 \iff$ Lagrange multiplier relations `(32)-(34)`.
-/

namespace Papers.arxiv_1205_4203

public section

open PaperLib
open scoped Matrix

/-! ### Subsection 4.2: Supporting point $z_e$ `(21)` and potential derivatives `(22)-(25)` -/

/-- Supporting point $z_e = (r_0 \vec{e}_1, p_0 \vec{e}_2, -\vec{e}_3, n_0 \vec{e}_3)$ on
`Fin 12 → ℝ` (eq. `(21)`, `main.tex:472-479`). -/
@[expose] def suppPoint12 (r0 p0 n0 : ℝ) : Fin 12 → ℝ :=
  mkCoord12 (r0 • e1) (p0 • e2) (-e3) (n0 • e3)

theorem suppPoint12_def (r0 p0 n0 : ℝ) :
    suppPoint12 r0 p0 n0 = mkCoord12 (r0 • e1) (p0 • e2) (-e3) (n0 • e3) := rfl

@[simp] theorem xCoord_suppPoint12 (r0 p0 n0 : ℝ) :
    xCoord (suppPoint12 r0 p0 n0) = r0 • e1 := by simp [suppPoint12]

@[simp] theorem pCoord_suppPoint12 (r0 p0 n0 : ℝ) :
    pCoord (suppPoint12 r0 p0 n0) = p0 • e2 := by simp [suppPoint12]

@[simp] theorem nuCoord_suppPoint12 (r0 p0 n0 : ℝ) :
    nuCoord (suppPoint12 r0 p0 n0) = -e3 := by simp [suppPoint12]

@[simp] theorem nCoord_suppPoint12 (r0 p0 n0 : ℝ) :
    nCoord (suppPoint12 r0 p0 n0) = n0 • e3 := by simp [suppPoint12]

/-- Supporting point $z_e$ lifted to `PhaseSpace` (eq. `(21)`). -/
@[expose] noncomputable def suppPoint (r0 p0 n0 : ℝ) : PhaseSpace :=
  mkPhaseSpace (r0 • e1) (p0 • e2) (-e3) (n0 • e3)

theorem suppPoint_def (r0 p0 n0 : ℝ) :
    suppPoint r0 p0 n0 = mkPhaseSpace (r0 • e1) (p0 • e2) (-e3) (n0 • e3) := rfl

@[simp] theorem xVec_suppPoint (r0 p0 n0 : ℝ) : xVec (suppPoint r0 p0 n0) = r0 • e1 := by
  simp [suppPoint]

@[simp] theorem pVec_suppPoint (r0 p0 n0 : ℝ) : pVec (suppPoint r0 p0 n0) = p0 • e2 := by
  simp [suppPoint]

@[simp] theorem nuVec_suppPoint (r0 p0 n0 : ℝ) : nuVec (suppPoint r0 p0 n0) = -e3 := by
  simp [suppPoint]

@[simp] theorem nVec_suppPoint (r0 p0 n0 : ℝ) : nVec (suppPoint r0 p0 n0) = n0 • e3 := by
  simp [suppPoint]

@[simp] theorem equiv_suppPoint (r0 p0 n0 : ℝ) :
    EuclideanSpace.equiv (Fin 12) ℝ (suppPoint r0 p0 n0) = suppPoint12 r0 p0 n0 :=
  (EuclideanSpace.equiv (Fin 12) ℝ).apply_symm_apply _

/-- Distance $R = (r_0^2 + h^2)^{1/2}$ from the supporting point $z_e$ to either magnetic pole
(eq. `(24)`, `main.tex:497`). -/
@[expose] noncomputable def suppPoleDist (r0 h : ℝ) : ℝ :=
  Real.sqrt (r0 ^ 2 + h ^ 2)

theorem suppPoleDist_def (r0 h : ℝ) : suppPoleDist r0 h = Real.sqrt (r0 ^ 2 + h ^ 2) := rfl

theorem suppPoleDist_pos {r0 h : ℝ} (hpos : 0 < r0 ^ 2 + h ^ 2) : 0 < suppPoleDist r0 h :=
  Real.sqrt_pos.mpr hpos

theorem suppPoleDist_sq (r0 h : ℝ) : suppPoleDist r0 h ^ 2 = r0 ^ 2 + h ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Coupling parameter $K = \frac{\lambda_0 h}{2\pi R^3}$ at the supporting point $z_e$
(eq. `(33)`, `main.tex:568`). -/
@[expose] noncomputable def dipoleCouplingK (h lam0 r0 : ℝ) : ℝ :=
  (lam0 * h) / (2 * Real.pi * suppPoleDist r0 h ^ 3)

theorem dipoleCouplingK_def (h lam0 r0 : ℝ) :
    dipoleCouplingK h lam0 r0 = (lam0 * h) / (2 * Real.pi * suppPoleDist r0 h ^ 3) := rfl

theorem dipoleCouplingK_pos {h lam0 : ℝ} (hh : 0 < h) (hlam0 : 0 < lam0) (r0 : ℝ) :
    0 < dipoleCouplingK h lam0 r0 := by
  have hR : 0 < suppPoleDist r0 h := suppPoleDist_pos (by positivity)
  rw [dipoleCouplingK_def]
  positivity

/-- Every point in the $z = 0$ plane avoids both poles $\pm h \vec{e}_z$ when $h \ne 0$. -/
theorem awayFromPoles_of_z_eq_zero {h : ℝ} (hh : h ≠ 0) {x : Fin 3 → ℝ} (hx2 : x 2 = 0) :
    AwayFromPoles h x := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hc := congrFun h1 2
    simp [hx2, e3_apply, hh] at hc
  · have hc := congrFun h2 2
    simp [hx2, e3_apply, hh] at hc

theorem awayFromPoles_rotZ_supp {h : ℝ} (hh : h ≠ 0) (g : Circle) (r0 : ℝ) :
    AwayFromPoles h (rotZ g (r0 • e1)) :=
  awayFromPoles_of_z_eq_zero hh (by simp [e1_apply])

theorem awayFromPoles_suppPoint12 {h : ℝ} (hh : h ≠ 0) (r0 p0 n0 : ℝ) :
    AwayFromPoles h (xCoord (suppPoint12 r0 p0 n0)) := by
  rw [xCoord_suppPoint12]
  exact awayFromPoles_of_z_eq_zero hh (by simp [e1_apply])

theorem regularPos_suppPoint12 {h r0 : ℝ} (hh : h ≠ 0) (hr0 : r0 ≠ 0) (p0 n0 : ℝ) :
    RegularPos h (xCoord (suppPoint12 r0 p0 n0)) := by
  refine ⟨?_, (awayFromPoles_suppPoint12 hh r0 p0 n0).1, (awayFromPoles_suppPoint12 hh r0 p0 n0).2⟩
  rw [xCoord_suppPoint12]
  intro h0
  have hc := congrFun h0 0
  simp [e1_apply, hr0] at hc

theorem rRadius_smul_e1 {r0 : ℝ} (hr0 : 0 ≤ r0) : rRadius (r0 • e1) = r0 := by
  have hdot : (r0 • e1) ⬝ᵥ (r0 • e1) = r0 ^ 2 := by
    simp [dotProduct, e1_apply]; ring
  rw [rRadius_def, hdot, Real.sqrt_sq hr0]

theorem radialUnit_smul_e1 {r0 : ℝ} (hr0 : 0 < r0) : radialUnit (r0 • e1) = e1 := by
  rw [radialUnit_def, rRadius_smul_e1 hr0.le, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]

/-- Equations `(23)` and `(24)` (`main.tex:490-498`): at $z_e$ with $r_0 > 0$,
$r = r_0$, $c' = 0$, $c'' = 0$, $c''' = -1$, and $R_\varepsilon(r_0, 0) = (r_0^2 + h^2)^{1/2}$. -/
theorem invariants_at_suppPoint12 {r0 : ℝ} (hr0 : 0 < r0) (p0 n0 h s : ℝ) :
    rRadius (xCoord (suppPoint12 r0 p0 n0)) = r0 ∧
    invCPrime (xCoord (suppPoint12 r0 p0 n0)) = 0 ∧
    invCDoublePrime (xCoord (suppPoint12 r0 p0 n0)) (nuCoord (suppPoint12 r0 p0 n0)) = 0 ∧
    invCTriplePrime (nuCoord (suppPoint12 r0 p0 n0)) = -1 ∧
    invMap4 (suppPoint12 r0 p0 n0) = ![r0, 0, 0, -1] ∧
    poleDistInv h s r0 0 = suppPoleDist r0 h := by
  have hr : rRadius (r0 • e1) = r0 := rRadius_smul_e1 hr0.le
  have hru : radialUnit (r0 • e1) = e1 := radialUnit_smul_e1 hr0
  have hc1 : invCPrime (r0 • e1) = 0 := by
    rw [invCPrime_def, hru]; simp [dotProduct, e1_apply, e3_apply]
  have hc2 : invCDoublePrime (r0 • e1) (-e3) = 0 := by
    rw [invCDoublePrime_def, hru]; simp [dotProduct, e1_apply, e3_apply]
  have hc3 : invCTriplePrime (-e3) = -1 := by
    rw [invCTriplePrime_def]; simp [dotProduct, e3_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hr
  · simpa using hc1
  · simpa using hc2
  · simpa using hc3
  · ext k; fin_cases k <;> simp [invMap4_def, hr, hc1, hc2, hc3]
  · simp [poleDistInv_def, suppPoleDist_def]

/-- Equation `(25)` (`main.tex:501-505`): at $z_e$, both $(\partial_{c'} U_\varepsilon)|_{z_e}$
and $(\partial_{c''} U_\varepsilon)|_{z_e}$ are independent of $\varepsilon = \pm 1$. -/
theorem partialDeriv_polePotentialInv_at_suppPoint_pm1 {h s r0 : ℝ}
    (hs : s = 1 ∨ s = -1) (hpos : 0 < r0 ^ 2 + h ^ 2) :
    HasDerivAt (fun c1 ↦ polePotentialInv h s r0 c1 0 (-1))
      (3 * h ^ 2 * r0 / suppPoleDist r0 h ^ 5) 0 ∧
    HasDerivAt (fun c2 ↦ polePotentialInv h s r0 0 c2 (-1))
      (r0 / suppPoleDist r0 h ^ 3) 0 := by
  have hp : 0 < r0 ^ 2 - 2 * s * h * r0 * 0 + h ^ 2 := by simpa using hpos
  have hd := partialDeriv_polePotentialInv h s r0 0 0 (-1) hp
  have hR : poleDistInv h s r0 0 = suppPoleDist r0 h := by simp [poleDistInv_def, suppPoleDist_def]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨hd.2.1.congr_deriv ?_, hd.2.2.1.congr_deriv ?_⟩
  · rw [hR]
    calc 3 * (r0 * 0 - s * h * -1) * s * h * r0 / suppPoleDist r0 h ^ 5
        = 3 * (s ^ 2) * h ^ 2 * r0 / suppPoleDist r0 h ^ 5 := by ring
      _ = 3 * h ^ 2 * r0 / suppPoleDist r0 h ^ 5 := by rw [hs2, mul_one]
  · rw [hR]

private lemma partialDeriv_eq_of_hasDerivAt_line {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    {q : Fin m → ℝ} {i : Fin m} {v : ℝ} (hF : DifferentiableAt ℝ F q)
    (hdir : HasDerivAt (fun t : ℝ ↦ F (q + t • Pi.single i 1)) v 0) :
    Dynamics.partialDeriv i F q = v := by
  have hγ : HasDerivAt (fun t : ℝ ↦ q + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) q).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)))
    exact h1.congr_deriv (by simp)
  have hq0 : q + (0 : ℝ) • Pi.single i (1 : ℝ) = q := by simp
  have hF0 : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • Pi.single i 1) := by
    simpa only [hq0] using hF.hasFDerivAt
  have hcomp := hF0.comp_hasDerivAt 0 hγ
  exact hcomp.unique hdir

theorem differentiableAt_potentialInv (h lam0 : ℝ) {q : Fin 4 → ℝ}
    (hp1 : 0 < q 0 ^ 2 - 2 * 1 * h * q 0 * q 1 + h ^ 2)
    (hp2 : 0 < q 0 ^ 2 - 2 * (-1) * h * q 0 * q 1 + h ^ 2) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ potentialInv h lam0 (y 0) (y 1) (y 2) (y 3)) q := by
  have hR1_pos := poleDistInv_pos (h := h) (s := 1) (Or.inl rfl) hp1
  have hR2_pos := poleDistInv_pos (h := h) (s := -1) (Or.inr rfl) hp2
  have hcont1 : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ polePotentialInv h 1 (y 0) (y 1) (y 2) (y 3)) q := by
    have hnum : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0 * y 2 - 1 * h * y 3) q :=
      ((differentiableAt_pi.mp differentiableAt_id 0).mul
        (differentiableAt_pi.mp differentiableAt_id 2)).sub
        ((differentiableAt_const _).mul (differentiableAt_pi.mp differentiableAt_id 3))
    have hrad : DifferentiableAt ℝ
        (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 - 2 * 1 * h * y 0 * y 1 + h ^ 2) q :=
      (((differentiableAt_pi.mp differentiableAt_id 0).pow 2).sub
        (((differentiableAt_const _).mul
          (differentiableAt_pi.mp differentiableAt_id 0)).mul
          (differentiableAt_pi.mp differentiableAt_id 1))).add (differentiableAt_const _)
    have hR : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ poleDistInv h 1 (y 0) (y 1)) q :=
      (Real.hasDerivAt_sqrt hp1.ne').differentiableAt.comp q hrad
    exact (hnum.fun_mul ((hR.pow 3).fun_inv (pow_ne_zero 3 hR1_pos.ne'))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [polePotentialInv_def, div_eq_mul_inv])
  have hcont2 : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ polePotentialInv h (-1) (y 0) (y 1) (y 2) (y 3)) q := by
    have hnum : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 0 * y 2 - (-1) * h * y 3) q :=
      ((differentiableAt_pi.mp differentiableAt_id 0).mul
        (differentiableAt_pi.mp differentiableAt_id 2)).sub
        ((differentiableAt_const _).mul (differentiableAt_pi.mp differentiableAt_id 3))
    have hrad : DifferentiableAt ℝ
        (fun y : Fin 4 → ℝ ↦ y 0 ^ 2 - 2 * (-1) * h * y 0 * y 1 + h ^ 2) q :=
      (((differentiableAt_pi.mp differentiableAt_id 0).pow 2).sub
        (((differentiableAt_const _).mul
          (differentiableAt_pi.mp differentiableAt_id 0)).mul
          (differentiableAt_pi.mp differentiableAt_id 1))).add (differentiableAt_const _)
    have hR : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ poleDistInv h (-1) (y 0) (y 1)) q :=
      (Real.hasDerivAt_sqrt hp2.ne').differentiableAt.comp q hrad
    exact (hnum.fun_mul ((hR.pow 3).fun_inv (pow_ne_zero 3 hR2_pos.ne'))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [polePotentialInv_def, div_eq_mul_inv])
  exact (hcont1.sub hcont2).const_mul _

/-- Equations `(22)`, `(32b)`, and `(33)`: all four partial derivatives of the total two-pole
potential $U(r, c', c'', c''')$ evaluated along the planar aligned locus `![r, 0, 0, c3]`. -/
theorem partialDeriv_potentialInv_planar (h lam0 r c3 : ℝ) (hpos : 0 < r ^ 2 + h ^ 2) :
    let U4 : (Fin 4 → ℝ) → ℝ := fun q ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)
    Dynamics.partialDeriv 0 U4 ![r, 0, 0, c3] =
      -(3 * dipoleCouplingK h lam0 r * r * c3) / suppPoleDist r h ^ 2 ∧
    Dynamics.partialDeriv 1 U4 ![r, 0, 0, c3] = 0 ∧
    Dynamics.partialDeriv 2 U4 ![r, 0, 0, c3] = 0 ∧
    Dynamics.partialDeriv 3 U4 ![r, 0, 0, c3] = dipoleCouplingK h lam0 r := by
  intro U4
  have hp1 : 0 < r ^ 2 - 2 * 1 * h * r * 0 + h ^ 2 := by simpa using hpos
  have hp2 : 0 < r ^ 2 - 2 * (-1) * h * r * 0 + h ^ 2 := by simpa using hpos
  have hdiff : DifferentiableAt ℝ U4 ![r, 0, 0, c3] :=
    differentiableAt_potentialInv h lam0 hp1 hp2
  have hd1 := partialDeriv_polePotentialInv h 1 r 0 0 c3 hp1
  have hd2 := partialDeriv_polePotentialInv h (-1) r 0 0 c3 hp2
  have hR1 : poleDistInv h 1 r 0 = suppPoleDist r h := by simp [poleDistInv_def, suppPoleDist_def]
  have hR2 : poleDistInv h (-1) r 0 = suppPoleDist r h := by
    simp [poleDistInv_def, suppPoleDist_def]
  have hR_ne : suppPoleDist r h ≠ 0 := (suppPoleDist_pos hpos).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hshift : ∀ (f : ℝ → ℝ) (a v : ℝ), HasDerivAt f v a →
      HasDerivAt (fun t : ℝ ↦ f (a + t)) v 0 := fun f a v hf ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ a + t) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) a).fun_add (hasDerivAt_id (0 : ℝ))).congr_deriv (zero_add 1)
    have hf0 : HasDerivAt f v (a + 0) := by simpa using hf
    exact (hf0.comp 0 ha).congr_deriv (mul_one v)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply partialDeriv_eq_of_hasDerivAt_line hdiff
    have hline : (fun t : ℝ ↦ U4 (![r, 0, 0, c3] + t • Pi.single 0 1)) =
        fun t ↦ -(lam0 / (4 * Real.pi)) *
          (polePotentialInv h 1 (r + t) 0 0 c3 - polePotentialInv h (-1) (r + t) 0 0 c3) := by
      ext t
      have hq : (![r, 0, 0, c3] + t • Pi.single 0 (1 : ℝ)) = ![r + t, 0, 0, c3] := by
        ext k; fin_cases k <;> simp
      rw [hq]; rfl
    rw [hline]
    refine (((hshift _ r _ hd1.1).sub (hshift _ r _ hd2.1)).const_mul
      (-(lam0 / (4 * Real.pi)))).congr_deriv ?_
    rw [hR1, hR2, dipoleCouplingK_def]
    field_simp [hR_ne, hpi_ne]
    ring
  · apply partialDeriv_eq_of_hasDerivAt_line hdiff
    have hline : (fun t : ℝ ↦ U4 (![r, 0, 0, c3] + t • Pi.single 1 1)) =
        fun t ↦ -(lam0 / (4 * Real.pi)) *
          (polePotentialInv h 1 r t 0 c3 - polePotentialInv h (-1) r t 0 c3) := by
      ext t
      have hq : (![r, 0, 0, c3] + t • Pi.single 1 (1 : ℝ)) = ![r, t, 0, c3] := by
        ext k; fin_cases k <;> simp
      rw [hq]; rfl
    rw [hline]
    refine ((hd1.2.1.sub hd2.2.1).const_mul (-(lam0 / (4 * Real.pi)))).congr_deriv ?_
    rw [hR1, hR2]
    ring
  · apply partialDeriv_eq_of_hasDerivAt_line hdiff
    have hline : (fun t : ℝ ↦ U4 (![r, 0, 0, c3] + t • Pi.single 2 1)) =
        fun t ↦ -(lam0 / (4 * Real.pi)) *
          (polePotentialInv h 1 r 0 t c3 - polePotentialInv h (-1) r 0 t c3) := by
      ext t
      have hq : (![r, 0, 0, c3] + t • Pi.single 2 (1 : ℝ)) = ![r, 0, t, c3] := by
        ext k; fin_cases k <;> simp
      rw [hq]; rfl
    rw [hline]
    refine ((hd1.2.2.1.sub hd2.2.2.1).const_mul (-(lam0 / (4 * Real.pi)))).congr_deriv ?_
    rw [hR1, hR2]
    ring
  · apply partialDeriv_eq_of_hasDerivAt_line hdiff
    have hline : (fun t : ℝ ↦ U4 (![r, 0, 0, c3] + t • Pi.single 3 1)) =
        fun t ↦ -(lam0 / (4 * Real.pi)) *
          (polePotentialInv h 1 r 0 0 (c3 + t) - polePotentialInv h (-1) r 0 0 (c3 + t)) := by
      ext t
      have hq : (![r, 0, 0, c3] + t • Pi.single 3 (1 : ℝ)) = ![r, 0, 0, c3 + t] := by
        ext k; fin_cases k <;> simp
      rw [hq]; rfl
    rw [hline]
    refine (((hshift _ c3 _ hd1.2.2.2).sub (hshift _ c3 _ hd2.2.2.2)).const_mul
      (-(lam0 / (4 * Real.pi)))).congr_deriv ?_
    rw [hR1, hR2, dipoleCouplingK_def]
    field_simp [hR_ne, hpi_ne]
    ring

/-- Equations `(22)`, `(32b)`, and `(33)` specialized at the supporting point $z_e$ (`(21)`):
$(\partial_r U)|_{z_e} = \frac{3 K r_0}{R^2}$, $(\partial_{c'} U)|_{z_e} = 0$,
$(\partial_{c''} U)|_{z_e} = 0$, and $(\partial_{c'''} U)|_{z_e} = K$. -/
theorem partialDeriv_potentialInv_at_suppPoint {r0 : ℝ} (hr0 : 0 < r0) (p0 n0 h lam0 : ℝ) :
    let U4 : (Fin 4 → ℝ) → ℝ := fun q ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)
    let q0 := invMap4 (suppPoint12 r0 p0 n0)
    Dynamics.partialDeriv 0 U4 q0 =
      3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2 ∧
    Dynamics.partialDeriv 1 U4 q0 = 0 ∧
    Dynamics.partialDeriv 2 U4 q0 = 0 ∧
    Dynamics.partialDeriv 3 U4 q0 = dipoleCouplingK h lam0 r0 := by
  intro U4 q0
  have hinv := (invariants_at_suppPoint12 hr0 p0 n0 h 1).2.2.2.2.1
  have hpos : 0 < r0 ^ 2 + h ^ 2 := by positivity
  have hp := partialDeriv_potentialInv_planar h lam0 r0 (-1) hpos
  dsimp only [U4, q0]
  rw [hinv]
  refine ⟨?_, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  rw [hp.1]
  ring

/-! ### Subsection 4.1: Relative equilibrium `(18)-(20)` and $\partial_{c'''} U$ (`main.tex:443`) -/

/-- **Source Discrepancy Counterexample (`main.tex:443`, `arXiv:1205.4203v1`)**:
In Subsection 4.1, `main.tex:443` writes $\partial_{c'} U = \partial_{c''} U = \partial_{c'''} U
= 0$ along the planar trajectory $z = 0$ with $\vec{\nu} \parallel \vec{e}_z$ and
$\vec{n} \parallel \vec{e}_z$. Under all standing physical assumptions ($h > 0$, $r_0 > 0$,
$\lambda_0 \ne 0$), $\partial_{c'''} U|_{z_e} = K = \frac{\lambda_0 h}{2\pi R^3} \ne 0$
(matching eq. `(33)` at `main.tex:568`). -/
theorem erratum_partialDeriv_cTriplePrime_ne_zero
    {h lam0 r0 : ℝ} (hh : 0 < h) (hlam0 : lam0 ≠ 0) (hr0 : 0 < r0) (p0 n0 : ℝ) :
    Dynamics.partialDeriv 3
      (fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3))
      (invMap4 (suppPoint12 r0 p0 n0)) ≠ 0 := by
  rw [(partialDeriv_potentialInv_at_suppPoint hr0 p0 n0 h lam0).2.2.2, dipoleCouplingK_def]
  have hR : 0 < suppPoleDist r0 h := suppPoleDist_pos (by positivity)
  exact div_ne_zero (mul_ne_zero hlam0 hh.ne')
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (pow_ne_zero 3 hR.ne'))

/-- Joint non-vacuity witness for `erratum_partialDeriv_cTriplePrime_ne_zero` under positive
physical parameters ($M = 1, \alpha = 1, h = 1, \lambda_0 = 1, r_0 = 1$). -/
theorem exists_erratum_partialDeriv_cTriplePrime_witness :
    ∃ (M α h lam0 r0 p0 n0 : ℝ),
      0 < M ∧ 0 < α ∧ 0 < h ∧ 0 < lam0 ∧ 0 < r0 ∧
      xCoord (suppPoint12 r0 p0 n0) 2 = 0 ∧
      nuCoord (suppPoint12 r0 p0 n0) = -e3 ∧
      nCoord (suppPoint12 r0 p0 n0) = n0 • e3 ∧
      Dynamics.partialDeriv 3
        (fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3))
        (invMap4 (suppPoint12 r0 p0 n0)) ≠ 0 := by
  refine ⟨1, 1, 1, 1, 1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
    ?_, ?_, ?_, erratum_partialDeriv_cTriplePrime_ne_zero zero_lt_one one_ne_zero zero_lt_one 1 1⟩
  · simp [suppPoint12]
  · simp
  · simp

/-- **Sharp Repair for Subsection 4.1 (`main.tex:441-449`)**: along any planar state ($x_3 = 0$,
$x \ne 0$) with aligned axis $\vec{\nu} = \sigma \vec{e}_z$ and spin $\vec{n} = n_0 \vec{e}_z$,
one has $\partial_{c'} U = \partial_{c''} U = 0$, and although $\partial_{c'''} U = K$, the 3rd and
4th equations of `(7)` vanish identically ($\dot{\vec{\nu}} = 0$ and $\dot{\vec{n}} = 0$ since
$\vec{\nu} \times \vec{e}_z = 0$), while the 2nd equation reduces to a central radial force. -/
theorem planarAligned_orbitronVec12
    {M h : ℝ} (hM : M ≠ 0) (hh : h ≠ 0) (α lam0 σ n0 : ℝ)
    {x : Fin 3 → ℝ} (p : Fin 3 → ℝ) (hx : x ≠ 0) (hx2 : x 2 = 0) :
    let u := mkCoord12 x p (σ • e3) (n0 • e3)
    let r := rRadius x
    xCoord (orbitronVec12 M α h lam0 u) = M⁻¹ • p ∧
    pCoord (orbitronVec12 M α h lam0 u) =
      ((3 * dipoleCouplingK h lam0 r * σ) / suppPoleDist r h ^ 2) • x ∧
    nuCoord (orbitronVec12 M α h lam0 u) = 0 ∧
    nCoord (orbitronVec12 M α h lam0 u) = 0 := by
  intro u r
  have hu_reg : AwayFromPoles h (xCoord u) := by
    simpa [u] using awayFromPoles_of_z_eq_zero hh hx2
  have hx_u : xCoord u ≠ 0 := by simpa [u] using hx
  have hr_pos : 0 < r := rRadius_pos_iff.mpr hx
  have hpos : 0 < r ^ 2 + h ^ 2 := by positivity
  have hblocks := orbitronVec12_blocks hM α h lam0 hu_reg
  have hpot : (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) =ᶠ[nhds u]
      ((fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)) ∘ invMap4) := by
    have hopen : IsOpen {y : Fin 12 → ℝ | xCoord y ≠ 0} := isOpen_ne.preimage xCoord.continuous
    exact Filter.eventually_of_mem (hopen.mem_nhds hx_u) fun y hy ↦
      potentialCart_eq_potentialInv h lam0 hy
  have hinv_u : invMap4 u = ![r, 0, 0, σ] := by
    have hc1 : invCPrime x = 0 := by rw [invCPrime_eq_div, hx2, zero_div]
    have hc2 : invCDoublePrime x (σ • e3) = 0 := by
      simp [invCDoublePrime_def, radialUnit_def, dotProduct, hx2]
    have hc3 : invCTriplePrime (σ • e3) = σ := by
      rw [invCTriplePrime_def]; simp [dotProduct, e3_apply]
    ext k; fin_cases k <;> simp [invMap4_def, u, r, hc1, hc2, hc3]
  let U4 : (Fin 4 → ℝ) → ℝ := fun q ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)
  have hU4_diff : DifferentiableAt ℝ U4 (invMap4 u) := by
    rw [hinv_u]
    exact differentiableAt_potentialInv h lam0 (by simpa using hpos) (by simpa using hpos)
  have hchain := partialDeriv_axisymmetricPotential_blocks U4 hx_u hU4_diff
  have hpU4 := partialDeriv_potentialInv_planar h lam0 r σ hpos
  have hx_pd : (fun i : Fin 3 ↦ Dynamics.partialDeriv (xIdx i)
      (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) =
      (-(3 * dipoleCouplingK h lam0 r * r * σ) / suppPoleDist r h ^ 2) • radialUnit x := by
    have heq : (fun i : Fin 3 ↦ Dynamics.partialDeriv (xIdx i)
        (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) =
        (fun i : Fin 3 ↦ Dynamics.partialDeriv (xIdx i) (U4 ∘ invMap4) u) := by
      ext i; simp only [Dynamics.partialDeriv_apply, hpot.fderiv_eq]; rfl
    rw [heq, hchain.1, hinv_u, hpU4.1, hpU4.2.1, hpU4.2.2.1]
    simp [u]
  have hnu_pd : (fun i : Fin 3 ↦ Dynamics.partialDeriv (nuIdx i)
      (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) =
      dipoleCouplingK h lam0 r • e3 := by
    have heq : (fun i : Fin 3 ↦ Dynamics.partialDeriv (nuIdx i)
        (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) u) =
        (fun i : Fin 3 ↦ Dynamics.partialDeriv (nuIdx i) (U4 ∘ invMap4) u) := by
      ext i; simp only [Dynamics.partialDeriv_apply, hpot.fderiv_eq]; rfl
    rw [heq, hchain.2.2.1, hinv_u, hpU4.2.2.1, hpU4.2.2.2]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [u] using hblocks.1
  · rw [hblocks.2.1, hx_pd, radialUnit_def]
    ext i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, r]
    have hr_ne : rRadius x ≠ 0 := hr_pos.ne'
    field_simp [hr_ne]
  · rw [hblocks.2.2.1]
    ext i; fin_cases i <;> simp [u]
  · rw [hblocks.2.2.2, hnu_pd]
    ext i; fin_cases i <;> simp [u]

/-- Spatial circular trajectory $\vec{r}(t) = \mathrm{rotZ}(\exp(i \omega t))(r_0 \vec{e}_1)$ in
the $z = 0$ plane (Subsection 4.1, `main.tex:450-455`). -/
@[expose] noncomputable def circularOrbitPos (ω r0 : ℝ) (t : ℝ) : Fin 3 → ℝ :=
  rotZ (Circle.exp (ω * t)) (r0 • e1)

theorem circularOrbitPos_def (ω r0 t : ℝ) :
    circularOrbitPos ω r0 t = rotZ (Circle.exp (ω * t)) (r0 • e1) := rfl

theorem hasDerivAt_circularOrbitPos (ω r0 t : ℝ) :
    HasDerivAt (circularOrbitPos ω r0) (ω • (e3 ⨯₃ circularOrbitPos ω r0 t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  exact (hasDerivAt_rotZ_exp (r0 • e1) (ω * t)).scomp t hlin

/-- Equations `(19)` and `(20)` (`main.tex:448-454`): when $(\partial_r U|_{z_e}) / r_0 =
\omega^2 M$, the circular trajectory `circularOrbitPos ω r0` satisfies the second-order central
force equation $M \ddot{\vec{r}}(t) + (\partial_r U|_{z_e} / r_0) \vec{r}(t) = 0$. -/
theorem secondDeriv_circularOrbitPos_eq_zero
    {M r0 ω dUr : ℝ} (h20 : dUr / r0 = ω ^ 2 * M) (t : ℝ) :
    HasDerivAt (fun s ↦ deriv (circularOrbitPos ω r0) s)
      (-(ω ^ 2) • circularOrbitPos ω r0 t) t ∧
    M • deriv (fun s ↦ deriv (circularOrbitPos ω r0) s) t +
      (dUr / r0) • circularOrbitPos ω r0 t = 0 := by
  have hd1 : (fun s ↦ deriv (circularOrbitPos ω r0) s) =
      fun s ↦ ω • (e3 ⨯₃ circularOrbitPos ω r0 s) :=
    funext fun s ↦ (hasDerivAt_circularOrbitPos ω r0 s).deriv
  have hlin : ∀ v : Fin 3 → ℝ, ω • (e3 ⨯₃ v) = ![-ω * v 1, ω * v 0, 0] := fun v ↦ by
    ext i; fin_cases i <;> simp [cross_apply, e3_apply]
  have hd_inner := hasDerivAt_pi.mp (hasDerivAt_circularOrbitPos ω r0 t)
  have hd2 : HasDerivAt (fun s ↦ ω • (e3 ⨯₃ circularOrbitPos ω r0 s))
      (-(ω ^ 2) • circularOrbitPos ω r0 t) t := by
    rw [hasDerivAt_pi]
    intro i
    have hfun : (fun s ↦ (ω • (e3 ⨯₃ circularOrbitPos ω r0 s)) i) =
        fun s ↦ (![-ω * circularOrbitPos ω r0 s 1, ω * circularOrbitPos ω r0 s 0, 0] :
          Fin 3 → ℝ) i := funext fun s ↦ congrFun (hlin _) i
    rw [hfun]
    fin_cases i
    · refine ((hd_inner 1).const_mul (-ω)).congr_deriv ?_
      simp [cross_apply, e3_apply]; ring
    · refine ((hd_inner 0).const_mul ω).congr_deriv ?_
      simp [cross_apply, e3_apply]; ring
    · have hz2 : circularOrbitPos ω r0 t 2 = 0 := by simp [circularOrbitPos, e1_apply]
      simpa [hz2] using hasDerivAt_const t (0 : ℝ)
  rw [hd1]
  refine ⟨hd2, ?_⟩
  rw [hd2.deriv, h20]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- One-parameter $SO(2)$ relative equilibrium trajectory through $z_e$ on `PhaseSpace`:
$z(t) = \mathrm{rotZPhase}(\exp(i \omega t))\,z_e$ (Subsection 4.1, `(18)-(21)`). -/
@[expose] noncomputable def relEqOrbit (ω r0 p0 n0 : ℝ) (t : ℝ) : PhaseSpace :=
  rotZPhase (Circle.exp (ω * t)) (suppPoint r0 p0 n0)

theorem relEqOrbit_def (ω r0 p0 n0 t : ℝ) :
    relEqOrbit ω r0 p0 n0 t = rotZPhase (Circle.exp (ω * t)) (suppPoint r0 p0 n0) := rfl

/-- Equation `(18)` (`main.tex:430-436`): `relEqOrbit` satisfies the symmetry-generator evolution
$\dot{z}(t) = \omega\,\xi_{e_z}(z(t))$ identically in all four 3D blocks $(x, p, \nu, n)$. -/
theorem hasDerivAt_relEqOrbit_infGenEz (ω r0 p0 n0 t : ℝ) :
    HasDerivAt (relEqOrbit ω r0 p0 n0) (ω • infGenEz (relEqOrbit ω r0 p0 n0 t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  exact (hasDerivAt_rotZPhase_exp (suppPoint r0 p0 n0) (ω * t)).scomp t hlin

/-- Necessary and sufficient condition for `relEqOrbit` to be an exact solution of the Orbitron
Hamiltonian system `(7)` (`orbitronVec`): the kinematics $p_0 = M \omega r_0$ and centrifugal
balance $\omega p_0 = \frac{3 K r_0}{R^2}$ (`(20)`, `(32a)-(32b)`). -/
theorem hasDerivAt_relEqOrbit_orbitronVec_iff
    {M h r0 : ℝ} (hM : 0 < M) (hh : 0 < h) (hr0 : 0 < r0) (α lam0 ω p0 n0 : ℝ) :
    (∀ t : ℝ, HasDerivAt (relEqOrbit ω r0 p0 n0)
      (orbitronVec M α h lam0 (relEqOrbit ω r0 p0 n0 t)) t) ↔
    (p0 = M * ω * r0 ∧
      ω * p0 = 3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2) := by
  have hvec_eq : ∀ t : ℝ,
      orbitronVec M α h lam0 (relEqOrbit ω r0 p0 n0 t) =
        mkPhaseSpace
          (M⁻¹ • rotZ (Circle.exp (ω * t)) (p0 • e2))
          (-(3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2) •
            rotZ (Circle.exp (ω * t)) (r0 • e1))
          0 0 := fun t ↦ by
    let g := Circle.exp (ω * t)
    let x := rotZ g (r0 • e1)
    let p := rotZ g (p0 • e2)
    have hx2 : x 2 = 0 := by simp [x, e1_apply]
    have hr : rRadius x = r0 := by rw [rRadius_rotZ, rRadius_smul_e1 hr0.le]
    have hx_ne : x ≠ 0 := rRadius_ne_zero_iff.mp (hr ▸ hr0.ne')
    have hnu_rot : rotZ g (-e3) = (-1 : ℝ) • e3 := by
      ext i; fin_cases i <;> simp [e3_apply]
    have hn_rot : rotZ g (n0 • e3) = n0 • e3 := by rw [rotZ_smul, rotZ_e3]
    have hu_eq : EuclideanSpace.equiv (Fin 12) ℝ (relEqOrbit ω r0 p0 n0 t) =
        mkCoord12 x p ((-1 : ℝ) • e3) (n0 • e3) := by
      ext k
      rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · change xVec (rotZPhase g (suppPoint r0 p0 n0)) i = _
        rw [xVec_rotZPhase, xVec_suppPoint, mkCoord12_apply_x]
      · change pVec (rotZPhase g (suppPoint r0 p0 n0)) i = _
        rw [pVec_rotZPhase, pVec_suppPoint, mkCoord12_apply_p]
      · change nuVec (rotZPhase g (suppPoint r0 p0 n0)) i = _
        rw [nuVec_rotZPhase, nuVec_suppPoint, hnu_rot, mkCoord12_apply_nu]
      · change nVec (rotZPhase g (suppPoint r0 p0 n0)) i = _
        rw [nVec_rotZPhase, nVec_suppPoint, hn_rot, mkCoord12_apply_n]
    have hplan := planarAligned_orbitronVec12 hM.ne' hh.ne' α lam0 (-1) n0 p hx_ne hx2
    rw [orbitronVec_def, hu_eq, mkPhaseSpace_def]
    apply (EuclideanSpace.equiv (Fin 12) ℝ).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [← mkCoord12_eta (orbitronVec12 M α h lam0 (mkCoord12 x p ((-1 : ℝ) • e3) (n0 • e3))),
      hplan.1, hplan.2.1, hplan.2.2.1, hplan.2.2.2, hr]
    ext k
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [p, g]
    · simp only [mkCoord12_apply_p, Pi.smul_apply, smul_eq_mul, x, g]
      ring
    · simp
    · simp
  have hgen_eq : ∀ t : ℝ,
      ω • infGenEz (relEqOrbit ω r0 p0 n0 t) =
        mkPhaseSpace
          ((ω * r0) • rotZ (Circle.exp (ω * t)) e2)
          (-(ω * p0) • rotZ (Circle.exp (ω * t)) e1)
          0 0 := fun t ↦ by
    let g := Circle.exp (ω * t)
    have hx : e3 ⨯₃ rotZ g (r0 • e1) = r0 • rotZ g e2 := by
      have hc : e3 ⨯₃ (r0 • e1) = r0 • e2 := by
        ext i; fin_cases i <;> simp [cross_apply, e1_apply, e2_apply, e3_apply]
      rw [← rotZ_e3 g, ← rotZ_crossProduct, hc, rotZ_smul]
    have hp : e3 ⨯₃ rotZ g (p0 • e2) = (-p0) • rotZ g e1 := by
      rw [← rotZ_e3 g, ← rotZ_crossProduct]
      ext i; fin_cases i <;> simp [cross_apply, e1_apply, e2_apply, e3_apply] <;> ring
    have hnu : e3 ⨯₃ rotZ g (-e3) = 0 := by
      ext i; fin_cases i <;> simp [cross_apply, e3_apply]
    have hn : e3 ⨯₃ rotZ g (n0 • e3) = 0 := by
      ext i; fin_cases i <;> simp [cross_apply, e3_apply]
    apply phaseSpace_ext
    · simp [relEqOrbit_def, infGenEz_def, g, hx, smul_smul]
    · ext i
      simp only [map_smul, relEqOrbit_def, infGenEz_def, pVec_mkPhaseSpace, pVec_rotZPhase,
        pVec_suppPoint, hp, Pi.smul_apply, smul_eq_mul, g]
      ring
    · simp [relEqOrbit_def, infGenEz_def, g, hnu]
    · simp [relEqOrbit_def, infGenEz_def, g, hn]
  constructor
  · intro hsol
    have h0 := (hasDerivAt_relEqOrbit_infGenEz ω r0 p0 n0 0).unique (hsol 0)
    rw [hgen_eq 0, hvec_eq 0, mul_zero, Circle.exp_zero, rotZ_one, rotZ_one, rotZ_one,
      rotZ_one] at h0
    have hx0 := congrFun (congrArg xVec h0) 1
    have hp0_eq := congrFun (congrArg pVec h0) 0
    simp only [xVec_mkPhaseSpace, pVec_mkPhaseSpace, Pi.smul_apply,
      smul_eq_mul, e1_apply, e2_apply, Fin.isValue, ↓reduceIte, mul_one] at hx0 hp0_eq
    have hM_ne : M ≠ 0 := hM.ne'
    refine ⟨?_, ?_⟩
    · field_simp [hM_ne] at hx0; linarith
    · calc ω * p0
          = (3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2) * r0 := by linarith
        _ = 3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2 := by ring
  · rintro ⟨hp0_eq, hcent⟩ t
    refine (hasDerivAt_relEqOrbit_infGenEz ω r0 p0 n0 t).congr_deriv ?_
    rw [hgen_eq t, hvec_eq t]
    apply phaseSpace_ext
    · ext i
      simp only [xVec_mkPhaseSpace, rotZ_smul, Pi.smul_apply, smul_eq_mul, hp0_eq]
      field_simp [hM.ne']
    · ext i
      simp only [pVec_mkPhaseSpace, rotZ_smul, Pi.smul_apply, smul_eq_mul]
      rw [hcent]; ring
    · simp
    · simp

/-! ### Subsection 4.3: Differentials `(27)-(31)`, Erratum 2, and Lagrange multipliers -/

/-- Scaled first Casimir $C_1^{\mathrm{scaled}} = \frac{\lambda_1}{2}\vec{\nu}^2$ as written in
equation `(26)` (`main.tex:518`). -/
@[expose] noncomputable def scaledCasimirOne (lam1 : ℝ) (u : Fin 12 → ℝ) : ℝ :=
  lam1 * casimirOne u

theorem scaledCasimirOne_def (lam1 : ℝ) (u : Fin 12 → ℝ) :
    scaledCasimirOne lam1 u = lam1 * casimirOne u := rfl

/-- Scaled second Casimir $C_2^{\mathrm{scaled}} = \lambda_2(\vec{\nu} \cdot \vec{n})$ as written
in equation `(26)` (`main.tex:519`). -/
@[expose] def scaledCasimirTwo (lam2 : ℝ) (u : Fin 12 → ℝ) : ℝ :=
  lam2 * casimirTwo u

theorem scaledCasimirTwo_def (lam2 : ℝ) (u : Fin 12 → ℝ) :
    scaledCasimirTwo lam2 u = lam2 * casimirTwo u := rfl

/-- Equation `(27)` (`main.tex:526-530`): differentials of $j_3$, $C_1^{\mathrm{scaled}}$, and
$C_2^{\mathrm{scaled}}$ evaluated at the supporting point $z_e$. -/
theorem fderiv_integrals_at_suppPoint12 (r0 p0 n0 lam1 lam2 : ℝ) (δz : Fin 12 → ℝ) :
    fderiv ℝ angularMomZ (suppPoint12 r0 p0 n0) δz =
      p0 * xCoord δz 0 + r0 * pCoord δz 1 + nCoord δz 2 ∧
    fderiv ℝ casimirOne (suppPoint12 r0 p0 n0) δz = -nuCoord δz 2 ∧
    fderiv ℝ casimirTwo (suppPoint12 r0 p0 n0) δz = n0 * nuCoord δz 2 - nCoord δz 2 ∧
    fderiv ℝ (scaledCasimirOne lam1) (suppPoint12 r0 p0 n0) δz = -lam1 * nuCoord δz 2 ∧
    fderiv ℝ (scaledCasimirTwo lam2) (suppPoint12 r0 p0 n0) δz =
      lam2 * (n0 * nuCoord δz 2 - nCoord δz 2) := by
  let ze := suppPoint12 r0 p0 n0
  have hC1 : fderiv ℝ casimirOne ze δz = -nuCoord δz 2 := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad, grad_casimirOne]
    simp [ze, dotProduct, sum_fin12_blocks, e3_apply]
  have hC2 : fderiv ℝ casimirTwo ze δz = n0 * nuCoord δz 2 - nCoord δz 2 := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad, grad_casimirTwo]
    simp [ze, dotProduct, sum_fin12_blocks, e3_apply]
    ring
  have hj3 : fderiv ℝ angularMomZ ze δz = p0 * xCoord δz 0 + r0 * pCoord δz 1 + nCoord δz 2 := by
    have hx0 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ xCoord y 0)
        ((ContinuousLinearMap.proj 0).comp xCoord) ze :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp xCoord).hasFDerivAt
    have hx1 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ xCoord y 1)
        ((ContinuousLinearMap.proj 1).comp xCoord) ze :=
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp xCoord).hasFDerivAt
    have hp0 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ pCoord y 0)
        ((ContinuousLinearMap.proj 0).comp pCoord) ze :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp pCoord).hasFDerivAt
    have hp1 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ pCoord y 1)
        ((ContinuousLinearMap.proj 1).comp pCoord) ze :=
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp pCoord).hasFDerivAt
    have hn2 : HasFDerivAt (fun y : Fin 12 → ℝ ↦ nCoord y 2)
        ((ContinuousLinearMap.proj 2).comp nCoord) ze :=
      ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp nCoord).hasFDerivAt
    have hfd := ((hx0.fun_mul hp1).fun_sub (hx1.fun_mul hp0)).fun_add hn2
    have hfun : angularMomZ =
        fun y ↦ xCoord y 0 * pCoord y 1 - xCoord y 1 * pCoord y 0 + nCoord y 2 :=
      funext angularMomZ_def
    rw [hfun, hfd.fderiv]
    simp [ze, suppPoint12]; ring
  refine ⟨hj3, hC1, hC2, ?_, ?_⟩
  · have hd := (contDiff_casimirOne 1).differentiable one_ne_zero ze
    rw [show scaledCasimirOne lam1 = fun y ↦ lam1 * casimirOne y from rfl,
      fderiv_const_mul hd, smul_apply, hC1, smul_eq_mul]
    ring
  · have hd := (contDiff_casimirTwo 1).differentiable one_ne_zero ze
    rw [show scaledCasimirTwo lam2 = fun y ↦ lam2 * casimirTwo y from rfl,
      fderiv_const_mul hd, smul_apply, hC2, smul_eq_mul]

/-- Literal unnormalized composition of `(26)` into `(28)` (`main.tex:518-535`), which duplicates
the factors $\lambda_1, \lambda_2$ into $\lambda_1^2, \lambda_2^2$. -/
@[expose] noncomputable def literalEffHamiltonian
    (M α h lam0 ω lam1 lam2 : ℝ) (u : Fin 12 → ℝ) : ℝ :=
  orbitronHamiltonian M α h lam0 u - ω * angularMomZ u +
    lam1 * scaledCasimirOne lam1 u + lam2 * scaledCasimirTwo lam2 u

/-- **Source Discrepancy Counterexample (`main.tex:518-535`, `arXiv:1205.4203v1`)**:
Substituting `(26)` ($C_1 = \frac{\lambda_1}{2}\vec{\nu}^2$,
$C_2 = \lambda_2(\vec{\nu}\cdot\vec{n})$) literally into `(28)`
($\tilde{H} = T + U - \omega j_3 + \lambda_1 C_1 + \lambda_2 C_2$) produces squared multipliers
$\lambda_1^2, \lambda_2^2$, so at the paper's Lagrange multipliers `(32)`
($\lambda_2 = \alpha n_0 - \omega$), $d\tilde{H}_{\mathrm{lit}}|_{z_e} \ne 0$ whenever
$\alpha n_0 - \omega \notin \{0, 1\}$. -/
theorem erratum_literalEffHamiltonian_fderiv_ne_zero
    {M h : ℝ} (hM : M ≠ 0) (hh : h ≠ 0) (α lam0 ω r0 p0 n0 : ℝ)
    (hlam2_0 : α * n0 - ω ≠ 0) (hlam2_1 : α * n0 - ω ≠ 1) :
    let lam2 := α * n0 - ω
    let lam1 := dipoleCouplingK h lam0 r0 + n0 * lam2
    fderiv ℝ (literalEffHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) ≠ 0 := by
  intro lam2 lam1 hzero
  let ze := suppPoint12 r0 p0 n0
  let v := mkCoord12 0 0 0 e3
  have hv0 : fderiv ℝ (literalEffHamiltonian M α h lam0 ω lam1 lam2) ze v = 0 := by
    rw [hzero]; rfl
  have hu_reg : AwayFromPoles h (xCoord ze) := awayFromPoles_suppPoint12 hh r0 p0 n0
  have hH := (contDiffAt_orbitronHamiltonian M α h lam0 hu_reg 1).differentiableAt one_ne_zero
  have hj3 := (contDiff_angularMomZ 1).differentiable one_ne_zero ze
  have hC1 := (contDiff_casimirOne 1).differentiable one_ne_zero ze
  have hC2 := (contDiff_casimirTwo 1).differentiable one_ne_zero ze
  have hfn : literalEffHamiltonian M α h lam0 ω lam1 lam2 =
      fun y ↦ (orbitronHamiltonian M α h lam0 y - ω * angularMomZ y) +
        ((lam1 * lam1) * casimirOne y + (lam2 * lam2) * casimirTwo y) := by
    ext y; simp [literalEffHamiltonian, scaledCasimirOne_def, scaledCasimirTwo_def]; ring
  have hdiff1 := hH.fun_sub (hj3.const_mul ω)
  have hdiff2 := (hC1.const_mul (lam1 * lam1)).fun_add (hC2.const_mul (lam2 * lam2))
  rw [hfn, fderiv_fun_add hdiff1 hdiff2, fderiv_fun_sub hH (hj3.const_mul ω),
    fderiv_const_mul hj3, fderiv_fun_add (hC1.const_mul _) (hC2.const_mul _),
    fderiv_const_mul hC1, fderiv_const_mul hC2] at hv0
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at hv0
  have hHv : fderiv ℝ (orbitronHamiltonian M α h lam0) ze v = α * n0 := by
    have hT := (contDiff_kineticEnergy M α 1).differentiable one_ne_zero ze
    have hU := (contDiffAt_potentialCart h lam0 hu_reg 1).differentiableAt one_ne_zero
    rw [show orbitronHamiltonian M α h lam0 =
      fun y ↦ kineticEnergy M α y + potentialCart h lam0 (xCoord y) (nuCoord y) from rfl,
      fderiv_fun_add hT hU, add_apply,
      Dynamics.fderiv_apply_eq_dotProduct_grad (kineticEnergy M α), grad_kineticEnergy hM α ze,
      Dynamics.fderiv_apply_eq_dotProduct_grad
        (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y))]
    have hUn := (partialDeriv_potentialCart_blocks h lam0 hu_reg).2.2.2
    have hUv : Dynamics.grad (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) ze ⬝ᵥ v = 0 := by
      have hUn2 : (fderiv ℝ (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) ze)
          (Pi.single (nIdx 2) 1) = 0 := congrFun hUn 2
      simp [v, dotProduct, sum_fin12_blocks, hUn2]
    rw [hUv, add_zero]
    simp [ze, v, dotProduct, sum_fin12_blocks, e3_apply]
  have hint := fderiv_integrals_at_suppPoint12 r0 p0 n0 lam1 lam2 v
  rw [hHv, hint.1, hint.2.1, hint.2.2.1] at hv0
  simp only [v, xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12, nCoord_mkCoord12,
    Pi.zero_apply, e3_apply, Fin.isValue, ↓reduceIte, mul_zero, add_zero, zero_add,
    neg_zero, zero_sub, mul_neg, mul_one] at hv0
  have hquad : lam2 * (1 - lam2) = 0 := by dsimp [lam2]; linarith
  rcases mul_eq_zero.mp hquad with h0 | h1
  · exact hlam2_0 h0
  · exact hlam2_1 (by linarith)

/-- Concrete non-vacuity witness for `erratum_literalEffHamiltonian_fderiv_ne_zero` on physical
relative-equilibrium parameters ($M = 1, \alpha = 1, h = 1, r_0 = 1, \lambda_0 > 0$). -/
theorem exists_erratum_literalEffHamiltonian_witness :
    ∃ (M α h lam0 ω r0 p0 n0 : ℝ),
      0 < M ∧ 0 < α ∧ 0 < h ∧ 0 < lam0 ∧ 0 < r0 ∧
      p0 / M = ω * r0 ∧
      ω * p0 = 3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2 ∧
      fderiv ℝ (literalEffHamiltonian M α h lam0 ω
          (dipoleCouplingK h lam0 r0 + n0 * (α * n0 - ω)) (α * n0 - ω))
        (suppPoint12 r0 p0 n0) ≠ 0 := by
  let R := suppPoleDist 1 1
  let lam0 := (2 * Real.pi * R ^ 5) / 3
  have hR_pos : 0 < R := suppPoleDist_pos (by positivity)
  have hlam0_pos : 0 < lam0 := by dsimp [lam0]; positivity
  have hK : 3 * dipoleCouplingK 1 lam0 1 / R ^ 2 = 1 := by
    dsimp [lam0, R]
    rw [dipoleCouplingK_def]
    have hR_ne : suppPoleDist 1 1 ≠ 0 := hR_pos.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hR_ne, hpi_ne]
  refine ⟨1, 1, 1, lam0, 1, 1, 1, 3, zero_lt_one, zero_lt_one, zero_lt_one, hlam0_pos,
    zero_lt_one, by norm_num, ?_, ?_⟩
  · simpa [R] using hK.symm
  · exact erratum_literalEffHamiltonian_fderiv_ne_zero one_ne_zero one_ne_zero 1 lam0 1 1 1 3
      (by norm_num) (by norm_num)

/-- **Sharp Repaired Efficiency Function (Augmented Hamiltonian)** `(28)` (`main.tex:534`):
$\tilde{H} = T + U - \omega j_3 + \lambda_1 C_1 + \lambda_2 C_2$ with normalized Casimirs
$C_1 = \frac{1}{2}|\vec{\nu}|^2$ and $C_2 = \vec{\nu} \cdot \vec{n}$ (equivalently
$T + U - \omega j_3 + C_1^{\mathrm{scaled}} + C_2^{\mathrm{scaled}}$). -/
@[expose] noncomputable def effHamiltonian
    (M α h lam0 ω lam1 lam2 : ℝ) (u : Fin 12 → ℝ) : ℝ :=
  orbitronHamiltonian M α h lam0 u - ω * angularMomZ u +
    lam1 * casimirOne u + lam2 * casimirTwo u

theorem effHamiltonian_def (M α h lam0 ω lam1 lam2 : ℝ) (u : Fin 12 → ℝ) :
    effHamiltonian M α h lam0 ω lam1 lam2 u =
      orbitronHamiltonian M α h lam0 u - ω * angularMomZ u +
        lam1 * casimirOne u + lam2 * casimirTwo u := rfl

theorem effHamiltonian_eq_add_scaledCasimirs (M α h lam0 ω lam1 lam2 : ℝ) (u : Fin 12 → ℝ) :
    effHamiltonian M α h lam0 ω lam1 lam2 u =
      orbitronHamiltonian M α h lam0 u - ω * angularMomZ u +
        scaledCasimirOne lam1 u + scaledCasimirTwo lam2 u := rfl

theorem effHamiltonian_rotZPhase (M α h lam0 ω lam1 lam2 : ℝ) (g : Circle) (z : PhaseSpace) :
    effHamiltonian M α h lam0 ω lam1 lam2
        (EuclideanSpace.equiv (Fin 12) ℝ (rotZPhase g z)) =
      effHamiltonian M α h lam0 ω lam1 lam2 (EuclideanSpace.equiv (Fin 12) ℝ z) := by
  simp only [effHamiltonian_def, orbitronHamiltonian_rotZPhase, angularMomZ_rotZPhase,
    casimirOne_rotZPhase, casimirTwo_rotZPhase]

theorem contDiffAt_effHamiltonian (M α h lam0 ω lam1 lam2 : ℝ) {u : Fin 12 → ℝ}
    (hu : AwayFromPoles h (xCoord u)) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (effHamiltonian M α h lam0 ω lam1 lam2) u :=
  (((contDiffAt_orbitronHamiltonian M α h lam0 hu n).sub
      (contDiff_const.contDiffAt.mul (contDiff_angularMomZ n).contDiffAt)).add
    (contDiff_const.contDiffAt.mul (contDiff_casimirOne n).contDiffAt)).add
    (contDiff_const.contDiffAt.mul (contDiff_casimirTwo n).contDiffAt)

/-- Equation `(29)` (`main.tex:542`): differential of potential energy $U$ at $z_e$:
$dU|_{z_e}(\delta z) = (\partial_r U|_{z_e})\,\delta x_1 + (\partial_{c'''} U|_{z_e})\,\delta\nu_3
= \frac{3 K r_0}{R^2}\,\delta x_1 + K\,\delta\nu_3$. -/
theorem fderiv_potentialCart_at_suppPoint12
    {h r0 : ℝ} (hh : h ≠ 0) (hr0 : 0 < r0) (lam0 p0 n0 : ℝ) (δz : Fin 12 → ℝ) :
    fderiv ℝ (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y))
        (suppPoint12 r0 p0 n0) δz =
      (3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2) * xCoord δz 0 +
        dipoleCouplingK h lam0 r0 * nuCoord δz 2 := by
  have hreg := regularPos_suppPoint12 hh hr0.ne' p0 n0
  have hpot : (fun y : Fin 12 → ℝ ↦ potentialCart h lam0 (xCoord y) (nuCoord y)) =ᶠ[nhds
      (suppPoint12 r0 p0 n0)]
      ((fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)) ∘ invMap4) := by
    have hopen : IsOpen {y : Fin 12 → ℝ | xCoord y ≠ 0} := isOpen_ne.preimage xCoord.continuous
    exact Filter.eventually_of_mem (hopen.mem_nhds hreg.1) fun y hy ↦
      potentialCart_eq_potentialInv h lam0 hy
  let U4 : (Fin 4 → ℝ) → ℝ := fun q ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3)
  have hinv_ze := (invariants_at_suppPoint12 hr0 p0 n0 h 1).2.2.2.2.1
  have hpos : 0 < r0 ^ 2 + h ^ 2 := by positivity
  have hU4_diff : DifferentiableAt ℝ U4 (invMap4 (suppPoint12 r0 p0 n0)) := by
    rw [hinv_ze]
    exact differentiableAt_potentialInv h lam0 (by simpa using hpos) (by simpa using hpos)
  have hchain := partialDeriv_axisymmetricPotential_blocks U4 hreg.1 hU4_diff
  have hp := partialDeriv_potentialInv_at_suppPoint hr0 p0 n0 h lam0
  have hru : radialUnit (xCoord (suppPoint12 r0 p0 n0)) = e1 := by simp [radialUnit_smul_e1 hr0]
  rw [Dynamics.fderiv_apply_eq_dotProduct_grad, dotProduct, sum_fin12_blocks]
  have hx_eq : ∀ i : Fin 3,
      Dynamics.grad (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y))
        (suppPoint12 r0 p0 n0) (xIdx i) =
        ((3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2) • e1) i := fun i ↦ by
    rw [Dynamics.grad_apply, Dynamics.partialDeriv_congr_eventuallyEq (xIdx i) hpot,
      congrFun hchain.1 i, hp.1, hp.2.1, hp.2.2.1, hru]
    simp
  have hp_eq : ∀ i : Fin 3,
      Dynamics.grad (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y))
        (suppPoint12 r0 p0 n0) (pIdx i) = 0 :=
    fun i ↦ by
      rw [Dynamics.grad_apply, Dynamics.partialDeriv_congr_eventuallyEq (pIdx i) hpot,
        congrFun hchain.2.1 i, Pi.zero_apply]
  have hnu_eq : ∀ i : Fin 3,
      Dynamics.grad (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y))
        (suppPoint12 r0 p0 n0) (nuIdx i) =
        (dipoleCouplingK h lam0 r0 • e3) i := fun i ↦ by
    rw [Dynamics.grad_apply, Dynamics.partialDeriv_congr_eventuallyEq (nuIdx i) hpot,
      congrFun hchain.2.2.1 i, hp.2.2.1, hp.2.2.2]
    simp
  have hn_eq : ∀ i : Fin 3,
      Dynamics.grad (fun y ↦ potentialCart h lam0 (xCoord y) (nuCoord y))
        (suppPoint12 r0 p0 n0) (nIdx i) = 0 :=
    fun i ↦ by
      rw [Dynamics.grad_apply, Dynamics.partialDeriv_congr_eventuallyEq (nIdx i) hpot,
        congrFun hchain.2.2.2 i, Pi.zero_apply]
  simp only [hx_eq, hp_eq, hnu_eq, hn_eq, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, e1_apply, e3_apply, Fin.isValue, ↓reduceIte]
  simp only [xCoord_apply, nuCoord_apply]
  norm_num

/-- Equation `(30)` (`main.tex:546`): differential of kinetic energy $T$ at $z_e$:
$dT|_{z_e}(\delta z) = \frac{p_0}{M}\,\delta p_2 + \alpha n_0\,\delta n_3$. -/
theorem fderiv_kineticEnergy_at_suppPoint12
    {M : ℝ} (hM : M ≠ 0) (α r0 p0 n0 : ℝ) (δz : Fin 12 → ℝ) :
    fderiv ℝ (kineticEnergy M α) (suppPoint12 r0 p0 n0) δz =
      (p0 / M) * pCoord δz 1 + α * n0 * nCoord δz 2 := by
  rw [Dynamics.fderiv_apply_eq_dotProduct_grad, grad_kineticEnergy hM α]
  simp [suppPoint12, dotProduct, sum_fin12_blocks, e2_apply, e3_apply, div_eq_inv_mul]

/-- Equation `(31)` (`main.tex:550-555`): full differential of the efficiency function $\tilde{H}$
at the supporting point $z_e$. -/
theorem fderiv_effHamiltonian_at_suppPoint12
    {M h r0 : ℝ} (hM : M ≠ 0) (hh : h ≠ 0) (hr0 : 0 < r0)
    (α lam0 ω lam1 lam2 p0 n0 : ℝ) (δz : Fin 12 → ℝ) :
    let K := dipoleCouplingK h lam0 r0
    let R := suppPoleDist r0 h
    fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) δz =
      (3 * K * r0 / R ^ 2 - ω * p0) * xCoord δz 0 +
        (p0 / M - ω * r0) * pCoord δz 1 +
        (K - lam1 + lam2 * n0) * nuCoord δz 2 +
        (α * n0 - ω - lam2) * nCoord δz 2 := by
  intro K R
  let ze := suppPoint12 r0 p0 n0
  have hu_reg := awayFromPoles_suppPoint12 hh r0 p0 n0
  have hT := (contDiff_kineticEnergy M α 1).differentiable one_ne_zero ze
  have hU := (contDiffAt_potentialCart h lam0 hu_reg 1).differentiableAt one_ne_zero
  have hH := hT.fun_add hU
  have hj3 := (contDiff_angularMomZ 1).differentiable one_ne_zero ze
  have hC1 := (contDiff_casimirOne 1).differentiable one_ne_zero ze
  have hC2 := (contDiff_casimirTwo 1).differentiable one_ne_zero ze
  have hfn : effHamiltonian M α h lam0 ω lam1 lam2 =
      fun y ↦ ((kineticEnergy M α y + potentialCart h lam0 (xCoord y) (nuCoord y)) -
        ω * angularMomZ y) + (lam1 * casimirOne y + lam2 * casimirTwo y) := by
    ext y; simp [effHamiltonian_def, orbitronHamiltonian_def]; ring
  rw [hfn, fderiv_fun_add (hH.fun_sub (hj3.const_mul ω))
      ((hC1.const_mul lam1).fun_add (hC2.const_mul lam2)),
    fderiv_fun_sub hH (hj3.const_mul ω), fderiv_fun_add hT hU, fderiv_const_mul hj3,
    fderiv_fun_add (hC1.const_mul lam1) (hC2.const_mul lam2),
    fderiv_const_mul hC1, fderiv_const_mul hC2]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  have hint := fderiv_integrals_at_suppPoint12 r0 p0 n0 lam1 lam2 δz
  rw [fderiv_kineticEnergy_at_suppPoint12 hM α r0 p0 n0 δz,
    fderiv_potentialCart_at_suppPoint12 hh hr0 lam0 p0 n0 δz,
    hint.1, hint.2.1, hint.2.2.1]
  dsimp [K, R]
  ring

/-- Equation `(32)` (`main.tex:559-566`): the necessary stability condition $d\tilde{H}|_{z_e} = 0$
holds if and only if the four Lagrange multiplier equations hold. -/
theorem fderiv_effHamiltonian_eq_zero_iff
    {M h r0 : ℝ} (hM : M ≠ 0) (hh : h ≠ 0) (hr0 : 0 < r0)
    (α lam0 ω lam1 lam2 p0 n0 : ℝ) :
    let K := dipoleCouplingK h lam0 r0
    let R := suppPoleDist r0 h
    fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0 ↔
      (p0 / M = ω * r0 ∧
        ω * p0 = 3 * K * r0 / R ^ 2 ∧
        lam2 = α * n0 - ω ∧
        lam1 = K + n0 * (α * n0 - ω)) := by
  intro K R
  constructor
  · intro hzero
    have heval : ∀ v : Fin 12 → ℝ,
        fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) v = 0 :=
      fun v ↦ by rw [hzero]; rfl
    have h1 := heval (mkCoord12 e1 0 0 0)
    have h2 := heval (mkCoord12 0 e2 0 0)
    have h3 := heval (mkCoord12 0 0 e3 0)
    have h4 := heval (mkCoord12 0 0 0 e3)
    rw [fderiv_effHamiltonian_at_suppPoint12 hM hh hr0] at h1 h2 h3 h4
    simp only [xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12, nCoord_mkCoord12,
      Pi.zero_apply, e1_apply, e2_apply, e3_apply, Fin.isValue, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add] at h1 h2 h3 h4
    dsimp [K, R]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    have hl2 : lam2 = α * n0 - ω := by linarith
    rw [hl2] at h3
    linarith
  · rintro ⟨hp, hcent, hl2, hl1⟩
    ext δz
    rw [zero_apply, fderiv_effHamiltonian_at_suppPoint12 hM hh hr0]
    dsimp [K, R] at hp hcent hl2 hl1 ⊢
    rw [hp, hcent, hl2, hl1]
    ring

/-- Equation `(34)` (`main.tex:578`): combining the first two equations of `(32)` yields the
orbital angular velocity relation $M \omega^2 = \frac{1}{r_0} \partial_r U|_{z_e} =
\frac{3 K}{R^2}$. -/
theorem freq_sq_eq_of_lagrangeMultipliers
    {M h r0 lam0 ω p0 : ℝ} (hM : M ≠ 0) (hr0 : 0 < r0)
    (hp : p0 / M = ω * r0)
    (hcent : ω * p0 = 3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2) :
    M * ω ^ 2 =
        (1 / r0) *
          Dynamics.partialDeriv 0
            (fun q : Fin 4 → ℝ ↦ potentialInv h lam0 (q 0) (q 1) (q 2) (q 3))
            (invMap4 (suppPoint12 r0 p0 0)) ∧
      M * ω ^ 2 = 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2 := by
  have hp0 : p0 = M * ω * r0 := by field_simp [hM] at hp; linarith
  have hd0 := (partialDeriv_potentialInv_at_suppPoint hr0 p0 0 h lam0).1
  have hr_ne : r0 ≠ 0 := hr0.ne'
  have hmain : M * ω ^ 2 = 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2 := by
    rw [hp0] at hcent
    have hmul : (M * ω ^ 2 - 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2) * r0 = 0 := by
      calc (M * ω ^ 2 - 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2) * r0
          = ω * (M * ω * r0) - 3 * dipoleCouplingK h lam0 r0 * r0 / suppPoleDist r0 h ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr hcent
    rcases mul_eq_zero.mp hmul with h0 | hr
    · linarith
    · exact absurd hr hr_ne
  refine ⟨?_, hmain⟩
  rw [hd0, hmain]
  field_simp [hr_ne]

end

end Papers.arxiv_1205_4203
