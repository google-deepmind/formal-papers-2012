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

public import Papers.arxiv_1205_4203.RelativeEquilibrium
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Allowable Variations, Basic Quadratic Form, and Positive-Definiteness Criteria

This module formalizes Subsections 4.4–4.7 and Section 5 (`main.tex:582-902`) of Stanislav S. Zub,
*"Orbitron. Part I. Stable orbital motion of magnetic dipole in the field of permanent magnets"*
(`arXiv:1205.4203v1`):

- **Subsection 4.4 (`Stability2`, L582-638)**: integral-annihilating variations `(35)-(36)`,
  symmetry orbit tangent direction `(37)` and its vanishing under the second Fréchet derivative of
  $\tilde{H}$, transverse allowable variation constraints `(38)-(39)`, and the direct-sum
  decomposition of the 9D integral kernel into orbit tangent $\oplus$ 8D transverse variations.
- **Subsection 4.5 (`Quadratic`, L640-697)**: the $8 \times 8$ block-diagonal basic quadratic form
  matrix $Q$ `(40)-(47)`, reduced diagonal entries `(41a)-(42a)`, and exact identification of $Q$
  with the second Fréchet derivative (Hessian) $d^2\tilde{H}|_{z_e}$ restricted to allowable
  variations.
- **Subsection 4.6 (`Definite`, L699-818)**: diagonal positivity `(48)`, geometric radius window
  `(49)`, $3 \times 3$ and $2 \times 2$ blocks `(50)-(51)`, minor identities `(52)-(57)`, and the
  exact equivalence `Q.PosDef ↔` stability inequalities `(58)`.
- **Subsection 4.7 (`Definite2`, L820-861) & Section 5 (`numeric`, L863-902)**: physical spin lower
  bound `(59) ↔ (60)`, geometric factor evaluations at $r_0 / h = 1$ and $r_0 / h = 3 / 2$, and a
  concrete physically realizable Nd-Fe-B permanent-magnet witness satisfying all equilibrium and
  stability conditions.
-/

namespace Papers.arxiv_1205_4203

public section

open PaperLib
open scoped Matrix

/-! ### Subsection 4.4: Allowable variations `(35)-(39)` -/

/-- Equation `(35)` (`main.tex:596-600`): linear subspace of variations annihilating the conserved
integral differentials $(dj_3, dC_1, dC_2)|_{z_e}$. -/
@[expose] def IsIntegralKernelVar (r0 p0 : ℝ) (δz : Fin 12 → ℝ) : Prop :=
  nuCoord δz 2 = 0 ∧ nCoord δz 2 = 0 ∧ pCoord δz 1 = -(p0 / r0) * xCoord δz 0

theorem isIntegralKernelVar_iff (r0 p0 : ℝ) (δz : Fin 12 → ℝ) :
    IsIntegralKernelVar r0 p0 δz ↔
      nuCoord δz 2 = 0 ∧ nCoord δz 2 = 0 ∧ pCoord δz 1 = -(p0 / r0) * xCoord δz 0 := Iff.rfl

/-- Equivalence between vanishing of $(dj_3, dC_1, dC_2)|_{z_e}$ and `(35)` when $r_0 \ne 0$. -/
theorem isIntegralKernelVar_iff_fderiv_eq_zero
    {r0 : ℝ} (hr0 : r0 ≠ 0) (p0 n0 : ℝ) (δz : Fin 12 → ℝ) :
    (fderiv ℝ angularMomZ (suppPoint12 r0 p0 n0) δz = 0 ∧
      fderiv ℝ casimirOne (suppPoint12 r0 p0 n0) δz = 0 ∧
      fderiv ℝ casimirTwo (suppPoint12 r0 p0 n0) δz = 0) ↔
    IsIntegralKernelVar r0 p0 δz := by
  have hint := fderiv_integrals_at_suppPoint12 r0 p0 n0 1 1 δz
  rw [hint.1, hint.2.1, hint.2.2.1, isIntegralKernelVar_iff]
  constructor
  · rintro ⟨hj, hc1, hc2⟩
    have hnu : nuCoord δz 2 = 0 := by linarith
    have hn : nCoord δz 2 = 0 := by rw [hnu] at hc2; linarith
    refine ⟨hnu, hn, ?_⟩
    rw [hn, add_zero] at hj
    field_simp [hr0]
    linarith
  · rintro ⟨hnu, hn, hp⟩
    refine ⟨?_, by linarith, by rw [hnu, hn]; ring⟩
    rw [hp, hn]
    field_simp [hr0]
    ring

/-- Equivalence between vanishing of the scaled differentials `(27)` and `(35)` when
$r_0 \ne 0$, $\lambda_1 \ne 0$, and $\lambda_2 \ne 0$. -/
theorem isIntegralKernelVar_iff_scaled_fderiv_eq_zero
    {r0 lam1 lam2 : ℝ} (hr0 : r0 ≠ 0) (hlam1 : lam1 ≠ 0) (hlam2 : lam2 ≠ 0)
    (p0 n0 : ℝ) (δz : Fin 12 → ℝ) :
    (fderiv ℝ angularMomZ (suppPoint12 r0 p0 n0) δz = 0 ∧
      fderiv ℝ (scaledCasimirOne lam1) (suppPoint12 r0 p0 n0) δz = 0 ∧
      fderiv ℝ (scaledCasimirTwo lam2) (suppPoint12 r0 p0 n0) δz = 0) ↔
    IsIntegralKernelVar r0 p0 δz := by
  have hint := fderiv_integrals_at_suppPoint12 r0 p0 n0 lam1 lam2 δz
  rw [ ← isIntegralKernelVar_iff_fderiv_eq_zero hr0 p0 n0 δz,
    hint.2.1, hint.2.2.1, hint.2.2.2.1, hint.2.2.2.2]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hnu : -nuCoord δz 2 = 0 := by
      rcases mul_eq_zero.mp (show lam1 * (-nuCoord δz 2) = 0 by linarith) with hl | h0
      · exact absurd hl hlam1
      · exact h0
    have hn : n0 * nuCoord δz 2 - nCoord δz 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left hlam2
    exact ⟨hnu, hn⟩
  · have hnu0 : nuCoord δz 2 = 0 := by linarith
    refine ⟨by rw [hnu0, mul_zero], by rw [h2, mul_zero]⟩

/-- Equation `(37)` (`main.tex:614-620`): symmetry-orbit tangent direction at $z_e$:
$\xi_{e_z}(z_e) = (r_0 \vec{e}_2, -p_0 \vec{e}_1, 0, 0)$. -/
theorem infGenEz12_suppPoint12 (r0 p0 n0 : ℝ) :
    infGenEz12 (suppPoint12 r0 p0 n0) = mkCoord12 (r0 • e2) ((-p0) • e1) 0 0 := by
  rw [infGenEz12_def, xCoord_suppPoint12, pCoord_suppPoint12, nuCoord_suppPoint12,
    nCoord_suppPoint12]
  ext k
  rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · fin_cases i <;> simp [cross_apply, e1_apply, e2_apply, e3_apply]
  · fin_cases i <;> simp [cross_apply, e1_apply, e2_apply, e3_apply]
  · fin_cases i <;> simp [cross_apply, e3_apply]
  · fin_cases i <;> simp [cross_apply, e3_apply]

theorem infGenEz_suppPoint (r0 p0 n0 : ℝ) :
    infGenEz (suppPoint r0 p0 n0) = mkPhaseSpace (r0 • e2) ((-p0) • e1) 0 0 := by
  rw [infGenEz_def]
  refine phaseSpace_ext ?_ ?_ ?_ ?_ <;>
    (simp only [xVec_suppPoint, pVec_suppPoint, nuVec_suppPoint, nVec_suppPoint,
      xVec_mkPhaseSpace, pVec_mkPhaseSpace, nuVec_mkPhaseSpace, nVec_mkPhaseSpace]
     ext i; fin_cases i <;> simp [cross_apply, e1_apply, e2_apply, e3_apply])

theorem isIntegralKernelVar_infGenEz12 (r0 p0 n0 : ℝ) :
    IsIntegralKernelVar r0 p0 (infGenEz12 (suppPoint12 r0 p0 n0)) := by
  rw [infGenEz12_suppPoint12, isIntegralKernelVar_iff]
  simp [e1_apply, e2_apply]

/-- Continuous linear $SO(2)$ rotation on `Fin 12 → ℝ`. -/
@[expose] noncomputable def rotZ12 (g : Circle) : (Fin 12 → ℝ) →L[ℝ] (Fin 12 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ mkCoord12 (rotZ g (xCoord u)) (rotZ g (pCoord u))
        (rotZ g (nuCoord u)) (rotZ g (nCoord u))
      map_add' := fun u v ↦ by
        simp only [map_add, rotZ_add]
        ext k
        rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
      map_smul' := fun c u ↦ by
        simp only [map_smul, rotZ_smul, RingHom.id_apply]
        ext k
        rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp }

theorem rotZ12_apply (g : Circle) (u : Fin 12 → ℝ) :
    rotZ12 g u =
      mkCoord12 (rotZ g (xCoord u)) (rotZ g (pCoord u))
        (rotZ g (nuCoord u)) (rotZ g (nCoord u)) := rfl

@[simp] theorem rotZ12_one (u : Fin 12 → ℝ) : rotZ12 1 u = u := by
  rw [rotZ12_apply, rotZ_one, rotZ_one, rotZ_one, rotZ_one, mkCoord12_eta]

theorem rotZ12_mul (g₁ g₂ : Circle) (u : Fin 12 → ℝ) :
    rotZ12 (g₁ * g₂) u = rotZ12 g₁ (rotZ12 g₂ u) := by
  simp [rotZ12_apply, rotZ_mul]

theorem equiv_rotZPhase_symm (g : Circle) (u : Fin 12 → ℝ) :
    EuclideanSpace.equiv (Fin 12) ℝ
      (rotZPhase g ((EuclideanSpace.equiv (Fin 12) ℝ).symm u)) = rotZ12 g u := by
  have hx : xVec ((EuclideanSpace.equiv (Fin 12) ℝ).symm u) = xCoord u := by
    ext i; simp [xVec_def]
  have hp : pVec ((EuclideanSpace.equiv (Fin 12) ℝ).symm u) = pCoord u := by
    ext i; simp [pVec_def]
  have hnu : nuVec ((EuclideanSpace.equiv (Fin 12) ℝ).symm u) = nuCoord u := by
    ext i; simp [nuVec_def]
  have hn : nVec ((EuclideanSpace.equiv (Fin 12) ℝ).symm u) = nCoord u := by
    ext i; simp [nVec_def]
  rw [rotZPhase_def, mkPhaseSpace_def, ContinuousLinearEquiv.apply_symm_apply,
    hx, hp, hnu, hn, rotZ12_apply]

/-- At any critical relative equilibrium ($d\tilde{H}|_{z_e} = 0$), the symmetry-orbit tangent
vector `(37)` lies in the kernel of the Hessian $d^2\tilde{H}|_{z_e}$. -/
theorem fderiv_snd_effHamiltonian_infGenEz12_eq_zero
    {h r0 : ℝ} (hh : h ≠ 0) (hr0 : 0 < r0) (M α lam0 ω lam1 lam2 p0 n0 : ℝ)
    (hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0)
    (v : Fin 12 → ℝ) :
    fderiv ℝ (fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2))
        (suppPoint12 r0 p0 n0) (infGenEz12 (suppPoint12 r0 p0 n0)) v = 0 ∧
      fderiv ℝ (fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2))
        (suppPoint12 r0 p0 n0) v (infGenEz12 (suppPoint12 r0 p0 n0)) = 0 := by
  let _ := hr0
  let F := effHamiltonian M α h lam0 ω lam1 lam2
  let ze := suppPoint12 r0 p0 n0
  have hF_inv : ∀ g : Circle, F ∘ rotZ12 g = F := fun g ↦ funext fun u ↦ by
    simp only [Function.comp_apply, ← equiv_rotZPhase_symm]
    dsimp only [F]
    rw [effHamiltonian_rotZPhase, ContinuousLinearEquiv.apply_symm_apply]
  have hR_inv : ∀ (g : Circle) (w : Fin 12 → ℝ), rotZ12 g (rotZ12 g⁻¹ w) = w := fun g w ↦ by
    rw [← rotZ12_mul, mul_inv_cancel, rotZ12_one]
  have hfd_orb : ∀ θ : ℝ, fderiv ℝ F (rotZ12 (Circle.exp θ) ze) = 0 := fun θ ↦ by
    let g := Circle.exp θ
    have hze_reg : AwayFromPoles h (xCoord (rotZ12 g ze)) := by
      have hx_eq : xCoord (rotZ12 g ze) = rotZ g (r0 • e1) := by
        simp [rotZ12_apply, ze]
      rw [hx_eq]
      exact awayFromPoles_rotZ_supp hh g r0
    have hdiff_g : DifferentiableAt ℝ F (rotZ12 g ze) :=
      (contDiffAt_effHamiltonian M α h lam0 ω lam1 lam2 hze_reg 1).differentiableAt one_ne_zero
    have hcomp : fderiv ℝ (F ∘ rotZ12 g) ze = (fderiv ℝ F (rotZ12 g ze)).comp (rotZ12 g) :=
      (hdiff_g.hasFDerivAt.comp ze (rotZ12 g).hasFDerivAt).fderiv
    rw [hF_inv g, hcrit] at hcomp
    ext w
    have hw := congrArg (fun L : (Fin 12 → ℝ) →L[ℝ] ℝ ↦ L (rotZ12 g⁻¹ w)) hcomp.symm
    simpa only [ContinuousLinearMap.comp_apply, hR_inv g w, zero_apply] using hw
  have hpath : HasDerivAt (fun θ : ℝ ↦ rotZ12 (Circle.exp θ) ze) (infGenEz12 ze) 0 := by
    have hp := hasDerivAt_rotZPhase_exp (suppPoint r0 p0 n0) 0
    have heq_fn : (fun θ : ℝ ↦ rotZ12 (Circle.exp θ) ze) =
        fun θ ↦ EuclideanSpace.equiv (Fin 12) ℝ
          (rotZPhase (Circle.exp θ) (suppPoint r0 p0 n0)) := by
      ext θ k
      rw [suppPoint_def, mkPhaseSpace_def, ← suppPoint12_def, equiv_rotZPhase_symm]
    rw [heq_fn]
    have hd0 := ((EuclideanSpace.equiv (Fin 12) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      0 hp)
    refine hd0.congr_deriv ?_
    rw [Circle.exp_zero, rotZPhase_one, infGenEz_suppPoint, infGenEz12_suppPoint12,
      mkPhaseSpace_def]
    exact (EuclideanSpace.equiv (Fin 12) ℝ).apply_symm_apply _
  have hF_c2 : ContDiffAt ℝ 2 F ze :=
    contDiffAt_effHamiltonian M α h lam0 ω lam1 lam2
      (awayFromPoles_suppPoint12 hh r0 p0 n0) 2
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) ze :=
    (hF_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hR0 : rotZ12 (Circle.exp 0) ze = ze := by simp
  have hF'_at : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) ze)
      (rotZ12 (Circle.exp 0) ze) := by
    simpa only [hR0] using hF'_diff.hasFDerivAt
  have hcomp_orb := (hF'_at.comp_hasDerivAt 0 hpath).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun θ ↦ (hfd_orb θ).symm)
  have hzero_clm : fderiv ℝ (fderiv ℝ F) ze (infGenEz12 ze) = 0 :=
    hcomp_orb.unique (hasDerivAt_const 0 0)
  have h1 : fderiv ℝ (fderiv ℝ F) ze (infGenEz12 ze) v = 0 := by rw [hzero_clm]; rfl
  have hsymm : fderiv ℝ (fderiv ℝ F) ze v (infGenEz12 ze) =
      fderiv ℝ (fderiv ℝ F) ze (infGenEz12 ze) v :=
    (hF_c2.isSymmSndFDerivAt (by simp)).eq v (infGenEz12 ze)
  exact ⟨h1, hsymm.trans h1⟩

/-- Equation `(38)` (`main.tex:625-630`): transverse allowable variation subspace eliminating the
symmetry-orbit tangent direction `(37)`. -/
@[expose] def IsAllowableVar (r0 p0 : ℝ) (δz : Fin 12 → ℝ) : Prop :=
  nuCoord δz 2 = 0 ∧
  nCoord δz 2 = 0 ∧
  pCoord δz 0 = (p0 / r0) * xCoord δz 1 ∧
  pCoord δz 1 = -(p0 / r0) * xCoord δz 0

theorem isAllowableVar_iff (r0 p0 : ℝ) (δz : Fin 12 → ℝ) :
    IsAllowableVar r0 p0 δz ↔
      nuCoord δz 2 = 0 ∧ nCoord δz 2 = 0 ∧
        pCoord δz 0 = (p0 / r0) * xCoord δz 1 ∧ pCoord δz 1 = -(p0 / r0) * xCoord δz 0 :=
  Iff.rfl

/-- Unpermuted 8-variable parameterization `(39)` (`main.tex:633-637`):
$(\delta x_1, \delta x_2, \delta x_3, \delta p_3, \delta\nu_1, \delta\nu_2, \delta n_1,
\delta n_2)$. -/
@[expose] noncomputable def allowableVarRaw (r0 p0 : ℝ) (ξ : Fin 8 → ℝ) : Fin 12 → ℝ :=
  mkCoord12 ![ξ 0, ξ 1, ξ 2] ![(p0 / r0) * ξ 1, -(p0 / r0) * ξ 0, ξ 3] ![ξ 4, ξ 5, 0] ![ξ 6, ξ 7, 0]

/-- Row/column permutation `(1, 2, 4, 3, 5, 7, 6, 8)` transforming `(39)` into the block-diagonal
ordering of `(40)` (`main.tex:657-668`). -/
@[expose] def quadPerm : Equiv.Perm (Fin 8) where
  toFun := ![0, 1, 3, 2, 4, 6, 5, 7]
  invFun := ![0, 1, 3, 2, 4, 6, 5, 7]
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Continuous linear embedding of the 8 independent allowable variations `(39)` ordered in the
block basis `(1, 2, 4, 3, 5, 7, 6, 8)` of `(40)`:
`η = (δx₁, δx₂, δp₃, δx₃, δν₁, δn₁, δν₂, δn₂)`. -/
@[expose] noncomputable def allowableVarMap (r0 p0 : ℝ) : (Fin 8 → ℝ) →L[ℝ] (Fin 12 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun η ↦
        mkCoord12
          ![η 0, η 1, η 3]
          ![(p0 / r0) * η 1, -(p0 / r0) * η 0, η 2]
          ![η 4, η 6, 0]
          ![η 5, η 7, 0]
      map_add' := fun a b ↦ by
        ext k
        rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
          (fin_cases i <;> simp <;> ring)
      map_smul' := fun c a ↦ by
        ext k
        rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
          (fin_cases i <;> simp <;> ring) }

theorem allowableVarMap_apply (r0 p0 : ℝ) (η : Fin 8 → ℝ) :
    allowableVarMap r0 p0 η =
      mkCoord12
        ![η 0, η 1, η 3]
        ![(p0 / r0) * η 1, -(p0 / r0) * η 0, η 2]
        ![η 4, η 6, 0]
        ![η 5, η 7, 0] := rfl

theorem allowableVarMap_eq_raw_perm (r0 p0 : ℝ) (η : Fin 8 → ℝ) :
    allowableVarMap r0 p0 η = allowableVarRaw r0 p0 (η ∘ quadPerm) := by
  ext k
  rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    (fin_cases i <;> rfl)

theorem allowableVarMap_injective (r0 p0 : ℝ) : Function.Injective (allowableVarMap r0 p0) := by
  intro a b hab
  have hx := congrArg xCoord hab
  have hp := congrArg pCoord hab
  have hnu := congrArg nuCoord hab
  have hn := congrArg nCoord hab
  simp only [allowableVarMap_apply, xCoord_mkCoord12, pCoord_mkCoord12, nuCoord_mkCoord12,
    nCoord_mkCoord12] at hx hp hnu hn
  ext m
  fin_cases m
  · exact congrFun hx 0
  · exact congrFun hx 1
  · exact congrFun hp 2
  · exact congrFun hx 2
  · exact congrFun hnu 0
  · exact congrFun hn 0
  · exact congrFun hnu 1
  · exact congrFun hn 1

theorem range_allowableVarMap_eq_isAllowableVar (r0 p0 : ℝ) :
    Set.range (allowableVarMap r0 p0) = {δz : Fin 12 → ℝ | IsAllowableVar r0 p0 δz} := by
  ext δz
  constructor
  · rintro ⟨η, rfl⟩
    simp [IsAllowableVar, allowableVarMap_apply]
  · rintro ⟨hnu2, hn2, hp0, hp1⟩
    refine ⟨![xCoord δz 0, xCoord δz 1, pCoord δz 2, xCoord δz 2,
      nuCoord δz 0, nCoord δz 0, nuCoord δz 1, nCoord δz 1], ?_⟩
    rw [← mkCoord12_eta δz, allowableVarMap_apply]
    ext k
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      (fin_cases i <;> simp [hnu2, hn2, hp0, hp1])

/-- Direct-sum decomposition of the 9D integral-kernel subspace `(35)` into the 1D symmetry-orbit
tangent `(37)` and the 8D transverse allowable variation subspace `(38)-(39)` when $r_0 \ne 0$
and $p_0 \ne 0$. -/
theorem integralKernelVar_decomp
    {r0 p0 : ℝ} (hr0 : r0 ≠ 0) (hp0 : p0 ≠ 0) (n0 : ℝ) {δz : Fin 12 → ℝ}
    (hker : IsIntegralKernelVar r0 p0 δz) :
    ∃! pair : ℝ × (Fin 8 → ℝ),
      δz = pair.1 • infGenEz12 (suppPoint12 r0 p0 n0) + allowableVarMap r0 p0 pair.2 := by
  rcases hker with ⟨hnu2, hn2, hp1⟩
  let c : ℝ := xCoord δz 1 / (2 * r0) - pCoord δz 0 / (2 * p0)
  let η : Fin 8 → ℝ :=
    ![xCoord δz 0, xCoord δz 1 - c * r0, pCoord δz 2, xCoord δz 2,
      nuCoord δz 0, nCoord δz 0, nuCoord δz 1, nCoord δz 1]
  refine ⟨(c, η), ?_, ?_⟩
  · dsimp only
    rw [infGenEz12_suppPoint12, allowableVarMap_apply, ← mkCoord12_eta δz]
    ext k
    rcases fin12_eq_block_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · fin_cases i <;> simp [e2_apply, η]
    · fin_cases i
      · simp [e1_apply, η, c]
        field_simp [hr0, hp0]; ring
      · simp [e1_apply, hp1, η]
      · simp [e1_apply, η]
    · fin_cases i <;> simp [hnu2, η]
    · fin_cases i <;> simp [hn2, η]
  · rintro ⟨c', η'⟩ heq
    dsimp only at heq
    rw [infGenEz12_suppPoint12, allowableVarMap_apply] at heq
    have hx := congrArg xCoord heq
    have hp := congrArg pCoord heq
    have hnu := congrArg nuCoord heq
    have hn := congrArg nCoord heq
    have hx0 : δz (xIdx 0) = η' 0 := by simpa [e2_apply] using congrFun hx 0
    have hx1 : δz (xIdx 1) = c' * r0 + η' 1 := by simpa [e2_apply] using congrFun hx 1
    have hx2 : δz (xIdx 2) = η' 3 := by simpa [e2_apply] using congrFun hx 2
    have hp0_eq : δz (pIdx 0) = -(c' * p0) + p0 / r0 * η' 1 := by
      simpa [e1_apply] using congrFun hp 0
    have hp2_eq : δz (pIdx 2) = η' 2 := by simpa [e1_apply] using congrFun hp 2
    have hnu0 : δz (nuIdx 0) = η' 4 := by simpa using congrFun hnu 0
    have hnu1 : δz (nuIdx 1) = η' 6 := by simpa using congrFun hnu 1
    have hn0 : δz (nIdx 0) = η' 5 := by simpa using congrFun hn 0
    have hn1 : δz (nIdx 1) = η' 7 := by simpa using congrFun hn 1
    have hc_eq : c' = c := by
      have h1 : η' 1 = δz (xIdx 1) - c' * r0 := by linarith
      rw [h1] at hp0_eq
      dsimp [c]
      field_simp [hr0, hp0] at hp0_eq ⊢
      linarith
    refine Prod.ext hc_eq ?_
    ext m
    fin_cases m
    · simpa [η] using hx0.symm
    · change η' 1 = δz (xIdx 1) - c * r0
      rw [← hc_eq]; linarith
    · simpa [η] using hp2_eq.symm
    · simpa [η] using hx2.symm
    · simpa [η] using hnu0.symm
    · simpa [η] using hn0.symm
    · simpa [η] using hnu1.symm
    · simpa [η] using hn1.symm

/-! ### Subsection 4.5: Basic quadratic form `Q` `(40)-(47)` and Hessian theorem -/

/-- The $8 \times 8$ block-diagonal basic quadratic form matrix $Q$ of equations `(40)-(47)`
(`main.tex:659-690`), ordered on `(δx₁, δx₂, δp₃, δx₃, δν₁, δn₁, δν₂, δn₂)`. -/
@[expose] noncomputable def basicQuadMatrix
    (M α h lam0 ω lam1 lam2 r0 : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  let R := suppPoleDist r0 h
  let K := dipoleCouplingK h lam0 r0
  let q11 := 3 * (((h ^ 2 - 4 * r0 ^ 2) / R ^ 2) * (K / R ^ 2) + M * ω ^ 2)
  let q22 := 3 * (K / R ^ 2 + M * ω ^ 2)
  let q44 := 1 / M
  let q33 := ((3 * r0 ^ 2 - 2 * h ^ 2) / R ^ 2) * (3 * K / R ^ 2)
  let q35 := -(3 * K * r0 / R ^ 2)
  Matrix.of ![
    ![q11, 0,   0,   0,   0,    0,    0,    0],
    ![0,   q22, 0,   0,   0,    0,    0,    0],
    ![0,   0,   q44, 0,   0,    0,    0,    0],
    ![0,   0,   0,   q33, q35,  0,    0,    0],
    ![0,   0,   0,   q35, lam1, lam2, 0,    0],
    ![0,   0,   0,   0,   lam2, α,    0,    0],
    ![0,   0,   0,   0,   0,    0,    lam1, lam2],
    ![0,   0,   0,   0,   0,    0,    lam2, α]]

theorem isSymm_basicQuadMatrix (M α h lam0 ω lam1 lam2 r0 : ℝ) :
    (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem isHermitian_basicQuadMatrix (M α h lam0 ω lam1 lam2 r0 : ℝ) :
    (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact isSymm_basicQuadMatrix M α h lam0 ω lam1 lam2 r0

/-- Explicit entry formulas `(41)-(47)` for `basicQuadMatrix`. -/
theorem basicQuadMatrix_entries (M α h lam0 ω lam1 lam2 r0 : ℝ) :
    let Q := basicQuadMatrix M α h lam0 ω lam1 lam2 r0
    let R := suppPoleDist r0 h
    let K := dipoleCouplingK h lam0 r0
    Q 0 0 = 3 * (((h ^ 2 - 4 * r0 ^ 2) / R ^ 2) * (K / R ^ 2) + M * ω ^ 2) ∧
    Q 1 1 = 3 * (K / R ^ 2 + M * ω ^ 2) ∧
    Q 2 2 = 1 / M ∧
    Q 3 3 = ((3 * r0 ^ 2 - 2 * h ^ 2) / R ^ 2) * (3 * K / R ^ 2) ∧
    Q 3 4 = -(3 * K * r0 / R ^ 2) ∧
    Q 4 4 = lam1 ∧
    Q 4 5 = lam2 ∧
    Q 5 5 = α ∧
    Q 6 6 = lam1 ∧
    Q 6 7 = lam2 ∧
    Q 7 7 = α :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit bilinear-form expansion for `basicQuadMatrix`. -/
theorem basicQuadMatrix_dotProduct_mulVec
    (M α h lam0 ω lam1 lam2 r0 : ℝ) (x y : Fin 8 → ℝ) :
    let Q := basicQuadMatrix M α h lam0 ω lam1 lam2 r0
    x ⬝ᵥ (Q *ᵥ y) =
      Q 0 0 * x 0 * y 0 +
      Q 1 1 * x 1 * y 1 +
      Q 2 2 * x 2 * y 2 +
      Q 3 3 * x 3 * y 3 + Q 3 4 * (x 3 * y 4 + x 4 * y 3) +
      Q 4 4 * x 4 * y 4 + Q 4 5 * (x 4 * y 5 + x 5 * y 4) +
      Q 5 5 * x 5 * y 5 +
      Q 6 6 * x 6 * y 6 + Q 6 7 * (x 6 * y 7 + x 7 * y 6) +
      Q 7 7 * x 7 * y 7 := by
  intro Q
  have hrow0 : (Q *ᵥ y) 0 = Q 0 0 * y 0 := by
    have h0 : Q 0 1 = 0 ∧ Q 0 2 = 0 ∧ Q 0 3 = 0 ∧ Q 0 4 = 0 ∧
        Q 0 5 = 0 ∧ Q 0 6 = 0 ∧ Q 0 7 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h0 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring
  have hrow1 : (Q *ᵥ y) 1 = Q 1 1 * y 1 := by
    have h0 : Q 1 0 = 0 ∧ Q 1 2 = 0 ∧ Q 1 3 = 0 ∧ Q 1 4 = 0 ∧
        Q 1 5 = 0 ∧ Q 1 6 = 0 ∧ Q 1 7 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h0 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring
  have hrow2 : (Q *ᵥ y) 2 = Q 2 2 * y 2 := by
    have h0 : Q 2 0 = 0 ∧ Q 2 1 = 0 ∧ Q 2 3 = 0 ∧ Q 2 4 = 0 ∧
        Q 2 5 = 0 ∧ Q 2 6 = 0 ∧ Q 2 7 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h0 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring
  have hrow3 : (Q *ᵥ y) 3 = Q 3 3 * y 3 + Q 3 4 * y 4 := by
    have h0 : Q 3 0 = 0 ∧ Q 3 1 = 0 ∧ Q 3 2 = 0 ∧
        Q 3 5 = 0 ∧ Q 3 6 = 0 ∧ Q 3 7 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h0 with ⟨h1, h2, h3, h5, h6, h7⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1, h2, h3, h5, h6, h7]; ring
  have hrow4 : (Q *ᵥ y) 4 = Q 3 4 * y 3 + Q 4 4 * y 4 + Q 4 5 * y 5 := by
    have h0 : Q 4 0 = 0 ∧ Q 4 1 = 0 ∧ Q 4 2 = 0 ∧ Q 4 3 = Q 3 4 ∧
        Q 4 6 = 0 ∧ Q 4 7 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h0 with ⟨h1, h2, h3, h4, h6, h7⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1, h2, h3, h4, h6, h7]; ring
  have hrow5 : (Q *ᵥ y) 5 = Q 4 5 * y 4 + Q 5 5 * y 5 := by
    have h0 : Q 5 0 = 0 ∧ Q 5 1 = 0 ∧ Q 5 2 = 0 ∧ Q 5 3 = 0 ∧
        Q 5 4 = Q 4 5 ∧ Q 5 6 = 0 ∧ Q 5 7 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h0 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring
  have hrow6 : (Q *ᵥ y) 6 = Q 6 6 * y 6 + Q 6 7 * y 7 := by
    have h0 : Q 6 0 = 0 ∧ Q 6 1 = 0 ∧ Q 6 2 = 0 ∧ Q 6 3 = 0 ∧
        Q 6 4 = 0 ∧ Q 6 5 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h0 with ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1, h2, h3, h4, h5, h6]; ring
  have hrow7 : (Q *ᵥ y) 7 = Q 6 7 * y 6 + Q 7 7 * y 7 := by
    have h0 : Q 7 0 = 0 ∧ Q 7 1 = 0 ∧ Q 7 2 = 0 ∧ Q 7 3 = 0 ∧
        Q 7 4 = 0 ∧ Q 7 5 = 0 ∧ Q 7 6 = Q 6 7 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h0 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    rw [h1, h2, h3, h4, h5, h6, h7]; ring
  simp only [dotProduct, Fin.sum_univ_eight]
  rw [hrow0, hrow1, hrow2, hrow3, hrow4, hrow5, hrow6, hrow7]
  ring

/-- Equations `(41a)` and `(42a)` (`main.tex:693-696`): substituting $M \omega^2 = \frac{3 K}{R^2}$
(`(34)`) simplifies $Q_{11}$ (index `(0, 0)`) and $Q_{22}$ (index `(1, 1)`). -/
theorem basicQuadMatrix_diag_reduced
    {M h lam0 ω r0 : ℝ}
    (h34 : M * ω ^ 2 = 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2)
    (α lam1 lam2 : ℝ) :
    let R := suppPoleDist r0 h
    let K := dipoleCouplingK h lam0 r0
    basicQuadMatrix M α h lam0 ω lam1 lam2 r0 0 0 =
      (3 * K / R ^ 2) * ((4 * h ^ 2 - r0 ^ 2) / R ^ 2) ∧
    basicQuadMatrix M α h lam0 ω lam1 lam2 r0 1 1 = 12 * K / R ^ 2 := by
  intro R K
  have hR2 : R ^ 2 = r0 ^ 2 + h ^ 2 := suppPoleDist_sq r0 h
  refine ⟨?_, ?_⟩
  · change 3 * (((h ^ 2 - 4 * r0 ^ 2) / R ^ 2) * (K / R ^ 2) + M * ω ^ 2) =
      (3 * K / R ^ 2) * ((4 * h ^ 2 - r0 ^ 2) / R ^ 2)
    rw [h34]
    by_cases hR0 : R = 0
    · dsimp [R] at hR0
      simp [R, hR0]
    · calc 3 * (((h ^ 2 - 4 * r0 ^ 2) / R ^ 2) * (K / R ^ 2) + 3 * K / R ^ 2)
          = (3 * K / R ^ 2) * ((h ^ 2 - 4 * r0 ^ 2 + 3 * R ^ 2) / R ^ 2) := by
              field_simp [hR0]
        _ = (3 * K / R ^ 2) * ((4 * h ^ 2 - r0 ^ 2) / R ^ 2) := by
              rw [hR2]; ring
  · change 3 * (K / R ^ 2 + M * ω ^ 2) = 12 * K / R ^ 2
    rw [h34]; ring

private lemma hasDerivAt_snd_quad_div_sqrt_cube
    {R : ℝ} (hR : 0 < R) (c0 c1 c2 b1 b2 : ℝ) :
    (∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ
      (fun s : ℝ ↦
        (c0 + c1 * s + c2 * s ^ 2) / Real.sqrt (R ^ 2 + b1 * s + b2 * s ^ 2) ^ 3) t) ∧
    HasDerivAt (deriv (fun t : ℝ ↦
        (c0 + c1 * t + c2 * t ^ 2) / Real.sqrt (R ^ 2 + b1 * t + b2 * t ^ 2) ^ 3))
      ((2 * c2) / R ^ 3 - (3 * c1 * b1 + 3 * c0 * b2) / R ^ 5 +
        (15 * c0 * b1 ^ 2) / (4 * R ^ 7)) 0 := by
  let P : ℝ → ℝ := fun t ↦ c0 + c1 * t + c2 * t ^ 2
  let S : ℝ → ℝ := fun t ↦ R ^ 2 + b1 * t + b2 * t ^ 2
  let g : ℝ → ℝ := fun t ↦ P t / Real.sqrt (S t) ^ 3
  let N1 : ℝ → ℝ := fun t ↦ 2 * (c1 + 2 * c2 * t) * S t - 3 * P t * (b1 + 2 * b2 * t)
  let g1 : ℝ → ℝ := fun t ↦ N1 t / (2 * Real.sqrt (S t) ^ 5)
  have hS_cont : Continuous S := by
    dsimp [S]
    exact (continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))
  have hS0 : 0 < S 0 := by dsimp [S]; nlinarith [sq_pos_of_pos hR]
  have hopen : IsOpen {t : ℝ | 0 < S t} := isOpen_lt continuous_const hS_cont
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (c1 + 2 * c2 * t) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t c0).fun_add ((hasDerivAt_id t).const_mul c1)).fun_add
      ((hasDerivAt_pow 2 t).const_mul c2)
    exact h1.congr_deriv (by ring)
  have hS_deriv : ∀ t : ℝ, HasDerivAt S (b1 + 2 * b2 * t) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (R ^ 2)).fun_add ((hasDerivAt_id t).const_mul b1)).fun_add
      ((hasDerivAt_pow 2 t).const_mul b2)
    exact h1.congr_deriv (by ring)
  have hd_pos_nhds : ∀ t : ℝ, 0 < S t → HasDerivAt g (g1 t) t := fun t ht ↦ by
    have hq_pos : 0 < Real.sqrt (S t) := Real.sqrt_pos.mpr ht
    have hq_ne : Real.sqrt (S t) ≠ 0 := hq_pos.ne'
    have hq_sq : Real.sqrt (S t) ^ 2 = S t := Real.sq_sqrt ht.le
    have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (S s))
        ((b1 + 2 * b2 * t) / (2 * Real.sqrt (S t))) t := by
      refine ((Real.hasDerivAt_sqrt ht.ne').comp t (hS_deriv t)).congr_deriv ?_
      field_simp [hq_ne]
    have hpow3 : HasDerivAt (fun s ↦ Real.sqrt (S s) ^ 3)
        (3 * Real.sqrt (S t) ^ 2 * ((b1 + 2 * b2 * t) / (2 * Real.sqrt (S t)))) t :=
      hsqrt.fun_pow 3
    have hquot := (hP_deriv t).fun_div hpow3 (pow_ne_zero 3 hq_ne)
    refine hquot.congr_deriv ?_
    dsimp [g1, N1]
    calc ((c1 + 2 * c2 * t) * Real.sqrt (S t) ^ 3 -
            P t * (3 * Real.sqrt (S t) ^ 2 * ((b1 + 2 * b2 * t) / (2 * Real.sqrt (S t))))) /
            (Real.sqrt (S t) ^ 3) ^ 2
        = (2 * (c1 + 2 * c2 * t) * Real.sqrt (S t) ^ 2 - 3 * P t * (b1 + 2 * b2 * t)) /
            (2 * Real.sqrt (S t) ^ 5) := by
            field_simp [hq_ne]
      _ = (2 * (c1 + 2 * c2 * t) * S t - 3 * P t * (b1 + 2 * b2 * t)) /
            (2 * Real.sqrt (S t) ^ 5) := by rw [hq_sq]
  have hdiff_ev : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ g t :=
    Filter.eventually_of_mem (hopen.mem_nhds hS0) fun t ht ↦ (hd_pos_nhds t ht).differentiableAt
  have hev : deriv g =ᶠ[nhds 0] g1 :=
    Filter.eventually_of_mem (hopen.mem_nhds hS0) fun t ht ↦ (hd_pos_nhds t ht).deriv
  have hR_ne : R ≠ 0 := hR.ne'
  have hsqrt0 : Real.sqrt (S 0) = R := by
    have h0 : S 0 = R ^ 2 := by dsimp [S]; ring
    rw [h0, Real.sqrt_sq hR.le]
  have hN1_0 : HasDerivAt N1 (4 * c2 * R ^ 2 - c1 * b1 - 6 * c0 * b2) 0 := by
    have hlin1 : HasDerivAt (fun t : ℝ ↦ 2 * (c1 + 2 * c2 * t)) (4 * c2) 0 := by
      refine (((hasDerivAt_const (0 : ℝ) c1).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c2))).const_mul 2).congr_deriv ?_
      ring
    have hlin2 : HasDerivAt (fun t : ℝ ↦ b1 + 2 * b2 * t) (2 * b2) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) b1).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b2))).congr_deriv ?_
      ring
    have hm1 := hlin1.fun_mul (hS_deriv 0)
    have hm2 := ((hP_deriv 0).const_mul 3).fun_mul hlin2
    refine (hm1.fun_sub hm2).congr_deriv ?_
    dsimp [S, P]
    ring
  have hD1_0 : HasDerivAt (fun t : ℝ ↦ 2 * Real.sqrt (S t) ^ 5) (5 * R ^ 3 * b1) 0 := by
    have hsqrt_0 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (S t)) (b1 / (2 * R)) 0 := by
      refine ((Real.hasDerivAt_sqrt hS0.ne').comp 0 (hS_deriv 0)).congr_deriv ?_
      rw [hsqrt0]; field_simp [hR_ne]; ring
    refine ((hsqrt_0.fun_pow 5).const_mul 2).congr_deriv ?_
    rw [hsqrt0]; field_simp [hR_ne]; ring
  have hD1_val : 2 * Real.sqrt (S 0) ^ 5 ≠ 0 := by rw [hsqrt0]; positivity
  have hg1_0 := hN1_0.fun_div hD1_0 hD1_val
  have hfinal : HasDerivAt (deriv g)
      ((2 * c2) / R ^ 3 - (3 * c1 * b1 + 3 * c0 * b2) / R ^ 5 +
        (15 * c0 * b1 ^ 2) / (4 * R ^ 7)) 0 := by
    refine (hg1_0.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hsqrt0]
    dsimp [N1, S, P]
    field_simp [hR_ne]
    ring
  exact ⟨hdiff_ev, hfinal⟩

private lemma snd_fderiv_self_eq_deriv_deriv {m : ℕ}
    {F : (Fin m → ℝ) → ℝ} {u0 : Fin m → ℝ}
    (hF_nhds : ∀ᶠ y in nhds u0, DifferentiableAt ℝ F y)
    (hF2 : ContDiffAt ℝ 2 F u0) (v : Fin m → ℝ) :
    fderiv ℝ (fderiv ℝ F) u0 v v = deriv (deriv (fun t : ℝ ↦ F (u0 + t • v))) 0 := by
  let γ : ℝ → Fin m → ℝ := fun t ↦ u0 + t • v
  have hγ_cont : Continuous γ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = u0 := by simp [γ]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    refine ((hasDerivAt_const t u0).add ((hasDerivAt_id t).smul_const v)).congr_deriv ?_
    simp
  have hev : deriv (fun t : ℝ ↦ F (γ t)) =ᶠ[nhds 0] fun t ↦ fderiv ℝ F (γ t) v := by
    have hmem : {t : ℝ | DifferentiableAt ℝ F (γ t)} ∈ nhds 0 := by
      have hc : ContinuousAt γ 0 := hγ_cont.continuousAt
      rw [ContinuousAt, hγ0] at hc
      exact hc hF_nhds
    refine Filter.eventually_of_mem hmem fun t (ht : DifferentiableAt ℝ F (γ t)) ↦ ?_
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) u0 :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hF'_at : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) u0) (γ 0) := by
    simpa only [hγ0] using hF'_diff.hasFDerivAt
  have heval_clm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ 0) hF'_at
  have h2 := (heval_clm.comp_hasDerivAt 0 (hγ_deriv 0)).congr_of_eventuallyEq hev
  exact h2.deriv.symm

/-- **Exact Hessian Identification Theorem (Subsection 4.5, `(40)-(47)`)**:
When $p_0 = M \omega r_0$, the second Fréchet derivative $d^2\tilde{H}|_{z_e}$ of the efficiency
function `effHamiltonian` evaluated on any pair of allowable variations
`allowableVarMap r0 p0 η` and `allowableVarMap r0 p0 η'` equals the bilinear form of
`basicQuadMatrix`! -/
theorem fderiv_snd_effHamiltonian_allowableVarMap
    {M h r0 : ℝ} (hM : M ≠ 0) (hh : h ≠ 0) (hr0 : 0 < r0)
    (α lam0 ω lam1 lam2 p0 n0 : ℝ) (hp0 : p0 = M * ω * r0)
    (η η' : Fin 8 → ℝ) :
    fderiv ℝ (fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2))
        (suppPoint12 r0 p0 n0) (allowableVarMap r0 p0 η) (allowableVarMap r0 p0 η') =
      η ⬝ᵥ (basicQuadMatrix M α h lam0 ω lam1 lam2 r0 *ᵥ η') := by
  let F := effHamiltonian M α h lam0 ω lam1 lam2
  let ze := suppPoint12 r0 p0 n0
  let E := allowableVarMap r0 p0
  let Q := basicQuadMatrix M α h lam0 ω lam1 lam2 r0
  have hF_nhds : ∀ᶠ y in nhds ze, DifferentiableAt ℝ F y := by
    have hopen : IsOpen {y : Fin 12 → ℝ | AwayFromPoles h (xCoord y)} :=
      (isOpen_awayFromPoles h).preimage xCoord.continuous
    refine Filter.eventually_of_mem
      (hopen.mem_nhds (awayFromPoles_suppPoint12 hh r0 p0 n0)) fun y hy ↦ ?_
    exact (contDiffAt_effHamiltonian M α h lam0 ω lam1 lam2 hy 1).differentiableAt one_ne_zero
  have hF2 : ContDiffAt ℝ 2 F ze :=
    contDiffAt_effHamiltonian M α h lam0 ω lam1 lam2
      (awayFromPoles_suppPoint12 hh r0 p0 n0) 2
  have hdiag : ∀ a : Fin 8 → ℝ,
      fderiv ℝ (fderiv ℝ F) ze (E a) (E a) = a ⬝ᵥ (Q *ᵥ a) := fun a ↦ by
    rw [snd_fderiv_self_eq_deriv_deriv hF_nhds hF2 (E a)]
    let R := suppPoleDist r0 h
    have hR_pos : 0 < R := suppPoleDist_pos (by positivity)
    have hR_ne : R ≠ 0 := hR_pos.ne'
    have hR2 : R ^ 2 = r0 ^ 2 + h ^ 2 := suppPoleDist_sq r0 h
    have hr0_ne : r0 ≠ 0 := hr0.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hratio : p0 / r0 = M * ω := by rw [hp0]; field_simp [hr0_ne]
    let polyRest : ℝ → ℝ := fun t ↦
      (1 / (2 * M)) * (p0 ^ 2 + (-2 * M * ω * p0 * a 0) * t +
          ((M * ω) ^ 2 * (a 0 ^ 2 + a 1 ^ 2) + a 2 ^ 2) * t ^ 2) +
        (α / 2) * (n0 ^ 2 + (a 5 ^ 2 + a 7 ^ 2) * t ^ 2) -
        ω * (r0 * p0 + (p0 * a 0 - M * ω * r0 * a 0) * t -
          M * ω * (a 0 ^ 2 + a 1 ^ 2) * t ^ 2 + n0) +
        (lam1 / 2) * (1 + (a 4 ^ 2 + a 6 ^ 2) * t ^ 2) +
        lam2 * (-n0 + (a 4 * a 5 + a 6 * a 7) * t ^ 2)
    let fPos : ℝ → ℝ := fun t ↦
      (h + (r0 * a 4 - a 3) * t + (a 0 * a 4 + a 1 * a 6) * t ^ 2) /
        Real.sqrt (R ^ 2 + (2 * r0 * a 0 - 2 * h * a 3) * t +
          (a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2) * t ^ 2) ^ 3
    let fNeg : ℝ → ℝ := fun t ↦
      (-h + (r0 * a 4 - a 3) * t + (a 0 * a 4 + a 1 * a 6) * t ^ 2) /
        Real.sqrt (R ^ 2 + (2 * r0 * a 0 + 2 * h * a 3) * t +
          (a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2) * t ^ 2) ^ 3
    have hcurve_eq : (fun t : ℝ ↦ F (ze + t • E a)) =
        fun t ↦ polyRest t + (-(lam0 / (4 * Real.pi)) * (fPos t - fNeg t)) := by
      ext t
      have hx : xCoord (ze + t • E a) = ![r0 + t * a 0, t * a 1, t * a 3] := by
        ext i; fin_cases i <;> simp [ze, E, suppPoint12_def, allowableVarMap_apply, e1_apply]
      have hp : pCoord (ze + t • E a) =
          ![t * (M * ω * a 1), p0 - t * (M * ω * a 0), t * a 2] := by
        ext i; (fin_cases i <;>
          simp [ze, E, suppPoint12_def, allowableVarMap_apply, e2_apply, hratio]); ring
      have hnu : nuCoord (ze + t • E a) = ![t * a 4, t * a 6, -1] := by
        ext i; fin_cases i <;> simp [ze, E, suppPoint12_def, allowableVarMap_apply, e3_apply]
      have hn : nCoord (ze + t • E a) = ![t * a 5, t * a 7, n0] := by
        ext i; fin_cases i <;> simp [ze, E, suppPoint12_def, allowableVarMap_apply, e3_apply]
      have hrad_pos : rRadius (xCoord (ze + t • E a) - h • e3) =
          Real.sqrt (R ^ 2 + (2 * r0 * a 0 - 2 * h * a 3) * t +
            (a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2) * t ^ 2) := by
        rw [rRadius_def, hx]
        congr 1
        simp [dotProduct, Fin.sum_univ_three, e3_apply, hR2]
        ring
      have hrad_neg : rRadius (xCoord (ze + t • E a) - (-h) • e3) =
          Real.sqrt (R ^ 2 + (2 * r0 * a 0 + 2 * h * a 3) * t +
            (a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2) * t ^ 2) := by
        rw [rRadius_def, hx]
        congr 1
        simp [dotProduct, Fin.sum_univ_three, e3_apply, hR2]
        ring
      have hnum_pos : nuCoord (ze + t • E a) ⬝ᵥ (xCoord (ze + t • E a) - h • e3) =
          h + (r0 * a 4 - a 3) * t + (a 0 * a 4 + a 1 * a 6) * t ^ 2 := by
        rw [hx, hnu]
        simp [dotProduct, Fin.sum_univ_three, e3_apply]
        ring
      have hnum_neg : nuCoord (ze + t • E a) ⬝ᵥ (xCoord (ze + t • E a) - (-h) • e3) =
          -h + (r0 * a 4 - a 3) * t + (a 0 * a 4 + a 1 * a 6) * t ^ 2 := by
        rw [hx, hnu]
        simp [dotProduct, Fin.sum_univ_three, e3_apply]
        ring
      dsimp only [F]
      rw [effHamiltonian_def, orbitronHamiltonian_def, kineticEnergy_def, potentialCart_def,
        angularMomZ_def, casimirOne_def, casimirTwo_def,
        hrad_pos, hrad_neg, hnum_pos, hnum_neg, hx, hp, hnu, hn]
      dsimp [polyRest, fPos, fNeg]
      simp [dotProduct, Fin.sum_univ_three]
      ring
    rw [hcurve_eq]
    have hpoly_simp : polyRest = fun t : ℝ ↦
        ((1 / (2 * M)) * p0 ^ 2 + (α / 2) * n0 ^ 2 - ω * (r0 * p0 + n0) +
          lam1 / 2 - lam2 * n0) +
        ((-ω * p0 * a 0 - ω * (p0 * a 0 - M * ω * r0 * a 0)) * t) +
        (((1 / 2) * (3 * M * ω ^ 2 * (a 0 ^ 2 + a 1 ^ 2) + (1 / M) * a 2 ^ 2 +
          α * (a 5 ^ 2 + a 7 ^ 2) + lam1 * (a 4 ^ 2 + a 6 ^ 2) +
          2 * lam2 * (a 4 * a 5 + a 6 * a 7))) * t ^ 2) := by
      ext t; dsimp [polyRest]; field_simp [hM]; ring
    let c0_poly := (1 / (2 * M)) * p0 ^ 2 + (α / 2) * n0 ^ 2 - ω * (r0 * p0 + n0) +
      lam1 / 2 - lam2 * n0
    let c1_poly := -ω * p0 * a 0 - ω * (p0 * a 0 - M * ω * r0 * a 0)
    let c2_poly := (1 / 2 : ℝ) * (3 * M * ω ^ 2 * (a 0 ^ 2 + a 1 ^ 2) + (1 / M) * a 2 ^ 2 +
      α * (a 5 ^ 2 + a 7 ^ 2) + lam1 * (a 4 ^ 2 + a 6 ^ 2) +
      2 * lam2 * (a 4 * a 5 + a 6 * a 7))
    have hpoly_d1 : deriv polyRest = fun t : ℝ ↦ c1_poly + 2 * c2_poly * t := by
      ext t
      have hd : HasDerivAt polyRest (c1_poly + 2 * c2_poly * t) t := by
        rw [hpoly_simp]
        refine (((hasDerivAt_const t c0_poly).fun_add
          ((hasDerivAt_id t).const_mul c1_poly)).fun_add
          ((hasDerivAt_pow 2 t).const_mul c2_poly)).congr_deriv ?_
        ring
      exact hd.deriv
    have hpoly_d2 : HasDerivAt (deriv polyRest) (2 * c2_poly) 0 := by
      rw [hpoly_d1]
      refine ((hasDerivAt_const (0 : ℝ) c1_poly).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c2_poly))).congr_deriv ?_
      ring
    have hd_pos := hasDerivAt_snd_quad_div_sqrt_cube hR_pos
      h (r0 * a 4 - a 3) (a 0 * a 4 + a 1 * a 6)
      (2 * r0 * a 0 - 2 * h * a 3) (a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2)
    have hd_neg := hasDerivAt_snd_quad_div_sqrt_cube hR_pos
      (-h) (r0 * a 4 - a 3) (a 0 * a 4 + a 1 * a 6)
      (2 * r0 * a 0 + 2 * h * a 3) (a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2)
    have hd1_ev : deriv (fun t : ℝ ↦ polyRest t + (-(lam0 / (4 * Real.pi)) * (fPos t - fNeg t)))
        =ᶠ[nhds 0]
        fun t ↦ deriv polyRest t +
          (-(lam0 / (4 * Real.pi)) * (deriv fPos t - deriv fNeg t)) := by
      refine (hd_pos.1.and hd_neg.1).mono fun t ⟨hdp, hdn⟩ ↦ ?_
      have hdpoly : DifferentiableAt ℝ polyRest t := by
        rw [hpoly_simp]
        exact ((differentiableAt_const _).fun_add
          (differentiableAt_id.const_mul _)).fun_add ((differentiableAt_id.pow 2).const_mul _)
      have h1 := hdpoly.hasDerivAt.add ((hdp.hasDerivAt.sub hdn.hasDerivAt).const_mul
        (-(lam0 / (4 * Real.pi))))
      exact h1.deriv
    let valPos : ℝ :=
      2 * (a 0 * a 4 + a 1 * a 6) / R ^ 3 -
        (3 * (r0 * a 4 - a 3) * (2 * r0 * a 0 - 2 * h * a 3) +
          3 * h * (a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2)) / R ^ 5 +
        15 * h * (2 * r0 * a 0 - 2 * h * a 3) ^ 2 / (4 * R ^ 7)
    let valNeg : ℝ :=
      2 * (a 0 * a 4 + a 1 * a 6) / R ^ 3 -
        (3 * (r0 * a 4 - a 3) * (2 * r0 * a 0 + 2 * h * a 3) +
          3 * (-h) * (a 0 ^ 2 + a 1 ^ 2 + a 3 ^ 2)) / R ^ 5 +
        15 * (-h) * (2 * r0 * a 0 + 2 * h * a 3) ^ 2 / (4 * R ^ 7)
    have hd2_total : HasDerivAt
        (deriv (fun t : ℝ ↦ polyRest t + (-(lam0 / (4 * Real.pi)) * (fPos t - fNeg t))))
        (2 * c2_poly + (-(lam0 / (4 * Real.pi)) * (valPos - valNeg))) 0 :=
      (hpoly_d2.add ((hd_pos.2.sub hd_neg.2).const_mul
        (-(lam0 / (4 * Real.pi))))).congr_of_eventuallyEq hd1_ev
    rw [hd2_total.deriv]
    have hdiff_vp_vn : valPos - valNeg =
        (-6 * h * (h ^ 2 - 4 * r0 ^ 2) * a 0 ^ 2 -
          6 * h * R ^ 2 * a 1 ^ 2 -
          6 * h * (3 * r0 ^ 2 - 2 * h ^ 2) * a 3 ^ 2 +
          12 * h * r0 * R ^ 2 * a 3 * a 4) / R ^ 7 := by
      dsimp only [valPos, valNeg]
      calc _
          = (6 * h * ((2 * r0 * a 4 - 3 * a 3) * a 3 - (a 0 ^ 2 + a 1 ^ 2)) * R ^ 2 +
              30 * h * (r0 ^ 2 * a 0 ^ 2 + h ^ 2 * a 3 ^ 2)) / R ^ 7 := by
                field_simp [hR_ne]; ring
        _ = (-6 * h * (h ^ 2 - 4 * r0 ^ 2) * a 0 ^ 2 -
              6 * h * R ^ 2 * a 1 ^ 2 -
              6 * h * (3 * r0 ^ 2 - 2 * h ^ 2) * a 3 ^ 2 +
              12 * h * r0 * R ^ 2 * a 3 * a 4) / R ^ 7 := by
                congr 1; rw [hR2]; ring
    rw [hdiff_vp_vn]
    dsimp only [Q]
    rw [basicQuadMatrix_dotProduct_mulVec]
    rcases basicQuadMatrix_entries M α h lam0 ω lam1 lam2 r0 with
      ⟨hq00, hq11, hq22, hq33, hq34, hq44, hq45, hq55, hq66, hq67, hq77⟩
    rw [hq00, hq11, hq22, hq33, hq34, hq44, hq45, hq55, hq66, hq67, hq77]
    dsimp only [c2_poly, R] at hR_ne ⊢
    rw [dipoleCouplingK_def]
    field_simp [hR_ne, hpi_ne, hM]
    ring
  -- Polarize `hdiag` using symmetry of both `fderiv ℝ (fderiv ℝ F) ze` and `Q`
  have h1 := hdiag (η + η')
  have h2 := hdiag η
  have h3 := hdiag η'
  have hsymm1 : fderiv ℝ (fderiv ℝ F) ze (E η') (E η) =
      fderiv ℝ (fderiv ℝ F) ze (E η) (E η') :=
    (hF2.isSymmSndFDerivAt (by simp)).eq (E η') (E η)
  have hbilin1 : fderiv ℝ (fderiv ℝ F) ze (E (η + η')) (E (η + η')) =
      fderiv ℝ (fderiv ℝ F) ze (E η) (E η) +
        2 * fderiv ℝ (fderiv ℝ F) ze (E η) (E η') +
        fderiv ℝ (fderiv ℝ F) ze (E η') (E η') := by
    simp only [map_add, add_apply, hsymm1]
    ring
  have hsymmQ : η' ⬝ᵥ (Q *ᵥ η) = η ⬝ᵥ (Q *ᵥ η') := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_basicQuadMatrix M α h lam0 ω lam1 lam2 r0).eq, dotProduct_comm]
  have hbilin2 : (η + η') ⬝ᵥ (Q *ᵥ (η + η')) =
      η ⬝ᵥ (Q *ᵥ η) + 2 * (η ⬝ᵥ (Q *ᵥ η')) + η' ⬝ᵥ (Q *ᵥ η') := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymmQ]
    ring
  linarith

/-! ### Subsection 4.6: Positive-definiteness conditions `(48)-(58)` -/

/-- The $3 \times 3$ submatrix `(50)` (`main.tex:722-727`) on $(\delta x_3, \delta\nu_1,
\delta n_1)$. -/
@[expose] noncomputable def basicSubMatrix3
    (M α h lam0 ω lam1 lam2 r0 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).submatrix ![3, 4, 5] ![3, 4, 5]

/-- The $2 \times 2$ submatrix `(51)` (`main.tex:729-733`) on $(\delta\nu_2, \delta n_2)$. -/
@[expose] noncomputable def basicSubMatrix2
    (M α h lam0 ω lam1 lam2 r0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).submatrix ![6, 7] ![6, 7]

/-- Equations `(48)-(49)` (`main.tex:707-717`): under `(34)`, positivity of $Q_{11}$ and $Q_{33}$
is equivalent to the geometric radius window $\sqrt{2/3} < \frac{r_0}{h} < 2$. -/
theorem geom_window_iff_diag_pos
    {M h lam0 ω r0 : ℝ} (hh : 0 < h) (hlam0 : 0 < lam0) (hr0 : 0 < r0)
    (h34 : M * ω ^ 2 = 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2)
    (α lam1 lam2 : ℝ) :
    let Q := basicQuadMatrix M α h lam0 ω lam1 lam2 r0
    (0 < Q 0 0 ∧ 0 < Q 3 3) ↔ (Real.sqrt (2 / 3) < r0 / h ∧ r0 / h < 2) := by
  intro Q
  have hK : 0 < dipoleCouplingK h lam0 r0 := dipoleCouplingK_pos hh hlam0 r0
  have hR : 0 < suppPoleDist r0 h := suppPoleDist_pos (by positivity)
  have hq00 := (basicQuadMatrix_diag_reduced h34 α lam1 lam2).1
  have hq33 : Q 3 3 = ((3 * r0 ^ 2 - 2 * h ^ 2) / suppPoleDist r0 h ^ 2) *
      (3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2) := rfl
  have hpref : 0 < 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2 := by positivity
  have hR2 : 0 < suppPoleDist r0 h ^ 2 := by positivity
  have h1_iff : 0 < Q 0 0 ↔ r0 / h < 2 := by
    rw [show Q 0 0 = _ from hq00, mul_pos_iff_of_pos_left hpref, div_pos_iff_of_pos_right hR2]
    constructor
    · intro hlt
      rw [div_lt_iff₀ hh]
      nlinarith
    · intro hlt
      rw [div_lt_iff₀ hh] at hlt
      nlinarith
  have h3_iff : 0 < Q 3 3 ↔ Real.sqrt (2 / 3) < r0 / h := by
    rw [hq33, mul_pos_iff_of_pos_right hpref, div_pos_iff_of_pos_right hR2,
      Real.sqrt_lt' (div_pos hr0 hh), div_pow,
      div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos hh)]
    constructor <;> intro hgt <;> linarith
  rw [h1_iff, h3_iff, and_comm]

theorem det_basicSubMatrix2_eq_entries (M α h lam0 ω lam1 lam2 r0 : ℝ) :
    let Q := basicQuadMatrix M α h lam0 ω lam1 lam2 r0
    (basicSubMatrix2 M α h lam0 ω lam1 lam2 r0).det = Q 6 6 * Q 7 7 - Q 6 7 ^ 2 := by
  intro Q
  rw [Matrix.det_fin_two]
  have h : basicSubMatrix2 M α h lam0 ω lam1 lam2 r0 0 0 = Q 6 6 ∧
      basicSubMatrix2 M α h lam0 ω lam1 lam2 r0 0 1 = Q 6 7 ∧
      basicSubMatrix2 M α h lam0 ω lam1 lam2 r0 1 0 = Q 6 7 ∧
      basicSubMatrix2 M α h lam0 ω lam1 lam2 r0 1 1 = Q 7 7 := ⟨rfl, rfl, rfl, rfl⟩
  rcases h with ⟨h00, h01, h10, h11⟩
  rw [h00, h01, h10, h11]
  ring

theorem det_basicSubMatrix3_eq_entries (M α h lam0 ω lam1 lam2 r0 : ℝ) :
    let Q := basicQuadMatrix M α h lam0 ω lam1 lam2 r0
    (basicSubMatrix3 M α h lam0 ω lam1 lam2 r0).det =
      Q 3 3 * Q 4 4 * Q 5 5 - Q 3 3 * Q 4 5 ^ 2 - Q 5 5 * Q 3 4 ^ 2 := by
  intro Q
  rw [Matrix.det_fin_three]
  have h : basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 0 0 = Q 3 3 ∧
      basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 0 1 = Q 3 4 ∧
      basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 0 2 = 0 ∧
      basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 1 0 = Q 3 4 ∧
      basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 1 1 = Q 4 4 ∧
      basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 1 2 = Q 4 5 ∧
      basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 2 0 = 0 ∧
      basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 2 1 = Q 4 5 ∧
      basicSubMatrix3 M α h lam0 ω lam1 lam2 r0 2 2 = Q 5 5 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases h with ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

/-- Equations `(52)` and `(54)` (`main.tex:738-750`, `L798`): explicit determinant identities for
`basicSubMatrix2` and `basicSubMatrix3` at the Lagrange multipliers `(32)`. -/
theorem det_basicSubMatrices_eq
    (M α h lam0 ω r0 n0 : ℝ) :
    let K := dipoleCouplingK h lam0 r0
    let R := suppPoleDist r0 h
    let lam2 := α * n0 - ω
    let lam1 := K + n0 * lam2
    (basicSubMatrix2 M α h lam0 ω lam1 lam2 r0).det = α * K + ω * (α * n0 - ω) ∧
    (basicSubMatrix3 M α h lam0 ω lam1 lam2 r0).det =
      (3 * K / R ^ 4) * ((3 * r0 ^ 2 - 2 * h ^ 2) * ω * (α * n0 - ω) - 2 * α * K * h ^ 2) := by
  intro K R lam2 lam1
  rcases basicQuadMatrix_entries M α h lam0 ω lam1 lam2 r0 with
    ⟨_, _, _, hq33, hq34, hq44, hq45, hq55, hq66, hq67, hq77⟩
  refine ⟨?_, ?_⟩
  · rw [det_basicSubMatrix2_eq_entries, hq66, hq67, hq77]
    dsimp only [lam1, lam2, K]
    ring
  · rw [det_basicSubMatrix3_eq_entries, hq33, hq34, hq44, hq45, hq55]
    dsimp only [lam1, lam2, K, R]
    by_cases hR_ne : suppPoleDist r0 h = 0
    · simp [hR_ne]
    · field_simp [hR_ne]; ring

/-- **Main Positive-Definiteness Theorem (Subsection 4.6, `(58)`)**:
Under physical parameters ($M > 0, \alpha > 0, h > 0, r_0 > 0, \lambda_0 > 0$) and the relative
equilibrium Lagrange-multiplier relations `(32)-(34)`, the $8 \times 8$ basic quadratic form
matrix `basicQuadMatrix` is positive definite (`Matrix.PosDef`) if and only if `(58)` holds:
$$\sqrt{\frac{2}{3}} < \frac{r_0}{h} < 2 \qquad \text{and} \qquad
\frac{\omega}{\alpha}(\alpha n_0 - \omega) > \frac{K}{\frac{3}{2}(r_0/h)^2 - 1}.$$ -/
theorem posDef_basicQuadMatrix_iff
    {M α h lam0 ω r0 n0 : ℝ}
    (hM : 0 < M) (hα : 0 < α) (hh : 0 < h) (hlam0 : 0 < lam0) (hr0 : 0 < r0)
    (h34 : M * ω ^ 2 = 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2) :
    let K := dipoleCouplingK h lam0 r0
    let lam2 := α * n0 - ω
    let lam1 := K + n0 * lam2
    (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef ↔
      ((Real.sqrt (2 / 3) < r0 / h ∧ r0 / h < 2) ∧
        (ω / α) * (α * n0 - ω) > K / ((3 / 2) * (r0 / h) ^ 2 - 1)) := by
  intro K lam2 lam1
  let Q := basicQuadMatrix M α h lam0 ω lam1 lam2 r0
  let R := suppPoleDist r0 h
  have hK : 0 < K := dipoleCouplingK_pos hh hlam0 r0
  have hR : 0 < R := suppPoleDist_pos (by positivity)
  have hq_red := basicQuadMatrix_diag_reduced h34 α lam1 lam2
  have hdet := det_basicSubMatrices_eq M α h lam0 ω r0 n0
  have hdet3_val := det_basicSubMatrix3_eq_entries M α h lam0 ω lam1 lam2 r0
  have hdet2_val := det_basicSubMatrix2_eq_entries M α h lam0 ω lam1 lam2 r0
  have hspin_equiv : ∀ (h3r : 0 < 3 * r0 ^ 2 - 2 * h ^ 2),
      ((ω / α) * (α * n0 - ω) > K / ((3 / 2) * (r0 / h) ^ 2 - 1)) ↔
        0 < (3 * r0 ^ 2 - 2 * h ^ 2) * ω * (α * n0 - ω) - 2 * α * K * h ^ 2 := fun h3r ↦ by
    have hden_eq : (3 / 2 : ℝ) * (r0 / h) ^ 2 - 1 = (3 * r0 ^ 2 - 2 * h ^ 2) / (2 * h ^ 2) := by
      field_simp [hh.ne']
    have hden_pos : 0 < (3 / 2 : ℝ) * (r0 / h) ^ 2 - 1 := by rw [hden_eq]; positivity
    rw [gt_iff_lt, div_lt_iff₀ hden_pos, hden_eq]
    have hmul_iff : K < ω / α * (α * n0 - ω) * ((3 * r0 ^ 2 - 2 * h ^ 2) / (2 * h ^ 2)) ↔
        K * (2 * α * h ^ 2) <
          (ω / α * (α * n0 - ω) * ((3 * r0 ^ 2 - 2 * h ^ 2) / (2 * h ^ 2))) *
            (2 * α * h ^ 2) :=
      (mul_lt_mul_iff_left₀ (by positivity : 0 < 2 * α * h ^ 2)).symm
    rw [hmul_iff]
    have hrhs_simp : (ω / α * (α * n0 - ω) * ((3 * r0 ^ 2 - 2 * h ^ 2) / (2 * h ^ 2))) *
        (2 * α * h ^ 2) = (3 * r0 ^ 2 - 2 * h ^ 2) * ω * (α * n0 - ω) := by
      field_simp [hα.ne', hh.ne']
    rw [hrhs_simp]
    constructor <;> intro hlt <;> linarith
  constructor
  · intro hPD
    have hq0 : 0 < Q 0 0 := hPD.diag_pos (i := 0)
    have hq3 : 0 < Q 3 3 := hPD.diag_pos (i := 3)
    have hgeom : Real.sqrt (2 / 3) < r0 / h ∧ r0 / h < 2 :=
      (geom_window_iff_diag_pos hh hlam0 hr0 h34 α lam1 lam2).mp ⟨hq0, hq3⟩
    have h3r : 0 < 3 * r0 ^ 2 - 2 * h ^ 2 := by
      have hq3_def : Q 3 3 = ((3 * r0 ^ 2 - 2 * h ^ 2) / R ^ 2) * (3 * K / R ^ 2) := rfl
      rw [hq3_def] at hq3
      have hp : 0 < 3 * K / R ^ 2 := by positivity
      have hd : 0 < (3 * r0 ^ 2 - 2 * h ^ 2) / R ^ 2 := (mul_pos_iff_of_pos_right hp).mp hq3
      exact (div_pos_iff_of_pos_right (sq_pos_of_pos hR)).mp hd
    let v : Fin 8 → ℝ := ![0, 0, 0, -(Q 3 4 * Q 5 5), Q 3 3 * Q 5 5, -(Q 3 3 * Q 4 5), 0, 0]
    have hq55 : Q 5 5 = α := rfl
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hv4 : v 4 = 0 := congrFun hv0 4
      have hpos4 : 0 < Q 3 3 * Q 5 5 := by rw [hq55]; exact mul_pos hq3 hα
      exact hpos4.ne' hv4
    have hv_pos : 0 < star v ⬝ᵥ (Q *ᵥ v) := hPD.dotProduct_mulVec_pos hv_ne
    have hv_eval : star v ⬝ᵥ (Q *ᵥ v) =
        (Q 3 3 * Q 5 5) * (Q 3 3 * Q 4 4 * Q 5 5 - Q 3 3 * Q 4 5 ^ 2 - Q 5 5 * Q 3 4 ^ 2) := by
      rw [star_trivial]
      dsimp only [Q]
      rw [basicQuadMatrix_dotProduct_mulVec]
      have hv_c : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = -(Q 3 4 * Q 5 5) ∧
          v 4 = Q 3 3 * Q 5 5 ∧ v 5 = -(Q 3 3 * Q 4 5) ∧ v 6 = 0 ∧ v 7 = 0 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases hv_c with ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7⟩
      rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
      dsimp only [Q]
      ring
    rw [hv_eval, ← hdet3_val, hdet.2] at hv_pos
    have hfac_pos : 0 < (Q 3 3 * Q 5 5) * (3 * K / R ^ 4) := by
      rw [hq55]; positivity
    have hcore : 0 < (3 * r0 ^ 2 - 2 * h ^ 2) * ω * (α * n0 - ω) - 2 * α * K * h ^ 2 := by
      have hm : 0 < ((Q 3 3 * Q 5 5) * (3 * K / R ^ 4)) *
          ((3 * r0 ^ 2 - 2 * h ^ 2) * ω * (α * n0 - ω) - 2 * α * K * h ^ 2) := by
        linarith
      exact (mul_pos_iff_of_pos_left hfac_pos).mp hm
    exact ⟨hgeom, (hspin_equiv h3r).mpr hcore⟩
  · rintro ⟨hgeom, hspin⟩
    have hdiag_pos := (geom_window_iff_diag_pos hh hlam0 hr0 h34 α lam1 lam2).mpr hgeom
    have hq0 : 0 < Q 0 0 := hdiag_pos.1
    have hq3 : 0 < Q 3 3 := hdiag_pos.2
    have hq1 : 0 < Q 1 1 := by
      change 0 < basicQuadMatrix M α h lam0 ω lam1 lam2 r0 1 1
      rw [hq_red.2]; positivity
    have hq2 : 0 < Q 2 2 := by
      change 0 < 1 / M; positivity
    have hq5 : 0 < Q 5 5 := hα
    have hq7 : 0 < Q 7 7 := hα
    have h3r : 0 < 3 * r0 ^ 2 - 2 * h ^ 2 := by
      have hq3_def : Q 3 3 = ((3 * r0 ^ 2 - 2 * h ^ 2) / R ^ 2) * (3 * K / R ^ 2) := rfl
      rw [hq3_def] at hq3
      have hp : 0 < 3 * K / R ^ 2 := by positivity
      have hd := (mul_pos_iff_of_pos_right hp).mp hq3
      exact (div_pos_iff_of_pos_right (sq_pos_of_pos hR)).mp hd
    have hcore : 0 < (3 * r0 ^ 2 - 2 * h ^ 2) * ω * (α * n0 - ω) - 2 * α * K * h ^ 2 :=
      (hspin_equiv h3r).mp hspin
    have hdet3_pos : 0 < Q 3 3 * Q 4 4 * Q 5 5 - Q 3 3 * Q 4 5 ^ 2 - Q 5 5 * Q 3 4 ^ 2 := by
      rw [← hdet3_val, hdet.2]
      positivity
    have hdet2_pos : 0 < Q 6 6 * Q 7 7 - Q 6 7 ^ 2 := by
      have hω_prod : 0 < ω * (α * n0 - ω) := by
        have hpos2 : 0 < 2 * α * K * h ^ 2 := by positivity
        have hprod3 : 0 < (3 * r0 ^ 2 - 2 * h ^ 2) * (ω * (α * n0 - ω)) := by linarith
        exact (mul_pos_iff_of_pos_left h3r).mp hprod3
      rw [← hdet2_val, hdet.1]
      positivity
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_basicQuadMatrix M α h lam0 ω lam1 lam2 r0) fun x hx ↦ ?_
    have hsos : star x ⬝ᵥ (Q *ᵥ x) =
        Q 0 0 * x 0 ^ 2 + Q 1 1 * x 1 ^ 2 + Q 2 2 * x 2 ^ 2 +
        Q 3 3 * (x 3 + (Q 3 4 / Q 3 3) * x 4) ^ 2 +
        Q 5 5 * (x 5 + (Q 4 5 / Q 5 5) * x 4) ^ 2 +
        ((Q 3 3 * Q 4 4 * Q 5 5 - Q 3 3 * Q 4 5 ^ 2 - Q 5 5 * Q 3 4 ^ 2) /
          (Q 3 3 * Q 5 5)) * x 4 ^ 2 +
        Q 7 7 * (x 7 + (Q 6 7 / Q 7 7) * x 6) ^ 2 +
        ((Q 6 6 * Q 7 7 - Q 6 7 ^ 2) / Q 7 7) * x 6 ^ 2 := by
      rw [star_trivial]
      dsimp only [Q]
      rw [basicQuadMatrix_dotProduct_mulVec]
      dsimp only [Q] at hq3 hq5 hq7
      have hq3_ne : basicQuadMatrix M α h lam0 ω lam1 lam2 r0 3 3 ≠ 0 := hq3.ne'
      have hq5_ne : basicQuadMatrix M α h lam0 ω lam1 lam2 r0 5 5 ≠ 0 := hq5.ne'
      have hq7_ne : basicQuadMatrix M α h lam0 ω lam1 lam2 r0 7 7 ≠ 0 := hq7.ne'
      field_simp [hq3_ne, hq5_ne, hq7_ne]
      ring
    rw [hsos]
    have hc4 : 0 < (Q 3 3 * Q 4 4 * Q 5 5 - Q 3 3 * Q 4 5 ^ 2 - Q 5 5 * Q 3 4 ^ 2) /
        (Q 3 3 * Q 5 5) := div_pos hdet3_pos (mul_pos hq3 hq5)
    have hc6 : 0 < (Q 6 6 * Q 7 7 - Q 6 7 ^ 2) / Q 7 7 := div_pos hdet2_pos hq7
    have hnonneg :
        0 ≤ Q 0 0 * x 0 ^ 2 ∧
        0 ≤ Q 1 1 * x 1 ^ 2 ∧
        0 ≤ Q 2 2 * x 2 ^ 2 ∧
        0 ≤ Q 3 3 * (x 3 + (Q 3 4 / Q 3 3) * x 4) ^ 2 ∧
        0 ≤ Q 5 5 * (x 5 + (Q 4 5 / Q 5 5) * x 4) ^ 2 ∧
        0 ≤ ((Q 3 3 * Q 4 4 * Q 5 5 - Q 3 3 * Q 4 5 ^ 2 - Q 5 5 * Q 3 4 ^ 2) /
          (Q 3 3 * Q 5 5)) * x 4 ^ 2 ∧
        0 ≤ Q 7 7 * (x 7 + (Q 6 7 / Q 7 7) * x 6) ^ 2 ∧
        0 ≤ ((Q 6 6 * Q 7 7 - Q 6 7 ^ 2) / Q 7 7) * x 6 ^ 2 :=
      ⟨by positivity, by positivity, by positivity, by positivity,
        by positivity, by positivity, by positivity, by positivity⟩
    by_contra! hle
    have hz0 : Q 0 0 * x 0 ^ 2 = 0 := by linarith
    have hz1 : Q 1 1 * x 1 ^ 2 = 0 := by linarith
    have hz2 : Q 2 2 * x 2 ^ 2 = 0 := by linarith
    have hz3 : Q 3 3 * (x 3 + (Q 3 4 / Q 3 3) * x 4) ^ 2 = 0 := by linarith
    have hz5 : Q 5 5 * (x 5 + (Q 4 5 / Q 5 5) * x 4) ^ 2 = 0 := by linarith
    have hz4 : ((Q 3 3 * Q 4 4 * Q 5 5 - Q 3 3 * Q 4 5 ^ 2 - Q 5 5 * Q 3 4 ^ 2) /
        (Q 3 3 * Q 5 5)) * x 4 ^ 2 = 0 := by linarith
    have hz7 : Q 7 7 * (x 7 + (Q 6 7 / Q 7 7) * x 6) ^ 2 = 0 := by linarith
    have hz6 : ((Q 6 6 * Q 7 7 - Q 6 7 ^ 2) / Q 7 7) * x 6 ^ 2 = 0 := by linarith
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz0).resolve_left hq0.ne')
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_left hq1.ne')
    have hx2 : x 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_left hq2.ne')
    have hx4 : x 4 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz4).resolve_left hc4.ne')
    have hx6 : x 6 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz6).resolve_left hc6.ne')
    have hx3 : x 3 = 0 := by
      have hsq := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_left hq3.ne')
      rw [hx4, mul_zero, add_zero] at hsq; exact hsq
    have hx5 : x 5 = 0 := by
      have hsq := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz5).resolve_left hq5.ne')
      rw [hx4, mul_zero, add_zero] at hsq; exact hsq
    have hx7 : x 7 = 0 := by
      have hsq := sq_eq_zero_iff.mp ((mul_eq_zero.mp hz7).resolve_left hq7.ne')
      rw [hx6, mul_zero, add_zero] at hsq; exact hsq
    apply hx
    ext m
    fin_cases m <;> assumption

/-- Subsection 4.6 (`L808-809`): under `(58)` and $\omega > 0$, both $\lambda_2 = \alpha n_0 -
\omega > 0$ and $\lambda_1 = Q_{55} = Q_{66} > 0$ hold automatically. -/
theorem multipliers_pos_of_stability_cond
    {α h lam0 ω r0 n0 : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hlam0 : 0 < lam0) (hω : 0 < ω)
    (hgeom1 : Real.sqrt (2 / 3) < r0 / h)
    (hspin : (ω / α) * (α * n0 - ω) > dipoleCouplingK h lam0 r0 / ((3 / 2) * (r0 / h) ^ 2 - 1)) :
    0 < α * n0 - ω ∧
    0 < dipoleCouplingK h lam0 r0 + n0 * (α * n0 - ω) := by
  have hK : 0 < dipoleCouplingK h lam0 r0 := dipoleCouplingK_pos hh hlam0 r0
  have hr0_div_pos : 0 < r0 / h := (Real.sqrt_pos.mpr (by norm_num)).trans hgeom1
  have hsq_gt : 2 / 3 < (r0 / h) ^ 2 := (Real.sqrt_lt' hr0_div_pos).mp hgeom1
  have hden_pos : 0 < (3 / 2 : ℝ) * (r0 / h) ^ 2 - 1 := by linarith
  have hrhs_pos : 0 < dipoleCouplingK h lam0 r0 / ((3 / 2) * (r0 / h) ^ 2 - 1) :=
    div_pos hK hden_pos
  have hprod : 0 < (ω / α) * (α * n0 - ω) := hrhs_pos.trans hspin
  have hlam2 : 0 < α * n0 - ω := (mul_pos_iff_of_pos_left (div_pos hω hα)).mp hprod
  have hn0_pos : 0 < n0 := by
    have hαn0 : 0 < α * n0 := by linarith
    exact (mul_pos_iff_of_pos_left hα).mp hαn0
  exact ⟨hlam2, by positivity⟩

/-! ### Subsection 4.7 (`(59)-(60)`) and Section 5 (`Numeral simulation`) -/

/-- Geometrical factor $\frac{1}{3} \frac{1 + (h / r_0)^2}{\frac{3}{2}(r_0 / h)^2 - 1}$ multiplying
the orbital angular momentum $L_z|_{z_e} = \omega M r_0^2$ in `(60)` (`main.tex:842-858`). -/
@[expose] noncomputable def spinGeomFactor (r0 h : ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((1 + (h / r0) ^ 2) / ((3 / 2) * (r0 / h) ^ 2 - 1))

theorem spinGeomFactor_at_one {h : ℝ} (hh : h ≠ 0) :
    spinGeomFactor h h = 4 / 3 := by
  rw [spinGeomFactor, div_self hh]
  norm_num

theorem spinGeomFactor_at_three_halves {h : ℝ} (hh : h ≠ 0) :
    spinGeomFactor ((3 / 2) * h) h = 104 / 513 := by
  rw [spinGeomFactor]
  field_simp [hh]
  norm_num

/-- Equation `(60)` (`main.tex:842-845`): for $\omega > 0$ and $\sqrt{2/3} < r_0 / h$, the dynamic
stability condition in `(58)-(59)` is equivalent to the explicit lower bound on $n_0$. -/
theorem spin_bound_iff
    {M α h lam0 ω r0 n0 : ℝ}
    (hα : 0 < α) (hh : 0 < h) (hr0 : 0 < r0) (hω : 0 < ω)
    (h34 : M * ω ^ 2 = 3 * dipoleCouplingK h lam0 r0 / suppPoleDist r0 h ^ 2)
    (hgeom1 : Real.sqrt (2 / 3) < r0 / h) :
    ((ω / α) * (α * n0 - ω) > dipoleCouplingK h lam0 r0 / ((3 / 2) * (r0 / h) ^ 2 - 1)) ↔
      n0 > ω / α + spinGeomFactor r0 h * (ω * M * r0 ^ 2) := by
  have hr0_div_pos : 0 < r0 / h := (Real.sqrt_pos.mpr (by norm_num)).trans hgeom1
  have hsq_gt : 2 / 3 < (r0 / h) ^ 2 := (Real.sqrt_lt' hr0_div_pos).mp hgeom1
  have hden_pos : 0 < (3 / 2 : ℝ) * (r0 / h) ^ 2 - 1 := by linarith
  have hR2 : suppPoleDist r0 h ^ 2 = r0 ^ 2 + h ^ 2 := suppPoleDist_sq r0 h
  have hK_eq : dipoleCouplingK h lam0 r0 = (1 / 3) * M * ω ^ 2 * (r0 ^ 2 + h ^ 2) := by
    have hR_pos : 0 < r0 ^ 2 + h ^ 2 := by positivity
    rw [hR2] at h34
    field_simp [hR_pos.ne'] at h34
    linarith
  have hrhs_eq : dipoleCouplingK h lam0 r0 / ((3 / 2) * (r0 / h) ^ 2 - 1) =
      ω * (spinGeomFactor r0 h * (ω * M * r0 ^ 2)) := by
    rw [hK_eq, spinGeomFactor]
    field_simp [hr0.ne', hden_pos.ne']
  have hlhs_eq : (ω / α) * (α * n0 - ω) = ω * (n0 - ω / α) := by
    field_simp [hα.ne']
  rw [hlhs_eq, hrhs_eq, gt_iff_lt, gt_iff_lt, mul_lt_mul_iff_right₀ hω]
  constructor <;> intro hlt <;> linarith

/-- Section 5 (`Numeral simulation`, `main.tex:880-894`): concrete physically realizable Nd-Fe-B
permanent magnet parameters ($2h = 0.1\,\text{m}$, $r_0 = 1.5 h = 0.075\,\text{m}$, disk diameter
$d = 0.014\,\text{m}$, height $l = 0.006\,\text{m}$, density
$\rho = 7.4 \times 10^3\,\text{kg/m}^3$, $\kappa = 17.6\,\text{A}\cdot\text{m}$,
$\mu = 0.18\,\text{A}\cdot\text{m}^2$, $\mu_0 = 4\pi \times 10^{-7}$) jointly satisfying all
equilibrium and positive-definiteness conditions `(32)`, `(34)`, `(58)`, and `(60)`. -/
theorem exists_ndfeb_orbitron_parameters :
    let h : ℝ := 1 / 20
    let r0 : ℝ := 3 / 40
    let d : ℝ := 14 / 1000
    let l : ℝ := 6 / 1000
    let rho : ℝ := 7400
    let M : ℝ := rho * Real.pi * (d / 2) ^ 2 * l
    let Iperp : ℝ := M * (3 * (d / 2) ^ 2 + l ^ 2) / 12
    let α : ℝ := 1 / Iperp
    let μ₀ : ℝ := 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ)
    let κ : ℝ := 176 / 10
    let μ : ℝ := 18 / 100
    let lam0 : ℝ := μ₀ * κ * μ
    ∃ (ω p0 n0 lam1 lam2 : ℝ),
      0 < M ∧ 0 < α ∧ 0 < h ∧ 0 < lam0 ∧ 0 < r0 ∧ 0 < ω ∧
      r0 = (3 / 2) * h ∧
      fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0 ∧
      (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef ∧
      n0 > ω / α + spinGeomFactor r0 h * (ω * M * r0 ^ 2) := by
  intro h r0 d l rho M Iperp α μ₀ κ μ lam0
  have hh : 0 < h := by norm_num [h]
  have hr0 : 0 < r0 := by norm_num [r0]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM : 0 < M := by dsimp [M, rho, d, l]; positivity
  have hIperp : 0 < Iperp := by dsimp [Iperp, d, l]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hlam0 : 0 < lam0 := by dsimp [lam0, μ₀, κ, μ]; positivity
  let R := suppPoleDist r0 h
  let K := dipoleCouplingK h lam0 r0
  have hR : 0 < R := suppPoleDist_pos (by positivity)
  have hK : 0 < K := dipoleCouplingK_pos hh hlam0 r0
  let ω := Real.sqrt (3 * K / (M * R ^ 2))
  have hω : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have h34 : M * ω ^ 2 = 3 * K / R ^ 2 := by
    have hsq : ω ^ 2 = 3 * K / (M * R ^ 2) := Real.sq_sqrt (by positivity)
    rw [hsq]
    field_simp [hM.ne', hR.ne']
  let p0 := M * ω * r0
  let n0 := ω / α + spinGeomFactor r0 h * (ω * M * r0 ^ 2) + 1
  let lam2 := α * n0 - ω
  let lam1 := K + n0 * lam2
  have hn0_gt : n0 > ω / α + spinGeomFactor r0 h * (ω * M * r0 ^ 2) := by
    dsimp [n0]; linarith
  have hratio : r0 = (3 / 2) * h := by norm_num [r0, h]
  have hgeom : Real.sqrt (2 / 3) < r0 / h ∧ r0 / h < 2 := by
    have hrdiv : r0 / h = 3 / 2 := by norm_num [r0, h]
    rw [hrdiv]
    refine ⟨?_, by norm_num⟩
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hspin : (ω / α) * (α * n0 - ω) > K / ((3 / 2) * (r0 / h) ^ 2 - 1) :=
    (spin_bound_iff hα hh hr0 hω h34 hgeom.1).mpr hn0_gt
  have hPD : (basicQuadMatrix M α h lam0 ω lam1 lam2 r0).PosDef :=
    (posDef_basicQuadMatrix_iff hM hα hh hlam0 hr0 h34).mpr ⟨hgeom, hspin⟩
  have hcrit : fderiv ℝ (effHamiltonian M α h lam0 ω lam1 lam2) (suppPoint12 r0 p0 n0) = 0 := by
    refine (fderiv_effHamiltonian_eq_zero_iff hM.ne' hh.ne' hr0 α lam0 ω lam1 lam2 p0 n0).mpr
      ⟨?_, ?_, rfl, rfl⟩
    · dsimp [p0]; field_simp [hM.ne']
    · dsimp [p0]
      calc ω * (M * ω * r0) = (M * ω ^ 2) * r0 := by ring
        _ = (3 * K / R ^ 2) * r0 := by rw [h34]
        _ = 3 * K * r0 / R ^ 2 := by ring
  exact ⟨ω, p0, n0, lam1, lam2, hM, hα, hh, hlam0, hr0, hω, hratio, hcrit, hPD, hn0_gt⟩

end

end Papers.arxiv_1205_4203
