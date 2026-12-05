module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingfei Pan, Kun Wang, "About the bound of
   the C* exponential length", arXiv:1212.6809, https://arxiv.org/abs/1212.6809. Public domain
   dedication under CC-PDDC (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.ExponentialLength
public import PaperLib.Topology.Circle.Bruschlinsky
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_1212_6809.Defs

import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Exponential Length of Linear-Phase Unitaries in $C([0,1], \mathbb{C})$ (Lemma `ex0`)

Formalizes Lemma `\label{ex0}` of Qingfei Pan and Kun Wang,
*About the bound of the $C^*$ exponential length* (`arXiv:1212.6809`), together with the
continuous phase-lift arc-length lower bound and the endpoint-perturbation lower bound used in
the matrix and inductive-limit counterexamples.

## Main declarations

- `circlePathToUnitaryFun`: bridge from `C([0,1], U(C([0,1], ℂ)))` to `C([0,1] × [0,1], Circle)`.
- `hasPhaseLift_unitIntervalProd`, `exists_phaseLift_circlePath`,
  `exists_phaseLift_unitIntervalProd_zero_origin`, `phaseLift_zero_left_eq_zero`,
  `exists_phaseLift_circlePath_of_source_one`, `exists_int_phaseLift_one_left`:
  existence and normalization of continuous real phase lifts on `[0,1] × [0,1]`.
- `max_sub_le_unitaryPathLength_of_phaseLift`: phase-variation lower bound
  `ENNReal.ofReal |θ (1, t) - θ (0, t)| ≤ CStarAlgebra.unitaryPathLength γ` for any continuous
  unitary path `γ` and any continuous phase lift `θ`.
- `expLength_expLinearUnitary_le_max`, `exists_expLength_expLinearUnitary_eq_max`,
  `expLength_expLinearUnitary_eq_iInf_max`, `expLinearUnitary_cel_formula`,
  `expLength_expLinearUnitary_eq_abs`: exact formula for `cel(t ↦ exp(i t α))`
  (Lemma `\label{ex0}`).
- `le_unitaryPathLength_of_endpoints_near_expLinearUnitary_arccos`,
  `le_unitaryPathLength_of_endpoints_near_expLinearUnitary`,
  `le_unitaryPathLength_of_endpoints_le_expLinearUnitary`:
  endpoint-perturbation lower bounds for unitary paths starting near `1` and ending near
  `expLinearUnitary α`.

## Source correspondence

`main.tex` (`arXiv:1212.6809`, lines 126--139):
- Section 2, Lemma `\label{ex0}` (lines 126--139): `expLinearUnitary_cel_formula`,
  `expLength_expLinearUnitary_eq_abs`.
- Phase lifting and arc-length lower bound (lines 128--134): `circlePathToUnitaryFun`,
  `exists_phaseLift_circlePath_of_source_one`, `max_sub_le_unitaryPathLength_of_phaseLift`.
- Perturbed endpoint lower bound (used at lines 402--403 and 517--518):
  `le_unitaryPathLength_of_endpoints_near_expLinearUnitary`,
  `le_unitaryPathLength_of_endpoints_le_expLinearUnitary`.
-/

public section
noncomputable section

open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_1212_6809

/-! ### Section 1: Continuous Square-to-Circle Bridge -/

section CircleBridge

/-- Every unitary element of `C(X, ℂ)` takes pointwise values of modulus `1`. -/
lemma norm_eval_eq_one_of_mem_unitary {X : Type*} [TopologicalSpace X]
    (u : unitary C(X, ℂ)) (x : X) : ‖(u : C(X, ℂ)) x‖ = 1 := by
  have h1 : star ((u : C(X, ℂ)) x) * (u : C(X, ℂ)) x = 1 := by
    have hmul := congrArg (fun f : C(X, ℂ) ↦ f x) u.2.1
    simpa only [ContinuousMap.mul_apply, ContinuousMap.star_apply,
      ContinuousMap.one_apply] using hmul
  have hsq : ‖(u : C(X, ℂ)) x‖ ^ 2 = 1 := by
    have hnorm := congrArg norm h1
    simpa [norm_mul, norm_star, sq] using hnorm
  nlinarith [norm_nonneg ((u : C(X, ℂ)) x)]

/-- Bridge viewing a continuous path `γ : C(unitInterval, unitary C(unitInterval, ℂ))` as a
continuous map `[0, 1] × [0, 1] → Circle` given by `(s, t) ↦ (γ s : C(unitInterval, ℂ)) t`. -/
def circlePathToUnitaryFun (γ : C(unitInterval, unitary C(unitInterval, ℂ))) :
    C(unitInterval × unitInterval, Circle) where
  toFun p :=
    ⟨(γ p.1 : C(unitInterval, ℂ)) p.2,
      mem_sphere_zero_iff_norm.mpr (norm_eval_eq_one_of_mem_unitary (γ p.1) p.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_eval.comp
      ((continuous_subtype_val.comp γ.continuous).prodMap continuous_id)

/-- Definitional unfolding of `circlePathToUnitaryFun`. -/
lemma circlePathToUnitaryFun_def (γ : C(unitInterval, unitary C(unitInterval, ℂ))) :
    circlePathToUnitaryFun γ =
      { toFun := fun p ↦
          ⟨(γ p.1 : C(unitInterval, ℂ)) p.2,
            mem_sphere_zero_iff_norm.mpr (norm_eval_eq_one_of_mem_unitary (γ p.1) p.2)⟩
        continuous_toFun := Continuous.subtype_mk
          (continuous_eval.comp
            ((continuous_subtype_val.comp γ.continuous).prodMap continuous_id)) _ } := by rfl

@[simp]
lemma coe_circlePathToUnitaryFun_apply (γ : C(unitInterval, unitary C(unitInterval, ℂ)))
    (s t : unitInterval) :
    (circlePathToUnitaryFun γ (s, t) : ℂ) = (γ s : C(unitInterval, ℂ)) t := by rfl

lemma coe_expLinearUnitary_eq_circleExp (α : ℝ) (t : unitInterval) :
    ((expLinearUnitary α : C(unitInterval, ℂ)) t) = (Circle.exp (α * (t : ℝ)) : ℂ) := by
  rw [expLinearUnitary_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

lemma circlePathToUnitaryFun_zero_left_of_eq_one
    {γ : C(unitInterval, unitary C(unitInterval, ℂ))} (hγ0 : γ 0 = 1) (t : unitInterval) :
    circlePathToUnitaryFun γ (0, t) = 1 := by
  ext
  simp [hγ0]

lemma circlePathToUnitaryFun_one_left_of_eq_expLinearUnitary
    {γ : C(unitInterval, unitary C(unitInterval, ℂ))} {α : ℝ} (hγ1 : γ 1 = expLinearUnitary α)
    (t : unitInterval) :
    circlePathToUnitaryFun γ (1, t) = Circle.exp (α * (t : ℝ)) := by
  ext
  rw [coe_circlePathToUnitaryFun_apply, hγ1, coe_expLinearUnitary_eq_circleExp]

end CircleBridge

/-! ### Section 2: Continuous Phase Lifts on `[0,1] × [0,1]` -/

section PhaseLift

/-- Every continuous map `[0, 1] × [0, 1] → Circle` admits a continuous real phase lift. -/
theorem hasPhaseLift_unitIntervalProd (f : C(unitInterval × unitInterval, Circle)) :
    f.HasPhaseLift := by
  let _ : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  exact ContinuousMap.hasPhaseLift_iff_nullhomotopic.mpr
    (by simpa using (id_nullhomotopic (unitInterval × unitInterval)).comp_right f)

/-- Every continuous path `γ : C(unitInterval, unitary C(unitInterval, ℂ))` admits a continuous
real phase lift `θ : C(unitInterval × unitInterval, ℝ)`. -/
theorem exists_phaseLift_circlePath (γ : C(unitInterval, unitary C(unitInterval, ℂ))) :
    ∃ θ : C(unitInterval × unitInterval, ℝ),
      ∀ s t : unitInterval, Circle.exp (θ (s, t)) = circlePathToUnitaryFun γ (s, t) := by
  obtain ⟨θ, hθ⟩ := ContinuousMap.hasPhaseLift_iff.mp
    (hasPhaseLift_unitIntervalProd (circlePathToUnitaryFun γ))
  exact ⟨θ, fun s t ↦ hθ (s, t)⟩

/-- Any continuous map `f : C([0, 1] × [0, 1], Circle)` sending `(0, 0)` to `1` admits a
continuous real phase lift `θ` normalized by `θ (0, 0) = 0`. -/
theorem exists_phaseLift_unitIntervalProd_zero_origin
    (f : C(unitInterval × unitInterval, Circle)) (hf0 : f (0, 0) = 1) :
    ∃ θ : C(unitInterval × unitInterval, ℝ),
      θ (0, 0) = 0 ∧ ∀ s t : unitInterval, Circle.exp (θ (s, t)) = f (s, t) := by
  obtain ⟨θ, hθ⟩ := ContinuousMap.hasPhaseLift_iff.mp (hasPhaseLift_unitIntervalProd f)
  have hexp0 : Circle.exp (θ (0, 0)) = 1 := (hθ (0, 0)).trans hf0
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexp0
  refine ⟨θ - ContinuousMap.const _ (m * (2 * Real.pi)), ?_, fun s t ↦ ?_⟩
  · simp [hm]
  · simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, Circle.exp_sub,
      Circle.exp_int_mul_two_pi, div_one]
    exact hθ (s, t)

/-- If a phase lift `θ` of `γ` vanishes at `(0, 0)` and `γ 0 = 1`, then `θ (0, t) = 0` for all
`t : unitInterval`. -/
lemma phaseLift_zero_left_eq_zero {γ : C(unitInterval, unitary C(unitInterval, ℂ))}
    {θ : C(unitInterval × unitInterval, ℝ)}
    (hθ : ∀ s t : unitInterval, Circle.exp (θ (s, t)) = circlePathToUnitaryFun γ (s, t))
    (hγ0 : γ 0 = 1) (hθ00 : θ (0, 0) = 0) (t : unitInterval) :
    θ (0, t) = 0 := by
  let φ : C(unitInterval, ℝ) :=
    θ.comp ((ContinuousMap.const unitInterval 0).prodMk (ContinuousMap.id unitInterval))
  have h1 : Circle.exp.comp φ = 1 := by
    ext u
    simp [φ, hθ 0 u, hγ0]
  have h0 : Circle.exp.comp (0 : C(unitInterval, ℝ)) = 1 := by
    ext u
    simp
  obtain ⟨m, hm⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq h1 h0
  have hm0 : (m : ℝ) = 0 := by
    have hlat0 := hm 0
    have hφ0 : φ 0 = 0 := by simpa [φ] using hθ00
    rw [hφ0, ContinuousMap.zero_apply, zero_add] at hlat0
    exact (mul_eq_zero.mp hlat0.symm).resolve_left Real.two_pi_pos.ne'
  have ht := hm t
  rw [ContinuousMap.zero_apply, hm0, mul_zero, add_zero] at ht
  exact ht

/-- Any continuous unitary path `γ` starting at `1` admits a continuous real phase lift `θ`
satisfying `θ (0, t) = 0` for all `t : unitInterval`. -/
theorem exists_phaseLift_circlePath_of_source_one
    {γ : C(unitInterval, unitary C(unitInterval, ℂ))} (hγ0 : γ 0 = 1) :
    ∃ θ : C(unitInterval × unitInterval, ℝ),
      (∀ t : unitInterval, θ (0, t) = 0) ∧
        ∀ s t : unitInterval, Circle.exp (θ (s, t)) = circlePathToUnitaryFun γ (s, t) := by
  have hf0 : circlePathToUnitaryFun γ (0, 0) = 1 :=
    circlePathToUnitaryFun_zero_left_of_eq_one hγ0 0
  obtain ⟨θ, hθ00, hθ⟩ :=
    exists_phaseLift_unitIntervalProd_zero_origin (circlePathToUnitaryFun γ) hf0
  exact ⟨θ, fun t ↦ phaseLift_zero_left_eq_zero hθ hγ0 hθ00 t, hθ⟩

/-- If `γ 1 = expLinearUnitary α` and `θ` is a continuous phase lift of `γ`, then there is an
integer `k : ℤ` such that `θ (1, t) = α * (t : ℝ) - 2 * (k : ℝ) * Real.pi` for all
`t : unitInterval`. -/
lemma exists_int_phaseLift_one_left {γ : C(unitInterval, unitary C(unitInterval, ℂ))}
    {θ : C(unitInterval × unitInterval, ℝ)} {α : ℝ}
    (hθ : ∀ s t : unitInterval, Circle.exp (θ (s, t)) = circlePathToUnitaryFun γ (s, t))
    (hγ1 : γ 1 = expLinearUnitary α) :
    ∃ k : ℤ, ∀ t : unitInterval, θ (1, t) = α * (t : ℝ) - 2 * (k : ℝ) * Real.pi := by
  let φ : C(unitInterval, ℝ) :=
    θ.comp ((ContinuousMap.const unitInterval 1).prodMk (ContinuousMap.id unitInterval))
  let ψ : C(unitInterval, ℝ) :=
    { toFun := fun t ↦ α * (t : ℝ)
      continuous_toFun := continuous_const.mul continuous_subtype_val }
  have h1 : Circle.exp.comp φ = Circle.exp.comp ψ := by
    ext t
    have heq := (hθ 1 t).trans (circlePathToUnitaryFun_one_left_of_eq_expLinearUnitary hγ1 t)
    simpa [φ, ψ] using congrArg (fun z : Circle ↦ (z : ℂ)) heq
  obtain ⟨m, hm⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq h1 rfl
  refine ⟨-m, fun t ↦ ?_⟩
  have ht := hm t
  change θ (1, t) = α * (t : ℝ) + 2 * Real.pi * (m : ℝ) at ht
  rw [ht, Int.cast_neg]
  ring

end PhaseLift

/-! ### Section 3: Phase-Lift Lower Bound for `unitaryPathLength` -/

section PhaseVariation

private lemma abs_le_mul_abs_sin {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ, |z| < δ → |z| ≤ (1 + ε) * |Real.sin z| := by
  let δ : ℝ := min 1 (ε / (1 + ε))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  set u : ℝ := |z|
  have hu_nonneg : 0 ≤ u := abs_nonneg z
  have hsin_eq : |Real.sin z| = |Real.sin u| := by
    rcases le_total 0 z with hz0 | hz0
    · simp [u, abs_of_nonneg hz0]
    · simp [u, abs_of_nonpos hz0, Real.sin_neg]
  rw [hsin_eq]
  rcases eq_or_lt_of_le hu_nonneg with hu0 | hu_pos
  · simp [← hu0]
  · have hu_lt1 : u < 1 := lt_of_lt_of_le hz (min_le_left _ _)
    have hu_lt_fac : u < ε / (1 + ε) := lt_of_lt_of_le hz (min_le_right _ _)
    have hsq_le : u ^ 2 / 6 ≤ ε / (1 + ε) := by nlinarith
    have hinv : 1 / (1 + ε) = 1 - ε / (1 + ε) := by
      field_simp
      ring
    have hfac : 1 / (1 + ε) ≤ 1 - u ^ 2 / 6 := by linarith
    have hmul : u * (1 / (1 + ε)) ≤ u * (1 - u ^ 2 / 6) :=
      mul_le_mul_of_nonneg_left hfac hu_pos.le
    have hsin_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu_pos
    have hdiv_le : u / (1 + ε) ≤ Real.sin u := by
      have h1 : u * (1 - u ^ 2 / 6) = u - u ^ 3 / 6 := by ring
      have h2 : u * (1 / (1 + ε)) = u / (1 + ε) := by ring
      linarith
    have hsin_pos : 0 < Real.sin u := lt_of_lt_of_le (div_pos hu_pos (by linarith)) hdiv_le
    rw [abs_of_pos hsin_pos]
    linarith [(div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε)).mp hdiv_le]

private lemma abs_sub_le_mul_norm_circleExp_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x y : ℝ, |x - y| < δ →
        |x - y| ≤ (1 + ε) * ‖(Circle.exp x : ℂ) - (Circle.exp y : ℂ)‖ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := abs_le_mul_abs_sin hε
  refine ⟨δ, hδ_pos, fun x y hxy ↦ ?_⟩
  have hnorm_eq : ‖(Circle.exp x : ℂ) - (Circle.exp y : ℂ)‖ =
      ‖(Circle.exp (x - y) : ℂ) - 1‖ := by
    have hmul : (Circle.exp (x - y) : ℂ) * (Circle.exp y : ℂ) = (Circle.exp x : ℂ) := by
      rw [← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel]
    calc
      ‖(Circle.exp x : ℂ) - (Circle.exp y : ℂ)‖
        = ‖((Circle.exp (x - y) : ℂ) - 1) * (Circle.exp y : ℂ)‖ := by
            rw [sub_mul, one_mul, hmul]
      _ = ‖(Circle.exp (x - y) : ℂ) - 1‖ * ‖(Circle.exp y : ℂ)‖ := norm_mul _ _
      _ = ‖(Circle.exp (x - y) : ℂ) - 1‖ := by rw [Circle.norm_coe, mul_one]
  have him_le : |Real.sin (x - y)| ≤ ‖(Circle.exp (x - y) : ℂ) - 1‖ := by
    have him : ((Circle.exp (x - y) : ℂ) - 1).im = Real.sin (x - y) := by
      rw [Complex.sub_im, Complex.one_im, sub_zero, Circle.coe_exp, Complex.exp_mul_I,
        Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    exact him ▸ Complex.abs_im_le_norm _
  rw [hnorm_eq]
  exact (hδ (x - y) hxy).trans (mul_le_mul_of_nonneg_left him_le (by linarith))

private lemma ofReal_abs_sub_le_mul_unitaryPathLength
    (γ : C(unitInterval, unitary C(unitInterval, ℂ)))
    {θ : C(unitInterval × unitInterval, ℝ)}
    (hθ : ∀ s t : unitInterval, Circle.exp (θ (s, t)) = circlePathToUnitaryFun γ (s, t))
    (t : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal |θ (1, t) - θ (0, t)| ≤
      ENNReal.ofReal (1 + ε) * CStarAlgebra.unitaryPathLength γ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := abs_sub_le_mul_norm_circleExp_sub hε
  have huc : UniformContinuous θ := CompactSpace.uniformContinuous_of_continuous θ.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨r, hr_pos, hr⟩ := huc δ hδ_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / r)
  have hN_real_pos : (0 : ℝ) < N := lt_trans (div_pos zero_lt_one hr_pos) hN_gt
  have hinv_lt_r : (1 : ℝ) / N < r := by
    rw [div_lt_iff₀ hN_real_pos]
    have h1 := (div_lt_iff₀ hr_pos).mp hN_gt
    linarith
  let pt : ℕ → ℝ := fun k ↦ min ((k : ℝ) / N) 1
  have hpt_mem : ∀ k, pt k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨le_min (div_nonneg (Nat.cast_nonneg k) hN_real_pos.le) zero_le_one, min_le_right _ _⟩
  have hpt_mono : Monotone pt := fun i j hij ↦
    min_le_min_right 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN_real_pos.le)
  let tI : ℕ → unitInterval := fun k ↦ ⟨pt k, hpt_mem k⟩
  have h0 : tI 0 = 0 := by ext; simp [tI, pt]
  have hN : tI N = 1 := by ext; simp [tI, pt, div_self hN_real_pos.ne']
  have hstep : ∀ k ∈ Finset.range N,
      |θ (tI (k + 1), t) - θ (tI k, t)| ≤
        (1 + ε) * ‖(γ (tI (k + 1)) : C(unitInterval, ℂ)) - (γ (tI k) : C(unitInterval, ℂ))‖ := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hdist : dist (tI (k + 1), t) (tI k, t) < r := by
      have hk1 : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hN_real_pos]
        exact_mod_cast Nat.succ_le_of_lt hk
      have hk0 : (k : ℝ) / N ≤ 1 := by
        rw [div_le_one hN_real_pos]
        exact_mod_cast hk.le
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      simp only [tI, pt, min_eq_left hk1, min_eq_left hk0]
      have hsub : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by
        push_cast
        ring
      rw [hsub, abs_of_pos (div_pos zero_lt_one hN_real_pos)]
      exact hinv_lt_r
    have hθ_lt : |θ (tI (k + 1), t) - θ (tI k, t)| < δ := by
      simpa only [Real.dist_eq] using hr hdist
    have hangle := hδ (θ (tI (k + 1), t)) (θ (tI k, t)) hθ_lt
    have hexp_eq :
        (Circle.exp (θ (tI (k + 1), t)) : ℂ) - (Circle.exp (θ (tI k, t)) : ℂ) =
          ((γ (tI (k + 1)) : C(unitInterval, ℂ)) - (γ (tI k) : C(unitInterval, ℂ))) t := by
      rw [hθ (tI (k + 1)) t, hθ (tI k) t, coe_circlePathToUnitaryFun_apply,
        coe_circlePathToUnitaryFun_apply, ContinuousMap.sub_apply]
    have hnorm_le :
        ‖(Circle.exp (θ (tI (k + 1), t)) : ℂ) - (Circle.exp (θ (tI k, t)) : ℂ)‖ ≤
          ‖(γ (tI (k + 1)) : C(unitInterval, ℂ)) - (γ (tI k) : C(unitInterval, ℂ))‖ := by
      rw [hexp_eq]
      exact ContinuousMap.norm_coe_le_norm _ t
    exact hangle.trans (mul_le_mul_of_nonneg_left hnorm_le (by linarith))
  have htel : θ (1, t) - θ (0, t) =
      ∑ k ∈ Finset.range N, (θ (tI (k + 1), t) - θ (tI k, t)) := by
    rw [Finset.sum_range_sub (fun k ↦ θ (tI k, t)), hN, h0]
  have hsum_real : |θ (1, t) - θ (0, t)| ≤
      (1 + ε) * ∑ k ∈ Finset.range N,
        ‖(γ (tI (k + 1)) : C(unitInterval, ℂ)) - (γ (tI k) : C(unitInterval, ℂ))‖ := by
    calc
      |θ (1, t) - θ (0, t)|
        = |∑ k ∈ Finset.range N, (θ (tI (k + 1), t) - θ (tI k, t))| := by rw [htel]
      _ ≤ ∑ k ∈ Finset.range N, |θ (tI (k + 1), t) - θ (tI k, t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N,
            (1 + ε) * ‖(γ (tI (k + 1)) : C(unitInterval, ℂ)) - (γ (tI k) : C(unitInterval, ℂ))‖ :=
          Finset.sum_le_sum hstep
      _ = (1 + ε) * ∑ k ∈ Finset.range N,
            ‖(γ (tI (k + 1)) : C(unitInterval, ℂ)) - (γ (tI k) : C(unitInterval, ℂ))‖ :=
          (Finset.mul_sum _ _ _).symm
  have hsum_enn : ENNReal.ofReal |θ (1, t) - θ (0, t)| ≤
      ENNReal.ofReal (1 + ε) *
        ∑ k ∈ Finset.range N,
          edist (γ (tI (k + 1)) : C(unitInterval, ℂ)) (γ (tI k) : C(unitInterval, ℂ)) := by
    refine (ENNReal.ofReal_le_ofReal hsum_real).trans ?_
    rw [ENNReal.ofReal_mul (by linarith),
      ENNReal.ofReal_sum_of_nonneg (s := Finset.range N) (fun _ _ ↦ norm_nonneg _)]
    gcongr with k
    rw [edist_dist, dist_eq_norm]
  refine hsum_enn.trans (mul_le_mul_right ?_ _)
  rw [CStarAlgebra.unitaryPathLength_def]
  have hvar := eVariationOn.sum_le
    (f := fun s : ℝ ↦ (γ (Set.projIcc 0 1 zero_le_one s) : C(unitInterval, ℂ)))
    (s := Set.Icc 0 1) (n := N) hpt_mono hpt_mem
  refine le_trans ?_ hvar
  refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h1 : Set.projIcc 0 1 zero_le_one (pt (i + 1)) = tI (i + 1) :=
    Set.projIcc_of_mem zero_le_one (hpt_mem (i + 1))
  have h0' : Set.projIcc 0 1 zero_le_one (pt i) = tI i :=
    Set.projIcc_of_mem zero_le_one (hpt_mem i)
  rw [h1, h0']

/-- For any continuous path `γ : C(unitInterval, unitary C(unitInterval, ℂ))` and any continuous
real phase lift `θ` of `γ` (with no smoothness assumption on `γ` or `θ`), the endpoint phase
difference at any `t ∈ [0, 1]` is bounded above by the arc length `unitaryPathLength γ`. -/
theorem max_sub_le_unitaryPathLength_of_phaseLift
    (γ : C(unitInterval, unitary C(unitInterval, ℂ)))
    {θ : C(unitInterval × unitInterval, ℝ)}
    (hθ : ∀ s t : unitInterval, Circle.exp (θ (s, t)) = circlePathToUnitaryFun γ (s, t))
    (t : unitInterval) :
    ENNReal.ofReal |θ (1, t) - θ (0, t)| ≤ CStarAlgebra.unitaryPathLength γ := by
  rcases eq_or_lt_of_le (le_top : CStarAlgebra.unitaryPathLength γ ≤ ⊤) with htop | hfin
  · exact htop ▸ le_top
  · set L : ℝ := (CStarAlgebra.unitaryPathLength γ).toReal
    have hL_eq : ENNReal.ofReal L = CStarAlgebra.unitaryPathLength γ :=
      ENNReal.ofReal_toReal hfin.ne
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hreal : |θ (1, t) - θ (0, t)| ≤ L := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε : ℝ := δ / (L + 1)
      have hε : 0 < ε := div_pos hδ (by linarith)
      have hle := ofReal_abs_sub_le_mul_unitaryPathLength γ hθ t hε
      rw [← hL_eq, ← ENNReal.ofReal_mul (by linarith),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hL_nn)] at hle
      have hmul : ε * L ≤ δ := by
        have h1 : ε * (L + 1) = δ := div_mul_cancel₀ _ (by linarith)
        nlinarith
      linarith
    rw [← hL_eq]
    exact ENNReal.ofReal_le_ofReal hreal

end PhaseVariation

/-! ### Section 4: Proof of Lemma `\label{ex0}` -/

section LemmaEx0

private def affinePhaseSelfAdjoint (α : ℝ) (k : ℤ) : selfAdjoint C(unitInterval, ℂ) :=
  ⟨{ toFun := fun t ↦ (((α * (t : ℝ) - 2 * (k : ℝ) * Real.pi : ℝ) : ℂ))
     continuous_toFun :=
       Complex.continuous_ofReal.comp
         ((continuous_const.mul continuous_subtype_val).sub continuous_const) },
   by
     rw [selfAdjoint.mem_iff]
     ext t
     simp⟩

@[simp]
private lemma affinePhaseSelfAdjoint_apply (α : ℝ) (k : ℤ) (t : unitInterval) :
    (affinePhaseSelfAdjoint α k : C(unitInterval, ℂ)) t =
      (((α * (t : ℝ) - 2 * (k : ℝ) * Real.pi : ℝ) : ℂ)) := rfl

private lemma expUnitary_affinePhaseSelfAdjoint (α : ℝ) (k : ℤ) :
    selfAdjoint.expUnitary (affinePhaseSelfAdjoint α k) = expLinearUnitary α := by
  ext t
  have heval :
      ((selfAdjoint.expUnitary (affinePhaseSelfAdjoint α k) : C(unitInterval, ℂ)) t) =
        NormedSpace.exp
          (Complex.I • ((affinePhaseSelfAdjoint α k : C(unitInterval, ℂ)) t)) := by
    let ev : C(unitInterval, ℂ) →⋆ₐ[ℂ] ℂ := ContinuousMap.evalStarAlgHom ℂ ℂ t
    have hcont : Continuous ev := continuous_eval_const t
    let +nondep : NormedAlgebra ℚ C(unitInterval, ℂ) := .restrictScalars ℚ ℂ _
    have h := NormedSpace.map_exp ev hcont (Complex.I • (affinePhaseSelfAdjoint α k : _))
    simpa [ev, selfAdjoint.expUnitary] using h
  rw [heval, affinePhaseSelfAdjoint_apply, expLinearUnitary_apply, ← Complex.exp_eq_exp_ℂ,
    smul_eq_mul, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-k, ?_⟩
  push_cast
  ring

private lemma abs_affine_sub_le_max (α : ℝ) (k : ℤ) (t : unitInterval) :
    |α * (t : ℝ) - 2 * (k : ℝ) * Real.pi| ≤
      max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi| := by
  set M : ℝ := max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi|
  have hM0 : |0 - 2 * (k : ℝ) * Real.pi| ≤ M := le_max_left _ _
  have hM1 : |α - 2 * (k : ℝ) * Real.pi| ≤ M := le_max_right _ _
  have hcomb : α * (t : ℝ) - 2 * (k : ℝ) * Real.pi =
      (1 - (t : ℝ)) * (0 - 2 * (k : ℝ) * Real.pi) +
        (t : ℝ) * (α - 2 * (k : ℝ) * Real.pi) := by
    ring
  rw [hcomb]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  calc
    |(1 - (t : ℝ)) * (0 - 2 * (k : ℝ) * Real.pi) +
        (t : ℝ) * (α - 2 * (k : ℝ) * Real.pi)|
      ≤ |(1 - (t : ℝ)) * (0 - 2 * (k : ℝ) * Real.pi)| +
          |(t : ℝ) * (α - 2 * (k : ℝ) * Real.pi)| := abs_add_le _ _
    _ = (1 - (t : ℝ)) * |0 - 2 * (k : ℝ) * Real.pi| +
          (t : ℝ) * |α - 2 * (k : ℝ) * Real.pi| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
    _ ≤ (1 - (t : ℝ)) * M + (t : ℝ) * M := by gcongr
    _ = M := by ring

private lemma norm_affinePhaseSelfAdjoint (α : ℝ) (k : ℤ) :
    ‖(affinePhaseSelfAdjoint α k : C(unitInterval, ℂ))‖ =
      max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi| := by
  set M : ℝ := max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ hM_nn]
    intro t
    rw [affinePhaseSelfAdjoint_apply, Complex.norm_real, Real.norm_eq_abs]
    exact abs_affine_sub_le_max α k t
  · refine max_le ?_ ?_
    · have h0 := ContinuousMap.norm_coe_le_norm
        (affinePhaseSelfAdjoint α k : C(unitInterval, ℂ)) 0
      rwa [affinePhaseSelfAdjoint_apply, Set.Icc.coe_zero, mul_zero,
        Complex.norm_real, Real.norm_eq_abs] at h0
    · have h1 := ContinuousMap.norm_coe_le_norm
        (affinePhaseSelfAdjoint α k : C(unitInterval, ℂ)) 1
      rwa [affinePhaseSelfAdjoint_apply, Set.Icc.coe_one, mul_one,
        Complex.norm_real, Real.norm_eq_abs] at h1

private lemma iSup_abs_affine_sub_eq_max (α : ℝ) (k : ℤ) :
    (⨆ t : unitInterval, |α * (t : ℝ) - 2 * (k : ℝ) * Real.pi|) =
      max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi| := by
  set M : ℝ := max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi|
  have hbdd : BddAbove (Set.range fun t : unitInterval ↦ |α * (t : ℝ) - 2 * (k : ℝ) * Real.pi|) :=
    ⟨M, by rintro _ ⟨t, rfl⟩; exact abs_affine_sub_le_max α k t⟩
  refine le_antisymm (ciSup_le fun t ↦ abs_affine_sub_le_max α k t) (max_le ?_ ?_)
  · have h0 := le_ciSup hbdd 0
    simpa using h0
  · have h1 := le_ciSup hbdd 1
    simpa using h1

/-- Upper bound for `cel(expLinearUnitary α)` witnessed by `t ↦ α * t - 2 * k * π` and the
unitary exponential path `s ↦ exp(i * s * (α * t - 2 * k * π))`. -/
theorem expLength_expLinearUnitary_le_max (α : ℝ) (k : ℤ) :
    CStarAlgebra.expLength ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩ ≤
      max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi| := by
  have hle := CStarAlgebra.expLength_expUnitary_le (affinePhaseSelfAdjoint α k)
  have hu :
      (⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩ :
          Subgroup.pathComponentOne (unitary C(unitInterval, ℂ))) =
        ⟨selfAdjoint.expUnitary (affinePhaseSelfAdjoint α k),
          selfAdjoint.joined_one_expUnitary _⟩ :=
    Subtype.ext (expUnitary_affinePhaseSelfAdjoint α k).symm
  rw [hu]
  exact hle.trans_eq (norm_affinePhaseSelfAdjoint α k)

/-- Explicit witness path `v_s(t) = exp(i * s * (α * t - 2 * k * π))` from `1` to
`expLinearUnitary α` with arc length at most `max |0 - 2kπ| |α - 2kπ|`. -/
theorem exists_path_expLinearUnitary_unitaryPathLength_le (α : ℝ) (k : ℤ) :
    ∃ γ : Path (1 : unitary C(unitInterval, ℂ)) (expLinearUnitary α),
      CStarAlgebra.unitaryPathLength γ.toContinuousMap ≤
        ENNReal.ofReal (max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi|) := by
  let γ : Path (1 : unitary C(unitInterval, ℂ)) (expLinearUnitary α) :=
    (selfAdjoint.expUnitaryPathToOne (affinePhaseSelfAdjoint α k)).cast rfl
      (expUnitary_affinePhaseSelfAdjoint α k).symm
  have hcoe : γ.toContinuousMap =
      (selfAdjoint.expUnitaryPathToOne (affinePhaseSelfAdjoint α k)).toContinuousMap := by
    ext t
    rfl
  refine ⟨γ, ?_⟩
  rw [hcoe]
  exact (CStarAlgebra.unitaryPathLength_expUnitaryPathToOne_le
    (affinePhaseSelfAdjoint α k)).trans_eq
    (congrArg ENNReal.ofReal (norm_affinePhaseSelfAdjoint α k))

private lemma exists_min_int_affine_max (α : ℝ) :
    ∃ k₀ : ℤ, ∀ k : ℤ,
      max |0 - 2 * (k₀ : ℝ) * Real.pi| |α - 2 * (k₀ : ℝ) * Real.pi| ≤
        max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi| := by
  let g : ℤ → ℝ := fun k ↦ max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi|
  obtain ⟨N, hN⟩ := exists_nat_gt (|α| / (2 * Real.pi))
  have hN_bound : |α| < 2 * (N : ℝ) * Real.pi := by
    have h := (div_lt_iff₀ Real.two_pi_pos).mp hN
    linarith
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have h0S : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image S g ⟨0, h0S⟩
  refine ⟨k₀, fun k ↦ ?_⟩
  by_cases hkS : k ∈ S
  · exact hk₀ k hkS
  · have hNk : (N : ℝ) < |(k : ℝ)| := by
      simp only [S, Finset.mem_Icc, not_and, not_le] at hkS
      by_cases hneg : -(N : ℤ) ≤ k
      · have hgt : (N : ℤ) < k := hkS hneg
        have hgt' : (N : ℝ) < (k : ℝ) := by exact_mod_cast hgt
        exact hgt'.trans_le (le_abs_self _)
      · have hlt : k < -(N : ℤ) := lt_of_not_ge hneg
        have hlt' : (k : ℝ) < -(N : ℝ) := by exact_mod_cast hlt
        have hpos : (N : ℝ) < -(k : ℝ) := by linarith
        exact hpos.trans_le (neg_le_abs _)
    have hg0 : g 0 = |α| := by simp [g]
    have h1 : 2 * (N : ℝ) * Real.pi < |0 - 2 * (k : ℝ) * Real.pi| := by
      rw [zero_sub, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hgk : |α| < g k := (hN_bound.trans h1).trans_le (le_max_left _ _)
    have hk0_le_0 : g k₀ ≤ g 0 := hk₀ 0 h0S
    exact (hk0_le_0.trans_eq hg0).trans hgk.le

private lemma exists_max_le_unitaryPathLength_of_path (α : ℝ)
    (γ : Path (1 : unitary C(unitInterval, ℂ)) (expLinearUnitary α)) :
    ∃ k : ℤ,
      ENNReal.ofReal (max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi|) ≤
        CStarAlgebra.unitaryPathLength γ.toContinuousMap := by
  obtain ⟨θ, hθ0, hθ⟩ := exists_phaseLift_circlePath_of_source_one γ.source
  obtain ⟨k, hk⟩ := exists_int_phaseLift_one_left hθ γ.target
  refine ⟨k, ?_⟩
  have hb0 := max_sub_le_unitaryPathLength_of_phaseLift γ.toContinuousMap hθ 0
  have hb1 := max_sub_le_unitaryPathLength_of_phaseLift γ.toContinuousMap hθ 1
  have h0_eq : |θ (1, 0) - θ (0, 0)| = |0 - 2 * (k : ℝ) * Real.pi| := by
    rw [hk 0, hθ0 0, Set.Icc.coe_zero, mul_zero, sub_zero]
  have h1_eq : |θ (1, 1) - θ (0, 1)| = |α - 2 * (k : ℝ) * Real.pi| := by
    rw [hk 1, hθ0 1, Set.Icc.coe_one, mul_one, sub_zero]
  rw [h0_eq] at hb0
  rw [h1_eq] at hb1
  rcases le_total |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi| with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

/-- Attainment of the integer minimum in Lemma `\label{ex0}`: there exists `k₀ : ℤ` with
`cel(expLinearUnitary α) = max |0 - 2 * k₀ * π| |α - 2 * k₀ * π|`. -/
theorem exists_expLength_expLinearUnitary_eq_max (α : ℝ) :
    ∃ k₀ : ℤ,
      CStarAlgebra.expLength ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩ =
        max |0 - 2 * (k₀ : ℝ) * Real.pi| |α - 2 * (k₀ : ℝ) * Real.pi| := by
  obtain ⟨k₀, hk₀⟩ := exists_min_int_affine_max α
  refine ⟨k₀, le_antisymm (expLength_expLinearUnitary_le_max α k₀) ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ, hγ⟩ := CStarAlgebra.exists_path_unitaryPathLength_lt
    (u := ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩) hε
  obtain ⟨k, hk⟩ := exists_max_le_unitaryPathLength_of_path α γ
  have hlt :
      ENNReal.ofReal (max |0 - 2 * (k₀ : ℝ) * Real.pi| |α - 2 * (k₀ : ℝ) * Real.pi|) <
        ENNReal.ofReal
          (CStarAlgebra.expLength ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩ +
            ε) := by
    have hk0_le := ENNReal.ofReal_le_ofReal (hk₀ k)
    exact (hk0_le.trans hk).trans_lt hγ
  have hpos : 0 < CStarAlgebra.expLength
      ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩ + ε :=
    add_pos_of_nonneg_of_pos (CStarAlgebra.expLength_nonneg _) hε
  rw [ENNReal.ofReal_lt_ofReal_iff hpos] at hlt
  exact hlt.le

/-- **Lemma `\label{ex0}` (endpoint `max` infimum form)**: for any `α : ℝ`,
`cel(expLinearUnitary α) = ⨅ k : ℤ, max |0 - 2 * k * π| |α - 2 * k * π|`. -/
theorem expLength_expLinearUnitary_eq_iInf_max (α : ℝ) :
    CStarAlgebra.expLength ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩ =
      ⨅ k : ℤ, max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi| := by
  obtain ⟨k₀, hk₀⟩ := exists_expLength_expLinearUnitary_eq_max α
  have hbdd : BddBelow (Set.range fun k : ℤ ↦
      max |0 - 2 * (k : ℝ) * Real.pi| |α - 2 * (k : ℝ) * Real.pi|) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact le_trans (abs_nonneg _) (le_max_left _ _)⟩
  refine le_antisymm (le_ciInf fun k ↦ expLength_expLinearUnitary_le_max α k) ?_
  rw [hk₀]
  exact ciInf_le hbdd k₀

/-- **Lemma `\label{ex0}` (part 1)**: for any `α : ℝ`,
`cel(expLinearUnitary α) = ⨅ k : ℤ, ⨆ t : [0, 1], |α * t - 2 * k * π|`. -/
theorem expLinearUnitary_cel_formula (α : ℝ) :
    CStarAlgebra.expLength ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩ =
      ⨅ k : ℤ, ⨆ t : unitInterval, |α * (t : ℝ) - 2 * (k : ℝ) * Real.pi| := by
  simp_rw [iSup_abs_affine_sub_eq_max]
  exact expLength_expLinearUnitary_eq_iInf_max α

/-- **Lemma `\label{ex0}` (part 2)**: if `|α| ≤ 2 * π`, then
`cel(expLinearUnitary α) = |α|`. -/
theorem expLength_expLinearUnitary_eq_abs {α : ℝ} (hα : |α| ≤ 2 * Real.pi) :
    CStarAlgebra.expLength
      ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩ = |α| := by
  refine le_antisymm ?_ ?_
  · have h0 := expLength_expLinearUnitary_le_max α 0
    simpa using h0
  · obtain ⟨k₀, hk₀⟩ := exists_expLength_expLinearUnitary_eq_max α
    rw [hk₀]
    by_cases hk : k₀ = 0
    · subst hk
      simp
    · have hk1 : (1 : ℝ) ≤ |(k₀ : ℝ)| := by
        have hk_int : (1 : ℤ) ≤ |k₀| := Int.one_le_abs hk
        exact_mod_cast hk_int
      have h0_ge : |α| ≤ |0 - 2 * (k₀ : ℝ) * Real.pi| := by
        rw [zero_sub, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      exact h0_ge.trans (le_max_left _ _)

end LemmaEx0

/-! ### Section 5: Endpoint-Perturbation Lower Bounds -/

section EndpointPerturbation

private lemma arccos_one_sub_sq_div_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    Real.arccos (1 - x ^ 2 / 2) ≤ (Real.pi / 2) * x := by
  set θ : ℝ := Real.arccos (1 - x ^ 2 / 2)
  have harg_lo : -1 ≤ 1 - x ^ 2 / 2 := by nlinarith
  have harg_hi : 1 - x ^ 2 / 2 ≤ 1 := by nlinarith
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = 1 - x ^ 2 / 2 := Real.cos_arccos harg_lo harg_hi
  have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (θ / 2)
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hx_eq : x = 2 * Real.sin (θ / 2) := by
    have hsq : (2 * Real.sin (θ / 2)) ^ 2 = x ^ 2 := by nlinarith
    nlinarith
  have hsin_ge : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have h1 : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have : 2 / Real.pi * (θ / 2) = θ / Real.pi := by
      field_simp
    linarith
  have h2 : θ ≤ (Real.pi / 2) * (2 * Real.sin (θ / 2)) := by
    have h3 : θ ≤ Real.sin (θ / 2) * Real.pi := (div_le_iff₀ Real.pi_pos).mp h1
    linarith
  rwa [← hx_eq] at h2

/-- Sharp `arccos` endpoint-perturbation lower bound: any continuous path `γ` in
`unitary C([0, 1], ℂ)` starting within `< 2` of `1` and ending within `< 2` of
`expLinearUnitary α` (with `|α| ≤ 2 * π`) has arc length at least `|α|` minus the two
geodesic endpoint corrections. -/
theorem le_unitaryPathLength_of_endpoints_near_expLinearUnitary_arccos
    (γ : C(unitInterval, unitary C(unitInterval, ℂ))) {α : ℝ} (hα : |α| ≤ 2 * Real.pi)
    (h0 : ‖(γ 0 : C(unitInterval, ℂ)) - 1‖ < 2)
    (h1 : ‖(γ 1 : C(unitInterval, ℂ)) - (expLinearUnitary α : C(unitInterval, ℂ))‖ < 2) :
    ENNReal.ofReal (|α| -
        (Real.arccos (1 - ‖(γ 0 : C(unitInterval, ℂ)) - 1‖ ^ 2 / 2) +
          Real.arccos (1 - ‖(γ 1 : C(unitInterval, ℂ)) -
            (expLinearUnitary α : C(unitInterval, ℂ))‖ ^ 2 / 2))) ≤
      CStarAlgebra.unitaryPathLength γ := by
  let p₀ : Path (1 : unitary C(unitInterval, ℂ)) (γ 0) :=
    Unitary.path 1 (γ 0) (by simpa using h0)
  let γ' : Path (γ 0) (γ 1) :=
    { toFun := γ
      continuous_toFun := γ.continuous
      source' := rfl
      target' := rfl }
  let p₁ : Path (γ 1) (expLinearUnitary α) :=
    Unitary.path (γ 1) (expLinearUnitary α) (by simpa [norm_sub_rev] using h1)
  let Γ : Path (1 : unitary C(unitInterval, ℂ)) (expLinearUnitary α) := (p₀.trans γ').trans p₁
  have hcel : ENNReal.ofReal |α| ≤ CStarAlgebra.unitaryPathLength Γ.toContinuousMap := by
    rw [← expLength_expLinearUnitary_eq_abs hα]
    exact CStarAlgebra.expLength_le_unitaryPathLength
      (u := ⟨expLinearUnitary α, expLinearUnitary_mem_pathComponentOne α⟩) Γ
  have hsplit : CStarAlgebra.unitaryPathLength Γ.toContinuousMap =
      CStarAlgebra.unitaryPathLength p₀.toContinuousMap + CStarAlgebra.unitaryPathLength γ +
        CStarAlgebra.unitaryPathLength p₁.toContinuousMap := by
    rw [CStarAlgebra.unitaryPathLength_trans, CStarAlgebra.unitaryPathLength_trans]
    rfl
  have hp0 : CStarAlgebra.unitaryPathLength p₀.toContinuousMap ≤
      ENNReal.ofReal (Real.arccos (1 - ‖(γ 0 : C(unitInterval, ℂ)) - 1‖ ^ 2 / 2)) := by
    simpa [p₀] using CStarAlgebra.unitaryPathLength_shortPath_le
      (u := (1 : unitary C(unitInterval, ℂ))) (v := γ 0) (by simpa using h0)
  have hp1 : CStarAlgebra.unitaryPathLength p₁.toContinuousMap ≤
      ENNReal.ofReal (Real.arccos (1 - ‖(γ 1 : C(unitInterval, ℂ)) -
        (expLinearUnitary α : C(unitInterval, ℂ))‖ ^ 2 / 2)) := by
    have h := CStarAlgebra.unitaryPathLength_shortPath_le
      (u := γ 1) (v := expLinearUnitary α) (by simpa [norm_sub_rev] using h1)
    simpa [p₁, norm_sub_rev] using h
  set A₀ : ℝ := Real.arccos (1 - ‖(γ 0 : C(unitInterval, ℂ)) - 1‖ ^ 2 / 2)
  set A₁ : ℝ := Real.arccos (1 - ‖(γ 1 : C(unitInterval, ℂ)) -
    (expLinearUnitary α : C(unitInterval, ℂ))‖ ^ 2 / 2)
  have hA₀_nn : 0 ≤ A₀ := Real.arccos_nonneg _
  have hA₁_nn : 0 ≤ A₁ := Real.arccos_nonneg _
  have hsum : ENNReal.ofReal |α| ≤
      CStarAlgebra.unitaryPathLength γ + (ENNReal.ofReal A₀ + ENNReal.ofReal A₁) := by
    calc
      ENNReal.ofReal |α|
        ≤ CStarAlgebra.unitaryPathLength p₀.toContinuousMap + CStarAlgebra.unitaryPathLength γ +
            CStarAlgebra.unitaryPathLength p₁.toContinuousMap := hcel.trans_eq hsplit
      _ ≤ ENNReal.ofReal A₀ + CStarAlgebra.unitaryPathLength γ + ENNReal.ofReal A₁ :=
          add_le_add (add_le_add hp0 le_rfl) hp1
      _ = CStarAlgebra.unitaryPathLength γ + (ENNReal.ofReal A₀ + ENNReal.ofReal A₁) := by
          abel
  rw [ENNReal.ofReal_sub _ (add_nonneg hA₀_nn hA₁_nn), ENNReal.ofReal_add hA₀_nn hA₁_nn]
  exact tsub_le_iff_right.mpr hsum

/-- Linearized endpoint-perturbation lower bound: if `|α| ≤ 2 * π`, `‖γ 0 - 1‖ < 2`, and
`‖γ 1 - expLinearUnitary α‖ < 2`, then
`ENNReal.ofReal (|α| - (π / 2) * (‖γ 0 - 1‖ + ‖γ 1 - expLinearUnitary α‖)) ≤ unitaryPathLength γ`.
-/
theorem le_unitaryPathLength_of_endpoints_near_expLinearUnitary
    (γ : C(unitInterval, unitary C(unitInterval, ℂ))) {α : ℝ} (hα : |α| ≤ 2 * Real.pi)
    (h0 : ‖(γ 0 : C(unitInterval, ℂ)) - 1‖ < 2)
    (h1 : ‖(γ 1 : C(unitInterval, ℂ)) - (expLinearUnitary α : C(unitInterval, ℂ))‖ < 2) :
    ENNReal.ofReal (|α| - (Real.pi / 2) *
        (‖(γ 0 : C(unitInterval, ℂ)) - 1‖ +
          ‖(γ 1 : C(unitInterval, ℂ)) - (expLinearUnitary α : C(unitInterval, ℂ))‖)) ≤
      CStarAlgebra.unitaryPathLength γ := by
  have ha0 := arccos_one_sub_sq_div_two_le (norm_nonneg _) h0.le
  have ha1 := arccos_one_sub_sq_div_two_le (norm_nonneg _) h1.le
  have hmono : |α| - (Real.pi / 2) *
      (‖(γ 0 : C(unitInterval, ℂ)) - 1‖ +
        ‖(γ 1 : C(unitInterval, ℂ)) - (expLinearUnitary α : C(unitInterval, ℂ))‖) ≤
      |α| -
        (Real.arccos (1 - ‖(γ 0 : C(unitInterval, ℂ)) - 1‖ ^ 2 / 2) +
          Real.arccos (1 - ‖(γ 1 : C(unitInterval, ℂ)) -
            (expLinearUnitary α : C(unitInterval, ℂ))‖ ^ 2 / 2)) := by
    linarith
  exact (ENNReal.ofReal_le_ofReal hmono).trans
    (le_unitaryPathLength_of_endpoints_near_expLinearUnitary_arccos γ hα h0 h1)

/-- Quantitative `δ₀, δ₁` version of `le_unitaryPathLength_of_endpoints_near_expLinearUnitary`:
if `‖γ 0 - 1‖ ≤ δ₀ < 2` and `‖γ 1 - expLinearUnitary α‖ ≤ δ₁ < 2` with `|α| ≤ 2 * π`, then
`ENNReal.ofReal (|α| - (π / 2) * (δ₀ + δ₁)) ≤ unitaryPathLength γ`. -/
theorem le_unitaryPathLength_of_endpoints_le_expLinearUnitary
    (γ : C(unitInterval, unitary C(unitInterval, ℂ))) {α δ₀ δ₁ : ℝ} (hα : |α| ≤ 2 * Real.pi)
    (h0 : ‖(γ 0 : C(unitInterval, ℂ)) - 1‖ ≤ δ₀) (hδ₀ : δ₀ < 2)
    (h1 : ‖(γ 1 : C(unitInterval, ℂ)) - (expLinearUnitary α : C(unitInterval, ℂ))‖ ≤ δ₁)
    (hδ₁ : δ₁ < 2) :
    ENNReal.ofReal (|α| - (Real.pi / 2) * (δ₀ + δ₁)) ≤ CStarAlgebra.unitaryPathLength γ := by
  have hle : |α| - (Real.pi / 2) * (δ₀ + δ₁) ≤
      |α| - (Real.pi / 2) *
        (‖(γ 0 : C(unitInterval, ℂ)) - 1‖ +
          ‖(γ 1 : C(unitInterval, ℂ)) - (expLinearUnitary α : C(unitInterval, ℂ))‖) := by
    have hpi : 0 ≤ Real.pi / 2 := by positivity
    nlinarith
  exact (ENNReal.ofReal_le_ofReal hle).trans
    (le_unitaryPathLength_of_endpoints_near_expLinearUnitary γ hα (h0.trans_lt hδ₀)
      (h1.trans_lt hδ₁))

end EndpointPerturbation

end Papers.arxiv_1212_6809

end
