module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmedou Yahya ould Mohameden, Mohamed Vall
   Ould Moustapha, "An intertwining operator for the harmonic oscillator and the Dirac operator
   with application to the heat and wave kernels", arXiv:1209.5572 (v1),
   https://arxiv.org/abs/1209.5572. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5572.MehlerKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Grushin Heat Kernel and Corollary 4.5

Formalizes the heat-kernel part of Corollary 4.5 (`main.tex:235-239`) of Mohameden and Moustapha
(`arXiv:1209.5572v1`) for `M = ∂ₓ² + x² ∂_y²`:
`\widetilde{H}(t, x, y, x', y') = (2π)⁻¹ ∫_ℝ exp (i (y - y') a) K_{|a|}(t, x, x') da`
(Case 1 repair replacing the misprinted `(4.4)` kernel `H_a` with `K_{|a|}` and symmetrizing
`a ↦ |a|`).

## Source correspondence

* `main.tex` (`arXiv:1209.5572v1`):
  - Corollary 4.5 (`main.tex:235-239`): `euclid1Equiv`, `grushinOp_eq_tauCeti_grushinLaplacian`,
    `grushinHeatKernel_im_eq_zero`, `grushinHeatKernelReal_eq_cos`, `grushinHeatKernelReal_symm`,
    `grushinHeatKernelReal_pde`, `grushinHeatKernelReal_pde_tauCeti`,
    `grushinHeatKernel_literal_44_not_integrable`.
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Set
open scoped InnerProductSpace Real Topology

namespace Papers.arxiv_1209_5572

/-! ### 1. Canonical Bridge to `TauCeti.PDE.grushinLaplacian` -/

/-- Canonical linear isometry equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
def euclid1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

/-- Defining equation for `euclid1Equiv`. -/
theorem euclid1Equiv_def :
    euclid1Equiv = (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm := by rfl

/-- Evaluation of `euclid1Equiv` on a vector `z : EuclideanSpace ℝ (Fin 1)`. -/
@[simp]
theorem euclid1Equiv_apply (z : EuclideanSpace ℝ (Fin 1)) : euclid1Equiv z = z 0 := by
  have hz : euclid1Equiv.symm (z 0) = z := by
    ext i; fin_cases i; exact OrthonormalBasis.singleton_repr (z 0) 0
  have h := congrArg euclid1Equiv hz; rwa [euclid1Equiv.apply_symm_apply, eq_comm] at h

/-- Coordinate evaluation of `euclid1Equiv.symm x`. -/
@[simp]
theorem euclid1Equiv_symm_apply (x : ℝ) (i : Fin 1) : (euclid1Equiv.symm x) i = x :=
  OrthonormalBasis.singleton_repr x i

private lemma laplacian_comp_euclid1Equiv (f : ℝ → ℝ) (x : ℝ) :
    Δ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (euclid1Equiv z)) (euclid1Equiv.symm x) =
      deriv (deriv f) x := by
  change Δ (f ∘ euclid1Equiv) (euclid1Equiv.symm x) = _
  rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right euclid1Equiv f) _,
    Function.comp_apply, euclid1Equiv.apply_symm_apply,
    InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

/-- Bridge identifying `grushinOp` with `TauCeti.PDE.grushinLaplacian 1` on
`EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
theorem grushinOp_eq_tauCeti_grushinLaplacian (u : ℝ × ℝ → ℝ) (x y : ℝ) :
    grushinOp u (x, y) =
      PaperLib.PDE.grushinLaplacian 1
        (fun z ↦ u (euclid1Equiv z.1, euclid1Equiv z.2))
        (euclid1Equiv.symm x, euclid1Equiv.symm y) := by
  rw [grushinOp_apply, PaperLib.PDE.grushinLaplacian_def]
  simp only [euclid1Equiv.apply_symm_apply]
  rw [laplacian_comp_euclid1Equiv (fun t ↦ u (t, y)) x,
    laplacian_comp_euclid1Equiv (fun s ↦ u (x, s)) y,
    euclid1Equiv.symm.norm_map, Real.norm_eq_abs, mul_one, Real.rpow_two, sq_abs]

/-! ### 2. Hyperbolic Estimates and Frequency-Variable Integrability -/

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -u < u)]
private lemma mul_cosh_le_one_add_mul_sinh (u : ℝ) : u * Real.cosh u ≤ (1 + u) * Real.sinh u := by
  have hmul : 0 ≤ Real.exp (-u) * (Real.exp (2 * u) - (2 * u + 1)) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.add_one_le_exp (2 * u)))
  have hid : 2 * ((1 + u) * Real.sinh u - u * Real.cosh u) =
      Real.exp (-u) * (Real.exp (2 * u) - (2 * u + 1)) := by
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, show Real.exp (2 * u) =
      Real.exp u * Real.exp u by rw [← Real.exp_add]; congr 1; ring]
    field_simp [(Real.exp_pos u).ne']; ring
  linarith
private lemma exp_div_four_le_sinh {u : ℝ} (hu : 1 ≤ u) : Real.exp u / 4 ≤ Real.sinh u := by
  have h2 : (2 : ℝ) ≤ Real.exp (2 * u) := (by linarith [Real.add_one_le_exp (2 : ℝ)] :
    (2 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr (by linarith))
  have hm := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u)).le
  rw [← Real.exp_add, show 2 * u + -u = u by ring] at hm; rw [Real.sinh_eq]; linarith
private lemma abs_coth_mul_le {a s t : ℝ} (ha : a ≠ 0) (ht : 0 < t) (hs : t / 2 ≤ s) :
    0 ≤ |a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ∧
      |a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ≤ (t⁻¹ + 1) * (1 + |a|) := by
  have ha_pos := abs_pos.mpr ha; have hs_pos : 0 < s := by linarith
  have hS : 0 < Real.sinh (2 * |a| * s) := sinh_pos_of_pos (by positivity)
  refine ⟨div_nonneg (mul_nonneg ha_pos.le (Real.cosh_pos _).le) hS.le, ?_⟩
  have h1 : |a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ≤ (2 * s)⁻¹ + |a| := by
    rw [div_le_iff₀ hS]
    exact le_of_mul_le_mul_left ((by ring : (2 * s) * (|a| * Real.cosh (2 * |a| * s)) =
        (2 * |a| * s) * Real.cosh (2 * |a| * s)) ▸ (mul_cosh_le_one_add_mul_sinh _).trans_eq
      (by field_simp [show (2 * s : ℝ) ≠ 0 by positivity])) (by positivity : 0 < 2 * s)
  have h2 : (2 * s)⁻¹ ≤ t⁻¹ := (inv_le_inv₀ (by positivity) ht).mpr (by linarith)
  nlinarith [abs_nonneg a, inv_pos.mpr ht]
private lemma abs_div_sinh_le {a s t : ℝ} (ha : a ≠ 0) (ht : 0 < t) (hs : t / 2 ≤ s) :
    |a| / Real.sinh (2 * |a| * s) ≤ t⁻¹ := by
  have ha_pos := abs_pos.mpr ha; have hs_pos : 0 < s := by linarith
  have h1 := div_le_div_of_nonneg_left ha_pos.le (by positivity : 0 < 2 * |a| * s)
    (Real.self_le_sinh_iff.mpr (by positivity : 0 ≤ 2 * |a| * s))
  rw [show |a| / (2 * |a| * s) = (2 * s)⁻¹ by field_simp [ha_pos.ne']] at h1
  exact h1.trans ((inv_le_inv₀ (by positivity) ht).mpr (by linarith))
private lemma mehlerHeatKernel_zero (s x x' : ℝ) : mehlerHeatKernel |0| s x x' = 0 := by
  simp [mehlerHeatKernel_def]

/-- Nonnegativity of `mehlerHeatKernel |a| s x x'`. -/
theorem mehlerHeatKernel_abs_nonneg (a s x x' : ℝ) : 0 ≤ mehlerHeatKernel |a| s x x' := by
  rw [mehlerHeatKernel_def]; positivity

/-- Uniform exponential decay bound in `a` on `s ≥ t / 2` for `mehlerHeatKernel |a| s x x'`,
independent of `x, x' ∈ ℝ`. -/
theorem mehlerHeatKernel_abs_le_of_half_le {t s : ℝ} (ht : 0 < t) (hs : t / 2 ≤ s)
    (a x x' : ℝ) :
    mehlerHeatKernel |a| s x x' ≤
      (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) *
        (1 + |a|) * Real.exp (-(t / 2) * |a|) := by
  have hs_pos : 0 < s := by linarith
  by_cases ha : a = 0
  · subst ha; rw [mehlerHeatKernel_zero]; positivity
  have ha_pos := abs_pos.mpr ha; have hpref := mehlerHeatKernel_le_prefactor ha_pos hs_pos x x'
  by_cases hsmall : |a| * t ≤ 1
  · have h2 : Real.sqrt (|a| / (2 * Real.pi)) / Real.sqrt (2 * |a| * s) =
        1 / Real.sqrt (4 * Real.pi * s) := by
      rw [← Real.sqrt_div (by positivity), one_div, ← Real.sqrt_inv]
      congr 1; field_simp [ha_pos.ne']; ring
    have h1 : Real.sqrt (|a| / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * |a| * s)) ≤
        1 / Real.sqrt (2 * Real.pi * t) := (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
      (by positivity) (Real.sqrt_le_sqrt (Real.self_le_sinh_iff.mpr (by positivity)))).trans
      (h2 ▸ div_le_div_of_nonneg_left zero_le_one (by positivity)
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])))
    have h4 : 1 / Real.sqrt (2 * Real.pi * t) ≤
        Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) * Real.exp (-(t / 2) * |a|) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left
        (by rw [← Real.exp_add, Real.one_le_exp_iff]; linarith :
          1 ≤ Real.exp (1 / 2) * Real.exp (-(t / 2) * |a|))
        (by positivity : 0 ≤ 1 / Real.sqrt (2 * Real.pi * t))
    exact hpref.trans (h1.trans (h4.trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_two).trans (le_mul_of_one_le_right (by positivity)
        (by linarith [abs_nonneg a]))) (Real.exp_pos _).le)))
  · have hlarge := (not_le.mp hsmall).le
    have hsqrt_le : Real.exp (t * |a| / 2) / 2 ≤ Real.sqrt (Real.sinh (2 * |a| * s)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.exp (t * |a| / 2) / 2),
        show (Real.exp (t * |a| / 2) / 2) ^ 2 = Real.exp (t * |a|) / 4 by
          rw [div_pow, sq, ← Real.exp_add]; congr 2 <;> ring]
      exact Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        (by norm_num)).trans (exp_div_four_le_sinh (by nlinarith)))
    have h1 : 1 / Real.sqrt (Real.sinh (2 * |a| * s)) ≤ 2 * Real.exp (-(t / 2) * |a|) := by
      refine (div_le_div_of_nonneg_left zero_le_one (by positivity) hsqrt_le).trans_eq ?_
      rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
    have hsq_le : Real.sqrt (|a| / (2 * Real.pi)) ≤ 1 + |a| := (Real.sqrt_le_sqrt
      ((div_le_self ha_pos.le (by linarith [Real.two_le_pi])).trans
        (by nlinarith [abs_nonneg a] : |a| ≤ (1 + |a|) ^ 2))).trans
      (by rw [Real.sqrt_sq (by positivity)])
    have h2 : Real.sqrt (|a| / (2 * Real.pi)) / Real.sqrt (Real.sinh (2 * |a| * s)) ≤
        2 * (1 + |a|) * Real.exp (-(t / 2) * |a|) := by
      rw [div_eq_mul_one_div]
      exact (mul_le_mul hsq_le h1 (by positivity) (by positivity)).trans_eq (by ring)
    exact hpref.trans (h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity)) (Real.exp_pos _).le))

/-- Uniform exponential decay bound in `a` for `mehlerHeatKernel |a| t x x'` when `0 < t`. -/
theorem mehlerHeatKernel_abs_le {t : ℝ} (ht : 0 < t) (a x x' : ℝ) :
    mehlerHeatKernel |a| t x x' ≤
      (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) *
        (1 + |a|) * Real.exp (-(t / 2) * |a|) :=
  mehlerHeatKernel_abs_le_of_half_le ht (by linarith) a x x'

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun a : ℝ ↦ Real.exp (-c * |a|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨(integrableOn_exp_mul_Iic hc 0).congr_fun
      (fun a ha ↦ by rw [abs_of_nonpos ha, mul_neg, neg_mul, neg_neg]) measurableSet_Iic,
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun a ha ↦ by rw [abs_of_pos ha]) measurableSet_Ioi⟩
private lemma integrable_one_add_abs_pow_mul_exp {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun a : ℝ ↦ (1 + |a|) ^ k * Real.exp (-c * |a|)) volume := by
  let d := c / 2; have hd : 0 < d := by positivity
  refine ((integrable_exp_neg_mul_abs hd).const_mul
      ((Nat.factorial k : ℝ) / d ^ k * Real.exp d)).mono'
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : (1 + |a|) ^ k ≤ ((Nat.factorial k : ℝ) / d ^ k) * Real.exp (d * (1 + |a|)) := by
    have hm := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      (Real.pow_div_factorial_le_exp (x := d * (1 + |a|)) (by positivity) k)
    rw [mul_pow] at hm; rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hd k)]; linarith
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by
    rw [mul_assoc, show Real.exp (d * (1 + |a|)) * Real.exp (-c * |a|) = Real.exp d *
      Real.exp (-d * |a|) by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [d]; ring]
    ring)
private lemma integrable_of_abs_le_exp {c : ℝ} (C : ℝ) (hc : 0 < c) (k : ℕ) {f : ℝ → ℝ}
    (hf_m : Measurable f)
    (hf_b : ∀ a : ℝ, |f a| ≤ C * (1 + |a|) ^ k * Real.exp (-c * |a|)) :
    Integrable f volume := by
  refine ((integrable_one_add_abs_pow_mul_exp hc k).const_mul C).mono' hf_m.aestronglyMeasurable
    (Eventually.of_forall fun a ↦ ?_); rw [Real.norm_eq_abs]; simpa only [mul_assoc] using hf_b a
private lemma abs_cos_mul_le {y₀ a r b : ℝ} (hr : |r| ≤ b) : |Real.cos (y₀ * a) * r| ≤ b := by
  rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one _) hr (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)
private lemma measurable_cos_mul {f : ℝ → ℝ} (c : ℝ) (hf : Measurable f) :
    Measurable fun a : ℝ ↦ Real.cos (c * a) * f a := (Continuous.measurable (by fun_prop)).mul hf
private lemma integrable_cos_of_abs_le_exp {c : ℝ} (C : ℝ) (hc : 0 < c) (k : ℕ) (y₀ : ℝ)
    {f : ℝ → ℝ} (hf_m : Measurable f)
    (hf_b : ∀ a : ℝ, |f a| ≤ C * (1 + |a|) ^ k * Real.exp (-c * |a|)) :
    Integrable (fun a : ℝ ↦ Real.cos (y₀ * a) * f a) volume :=
  integrable_of_abs_le_exp C hc k (measurable_cos_mul y₀ hf_m) fun a ↦ abs_cos_mul_le (hf_b a)
private lemma meas_abs : Measurable (fun a : ℝ ↦ |a|) := continuous_abs.measurable
private lemma meas_sinh (s : ℝ) : Measurable (fun a : ℝ ↦ Real.sinh (2 * |a| * s)) :=
  Continuous.measurable (by fun_prop)
private lemma meas_cosh (s : ℝ) : Measurable (fun a : ℝ ↦ Real.cosh (2 * |a| * s)) :=
  Continuous.measurable (by fun_prop)
private lemma measurable_mehlerHeatKernel_abs (s x x' : ℝ) :
    Measurable fun a : ℝ ↦ mehlerHeatKernel |a| s x x' := by
  simp_rw [mehlerHeatKernel_def]
  exact ((Real.continuous_sqrt.measurable.comp (meas_abs.div_const _)).div
    (Real.continuous_sqrt.measurable.comp (meas_sinh s))).mul (Real.continuous_exp.measurable.comp
      ((((meas_abs.div_const 2).neg.mul_const _).mul ((meas_cosh s).div (meas_sinh s))).add
        (((meas_abs.mul_const x).mul_const x').div (meas_sinh s))))
private lemma integrable_cos_mehler {t : ℝ} (ht : 0 < t) (x x' d : ℝ) :
    Integrable (fun a : ℝ ↦ Real.cos (d * a) * mehlerHeatKernel |a| t x x') volume :=
  integrable_cos_of_abs_le_exp (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2)
    (by positivity : 0 < t / 2) 1 d (measurable_mehlerHeatKernel_abs t x x') fun a ↦ by
      rw [abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t x x'), pow_one]
      exact mehlerHeatKernel_abs_le ht a x x'

private def dtKernel (a s x x' : ℝ) : ℝ :=
  mehlerHeatKernel |a| s x x' *
    (-|a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) +
      |a| ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * |a| * s) ^ 2 -
      2 * |a| ^ 2 * x * x' * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ^ 2)
private def dxFactor (a s x x' : ℝ) : ℝ :=
  -|a| * (Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s)) * x +
    |a| * x' / Real.sinh (2 * |a| * s)
private def dxKernel (a s x x' : ℝ) : ℝ := mehlerHeatKernel |a| s x x' * dxFactor a s x x'
private def dxxKernel (a s x x' : ℝ) : ℝ :=
  mehlerHeatKernel |a| s x x' *
    (dxFactor a s x x' ^ 2 - |a| * (Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s)))

private lemma measurable_dtKernel (s x x' : ℝ) : Measurable (fun a ↦ dtKernel a s x x') := by
  have mS := meas_sinh s; have mC := meas_cosh s
  exact (measurable_mehlerHeatKernel_abs s x x').mul ((((meas_abs.neg.mul mC).div mS).add
    (((meas_abs.pow_const 2).mul_const _).div (mS.pow_const 2))).sub
    (((((measurable_const.mul (meas_abs.pow_const 2)).mul_const x).mul_const x').mul mC).div
      (mS.pow_const 2)))
private lemma measurable_dxFactor (s x x' : ℝ) : Measurable (fun a ↦ dxFactor a s x x') :=
  ((meas_abs.neg.mul ((meas_cosh s).div (meas_sinh s))).mul_const x).add
    ((meas_abs.mul_const x').div (meas_sinh s))
private lemma measurable_dxKernel (s x x' : ℝ) : Measurable (fun a ↦ dxKernel a s x x') :=
  (measurable_mehlerHeatKernel_abs s x x').mul (measurable_dxFactor s x x')
private lemma measurable_dxxKernel (s x x' : ℝ) : Measurable (fun a ↦ dxxKernel a s x x') :=
  (measurable_mehlerHeatKernel_abs s x x').mul (((measurable_dxFactor s x x').pow_const 2).sub
    (meas_abs.mul ((meas_cosh s).div (meas_sinh s))))
private lemma hasDerivAt_t_mehlerHeatKernel_abs {a s : ℝ} (hs : 0 < s) (x x' : ℝ) :
    HasDerivAt (fun u ↦ mehlerHeatKernel |a| u x x') (dtKernel a s x x') s := by
  by_cases ha : a = 0
  · subst ha; simpa [dtKernel, mehlerHeatKernel_def] using hasDerivAt_const s (0 : ℝ)
  · exact mehlerHeatKernel_hasDerivAt_t (abs_pos.mpr ha) hs x x'
private lemma hasDerivAt_x_mehlerHeatKernel_abs {a s : ℝ} (hs : 0 < s) (x x' : ℝ) :
    HasDerivAt (fun z ↦ mehlerHeatKernel |a| s z x') (dxKernel a s x x') x := by
  by_cases ha : a = 0
  · subst ha
    simpa [dxKernel, dxFactor, mehlerHeatKernel_def] using hasDerivAt_const x (0 : ℝ)
  · exact mehlerHeatKernel_hasDerivAt_x (abs_pos.mpr ha) hs x x'
private lemma hasDerivAt_dxKernel {a s : ℝ} (hs : 0 < s) (x x' : ℝ) :
    HasDerivAt (fun z ↦ dxKernel a s z x') (dxxKernel a s x x') x := by
  by_cases ha : a = 0
  · subst ha
    simpa [dxKernel, dxxKernel, dxFactor, mehlerHeatKernel_def] using hasDerivAt_const x (0 : ℝ)
  · have hdxx := mehlerHeatKernel_hasDerivAt_deriv_x (abs_pos.mpr ha) hs x x'
    rwa [← show (fun w ↦ dxKernel a s w x') = deriv fun w ↦ mehlerHeatKernel |a| s w x' from
      funext fun w ↦ (hasDerivAt_x_mehlerHeatKernel_abs hs w x').deriv.symm] at hdxx
private lemma deriv_deriv_x_mehlerHeatKernel_abs_eq {a s : ℝ} (hs : 0 < s) (x x' : ℝ) :
    deriv (deriv fun z ↦ mehlerHeatKernel |a| s z x') x = dxxKernel a s x x' := by
  rw [show (deriv fun w ↦ mehlerHeatKernel |a| s w x') = fun w ↦ dxKernel a s w x' from
    funext fun w ↦ (hasDerivAt_x_mehlerHeatKernel_abs hs w x').deriv]
  exact (hasDerivAt_dxKernel hs x x').deriv
private lemma abs_dtKernel_le {t s : ℝ} (ht : 0 < t) (hs : t / 2 ≤ s) (a x x' : ℝ) :
    |dtKernel a s x x'| ≤ (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) *
      (t⁻¹ + 1 + (x ^ 2 + x' ^ 2) * t⁻¹ ^ 2 + 2 * t⁻¹ * (t⁻¹ + 1) * |x * x'|) *
      (1 + |a|) ^ 2 * Real.exp (-(t / 2) * |a|) := by
  by_cases ha : a = 0
  · subst ha; rw [dtKernel, mehlerHeatKernel_zero, zero_mul, abs_zero]; positivity
  have hS : 0 < Real.sinh (2 * |a| * s) :=
    sinh_pos_of_pos (mul_pos (mul_pos two_pos (abs_pos.mpr ha)) (by linarith))
  obtain ⟨hc0, hc1⟩ := abs_coth_mul_le ha ht hs
  have h1 : |-|a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s)| ≤ (t⁻¹ + 1) * (1 + |a|) :=
    by rw [neg_mul, neg_div, abs_neg, abs_of_nonneg hc0]; exact hc1
  have h2 : |(|a| ^ 2 * (x ^ 2 + x' ^ 2) / Real.sinh (2 * |a| * s) ^ 2)| ≤
      (x ^ 2 + x' ^ 2) * t⁻¹ ^ 2 * (1 + |a|) := by
    rw [abs_of_nonneg (by positivity), show |a| ^ 2 * (x ^ 2 + x' ^ 2) /
        Real.sinh (2 * |a| * s) ^ 2 =
        (x ^ 2 + x' ^ 2) * (|a| / Real.sinh (2 * |a| * s)) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hS.le)
      (abs_div_sinh_le ha ht hs) 2) (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg a]))
  have h3 : |2 * |a| ^ 2 * x * x' * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ^ 2| ≤
      2 * t⁻¹ * (t⁻¹ + 1) * |x * x'| * (1 + |a|) := by
    rw [show 2 * |a| ^ 2 * x * x' * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ^ 2 = 2 *
        (|a| / Real.sinh (2 * |a| * s)) * (|a| * Real.cosh (2 * |a| * s) /
        Real.sinh (2 * |a| * s)) * (x * x') by ring, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg zero_le_two, abs_of_nonneg (div_nonneg (abs_nonneg _) hS.le),
      abs_of_nonneg hc0]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (abs_div_sinh_le ha ht hs) zero_le_two) hc1 (by positivity) (by positivity))
      (abs_nonneg _)).trans_eq (by ring)
  have hbr : |-|a| * Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) + |a| ^ 2 *
      (x ^ 2 + x' ^ 2) / Real.sinh (2 * |a| * s) ^ 2 - 2 * |a| ^ 2 * x * x' *
      Real.cosh (2 * |a| * s) / Real.sinh (2 * |a| * s) ^ 2| ≤
      (t⁻¹ + 1 + (x ^ 2 + x' ^ 2) * t⁻¹ ^ 2 + 2 * t⁻¹ * (t⁻¹ + 1) * |x * x'|) * (1 + |a|) :=
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq
      (by ring)
  rw [dtKernel, abs_mul, abs_of_nonneg (mehlerHeatKernel_abs_nonneg a s x x')]
  exact (mul_le_mul (mehlerHeatKernel_abs_le_of_half_le ht hs a x x') hbr (abs_nonneg _)
    (by positivity)).trans_eq (by ring)
private lemma abs_dx_factor_le {a t x₀ z x' : ℝ} (ha : a ≠ 0) (ht : 0 < t)
    (hz : z ∈ Icc (x₀ - 1) (x₀ + 1)) :
    |dxFactor a t z x'| ≤ ((t⁻¹ + 1) * (|x₀| + 1) + t⁻¹ * |x'|) * (1 + |a|) := by
  have hz_abs : |z| ≤ |x₀| + 1 :=
    abs_le.mpr ⟨by linarith [hz.1, neg_le_abs x₀], by linarith [hz.2, le_abs_self x₀]⟩
  obtain ⟨hc0, hc1⟩ := abs_coth_mul_le ha ht (by linarith : t / 2 ≤ t)
  have h1 : |-|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z| ≤
      ((t⁻¹ + 1) * (|x₀| + 1)) * (1 + |a|) := by
    rw [show -|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z =
        -(|a| * Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)) * z by ring,
      abs_mul, abs_neg, abs_of_nonneg hc0]
    exact (mul_le_mul hc1 hz_abs (abs_nonneg z) (by positivity)).trans_eq (by ring)
  have h2 : |(|a| * x' / Real.sinh (2 * |a| * t))| ≤ (t⁻¹ * |x'|) * (1 + |a|) := by
    rw [mul_div_right_comm, abs_mul,
      abs_of_nonneg (div_nonneg (abs_nonneg _) (sinh_pos_of_pos (by positivity)).le)]
    exact (mul_le_mul_of_nonneg_right (abs_div_sinh_le ha ht (by linarith : t / 2 ≤ t))
      (abs_nonneg x')).trans (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg a]))
  rw [dxFactor]; exact (abs_add_le _ _).trans (by linarith)
private lemma abs_dxKernel_le {t x₀ z x' : ℝ} (ht : 0 < t) (hz : z ∈ Icc (x₀ - 1) (x₀ + 1))
    (a : ℝ) :
    |dxKernel a t z x'| ≤ (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) *
      ((t⁻¹ + 1) * (|x₀| + 1) + t⁻¹ * |x'|) * (1 + |a|) ^ 2 * Real.exp (-(t / 2) * |a|) := by
  by_cases ha : a = 0
  · subst ha; rw [dxKernel, mehlerHeatKernel_zero, zero_mul, abs_zero]; positivity
  rw [dxKernel, abs_mul, abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t z x')]
  exact (mul_le_mul (mehlerHeatKernel_abs_le ht a z x') (abs_dx_factor_le ha ht hz)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)
private lemma abs_dxxKernel_le {t x₀ z x' : ℝ} (ht : 0 < t) (hz : z ∈ Icc (x₀ - 1) (x₀ + 1))
    (a : ℝ) :
    |dxxKernel a t z x'| ≤ (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) *
      (((t⁻¹ + 1) * (|x₀| + 1) + t⁻¹ * |x'|) ^ 2 + (t⁻¹ + 1)) *
      (1 + |a|) ^ 3 * Real.exp (-(t / 2) * |a|) := by
  by_cases ha : a = 0
  · subst ha; rw [dxxKernel, mehlerHeatKernel_zero, zero_mul, abs_zero]; positivity
  obtain ⟨hc0, hc1⟩ := abs_coth_mul_le ha ht (by linarith : t / 2 ≤ t)
  have h1 : |dxFactor a t z x' ^ 2| ≤
      ((t⁻¹ + 1) * (|x₀| + 1) + t⁻¹ * |x'|) ^ 2 * (1 + |a|) ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_dx_factor_le ha ht hz) 2
  have h2 : |(|a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t)))| ≤
      (t⁻¹ + 1) * (1 + |a|) ^ 2 := by
    rw [← mul_div_assoc, abs_of_nonneg hc0]; exact hc1.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [abs_nonneg a] : 1 + |a| ≤ (1 + |a|) ^ 2) (by positivity))
  have hbr : |dxFactor a t z x' ^ 2 -
      |a| * (Real.cosh (2 * |a| * t) / Real.sinh (2 * |a| * t))| ≤
      (((t⁻¹ + 1) * (|x₀| + 1) + t⁻¹ * |x'|) ^ 2 + (t⁻¹ + 1)) * (1 + |a|) ^ 2 :=
    (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  rw [dxxKernel, abs_mul, abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t z x')]
  exact (mul_le_mul (mehlerHeatKernel_abs_le ht a z x') hbr (abs_nonneg _)
    (by positivity)).trans_eq (by ring)
private lemma abs_mul_mehler_le {t : ℝ} (ht : 0 < t) (k : ℕ) {g : ℝ → ℝ}
    (hg : ∀ a, |g a| ≤ (1 + |a|) ^ k) (a x x' : ℝ) :
    |g a * mehlerHeatKernel |a| t x x'| ≤ (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) *
      (1 + |a|) ^ (k + 1) * Real.exp (-(t / 2) * |a|) := by
  rw [abs_mul, abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t x x')]
  exact (mul_le_mul (hg a) (mehlerHeatKernel_abs_le ht a x x')
    (mehlerHeatKernel_abs_nonneg _ _ _ _) (by positivity)).trans_eq (by rw [pow_succ]; ring)

/-- Integrability of `a ↦ mehlerHeatKernel |a| t x x'` on `ℝ` for `t > 0`. -/
theorem integrable_mehlerHeatKernel_abs {t : ℝ} (ht : 0 < t) (x x' : ℝ) :
    Integrable (fun a : ℝ ↦ mehlerHeatKernel |a| t x x') volume :=
  (integrable_cos_mehler ht x x' 0).congr (Eventually.of_forall fun a ↦ by simp)

/-- Integrability of `a ↦ a ^ 2 * mehlerHeatKernel |a| t x x'` on `ℝ` for `t > 0`. -/
theorem integrable_sq_mul_mehlerHeatKernel_abs {t : ℝ} (ht : 0 < t) (x x' : ℝ) :
    Integrable (fun a : ℝ ↦ a ^ 2 * mehlerHeatKernel |a| t x x') volume :=
  integrable_of_abs_le_exp _ (by positivity : 0 < t / 2) 3
    ((continuous_pow 2).measurable.mul (measurable_mehlerHeatKernel_abs t x x')) fun a ↦
      abs_mul_mehler_le ht 2 (g := fun b ↦ b ^ 2) (fun b ↦ by
        rw [abs_of_nonneg (sq_nonneg b), ← sq_abs]; nlinarith [abs_nonneg b]) a x x'

/-- Integrability of `a ↦ ∂_t mehlerHeatKernel |a| t x x'` on `ℝ` for `t > 0`. -/
theorem integrable_deriv_t_mehlerHeatKernel_abs {t : ℝ} (ht : 0 < t) (x x' : ℝ) :
    Integrable (fun a : ℝ ↦ deriv (fun s ↦ mehlerHeatKernel |a| s x x') t) volume := by
  simp_rw [fun a ↦ (hasDerivAt_t_mehlerHeatKernel_abs (a := a) ht x x').deriv]
  exact integrable_of_abs_le_exp _ (by positivity : 0 < t / 2) 2 (measurable_dtKernel t x x')
    fun a ↦ abs_dtKernel_le ht (by linarith) a x x'

/-- Integrability of `a ↦ ∂_x² mehlerHeatKernel |a| t x x'` on `ℝ` for `t > 0`. -/
theorem integrable_deriv_deriv_x_mehlerHeatKernel_abs {t : ℝ} (ht : 0 < t) (x x' : ℝ) :
    Integrable (fun a : ℝ ↦ deriv (deriv fun z ↦ mehlerHeatKernel |a| t z x') x) volume := by
  simp_rw [deriv_deriv_x_mehlerHeatKernel_abs_eq ht x x']
  exact integrable_of_abs_le_exp _ (by positivity : 0 < t / 2) 3 (measurable_dxxKernel t x x')
    fun a ↦ abs_dxxKernel_le ht ⟨by linarith, by linarith⟩ a

/-! ### 3. Grushin Heat Kernel Properties, Derivatives, and PDE (Corollary 4.5) -/

/-- Symmetry of the complex Grushin heat kernel `K̃(t, x, y, x', y') = K̃(t, x', y', x, y)`. -/
theorem grushinHeatKernel_symm (t x y x' y' : ℝ) :
    grushinHeatKernel t x y x' y' = grushinHeatKernel t x' y' x y := by
  rw [grushinHeatKernel_def, grushinHeatKernel_def]; congr 1; rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
  simp only [abs_neg, mehlerHeatKernel_symm _ t x x']; congr 2; push_cast; ring

/-- Symmetry of the real Grushin heat kernel `grushinHeatKernelReal` without positivity on `t`. -/
theorem grushinHeatKernelReal_symm (t x y x' y' : ℝ) :
    grushinHeatKernelReal t x y x' y' = grushinHeatKernelReal t x' y' x y := by
  rw [grushinHeatKernelReal_def, grushinHeatKernelReal_def, grushinHeatKernel_symm]

private lemma integrable_grushin_integrand {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    Integrable (fun a : ℝ ↦ Complex.exp (Complex.I * (((y - y') * a : ℝ) : ℂ)) *
      (mehlerHeatKernel |a| t x x' : ℂ)) volume := by
  refine (integrable_mehlerHeatKernel_abs ht x x').mono'
    ((Continuous.measurable (by fun_prop)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_mehlerHeatKernel_abs t x x')).aestronglyMeasurable)
    (Eventually.of_forall fun a ↦ by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]; exact (abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t x x')).le)

private lemma grushinHeatKernel_parts {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    (grushinHeatKernel t x y x' y').re =
      (2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos ((y - y') * a) * mehlerHeatKernel |a| t x x' ∧
    (grushinHeatKernel t x y x' y').im =
      (2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.sin ((y - y') * a) * mehlerHeatKernel |a| t x x' := by
  have hint := integrable_grushin_integrand ht x y x' y'
  rw [grushinHeatKernel_def,
    show ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  refine ⟨?_, ?_⟩
  · change _ * Complex.reCLM _ = _; rw [← Complex.reCLM.integral_comp_comm hint]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_); dsimp only
    rw [show ∀ z : ℂ, Complex.reCLM z = z.re from fun _ ↦ rfl, mul_comm Complex.I,
      Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  · change _ * Complex.imCLM _ = _; rw [← Complex.imCLM.integral_comp_comm hint]; congr 1
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_); dsimp only
    rw [show ∀ z : ℂ, Complex.imCLM z = z.im from fun _ ↦ rfl, mul_comm Complex.I,
      Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring

/-- The imaginary part of `grushinHeatKernel` vanishes for `t > 0`. -/
theorem grushinHeatKernel_im_eq_zero (t x y x' y' : ℝ) (ht : 0 < t) :
    (grushinHeatKernel t x y x' y').im = 0 := by
  rw [(grushinHeatKernel_parts ht x y x' y').2]
  have hneg : ∫ a : ℝ, Real.sin ((y - y') * a) * mehlerHeatKernel |a| t x x' =
      -∫ a : ℝ, Real.sin ((y - y') * a) * mehlerHeatKernel |a| t x x' := by
    conv_lhs => rw [← integral_neg_eq_self]
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun a ↦ by simp [mul_neg, abs_neg])
  have hodd : ∫ a : ℝ, Real.sin ((y - y') * a) * mehlerHeatKernel |a| t x x' = 0 := by linarith
  rw [hodd, mul_zero]

/-- Cosine Fourier integral representation of `grushinHeatKernelReal` for `t > 0`. -/
theorem grushinHeatKernelReal_eq_cos (t x y x' y' : ℝ) (ht : 0 < t) :
    grushinHeatKernelReal t x y x' y' =
      (2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos ((y - y') * a) * mehlerHeatKernel |a| t x x' := by
  rw [grushinHeatKernelReal_def, (grushinHeatKernel_parts ht x y x' y').1]

private lemma integral_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    ∫ a : ℝ, Real.exp (-c * |a|) = 2 / c := by
  have h1 : ∫ a in Iic (0 : ℝ), Real.exp (-c * |a|) = 1 / c := by
    rw [setIntegral_congr_fun measurableSet_Iic fun a ha ↦ by
      rw [abs_of_nonpos ha, mul_neg, neg_mul, neg_neg], integral_exp_mul_Iic hc 0, mul_zero,
      Real.exp_zero, one_div]
  have h2 : ∫ a in Ioi (0 : ℝ), Real.exp (-c * |a|) = 1 / c := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun a ha ↦ by rw [abs_of_pos ha],
      integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0, mul_zero, Real.exp_zero]; ring
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union (Iic_disjoint_Ioi
    le_rfl) measurableSet_Ioi (integrable_exp_neg_mul_abs hc).integrableOn
    (integrable_exp_neg_mul_abs hc).integrableOn, h1, h2]; ring

/-- Uniform spatial `L^∞` bound for `grushinHeatKernelReal t x y x' y'` when `t > 0`. -/
theorem grushinHeatKernelReal_le_bound {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    |grushinHeatKernelReal t x y x' y'| ≤
      (2 * Real.pi)⁻¹ * ((Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) *
        (1 + 4 / t) * (8 / t)) := by
  rw [grushinHeatKernelReal_eq_cos t x y x' y' ht, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let C := Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2
  have hpt : ∀ a : ℝ, ‖Real.cos ((y - y') * a) * mehlerHeatKernel |a| t x x'‖ ≤
      (C * (1 + 4 / t)) * Real.exp (-(t / 4) * |a|) := fun a ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t x x')]
    have hexp_1a : 1 + |a| ≤ (1 + 4 / t) * Real.exp ((t / 4) * |a|) := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((t / 4) * |a|)] :
        (t / 4) * |a| ≤ Real.exp ((t / 4) * |a|)) (by positivity : 0 ≤ 4 / t)
      rw [← mul_assoc, show 4 / t * (t / 4) = 1 by field_simp [ht.ne'], one_mul] at h1
      nlinarith [Real.one_le_exp (by positivity : 0 ≤ (t / 4) * |a|)]
    have hE : Real.exp (-(t / 4) * |a|) = Real.exp (t / 4 * |a|) * Real.exp (-(t / 2) * |a|) := by
      rw [← Real.exp_add]; congr 1; ring
    exact ((mul_le_of_le_one_left (mehlerHeatKernel_abs_nonneg _ _ _ _)
      (Real.abs_cos_le_one _)).trans (mehlerHeatKernel_abs_le ht a x x')).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_1a (by positivity))
        (Real.exp_pos _).le).trans_eq (by rw [hE]; dsimp only [C]; ring))
  have hnorm := (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_cos_mehler ht x x' (y - y')).norm
    ((integrable_exp_neg_mul_abs (by positivity : 0 < t / 4)).const_mul (C * (1 + 4 / t))) hpt)
  rw [Real.norm_eq_abs, integral_const_mul, integral_exp_neg_mul_abs (by positivity : 0 < t / 4)]
    at hnorm
  linarith [show (C * (1 + 4 / t)) * (2 / (t / 4)) = C * (1 + 4 / t) * (8 / t) by ring]

/-- Joint continuity of `(t, x, y, x', y') ↦ grushinHeatKernelReal t x y x' y'` on `t > 0`. -/
theorem grushinHeatKernelReal_continuousOn :
    ContinuousOn
      (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ grushinHeatKernelReal p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Ioi 0 ×ˢ univ) := by
  intro p₀ hp₀; have ht : 0 < p₀.1 := hp₀.1
  let S : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := Icc (p₀.1 / 2) (3 * p₀.1 / 2) ×ˢ univ
  have hS : S ∈ 𝓝 p₀ := prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) univ_mem
  let C := Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * p₀.1) + 2
  let F : (ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ → ℝ :=
    fun p a ↦ Real.cos ((p.2.2.1 - p.2.2.2.2) * a) * mehlerHeatKernel |a| p.1 p.2.1 p.2.2.2.1
  have h_tendsto : ContinuousAt (fun p ↦ ∫ a : ℝ, F p a) p₀ := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun a ↦ C * (1 + |a|) * Real.exp (-(p₀.1 / 2) * |a|)) (Eventually.mono hS fun p _ ↦
        (measurable_cos_mul _
          (measurable_mehlerHeatKernel_abs p.1 p.2.1 p.2.2.2.1)).aestronglyMeasurable)
      (Eventually.mono hS fun p hp ↦ Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs]; exact abs_cos_mul_le ((abs_of_nonneg (mehlerHeatKernel_abs_nonneg
          _ _ _ _)).symm ▸ mehlerHeatKernel_abs_le_of_half_le ht hp.1.1 a _ _))
      (by simpa [mul_assoc, pow_one] using
        (integrable_one_add_abs_pow_mul_exp (by positivity : 0 < p₀.1 / 2) 1).const_mul C)
      ((by rw [ae_iff]; simp : ∀ᵐ a ∂volume, a ≠ (0 : ℝ)).mono fun a ha ↦ ?_)
    have hS_pos := sinh_pos_of_pos (mul_pos (mul_pos two_pos (abs_pos.mpr ha)) ht)
    have hS_c : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ × ℝ ↦ Real.sinh (2 * |a| * p.1)) p₀ :=
      (Real.continuous_sinh.comp (by fun_prop)).continuousAt
    refine (Continuous.continuousAt (by fun_prop)).mul ?_; simp only [mehlerHeatKernel_def]
    exact (continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp hS_c)
      (Real.sqrt_pos.mpr hS_pos).ne').mul (Real.continuous_exp.continuousAt.comp
        (((Continuous.continuousAt (by fun_prop)).mul ((Continuous.continuousAt (by fun_prop)).div
          hS_c hS_pos.ne')).add ((Continuous.continuousAt (by fun_prop)).div hS_c hS_pos.ne')))
  exact ((h_tendsto.const_mul (2 * Real.pi)⁻¹).congr (Eventually.mono hS fun p hp ↦
    (grushinHeatKernelReal_eq_cos p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      (by linarith [hp.1.1])).symm)).continuousWithinAt

private lemma hasDerivAt_cos_integral_of_bound {p₀ r c C : ℝ} (hr : 0 < r) (hc : 0 < c) (k : ℕ)
    {F F' : ℝ → ℝ → ℝ} (hFm : ∀ p ∈ Icc (p₀ - r) (p₀ + r), Measurable (F p))
    (hF'm : Measurable (F' p₀)) (hFi : Integrable (F p₀) volume)
    (hb : ∀ p ∈ Icc (p₀ - r) (p₀ + r), ∀ a : ℝ,
      |F' p a| ≤ C * (1 + |a|) ^ k * Real.exp (-c * |a|))
    (hd : ∀ a : ℝ, ∀ p ∈ Icc (p₀ - r) (p₀ + r), HasDerivAt (fun z ↦ F z a) (F' p a) p) :
    HasDerivAt (fun p ↦ (2 * Real.pi)⁻¹ * ∫ a : ℝ, F p a)
      ((2 * Real.pi)⁻¹ * ∫ a : ℝ, F' p₀ a) p₀ := by
  have hI : Icc (p₀ - r) (p₀ + r) ∈ 𝓝 p₀ := Icc_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI (Eventually.mono hI fun p hp ↦
    (hFm p hp).aestronglyMeasurable) hFi hF'm.aestronglyMeasurable
    (Eventually.of_forall fun a p hp ↦ by
      simpa only [Real.norm_eq_abs, mul_assoc] using hb p hp a)
    ((integrable_one_add_abs_pow_mul_exp hc k).const_mul C)
    (Eventually.of_forall hd)).2.const_mul _

private lemma hasDerivAt_cos_mul_integral {p₀ r c C y₀ : ℝ} (hr : 0 < r) (hc : 0 < c) (k : ℕ)
    {K K' : ℝ → ℝ → ℝ} (hKm : ∀ p ∈ Icc (p₀ - r) (p₀ + r), Measurable (K p))
    (hK'm : Measurable (K' p₀)) (hKi : Integrable (fun a ↦ Real.cos (y₀ * a) * K p₀ a) volume)
    (hb : ∀ p ∈ Icc (p₀ - r) (p₀ + r), ∀ a, |K' p a| ≤ C * (1 + |a|) ^ k * Real.exp (-c * |a|))
    (hd : ∀ a, ∀ p ∈ Icc (p₀ - r) (p₀ + r), HasDerivAt (fun z ↦ K z a) (K' p a) p) :
    HasDerivAt (fun p ↦ (2 * Real.pi)⁻¹ * ∫ a, Real.cos (y₀ * a) * K p a)
      ((2 * Real.pi)⁻¹ * ∫ a, Real.cos (y₀ * a) * K' p₀ a) p₀ :=
  hasDerivAt_cos_integral_of_bound hr hc k (fun p hp ↦ measurable_cos_mul y₀ (hKm p hp))
    (measurable_cos_mul y₀ hK'm) hKi (fun p hp a ↦ abs_cos_mul_le (hb p hp a))
    (fun a p hp ↦ (hd a p hp).const_mul _)

/-- Time derivative of `grushinHeatKernelReal` for `t > 0`. -/
theorem grushinHeatKernelReal_hasDerivAt_t {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    HasDerivAt (fun s ↦ grushinHeatKernelReal s x y x' y')
      ((2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos ((y - y') * a) *
        deriv (fun s ↦ mehlerHeatKernel |a| s x x') t) t := by
  have hd := hasDerivAt_cos_mul_integral (p₀ := t) (r := t / 2) (by positivity) (by positivity :
    0 < t / 2) 2 (y₀ := y - y') (K := fun s a ↦ mehlerHeatKernel |a| s x x')
    (K' := fun s a ↦ dtKernel a s x x') (C := (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2)
      * (t⁻¹ + 1 + (x ^ 2 + x' ^ 2) * t⁻¹ ^ 2 + 2 * t⁻¹ * (t⁻¹ + 1) * |x * x'|))
    (fun s _ ↦ measurable_mehlerHeatKernel_abs s x x') (measurable_dtKernel t x x')
    (integrable_cos_mehler ht x x' (y - y'))
    (fun s hs a ↦ abs_dtKernel_le ht (by linarith [hs.1]) a x x')
    fun a s hs ↦ hasDerivAt_t_mehlerHeatKernel_abs (by linarith [hs.1]) x x'
  simp_rw [fun a ↦ (hasDerivAt_t_mehlerHeatKernel_abs (a := a) ht x x').deriv]
  exact hd.congr_of_eventuallyEq
    (Eventually.mono (Icc_mem_nhds (by linarith : t - t / 2 < t) (by linarith : t < t + t / 2))
      fun s hs ↦ grushinHeatKernelReal_eq_cos s x y x' y' (by linarith [hs.1]))

/-- First spatial `x`-derivative of `grushinHeatKernelReal` for `t > 0`. -/
theorem grushinHeatKernelReal_hasDerivAt_x {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    HasDerivAt (fun z ↦ grushinHeatKernelReal t z y x' y')
      ((2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos ((y - y') * a) *
        deriv (fun z ↦ mehlerHeatKernel |a| t z x') x) x := by
  have hd := hasDerivAt_cos_mul_integral (p₀ := x) (r := 1) zero_lt_one
    (by positivity : 0 < t / 2) 2 (y₀ := y - y') (K := fun z a ↦ mehlerHeatKernel |a| t z x')
    (K' := fun z a ↦ dxKernel a t z x')
    (C := (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) * ((t⁻¹ + 1) * (|x| + 1) +
      t⁻¹ * |x'|)) (fun z _ ↦ measurable_mehlerHeatKernel_abs t z x') (measurable_dxKernel t x x')
    (integrable_cos_mehler ht x x' (y - y')) (fun z hz a ↦ abs_dxKernel_le ht hz a)
    fun _ _ _ ↦ hasDerivAt_x_mehlerHeatKernel_abs ht _ x'
  simp_rw [fun a ↦ (hasDerivAt_x_mehlerHeatKernel_abs (a := a) ht x x').deriv]
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ grushinHeatKernelReal_eq_cos t z y x' y' ht)

/-- Second spatial `x`-derivative of `grushinHeatKernelReal` for `t > 0`. -/
theorem grushinHeatKernelReal_hasDerivAt_deriv_x {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    HasDerivAt (deriv fun z ↦ grushinHeatKernelReal t z y x' y')
      ((2 * Real.pi)⁻¹ * ∫ a : ℝ, Real.cos ((y - y') * a) *
        deriv (deriv fun z ↦ mehlerHeatKernel |a| t z x') x) x := by
  have hd := hasDerivAt_cos_mul_integral (p₀ := x) (r := 1) zero_lt_one
    (by positivity : 0 < t / 2) 3 (y₀ := y - y') (K := fun z a ↦ dxKernel a t z x')
    (K' := fun z a ↦ dxxKernel a t z x')
    (C := (Real.exp (1 / 2) / Real.sqrt (2 * Real.pi * t) + 2) * (((t⁻¹ + 1) * (|x| + 1) +
      t⁻¹ * |x'|) ^ 2 + (t⁻¹ + 1))) (fun z _ ↦ measurable_dxKernel t z x')
    (measurable_dxxKernel t x x') (integrable_cos_of_abs_le_exp _ (by positivity : 0 < t / 2) 2
      (y - y') (measurable_dxKernel t x x')
      fun a ↦ abs_dxKernel_le ht ⟨by linarith, by linarith⟩ a)
    (fun z hz a ↦ abs_dxxKernel_le ht hz a) fun _ _ _ ↦ hasDerivAt_dxKernel ht _ x'
  simp_rw [deriv_deriv_x_mehlerHeatKernel_abs_eq ht x x']
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  rw [(grushinHeatKernelReal_hasDerivAt_x ht z y x' y').deriv]
  simp_rw [fun a ↦ (hasDerivAt_x_mehlerHeatKernel_abs (a := a) ht z x').deriv]

private lemma hasDerivAt_sub_mul (y' a w : ℝ) : HasDerivAt (fun z ↦ (z - y') * a) a w :=
  (((hasDerivAt_id w).sub_const y').mul_const a).congr_deriv (by simp)
private lemma abs_neg_sin_le (d a : ℝ) : |-a * Real.sin (d * a)| ≤ 1 + |a| := by
  rw [abs_mul, abs_neg]; exact (mul_le_of_le_one_right (abs_nonneg _)
    (Real.abs_sin_le_one _)).trans (by linarith)
private lemma hasDerivAt_y_kernel_integral {t y : ℝ} (ht : 0 < t) (k : ℕ) (x x' : ℝ)
    (g g' : ℝ → ℝ → ℝ) (hgm : ∀ w, Measurable (g w)) (hg'm : Measurable (g' y))
    (hgi : Integrable (fun a ↦ g y a * mehlerHeatKernel |a| t x x') volume)
    (hb : ∀ w a, |g' w a| ≤ (1 + |a|) ^ k)
    (hd : ∀ a w, HasDerivAt (fun z ↦ g z a) (g' w a) w) :
    HasDerivAt (fun w ↦ (2 * Real.pi)⁻¹ * ∫ a, g w a * mehlerHeatKernel |a| t x x')
      ((2 * Real.pi)⁻¹ * ∫ a, g' y a * mehlerHeatKernel |a| t x x') y :=
  hasDerivAt_cos_integral_of_bound zero_lt_one (by positivity : 0 < t / 2) (k + 1)
    (fun w _ ↦ (hgm w).mul (measurable_mehlerHeatKernel_abs t x x')) (hg'm.mul
      (measurable_mehlerHeatKernel_abs t x x')) hgi (fun w _ a ↦ abs_mul_mehler_le ht k (hb w) a
        x x') (fun a w _ ↦ (hd a w).mul_const _)

/-- First spatial `y`-derivative of `grushinHeatKernelReal` for `t > 0`. -/
theorem grushinHeatKernelReal_hasDerivAt_y {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    HasDerivAt (fun w ↦ grushinHeatKernelReal t x w x' y')
      ((2 * Real.pi)⁻¹ * ∫ a : ℝ, (-a * Real.sin ((y - y') * a)) *
        mehlerHeatKernel |a| t x x') y :=
  (hasDerivAt_y_kernel_integral ht 1 x x' (fun w a ↦ Real.cos ((w - y') * a))
    (fun w a ↦ -a * Real.sin ((w - y') * a)) (fun _ ↦ Continuous.measurable (by fun_prop))
    (Continuous.measurable (by fun_prop)) (integrable_cos_mehler ht x x' (y - y'))
    (fun w b ↦ by simpa only [pow_one] using abs_neg_sin_le (w - y') b) fun a w ↦ by
      refine ((Real.hasDerivAt_cos ((w - y') * a)).comp w
        (hasDerivAt_sub_mul y' a w)).congr_deriv ?_; ring).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ grushinHeatKernelReal_eq_cos t x w x' y' ht)

/-- Second spatial `y`-derivative of `grushinHeatKernelReal` for `t > 0`. -/
theorem grushinHeatKernelReal_hasDerivAt_deriv_y {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    HasDerivAt (deriv fun w ↦ grushinHeatKernelReal t x w x' y')
      ((2 * Real.pi)⁻¹ * ∫ a : ℝ, (-a ^ 2 * Real.cos ((y - y') * a)) *
        mehlerHeatKernel |a| t x x') y :=
  (hasDerivAt_y_kernel_integral ht 2 x x' (fun w a ↦ -a * Real.sin ((w - y') * a))
    (fun w a ↦ -a ^ 2 * Real.cos ((w - y') * a)) (fun _ ↦ Continuous.measurable (by fun_prop))
    (Continuous.measurable (by fun_prop))
    (integrable_of_abs_le_exp _ (by positivity : 0 < t / 2) 2
      ((Continuous.measurable (by fun_prop)).mul (measurable_mehlerHeatKernel_abs t x x')) fun a ↦
        abs_mul_mehler_le ht 1 (fun b ↦ by simpa only [pow_one] using abs_neg_sin_le (y - y') b) a
          x x')
    (fun w b ↦ by
      rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg b)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)).trans
        (by rw [← sq_abs]; nlinarith [abs_nonneg b]))
    fun a w ↦ by
      refine (((Real.hasDerivAt_sin ((w - y') * a)).comp w
        (hasDerivAt_sub_mul y' a w)).const_mul (-a)).congr_deriv ?_; ring).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (grushinHeatKernelReal_hasDerivAt_y ht x w x' y').deriv)

/-- **Corollary 4.5 (Grushin Heat PDE)**: For `t > 0`, `grushinHeatKernelReal` satisfies the
Grushin heat equation `∂_t K̃ = (∂_x² + x² ∂_y²) K̃`. -/
theorem grushinHeatKernelReal_pde {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    deriv (fun s ↦ grushinHeatKernelReal s x y x' y') t =
      grushinOp (fun p ↦ grushinHeatKernelReal t p.1 p.2 x' y') (x, y) := by
  rw [(grushinHeatKernelReal_hasDerivAt_t ht x y x' y').deriv, grushinOp_apply,
    (grushinHeatKernelReal_hasDerivAt_deriv_x ht x y x' y').deriv,
    (grushinHeatKernelReal_hasDerivAt_deriv_y ht x y x' y').deriv]
  have hint_xx : Integrable (fun a : ℝ ↦ Real.cos ((y - y') * a) *
      deriv (deriv fun z ↦ mehlerHeatKernel |a| t z x') x) volume := by
    simp_rw [deriv_deriv_x_mehlerHeatKernel_abs_eq ht x x']
    exact integrable_cos_of_abs_le_exp _ (by positivity : 0 < t / 2) 3 (y - y')
      (measurable_dxxKernel t x x') fun a ↦ abs_dxxKernel_le ht ⟨by linarith, by linarith⟩ a
  have hint_yy : Integrable (fun a : ℝ ↦ (-a ^ 2 * Real.cos ((y - y') * a)) *
      mehlerHeatKernel |a| t x x') volume :=
    (integrable_sq_mul_mehlerHeatKernel_abs ht x x').mono ((Continuous.measurable (by fun_prop :
      Continuous fun a : ℝ ↦ -a ^ 2 * Real.cos ((y - y') * a))).mul
      (measurable_mehlerHeatKernel_abs t x x')).aestronglyMeasurable
      (Eventually.of_forall fun a ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a),
          abs_of_nonneg (mehlerHeatKernel_abs_nonneg a t x x')]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
          (Real.abs_cos_le_one _)) (mehlerHeatKernel_abs_nonneg _ _ _ _))
  have hcongr : (∫ a : ℝ, Real.cos ((y - y') * a) *
        deriv (fun s ↦ mehlerHeatKernel |a| s x x') t) =
      ∫ a : ℝ, Real.cos ((y - y') * a) *
          deriv (deriv fun z ↦ mehlerHeatKernel |a| t z x') x +
        x ^ 2 * ((-a ^ 2 * Real.cos ((y - y') * a)) * mehlerHeatKernel |a| t x x') := by
    congr 1; ext a
    by_cases ha : a = 0
    · subst ha; simp [mehlerHeatKernel_def]
    · have hpde := mehlerHeatKernel_pde (abs_pos.mpr ha) ht x x'
      rw [harmonicOscOpReal_apply, sq_abs] at hpde; rw [hpde]; ring
  rw [hcongr, integral_add hint_xx (hint_yy.const_mul (x ^ 2)), integral_const_mul]; ring

/-- Canonical `TauCeti.PDE.grushinLaplacian 1` form of `grushinHeatKernelReal_pde`. -/
theorem grushinHeatKernelReal_pde_tauCeti {t : ℝ} (ht : 0 < t) (x y x' y' : ℝ) :
    deriv (fun s ↦ grushinHeatKernelReal s x y x' y') t =
      PaperLib.PDE.grushinLaplacian 1
        (fun z ↦ grushinHeatKernelReal t (euclid1Equiv z.1) (euclid1Equiv z.2) x' y')
        (euclid1Equiv.symm x, euclid1Equiv.symm y) := by
  rw [grushinHeatKernelReal_pde ht x y x' y', grushinOp_eq_tauCeti_grushinLaplacian]

/-- **Case 1 Disproof for Literal `(4.4)` in Corollary 4.5**: Using `literalHeatKernel44` in the
Corollary 4.5 Fourier integral yields a non-integrable integrand at `(1, 2, 0, 0, 0)`. -/
theorem grushinHeatKernel_literal_44_not_integrable :
    ¬ Integrable (fun a : ℝ ↦ Complex.exp (Complex.I * (((0 - 0) * a : ℝ) : ℂ)) *
      (literalHeatKernel44 a 1 2 0 : ℂ)) volume := by
  intro hint; let c₀ := Real.sqrt (2 / Real.pi) * Real.exp 1
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Ici 1) volume := by
    refine hint.integrableOn.norm.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with a (ha1 : 1 ≤ a)
    have hd_pos : 0 < Real.exp (2 * a) - Real.exp (-2 * a) := by
      linarith [Real.exp_lt_exp.mpr (by linarith : -2 * a < 2 * a)]
    have hrpow : Real.exp (-a) ≤ (Real.exp (2 * a) - Real.exp (-2 * a)) ^ (-(1 / 2 : ℝ)) := by
      rw [show Real.exp (-a) = (Real.exp (2 * a)) ^ (-(1 / 2 : ℝ)) by
          rw [← Real.exp_mul]; congr 1; ring,
        Real.rpow_neg hd_pos.le, Real.rpow_neg (Real.exp_pos _).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos _) (Real.rpow_le_rpow hd_pos.le
        (by linarith [Real.exp_pos (-2 * a)]) (by norm_num))
    have hexp_ge : Real.exp (2 * a) ≤ Real.exp ((Real.exp (a * 1) * 2 - Real.exp (-a * 1) * 0) ^ 2
        / (Real.exp (2 * a * 1) - Real.exp (-2 * a * 1)) + a / 2 * (2 ^ 2 - 0 ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_; simp only [mul_one, mul_zero, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linarith [div_nonneg (sq_nonneg (Real.exp a * 2)) hd_pos.le]
    have hk_ge : a * Real.sqrt (2 / Real.pi) * Real.exp a ≤ literalHeatKernel44 a 1 2 0 := by
      rw [literalHeatKernel44_def, show a * Real.sqrt (2 / Real.pi) * Real.exp a =
          a * Real.sqrt (2 / Real.pi) * Real.exp (-a) * Real.exp (2 * a) by
        rw [mul_assoc (a * Real.sqrt (2 / Real.pi)), ← Real.exp_add]; congr 2; ring]
      simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hrpow
        (by positivity : 0 ≤ a * Real.sqrt (2 / Real.pi))) hexp_ge (Real.exp_pos _).le
        (by positivity)
    have hlow : c₀ ≤ a * Real.sqrt (2 / Real.pi) * Real.exp a :=
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ha1).trans
        (le_mul_of_one_le_left (Real.exp_pos _).le ha1)) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hle := hlow.trans hk_ge
    simpa [abs_of_nonneg ((by positivity : 0 ≤ c₀).trans hle),
      abs_of_nonneg (by positivity : 0 ≤ c₀)] using hle
  rw [integrableOn_const_iff, Real.volume_Ici] at hconst_int; rcases hconst_int with hzero | hlt
  · exact (by positivity : 0 < c₀).ne' (eNorm_eq_zero.mp hzero)
  · exact lt_irrefl _ hlt

end Papers.arxiv_1209_5572
