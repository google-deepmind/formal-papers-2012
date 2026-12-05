module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. C. Yen, R. E. Taam, Ken H. C. Yeh, K. C.
   Chang (compiled TeX: K. C. Jea), "Self-gravitational force calculation of infinitesimally thin
   gaseous disks", arXiv:1210.1912 (v1), https://arxiv.org/abs/1210.1912, DOI:
   https://doi.org/10.1016/j.jcp.2012.08.003. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode, Sections 5-6).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1210_1912.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.Compact

/-!
# Off-Origin 3D Harmonicity and Far-Field Potential Decay

This module establishes the off-origin harmonicity of the 3D Newtonian fundamental kernel and the
far-field spatial decay of the 3D thin-disk gravitational potential under standard Lean axioms.

## Main declarations

* `laplacian3D_newtonianKernel3D_eq_zero`, `thinDiskPotential3D`, `thinDiskPotential3D_def`,
  `thinDiskPotential3D_apply`, `thinDiskPotential3D_zero`, `abs_thinDiskPotential3D_le`,
  `tendsto_thinDiskPotential3D_cocompact`.

## Source correspondence

* `manuscriptR2T2.tex` (`arXiv:1210.1912v1`, Section 1,
  `\label{DPGBC}`, lines 123–144): `laplacian3D_newtonianKernel3D_eq_zero`,
  `thinDiskPotential3D`, `thinDiskPotential3D_zero`, `abs_thinDiskPotential3D_le`,
  `tendsto_thinDiskPotential3D_cocompact`.

-/

public section

open MeasureTheory Set Filter

namespace Papers.arxiv_1210_1912

/-! ### Off-Origin Fundamental Kernel Harmonicity and Far-Field Potential Decay -/

private lemma hasDerivAt_sq_add_const (s c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 2 + c) (2 * s) s := by
  convert ((hasDerivAt_id' s).pow 2).add_const c using 1
  ring

private lemma deriv_deriv_inv_sqrt_sq_add {x c : ℝ} (h : 0 < x ^ 2 + c) :
    deriv (deriv (fun s : ℝ ↦ (Real.sqrt (s ^ 2 + c))⁻¹)) x =
      (2 * x ^ 2 - c) / (x ^ 2 + c) ^ ((5 : ℝ) / 2) := by
  have hopen : IsOpen {s : ℝ | 0 < s ^ 2 + c} :=
    isOpen_lt continuous_const ((continuous_pow 2).add continuous_const)
  have hd1 : ∀ s : ℝ, 0 < s ^ 2 + c →
      HasDerivAt (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + c))⁻¹)
        (-s * (s ^ 2 + c) ^ (-(3 : ℝ) / 2)) s := by
    intro s hs
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + c))
        (s / Real.sqrt (s ^ 2 + c)) s := by
      convert (Real.hasDerivAt_sqrt hs.ne').comp s (hasDerivAt_sq_add_const s c) using 1
      · ext t; rfl
      · ring
    have hs_sqrt : 0 < Real.sqrt (s ^ 2 + c) := Real.sqrt_pos.mpr hs
    convert hsqrt.inv hs_sqrt.ne' using 1
    have hrpow : (s ^ 2 + c) ^ (-(3 : ℝ) / 2) = ((s ^ 2 + c) * Real.sqrt (s ^ 2 + c))⁻¹ := by
      rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hs.le,
        show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hs, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    rw [hrpow, Real.sq_sqrt hs.le]
    have h1 : s ^ 2 + c ≠ 0 := hs.ne'
    have h2 : Real.sqrt (s ^ 2 + c) ≠ 0 := hs_sqrt.ne'
    field_simp
  have hev : deriv (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + c))⁻¹) =ᶠ[nhds x]
      fun s : ℝ ↦ -s * (s ^ 2 + c) ^ (-(3 : ℝ) / 2) := by
    filter_upwards [hopen.mem_nhds h] with s hs using (hd1 s hs).deriv
  rw [hev.deriv_eq]
  have hrpow2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + c) ^ (-(3 : ℝ) / 2))
      ((-(3 : ℝ) / 2) * (x ^ 2 + c) ^ (-(5 : ℝ) / 2) * (2 * x)) x := by
    convert (Real.hasDerivAt_rpow_const (p := -(3 : ℝ) / 2) (Or.inl h.ne')).comp x
      (hasDerivAt_sq_add_const x c) using 1
    · ext s; rfl
    · rw [show -(3 : ℝ) / 2 - 1 = -(5 : ℝ) / 2 by norm_num]
  have hprod : HasDerivAt (fun s : ℝ ↦ -s * (s ^ 2 + c) ^ (-(3 : ℝ) / 2))
      ((-1) * (x ^ 2 + c) ^ (-(3 : ℝ) / 2) +
        (-x) * ((-(3 : ℝ) / 2) * (x ^ 2 + c) ^ (-(5 : ℝ) / 2) * (2 * x))) x :=
    (hasDerivAt_id' x).neg.mul hrpow2
  rw [hprod.deriv]
  have hp3 : (x ^ 2 + c) ^ (-(3 : ℝ) / 2) = (x ^ 2 + c) * (x ^ 2 + c) ^ (-(5 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' h.le (by norm_num)]; congr 1; norm_num
  have hp5 : (x ^ 2 + c) ^ (-(5 : ℝ) / 2) = ((x ^ 2 + c) ^ ((5 : ℝ) / 2))⁻¹ := by
    rw [show -(5 : ℝ) / 2 = -((5 : ℝ) / 2) by ring, Real.rpow_neg h.le]
  rw [hp3, hp5]; ring

/-- Off-origin 3D harmonicity of the Newtonian fundamental kernel:
$\Delta \mathcal{K}(x, y, z) = 0$ whenever $x^2 + y^2 + z^2 \neq 0$. -/
theorem laplacian3D_newtonianKernel3D_eq_zero {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0) :
    laplacian3D newtonianKernel3D x y z = 0 := by
  have hpos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := lt_of_le_of_ne (by positivity) h.symm
  rw [laplacian3D_apply]
  have hx : (fun s : ℝ ↦ newtonianKernel3D s y z) =
      fun s : ℝ ↦ (Real.sqrt (s ^ 2 + (y ^ 2 + z ^ 2)))⁻¹ := by
    ext s; rw [newtonianKernel3D_apply]; ring_nf
  have hy : (fun s : ℝ ↦ newtonianKernel3D x s z) =
      fun s : ℝ ↦ (Real.sqrt (s ^ 2 + (x ^ 2 + z ^ 2)))⁻¹ := by
    ext s; rw [newtonianKernel3D_apply]; ring_nf
  have hz : (fun s : ℝ ↦ newtonianKernel3D x y s) =
      fun s : ℝ ↦ (Real.sqrt (s ^ 2 + (x ^ 2 + y ^ 2)))⁻¹ := by
    ext s; rw [newtonianKernel3D_apply]; ring_nf
  rw [hx, hy, hz,
    deriv_deriv_inv_sqrt_sq_add (by linarith : 0 < x ^ 2 + (y ^ 2 + z ^ 2)),
    deriv_deriv_inv_sqrt_sq_add (by linarith : 0 < y ^ 2 + (x ^ 2 + z ^ 2)),
    deriv_deriv_inv_sqrt_sq_add (by linarith : 0 < z ^ 2 + (x ^ 2 + y ^ 2)),
    show x ^ 2 + (y ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 by ring,
    show y ^ 2 + (x ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 by ring,
    show z ^ 2 + (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 by ring]
  ring

/-- Three-dimensional gravitational potential of an infinitesimally thin disk in the $z = 0$ plane
with surface density $\sigma$ and constant $G$:
$\Phi(x, y, z) = -G \iint \mathcal{K}(\bar x - x, \bar y - y, -z)\,\sigma(\bar x, \bar y)$. -/
noncomputable def thinDiskPotential3D (G : ℝ) (σ : ℝ × ℝ → ℝ) (x y z : ℝ) : ℝ :=
  -G * ∫ p : ℝ × ℝ, newtonianKernel3D (p.1 - x) (p.2 - y) (-z) * σ p
theorem thinDiskPotential3D_def (G : ℝ) (σ : ℝ × ℝ → ℝ) : thinDiskPotential3D G σ =
    fun x y z ↦ -G * ∫ p : ℝ × ℝ, newtonianKernel3D (p.1 - x) (p.2 - y) (-z) * σ p := by rfl
@[simp, grind =] theorem thinDiskPotential3D_apply (G : ℝ) (σ : ℝ × ℝ → ℝ) (x y z : ℝ) :
    thinDiskPotential3D G σ x y z =
      -G * ∫ p : ℝ × ℝ, newtonianKernel3D (p.1 - x) (p.2 - y) (-z) * σ p := by rfl

/-- Restricting `thinDiskPotential3D` to the disk midplane $z = 0$ recovers `thinDiskPotential`. -/
theorem thinDiskPotential3D_zero (G : ℝ) (σ : ℝ × ℝ → ℝ) (x y : ℝ) :
    thinDiskPotential3D G σ x y 0 = thinDiskPotential G σ x y := by
  simp only [thinDiskPotential3D_apply, thinDiskPotential_apply, neg_zero, newtonianKernel3D_zero]

/-- Quantitative $O(|\vec{x}|^{-1})$ far-field decay of `thinDiskPotential3D`: if $\sigma$ is
integrable and vanishes outside $[-M, M]^2$ ($M > 0$), then for $\sqrt{x^2+y^2+z^2} > \sqrt{2} M$,
$|\Phi(x, y, z)| \le |G| \cdot (\iint |\sigma|) / (\sqrt{x^2 + y^2 + z^2} - \sqrt{2} M)$. -/
theorem abs_thinDiskPotential3D_le (G : ℝ) {σ : ℝ × ℝ → ℝ} {M x y z : ℝ}
    (hσ : Integrable σ volume) (hM : 0 < M)
    (hsupp : ∀ p ∉ Icc (-M) M ×ˢ Icc (-M) M, σ p = 0)
    (hr : Real.sqrt 2 * M < Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) :
    |thinDiskPotential3D G σ x y z| ≤
      |G| * (∫ p : ℝ × ℝ, |σ p|) / (Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) - Real.sqrt 2 * M) := by
  set R : ℝ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
  have hdiff : 0 < R - Real.sqrt 2 * M := sub_pos.mpr hr
  have hR2 : R ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hpt : ∀ p : ℝ × ℝ,
      ‖newtonianKernel3D (p.1 - x) (p.2 - y) (-z) * σ p‖ ≤ (R - Real.sqrt 2 * M)⁻¹ * |σ p| := by
    intro p
    by_cases hp : p ∈ Icc (-M) M ×ˢ Icc (-M) M
    · rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      set ρp : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
      have hρ2 : ρp ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
      have hp_le : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * M ^ 2 := by
        have h1 : p.1 ^ 2 ≤ M ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hM]; exact abs_le.mpr ⟨hx1, hx2⟩)
        have h2 : p.2 ^ 2 ≤ M ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hM]; exact abs_le.mpr ⟨hy1, hy2⟩)
        linarith
      have hρ_le : ρp ≤ Real.sqrt 2 * M := by
        calc ρp ≤ Real.sqrt (2 * M ^ 2) := Real.sqrt_le_sqrt hp_le
          _ = Real.sqrt 2 * M := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hM.le]
      have hcs : p.1 * x + p.2 * y ≤ ρp * R := by
        have hsq : (p.1 * x + p.2 * y) ^ 2 ≤ (ρp * R) ^ 2 := by
          rw [mul_pow, hρ2, hR2]
          nlinarith [sq_nonneg (p.1 * y - p.2 * x), sq_nonneg (p.1 * z), sq_nonneg (p.2 * z)]
        exact le_of_abs_le (by
          rwa [← Real.sqrt_sq_eq_abs,
            ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
            Real.sqrt_le_sqrt_iff (by positivity)])
      have hdist2 : (R - Real.sqrt 2 * M) ^ 2 ≤ (p.1 - x) ^ 2 + (p.2 - y) ^ 2 + (-z) ^ 2 := by
        have h1 : (R - Real.sqrt 2 * M) ^ 2 ≤ (R - ρp) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2)]) (by linarith)
        exact h1.trans (by nlinarith [hρ2, hR2, hcs])
      have hsqrt_ge : R - Real.sqrt 2 * M ≤
          Real.sqrt ((p.1 - x) ^ 2 + (p.2 - y) ^ 2 + (-z) ^ 2) := by
        rw [← Real.sqrt_sq hdiff.le]; exact Real.sqrt_le_sqrt hdist2
      rw [Real.norm_eq_abs, abs_mul, newtonianKernel3D_apply,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hdiff hsqrt_ge) (abs_nonneg _)
    · rw [hsupp p hp, mul_zero, norm_zero, abs_zero, mul_zero]
  have hInt_le : ‖∫ p : ℝ × ℝ, newtonianKernel3D (p.1 - x) (p.2 - y) (-z) * σ p‖ ≤
      (R - Real.sqrt 2 * M)⁻¹ * ∫ p : ℝ × ℝ, |σ p| := by
    calc ‖∫ p : ℝ × ℝ, newtonianKernel3D (p.1 - x) (p.2 - y) (-z) * σ p‖
        ≤ ∫ p : ℝ × ℝ, (R - Real.sqrt 2 * M)⁻¹ * |σ p| :=
          norm_integral_le_of_norm_le (hσ.norm.const_mul _) (Eventually.of_forall hpt)
      _ = (R - Real.sqrt 2 * M)⁻¹ * ∫ p : ℝ × ℝ, |σ p| := integral_const_mul _ _
  rw [thinDiskPotential3D_apply, abs_mul, abs_neg, ← Real.norm_eq_abs (∫ _, _)]
  calc |G| * ‖∫ p : ℝ × ℝ, newtonianKernel3D (p.1 - x) (p.2 - y) (-z) * σ p‖
      ≤ |G| * ((R - Real.sqrt 2 * M)⁻¹ * ∫ p : ℝ × ℝ, |σ p|) :=
        mul_le_mul_of_nonneg_left hInt_le (abs_nonneg G)
    _ = |G| * (∫ p : ℝ × ℝ, |σ p|) / (R - Real.sqrt 2 * M) := by ring

/-- Spatial-infinity boundary condition $\lim_{|\vec{x}| \to \infty} \Phi(\vec{x}) = 0$ along the
cocompact filter on $\mathbb{R}^3$ for any integrable compactly supported surface density. -/
theorem tendsto_thinDiskPotential3D_cocompact (G : ℝ) {σ : ℝ × ℝ → ℝ} {M : ℝ}
    (hσ : Integrable σ volume) (hM : 0 < M)
    (hsupp : ∀ p ∉ Icc (-M) M ×ˢ Icc (-M) M, σ p = 0) :
    Tendsto (fun q : ℝ × ℝ × ℝ ↦ thinDiskPotential3D G σ q.1 q.2.1 q.2.2)
      (cocompact (ℝ × ℝ × ℝ)) (nhds 0) := by
  set r3 : ℝ × ℝ × ℝ → ℝ := fun q ↦ Real.sqrt (q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)
  have hr_top : Tendsto r3 (cocompact (ℝ × ℝ × ℝ)) atTop := by
    rw [tendsto_atTop]; intro b; set B : ℝ := max b 0
    refine Filter.mem_cocompact.mpr
      ⟨Icc (-B) B ×ˢ (Icc (-B) B ×ˢ Icc (-B) B),
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), fun q hnot ↦ ?_⟩
    by_contra hlt
    have hrB : r3 q ≤ B := (lt_of_not_ge hlt).le.trans (le_max_left b 0)
    have hqB : q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ≤ B ^ 2 := by
      simpa only [r3, Real.sq_sqrt (by positivity : 0 ≤ q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)]
        using pow_le_pow_left₀ (Real.sqrt_nonneg _) hrB 2
    have hB0 : 0 ≤ B := le_max_right b 0
    have hcoord : ∀ {u v w : ℝ}, u ^ 2 + v ^ 2 + w ^ 2 ≤ B ^ 2 → u ∈ Icc (-B) B :=
      fun {u v w} h ↦ abs_le.mp <| by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hB0]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg v, sq_nonneg w])
    exact hnot ⟨@hcoord q.1 q.2.1 q.2.2 hqB,
      @hcoord q.2.1 q.1 q.2.2 (by linarith),
      @hcoord q.2.2 q.1 q.2.1 (by linarith)⟩
  have hsub_top : Tendsto (fun q ↦ r3 q - Real.sqrt 2 * M) (cocompact (ℝ × ℝ × ℝ)) atTop :=
    (tendsto_atTop_add_const_right _ (-(Real.sqrt 2 * M)) hr_top).congr
      fun _ ↦ (sub_eq_add_neg _ _).symm
  have hmaj : Tendsto (fun q ↦ |G| * (∫ p, |σ p|) / (r3 q - Real.sqrt 2 * M))
      (cocompact (ℝ × ℝ × ℝ)) (nhds 0) := by
    have hm := (tendsto_const_nhds (x := |G| * ∫ p, |σ p|)).mul
      (tendsto_inv_atTop_zero.comp hsub_top)
    rw [mul_zero] at hm
    exact hm.congr fun _ ↦ (div_eq_mul_inv _ _).symm
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [hr_top.eventually_gt_atTop (Real.sqrt 2 * M)] with q hq
  rw [Real.norm_eq_abs]; exact abs_thinDiskPotential3D_le G hσ hM hsupp hq

end Papers.arxiv_1210_1912
