/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Upper Half-Space $\mathbb{H}^3$ and $\mathrm{SL}_2(\mathbb{C})$ Action (Section 4)

Formalizes the upper half-space model $\mathbb{H}^3 = \mathbb{C} \times \mathbb{R}_{>0}$,
the Poincaré extension action of $\mathrm{SL}_2(\mathbb{C})$ on $\mathbb{H}^3$,
identity and associativity laws, and $\mathrm{SL}_2(\mathbb{C})$-invariance of the
hyperbolic metric kernel $\cosh d(p, q) = 1 + \frac{|z_1 - z_2|^2 + (r_1 - r_2)^2}{2 r_1 r_2}$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-- A point $(z, r)$ in the hyperbolic upper half-space
$\mathbb{H}^3 = \mathbb{C} \times \mathbb{R}_{>0}$. -/
@[ext]
structure H3Point where
  /-- Horizontal complex coordinate $z \in \mathbb{C}$. -/
  z : ℂ
  /-- Vertical height coordinate $r > 0$. -/
  r : ℝ
  /-- Positivity of height $r > 0$. -/
  hr : 0 < r

/-- Denominator $|c z + d|^2 + |c|^2 r^2$ in the Poincaré extension of
$\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{C})$
acting on $(z, r) \in \mathbb{H}^3$. -/
@[expose] noncomputable def h3Denom (g : SpecialLinearGroup (Fin 2) ℂ) (p : H3Point) : ℝ :=
  Complex.normSq (g.val 1 0 * p.z + g.val 1 1) + Complex.normSq (g.val 1 0) * p.r ^ 2

theorem h3Denom_pos (g : SpecialLinearGroup (Fin 2) ℂ) (p : H3Point) :
    0 < h3Denom g p := by
  have hc_nn : 0 ≤ Complex.normSq (g.val 1 0) * p.r ^ 2 :=
    mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  have hcz_nn : 0 ≤ Complex.normSq (g.val 1 0 * p.z + g.val 1 1) := Complex.normSq_nonneg _
  by_contra hle
  push Not at hle
  dsimp only [h3Denom] at hle
  have h1 : Complex.normSq (g.val 1 0 * p.z + g.val 1 1) = 0 := by linarith
  have h2 : Complex.normSq (g.val 1 0) * p.r ^ 2 = 0 := by linarith
  have hc0 : g.val 1 0 = 0 := by
    have hr0 : p.r ^ 2 ≠ 0 := pow_ne_zero 2 p.hr.ne'
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hr0)
  have hd0 : g.val 1 1 = 0 := by
    have hcz0 := Complex.normSq_eq_zero.mp h1
    simpa [hc0] using hcz0
  have hdet := g.prop
  rw [Matrix.det_fin_two] at hdet
  simp [hc0, hd0] at hdet

/-- Poincaré extension action of $\mathrm{SL}_2(\mathbb{C})$ on $\mathbb{H}^3$. -/
@[expose] noncomputable def h3Act (g : SpecialLinearGroup (Fin 2) ℂ) (p : H3Point) : H3Point where
  z := ((g.val 0 0 * p.z + g.val 0 1) * starRingEnd ℂ (g.val 1 0 * p.z + g.val 1 1) +
      g.val 0 0 * starRingEnd ℂ (g.val 1 0) * (p.r ^ 2 : ℂ)) / (h3Denom g p : ℂ)
  r := p.r / h3Denom g p
  hr := div_pos p.hr (h3Denom_pos g p)

theorem h3Act_one (p : H3Point) : h3Act 1 p = p := by
  ext
  · simp [h3Act, h3Denom]
  · simp [h3Act, h3Denom]

private def toQuatC (z : ℂ) : Quaternion ℝ := ⟨z.re, z.im, 0, 0⟩

private def toQuat (p : H3Point) : Quaternion ℝ := ⟨p.z.re, p.z.im, p.r, 0⟩

private lemma toQuatC_add (z w : ℂ) : toQuatC (z + w) = toQuatC z + toQuatC w := by
  ext <;> simp [toQuatC]

private lemma toQuatC_mul (z w : ℂ) : toQuatC (z * w) = toQuatC z * toQuatC w := by
  ext <;> simp [toQuatC]
  · ring

private lemma toQuatC_one : toQuatC 1 = 1 := by
  ext <;> simp [toQuatC]

private lemma toQuatC_zero : toQuatC 0 = 0 := by
  ext <;> simp [toQuatC]

private lemma normSq_toQuat_add (c d : ℂ) (p : H3Point) :
    (toQuatC c * toQuat p + toQuatC d).normSq =
      Complex.normSq (c * p.z + d) + Complex.normSq c * p.r ^ 2 := by
  simp [Quaternion.normSq_def', toQuatC, toQuat, Complex.normSq_apply]
  ring

private lemma toQuat_h3Act (g : SpecialLinearGroup (Fin 2) ℂ) (p : H3Point) :
    toQuat (h3Act g p) =
      (toQuatC (g.val 0 0) * toQuat p + toQuatC (g.val 0 1)) *
        (toQuatC (g.val 1 0) * toQuat p + toQuatC (g.val 1 1))⁻¹ := by
  have hdet := g.prop
  rw [Matrix.det_fin_two] at hdet
  have hdet_re : (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0).re = 1 := by rw [hdet]; simp
  have hdet_im : (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0).im = 0 := by rw [hdet]; simp
  have hnorm : (toQuatC (g.val 1 0) * toQuat p + toQuatC (g.val 1 1)).normSq = h3Denom g p :=
    normSq_toQuat_add (g.val 1 0) (g.val 1 1) p
  rw [Quaternion.inv_def, hnorm, mul_smul_comm]
  let a := g.val 0 0; let b := g.val 0 1; let c := g.val 1 0; let d := g.val 1 1
  have hre_det : a.re * d.re - a.im * d.im - (b.re * c.re - b.im * c.im) = 1 := by
    simpa [a, b, c, d, Complex.sub_re, Complex.mul_re] using hdet_re
  have him_det : a.re * d.im + a.im * d.re - (b.re * c.im + b.im * c.re) = 0 := by
    simpa [a, b, c, d, Complex.sub_im, Complex.mul_im] using hdet_im
  ext
  · dsimp only [toQuat, h3Act, toQuatC, h3Denom]
    rw [Complex.div_ofReal_re, div_eq_inv_mul]
    simp only [Fin.isValue, map_add, map_mul, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, mul_neg, neg_mul, neg_neg, Complex.add_im,
      Complex.mul_im, sub_neg_eq_add, star_add, star_mul, QuaternionAlgebra.star_mk,
      zero_mul, add_zero, neg_zero, QuaternionAlgebra.re_smul, Quaternion.re_mul,
      QuaternionAlgebra.re_add, mul_zero, sub_zero,
      QuaternionAlgebra.imI_add, Quaternion.imI_mul,
      QuaternionAlgebra.imJ_add, Quaternion.imJ_mul, QuaternionAlgebra.imK_add,
      Quaternion.imK_mul, zero_add, smul_eq_mul, mul_eq_mul_left_iff, inv_eq_zero]
    left
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · dsimp only [toQuat, h3Act, toQuatC, h3Denom]
    rw [Complex.div_ofReal_im, div_eq_inv_mul]
    simp only [Fin.isValue, map_add, map_mul, Complex.add_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, mul_neg, neg_mul, neg_neg, Complex.mul_im,
      Complex.add_re, sub_neg_eq_add, star_add, star_mul, QuaternionAlgebra.star_mk,
      zero_mul, add_zero, neg_zero, QuaternionAlgebra.imI_smul, Quaternion.imI_mul,
      QuaternionAlgebra.re_add, Quaternion.re_mul, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, Quaternion.imJ_mul,
      QuaternionAlgebra.imK_add, Quaternion.imK_mul, smul_eq_mul,
      mul_eq_mul_left_iff, inv_eq_zero]
    left
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [toQuat, h3Act, toQuatC, div_eq_inv_mul, Fin.isValue, star_add, star_mul,
      QuaternionAlgebra.imJ_smul, Quaternion.imJ_mul, QuaternionAlgebra.re_add,
      Quaternion.re_mul, QuaternionAlgebra.imJ_add, Quaternion.re_star,
      QuaternionAlgebra.imJ_star, mul_neg, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imK_star, neg_mul, neg_neg, QuaternionAlgebra.imI_add,
      Quaternion.imI_mul, QuaternionAlgebra.imK_add, Quaternion.imK_mul, smul_eq_mul,
      mul_eq_mul_left_iff, inv_eq_zero]
    left
    simp only [Complex.sub_re, Complex.mul_re] at hdet_re
    calc p.r = p.r * ((g.val 0 0).re * (g.val 1 1).re - (g.val 0 0).im * (g.val 1 1).im -
          ((g.val 0 1).re * (g.val 1 0).re - (g.val 0 1).im * (g.val 1 0).im)) := by
          rw [hdet_re, mul_one]
      _ = _ := by ring
  · simp only [toQuat, h3Act, toQuatC, Fin.isValue, star_add, star_mul,
      QuaternionAlgebra.imK_smul, Quaternion.imK_mul, QuaternionAlgebra.re_add,
      Quaternion.re_mul, QuaternionAlgebra.imK_add, Quaternion.re_star,
      QuaternionAlgebra.imK_star, mul_neg, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, neg_mul, neg_neg, QuaternionAlgebra.imI_add,
      Quaternion.imI_mul, QuaternionAlgebra.imJ_add, Quaternion.imJ_mul, smul_eq_mul,
      zero_eq_mul, inv_eq_zero]
    right
    simp only [Complex.sub_im, Complex.mul_im] at hdet_im
    calc _ = p.r * ((g.val 0 0).re * (g.val 1 1).im + (g.val 0 0).im * (g.val 1 1).re -
          ((g.val 0 1).re * (g.val 1 0).im + (g.val 0 1).im * (g.val 1 0).re)) := by ring
      _ = 0 := by rw [hdet_im, mul_zero]

private lemma toQuat_inj {p q : H3Point} (h : toQuat p = toQuat q) : p = q := by
  ext
  · exact Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h)
  · exact congrArg QuaternionAlgebra.imJ h

theorem h3Act_mul (g h : SpecialLinearGroup (Fin 2) ℂ) (p : H3Point) :
    h3Act (g * h) p = h3Act g (h3Act h p) := by
  apply toQuat_inj
  rw [toQuat_h3Act, toQuat_h3Act, toQuat_h3Act]
  have hv₂_ne : toQuatC (h.val 1 0) * toQuat p + toQuatC (h.val 1 1) ≠ 0 := by
    intro h0
    have hn := normSq_toQuat_add (h.val 1 0) (h.val 1 1) p
    rw [h0, map_zero] at hn
    exact (h3Denom_pos h p).ne' hn.symm
  let q := toQuat p
  let u₂ := toQuatC (h.val 0 0) * q + toQuatC (h.val 0 1)
  let v₂ := toQuatC (h.val 1 0) * q + toQuatC (h.val 1 1)
  have h1 : toQuatC (g.val 0 0) * (u₂ * v₂⁻¹) + toQuatC (g.val 0 1) =
      (toQuatC (g.val 0 0) * u₂ + toQuatC (g.val 0 1) * v₂) * v₂⁻¹ := by
    calc toQuatC (g.val 0 0) * (u₂ * v₂⁻¹) + toQuatC (g.val 0 1)
        = (toQuatC (g.val 0 0) * u₂) * v₂⁻¹ + (toQuatC (g.val 0 1) * v₂) * v₂⁻¹ := by
          rw [mul_assoc, mul_assoc (toQuatC (g.val 0 1)) v₂ v₂⁻¹, mul_inv_cancel₀ hv₂_ne, mul_one]
      _ = (toQuatC (g.val 0 0) * u₂ + toQuatC (g.val 0 1) * v₂) * v₂⁻¹ := (add_mul _ _ _).symm
  have h2 : toQuatC (g.val 1 0) * (u₂ * v₂⁻¹) + toQuatC (g.val 1 1) =
      (toQuatC (g.val 1 0) * u₂ + toQuatC (g.val 1 1) * v₂) * v₂⁻¹ := by
    calc toQuatC (g.val 1 0) * (u₂ * v₂⁻¹) + toQuatC (g.val 1 1)
        = (toQuatC (g.val 1 0) * u₂) * v₂⁻¹ + (toQuatC (g.val 1 1) * v₂) * v₂⁻¹ := by
          rw [mul_assoc, mul_assoc (toQuatC (g.val 1 1)) v₂ v₂⁻¹, mul_inv_cancel₀ hv₂_ne, mul_one]
      _ = (toQuatC (g.val 1 0) * u₂ + toQuatC (g.val 1 1) * v₂) * v₂⁻¹ := (add_mul _ _ _).symm
  have hden_eq : (toQuatC (g.val 0 0) * u₂ + toQuatC (g.val 0 1) * v₂) * v₂⁻¹ *
      ((toQuatC (g.val 1 0) * u₂ + toQuatC (g.val 1 1) * v₂) * v₂⁻¹)⁻¹ =
      (toQuatC (g.val 0 0) * u₂ + toQuatC (g.val 0 1) * v₂) *
        (toQuatC (g.val 1 0) * u₂ + toQuatC (g.val 1 1) * v₂)⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc v₂⁻¹ v₂ _,
      inv_mul_cancel₀ hv₂_ne, one_mul]
  have hmul : (toQuatC (g.val 0 0) * (u₂ * v₂⁻¹) + toQuatC (g.val 0 1)) *
      (toQuatC (g.val 1 0) * (u₂ * v₂⁻¹) + toQuatC (g.val 1 1))⁻¹ =
      (toQuatC (g.val 0 0) * u₂ + toQuatC (g.val 0 1) * v₂) *
        (toQuatC (g.val 1 0) * u₂ + toQuatC (g.val 1 1) * v₂)⁻¹ := by
    rw [h1, h2, hden_eq]
  rw [show (toQuatC (g.val 0 0) * (u₂ * v₂⁻¹) + toQuatC (g.val 0 1)) *
      (toQuatC (g.val 1 0) * (u₂ * v₂⁻¹) + toQuatC (g.val 1 1))⁻¹ =
      (toQuatC (g.val 0 0) * u₂ + toQuatC (g.val 0 1) * v₂) *
        (toQuatC (g.val 1 0) * u₂ + toQuatC (g.val 1 1) * v₂)⁻¹ from hmul]
  have hm00 : (g * h).val 0 0 = g.val 0 0 * h.val 0 0 + g.val 0 1 * h.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm01 : (g * h).val 0 1 = g.val 0 0 * h.val 0 1 + g.val 0 1 * h.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm10 : (g * h).val 1 0 = g.val 1 0 * h.val 0 0 + g.val 1 1 * h.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm11 : (g * h).val 1 1 = g.val 1 0 * h.val 0 1 + g.val 1 1 * h.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hm00, hm01, hm10, hm11]
  simp only [toQuatC_add, toQuatC_mul]
  congr 1
  · have haux : ∀ a b c d e f q₀ : Quaternion ℝ,
        (a * c + b * e) * q₀ + (a * d + b * f) =
          a * (c * q₀ + d) + b * (e * q₀ + f) := fun a b c d e f q₀ ↦ by noncomm_ring
    exact haux _ _ _ _ _ _ _
  · congr 1
    have haux : ∀ a b c d e f q₀ : Quaternion ℝ,
        (a * c + b * e) * q₀ + (a * d + b * f) =
          a * (c * q₀ + d) + b * (e * q₀ + f) := fun a b c d e f q₀ ↦ by noncomm_ring
    exact haux _ _ _ _ _ _ _

/-- Hyperbolic metric kernel
$\cosh d(p, q) = 1 + \frac{|z_1 - z_2|^2 + (r_1 - r_2)^2}{2 r_1 r_2}$. -/
@[expose] noncomputable def h3CoshDist (p q : H3Point) : ℝ :=
  1 + (Complex.normSq (p.z - q.z) + (p.r - q.r) ^ 2) / (2 * p.r * q.r)

theorem one_le_h3CoshDist (p q : H3Point) : 1 ≤ h3CoshDist p q := by
  have hden : 0 < 2 * p.r * q.r := by positivity [p.hr, q.hr]
  have hnum : 0 ≤ Complex.normSq (p.z - q.z) + (p.r - q.r) ^ 2 :=
    add_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  dsimp only [h3CoshDist]
  linarith [div_nonneg hnum hden.le]

theorem h3CoshDist_self (p : H3Point) : h3CoshDist p p = 1 := by
  simp [h3CoshDist]

theorem h3CoshDist_symm (p q : H3Point) : h3CoshDist p q = h3CoshDist q p := by
  have hnorm : Complex.normSq (p.z - q.z) = Complex.normSq (q.z - p.z) := by
    rw [← neg_sub q.z p.z, Complex.normSq_neg]
  simp only [h3CoshDist, hnorm]
  ring

private noncomputable def slUpper (a b : ℂ) (ha : a ≠ 0) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![a, b; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

private noncomputable def slInv : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private theorem h3CoshDist_h3Act_upper (a b : ℂ) (ha : a ≠ 0) (p q : H3Point) :
    h3CoshDist (h3Act (slUpper a b ha) p) (h3Act (slUpper a b ha) q) = h3CoshDist p q := by
  have ha_ns : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha
  have hainv_ns : Complex.normSq a⁻¹ = (Complex.normSq a)⁻¹ := map_inv₀ Complex.normSq a
  have hden : ∀ x : H3Point, h3Denom (slUpper a b ha) x = (Complex.normSq a)⁻¹ := by
    intro x
    simp [h3Denom, slUpper, hainv_ns]
  have hz : ∀ x : H3Point, (h3Act (slUpper a b ha) x).z = a ^ 2 * x.z + a * b := by
    intro x
    dsimp only [h3Act]
    rw [hden x]
    have h00 : (slUpper a b ha).val 0 0 = a := by simp [slUpper]
    have h01 : (slUpper a b ha).val 0 1 = b := by simp [slUpper]
    have h10 : (slUpper a b ha).val 1 0 = 0 := by simp [slUpper]
    have h11 : (slUpper a b ha).val 1 1 = a⁻¹ := by simp [slUpper]
    rw [h00, h01, h10, h11]
    simp only [zero_mul, zero_add, map_inv₀, map_zero, mul_zero, add_zero]
    rw [div_eq_mul_inv, Complex.ofReal_inv, inv_inv]
    have hns : (Complex.normSq a : ℂ) = a * star a := (Complex.mul_conj a).symm
    rw [hns, Complex.star_def]
    have ha_star : (star a : ℂ) ≠ 0 := star_ne_zero.mpr ha
    field_simp [ha, ha_star]
  have hr : ∀ x : H3Point, (h3Act (slUpper a b ha) x).r = Complex.normSq a * x.r := by
    intro x
    dsimp only [h3Act]
    rw [hden x, div_inv_eq_mul, mul_comm]
  simp only [h3CoshDist, hz, hr]
  have hdiff : (a ^ 2 * p.z + a * b) - (a ^ 2 * q.z + a * b) = a ^ 2 * (p.z - q.z) := by ring
  rw [hdiff, map_mul, map_pow]
  have hns_sq : Complex.normSq a ^ 2 ≠ 0 := pow_ne_zero 2 ha_ns.ne'
  have hp_r : p.r ≠ 0 := p.hr.ne'
  have hq_r : q.r ≠ 0 := q.hr.ne'
  field_simp [ha_ns.ne', hns_sq, hp_r, hq_r]

private theorem h3CoshDist_h3Act_inv (p q : H3Point) :
    h3CoshDist (h3Act slInv p) (h3Act slInv q) = h3CoshDist p q := by
  have hden : ∀ x : H3Point, h3Denom slInv x = Complex.normSq x.z + x.r ^ 2 := by
    intro x
    simp [h3Denom, slInv]
  have hz : ∀ x : H3Point,
      (h3Act slInv x).z = -(star x.z) / (Complex.normSq x.z + x.r ^ 2) := by
    intro x
    dsimp only [h3Act]
    rw [hden x]
    simp [slInv]
  have hr : ∀ x : H3Point, (h3Act slInv x).r = x.r / (Complex.normSq x.z + x.r ^ 2) := by
    intro x
    dsimp only [h3Act]
    rw [hden x]
  let Np := Complex.normSq p.z + p.r ^ 2
  let Nq := Complex.normSq q.z + q.r ^ 2
  have hNp_pos : 0 < Np := by positivity [Complex.normSq_nonneg p.z, p.hr]
  have hNq_pos : 0 < Nq := by positivity [Complex.normSq_nonneg q.z, q.hr]
  have hNp_ne : Np ≠ 0 := hNp_pos.ne'
  have hNq_ne : Nq ≠ 0 := hNq_pos.ne'
  have hNp_c : (Np : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNp_ne
  have hNq_c : (Nq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNq_ne
  simp only [h3CoshDist, hz, hr, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  change 1 + (Complex.normSq (-(star p.z) / (Np : ℂ) - -(star q.z) / (Nq : ℂ)) +
      (p.r / Np - q.r / Nq) ^ 2) / (2 * (p.r / Np) * (q.r / Nq)) =
    1 + (Complex.normSq (p.z - q.z) + (p.r - q.r) ^ 2) / (2 * p.r * q.r)
  have hdiff : -(star p.z) / (Np : ℂ) - -(star q.z) / (Nq : ℂ) =
      ((Np : ℂ) * star q.z - (Nq : ℂ) * star p.z) / ((Np : ℂ) * (Nq : ℂ)) := by
    field_simp [hNp_c, hNq_c]
    ring
  rw [hdiff, map_div₀, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal]
  have hnum : Complex.normSq ((Np : ℂ) * star q.z - (Nq : ℂ) * star p.z) =
      Np ^ 2 * Complex.normSq q.z + Nq ^ 2 * Complex.normSq p.z -
        2 * Np * Nq * (p.z.re * q.z.re + p.z.im * q.z.im) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  have hdiff_pq : Complex.normSq (p.z - q.z) =
      Complex.normSq p.z + Complex.normSq q.z -
        2 * (p.z.re * q.z.re + p.z.im * q.z.im) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hnum, hdiff_pq]
  have hp_r : p.r ≠ 0 := p.hr.ne'
  have hq_r : q.r ≠ 0 := q.hr.ne'
  field_simp [hNp_ne, hNq_ne, hp_r, hq_r]
  dsimp only [Np, Nq]
  simp only [Complex.normSq_apply]
  ring

/-- Hyperbolic metric kernel $\cosh d(p, q)$ is invariant under `SL₂(ℂ)`. -/
theorem h3CoshDist_h3Act (g : SpecialLinearGroup (Fin 2) ℂ) (p q : H3Point) :
    h3CoshDist (h3Act g p) (h3Act g q) = h3CoshDist p q := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two, g.property]
  by_cases hc : g.val 1 0 = 0
  · have ha : g.val 0 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, hc, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    have hd : g.val 1 1 = (g.val 0 0)⁻¹ := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact eq_inv_of_mul_eq_one_right hdet
    have hg : g = slUpper (g.val 0 0) (g.val 0 1) ha := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [slUpper, hc, hd]
    rw [hg]
    exact h3CoshDist_h3Act_upper (g.val 0 0) (g.val 0 1) ha p q
  · have hcinv : (g.val 1 0)⁻¹ ≠ 0 := inv_ne_zero hc
    let u₁ := slUpper (g.val 1 0)⁻¹ (g.val 0 0) hcinv
    let u₂ := slUpper 1 ((g.val 1 0)⁻¹ * g.val 1 1) one_ne_zero
    have hg : g = u₁ * slInv * u₂ := by
      ext i j
      fin_cases i <;> fin_cases j <;> dsimp
      · simp [u₁, u₂, slUpper, slInv, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [u₁, u₂, slUpper, slInv, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_zero,
          add_zero, zero_add, mul_neg, mul_one]
        have hbc : g.val 0 0 * g.val 1 1 - 1 = g.val 0 1 * g.val 1 0 := by linear_combination hdet
        calc g.val 0 1 = (g.val 0 1 * g.val 1 0) * (g.val 1 0)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hc, mul_one]
          _ = (g.val 0 0 * g.val 1 1 - 1) * (g.val 1 0)⁻¹ := by rw [hbc]
          _ = -((g.val 1 0)⁻¹ * 1) + g.val 0 0 * ((g.val 1 0)⁻¹ * g.val 1 1) := by ring
          _ = _ := by simp only [inv_one]; ring
      · simp [u₁, u₂, slUpper, slInv, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [u₁, u₂, slUpper, slInv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel_left₀ hc]
    rw [hg, h3Act_mul, h3Act_mul, h3Act_mul, h3Act_mul,
      h3CoshDist_h3Act_upper, h3CoshDist_h3Act_inv, h3CoshDist_h3Act_upper]

/-- Hyperbolic distance $d(p, q)$ on $\mathbb{H}^3$. -/
@[expose] noncomputable def h3Dist (p q : H3Point) : ℝ :=
  Real.arcosh (h3CoshDist p q)

theorem h3Dist_nonneg (p q : H3Point) : 0 ≤ h3Dist p q := by
  rw [← Real.arcosh_one]
  exact (Real.arcosh_le_arcosh_iff le_rfl (one_le_h3CoshDist p q)).mpr (one_le_h3CoshDist p q)

theorem h3Dist_self (p : H3Point) : h3Dist p p = 0 := by
  simp [h3Dist, h3CoshDist_self]

theorem h3Dist_symm (p q : H3Point) : h3Dist p q = h3Dist q p := by
  simp only [h3Dist, h3CoshDist_symm]

theorem h3CoshDist_eq_cosh_h3Dist (p q : H3Point) :
    Real.cosh (h3Dist p q) = h3CoshDist p q := by
  dsimp only [h3Dist]
  rw [Real.arcosh_def, Real.cosh_eq]
  have hx : 1 ≤ h3CoshDist p q := one_le_h3CoshDist p q
  have hsq : 0 ≤ h3CoshDist p q ^ 2 - 1 := by nlinarith
  have hpos : 0 < h3CoshDist p q + Real.sqrt (h3CoshDist p q ^ 2 - 1) := by positivity
  rw [Real.exp_log hpos, Real.exp_neg, Real.exp_log hpos]
  have hdiff : (h3CoshDist p q + Real.sqrt (h3CoshDist p q ^ 2 - 1)) *
      (h3CoshDist p q - Real.sqrt (h3CoshDist p q ^ 2 - 1)) = 1 := by
    have hs : Real.sqrt (h3CoshDist p q ^ 2 - 1) ^ 2 = h3CoshDist p q ^ 2 - 1 :=
      Real.sq_sqrt hsq
    nlinarith
  have hinv : (h3CoshDist p q + Real.sqrt (h3CoshDist p q ^ 2 - 1))⁻¹ =
      h3CoshDist p q - Real.sqrt (h3CoshDist p q ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right hdiff
  rw [hinv]
  ring

theorem h3Dist_h3Act (g : SpecialLinearGroup (Fin 2) ℂ) (p q : H3Point) :
    h3Dist (h3Act g p) (h3Act g q) = h3Dist p q := by
  simp only [h3Dist, h3CoshDist_h3Act]

/-- Basepoint $j = (0, 1) \in \mathbb{H}^3$. -/
@[expose] def h3Basepoint : H3Point := ⟨0, 1, one_pos⟩

/-- Frobenius / Hilbert–Schmidt squared norm $\|g\|^2 = |a|^2 + |b|^2 + |c|^2 + |d|^2$
on $\mathrm{SL}_2(\mathbb{C})$. -/
@[expose] noncomputable def sl2NormSq (g : SpecialLinearGroup (Fin 2) ℂ) : ℝ :=
  Complex.normSq (g.val 0 0) + Complex.normSq (g.val 0 1) +
    Complex.normSq (g.val 1 0) + Complex.normSq (g.val 1 1)

theorem sl2NormSq_nonneg (g : SpecialLinearGroup (Fin 2) ℂ) : 0 ≤ sl2NormSq g := by
  dsimp only [sl2NormSq]
  exact add_nonneg (add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

/-- Exact identity $\cosh d(g \cdot j, j) = \frac{1}{2} \|g\|^2$ for
$g \in \mathrm{SL}_2(\mathbb{C})$ and $j = (0, 1) \in \mathbb{H}^3$ (Section 4). -/
theorem h3CoshDist_basepoint (g : SpecialLinearGroup (Fin 2) ℂ) :
    h3CoshDist (h3Act g h3Basepoint) h3Basepoint = sl2NormSq g / 2 := by
  have hD_pos : 0 < h3Denom g h3Basepoint := h3Denom_pos g h3Basepoint
  have hD_eq : h3Denom g h3Basepoint =
      Complex.normSq (g.val 1 0) + Complex.normSq (g.val 1 1) := by
    simp [h3Denom, h3Basepoint, add_comm]
  have hdet := g.prop
  rw [Matrix.det_fin_two] at hdet
  let a := g.val 0 0; let b := g.val 0 1; let c := g.val 1 0; let d := g.val 1 1
  have hdet_sq : Complex.normSq (a * d - b * c) = 1 := by
    have h1 : a * d - b * c = 1 := hdet
    rw [h1, Complex.normSq_one]
  have hlagrange :
      Complex.normSq (b * starRingEnd ℂ d + a * starRingEnd ℂ c) +
        Complex.normSq (a * d - b * c) =
      (Complex.normSq a + Complex.normSq b) * (Complex.normSq c + Complex.normSq d) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hnum_id :
      Complex.normSq (b * starRingEnd ℂ d + a * starRingEnd ℂ c) + 1 =
        (Complex.normSq a + Complex.normSq b) * h3Denom g h3Basepoint := by
    rw [← hdet_sq, hlagrange, hD_eq]
  have hz_eq : (h3Act g h3Basepoint).z - h3Basepoint.z =
      (b * starRingEnd ℂ d + a * starRingEnd ℂ c) / (h3Denom g h3Basepoint : ℂ) := by
    simp only [h3Act, h3Basepoint, sub_zero, mul_zero, zero_add, one_pow, Complex.ofReal_one,
      mul_one]
    rfl
  have hr_eq : (h3Act g h3Basepoint).r = 1 / h3Denom g h3Basepoint := by
    simp [h3Act, h3Basepoint]
  dsimp only [h3CoshDist]
  rw [hz_eq, hr_eq]
  simp only [h3Basepoint, mul_one]
  rw [Complex.normSq_div, Complex.normSq_ofReal]
  have hbase_eq : ({ z := 0, r := 1, hr := one_pos } : H3Point) = h3Basepoint := rfl
  rw [hbase_eq]
  have hD_ne : h3Denom g h3Basepoint ≠ 0 := hD_pos.ne'
  field_simp [hD_ne]
  have hnorm_sq_expand :
      Complex.normSq (b * starRingEnd ℂ d + a * starRingEnd ℂ c) +
          (1 - h3Denom g h3Basepoint) ^ 2 + 2 * h3Denom g h3Basepoint =
        sl2NormSq g * h3Denom g h3Basepoint := by
    have h1 : Complex.normSq (b * starRingEnd ℂ d + a * starRingEnd ℂ c) +
          (1 - h3Denom g h3Basepoint) ^ 2 + 2 * h3Denom g h3Basepoint =
        (Complex.normSq (b * starRingEnd ℂ d + a * starRingEnd ℂ c) + 1) +
          h3Denom g h3Basepoint ^ 2 := by ring
    rw [h1, hnum_id, hD_eq]
    dsimp only [sl2NormSq, a, b, c, d]
    ring
  linarith

/-- Every $g \in \mathrm{SL}_2(\mathbb{C})$ satisfies $\|g\|^2 \ge 2$. -/
theorem sl2NormSq_ge_two (g : SpecialLinearGroup (Fin 2) ℂ) : 2 ≤ sl2NormSq g := by
  have h1 := one_le_h3CoshDist (h3Act g h3Basepoint) h3Basepoint
  rw [h3CoshDist_basepoint] at h1
  linarith

/-- Submultiplicativity $\|g h\|^2 \le \|g\|^2 \|h\|^2$ for the Frobenius norm on
$\mathrm{SL}_2(\mathbb{C})$. -/
theorem sl2NormSq_mul_le (g h : SpecialLinearGroup (Fin 2) ℂ) :
    sl2NormSq (g * h) ≤ sl2NormSq g * sl2NormSq h := by
  have hm00 : (g * h).val 0 0 = g.val 0 0 * h.val 0 0 + g.val 0 1 * h.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm01 : (g * h).val 0 1 = g.val 0 0 * h.val 0 1 + g.val 0 1 * h.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm10 : (g * h).val 1 0 = g.val 1 0 * h.val 0 0 + g.val 1 1 * h.val 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hm11 : (g * h).val 1 1 = g.val 1 0 * h.val 0 1 + g.val 1 1 * h.val 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hcs : ∀ x₁ x₂ y₁ y₂ : ℂ,
      Complex.normSq (x₁ * y₁ + x₂ * y₂) ≤
        (Complex.normSq x₁ + Complex.normSq x₂) * (Complex.normSq y₁ + Complex.normSq y₂) := by
    intro x₁ x₂ y₁ y₂
    have hdiff : (Complex.normSq x₁ + Complex.normSq x₂) * (Complex.normSq y₁ + Complex.normSq y₂) -
        Complex.normSq (x₁ * y₁ + x₂ * y₂) =
        Complex.normSq (x₁ * starRingEnd ℂ y₂ - x₂ * starRingEnd ℂ y₁) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith [Complex.normSq_nonneg (x₁ * starRingEnd ℂ y₂ - x₂ * starRingEnd ℂ y₁)]
  dsimp only [sl2NormSq]
  rw [hm00, hm01, hm10, hm11]
  have h00 := hcs (g.val 0 0) (g.val 0 1) (h.val 0 0) (h.val 1 0)
  have h01 := hcs (g.val 0 0) (g.val 0 1) (h.val 0 1) (h.val 1 1)
  have h10 := hcs (g.val 1 0) (g.val 1 1) (h.val 0 0) (h.val 1 0)
  have h11 := hcs (g.val 1 0) (g.val 1 1) (h.val 0 1) (h.val 1 1)
  linarith

/-- In $\mathrm{SL}_2(\mathbb{C})$, $\|g^{-1}\|^2 = \|g\|^2$. -/
theorem sl2NormSq_inv (g : SpecialLinearGroup (Fin 2) ℂ) :
    sl2NormSq g⁻¹ = sl2NormSq g := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    rw [← Matrix.det_fin_two, g.property]
  have hinv : g⁻¹.val = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
    have hmul : g.val * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg] using hdet
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          (show g.val 0 0 * (-g.val 0 1) + g.val 0 1 * g.val 0 0 = 0 by ring)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using
          (show g.val 1 0 * g.val 1 1 + g.val 1 1 * (-g.val 1 0) = 0 by ring)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm, sub_eq_add_neg, add_comm] using hdet
    have h1 : g⁻¹.val * g.val = 1 := by
      change (g⁻¹ * g).val = (1 : SpecialLinearGroup (Fin 2) ℂ).val
      rw [inv_mul_cancel]
    calc g⁻¹.val = g⁻¹.val * 1 := (Matrix.mul_one _).symm
      _ = g⁻¹.val * (g.val * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0]) := by rw [hmul]
      _ = (g⁻¹.val * g.val) * !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] :=
        (Matrix.mul_assoc _ _ _).symm
      _ = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by rw [h1, Matrix.one_mul]
  dsimp only [sl2NormSq]
  rw [hinv]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
    Matrix.cons_val_fin_one, Complex.normSq_neg]
  ring

/-- Sandwich norm bound $\|g \gamma h\|^2 \le \|g\|^2 \|h\|^2 \|\gamma\|^2$
(Section 4 smoothing range estimates `eq:reg1Lem`, `eq:reg2Lem`). -/
theorem sl2NormSq_sandwich_le (g γ h : SpecialLinearGroup (Fin 2) ℂ) :
    sl2NormSq (g * γ * h) ≤ sl2NormSq g * sl2NormSq h * sl2NormSq γ := by
  have h1 := sl2NormSq_mul_le (g * γ) h
  have h2 := sl2NormSq_mul_le g γ
  have h_nn : 0 ≤ sl2NormSq h := sl2NormSq_nonneg h
  calc sl2NormSq (g * γ * h)
      ≤ sl2NormSq (g * γ) * sl2NormSq h := h1
    _ ≤ (sl2NormSq g * sl2NormSq γ) * sl2NormSq h := by gcongr
    _ = sl2NormSq g * sl2NormSq h * sl2NormSq γ := by ring

/-- Reverse sandwich norm bound $\|\gamma\|^2 \le \|g\|^2 \|h\|^2 \|g \gamma h\|^2$. -/
theorem sl2NormSq_sandwich_ge (g γ h : SpecialLinearGroup (Fin 2) ℂ) :
    sl2NormSq γ ≤ sl2NormSq g * sl2NormSq h * sl2NormSq (g * γ * h) := by
  have h1 : g⁻¹ * (g * γ * h) * h⁻¹ = γ := by group
  have hle := sl2NormSq_sandwich_le g⁻¹ (g * γ * h) h⁻¹
  rw [h1, sl2NormSq_inv, sl2NormSq_inv] at hle
  exact hle

/-- Transitivity of $\mathrm{SL}_2(\mathbb{C})$ on $\mathbb{H}^3$: every $q \in \mathbb{H}^3$
is in the orbit of the basepoint $j = (0, 1)$. -/
theorem h3Act_exists_basepoint (q : H3Point) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, h3Act g h3Basepoint = q := by
  let s : ℝ := Real.sqrt q.r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr q.hr
  have hs_sq : s ^ 2 = q.r := Real.sq_sqrt q.hr.le
  have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  let M : Matrix (Fin 2) (Fin 2) ℂ := ![![(s : ℂ), q.z / (s : ℂ)], ![0, 1 / (s : ℂ)]]
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    field_simp [hsC_ne]
  let g : SpecialLinearGroup (Fin 2) ℂ := ⟨M, hdet⟩
  refine ⟨g, ?_⟩
  have hD : h3Denom g h3Basepoint = 1 / q.r := by
    have hns : Complex.normSq (1 / (s : ℂ)) = 1 / q.r := by
      rw [Complex.normSq_div, Complex.normSq_one, Complex.normSq_ofReal, ← sq, hs_sq]
    simp only [h3Denom, g, M, h3Basepoint, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.normSq_zero, mul_zero, zero_add, one_pow]
    simpa [one_div] using hns
  ext
  · have hmul : (q.z / (s : ℂ)) * starRingEnd ℂ (1 / (s : ℂ)) = q.z / (q.r : ℂ) := by
      have hconj : starRingEnd ℂ (1 / (s : ℂ)) = 1 / (s : ℂ) := by
        rw [map_div₀, map_one, Complex.conj_ofReal]
      rw [hconj]
      calc (q.z / (s : ℂ)) * (1 / (s : ℂ))
          = q.z / ((s : ℂ) ^ 2) := by ring
        _ = q.z / (q.r : ℂ) := by
            rw [show (s : ℂ) ^ 2 = ((s ^ 2 : ℝ) : ℂ) by push_cast; rfl, hs_sq]
    have hqr_ne : (q.r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.hr.ne'
    dsimp only [h3Act]
    rw [hD]
    simp only [g, M, h3Basepoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, one_pow, Complex.ofReal_one, mul_one, map_zero]
    rw [hmul]
    push_cast
    field_simp [hqr_ne]
    ring
  · dsimp only [h3Act]
    rw [hD]
    simp [h3Basepoint]

private lemma h3Dist_triangle_basepoint (p r : H3Point) :
    h3Dist p r ≤ h3Dist p h3Basepoint + h3Dist h3Basepoint r := by
  let c₁ := h3CoshDist p h3Basepoint
  let c₂ := h3CoshDist h3Basepoint r
  let c₃ := h3CoshDist p r
  have hc₁ : 1 ≤ c₁ := one_le_h3CoshDist p h3Basepoint
  have hc₂ : 1 ≤ c₂ := one_le_h3CoshDist h3Basepoint r
  have hc₃ : 1 ≤ c₃ := one_le_h3CoshDist p r
  let s₁ := Real.sqrt (c₁ ^ 2 - 1)
  let s₂ := Real.sqrt (c₂ ^ 2 - 1)
  let s₃ := Real.sqrt (c₃ ^ 2 - 1)
  have hs₁_sq : s₁ ^ 2 = c₁ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs₂_sq : s₂ ^ 2 = c₂ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs₁_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₃_nn : 0 ≤ s₃ := Real.sqrt_nonneg _
  have hcosh_le : c₃ ≤ c₁ * c₂ + s₁ * s₂ := by
    let u₁ : ℝ := ‖p.z‖
    let u₂ : ℝ := ‖r.z‖
    have hu₁_sq : Complex.normSq p.z = u₁ ^ 2 := Complex.normSq_eq_norm_sq p.z
    have hu₂_sq : Complex.normSq r.z = u₂ ^ 2 := Complex.normSq_eq_norm_sq r.z
    have hnorm_sub : Complex.normSq (p.z - r.z) ≤ (u₁ + u₂) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      have htri : ‖p.z - r.z‖ ≤ u₁ + u₂ := norm_sub_le p.z r.z
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hr₁ : 0 < p.r := p.hr
    have hr₂ : 0 < r.r := r.hr
    let a₁ : ℝ := (u₁ ^ 2 + p.r ^ 2 - 1) / (2 * p.r)
    let b₁ : ℝ := u₁ / p.r
    let a₂ : ℝ := (u₂ ^ 2 + r.r ^ 2 - 1) / (2 * r.r)
    let b₂ : ℝ := -u₂ / r.r
    have hc₁_eq : c₁ = (u₁ ^ 2 + p.r ^ 2 + 1) / (2 * p.r) := by
      dsimp only [c₁, h3CoshDist, h3Basepoint]
      rw [sub_zero, hu₁_sq]
      field_simp [hr₁.ne']
      ring
    have hc₂_eq : c₂ = (u₂ ^ 2 + r.r ^ 2 + 1) / (2 * r.r) := by
      dsimp only [c₂, h3CoshDist, h3Basepoint]
      rw [zero_sub, Complex.normSq_neg, hu₂_sq]
      field_simp [hr₂.ne']
      ring
    have hab₁ : a₁ ^ 2 + b₁ ^ 2 = c₁ ^ 2 - 1 := by
      rw [hc₁_eq]
      dsimp only [a₁, b₁]
      field_simp [hr₁.ne']
      ring
    have hab₂ : a₂ ^ 2 + b₂ ^ 2 = c₂ ^ 2 - 1 := by
      rw [hc₂_eq]
      dsimp only [a₂, b₂]
      field_simp [hr₂.ne']
      ring
    have hc₃_le : c₃ ≤ ((u₁ + u₂) ^ 2 + p.r ^ 2 + r.r ^ 2) / (2 * p.r * r.r) := by
      dsimp only [c₃, h3CoshDist]
      have heq : 1 + (Complex.normSq (p.z - r.z) + (p.r - r.r) ^ 2) / (2 * p.r * r.r) =
          (Complex.normSq (p.z - r.z) + p.r ^ 2 + r.r ^ 2) / (2 * p.r * r.r) := by
        field_simp [hr₁.ne', hr₂.ne']
        ring
      rw [heq]
      gcongr
    have hc₃_id : ((u₁ + u₂) ^ 2 + p.r ^ 2 + r.r ^ 2) / (2 * p.r * r.r) =
        c₁ * c₂ - (a₁ * a₂ + b₁ * b₂) := by
      rw [hc₁_eq, hc₂_eq]
      dsimp only [a₁, b₁, a₂, b₂]
      field_simp [hr₁.ne', hr₂.ne']
      ring
    have hcs_sq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (s₁ * s₂) ^ 2 := by
      have h1 : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
        nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
      rw [hab₁, hab₂, ← hs₁_sq, ← hs₂_sq, ← mul_pow] at h1
      exact h1
    have hcs : -(a₁ * a₂ + b₁ * b₂) ≤ s₁ * s₂ := by
      have hbounds := abs_le_of_sq_le_sq' hcs_sq (mul_nonneg hs₁_nn hs₂_nn)
      linarith [hbounds.1]
    linarith
  have hE_le : c₃ + s₃ ≤ (c₁ + s₁) * (c₂ + s₂) := by
    let c' := c₁ * c₂ + s₁ * s₂
    have hc'_sq : c' ^ 2 - 1 = (c₁ * s₂ + c₂ * s₁) ^ 2 := by
      dsimp only [c']
      calc (c₁ * c₂ + s₁ * s₂) ^ 2 - 1
          = c₁ ^ 2 * c₂ ^ 2 + 2 * c₁ * c₂ * s₁ * s₂ + s₁ ^ 2 * s₂ ^ 2 - 1 := by ring
        _ = c₁ ^ 2 * c₂ ^ 2 + 2 * c₁ * c₂ * s₁ * s₂ + (c₁ ^ 2 - 1) * (c₂ ^ 2 - 1) - 1 := by
            rw [hs₁_sq, hs₂_sq]
        _ = c₁ ^ 2 * (c₂ ^ 2 - 1) + c₂ ^ 2 * (c₁ ^ 2 - 1) + 2 * c₁ * c₂ * s₁ * s₂ := by ring
        _ = c₁ ^ 2 * s₂ ^ 2 + c₂ ^ 2 * s₁ ^ 2 + 2 * c₁ * c₂ * s₁ * s₂ := by
            rw [hs₁_sq, hs₂_sq]
        _ = (c₁ * s₂ + c₂ * s₁) ^ 2 := by ring
    have hs'_nn : 0 ≤ c₁ * s₂ + c₂ * s₁ := by positivity
    have hs'_eq : Real.sqrt (c' ^ 2 - 1) = c₁ * s₂ + c₂ * s₁ := by
      rw [hc'_sq, Real.sqrt_sq hs'_nn]
    have hs₃_le : s₃ ≤ Real.sqrt (c' ^ 2 - 1) := by
      apply Real.sqrt_le_sqrt
      have hc'_nn : 0 ≤ c' := by positivity
      nlinarith
    have hE' : c' + Real.sqrt (c' ^ 2 - 1) = (c₁ + s₁) * (c₂ + s₂) := by
      rw [hs'_eq]
      dsimp only [c']
      ring
    linarith
  have hE₃_pos : 0 < c₃ + s₃ := by positivity
  have hE₁_pos : 0 < c₁ + s₁ := by positivity
  have hE₂_pos : 0 < c₂ + s₂ := by positivity
  dsimp only [h3Dist]
  rw [Real.arcosh, Real.arcosh, Real.arcosh]
  rw [← Real.log_mul hE₁_pos.ne' hE₂_pos.ne']
  exact Real.log_le_log hE₃_pos hE_le

/-- Triangle inequality for the hyperbolic distance $d(p, r) \le d(p, q) + d(q, r)$ on
$\mathbb{H}^3$. -/
theorem h3Dist_triangle (p q r : H3Point) :
    h3Dist p r ≤ h3Dist p q + h3Dist q r := by
  obtain ⟨g, hg⟩ := h3Act_exists_basepoint q
  have hq : h3Act g⁻¹ q = h3Basepoint := by
    rw [← hg, ← h3Act_mul, inv_mul_cancel, h3Act_one]
  rw [← h3Dist_h3Act g⁻¹ p r, ← h3Dist_h3Act g⁻¹ p q, ← h3Dist_h3Act g⁻¹ q r, hq]
  exact h3Dist_triangle_basepoint (h3Act g⁻¹ p) (h3Act g⁻¹ r)

/-- **Frobenius–Hyperbolic Ball Equivalence (`Apoll19.tex`, Section 4)**:
For every $g \in \mathrm{SL}_2(\mathbb{C})$,
$$\frac{1}{2} \|g\|^2 \le \exp(d(g \cdot j, j)) \le \|g\|^2.$$ -/
theorem exp_h3Dist_basepoint_bounds (g : SpecialLinearGroup (Fin 2) ℂ) :
    sl2NormSq g / 2 ≤ Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) ∧
      Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) ≤ sl2NormSq g := by
  have hx1 : 1 ≤ sl2NormSq g / 2 := by linarith [sl2NormSq_ge_two g]
  have hsqrt_nn : 0 ≤ Real.sqrt ((sl2NormSq g / 2) ^ 2 - 1) := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt ((sl2NormSq g / 2) ^ 2 - 1) ≤ sl2NormSq g / 2 := by
    calc Real.sqrt ((sl2NormSq g / 2) ^ 2 - 1)
        ≤ Real.sqrt ((sl2NormSq g / 2) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = sl2NormSq g / 2 := Real.sqrt_sq (by linarith)
  have hpos : 0 < sl2NormSq g / 2 + Real.sqrt ((sl2NormSq g / 2) ^ 2 - 1) := by linarith
  have hexp : Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) =
      sl2NormSq g / 2 + Real.sqrt ((sl2NormSq g / 2) ^ 2 - 1) := by
    dsimp only [h3Dist]
    rw [h3CoshDist_basepoint, Real.arcosh, Real.exp_log hpos]
  rw [hexp]
  exact ⟨by linarith, by linarith⟩

/-- If $\|g\|^2 \le e^R$ then $d(g \cdot j, j) \le R$. -/
theorem h3Dist_basepoint_le_of_sl2NormSq_le (g : SpecialLinearGroup (Fin 2) ℂ) {R : ℝ}
    (h : sl2NormSq g ≤ Real.exp R) :
    h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R := by
  have hexp : Real.exp (h3Dist (h3Act g h3Basepoint) h3Basepoint) ≤ Real.exp R :=
    (exp_h3Dist_basepoint_bounds g).2.trans h
  exact Real.exp_le_exp.mp hexp

/-- If $d(g \cdot j, j) \le R$ then $\|g\|^2 \le 2 e^R$. -/
theorem sl2NormSq_le_of_h3Dist_basepoint_le (g : SpecialLinearGroup (Fin 2) ℂ) {R : ℝ}
    (h : h3Dist (h3Act g h3Basepoint) h3Basepoint ≤ R) :
    sl2NormSq g ≤ 2 * Real.exp R := by
  have hexp : sl2NormSq g / 2 ≤ Real.exp R :=
    (exp_h3Dist_basepoint_bounds g).1.trans (Real.exp_le_exp.mpr h)
  linarith

/-- Inversion symmetry $d(g^{-1} \cdot j, j) = d(g \cdot j, j)$. -/
theorem h3Dist_basepoint_inv (g : SpecialLinearGroup (Fin 2) ℂ) :
    h3Dist (h3Act g⁻¹ h3Basepoint) h3Basepoint = h3Dist (h3Act g h3Basepoint) h3Basepoint := by
  simp only [h3Dist, h3CoshDist_basepoint, sl2NormSq_inv]

/-- Subadditivity $d((g_1 g_2) \cdot j, j) \le d(g_1 \cdot j, j) + d(g_2 \cdot j, j)$ for the
hyperbolic orbital length on $\mathrm{SL}_2(\mathbb{C})$. -/
theorem h3Dist_basepoint_mul_le (g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ) :
    h3Dist (h3Act (g₁ * g₂) h3Basepoint) h3Basepoint ≤
      h3Dist (h3Act g₁ h3Basepoint) h3Basepoint + h3Dist (h3Act g₂ h3Basepoint) h3Basepoint := by
  rw [h3Act_mul]
  calc h3Dist (h3Act g₁ (h3Act g₂ h3Basepoint)) h3Basepoint
      ≤ h3Dist (h3Act g₁ (h3Act g₂ h3Basepoint)) (h3Act g₁ h3Basepoint) +
          h3Dist (h3Act g₁ h3Basepoint) h3Basepoint :=
        h3Dist_triangle _ (h3Act g₁ h3Basepoint) _
    _ = h3Dist (h3Act g₂ h3Basepoint) h3Basepoint + h3Dist (h3Act g₁ h3Basepoint) h3Basepoint := by
        rw [h3Dist_h3Act]
    _ = h3Dist (h3Act g₁ h3Basepoint) h3Basepoint + h3Dist (h3Act g₂ h3Basepoint) h3Basepoint :=
        add_comm _ _

/-- Reverse triangle inequality
$|d((g_1 g_2) \cdot j, j) - d(g_2 \cdot j, j)| \le d(g_1 \cdot j, j)$. -/
theorem abs_h3Dist_basepoint_mul_sub_le (g₁ g₂ : SpecialLinearGroup (Fin 2) ℂ) :
    |h3Dist (h3Act (g₁ * g₂) h3Basepoint) h3Basepoint -
      h3Dist (h3Act g₂ h3Basepoint) h3Basepoint| ≤
      h3Dist (h3Act g₁ h3Basepoint) h3Basepoint := by
  have h1 := h3Dist_basepoint_mul_le g₁ g₂
  have h2 := h3Dist_basepoint_mul_le g₁⁻¹ (g₁ * g₂)
  rw [← mul_assoc, inv_mul_cancel, one_mul, h3Dist_basepoint_inv] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end Papers.arxiv_1205_4416
