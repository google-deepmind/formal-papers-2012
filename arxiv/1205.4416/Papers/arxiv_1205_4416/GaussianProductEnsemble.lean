/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ExternalSpectralInputs
public import Papers.arxiv_1205_4416.FourierCircleMethod
public import Papers.arxiv_1205_4416.GaussianBilinearEnsemble
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Gaussian-Windowed Two-Scale Product Ensemble (Sections 3–9)

Defines the shared smooth two-scale Apollonian product ensemble used across Sections 6, 7, 8, and
9 of Bourgain–Kontorovich (`arXiv:1205.4416v2`):
- **Two-scale product elements** `spinProdElem R₁ R₂ p = γ₁ * γ₂` for
  `(γ₁, γ₂) ∈ apollonianSpinBall R₁ × apollonianSpinBall R₂`, with `spinProdMat R₁ R₂ p` lying in
  `apollonianMonoid`,
- **Smooth sector ramp** `sectorRamp cCurv T a = min 1 (max 0 (2 a / (cCurv T) - 1))` isolating the
  non-cusp sector $a \asymp T$ while remaining $O(1/T)$-Lipschitz in $a$,
- **Gaussian-windowed exponential sums** `gaussProdExpSumSlice` and `gaussProdExpSumMain` and the
  corresponding coprime representation count `gaussProdRepCount`,
- **Exact Fourier coefficient identity** `fourierCoeffUnit_gaussQuadSum_eq`,
- **Unconditional gasket membership** `gaussProdRepCount_ne_zero_mem_gasket`, and
- **Unconditional $\ell^1$ Möbius truncation bound** `gaussProdRepCount_sub_main_L1_le`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Two-Scale Product Ensemble and Smooth Sector Ramp -/

/-- The finite product ensemble `(apollonianSpinBall R₁).attach ×ˢ (apollonianSpinBall R₂).attach`
indexing pairs `(γ₁, γ₂)` in the two-scale Bourgain–Kontorovich ensemble (`eq:fFdef`). -/
@[expose] noncomputable def spinProdEnsemble (R₁ R₂ : ℝ) :
    Finset ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) :=
  (apollonianSpinBall R₁).attach ×ˢ (apollonianSpinBall R₂).attach

/-- Product group element `γ₁ * γ₂ ∈ apollonianSpinGroup` for a pair `p ∈ spinProdEnsemble R₁ R₂`.
-/
@[expose] def spinProdElem (R₁ R₂ : ℝ)
    (p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) :
    apollonianSpinGroup :=
  ⟨p.1.val, ((mem_apollonianSpinBall R₁ p.1.val).mp p.1.property).2⟩ *
    ⟨p.2.val, ((mem_apollonianSpinBall R₂ p.2.val).mp p.2.property).2⟩

/-- `SO_F(ℤ)` matrix `apollonianSpinToSO (γ₁ * γ₂)` for `p ∈ spinProdEnsemble R₁ R₂`. -/
@[expose] def spinProdMat (R₁ R₂ : ℝ)
    (p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  apollonianSpinToSO (spinProdElem R₁ R₂ p)

lemma spinProdMat_mem_apollonianMonoid (R₁ R₂ : ℝ)
    (p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) :
    spinProdMat R₁ R₂ p ∈ apollonianMonoid :=
  apollonianSOMonoid_le_apollonianMonoid
    (apollonianSpinToSO_mem_apollonianSOMonoid (spinProdElem R₁ R₂ p))

/-- Smooth piecewise-linear sector ramp $\psi_{c, T}(a) = \min(1, \max(0, 2 a / (c T) - 1))$:
supported on $a > \frac{1}{2} c T$, equal to $1$ on $a \ge c T$, and $(2/(c T))$-Lipschitz. -/
@[expose] noncomputable def sectorRamp (cCurv T a : ℝ) : ℝ :=
  min 1 (max 0 (2 * a / (cCurv * T) - 1))

lemma sectorRamp_nonneg (cCurv T a : ℝ) : 0 ≤ sectorRamp cCurv T a :=
  le_min zero_le_one (le_max_left 0 _)

lemma sectorRamp_le_one (cCurv T a : ℝ) : sectorRamp cCurv T a ≤ 1 :=
  min_le_left _ _

lemma sectorRamp_eq_zero_of_le {cCurv T a : ℝ} (hc : 0 < cCurv) (hT : 0 < T)
    (ha : a ≤ (1 / 2 : ℝ) * cCurv * T) : sectorRamp cCurv T a = 0 := by
  have hden : 0 < cCurv * T := mul_pos hc hT
  have hle : 2 * a / (cCurv * T) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hden]; linarith
  simp [sectorRamp, max_eq_left hle]

lemma sectorRamp_pos_imp {cCurv T a : ℝ} (hc : 0 < cCurv) (hT : 0 < T)
    (hpos : 0 < sectorRamp cCurv T a) : (1 / 2 : ℝ) * cCurv * T < a := by
  by_contra h
  push Not at h
  rw [sectorRamp_eq_zero_of_le hc hT h] at hpos
  exact lt_irrefl 0 hpos

lemma sectorRamp_eq_one_of_ge {cCurv T a : ℝ} (hc : 0 < cCurv) (hT : 0 < T)
    (ha : cCurv * T ≤ a) : sectorRamp cCurv T a = 1 := by
  have hden : 0 < cCurv * T := mul_pos hc hT
  have hge : 1 ≤ 2 * a / (cCurv * T) - 1 := by
    have : 2 ≤ 2 * a / (cCurv * T) := by rw [le_div_iff₀ hden]; linarith
    linarith
  have hmax : max (0 : ℝ) (2 * a / (cCurv * T) - 1) = 2 * a / (cCurv * T) - 1 :=
    max_eq_right (by linarith)
  simp [sectorRamp, hmax, min_eq_left hge]

lemma sectorRamp_lipschitz {cCurv T : ℝ} (hc : 0 < cCurv) (hT : 0 < T) (a₁ a₂ : ℝ) :
    |sectorRamp cCurv T a₁ - sectorRamp cCurv T a₂| ≤
      (2 / (cCurv * T)) * |a₁ - a₂| := by
  have hden : 0 < cCurv * T := mul_pos hc hT
  set x₁ := max (0 : ℝ) (2 * a₁ / (cCurv * T) - 1)
  set x₂ := max (0 : ℝ) (2 * a₂ / (cCurv * T) - 1)
  have h1 : |min (1 : ℝ) x₁ - min 1 x₂| ≤ |x₁ - x₂| := by
    rw [abs_le]
    have hl := neg_abs_le (x₁ - x₂)
    have hr := le_abs_self (x₁ - x₂)
    constructor
    · rcases le_total (1 : ℝ) x₁ with h | h <;> rcases le_total (1 : ℝ) x₂ with h' | h' <;>
        simp only [min_eq_left, min_eq_right, h, h'] <;> linarith
    · rcases le_total (1 : ℝ) x₁ with h | h <;> rcases le_total (1 : ℝ) x₂ with h' | h' <;>
        simp only [min_eq_left, min_eq_right, h, h'] <;> linarith
  have h2 : |x₁ - x₂| ≤ |(2 * a₁ / (cCurv * T) - 1) - (2 * a₂ / (cCurv * T) - 1)| := by
    dsimp only [x₁, x₂]
    rw [max_comm 0, max_comm 0]
    exact abs_max_sub_max_le_abs _ _ _
  have h3 : (2 * a₁ / (cCurv * T) - 1) - (2 * a₂ / (cCurv * T) - 1) =
      (2 / (cCurv * T)) * (a₁ - a₂) := by ring
  calc |sectorRamp cCurv T a₁ - sectorRamp cCurv T a₂|
      ≤ |(2 * a₁ / (cCurv * T) - 1) - (2 * a₂ / (cCurv * T) - 1)| := h1.trans h2
    _ = |(2 / (cCurv * T)) * (a₁ - a₂)| := by rw [h3]
    _ = (2 / (cCurv * T)) * |a₁ - a₂| := by
        rw [abs_mul, abs_of_pos (div_pos two_pos hden)]

/-- Smooth sector weight on `spinProdEnsemble R₁ R₂`. -/
@[expose] noncomputable def gaussProdWeight (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ : ℝ)
    (p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) : ℝ :=
  sectorRamp cCurv (Real.exp (R₁ + R₂)) ((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℝ)

/-! ### 2. Gaussian-Windowed Product Exponential Sums & Representation Count -/

/-- Single-slice Gaussian-windowed exponential sum on `spinProdEnsemble R₁ R₂` at Möbius divisor
`d`. -/
@[expose] noncomputable def gaussProdExpSumSlice (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ)
    (d : ℕ) (θ : ℝ) : ℂ :=
  ∑ p ∈ spinProdEnsemble R₁ R₂,
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * ((v 0 : ℤ) : ℂ)) *
      gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d θ

/-- Möbius-truncated Gaussian-windowed product exponential sum up to level `U`. -/
@[expose] noncomputable def gaussProdExpSumMain (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ)
    (U : ℕ) (θ : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 U,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ

/-- Exact coprime Gaussian-weighted representation count for `n : ℕ`. -/
@[expose] noncomputable def gaussProdRepCount (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ)
    (n : ℕ) : ℝ :=
  ∑ p ∈ spinProdEnsemble R₁ R₂,
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    gaussProdWeight v₀ cCurv R₁ R₂ p *
      ∑' x : ℤ, ∑' y : ℤ,
        if Int.gcd x y = 1 ∧ parabolicQuad v x y - v 0 = (n : ℤ) then
          Real.exp (-(Real.pi / X ^ 2) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2))
        else 0

/-! ### 3. Periodicity, Continuity, and Gasket Membership -/

private lemma continuous_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [intervalIntegral.integral_add
      ((hf k (Finset.mem_insert_self _ _)).intervalIntegrable a b)
      ((continuous_finset_sum_c s f fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma gaussQuadTerm_eq_mul (A B C : ℤ) (X : ℝ) (d : ℕ) (u v : ℤ) (θ : ℝ) :
    Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ)) =
      ((Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2))) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ)) := by
  rw [Complex.exp_add, Complex.ofReal_exp]
  congr 1; congr 1; push_cast; ring

private lemma gaussQuadTerm_norm (A B C : ℤ) (X : ℝ) (d : ℕ) (u v : ℤ) (θ : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))‖ =
      Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2) *
        Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (v : ℝ) ^ 2) := by
  rw [gaussQuadTerm_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,
    show 2 * Real.pi * Complex.I * (θ : ℂ) *
      (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ) =
      (((2 * Real.pi * θ *
        ((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℝ) : ℂ) *
        Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.exp_add]
  congr 1; ring

/-- `gaussQuadSum A B C X d` is `1`-periodic in `θ`. -/
lemma gaussQuadSum_periodic (A B C : ℤ) (X : ℝ) (d : ℕ) (θ : ℝ) :
    gaussQuadSum A B C X d (θ + 1) = gaussQuadSum A B C X d θ := by
  unfold gaussQuadSum
  congr 1; ext v; congr 1; ext u
  rw [gaussQuadTerm_eq_mul, gaussQuadTerm_eq_mul]
  congr 1
  have h1 : 2 * Real.pi * Complex.I * (((θ + 1 : ℝ) : ℂ)) *
      (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ) =
      2 * Real.pi * Complex.I * (θ : ℂ) *
        (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ) +
      (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `gaussProdExpSumSlice` is `1`-periodic in `θ`. -/
theorem gaussProdExpSumSlice_periodic (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ) (d : ℕ) (θ : ℝ) :
    gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d (θ + 1) =
      gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ := by
  unfold gaussProdExpSumSlice
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  rw [gaussQuadSum_periodic]
  congr 1; congr 1
  have h1 : -2 * Real.pi * Complex.I * (((θ + 1 : ℝ) : ℂ)) *
      ((((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) =
      -2 * Real.pi * Complex.I * (θ : ℂ) *
        ((((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) +
      ((-((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `gaussProdExpSumMain` is `1`-periodic in `θ`. -/
theorem gaussProdExpSumMain_periodic (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ X : ℝ) (U : ℕ) (θ : ℝ) :
    gaussProdExpSumMain v₀ cCurv R₁ R₂ X U (θ + 1) =
      gaussProdExpSumMain v₀ cCurv R₁ R₂ X U θ := by
  unfold gaussProdExpSumMain
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [gaussProdExpSumSlice_periodic]

private noncomputable def gaussQuadInner (A B C : ℤ) (X : ℝ) (d : ℕ) (v : ℤ) (θ : ℝ) : ℂ :=
  ∑' u : ℤ,
    Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))

private lemma gaussQuadInner_continuous (A B C : ℤ) {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d)
    (v : ℤ) : Continuous (gaussQuadInner A B C X d v) := by
  set c := Real.pi * (d : ℝ) ^ 2 / X ^ 2
  have hc : 0 < c := by positivity
  have hsum1 : Summable (fun u : ℤ ↦ Real.exp (-c * (u : ℝ) ^ 2)) := summable_exp_neg_sq hc
  unfold gaussQuadInner
  refine continuous_tsum
    (u := fun u : ℤ ↦ Real.exp (-c * (u : ℝ) ^ 2) * Real.exp (-c * (v : ℝ) ^ 2))
    (fun u ↦ Complex.continuous_exp.comp
      (continuous_const.add ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)))
    (hsum1.mul_right _) (fun u θ ↦ (gaussQuadTerm_norm A B C X d u v θ).le)

private lemma gaussQuadInner_norm_le (A B C : ℤ) {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d)
    (v : ℤ) (θ : ℝ) :
    ‖gaussQuadInner A B C X d v θ‖ ≤
      Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (v : ℝ) ^ 2) *
        ∑' u : ℤ, Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (u : ℝ) ^ 2) := by
  set c := Real.pi * (d : ℝ) ^ 2 / X ^ 2
  have hc : 0 < c := by positivity
  have hsum1 : Summable (fun u : ℤ ↦ Real.exp (-c * (u : ℝ) ^ 2)) := summable_exp_neg_sq hc
  unfold gaussQuadInner
  have hsum_u : Summable (fun u : ℤ ↦
      ‖Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) / (X : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))‖) := by
    simp_rw [gaussQuadTerm_norm A B C X d _ v θ]
    exact hsum1.mul_right _
  calc ‖∑' u : ℤ, _‖
      ≤ ∑' u : ℤ, ‖Complex.exp (-(Real.pi : ℂ) * ((d : ℂ) ^ 2 * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2)) /
          (X : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
            (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsum_u
    _ = Real.exp (-c * (v : ℝ) ^ 2) * ∑' u : ℤ, Real.exp (-c * (u : ℝ) ^ 2) := by
        simp_rw [gaussQuadTerm_norm A B C X d _ v θ]
        rw [tsum_mul_right, mul_comm]

/-- `gaussQuadSum A B C X d` is continuous in `θ` for `1 ≤ d` and `0 < X`. -/
lemma gaussQuadSum_continuous (A B C : ℤ) {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    Continuous (fun θ : ℝ ↦ gaussQuadSum A B C X d θ) := by
  set c := Real.pi * (d : ℝ) ^ 2 / X ^ 2
  have hc : 0 < c := by positivity
  have hsum1 : Summable (fun u : ℤ ↦ Real.exp (-c * (u : ℝ) ^ 2)) := summable_exp_neg_sq hc
  have heq : (fun θ : ℝ ↦ gaussQuadSum A B C X d θ) =
      fun θ : ℝ ↦ ∑' v : ℤ, gaussQuadInner A B C X d v θ := rfl
  rw [heq]
  exact continuous_tsum (f := gaussQuadInner A B C X d)
    (u := fun v : ℤ ↦ Real.exp (-c * (v : ℝ) ^ 2) * ∑' u : ℤ, Real.exp (-c * (u : ℝ) ^ 2))
    (gaussQuadInner_continuous A B C hX hd) (hsum1.mul_right _)
    (gaussQuadInner_norm_le A B C hX hd)

/-- `gaussProdExpSumSlice` is continuous in `θ` for `1 ≤ d` and `0 < X`. -/
theorem gaussProdExpSumSlice_continuous (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ : ℝ)
    {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    Continuous (fun θ : ℝ ↦ gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d θ) := by
  unfold gaussProdExpSumSlice
  refine continuous_finset_sum_c _ _ fun p _ ↦ ?_
  dsimp only
  exact (continuous_const.mul (by fun_prop)).mul (gaussQuadSum_continuous _ _ _ hX hd)

/-- `gaussProdExpSumMain` is continuous in `θ` for `0 < X`. -/
theorem gaussProdExpSumMain_continuous (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ : ℝ)
    {X : ℝ} (hX : 0 < X) (U : ℕ) :
    Continuous (fun θ : ℝ ↦ gaussProdExpSumMain v₀ cCurv R₁ R₂ X U θ) := by
  unfold gaussProdExpSumMain
  refine continuous_finset_sum_c _ _ fun d hd ↦ ?_
  exact continuous_const.mul
    (gaussProdExpSumSlice_continuous v₀ cCurv R₁ R₂ hX (Finset.mem_Icc.mp hd).1)

/-- **Unconditional Gasket Membership**: if `gaussProdRepCount v₀ cCurv R₁ R₂ X n ≠ 0` and
`descartesForm v₀ = 0`, then `(n : ℤ) ∈ gasketCurvatures v₀`. -/
theorem gaussProdRepCount_ne_zero_mem_gasket {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (cCurv R₁ R₂ X : ℝ) (n : ℕ)
    (hne : gaussProdRepCount v₀ cCurv R₁ R₂ X n ≠ 0) :
    (n : ℤ) ∈ gasketCurvatures v₀ := by
  unfold gaussProdRepCount at hne
  obtain ⟨p, _, hp_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have htsum_ne : (∑' x : ℤ, ∑' y : ℤ,
      if Int.gcd x y = 1 ∧
          parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) x y - (spinProdMat R₁ R₂ p *ᵥ v₀) 0 = (n : ℤ)
      then Real.exp (-(Real.pi / X ^ 2) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) else 0) ≠ 0 :=
    right_ne_zero_of_mul hp_ne
  obtain ⟨x, hx_ne⟩ : ∃ x : ℤ, (∑' y : ℤ,
      if Int.gcd x y = 1 ∧
          parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) x y - (spinProdMat R₁ R₂ p *ᵥ v₀) 0 = (n : ℤ)
      then Real.exp (-(Real.pi / X ^ 2) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) else 0) ≠ 0 := by
    by_contra hall; push Not at hall
    exact htsum_ne (by simp_rw [hall]; exact tsum_zero)
  obtain ⟨y, hy_ne⟩ : ∃ y : ℤ, (if Int.gcd x y = 1 ∧
          parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) x y - (spinProdMat R₁ R₂ p *ᵥ v₀) 0 = (n : ℤ)
      then Real.exp (-(Real.pi / X ^ 2) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) else 0) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hx_ne (by simp_rw [hall]; exact tsum_zero)
  split_ifs at hy_ne with hcond
  · rw [← hcond.2]
    exact orbit_parabolicQuad_mem_gasketCurvatures hdesc
      (spinProdMat_mem_apollonianMonoid R₁ R₂ p) x y
      (Int.isCoprime_iff_gcd_eq_one.mpr hcond.1)
  · exact absurd rfl hy_ne

/-! ### 4. Exact Fourier Coefficient of `gaussQuadSum` -/

private lemma integral_cexp_int_unit (k : ℤ) :
    ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hne : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hk'
    have hderiv : ∀ θ : ℝ,
        HasDerivAt (fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) /
            (2 * Real.pi * Complex.I * (k : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul
          (2 * Real.pi * Complex.I * (k : ℂ))
      have h2 := h1.cexp.div_const (2 * Real.pi * Complex.I * (k : ℂ))
      simpa [mul_div_cancel_right₀ _ hne] using h2
    have hcont : Continuous (fun θ : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (θ : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
      (hcont.intervalIntegrable 0 1)]
    simp only [hk, ↓reduceIte, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    rw [show 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, sub_self]

/-- **Exact Fourier Coefficient of `e(-θ a) * gaussQuadSum A B C X d θ`**. -/
theorem fourierCoeffUnit_gaussQuadSum_eq (A B C a : ℤ) {X : ℝ} (hX : 0 < X)
    {d : ℕ} (hd : 1 ≤ d) (n : ℤ) :
    fourierCoeffUnit (fun θ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)) *
        gaussQuadSum A B C X d θ) n =
      ((∑' u : ℤ, ∑' v : ℤ,
        if (d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) - a = n then
          Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2)))
        else 0 : ℝ) : ℂ) := by
  set c := Real.pi * (d : ℝ) ^ 2 / X ^ 2
  have hc : 0 < c := by positivity
  have hsum1 : Summable (fun u : ℤ ↦ Real.exp (-c * (u : ℝ) ^ 2)) := summable_exp_neg_sq hc
  set g : ℤ × ℤ → ℝ → ℂ := fun p θ ↦
    ((Real.exp (-(c * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2))) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        (((d : ℤ) ^ 2 * (A * p.2 ^ 2 + 2 * B * p.2 * p.1 + C * p.1 ^ 2) - a - n : ℤ) : ℂ) *
        (θ : ℂ))
  have hg_norm : ∀ p : ℤ × ℤ, ∀ θ : ℝ,
      ‖g p θ‖ = Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2) := by
    intro p θ
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show 2 * Real.pi * Complex.I *
        (((d : ℤ) ^ 2 * (A * p.2 ^ 2 + 2 * B * p.2 * p.1 + C * p.1 ^ 2) - a - n : ℤ) : ℂ) *
        (θ : ℂ) =
        (((2 * Real.pi *
          ((d : ℤ) ^ 2 * (A * p.2 ^ 2 + 2 * B * p.2 * p.1 + C * p.1 ^ 2) - a - n : ℤ) * θ : ℝ) :
          ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Real.exp_add]
    congr 1; ring
  have hprod_sum : Summable (fun p : ℤ × ℤ ↦
      Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * (p.2 : ℝ) ^ 2)) :=
    hsum1.mul_of_nonneg hsum1 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hpoint : ∀ θ : ℝ,
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)) *
          gaussQuadSum A B C X d θ *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) =
        ∑' p : ℤ × ℤ, g p θ := by
    intro θ
    have hg_sum : Summable (fun p : ℤ × ℤ ↦ g p θ) :=
      Summable.of_norm_bounded hprod_sum (fun p ↦ (hg_norm p θ).le)
    rw [hg_sum.tsum_prod]
    have hmul_comm :
        Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)) *
          gaussQuadSum A B C X d θ *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) =
        (Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))) *
          gaussQuadSum A B C X d θ := by ring
    rw [hmul_comm]
    unfold gaussQuadSum
    rw [← tsum_mul_left]
    congr 1; ext v
    rw [← tsum_mul_left]
    congr 1; ext u
    dsimp only [g]
    rw [gaussQuadTerm_eq_mul]
    have hexp_eq :
        Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) - a - n : ℤ) : ℂ) *
          (θ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = ((Real.exp (-(c * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2))) : ℝ) : ℂ) *
            (Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) * (a : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                (((d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) : ℤ) : ℂ))) := by ring
      _ = _ := by rw [hexp_eq]
  unfold fourierCoeffUnit
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hint_tsum : ∫ θ in Set.Ioc (0 : ℝ) 1, ∑' p : ℤ × ℤ, g p θ =
      ∑' p : ℤ × ℤ, ∫ θ in Set.Ioc (0 : ℝ) 1, g p θ := by
    symm
    refine MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun p ↦ (by fun_prop : Continuous (g p)).integrableOn_Ioc) ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) hprod_sum
    simp_rw [hg_norm p]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]
    simp
  rw [hint_tsum]
  have heval : ∀ p : ℤ × ℤ,
      ∫ θ in Set.Ioc (0 : ℝ) 1, g p θ =
        ((if (d : ℤ) ^ 2 * (A * p.2 ^ 2 + 2 * B * p.2 * p.1 + C * p.1 ^ 2) - a = n then
            Real.exp (-(c * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)))
          else 0 : ℝ) : ℂ) := by
    intro p
    rw [← intervalIntegral.integral_of_le zero_le_one]
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int_unit]
    by_cases h : (d : ℤ) ^ 2 * (A * p.2 ^ 2 + 2 * B * p.2 * p.1 + C * p.1 ^ 2) - a = n
    · simp [h]
    · have hsub : (d : ℤ) ^ 2 * (A * p.2 ^ 2 + 2 * B * p.2 * p.1 + C * p.1 ^ 2) - a - n ≠ 0 := by
        omega
      simp [h, hsub]
  simp_rw [heval]
  have hreal_sum : Summable (fun p : ℤ × ℤ ↦
      if (d : ℤ) ^ 2 * (A * p.2 ^ 2 + 2 * B * p.2 * p.1 + C * p.1 ^ 2) - a = n then
        Real.exp (-(c * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)))
      else 0) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun p ↦ ?_) hprod_sum
    split_ifs
    · rw [show -(c * ((p.2 : ℝ) ^ 2 + (p.1 : ℝ) ^ 2)) =
          -c * (p.1 : ℝ) ^ 2 + -c * (p.2 : ℝ) ^ 2 by ring, Real.exp_add]
    · positivity
  rw [← Complex.ofReal_tsum]
  congr 1
  exact hreal_sum.tsum_prod.trans (Summable.tsum_comm (f := fun v u ↦
    if (d : ℤ) ^ 2 * (A * u ^ 2 + 2 * B * u * v + C * v ^ 2) - a = n then
      Real.exp (-(c * ((u : ℝ) ^ 2 + (v : ℝ) ^ 2))) else 0) hreal_sum).symm

/-! ### 5. Helper Lemmas for the Unconditional $\ell^1$ Möbius-Truncation Bound -/

private lemma abs_moebius_le_one (d : ℕ) : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

private lemma sum_divisors_moebius_real {m : ℕ} (hm : 0 < m) :
    (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      if m = 1 then 1 else 0 := by
  have hm_int : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) =
      if m = 1 then 1 else 0 := by
    have hmz : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m =
        if m = 1 then 1 else 0 := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
      simp [ArithmeticFunction.one_apply]
    have hconv : ∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
        ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
      have h1 : ∀ p ∈ m.divisorsAntidiagonal,
          ArithmeticFunction.moebius p.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) p.2 =
            ArithmeticFunction.moebius p.1 := by
        intro p hp
        have hp2 : p.2 ≠ 0 := by
          intro h0; have := (Nat.mem_divisorsAntidiagonal.mp hp).1; rw [h0, mul_zero] at this
          omega
        simp [ArithmeticFunction.zeta_apply, hp2]
      rw [Finset.sum_congr rfl h1, Nat.sum_divisorsAntidiagonal (f := fun a _ ↦
        ArithmeticFunction.moebius a)]
    rw [← hconv]; exact hmz
  exact_mod_cast hm_int

private lemma summable_inv_sq_shift (U : ℕ) (hU : 1 ≤ U) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((U + 1 + k : ℕ) : ℝ) ^ 2) ∧
      ∑' k : ℕ, (1 : ℝ) / ((U + 1 + k : ℕ) : ℝ) ^ 2 ≤ 2 / (U : ℝ) := by
  have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
  have htel : ∀ k : ℕ,
      (1 : ℝ) / ((U + 1 + k : ℕ) : ℝ) ^ 2 ≤
        1 / ((U + k : ℕ) : ℝ) - 1 / ((U + 1 + k : ℕ) : ℝ) := by
    intro k
    have h1 : (0 : ℝ) < ((U + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((U + 1 + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : ((U + 1 + k : ℕ) : ℝ) - ((U + k : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [div_sub_div _ _ h1.ne' h2.ne', one_mul, mul_one, hdiff]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos h1 h2) (by
      have : ((U + k : ℕ) : ℝ) ≤ ((U + 1 + k : ℕ) : ℝ) := by
        exact_mod_cast (by omega : U + k ≤ U + 1 + k)
      nlinarith)
  have hnn_tel : ∀ k : ℕ,
      0 ≤ (1 : ℝ) / ((U + k : ℕ) : ℝ) - 1 / ((U + 1 + k : ℕ) : ℝ) := fun k ↦ by
    have h1 : (0 : ℝ) < ((U + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_left zero_le_one h1
      (by exact_mod_cast (by omega : U + k ≤ U + 1 + k))
  have hhasSum : HasSum (fun k : ℕ ↦
      (1 : ℝ) / ((U + k : ℕ) : ℝ) - 1 / ((U + 1 + k : ℕ) : ℝ)) (1 / (U : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnn_tel]
    have hpart : ∀ n : ℕ,
        ∑ k ∈ Finset.range n,
          ((1 : ℝ) / ((U + k : ℕ) : ℝ) - 1 / ((U + 1 + k : ℕ) : ℝ)) =
        1 / (U : ℝ) - 1 / ((U + n : ℕ) : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have : U + (n + 1) = U + 1 + n := by omega
        rw [this]; ring
    simp_rw [hpart]
    have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((U + n : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := h1.comp (Filter.tendsto_add_atTop_nat U)
      refine h2.congr fun n ↦ ?_
      simp [one_div, add_comm]
    simpa using tendsto_const_nhds.sub hzero
  have hsum_lhs : Summable (fun k : ℕ ↦ (1 : ℝ) / ((U + 1 + k : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) htel hhasSum.summable
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' k : ℕ, (1 : ℝ) / ((U + 1 + k : ℕ) : ℝ) ^ 2
      ≤ ∑' k : ℕ, ((1 : ℝ) / ((U + k : ℕ) : ℝ) - 1 / ((U + 1 + k : ℕ) : ℝ)) :=
        hsum_lhs.tsum_le_tsum htel hhasSum.summable
    _ = 1 / (U : ℝ) := hhasSum.tsum_eq
    _ ≤ 2 / (U : ℝ) := div_le_div_of_nonneg_right (by norm_num) hU_pos.le

private lemma gauss2D_nonzero_slice_le {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    (∑' uw : ℤ × ℤ,
      if uw ≠ (0, 0) then
        Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2)))
      else 0) ≤ 16 * X ^ 2 / (d : ℝ) ^ 2 := by
  set c := Real.pi * (d : ℝ) ^ 2 / X ^ 2
  have hc : 0 < c := by positivity
  have hs := summable_exp_neg_sq hc
  have hprod : Summable (fun uw : ℤ × ℤ ↦
      Real.exp (-(c * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2)))) :=
    (hs.mul_of_nonneg hs (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)).congr fun uw ↦ by rw [← Real.exp_add]; congr 1; ring
  have hsplit := hprod.tsum_eq_add_tsum_ite (0, 0)
  have h0val : Real.exp (-(c * (((0 : ℤ) : ℝ) ^ 2 + ((0 : ℤ) : ℝ) ^ 2))) = 1 := by simp
  rw [h0val] at hsplit
  have htot : (∑' uw : ℤ × ℤ, Real.exp (-(c * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2)))) =
      (∑' u : ℤ, Real.exp (-c * (u : ℝ) ^ 2)) ^ 2 := by
    rw [sq, tsum_mul_tsum_of_summable_norm hs.norm hs.norm]
    congr 1; ext uw; rw [← Real.exp_add]; congr 1; ring
  have hite : (∑' uw : ℤ × ℤ,
      if uw ≠ (0, 0) then Real.exp (-(c * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2))) else 0) =
      ∑' uw : ℤ × ℤ,
        if uw = (0, 0) then 0 else Real.exp (-(c * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2))) := by
    congr 1; ext uw; by_cases h : uw = (0, 0) <;> simp [h]
  have hle := gauss2D_nonzero_sum_le hd hX
  linarith

private lemma gauss2D_nonzero_reidx {X : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    (∑' uw : ℤ × ℤ,
      if uw ≠ (0, 0) then
        Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2)))
      else 0) =
    ∑' xy : ℤ × ℤ,
      if xy ≠ (0, 0) ∧ d ∣ Int.gcd xy.1 xy.2 then
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
      else 0 := by
  let ι : ℤ × ℤ → ℤ × ℤ := fun uw ↦ ((d : ℤ) * uw.1, (d : ℤ) * uw.2)
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    simp only [ι, Prod.mk.injEq] at hab
    exact Prod.ext (mul_left_cancel₀ hd_ne hab.1) (mul_left_cancel₀ hd_ne hab.2)
  rw [← hι_inj.tsum_eq (f := fun xy : ℤ × ℤ ↦
    if xy ≠ (0, 0) ∧ d ∣ Int.gcd xy.1 xy.2 then
      Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0)]
  · congr 1; ext uw; dsimp only [ι]
    have hdvd : d ∣ Int.gcd ((d : ℤ) * uw.1) ((d : ℤ) * uw.2) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp (dvd_mul_right _ _))
        (Int.ofNat_dvd_left.mp (dvd_mul_right _ _))
    have hne_iff : ((d : ℤ) * uw.1, (d : ℤ) * uw.2) ≠ (0, 0) ↔ uw ≠ (0, 0) := by
      have hd0 : d ≠ 0 := by omega
      simp [hd0, Prod.ext_iff]
    have hexp : -(Real.pi / X ^ 2) * ((((d : ℤ) * uw.1 : ℤ) : ℝ) ^ 2 +
        (((d : ℤ) * uw.2 : ℤ) : ℝ) ^ 2) =
        -(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2)) := by
      simp only [Int.cast_mul, Int.cast_natCast]; ring
    split_ifs with h1 h2 h3
    · exact congrArg Real.exp hexp.symm
    · exact absurd ⟨hne_iff.mpr h1, hdvd⟩ h2
    · exact absurd (hne_iff.mp h3.1) h1
    · rfl
  · intro xy hsupp
    rw [Function.mem_support] at hsupp
    split_ifs at hsupp with hcond
    · have h1 : (d : ℤ) ∣ xy.1 := (Int.ofNat_dvd_left.mpr hcond.2).trans (Int.gcd_dvd_left _ _)
      have h2 : (d : ℤ) ∣ xy.2 := (Int.ofNat_dvd_left.mpr hcond.2).trans (Int.gcd_dvd_right _ _)
      obtain ⟨u, hu⟩ := h1; obtain ⟨w, hw⟩ := h2
      exact ⟨(u, w), Prod.ext hu.symm hw.symm⟩
    · exact absurd rfl hsupp

private lemma gauss2D_divisor_summable {X : ℝ} (hX : 0 < X) (U : ℕ) :
    Summable (fun xy : ℤ × ℤ ↦
      (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
        Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) := by
  set c0 := Real.pi / X ^ 2
  have hc0 : 0 < c0 := by positivity
  have hc2 : 0 < c0 / 2 := by positivity
  have hsum2 := summable_exp_neg_sq hc2
  have hprod2 : Summable (fun xy : ℤ × ℤ ↦
      (2 / c0) * (Real.exp (-(c0 / 2) * (xy.1 : ℝ) ^ 2) *
        Real.exp (-(c0 / 2) * (xy.2 : ℝ) ^ 2))) :=
    (hsum2.mul_of_nonneg hsum2 (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun xy ↦ ?_) hprod2
  have hcard : (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) ≤
      (xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2 := by
    have h1 : ((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card ≤
        Int.gcd xy.1 xy.2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.card_divisors_le_self _)
    have h2 : (Int.gcd xy.1 xy.2 : ℝ) ≤ (xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2 := by
      by_cases hx : xy.1 = 0
      · by_cases hy : xy.2 = 0
        · simp [hx, hy]
        · have hle : (Int.gcd xy.1 xy.2 : ℝ) ≤ (xy.2.natAbs : ℝ) := by
            exact_mod_cast (by simp [hx] : Int.gcd xy.1 xy.2 ≤ xy.2.natAbs)
          have hpos : (1 : ℝ) ≤ (xy.2.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hy
          have hsq : ((xy.2.natAbs : ℝ)) ^ 2 = (xy.2 : ℝ) ^ 2 := by
            rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
          nlinarith [sq_nonneg (xy.1 : ℝ)]
      · have hle : (Int.gcd xy.1 xy.2 : ℝ) ≤ (xy.1.natAbs : ℝ) := by
          exact_mod_cast Nat.gcd_le_left _ (Int.natAbs_pos.mpr hx)
        have hpos : (1 : ℝ) ≤ (xy.1.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hx
        have hsq : ((xy.1.natAbs : ℝ)) ^ 2 = (xy.1 : ℝ) ^ 2 := by
          rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
        nlinarith [sq_nonneg (xy.2 : ℝ)]
    exact (Nat.cast_le.mpr h1).trans h2
  have hexp_bd : ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) *
      Real.exp (-(c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) ≤ 2 / c0 := by
    have h1 := Real.add_one_le_exp ((c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
    have h2 : (c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) *
        Real.exp (-((c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
    have h3 : ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) *
        Real.exp (-(c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) =
        (2 / c0) * ((c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) *
          Real.exp (-((c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)))) := by field_simp
    rw [h3]; nlinarith [div_pos two_pos hc0]
  have hexp_split : Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) =
      Real.exp (-(c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) *
        (Real.exp (-(c0 / 2) * (xy.1 : ℝ) ^ 2) * Real.exp (-(c0 / 2) * (xy.2 : ℝ) ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
        Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
      ≤ ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) *
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by gcongr
    _ = (((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2) *
          Real.exp (-(c0 / 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) *
        (Real.exp (-(c0 / 2) * (xy.1 : ℝ) ^ 2) * Real.exp (-(c0 / 2) * (xy.2 : ℝ) ^ 2)) := by
        rw [hexp_split]; ring
    _ ≤ (2 / c0) * (Real.exp (-(c0 / 2) * (xy.1 : ℝ) ^ 2) *
          Real.exp (-(c0 / 2) * (xy.2 : ℝ) ^ 2)) := by gcongr

private lemma gauss2D_tail_global_le {X : ℝ} (hX : 0 < X) {U : ℕ} (hU : 1 ≤ U) :
    (∑' xy : ℤ × ℤ,
      if xy ≠ (0, 0) then
        (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
          Real.exp (-(Real.pi / X ^ 2) * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
      else 0) ≤ 32 * X ^ 2 / (U : ℝ) := by
  set c0 := Real.pi / X ^ 2
  have hc0 : 0 < c0 := by positivity
  have hsum0 := summable_exp_neg_sq hc0
  have hprod0 : Summable (fun xy : ℤ × ℤ ↦
      Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) :=
    (hsum0.mul_of_nonneg hsum0 (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)).congr fun xy ↦ by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨hsum_inv, hinv_le⟩ := summable_inv_sq_shift U hU
  have hprod_kxy : Summable (fun p : ℕ × (ℤ × ℤ) ↦
      if p.2 ≠ (0, 0) ∧ (U + 1 + p.1) ∣ Int.gcd p.2.1 p.2.2 then
        Real.exp (-c0 * ((p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2)) else 0) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by split_ifs <;> positivity)]
    refine ⟨fun k ↦ Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hprod0, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
      (hsum_inv.mul_left (16 * X ^ 2))
    rw [← gauss2D_nonzero_reidx (X := X) (by omega : 1 ≤ U + 1 + k), mul_one_div]
    exact gauss2D_nonzero_slice_le hX (by omega : 1 ≤ U + 1 + k)
  have hdiv_to_k : ∀ xy : ℤ × ℤ,
      (if xy ≠ (0, 0) then
        (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0) =
      ∑' k : ℕ,
        if xy ≠ (0, 0) ∧ (U + 1 + k) ∣ Int.gcd xy.1 xy.2 then
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0 := by
    intro xy
    by_cases h0 : xy = (0, 0)
    · simp [h0]
    · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
      have hgcd_pos : 0 < Int.gcd xy.1 xy.2 := by
        rcases xy with ⟨x, y⟩
        have : x ≠ 0 ∨ y ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (Prod.ext hall.1 hall.2)
        rcases this with hx | hy
        · exact Nat.pos_of_ne_zero fun h ↦
            hx (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h))
        · exact Nat.pos_of_ne_zero fun h ↦
            hy (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h))
      rw [tsum_eq_sum (s := Finset.range (Int.gcd xy.1 xy.2))]
      · rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        congr 1; congr 1
        refine Finset.card_bij (fun d _ ↦ d - (U + 1)) ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range] at hd ⊢
          have hd_le := Nat.le_of_dvd hgcd_pos hd.1.1
          have : U + 1 + (d - (U + 1)) = d := by omega
          exact ⟨by omega, by rw [this]; exact hd.1.1⟩
        · intro d₁ hd₁ d₂ hd₂ h
          simp only [Finset.mem_filter] at hd₁ hd₂; omega
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          refine ⟨U + 1 + k, ?_, by omega⟩
          simp only [Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hk.2, hgcd_pos.ne'⟩, by omega⟩
      · intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        split_ifs with hdvd
        · exfalso; have := Nat.le_of_dvd hgcd_pos hdvd; omega
        · rfl
  simp_rw [hdiv_to_k]
  have hprod_unc : Summable (Function.uncurry (fun (k : ℕ) (xy : ℤ × ℤ) ↦
      if xy ≠ (0, 0) ∧ (U + 1 + k) ∣ Int.gcd xy.1 xy.2 then
        Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0)) := hprod_kxy
  have hcomm : (∑' xy : ℤ × ℤ, ∑' k : ℕ,
      if xy ≠ (0, 0) ∧ (U + 1 + k) ∣ Int.gcd xy.1 xy.2 then
        Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0) =
      ∑' k : ℕ, ∑' xy : ℤ × ℤ,
        if xy ≠ (0, 0) ∧ (U + 1 + k) ∣ Int.gcd xy.1 xy.2 then
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0 :=
    Summable.tsum_comm hprod_unc
  rw [hcomm]
  have hbd_k : ∀ k : ℕ,
      (∑' xy : ℤ × ℤ,
        if xy ≠ (0, 0) ∧ (U + 1 + k) ∣ Int.gcd xy.1 xy.2 then
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0) ≤
      16 * X ^ 2 * ((1 : ℝ) / ((U + 1 + k : ℕ) : ℝ) ^ 2) := fun k ↦ by
    rw [← gauss2D_nonzero_reidx (X := X) (by omega : 1 ≤ U + 1 + k), mul_one_div]
    exact gauss2D_nonzero_slice_le hX (by omega : 1 ≤ U + 1 + k)
  calc ∑' k : ℕ, _
      ≤ ∑' k : ℕ, (16 * X ^ 2 * ((1 : ℝ) / ((U + 1 + k : ℕ) : ℝ) ^ 2)) :=
        (Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity)
          hbd_k (hsum_inv.mul_left _)).tsum_le_tsum hbd_k (hsum_inv.mul_left _)
    _ = 16 * X ^ 2 * ∑' k : ℕ, (1 : ℝ) / ((U + 1 + k : ℕ) : ℝ) ^ 2 := tsum_mul_left
    _ ≤ 16 * X ^ 2 * (2 / (U : ℝ)) := by gcongr
    _ = 32 * X ^ 2 / (U : ℝ) := by ring

private lemma gauss2D_per_vec_L1_le (v : Fin 4 → ℤ) (hv0 : 0 < v 0)
    {X : ℝ} (hX : 0 < X) {U : ℕ} (hU : 1 ≤ U) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      |(∑' x : ℤ, ∑' y : ℤ,
          if Int.gcd x y = 1 ∧ parabolicQuad v x y - v 0 = (n : ℤ) then
            Real.exp (-(Real.pi / X ^ 2) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) else 0) -
        (∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑' u : ℤ, ∑' w : ℤ,
              if (d : ℤ) ^ 2 * parabolicQuad v u w - v 0 = (n : ℤ) then
                Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((u : ℝ) ^ 2 + (w : ℝ) ^ 2)))
              else 0)| ≤
      32 * X ^ 2 / (U : ℝ) := by
  set c0 := Real.pi / X ^ 2
  have hc0 : 0 < c0 := by positivity
  have hsum0 := summable_exp_neg_sq hc0
  have hprod0 : Summable (fun xy : ℤ × ℤ ↦
      Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))) :=
    (hsum0.mul_of_nonneg hsum0 (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)).congr fun xy ↦ by rw [← Real.exp_add]; congr 1; ring
  have hdiv_sum := gauss2D_divisor_summable hX U
  have hslice_eq : ∀ (d : ℕ) (hd : 1 ≤ d) (n : ℕ),
      (∑' u : ℤ, ∑' w : ℤ,
        if (d : ℤ) ^ 2 * parabolicQuad v u w - v 0 = (n : ℤ) then
          Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((u : ℝ) ^ 2 + (w : ℝ) ^ 2)))
        else 0) =
      ∑' xy : ℤ × ℤ,
        if d ∣ Int.gcd xy.1 xy.2 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
        else 0 := by
    intro d hd n
    have hcd : 0 < Real.pi * (d : ℝ) ^ 2 / X ^ 2 := by positivity
    have hsumd := summable_exp_neg_sq hcd
    have hprodd : Summable (fun uw : ℤ × ℤ ↦
        if (d : ℤ) ^ 2 * parabolicQuad v uw.1 uw.2 - v 0 = (n : ℤ) then
          Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2)))
        else 0) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun uw ↦ ?_)
        (hsumd.mul_of_nonneg hsumd (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le))
      split_ifs
      · rw [show -(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2)) =
            -(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (uw.1 : ℝ) ^ 2 +
            -(Real.pi * (d : ℝ) ^ 2 / X ^ 2) * (uw.2 : ℝ) ^ 2 by ring, Real.exp_add]
      · positivity
    rw [← hprodd.tsum_prod]
    let ι : ℤ × ℤ → ℤ × ℤ := fun uw ↦ ((d : ℤ) * uw.1, (d : ℤ) * uw.2)
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    have hι_inj : Function.Injective ι := fun a b hab ↦ by
      simp only [ι, Prod.mk.injEq] at hab
      exact Prod.ext (mul_left_cancel₀ hd_ne hab.1) (mul_left_cancel₀ hd_ne hab.2)
    rw [← hι_inj.tsum_eq (f := fun xy : ℤ × ℤ ↦
      if d ∣ Int.gcd xy.1 xy.2 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
        Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0)]
    · congr 1; ext uw; dsimp only [ι]
      have hdvd : d ∣ Int.gcd ((d : ℤ) * uw.1) ((d : ℤ) * uw.2) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp (dvd_mul_right _ _))
          (Int.ofNat_dvd_left.mp (dvd_mul_right _ _))
      have hq : parabolicQuad v ((d : ℤ) * uw.1) ((d : ℤ) * uw.2) =
          (d : ℤ) ^ 2 * parabolicQuad v uw.1 uw.2 := by unfold parabolicQuad; ring
      have hexp : -c0 * ((((d : ℤ) * uw.1 : ℤ) : ℝ) ^ 2 + (((d : ℤ) * uw.2 : ℤ) : ℝ) ^ 2) =
          -(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((uw.1 : ℝ) ^ 2 + (uw.2 : ℝ) ^ 2)) := by
        simp only [c0, Int.cast_mul, Int.cast_natCast]; ring
      split_ifs with h1 h2 h3
      · exact congrArg Real.exp hexp.symm
      · exact absurd ⟨hdvd, by rw [hq]; exact h1⟩ h2
      · exact absurd (by rw [← hq]; exact h3.2) h1
      · rfl
    · intro xy hsupp
      rw [Function.mem_support] at hsupp
      split_ifs at hsupp with hcond
      · obtain ⟨u, hu⟩ := (Int.ofNat_dvd_left.mpr hcond.1).trans (Int.gcd_dvd_left _ _)
        obtain ⟨w, hw'⟩ := (Int.ofNat_dvd_left.mpr hcond.1).trans (Int.gcd_dvd_right _ _)
        exact ⟨(u, w), Prod.ext hu.symm hw'.symm⟩
      · exact absurd rfl hsupp
  have hdiff_n : ∀ n ∈ Finset.range (N + 1),
      |(∑' x : ℤ, ∑' y : ℤ,
          if Int.gcd x y = 1 ∧ parabolicQuad v x y - v 0 = (n : ℤ) then
            Real.exp (-c0 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) else 0) -
        (∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑' u : ℤ, ∑' w : ℤ,
              if (d : ℤ) ^ 2 * parabolicQuad v u w - v 0 = (n : ℤ) then
                Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((u : ℝ) ^ 2 + (w : ℝ) ^ 2)))
              else 0)| ≤
      ∑' xy : ℤ × ℤ,
        if parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
          (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
            Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
        else 0 := by
    intro n _
    have hs1 : Summable (fun xy : ℤ × ℤ ↦
        if Int.gcd xy.1 xy.2 = 1 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hprod0
    rw [← hs1.tsum_prod]
    have hs2 : Summable (fun xy : ℤ × ℤ ↦
        ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          if d ∣ Int.gcd xy.1 xy.2 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
            Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0) :=
      summable_sum fun d _ ↦ Summable.mul_left _ (Summable.of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hprod0)
    have hsum_d_eq : (∑ d ∈ Finset.Icc 1 U,
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑' u : ℤ, ∑' w : ℤ,
              if (d : ℤ) ^ 2 * parabolicQuad v u w - v 0 = (n : ℤ) then
                Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((u : ℝ) ^ 2 + (w : ℝ) ^ 2)))
              else 0) =
        ∑' xy : ℤ × ℤ,
          ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            if d ∣ Int.gcd xy.1 xy.2 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
              Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0 := by
      rw [Finset.sum_congr rfl fun d hd ↦ by
        rw [hslice_eq d (Finset.mem_Icc.mp hd).1 n, ← tsum_mul_left],
        Summable.tsum_finsetSum]
      intro d _
      exact Summable.mul_left _ (Summable.of_nonneg_of_le
        (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hprod0)
    rw [hsum_d_eq, ← hs1.tsum_sub hs2]
    have hterm_le : ∀ xy : ℤ × ℤ,
        |(if Int.gcd xy.1 xy.2 = 1 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
            Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0) -
          (∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            if d ∣ Int.gcd xy.1 xy.2 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
              Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0)| ≤
        if parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
          (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
            Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
        else 0 := by
      intro xy
      by_cases hq : parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ)
      · simp only [hq, and_true, ↓reduceIte]
        have hxy_ne : xy ≠ (0, 0) := by
          intro h0; rw [h0] at hq
          simp only [parabolicQuad, zero_pow two_ne_zero, mul_zero, add_zero, zero_sub] at hq
          omega
        have hgcd_pos : 0 < Int.gcd xy.1 xy.2 := by
          rcases xy with ⟨x, y⟩
          have : x ≠ 0 ∨ y ≠ 0 := by
            by_contra hall; push Not at hall; exact hxy_ne (Prod.ext hall.1 hall.2)
          rcases this with hx | hy
          · exact Nat.pos_of_ne_zero fun h ↦
              hx (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h))
          · exact Nat.pos_of_ne_zero fun h ↦
              hy (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h))
        have hmob := (sum_divisors_moebius_real hgcd_pos).symm
        have hleft : (if Int.gcd xy.1 xy.2 = 1 then
            Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0) =
            (∑ d ∈ (Int.gcd xy.1 xy.2).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
              Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
          rw [← hmob]; split_ifs <;> ring
        have hright : (∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            if d ∣ Int.gcd xy.1 xy.2 then Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
            else 0) =
            (∑ d ∈ (Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ ¬ U < d),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
              Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
          rw [Finset.sum_mul]
          have hfilt : (∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              if d ∣ Int.gcd xy.1 xy.2 then Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
              else 0) =
              ∑ d ∈ (Finset.Icc 1 U).filter (fun d ↦ d ∣ Int.gcd xy.1 xy.2),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                  Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            split_ifs <;> ring
          rw [hfilt]
          have hset : (Finset.Icc 1 U).filter (fun d ↦ d ∣ Int.gcd xy.1 xy.2) =
              (Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ ¬ U < d) := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, not_lt]
            constructor
            · rintro ⟨⟨_, hdU⟩, hdvd⟩; exact ⟨⟨hdvd, hgcd_pos.ne'⟩, hdU⟩
            · rintro ⟨⟨hdvd, _⟩, hdU⟩
              exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hgcd_pos, hdU⟩, hdvd⟩
          rw [hset]
        have hsplit := Finset.sum_filter_add_sum_filter_not (Int.gcd xy.1 xy.2).divisors
          (fun d ↦ U < d) (fun d ↦ ((ArithmeticFunction.moebius d : ℤ) : ℝ))
        have hsub_eq :
            (if Int.gcd xy.1 xy.2 = 1 then Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
              else 0) -
            (∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
              if d ∣ Int.gcd xy.1 xy.2 then Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
              else 0) =
            (∑ d ∈ (Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d),
              ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
              Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) := by
          rw [hleft, hright, ← sub_mul]; congr 1; linarith
        rw [hsub_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
        gcongr
        calc |∑ d ∈ (Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d),
                ((ArithmeticFunction.moebius d : ℤ) : ℝ)|
            ≤ ∑ d ∈ (Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d),
                |((ArithmeticFunction.moebius d : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ (Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d), (1 : ℝ) :=
              Finset.sum_le_sum fun d _ ↦ abs_moebius_le_one d
          _ = (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) := by simp
      · simp [hq]
    set f1 : ℤ × ℤ → ℝ := fun xy ↦
      if Int.gcd xy.1 xy.2 = 1 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
        Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0
    set f2 : ℤ × ℤ → ℝ := fun xy ↦
      ∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
        if d ∣ Int.gcd xy.1 xy.2 ∧ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0
    set fR : ℤ × ℤ → ℝ := fun xy ↦
      if parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
        (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
      else 0
    have hrhs_sum : Summable fR :=
      Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [fR]; split_ifs <;> positivity)
        (fun _ ↦ by dsimp only [fR]; split_ifs <;> [exact le_rfl; positivity]) hdiv_sum
    have habs_sum : Summable (fun xy : ℤ × ℤ ↦ |f1 xy - f2 xy|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hrhs_sum
    have habs_norm : Summable (fun xy : ℤ × ℤ ↦ ‖f1 xy - f2 xy‖) := by
      simpa only [Real.norm_eq_abs] using habs_sum
    have hnorm_le : |∑' xy : ℤ × ℤ, (f1 xy - f2 xy)| ≤ ∑' xy : ℤ × ℤ, |f1 xy - f2 xy| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm habs_norm
    exact hnorm_le.trans (habs_sum.tsum_le_tsum hterm_le hrhs_sum)
  have hrhs_nz_sum : Summable (fun xy : ℤ × ℤ ↦
      if xy ≠ (0, 0) then
        (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2)) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hdiv_sum
  have hle_pt : ∀ xy : ℤ × ℤ,
      (∑ n ∈ Finset.range (N + 1),
        if parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
          (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
            Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
        else 0) ≤
      if xy ≠ (0, 0) then
        (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
          Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
      else 0 := by
    intro xy
    by_cases h0 : xy = (0, 0)
    · subst h0
      rw [Finset.sum_eq_zero fun n _ ↦ by
        have : parabolicQuad v 0 0 - v 0 ≠ (n : ℤ) := by
          simp only [parabolicQuad, zero_pow two_ne_zero, mul_zero, add_zero, zero_sub]; omega
        simp [this]]
      simp
    · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard1 : ((Finset.range (N + 1)).filter
          (fun n : ℕ ↦ parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ))).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb ↦ by
          simp only [Finset.mem_filter] at ha hb; omega
      calc (((Finset.range (N + 1)).filter _).card : ℝ) * _
          ≤ 1 * _ := by gcongr; exact_mod_cast hcard1
        _ = _ := one_mul _
  calc ∑ n ∈ Finset.range (N + 1), _
      ≤ ∑ n ∈ Finset.range (N + 1),
          ∑' xy : ℤ × ℤ,
            if parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
              (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
                Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
            else 0 := Finset.sum_le_sum hdiff_n
    _ = ∑' xy : ℤ × ℤ,
          ∑ n ∈ Finset.range (N + 1),
            if parabolicQuad v xy.1 xy.2 - v 0 = (n : ℤ) then
              (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
                Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
            else 0 := by
        rw [Summable.tsum_finsetSum]
        intro n _
        exact Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
          (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hdiv_sum
    _ ≤ ∑' xy : ℤ × ℤ,
          if xy ≠ (0, 0) then
            (((Int.gcd xy.1 xy.2).divisors.filter (fun d ↦ U < d)).card : ℝ) *
              Real.exp (-c0 * ((xy.1 : ℝ) ^ 2 + (xy.2 : ℝ) ^ 2))
          else 0 :=
        (Summable.of_nonneg_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> positivity) hle_pt hrhs_nz_sum).tsum_le_tsum hle_pt hrhs_nz_sum
    _ ≤ 32 * X ^ 2 / (U : ℝ) := gauss2D_tail_global_le hX hU

/-- **Unconditional $\ell^1$ Möbius-Truncation Bound for `gaussProdRepCount`**:
$$\sum_{n = 0}^{N} \left|\mathcal{R}^{\mathrm{gauss}}(n) -
    \operatorname{Re}\bigl(\widehat{\mathcal{R}}^{\mathrm{gauss}, U}_n\bigr)\right|
  \le \frac{32 X^2}{U} \cdot \#(B(R_1)) \cdot \#(B(R_2)).$$ -/
theorem gaussProdRepCount_sub_main_L1_le (v₀ : Fin 4 → ℤ) (cCurv R₁ R₂ : ℝ)
    (hc : 0 < cCurv) {X : ℝ} (hX : 0 < X) {U : ℕ} (hU : 1 ≤ U) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      |gaussProdRepCount v₀ cCurv R₁ R₂ X n -
        (fourierCoeffUnit (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) (n : ℤ)).re| ≤
      (32 * X ^ 2 / (U : ℝ)) *
        ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
  have hT_pos : 0 < Real.exp (R₁ + R₂) := Real.exp_pos _
  -- Step 1: exact formula for `(fourierCoeffUnit (gaussProdExpSumMain ...) n).re`
  have hf_eq : ∀ n : ℕ,
      (fourierCoeffUnit (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) (n : ℤ)).re =
        ∑ p ∈ spinProdEnsemble R₁ R₂,
          let v := spinProdMat R₁ R₂ p *ᵥ v₀
          gaussProdWeight v₀ cCurv R₁ R₂ p *
            ∑ d ∈ Finset.Icc 1 U,
              ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                ∑' u : ℤ, ∑' w : ℤ,
                  if (d : ℤ) ^ 2 * parabolicQuad v u w - v 0 = (n : ℤ) then
                    Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((u : ℝ) ^ 2 + (w : ℝ) ^ 2)))
                  else 0 := by
    intro n
    unfold fourierCoeffUnit gaussProdExpSumMain gaussProdExpSumSlice
    have hsum_d : ∀ θ : ℝ,
        (∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ p ∈ spinProdEnsemble R₁ R₂,
            ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) *
                (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) *
              gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
                (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
                (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d θ) *
          Complex.exp (-2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ)) =
        ∑ p ∈ spinProdEnsemble R₁ R₂, ∑ d ∈ Finset.Icc 1 U,
          (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
            ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) *
            (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) *
            gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
              (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
              (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d θ *
            Complex.exp (-2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ))) := by
      intro θ
      rw [Finset.sum_mul]
      have h1 : ∀ d ∈ Finset.Icc 1 U,
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ∑ p ∈ spinProdEnsemble R₁ R₂,
              ((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) *
                  (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) *
                gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
                  (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
                  (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d θ) *
            Complex.exp (-2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ)) =
          ∑ p ∈ spinProdEnsemble R₁ R₂,
            (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
              ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) *
              (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) *
              gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
                (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
                (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d θ *
              Complex.exp (-2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ))) := by
        intro d _
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    simp_rw [hsum_d]
    have hcont_pd : ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ d ∈ Finset.Icc 1 U,
        Continuous (fun θ : ℝ ↦
          (((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
            ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) *
            (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) *
            gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
              (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
              (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d θ *
            Complex.exp (-2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ)))) := by
      intro p _ d hd
      exact continuous_const.mul (((by fun_prop : Continuous (fun θ : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) *
          (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)))).mul
        (gaussQuadSum_continuous _ _ _ hX (Finset.mem_Icc.mp hd).1)).mul (by fun_prop))
    rw [integral_finset_sum_c _ _ 0 1 (fun p hp ↦ continuous_finset_sum_c _ _ (hcont_pd p hp))]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [integral_finset_sum_c _ _ 0 1 (hcont_pd p hp)]
    simp only [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    change (((((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
      fourierCoeffUnit (fun θ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ) *
          (((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℤ) : ℂ)) *
        gaussQuadSum (parabolicA (spinProdMat R₁ R₂ p *ᵥ v₀))
          (parabolicB (spinProdMat R₁ R₂ p *ᵥ v₀))
          (parabolicC (spinProdMat R₁ R₂ p *ᵥ v₀)) X d θ) (n : ℤ)).re) = _
    rw [fourierCoeffUnit_gaussQuadSum_eq _ _ _ _ hX (Finset.mem_Icc.mp hd).1 (n : ℤ)]
    simp only [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [mul_assoc]
    rfl
  -- Step 2: sum per-`p` bound over `spinProdEnsemble R₁ R₂`
  calc ∑ n ∈ Finset.range (N + 1),
        |gaussProdRepCount v₀ cCurv R₁ R₂ X n -
          (fourierCoeffUnit (gaussProdExpSumMain v₀ cCurv R₁ R₂ X U) (n : ℤ)).re|
      ≤ ∑ n ∈ Finset.range (N + 1), ∑ p ∈ spinProdEnsemble R₁ R₂,
          gaussProdWeight v₀ cCurv R₁ R₂ p *
            |(∑' x : ℤ, ∑' y : ℤ,
                if Int.gcd x y = 1 ∧
                    parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) x y -
                      (spinProdMat R₁ R₂ p *ᵥ v₀) 0 = (n : ℤ) then
                  Real.exp (-(Real.pi / X ^ 2) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2)) else 0) -
              (∑ d ∈ Finset.Icc 1 U,
                ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
                  ∑' u : ℤ, ∑' w : ℤ,
                    if (d : ℤ) ^ 2 * parabolicQuad (spinProdMat R₁ R₂ p *ᵥ v₀) u w -
                        (spinProdMat R₁ R₂ p *ᵥ v₀) 0 = (n : ℤ) then
                      Real.exp (-(Real.pi * (d : ℝ) ^ 2 / X ^ 2 * ((u : ℝ) ^ 2 + (w : ℝ) ^ 2)))
                    else 0)| := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [hf_eq n]
        unfold gaussProdRepCount
        rw [← Finset.sum_sub_distrib]
        calc |∑ p ∈ spinProdEnsemble R₁ R₂, _|
            ≤ ∑ p ∈ spinProdEnsemble R₁ R₂, |_| := Finset.abs_sum_le_sum_abs _ _
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hw_nn : 0 ≤ gaussProdWeight v₀ cCurv R₁ R₂ p := sectorRamp_nonneg _ _ _
              rw [← mul_sub, abs_mul, abs_of_nonneg hw_nn]
    _ = ∑ p ∈ spinProdEnsemble R₁ R₂,
          gaussProdWeight v₀ cCurv R₁ R₂ p *
            ∑ n ∈ Finset.range (N + 1), _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _p ∈ spinProdEnsemble R₁ R₂, (32 * X ^ 2 / (U : ℝ)) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hw : gaussProdWeight v₀ cCurv R₁ R₂ p = 0
        · rw [hw, zero_mul]; positivity
        have hw_pos : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p :=
          lt_of_le_of_ne (sectorRamp_nonneg _ _ _) (Ne.symm hw)
        have hv0_pos : 0 < (spinProdMat R₁ R₂ p *ᵥ v₀) 0 := by
          have h1 := sectorRamp_pos_imp hc hT_pos hw_pos
          have h2 : (0 : ℝ) < (1 / 2 : ℝ) * cCurv * Real.exp (R₁ + R₂) := by positivity
          exact_mod_cast (h2.trans h1)
        calc gaussProdWeight v₀ cCurv R₁ R₂ p * _
            ≤ 1 * (32 * X ^ 2 / (U : ℝ)) :=
              mul_le_mul (sectorRamp_le_one _ _ _)
                (gauss2D_per_vec_L1_le _ hv0_pos hX hU N)
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
          _ = 32 * X ^ 2 / (U : ℝ) := one_mul _
    _ = ((spinProdEnsemble R₁ R₂).card : ℝ) * (32 * X ^ 2 / (U : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (32 * X ^ 2 / (U : ℝ)) *
          ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
        unfold spinProdEnsemble
        rw [Finset.card_product, Finset.card_attach, Finset.card_attach, Nat.cast_mul]
        ring

end Papers.arxiv_1205_4416
