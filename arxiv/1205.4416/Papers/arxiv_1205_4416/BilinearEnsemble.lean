/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ParabolicQuadraticForms
public import Papers.arxiv_1205_4416.MajorMinorAssembly
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Bilinear Ensemble, Quadratic Growth Bounds, and Möbius Sieve Decomposition

Builds the Section 3.2 bilinear representation ensemble of Bourgain–Kontorovich
(`arXiv:1205.4416v2`) directly on top of `ParabolicQuadraticForms.lean`:

- **Exact Quadratic Ellipticity Identities**: for every integral Descartes quadruple
  $v = (a, b, c, d)$ (`descartesForm v = 0`),
  $$(A + C) f_v(x, y) = (A x + B y)^2 + (B x + C y)^2 + a^2 (x^2 + y^2)$$
  and
  $$A (A + C)(x^2 + y^2) - A f_v(x, y) = (B x - A y)^2 + a^2 x^2,$$
  yielding unconditional two-sided bounds
  $\frac{a^2}{A + C}(x^2 + y^2) \le f_v(x, y) \le (A + C)(x^2 + y^2)$ whenever $A > 0, A + C > 0$.
- **Bilinear Representation Count & Exponential Sum**: `bilinearRepCount v₀ Ω X n` and
  `bilinearExpSum v₀ Ω X θ`, with unconditional `bilinearRepCount_pos_mem_gasketCurvatures`
  and Fourier inversion `bilinearRepCount_eq_fourierCoeff`.
- **Exact Möbius Sieve Identity**: `coprimeBox_sum_eq_moebius` and `bilinearExpSum_eq_moebius_sum`,
  expressing the coprime-pair quadratic exponential sum as a finite Möbius sum over scaled
  unrestricted boxes `[-X/d, X/d]^2 \ {(0, 0)}`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset ArithmeticFunction

/-! ### 1. Exact Quadratic Ellipticity Identities for `parabolicQuad` -/

/-- Exact sum-of-squares identity for `(A + C) * parabolicQuad v x y` when `descartesForm v = 0`:
$$(A + C) f_v(x, y) = (A x + B y)^2 + (B x + C y)^2 + a^2 (x^2 + y^2).$$ -/
theorem parabolicQuad_lower_identity {v : Fin 4 → ℤ} (hv : descartesForm v = 0) (x y : ℤ) :
    (parabolicA v + parabolicC v) * parabolicQuad v x y =
      (parabolicA v * x + parabolicB v * y) ^ 2 +
        (parabolicB v * x + parabolicC v * y) ^ 2 +
        v 0 ^ 2 * (x ^ 2 + y ^ 2) := by
  have hdisc := parabolicQuad_disc hv
  dsimp only [parabolicQuad]
  linear_combination (x ^ 2 + y ^ 2) * hdisc

/-- Exact complementary sum-of-squares identity for the upper bound when `descartesForm v = 0`:
$$A \cdot \bigl((A + C)(x^2 + y^2) - f_v(x, y)\bigr) = (B x - A y)^2 + a^2 x^2.$$ -/
theorem parabolicQuad_upper_identity {v : Fin 4 → ℤ} (hv : descartesForm v = 0) (x y : ℤ) :
    parabolicA v * ((parabolicA v + parabolicC v) * (x ^ 2 + y ^ 2) - parabolicQuad v x y) =
      (parabolicB v * x - parabolicA v * y) ^ 2 + v 0 ^ 2 * x ^ 2 := by
  have hdisc := parabolicQuad_disc hv
  dsimp only [parabolicQuad]
  linear_combination x ^ 2 * hdisc

/-- Unconditional two-sided real ellipticity bounds for `parabolicQuad v x y` whenever
`0 < parabolicA v` and `0 < parabolicA v + parabolicC v`:
$$\frac{a^2}{A + C} (x^2 + y^2) \le f_v(x, y) \le (A + C)(x^2 + y^2).$$ -/
theorem parabolicQuad_elliptic_bounds {v : Fin 4 → ℤ} (hv : descartesForm v = 0)
    (hA : 0 < parabolicA v) (hAC : 0 < parabolicA v + parabolicC v) (x y : ℤ) :
    ((v 0 : ℝ) ^ 2 / ((parabolicA v + parabolicC v : ℤ) : ℝ)) *
        ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤ (parabolicQuad v x y : ℝ) ∧
      (parabolicQuad v x y : ℝ) ≤
        ((parabolicA v + parabolicC v : ℤ) : ℝ) * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) := by
  have hAC_pos : (0 : ℝ) < ((parabolicA v + parabolicC v : ℤ) : ℝ) := by exact_mod_cast hAC
  have hA_pos : (0 : ℝ) < (parabolicA v : ℝ) := by exact_mod_cast hA
  constructor
  · have hid := parabolicQuad_lower_identity hv x y
    have hge : v 0 ^ 2 * (x ^ 2 + y ^ 2) ≤
        (parabolicA v + parabolicC v) * parabolicQuad v x y := by
      have h1 : 0 ≤ (parabolicA v * x + parabolicB v * y) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (parabolicB v * x + parabolicC v * y) ^ 2 := sq_nonneg _
      linarith
    have hgeR : (v 0 : ℝ) ^ 2 * ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ≤
        ((parabolicA v + parabolicC v : ℤ) : ℝ) * (parabolicQuad v x y : ℝ) := by
      exact_mod_cast hge
    rw [div_mul_eq_mul_div, div_le_iff₀ hAC_pos]
    linarith
  · have hid := parabolicQuad_upper_identity hv x y
    have hnn : 0 ≤ parabolicA v *
        ((parabolicA v + parabolicC v) * (x ^ 2 + y ^ 2) - parabolicQuad v x y) := by
      rw [hid]; positivity
    have hsub : 0 ≤ (parabolicA v + parabolicC v) * (x ^ 2 + y ^ 2) - parabolicQuad v x y :=
      nonneg_of_mul_nonneg_right hnn hA
    have hle : parabolicQuad v x y ≤ (parabolicA v + parabolicC v) * (x ^ 2 + y ^ 2) := by
      linarith
    exact_mod_cast hle

/-! ### 2. Coprime Box, Bilinear Ensemble, and Fourier Inversion -/

/-- Nonzero integer box `[-X, X]^2 \ {(0, 0)}` of radius `X : ℕ`. -/
@[expose] def nonzeroBox (X : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(X : ℤ)) (X : ℤ) ×ˢ Finset.Icc (-(X : ℤ)) (X : ℤ)).erase (0, 0)

/-- Coprime integer pairs `(x, y) ∈ [-X, X]^2` with `gcd(x, y) = 1`. -/
@[expose] def coprimeBox (X : ℕ) : Finset (ℤ × ℤ) :=
  (nonzeroBox X).filter (fun xy ↦ Nat.Coprime xy.1.natAbs xy.2.natAbs)

/-- The Section 3.2 bilinear representation count of `n` from orbit finset `Ω` and box radius `X`:
$$R_{v_0, \Omega, X}(n) = \sum_{g \in \Omega} \#\{(x, y) \in \mathrm{coprimeBox}(X) :
  f_{g \cdot v_0}(x, y) - (g \cdot v_0)_0 = n\}.$$ -/
@[expose] def bilinearRepCount (v₀ : Fin 4 → ℤ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ))
    (X : ℕ) (n : ℤ) : ℕ :=
  ∑ g ∈ Ω, ((coprimeBox X).filter
    (fun xy ↦ parabolicQuad (g *ᵥ v₀) xy.1 xy.2 - (g *ᵥ v₀) 0 = n)).card

/-- The Section 3.2 bilinear exponential sum
$$\widehat{R}_{v_0, \Omega, X}(\theta) = \sum_{g \in \Omega}
  \sum_{(x, y) \in \mathrm{coprimeBox}(X)}
  e\bigl(\theta (f_{g \cdot v_0}(x, y) - (g \cdot v_0)_0)\bigr).$$ -/
@[expose] noncomputable def bilinearExpSum (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X : ℕ) (θ : ℝ) : ℂ :=
  ∑ p ∈ Ω ×ˢ coprimeBox X,
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
      ((parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0 : ℤ) : ℂ))

/-- **Unconditional Gasket Representation from Bilinear Count**:
if `Ω ⊆ apollonianMonoid`, `descartesForm v₀ = 0`, and `0 < bilinearRepCount v₀ Ω X n`,
then `n ∈ gasketCurvatures v₀`. -/
theorem bilinearRepCount_pos_mem_gasketCurvatures {v₀ : Fin 4 → ℤ}
    (hv₀ : descartesForm v₀ = 0)
    {Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)} (hΩ : ∀ g ∈ Ω, g ∈ apollonianMonoid)
    {X : ℕ} {n : ℤ} (hpos : 0 < bilinearRepCount v₀ Ω X n) :
    n ∈ gasketCurvatures v₀ := by
  dsimp only [bilinearRepCount] at hpos
  obtain ⟨g, hgΩ, hg_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hg_pos)
  rw [Finset.mem_filter] at hxy
  have hcop_nat : Nat.Coprime x.natAbs y.natAbs := (Finset.mem_filter.mp hxy.1).2
  have hcop : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hcop_nat
  rw [← hxy.2]
  exact orbit_parabolicQuad_mem_gasketCurvatures hv₀ (hΩ g hgΩ) x y hcop

/-- **Exact Fourier Inversion for the Bilinear Representation Count**:
`(bilinearRepCount v₀ Ω X n : ℂ) = fourierCoeffUnit (bilinearExpSum v₀ Ω X) n`. -/
theorem bilinearRepCount_eq_fourierCoeff (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X : ℕ) (n : ℤ) :
    (bilinearRepCount v₀ Ω X n : ℂ) = fourierCoeffUnit (bilinearExpSum v₀ Ω X) n := by
  have hcard : bilinearRepCount v₀ Ω X n =
      ((Ω ×ˢ coprimeBox X).filter
        (fun p ↦ parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0 = n)).card := by
    dsimp only [bilinearRepCount]
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hcard]
  have hfc := fourierCoeffUnit_expSum_eq_card (Ω ×ˢ coprimeBox X)
    (fun p ↦ parabolicQuad (p.1 *ᵥ v₀) p.2.1 p.2.2 - (p.1 *ᵥ v₀) 0) n
  exact hfc.symm

/-! ### 3. Exact Möbius Sieve Identity on `coprimeBox X` -/

/-- **Exact Möbius Sieve Identity on `coprimeBox X`**:
for any `X : ℕ` and any function `F : ℤ × ℤ → ℂ`,
$$\sum_{(x, y) \in \mathrm{coprimeBox}(X)} F(x, y) =
  \sum_{d = 1}^{X} \mu(d) \sum_{(x', y') \in \mathrm{nonzeroBox}(X / d)} F(d x', d y').$$ -/
theorem coprimeBox_sum_eq_moebius (X : ℕ) (F : ℤ × ℤ → ℂ) :
    ∑ xy ∈ coprimeBox X, F xy =
      ∑ d ∈ Finset.Icc 1 X, ((moebius d : ℤ) : ℂ) *
        ∑ uv ∈ nonzeroBox (X / d), F ((d : ℤ) * uv.1, (d : ℤ) * uv.2) := by
  -- Express coprime indicator via ∑_{d ∣ gcd(|x|, |y|)} μ(d)
  have hmoeb : ∀ xy ∈ nonzeroBox X,
      (if Nat.Coprime xy.1.natAbs xy.2.natAbs then (1 : ℂ) else 0) =
        ∑ d ∈ (Nat.gcd xy.1.natAbs xy.2.natAbs).divisors, ((moebius d : ℤ) : ℂ) := by
    intro ⟨x, y⟩ hxy
    have hne : (x, y) ≠ (0, 0) := Finset.ne_of_mem_erase hxy
    have hgcd_pos : 0 < Nat.gcd x.natAbs y.natAbs := by
      by_contra h0
      have hg0 : Nat.gcd x.natAbs y.natAbs = 0 := by omega
      have hx0 : x.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
      have hy0 : y.natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hg0
      exact hne (Prod.ext (Int.natAbs_eq_zero.mp hx0) (Int.natAbs_eq_zero.mp hy0))
    have hsum : ∑ d ∈ (Nat.gcd x.natAbs y.natAbs).divisors, moebius d =
        if Nat.gcd x.natAbs y.natAbs = 1 then 1 else 0 := by
      have hmz : (moebius * (zeta : ArithmeticFunction ℤ)) (Nat.gcd x.natAbs y.natAbs) =
          (1 : ArithmeticFunction ℤ) (Nat.gcd x.natAbs y.natAbs) := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz
      have hconv : ∑ x_1 ∈ (Nat.gcd x.natAbs y.natAbs).divisorsAntidiagonal,
          moebius x_1.1 * (zeta : ArithmeticFunction ℤ) x_1.2 =
          ∑ d ∈ (Nat.gcd x.natAbs y.natAbs).divisors, moebius d := by
        have h1 : ∀ p ∈ (Nat.gcd x.natAbs y.natAbs).divisorsAntidiagonal,
            moebius p.1 * (zeta : ArithmeticFunction ℤ) p.2 = moebius p.1 := by
          intro p hp
          have hp2 : p.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hp).2 ∘ fun h0 ↦ by
            have := (Nat.mem_divisorsAntidiagonal.mp hp).1
            rw [h0, mul_zero] at this
            exact this.symm
          simp [ArithmeticFunction.zeta_apply, hp2]
        rw [Finset.sum_congr rfl h1, Nat.sum_divisorsAntidiagonal (f := fun a _ ↦ moebius a)]
      rw [hconv] at hmz
      exact hmz
    have hcast : (∑ d ∈ (Nat.gcd x.natAbs y.natAbs).divisors, ((moebius d : ℤ) : ℂ)) =
        (((∑ d ∈ (Nat.gcd x.natAbs y.natAbs).divisors, moebius d : ℤ) : ℂ)) := by
      push_cast; rfl
    rw [hcast, hsum]
    by_cases h1 : Nat.gcd x.natAbs y.natAbs = 1
    · simp [h1]
    · simp [h1]
  have hstep1 : ∑ xy ∈ coprimeBox X, F xy =
      ∑ xy ∈ nonzeroBox X,
        (∑ d ∈ (Nat.gcd xy.1.natAbs xy.2.natAbs).divisors,
          ((moebius d : ℤ) : ℂ)) * F xy := by
    rw [coprimeBox, Finset.sum_filter]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    rw [← hmoeb xy hxy]
    split_ifs <;> simp
  rw [hstep1]
  have hstep2 :
      ∑ xy ∈ nonzeroBox X,
        (∑ d ∈ (Nat.gcd xy.1.natAbs xy.2.natAbs).divisors, ((moebius d : ℤ) : ℂ)) * F xy =
      ∑ xy ∈ nonzeroBox X,
        ∑ d ∈ Finset.Icc 1 X,
          if d ∣ Nat.gcd xy.1.natAbs xy.2.natAbs then
            ((moebius d : ℤ) : ℂ) * F xy else 0 := by
    refine Finset.sum_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_filter]
    have hsub_eq : (Nat.gcd x.natAbs y.natAbs).divisors =
        (Finset.Icc 1 X).filter (fun d ↦ d ∣ Nat.gcd x.natAbs y.natAbs) := by
      have hne : (x, y) ≠ (0, 0) := Finset.ne_of_mem_erase hxy
      have hbox := Finset.mem_product.mp (Finset.mem_of_mem_erase hxy)
      have hxX : x.natAbs ≤ X := by
        have h1 := Finset.mem_Icc.mp hbox.1
        omega
      have hyX : y.natAbs ≤ X := by
        have h1 := Finset.mem_Icc.mp hbox.2
        omega
      have hgcd_pos : 0 < Nat.gcd x.natAbs y.natAbs := by
        by_contra h0
        have hg0 : Nat.gcd x.natAbs y.natAbs = 0 := by omega
        exact hne (Prod.ext (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hg0))
          (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right hg0)))
      have hgcd_le : Nat.gcd x.natAbs y.natAbs ≤ X := by
        by_cases hx0 : x.natAbs = 0
        · rw [hx0, Nat.gcd_zero_left]; exact hyX
        · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hx0)).trans hxX
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hgcd_pos
        have hd_le : d ≤ X := (Nat.le_of_dvd hgcd_pos hdvd).trans hgcd_le
        exact ⟨⟨hd_pos, hd_le⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩
        exact ⟨hdvd, hgcd_pos.ne'⟩
    rw [hsub_eq]
  rw [hstep2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  symm
  refine Finset.sum_bij (fun (uv : ℤ × ℤ) _ ↦ ((d : ℤ) * uv.1, (d : ℤ) * uv.2))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨u, v⟩ huv
    have hne : (u, v) ≠ (0, 0) := Finset.ne_of_mem_erase huv
    have hbox := Finset.mem_product.mp (Finset.mem_of_mem_erase huv)
    have hu_le : u.natAbs ≤ X / d := by have := Finset.mem_Icc.mp hbox.1; omega
    have hv_le : v.natAbs ≤ X / d := by have := Finset.mem_Icc.mp hbox.2; omega
    have hdu : d * u.natAbs ≤ X := (Nat.mul_le_mul_left d hu_le).trans (Nat.mul_div_le X d)
    have hdv : d * v.natAbs ≤ X := (Nat.mul_le_mul_left d hv_le).trans (Nat.mul_div_le X d)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · intro h0
      simp only [Prod.mk.injEq] at h0
      have hdZ : (d : ℤ) ≠ 0 := by omega
      exact hne (Prod.ext ((mul_eq_zero.mp h0.1).resolve_left hdZ)
        ((mul_eq_zero.mp h0.2).resolve_left hdZ))
    · have h1 : ((d : ℤ) * u).natAbs ≤ X := by simpa [Int.natAbs_mul] using hdu
      rw [Finset.mem_Icc]; dsimp only; omega
    · have h2 : ((d : ℤ) * v).natAbs ≤ X := by simpa [Int.natAbs_mul] using hdv
      rw [Finset.mem_Icc]; dsimp only; omega
    · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.dvd_gcd (dvd_mul_right d _) (dvd_mul_right d _)
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    have hdZ : (d : ℤ) ≠ 0 := by omega
    exact Prod.ext (mul_left_cancel₀ hdZ heq.1) (mul_left_cancel₀ hdZ heq.2)
  · intro ⟨x, y⟩ hxy
    rw [Finset.mem_filter] at hxy
    have hne : (x, y) ≠ (0, 0) := Finset.ne_of_mem_erase hxy.1
    have hbox := Finset.mem_product.mp (Finset.mem_of_mem_erase hxy.1)
    have hdx_nat : d ∣ x.natAbs := dvd_trans hxy.2 (Nat.gcd_dvd_left _ _)
    have hdy_nat : d ∣ y.natAbs := dvd_trans hxy.2 (Nat.gcd_dvd_right _ _)
    have hdx : (d : ℤ) ∣ x := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdx_nat)
    have hdy : (d : ℤ) ∣ y := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdy_nat)
    refine ⟨(x / (d : ℤ), y / (d : ℤ)), ?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · intro h0
        simp only [Prod.mk.injEq] at h0
        have hx0 : x = 0 := by rw [← Int.mul_ediv_cancel' hdx, h0.1, mul_zero]
        have hy0 : y = 0 := by rw [← Int.mul_ediv_cancel' hdy, h0.2, mul_zero]
        exact hne (Prod.ext hx0 hy0)
      · have hxI := Finset.mem_Icc.mp hbox.1
        have hx_le : x.natAbs ≤ X := by omega
        have hdiv_le : (x / (d : ℤ)).natAbs ≤ X / d := by
          have heq : x.natAbs = d * (x / (d : ℤ)).natAbs := by
            have := congr_arg Int.natAbs (Int.mul_ediv_cancel' hdx)
            simpa [Int.natAbs_mul] using this.symm
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← heq]; exact hx_le)
        rw [Finset.mem_Icc]; omega
      · have hyI := Finset.mem_Icc.mp hbox.2
        have hy_le : y.natAbs ≤ X := by omega
        have hdiv_le : (y / (d : ℤ)).natAbs ≤ X / d := by
          have heq : y.natAbs = d * (y / (d : ℤ)).natAbs := by
            have := congr_arg Int.natAbs (Int.mul_ediv_cancel' hdy)
            simpa [Int.natAbs_mul] using this.symm
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, ← heq]; exact hy_le)
        rw [Finset.mem_Icc]; omega
    · exact Prod.ext (Int.mul_ediv_cancel' hdx) (Int.mul_ediv_cancel' hdy)

/-- **Exact Möbius Sieve Decomposition of the Section 3.2 Bilinear Exponential Sum**:
$$\widehat{R}_{v_0, \Omega, X}(\theta) = \sum_{d = 1}^{X} \mu(d) \sum_{g \in \Omega}
  \sum_{(u, v) \in \mathrm{nonzeroBox}(X / d)}
  e\bigl(\theta (d^2 f_{g \cdot v_0}(u, v) - (g \cdot v_0)_0)\bigr).$$ -/
theorem bilinearExpSum_eq_moebius_sum (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X : ℕ) (θ : ℝ) :
    bilinearExpSum v₀ Ω X θ =
      ∑ d ∈ Finset.Icc 1 X, ((moebius d : ℤ) : ℂ) *
        ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
              (g *ᵥ v₀) 0 : ℤ) : ℂ)) := by
  dsimp only [bilinearExpSum]
  rw [Finset.sum_product]
  dsimp only
  have hinner : ∀ g ∈ Ω,
      ∑ xy ∈ coprimeBox X,
        Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
          ((parabolicQuad (g *ᵥ v₀) xy.1 xy.2 - (g *ᵥ v₀) 0 : ℤ) : ℂ)) =
      ∑ d ∈ Finset.Icc 1 X, ((moebius d : ℤ) : ℂ) *
        ∑ uv ∈ nonzeroBox (X / d),
          Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
            (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
              (g *ᵥ v₀) 0 : ℤ) : ℂ)) := by
    intro g _
    rw [coprimeBox_sum_eq_moebius]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    have hscale : parabolicQuad (g *ᵥ v₀) ((d : ℤ) * uv.1) ((d : ℤ) * uv.2) =
        (d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 := by
      dsimp only [parabolicQuad]; ring
    rw [hscale]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.mul_sum]

end Papers.arxiv_1205_4416
