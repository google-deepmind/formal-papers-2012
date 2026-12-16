/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.DirichletFareyCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Bilinear Minor-Arc Decomposition & Section 9 Dispersion Instantiation

Connects the concrete Section 3.2 Apollonian bilinear exponential sum `bilinearExpSum`
(`BilinearEnsemble.lean`) and the Dirichlet–Farey cover (`DirichletFareyCover.lean`) directly to
the Section 9 incomplete-sum dispersion theorem (`thm_9_1_incomplete_dyadic_integral_bound` in
`DispersionAssembly.lean`):
- `bilinearExpSumSlice`, `bilinearExpSumMain`, `bilinearExpSumTail`: Möbius-truncated decomposition
  `bilinearExpSum v₀ Ω X θ = bilinearExpSumMain v₀ Ω X U θ + bilinearExpSumTail v₀ Ω X U θ`,
- `norm_bilinearExpSumTail_le`: unconditional pointwise Möbius tail bound
  `‖bilinearExpSumTail v₀ Ω X U θ‖ ≤ 9 * |Ω| * X^2 / U` for `1 ≤ U ≤ X`,
- `bilinearExpSumSlice_rational_eq`: exact rational-point factorization of the `d`-th Möbius slice
  at `θ = r / (q₀ * u₀) + β` (for `Nat.Coprime q₀ u₀` and `u₀ ∣ d^2`) into the exact
  `addCharMod (q₀ * u₀) (-r * a_g) * ∑ uv, W(uv) * addCharMod q₀ (r * u₀ * Q_g(uv))` shape of
  Section 9, and
- `bilinearExpSumSlice_high_regime_dispersion`: unconditional Section 9 dyadic dispersion bound
  for the concrete Apollonian bilinear ensemble `Ω`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory ArithmeticFunction

/-! ### 1. Möbius Slice, Main Part, Tail Part, and Tail Bound -/

/-- The `d`-th Möbius slice of the Section 3.2 bilinear exponential sum:
$$\sum_{g \in \Omega} \sum_{(u, v) \in \mathrm{nonzeroBox}(X / d)}
  e\bigl(\theta (d^2 f_{g \cdot v_0}(u, v) - (g \cdot v_0)_0)\bigr).$$ -/
@[expose] noncomputable def bilinearExpSumSlice (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X d : ℕ) (θ : ℝ) : ℂ :=
  ∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
      (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 - (g *ᵥ v₀) 0 : ℤ) : ℂ))

/-- Main Möbius part (`1 ≤ d ≤ U`) of `bilinearExpSum v₀ Ω X θ`. -/
@[expose] noncomputable def bilinearExpSumMain (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (θ : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 U, ((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ

/-- Tail Möbius part (`U < d ≤ X`) of `bilinearExpSum v₀ Ω X θ`. -/
@[expose] noncomputable def bilinearExpSumTail (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X U : ℕ) (θ : ℝ) : ℂ :=
  ∑ d ∈ Finset.Ioc U X, ((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ

/-- Exact Möbius truncation split `bilinearExpSum = bilinearExpSumMain + bilinearExpSumTail`
for `U ≤ X`. -/
theorem bilinearExpSum_eq_main_add_tail (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) {X U : ℕ} (hUX : U ≤ X) (θ : ℝ) :
    bilinearExpSum v₀ Ω X θ =
      bilinearExpSumMain v₀ Ω X U θ + bilinearExpSumTail v₀ Ω X U θ := by
  rw [bilinearExpSum_eq_moebius_sum]
  dsimp only [bilinearExpSumMain, bilinearExpSumTail, bilinearExpSumSlice]
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 U ∪ Finset.Ioc U X := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 U) (Finset.Ioc U X) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]

private lemma nonzeroBox_card_le (k : ℕ) : (nonzeroBox k).card ≤ (2 * k + 1) ^ 2 := by
  have hsub : nonzeroBox k ⊆
      Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
    Finset.erase_subset _ _
  have hcard : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
    rw [Int.card_Icc]; omega
  calc (nonzeroBox k).card
      ≤ (Finset.Icc (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Icc (-(k : ℤ)) (k : ℤ)).card :=
        Finset.card_le_card hsub
    _ = (Finset.Icc (-(k : ℤ)) (k : ℤ)).card * (Finset.Icc (-(k : ℤ)) (k : ℤ)).card :=
        Finset.card_product _ _
    _ = (2 * k + 1) ^ 2 := by rw [hcard, sq]

private lemma sum_inv_sq_Ioc_le {U X : ℕ} (hU : 1 ≤ U) (hUX : U ≤ X) :
    ∑ d ∈ Finset.Ioc U X, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (U : ℝ) := by
  have htele : ∑ d ∈ Finset.Ioc U X, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) =
      1 / (U : ℝ) - 1 / (X : ℝ) := by
    induction X, hUX using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Finset.Ioc U (k + 1) = insert (k + 1) (Finset.Ioc U k) := by
        ext d; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Ioc U k := by simp
      rw [hIoc, Finset.sum_insert hnot, ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hterm : ∀ d ∈ Finset.Ioc U X,
      (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) := by
    intro d hd
    have hd_mem := Finset.mem_Ioc.mp hd
    have hd2 : 2 ≤ d := by omega
    have hd1 : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hsub_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hd1
    have hdiff : 1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ) = 1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
      field_simp [hd_pos.ne', hd1_pos.ne']
      rw [hsub_cast]; ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (mul_pos hd1_pos hd_pos) ?_
    rw [hsub_cast, sq]
    nlinarith
  calc ∑ d ∈ Finset.Ioc U X, (1 : ℝ) / (d : ℝ) ^ 2
      ≤ ∑ d ∈ Finset.Ioc U X, (1 / ((d - 1 : ℕ) : ℝ) - 1 / (d : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 1 / (U : ℝ) - 1 / (X : ℝ) := htele
    _ ≤ 1 / (U : ℝ) := by linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) X)]

/-- **Unconditional Pointwise Möbius Tail Bound**:
for `1 ≤ U ≤ X` and every `θ : ℝ`,
`‖bilinearExpSumTail v₀ Ω X U θ‖ ≤ 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ)`. -/
theorem norm_bilinearExpSumTail_le (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) {X U : ℕ} (hU : 1 ≤ U) (hUX : U ≤ X) (θ : ℝ) :
    ‖bilinearExpSumTail v₀ Ω X U θ‖ ≤ 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) := by
  dsimp only [bilinearExpSumTail]
  have hslice_le : ∀ d ∈ Finset.Ioc U X,
      ‖((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ‖ ≤
        9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
    intro d hd
    have hd_mem := Finset.mem_Ioc.mp hd
    have hd_pos : 1 ≤ d := by omega
    have hmoeb_le : ‖((moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      have h1 : |moebius d| ≤ 1 := by
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
          simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
          simp
      exact_mod_cast h1
    have hinner : ‖bilinearExpSumSlice v₀ Ω X d θ‖ ≤
        (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := by
      dsimp only [bilinearExpSumSlice]
      calc ‖∑ g ∈ Ω, ∑ uv ∈ nonzeroBox (X / d),
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
                  (g *ᵥ v₀) 0 : ℤ) : ℂ))‖
          ≤ ∑ g ∈ Ω, ‖∑ uv ∈ nonzeroBox (X / d),
              Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
                  (g *ᵥ v₀) 0 : ℤ) : ℂ))‖ := norm_sum_le _ _
        _ ≤ ∑ _g ∈ Ω, ((nonzeroBox (X / d)).card : ℝ) := by
            refine Finset.sum_le_sum fun g _ ↦ ?_
            calc ‖∑ uv ∈ nonzeroBox (X / d),
                    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                      (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
                        (g *ᵥ v₀) 0 : ℤ) : ℂ))‖
                ≤ ∑ uv ∈ nonzeroBox (X / d),
                    ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                      (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
                        (g *ᵥ v₀) 0 : ℤ) : ℂ))‖ := norm_sum_le _ _
              _ = ((nonzeroBox (X / d)).card : ℝ) := by
                  have h1 : ∀ uv ∈ nonzeroBox (X / d),
                      ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) *
                        (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
                          (g *ᵥ v₀) 0 : ℤ) : ℂ))‖ = 1 := fun uv _ ↦ by
                    have heq : 2 * ↑Real.pi * Complex.I * (θ : ℂ) *
                        (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
                          (g *ᵥ v₀) 0 : ℤ) : ℂ) =
                        ((2 * Real.pi * θ *
                          (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 -
                            (g *ᵥ v₀) 0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
                      push_cast; ring
                    rw [heq, Complex.norm_exp_ofReal_mul_I]
                  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hdiv_ge1 : 1 ≤ X / d := Nat.div_pos hd_mem.2 hd_pos
    have hbox_le : ((nonzeroBox (X / d)).card : ℝ) ≤ 9 * (X : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
      have h1 : (nonzeroBox (X / d)).card ≤ (3 * (X / d)) ^ 2 := by
        calc (nonzeroBox (X / d)).card
            ≤ (2 * (X / d) + 1) ^ 2 := nonzeroBox_card_le (X / d)
          _ ≤ (3 * (X / d)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h1R : ((nonzeroBox (X / d)).card : ℝ) ≤ (3 * ((X / d : ℕ) : ℝ)) ^ 2 := by
        exact_mod_cast h1
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hdiv_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_posR]
        exact_mod_cast Nat.div_mul_le_self X d
      have hsq_le : ((X / d : ℕ) : ℝ) ^ 2 ≤ ((X : ℝ) / (d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 2
      calc ((nonzeroBox (X / d)).card : ℝ)
          ≤ (3 * ((X / d : ℕ) : ℝ)) ^ 2 := h1R
        _ = 9 * ((X / d : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ 9 * ((X : ℝ) / (d : ℝ)) ^ 2 := by gcongr
        _ = 9 * (X : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
    calc ‖((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ‖
        = ‖((moebius d : ℤ) : ℂ)‖ * ‖bilinearExpSumSlice v₀ Ω X d θ‖ := norm_mul _ _
      _ ≤ 1 * ((Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ)) :=
          mul_le_mul hmoeb_le hinner (norm_nonneg _) zero_le_one
      _ = (Ω.card : ℝ) * ((nonzeroBox (X / d)).card : ℝ) := one_mul _
      _ ≤ (Ω.card : ℝ) * (9 * (X : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbox_le (Nat.cast_nonneg _)
      _ = 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by ring
  calc ‖∑ d ∈ Finset.Ioc U X, ((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ‖
      ≤ ∑ d ∈ Finset.Ioc U X, ‖((moebius d : ℤ) : ℂ) * bilinearExpSumSlice v₀ Ω X d θ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Ioc U X, 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) :=
        Finset.sum_le_sum hslice_le
    _ = 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 * ∑ d ∈ Finset.Ioc U X, (1 : ℝ) / (d : ℝ) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 * (1 / (U : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le hU hUX) (by positivity)
    _ = 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) := by ring

/-- Cauchy–Schwarz split of `‖bilinearExpSum‖^2` into `2 * ‖bilinearExpSumMain‖^2` plus the
explicit Möbius tail bound. -/
theorem norm_bilinearExpSum_sq_le_main_tail (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) {X U : ℕ} (hU : 1 ≤ U) (hUX : U ≤ X) (θ : ℝ) :
    ‖bilinearExpSum v₀ Ω X θ‖ ^ 2 ≤
      2 * ‖bilinearExpSumMain v₀ Ω X U θ‖ ^ 2 +
      2 * (9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ)) ^ 2 := by
  rw [bilinearExpSum_eq_main_add_tail v₀ Ω hUX θ]
  have htri := norm_add_le (bilinearExpSumMain v₀ Ω X U θ) (bilinearExpSumTail v₀ Ω X U θ)
  have htail := norm_bilinearExpSumTail_le v₀ Ω hU hUX θ
  have h1 : ‖bilinearExpSumMain v₀ Ω X U θ + bilinearExpSumTail v₀ Ω X U θ‖ ≤
      ‖bilinearExpSumMain v₀ Ω X U θ‖ + 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ) := by linarith
  have hsq : ‖bilinearExpSumMain v₀ Ω X U θ + bilinearExpSumTail v₀ Ω X U θ‖ ^ 2 ≤
      (‖bilinearExpSumMain v₀ Ω X U θ‖ + 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2ab : (‖bilinearExpSumMain v₀ Ω X U θ‖ + 9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ)) ^ 2 ≤
      2 * ‖bilinearExpSumMain v₀ Ω X U θ‖ ^ 2 +
      2 * (9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (‖bilinearExpSumMain v₀ Ω X U θ‖ -
      9 * (Ω.card : ℝ) * (X : ℝ) ^ 2 / (U : ℝ))]
  exact hsq.trans h2ab

/-! ### 2. Rational-Point Factorization & Section 9 Concrete Dispersion Bound -/

private lemma addCharMod_of_modEq {q : ℕ} (hq : 0 < q) {a b : ℤ} (h : a ≡ b [ZMOD q]) :
    addCharMod q a = addCharMod q b := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h.symm
  have ha : a = b + (q : ℤ) * k := by linarith
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  dsimp only [addCharMod]
  rw [ha]
  have harg : 2 * ↑Real.pi * Complex.I * ((b + (q : ℤ) * k : ℤ) : ℂ) / (q : ℂ) =
      2 * ↑Real.pi * Complex.I * (b : ℂ) / (q : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; field_simp [hqC]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Exact rational-point factorization of `bilinearExpSumSlice` at `θ = r / (q₀ * u₀) + β`
whenever `Nat.Coprime q₀ u₀` and `u₀ ∣ d ^ 2`: choosing `v₀` with `u₀ * v₀ ≡ 1 [MOD q₀]` and
`c := v₀ * (d ^ 2 / u₀)`, rewrites the slice in the exact Section 9 dispersion shape. -/
theorem bilinearExpSumSlice_rational_eq (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X d : ℕ)
    {q₀ u₀ v_inv : ℕ} (hq₀ : 1 ≤ q₀) (hu₀ : 1 ≤ u₀)
    (hu₀_dvd : u₀ ∣ d ^ 2) (hinv : u₀ * v_inv ≡ 1 [MOD q₀]) (r : ℕ) (β : ℝ) :
    let c : ℤ := ((v_inv * (d ^ 2 / u₀) : ℕ) : ℤ)
    bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / ((q₀ * u₀ : ℕ) : ℝ) + β) =
      ∑ g ∈ Ω,
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ)) *
        addCharMod (q₀ * u₀) (-(r : ℤ) * (g *ᵥ v₀) 0) *
        ∑ uv ∈ nonzeroBox (X / d),
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
            (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
          addCharMod q₀ ((r : ℤ) * (u₀ : ℤ) *
            ((c * parabolicA (g *ᵥ v₀)) * uv.1 ^ 2 +
             2 * (c * parabolicB (g *ᵥ v₀)) * uv.1 * uv.2 +
             (c * parabolicC (g *ᵥ v₀)) * uv.2 ^ 2)) := by
  intro c
  have hq₀_ne : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu₀_ne : (u₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [bilinearExpSumSlice]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  have hquad_scale :
      (c * parabolicA (g *ᵥ v₀)) * uv.1 ^ 2 +
      2 * (c * parabolicB (g *ᵥ v₀)) * uv.1 * uv.2 +
      (c * parabolicC (g *ᵥ v₀)) * uv.2 ^ 2 =
      c * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 := by
    dsimp only [parabolicQuad]; ring
  rw [hquad_scale]
  -- Congruence: r * u₀ * (c * Q) ≡ r * (d^2 / u₀) * Q [ZMOD q₀]
  have hcong : ((r : ℤ) * (u₀ : ℤ) * (c * parabolicQuad (g *ᵥ v₀) uv.1 uv.2)) ≡
      ((r : ℤ) * ((d ^ 2 / u₀ : ℕ) : ℤ) * parabolicQuad (g *ᵥ v₀) uv.1 uv.2) [ZMOD q₀] := by
    have hinvZ : ((u₀ : ℤ) * (v_inv : ℤ)) ≡ 1 [ZMOD q₀] := by
      exact_mod_cast hinv
    have hmul := (hinvZ.mul_left (r : ℤ)).mul_right
      (((d ^ 2 / u₀ : ℕ) : ℤ) * parabolicQuad (g *ᵥ v₀) uv.1 uv.2)
    have hlhs : (r : ℤ) * ((u₀ : ℤ) * (v_inv : ℤ)) *
        (((d ^ 2 / u₀ : ℕ) : ℤ) * parabolicQuad (g *ᵥ v₀) uv.1 uv.2) =
        (r : ℤ) * (u₀ : ℤ) * (c * parabolicQuad (g *ᵥ v₀) uv.1 uv.2) := by
      dsimp only [c]; push_cast; ring
    have hrhs : (r : ℤ) * 1 * (((d ^ 2 / u₀ : ℕ) : ℤ) * parabolicQuad (g *ᵥ v₀) uv.1 uv.2) =
        (r : ℤ) * ((d ^ 2 / u₀ : ℕ) : ℤ) * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 := by ring
    rwa [hlhs, hrhs] at hmul
  rw [addCharMod_of_modEq (by omega : 0 < q₀) hcong]
  -- Combine all four exponentials
  dsimp only [addCharMod]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hd2_eq : ((d : ℂ) ^ 2) = (u₀ : ℂ) * ((d ^ 2 / u₀ : ℕ) : ℂ) := by
    have : d ^ 2 = u₀ * (d ^ 2 / u₀) := (Nat.mul_div_cancel' hu₀_dvd).symm
    exact_mod_cast this
  have hcast_div : ((((d : ℤ) ^ 2 / (u₀ : ℤ) : ℤ) : ℂ)) = ((d ^ 2 / u₀ : ℕ) : ℂ) := by
    rw [← Int.natCast_pow, ← Int.natCast_ediv, Int.cast_natCast]
  push_cast
  rw [hd2_eq, hcast_div]
  field_simp [hq₀_ne, hu₀_ne]
  ring

/-- **Unconditional Section 9 Concrete Dispersion Bound for the Apollonian Bilinear Ensemble**:
for a fixed Möbius index `d ≥ 1`, any orbit finset `Ω`, any set of coprime factorizations
`Q_pairs` with `u₀ ∣ d ^ 2`, and any uniform Fourier-completion bound `Λ_max`, bounds
$$\sum_{(q_0, u_0) \in Q_{\mathrm{pairs}}} \int_{-B(q_0, u_0)}^{B(q_0, u_0)}
  \sum_{\substack{0 \le r < q_0 u_0 \\ \gcd(r, q_0 u_0) = 1}}
  \left\|\mathrm{bilinearExpSumSlice}\!\left(v_0, \Omega, X, d,
    \frac{r}{q_0 u_0} + \beta\right)\right\|^2 d\beta$$
directly via `thm_9_1_incomplete_dyadic_integral_bound`. -/
theorem bilinearExpSumSlice_high_regime_dispersion
    (v₀ : Fin 4 → ℤ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X d : ℕ)
    (Q_pairs : Finset (ℕ × ℕ)) (B Λ_max : ℕ → ℕ → ℝ) (L M_a : ℕ)
    (hQ : ∀ p ∈ Q_pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.2 ∣ d ^ 2)
    (hB : ∀ p ∈ Q_pairs, 0 ≤ B p.1 p.2)
    (hΛ_nn : ∀ p ∈ Q_pairs, 0 ≤ Λ_max p.1 p.2)
    (hΛ : ∀ p ∈ Q_pairs, ∀ β ∈ Set.Icc (-B p.1 p.2) (B p.1 p.2),
      ∀ g ∈ Ω, ∀ n m : ℕ, n < p.1 → m < p.1 →
        ‖∑ uv ∈ nonzeroBox (X / d),
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
            (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
          addCharMod p.1 (-((n : ℤ) * uv.1) - (m : ℤ) * uv.2)‖ ≤ Λ_max p.1 p.2)
    (hdiff : ∀ g ∈ Ω, ∀ g' ∈ Ω, ((g' *ᵥ v₀) 0 - (g *ᵥ v₀) 0).natAbs ≤ L)
    (hmult : ∀ a₀ : ℤ, (Ω.filter (fun g ↦ (g *ᵥ v₀) 0 = a₀)).card ≤ M_a) :
    ∑ p ∈ Q_pairs,
      ∫ β in (-B p.1 p.2)..(B p.1 p.2),
        ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
          ‖bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) + β)‖ ^ 2 ≤
      ∑ p ∈ Q_pairs,
        2 * B p.1 p.2 * Λ_max p.1 p.2 ^ 2 * (Ω.card : ℝ) * (M_a : ℝ) * (p.1 : ℝ) ^ 5 *
          ((p.2 : ℝ) + 2 * (p.2.divisors.card : ℝ) * (L : ℝ)) := by
  refine Finset.sum_le_sum fun p hp ↦ ?_
  rcases hQ p hp with ⟨hq₀, hu₀, hcop, hu₀_dvd⟩
  have hBp : 0 ≤ B p.1 p.2 := hB p hp
  -- Modular inverse of p.2 mod p.1
  let v_inv : ℕ := Nat.gcdA p.2 p.1 |>.toNat
  -- Use ZMod.val of (p.2 : ZMod p.1)⁻¹ for clean modular inverse
  have : NeZero p.1 := ⟨by omega⟩
  obtain ⟨u_unit, hu_unit⟩ := (ZMod.isUnit_iff_coprime p.2 p.1).mpr hcop.symm
  let v_nat : ℕ := ((u_unit⁻¹ : (ZMod p.1)ˣ) : ZMod p.1).val
  have hinv : p.2 * v_nat ≡ 1 [MOD p.1] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hval : (v_nat : ZMod p.1) = ((u_unit⁻¹ : (ZMod p.1)ˣ) : ZMod p.1) :=
      ZMod.natCast_zmod_val _
    have hu_eq : (p.2 : ZMod p.1) = (u_unit : ZMod p.1) := by simpa using hu_unit.symm
    rw [hval, hu_eq, Units.mul_inv]
  let c : ℤ := ((v_nat * (d ^ 2 / p.2) : ℕ) : ℤ)
  -- Rewrite the integrand using bilinearExpSumSlice_rational_eq and apply
  -- thm_9_1_incomplete_dyadic_integral_bound on the singleton {p}
  have hrew : ∀ β : ℝ,
      (∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖bilinearExpSumSlice v₀ Ω X d ((r : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) + β)‖ ^ 2) =
      (∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖∑ _u ∈ ({Unit.unit} : Finset Unit), ∑ g ∈ Ω,
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ)) *
          addCharMod (p.1 * p.2) (-(r : ℤ) * (g *ᵥ v₀) 0) *
          ∑ uv ∈ nonzeroBox (X / d),
            Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
              (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
            addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
              ((c * parabolicA (g *ᵥ v₀)) * uv.1 ^ 2 +
               2 * (c * parabolicB (g *ᵥ v₀)) * uv.1 * uv.2 +
               (c * parabolicC (g *ᵥ v₀)) * uv.2 ^ 2))‖ ^ 2) := by
    intro β
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_singleton, bilinearExpSumSlice_rational_eq v₀ Ω X d hq₀ hu₀ hu₀_dvd hinv r β]
  simp_rw [hrew]
  have hcont : Continuous (fun β : ℝ ↦
      ∑ r ∈ (Finset.range (p.1 * p.2)).filter (fun r ↦ Nat.Coprime r (p.1 * p.2)),
        ‖∑ _u ∈ ({Unit.unit} : Finset Unit), ∑ g ∈ Ω,
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ)) *
          addCharMod (p.1 * p.2) (-(r : ℤ) * (g *ᵥ v₀) 0) *
          ∑ uv ∈ nonzeroBox (X / d),
            Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
              (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)) *
            addCharMod p.1 ((r : ℤ) * (p.2 : ℤ) *
              ((c * parabolicA (g *ᵥ v₀)) * uv.1 ^ 2 +
               2 * (c * parabolicB (g *ᵥ v₀)) * uv.1 * uv.2 +
               (c * parabolicC (g *ᵥ v₀)) * uv.2 ^ 2))‖ ^ 2) := by
    fun_prop
  have hbd := thm_9_1_incomplete_dyadic_integral_bound
    ({p} : Finset (ℕ × ℕ)) (fun _ _ ↦ ({Unit.unit} : Finset Unit)) Ω
    (fun g ↦ c * parabolicA (g *ᵥ v₀)) (fun g ↦ c * parabolicB (g *ᵥ v₀))
    (fun g ↦ c * parabolicC (g *ᵥ v₀)) (fun g ↦ (g *ᵥ v₀) 0)
    (fun _ _ _ _ ↦ nonzeroBox (X / d))
    (fun _ _ g _ β uv ↦ Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
      (((d : ℤ) ^ 2 * parabolicQuad (g *ᵥ v₀) uv.1 uv.2 : ℤ) : ℂ)))
    (fun _ _ g _ β ↦ Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ)))
    B Λ_max L M_a
    (fun p' hp' ↦ by
      rw [Finset.mem_singleton.mp hp']; exact ⟨hq₀, hu₀, hcop⟩)
    (fun p' hp' ↦ by rw [Finset.mem_singleton.mp hp']; exact hBp)
    (fun p' hp' ↦ by rw [Finset.mem_singleton.mp hp']; exact hΛ_nn p hp)
    (fun p' hp' β hβ _ _ g hg n m hn hm ↦ by
      rw [Finset.mem_singleton.mp hp'] at hβ hn hm ⊢
      rw [norm_mul]
      have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
          (-((g *ᵥ v₀) 0 : ℤ) : ℂ))‖ = 1 := by
        have heq : 2 * ↑Real.pi * Complex.I * (β : ℂ) * (-((g *ᵥ v₀) 0 : ℤ) : ℂ) =
            ((2 * Real.pi * β * (-((g *ᵥ v₀) 0 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
      exact hΛ p hp β hβ g hg n m hn hm)
    hdiff hmult
    (fun p' hp' ↦ by rw [Finset.mem_singleton.mp hp']; exact hcont.intervalIntegrable _ _)
  simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_pow, mul_one] at hbd ⊢
  exact hbd

end Papers.arxiv_1205_4416
