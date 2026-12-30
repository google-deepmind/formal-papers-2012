/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section6Assembly
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 7 Minor-Arc Bounds (`1 ≤ q < Q₀`) and Dirichlet Cover on `[0, 1]`

Implements:
1. **`dirichlet_unit_integral_le`**: universal Dirichlet-approximation cover of `[0, 1]` for any
   `1`-periodic nonnegative continuous function `g : ℝ → ℝ` at any integer scale `M_nat ≥ 2`,
   splitting `∫ θ in 0..1, g θ` into local arcs `|β| ≤ 1 / (q * M_nat)` over `1 ≤ q ≤ M_nat`,
   `(r, q) = 1`.
2. **`parabolic_gcd_eq_one_of_prim`**: primitivity of `v` on the Descartes null cone implies
   `Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₀)) = 1` for all `q₀`.
3. **`norm_gaussProdExpSumMain_small_q_le`**: unconditional Section 7 pointwise bound on
   `gaussProdExpSumMain v₀ cCurv R₁ R₂ X U (r / q + β)` via `norm_gaussQuadSum_le`.
4. **`section7_minorArc_I_Q0_le`** (Theorem 7.1, `thm:IQ0`): full small-$q$ (`1 ≤ q < Q₀`)
   minor-arc $L^2$ bound `≤ 4 * C_7^2 * (Q₀ * U^4 / K₀) * N * (|B(R₁)| * |B(R₂)| / T)^2`,
   exploiting the exact `|β|` cancellation with `1 - fareySpike Q₀ N K₀` on `|β| ≤ K₀ / N`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-! ### 1. Dirichlet Approximation Cover of `[0, 1]` -/

/-- Classical Dirichlet approximation theorem on `[0, 1]` via pigeonhole on `Fin (M + 1)`:
for every `θ ∈ [0, 1]` and `M ≥ 1`, there exist `1 ≤ q ≤ M` and `0 ≤ r ≤ q` with
`Nat.Coprime r q` and `|θ - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (M : ℝ))`. -/
theorem dirichlet_approx_unit_coprime {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {M : ℕ} (hM : 1 ≤ M) :
    ∃ q r : ℕ, 1 ≤ q ∧ q ≤ M ∧ r ≤ q ∧ Nat.Coprime r q ∧
      |θ - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
  -- Map k ∈ Fin (M + 1) to the bin ⌊M * fract (k * θ)⌋ ∈ Fin M
  let bin : Fin (M + 1) → Fin M := fun k ↦
    ⟨Nat.floor ((M : ℝ) * Int.fract ((k.val : ℝ) * θ)), by
      have hf1 : Int.fract ((k.val : ℝ) * θ) < 1 := Int.fract_lt_one _
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have hlt : (M : ℝ) * Int.fract ((k.val : ℝ) * θ) < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hM_pos.le (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  -- WLOG k₁ < k₂
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ M ∧
      |Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ)| < 1 / (M : ℝ) := by
    have hdiff : ∀ x y : Fin (M + 1), bin x = bin y →
        |Int.fract ((y.val : ℝ) * θ) - Int.fract ((x.val : ℝ) * θ)| < 1 / (M : ℝ) := by
      intro x y hxy
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      have heq : Nat.floor ((M : ℝ) * Int.fract ((x.val : ℝ) * θ)) =
          Nat.floor ((M : ℝ) * Int.fract ((y.val : ℝ) * θ)) := congrArg Fin.val hxy
      set m : ℕ := Nat.floor ((M : ℝ) * Int.fract ((x.val : ℝ) * θ))
      have hx_lo : (m : ℝ) ≤ (M : ℝ) * Int.fract ((x.val : ℝ) * θ) :=
        Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
      have hx_hi : (M : ℝ) * Int.fract ((x.val : ℝ) * θ) < (m : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hy_lo : (m : ℝ) ≤ (M : ℝ) * Int.fract ((y.val : ℝ) * θ) := by
        rw [heq]; exact Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
      have hy_hi : (M : ℝ) * Int.fract ((y.val : ℝ) * θ) < (m : ℝ) + 1 := by
        rw [heq]; exact Nat.lt_floor_add_one _
      rw [abs_lt, lt_div_iff₀ hM_pos, ← neg_div, div_lt_iff₀ hM_pos]
      constructor <;> nlinarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₁.val, k₂.val, hlt, Nat.le_of_lt_succ k₂.isLt, hdiff k₁ k₂ hbin⟩
    · exact ⟨k₂.val, k₁.val, hgt, Nat.le_of_lt_succ k₁.isLt, hdiff k₂ k₁ hbin.symm⟩
  obtain ⟨a, b, hab, hbM, hfrac⟩ := hpair
  let q₀ : ℕ := b - a
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ M := by omega
  let p₀ : ℤ := Int.floor ((b : ℝ) * θ) - Int.floor ((a : ℝ) * θ)
  have happrox0 : |(q₀ : ℝ) * θ - (p₀ : ℝ)| < 1 / (M : ℝ) := by
    have hq_eq : (q₀ : ℝ) = (b : ℝ) - (a : ℝ) := by
      dsimp only [q₀]; rw [Nat.cast_sub hab.le]
    have hrew : (q₀ : ℝ) * θ - (p₀ : ℝ) =
        Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ) := by
      dsimp only [p₀, Int.fract]
      push_cast
      rw [hq_eq]
      ring
    rw [hrew]
    exact hfrac
  -- Since 0 ≤ θ ≤ 1 and |(q₀ : ℝ) * θ - p₀| < 1 / M ≤ 1, we have 0 ≤ p₀ ≤ q₀
  have hp₀_nn : 0 ≤ p₀ := by
    have hM1 : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < M by omega))]
      exact_mod_cast hM
    have hlt : -(1 : ℝ) < (q₀ : ℝ) * θ - (p₀ : ℝ) := by
      have := (abs_lt.mp happrox0).1; linarith
    have hqθ : 0 ≤ (q₀ : ℝ) * θ := mul_nonneg (Nat.cast_nonneg q₀) hθ0
    have hp_gt : -(1 : ℝ) < (p₀ : ℝ) := by
      have := (abs_lt.mp happrox0).2; linarith
    have : (-1 : ℤ) < p₀ := by exact_mod_cast hp_gt
    omega
  have hp₀_le : p₀ ≤ (q₀ : ℤ) := by
    have hM1 : 1 / (M : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < M by omega))]
      exact_mod_cast hM
    have hgt : (q₀ : ℝ) * θ - (p₀ : ℝ) < 1 := by
      have := (abs_lt.mp happrox0).2; linarith
    have hqθ : (q₀ : ℝ) * θ ≤ (q₀ : ℝ) := by nlinarith
    have hp_lt : (p₀ : ℝ) < (q₀ : ℝ) + 1 := by
      have := (abs_lt.mp happrox0).1; linarith
    have : p₀ < (q₀ : ℤ) + 1 := by exact_mod_cast hp_lt
    omega
  -- Reduce p₀ / q₀ to lowest terms r / q
  let r₀ : ℕ := p₀.toNat
  have hr₀_eq : (r₀ : ℤ) = p₀ := Int.toNat_of_nonneg hp₀_nn
  have hr₀_le : r₀ ≤ q₀ := by omega
  let g : ℕ := Nat.gcd r₀ q₀
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  let q : ℕ := q₀ / g
  let r : ℕ := r₀ / g
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right r₀ q₀)) hg_pos
  have hq_le_q₀ : q ≤ q₀ := Nat.div_le_self q₀ g
  have hq_le : q ≤ M := hq_le_q₀.trans hq₀_le
  have hr_le : r ≤ q := Nat.div_le_div_right hr₀_le
  have hcop : Nat.Coprime r q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hfrac_eq : (r : ℝ) / (q : ℝ) = (r₀ : ℝ) / (q₀ : ℝ) := by
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hq₀_ne : (q₀ : ℝ) ≠ 0 := by exact_mod_cast (show q₀ ≠ 0 by omega)
    have hr_mul : (g : ℝ) * (r : ℝ) = (r₀ : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left r₀ q₀)
    have hq_mul : (g : ℝ) * (q : ℝ) = (q₀ : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right r₀ q₀)
    rw [div_eq_div_iff hq_ne hq₀_ne]
    apply mul_left_cancel₀ hg_ne
    calc (g : ℝ) * ((r : ℝ) * (q₀ : ℝ)) = ((g : ℝ) * (r : ℝ)) * (q₀ : ℝ) := by ring
      _ = (r₀ : ℝ) * ((g : ℝ) * (q : ℝ)) := by rw [hr_mul, hq_mul]
      _ = (g : ℝ) * ((r₀ : ℝ) * (q : ℝ)) := by ring
  refine ⟨q, r, hq_pos, hq_le, hr_le, hcop, ?_⟩
  have hq₀_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 0 < q₀ by omega)
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hr₀R : (r₀ : ℝ) = (p₀ : ℝ) := by exact_mod_cast hr₀_eq
  calc |θ - (r : ℝ) / (q : ℝ)|
      = |θ - (r₀ : ℝ) / (q₀ : ℝ)| := by rw [hfrac_eq]
    _ = |(q₀ : ℝ) * θ - (p₀ : ℝ)| / (q₀ : ℝ) := by
        have hrew : θ - (p₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * θ - (p₀ : ℝ)) / (q₀ : ℝ) := by
          field_simp
        rw [hr₀R, hrew, abs_div, abs_of_pos hq₀_posR]
    _ ≤ (1 / (M : ℝ)) / (q₀ : ℝ) := div_le_div_of_nonneg_right happrox0.le hq₀_posR.le
    _ = 1 / ((q₀ : ℝ) * (M : ℝ)) := by ring
    _ ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hqR : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq_le_q₀
        exact mul_le_mul_of_nonneg_right hqR hM_posR.le

/-- **Dirichlet Cover Integral Upper Bound on `[0, 1]`**:
for any `1`-periodic nonnegative continuous function `g : ℝ → ℝ` and any integer `M ≥ 2`,
$$\int_0^1 g(\theta)\, d\theta \le
  \sum_{q = 1}^{M} \sum_{\substack{0 \le r < q \\ (r, q) = 1}}
    \int_{-1/(q M)}^{1/(q M)} g\!\left(\frac{r}{q} + \beta\right) d\beta.$$ -/
theorem dirichlet_unit_integral_le {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ θ, 0 ≤ g θ) (hg_per : ∀ θ, g (θ + 1) = g θ)
    {M : ℕ} (hM : 2 ≤ M) :
    ∫ θ in (0 : ℝ)..1, g θ ≤
      ∑ q ∈ Finset.Icc 1 M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            g ((r : ℝ) / (q : ℝ) + β) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hinvM_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hinvM_le : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]; exact_mod_cast (show 1 ≤ M by omega)
  -- For each θ ∈ [0, 1], g(θ) is bounded by the sum of indicator functions of the Dirichlet arcs
  -- (with q = 1, r = 0 split into [0, 1/M] and [1 - 1/M, 1]).
  let indArc : ℕ → ℕ → ℝ → ℝ := fun q r θ ↦
    if q = 1 ∧ r = 0 then
      (if θ ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ)) then g θ else 0) +
      (if θ ∈ Set.Icc (1 - 1 / (M : ℝ)) (1 : ℝ) then g θ else 0)
    else
      if θ ∈ Set.Icc ((r : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (M : ℝ)))
          ((r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ))) then g θ else 0
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      g θ ≤ ∑ q ∈ Finset.Icc 1 M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), indArc q r θ := by
    intro θ hθ
    obtain ⟨q, r, hq1, hqM, hrq, hcop, habs⟩ :=
      dirichlet_approx_unit_coprime (M := M) hθ.1 hθ.2 (by omega)
    have hnn_term : ∀ q' ∈ Finset.Icc 1 M,
        ∀ r' ∈ (Finset.range q').filter (fun r' ↦ Nat.Coprime r' q'),
          0 ≤ indArc q' r' θ := by
      intro q' _ r' _
      dsimp only [indArc]
      split_ifs <;> linarith [hg_nn θ]
    by_cases hr_eq : r = q
    · -- r = q with gcd(r, q) = 1 forces q = 1, r = 1, so θ ∈ [1 - 1/M, 1]
      have hq_eq1 : q = 1 := by
        rw [hr_eq, Nat.coprime_self] at hcop; exact hcop
      have hmem_top : θ ∈ Set.Icc (1 - 1 / (M : ℝ)) (1 : ℝ) := by
        rw [hr_eq, hq_eq1] at habs
        simp only [Nat.cast_one, div_one, one_mul] at habs
        exact ⟨by linarith [(abs_le.mp habs).1], hθ.2⟩
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      have h0_mem : (0 : ℕ) ∈ (Finset.range 1).filter (fun r' ↦ Nat.Coprime r' 1) := by
        simp
      have hge1 : indArc 1 0 θ ≤ ∑ r' ∈ (Finset.range 1).filter (fun r' ↦ Nat.Coprime r' 1),
          indArc 1 r' θ :=
        Finset.single_le_sum (fun r' hr' ↦ hnn_term 1 h1_mem r' hr') h0_mem
      have hge2 : (∑ r' ∈ (Finset.range 1).filter (fun r' ↦ Nat.Coprime r' 1), indArc 1 r' θ) ≤
          ∑ q' ∈ Finset.Icc 1 M,
            ∑ r' ∈ (Finset.range q').filter (fun r' ↦ Nat.Coprime r' q'), indArc q' r' θ :=
        Finset.single_le_sum (fun q' hq' ↦ Finset.sum_nonneg fun r' hr' ↦ hnn_term q' hq' r' hr')
          h1_mem
      have hind10 : g θ ≤ indArc 1 0 θ := by
        dsimp only [indArc]
        simp only [and_self, ↓reduceIte, hmem_top]
        split_ifs <;> linarith [hg_nn θ]
      exact hind10.trans (hge1.trans hge2)
    · have hr_lt : r < q := lt_of_le_of_ne hrq hr_eq
      have hq_mem : q ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hq1, hqM⟩
      have hr_mem : r ∈ (Finset.range q).filter (fun r' ↦ Nat.Coprime r' q) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hcop⟩
      have hge1 : indArc q r θ ≤ ∑ r' ∈ (Finset.range q).filter (fun r' ↦ Nat.Coprime r' q),
          indArc q r' θ :=
        Finset.single_le_sum (fun r' hr' ↦ hnn_term q hq_mem r' hr') hr_mem
      have hge2 : (∑ r' ∈ (Finset.range q).filter (fun r' ↦ Nat.Coprime r' q), indArc q r' θ) ≤
          ∑ q' ∈ Finset.Icc 1 M,
            ∑ r' ∈ (Finset.range q').filter (fun r' ↦ Nat.Coprime r' q'), indArc q' r' θ :=
        Finset.single_le_sum (fun q' hq' ↦ Finset.sum_nonneg fun r' hr' ↦ hnn_term q' hq' r' hr')
          hq_mem
      have hind : g θ ≤ indArc q r θ := by
        dsimp only [indArc]
        by_cases h10 : q = 1 ∧ r = 0
        · simp only [h10, and_self, ↓reduceIte]
          have hmem1 : θ ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ)) := by
            rw [h10.1, h10.2] at habs
            simp only [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero, one_mul] at habs
            exact ⟨hθ.1, by linarith [(abs_le.mp habs).2]⟩
          simp only [hmem1, ↓reduceIte]
          exact le_add_of_nonneg_right (by split_ifs <;> [exact hg_nn θ; exact le_rfl])
        · simp only [h10, ↓reduceIte]
          have hmem2 : θ ∈ Set.Icc ((r : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (M : ℝ)))
              ((r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ))) :=
            ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
          simp only [hmem2, ↓reduceIte]
          exact le_rfl
      exact hind.trans (hge1.trans hge2)
  -- Each indArc q r is integrable on [0, 1] and its integral is ≤ the shifted local β-integral
  have hint_ind : ∀ q ∈ Finset.Icc 1 M,
      ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        IntegrableOn (indArc q r) (Set.Ioc 0 1) volume ∧
        ∫ θ in Set.Ioc (0 : ℝ) 1, indArc q r θ ≤
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            g ((r : ℝ) / (q : ℝ) + β) := by
    intro q hq r hr
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqM : q ≤ M := (Finset.mem_Icc.mp hq).2
    have hrq : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hδ_pos : (0 : ℝ) < 1 / ((q : ℝ) * (M : ℝ)) := by positivity
    by_cases h10 : q = 1 ∧ r = 0
    · obtain ⟨rfl, rfl⟩ := h10
      have hrew : indArc 1 0 = fun θ ↦
          Set.indicator (Set.Icc (0 : ℝ) (1 / (M : ℝ))) g θ +
          Set.indicator (Set.Icc (1 - 1 / (M : ℝ)) (1 : ℝ)) g θ := by
        ext θ; simp [indArc, Set.indicator]
      rw [hrew]
      have hi1 : IntegrableOn (Set.indicator (Set.Icc (0 : ℝ) (1 / (M : ℝ))) g)
          (Set.Ioc 0 1) volume :=
        ((hg_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator
          measurableSet_Icc
      have hi2 : IntegrableOn (Set.indicator (Set.Icc (1 - 1 / (M : ℝ)) (1 : ℝ)) g)
          (Set.Ioc 0 1) volume :=
        ((hg_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator
          measurableSet_Icc
      refine ⟨hi1.add hi2, ?_⟩
      rw [integral_add hi1 hi2]
      have hJ1 : ∫ θ in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Icc (0 : ℝ) (1 / (M : ℝ))) g θ =
          ∫ β in (0 : ℝ)..(1 / (M : ℝ)), g β := by
        rw [setIntegral_indicator measurableSet_Icc,
          show Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (0 : ℝ) (1 / (M : ℝ)) =
            Set.Ioc (0 : ℝ) (1 / (M : ℝ)) by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
            constructor
            · intro hx; exact ⟨hx.1.1, hx.2.2⟩
            · intro hx; exact ⟨⟨hx.1, by linarith⟩, ⟨by linarith, hx.2⟩⟩,
          intervalIntegral.integral_of_le hinvM_pos.le]
      have hJ2 : ∫ θ in Set.Ioc (0 : ℝ) 1,
            Set.indicator (Set.Icc (1 - 1 / (M : ℝ)) (1 : ℝ)) g θ =
          ∫ β in (-(1 / (M : ℝ)))..(0 : ℝ), g β := by
        rw [setIntegral_indicator measurableSet_Icc]
        have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc (1 - 1 / (M : ℝ)) (1 : ℝ) =
            Set.Icc (1 - 1 / (M : ℝ)) (1 : ℝ) := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
          have h1M : 0 < 1 - 1 / (M : ℝ) := by
            have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
            have : 1 / (M : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hM_pos (by norm_num)]; linarith
            linarith
          constructor
          · exact fun hx ↦ hx.2
          · exact fun hx ↦ ⟨⟨by linarith, hx.2⟩, hx⟩
        rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : 1 - 1 / (M : ℝ) ≤ 1)]
        have hshift := intervalIntegral.integral_comp_add_right g (1 : ℝ)
          (a := -(1 / (M : ℝ))) (b := 0)
        simp only [neg_add_eq_sub, zero_add] at hshift
        rw [show (fun x : ℝ ↦ g (x + 1)) = g from funext hg_per] at hshift
        rw [show (1 - 1 / (M : ℝ)) = (1 : ℝ) - 1 / (M : ℝ) from rfl]
        exact hshift.symm
      rw [hJ1, hJ2, add_comm]
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add, one_mul]
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)]
    · have hrew : indArc q r = Set.indicator
          (Set.Icc ((r : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (M : ℝ)))
            ((r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ)))) g := by
        ext θ; simp [indArc, h10, Set.indicator]
      rw [hrew]
      have hi : IntegrableOn (Set.indicator
          (Set.Icc ((r : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (M : ℝ)))
            ((r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ)))) g) (Set.Ioc 0 1) volume :=
        ((hg_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).indicator
          measurableSet_Icc
      refine ⟨hi, ?_⟩
      rw [setIntegral_indicator measurableSet_Icc]
      set a := (r : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (M : ℝ))
      set b := (r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ))
      have hab : a ≤ b := by dsimp only [a, b]; linarith
      have hle_sub : ∫ θ in Set.Ioc (0 : ℝ) 1 ∩ Set.Icc a b, g θ ≤ ∫ θ in Set.Icc a b, g θ :=
        setIntegral_mono_set (hg_cont.continuousOn.integrableOn_Icc)
          (ae_of_all _ hg_nn) (Filter.Eventually.of_forall Set.inter_subset_right)
      have hshift : ∫ θ in Set.Icc a b, g θ =
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            g ((r : ℝ) / (q : ℝ) + β) := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
        have hs := intervalIntegral.integral_comp_add_left g ((r : ℝ) / (q : ℝ))
          (a := -(1 / ((q : ℝ) * (M : ℝ)))) (b := 1 / ((q : ℝ) * (M : ℝ)))
        have ha_eq : (r : ℝ) / (q : ℝ) + -(1 / ((q : ℝ) * (M : ℝ))) = a := by dsimp only [a]; ring
        have hb_eq : (r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ)) = b := rfl
        rw [ha_eq, hb_eq] at hs
        exact hs.symm
      exact hle_sub.trans hshift.le
  -- Integrate hpt over Set.Ioc 0 1
  have hint_fsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, IntegrableOn (f i) (Set.Ioc 0 1) volume) →
      IntegrableOn (fun θ ↦ ∑ i ∈ s, f i θ) (Set.Ioc 0 1) volume ∧
        ∫ θ in Set.Ioc (0 : ℝ) 1, ∑ i ∈ s, f i θ =
          ∑ i ∈ s, ∫ θ in Set.Ioc (0 : ℝ) 1, f i θ := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrableOn_zero, integral_zero _ _⟩
    | insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      obtain ⟨hfs_int, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun θ ↦ ∑ i ∈ insert a s, f i θ) = fun θ ↦ f a θ + ∑ i ∈ s, f i θ := by
        ext θ; exact Finset.sum_insert ha
      rw [hfun]
      refine ⟨hfa.add hfs_int, ?_⟩
      rw [integral_add hfa hfs_int, hfs_eq, Finset.sum_insert ha]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hg_int : IntegrableOn g (Set.Ioc 0 1) volume :=
    (hg_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hinner_int : ∀ q ∈ Finset.Icc 1 M,
      IntegrableOn (fun θ ↦ ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), indArc q r θ)
        (Set.Ioc 0 1) volume ∧
      ∫ θ in Set.Ioc (0 : ℝ) 1,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), indArc q r θ =
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ θ in Set.Ioc (0 : ℝ) 1, indArc q r θ :=
    fun q hq ↦ hint_fsum _ _ fun r hr ↦ (hint_ind q hq r hr).1
  obtain ⟨hsum_int, hsum_eq⟩ := hint_fsum _ _ fun q hq ↦ (hinner_int q hq).1
  calc ∫ θ in Set.Ioc (0 : ℝ) 1, g θ
      ≤ ∫ θ in Set.Ioc (0 : ℝ) 1, ∑ q ∈ Finset.Icc 1 M,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), indArc q r θ :=
        setIntegral_mono_on hg_int hsum_int measurableSet_Ioc fun θ hθ ↦
          hpt θ (Set.Ioc_subset_Icc_self hθ)
    _ = ∑ q ∈ Finset.Icc 1 M,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∫ θ in Set.Ioc (0 : ℝ) 1, indArc q r θ := by
        rw [hsum_eq]
        exact Finset.sum_congr rfl fun q hq ↦ (hinner_int q hq).2
    _ ≤ ∑ q ∈ Finset.Icc 1 M,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
              g ((r : ℝ) / (q : ℝ) + β) :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦ (hint_ind q hq r hr).2

/-! ### 2. Primitivity of the Parabolic Quadratic Form on the Descartes Null Cone -/

/-- If `v : Fin 4 → ℤ` satisfies `descartesForm v = 0` and is primitive (no prime divides all four
coordinates), then its parabolic quadratic form `(parabolicA v, parabolicB v, parabolicC v)` is
primitive, hence `Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₀)) = 1` for all `q₀`. -/
theorem parabolic_gcd_eq_one_of_prim {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v j) (q₀ : ℕ) :
    Nat.gcd (parabolicA v).natAbs
      (Nat.gcd (parabolicB v).natAbs (Nat.gcd (parabolicC v).natAbs q₀)) = 1 := by
  set g := Nat.gcd (parabolicA v).natAbs
    (Nat.gcd (parabolicB v).natAbs (Nat.gcd (parabolicC v).natAbs q₀))
  by_contra hne
  have hg_ne0 : g ≠ 0 := by
    intro h0
    have hA0 : parabolicA v = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h0).1
    have hBC0 := Nat.gcd_eq_zero_iff.mp (Nat.gcd_eq_zero_iff.mp h0).2
    have hB0 : parabolicB v = 0 := Int.natAbs_eq_zero.mp hBC0.1
    have hC0 : parabolicC v = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hBC0.2).1
    have hdisc := parabolicQuad_disc hdesc
    rw [hA0, hB0, hC0] at hdisc
    have hv0 : v 0 = 0 := by nlinarith
    have hv1 : v 1 = 0 := by unfold parabolicA at hA0; omega
    have hv2 : v 2 = 0 := by unfold parabolicC at hC0; omega
    have hv3 : v 3 = 0 := by
      unfold descartesForm at hdesc
      rw [hv0, hv1, hv2] at hdesc; nlinarith
    obtain ⟨j, hj⟩ := hprim 2 Nat.prime_two
    fin_cases j <;> simp_all
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpA : (p : ℤ) ∣ parabolicA v :=
    Int.natCast_dvd.mpr (hpg.trans (Nat.gcd_dvd_left _ _))
  have hpB : (p : ℤ) ∣ parabolicB v :=
    Int.natCast_dvd.mpr (hpg.trans ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
  have hpC : (p : ℤ) ∣ parabolicC v :=
    Int.natCast_dvd.mpr (hpg.trans ((Nat.gcd_dvd_right _ _).trans
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))))
  have hdisc := parabolicQuad_disc hdesc
  have hpv0_sq : (p : ℤ) ∣ v 0 ^ 2 := by
    rw [← hdisc]
    exact dvd_sub (dvd_mul_of_dvd_left hpA _) (dvd_pow hpB (by norm_num))
  have hpv0 : (p : ℤ) ∣ v 0 := hpZ.dvd_of_dvd_pow hpv0_sq
  have hpv1 : (p : ℤ) ∣ v 1 := by
    have : v 1 = parabolicA v - v 0 := by unfold parabolicA; ring
    rw [this]; exact dvd_sub hpA hpv0
  have hpv2 : (p : ℤ) ∣ v 2 := by
    have : v 2 = parabolicC v - v 0 := by unfold parabolicC; ring
    rw [this]; exact dvd_sub hpC hpv0
  have hpv3_sq : (p : ℤ) ∣ v 3 ^ 2 := by
    have hrel : v 3 ^ 2 = 2 * v 0 * v 3 + 2 * v 1 * v 3 + 2 * v 2 * v 3 +
        2 * v 0 * v 1 + 2 * v 0 * v 2 + 2 * v 1 * v 2 - v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 := by
      unfold descartesForm at hdesc; linarith
    rw [hrel]
    have d0 := hpv0
    have d1 := hpv1
    have d2 := hpv2
    refine dvd_sub (dvd_sub (dvd_sub ?_ (dvd_pow d0 (by norm_num : 2 ≠ 0)))
      (dvd_pow d1 (by norm_num : 2 ≠ 0))) (dvd_pow d2 (by norm_num : 2 ≠ 0))
    refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_) ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d0 _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d1 _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d2 _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d0 _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d0 _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d1 _) _
  have hpv3 : (p : ℤ) ∣ v 3 := hpZ.dvd_of_dvd_pow hpv3_sq
  obtain ⟨j, hj⟩ := hprim p hp
  fin_cases j
  · exact hj hpv0
  · exact hj hpv1
  · exact hj hpv2
  · exact hj hpv3

/-- The Apollonian monoid preserves primitivity of integer quadruples `v : Fin 4 → ℤ`. -/
theorem apollonianMonoid_preserves_prim {g : Matrix (Fin 4) (Fin 4) ℤ} (hg : g ∈ apollonianMonoid)
    {v : Fin 4 → ℤ} (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v j) :
    ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ (g *ᵥ v) j := by
  -- Each Apollonian generator S₁..S₄ is an integer involution (det = -1, g⁻¹ ∈ M₄(ℤ)),
  -- so apollonianMonoid elements have integer inverses.
  have hinv : ∃ ginv : Matrix (Fin 4) (Fin 4) ℤ, ginv * g = 1 := by
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨S1, by decide⟩
      · exact ⟨S2, by decide⟩
      · exact ⟨S3, by decide⟩
      · exact ⟨S4, by decide⟩
    | one => exact ⟨1, one_mul 1⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨xi, hxi⟩ := ihx
      obtain ⟨yi, hyi⟩ := ihy
      exact ⟨yi * xi, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc xi, hxi, Matrix.one_mul, hyi]⟩
  obtain ⟨ginv, hginv⟩ := hinv
  intro p hp
  by_contra hdiv
  push Not at hdiv
  obtain ⟨j, hj⟩ := hprim p hp
  apply hj
  have hveq : v j = (ginv *ᵥ (g *ᵥ v)) j := by
    rw [Matrix.mulVec_mulVec, hginv, Matrix.one_mulVec]
  rw [hveq, Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hdiv k) _

/-- The Apollonian monoid preserves the Descartes quadratic form `descartesForm v = 0`. -/
private lemma apollonianMonoid_preserves_descartesForm {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0) :
    descartesForm (g *ᵥ v) = 0 := by
  induction hg using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl <;>
      (unfold descartesForm at hdesc ⊢; simp [S1, S2, S3, S4, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]; linarith)
  | one => simpa using hdesc
  | mul x y _ _ ihx ihy =>
    rw [← Matrix.mulVec_mulVec]
    exact ihx (ihy hdesc)

/-- Per-quadruple Section 7 bound on `gaussQuadSum` for a positive-cone primitive Descartes
quadruple `v` with `(1/2) * cCurv * T < v 0` and `|v j| ≤ C_v * T`. -/
private lemma norm_gaussQuadSum_sector_le
    {v : Fin 4 → ℤ} (hv_desc : descartesForm v = 0) (hv_sum : 0 < v 0 + v 1 + v 2 + v 3)
    (hv_prim : ∀ pr, Nat.Prime pr → ∃ j : Fin 4, ¬ (pr : ℤ) ∣ v j)
    {cCurv T X N C_v : ℝ} (hcCurv : 0 < cCurv) (hT_pos : 0 < T) (hX : 1 ≤ X) (hN : 0 < N)
    (hC_v_pos : 0 < C_v) (hTX : T * X ^ 2 = N)
    (ha_lb : (1 / 2 : ℝ) * cCurv * T < (v 0 : ℝ))
    (hcurv_ub : ∀ j : Fin 4, |(v j : ℝ)| ≤ C_v * T)
    {Q₀ d q r : ℕ} (hd1 : 1 ≤ d) (hq1 : 1 ≤ q) (hqQ : q < Q₀) (hQ₀X : (Q₀ : ℝ) ≤ X)
    (hcop : Nat.Coprime r q) {β : ℝ} (hβ_ne : β ≠ 0)
    (hβ_le : |β| ≤ 1 / ((q : ℝ) * (N / X))) :
    let K_curv : ℝ := 8 * C_v / cCurv
    let C_7 : ℝ := (2 / cCurv) * (1 + K_curv ^ 2 * (1 + 8 * C_v)) ^ 2
    ‖gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d
      ((r : ℝ) / (q : ℝ) + β)‖ ≤
      C_7 * (d : ℝ) / (T * Real.sqrt (q : ℝ) * |β|) := by
  intro K_curv C_7
  have hX_pos : 0 < X := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ_ne
  have ha_pos : 0 < v 0 := by
    have : (0 : ℝ) < (v 0 : ℝ) := by
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hcCurv) hT_pos]
    exact_mod_cast this
  obtain ⟨hA_pos, hC_pos⟩ := parabolicAC_pos_of_pos_cone hv_desc hv_sum ha_pos
  have hdisc_v : parabolicA v * parabolicC v - parabolicB v ^ 2 = v 0 ^ 2 :=
    parabolicQuad_disc hv_desc
  set qtilde := Nat.gcd (d ^ 2) q
  set q₀ := q / qtilde
  set u₀ := d ^ 2 / qtilde
  have hqtilde_pos : 1 ≤ qtilde := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  have hq₀_pos : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right (d ^ 2) q)) hqtilde_pos
  have hq₀_le_q : q₀ ≤ q := Nat.div_le_self q qtilde
  have hcop_ru : Nat.Coprime ((r : ℤ) * (u₀ : ℤ)).natAbs q₀ := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hcr : Nat.Coprime r q₀ :=
      hcop.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (d ^ 2) q))
    have hcu : Nat.Coprime u₀ q₀ := Nat.coprime_div_gcd_div_gcd hqtilde_pos
    exact hcr.mul_left hcu
  have hcop_f : Nat.gcd (parabolicA v).natAbs
      (Nat.gcd (parabolicB v).natAbs (Nat.gcd (parabolicC v).natAbs q₀)) = 1 :=
    parabolic_gcd_eq_one_of_prim hv_desc hv_prim q₀
  have hquad := norm_gaussQuadSum_le hA_pos hC_pos hdisc_v ha_pos.ne' hX_pos hd1 hq1
    (r : ℤ) β hcop_ru hcop_f
  have hAC_ub : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ≤ 4 * C_v * T := by
    have h0 := hcurv_ub 0
    have h1 := hcurv_ub 1
    have h2 := hcurv_ub 2
    have hAeq : (parabolicA v : ℝ) = (v 0 : ℝ) + (v 1 : ℝ) := by unfold parabolicA; push_cast; rfl
    have hCeq : (parabolicC v : ℝ) = (v 0 : ℝ) + (v 2 : ℝ) := by unfold parabolicC; push_cast; rfl
    rw [hAeq, hCeq]
    linarith [(abs_le.mp h0).2, (abs_le.mp h1).2, (abs_le.mp h2).2]
  have hAC_nn : 0 ≤ (parabolicA v : ℝ) + (parabolicC v : ℝ) := by
    have h1 : (0 : ℝ) < (parabolicA v : ℝ) := by exact_mod_cast hA_pos
    have h2 : (0 : ℝ) < (parabolicC v : ℝ) := by exact_mod_cast hC_pos
    linarith
  have hAC_div_a : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) / (v 0 : ℝ) ≤ K_curv := by
    rw [div_le_iff₀ (by exact_mod_cast ha_pos)]
    dsimp only [K_curv]
    have hK_eq : (8 * C_v / cCurv) * ((1 / 2 : ℝ) * cCurv * T) = 4 * C_v * T := by
      field_simp; ring
    have hK_nn : 0 ≤ 8 * C_v / cCurv := by positivity
    have hK_le : (8 * C_v / cCurv) * ((1 / 2 : ℝ) * cCurv * T) ≤
        (8 * C_v / cCurv) * (v 0 : ℝ) := mul_le_mul_of_nonneg_left ha_lb.le hK_nn
    linarith
  have hsqrt_beta : Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
        X ^ 4) ≤ 1 + 8 * C_v * (X / (q : ℝ)) := by
    have hβN : |β| * N ≤ X / (q : ℝ) := by
      have h1 : |β| * ((q : ℝ) * (N / X)) ≤ 1 := by
        rwa [le_div_iff₀ (by positivity)] at hβ_le
      have h2 : |β| * N = (|β| * ((q : ℝ) * (N / X))) * (X / (q : ℝ)) := by field_simp
      rw [h2]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (by rw [one_mul])
    have hβAC : 2 * |β| * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * X ^ 2 ≤
        8 * C_v * (X / (q : ℝ)) := by
      calc 2 * |β| * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * X ^ 2
          ≤ 2 * |β| * (4 * C_v * T) * X ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hAC_ub (by positivity)) (sq_nonneg X)
        _ = 8 * C_v * (|β| * (T * X ^ 2)) := by ring
        _ = 8 * C_v * (|β| * N) := by rw [hTX]
        _ ≤ 8 * C_v * (X / (q : ℝ)) := mul_le_mul_of_nonneg_left hβN (by positivity)
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4 =
        (2 * |β| * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * X ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [hsq]
    have hnn1 : 0 ≤ 2 * |β| * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) * X ^ 2 := by positivity
    nlinarith
  have hinner_paren : 1 + (d : ℝ) * (q₀ : ℝ) * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
        Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) /
          ((v 0 : ℝ) ^ 2 * X) ≤
      (1 + K_curv ^ 2 * (1 + 8 * C_v)) * (d : ℝ) := by
    have hq₀R : (q₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₀_le_q
    have hqX : (q : ℝ) ≤ X := by
      have : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hqQ.le
      linarith
    have hq₀_div_X : (q₀ : ℝ) / X * (1 + 8 * C_v * (X / (q : ℝ))) ≤ 1 + 8 * C_v := by
      have h1 : (q₀ : ℝ) / X * 1 ≤ 1 := by
        rw [mul_one, div_le_one hX_pos]; linarith
      have h2 : (q₀ : ℝ) / X * (8 * C_v * (X / (q : ℝ))) = 8 * C_v * ((q₀ : ℝ) / (q : ℝ)) := by
        field_simp
      have h3 : (q₀ : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hq₀R
      rw [mul_add, h2]
      nlinarith
    have hfrac_sq : ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 / (v 0 : ℝ) ^ 2 ≤ K_curv ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hAC_nn (by exact_mod_cast ha_pos.le)) hAC_div_a 2
    have hrew : (d : ℝ) * (q₀ : ℝ) * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
          Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) /
            ((v 0 : ℝ) ^ 2 * X) =
        (d : ℝ) * (((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 / (v 0 : ℝ) ^ 2) *
          ((q₀ : ℝ) / X *
            Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4)) := by
      ring
    rw [hrew]
    have hstep1 : (q₀ : ℝ) / X *
        Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) ≤
        1 + 8 * C_v :=
      (mul_le_mul_of_nonneg_left hsqrt_beta (by positivity)).trans hq₀_div_X
    have hstep2 : (((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 / (v 0 : ℝ) ^ 2) *
        ((q₀ : ℝ) / X *
          Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4)) ≤
        K_curv ^ 2 * (1 + 8 * C_v) :=
      mul_le_mul hfrac_sq hstep1 (by positivity) (by positivity)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hK_nn : 0 ≤ K_curv ^ 2 * (1 + 8 * C_v) := by positivity
    nlinarith
  have hdenom_lb : (Real.sqrt (q : ℝ) / (d : ℝ)) * (cCurv * T * |β|) ≤
      Real.sqrt (q₀ : ℝ) * Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2) := by
    have hq₀_lb : Real.sqrt (q : ℝ) / (d : ℝ) ≤ Real.sqrt (q₀ : ℝ) := by
      rw [div_le_iff₀ hd_pos, ← Real.sqrt_sq hd_pos.le, ← Real.sqrt_mul (Nat.cast_nonneg q₀)]
      apply Real.sqrt_le_sqrt
      have hmul : q₀ * qtilde = q := Nat.div_mul_cancel (Nat.gcd_dvd_right (d ^ 2) q)
      have hqt_le : qtilde ≤ d ^ 2 :=
        Nat.le_of_dvd (by positivity) (Nat.gcd_dvd_left (d ^ 2) q)
      have hnat : q ≤ q₀ * d ^ 2 := by
        calc q = q₀ * qtilde := hmul.symm
          _ ≤ q₀ * d ^ 2 := Nat.mul_le_mul_left q₀ hqt_le
      exact_mod_cast hnat
    have hrad_lb : cCurv * T * |β| ≤ Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h1 : cCurv * T ≤ 2 * (v 0 : ℝ) := by linarith
      have h2 : (cCurv * T * |β|) ^ 2 ≤ (2 * (v 0 : ℝ) * |β|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 hβ_pos.le) 2
      have h3 : (2 * (v 0 : ℝ) * |β|) ^ 2 = 4 * β ^ 2 * (v 0 : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs]; ring
      linarith [show (0 : ℝ) ≤ 1 / X ^ 4 by positivity]
    exact mul_le_mul hq₀_lb hrad_lb (by positivity) (Real.sqrt_nonneg _)
  have hdenom_pos : 0 < (d : ℝ) ^ 2 * ((Real.sqrt (q : ℝ) / (d : ℝ)) * (cCurv * T * |β|)) := by
    positivity
  have hinv_le : 2 / ((d : ℝ) ^ 2 * Real.sqrt (q₀ : ℝ) *
        Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2)) ≤
      2 / ((d : ℝ) ^ 2 * ((Real.sqrt (q : ℝ) / (d : ℝ)) * (cCurv * T * |β|))) := by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_left (by norm_num) hdenom_pos
      (mul_le_mul_of_nonneg_left hdenom_lb (by positivity))
  have hsq_le : (1 + (d : ℝ) * (q₀ : ℝ) * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
        Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) /
          ((v 0 : ℝ) ^ 2 * X)) ^ 2 ≤
      ((1 + K_curv ^ 2 * (1 + 8 * C_v)) * (d : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinner_paren 2
  calc ‖gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d
        ((r : ℝ) / (q : ℝ) + β)‖
      ≤ (2 / ((d : ℝ) ^ 2 * Real.sqrt (q₀ : ℝ) *
          Real.sqrt (1 / X ^ 4 + 4 * β ^ 2 * (v 0 : ℝ) ^ 2))) *
        (1 + (d : ℝ) * (q₀ : ℝ) * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 *
          Real.sqrt (1 + 4 * β ^ 2 * ((parabolicA v : ℝ) + (parabolicC v : ℝ)) ^ 2 * X ^ 4) /
            ((v 0 : ℝ) ^ 2 * X)) ^ 2 := hquad
    _ ≤ (2 / ((d : ℝ) ^ 2 * ((Real.sqrt (q : ℝ) / (d : ℝ)) * (cCurv * T * |β|)))) *
        ((1 + K_curv ^ 2 * (1 + 8 * C_v)) * (d : ℝ)) ^ 2 :=
        mul_le_mul hinv_le hsq_le (by positivity) (by positivity)
    _ = C_7 * (d : ℝ) / (T * Real.sqrt (q : ℝ) * |β|) := by
        dsimp only [C_7]; field_simp

/-! ### 3. Section 7 Pointwise Bound on `gaussProdExpSumMain` (`eq:hatRfuBnd`) -/

/-- **Section 7 Pointwise Bound on `gaussProdExpSumMain`** for `1 ≤ q < Q₀`, `(r, q) = 1`,
`0 < |β| ≤ 1 / (q * M)` with `M = N / X` and `Q₀ ≤ X`:
$$\|\mathrm{gaussProdExpSumMain}\ v_0\ c_{\mathrm{curv}}\ R_1\ R_2\ X\ U\ (r/q + \beta)\|
  \le C_7 \cdot U^2 \cdot \frac{|B(R_1)| |B(R_2)|}{T} \cdot \frac{1}{\sqrt{q} |\beta|},$$
where $C_7 = (2 / c_{\mathrm{curv}}) (1 + (8 C_v / c_{\mathrm{curv}})^2 (1 + 8 C_v))^2$
depends only on `C_v` and `cCurv`. -/
theorem norm_gaussProdExpSumMain_small_q_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    {cCurv R₁ R₂ X N C_v : ℝ}
    (hcCurv : 0 < cCurv) (hX : 1 ≤ X) (hN : 0 < N) (hC_v_pos : 0 < C_v)
    (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    (hcurv_ub : ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    {Q₀ U q r : ℕ} (hq1 : 1 ≤ q) (hqQ : q < Q₀) (hQ₀X : (Q₀ : ℝ) ≤ X)
    (hcop : Nat.Coprime r q) {β : ℝ} (hβ_ne : β ≠ 0)
    (hβ_le : |β| ≤ 1 / ((q : ℝ) * (N / X))) :
    let K_curv : ℝ := 8 * C_v / cCurv
    let C_7 : ℝ := (2 / cCurv) * (1 + K_curv ^ 2 * (1 + 8 * C_v)) ^ 2
    ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ≤
      C_7 * (U : ℝ) ^ 2 *
        (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) /
          Real.exp (R₁ + R₂)) / (Real.sqrt (q : ℝ) * |β|) := by
  intro K_curv C_7
  have hT_pos : 0 < Real.exp (R₁ + R₂) := Real.exp_pos _
  have hterm : ∀ d ∈ Finset.Icc (1 : ℕ) U, ∀ p ∈ spinProdEnsemble R₁ R₂,
      let v := spinProdMat R₁ R₂ p *ᵥ v₀
      ‖((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
          ((v 0 : ℤ) : ℂ)) *
        gaussQuadSum (parabolicA v) (parabolicB v) (parabolicC v) X d
          ((r : ℝ) / (q : ℝ) + β)‖ ≤
        C_7 * (d : ℝ) / (Real.exp (R₁ + R₂) * Real.sqrt (q : ℝ) * |β|) := by
    intro d hd p hp v
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    by_cases hw0 : gaussProdWeight v₀ cCurv R₁ R₂ p = 0
    · rw [hw0, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
      have hC7_nn : 0 ≤ C_7 := by dsimp only [C_7]; positivity
      positivity
    · have hw_pos : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p :=
        lt_of_le_of_ne (sectorRamp_nonneg _ _ _) (Ne.symm hw0)
      have hw_le1 : gaussProdWeight v₀ cCurv R₁ R₂ p ≤ 1 := sectorRamp_le_one _ _ _
      have ha_lb : (1 / 2 : ℝ) * cCurv * Real.exp (R₁ + R₂) < (v 0 : ℝ) :=
        sectorRamp_pos_imp hcCurv hT_pos hw_pos
      have hmon : spinProdMat R₁ R₂ p ∈ apollonianMonoid :=
        spinProdMat_mem_apollonianMonoid R₁ R₂ p
      have hv_desc : descartesForm v = 0 := apollonianMonoid_preserves_descartesForm hmon hdesc
      have hv_sum : 0 < v 0 + v 1 + v 2 + v 3 :=
        apollonianMonoid_preserves_sum_pos hmon hdesc hsum
      have hv_prim : ∀ pr, Nat.Prime pr → ∃ j : Fin 4, ¬ (pr : ℤ) ∣ v j :=
        apollonianMonoid_preserves_prim hmon hprim
      have hpref : ‖((gaussProdWeight v₀ cCurv R₁ R₂ p : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ) *
            ((v 0 : ℤ) : ℂ))‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
        have harg : -2 * (Real.pi : ℂ) * Complex.I * ((((r : ℝ) / (q : ℝ) + β : ℝ) : ℂ)) *
            ((v 0 : ℤ) : ℂ) =
            (((-2 * Real.pi * ((r : ℝ) / (q : ℝ) + β) * (v 0 : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hw_le1
      have hquad_le := norm_gaussQuadSum_sector_le hv_desc hv_sum hv_prim hcCurv hT_pos hX hN
        hC_v_pos hTX ha_lb (hcurv_ub p hp) hd1 hq1 hqQ hQ₀X hcop hβ_ne hβ_le
      rw [norm_mul]
      exact (mul_le_mul hpref hquad_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  -- Sum hterm over d ∈ Icc 1 U and p ∈ spinProdEnsemble R₁ R₂
  unfold gaussProdExpSumMain gaussProdExpSumSlice
  calc ‖∑ d ∈ Finset.Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ p ∈ spinProdEnsemble R₁ R₂, _‖
      ≤ ∑ d ∈ Finset.Icc 1 U, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ p ∈ spinProdEnsemble R₁ R₂, _‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 U, ∑ p ∈ spinProdEnsemble R₁ R₂,
          (C_7 * (d : ℝ) / (Real.exp (R₁ + R₂) * Real.sqrt (q : ℝ) * |β|)) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [norm_mul, Complex.norm_intCast]
        have hm1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          have hm' : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := by
            by_cases hs : Squarefree d
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
          exact_mod_cast hm'
        have hinner : ‖∑ p ∈ spinProdEnsemble R₁ R₂, _‖ ≤
            ∑ p ∈ spinProdEnsemble R₁ R₂,
              (C_7 * (d : ℝ) / (Real.exp (R₁ + R₂) * Real.sqrt (q : ℝ) * |β|)) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ hterm d hd p hp)
        exact (mul_le_mul hm1 hinner (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    _ = (∑ d ∈ Finset.Icc 1 U, (d : ℝ)) *
          (((spinProdEnsemble R₁ R₂).card : ℝ) *
            (C_7 / (Real.exp (R₁ + R₂) * Real.sqrt (q : ℝ) * |β|))) := by
        simp_rw [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
    _ ≤ (U : ℝ) ^ 2 *
          (((spinProdEnsemble R₁ R₂).card : ℝ) *
            (C_7 / (Real.exp (R₁ + R₂) * Real.sqrt (q : ℝ) * |β|))) := by
        have hd_sum : ∑ d ∈ Finset.Icc 1 U, (d : ℝ) ≤ (U : ℝ) ^ 2 := by
          calc ∑ d ∈ Finset.Icc 1 U, (d : ℝ)
              ≤ ∑ _d ∈ Finset.Icc 1 U, (U : ℝ) :=
                Finset.sum_le_sum fun d hd ↦ by exact_mod_cast (Finset.mem_Icc.mp hd).2
            _ = (U : ℝ) ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
        have hC7_nn : 0 ≤ C_7 := by dsimp only [C_7]; positivity
        exact mul_le_mul_of_nonneg_right hd_sum (by positivity)
    _ = C_7 * (U : ℝ) ^ 2 *
          (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) /
            Real.exp (R₁ + R₂)) / (Real.sqrt (q : ℝ) * |β|) := by
        unfold spinProdEnsemble
        rw [Finset.card_product, Finset.card_attach, Finset.card_attach]
        push_cast; ring

/-! ### 4. Section 7 Small-$q$ Minor-Arc $L^2$ Bound (`thm:IQ0`) -/

/-- Exact `|β|` cancellation with `1 - fareySpike Q₀ N K₀` on `|β| ≤ K₀ / N` around `r / q`
(`1 ≤ q < Q₀`, `(r, q) = 1`, `2 * K₀ * Q₀^2 ≤ N`). -/
theorem norm_one_sub_fareySpike_local_le {Q₀ q r : ℕ} {N K₀ β : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hq1 : 1 ≤ q) (hqQ : q < Q₀) (hrq : r < q) (hcop : Nat.Coprime r q)
    (hβ : |β| ≤ K₀ / N) :
    ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ≤ (N / K₀) * |β| := by
  have hKN_pos : 0 < K₀ / N := div_pos hK₀ hN
  have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
  have hre_le : (fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)).re ≤ 1 :=
    fareySpike_re_le_one hQ₀ hN hK₀ hdisj
  have him_zero : (fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)).im = 0 := by
    unfold fareySpike; exact Complex.ofReal_im _
  -- Lower bound (fareySpike ...).re ≥ hatFunc (N / K₀ * β) = 1 - (N / K₀) * |β|
  have hre_ge : 1 - (N / K₀) * |β| ≤ (fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)).re := by
    have hhat_eq : hatFunc (N / K₀ * β) = 1 - (N / K₀) * |β| := by
      unfold hatFunc
      have h1 : (N / K₀) * |β| ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hK₀]
        have := (le_div_iff₀ hN).mp hβ; linarith
      have hmin : min (1 + N / K₀ * β) (1 - N / K₀ * β) = 1 - (N / K₀) * |β| := by
        rcases le_or_gt 0 β with hbp | hbn
        · rw [abs_of_nonneg hbp, min_eq_right (by nlinarith)]
        · rw [abs_of_neg hbn, min_eq_left (by nlinarith)]; ring
      rw [hmin, max_eq_right (by linarith)]
    rw [← hhat_eq]
    unfold fareySpike
    rw [Complex.ofReal_re]
    have hq_mem : q ∈ Finset.Ico 1 Q₀ := Finset.mem_Ico.mpr ⟨hq1, hqQ⟩
    have hr_mem : r ∈ (Finset.range q).filter (fun r' ↦ Nat.Coprime r' q) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrq, hcop⟩
    have hnn : ∀ q' ∈ Finset.Ico 1 Q₀, ∀ r' ∈ (Finset.range q').filter (fun r' ↦ Nat.Coprime r' q'),
        0 ≤ (if q' = 1 ∧ r' = 0 then
              hatFunc (N / K₀ * ((r : ℝ) / (q : ℝ) + β)) +
              hatFunc (N / K₀ * ((r : ℝ) / (q : ℝ) + β - 1))
            else hatFunc (N / K₀ * ((r : ℝ) / (q : ℝ) + β - (r' : ℝ) / (q' : ℝ)))) := by
      intro q' _ r' _
      split_ifs
      · exact add_nonneg (hatFunc_nonneg _) (hatFunc_nonneg _)
      · exact hatFunc_nonneg _
    have hterm_ge : hatFunc (N / K₀ * β) ≤
        if q = 1 ∧ r = 0 then
          hatFunc (N / K₀ * ((r : ℝ) / (q : ℝ) + β)) +
          hatFunc (N / K₀ * ((r : ℝ) / (q : ℝ) + β - 1))
        else hatFunc (N / K₀ * ((r : ℝ) / (q : ℝ) + β - (r : ℝ) / (q : ℝ))) := by
      split_ifs with h10
      · rw [h10.1, h10.2]; simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add]
        exact le_add_of_nonneg_right (hatFunc_nonneg _)
      · simp
    exact hterm_ge.trans ((Finset.single_le_sum (fun r' hr' ↦ hnn q hq_mem r' hr') hr_mem).trans
      (Finset.single_le_sum (fun q' hq' ↦ Finset.sum_nonneg fun r' hr' ↦ hnn q' hq' r' hr') hq_mem))
  -- Since 1 - fareySpike is real and in [0, (N / K₀) * |β|], its norm is ≤ (N / K₀) * |β|
  have hreal : 1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β) =
      ((1 - (fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [him_zero]
  rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- **Theorem 7.1 (`thm:IQ0`)**: Full small-$q$ (`1 ≤ q < Q₀`) minor-arc $L^2$ bound for
`gaussProdExpSumMain` on `|β| ≤ 1 / (q * M)` (`M = N / X`):
$$\sum_{q = 1}^{Q_0 - 1} \sum_{\substack{0 \le r < q \\ (r, q) = 1}}
    \int_{-1/(q M)}^{1/(q M)}
      \bigl\|1 - \mathrm{fareySpike}_{Q_0, N, K_0}(r/q + \beta)\bigr\|^2
      \bigl\|\widehat{\mathcal{R}}_N^U(r/q + \beta)\bigr\|^2\, d\beta
  \le 4 C_7^2 \cdot \frac{Q_0 U^4}{K_0} \cdot N \cdot
      \left(\frac{|B(R_1)| |B(R_2)|}{T}\right)^2.$$ -/
theorem section7_minorArc_I_Q0_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    {cCurv R₁ R₂ X N K₀ C_v : ℝ}
    (hcCurv : 0 < cCurv) (hX : 1 ≤ X) (hN : 0 < N) (hK₀ : 0 < K₀) (hC_v_pos : 0 < C_v)
    (hTX : Real.exp (R₁ + R₂) * X ^ 2 = N)
    (hcurv_ub : ∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    {Q₀ U : ℕ} (hQ₀ : 2 ≤ Q₀) (hQ₀X : (Q₀ : ℝ) ≤ X)
    (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hKM : K₀ * (Q₀ : ℝ) ≤ X) :
    let K_curv : ℝ := 8 * C_v / cCurv
    let C_7 : ℝ := (2 / cCurv) * (1 + K_curv ^ 2 * (1 + 8 * C_v)) ^ 2
    let Tdelta1 : ℝ :=
      ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) / Real.exp (R₁ + R₂)
    ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
          ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
            ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      4 * C_7 ^ 2 * (Q₀ : ℝ) * (U : ℝ) ^ 4 * (N / K₀) * Tdelta1 ^ 2 := by
  intro K_curv C_7 Tdelta1
  have hX_pos : 0 < X := by linarith
  have hC7_nn : 0 ≤ C_7 := by dsimp only [C_7]; positivity
  have hTd_nn : 0 ≤ Tdelta1 := by dsimp only [Tdelta1]; positivity
  let R : ℕ → ℕ → ℝ → ℂ := fun q r β ↦
    (1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)) *
      gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)
  let B : ℕ → ℝ := fun q ↦ 1 / ((q : ℝ) * (N / X))
  have hB : ∀ q ∈ Finset.Ico 1 Q₀, K₀ / N ≤ B q := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hqQ : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hq).2.le
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    dsimp only [B]
    rw [div_le_div_iff₀ hN (by positivity)]
    have h1 : K₀ * ((q : ℝ) * (N / X)) = (K₀ * (q : ℝ)) * (N / X) := by ring
    rw [h1, one_mul]
    have h2 : K₀ * (q : ℝ) ≤ X := (mul_le_mul_of_nonneg_left hqQ hK₀.le).trans hKM
    calc (K₀ * (q : ℝ)) * (N / X) ≤ X * (N / X) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = N := mul_div_cancel₀ N hX_pos.ne'
  have hR_cont : ∀ q r, Continuous (fun β : ℝ ↦ ‖R q r β‖ ^ 2) := by
    intro q r
    have h1 : Continuous (fun β : ℝ ↦ R q r β) := by
      dsimp only [R]
      refine ((continuous_const.sub ((fareySpike_continuous Q₀ N K₀).comp (by fun_prop))).mul
        ((gaussProdExpSumMain_continuous v₀ cCurv R₁ R₂ hX_pos U).comp (by fun_prop)))
    exact (h1.norm).pow 2
  -- Verify hdecay and hdecay0 for thm_7_1_IQ0_from_decay
  have hdecay : ∀ q ∈ Finset.Ico 1 Q₀,
      ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      ∀ β ∈ Set.Icc (-B q) (B q), β ≠ 0 →
        ‖R q r β‖ ≤ C_7 * (U : ℝ) ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * min (N / K₀) (1 / |β|) := by
    intro q hq r hr β hβ hβ0
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hqQ : q < Q₀ := (Finset.mem_Ico.mp hq).2
    have hrq : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
    have hβ_abs : |β| ≤ B q := abs_le.mpr hβ
    have hmain := norm_gaussProdExpSumMain_small_q_le (U := U) hdesc hsum hprim hcCurv hX hN
      hC_v_pos hTX hcurv_ub hq1 hqQ hQ₀X hcop hβ0 hβ_abs
    dsimp only [R]
    rw [norm_mul]
    have hβ_pos : 0 < |β| := abs_pos.mpr hβ0
    by_cases hsmall : |β| ≤ K₀ / N
    · have hspike := norm_one_sub_fareySpike_local_le hQ₀ hN hK₀ hdisj hq1 hqQ hrq hcop hsmall
      have hmin : min (N / K₀) (1 / |β|) = N / K₀ := by
        apply min_eq_left
        rw [div_le_div_iff₀ hK₀ hβ_pos, one_mul]
        have := (le_div_iff₀ hN).mp hsmall; linarith
      rw [hmin]
      calc ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ *
            ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖
          ≤ ((N / K₀) * |β|) * (C_7 * (U : ℝ) ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * |β|)) :=
            mul_le_mul hspike hmain (norm_nonneg _) (by positivity)
        _ = C_7 * (U : ℝ) ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * (N / K₀) := by
            field_simp [hβ_pos.ne']
    · push Not at hsmall
      have hspike : ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ≤ 1 :=
        one_sub_fareySpike_norm_le_one hQ₀ hN hK₀ hdisj
      have hmin : min (N / K₀) (1 / |β|) = 1 / |β| := by
        apply min_eq_right
        rw [div_le_div_iff₀ hβ_pos hK₀, one_mul]
        have := (div_lt_iff₀ hN).mp hsmall; linarith
      rw [hmin]
      calc ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ *
            ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖
          ≤ 1 * (C_7 * (U : ℝ) ^ 2 * Tdelta1 / (Real.sqrt (q : ℝ) * |β|)) :=
            mul_le_mul hspike hmain (norm_nonneg _) zero_le_one
        _ = C_7 * (U : ℝ) ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) * (1 / |β|) := by ring
  have hdecay0 : ∀ q ∈ Finset.Ico 1 Q₀,
      ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ‖R q r 0‖ ≤ C_7 * (N / K₀) * (U : ℝ) ^ 2 * Tdelta1 / Real.sqrt (q : ℝ) := by
    intro q hq r hr
    have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
    have hqQ : q < Q₀ := (Finset.mem_Ico.mp hq).2
    have hrq : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
    have h0 := norm_one_sub_fareySpike_local_le hQ₀ hN hK₀ hdisj hq1 hqQ hrq hcop
      (by simp [div_nonneg hK₀.le hN.le] : |(0 : ℝ)| ≤ K₀ / N)
    simp only [abs_zero, mul_zero, norm_le_zero_iff] at h0
    dsimp only [R]
    rw [h0, zero_mul, norm_zero]
    positivity
  -- Apply thm_7_1_IQ0_from_decay and recombine the three adjacent integrals on [-B q, B q]
  have h71 := thm_7_1_IQ0_from_decay Q₀ R B C_7 (U : ℝ) N K₀ Tdelta1
    hC7_nn hTd_nn hN hK₀ hB
    (fun q _ r _ ↦ (hR_cont q r).intervalIntegrable _ _)
    (fun q _ r _ ↦ (hR_cont q r).intervalIntegrable _ _)
    (fun q _ r _ ↦ (hR_cont q r).intervalIntegrable _ _)
    hdecay hdecay0
  have hcomb : ∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-B q)..(B q), ‖R q r β‖ ^ 2 =
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-K₀ / N)..(K₀ / N), ‖R q r β‖ ^ 2) +
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (K₀ / N)..(B q), ‖R q r β‖ ^ 2) +
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-B q)..(-K₀ / N), ‖R q r β‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hR_cont q r).intervalIntegrable (μ := volume) (-B q) (-K₀ / N))
      ((hR_cont q r).intervalIntegrable (μ := volume) (-K₀ / N) (K₀ / N))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hR_cont q r).intervalIntegrable (μ := volume) (-B q) (K₀ / N))
      ((hR_cont q r).intervalIntegrable (μ := volume) (K₀ / N) (B q))
    linarith
  have hnorm_sq : ∀ (q r : ℕ) (β : ℝ),
      ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
        ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 =
      ‖R q r β‖ ^ 2 := fun q r β ↦ by
    dsimp only [R]; rw [norm_mul, mul_pow]
  simp_rw [hnorm_sq]
  change ∑ q ∈ Finset.Ico 1 Q₀,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-B q)..(B q), ‖R q r β‖ ^ 2 ≤ _
  rw [hcomb]
  exact h71

end Papers.arxiv_1205_4416
