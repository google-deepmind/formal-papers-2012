/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.BilinearEnsemble
public import Papers.arxiv_1205_4416.MajorMinorAssembly
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet–Farey Cover of `[0, 1]` and Three-Regime Minor-Arc Decomposition

Proves unconditionally:
- `dirichlet_approx_unit`: Dirichlet's approximation theorem via pigeonhole on `Fin (M + 1) → Fin M`
  (giving coprime `1 ≤ q ≤ M` and `r : ℤ` with `|θ - r / q| ≤ 1 / (q * M)`),
- `dirichlet_farey_cover_Icc`: covering of `[0, 1]` by `[0, 1/M]`, `[1 - 1/M, 1]`, and the Farey
  intervals `[r/q - 1/(qM), r/q + 1/(qM)]` for `2 ≤ q ≤ M`, `0 ≤ r < q`, `gcd(r, q) = 1`,
- `intervalIntegral_le_dirichlet_farey_sum`: for any continuous `F : ℝ → ℝ` with `0 ≤ F` and
  wraparound agreement `F (β + 1) = F β` on `[-1/M, 0]`,
  $$\int_0^1 F(\theta)\, d\theta \le \sum_{q=1}^{M} \sum_{\substack{0 \le r < q \\ \gcd(r, q) = 1}}
    \int_{-1/(q M)}^{1/(q M)} F\!\left(\frac{r}{q} + \beta\right) d\beta,$$
- `intervalIntegral_le_three_regime_farey_sum`: splitting the Dirichlet–Farey sum into the three
  Bourgain–Kontorovich minor-arc regimes `1 ≤ q < Q₀`, `Q₀ ≤ q < X`, and `X ≤ q ≤ M`, and
- `bilinear_minorArc_L2_le_three_regime`: concrete specialization to
  `‖1 - fareySpike Q₀ N K₀ θ‖ ^ 2 * ‖bilinearExpSum v₀ Ω X θ‖ ^ 2`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset MeasureTheory

/-! ### 1. Dirichlet's Approximation Theorem via Pigeonhole -/

/-- **Dirichlet's Approximation Theorem (Coprime Form)**:
for every `M ≥ 1` and every `θ : ℝ`, there exist `q : ℕ` with `1 ≤ q ≤ M` and `r : ℤ` such that
`Nat.Coprime r.natAbs q` and `|θ - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (M : ℝ))`. -/
theorem dirichlet_approx_unit {M : ℕ} (hM : 1 ≤ M) (θ : ℝ) :
    ∃ (q : ℕ) (r : ℤ), 1 ≤ q ∧ q ≤ M ∧ Nat.Coprime r.natAbs q ∧
      |θ - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  -- Map k ∈ Fin (M + 1) to bucket ⌊M * fract(k * θ)⌋ ∈ Fin M
  let bucket : Fin (M + 1) → Fin M := fun k ↦
    let x := Int.fract ((k.val : ℝ) * θ)
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    have hMx0 : 0 ≤ (M : ℝ) * x := mul_nonneg hM_pos.le hx0
    have hMx_lt : (M : ℝ) * x < (M : ℝ) := by nlinarith
    ⟨Nat.floor ((M : ℝ) * x), (Nat.floor_lt hMx0).mpr hMx_lt⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  -- Order k₁, k₂ as a < b
  have hab_cases : k₁.val < k₂.val ∨ k₂.val < k₁.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
  obtain ⟨a, b, hab_lt, hba_le, haeq⟩ :
      ∃ a b : ℕ, a < b ∧ b ≤ M ∧
        Nat.floor ((M : ℝ) * Int.fract ((a : ℝ) * θ)) =
          Nat.floor ((M : ℝ) * Int.fract ((b : ℝ) * θ)) := by
    rcases hab_cases with hlt | hlt
    · exact ⟨k₁.val, k₂.val, hlt, Nat.lt_succ_iff.mp k₂.isLt, congr_arg Fin.val hbeq⟩
    · exact ⟨k₂.val, k₁.val, hlt, Nat.lt_succ_iff.mp k₁.isLt, (congr_arg Fin.val hbeq).symm⟩
  -- Both M * fract(a*θ) and M * fract(b*θ) lie in [j, j + 1), so |fract(b*θ) - fract(a*θ)| < 1/M
  let j : ℕ := Nat.floor ((M : ℝ) * Int.fract ((a : ℝ) * θ))
  have ha_lo : (j : ℝ) ≤ (M : ℝ) * Int.fract ((a : ℝ) * θ) :=
    Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have ha_hi : (M : ℝ) * Int.fract ((a : ℝ) * θ) < (j : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hb_lo : (j : ℝ) ≤ (M : ℝ) * Int.fract ((b : ℝ) * θ) := by
    dsimp only [j]; rw [haeq]; exact Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg _))
  have hb_hi : (M : ℝ) * Int.fract ((b : ℝ) * θ) < (j : ℝ) + 1 := by
    dsimp only [j]; rw [haeq]; exact Nat.lt_floor_add_one _
  have hdiff_M : |(M : ℝ) * (Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ))| ≤ 1 := by
    rw [mul_sub, abs_le]
    constructor <;> linarith
  have hdiff : |Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ)| ≤ 1 / (M : ℝ) := by
    rw [abs_mul, abs_of_pos hM_pos] at hdiff_M
    rw [le_div_iff₀ hM_pos, mul_comm]
    exact hdiff_M
  -- Set q₀ = b - a ∈ [1, M] and r₀ = ⌊b*θ⌋ - ⌊a*θ⌋
  let q₀ : ℕ := b - a
  let r₀ : ℤ := ⌊(b : ℝ) * θ⌋ - ⌊(a : ℝ) * θ⌋
  have hq₀_pos : 1 ≤ q₀ := by omega
  have hq₀_le : q₀ ≤ M := by omega
  have hq₀_eq : (q₀ : ℝ) * θ - (r₀ : ℝ) =
      Int.fract ((b : ℝ) * θ) - Int.fract ((a : ℝ) * θ) := by
    have hbaR : (q₀ : ℝ) = (b : ℝ) - (a : ℝ) := by
      dsimp only [q₀]; rw [Nat.cast_sub hab_lt.le]
    dsimp only [r₀, Int.fract]
    rw [hbaR]; push_cast; ring
  have hbound₀ : |(q₀ : ℝ) * θ - (r₀ : ℝ)| ≤ 1 / (M : ℝ) := by
    rw [hq₀_eq]; exact hdiff
  -- Reduce (r₀, q₀) by g = gcd(|r₀|, q₀) to obtain coprime (r, q)
  let g : ℕ := Nat.gcd r₀.natAbs q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_r_nat : g ∣ r₀.natAbs := Nat.gcd_dvd_left _ _
  have hg_dvd_r : (g : ℤ) ∣ r₀ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hg_dvd_r_nat)
  let q : ℕ := q₀ / g
  let r : ℤ := r₀ / (g : ℤ)
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_q) hg_pos
  have hq_le : q ≤ M := (Nat.div_le_self q₀ g).trans hq₀_le
  have hq₀_fac : (q₀ : ℝ) = (g : ℝ) * (q : ℝ) := by
    have : q₀ = g * q := (Nat.mul_div_cancel' hg_dvd_q).symm
    exact_mod_cast this
  have hr₀_fac : (r₀ : ℝ) = (g : ℝ) * (r : ℝ) := by
    have : r₀ = (g : ℤ) * r := (Int.mul_ediv_cancel' hg_dvd_r).symm
    exact_mod_cast this
  have hr_natAbs : r.natAbs = r₀.natAbs / g := by
    have h1 : r₀.natAbs = g * r.natAbs := by
      have := congr_arg Int.natAbs (Int.mul_ediv_cancel' hg_dvd_r)
      simpa [Int.natAbs_mul] using this.symm
    exact (Nat.div_eq_of_eq_mul_right hg_pos h1).symm
  have hcop : Nat.Coprime r.natAbs q := by
    rw [hr_natAbs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨q, r, hq_pos, hq_le, hcop, ?_⟩
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hg_ge1R : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hq_bound : |(q : ℝ) * θ - (r : ℝ)| ≤ 1 / (M : ℝ) := by
    have hmul : (g : ℝ) * |(q : ℝ) * θ - (r : ℝ)| = |(q₀ : ℝ) * θ - (r₀ : ℝ)| := by
      rw [← abs_of_pos hg_posR, ← abs_mul, hq₀_fac, hr₀_fac]
      congr 1; ring
    calc |(q : ℝ) * θ - (r : ℝ)|
        ≤ (g : ℝ) * |(q : ℝ) * θ - (r : ℝ)| :=
          le_mul_of_one_le_left (abs_nonneg _) hg_ge1R
      _ = |(q₀ : ℝ) * θ - (r₀ : ℝ)| := hmul
      _ ≤ 1 / (M : ℝ) := hbound₀
  have hdiv : |θ - (r : ℝ) / (q : ℝ)| = |(q : ℝ) * θ - (r : ℝ)| / (q : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := hq_posR.ne'
    have heq : θ - (r : ℝ) / (q : ℝ) = ((q : ℝ) * θ - (r : ℝ)) / (q : ℝ) := by
      field_simp [hq_ne]
    rw [heq, abs_div, abs_of_pos hq_posR]
  rw [hdiv, div_le_iff₀ hq_posR]
  calc |(q : ℝ) * θ - (r : ℝ)|
      ≤ 1 / (M : ℝ) := hq_bound
    _ = 1 / ((q : ℝ) * (M : ℝ)) * (q : ℝ) := by field_simp [hq_posR.ne', hM_pos.ne']

/-- **Dirichlet–Farey Cover of `[0, 1]`**:
for every `M ≥ 2` and every `θ ∈ [0, 1]`, either `θ ∈ [0, 1/M]`, or `θ ∈ [1 - 1/M, 1]`, or
there exist `2 ≤ q ≤ M` and `0 ≤ r < q` with `Nat.Coprime r q` such that
`θ ∈ [r/q - 1/(q*M), r/q + 1/(q*M)]`. -/
theorem dirichlet_farey_cover_Icc {M : ℕ} (hM : 2 ≤ M) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    θ ∈ Set.Icc (0 : ℝ) (1 / (M : ℝ)) ∨
    θ ∈ Set.Icc (1 - 1 / (M : ℝ)) 1 ∨
    ∃ q ∈ Finset.Icc 2 M, ∃ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      θ ∈ Set.Icc ((r : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (M : ℝ)))
        ((r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ))) := by
  obtain ⟨q, r, hq1, hqM, hcop, hdist⟩ := dirichlet_approx_unit (by omega : 1 ≤ M) θ
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hlt_invq : 1 / ((q : ℝ) * (M : ℝ)) < 1 / (q : ℝ) := by
    rw [one_div_lt_one_div (mul_pos hq_pos hM_pos) hq_pos]
    nlinarith
  have hr_ge0 : 0 ≤ r := by
    by_contra hlt
    have hr_le : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    have hneg : (r : ℝ) / (q : ℝ) ≤ -(1 / (q : ℝ)) := by
      rw [div_le_iff₀ hq_pos]
      have : -(1 / (q : ℝ)) * (q : ℝ) = -1 := by field_simp [hq_pos.ne']
      linarith
    have hge : 1 / (q : ℝ) ≤ |θ - (r : ℝ) / (q : ℝ)| := by
      have : 1 / (q : ℝ) ≤ θ - (r : ℝ) / (q : ℝ) := by linarith [hθ.1]
      exact this.trans (le_abs_self _)
    linarith
  have hr_le_q : r ≤ (q : ℤ) := by
    by_contra hgt
    have hr_ge : (q : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ r by omega)
    have hpos : 1 + 1 / (q : ℝ) ≤ (r : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_pos]
      have : (1 + 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) + 1 := by field_simp [hq_pos.ne']
      linarith
    have hge : 1 / (q : ℝ) ≤ |θ - (r : ℝ) / (q : ℝ)| := by
      have : 1 / (q : ℝ) ≤ (r : ℝ) / (q : ℝ) - θ := by linarith [hθ.2]
      rw [abs_sub_comm]
      exact this.trans (le_abs_self _)
    linarith
  lift r to ℕ using hr_ge0 with r_nat
  have hr_nat_le : r_nat ≤ q := by exact_mod_cast hr_le_q
  have hcop_nat : Nat.Coprime r_nat q := by simpa using hcop
  have hdist' : |θ - (r_nat : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by simpa using hdist
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    have hcases : r_nat = 0 ∨ r_nat = 1 := by omega
    rcases hcases with rfl | rfl
    · left
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero, one_mul] at hdist'
      exact ⟨hθ.1, (le_abs_self θ).trans hdist'⟩
    · right; left
      simp only [Nat.cast_one, div_one, one_mul] at hdist'
      have hlo := (abs_le.mp hdist').1
      exact ⟨by linarith, hθ.2⟩
  · right; right
    have hr_lt : r_nat < q := by
      by_contra hge
      have heq : r_nat = q := by omega
      subst heq
      rw [Nat.coprime_self] at hcop_nat
      exact hq_eq1 hcop_nat
    refine ⟨q, Finset.mem_Icc.mpr ⟨by omega, hqM⟩,
      r_nat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hcop_nat⟩, ?_⟩
    have hab := abs_le.mp hdist'
    exact ⟨by linarith, by linarith⟩

/-! ### 2. Integral Upper Bound by Dirichlet–Farey Sum & Three-Regime Split -/

private lemma integral_biUnion_Icc_le_sum {ι : Type*} (S : Finset ι) (lo hi : ι → ℝ)
    (F : ℝ → ℝ) (hF_cont : Continuous F) (hF_nn : ∀ x, 0 ≤ F x) :
    ∫ x in ⋃ i ∈ S, Set.Icc (lo i) (hi i), F x ≤ ∑ i ∈ S, ∫ x in Set.Icc (lo i) (hi i), F x := by
  classical
  have hint : ∀ i : ι, IntegrableOn F (Set.Icc (lo i) (hi i)) volume := fun i ↦
    hF_cont.continuousOn.integrableOn_Icc
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hiS ih =>
    rw [Finset.sum_insert hiS]
    have hbiU : (⋃ j ∈ insert i S, Set.Icc (lo j) (hi j)) =
        Set.Icc (lo i) (hi i) ∪ ⋃ j ∈ S, Set.Icc (lo j) (hi j) := by
      ext x; simp
    rw [hbiU]
    have h1 : IntegrableOn F (Set.Icc (lo i) (hi i)) volume := hint i
    have h2 : IntegrableOn F (⋃ j ∈ S, Set.Icc (lo j) (hi j)) volume :=
      integrableOn_finset_iUnion.mpr fun j _ ↦ hint j
    have hmeas2 : MeasurableSet ((⋃ j ∈ S, Set.Icc (lo j) (hi j)) \ Set.Icc (lo i) (hi i)) :=
      (Finset.measurableSet_biUnion S fun j _ ↦ measurableSet_Icc).diff measurableSet_Icc
    have hunion_eq : Set.Icc (lo i) (hi i) ∪ (⋃ j ∈ S, Set.Icc (lo j) (hi j)) =
        Set.Icc (lo i) (hi i) ∪ ((⋃ j ∈ S, Set.Icc (lo j) (hi j)) \ Set.Icc (lo i) (hi i)) :=
      (Set.union_sdiff_self).symm
    have hdisj : Disjoint (Set.Icc (lo i) (hi i))
        ((⋃ j ∈ S, Set.Icc (lo j) (hi j)) \ Set.Icc (lo i) (hi i)) :=
      disjoint_sdiff_self_right
    have h2' : IntegrableOn F ((⋃ j ∈ S, Set.Icc (lo j) (hi j)) \ Set.Icc (lo i) (hi i)) volume :=
      h2.mono_set Set.sdiff_subset
    have hdiff_le : ∫ x in (⋃ j ∈ S, Set.Icc (lo j) (hi j)) \ Set.Icc (lo i) (hi i), F x ≤
        ∫ x in ⋃ j ∈ S, Set.Icc (lo j) (hi j), F x :=
      setIntegral_mono_set h2 (Filter.Eventually.of_forall hF_nn)
        (Filter.Eventually.of_forall Set.sdiff_subset)
    rw [hunion_eq, MeasureTheory.setIntegral_union hdisj hmeas2 h1 h2']
    linarith

private lemma integral_Icc_le_sum_cover {ι : Type*} (S : Finset ι) (a b : ℝ) (hab : a ≤ b)
    (lo hi : ι → ℝ) (hlo_le : ∀ i ∈ S, lo i ≤ hi i)
    (F : ℝ → ℝ) (hF_cont : Continuous F) (hF_nn : ∀ x, 0 ≤ F x)
    (hcov : ∀ x ∈ Set.Icc a b, ∃ i ∈ S, x ∈ Set.Icc (lo i) (hi i)) :
    ∫ x in a..b, F x ≤ ∑ i ∈ S, ∫ x in lo i..hi i, F x := by
  have hIoc_eq : ∀ u v : ℝ, u ≤ v → ∫ x in u..v, F x = ∫ x in Set.Icc u v, F x := by
    intro u v huv
    rw [intervalIntegral.integral_of_le huv, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hIoc_eq a b hab]
  have hsum_eq : ∑ i ∈ S, ∫ x in lo i..hi i, F x = ∑ i ∈ S, ∫ x in Set.Icc (lo i) (hi i), F x :=
    Finset.sum_congr rfl fun i hi' ↦ hIoc_eq (lo i) (hi i) (hlo_le i hi')
  rw [hsum_eq]
  have hint : ∀ i ∈ S, IntegrableOn F (Set.Icc (lo i) (hi i)) volume := fun i _ ↦
    hF_cont.continuousOn.integrableOn_Icc
  have hsub : Set.Icc a b ⊆ ⋃ i ∈ S, Set.Icc (lo i) (hi i) := by
    intro x hx
    obtain ⟨i, hiS, hxi⟩ := hcov x hx
    exact Set.mem_biUnion hiS hxi
  have hle_union : ∫ x in Set.Icc a b, F x ≤ ∫ x in ⋃ i ∈ S, Set.Icc (lo i) (hi i), F x := by
    refine setIntegral_mono_set (integrableOn_finset_iUnion.mpr hint)
      (Filter.Eventually.of_forall hF_nn) (Filter.Eventually.of_forall hsub)
  exact hle_union.trans (integral_biUnion_Icc_le_sum S lo hi F hF_cont hF_nn)

/-- **Dirichlet–Farey Integral Upper Bound on `[0, 1]`**:
for `M ≥ 2` and any continuous nonnegative `F : ℝ → ℝ` with wraparound agreement
`F (β + 1) = F β` on `[-1/M, 0]`,
$$\int_0^1 F(\theta)\, d\theta \le
  \sum_{q=1}^{M} \sum_{\substack{0 \le r < q \\ \gcd(r, q) = 1}}
    \int_{-1/(q M)}^{1/(q M)} F\!\left(\frac{r}{q} + \beta\right) d\beta.$$ -/
theorem intervalIntegral_le_dirichlet_farey_sum {M : ℕ} (hM : 2 ≤ M)
    (F : ℝ → ℝ) (hF_cont : Continuous F) (hF_nn : ∀ x, 0 ≤ F x)
    (hwrap : ∀ β ∈ Set.Icc (-(1 / (M : ℝ))) 0, F (β + 1) = F β) :
    ∫ θ in (0 : ℝ)..1, F θ ≤
      ∑ q ∈ Finset.Icc 1 M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h1M_le : 1 / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM_pos]; exact_mod_cast (show 1 ≤ M by omega)
  -- Index set: Option (Option (ℕ × ℕ)) where none = [0, 1/M], some none = [1-1/M, 1],
  -- some (some (q, r)) = Farey interval for 2 ≤ q ≤ M, 0 ≤ r < q, gcd(r, q) = 1
  let fareyPairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 M).biUnion fun q ↦
      ((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).map
        ⟨fun r ↦ (q, r), fun a b h ↦ (Prod.mk.inj h).2⟩
  let idxSet : Finset (Option (Option (ℕ × ℕ))) :=
    insert none (insert (some none) (fareyPairs.image (fun p ↦ some (some p))))
  let lo : Option (Option (ℕ × ℕ)) → ℝ := fun
    | none => 0
    | some none => 1 - 1 / (M : ℝ)
    | some (some (q, r)) => (r : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (M : ℝ))
  let hi : Option (Option (ℕ × ℕ)) → ℝ := fun
    | none => 1 / (M : ℝ)
    | some none => 1
    | some (some (q, r)) => (r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ))
  have hcov_le : ∫ θ in (0 : ℝ)..1, F θ ≤ ∑ x ∈ idxSet, ∫ θ in lo x..hi x, F θ := by
    refine integral_Icc_le_sum_cover idxSet 0 1 (by norm_num) lo hi ?_ F hF_cont hF_nn ?_
    · intro x hx
      rcases x with _ | _ | ⟨q, r⟩
      · dsimp only [lo, hi]; positivity
      · dsimp only [lo, hi]; linarith [div_nonneg zero_le_one hM_pos.le]
      · dsimp only [lo, hi]
        have hnn : 0 ≤ 1 / ((q : ℝ) * (M : ℝ)) := by positivity
        linarith
    · intro θ hθ
      rcases dirichlet_farey_cover_Icc hM hθ with h0 | h1 | ⟨q, hq, r, hr, hqr⟩
      · exact ⟨none, Finset.mem_insert_self _ _, h0⟩
      · exact ⟨some none, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h1⟩
      · refine ⟨some (some (q, r)),
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨(q, r), Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_map.mpr ⟨r, hr, rfl⟩⟩, rfl⟩)),
          hqr⟩
  -- Evaluate the sum over idxSet
  have hnot1 : (none : Option (Option (ℕ × ℕ))) ∉
      insert (some none) (fareyPairs.image (fun p ↦ some (some p))) := by simp
  have hnot2 : (some none : Option (Option (ℕ × ℕ))) ∉
      fareyPairs.image (fun p ↦ some (some p)) := by simp
  have hsum_idx : ∑ x ∈ idxSet, ∫ θ in lo x..hi x, F θ =
      (∫ θ in (0 : ℝ)..(1 / (M : ℝ)), F θ) +
      (∫ θ in (1 - 1 / (M : ℝ))..1, F θ) +
      ∑ p ∈ fareyPairs, ∫ θ in ((p.2 : ℝ) / (p.1 : ℝ) - 1 / ((p.1 : ℝ) * (M : ℝ)))..
        ((p.2 : ℝ) / (p.1 : ℝ) + 1 / ((p.1 : ℝ) * (M : ℝ))), F θ := by
    dsimp only [idxSet]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj (Option.some.inj h))]
    dsimp only [lo, hi]
    ring
  -- Combine [0, 1/M] and [1 - 1/M, 1] into [-1/M, 1/M] via wraparound
  have hwrap_int : (∫ θ in (1 - 1 / (M : ℝ))..1, F θ) =
      ∫ β in (-(1 / (M : ℝ)))..0, F β := by
    have hshift : (∫ β in (-(1 / (M : ℝ)))..0, F (β + 1)) =
        ∫ θ in (1 - 1 / (M : ℝ))..1, F θ := by
      rw [intervalIntegral.integral_comp_add_right F (1 : ℝ)]
      simp [sub_eq_add_neg, add_comm]
    rw [← hshift]
    refine intervalIntegral.integral_congr fun β hβ ↦ ?_
    have hβ' : β ∈ Set.Icc (-(1 / (M : ℝ))) 0 := by
      rw [Set.uIcc_of_le (by linarith [div_nonneg zero_le_one hM_pos.le])] at hβ
      exact hβ
    exact hwrap β hβ'
  have hq1_int : (∫ θ in (0 : ℝ)..(1 / (M : ℝ)), F θ) + (∫ θ in (1 - 1 / (M : ℝ))..1, F θ) =
      ∫ β in (-(1 / (M : ℝ)))..(1 / (M : ℝ)), F β := by
    rw [hwrap_int, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)
  -- Rewrite each Farey interval integral by β ↦ r/q + β
  have hfarey_eq : ∑ p ∈ fareyPairs,
        ∫ θ in ((p.2 : ℝ) / (p.1 : ℝ) - 1 / ((p.1 : ℝ) * (M : ℝ)))..
          ((p.2 : ℝ) / (p.1 : ℝ) + 1 / ((p.1 : ℝ) * (M : ℝ))), F θ =
      ∑ q ∈ Finset.Icc 2 M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β) := by
    dsimp only [fareyPairs]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change ∫ θ in ((r : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (M : ℝ)))..
          ((r : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (M : ℝ))), F θ =
        ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
          F ((r : ℝ) / (q : ℝ) + β)
      rw [intervalIntegral.integral_comp_add_left F ((r : ℝ) / (q : ℝ))]
      rw [sub_eq_add_neg]
    · intro q₁ _ q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_map] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, heq⟩
      exact hne (congr_arg Prod.fst heq).symm
  -- Split RHS at q = 1 and 2 ≤ q ≤ M
  have hrhs_split : ∑ q ∈ Finset.Icc 1 M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β) =
      (∫ β in (-(1 / (M : ℝ)))..(1 / (M : ℝ)), F β) +
      ∑ q ∈ Finset.Icc 2 M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β) := by
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    congr 1
    have hfilt1 : (Finset.range 1).filter (fun r ↦ Nat.Coprime r 1) = {0} := by
      ext r; simp
    rw [hfilt1, Finset.sum_singleton]
    simp
  calc ∫ θ in (0 : ℝ)..1, F θ
      ≤ ∑ x ∈ idxSet, ∫ θ in lo x..hi x, F θ := hcov_le
    _ = (∫ β in (-(1 / (M : ℝ)))..(1 / (M : ℝ)), F β) +
        ∑ q ∈ Finset.Icc 2 M,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
              F ((r : ℝ) / (q : ℝ) + β) := by
        rw [hsum_idx, hq1_int, hfarey_eq]
    _ = _ := hrhs_split.symm

/-- **Three-Regime Dirichlet–Farey Integral Split**:
for `1 ≤ Q₀ ≤ X ≤ M` (`2 ≤ M`) and any continuous nonnegative `F : ℝ → ℝ` with wraparound
agreement on `[-1/M, 0]`, splits `∫_0^1 F` into `1 ≤ q < Q₀`, `Q₀ ≤ q < X`, and `X ≤ q ≤ M`. -/
theorem intervalIntegral_le_three_regime_farey_sum {Q₀ X M : ℕ}
    (hQ₀ : 1 ≤ Q₀) (hQ₀X : Q₀ ≤ X) (hXM : X ≤ M) (hM : 2 ≤ M)
    (F : ℝ → ℝ) (hF_cont : Continuous F) (hF_nn : ∀ x, 0 ≤ F x)
    (hwrap : ∀ β ∈ Set.Icc (-(1 / (M : ℝ))) 0, F (β + 1) = F β) :
    ∫ θ in (0 : ℝ)..1, F θ ≤
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β)) +
      (∑ q ∈ Finset.Ico Q₀ X,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β)) +
      (∑ q ∈ Finset.Icc X M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            F ((r : ℝ) / (q : ℝ) + β)) := by
  refine (intervalIntegral_le_dirichlet_farey_sum hM F hF_cont hF_nn hwrap).trans_eq ?_
  have h1 : Finset.Icc 1 M = (Finset.Ico 1 Q₀ ∪ Finset.Ico Q₀ X) ∪ Finset.Icc X M := by
    ext q; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  have hd1 : Disjoint (Finset.Ico 1 Q₀) (Finset.Ico Q₀ X) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_Ico] at h1 h2; omega
  have hd2 : Disjoint (Finset.Ico 1 Q₀ ∪ Finset.Ico Q₀ X) (Finset.Icc X M) := by
    rw [Finset.disjoint_left]; intro q h1 h2
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
  rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]

/-! ### 3. Application to `fareySpike` and `bilinearExpSum` -/

/-- `bilinearExpSum v₀ Ω X` is continuous on `ℝ`. -/
theorem bilinearExpSum_continuous (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X : ℕ) :
    Continuous (bilinearExpSum v₀ Ω X) := by
  unfold bilinearExpSum
  fun_prop

/-- `bilinearExpSum v₀ Ω X` is `1`-periodic on `ℝ`. -/
theorem bilinearExpSum_periodic (v₀ : Fin 4 → ℤ)
    (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ)) (X : ℕ) (θ : ℝ) :
    bilinearExpSum v₀ Ω X (θ + 1) = bilinearExpSum v₀ Ω X θ := by
  dsimp only [bilinearExpSum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let m : ℤ := parabolicQuad (p.1.mulVec v₀) p.2.1 p.2.2 - p.1.mulVec v₀ 0
  have hadd : 2 * ↑Real.pi * Complex.I * ↑(θ + 1) * (m : ℂ) =
      2 * ↑Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) + (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Wraparound equality of `fareySpike Q₀ N K₀` on `[-1/M, 0]` whenever `1/M + K₀/N ≤ 1/Q₀`. -/
theorem fareySpike_wrap_eq {Q₀ M : ℕ} {N K₀ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hN : 0 < N) (hK₀ : 0 < K₀) (hM : 2 ≤ M)
    (hsep : 1 / (M : ℝ) + K₀ / N ≤ 1 / (Q₀ : ℝ))
    {β : ℝ} (hβ : β ∈ Set.Icc (-(1 / (M : ℝ))) 0) :
    fareySpike Q₀ N K₀ (β + 1) = fareySpike Q₀ N K₀ β := by
  have hNK_pos : 0 < N / K₀ := div_pos hN hK₀
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (show 0 < Q₀ by omega)
  have hKN_le_invQ : K₀ / N ≤ 1 / (Q₀ : ℝ) := by
    have : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith
  have h1 : ∀ q ∈ Finset.Ico 1 Q₀,
      ∀ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
      (if q = 1 ∧ r = 0 then
          hatFunc (N / K₀ * (β + 1)) + hatFunc (N / K₀ * (β + 1 - 1))
        else hatFunc (N / K₀ * (β + 1 - (r : ℝ) / (q : ℝ)))) =
      (if q = 1 ∧ r = 0 then
          hatFunc (N / K₀ * β) + hatFunc (N / K₀ * (β - 1))
        else hatFunc (N / K₀ * (β - (r : ℝ) / (q : ℝ)))) := by
    intro q hq r hr
    have hq_mem := Finset.mem_Ico.mp hq
    have hr_mem := Finset.mem_filter.mp hr
    have hr_lt : r < q := Finset.mem_range.mp hr_mem.1
    split_ifs with h10
    · have hzero1 : hatFunc (N / K₀ * (β + 1)) = 0 := by
        refine hatFunc_eq_zero_of_one_le ?_
        have hpos : K₀ / N ≤ β + 1 := by
          have : 1 / (Q₀ : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hQ₀)
          linarith [hβ.1]
        have hge : 1 ≤ N / K₀ * (β + 1) := by
          have := mul_le_mul_of_nonneg_left hpos hNK_pos.le
          have hcancel : N / K₀ * (K₀ / N) = 1 := by field_simp [hN.ne', hK₀.ne']
          linarith
        exact hge.trans (le_abs_self _)
      have hzero2 : hatFunc (N / K₀ * (β - 1)) = 0 := by
        refine hatFunc_eq_zero_of_one_le ?_
        have hneg : β - 1 ≤ -(K₀ / N) := by
          have : 1 / (Q₀ : ℝ) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hQ₀)
          linarith [hβ.2]
        have hle : N / K₀ * (β - 1) ≤ -1 := by
          have := mul_le_mul_of_nonneg_left hneg hNK_pos.le
          have hcancel : N / K₀ * (-(K₀ / N)) = -1 := by field_simp [hN.ne', hK₀.ne']
          linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [hzero1, hzero2, zero_add, add_zero]
      congr 2; ring
    · have hq_ge2 : 2 ≤ q := by
        by_contra hlt
        have hq1 : q = 1 := by omega
        have hr0 : r = 0 := by omega
        exact h10 ⟨hq1, hr0⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hq_leQ : (q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hq_mem.2.le
      have hinvQ_le : 1 / (Q₀ : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hq_pos hq_leQ
      have hr_ge1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0
        have := hr_mem.2
        simp only [Nat.coprime_zero_left] at this
        omega
      have hr_le_q1 : (r : ℝ) ≤ (q : ℝ) - 1 := by
        have : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hr_lt
        linarith
      have hzeroL : hatFunc (N / K₀ * (β + 1 - (r : ℝ) / (q : ℝ))) = 0 := by
        refine hatFunc_eq_zero_of_one_le ?_
        have hrq_le : (r : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) := by
          rw [div_le_iff₀ hq_pos]
          have : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by field_simp [hq_pos.ne']
          linarith
        have hpos : K₀ / N ≤ β + 1 - (r : ℝ) / (q : ℝ) := by linarith [hβ.1]
        have hge : 1 ≤ N / K₀ * (β + 1 - (r : ℝ) / (q : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hpos hNK_pos.le
          have hcancel : N / K₀ * (K₀ / N) = 1 := by field_simp [hN.ne', hK₀.ne']
          linarith
        exact hge.trans (le_abs_self _)
      have hzeroR : hatFunc (N / K₀ * (β - (r : ℝ) / (q : ℝ))) = 0 := by
        refine hatFunc_eq_zero_of_one_le ?_
        have hrq_ge : 1 / (q : ℝ) ≤ (r : ℝ) / (q : ℝ) := by
          rw [div_le_div_iff_of_pos_right hq_pos]; exact_mod_cast hr_ge1
        have hneg : β - (r : ℝ) / (q : ℝ) ≤ -(K₀ / N) := by linarith [hβ.2]
        have hle : N / K₀ * (β - (r : ℝ) / (q : ℝ)) ≤ -1 := by
          have := mul_le_mul_of_nonneg_left hneg hNK_pos.le
          have hcancel : N / K₀ * (-(K₀ / N)) = -1 := by field_simp [hN.ne', hK₀.ne']
          linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [hzeroL, hzeroR]
  dsimp only [fareySpike]
  congr 1
  exact Finset.sum_congr rfl fun q hq ↦ Finset.sum_congr rfl fun r hr ↦ h1 q hq r hr

/-- **Concrete Three-Regime Minor-Arc $L^2$ Bound for `bilinearExpSum`**:
for `2 ≤ Q₀ ≤ X ≤ M`, `0 < N`, `0 < K₀`, `2 * K₀ * Q₀ ^ 2 ≤ N`, and `1 / M + K₀ / N ≤ 1 / Q₀`,
bounds `∫_0^1 ‖1 - fareySpike Q₀ N K₀ θ‖^2 * ‖bilinearExpSum v₀ Ω X θ‖^2 dθ` by the sum of the
three Dirichlet–Farey minor-arc regimes (`1 ≤ q < Q₀`, `Q₀ ≤ q < X`, and `X ≤ q ≤ M`), with
`‖1 - fareySpike‖ ≤ 1` eliminated on the medium and high regimes `q ≥ Q₀`. -/
theorem bilinear_minorArc_L2_le_three_regime
    (v₀ : Fin 4 → ℤ) (Ω : Finset (Matrix (Fin 4) (Fin 4) ℤ))
    {Q₀ X M : ℕ} {N K₀ : ℝ}
    (hQ₀ : 2 ≤ Q₀) (hQ₀X : Q₀ ≤ X) (hXM : X ≤ M)
    (hN : 0 < N) (hK₀ : 0 < K₀) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hsep : 1 / (M : ℝ) + K₀ / N ≤ 1 / (Q₀ : ℝ)) :
    let T := fareySpike Q₀ N K₀
    let Rhat := bilinearExpSum v₀ Ω X
    ∫ θ in (0 : ℝ)..1, ‖1 - T θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 ≤
      (∑ q ∈ Finset.Ico 1 Q₀,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖1 - T ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 * ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) +
      (∑ q ∈ Finset.Ico Q₀ X,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) +
      (∑ q ∈ Finset.Icc X M,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
            ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) := by
  intro T Rhat
  let F : ℝ → ℝ := fun θ ↦ ‖1 - T θ‖ ^ 2 * ‖Rhat θ‖ ^ 2
  have hF_cont : Continuous F := by
    dsimp only [F, T, Rhat]
    exact ((continuous_const.sub (fareySpike_continuous Q₀ N K₀)).norm.pow 2).mul
      ((bilinearExpSum_continuous v₀ Ω X).norm.pow 2)
  have hF_nn : ∀ θ, 0 ≤ F θ := fun θ ↦ by dsimp only [F]; positivity
  have hM2 : 2 ≤ M := by omega
  have hwrap : ∀ β ∈ Set.Icc (-(1 / (M : ℝ))) 0, F (β + 1) = F β := by
    intro β hβ
    dsimp only [F, T, Rhat]
    rw [fareySpike_wrap_eq hQ₀ hN hK₀ hM2 hsep hβ, bilinearExpSum_periodic]
  have h3 := intervalIntegral_le_three_regime_farey_sum (by omega : 1 ≤ Q₀) hQ₀X hXM hM2
    F hF_cont hF_nn hwrap
  have h1T_le : ∀ θ : ℝ, ‖1 - T θ‖ ^ 2 * ‖Rhat θ‖ ^ 2 ≤ ‖Rhat θ‖ ^ 2 := by
    intro θ
    have hnorm : ‖1 - T θ‖ ≤ 1 := one_sub_fareySpike_norm_le_one hQ₀ hN hK₀ hdisj
    have hsq : ‖1 - T θ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (1 - T θ)]
    calc ‖1 - T θ‖ ^ 2 * ‖Rhat θ‖ ^ 2
        ≤ 1 * ‖Rhat θ‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = ‖Rhat θ‖ ^ 2 := one_mul _
  have hR2_cont : Continuous (fun θ ↦ ‖Rhat θ‖ ^ 2) :=
    (bilinearExpSum_continuous v₀ Ω X).norm.pow 2
  have hint_le : ∀ q r : ℕ,
      ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
        F ((r : ℝ) / (q : ℝ) + β) ≤
      ∫ β in (-(1 / ((q : ℝ) * (M : ℝ))))..(1 / ((q : ℝ) * (M : ℝ))),
        ‖Rhat ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
    intro q r
    have hlo : -(1 / ((q : ℝ) * (M : ℝ))) ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
      have : 0 ≤ 1 / ((q : ℝ) * (M : ℝ)) := by positivity
      linarith
    refine intervalIntegral.integral_mono_on hlo
      ((hF_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hR2_cont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      (fun β _ ↦ h1T_le _)
  refine h3.trans ?_
  gcongr with q _ r _
  · exact hint_le q r
  · exact hint_le q r

end Papers.arxiv_1205_4416
