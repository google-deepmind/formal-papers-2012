/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ExponentialSumsSection5
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8–9 Exponential Sum Discriminant Bounds & Squarefull Convergence

Foundational bounds on `expSumQuad` and `pairExpSum` for arbitrary moduli `q ≥ 1`:
1. `expSumQuad_swap` & `expSumQuad_shear`: exact `GL₂(ℤ)` invariance of `expSumQuad`.
2. `norm_expSumQuad_prime_pow_le` & `norm_expSumQuad_disc_le`: sharp 2-variable Weyl-squaring
   discriminant bound `‖expSumQuad A B C q r n m‖ ≤ 2 * √(gcd(a^2, q)) / q` for ALL `q ≥ 1`,
   `gcd(r, q) = 1`, `gcd(A, B, C, q) = 1`, `A C - B^2 = a^2` (with constant `1` if `Odd q`).
3. `pairExpSum_trivial_disc_le`: `‖pairExpSum q q ...‖ ≤ 4 * √((a^2, q)((a')^2, q)) / q`.
4. `exists_odd_squarefree_mul_squarefull`, `squarefull_repr_two_mul_sq_cube`, and
   `squarefull_sum_inv_rpow_le`: uniform bound `∑_{q ≤ B, odd-squarefull} q^(-3/4) ≤ 32`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-! ### 1. `GL₂(ℤ)` Invariance of `expSumQuad` -/

private lemma zmod_stdAddChar_apply_eq {q : ℕ} [NeZero q] (z : ZMod q) :
    ZMod.stdAddChar z =
      Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (q : ℂ)) := by
  have hz : z = ((z.val : ℤ) : ZMod q) := by simp
  conv_lhs => rw [hz]
  rw [ZMod.stdAddChar_coe]
  simp

private lemma expSumQuad_eq_zmod (A B C : ℤ) {q : ℕ} [NeZero q] (r n m : ℤ) :
    expSumQuad A B C q r n m =
      (1 / (q : ℂ) ^ 2) * ∑ k : ZMod q, ∑ ℓ : ZMod q,
        ZMod.stdAddChar ((r : ZMod q) * ((A : ZMod q) * k ^ 2 + 2 * (B : ZMod q) * k * ℓ +
          (C : ZMod q) * ℓ ^ 2) + (n : ZMod q) * k + (m : ZMod q) * ℓ) := by
  unfold expSumQuad
  congr 1
  have hbij : ∀ f : ZMod q → ℂ,
      ∑ x ∈ Finset.range q, f (x : ZMod q) = ∑ k : ZMod q, f k := by
    intro f
    refine Finset.sum_bij (fun x _ ↦ (x : ZMod q)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 : x₁ < q := Finset.mem_range.mp hx₁
      have h2 : x₂ < q := Finset.mem_range.mp hx₂
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · intro k _
      exact ⟨k.val, Finset.mem_range.mpr k.val_lt, ZMod.natCast_zmod_val k⟩
    · intro _ _; rfl
  have hinner : ∀ x ∈ Finset.range q,
      (∑ y ∈ Finset.range q,
        addCharMod q (r * (A * (x : ℤ) ^ 2 + 2 * B * (x : ℤ) * (y : ℤ) + C * (y : ℤ) ^ 2) +
          n * (x : ℤ) + m * (y : ℤ))) =
      ∑ ℓ : ZMod q,
        ZMod.stdAddChar ((r : ZMod q) * ((A : ZMod q) * (x : ZMod q) ^ 2 +
          2 * (B : ZMod q) * (x : ZMod q) * ℓ + (C : ZMod q) * ℓ ^ 2) +
          (n : ZMod q) * (x : ZMod q) + (m : ZMod q) * ℓ) := by
    intro x _
    rw [← hbij]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [addCharMod_eq_stdAddChar]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hinner]
  exact hbij (fun k ↦ ∑ ℓ : ZMod q,
    ZMod.stdAddChar ((r : ZMod q) * ((A : ZMod q) * k ^ 2 +
      2 * (B : ZMod q) * k * ℓ + (C : ZMod q) * ℓ ^ 2) +
      (n : ZMod q) * k + (m : ZMod q) * ℓ))

/-- Swapping `(x, y) ↦ (y, x)` swaps `(A, C)` and `(n, m)` in `expSumQuad`. -/
theorem expSumQuad_swap (A B C : ℤ) {q : ℕ} [NeZero q] (r n m : ℤ) :
    expSumQuad A B C q r n m = expSumQuad C B A q r m n := by
  rw [expSumQuad_eq_zmod, expSumQuad_eq_zmod]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  congr 1; ring

/-- Shearing `(x, y) ↦ (x + y, y)` replaces `(A, B, C; n, m)` with
`(A, A + B, A + 2 B + C; n, n + m)` in `expSumQuad`. -/
theorem expSumQuad_shear (A B C : ℤ) {q : ℕ} [NeZero q] (r n m : ℤ) :
    expSumQuad A B C q r n m = expSumQuad A (A + B) (A + 2 * B + C) q r n (n + m) := by
  rw [expSumQuad_eq_zmod, expSumQuad_eq_zmod]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let σ : ZMod q ≃ ZMod q := Equiv.addRight ℓ
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ZMod.stdAddChar ((r : ZMod q) * ((A : ZMod q) * (k + ℓ) ^ 2 +
      2 * (B : ZMod q) * (k + ℓ) * ℓ + (C : ZMod q) * ℓ ^ 2) +
      (n : ZMod q) * (k + ℓ) + (m : ZMod q) * ℓ) = _
  congr 1; push_cast; ring

/-! ### 2. Sharp Discriminant Bound for `expSumQuad` at Prime Powers and All `q ≥ 1` -/

private lemma zmod_stdAddChar_sum_eq_zero_of_ne {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ∑ x : ZMod q, ZMod.stdAddChar (a * x) = 0 := by
  have h1 : ZMod.stdAddChar a ≠ 1 := by
    intro heq
    apply ha
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
    rw [zmod_stdAddChar_apply_eq, Complex.exp_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hval : (a.val : ℤ) = k * (q : ℤ) := by
      have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
      have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmulC : (2 * (Real.pi : ℂ) * Complex.I) * (a.val : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) * (q : ℂ)) := by
        have hk' := congrArg (· * (q : ℂ)) hk
        simp only [div_mul_cancel₀ _ hq_ne] at hk'
        linear_combination hk'
      have hC : (a.val : ℂ) = (k : ℂ) * (q : ℂ) := mul_left_cancel₀ h2pi_ne hmulC
      exact_mod_cast hC
    have hlt : a.val < q := a.val_lt
    have hk0 : k = 0 := by nlinarith
    subst hk0
    have ha0 : a.val = 0 := by omega
    exact (ZMod.val_eq_zero a).mp ha0
  have hshift : ZMod.stdAddChar a * ∑ x : ZMod q, ZMod.stdAddChar (a * x) =
      ∑ x : ZMod q, ZMod.stdAddChar (a * x) := by
    rw [Finset.mul_sum]
    have hrew : ∀ x : ZMod q, ZMod.stdAddChar a * ZMod.stdAddChar (a * x) =
        ZMod.stdAddChar (a * (x + 1)) := fun x ↦ by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [hrew]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun x ↦ ZMod.stdAddChar (a * x))
  have hsub : (ZMod.stdAddChar a - 1) * ∑ x : ZMod q, ZMod.stdAddChar (a * x) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr h1)

/-- Weyl squaring kernel bound for `expSumQuad`:
`‖expSumQuad A B C q r n m‖^2` is at most `(1 / q^2)` times the kernel size. -/
private lemma norm_expSumQuad_sq_le_kernel (A B C : ℤ) {q : ℕ} [NeZero q] (r n m : ℤ) :
    ‖expSumQuad A B C q r n m‖ ^ 2 ≤
      (1 / (q : ℝ) ^ 2) *
        ((((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun h ↦
          2 * (r : ZMod q) * ((A : ZMod q) * h.1 + (B : ZMod q) * h.2) = 0 ∧
          2 * (r : ZMod q) * ((B : ZMod q) * h.1 + (C : ZMod q) * h.2) = 0)).card : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  let F : ZMod q × ZMod q → ℂ := fun p ↦
    ZMod.stdAddChar ((r : ZMod q) * ((A : ZMod q) * p.1 ^ 2 + 2 * (B : ZMod q) * p.1 * p.2 +
      (C : ZMod q) * p.2 ^ 2) + (n : ZMod q) * p.1 + (m : ZMod q) * p.2)
  have hS : expSumQuad A B C q r n m = (1 / (q : ℂ) ^ 2) * ∑ p : ZMod q × ZMod q, F p := by
    rw [expSumQuad_eq_zmod, Fintype.sum_prod_type]
  have hnorm_sq : (‖∑ p : ZMod q × ZMod q, F p‖ ^ 2 : ℂ) =
      ∑ h : ZMod q × ZMod q, ∑ p : ZMod q × ZMod q,
        F (p.1 + h.1, p.2 + h.2) * starRingEnd ℂ (F p) := by
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner_shift : ∀ p : ZMod q × ZMod q,
        ∑ y : ZMod q × ZMod q, F y * starRingEnd ℂ (F p) =
          ∑ h : ZMod q × ZMod q, F (p.1 + h.1, p.2 + h.2) * starRingEnd ℂ (F p) := by
      intro p
      let σ : ZMod q × ZMod q ≃ ZMod q × ZMod q :=
        (Equiv.addLeft p.1).prodCongr (Equiv.addLeft p.2)
      rw [← Equiv.sum_comp σ]
      rfl
    simp_rw [hinner_shift]
    rw [Finset.sum_comm]
  have hinner : ∀ h : ZMod q × ZMod q,
      ‖∑ p : ZMod q × ZMod q, F (p.1 + h.1, p.2 + h.2) * starRingEnd ℂ (F p)‖ ≤
        if 2 * (r : ZMod q) * ((A : ZMod q) * h.1 + (B : ZMod q) * h.2) = 0 ∧
           2 * (r : ZMod q) * ((B : ZMod q) * h.1 + (C : ZMod q) * h.2) = 0 then
          (q : ℝ) ^ 2
        else 0 := by
    intro h
    set c₁ : ZMod q := 2 * (r : ZMod q) * ((A : ZMod q) * h.1 + (B : ZMod q) * h.2)
    set c₂ : ZMod q := 2 * (r : ZMod q) * ((B : ZMod q) * h.1 + (C : ZMod q) * h.2)
    set c₀ : ZMod q := (r : ZMod q) * ((A : ZMod q) * h.1 ^ 2 + 2 * (B : ZMod q) * h.1 * h.2 +
      (C : ZMod q) * h.2 ^ 2) + (n : ZMod q) * h.1 + (m : ZMod q) * h.2
    have hprod_eq : ∀ p : ZMod q × ZMod q,
        F (p.1 + h.1, p.2 + h.2) * starRingEnd ℂ (F p) =
          ZMod.stdAddChar c₀ * (ZMod.stdAddChar (c₁ * p.1) * ZMod.stdAddChar (c₂ * p.2)) := by
      intro p
      dsimp only [F]
      have hconj : ∀ z : ZMod q, starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
        intro z
        rw [zmod_stdAddChar_apply_eq, zmod_stdAddChar_apply_eq, ← Complex.exp_conj]
        have hst : starRingEnd ℂ (2 * Real.pi * Complex.I * (z.val : ℂ) / (q : ℂ)) =
            -(2 * Real.pi * Complex.I * (z.val : ℂ) / (q : ℂ)) := by
          simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            Complex.conj_natCast]
          ring
        rw [hst, Complex.exp_eq_exp_iff_exists_int]
        have hmod : ((-z).val : ℤ) + (z.val : ℤ) ≡ 0 [ZMOD (q : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]; simp
        obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp hmod
        refine ⟨-k, ?_⟩
        have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
        have hrealC : ((-z).val : ℂ) + (z.val : ℂ) = (q : ℂ) * (k : ℂ) := by exact_mod_cast hk
        field_simp [hqne]
        push_cast
        linear_combination -hrealC
      rw [hconj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1; dsimp only [c₀, c₁, c₂]; ring
    simp_rw [hprod_eq]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    split_ifs with h0
    · rw [h0.1, h0.2]
      simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one]
      rw [norm_mul, norm_mul, zmod_stdAddChar_apply_eq]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (c₀.val : ℂ) / (q : ℂ) =
          (((2 * Real.pi * (c₀.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_natCast]
      ring_nf; exact le_rfl
    · push Not at h0
      by_cases hc1 : c₁ = 0
      · have hc2 : c₂ ≠ 0 := h0 hc1
        rw [zmod_stdAddChar_sum_eq_zero_of_ne hc2, mul_zero, mul_zero, norm_zero]
      · rw [zmod_stdAddChar_sum_eq_zero_of_ne hc1, zero_mul, mul_zero, norm_zero]
  have hsum_le : ‖∑ p : ZMod q × ZMod q, F p‖ ^ 2 ≤
      (q : ℝ) ^ 2 *
        ((((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun h ↦
          2 * (r : ZMod q) * ((A : ZMod q) * h.1 + (B : ZMod q) * h.2) = 0 ∧
          2 * (r : ZMod q) * ((B : ZMod q) * h.1 + (C : ZMod q) * h.2) = 0)).card : ℝ)) := by
    have h1 : ‖∑ p : ZMod q × ZMod q, F p‖ ^ 2 =
        ‖(‖∑ p : ZMod q × ZMod q, F p‖ ^ 2 : ℂ)‖ := by
      rw [Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [h1, hnorm_sq]
    calc ‖∑ h : ZMod q × ZMod q, ∑ p : ZMod q × ZMod q,
            F (p.1 + h.1, p.2 + h.2) * starRingEnd ℂ (F p)‖
        ≤ ∑ h : ZMod q × ZMod q,
            ‖∑ p : ZMod q × ZMod q, F (p.1 + h.1, p.2 + h.2) * starRingEnd ℂ (F p)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h : ZMod q × ZMod q,
            if 2 * (r : ZMod q) * ((A : ZMod q) * h.1 + (B : ZMod q) * h.2) = 0 ∧
               2 * (r : ZMod q) * ((B : ZMod q) * h.1 + (C : ZMod q) * h.2) = 0 then
              (q : ℝ) ^ 2
            else 0 := Finset.sum_le_sum fun h _ ↦ hinner h
      _ = (q : ℝ) ^ 2 *
            ((((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun h ↦
              2 * (r : ZMod q) * ((A : ZMod q) * h.1 + (B : ZMod q) * h.2) = 0 ∧
              2 * (r : ZMod q) * ((B : ZMod q) * h.1 + (C : ZMod q) * h.2) = 0)).card : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hS, norm_mul, mul_pow]
  have h1q : ‖(1 / (q : ℂ) ^ 2)‖ ^ 2 = 1 / (q : ℝ) ^ 4 := by
    rw [norm_div, norm_one, norm_pow, Complex.norm_natCast, div_pow, one_pow, ← pow_mul]
  rw [h1q]
  calc (1 / (q : ℝ) ^ 4) * ‖∑ p : ZMod q × ZMod q, F p‖ ^ 2
      ≤ (1 / (q : ℝ) ^ 4) * ((q : ℝ) ^ 2 *
          ((((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun h ↦
            2 * (r : ZMod q) * ((A : ZMod q) * h.1 + (B : ZMod q) * h.2) = 0 ∧
            2 * (r : ZMod q) * ((B : ZMod q) * h.1 + (C : ZMod q) * h.2) = 0)).card : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 / (q : ℝ) ^ 2) *
          ((((Finset.univ : Finset (ZMod q × ZMod q)).filter (fun h ↦
            2 * (r : ZMod q) * ((A : ZMod q) * h.1 + (B : ZMod q) * h.2) = 0 ∧
            2 * (r : ZMod q) * ((B : ZMod q) * h.1 + (C : ZMod q) * h.2) = 0)).card : ℝ)) := by
        field_simp

/-- Counts solutions `x ∈ ZMod m` to `(c : ZMod m) * x = b`: at most `Nat.gcd c.natAbs m`. -/
private lemma card_zmod_mul_eq_le {m : ℕ} [NeZero m] (c : ℤ) (b : ZMod m) :
    ((Finset.univ : Finset (ZMod m)).filter (fun x ↦ (c : ZMod m) * x = b)).card ≤
      Nat.gcd c.natAbs m := by
  set S := (Finset.univ : Finset (ZMod m)).filter (fun x ↦ (c : ZMod m) * x = b)
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' : (c : ZMod m) * x₀ = b := (Finset.mem_filter.mp hx₀).2
    let K := (Finset.univ : Finset (ZMod m)).filter (fun y ↦ (c : ZMod m) * y = 0)
    have hcard_le : S.card ≤ K.card := by
      have hinj : Set.InjOn (fun x : ZMod m ↦ x - x₀) (S : Set (ZMod m)) :=
        fun x _ y _ h ↦ sub_left_inj.mp h
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun y hy ↦ ?_
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hx' : (c : ZMod m) * x = b := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [mul_sub, hx', hx₀', sub_self]
    set g := Nat.gcd c.natAbs m
    have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
      intro h0; exact NeZero.ne m (Nat.gcd_eq_zero_iff.mp h0).2)
    set m' := m / g
    have hm'_pos : 0 < m' :=
      Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_right _ _)) hg_pos
    have hK_le : K.card ≤ g := by
      let f : ZMod m → ℕ := fun y ↦ y.val / m'
      have hinj : Set.InjOn f (K : Set (ZMod m)) := by
        intro y₁ hy₁ y₂ hy₂ hEq
        have h1 : (c : ZMod m) * y₁ = 0 := (Finset.mem_filter.mp hy₁).2
        have h2 : (c : ZMod m) * y₂ = 0 := (Finset.mem_filter.mp hy₂).2
        have hdvd : ∀ y : ZMod m, (c : ZMod m) * y = 0 → m' ∣ y.val := by
          intro y hy
          have hZ : (m : ℤ) ∣ c * (y.val : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simpa [ZMod.natCast_zmod_val] using hy
          have hN : m ∣ c.natAbs * y.val := by
            have h1 := Int.natAbs_dvd_natAbs.mpr hZ
            rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
            exact h1
          have hmul : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right c.natAbs m)
          have hc_mul : g * (c.natAbs / g) = c.natAbs :=
            Nat.mul_div_cancel' (Nat.gcd_dvd_left c.natAbs m)
          have hN' : m' ∣ (c.natAbs / g) * y.val := by
            have hgm : g * m' ∣ g * ((c.natAbs / g) * y.val) := by
              rw [hmul, ← mul_assoc, hc_mul]; exact hN
            exact (Nat.mul_dvd_mul_iff_left hg_pos).mp hgm
          have hcop : Nat.Coprime m' (c.natAbs / g) :=
            (Nat.coprime_div_gcd_div_gcd hg_pos).symm
          exact hcop.dvd_of_dvd_mul_left hN'
        have hd1 := hdvd y₁ h1
        have hd2 := hdvd y₂ h2
        have hval : y₁.val = y₂.val := by
          dsimp only [f] at hEq
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hEq]
        exact ZMod.val_injective m hval
      have hsub : K.image f ⊆ Finset.range g := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨y, _, rfl⟩ := hk
        rw [Finset.mem_range]
        have hmul : m' * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right c.natAbs m)
        exact Nat.div_lt_of_lt_mul (by rw [hmul]; exact y.val_lt)
      calc K.card = (K.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range g).card := Finset.card_le_card hsub
        _ = g := Finset.card_range g
    exact hcard_le.trans hK_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma isUnit_intCast_zmod_of_coprime {m : ℕ} (z : ℤ) (h : Nat.Coprime z.natAbs m) :
    IsUnit (z : ZMod m) := by
  have hu : IsUnit ((z.natAbs : ℤ) : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime z.natAbs m).mpr h
  rcases Int.natAbs_eq z with hpos | hneg
  · rw [hpos]; exact hu
  · rw [hneg, Int.cast_neg]; exact hu.neg

/-- Sharp prime-power discriminant bound on `expSumQuad`:
- for any odd prime `p` and `e ≥ 1`, `‖expSumQuad A B C (p^e) r n m‖ ≤ √(gcd(a^2, p^e)) / p^e`;
- for `p = 2` and `e ≥ 1`, `‖expSumQuad A B C (2^e) r n m‖ ≤ 2 * √(gcd(a^2, 2^e)) / 2^e`. -/
theorem norm_expSumQuad_prime_pow_le {A B C a : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2)
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (r n m : ℤ)
    (hr : Nat.Coprime r.natAbs (p ^ e))
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs (p ^ e))) = 1) :
    ‖expSumQuad A B C (p ^ e) r n m‖ ≤
      (if p = 2 then (2 : ℝ) else 1) *
        Real.sqrt (Nat.gcd (a ^ 2).natAbs (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hnot_all : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C) := by
    rintro ⟨hA, hB, hC⟩
    have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
    have h1 : p ∣ Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs (p ^ e))) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hA)
        (Nat.dvd_gcd (Int.natCast_dvd.mp hB) (Nat.dvd_gcd (Int.natCast_dvd.mp hC) hp_pe))
    rw [hprim] at h1
    exact hp.not_dvd_one h1
  have hcore_C : ∀ (A' B' C' n' m' : ℤ), A' * C' - B' ^ 2 = a ^ 2 → ¬ (p : ℤ) ∣ C' →
      ‖expSumQuad A' B' C' (p ^ e) r n' m'‖ ≤
        (if p = 2 then (2 : ℝ) else 1) *
          Real.sqrt (Nat.gcd (a ^ 2).natAbs (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ) := by
    intro A' B' C' n' m' hdisc' hC'
    have hcop_C' : Nat.Coprime C'.natAbs (p ^ e) :=
      ((hp.coprime_iff_not_dvd.mpr fun h ↦ hC' (Int.natCast_dvd.mpr h)).symm).pow_right e
    have hunit_r : IsUnit (r : ZMod (p ^ e)) := isUnit_intCast_zmod_of_coprime r hr
    have hker := norm_expSumQuad_sq_le_kernel A' B' C' (q := p ^ e) r n' m'
    set Kset := (Finset.univ : Finset (ZMod (p ^ e) × ZMod (p ^ e))).filter (fun h ↦
      2 * (r : ZMod (p ^ e)) * ((A' : ZMod (p ^ e)) * h.1 + (B' : ZMod (p ^ e)) * h.2) = 0 ∧
      2 * (r : ZMod (p ^ e)) * ((B' : ZMod (p ^ e)) * h.1 + (C' : ZMod (p ^ e)) * h.2) = 0)
    have hK_card : Kset.card ≤
        (if p = 2 then 4 else 1) * Nat.gcd (a ^ 2).natAbs (p ^ e) := by
      have hcond : ∀ h ∈ Kset,
          ((2 * a ^ 2 : ℤ) : ZMod (p ^ e)) * h.1 = 0 ∧
          ((2 * C' : ℤ) : ZMod (p ^ e)) * h.2 = -((2 * B' : ℤ) : ZMod (p ^ e)) * h.1 := by
        intro h hh
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hh).2
        have h1' : 2 * ((A' : ZMod (p ^ e)) * h.1 + (B' : ZMod (p ^ e)) * h.2) = 0 :=
          hunit_r.mul_right_eq_zero.mp (by linear_combination h1)
        have h2' : 2 * ((B' : ZMod (p ^ e)) * h.1 + (C' : ZMod (p ^ e)) * h.2) = 0 :=
          hunit_r.mul_right_eq_zero.mp (by linear_combination h2)
        have ha2 : ((a ^ 2 : ℤ) : ZMod (p ^ e)) =
            (A' : ZMod (p ^ e)) * (C' : ZMod (p ^ e)) - (B' : ZMod (p ^ e)) ^ 2 := by
          rw [← hdisc']; push_cast; ring
        constructor
        · push_cast
          rw [show ((a : ZMod (p ^ e)) ^ 2) = ((a ^ 2 : ℤ) : ZMod (p ^ e)) by push_cast; rfl, ha2]
          linear_combination (C' : ZMod (p ^ e)) * h1' - (B' : ZMod (p ^ e)) * h2'
        · push_cast; linear_combination h2'
      set H₁ := (Finset.univ : Finset (ZMod (p ^ e))).filter
        (fun h₁ ↦ ((2 * a ^ 2 : ℤ) : ZMod (p ^ e)) * h₁ = 0)
      have hcard_fib : Kset.card ≤
          ∑ h₁ ∈ H₁, ((Finset.univ : Finset (ZMod (p ^ e))).filter
            (fun h₂ ↦ ((2 * C' : ℤ) : ZMod (p ^ e)) * h₂ =
              -((2 * B' : ℤ) : ZMod (p ^ e)) * h₁)).card := by
        rw [← Finset.card_sigma]
        let φ : ZMod (p ^ e) × ZMod (p ^ e) → Σ _ : ZMod (p ^ e), ZMod (p ^ e) :=
          fun h ↦ ⟨h.1, h.2⟩
        have hinj : Set.InjOn φ (Kset : Set (ZMod (p ^ e) × ZMod (p ^ e))) := by
          intro x _ y _ hxy
          have h1 : x.1 = y.1 := congrArg Sigma.fst hxy
          have h2 : x.2 = y.2 := eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
          exact Prod.ext h1 h2
        rw [← Finset.card_image_of_injOn hinj]
        refine Finset.card_le_card fun s hs ↦ ?_
        rw [Finset.mem_image] at hs
        obtain ⟨h, hh, rfl⟩ := hs
        have hc := hcond h hh
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩⟩
      have hH₁_card : H₁.card ≤ Nat.gcd (2 * a ^ 2).natAbs (p ^ e) :=
        card_zmod_mul_eq_le (2 * a ^ 2) 0
      have hH₂_card : ∀ h₁ : ZMod (p ^ e),
          ((Finset.univ : Finset (ZMod (p ^ e))).filter
            (fun h₂ ↦ ((2 * C' : ℤ) : ZMod (p ^ e)) * h₂ =
              -((2 * B' : ℤ) : ZMod (p ^ e)) * h₁)).card ≤
          Nat.gcd (2 * C').natAbs (p ^ e) :=
        fun h₁ ↦ card_zmod_mul_eq_le (2 * C') _
      have hgcd_C : Nat.gcd (2 * C').natAbs (p ^ e) = Nat.gcd 2 (p ^ e) := by
        rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
        exact Nat.Coprime.gcd_mul_right_cancel 2 hcop_C'
      have h2_bound : Nat.gcd 2 (p ^ e) * Nat.gcd (2 * a ^ 2).natAbs (p ^ e) ≤
          (if p = 2 then 4 else 1) * Nat.gcd (a ^ 2).natAbs (p ^ e) := by
        rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
        split_ifs with hp2
        · have h1 : Nat.gcd 2 (p ^ e) ≤ 2 := Nat.gcd_le_left _ (by norm_num)
          have h2 : Nat.gcd (2 * (a ^ 2).natAbs) (p ^ e) ≤ 2 * Nat.gcd (a ^ 2).natAbs (p ^ e) := by
            have hd1 : Nat.gcd (2 * (a ^ 2).natAbs) (p ^ e) ∣
                2 * Nat.gcd (a ^ 2).natAbs (p ^ e) := by
              rw [← Nat.gcd_mul_left]
              exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
                ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ 2))
            exact Nat.le_of_dvd
              (Nat.mul_pos (by norm_num) (Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos e))) hd1
          nlinarith
        · have hcop2 : Nat.Coprime 2 (p ^ e) := by
            have h2p : Nat.Coprime 2 p :=
              (hp.coprime_iff_not_dvd.mpr fun h ↦ by
                have hle := Nat.le_of_dvd (by norm_num) h
                have := hp.two_le; omega).symm
            exact h2p.pow_right e
          rw [hcop2.gcd_eq_one, hcop2.gcd_mul_left_cancel, one_mul]
      calc Kset.card
          ≤ ∑ _h₁ ∈ H₁, Nat.gcd (2 * C').natAbs (p ^ e) :=
            hcard_fib.trans (Finset.sum_le_sum fun h₁ _ ↦ hH₂_card h₁)
        _ = H₁.card * Nat.gcd 2 (p ^ e) := by rw [Finset.sum_const, smul_eq_mul, hgcd_C]
        _ ≤ Nat.gcd (2 * a ^ 2).natAbs (p ^ e) * Nat.gcd 2 (p ^ e) :=
            Nat.mul_le_mul_right _ hH₁_card
        _ = Nat.gcd 2 (p ^ e) * Nat.gcd (2 * a ^ 2).natAbs (p ^ e) := mul_comm _ _
        _ ≤ (if p = 2 then 4 else 1) * Nat.gcd (a ^ 2).natAbs (p ^ e) := h2_bound
    have hK_cardR : (Kset.card : ℝ) ≤
        ((if p = 2 then (2 : ℝ) else 1) ^ 2) * (Nat.gcd (a ^ 2).natAbs (p ^ e) : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hK_card
      push_cast at h
      split_ifs at h ⊢ <;> norm_num at h ⊢ <;> exact h
    have hsq_le : ‖expSumQuad A' B' C' (p ^ e) r n' m'‖ ^ 2 ≤
        ((if p = 2 then (2 : ℝ) else 1) *
          Real.sqrt (Nat.gcd (a ^ 2).natAbs (p ^ e) : ℝ) / ((p ^ e : ℕ) : ℝ)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ‖expSumQuad A' B' C' (p ^ e) r n' m'‖ ^ 2
          ≤ (1 / ((p ^ e : ℕ) : ℝ) ^ 2) * (Kset.card : ℝ) := hker
        _ ≤ (1 / ((p ^ e : ℕ) : ℝ) ^ 2) *
              (((if p = 2 then (2 : ℝ) else 1) ^ 2) * (Nat.gcd (a ^ 2).natAbs (p ^ e) : ℝ)) :=
            mul_le_mul_of_nonneg_left hK_cardR (by positivity)
        _ = (if p = 2 then (2 : ℝ) else 1) ^ 2 * (Nat.gcd (a ^ 2).natAbs (p ^ e) : ℝ) /
              ((p ^ e : ℕ) : ℝ) ^ 2 := by ring
    exact le_of_sq_le_sq hsq_le (by positivity)
  by_cases hC : ¬ (p : ℤ) ∣ C
  · exact hcore_C A B C n m hdisc hC
  · push Not at hC
    by_cases hA : ¬ (p : ℤ) ∣ A
    · rw [expSumQuad_swap]
      exact hcore_C C B A m n (by linarith) hA
    · push Not at hA
      have hB : ¬ (p : ℤ) ∣ B := fun hB ↦ hnot_all ⟨hA, hB, hC⟩
      by_cases hp2 : p = 2
      · subst hp2
        simp only [↓reduceIte]
        have hker := norm_expSumQuad_sq_le_kernel A B C (q := 2 ^ e) r n m
        have hunit_r : IsUnit (r : ZMod (2 ^ e)) := isUnit_intCast_zmod_of_coprime r hr
        have ha2_odd : ¬ (2 : ℤ) ∣ a ^ 2 := by
          intro h2a
          have h2AC : (2 : ℤ) ∣ A * C := dvd_mul_of_dvd_left hA C
          have h2B2 : (2 : ℤ) ∣ B ^ 2 := by
            have : B ^ 2 = A * C - a ^ 2 := by linarith
            rw [this]; exact dvd_sub h2AC h2a
          exact hB ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2B2)
        have hgcd1 : Nat.gcd (a ^ 2).natAbs (2 ^ e) = 1 :=
          ((Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
            ha2_odd (Int.natCast_dvd.mpr h)).symm).pow_right e
        set Kset := (Finset.univ : Finset (ZMod (2 ^ e) × ZMod (2 ^ e))).filter (fun h ↦
          2 * (r : ZMod (2 ^ e)) * ((A : ZMod (2 ^ e)) * h.1 + (B : ZMod (2 ^ e)) * h.2) = 0 ∧
          2 * (r : ZMod (2 ^ e)) * ((B : ZMod (2 ^ e)) * h.1 + (C : ZMod (2 ^ e)) * h.2) = 0)
        have hK_le4 : Kset.card ≤ 4 := by
          set H := (Finset.univ : Finset (ZMod (2 ^ e))).filter
            (fun x ↦ ((2 * a ^ 2 : ℤ) : ZMod (2 ^ e)) * x = 0)
          have hsub : Kset ⊆ H ×ˢ H := by
            intro h hh
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hh).2
            have h1' : 2 * ((A : ZMod (2 ^ e)) * h.1 + (B : ZMod (2 ^ e)) * h.2) = 0 :=
              hunit_r.mul_right_eq_zero.mp (by linear_combination h1)
            have h2' : 2 * ((B : ZMod (2 ^ e)) * h.1 + (C : ZMod (2 ^ e)) * h.2) = 0 :=
              hunit_r.mul_right_eq_zero.mp (by linear_combination h2)
            have ha2 : ((a ^ 2 : ℤ) : ZMod (2 ^ e)) =
                (A : ZMod (2 ^ e)) * (C : ZMod (2 ^ e)) - (B : ZMod (2 ^ e)) ^ 2 := by
              rw [← hdisc]; push_cast; ring
            have hEq1 : ((2 * a ^ 2 : ℤ) : ZMod (2 ^ e)) * h.1 = 0 := by
              push_cast
              rw [show ((a : ZMod (2 ^ e)) ^ 2) = ((a ^ 2 : ℤ) : ZMod (2 ^ e)) by
                    push_cast; rfl, ha2]
              linear_combination (C : ZMod (2 ^ e)) * h1' - (B : ZMod (2 ^ e)) * h2'
            have hEq2 : ((2 * a ^ 2 : ℤ) : ZMod (2 ^ e)) * h.2 = 0 := by
              push_cast
              rw [show ((a : ZMod (2 ^ e)) ^ 2) = ((a ^ 2 : ℤ) : ZMod (2 ^ e)) by
                    push_cast; rfl, ha2]
              linear_combination (A : ZMod (2 ^ e)) * h2' - (B : ZMod (2 ^ e)) * h1'
            exact Finset.mem_product.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq1⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq2⟩⟩
          have hH_le2 : H.card ≤ 2 := by
            have h1 := card_zmod_mul_eq_le (m := 2 ^ e) (2 * a ^ 2) 0
            rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h1
            have h2 : Nat.gcd (2 * (a ^ 2).natAbs) (2 ^ e) = Nat.gcd 2 (2 ^ e) :=
              Nat.Coprime.gcd_mul_right_cancel 2 hgcd1
            have h3 : Nat.gcd 2 (2 ^ e) ≤ 2 := Nat.gcd_le_left _ (by norm_num)
            exact h1.trans (h2 ▸ h3)
          calc Kset.card ≤ (H ×ˢ H).card := Finset.card_le_card hsub
            _ = H.card * H.card := Finset.card_product H H
            _ ≤ 2 * 2 := Nat.mul_le_mul hH_le2 hH_le2
            _ = 4 := by norm_num
        rw [hgcd1]
        simp only [Nat.cast_one, Real.sqrt_one, mul_one]
        have hsq_le : ‖expSumQuad A B C (2 ^ e) r n m‖ ^ 2 ≤
            (2 / ((2 ^ e : ℕ) : ℝ)) ^ 2 := by
          have hK4R : (Kset.card : ℝ) ≤ 4 := by exact_mod_cast hK_le4
          calc ‖expSumQuad A B C (2 ^ e) r n m‖ ^ 2
              ≤ (1 / ((2 ^ e : ℕ) : ℝ) ^ 2) * (Kset.card : ℝ) := hker
            _ ≤ (1 / ((2 ^ e : ℕ) : ℝ) ^ 2) * 4 := mul_le_mul_of_nonneg_left hK4R (by positivity)
            _ = (2 / ((2 ^ e : ℕ) : ℝ)) ^ 2 := by ring
        exact le_of_sq_le_sq hsq_le (by positivity)
      · rw [expSumQuad_shear]
        have hC_new : ¬ (p : ℤ) ∣ (A + 2 * B + C) := by
          intro hdvd
          have h2B : (p : ℤ) ∣ 2 * B := by
            have : 2 * B = (A + 2 * B + C) - A - C := by ring
            rw [this]; exact dvd_sub (dvd_sub hdvd hA) hC
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hpZ.dvd_or_dvd h2B with h2 | hB'
          · have : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
            have := Nat.le_of_dvd (by norm_num) this
            have := hp.two_le; omega
          · exact hB hB'
        have hdisc_new : A * (A + 2 * B + C) - (A + B) ^ 2 = a ^ 2 := by linarith
        exact hcore_C A (A + B) (A + 2 * B + C) n (n + m) hdisc_new hC_new

/-- **General-Modulus Sharp Discriminant Bound on `expSumQuad`**:
for EVERY `q ≥ 1` with `gcd(r, q) = 1`, `gcd(A, B, C, q) = 1`, and `A C - B^2 = a^2`:
$$\|\mathrm{expSumQuad}\ A\ B\ C\ q\ r\ n\ m\| \le 2 \cdot \frac{\sqrt{\gcd(a^2, q)}}{q}.$$
(With constant `1` if `Odd q`.) -/
theorem norm_expSumQuad_disc_le {A B C a : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2)
    {q : ℕ} (hq : 1 ≤ q) (r n m : ℤ)
    (hr : Nat.Coprime r.natAbs q)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q)) = 1) :
    ‖expSumQuad A B C q r n m‖ ≤
      (if Odd q then (1 : ℝ) else 2) *
        Real.sqrt (Nat.gcd (a ^ 2).natAbs q : ℝ) / (q : ℝ) := by
  induction q using Nat.strong_induction_on generalizing r with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      simp only [Nat.odd_iff, Nat.one_mod, ↓reduceIte, Nat.gcd_one_right, Nat.cast_one,
        Real.sqrt_one, mul_one, div_one]
      unfold expSumQuad addCharMod
      simp
    · set p := q.minFac
      have hp : p.Prime := Nat.minFac_prime hq1
      have hpq : p ∣ q := Nat.minFac_dvd q
      set e := q.factorization p
      have he : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩ |> fun h ↦ by
          rwa [← Nat.support_factorization] at h))
      set q₁ := p ^ e
      set q₂ := q / q₁
      have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
      have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) (pow_pos hp.pos e)
      have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_ordCompl hp (show q ≠ 0 by omega)).pow_left e
      have hq₁_ge2 : 2 ≤ q₁ := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hq₂_lt : q₂ < q := by
        rw [hq_eq]; exact lt_mul_of_one_lt_left (by omega) (by omega)
      have : NeZero q₁ := ⟨by positivity⟩
      have : NeZero q₂ := ⟨by omega⟩
      have hmul := expSumQuad_mul_coprime A B C hcop r n m
      rw [← hq_eq] at hmul
      rw [hmul, norm_mul]
      have hr1 : Nat.Coprime (r * (q₂ : ℤ)).natAbs q₁ := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact (hr.coprime_dvd_right (hq_eq ▸ dvd_mul_right q₁ q₂)).mul_left hcop.symm
      have hr2 : Nat.Coprime (r * (q₁ : ℤ)).natAbs q₂ := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact (hr.coprime_dvd_right (hq_eq ▸ dvd_mul_left q₂ q₁)).mul_left hcop
      have hprim1 : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₁)) = 1 :=
        Nat.eq_one_of_dvd_one (hprim ▸ Nat.gcd_dvd_gcd_of_dvd_right _
          (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ hq₁_dvd)))
      have hprim2 : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₂)) = 1 :=
        Nat.eq_one_of_dvd_one (hprim ▸ Nat.gcd_dvd_gcd_of_dvd_right _
          (Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _ (hq_eq ▸ dvd_mul_left q₂ q₁))))
      have hb1 := norm_expSumQuad_prime_pow_le hdisc hp he (r * (q₂ : ℤ)) n m hr1 hprim1
      have hb2 := ih q₂ hq₂_lt hq₂_pos (r * (q₁ : ℤ)) hr2 hprim2
      have hgcd_mul : Nat.gcd (a ^ 2).natAbs q =
          Nat.gcd (a ^ 2).natAbs q₁ * Nat.gcd (a ^ 2).natAbs q₂ := by
        rw [hq_eq, Nat.Coprime.gcd_mul _ hcop]
      have hsqrt_mul : Real.sqrt (Nat.gcd (a ^ 2).natAbs q₁ : ℝ) *
          Real.sqrt (Nat.gcd (a ^ 2).natAbs q₂ : ℝ) =
          Real.sqrt (Nat.gcd (a ^ 2).natAbs q : ℝ) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← hgcd_mul]
      have hconst : (if p = 2 then (2 : ℝ) else 1) * (if Odd q₂ then (1 : ℝ) else 2) ≤
          if Odd q then (1 : ℝ) else 2 := by
        by_cases hp2 : p = 2
        · have hq_even : ¬ Odd q := by
            intro hodd
            have : 2 ∣ q := hp2 ▸ hpq
            rw [Nat.odd_iff] at hodd
            obtain ⟨k, hk⟩ := this; omega
          have hq₂_odd : Odd q₂ := by
            have h2c : Nat.Coprime 2 q₂ :=
              hcop.coprime_dvd_left (hp2 ▸ dvd_pow_self p (by omega))
            rw [Nat.odd_iff]
            by_contra h
            have h2d : 2 ∣ q₂ := by omega
            have := Nat.dvd_gcd (dvd_refl 2) h2d
            rw [h2c.gcd_eq_one] at this; omega
          simp [hp2, hq_even, hq₂_odd]
        · have hodd_iff : Odd q ↔ Odd q₂ := by
            rw [hq_eq, Nat.odd_mul]
            have hp_odd : Odd p := hp.odd_of_ne_two hp2
            exact and_iff_right (hp_odd.pow)
          by_cases ho : Odd q₂
          · simp [hp2, ho, hodd_iff.mpr ho]
          · simp [hp2, ho, show ¬ Odd q from mt hodd_iff.mp ho]
      calc ‖expSumQuad A B C q₁ (r * (q₂ : ℤ)) n m‖ * ‖expSumQuad A B C q₂ (r * (q₁ : ℤ)) n m‖
          ≤ ((if p = 2 then (2 : ℝ) else 1) *
              Real.sqrt (Nat.gcd (a ^ 2).natAbs q₁ : ℝ) / (q₁ : ℝ)) *
            ((if Odd q₂ then (1 : ℝ) else 2) *
              Real.sqrt (Nat.gcd (a ^ 2).natAbs q₂ : ℝ) / (q₂ : ℝ)) :=
            mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
        _ = ((if p = 2 then (2 : ℝ) else 1) * (if Odd q₂ then (1 : ℝ) else 2)) *
              (Real.sqrt (Nat.gcd (a ^ 2).natAbs q₁ : ℝ) *
                Real.sqrt (Nat.gcd (a ^ 2).natAbs q₂ : ℝ)) / ((q₁ : ℝ) * (q₂ : ℝ)) := by ring
        _ = ((if p = 2 then (2 : ℝ) else 1) * (if Odd q₂ then (1 : ℝ) else 2)) *
              Real.sqrt (Nat.gcd (a ^ 2).natAbs q : ℝ) / (q : ℝ) := by
            rw [hsqrt_mul, hq_eq]; push_cast; rfl
        _ ≤ (if Odd q then (1 : ℝ) else 2) *
              Real.sqrt (Nat.gcd (a ^ 2).natAbs q : ℝ) / (q : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg q)
            exact mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)

/-- **Trivial Discriminant Bound on `pairExpSum q q`** for ALL `q ≥ 1`:
$$\|\mathrm{pairExpSum}\ q\ q\| \le
  4 \cdot \frac{\sqrt{\gcd(a^2, q) \cdot \gcd((a')^2, q)}}{q}.$$ -/
theorem pairExpSum_trivial_disc_le
    {A B C a A' B' C' a' : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2) (hdisc' : A' * C' - B' ^ 2 = a' ^ 2)
    {q : ℕ} (hq : 1 ≤ q) (n m n' m' u₀ : ℤ)
    (hu : Nat.Coprime u₀.natAbs q)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q)) = 1)
    (hprim' : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs q)) = 1) :
    ‖pairExpSum q q A B C a A' B' C' a' n m n' m' u₀‖ ≤
      4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q : ℝ) *
        (Nat.gcd (a' ^ 2).natAbs q : ℝ)) / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold pairExpSum
  calc ‖∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q), _‖
      ≤ ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ‖expSumQuad A B C q ((r : ℤ) * u₀) n m *
            starRingEnd ℂ (expSumQuad A' B' C' q ((r : ℤ) * u₀) n' m') *
            addCharMod q ((r : ℤ) * (a' - a))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          (4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q : ℝ) * (Nat.gcd (a' ^ 2).natAbs q : ℝ)) /
            (q : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hcop_r : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
        have hcop_ru : Nat.Coprime ((r : ℤ) * u₀).natAbs q := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact hcop_r.mul_left hu
        have hb1 := norm_expSumQuad_disc_le hdisc hq ((r : ℤ) * u₀) n m hcop_ru hprim
        have hb2 := norm_expSumQuad_disc_le hdisc' hq ((r : ℤ) * u₀) n' m' hcop_ru hprim'
        have hc1 : (if Odd q then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
        have hb1' : ‖expSumQuad A B C q ((r : ℤ) * u₀) n m‖ ≤
            2 * Real.sqrt (Nat.gcd (a ^ 2).natAbs q : ℝ) / (q : ℝ) :=
          hb1.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc1 (Real.sqrt_nonneg _)) hq_pos.le)
        have hb2' : ‖expSumQuad A' B' C' q ((r : ℤ) * u₀) n' m'‖ ≤
            2 * Real.sqrt (Nat.gcd (a' ^ 2).natAbs q : ℝ) / (q : ℝ) :=
          hb2.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc1 (Real.sqrt_nonneg _)) hq_pos.le)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have hadd1 : ‖addCharMod q ((r : ℤ) * (a' - a))‖ = 1 := by
          unfold addCharMod
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * (a' - a) : ℤ) : ℂ) / (q : ℂ) =
              (((2 * Real.pi * (((r : ℤ) * (a' - a) : ℤ) : ℝ) / (q : ℝ)) : ℝ) : ℂ) *
                Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hadd1, mul_one]
        calc ‖expSumQuad A B C q ((r : ℤ) * u₀) n m‖ *
              ‖expSumQuad A' B' C' q ((r : ℤ) * u₀) n' m'‖
            ≤ (2 * Real.sqrt (Nat.gcd (a ^ 2).natAbs q : ℝ) / (q : ℝ)) *
              (2 * Real.sqrt (Nat.gcd (a' ^ 2).natAbs q : ℝ) / (q : ℝ)) :=
              mul_le_mul hb1' hb2' (norm_nonneg _) (by positivity)
          _ = 4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q : ℝ) * (Nat.gcd (a' ^ 2).natAbs q : ℝ)) /
                (q : ℝ) ^ 2 := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    _ ≤ (q : ℝ) * (4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q : ℝ) *
          (Nat.gcd (a' ^ 2).natAbs q : ℝ)) / (q : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((Finset.range q).filter (fun r ↦ Nat.Coprime r q)).card : ℝ) ≤ (q : ℝ) := by
          have := (Finset.card_filter_le (Finset.range q) (fun r ↦ Nat.Coprime r q)).trans
            (by rw [Finset.card_range])
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q : ℝ) *
          (Nat.gcd (a' ^ 2).natAbs q : ℝ)) / (q : ℝ) := by
        field_simp

/-! ### 3. Squarefree × Squarefull Factorization and Uniform Convergence -/

/-- Every positive integer `n` factors as `q_sf * q_sq` with `Nat.Coprime q_sf q_sq`,
`Odd q_sf`, `Squarefree q_sf`, and `q_sq` a product of a power of `2` and a squarefull odd part
(every odd prime dividing `q_sq` divides `q_sq` to at least the second power). -/
theorem exists_odd_squarefree_mul_squarefull {n : ℕ} (hn : 1 ≤ n) :
    ∃ q_sf q_sq : ℕ, n = q_sf * q_sq ∧ 1 ≤ q_sf ∧ 1 ≤ q_sq ∧ Nat.Coprime q_sf q_sq ∧
      Odd q_sf ∧ Squarefree q_sf ∧
      (∀ p ∈ q_sq.primeFactors, p ≠ 2 → p ^ 2 ∣ q_sq) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨1, 1, rfl, le_rfl, le_rfl, Nat.coprime_one_left 1, odd_one, squarefree_one,
        fun p hp _ ↦ absurd hp (by simp)⟩
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      set e := n.factorization p
      have he : 1 ≤ e := Nat.pos_of_ne_zero (by
        have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem)
      set m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hcop_pm : Nat.Coprime (p ^ e) m :=
        (Nat.coprime_ordCompl hp (show n ≠ 0 by omega)).pow_left e
      have hm_lt : m < n := by
        rw [hn_eq]
        have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        exact lt_mul_of_one_lt_left (by omega) (by omega)
      obtain ⟨sf, sq, hm_eq, hsf1, hsq1, hcop_s, hodd_s, hsqf_s, hsqfull_s⟩ := ih m hm_lt hm_pos
      have hcop_p_sf : Nat.Coprime (p ^ e) sf :=
        hcop_pm.coprime_dvd_right (hm_eq ▸ dvd_mul_right sf sq)
      have hcop_p_sq : Nat.Coprime (p ^ e) sq :=
        hcop_pm.coprime_dvd_right (hm_eq ▸ dvd_mul_left sq sf)
      by_cases hcase : p ≠ 2 ∧ e = 1
      · obtain ⟨hp2, he1⟩ := hcase
        have hcop_p_sq' : Nat.Coprime p sq := by simpa [he1] using hcop_p_sq
        have hcop_p_sf' : Nat.Coprime p sf := by simpa [he1] using hcop_p_sf
        refine ⟨p * sf, sq, ?_, by nlinarith [hp.two_le], hsq1, ?_, ?_, ?_, hsqfull_s⟩
        · rw [hn_eq, he1, pow_one, hm_eq]; ring
        · exact hcop_p_sq'.mul_left hcop_s
        · exact (hp.odd_of_ne_two hp2).mul hodd_s
        · rw [Nat.squarefree_mul hcop_p_sf']
          exact ⟨hp.squarefree, hsqf_s⟩
      · refine ⟨sf, p ^ e * sq, ?_, hsf1, Nat.mul_pos (pow_pos hp.pos e) hsq1, ?_,
          hodd_s, hsqf_s, ?_⟩
        · rw [hn_eq, hm_eq]; ring
        · exact hcop_p_sf.symm.mul_right hcop_s
        · intro r hr_mem hr2
          obtain ⟨hr, hrd, _⟩ := Nat.mem_primeFactors.mp hr_mem
          rcases hr.dvd_mul.mp hrd with hrpe | hrsq
          · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrpe)
            subst hrp
            have he2 : 2 ≤ e := by by_contra hlt; exact hcase ⟨hr2, by omega⟩
            exact (pow_dvd_pow p he2).trans (dvd_mul_right _ sq)
          · have hrmem_sq : r ∈ sq.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrsq, by omega⟩
            exact (hsqfull_s r hrmem_sq hr2).trans (dvd_mul_left sq _)

/-- Every positive integer `q_sq` whose odd prime factors all appear with exponent `≥ 2`
can be written as `2^b * x^2 * y^3` with `b ≤ 1`, `1 ≤ x`, `1 ≤ y`. -/
theorem squarefull_repr_two_mul_sq_cube {q_sq : ℕ} (hq : 1 ≤ q_sq)
    (hfull : ∀ p ∈ q_sq.primeFactors, p ≠ 2 → p ^ 2 ∣ q_sq) :
    ∃ (b x y : ℕ), b ≤ 1 ∧ 1 ≤ x ∧ 1 ≤ y ∧ q_sq = 2 ^ b * x ^ 2 * y ^ 3 := by
  induction q_sq using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; exact ⟨0, 1, 1, by omega, le_rfl, le_rfl, by norm_num⟩
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      set e := n.factorization p
      have he : 1 ≤ e := Nat.pos_of_ne_zero (by
        have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
        rwa [← Nat.support_factorization, Finsupp.mem_support_iff] at hmem)
      set m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
      have hcop_pm : Nat.Coprime (p ^ e) m :=
        (Nat.coprime_ordCompl hp (show n ≠ 0 by omega)).pow_left e
      have hm_lt : m < n := by
        rw [hn_eq]; exact lt_mul_of_one_lt_left (by omega)
          (le_trans hp.two_le (Nat.le_self_pow (by omega) p))
      have hm_full : ∀ r ∈ m.primeFactors, r ≠ 2 → r ^ 2 ∣ m := by
        intro r hr_mem hr2
        obtain ⟨hr, hrm, _⟩ := Nat.mem_primeFactors.mp hr_mem
        have hrn_mem : r ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr, hrm.trans (hn_eq ▸ dvd_mul_left m _), by omega⟩
        have hrn : r ^ 2 ∣ n := hfull r hrn_mem hr2
        have hcop_rp : Nat.Coprime (r ^ 2) (p ^ e) :=
          (hcop_pm.symm.coprime_dvd_left hrm).pow_left 2
        rw [hn_eq] at hrn
        exact hcop_rp.dvd_of_dvd_mul_left hrn
      obtain ⟨b, x, y, hb, hx, hy, hm_eq⟩ := ih m hm_lt hm_pos hm_full
      by_cases hp2 : p = 2
      · have hb0 : b = 0 := by
          by_contra hbne
          have hb1 : b = 1 := by omega
          have h2m : 2 ∣ m := by
            rw [hm_eq, hb1, pow_one]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
          have h2p : 2 ∣ p ^ e := by rw [hp2]; exact dvd_pow_self 2 (by omega)
          have := Nat.dvd_gcd h2p h2m
          rw [hcop_pm.gcd_eq_one] at this; omega
        subst hb0
        refine ⟨e % 2, 2 ^ (e / 2) * x, y, Nat.lt_succ_iff.mp (Nat.mod_lt e (by norm_num)),
          Nat.mul_pos (by positivity) hx, hy, ?_⟩
        rw [hn_eq, hp2, hm_eq, pow_zero, one_mul]
        have he_div : e = e % 2 + 2 * (e / 2) := (Nat.mod_add_div e 2).symm
        calc 2 ^ e * (x ^ 2 * y ^ 3)
            = (2 ^ (e % 2) * (2 ^ (e / 2)) ^ 2) * (x ^ 2 * y ^ 3) := by
              rw [← pow_mul, mul_comm (e / 2) 2, ← pow_add, ← he_div]
          _ = 2 ^ (e % 2) * (2 ^ (e / 2) * x) ^ 2 * y ^ 3 := by ring
      · have he2 : 2 ≤ e := by
          have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
          have hp2n : p ^ 2 ∣ n := hfull p hp_mem hp2
          exact (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp hp2n
        by_cases heven : e % 2 = 0
        · refine ⟨b, p ^ (e / 2) * x, y, hb, Nat.mul_pos (pow_pos hp.pos _) hx, hy, ?_⟩
          rw [hn_eq, hm_eq]
          have he_eq : e = 2 * (e / 2) := by omega
          calc p ^ e * (2 ^ b * x ^ 2 * y ^ 3)
              = (p ^ (e / 2)) ^ 2 * (2 ^ b * x ^ 2 * y ^ 3) := by
                rw [← pow_mul, mul_comm (e / 2) 2, ← he_eq]
            _ = 2 ^ b * (p ^ (e / 2) * x) ^ 2 * y ^ 3 := by ring
        · have he3 : 3 ≤ e := by omega
          refine ⟨b, p ^ ((e - 3) / 2) * x, p * y, hb, Nat.mul_pos (pow_pos hp.pos _) hx,
            Nat.mul_pos hp.pos hy, ?_⟩
          rw [hn_eq, hm_eq]
          have he_eq : e = 2 * ((e - 3) / 2) + 3 := by omega
          calc p ^ e * (2 ^ b * x ^ 2 * y ^ 3)
              = ((p ^ ((e - 3) / 2)) ^ 2 * p ^ 3) * (2 ^ b * x ^ 2 * y ^ 3) := by
                rw [← pow_mul, mul_comm ((e - 3) / 2) 2, ← pow_add, ← he_eq]
            _ = 2 ^ b * (p ^ ((e - 3) / 2) * x) ^ 2 * (p * y) ^ 3 := by ring

private lemma sum_inv_rpow_three_halves_le (B : ℕ) :
    ∑ x ∈ Finset.Icc 1 B, ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) ≤ 4 := by
  have hstep : ∀ x : ℕ, 2 ≤ x →
      ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) ≤
        2 * (1 / Real.sqrt ((x - 1 : ℕ) : ℝ) - 1 / Real.sqrt (x : ℝ)) := by
    intro x hx
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hx1_pos : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < x - 1 by omega)
    have hrew : ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) = 1 / ((x : ℝ) * Real.sqrt (x : ℝ)) := by
      rw [← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_mul hx_pos.le]
      have hmul : ((2 : ℕ) : ℝ) * -(3 / 4 : ℝ) = -(3 / 2 : ℝ) := by norm_num
      rw [hmul, Real.rpow_neg hx_pos.le, ← one_div]
      congr 1
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hrew]
    have hdiff : 1 / Real.sqrt ((x - 1 : ℕ) : ℝ) - 1 / Real.sqrt (x : ℝ) =
        1 / (Real.sqrt ((x - 1 : ℕ) : ℝ) * Real.sqrt (x : ℝ) *
          (Real.sqrt (x : ℝ) + Real.sqrt ((x - 1 : ℕ) : ℝ))) := by
      have hsq : Real.sqrt (x : ℝ) ^ 2 - Real.sqrt ((x - 1 : ℕ) : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hx_pos.le, Real.sq_sqrt hx1_pos.le]
        have : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ x by omega), Nat.cast_one]
        linarith
      have hne1 : Real.sqrt ((x - 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hx1_pos).ne'
      have hne2 : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hne3 : Real.sqrt (x : ℝ) + Real.sqrt ((x - 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      linear_combination hsq
    rw [hdiff, mul_one_div]
    have hle_den : Real.sqrt ((x - 1 : ℕ) : ℝ) * Real.sqrt (x : ℝ) *
        (Real.sqrt (x : ℝ) + Real.sqrt ((x - 1 : ℕ) : ℝ)) ≤ 2 * ((x : ℝ) * Real.sqrt (x : ℝ)) := by
      have hsle : Real.sqrt ((x - 1 : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le x 1)
      have hsqx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := Real.mul_self_sqrt hx_pos.le
      have h1 : Real.sqrt ((x - 1 : ℕ) : ℝ) * Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
        calc Real.sqrt ((x - 1 : ℕ) : ℝ) * Real.sqrt (x : ℝ)
            ≤ Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) :=
              mul_le_mul_of_nonneg_right hsle (Real.sqrt_nonneg _)
          _ = (x : ℝ) := hsqx
      have h2 : Real.sqrt (x : ℝ) + Real.sqrt ((x - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (x : ℝ) := by
        linarith
      calc Real.sqrt ((x - 1 : ℕ) : ℝ) * Real.sqrt (x : ℝ) *
            (Real.sqrt (x : ℝ) + Real.sqrt ((x - 1 : ℕ) : ℝ))
          ≤ (x : ℝ) * (2 * Real.sqrt (x : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * ((x : ℝ) * Real.sqrt (x : ℝ)) := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  by_cases hB0 : B = 0
  · subst hB0; simp
  · have hB1 : 1 ≤ B := by omega
    have hsplit : ∑ x ∈ Finset.Icc 1 B, ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) =
        1 + ∑ x ∈ Finset.Icc 2 B, ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) := by
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨le_rfl, hB1⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      simp only [Nat.cast_one, one_pow, Real.one_rpow]
      congr 1
      refine Finset.sum_congr (by ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega)
        fun _ _ ↦ rfl
    rw [hsplit]
    have htele : ∑ x ∈ Finset.Icc 2 B,
        (1 / Real.sqrt ((x - 1 : ℕ) : ℝ) - 1 / Real.sqrt (x : ℝ)) ≤ 1 := by
      by_cases hB2 : B < 2
      · have : Finset.Icc 2 B = ∅ := Finset.Icc_eq_empty (by omega)
        rw [this]; simp
      · push Not at hB2
        have hsum_eq : ∑ x ∈ Finset.Icc 2 B,
            (1 / Real.sqrt ((x - 1 : ℕ) : ℝ) - 1 / Real.sqrt (x : ℝ)) =
            1 / Real.sqrt (1 : ℝ) - 1 / Real.sqrt (B : ℝ) := by
          have hbi : ∑ x ∈ Finset.Icc 2 B,
              (1 / Real.sqrt ((x - 1 : ℕ) : ℝ) - 1 / Real.sqrt (x : ℝ)) =
              ∑ k ∈ Finset.range (B - 1),
                (1 / Real.sqrt ((k + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((k + 1 + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_bij (fun x _ ↦ x - 2) ?_ ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
            · intro x₁ hx₁ x₂ hx₂ h; rw [Finset.mem_Icc] at hx₁ hx₂; omega
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro x hx; rw [Finset.mem_Icc] at hx
              have h1 : x - 2 + 1 = x - 1 := by omega
              have h2 : x - 1 + 1 = x := by omega
              rw [h1, h2]
          rw [hbi]
          have htel := Finset.sum_range_sub'
            (fun k : ℕ ↦ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) (B - 1)
          have hBsub : B - 1 + 1 = B := by omega
          simpa [hBsub] using htel
        rw [hsum_eq, Real.sqrt_one, div_one]
        linarith [show (0 : ℝ) ≤ 1 / Real.sqrt (B : ℝ) by positivity]
    have hsum_step : ∑ x ∈ Finset.Icc 2 B, ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) ≤
        ∑ x ∈ Finset.Icc 2 B,
          2 * (1 / Real.sqrt ((x - 1 : ℕ) : ℝ) - 1 / Real.sqrt (x : ℝ)) :=
      Finset.sum_le_sum fun x hx ↦ hstep x (Finset.mem_Icc.mp hx).1
    rw [← Finset.mul_sum] at hsum_step
    linarith

/-- Uniform convergence of `∑_{q ≤ B, q odd-squarefull} (q : ℝ)^(-(3/4)) ≤ 32`. -/
theorem squarefull_sum_inv_rpow_le (B : ℕ) :
    ∑ q ∈ (Finset.Icc 1 B).filter (fun q ↦
        ∀ p ∈ q.primeFactors, p ≠ 2 → p ^ 2 ∣ q),
      (q : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 32 := by
  set S := (Finset.Icc 1 B).filter (fun q ↦
    ∀ p ∈ q.primeFactors, p ≠ 2 → p ^ 2 ∣ q)
  let g : ℕ × ℕ × ℕ → ℕ := fun t ↦ 2 ^ t.1 * t.2.1 ^ 2 * t.2.2 ^ 3
  have hsub : S ⊆ (Finset.range 2 ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).image g := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqB : q ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hfull := (Finset.mem_filter.mp hq).2
    obtain ⟨b, x, y, hb, hx, hy, hq_eq⟩ := squarefull_repr_two_mul_sq_cube hq1 hfull
    rw [Finset.mem_image]
    refine ⟨(b, x, y), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx, ?_⟩, Finset.mem_Icc.mpr ⟨hy, ?_⟩⟩⟩,
      hq_eq.symm⟩
    · dsimp only
      calc x ≤ x ^ 2 := Nat.le_self_pow (by norm_num) x
        _ ≤ 2 ^ b * x ^ 2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))
        _ ≤ 2 ^ b * x ^ 2 * y ^ 3 :=
            Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
        _ = q := hq_eq.symm
        _ ≤ B := hqB
    · dsimp only
      calc y ≤ y ^ 3 := Nat.le_self_pow (by norm_num) y
        _ ≤ (2 ^ b * x ^ 2) * y ^ 3 :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) (Nat.pow_pos (by omega)))
        _ = q := hq_eq.symm
        _ ≤ B := hqB
  have h1d_32 : ∑ x ∈ Finset.Icc 1 B, ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) ≤ 4 :=
    sum_inv_rpow_three_halves_le B
  have h1d_94 : ∑ y ∈ Finset.Icc 1 B, ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ)) ≤ 4 := by
    refine (Finset.sum_le_sum fun y hy ↦ ?_).trans h1d_32
    have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hy).1
    have hpow_le : (y : ℝ) ^ 2 ≤ (y : ℝ) ^ 3 := by nlinarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hpow_le (by norm_num)
  calc ∑ q ∈ S, (q : ℝ) ^ (-(3 / 4 : ℝ))
      ≤ ∑ q ∈ (Finset.range 2 ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B)).image g,
          (q : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ t ∈ Finset.range 2 ×ˢ (Finset.Icc 1 B ×ˢ Finset.Icc 1 B),
          ((g t : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Finset.sum_image_le_of_nonneg fun _ _ ↦ by positivity
    _ ≤ ∑ _b ∈ Finset.range 2,
          (∑ x ∈ Finset.Icc 1 B, ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ))) *
          (∑ y ∈ Finset.Icc 1 B, ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ))) := by
        rw [Finset.sum_product]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        dsimp only [g]
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
        have h2b : ((2 : ℝ) ^ b) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by norm_num)
        have hnn : 0 ≤ ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) * ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ)) := by
          positivity
        calc ((2 : ℝ) ^ b) ^ (-(3 / 4 : ℝ)) * ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) *
              ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ))
            = ((2 : ℝ) ^ b) ^ (-(3 / 4 : ℝ)) *
                (((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) * ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ))) := by ring
          _ ≤ 1 * (((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) * ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_right h2b hnn
          _ = ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) * ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ)) := one_mul _
    _ ≤ 2 * (4 * 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hnn1 : 0 ≤ ∑ x ∈ Finset.Icc 1 B, ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hnn2 : 0 ≤ ∑ y ∈ Finset.Icc 1 B, ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hprod : (∑ x ∈ Finset.Icc 1 B, ((x : ℝ) ^ 2) ^ (-(3 / 4 : ℝ))) *
            (∑ y ∈ Finset.Icc 1 B, ((y : ℝ) ^ 3) ^ (-(3 / 4 : ℝ))) ≤ 4 * 4 :=
          mul_le_mul h1d_32 h1d_94 hnn2 (by norm_num)
        nlinarith
    _ = 32 := by norm_num

end Papers.arxiv_1205_4416
