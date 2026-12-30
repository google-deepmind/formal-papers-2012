/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section8ExpSumBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8–9 General-Modulus Pair Exponential Sum Bounds (Lemmas 5.7 & 5.9)

Extends `ExponentialSumsSection5.lean` and `Section8ExpSumBounds.lean` to arbitrary moduli `q ≥ 1`:
1. `lemma_5_7_prime_anyC`: odd-prime Lemma 5.7 without `p ∤ C, C'` or `p ∤ a' - a`.
2. `lemma_5_9_prime_anyC`: odd-prime Lemma 5.9 (`a = a'`, `p ∤ a`) via Ramanujan sums.
3. `pairExpSum_general_offdiag_le` & `pairExpSum_general_diag_le`: general-modulus
   `q = q_sf * q_rest` bounds on `pairExpSum q q` via `pairExpSum_mul_coprime`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

private lemma zmod_stdAddChar_apply_eq' {q : ℕ} [NeZero q] (z : ZMod q) :
    ZMod.stdAddChar z =
      Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (q : ℂ)) := by
  have hz : z = ((z.val : ℤ) : ZMod q) := by simp
  conv_lhs => rw [hz]
  rw [ZMod.stdAddChar_coe]
  simp

private lemma zmod_stdAddChar_conj' {q : ℕ} [NeZero q] (z : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  rw [zmod_stdAddChar_apply_eq', zmod_stdAddChar_apply_eq', ← Complex.exp_conj]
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

private lemma zmod_stdAddChar_sum_eq_zero_of_ne' {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ∑ x : ZMod q, ZMod.stdAddChar (a * x) = 0 := by
  have h1 : ZMod.stdAddChar a ≠ 1 := by
    intro heq
    apply ha
    rw [zmod_stdAddChar_apply_eq', Complex.exp_eq_one_iff] at heq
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

/-! ### 1. Odd-Prime Lemmas 5.7 & 5.9 Without `p ∤ C, C'` -/

private lemma pairExpSum_congr_left {p : ℕ}
    (A B C A₁ B₁ C₁ a A' B' C' a' n m n₁ m₁ n' m' u₀ : ℤ)
    (h : ∀ r : ℤ, expSumQuad A B C p r n m = expSumQuad A₁ B₁ C₁ p r n₁ m₁) :
    pairExpSum p p A B C a A' B' C' a' n m n' m' u₀ =
      pairExpSum p p A₁ B₁ C₁ a A' B' C' a' n₁ m₁ n' m' u₀ := by
  unfold pairExpSum
  refine Finset.sum_congr rfl fun r _ ↦ by rw [h]

private lemma pairExpSum_congr_right {p : ℕ}
    (A B C a A' B' C' A₁' B₁' C₁' a' n m n' m' n₁' m₁' u₀ : ℤ)
    (h : ∀ r : ℤ, expSumQuad A' B' C' p r n' m' = expSumQuad A₁' B₁' C₁' p r n₁' m₁') :
    pairExpSum p p A B C a A' B' C' a' n m n' m' u₀ =
      pairExpSum p p A B C a A₁' B₁' C₁' a' n m n₁' m₁' u₀ := by
  unfold pairExpSum
  refine Finset.sum_congr rfl fun r _ ↦ by rw [h]

/-- For an odd prime `p` and primitive `(A, B, C)` (`gcd(A, B, C, p) = 1`), there exists a
`GL₂(ℤ)`-equivalent triple `(A₁, B₁, C₁; n₁, m₁)` with `p ∤ C₁`, the same discriminant
`A₁ C₁ - B₁^2 = A C - B^2`, the same dual form value
`A₁ m₁^2 - 2 B₁ m₁ n₁ + C₁ n₁^2 = A m^2 - 2 B m n + C n^2`, and identical `expSumQuad`. -/
private lemma exists_gl2_equiv_C_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (A B C n m : ℤ) (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs p)) = 1) :
    ∃ A₁ B₁ C₁ n₁ m₁ : ℤ,
      (C₁ : ZMod p) ≠ 0 ∧
      A₁ * C₁ - B₁ ^ 2 = A * C - B ^ 2 ∧
      A₁ * m₁ ^ 2 - 2 * B₁ * m₁ * n₁ + C₁ * n₁ ^ 2 = A * m ^ 2 - 2 * B * m * n + C * n ^ 2 ∧
      ∀ r : ℤ, expSumQuad A B C p r n m = expSumQuad A₁ B₁ C₁ p r n₁ m₁ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases hC : (C : ZMod p) ≠ 0
  · exact ⟨A, B, C, n, m, hC, rfl, rfl, fun _ ↦ rfl⟩
  · push Not at hC
    by_cases hA : (A : ZMod p) ≠ 0
    · exact ⟨C, B, A, m, n, hA, by ring, by ring, fun r ↦ expSumQuad_swap A B C r n m⟩
    · push Not at hA
      have hB : (B : ZMod p) ≠ 0 := by
        intro hB0
        have hdA : (p : ℤ) ∣ A := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA
        have hdB : (p : ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).mp hB0
        have hdC : (p : ℤ) ∣ C := (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp hC
        have h1 : p ∣ Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs p)) :=
          Nat.dvd_gcd (Int.natCast_dvd.mp hdA)
            (Nat.dvd_gcd (Int.natCast_dvd.mp hdB) (Nat.dvd_gcd (Int.natCast_dvd.mp hdC) dvd_rfl))
        rw [hprim] at h1
        exact hp.out.not_dvd_one h1
      have hC_new : ((A + 2 * B + C : ℤ) : ZMod p) ≠ 0 := by
        push_cast; rw [hA, hC, zero_add, add_zero]
        exact mul_ne_zero (two_ne_zero_zmod hp2) hB
      exact ⟨A, A + B, A + 2 * B + C, n, n + m, hC_new, by ring, by ring,
        fun r ↦ expSumQuad_shear A B C r n m⟩

/-- **Lemma 5.7 (Odd Prime, Unrestricted `C, C', a' - a`)**:
for any odd prime `p` with `p ∤ u₀`, primitive forms `(A, B, C)` and `(A', B', C')` with
`A C - B^2 = a^2` and `A' C' - (B')^2 = (a')^2`:
$$\|\mathrm{pairExpSum}\ p\ p\| \le
  2 \cdot \frac{\sqrt{(a^2, p) \cdot ((a')^2, p)} \cdot (a' - a, p)^{1/4}}{p^{5/4}}.$$ -/
theorem lemma_5_7_prime_anyC {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {A B C a A' B' C' a' : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2) (hdisc' : A' * C' - B' ^ 2 = a' ^ 2)
    (n m n' m' u₀ : ℤ) (hu : (u₀ : ZMod p) ≠ 0)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs p)) = 1)
    (hprim' : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs p)) = 1) :
    ‖pairExpSum p p A B C a A' B' C' a' n m n' m' u₀‖ ≤
      2 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) * (Nat.gcd (a' ^ 2).natAbs p : ℝ)) *
        ((Nat.gcd (a' - a).natAbs p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  by_cases ha_diff : ((a' - a : ℤ) : ZMod p) ≠ 0
  · obtain ⟨A₁, B₁, C₁, n₁, m₁, hC₁, hdisc₁, _, heq₁⟩ :=
      exists_gl2_equiv_C_ne_zero hp2 A B C n m hprim
    obtain ⟨A₁', B₁', C₁', n₁', m₁', hC₁', hdisc₁', _, heq₁'⟩ :=
      exists_gl2_equiv_C_ne_zero hp2 A' B' C' n' m' hprim'
    rw [pairExpSum_congr_left A B C A₁ B₁ C₁ a A' B' C' a' n m n₁ m₁ n' m' u₀ heq₁,
        pairExpSum_congr_right A₁ B₁ C₁ a A' B' C' A₁' B₁' C₁' a' n₁ m₁ n' m' n₁' m₁' u₀ heq₁']
    have hdet : ((a : ZMod p) = 0) ↔ (((A₁ * C₁ - B₁ ^ 2 : ℤ) : ZMod p) = 0) := by
      rw [hdisc₁, hdisc]; push_cast; simp
    have hdet' : ((a' : ZMod p) = 0) ↔ (((A₁' * C₁' - B₁' ^ 2 : ℤ) : ZMod p) = 0) := by
      rw [hdisc₁', hdisc']; push_cast; simp
    have h57 := lemma_5_7_prime hp2 A₁ B₁ C₁ a A₁' B₁' C₁' a' n₁ m₁ n₁' m₁' u₀
      hu hC₁ hC₁' ha_diff hdet hdet'
    have hgcd1 : Nat.gcd (a' - a).natAbs p = 1 := by
      have hndvd : ¬ (p : ℤ) ∣ (a' - a) :=
        fun h ↦ ha_diff ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h)
      exact (hp.out.coprime_iff_not_dvd.mpr fun h ↦ hndvd (Int.natCast_dvd.mpr h)).symm
    rw [hgcd1, Nat.cast_one, Real.one_rpow, mul_one, Real.sqrt_eq_rpow]
    exact h57
  · push Not at ha_diff
    have hdvd : p ∣ (a' - a).natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (a' - a) p).mp ha_diff)
    have hgcd_p : Nat.gcd (a' - a).natAbs p = p := Nat.gcd_eq_right hdvd
    have hu_cop : Nat.Coprime u₀.natAbs p :=
      (hp.out.coprime_iff_not_dvd.mpr fun h ↦
        hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u₀ p).mpr (Int.natCast_dvd.mpr h))).symm
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    have htriv : ‖pairExpSum p p A B C a A' B' C' a' n m n' m' u₀‖ ≤
        Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) * (Nat.gcd (a' ^ 2).natAbs p : ℝ)) / (p : ℝ) := by
      unfold pairExpSum
      calc ‖∑ r ∈ (Finset.range p).filter (fun r ↦ Nat.Coprime r p), _‖
          ≤ ∑ r ∈ (Finset.range p).filter (fun r ↦ Nat.Coprime r p),
              ‖expSumQuad A B C p ((r : ℤ) * u₀) n m *
                starRingEnd ℂ (expSumQuad A' B' C' p ((r : ℤ) * u₀) n' m') *
                addCharMod p ((r : ℤ) * (a' - a))‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ (Finset.range p).filter (fun r ↦ Nat.Coprime r p),
              (Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) * (Nat.gcd (a' ^ 2).natAbs p : ℝ)) /
                (p : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hcop_ru : Nat.Coprime ((r : ℤ) * u₀).natAbs p := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              exact (Finset.mem_filter.mp hr).2.mul_left hu_cop
            have hb1 := norm_expSumQuad_disc_le hdisc hp.out.one_le ((r : ℤ) * u₀) n m hcop_ru hprim
            have hb2 :=
              norm_expSumQuad_disc_le hdisc' hp.out.one_le ((r : ℤ) * u₀) n' m' hcop_ru hprim'
            simp only [hodd, ↓reduceIte, one_mul] at hb1 hb2
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hadd1 : ‖addCharMod p ((r : ℤ) * (a' - a))‖ = 1 := by
              unfold addCharMod
              have harg : 2 * (Real.pi : ℂ) * Complex.I *
                  (((r : ℤ) * (a' - a) : ℤ) : ℂ) / (p : ℂ) =
                  (((2 * Real.pi * (((r : ℤ) * (a' - a) : ℤ) : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
                    Complex.I := by push_cast; ring
              rw [harg, Complex.norm_exp_ofReal_mul_I]
            rw [hadd1, mul_one]
            calc ‖expSumQuad A B C p ((r : ℤ) * u₀) n m‖ *
                  ‖expSumQuad A' B' C' p ((r : ℤ) * u₀) n' m'‖
                ≤ (Real.sqrt (Nat.gcd (a ^ 2).natAbs p : ℝ) / (p : ℝ)) *
                  (Real.sqrt (Nat.gcd (a' ^ 2).natAbs p : ℝ) / (p : ℝ)) :=
                  mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
              _ = Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) * (Nat.gcd (a' ^ 2).natAbs p : ℝ)) /
                    (p : ℝ) ^ 2 := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
        _ ≤ (p : ℝ) * (Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) *
              (Nat.gcd (a' ^ 2).natAbs p : ℝ)) / (p : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard :
                (((Finset.range p).filter (fun r ↦ Nat.Coprime r p)).card : ℝ) ≤ (p : ℝ) := by
              have := (Finset.card_filter_le (Finset.range p) (fun r ↦ Nat.Coprime r p)).trans
                (by rw [Finset.card_range])
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) *
              (Nat.gcd (a' ^ 2).natAbs p : ℝ)) / (p : ℝ) := by
            field_simp
    rw [hgcd_p]
    have hpow : (p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(5 / 4 : ℝ)) = 1 / (p : ℝ) := by
      rw [← Real.rpow_add hp_pos]
      have hexp : (1 / 4 : ℝ) + -(5 / 4 : ℝ) = -1 := by norm_num
      rw [hexp, Real.rpow_neg_one, one_div]
    calc ‖pairExpSum p p A B C a A' B' C' a' n m n' m' u₀‖
        ≤ Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) *
            (Nat.gcd (a' ^ 2).natAbs p : ℝ)) / (p : ℝ) := htriv
      _ ≤ 2 * (Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) *
            (Nat.gcd (a' ^ 2).natAbs p : ℝ)) / (p : ℝ)) := by
          linarith [show 0 ≤ Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) *
            (Nat.gcd (a' ^ 2).natAbs p : ℝ)) / (p : ℝ) by positivity]
      _ = 2 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) * (Nat.gcd (a' ^ 2).natAbs p : ℝ)) *
            ((p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [mul_assoc (2 * Real.sqrt _), hpow]; ring

/-- **Lemma 5.9 (Odd Prime, `a = a'`, `p ∤ a`, Unrestricted `C, C'`)**:
for any odd prime `p` with `p ∤ u₀`, `p ∤ a`, and primitive forms `(A, B, C), (A', B', C')` with
`A C - B^2 = a^2 = A' C' - (B')^2`, letting
`Δ := (A m^2 - 2 B m n + C n^2) - (A' (m')^2 - 2 B' m' n' + C' (n')^2)`:
$$\|\mathrm{pairExpSum}\ p\ p\ A\ B\ C\ a\ A'\ B'\ C'\ a\ n\ m\ n'\ m'\ u_0\|
  \le \frac{\gcd(\Delta, p)^{1/4}}{p^{5/4}}.$$ -/
theorem lemma_5_9_prime_anyC {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {A B C a A' B' C' : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2) (hdisc' : A' * C' - B' ^ 2 = a ^ 2)
    (n m n' m' u₀ : ℤ) (hu : (u₀ : ZMod p) ≠ 0) (ha : (a : ZMod p) ≠ 0)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs p)) = 1)
    (hprim' : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs p)) = 1) :
    let Δ : ℤ := (A * m ^ 2 - 2 * B * m * n + C * n ^ 2) -
      (A' * m' ^ 2 - 2 * B' * m' * n' + C' * n' ^ 2)
    ‖pairExpSum p p A B C a A' B' C' a n m n' m' u₀‖ ≤
      ((Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
  intro Δ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  obtain ⟨A₁, B₁, C₁, n₁, m₁, hC₁, hdisc₁, hdual₁, heq₁⟩ :=
    exists_gl2_equiv_C_ne_zero hp2 A B C n m hprim
  obtain ⟨A₁', B₁', C₁', n₁', m₁', hC₁', hdisc₁', hdual₁', heq₁'⟩ :=
    exists_gl2_equiv_C_ne_zero hp2 A' B' C' n' m' hprim'
  rw [pairExpSum_congr_left A B C A₁ B₁ C₁ a A' B' C' a n m n₁ m₁ n' m' u₀ heq₁,
      pairExpSum_congr_right A₁ B₁ C₁ a A' B' C' A₁' B₁' C₁' a n₁ m₁ n' m' n₁' m₁' u₀ heq₁']
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have ha2ne : ((a ^ 2 : ℤ) : ZMod p) ≠ 0 := by push_cast; exact pow_ne_zero 2 ha
  have hquad_eval : ∀ (X Y Z nx mx : ℤ),
      X * Z - Y ^ 2 = a ^ 2 → (Z : ZMod p) ≠ 0 →
      ∃ pref : ℂ, ‖pref‖ ≤ 1 / (p : ℝ) ∧
      ∀ rZ : ZMod p, rZ ≠ 0 →
        expSumQuad X Y Z p ((rZ.val : ℤ) * u₀) nx mx =
          pref * ZMod.stdAddChar (-(((X * mx ^ 2 - 2 * Y * mx * nx + Z * nx ^ 2 : ℤ) : ZMod p) *
            (4 * ((a ^ 2 : ℤ) : ZMod p) * (u₀ : ZMod p))⁻¹) * rZ⁻¹) := by
    intro X Y Z nx mx hdX hZ
    set c₁₀ : ZMod p := (u₀ : ZMod p) * (Z : ZMod p)
    set c₂₀ : ZMod p := (u₀ : ZMod p) * ((a ^ 2 : ℤ) : ZMod p) * (Z : ZMod p)⁻¹
    have hc₁₀ : c₁₀ ≠ 0 := mul_ne_zero hu hZ
    have hc₂₀ : c₂₀ ≠ 0 := mul_ne_zero (mul_ne_zero hu ha2ne) (inv_ne_zero hZ)
    let pref : ℂ := (1 / (p : ℂ) ^ 2) *
      (legendreSym p (c₁₀.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
      (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 * (p : ℂ)
    refine ⟨pref, ?_, ?_⟩
    · dsimp only [pref]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_one, norm_pow,
        Complex.norm_natCast, norm_pow, norm_pow, Complex.norm_I, one_pow, one_pow, mul_one]
      have hl1 := norm_legendreSym_le_one p (c₁₀.val : ℤ)
      have hl2 := norm_legendreSym_le_one p (c₂₀.val : ℤ)
      calc 1 / (p : ℝ) ^ 2 * ‖(legendreSym p (c₁₀.val : ℤ) : ℂ)‖ *
            ‖(legendreSym p (c₂₀.val : ℤ) : ℂ)‖ * (p : ℝ)
          ≤ 1 / (p : ℝ) ^ 2 * 1 * 1 * (p : ℝ) := by gcongr
        _ = 1 / (p : ℝ) := by field_simp
    · intro rZ hrZ
      have hru : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact mul_ne_zero hrZ hu
      have hdetX : ((X * Z - Y ^ 2 : ℤ) : ZMod p) ≠ 0 := by rw [hdX]; exact ha2ne
      have hev := expSumQuad_prime_nondeg hp2 X Y Z ((rZ.val : ℤ) * u₀) nx mx hru hZ hdetX
      have hru_eq : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) = rZ * (u₀ : ZMod p) := by
        rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hdet_eq : ((X * Z - Y ^ 2 : ℤ) : ZMod p) = ((a ^ 2 : ℤ) : ZMod p) := by rw [hdX]
      have hc1_eq : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) * (Z : ZMod p) = rZ * c₁₀ := by
        rw [hru_eq]; dsimp only [c₁₀]; ring
      have hc2_eq : (((rZ.val : ℤ) * u₀ : ℤ) : ZMod p) * ((X * Z - Y ^ 2 : ℤ) : ZMod p) *
          (Z : ZMod p)⁻¹ = rZ * c₂₀ := by
        rw [hru_eq, hdet_eq]; dsimp only [c₂₀]; ring
      have hc1_int : (((rZ * c₁₀).val : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact mul_ne_zero hrZ hc₁₀
      have hc2_int : (((rZ * c₂₀).val : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact mul_ne_zero hrZ hc₂₀
      have hphase : -((mx : ZMod p) ^ 2 * (4 * (rZ * c₁₀))⁻¹) -
          ((nx : ZMod p) - (Y : ZMod p) * (Z : ZMod p)⁻¹ * (mx : ZMod p)) ^ 2 *
            (4 * (rZ * c₂₀))⁻¹ =
          -(((X * mx ^ 2 - 2 * Y * mx * nx + Z * nx ^ 2 : ℤ) : ZMod p) *
            (4 * ((a ^ 2 : ℤ) : ZMod p) * (u₀ : ZMod p))⁻¹) * rZ⁻¹ := by
        have hXZ : (X : ZMod p) * (Z : ZMod p) = (a : ZMod p) ^ 2 + (Y : ZMod p) ^ 2 := by
          have : X * Z = a ^ 2 + Y ^ 2 := by linarith
          have hcast := congrArg (Int.cast (R := ZMod p)) this
          simpa using hcast
        dsimp only [c₁₀, c₂₀]
        push_cast
        have ha2ne' : (a : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 ha
        field_simp [h4ne, hrZ, hu, hZ, ha2ne']
        linear_combination (mx : ZMod p) ^ 2 * hXZ
      dsimp only at hev
      rw [hc1_eq, hc2_eq, hphase, ZMod.quadGaussSum_prime hp2 hc1_int,
        ZMod.quadGaussSum_prime hp2 hc2_int] at hev
      have hleg1 : (legendreSym p ((rZ * c₁₀).val : ℤ) : ℂ) =
          (legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₁₀.val : ℤ) : ℂ) := by
        rw [legendreSym_zmod_mul]; push_cast; rfl
      have hleg2 : (legendreSym p ((rZ * c₂₀).val : ℤ) : ℂ) =
          (legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) := by
        rw [legendreSym_zmod_mul]; push_cast; rfl
      have hsq_sqrt : ((Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) = (p : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le, Complex.ofReal_natCast]
      rw [hev, hleg1, hleg2]
      have hlsq := legendreSym_sq_one_zmod hrZ
      dsimp only [pref]
      calc (1 / (p : ℂ) ^ 2) *
            ZMod.stdAddChar (-(((X * mx ^ 2 - 2 * Y * mx * nx + Z * nx ^ 2 : ℤ) : ZMod p) *
              (4 * ((a ^ 2 : ℤ) : ZMod p) * (u₀ : ZMod p))⁻¹) * rZ⁻¹) *
            ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₁₀.val : ℤ) : ℂ) *
              Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt (p : ℝ) : ℂ)) *
            ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
              Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt (p : ℝ) : ℂ))
          = (1 / (p : ℂ) ^ 2) *
              ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (rZ.val : ℤ) : ℂ)) *
              (legendreSym p (c₁₀.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
              (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 *
              ((Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) *
              ZMod.stdAddChar (-(((X * mx ^ 2 - 2 * Y * mx * nx + Z * nx ^ 2 : ℤ) : ZMod p) *
                (4 * ((a ^ 2 : ℤ) : ZMod p) * (u₀ : ZMod p))⁻¹) * rZ⁻¹) := by ring
        _ = (1 / (p : ℂ) ^ 2) * (legendreSym p (c₁₀.val : ℤ) : ℂ) *
              (legendreSym p (c₂₀.val : ℤ) : ℂ) * (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 * (p : ℂ) *
              ZMod.stdAddChar (-(((X * mx ^ 2 - 2 * Y * mx * nx + Z * nx ^ 2 : ℤ) : ZMod p) *
                (4 * ((a ^ 2 : ℤ) : ZMod p) * (u₀ : ZMod p))⁻¹) * rZ⁻¹) := by
            rw [hlsq, mul_one, hsq_sqrt]
  obtain ⟨pref₁, hpref₁, hev₁⟩ := hquad_eval A₁ B₁ C₁ n₁ m₁ (hdisc₁.trans hdisc) hC₁
  obtain ⟨pref₂, hpref₂, hev₂⟩ := hquad_eval A₁' B₁' C₁' n₁' m₁' (hdisc₁'.trans hdisc') hC₁'
  set α : ZMod p := (Δ : ZMod p) * (4 * ((a ^ 2 : ℤ) : ZMod p) * (u₀ : ZMod p))⁻¹
  have hsum_eq : pairExpSum p p A₁ B₁ C₁ a A₁' B₁' C₁' a n₁ m₁ n₁' m₁' u₀ =
      pref₁ * starRingEnd ℂ pref₂ *
        ∑ rZ ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ZMod.stdAddChar (-α * rZ⁻¹) := by
    unfold pairExpSum
    simp only [sub_self, mul_zero]
    have hadd0 : addCharMod p 0 = 1 := by unfold addCharMod; simp
    simp_rw [hadd0, mul_one]
    have hbij : (∑ r ∈ (Finset.range p).filter (fun r ↦ Nat.Coprime r p),
        expSumQuad A₁ B₁ C₁ p ((r : ℤ) * u₀) n₁ m₁ *
          starRingEnd ℂ (expSumQuad A₁' B₁' C₁' p ((r : ℤ) * u₀) n₁' m₁')) =
        ∑ rZ ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          expSumQuad A₁ B₁ C₁ p ((rZ.val : ℤ) * u₀) n₁ m₁ *
            starRingEnd ℂ (expSumQuad A₁' B₁' C₁' p ((rZ.val : ℤ) * u₀) n₁' m₁') := by
      refine Finset.sum_bij (fun r _ ↦ (r : ZMod p)) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter] at hr ⊢
        refine ⟨Finset.mem_univ _, fun h0 ↦ ?_⟩
        have hd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
        have := Nat.dvd_gcd hd dvd_rfl
        rw [hr.2.gcd_eq_one] at this
        exact hp.out.not_dvd_one this
      · intro r₁ hr₁ r₂ hr₂ hEq
        have h1 : r₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2 : r₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        have := congrArg ZMod.val hEq
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
      · intro rZ hrZ
        have hne : rZ ≠ 0 := (Finset.mem_filter.mp hrZ).2
        refine ⟨rZ.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr rZ.val_lt, ?_⟩,
          ZMod.natCast_zmod_val rZ⟩
        have hndvd : ¬ p ∣ rZ.val := fun hd ↦ hne (by
          rw [← ZMod.natCast_zmod_val rZ]
          exact (ZMod.natCast_eq_zero_iff rZ.val p).mpr hd)
        exact (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
      · intro r hr
        have h1 : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        rw [ZMod.val_natCast_of_lt h1]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun rZ hrZ ↦ ?_
    have hne : rZ ≠ 0 := (Finset.mem_filter.mp hrZ).2
    rw [hev₁ rZ hne, hev₂ rZ hne, map_mul (starRingEnd ℂ), zmod_stdAddChar_conj']
    have hmul_char :
        ZMod.stdAddChar (-(((A₁ * m₁ ^ 2 - 2 * B₁ * m₁ * n₁ + C₁ * n₁ ^ 2 : ℤ) : ZMod p) *
          (4 * ((a ^ 2 : ℤ) : ZMod p) * (u₀ : ZMod p))⁻¹) * rZ⁻¹) *
        ZMod.stdAddChar (-(-(((A₁' * m₁' ^ 2 - 2 * B₁' * m₁' * n₁' + C₁' * n₁' ^ 2 : ℤ) : ZMod p) *
          (4 * ((a ^ 2 : ℤ) : ZMod p) * (u₀ : ZMod p))⁻¹) * rZ⁻¹)) =
        ZMod.stdAddChar (-α * rZ⁻¹) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      rw [hdual₁, hdual₁']
      dsimp only [α, Δ]
      push_cast; ring
    rw [mul_mul_mul_comm, hmul_char]
  have hchar_sum : ‖∑ rZ ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
      ZMod.stdAddChar (-α * rZ⁻¹)‖ ≤ (Nat.gcd Δ.natAbs p : ℝ) := by
    have hinv_eq : (∑ rZ ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
        ZMod.stdAddChar (-α * rZ⁻¹)) =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ZMod.stdAddChar (-α * x) := by
      refine Finset.sum_bij (fun rZ _ ↦ rZ⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro rZ hrZ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_ne_zero (Finset.mem_filter.mp hrZ).2⟩
      · intro x _ y _ hEq; exact inv_injective hEq
      · intro x hx
        exact ⟨x⁻¹, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, inv_ne_zero (Finset.mem_filter.mp hx).2⟩, inv_inv x⟩
    rw [hinv_eq]
    by_cases hα : α = 0
    · have hΔ0 : (Δ : ZMod p) = 0 := by
        dsimp only [α] at hα
        exact (mul_eq_zero.mp hα).resolve_right
          (inv_ne_zero (mul_ne_zero (mul_ne_zero h4ne ha2ne) hu))
      have hdvd : p ∣ Δ.natAbs :=
        Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp hΔ0)
      rw [hα, neg_zero, Nat.gcd_eq_right hdvd]
      simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
      have hle : ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card ≤ p := by
        calc ((Finset.univ : Finset (ZMod p)).filter (· ≠ 0)).card
            ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_filter_le _ _
          _ = p := ZMod.card p
      exact_mod_cast hle
    · have hfull := zmod_stdAddChar_sum_eq_zero_of_ne' (neg_ne_zero.mpr hα)
      have hsplit : (∑ x : ZMod p, ZMod.stdAddChar (-α * x)) =
          ZMod.stdAddChar (-α * 0) +
            ∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ZMod.stdAddChar (-α * x) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        congr 1
        refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
      rw [hfull, mul_zero, AddChar.map_zero_eq_one] at hsplit
      have hval : (∑ x ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0),
          ZMod.stdAddChar (-α * x)) = -1 := by linear_combination -hsplit
      rw [hval, norm_neg, norm_one]
      have hg_pos : 1 ≤ Nat.gcd Δ.natAbs p :=
        Nat.pos_of_ne_zero fun h0 ↦ hp.out.ne_zero (Nat.gcd_eq_zero_iff.mp h0).2
      exact_mod_cast hg_pos
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_conj]
  have hstep1 : ‖pref₁‖ * ‖pref₂‖ *
      ‖∑ rZ ∈ (Finset.univ : Finset (ZMod p)).filter (· ≠ 0), ZMod.stdAddChar (-α * rZ⁻¹)‖ ≤
      (Nat.gcd Δ.natAbs p : ℝ) / (p : ℝ) ^ 2 := by
    calc ‖pref₁‖ * ‖pref₂‖ * ‖∑ rZ ∈ _, _‖
        ≤ (1 / (p : ℝ)) * (1 / (p : ℝ)) * (Nat.gcd Δ.natAbs p : ℝ) :=
          mul_le_mul (mul_le_mul hpref₁ hpref₂ (norm_nonneg _) (by positivity))
            hchar_sum (norm_nonneg _) (by positivity)
      _ = (Nat.gcd Δ.natAbs p : ℝ) / (p : ℝ) ^ 2 := by ring
  have hg_le : (Nat.gcd Δ.natAbs p : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast Nat.gcd_le_right Δ.natAbs hp.out.pos
  have hg_pos : (0 : ℝ) < (Nat.gcd Δ.natAbs p : ℝ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right Δ.natAbs hp.out.pos
  have hstep2 : (Nat.gcd Δ.natAbs p : ℝ) / (p : ℝ) ^ 2 ≤
      ((Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
    have hratio : ((Nat.gcd Δ.natAbs p : ℝ) / (p : ℝ)) ^ (3 / 4 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hp_pos).mpr hg_le) (by norm_num)
    have hg1 : (Nat.gcd Δ.natAbs p : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ) =
        (Nat.gcd Δ.natAbs p : ℝ) := by
      rw [← Real.rpow_add hg_pos]; norm_num
    have hp1 : ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ * (p : ℝ) ^ (-(5 / 4 : ℝ)) = ((p : ℝ) ^ 2)⁻¹ := by
      rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos]
      have hexp : -(3 / 4 : ℝ) + -(5 / 4 : ℝ) = -(2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hp_pos.le, Real.rpow_two]
    have hid : (Nat.gcd Δ.natAbs p : ℝ) / (p : ℝ) ^ 2 =
        ((Nat.gcd Δ.natAbs p : ℝ) / (p : ℝ)) ^ (3 / 4 : ℝ) *
          (((Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (-(5 / 4 : ℝ))) := by
      rw [Real.div_rpow hg_pos.le hp_pos.le, div_eq_mul_inv, div_eq_mul_inv]
      calc (Nat.gcd Δ.natAbs p : ℝ) * ((p : ℝ) ^ 2)⁻¹
          = ((Nat.gcd Δ.natAbs p : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ)) *
              (((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ * (p : ℝ) ^ (-(5 / 4 : ℝ))) := by rw [hg1, hp1]
        _ = (Nat.gcd Δ.natAbs p : ℝ) ^ (3 / 4 : ℝ) * ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ *
              ((Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ) * (p : ℝ) ^ (-(5 / 4 : ℝ))) := by ring
    rw [hid]
    exact (mul_le_mul_of_nonneg_right hratio (by positivity)).trans (by rw [one_mul])
  exact hstep1.trans hstep2

/-! ### 2. General-Modulus Split (`q = q_sf * q_rest`) -/

/-- **General-Modulus Odd-Squarefree × Rest Bound on `pairExpSum q q` (Off-Diagonal)**:
for any coprime factorization `q = q_sf * q_rest` with `q_sf` odd squarefree, `gcd(u₀, q) = 1`,
and primitive forms `(A, B, C), (A', B', C')` with discriminants `a^2, (a')^2`:
$$\|\mathrm{pairExpSum}\ q\ q\| \le
  4 \cdot 2^{\omega(q_{\mathrm{sf}})} \cdot
    \sqrt{(a^2, q) ((a')^2, q)} \cdot (a' - a, q_{\mathrm{sf}})^{1/4} \cdot
    q_{\mathrm{sf}}^{-5/4} \cdot q_{\mathrm{rest}}^{-1}.$$ -/
theorem pairExpSum_general_offdiag_le
    {A B C a A' B' C' a' : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2) (hdisc' : A' * C' - B' ^ 2 = a' ^ 2)
    {q_sf q_rest : ℕ} (hsf_pos : 1 ≤ q_sf) (hsf_odd : Odd q_sf) (hsf : Squarefree q_sf)
    (hrest_pos : 1 ≤ q_rest) (hcop_q : Nat.Coprime q_sf q_rest)
    (n m n' m' u₀ : ℤ)
    (hu : Nat.Coprime u₀.natAbs (q_sf * q_rest))
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs (q_sf * q_rest))) = 1)
    (hprim' : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs (q_sf * q_rest))) = 1) :
    ‖pairExpSum (q_sf * q_rest) (q_sf * q_rest) A B C a A' B' C' a' n m n' m' u₀‖ ≤
      4 * (2 : ℝ) ^ q_sf.primeFactors.card *
        Real.sqrt ((Nat.gcd (a ^ 2).natAbs (q_sf * q_rest) : ℝ) *
          (Nat.gcd (a' ^ 2).natAbs (q_sf * q_rest) : ℝ)) *
        ((Nat.gcd (a' - a).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
        (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) / (q_rest : ℝ) := by
  have : NeZero q_sf := ⟨by omega⟩
  have : NeZero q_rest := ⟨by omega⟩
  rw [pairExpSum_mul_coprime A B C a A' B' C' a' n m n' m' u₀ hcop_q, norm_mul]
  have hsf_bnd : ∀ (m₀ : ℕ) (u' : ℤ), 1 ≤ m₀ → Odd m₀ → Squarefree m₀ →
      Nat.Coprime u'.natAbs m₀ →
      Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs m₀)) = 1 →
      Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs m₀)) = 1 →
      ‖pairExpSum m₀ m₀ A B C a A' B' C' a' n m n' m' u'‖ ≤
        (2 : ℝ) ^ m₀.primeFactors.card *
          Real.sqrt ((Nat.gcd (a ^ 2).natAbs m₀ : ℝ) * (Nat.gcd (a' ^ 2).natAbs m₀ : ℝ)) *
          ((Nat.gcd (a' - a).natAbs m₀ : ℝ) ^ (1 / 4 : ℝ)) * (m₀ : ℝ) ^ (-(5 / 4 : ℝ)) := by
    intro m₀
    induction m₀ using Nat.strong_induction_on with
    | ind m₀ ih =>
      intro u' hm1 hodd hsqf hu' hp1 hp2
      by_cases hm_eq1 : m₀ = 1
      · subst hm_eq1
        simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.gcd_one_right,
          Nat.cast_one, mul_one, Real.sqrt_one, Real.one_rpow]
        unfold pairExpSum
        have hfilt : (Finset.range 1).filter (fun r ↦ Nat.Coprime r 1) = {0} := by decide
        rw [hfilt, Finset.sum_singleton]
        simp only [Nat.cast_zero, zero_mul]
        have he1 : expSumQuad A B C 1 0 n m = 1 := by unfold expSumQuad addCharMod; simp
        have he2 : expSumQuad A' B' C' 1 0 n' m' = 1 := by unfold expSumQuad addCharMod; simp
        have ha1 : addCharMod 1 0 = 1 := by unfold addCharMod; simp
        rw [he1, he2, ha1]; simp
      · set p := m₀.minFac
        have hp : p.Prime := Nat.minFac_prime hm_eq1
        have : Fact p.Prime := ⟨hp⟩
        have hpm : p ∣ m₀ := Nat.minFac_dvd m₀
        have hp2_ne : p ≠ 2 := by
          intro h2
          have h2m : 2 ∣ m₀ := h2 ▸ hpm
          obtain ⟨k, hk⟩ := h2m
          rw [Nat.odd_iff] at hodd; omega
        set m₁ := m₀ / p
        have hm_eq : m₀ = p * m₁ := (Nat.mul_div_cancel' hpm).symm
        have hm₁_pos : 1 ≤ m₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
        have hcop_pm : Nat.Coprime p m₁ := by
          apply hp.coprime_iff_not_dvd.mpr
          intro hpm₁
          have hp2_dvd : p * p ∣ m₀ := by rw [hm_eq]; exact mul_dvd_mul_left p hpm₁
          exact hp.not_isUnit (hsqf p hp2_dvd)
        have hm₁_lt : m₁ < m₀ := by
          rw [hm_eq]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
        have hm₁_odd : Odd m₁ := (Nat.odd_mul.mp (hm_eq ▸ hodd)).2
        have hm₁_sqf : Squarefree m₁ := hsqf.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m₁ p)
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero m₁ := ⟨by omega⟩
        rw [hm_eq, pairExpSum_mul_coprime A B C a A' B' C' a' n m n' m' u' hcop_pm, norm_mul]
        have hu_p : (((m₁ : ℤ) ^ 2 * u' : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hd : p ∣ ((m₁ : ℤ) ^ 2 * u').natAbs :=
            Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hd
          rcases hp.dvd_mul.mp hd with hm1d | hud
          · exact hp.not_dvd_one
              (hcop_pm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (hp.dvd_of_dvd_pow hm1d))
          · have hu_p' : Nat.Coprime u'.natAbs p :=
              hu'.coprime_dvd_right (hm_eq ▸ dvd_mul_right p m₁)
            exact hp.not_dvd_one (hu_p'.gcd_eq_one ▸ Nat.dvd_gcd hud dvd_rfl)
        have hu_m1 : Nat.Coprime ((p : ℤ) ^ 2 * u').natAbs m₁ := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact (hcop_pm.pow_left 2).mul_left (hu'.coprime_dvd_right (hm_eq ▸ dvd_mul_left m₁ p))
        have hp1_p : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs p)) = 1 :=
          Nat.eq_one_of_dvd_one (hp1 ▸ Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ hpm)))
        have hp2_p : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs p)) = 1 :=
          Nat.eq_one_of_dvd_one (hp2 ▸ Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ hpm)))
        have hp1_m1 : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs m₁)) = 1 :=
          Nat.eq_one_of_dvd_one (hp1 ▸ Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _
              (Nat.gcd_dvd_gcd_of_dvd_right _ (hm_eq ▸ dvd_mul_left m₁ p))))
        have hp2_m1 : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs m₁)) = 1 :=
          Nat.eq_one_of_dvd_one (hp2 ▸ Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _
              (Nat.gcd_dvd_gcd_of_dvd_right _ (hm_eq ▸ dvd_mul_left m₁ p))))
        have hb_p := lemma_5_7_prime_anyC hp2_ne hdisc hdisc' n m n' m' ((m₁ : ℤ) ^ 2 * u')
          hu_p hp1_p hp2_p
        have hb_m1 :=
          ih m₁ hm₁_lt ((p : ℤ) ^ 2 * u') hm₁_pos hm₁_odd hm₁_sqf hu_m1 hp1_m1 hp2_m1
        have hpf_card : (p * m₁).primeFactors.card = 1 + m₁.primeFactors.card := by
          rw [hcop_pm.primeFactors_mul, Finset.card_union_of_disjoint]
          · simp [hp.primeFactors]
          · rw [Finset.disjoint_left]
            intro q hq1 hq2
            have hqp : q = p := by simpa [hp.primeFactors] using hq1
            subst hqp
            exact hp.not_dvd_one (hcop_pm.gcd_eq_one ▸
              Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hq2))
        have hmul_b := mul_le_mul hb_p hb_m1 (norm_nonneg _) (by positivity)
        rw [hpf_card, pow_add, pow_one]
        have hgcd_a : Nat.gcd (a ^ 2).natAbs (p * m₁) =
            Nat.gcd (a ^ 2).natAbs p * Nat.gcd (a ^ 2).natAbs m₁ :=
          Nat.Coprime.gcd_mul _ hcop_pm
        have hgcd_a' : Nat.gcd (a' ^ 2).natAbs (p * m₁) =
            Nat.gcd (a' ^ 2).natAbs p * Nat.gcd (a' ^ 2).natAbs m₁ :=
          Nat.Coprime.gcd_mul _ hcop_pm
        have hgcd_d : Nat.gcd (a' - a).natAbs (p * m₁) =
            Nat.gcd (a' - a).natAbs p * Nat.gcd (a' - a).natAbs m₁ :=
          Nat.Coprime.gcd_mul _ hcop_pm
        have hsqrt_m :
            Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) * (Nat.gcd (a' ^ 2).natAbs p : ℝ)) *
            Real.sqrt ((Nat.gcd (a ^ 2).natAbs m₁ : ℝ) * (Nat.gcd (a' ^ 2).natAbs m₁ : ℝ)) =
            Real.sqrt ((Nat.gcd (a ^ 2).natAbs (p * m₁) : ℝ) *
              (Nat.gcd (a' ^ 2).natAbs (p * m₁) : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity), hgcd_a, hgcd_a']
          push_cast; congr 1; ring
        have hrpow_d : ((Nat.gcd (a' - a).natAbs p : ℝ) ^ (1 / 4 : ℝ)) *
            ((Nat.gcd (a' - a).natAbs m₁ : ℝ) ^ (1 / 4 : ℝ)) =
            (Nat.gcd (a' - a).natAbs (p * m₁) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hgcd_d]; push_cast; rfl
        have hrpow_q : ((p : ℝ) ^ (-(5 / 4 : ℝ))) * ((m₁ : ℝ) ^ (-(5 / 4 : ℝ))) =
            ((p * m₁ : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; push_cast; rfl
        calc _ ≤ _ := hmul_b
          _ = 2 * (2 : ℝ) ^ m₁.primeFactors.card *
              (Real.sqrt ((Nat.gcd (a ^ 2).natAbs p : ℝ) * (Nat.gcd (a' ^ 2).natAbs p : ℝ)) *
                Real.sqrt ((Nat.gcd (a ^ 2).natAbs m₁ : ℝ) * (Nat.gcd (a' ^ 2).natAbs m₁ : ℝ))) *
              (((Nat.gcd (a' - a).natAbs p : ℝ) ^ (1 / 4 : ℝ)) *
                ((Nat.gcd (a' - a).natAbs m₁ : ℝ) ^ (1 / 4 : ℝ))) *
              (((p : ℝ) ^ (-(5 / 4 : ℝ))) * ((m₁ : ℝ) ^ (-(5 / 4 : ℝ)))) := by ring
          _ = 2 * (2 : ℝ) ^ m₁.primeFactors.card *
              Real.sqrt ((Nat.gcd (a ^ 2).natAbs (p * m₁) : ℝ) *
                (Nat.gcd (a' ^ 2).natAbs (p * m₁) : ℝ)) *
              ((Nat.gcd (a' - a).natAbs (p * m₁) : ℝ) ^ (1 / 4 : ℝ)) *
              ((p * m₁ : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [hsqrt_m, hrpow_d, hrpow_q]
  have hu_sf : Nat.Coprime ((q_rest : ℤ) ^ 2 * u₀).natAbs q_sf := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact (hcop_q.symm.pow_left 2).mul_left (hu.coprime_dvd_right (dvd_mul_right q_sf q_rest))
  have hu_rest : Nat.Coprime ((q_sf : ℤ) ^ 2 * u₀).natAbs q_rest := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact (hcop_q.pow_left 2).mul_left (hu.coprime_dvd_right (dvd_mul_left q_rest q_sf))
  have hp1_sf : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q_sf)) = 1 :=
    Nat.eq_one_of_dvd_one (hprim ▸ Nat.gcd_dvd_gcd_of_dvd_right _
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right q_sf q_rest))))
  have hp2_sf : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs q_sf)) = 1 :=
    Nat.eq_one_of_dvd_one (hprim' ▸ Nat.gcd_dvd_gcd_of_dvd_right _
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right q_sf q_rest))))
  have hp1_rest : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q_rest)) = 1 :=
    Nat.eq_one_of_dvd_one (hprim ▸ Nat.gcd_dvd_gcd_of_dvd_right _
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left q_rest q_sf))))
  have hp2_rest : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs q_rest)) = 1 :=
    Nat.eq_one_of_dvd_one (hprim' ▸ Nat.gcd_dvd_gcd_of_dvd_right _
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left q_rest q_sf))))
  have hb_sf := hsf_bnd q_sf ((q_rest : ℤ) ^ 2 * u₀) hsf_pos hsf_odd hsf hu_sf hp1_sf hp2_sf
  have hb_rest := pairExpSum_trivial_disc_le hdisc hdisc' hrest_pos n m n' m'
    ((q_sf : ℤ) ^ 2 * u₀) hu_rest hp1_rest hp2_rest
  have hgcd_a : Nat.gcd (a ^ 2).natAbs (q_sf * q_rest) =
      Nat.gcd (a ^ 2).natAbs q_sf * Nat.gcd (a ^ 2).natAbs q_rest :=
    Nat.Coprime.gcd_mul _ hcop_q
  have hgcd_a' : Nat.gcd (a' ^ 2).natAbs (q_sf * q_rest) =
      Nat.gcd (a' ^ 2).natAbs q_sf * Nat.gcd (a' ^ 2).natAbs q_rest :=
    Nat.Coprime.gcd_mul _ hcop_q
  have hsqrt_m :
      Real.sqrt ((Nat.gcd (a ^ 2).natAbs q_sf : ℝ) * (Nat.gcd (a' ^ 2).natAbs q_sf : ℝ)) *
      Real.sqrt ((Nat.gcd (a ^ 2).natAbs q_rest : ℝ) * (Nat.gcd (a' ^ 2).natAbs q_rest : ℝ)) =
      Real.sqrt ((Nat.gcd (a ^ 2).natAbs (q_sf * q_rest) : ℝ) *
        (Nat.gcd (a' ^ 2).natAbs (q_sf * q_rest) : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), hgcd_a, hgcd_a']
    push_cast; congr 1; ring
  calc _ ≤ ((2 : ℝ) ^ q_sf.primeFactors.card *
            Real.sqrt ((Nat.gcd (a ^ 2).natAbs q_sf : ℝ) * (Nat.gcd (a' ^ 2).natAbs q_sf : ℝ)) *
            ((Nat.gcd (a' - a).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) * (q_sf : ℝ) ^ (-(5 / 4 : ℝ))) *
           (4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q_rest : ℝ) *
             (Nat.gcd (a' ^ 2).natAbs q_rest : ℝ)) / (q_rest : ℝ)) :=
        mul_le_mul hb_sf hb_rest (norm_nonneg _) (by positivity)
    _ = 4 * (2 : ℝ) ^ q_sf.primeFactors.card *
          (Real.sqrt ((Nat.gcd (a ^ 2).natAbs q_sf : ℝ) * (Nat.gcd (a' ^ 2).natAbs q_sf : ℝ)) *
            Real.sqrt ((Nat.gcd (a ^ 2).natAbs q_rest : ℝ) *
              (Nat.gcd (a' ^ 2).natAbs q_rest : ℝ))) *
          ((Nat.gcd (a' - a).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
          (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) / (q_rest : ℝ) := by ring
    _ = 4 * (2 : ℝ) ^ q_sf.primeFactors.card *
          Real.sqrt ((Nat.gcd (a ^ 2).natAbs (q_sf * q_rest) : ℝ) *
            (Nat.gcd (a' ^ 2).natAbs (q_sf * q_rest) : ℝ)) *
          ((Nat.gcd (a' - a).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
          (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) / (q_rest : ℝ) := by rw [hsqrt_m]

/-- **General-Modulus Odd-Squarefree × Rest Bound on `pairExpSum q q` (Diagonal `a = a'`)**:
for `q = q_sf * q_rest` with `q_sf` odd squarefree coprime to `a * q_rest`, `gcd(u₀, q) = 1`,
and primitive forms with `A C - B^2 = a^2 = A' C' - (B')^2`:
$$\|\mathrm{pairExpSum}\ q\ q\ (a = a')\| \le
  4 \cdot (a^2, q_{\mathrm{rest}}) \cdot (\Delta, q_{\mathrm{sf}})^{1/4} \cdot
    q_{\mathrm{sf}}^{-5/4} \cdot q_{\mathrm{rest}}^{-1}.$$ -/
theorem pairExpSum_general_diag_le
    {A B C a A' B' C' : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2) (hdisc' : A' * C' - B' ^ 2 = a ^ 2)
    {q_sf q_rest : ℕ} (hsf_pos : 1 ≤ q_sf) (hsf_odd : Odd q_sf) (hsf : Squarefree q_sf)
    (hcop_a : Nat.Coprime a.natAbs q_sf)
    (hrest_pos : 1 ≤ q_rest) (hcop_q : Nat.Coprime q_sf q_rest)
    (n m n' m' u₀ : ℤ)
    (hu : Nat.Coprime u₀.natAbs (q_sf * q_rest))
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs (q_sf * q_rest))) = 1)
    (hprim' : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs (q_sf * q_rest))) = 1) :
    let Δ : ℤ := (A * m ^ 2 - 2 * B * m * n + C * n ^ 2) -
      (A' * m' ^ 2 - 2 * B' * m' * n' + C' * n' ^ 2)
    ‖pairExpSum (q_sf * q_rest) (q_sf * q_rest) A B C a A' B' C' a n m n' m' u₀‖ ≤
      4 * (Nat.gcd (a ^ 2).natAbs q_rest : ℝ) *
        ((Nat.gcd Δ.natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
        (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) / (q_rest : ℝ) := by
  intro Δ
  have : NeZero q_sf := ⟨by omega⟩
  have : NeZero q_rest := ⟨by omega⟩
  rw [pairExpSum_mul_coprime A B C a A' B' C' a n m n' m' u₀ hcop_q, norm_mul]
  have hsf_bnd : ∀ (m₀ : ℕ) (u' : ℤ), 1 ≤ m₀ → Odd m₀ → Squarefree m₀ →
      Nat.Coprime a.natAbs m₀ → Nat.Coprime u'.natAbs m₀ →
      Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs m₀)) = 1 →
      Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs m₀)) = 1 →
      ‖pairExpSum m₀ m₀ A B C a A' B' C' a n m n' m' u'‖ ≤
        ((Nat.gcd Δ.natAbs m₀ : ℝ) ^ (1 / 4 : ℝ)) * (m₀ : ℝ) ^ (-(5 / 4 : ℝ)) := by
    intro m₀
    induction m₀ using Nat.strong_induction_on with
    | ind m₀ ih =>
      intro u' hm1 hodd hsqf ha_cop hu' hp1 hp2
      by_cases hm_eq1 : m₀ = 1
      · subst hm_eq1
        simp only [Nat.gcd_one_right, Nat.cast_one, Real.one_rpow, mul_one]
        unfold pairExpSum
        have hfilt : (Finset.range 1).filter (fun r ↦ Nat.Coprime r 1) = {0} := by decide
        rw [hfilt, Finset.sum_singleton]
        simp only [Nat.cast_zero, zero_mul]
        have he1 : expSumQuad A B C 1 0 n m = 1 := by unfold expSumQuad addCharMod; simp
        have he2 : expSumQuad A' B' C' 1 0 n' m' = 1 := by unfold expSumQuad addCharMod; simp
        have ha1 : addCharMod 1 0 = 1 := by unfold addCharMod; simp
        rw [he1, he2, ha1]; simp
      · set p := m₀.minFac
        have hp : p.Prime := Nat.minFac_prime hm_eq1
        have : Fact p.Prime := ⟨hp⟩
        have hpm : p ∣ m₀ := Nat.minFac_dvd m₀
        have hp2_ne : p ≠ 2 := by
          intro h2
          have h2m : 2 ∣ m₀ := h2 ▸ hpm
          obtain ⟨k, hk⟩ := h2m
          rw [Nat.odd_iff] at hodd; omega
        set m₁ := m₀ / p
        have hm_eq : m₀ = p * m₁ := (Nat.mul_div_cancel' hpm).symm
        have hm₁_pos : 1 ≤ m₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
        have hcop_pm : Nat.Coprime p m₁ := by
          apply hp.coprime_iff_not_dvd.mpr
          intro hpm₁
          exact hp.not_isUnit (hsqf p (hm_eq ▸ mul_dvd_mul_left p hpm₁))
        have hm₁_lt : m₁ < m₀ := by rw [hm_eq]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
        have hm₁_odd : Odd m₁ := (Nat.odd_mul.mp (hm_eq ▸ hodd)).2
        have hm₁_sqf : Squarefree m₁ := hsqf.squarefree_of_dvd (hm_eq ▸ dvd_mul_left m₁ p)
        have : NeZero p := ⟨hp.ne_zero⟩
        have : NeZero m₁ := ⟨by omega⟩
        rw [hm_eq, pairExpSum_mul_coprime A B C a A' B' C' a n m n' m' u' hcop_pm, norm_mul]
        have hu_p : (((m₁ : ℤ) ^ 2 * u' : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have hd : p ∣ ((m₁ : ℤ) ^ 2 * u').natAbs :=
            Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hd
          rcases hp.dvd_mul.mp hd with hm1d | hud
          · exact hp.not_dvd_one
              (hcop_pm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (hp.dvd_of_dvd_pow hm1d))
          · exact hp.not_dvd_one ((hu'.coprime_dvd_right (hm_eq ▸ dvd_mul_right p m₁)).gcd_eq_one ▸
              Nat.dvd_gcd hud dvd_rfl)
        have ha_p : (a : ZMod p) ≠ 0 := by
          intro h0
          have hd : p ∣ a.natAbs :=
            Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
          exact hp.not_dvd_one ((ha_cop.coprime_dvd_right hpm).gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
        have hu_m1 : Nat.Coprime ((p : ℤ) ^ 2 * u').natAbs m₁ := by
          rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
          exact (hcop_pm.pow_left 2).mul_left (hu'.coprime_dvd_right (hm_eq ▸ dvd_mul_left m₁ p))
        have ha_m1 : Nat.Coprime a.natAbs m₁ := ha_cop.coprime_dvd_right (hm_eq ▸ dvd_mul_left m₁ p)
        have hp1_p : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs p)) = 1 :=
          Nat.eq_one_of_dvd_one (hp1 ▸ Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ hpm)))
        have hp2_p : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs p)) = 1 :=
          Nat.eq_one_of_dvd_one (hp2 ▸ Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ hpm)))
        have hp1_m1 : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs m₁)) = 1 :=
          Nat.eq_one_of_dvd_one (hp1 ▸ Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _
              (Nat.gcd_dvd_gcd_of_dvd_right _ (hm_eq ▸ dvd_mul_left m₁ p))))
        have hp2_m1 : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs m₁)) = 1 :=
          Nat.eq_one_of_dvd_one (hp2 ▸ Nat.gcd_dvd_gcd_of_dvd_right _
            (Nat.gcd_dvd_gcd_of_dvd_right _
              (Nat.gcd_dvd_gcd_of_dvd_right _ (hm_eq ▸ dvd_mul_left m₁ p))))
        have hb_p := lemma_5_9_prime_anyC hp2_ne hdisc hdisc' n m n' m' ((m₁ : ℤ) ^ 2 * u')
          hu_p ha_p hp1_p hp2_p
        have hb_m1 :=
          ih m₁ hm₁_lt ((p : ℤ) ^ 2 * u') hm₁_pos hm₁_odd hm₁_sqf ha_m1 hu_m1 hp1_m1 hp2_m1
        have hgcd_d : Nat.gcd Δ.natAbs (p * m₁) = Nat.gcd Δ.natAbs p * Nat.gcd Δ.natAbs m₁ :=
          Nat.Coprime.gcd_mul _ hcop_pm
        have hrpow_d : ((Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ)) *
            ((Nat.gcd Δ.natAbs m₁ : ℝ) ^ (1 / 4 : ℝ)) =
            (Nat.gcd Δ.natAbs (p * m₁) : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), hgcd_d]; push_cast; rfl
        have hrpow_q : ((p : ℝ) ^ (-(5 / 4 : ℝ))) * ((m₁ : ℝ) ^ (-(5 / 4 : ℝ))) =
            ((p * m₁ : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; push_cast; rfl
        calc _ ≤ (((Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ)) * (p : ℝ) ^ (-(5 / 4 : ℝ))) *
                 (((Nat.gcd Δ.natAbs m₁ : ℝ) ^ (1 / 4 : ℝ)) * (m₁ : ℝ) ^ (-(5 / 4 : ℝ))) :=
              mul_le_mul hb_p hb_m1 (norm_nonneg _) (by positivity)
          _ = (((Nat.gcd Δ.natAbs p : ℝ) ^ (1 / 4 : ℝ)) *
                ((Nat.gcd Δ.natAbs m₁ : ℝ) ^ (1 / 4 : ℝ))) *
              (((p : ℝ) ^ (-(5 / 4 : ℝ))) * ((m₁ : ℝ) ^ (-(5 / 4 : ℝ)))) := by ring
          _ = ((Nat.gcd Δ.natAbs (p * m₁) : ℝ) ^ (1 / 4 : ℝ)) *
                ((p * m₁ : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) := by
              rw [hrpow_d, hrpow_q]
  have hu_sf : Nat.Coprime ((q_rest : ℤ) ^ 2 * u₀).natAbs q_sf := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact (hcop_q.symm.pow_left 2).mul_left (hu.coprime_dvd_right (dvd_mul_right q_sf q_rest))
  have hu_rest : Nat.Coprime ((q_sf : ℤ) ^ 2 * u₀).natAbs q_rest := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact (hcop_q.pow_left 2).mul_left (hu.coprime_dvd_right (dvd_mul_left q_rest q_sf))
  have hp1_sf : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q_sf)) = 1 :=
    Nat.eq_one_of_dvd_one (hprim ▸ Nat.gcd_dvd_gcd_of_dvd_right _
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right q_sf q_rest))))
  have hp2_sf : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs q_sf)) = 1 :=
    Nat.eq_one_of_dvd_one (hprim' ▸ Nat.gcd_dvd_gcd_of_dvd_right _
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_right q_sf q_rest))))
  have hp1_rest : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q_rest)) = 1 :=
    Nat.eq_one_of_dvd_one (hprim ▸ Nat.gcd_dvd_gcd_of_dvd_right _
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left q_rest q_sf))))
  have hp2_rest : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs q_rest)) = 1 :=
    Nat.eq_one_of_dvd_one (hprim' ▸ Nat.gcd_dvd_gcd_of_dvd_right _
      (Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.gcd_dvd_gcd_of_dvd_right _ (dvd_mul_left q_rest q_sf))))
  have hb_sf := hsf_bnd q_sf ((q_rest : ℤ) ^ 2 * u₀) hsf_pos hsf_odd hsf hcop_a hu_sf hp1_sf hp2_sf
  have hb_rest := pairExpSum_trivial_disc_le hdisc hdisc' hrest_pos n m n' m'
    ((q_sf : ℤ) ^ 2 * u₀) hu_rest hp1_rest hp2_rest
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _)] at hb_rest
  calc _ ≤ (((Nat.gcd Δ.natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) * (q_sf : ℝ) ^ (-(5 / 4 : ℝ))) *
           (4 * (Nat.gcd (a ^ 2).natAbs q_rest : ℝ) / (q_rest : ℝ)) :=
        mul_le_mul hb_sf hb_rest (norm_nonneg _) (by positivity)
    _ = 4 * (Nat.gcd (a ^ 2).natAbs q_rest : ℝ) *
          ((Nat.gcd Δ.natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
          (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) / (q_rest : ℝ) := by ring

/-! ### 3. General `(q, q₀)` Splitting (`q = q₀ * qtilde`) -/

private lemma expSumQuad_mod_r' (A B C : ℤ) {q : ℕ} [NeZero q] {r₁ r₂ : ℤ} (n m : ℤ)
    (hr : (r₁ : ZMod q) = (r₂ : ZMod q)) :
    expSumQuad A B C q r₁ n m = expSumQuad A B C q r₂ n m := by
  unfold expSumQuad
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [addCharMod_eq_stdAddChar, addCharMod_eq_stdAddChar]
  congr 1
  push_cast
  rw [hr]

/-- CRT factorization of `pairExpSum (q₁ * (q₂ * qtilde)) (q₁ * q₂)` whenever
`Nat.Coprime q₁ (q₂ * qtilde)`. -/
theorem pairExpSum_q_q0_mul_coprime
    (A B C a A' B' C' a' n m n' m' u₀ : ℤ)
    {q₁ q₂ qtilde : ℕ} [NeZero q₁] [NeZero q₂] [NeZero qtilde]
    (hcop : Nat.Coprime q₁ (q₂ * qtilde)) :
    pairExpSum (q₁ * (q₂ * qtilde)) (q₁ * q₂) A B C a A' B' C' a' n m n' m' u₀ =
      pairExpSum q₁ q₁ A B C a A' B' C' a' n m n' m' ((q₂ : ℤ) ^ 2 * (qtilde : ℤ) * u₀) *
      pairExpSum (q₂ * qtilde) q₂ A B C a A' B' C' a' n m n' m' ((q₁ : ℤ) ^ 2 * u₀) := by
  set m₂ := q₂ * qtilde
  have : NeZero m₂ := ⟨mul_ne_zero (NeZero.ne q₂) (NeZero.ne qtilde)⟩
  have hcop12 : Nat.Coprime q₁ q₂ := hcop.coprime_dvd_right (dvd_mul_right q₂ qtilde)
  unfold pairExpSum
  let f : ℕ × ℕ → ℕ := fun p ↦ (ZMod.crtCrossMap q₁ m₂ ((p.1 : ZMod q₁), (p.2 : ZMod m₂))).val
  have hbij : ∑ r ∈ (Finset.range (q₁ * m₂)).filter (fun r ↦ Nat.Coprime r (q₁ * m₂)),
      expSumQuad A B C (q₁ * q₂) ((r : ℤ) * u₀) n m *
        starRingEnd ℂ (expSumQuad A' B' C' (q₁ * q₂) ((r : ℤ) * u₀) n' m') *
        addCharMod (q₁ * m₂) ((r : ℤ) * (a' - a)) =
      ∑ p ∈ ((Finset.range q₁).filter (fun r ↦ Nat.Coprime r q₁)) ×ˢ
            ((Finset.range m₂).filter (fun r ↦ Nat.Coprime r m₂)),
        expSumQuad A B C (q₁ * q₂) ((f p : ℤ) * u₀) n m *
          starRingEnd ℂ (expSumQuad A' B' C' (q₁ * q₂) ((f p : ℤ) * u₀) n' m') *
          addCharMod (q₁ * m₂) ((f p : ℤ) * (a' - a)) := by
    symm
    refine Finset.sum_bij (fun p _ ↦ f p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨r₁, r₂⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hr₁, hr₂⟩
      have hc₁ : Nat.Coprime r₁ q₁ := (Finset.mem_filter.mp hr₁).2
      have hc₂ : Nat.Coprime r₂ m₂ := (Finset.mem_filter.mp hr₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      have hfst : ZMod.castHom (dvd_mul_right q₁ m₂) (ZMod q₁)
          (ZMod.crtCrossMap q₁ m₂ ((r₁ : ZMod q₁), (r₂ : ZMod m₂))) =
          (m₂ : ZMod q₁) * (r₁ : ZMod q₁) := ZMod.castHom_fst_crtCrossMap q₁ m₂ _
      have hsnd : ZMod.castHom (dvd_mul_left m₂ q₁) (ZMod m₂)
          (ZMod.crtCrossMap q₁ m₂ ((r₁ : ZMod q₁), (r₂ : ZMod m₂))) =
          (q₁ : ZMod m₂) * (r₂ : ZMod m₂) := ZMod.castHom_snd_crtCrossMap q₁ m₂ _
      have hu₁ : IsUnit ((m₂ : ZMod q₁) * (r₁ : ZMod q₁)) :=
        ((ZMod.isUnit_iff_coprime m₂ q₁).mpr hcop.symm).mul
          ((ZMod.isUnit_iff_coprime r₁ q₁).mpr hc₁)
      have hu₂ : IsUnit ((q₁ : ZMod m₂) * (r₂ : ZMod m₂)) :=
        ((ZMod.isUnit_iff_coprime q₁ m₂).mpr hcop).mul ((ZMod.isUnit_iff_coprime r₂ m₂).mpr hc₂)
      let eCRT := ZMod.chineseRemainder hcop
      have heq : eCRT (ZMod.crtCrossMap q₁ m₂ ((r₁ : ZMod q₁), (r₂ : ZMod m₂))) =
          ((m₂ : ZMod q₁) * (r₁ : ZMod q₁), (q₁ : ZMod m₂) * (r₂ : ZMod m₂)) :=
        Prod.ext (by simpa [eCRT, ZMod.chineseRemainder] using hfst)
          (by simpa [eCRT, ZMod.chineseRemainder] using hsnd)
      have hu_prod : IsUnit (eCRT (ZMod.crtCrossMap q₁ m₂ ((r₁ : ZMod q₁), (r₂ : ZMod m₂)))) := by
        rw [heq, Prod.isUnit_iff]; exact ⟨hu₁, hu₂⟩
      simpa using hu_prod.map eCRT.symm.toMonoidHom
    · rintro ⟨r₁, r₂⟩ h1 ⟨s₁, s₂⟩ h2 heq
      rcases Finset.mem_product.mp h1 with ⟨hr₁, hr₂⟩
      rcases Finset.mem_product.mp h2 with ⟨hs₁, hs₂⟩
      have hr₁_lt : r₁ < q₁ := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have hr₂_lt : r₂ < m₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hs₁_lt : s₁ < q₁ := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
      have hs₂_lt : s₂ < m₂ := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
      have hpair := (ZMod.bijective_crtCrossMap hcop).1 (ZMod.val_injective _ heq)
      ext
      · simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁_lt, Nat.mod_eq_of_lt hs₁_lt] using
          congrArg ZMod.val (congrArg Prod.fst hpair)
      · simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr₂_lt, Nat.mod_eq_of_lt hs₂_lt] using
          congrArg ZMod.val (congrArg Prod.snd hpair)
    · intro r hr
      have hr_lt : r < q₁ * m₂ := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr_cop : Nat.Coprime r (q₁ * m₂) := (Finset.mem_filter.mp hr).2
      obtain ⟨⟨z₁, z₂⟩, hz⟩ := (ZMod.bijective_crtCrossMap hcop).2 (r : ZMod (q₁ * m₂))
      refine ⟨(z₁.val, z₂.val), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        have hu := (ZMod.isUnit_iff_coprime r (q₁ * m₂)).mpr hr_cop
        have hfst := congrArg (ZMod.castHom (dvd_mul_right q₁ m₂) (ZMod q₁)) hz
        rw [ZMod.castHom_fst_crtCrossMap] at hfst
        exact isUnit_of_mul_isUnit_right (hfst.symm ▸ hu.map _)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
        have hu := (ZMod.isUnit_iff_coprime r (q₁ * m₂)).mpr hr_cop
        have hsnd := congrArg (ZMod.castHom (dvd_mul_left m₂ q₁) (ZMod m₂)) hz
        rw [ZMod.castHom_snd_crtCrossMap] at hsnd
        exact isUnit_of_mul_isUnit_right (hsnd.symm ▸ hu.map _)
      · dsimp only [f]
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hz, ZMod.val_natCast,
          Nat.mod_eq_of_lt hr_lt]
  rw [hbij]
  have hterm : ∀ p ∈ ((Finset.range q₁).filter (fun r ↦ Nat.Coprime r q₁)) ×ˢ
        ((Finset.range m₂).filter (fun r ↦ Nat.Coprime r m₂)),
      expSumQuad A B C (q₁ * q₂) ((f p : ℤ) * u₀) n m *
        starRingEnd ℂ (expSumQuad A' B' C' (q₁ * q₂) ((f p : ℤ) * u₀) n' m') *
        addCharMod (q₁ * m₂) ((f p : ℤ) * (a' - a)) =
      (expSumQuad A B C q₁ ((p.1 : ℤ) * ((q₂ : ℤ) ^ 2 * (qtilde : ℤ) * u₀)) n m *
        starRingEnd ℂ (expSumQuad A' B' C' q₁ ((p.1 : ℤ) * ((q₂ : ℤ) ^ 2 * (qtilde : ℤ) * u₀))
          n' m') *
        addCharMod q₁ ((p.1 : ℤ) * (a' - a))) *
      (expSumQuad A B C q₂ ((p.2 : ℤ) * ((q₁ : ℤ) ^ 2 * u₀)) n m *
        starRingEnd ℂ (expSumQuad A' B' C' q₂ ((p.2 : ℤ) * ((q₁ : ℤ) ^ 2 * u₀)) n' m') *
        addCharMod m₂ ((p.2 : ℤ) * (a' - a))) := by
    rintro ⟨r₁, r₂⟩ _
    have hfZ : (f (r₁, r₂) : ZMod (q₁ * m₂)) =
        ZMod.crtCrossMap q₁ m₂ ((r₁ : ZMod q₁), (r₂ : ZMod m₂)) := ZMod.natCast_zmod_val _
    have h1_cast : (f (r₁, r₂) : ZMod q₁) = (m₂ : ZMod q₁) * (r₁ : ZMod q₁) := by
      have h := congrArg (ZMod.castHom (dvd_mul_right q₁ m₂) (ZMod q₁)) hfZ
      rw [ZMod.castHom_fst_crtCrossMap] at h
      simpa using h
    have h2_cast_m2 : (f (r₁, r₂) : ZMod m₂) = (q₁ : ZMod m₂) * (r₂ : ZMod m₂) := by
      have h := congrArg (ZMod.castHom (dvd_mul_left m₂ q₁) (ZMod m₂)) hfZ
      rw [ZMod.castHom_snd_crtCrossMap] at h
      simpa using h
    have h2_cast : (f (r₁, r₂) : ZMod q₂) = (q₁ : ZMod q₂) * (r₂ : ZMod q₂) := by
      have := congrArg (ZMod.castHom (dvd_mul_right q₂ qtilde) (ZMod q₂)) h2_cast_m2
      simpa [map_mul] using this
    have hmod₁ : (((f (r₁, r₂) : ℤ) * u₀ * (q₂ : ℤ) : ℤ) : ZMod q₁) =
        (((r₁ : ℤ) * ((q₂ : ℤ) ^ 2 * (qtilde : ℤ) * u₀) : ℤ) : ZMod q₁) := by
      push_cast; rw [h1_cast]; dsimp only [m₂]; push_cast; ring
    have hmod₂ : (((f (r₁, r₂) : ℤ) * u₀ * (q₁ : ℤ) : ℤ) : ZMod q₂) =
        (((r₂ : ℤ) * ((q₁ : ℤ) ^ 2 * u₀) : ℤ) : ZMod q₂) := by
      push_cast; rw [h2_cast]; ring
    have hadd_eq : addCharMod (q₁ * m₂) ((f (r₁, r₂) : ℤ) * (a' - a)) =
        addCharMod q₁ ((r₁ : ℤ) * (a' - a)) * addCharMod m₂ ((r₂ : ℤ) * (a' - a)) := by
      rw [addCharMod_eq_stdAddChar, addCharMod_eq_stdAddChar, addCharMod_eq_stdAddChar]
      have hcrt : (((f (r₁, r₂) : ℤ) * (a' - a) : ℤ) : ZMod (q₁ * m₂)) =
          ZMod.crtCrossMap q₁ m₂
            ((((r₁ : ℤ) * (a' - a) : ℤ) : ZMod q₁), (((r₂ : ℤ) * (a' - a) : ℤ) : ZMod m₂)) := by
        let eCRT := ZMod.chineseRemainder hcop
        have hfst_e : ∀ x : ZMod (q₁ * m₂),
            (eCRT x).1 = ZMod.castHom (dvd_mul_right q₁ m₂) (ZMod q₁) x := fun x ↦ by
          simp [eCRT, ZMod.chineseRemainder]
        have hsnd_e : ∀ x : ZMod (q₁ * m₂),
            (eCRT x).2 = ZMod.castHom (dvd_mul_left m₂ q₁) (ZMod m₂) x := fun x ↦ by
          simp [eCRT, ZMod.chineseRemainder]
        apply eCRT.injective
        apply Prod.ext
        · rw [hfst_e, hfst_e, ZMod.castHom_fst_crtCrossMap]
          simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, map_mul, map_sub,
            map_natCast, map_intCast]
          rw [h1_cast]; ring
        · rw [hsnd_e, hsnd_e, ZMod.castHom_snd_crtCrossMap]
          simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, map_mul, map_sub,
            map_natCast, map_intCast]
          rw [h2_cast_m2]; ring
      rw [hcrt, ZMod.stdAddChar_crtCrossMap]
    rw [expSumQuad_mul_coprime A B C hcop12, expSumQuad_mul_coprime A' B' C' hcop12,
      expSumQuad_mod_r' A B C n m hmod₁, expSumQuad_mod_r' A B C n m hmod₂,
      expSumQuad_mod_r' A' B' C' n' m' hmod₁, expSumQuad_mod_r' A' B' C' n' m' hmod₂,
      hadd_eq, map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.mul_sum]

/-- Trivial discriminant bound on `pairExpSum (q₂ * qtilde) q₂` for ALL `q₂ ≥ 1, qtilde ≥ 1`:
`‖pairExpSum (q₂ * qtilde) q₂‖ ≤ 4 * qtilde * √((a^2, q₂) * ((a')^2, q₂)) / q₂`. -/
theorem pairExpSum_q_q0_trivial_le
    {A B C a A' B' C' a' : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2) (hdisc' : A' * C' - B' ^ 2 = a' ^ 2)
    {q₂ qtilde : ℕ} (hq₂ : 1 ≤ q₂) (hqt : 1 ≤ qtilde) (n m n' m' u₀ : ℤ)
    (hu : Nat.Coprime u₀.natAbs q₂)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₂)) = 1)
    (hprim' : Nat.gcd A'.natAbs (Nat.gcd B'.natAbs (Nat.gcd C'.natAbs q₂)) = 1) :
    ‖pairExpSum (q₂ * qtilde) q₂ A B C a A' B' C' a' n m n' m' u₀‖ ≤
      4 * (qtilde : ℝ) *
        Real.sqrt ((Nat.gcd (a ^ 2).natAbs q₂ : ℝ) * (Nat.gcd (a' ^ 2).natAbs q₂ : ℝ)) /
          (q₂ : ℝ) := by
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := by exact_mod_cast (show 0 < q₂ by omega)
  unfold pairExpSum
  calc ‖∑ r ∈ (Finset.range (q₂ * qtilde)).filter (fun r ↦ Nat.Coprime r (q₂ * qtilde)), _‖
      ≤ ∑ r ∈ (Finset.range (q₂ * qtilde)).filter (fun r ↦ Nat.Coprime r (q₂ * qtilde)),
          ‖expSumQuad A B C q₂ ((r : ℤ) * u₀) n m *
            starRingEnd ℂ (expSumQuad A' B' C' q₂ ((r : ℤ) * u₀) n' m') *
            addCharMod (q₂ * qtilde) ((r : ℤ) * (a' - a))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ (Finset.range (q₂ * qtilde)).filter (fun r ↦ Nat.Coprime r (q₂ * qtilde)),
          (4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q₂ : ℝ) * (Nat.gcd (a' ^ 2).natAbs q₂ : ℝ)) /
            (q₂ : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hcop_r : Nat.Coprime r q₂ :=
          (Finset.mem_filter.mp hr).2.coprime_dvd_right (dvd_mul_right q₂ qtilde)
        have hcop_ru : Nat.Coprime ((r : ℤ) * u₀).natAbs q₂ := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]; exact hcop_r.mul_left hu
        have hb1 := norm_expSumQuad_disc_le hdisc hq₂ ((r : ℤ) * u₀) n m hcop_ru hprim
        have hb2 := norm_expSumQuad_disc_le hdisc' hq₂ ((r : ℤ) * u₀) n' m' hcop_ru hprim'
        have hc : (if Odd q₂ then (1 : ℝ) else 2) ≤ 2 := by split_ifs <;> norm_num
        have hb1' : ‖expSumQuad A B C q₂ ((r : ℤ) * u₀) n m‖ ≤
            2 * Real.sqrt (Nat.gcd (a ^ 2).natAbs q₂ : ℝ) / (q₂ : ℝ) :=
          hb1.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) hq₂_pos.le)
        have hb2' : ‖expSumQuad A' B' C' q₂ ((r : ℤ) * u₀) n' m'‖ ≤
            2 * Real.sqrt (Nat.gcd (a' ^ 2).natAbs q₂ : ℝ) / (q₂ : ℝ) :=
          hb2.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) hq₂_pos.le)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        have hadd1 : ‖addCharMod (q₂ * qtilde) ((r : ℤ) * (a' - a))‖ = 1 := by
          unfold addCharMod
          have harg : 2 * (Real.pi : ℂ) * Complex.I * (((r : ℤ) * (a' - a) : ℤ) : ℂ) /
              ((q₂ * qtilde : ℕ) : ℂ) =
              (((2 * Real.pi * (((r : ℤ) * (a' - a) : ℤ) : ℝ) /
                ((q₂ * qtilde : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hadd1, mul_one]
        calc ‖expSumQuad A B C q₂ ((r : ℤ) * u₀) n m‖ *
              ‖expSumQuad A' B' C' q₂ ((r : ℤ) * u₀) n' m'‖
            ≤ (2 * Real.sqrt (Nat.gcd (a ^ 2).natAbs q₂ : ℝ) / (q₂ : ℝ)) *
              (2 * Real.sqrt (Nat.gcd (a' ^ 2).natAbs q₂ : ℝ) / (q₂ : ℝ)) :=
              mul_le_mul hb1' hb2' (norm_nonneg _) (by positivity)
          _ = 4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q₂ : ℝ) *
                (Nat.gcd (a' ^ 2).natAbs q₂ : ℝ)) / (q₂ : ℝ) ^ 2 := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    _ ≤ ((q₂ * qtilde : ℕ) : ℝ) *
          (4 * Real.sqrt ((Nat.gcd (a ^ 2).natAbs q₂ : ℝ) * (Nat.gcd (a' ^ 2).natAbs q₂ : ℝ)) /
            (q₂ : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (((Finset.range (q₂ * qtilde)).filter
            (fun r ↦ Nat.Coprime r (q₂ * qtilde))).card : ℝ) ≤ ((q₂ * qtilde : ℕ) : ℝ) := by
          have := (Finset.card_filter_le (Finset.range (q₂ * qtilde))
            (fun r ↦ Nat.Coprime r (q₂ * qtilde))).trans (by rw [Finset.card_range])
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * (qtilde : ℝ) *
          Real.sqrt ((Nat.gcd (a ^ 2).natAbs q₂ : ℝ) * (Nat.gcd (a' ^ 2).natAbs q₂ : ℝ)) /
            (q₂ : ℝ) := by
        push_cast; field_simp

end Papers.arxiv_1205_4416
