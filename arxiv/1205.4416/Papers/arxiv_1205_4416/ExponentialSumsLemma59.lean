/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ExponentialSumsSection5
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 Equal-Curvature Pair Exponential Sum Bound (Lemma 5.9)

Formalizes the prime-modulus case of **Lemma 5.9** (`eq:modBndaEqAp`, `Apoll19.tex:2811`)
for the averaged pair exponential sum `pairExpSum` ($\mathcal{S}(p, p, f, f', n, m, n', m'; u_0)$)
when $a = a'$ and $p \nmid a(f(m, -n) - f'(m', -n'))$.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset

/-- **Lemma 5.9 (Prime Modulus, $a = a'$, `eq:modBndaEqAp`, `Apoll19.tex:2811`)**:
When $a = a'$ and $p \nmid a$, if $p \nmid \big(f(m, -n) - f'(m', -n')\big)$, then
the phase difference $\alpha_1 - \alpha_2$ in `pairExpSum` is nonzero modulo $p$ and
$$
|\mathcal{S}(p, p, f, f', n, m, n', m'; u_0)| \le 2 p^{-5/4}.
$$ -/
theorem lemma_5_9_prime {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (A B C A' B' C' a n m n' m' u₀ : ℤ)
    (hu : (u₀ : ZMod p) ≠ 0) (hC : (C : ZMod p) ≠ 0) (hC' : (C' : ZMod p) ≠ 0)
    (ha : (a : ZMod p) ≠ 0)
    (hdisc : ((A * C - B ^ 2 : ℤ) : ZMod p) = (a : ZMod p) ^ 2)
    (hdisc' : ((A' * C' - B' ^ 2 : ℤ) : ZMod p) = (a : ZMod p) ^ 2)
    (hf_diff : (((A * m ^ 2 - 2 * B * m * n + C * n ^ 2) -
      (A' * m' ^ 2 - 2 * B' * m' * n' + C' * n' ^ 2) : ℤ) : ZMod p) ≠ 0) :
    ‖pairExpSum p p A B C a A' B' C' a n m n' m' u₀‖ ≤ 2 * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  let uZ : ZMod p := (u₀ : ZMod p)
  let CZ : ZMod p := (C : ZMod p)
  let C'Z : ZMod p := (C' : ZMod p)
  let aZ : ZMod p := (a : ZMod p)
  have hdet : ((A * C - B ^ 2 : ℤ) : ZMod p) ≠ 0 := by rw [hdisc]; exact pow_ne_zero 2 ha
  have hdet' : ((A' * C' - B' ^ 2 : ℤ) : ZMod p) ≠ 0 := by rw [hdisc']; exact pow_ne_zero 2 ha
  let α₁ : ZMod p :=
    -((m : ZMod p) ^ 2 * (4 * (uZ * CZ))⁻¹) -
      ((n : ZMod p) - (B : ZMod p) * CZ⁻¹ * (m : ZMod p)) ^ 2 *
        (4 * (uZ * ((A * C - B ^ 2 : ℤ) : ZMod p) * CZ⁻¹))⁻¹
  let α₂ : ZMod p :=
    -((m' : ZMod p) ^ 2 * (4 * (uZ * C'Z))⁻¹) -
      ((n' : ZMod p) - (B' : ZMod p) * C'Z⁻¹ * (m' : ZMod p)) ^ 2 *
        (4 * (uZ * ((A' * C' - B' ^ 2 : ℤ) : ZMod p) * C'Z⁻¹))⁻¹
  have hα₁_eq : 4 * uZ * aZ ^ 2 * α₁ =
      -(((A * m ^ 2 - 2 * B * m * n + C * n ^ 2 : ℤ) : ZMod p)) := by
    dsimp [α₁]
    rw [hdisc]
    have hCZ : CZ ≠ 0 := hC
    have haZ : aZ ≠ 0 := ha
    have huZ : uZ ≠ 0 := hu
    have hdisc_sub : (A : ZMod p) * CZ - (B : ZMod p) ^ 2 = aZ ^ 2 := by
      simpa [CZ, aZ] using hdisc
    push_cast
    field_simp [h2, h4, huZ, hCZ, haZ]
    have hAC_eq : (A : ZMod p) * CZ = aZ ^ 2 + (B : ZMod p) ^ 2 := by
      linear_combination hdisc_sub
    linear_combination aZ ^ 2 * (m : ZMod p) ^ 2 * hAC_eq
  have hα₂_eq : 4 * uZ * aZ ^ 2 * α₂ =
      -(((A' * m' ^ 2 - 2 * B' * m' * n' + C' * n' ^ 2 : ℤ) : ZMod p)) := by
    dsimp [α₂]
    rw [hdisc']
    have hC'Z : C'Z ≠ 0 := hC'
    have haZ : aZ ≠ 0 := ha
    have huZ : uZ ≠ 0 := hu
    have hdisc_sub : (A' : ZMod p) * C'Z - (B' : ZMod p) ^ 2 = aZ ^ 2 := by
      simpa [C'Z, aZ] using hdisc'
    push_cast
    field_simp [h2, h4, huZ, hC'Z, haZ]
    have hAC_eq : (A' : ZMod p) * C'Z = aZ ^ 2 + (B' : ZMod p) ^ 2 := by
      linear_combination hdisc_sub
    linear_combination aZ ^ 2 * (m' : ZMod p) ^ 2 * hAC_eq
  have hβ_ne : α₁ - α₂ ≠ 0 := by
    intro h0
    have hmul0 : 4 * uZ * aZ ^ 2 * (α₁ - α₂) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, hα₁_eq, hα₂_eq] at hmul0
    apply hf_diff
    rw [Int.cast_sub]
    linear_combination -hmul0
  let c₁₀ : ZMod p := uZ * CZ
  let c₂₀ : ZMod p := uZ * ((A * C - B ^ 2 : ℤ) : ZMod p) * CZ⁻¹
  let c₁₀' : ZMod p := uZ * C'Z
  let c₂₀' : ZMod p := uZ * ((A' * C' - B' ^ 2 : ℤ) : ZMod p) * C'Z⁻¹
  let pref₁ : ℂ := (1 / (p : ℂ) ^ 2) *
    (legendreSym p (c₁₀.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
    (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 * (p : ℂ)
  let pref₂ : ℂ := (1 / (p : ℂ) ^ 2) *
    (legendreSym p (c₁₀'.val : ℤ) : ℂ) * (legendreSym p (c₂₀'.val : ℤ) : ℂ) *
    (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 * (p : ℂ)
  have hsum_eq : pairExpSum p p A B C a A' B' C' a n m n' m' u₀ =
      pref₁ * starRingEnd ℂ pref₂ * kloostermanSum p (fun _ ↦ 1) 0 (α₁ - α₂) := by
    unfold pairExpSum kloostermanSum
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ (r : ZMod p)) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro h0
      have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
      exact hp.out.not_dvd_one (hr.2.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p))
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] using
        congrArg ZMod.val h
    · intro rZ hrZ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrZ
      refine ⟨rZ.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt rZ), ?_⟩, ?_⟩
      · refine Nat.Coprime.symm ((hp.out.coprime_iff_not_dvd).2 ?_)
        intro hdvd
        exact hrZ (by simpa [ZMod.natCast_zmod_val] using
          (ZMod.natCast_eq_zero_iff rZ.val p).mpr hdvd)
      · exact ZMod.natCast_zmod_val rZ
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      let rZ : ZMod p := (r : ZMod p)
      have hrZ : rZ ≠ 0 := by
        intro h0
        have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
        exact hp.out.not_dvd_one (hr.2.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p))
      have hru : (((r : ℤ) * u₀ : ℤ) : ZMod p) ≠ 0 := by
        push_cast; exact mul_ne_zero hrZ hu
      have h1 := expSumQuad_prime_nondeg hp2 A B C ((r : ℤ) * u₀) n m hru hC hdet
      have h2_ev := expSumQuad_prime_nondeg hp2 A' B' C' ((r : ℤ) * u₀) n' m' hru hC' hdet'
      have hc1_eq : (((r : ℤ) * u₀ : ℤ) : ZMod p) * CZ = rZ * c₁₀ := by
        push_cast; dsimp [c₁₀, uZ, CZ, rZ]; ring
      have hc2_eq : (((r : ℤ) * u₀ : ℤ) : ZMod p) * ((A * C - B ^ 2 : ℤ) : ZMod p) * CZ⁻¹ =
          rZ * c₂₀ := by
        dsimp [c₂₀, uZ, CZ, rZ]; push_cast; ring
      have hc1'_eq : (((r : ℤ) * u₀ : ℤ) : ZMod p) * C'Z = rZ * c₁₀' := by
        dsimp [c₁₀', uZ, C'Z, rZ]; push_cast; ring
      have hc2'_eq : (((r : ℤ) * u₀ : ℤ) : ZMod p) * ((A' * C' - B' ^ 2 : ℤ) : ZMod p) * C'Z⁻¹ =
          rZ * c₂₀' := by
        dsimp [c₂₀', uZ, C'Z, rZ]; push_cast; ring
      have hc1_ne : c₁₀ ≠ 0 := mul_ne_zero hu hC
      have hc2_ne : c₂₀ ≠ 0 := mul_ne_zero (mul_ne_zero hu hdet) (inv_ne_zero hC)
      have hc1'_ne : c₁₀' ≠ 0 := mul_ne_zero hu hC'
      have hc2'_ne : c₂₀' ≠ 0 := mul_ne_zero (mul_ne_zero hu hdet') (inv_ne_zero hC')
      have hc1_int : (((rZ * c₁₀).val : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact mul_ne_zero hrZ hc1_ne
      have hc2_int : (((rZ * c₂₀).val : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact mul_ne_zero hrZ hc2_ne
      have hc1'_int : (((rZ * c₁₀').val : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact mul_ne_zero hrZ hc1'_ne
      have hc2'_int : (((rZ * c₂₀').val : ℤ) : ZMod p) ≠ 0 := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact mul_ne_zero hrZ hc2'_ne
      have hsqrt_sq : (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le, Complex.ofReal_natCast]
      have hleg_sq : (legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (rZ.val : ℤ) : ℂ) = 1 :=
        legendreSym_sq_one_zmod hrZ
      have hform1 : expSumQuad A B C p ((r : ℤ) * u₀) n m =
          pref₁ * ZMod.stdAddChar (α₁ * rZ⁻¹) := by
        rw [h1, hc1_eq, hc2_eq, ZMod.quadGaussSum_prime hp2 hc1_int,
          ZMod.quadGaussSum_prime hp2 hc2_int, legendreSym_zmod_mul rZ c₁₀,
          legendreSym_zmod_mul rZ c₂₀]
        push_cast
        have harg : -((m : ZMod p) ^ 2 * (4 * (rZ * c₁₀))⁻¹) -
            ((n : ZMod p) - (B : ZMod p) * CZ⁻¹ * (m : ZMod p)) ^ 2 * (4 * (rZ * c₂₀))⁻¹ =
            α₁ * rZ⁻¹ := by dsimp [α₁, c₁₀, c₂₀]; ring_nf
        rw [harg]
        calc (1 / (p : ℂ) ^ 2) * ZMod.stdAddChar (α₁ * rZ⁻¹) *
              ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₁₀.val : ℤ) : ℂ) *
                Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt (p : ℝ) : ℂ)) *
              ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
                Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt (p : ℝ) : ℂ))
            = (1 / (p : ℂ) ^ 2) *
                ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (rZ.val : ℤ) : ℂ)) *
                (legendreSym p (c₁₀.val : ℤ) : ℂ) * (legendreSym p (c₂₀.val : ℤ) : ℂ) *
                (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 *
                ((Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) *
                ZMod.stdAddChar (α₁ * rZ⁻¹) := by ring
          _ = pref₁ * ZMod.stdAddChar (α₁ * rZ⁻¹) := by
              rw [hleg_sq, hsqrt_sq]; dsimp [pref₁]; ring
      have hform2 : expSumQuad A' B' C' p ((r : ℤ) * u₀) n' m' =
          pref₂ * ZMod.stdAddChar (α₂ * rZ⁻¹) := by
        rw [h2_ev, hc1'_eq, hc2'_eq, ZMod.quadGaussSum_prime hp2 hc1'_int,
          ZMod.quadGaussSum_prime hp2 hc2'_int, legendreSym_zmod_mul rZ c₁₀',
          legendreSym_zmod_mul rZ c₂₀']
        push_cast
        have harg : -((m' : ZMod p) ^ 2 * (4 * (rZ * c₁₀'))⁻¹) -
            ((n' : ZMod p) - (B' : ZMod p) * C'Z⁻¹ * (m' : ZMod p)) ^ 2 * (4 * (rZ * c₂₀'))⁻¹ =
            α₂ * rZ⁻¹ := by dsimp [α₂, c₁₀', c₂₀']; ring_nf
        rw [harg]
        calc (1 / (p : ℂ) ^ 2) * ZMod.stdAddChar (α₂ * rZ⁻¹) *
              ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₁₀'.val : ℤ) : ℂ) *
                Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt (p : ℝ) : ℂ)) *
              ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (c₂₀'.val : ℤ) : ℂ) *
                Complex.I ^ ((p - 1) / 2 % 2) * (Real.sqrt (p : ℝ) : ℂ))
            = (1 / (p : ℂ) ^ 2) *
                ((legendreSym p (rZ.val : ℤ) : ℂ) * (legendreSym p (rZ.val : ℤ) : ℂ)) *
                (legendreSym p (c₁₀'.val : ℤ) : ℂ) * (legendreSym p (c₂₀'.val : ℤ) : ℂ) *
                (Complex.I ^ ((p - 1) / 2 % 2)) ^ 2 *
                ((Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ)) *
                ZMod.stdAddChar (α₂ * rZ⁻¹) := by ring
          _ = pref₂ * ZMod.stdAddChar (α₂ * rZ⁻¹) := by
              rw [hleg_sq, hsqrt_sq]; dsimp [pref₂]; ring
      have hconj_std : starRingEnd ℂ (ZMod.stdAddChar (α₂ * rZ⁻¹)) =
          ZMod.stdAddChar (-α₂ * rZ⁻¹) := by
        rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
          ZMod.stdAddChar_apply]
        congr 2; ring
      have hform2_conj : starRingEnd ℂ (expSumQuad A' B' C' p ((r : ℤ) * u₀) n' m') =
          starRingEnd ℂ pref₂ * ZMod.stdAddChar (-α₂ * rZ⁻¹) := by
        rw [hform2, map_mul, hconj_std]
      have hadd0 : addCharMod p ((r : ℤ) * (a - a)) = 1 := by
        simp [addCharMod]
      have hkl_char : addCharMod p ((0 * rZ + (α₁ - α₂) * rZ⁻¹).val : ℤ) =
          ZMod.stdAddChar (α₁ * rZ⁻¹) * ZMod.stdAddChar (-α₂ * rZ⁻¹) := by
        rw [addCharMod_eq_stdAddChar, Int.cast_natCast, ZMod.natCast_zmod_val,
          ← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [hform1, hform2_conj, hadd0, mul_one, hkl_char]
      simp only [one_mul]
      ring
  have hpref₁ : ‖pref₁‖ ≤ 1 / (p : ℝ) := by
    dsimp [pref₁]
    have h1 := norm_legendreSym_le_one p (c₁₀.val : ℤ)
    have h2' := norm_legendreSym_le_one p (c₂₀.val : ℤ)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_div, norm_one,
      Complex.norm_pow, Complex.norm_natCast, Complex.norm_pow, Complex.norm_pow,
      Complex.norm_I, one_pow, one_pow, mul_one]
    calc (1 / (p : ℝ) ^ 2) * ‖(legendreSym p (c₁₀.val : ℤ) : ℂ)‖ *
          ‖(legendreSym p (c₂₀.val : ℤ) : ℂ)‖ * (p : ℝ)
        ≤ (1 / (p : ℝ) ^ 2) * 1 * 1 * (p : ℝ) := by gcongr
      _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
  have hpref₂ : ‖pref₂‖ ≤ 1 / (p : ℝ) := by
    dsimp [pref₂]
    have h1 := norm_legendreSym_le_one p (c₁₀'.val : ℤ)
    have h2' := norm_legendreSym_le_one p (c₂₀'.val : ℤ)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_div, norm_one,
      Complex.norm_pow, Complex.norm_natCast, Complex.norm_pow, Complex.norm_pow,
      Complex.norm_I, one_pow, one_pow, mul_one]
    calc (1 / (p : ℝ) ^ 2) * ‖(legendreSym p (c₁₀'.val : ℤ) : ℂ)‖ *
          ‖(legendreSym p (c₂₀'.val : ℤ) : ℂ)‖ * (p : ℝ)
        ≤ (1 / (p : ℝ) ^ 2) * 1 * 1 * (p : ℝ) := by gcongr
      _ = 1 / (p : ℝ) := by field_simp [hp_pos.ne']
  have hkl_bnd : ‖kloostermanSum p (fun _ ↦ 1) 0 (α₁ - α₂)‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) :=
    kloostermanSum_zero_left hp2 (fun _ ↦ 1) (Or.inl fun _ ↦ rfl) hβ_ne
  have hpow_eq : (p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) ^ 2 = (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_sub hp_pos]
    congr 1; norm_num
  rw [hsum_eq, norm_mul, norm_mul, Complex.norm_conj]
  calc ‖pref₁‖ * ‖pref₂‖ * ‖kloostermanSum p (fun _ ↦ 1) 0 (α₁ - α₂)‖
      ≤ ((1 / (p : ℝ)) * (1 / (p : ℝ))) * (2 * (p : ℝ) ^ (3 / 4 : ℝ)) := by
        gcongr
    _ = 2 * ((p : ℝ) ^ (3 / 4 : ℝ) / (p : ℝ) ^ 2) := by ring
    _ = 2 * (p : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [hpow_eq]

/-- **Lemma 5.9 (Odd Squarefree Modulus, $a = a'$, `eq:modBndaEqAp`, `Apoll19.tex:2811`)**:
For any odd squarefree $q \ge 1$ with $\gcd(u_0 C C' a, q) = 1$,
$\gcd\big(f(m,-n) - f'(m',-n'), q\big) = 1$, and
$AC - B^2 \equiv A'C' - (B')^2 \equiv a^2 \pmod p$ at every prime $p \mid q$,
$$
|\mathcal{S}(q, q, f, f', n, m, n', m'; u_0)| \le 2^{\omega(q)} q^{-5/4}.
$$ -/
theorem lemma_5_9_squarefree {q : ℕ} (hq : 1 ≤ q) (hq_odd : Odd q) (hq_sf : Squarefree q)
    (A B C A' B' C' a n m n' m' u₀ : ℤ)
    (hu : Nat.Coprime u₀.natAbs q) (hC : Nat.Coprime C.natAbs q) (hC' : Nat.Coprime C'.natAbs q)
    (ha : Nat.Coprime a.natAbs q)
    (hdisc : ∀ p : ℕ, p.Prime → p ∣ q →
      ((A * C - B ^ 2 : ℤ) : ZMod p) = (a : ZMod p) ^ 2)
    (hdisc' : ∀ p : ℕ, p.Prime → p ∣ q →
      ((A' * C' - B' ^ 2 : ℤ) : ZMod p) = (a : ZMod p) ^ 2)
    (hf_diff : Nat.Coprime
      ((A * m ^ 2 - 2 * B * m * n + C * n ^ 2) -
        (A' * m' ^ 2 - 2 * B' * m' * n' + C' * n' ^ 2)).natAbs q) :
    ‖pairExpSum q q A B C a A' B' C' a n m n' m' u₀‖ ≤
      (2 : ℝ) ^ q.primeFactors.card * (q : ℝ) ^ (-(5 / 4 : ℝ)) := by
  induction q using Nat.strong_induction_on generalizing u₀ with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one,
        Real.one_rpow, mul_one]
      have hpair1 : pairExpSum 1 1 A B C a A' B' C' a n m n' m' u₀ = 1 := by
        simp [pairExpSum, expSumQuad, addCharMod]
      rw [hpair1, norm_one]
    · have hq_gt1 : 1 < q := by omega
      obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hq_gt1.ne'
      have hp2 : p ≠ 2 := by
        intro h2; subst h2
        exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hp_dvd)) hq_odd
      let m_q := q / p
      have hq_eq : q = p * m_q := (Nat.mul_div_cancel' hp_dvd).symm
      have hm_pos : 1 ≤ m_q := Nat.div_pos (Nat.le_of_dvd hq hp_dvd) hp.pos
      have hm_lt : m_q < q := Nat.div_lt_self hq (Nat.Prime.one_lt hp)
      have hcop : Nat.Coprime p m_q := by
        rw [hq_eq] at hq_sf
        exact (Nat.squarefree_mul_iff.mp hq_sf).1
      have hm_odd : Odd m_q := hq_odd.of_dvd_nat (hq_eq ▸ dvd_mul_left m_q p)
      have hm_sf : Squarefree m_q := hq_sf.squarefree_of_dvd (hq_eq ▸ dvd_mul_left m_q p)
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero m_q := ⟨by omega⟩
      have : Fact p.Prime := ⟨hp⟩
      have hcop_pm : Nat.Coprime u₀.natAbs p := hu.coprime_dvd_right hp_dvd
      have hcop_mm : Nat.Coprime u₀.natAbs m_q :=
        hu.coprime_dvd_right (hq_eq ▸ dvd_mul_left m_q p)
      have hu_p : (((m_q : ℤ) ^ 2 * u₀ : ℤ) : ZMod p) ≠ 0 := by
        push_cast
        refine mul_ne_zero (pow_ne_zero 2 ?_) ?_
        · rw [Ne, ZMod.natCast_eq_zero_iff]
          exact fun hdvd ↦ hp.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_refl p))
        · rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
          intro hdvd
          have hdvd_nat : p ∣ u₀.natAbs := Int.natCast_dvd.mp hdvd
          exact hp.not_dvd_one (hcop_pm.gcd_eq_one ▸ Nat.dvd_gcd hdvd_nat (dvd_refl p))
      have hu_m : Nat.Coprime ((p : ℤ) ^ 2 * u₀).natAbs m_q := by
        rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        exact (hcop.pow_left 2).mul_left hcop_mm
      have zmod_ne_of_coprime : ∀ z : ℤ, Nat.Coprime z.natAbs q → (z : ZMod p) ≠ 0 := by
        intro z hz hdvd
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
        exact hp.not_dvd_one ((hz.coprime_dvd_right hp_dvd).gcd_eq_one ▸
          Nat.dvd_gcd (Int.natCast_dvd.mp hdvd) (dvd_refl p))
      have hp_bnd := lemma_5_9_prime hp2 A B C A' B' C' a n m n' m' ((m_q : ℤ) ^ 2 * u₀)
        hu_p (zmod_ne_of_coprime C hC) (zmod_ne_of_coprime C' hC') (zmod_ne_of_coprime a ha)
        (hdisc p hp hp_dvd) (hdisc' p hp hp_dvd) (zmod_ne_of_coprime _ hf_diff)
      have hm_bnd := ih m_q hm_lt hm_pos hm_odd hm_sf ((p : ℤ) ^ 2 * u₀) hu_m
        (hC.coprime_dvd_right (hq_eq ▸ dvd_mul_left m_q p))
        (hC'.coprime_dvd_right (hq_eq ▸ dvd_mul_left m_q p))
        (ha.coprime_dvd_right (hq_eq ▸ dvd_mul_left m_q p))
        (fun r hr hr_dvd ↦ hdisc r hr (hr_dvd.trans (hq_eq ▸ dvd_mul_left m_q p)))
        (fun r hr hr_dvd ↦ hdisc' r hr (hr_dvd.trans (hq_eq ▸ dvd_mul_left m_q p)))
        (hf_diff.coprime_dvd_right (hq_eq ▸ dvd_mul_left m_q p))
      have hmult := pairExpSum_mul_coprime A B C a A' B' C' a n m n' m' u₀ hcop
      rw [hq_eq, hmult, norm_mul]
      have hpf_card : (p * m_q).primeFactors.card = 1 + m_q.primeFactors.card := by
        rw [Nat.Coprime.primeFactors_mul hcop, Finset.card_union_of_disjoint,
          hp.primeFactors, Finset.card_singleton]
        rw [Finset.disjoint_left]
        intro x hx hx'
        rw [hp.primeFactors, Finset.mem_singleton] at hx
        rw [hx] at hx'
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸
          Nat.dvd_gcd (dvd_refl p) (Nat.dvd_of_mem_primeFactors hx'))
      have hpow_m : ((p * m_q : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) =
          (p : ℝ) ^ (-(5 / 4 : ℝ)) * (m_q : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      rw [hpf_card, pow_add, pow_one, hpow_m]
      have hmul_bnd := mul_le_mul hp_bnd hm_bnd (norm_nonneg _) (by positivity)
      calc ‖pairExpSum p p A B C a A' B' C' a n m n' m' ((m_q : ℤ) ^ 2 * u₀)‖ *
            ‖pairExpSum m_q m_q A B C a A' B' C' a n m n' m' ((p : ℤ) ^ 2 * u₀)‖
          ≤ (2 * (p : ℝ) ^ (-(5 / 4 : ℝ))) *
              ((2 : ℝ) ^ m_q.primeFactors.card * (m_q : ℝ) ^ (-(5 / 4 : ℝ))) := hmul_bnd
        _ = 2 * (2 : ℝ) ^ m_q.primeFactors.card *
              ((p : ℝ) ^ (-(5 / 4 : ℝ)) * (m_q : ℝ) ^ (-(5 / 4 : ℝ))) := by ring

end Papers.arxiv_1205_4416
