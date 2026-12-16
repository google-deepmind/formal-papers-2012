/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local Exponential Sum Estimates (Section 5.2)

Formalizes **Lemma 5.5** (`eq:cSfbnd1`) of Bourgain–Kontorovich (`arXiv:1205.4416v2`):
for the two-variable quadratic exponential sum
$$\mathcal{S}_f(q_0, r; n, m) = \frac{1}{q_0^2} \sum_{k \pmod{q_0}} \sum_{\ell \pmod{q_0}}
  e_{q_0}(r f(k, \ell) + n k + m \ell),$$
where $f(k, \ell) = A k^2 + 2 B k \ell + C \ell^2$, $\gcd(r, q_0) = 1$, and
$\gcd(A, B, C, q_0) = 1$:
- `lemma_5_5_odd`: $|\mathcal{S}_f(q_0, r; n, m)| \le q_0^{-1/2}$ when $q_0$ is odd.
- `lemma_5_5_general`: $|\mathcal{S}_f(q_0, r; n, m)| \le 2 q_0^{-1/2}$ for all $q_0 \ge 1$.
-/

public section

namespace Papers.arxiv_1205_4416

/-- Additive character $e_{q_0}(x) = \exp(2 \pi i x / q_0)$. -/
@[expose] noncomputable def addCharMod (q₀ : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (q₀ : ℂ))

/-- Two-variable quadratic exponential sum $\mathcal{S}_f(q_0, r; n, m)$ from `(eq:cSfDef)`. -/
@[expose] noncomputable def expSumQuad (A B C : ℤ) (q₀ : ℕ) (r n m : ℤ) : ℂ :=
  (1 / (q₀ : ℂ) ^ 2) * ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀,
    addCharMod q₀ (r * (A * (k : ℤ) ^ 2 + 2 * B * (k : ℤ) * (ℓ : ℤ) + C * (ℓ : ℤ) ^ 2) +
      n * (k : ℤ) + m * (ℓ : ℤ))

private lemma addCharMod_zero (q₀ : ℕ) : addCharMod q₀ 0 = 1 := by
  simp [addCharMod]

private lemma addCharMod_add (q₀ : ℕ) (x y : ℤ) :
    addCharMod q₀ (x + y) = addCharMod q₀ x * addCharMod q₀ y := by
  simp only [addCharMod, Int.cast_add]
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma addCharMod_neg (q₀ : ℕ) (x : ℤ) :
    star (addCharMod q₀ x) = addCharMod q₀ (-x) := by
  simp only [addCharMod, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast, map_intCast, Int.cast_neg]
  ring

private lemma addCharMod_periodic {q₀ : ℕ} (hq : q₀ ≠ 0) (x y : ℤ)
    (hxy : (q₀ : ℤ) ∣ x - y) : addCharMod q₀ x = addCharMod q₀ y := by
  rcases hxy with ⟨t, ht⟩
  have hx : x = y + q₀ * t := by linarith
  rw [hx, addCharMod_add]
  have h1 : addCharMod q₀ (q₀ * t) = 1 := by
    simp only [addCharMod, Int.cast_mul, Int.cast_natCast]
    have hqC : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have heq : 2 * ↑Real.pi * Complex.I * (↑q₀ * ↑t) / ↑q₀ =
        ↑t * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hqC]
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I t
  rw [h1, mul_one]

private lemma norm_addCharMod (q₀ : ℕ) (x : ℤ) : ‖addCharMod q₀ x‖ = 1 := by
  simp only [addCharMod]
  have heq : 2 * ↑Real.pi * Complex.I * (x : ℂ) / (q₀ : ℂ) =
      ((2 * Real.pi * (x : ℝ) / (q₀ : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma addCharMod_pow (q₀ : ℕ) (c : ℤ) (k : ℕ) :
    addCharMod q₀ (c * k) = addCharMod q₀ c ^ k := by
  induction k with
  | zero => simp [addCharMod_zero]
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one, addCharMod_add, ih, pow_succ]

private lemma sum_addCharMod_range {q₀ : ℕ} (hq : 0 < q₀) (c : ℤ) :
    ∑ k ∈ Finset.range q₀, addCharMod q₀ (c * k) =
      if (q₀ : ℤ) ∣ c then (q₀ : ℂ) else 0 := by
  by_cases hd : (q₀ : ℤ) ∣ c
  · simp only [hd, ↓reduceIte]
    have hterm : ∀ k ∈ Finset.range q₀, addCharMod q₀ (c * k) = 1 := by
      intro k _
      rw [← addCharMod_zero q₀]
      exact addCharMod_periodic hq.ne' (c * k) 0 (by simpa using dvd_mul_of_dvd_left hd (k : ℤ))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hd, ↓reduceIte]
    have hne : addCharMod q₀ c ≠ 1 := by
      intro h1
      rw [addCharMod, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hqC : (q₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hC : (c : ℂ) = (n : ℂ) * (q₀ : ℂ) := by
        have hmul : 2 * ↑Real.pi * Complex.I * (c : ℂ) =
            (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (q₀ : ℂ) := by
          calc 2 * ↑Real.pi * Complex.I * (c : ℂ)
              = (2 * ↑Real.pi * Complex.I * (c : ℂ) / (q₀ : ℂ)) * (q₀ : ℂ) := by
                  field_simp [hqC]
            _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (q₀ : ℂ) := by rw [hn]
        exact mul_left_cancel₀ h2pi (by linear_combination hmul)
      have hZ : c = n * (q₀ : ℤ) := by
        exact_mod_cast hC
      exact hd ⟨n, by linarith⟩
    have hpow : addCharMod q₀ c ^ q₀ = 1 := by
      rw [← addCharMod_pow, ← addCharMod_zero q₀]
      exact addCharMod_periodic hq.ne' (c * q₀) 0 (by simp)
    have hsum : (∑ k ∈ Finset.range q₀, addCharMod q₀ c ^ k) * (addCharMod q₀ c - 1) =
        addCharMod q₀ c ^ q₀ - 1 := geom_sum_mul _ q₀
    rw [hpow, sub_self, mul_eq_zero] at hsum
    rcases hsum with h0 | h1
    · simpa only [addCharMod_pow] using h0
    · exact absurd (sub_eq_zero.mp h1) hne

private lemma nat_sub_mod_dvd (n d : ℕ) : (d : ℤ) ∣ (n : ℤ) - ((n % d : ℕ) : ℤ) := by
  refine ⟨(n / d : ℕ), ?_⟩
  have h := Nat.div_add_mod n d
  omega

private lemma sum_range_shift_periodic {q₀ : ℕ} (hq : 0 < q₀) (k₂ : ℕ) (g : ℤ → ℂ)
    (hg : ∀ x y : ℤ, (q₀ : ℤ) ∣ x - y → g x = g y) :
    ∑ k₁ ∈ Finset.range q₀, g k₁ = ∑ h₁ ∈ Finset.range q₀, g (k₂ + h₁) := by
  symm
  refine Finset.sum_bij (fun h₁ _ ↦ (k₂ + h₁) % q₀) ?_ ?_ ?_ ?_
  · intro h₁ _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have h1 : (k₂ + a) ≡ (k₂ + b) [MOD q₀] := hab
    have h2 : a ≡ b [MOD q₀] := Nat.ModEq.add_left_cancel' k₂ h1
    exact h2.eq_of_lt_of_lt ha hb
  · intro y hy
    rw [Finset.mem_range] at hy
    refine ⟨(y + q₀ - k₂ % q₀) % q₀, Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    have hmod : k₂ % q₀ < q₀ := Nat.mod_lt _ hq
    calc (k₂ + (y + q₀ - k₂ % q₀) % q₀) % q₀
        = (k₂ % q₀ + (y + q₀ - k₂ % q₀) % q₀) % q₀ := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (k₂ % q₀ + (y + q₀ - k₂ % q₀)) % q₀ := by
            rw [Nat.add_mod_mod]
      _ = (y + q₀) % q₀ := by
            congr 1; omega
      _ = y % q₀ := Nat.add_mod_right y q₀
      _ = y := Nat.mod_eq_of_lt hy
  · intro h₁ _
    refine hg ((k₂ + h₁ : ℕ) : ℤ) (((k₂ + h₁) % q₀ : ℕ) : ℤ) (nat_sub_mod_dvd (k₂ + h₁) q₀)

private lemma normSq_expSumQuad_le (A B C : ℤ) {q₀ : ℕ} (hq : 0 < q₀) (r n m : ℤ) :
    ‖expSumQuad A B C q₀ r n m‖ ^ 2 ≤
      (((Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
        (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
        (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)))).card : ℝ) / (q₀ : ℝ) ^ 2 := by
  let g : ℤ → ℤ → ℂ := fun k ℓ ↦
    addCharMod q₀ (r * (A * k ^ 2 + 2 * B * k * ℓ + C * ℓ ^ 2) + n * k + m * ℓ)
  let Ssum : ℂ := ∑ k ∈ Finset.range q₀, ∑ ℓ ∈ Finset.range q₀, g k ℓ
  have hg_per₁ : ∀ ℓ x y : ℤ, (q₀ : ℤ) ∣ x - y → g x ℓ = g y ℓ := by
    intro ℓ x y hxy
    refine addCharMod_periodic hq.ne' _ _ ?_
    rcases hxy with ⟨t, ht⟩
    refine ⟨t * (r * (A * (x + y) + 2 * B * ℓ) + n), ?_⟩
    have hx : x = y + q₀ * t := by linarith
    rw [hx]
    ring
  have hg_per₂ : ∀ k x y : ℤ, (q₀ : ℤ) ∣ x - y → g k x = g k y := by
    intro k x y hxy
    refine addCharMod_periodic hq.ne' _ _ ?_
    rcases hxy with ⟨t, ht⟩
    refine ⟨t * (r * (2 * B * k + C * (x + y)) + m), ?_⟩
    have hx : x = y + q₀ * t := by linarith
    rw [hx]
    ring
  have hSsum_sq : (‖Ssum‖ ^ 2 : ℂ) = Ssum * star Ssum := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hprod : Ssum * star Ssum =
      ∑ h₁ ∈ Finset.range q₀, ∑ h₂ ∈ Finset.range q₀,
        addCharMod q₀ (r * (A * (h₁ : ℤ) ^ 2 + 2 * B * (h₁ : ℤ) * (h₂ : ℤ) + C * (h₂ : ℤ) ^ 2) +
          n * (h₁ : ℤ) + m * (h₂ : ℤ)) *
        (∑ k₂ ∈ Finset.range q₀,
          addCharMod q₀ (2 * r * (A * (h₁ : ℤ) + B * (h₂ : ℤ)) * (k₂ : ℤ))) *
        (∑ ℓ₂ ∈ Finset.range q₀,
          addCharMod q₀ (2 * r * (B * (h₁ : ℤ) + C * (h₂ : ℤ)) * (ℓ₂ : ℤ))) := by
    have hstar : star Ssum =
        ∑ k₂ ∈ Finset.range q₀, ∑ ℓ₂ ∈ Finset.range q₀, star (g k₂ ℓ₂) := by
      simp only [Ssum, star_sum]
    have hinner : ∀ k₂ ℓ₂ : ℕ,
        (∑ k₁ ∈ Finset.range q₀, ∑ ℓ₁ ∈ Finset.range q₀, g k₁ ℓ₁) * star (g k₂ ℓ₂) =
        ∑ h₁ ∈ Finset.range q₀, ∑ h₂ ∈ Finset.range q₀,
          addCharMod q₀
            (r * (A * (h₁ : ℤ) ^ 2 + 2 * B * (h₁ : ℤ) * (h₂ : ℤ) + C * (h₂ : ℤ) ^ 2) +
              n * (h₁ : ℤ) + m * (h₂ : ℤ)) *
          addCharMod q₀ (2 * r * (A * (h₁ : ℤ) + B * (h₂ : ℤ)) * (k₂ : ℤ)) *
          addCharMod q₀ (2 * r * (B * (h₁ : ℤ) + C * (h₂ : ℤ)) * (ℓ₂ : ℤ)) := by
      intro k₂ ℓ₂
      rw [sum_range_shift_periodic hq k₂ (fun k₁ ↦ ∑ ℓ₁ ∈ Finset.range q₀, g k₁ ℓ₁)
        (fun x y hxy ↦ Finset.sum_congr rfl fun ℓ₁ _ ↦ hg_per₁ _ x y hxy)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      rw [sum_range_shift_periodic hq ℓ₂ (fun ℓ₁ ↦ g ((k₂ : ℤ) + h₁) ℓ₁)
        (fun x y hxy ↦ hg_per₂ _ x y hxy)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
      simp only [g, addCharMod_neg, ← addCharMod_add]
      congr 1
      ring
    calc Ssum * star Ssum
        = ∑ k₂ ∈ Finset.range q₀, ∑ ℓ₂ ∈ Finset.range q₀,
            (∑ k₁ ∈ Finset.range q₀, ∑ ℓ₁ ∈ Finset.range q₀, g k₁ ℓ₁) * star (g k₂ ℓ₂) := by
          rw [hstar, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ k₂ ∈ Finset.range q₀, ∑ ℓ₂ ∈ Finset.range q₀,
            ∑ h₁ ∈ Finset.range q₀, ∑ h₂ ∈ Finset.range q₀,
              addCharMod q₀
                (r * (A * (h₁ : ℤ) ^ 2 + 2 * B * (h₁ : ℤ) * (h₂ : ℤ) + C * (h₂ : ℤ) ^ 2) +
                  n * (h₁ : ℤ) + m * (h₂ : ℤ)) *
              addCharMod q₀ (2 * r * (A * (h₁ : ℤ) + B * (h₂ : ℤ)) * (k₂ : ℤ)) *
              addCharMod q₀ (2 * r * (B * (h₁ : ℤ) + C * (h₂ : ℤ)) * (ℓ₂ : ℤ)) := by
          refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ hinner k₂ ℓ₂
      _ = ∑ h₁ ∈ Finset.range q₀, ∑ h₂ ∈ Finset.range q₀,
            addCharMod q₀
              (r * (A * (h₁ : ℤ) ^ 2 + 2 * B * (h₁ : ℤ) * (h₂ : ℤ) + C * (h₂ : ℤ) ^ 2) +
                n * (h₁ : ℤ) + m * (h₂ : ℤ)) *
            (∑ k₂ ∈ Finset.range q₀,
              addCharMod q₀ (2 * r * (A * (h₁ : ℤ) + B * (h₂ : ℤ)) * (k₂ : ℤ))) *
            (∑ ℓ₂ ∈ Finset.range q₀,
              addCharMod q₀ (2 * r * (B * (h₁ : ℤ) + C * (h₂ : ℤ)) * (ℓ₂ : ℤ))) := by
          have hswap : ∀ k₂ ℓ₂ : ℕ,
              (∑ h₁ ∈ Finset.range q₀, ∑ h₂ ∈ Finset.range q₀,
                addCharMod q₀
                  (r * (A * (h₁ : ℤ) ^ 2 + 2 * B * (h₁ : ℤ) * (h₂ : ℤ) + C * (h₂ : ℤ) ^ 2) +
                    n * (h₁ : ℤ) + m * (h₂ : ℤ)) *
                addCharMod q₀ (2 * r * (A * (h₁ : ℤ) + B * (h₂ : ℤ)) * (k₂ : ℤ)) *
                addCharMod q₀ (2 * r * (B * (h₁ : ℤ) + C * (h₂ : ℤ)) * (ℓ₂ : ℤ))) =
              ∑ x ∈ Finset.range q₀ ×ˢ Finset.range q₀,
                addCharMod q₀
                  (r * (A * (x.1 : ℤ) ^ 2 + 2 * B * (x.1 : ℤ) * (x.2 : ℤ) + C * (x.2 : ℤ) ^ 2) +
                    n * (x.1 : ℤ) + m * (x.2 : ℤ)) *
                addCharMod q₀ (2 * r * (A * (x.1 : ℤ) + B * (x.2 : ℤ)) * (k₂ : ℤ)) *
                addCharMod q₀ (2 * r * (B * (x.1 : ℤ) + C * (x.2 : ℤ)) * (ℓ₂ : ℤ)) :=
            fun k₂ ℓ₂ ↦ (Finset.sum_product' _ _ _).symm
          simp_rw [hswap]
          rw [← Finset.sum_product']
          rw [Finset.sum_comm]
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
          rw [Finset.sum_product]
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have hSsum_norm : ‖Ssum‖ ^ 2 ≤ (q₀ : ℝ) ^ 2 *
      (((Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
        (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
        (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)))).card : ℝ) := by
    have hnorm_eq : ‖Ssum‖ ^ 2 = ‖Ssum * star Ssum‖ := by
      rw [← hSsum_sq, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hnorm_eq, hprod, ← Finset.sum_product']
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ h ∈ Finset.range q₀ ×ˢ Finset.range q₀,
        ‖addCharMod q₀ (r * (A * (h.1 : ℤ) ^ 2 + 2 * B * (h.1 : ℤ) * (h.2 : ℤ) +
            C * (h.2 : ℤ) ^ 2) + n * (h.1 : ℤ) + m * (h.2 : ℤ)) *
          (∑ k₂ ∈ Finset.range q₀,
            addCharMod q₀ (2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) * (k₂ : ℤ))) *
          (∑ ℓ₂ ∈ Finset.range q₀,
            addCharMod q₀ (2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)) * (ℓ₂ : ℤ)))‖ =
        if (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
            (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ))
          then (q₀ : ℝ) ^ 2 else 0 := by
      intro h _
      rw [norm_mul, norm_mul, norm_addCharMod, one_mul,
        sum_addCharMod_range hq, sum_addCharMod_range hq]
      by_cases h1 : (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) <;>
        by_cases h2 : (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ))
      · simp [h1, h2, sq]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact le_rfl
  have hexp_norm : ‖expSumQuad A B C q₀ r n m‖ ^ 2 = ‖Ssum‖ ^ 2 / (q₀ : ℝ) ^ 4 := by
    dsimp only [expSumQuad, Ssum]
    rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, mul_pow, div_pow, one_pow,
      ← pow_mul]
    ring
  rw [hexp_norm]
  have hqR : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq
  calc ‖Ssum‖ ^ 2 / (q₀ : ℝ) ^ 4
      ≤ ((q₀ : ℝ) ^ 2 *
          (((Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
            (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
            (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)))).card : ℝ)) /
          (q₀ : ℝ) ^ 4 := by gcongr
    _ = (((Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
          (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
          (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)))).card : ℝ) / (q₀ : ℝ) ^ 2 := by
        field_simp [hqR.ne']

private def quadKernelSet (A B C : ℤ) (q₀ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
    (q₀ : ℤ) ∣ A * (h.1 : ℤ) + B * (h.2 : ℤ) ∧
    (q₀ : ℤ) ∣ B * (h.1 : ℤ) + C * (h.2 : ℤ))

private lemma quadKernelSet_card_mul_coprime (A B C : ℤ) {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hcop : Nat.Coprime q₁ q₂) :
    (quadKernelSet A B C (q₁ * q₂)).card ≤
      (quadKernelSet A B C q₁).card * (quadKernelSet A B C q₂).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun h ↦ ((h.1 % q₁, h.2 % q₁), (h.1 % q₂, h.2 % q₂))) ?_ ?_
  · intro h hh
    rw [Finset.mem_coe, quadKernelSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_range] at hh
    rcases hh with ⟨_, ⟨hd1, hd2⟩⟩
    rw [Finset.mem_coe, Finset.mem_product]
    have hmem : ∀ {q : ℕ}, 0 < q → q ∣ q₁ * q₂ →
        (h.1 % q, h.2 % q) ∈ quadKernelSet A B C q := by
      intro q hq hdq
      rw [quadKernelSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩, ?_, ?_⟩
      · have hqZ : (q : ℤ) ∣ (q₁ * q₂ : ℕ) := Int.ofNat_dvd.mpr hdq
        have hd1q : (q : ℤ) ∣ A * (h.1 : ℤ) + B * (h.2 : ℤ) := dvd_trans hqZ hd1
        have hmod1 : (q : ℤ) ∣ (h.1 : ℤ) - ((h.1 % q : ℕ) : ℤ) := nat_sub_mod_dvd h.1 q
        have hmod2 : (q : ℤ) ∣ (h.2 : ℤ) - ((h.2 % q : ℕ) : ℤ) := nat_sub_mod_dvd h.2 q
        have hdiff : (A * (h.1 : ℤ) + B * (h.2 : ℤ)) -
            (A * ((h.1 % q : ℕ) : ℤ) + B * ((h.2 % q : ℕ) : ℤ)) =
            A * ((h.1 : ℤ) - ((h.1 % q : ℕ) : ℤ)) +
            B * ((h.2 : ℤ) - ((h.2 % q : ℕ) : ℤ)) := by ring
        have hd_diff : (q : ℤ) ∣ (A * (h.1 : ℤ) + B * (h.2 : ℤ)) -
            (A * ((h.1 % q : ℕ) : ℤ) + B * ((h.2 % q : ℕ) : ℤ)) := by
          rw [hdiff]
          exact dvd_add (dvd_mul_of_dvd_right hmod1 A) (dvd_mul_of_dvd_right hmod2 B)
        have heq_sub : A * ((h.1 % q : ℕ) : ℤ) + B * ((h.2 % q : ℕ) : ℤ) =
            (A * (h.1 : ℤ) + B * (h.2 : ℤ)) -
              ((A * (h.1 : ℤ) + B * (h.2 : ℤ)) -
                (A * ((h.1 % q : ℕ) : ℤ) + B * ((h.2 % q : ℕ) : ℤ))) := by ring
        rw [heq_sub]
        exact dvd_sub hd1q hd_diff
      · have hqZ : (q : ℤ) ∣ (q₁ * q₂ : ℕ) := Int.ofNat_dvd.mpr hdq
        have hd2q : (q : ℤ) ∣ B * (h.1 : ℤ) + C * (h.2 : ℤ) := dvd_trans hqZ hd2
        have hmod1 : (q : ℤ) ∣ (h.1 : ℤ) - ((h.1 % q : ℕ) : ℤ) := nat_sub_mod_dvd h.1 q
        have hmod2 : (q : ℤ) ∣ (h.2 : ℤ) - ((h.2 % q : ℕ) : ℤ) := nat_sub_mod_dvd h.2 q
        have hdiff : (B * (h.1 : ℤ) + C * (h.2 : ℤ)) -
            (B * ((h.1 % q : ℕ) : ℤ) + C * ((h.2 % q : ℕ) : ℤ)) =
            B * ((h.1 : ℤ) - ((h.1 % q : ℕ) : ℤ)) +
            C * ((h.2 : ℤ) - ((h.2 % q : ℕ) : ℤ)) := by ring
        have hd_diff : (q : ℤ) ∣ (B * (h.1 : ℤ) + C * (h.2 : ℤ)) -
            (B * ((h.1 % q : ℕ) : ℤ) + C * ((h.2 % q : ℕ) : ℤ)) := by
          rw [hdiff]
          exact dvd_add (dvd_mul_of_dvd_right hmod1 B) (dvd_mul_of_dvd_right hmod2 C)
        have heq_sub : B * ((h.1 % q : ℕ) : ℤ) + C * ((h.2 % q : ℕ) : ℤ) =
            (B * (h.1 : ℤ) + C * (h.2 : ℤ)) -
              ((B * (h.1 : ℤ) + C * (h.2 : ℤ)) -
                (B * ((h.1 % q : ℕ) : ℤ) + C * ((h.2 % q : ℕ) : ℤ))) := by ring
        rw [heq_sub]
        exact dvd_sub hd2q hd_diff
    exact ⟨hmem hq₁ (dvd_mul_right q₁ q₂), hmem hq₂ (dvd_mul_left q₂ q₁)⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, quadKernelSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    rcases hxy with ⟨⟨h11, h21⟩, ⟨h12, h22⟩⟩
    have hc1 : x.1 ≡ y.1 [MOD q₁ * q₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h11, h12⟩
    have hc2 : x.2 ≡ y.2 [MOD q₁ * q₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h21, h22⟩
    exact Prod.ext (hc1.eq_of_lt_of_lt hx.1.1 hy.1.1) (hc2.eq_of_lt_of_lt hx.1.2 hy.1.2)

private lemma dvd_eq_of_coprime_linear {X : ℤ} {q : ℕ} (hcop : Nat.Coprime X.natAbs q)
    {a b : ℕ} (ha : a < q) (hb : b < q) (hd : (q : ℤ) ∣ X * ((a : ℤ) - (b : ℤ))) :
    a = b := by
  have hdZ : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    have hcZ : IsCoprime X (q : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop)
    exact hcZ.symm.dvd_of_dvd_mul_left hd
  have hmod : a ≡ b [MOD q] := by
    rw [Nat.modEq_iff_dvd]
    exact dvd_trans hdZ ⟨-1, by ring⟩
  exact hmod.eq_of_lt_of_lt ha hb

private lemma quadKernelSet_card_prime_pow (A B C : ℤ) {p e : ℕ} (hp : Nat.Prime p)
    (hprim : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C)) :
    (quadKernelSet A B C (p ^ e)).card ≤ p ^ e := by
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  by_cases hpA : (p : ℤ) ∣ A
  · by_cases hpB : (p : ℤ) ∣ B
    · have hpC : ¬ (p : ℤ) ∣ C := fun h ↦ hprim ⟨hpA, hpB, h⟩
      have hcopC : Nat.Coprime C.natAbs (p ^ e) :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦ hpC (Int.ofNat_dvd_left.mpr h)).symm.pow_right e
      conv_rhs => rw [← Finset.card_range (p ^ e)]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro h hh
        rw [Finset.mem_coe, quadKernelSet, Finset.mem_filter, Finset.mem_product] at hh
        exact hh.1.1
      · intro x hx y hy hxy
        rw [Finset.mem_coe, quadKernelSet, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_range] at hx hy
        have hd : (p ^ e : ℤ) ∣ C * ((x.2 : ℤ) - (y.2 : ℤ)) := by
          have h1 := hx.2.2
          have h2 := hy.2.2
          have hsub : (p ^ e : ℤ) ∣ (B * (x.1 : ℤ) + C * (x.2 : ℤ)) -
              (B * (y.1 : ℤ) + C * (y.2 : ℤ)) := dvd_sub h1 h2
          rw [hxy] at hsub
          simpa [show B * (y.1 : ℤ) + C * (x.2 : ℤ) - (B * (y.1 : ℤ) + C * (y.2 : ℤ)) =
            C * ((x.2 : ℤ) - (y.2 : ℤ)) by ring] using hsub
        exact Prod.ext hxy (dvd_eq_of_coprime_linear hcopC hx.1.2 hy.1.2 hd)
    · have hcopB : Nat.Coprime B.natAbs (p ^ e) :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦ hpB (Int.ofNat_dvd_left.mpr h)).symm.pow_right e
      conv_rhs => rw [← Finset.card_range (p ^ e)]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro h hh
        rw [Finset.mem_coe, quadKernelSet, Finset.mem_filter, Finset.mem_product] at hh
        exact hh.1.1
      · intro x hx y hy hxy
        rw [Finset.mem_coe, quadKernelSet, Finset.mem_filter, Finset.mem_product,
          Finset.mem_range, Finset.mem_range] at hx hy
        have hd : (p ^ e : ℤ) ∣ B * ((x.2 : ℤ) - (y.2 : ℤ)) := by
          have h1 := hx.2.1
          have h2 := hy.2.1
          have hsub : (p ^ e : ℤ) ∣ (A * (x.1 : ℤ) + B * (x.2 : ℤ)) -
              (A * (y.1 : ℤ) + B * (y.2 : ℤ)) := dvd_sub h1 h2
          rw [hxy] at hsub
          simpa [show A * (y.1 : ℤ) + B * (x.2 : ℤ) - (A * (y.1 : ℤ) + B * (y.2 : ℤ)) =
            B * ((x.2 : ℤ) - (y.2 : ℤ)) by ring] using hsub
        exact Prod.ext hxy (dvd_eq_of_coprime_linear hcopB hx.1.2 hy.1.2 hd)
  · have hcopA : Nat.Coprime A.natAbs (p ^ e) :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦ hpA (Int.ofNat_dvd_left.mpr h)).symm.pow_right e
    conv_rhs => rw [← Finset.card_range (p ^ e)]
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro h hh
      rw [Finset.mem_coe, quadKernelSet, Finset.mem_filter, Finset.mem_product] at hh
      exact hh.1.2
    · intro x hx y hy hxy
      rw [Finset.mem_coe, quadKernelSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, Finset.mem_range] at hx hy
      have hd : (p ^ e : ℤ) ∣ A * ((x.1 : ℤ) - (y.1 : ℤ)) := by
        have h1 := hx.2.1
        have h2 := hy.2.1
        have hsub : (p ^ e : ℤ) ∣ (A * (x.1 : ℤ) + B * (x.2 : ℤ)) -
            (A * (y.1 : ℤ) + B * (y.2 : ℤ)) := dvd_sub h1 h2
        rw [hxy] at hsub
        simpa [show A * (x.1 : ℤ) + B * (y.2 : ℤ) - (A * (y.1 : ℤ) + B * (y.2 : ℤ)) =
          A * ((x.1 : ℤ) - (y.1 : ℤ)) by ring] using hsub
      exact Prod.ext (dvd_eq_of_coprime_linear hcopA hx.1.1 hy.1.1 hd) hxy

private lemma quadKernelSet_card_le (A B C : ℤ) (q : ℕ) (hq : 0 < q)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q)) = 1) :
    (quadKernelSet A B C q).card ≤ q := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      have hsub : quadKernelSet A B C 1 ⊆ Finset.range 1 ×ˢ Finset.range 1 :=
        Finset.filter_subset _ _
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hlt : 1 < q := by omega
      let p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hq1
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let e := q.factorization p
      have he_pos : 0 < e := hp.factorization_pos_of_dvd hq.ne' hp_dvd
      have hpe_dvd : p ^ e ∣ q := Nat.ordProj_dvd q p
      let q' := q / p ^ e
      have hq_eq : q = p ^ e * q' := (Nat.mul_div_cancel' hpe_dvd).symm
      have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hpe_dvd) (pow_pos hp.pos e)
      have hcop : Nat.Coprime (p ^ e) q' := by
        refine Nat.Coprime.pow_left e ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hq.ne')
      have hp_prim : ¬ ((p : ℤ) ∣ A ∧ (p : ℤ) ∣ B ∧ (p : ℤ) ∣ C) := by
        intro ⟨hA, hB, hC⟩
        have h1 : p ∣ A.natAbs := Int.ofNat_dvd_left.mp hA
        have h2 : p ∣ B.natAbs := Int.ofNat_dvd_left.mp hB
        have h3 : p ∣ C.natAbs := Int.ofNat_dvd_left.mp hC
        have hdvd : p ∣ Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q)) :=
          Nat.dvd_gcd h1 (Nat.dvd_gcd h2 (Nat.dvd_gcd h3 hp_dvd))
        rw [hprim] at hdvd
        exact hp.not_dvd_one hdvd
      have hprim' : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q')) = 1 := by
        have hq'q : q' ∣ q := ⟨p ^ e, by rw [hq_eq, mul_comm]⟩
        have hdvd : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q')) ∣
            Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q)) :=
          Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd
            (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
            (Nat.dvd_gcd
              (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
                (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
              (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
                (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
                  (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hq'q)))))
        rw [hprim] at hdvd
        exact Nat.eq_one_of_dvd_one hdvd
      have hq'_lt : q' < q := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he_pos.ne'
        exact Nat.div_lt_self hq hpe_gt
      have ih_q' := ih q' hq'_lt hq'_pos hprim'
      have hpe_le := quadKernelSet_card_prime_pow A B C (e := e) hp hp_prim
      calc (quadKernelSet A B C q).card
          = (quadKernelSet A B C (p ^ e * q')).card := by rw [← hq_eq]
        _ ≤ (quadKernelSet A B C (p ^ e)).card * (quadKernelSet A B C q').card :=
            quadKernelSet_card_mul_coprime A B C (pow_pos hp.pos e) hq'_pos hcop
        _ ≤ p ^ e * q' := Nat.mul_le_mul hpe_le ih_q'
        _ = q := hq_eq.symm

private lemma kernel_2r_card_le (A B C : ℤ) {q₀ : ℕ} (hq : 0 < q₀) (r : ℤ)
    (hr : Nat.Coprime r.natAbs q₀)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₀)) = 1) :
    ((Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
      (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
      (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)))).card ≤
      Nat.gcd 2 q₀ * q₀ := by
  let g := Nat.gcd 2 q₀
  let d := q₀ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q₀ (by norm_num)
  have hg_dvd_q : g ∣ q₀ := Nat.gcd_dvd_right 2 q₀
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
  have hq_eq : q₀ = d * g := (Nat.div_mul_cancel hg_dvd_q).symm
  have hd_le_card : (quadKernelSet A B C d).card ≤ d := by
    refine quadKernelSet_card_le A B C d hd_pos ?_
    have hdq : d ∣ q₀ := ⟨g, hq_eq⟩
    have hdvd : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs d)) ∣
        Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₀)) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd
          (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
            (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
          (Nat.dvd_trans (Nat.gcd_dvd_right _ _)
            (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) hdq)))))
    rw [hprim] at hdvd
    exact Nat.eq_one_of_dvd_one hdvd
  have h_dvd_d : ∀ X : ℤ, (q₀ : ℤ) ∣ 2 * r * X → (d : ℤ) ∣ X := by
    intro X hX
    have hq_dvd_2X : (q₀ : ℤ) ∣ 2 * X := by
      have hcop_r : IsCoprime r (q₀ : ℤ) :=
        Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hr)
      exact hcop_r.symm.dvd_of_dvd_mul_left (by simpa [mul_assoc, mul_left_comm] using hX)
    rcases hq_dvd_2X with ⟨t, ht⟩
    have hg_dvd_2 : g ∣ 2 := Nat.gcd_dvd_left 2 q₀
    let m := 2 / g
    have hm_eq : 2 = m * g := (Nat.div_mul_cancel hg_dvd_2).symm
    have hcop_dg : Nat.Coprime d m := by
      have h := Nat.coprime_div_gcd_div_gcd (m := 2) (n := q₀) hg_pos
      simpa [g, d, m, Nat.gcd_comm] using h.symm
    have hd_dvd_mX : (d : ℤ) ∣ (m : ℤ) * X := by
      refine ⟨t, ?_⟩
      have h1 : (d : ℤ) * (g : ℤ) * t = (m : ℤ) * (g : ℤ) * X := by
        have hqZ : (q₀ : ℤ) = d * g := by exact_mod_cast hq_eq
        have h2Z : (2 : ℤ) = m * g := by exact_mod_cast hm_eq
        rw [← hqZ, ← h2Z, ht]
      have hgZ : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      exact mul_right_cancel₀ hgZ (by linarith)
    have hcop_Z : IsCoprime (m : ℤ) (d : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop_dg.symm)
    exact hcop_Z.symm.dvd_of_dvd_mul_left hd_dvd_mX
  have hinj : ((Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
      (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
      (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)))).card ≤
      (quadKernelSet A B C d ×ˢ (Finset.range g ×ˢ Finset.range g)).card := by
    refine Finset.card_le_card_of_injOn
      (fun h ↦ ((h.1 % d, h.2 % d), (h.1 / d, h.2 / d))) ?_ ?_
    · intro h hh
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hh
      rcases hh with ⟨⟨hh1, hh2⟩, ⟨hd1, hd2⟩⟩
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      refine ⟨?_, Nat.div_lt_of_lt_mul (by rwa [← hq_eq]),
        Nat.div_lt_of_lt_mul (by rwa [← hq_eq])⟩
      rw [quadKernelSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ hd_pos, Nat.mod_lt _ hd_pos⟩, ?_, ?_⟩
      · have hd1' := h_dvd_d _ hd1
        have hmod1 : (d : ℤ) ∣ (h.1 : ℤ) - ((h.1 % d : ℕ) : ℤ) := nat_sub_mod_dvd h.1 d
        have hmod2 : (d : ℤ) ∣ (h.2 : ℤ) - ((h.2 % d : ℕ) : ℤ) := nat_sub_mod_dvd h.2 d
        have hd_diff : (d : ℤ) ∣ (A * (h.1 : ℤ) + B * (h.2 : ℤ)) -
            (A * ((h.1 % d : ℕ) : ℤ) + B * ((h.2 % d : ℕ) : ℤ)) := by
          rw [show (A * (h.1 : ℤ) + B * (h.2 : ℤ)) -
              (A * ((h.1 % d : ℕ) : ℤ) + B * ((h.2 % d : ℕ) : ℤ)) =
              A * ((h.1 : ℤ) - ((h.1 % d : ℕ) : ℤ)) +
              B * ((h.2 : ℤ) - ((h.2 % d : ℕ) : ℤ)) by ring]
          exact dvd_add (dvd_mul_of_dvd_right hmod1 A) (dvd_mul_of_dvd_right hmod2 B)
        have heq_sub : A * ((h.1 % d : ℕ) : ℤ) + B * ((h.2 % d : ℕ) : ℤ) =
            (A * (h.1 : ℤ) + B * (h.2 : ℤ)) -
              ((A * (h.1 : ℤ) + B * (h.2 : ℤ)) -
                (A * ((h.1 % d : ℕ) : ℤ) + B * ((h.2 % d : ℕ) : ℤ))) := by ring
        rw [heq_sub]
        exact dvd_sub hd1' hd_diff
      · have hd2' := h_dvd_d _ hd2
        have hmod1 : (d : ℤ) ∣ (h.1 : ℤ) - ((h.1 % d : ℕ) : ℤ) := nat_sub_mod_dvd h.1 d
        have hmod2 : (d : ℤ) ∣ (h.2 : ℤ) - ((h.2 % d : ℕ) : ℤ) := nat_sub_mod_dvd h.2 d
        have hd_diff : (d : ℤ) ∣ (B * (h.1 : ℤ) + C * (h.2 : ℤ)) -
            (B * ((h.1 % d : ℕ) : ℤ) + C * ((h.2 % d : ℕ) : ℤ)) := by
          rw [show (B * (h.1 : ℤ) + C * (h.2 : ℤ)) -
              (B * ((h.1 % d : ℕ) : ℤ) + C * ((h.2 % d : ℕ) : ℤ)) =
              B * ((h.1 : ℤ) - ((h.1 % d : ℕ) : ℤ)) +
              C * ((h.2 : ℤ) - ((h.2 % d : ℕ) : ℤ)) by ring]
          exact dvd_add (dvd_mul_of_dvd_right hmod1 B) (dvd_mul_of_dvd_right hmod2 C)
        have heq_sub : B * ((h.1 % d : ℕ) : ℤ) + C * ((h.2 % d : ℕ) : ℤ) =
            (B * (h.1 : ℤ) + C * (h.2 : ℤ)) -
              ((B * (h.1 : ℤ) + C * (h.2 : ℤ)) -
                (B * ((h.1 % d : ℕ) : ℤ) + C * ((h.2 % d : ℕ) : ℤ))) := by ring
        rw [heq_sub]
        exact dvd_sub hd2' hd_diff
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      rcases hxy with ⟨⟨hm1, hm2⟩, ⟨hd1, hd2⟩⟩
      exact Prod.ext
        (by rw [← Nat.div_add_mod x.1 d, ← Nat.div_add_mod y.1 d, hm1, hd1])
        (by rw [← Nat.div_add_mod x.2 d, ← Nat.div_add_mod y.2 d, hm2, hd2])
  calc ((Finset.range q₀ ×ˢ Finset.range q₀).filter _).card
      ≤ (quadKernelSet A B C d ×ˢ (Finset.range g ×ˢ Finset.range g)).card := hinj
    _ = (quadKernelSet A B C d).card * (g * g) := by
        simp only [Finset.card_product, Finset.card_range]
    _ ≤ d * (g * g) := Nat.mul_le_mul_right _ hd_le_card
    _ = g * q₀ := by rw [hq_eq]; ring

/-- **Lemma 5.5** (`eq:cSfbnd1`, odd modulus): for $q_0 \ge 1$ odd, $\gcd(r, q_0) = 1$, and
$\gcd(A, B, C, q_0) = 1$,
$$|\mathcal{S}_f(q_0, r; n, m)| \le q_0^{-1/2}.$$ -/
theorem lemma_5_5_odd (A B C : ℤ) {q₀ : ℕ} (hq : 0 < q₀) (hodd : Odd q₀)
    (r n m : ℤ) (hr : Nat.Coprime r.natAbs q₀)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₀)) = 1) :
    ‖expSumQuad A B C q₀ r n m‖ ≤ (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hgcd2 : Nat.gcd 2 q₀ = 1 := (Nat.coprime_two_left.mpr hodd).gcd_eq_one
  have hcard : (((Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
      (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
      (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)))).card : ℝ) ≤ q₀ := by
    have hnat := kernel_2r_card_le A B C hq r hr hprim
    rw [hgcd2, one_mul] at hnat
    exact_mod_cast hnat
  have hsq : ‖expSumQuad A B C q₀ r n m‖ ^ 2 ≤ (q₀ : ℝ)⁻¹ := by
    calc ‖expSumQuad A B C q₀ r n m‖ ^ 2
        ≤ _ := normSq_expSumQuad_le A B C hq r n m
      _ ≤ (q₀ : ℝ) / (q₀ : ℝ) ^ 2 := by gcongr
      _ = (q₀ : ℝ)⁻¹ := by
          have hqR : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq
          field_simp [hqR.ne']
  have hqR_nn : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg q₀
  have hrhs_sq : ((q₀ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (q₀ : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqR_nn]
    norm_num
    exact Real.rpow_neg_one (q₀ : ℝ)
  rw [← hrhs_sq] at hsq
  have hrhs_nn : 0 ≤ (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hqR_nn _
  nlinarith [norm_nonneg (expSumQuad A B C q₀ r n m)]

/-- **Lemma 5.5** (`eq:cSfbnd1`, general modulus): for any $q_0 \ge 1$ with $\gcd(r, q_0) = 1$
and $\gcd(A, B, C, q_0) = 1$,
$$|\mathcal{S}_f(q_0, r; n, m)| \le 2 q_0^{-1/2}.$$ -/
theorem lemma_5_5_general (A B C : ℤ) {q₀ : ℕ} (hq : 0 < q₀)
    (r n m : ℤ) (hr : Nat.Coprime r.natAbs q₀)
    (hprim : Nat.gcd A.natAbs (Nat.gcd B.natAbs (Nat.gcd C.natAbs q₀)) = 1) :
    ‖expSumQuad A B C q₀ r n m‖ ≤ 2 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hgcd2 : Nat.gcd 2 q₀ ≤ 2 := Nat.gcd_le_left q₀ (by norm_num)
  have hcard : (((Finset.range q₀ ×ˢ Finset.range q₀).filter (fun h : ℕ × ℕ ↦
      (q₀ : ℤ) ∣ 2 * r * (A * (h.1 : ℤ) + B * (h.2 : ℤ)) ∧
      (q₀ : ℤ) ∣ 2 * r * (B * (h.1 : ℤ) + C * (h.2 : ℤ)))).card : ℝ) ≤ 4 * q₀ := by
    have hnat : ((Finset.range q₀ ×ˢ Finset.range q₀).filter _).card ≤ 4 * q₀ :=
      (kernel_2r_card_le A B C hq r hr hprim).trans
        (Nat.mul_le_mul_right q₀ (hgcd2.trans (by norm_num)))
    exact_mod_cast hnat
  have hsq : ‖expSumQuad A B C q₀ r n m‖ ^ 2 ≤ 4 * (q₀ : ℝ)⁻¹ := by
    calc ‖expSumQuad A B C q₀ r n m‖ ^ 2
        ≤ _ := normSq_expSumQuad_le A B C hq r n m
      _ ≤ (4 * (q₀ : ℝ)) / (q₀ : ℝ) ^ 2 := by gcongr
      _ = 4 * (q₀ : ℝ)⁻¹ := by
          have hqR : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq
          field_simp [hqR.ne']
  have hqR_nn : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg q₀
  have hrhs_sq : (2 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 4 * (q₀ : ℝ)⁻¹ := by
    have hq_sq : ((q₀ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (q₀ : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqR_nn]
      norm_num
      exact Real.rpow_neg_one (q₀ : ℝ)
    rw [mul_pow, hq_sq]
    norm_num
  rw [← hrhs_sq] at hsq
  have hrhs_nn : 0 ≤ 2 * (q₀ : ℝ) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hqR_nn _)
  nlinarith [norm_nonneg (expSumQuad A B C q₀ r n m)]

/-- Sharpness at $q_0 = 2$ (v2 Lemma 5.30, `eq:cSfbnd1`): for **every** integral binary quadratic
form $f(k, \ell) = A k^2 + 2 B k \ell + C \ell^2$ (hence every member of the paper's family),
taking $q_0 = 2$, $r = 1$, $n = A$, $m = C$ makes the phase
$A k(k + 1) + 2 B k \ell + C \ell(\ell + 1)$ identically even, so every summand is $1$ and
$\mathcal{S}_f(2, 1; A, C) = 1 > 2^{-1/2}$. -/
theorem lemma_5_5_even_counterexample (A B C : ℤ) :
    expSumQuad A B C 2 1 A C = 1 := by
  have hterm : ∀ k ∈ Finset.range 2, ∀ l ∈ Finset.range 2,
      addCharMod 2 (1 * (A * (k : ℤ) ^ 2 + 2 * B * k * l + C * (l : ℤ) ^ 2) +
        A * k + C * l) = 1 := by
    intro k hk l hl
    rw [Finset.mem_range] at hk hl
    rw [← addCharMod_zero 2]
    refine addCharMod_periodic (by norm_num) _ 0 ?_
    have ek : k = 0 ∨ k = 1 := by omega
    have el : l = 0 ∨ l = 1 := by omega
    rcases ek with rfl | rfl <;> rcases el with rfl | rfl <;> push_cast <;> omega
  unfold expSumQuad
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hterm k hk l hl]
  norm_num

/-! ### Section 5.2: Elementary Kloosterman / Salié Fourth-Moment Bound ($q^{3/4}$) -/

/-- The twisted Kloosterman / Salié sum over $(\mathbb{Z}/p\mathbb{Z})^\times$:
$K_\chi(a, b; p) = \sum_{x \in (\mathbb{Z}/p\mathbb{Z})^\times} \chi(x) e_p(ax + bx^{-1})$. -/
@[expose] noncomputable def kloostermanSum (p : ℕ) [NeZero p] (χ : ZMod p → ℂ)
    (a b : ZMod p) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0),
    χ x * addCharMod p ((a * x + b * x⁻¹).val : ℤ)

private lemma addCharMod_zmod_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    addCharMod p (((x + y).val : ℤ)) =
      addCharMod p (x.val : ℤ) * addCharMod p (y.val : ℤ) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← addCharMod_add]
  refine addCharMod_periodic hp0 _ _ ?_
  have hcast : (((x + y).val : ℤ) : ZMod p) = ((x.val + y.val : ℤ) : ZMod p) := by
    simp
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm

private lemma addCharMod_zmod_neg {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    star (addCharMod p (x.val : ℤ)) = addCharMod p ((-x).val : ℤ) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [addCharMod_neg]
  refine addCharMod_periodic hp0 _ _ ?_
  have hcast : ((-((x.val : ℤ)) : ℤ) : ZMod p) = (((-x).val : ℤ) : ZMod p) := by
    simp
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm

private lemma sum_addCharMod_zmod_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    ∑ a : ZMod p, addCharMod p ((a * c).val : ℤ) = if c = 0 then (p : ℂ) else 0 := by
  have hp : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hbij : ∑ a : ZMod p, addCharMod p ((a * c).val : ℤ) =
      ∑ k ∈ Finset.range p, addCharMod p ((c.val : ℤ) * (k : ℤ)) := by
    refine Finset.sum_bij (fun a _ ↦ a.val) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_range.mpr (ZMod.val_lt a)
    · intro a₁ _ a₂ _ h
      exact ZMod.val_injective p h
    · intro k hk
      refine ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
    · intro a _
      refine addCharMod_periodic hp.ne_zero _ _ ?_
      have hcast : (((a * c).val : ℤ) : ZMod p) =
          ((((c.val : ℤ) * (a.val : ℤ)) : ℤ) : ZMod p) := by
        simp [mul_comm]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast.symm
  rw [hbij, sum_addCharMod_range hp.pos]
  by_cases hc : c = 0
  · subst hc; simp
  · have hndvd : ¬ (p : ℤ) ∣ (c.val : ℤ) := by
      intro hd
      have hdv : p ∣ c.val := Int.natCast_dvd_natCast.mp hd
      have h0 : (c.val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c.val p).mpr hdv
      rw [ZMod.natCast_zmod_val] at h0
      exact hc h0
    split_ifs; simp_all

/-- Elementary Kloosterman (1927) fourth-moment bound for prime $p$:
for any multiplicative $\chi : \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$ on
$(\mathbb{Z}/p\mathbb{Z})^\times$ with $\|\chi(x)\| = 1$ for $x \neq 0$,
and any $a \neq 0, b \neq 0$ in $\mathbb{Z}/p\mathbb{Z}$, $\|K_\chi(a, b; p)\| \le 2 p^{3/4}$. -/
theorem kloosterman_prime_bound {p : ℕ} [hp : Fact p.Prime] (χ : ZMod p → ℂ)
    (hχ_mul : ∀ x y : ZMod p, x ≠ 0 → y ≠ 0 → χ (x * y) = χ x * χ y)
    (hχ_norm : ∀ x : ZMod p, x ≠ 0 → ‖χ x‖ = 1)
    {a b : ZMod p} (ha : a ≠ 0) (_hb : b ≠ 0) :
    ‖kloostermanSum p χ a b‖ ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) := by
  have hp_prime : Nat.Prime p := hp.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  let S : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0)
  have hS_card : S.card = p - 1 := by
    have h0 : Finset.univ \ ({0} : Finset (ZMod p)) = S := by
      ext x; simp [S]
    rw [← h0, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card,
      Finset.card_singleton]
  -- Step 1: Scaling $x \mapsto u^{-1} x$ shows $\|K_\chi(u a, u^{-1} b)\| = \|K_\chi(a, b)\|$.
  have hscale : ∀ u ∈ S, ‖kloostermanSum p χ (u * a) (u⁻¹ * b)‖ = ‖kloostermanSum p χ a b‖ := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
    have hsum : kloostermanSum p χ (u * a) (u⁻¹ * b) =
        χ u⁻¹ * kloostermanSum p χ a b := by
      rw [kloostermanSum, kloostermanSum, Finset.mul_sum]
      refine Finset.sum_bij (fun x _ ↦ u * x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact mul_ne_zero hu0 hx
      · intro x₁ _ x₂ _ h
        exact mul_left_cancel₀ hu0 h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨u⁻¹ * y,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero hu0) hy⟩,
          by simp [← mul_assoc, mul_inv_cancel₀ hu0]⟩
      · intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
        have hux0 : u * x ≠ 0 := mul_ne_zero hu0 hx0
        have h1 : χ x = χ u⁻¹ * χ (u * x) := by
          rw [← hχ_mul u⁻¹ (u * x) (inv_ne_zero hu0) hux0, ← mul_assoc, inv_mul_cancel₀ hu0,
            one_mul]
        have harg : (u * a) * x + (u⁻¹ * b) * x⁻¹ = a * (u * x) + b * (u * x)⁻¹ := by
          rw [mul_inv_rev]
          ring
        rw [harg, h1]
        ring_nf
    rw [hsum, norm_mul, hχ_norm u⁻¹ (inv_ne_zero hu0), one_mul]
  -- Step 2: Lower bound on $\sum_{a', b'} \|K_\chi(a', b')\|^4$.
  have hlower : ((p - 1 : ℕ) : ℝ) * ‖kloostermanSum p χ a b‖ ^ 4 ≤
      ∑ a' : ZMod p, ∑ b' : ZMod p, ‖kloostermanSum p χ a' b'‖ ^ 4 := by
    let f : ZMod p → ZMod p × ZMod p := fun u ↦ (u * a, u⁻¹ * b)
    have hinj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, f u₁ = f u₂ → u₁ = u₂ := by
      intro u₁ _ u₂ _ h
      have h1 : u₁ * a = u₂ * a := congr_arg Prod.fst h
      exact mul_right_cancel₀ ha h1
    have hsub : S.image f ⊆ (Finset.univ : Finset (ZMod p × ZMod p)) := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p' : ZMod p × ZMod p ↦ ‖kloostermanSum p χ p'.1 p'.2‖ ^ 4)
      hsub (fun _ _ _ ↦ pow_nonneg (norm_nonneg _) 4)
    have himg : ∑ p' ∈ S.image f, ‖kloostermanSum p χ p'.1 p'.2‖ ^ 4 =
        ((p - 1 : ℕ) : ℝ) * ‖kloostermanSum p χ a b‖ ^ 4 := by
      rw [Finset.sum_image hinj]
      have hconst : ∀ u ∈ S, ‖kloostermanSum p χ (f u).1 (f u).2‖ ^ 4 =
          ‖kloostermanSum p χ a b‖ ^ 4 := fun u hu ↦ by rw [hscale u hu]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hS_card, nsmul_eq_mul]
    rw [himg, Fintype.sum_prod_type] at hle
    exact hle
  -- Step 3: Expand the 4th moment over $a', b'$.
  let Q := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q : (ZMod p × ZMod p) × (ZMod p × ZMod p) ↦
    q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ q.1.1⁻¹ + q.1.2⁻¹ = q.2.1⁻¹ + q.2.2⁻¹)
  have hmoment : (∑ a' : ZMod p, ∑ b' : ZMod p, ‖kloostermanSum p χ a' b'‖ ^ 4 : ℝ) ≤
      (p : ℝ) ^ 2 * (Q.card : ℝ) := by
    have hC : (∑ a' : ZMod p, ∑ b' : ZMod p, ((‖kloostermanSum p χ a' b'‖ ^ 4 : ℝ) : ℂ)) =
        (p : ℂ) ^ 2 * ∑ q ∈ Q,
          χ q.1.1 * χ q.1.2 * star (χ q.2.1) * star (χ q.2.2) := by
      have hexp : ∀ a' b' : ZMod p, ((‖kloostermanSum p χ a' b'‖ ^ 4 : ℝ) : ℂ) =
          ∑ x₁ ∈ S, ∑ x₂ ∈ S, ∑ x₃ ∈ S, ∑ x₄ ∈ S,
            (χ x₁ * χ x₂ * star (χ x₃) * star (χ x₄)) *
              (addCharMod p ((a' * (x₁ + x₂ - x₃ - x₄)).val : ℤ) *
                addCharMod p ((b' * (x₁⁻¹ + x₂⁻¹ - x₃⁻¹ - x₄⁻¹)).val : ℤ)) := by
        intro a' b'
        have hsq : ((‖kloostermanSum p χ a' b'‖ ^ 2 : ℝ) : ℂ) =
            kloostermanSum p χ a' b' * star (kloostermanSum p χ a' b') := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h4 : ((‖kloostermanSum p χ a' b'‖ ^ 4 : ℝ) : ℂ) =
            (kloostermanSum p χ a' b' * star (kloostermanSum p χ a' b')) *
              (kloostermanSum p χ a' b' * star (kloostermanSum p χ a' b')) := by
          rw [← hsq]
          push_cast; ring
        rw [h4, kloostermanSum]
        have hS_def : Finset.univ.filter (fun x : ZMod p ↦ x ≠ 0) = S := rfl
        rw [hS_def, star_sum]
        have h13 : (∑ x ∈ S, χ x * addCharMod p ((a' * x + b' * x⁻¹).val : ℤ)) *
            (∑ x ∈ S, star (χ x * addCharMod p ((a' * x + b' * x⁻¹).val : ℤ))) =
            ∑ x₁ ∈ S, ∑ x₃ ∈ S,
              (χ x₁ * addCharMod p ((a' * x₁ + b' * x₁⁻¹).val : ℤ)) *
                star (χ x₃ * addCharMod p ((a' * x₃ + b' * x₃⁻¹).val : ℤ)) :=
          Finset.sum_mul_sum _ _ _ _
        rw [h13]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun x₃ _ ↦
          Finset.sum_congr rfl fun x₄ _ ↦ ?_
        simp only [star_mul', addCharMod_zmod_neg]
        have he1 := addCharMod_zmod_add (a' * x₁ + b' * x₁⁻¹) (a' * x₂ + b' * x₂⁻¹)
        have he2 := addCharMod_zmod_add (-(a' * x₃ + b' * x₃⁻¹)) (-(a' * x₄ + b' * x₄⁻¹))
        have he12 := addCharMod_zmod_add (a' * x₁ + b' * x₁⁻¹ + (a' * x₂ + b' * x₂⁻¹))
          (-(a' * x₃ + b' * x₃⁻¹) + -(a' * x₄ + b' * x₄⁻¹))
        have ha_eq : (a' * x₁ + b' * x₁⁻¹ + (a' * x₂ + b' * x₂⁻¹)) +
            (-(a' * x₃ + b' * x₃⁻¹) + -(a' * x₄ + b' * x₄⁻¹)) =
            a' * (x₁ + x₂ - x₃ - x₄) + b' * (x₁⁻¹ + x₂⁻¹ - x₃⁻¹ - x₄⁻¹) := by ring
        have he3 := addCharMod_zmod_add (a' * (x₁ + x₂ - x₃ - x₄))
          (b' * (x₁⁻¹ + x₂⁻¹ - x₃⁻¹ - x₄⁻¹))
        calc (χ x₁ * addCharMod p ((a' * x₁ + b' * x₁⁻¹).val : ℤ)) *
              (star (χ x₃) * addCharMod p ((-(a' * x₃ + b' * x₃⁻¹)).val : ℤ)) *
              ((χ x₂ * addCharMod p ((a' * x₂ + b' * x₂⁻¹).val : ℤ)) *
                (star (χ x₄) * addCharMod p ((-(a' * x₄ + b' * x₄⁻¹)).val : ℤ)))
            = (χ x₁ * χ x₂ * star (χ x₃) * star (χ x₄)) *
                ((addCharMod p ((a' * x₁ + b' * x₁⁻¹).val : ℤ) *
                  addCharMod p ((a' * x₂ + b' * x₂⁻¹).val : ℤ)) *
                  (addCharMod p ((-(a' * x₃ + b' * x₃⁻¹)).val : ℤ) *
                    addCharMod p ((-(a' * x₄ + b' * x₄⁻¹)).val : ℤ))) := by ring
          _ = (χ x₁ * χ x₂ * star (χ x₃) * star (χ x₄)) *
                (addCharMod p ((a' * (x₁ + x₂ - x₃ - x₄)).val : ℤ) *
                  addCharMod p ((b' * (x₁⁻¹ + x₂⁻¹ - x₃⁻¹ - x₄⁻¹)).val : ℤ)) := by
              rw [← he1, ← he2, ← he12, ha_eq, he3]
      let T : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) := (S ×ˢ S) ×ˢ (S ×ˢ S)
      have hhexp : ∀ a' b' : ZMod p, ((‖kloostermanSum p χ a' b'‖ ^ 4 : ℝ) : ℂ) =
          ∑ q ∈ T,
            (χ q.1.1 * χ q.1.2 * star (χ q.2.1) * star (χ q.2.2)) *
              (addCharMod p ((a' * (q.1.1 + q.1.2 - q.2.1 - q.2.2)).val : ℤ) *
                addCharMod p ((b' * (q.1.1⁻¹ + q.1.2⁻¹ - q.2.1⁻¹ - q.2.2⁻¹)).val : ℤ)) := by
        intro a' b'
        rw [hexp a' b']
        symm
        dsimp only [T]
        rw [Finset.sum_product, Finset.sum_product]
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [Finset.sum_product]
      simp_rw [hhexp]
      have hswap2 : (∑ q ∈ T, ∑ a' : ZMod p, ∑ b' : ZMod p,
            (χ q.1.1 * χ q.1.2 * star (χ q.2.1) * star (χ q.2.2)) *
              (addCharMod p ((a' * (q.1.1 + q.1.2 - q.2.1 - q.2.2)).val : ℤ) *
                addCharMod p ((b' * (q.1.1⁻¹ + q.1.2⁻¹ - q.2.1⁻¹ - q.2.2⁻¹)).val : ℤ))) =
          ∑ q ∈ T,
            (χ q.1.1 * χ q.1.2 * star (χ q.2.1) * star (χ q.2.2)) *
              ((∑ a' : ZMod p, addCharMod p ((a' * (q.1.1 + q.1.2 - q.2.1 - q.2.2)).val : ℤ)) *
                (∑ b' : ZMod p,
                  addCharMod p ((b' * (q.1.1⁻¹ + q.1.2⁻¹ - q.2.1⁻¹ - q.2.2⁻¹)).val : ℤ))) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      have hswap1 : (∑ x ∈ T, ∑ a' : ZMod p, ∑ b' : ZMod p,
            (χ x.1.1 * χ x.1.2 * star (χ x.2.1) * star (χ x.2.2)) *
              (addCharMod p ((a' * (x.1.1 + x.1.2 - x.2.1 - x.2.2)).val : ℤ) *
                addCharMod p ((b' * (x.1.1⁻¹ + x.1.2⁻¹ - x.2.1⁻¹ - x.2.2⁻¹)).val : ℤ))) =
          ∑ a' : ZMod p, ∑ q ∈ T, ∑ b' : ZMod p,
            (χ q.1.1 * χ q.1.2 * star (χ q.2.1) * star (χ q.2.2)) *
              (addCharMod p ((a' * (q.1.1 + q.1.2 - q.2.1 - q.2.2)).val : ℤ) *
                addCharMod p ((b' * (q.1.1⁻¹ + q.1.2⁻¹ - q.2.1⁻¹ - q.2.2⁻¹)).val : ℤ)) :=
        Finset.sum_comm
      have hswap3 : (∑ a' : ZMod p, ∑ q ∈ T, ∑ b' : ZMod p,
            (χ q.1.1 * χ q.1.2 * star (χ q.2.1) * star (χ q.2.2)) *
              (addCharMod p ((a' * (q.1.1 + q.1.2 - q.2.1 - q.2.2)).val : ℤ) *
                addCharMod p ((b' * (q.1.1⁻¹ + q.1.2⁻¹ - q.2.1⁻¹ - q.2.2⁻¹)).val : ℤ))) =
          ∑ a' : ZMod p, ∑ b' : ZMod p, ∑ q ∈ T,
            (χ q.1.1 * χ q.1.2 * star (χ q.2.1) * star (χ q.2.2)) *
              (addCharMod p ((a' * (q.1.1 + q.1.2 - q.2.1 - q.2.2)).val : ℤ) *
                addCharMod p ((b' * (q.1.1⁻¹ + q.1.2⁻¹ - q.2.1⁻¹ - q.2.2⁻¹)).val : ℤ)) := by
        refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_comm
      rw [← hswap3, ← hswap1, hswap2]
      simp_rw [sum_addCharMod_zmod_mul]
      have hQ_eq : Q = T.filter (fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧
          q.1.1⁻¹ + q.1.2⁻¹ = q.2.1⁻¹ + q.2.2⁻¹) := rfl
      rw [hQ_eq, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hsub1 : q.1.1 + q.1.2 - q.2.1 - q.2.2 = 0 ↔ q.1.1 + q.1.2 = q.2.1 + q.2.2 := by
        rw [sub_sub, sub_eq_zero]
      have hsub2 : q.1.1⁻¹ + q.1.2⁻¹ - q.2.1⁻¹ - q.2.2⁻¹ = 0 ↔
          q.1.1⁻¹ + q.1.2⁻¹ = q.2.1⁻¹ + q.2.2⁻¹ := by
        rw [sub_sub, sub_eq_zero]
      simp only [hsub1, hsub2]
      by_cases h1 : q.1.1 + q.1.2 = q.2.1 + q.2.2 <;>
        by_cases h2 : q.1.1⁻¹ + q.1.2⁻¹ = q.2.1⁻¹ + q.2.2⁻¹
      · simp [h1, h2]; ring
      · simp [h1, h2]
      · simp [h1]
      · simp [h1, h2]
    have hnorm : ‖∑ a' : ZMod p, ∑ b' : ZMod p,
        ((‖kloostermanSum p χ a' b'‖ ^ 4 : ℝ) : ℂ)‖ =
        ∑ a' : ZMod p, ∑ b' : ZMod p, ‖kloostermanSum p χ a' b'‖ ^ 4 := by
      have hcast : ∑ a' : ZMod p, ∑ b' : ZMod p,
          ((‖kloostermanSum p χ a' b'‖ ^ 4 : ℝ) : ℂ) =
          (((∑ a' : ZMod p, ∑ b' : ZMod p, ‖kloostermanSum p χ a' b'‖ ^ 4 : ℝ) : ℂ)) := by
        simp only [Complex.ofReal_sum]
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦
        pow_nonneg (norm_nonneg _) 4
    rw [← hnorm, hC, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ q ∈ Q, ‖χ q.1.1 * χ q.1.2 * star (χ q.2.1) * star (χ q.2.2)‖ ≤ 1 := by
      intro q hq
      have hmem : q ∈ (S ×ˢ S) ×ˢ (S ×ˢ S) := (Finset.mem_filter.mp hq).1
      rcases Finset.mem_product.mp hmem with ⟨h12, h34⟩
      rcases Finset.mem_product.mp h12 with ⟨hx1, hx2⟩
      rcases Finset.mem_product.mp h34 with ⟨hx3, hx4⟩
      simp only [norm_mul, norm_star,
        hχ_norm _ (Finset.mem_filter.mp hx1).2,
        hχ_norm _ (Finset.mem_filter.mp hx2).2,
        hχ_norm _ (Finset.mem_filter.mp hx3).2,
        hχ_norm _ (Finset.mem_filter.mp hx4).2, mul_one, le_rfl]
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, le_rfl]
  -- Step 4: Bound $Q.\mathrm{card} \le 3 (p - 1)^2$.
  have hQ_card : Q.card ≤ 3 * (p - 1) ^ 2 := by
    have hfib : Q.card = ∑ u ∈ S ×ˢ S, (Q.filter (fun q ↦ q.1 = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun q hq ↦ (Finset.mem_product.mp
        (Finset.mem_filter.mp hq).1).1)
    rw [hfib]
    have hsplit : ∑ u ∈ S ×ˢ S, (Q.filter (fun q ↦ q.1 = u)).card =
        (∑ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0),
          (Q.filter (fun q ↦ q.1 = u)).card) +
        (∑ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 ≠ 0),
          (Q.filter (fun q ↦ q.1 = u)).card) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun u ↦ u.1 + u.2 = 0)]
    rw [hsplit]
    have hzero_le : ∀ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0),
        (Q.filter (fun q ↦ q.1 = u)).card ≤ p - 1 := by
      intro u hu
      have hu0 : u.1 + u.2 = 0 := (Finset.mem_filter.mp hu).2
      have hinj : ∀ q₁ ∈ Q.filter (fun q ↦ q.1 = u),
          ∀ q₂ ∈ Q.filter (fun q ↦ q.1 = u), q₁.2.1 = q₂.2.1 → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ h21
        have hq₁Q := (Finset.mem_filter.mp hq₁).1
        have hq₂Q := (Finset.mem_filter.mp hq₂).1
        have h1_eq : q₁.1 = q₂.1 :=
          (Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm
        have hs1 : q₁.2.1 + q₁.2.2 = 0 := by
          rw [← (Finset.mem_filter.mp hq₁Q).2.1, (Finset.mem_filter.mp hq₁).2, hu0]
        have hs2 : q₂.2.1 + q₂.2.2 = 0 := by
          rw [← (Finset.mem_filter.mp hq₂Q).2.1, (Finset.mem_filter.mp hq₂).2, hu0]
        have h22 : q₁.2.2 = q₂.2.2 := by
          calc q₁.2.2 = -q₁.2.1 := eq_neg_of_add_eq_zero_right hs1
            _ = -q₂.2.1 := by rw [h21]
            _ = q₂.2.2 := (eq_neg_of_add_eq_zero_right hs2).symm
        exact Prod.ext h1_eq (Prod.ext h21 h22)
      have hsub : (Q.filter (fun q ↦ q.1 = u)).image (fun q ↦ q.2.1) ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
        have hqQ := (Finset.mem_filter.mp hq).1
        exact (Finset.mem_product.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hqQ).1).2).1
      calc (Q.filter (fun q ↦ q.1 = u)).card
          = ((Q.filter (fun q ↦ q.1 = u)).image (fun q ↦ q.2.1)).card :=
              (Finset.card_image_of_injOn (fun q₁ hq₁ q₂ hq₂ ↦ hinj q₁ hq₁ q₂ hq₂)).symm
        _ ≤ S.card := Finset.card_le_card hsub
        _ = p - 1 := hS_card
    have hzero_cnt : ((S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0)).card ≤ p - 1 := by
      have hinj : ∀ u₁ ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0),
          ∀ u₂ ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0), u₁.1 = u₂.1 → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ h1
        have hs1 := (Finset.mem_filter.mp hu₁).2
        have hs2 := (Finset.mem_filter.mp hu₂).2
        have h2 : u₁.2 = u₂.2 := by
          calc u₁.2 = -u₁.1 := eq_neg_of_add_eq_zero_right hs1
            _ = -u₂.1 := by rw [h1]
            _ = u₂.2 := (eq_neg_of_add_eq_zero_right hs2).symm
        exact Prod.ext h1 h2
      have hsub : ((S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0)).image Prod.fst ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hu).1).1
      calc ((S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0)).card
          = (((S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0)).image Prod.fst).card :=
              (Finset.card_image_of_injOn (fun u₁ h₁ u₂ h₂ ↦ hinj u₁ h₁ u₂ h₂)).symm
        _ ≤ S.card := Finset.card_le_card hsub
        _ = p - 1 := hS_card
    have hsum_zero : ∑ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0),
        (Q.filter (fun q ↦ q.1 = u)).card ≤ (p - 1) ^ 2 := by
      calc ∑ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0),
            (Q.filter (fun q ↦ q.1 = u)).card
          ≤ ∑ _u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0), (p - 1) :=
              Finset.sum_le_sum hzero_le
        _ = ((S ×ˢ S).filter (fun u ↦ u.1 + u.2 = 0)).card * (p - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_right _ hzero_cnt
        _ = (p - 1) ^ 2 := (sq (p - 1)).symm
    have hnz_le : ∀ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 ≠ 0),
        (Q.filter (fun q ↦ q.1 = u)).card ≤ 2 := by
      intro u hu
      have hu_mem := (Finset.mem_filter.mp hu).1
      have hu_nz : u.1 + u.2 ≠ 0 := (Finset.mem_filter.mp hu).2
      have hu1_nz : u.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hu_mem).1).2
      have hu2_nz : u.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hu_mem).2).2
      have hsub : Q.filter (fun q ↦ q.1 = u) ⊆ {(u, (u.1, u.2)), (u, (u.2, u.1))} := by
        intro q hq
        have hqQ := (Finset.mem_filter.mp hq).1
        have hq1 : q.1 = u := (Finset.mem_filter.mp hq).2
        have hq_mem := (Finset.mem_filter.mp hqQ).1
        have h3_nz : q.2.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_product.mp hq_mem).2).1).2
        have h4_nz : q.2.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_product.mp hq_mem).2).2).2
        have hsum_eq : u.1 + u.2 = q.2.1 + q.2.2 := by
          rw [← hq1]; exact (Finset.mem_filter.mp hqQ).2.1
        have hinv_eq : u.1⁻¹ + u.2⁻¹ = q.2.1⁻¹ + q.2.2⁻¹ := by
          rw [← hq1]; exact (Finset.mem_filter.mp hqQ).2.2
        have hmul1 : (u.1⁻¹ + u.2⁻¹) * (u.1 * u.2) = u.1 + u.2 := by
          calc (u.1⁻¹ + u.2⁻¹) * (u.1 * u.2)
              = (u.1⁻¹ * u.1) * u.2 + u.1 * (u.2⁻¹ * u.2) := by ring
            _ = 1 * u.2 + u.1 * 1 := by
                rw [inv_mul_cancel₀ hu1_nz, inv_mul_cancel₀ hu2_nz]
            _ = u.1 + u.2 := by ring
        have hmul2 : (q.2.1⁻¹ + q.2.2⁻¹) * (q.2.1 * q.2.2) = q.2.1 + q.2.2 := by
          calc (q.2.1⁻¹ + q.2.2⁻¹) * (q.2.1 * q.2.2)
              = (q.2.1⁻¹ * q.2.1) * q.2.2 + q.2.1 * (q.2.2⁻¹ * q.2.2) := by ring
            _ = 1 * q.2.2 + q.2.1 * 1 := by
                rw [inv_mul_cancel₀ h3_nz, inv_mul_cancel₀ h4_nz]
            _ = q.2.1 + q.2.2 := by ring
        have hprod_eq : u.1 * u.2 = q.2.1 * q.2.2 := by
          have hmul : (u.1 + u.2) * (q.2.1 * q.2.2) = (u.1 + u.2) * (u.1 * u.2) := by
            calc (u.1 + u.2) * (q.2.1 * q.2.2)
                = ((u.1⁻¹ + u.2⁻¹) * (u.1 * u.2)) * (q.2.1 * q.2.2) := by rw [hmul1]
              _ = ((q.2.1⁻¹ + q.2.2⁻¹) * (q.2.1 * q.2.2)) * (u.1 * u.2) := by
                  rw [hinv_eq]; ring
              _ = (q.2.1 + q.2.2) * (u.1 * u.2) := by rw [hmul2]
              _ = (u.1 + u.2) * (u.1 * u.2) := by rw [hsum_eq]
          exact (mul_left_cancel₀ hu_nz hmul).symm
        have hquad : (q.2.1 - u.1) * (q.2.1 - u.2) = 0 := by
          calc (q.2.1 - u.1) * (q.2.1 - u.2)
              = q.2.1 ^ 2 - (u.1 + u.2) * q.2.1 + u.1 * u.2 := by ring
            _ = q.2.1 ^ 2 - (q.2.1 + q.2.2) * q.2.1 + q.2.1 * q.2.2 := by
                rw [hsum_eq, hprod_eq]
            _ = 0 := by ring
        rcases mul_eq_zero.mp hquad with h31 | h32
        · have h3 : q.2.1 = u.1 := sub_eq_zero.mp h31
          have h4 : q.2.2 = u.2 := by
            rw [h3] at hsum_eq
            exact add_left_cancel hsum_eq.symm
          have hq_eq : q = (u, (u.1, u.2)) := Prod.ext hq1 (Prod.ext h3 h4)
          simp [hq_eq]
        · have h3 : q.2.1 = u.2 := sub_eq_zero.mp h32
          have h4 : q.2.2 = u.1 := by
            rw [h3, add_comm u.1 u.2] at hsum_eq
            exact add_left_cancel hsum_eq.symm
          have hq_eq : q = (u, (u.2, u.1)) := Prod.ext hq1 (Prod.ext h3 h4)
          simp [hq_eq]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hsum_nz : ∑ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 ≠ 0),
        (Q.filter (fun q ↦ q.1 = u)).card ≤ 2 * (p - 1) ^ 2 := by
      calc ∑ u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 ≠ 0),
            (Q.filter (fun q ↦ q.1 = u)).card
          ≤ ∑ _u ∈ (S ×ˢ S).filter (fun u ↦ u.1 + u.2 ≠ 0), 2 :=
              Finset.sum_le_sum hnz_le
        _ = ((S ×ˢ S).filter (fun u ↦ u.1 + u.2 ≠ 0)).card * 2 := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (S ×ˢ S).card * 2 := Nat.mul_le_mul_right 2 (Finset.card_filter_le _ _)
        _ = 2 * (p - 1) ^ 2 := by rw [Finset.card_product, hS_card]; ring
    omega
  -- Step 5: Combine lower and upper bounds on the 4th moment.
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 1 < p := hp_prime.one_lt
    exact_mod_cast (by omega : 0 < p - 1)
  have hpow4 : ‖kloostermanSum p χ a b‖ ^ 4 ≤ (2 * (p : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by
    have h1 : ((p - 1 : ℕ) : ℝ) * ‖kloostermanSum p χ a b‖ ^ 4 ≤
        (p : ℝ) ^ 2 * (3 * ((p - 1 : ℕ) : ℝ) ^ 2) :=
      hlower.trans (hmoment.trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hQ_card) (sq_nonneg _)))
    have h2 : ‖kloostermanSum p χ a b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) := by
      have hmul : ((p - 1 : ℕ) : ℝ) * ‖kloostermanSum p χ a b‖ ^ 4 ≤
          ((p - 1 : ℕ) : ℝ) * (3 * (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_left hmul hp1_pos
    have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast Nat.sub_le p 1
    have h3 : 3 * (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) ≤ 16 * (p : ℝ) ^ 3 := by
      nlinarith [sq_nonneg (p : ℝ)]
    have h4 : (2 * (p : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = 16 * (p : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hp_pos.le]
      norm_num
    linarith
  have hrhs_nn : 0 ≤ 2 * (p : ℝ) ^ (3 / 4 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg hp_pos.le _)
  exact le_of_pow_le_pow_left₀ (by norm_num) hrhs_nn hpow4

end Papers.arxiv_1205_4416
