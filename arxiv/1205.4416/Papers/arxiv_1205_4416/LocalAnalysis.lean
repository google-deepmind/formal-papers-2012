/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local Analysis: Binary Quadratic Form Congruences (Section 5.2)

- **Lemma 5.10** (`eq:fincK`): $O(1)$ bound on equivalent forms in a fixed class $\mathcal{K}$
  lying in the dyadic family $\mathfrak{F}$,
- **Lemma 5.11** (`eq:cKzBnd`): $2^{\omega(z_1)} (z_1, k^2)^{1/2}$ bound on solutions to
  $B^2 \equiv -k^2 \pmod{z_1}$,
- **Lemma 5.12** (`lem:kEllD`): local square factorization of primitive binary quadratic forms,
- **Lemma 5.13** (`eq:nmUpToM`): counting solutions $(m, n) \in [0, M)^2$ to
  $A m^2 + 2 B m n + C n^2 \equiv 0 \pmod d$.
-/

public section

namespace Papers.arxiv_1205_4416

private lemma crt_pair {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) (a₁ a₂ : ℤ) :
    ∃ a : ℤ, (q₁ : ℤ) ∣ a - a₁ ∧ (q₂ : ℤ) ∣ a - a₂ := by
  have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ := by
    have h := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop] at h
    exact mod_cast h
  refine ⟨a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂), ?_, ?_⟩
  · refine ⟨(a₂ - a₁) * Nat.gcdA q₁ q₂, ?_⟩
    calc a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) - a₁
        = a₁ * (((q₂ : ℤ) * Nat.gcdB q₁ q₂) - 1) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) := by ring
      _ = a₁ * (-((q₁ : ℤ) * Nat.gcdA q₁ q₂)) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) := by
          rw [show (q₂ : ℤ) * Nat.gcdB q₁ q₂ - 1 = -((q₁ : ℤ) * Nat.gcdA q₁ q₂) by linarith]
      _ = (q₁ : ℤ) * ((a₂ - a₁) * Nat.gcdA q₁ q₂) := by ring
  · refine ⟨(a₁ - a₂) * Nat.gcdB q₁ q₂, ?_⟩
    calc a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) - a₂
        = a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * (((q₁ : ℤ) * Nat.gcdA q₁ q₂) - 1) := by ring
      _ = a₁ * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) + a₂ * (-((q₂ : ℤ) * Nat.gcdB q₁ q₂)) := by
          rw [show (q₁ : ℤ) * Nat.gcdA q₁ q₂ - 1 = -((q₂ : ℤ) * Nat.gcdB q₁ q₂) by linarith]
      _ = (q₂ : ℤ) * ((a₁ - a₂) * Nat.gcdB q₁ q₂) := by ring

private lemma inv_mod_pow {p e : ℕ} (hp : Nat.Prime p) (X : ℤ) (hpX : ¬ (p : ℤ) ∣ X) :
    ∃ xInv : ℤ, (p ^ e : ℤ) ∣ X * xInv - 1 := by
  have hcop : Nat.Coprime X.natAbs (p ^ e) := by
    refine Nat.Coprime.pow_right e ?_
    exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hpX (Int.ofNat_dvd_left.mpr h)).symm
  have hbez := Nat.gcd_eq_gcd_ab X.natAbs (p ^ e)
  rw [hcop] at hbez
  refine ⟨if 0 ≤ X then Nat.gcdA X.natAbs (p ^ e) else -Nat.gcdA X.natAbs (p ^ e),
    -Nat.gcdB X.natAbs (p ^ e), ?_⟩
  rcases le_or_gt 0 X with hX | hX
  · simp only [hX, ↓reduceIte]
    have hX' : (X.natAbs : ℤ) = X := Int.natAbs_of_nonneg hX
    rw [hX'] at hbez; push_cast at hbez; linarith
  · have hnot : ¬ 0 ≤ X := not_le.mpr hX
    simp only [hnot, ↓reduceIte]
    have hX' : (X.natAbs : ℤ) = -X := Int.ofNat_natAbs_of_nonpos hX.le
    rw [hX'] at hbez; push_cast at hbez; linarith

private lemma lemma_5_12_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e)
    (A B C : ℤ) (hprim : Int.gcd A (Int.gcd B C) = 1) (hd : (p ^ e : ℤ) ∣ A * C - B ^ 2) :
    ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ (p ^ e)) = 1 ∧
      ∀ m n : ℤ, (p ^ e : ℤ) ∣ A * m ^ 2 + 2 * B * m * n + C * n ^ 2 →
        (p ^ e : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  have hpZ : (p : ℤ) ∣ (p ^ e : ℤ) := by
    exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
  by_cases hpA : (p : ℤ) ∣ A
  · have hpC : ¬ (p : ℤ) ∣ C := by
      intro hpC
      have hpB2 : (p : ℤ) ∣ B ^ 2 := by
        have h1 : (p : ℤ) ∣ A * C - B ^ 2 := dvd_trans hpZ hd
        have h2 : (p : ℤ) ∣ A * C := dvd_mul_of_dvd_left hpA C
        exact (dvd_sub_right h2).mp h1
      have hpB : (p : ℤ) ∣ B := by
        have hpB_nat : p ∣ B.natAbs ^ 2 := by
          rw [← Int.natAbs_pow]
          exact Int.ofNat_dvd_left.mp hpB2
        exact Int.ofNat_dvd_left.mpr (hp.dvd_of_dvd_pow hpB_nat)
      have hdvd_gcd : p ∣ Int.gcd A (Int.gcd B C) := by
        refine Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpA)
          (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpB) (Int.ofNat_dvd_left.mp hpC))
      rw [hprim] at hdvd_gcd
      exact hp.not_dvd_one hdvd_gcd
    rcases inv_mod_pow hp C hpC with ⟨cInv, hcInv⟩
    refine ⟨cInv * B, 1, by simp, fun m n hdiv ↦ ?_⟩
    have hmul : (p ^ e : ℤ) ∣ cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) :=
      dvd_mul_of_dvd_right hdiv cInv
    have hAC : (p ^ e : ℤ) ∣ C * cInv * A - A := by
      have : C * cInv * A - A = (C * cInv - 1) * A := by ring
      rw [this]; exact dvd_mul_of_dvd_left hcInv A
    have hB2 : (p ^ e : ℤ) ∣ (cInv * B) ^ 2 - cInv * A := by
      have : (cInv * B) ^ 2 - cInv * A =
          cInv ^ 2 * (B ^ 2 - A * C) + cInv * (C * cInv * A - A) := by ring
      rw [this]
      refine dvd_add (dvd_mul_of_dvd_right (by
        have h' : B ^ 2 - A * C = -(A * C - B ^ 2) := by ring
        rw [h']; exact dvd_neg.mpr hd) _) (dvd_mul_of_dvd_right hAC _)
    have hdiff : (p ^ e : ℤ) ∣ (m * (cInv * B) + n * 1) ^ 2 -
        cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) := by
      have : (m * (cInv * B) + n * 1) ^ 2 -
          cInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) =
          m ^ 2 * ((cInv * B) ^ 2 - cInv * A) - n ^ 2 * (C * cInv - 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hB2 _) (dvd_mul_of_dvd_right hcInv _)
    exact (dvd_sub_left hmul).mp hdiff
  · rcases inv_mod_pow hp A hpA with ⟨aInv, haInv⟩
    refine ⟨1, aInv * B, by simp, fun m n hdiv ↦ ?_⟩
    have hmul : (p ^ e : ℤ) ∣ aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) :=
      dvd_mul_of_dvd_right hdiv aInv
    have hAC : (p ^ e : ℤ) ∣ A * aInv * C - C := by
      have : A * aInv * C - C = (A * aInv - 1) * C := by ring
      rw [this]; exact dvd_mul_of_dvd_left haInv C
    have hB2 : (p ^ e : ℤ) ∣ (aInv * B) ^ 2 - aInv * C := by
      have : (aInv * B) ^ 2 - aInv * C =
          aInv ^ 2 * (B ^ 2 - A * C) + aInv * (A * aInv * C - C) := by ring
      rw [this]
      refine dvd_add (dvd_mul_of_dvd_right (by
        have h' : B ^ 2 - A * C = -(A * C - B ^ 2) := by ring
        rw [h']; exact dvd_neg.mpr hd) _) (dvd_mul_of_dvd_right hAC _)
    have hdiff : (p ^ e : ℤ) ∣ (m * 1 + n * (aInv * B)) ^ 2 -
        aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) := by
      have : (m * 1 + n * (aInv * B)) ^ 2 -
          aInv * (A * m ^ 2 + 2 * B * m * n + C * n ^ 2) =
          n ^ 2 * ((aInv * B) ^ 2 - aInv * C) - m ^ 2 * (A * aInv - 1) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hB2 _) (dvd_mul_of_dvd_right haInv _)
    exact (dvd_sub_left hmul).mp hdiff

private lemma coprime_three_mul {a b : ℤ} {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (h1 : Int.gcd a (Int.gcd b q₁) = 1) (h2 : Int.gcd a (Int.gcd b q₂) = 1) :
    Int.gcd a (Int.gcd b (q₁ * q₂)) = 1 := by
  by_contra hne
  let g := Int.gcd a (Int.gcd b (q₁ * q₂))
  have hq_pos : 0 < ((q₁ : ℤ) * (q₂ : ℤ)).natAbs := by
    rw [Int.natAbs_pos, ne_eq, mul_eq_zero, Int.natCast_eq_zero, not_or]
    exact ⟨by omega, by omega⟩
  have hg_pos : 0 < g :=
    Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hq_pos)
  have hg_gt : 1 < g := Nat.lt_of_le_of_ne hg_pos (Ne.symm hne)
  let p := g.minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg_gt.ne'
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hpa : (p : ℤ) ∣ a := Int.ofNat_dvd_left.mpr (dvd_trans hpg (Nat.gcd_dvd_left _ _))
  have hpbq : p ∣ Int.gcd b (q₁ * q₂) := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpb : (p : ℤ) ∣ b := Int.ofNat_dvd_left.mpr (dvd_trans hpbq (Nat.gcd_dvd_left _ _))
  have hpq : p ∣ q₁ * q₂ := dvd_trans hpbq (Nat.gcd_dvd_right _ _)
  rcases hp.dvd_mul.mp hpq with hp1 | hp2
  · have hpd : p ∣ Int.gcd a (Int.gcd b q₁) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpa) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpb) hp1)
    rw [h1] at hpd
    exact hp.not_dvd_one hpd
  · have hpd : p ∣ Int.gcd a (Int.gcd b q₂) :=
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpa) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpb) hp2)
    rw [h2] at hpd
    exact hp.not_dvd_one hpd

private lemma gcd_three_of_congr {k ℓ k₁ ℓ₁ : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hk : (q : ℤ) ∣ k - k₁) (hℓ : (q : ℤ) ∣ ℓ - ℓ₁)
    (hgcd : Int.gcd k₁ (Int.gcd ℓ₁ q) = 1) :
    Int.gcd k (Int.gcd ℓ q) = 1 := by
  by_contra hne
  let g := Int.gcd k (Int.gcd ℓ q)
  have hg_pos : 0 < g :=
    Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_right _ hq)
  let r := g.minFac
  have hr : Nat.Prime r := Nat.minFac_prime hne
  have hrg : r ∣ g := Nat.minFac_dvd g
  have hrk : (r : ℤ) ∣ k := Int.ofNat_dvd_left.mpr (dvd_trans hrg (Nat.gcd_dvd_left _ _))
  have hrℓq : r ∣ Int.gcd ℓ q := dvd_trans hrg (Nat.gcd_dvd_right _ _)
  have hrℓ : (r : ℤ) ∣ ℓ := Int.ofNat_dvd_left.mpr (dvd_trans hrℓq (Nat.gcd_dvd_left _ _))
  have hrq : r ∣ q := dvd_trans hrℓq (Nat.gcd_dvd_right _ _)
  have hrk₁ : (r : ℤ) ∣ k₁ := (dvd_sub_right hrk).mp (dvd_trans (Int.ofNat_dvd.mpr hrq) hk)
  have hrℓ₁ : (r : ℤ) ∣ ℓ₁ := (dvd_sub_right hrℓ).mp (dvd_trans (Int.ofNat_dvd.mpr hrq) hℓ)
  have hrd : r ∣ Int.gcd k₁ (Int.gcd ℓ₁ q) :=
    Nat.dvd_gcd (Int.ofNat_dvd_left.mp hrk₁) (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hrℓ₁) hrq)
  rw [hgcd] at hrd
  exact hr.not_dvd_one hrd

private lemma sq_lin_dvd_of_congr {k ℓ k₁ ℓ₁ m n : ℤ} {q : ℕ}
    (hk : (q : ℤ) ∣ k - k₁) (hℓ : (q : ℤ) ∣ ℓ - ℓ₁)
    (hdiv : (q : ℤ) ∣ (m * k₁ + n * ℓ₁) ^ 2) :
    (q : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  have hlin : (q : ℤ) ∣ (m * k + n * ℓ) - (m * k₁ + n * ℓ₁) := by
    have : (m * k + n * ℓ) - (m * k₁ + n * ℓ₁) = m * (k - k₁) + n * (ℓ - ℓ₁) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hk m) (dvd_mul_of_dvd_right hℓ n)
  have hdiff : (q : ℤ) ∣ (m * k + n * ℓ) ^ 2 - (m * k₁ + n * ℓ₁) ^ 2 := by
    have : (m * k + n * ℓ) ^ 2 - (m * k₁ + n * ℓ₁) ^ 2 =
        ((m * k + n * ℓ) - (m * k₁ + n * ℓ₁)) * ((m * k + n * ℓ) + (m * k₁ + n * ℓ₁)) := by
      ring
    rw [this]
    exact dvd_mul_of_dvd_left hlin _
  exact (dvd_sub_left hdiv).mp hdiff

/-- **Lemma 5.12** (`lem:kEllD` of Bourgain–Kontorovich):
Fix $(A, B, C) = 1$ and $d \ge 1$ with $d \mid A C - B^2$. Then there exist integers
$k, \ell$ with $\gcd(k, \ell, d) = 1$ such that whenever $d \mid A m^2 + 2 B m n + C n^2$,
we have $d \mid (m k + n \ell)^2$. -/
theorem lemma_5_12 (A B C : ℤ) (d : ℕ) (hd_pos : 1 ≤ d)
    (hprim : Int.gcd A (Int.gcd B C) = 1) (hd : (d : ℤ) ∣ A * C - B ^ 2) :
    ∃ k ℓ : ℤ, Int.gcd k (Int.gcd ℓ d) = 1 ∧
      ∀ m n : ℤ, (d : ℤ) ∣ A * m ^ 2 + 2 * B * m * n + C * n ^ 2 →
        (d : ℤ) ∣ (m * k + n * ℓ) ^ 2 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨1, 0, by simp, fun m n _ ↦ one_dvd _⟩
    · have hd_gt : 1 < d := Nat.lt_of_le_of_ne hd_pos (Ne.symm hd1)
      let p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      let e := d.factorization p
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) hpd
      let q₁ := p ^ e
      let q₂ := d / q₁
      have hq₁_dvd : q₁ ∣ d := Nat.ordProj_dvd d p
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow _ _ hp.pos
      have hd_eq : q₁ * q₂ = d := Nat.mul_div_cancel' hq₁_dvd
      have hq₂_pos : 1 ≤ q₂ :=
        Nat.one_le_iff_ne_zero.mpr (by intro h0; rw [h0, mul_zero] at hd_eq; omega)
      have hcop : Nat.Coprime q₁ q₂ := by
        refine Nat.Coprime.pow_left e ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
      have hq₂_lt : q₂ < d := by
        have h1 : 1 < q₁ := Nat.one_lt_pow (by omega) hp.one_lt
        calc q₂ = 1 * q₂ := (one_mul _).symm
          _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_right h1 hq₂_pos
          _ = d := hd_eq
      have hd1' : (q₁ : ℤ) ∣ A * C - B ^ 2 :=
        dvd_trans (Int.ofNat_dvd.mpr hq₁_dvd) hd
      have hd2' : (q₂ : ℤ) ∣ A * C - B ^ 2 :=
        dvd_trans (Int.ofNat_dvd.mpr ⟨q₁, by rw [mul_comm, hd_eq]⟩) hd
      rcases lemma_5_12_prime_pow hp he_pos A B C hprim hd1' with ⟨k₁, ℓ₁, hgcd1, hk1⟩
      rcases ih q₂ hq₂_lt hq₂_pos hd2' with ⟨k₂, ℓ₂, hgcd2, hk2⟩
      rcases crt_pair hcop k₁ k₂ with ⟨k, hk_q₁, hk_q₂⟩
      rcases crt_pair hcop ℓ₁ ℓ₂ with ⟨ℓ, hℓ_q₁, hℓ_q₂⟩
      refine ⟨k, ℓ, ?_, fun m n hdiv ↦ ?_⟩
      · have hg1 := gcd_three_of_congr hq₁_pos hk_q₁ hℓ_q₁ hgcd1
        have hg2 := gcd_three_of_congr hq₂_pos hk_q₂ hℓ_q₂ hgcd2
        rw [← hd_eq]
        exact coprime_three_mul hq₁_pos hq₂_pos hg1 hg2
      · have hdiv1 : (q₁ : ℤ) ∣ (m * k + n * ℓ) ^ 2 :=
          sq_lin_dvd_of_congr hk_q₁ hℓ_q₁
            (hk1 m n (dvd_trans (Int.ofNat_dvd.mpr hq₁_dvd) hdiv))
        have hdiv2 : (q₂ : ℤ) ∣ (m * k + n * ℓ) ^ 2 :=
          sq_lin_dvd_of_congr hk_q₂ hℓ_q₂
            (hk2 m n (dvd_trans (Int.ofNat_dvd.mpr ⟨q₁, by rw [mul_comm, hd_eq]⟩) hdiv))
        have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ := by
          have h := Nat.gcd_eq_gcd_ab q₁ q₂
          rw [hcop] at h
          exact mod_cast h
        rcases hdiv1 with ⟨u₁, hu₁⟩
        rcases hdiv2 with ⟨u₂, hu₂⟩
        rw [← hd_eq]
        refine ⟨u₂ * Nat.gcdA q₁ q₂ + u₁ * Nat.gcdB q₁ q₂, ?_⟩
        push_cast
        calc (m * k + n * ℓ) ^ 2
            = (m * k + n * ℓ) ^ 2 *
                ((q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
              rw [← hbez]; simp
          _ = (m * k + n * ℓ) ^ 2 * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) +
              (m * k + n * ℓ) ^ 2 * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) := by ring
          _ = ((q₂ : ℤ) * u₂) * ((q₁ : ℤ) * Nat.gcdA q₁ q₂) +
              ((q₁ : ℤ) * u₁) * ((q₂ : ℤ) * Nat.gcdB q₁ q₂) := by
              nth_rw 1 [hu₂]; rw [hu₁]
          _ = (q₁ : ℤ) * (q₂ : ℤ) * (u₂ * Nat.gcdA q₁ q₂ + u₁ * Nat.gcdB q₁ q₂) := by ring

private lemma exists_sqrt_ceil_dvd {d : ℕ} (hd : 1 ≤ d) :
    ∃ d₁ : ℕ, 1 ≤ d₁ ∧ d₁ ∣ d ∧ d ∣ d₁ ^ 2 ∧
      ∀ x : ℤ, (d : ℤ) ∣ x ^ 2 → (d₁ : ℤ) ∣ x := by
  let d₁ : ℕ := ∏ p ∈ d.primeFactors, p ^ ((d.factorization p + 1) / 2)
  have hd_ne : d ≠ 0 := by omega
  have hd₁_pos : 1 ≤ d₁ := by
    refine Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hd₁_ne : d₁ ≠ 0 := by omega
  have hfac_d₁ : ∀ q, d₁.factorization q =
      if q ∈ d.primeFactors then (d.factorization q + 1) / 2 else 0 := by
    intro q
    have hprod := Nat.factorization_prod
      (fun p (hp : p ∈ d.primeFactors) ↦ pow_ne_zero ((d.factorization p + 1) / 2)
        (Nat.prime_of_mem_primeFactors hp).ne_zero)
    dsimp only [d₁]
    have hsum_eq : (∏ p ∈ d.primeFactors, p ^ ((d.factorization p + 1) / 2)).factorization q =
        ∑ x ∈ d.primeFactors, (d.factorization x + 1) / 2 * x.factorization q := by
      simp [hprod]
    rw [hsum_eq]
    have hterm : ∀ x ∈ d.primeFactors,
        (d.factorization x + 1) / 2 * x.factorization q =
          if x = q then (d.factorization x + 1) / 2 else 0 := by
      intro x hx
      rw [(Nat.prime_of_mem_primeFactors hx).factorization, Finsupp.single_apply]
      by_cases hxq : x = q
      · simp [hxq]
      · simp [hxq, Ne.symm hxq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  refine ⟨d₁, hd₁_pos, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [← Nat.factorization_le_iff_dvd hd₁_ne hd_ne]
    intro q
    rw [hfac_d₁ q]
    split_ifs with hq
    · have hpos : 1 ≤ d.factorization q :=
        (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hq) hd_ne
          (Nat.dvd_of_mem_primeFactors hq))
      omega
    · exact Nat.zero_le _
  · rw [← Nat.factorization_le_iff_dvd hd_ne (pow_ne_zero 2 hd₁_ne)]
    intro q
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hfac_d₁ q]
    split_ifs with hq
    · omega
    · by_cases hqp : Nat.Prime q
      · have : ¬ q ∣ d := fun hdvd ↦ hq (Nat.mem_primeFactors.mpr ⟨hqp, hdvd, hd_ne⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd this]
      · rw [Nat.factorization_eq_zero_of_not_prime d hqp]
  · by_cases hx0 : x = 0
    · subst hx0; exact dvd_zero _
    · have hx_ne : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
      have hd_nat : d ∣ x.natAbs ^ 2 := by
        rw [← Int.natAbs_pow]
        exact Int.ofNat_dvd_left.mp hx
      have hle := (Nat.factorization_le_iff_dvd hd_ne (pow_ne_zero 2 hx_ne)).mpr hd_nat
      have hd₁_nat : d₁ ∣ x.natAbs := by
        rw [← Nat.factorization_le_iff_dvd hd₁_ne hx_ne]
        intro q
        have hq_le := hle q
        rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hq_le
        rw [hfac_d₁ q]
        split_ifs
        · omega
        · exact Nat.zero_le _
      exact Int.ofNat_dvd_left.mpr hd₁_nat

private lemma card_filter_modEq_range (M q : ℕ) (a : ℤ) :
    ((Finset.range M).filter (fun n : ℕ ↦ (q : ℤ) ∣ (n : ℤ) - a)).card ≤ M / q + 1 := by
  let S : Finset ℕ := (Finset.range M).filter (fun n : ℕ ↦ (q : ℤ) ∣ (n : ℤ) - a)
  by_cases hS : S.Nonempty
  · rcases hS with ⟨n₀, hn₀⟩
    obtain ⟨hn₀_lt, hn₀_dvd⟩ := Finset.mem_filter.mp hn₀
    have hinj : Set.InjOn (fun n ↦ n / q) (S : Set ℕ) := by
      intro x hx y hy hdiv
      obtain ⟨_, hx_dvd⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hy_dvd⟩ := Finset.mem_filter.mp hy
      have hxy : (q : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
        have : (x : ℤ) - (y : ℤ) = ((x : ℤ) - a) - ((y : ℤ) - a) := by ring
        rw [this]; exact dvd_sub hx_dvd hy_dvd
      have hmod_eq : x % q = y % q := by
        have h1 : (x : ℤ) % (q : ℤ) = (y : ℤ) % (q : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          (Int.emod_eq_zero_of_dvd hxy)
        exact_mod_cast h1
      dsimp only at hdiv
      rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, hdiv, hmod_eq]
    have himg : ∀ n ∈ S, n / q ∈ Finset.range (M / q + 1) := by
      intro n hn
      obtain ⟨hn_lt, _⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_range] at hn_lt ⊢
      have hle : n / q ≤ M / q := Nat.div_le_div_right hn_lt.le
      omega
    calc S.card
        = (S.image (fun n ↦ n / q)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (M / q + 1)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr himg)
      _ = M / q + 1 := Finset.card_range _
  · change S.card ≤ M / q + 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- **Lemma 5.13 (`eq:nmUpToM` of Bourgain–Kontorovich)**:
Given $M \ge 1$, $(A, B, C) = 1$, and $d \ge 1$ with $d \mid A C - B^2$,
the number of pairs $(m, n) \in [0, M)^2$ with $d \mid A m^2 + 2 B m n + C n^2$
is at most $M^2 / \sqrt{d} + 3 M$. -/
theorem lemma_5_13 (A B C : ℤ) (d M : ℕ) (hd_pos : 1 ≤ d) (hM_pos : 1 ≤ M)
    (hprim : Int.gcd A (Int.gcd B C) = 1) (hd : (d : ℤ) ∣ A * C - B ^ 2) :
    (((Finset.range M ×ˢ Finset.range M).filter (fun p ↦
      (d : ℤ) ∣ A * (p.1 : ℤ) ^ 2 + 2 * B * (p.1 : ℤ) * (p.2 : ℤ) +
        C * (p.2 : ℤ) ^ 2)).card : ℝ) ≤
      (M : ℝ) ^ 2 / Real.sqrt d + 3 * (M : ℝ) := by
  rcases lemma_5_12 A B C d hd_pos hprim hd with ⟨k, ℓ, hgcd, hsq⟩
  rcases exists_sqrt_ceil_dvd hd_pos with ⟨d₁, hd₁_pos, hd₁_dvd, hd_dvd_sq, hsq_dvd⟩
  let w := Int.gcd ℓ d₁
  have hw_pos : 1 ≤ w := Nat.gcd_pos_of_pos_right _ hd₁_pos
  have hw_dvd_d₁ : w ∣ d₁ := Nat.gcd_dvd_right _ _
  have hw_dvd_ℓ : (w : ℤ) ∣ ℓ := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  let q := d₁ / w
  have hd₁_eq : w * q = d₁ := Nat.mul_div_cancel' hw_dvd_d₁
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hd₁_pos hw_dvd_d₁) hw_pos
  have hcop_kw : Nat.Coprime k.natAbs w := by
    by_contra hnc
    let g := Nat.gcd k.natAbs w
    have hg_gt : 1 < g := by
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hw_pos
      exact Nat.lt_of_le_of_ne hg_pos (Ne.symm hnc)
    let r := g.minFac
    have hr : Nat.Prime r := Nat.minFac_prime hg_gt.ne'
    have hrg : r ∣ g := Nat.minFac_dvd g
    have hrk : r ∣ k.natAbs := dvd_trans hrg (Nat.gcd_dvd_left _ _)
    have hrw : r ∣ w := dvd_trans hrg (Nat.gcd_dvd_right _ _)
    have hrℓ : r ∣ ℓ.natAbs := dvd_trans hrw (Nat.gcd_dvd_left _ _)
    have hrd : r ∣ d := dvd_trans hrw (dvd_trans hw_dvd_d₁ hd₁_dvd)
    have hrd3 : r ∣ Int.gcd k (Int.gcd ℓ d) := Nat.dvd_gcd hrk (Nat.dvd_gcd hrℓ hrd)
    rw [hgcd] at hrd3
    exact hr.not_dvd_one hrd3
  rcases hw_dvd_ℓ with ⟨ℓ', hℓ'⟩
  have hcop_ℓq : Nat.Coprime ℓ'.natAbs q := by
    by_contra hnc
    let g := Nat.gcd ℓ'.natAbs q
    have hg_gt : 1 < g := by
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hq_pos
      exact Nat.lt_of_le_of_ne hg_pos (Ne.symm hnc)
    let r := g.minFac
    have hr : Nat.Prime r := Nat.minFac_prime hg_gt.ne'
    have hrg : r ∣ g := Nat.minFac_dvd g
    have hrℓ' : r ∣ ℓ'.natAbs := dvd_trans hrg (Nat.gcd_dvd_left _ _)
    have hrq : r ∣ q := dvd_trans hrg (Nat.gcd_dvd_right _ _)
    have hrw_dvd_ℓ : w * r ∣ ℓ.natAbs := by
      rw [hℓ', Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_dvd_mul_left w hrℓ'
    have hrw_dvd_d₁ : w * r ∣ d₁ := by
      rw [← hd₁_eq]
      exact Nat.mul_dvd_mul_left w hrq
    have hrw_dvd_g : w * r ∣ Int.gcd ℓ d₁ := Nat.dvd_gcd hrw_dvd_ℓ hrw_dvd_d₁
    change w * r ∣ w at hrw_dvd_g
    have hr1 : r ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hw_pos (by simpa using hrw_dvd_g)
    exact hr.not_dvd_one hr1
  have hinv_ℓ : ∃ ℓInv : ℤ, (q : ℤ) ∣ ℓ' * ℓInv - 1 := by
    have hbez := Nat.gcd_eq_gcd_ab ℓ'.natAbs q
    rw [hcop_ℓq] at hbez
    refine ⟨if 0 ≤ ℓ' then Nat.gcdA ℓ'.natAbs q else -Nat.gcdA ℓ'.natAbs q,
      -Nat.gcdB ℓ'.natAbs q, ?_⟩
    rcases le_or_gt 0 ℓ' with hℓ0 | hℓ0
    · simp only [hℓ0, ↓reduceIte]
      have h' : (ℓ'.natAbs : ℤ) = ℓ' := Int.natAbs_of_nonneg hℓ0
      rw [h'] at hbez; push_cast at hbez; linarith
    · have hnot : ¬ 0 ≤ ℓ' := not_le.mpr hℓ0
      simp only [hnot, ↓reduceIte]
      have h' : (ℓ'.natAbs : ℤ) = -ℓ' := Int.ofNat_natAbs_of_nonpos hℓ0.le
      rw [h'] at hbez; push_cast at hbez; linarith
  rcases hinv_ℓ with ⟨ℓInv, hℓInv⟩
  let S := (Finset.range M ×ˢ Finset.range M).filter (fun p ↦
    (d : ℤ) ∣ A * (p.1 : ℤ) ^ 2 + 2 * B * (p.1 : ℤ) * (p.2 : ℤ) + C * (p.2 : ℤ) ^ 2)
  let Sm : Finset ℕ := (Finset.range M).filter (fun m ↦ (w : ℤ) ∣ (m : ℤ))
  have hS_sub : S ⊆ Sm.biUnion (fun m ↦
      ((Finset.range M).filter (fun n : ℕ ↦
        (q : ℤ) ∣ (n : ℤ) - (-(ℓInv * ((m : ℤ) / (w : ℤ) * k))))).map
        ⟨fun n ↦ (m, n), fun _ _ h ↦ (Prod.ext_iff.mp h).right⟩) := by
    intro ⟨m, n⟩ hmn
    obtain ⟨hmn_prod, hmn_dvd⟩ := Finset.mem_filter.mp hmn
    obtain ⟨hm_lt, hn_lt⟩ := Finset.mem_product.mp hmn_prod
    have hd₁_mn : (d₁ : ℤ) ∣ (m : ℤ) * k + (n : ℤ) * ℓ := hsq_dvd _ (hsq m n hmn_dvd)
    have hw_mk : (w : ℤ) ∣ (m : ℤ) * k := by
      have hw_d : (w : ℤ) ∣ (d₁ : ℤ) := Int.ofNat_dvd.mpr hw_dvd_d₁
      have hw_nℓ : (w : ℤ) ∣ (n : ℤ) * ℓ := dvd_mul_of_dvd_right ⟨ℓ', by rw [hℓ']⟩ _
      have := dvd_trans hw_d hd₁_mn
      exact (dvd_add_left hw_nℓ).mp this
    have hw_m : (w : ℤ) ∣ (m : ℤ) := by
      have hw_mk_nat : w ∣ m * k.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr hw_mk
        simpa [Int.natAbs_mul] using this
      exact Int.ofNat_dvd.mpr (hcop_kw.symm.dvd_of_dvd_mul_right hw_mk_nat)
    rw [Finset.mem_biUnion]
    refine ⟨m, Finset.mem_filter.mpr ⟨hm_lt, hw_m⟩, Finset.mem_map.mpr ⟨n, ?_, rfl⟩⟩
    refine Finset.mem_filter.mpr ⟨hn_lt, ?_⟩
    rcases hw_m with ⟨m', hm'⟩
    have hm_div : (m : ℤ) / (w : ℤ) = m' := by
      rw [hm', Int.mul_ediv_cancel_left _ (by omega)]
    rw [hm_div]
    have hq_lin : (q : ℤ) ∣ m' * k + (n : ℤ) * ℓ' := by
      have heq : (m : ℤ) * k + (n : ℤ) * ℓ = (w : ℤ) * (m' * k + (n : ℤ) * ℓ') := by
        rw [hm', hℓ']; ring
      have hd₁_eqZ : (d₁ : ℤ) = (w : ℤ) * (q : ℤ) := by exact_mod_cast hd₁_eq.symm
      rw [hd₁_eqZ, heq] at hd₁_mn
      exact Int.dvd_of_mul_dvd_mul_left (by omega) hd₁_mn
    have hmul := dvd_mul_of_dvd_left hq_lin ℓInv
    have hdiff : (q : ℤ) ∣ ((n : ℤ) - (-(ℓInv * (m' * k)))) -
        (m' * k + (n : ℤ) * ℓ') * ℓInv := by
      have : ((n : ℤ) - (-(ℓInv * (m' * k)))) - (m' * k + (n : ℤ) * ℓ') * ℓInv =
          -(n : ℤ) * (ℓ' * ℓInv - 1) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right hℓInv _
    exact (dvd_sub_left hmul).mp hdiff
  have hS_card : S.card ≤ Sm.card * (M / q + 1) := by
    calc S.card
        ≤ (Sm.biUnion (fun m ↦
            ((Finset.range M).filter (fun n : ℕ ↦
              (q : ℤ) ∣ (n : ℤ) - (-(ℓInv * ((m : ℤ) / (w : ℤ) * k))))).map
              ⟨fun n ↦ (m, n), fun _ _ h ↦ (Prod.ext_iff.mp h).right⟩)).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ m ∈ Sm, (((Finset.range M).filter (fun n : ℕ ↦
              (q : ℤ) ∣ (n : ℤ) - (-(ℓInv * ((m : ℤ) / (w : ℤ) * k))))).map
              ⟨fun n ↦ (m, n), fun _ _ h ↦ (Prod.ext_iff.mp h).right⟩).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ Sm, (M / q + 1) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [Finset.card_map]
          exact card_filter_modEq_range M q _
      _ = Sm.card * (M / q + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hSm_card : Sm.card ≤ M / w + 1 := by
    have heq : Sm = (Finset.range M).filter (fun m : ℕ ↦ (w : ℤ) ∣ (m : ℤ) - 0) := by
      ext m; simp [Sm]
    rw [heq]
    exact card_filter_modEq_range M w 0
  have hcard_le : (S.card : ℝ) ≤ ((M : ℝ) / (w : ℝ) + 1) * ((M : ℝ) / (q : ℝ) + 1) := by
    have hnat : S.card ≤ (M / w + 1) * (M / q + 1) :=
      hS_card.trans (Nat.mul_le_mul_right _ hSm_card)
    have h1 : ((M / w : ℕ) : ℝ) ≤ (M : ℝ) / (w : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hw_pos)]
      exact_mod_cast Nat.div_mul_le_self M w
    have h2 : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
      exact_mod_cast Nat.div_mul_le_self M q
    calc (S.card : ℝ) ≤ (((M / w + 1) * (M / q + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (((M / w : ℕ) : ℝ) + 1) * (((M / q : ℕ) : ℝ) + 1) := by push_cast; ring
      _ ≤ ((M : ℝ) / (w : ℝ) + 1) * ((M : ℝ) / (q : ℝ) + 1) := by gcongr
  have hw_posR : (0 : ℝ) < w := Nat.cast_pos.mpr hw_pos
  have hq_posR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hd₁_posR : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁_pos
  have hd₁_eqR : (w : ℝ) * (q : ℝ) = (d₁ : ℝ) := by exact_mod_cast hd₁_eq
  have hsqrt_le : Real.sqrt d ≤ (d₁ : ℝ) := by
    rw [Real.sqrt_le_left hd₁_posR.le]
    exact_mod_cast Nat.le_of_dvd (pow_pos hd₁_pos 2) hd_dvd_sq
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hM_le1 : (M : ℝ) / (w : ℝ) ≤ (M : ℝ) :=
    div_le_self (Nat.cast_nonneg M) (by exact_mod_cast hw_pos)
  have hM_le2 : (M : ℝ) / (q : ℝ) ≤ (M : ℝ) :=
    div_le_self (Nat.cast_nonneg M) (by exact_mod_cast hq_pos)
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hprod_eq : ((M : ℝ) / (w : ℝ) + 1) * ((M : ℝ) / (q : ℝ) + 1) =
      (M : ℝ) ^ 2 / (d₁ : ℝ) + (M : ℝ) / (w : ℝ) + (M : ℝ) / (q : ℝ) + 1 := by
    rw [← hd₁_eqR]; field_simp; ring
  have hdiv_d₁ : (M : ℝ) ^ 2 / (d₁ : ℝ) ≤ (M : ℝ) ^ 2 / Real.sqrt d :=
    div_le_div_of_nonneg_left (sq_nonneg _) hsqrt_pos hsqrt_le
  linarith

/-- Completing-the-square identity for a $\mathrm{GL}_2(\mathbb{Z})$-equivalent binary quadratic
form: if $A' = g^2 A + 2 g i B + i^2 C$ and $A C - B^2 = a^2$, then
$C A' = (C i + B g)^2 + a^2 g^2$. -/
theorem quadForm_equiv_CA' (A B C a A' g i : ℤ) (hdisc : A * C - B ^ 2 = a ^ 2)
    (hA' : A' = g ^ 2 * A + 2 * g * i * B + i ^ 2 * C) :
    C * A' = (C * i + B * g) ^ 2 + a ^ 2 * g ^ 2 := by
  have hAC : A * C = B ^ 2 + a ^ 2 := by linarith
  calc C * A' = g ^ 2 * (A * C) + 2 * g * i * B * C + i ^ 2 * C ^ 2 := by rw [hA']; ring
    _ = g ^ 2 * (B ^ 2 + a ^ 2) + 2 * g * i * B * C + i ^ 2 * C ^ 2 := by rw [hAC]
    _ = (C * i + B * g) ^ 2 + a ^ 2 * g ^ 2 := by ring

/-- Matrix-entry bound for **Lemma 5.10** (`eq:fincK`): if $(A', B', C')$ is obtained from
$(A, B, C)$ via $\begin{pmatrix} g & h \\ i & j \end{pmatrix}$ with $A C - B^2 = a^2$ and
$c_1 T \le a, C$ while $|B|, A', C' \le c_2 T$, then $|g|, |h| \le c_2 / c_1$ and
$|i|, |j| \le (c_2 / c_1) (1 + c_2 / c_1)$. -/
theorem lemma_5_10_matrix_bound {c₁ c₂ T : ℝ} (hc₁ : 0 < c₁) (hT : 0 < T)
    {A B C a A' C' g h i j : ℤ}
    (hdisc : A * C - B ^ 2 = a ^ 2)
    (hA' : A' = g ^ 2 * A + 2 * g * i * B + i ^ 2 * C)
    (hC' : C' = h ^ 2 * A + 2 * h * j * B + j ^ 2 * C)
    (ha_lo : c₁ * T ≤ a) (hC_lo : c₁ * T ≤ C)
    (hB_hi : |(B : ℝ)| ≤ c₂ * T) (hC_hi : (C : ℝ) ≤ c₂ * T)
    (hA'_hi : (A' : ℝ) ≤ c₂ * T) (hC'_hi : (C' : ℝ) ≤ c₂ * T) :
    |(g : ℝ)| ≤ c₂ / c₁ ∧ |(h : ℝ)| ≤ c₂ / c₁ ∧
      |(i : ℝ)| ≤ (c₂ / c₁) * (1 + c₂ / c₁) ∧ |(j : ℝ)| ≤ (c₂ / c₁) * (1 + c₂ / c₁) := by
  have hc₁T : 0 < c₁ * T := mul_pos hc₁ hT
  have hC_pos : (0 : ℝ) < C := lt_of_lt_of_le hc₁T hC_lo
  have ha_pos : (0 : ℝ) < a := lt_of_lt_of_le hc₁T ha_lo
  have hc₂T_nonneg : 0 ≤ c₂ * T := le_trans (abs_nonneg _) hB_hi
  have hCA'_id : (C : ℝ) * A' = ((C : ℝ) * i + B * g) ^ 2 + (a : ℝ) ^ 2 * g ^ 2 := by
    exact_mod_cast quadForm_equiv_CA' A B C a A' g i hdisc hA'
  have hCC'_id : (C : ℝ) * C' = ((C : ℝ) * j + B * h) ^ 2 + (a : ℝ) ^ 2 * h ^ 2 := by
    exact_mod_cast quadForm_equiv_CA' A B C a C' h j hdisc hC'
  have hCA'_le : (C : ℝ) * A' ≤ (c₂ * T) ^ 2 := by
    have hCA'_nn : 0 ≤ (C : ℝ) * A' := by
      nlinarith [sq_nonneg ((C : ℝ) * i + B * g), sq_nonneg (a : ℝ), sq_nonneg (g : ℝ)]
    have hA'_nn : 0 ≤ (A' : ℝ) := nonneg_of_mul_nonneg_right hCA'_nn hC_pos
    calc (C : ℝ) * A' ≤ (c₂ * T) * (c₂ * T) := mul_le_mul hC_hi hA'_hi hA'_nn hc₂T_nonneg
      _ = (c₂ * T) ^ 2 := (sq _).symm
  have hCC'_le : (C : ℝ) * C' ≤ (c₂ * T) ^ 2 := by
    have hCC'_nn : 0 ≤ (C : ℝ) * C' := by
      nlinarith [sq_nonneg ((C : ℝ) * j + B * h), sq_nonneg (a : ℝ), sq_nonneg (h : ℝ)]
    have hC'_nn : 0 ≤ (C' : ℝ) := nonneg_of_mul_nonneg_right hCC'_nn hC_pos
    calc (C : ℝ) * C' ≤ (c₂ * T) * (c₂ * T) := mul_le_mul hC_hi hC'_hi hC'_nn hc₂T_nonneg
      _ = (c₂ * T) ^ 2 := (sq _).symm
  have bound_entry_1 : ∀ (x y : ℤ),
      ((C : ℝ) * y + B * x) ^ 2 + (a : ℝ) ^ 2 * x ^ 2 ≤ (c₂ * T) ^ 2 →
      |(x : ℝ)| ≤ c₂ / c₁ := by
    intro x y hxy
    have hx_sq : (c₁ * T * |(x : ℝ)|) ^ 2 ≤ (c₂ * T) ^ 2 := by
      have h1 : (a : ℝ) ^ 2 * (x : ℝ) ^ 2 ≤ (c₂ * T) ^ 2 := by
        nlinarith [sq_nonneg ((C : ℝ) * y + B * x)]
      have h2 : (c₁ * T) ^ 2 * (x : ℝ) ^ 2 ≤ (a : ℝ) ^ 2 * (x : ℝ) ^ 2 := by
        gcongr
      calc (c₁ * T * |(x : ℝ)|) ^ 2 = (c₁ * T) ^ 2 * (x : ℝ) ^ 2 := by
            rw [mul_pow, sq_abs]
        _ ≤ (c₂ * T) ^ 2 := h2.trans h1
    have hmul : c₁ * T * |(x : ℝ)| ≤ c₂ * T := by
      nlinarith [abs_nonneg (x : ℝ)]
    rw [le_div_iff₀ hc₁]
    nlinarith
  have bound_entry_2 : ∀ (x y : ℤ),
      ((C : ℝ) * y + B * x) ^ 2 + (a : ℝ) ^ 2 * x ^ 2 ≤ (c₂ * T) ^ 2 →
      |(x : ℝ)| ≤ c₂ / c₁ →
      |(y : ℝ)| ≤ (c₂ / c₁) * (1 + c₂ / c₁) := by
    intro x y hxy hx
    have hsum_sq : ((C : ℝ) * y + B * x) ^ 2 ≤ (c₂ * T) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℝ) * x)]
    have hsum_abs : |(C : ℝ) * y + B * x| ≤ c₂ * T :=
      abs_le.mpr (abs_le_of_sq_le_sq' hsum_sq hc₂T_nonneg)
    have hCy : (C : ℝ) * |(y : ℝ)| ≤ (c₂ * T) * (1 + c₂ / c₁) := by
      have h1 : (C : ℝ) * |(y : ℝ)| = |(C : ℝ) * y| := by
        rw [abs_mul, abs_of_pos hC_pos]
      have h2 : |(C : ℝ) * y| ≤ |(C : ℝ) * y + B * x| + |-(B : ℝ) * x| := by
        calc |(C : ℝ) * y| = |((C : ℝ) * y + B * x) + (-(B : ℝ) * x)| := by ring_nf
          _ ≤ |(C : ℝ) * y + B * x| + |-(B : ℝ) * x| := abs_add_le _ _
      have h3 : |-(B : ℝ) * x| ≤ (c₂ * T) * (c₂ / c₁) := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul hB_hi hx (abs_nonneg _) hc₂T_nonneg
      linarith
    have hc1_le : (c₁ * T) * |(y : ℝ)| ≤ (c₂ * T) * (1 + c₂ / c₁) :=
      (mul_le_mul_of_nonneg_right hC_lo (abs_nonneg _)).trans hCy
    rw [← le_div_iff₀' hc₁T] at hc1_le
    calc |(y : ℝ)| ≤ (c₂ * T) * (1 + c₂ / c₁) / (c₁ * T) := hc1_le
      _ = (c₂ / c₁) * (1 + c₂ / c₁) := by field_simp [hc₁.ne', hT.ne']
  have hg : |(g : ℝ)| ≤ c₂ / c₁ := bound_entry_1 g i (by linarith)
  have hh : |(h : ℝ)| ≤ c₂ / c₁ := bound_entry_1 h j (by linarith)
  have hi : |(i : ℝ)| ≤ (c₂ / c₁) * (1 + c₂ / c₁) := bound_entry_2 g i (by linarith) hg
  have hj : |(j : ℝ)| ≤ (c₂ / c₁) * (1 + c₂ / c₁) := bound_entry_2 h j (by linarith) hh
  exact ⟨hg, hh, hi, hj⟩

/-- Transformation of a binary quadratic form $(A, B, C)$ by
$\begin{pmatrix} g & h \\ i & j \end{pmatrix}$. -/
@[expose] def quadFormApply (A B C g h i j : ℤ) : ℤ × ℤ × ℤ :=
  (g ^ 2 * A + 2 * g * i * B + i ^ 2 * C,
   g * h * A + (g * j + h * i) * B + i * j * C,
   h ^ 2 * A + 2 * h * j * B + j ^ 2 * C)

/-- **Lemma 5.10** (`eq:fincK`): for a fixed binary quadratic form $(A, B, C)$ of discriminant
$-4 a^2$ ($A C - B^2 = a^2$) in the dyadic range $c_1 T \le a, C$ and $|B|, C \le c_2 T$, the
number of equivalent forms $(A', B', C')$ with $A', C' \le c_2 T$ is $O_{c_1, c_2}(1)$,
explicitly bounded by $(2 K_1 + 1)^2 (2 K_2 + 1)^2$ where $K_1 = \lfloor c_2 / c_1 \rfloor$
and $K_2 = \lfloor (c_2 / c_1)(1 + c_2 / c_1) \rfloor$. -/
theorem lemma_5_10 {c₁ c₂ T : ℝ} (hc₁ : 0 < c₁) (hT : 0 < T)
    {A B C a : ℤ} (hdisc : A * C - B ^ 2 = a ^ 2)
    (ha_lo : c₁ * T ≤ a) (hC_lo : c₁ * T ≤ C)
    (hB_hi : |(B : ℝ)| ≤ c₂ * T) (hC_hi : (C : ℝ) ≤ c₂ * T)
    (S : Finset (ℤ × ℤ × ℤ))
    (hS : ∀ f' ∈ S, ∃ g h i j : ℤ,
      f' = quadFormApply A B C g h i j ∧ (f'.1 : ℝ) ≤ c₂ * T ∧ (f'.2.2 : ℝ) ≤ c₂ * T) :
    S.card ≤ (2 * Nat.floor (c₂ / c₁) + 1) ^ 2 *
      (2 * Nat.floor ((c₂ / c₁) * (1 + c₂ / c₁)) + 1) ^ 2 := by
  let K₁ : ℤ := Nat.floor (c₂ / c₁)
  let K₂ : ℤ := Nat.floor ((c₂ / c₁) * (1 + c₂ / c₁))
  let I₁ : Finset ℤ := Finset.Icc (-K₁) K₁
  let I₂ : Finset ℤ := Finset.Icc (-K₂) K₂
  let box : Finset (ℤ × ℤ × ℤ) :=
    (I₁ ×ˢ I₁ ×ˢ I₂ ×ˢ I₂).image fun p ↦ quadFormApply A B C p.1 p.2.1 p.2.2.1 p.2.2.2
  have hsub : S ⊆ box := by
    intro f' hf'
    rcases hS f' hf' with ⟨g, h, i, j, rfl, hA'_hi, hC'_hi⟩
    have hbd := lemma_5_10_matrix_bound hc₁ hT hdisc rfl rfl ha_lo hC_lo hB_hi hC_hi
      hA'_hi hC'_hi
    have hc₂_nonneg : 0 ≤ c₂ / c₁ :=
      div_nonneg (nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) hB_hi) hT) hc₁.le
    have h1 : ∀ {x : ℤ} {r : ℝ}, 0 ≤ r → |(x : ℝ)| ≤ r →
        x ∈ Finset.Icc (-(Nat.floor r : ℤ)) (Nat.floor r : ℤ) := by
      intro x r _ hxr
      rw [Finset.mem_Icc]
      have hle : x ≤ Nat.floor r := by
        rw [← Int.lt_add_one_iff]
        have : (x : ℝ) < (Nat.floor r : ℝ) + 1 :=
          lt_of_le_of_lt (le_trans (le_abs_self _) hxr) (Nat.lt_floor_add_one r)
        exact_mod_cast this
      have hge : -(Nat.floor r : ℤ) ≤ x := by
        rw [neg_le, ← Int.lt_add_one_iff]
        have : (-x : ℝ) < (Nat.floor r : ℝ) + 1 := by
          have := neg_le_abs (x : ℝ)
          linarith [Nat.lt_floor_add_one r]
        exact_mod_cast this
      exact ⟨hge, hle⟩
    refine Finset.mem_image.mpr ⟨(g, h, i, j), ?_, rfl⟩
    simp only [Finset.mem_product, I₁, I₂, K₁, K₂]
    exact ⟨h1 hc₂_nonneg hbd.1, h1 hc₂_nonneg hbd.2.1,
      h1 (mul_nonneg hc₂_nonneg (by linarith)) hbd.2.2.1,
      h1 (mul_nonneg hc₂_nonneg (by linarith)) hbd.2.2.2⟩
  have hcard1 : I₁.card = 2 * Nat.floor (c₂ / c₁) + 1 := by
    simp only [I₁, Int.card_Icc, K₁]
    omega
  have hcard2 : I₂.card = 2 * Nat.floor ((c₂ / c₁) * (1 + c₂ / c₁)) + 1 := by
    simp only [I₂, Int.card_Icc, K₂]
    omega
  calc S.card ≤ box.card := Finset.card_le_card hsub
    _ ≤ (I₁ ×ˢ I₁ ×ˢ I₂ ×ˢ I₂).card := Finset.card_image_le
    _ = I₁.card ^ 2 * I₂.card ^ 2 := by
        simp only [Finset.card_product]; ring
    _ = (2 * Nat.floor (c₂ / c₁) + 1) ^ 2 *
          (2 * Nat.floor ((c₂ / c₁) * (1 + c₂ / c₁)) + 1) ^ 2 := by
        rw [hcard1, hcard2]

/-- Solutions $B \in \{0, \dots, z_1 - 1\}$ to $B^2 \equiv -k^2 \pmod{z_1}$. -/
@[expose] def quadCongSet (z₁ k : ℕ) : Finset ℕ :=
  (Finset.range z₁).filter (fun B ↦ z₁ ∣ B ^ 2 + k ^ 2)

private lemma quadCongSet_card_mul_coprime {q₁ q₂ k : ℕ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hcop : Nat.Coprime q₁ q₂) :
    (quadCongSet (q₁ * q₂) k).card ≤ (quadCongSet q₁ k).card * (quadCongSet q₂ k).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun B ↦ (B % q₁, B % q₂)) ?_ ?_
  · intro B hB
    rw [Finset.mem_coe, quadCongSet, Finset.mem_filter, Finset.mem_range] at hB
    rw [Finset.mem_coe, Finset.mem_product]
    have hmem : ∀ {q : ℕ}, 0 < q → q ∣ q₁ * q₂ → B % q ∈ quadCongSet q k := by
      intro q hq hdq
      rw [quadCongSet, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt B hq, ?_⟩
      have hdqB : q ∣ B ^ 2 + k ^ 2 := dvd_trans hdq hB.2
      have hmod : (B ^ 2 + k ^ 2) ≡ ((B % q) ^ 2 + k ^ 2) [MOD q] := by
        exact ((Nat.mod_modEq B q).symm.pow 2).add_right (k ^ 2)
      exact (Nat.dvd_iff_mod_eq_zero.mpr (by
        rw [← hmod, ← Nat.dvd_iff_mod_eq_zero]; exact hdqB))
    exact ⟨hmem hq₁ (dvd_mul_right q₁ q₂), hmem hq₂ (dvd_mul_left q₂ q₁)⟩
  · intro x hx y hy hxy
    rw [Finset.mem_coe, quadCongSet, Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have hc : x ≡ y [MOD q₁ * q₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp hxy
    exact hc.eq_of_lt_of_lt hx.1 hy.1

private lemma card_filter_sq_dvd_pow {p e : ℕ} (hp : Nat.Prime p) :
    ((Finset.range (p ^ e)).filter (fun B ↦ p ^ e ∣ B ^ 2)).card ≤ p ^ (e / 2) := by
  let m := (e + 1) / 2
  have hm_le : m ≤ e := by omega
  have hsub : (Finset.range (p ^ e)).filter (fun B ↦ p ^ e ∣ B ^ 2) ⊆
      (Finset.range (p ^ (e - m))).image (fun t ↦ p ^ m * t) := by
    intro B hB
    rw [Finset.mem_filter, Finset.mem_range] at hB
    have hdvd : p ^ m ∣ B := by
      by_cases hB0 : B = 0
      · subst hB0; exact dvd_zero _
      · have hpe : e ≤ (B ^ 2).factorization p := by
          rw [← hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hB0)]
          exact hB.2
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hpe
        have hm_fac : m ≤ B.factorization p := by omega
        exact (hp.pow_dvd_iff_le_factorization hB0).mpr hm_fac
    rcases hdvd with ⟨t, rfl⟩
    rw [Finset.mem_image]
    refine ⟨t, Finset.mem_range.mpr ?_, rfl⟩
    have hmul_lt : p ^ m * t < p ^ m * p ^ (e - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm_le]
      exact hB.1
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  calc ((Finset.range (p ^ e)).filter (fun B ↦ p ^ e ∣ B ^ 2)).card
      ≤ ((Finset.range (p ^ (e - m))).image (fun t ↦ p ^ m * t)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (p ^ (e - m))).card := Finset.card_image_le
    _ = p ^ (e - m) := Finset.card_range _
    _ = p ^ (e / 2) := by congr 1; omega

private lemma card_sq_add_sq_mod_prime_pow {p t k₁ : ℕ} (hp : Nat.Prime p) (ht : 0 < t)
    (hpk : ¬ p ∣ k₁) :
    ((Finset.range (p ^ t)).filter (fun r ↦ p ^ t ∣ r ^ 2 + k₁ ^ 2)).card ≤ 2 := by
  let S := (Finset.range (p ^ t)).filter (fun r ↦ p ^ t ∣ r ^ 2 + k₁ ^ 2)
  by_cases hp2 : p = 2
  · subst hp2
    by_cases ht1 : t = 1
    · subst ht1
      calc S.card ≤ (Finset.range 2).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 := Finset.card_range 2
    · have ht2 : 2 ≤ t := by omega
      have h4 : 4 ∣ 2 ^ t :=
        ⟨2 ^ (t - 2), by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]; congr 1; omega⟩
      have hS0 : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        rw [Finset.mem_filter] at hr
        have h4r : (r ^ 2 + k₁ ^ 2) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_trans h4 hr.2)
        have hmod_r : r ^ 2 % 4 = (r % 4) ^ 2 % 4 := by rw [Nat.pow_mod]
        have hmod_k : k₁ ^ 2 % 4 = (k₁ % 4) ^ 2 % 4 := by rw [Nat.pow_mod]
        have hmod_sum : (r ^ 2 + k₁ ^ 2) % 4 = (r ^ 2 % 4 + k₁ ^ 2 % 4) % 4 :=
          Nat.add_mod _ _ _
        have hk4 : k₁ % 4 = 1 ∨ k₁ % 4 = 3 := by omega
        have hk4_sq : (k₁ % 4) ^ 2 % 4 = 1 := by
          rcases hk4 with h1 | h3
          · simp [h1]
          · simp [h3]
        have hr4 : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
        have hr4_sq : (r % 4) ^ 2 % 4 = 0 ∨ (r % 4) ^ 2 % 4 = 1 := by
          rcases hr4 with a | a | a | a <;> simp [a]
        omega
      change S.card ≤ 2
      rw [hS0, Finset.card_empty]
      norm_num
  · have hS_le : ∀ r₁ ∈ S, S ⊆ ({r₁, p ^ t - r₁} : Finset ℕ) := by
      intro r₁ hr₁ r₂ hr₂
      rw [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
      have hd_diff : (p ^ t : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * ((r₁ : ℤ) + (r₂ : ℤ)) := by
        have h1 : (p ^ t : ℤ) ∣ (r₁ : ℤ) ^ 2 + (k₁ : ℤ) ^ 2 := by exact_mod_cast hr₁.2
        have h2 : (p ^ t : ℤ) ∣ (r₂ : ℤ) ^ 2 + (k₁ : ℤ) ^ 2 := by exact_mod_cast hr₂.2
        have hsub := dvd_sub h1 h2
        simpa [show ((r₁ : ℤ) ^ 2 + (k₁ : ℤ) ^ 2) - ((r₂ : ℤ) ^ 2 + (k₁ : ℤ) ^ 2) =
          ((r₁ : ℤ) - (r₂ : ℤ)) * ((r₁ : ℤ) + (r₂ : ℤ)) by ring] using hsub
      have hp_r₁ : ¬ p ∣ r₁ := by
        intro hpr
        have hp_pt : p ∣ p ^ t := dvd_pow_self p ht.ne'
        have hp_sum : p ∣ r₁ ^ 2 + k₁ ^ 2 := dvd_trans hp_pt hr₁.2
        have hp_k₁ : p ∣ k₁ ^ 2 := (Nat.dvd_add_right (dvd_pow hpr (by norm_num))).mp hp_sum
        exact hpk (hp.dvd_of_dvd_pow hp_k₁)
      have hp_2r₁ : ¬ p ∣ 2 * r₁ := by
        intro h2r
        rcases hp.dvd_mul.mp h2r with h2 | hr
        · exact hp2 (by have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2; exact this)
        · exact hp_r₁ hr
      have hor : ¬ (p : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) ∨ ¬ (p : ℤ) ∣ (r₁ : ℤ) + (r₂ : ℤ) := by
        by_contra hboth
        push Not at hboth
        have h2r : (p : ℤ) ∣ 2 * (r₁ : ℤ) := by
          have := dvd_add hboth.1 hboth.2
          simpa [two_mul] using this
        exact hp_2r₁ (Int.ofNat_dvd.mp h2r)
      rcases hor with hno | hno
      · have hcop : IsCoprime ((r₁ : ℤ) - (r₂ : ℤ)) (p ^ t : ℤ) := by
          refine IsCoprime.pow_right ?_
          exact Int.isCoprime_iff_gcd_eq_one.mpr (by
            rw [Int.gcd_comm]
            exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hno (Int.ofNat_dvd_left.mpr h)))
        have hd_add : (p ^ t : ℤ) ∣ (r₁ : ℤ) + (r₂ : ℤ) :=
          hcop.symm.dvd_of_dvd_mul_left hd_diff
        have hsum_nat : p ^ t ∣ r₁ + r₂ := Int.ofNat_dvd.mp hd_add
        have hr₁_ne0 : r₁ ≠ 0 := fun h0 ↦ hp_r₁ (h0 ▸ dvd_zero p)
        have hr₂_ne0 : r₂ ≠ 0 := by
          intro h0
          have hp_pt : p ∣ p ^ t := dvd_pow_self p ht.ne'
          have hp_sum : p ∣ r₂ ^ 2 + k₁ ^ 2 := dvd_trans hp_pt hr₂.2
          rw [h0, zero_pow (by norm_num), zero_add] at hp_sum
          exact hpk (hp.dvd_of_dvd_pow hp_sum)
        have hlt_sum : r₁ + r₂ < 2 * p ^ t := by omega
        have hpos_sum : 0 < r₁ + r₂ := by omega
        rcases hsum_nat with ⟨c, hc⟩
        have hc1 : c = 1 := by nlinarith
        rw [hc1, mul_one] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton]
        right; omega
      · have hcop : IsCoprime ((r₁ : ℤ) + (r₂ : ℤ)) (p ^ t : ℤ) := by
          refine IsCoprime.pow_right ?_
          exact Int.isCoprime_iff_gcd_eq_one.mpr (by
            rw [Int.gcd_comm]
            exact (hp.coprime_iff_not_dvd.mpr fun h ↦ hno (Int.ofNat_dvd_left.mpr h)))
        have hd_sub : (p ^ t : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) :=
          hcop.symm.dvd_of_dvd_mul_right hd_diff
        have heq : r₂ = r₁ := by
          rcases hd_sub with ⟨c, hc⟩
          have hc0 : c = 0 := by
            by_contra hc_ne
            have hpt_pos : (0 : ℤ) < (p : ℤ) ^ t := by
              exact_mod_cast pow_pos hp.pos t
            have hr₁_lt : (r₁ : ℤ) < (p : ℤ) ^ t := by exact_mod_cast hr₁.1
            have hr₂_lt : (r₂ : ℤ) < (p : ℤ) ^ t := by exact_mod_cast hr₂.1
            rcases lt_or_gt_of_ne hc_ne with hneg | hpos
            · have hle : (p : ℤ) ^ t ≤ (p : ℤ) ^ t * (-c) :=
                le_mul_of_one_le_right hpt_pos.le (by omega)
              have h1 : (p : ℤ) ^ t * (-c) = (r₂ : ℤ) - (r₁ : ℤ) := by linarith
              linarith
            · have hle : (p : ℤ) ^ t ≤ (p : ℤ) ^ t * c :=
                le_mul_of_one_le_right hpt_pos.le (by omega)
              linarith
          rw [hc0, mul_zero] at hc
          omega
        simp [heq]
    by_cases hne : S.Nonempty
    · rcases hne with ⟨r₁, hr₁⟩
      exact (Finset.card_le_card (hS_le r₁ hr₁)).trans Finset.card_le_two
    · change S.card ≤ 2
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      norm_num

private lemma quadCongSet_card_prime_pow {p e k : ℕ} (hp : Nat.Prime p) :
    ((quadCongSet (p ^ e) k).card : ℝ) ≤ 2 * Real.sqrt (Nat.gcd (p ^ e) (k ^ 2)) := by
  by_cases he0 : e = 0
  · subst he0
    have hle : (quadCongSet 1 k).card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hnat : ((quadCongSet (p ^ 0) k).card : ℝ) ≤ 1 := by simpa using hle
    have hrhs : (2 : ℝ) ≤ 2 * Real.sqrt (Nat.gcd (p ^ 0) (k ^ 2)) := by simp
    linarith
  · by_cases hk0 : k = 0
    · subst hk0
      have hle : (quadCongSet (p ^ e) 0).card ≤ p ^ (e / 2) := by
        simpa [quadCongSet] using card_filter_sq_dvd_pow (e := e) hp
      have hsq_le : (p ^ (e / 2)) ^ 2 ≤ p ^ e := by
        rw [pow_two, ← pow_add]
        exact Nat.pow_le_pow_right hp.pos (by omega)
      have hsqrt : ((p ^ (e / 2) : ℕ) : ℝ) ≤ Real.sqrt ((p ^ e : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact_mod_cast hsq_le
      have hgcd : Nat.gcd (p ^ e) (0 ^ 2) = p ^ e := by simp
      rw [hgcd]
      have hleR : ((quadCongSet (p ^ e) 0).card : ℝ) ≤ ((p ^ (e / 2) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hnn : 0 ≤ Real.sqrt ((p ^ e : ℕ) : ℝ) := Real.sqrt_nonneg _
      linarith
    · let f := k.factorization p
      have hf_dvd : p ^ f ∣ k := Nat.ordProj_dvd k p
      let k₁ := k / p ^ f
      have hk_eq : k = p ^ f * k₁ := (Nat.mul_div_cancel' hf_dvd).symm
      have hpk₁ : ¬ p ∣ k₁ := Nat.not_dvd_ordCompl hp hk0
      by_cases h2f : e ≤ 2 * f
      · have he_dvd_k2 : p ^ e ∣ k ^ 2 := by
          have h2f_dvd : p ^ (2 * f) ∣ k ^ 2 := by
            rw [hk_eq, mul_pow, ← pow_mul, mul_comm f 2]
            exact dvd_mul_right _ _
          exact dvd_trans (Nat.pow_dvd_pow p h2f) h2f_dvd
        have hcong : quadCongSet (p ^ e) k =
            (Finset.range (p ^ e)).filter (fun B ↦ p ^ e ∣ B ^ 2) := by
          ext B
          simp only [quadCongSet, Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
          intro _
          exact Nat.dvd_add_left he_dvd_k2
        rw [hcong]
        have hle := card_filter_sq_dvd_pow (e := e) hp
        have hgcd : Nat.gcd (p ^ e) (k ^ 2) = p ^ e := Nat.gcd_eq_left he_dvd_k2
        rw [hgcd]
        have hsq_le : (p ^ (e / 2)) ^ 2 ≤ p ^ e := by
          rw [pow_two, ← pow_add]
          exact Nat.pow_le_pow_right hp.pos (by omega)
        have hsqrt : ((p ^ (e / 2) : ℕ) : ℝ) ≤ Real.sqrt ((p ^ e : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          exact_mod_cast hsq_le
        have hleR : (((Finset.range (p ^ e)).filter (fun B ↦ p ^ e ∣ B ^ 2)).card : ℝ) ≤
            ((p ^ (e / 2) : ℕ) : ℝ) := by exact_mod_cast hle
        have hnn : 0 ≤ Real.sqrt ((p ^ e : ℕ) : ℝ) := Real.sqrt_nonneg _
        linarith
      · have h2f_lt : 2 * f < e := by omega
        let t := e - 2 * f
        have ht_pos : 0 < t := by omega
        let R := (Finset.range (p ^ t)).filter (fun r ↦ p ^ t ∣ r ^ 2 + k₁ ^ 2)
        have hR_le : R.card ≤ 2 := card_sq_add_sq_mod_prime_pow hp ht_pos hpk₁
        have hinj : (quadCongSet (p ^ e) k).card ≤ R.card * p ^ f := by
          rw [← Finset.card_range (p ^ f), ← Finset.card_product]
          refine Finset.card_le_card_of_injOn
            (fun B ↦ ((B / p ^ f) % p ^ t, (B / p ^ f) / p ^ t)) ?_ ?_
          · intro B hB
            rw [Finset.mem_coe, quadCongSet, Finset.mem_filter, Finset.mem_range] at hB
            have h2f_dvd_sum : p ^ (2 * f) ∣ B ^ 2 + k ^ 2 :=
              dvd_trans (Nat.pow_dvd_pow p h2f_lt.le) hB.2
            have h2f_dvd_k2 : p ^ (2 * f) ∣ k ^ 2 := by
              rw [hk_eq, mul_pow, ← pow_mul, mul_comm f 2]
              exact dvd_mul_right _ _
            have h2f_dvd_B2 : p ^ (2 * f) ∣ B ^ 2 := (Nat.dvd_add_left h2f_dvd_k2).mp h2f_dvd_sum
            have hf_dvd_B : p ^ f ∣ B := by
              by_cases hB0 : B = 0
              · subst hB0; exact dvd_zero _
              · have hle_fac : 2 * f ≤ (B ^ 2).factorization p := by
                  rw [← hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hB0)]
                  exact h2f_dvd_B2
                rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle_fac
                exact (hp.pow_dvd_iff_le_factorization hB0).mpr (by omega)
            rcases hf_dvd_B with ⟨B₁, rfl⟩
            have hB₁_eq : p ^ f * B₁ / p ^ f = B₁ :=
              Nat.mul_div_cancel_left B₁ (pow_pos hp.pos f)
            dsimp only
            rw [hB₁_eq, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
            have hB₁_lt : B₁ < p ^ t * p ^ f := by
              have : p ^ f * B₁ < p ^ f * (p ^ t * p ^ f) := by
                calc p ^ f * B₁ < p ^ e := hB.1
                  _ = p ^ f * (p ^ t * p ^ f) := by
                      rw [← pow_add, ← pow_add]; congr 1; omega
              exact Nat.lt_of_mul_lt_mul_left this
            refine ⟨?_, Nat.div_lt_of_lt_mul hB₁_lt⟩
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨Nat.mod_lt B₁ (pow_pos hp.pos t), ?_⟩
            have hpt_dvd_sum : p ^ t ∣ B₁ ^ 2 + k₁ ^ 2 := by
              have hmul_eq : p ^ e = p ^ (2 * f) * p ^ t := by
                rw [← pow_add]; congr 1; omega
              have hsum_eq : (p ^ f * B₁) ^ 2 + k ^ 2 = p ^ (2 * f) * (B₁ ^ 2 + k₁ ^ 2) := by
                rw [hk_eq]; ring
              rw [hmul_eq, hsum_eq] at hB
              exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos (2 * f)) hB.2
            have hmod : B₁ ^ 2 + k₁ ^ 2 ≡ (B₁ % p ^ t) ^ 2 + k₁ ^ 2 [MOD p ^ t] :=
              ((Nat.mod_modEq B₁ (p ^ t)).symm.pow 2).add_right (k₁ ^ 2)
            exact Nat.dvd_iff_mod_eq_zero.mpr (by
              rw [← hmod, ← Nat.dvd_iff_mod_eq_zero]; exact hpt_dvd_sum)
          · intro x hx y hy hxy
            rw [Finset.mem_coe, quadCongSet, Finset.mem_filter] at hx hy
            have h2f_dvd_k2 : p ^ (2 * f) ∣ k ^ 2 := by
              rw [hk_eq, mul_pow, ← pow_mul, mul_comm f 2]
              exact dvd_mul_right _ _
            have hf_dvd : ∀ z, p ^ e ∣ z ^ 2 + k ^ 2 → p ^ f ∣ z := by
              intro z hz
              have h2f_z2 : p ^ (2 * f) ∣ z ^ 2 :=
                (Nat.dvd_add_left h2f_dvd_k2).mp (dvd_trans (Nat.pow_dvd_pow p h2f_lt.le) hz)
              by_cases hz0 : z = 0
              · subst hz0; exact dvd_zero _
              · have hle_fac : 2 * f ≤ (z ^ 2).factorization p := by
                  rw [← hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hz0)]
                  exact h2f_z2
                rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle_fac
                exact (hp.pow_dvd_iff_le_factorization hz0).mpr (by omega)
            rcases hf_dvd x hx.2 with ⟨x₁, rfl⟩
            rcases hf_dvd y hy.2 with ⟨y₁, rfl⟩
            have hx₁_eq : p ^ f * x₁ / p ^ f = x₁ :=
              Nat.mul_div_cancel_left x₁ (pow_pos hp.pos f)
            have hy₁_eq : p ^ f * y₁ / p ^ f = y₁ :=
              Nat.mul_div_cancel_left y₁ (pow_pos hp.pos f)
            dsimp only at hxy
            rw [hx₁_eq, hy₁_eq] at hxy
            simp only [Prod.mk.injEq] at hxy
            congr 1
            rw [← Nat.div_add_mod x₁ (p ^ t), ← Nat.div_add_mod y₁ (p ^ t), hxy.1, hxy.2]
        have hgcd : Nat.gcd (p ^ e) (k ^ 2) = p ^ (2 * f) := by
          have hcop : Nat.Coprime (p ^ (e - 2 * f)) (k₁ ^ 2) := by
            refine Nat.Coprime.pow (e - 2 * f) 2 ?_
            exact hp.coprime_iff_not_dvd.mpr hpk₁
          calc Nat.gcd (p ^ e) (k ^ 2)
              = Nat.gcd (p ^ (2 * f) * p ^ (e - 2 * f)) (p ^ (2 * f) * k₁ ^ 2) := by
                  rw [← pow_add, Nat.add_sub_of_le h2f_lt.le, hk_eq, mul_pow, ← pow_mul,
                    mul_comm f 2]
            _ = p ^ (2 * f) * Nat.gcd (p ^ (e - 2 * f)) (k₁ ^ 2) := Nat.gcd_mul_left _ _ _
            _ = p ^ (2 * f) := by rw [hcop.gcd_eq_one, mul_one]
        rw [hgcd]
        have hsqrt : Real.sqrt ((p ^ (2 * f) : ℕ) : ℝ) = ((p ^ f : ℕ) : ℝ) := by
          have heq : ((p ^ (2 * f) : ℕ) : ℝ) = ((p ^ f : ℕ) : ℝ) ^ 2 := by
            push_cast
            rw [← pow_mul, mul_comm]
          rw [heq]
          exact Real.sqrt_sq (by positivity)
        rw [hsqrt]
        have hle_nat : (quadCongSet (p ^ e) k).card ≤ 2 * p ^ f :=
          hinj.trans (Nat.mul_le_mul_right _ hR_le)
        exact_mod_cast hle_nat

/-- **Lemma 5.11** (`eq:cKzBnd`, congruence-count bound): for $z_1 \ge 1$ and $k \in \mathbb{N}$,
$$\#\{B \in \{0, \dots, z_1 - 1\} : B^2 \equiv -k^2 \pmod{z_1}\} \le
  2^{\omega(z_1)} (z_1, k^2)^{1/2}.$$ -/
theorem lemma_5_11_cong_count (z₁ k : ℕ) (hz : 0 < z₁) :
    ((quadCongSet z₁ k).card : ℝ) ≤
      (2 : ℝ) ^ z₁.primeFactors.card * Real.sqrt (Nat.gcd z₁ (k ^ 2)) := by
  induction z₁ using Nat.strongRecOn with
  | ind z₁ ih =>
    by_cases hz1 : z₁ = 1
    · subst hz1
      have hle : (quadCongSet 1 k).card ≤ 1 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      have hleR : ((quadCongSet 1 k).card : ℝ) ≤ 1 := by exact_mod_cast hle
      simpa using hleR
    · let p := z₁.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hz1
      have hp_dvd : p ∣ z₁ := Nat.minFac_dvd z₁
      let e := z₁.factorization p
      have he_pos : 0 < e := hp.factorization_pos_of_dvd hz.ne' hp_dvd
      have hpe_dvd : p ^ e ∣ z₁ := Nat.ordProj_dvd z₁ p
      let q' := z₁ / p ^ e
      have hz_eq : z₁ = p ^ e * q' := (Nat.mul_div_cancel' hpe_dvd).symm
      have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd hz hpe_dvd) (pow_pos hp.pos e)
      have hcop : Nat.Coprime (p ^ e) q' := by
        refine Nat.Coprime.pow_left e ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hz.ne')
      have hq'_lt : q' < z₁ := Nat.div_lt_self hz (one_lt_pow₀ hp.one_lt he_pos.ne')
      have ih_q' := ih q' hq'_lt hq'_pos
      have hpe_le := quadCongSet_card_prime_pow (e := e) (k := k) hp
      have hmul_le : ((quadCongSet z₁ k).card : ℝ) ≤
          ((quadCongSet (p ^ e) k).card : ℝ) * ((quadCongSet q' k).card : ℝ) := by
        rw [hz_eq]
        exact_mod_cast quadCongSet_card_mul_coprime (pow_pos hp.pos e) hq'_pos hcop
      have hpf : z₁.primeFactors.card = 1 + q'.primeFactors.card := by
        have hpe_pf : (p ^ e).primeFactors = {p} := by
          rw [Nat.primeFactors_pow p he_pos.ne', hp.primeFactors]
        have hdisj : Disjoint (p ^ e).primeFactors q'.primeFactors := by
          rw [hpe_pf, Finset.disjoint_singleton_left]
          intro hmem
          exact Nat.not_dvd_ordCompl hp hz.ne' (Nat.dvd_of_mem_primeFactors hmem)
        rw [hz_eq, Nat.Coprime.primeFactors_mul hcop, Finset.card_union_of_disjoint hdisj,
          hpe_pf, Finset.card_singleton]
      have hgcd_mul : Nat.gcd z₁ (k ^ 2) =
          Nat.gcd (p ^ e) (k ^ 2) * Nat.gcd q' (k ^ 2) := by
        rw [hz_eq, Nat.gcd_comm, hcop.gcd_mul (k ^ 2), Nat.gcd_comm (k ^ 2), Nat.gcd_comm (k ^ 2)]
      have hsqrt_mul : Real.sqrt (Nat.gcd z₁ (k ^ 2)) =
          Real.sqrt (Nat.gcd (p ^ e) (k ^ 2)) * Real.sqrt (Nat.gcd q' (k ^ 2)) := by
        rw [hgcd_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      rw [hpf, pow_add, pow_one, hsqrt_mul]
      calc ((quadCongSet z₁ k).card : ℝ)
          ≤ ((quadCongSet (p ^ e) k).card : ℝ) * ((quadCongSet q' k).card : ℝ) := hmul_le
        _ ≤ (2 * Real.sqrt (Nat.gcd (p ^ e) (k ^ 2))) *
              ((2 : ℝ) ^ q'.primeFactors.card * Real.sqrt (Nat.gcd q' (k ^ 2))) :=
            mul_le_mul hpe_le ih_q' (Nat.cast_nonneg _) (by positivity)
        _ = (2 * (2 : ℝ) ^ q'.primeFactors.card) *
              (Real.sqrt (Nat.gcd (p ^ e) (k ^ 2)) * Real.sqrt (Nat.gcd q' (k ^ 2))) := by
            ring

/-- **Proposition 5.14 (divisor-sum step)** (`Apoll19.tex:3297-3326`): for a primitive binary
quadratic form $f(m, n) = A m^2 + 2 B m n + C n^2$ with $A C - B^2 = a^2$ ($a \ge 1$),
$$\sum_{m, n < M} \sqrt{\gcd(|f(m, -n)|, 4 a^2)} \le \tau(4 a^2) (2 M^2 + 6 a M).$$ -/
theorem prop_5_14_divisor_sum (A B C : ℤ) (a M : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M)
    (hprim : Int.gcd A (Int.gcd B C) = 1) (hdisc : A * C - B ^ 2 = (a : ℤ) ^ 2) :
    ∑ p ∈ Finset.range M ×ˢ Finset.range M,
      Real.sqrt (Nat.gcd (A * (p.1 : ℤ) ^ 2 - 2 * B * (p.1 : ℤ) * (p.2 : ℤ) +
        C * (p.2 : ℤ) ^ 2).natAbs (4 * a ^ 2)) ≤
      ((4 * a ^ 2).divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 + 6 * (a : ℝ) * (M : ℝ)) := by
  let fval : ℕ × ℕ → ℤ := fun p ↦
    A * (p.1 : ℤ) ^ 2 + 2 * (-B) * (p.1 : ℤ) * (p.2 : ℤ) + C * (p.2 : ℤ) ^ 2
  have hprim' : Int.gcd A (Int.gcd (-B) C) = 1 := by simpa [Int.gcd_neg] using hprim
  have hdisc' : A * C - (-B) ^ 2 = (a : ℤ) ^ 2 := by simpa using hdisc
  have h4a_pos : 0 < 4 * a ^ 2 := by positivity
  have hterm : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
      Real.sqrt (Nat.cast (Nat.gcd (fval p).natAbs (4 * a ^ 2))) ≤
        ∑ d ∈ (4 * a ^ 2).divisors,
          if Int.ofNat d ∣ fval p then Real.sqrt (Nat.cast d) else 0 := by
    intro p _
    let g := Nat.gcd (fval p).natAbs (4 * a ^ 2)
    have hg_mem : g ∈ (4 * a ^ 2).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, h4a_pos.ne'⟩
    have hg_dvd : Int.ofNat g ∣ fval p :=
      Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
    have hle := Finset.single_le_sum (f := fun (d : ℕ) ↦
        if Int.ofNat d ∣ fval p then Real.sqrt (Nat.cast d) else 0)
      (fun d _ ↦ by split_ifs <;> positivity) hg_mem
    have hcond : (if Int.ofNat g ∣ fval p then Real.sqrt (Nat.cast g) else 0) =
        Real.sqrt (Nat.cast g) := by
      simp only [hg_dvd, ↓reduceIte]
    exact hcond ▸ hle
  have hsum_swap :
      (∑ p ∈ Finset.range M ×ˢ Finset.range M,
        ∑ d ∈ (4 * a ^ 2).divisors,
          if Int.ofNat d ∣ fval p then Real.sqrt (Nat.cast d) else 0) =
      ∑ d ∈ (4 * a ^ 2).divisors,
        Real.sqrt (Nat.cast d) * (((Finset.range M ×ˢ Finset.range M).filter
          (fun p ↦ Int.ofNat d ∣ fval p)).card : ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (d : ℕ) _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hd_bound : ∀ d : ℕ, d ∈ (4 * a ^ 2).divisors →
      Real.sqrt (↑d : ℝ) * (((Finset.range M ×ˢ Finset.range M).filter
        (fun p ↦ Int.ofNat d ∣ fval p)).card : ℝ) ≤
      2 * (M : ℝ) ^ 2 + 6 * (a : ℝ) * (M : ℝ) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; simp at hd)
    have hd_le_4a2 : d ≤ 4 * a ^ 2 := Nat.le_of_dvd h4a_pos hd.1
    let g4 := Nat.gcd d 4
    have hg4_pos : 1 ≤ g4 := Nat.gcd_pos_of_pos_right _ (by norm_num)
    have hg4_le : g4 ≤ 4 := Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right d 4)
    let d' := d / g4
    have hd_eq : d' * g4 = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d 4)
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left d 4)) hg4_pos
    have hd'_dvd_d : d' ∣ d := ⟨g4, hd_eq.symm⟩
    have hcop_d'_4 : Nat.Coprime d' (4 / g4) := by
      have h := Nat.coprime_div_gcd_div_gcd (by positivity : 0 < g4)
      simpa [g4, d'] using h
    have hd'_dvd_a2 : d' ∣ a ^ 2 := by
      have hmul : d' * g4 ∣ (4 / g4 * g4) * a ^ 2 := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d 4), hd_eq]
        exact hd.1
      have hmul' : d' * g4 ∣ (4 / g4 * a ^ 2) * g4 := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
      have hd'_dvd : d' ∣ 4 / g4 * a ^ 2 :=
        (Nat.mul_dvd_mul_iff_right hg4_pos).mp hmul'
      exact hcop_d'_4.dvd_of_dvd_mul_left hd'_dvd
    have hd'_dvd_disc : (d' : ℤ) ∣ A * C - (-B) ^ 2 := by
      rw [hdisc']
      exact_mod_cast hd'_dvd_a2
    have hsub_card :
        ((Finset.range M ×ˢ Finset.range M).filter (fun p ↦ Int.ofNat d ∣ fval p)).card ≤
        ((Finset.range M ×ˢ Finset.range M).filter (fun p ↦ (↑d' : ℤ) ∣ fval p)).card := by
      refine Finset.card_le_card fun p hp_mem ↦ ?_
      simp only [Finset.mem_filter] at hp_mem ⊢
      exact ⟨hp_mem.1, dvd_trans (Int.ofNat_dvd.mpr hd'_dvd_d) hp_mem.2⟩
    have h513 := lemma_5_13 A (-B) C d' M hd'_pos hM hprim' hd'_dvd_disc
    have hcard_le : (((Finset.range M ×ˢ Finset.range M).filter
        (fun p ↦ Int.ofNat d ∣ fval p)).card : ℝ) ≤
        (M : ℝ) ^ 2 / Real.sqrt d' + 3 * (M : ℝ) :=
      le_trans (by exact_mod_cast hsub_card) h513
    have hsqrt_d'_pos : 0 < Real.sqrt d' := Real.sqrt_pos.mpr (by exact_mod_cast hd'_pos)
    have hsqrt_div : Real.sqrt d / Real.sqrt d' ≤ 2 := by
      rw [div_le_iff₀ hsqrt_d'_pos]
      have hd_le_4d' : (d : ℝ) ≤ 4 * (d' : ℝ) := by
        have hnat : d ≤ 4 * d' := by
          calc d = d' * g4 := hd_eq.symm
            _ ≤ d' * 4 := Nat.mul_le_mul_left d' hg4_le
            _ = 4 * d' := mul_comm _ _
        exact_mod_cast hnat
      calc Real.sqrt d ≤ Real.sqrt (4 * (d' : ℝ)) := Real.sqrt_le_sqrt hd_le_4d'
        _ = Real.sqrt 4 * Real.sqrt d' := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt d' := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_d_le : Real.sqrt d ≤ 2 * (a : ℝ) := by
      have h4a2_eq : ((4 * a ^ 2 : ℕ) : ℝ) = (2 * (a : ℝ)) ^ 2 := by push_cast; ring
      calc Real.sqrt d ≤ Real.sqrt ((4 * a ^ 2 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hd_le_4a2)
        _ = Real.sqrt ((2 * (a : ℝ)) ^ 2) := by rw [h4a2_eq]
        _ = 2 * (a : ℝ) := Real.sqrt_sq (by positivity)
    calc Real.sqrt (↑d : ℝ) * (((Finset.range M ×ˢ Finset.range M).filter
            (fun p ↦ Int.ofNat d ∣ fval p)).card : ℝ)
        ≤ Real.sqrt (↑d : ℝ) * ((M : ℝ) ^ 2 / Real.sqrt d' + 3 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hcard_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt (↑d : ℝ) / Real.sqrt d') * (M : ℝ) ^ 2 +
            3 * (M : ℝ) * Real.sqrt (↑d : ℝ) := by ring
      _ ≤ 2 * (M : ℝ) ^ 2 + 3 * (M : ℝ) * (2 * (a : ℝ)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hsqrt_div (by positivity)) ?_
          exact mul_le_mul_of_nonneg_left hsqrt_d_le (by positivity)
      _ = 2 * (M : ℝ) ^ 2 + 6 * (a : ℝ) * (M : ℝ) := by ring
  calc ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        Real.sqrt (Nat.gcd (A * (p.1 : ℤ) ^ 2 - 2 * B * (p.1 : ℤ) * (p.2 : ℤ) +
          C * (p.2 : ℤ) ^ 2).natAbs (4 * a ^ 2))
      = ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          Real.sqrt (Nat.cast (Nat.gcd (fval p).natAbs (4 * a ^ 2))) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 4; simp only [fval]; ring
    _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          ∑ d ∈ (4 * a ^ 2).divisors,
            if Int.ofNat d ∣ fval p then Real.sqrt (Nat.cast d) else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ d ∈ (4 * a ^ 2).divisors,
          Real.sqrt (Nat.cast d) * (((Finset.range M ×ˢ Finset.range M).filter
            (fun p ↦ Int.ofNat d ∣ fval p)).card : ℝ) := hsum_swap
    _ ≤ ∑ _d ∈ (4 * a ^ 2).divisors, (2 * (M : ℝ) ^ 2 + 6 * (a : ℝ) * (M : ℝ)) :=
        Finset.sum_le_sum (fun (d : ℕ) hd ↦ hd_bound d hd)
    _ = ((4 * a ^ 2).divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 + 6 * (a : ℝ) * (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- **Proposition 5.14** (`eq:eqeq`): combining the per-value class/representation multiplicity
bound with `prop_5_14_divisor_sum` bounds the number of collisions $f(m, -n) = f'(m', -n')$
over $m, n, m', n' < M$ and $f' \in \mathfrak{F}$ with $a' = a$. -/
theorem prop_5_14 {ι : Type*} (S : Finset (ι × ℕ × ℕ × ℕ × ℕ)) (A B C : ℤ)
    (a M : ℕ) (ha : 1 ≤ a) (hM : 1 ≤ M) (hprim : Int.gcd A (Int.gcd B C) = 1)
    (hdisc : A * C - B ^ 2 = (a : ℤ) ^ 2) (C_rep : ℝ) (hC : 0 ≤ C_rep)
    (hS_sub : ∀ x ∈ S, x.2.1 < M ∧ x.2.2.1 < M)
    (hfiber : ∀ m n : ℕ, m < M → n < M →
      ((S.filter (fun x ↦ x.2.1 = m ∧ x.2.2.1 = n)).card : ℝ) ≤
        C_rep * Real.sqrt (Nat.gcd (A * (m : ℤ) ^ 2 - 2 * B * (m : ℤ) * (n : ℤ) +
          C * (n : ℤ) ^ 2).natAbs (4 * a ^ 2))) :
    (S.card : ℝ) ≤
      C_rep * ((4 * a ^ 2).divisors.card : ℝ) * (2 * (M : ℝ) ^ 2 + 6 * (a : ℝ) * (M : ℝ)) := by
  have hpart : S.card = ∑ p ∈ Finset.range M ×ˢ Finset.range M,
      (S.filter (fun x ↦ x.2.1 = p.1 ∧ x.2.2.1 = p.2)).card := by
    classical
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hx
        rcases hS_sub x hx with ⟨hm, hn⟩
        exact ⟨(x.2.1, x.2.2.1), ⟨hm, hn⟩, hx, rfl, rfl⟩
      · rintro ⟨_, _, hx, _, _⟩
        exact hx
    · intro p _ q _ hpq
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hpq (Prod.ext (hx1.2.1.symm.trans hx2.2.1) (hx1.2.2.symm.trans hx2.2.2))
  have h1 : (S.card : ℝ) = ∑ p ∈ Finset.range M ×ˢ Finset.range M,
      ((S.filter (fun x ↦ x.2.1 = p.1 ∧ x.2.2.1 = p.2)).card : ℝ) := by
    rw [hpart, Nat.cast_sum]
  have h2 : ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        ((S.filter (fun x ↦ x.2.1 = p.1 ∧ x.2.2.1 = p.2)).card : ℝ) ≤
      ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        C_rep * Real.sqrt (Nat.gcd (A * (p.1 : ℤ) ^ 2 - 2 * B * (p.1 : ℤ) * (p.2 : ℤ) +
          C * (p.2 : ℤ) ^ 2).natAbs (4 * a ^ 2)) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact hfiber p.1 p.2 hp.1 hp.2
  have h3 : ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        C_rep * Real.sqrt (Nat.gcd (A * (p.1 : ℤ) ^ 2 - 2 * B * (p.1 : ℤ) * (p.2 : ℤ) +
          C * (p.2 : ℤ) ^ 2).natAbs (4 * a ^ 2)) =
      C_rep * ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        Real.sqrt (Nat.gcd (A * (p.1 : ℤ) ^ 2 - 2 * B * (p.1 : ℤ) * (p.2 : ℤ) +
          C * (p.2 : ℤ) ^ 2).natAbs (4 * a ^ 2)) := by
    rw [← Finset.mul_sum]
  have h4 : C_rep * ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        Real.sqrt (Nat.gcd (A * (p.1 : ℤ) ^ 2 - 2 * B * (p.1 : ℤ) * (p.2 : ℤ) +
          C * (p.2 : ℤ) ^ 2).natAbs (4 * a ^ 2)) ≤
      C_rep * (((4 * a ^ 2).divisors.card : ℝ) *
        (2 * (M : ℝ) ^ 2 + 6 * (a : ℝ) * (M : ℝ))) :=
    mul_le_mul_of_nonneg_left (prop_5_14_divisor_sum A B C a M ha hM hprim hdisc) hC
  linarith

end Papers.arxiv_1205_4416
