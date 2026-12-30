/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.AppendixASpectralGap
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: All-Modulus Generation & Spectral Gap (`th_sg` for All $q \ge 1$)

Extends Varjú's Appendix A generation and v2 Theorem A.3 (`th_sg`, for the chosen spin lifts
without adjoining $-I$) from odd moduli to **all** moduli $q \ge 1$ (including even moduli):

1. **Whitehead / Gaussian elimination at $p = 2$** (`isGamma1_mem_varjuGamma1_of_pow_two_mod16`):
   every real matrix $h \in \mathrm{SL}_2(\mathbb{Z}/2^m\mathbb{Z})$ ($m \ge 4$) satisfying
   $h \equiv I \pmod{2^4}$ lies in $\langle \gamma_1, \gamma_2 \rangle \bmod 2^m$, using the
   explicit 4-factor identity
   $\gamma_1^t \gamma_2 \gamma_1^{-t a^{-1}} \gamma_2^{-a} = \mathrm{diag}(a, a^{-1})$
   for $a = 1 + 4 t$.
2. **CRT surjectivity for $\langle \gamma_1, \gamma_2 \rangle$**:
   by unipotency of $\gamma_1, \gamma_2$, for coprime $q_1, q_2 \ge 1$ the reduction map
   $\langle \gamma_1, \gamma_2 \rangle \bmod (q_1 q_2) \to
     (\langle \gamma_1, \gamma_2 \rangle \bmod q_1) \times
     (\langle \gamma_1, \gamma_2 \rangle \bmod q_2)$
   is surjective.
3. **All-modulus alternating factorization** (`inVarjuGamma12Prod_all`):
   for every $q \ge 1$ and every $g \in \bar\Gamma / \bar\Gamma(q)$,
   `inVarjuGamma12Prod q (72 + 768 ^ 8) g` (a uniform bound in $q$, sufficient for the spectral
   gap; the paper's Lemma A.5 states the sharper numerical bound $10^{13}$).
4. **All-modulus v2 Theorem A.3 (`th_sg_varju_bound_all`, `th_sg_l2_gap_all`)**:
   transfers the uniform subgroup spectral gaps on $\Gamma_1 / \Gamma_1(q)$ and
   $\Gamma_2 / \Gamma_2(q)$ to a uniform combinatorial spectral gap on $\bar\Gamma / \bar\Gamma(q)$
   for **all** moduli $q \ge 1$ (odd and even).
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-! ### 1. Subgroup $\langle \gamma_1, \gamma_2 \rangle \le \mathrm{SL}_2(\mathbb{Z}[i]/(q))$ -/

/-- The subgroup $\langle \gamma_1, \gamma_2 \rangle \le \mathrm{SL}_2(\mathbb{Z}[i]/(q))$. -/
private def varjuGamma1Mat (q : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) (ZiMod q)) :=
  Subgroup.closure {varjuG1 q, varjuG2 q}

/-- Alternating $K$-step factorization using genuine elements of
$\langle \gamma_1, \gamma_2 \rangle$ and powers of $\gamma_3$. -/
private def inVarjuG12Ak (q : ℕ) : ℕ → SpecialLinearGroup (Fin 2) (ZiMod q) → Prop
  | 0, g => g = 1
  | k + 1, g => ∃ g₀ : SpecialLinearGroup (Fin 2) (ZiMod q),
      ∃ m : ℤ, ∃ rest : SpecialLinearGroup (Fin 2) (ZiMod q),
      g₀ ∈ varjuGamma1Mat q ∧ inVarjuG12Ak q k rest ∧ g = g₀ * (varjuG3 q) ^ m * rest

private lemma inVarjuG12Ak_mono {q k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod q)} (hg : inVarjuG12Ak q k₁ g) :
    inVarjuG12Ak q k₂ g := by
  induction hk with
  | refl => exact hg
  | step _ ih =>
    exact ⟨1, 0, g, (varjuGamma1Mat q).one_mem, ih, by simp⟩

private lemma inVarjuG12Ak_mul {q k₁ k₂ : ℕ} {g₁ g₂ : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (hg₁ : inVarjuG12Ak q k₁ g₁) (hg₂ : inVarjuG12Ak q k₂ g₂) :
    inVarjuG12Ak q (k₁ + k₂) (g₁ * g₂) := by
  induction k₁ generalizing g₁ with
  | zero =>
    rw [inVarjuG12Ak] at hg₁; subst hg₁; simpa using hg₂
  | succ k₁ ih =>
    rcases hg₁ with ⟨g₀, m, rest, hg₀, hrest, rfl⟩
    rw [Nat.succ_add]
    exact ⟨g₀, m, rest * g₂, hg₀, ih hrest, by group⟩

/-! ### 2. Unipotent Powers of $\gamma_1$ and $\gamma_2$ -/

private lemma ziMod_four_eq (q : ℕ) : (4 : ZiMod q) = ZiMod.ofZMod 4 := by
  have h1 : (4 : ZiMod q) = 1 + 1 + 1 + 1 := by norm_num
  have h2 : (4 : ZMod q) = 1 + 1 + 1 + 1 := by norm_num
  rw [h1, h2]
  ext <;> simp [ZiMod.ofZMod]

private lemma varjuG1_zpow (q : ℕ) (k : ℤ) :
    ((varjuG1 q) ^ k).val = !![1, ZiMod.ofZMod (4 * (k : ZMod q)); 0, 1] := by
  have h4re : (4 : ZiMod q).re = 4 := congr_arg ZiMod.re (ziMod_four_eq q)
  have h4im : (4 : ZiMod q).im = 0 := congr_arg ZiMod.im (ziMod_four_eq q)
  have hpow : ∀ n : ℕ, ((varjuG1 q) ^ n).val = !![1, ZiMod.ofZMod (4 * (n : ZMod q)); 0, 1] := by
    intro n
    induction n with
    | zero =>
      ext r c <;> fin_cases r <;> fin_cases c <;> simp [ZiMod.ofZMod]
    | succ n ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
      ext r c
      · fin_cases r <;> fin_cases c <;>
          simp [varjuG1, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod, h4re]; ring
      · fin_cases r <;> fin_cases c <;>
          simp [varjuG1, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod, h4im]
  have hinv : ((varjuG1 q)⁻¹).val = !![1, ZiMod.ofZMod (-4 : ZMod q); 0, 1] := by
    let g1inv : SpecialLinearGroup (Fin 2) (ZiMod q) :=
      ⟨!![1, ZiMod.ofZMod (-4 : ZMod q); 0, 1], by simp [Matrix.det_fin_two]⟩
    have hmul : g1inv * varjuG1 q = 1 := by
      refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
      rw [SpecialLinearGroup.coe_mul]
      ext
      · fin_cases r <;> fin_cases c <;>
          simp [g1inv, varjuG1, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod, h4re]
      · fin_cases r <;> fin_cases c <;>
          simp [g1inv, varjuG1, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod, h4im]
    exact congr_arg Subtype.val (eq_inv_of_mul_eq_one_left hmul).symm
  cases k with
  | ofNat n =>
    simpa using hpow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hinv_pow : ∀ m : ℕ, (((varjuG1 q)⁻¹) ^ m).val =
        !![1, ZiMod.ofZMod (-(4 * (m : ZMod q))); 0, 1] := by
      intro m
      induction m with
      | zero =>
        ext r c <;> fin_cases r <;> fin_cases c <;> simp [ZiMod.ofZMod]
      | succ m ih =>
        rw [pow_succ, SpecialLinearGroup.coe_mul, ih, hinv]
        ext r c
        · fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]; ring
        · fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
    rw [hinv_pow (n + 1)]
    ext r c
    · fin_cases r <;> fin_cases c <;> simp [ZiMod.ofZMod]; ring
    · fin_cases r <;> fin_cases c <;> simp [ZiMod.ofZMod]

private lemma varjuG2_zpow (q : ℕ) (k : ℤ) :
    ((varjuG2 q) ^ k).val = !![1, 0; ZiMod.ofZMod (k : ZMod q), 1] := by
  have hpow : ∀ n : ℕ, ((varjuG2 q) ^ n).val = !![1, 0; ZiMod.ofZMod (n : ZMod q), 1] := by
    intro n
    induction n with
    | zero =>
      ext r c <;> fin_cases r <;> fin_cases c <;> simp [ZiMod.ofZMod]
    | succ n ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
      ext r c
      · fin_cases r <;> fin_cases c <;>
          simp [varjuG2, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
      · fin_cases r <;> fin_cases c <;>
          simp [varjuG2, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
  have hinv : ((varjuG2 q)⁻¹).val = !![1, 0; ZiMod.ofZMod (-1 : ZMod q), 1] := by
    let g2inv : SpecialLinearGroup (Fin 2) (ZiMod q) :=
      ⟨!![1, 0; ZiMod.ofZMod (-1 : ZMod q), 1], by simp [Matrix.det_fin_two]⟩
    have hmul : g2inv * varjuG2 q = 1 := by
      refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
      rw [SpecialLinearGroup.coe_mul]
      ext
      · fin_cases r <;> fin_cases c <;>
          simp [g2inv, varjuG2, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
      · fin_cases r <;> fin_cases c <;>
          simp [g2inv, varjuG2, Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
    exact congr_arg Subtype.val (eq_inv_of_mul_eq_one_left hmul).symm
  cases k with
  | ofNat n =>
    simpa using hpow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    have hinv_pow : ∀ m : ℕ, (((varjuG2 q)⁻¹) ^ m).val =
        !![1, 0; ZiMod.ofZMod (-(m : ZMod q)), 1] := by
      intro m
      induction m with
      | zero =>
        ext r c <;> fin_cases r <;> fin_cases c <;> simp [ZiMod.ofZMod]
      | succ m ih =>
        rw [pow_succ, SpecialLinearGroup.coe_mul, ih, hinv]
        ext r c
        · fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]; ring
        · fin_cases r <;> fin_cases c <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
    rw [hinv_pow (n + 1)]
    ext r c
    · fin_cases r <;> fin_cases c <;> simp [ZiMod.ofZMod]
    · fin_cases r <;> fin_cases c <;> simp [ZiMod.ofZMod]

/-! ### 3. Whitehead / Gaussian Elimination for $h \equiv I \pmod{2^4}$ at $q = 2^m$ -/

private lemma isUnit_of_one_add_four_mul_pow_two {m : ℕ} (hm : 1 ≤ m) (t : ZMod (2 ^ m)) :
    IsUnit (1 + 4 * t) := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  rw [← ZMod.natCast_zmod_val (1 + 4 * t), ZMod.isUnit_iff_coprime]
  refine Nat.Coprime.pow_right m ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro h2
  have h2dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have hmod2 : ZMod.castHom h2dvd (ZMod 2) (1 + 4 * t) = 0 := by
    rw [← ZMod.natCast_zmod_val (1 + 4 * t), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr h2
  have hmod2' : ZMod.castHom h2dvd (ZMod 2) (1 + 4 * t) = 1 := by
    simp only [map_add, map_one, map_mul, map_ofNat]
    have h4 : (4 : ZMod 2) = 0 := by decide
    rw [h4, zero_mul, add_zero]
  rw [hmod2'] at hmod2
  exact absurd hmod2 (by decide)

private lemma exists_four_mul_of_castHom_eq_zero {m : ℕ} (hm : 4 ≤ m) (x : ZMod (2 ^ m))
    (hx : ZMod.castHom (Nat.pow_dvd_pow 2 hm) (ZMod (2 ^ 4)) x = 0) :
    ∃ t : ZMod (2 ^ m), x = 4 * t := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  have h16 : (2 ^ 4 : ℕ) ∣ x.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [ZMod.natCast_zmod_val] using hx
  have h4 : 4 ∣ x.val := dvd_trans (by decide : 4 ∣ 2 ^ 4) h16
  rcases h4 with ⟨k, hk⟩
  refine ⟨(k : ZMod (2 ^ m)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul, Nat.cast_ofNat]

/-- Every real matrix $h \in \mathrm{SL}_2(\mathbb{Z}/2^m\mathbb{Z})$ ($m \ge 4$) satisfying
$h \equiv I \pmod{2^4}$ lies in $\langle \gamma_1, \gamma_2 \rangle \bmod 2^m$. -/
private lemma isGamma1_mem_varjuGamma1_of_pow_two_mod16 {m : ℕ} (hm : 4 ≤ m)
    {h : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m))}
    (hg : isGamma1 h) (h16 : sl2ZiProj hm h = 1) :
    h ∈ varjuGamma1Mat (2 ^ m) := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  set a : ZMod (2 ^ m) := (h.val 0 0).re
  set b : ZMod (2 ^ m) := (h.val 0 1).re
  set c : ZMod (2 ^ m) := (h.val 1 0).re
  set d : ZMod (2 ^ m) := (h.val 1 1).re
  have hdet : a * d - b * c = 1 := by
    have hd := congr_arg ZiMod.re h.prop
    rw [Matrix.det_fin_two] at hd
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2] at hd
    simpa [a, b, c, d, ZiMod.sub_re, ZiMod.mul_re] using hd
  have ha16 : ZMod.castHom (Nat.pow_dvd_pow 2 hm) (ZMod (2 ^ 4)) (a - 1) = 0 := by
    have h00 := congr_arg (fun M : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (M.val 0 0).re) h16
    have h00' : ZMod.castHom (Nat.pow_dvd_pow 2 hm) (ZMod (2 ^ 4)) a = 1 := by
      simpa [sl2ZiProj, ziCastPow, a] using h00
    rw [map_sub, map_one, h00', sub_self]
  have hb16 : ZMod.castHom (Nat.pow_dvd_pow 2 hm) (ZMod (2 ^ 4)) b = 0 := by
    have h01 := congr_arg (fun M : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (M.val 0 1).re) h16
    simpa [sl2ZiProj, ziCastPow, b] using h01
  obtain ⟨t, ht⟩ := exists_four_mul_of_castHom_eq_zero hm (a - 1) ha16
  obtain ⟨s, hs⟩ := exists_four_mul_of_castHom_eq_zero hm b hb16
  have ha_eq : a = 1 + 4 * t := by linear_combination ht
  have ha_unit : IsUnit a := ha_eq ▸ isUnit_of_one_add_four_mul_pow_two (by omega) t
  obtain ⟨u, hu⟩ := ha_unit
  have hua : (u : ZMod (2 ^ m)) = a := hu
  set ainv : ZMod (2 ^ m) := ↑u⁻¹
  have h_ainv_mul : a * ainv = 1 := by
    rw [← hua]; exact Units.mul_inv u
  have h_mul_ainv : ainv * a = 1 := by
    rw [← hua]; exact Units.inv_mul u
  let g1 := varjuG1 (2 ^ m)
  let g2 := varjuG2 (2 ^ m)
  let k_left : ℤ := ((c * ainv).val : ℤ)
  let k_t : ℤ := (t.val : ℤ)
  let k_t2 : ℤ := ((-(t * ainv)).val : ℤ)
  let k_a : ℤ := ((-a).val : ℤ)
  let k_right : ℤ := ((s * ainv).val : ℤ)
  have hcast : ∀ x : ZMod (2 ^ m), ((x.val : ℤ) : ZMod (2 ^ m)) = x := fun x ↦ by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have heq : h = g2 ^ k_left * (g1 ^ k_t * g2 ^ (1 : ℤ) * g1 ^ k_t2 * g2 ^ k_a) *
      g1 ^ k_right := by
    refine Subtype.ext (Matrix.ext fun r c' ↦ ?_)
    have hdiag : (g1 ^ k_t * g2 ^ (1 : ℤ) * g1 ^ k_t2 * g2 ^ k_a).val =
        !![ZiMod.ofZMod a, 0; 0, ZiMod.ofZMod ainv] := by
      have h12 : (g1 ^ k_t * g2 ^ (1 : ℤ)).val =
          !![ZiMod.ofZMod a, ZiMod.ofZMod (4 * t); 1, 1] := by
        simp only [g1, g2, k_t, SpecialLinearGroup.coe_mul, varjuG1_zpow, varjuG2_zpow, hcast]
        ext i j
        · fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod, ha_eq]
        · fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
      have h34 : (g1 ^ k_t2 * g2 ^ k_a).val =
          !![ZiMod.ofZMod a, ZiMod.ofZMod (-4 * t * ainv); ZiMod.ofZMod (-a), 1] := by
        simp only [g1, g2, k_t2, k_a, SpecialLinearGroup.coe_mul, varjuG1_zpow, varjuG2_zpow, hcast]
        ext i j
        · fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
          · linear_combination 4 * t * h_ainv_mul - ha_eq
          · ring
        · fin_cases i <;> fin_cases j <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
      have hassoc : g1 ^ k_t * g2 ^ (1 : ℤ) * g1 ^ k_t2 * g2 ^ k_a =
          (g1 ^ k_t * g2 ^ (1 : ℤ)) * (g1 ^ k_t2 * g2 ^ k_a) := by group
      rw [hassoc, SpecialLinearGroup.coe_mul, h12, h34]
      ext i j
      · fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
        · linear_combination a * ha_eq
        · linear_combination -4 * t * h_ainv_mul
        · linear_combination ainv * ha_eq - h_ainv_mul
      · fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
    have hd_eq : d = ainv * (1 + b * c) := by
      have : a * d = 1 + b * c := by linear_combination hdet
      calc d = (ainv * a) * d := by rw [h_mul_ainv, one_mul]
        _ = ainv * (a * d) := by rw [mul_assoc]
        _ = ainv * (1 + b * c) := by rw [this]
    have hprod : (g2 ^ k_left * (g1 ^ k_t * g2 ^ (1 : ℤ) * g1 ^ k_t2 * g2 ^ k_a) *
        g1 ^ k_right).val =
        !![ZiMod.ofZMod a, ZiMod.ofZMod b; ZiMod.ofZMod c, ZiMod.ofZMod d] := by
      rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hdiag]
      simp only [g1, g2, k_left, k_right, varjuG2_zpow, varjuG1_zpow, hcast]
      ext i j
      · fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
        · linear_combination 4 * s * h_ainv_mul - hs
        · linear_combination c * h_mul_ainv
        · linear_combination c * 4 * s * ainv * h_ainv_mul - ainv * c * hs - hd_eq
      · fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, ZiMod.ofZMod]
    rw [hprod]
    fin_cases r <;> fin_cases c'
    · exact hg.1
    · exact hg.2.1
    · exact hg.2.2.1
    · exact hg.2.2.2
  rw [heq]
  have hg1_mem : g1 ∈ varjuGamma1Mat (2 ^ m) := Subgroup.subset_closure (Or.inl rfl)
  have hg2_mem : g2 ∈ varjuGamma1Mat (2 ^ m) := Subgroup.subset_closure (Or.inr rfl)
  exact (varjuGamma1Mat (2 ^ m)).mul_mem
    ((varjuGamma1Mat (2 ^ m)).mul_mem
      ((varjuGamma1Mat (2 ^ m)).zpow_mem hg2_mem _)
      ((varjuGamma1Mat (2 ^ m)).mul_mem
        ((varjuGamma1Mat (2 ^ m)).mul_mem
          ((varjuGamma1Mat (2 ^ m)).mul_mem
            ((varjuGamma1Mat (2 ^ m)).zpow_mem hg1_mem _)
            ((varjuGamma1Mat (2 ^ m)).zpow_mem hg2_mem _))
          ((varjuGamma1Mat (2 ^ m)).zpow_mem hg1_mem _))
        ((varjuGamma1Mat (2 ^ m)).zpow_mem hg2_mem _)))
    ((varjuGamma1Mat (2 ^ m)).zpow_mem hg1_mem _)

/-! ### 4. CRT Surjectivity for $\langle \gamma_1, \gamma_2 \rangle$ and `inVarjuG12Ak` -/

private lemma sl2ZiReduce_varjuG1_pub {d q : ℕ} (hd : d ∣ q) :
    sl2ZiReduce hd (varjuG1 q) = varjuG1 d := by
  ext r c
  · fin_cases r <;> fin_cases c
    · exact map_one _
    · exact congr_arg ZiMod.re (show ziModReduce hd (4 : ZiMod q) = 4 from map_ofNat _ 4)
    · exact map_zero _
    · exact map_one _
  · fin_cases r <;> fin_cases c <;> exact map_zero _

private lemma sl2ZiReduce_varjuG2_pub {d q : ℕ} (hd : d ∣ q) :
    sl2ZiReduce hd (varjuG2 q) = varjuG2 d := by
  ext r c
  · fin_cases r <;> fin_cases c
    · exact map_one _
    · exact map_zero _
    · exact map_one _
    · exact map_one _
  · fin_cases r <;> fin_cases c <;> exact map_zero _

private lemma cast_val_eq_castHom {d q : ℕ} [NeZero q] (hd : d ∣ q) (x : ZMod q) :
    ((x.val : ℤ) : ZMod d) = ZMod.castHom hd (ZMod d) x := by
  rw [Int.cast_natCast, ← map_natCast (ZMod.castHom hd (ZMod d)), ZMod.natCast_zmod_val]

private lemma varjuGamma1_crt_lift_left {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂)
    (g₁ : SpecialLinearGroup (Fin 2) (ZiMod q₁)) (hg₁ : g₁ ∈ varjuGamma1Mat q₁) :
    ∃ g : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂)),
      g ∈ varjuGamma1Mat (q₁ * q₂) ∧
      sl2ZiReduce (dvd_mul_right q₁ q₂) g = g₁ ∧
      sl2ZiReduce (dvd_mul_left q₂ q₁) g = 1 := by
  have : NeZero (q₁ * q₂) := ⟨by positivity⟩
  let cr := ZMod.chineseRemainder hcop
  let u : ℤ := ((cr.symm (1, 0)).val : ℤ)
  have hu1 : (u : ZMod q₁) = 1 := by
    rw [cast_val_eq_castHom (dvd_mul_right q₁ q₂)]
    have := congr_arg Prod.fst (cr.apply_symm_apply ((1 : ZMod q₁), (0 : ZMod q₂)))
    simpa [cr, ZMod.chineseRemainder] using this
  have hu2 : (u : ZMod q₂) = 0 := by
    rw [cast_val_eq_castHom (dvd_mul_left q₂ q₁)]
    have := congr_arg Prod.snd (cr.apply_symm_apply ((1 : ZMod q₁), (0 : ZMod q₂)))
    simpa [cr, ZMod.chineseRemainder] using this
  have h4re1 : (4 : ZiMod q₁).re = 4 := congr_arg ZiMod.re (ziMod_four_eq q₁)
  have h4im1 : (4 : ZiMod q₁).im = 0 := congr_arg ZiMod.im (ziMod_four_eq q₁)
  induction hg₁ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨(varjuG1 (q₁ * q₂)) ^ u,
        (varjuGamma1Mat (q₁ * q₂)).zpow_mem (Subgroup.subset_closure (Or.inl rfl)) u, ?_, ?_⟩
      · rw [map_zpow, sl2ZiReduce_varjuG1_pub]
        refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
        rw [varjuG1_zpow, hu1, mul_one]
        fin_cases r <;> fin_cases c <;> ext <;> simp [varjuG1, ZiMod.ofZMod, h4re1, h4im1]
      · rw [map_zpow, sl2ZiReduce_varjuG1_pub]
        refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
        rw [varjuG1_zpow, hu2, mul_zero]
        fin_cases r <;> fin_cases c <;> ext <;> simp [ZiMod.ofZMod]
    · refine ⟨(varjuG2 (q₁ * q₂)) ^ u,
        (varjuGamma1Mat (q₁ * q₂)).zpow_mem (Subgroup.subset_closure (Or.inr rfl)) u, ?_, ?_⟩
      · rw [map_zpow, sl2ZiReduce_varjuG2_pub]
        refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
        rw [varjuG2_zpow, hu1]
        fin_cases r <;> fin_cases c <;> ext <;> simp [varjuG2, ZiMod.ofZMod]
      · rw [map_zpow, sl2ZiReduce_varjuG2_pub]
        refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
        rw [varjuG2_zpow, hu2]
        fin_cases r <;> fin_cases c <;> ext <;> simp [ZiMod.ofZMod]
  | one =>
    exact ⟨1, (varjuGamma1Mat _).one_mem, map_one _, map_one _⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨gx, hgx_mem, hgx1, hgx2⟩
    rcases ihy with ⟨gy, hgy_mem, hgy1, hgy2⟩
    exact ⟨gx * gy, (varjuGamma1Mat _).mul_mem hgx_mem hgy_mem,
      by rw [map_mul, hgx1, hgy1], by rw [map_mul, hgx2, hgy2, mul_one]⟩
  | inv x _ ihx =>
    rcases ihx with ⟨gx, hgx_mem, hgx1, hgx2⟩
    exact ⟨gx⁻¹, (varjuGamma1Mat _).inv_mem hgx_mem,
      by rw [map_inv, hgx1], by rw [map_inv, hgx2, inv_one]⟩

private lemma varjuGamma1_crt_lift_right {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂)
    (g₂ : SpecialLinearGroup (Fin 2) (ZiMod q₂)) (hg₂ : g₂ ∈ varjuGamma1Mat q₂) :
    ∃ g : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂)),
      g ∈ varjuGamma1Mat (q₁ * q₂) ∧
      sl2ZiReduce (dvd_mul_right q₁ q₂) g = 1 ∧
      sl2ZiReduce (dvd_mul_left q₂ q₁) g = g₂ := by
  have : NeZero (q₁ * q₂) := ⟨by positivity⟩
  let cr := ZMod.chineseRemainder hcop
  let v : ℤ := ((cr.symm (0, 1)).val : ℤ)
  have hv1 : (v : ZMod q₁) = 0 := by
    rw [cast_val_eq_castHom (dvd_mul_right q₁ q₂)]
    have := congr_arg Prod.fst (cr.apply_symm_apply ((0 : ZMod q₁), (1 : ZMod q₂)))
    simpa [cr, ZMod.chineseRemainder] using this
  have hv2 : (v : ZMod q₂) = 1 := by
    rw [cast_val_eq_castHom (dvd_mul_left q₂ q₁)]
    have := congr_arg Prod.snd (cr.apply_symm_apply ((0 : ZMod q₁), (1 : ZMod q₂)))
    simpa [cr, ZMod.chineseRemainder] using this
  have h4re2 : (4 : ZiMod q₂).re = 4 := congr_arg ZiMod.re (ziMod_four_eq q₂)
  have h4im2 : (4 : ZiMod q₂).im = 0 := congr_arg ZiMod.im (ziMod_four_eq q₂)
  induction hg₂ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine ⟨(varjuG1 (q₁ * q₂)) ^ v,
        (varjuGamma1Mat (q₁ * q₂)).zpow_mem (Subgroup.subset_closure (Or.inl rfl)) v, ?_, ?_⟩
      · rw [map_zpow, sl2ZiReduce_varjuG1_pub]
        refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
        rw [varjuG1_zpow, hv1, mul_zero]
        fin_cases r <;> fin_cases c <;> ext <;> simp [ZiMod.ofZMod]
      · rw [map_zpow, sl2ZiReduce_varjuG1_pub]
        refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
        rw [varjuG1_zpow, hv2, mul_one]
        fin_cases r <;> fin_cases c <;> ext <;> simp [varjuG1, ZiMod.ofZMod, h4re2, h4im2]
    · refine ⟨(varjuG2 (q₁ * q₂)) ^ v,
        (varjuGamma1Mat (q₁ * q₂)).zpow_mem (Subgroup.subset_closure (Or.inr rfl)) v, ?_, ?_⟩
      · rw [map_zpow, sl2ZiReduce_varjuG2_pub]
        refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
        rw [varjuG2_zpow, hv1]
        fin_cases r <;> fin_cases c <;> ext <;> simp [ZiMod.ofZMod]
      · rw [map_zpow, sl2ZiReduce_varjuG2_pub]
        refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
        rw [varjuG2_zpow, hv2]
        fin_cases r <;> fin_cases c <;> ext <;> simp [varjuG2, ZiMod.ofZMod]
  | one =>
    exact ⟨1, (varjuGamma1Mat _).one_mem, map_one _, map_one _⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨gx, hgx_mem, hgx1, hgx2⟩
    rcases ihy with ⟨gy, hgy_mem, hgy1, hgy2⟩
    exact ⟨gx * gy, (varjuGamma1Mat _).mul_mem hgx_mem hgy_mem,
      by rw [map_mul, hgx1, hgy1, mul_one], by rw [map_mul, hgx2, hgy2]⟩
  | inv x _ ihx =>
    rcases ihx with ⟨gx, hgx_mem, hgx1, hgx2⟩
    exact ⟨gx⁻¹, (varjuGamma1Mat _).inv_mem hgx_mem,
      by rw [map_inv, hgx1, inv_one], by rw [map_inv, hgx2]⟩

private lemma sl2ZiReduce_crt_inj_pub {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    {g h : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂))}
    (h1 : sl2ZiReduce (dvd_mul_right q₁ q₂) g = sl2ZiReduce (dvd_mul_right q₁ q₂) h)
    (h2 : sl2ZiReduce (dvd_mul_left q₂ q₁) g = sl2ZiReduce (dvd_mul_left q₂ q₁) h) :
    g = h := by
  let cr := ZMod.chineseRemainder hcop
  ext r c
  · apply cr.injective
    refine Prod.ext ?_ ?_
    · have := congr_arg (fun M : SpecialLinearGroup (Fin 2) (ZiMod q₁) ↦ (M.val r c).re) h1
      simpa [cr, ZMod.chineseRemainder, sl2ZiReduce, ziModReduce] using this
    · have := congr_arg (fun M : SpecialLinearGroup (Fin 2) (ZiMod q₂) ↦ (M.val r c).re) h2
      simpa [cr, ZMod.chineseRemainder, sl2ZiReduce, ziModReduce] using this
  · apply cr.injective
    refine Prod.ext ?_ ?_
    · have := congr_arg (fun M : SpecialLinearGroup (Fin 2) (ZiMod q₁) ↦ (M.val r c).im) h1
      simpa [cr, ZMod.chineseRemainder, sl2ZiReduce, ziModReduce] using this
    · have := congr_arg (fun M : SpecialLinearGroup (Fin 2) (ZiMod q₂) ↦ (M.val r c).im) h2
      simpa [cr, ZMod.chineseRemainder, sl2ZiReduce, ziModReduce] using this

private lemma inVarjuG12Ak_crt {q₁ q₂ k : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂))}
    (hg₁ : inVarjuG12Ak q₁ k (sl2ZiReduce (dvd_mul_right q₁ q₂) g))
    (hg₂ : inVarjuG12Ak q₂ k (sl2ZiReduce (dvd_mul_left q₂ q₁) g)) :
    inVarjuG12Ak (q₁ * q₂) k g := by
  have : NeZero (q₁ * q₂) := ⟨by positivity⟩
  induction k generalizing g with
  | zero =>
    rw [inVarjuG12Ak] at hg₁ hg₂ ⊢
    exact sl2ZiReduce_crt_inj_pub hcop (by simpa using hg₁) (by simpa using hg₂)
  | succ k ih =>
    rcases hg₁ with ⟨g₁₀, m₁, rest₁, hg₁₀, hrest₁, heq₁⟩
    rcases hg₂ with ⟨g₂₀, m₂, rest₂, hg₂₀, hrest₂, heq₂⟩
    obtain ⟨a₁, ha₁_mem, ha₁_1, ha₁_2⟩ := varjuGamma1_crt_lift_left hq₁ hq₂ hcop g₁₀ hg₁₀
    obtain ⟨a₂, ha₂_mem, ha₂_1, ha₂_2⟩ := varjuGamma1_crt_lift_right hq₁ hq₂ hcop g₂₀ hg₂₀
    let g₀ := a₁ * a₂
    have hg₀_mem : g₀ ∈ varjuGamma1Mat (q₁ * q₂) :=
      (varjuGamma1Mat (q₁ * q₂)).mul_mem ha₁_mem ha₂_mem
    have hg₀_1 : sl2ZiReduce (dvd_mul_right q₁ q₂) g₀ = g₁₀ := by
      simp [g₀, map_mul, ha₁_1, ha₂_1]
    have hg₀_2 : sl2ZiReduce (dvd_mul_left q₂ q₁) g₀ = g₂₀ := by
      simp [g₀, map_mul, ha₁_2, ha₂_2]
    let cr := ZMod.chineseRemainder hcop
    let m : ℤ := ((cr.symm ((m₁ : ZMod q₁), (m₂ : ZMod q₂))).val : ℤ)
    have hm1 : (m : ZMod q₁) = (m₁ : ZMod q₁) := by
      rw [cast_val_eq_castHom (dvd_mul_right q₁ q₂)]
      have := congr_arg Prod.fst (cr.apply_symm_apply ((m₁ : ZMod q₁), (m₂ : ZMod q₂)))
      simpa [cr, ZMod.chineseRemainder] using this
    have hm2 : (m : ZMod q₂) = (m₂ : ZMod q₂) := by
      rw [cast_val_eq_castHom (dvd_mul_left q₂ q₁)]
      have := congr_arg Prod.snd (cr.apply_symm_apply ((m₁ : ZMod q₁), (m₂ : ZMod q₂)))
      simpa [cr, ZMod.chineseRemainder] using this
    have hgm1 : sl2ZiReduce (dvd_mul_right q₁ q₂) ((varjuG3 (q₁ * q₂)) ^ m) =
        (varjuG3 q₁) ^ m₁ := by
      rw [map_zpow, sl2ZiReduce_varjuG3]
      refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
      rw [varjuG3_zpow, varjuG3_zpow]
      have hmz : (m : ZiMod q₁) = (m₁ : ZiMod q₁) := by
        ext
        · simpa using hm1
        · simp
      rw [hmz]
    have hgm2 : sl2ZiReduce (dvd_mul_left q₂ q₁) ((varjuG3 (q₁ * q₂)) ^ m) =
        (varjuG3 q₂) ^ m₂ := by
      rw [map_zpow, sl2ZiReduce_varjuG3]
      refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
      rw [varjuG3_zpow, varjuG3_zpow]
      have hmz : (m : ZiMod q₂) = (m₂ : ZiMod q₂) := by
        ext
        · simpa using hm2
        · simp
      rw [hmz]
    let rest := (g₀ * (varjuG3 (q₁ * q₂)) ^ m)⁻¹ * g
    have hrest_1 : sl2ZiReduce (dvd_mul_right q₁ q₂) rest = rest₁ := by
      simp only [rest, map_mul, map_inv, hg₀_1, hgm1, heq₁]
      group
    have hrest_2 : sl2ZiReduce (dvd_mul_left q₂ q₁) rest = rest₂ := by
      simp only [rest, map_mul, map_inv, hg₀_2, hgm2, heq₂]
      group
    refine ⟨g₀, m, rest, hg₀_mem, ih (hrest_1.symm ▸ hrest₁) (hrest_2.symm ▸ hrest₂), ?_⟩
    simp only [rest]; group

private lemma inVarjuG12Ak_eq_of_mul {q q₁ q₂ k : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (heq : q = q₁ * q₂) (hcop : Nat.Coprime q₁ q₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (hg₁ : inVarjuG12Ak q₁ k (sl2ZiReduce (heq ▸ dvd_mul_right q₁ q₂) g))
    (hg₂ : inVarjuG12Ak q₂ k (sl2ZiReduce (heq ▸ dvd_mul_left q₂ q₁) g)) :
    inVarjuG12Ak q k g := by
  subst heq
  exact inVarjuG12Ak_crt hq₁ hq₂ hcop hg₁ hg₂

/-! ### 5. All-Modulus Kernel and Full-Group Alternating Factorization -/

private lemma inVarjuAk_to_inVarjuG12Ak_of_odd {q : ℕ} [NeZero q] (hq_odd : Odd q) :
    ∀ (K : ℕ) (g : SpecialLinearGroup (Fin 2) (ZiMod q)),
      inVarjuAk q K g → inVarjuG12Ak q K g := by
  intro K
  induction K with
  | zero => intro g hg; exact hg
  | succ k ih =>
    intro g hg
    rcases hg with ⟨g₀, m, rest, hg₀, hrest, rfl⟩
    exact ⟨g₀, m, rest, isGamma1_mem_varjuGamma1_of_odd hq_odd hg₀, ih rest hrest, rfl⟩

private lemma lemma_A_4_p2_ker_g12 (m : ℕ) (hm : 8 ≤ m)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m))) (hg : sl2ZiProj hm g = 1) :
    inVarjuG12Ak (2 ^ m) 3 g := by
  rcases lemma_A_4_p2_ker_strong m hm g hg with
    ⟨h₁, h₂, h₃, hh₁, hh₂, hh₃, h16_1, h16_2, h16_3, rfl⟩
  have hm₁ : h₁ ∈ varjuGamma1Mat (2 ^ m) :=
    isGamma1_mem_varjuGamma1_of_pow_two_mod16 (by omega) hh₁ h16_1
  have hm₂ : h₂ ∈ varjuGamma1Mat (2 ^ m) :=
    isGamma1_mem_varjuGamma1_of_pow_two_mod16 (by omega) hh₂ h16_2
  have hm₃ : h₃ ∈ varjuGamma1Mat (2 ^ m) :=
    isGamma1_mem_varjuGamma1_of_pow_two_mod16 (by omega) hh₃ h16_3
  refine ⟨h₁, 1, h₂ * varjuG3 (2 ^ m) * h₃ * (varjuG3 (2 ^ m)) ^ (-2 : ℤ), hm₁, ?_, by group⟩
  refine ⟨h₂, 1, h₃ * (varjuG3 (2 ^ m)) ^ (-2 : ℤ), hm₂, ?_, by group⟩
  exact ⟨h₃, -2, 1, hm₃, rfl, by group⟩

private lemma sl2ZiReduce_comp_pub {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c)
    (g : SpecialLinearGroup (Fin 2) (ZiMod c)) :
    sl2ZiReduce hab (sl2ZiReduce hbc g) = sl2ZiReduce (hab.trans hbc) g := by
  ext r c'
  · simp only [sl2ZiReduce, SpecialLinearGroup.map_apply_coe, Matrix.map_apply, ziModReduce,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact RingHom.congr_fun (ZMod.castHom_comp hab hbc) _
  · simp only [sl2ZiReduce, SpecialLinearGroup.map_apply_coe, Matrix.map_apply, ziModReduce,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    exact RingHom.congr_fun (ZMod.castHom_comp hab hbc) _

private lemma lemma_A_4_full_ker_g12 (q : ℕ) (hq : 1 ≤ q)
    (g : SpecialLinearGroup (Fin 2) (ZiMod q))
    (hker : sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g = 1) :
    inVarjuG12Ak q 72 g := by
  let e := q.factorization 2
  let q₁ := 2 ^ e
  let q₂ := q / q₁
  have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q 2
  have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
  have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow e 2 (by norm_num)
  have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) hq₁_pos
  have : NeZero q₂ := ⟨by omega⟩
  have hcop : Nat.Coprime q₁ q₂ := by
    refine Nat.Coprime.pow_left e ?_
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega))
  have hq₂_odd : Odd q₂ := by
    have hnot2 : ¬ 2 ∣ q₂ := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have h1 : inVarjuG12Ak q₁ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g) := by
    by_cases he8 : e ≤ 8
    · have h2e_dvd : q₁ ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd hq₁_dvd ((Nat.pow_dvd_pow 2 he8).trans (dvd_mul_right _ _))
      have hg1 : sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g = 1 := by
        rw [← sl2ZiReduce_comp_pub h2e_dvd (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g, hker, map_one]
      rw [hg1]
      exact inVarjuG12Ak_mono (k₁ := 0) (by omega) rfl
    · have he8' : 8 ≤ e := by omega
      have h28_dvd : 2 ^ 8 ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd ((Nat.pow_dvd_pow 2 he8').trans hq₁_dvd) (dvd_mul_right _ _)
      have hker8 : sl2ZiProj he8' (sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g) = 1 := by
        have hcast : sl2ZiProj he8' (sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g) =
            sl2ZiReduce (Nat.pow_dvd_pow 2 he8')
              (sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g) := by
          ext r c <;> rfl
        rw [hcast, sl2ZiReduce_comp_pub,
          ← sl2ZiReduce_comp_pub h28_dvd (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g, hker, map_one]
      exact inVarjuG12Ak_mono (by omega) (lemma_A_4_p2_ker_g12 e he8' _ hker8)
  have h2 : inVarjuG12Ak q₂ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_left q₂ q₁) g) := by
    have hdvd_gcd2 : Nat.gcd q₂ (2 ^ 8 * 3) ∣ Nat.gcd q (2 ^ 8 * 3) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (hq_eq ▸ dvd_mul_left q₂ q₁))
        (Nat.gcd_dvd_right _ _)
    have hker2 : sl2ZiReduce (Nat.gcd_dvd_left q₂ (2 ^ 8 * 3))
        (sl2ZiReduce (hq_eq ▸ dvd_mul_left q₂ q₁) g) = 1 := by
      rw [sl2ZiReduce_comp_pub,
        ← sl2ZiReduce_comp_pub hdvd_gcd2 (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g, hker, map_one]
    exact inVarjuAk_to_inVarjuG12Ak_of_odd hq₂_odd 72 _
      (lemma_A_4_full_ker q₂ hq₂_pos _ hker2)
  exact inVarjuG12Ak_eq_of_mul hq₁_pos hq₂_pos hq_eq hcop h1 h2

private lemma inVarjuG12Ak_to_inVarjuGamma12Prod {q : ℕ} :
    ∀ (K : ℕ) (g : varjuGammaBar q), inVarjuG12Ak q K g.val → inVarjuGamma12Prod q K g := by
  intro K
  induction K with
  | zero =>
    intro g hg
    have hg1 : g = 1 := Subtype.ext hg
    subst hg1
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    simp [finProd]
  | succ k ih =>
    intro g hg
    rcases hg with ⟨g₀, m, rest, hg₀_cl, hrest_ak, hg_eq⟩
    have hcl_le : varjuGamma1Mat q ≤ varjuGammaBar q := by
      rw [varjuGamma1Mat, Subgroup.closure_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Subgroup.subset_closure (Or.inl rfl)
      · exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
    have hg₀_bar_mem : g₀ ∈ varjuGammaBar q := hcl_le hg₀_cl
    let g₀Bar : varjuGammaBar q := ⟨g₀, hg₀_bar_mem⟩
    have hg₀_sub1 : g₀Bar ∈ varjuGamma1Sub q := by
      have hmap : varjuGamma1Mat q ≤ (varjuGamma1Sub q).map (varjuGammaBar q).subtype := by
        rw [varjuGamma1Mat, Subgroup.closure_le]
        intro x hx
        rcases hx with rfl | rfl
        · exact ⟨varjuG1Bar q, Subgroup.subset_closure (Or.inl rfl), rfl⟩
        · exact ⟨varjuG2Bar q, Subgroup.subset_closure (Or.inr rfl), rfl⟩
      rcases hmap hg₀_cl with ⟨y, hy1, hy_eq⟩
      have hy_sub : y = g₀Bar := Subtype.ext hy_eq
      exact hy_sub ▸ hy1
    let b₀Bar : varjuGammaBar q := (varjuG3Bar q) ^ m
    have hb₀_sub2 : b₀Bar ∈ varjuGamma2Sub q :=
      (varjuGamma2Sub q).zpow_mem (Subgroup.subset_closure (Or.inr rfl)) m
    have hrest_mem : rest ∈ varjuGammaBar q := by
      have h1 : rest = (g₀ * (varjuG3 q) ^ m)⁻¹ * g.val := by rw [hg_eq]; group
      rw [h1]
      exact (varjuGammaBar q).mul_mem
        ((varjuGammaBar q).inv_mem ((varjuGammaBar q).mul_mem hg₀_bar_mem
          ((varjuGammaBar q).zpow_mem (Subgroup.subset_closure (Or.inr (Or.inr rfl))) m)))
        g.prop
    let restBar : varjuGammaBar q := ⟨rest, hrest_mem⟩
    rcases ih restBar hrest_ak with ⟨a', b', ha', hb', hprod'⟩
    let a : Fin (k + 1) → varjuGammaBar q := Fin.cons g₀Bar a'
    let b : Fin (k + 1) → varjuGammaBar q := Fin.cons b₀Bar b'
    refine ⟨a, b, fun i ↦ Fin.cases hg₀_sub1 (fun j ↦ ha' j) i,
      fun i ↦ Fin.cases hb₀_sub2 (fun j ↦ hb' j) i, ?_⟩
    have hg_bar : g = g₀Bar * b₀Bar * restBar := Subtype.ext hg_eq
    rw [hg_bar, ← hprod']
    change (finProd (fun j : Fin (2 * k + 2) ↦
      if j.val % 2 = 0 then a ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩
      else b ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩)) = _
    dsimp only [finProd]
    rw [← mul_assoc]
    have h0 : (if ((0 : Fin (2 * k + 2)).val % 2 = 0) then
        a ⟨(0 : Fin (2 * k + 2)).val / 2, Nat.div_lt_of_lt_mul (0 : Fin (2 * k + 2)).isLt⟩
        else b ⟨(0 : Fin (2 * k + 2)).val / 2,
          Nat.div_lt_of_lt_mul (0 : Fin (2 * k + 2)).isLt⟩) = g₀Bar := by simp [a]
    have h1 : (if ((Fin.succ (0 : Fin (2 * k + 1))).val % 2 = 0) then
        a ⟨(Fin.succ (0 : Fin (2 * k + 1))).val / 2,
          Nat.div_lt_of_lt_mul (Fin.succ (0 : Fin (2 * k + 1))).isLt⟩
        else b ⟨(Fin.succ (0 : Fin (2 * k + 1))).val / 2,
          Nat.div_lt_of_lt_mul (Fin.succ (0 : Fin (2 * k + 1))).isLt⟩) = b₀Bar := by simp [b]
    have hrest : finProd (fun j : Fin (2 * k) ↦
        if (Fin.succ (Fin.succ j)).val % 2 = 0 then
          a ⟨(Fin.succ (Fin.succ j)).val / 2,
            Nat.div_lt_of_lt_mul (Fin.succ (Fin.succ j)).isLt⟩
        else b ⟨(Fin.succ (Fin.succ j)).val / 2,
          Nat.div_lt_of_lt_mul (Fin.succ (Fin.succ j)).isLt⟩) =
        finProd (fun j : Fin (2 * k) ↦
          if j.val % 2 = 0 then a' ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩
          else b' ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩) := by
      congr 1
      funext j
      have hmod : (j.val + 1 + 1) % 2 = j.val % 2 := by omega
      have hdiv : (j.val + 1 + 1) / 2 = j.val / 2 + 1 := by omega
      simp only [Fin.val_succ, hmod, hdiv]
      split_ifs
      · simp only [a]
        exact Fin.cons_succ (α := fun _ ↦ ↥(varjuGammaBar q))
          g₀Bar a' ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩
      · simp only [b]
        exact Fin.cons_succ (α := fun _ ↦ ↥(varjuGammaBar q))
          b₀Bar b' ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩
    rw [h0, h1, hrest]

private lemma word_exists_short_of_fintype {G : Type*} [Group G] [Fintype G]
    (gen : Fin 6 → G) {x : G} (hx : ∃ L : ℕ, ∃ w : Fin L → Fin 6,
      (List.ofFn (fun i ↦ gen (w i))).prod = x) :
    ∃ L : ℕ, L ≤ Fintype.card G ∧ ∃ w : Fin L → Fin 6,
      (List.ofFn (fun i ↦ gen (w i))).prod = x := by
  classical
  let P : ℕ → Prop := fun L ↦ ∃ w : Fin L → Fin 6, (List.ofFn (fun i ↦ gen (w i))).prod = x
  have hP : ∃ L, P L := hx
  let L₀ := Nat.find hP
  have hL₀ : P L₀ := Nat.find_spec hP
  rcases hL₀ with ⟨w, hw⟩
  refine ⟨L₀, ?_, w, hw⟩
  by_contra hgt
  push Not at hgt
  let pref : Fin (L₀ + 1) → G := fun k ↦
    ((List.ofFn (fun i : Fin L₀ ↦ gen (w i))).take k.val).prod
  have hcard : Fintype.card G < Fintype.card (Fin (L₀ + 1)) := by
    simp only [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hEq.symm (by omega)
  let L_list := List.ofFn (fun k : Fin L₀ ↦ gen (w k))
  let L_short := L_list.take i.val ++ L_list.drop j.val
  have hlen_short : L_short.length < L₀ := by
    simp only [L_short, L_list, List.length_append, List.length_take, List.length_drop,
      List.length_ofFn]
    omega
  have hprod_short : L_short.prod = x := by
    have hsplit : L_list = L_list.take j.val ++ L_list.drop j.val :=
      (List.take_append_drop _ _).symm
    have hp1 : L_list.prod = (L_list.take j.val).prod * (L_list.drop j.val).prod := by
      conv_lhs => rw [hsplit]
      exact List.prod_append
    rw [List.prod_append, show (L_list.take i.val).prod = (L_list.take j.val).prod from hEq,
      ← hp1]
    exact hw
  let w_short_idx : List (Fin 6) :=
    (List.ofFn w).take i.val ++ (List.ofFn w).drop j.val
  have hlen_idx : w_short_idx.length = L_short.length := by
    simp [w_short_idx, L_short, L_list]
  let w' : Fin L_short.length → Fin 6 := fun k ↦ w_short_idx[k.val]'(by omega)
  have hmap : List.ofFn (fun k : Fin L_short.length ↦ gen (w' k)) = L_short := by
    apply List.ext_getElem
    · simp
    · intro n hn1 hn2
      simp only [List.getElem_ofFn, w', w_short_idx, L_short, L_list]
      by_cases hni : n < i.val
      · have hni1 : n < ((List.ofFn w).take i.val).length := by simp; omega
        have hni2 : n < ((List.ofFn (fun k : Fin L₀ ↦ gen (w k))).take i.val).length := by
          simp; omega
        rw [List.getElem_append_left hni1, List.getElem_append_left hni2]
        simp
      · have hni1 : ¬ n < ((List.ofFn w).take i.val).length := by simp; omega
        have hni2 : ¬ n < ((List.ofFn (fun k : Fin L₀ ↦ gen (w k))).take i.val).length := by
          simp; omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [List.length_take, List.length_ofFn, List.getElem_drop, List.getElem_ofFn,
          Nat.min_eq_left (by omega : i.val ≤ L₀)]
  exact Nat.find_min hP hlen_short ⟨w', hmap.symm ▸ hprod_short⟩

/-- **All-Modulus Appendix A Alternating Factorization (`lm_generation`, `Apoll19.tex:5105`)**:
For **every** modulus $q \ge 1$ (odd or even) and every $g \in \bar\Gamma / \bar\Gamma(q)$,
$g$ admits a $(72 + 768^8)$-step alternating factorization in `varjuGamma1Sub q` and
`varjuGamma2Sub q`. -/
theorem inVarjuGamma12Prod_all (q : ℕ) [NeZero q] (g : varjuGammaBar q) :
    inVarjuGamma12Prod q (72 + 768 ^ 8) g := by
  classical
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let gen : ∀ m : ℕ, Fin 6 → SpecialLinearGroup (Fin 2) (ZiMod m) := fun m ↦
    ![varjuG1 m, varjuG2 m, varjuG3 m, (varjuG1 m)⁻¹, (varjuG2 m)⁻¹, (varjuG3 m)⁻¹]
  let d := Nat.gcd q (2 ^ 8 * 3)
  have hd_dvd : d ∣ q := Nat.gcd_dvd_left q (2 ^ 8 * 3)
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left _ hq
  have : NeZero d := ⟨by omega⟩
  have hd_le : d ≤ 768 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right q (2 ^ 8 * 3))
  have hg_word : ∃ L : ℕ, ∃ w : Fin L → Fin 6,
      (List.ofFn (fun i ↦ gen d (w i))).prod = sl2ZiReduce hd_dvd g.val := by
    have hgen_word : ∀ x : SpecialLinearGroup (Fin 2) (ZiMod q), x ∈ varjuGammaBar q →
        ∃ L : ℕ, ∃ w : Fin L → Fin 6,
          (List.ofFn (fun i ↦ gen d (w i))).prod = sl2ZiReduce hd_dvd x := by
      intro x hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, fun _ ↦ 0, by simp [gen, sl2ZiReduce_varjuG1_pub]⟩
        · exact ⟨1, fun _ ↦ 1, by simp [gen, sl2ZiReduce_varjuG2_pub]⟩
        · exact ⟨1, fun _ ↦ 2, by simp [gen, sl2ZiReduce_varjuG3]⟩
      | one => exact ⟨0, Fin.elim0, by simp⟩
      | mul x y _ _ ihx ihy =>
        rcases ihx with ⟨Lx, wx, hwx⟩
        rcases ihy with ⟨Ly, wy, hwy⟩
        refine ⟨Lx + Ly, Fin.append wx wy, ?_⟩
        rw [map_mul, ← hwx, ← hwy, ← List.prod_append]
        congr 1
        apply List.ext_getElem
        · simp
        · intro n hn1 hn2
          simp only [List.getElem_ofFn]
          by_cases hnx : n < Lx
          · rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_ofFn]
            congr 1
            exact Fin.append_left wx wy ⟨n, hnx⟩
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_ofFn]
            congr 1
            have hlt_y : n - Lx < Ly := by simp only [List.length_ofFn] at hn1; omega
            have hsub : (⟨n, by simp only [List.length_ofFn] at hn1; exact hn1⟩ : Fin (Lx + Ly)) =
                Fin.natAdd Lx ⟨n - Lx, hlt_y⟩ := by ext; simp; omega
            rw [hsub]
            exact Fin.append_right wx wy ⟨n - Lx, hlt_y⟩
      | inv x _ ihx =>
        rcases ihx with ⟨Lx, wx, hwx⟩
        let invIdx : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
        have hinv_gen : ∀ j : Fin 6, gen d (invIdx j) = (gen d j)⁻¹ := by
          intro j; fin_cases j <;> simp [gen, invIdx]
        refine ⟨Lx, fun i ↦ invIdx (wx ⟨Lx - 1 - i.val, by omega⟩), ?_⟩
        rw [map_inv, ← hwx]
        have hrev : ∀ (l : List (Fin 6)),
            (l.map (fun j ↦ gen d j)).prod⁻¹ =
              (l.reverse.map (fun j ↦ gen d (invIdx j))).prod := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
              List.map_append, List.prod_append, hinv_gen, ih, List.map_nil, List.prod_nil,
              mul_one]
        have h1 : List.ofFn (fun i : Fin Lx ↦ gen d (wx i)) = (List.ofFn wx).map (gen d) := by
          rw [List.map_ofFn]; rfl
        have h2 : List.ofFn (fun i : Fin Lx ↦ gen d (invIdx (wx ⟨Lx - 1 - i.val, by omega⟩))) =
            (List.ofFn wx).reverse.map (fun j ↦ gen d (invIdx j)) := by
          apply List.ext_getElem
          · simp
          · intro n hn1 hn2
            simp [List.getElem_reverse]
        rw [h1, h2, ← hrev]
    exact hgen_word g.val g.prop
  have hziEquiv : ZiMod d ≃ ZMod d × ZMod d :=
    { toFun := fun z ↦ (z.re, z.im)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _instZi : Fintype (ZiMod d) := Fintype.ofEquiv (ZMod d × ZMod d) hziEquiv.symm
  have hinj : Function.Injective (fun M : SpecialLinearGroup (Fin 2) (ZiMod d) ↦
      (M.val 0 0, M.val 0 1, M.val 1 0, M.val 1 1)) := by
    intro M₁ M₂ h
    refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
    fin_cases r <;> fin_cases c
    · exact congr_arg Prod.fst h
    · exact congr_arg (fun t ↦ t.2.1) h
    · exact congr_arg (fun t ↦ t.2.2.1) h
    · exact congr_arg (fun t ↦ t.2.2.2) h
  let _instSL : Fintype (SpecialLinearGroup (Fin 2) (ZiMod d)) := Fintype.ofInjective _ hinj
  obtain ⟨L, hL_card, w, hw⟩ := word_exists_short_of_fintype (gen d) hg_word
  have hcard_d : Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod d)) ≤ 768 ^ 8 := by
    have h1 := Fintype.card_le_of_injective _ hinj
    have hzi : Fintype.card (ZiMod d) = d ^ 2 := by
      rw [Fintype.card_congr hziEquiv, Fintype.card_prod, ZMod.card, sq]
    simp only [Fintype.card_prod, hzi] at h1
    calc Fintype.card (SpecialLinearGroup (Fin 2) (ZiMod d))
        ≤ d ^ 2 * (d ^ 2 * (d ^ 2 * d ^ 2)) := h1
      _ = d ^ 8 := by ring
      _ ≤ 768 ^ 8 := Nat.pow_le_pow_left hd_le 8
  have hL_le : L ≤ 768 ^ 8 := hL_card.trans hcard_d
  let liftW : SpecialLinearGroup (Fin 2) (ZiMod q) := (List.ofFn (fun i ↦ gen q (w i))).prod
  have hliftW_red : sl2ZiReduce hd_dvd liftW = sl2ZiReduce hd_dvd g.val := by
    rw [← hw]
    have hmap : ∀ l : List (Fin 6),
        sl2ZiReduce hd_dvd (l.map (gen q)).prod = (l.map (gen d)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, ih]
        congr 1
        fin_cases a <;> simp [gen, sl2ZiReduce_varjuG1_pub, sl2ZiReduce_varjuG2_pub,
          sl2ZiReduce_varjuG3]
    have hq_eq : List.ofFn (fun i : Fin L ↦ gen q (w i)) = (List.ofFn w).map (gen q) := by
      rw [List.map_ofFn]; rfl
    have hd_eq : List.ofFn (fun i : Fin L ↦ gen d (w i)) = (List.ofFn w).map (gen d) := by
      rw [List.map_ofFn]; rfl
    dsimp only [liftW]
    rw [hq_eq, hd_eq]
    exact hmap (List.ofFn w)
  have hgen_in_A1 : ∀ i : Fin 6, inVarjuG12Ak q 1 (gen q i) := by
    intro i
    fin_cases i
    · exact ⟨varjuG1 q, 0, 1, Subgroup.subset_closure (Or.inl rfl), rfl, by simp [gen]⟩
    · exact ⟨varjuG2 q, 0, 1, Subgroup.subset_closure (Or.inr rfl), rfl, by simp [gen]⟩
    · exact ⟨1, 1, 1, (varjuGamma1Mat q).one_mem, rfl, by simp [gen]⟩
    · exact ⟨(varjuG1 q)⁻¹, 0, 1,
        (varjuGamma1Mat q).inv_mem (Subgroup.subset_closure (Or.inl rfl)), rfl, by simp [gen]⟩
    · exact ⟨(varjuG2 q)⁻¹, 0, 1,
        (varjuGamma1Mat q).inv_mem (Subgroup.subset_closure (Or.inr rfl)), rfl, by simp [gen]⟩
    · exact ⟨1, -1, 1, (varjuGamma1Mat q).one_mem, rfl, by simp [gen]⟩
  have hliftW_ak : inVarjuG12Ak q (768 ^ 8) liftW := by
    have hlist : ∀ l : List (Fin 6), inVarjuG12Ak q l.length (l.map (gen q)).prod := by
      intro l
      induction l with
      | nil => exact rfl
      | cons a t ih =>
        simp only [List.length_cons, List.map_cons, List.prod_cons]
        rw [Nat.add_comm]
        exact inVarjuG12Ak_mul (hgen_in_A1 a) ih
    have hq_eq : List.ofFn (fun i : Fin L ↦ gen q (w i)) = (List.ofFn w).map (gen q) := by
      rw [List.map_ofFn]; rfl
    have hL_ak : inVarjuG12Ak q L liftW := by
      have := hlist (List.ofFn w)
      simpa [liftW, hq_eq] using this
    exact inVarjuG12Ak_mono hL_le hL_ak
  let h := liftW⁻¹ * g.val
  have hh_ker : sl2ZiReduce hd_dvd h = 1 := by
    simp only [h, map_mul, map_inv, hliftW_red, inv_mul_cancel]
  have hh_ak : inVarjuG12Ak q 72 h := lemma_A_4_full_ker_g12 q hq h hh_ker
  have hg_ak : inVarjuG12Ak q (72 + 768 ^ 8) g.val := by
    have hmul : liftW * h = g.val := by simp [h]
    rw [← hmul, Nat.add_comm]
    exact inVarjuG12Ak_mul hliftW_ak hh_ak
  exact inVarjuG12Ak_to_inVarjuGamma12Prod (72 + 768 ^ 8) g hg_ak

/-- **All-Modulus Theorem A.3 (`th_sg`, `Apoll19.tex:5027`) — $L^2$ Spectral Gap**
(conditional on subgroup gaps `hgap₁`, `hgap₂`):
for **every** modulus $q \ge 1$ (odd or even), uniform $L^2$ spectral gaps $c_1, c_2 > 0$ on
`varjuGamma1Sub q` and `varjuGamma2Sub q` transfer via our unconditionally proved
`inVarjuGamma12Prod_all` and v2 Lemma A.4 to the uniform $L^2$ spectral gap
$\min(c_1, c_2) / (12 \cdot (2 (72 + 768^8))^2)$ on `varjuGammaBar q`. -/
theorem th_sg_l2_gap_all (q : ℕ) [NeZero q] [Fintype (varjuGammaBar q)]
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgap₁ : ∀ [Fintype (varjuGamma1Sub q)] [DecidablePred (· ∈ varjuGamma1Sub q)],
      ∀ φ : varjuGamma1Sub q → ℝ, (∑ x : varjuGamma1Sub q, φ x = 0) →
      ((varjuCayleySet q).filter (· ∈ varjuGamma1Sub q)).Nonempty →
      c₁ * ∑ x : varjuGamma1Sub q, φ x ^ 2 ≤
        ∑ x : varjuGamma1Sub q, φ x ^ 2 -
          (∑ s : (varjuCayleySet q).filter (· ∈ varjuGamma1Sub q),
            ∑ x : varjuGamma1Sub q,
              φ ⟨s.val * x.val, (varjuGamma1Sub q).mul_mem
                (Finset.mem_filter.mp s.property).right x.property⟩ * φ x) /
            (((varjuCayleySet q).filter (· ∈ varjuGamma1Sub q)).card : ℝ))
    (hgap₂ : ∀ [Fintype (varjuGamma2Sub q)] [DecidablePred (· ∈ varjuGamma2Sub q)],
      ∀ φ : varjuGamma2Sub q → ℝ, (∑ x : varjuGamma2Sub q, φ x = 0) →
      ((varjuCayleySet q).filter (· ∈ varjuGamma2Sub q)).Nonempty →
      c₂ * ∑ x : varjuGamma2Sub q, φ x ^ 2 ≤
        ∑ x : varjuGamma2Sub q, φ x ^ 2 -
          (∑ s : (varjuCayleySet q).filter (· ∈ varjuGamma2Sub q),
            ∑ x : varjuGamma2Sub q,
              φ ⟨s.val * x.val, (varjuGamma2Sub q).mul_mem
                (Finset.mem_filter.mp s.property).right x.property⟩ * φ x) /
            (((varjuCayleySet q).filter (· ∈ varjuGamma2Sub q)).card : ℝ))
    (f : varjuGammaBar q → ℝ) (hf0 : ∑ g : varjuGammaBar q, f g = 0) :
    (min c₁ c₂ / (12 * (2 * ((72 + 768 ^ 8 : ℕ) : ℝ)) ^ 2)) *
        ∑ g : varjuGammaBar q, f g ^ 2 ≤
      ∑ g : varjuGammaBar q, f g ^ 2 -
        (∑ s ∈ varjuCayleySet q, ∑ g : varjuGammaBar q, f (s * g) * f g) /
          ((varjuCayleySet q).card : ℝ) :=
  th_sg_l2_gap q (72 + 768 ^ 8) (by omega) (inVarjuGamma12Prod_all q) c₁ c₂ hc₁ hc₂
    hgap₁ hgap₂ f hf0

/-- **All-Modulus Theorem A.3 (`th_sg`, `Apoll19.tex:5027`) — Eigenvalue Gap**
(conditional on subgroup gaps `hgap₁`, `hgap₂`):
for **every** modulus $q \ge 1$ (odd or even), uniform spectral gaps $c_1, c_2 > 0$ on
`varjuGamma1Sub q` and `varjuGamma2Sub q` transfer via our unconditionally proved
`inVarjuGamma12Prod_all` and v2 Lemma A.4 to the uniform eigenvalue spectral gap
$1 - \lambda \ge \min(c_1, c_2) / (12 \cdot (2 (72 + 768^8))^2)$ on `varjuGammaBar q`. -/
theorem th_sg_varju_bound_all (q : ℕ) [NeZero q] [Fintype (varjuGammaBar q)]
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgap₁ : ∀ [Fintype (varjuGamma1Sub q)] [DecidablePred (· ∈ varjuGamma1Sub q)],
      ∀ φ : varjuGamma1Sub q → ℝ, (∑ x : varjuGamma1Sub q, φ x = 0) →
      ((varjuCayleySet q).filter (· ∈ varjuGamma1Sub q)).Nonempty →
      c₁ * ∑ x : varjuGamma1Sub q, φ x ^ 2 ≤
        ∑ x : varjuGamma1Sub q, φ x ^ 2 -
          (∑ s : (varjuCayleySet q).filter (· ∈ varjuGamma1Sub q),
            ∑ x : varjuGamma1Sub q,
              φ ⟨s.val * x.val, (varjuGamma1Sub q).mul_mem
                (Finset.mem_filter.mp s.property).right x.property⟩ * φ x) /
            (((varjuCayleySet q).filter (· ∈ varjuGamma1Sub q)).card : ℝ))
    (hgap₂ : ∀ [Fintype (varjuGamma2Sub q)] [DecidablePred (· ∈ varjuGamma2Sub q)],
      ∀ φ : varjuGamma2Sub q → ℝ, (∑ x : varjuGamma2Sub q, φ x = 0) →
      ((varjuCayleySet q).filter (· ∈ varjuGamma2Sub q)).Nonempty →
      c₂ * ∑ x : varjuGamma2Sub q, φ x ^ 2 ≤
        ∑ x : varjuGamma2Sub q, φ x ^ 2 -
          (∑ s : (varjuCayleySet q).filter (· ∈ varjuGamma2Sub q),
            ∑ x : varjuGamma2Sub q,
              φ ⟨s.val * x.val, (varjuGamma2Sub q).mul_mem
                (Finset.mem_filter.mp s.property).right x.property⟩ * φ x) /
            (((varjuCayleySet q).filter (· ∈ varjuGamma2Sub q)).card : ℝ))
    (lam : ℝ) (f : varjuGammaBar q → ℝ)
    (hf_ne : ∃ g : varjuGammaBar q, f g ≠ 0)
    (hf0 : ∑ g : varjuGammaBar q, f g = 0)
    (heig : ∀ g : varjuGammaBar q, cayleyAvg (varjuCayleySet q) f g = lam * f g) :
    min c₁ c₂ / (12 * (2 * ((72 + 768 ^ 8 : ℕ) : ℝ)) ^ 2) ≤ 1 - lam :=
  th_sg_varju_bound q (inVarjuGamma12Prod_all q) c₁ c₂ hc₁ hc₂ hgap₁ hgap₂ lam f hf_ne hf0 heig

end Papers.arxiv_1205_4416
