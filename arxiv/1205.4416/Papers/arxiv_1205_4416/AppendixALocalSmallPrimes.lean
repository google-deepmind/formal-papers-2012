/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.AppendixALocal
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Varjú Local Generation for Small Primes (Appendix A, Lemma A.4 for $p = 2$)

- **`varju_p2_basis_id`**: the 6 explicit conjugation identities (`Apoll19.tex:5368-5403`)
  spanning $\mathfrak{sl}_2(\mathbb{Z}[i]/(2))$ via $x_1 + \gamma_3 x_2 \gamma_3^{-1} +
  \gamma_3^2 x_3 \gamma_3^{-2}$.
- **`lemma_A_4_p2_ker`**: Hensel-lifting induction showing that for $m \ge 8$, the principal
  congruence kernel $\ker(\mathrm{SL}_2(\mathbb{Z}[i]/(2^m)) \to
  \mathrm{SL}_2(\mathbb{Z}[i]/(2^8)))$ is contained in $A_3(2^m)$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-- The 6 explicit conjugation identities (`Apoll19.tex:5368-5403`) over any commutative ring
$R$ with $i^2 = -1$ (modulo $2^m$, the higher-power terms vanish when scaled by
$2^{m-2}, 2^{m-3}, 2^{m-4}$). -/
lemma varju_p2_basis_id {R : Type*} [CommRing R] (i : R) (hi : i ^ 2 = -1) :
    let g3 : Matrix (Fin 2) (Fin 2) R := !![1 + 2 * i, 4; 1, 1 - 2 * i]
    let g3inv : Matrix (Fin 2) (Fin 2) R := !![1 - 2 * i, -4; -1, 1 + 2 * i]
    (!![1, 3; 1, -1] + g3 * !![0, 1; 0, 0] * g3inv =
      !![-2 * i, 4 * i; 0, 2 * i]) ∧
    (!![-4, 0; 3, 4] + g3 * !![0, 0; 1, 0] * g3inv =
      !![-8 * i, -16; -4 * i, 8 * i]) ∧
    (!![2, 15; 4, -2] + (g3 * g3) * !![0, 1; 0, 0] * (g3inv * g3inv) =
      !![-8 * i, 8 * i; 0, 8 * i]) := by
  have hi2 : i ^ 2 = -1 := hi
  have hi3 : i ^ 3 = -i := by linear_combination i * hi
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c
    all_goals
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
        one_mul, mul_one]
      ring_nf
      repeat (first | rw [hi4] | rw [hi3] | rw [hi2] | ring)

/-- Canonical ring homomorphism $\mathbb{Z}[i]/(2^n) \to \mathbb{Z}[i]/(2^m)$ for $m \le n$. -/
@[expose] def ziCastPow {m n : ℕ} (h : m ≤ n) : ZiMod (2 ^ n) →+* ZiMod (2 ^ m) where
  toFun x := ⟨ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) x.re,
    ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) x.im⟩
  map_one' := by ext <;> simp only [ZiMod.one_re, ZiMod.one_im, map_one, map_zero]
  map_mul' x y := by ext <;> simp only [ZiMod.mul_re, ZiMod.mul_im, map_sub, map_add, map_mul]
  map_zero' := by ext <;> simp only [ZiMod.zero_re, ZiMod.zero_im, map_zero]
  map_add' x y := by ext <;> simp only [ZiMod.add_re, ZiMod.add_im, map_add]

@[simp] private lemma ziCastPow_re {m n : ℕ} (h : m ≤ n) (x : ZiMod (2 ^ n)) :
    (ziCastPow h x).re = ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) x.re := rfl

@[simp] private lemma ziCastPow_im {m n : ℕ} (h : m ≤ n) (x : ZiMod (2 ^ n)) :
    (ziCastPow h x).im = ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) x.im := rfl

/-- Canonical projection $\mathrm{SL}_2(\mathbb{Z}[i]/(2^n)) \to
$\mathrm{SL}_2(\mathbb{Z}[i]/(2^m))$ for $m \le n$. -/
@[expose] def sl2ZiProj {m n : ℕ} (h : m ≤ n) :
    SpecialLinearGroup (Fin 2) (ZiMod (2 ^ n)) →* SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m)) :=
  SpecialLinearGroup.map (ziCastPow h)

@[simp] private lemma sl2ZiProj_val {m n : ℕ} (h : m ≤ n)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ n))) :
    (sl2ZiProj h g).val = g.val.map (ziCastPow h) := rfl

lemma sl2_ext {q : ℕ} {A B : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (h00 : A.val 0 0 = B.val 0 0) (h01 : A.val 0 1 = B.val 0 1)
    (h10 : A.val 1 0 = B.val 1 0) (h11 : A.val 1 1 = B.val 1 1) : A = B := by
  ext r c
  · fin_cases r <;> fin_cases c <;> simp_all
  · fin_cases r <;> fin_cases c <;> simp_all

private lemma sl2ZiProj_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ n))) :
    sl2ZiProj hkm (sl2ZiProj hmn g) = sl2ZiProj (hkm.trans hmn) g := by
  ext r c
  · simp only [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re]
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  · simp only [sl2ZiProj_val, Matrix.map_apply, ziCastPow_im]
    rw [← RingHom.comp_apply, ZMod.castHom_comp]

lemma varjuG3_coe (q : ℕ) :
    (varjuG3 q).val = !![(⟨1, 2⟩ : ZiMod q), ⟨4, 0⟩; ⟨1, 0⟩, ⟨1, -2⟩] := by
  ext r c
  · fin_cases r <;> fin_cases c <;>
      simp [varjuG3, ZiMod.I, show (2 : ZiMod q).im = 0 from rfl,
        show (4 : ZiMod q).re = 4 from rfl]
  · fin_cases r <;> fin_cases c <;>
      simp [varjuG3, ZiMod.I, show (2 : ZiMod q).re = 2 from rfl,
        show (4 : ZiMod q).im = 0 from rfl]

private lemma sl2ZiProj_varjuG3 {m n : ℕ} (h : m ≤ n) :
    sl2ZiProj h (varjuG3 (2 ^ n)) = varjuG3 (2 ^ m) := by
  refine sl2_ext ?_ ?_ ?_ ?_
  · rw [sl2ZiProj_val, Matrix.map_apply, varjuG3_coe, varjuG3_coe]
    ext
    · change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) 1 = 1; exact map_one _
    · change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) 2 = 2; exact map_ofNat _ 2
  · rw [sl2ZiProj_val, Matrix.map_apply, varjuG3_coe, varjuG3_coe]
    ext
    · change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) 4 = 4; exact map_ofNat _ 4
    · change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) 0 = 0; exact map_zero _
  · rw [sl2ZiProj_val, Matrix.map_apply, varjuG3_coe, varjuG3_coe]
    ext
    · change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) 1 = 1; exact map_one _
    · change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) 0 = 0; exact map_zero _
  · rw [sl2ZiProj_val, Matrix.map_apply, varjuG3_coe, varjuG3_coe]
    ext
    · change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) 1 = 1; exact map_one _
    · change ZMod.castHom (pow_dvd_pow 2 h) (ZMod (2 ^ m)) (-2) = -2
      rw [map_neg, map_ofNat]

private lemma zmod_castHom_pow_succ_eq_zero_iff (m : ℕ) (x : ZMod (2 ^ (m + 1))) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ m)) (ZMod (2 ^ m)) x = 0 ↔
      ∃ b : ℤ, x = (2 ^ m : ℕ) * (b : ZMod (2 ^ (m + 1))) := by
  have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  constructor
  · intro hx
    have hval : (x.val : ZMod (2 ^ m)) = 0 := by
      simpa [ZMod.castHom_apply, ZMod.cast_natCast] using hx
    rw [ZMod.natCast_eq_zero_iff] at hval
    rcases hval with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hcast : (x.val : ZMod (2 ^ (m + 1))) = x := ZMod.natCast_zmod_val x
    rw [← hcast, hk]
    push_cast
    ring
  · rintro ⟨b, rfl⟩
    simp only [map_mul, map_natCast, map_intCast]
    have h0 : ((2 ^ m : ℕ) : ZMod (2 ^ m)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
    rw [h0, zero_mul]

private lemma lift_gamma1Mod16 {m : ℕ} (hm : 8 ≤ m)
    (h : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m)))
    (hg : isGamma1 h) (h16 : sl2ZiProj (by omega : 4 ≤ m) h = 1) :
    ∃ h' : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ (m + 1))),
      isGamma1 h' ∧ sl2ZiProj (by omega : 4 ≤ m + 1) h' = 1 ∧
        sl2ZiProj (Nat.le_add_right m 1) h' = h := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  have : NeZero (2 ^ (m + 1)) := ⟨by positivity⟩
  let a00 : ℤ := (h.val 0 0).re.val
  let a01 : ℤ := (h.val 0 1).re.val
  let a10 : ℤ := (h.val 1 0).re.val
  let a11 : ℤ := (h.val 1 1).re.val
  have ha00_mod16 : (a00 : ZMod (2 ^ 4)) = 1 := by
    have h00 := congr_arg
      (fun M : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (M.val 0 0).re) h16
    rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re] at h00
    simpa [ZMod.castHom_apply, a00] using h00
  have ha01_mod16 : (a01 : ZMod (2 ^ 4)) = 0 := by
    have h01 := congr_arg
      (fun M : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (M.val 0 1).re) h16
    rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re] at h01
    simpa [ZMod.castHom_apply, a01] using h01
  have ha10_mod16 : (a10 : ZMod (2 ^ 4)) = 0 := by
    have h10 := congr_arg
      (fun M : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (M.val 1 0).re) h16
    rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re] at h10
    simpa [ZMod.castHom_apply, a10] using h10
  have ha11_mod16 : (a11 : ZMod (2 ^ 4)) = 1 := by
    have h11 := congr_arg
      (fun M : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (M.val 1 1).re) h16
    rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re] at h11
    simpa [ZMod.castHom_apply, a11] using h11
  have hdet_mod : ((a00 * a11 - a01 * a10 : ℤ) : ZMod (2 ^ m)) = 1 := by
    have hd := congr_arg ZiMod.re h.property
    simp only [Matrix.det_fin_two, ZiMod.sub_re, ZiMod.mul_re, ZiMod.one_re] at hd
    rw [hg.1, hg.2.1, hg.2.2.1, hg.2.2.2] at hd
    simpa [a00, a01, a10, a11] using hd
  have hdet_dvd : ((2 ^ m : ℕ) : ℤ) ∣ a00 * a11 - a01 * a10 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    push_cast at hdet_mod
    rw [hdet_mod, sub_self]
  rcases hdet_dvd with ⟨d, hd⟩
  -- Adjust a00 by -2^m * d; since a11 ≡ 1 (mod 16), det(h') ≡ 1 (mod 2^(m+1)).
  let b00 : ℤ := a00 - (2 ^ m : ℤ) * d
  have h16_dvd_a11 : ((2 ^ 4 : ℕ) : ℤ) ∣ a11 - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha11_mod16, sub_self]
  rcases h16_dvd_a11 with ⟨k11, hk11⟩
  have hdet_b : ((b00 : ZMod (2 ^ (m + 1))) * a11 - a01 * a10) = 1 := by
    have hEq : b00 * a11 - a01 * a10 - 1 = -(2 ^ (m + 1) : ℤ) * (8 * d * k11) := by
      have hk11' : a11 = 1 + 16 * k11 := by
        norm_num at hk11
        linarith
      have hd' : a00 * a11 - a01 * a10 - 1 = (2 ^ m : ℤ) * d := by simpa using hd
      calc
        b00 * a11 - a01 * a10 - 1
          = (a00 * a11 - a01 * a10 - 1) - (2 ^ m : ℤ) * d * a11 := by
            simp only [b00]; ring
        _ = (2 ^ m : ℤ) * d - (2 ^ m : ℤ) * d * (1 + 16 * k11) := by
            rw [hd', hk11']
        _ = -(2 ^ (m + 1) : ℤ) * (8 * d * k11) := by
            rw [pow_succ]; ring
    have hz : ((b00 * a11 - a01 * a10 - 1 : ℤ) : ZMod (2 ^ (m + 1))) = 0 := by
      rw [hEq]
      push_cast
      have h2m1 : ((2 ^ (m + 1) : ℕ) : ZMod (2 ^ (m + 1))) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
      simp only [Nat.cast_pow, Nat.cast_ofNat] at h2m1
      rw [h2m1, neg_zero, zero_mul]
    push_cast at hz
    exact sub_eq_zero.mp hz
  let M : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) :=
    !![ZiMod.ofZMod b00, ZiMod.ofZMod a01; ZiMod.ofZMod a10, ZiMod.ofZMod a11]
  have hM_det : M.det = 1 := by
    simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← ZiMod.ofZMod_mul, ← ZiMod.ofZMod_mul]
    ext
    · simp only [ZiMod.sub_re, ZiMod.ofZMod_re, ZiMod.one_re, hdet_b]
    · simp only [ZiMod.sub_im, ZiMod.ofZMod_im, sub_self, ZiMod.one_im]
  let h' : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ (m + 1))) := ⟨M, hM_det⟩
  have h4m : (2 ^ 4 : ℤ) ∣ (2 ^ m : ℤ) := by
    exact_mod_cast pow_dvd_pow 2 (by omega : 4 ≤ m)
  have hb00_mod16 : (b00 : ZMod (2 ^ 4)) = 1 := by
    have h2m_mod16 : ((2 ^ m : ℤ) : ZMod (2 ^ 4)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h4m
    simp only [b00, Int.cast_sub, Int.cast_mul, h2m_mod16, zero_mul, sub_zero]
    exact ha00_mod16
  refine ⟨h', ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl⟩
  · refine sl2_ext ?_ ?_ ?_ ?_
    · ext
      · change ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
          (b00 : ZMod (2 ^ (m + 1))) = 1
        rw [map_intCast]; exact hb00_mod16
      · exact map_zero _
    · ext
      · change ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
          (a01 : ZMod (2 ^ (m + 1))) = 0
        rw [map_intCast]; exact ha01_mod16
      · exact map_zero _
    · ext
      · change ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
          (a10 : ZMod (2 ^ (m + 1))) = 0
        rw [map_intCast]; exact ha10_mod16
      · exact map_zero _
    · ext
      · change ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
          (a11 : ZMod (2 ^ (m + 1))) = 1
        rw [map_intCast]; exact ha11_mod16
      · exact map_zero _
  · refine sl2_ext ?_ ?_ ?_ ?_
    · ext
      · rw [hg.1]
        change ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right m 1)) (ZMod (2 ^ m))
          (b00 : ZMod (2 ^ (m + 1))) = (h.val 0 0).re
        have h2m_modm : ((2 ^ m : ℤ) : ZMod (2 ^ m)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact dvd_refl _
        rw [map_intCast]
        simp only [b00, Int.cast_sub, Int.cast_mul, h2m_modm, zero_mul, sub_zero, a00,
          Int.cast_natCast, ZMod.natCast_zmod_val]
      · rw [hg.1]; exact map_zero _
    · ext
      · rw [hg.2.1]
        change ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right m 1)) (ZMod (2 ^ m))
          (a01 : ZMod (2 ^ (m + 1))) = (h.val 0 1).re
        rw [map_intCast]; simp [a01]
      · rw [hg.2.1]; exact map_zero _
    · ext
      · rw [hg.2.2.1]
        change ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right m 1)) (ZMod (2 ^ m))
          (a10 : ZMod (2 ^ (m + 1))) = (h.val 1 0).re
        rw [map_intCast]; simp [a10]
      · rw [hg.2.2.1]; exact map_zero _
    · ext
      · rw [hg.2.2.2]
        change ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right m 1)) (ZMod (2 ^ m))
          (a11 : ZMod (2 ^ (m + 1))) = (h.val 1 1).re
        rw [map_intCast]; simp [a11]
      · rw [hg.2.2.2]; exact map_zero _

private lemma add_scaled_gamma1Mod16 {m : ℕ} (hm : 8 ≤ m)
    (h : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ (m + 1))))
    (hg : isGamma1 h) (h16 : sl2ZiProj (by omega : 4 ≤ m + 1) h = 1)
    (X : Matrix (Fin 2) (Fin 2) ℤ) (htr : X 0 0 + X 1 1 = 0) :
    let s : ZiMod (2 ^ (m + 1)) := ((2 ^ (m - 3) : ℕ) : ZiMod (2 ^ (m + 1)))
    let M : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) :=
      h.val + s • X.map Int.cast
    ∃ h' : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ (m + 1))),
      h'.val = M ∧ isGamma1 h' ∧ sl2ZiProj (by omega : 4 ≤ m + 1) h' = 1 := by
  intro s M
  have h2m1 : ((2 ^ (m + 1) : ℕ) : ZiMod (2 ^ (m + 1))) = 0 := by
    ext
    · simp only [ZiMod.natCast_re, ZiMod.zero_re, ZMod.natCast_eq_zero_iff]
      exact dvd_refl _
    · rfl
  have h16s : (16 : ZiMod (2 ^ (m + 1))) * s = 0 := by
    have hpow : (16 : ℕ) * 2 ^ (m - 3) = 2 ^ (m + 1) := by
      have h4 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h4, ← pow_add]
      congr 1
      omega
    calc
      (16 : ZiMod (2 ^ (m + 1))) * s
        = (((16 * 2 ^ (m - 3) : ℕ) : ZiMod (2 ^ (m + 1)))) := by
          simp only [s, Nat.cast_mul, Nat.cast_ofNat]
      _ = 0 := by rw [hpow, h2m1]
  have hss : s * s = 0 := by
    have hpow : 2 ^ (m - 3) * 2 ^ (m - 3) = 2 ^ (m + 1) * 2 ^ (m - 7) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc
      s * s = (((2 ^ (m - 3) * 2 ^ (m - 3) : ℕ) : ZiMod (2 ^ (m + 1)))) := by
        simp only [s, Nat.cast_mul]
      _ = (((2 ^ (m + 1) : ℕ) : ZiMod (2 ^ (m + 1)))) *
          (((2 ^ (m - 7) : ℕ) : ZiMod (2 ^ (m + 1)))) := by
        rw [hpow, Nat.cast_mul]
      _ = 0 := by rw [h2m1, zero_mul]
  have hentry16 : ∀ (r c : Fin 2) (tgt : ZMod (2 ^ 4)),
      ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4)) (h.val r c).re = tgt →
      ∃ k : ℤ, (h.val r c).re = (tgt.val : ZMod (2 ^ (m + 1))) + 16 * (k : ZMod (2 ^ (m + 1))) := by
    intro r c tgt htgt
    have hsub : ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
        ((h.val r c).re - (tgt.val : ZMod (2 ^ (m + 1)))) = 0 := by
      rw [map_sub, htgt, map_natCast, ZMod.natCast_zmod_val, sub_self]
    have hval : (((h.val r c).re - (tgt.val : ZMod (2 ^ (m + 1)))).val : ZMod (2 ^ 4)) = 0 := by
      simpa [ZMod.castHom_apply, ZMod.cast_natCast] using hsub
    rw [ZMod.natCast_eq_zero_iff] at hval
    rcases hval with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hcast : (((h.val r c).re - (tgt.val : ZMod (2 ^ (m + 1)))).val : ZMod (2 ^ (m + 1))) =
        (h.val r c).re - (tgt.val : ZMod (2 ^ (m + 1))) := ZMod.natCast_zmod_val _
    rw [hk] at hcast
    push_cast at hcast ⊢
    linear_combination -hcast
  have h00_16 : ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
      (h.val 0 0).re = 1 := by
    have h00 := congr_arg (fun A : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (A.val 0 0).re) h16
    rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re] at h00
    simpa using h00
  have h01_16 : ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
      (h.val 0 1).re = 0 := by
    have h01 := congr_arg (fun A : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (A.val 0 1).re) h16
    rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re] at h01
    simpa using h01
  have h10_16 : ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
      (h.val 1 0).re = 0 := by
    have h10 := congr_arg (fun A : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (A.val 1 0).re) h16
    rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re] at h10
    simpa using h10
  have h11_16 : ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
      (h.val 1 1).re = 1 := by
    have h11 := congr_arg (fun A : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ (A.val 1 1).re) h16
    rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re] at h11
    simpa using h11
  rcases hentry16 0 0 1 h00_16 with ⟨k00, hk00⟩
  rcases hentry16 0 1 0 h01_16 with ⟨k01, hk01⟩
  rcases hentry16 1 0 0 h10_16 with ⟨k10, hk10⟩
  rcases hentry16 1 1 1 h11_16 with ⟨k11, hk11⟩
  have hval1 : ((1 : ZMod (2 ^ 4)).val : ZMod (2 ^ (m + 1))) = 1 := by
    rw [show (1 : ZMod (2 ^ 4)).val = 1 from by decide]
    simp
  have hval0 : ((0 : ZMod (2 ^ 4)).val : ZMod (2 ^ (m + 1))) = 0 := by
    rw [show (0 : ZMod (2 ^ 4)).val = 0 from by decide]
    simp
  have h16re : (16 : ZiMod (2 ^ (m + 1))).re = 16 := rfl
  have h16im : (16 : ZiMod (2 ^ (m + 1))).im = 0 := rfl
  have h00z : h.val 0 0 = 1 + 16 * (k00 : ZiMod (2 ^ (m + 1))) := by
    rw [hg.1, hk00, hval1]; ext <;> simp [h16re, h16im]
  have h01z : h.val 0 1 = 16 * (k01 : ZiMod (2 ^ (m + 1))) := by
    rw [hg.2.1, hk01, hval0]; ext <;> simp [h16re, h16im]
  have h10z : h.val 1 0 = 16 * (k10 : ZiMod (2 ^ (m + 1))) := by
    rw [hg.2.2.1, hk10, hval0]; ext <;> simp [h16re, h16im]
  have h11z : h.val 1 1 = 1 + 16 * (k11 : ZiMod (2 ^ (m + 1))) := by
    rw [hg.2.2.2, hk11, hval1]; ext <;> simp [h16re, h16im]
  have hM_det : M.det = 1 := by
    have hdet1 : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by
      have hd := h.property
      rw [Matrix.det_fin_two] at hd
      exact hd
    have htr_z : ((X 0 0 : ℤ) : ZiMod (2 ^ (m + 1))) + (X 1 1 : ZiMod (2 ^ (m + 1))) = 0 := by
      rw [← Int.cast_add, htr, Int.cast_zero]
    simp only [M, Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    calc
      (h.val 0 0 + s * (X 0 0 : ZiMod (2 ^ (m + 1)))) *
          (h.val 1 1 + s * (X 1 1 : ZiMod (2 ^ (m + 1)))) -
          (h.val 0 1 + s * (X 0 1 : ZiMod (2 ^ (m + 1)))) *
          (h.val 1 0 + s * (X 1 0 : ZiMod (2 ^ (m + 1))))
        = (h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0) +
            s * (h.val 0 0 * X 1 1 + h.val 1 1 * X 0 0 - h.val 0 1 * X 1 0 - h.val 1 0 * X 0 1) +
            (s * s) * (X 0 0 * X 1 1 - X 0 1 * X 1 0) := by ring
      _ = 1 + s * ((1 + 16 * (k00 : ZiMod (2 ^ (m + 1)))) * X 1 1 +
            (1 + 16 * (k11 : ZiMod (2 ^ (m + 1)))) * X 0 0 -
            (16 * (k01 : ZiMod (2 ^ (m + 1)))) * X 1 0 -
            (16 * (k10 : ZiMod (2 ^ (m + 1)))) * X 0 1) + 0 := by
          rw [hdet1, h00z, h01z, h10z, h11z, hss, zero_mul]
      _ = 1 + s * ((X 0 0 : ZiMod (2 ^ (m + 1))) + X 1 1) +
            (16 * s) * (k00 * X 1 1 + k11 * X 0 0 - k01 * X 1 0 - k10 * X 0 1) := by ring
      _ = 1 := by rw [htr_z, mul_zero, add_zero, h16s, zero_mul, add_zero]
  let h' : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ (m + 1))) := ⟨M, hM_det⟩
  have hm_im : ∀ r c : Fin 2, (M r c).im = 0 := by
    intro r c
    have hre : (h.val r c).im = 0 := by
      match r, c with
      | 0, 0 => rw [hg.1]; rfl
      | 0, 1 => rw [hg.2.1]; rfl
      | 1, 0 => rw [hg.2.2.1]; rfl
      | 1, 1 => rw [hg.2.2.2]; rfl
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      ZiMod.add_im, ZiMod.mul_im, ZiMod.intCast_re, ZiMod.intCast_im, mul_zero, zero_mul,
      zero_add, s, ZiMod.natCast_im, hre]
  refine ⟨h', rfl, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> · ext <;> simp [h', hm_im]
  · have hs_mod16 : ZMod.castHom (pow_dvd_pow 2 (by omega : 4 ≤ m + 1)) (ZMod (2 ^ 4))
        (s.re) = 0 := by
      have h4m : (2 ^ 4 : ℕ) ∣ 2 ^ (m - 3) := pow_dvd_pow 2 (by omega)
      simp only [s, ZiMod.natCast_re, map_natCast, ZMod.natCast_eq_zero_iff, h4m]
    have hs_im : s.im = 0 := rfl
    refine sl2_ext ?_ ?_ ?_ ?_
    · ext
      · rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re]
        simp only [h', M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          ZiMod.add_re, ZiMod.mul_re, ZiMod.intCast_re, ZiMod.intCast_im, hs_im, mul_zero,
          sub_zero, map_add, map_mul, hs_mod16, zero_mul, add_zero, h00_16,
          SpecialLinearGroup.coe_one, Matrix.one_apply_eq, ZiMod.one_re]
      · rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_im]
        simp only [h', hm_im, map_zero, SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
          ZiMod.one_im]
    · ext
      · rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re]
        simp only [h', M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          ZiMod.add_re, ZiMod.mul_re, ZiMod.intCast_re, ZiMod.intCast_im, hs_im, mul_zero,
          sub_zero, map_add, map_mul, hs_mod16, zero_mul, add_zero, h01_16,
          SpecialLinearGroup.coe_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
          ZiMod.zero_re]
      · rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_im]
        simp only [h', hm_im, map_zero, SpecialLinearGroup.coe_one,
          Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), ZiMod.zero_im]
    · ext
      · rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re]
        simp only [h', M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          ZiMod.add_re, ZiMod.mul_re, ZiMod.intCast_re, ZiMod.intCast_im, hs_im, mul_zero,
          sub_zero, map_add, map_mul, hs_mod16, zero_mul, add_zero, h10_16,
          SpecialLinearGroup.coe_one, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
          ZiMod.zero_re]
      · rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_im]
        simp only [h', hm_im, map_zero, SpecialLinearGroup.coe_one,
          Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), ZiMod.zero_im]
    · ext
      · rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re]
        simp only [h', M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          ZiMod.add_re, ZiMod.mul_re, ZiMod.intCast_re, ZiMod.intCast_im, hs_im, mul_zero,
          sub_zero, map_add, map_mul, hs_mod16, zero_mul, add_zero, h11_16,
          SpecialLinearGroup.coe_one, Matrix.one_apply_eq, ZiMod.one_re]
      · rw [sl2ZiProj_val, Matrix.map_apply, ziCastPow_im]
        simp only [h', hm_im, map_zero, SpecialLinearGroup.coe_one, Matrix.one_apply_eq,
          ZiMod.one_im]

lemma mat_expand_three {R : Type*} [CommRing R]
    (s16 s : R) (h16s : s16 * s = 0) (hss : s * s = 0)
    (H1 H2 H3 R1 R2 R3 A B C Z1 Z2 Z3 : Matrix (Fin 2) (Fin 2) R)
    (h1 : H1 = 1 + s16 • R1) (h2 : H2 = 1 + s16 • R2) (h3 : H3 = 1 + s16 • R3)
    (hABC : A * B * C = 1) :
    (H1 + s • Z1) * A * (H2 + s • Z2) * B * (H3 + s • Z3) * C =
      H1 * A * H2 * B * H3 * C + s • (Z1 + A * Z2 * (B * C) + A * B * Z3 * C) := by
  have hs16 : s * s16 = 0 := by rw [mul_comm, h16s]
  have hL1 : (H1 + s • Z1) * A * (H2 + s • Z2) =
      H1 * A * H2 + s • (Z1 * A * H2 + H1 * A * Z2) := by
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hss,
      zero_smul, add_zero]
    rw [add_assoc, ← smul_add]
  have hL2 : (H1 * A * H2 + s • (Z1 * A * H2 + H1 * A * Z2)) * B * (H3 + s • Z3) * C =
      H1 * A * H2 * B * H3 * C +
        s • ((Z1 * A * H2 + H1 * A * Z2) * B * H3 * C + H1 * A * H2 * B * Z3 * C) := by
    simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hss,
      zero_smul, add_zero]
    rw [add_assoc, ← smul_add]
  rw [hL1, hL2]
  congr 1
  rw [h1, h2, h3]
  have hZ1 : Z1 * (A * (B * C)) = Z1 := by
    rw [← Matrix.mul_assoc A B C, hABC, Matrix.mul_one]
  have kill_s16 : ∀ M : Matrix (Fin 2) (Fin 2) R, s • (s16 • M) = 0 := fun M ↦ by
    rw [smul_smul, hs16, zero_smul]
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    Matrix.mul_assoc, smul_add, kill_s16, add_zero, hZ1]

private lemma sl2_congr16_decomp {m : ℕ} (hm : 4 ≤ m)
    (h : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m))) (h16 : sl2ZiProj hm h = 1) :
    ∃ R : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ m)),
      h.val = 1 + (16 : ZiMod (2 ^ m)) • R := by
  have hdvd : ∀ r c : Fin 2, ∃ x : ZiMod (2 ^ m),
      h.val r c - (1 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ m))) r c = 16 * x := by
    intro r c
    have hproj : ziCastPow hm (h.val r c) =
        ziCastPow hm ((1 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ m))) r c) := by
      have h0 := congr_arg (fun A : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4)) ↦ A.val r c) h16
      rw [sl2ZiProj_val, Matrix.map_apply] at h0
      have h1 : (1 : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 4))).val r c =
          ziCastPow hm ((1 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ m))) r c) := by
        rw [← (sl2ZiProj hm).map_one, sl2ZiProj_val, Matrix.map_apply]; rfl
      rw [← h1]
      exact h0
    have hre0 : ZMod.castHom (pow_dvd_pow 2 hm) (ZMod (2 ^ 4))
        (h.val r c - (1 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ m))) r c).re = 0 := by
      rw [ZiMod.sub_re, map_sub]
      have hr := congr_arg ZiMod.re hproj
      rw [ziCastPow_re, ziCastPow_re] at hr
      rw [hr, sub_self]
    have him0 : ZMod.castHom (pow_dvd_pow 2 hm) (ZMod (2 ^ 4))
        (h.val r c - (1 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ m))) r c).im = 0 := by
      have hi := congr_arg ZiMod.im hproj
      rw [ziCastPow_im, ziCastPow_im] at hi
      rw [ZiMod.sub_im, map_sub, hi, sub_self]
    have hdiv : ∀ z : ZMod (2 ^ m),
        ZMod.castHom (pow_dvd_pow 2 hm) (ZMod (2 ^ 4)) z = 0 →
        ∃ y : ZMod (2 ^ m), z = 16 * y := by
      intro z hz
      have hval : (z.val : ZMod (2 ^ 4)) = 0 := by
        simpa [ZMod.castHom_apply, ZMod.cast_natCast] using hz
      rw [ZMod.natCast_eq_zero_iff] at hval
      rcases hval with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hcast : (z.val : ZMod (2 ^ m)) = z := ZMod.natCast_zmod_val z
      have h16_eq : ((2 ^ 4 : ℕ) : ZMod (2 ^ m)) = 16 := by norm_num
      rw [← hcast, hk, Nat.cast_mul, h16_eq]
    rcases hdiv _ hre0 with ⟨xr, hxr⟩
    rcases hdiv _ him0 with ⟨xi, hxi⟩
    refine ⟨⟨xr, xi⟩, ?_⟩
    have h16re : (16 : ZiMod (2 ^ m)).re = 16 := rfl
    have h16im : (16 : ZiMod (2 ^ m)).im = 0 := rfl
    ext <;> simp [hxr, hxi, h16re, h16im]
  choose R hR using hdvd
  refine ⟨Matrix.of R, ?_⟩
  ext r c
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hR r c]
    exact congr_arg ZiMod.re (add_sub_cancel _ _).symm
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← hR r c]
    exact congr_arg ZiMod.im (add_sub_cancel _ _).symm

theorem lemma_A_4_p2_ker_strong (m : ℕ) (hm : 8 ≤ m) :
    ∀ g : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m)), sl2ZiProj hm g = 1 →
    ∃ h₁ h₂ h₃ : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m)),
      isGamma1 h₁ ∧ isGamma1 h₂ ∧ isGamma1 h₃ ∧
      sl2ZiProj (by omega : 4 ≤ m) h₁ = 1 ∧
      sl2ZiProj (by omega : 4 ≤ m) h₂ = 1 ∧
      sl2ZiProj (by omega : 4 ≤ m) h₃ = 1 ∧
      g = h₁ * varjuG3 (2 ^ m) * h₂ * varjuG3 (2 ^ m) * h₃ * (varjuG3 (2 ^ m)) ^ (-2 : ℤ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro g hg
    have hg1 : g = 1 := by
      have : sl2ZiProj (le_refl 8) g = g := by
        ext r c
        · simp only [sl2ZiProj_val, Matrix.map_apply, ziCastPow_re, ZMod.castHom_apply,
            ZMod.cast_id', id_eq]
        · simp only [sl2ZiProj_val, Matrix.map_apply, ziCastPow_im, ZMod.castHom_apply,
            ZMod.cast_id', id_eq]
      rw [← this]
      exact hg
    refine ⟨1, 1, 1, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
      map_one _, map_one _, map_one _, ?_⟩
    rw [hg1]
    group
  | succ m hm ih =>
    intro g hg
    let g_m := sl2ZiProj (Nat.le_add_right m 1) g
    have hg_m : sl2ZiProj hm g_m = 1 := by
      simpa only [g_m, sl2ZiProj_comp] using hg
    rcases ih g_m hg_m with ⟨h₁₀, h₂₀, h₃₀, h₁₀g, h₂₀g, h₃₀g, h₁₀_16, h₂₀_16, h₃₀_16, hgm_eq⟩
    rcases lift_gamma1Mod16 hm h₁₀ h₁₀g h₁₀_16 with ⟨h₁, h₁g, h₁_16, h₁_proj⟩
    rcases lift_gamma1Mod16 hm h₂₀ h₂₀g h₂₀_16 with ⟨h₂, h₂g, h₂_16, h₂_proj⟩
    rcases lift_gamma1Mod16 hm h₃₀ h₃₀g h₃₀_16 with ⟨h₃, h₃g, h₃_16, h₃_proj⟩
    let γ := varjuG3 (2 ^ (m + 1))
    let p : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ (m + 1))) :=
      h₁ * γ * h₂ * γ * h₃ * γ ^ (-2 : ℤ)
    have hp_proj : sl2ZiProj (Nat.le_add_right m 1) p = g_m := by
      simp only [p, γ, map_mul, map_zpow, sl2ZiProj_varjuG3, h₁_proj, h₂_proj, h₃_proj, hgm_eq]
    have hp_16 : sl2ZiProj (by omega : 4 ≤ m + 1) p = 1 := by
      simp only [p, γ, map_mul, map_zpow, sl2ZiProj_varjuG3, h₁_16, h₂_16, h₃_16]
      group
    have hg_proj_diff : ∀ r c : Fin 2, ∃ dr di : ℤ,
        (g.val r c - p.val r c).re = (2 ^ m : ℕ) * (dr : ZMod (2 ^ (m + 1))) ∧
        (g.val r c - p.val r c).im = (2 ^ m : ℕ) * (di : ZMod (2 ^ (m + 1))) := by
      intro r c
      have hgp : sl2ZiProj (Nat.le_add_right m 1) g = sl2ZiProj (Nat.le_add_right m 1) p :=
        hp_proj.symm
      have hrc := congr_arg (fun A : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m)) ↦ A.val r c) hgp
      rw [sl2ZiProj_val, sl2ZiProj_val, Matrix.map_apply, Matrix.map_apply] at hrc
      have hre0 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right m 1)) (ZMod (2 ^ m))
          (g.val r c - p.val r c).re = 0 := by
        rw [ZiMod.sub_re, map_sub]
        exact sub_eq_zero.mpr (congr_arg ZiMod.re hrc)
      have him0 : ZMod.castHom (pow_dvd_pow 2 (Nat.le_add_right m 1)) (ZMod (2 ^ m))
          (g.val r c - p.val r c).im = 0 := by
        rw [ZiMod.sub_im, map_sub]
        exact sub_eq_zero.mpr (congr_arg ZiMod.im hrc)
      rw [zmod_castHom_pow_succ_eq_zero_iff] at hre0 him0
      rcases hre0 with ⟨dr, hdr⟩
      rcases him0 with ⟨di, hdi⟩
      exact ⟨dr, di, hdr, hdi⟩
    choose dre dim hdiff using hg_proj_diff
    let s2m : ZiMod (2 ^ (m + 1)) := ((2 ^ m : ℕ) : ZiMod (2 ^ (m + 1)))
    let s : ZiMod (2 ^ (m + 1)) := ((2 ^ (m - 3) : ℕ) : ZiMod (2 ^ (m + 1)))
    have h2m1 : ((2 ^ (m + 1) : ℕ) : ZiMod (2 ^ (m + 1))) = 0 := by
      ext
      · simp only [ZiMod.natCast_re, ZiMod.zero_re, ZMod.natCast_eq_zero_iff]
        exact dvd_refl _
      · rfl
    have hs2m_16 : (16 : ZiMod (2 ^ (m + 1))) * s2m = 0 := by
      have hpow : 16 * 2 ^ m = 2 ^ (m + 1) * 8 := by rw [pow_succ]; ring
      calc (16 : ZiMod (2 ^ (m + 1))) * s2m
        _ = (((16 * 2 ^ m : ℕ) : ZiMod (2 ^ (m + 1)))) := by simp [s2m]
        _ = (((2 ^ (m + 1) : ℕ) : ZiMod (2 ^ (m + 1)))) * 8 := by rw [hpow, Nat.cast_mul]; rfl
        _ = 0 := by rw [h2m1, zero_mul]
    have hs2m_sq : s2m * s2m = 0 := by
      have hpow : 2 ^ m * 2 ^ m = 2 ^ (m + 1) * 2 ^ (m - 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc s2m * s2m
        _ = (((2 ^ m * 2 ^ m : ℕ) : ZiMod (2 ^ (m + 1)))) := by simp [s2m]
        _ = (((2 ^ (m + 1) : ℕ) : ZiMod (2 ^ (m + 1)))) *
            (((2 ^ (m - 1) : ℕ) : ZiMod (2 ^ (m + 1)))) := by rw [hpow, Nat.cast_mul]
        _ = 0 := by rw [h2m1, zero_mul]
    let D : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) :=
      Matrix.of fun r c ↦ ⟨(dre r c : ZMod (2 ^ (m + 1))), (dim r c : ZMod (2 ^ (m + 1)))⟩
    have hg_eq_pD : g.val = p.val + s2m • D := by
      ext r c
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, s2m,
          ZiMod.add_re, ZiMod.mul_re, ZiMod.natCast_re, ZiMod.natCast_im, zero_mul, sub_zero, D]
        rw [← (hdiff r c).1]
        simp
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, s2m,
          ZiMod.add_im, ZiMod.mul_im, ZiMod.natCast_re, ZiMod.natCast_im, zero_mul, add_zero, D]
        rw [← (hdiff r c).2]
        simp
    rcases sl2_congr16_decomp (by omega : 4 ≤ m + 1) p hp_16 with ⟨Rp, hp_16_eq⟩
    have hp00 : p.val 0 0 = 1 + 16 * Rp 0 0 := by
      have := congr_fun (congr_fun hp_16_eq 0) 0; simpa using this
    have hp01 : p.val 0 1 = 16 * Rp 0 1 := by
      have := congr_fun (congr_fun hp_16_eq 0) 1; simpa using this
    have hp10 : p.val 1 0 = 16 * Rp 1 0 := by
      have := congr_fun (congr_fun hp_16_eq 1) 0; simpa using this
    have hp11 : p.val 1 1 = 1 + 16 * Rp 1 1 := by
      have := congr_fun (congr_fun hp_16_eq 1) 1; simpa using this
    have htr_D : s2m * (D 0 0 + D 1 1) = 0 := by
      have hgdet : g.val.det = 1 := g.property
      have hpdet : p.val.det = 1 := p.property
      rw [hg_eq_pD] at hgdet
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hgdet
      simp only [Matrix.det_fin_two] at hpdet
      have hcalc : (p.val 0 0 + s2m * D 0 0) * (p.val 1 1 + s2m * D 1 1) -
          (p.val 0 1 + s2m * D 0 1) * (p.val 1 0 + s2m * D 1 0) =
          (p.val 0 0 * p.val 1 1 - p.val 0 1 * p.val 1 0) +
          s2m * (p.val 0 0 * D 1 1 + p.val 1 1 * D 0 0 - p.val 0 1 * D 1 0 - p.val 1 0 * D 0 1) +
          (s2m * s2m) * (D 0 0 * D 1 1 - D 0 1 * D 1 0) := by ring
      rw [hcalc, hpdet, hs2m_sq, zero_mul, add_zero, hp00, hp01, hp10, hp11] at hgdet
      have hlin : 1 + s2m * ((1 + 16 * Rp 0 0) * D 1 1 + (1 + 16 * Rp 1 1) * D 0 0 -
          (16 * Rp 0 1) * D 1 0 - (16 * Rp 1 0) * D 0 1) =
          1 + s2m * (D 0 0 + D 1 1) +
          (16 * s2m) * (Rp 0 0 * D 1 1 + Rp 1 1 * D 0 0 - Rp 0 1 * D 1 0 - Rp 1 0 * D 0 1) := by
        ring
      rw [hlin, hs2m_16, zero_mul, add_zero] at hgdet
      linear_combination hgdet
    have htr_re : (2 : ℤ) ∣ dre 0 0 + dre 1 1 := by
      have hz := congr_arg ZiMod.re htr_D
      simp only [s2m, ZiMod.mul_re, ZiMod.natCast_re, ZiMod.natCast_im, zero_mul, sub_zero,
        ZiMod.add_re, D, ZiMod.zero_re, Matrix.of_apply] at hz
      have hdvd : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ (2 ^ m : ℤ) * (dre 0 0 + dre 1 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast at hz ⊢
        exact hz
      rw [pow_succ] at hdvd
      exact Int.dvd_of_mul_dvd_mul_left (by positivity : (2 ^ m : ℤ) ≠ 0) hdvd
    have htr_im : (2 : ℤ) ∣ dim 0 0 + dim 1 1 := by
      have hz := congr_arg ZiMod.im htr_D
      simp only [s2m, ZiMod.mul_im, ZiMod.natCast_re, ZiMod.natCast_im, zero_mul, add_zero,
        ZiMod.add_im, D, ZiMod.zero_im, Matrix.of_apply] at hz
      have hdvd : ((2 ^ (m + 1) : ℕ) : ℤ) ∣ (2 ^ m : ℤ) * (dim 0 0 + dim 1 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast at hz ⊢
        exact hz
      rw [pow_succ] at hdvd
      exact Int.dvd_of_mul_dvd_mul_left (by positivity : (2 ^ m : ℤ) ≠ 0) hdvd
    let c1 : ℤ := dre 0 1
    let c2 : ℤ := dre 1 0
    let c3 : ℤ := dre 0 0
    let c6 : ℤ := dim 0 1
    let c5 : ℤ := dim 1 0
    let c4 : ℤ := dim 0 0 + dim 0 1
    let X1 : Matrix (Fin 2) (Fin 2) ℤ :=
      (8 * c1) • !![0, 1; 0, 0] + (8 * c2) • !![0, 0; 1, 0] + (8 * c3) • !![1, 0; 0, -1] +
      (4 * c4) • !![1, 3; 1, -1] + (2 * c5) • !![-4, 0; 3, 4] + c6 • !![2, 15; 4, -2]
    let X2 : Matrix (Fin 2) (Fin 2) ℤ :=
      (4 * c4) • !![0, 1; 0, 0] + (2 * c5) • !![0, 0; 1, 0]
    let X3 : Matrix (Fin 2) (Fin 2) ℤ := c6 • !![0, 1; 0, 0]
    have htr1 : X1 0 0 + X1 1 1 = 0 := by simp [X1]; ring
    have htr2 : X2 0 0 + X2 1 1 = 0 := by simp [X2]
    have htr3 : X3 0 0 + X3 1 1 = 0 := by simp [X3]
    rcases add_scaled_gamma1Mod16 hm h₁ h₁g h₁_16 X1 htr1 with ⟨h₁', hh₁'_coe, h₁'g, h₁'_16⟩
    rcases add_scaled_gamma1Mod16 hm h₂ h₂g h₂_16 X2 htr2 with ⟨h₂', hh₂'_coe, h₂'g, h₂'_16⟩
    rcases add_scaled_gamma1Mod16 hm h₃ h₃g h₃_16 X3 htr3 with ⟨h₃', hh₃'_coe, h₃'g, h₃'_16⟩
    refine ⟨h₁', h₂', h₃', h₁'g, h₂'g, h₃'g, h₁'_16, h₂'_16, h₃'_16, ?_⟩
    rcases sl2_congr16_decomp (by omega : 4 ≤ m + 1) h₁ h₁_16 with ⟨R1, hR1⟩
    rcases sl2_congr16_decomp (by omega : 4 ≤ m + 1) h₂ h₂_16 with ⟨R2, hR2⟩
    rcases sl2_congr16_decomp (by omega : 4 ≤ m + 1) h₃ h₃_16 with ⟨R3, hR3⟩
    have h16s : (16 : ZiMod (2 ^ (m + 1))) * s = 0 := by
      have hpow : 16 * 2 ^ (m - 3) = 2 ^ (m + 1) := by
        have h4 : (16 : ℕ) = 2 ^ 4 := by norm_num
        rw [h4, ← pow_add]; congr 1; omega
      calc (16 : ZiMod (2 ^ (m + 1))) * s
        _ = (((16 * 2 ^ (m - 3) : ℕ) : ZiMod (2 ^ (m + 1)))) := by simp [s]
        _ = 0 := by rw [hpow, h2m1]
    have hss : s * s = 0 := by
      have hpow : 2 ^ (m - 3) * 2 ^ (m - 3) = 2 ^ (m + 1) * 2 ^ (m - 7) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      calc s * s
        _ = (((2 ^ (m - 3) * 2 ^ (m - 3) : ℕ) : ZiMod (2 ^ (m + 1)))) := by simp [s]
        _ = (((2 ^ (m + 1) : ℕ) : ZiMod (2 ^ (m + 1)))) *
            (((2 ^ (m - 7) : ℕ) : ZiMod (2 ^ (m + 1)))) := by rw [hpow, Nat.cast_mul]
        _ = 0 := by rw [h2m1, zero_mul]
    let g3 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) := γ.val
    let g3inv : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) := (γ⁻¹).val
    have hABC : g3 * g3 * (γ ^ (-2 : ℤ)).val = 1 := by
      have hpow : γ * γ * γ ^ (-2 : ℤ) = 1 := by group
      simpa [g3] using congr_arg Subtype.val hpow
    have hBC : g3 * (γ ^ (-2 : ℤ)).val = g3inv := by
      have hpow : γ * γ ^ (-2 : ℤ) = γ⁻¹ := by group
      simpa [g3, g3inv] using congr_arg Subtype.val hpow
    have hC : (γ ^ (-2 : ℤ)).val = g3inv * g3inv := by
      have hpow : γ ^ (-2 : ℤ) = γ⁻¹ * γ⁻¹ := by group
      simpa [g3inv] using congr_arg Subtype.val hpow
    have h_exp := mat_expand_three (16 : ZiMod (2 ^ (m + 1))) s h16s hss
      h₁.val h₂.val h₃.val R1 R2 R3 g3 g3 (γ ^ (-2 : ℤ)).val
      (X1.map Int.cast) (X2.map Int.cast) (X3.map Int.cast)
      hR1 hR2 hR3 hABC
    have hg3_val : g3 = !![1 + 2 * ZiMod.I (2 ^ (m + 1)), 4; 1, 1 - 2 * ZiMod.I (2 ^ (m + 1))] :=
      rfl
    have hg3inv_val : g3inv =
        !![1 - 2 * ZiMod.I (2 ^ (m + 1)), -4; -1, 1 + 2 * ZiMod.I (2 ^ (m + 1))] := by
      have hinv : γ.val * (γ⁻¹).val = 1 :=
        congr_arg Subtype.val (mul_inv_cancel γ)
      have hmulL : !![1 - 2 * ZiMod.I (2 ^ (m + 1)), -4; -1,
          1 + 2 * ZiMod.I (2 ^ (m + 1))] * g3 = 1 := by
        have hi : ZiMod.I (2 ^ (m + 1)) ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
        rw [hg3_val]
        refine Matrix.ext fun r c ↦ ?_
        match r, c with
        | 0, 0 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.one_apply_eq]
          linear_combination -4 * hi
        | 0, 1 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)]
          ring
        | 1, 0 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
          ring
        | 1, 1 =>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.one_apply_eq]
          linear_combination -4 * hi
      calc g3inv
        _ = 1 * g3inv := by rw [Matrix.one_mul]
        _ = (!![1 - 2 * ZiMod.I (2 ^ (m + 1)), -4; -1,
            1 + 2 * ZiMod.I (2 ^ (m + 1))] * g3) * g3inv := by rw [hmulL]
        _ = !![1 - 2 * ZiMod.I (2 ^ (m + 1)), -4; -1,
            1 + 2 * ZiMod.I (2 ^ (m + 1))] * (γ.val * (γ⁻¹).val) := by
              rw [Matrix.mul_assoc]
        _ = !![1 - 2 * ZiMod.I (2 ^ (m + 1)), -4; -1,
            1 + 2 * ZiMod.I (2 ^ (m + 1))] := by rw [hinv, Matrix.mul_one]
    have hbasis := varju_p2_basis_id (ZiMod.I (2 ^ (m + 1))) (by rw [sq, ZiMod.I_sq])
    rw [← hg3_val, ← hg3inv_val] at hbasis
    have hs8 : s * 8 = s2m := by
      have hpow : 2 ^ (m - 3) * 8 = 2 ^ m := by
        have h3 : (8 : ℕ) = 2 ^ 3 := by norm_num
        rw [h3, ← pow_add]; congr 1; omega
      calc s * 8 = (((2 ^ (m - 3) * 8 : ℕ) : ZiMod (2 ^ (m + 1)))) := by simp [s]
        _ = s2m := by rw [hpow]
    have hs2m_neg : ∀ z : ZiMod (2 ^ (m + 1)), s2m * (-z) = s2m * z := by
      intro z
      have h2 : (2 : ZiMod (2 ^ (m + 1))) * s2m = 0 := by
        have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
        calc (2 : ZiMod (2 ^ (m + 1))) * s2m
          _ = (((2 * 2 ^ m : ℕ) : ZiMod (2 ^ (m + 1)))) := by simp [s2m]
          _ = 0 := by rw [hpow, h2m1]
      calc s2m * (-z) = s2m * z - (2 : ZiMod (2 ^ (m + 1))) * s2m * z := by ring
        _ = s2m * z := by rw [h2, zero_mul, sub_zero]
    have hs2m_two : ∀ z : ZiMod (2 ^ (m + 1)), s2m * (2 * z) = 0 := by
      intro z
      have h2 : (2 : ZiMod (2 ^ (m + 1))) * s2m = 0 := by
        have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
        calc (2 : ZiMod (2 ^ (m + 1))) * s2m
          _ = (((2 * 2 ^ m : ℕ) : ZiMod (2 ^ (m + 1)))) := by simp [s2m]
          _ = 0 := by rw [hpow, h2m1]
      calc s2m * (2 * z) = (2 * s2m) * z := by ring
        _ = 0 := by rw [h2, zero_mul]
    have h_conj : s • (X1.map Int.cast + g3 * X2.map Int.cast * (g3 * (γ ^ (-2 : ℤ)).val) +
        g3 * g3 * X3.map Int.cast * (γ ^ (-2 : ℤ)).val) = s2m • D := by
      rw [hBC, hC]
      have hs42 : s * 4 * 2 = s2m := by rw [mul_assoc]; norm_num; exact hs8
      have hs24 : s * 2 * 4 = s2m := by rw [mul_assoc]; norm_num; exact hs8
      let i0 : ZiMod (2 ^ (m + 1)) := ZiMod.I (2 ^ (m + 1))
      let M1 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) := !![0, 1; 0, 0]
      let M2 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) := !![0, 0; 1, 0]
      let M3 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) := !![1, 0; 0, -1]
      let M4 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) := !![-i0, 2 * i0; 0, i0]
      let M5 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) := !![-2 * i0, -4; -i0, 2 * i0]
      let M6 : Matrix (Fin 2) (Fin 2) (ZiMod (2 ^ (m + 1))) := !![-i0, i0; 0, i0]
      have hLHS : s • (X1.map Int.cast + g3 * X2.map Int.cast * g3inv +
          g3 * g3 * X3.map Int.cast * (g3inv * g3inv)) =
          s2m • ((c1 : ZiMod (2 ^ (m + 1))) • M1 + (c2 : ZiMod (2 ^ (m + 1))) • M2 +
            (c3 : ZiMod (2 ^ (m + 1))) • M3 + (c4 : ZiMod (2 ^ (m + 1))) • M4 +
            (c5 : ZiMod (2 ^ (m + 1))) • M5 + (c6 : ZiMod (2 ^ (m + 1))) • M6) := by
        have hX1 : X1.map (Int.cast : ℤ → ZiMod (2 ^ (m + 1))) =
            ((8 * c1 : ℤ) : ZiMod (2 ^ (m + 1))) • !![0, 1; 0, 0] +
            ((8 * c2 : ℤ) : ZiMod (2 ^ (m + 1))) • !![0, 0; 1, 0] +
            ((8 * c3 : ℤ) : ZiMod (2 ^ (m + 1))) • !![1, 0; 0, -1] +
            ((4 * c4 : ℤ) : ZiMod (2 ^ (m + 1))) • !![1, 3; 1, -1] +
            ((2 * c5 : ℤ) : ZiMod (2 ^ (m + 1))) • !![-4, 0; 3, 4] +
            (c6 : ZiMod (2 ^ (m + 1))) • !![2, 15; 4, -2] := by
          refine Matrix.ext fun r c ↦ ?_
          match r, c with
          | 0, 0 => simp [X1]
          | 0, 1 => simp [X1]
          | 1, 0 => simp [X1]
          | 1, 1 => simp [X1]
        have hX2 : X2.map (Int.cast : ℤ → ZiMod (2 ^ (m + 1))) =
            ((4 * c4 : ℤ) : ZiMod (2 ^ (m + 1))) • !![0, 1; 0, 0] +
            ((2 * c5 : ℤ) : ZiMod (2 ^ (m + 1))) • !![0, 0; 1, 0] := by
          refine Matrix.ext fun r c ↦ ?_
          match r, c with
          | 0, 0 => simp [X2]
          | 0, 1 => simp [X2]
          | 1, 0 => simp [X2]
          | 1, 1 => simp [X2]
        have hX3 : X3.map (Int.cast : ℤ → ZiMod (2 ^ (m + 1))) =
            (c6 : ZiMod (2 ^ (m + 1))) • !![0, 1; 0, 0] := by
          refine Matrix.ext fun r c ↦ ?_
          match r, c with
          | 0, 0 => simp [X3]
          | 0, 1 => simp [X3]
          | 1, 0 => simp [X3]
          | 1, 1 => simp [X3]
        rw [hX1, hX2, hX3]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        have hregrp :
            (((8 * c1 : ℤ) : ZiMod (2 ^ (m + 1))) • !![0, 1; 0, 0] +
              ((8 * c2 : ℤ) : ZiMod (2 ^ (m + 1))) • !![0, 0; 1, 0] +
              ((8 * c3 : ℤ) : ZiMod (2 ^ (m + 1))) • !![1, 0; 0, -1] +
              ((4 * c4 : ℤ) : ZiMod (2 ^ (m + 1))) • !![1, 3; 1, -1] +
              ((2 * c5 : ℤ) : ZiMod (2 ^ (m + 1))) • !![-4, 0; 3, 4] +
              (c6 : ZiMod (2 ^ (m + 1))) • !![2, 15; 4, -2]) +
            (((4 * c4 : ℤ) : ZiMod (2 ^ (m + 1))) • (g3 * !![0, 1; 0, 0] * g3inv) +
              ((2 * c5 : ℤ) : ZiMod (2 ^ (m + 1))) • (g3 * !![0, 0; 1, 0] * g3inv)) +
            (c6 : ZiMod (2 ^ (m + 1))) • ((g3 * g3) * !![0, 1; 0, 0] * (g3inv * g3inv)) =
            ((8 * c1 : ℤ) : ZiMod (2 ^ (m + 1))) • M1 +
            ((8 * c2 : ℤ) : ZiMod (2 ^ (m + 1))) • M2 +
            ((8 * c3 : ℤ) : ZiMod (2 ^ (m + 1))) • M3 +
            ((4 * c4 : ℤ) : ZiMod (2 ^ (m + 1))) •
              (!![1, 3; 1, -1] + g3 * !![0, 1; 0, 0] * g3inv) +
            ((2 * c5 : ℤ) : ZiMod (2 ^ (m + 1))) •
              (!![-4, 0; 3, 4] + g3 * !![0, 0; 1, 0] * g3inv) +
            (c6 : ZiMod (2 ^ (m + 1))) •
              (!![2, 15; 4, -2] + (g3 * g3) * !![0, 1; 0, 0] * (g3inv * g3inv)) := by
          simp only [Matrix.mul_assoc, smul_add]
          abel
        rw [hregrp, hbasis.1, hbasis.2.1, hbasis.2.2]
        have h4 : !![-2 * i0, 4 * i0; 0, 2 * i0] = (2 : ZiMod (2 ^ (m + 1))) • M4 := by
          refine Matrix.ext fun r c ↦ ?_
          match r, c with
          | 0, 0 => simp [M4]
          | 0, 1 => simp [M4]; ring
          | 1, 0 => simp [M4]
          | 1, 1 => simp [M4]
        have h5 : !![-8 * i0, -16; -4 * i0, 8 * i0] = (4 : ZiMod (2 ^ (m + 1))) • M5 := by
          refine Matrix.ext fun r c ↦ ?_
          match r, c with
          | 0, 0 => simp [M5]; ring
          | 0, 1 => simp [M5]; ring
          | 1, 0 => simp [M5]
          | 1, 1 => simp [M5]; ring
        have h6 : !![-8 * i0, 8 * i0; 0, 8 * i0] = (8 : ZiMod (2 ^ (m + 1))) • M6 := by
          refine Matrix.ext fun r c ↦ ?_
          match r, c with
          | 0, 0 => simp [M6]
          | 0, 1 => simp [M6]
          | 1, 0 => simp [M6]
          | 1, 1 => simp [M6]
        rw [h4, h5, h6]
        simp only [smul_add, smul_smul, Int.cast_mul, Int.cast_ofNat]
        have heq1 : s * (8 * (c1 : ZiMod (2 ^ (m + 1)))) = s2m * c1 := by
          rw [← mul_assoc, hs8]
        have heq2 : s * (8 * (c2 : ZiMod (2 ^ (m + 1)))) = s2m * c2 := by
          rw [← mul_assoc, hs8]
        have heq3 : s * (8 * (c3 : ZiMod (2 ^ (m + 1)))) = s2m * c3 := by
          rw [← mul_assoc, hs8]
        have heq4 : s * (4 * (c4 : ZiMod (2 ^ (m + 1))) * 2) = s2m * c4 := by
          calc s * (4 * (c4 : ZiMod (2 ^ (m + 1))) * 2) = (s * 4 * 2) * c4 := by ring
            _ = s2m * c4 := by rw [hs42]
        have heq5 : s * (2 * (c5 : ZiMod (2 ^ (m + 1))) * 4) = s2m * c5 := by
          calc s * (2 * (c5 : ZiMod (2 ^ (m + 1))) * 4) = (s * 2 * 4) * c5 := by ring
            _ = s2m * c5 := by rw [hs24]
        have heq6 : s * ((c6 : ZiMod (2 ^ (m + 1))) * 8) = s2m * c6 := by
          calc s * ((c6 : ZiMod (2 ^ (m + 1))) * 8) = (s * 8) * c6 := by ring
            _ = s2m * c6 := by rw [hs8]
        rw [heq1, heq2, heq3, heq4, heq5, heq6]
      rw [hLHS]
      have hD_eq : ∀ r c : Fin 2,
          D r c = (dre r c : ZiMod (2 ^ (m + 1))) + (dim r c : ZiMod (2 ^ (m + 1))) * i0 := by
        intro r c
        ext <;> simp [D, i0]
      rcases htr_re with ⟨kre, hkre⟩
      rcases htr_im with ⟨kim, hkim⟩
      have hdre11 : (dre 1 1 : ZiMod (2 ^ (m + 1))) = -dre 0 0 + 2 * kre := by
        have h : dre 1 1 = -dre 0 0 + 2 * kre := by linarith
        exact congr_arg (Int.cast : ℤ → ZiMod (2 ^ (m + 1))) h |>.trans (by push_cast; rfl)
      have hdim11 : (dim 1 1 : ZiMod (2 ^ (m + 1))) = -dim 0 0 + 2 * kim := by
        have h : dim 1 1 = -dim 0 0 + 2 * kim := by linarith
        exact congr_arg (Int.cast : ℤ → ZiMod (2 ^ (m + 1))) h |>.trans (by push_cast; rfl)
      have hs2m_neg_mul : ∀ x y : ZiMod (2 ^ (m + 1)), s2m * (-x * y) = s2m * (x * y) := by
        intro x y
        rw [neg_mul, hs2m_neg]
      have hE00 : s2m * ((c1 : ZiMod (2 ^ (m + 1))) * 0 + (c2 : ZiMod (2 ^ (m + 1))) * 0 +
          (c3 : ZiMod (2 ^ (m + 1))) * 1 + (c4 : ZiMod (2 ^ (m + 1))) * (-i0) +
          (c5 : ZiMod (2 ^ (m + 1))) * (-2 * i0) + (c6 : ZiMod (2 ^ (m + 1))) * (-i0)) =
          s2m * D 0 0 := by
        rw [hD_eq 0 0]
        calc s2m * ((c1 : ZiMod (2 ^ (m + 1))) * 0 + (c2 : ZiMod (2 ^ (m + 1))) * 0 +
              (c3 : ZiMod (2 ^ (m + 1))) * 1 + (c4 : ZiMod (2 ^ (m + 1))) * (-i0) +
              (c5 : ZiMod (2 ^ (m + 1))) * (-2 * i0) + (c6 : ZiMod (2 ^ (m + 1))) * (-i0))
          _ = s2m * c3 + s2m * (-(c4 * i0)) - s2m * (2 * (c5 * i0)) + s2m * (-(c6 * i0)) := by
              ring
          _ = s2m * c3 + s2m * (c4 * i0) - 0 + s2m * (c6 * i0) := by
              rw [hs2m_neg, hs2m_two, hs2m_neg]
          _ = s2m * dre 0 0 + s2m * (dim 0 0 * i0) + s2m * (2 * (dim 0 1 * i0)) := by
              simp only [c3, c4, c6, Int.cast_add]; ring
          _ = s2m * (dre 0 0 + dim 0 0 * i0) := by
              rw [hs2m_two, add_zero]; ring
      have hE01 : s2m * ((c1 : ZiMod (2 ^ (m + 1))) * 1 + (c2 : ZiMod (2 ^ (m + 1))) * 0 +
          (c3 : ZiMod (2 ^ (m + 1))) * 0 + (c4 : ZiMod (2 ^ (m + 1))) * (2 * i0) +
          (c5 : ZiMod (2 ^ (m + 1))) * (-4) + (c6 : ZiMod (2 ^ (m + 1))) * i0) =
          s2m * D 0 1 := by
        rw [hD_eq 0 1]
        calc s2m * ((c1 : ZiMod (2 ^ (m + 1))) * 1 + (c2 : ZiMod (2 ^ (m + 1))) * 0 +
              (c3 : ZiMod (2 ^ (m + 1))) * 0 + (c4 : ZiMod (2 ^ (m + 1))) * (2 * i0) +
              (c5 : ZiMod (2 ^ (m + 1))) * (-4) + (c6 : ZiMod (2 ^ (m + 1))) * i0)
          _ = s2m * c1 + s2m * (2 * (c4 * i0)) - s2m * (2 * (2 * c5)) + s2m * (c6 * i0) := by
              ring
          _ = s2m * (dre 0 1 + dim 0 1 * i0) := by
              rw [hs2m_two, hs2m_two, add_zero, sub_zero]; simp only [c1, c6]; ring
      have hE10 : s2m * ((c1 : ZiMod (2 ^ (m + 1))) * 0 + (c2 : ZiMod (2 ^ (m + 1))) * 1 +
          (c3 : ZiMod (2 ^ (m + 1))) * 0 + (c4 : ZiMod (2 ^ (m + 1))) * 0 +
          (c5 : ZiMod (2 ^ (m + 1))) * (-i0) + (c6 : ZiMod (2 ^ (m + 1))) * 0) =
          s2m * D 1 0 := by
        rw [hD_eq 1 0]
        calc s2m * ((c1 : ZiMod (2 ^ (m + 1))) * 0 + (c2 : ZiMod (2 ^ (m + 1))) * 1 +
              (c3 : ZiMod (2 ^ (m + 1))) * 0 + (c4 : ZiMod (2 ^ (m + 1))) * 0 +
              (c5 : ZiMod (2 ^ (m + 1))) * (-i0) + (c6 : ZiMod (2 ^ (m + 1))) * 0)
          _ = s2m * c2 + s2m * (-(c5 * i0)) := by ring
          _ = s2m * (dre 1 0 + dim 1 0 * i0) := by
              rw [hs2m_neg]; simp only [c2, c5]; ring
      have hE11 : s2m * ((c1 : ZiMod (2 ^ (m + 1))) * 0 + (c2 : ZiMod (2 ^ (m + 1))) * 0 +
          (c3 : ZiMod (2 ^ (m + 1))) * (-1) + (c4 : ZiMod (2 ^ (m + 1))) * i0 +
          (c5 : ZiMod (2 ^ (m + 1))) * (2 * i0) + (c6 : ZiMod (2 ^ (m + 1))) * i0) =
          s2m * D 1 1 := by
        rw [hD_eq 1 1, hdre11, hdim11]
        calc s2m * ((c1 : ZiMod (2 ^ (m + 1))) * 0 + (c2 : ZiMod (2 ^ (m + 1))) * 0 +
              (c3 : ZiMod (2 ^ (m + 1))) * (-1) + (c4 : ZiMod (2 ^ (m + 1))) * i0 +
              (c5 : ZiMod (2 ^ (m + 1))) * (2 * i0) + (c6 : ZiMod (2 ^ (m + 1))) * i0)
          _ = s2m * (-dre 0 0) + s2m * (dim 0 0 * i0) + s2m * (2 * (dim 0 1 * i0)) +
              s2m * (2 * (c5 * i0)) := by
              simp only [c3, c4, c6, Int.cast_add]; ring
          _ = s2m * (-dre 0 0) + s2m * (2 * kre) + s2m * (-(dim 0 0 * i0)) +
              s2m * (2 * (kim * i0)) := by
              rw [hs2m_two, hs2m_two, hs2m_two, hs2m_two, hs2m_neg (dim 0 0 * i0)]
              ring
          _ = s2m * ((-dre 0 0 + 2 * kre) + (-dim 0 0 + 2 * kim) * i0) := by
              ring
      refine Matrix.ext fun r c ↦ ?_
      fin_cases r <;> fin_cases c
      · simpa [M1, M2, M3, M4, M5, M6, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hE00
      · simpa [M1, M2, M3, M4, M5, M6, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hE01
      · simpa [M1, M2, M3, M4, M5, M6, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hE10
      · simpa [M1, M2, M3, M4, M5, M6, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] using hE11
    refine (Subtype.ext ?_).symm
    calc (h₁' * γ * h₂' * γ * h₃' * γ ^ (-2 : ℤ)).val
      _ = h₁'.val * g3 * h₂'.val * g3 * h₃'.val * (γ ^ (-2 : ℤ)).val := by rfl
      _ = p.val + s2m • D := by
          rw [hh₁'_coe, hh₂'_coe, hh₃'_coe, h_exp, h_conj]; rfl
      _ = g.val := hg_eq_pD.symm

/-- **Appendix A, Lemma A.4 ($p = 2$, congruence kernel)**: for every $m \ge 8$, any element
$g \in \mathrm{SL}_2(\mathbb{Z}[i]/(2^m))$ in the principal congruence kernel
$\ker(\mathrm{SL}_2(\mathbb{Z}[i]/(2^m)) \to \mathrm{SL}_2(\mathbb{Z}[i]/(2^8)))$
lies in $A_3(2^m)$. -/
theorem lemma_A_4_p2_ker (m : ℕ) (hm : 8 ≤ m)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m)))
    (hg : sl2ZiProj hm g = 1) :
    inVarjuAk (2 ^ m) 3 g := by
  rcases lemma_A_4_p2_ker_strong m hm g hg with
    ⟨h₁, h₂, h₃, h₁g, h₂g, h₃g, -, -, -, rfl⟩
  refine ⟨h₁, 1, h₂ * varjuG3 (2 ^ m) * h₃ * (varjuG3 (2 ^ m)) ^ (-2 : ℤ), h₁g, ?_, ?_⟩
  · refine ⟨h₂, 1, h₃ * (varjuG3 (2 ^ m)) ^ (-2 : ℤ), h₂g, ?_, ?_⟩
    · refine ⟨h₃, -2, 1, h₃g, rfl, ?_⟩
      group
    · group
  · group


end Papers.arxiv_1205_4416
