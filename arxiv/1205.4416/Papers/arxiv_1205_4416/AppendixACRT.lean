/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.AppendixALocal
public import Papers.arxiv_1205_4416.AppendixALocalSmallPrimes
public import Papers.arxiv_1205_4416.AppendixALocalP3
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Appendix A: CRT Assembly of Local Generation (`lm_local`)

Assembles the prime-power local generation theorems from `AppendixALocal` ($p \ge 5$),
`AppendixALocalSmallPrimes` ($p = 2, m \ge 8$), and `AppendixALocalP3` ($p = 3, m \ge 1$) via the
Chinese Remainder Theorem (`Apoll19.tex:5217, 5478-5523`):

- **`inVarjuAk_crt`**: CRT product closure for $A_k(q_1 q_2)$ when $\gcd(q_1, q_2) = 1$, using
  unipotency of $\gamma_3$ (`varjuG3_zpow`).
- **`lemma_A_4_coprime_six`**: Full $A_{72}(q)$ generation for every $q \ge 1$
  with $\gcd(q, 6) = 1$.
- **`lemma_A_4_full_ker`** (`lm_local`): for every $q \ge 1$, the kernel
  of $\mathrm{SL}_2(\mathbb{Z}[i]/(q)) \to \mathrm{SL}_2(\mathbb{Z}[i]/(\gcd(q, 768)))$
  lies in $A_{72}(q)$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix

/-- Canonical ring homomorphism $\mathbb{Z}[i]/(q) \to \mathbb{Z}[i]/(d)$ for $d \mid q$. -/
@[expose] def ziModReduce {d q : ℕ} (hd : d ∣ q) : ZiMod q →+* ZiMod d where
  toFun x := ⟨ZMod.castHom hd (ZMod d) x.re, ZMod.castHom hd (ZMod d) x.im⟩
  map_one' := by
    ext
    · exact map_one (ZMod.castHom hd (ZMod d))
    · exact map_zero (ZMod.castHom hd (ZMod d))
  map_mul' x y := by
    ext
    · simp only [ZiMod.mul_re, map_sub, map_mul]
    · simp only [ZiMod.mul_im, map_add, map_mul]
  map_zero' := by
    ext <;> exact map_zero (ZMod.castHom hd (ZMod d))
  map_add' x y := by
    ext <;> simp only [ZiMod.add_re, ZiMod.add_im, map_add]

/-- Canonical group homomorphism $\mathrm{SL}_2(\mathbb{Z}[i]/(q)) \to
$\mathrm{SL}_2(\mathbb{Z}[i]/(d))$ for $d \mid q$. -/
@[expose] def sl2ZiReduce {d q : ℕ} (hd : d ∣ q) :
    SpecialLinearGroup (Fin 2) (ZiMod q) →* SpecialLinearGroup (Fin 2) (ZiMod d) :=
  SpecialLinearGroup.map (ziModReduce hd)

@[simp] lemma ziModReduce_I {d q : ℕ} (hd : d ∣ q) :
    ziModReduce hd (ZiMod.I q) = ZiMod.I d := by
  ext
  · exact map_zero (ZMod.castHom hd (ZMod d))
  · exact map_one (ZMod.castHom hd (ZMod d))

@[simp] lemma ziModReduce_ofZMod {d q : ℕ} (hd : d ∣ q) (a : ZMod q) :
    ziModReduce hd (ZiMod.ofZMod a) = ZiMod.ofZMod (ZMod.castHom hd (ZMod d) a) := by
  ext
  · rfl
  · exact map_zero (ZMod.castHom hd (ZMod d))

@[simp] lemma sl2ZiReduce_varjuG3 {d q : ℕ} (hd : d ∣ q) :
    sl2ZiReduce hd (varjuG3 q) = varjuG3 d := by
  have h00 : ziModReduce hd (1 + 2 * ZiMod.I q) = 1 + 2 * ZiMod.I d := by
    simp only [map_add, map_one, map_mul, map_ofNat, ziModReduce_I]
  have h01 : ziModReduce hd (4 : ZiMod q) = 4 := map_ofNat (ziModReduce hd) 4
  have h10 : ziModReduce hd (1 : ZiMod q) = 1 := map_one (ziModReduce hd)
  have h11 : ziModReduce hd (1 - 2 * ZiMod.I q) = 1 - 2 * ZiMod.I d := by
    simp only [map_sub, map_one, map_mul, map_ofNat, ziModReduce_I]
  ext r c
  · fin_cases r <;> fin_cases c
    · exact congr_arg ZiMod.re h00
    · exact congr_arg ZiMod.re h01
    · exact congr_arg ZiMod.re h10
    · exact congr_arg ZiMod.re h11
  · fin_cases r <;> fin_cases c
    · exact congr_arg ZiMod.im h00
    · exact congr_arg ZiMod.im h01
    · exact congr_arg ZiMod.im h10
    · exact congr_arg ZiMod.im h11

lemma inVarjuAk_mono_pub {q k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod q)} (hg : inVarjuAk q k₁ g) :
    inVarjuAk q k₂ g := by
  induction hk with
  | refl => exact hg
  | step _ ih =>
    refine ⟨1, 0, g, ⟨rfl, rfl, rfl, rfl⟩, ih, by simp⟩

lemma varjuG3_nilp (q : ℕ) :
    ((varjuG3 q).val - 1) * ((varjuG3 q).val - 1) = 0 := by
  have hi : ZiMod.I q ^ 2 = -1 := by rw [sq, ZiMod.I_sq]
  have hN : (varjuG3 q).val - 1 = !![2 * ZiMod.I q, 4; 1, -2 * ZiMod.I q] := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;> simp [varjuG3]
  rw [hN]
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.zero_apply]
  · linear_combination 4 * hi
  · ring
  · ring
  · linear_combination 4 * hi

lemma varjuG3_zpow (q : ℕ) (m : ℤ) :
    ((varjuG3 q ^ m).val) = 1 + (m : ZiMod q) • ((varjuG3 q).val - 1) := by
  have hnil := varjuG3_nilp q
  have hmul_N : ∀ c d : ZiMod q,
      (1 + c • ((varjuG3 q).val - 1)) * (1 + d • ((varjuG3 q).val - 1)) =
        1 + (c + d) • ((varjuG3 q).val - 1) := by
    intro c d
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hnil,
      smul_zero, add_zero]
    rw [add_assoc, ← add_smul]
  have hnat : ∀ n : ℕ, ((varjuG3 q ^ n).val) = 1 + (n : ZiMod q) • ((varjuG3 q).val - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
      have h1 : ((varjuG3 q).val) = 1 + (1 : ZiMod q) • ((varjuG3 q).val - 1) := by simp
      nth_rw 2 [h1]
      rw [hmul_N]
      push_cast
      rfl
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hmul : (varjuG3 q ^ (n + 1)).val *
        (1 + ((-(n + 1 : ℤ) : ZiMod q)) • ((varjuG3 q).val - 1)) = 1 := by
      rw [hnat (n + 1), hmul_N]
      have hzero : ((n + 1 : ℕ) : ZiMod q) + (-(n + 1 : ℤ) : ZiMod q) = 0 := by
        push_cast; ring
      rw [hzero, zero_smul, add_zero]
    have hinv : ((varjuG3 q ^ (n + 1))⁻¹).val * (varjuG3 q ^ (n + 1)).val = 1 := by
      rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one]
    have hcancel := congr_arg (((varjuG3 q ^ (n + 1))⁻¹).val * ·) hmul
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_one] at hcancel
    simpa [Int.negSucc_eq] using hcancel.symm

lemma varjuG3_zpow_eq_of_mod {q : ℕ} {m₁ m₂ : ℤ}
    (hm : (m₁ : ZMod q) = (m₂ : ZMod q)) :
    varjuG3 q ^ m₁ = varjuG3 q ^ m₂ := by
  refine Subtype.ext ?_
  rw [varjuG3_zpow, varjuG3_zpow]
  have hcast : (m₁ : ZiMod q) = (m₂ : ZiMod q) := by
    ext
    · simpa using hm
    · simp
  rw [hcast]

private lemma sl2ZiReduce_crt_inj {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    {g₁ g₂ : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂))}
    (h1 : sl2ZiReduce (dvd_mul_right q₁ q₂) g₁ = sl2ZiReduce (dvd_mul_right q₁ q₂) g₂)
    (h2 : sl2ZiReduce (dvd_mul_left q₂ q₁) g₁ = sl2ZiReduce (dvd_mul_left q₂ q₁) g₂) :
    g₁ = g₂ := by
  ext r c
  · have hre1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (g₁.val r c).re =
        ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (g₂.val r c).re := by
      have := congr_arg (fun x ↦ (x.val r c).re) h1
      simpa [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe] using this
    have hre2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (g₁.val r c).re =
        ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (g₂.val r c).re := by
      have := congr_arg (fun x ↦ (x.val r c).re) h2
      simpa [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe] using this
    refine (ZMod.chineseRemainder hcop).injective (Prod.ext ?_ ?_)
    · simpa [ZMod.chineseRemainder] using hre1
    · simpa [ZMod.chineseRemainder] using hre2
  · have him1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (g₁.val r c).im =
        ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (g₂.val r c).im := by
      have := congr_arg (fun x ↦ (x.val r c).im) h1
      simpa [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe] using this
    have him2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (g₁.val r c).im =
        ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (g₂.val r c).im := by
      have := congr_arg (fun x ↦ (x.val r c).im) h2
      simpa [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe] using this
    refine (ZMod.chineseRemainder hcop).injective (Prod.ext ?_ ?_)
    · simpa [ZMod.chineseRemainder] using him1
    · simpa [ZMod.chineseRemainder] using him2

/-- CRT product assembly for `inVarjuAk`: if `q₁` and `q₂` are coprime and the reductions of `g`
modulo `q₁` and `q₂` both lie in $A_k$, then `g` lies in $A_k(q_1 q_2)$. -/
theorem inVarjuAk_crt {q₁ q₂ k : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂))}
    (hg₁ : inVarjuAk q₁ k (sl2ZiReduce (dvd_mul_right q₁ q₂) g))
    (hg₂ : inVarjuAk q₂ k (sl2ZiReduce (dvd_mul_left q₂ q₁) g)) :
    inVarjuAk (q₁ * q₂) k g := by
  have : NeZero (q₁ * q₂) := ⟨by positivity⟩
  induction k generalizing g with
  | zero =>
    rw [inVarjuAk] at hg₁ hg₂ ⊢
    exact sl2ZiReduce_crt_inj hcop (by simpa using hg₁) (by simpa using hg₂)
  | succ k ih =>
    rcases hg₁ with ⟨g₁₀, m₁, rest₁, hg₁₀, hrest₁, heq₁⟩
    rcases hg₂ with ⟨g₂₀, m₂, rest₂, hg₂₀, hrest₂, heq₂⟩
    let cr := ZMod.chineseRemainder hcop
    let liftZ : ZMod q₁ → ZMod q₂ → ZMod (q₁ * q₂) := fun a b ↦ cr.symm (a, b)
    have hcr1 : ∀ a b, ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (liftZ a b) = a := by
      intro a b
      rw [show ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (liftZ a b) = (cr (liftZ a b)).1 by
        simp [cr, ZMod.chineseRemainder]]
      exact congr_arg Prod.fst (cr.apply_symm_apply (a, b))
    have hcr2 : ∀ a b, ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (liftZ a b) = b := by
      intro a b
      rw [show ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (liftZ a b) = (cr (liftZ a b)).2 by
        simp [cr, ZMod.chineseRemainder]]
      exact congr_arg Prod.snd (cr.apply_symm_apply (a, b))
    let M₀ : Matrix (Fin 2) (Fin 2) (ZiMod (q₁ * q₂)) :=
      fun r c ↦ ZiMod.ofZMod (liftZ (g₁₀.val r c).re (g₂₀.val r c).re)
    have hdet₀ : M₀.det = 1 := by
      have hdet1 : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) M₀.det.re = 1 := by
        have h100 : (g₁₀.val 0 0).re * (g₁₀.val 1 1).re -
            (g₁₀.val 0 1).re * (g₁₀.val 1 0).re = 1 := by
          have hd := congr_arg ZiMod.re g₁₀.prop
          rw [Matrix.det_fin_two] at hd
          rw [hg₁₀.1, hg₁₀.2.1, hg₁₀.2.2.1, hg₁₀.2.2.2] at hd
          simpa [ZiMod.sub_re, ZiMod.mul_re] using hd
        rw [Matrix.det_fin_two, ZiMod.sub_re, ZiMod.mul_re, ZiMod.mul_re]
        simp only [M₀, ZiMod.ofZMod_re, ZiMod.ofZMod_im, mul_zero, sub_zero, map_sub, map_mul,
          hcr1]
        exact h100
      have hdet2 : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) M₀.det.re = 1 := by
        have h200 : (g₂₀.val 0 0).re * (g₂₀.val 1 1).re -
            (g₂₀.val 0 1).re * (g₂₀.val 1 0).re = 1 := by
          have hd := congr_arg ZiMod.re g₂₀.prop
          rw [Matrix.det_fin_two] at hd
          rw [hg₂₀.1, hg₂₀.2.1, hg₂₀.2.2.1, hg₂₀.2.2.2] at hd
          simpa [ZiMod.sub_re, ZiMod.mul_re] using hd
        rw [Matrix.det_fin_two, ZiMod.sub_re, ZiMod.mul_re, ZiMod.mul_re]
        simp only [M₀, ZiMod.ofZMod_re, ZiMod.ofZMod_im, mul_zero, sub_zero, map_sub, map_mul,
          hcr2]
        exact h200
      have hre_one : M₀.det.re = 1 := by
        apply cr.injective
        refine Prod.ext ?_ ?_
        · simpa [cr, ZMod.chineseRemainder] using hdet1
        · simpa [cr, ZMod.chineseRemainder] using hdet2
      have him_zero : M₀.det.im = 0 := by
        rw [Matrix.det_fin_two, ZiMod.sub_im, ZiMod.mul_im, ZiMod.mul_im]
        simp [M₀]
      ext
      · exact hre_one
      · exact him_zero
    let g₀ : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂)) := ⟨M₀, hdet₀⟩
    have hg₀_gamma1 : isGamma1 g₀ := by
      refine ⟨rfl, rfl, rfl, rfl⟩
    have hg₀_red1 : sl2ZiReduce (dvd_mul_right q₁ q₂) g₀ = g₁₀ := by
      ext r c
      · simp only [sl2ZiReduce, ziModReduce, g₀, M₀]
        exact hcr1 _ _
      · have h0 : ((sl2ZiReduce (dvd_mul_right q₁ q₂) g₀).val r c).im = 0 := by
          simp only [sl2ZiReduce, ziModReduce, g₀, M₀]
          exact map_zero _
        rw [h0]
        match r, c with
        | 0, 0 => exact (congr_arg ZiMod.im hg₁₀.1).symm
        | 0, 1 => exact (congr_arg ZiMod.im hg₁₀.2.1).symm
        | 1, 0 => exact (congr_arg ZiMod.im hg₁₀.2.2.1).symm
        | 1, 1 => exact (congr_arg ZiMod.im hg₁₀.2.2.2).symm
    have hg₀_red2 : sl2ZiReduce (dvd_mul_left q₂ q₁) g₀ = g₂₀ := by
      ext r c
      · simp only [sl2ZiReduce, ziModReduce, g₀, M₀]
        exact hcr2 _ _
      · have h0 : ((sl2ZiReduce (dvd_mul_left q₂ q₁) g₀).val r c).im = 0 := by
          simp only [sl2ZiReduce, ziModReduce, g₀, M₀]
          exact map_zero _
        rw [h0]
        match r, c with
        | 0, 0 => exact (congr_arg ZiMod.im hg₂₀.1).symm
        | 0, 1 => exact (congr_arg ZiMod.im hg₂₀.2.1).symm
        | 1, 0 => exact (congr_arg ZiMod.im hg₂₀.2.2.1).symm
        | 1, 1 => exact (congr_arg ZiMod.im hg₂₀.2.2.2).symm
    let mZmod : ZMod (q₁ * q₂) := liftZ (m₁ : ZMod q₁) (m₂ : ZMod q₂)
    let m : ℤ := (ZMod.val mZmod : ℤ)
    have hm1 : (m : ZMod q₁) = (m₁ : ZMod q₁) := by
      have h : ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) (m : ZMod (q₁ * q₂)) =
          (m₁ : ZMod q₁) := by
        have hmcast : (m : ZMod (q₁ * q₂)) = mZmod := by
          rw [show (m : ZMod (q₁ * q₂)) = (mZmod.val : ZMod (q₁ * q₂)) by simp [m],
            ZMod.natCast_zmod_val]
        rw [hmcast]
        exact hcr1 _ _
      simpa using h
    have hm2 : (m : ZMod q₂) = (m₂ : ZMod q₂) := by
      have h : ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) (m : ZMod (q₁ * q₂)) =
          (m₂ : ZMod q₂) := by
        have hmcast : (m : ZMod (q₁ * q₂)) = mZmod := by
          rw [show (m : ZMod (q₁ * q₂)) = (mZmod.val : ZMod (q₁ * q₂)) by simp [m],
            ZMod.natCast_zmod_val]
        rw [hmcast]
        exact hcr2 _ _
      simpa using h
    let rest := (g₀ * varjuG3 (q₁ * q₂) ^ m)⁻¹ * g
    have hrest1_eq : sl2ZiReduce (dvd_mul_right q₁ q₂) rest = rest₁ := by
      simp only [rest, map_mul, map_inv, map_zpow, sl2ZiReduce_varjuG3, hg₀_red1,
        varjuG3_zpow_eq_of_mod hm1, heq₁]
      group
    have hrest2_eq : sl2ZiReduce (dvd_mul_left q₂ q₁) rest = rest₂ := by
      simp only [rest, map_mul, map_inv, map_zpow, sl2ZiReduce_varjuG3, hg₀_red2,
        varjuG3_zpow_eq_of_mod hm2, heq₂]
      group
    have hrest_ak := ih (hrest1_eq ▸ hrest₁) (hrest2_eq ▸ hrest₂)
    exact ⟨g₀, m, rest, hg₀_gamma1, hrest_ak, by dsimp only [rest]; group⟩

private lemma inVarjuAk_eq_of_mul {q q₁ q₂ k : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hq : q = q₁ * q₂) (hcop : Nat.Coprime q₁ q₂)
    {g : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (h1 : inVarjuAk q₁ k (sl2ZiReduce (hq ▸ dvd_mul_right q₁ q₂) g))
    (h2 : inVarjuAk q₂ k (sl2ZiReduce (hq ▸ dvd_mul_left q₂ q₁) g)) :
    inVarjuAk q k g := by
  subst hq
  exact inVarjuAk_crt hq₁ hq₂ hcop h1 h2

private lemma sl2ZiReduce_comp {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c)
    (g : SpecialLinearGroup (Fin 2) (ZiMod c)) :
    sl2ZiReduce hab (sl2ZiReduce hbc g) = sl2ZiReduce (hab.trans hbc) g := by
  ext r c
  · simp only [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
    exact congr_fun (congr_arg DFunLike.coe (ZMod.castHom_comp hab hbc)) _
  · simp only [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
    exact congr_fun (congr_arg DFunLike.coe (ZMod.castHom_comp hab hbc)) _

/-- Full $A_{72}(q)$ generation for every modulus $q \ge 1$ coprime to $6$. -/
theorem lemma_A_4_coprime_six :
    ∀ q : ℕ, 1 ≤ q → Nat.Coprime q 6 →
    ∀ g : SpecialLinearGroup (Fin 2) (ZiMod q), inVarjuAk q 72 g := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1 hcop6 g
    by_cases hq_one : q = 1
    · subst hq_one
      have hg1 : g = 1 := by ext r c <;> exact Subsingleton.elim _ _
      subst hg1
      exact inVarjuAk_mono_pub (k₁ := 0) (by omega) rfl
    · let p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hq_one
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      have hp5 : 5 ≤ p := by
        have hnot2 : p ≠ 2 := by
          intro h2
          rw [h2] at hp_dvd
          have : 2 ∣ Nat.gcd q 6 := Nat.dvd_gcd hp_dvd (by decide)
          rw [hcop6.gcd_eq_one] at this
          omega
        have hnot3 : p ≠ 3 := by
          intro h3
          rw [h3] at hp_dvd
          have : 3 ∣ Nat.gcd q 6 := Nat.dvd_gcd hp_dvd (by decide)
          rw [hcop6.gcd_eq_one] at this
          omega
        have hnot4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
        have hp2 := hp.two_le
        omega
      let m := q.factorization p
      have hm : 1 ≤ m := hp.factorization_pos_of_dvd (by omega) hp_dvd
      let q₁ := p ^ m
      let q₂ := q / q₁
      have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow m p hp.pos
      have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) hq₁_pos
      have hq₁_gt1 : 1 < q₁ := Nat.one_lt_pow (by omega) hp.one_lt
      have hq₂_lt : q₂ < q := by
        rw [hq_eq]
        exact lt_mul_of_one_lt_left hq₂_pos hq₁_gt1
      have hcop_q : Nat.Coprime q₁ q₂ := by
        refine Nat.Coprime.pow_left m ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
      have hcop6_q₂ : Nat.Coprime q₂ 6 :=
        hcop6.coprime_dvd_left (hq_eq ▸ dvd_mul_left q₂ q₁)
      have h1 : inVarjuAk q₁ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g) :=
        lemma_A_4 hp hp5 m hm _
      have h2 : inVarjuAk q₂ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_left q₂ q₁) g) :=
        ih q₂ hq₂_lt hq₂_pos hcop6_q₂ _
      exact inVarjuAk_eq_of_mul hq₁_pos hq₂_pos hq_eq hcop_q h1 h2

private lemma lemma_A_4_prime_pow_ker (p m : ℕ) (hp : Nat.Prime p) (hm : 1 ≤ m)
    {q : ℕ} (hdvd : p ^ m ∣ q) (g : SpecialLinearGroup (Fin 2) (ZiMod q))
    (hker : sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g = 1) :
    inVarjuAk (p ^ m) 72 (sl2ZiReduce hdvd g) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hm8 : m ≤ 8
    · have h2m_dvd_gcd : 2 ^ m ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd hdvd ((Nat.pow_dvd_pow 2 hm8).trans (dvd_mul_right _ _))
      have hg1 : sl2ZiReduce hdvd g = 1 := by
        have hcomp : sl2ZiReduce hdvd g =
            sl2ZiReduce h2m_dvd_gcd (sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g) := by
          rw [sl2ZiReduce_comp]
        rw [hcomp, hker, map_one]
      rw [hg1]
      exact inVarjuAk_mono_pub (k₁ := 0) (by omega) rfl
    · have hm8' : 8 ≤ m := by omega
      have h28_dvd_gcd : 2 ^ 8 ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd ((Nat.pow_dvd_pow 2 hm8').trans hdvd) (dvd_mul_right _ _)
      have hker8 : SpecialLinearGroup.map (ziCastPow hm8') (sl2ZiReduce hdvd g) = 1 := by
        have hcast : SpecialLinearGroup.map (ziCastPow hm8') (sl2ZiReduce hdvd g) =
            sl2ZiReduce (Nat.pow_dvd_pow 2 hm8') (sl2ZiReduce hdvd g) := by
          ext r c <;> rfl
        rw [hcast, sl2ZiReduce_comp]
        have hcomp : sl2ZiReduce ((Nat.pow_dvd_pow 2 hm8').trans hdvd) g =
            sl2ZiReduce h28_dvd_gcd (sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g) := by
          rw [sl2ZiReduce_comp]
        rw [hcomp, hker, map_one]
      exact inVarjuAk_mono_pub (by omega) (lemma_A_4_p2_ker m hm8' _ hker8)
  · by_cases hp3 : p = 3
    · subst hp3
      have h3_dvd_gcd : 3 ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd ((dvd_pow_self 3 (by omega : m ≠ 0)).trans hdvd) (dvd_mul_left _ _)
      have hker3 : SpecialLinearGroup.map (ziCastPow3 hm) (sl2ZiReduce hdvd g) = 1 := by
        have hcast : SpecialLinearGroup.map (ziCastPow3 hm) (sl2ZiReduce hdvd g) =
            sl2ZiReduce (dvd_pow_self 3 (by omega : m ≠ 0)) (sl2ZiReduce hdvd g) := by
          ext r c <;> rfl
        rw [hcast, sl2ZiReduce_comp]
        have hcomp : sl2ZiReduce ((dvd_pow_self 3 (by omega : m ≠ 0)).trans hdvd) g =
            sl2ZiReduce (by simpa using h3_dvd_gcd)
              (sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g) := by
          rw [sl2ZiReduce_comp]
        rw [hcomp, hker, map_one]
      exact inVarjuAk_mono_pub (by omega) (lemma_A_4_p3_ker m hm _ hker3)
    · have hp4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
      have hp5 : 5 ≤ p := by
        have := hp.two_le
        omega
      exact lemma_A_4 hp hp5 m hm _

/-- Appendix A (`lm_local`, `Apoll19.tex:5217`): for every modulus $q \ge 1$, the congruence kernel
$\ker(\mathrm{SL}_2(\mathbb{Z}[i]/(q)) \to \mathrm{SL}_2(\mathbb{Z}[i]/(\gcd(q, 768))))$
is contained in $A_{72}(q)$. -/
theorem lemma_A_4_full_ker :
    ∀ q : ℕ, 1 ≤ q →
    ∀ g : SpecialLinearGroup (Fin 2) (ZiMod q),
    sl2ZiReduce (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g = 1 →
    inVarjuAk q 72 g := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq1 g hker
    by_cases hq_one : q = 1
    · subst hq_one
      have hg1 : g = 1 := by ext r c <;> exact Subsingleton.elim _ _
      subst hg1
      exact inVarjuAk_mono_pub (k₁ := 0) (by omega) rfl
    · let p := q.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hq_one
      have hp_dvd : p ∣ q := Nat.minFac_dvd q
      let m := q.factorization p
      have hm : 1 ≤ m := hp.factorization_pos_of_dvd (by omega) hp_dvd
      let q₁ := p ^ m
      let q₂ := q / q₁
      have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q p
      have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
      have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow m p hp.pos
      have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) hq₁_pos
      have hq₁_gt1 : 1 < q₁ := Nat.one_lt_pow (by omega) hp.one_lt
      have hq₂_lt : q₂ < q := by
        rw [hq_eq]
        exact lt_mul_of_one_lt_left hq₂_pos hq₁_gt1
      have hcop_q : Nat.Coprime q₁ q₂ := by
        refine Nat.Coprime.pow_left m ?_
        exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))
      have hdvd_gcd2 : Nat.gcd q₂ (2 ^ 8 * 3) ∣ Nat.gcd q (2 ^ 8 * 3) :=
        Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (hq_eq ▸ dvd_mul_left q₂ q₁))
          (Nat.gcd_dvd_right _ _)
      have hker₂ : sl2ZiReduce (Nat.gcd_dvd_left q₂ (2 ^ 8 * 3))
          (sl2ZiReduce (hq_eq ▸ dvd_mul_left q₂ q₁) g) = 1 := by
        rw [sl2ZiReduce_comp]
        rw [← sl2ZiReduce_comp hdvd_gcd2 (Nat.gcd_dvd_left q (2 ^ 8 * 3)) g, hker, map_one]
      have h2 : inVarjuAk q₂ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_left q₂ q₁) g) :=
        ih q₂ hq₂_lt hq₂_pos _ hker₂
      have h1 : inVarjuAk q₁ 72 (sl2ZiReduce (hq_eq ▸ dvd_mul_right q₁ q₂) g) :=
        lemma_A_4_prime_pow_ker p m hp hm (hq_eq ▸ dvd_mul_right q₁ q₂) g hker
      exact inVarjuAk_eq_of_mul hq₁_pos hq₂_pos hq_eq hcop_q h1 h2

/-! ### Appendix A (`lm_generation`, `Apoll19.tex:5105`): Uniform-Length Generation -/

/-- The subgroup $\bar\Gamma / \bar\Gamma(q) \le \mathrm{SL}_2(\mathbb{Z}[i]/(q))$ generated by
Varjú's three generators $\gamma_1, \gamma_2, \gamma_3$. -/
@[expose] def varjuGammaBar (q : ℕ) : Subgroup (SpecialLinearGroup (Fin 2) (ZiMod q)) :=
  Subgroup.closure {varjuG1 q, varjuG2 q, varjuG3 q}

lemma inVarjuAk_mul_pub {q k₁ k₂ : ℕ} {g₁ g₂ : SpecialLinearGroup (Fin 2) (ZiMod q)}
    (hg₁ : inVarjuAk q k₁ g₁) (hg₂ : inVarjuAk q k₂ g₂) :
    inVarjuAk q (k₁ + k₂) (g₁ * g₂) := by
  induction k₁ generalizing g₁ with
  | zero =>
    rw [inVarjuAk] at hg₁
    subst hg₁
    simpa using hg₂
  | succ k₁ ih =>
    rcases hg₁ with ⟨g₀, m, rest, hg₀, hrest, rfl⟩
    rw [Nat.succ_add]
    refine ⟨g₀, m, rest * g₂, hg₀, ih hrest, ?_⟩
    group

private lemma varjuGen_in_A1 (q : ℕ) :
    let gen : Fin 6 → SpecialLinearGroup (Fin 2) (ZiMod q) :=
      ![varjuG1 q, varjuG2 q, varjuG3 q, (varjuG1 q)⁻¹, (varjuG2 q)⁻¹, (varjuG3 q)⁻¹]
    ∀ i : Fin 6, inVarjuAk q 1 (gen i) := by
  intro gen i
  have h1_gamma1 : isGamma1 (varjuG1 q) := by
    refine ⟨rfl, rfl, rfl, rfl⟩
  have h2_gamma1 : isGamma1 (varjuG2 q) := by
    refine ⟨rfl, rfl, rfl, rfl⟩
  have h1inv_gamma1 : isGamma1 (varjuG1 q)⁻¹ := by
    have hinv : (varjuG1 q)⁻¹ =
        (⟨!![1, -4; 0, 1], by simp [Matrix.det_fin_two]⟩ :
          SpecialLinearGroup (Fin 2) (ZiMod q)) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
      change ((!![1, -4; 0, 1] : Matrix (Fin 2) (Fin 2) (ZiMod q)) *
          (varjuG1 q : Matrix (Fin 2) (Fin 2) (ZiMod q))) r c =
        (1 : Matrix (Fin 2) (Fin 2) (ZiMod q)) r c
      fin_cases r <;> fin_cases c <;>
        simp [varjuG1, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext
    · rfl
    · change (0 : ZMod q) = 0; rfl
    · rfl
    · change -(0 : ZMod q) = 0; simp
    · rfl
    · change (0 : ZMod q) = 0; rfl
    · rfl
    · change (0 : ZMod q) = 0; rfl
  have h2inv_gamma1 : isGamma1 (varjuG2 q)⁻¹ := by
    have hinv : (varjuG2 q)⁻¹ =
        (⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩ :
          SpecialLinearGroup (Fin 2) (ZiMod q)) := by
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      refine Subtype.ext (Matrix.ext fun r c ↦ ?_)
      change ((!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) (ZiMod q)) *
          (varjuG2 q : Matrix (Fin 2) (Fin 2) (ZiMod q))) r c =
        (1 : Matrix (Fin 2) (Fin 2) (ZiMod q)) r c
      fin_cases r <;> fin_cases c <;>
        simp [varjuG2, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext
    · rfl
    · change (0 : ZMod q) = 0; rfl
    · rfl
    · change (0 : ZMod q) = 0; rfl
    · rfl
    · change -(0 : ZMod q) = 0; simp
    · rfl
    · change (0 : ZMod q) = 0; rfl
  fin_cases i
  · exact ⟨varjuG1 q, 0, 1, h1_gamma1, rfl, by simp [gen]⟩
  · exact ⟨varjuG2 q, 0, 1, h2_gamma1, rfl, by simp [gen]⟩
  · exact ⟨1, 1, 1, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp [gen]⟩
  · exact ⟨(varjuG1 q)⁻¹, 0, 1, h1inv_gamma1, rfl, by simp [gen]⟩
  · exact ⟨(varjuG2 q)⁻¹, 0, 1, h2inv_gamma1, rfl, by simp [gen]⟩
  · exact ⟨1, -1, 1, ⟨rfl, rfl, rfl, rfl⟩, rfl, by simp [gen]⟩

private lemma sl2ZiReduce_varjuG1 {d q : ℕ} (hd : d ∣ q) :
    sl2ZiReduce hd (varjuG1 q) = varjuG1 d := by
  have h4 : ZMod.castHom hd (ZMod d) (4 : ZMod q) = 4 := map_ofNat _ 4
  ext r c
  · fin_cases r <;> fin_cases c
    · exact map_one _
    · exact congr_arg ZiMod.re (show ziModReduce hd (4 : ZiMod q) = 4 from map_ofNat _ 4)
    · exact map_zero _
    · exact map_one _
  · fin_cases r <;> fin_cases c <;> exact map_zero _

private lemma sl2ZiReduce_varjuG2 {d q : ℕ} (hd : d ∣ q) :
    sl2ZiReduce hd (varjuG2 q) = varjuG2 d := by
  ext r c
  · fin_cases r <;> fin_cases c
    · exact map_one _
    · exact map_zero _
    · exact map_one _
    · exact map_one _
  · fin_cases r <;> fin_cases c <;> exact map_zero _

/-- Appendix A (`lm_generation`, `Apoll19.tex:5105`): for every $q \ge 1$, every element
$g \in \bar\Gamma / \bar\Gamma(q)$ lies in $A_K(q)$ for the uniform constant
$K = 72 + 768^8$ independent of $q$. -/
theorem lemma_A_4_generation (q : ℕ) (hq : 1 ≤ q)
    (g : SpecialLinearGroup (Fin 2) (ZiMod q)) (hg : g ∈ varjuGammaBar q) :
    inVarjuAk q (72 + 768 ^ 8) g := by
  let gen : ∀ m : ℕ, Fin 6 → SpecialLinearGroup (Fin 2) (ZiMod m) := fun m ↦
    ![varjuG1 m, varjuG2 m, varjuG3 m, (varjuG1 m)⁻¹, (varjuG2 m)⁻¹, (varjuG3 m)⁻¹]
  let d := Nat.gcd q (2 ^ 8 * 3)
  have hd_dvd : d ∣ q := Nat.gcd_dvd_left q (2 ^ 8 * 3)
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left _ hq
  have hd_le : d ≤ 768 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right q (2 ^ 8 * 3))
  have hg_red : sl2ZiReduce hd_dvd g ∈ varjuGammaBar d := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · rw [sl2ZiReduce_varjuG1 hd_dvd]
        exact Subgroup.subset_closure (Or.inl rfl)
      · rw [sl2ZiReduce_varjuG2 hd_dvd]
        exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
      · rw [sl2ZiReduce_varjuG3 hd_dvd]
        exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
    | one => rw [map_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact inv_mem hx
  -- Every element of `varjuGammaBar d` is a word of length ≤ Fintype.card (SL_2 (ZiMod d)).
  have : NeZero d := ⟨by omega⟩
  let eZi : ZiMod d ≃ ZMod d × ZMod d :=
    { toFun := fun x ↦ (x.re, x.im)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let _ : Fintype (ZiMod d) := Fintype.ofEquiv (ZMod d × ZMod d) eZi.symm
  let G := SpecialLinearGroup (Fin 2) (ZiMod d)
  let _ : Fintype G := Subtype.fintype _
  let reach : ℕ → Finset G := Nat.rec {1} (fun _ s ↦
    s ∪ (Finset.univ : Finset (Fin 6)).biUnion (fun i ↦ s.image (fun x ↦ gen d i * x)))
  have hreach_zero : reach 0 = {1} := rfl
  have hreach_succ : ∀ n, reach (n + 1) =
      reach n ∪ (Finset.univ : Finset (Fin 6)).biUnion
        (fun i ↦ (reach n).image (fun x ↦ gen d i * x)) := fun _ ↦ rfl
  have hreach_mono : ∀ n, reach n ⊆ reach (n + 1) := fun n ↦ by
    rw [hreach_succ]; exact Finset.subset_union_left
  have hreach_word : ∀ n, ∀ x ∈ reach n,
      ∃ w : List (Fin 6), w.length ≤ n ∧ (w.map (gen d)).prod = x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [hreach_zero, Finset.mem_singleton] at hx
      exact ⟨[], by simp, by simp [hx]⟩
    | succ n ih =>
      intro x hx
      rw [hreach_succ, Finset.mem_union] at hx
      rcases hx with hx | hx
      · obtain ⟨w, hw_len, hw_prod⟩ := ih x hx
        exact ⟨w, hw_len.trans (Nat.le_succ n), hw_prod⟩
      · rcases Finset.mem_biUnion.mp hx with ⟨i, _, hi⟩
        rcases Finset.mem_image.mp hi with ⟨y, hy, rfl⟩
        obtain ⟨w, hw_len, hw_prod⟩ := ih y hy
        exact ⟨i :: w, by simpa using Nat.succ_le_succ hw_len, by simp [hw_prod]⟩
  have hstab : ∃ n ≤ Fintype.card G, reach n = reach (n + 1) := by
    open Classical in
    by_contra hno
    push Not at hno
    have hcard_ge : ∀ n ≤ Fintype.card G + 1, n + 1 ≤ (reach n).card := by
      intro n
      induction n with
      | zero => intro _; simp [reach]
      | succ n ih =>
        intro hn
        have hlt : reach n ⊂ reach (n + 1) :=
          ssubset_iff_subset_ne.mpr ⟨hreach_mono n, hno n (by omega)⟩
        have hlt_card := Finset.card_lt_card hlt
        have ih' := ih (by omega)
        omega
    have hbig := hcard_ge (Fintype.card G + 1) le_rfl
    have hle := Finset.card_le_univ (reach (Fintype.card G + 1))
    omega
  obtain ⟨N, hN_le, hN_eq⟩ := hstab
  have hN_mul_gen : ∀ i : Fin 6, ∀ x ∈ reach N, gen d i * x ∈ reach N := by
    intro i x hx
    rw [hN_eq]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)
  have hN_one : (1 : G) ∈ reach N := by
    have h0 : ∀ n, (1 : G) ∈ reach n := by
      intro n
      induction n with
      | zero => simp [reach]
      | succ n ih => exact hreach_mono n ih
    exact h0 N
  have hN_mul_word : ∀ (w : List (Fin 6)) {y : G}, y ∈ reach N →
      (w.map (gen d)).prod * y ∈ reach N := by
    intro w
    induction w with
    | nil => intro y hy; simpa using hy
    | cons i w ih =>
      intro y hy
      simp only [List.map_cons, List.prod_cons, mul_assoc]
      exact hN_mul_gen i _ (ih hy)
  have hN_mul : ∀ {x y : G}, x ∈ reach N → y ∈ reach N → x * y ∈ reach N := by
    intro x y hx hy
    obtain ⟨w, _, rfl⟩ := hreach_word N x hx
    exact hN_mul_word w hy
  have hN_inv : ∀ {x : G}, x ∈ reach N → x⁻¹ ∈ reach N := by
    intro x hx
    have hpow : ∀ k : ℕ, x ^ k ∈ reach N := by
      intro k
      induction k with
      | zero => simpa using hN_one
      | succ k ih => rw [pow_succ]; exact hN_mul ih hx
    have hord := orderOf_pos x
    have hinv_eq : x⁻¹ = x ^ (orderOf x - 1) := by
      rw [← mul_eq_one_iff_inv_eq]
      rw [← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
    rw [hinv_eq]
    exact hpow _
  have hreach_all : ∀ x ∈ varjuGammaBar d, x ∈ reach N := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · simpa [gen] using hN_mul_gen 0 1 hN_one
      · simpa [gen] using hN_mul_gen 1 1 hN_one
      · simpa [gen] using hN_mul_gen 2 1 hN_one
    | one => exact hN_one
    | mul x y _ _ hx hy => exact hN_mul hx hy
    | inv x _ hx => exact hN_inv hx
  have hg_reach : sl2ZiReduce hd_dvd g ∈ reach N := hreach_all _ hg_red
  obtain ⟨w, hw_len, hw_prod⟩ := hreach_word N _ hg_reach
  have hcard_G : Fintype.card G ≤ 768 ^ 8 := by
    have hinj : Function.Injective (Subtype.val : G → Matrix (Fin 2) (Fin 2) (ZiMod d)) :=
      Subtype.val_injective
    have hle_mat : Fintype.card G ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZiMod d)) :=
      Fintype.card_le_of_injective _ hinj
    have hcard_zi : Fintype.card (ZiMod d) = d * d := by
      rw [Fintype.card_congr eZi, Fintype.card_prod, ZMod.card]
    have hcard_mat : Fintype.card (Matrix (Fin 2) (Fin 2) (ZiMod d)) = (d * d) ^ 4 := by
      change Fintype.card (Fin 2 → Fin 2 → ZiMod d) = (d * d) ^ 4
      simp only [Fintype.card_fun, Fintype.card_fin, hcard_zi]
      ring
    rw [hcard_mat] at hle_mat
    have hd8 : (d * d) ^ 4 ≤ 768 ^ 8 := by
      have : (d * d) ^ 4 = d ^ 8 := by ring
      rw [this]
      exact Nat.pow_le_pow_left hd_le 8
    exact hle_mat.trans hd8
  have hw_le_768 : w.length ≤ 768 ^ 8 := hw_len.trans (hN_le.trans hcard_G)
  let wq := (w.map (gen q)).prod
  have hw_ak_all : ∀ l : List (Fin 6), inVarjuAk q l.length (l.map (gen q)).prod := by
    intro l
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil]
      rfl
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm l.length 1]
      exact inVarjuAk_mul_pub (varjuGen_in_A1 q i) ih
  have hwq_ak : inVarjuAk q w.length wq := hw_ak_all w
  have hwq_ak_bound : inVarjuAk q (768 ^ 8) wq := inVarjuAk_mono_pub hw_le_768 hwq_ak
  have hwq_red : sl2ZiReduce hd_dvd wq = (w.map (gen d)).prod := by
    dsimp only [wq]
    rw [map_list_prod]
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    match i with
    | 0 => exact sl2ZiReduce_varjuG1 hd_dvd
    | 1 => exact sl2ZiReduce_varjuG2 hd_dvd
    | 2 => exact sl2ZiReduce_varjuG3 hd_dvd
    | 3 =>
      change sl2ZiReduce hd_dvd (varjuG1 q)⁻¹ = (varjuG1 d)⁻¹
      rw [map_inv, sl2ZiReduce_varjuG1 hd_dvd]
    | 4 =>
      change sl2ZiReduce hd_dvd (varjuG2 q)⁻¹ = (varjuG2 d)⁻¹
      rw [map_inv, sl2ZiReduce_varjuG2 hd_dvd]
    | 5 =>
      change sl2ZiReduce hd_dvd (varjuG3 q)⁻¹ = (varjuG3 d)⁻¹
      rw [map_inv, sl2ZiReduce_varjuG3 hd_dvd]
  have hker : sl2ZiReduce hd_dvd (g * wq⁻¹) = 1 := by
    rw [map_mul, map_inv, hwq_red, hw_prod, mul_inv_cancel]
  have hker_ak : inVarjuAk q 72 (g * wq⁻¹) := lemma_A_4_full_ker q hq (g * wq⁻¹) hker
  have hg_eq : g = (g * wq⁻¹) * wq := by group
  rw [hg_eq]
  exact inVarjuAk_mul_pub hker_ak hwq_ak_bound

end Papers.arxiv_1205_4416
