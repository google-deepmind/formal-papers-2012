/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeriesOdd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even-Modulus & 2-Adic Local Densities for the Apollonian Singular Series

Extends `ApollonianSingularSeriesOdd` to **all moduli `q ≥ 1`** (even and odd), including
powers of `2`:
- `varjuGammaBarCRTEquivAll`: unconditional Chinese Remainder Theorem equivalence
  `varjuGammaBar (q₁ * q₂) ≃ varjuGammaBar q₁ × varjuGammaBar q₂` for **all** coprime
  `q₁, q₂ ≥ 1` (using unipotency of all three generators `γ₁, γ₂, γ₃`),
- `apollonianSpinToSO_curv_modEq_four`: for **every** `q ≥ 1` (even or odd),
  `(apollonianSpinToSO g *ᵥ v₀) i mod q` depends only on `sl2GaussianMod (4 * q) g`,
- `apollonianSpinPhaseFull` and `apollonianLocalDensityFull`: canonical full-modulus local
  density agreeing with `apollonianLocalDensity` for all odd `q` and multiplicative across
  every coprime pair `(q₁, q₂)` with `Odd q₂`,
- `isGamma1_mem_varjuGammaBar_pow_two` & `sl2ZiProj_ker_mem_varjuGammaBar_pow_two`:
  every element of `ker(SL₂(ZiMod (2^m)) → SL₂(ZiMod (2^8)))` (`m ≥ 8`) lies in
  `varjuGammaBar (2^m)` via a 5-factor Bruhat factorization in `⟨γ₁, γ₂⟩`, and
- `apollonianLocalDensityFull_pow_two_eq_zero`: unconditional vanishing of
  `apollonianLocalDensityFull v₀ i n (2 ^ k) = 0` for every `k ≥ 12` and every primitive
  Descartes quadruple `v₀`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-! ### 1. Universal CRT Splitting for `varjuGammaBar` (All Coprime Moduli) -/

private lemma varjuG1_nilp (q : ℕ) :
    ((varjuG1 q).val - 1) * ((varjuG1 q).val - 1) = 0 := by
  ext r c
  · fin_cases r <;> fin_cases c <;>
      simp [varjuG1, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases r <;> fin_cases c <;>
      simp [varjuG1, Matrix.mul_apply, Fin.sum_univ_two]

private lemma varjuG2_nilp (q : ℕ) :
    ((varjuG2 q).val - 1) * ((varjuG2 q).val - 1) = 0 := by
  ext r c
  · fin_cases r <;> fin_cases c <;>
      simp [varjuG2, Matrix.mul_apply, Fin.sum_univ_two]
  · fin_cases r <;> fin_cases c <;>
      simp [varjuG2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma unip_zpow_eq {q : ℕ} (g : SpecialLinearGroup (Fin 2) (ZiMod q))
    (hnil : (g.val - 1) * (g.val - 1) = 0) (m : ℤ) :
    (g ^ m).val = 1 + (m : ZiMod q) • (g.val - 1) := by
  let N := g.val - 1
  have hN2 : N * N = 0 := hnil
  have hg : g.val = 1 + N := by simp [N]
  have hinv_eq : (g⁻¹).val = 1 - N := by
    have hmul : (1 - N) * g.val = 1 := by
      rw [hg]
      calc (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
        _ = 1 := by rw [hN2, sub_zero]
    calc (g⁻¹).val = 1 * (g⁻¹).val := by rw [Matrix.one_mul]
      _ = ((1 - N) * g.val) * (g⁻¹).val := by rw [hmul]
      _ = (1 - N) * (g.val * (g⁻¹).val) := by rw [Matrix.mul_assoc]
      _ = (1 - N) * (g * g⁻¹).val := rfl
      _ = 1 - N := by rw [mul_inv_cancel]; exact Matrix.mul_one _
  have hnat : ∀ k : ℕ, (g ^ k).val = 1 + (k : ZiMod q) • N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      change (g ^ k).val * g.val = 1 + ((k + 1 : ℕ) : ZiMod q) • N
      rw [ih, hg]
      calc (1 + (k : ZiMod q) • N) * (1 + N)
          = 1 + (k : ZiMod q) • N + N + (k : ZiMod q) • (N * N) := by
            simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc]
            abel
        _ = 1 + ((k : ZiMod q) + 1) • N := by
            rw [hN2, smul_zero, add_zero, add_smul, one_smul, add_assoc]
        _ = 1 + ((k + 1 : ℕ) : ZiMod q) • N := by push_cast; rfl
  have hneg : ∀ k : ℕ, (g⁻¹ ^ k).val = 1 + (-(k : ZiMod q)) • N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      change (g⁻¹ ^ k).val * (g⁻¹).val = 1 + (-((k + 1 : ℕ) : ZiMod q)) • N
      rw [ih, hinv_eq]
      calc (1 + (-(k : ZiMod q)) • N) * (1 - N)
          = 1 + (-(k : ZiMod q)) • N - N - (-(k : ZiMod q)) • (N * N) := by
            simp only [mul_sub, add_mul, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc]
            abel
        _ = 1 + (-((k : ZiMod q) + 1)) • N := by
            rw [hN2, smul_zero, sub_zero, neg_add, add_smul, neg_smul, neg_smul, one_smul,
              sub_eq_add_neg, add_assoc]
        _ = 1 + (-((k + 1 : ℕ) : ZiMod q)) • N := by push_cast; rfl
  cases m with
  | ofNat k =>
    simpa [Int.cast_natCast] using hnat k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    simpa [Int.cast_negSucc] using hneg (k + 1)

private lemma sl2ZiReduce_unip_zpow_zero {d q : ℕ} (hd : d ∣ q)
    (g : SpecialLinearGroup (Fin 2) (ZiMod q)) (hnil : (g.val - 1) * (g.val - 1) = 0)
    (m : ℤ) (hm : (d : ℤ) ∣ m) :
    sl2ZiReduce hd (g ^ m) = 1 := by
  have hm0 : (m : ZiMod d) = 0 := by
    ext
    · simp only [ZiMod.intCast_re, ZiMod.zero_re]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m d).mpr hm
    · simp
  apply SpecialLinearGroup.ext
  intro r c
  change ziModReduce hd ((g ^ m).val r c) = (1 : Matrix (Fin 2) (Fin 2) (ZiMod d)) r c
  rw [unip_zpow_eq g hnil m]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_intCast,
    hm0, zero_mul, add_zero]
  by_cases hrc : r = c
  · subst hrc; simp
  · simp [hrc]

private lemma sl2ZiReduce_unip_zpow_one {d q : ℕ} (hd : d ∣ q)
    (g : SpecialLinearGroup (Fin 2) (ZiMod q)) (hnil : (g.val - 1) * (g.val - 1) = 0)
    (m : ℤ) (hm : (d : ℤ) ∣ m - 1) :
    sl2ZiReduce hd (g ^ m) = sl2ZiReduce hd g := by
  have hm1 : (m : ZiMod d) = 1 := by
    ext
    · simp only [ZiMod.intCast_re, ZiMod.one_re]
      have h0 : ((m - 1 : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (m - 1) d).mpr hm
      push_cast at h0
      exact sub_eq_zero.mp h0
    · simp
  apply SpecialLinearGroup.ext
  intro r c
  change ziModReduce hd ((g ^ m).val r c) = ziModReduce hd (g.val r c)
  rw [unip_zpow_eq g hnil m]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_add,
    map_mul, map_sub, map_intCast, hm1, one_mul, add_sub_cancel]

private lemma sl2ZiCRTEquiv_apply_fst {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂))) :
    (sl2ZiCRTEquiv hcop g).1 = sl2ZiReduce (dvd_mul_right q₁ q₂) g := rfl

private lemma sl2ZiCRTEquiv_apply_snd {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (g : SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂))) :
    (sl2ZiCRTEquiv hcop g).2 = sl2ZiReduce (dvd_mul_left q₂ q₁) g := rfl

private lemma sl2ZiCRTEquiv_symm_one_right_mem {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    {g₂ : SpecialLinearGroup (Fin 2) (ZiMod q₂)} (hg₂ : g₂ ∈ varjuGammaBar q₂) :
    (sl2ZiCRTEquiv hcop).symm (1, g₂) ∈ varjuGammaBar (q₁ * q₂) := by
  have hbez : (1 : ℤ) = (q₁ : ℤ) * Nat.gcdA q₁ q₂ + (q₂ : ℤ) * Nat.gcdB q₁ q₂ := by
    have h := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop] at h
    exact_mod_cast h
  let m : ℤ := (q₁ : ℤ) * Nat.gcdA q₁ q₂
  have hm1 : (q₁ : ℤ) ∣ m := dvd_mul_right _ _
  have hm2 : (q₂ : ℤ) ∣ m - 1 := ⟨-Nat.gcdB q₁ q₂, by dsimp only [m]; linarith⟩
  let φ : SpecialLinearGroup (Fin 2) (ZiMod q₂) →*
      SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂)) :=
    { toFun := fun x ↦ (sl2ZiCRTEquiv hcop).symm (1, x)
      map_one' := by
        apply (sl2ZiCRTEquiv hcop).injective
        rw [(sl2ZiCRTEquiv hcop).apply_symm_apply]
        exact Prod.ext (by rw [sl2ZiCRTEquiv_apply_fst, map_one])
          (by rw [sl2ZiCRTEquiv_apply_snd, map_one])
      map_mul' := fun x y ↦ by
        apply (sl2ZiCRTEquiv hcop).injective
        rw [(sl2ZiCRTEquiv hcop).apply_symm_apply]
        have hx := (sl2ZiCRTEquiv hcop).apply_symm_apply (1, x)
        have hy := (sl2ZiCRTEquiv hcop).apply_symm_apply (1, y)
        apply Prod.ext
        · rw [sl2ZiCRTEquiv_apply_fst hcop, map_mul, ← sl2ZiCRTEquiv_apply_fst hcop,
            ← sl2ZiCRTEquiv_apply_fst hcop, congr_arg Prod.fst hx, congr_arg Prod.fst hy, one_mul]
        · rw [sl2ZiCRTEquiv_apply_snd hcop, map_mul, ← sl2ZiCRTEquiv_apply_snd hcop,
            ← sl2ZiCRTEquiv_apply_snd hcop, congr_arg Prod.snd hx, congr_arg Prod.snd hy] }
  have hle : varjuGammaBar q₂ ≤ (varjuGammaBar (q₁ * q₂)).comap φ := by
    dsimp only [varjuGammaBar]
    rw [Subgroup.closure_le]
    intro x hx
    change (sl2ZiCRTEquiv hcop).symm (1, x) ∈ varjuGammaBar (q₁ * q₂)
    rcases hx with rfl | rfl | rfl
    · have heq : (sl2ZiCRTEquiv hcop).symm (1, varjuG1 q₂) = varjuG1 (q₁ * q₂) ^ m := by
        apply (sl2ZiCRTEquiv hcop).injective
        rw [(sl2ZiCRTEquiv hcop).apply_symm_apply]
        apply Prod.ext
        · exact (sl2ZiReduce_unip_zpow_zero (dvd_mul_right q₁ q₂) (varjuG1 (q₁ * q₂))
            (varjuG1_nilp _) m hm1).symm
        · rw [show (sl2ZiCRTEquiv hcop (varjuG1 (q₁ * q₂) ^ m)).2 =
              sl2ZiReduce (dvd_mul_left q₂ q₁) (varjuG1 (q₁ * q₂) ^ m) from rfl,
            sl2ZiReduce_unip_zpow_one (dvd_mul_left q₂ q₁) (varjuG1 (q₁ * q₂))
              (varjuG1_nilp _) m hm2]
          ext r c
          · fin_cases r <;> fin_cases c
            · exact (map_one _).symm
            · exact (congr_arg ZiMod.re (show ziModReduce (dvd_mul_left q₂ q₁)
                (4 : ZiMod (q₁ * q₂)) = 4 from map_ofNat _ 4)).symm
            · exact (map_zero _).symm
            · exact (map_one _).symm
          · fin_cases r <;> fin_cases c <;> exact (map_zero _).symm
      rw [heq]
      exact (varjuGammaBar (q₁ * q₂)).zpow_mem (Subgroup.subset_closure (Or.inl rfl)) m
    · have heq : (sl2ZiCRTEquiv hcop).symm (1, varjuG2 q₂) = varjuG2 (q₁ * q₂) ^ m := by
        apply (sl2ZiCRTEquiv hcop).injective
        rw [(sl2ZiCRTEquiv hcop).apply_symm_apply]
        apply Prod.ext
        · exact (sl2ZiReduce_unip_zpow_zero (dvd_mul_right q₁ q₂) (varjuG2 (q₁ * q₂))
            (varjuG2_nilp _) m hm1).symm
        · rw [show (sl2ZiCRTEquiv hcop (varjuG2 (q₁ * q₂) ^ m)).2 =
              sl2ZiReduce (dvd_mul_left q₂ q₁) (varjuG2 (q₁ * q₂) ^ m) from rfl,
            sl2ZiReduce_unip_zpow_one (dvd_mul_left q₂ q₁) (varjuG2 (q₁ * q₂))
              (varjuG2_nilp _) m hm2]
          ext r c
          · fin_cases r <;> fin_cases c
            · exact (map_one _).symm
            · exact (map_zero _).symm
            · exact (map_one _).symm
            · exact (map_one _).symm
          · fin_cases r <;> fin_cases c <;> exact (map_zero _).symm
      rw [heq]
      exact (varjuGammaBar (q₁ * q₂)).zpow_mem
        (Subgroup.subset_closure (Or.inr (Or.inl rfl))) m
    · have heq : (sl2ZiCRTEquiv hcop).symm (1, varjuG3 q₂) = varjuG3 (q₁ * q₂) ^ m := by
        apply (sl2ZiCRTEquiv hcop).injective
        rw [(sl2ZiCRTEquiv hcop).apply_symm_apply]
        apply Prod.ext
        · exact (sl2ZiReduce_unip_zpow_zero (dvd_mul_right q₁ q₂) (varjuG3 (q₁ * q₂))
            (varjuG3_nilp _) m hm1).symm
        · rw [show (sl2ZiCRTEquiv hcop (varjuG3 (q₁ * q₂) ^ m)).2 =
              sl2ZiReduce (dvd_mul_left q₂ q₁) (varjuG3 (q₁ * q₂) ^ m) from rfl,
            sl2ZiReduce_unip_zpow_one (dvd_mul_left q₂ q₁) (varjuG3 (q₁ * q₂))
              (varjuG3_nilp _) m hm2,
            sl2ZiReduce_varjuG3]
      rw [heq]
      exact (varjuGammaBar (q₁ * q₂)).zpow_mem
        (Subgroup.subset_closure (Or.inr (Or.inr rfl))) m
  exact hle hg₂

lemma sl2ZiCRTEquiv_symm_mem_varjuGammaBar_all {q₁ q₂ : ℕ}
    (hcop : Nat.Coprime q₁ q₂) (p : varjuGammaBar q₁ × varjuGammaBar q₂) :
    (sl2ZiCRTEquiv hcop).symm (p.1.val, p.2.val) ∈ varjuGammaBar (q₁ * q₂) := by
  obtain ⟨h₁, hh₁_mem, hh₁_red⟩ := exists_lift_varjuGammaBar (dvd_mul_right q₁ q₂) p.1.property
  have h₂_mem : sl2ZiReduce (dvd_mul_left q₂ q₁) h₁ ∈ varjuGammaBar q₂ :=
    sl2ZiReduce_mem_varjuGammaBar (dvd_mul_left q₂ q₁) hh₁_mem
  let d₂ : SpecialLinearGroup (Fin 2) (ZiMod q₂) :=
    p.2.val * (sl2ZiReduce (dvd_mul_left q₂ q₁) h₁)⁻¹
  have hd₂_mem : d₂ ∈ varjuGammaBar q₂ :=
    (varjuGammaBar q₂).mul_mem p.2.property ((varjuGammaBar q₂).inv_mem h₂_mem)
  have hl_mem : (sl2ZiCRTEquiv hcop).symm (1, d₂) ∈ varjuGammaBar (q₁ * q₂) :=
    sl2ZiCRTEquiv_symm_one_right_mem hcop hd₂_mem
  have heq : (sl2ZiCRTEquiv hcop).symm (p.1.val, p.2.val) =
      (sl2ZiCRTEquiv hcop).symm (1, d₂) * h₁ := by
    apply (sl2ZiCRTEquiv hcop).injective
    rw [(sl2ZiCRTEquiv hcop).apply_symm_apply]
    have hl := (sl2ZiCRTEquiv hcop).apply_symm_apply (1, d₂)
    apply Prod.ext
    · rw [sl2ZiCRTEquiv_apply_fst hcop, map_mul, ← sl2ZiCRTEquiv_apply_fst hcop,
        congr_arg Prod.fst hl, one_mul, hh₁_red]
    · rw [sl2ZiCRTEquiv_apply_snd hcop, map_mul, ← sl2ZiCRTEquiv_apply_snd hcop,
        congr_arg Prod.snd hl]
      exact (inv_mul_cancel_right p.2.val _).symm
  rw [heq]
  exact (varjuGammaBar (q₁ * q₂)).mul_mem hl_mem hh₁_mem

/-- **Universal CRT Equivalence for `varjuGammaBar`**: for **every** coprime pair `q₁, q₂ : ℕ`
(even or odd), `varjuGammaBar (q₁ * q₂) ≃ varjuGammaBar q₁ × varjuGammaBar q₂`. -/
@[expose] def varjuGammaBarCRTEquivAll {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    varjuGammaBar (q₁ * q₂) ≃ varjuGammaBar q₁ × varjuGammaBar q₂ where
  toFun g :=
    (⟨sl2ZiReduce (dvd_mul_right q₁ q₂) g.val,
        sl2ZiReduce_mem_varjuGammaBar (dvd_mul_right q₁ q₂) g.property⟩,
     ⟨sl2ZiReduce (dvd_mul_left q₂ q₁) g.val,
        sl2ZiReduce_mem_varjuGammaBar (dvd_mul_left q₂ q₁) g.property⟩)
  invFun p :=
    ⟨(sl2ZiCRTEquiv hcop).symm (p.1.val, p.2.val),
      sl2ZiCRTEquiv_symm_mem_varjuGammaBar_all hcop p⟩
  left_inv g := by
    apply Subtype.ext
    exact (sl2ZiCRTEquiv hcop).left_inv g.val
  right_inv p := by
    have hr := (sl2ZiCRTEquiv hcop).right_inv (p.1.val, p.2.val)
    exact Prod.ext (Subtype.ext (congr_arg Prod.fst hr)) (Subtype.ext (congr_arg Prod.snd hr))

/-! ### 2. Full-Modulus Phase & Local Density (`apollonianLocalDensityFull`) -/

/-- **All-Modulus Spin-to-SO Congruence**: for **every** modulus `q : ℕ` (even or odd) and any
`g₁, g₂ ∈ apollonianSpinGroup` with the same image modulo `4 * q`,
`apollonianSpinToSO g₁ i j ≡ apollonianSpinToSO g₂ i j [ZMOD q]`. -/
theorem apollonianSpinToSO_modEq_four (q : ℕ) (g₁ g₂ : apollonianSpinGroup)
    (hmod : sl2GaussianMod (4 * q) g₁.val = sl2GaussianMod (4 * q) g₂.val) (i j : Fin 4) :
    apollonianSpinToSO g₁ i j ≡ apollonianSpinToSO g₂ i j [ZMOD q] := by
  let φ := gaussianToZiMod (4 * q)
  let u₁ := varjuConjU * g₁.val.val * varjuConjUInv
  let u₂ := varjuConjU * g₂.val.val * varjuConjUInv
  have hg_map : g₁.val.val.map φ = g₂.val.val.map φ := congr_arg Subtype.val hmod
  have hu_map : u₁.map φ = u₂.map φ := by
    dsimp only [u₁, u₂]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hg_map]
  have hu_re : ∀ r c : Fin 2, ((u₁ r c).re : ZMod (4 * q)) = ((u₂ r c).re : ZMod (4 * q)) :=
    fun r c ↦ congr_arg ZiMod.re (congr_fun (congr_fun hu_map r) c)
  have hu_im : ∀ r c : Fin 2, ((u₁ r c).im : ZMod (4 * q)) = ((u₂ r c).im : ZMod (4 * q)) :=
    fun r c ↦ congr_arg ZiMod.im (congr_fun (congr_fun hu_map r) c)
  have h0mod : ∀ r c : Fin 4,
      ((spinIota0Int u₁ r c : ℤ) : ZMod (4 * q)) = ((spinIota0Int u₂ r c : ℤ) : ZMod (4 * q)) := by
    intro r c
    fin_cases r <;> fin_cases c <;>
      simp only [spinIota0Int, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      push_cast <;>
      simp only [hu_re, hu_im]
  have h4mod : spinIota4Int g₁.val.val i j ≡ spinIota4Int g₂.val.val i j [ZMOD (4 * q : ℕ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [spinIota4Int, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 1
    exact h0mod l k
  have h4eq1 : 4 * apollonianSpinToSO g₁ i j = spinIota4Int g₁.val.val i j :=
    congr_fun (congr_fun (four_smul_apollonianSpinToSO g₁) i) j
  have h4eq2 : 4 * apollonianSpinToSO g₂ i j = spinIota4Int g₂.val.val i j :=
    congr_fun (congr_fun (four_smul_apollonianSpinToSO g₂) i) j
  rw [← h4eq1, ← h4eq2, Int.modEq_iff_dvd] at h4mod
  rw [Int.modEq_iff_dvd]
  have hdvd : (4 : ℤ) * (q : ℤ) ∣ 4 * (apollonianSpinToSO g₂ i j - apollonianSpinToSO g₁ i j) := by
    simpa [Nat.cast_mul, mul_sub] using h4mod
  exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd

/-- **All-Modulus Curvature Congruence**: for **every** `q : ℕ` (even or odd) and any
`g₁, g₂ ∈ apollonianSpinGroup` agreeing modulo `4 * q`,
`(apollonianSpinToSO g₁ *ᵥ v₀) i ≡ (apollonianSpinToSO g₂ *ᵥ v₀) i [ZMOD q]`. -/
theorem apollonianSpinToSO_curv_modEq_four (q : ℕ) (v₀ : Fin 4 → ℤ)
    (g₁ g₂ : apollonianSpinGroup)
    (hmod : sl2GaussianMod (4 * q) g₁.val = sl2GaussianMod (4 * q) g₂.val) (i : Fin 4) :
    (apollonianSpinToSO g₁ *ᵥ v₀) i ≡ (apollonianSpinToSO g₂ *ᵥ v₀) i [ZMOD q] := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  refine ((((apollonianSpinToSO_modEq_four q g₁ g₂ hmod i 0).mul_right _).add
    ((apollonianSpinToSO_modEq_four q g₁ g₂ hmod i 1).mul_right _)).add
    ((apollonianSpinToSO_modEq_four q g₁ g₂ hmod i 2).mul_right _)).add
    ((apollonianSpinToSO_modEq_four q g₁ g₂ hmod i 3).mul_right _)

/-- Canonical all-modulus curvature phase function on `varjuGammaBar (4 * q)`: evaluates
coordinate `i` of `apollonianSpinToSO` on a chosen lift in `apollonianSpinGroup`. By
`apollonianSpinToSO_curv_modEq_four`, its residue mod `q` is independent of the chosen lift
for **every** `q ≥ 1` (even or odd). -/
@[expose] noncomputable def apollonianSpinPhaseFull (v₀ : Fin 4 → ℤ) (i : Fin 4) (q : ℕ)
    (γ₀ : varjuGammaBar (4 * q)) : ℤ :=
  (apollonianSpinToSO (apollonianSpinMod_surjective (4 * q) γ₀).choose *ᵥ v₀) i

theorem apollonianSpinToSO_curv_modEq_phaseFull (v₀ : Fin 4 → ℤ) (i : Fin 4) (q : ℕ)
    (g : apollonianSpinGroup) :
    (apollonianSpinToSO g *ᵥ v₀) i ≡
      apollonianSpinPhaseFull v₀ i q (apollonianSpinMod (4 * q) g) [ZMOD q] := by
  let g₀ := (apollonianSpinMod_surjective (4 * q) (apollonianSpinMod (4 * q) g)).choose
  have hg₀ : apollonianSpinMod (4 * q) g₀ = apollonianSpinMod (4 * q) g :=
    (apollonianSpinMod_surjective (4 * q) (apollonianSpinMod (4 * q) g)).choose_spec
  exact apollonianSpinToSO_curv_modEq_four q v₀ g g₀ (congr_arg Subtype.val hg₀).symm i

/-- Canonical all-modulus Apollonian local modular density at modulus `q` (even or odd),
defined by averaging `ramanujanSum q (apollonianSpinPhaseFull v₀ i q γ - n)` over
`varjuGammaBar (4 * q)`. -/
@[expose] noncomputable def apollonianLocalDensityFull (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (q : ℕ) [Fintype (varjuGammaBar (4 * q))] : ℂ :=
  localModularDensity (fun _ ↦ (Finset.univ : Finset (varjuGammaBar (4 * q))))
    (fun _ g ↦ apollonianSpinPhaseFull v₀ i q g - n) q

/-- Instance-free all-modulus Apollonian local modular density at modulus `q` (returning `0` at
`q = 0` and `apollonianLocalDensityFull` with the canonical `Fintype` instance for `q ≥ 1`). -/
@[expose] noncomputable def apollonianLocalDensityFull0 (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (q : ℕ) : ℂ :=
  if h : q = 0 then 0
  else
    haveI : NeZero (4 * q) := ⟨by omega⟩
    haveI : Finite (varjuGammaBar (4 * q)) := finite_varjuGammaBar_of_neZero (4 * q)
    @apollonianLocalDensityFull v₀ i n q (Fintype.ofFinite _)

/-- For any nonzero modulus `q` and any `Fintype (varjuGammaBar (4 * q))` instance,
`apollonianLocalDensityFull0` agrees with `apollonianLocalDensityFull`. -/
theorem apollonianLocalDensityFull0_eq (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    {q : ℕ} (hq : q ≠ 0) [inst : Fintype (varjuGammaBar (4 * q))] :
    apollonianLocalDensityFull0 v₀ i n q = apollonianLocalDensityFull v₀ i n q := by
  unfold apollonianLocalDensityFull0
  simp only [hq, ↓reduceDIte]
  congr 1
  exact Subsingleton.elim _ _

private lemma sl2GaussianMod_reduce_even {d q : ℕ} (hd : d ∣ q)
    (g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :
    sl2ZiReduce hd (sl2GaussianMod q g) = sl2GaussianMod d g := by
  ext r c
  · simp only [sl2ZiReduce, ziModReduce, sl2GaussianMod, gaussianToZiMod,
      SpecialLinearGroup.map_apply_coe, Matrix.map_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, map_intCast]
  · simp only [sl2ZiReduce, ziModReduce, sl2GaussianMod, gaussianToZiMod,
      SpecialLinearGroup.map_apply_coe, Matrix.map_apply, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, map_intCast]

private lemma finite_varjuGammaBar (m : ℕ) [NeZero m] : Finite (varjuGammaBar m) := by
  have h1 : Finite (ZiMod m) :=
    Finite.of_equiv (ZMod m × ZMod m)
      { toFun := fun p ↦ ⟨p.1, p.2⟩
        invFun := fun z ↦ (z.re, z.im)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h2 : Finite (Matrix (Fin 2) (Fin 2) (ZiMod m)) := Pi.finite
  have h3 : Finite (SpecialLinearGroup (Fin 2) (ZiMod m)) :=
    Finite.of_injective (fun g : SpecialLinearGroup (Fin 2) (ZiMod m) ↦ g.val)
      (fun _ _ h ↦ Subtype.ext h)
  exact Subtype.finite

private lemma apollonianSpinMod_cast {m n : ℕ} (h : m = n) (g : apollonianSpinGroup) :
    Equiv.cast (congrArg (fun k ↦ (varjuGammaBar k : Type)) h) (apollonianSpinMod m g) =
      apollonianSpinMod n g := by
  subst h; rfl

/-- For every odd modulus `q ≥ 1`,
`apollonianLocalDensityFull v₀ i n q = apollonianLocalDensity v₀ i n q`. -/
theorem apollonianLocalDensityFull_eq_odd (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    {q : ℕ} (hq : 1 ≤ q) (hq_odd : Odd q)
    [Fintype (varjuGammaBar (4 * q))] [Fintype (varjuGammaBar q)] :
    apollonianLocalDensityFull v₀ i n q = apollonianLocalDensity v₀ i n q := by
  classical
  have : Finite (varjuGammaBar 4) := finite_varjuGammaBar 4
  let _ : Fintype (varjuGammaBar 4) := Fintype.ofFinite (varjuGammaBar 4)
  have hcop : Nat.Coprime 4 q := (Nat.coprime_two_right.mpr hq_odd).symm.pow_left 2
  let e := varjuGammaBarCRTEquivAll hcop
  have hphase : ∀ g : varjuGammaBar (4 * q),
      ramanujanSum q (apollonianSpinPhaseFull v₀ i q g - n) =
        ramanujanSum q (apollonianSpinPhase v₀ i q (e g).2 - n) := by
    intro g
    refine ramanujanSum_modEq hq ?_
    have hmod : apollonianSpinPhaseFull v₀ i q g ≡
        apollonianSpinPhase v₀ i q (e g).2 [ZMOD q] := by
      let lift := (apollonianSpinMod_surjective (4 * q) g).choose
      have hlift : apollonianSpinMod (4 * q) lift = g :=
        (apollonianSpinMod_surjective (4 * q) g).choose_spec
      have hred : apollonianSpinMod q lift = (e g).2 := by
        apply Subtype.ext
        change sl2GaussianMod q lift.val = sl2ZiReduce (dvd_mul_left q 4) g.val
        rw [← congr_arg Subtype.val hlift]
        exact (sl2GaussianMod_reduce_even (dvd_mul_left q 4) lift.val).symm
      rw [← hred]
      exact apollonianSpinToSO_curv_modEq_phase v₀ i q hq_odd lift
    exact hmod.sub_right n
  dsimp only [apollonianLocalDensityFull, apollonianLocalDensity, localModularDensity]
  simp only [Finset.card_univ]
  have hcard : (Fintype.card (varjuGammaBar (4 * q)) : ℂ) =
      (Fintype.card (varjuGammaBar 4) : ℂ) * (Fintype.card (varjuGammaBar q) : ℂ) := by
    have hc : Fintype.card (varjuGammaBar (4 * q)) =
        Fintype.card (varjuGammaBar 4) * Fintype.card (varjuGammaBar q) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    exact_mod_cast hc
  have hsum : ∑ g : varjuGammaBar (4 * q),
      ramanujanSum q (apollonianSpinPhaseFull v₀ i q g - n) =
      (Fintype.card (varjuGammaBar 4) : ℂ) *
        ∑ g₂ : varjuGammaBar q, ramanujanSum q (apollonianSpinPhase v₀ i q g₂ - n) := by
    calc ∑ g : varjuGammaBar (4 * q), ramanujanSum q (apollonianSpinPhaseFull v₀ i q g - n)
        = ∑ g : varjuGammaBar (4 * q), ramanujanSum q (apollonianSpinPhase v₀ i q (e g).2 - n) :=
          Finset.sum_congr rfl fun g _ ↦ hphase g
      _ = ∑ p : varjuGammaBar 4 × varjuGammaBar q,
            ramanujanSum q (apollonianSpinPhase v₀ i q p.2 - n) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ _g₁ : varjuGammaBar 4, ∑ g₂ : varjuGammaBar q,
            ramanujanSum q (apollonianSpinPhase v₀ i q g₂ - n) :=
          Fintype.sum_prod_type _
      _ = (Fintype.card (varjuGammaBar 4) : ℂ) *
            ∑ g₂ : varjuGammaBar q, ramanujanSum q (apollonianSpinPhase v₀ i q g₂ - n) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4ne : (Fintype.card (varjuGammaBar 4) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨1⟩ : 0 < Fintype.card (varjuGammaBar 4)).ne'
  rw [hsum, hcard]
  field_simp [h4ne]

/-- **All-Modulus CRT Multiplicativity**: for **every** `q₁ ≥ 1` (even or odd) and every odd
`q₂ ≥ 1` with `Nat.Coprime q₁ q₂`,
`apollonianLocalDensityFull v₀ i n (q₁ * q₂) =
  apollonianLocalDensityFull v₀ i n q₁ * apollonianLocalDensity v₀ i n q₂`. -/
theorem apollonianLocalDensityFull_mul_odd (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hq₂_odd : Odd q₂) (hcop : Nat.Coprime q₁ q₂)
    [Fintype (varjuGammaBar (4 * (q₁ * q₂)))]
    [Fintype (varjuGammaBar (4 * q₁))]
    [Fintype (varjuGammaBar q₂)] :
    apollonianLocalDensityFull v₀ i n (q₁ * q₂) =
      apollonianLocalDensityFull v₀ i n q₁ * apollonianLocalDensity v₀ i n q₂ := by
  classical
  have hcop4 : Nat.Coprime (4 * q₁) q₂ := by
    have h4 : Nat.Coprime 4 q₂ := (Nat.coprime_two_right.mpr hq₂_odd).symm.pow_left 2
    exact h4.mul_left hcop
  have hassoc : 4 * (q₁ * q₂) = (4 * q₁) * q₂ := by ring
  let eCast : varjuGammaBar (4 * (q₁ * q₂)) ≃ varjuGammaBar ((4 * q₁) * q₂) :=
    Equiv.cast (congrArg (fun m ↦ (varjuGammaBar m : Type)) hassoc)
  let e : varjuGammaBar (4 * (q₁ * q₂)) ≃ varjuGammaBar (4 * q₁) × varjuGammaBar q₂ :=
    eCast.trans (varjuGammaBarCRTEquivAll hcop4)
  have hmul_ram : ∀ g : varjuGammaBar (4 * (q₁ * q₂)),
      ramanujanSum (q₁ * q₂) (apollonianSpinPhaseFull v₀ i (q₁ * q₂) g - n) =
        ramanujanSum q₁ (apollonianSpinPhaseFull v₀ i q₁ (e g).1 - n) *
          ramanujanSum q₂ (apollonianSpinPhase v₀ i q₂ (e g).2 - n) := by
    intro g
    let lift := (apollonianSpinMod_surjective (4 * (q₁ * q₂)) g).choose
    have hlift : apollonianSpinMod (4 * (q₁ * q₂)) lift = g :=
      (apollonianSpinMod_surjective (4 * (q₁ * q₂)) g).choose_spec
    have h1 : apollonianSpinMod (4 * q₁) lift = (e g).1 := by
      apply Subtype.ext
      change sl2GaussianMod (4 * q₁) lift.val =
        sl2ZiReduce (dvd_mul_right (4 * q₁) q₂) (eCast g).val
      rw [← hlift, apollonianSpinMod_cast hassoc lift]
      exact (sl2GaussianMod_reduce_even (dvd_mul_right (4 * q₁) q₂) lift.val).symm
    have h2 : apollonianSpinMod q₂ lift = (e g).2 := by
      apply Subtype.ext
      change sl2GaussianMod q₂ lift.val =
        sl2ZiReduce (dvd_mul_left q₂ (4 * q₁)) (eCast g).val
      rw [← hlift, apollonianSpinMod_cast hassoc lift]
      exact (sl2GaussianMod_reduce_even (dvd_mul_left q₂ (4 * q₁)) lift.val).symm
    rw [ramanujanSum_mul_coprime hq₁ hq₂ hcop]
    exact congrArg₂ (· * ·)
      (ramanujanSum_modEq hq₁ (by
        have hc := apollonianSpinToSO_curv_modEq_phaseFull v₀ i q₁ lift
        rw [h1] at hc
        exact hc.sub_right n))
      (ramanujanSum_modEq hq₂ (by
        have hc := apollonianSpinToSO_curv_modEq_phase v₀ i q₂ hq₂_odd lift
        rw [h2] at hc
        exact hc.sub_right n))
  dsimp only [apollonianLocalDensityFull, apollonianLocalDensity, localModularDensity]
  simp only [Finset.card_univ]
  have hcard : (Fintype.card (varjuGammaBar (4 * (q₁ * q₂))) : ℂ) =
      (Fintype.card (varjuGammaBar (4 * q₁)) : ℂ) * (Fintype.card (varjuGammaBar q₂) : ℂ) := by
    have hc : Fintype.card (varjuGammaBar (4 * (q₁ * q₂))) =
        Fintype.card (varjuGammaBar (4 * q₁)) * Fintype.card (varjuGammaBar q₂) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    exact_mod_cast hc
  have hsum : ∑ g : varjuGammaBar (4 * (q₁ * q₂)),
        ramanujanSum (q₁ * q₂) (apollonianSpinPhaseFull v₀ i (q₁ * q₂) g - n) =
      (∑ g₁ : varjuGammaBar (4 * q₁),
          ramanujanSum q₁ (apollonianSpinPhaseFull v₀ i q₁ g₁ - n)) *
        (∑ g₂ : varjuGammaBar q₂, ramanujanSum q₂ (apollonianSpinPhase v₀ i q₂ g₂ - n)) := by
    calc ∑ g : varjuGammaBar (4 * (q₁ * q₂)),
          ramanujanSum (q₁ * q₂) (apollonianSpinPhaseFull v₀ i (q₁ * q₂) g - n)
        = ∑ g : varjuGammaBar (4 * (q₁ * q₂)),
            ramanujanSum q₁ (apollonianSpinPhaseFull v₀ i q₁ (e g).1 - n) *
              ramanujanSum q₂ (apollonianSpinPhase v₀ i q₂ (e g).2 - n) :=
          Finset.sum_congr rfl fun g _ ↦ hmul_ram g
      _ = ∑ p : varjuGammaBar (4 * q₁) × varjuGammaBar q₂,
            ramanujanSum q₁ (apollonianSpinPhaseFull v₀ i q₁ p.1 - n) *
              ramanujanSum q₂ (apollonianSpinPhase v₀ i q₂ p.2 - n) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = (∑ g₁ : varjuGammaBar (4 * q₁),
            ramanujanSum q₁ (apollonianSpinPhaseFull v₀ i q₁ g₁ - n)) *
          (∑ g₂ : varjuGammaBar q₂, ramanujanSum q₂ (apollonianSpinPhase v₀ i q₂ g₂ - n)) := by
          rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hdiv : ∀ a b c d : ℂ, 1 / (c * d) * (a * b) = (1 / c * a) * (1 / d * b) :=
    fun _ _ _ _ ↦ by ring
  rw [hsum, hcard]
  exact hdiv _ _ _ _

/-! ### 3. 2-Adic Principal Congruence Kernel Membership in `varjuGammaBar (2 ^ m)` -/

private lemma zmod_pow_two_unit_of_congr_one_mod_four {m : ℕ} (hm : 2 ≤ m)
    (a : ZMod (2 ^ m)) (ha : ZMod.castHom (pow_dvd_pow 2 hm) (ZMod (2 ^ 2)) a = 1) :
    IsUnit a := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  have hodd : a.val % 2 = 1 := by
    have hval : (a.val : ZMod (2 ^ 2)) = 1 := by
      simpa [ZMod.castHom_apply, ZMod.natCast_zmod_val] using ha
    have h4 : a.val % 4 = 1 := by
      have : Fact (1 < 2 ^ 2) := ⟨by norm_num⟩
      have h1 := congr_arg ZMod.val hval
      rw [ZMod.val_natCast, ZMod.val_one] at h1
      simpa using h1
    omega
  refine Nat.Coprime.pow_right m ?_
  rw [Nat.coprime_two_right]
  exact Nat.odd_iff.mpr hodd

private lemma zmod_pow_two_div_four {m : ℕ} (hm : 2 ≤ m)
    (x : ZMod (2 ^ m)) (hx : ZMod.castHom (pow_dvd_pow 2 hm) (ZMod (2 ^ 2)) x = 0) :
    ∃ k : ℤ, x = (4 : ZMod (2 ^ m)) * (k : ZMod (2 ^ m)) := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  have hval : (x.val : ZMod 4) = 0 := by
    simpa [ZMod.castHom_apply, ZMod.natCast_zmod_val] using hx
  have hdvd : 4 ∣ x.val := (ZMod.natCast_eq_zero_iff x.val 4).mp hval
  rcases hdvd with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hcast : (x.val : ZMod (2 ^ m)) = x := ZMod.natCast_zmod_val x
  rw [← hcast, hk]
  push_cast; rfl

private lemma sl2_bruhat_commRing {R : Type*} [CommRing R] (a aInv b' c k : R)
    (ha : a = 1 + 4 * k) (hinv : a * aInv = 1) :
    let d := (1 + 4 * b' * c) * aInv
    let t1 := c * aInv - aInv
    let t4 := b' * aInv - k * aInv
    !![(1 : R), 0; t1, 1] * !![1, 4 * k; 0, 1] * !![1, 0; 1, 1] * !![1, 4 * t4; 0, 1] =
      !![a, 4 * b'; c, d] := by
  dsimp only
  ext r c'
  fin_cases r <;> fin_cases c' <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · linear_combination -ha
  · linear_combination 4 * (b' - k) * hinv + 4 * (b' - k) * aInv * (-ha)
  · linear_combination (c - 1) * hinv + (c - 1) * aInv * (-ha)
  · have h_4k : 4 * k = a - 1 := by linear_combination -ha
    have h_t1 : a * (c * aInv - aInv) + 1 = c := by linear_combination (c - 1) * hinv
    have h_mid : 4 * (a * (c * aInv - aInv) + 1) * (b' - k) * aInv +
          (4 * k) * (c * aInv - aInv) + 1 =
        (1 + 4 * b' * c) * aInv := by
      rw [h_t1, h_4k]
      linear_combination c * aInv * ha - hinv
    calc _ = 4 * (a * (c * aInv - aInv) + 1) * (b' - k) * aInv +
          (4 * k) * (c * aInv - aInv) + 1 := by
          rw [ha]; ring
      _ = (1 + 4 * b' * c) * aInv := h_mid

/-- **5-Factor Bruhat Membership at `p = 2`**: every real matrix `h ∈ SL₂(ZiMod (2 ^ m))`
(`isGamma1 h`) with `h ≡ 1 (mod 16)` belongs to `varjuGammaBar (2 ^ m)`. -/
theorem isGamma1_mem_varjuGammaBar_pow_two {m : ℕ} (hm : 4 ≤ m)
    {h : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m))}
    (hg1 : isGamma1 h) (h16 : sl2ZiProj hm h = 1) :
    h ∈ varjuGammaBar (2 ^ m) := by
  have : NeZero (2 ^ m) := ⟨by positivity⟩
  have hm2 : 2 ≤ m := by omega
  have h4 : sl2ZiProj hm2 h = 1 := by
    have hcomp : sl2ZiProj hm2 h = sl2ZiProj (by norm_num : 2 ≤ 4) (sl2ZiProj hm h) := by
      ext r c
      · simp only [sl2ZiProj, SpecialLinearGroup.map_apply_coe, Matrix.map_apply, ziCastPow,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        exact (congr_fun (congr_arg DFunLike.coe
          (ZMod.castHom_comp (pow_dvd_pow 2 (by norm_num : 2 ≤ 4)) (pow_dvd_pow 2 hm))) _).symm
      · simp only [sl2ZiProj, SpecialLinearGroup.map_apply_coe, Matrix.map_apply, ziCastPow,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
        exact (congr_fun (congr_arg DFunLike.coe
          (ZMod.castHom_comp (pow_dvd_pow 2 (by norm_num : 2 ≤ 4)) (pow_dvd_pow 2 hm))) _).symm
    rw [hcomp, h16, map_one]
  -- Extract real entries a, b, c, d : ZMod (2 ^ m)
  let a : ZMod (2 ^ m) := (h.val 0 0).re
  let b : ZMod (2 ^ m) := (h.val 0 1).re
  let c : ZMod (2 ^ m) := (h.val 1 0).re
  let d : ZMod (2 ^ m) := (h.val 1 1).re
  have ha_mod4 : ZMod.castHom (pow_dvd_pow 2 hm2) (ZMod (2 ^ 2)) a = 1 := by
    have h00 := congr_arg (fun A : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 2)) ↦ (A.val 0 0).re) h4
    simpa [sl2ZiProj, ziCastPow, a] using h00
  have hb_mod4 : ZMod.castHom (pow_dvd_pow 2 hm2) (ZMod (2 ^ 2)) b = 0 := by
    have h01 := congr_arg (fun A : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ 2)) ↦ (A.val 0 1).re) h4
    simpa [sl2ZiProj, ziCastPow, b] using h01
  have ha_unit : IsUnit a := zmod_pow_two_unit_of_congr_one_mod_four hm2 a ha_mod4
  obtain ⟨u, hu⟩ := ha_unit
  let aInv : ZMod (2 ^ m) := (u⁻¹ : (ZMod (2 ^ m))ˣ)
  have ha_mul : a * aInv = 1 := by rw [← hu]; exact Units.mul_inv u
  have ha_sub1_mod4 : ZMod.castHom (pow_dvd_pow 2 hm2) (ZMod (2 ^ 2)) (a - 1) = 0 := by
    rw [map_sub, ha_mod4, map_one, sub_self]
  obtain ⟨k, hk⟩ := zmod_pow_two_div_four hm2 (a - 1) ha_sub1_mod4
  obtain ⟨b', hb'⟩ := zmod_pow_two_div_four hm2 b hb_mod4
  have ha_eq : a = 1 + 4 * (k : ZMod (2 ^ m)) := eq_add_of_sub_eq' hk
  have him00 : (h.val 0 0).im = 0 := congr_arg ZiMod.im hg1.1
  have him01 : (h.val 0 1).im = 0 := congr_arg ZiMod.im hg1.2.1
  have him10 : (h.val 1 0).im = 0 := congr_arg ZiMod.im hg1.2.2.1
  have him11 : (h.val 1 1).im = 0 := congr_arg ZiMod.im hg1.2.2.2
  have hdet_re : a * d - b * c = 1 := by
    have hdet : h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact h.property
    have hre := congr_arg ZiMod.re hdet
    change a * d - (h.val 0 0).im * (h.val 1 1).im -
        (b * c - (h.val 0 1).im * (h.val 1 0).im) = 1 at hre
    rw [him00, him01, him10, him11] at hre
    simpa using hre
  have hd_eq : d = (1 + 4 * (b' : ZMod (2 ^ m)) * c) * aInv := by
    calc d = d * (a * aInv) := by rw [ha_mul, mul_one]
      _ = (a * d) * aInv := by ring
      _ = (1 + b * c) * aInv := by rw [show a * d = 1 + b * c by linear_combination hdet_re]
      _ = (1 + 4 * (b' : ZMod (2 ^ m)) * c) * aInv := by rw [hb']
  -- Integer lifts of exponents for varjuG1 and varjuG2
  let t1 : ℤ := (c * aInv - aInv).val
  let t2 : ℤ := k
  let t3 : ℤ := 1
  let t4 : ℤ := (((b' : ZMod (2 ^ m)) * aInv - (k : ZMod (2 ^ m)) * aInv).val : ℤ)
  have ht1 : (t1 : ZMod (2 ^ m)) = c * aInv - aInv := by
    simp only [t1, Int.cast_natCast, ZMod.natCast_zmod_val]
  have ht4 : (t4 : ZMod (2 ^ m)) = (b' : ZMod (2 ^ m)) * aInv - (k : ZMod (2 ^ m)) * aInv := by
    simp only [t4, Int.cast_natCast, ZMod.natCast_zmod_val]
  let emb : ZMod (2 ^ m) →+* ZiMod (2 ^ m) :=
    { toFun := ZiMod.ofZMod
      map_one' := rfl
      map_mul' := fun x y ↦ ZiMod.ofZMod_mul x y
      map_zero' := rfl
      map_add' := fun x y ↦ ZiMod.ofZMod_add x y }
  have hemb_apply : ∀ x : ZMod (2 ^ m), emb x = ZiMod.ofZMod x := fun _ ↦ rfl
  have hG1_pow : ∀ r : ℤ, (varjuG1 (2 ^ m) ^ r).val =
      (!![(1 : ZMod (2 ^ m)), 4 * (r : ZMod (2 ^ m)); 0, 1]).map emb := by
    intro r
    rw [unip_zpow_eq _ (varjuG1_nilp _)]
    have h4re : (4 : ZiMod (2 ^ m)).re = 4 := rfl
    have h4im : (4 : ZiMod (2 ^ m)).im = 0 := rfl
    ext row col
    · fin_cases row <;> fin_cases col <;>
        simp [varjuG1, Matrix.map_apply, hemb_apply, h4re, h4im]
      ring
    · fin_cases row <;> fin_cases col <;>
        simp [varjuG1, Matrix.map_apply, hemb_apply, h4re, h4im]
  have hG2_pow : ∀ r : ℤ, (varjuG2 (2 ^ m) ^ r).val =
      (!![(1 : ZMod (2 ^ m)), 0; (r : ZMod (2 ^ m)), 1]).map emb := by
    intro r
    rw [unip_zpow_eq _ (varjuG2_nilp _)]
    ext row col
    · fin_cases row <;> fin_cases col <;>
        simp [varjuG2, Matrix.map_apply, hemb_apply]
    · fin_cases row <;> fin_cases col <;>
        simp [varjuG2, Matrix.map_apply, hemb_apply]
  have hmat_zmod := sl2_bruhat_commRing a aInv (b' : ZMod (2 ^ m)) c (k : ZMod (2 ^ m)) ha_eq ha_mul
  have hprod : h = varjuG2 (2 ^ m) ^ t1 * varjuG1 (2 ^ m) ^ t2 *
      varjuG2 (2 ^ m) ^ t3 * varjuG1 (2 ^ m) ^ t4 := by
    apply SpecialLinearGroup.ext
    intro row col
    change h.val row col =
      ((varjuG2 (2 ^ m) ^ t1).val * (varjuG1 (2 ^ m) ^ t2).val *
        (varjuG2 (2 ^ m) ^ t3).val * (varjuG1 (2 ^ m) ^ t4).val) row col
    rw [hG2_pow t1, hG1_pow t2, hG2_pow t3, hG1_pow t4,
      ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ht1, ht4]
    have hmul_eq : (!![(1 : ZMod (2 ^ m)), 0; c * aInv - aInv, 1] *
          !![1, 4 * (t2 : ZMod (2 ^ m)); 0, 1] *
          !![1, 0; (t3 : ZMod (2 ^ m)), 1] *
          !![1, 4 * ((b' : ZMod (2 ^ m)) * aInv - (k : ZMod (2 ^ m)) * aInv); 0, 1]) =
        !![a, b; c, d] := by
      rw [hb', hd_eq]
      simpa [t2, t3] using hmat_zmod
    rw [hmul_eq]
    ext
    · fin_cases row <;> fin_cases col <;>
        simp [Matrix.map_apply, hemb_apply, a, b, c, d]
    · fin_cases row <;> fin_cases col
      · change (h.val 0 0).im = 0; exact him00
      · change (h.val 0 1).im = 0; exact him01
      · change (h.val 1 0).im = 0; exact him10
      · change (h.val 1 1).im = 0; exact him11
  rw [hprod]
  have h1 : varjuG1 (2 ^ m) ∈ varjuGammaBar (2 ^ m) := Subgroup.subset_closure (Or.inl rfl)
  have h2 : varjuG2 (2 ^ m) ∈ varjuGammaBar (2 ^ m) :=
    Subgroup.subset_closure (Or.inr (Or.inl rfl))
  exact (varjuGammaBar (2 ^ m)).mul_mem
    ((varjuGammaBar (2 ^ m)).mul_mem
      ((varjuGammaBar (2 ^ m)).mul_mem
        ((varjuGammaBar (2 ^ m)).zpow_mem h2 t1)
        ((varjuGammaBar (2 ^ m)).zpow_mem h1 t2))
      ((varjuGammaBar (2 ^ m)).zpow_mem h2 t3))
    ((varjuGammaBar (2 ^ m)).zpow_mem h1 t4)

/-- **2-Adic Principal Congruence Kernel Membership**: for every `m ≥ 8`, every element
`g ∈ ker(SL₂(ZiMod (2 ^ m)) → SL₂(ZiMod (2 ^ 8)))` belongs to `varjuGammaBar (2 ^ m)`. -/
theorem sl2ZiProj_ker_mem_varjuGammaBar_pow_two {m : ℕ} (hm : 8 ≤ m)
    {g : SpecialLinearGroup (Fin 2) (ZiMod (2 ^ m))} (hg : sl2ZiProj hm g = 1) :
    g ∈ varjuGammaBar (2 ^ m) := by
  obtain ⟨h₁, h₂, h₃, hg1, hg2, hg3, h16_1, h16_2, h16_3, rfl⟩ :=
    lemma_A_4_p2_ker_strong m hm g hg
  have hm4 : 4 ≤ m := by omega
  have hh₁ : h₁ ∈ varjuGammaBar (2 ^ m) := isGamma1_mem_varjuGammaBar_pow_two hm4 hg1 h16_1
  have hh₂ : h₂ ∈ varjuGammaBar (2 ^ m) := isGamma1_mem_varjuGammaBar_pow_two hm4 hg2 h16_2
  have hh₃ : h₃ ∈ varjuGammaBar (2 ^ m) := isGamma1_mem_varjuGammaBar_pow_two hm4 hg3 h16_3
  have hγ₃ : varjuG3 (2 ^ m) ∈ varjuGammaBar (2 ^ m) :=
    Subgroup.subset_closure (Or.inr (Or.inr rfl))
  exact (varjuGammaBar (2 ^ m)).mul_mem
    ((varjuGammaBar (2 ^ m)).mul_mem
      ((varjuGammaBar (2 ^ m)).mul_mem
        ((varjuGammaBar (2 ^ m)).mul_mem
          ((varjuGammaBar (2 ^ m)).mul_mem hh₁ hγ₃) hh₂) hγ₃) hh₃)
    ((varjuGammaBar (2 ^ m)).zpow_mem hγ₃ (-2 : ℤ))

/-! ### 4. 2-Adic Prime-Power Vanishing (`apollonianLocalDensityFull v₀ i n (2 ^ k) = 0`) -/

/-- The 6 basis matrices of $\mathfrak{sl}_2(\mathbb{Z}[i])$. -/
private def sl2BasisInt : Fin 6 → Matrix (Fin 2) (Fin 2) GaussianInt
  | 0 => !![1, 0; 0, -1]
  | 1 => !![⟨0, 1⟩, 0; 0, ⟨0, -1⟩]
  | 2 => !![0, 1; 0, 0]
  | 3 => !![0, ⟨0, 1⟩; 0, 0]
  | 4 => !![0, 0; 1, 0]
  | 5 => !![0, 0; ⟨0, 1⟩, 0]

/-- The 6 exact Lie-algebra derivative matrices
$M_m = J \cdot D_{X_m} \cdot (4 J^{-1}) \in M_4(\mathbb{Z})$ for `spinIota4Int`. -/
@[expose] def p2LieMat : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![4, 4, -4, 4; 4, 4, -4, 4; 0, 0, -8, -8; 0, 0, 0, 0]
  | 1 => !![-4, 4, 0, -8; -4, 4, 0, 8; -4, 4, 0, 0; 4, -4, 0, 0]
  | 2 => !![0, 0, 2, -2; 0, 0, 2, -2; 0, 0, 2, 2; 0, 0, -2, -2]
  | 3 => !![2, -2, 2, 2; 2, -2, -2, -2; 0, 0, 0, 0; 0, 0, 0, 0]
  | 4 => !![4, 4, -2, 2; 4, 4, -2, 2; 4, 4, -2, -10; -4, -4, 2, -6]
  | 5 => !![-6, -2, 2, -6; 2, 6, -2, 6; -8, 8, 0, 0; 0, 0, 0, 0]

private lemma p2LieMat_even (m : Fin 6) (r c : Fin 4) : (2 : ℤ) ∣ p2LieMat m r c := by
  fin_cases m <;> fin_cases r <;> fin_cases c <;> decide

private lemma odd_sq_mod_eight (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  set k := x / 2
  have h : x = 2 * k + 1 := by omega
  have hsq : x ^ 2 = 4 * (k * (k + 1)) + 1 := by rw [h]; ring
  have heven : 2 ∣ k * (k + 1) := by
    rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨j * (k + 1), by rw [hj]; ring⟩
    · exact ⟨k * (j + 1), by rw [hj]; ring⟩
  rcases heven with ⟨q, hq⟩
  omega

theorem descartes_p2_lie_deriv_not_dvd_16 (v : Fin 4 → ℤ)
    (hdesc : descartesForm v = 0) (hprim : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ v j) (i : Fin 4) :
    ∃ m : Fin 6, ¬ (16 : ℤ) ∣ (p2LieMat m *ᵥ v) i := by
  by_contra hall
  push Not at hall
  have hsum_even : (v 0 + v 1 + v 2 + v 3) % 2 = 0 := by
    have hsq : (v 0 + v 1 + v 2 + v 3) ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      dsimp only [descartesForm] at hdesc; linarith
    have hmod2 : (v 0 + v 1 + v 2 + v 3) ^ 2 % 2 = 0 := by rw [hsq]; omega
    by_contra hne
    have hodd : (v 0 + v 1 + v 2 + v 3) % 2 = 1 := by omega
    have h1 := odd_sq_mod_eight _ hodd
    omega
  have hall_odd : v 0 % 2 = 1 → v 1 % 2 = 1 → v 2 % 2 = 1 → v 3 % 2 = 1 →
      (v 0 + v 1 + v 2 + v 3) % 4 = 0 := by
    intro h0 h1 h2 h3
    have hsq : (v 0 + v 1 + v 2 + v 3) ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      dsimp only [descartesForm] at hdesc; linarith
    have hs0 := odd_sq_mod_eight _ h0
    have hs1 := odd_sq_mod_eight _ h1
    have hs2 := odd_sq_mod_eight _ h2
    have hs3 := odd_sq_mod_eight _ h3
    have h8 : (v 0 + v 1 + v 2 + v 3) ^ 2 % 8 = 0 := by rw [hsq]; omega
    set s := v 0 + v 1 + v 2 + v 3
    by_contra hne
    have hs4 : s % 4 = 2 := by omega
    set q := s / 4
    have hdecomp : s = 4 * q + 2 := by omega
    have hs_sq : s ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hdecomp]; ring
    omega
  have hnot_all_even : v 0 % 2 ≠ 0 ∨ v 1 % 2 ≠ 0 ∨ v 2 % 2 ≠ 0 ∨ v 3 % 2 ≠ 0 := by
    rcases hprim with ⟨j, hj⟩
    rw [Int.dvd_iff_emod_eq_zero] at hj
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inl hj))
    · exact Or.inr (Or.inr (Or.inr hj))
  have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
  have h3 := hall 3; have h4 := hall 4; have h5 := hall 5
  have hcase : (v 0 % 2 = 1 ∧ v 1 % 2 = 1 ∧ v 2 % 2 = 1 ∧ v 3 % 2 = 1 ∧
      (v 0 + v 1 + v 2 + v 3) % 4 = 0) ∨
      (v 0 % 2 = 0 ∨ v 1 % 2 = 0 ∨ v 2 % 2 = 0 ∨ v 3 % 2 = 0) := by
    by_cases ho : v 0 % 2 = 1 ∧ v 1 % 2 = 1 ∧ v 2 % 2 = 1 ∧ v 3 % 2 = 1
    · exact Or.inl ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hall_odd ho.1 ho.2.1 ho.2.2.1 ho.2.2.2⟩
    · exact Or.inr (by omega)
  fin_cases i
  · have ⟨k1, hk1⟩ : (16 : ℤ) ∣ -4 * v 0 + 4 * v 1 - 8 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h1
    have ⟨k2, hk2⟩ : (16 : ℤ) ∣ 2 * v 2 - 2 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h2
    have ⟨k4, hk4⟩ : (16 : ℤ) ∣ 4 * v 0 + 4 * v 1 - 2 * v 2 + 2 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h4
    rcases hcase with ⟨_, _, _, _, _⟩ | _ <;> omega
  · have ⟨k1, hk1⟩ : (16 : ℤ) ∣ -4 * v 0 + 4 * v 1 + 8 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h1
    have ⟨k2, hk2⟩ : (16 : ℤ) ∣ 2 * v 2 - 2 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h2
    have ⟨k4, hk4⟩ : (16 : ℤ) ∣ 4 * v 0 + 4 * v 1 - 2 * v 2 + 2 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h4
    rcases hcase with ⟨_, _, _, _, _⟩ | _ <;> omega
  · have ⟨k1, hk1⟩ : (16 : ℤ) ∣ -4 * v 0 + 4 * v 1 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h1
    have ⟨k2, hk2⟩ : (16 : ℤ) ∣ 2 * v 2 + 2 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h2
    have ⟨k4, hk4⟩ : (16 : ℤ) ∣ 4 * v 0 + 4 * v 1 - 2 * v 2 - 10 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h4
    rcases hcase with ⟨_, _, _, _, _⟩ | _ <;> omega
  · have ⟨k1, hk1⟩ : (16 : ℤ) ∣ 4 * v 0 - 4 * v 1 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h1
    have ⟨k2, hk2⟩ : (16 : ℤ) ∣ -2 * v 2 - 2 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h2
    have ⟨k4, hk4⟩ : (16 : ℤ) ∣ -4 * v 0 - 4 * v 1 + 2 * v 2 - 6 * v 3 := by
      simpa [p2LieMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg] using h4
    rcases hcase with ⟨_, _, _, _, _⟩ | _ <;> omega

/-- Linearization of `spinIota0Int (1 + t • X_m)` modulo `t ^ 2`. -/
private def p2SpinD : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -2]
  | 1 => !![0, 0, 0, 0; 0, 0, -2, 0; 0, 2, 0, 0; 0, 0, 0, 0]
  | 2 => !![0, 1, 0, 0; 0, 0, 0, -2; 0, 0, 0, 0; 0, 0, 0, 0]
  | 3 => !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, -2; 0, 0, 0, 0]
  | 4 => !![0, 0, 0, 0; 2, 0, 0, 0; 0, 0, 0, 0; 0, -1, 0, 0]
  | 5 => !![0, 0, 0, 0; 0, 0, 0, 0; -2, 0, 0, 0; 0, 0, 1, 0]

private lemma spinConjJ_mul_p2SpinD_mul_inv4 (m : Fin 6) :
    spinConjJ * p2SpinD m * spinConjJInv4 = p2LieMat m := by
  fin_cases m <;> decide

private lemma spinConjJInv4_mul_spinConjJ :
    spinConjJInv4 * spinConjJ = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  decide

private lemma spinIota0Int_basis_linear (m : Fin 6) (t : ℤ) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℤ,
      spinIota0Int (1 + (⟨t, 0⟩ : GaussianInt) • sl2BasisInt m) =
        1 + t • p2SpinD m + (t ^ 2) • Q := by
  fin_cases m
  · refine ⟨!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1], ?_⟩
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [spinIota0Int, sl2BasisInt, p2SpinD] <;> ring
  · refine ⟨!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1], ?_⟩
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [spinIota0Int, sl2BasisInt, p2SpinD] <;> ring
  · refine ⟨!![0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [spinIota0Int, sl2BasisInt, p2SpinD] <;> ring
  · refine ⟨!![0, 0, 0, -1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [spinIota0Int, sl2BasisInt, p2SpinD] <;> ring
  · refine ⟨!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0], ?_⟩
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [spinIota0Int, sl2BasisInt, p2SpinD] <;> ring
  · refine ⟨!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0], ?_⟩
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [spinIota0Int, sl2BasisInt, p2SpinD] <;> ring

/-- Infinitesimal 2-adic shift element
$U^{-1} (1 + 2^a X_m) U \in \mathrm{SL}_2(\mathrm{ZiMod}(2^{k+2}))$
for `8 ≤ a` and `k + 2 ≤ 2 * a`, belonging to `varjuGammaBar (4 * 2 ^ k)`. -/
private def p2ShiftMat (k a : ℕ) (m : Fin 6) : Matrix (Fin 2) (Fin 2) (ZiMod (4 * 2 ^ k)) :=
  (varjuConjUInv * (1 + (⟨(2 ^ a : ℤ), 0⟩ : GaussianInt) • sl2BasisInt m) * varjuConjU).map
    (gaussianToZiMod (4 * 2 ^ k))

private lemma p2ShiftMat_det (k a : ℕ) (h2a : k + 2 ≤ 2 * a) (m : Fin 6) :
    (p2ShiftMat k a m).det = 1 := by
  have hpow : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
  have h2a_zero : ((2 ^ (2 * a) : ℕ) : ZMod (4 * 2 ^ k)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, hpow]
    exact pow_dvd_pow 2 h2a
  have h2a_int : (((2 ^ a : ℤ) ^ 2 : ℤ) : ZMod (4 * 2 ^ k)) = 0 := by
    have heq : ((2 ^ a : ℤ) ^ 2 : ℤ) = ((2 ^ (2 * a) : ℕ) : ℤ) := by
      push_cast; rw [← pow_mul, mul_comm a 2]
    rw [heq, Int.cast_natCast]
    exact h2a_zero
  have h2a_zi : (gaussianToZiMod (4 * 2 ^ k) ⟨(2 ^ a : ℤ), 0⟩) ^ 2 = 0 := by
    ext
    · simp only [sq, ZiMod.mul_re, ZiMod.zero_re, gaussianToZiMod, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, Int.cast_zero, mul_zero, sub_zero]
      simpa [sq] using h2a_int
    · simp [sq, gaussianToZiMod]
  dsimp only [p2ShiftMat]
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.det_mul, Matrix.det_mul]
  have hU : (varjuConjUInv.map (gaussianToZiMod (4 * 2 ^ k))).det *
      (varjuConjU.map (gaussianToZiMod (4 * 2 ^ k))).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.map_mul, varjuConjUInv_mul,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]
  rw [mul_comm _ ((varjuConjU.map _).det), ← mul_assoc, mul_comm ((varjuConjU.map _).det), hU,
    one_mul]
  fin_cases m <;>
    simp only [sl2BasisInt, Matrix.det_fin_two, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one, smul_eq_mul,
      map_add, map_mul, map_one, map_zero, map_neg]
  · linear_combination -h2a_zi
  · have hneg : gaussianToZiMod (4 * 2 ^ k) ⟨0, -1⟩ = -gaussianToZiMod (4 * 2 ^ k) ⟨0, 1⟩ := by
      ext <;> simp [gaussianToZiMod]
    rw [hneg]
    linear_combination -(gaussianToZiMod (4 * 2 ^ k) ⟨0, 1⟩) ^ 2 * h2a_zi
  · ring
  · ring
  · ring
  · ring

private lemma p2ShiftMat_red8 (k a : ℕ) (hdvd8 : 2 ^ 8 ∣ 4 * 2 ^ k) (ha8 : 8 ≤ a) (m : Fin 6) :
    (p2ShiftMat k a m).map (ziModReduce hdvd8) = 1 := by
  have h2a_mod8 : ((2 ^ a : ℤ) : ZMod (2 ^ 8)) = 0 := by
    have : ((2 ^ a : ℤ) : ZMod (2 ^ 8)) = ((2 ^ a : ℕ) : ZMod (2 ^ 8)) := by push_cast; rfl
    rw [this, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow 2 ha8
  have hzero : gaussianToZiMod (2 ^ 8) ⟨(2 ^ a : ℤ), 0⟩ = 0 := by
    ext
    · simp only [gaussianToZiMod, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ZiMod.zero_re]
      exact h2a_mod8
    · simp [gaussianToZiMod]
  have hcomp : ∀ M : Matrix (Fin 2) (Fin 2) GaussianInt,
      (M.map (gaussianToZiMod (4 * 2 ^ k))).map (ziModReduce hdvd8) =
      M.map (gaussianToZiMod (2 ^ 8)) := by
    intro M
    ext r' c'
    · simp only [Matrix.map_apply, ziModReduce, gaussianToZiMod, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, map_intCast]
    · simp only [Matrix.map_apply, ziModReduce, gaussianToZiMod, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, map_intCast]
  have hmid : (1 + (⟨(2 ^ a : ℤ), 0⟩ : GaussianInt) • sl2BasisInt m).map
      (gaussianToZiMod (2 ^ 8)) = 1 := by
    ext r' c'
    · simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
        map_mul, hzero, zero_mul, add_zero]
      by_cases hrc : r' = c'
      · subst hrc; simp
      · simp [hrc]
    · simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
        map_mul, hzero, zero_mul, add_zero]
      by_cases hrc : r' = c'
      · subst hrc; simp
      · simp [hrc]
  dsimp only [p2ShiftMat]
  rw [hcomp, Matrix.map_mul, Matrix.map_mul, hmid, Matrix.mul_one, ← Matrix.map_mul,
    varjuConjUInv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

private lemma p2ShiftElem_mem_varjuGammaBar (k a : ℕ) (hk : 6 ≤ k) (ha8 : 8 ≤ a)
    (h2a : k + 2 ≤ 2 * a) (m : Fin 6) :
    (⟨p2ShiftMat k a m, p2ShiftMat_det k a h2a m⟩ :
        SpecialLinearGroup (Fin 2) (ZiMod (4 * 2 ^ k))) ∈
      varjuGammaBar (4 * 2 ^ k) := by
  have hpow : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
  let g : SpecialLinearGroup (Fin 2) (ZiMod (4 * 2 ^ k)) :=
    ⟨p2ShiftMat k a m, p2ShiftMat_det k a h2a m⟩
  have hred : sl2ZiReduce (show 2 ^ 8 ∣ 4 * 2 ^ k by rw [hpow]; exact pow_dvd_pow 2 (by omega)) g =
      1 := Subtype.ext (p2ShiftMat_red8 k a _ ha8 m)
  have hmem_pow : ∀ (N : ℕ) (hN : N = 2 ^ (k + 2))
      (x : SpecialLinearGroup (Fin 2) (ZiMod N)),
      sl2ZiReduce (show 2 ^ 8 ∣ N by rw [hN]; exact pow_dvd_pow 2 (by omega)) x = 1 →
      x ∈ varjuGammaBar N := by
    intro N hN x hx
    subst hN
    refine sl2ZiProj_ker_mem_varjuGammaBar_pow_two (by omega : 8 ≤ k + 2) ?_
    simpa [sl2ZiProj, sl2ZiReduce, ziCastPow, ziModReduce] using hx
  exact hmem_pow (4 * 2 ^ k) hpow g hred

private lemma apollonianMonoid_preserves_descartesForm {γ : Matrix (Fin 4) (Fin 4) ℤ}
    (hγ : γ ∈ apollonianMonoid) (v : Fin 4 → ℤ) :
    descartesForm (γ *ᵥ v) = descartesForm v := by
  induction hγ using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl
    · exact S1_preserves_descartesForm v
    · exact S2_preserves_descartesForm v
    · exact S3_preserves_descartesForm v
    · exact S4_preserves_descartesForm v
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [← Matrix.mulVec_mulVec, ihx, ihy]

/-- **Unconditional 2-Adic Prime-Power Vanishing**: for every `k ≥ 12`, every primitive Descartes
quadruple `v₀`, every curvature coordinate `i : Fin 4`, and every integer `n`,
`apollonianLocalDensityFull v₀ i n (2 ^ k) = 0`. -/
theorem apollonianLocalDensityFull_pow_two_eq_zero {k : ℕ} (hk : 12 ≤ k)
    [Fintype (varjuGammaBar (4 * 2 ^ k))]
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ v₀ j) (i : Fin 4) (n : ℤ) :
    apollonianLocalDensityFull v₀ i n (2 ^ k) = 0 := by
  classical
  have : Finite (varjuGammaBar (2 ^ 8)) := finite_varjuGammaBar (2 ^ 8)
  let _ : Fintype (varjuGammaBar (2 ^ 8)) := Fintype.ofFinite (varjuGammaBar (2 ^ 8))
  have hpow : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
  have hdvd8 : 2 ^ 8 ∣ 4 * 2 ^ k := by rw [hpow]; exact pow_dvd_pow 2 (by omega)
  dsimp only [apollonianLocalDensityFull, localModularDensity]
  suffices hsum0 : ∑ g : varjuGammaBar (4 * 2 ^ k),
      ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n) = 0 by
    rw [hsum0, mul_zero]
  let red8 : varjuGammaBar (4 * 2 ^ k) → varjuGammaBar (2 ^ 8) := fun g ↦
    ⟨sl2ZiReduce hdvd8 g.val, sl2ZiReduce_mem_varjuGammaBar hdvd8 g.property⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := red8)
    (t := (Finset.univ : Finset (varjuGammaBar (2 ^ 8)))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun gbar _ ↦ ?_
  let fib := Finset.univ.filter (fun g : varjuGammaBar (4 * 2 ^ k) ↦ red8 g = gbar)
  by_cases hne : fib.Nonempty
  · obtain ⟨g0, hg0⟩ := hne
    have hg0_eq : red8 g0 = gbar := (Finset.mem_filter.mp hg0).2
    let lift0 := (apollonianSpinMod_surjective (4 * 2 ^ k) g0).choose
    let v0g : Fin 4 → ℤ := apollonianSpinToSO lift0 *ᵥ v₀
    have hv0g_desc : descartesForm v0g = 0 := by
      have hmem := apollonianSpinToSO_mem_apollonianMonoid lift0
      exact (apollonianMonoid_preserves_descartesForm hmem v₀).trans hdesc
    have hv0g_prim : ∃ j : Fin 4, ¬ (2 : ℤ) ∣ v0g j := by
      by_contra hall
      push Not at hall
      have hmul : apollonianSpinToSO lift0⁻¹ *ᵥ v0g = v₀ := by
        dsimp only [v0g]
        rw [Matrix.mulVec_mulVec, ← apollonianSpinToSO_mul, inv_mul_cancel,
          apollonianSpinToSO_one, Matrix.one_mulVec]
      rcases hprim with ⟨j, hj⟩
      apply hj
      rw [← hmul]
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_right (hall l) _
    obtain ⟨m, hm16⟩ := descartes_p2_lie_deriv_not_dvd_16 v0g hv0g_desc hv0g_prim i
    have hm2 : (2 : ℤ) ∣ (p2LieMat m *ᵥ v0g) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_left (p2LieMat_even m i l) _
    -- Determine exact 2-adic valuation e ∈ {1, 2, 3} of (p2LieMat m *ᵥ v0g) i
    have hex_e : ∃ e : ℕ, 1 ≤ e ∧ e ≤ 3 ∧
        (2 ^ e : ℤ) ∣ (p2LieMat m *ᵥ v0g) i ∧ ¬ (2 ^ (e + 1) : ℤ) ∣ (p2LieMat m *ᵥ v0g) i := by
      by_cases h4 : (4 : ℤ) ∣ (p2LieMat m *ᵥ v0g) i
      · by_cases h8 : (8 : ℤ) ∣ (p2LieMat m *ᵥ v0g) i
        · exact ⟨3, by omega, by omega, by norm_num; exact h8, by norm_num; exact hm16⟩
        · exact ⟨2, by omega, by omega, by norm_num; exact h4, by norm_num; exact h8⟩
      · exact ⟨1, by omega, by omega, by norm_num; exact hm2, by norm_num; exact h4⟩
    obtain ⟨e, he1, he3, he_dvd, he_ndvd⟩ := hex_e
    let a : ℕ := k + 1 - e
    have ha8 : 8 ≤ a := by omega
    have h2a : k + 2 ≤ 2 * a := by omega
    let h1 : varjuGammaBar (4 * 2 ^ k) :=
      ⟨⟨p2ShiftMat k a m, p2ShiftMat_det k a h2a m⟩,
        p2ShiftElem_mem_varjuGammaBar k a (by omega) ha8 h2a m⟩
    have hh1_red : red8 h1 = 1 :=
      Subtype.ext (Subtype.ext (p2ShiftMat_red8 k a hdvd8 ha8 m))
    -- Left multiplication by h1 permutes the fiber `fib`
    have hbij : ∑ g ∈ fib, ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n) =
        ∑ g ∈ fib, ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) (h1 * g) - n) := by
      refine (Finset.sum_bij (fun g _ ↦ h1 * g) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro g hg
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        have hmul : red8 (h1 * g) = red8 h1 * red8 g := by
          apply Subtype.ext; exact map_mul (sl2ZiReduce hdvd8) h1.val g.val
        rw [hmul, hh1_red, one_mul, hg]
      · intro g₁ _ g₂ _ h
        exact mul_left_cancel h
      · intro g hg
        refine ⟨h1⁻¹ * g, ?_, mul_inv_cancel_left h1 g⟩
        simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        have hmul : red8 (h1⁻¹ * g) = (red8 h1)⁻¹ * red8 g := by
          apply Subtype.ext
          change sl2ZiReduce hdvd8 (h1.val⁻¹ * g.val) =
            (sl2ZiReduce hdvd8 h1.val)⁻¹ * sl2ZiReduce hdvd8 g.val
          rw [map_mul, map_inv]
        rw [hmul, hh1_red, inv_one, one_mul, hg]
    -- For every g ∈ fib, phase(h1 * g) ≡ phase(g) + c_g * 2^{k-1} [ZMOD 2^k] with c_g odd
    have hpair_zero : ∀ g ∈ fib,
        ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n) +
          ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) (h1 * g) - n) = 0 := by
      intro g hg
      have hg_red : red8 g = red8 g0 := by
        rw [(Finset.mem_filter.mp hg).2, hg0_eq]
      let lift := (apollonianSpinMod_surjective (4 * 2 ^ k) g).choose
      have hlift : apollonianSpinMod (4 * 2 ^ k) lift = g :=
        (apollonianSpinMod_surjective (4 * 2 ^ k) g).choose_spec
      let lift1 := (apollonianSpinMod_surjective (4 * 2 ^ k) (h1 * g)).choose
      have hlift1 : apollonianSpinMod (4 * 2 ^ k) lift1 = h1 * g :=
        (apollonianSpinMod_surjective (4 * 2 ^ k) (h1 * g)).choose_spec
      let vg : Fin 4 → ℤ := apollonianSpinToSO lift *ᵥ v₀
      -- vg ≡ v0g [ZMOD 16] since red8 g = red8 g0 and 4 * 16 = 64 ∣ 2^8
      have hvg_mod16 : ∀ l : Fin 4, vg l ≡ v0g l [ZMOD 16] := by
        intro l
        have hlift0 : apollonianSpinMod (4 * 2 ^ k) lift0 = g0 :=
          (apollonianSpinMod_surjective (4 * 2 ^ k) g0).choose_spec
        have hmod64 : sl2GaussianMod (4 * 16) lift.val = sl2GaussianMod (4 * 16) lift0.val := by
          have h64_256 : 4 * 16 ∣ 2 ^ 8 := by norm_num
          have h1' : sl2GaussianMod (2 ^ 8) lift.val = sl2GaussianMod (2 ^ 8) lift0.val := by
            rw [← sl2GaussianMod_reduce_even hdvd8 lift.val,
              ← sl2GaussianMod_reduce_even hdvd8 lift0.val]
            change sl2ZiReduce hdvd8 (apollonianSpinMod (4 * 2 ^ k) lift).val =
              sl2ZiReduce hdvd8 (apollonianSpinMod (4 * 2 ^ k) lift0).val
            rw [hlift, hlift0]
            exact congr_arg Subtype.val hg_red
          rw [← sl2GaussianMod_reduce_even h64_256 lift.val,
            ← sl2GaussianMod_reduce_even h64_256 lift0.val, h1']
        exact apollonianSpinToSO_curv_modEq_four 16 v₀ lift lift0 hmod64 l
      -- Compute (p2LieMat m *ᵥ vg) i ≡ (p2LieMat m *ᵥ v0g) i [ZMOD 16]
      have hderiv_mod16 : (p2LieMat m *ᵥ vg) i ≡ (p2LieMat m *ᵥ v0g) i [ZMOD 16] := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        exact ((((hvg_mod16 0).mul_left _).add ((hvg_mod16 1).mul_left _)).add
          ((hvg_mod16 2).mul_left _)).add ((hvg_mod16 3).mul_left _)
      have hderiv_dvd : (2 ^ e : ℤ) ∣ (p2LieMat m *ᵥ vg) i := by
        have h2e_16 : (2 ^ e : ℤ) ∣ 16 := by
          have : 2 ^ e ∣ 2 ^ 4 := pow_dvd_pow 2 (by omega)
          exact_mod_cast this
        have hsub : (2 ^ e : ℤ) ∣ (p2LieMat m *ᵥ v0g) i - (p2LieMat m *ᵥ vg) i :=
          dvd_trans h2e_16 (Int.modEq_iff_dvd.mp hderiv_mod16)
        have heq : (p2LieMat m *ᵥ vg) i =
            (p2LieMat m *ᵥ v0g) i - ((p2LieMat m *ᵥ v0g) i - (p2LieMat m *ᵥ vg) i) := by ring
        rw [heq]
        exact dvd_sub he_dvd hsub
      have hderiv_ndvd : ¬ (2 ^ (e + 1) : ℤ) ∣ (p2LieMat m *ᵥ vg) i := by
        intro hd
        apply he_ndvd
        have h2e1_16 : (2 ^ (e + 1) : ℤ) ∣ 16 := by
          have : 2 ^ (e + 1) ∣ 2 ^ 4 := pow_dvd_pow 2 (by omega)
          exact_mod_cast this
        have hsub : (2 ^ (e + 1) : ℤ) ∣ (p2LieMat m *ᵥ v0g) i - (p2LieMat m *ᵥ vg) i :=
          dvd_trans h2e1_16 (Int.modEq_iff_dvd.mp hderiv_mod16)
        have heq : (p2LieMat m *ᵥ v0g) i =
            (p2LieMat m *ᵥ vg) i + ((p2LieMat m *ᵥ v0g) i - (p2LieMat m *ᵥ vg) i) := by ring
        rw [heq]
        exact dvd_add hd hsub
      rcases hderiv_dvd with ⟨cg, hcg⟩
      have hcg_odd : ¬ (2 : ℤ) ∣ cg := by
        intro ⟨d, hd⟩
        apply hderiv_ndvd
        refine ⟨d, ?_⟩
        rw [hcg, hd, pow_succ]
        ring
      -- Compute shift of apollonianSpinPhaseFull v₀ i (2^k) (h1 * g) mod 2^k
      let Hmat : Matrix (Fin 2) (Fin 2) GaussianInt :=
        varjuConjUInv * (1 + (⟨(2 ^ a : ℤ), 0⟩ : GaussianInt) • sl2BasisInt m) * varjuConjU
      have hlift1_mod : lift1.val.val.map (gaussianToZiMod (4 * 2 ^ k)) =
          (Hmat * lift.val.val).map (gaussianToZiMod (4 * 2 ^ k)) := by
        rw [Matrix.map_mul]
        have hl1 : lift1.val.val.map (gaussianToZiMod (4 * 2 ^ k)) = (h1 * g).val.val :=
          congr_arg (fun x : varjuGammaBar (4 * 2 ^ k) ↦ x.val.val) hlift1
        have hl : lift.val.val.map (gaussianToZiMod (4 * 2 ^ k)) = g.val.val :=
          congr_arg (fun x : varjuGammaBar (4 * 2 ^ k) ↦ x.val.val) hlift
        rw [hl1, hl]; rfl
      have h4shift : ∀ r c : Fin 4, spinIota4Int lift1.val.val r c ≡
          spinIota4Int (Hmat * lift.val.val) r c [ZMOD (4 * 2 ^ k : ℕ)] := by
        intro r c
        rw [← ZMod.intCast_eq_intCast_iff]
        let φ := gaussianToZiMod (4 * 2 ^ k)
        have hu_map : (varjuConjU * lift1.val.val * varjuConjUInv).map φ =
            (varjuConjU * (Hmat * lift.val.val) * varjuConjUInv).map φ := by
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hlift1_mod]
        have hu_re : ∀ r' c' : Fin 2,
            (((varjuConjU * lift1.val.val * varjuConjUInv) r' c').re : ZMod (4 * 2 ^ k)) =
            (((varjuConjU * (Hmat * lift.val.val) * varjuConjUInv) r' c').re : ZMod (4 * 2 ^ k)) :=
          fun r' c' ↦ congr_arg ZiMod.re (congr_fun (congr_fun hu_map r') c')
        have hu_im : ∀ r' c' : Fin 2,
            (((varjuConjU * lift1.val.val * varjuConjUInv) r' c').im : ZMod (4 * 2 ^ k)) =
            (((varjuConjU * (Hmat * lift.val.val) * varjuConjUInv) r' c').im : ZMod (4 * 2 ^ k)) :=
          fun r' c' ↦ congr_arg ZiMod.im (congr_fun (congr_fun hu_map r') c')
        have h0mod : ∀ r' c' : Fin 4,
            ((spinIota0Int (varjuConjU * lift1.val.val * varjuConjUInv) r' c' : ℤ) :
              ZMod (4 * 2 ^ k)) =
            ((spinIota0Int (varjuConjU * (Hmat * lift.val.val) * varjuConjUInv) r' c' : ℤ) :
              ZMod (4 * 2 ^ k)) := by
          intro r' c'
          fin_cases r' <;> fin_cases c' <;>
            simp only [spinIota0Int, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val',
              Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
              Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
            push_cast <;>
            simp only [hu_re, hu_im]
        simp only [spinIota4Int, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        congr 1
        exact h0mod s l
      -- Exact expansion of spinIota4Int (Hmat * lift.val.val)
      obtain ⟨Q, hQ⟩ := spinIota0Int_basis_linear m (2 ^ a : ℤ)
      have hU_conj : varjuConjU * (Hmat * lift.val.val) * varjuConjUInv =
          (1 + (⟨(2 ^ a : ℤ), 0⟩ : GaussianInt) • sl2BasisInt m) *
            (varjuConjU * lift.val.val * varjuConjUInv) := by
        dsimp only [Hmat]
        calc varjuConjU *
              (varjuConjUInv * (1 + (⟨(2 ^ a : ℤ), 0⟩ : GaussianInt) • sl2BasisInt m) *
                varjuConjU * lift.val.val) * varjuConjUInv
            = (varjuConjU * varjuConjUInv) *
                (1 + (⟨(2 ^ a : ℤ), 0⟩ : GaussianInt) • sl2BasisInt m) *
                (varjuConjU * lift.val.val * varjuConjUInv) := by
              simp only [Matrix.mul_assoc]
          _ = (1 + (⟨(2 ^ a : ℤ), 0⟩ : GaussianInt) • sl2BasisInt m) *
                (varjuConjU * lift.val.val * varjuConjUInv) := by
              rw [varjuConjU_mul_inv, Matrix.one_mul]
      have hcomm : spinIota0Int (varjuConjU * lift.val.val * varjuConjUInv) * spinConjJInv4 =
          spinConjJInv4 * apollonianSpinToSO lift := by
        have h4 : spinConjJ * spinIota0Int (varjuConjU * lift.val.val * varjuConjUInv) *
            spinConjJInv4 = (4 : ℤ) • apollonianSpinToSO lift :=
          (four_smul_apollonianSpinToSO lift).symm
        have hmul4 : (4 : ℤ) • (spinIota0Int (varjuConjU * lift.val.val * varjuConjUInv) *
              spinConjJInv4) =
            (4 : ℤ) • (spinConjJInv4 * apollonianSpinToSO lift) := by
          calc (4 : ℤ) • (spinIota0Int (varjuConjU * lift.val.val * varjuConjUInv) * spinConjJInv4)
              = ((4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) *
                  (spinIota0Int (varjuConjU * lift.val.val * varjuConjUInv) * spinConjJInv4) := by
                rw [smul_mul_assoc, Matrix.one_mul]
            _ = (spinConjJInv4 * spinConjJ) *
                  (spinIota0Int (varjuConjU * lift.val.val * varjuConjUInv) * spinConjJInv4) := by
                rw [spinConjJInv4_mul_spinConjJ]
            _ = spinConjJInv4 *
                  (spinConjJ * spinIota0Int (varjuConjU * lift.val.val * varjuConjUInv) *
                    spinConjJInv4) := by simp only [Matrix.mul_assoc]
            _ = spinConjJInv4 * ((4 : ℤ) • apollonianSpinToSO lift) := by rw [h4]
            _ = (4 : ℤ) • (spinConjJInv4 * apollonianSpinToSO lift) := by
                rw [mul_smul_comm]
        ext r c
        have hrc := congr_fun (congr_fun hmul4 r) c
        simp only [Matrix.smul_apply, smul_eq_mul] at hrc
        omega
      have hexpand4 : spinIota4Int (Hmat * lift.val.val) =
          (4 : ℤ) • apollonianSpinToSO lift +
            (2 ^ a : ℤ) • (p2LieMat m * apollonianSpinToSO lift) +
            ((2 ^ a : ℤ) ^ 2) • (spinConjJ * Q * spinConjJInv4 * apollonianSpinToSO lift) := by
        dsimp only [spinIota4Int]
        rw [hU_conj, spinIota0Int_mul, Matrix.mul_assoc, Matrix.mul_assoc, hcomm, hQ]
        simp only [add_mul, mul_add, Matrix.one_mul, smul_mul_assoc,
          mul_smul_comm, ← Matrix.mul_assoc]
        rw [spinConjJ_mul_p2SpinD_mul_inv4]
        have hJJ : spinConjJ * spinConjJInv4 = (4 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
          decide
        rw [hJJ, smul_mul_assoc, Matrix.one_mul]
      have hphase1_mod : apollonianSpinPhaseFull v₀ i (2 ^ k) (h1 * g) ≡
          apollonianSpinPhaseFull v₀ i (2 ^ k) g + cg * (2 ^ (k - 1) : ℕ) [ZMOD (2 ^ k : ℕ)] := by
        have h4_eq_l1 : 4 * (apollonianSpinToSO lift1 *ᵥ v₀) i =
            (spinIota4Int lift1.val.val *ᵥ v₀) i := by
          have h4 := four_smul_apollonianSpinToSO lift1
          have hmv := congr_arg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ (M *ᵥ v₀) i) h4
          rw [Matrix.smul_mulVec] at hmv
          simpa [Pi.smul_apply, smul_eq_mul] using hmv
        have h4_mod_vec : (spinIota4Int lift1.val.val *ᵥ v₀) i ≡
            (spinIota4Int (Hmat * lift.val.val) *ᵥ v₀) i [ZMOD (4 * 2 ^ k : ℕ)] := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
          exact (((((h4shift i 0).mul_right _).add ((h4shift i 1).mul_right _)).add
            ((h4shift i 2).mul_right _)).add ((h4shift i 3).mul_right _))
        have hquad_dvd : ((4 * 2 ^ k : ℕ) : ℤ) ∣ ((2 ^ a : ℤ) ^ 2) := by
          have hnat : 4 * 2 ^ k ∣ 2 ^ (2 * a) := by rw [hpow]; exact pow_dvd_pow 2 h2a
          have heq : ((2 ^ a : ℤ) ^ 2 : ℤ) = ((2 ^ (2 * a) : ℕ) : ℤ) := by
            push_cast; rw [← pow_mul, mul_comm a 2]
          rw [heq]; exact_mod_cast hnat
        have h4_rhs : (spinIota4Int (Hmat * lift.val.val) *ᵥ v₀) i ≡
            4 * (vg i + cg * (2 ^ (k - 1) : ℕ)) [ZMOD (4 * 2 ^ k : ℕ)] := by
          rw [hexpand4]
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [← Matrix.mulVec_mulVec v₀ (p2LieMat m) (apollonianSpinToSO lift)]
          change 4 * vg i + (2 ^ a : ℤ) * (p2LieMat m *ᵥ vg) i +
              (2 ^ a : ℤ) ^ 2 *
                ((spinConjJ * Q * spinConjJInv4 * apollonianSpinToSO lift) *ᵥ v₀) i ≡
            4 * (vg i + cg * (2 ^ (k - 1) : ℕ)) [ZMOD (4 * 2 ^ k : ℕ)]
          rw [hcg]
          have hpow_ae : (2 ^ a : ℤ) * (2 ^ e : ℤ) = 4 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
            have hnat : 2 ^ a * 2 ^ e = 4 * 2 ^ (k - 1) := by
              rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
              congr 1; omega
            exact_mod_cast hnat
          have hlin : 4 * vg i + (2 ^ a : ℤ) * ((2 ^ e : ℤ) * cg) =
              4 * (vg i + cg * ((2 ^ (k - 1) : ℕ) : ℤ)) := by
            calc 4 * vg i + (2 ^ a : ℤ) * ((2 ^ e : ℤ) * cg)
                = 4 * vg i + ((2 ^ a : ℤ) * (2 ^ e : ℤ)) * cg := by ring
              _ = 4 * vg i + (4 * ((2 ^ (k - 1) : ℕ) : ℤ)) * cg := by rw [hpow_ae]
              _ = 4 * (vg i + cg * ((2 ^ (k - 1) : ℕ) : ℤ)) := by ring
          rw [hlin, Int.modEq_iff_dvd]
          refine ⟨-((2 ^ a : ℤ) ^ 2 / ((4 * 2 ^ k : ℕ) : ℤ)) *
              ((spinConjJ * Q * spinConjJInv4 * apollonianSpinToSO lift) *ᵥ v₀) i, ?_⟩
          rcases hquad_dvd with ⟨q0, hq0⟩
          have hpos : ((4 * 2 ^ k : ℕ) : ℤ) ≠ 0 := by positivity
          rw [hq0, Int.mul_ediv_cancel_left _ hpos]
          ring
        have h4_all := (h4_mod_vec.trans h4_rhs)
        rw [← h4_eq_l1, Int.modEq_iff_dvd] at h4_all
        rw [Int.modEq_iff_dvd]
        have hdvd4 : (4 : ℤ) * ((2 ^ k : ℕ) : ℤ) ∣
            4 * ((vg i + cg * ((2 ^ (k - 1) : ℕ) : ℤ)) -
              (apollonianSpinToSO lift1 *ᵥ v₀) i) := by
          simpa [Nat.cast_mul, mul_sub] using h4_all
        exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd4
      have hcongr := ramanujanSum_modEq (Nat.one_le_pow k 2 (by norm_num))
        (hphase1_mod.sub_right n)
      have hshift_sum := ramanujanSum_prime_pow_shift_sum_eq_zero (p := 2) (k := k)
        Nat.prime_two (by omega) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n) cg hcg_odd
      have hrange2 : ∑ b ∈ Finset.range 2,
          ramanujanSum (2 ^ k)
            (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n +
              (b : ℤ) * cg * ((2 ^ (k - 1) : ℕ) : ℤ)) =
          ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n) +
            ramanujanSum (2 ^ k)
              (apollonianSpinPhaseFull v₀ i (2 ^ k) g + cg * ((2 ^ (k - 1) : ℕ) : ℤ) - n) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul]
        congr 2; ring
      rw [hcongr, ← hrange2]
      exact hshift_sum
    have h2S : (2 : ℂ) * ∑ g ∈ fib,
        ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n) = 0 := by
      set S := ∑ g ∈ fib, ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n)
      calc (2 : ℂ) * S = S + S := two_mul S
        _ = S + ∑ g ∈ fib,
              ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) (h1 * g) - n) := by
            rw [← hbij]
        _ = ∑ g ∈ fib, (ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n) +
              ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) (h1 * g) - n)) :=
            (Finset.sum_add_distrib).symm
        _ = 0 := Finset.sum_eq_zero hpair_zero
    exact (mul_eq_zero.mp h2S).resolve_left (by norm_num)
  · change ∑ g ∈ fib, ramanujanSum (2 ^ k) (apollonianSpinPhaseFull v₀ i (2 ^ k) g - n) = 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]

end Papers.arxiv_1205_4416
