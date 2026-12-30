/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeriesTrunc
import Papers.arxiv_1205_4416.SingularSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Truncated Singular Series over All Odd Moduli (`p = 3` + CRT)

Extends `ApollonianSingularSeriesCRT`, `ApollonianPrimePowerVanishing`, and
`ApollonianSingularSeriesTrunc` from moduli coprime to `6` to **all odd moduli `q ≥ 1`**:
- `varjuGammaBar_map_sl2ZiReduce`:
  `Subgroup.map (sl2ZiReduce hd) (varjuGammaBar q) = varjuGammaBar d`,
- `varjuGammaBarCRTEquivOdd`: CRT equivalence
  `varjuGammaBar (q₁ * q₂) ≃ varjuGammaBar q₁ × varjuGammaBar q₂` for all coprime odd `q₁, q₂ ≥ 1`
  with `Nat.Coprime q₂ 6`,
- `apollonianLocalDensity_mul_odd`: CRT multiplicativity across `(q₁, q₂)` for odd `q₁` and
  `Nat.Coprime q₂ 6`,
- `apollonianLocalDensity_eq_zero_of_odd_not_squarefree`: vanishing for every odd non-squarefree
  `q ≥ 1` (including all multiples of `9`),
- `one_add_apollonianLocalDensity_prime_eq_count`: exact Ramanujan-sum orthogonality at any prime
  `p`, giving `1 + apollonianLocalDensity v₀ i n 3 ≥ 3 / |varjuGammaBar 3| > 0` whenever `n` is
  locally represented modulo `3`, and
- `apollonian_singularSeries_odd_lower`: unconditional truncated singular-series lower bound
  `c_S * n ^ (-ε) ≤ Re(∑_{1 ≤ q < Q₀, Odd q} apollonianLocalDensity v₀ i n q)` whenever `n` is
  locally represented modulo `3` and `C_Q * n ^ (4 * ε) ≤ Q₀`.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-! ### 1. Reduction Surjectivity & General Odd CRT Equivalence for `varjuGammaBar` -/

private lemma sl2ZiReduce_varjuG1_odd {d q : ℕ} (hd : d ∣ q) :
    sl2ZiReduce hd (varjuG1 q) = varjuG1 d := by
  ext r c
  · fin_cases r <;> fin_cases c
    · exact map_one _
    · exact congr_arg ZiMod.re (show ziModReduce hd (4 : ZiMod q) = 4 from map_ofNat _ 4)
    · exact map_zero _
    · exact map_one _
  · fin_cases r <;> fin_cases c <;> exact map_zero _

private lemma sl2ZiReduce_varjuG2_odd {d q : ℕ} (hd : d ∣ q) :
    sl2ZiReduce hd (varjuG2 q) = varjuG2 d := by
  ext r c
  · fin_cases r <;> fin_cases c
    · exact map_one _
    · exact map_zero _
    · exact map_one _
    · exact map_one _
  · fin_cases r <;> fin_cases c <;> exact map_zero _

private lemma sl2ZiReduce_comp_odd {a b c : ℕ} (hab : a ∣ b) (hbc : b ∣ c)
    (g : SpecialLinearGroup (Fin 2) (ZiMod c)) :
    sl2ZiReduce hab (sl2ZiReduce hbc g) = sl2ZiReduce (hab.trans hbc) g := by
  ext r c'
  · simp only [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
    exact congr_fun (congr_arg DFunLike.coe (ZMod.castHom_comp hab hbc)) _
  · simp only [sl2ZiReduce, ziModReduce, SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
    exact congr_fun (congr_arg DFunLike.coe (ZMod.castHom_comp hab hbc)) _

/-- For every `d ∣ q`, reduction `sl2ZiReduce hd` maps `varjuGammaBar q` onto `varjuGammaBar d`. -/
theorem varjuGammaBar_map_sl2ZiReduce {d q : ℕ} (hd : d ∣ q) :
    Subgroup.map (sl2ZiReduce hd) (varjuGammaBar q) = varjuGammaBar d := by
  dsimp only [varjuGammaBar]
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩
    · left; exact sl2ZiReduce_varjuG1_odd hd
    · right; left; exact sl2ZiReduce_varjuG2_odd hd
    · right; right; exact sl2ZiReduce_varjuG3 hd
  · rintro (rfl | rfl | rfl)
    · exact ⟨varjuG1 q, Or.inl rfl, sl2ZiReduce_varjuG1_odd hd⟩
    · exact ⟨varjuG2 q, Or.inr (Or.inl rfl), sl2ZiReduce_varjuG2_odd hd⟩
    · exact ⟨varjuG3 q, Or.inr (Or.inr rfl), sl2ZiReduce_varjuG3 hd⟩

/-- For every `d ∣ q` and `g ∈ varjuGammaBar q`, its reduction lies in `varjuGammaBar d`. -/
lemma sl2ZiReduce_mem_varjuGammaBar {d q : ℕ} (hd : d ∣ q)
    {g : SpecialLinearGroup (Fin 2) (ZiMod q)} (hg : g ∈ varjuGammaBar q) :
    sl2ZiReduce hd g ∈ varjuGammaBar d := by
  rw [← varjuGammaBar_map_sl2ZiReduce hd]
  exact ⟨g, hg, rfl⟩

/-- For every `d ∣ q` and `h ∈ varjuGammaBar d`, there exists a lift `g ∈ varjuGammaBar q`. -/
lemma exists_lift_varjuGammaBar {d q : ℕ} (hd : d ∣ q)
    {h : SpecialLinearGroup (Fin 2) (ZiMod d)} (hh : h ∈ varjuGammaBar d) :
    ∃ g ∈ varjuGammaBar q, sl2ZiReduce hd g = h := by
  rw [← varjuGammaBar_map_sl2ZiReduce hd] at hh
  exact hh

lemma sl2ZiCRTEquiv_symm_mem_varjuGammaBar {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hodd1 : Odd q₁) (hcop : Nat.Coprime q₁ q₂) (hcop2 : Nat.Coprime q₂ 6)
    (p : varjuGammaBar q₁ × varjuGammaBar q₂) :
    (sl2ZiCRTEquiv hcop).symm (p.1.val, p.2.val) ∈ varjuGammaBar (q₁ * q₂) := by
  have hodd2 : Odd q₂ := Nat.coprime_two_right.mp (hcop2.coprime_dvd_right (by norm_num))
  have hodd12 : Odd (q₁ * q₂) := hodd1.mul hodd2
  have h12_pos : 1 ≤ q₁ * q₂ := Nat.mul_pos hq₁ hq₂
  have : NeZero (q₁ * q₂) := ⟨by omega⟩
  let g := (sl2ZiCRTEquiv hcop).symm (p.1.val, p.2.val)
  obtain ⟨h₁, hh₁_mem, hh₁_red⟩ := exists_lift_varjuGammaBar (dvd_mul_right q₁ q₂) p.1.property
  have hg_red1 : sl2ZiReduce (dvd_mul_right q₁ q₂) g = p.1.val :=
    congr_arg Prod.fst ((sl2ZiCRTEquiv hcop).right_inv (p.1.val, p.2.val))
  have hker1 : sl2ZiReduce (dvd_mul_right q₁ q₂) (g * h₁⁻¹) = 1 := by
    rw [map_mul, map_inv, hg_red1, hh₁_red, mul_inv_cancel]
  have hcop2_768 : Nat.Coprime q₂ (2 ^ 8 * 3) := by
    have h2 : Nat.Coprime q₂ 2 := hcop2.coprime_dvd_right (by norm_num)
    have h3 : Nat.Coprime q₂ 3 := hcop2.coprime_dvd_right (by norm_num)
    exact (h2.pow_right 8).mul_right h3
  have hgcd_dvd : Nat.gcd (q₁ * q₂) (2 ^ 8 * 3) ∣ q₁ := by
    rw [Nat.Coprime.gcd_mul_right_cancel q₁ hcop2_768]
    exact Nat.gcd_dvd_left q₁ (2 ^ 8 * 3)
  have hker : sl2ZiReduce (Nat.gcd_dvd_left (q₁ * q₂) (2 ^ 8 * 3)) (g * h₁⁻¹) = 1 := by
    rw [← sl2ZiReduce_comp_odd hgcd_dvd (dvd_mul_right q₁ q₂) (g * h₁⁻¹), hker1, map_one]
  have hgh_mem : g * h₁⁻¹ ∈ varjuGammaBar (q₁ * q₂) :=
    inVarjuAk_mem_varjuGammaBar_of_odd hodd12 72 (g * h₁⁻¹)
      (lemma_A_4_full_ker (q₁ * q₂) h12_pos (g * h₁⁻¹) hker)
  have hmul_eq : (g * h₁⁻¹) * h₁ = g := inv_mul_cancel_right g h₁
  change g ∈ varjuGammaBar (q₁ * q₂)
  rw [← hmul_eq]
  exact (varjuGammaBar (q₁ * q₂)).mul_mem hgh_mem hh₁_mem

/-- **General Odd CRT Equivalence for `varjuGammaBar`**:
for any coprime odd `q₁, q₂ ≥ 1` with `Nat.Coprime q₂ 6`,
`varjuGammaBar (q₁ * q₂) ≃ varjuGammaBar q₁ × varjuGammaBar q₂`. -/
@[expose] def varjuGammaBarCRTEquivOdd {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hodd1 : Odd q₁) (hcop : Nat.Coprime q₁ q₂) (hcop2 : Nat.Coprime q₂ 6) :
    varjuGammaBar (q₁ * q₂) ≃ varjuGammaBar q₁ × varjuGammaBar q₂ where
  toFun g :=
    (⟨(sl2ZiCRTEquiv hcop g.val).1,
        sl2ZiReduce_mem_varjuGammaBar (dvd_mul_right q₁ q₂) g.property⟩,
      ⟨(sl2ZiCRTEquiv hcop g.val).2,
        sl2ZiReduce_mem_varjuGammaBar (dvd_mul_left q₂ q₁) g.property⟩)
  invFun p :=
    ⟨(sl2ZiCRTEquiv hcop).symm (p.1.val, p.2.val),
      sl2ZiCRTEquiv_symm_mem_varjuGammaBar hq₁ hq₂ hodd1 hcop hcop2 p⟩
  left_inv g := Subtype.ext ((sl2ZiCRTEquiv hcop).left_inv g.val)
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext (congr_arg Prod.fst ((sl2ZiCRTEquiv hcop).right_inv (p.1.val, p.2.val)))
    · exact Subtype.ext (congr_arg Prod.snd ((sl2ZiCRTEquiv hcop).right_inv (p.1.val, p.2.val)))

/-! ### 2. Odd CRT Multiplicativity & Non-Squarefree Vanishing -/

private lemma sl2ZiReduce_sl2GaussianMod_odd {d q : ℕ} (hd : d ∣ q)
    (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    sl2ZiReduce hd (sl2GaussianMod q g) = sl2GaussianMod d g := by
  apply SpecialLinearGroup.ext
  intro r c
  ext
  · change ZMod.castHom hd (ZMod d) ((g.val r c).re : ZMod q) = ((g.val r c).re : ZMod d)
    simp
  · change ZMod.castHom hd (ZMod d) ((g.val r c).im : ZMod q) = ((g.val r c).im : ZMod d)
    simp

/-- **CRT Multiplicativity of `apollonianLocalDensity` on Odd Moduli**:
for coprime odd `q₁, q₂ ≥ 1` with `Nat.Coprime q₂ 6`, `apollonianLocalDensity` factors
multiplicatively across `q₁ * q₂`. -/
theorem apollonianLocalDensity_mul_odd (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hodd1 : Odd q₁)
    (hcop : Nat.Coprime q₁ q₂) (hcop2 : Nat.Coprime q₂ 6)
    [inst12 : Fintype (varjuGammaBar (q₁ * q₂))] [inst1 : Fintype (varjuGammaBar q₁)]
    [inst2 : Fintype (varjuGammaBar q₂)] :
    apollonianLocalDensity v₀ i n (q₁ * q₂) =
      apollonianLocalDensity v₀ i n q₁ * apollonianLocalDensity v₀ i n q₂ := by
  have hodd2 : Odd q₂ := Nat.coprime_two_right.mp (hcop2.coprime_dvd_right (by norm_num))
  let e := varjuGammaBarCRTEquivOdd hq₁ hq₂ hodd1 hcop hcop2
  let G₀ : ∀ q, Finset (varjuGammaBar q) := fun q ↦
    if h : q = q₁ * q₂ then h ▸ @Finset.univ (varjuGammaBar (q₁ * q₂)) inst12
    else if h : q = q₁ then h ▸ @Finset.univ (varjuGammaBar q₁) inst1
    else if h : q = q₂ then h ▸ @Finset.univ (varjuGammaBar q₂) inst2
    else ∅
  have heq_univ : ∀ {a b : ℕ} (h : b = a) (i₁ : Fintype (varjuGammaBar a))
      (i₂ : Fintype (varjuGammaBar b)),
      (h ▸ @Finset.univ (varjuGammaBar a) i₁) = @Finset.univ (varjuGammaBar b) i₂ := by
    rintro a _ rfl i₁ i₂
    exact Finset.ext fun _ ↦ by simp
  have hG12 : G₀ (q₁ * q₂) = @Finset.univ (varjuGammaBar (q₁ * q₂)) inst12 := by
    simp [G₀]
  have hG1 : G₀ q₁ = @Finset.univ (varjuGammaBar q₁) inst1 := by
    dsimp only [G₀]
    split_ifs with h1 h2
    · exact heq_univ h1 inst12 inst1
    · rfl
    · exact (h2 rfl).elim
    · exact (h2 rfl).elim
  have hG2 : G₀ q₂ = @Finset.univ (varjuGammaBar q₂) inst2 := by
    dsimp only [G₀]
    split_ifs with h1 h2 h3
    · exact heq_univ h1 inst12 inst2
    · exact heq_univ h2 inst1 inst2
    · rfl
    · exact (h3 rfl).elim
  have hmul := localModularDensity_mul_coprime (Γ₀ := fun q ↦ varjuGammaBar q)
    (G₀ := G₀)
    (phase := fun q g ↦ apollonianSpinPhase v₀ i q g - n)
    hq₁ hq₂ hcop e
    (fun _ ↦ by simp [hG12, hG1, hG2])
    (fun g _ ↦ by
      let gLift := (apollonianSpinMod_surjective (q₁ * q₂) g).choose
      have hgLift : apollonianSpinMod (q₁ * q₂) gLift = g :=
        (apollonianSpinMod_surjective (q₁ * q₂) g).choose_spec
      have hred1 : apollonianSpinMod q₁ gLift = (e g).1 := by
        apply Subtype.ext
        change sl2GaussianMod q₁ gLift.val = sl2ZiReduce (dvd_mul_right q₁ q₂) g.val
        rw [← hgLift]
        exact (sl2ZiReduce_sl2GaussianMod_odd (dvd_mul_right q₁ q₂) gLift.val).symm
      have hcong := apollonianSpinToSO_curv_modEq_phase v₀ i q₁ hodd1 gLift
      rw [hred1] at hcong
      exact hcong.sub_right n)
    (fun g _ ↦ by
      let gLift := (apollonianSpinMod_surjective (q₁ * q₂) g).choose
      have hgLift : apollonianSpinMod (q₁ * q₂) gLift = g :=
        (apollonianSpinMod_surjective (q₁ * q₂) g).choose_spec
      have hred2 : apollonianSpinMod q₂ gLift = (e g).2 := by
        apply Subtype.ext
        change sl2GaussianMod q₂ gLift.val = sl2ZiReduce (dvd_mul_left q₂ q₁) g.val
        rw [← hgLift]
        exact (sl2ZiReduce_sl2GaussianMod_odd (dvd_mul_left q₂ q₁) gLift.val).symm
      have hcong := apollonianSpinToSO_curv_modEq_phase v₀ i q₂ hodd2 gLift
      rw [hred2] at hcong
      exact hcong.sub_right n)
  dsimp only [apollonianLocalDensity]
  rw [hG12, hG1, hG2] at hmul
  exact hmul

/-- **Unconditional Non-Squarefree Vanishing over ALL Odd Moduli**:
for every odd `q ≥ 1` that is not squarefree (including all multiples of `9`),
`apollonianLocalDensity v₀ i n q = 0`. -/
theorem apollonianLocalDensity_eq_zero_of_odd_not_squarefree {q : ℕ} (hq : 1 ≤ q)
    (hodd : Odd q) (hnsq : ¬ Squarefree q)
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → p ∣ q → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    (i : Fin 4) (n : ℤ) :
    apollonianLocalDensity0 v₀ i n q = 0 := by
  have hq0 : q ≠ 0 := by omega
  by_cases h3 : 3 ^ 2 ∣ q
  · let k := q.factorization 3
    have hk_ge2 : 2 ≤ k := by
      have hp3 : Nat.Prime 3 := by decide
      have h1 : (3 ^ 2).factorization 3 ≤ q.factorization 3 :=
        (Nat.factorization_le_iff_dvd (by norm_num) hq0).mpr h3 3
      rw [Nat.Prime.factorization_pow hp3, Finsupp.single_eq_same] at h1
      exact h1
    let q₁ := 3 ^ k
    let q₂ := q / q₁
    have hq₁_dvd : q₁ ∣ q := Nat.ordProj_dvd q 3
    have hq_eq : q = q₁ * q₂ := (Nat.mul_div_cancel' hq₁_dvd).symm
    have hq₁_pos : 1 ≤ q₁ := Nat.one_le_pow k 3 (by decide)
    have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hq₁_dvd) hq₁_pos
    have hodd1 : Odd q₁ := (by decide : Odd 3).pow
    have hodd2 : Odd q₂ := by
      have : Odd (q₁ * q₂) := hq_eq ▸ hodd
      exact (Nat.odd_mul.mp this).2
    have hndvd3 : ¬ 3 ∣ q₂ := Nat.not_dvd_ordCompl (by decide : Nat.Prime 3) hq0
    have hcop12 : Nat.Coprime q₁ q₂ :=
      Nat.Coprime.pow_left k ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hndvd3)
    have hcop2_6 : Nat.Coprime q₂ 6 := by
      have h2 : Nat.Coprime q₂ 2 := Nat.coprime_two_right.mpr hodd2
      have h3c : Nat.Coprime q₂ 3 :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hndvd3).symm
      simpa [show (6 : ℕ) = 2 * 3 by norm_num] using h2.mul_right h3c
    have : NeZero q₁ := ⟨by omega⟩
    have : NeZero q₂ := ⟨by omega⟩
    have : NeZero (q₁ * q₂) := ⟨by rw [← hq_eq]; exact hq0⟩
    have : Finite (varjuGammaBar q₁) := finite_varjuGammaBar_of_neZero q₁
    have : Finite (varjuGammaBar q₂) := finite_varjuGammaBar_of_neZero q₂
    have : Finite (varjuGammaBar (q₁ * q₂)) := finite_varjuGammaBar_of_neZero (q₁ * q₂)
    let : Fintype (varjuGammaBar q₁) := Fintype.ofFinite _
    let : Fintype (varjuGammaBar q₂) := Fintype.ofFinite _
    let : Fintype (varjuGammaBar (q₁ * q₂)) := Fintype.ofFinite _
    have hmul := apollonianLocalDensity_mul_odd v₀ i n hq₁_pos hq₂_pos hodd1 hcop12 hcop2_6
    have h3_dvd_q : 3 ∣ q := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans h3
    have hzero : apollonianLocalDensity v₀ i n q₁ = 0 :=
      apollonianLocalDensity_prime_pow_eq_zero (by decide) (by decide) hk_ge2 v₀ hdesc
        (hprim 3 (by decide) h3_dvd_q) i n
    rw [hq_eq, apollonianLocalDensity0_eq v₀ i n (by rw [← hq_eq]; exact hq0), hmul, hzero,
      zero_mul]
  · by_cases h3_1 : 3 ∣ q
    · let q₂ := q / 3
      have hq_eq : q = 3 * q₂ := (Nat.mul_div_cancel' h3_1).symm
      have hq₂_pos : 1 ≤ q₂ := Nat.div_pos (Nat.le_of_dvd (by omega) h3_1) (by decide)
      have hodd2 : Odd q₂ := (Nat.odd_mul.mp (hq_eq ▸ hodd)).2
      have hndvd3 : ¬ 3 ∣ q₂ := by
        intro hd
        apply h3
        rw [hq_eq, show (3 ^ 2 : ℕ) = 3 * 3 by norm_num]
        exact mul_dvd_mul_left 3 hd
      have hcop12 : Nat.Coprime 3 q₂ :=
        (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hndvd3
      have hcop2_6 : Nat.Coprime q₂ 6 := by
        have h2 : Nat.Coprime q₂ 2 := Nat.coprime_two_right.mpr hodd2
        have h3c : Nat.Coprime q₂ 3 := hcop12.symm
        simpa [show (6 : ℕ) = 2 * 3 by norm_num] using h2.mul_right h3c
      have hnsq2 : ¬ Squarefree q₂ := by
        intro hsq2
        apply hnsq
        rw [hq_eq]
        exact (Nat.squarefree_mul hcop12).mpr ⟨(by decide : Nat.Prime 3).squarefree, hsq2⟩
      have : NeZero q₂ := ⟨by omega⟩
      have : NeZero (3 * q₂) := ⟨by rw [← hq_eq]; exact hq0⟩
      have : Finite (varjuGammaBar 3) := finite_varjuGammaBar_of_neZero 3
      have : Finite (varjuGammaBar q₂) := finite_varjuGammaBar_of_neZero q₂
      have : Finite (varjuGammaBar (3 * q₂)) := finite_varjuGammaBar_of_neZero (3 * q₂)
      let : Fintype (varjuGammaBar 3) := Fintype.ofFinite _
      let : Fintype (varjuGammaBar q₂) := Fintype.ofFinite _
      let : Fintype (varjuGammaBar (3 * q₂)) := Fintype.ofFinite _
      have hmul := apollonianLocalDensity_mul_odd v₀ i n (by decide) hq₂_pos (by decide)
        hcop12 hcop2_6
      have hzero : apollonianLocalDensity0 v₀ i n q₂ = 0 :=
        apollonianLocalDensity_eq_zero_of_not_squarefree hq₂_pos hcop2_6 hnsq2 v₀ hdesc
          (fun p hp hpdvd ↦ hprim p hp (hpdvd.trans (hq_eq ▸ dvd_mul_left q₂ 3))) i n
      rw [apollonianLocalDensity0_eq v₀ i n (by omega)] at hzero
      rw [hq_eq, apollonianLocalDensity0_eq v₀ i n (by rw [← hq_eq]; exact hq0), hmul, hzero,
        mul_zero]
    · have hcop6 : Nat.Coprime q 6 := by
        have h2 : Nat.Coprime q 2 := Nat.coprime_two_right.mpr hodd
        have h3c : Nat.Coprime q 3 :=
          ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3_1).symm
        simpa [show (6 : ℕ) = 2 * 3 by norm_num] using h2.mul_right h3c
      exact apollonianLocalDensity_eq_zero_of_not_squarefree hq hcop6 hnsq v₀ hdesc hprim i n

/-! ### 3. Exact Prime Local Factor Formula & Mod-3 Positivity -/

private lemma one_add_ramanujanSum_prime {p : ℕ} (hp : Nat.Prime p) (x : ℤ) :
    1 + ramanujanSum p x = if (p : ℤ) ∣ x then (p : ℂ) else 0 := by
  have hp_pos : 0 < p := hp.pos
  have hfilt : (Finset.range p).filter (fun r ↦ Nat.Coprime r p) = (Finset.range p).erase 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hcop⟩
      refine ⟨?_, hr⟩
      intro hr0; subst hr0
      simp only [Nat.coprime_zero_left] at hcop
      exact hp.ne_one hcop
    · rintro ⟨hr0, hr⟩
      refine ⟨hr, ?_⟩
      exact (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        hr0 (Nat.eq_zero_of_dvd_of_lt hdvd hr)).symm
  dsimp only [ramanujanSum]
  rw [hfilt]
  have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp_pos
  have hsum_all : (1 : ℂ) + ∑ r ∈ (Finset.range p).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * x : ℤ) : ℝ) / (p : ℝ)) =
      ∑ r ∈ Finset.range p,
        Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * x : ℤ) : ℝ) / (p : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ h0_mem]
    simp
  rw [hsum_all]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℝ) / (p : ℝ))
  have hpow : ∀ r ∈ Finset.range p,
      Complex.exp (2 * Real.pi * Complex.I * (((r : ℤ) * x : ℤ) : ℝ) / (p : ℝ)) = ζ ^ r := by
    intro r _
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl hpow]
  by_cases hdvd : (p : ℤ) ∣ x
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨k, rfl⟩
    have hζ1 : ζ = 1 := by
      dsimp only [ζ]
      rw [Complex.exp_eq_one_iff]
      refine ⟨k, ?_⟩
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast; field_simp [hpC]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hxC : (x : ℂ) = ((p : ℤ) * k : ℤ) := by
        have h2 : (2 * Real.pi * Complex.I) * ((x : ℂ) / (p : ℂ)) =
            (2 * Real.pi * Complex.I) * (k : ℂ) := by
          have hstep : 2 * ↑Real.pi * Complex.I * (x : ℂ) / (p : ℂ) =
              (2 * ↑Real.pi * Complex.I) * ((x : ℂ) / (p : ℂ)) := by ring
          rw [← hstep]
          have hk' : 2 * ↑Real.pi * Complex.I * (x : ℂ) / (p : ℂ) =
              (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by simpa using hk
          rw [hk']; ring
        have h3 := (div_eq_iff hpC).mp (mul_left_cancel₀ hpi h2)
        push_cast; rw [h3]; ring
      exact hdvd ⟨k, Int.cast_injective (α := ℂ) hxC⟩
    have hζp : ζ ^ p = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
      refine ⟨x, ?_⟩
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      push_cast; field_simp [hpC]
    have hgeom := geom_sum_mul ζ p
    rw [hζp, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- **Exact Prime Local Factor Identity**: for any prime `p`,
$$1 + \mathrm{apollonianLocalDensity}(v_0, i, n, p)
  = \frac{p}{|\bar\Gamma_p|} \cdot \#\{g \in \bar\Gamma_p :
    \mathrm{apollonianSpinPhase}(v_0, i, p, g) \equiv n \pmod p\}.$$ -/
theorem one_add_apollonianLocalDensity_prime_eq_count {p : ℕ} (hp : Nat.Prime p)
    [Fintype (varjuGammaBar p)] (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ) :
    1 + apollonianLocalDensity v₀ i n p =
      ((p : ℂ) / (Fintype.card (varjuGammaBar p) : ℂ)) *
        (((Finset.univ : Finset (varjuGammaBar p)).filter
          (fun g ↦ apollonianSpinPhase v₀ i p g ≡ n [ZMOD p])).card : ℂ) := by
  have hne : (Finset.univ : Finset (varjuGammaBar p)).Nonempty := ⟨1, Finset.mem_univ _⟩
  have hcard_ne : (Fintype.card (varjuGammaBar p) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  dsimp only [apollonianLocalDensity, localModularDensity]
  have h1 : (1 : ℂ) = (1 / (Fintype.card (varjuGammaBar p) : ℂ)) *
      ∑ _g : varjuGammaBar p, (1 : ℂ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div,
      inv_mul_cancel₀ hcard_ne]
  conv_lhs => arg 1; rw [h1]
  rw [Finset.card_univ, ← mul_add, ← Finset.sum_add_distrib]
  have hterm : ∀ g : varjuGammaBar p,
      1 + ramanujanSum p (apollonianSpinPhase v₀ i p g - n) =
        if apollonianSpinPhase v₀ i p g ≡ n [ZMOD p] then (p : ℂ) else 0 := by
    intro g
    rw [one_add_ramanujanSum_prime hp]
    simp only [Int.modEq_iff_dvd, dvd_sub_comm]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  ring

/-- **Mod-3 Local Factor Positivity**: if `n` is locally represented modulo `3` by
`varjuGammaBar 3`, then `3 / |varjuGammaBar 3| ≤ 1 + (apollonianLocalDensity v₀ i n 3).re`. -/
theorem one_add_apollonianLocalDensity_three_ge (inst : Fintype (varjuGammaBar 3))
    (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (hrep3 : ∃ g : varjuGammaBar 3, apollonianSpinPhase v₀ i 3 g ≡ n [ZMOD 3]) :
    (3 : ℝ) / (@Fintype.card (varjuGammaBar 3) inst : ℝ) ≤
      1 + (@apollonianLocalDensity v₀ i n 3 inst).re := by
  let _ : Fintype (varjuGammaBar 3) := inst
  have heq := one_add_apollonianLocalDensity_prime_eq_count (by decide : Nat.Prime 3) v₀ i n
  have hre := congr_arg Complex.re heq
  have hcast : (((3 : ℕ) : ℂ) / (Fintype.card (varjuGammaBar 3) : ℂ) *
      (((Finset.univ : Finset (varjuGammaBar 3)).filter
        (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ n [ZMOD (3 : ℕ)])).card : ℂ)).re =
      ((3 : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ)) *
      (((Finset.univ : Finset (varjuGammaBar 3)).filter
        (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ n [ZMOD 3])).card : ℝ) := by
    have h1 : (((3 : ℕ) : ℂ) / (Fintype.card (varjuGammaBar 3) : ℂ) *
        (((Finset.univ : Finset (varjuGammaBar 3)).filter
          (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ n [ZMOD (3 : ℕ)])).card : ℂ)) =
        (((3 : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ) *
        (((Finset.univ : Finset (varjuGammaBar 3)).filter
          (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ n [ZMOD 3])).card : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.ofReal_re]
  rw [Complex.add_re, Complex.one_re, hcast] at hre
  change (3 : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ) ≤
    1 + (apollonianLocalDensity v₀ i n 3).re
  rw [hre]
  obtain ⟨g₀, hg₀⟩ := hrep3
  have hcard_ge : (1 : ℝ) ≤
      (((Finset.univ : Finset (varjuGammaBar 3)).filter
        (fun g ↦ apollonianSpinPhase v₀ i 3 g ≡ n [ZMOD 3])).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀⟩⟩
  have hpos : (0 : ℝ) ≤ (3 : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ) := by positivity
  calc (3 : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ)
      = (3 : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ) * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard_ge hpos

/-! ### 4. Unconditional Truncated Singular Series Lower Bound over All Odd Moduli -/

/-- Exact decomposition of the odd-modulus truncated singular series into the `gcd(q, 6) = 1`
series and its `3`-multiple copy:
$$\sum_{\substack{1 \le q < Q_0 \\ \mathrm{Odd}\ q}} f(q)
  = \sum_{\substack{1 \le q' < Q_0 \\ \gcd(q', 6) = 1}} f(q')
    + f(3) \sum_{\substack{1 \le q' < (Q_0 + 2)/3 \\ \gcd(q', 6) = 1}} f(q').$$ -/
theorem apollonian_singularSeries_odd_decomp {Q₀ : ℕ}
    (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → 3 ≤ p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) :
    ∑ q ∈ (Finset.Ico 1 Q₀).filter Odd, apollonianLocalDensity0 v₀ i n q =
      (∑ q' ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
        apollonianLocalDensity0 v₀ i n q') +
      apollonianLocalDensity0 v₀ i n 3 *
        ∑ q' ∈ (Finset.Ico 1 ((Q₀ + 2) / 3)).filter (fun q ↦ Nat.Coprime q 6),
          apollonianLocalDensity0 v₀ i n q' := by
  let f : ℕ → ℂ := fun q ↦ apollonianLocalDensity0 v₀ i n q
  change ∑ q ∈ (Finset.Ico 1 Q₀).filter Odd, f q =
    (∑ q' ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6), f q') +
    f 3 * ∑ q' ∈ (Finset.Ico 1 ((Q₀ + 2) / 3)).filter (fun q ↦ Nat.Coprime q 6), f q'
  -- Partition odd q < Q₀ by whether 3 ∣ q
  have hpart : ∑ q ∈ (Finset.Ico 1 Q₀).filter Odd, f q =
      (∑ q ∈ ((Finset.Ico 1 Q₀).filter Odd).filter (fun q ↦ ¬ 3 ∣ q), f q) +
      (∑ q ∈ ((Finset.Ico 1 Q₀).filter Odd).filter (fun q ↦ 3 ∣ q), f q) := by
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  rw [hpart]
  congr 1
  · congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hq, hodd⟩, hndvd3⟩
      refine ⟨hq, ?_⟩
      have h2 : Nat.Coprime q 2 := Nat.coprime_two_right.mpr hodd
      have h3 : Nat.Coprime q 3 :=
        ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hndvd3).symm
      simpa [show (6 : ℕ) = 2 * 3 by norm_num] using h2.mul_right h3
    · rintro ⟨hq, hcop6⟩
      have hodd : Odd q := Nat.coprime_two_right.mp (hcop6.coprime_dvd_right (by norm_num))
      have hndvd3 : ¬ 3 ∣ q :=
        (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp
          (hcop6.coprime_dvd_right (by norm_num)).symm
      exact ⟨⟨hq, hodd⟩, hndvd3⟩
  · -- On the 3 ∣ q part, terms with 9 ∣ q vanish by prime-power vanishing
    have hsplit9 : ∑ q ∈ ((Finset.Ico 1 Q₀).filter Odd).filter (fun q ↦ 3 ∣ q), f q =
        ∑ q ∈ (((Finset.Ico 1 Q₀).filter Odd).filter (fun q ↦ 3 ∣ q)).filter
          (fun q ↦ ¬ 9 ∣ q), f q := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
      have hq1 := Finset.mem_filter.mp hq
      have hq2 := Finset.mem_filter.mp hq1.1
      have hqIco := Finset.mem_Ico.mp hq2.1
      have h9 : 9 ∣ q := by
        by_contra h9n
        exact hnot (Finset.mem_filter.mpr ⟨hq, h9n⟩)
      have hnsq : ¬ Squarefree q := fun hsq ↦
        (by decide : ¬ IsUnit (3 : ℕ)) (hsq 3 (by simpa using h9))
      exact apollonianLocalDensity_eq_zero_of_odd_not_squarefree hqIco.1 hq2.2 hnsq v₀
        hdesc (fun p hp hpdvd ↦ by
          have hp_odd : Odd p := by
            obtain ⟨m, hm⟩ := hpdvd
            exact (Nat.odd_mul.mp (hm ▸ hq2.2)).1
          have hp3 : 3 ≤ p := by
            have := hp.two_le
            rcases hp_odd with ⟨k, hk⟩; omega
          have hp_lt : p < Q₀ := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpdvd) hqIco.2
          exact hprim p hp hp3 hp_lt) i n
    rw [hsplit9, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun q' _ ↦ 3 * q') ?_ ?_ ?_ ?_
    · intro q' hq'
      have h1 := Finset.mem_filter.mp hq'
      have h2 := Finset.mem_Ico.mp h1.1
      have hodd' : Odd q' := Nat.coprime_two_right.mp (h1.2.coprime_dvd_right (by norm_num))
      have hndvd3 : ¬ 3 ∣ q' :=
        (by decide : Nat.Prime 3).coprime_iff_not_dvd.mp
          (h1.2.coprime_dvd_right (by norm_num)).symm
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨⟨⟨by omega, by omega⟩, (by decide : Odd 3).mul hodd'⟩, dvd_mul_right 3 q'⟩, ?_⟩
      intro h9
      apply hndvd3
      have h9' : 3 * 3 ∣ 3 * q' := by simpa using h9
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h9'
    · intro a _ b _ heq; omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hq
      rcases hq with ⟨⟨⟨⟨hq1, hqQ⟩, hodd⟩, h3dvd⟩, h9ndvd⟩
      refine ⟨q / 3, ?_, Nat.mul_div_cancel' h3dvd⟩
      have hq_eq : q = 3 * (q / 3) := (Nat.mul_div_cancel' h3dvd).symm
      have hodd' : Odd (q / 3) := (Nat.odd_mul.mp (hq_eq ▸ hodd)).2
      have hndvd3 : ¬ 3 ∣ q / 3 := by
        intro hd
        apply h9ndvd
        rw [hq_eq, show (9 : ℕ) = 3 * 3 by norm_num]
        exact mul_dvd_mul_left 3 hd
      have hcop6 : Nat.Coprime (q / 3) 6 := by
        have h2 : Nat.Coprime (q / 3) 2 := Nat.coprime_two_right.mpr hodd'
        have h3c : Nat.Coprime (q / 3) 3 :=
          ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hndvd3).symm
        simpa [show (6 : ℕ) = 2 * 3 by norm_num] using h2.mul_right h3c
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hcop6⟩
    · intro q' hq'
      have h1 := Finset.mem_filter.mp hq'
      have h2 := Finset.mem_Ico.mp h1.1
      have hcop3 : Nat.Coprime 3 q' :=
        (h1.2.coprime_dvd_right (by norm_num)).symm
      have : NeZero q' := ⟨by have := h2.1; omega⟩
      have : NeZero (3 * q') := ⟨by have := h2.1; omega⟩
      have : Finite (varjuGammaBar 3) := finite_varjuGammaBar_of_neZero 3
      have : Finite (varjuGammaBar q') := finite_varjuGammaBar_of_neZero q'
      have : Finite (varjuGammaBar (3 * q')) := finite_varjuGammaBar_of_neZero (3 * q')
      let : Fintype (varjuGammaBar 3) := Fintype.ofFinite _
      let : Fintype (varjuGammaBar q') := Fintype.ofFinite _
      let : Fintype (varjuGammaBar (3 * q')) := Fintype.ofFinite _
      dsimp only [f]
      rw [apollonianLocalDensity0_eq v₀ i n (by omega),
        apollonianLocalDensity0_eq v₀ i n (by omega),
        apollonianLocalDensity0_eq v₀ i n (by have := h2.1; omega)]
      exact (apollonianLocalDensity_mul_odd v₀ i n (by decide) h2.1 (by decide)
        hcop3 h1.2).symm

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ a x) (h1 : ∀ x ∈ s, a x ≤ 1) :
    1 - ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 - a x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hax1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hih := ih (fun y hy ↦ h0 y (Finset.mem_insert_of_mem hy))
      (fun y hy ↦ h1 y (Finset.mem_insert_of_mem hy))
    have hprod_nn : 0 ≤ 1 - a x := by linarith
    have hsum_nn : 0 ≤ ∑ y ∈ s, a y :=
      Finset.sum_nonneg fun y hy ↦ h0 y (Finset.mem_insert_of_mem hy)
    nlinarith

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hfx : 1 ≤ f x := h1 x (Finset.mem_insert_self x s)
    have hih := ih fun y hy ↦ h1 y (Finset.mem_insert_of_mem hy)
    nlinarith

private lemma sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ a x) :
    ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 + a x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hih := ih (fun y hy ↦ h0 y (Finset.mem_insert_of_mem hy))
    have hprod_ge1 : 1 ≤ ∏ y ∈ s, (1 + a y) :=
      one_le_prod_real s _ fun y hy ↦ by linarith [h0 y (Finset.mem_insert_of_mem hy)]
    nlinarith

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ x ∈ s, 0 ≤ a x) :
    ∏ x ∈ s, (1 + a x) ≤ Real.exp (∑ x ∈ s, a x) := by
  rw [Real.exp_sum]
  gcongr with x hx
  · intro y hy; linarith [h0 y hy]
  · linarith [Real.add_one_le_exp (a x)]

private lemma euler_prod_ub {ε C_half : ℝ}
    (hhalf : ∀ (n : ℕ) (S : Finset ℕ), 1 ≤ n → S ⊆ n.primeFactors →
      ∏ p ∈ S, (1 + 1 / Real.sqrt (p : ℝ)) ≤ C_half * (n : ℝ) ^ (ε / 2))
    {n Q₁ : ℕ} (hn : 1 ≤ n) (v₀ : Fin 4 → ℤ) (i : Fin 4)
    (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → 5 ≤ p → p < Q₁ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) :
    let P₁ := (Finset.Ico 5 Q₁).filter Nat.Prime
    0 ≤ ∏ p ∈ P₁, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) ∧
    ∏ p ∈ P₁, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) ≤
      C_half * (n : ℝ) ^ (ε / 2) * Real.exp 4 := by
  let P₁ := (Finset.Ico 5 Q₁).filter Nat.Prime
  have hfactor_nn : ∀ p ∈ P₁, 0 ≤ 1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re := by
    intro p hp
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_Ico.mp hp1.1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1.2.pos
    have hprim_p := hprim p hp1.2 hp2.1 hp2.2
    have : NeZero p := ⟨hp1.2.ne_zero⟩
    have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
    let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
    rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp1.2.ne_zero]
    by_cases hdvd : (p : ℤ) ∣ (n : ℤ)
    · have hge := apollonian_localFactor_ge_dvd hp1.2 hp2.1 v₀ hdesc hprim_p i hdvd
      have hle1 : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast hp1.2.one_le
      linarith
    · have hge := apollonian_localFactor_ge_not_dvd hp1.2 hp2.1 v₀ hdesc hprim_p i hdvd
      have hle1 : 1 / (p : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hp_pos)]; exact_mod_cast Nat.one_le_pow 2 p hp1.2.pos
      linarith
  refine ⟨Finset.prod_nonneg hfactor_nn, ?_⟩
  have hsplit : ∏ p ∈ P₁, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) =
      (∏ p ∈ P₁.filter (fun p ↦ p ∣ n), (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)) *
      (∏ p ∈ P₁.filter (fun p ↦ ¬ p ∣ n), (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)) :=
    (Finset.prod_filter_mul_prod_filter_not P₁ (fun p ↦ p ∣ n) _).symm
  rw [hsplit]
  have hdvd_le : ∏ p ∈ P₁.filter (fun p ↦ p ∣ n),
        (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) ≤ C_half * (n : ℝ) ^ (ε / 2) := by
    have hsub : P₁.filter (fun p ↦ p ∣ n) ⊆ n.primeFactors := fun p hp ↦ by
      have h1 := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp h1.1).2, h1.2, by omega⟩
    calc ∏ p ∈ P₁.filter (fun p ↦ p ∣ n), (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)
        ≤ ∏ p ∈ P₁.filter (fun p ↦ p ∣ n), (1 + 1 / Real.sqrt (p : ℝ)) := by
          gcongr with p hp
          · intro p hp; exact hfactor_nn p (Finset.mem_filter.mp hp).1
          · have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
            have h2 := Finset.mem_Ico.mp h1.1
            have : NeZero p := ⟨h1.2.ne_zero⟩
            have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
            let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
            rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) h1.2.ne_zero]
            have hd : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hp).2
            have hnb := apollonianLocalDensity_norm_le_prime_dvd h1.2 h2.1 v₀ hdesc
              (hprim p h1.2 h2.1 h2.2) i hd
            have hre_le : (apollonianLocalDensity v₀ i (n : ℤ) p).re ≤ 1 / (p : ℝ) :=
              (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hnb)
            have hsqrt_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
              have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2.one_le
              have hsq : Real.sqrt (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]; nlinarith
              nlinarith [Real.sqrt_nonneg (p : ℝ)]
            have hdiv : 1 / (p : ℝ) ≤ 1 / Real.sqrt (p : ℝ) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h1.2.pos)) hsqrt_le_p
            linarith
      _ ≤ ∏ p ∈ n.primeFactors, (1 + 1 / Real.sqrt (p : ℝ)) := by
          rw [← Finset.prod_sdiff hsub]
          have hge1 : 1 ≤ ∏ p ∈ n.primeFactors \ P₁.filter (fun p ↦ p ∣ n),
              (1 + 1 / Real.sqrt (p : ℝ)) :=
            one_le_prod_real _ _ fun p _ ↦ by
              linarith [div_nonneg zero_le_one (Real.sqrt_nonneg (p : ℝ))]
          have hnn : 0 ≤ ∏ p ∈ P₁.filter (fun p ↦ p ∣ n), (1 + 1 / Real.sqrt (p : ℝ)) :=
            Finset.prod_nonneg fun p _ ↦ by positivity
          nlinarith
      _ ≤ C_half * (n : ℝ) ^ (ε / 2) := hhalf n n.primeFactors hn Subset.rfl
  have hndvd_le : ∏ p ∈ P₁.filter (fun p ↦ ¬ p ∣ n),
        (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) ≤ Real.exp 4 := by
    calc ∏ p ∈ P₁.filter (fun p ↦ ¬ p ∣ n), (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)
        ≤ ∏ p ∈ P₁.filter (fun p ↦ ¬ p ∣ n), (1 + 2 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
          gcongr with p hp
          · intro p hp; exact hfactor_nn p (Finset.mem_filter.mp hp).1
          · have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
            have h2 := Finset.mem_Ico.mp h1.1
            have : NeZero p := ⟨h1.2.ne_zero⟩
            have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
            let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
            rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) h1.2.ne_zero]
            have hnd : ¬ (p : ℤ) ∣ (n : ℤ) := fun hd ↦
              (Finset.mem_filter.mp hp).2 (Int.natCast_dvd_natCast.mp hd)
            have hnb := apollonianLocalDensity_norm_le_prime_not_dvd h1.2 h2.1 v₀ hdesc
              (hprim p h1.2 h2.1 h2.2) i hnd
            have hre_le : (apollonianLocalDensity v₀ i (n : ℤ) p).re ≤ 2 / (p : ℝ) ^ 2 :=
              (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hnb)
            have hsqrt_le_p : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
              have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1.2.one_le
              have hsq : Real.sqrt (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]; nlinarith
              nlinarith [Real.sqrt_nonneg (p : ℝ)]
            have hdiv : 2 / (p : ℝ) ^ 2 ≤ 2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
              rw [sq]
              exact div_le_div_of_nonneg_left (by norm_num)
                (mul_pos (Nat.cast_pos.mpr h1.2.pos)
                  (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h1.2.pos)))
                (mul_le_mul_of_nonneg_left hsqrt_le_p (by positivity))
            linarith
      _ ≤ Real.exp (∑ p ∈ P₁.filter (fun p ↦ ¬ p ∣ n), 2 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          prod_one_add_le_exp_sum _ _ fun p _ ↦ by positivity
      _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (sum_two_div_mul_sqrt_le_four _ fun p hp ↦
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.two_le)
  have h2_nn : 0 ≤ ∏ p ∈ P₁.filter (fun p ↦ ¬ p ∣ n),
      (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) :=
    Finset.prod_nonneg fun p hp ↦ hfactor_nn p (Finset.mem_filter.mp hp).1
  have h1_nn : 0 ≤ C_half * (n : ℝ) ^ (ε / 2) :=
    le_trans (Finset.prod_nonneg fun p hp ↦ hfactor_nn p (Finset.mem_filter.mp hp).1) hdvd_le
  exact mul_le_mul hdvd_le hndvd_le h2_nn h1_nn

private lemma euler_prod_sdiff_lower {ε C_half : ℝ} (hε : 0 < ε) (hC_half : 0 < C_half)
    (hhalf : ∀ (n : ℕ) (S : Finset ℕ), 1 ≤ n → S ⊆ n.primeFactors →
      ∏ p ∈ S, (1 + 1 / Real.sqrt (p : ℝ)) ≤ C_half * (n : ℝ) ^ (ε / 2))
    {n Q₁ Q₀ : ℕ} (hn : 1 ≤ n) (hQ₁ : 1 ≤ Q₁) (hQ₁_le : Q₁ ≤ Q₀)
    (v₀ : Fin 4 → ℤ) (i : Fin 4)
    (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → 5 ≤ p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) :
    let P₀ := (Finset.Ico 5 Q₀).filter Nat.Prime
    let P₁ := (Finset.Ico 5 Q₁).filter Nat.Prime
    (-(C_half * Real.exp 4 * (C_half + 4) * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ))) ≤
      (∏ p ∈ P₀, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)) -
      (∏ p ∈ P₁, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)) := by
  let P₀ := (Finset.Ico 5 Q₀).filter Nat.Prime
  let P₁ := (Finset.Ico 5 Q₁).filter Nat.Prime
  let E0 : ℝ := ∏ p ∈ P₀, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)
  let E1 : ℝ := ∏ p ∈ P₁, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)
  obtain ⟨hE1_nn, hE1_ub⟩ := euler_prod_ub hhalf hn v₀ i hdesc
    (fun p hp hp5 hpQ₁ ↦ hprim p hp hp5 (lt_of_lt_of_le hpQ₁ hQ₁_le))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hP_sub : P₁ ⊆ P₀ := fun p hp ↦ by
    have h1 := Finset.mem_filter.mp hp
    have h2 := Finset.mem_Ico.mp h1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2.1, lt_of_lt_of_le h2.2 hQ₁_le⟩, h1.2⟩
  have hE0_fac : E0 = E1 * ∏ p ∈ P₀ \ P₁, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) := by
    dsimp only [E0, E1]
    rw [← Finset.prod_sdiff hP_sub, mul_comm]
  let a : ℕ → ℝ := fun p ↦ if p ∣ n then 1 / (p : ℝ) else 1 / (p : ℝ) ^ 2
  have hprod_sdiff_ge : 1 - ∑ p ∈ P₀ \ P₁, a p ≤
      ∏ p ∈ P₀ \ P₁, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re) := by
    have hbern : 1 - ∑ p ∈ P₀ \ P₁, a p ≤ ∏ p ∈ P₀ \ P₁, (1 - a p) := by
      refine one_sub_sum_le_prod_one_sub (P₀ \ P₁) a (fun p _ ↦ ?_) (fun p hp ↦ ?_)
      · dsimp only [a]; split_ifs <;> positivity
      · have hp_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
        dsimp only [a]; split_ifs
        · rw [div_le_one hp_pos]; exact_mod_cast hp_pr.one_le
        · rw [div_le_one (sq_pos_of_pos hp_pos)]; exact_mod_cast Nat.one_le_pow 2 p hp_pr.pos
    refine hbern.trans ?_
    gcongr with p hp
    · intro p hp
      have hp_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      dsimp only [a]; split_ifs
      · have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; exact_mod_cast hp_pr.one_le
        linarith
      · have : 1 / (p : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hp_pos)]; exact_mod_cast Nat.one_le_pow 2 p hp_pr.pos
        linarith
    · have h1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
      have h2 := Finset.mem_Ico.mp h1.1
      have hprim_p := hprim p h1.2 h2.1 h2.2
      have : NeZero p := ⟨h1.2.ne_zero⟩
      have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
      let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
      rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) h1.2.ne_zero]
      dsimp only [a]; split_ifs with hd
      · exact apollonian_localFactor_ge_dvd h1.2 h2.1 v₀ hdesc hprim_p i
          (Int.natCast_dvd_natCast.mpr hd)
      · exact apollonian_localFactor_ge_not_dvd h1.2 h2.1 v₀ hdesc hprim_p i
          (fun h ↦ hd (Int.natCast_dvd_natCast.mp h))
  have hsum_a_le : ∑ p ∈ P₀ \ P₁, a p ≤ (C_half * (n : ℝ) ^ (ε / 2) + 4) / Real.sqrt (Q₁ : ℝ) := by
    have hsqrtQ_pos : 0 < Real.sqrt (Q₁ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ₁)
    have hgeQ1 : ∀ p ∈ P₀ \ P₁, Real.sqrt (Q₁ : ℝ) ≤ Real.sqrt (p : ℝ) := by
      intro p hp
      have hmem := Finset.mem_sdiff.mp hp
      have h1 := Finset.mem_filter.mp hmem.1
      have h2 := Finset.mem_Ico.mp h1.1
      have hp_ge : Q₁ ≤ p := by
        by_contra hlt
        exact hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h2.1, by omega⟩, h1.2⟩)
      exact Real.sqrt_le_sqrt (by exact_mod_cast hp_ge)
    rw [← Finset.sum_filter_add_sum_filter_not (P₀ \ P₁) (fun p ↦ p ∣ n)]
    have hpart1 : ∑ p ∈ (P₀ \ P₁).filter (fun p ↦ p ∣ n), a p ≤
        C_half * (n : ℝ) ^ (ε / 2) / Real.sqrt (Q₁ : ℝ) := by
      have hterm : ∀ p ∈ (P₀ \ P₁).filter (fun p ↦ p ∣ n),
          a p ≤ (1 / Real.sqrt (Q₁ : ℝ)) * (1 / Real.sqrt (p : ℝ)) := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have hp_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
        dsimp only [a]; simp only [h1.2, ↓reduceIte]
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        have hle : Real.sqrt (Q₁ : ℝ) * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
          conv_rhs => rw [← hsq]
          exact mul_le_mul_of_nonneg_right (hgeQ1 p h1.1) (Real.sqrt_nonneg _)
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (mul_pos hsqrtQ_pos (Real.sqrt_pos.mpr hp_pos)) hle
      have hsub : (P₀ \ P₁).filter (fun p ↦ p ∣ n) ⊆ n.primeFactors := fun p hp ↦ by
        have h1 := Finset.mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).2, h1.2, by omega⟩
      calc ∑ p ∈ (P₀ \ P₁).filter (fun p ↦ p ∣ n), a p
          ≤ ∑ p ∈ (P₀ \ P₁).filter (fun p ↦ p ∣ n),
              (1 / Real.sqrt (Q₁ : ℝ)) * (1 / Real.sqrt (p : ℝ)) := Finset.sum_le_sum hterm
        _ = (1 / Real.sqrt (Q₁ : ℝ)) *
              ∑ p ∈ (P₀ \ P₁).filter (fun p ↦ p ∣ n), 1 / Real.sqrt (p : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ (1 / Real.sqrt (Q₁ : ℝ)) *
              ∑ p ∈ n.primeFactors, 1 / Real.sqrt (p : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
        _ ≤ (1 / Real.sqrt (Q₁ : ℝ)) *
              ∏ p ∈ n.primeFactors, (1 + 1 / Real.sqrt (p : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (sum_le_prod_one_add _ _ fun _ _ ↦ by positivity) (by positivity)
        _ ≤ (1 / Real.sqrt (Q₁ : ℝ)) * (C_half * (n : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left (hhalf n n.primeFactors hn Subset.rfl) (by positivity)
        _ = C_half * (n : ℝ) ^ (ε / 2) / Real.sqrt (Q₁ : ℝ) := by ring
    have hpart2 : ∑ p ∈ (P₀ \ P₁).filter (fun p ↦ ¬ p ∣ n), a p ≤ 4 / Real.sqrt (Q₁ : ℝ) := by
      have hterm : ∀ p ∈ (P₀ \ P₁).filter (fun p ↦ ¬ p ∣ n),
          a p ≤ (1 / Real.sqrt (Q₁ : ℝ)) * (2 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have hp_pr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1.1).1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
        dsimp only [a]; simp only [h1.2, ↓reduceIte]
        have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        have hle : Real.sqrt (Q₁ : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) ≤ (p : ℝ) ^ 2 := by
          have : (p : ℝ) ^ 2 = Real.sqrt (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
            calc (p : ℝ) ^ 2 = (p : ℝ) * (p : ℝ) := sq _
              _ = (p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by rw [hsq]
              _ = Real.sqrt (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (hgeQ1 p h1.1) (by positivity)
        have h1le : 1 / (p : ℝ) ^ 2 ≤
            1 / (Real.sqrt (Q₁ : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))) :=
          one_div_le_one_div_of_le
            (mul_pos hsqrtQ_pos (mul_pos hp_pos (Real.sqrt_pos.mpr hp_pos))) hle
        have h2eq : (1 / Real.sqrt (Q₁ : ℝ)) * (2 / ((p : ℝ) * Real.sqrt (p : ℝ))) =
            2 / (Real.sqrt (Q₁ : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
        rw [h2eq]
        linarith [show 1 / (Real.sqrt (Q₁ : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))) ≤
            2 / (Real.sqrt (Q₁ : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))) by
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)]
      calc ∑ p ∈ (P₀ \ P₁).filter (fun p ↦ ¬ p ∣ n), a p
          ≤ ∑ p ∈ (P₀ \ P₁).filter (fun p ↦ ¬ p ∣ n),
              (1 / Real.sqrt (Q₁ : ℝ)) * (2 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (1 / Real.sqrt (Q₁ : ℝ)) *
              ∑ p ∈ (P₀ \ P₁).filter (fun p ↦ ¬ p ∣ n),
                2 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ (1 / Real.sqrt (Q₁ : ℝ)) * 4 := by
            gcongr
            exact sum_two_div_mul_sqrt_le_four _ fun p hp ↦
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).2.two_le
        _ = 4 / Real.sqrt (Q₁ : ℝ) := by ring
    rw [add_div]
    linarith
  have h1 : -E1 * ∑ p ∈ P₀ \ P₁, a p ≤ E0 - E1 := by
    rw [hE0_fac]
    have := mul_le_mul_of_nonneg_left hprod_sdiff_ge hE1_nn
    linarith
  have hsum_a_nn : 0 ≤ ∑ p ∈ P₀ \ P₁, a p :=
    Finset.sum_nonneg fun p _ ↦ by dsimp only [a]; split_ifs <;> positivity
  have hprod_le : E1 * ∑ p ∈ P₀ \ P₁, a p ≤
      C_half * Real.exp 4 * (C_half + 4) * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) := by
    have h4le : (4 : ℝ) ≤ 4 * (n : ℝ) ^ (ε / 2) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow hn_ge1 (by linarith)
      linarith
    have hnum : C_half * (n : ℝ) ^ (ε / 2) + 4 ≤ (C_half + 4) * (n : ℝ) ^ (ε / 2) := by linarith
    have hpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc E1 * ∑ p ∈ P₀ \ P₁, a p
        ≤ (C_half * (n : ℝ) ^ (ε / 2) * Real.exp 4) *
            ((C_half * (n : ℝ) ^ (ε / 2) + 4) / Real.sqrt (Q₁ : ℝ)) :=
          mul_le_mul hE1_ub hsum_a_le hsum_a_nn (by positivity)
      _ ≤ (C_half * (n : ℝ) ^ (ε / 2) * Real.exp 4) *
            (((C_half + 4) * (n : ℝ) ^ (ε / 2)) / Real.sqrt (Q₁ : ℝ)) := by
          gcongr
      _ = C_half * Real.exp 4 * (C_half + 4) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) /
            Real.sqrt (Q₁ : ℝ) := by ring
      _ = C_half * Real.exp 4 * (C_half + 4) * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) := by
          rw [hpow]
  change -(C_half * Real.exp 4 * (C_half + 4) * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ)) ≤ E0 - E1
  linarith

/-- **Unconditional Truncated Singular-Series Lower Bound over ALL Odd Moduli**:
for every `ε > 0`, there exist absolute positive constants `c_S, C_Q > 0` such that for all
`n ≥ 1`, `Q₀ ≥ 3` with `C_Q * n ^ (4 * ε) ≤ Q₀`, every primitive Descartes quadruple `v₀`,
and every coordinate `i` such that `n` is locally represented modulo `3` by `varjuGammaBar 3`,
$$c_S \cdot n^{-\varepsilon} \le
  \mathrm{Re}\!\left(\sum_{\substack{1 \le q < Q_0 \\ \mathrm{Odd}\ q}}
    \mathrm{apollonianLocalDensity}(v_0, i, n, q)\right).$$ -/
theorem apollonian_singularSeries_odd_lower (ε : ℝ) (hε : 0 < ε) :
    ∃ c_S C_Q : ℝ, 0 < c_S ∧ 0 < C_Q ∧
      ∀ (n Q₀ : ℕ) (v₀ : Fin 4 → ℤ) (i : Fin 4),
        1 ≤ n → 3 ≤ Q₀ →
        C_Q * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) →
        descartesForm v₀ = 0 →
        (∀ p, Nat.Prime p → 3 ≤ p → p < Q₀ → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) →
        (∃ g : varjuGammaBar 3, apollonianSpinPhase v₀ i 3 g ≡ (n : ℤ) [ZMOD 3]) →
        c_S * (n : ℝ) ^ (-ε) ≤
          (∑ q ∈ (Finset.Ico 1 Q₀).filter Odd,
            apollonianLocalDensity0 v₀ i (n : ℤ) q).re := by
  obtain ⟨c_6, C_6, hc_6_pos, hC_6_pos, hlow6⟩ :=
    apollonian_singularSeries_coprime_six_lower ε hε
  obtain ⟨C_tail, hC_tail_pos, htail6⟩ :=
    apollonian_singularSeries_coprime_six_tail_bound ε hε
  obtain ⟨C_half, hC_half_pos, hhalf⟩ :=
    prod_one_add_inv_sqrt_le_rpow (ε / 2) (by linarith)
  let B3 : ℕ := 3 ^ 8
  have hB3_pos : 0 < B3 := by positivity
  let c3 : ℝ := (3 : ℝ) / (B3 : ℝ)
  have hc3_pos : 0 < c3 := by positivity
  let c_S : ℝ := min ((1 / 2 : ℝ) * c3 * c_6) c_6
  have hc_S_pos : 0 < c_S := lt_min (by positivity) hc_6_pos
  let K_err : ℝ := 2 * C_tail + C_half * Real.exp 4 * (C_half + 4)
  have hK_err_pos : 0 < K_err := by positivity
  let C_Q : ℝ := max (3 * C_6) (3 * (2 * K_err / (c3 * c_6)) ^ 2)
  have hC_Q_pos : 0 < C_Q := lt_of_lt_of_le (by positivity : (0 : ℝ) < 3 * C_6) (le_max_left _ _)
  refine ⟨c_S, C_Q, hc_S_pos, hC_Q_pos,
    fun n Q₀ v₀ i hn hQ₀ hQ₀_ge hdesc hprim hrep3 ↦ ?_⟩
  let Q₁ : ℕ := (Q₀ + 2) / 3
  have hQ₁_ge1 : 1 ≤ Q₁ := by omega
  have hQ₁_le : Q₁ ≤ Q₀ := by omega
  have hQ₁_ge_div : (Q₀ : ℝ) / 3 ≤ (Q₁ : ℝ) := by
    have h1 : Q₀ ≤ 3 * Q₁ := by omega
    have h1R : (Q₀ : ℝ) ≤ 3 * (Q₁ : ℝ) := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hQ₀_ge_C6 : C_6 * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) := by
    have h1 : 3 * C_6 ≤ C_Q := le_max_left _ _
    have h2 : C_6 ≤ 3 * C_6 := by linarith
    exact (mul_le_mul_of_nonneg_right (h2.trans h1) (by positivity)).trans hQ₀_ge
  have hQ₁_ge_C6 : C_6 * (n : ℝ) ^ (4 * ε) ≤ (Q₁ : ℝ) := by
    have h1 : 3 * C_6 ≤ C_Q := le_max_left _ _
    have h2 : 3 * (C_6 * (n : ℝ) ^ (4 * ε)) ≤ (Q₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (4 * ε))
      linarith
    linarith
  rw [apollonian_singularSeries_odd_decomp v₀ i (n : ℤ) hdesc hprim]
  let S0 : ℂ := ∑ q' ∈ (Finset.Ico 1 Q₀).filter (fun q ↦ Nat.Coprime q 6),
    apollonianLocalDensity0 v₀ i (n : ℤ) q'
  let S1 : ℂ := ∑ q' ∈ (Finset.Ico 1 Q₁).filter (fun q ↦ Nat.Coprime q 6),
    apollonianLocalDensity0 v₀ i (n : ℤ) q'
  let f3 : ℂ := apollonianLocalDensity0 v₀ i (n : ℤ) 3
  have : Finite (varjuGammaBar 3) := finite_varjuGammaBar_of_neZero 3
  let inst3 : Fintype (varjuGammaBar 3) := Fintype.ofFinite _
  have hf3_eq : f3 = apollonianLocalDensity v₀ i (n : ℤ) 3 :=
    apollonianLocalDensity0_eq v₀ i (n : ℤ) (by decide)
  have hf3_im : f3.im = 0 := by
    rw [hf3_eq]; exact apollonianLocalDensity_prime_im_eq_zero (by decide) v₀ i (n : ℤ)
  have hS0_ge : c_6 * (n : ℝ) ^ (-ε) ≤ S0.re :=
    hlow6 n Q₀ v₀ i hn (by omega) hQ₀_ge_C6 hdesc
      (fun p hp hp5 hpQ ↦ hprim p hp (by omega) hpQ)
  have hS1_ge : c_6 * (n : ℝ) ^ (-ε) ≤ S1.re :=
    hlow6 n Q₁ v₀ i hn hQ₁_ge1 hQ₁_ge_C6 hdesc
      (fun p hp hp5 hpQ₁ ↦ hprim p hp (by omega) (lt_of_lt_of_le hpQ₁ hQ₁_le))
  -- Case 1: f3.re ≥ 0
  by_cases hf3_nn : 0 ≤ f3.re
  · have hre : (S0 + f3 * S1).re = S0.re + f3.re * S1.re := by
      simp [Complex.add_re, Complex.mul_re, hf3_im]
    rw [hre]
    have hS1_nn : 0 ≤ S1.re := le_trans (by positivity) hS1_ge
    have hmul_nn : 0 ≤ f3.re * S1.re := mul_nonneg hf3_nn hS1_nn
    have hcS_le : c_S ≤ c_6 := min_le_right _ _
    have h1 : c_S * (n : ℝ) ^ (-ε) ≤ c_6 * (n : ℝ) ^ (-ε) :=
      mul_le_mul_of_nonneg_right hcS_le (by positivity)
    linarith
  -- Case 2: f3.re < 0
  · have hdecomp_re : (S0 + f3 * S1).re = (1 + f3.re) * S1.re + (S0.re - S1.re) := by
      simp [Complex.add_re, Complex.mul_re, hf3_im]; ring
    rw [hdecomp_re]
    have h1f3_ge : c3 ≤ 1 + f3.re := by
      have hcard_le : Fintype.card (varjuGammaBar 3) ≤ B3 := by
        let emb : varjuGammaBar 3 → (Fin 2 → Fin 2 → ZMod 3 × ZMod 3) :=
          fun g r c ↦ ((g.val.val r c).re, (g.val.val r c).im)
        have hemb : Function.Injective emb := by
          intro g₁ g₂ h
          apply Subtype.ext; apply SpecialLinearGroup.ext; intro r c
          have hrc := congr_fun (congr_fun h r) c
          exact ZiMod.ext (congr_arg Prod.fst hrc) (congr_arg Prod.snd hrc)
        have hle := Fintype.card_le_of_injective emb hemb
        have hcard_rhs : Fintype.card (Fin 2 → Fin 2 → ZMod 3 × ZMod 3) = B3 := by
          simp [B3, ZMod.card]
        omega
      have hcard_pos : (0 : ℝ) < (Fintype.card (varjuGammaBar 3) : ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
      have h1 : c3 ≤ (3 : ℝ) / (Fintype.card (varjuGammaBar 3) : ℝ) := by
        dsimp only [c3]; gcongr
      rw [hf3_eq]
      exact h1.trans (one_add_apollonianLocalDensity_three_ge inst3 v₀ i (n : ℤ) hrep3)
    let P₀ := (Finset.Ico 5 Q₀).filter Nat.Prime
    let P₁ := (Finset.Ico 5 Q₁).filter Nat.Prime
    let E0 : ℝ := ∏ p ∈ P₀, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)
    let E1 : ℝ := ∏ p ∈ P₁, (1 + (apollonianLocalDensity0 v₀ i (n : ℤ) p).re)
    have hE0_eq : (∏ p ∈ P₀, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)).re = E0 := by
      have hcast : (∏ p ∈ P₀, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)) = (E0 : ℂ) := by
        dsimp only [E0]; push_cast
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_pr := (Finset.mem_filter.mp hp).2
        have : NeZero p := ⟨hp_pr.ne_zero⟩
        have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
        let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
        rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_pr.ne_zero]
        apply Complex.ext
        · simp
        · simp [apollonianLocalDensity_prime_im_eq_zero hp_pr]
      rw [hcast, Complex.ofReal_re]
    have hE1_eq : (∏ p ∈ P₁, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)).re = E1 := by
      have hcast : (∏ p ∈ P₁, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)) = (E1 : ℂ) := by
        dsimp only [E1]; push_cast
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_pr := (Finset.mem_filter.mp hp).2
        have : NeZero p := ⟨hp_pr.ne_zero⟩
        have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
        let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
        rw [apollonianLocalDensity0_eq v₀ i (n : ℤ) hp_pr.ne_zero]
        apply Complex.ext
        · simp
        · simp [apollonianLocalDensity_prime_im_eq_zero hp_pr]
      rw [hcast, Complex.ofReal_re]
    have htail0 : |S0.re - E0| ≤ C_tail * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) := by
      have ht := htail6 n Q₀ v₀ i hn (by omega) hdesc
        (fun p hp hp5 hpQ ↦ hprim p hp (by omega) hpQ)
      have hre : |S0.re - E0| ≤
          ‖S0 - ∏ p ∈ P₀, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)‖ := by
        rw [← hE0_eq, ← Complex.sub_re]
        exact Complex.abs_re_le_norm _
      have hsqrt_le : Real.sqrt (Q₁ : ℝ) ≤ Real.sqrt (Q₀ : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hQ₁_le)
      have hQ₁_pos : 0 < Real.sqrt (Q₁ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ₁_ge1)
      exact (hre.trans ht).trans (div_le_div_of_nonneg_left (by positivity) hQ₁_pos hsqrt_le)
    have htail1 : |S1.re - E1| ≤ C_tail * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) := by
      have ht := htail6 n Q₁ v₀ i hn hQ₁_ge1 hdesc
        (fun p hp hp5 hpQ₁ ↦ hprim p hp (by omega) (lt_of_lt_of_le hpQ₁ hQ₁_le))
      have hre : |S1.re - E1| ≤
          ‖S1 - ∏ p ∈ P₁, (1 + apollonianLocalDensity0 v₀ i (n : ℤ) p)‖ := by
        rw [← hE1_eq, ← Complex.sub_re]
        exact Complex.abs_re_le_norm _
      exact hre.trans ht
    have hE_diff : -(C_half * Real.exp 4 * (C_half + 4) * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ)) ≤
        E0 - E1 :=
      euler_prod_sdiff_lower hε hC_half_pos hhalf hn hQ₁_ge1 hQ₁_le v₀ i hdesc
        (fun p hp hp5 hpQ ↦ hprim p hp (by omega) hpQ)
    -- Combine S0.re - S1.re ≥ -K_err * n^ε / √Q₁
    have hS_diff : -(K_err * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ)) ≤ S0.re - S1.re := by
      have h0 : -(C_tail * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ)) ≤ S0.re - E0 :=
        (abs_le.mp htail0).1
      have h1 : S1.re - E1 ≤ C_tail * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) :=
        (abs_le.mp htail1).2
      dsimp only [K_err]
      have hsplit : (2 * C_tail + C_half * Real.exp 4 * (C_half + 4)) * (n : ℝ) ^ ε /
            Real.sqrt (Q₁ : ℝ) =
          C_tail * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) +
          C_tail * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) +
          C_half * Real.exp 4 * (C_half + 4) * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) := by ring
      linarith
    -- Show K_err * n^ε / √Q₁ ≤ (1/2) * c3 * c_6 * n^(-ε)
    have herr_le : K_err * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ) ≤
        (1 / 2 : ℝ) * c3 * c_6 * (n : ℝ) ^ (-ε) := by
      have hQ₁_lb : (2 * K_err / (c3 * c_6)) ^ 2 * (n : ℝ) ^ (4 * ε) ≤ (Q₁ : ℝ) := by
        have h1 : 3 * (2 * K_err / (c3 * c_6)) ^ 2 ≤ C_Q := le_max_right _ _
        have h2 : 3 * (2 * K_err / (c3 * c_6)) ^ 2 * (n : ℝ) ^ (4 * ε) ≤ (Q₀ : ℝ) :=
          (mul_le_mul_of_nonneg_right h1 (by positivity)).trans hQ₀_ge
        linarith
      have hsqrt_lb : (2 * K_err / (c3 * c_6)) * (n : ℝ) ^ (2 * ε) ≤ Real.sqrt (Q₁ : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 * K_err / (c3 * c_6)) * (n : ℝ) ^ (2 * ε))]
        refine Real.sqrt_le_sqrt ?_
        have hsq : ((2 * K_err / (c3 * c_6)) * (n : ℝ) ^ (2 * ε)) ^ 2 =
            (2 * K_err / (c3 * c_6)) ^ 2 * (n : ℝ) ^ (4 * ε) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (2 * ε)) 2, ← Real.rpow_mul hn_pos.le]
          congr 2; ring
        rw [hsq]
        exact hQ₁_lb
      have hsqrtQ_pos : 0 < Real.sqrt (Q₁ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ₁_ge1)
      rw [div_le_iff₀ hsqrtQ_pos]
      have hpow : (n : ℝ) ^ (-ε) * (n : ℝ) ^ (2 * ε) = (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hmul : (1 / 2 : ℝ) * c3 * c_6 * (n : ℝ) ^ (-ε) *
          ((2 * K_err / (c3 * c_6)) * (n : ℝ) ^ (2 * ε)) = K_err * (n : ℝ) ^ ε := by
        have hcc : c3 * c_6 ≠ 0 := (mul_pos hc3_pos hc_6_pos).ne'
        calc (1 / 2 : ℝ) * c3 * c_6 * (n : ℝ) ^ (-ε) *
              ((2 * K_err / (c3 * c_6)) * (n : ℝ) ^ (2 * ε))
            = (c3 * c_6 * (K_err / (c3 * c_6))) * ((n : ℝ) ^ (-ε) * (n : ℝ) ^ (2 * ε)) := by ring
          _ = K_err * (n : ℝ) ^ ε := by rw [mul_div_cancel₀ _ hcc, hpow]
      calc K_err * (n : ℝ) ^ ε
          = (1 / 2 : ℝ) * c3 * c_6 * (n : ℝ) ^ (-ε) *
              ((2 * K_err / (c3 * c_6)) * (n : ℝ) ^ (2 * ε)) := hmul.symm
        _ ≤ (1 / 2 : ℝ) * c3 * c_6 * (n : ℝ) ^ (-ε) * Real.sqrt (Q₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
    have hmain : c3 * c_6 * (n : ℝ) ^ (-ε) ≤ (1 + f3.re) * S1.re := by
      have h1 : c3 * (c_6 * (n : ℝ) ^ (-ε)) ≤ (1 + f3.re) * S1.re :=
        mul_le_mul h1f3_ge hS1_ge (by positivity) (by linarith)
      linarith
    have hcS_le : c_S ≤ (1 / 2 : ℝ) * c3 * c_6 := min_le_left _ _
    have hcS_mul : c_S * (n : ℝ) ^ (-ε) ≤ (1 / 2 : ℝ) * c3 * c_6 * (n : ℝ) ^ (-ε) :=
      mul_le_mul_of_nonneg_right hcS_le (by positivity)
    calc c_S * (n : ℝ) ^ (-ε)
        ≤ (1 / 2 : ℝ) * c3 * c_6 * (n : ℝ) ^ (-ε) := hcS_mul
      _ = c3 * c_6 * (n : ℝ) ^ (-ε) + -((1 / 2 : ℝ) * c3 * c_6 * (n : ℝ) ^ (-ε)) := by ring
      _ ≤ (1 + f3.re) * S1.re + -(K_err * (n : ℝ) ^ ε / Real.sqrt (Q₁ : ℝ)) :=
          add_le_add hmain (neg_le_neg herr_le)
      _ ≤ (1 + f3.re) * S1.re + (S0.re - S1.re) :=
          add_le_add le_rfl hS_diff

end Papers.arxiv_1205_4416
