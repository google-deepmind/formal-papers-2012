/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.ApollonianSingularSeries
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CRT Multiplicativity, Prime Bounds, and Squarefree Euler Product for Apollonian Singular Series

Extends `ApollonianSingularSeries.lean` to composite moduli coprime to 6:
- `varjuGammaBar_eq_top_of_coprime_six`: for every $q \ge 1$ with $\gcd(q, 6) = 1$,
  `varjuGammaBar q = ⊤` ($\mathrm{SL}_2(\mathbb{Z}[i]/q\mathbb{Z}[i])$).
- `ziModCRTEquiv`, `sl2ZiCRTEquiv`, `varjuGammaBarCRTEquiv`: Chinese Remainder Theorem
  equivalences for $\mathrm{ZiMod}(q_1 q_2)$, $\mathrm{SL}_2(\mathrm{ZiMod}(q_1 q_2))$, and
  `varjuGammaBar (q₁ * q₂)`.
- `apollonianLocalDensity_one` & `apollonianLocalDensity_mul_coprime_six`: multiplicativity
  of `apollonianLocalDensity` on moduli coprime to 6.
- `apollonianLocalDensity_norm_le_prime_dvd` & `apollonianLocalDensity_norm_le_prime_not_dvd`:
  exact prime-modulus norm bounds $|\lambda(p)| \le 1/p$ ($p \mid n$) and
  $|\lambda(p)| \le 2/p^2$ ($p \nmid n$) for all primes $p \ge 5$.
- `apollonian_squarefree_euler_product_eq`: exact identity expanding the Euler product
  $\prod_{p \in P} (1 + \lambda(p))$ as $\sum_{S \subseteq P} \lambda(\prod_{p \in S} p)$.
-/

public section

namespace Papers.arxiv_1205_4416

open Matrix Finset

/-! ### 1. Strong Approximation and CRT Equivalences for Moduli Coprime to 6 -/

/-- For every $q \ge 1$ with $\gcd(q, 6) = 1$, `varjuGammaBar q = ⊤`. -/
theorem varjuGammaBar_eq_top_of_coprime_six {q : ℕ} (hq : 1 ≤ q) (hcop6 : Nat.Coprime q 6) :
    varjuGammaBar q = ⊤ := by
  have : NeZero q := ⟨by omega⟩
  have hcop2 : Nat.Coprime q 2 := hcop6.coprime_dvd_right (by norm_num)
  have hq_odd : Odd q := Nat.coprime_two_right.mp hcop2
  rw [eq_top_iff]
  intro g _
  exact inVarjuAk_mem_varjuGammaBar_of_odd hq_odd 72 g (lemma_A_4_coprime_six q hq hcop6 g)

/-- Chinese Remainder Theorem ring isomorphism `ZiMod (q₁ * q₂) ≃+* ZiMod q₁ × ZiMod q₂`
for coprime `q₁, q₂`. -/
@[expose] def ziModCRTEquiv {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    ZiMod (q₁ * q₂) ≃+* ZiMod q₁ × ZiMod q₂ where
  toFun z := (ziModReduce (dvd_mul_right q₁ q₂) z, ziModReduce (dvd_mul_left q₂ q₁) z)
  invFun p := ⟨(ZMod.chineseRemainder hcop).symm (p.1.re, p.2.re),
    (ZMod.chineseRemainder hcop).symm (p.1.im, p.2.im)⟩
  left_inv z := by
    have hcr1 : ∀ x : ZMod (q₁ * q₂),
        ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x = (ZMod.chineseRemainder hcop x).1 :=
      fun x ↦ RingHom.congr_fun
        (Subsingleton.elim (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁))
          ((RingHom.fst (ZMod q₁) (ZMod q₂)).comp (ZMod.chineseRemainder hcop).toRingHom)) x
    have hcr2 : ∀ x : ZMod (q₁ * q₂),
        ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x = (ZMod.chineseRemainder hcop x).2 :=
      fun x ↦ RingHom.congr_fun
        (Subsingleton.elim (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂))
          ((RingHom.snd (ZMod q₁) (ZMod q₂)).comp (ZMod.chineseRemainder hcop).toRingHom)) x
    ext
    · change (ZMod.chineseRemainder hcop).symm
        (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) z.re,
          ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) z.re) = z.re
      rw [hcr1, hcr2, Prod.mk.eta]
      exact (ZMod.chineseRemainder hcop).symm_apply_apply z.re
    · change (ZMod.chineseRemainder hcop).symm
        (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) z.im,
          ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) z.im) = z.im
      rw [hcr1, hcr2, Prod.mk.eta]
      exact (ZMod.chineseRemainder hcop).symm_apply_apply z.im
  right_inv p := by
    have hcr1 : ∀ x : ZMod (q₁ * q₂),
        ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x = (ZMod.chineseRemainder hcop x).1 :=
      fun x ↦ RingHom.congr_fun
        (Subsingleton.elim (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁))
          ((RingHom.fst (ZMod q₁) (ZMod q₂)).comp (ZMod.chineseRemainder hcop).toRingHom)) x
    have hcr2 : ∀ x : ZMod (q₁ * q₂),
        ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x = (ZMod.chineseRemainder hcop x).2 :=
      fun x ↦ RingHom.congr_fun
        (Subsingleton.elim (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂))
          ((RingHom.snd (ZMod q₁) (ZMod q₂)).comp (ZMod.chineseRemainder hcop).toRingHom)) x
    apply Prod.ext
    · ext
      · change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
          ((ZMod.chineseRemainder hcop).symm (p.1.re, p.2.re)) = p.1.re
        rw [hcr1, (ZMod.chineseRemainder hcop).apply_symm_apply]
      · change ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
          ((ZMod.chineseRemainder hcop).symm (p.1.im, p.2.im)) = p.1.im
        rw [hcr1, (ZMod.chineseRemainder hcop).apply_symm_apply]
    · ext
      · change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
          ((ZMod.chineseRemainder hcop).symm (p.1.re, p.2.re)) = p.2.re
        rw [hcr2, (ZMod.chineseRemainder hcop).apply_symm_apply]
      · change ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
          ((ZMod.chineseRemainder hcop).symm (p.1.im, p.2.im)) = p.2.im
        rw [hcr2, (ZMod.chineseRemainder hcop).apply_symm_apply]
  map_mul' x y := by
    apply Prod.ext <;> exact map_mul _ x y
  map_add' x y := by
    apply Prod.ext <;> exact map_add _ x y

/-- Chinese Remainder Theorem equivalence
`SL₂(ZiMod (q₁ * q₂)) ≃ SL₂(ZiMod q₁) × SL₂(ZiMod q₂)` for coprime `q₁, q₂`. -/
@[expose] def sl2ZiCRTEquiv {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    SpecialLinearGroup (Fin 2) (ZiMod (q₁ * q₂)) ≃
      SpecialLinearGroup (Fin 2) (ZiMod q₁) × SpecialLinearGroup (Fin 2) (ZiMod q₂) where
  toFun g := (sl2ZiReduce (dvd_mul_right q₁ q₂) g, sl2ZiReduce (dvd_mul_left q₂ q₁) g)
  invFun p :=
    let M : Matrix (Fin 2) (Fin 2) (ZiMod (q₁ * q₂)) :=
      Matrix.of fun i j ↦ (ziModCRTEquiv hcop).symm (p.1.val i j, p.2.val i j)
    ⟨M, by
      apply (ziModCRTEquiv hcop).injective
      rw [map_one]
      have hdet : ziModCRTEquiv hcop M.det =
          ((M.map (ziModReduce (dvd_mul_right q₁ q₂))).det,
            (M.map (ziModReduce (dvd_mul_left q₂ q₁))).det) := by
        simp only [Matrix.det_fin_two, map_sub, map_mul]
        rfl
      rw [hdet]
      have h1 : M.map (ziModReduce (dvd_mul_right q₁ q₂)) = p.1.val := by
        apply Matrix.ext; intro i j
        exact congr_arg Prod.fst ((ziModCRTEquiv hcop).apply_symm_apply (p.1.val i j, p.2.val i j))
      have h2 : M.map (ziModReduce (dvd_mul_left q₂ q₁)) = p.2.val := by
        apply Matrix.ext; intro i j
        exact congr_arg Prod.snd ((ziModCRTEquiv hcop).apply_symm_apply (p.1.val i j, p.2.val i j))
      rw [h1, h2, p.1.property, p.2.property]
      rfl⟩
  left_inv g := by
    apply SpecialLinearGroup.ext
    intro i j
    exact (ziModCRTEquiv hcop).left_inv (g.val i j)
  right_inv p := by
    apply Prod.ext
    · apply SpecialLinearGroup.ext
      intro i j
      exact congr_arg Prod.fst ((ziModCRTEquiv hcop).apply_symm_apply (p.1.val i j, p.2.val i j))
    · apply SpecialLinearGroup.ext
      intro i j
      exact congr_arg Prod.snd ((ziModCRTEquiv hcop).apply_symm_apply (p.1.val i j, p.2.val i j))

/-- CRT equivalence `varjuGammaBar (q₁ * q₂) ≃ varjuGammaBar q₁ × varjuGammaBar q₂`
for coprime `q₁, q₂ ≥ 1` coprime to 6. -/
@[expose] def varjuGammaBarCRTEquiv {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (hcop1 : Nat.Coprime q₁ 6) (hcop2 : Nat.Coprime q₂ 6) :
    varjuGammaBar (q₁ * q₂) ≃ varjuGammaBar q₁ × varjuGammaBar q₂ where
  toFun g :=
    (⟨(sl2ZiCRTEquiv hcop g.val).1,
        (varjuGammaBar_eq_top_of_coprime_six hq₁ hcop1).symm ▸ Subgroup.mem_top _⟩,
      ⟨(sl2ZiCRTEquiv hcop g.val).2,
        (varjuGammaBar_eq_top_of_coprime_six hq₂ hcop2).symm ▸ Subgroup.mem_top _⟩)
  invFun p :=
    ⟨(sl2ZiCRTEquiv hcop).symm (p.1.val, p.2.val),
      (varjuGammaBar_eq_top_of_coprime_six (Nat.mul_pos hq₁ hq₂)
        (hcop1.mul_left hcop2)).symm ▸ Subgroup.mem_top _⟩
  left_inv g := Subtype.ext ((sl2ZiCRTEquiv hcop).left_inv g.val)
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext (congr_arg Prod.fst ((sl2ZiCRTEquiv hcop).right_inv (p.1.val, p.2.val)))
    · exact Subtype.ext (congr_arg Prod.snd ((sl2ZiCRTEquiv hcop).right_inv (p.1.val, p.2.val)))

/-! ### 2. Multiplicativity of `apollonianLocalDensity` on Moduli Coprime to 6 -/

private lemma sl2ZiReduce_sl2GaussianMod {d q : ℕ} (hd : d ∣ q)
    (g : SpecialLinearGroup (Fin 2) GaussianInt) :
    sl2ZiReduce hd (sl2GaussianMod q g) = sl2GaussianMod d g := by
  apply SpecialLinearGroup.ext
  intro i j
  ext
  · change ZMod.castHom hd (ZMod d) ((g.val i j).re : ZMod q) = ((g.val i j).re : ZMod d)
    simp
  · change ZMod.castHom hd (ZMod d) ((g.val i j).im : ZMod q) = ((g.val i j).im : ZMod d)
    simp

/-- `apollonianLocalDensity` at modulus `q = 1` equals `1`. -/
theorem apollonianLocalDensity_one (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (inst : Fintype (varjuGammaBar 1)) :
    @apollonianLocalDensity v₀ i n 1 inst = 1 := by
  let _ : Fintype (varjuGammaBar 1) := inst
  have hne : (Finset.univ : Finset (varjuGammaBar 1)).Nonempty := ⟨1, Finset.mem_univ _⟩
  have hcard_ne : ((Finset.univ : Finset (varjuGammaBar 1)).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  dsimp only [apollonianLocalDensity, localModularDensity]
  have hram : ∀ x : ℤ, ramanujanSum 1 x = 1 := by
    intro x
    simp [ramanujanSum]
  simp_rw [hram]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, one_div, inv_mul_cancel₀ hcard_ne]

/-- **CRT Multiplicativity of `apollonianLocalDensity` on Moduli Coprime to 6**:
for coprime `q₁, q₂ ≥ 1` with `Nat.Coprime q₁ 6` and `Nat.Coprime q₂ 6`,
`apollonianLocalDensity` factors multiplicatively across `q₁ * q₂`. -/
theorem apollonianLocalDensity_mul_coprime_six (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    {q₁ q₂ : ℕ} (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂)
    (hcop1 : Nat.Coprime q₁ 6) (hcop2 : Nat.Coprime q₂ 6)
    [inst12 : Fintype (varjuGammaBar (q₁ * q₂))] [inst1 : Fintype (varjuGammaBar q₁)]
    [inst2 : Fintype (varjuGammaBar q₂)] :
    apollonianLocalDensity v₀ i n (q₁ * q₂) =
      apollonianLocalDensity v₀ i n q₁ * apollonianLocalDensity v₀ i n q₂ := by
  have hodd1 : Odd q₁ := Nat.coprime_two_right.mp (hcop1.coprime_dvd_right (by norm_num))
  have hodd2 : Odd q₂ := Nat.coprime_two_right.mp (hcop2.coprime_dvd_right (by norm_num))
  let e := varjuGammaBarCRTEquiv hq₁ hq₂ hcop hcop1 hcop2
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
        exact (sl2ZiReduce_sl2GaussianMod (dvd_mul_right q₁ q₂) gLift.val).symm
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
        exact (sl2ZiReduce_sl2GaussianMod (dvd_mul_left q₂ q₁) gLift.val).symm
      have hcong := apollonianSpinToSO_curv_modEq_phase v₀ i q₂ hodd2 gLift
      rw [hred2] at hcong
      exact hcong.sub_right n)
  rw [hG12, hG1, hG2] at hmul
  exact hmul

/-! ### 3. Prime-Modulus Norm Bounds and Squarefree Euler Product -/

/-- `apollonianLocalDensity` at any prime `p` is real (`im = 0`). -/
theorem apollonianLocalDensity_prime_im_eq_zero {p : ℕ} (hp : Nat.Prime p)
    [Fintype (varjuGammaBar p)] (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ) :
    (apollonianLocalDensity v₀ i n p).im = 0 := by
  have hne : (Finset.univ : Finset (varjuGammaBar p)).Nonempty := ⟨1, Finset.mem_univ _⟩
  have hfac := localModularDensity_prime_factor
    (fun _ ↦ (Finset.univ : Finset (varjuGammaBar p)))
    (fun _ g ↦ apollonianSpinPhase v₀ i p g - n) hp hne
  have him := congr_arg Complex.im hfac
  have hcoe : ((p : ℂ) * (((Finset.univ : Finset (varjuGammaBar p)).filter
        (fun g ↦ (p : ℤ) ∣ (apollonianSpinPhase v₀ i p g - n))).card : ℂ) /
      ((Finset.univ : Finset (varjuGammaBar p)).card : ℂ)) =
      (((p : ℝ) * (((Finset.univ : Finset (varjuGammaBar p)).filter
        (fun g ↦ (p : ℤ) ∣ (apollonianSpinPhase v₀ i p g - n))).card : ℝ) /
      ((Finset.univ : Finset (varjuGammaBar p)).card : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcoe, Complex.ofReal_im, Complex.add_im, Complex.one_im, zero_add] at him
  exact him

/-- **Prime-Modulus Norm Bound ($p \mid n$, $p \ge 5$)**:
`‖apollonianLocalDensity v₀ i n p‖ ≤ 1 / (p : ℝ)`. -/
theorem apollonianLocalDensity_norm_le_prime_dvd {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    [Fintype (varjuGammaBar p)]
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) (i : Fin 4) {n : ℤ} (hdvd : (p : ℤ) ∣ n) :
    ‖apollonianLocalDensity v₀ i n p‖ ≤ 1 / (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by omega
  have him := apollonianLocalDensity_prime_im_eq_zero hp v₀ i n
  have hnorm : ‖apollonianLocalDensity v₀ i n p‖ = |(apollonianLocalDensity v₀ i n p).re| := by
    have hz : apollonianLocalDensity v₀ i n p = ((apollonianLocalDensity v₀ i n p).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    conv_lhs => rw [hz]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hfac := apollonian_localFactor_eq_cone_ratio hp hp5 v₀ hdesc hprim i n
  have hn0 : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hdvd
  rw [hn0, descartesConeMod_slice_card_zero p hp3 i, descartesConeMod_card p hp3] at hfac
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  rw [abs_le]
  by_cases hsq : ∃ r : ZMod p, r ^ 2 = -1
  · simp only [hsq, ↓reduceIte] at hfac
    have hcast1 : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
    have hcast2 : (((p ^ 2 - 1) * (p + 1) : ℕ) : ℝ) = ((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by nlinarith)]; push_cast; rfl
    rw [hcast1, hcast2] at hfac
    have hden : 0 < ((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1) := by nlinarith
    have hre_eq : (apollonianLocalDensity v₀ i n p).re = -1 / ((p : ℝ) + 1) := by
      have h1 : (p : ℝ) * ((p : ℝ) ^ 2 - 1) / (((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1)) =
          (p : ℝ) / ((p : ℝ) + 1) := by
        have hsq_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hsq_ne]
      rw [h1] at hfac
      have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith
      field_simp [hp1] at hfac ⊢
      linarith
    rw [hre_eq]
    constructor
    · rw [neg_div, neg_le_neg_iff]
      exact one_div_le_one_div_of_le hp_pos (by linarith)
    · have : -1 / ((p : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
      linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  · simp only [hsq, ↓reduceIte] at hfac
    have hcast1 : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl
    have hcast2 : (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast1, hcast2] at hfac
    have hre_eq : (apollonianLocalDensity v₀ i n p).re = ((p : ℝ) - 1) / ((p : ℝ) ^ 2 + 1) := by
      have hsub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hden_ne : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      have h1 : (p : ℝ) * ((p : ℝ) ^ 2 - 1) / (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1)) =
          (p : ℝ) * ((p : ℝ) + 1) / ((p : ℝ) ^ 2 + 1) := by
        field_simp [hsub_ne, hden_ne]
        ring
      rw [h1] at hfac
      field_simp [hden_ne] at hfac ⊢
      linarith
    rw [hre_eq]
    have hden_pos : 0 < (p : ℝ) ^ 2 + 1 := by positivity
    constructor
    · have : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) ^ 2 + 1) := div_nonneg (by linarith) hden_pos.le
      linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    · rw [div_le_div_iff₀ hden_pos hp_pos]
      nlinarith

/-- **Prime-Modulus Norm Bound ($p \nmid n$, $p \ge 5$)**:
`‖apollonianLocalDensity v₀ i n p‖ ≤ 2 / ((p : ℝ) ^ 2)`. -/
theorem apollonianLocalDensity_norm_le_prime_not_dvd {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    [Fintype (varjuGammaBar p)]
    (v₀ : Fin 4 → ℤ) (hdesc : descartesForm v₀ = 0)
    (hprim : ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j) (i : Fin 4) {n : ℤ} (hndvd : ¬ (p : ℤ) ∣ n) :
    ‖apollonianLocalDensity v₀ i n p‖ ≤ 2 / ((p : ℝ) ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by omega
  have him := apollonianLocalDensity_prime_im_eq_zero hp v₀ i n
  have hnorm : ‖apollonianLocalDensity v₀ i n p‖ = |(apollonianLocalDensity v₀ i n p).re| := by
    have hz : apollonianLocalDensity v₀ i n p = ((apollonianLocalDensity v₀ i n p).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    conv_lhs => rw [hz]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hfac := apollonian_localFactor_eq_cone_ratio hp hp5 v₀ hdesc hprim i n
  have hn_ne : (n : ZMod p) ≠ 0 := fun h0 ↦
    hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0)
  rw [descartesConeMod_slice_card_ne_zero p hp3 i hn_ne, descartesConeMod_card p hp3] at hfac
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_ge5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  rw [abs_le]
  by_cases hsq : ∃ r : ZMod p, r ^ 2 = -1
  · simp only [hsq, ↓reduceIte] at hfac
    have hcast1 : ((p * (p + 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) + 1) := by push_cast; rfl
    have hcast2 : (((p ^ 2 - 1) * (p + 1) : ℕ) : ℝ) = ((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by nlinarith)]; push_cast; rfl
    rw [hcast1, hcast2] at hfac
    have hre_eq : (apollonianLocalDensity v₀ i n p).re = 1 / ((p : ℝ) ^ 2 - 1) := by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by linarith
      have hsq_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      have h1 : (p : ℝ) * ((p : ℝ) * ((p : ℝ) + 1)) / (((p : ℝ) ^ 2 - 1) * ((p : ℝ) + 1)) =
          (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - 1) := by
        field_simp [hp1, hsq_ne]
      rw [h1] at hfac
      field_simp [hsq_ne] at hfac ⊢
      linarith
    rw [hre_eq]
    have hden_pos : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
    constructor
    · have : 0 ≤ 1 / ((p : ℝ) ^ 2 - 1) := div_nonneg zero_le_one hden_pos.le
      linarith [show (0 : ℝ) ≤ 2 / ((p : ℝ) ^ 2) by positivity]
    · rw [div_le_div_iff₀ hden_pos (sq_pos_of_pos hp_pos)]
      nlinarith
  · simp only [hsq, ↓reduceIte] at hfac
    have hcast1 : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    have hcast2 : (((p - 1) * (p ^ 2 + 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hcast1, hcast2] at hfac
    have hre_eq : (apollonianLocalDensity v₀ i n p).re = -1 / ((p : ℝ) ^ 2 + 1) := by
      have hsub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
      have hden_ne : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
      have h1 : (p : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) / (((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 1)) =
          (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 1) := by
        field_simp [hsub_ne, hden_ne]
      rw [h1] at hfac
      field_simp [hden_ne] at hfac ⊢
      linarith
    rw [hre_eq]
    have hden_pos : 0 < (p : ℝ) ^ 2 + 1 := by positivity
    constructor
    · rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hden_pos (sq_pos_of_pos hp_pos)]
      nlinarith
    · have : -1 / ((p : ℝ) ^ 2 + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le
      linarith [show (0 : ℝ) ≤ 2 / ((p : ℝ) ^ 2) by positivity]

/-- **Squarefree Euler Product Expansion for Apollonian Local Densities**:
for any finite set `P` of primes `≥ 5`,
$$\prod_{p \in P} (1 + \lambda(p)) =
  \sum_{S \subseteq P} \lambda\!\left(\prod_{p \in S} p\right).$$ -/
theorem apollonian_squarefree_euler_product_eq (v₀ : Fin 4 → ℤ) (i : Fin 4) (n : ℤ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p) :
    ∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i n p) =
      ∑ S ∈ P.powerset, apollonianLocalDensity0 v₀ i n (∏ p ∈ S, p) := by
  let dens : ℕ → ℂ := fun q ↦
    if 1 ≤ q ∧ Nat.Coprime q 6 then apollonianLocalDensity0 v₀ i n q else 0
  have h1 : dens 1 = 1 := by
    have : Finite (varjuGammaBar 1) := finite_varjuGammaBar_of_neZero 1
    let : Fintype (varjuGammaBar 1) := Fintype.ofFinite _
    simp [dens, apollonianLocalDensity0_eq v₀ i n one_ne_zero,
      apollonianLocalDensity_one v₀ i n _]
  have hmul : ∀ q₁ q₂ : ℕ, Nat.Coprime q₁ q₂ → dens (q₁ * q₂) = dens q₁ * dens q₂ := by
    intro q₁ q₂ hcop
    by_cases h12 : (1 ≤ q₁ ∧ Nat.Coprime q₁ 6) ∧ (1 ≤ q₂ ∧ Nat.Coprime q₂ 6)
    · have hprod : 1 ≤ q₁ * q₂ ∧ Nat.Coprime (q₁ * q₂) 6 :=
        ⟨Nat.mul_pos h12.1.1 h12.2.1, h12.1.2.mul_left h12.2.2⟩
      dsimp only [dens]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hprod).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h12.1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h12.2).elim)]
      have : NeZero q₁ := ⟨by omega⟩
      have : NeZero q₂ := ⟨by omega⟩
      have : NeZero (q₁ * q₂) := ⟨by have := hprod.1; omega⟩
      have : Finite (varjuGammaBar q₁) := finite_varjuGammaBar_of_neZero q₁
      have : Finite (varjuGammaBar q₂) := finite_varjuGammaBar_of_neZero q₂
      have : Finite (varjuGammaBar (q₁ * q₂)) := finite_varjuGammaBar_of_neZero (q₁ * q₂)
      let : Fintype (varjuGammaBar q₁) := Fintype.ofFinite _
      let : Fintype (varjuGammaBar q₂) := Fintype.ofFinite _
      let : Fintype (varjuGammaBar (q₁ * q₂)) := Fintype.ofFinite _
      rw [apollonianLocalDensity0_eq v₀ i n (by have := hprod.1; omega),
        apollonianLocalDensity0_eq v₀ i n (by omega),
        apollonianLocalDensity0_eq v₀ i n (by omega)]
      exact apollonianLocalDensity_mul_coprime_six v₀ i n h12.1.1 h12.2.1 hcop h12.1.2 h12.2.2
    · have hnot : ¬ (1 ≤ q₁ * q₂ ∧ Nat.Coprime (q₁ * q₂) 6) := by
        rintro ⟨hmul_pos, hmul_cop⟩
        apply h12
        have hq₁ : 1 ≤ q₁ := Nat.pos_of_mul_pos_right hmul_pos
        have hq₂ : 1 ≤ q₂ := Nat.pos_of_mul_pos_left hmul_pos
        have hcop_pair := Nat.coprime_mul_iff_left.mp hmul_cop
        exact ⟨⟨hq₁, hcop_pair.1⟩, ⟨hq₂, hcop_pair.2⟩⟩
      simp only [dens, hnot, ↓reduceIte]
      by_cases h1' : 1 ≤ q₁ ∧ Nat.Coprime q₁ 6
      · have h2' : ¬ (1 ≤ q₂ ∧ Nat.Coprime q₂ 6) := fun h2' ↦ h12 ⟨h1', h2'⟩
        simp [h1', h2']
      · simp [h1']
  have hcop6_prime : ∀ p ∈ P, 1 ≤ p ∧ Nat.Coprime p 6 := by
    intro p hp
    obtain ⟨hp_prime, hp5⟩ := hP p hp
    refine ⟨hp_prime.pos, hp_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_⟩
    have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
    have : p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl
    · norm_num at hdvd
    · exact absurd hp_prime (by decide)
  have heuler := squarefree_euler_product P (fun p hp ↦ (hP p hp).1) dens h1 hmul
  have hlhs : ∏ p ∈ P, (1 + apollonianLocalDensity0 v₀ i n p) = ∏ p ∈ P, (1 + dens p) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp [dens, hcop6_prime p hp]
  have hrhs : ∑ S ∈ P.powerset, dens (∏ p ∈ S, p) =
      ∑ S ∈ P.powerset, apollonianLocalDensity0 v₀ i n (∏ p ∈ S, p) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hpos : 1 ≤ ∏ p ∈ S, p :=
      Nat.succ_le_of_lt
        (Finset.prod_pos fun p hp ↦ (hcop6_prime p (Finset.mem_powerset.mp hS hp)).1)
    have hcop6 : Nat.Coprime (∏ p ∈ S, p) 6 :=
      Nat.Coprime.prod_left fun p hp ↦ (hcop6_prime p (Finset.mem_powerset.mp hS hp)).2
    simp [dens, hpos, hcop6]
  rw [hlhs, heuler, hrhs]

end Papers.arxiv_1205_4416
