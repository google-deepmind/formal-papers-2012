/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section8LocalDensity
public import Papers.arxiv_1205_4416.Section8Subvariety
import Papers.arxiv_1205_4416.CriticalExponentStrict
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8 Congruence Counting on the Two-Scale Product Ensemble (v2 Lemma 5.12 / `lem:spec3`)

Proves **v2 Lemma 5.12** (`lem:spec3`, `Apoll19.tex:1822`) on `spinProdEnsemble R₁ R₂` conditional
on `KontorovichOhBisectorCounting` (`hKO`), combining:
- **Case 1 (`q ≤ exp((Δ/10) * R₂)`)**: `hKO.hcoset_equidist` at modulus `4 * q` on `B(R₂)` +
  `varjuGammaBar_curv_cong_density_le` from `Section8LocalDensity.lean`.
- **Case 2 (`q > exp((Δ/10) * R₂)`)**: `exists_coprime_coord_divisor` (4-bucket splitting) +
  `claim_wStar` (`InfiniteVolumeCounting.lean`) + Bertrand's postulate prime `p ≈ exp((Δ/16) * R₁)`
  + `hKO.hcoset_equidist` at modulus `p` on `B(R₁)` + `card_sl2ZiMod_spinIota0_eq_le` from
  `Section8Subvariety.lean`.
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix Real

/-- Upper bound `|varjuGammaBar m| ≤ m ^ 8` for every `m ≥ 1`. -/
private lemma card_varjuGammaBar_le (m : ℕ) (hm : 1 ≤ m) [Fintype (varjuGammaBar m)] :
    Fintype.card (varjuGammaBar m) ≤ m ^ 8 := by
  have : NeZero m := ⟨by omega⟩
  let eZi : ZiMod m ≃ ZMod m × ZMod m :=
    { toFun := fun z ↦ (z.re, z.im)
      invFun := fun z ↦ ⟨z.1, z.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let : Fintype (ZiMod m) := Fintype.ofEquiv (ZMod m × ZMod m) eZi.symm
  have hle : Fintype.card (varjuGammaBar m) ≤
      Fintype.card (Matrix (Fin 2) (Fin 2) (ZiMod m)) := by
    let emb : varjuGammaBar m → Matrix (Fin 2) (Fin 2) (ZiMod m) := fun g ↦ g.val.val
    have hinj : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.ext h)
    exact Fintype.card_le_of_injective emb hinj
  have hmat : Fintype.card (Matrix (Fin 2) (Fin 2) (ZiMod m)) = m ^ 8 := by
    have hzi : Fintype.card (ZiMod m) = m ^ 2 := by
      rw [Fintype.card_congr eZi, Fintype.card_prod, ZMod.card, sq]
    change Fintype.card (Fin 2 → Fin 2 → ZiMod m) = m ^ 8
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hzi]; ring
  exact hle.trans hmat.le

/-- **Prime-Modulus Linear Subvariety Bound on `varjuGammaBar p`** (`p ≥ 5` prime):
for any primitive `vStar : Fin 4 → ℤ` and any `zStar : ℤ`,
`#{g ∈ varjuGammaBar p : ∑ k, (apollonianSpinToSO_lift g) 0 k * vStar k ≡ zStar [ZMOD p]}`
is at most `(6 / p) * |varjuGammaBar p|`. -/
private lemma card_varjuGammaBar_linear_eq_le {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    [Fintype (varjuGammaBar p)] (vStar : Fin 4 → ℤ)
    (hprim : Int.gcd (vStar 0) (Int.gcd (vStar 1) (Int.gcd (vStar 2) (vStar 3))) = 1)
    (zStar : ℤ) :
    (((Finset.univ : Finset (varjuGammaBar p)).filter (fun g ↦
        (∑ k : Fin 4,
          (apollonianSpinToSO (apollonianSpinMod_surjective p g).choose) 0 k * vStar k) ≡
        zStar [ZMOD p])).card : ℝ) ≤
      (6 / (p : ℝ)) * (Fintype.card (varjuGammaBar p) : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp4 : (4 : ZMod p) ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod (by omega)
    simpa [show (4 : ZMod p) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have htop : varjuGammaBar p = ⊤ := varjuGammaBar_eq_top_of_prime_ge_five hp hp5
  let eTop : varjuGammaBar p ≃ SpecialLinearGroup (Fin 2) (ZiMod p) :=
    { toFun := fun g ↦ g.val
      invFun := fun h ↦ ⟨h, htop.symm ▸ Subgroup.mem_top h⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : Fintype (SpecialLinearGroup (Fin 2) (ZiMod p)) := Fintype.ofEquiv (varjuGammaBar p) eTop
  let eConj : SpecialLinearGroup (Fin 2) (ZiMod p) ≃ SpecialLinearGroup (Fin 2) (ZiMod p) :=
    { toFun := fun h ↦ ⟨varjuConjUMod p * h.val * varjuConjUInvMod p, by
        rw [Matrix.det_mul, Matrix.det_mul, h.property, mul_one, ← Matrix.det_mul,
          varjuConjUMod_mul_inv, Matrix.det_one]⟩
      invFun := fun h ↦ ⟨varjuConjUInvMod p * h.val * varjuConjUMod p, by
        rw [Matrix.det_mul, Matrix.det_mul, h.property, mul_one, ← Matrix.det_mul,
          varjuConjUInvMod_mul, Matrix.det_one]⟩
      left_inv := fun h ↦ Subtype.ext (by
        simp only [← Matrix.mul_assoc, varjuConjUInvMod_mul, Matrix.one_mul]
        rw [Matrix.mul_assoc, varjuConjUInvMod_mul, Matrix.mul_one])
      right_inv := fun h ↦ Subtype.ext (by
        simp only [← Matrix.mul_assoc, varjuConjUMod_mul_inv, Matrix.one_mul]
        rw [Matrix.mul_assoc, varjuConjUMod_mul_inv, Matrix.mul_one]) }
  let e := eTop.trans eConj
  let u : Fin 4 → ZMod p := fun i ↦ spinConjJMod p 0 i
  let w : Fin 4 → ZMod p := spinConjJInv4Mod p *ᵥ (fun k ↦ (vStar k : ZMod p))
  have hu_ne : u ≠ 0 := by
    intro h0
    have := congrFun h0 3
    simp [u, spinConjJMod, spinConjJ] at this
  have hw_ne : w ≠ 0 := by
    intro h0
    have hmul : spinConjJMod p *ᵥ w = (4 : ZMod p) • (fun k ↦ (vStar k : ZMod p)) := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, spinConjJMod_mul_inv4, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at hmul
    have hall : ∀ k : Fin 4, (p : ℤ) ∣ vStar k := fun k ↦ by
      have hk := congrFun hmul.symm k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (vStar k) p).mp
        ((mul_eq_zero.mp hk).resolve_left hp4)
    have hd : p ∣ Int.gcd (vStar 0) (Int.gcd (vStar 1) (Int.gcd (vStar 2) (vStar 3))) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp (hall 0))
        (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 1))
          (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 2)) (Int.natCast_dvd.mp (hall 3))))
    rw [hprim] at hd; exact hp.not_dvd_one hd
  have hcond : ∀ g : varjuGammaBar p,
      ((∑ k : Fin 4,
          (apollonianSpinToSO (apollonianSpinMod_surjective p g).choose) 0 k * vStar k) ≡
        zStar [ZMOD p]) ↔
      ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p (e g).val i j * w j =
        (4 : ZMod p) * (zStar : ZMod p) := by
    intro g
    set γ := (apollonianSpinMod_surjective p g).choose
    have hγ : apollonianSpinMod p γ = g := (apollonianSpinMod_surjective p g).choose_spec
    have hmod_so : (4 : ZMod p) • ((apollonianSpinToSO γ).map (Int.castRingHom (ZMod p))) =
        spinConjJMod p * spinIota0Mod p (e g).val * spinConjJInv4Mod p := by
      have h4 := four_smul_apollonianSpinToSO γ
      have hmap := congrArg (Matrix.map · (Int.castRingHom (ZMod p))) h4
      have hmap_lhs : ((4 : ℤ) • apollonianSpinToSO γ).map (Int.castRingHom (ZMod p)) =
          (4 : ZMod p) • ((apollonianSpinToSO γ).map (Int.castRingHom (ZMod p))) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom,
          Int.cast_mul, Int.cast_ofNat]
      have hmap_rhs : (spinIota4Int γ.val.val).map (Int.castRingHom (ZMod p)) =
          spinConjJMod p * spinIota0Mod p (e g).val * spinConjJInv4Mod p := by
        unfold spinIota4Int
        rw [Matrix.map_mul, Matrix.map_mul]
        have hU : (varjuConjU * γ.val.val * varjuConjUInv).map (gaussianToZiMod p) = (e g).val := by
          have hg1 : γ.val.val.map (gaussianToZiMod p) = g.val.val :=
            congrArg (fun x : varjuGammaBar p ↦ x.val.val) hγ
          have hU1 : varjuConjU.map (gaussianToZiMod p) = varjuConjUMod p := by
            ext i j <;> (fin_cases i <;> fin_cases j <;>
              simp [varjuConjU, varjuConjUMod, gaussianToZiMod])
          have hU2 : varjuConjUInv.map (gaussianToZiMod p) = varjuConjUInvMod p := by
            ext i j <;> (fin_cases i <;> fin_cases j <;>
              simp [varjuConjUInv, varjuConjUInvMod, gaussianToZiMod])
          rw [Matrix.map_mul, Matrix.map_mul, hU1, hg1, hU2]; rfl
        have hiota : (spinIota0Int (varjuConjU * γ.val.val * varjuConjUInv)).map
            (Int.castRingHom (ZMod p)) = spinIota0Mod p (e g).val := by
          rw [← hU]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [spinIota0Int, spinIota0Mod, gaussianToZiMod]
        rw [hiota]; rfl
      rw [← hmap_lhs, ← hmap_rhs, hmap]
    have hlhs : ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p (e g).val i j * w j =
        (4 : ZMod p) *
          ∑ k : Fin 4, ((apollonianSpinToSO γ 0 k : ℤ) : ZMod p) * (vStar k : ZMod p) := by
      have h1 : ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p (e g).val i j * w j =
          ((spinConjJMod p * spinIota0Mod p (e g).val * spinConjJInv4Mod p) *ᵥ
            (fun k ↦ (vStar k : ZMod p))) 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p (e g).val i j * w j =
          (spinConjJMod p *ᵥ (spinIota0Mod p (e g).val *ᵥ w)) 0
        simp only [u, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [h1, ← hmod_so, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hlhs, ← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hp4 h⟩
  have hcard_eq : ((Finset.univ : Finset (varjuGammaBar p)).filter (fun g ↦
      (∑ k : Fin 4,
        (apollonianSpinToSO (apollonianSpinMod_surjective p g).choose) 0 k * vStar k) ≡
      zStar [ZMOD p])).card =
      ((Finset.univ : Finset (SpecialLinearGroup (Fin 2) (ZiMod p))).filter (fun h ↦
        ∑ i : Fin 4, ∑ j : Fin 4, u i * spinIota0Mod p h.val i j * w j =
          (4 : ZMod p) * (zStar : ZMod p))).card := by
    refine Finset.card_bij (fun g _ ↦ e g) ?_ ?_ ?_
    · intro g hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond g).mp (Finset.mem_filter.mp hg).2⟩
    · intro g₁ _ g₂ _ heq; exact e.injective heq
    · intro h hh
      exact ⟨e.symm h, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcond (e.symm h)).mpr (by simpa using (Finset.mem_filter.mp hh).2)⟩, e.apply_symm_apply h⟩
  rw [hcard_eq, Fintype.card_congr e]
  exact card_sl2ZiMod_spinIota0_eq_le hp5 u w hu_ne hw_ne ((4 : ZMod p) * (zStar : ZMod p))

/-- Helper: `Int.gcd` of 4 integers divides each coordinate. -/
private lemma int_gcd4_dvd (v : Fin 4 → ℤ) (k : Fin 4) :
    (Int.gcd (v 0) (Int.gcd (v 1) (Int.gcd (v 2) (v 3))) : ℤ) ∣ v k := by
  fin_cases k
  · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  · exact Int.natCast_dvd.mpr
      ((Nat.gcd_dvd_right (v 0).natAbs _).trans (Nat.gcd_dvd_left (v 1).natAbs _))
  · exact Int.natCast_dvd.mpr
      ((Nat.gcd_dvd_right (v 0).natAbs _).trans
        ((Nat.gcd_dvd_right (v 1).natAbs _).trans (Nat.gcd_dvd_left (v 2).natAbs _)))
  · exact Int.natCast_dvd.mpr
      ((Nat.gcd_dvd_right (v 0).natAbs _).trans
        ((Nat.gcd_dvd_right (v 1).natAbs _).trans (Nat.gcd_dvd_right (v 2).natAbs _)))

/-- Case 1 of Lemma 5.1 (`q ≤ exp((Δ/10) * R₂)`). -/
private lemma lem_spec3_case1 (hKO : KontorovichOhBisectorCounting) {v₀ : Fin 4 → ℤ}
    (hdesc : descartesForm v₀ = 0)
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1)
    {R₁ R₂ : ℝ} (hR₂_nn : 0 ≤ R₂)
    (hB2_ge : (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R₂) ≤
      ((apollonianSpinBall R₂).card : ℝ))
    {q : ℕ} (hq : 1 ≤ q)
    (hcase1 : (q : ℝ) ≤ Real.exp (((apollonianCriticalExponent - hKO.Θ₀) / 10) * R₂))
    (r : ℤ) :
    (((spinProdEnsemble R₁ R₂).filter (fun p ↦
        (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
      (2 ^ 30 + (4 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
        ((spinProdEnsemble R₁ R₂).card : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set Δ := apollonianCriticalExponent - hKO.Θ₀
  have hΔ : 0 < Δ := sub_pos.mpr hKO.hΘ₀_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have : NeZero (4 * q) := ⟨by omega⟩
  have : Finite (varjuGammaBar (4 * q)) := finite_varjuGammaBar_of_neZero (4 * q)
  let : Fintype (varjuGammaBar (4 * q)) := Fintype.ofFinite _
  have hE_card : ((spinProdEnsemble R₁ R₂).card : ℝ) =
      ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
    dsimp only [spinProdEnsemble]
    rw [Finset.card_product, Finset.card_attach, Finset.card_attach]; push_cast; rfl
  have hper_γ1 : ∀ γ₁ : {x // x ∈ apollonianSpinBall R₁},
      (((apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
        ((2 ^ 30 : ℝ) / Real.sqrt (q : ℝ)) * ((apollonianSpinBall R₂).card : ℝ) +
        ((4 * q : ℕ) : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₂) := by
    intro γ₁
    let g₁ : apollonianSpinGroup := ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩
    let m₁ : varjuGammaBar (4 * q) := apollonianSpinMod (4 * q) g₁
    let goodCosets := (Finset.univ : Finset (varjuGammaBar (4 * q))).filter
      (fun g₂ ↦ apollonianSpinPhaseFull v₀ 0 q (m₁ * g₂) ≡ r [ZMOD q])
    have hcard_good : goodCosets.card =
        ((Finset.univ : Finset (varjuGammaBar (4 * q))).filter
          (fun g ↦ apollonianSpinPhaseFull v₀ 0 q g ≡ r [ZMOD q])).card := by
      refine Finset.card_bij (fun g₂ _ ↦ m₁ * g₂) ?_ ?_ ?_
      · intro g₂ hg₂
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg₂).2⟩
      · intro a _ b _ h; exact mul_left_cancel h
      · intro g hg
        exact ⟨m₁⁻¹ * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hg).2⟩, mul_inv_cancel_left m₁ g⟩
    have hsum_cosets : (((apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) =
        ∑ g₂ ∈ goodCosets,
          (((apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
            apollonianSpinMod (4 * q)
              ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩ =
              g₂)).card : ℝ) := by
      rw [← Nat.cast_sum]; congr 1
      rw [← Finset.card_biUnion]
      · congr 1; ext γ₂
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and,
          goodCosets, Finset.mem_univ]
        constructor
        · intro hcong
          let g₂ : apollonianSpinGroup :=
            ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩
          refine ⟨apollonianSpinMod (4 * q) g₂, ?_, rfl⟩
          have hprod_mod : apollonianSpinMod (4 * q) (g₁ * g₂) =
              m₁ * apollonianSpinMod (4 * q) g₂ := map_mul _ _ _
          have hph := apollonianSpinToSO_curv_modEq_phaseFull v₀ 0 q (g₁ * g₂)
          rw [hprod_mod] at hph
          exact hph.symm.trans hcong
        · rintro ⟨m₂, hph, hm₂⟩
          let g₂ : apollonianSpinGroup :=
            ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩
          have hprod_mod : apollonianSpinMod (4 * q) (g₁ * g₂) = m₁ * m₂ := by
            rw [map_mul, hm₂]
          have hph' := apollonianSpinToSO_curv_modEq_phaseFull v₀ 0 q (g₁ * g₂)
          rw [hprod_mod] at hph'
          exact hph'.trans hph
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro x h1 h2
        exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsum_cosets]
    calc ∑ g₂ ∈ goodCosets,
          (((apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
            apollonianSpinMod (4 * q)
              ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩ =
              g₂)).card : ℝ)
        ≤ ∑ _g₂ ∈ goodCosets,
            ((1 / (Fintype.card (varjuGammaBar (4 * q)) : ℝ)) *
              ((apollonianSpinBall R₂).card : ℝ) + hKO.cMix * Real.exp (hKO.Θ₀ * R₂)) := by
          refine Finset.sum_le_sum fun g₂ _ ↦ ?_
          have heq := hKO.hcoset_equidist (4 * q) g₂ R₂ hR₂_nn
          linarith [(abs_le.mp heq).2]
      _ = (goodCosets.card : ℝ) / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) *
            ((apollonianSpinBall R₂).card : ℝ) +
          (goodCosets.card : ℝ) * hKO.cMix * Real.exp (hKO.Θ₀ * R₂) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((2 ^ 30 : ℝ) / Real.sqrt (q : ℝ)) * ((apollonianSpinBall R₂).card : ℝ) +
          ((4 * q : ℕ) : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₂) := by
          have h1 : (goodCosets.card : ℝ) / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) ≤
              (2 ^ 30 : ℝ) / Real.sqrt (q : ℝ) := by
            rw [hcard_good]; exact varjuGammaBar_curv_cong_density_le hdesc hprim hq r
          have h2 : (goodCosets.card : ℝ) ≤ ((4 * q : ℕ) : ℝ) ^ 8 := by
            have hc : goodCosets.card ≤ (4 * q) ^ 8 := (Finset.card_filter_le _ _).trans (by
              rw [Finset.card_univ]; exact card_varjuGammaBar_le (4 * q) (by omega))
            exact_mod_cast hc
          have hcMix := hKO.hcMix
          have hB2_nn : (0 : ℝ) ≤ ((apollonianSpinBall R₂).card : ℝ) := Nat.cast_nonneg _
          have ht1 : (goodCosets.card : ℝ) / (Fintype.card (varjuGammaBar (4 * q)) : ℝ) *
              ((apollonianSpinBall R₂).card : ℝ) ≤
              ((2 ^ 30 : ℝ) / Real.sqrt (q : ℝ)) * ((apollonianSpinBall R₂).card : ℝ) :=
            mul_le_mul_of_nonneg_right h1 hB2_nn
          have ht2 : (goodCosets.card : ℝ) * hKO.cMix * Real.exp (hKO.Θ₀ * R₂) ≤
              ((4 * q : ℕ) : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hcMix) (Real.exp_pos _).le
          linarith
  have htot : (((spinProdEnsemble R₁ R₂).filter (fun p ↦
        (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) =
      ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
        (((apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hp).2⟩⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
    · rintro ⟨γ₁, γ₂⟩ hmem
      exact ⟨(γ₁, γ₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2⟩, rfl⟩
  rw [htot, hE_card]
  have herr : ((4 * q : ℕ) : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₂) ≤
      ((4 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
        ((apollonianSpinBall R₂).card : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hq85 : (q : ℝ) ^ (8.5 : ℝ) ≤ Real.exp (Δ * R₂) := by
      calc (q : ℝ) ^ (8.5 : ℝ)
          ≤ (Real.exp ((Δ / 10) * R₂)) ^ (8.5 : ℝ) :=
            Real.rpow_le_rpow hq_pos.le hcase1 (by norm_num)
        _ = Real.exp ((Δ / 10) * R₂ * 8.5) := (Real.exp_mul _ _).symm
        _ ≤ Real.exp (Δ * R₂) := Real.exp_le_exp.mpr (by nlinarith)
    have hq_exp : (q : ℝ) ^ 8 * Real.exp (hKO.Θ₀ * R₂) ≤
        Real.exp (apollonianCriticalExponent * R₂) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 : (q : ℝ) ^ 8 = (q : ℝ) ^ (8.5 : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hq_pos, show (8.5 : ℝ) + -(1 / 2 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      rw [h1, mul_assoc, mul_comm ((q : ℝ) ^ (-(1 / 2 : ℝ))), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (q : ℝ) ^ (8.5 : ℝ) * Real.exp (hKO.Θ₀ * R₂)
          ≤ Real.exp (Δ * R₂) * Real.exp (hKO.Θ₀ * R₂) :=
            mul_le_mul_of_nonneg_right hq85 (Real.exp_pos _).le
        _ = Real.exp (apollonianCriticalExponent * R₂) := by
            rw [← Real.exp_add]; congr 1; dsimp only [Δ]; ring
    have hcMain_pos : 0 < hKO.cMain / 2 := by linarith [hKO.hcMain]
    have hexp_le : Real.exp (apollonianCriticalExponent * R₂) ≤
        ((apollonianSpinBall R₂).card : ℝ) / (hKO.cMain / 2) :=
      (le_div_iff₀ hcMain_pos).mpr (by linarith)
    have h4q : ((4 * q : ℕ) : ℝ) ^ 8 = (4 : ℝ) ^ 8 * (q : ℝ) ^ 8 := by push_cast; ring
    rw [h4q]
    calc (4 : ℝ) ^ 8 * (q : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₂)
        = (4 : ℝ) ^ 8 * hKO.cMix * ((q : ℝ) ^ 8 * Real.exp (hKO.Θ₀ * R₂)) := by ring
      _ ≤ (4 : ℝ) ^ 8 * hKO.cMix *
            (Real.exp (apollonianCriticalExponent * R₂) * (q : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hq_exp (by have := hKO.hcMix; positivity)
      _ ≤ (4 : ℝ) ^ 8 * hKO.cMix *
            (((apollonianSpinBall R₂).card : ℝ) / (hKO.cMain / 2) * (q : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le (by positivity))
            (by have := hKO.hcMix; positivity)
      _ = ((4 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
            ((apollonianSpinBall R₂).card : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have hinv_sqrt : 1 / Real.sqrt (q : ℝ) = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg hq_pos.le]
  calc ∑ γ₁ ∈ (apollonianSpinBall R₁).attach,
        (((apollonianSpinBall R₂).attach.filter (fun γ₂ ↦
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ)
      ≤ ∑ _γ₁ ∈ (apollonianSpinBall R₁).attach,
          ((2 ^ 30 + (4 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
            ((apollonianSpinBall R₂).card : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
        refine Finset.sum_le_sum fun γ₁ _ ↦ ?_
        have h1 := hper_γ1 γ₁
        have h2 : (2 ^ 30 : ℝ) / Real.sqrt (q : ℝ) * ((apollonianSpinBall R₂).card : ℝ) =
            (2 ^ 30 : ℝ) * ((apollonianSpinBall R₂).card : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_one_div, hinv_sqrt]; ring
        linarith
    _ = (2 ^ 30 + (4 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
          (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ)) *
          (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring

/-- Per-`γ₂` bound in Case 2 of Lemma 5.1 via `claim_wStar` and prime reduction `p ≥ 5`. -/
private lemma lem_spec3_case2_per_γ2 (hKO : KontorovichOhBisectorCounting) {v₀ : Fin 4 → ℤ}
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1)
    {R₁ R₂ : ℝ} (hR₁_nn : 0 ≤ R₁) {q p : ℕ} (hq : 1 ≤ q)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hT₁_lt_q : ∀ q' : ℕ, q ≤ q' ^ 4 → 120 * (Nat.ceil (4096 * Real.exp R₁)) ^ 4 < q')
    (r : ℤ) (γ₂ : {x // x ∈ apollonianSpinBall R₂}) :
    (((apollonianSpinBall R₁).attach.filter (fun γ₁ ↦
        (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
      (6 / (p : ℝ)) * ((apollonianSpinBall R₁).card : ℝ) +
      (p : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₁) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (varjuGammaBar p) := finite_varjuGammaBar_of_neZero p
  let : Fintype (varjuGammaBar p) := Fintype.ofFinite _
  set T₁ : ℕ := Nat.ceil (4096 * Real.exp R₁)
  have hT₁_pos : 1 ≤ T₁ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 : 4096 * Real.exp R₁ ≤ 0 := by simpa [T₁] using Nat.ceil_eq_zero.mp h0
    linarith [Real.exp_pos R₁])
  set S₁ := (apollonianSpinBall R₁).attach.filter (fun γ₁ ↦
    (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 ≡ r [ZMOD q])
  by_cases hSne : S₁.Nonempty
  · let g₂ : apollonianSpinGroup := ⟨γ₂.val, ((mem_apollonianSpinBall R₂ γ₂.val).mp γ₂.property).2⟩
    let v : Fin 4 → ℤ := apollonianSpinToSO g₂ *ᵥ v₀
    have hv_prim : Int.gcd (v 0) (Int.gcd (v 1) (Int.gcd (v 2) (v 3))) = 1 := by
      have hg2_inv : apollonianSpinToSO g₂⁻¹ * apollonianSpinToSO g₂ = 1 := by
        rw [← apollonianSpinToSO_mul, inv_mul_cancel, apollonianSpinToSO_one]
      have hv0_eq : apollonianSpinToSO g₂⁻¹ *ᵥ v = v₀ := by
        dsimp only [v]; rw [Matrix.mulVec_mulVec, hg2_inv, Matrix.one_mulVec]
      set d := Int.gcd (v 0) (Int.gcd (v 1) (Int.gcd (v 2) (v 3)))
      have hd_v0 : ∀ j : Fin 4, (d : ℤ) ∣ v₀ j := fun j ↦ by
        rw [← hv0_eq]
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (int_gcd4_dvd v k) _
      have hd_gcd : d ∣ Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) :=
        Nat.dvd_gcd (Int.natCast_dvd.mp (hd_v0 0))
          (Nat.dvd_gcd (Int.natCast_dvd.mp (hd_v0 1))
            (Nat.dvd_gcd (Int.natCast_dvd.mp (hd_v0 2)) (Int.natCast_dvd.mp (hd_v0 3))))
      rw [hprim] at hd_gcd
      exact Nat.eq_one_of_dvd_one hd_gcd
    obtain ⟨j₀, q', hq'_dvd, _, hq4, hcop_j0⟩ := exists_coprime_coord_divisor v hv_prim hq
    let σ := Equiv.swap (0 : Fin 4) j₀
    let v_sw : Fin 4 → ℤ := fun k ↦ v (σ k)
    let rowMap : {x // x ∈ apollonianSpinBall R₁} → (Fin 4 → ℤ) := fun γ₁ k ↦
      apollonianSpinToSO ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ 0 (σ k)
    have hlift := claim_wStar (S₁.image rowMap) v_sw r q' T₁ hT₁_pos (hT₁_lt_q q' hq4)
      (by simpa [v_sw, σ] using hcop_j0)
      (by
        intro w hw k
        rw [Finset.mem_image] at hw
        obtain ⟨γ₁, _, rfl⟩ := hw
        have hab := apollonianSpinToSO_ball_entry_abs_le γ₁ 0 (σ k)
        have hle : ((rowMap γ₁ k).natAbs : ℝ) ≤ (T₁ : ℝ) := by
          calc ((rowMap γ₁ k).natAbs : ℝ) = |((rowMap γ₁ k : ℤ) : ℝ)| := by
                rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
            _ ≤ 4096 * Real.exp R₁ := hab
            _ ≤ (T₁ : ℝ) := Nat.le_ceil _
        exact_mod_cast hle)
      (by
        intro w hw
        rw [Finset.mem_image] at hw
        obtain ⟨γ₁, hγ₁, rfl⟩ := hw
        have hcong_q := (Finset.mem_filter.mp hγ₁).2
        have hcong_q' := hcong_q.of_dvd (Int.natCast_dvd_natCast.mpr hq'_dvd)
        have hsum_eq : (∑ k : Fin 4, rowMap γ₁ k * v_sw k) =
            (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 := by
          dsimp only [rowMap, v_sw, spinProdMat, spinProdElem]
          rw [apollonianSpinToSO_mul, ← Matrix.mulVec_mulVec]
          change ∑ k : Fin 4, _ * v (σ k) = ∑ k : Fin 4, _ * v k
          exact Equiv.sum_comp σ (fun k ↦
            apollonianSpinToSO
              ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ 0 k * v k)
        rw [hsum_eq]; exact hcong_q')
    obtain ⟨vStar_sw, hvStar_ne, zStar, hvStar_eq⟩ := hlift
    let vStar : Fin 4 → ℤ := fun k ↦ vStar_sw (σ k)
    set g := Int.gcd (vStar 0) (Int.gcd (vStar 1) (Int.gcd (vStar 2) (vStar 3)))
    have hg_pos : 0 < g := by
      by_contra hg0
      have hg0' : g = 0 := by omega
      have h0 : vStar 0 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp hg0').1
      have h123 : Int.gcd (vStar 1) (Int.gcd (vStar 2) (vStar 3)) = 0 :=
        (Nat.gcd_eq_zero_iff.mp hg0').2
      have h1 : vStar 1 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h123).1
      have h23 : Int.gcd (vStar 2) (vStar 3) = 0 := (Nat.gcd_eq_zero_iff.mp h123).2
      have h2 : vStar 2 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h23).1
      have h3 : vStar 3 = 0 := Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h23).2
      apply hvStar_ne; ext k
      have : vStar (σ k) = 0 := by
        generalize σ k = m; fin_cases m <;> simp [h0, h1, h2, h3]
      simpa [vStar, σ] using this
    have heq_unsw : ∀ γ₁ ∈ S₁,
        (∑ k : Fin 4,
          apollonianSpinToSO ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ 0 k *
            vStar k) = zStar := by
      intro γ₁ hγ₁
      have h1 := hvStar_eq (rowMap γ₁) (Finset.mem_image_of_mem rowMap hγ₁)
      rw [← h1]
      have hrew : ∀ k : Fin 4, rowMap γ₁ k * vStar_sw k =
          apollonianSpinToSO
            ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ 0 (σ k) *
            vStar (σ k) := fun k ↦ by
        dsimp only [rowMap, vStar, σ]; rw [Equiv.swap_apply_self]
      simp_rw [hrew]
      exact (Equiv.sum_comp σ (fun k ↦
        apollonianSpinToSO ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ 0 k *
          vStar k)).symm
    obtain ⟨γ₁₀, hγ₁₀⟩ := hSne
    have hg_z : (g : ℤ) ∣ zStar := by
      rw [← heq_unsw γ₁₀ hγ₁₀]
      exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (int_gcd4_dvd vStar k) _
    let vStar' : Fin 4 → ℤ := fun k ↦ vStar k / (g : ℤ)
    let zStar' : ℤ := zStar / (g : ℤ)
    have hvStar'_prim :
        Int.gcd (vStar' 0) (Int.gcd (vStar' 1) (Int.gcd (vStar' 2) (vStar' 3))) = 1 := by
      set d := Int.gcd (vStar' 0) (Int.gcd (vStar' 1) (Int.gcd (vStar' 2) (vStar' 3)))
      have hgd_v : ∀ k : Fin 4, ((g * d : ℕ) : ℤ) ∣ vStar k := fun k ↦ by
        rw [Nat.cast_mul, ← Int.mul_ediv_cancel' (int_gcd4_dvd vStar k)]
        exact mul_dvd_mul_left (g : ℤ) (int_gcd4_dvd vStar' k)
      have hgd_dvd : g * d ∣ g :=
        Nat.dvd_gcd (Int.natCast_dvd.mp (hgd_v 0))
          (Nat.dvd_gcd (Int.natCast_dvd.mp (hgd_v 1))
            (Nat.dvd_gcd (Int.natCast_dvd.mp (hgd_v 2)) (Int.natCast_dvd.mp (hgd_v 3))))
      have hd1 : d ∣ 1 :=
        (Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa [mul_one] using hgd_dvd)
      exact Nat.eq_one_of_dvd_one hd1
    have hS1_sub : ∀ γ₁ ∈ S₁,
        (∑ k : Fin 4,
          apollonianSpinToSO ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ 0 k *
            vStar' k) = zStar' := by
      intro γ₁ hγ₁
      have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      apply Int.eq_of_mul_eq_mul_left hg_ne
      rw [Int.mul_ediv_cancel' hg_z, Finset.mul_sum]
      have hrew : ∀ k : Fin 4, (g : ℤ) *
          (apollonianSpinToSO ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ 0 k *
            vStar' k) =
          apollonianSpinToSO ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ 0 k *
            vStar k := fun k ↦ by
        dsimp only [vStar']
        rw [mul_left_comm, Int.mul_ediv_cancel' (int_gcd4_dvd vStar k)]
      simp_rw [hrew]
      exact heq_unsw γ₁ hγ₁
    let goodP := (Finset.univ : Finset (varjuGammaBar p)).filter (fun g₀ ↦
      (∑ k : Fin 4,
        (apollonianSpinToSO (apollonianSpinMod_surjective p g₀).choose) 0 k * vStar' k) ≡
      zStar' [ZMOD p])
    have hS1_le : (S₁.card : ℝ) ≤
        ∑ g₀ ∈ goodP,
          (((apollonianSpinBall R₁).attach.filter (fun γ₁ ↦
            apollonianSpinMod p ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩ =
              g₀)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (by
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun γ₁ hγ₁ ↦ ?_
          let elem : apollonianSpinGroup :=
            ⟨γ₁.val, ((mem_apollonianSpinBall R₁ γ₁.val).mp γ₁.property).2⟩
          refine Finset.mem_biUnion.mpr ⟨apollonianSpinMod p elem, ?_,
            Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, rfl⟩⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hlift_mod : sl2GaussianMod p
              (apollonianSpinMod_surjective p (apollonianSpinMod p elem)).choose.val =
              sl2GaussianMod p elem.val :=
            congrArg Subtype.val
              (apollonianSpinMod_surjective p (apollonianSpinMod p elem)).choose_spec
          have hso_mod := apollonianSpinToSO_modEq_of_sl2GaussianMod_eq p
            (hp.odd_of_ne_two (by omega)) _ _ hlift_mod
          have hsum_mod : (∑ k : Fin 4,
              (apollonianSpinToSO (apollonianSpinMod_surjective p
                (apollonianSpinMod p elem)).choose) 0 k * vStar' k) ≡
              (∑ k : Fin 4, apollonianSpinToSO elem 0 k * vStar' k) [ZMOD p] := by
            have hpt : ∀ k : Fin 4,
                (apollonianSpinToSO (apollonianSpinMod_surjective p
                  (apollonianSpinMod p elem)).choose) 0 k * vStar' k ≡
                apollonianSpinToSO elem 0 k * vStar' k [ZMOD p] := fun k ↦
              (hso_mod 0 k).mul_right (vStar' k)
            rw [← ZMod.intCast_eq_intCast_iff]
            push_cast
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (hpt k)
            simpa using this
          rw [hS1_sub γ₁ hγ₁] at hsum_mod
          exact hsum_mod
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro x h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    calc (S₁.card : ℝ)
        ≤ ∑ _g₀ ∈ goodP,
            ((1 / (Fintype.card (varjuGammaBar p) : ℝ)) * ((apollonianSpinBall R₁).card : ℝ) +
              hKO.cMix * Real.exp (hKO.Θ₀ * R₁)) :=
          hS1_le.trans (Finset.sum_le_sum fun g₀ _ ↦ by
            have heq := hKO.hcoset_equidist p g₀ R₁ hR₁_nn
            linarith [(abs_le.mp heq).2])
      _ = (goodP.card : ℝ) / (Fintype.card (varjuGammaBar p) : ℝ) *
            ((apollonianSpinBall R₁).card : ℝ) +
          (goodP.card : ℝ) * hKO.cMix * Real.exp (hKO.Θ₀ * R₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (6 / (p : ℝ)) * ((apollonianSpinBall R₁).card : ℝ) +
          (p : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₁) := by
          have h1 : (goodP.card : ℝ) / (Fintype.card (varjuGammaBar p) : ℝ) ≤ 6 / (p : ℝ) := by
            have hpos : (0 : ℝ) < (Fintype.card (varjuGammaBar p) : ℝ) := by
              exact_mod_cast Fintype.card_pos_iff.mpr ⟨(1 : varjuGammaBar p)⟩
            exact (div_le_iff₀ hpos).mpr
              (card_varjuGammaBar_linear_eq_le hp hp5 vStar' hvStar'_prim zStar')
          have h2 : (goodP.card : ℝ) ≤ (p : ℝ) ^ 8 := by
            have hc : goodP.card ≤ p ^ 8 := (Finset.card_filter_le _ _).trans (by
              rw [Finset.card_univ]; exact card_varjuGammaBar_le p hp.one_le)
            exact_mod_cast hc
          have hcMix := hKO.hcMix
          have ht1 : (goodP.card : ℝ) / (Fintype.card (varjuGammaBar p) : ℝ) *
              ((apollonianSpinBall R₁).card : ℝ) ≤
              (6 / (p : ℝ)) * ((apollonianSpinBall R₁).card : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          have ht2 : (goodP.card : ℝ) * hKO.cMix * Real.exp (hKO.Θ₀ * R₁) ≤
              (p : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₁) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hcMix) (Real.exp_pos _).le
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty, Nat.cast_zero]
    have := hKO.hcMix; positivity

/-- Case 2 of Lemma 5.1 (`q > exp((Δ/10) * R₂)`). -/
private lemma lem_spec3_case2 (hKO : KontorovichOhBisectorCounting) {v₀ : Fin 4 → ℤ}
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1)
    {R₁ R₂ η₀ : ℝ} (hR₁_nn : 0 ≤ R₁)
    (hB1_ge : (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R₁) ≤
      ((apollonianSpinBall R₁).card : ℝ))
    (hP_arg : (2 : ℝ) ≤ ((apollonianCriticalExponent - hKO.Θ₀) / 16) * R₁)
    (hΔR : 200 ≤ ((apollonianCriticalExponent - hKO.Θ₀) / 40) * R₂ - 4 * R₁)
    {q : ℕ} (hq : 1 ≤ q)
    (hq_gt : Real.exp (((apollonianCriticalExponent - hKO.Θ₀) / 10) * R₂) < (q : ℝ))
    (hq_rpow_le : (q : ℝ) ^ η₀ ≤ Real.exp (((apollonianCriticalExponent - hKO.Θ₀) / 16) * R₁))
    (r : ℤ) :
    (((spinProdEnsemble R₁ R₂).filter (fun p ↦
        (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
      (12 + (2 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
        ((spinProdEnsemble R₁ R₂).card : ℝ) * (q : ℝ) ^ (-η₀) := by
  set Δ := apollonianCriticalExponent - hKO.Θ₀
  have hΔ : 0 < Δ := sub_pos.mpr hKO.hΘ₀_lt
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set P_real := Real.exp ((Δ / 16) * R₁)
  have hP_ge5 : (5 : ℝ) ≤ P_real := by
    have h25 : (2.5 : ℝ) ≤ Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    have h5e2 : (5 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    exact h5e2.trans (Real.exp_le_exp.mpr hP_arg)
  set P : ℕ := Nat.floor P_real
  have hP_nat5 : 5 ≤ P := Nat.le_floor hP_ge5
  obtain ⟨p, hp, hP_lt_p, hp_le_2P⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
  have hp5 : 5 ≤ p := by omega
  have hp_gt_Preal : P_real / 2 ≤ (p : ℝ) := by
    have h1 : P_real - 1 < (P : ℝ) := Nat.sub_one_lt_floor P_real
    have h2 : (P : ℝ) < (p : ℝ) := by exact_mod_cast hP_lt_p
    linarith
  have hp_le_2Preal : (p : ℝ) ≤ 2 * P_real := by
    have h1 : (p : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hp_le_2P
    have h2 : (P : ℝ) ≤ P_real := Nat.floor_le (by positivity)
    linarith
  have hT₁_lt_q : ∀ q' : ℕ, q ≤ q' ^ 4 → 120 * (Nat.ceil (4096 * Real.exp R₁)) ^ 4 < q' := by
    intro q' hq4
    have hT₁_le : ((Nat.ceil (4096 * Real.exp R₁) : ℕ) : ℝ) ≤ 4097 * Real.exp R₁ := by
      have h1 : ((Nat.ceil (4096 * Real.exp R₁) : ℕ) : ℝ) < 4096 * Real.exp R₁ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ Real.exp R₁ := Real.one_le_exp hR₁_nn
      linarith
    have hq'_gt : Real.exp ((Δ / 40) * R₂) < (q' : ℝ) := by
      have hq4R : (q : ℝ) ≤ (q' : ℝ) ^ 4 := by exact_mod_cast hq4
      have hpow : (Real.exp ((Δ / 40) * R₂)) ^ 4 = Real.exp ((Δ / 10) * R₂) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      by_contra hle; push Not at hle
      have : (q' : ℝ) ^ 4 ≤ (Real.exp ((Δ / 40) * R₂)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hle 4
      linarith
    have hconst : (120 * (4097 : ℝ) ^ 4) ≤ Real.exp 200 := by
      have h10 : (2 : ℝ) ^ 200 ≤ Real.exp 200 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (2 : ℝ) ^ 200 ≤ (Real.exp 1) ^ 200 := pow_le_pow_left₀ (by norm_num) h2e 200
          _ = Real.exp 200 := by rw [← Real.exp_natCast_mul]; norm_num
      exact (by norm_num : (120 * (4097 : ℝ) ^ 4) ≤ (2 : ℝ) ^ 200).trans h10
    have h120_lt : 120 * (4097 * Real.exp R₁) ^ 4 ≤ Real.exp ((Δ / 40) * R₂) := by
      calc 120 * (4097 * Real.exp R₁) ^ 4
          = (120 * (4097 : ℝ) ^ 4) * Real.exp (4 * R₁) := by
            rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring
        _ ≤ Real.exp 200 * Real.exp (4 * R₁) :=
            mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le
        _ = Real.exp (200 + 4 * R₁) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((Δ / 40) * R₂) := Real.exp_le_exp.mpr (by linarith)
    have hfin : (120 * ((Nat.ceil (4096 * Real.exp R₁) : ℕ) : ℝ) ^ 4) < (q' : ℝ) := by
      calc 120 * ((Nat.ceil (4096 * Real.exp R₁) : ℕ) : ℝ) ^ 4
          ≤ 120 * (4097 * Real.exp R₁) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hT₁_le 4) (by norm_num)
        _ ≤ Real.exp ((Δ / 40) * R₂) := h120_lt
        _ < (q' : ℝ) := hq'_gt
    exact_mod_cast hfin
  have hE_card : ((spinProdEnsemble R₁ R₂).card : ℝ) =
      ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
    dsimp only [spinProdEnsemble]
    rw [Finset.card_product, Finset.card_attach, Finset.card_attach]; push_cast; rfl
  have htot : (((spinProdEnsemble R₁ R₂).filter (fun p ↦
        (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) =
      ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
        (((apollonianSpinBall R₁).attach.filter (fun γ₁ ↦
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hp).2⟩⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (eq_of_heq (Sigma.mk.inj_iff.mp heq).2) (congrArg Sigma.fst heq)
    · rintro ⟨γ₂, γ₁⟩ hmem
      exact ⟨(γ₁, γ₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2⟩, rfl⟩
  rw [htot, hE_card]
  have hinv_P : 1 / P_real ≤ (q : ℝ) ^ (-η₀) := by
    rw [Real.rpow_neg hq_pos.le, one_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    exact hq_rpow_le
  have h6p : 6 / (p : ℝ) ≤ 12 * (1 / P_real) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [mul_one_div, div_le_div_iff₀ hp_pos (Real.exp_pos _)]
    linarith
  have hp8_err : (p : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₁) ≤
      ((2 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
        ((apollonianSpinBall R₁).card : ℝ) * (1 / P_real) := by
    have hp9 : P_real ^ 9 ≤ Real.exp (Δ * R₁) := by
      dsimp only [P_real]
      rw [← Real.exp_natCast_mul]
      exact Real.exp_le_exp.mpr (by push_cast; nlinarith)
    have hp8_le : (p : ℝ) ^ 8 ≤ (2 : ℝ) ^ 8 * P_real ^ 8 := by
      calc (p : ℝ) ^ 8 ≤ (2 * P_real) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le_2Preal 8
        _ = (2 : ℝ) ^ 8 * P_real ^ 8 := by ring
    have hP8 : P_real ^ 8 * Real.exp (hKO.Θ₀ * R₁) ≤
        Real.exp (apollonianCriticalExponent * R₁) * (1 / P_real) := by
      rw [mul_one_div, le_div_iff₀ (Real.exp_pos _)]
      calc P_real ^ 8 * Real.exp (hKO.Θ₀ * R₁) * P_real
          = P_real ^ 9 * Real.exp (hKO.Θ₀ * R₁) := by ring
        _ ≤ Real.exp (Δ * R₁) * Real.exp (hKO.Θ₀ * R₁) :=
            mul_le_mul_of_nonneg_right hp9 (Real.exp_pos _).le
        _ = Real.exp (apollonianCriticalExponent * R₁) := by
            rw [← Real.exp_add]; congr 1; dsimp only [Δ]; ring
    have hcMain_pos : 0 < hKO.cMain / 2 := by linarith [hKO.hcMain]
    have hexp_le : Real.exp (apollonianCriticalExponent * R₁) ≤
        ((apollonianSpinBall R₁).card : ℝ) / (hKO.cMain / 2) :=
      (le_div_iff₀ hcMain_pos).mpr (by linarith)
    calc (p : ℝ) ^ 8 * hKO.cMix * Real.exp (hKO.Θ₀ * R₁)
        ≤ ((2 : ℝ) ^ 8 * P_real ^ 8) * hKO.cMix * Real.exp (hKO.Θ₀ * R₁) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hp8_le hKO.hcMix) (Real.exp_pos _).le
      _ = (2 : ℝ) ^ 8 * hKO.cMix * (P_real ^ 8 * Real.exp (hKO.Θ₀ * R₁)) := by ring
      _ ≤ (2 : ℝ) ^ 8 * hKO.cMix *
            (Real.exp (apollonianCriticalExponent * R₁) * (1 / P_real)) :=
          mul_le_mul_of_nonneg_left hP8 (by have := hKO.hcMix; positivity)
      _ ≤ (2 : ℝ) ^ 8 * hKO.cMix *
            (((apollonianSpinBall R₁).card : ℝ) / (hKO.cMain / 2) * (1 / P_real)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hexp_le (by positivity))
            (by have := hKO.hcMix; positivity)
      _ = ((2 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
            ((apollonianSpinBall R₁).card : ℝ) * (1 / P_real) := by ring
  calc ∑ γ₂ ∈ (apollonianSpinBall R₂).attach,
        (((apollonianSpinBall R₁).attach.filter (fun γ₁ ↦
          (spinProdMat R₁ R₂ (γ₁, γ₂) *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ)
      ≤ ∑ _γ₂ ∈ (apollonianSpinBall R₂).attach,
          ((12 + (2 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
            ((apollonianSpinBall R₁).card : ℝ) * (1 / P_real)) := by
        refine Finset.sum_le_sum fun γ₂ _ ↦ ?_
        have h1 := lem_spec3_case2_per_γ2 hKO hprim hR₁_nn hq hp hp5 hT₁_lt_q r γ₂
        have h2 : 6 / (p : ℝ) * ((apollonianSpinBall R₁).card : ℝ) ≤
            12 * (1 / P_real) * ((apollonianSpinBall R₁).card : ℝ) :=
          mul_le_mul_of_nonneg_right h6p (Nat.cast_nonneg _)
        linarith
    _ = (12 + (2 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
          (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ)) *
          (1 / P_real) := by
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
    _ ≤ (12 + (2 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2)) *
          (((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ)) *
          (q : ℝ) ^ (-η₀) := by
        have := hKO.hcMix; have := hKO.hcMain
        exact mul_le_mul_of_nonneg_left hinv_P (by positivity)

/-- **Lemma 5.1 (`lem:spec3`, `Apoll19.tex:1822`) on `spinProdEnsemble R₁ R₂`**:
given `hKO : KontorovichOhBisectorCounting` and a primitive Descartes quadruple `v₀`, there exist
explicit constants `η₀ > 0`, `c₁ ∈ (0, 1/2)`, `C_spec > 0`, and `R_min ≥ 0` such that for all
`R ≥ R_min`, setting `R₁ := c₁ * R` and `R₂ := (1 - c₁) * R`, for every modulus `q ≥ 1` with
`(q : ℝ) ≤ Real.exp (200 * R)` and every residue `r : ℤ`:
$$\#\{p \in \mathrm{spinProdEnsemble}\ R_1\ R_2 :
    (\mathrm{spinProdMat}\ R_1\ R_2\ p \cdot v_0)_0 \equiv r \pmod q\}
  \le C_{\mathrm{spec}} \cdot |\mathrm{spinProdEnsemble}\ R_1\ R_2| \cdot q^{-\eta_0}.$$ -/
theorem lem_spec3_spinProd (hKO : KontorovichOhBisectorCounting) {v₀ : Fin 4 → ℤ}
    (hdesc : descartesForm v₀ = 0)
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1) :
    ∃ (η₀ c₁ C_spec R_min : ℝ),
      0 < η₀ ∧ 0 < c₁ ∧ c₁ ≤ 1 / 20 ∧ 1 < (1 - c₁) * apollonianCriticalExponent ∧
      0 < C_spec ∧ 0 ≤ R_min ∧
      ∀ (R : ℝ), R_min ≤ R →
        let R₁ := c₁ * R
        let R₂ := (1 - c₁) * R
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.exp (200 * R) → ∀ r : ℤ,
          (((spinProdEnsemble R₁ R₂).filter (fun p ↦
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
            C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (q : ℝ) ^ (-η₀) := by
  set Δ := apollonianCriticalExponent - hKO.Θ₀
  have hΔ : 0 < Δ := sub_pos.mpr hKO.hΘ₀_lt
  have hδ_gt1 : 1 < apollonianCriticalExponent := one_lt_apollonianCriticalExponent
  set c₁ := min (min (1 / 20 : ℝ) (Δ / 400))
    ((apollonianCriticalExponent - 1) / (2 * apollonianCriticalExponent))
  have hc₁_pos : 0 < c₁ := lt_min (lt_min (by norm_num) (by positivity))
    (div_pos (by linarith) (by linarith))
  have hc₁_le_quarter : c₁ ≤ 1 / 20 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc₁_le_Δ : c₁ ≤ Δ / 400 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc₁_le_δ : c₁ ≤ (apollonianCriticalExponent - 1) / (2 * apollonianCriticalExponent) :=
    min_le_right _ _
  have hc₁_δ_gt1 : 1 < (1 - c₁) * apollonianCriticalExponent := by
    have h1 : c₁ * (2 * apollonianCriticalExponent) ≤ apollonianCriticalExponent - 1 :=
      (le_div_iff₀ (by linarith : 0 < 2 * apollonianCriticalExponent)).mp hc₁_le_δ
    linarith
  have hc₁_lt : c₁ ≤ 1 / 20 := hc₁_le_quarter
  set η₀ := min (1 / 2 : ℝ) (c₁ * (Δ / 16) / 200)
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  have hη₀_le_half : η₀ ≤ 1 / 2 := min_le_left _ _
  have hη₀_le_c2 : η₀ ≤ c₁ * (Δ / 16) / 200 := min_le_right _ _
  let R_lb : ℝ := max 0 (Real.log (2 * (hKO.cErr + 1) / hKO.cMain) / Δ)
  have hcard_ge : ∀ R : ℝ, R_lb ≤ R →
      (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R) ≤
        ((apollonianSpinBall R).card : ℝ) := by
    intro R hR
    have hR_nn : 0 ≤ R := le_trans (le_max_left _ _) hR
    have hR_log : Real.log (2 * (hKO.cErr + 1) / hKO.cMain) / Δ ≤ R :=
      le_trans (le_max_right _ _) hR
    have hlog_le : Real.log (2 * (hKO.cErr + 1) / hKO.cMain) ≤ Δ * R := by
      linarith [(div_le_iff₀ hΔ).mp hR_log]
    have h2e : 2 * (hKO.cErr + 1) / hKO.cMain ≤ Real.exp (Δ * R) := by
      have hpos : 0 < 2 * (hKO.cErr + 1) / hKO.cMain := by
        have := hKO.hcErr; have := hKO.hcMain; positivity
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr hlog_le
    have hmul : hKO.cErr * Real.exp (hKO.Θ₀ * R) ≤
        (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R) := by
      have h1 : hKO.cErr ≤ (hKO.cMain / 2) * Real.exp (Δ * R) := by
        have h2 := (div_le_iff₀ hKO.hcMain).mp h2e
        linarith
      calc hKO.cErr * Real.exp (hKO.Θ₀ * R)
          ≤ ((hKO.cMain / 2) * Real.exp (Δ * R)) * Real.exp (hKO.Θ₀ * R) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (hKO.cMain / 2) * (Real.exp (Δ * R) * Real.exp (hKO.Θ₀ * R)) := by ring
        _ = (hKO.cMain / 2) * Real.exp (apollonianCriticalExponent * R) := by
            rw [← Real.exp_add]; congr 2; dsimp only [Δ]; ring
    linarith [hKO.apollonianSpinBall_card_ge hR_nn]
  let R_min : ℝ := max 1 (max (R_lb / c₁) (max (1000 / (c₁ * Δ)) (200000 / Δ)))
  have hR_min_nn : 0 ≤ R_min := le_trans (by norm_num) (le_max_left _ _)
  let C_spec : ℝ := max (2 ^ 30 + (4 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2))
    (12 + (2 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2))
  have hC_pos : 0 < C_spec := by
    have h1 : (0 : ℝ) < 2 ^ 30 + (4 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2) := by
      have := hKO.hcMix; have := hKO.hcMain; positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  refine ⟨η₀, c₁, C_spec, R_min, hη₀_pos, hc₁_pos, hc₁_lt, hc₁_δ_gt1, hC_pos, hR_min_nn, ?_⟩
  intro R hR R₁ R₂ q hq hq_le r
  have hR1_lb : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hR_lb1 : R_lb / c₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
  have hR₁_ge : R_lb ≤ R₁ := by
    dsimp only [R₁]; linarith [(div_le_iff₀ hc₁_pos).mp hR_lb1]
  have hR₂_ge : R_lb ≤ R₂ := hR₁_ge.trans (by dsimp only [R₁, R₂]; nlinarith)
  have hR₁_nn : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  have hR₂_nn : 0 ≤ R₂ := by dsimp only [R₂]; nlinarith
  have hB1_ge := hcard_ge R₁ hR₁_ge
  have hB2_ge := hcard_ge R₂ hR₂_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  by_cases hcase1 : (q : ℝ) ≤ Real.exp ((Δ / 10) * R₂)
  · have h1 := lem_spec3_case1 (R₁ := R₁) hKO hdesc hprim hR₂_nn hB2_ge hq hcase1 r
    have hq_rpow : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) ^ (-η₀) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)
    have hC1 : 2 ^ 30 + (4 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2) ≤ C_spec := le_max_left _ _
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC1 (Nat.cast_nonneg _)) hq_rpow
      (by positivity) (by positivity))
  · push Not at hcase1
    have hP_arg : (2 : ℝ) ≤ (Δ / 16) * R₁ := by
      have h1 : 1000 / (c₁ * Δ) ≤ R :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
      have h2 : 1000 ≤ R * (c₁ * Δ) := (div_le_iff₀ (mul_pos hc₁_pos hΔ)).mp h1
      dsimp only [R₁]; nlinarith
    have hΔR : 200 ≤ (Δ / 40) * R₂ - 4 * R₁ := by
      have hR_big : 200000 / Δ ≤ R :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR))
      have h200k : 200000 ≤ Δ * R := by linarith [(div_le_iff₀ hΔ).mp hR_big]
      have hR2_lb : (3 / 4 : ℝ) * R ≤ R₂ := by dsimp only [R₂]; nlinarith
      have h1 : (3 / 160 : ℝ) * (Δ * R) ≤ (Δ / 40) * R₂ := by
        have := mul_le_mul_of_nonneg_left hR2_lb (by positivity : 0 ≤ Δ / 40)
        linarith
      have h2 : 4 * R₁ ≤ (1 / 100 : ℝ) * (Δ * R) := by dsimp only [R₁]; nlinarith
      linarith
    have hq_rpow_le : (q : ℝ) ^ η₀ ≤ Real.exp ((Δ / 16) * R₁) := by
      calc (q : ℝ) ^ η₀
          ≤ (Real.exp (200 * R)) ^ η₀ := Real.rpow_le_rpow hq_pos.le hq_le hη₀_pos.le
        _ = Real.exp (200 * R * η₀) := (Real.exp_mul _ _).symm
        _ ≤ Real.exp ((Δ / 16) * R₁) := by
            apply Real.exp_le_exp.mpr
            dsimp only [R₁]
            have : 200 * η₀ ≤ c₁ * (Δ / 16) := by linarith
            nlinarith
    have h2 := lem_spec3_case2 hKO hprim hR₁_nn hB1_ge hP_arg hΔR hq hcase1 hq_rpow_le r
    have hC2 : 12 + (2 : ℝ) ^ 8 * hKO.cMix / (hKO.cMain / 2) ≤ C_spec := le_max_right _ _
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg _)) (by positivity))

end Papers.arxiv_1205_4416
