/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.Section8QSumBounds
public import Papers.arxiv_1205_4416.Section8CongruenceCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 8 Intermediate Minor-Arc Bound (`Q₀ ≤ q < X`, v2 Theorem 8.14 / `thm:IQX`)

Proves **v2 Theorem 8.14** (`thm:IQX`, `Apoll19.tex:4431`) on `spinProdEnsemble R₁ R₂` conditional
on `KontorovichOhBisectorCounting` (`hKO`), combining:
- `section8_arc_integral_le` (`Section89BilinearCore.lean`),
- `section8_trivial_q_sum_le` & `section8_case3_q_sum_le` (`Section8QSumBounds.lean`),
- `lem_spec3_spinProd` (`Section8CongruenceCount.lean`).
-/

public section

namespace Papers.arxiv_1205_4416

open Complex Finset Matrix MeasureTheory Real ArithmeticFunction

/-- Local helper: `apollonianMonoid` preserves `descartesForm v = 0`. -/
private lemma apollonianMonoid_preserves_descartesForm_s8 {g : Matrix (Fin 4) (Fin 4) ℤ}
    (hg : g ∈ apollonianMonoid) {v : Fin 4 → ℤ} (hdesc : descartesForm v = 0) :
    descartesForm (g *ᵥ v) = 0 := by
  induction hg using Submonoid.closure_induction generalizing v with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl | rfl <;>
      (unfold descartesForm at hdesc ⊢; simp [S1, S2, S3, S4, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]; linarith)
  | one => simpa using hdesc
  | mul x y _ _ ihx ihy => rw [← Matrix.mulVec_mulVec]; exact ihx (ihy hdesc)

/-- Step 1 of Section 8/9: remove `‖1 - fareySpike‖^2 ≤ 1` and apply Cauchy–Schwarz in
`d ∈ Icc 1 U` on any `q ∈ Finset.Ico Q₁ Q₂` (valid for all `1 ≤ Q₁` and `2 ≤ Q₀`,
`2 * K₀ * Q₀^2 ≤ N`). -/
theorem minorArc_cauchy_in_d_le
    (v₀ : Fin 4 → ℤ) {cCurv R₁ R₂ X N K₀ : ℝ} (hX : 0 < X) (hN : 0 < N) (hK₀ : 0 < K₀)
    {Q₀ Q₁ Q₂ U : ℕ} (hQ₀ : 2 ≤ Q₀) (hQ₁ : 1 ≤ Q₁) (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N) :
    ∑ q ∈ Finset.Ico Q₁ Q₂,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
          ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
            ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
    (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
      ∑ q ∈ Finset.Ico Q₁ Q₂,
        ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
          ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
            ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := by
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hq1 : 1 ≤ q := le_trans hQ₁ (Finset.mem_Ico.mp hq).1
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  set L : ℝ := 1 / ((q : ℝ) * (N / X))
  have hL_nn : 0 ≤ L := by positivity
  have hcont_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun β ↦ ∑ i ∈ s, f i β) := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun β ↦ ∑ i ∈ insert a s, f i β) = fun β ↦ f a β + ∑ i ∈ s, f i β := by
        ext β; exact Finset.sum_insert ha
      rw [heq]; exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hint_sum : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ),
      (∀ i ∈ s, Continuous (f i)) →
      ∫ β in (-L)..L, ∑ i ∈ s, f i β = ∑ i ∈ s, ∫ β in (-L)..L, f i β := by
    intro s f hf; classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun β ↦ ∑ i ∈ insert a s, f i β) = fun β ↦ f a β + ∑ i ∈ s, f i β := by
        ext β; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, intervalIntegral.integral_add
        ((hf a (Finset.mem_insert_self a s)).intervalIntegrable _ _)
        ((hcont_sum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable _ _),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hcont_main : Continuous (fun β : ℝ ↦
      ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
        ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) := by
    have hc1 : Continuous (fun θ : ℝ ↦ 1 - fareySpike Q₀ N K₀ θ) := by
      refine continuous_const.sub (Complex.continuous_ofReal.comp ?_)
      refine hcont_sum _ _ fun q' _ ↦ hcont_sum _ _ fun r' _ ↦ ?_
      have hhat : Continuous hatFunc := by
        unfold hatFunc; fun_prop
      split_ifs
      · exact (hhat.comp (by fun_prop)).add (hhat.comp (by fun_prop))
      · exact hhat.comp (by fun_prop)
    have hc2 := gaussProdExpSumMain_continuous v₀ cCurv R₁ R₂ hX U
    exact (((hc1.comp (continuous_const.add continuous_id)).norm).pow 2).mul
      (((hc2.comp (continuous_const.add continuous_id)).norm).pow 2)
  have hcont_d : ∀ d ∈ Finset.Icc 1 U,
      Continuous (fun β : ℝ ↦
        ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2) := fun d hd ↦
    (((gaussProdExpSumSlice_continuous v₀ cCurv R₁ R₂ hX (Finset.mem_Icc.mp hd).1).comp
      (continuous_const.add continuous_id)).norm).pow 2
  rw [← Finset.mul_sum, ← hint_sum (Finset.Icc 1 U) _ hcont_d,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith)
    (hcont_main.intervalIntegrable _ _)
    ((continuous_const.mul (hcont_sum (Finset.Icc 1 U) _ hcont_d)).intervalIntegrable _ _)
    fun β _ ↦ ?_
  have hfs : ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤ 1 := by
    have h1 := norm_one_sub_fareySpike_le_one (θ := (r : ℝ) / (q : ℝ) + β) hQ₀ hN hK₀ hdisj
    nlinarith [norm_nonneg (1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β))]
  calc ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
          ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2
      ≤ 1 * ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hfs (sq_nonneg _)
    _ = ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 := one_mul _
    _ ≤ (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
          ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 :=
        norm_gaussProdExpSumMain_sq_le_cauchy _ _ _ _ _ _ _

/-- Per-pair Section 8 bound on `‖pairExpSum q (q / qt) ...‖` splitting into diagonal/large-gcd
vs. CRT-split small-gcd off-diagonal. -/
private noncomputable def section8PairBound (v₀ : Fin 4 → ℤ) (R₁ R₂ : ℝ) (H d q : ℕ)
    (p p' : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) : ℝ :=
  let a := ((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs
  let a' := ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs
  let qt := Nat.gcd (d ^ 2) q
  let q₀ := q / qt
  if a = a' ∨ H < Nat.gcd a a' then
    4 * (qt : ℝ) * Real.sqrt ((Nat.gcd (a ^ 2) q₀ : ℝ) * (Nat.gcd (a' ^ 2) q₀ : ℝ)) / (q₀ : ℝ)
  else if hq₀ : 1 ≤ q₀ then
    let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
    let q_sf := sp.choose
    let q_sq := sp.choose_spec.choose
    let q_d := sp.choose_spec.choose_spec.choose
    16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
      Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
      ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
      (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
      (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
        (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
  else 0

private lemma section8PairBound_nonneg (v₀ : Fin 4 → ℤ) (R₁ R₂ : ℝ) (H d q : ℕ)
    (p p' : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) :
    0 ≤ section8PairBound v₀ R₁ R₂ H d q p p' := by
  unfold section8PairBound; dsimp only; split_ifs <;> positivity

private lemma norm_pairExpSum_le_section8PairBound
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim_p : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    {cCurv R₁ R₂ : ℝ} (hcCurv : 0 < cCurv) {H d q : ℕ} (hq : 1 ≤ q)
    {p p' : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}}
    (hw : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p) (hw' : 0 < gaussProdWeight v₀ cCurv R₁ R₂ p')
    (n m n' m' : ℤ) :
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    let v' := spinProdMat R₁ R₂ p' *ᵥ v₀
    let qt := Nat.gcd (d ^ 2) q
    ‖pairExpSum q (q / qt) (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
      (parabolicA v') (parabolicB v') (parabolicC v') (v' 0)
      n m n' m' ((d ^ 2 / qt : ℕ) : ℤ)‖ ≤ section8PairBound v₀ R₁ R₂ H d q p p' := by
  intro v v' qt
  have hT_pos : 0 < Real.exp (R₁ + R₂) := Real.exp_pos _
  have hqt_pos : 1 ≤ qt := Nat.pos_of_ne_zero (by
    intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
  set q₀ := q / qt
  set u₀ := d ^ 2 / qt
  have hq₀_pos : 1 ≤ q₀ :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) hqt_pos
  have hq_eq : q = q₀ * qt := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hcop_u0 : Nat.Coprime u₀ q₀ := Nat.coprime_div_gcd_div_gcd hqt_pos
  have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p
  have hmon' := spinProdMat_mem_apollonianMonoid R₁ R₂ p'
  have hv_desc : descartesForm v = 0 := apollonianMonoid_preserves_descartesForm_s8 hmon hdesc
  have hv'_desc : descartesForm v' = 0 := apollonianMonoid_preserves_descartesForm_s8 hmon' hdesc
  have hdisc_v := parabolicQuad_disc hv_desc
  have hdisc_v' := parabolicQuad_disc hv'_desc
  have hv_prim := apollonianMonoid_preserves_prim hmon hprim_p
  have hv'_prim := apollonianMonoid_preserves_prim hmon' hprim_p
  have ha_pos : 0 < v 0 := by
    have := sectorRamp_pos_imp hcCurv hT_pos hw
    have : (0 : ℝ) < (v 0 : ℝ) := by
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hcCurv) hT_pos]
    exact_mod_cast this
  have ha'_pos : 0 < v' 0 := by
    have := sectorRamp_pos_imp hcCurv hT_pos hw'
    have : (0 : ℝ) < (v' 0 : ℝ) := by
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hcCurv) hT_pos]
    exact_mod_cast this
  have ha_cast : ((v 0).natAbs : ℤ) = v 0 := Int.natAbs_of_nonneg ha_pos.le
  have ha'_cast : ((v' 0).natAbs : ℤ) = v' 0 := Int.natAbs_of_nonneg ha'_pos.le
  have hsq_a : (v 0 ^ 2).natAbs = (v 0).natAbs ^ 2 := by rw [Int.natAbs_pow]
  have hsq_a' : (v' 0 ^ 2).natAbs = (v' 0).natAbs ^ 2 := by rw [Int.natAbs_pow]
  unfold section8PairBound
  dsimp only
  by_cases hcase : (v 0).natAbs = (v' 0).natAbs ∨ H < Nat.gcd (v 0).natAbs (v' 0).natAbs
  · simp only [v, v', hcase, ↓reduceIte]
    have htriv := pairExpSum_q_q0_trivial_le hdisc_v hdisc_v' hq₀_pos hqt_pos n m n' m' (u₀ : ℤ)
      (by simpa using hcop_u0) (parabolic_gcd_eq_one_of_prim hv_desc hv_prim q₀)
      (parabolic_gcd_eq_one_of_prim hv'_desc hv'_prim q₀)
    rw [← hq_eq, hsq_a, hsq_a'] at htriv
    exact htriv
  · simp only [v, v', hcase, ↓reduceIte]
    split_ifs with hq₀'
    swap
    · exact absurd hq₀_pos hq₀'
    set sp := exists_q0_qtilde_split (qtilde := qt) hq₀_pos
    set q_sf := sp.choose
    set q_sq := sp.choose_spec.choose
    set q_d := sp.choose_spec.choose_spec.choose
    obtain ⟨hsf_pos, hsq_pos, hd_pos, hq₀_eq, hsf_odd, hsf_sqf, hcop_sf_rest, _, _, _⟩ :=
      sp.choose_spec.choose_spec.choose_spec
    have : NeZero q_sf := ⟨by omega⟩
    have : NeZero (q_sq * q_d) := ⟨by positivity⟩
    have : NeZero qt := ⟨by omega⟩
    have hq_rew : q = q_sf * (q_sq * q_d * qt) := by
      calc q = q₀ * qt := hq_eq
        _ = (q_sf * (q_sq * q_d)) * qt := by rw [hq₀_eq]
        _ = q_sf * (q_sq * q_d * qt) := by ring
    have hcrt := pairExpSum_q_q0_mul_coprime (parabolicA v) (parabolicB v) (parabolicC v) (v 0)
      (parabolicA v') (parabolicB v') (parabolicC v') (v' 0) n m n' m' (u₀ : ℤ)
      (q₁ := q_sf) (q₂ := q_sq * q_d) (qtilde := qt) hcop_sf_rest
    rw [← hq_rew, ← hq₀_eq] at hcrt
    rw [hcrt, norm_mul]
    have hcop_u1 : Nat.Coprime ((((q_sq * q_d : ℕ) : ℤ) ^ 2 * (qt : ℤ) * (u₀ : ℤ)).natAbs)
        (q_sf * 1) := by
      rw [mul_one, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        Int.natAbs_natCast, Int.natAbs_natCast]
      have h1 : Nat.Coprime (q_sq * q_d) q_sf := (Nat.coprime_mul_iff_right.mp hcop_sf_rest).1.symm
      have h2 : Nat.Coprime qt q_sf := (Nat.coprime_mul_iff_right.mp hcop_sf_rest).2.symm
      have h3 : Nat.Coprime u₀ q_sf :=
        hcop_u0.coprime_dvd_right (by rw [hq₀_eq]; exact dvd_mul_right _ _)
      exact ((h1.pow_left 2).mul_left h2).mul_left h3
    have hf1 := pairExpSum_general_offdiag_le hdisc_v hdisc_v' hsf_pos hsf_odd hsf_sqf
      (q_rest := 1) le_rfl (Nat.coprime_one_right q_sf) n m n' m'
      (((q_sq * q_d : ℕ) : ℤ) ^ 2 * (qt : ℤ) * (u₀ : ℤ)) hcop_u1
      (parabolic_gcd_eq_one_of_prim hv_desc hv_prim (q_sf * 1))
      (parabolic_gcd_eq_one_of_prim hv'_desc hv'_prim (q_sf * 1))
    simp only [mul_one, Nat.cast_one, div_one, hsq_a, hsq_a'] at hf1
    have hcop_u2 : Nat.Coprime (((q_sf : ℤ) ^ 2 * (u₀ : ℤ)).natAbs) (q_sq * q_d) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]
      have h1 : Nat.Coprime q_sf (q_sq * q_d) := (Nat.coprime_mul_iff_right.mp hcop_sf_rest).1
      have h2 : Nat.Coprime u₀ (q_sq * q_d) :=
        hcop_u0.coprime_dvd_right (by rw [hq₀_eq]; exact dvd_mul_left _ _)
      exact (h1.pow_left 2).mul_left h2
    have hf2 := pairExpSum_q_q0_trivial_le hdisc_v hdisc_v' (Nat.mul_pos hsq_pos hd_pos)
      hqt_pos n m n' m' ((q_sf : ℤ) ^ 2 * (u₀ : ℤ)) hcop_u2
      (parabolic_gcd_eq_one_of_prim hv_desc hv_prim (q_sq * q_d))
      (parabolic_gcd_eq_one_of_prim hv'_desc hv'_prim (q_sq * q_d))
    rw [hsq_a, hsq_a'] at hf2
    have hdiff_cast : (v' 0 - v 0).natAbs =
        (((v' 0).natAbs : ℤ) - ((v 0).natAbs : ℤ)).natAbs := by rw [ha_cast, ha'_cast]
    rw [hdiff_cast] at hf1
    calc ‖pairExpSum q_sf q_sf _ _ _ _ _ _ _ _ _ _ _ _ _‖ *
          ‖pairExpSum (q_sq * q_d * qt) (q_sq * q_d) _ _ _ _ _ _ _ _ _ _ _ _ _‖
        ≤ (4 * (2 : ℝ) ^ q_sf.primeFactors.card *
            Real.sqrt ((Nat.gcd ((v 0).natAbs ^ 2) q_sf : ℝ) *
              (Nat.gcd ((v' 0).natAbs ^ 2) q_sf : ℝ)) *
            ((Nat.gcd (((v' 0).natAbs : ℤ) - ((v 0).natAbs : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
            (q_sf : ℝ) ^ (-(5 / 4 : ℝ))) *
          (4 * (qt : ℝ) *
            Real.sqrt ((Nat.gcd ((v 0).natAbs ^ 2) (q_sq * q_d) : ℝ) *
              (Nat.gcd ((v' 0).natAbs ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ)) :=
          mul_le_mul hf1 hf2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Per-`p` sum over `p' ∈ Eact` and `q ∈ [Q₀, X_nat)` of `section8PairBound`, combining
Cases 1 & 2 (`lem:spec3`) and Case 3 (`section8_case3_q_sum_le`). -/
private lemma section8_per_p_bound
    (v₀ : Fin 4 → ℤ) {ε η₀ C_spec R₁ R₂ C_v M_curv C_τ C16 : ℝ}
    (hε : 0 < ε) (hη₀_pos : 0 < η₀) (hη₀_le1 : η₀ ≤ 1) (hC_spec_pos : 0 < C_spec)
    (hCτ_nn : 0 ≤ C_τ) (hC16_nn : 0 ≤ C16) (hM_curv_ge1 : 1 ≤ M_curv)
    {Q₀ X_nat U H d : ℕ} (hQ₀_pos : 1 ≤ Q₀) (hX_nat_pos : 1 ≤ X_nat)
    (hU : 1 ≤ U) (hd1 : 1 ≤ d) (hdU : (d : ℝ) ≤ (U : ℝ))
    (hH_pos : 1 ≤ H) (hH_le_rpow : (H : ℝ) ≤ (Q₀ : ℝ) ^ (1 / 100 : ℝ))
    (hH_ge_half : (1 / 2 : ℝ) * (Q₀ : ℝ) ^ (1 / 100 : ℝ) ≤ (H : ℝ))
    (hM_eq : M_curv = 2 * C_v * Real.exp (R₁ + R₂))
    (hC16_eq : C16 = Nat.divisorRpowBoundConst (1 / 16))
    {Eact : Finset ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂})}
    (hEact_sub : Eact ⊆ spinProdEnsemble R₁ R₂)
    (hdiv_ub : ∀ n : ℕ, (n : ℝ) ≤ M_curv ^ 2 →
      (n.divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε))
    (hact_a : ∀ p ∈ Eact,
      1 ≤ ((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs ∧
      ((((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs : ℕ) : ℝ) ≤ C_v * Real.exp (R₁ + R₂) ∧
      (((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs : ℤ) = (spinProdMat R₁ R₂ p *ᵥ v₀) 0)
    (hspec_Q0 : ∀ r : ℤ,
      (((spinProdEnsemble R₁ R₂).filter (fun p' ↦
        (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ r [ZMOD Q₀])).card : ℝ) ≤
      C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (Q₀ : ℝ) ^ (-η₀))
    (hspec_h : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ C_v * Real.exp (R₁ + R₂) →
      (((spinProdEnsemble R₁ R₂).filter (fun p' ↦
        (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ 0 [ZMOD h])).card : ℝ) ≤
      C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (h : ℝ) ^ (-η₀))
    {p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}} (hp : p ∈ Eact) :
    ∑ p' ∈ Eact, ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' ≤
    (12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5) *
      (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) * M_curv ^ (10 * ε) *
      (Q₀ : ℝ) ^ (-min (η₀ / 100) (1 / 25 : ℝ)) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
  set η_min := min (η₀ / 100) (1 / 25 : ℝ)
  have hEact_card : (Eact.card : ℝ) ≤ ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hEact_sub
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log (X_nat : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hX_nat_pos : (1 : ℝ) ≤ (X_nat : ℝ))]
  obtain ⟨ha1, ha_ub, _⟩ := hact_a p hp
  set a := ((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs
  have ha_le_M : (a : ℝ) ≤ M_curv := by rw [hM_eq]; linarith
  have ha2_le_M2 : ((a ^ 2 : ℕ) : ℝ) ≤ M_curv ^ 2 := by
    rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le_M 2
  have hτ_a2 : ((a ^ 2).divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) :=
    hdiv_ub (a ^ 2) ha2_le_M2
  have hτ_a : (a.divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) :=
    hdiv_ub a (ha_le_M.trans (le_self_pow₀ hM_curv_ge1 (by norm_num)))
  let P_bad : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂} → Prop :=
    fun p' ↦ a = ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs ∨
      H < Nat.gcd a ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Eact P_bad]
  have hbad_q : ∀ p' ∈ Eact.filter P_bad,
      ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' ≤
      4 * (U : ℝ) ^ 7 * (2 * C_τ * M_curv ^ (2 * ε)) ^ 2 * (1 + Real.log (X_nat : ℝ)) := by
    intro p' hp'
    have hp'E : p' ∈ Eact := (Finset.mem_filter.mp hp').1
    have hp'B : P_bad p' := (Finset.mem_filter.mp hp').2
    obtain ⟨ha'1, ha'_ub, _⟩ := hact_a p' hp'E
    set a' := ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs
    have ha'_le_M : (a' : ℝ) ≤ M_curv := by rw [hM_eq]; linarith
    have hτ_a'2 : ((a' ^ 2).divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) :=
      hdiv_ub (a' ^ 2) (by
        rw [Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha'_le_M 2)
    have hBeq : ∀ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' =
        4 * (Nat.gcd (d ^ 2) q : ℝ) *
          Real.sqrt ((Nat.gcd (a ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ) *
            (Nat.gcd (a' ^ 2) (q / Nat.gcd (d ^ 2) q) : ℝ)) /
          ((q / Nat.gcd (d ^ 2) q : ℕ) : ℝ) := fun q _ ↦ by
      unfold section8PairBound; dsimp only
      dsimp only [P_bad, a] at hp'B
      simp only [hp'B, ↓reduceIte]; rfl
    rw [Finset.sum_congr rfl hBeq]
    refine (section8_trivial_q_sum_le hd1 hX_nat_pos ha1 ha'1).trans ?_
    have hd47 : (d : ℝ) ^ 4 ≤ (U : ℝ) ^ 7 := by
      have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU
      calc (d : ℝ) ^ 4 ≤ (U : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdU 4
        _ ≤ (U : ℝ) ^ 7 := pow_le_pow_right₀ hU1 (by omega)
    have hτ_nn : 0 ≤ 2 * C_τ * M_curv ^ (2 * ε) := by positivity
    calc 4 * (d : ℝ) ^ 4 * ((a ^ 2).divisors.card : ℝ) * ((a' ^ 2).divisors.card : ℝ) *
          (1 + Real.log (X_nat : ℝ))
        ≤ 4 * (U : ℝ) ^ 7 * (2 * C_τ * M_curv ^ (2 * ε)) * (2 * C_τ * M_curv ^ (2 * ε)) *
          (1 + Real.log (X_nat : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          refine mul_le_mul ?_ hτ_a'2 (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hd47 (by norm_num)) hτ_a2
            (Nat.cast_nonneg _) (by positivity)
      _ = 4 * (U : ℝ) ^ 7 * (2 * C_τ * M_curv ^ (2 * ε)) ^ 2 *
          (1 + Real.log (X_nat : ℝ)) := by ring
  have hbad_card : ((Eact.filter P_bad).card : ℝ) ≤
      3 * C_spec * (2 * C_τ * M_curv ^ (2 * ε)) * (Q₀ : ℝ) ^ (-η_min) *
        ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    have hsub : Eact.filter P_bad ⊆
        (spinProdEnsemble R₁ R₂).filter (fun p' ↦
          (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ (a : ℤ) [ZMOD Q₀]) ∪
        (a.divisors.filter (fun h ↦ H < h)).biUnion (fun h ↦
          (spinProdEnsemble R₁ R₂).filter (fun p' ↦
            (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ 0 [ZMOD h])) := by
      intro p' hp'
      have hp'E := (Finset.mem_filter.mp hp').1
      have hp'mem := hEact_sub hp'E
      obtain ⟨_, _, ha'_cast⟩ := hact_a p' hp'E
      rcases (Finset.mem_filter.mp hp').2 with heq | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp'mem, by
          rw [← ha'_cast, ← heq]⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨Nat.gcd a ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs,
            Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩, hgt⟩,
            Finset.mem_filter.mpr ⟨hp'mem, ?_⟩⟩)
        rw [Int.modEq_zero_iff_dvd, ← ha'_cast]
        exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hcard1 := hspec_Q0 (a : ℤ)
    have hcard2 : ∑ h ∈ a.divisors.filter (fun h ↦ H < h),
          (((spinProdEnsemble R₁ R₂).filter (fun p' ↦
            (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ 0 [ZMOD h])).card : ℝ) ≤
        (a.divisors.card : ℝ) * C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) *
          (H : ℝ) ^ (-η₀) := by
      calc ∑ h ∈ a.divisors.filter (fun h ↦ H < h), _
          ≤ ∑ _h ∈ a.divisors.filter (fun h ↦ H < h),
              (C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (H : ℝ) ^ (-η₀)) := by
            refine Finset.sum_le_sum fun h hh ↦ ?_
            have hh_dvd : h ∣ a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hh).1
            have hh_gt : H < h := (Finset.mem_filter.mp hh).2
            have hh_le_a : (h : ℝ) ≤ C_v * Real.exp (R₁ + R₂) :=
              le_trans (by exact_mod_cast Nat.le_of_dvd ha1 hh_dvd) ha_ub
            have hsp := hspec_h h (by omega) hh_le_a
            have hrpow : (h : ℝ) ^ (-η₀) ≤ (H : ℝ) ^ (-η₀) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity)
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh_gt.le) hη₀_pos.le)
            exact hsp.trans (mul_le_mul_of_nonneg_left hrpow (by positivity))
        _ = (((a.divisors.filter (fun h ↦ H < h)).card : ℝ)) *
              (C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (H : ℝ) ^ (-η₀)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a.divisors.card : ℝ) *
              (C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (H : ℝ) ^ (-η₀)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
              (by positivity)
        _ = _ := by ring
    have hQ0_rpow : (Q₀ : ℝ) ^ (-η₀) ≤ (Q₀ : ℝ) ^ (-η_min) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ₀_pos)
        (by dsimp only [η_min]; linarith [min_le_left (η₀ / 100) (1 / 25 : ℝ)])
    have hH_rpow : (H : ℝ) ^ (-η₀) ≤ 2 * (Q₀ : ℝ) ^ (-η_min) := by
      have h1 : (H : ℝ) ^ (-η₀) ≤ ((1 / 2 : ℝ) * (Q₀ : ℝ) ^ (1 / 100 : ℝ)) ^ (-η₀) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow (by positivity) hH_ge_half hη₀_pos.le)
      have h2 : ((1 / 2 : ℝ) * (Q₀ : ℝ) ^ (1 / 100 : ℝ)) ^ (-η₀) =
          (2 : ℝ) ^ η₀ * (Q₀ : ℝ) ^ (-(η₀ / 100)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity)]
        have hinv : (1 / 2 : ℝ) ^ (-η₀) = (2 : ℝ) ^ η₀ := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        rw [hinv]; congr 2; ring
      have h2le : (2 : ℝ) ^ η₀ ≤ 2 := by
        calc (2 : ℝ) ^ η₀ ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hη₀_le1
          _ = 2 := Real.rpow_one 2
      have h3 : (Q₀ : ℝ) ^ (-(η₀ / 100)) ≤ (Q₀ : ℝ) ^ (-η_min) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ₀_pos)
          (by dsimp only [η_min]; linarith [min_le_left (η₀ / 100) (1 / 25 : ℝ)])
      calc (H : ℝ) ^ (-η₀) ≤ (2 : ℝ) ^ η₀ * (Q₀ : ℝ) ^ (-(η₀ / 100)) := by linarith [h1, h2]
        _ ≤ 2 * (Q₀ : ℝ) ^ (-η_min) := mul_le_mul h2le h3 (by positivity) (by norm_num)
    have hτ_ge1 : (1 : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) := by
      have h1 : (1 : ℝ) ≤ (a.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact h1.trans hτ_a
    have hcard_union : ((Eact.filter P_bad).card : ℝ) ≤
        (((spinProdEnsemble R₁ R₂).filter (fun p' ↦
          (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ (a : ℤ) [ZMOD Q₀])).card : ℝ) +
        ∑ h ∈ a.divisors.filter (fun h ↦ H < h),
          (((spinProdEnsemble R₁ R₂).filter (fun p' ↦
            (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ 0 [ZMOD h])).card : ℝ) := by
      have hnat : (Eact.filter P_bad).card ≤
          ((spinProdEnsemble R₁ R₂).filter (fun p' ↦
            (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ (a : ℤ) [ZMOD Q₀])).card +
          ∑ h ∈ a.divisors.filter (fun h ↦ H < h),
            ((spinProdEnsemble R₁ R₂).filter (fun p' ↦
              (spinProdMat R₁ R₂ p' *ᵥ v₀) 0 ≡ 0 [ZMOD h])).card :=
        (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      exact_mod_cast hnat
    have hA : C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (Q₀ : ℝ) ^ (-η₀) ≤
        (2 * C_τ * M_curv ^ (2 * ε)) * C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) *
          (Q₀ : ℝ) ^ (-η_min) := by
      have h1' : C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (Q₀ : ℝ) ^ (-η₀) ≤
          C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (Q₀ : ℝ) ^ (-η_min) :=
        mul_le_mul_of_nonneg_left hQ0_rpow (by positivity)
      have h2' := mul_le_mul_of_nonneg_right hτ_ge1
        (show 0 ≤ C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (Q₀ : ℝ) ^ (-η_min) by
          positivity)
      linarith
    have hB' : (a.divisors.card : ℝ) * C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) *
          (H : ℝ) ^ (-η₀) ≤
        (2 * C_τ * M_curv ^ (2 * ε)) * C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) *
          (2 * (Q₀ : ℝ) ^ (-η_min)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_a
        hC_spec_pos.le) (Nat.cast_nonneg _)) hH_rpow (by positivity) (by positivity)
    linarith [hcard_union, hcard1, hcard2]
  have hgood_q : ∀ p' ∈ Eact.filter (fun p' ↦ ¬ P_bad p'),
      ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' ≤
      4608 * C16 * (U : ℝ) ^ 7 * (2 * C_τ) ^ 5 * M_curv ^ (10 * ε) *
        (Q₀ : ℝ) ^ (-η_min) := by
    intro p' hp'
    have hp'E := (Finset.mem_filter.mp hp').1
    have hnotB : ¬ P_bad p' := (Finset.mem_filter.mp hp').2
    have hne : a ≠ ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs := fun h ↦ hnotB (Or.inl h)
    have hh_le : Nat.gcd a ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs ≤ H := by
      have : ¬ H < Nat.gcd a ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs := fun h ↦ hnotB (Or.inr h)
      omega
    obtain ⟨ha'1, ha'_ub, _⟩ := hact_a p' hp'E
    set a' := ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0).natAbs
    have hBeq : ∀ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' =
        (if hq₀ : 1 ≤ q / Nat.gcd (d ^ 2) q then
          let qt := Nat.gcd (d ^ 2) q
          let sp := exists_q0_qtilde_split (qtilde := qt) hq₀
          let q_sf := sp.choose
          let q_sq := sp.choose_spec.choose
          let q_d := sp.choose_spec.choose_spec.choose
          16 * (2 : ℝ) ^ q_sf.primeFactors.card * (qt : ℝ) *
            Real.sqrt ((Nat.gcd (a ^ 2) q_sf : ℝ) * (Nat.gcd (a' ^ 2) q_sf : ℝ)) *
            ((Nat.gcd ((a' : ℤ) - (a : ℤ)).natAbs q_sf : ℝ) ^ (1 / 4 : ℝ)) *
            (q_sf : ℝ) ^ (-(5 / 4 : ℝ)) *
            (Real.sqrt ((Nat.gcd (a ^ 2) (q_sq * q_d) : ℝ) *
              (Nat.gcd (a' ^ 2) (q_sq * q_d) : ℝ)) / ((q_sq * q_d : ℕ) : ℝ))
         else 0) := fun q _ ↦ by
      unfold section8PairBound; dsimp only
      dsimp only [P_bad, a] at hnotB
      simp only [hnotB, ↓reduceIte]
      rfl
    rw [Finset.sum_congr rfl hBeq]
    have hcase3 := section8_case3_q_sum_le (X_nat := X_nat) hd1 hQ₀_pos ha1 ha'1 hne hh_le
    rw [← hC16_eq] at hcase3
    refine hcase3.trans ?_
    set h := Nat.gcd a a'
    set a₁ := a / h
    set a₁' := a' / h
    set Δ₁ := if a₁ ≤ a₁' then a₁' - a₁ else a₁ - a₁'
    have ha₁_le : (a₁ : ℝ) ≤ M_curv :=
      le_trans (by exact_mod_cast Nat.div_le_self a h) ha_le_M
    have ha₁'_le : (a₁' : ℝ) ≤ M_curv :=
      le_trans (show (a₁' : ℝ) ≤ (a' : ℝ) by exact_mod_cast Nat.div_le_self a' h)
        (by rw [hM_eq]; linarith)
    have hΔ₁_le : (Δ₁ : ℝ) ≤ M_curv := by
      dsimp only [Δ₁]; split_ifs
      · exact le_trans (by exact_mod_cast Nat.sub_le a₁' a₁) ha₁'_le
      · exact le_trans (by exact_mod_cast Nat.sub_le a₁ a₁') ha₁_le
    have hτ1 : ((a₁ * a₁').divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) :=
      hdiv_ub (a₁ * a₁') (by
        rw [Nat.cast_mul, sq]
        exact mul_le_mul ha₁_le ha₁'_le (Nat.cast_nonneg _) (by positivity))
    have hτ2 : ((a₁ ^ 2).divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) :=
      hdiv_ub (a₁ ^ 2) (by
        rw [Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha₁_le 2)
    have hτ3 : ((a₁' ^ 2).divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) :=
      hdiv_ub (a₁' ^ 2) (by
        rw [Nat.cast_pow]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) ha₁'_le 2)
    have hτ4 : (Δ₁.divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) :=
      hdiv_ub Δ₁ (hΔ₁_le.trans (le_self_pow₀ hM_curv_ge1 (by norm_num)))
    have hH_Q : (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) ≤ (Q₀ : ℝ) ^ (-η_min) := by
      calc (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ))
          ≤ ((Q₀ : ℝ) ^ (1 / 100 : ℝ)) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le_rpow
              (by norm_num)) (by positivity)
        _ = (Q₀ : ℝ) ^ (-(1 / 25 : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by exact_mod_cast hQ₀_pos)]
            norm_num
        _ ≤ (Q₀ : ℝ) ^ (-η_min) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ₀_pos)
              (by dsimp only [η_min]; linarith [min_le_right (η₀ / 100) (1 / 25 : ℝ)])
    have hd7 : (d : ℝ) ^ 7 ≤ (U : ℝ) ^ 7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdU 7
    have hMpow : (M_curv ^ (2 * ε)) ^ 5 = M_curv ^ (10 * ε) := by
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have hτ_nn : 0 ≤ 2 * C_τ * M_curv ^ (2 * ε) :=
      mul_nonneg (mul_nonneg (by norm_num) hCτ_nn) (Real.rpow_nonneg (by linarith) _)
    have h4608_nn : 0 ≤ 4608 * C16 := mul_nonneg (by norm_num) hC16_nn
    have hU7_nn : 0 ≤ 4608 * C16 * (U : ℝ) ^ 7 :=
      mul_nonneg h4608_nn (pow_nonneg (Nat.cast_nonneg _) 7)
    have hQmin_nn : 0 ≤ (Q₀ : ℝ) ^ (-η_min) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hHQ_nn : 0 ≤ (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hdiv_prod_nn : 0 ≤ ((a₁ * a₁').divisors.card : ℝ) ^ 2 * ((a₁ ^ 2).divisors.card : ℝ) *
        ((a₁' ^ 2).divisors.card : ℝ) * (Δ₁.divisors.card : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    calc 4608 * C16 * (d : ℝ) ^ 7 * (H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ)) *
          ((a₁ * a₁').divisors.card : ℝ) ^ 2 * ((a₁ ^ 2).divisors.card : ℝ) *
          ((a₁' ^ 2).divisors.card : ℝ) * (Δ₁.divisors.card : ℝ)
        = 4608 * C16 * (d : ℝ) ^ 7 *
          ((H : ℝ) ^ (9 / 4 : ℝ) * (Q₀ : ℝ) ^ (-(1 / 16 : ℝ))) *
          (((a₁ * a₁').divisors.card : ℝ) ^ 2 * ((a₁ ^ 2).divisors.card : ℝ) *
            ((a₁' ^ 2).divisors.card : ℝ) * (Δ₁.divisors.card : ℝ)) := by ring
      _ ≤ 4608 * C16 * (U : ℝ) ^ 7 * (Q₀ : ℝ) ^ (-η_min) *
          ((2 * C_τ * M_curv ^ (2 * ε)) ^ 2 * (2 * C_τ * M_curv ^ (2 * ε)) *
            (2 * C_τ * M_curv ^ (2 * ε)) * (2 * C_τ * M_curv ^ (2 * ε))) := by
          refine mul_le_mul ?_ ?_ hdiv_prod_nn (mul_nonneg hU7_nn hQmin_nn)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hd7 h4608_nn) hH_Q hHQ_nn hU7_nn
          · refine mul_le_mul ?_ hτ4 (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (sq_nonneg _) hτ_nn) hτ_nn)
            refine mul_le_mul ?_ hτ3 (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hτ_nn)
            exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ1 2) hτ2
              (Nat.cast_nonneg _) (sq_nonneg _)
      _ = 4608 * C16 * (U : ℝ) ^ 7 * (2 * C_τ) ^ 5 * (M_curv ^ (2 * ε)) ^ 5 *
          (Q₀ : ℝ) ^ (-η_min) := by ring
      _ = 4608 * C16 * (U : ℝ) ^ 7 * (2 * C_τ) ^ 5 * M_curv ^ (10 * ε) *
          (Q₀ : ℝ) ^ (-η_min) := by rw [hMpow]
  have hMpow3 : (M_curv ^ (2 * ε)) ^ 3 ≤ M_curv ^ (10 * ε) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hM_curv_ge1 (by push_cast; linarith)
  have hbad_sum : ∑ p' ∈ Eact.filter P_bad,
        ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' ≤
      12 * C_spec * (2 * C_τ) ^ 3 * (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) *
        M_curv ^ (10 * ε) * (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    calc ∑ p' ∈ Eact.filter P_bad, _
        ≤ ∑ _p' ∈ Eact.filter P_bad,
            (4 * (U : ℝ) ^ 7 * (2 * C_τ * M_curv ^ (2 * ε)) ^ 2 *
              (1 + Real.log (X_nat : ℝ))) := Finset.sum_le_sum hbad_q
      _ = ((Eact.filter P_bad).card : ℝ) *
            (4 * (U : ℝ) ^ 7 * (2 * C_τ * M_curv ^ (2 * ε)) ^ 2 *
              (1 + Real.log (X_nat : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 * C_spec * (2 * C_τ * M_curv ^ (2 * ε)) * (Q₀ : ℝ) ^ (-η_min) *
            ((spinProdEnsemble R₁ R₂).card : ℝ)) *
            (4 * (U : ℝ) ^ 7 * (2 * C_τ * M_curv ^ (2 * ε)) ^ 2 *
              (1 + Real.log (X_nat : ℝ))) :=
          mul_le_mul_of_nonneg_right hbad_card (by positivity)
      _ = 12 * C_spec * (2 * C_τ) ^ 3 * (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) *
            (M_curv ^ (2 * ε)) ^ 3 * (Q₀ : ℝ) ^ (-η_min) *
            ((spinProdEnsemble R₁ R₂).card : ℝ) := by ring
      _ ≤ 12 * C_spec * (2 * C_τ) ^ 3 * (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) *
            M_curv ^ (10 * ε) * (Q₀ : ℝ) ^ (-η_min) *
            ((spinProdEnsemble R₁ R₂).card : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMpow3 (by positivity)) (by positivity))
            (Nat.cast_nonneg _)
  have hgood_sum : ∑ p' ∈ Eact.filter (fun p' ↦ ¬ P_bad p'),
        ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' ≤
      4608 * C16 * (2 * C_τ) ^ 5 * (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) *
        M_curv ^ (10 * ε) * (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    calc ∑ p' ∈ Eact.filter (fun p' ↦ ¬ P_bad p'), _
        ≤ ∑ _p' ∈ Eact.filter (fun p' ↦ ¬ P_bad p'),
            (4608 * C16 * (U : ℝ) ^ 7 * (2 * C_τ) ^ 5 * M_curv ^ (10 * ε) *
              (Q₀ : ℝ) ^ (-η_min)) := Finset.sum_le_sum hgood_q
      _ = ((Eact.filter (fun p' ↦ ¬ P_bad p')).card : ℝ) *
            (4608 * C16 * (U : ℝ) ^ 7 * (2 * C_τ) ^ 5 * M_curv ^ (10 * ε) *
              (Q₀ : ℝ) ^ (-η_min)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((spinProdEnsemble R₁ R₂).card : ℝ) *
            (4608 * C16 * (U : ℝ) ^ 7 * (2 * C_τ) ^ 5 * M_curv ^ (10 * ε) *
              (Q₀ : ℝ) ^ (-η_min)) :=
          mul_le_mul_of_nonneg_right
            ((by exact_mod_cast Finset.card_filter_le _ _ :
              ((Eact.filter (fun p' ↦ ¬ P_bad p')).card : ℝ) ≤ (Eact.card : ℝ)).trans hEact_card)
            (by positivity)
      _ = 1 * (4608 * C16 * (2 * C_τ) ^ 5 * (U : ℝ) ^ 7 * M_curv ^ (10 * ε) *
            (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ)) := by ring
      _ ≤ (1 + Real.log (X_nat : ℝ)) *
            (4608 * C16 * (2 * C_τ) ^ 5 * (U : ℝ) ^ 7 * M_curv ^ (10 * ε) *
              (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog_ge1 (by positivity)
      _ = _ := by ring
  linarith

/-- **Theorem 8.1 (`thm:IQX`, parameterized form)**: given `(η₀, c₁, C_spec, R_min)` and the
`lem:spec3` congruence bound `hspec` on `spinProdEnsemble (c₁ * R) ((1 - c₁) * R)`, proves the
intermediate minor-arc $L^2$ bound for any `ε > 0` (so `ε` may be chosen after `(η₀, c₁)`). -/
theorem section8_minorArc_I_QX_of_spec
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3)
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1)
    {ε η₀ c₁ C_spec R_min : ℝ} (hε : 0 < ε)
    (hη₀_pos : 0 < η₀) (hη₀_le1 : η₀ ≤ 1)
    (hC_spec_pos : 0 < C_spec) (hR_min_nn : 0 ≤ R_min)
    (hspec : ∀ (R : ℝ), R_min ≤ R →
      let R₁ := c₁ * R
      let R₂ := (1 - c₁) * R
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.exp (200 * R) → ∀ r : ℤ,
        (((spinProdEnsemble R₁ R₂).filter (fun p ↦
            (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
          C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (q : ℝ) ^ (-η₀))
    {cCurv R X N K₀ C_v : ℝ} {Q₀ X_nat U : ℕ}
    (hcCurv : 0 < cCurv) (hR : R_min ≤ R) (hX : 1 ≤ X) (hN : 0 < N) (hK₀ : 0 < K₀) (hCv : 1 ≤ C_v)
    (hTX : Real.exp (c₁ * R + (1 - c₁) * R) * X ^ 2 = N)
    (hcurv_ub : ∀ p ∈ spinProdEnsemble (c₁ * R) ((1 - c₁) * R), ∀ j : Fin 4,
      |((spinProdMat (c₁ * R) ((1 - c₁) * R) p *ᵥ v₀) j : ℝ)| ≤
        C_v * Real.exp (c₁ * R + (1 - c₁) * R))
    (hQ₀ : 2 ≤ Q₀) (hQ₀X : Q₀ ≤ X_nat) (hX_le : (X_nat : ℝ) ≤ X) (hU : 1 ≤ U)
    (hdisj : 2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N)
    (hX_exp : (X_nat : ℝ) ≤ Real.exp (200 * R))
    (hCv_exp : C_v * Real.exp (c₁ * R + (1 - c₁) * R) ≤ Real.exp (200 * R)) :
    let R₁ := c₁ * R
    let R₂ := (1 - c₁) * R
    let C_J : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 8 * C_v)
    let C_τ : ℝ := Nat.divisorRpowBoundConst ε
    let C16 : ℝ := Nat.divisorRpowBoundConst (1 / 16 : ℝ)
    let C_8 : ℝ := (4 / cCurv) * C_J ^ 4 *
      (12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5)
    let Tdelta1 : ℝ :=
      ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) /
        Real.exp (R₁ + R₂)
    ∑ q ∈ Finset.Ico Q₀ X_nat,
      ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
        ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
          ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
            ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      C_8 * (U : ℝ) ^ 9 * (1 + Real.log (X_nat : ℝ)) *
        (2 * C_v * Real.exp (R₁ + R₂)) ^ (10 * ε) *
        (Q₀ : ℝ) ^ (-min (η₀ / 100) (1 / 25 : ℝ)) * N * Tdelta1 ^ 2 := by
  intro R₁ R₂ C_J C_τ C16 C_8 Tdelta1
  have hX_pos : 0 < X := by linarith
  have hT_pos : 0 < Real.exp (R₁ + R₂) := Real.exp_pos _
  have hQ₀_pos : 1 ≤ Q₀ := by omega
  have hX_nat_pos : 1 ≤ X_nat := by omega
  have hprim_p : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j := by
    intro p hp; by_contra hall; push Not at hall
    have hd : p ∣ Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) :=
      Nat.dvd_gcd (Int.natCast_dvd.mp (hall 0))
        (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 1))
          (Nat.dvd_gcd (Int.natCast_dvd.mp (hall 2)) (Int.natCast_dvd.mp (hall 3))))
    rw [hprim] at hd; exact hp.not_dvd_one hd
  have hstep1 := minorArc_cauchy_in_d_le v₀ (cCurv := cCurv) (R₁ := R₁) (R₂ := R₂)
    (Q₁ := Q₀) (Q₂ := X_nat) (U := U) hX_pos hN hK₀ hQ₀ hQ₀_pos hdisj
  set H : ℕ := max 1 (Nat.floor ((Q₀ : ℝ) ^ (1 / 100 : ℝ)))
  have hH_pos : 1 ≤ H := le_max_left _ _
  have hH_le_rpow : (H : ℝ) ≤ (Q₀ : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Q₀ : ℝ) ^ (1 / 100 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hQ₀_pos) (by norm_num)
    have h2 : ((Nat.floor ((Q₀ : ℝ) ^ (1 / 100 : ℝ)) : ℕ) : ℝ) ≤ (Q₀ : ℝ) ^ (1 / 100 : ℝ) :=
      Nat.floor_le (by positivity)
    dsimp only [H]
    rcases le_total 1 (Nat.floor ((Q₀ : ℝ) ^ (1 / 100 : ℝ))) with hle | hge
    · rw [max_eq_right hle]; exact h2
    · rw [max_eq_left hge, Nat.cast_one]; exact h1
  have hH_ge_half : (1 / 2 : ℝ) * (Q₀ : ℝ) ^ (1 / 100 : ℝ) ≤ (H : ℝ) := by
    have h1 : (Q₀ : ℝ) ^ (1 / 100 : ℝ) - 1 <
        ((Nat.floor ((Q₀ : ℝ) ^ (1 / 100 : ℝ)) : ℕ) : ℝ) := Nat.sub_one_lt_floor _
    have h2 : ((Nat.floor ((Q₀ : ℝ) ^ (1 / 100 : ℝ)) : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast le_max_right 1 _
    have h3 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
    by_cases hlt : (Q₀ : ℝ) ^ (1 / 100 : ℝ) ≤ 2
    · linarith
    · push Not at hlt; linarith
  set Eact := (spinProdEnsemble R₁ R₂).filter (fun p ↦ 0 < gaussProdWeight v₀ cCurv R₁ R₂ p)
  have hE_card : ((spinProdEnsemble R₁ R₂).card : ℝ) =
      ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) := by
    dsimp only [spinProdEnsemble]
    rw [Finset.card_product, Finset.card_attach, Finset.card_attach]; push_cast; rfl
  have hEact_card : (Eact.card : ℝ) ≤ ((spinProdEnsemble R₁ R₂).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le _ _
  have hstep2 :
      (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
        ∑ q ∈ Finset.Ico Q₀ X_nat,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
              ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
      (4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) * (U : ℝ) *
        ∑ d ∈ Finset.Icc 1 U, ∑ p ∈ Eact, ∑ p' ∈ Eact,
          ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' := by
    have hinner : ∀ d ∈ Finset.Icc 1 U,
        ∑ q ∈ Finset.Ico Q₀ X_nat,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
              ‖gaussProdExpSumSlice v₀ cCurv R₁ R₂ X d ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
        (4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) *
          ∑ p ∈ Eact, ∑ p' ∈ Eact,
            ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' := by
      intro d hd
      calc ∑ q ∈ Finset.Ico Q₀ X_nat, _
          ≤ ∑ q ∈ Finset.Ico Q₀ X_nat,
              ((4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) *
                ∑ p ∈ Eact, ∑ p' ∈ Eact, section8PairBound v₀ R₁ R₂ H d q p p') := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqX : (q : ℝ) ≤ X :=
              le_trans (by exact_mod_cast (Finset.mem_Ico.mp hq).2.le) hX_le
            have hq1 : 1 ≤ q := le_trans hQ₀_pos (Finset.mem_Ico.mp hq).1
            exact section8_arc_integral_le hdesc hsum hcCurv hX hN (by linarith) hTX hcurv_ub
              (Finset.mem_Icc.mp hd).1 hq1 hqX (section8PairBound v₀ R₁ R₂ H d q)
              (section8PairBound_nonneg v₀ R₁ R₂ H d q)
              (fun p _ hw p' _ hw' n m n' m' ↦
                norm_pairExpSum_le_section8PairBound hdesc hprim_p hcCurv hq1 hw hw' n m n' m')
        _ = (4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) *
              ∑ q ∈ Finset.Ico Q₀ X_nat, ∑ p ∈ Eact, ∑ p' ∈ Eact,
                section8PairBound v₀ R₁ R₂ H d q p p' :=
            (Finset.mul_sum _ _ _).symm
        _ = (4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) *
              ∑ p ∈ Eact, ∑ p' ∈ Eact, ∑ q ∈ Finset.Ico Q₀ X_nat,
                section8PairBound v₀ R₁ R₂ H d q p p' := by
            congr 1; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
    calc (U : ℝ) * ∑ d ∈ Finset.Icc 1 U, _
        ≤ (U : ℝ) * ∑ d ∈ Finset.Icc 1 U,
            ((4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) *
              ∑ p ∈ Eact, ∑ p' ∈ Eact,
                ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p') :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (Nat.cast_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hCτ_nn : 0 ≤ C_τ := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε 1
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h1
    dsimp only [C_τ]; linarith
  have hC16_nn : 0 ≤ C16 := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
      (by norm_num : (0 : ℝ) < 1 / 16) 1
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h1
    dsimp only [C16]; linarith
  set M_curv : ℝ := 2 * C_v * Real.exp (R₁ + R₂)
  have hM_curv_ge1 : 1 ≤ M_curv := by
    have : 1 ≤ Real.exp (R₁ + R₂) := Real.one_le_exp (by dsimp only [R₁, R₂]; nlinarith)
    dsimp only [M_curv]; nlinarith
  have hdiv_ub : ∀ n : ℕ, (n : ℝ) ≤ M_curv ^ 2 →
      (n.divisors.card : ℝ) ≤ 2 * C_τ * M_curv ^ (2 * ε) := by
    intro n hn
    have h1 : (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ ε :=
      Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε n
    calc (n.divisors.card : ℝ) ≤ C_τ * (n : ℝ) ^ ε := h1
      _ ≤ C_τ * (M_curv ^ 2) ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn hε.le) hCτ_nn
      _ = C_τ * M_curv ^ (2 * ε) := by
          rw [← Real.rpow_natCast M_curv 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
      _ ≤ 2 * C_τ * M_curv ^ (2 * ε) := by
          have : 0 ≤ C_τ * M_curv ^ (2 * ε) := mul_nonneg hCτ_nn (by positivity)
          linarith
  have hact_a : ∀ p ∈ Eact,
      1 ≤ ((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs ∧
      ((((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs : ℕ) : ℝ) ≤ C_v * Real.exp (R₁ + R₂) ∧
      (((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs : ℤ) = (spinProdMat R₁ R₂ p *ᵥ v₀) 0 := by
    intro p hp
    have hw := (Finset.mem_filter.mp hp).2
    have ha_pos : 0 < (spinProdMat R₁ R₂ p *ᵥ v₀) 0 := by
      have := sectorRamp_pos_imp hcCurv hT_pos hw
      have : (0 : ℝ) < ((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℝ) := by
        linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hcCurv) hT_pos]
      exact_mod_cast this
    have hcast : (((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs : ℤ) = (spinProdMat R₁ R₂ p *ᵥ v₀) 0 :=
      Int.natAbs_of_nonneg ha_pos.le
    have hub := hcurv_ub p (Finset.mem_filter.mp hp).1 0
    have hcastR : (((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs : ℝ) =
        ((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℝ) := by rw [← Int.cast_natCast, hcast]
    have ha_posR : (0 : ℝ) < ((spinProdMat R₁ R₂ p *ᵥ v₀) 0 : ℝ) := by exact_mod_cast ha_pos
    have hub' : (((spinProdMat R₁ R₂ p *ᵥ v₀) 0).natAbs : ℝ) ≤ C_v * Real.exp (R₁ + R₂) := by
      rw [hcastR, ← abs_of_pos ha_posR]; exact hub
    exact ⟨by omega, hub', hcast⟩
  set η_min := min (η₀ / 100) (1 / 25 : ℝ)
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log (X_nat : ℝ) := by
    linarith [Real.log_nonneg (by exact_mod_cast hX_nat_pos : (1 : ℝ) ≤ (X_nat : ℝ))]
  have hper_d : ∀ d ∈ Finset.Icc 1 U,
      ∑ p ∈ Eact, ∑ p' ∈ Eact, ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' ≤
      (12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5) *
        (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) * M_curv ^ (10 * ε) *
        (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ) ^ 2 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdU : (d : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
    have hper_p : ∀ p ∈ Eact,
        ∑ p' ∈ Eact, ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' ≤
        (12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5) *
          (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) * M_curv ^ (10 * ε) *
          (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ) := fun p hp ↦
      section8_per_p_bound v₀ hε hη₀_pos hη₀_le1 hC_spec_pos hCτ_nn hC16_nn hM_curv_ge1
        hQ₀_pos hX_nat_pos hU hd1 hdU hH_pos hH_le_rpow hH_ge_half rfl rfl
        (Finset.filter_subset _ _) hdiv_ub hact_a
        (fun r ↦ hspec R hR Q₀ hQ₀_pos (le_trans (by exact_mod_cast hQ₀X) hX_exp) r)
        (fun h hh1 hhle ↦ hspec R hR h hh1 (hhle.trans hCv_exp) 0) hp
    calc ∑ p ∈ Eact, ∑ p' ∈ Eact, ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p'
        ≤ ∑ _p ∈ Eact, ((12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5) *
            (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) * M_curv ^ (10 * ε) *
            (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ)) :=
          Finset.sum_le_sum hper_p
      _ = (Eact.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((spinProdEnsemble R₁ R₂).card : ℝ) * _ :=
          mul_le_mul_of_nonneg_right hEact_card (by positivity)
      _ = _ := by ring
  have hsum_d : ∑ d ∈ Finset.Icc 1 U, ∑ p ∈ Eact, ∑ p' ∈ Eact,
        ∑ q ∈ Finset.Ico Q₀ X_nat, section8PairBound v₀ R₁ R₂ H d q p p' ≤
      (12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5) *
        (U : ℝ) ^ 8 * (1 + Real.log (X_nat : ℝ)) * M_curv ^ (10 * ε) *
        (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ) ^ 2 := by
    calc ∑ d ∈ Finset.Icc 1 U, _
        ≤ ∑ _d ∈ Finset.Icc 1 U,
            ((12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5) *
              (U : ℝ) ^ 7 * (1 + Real.log (X_nat : ℝ)) * M_curv ^ (10 * ε) *
              (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ) ^ 2) :=
          Finset.sum_le_sum hper_d
      _ = ((Finset.Icc 1 U).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (U : ℝ) * _ := by
          have : (Finset.Icc 1 U).card = U := by rw [Nat.card_Icc, Nat.add_sub_cancel]
          rw [this]
      _ = _ := by ring
  refine hstep1.trans (hstep2.trans ?_)
  calc (4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) * (U : ℝ) * _
      ≤ (4 / cCurv) * C_J ^ 4 * (N / Real.exp (R₁ + R₂) ^ 2) * (U : ℝ) *
          ((12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5) *
            (U : ℝ) ^ 8 * (1 + Real.log (X_nat : ℝ)) * M_curv ^ (10 * ε) *
            (Q₀ : ℝ) ^ (-η_min) * ((spinProdEnsemble R₁ R₂).card : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_d (by positivity)
    _ = C_8 * (U : ℝ) ^ 9 * (1 + Real.log (X_nat : ℝ)) * M_curv ^ (10 * ε) *
          (Q₀ : ℝ) ^ (-η_min) * N * Tdelta1 ^ 2 := by
        dsimp only [C_8, Tdelta1]; rw [hE_card]; ring

/-- **Theorem 8.1 (`thm:IQX`, `Apoll19.tex:4431`)**:
for any `hKO : KontorovichOhBisectorCounting`, primitive positive-cone Descartes quadruple `v₀`,
and `ε > 0`, there exist explicit constants `η₀, c₁, C_spec, R_min` (with `0 < η₀ ≤ 1`,
`0 < c₁ ≤ 1/20`, `1 < (1 - c₁) * apollonianCriticalExponent`, `0 < C_spec`, `0 ≤ R_min`) such that
both the `lem:spec3` congruence bound and the Section 8 intermediate minor-arc $L^2$ bound hold. -/
theorem section8_minorArc_I_QX_le (hKO : KontorovichOhBisectorCounting)
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3)
    (hprim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (Int.gcd (v₀ 2) (v₀ 3))) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (η₀ c₁ C_spec R_min : ℝ),
      0 < η₀ ∧ η₀ ≤ 1 ∧ 0 < c₁ ∧ c₁ ≤ 1 / 20 ∧ 1 < (1 - c₁) * apollonianCriticalExponent ∧
      0 < C_spec ∧ 0 ≤ R_min ∧
      (∀ (R : ℝ), R_min ≤ R →
        let R₁ := c₁ * R
        let R₂ := (1 - c₁) * R
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.exp (200 * R) → ∀ r : ℤ,
          (((spinProdEnsemble R₁ R₂).filter (fun p ↦
              (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
            C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (q : ℝ) ^ (-η₀)) ∧
      ∀ {cCurv R X N K₀ C_v : ℝ} {Q₀ X_nat U : ℕ},
        0 < cCurv → R_min ≤ R → 1 ≤ X → 0 < N → 0 < K₀ → 1 ≤ C_v →
        let R₁ := c₁ * R
        let R₂ := (1 - c₁) * R
        Real.exp (R₁ + R₂) * X ^ 2 = N →
        (∀ p ∈ spinProdEnsemble R₁ R₂, ∀ j : Fin 4,
          |((spinProdMat R₁ R₂ p *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂)) →
        2 ≤ Q₀ → Q₀ ≤ X_nat → (X_nat : ℝ) ≤ X → 1 ≤ U →
        2 * K₀ * (Q₀ : ℝ) ^ 2 ≤ N →
        (X_nat : ℝ) ≤ Real.exp (200 * R) →
        C_v * Real.exp (R₁ + R₂) ≤ Real.exp (200 * R) →
        let C_J : ℝ := 1 + (8 * C_v / cCurv) ^ 2 * (1 + 8 * C_v)
        let C_τ : ℝ := Nat.divisorRpowBoundConst ε
        let C16 : ℝ := Nat.divisorRpowBoundConst (1 / 16 : ℝ)
        let C_8 : ℝ := (4 / cCurv) * C_J ^ 4 *
          (12 * C_spec * (2 * C_τ) ^ 3 + 4608 * C16 * (2 * C_τ) ^ 5)
        let Tdelta1 : ℝ :=
          ((apollonianSpinBall R₁).card : ℝ) * ((apollonianSpinBall R₂).card : ℝ) /
            Real.exp (R₁ + R₂)
        ∑ q ∈ Finset.Ico Q₀ X_nat,
          ∑ r ∈ (Finset.range q).filter (fun r ↦ Nat.Coprime r q),
            ∫ β in (-(1 / ((q : ℝ) * (N / X))))..(1 / ((q : ℝ) * (N / X))),
              ‖1 - fareySpike Q₀ N K₀ ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 *
                ‖gaussProdExpSumMain v₀ cCurv R₁ R₂ X U ((r : ℝ) / (q : ℝ) + β)‖ ^ 2 ≤
          C_8 * (U : ℝ) ^ 9 * (1 + Real.log (X_nat : ℝ)) *
            (2 * C_v * Real.exp (R₁ + R₂)) ^ (10 * ε) *
            (Q₀ : ℝ) ^ (-min (η₀ / 100) (1 / 25 : ℝ)) * N * Tdelta1 ^ 2 := by
  obtain ⟨η₀_raw, c₁, C_spec, R_min, hη₀_raw_pos, hc₁_pos, hc₁_le, hc₁_δ, hC_spec_pos, hR_min_nn,
    hspec_raw⟩ := lem_spec3_spinProd hKO hdesc hprim
  set η₀ := min η₀_raw 1
  have hη₀_pos : 0 < η₀ := lt_min hη₀_raw_pos zero_lt_one
  have hη₀_le1 : η₀ ≤ 1 := min_le_right _ _
  have hspec : ∀ (R : ℝ), R_min ≤ R →
      let R₁ := c₁ * R
      let R₂ := (1 - c₁) * R
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ Real.exp (200 * R) → ∀ r : ℤ,
        (((spinProdEnsemble R₁ R₂).filter (fun p ↦
            (spinProdMat R₁ R₂ p *ᵥ v₀) 0 ≡ r [ZMOD q])).card : ℝ) ≤
          C_spec * ((spinProdEnsemble R₁ R₂).card : ℝ) * (q : ℝ) ^ (-η₀) := by
    intro R hR R₁ R₂ q hq hq_le r
    have h1 := hspec_raw R hR q hq hq_le r
    have h2 : (q : ℝ) ^ (-η₀_raw) ≤ (q : ℝ) ^ (-η₀) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
        (by dsimp only [η₀]; linarith [min_le_left η₀_raw 1])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  refine ⟨η₀, c₁, C_spec, R_min, hη₀_pos, hη₀_le1, hc₁_pos, hc₁_le, hc₁_δ, hC_spec_pos, hR_min_nn,
    hspec, fun hcCurv hR hX hN hK₀ hCv hTX hcurv_ub hQ₀ hQ₀X hX_le hU hdisj hX_exp hCv_exp ↦
      section8_minorArc_I_QX_of_spec hdesc hsum hprim hε hη₀_pos hη₀_le1 hC_spec_pos hR_min_nn
        hspec hcCurv hR hX hN hK₀ hCv hTX hcurv_ub hQ₀ hQ₀X hX_le hU hdisj hX_exp hCv_exp⟩

end Papers.arxiv_1205_4416
